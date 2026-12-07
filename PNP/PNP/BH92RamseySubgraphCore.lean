/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ramsey Split Subgraph Core (Boppana–Halldórsson 1992)

Foundational finite-graph definitions, complement duality, and the constructive recursive
Erdős–Szekeres subgraph splitting algorithm `ramseySplit` underlying Boppana and Halldórsson's
Ramsey-exclusion approximation framework (*BIT Numerical Mathematics* 32(2):180–196, 1992,
`doi:10.1007/bf01994876`; *SWAT 1990*, pp. 13–25, `doi:10.1007/3-540-52846-6_74`).

1. **Finite Simple Graphs, Subsets, & Complement Duality (`Section 1`):**
   - `BHGraph n`: decidable symmetric irreflexive adjacency matrices on `Fin n`.
   - `IsIndepSet G I`, `IsClique G C`, `indepNumberOn G S`, `cliqueNumberOn G S`, `indepNumber G`
     (`α(G)`), `cliqueNumber G` (`ω(G)`), `IsKtFree G t` (`ω(G) < t`), and `inducedGraph G S`.
   - Exact complement duality `indepNumber_complement : indepNumber G.complement = cliqueNumber G`
     and `cliqueNumber_complement : cliqueNumber G.complement = indepNumber G`, plus the unit
     intersection bound `|(I ∩ C)| ≤ 1`.
2. **Neighborhood Partition & Recursive `ramseySplit` Algorithm (`Section 2`):**
   - `nbrsIn G S v` and `nonNbrsIn G S v` partitioning `S.erase v`.
   - `ramseySplit G S`: recursively picks `v ∈ S`, splits into `nbrsIn G S v` and
     `nonNbrsIn G S v`, and returns `(C, I)` where `C ⊆ S` is a clique and `I ⊆ S` is an
     independent set.
3. **Unconditional Binomial, Logarithmic, Product, & Complexity Guarantees (`Section 3`):**
   - Exact Erdős–Szekeres binomial guarantee `ramseySplit_choose_bound`:
     `S.card + 1 ≤ Nat.choose (C.card + I.card) C.card` (equivalently
     `S.card < Nat.choose ((C.card + 1) + (I.card + 1) - 2) ((C.card + 1) - 1)`).
   - Logarithmic sum bound `Real.logb 2 S.card + 1 < C.card + I.card` (`Nat.log 2 S.card + 2 ≤
     C.card + I.card`), quadratic product bound `(Real.logb 2 S.card) ^ 2 ≤ 16 * C.card * I.card`
     via the symmetric binomial trade-off `choose_ge_two_pow_mul_ge`, and exact `2 * S.card + 1`
     recursive-call / `≤ S.card * (S.card - 1) / 2` adjacency-query bounds.
-/

set_option autoImplicit false

namespace PNP.BH92RamseySubgraphCore

/-! ## Section 1: Finite Simple Graphs, Cliques, Independent Sets, & Complement Duality -/

/-- Finite simple undirected graph on `Fin n` with decidable symmetric irreflexive adjacency. -/
structure BHGraph (n : Nat) where
  -- Decidable adjacency predicate between vertices.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  irrefl : ∀ u : Fin n, adj u u = false

/-- The complement graph `Gᶜ`, exchanging edges and non-edges on distinct vertices. -/
def BHGraph.complement {n : Nat} (G : BHGraph n) : BHGraph n where
  adj u v := if u = v then false else !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', G.symm u v]
  irrefl u := by simp

/-- Complement adjacency on distinct vertices flips `G.adj`. -/
theorem complement_adj_of_ne {n : Nat} (G : BHGraph n) {u v : Fin n} (hne : u ≠ v) :
    G.complement.adj u v = !(G.adj u v) := by
  simp [BHGraph.complement, hne]

/-- Double complement recovers the original graph `G`. -/
theorem complement_complement {n : Nat} (G : BHGraph n) :
    G.complement.complement = G := by
  cases G with
  | mk adj symm irrefl =>
      simp only [BHGraph.complement, BHGraph.mk.injEq]
      funext u v
      by_cases h : u = v
      · subst h; simp [irrefl u]
      · simp [h]

/-- Predicate asserting that `I : Finset (Fin n)` is an independent set of `G`. -/
def IsIndepSet {n : Nat} (G : BHGraph n) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, G.adj u v = false

/-- Decidability of `IsIndepSet G I`. -/
instance instDecidableIsIndepSet {n : Nat} (G : BHGraph n) (I : Finset (Fin n)) :
    Decidable (IsIndepSet G I) := by
  unfold IsIndepSet
  infer_instance

/-- Predicate asserting that `C : Finset (Fin n)` is a clique of `G`. -/
def IsClique {n : Nat} (G : BHGraph n) (C : Finset (Fin n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.adj u v = true

/-- Decidability of `IsClique G C`. -/
instance instDecidableIsClique {n : Nat} (G : BHGraph n) (C : Finset (Fin n)) :
    Decidable (IsClique G C) := by
  unfold IsClique
  infer_instance

/-- Every subset of an independent set is an independent set. -/
theorem isIndepSet_subset {n : Nat} {G : BHGraph n} {I J : Finset (Fin n)}
    (hsub : I ⊆ J) (hJ : IsIndepSet G J) : IsIndepSet G I :=
  fun u hu v hv => hJ u (hsub hu) v (hsub hv)

/-- Every subset of a clique is a clique. -/
theorem isClique_subset {n : Nat} {G : BHGraph n} {C D : Finset (Fin n)}
    (hsub : C ⊆ D) (hD : IsClique G D) : IsClique G C :=
  fun u hu v hv hne => hD u (hsub hu) v (hsub hv) hne

/-- The empty vertex set is an independent set. -/
theorem isIndepSet_empty {n : Nat} (G : BHGraph n) : IsIndepSet G ∅ :=
  fun _ hu => by cases hu

/-- Any singleton vertex set is an independent set. -/
theorem isIndepSet_singleton {n : Nat} (G : BHGraph n) (v : Fin n) : IsIndepSet G {v} := by
  intro u hu w hw
  simp only [Finset.mem_singleton] at hu hw
  rw [hu, hw]
  exact G.irrefl v

/-- The empty vertex set is a clique. -/
theorem isClique_empty {n : Nat} (G : BHGraph n) : IsClique G ∅ :=
  fun _ hu => by cases hu

/-- Any singleton vertex set is a clique. -/
theorem isClique_singleton {n : Nat} (G : BHGraph n) (v : Fin n) : IsClique G {v} := by
  intro u hu w hw hne
  simp only [Finset.mem_singleton] at hu hw
  exact absurd (hu.trans hw.symm) hne

/-- An independent set and a clique intersect in at most one vertex. -/
theorem card_inter_le_one_of_isIndepSet_of_isClique {n : Nat} {G : BHGraph n}
    {I C : Finset (Fin n)} (hI : IsIndepSet G I) (hC : IsClique G C) :
    (I ∩ C).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  by_contra hne
  rw [Finset.mem_inter] at hu hv
  have hfalse := hI u hu.1 v hv.1
  have htrue := hC u hu.2 v hv.2 hne
  rw [hfalse] at htrue
  cases htrue

/-- Independent sets in `Gᶜ` coincide with cliques in `G`. -/
theorem isIndepSet_complement_iff {n : Nat} {G : BHGraph n} {S : Finset (Fin n)} :
    IsIndepSet G.complement S ↔ IsClique G S := by
  constructor
  · intro h u hu v hv hne
    have hcomp := h u hu v hv
    rw [complement_adj_of_ne G hne, Bool.not_eq_false'] at hcomp
    exact hcomp
  · intro h u hu v hv
    by_cases hne : u = v
    · subst hne; exact G.complement.irrefl u
    · rw [complement_adj_of_ne G hne, Bool.not_eq_false']
      exact h u hu v hv hne

/-- Cliques in `Gᶜ` coincide with independent sets in `G`. -/
theorem isClique_complement_iff {n : Nat} {G : BHGraph n} {S : Finset (Fin n)} :
    IsClique G.complement S ↔ IsIndepSet G S := by
  have h := @isIndepSet_complement_iff n G.complement S
  rw [complement_complement] at h
  exact h.symm

/-- Existence of an independent set of size `k` in `G`. -/
def HasIndepSet {n : Nat} (G : BHGraph n) (k : Nat) : Prop :=
  ∃ I : Finset (Fin n), I.card = k ∧ IsIndepSet G I

/-- Existence of a clique of size `k` in `G`. -/
def HasClique {n : Nat} (G : BHGraph n) (k : Nat) : Prop :=
  ∃ C : Finset (Fin n), C.card = k ∧ IsClique G C

/-- `G` is `K_t`-free when it contains no clique of cardinality `t`. -/
def IsKtFree {n : Nat} (G : BHGraph n) (t : Nat) : Prop :=
  ¬ HasClique G t

/-- Maximum cardinality of an independent set of `G` contained in `S`, i.e., `α(G[S])`. -/
def indepNumberOn {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : Nat :=
  (S.powerset.filter fun I => IsIndepSet G I).sup Finset.card

/-- Independence number `α(G)` of `G`. -/
def indepNumber {n : Nat} (G : BHGraph n) : Nat :=
  indepNumberOn G Finset.univ

/-- Maximum cardinality of a clique of `G` contained in `S`, i.e., `ω(G[S])`. -/
def cliqueNumberOn {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : Nat :=
  (S.powerset.filter fun C => IsClique G C).sup Finset.card

/-- Clique number `ω(G)` of `G`. -/
def cliqueNumber {n : Nat} (G : BHGraph n) : Nat :=
  cliqueNumberOn G Finset.univ

/-- Any independent set `I ⊆ S` has size at most `indepNumberOn G S`. -/
theorem card_le_indepNumberOn {n : Nat} {G : BHGraph n} {S I : Finset (Fin n)}
    (hsub : I ⊆ S) (hI : IsIndepSet G I) : I.card ≤ indepNumberOn G S := by
  refine Finset.le_sup (f := Finset.card) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hI⟩

/-- Any independent set `I` has size at most `indepNumber G`. -/
theorem card_le_indepNumber {n : Nat} {G : BHGraph n} {I : Finset (Fin n)}
    (hI : IsIndepSet G I) : I.card ≤ indepNumber G :=
  card_le_indepNumberOn (Finset.subset_univ I) hI

/-- Any clique `C ⊆ S` has size at most `cliqueNumberOn G S`. -/
theorem card_le_cliqueNumberOn {n : Nat} {G : BHGraph n} {S C : Finset (Fin n)}
    (hsub : C ⊆ S) (hC : IsClique G C) : C.card ≤ cliqueNumberOn G S := by
  refine Finset.le_sup (f := Finset.card) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hC⟩

/-- Any clique `C` has size at most `cliqueNumber G`. -/
theorem card_le_cliqueNumber {n : Nat} {G : BHGraph n} {C : Finset (Fin n)}
    (hC : IsClique G C) : C.card ≤ cliqueNumber G :=
  card_le_cliqueNumberOn (Finset.subset_univ C) hC

/-- There exists an independent set `I ⊆ S` achieving `I.card = indepNumberOn G S`. -/
theorem exists_indepSet_card_eq_indepNumberOn {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    ∃ I : Finset (Fin n), I ⊆ S ∧ IsIndepSet G I ∧ I.card = indepNumberOn G S := by
  let F := S.powerset.filter fun I => IsIndepSet G I
  have hne : F.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), isIndepSet_empty G⟩⟩
  obtain ⟨I, hIF, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hIF
  exact ⟨I, hIF.1, hIF.2, hmax.symm⟩

/-- There exists an independent set achieving `I.card = indepNumber G`. -/
theorem exists_indepSet_card_eq_indepNumber {n : Nat} (G : BHGraph n) :
    HasIndepSet G (indepNumber G) := by
  obtain ⟨I, _, hI, hcard⟩ := exists_indepSet_card_eq_indepNumberOn G Finset.univ
  exact ⟨I, hcard, hI⟩

/-- There exists a clique `C ⊆ S` achieving `C.card = cliqueNumberOn G S`. -/
theorem exists_clique_card_eq_cliqueNumberOn {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    ∃ C : Finset (Fin n), C ⊆ S ∧ IsClique G C ∧ C.card = cliqueNumberOn G S := by
  let F := S.powerset.filter fun C => IsClique G C
  have hne : F.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), isClique_empty G⟩⟩
  obtain ⟨C, hCF, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hCF
  exact ⟨C, hCF.1, hCF.2, hmax.symm⟩

/-- There exists a clique achieving `C.card = cliqueNumber G`. -/
theorem exists_clique_card_eq_cliqueNumber {n : Nat} (G : BHGraph n) :
    HasClique G (cliqueNumber G) := by
  obtain ⟨C, _, hC, hcard⟩ := exists_clique_card_eq_cliqueNumberOn G Finset.univ
  exact ⟨C, hcard, hC⟩

/-- On a nonempty subset `S`, `indepNumberOn G S ≥ 1`. -/
theorem indepNumberOn_pos {n : Nat} {G : BHGraph n} {S : Finset (Fin n)} (hS : S.Nonempty) :
    1 ≤ indepNumberOn G S := by
  obtain ⟨v, hv⟩ := hS
  have h1 := card_le_indepNumberOn (Finset.singleton_subset_iff.mpr hv) (isIndepSet_singleton G v)
  simpa using h1

/-- On a graph with `1 ≤ n`, `indepNumber G ≥ 1` and `indepNumber G ≤ n`. -/
theorem indepNumber_bounds {n : Nat} (hn : 1 ≤ n) (G : BHGraph n) :
    1 ≤ indepNumber G ∧ indepNumber G ≤ n := by
  refine ⟨indepNumberOn_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩, ?_⟩
  obtain ⟨I, hcard, _⟩ := exists_indepSet_card_eq_indepNumber G
  rw [← hcard]
  simpa using Finset.card_le_univ I

/-- `indepNumberOn G S ≤ S.card`. -/
theorem indepNumberOn_le_card {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    indepNumberOn G S ≤ S.card := by
  obtain ⟨I, hsub, _, hcard⟩ := exists_indepSet_card_eq_indepNumberOn G S
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Characterization of `K_t`-freeness as `cliqueNumber G < t`. -/
theorem isKtFree_iff_cliqueNumber_lt {n t : Nat} (G : BHGraph n) :
    IsKtFree G t ↔ cliqueNumber G < t := by
  constructor
  · intro hfree
    by_contra hge
    have hle : t ≤ cliqueNumber G := Nat.le_of_not_lt hge
    obtain ⟨C, hcard, hC⟩ := exists_clique_card_eq_cliqueNumber G
    obtain ⟨D, hsub, hD⟩ := Finset.exists_subset_card_eq (hle.trans_eq hcard.symm)
    exact hfree ⟨D, hD, isClique_subset hsub hC⟩
  · intro hlt ⟨C, hcard, hC⟩
    have hle := card_le_cliqueNumber hC
    omega

/-- Complement duality: `α(Gᶜ) = ω(G)` on any subset `S`. -/
theorem indepNumberOn_complement {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    indepNumberOn G.complement S = cliqueNumberOn G S := by
  dsimp only [indepNumberOn, cliqueNumberOn]
  congr 1
  ext U
  simp only [Finset.mem_filter, isIndepSet_complement_iff]

/-- Complement duality: `α(Gᶜ) = ω(G)`. -/
theorem indepNumber_complement {n : Nat} (G : BHGraph n) :
    indepNumber G.complement = cliqueNumber G :=
  indepNumberOn_complement G Finset.univ

/-- Complement duality: `ω(Gᶜ) = α(G)`. -/
theorem cliqueNumber_complement {n : Nat} (G : BHGraph n) :
    cliqueNumber G.complement = indepNumber G := by
  have h := indepNumber_complement G.complement
  rw [complement_complement] at h
  exact h.symm

/-- Canonical vertex list of a subset `S : Finset (Fin n)` in strictly increasing `Fin n` order. -/
def subsetVertices {n : Nat} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ∈ S)

/-- `subsetVertices S` has no duplicate vertices. -/
theorem nodup_subsetVertices {n : Nat} (S : Finset (Fin n)) : (subsetVertices S).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership in `subsetVertices S` is equivalent to membership in `S`. -/
@[simp] theorem mem_subsetVertices {n : Nat} (S : Finset (Fin n)) (v : Fin n) :
    v ∈ subsetVertices S ↔ v ∈ S := by
  simp [subsetVertices]

/-- Length of `subsetVertices S` equals `S.card`. -/
theorem length_subsetVertices {n : Nat} (S : Finset (Fin n)) :
    (subsetVertices S).length = S.card := by
  have hto : (subsetVertices S).toFinset = S := by
    ext v
    simp
  have hcard := List.toFinset_card_of_nodup (nodup_subsetVertices S)
  rw [hto] at hcard
  exact hcard.symm

/-- Induced subgraph `G[S]` on `Fin S.card` vertices ordered canonically by `subsetVertices S`. -/
def inducedGraph {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : BHGraph S.card where
  adj i j :=
    let L := subsetVertices S
    let hi : i.val < L.length := by rw [length_subsetVertices]; exact i.isLt
    let hj : j.val < L.length := by rw [length_subsetVertices]; exact j.isLt
    G.adj L[i.val] L[j.val]
  symm i j := G.symm _ _
  irrefl i := G.irrefl _

/-- Embedding of `Fin S.card` into `S : Finset (Fin n)` underlying `inducedGraph G S`. -/
def inducedVertex {n : Nat} (S : Finset (Fin n)) (i : Fin S.card) : Fin n :=
  (subsetVertices S)[i.val]'(by rw [length_subsetVertices]; exact i.isLt)

/-- `inducedVertex S` is injective. -/
theorem inducedVertex_injective {n : Nat} (S : Finset (Fin n)) :
    Function.Injective (inducedVertex S) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_subsetVertices S)).mp hij)

/-- `inducedVertex S` maps into `S`. -/
theorem inducedVertex_mem {n : Nat} (S : Finset (Fin n)) (i : Fin S.card) :
    inducedVertex S i ∈ S :=
  (mem_subsetVertices S _).mp (List.getElem_mem _)

/-- `inducedGraph G S` preserves independent sets under `inducedVertex S`. -/
theorem isIndepSet_inducedGraph_iff {n : Nat} (G : BHGraph n) (S : Finset (Fin n))
    (I : Finset (Fin S.card)) :
    IsIndepSet (inducedGraph G S) I ↔ IsIndepSet G (I.image (inducedVertex S)) := by
  constructor
  · intro hI u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact hI i hi j hj
  · intro hI i hi j hj
    exact hI (inducedVertex S i) (Finset.mem_image_of_mem _ hi)
      (inducedVertex S j) (Finset.mem_image_of_mem _ hj)

/-! ## Section 2: Neighborhood Partition & Recursive `ramseySplit` Algorithm -/

/-- Open neighborhood of `v` within `S`: all `u ∈ S \ {v}` adjacent to `v`. -/
def nbrsIn {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (S.erase v).filter fun u => G.adj v u

/-- Non-neighborhood of `v` within `S`: all `u ∈ S \ {v}` not adjacent to `v`. -/
def nonNbrsIn {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (S.erase v).filter fun u => !(G.adj v u)

/-- `nbrsIn G S v` is a subset of `S.erase v`. -/
theorem nbrsIn_subset_erase {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) (v : Fin n) :
    nbrsIn G S v ⊆ S.erase v :=
  Finset.filter_subset _ _

/-- `nonNbrsIn G S v` is a subset of `S.erase v`. -/
theorem nonNbrsIn_subset_erase {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) (v : Fin n) :
    nonNbrsIn G S v ⊆ S.erase v :=
  Finset.filter_subset _ _

/-- When `v ∈ S`, `nbrsIn G S v` has strictly fewer elements than `S`. -/
theorem nbrsIn_card_lt {n : Nat} (G : BHGraph n) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) : (nbrsIn G S v).card < S.card := by
  have hsub : nbrsIn G S v ⊆ S.erase v := nbrsIn_subset_erase G S v
  have hle : (nbrsIn G S v).card ≤ (S.erase v).card := Finset.card_le_card hsub
  have her : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- When `v ∈ S`, `nonNbrsIn G S v` has strictly fewer elements than `S`. -/
theorem nonNbrsIn_card_lt {n : Nat} (G : BHGraph n) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) : (nonNbrsIn G S v).card < S.card := by
  have hsub : nonNbrsIn G S v ⊆ S.erase v := nonNbrsIn_subset_erase G S v
  have hle : (nonNbrsIn G S v).card ≤ (S.erase v).card := Finset.card_le_card hsub
  have her : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- Exact partition size identity: `(nbrsIn G S v).card + (nonNbrsIn G S v).card + 1 = S.card`
whenever `v ∈ S`. -/
theorem nbrsIn_card_add_nonNbrsIn_card {n : Nat} (G : BHGraph n) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) : (nbrsIn G S v).card + (nonNbrsIn G S v).card + 1 = S.card := by
  have hdisj : Disjoint (nbrsIn G S v) (nonNbrsIn G S v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [nbrsIn, nonNbrsIn, Finset.mem_filter, Bool.not_eq_true'] at hu1 hu2
    rw [hu1.2] at hu2
    cases hu2.2
  have hunion : nbrsIn G S v ∪ nonNbrsIn G S v = S.erase v := by
    ext u
    simp only [nbrsIn, nonNbrsIn, Finset.mem_union, Finset.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
    · intro hmem
      cases hadj : G.adj v u with
      | true => exact Or.inl ⟨hmem, rfl⟩
      | false => exact Or.inr ⟨hmem, rfl⟩
  have hpart : (nbrsIn G S v).card + (nonNbrsIn G S v).card = (S.erase v).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have her : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- Inserting `v` into any clique `C ⊆ nbrsIn G S v` yields a clique. -/
theorem isClique_insert_nbrsIn {n : Nat} {G : BHGraph n} {S C : Finset (Fin n)} {v : Fin n}
    (hsub : C ⊆ nbrsIn G S v) (hC : IsClique G C) : IsClique G (insert v C) := by
  intro x hx y hy hne
  rcases Finset.mem_insert.mp hx with rfl | hx' <;>
    rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact absurd rfl hne
  · have hmem := Finset.mem_filter.mp (hsub hy')
    exact hmem.2
  · have hmem := Finset.mem_filter.mp (hsub hx')
    rw [G.symm]
    exact hmem.2
  · exact hC x hx' y hy' hne

/-- Inserting `v` into any independent set `I ⊆ nonNbrsIn G S v` yields an independent set. -/
theorem isIndepSet_insert_nonNbrsIn {n : Nat} {G : BHGraph n} {S I : Finset (Fin n)} {v : Fin n}
    (hsub : I ⊆ nonNbrsIn G S v) (hI : IsIndepSet G I) : IsIndepSet G (insert v I) := by
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with rfl | hx' <;>
    rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact G.irrefl _
  · have hmem := Finset.mem_filter.mp (hsub hy')
    simpa using hmem.2
  · have hmem := Finset.mem_filter.mp (hsub hx')
    rw [G.symm]
    simpa using hmem.2
  · exact hI x hx' y hy'

/-- Constructive Erdős–Szekeres recursive splitting algorithm `ramseySplit G S`: picks the
smallest vertex `v ∈ S`, recurses on `N(v) ∩ S` and `N̄(v) ∩ S`, and returns `(C, I)` where `C`
is the larger clique among `{v} ∪ C₁` and `C₂` and `I` is the larger independent set among `I₁`
and `{v} ∪ I₂`. -/
def ramseySplit {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  if h : S.Nonempty then
    let v := S.min' h
    let N := nbrsIn G S v
    let M := nonNbrsIn G S v
    let r1 := ramseySplit G N
    let r2 := ramseySplit G M
    let C1 := insert v r1.1
    let C := if r2.1.card ≤ C1.card then C1 else r2.1
    let I2 := insert v r2.2
    let I := if I2.card ≤ r1.2.card then r1.2 else I2
    (C, I)
  else
    (∅, ∅)
termination_by S.card
decreasing_by
  · exact nbrsIn_card_lt G (S.min'_mem h)
  · exact nonNbrsIn_card_lt G (S.min'_mem h)

/-- Recursive call counter for `ramseySplit G S`. -/
def ramseySplitCalls {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : Nat :=
  if h : S.Nonempty then
    let v := S.min' h
    1 + ramseySplitCalls G (nbrsIn G S v) + ramseySplitCalls G (nonNbrsIn G S v)
  else
    1
termination_by S.card
decreasing_by
  · exact nbrsIn_card_lt G (S.min'_mem h)
  · exact nonNbrsIn_card_lt G (S.min'_mem h)

/-- Elementary adjacency-query cost counter for `ramseySplit G S` (each split inspects
`S.card - 1` pairs `(v, u)` to partition `S.erase v`). -/
def ramseySplitWork {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : Nat :=
  if h : S.Nonempty then
    let v := S.min' h
    (S.card - 1) + ramseySplitWork G (nbrsIn G S v) + ramseySplitWork G (nonNbrsIn G S v)
  else
    0
termination_by S.card
decreasing_by
  · exact nbrsIn_card_lt G (S.min'_mem h)
  · exact nonNbrsIn_card_lt G (S.min'_mem h)

/-- Base case: `ramseySplit G ∅ = (∅, ∅)`. -/
theorem ramseySplit_empty {n : Nat} (G : BHGraph n) :
    ramseySplit G ∅ = (∅, ∅) := by
  rw [ramseySplit]
  simp

/-! ## Section 3: Exact Binomial, Logarithmic, Product, & Complexity Bounds -/

/-- Monotonicity of `Nat.choose (a + b) a` in both coordinates `a` and `b`. -/
theorem choose_add_mono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.choose (a₁ + b₁) a₁ ≤ Nat.choose (a₂ + b₂) a₂ := by
  have hright : ∀ a b₁ b₂ : Nat, b₁ ≤ b₂ → Nat.choose (a + b₁) a ≤ Nat.choose (a + b₂) a := by
    intro a b₁ b₂ hle
    exact Nat.choose_le_choose a (by omega)
  have hleft : ∀ a₁ a₂ b : Nat, a₁ ≤ a₂ → Nat.choose (a₁ + b) a₁ ≤ Nat.choose (a₂ + b) a₂ := by
    intro a₁ a₂ b hle
    rw [Nat.choose_symm_add, Nat.choose_symm_add]
    exact Nat.choose_le_choose b (by omega)
  exact (hleft a₁ a₂ b₁ ha).trans (hright a₂ b₁ b₂ hb)

/-- Exact combined invariant for `ramseySplit G S`: subset inclusion, clique/independent-set
validity, nonemptiness on nonempty inputs, and `S.card + 1 ≤ Nat.choose (C.card + I.card) C.card`. -/
theorem ramseySplit_spec_aux {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      let r := ramseySplit G S
      r.1 ⊆ S ∧ r.2 ⊆ S ∧ IsClique G r.1 ∧ IsIndepSet G r.2 ∧
      (S.Nonempty → 1 ≤ r.1.card ∧ 1 ≤ r.2.card) ∧
      S.card + 1 ≤ Nat.choose (r.1.card + r.2.card) r.1.card := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · have hltN : (nbrsIn G S (S.min' h)).card < m := by
          rw [← hm]; exact nbrsIn_card_lt G (S.min'_mem h)
        have hltM : (nonNbrsIn G S (S.min' h)).card < m := by
          rw [← hm]; exact nonNbrsIn_card_lt G (S.min'_mem h)
        obtain ⟨hN1, hN2, hNc, hNi, _, hNch⟩ :=
          ih _ hltN (nbrsIn G S (S.min' h)) rfl
        obtain ⟨hM1, hM2, hMc, hMi, _, hMch⟩ :=
          ih _ hltM (nonNbrsIn G S (S.min' h)) rfl
        set v := S.min' h
        set N := nbrsIn G S v
        set M := nonNbrsIn G S v
        set r1 := ramseySplit G N
        set r2 := ramseySplit G M
        set C1 := insert v r1.1
        set I2 := insert v r2.2
        have hv_mem : v ∈ S := S.min'_mem h
        have hv_not_r1 : v ∉ r1.1 := fun hmem =>
          (Finset.mem_erase.mp (nbrsIn_subset_erase G S v (hN1 hmem))).1 rfl
        have hv_not_r2 : v ∉ r2.2 := fun hmem =>
          (Finset.mem_erase.mp (nonNbrsIn_subset_erase G S v (hM2 hmem))).1 rfl
        have hC1_card : C1.card = r1.1.card + 1 := Finset.card_insert_of_notMem hv_not_r1
        have hI2_card : I2.card = r2.2.card + 1 := Finset.card_insert_of_notMem hv_not_r2
        have hC1_sub : C1 ⊆ S := Finset.insert_subset_iff.mpr
          ⟨hv_mem, hN1.trans ((nbrsIn_subset_erase G S v).trans (Finset.erase_subset v S))⟩
        have hM1_sub : r2.1 ⊆ S :=
          hM1.trans ((nonNbrsIn_subset_erase G S v).trans (Finset.erase_subset v S))
        have hN2_sub : r1.2 ⊆ S :=
          hN2.trans ((nbrsIn_subset_erase G S v).trans (Finset.erase_subset v S))
        have hI2_sub : I2 ⊆ S := Finset.insert_subset_iff.mpr
          ⟨hv_mem, hM2.trans ((nonNbrsIn_subset_erase G S v).trans (Finset.erase_subset v S))⟩
        have hC1_cliq : IsClique G C1 := isClique_insert_nbrsIn hN1 hNc
        have hI2_ind : IsIndepSet G I2 := isIndepSet_insert_nonNbrsIn hM2 hMi
        let C := if r2.1.card ≤ C1.card then C1 else r2.1
        let I := if I2.card ≤ r1.2.card then r1.2 else I2
        have hC_sub : C ⊆ S := by
          dsimp only [C]; split_ifs <;> assumption
        have hI_sub : I ⊆ S := by
          dsimp only [I]; split_ifs <;> assumption
        have hC_cliq : IsClique G C := by
          dsimp only [C]; split_ifs <;> assumption
        have hI_ind : IsIndepSet G I := by
          dsimp only [I]; split_ifs <;> assumption
        have hC_ge1 : r1.1.card + 1 ≤ C.card := by
          dsimp only [C]; split_ifs with hle <;> omega
        have hC_ge2 : r2.1.card ≤ C.card := by
          dsimp only [C]; split_ifs with hle <;> omega
        have hI_ge1 : r1.2.card ≤ I.card := by
          dsimp only [I]; split_ifs with hle <;> omega
        have hI_ge2 : r2.2.card + 1 ≤ I.card := by
          dsimp only [I]; split_ifs with hle <;> omega
        have hC_pos : 1 ≤ C.card := by omega
        have hI_pos : 1 ≤ I.card := by omega
        have hpart := nbrsIn_card_add_nonNbrsIn_card G hv_mem
        have hc1 : Nat.choose (r1.1.card + r1.2.card) r1.1.card ≤
            Nat.choose ((C.card - 1) + I.card) (C.card - 1) :=
          choose_add_mono (by omega) hI_ge1
        have hc2 : Nat.choose (r2.1.card + r2.2.card) r2.1.card ≤
            Nat.choose (C.card + (I.card - 1)) C.card :=
          choose_add_mono hC_ge2 (by omega)
        have hpascal : Nat.choose ((C.card - 1) + I.card) (C.card - 1) +
            Nat.choose (C.card + (I.card - 1)) C.card =
            Nat.choose (C.card + I.card) C.card := by
          obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C.card ≠ 0)
          obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : I.card ≠ 0)
          rw [hc', hi']
          have h1 : Nat.succ c' - 1 + Nat.succ i' = c' + i' + 1 := by omega
          have h2 : Nat.succ c' + (Nat.succ i' - 1) = c' + i' + 1 := by omega
          have h3 : Nat.succ c' + Nat.succ i' = (c' + i' + 1) + 1 := by omega
          have h4 : Nat.succ c' - 1 = c' := by omega
          rw [h1, h2, h3, h4]
          exact (Nat.choose_succ_succ (c' + i' + 1) c').symm
        have hbin : S.card + 1 ≤ Nat.choose (C.card + I.card) C.card := by
          rw [← hpascal]
          have hs : S.card + 1 = (N.card + 1) + (M.card + 1) := by
            dsimp only [N, M, v] at *
            omega
          rw [hs]
          exact Nat.add_le_add (hNch.trans hc1) (hMch.trans hc2)
        have hreq : ramseySplit G S = (C, I) := by
          rw [ramseySplit]
          split_ifs
          rfl
        rw [hreq]
        exact ⟨hC_sub, hI_sub, hC_cliq, hI_ind, fun _ => ⟨hC_pos, hI_pos⟩, hbin⟩
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [ramseySplit_empty]
        refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, isClique_empty G, isIndepSet_empty G,
          fun hne => absurd hne (Finset.not_nonempty_empty), by simp⟩

/-- Subset inclusion for `ramseySplit G S`. -/
theorem ramseySplit_subset {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    (ramseySplit G S).1 ⊆ S ∧ (ramseySplit G S).2 ⊆ S :=
  let h := ramseySplit_spec_aux G S.card S rfl
  ⟨h.1, h.2.1⟩

/-- The first output of `ramseySplit G S` is a valid clique. -/
theorem ramseySplit_isClique {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    IsClique G (ramseySplit G S).1 :=
  (ramseySplit_spec_aux G S.card S rfl).2.2.1

/-- The second output of `ramseySplit G S` is a valid independent set. -/
theorem ramseySplit_isIndepSet {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    IsIndepSet G (ramseySplit G S).2 :=
  (ramseySplit_spec_aux G S.card S rfl).2.2.2.1

/-- On a nonempty vertex set `S`, both outputs of `ramseySplit G S` have cardinality `≥ 1`. -/
theorem ramseySplit_nonempty_pos {n : Nat} (G : BHGraph n) {S : Finset (Fin n)}
    (hS : S.Nonempty) : 1 ≤ (ramseySplit G S).1.card ∧ 1 ≤ (ramseySplit G S).2.card :=
  (ramseySplit_spec_aux G S.card S rfl).2.2.2.2.1 hS

/-- Exact Erdős–Szekeres binomial guarantee for `ramseySplit G S`:
`S.card + 1 ≤ Nat.choose (C.card + I.card) C.card`. -/
theorem ramseySplit_choose_bound {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    S.card + 1 ≤ Nat.choose ((ramseySplit G S).1.card + (ramseySplit G S).2.card)
      (ramseySplit G S).1.card :=
  (ramseySplit_spec_aux G S.card S rfl).2.2.2.2.2

/-- Erdős–Szekeres off-diagonal threshold form (`s = C.card + 1`, `t = I.card + 1`):
`S.card < Nat.choose (s + t - 2) (s - 1)`. -/
theorem ramseySplit_erdos_szekeres_bound {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    let C := (ramseySplit G S).1
    let I := (ramseySplit G S).2
    let s := C.card + 1
    let t := I.card + 1
    S.card < Nat.choose (s + t - 2) (s - 1) := by
  have h := ramseySplit_choose_bound G S
  have h1 : (ramseySplit G S).1.card + 1 + ((ramseySplit G S).2.card + 1) - 2 =
      (ramseySplit G S).1.card + (ramseySplit G S).2.card := by omega
  have h2 : (ramseySplit G S).1.card + 1 - 1 = (ramseySplit G S).1.card := by omega
  dsimp only
  rw [h1, h2]
  omega

/-- Elementary binomial upper bound `Nat.choose m k ≤ 2 ^ (m - 1)` for all `1 ≤ m`. -/
theorem choose_le_two_pow_pred : ∀ (m k : Nat), 1 ≤ m → Nat.choose m k ≤ 2 ^ (m - 1)
  | 0, _, hm => by omega
  | 1, k, _ => by
      cases k with
      | zero => decide
      | succ k' =>
          cases k' with
          | zero => decide
          | succ k'' =>
              rw [Nat.choose_eq_zero_of_lt (by omega)]
              exact Nat.zero_le _
  | m + 2, 0, _ => by
      simp only [Nat.choose_zero_right]
      exact Nat.one_le_pow _ _ (by decide)
  | m + 2, k + 1, _ => by
      rw [Nat.choose_succ_succ]
      have h1 := choose_le_two_pow_pred (m + 1) k (by omega)
      have h2 := choose_le_two_pow_pred (m + 1) (k + 1) (by omega)
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1] at h1 h2
      rw [hsub2, Nat.pow_succ]
      change Nat.choose (m + 1) k + Nat.choose (m + 1) (k + 1) ≤ 2 ^ m * 2
      omega

/-- Natural-number logarithmic bound for `ramseySplit`: on any nonempty `S`,
`Nat.log 2 S.card + 2 ≤ C.card + I.card`. -/
theorem ramseySplit_sum_log_nat {n : Nat} (G : BHGraph n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    Nat.log 2 S.card + 2 ≤ (ramseySplit G S).1.card + (ramseySplit G S).2.card := by
  obtain ⟨hCpos, hIpos⟩ := ramseySplit_nonempty_pos G hS
  have hbin := ramseySplit_choose_bound G S
  have hle := choose_le_two_pow_pred ((ramseySplit G S).1.card + (ramseySplit G S).2.card)
    (ramseySplit G S).1.card (by omega)
  have hpow : S.card < 2 ^ ((ramseySplit G S).1.card + (ramseySplit G S).2.card - 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self S.card) (hbin.trans hle)
  have hlog : Nat.log 2 S.card < (ramseySplit G S).1.card + (ramseySplit G S).2.card - 1 := by
    by_contra hge
    have hle_log : (ramseySplit G S).1.card + (ramseySplit G S).2.card - 1 ≤ Nat.log 2 S.card :=
      Nat.le_of_not_lt hge
    have hpow2 : 2 ^ ((ramseySplit G S).1.card + (ramseySplit G S).2.card - 1) ≤ 2 ^ Nat.log 2 S.card :=
      Nat.pow_le_pow_right (by decide) hle_log
    have hself : 2 ^ Nat.log 2 S.card ≤ S.card :=
      Nat.pow_log_le_self 2 (Finset.card_pos.mpr hS).ne'
    omega
  omega

/-- Real base-2 logarithmic bound for `ramseySplit`: on any nonempty `S`,
`Real.logb 2 S.card + 1 < C.card + I.card`. -/
theorem ramseySplit_sum_log_real {n : Nat} (G : BHGraph n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    Real.logb 2 (S.card : ℝ) + 1 <
      ((ramseySplit G S).1.card : ℝ) + ((ramseySplit G S).2.card : ℝ) := by
  obtain ⟨hCpos, hIpos⟩ := ramseySplit_nonempty_pos G hS
  have hbin := ramseySplit_choose_bound G S
  have hle := choose_le_two_pow_pred ((ramseySplit G S).1.card + (ramseySplit G S).2.card)
    (ramseySplit G S).1.card (by omega)
  have hpow : (S.card : ℝ) <
      (2 : ℝ) ^ (((ramseySplit G S).1.card + (ramseySplit G S).2.card - 1 : Nat) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self S.card) (hbin.trans hle)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hlog := (Real.logb_lt_iff_lt_rpow (b := 2) (by norm_num) hSpos).mpr hpow
  have hcast : (((ramseySplit G S).1.card + (ramseySplit G S).2.card - 1 : Nat) : ℝ) =
      ((ramseySplit G S).1.card : ℝ) + ((ramseySplit G S).2.card : ℝ) - 1 := by
    have hsum : 1 ≤ (ramseySplit G S).1.card + (ramseySplit G S).2.card := by omega
    rw [Nat.cast_sub hsum, Nat.cast_add, Nat.cast_one]
  rw [hcast] at hlog
  linarith

/-- Elementary real bound `Real.exp 1 ≤ 4`. -/
theorem real_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2)
          ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsq]
  nlinarith

/-- For every `k ≥ 1`, `(k + 1) ^ k ≤ 4 * k ^ k`. -/
theorem succ_pow_le_four_mul_pow {k : Nat} (hk : 1 ≤ k) : (k + 1) ^ k ≤ 4 * k ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hadd : (1 : ℝ) + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have hnonneg : (0 : ℝ) ≤ 1 + 1 / (k : ℝ) := by positivity
  have hpow : ((1 : ℝ) + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ hnonneg hadd k
  have hexp : (Real.exp (1 / (k : ℝ))) ^ k = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hdiv : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp
  rw [hexp] at hpow
  have hle4 : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ 4 := by
    rw [hdiv]
    exact hpow.trans real_exp_one_le_four
  rw [div_pow] at hle4
  have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hkpos k
  have hreal : ((k : ℝ) + 1) ^ k ≤ 4 * (k : ℝ) ^ k := (div_le_iff₀ hkpow_pos).mp hle4
  exact_mod_cast hreal

/-- Elementary Stirling-free bound `k ^ k ≤ 4 ^ k * Nat.factorial k` for all `k`. -/
theorem pow_le_four_pow_mul_factorial : ∀ k : Nat, k ^ k ≤ 4 ^ k * Nat.factorial k
  | 0 => by decide
  | k + 1 => by
      by_cases hk : k = 0
      · subst hk; decide
      · have ih := pow_le_four_pow_mul_factorial k
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hs := succ_pow_le_four_mul_pow hk1
        calc (k + 1) ^ (k + 1)
            = (k + 1) * (k + 1) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ (k + 1) * (4 * k ^ k) := Nat.mul_le_mul_left _ hs
          _ ≤ (k + 1) * (4 * (4 ^ k * Nat.factorial k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = 4 ^ (k + 1) * Nat.factorial (k + 1) := by
              rw [Nat.pow_succ, Nat.factorial_succ]
              ring

/-- Elementary bound `Nat.choose (c + k) k * k ^ k ≤ 4 ^ k * (c + k) ^ k`. -/
theorem choose_mul_pow_le_four_pow (c k : Nat) :
    Nat.choose (c + k) k * k ^ k ≤ 4 ^ k * (c + k) ^ k := by
  have hdesc : Nat.choose (c + k) k * Nat.factorial k ≤ (c + k) ^ k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (c + k) k
  calc Nat.choose (c + k) k * k ^ k
      ≤ Nat.choose (c + k) k * (4 ^ k * Nat.factorial k) :=
        Nat.mul_le_mul_left _ (pow_le_four_pow_mul_factorial k)
    _ = 4 ^ k * (Nat.choose (c + k) k * Nat.factorial k) := by ring
    _ ≤ 4 ^ k * (c + k) ^ k := Nat.mul_le_mul_left _ hdesc

/-- For all `n ≥ 4`, `(n + 1) ^ 2 ≤ 2 * 2 ^ n`. -/
theorem nat_succ_sq_le_two_mul_two_pow : ∀ n : Nat, 4 ≤ n → (n + 1) ^ 2 ≤ 2 * 2 ^ n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, hn => by omega
  | 3, hn => by omega
  | 4, _ => by decide
  | n + 5, _ => by
      have ih := nat_succ_sq_le_two_mul_two_pow (n + 4) (by omega)
      rw [show n + 5 = (n + 4) + 1 by rfl, Nat.pow_succ 2 (n + 4)]
      nlinarith

/-- For all real `x ≥ 4`, `x ^ 2 ≤ 2 * (2 : ℝ) ^ x`. -/
theorem real_sq_le_two_mul_two_rpow {x : ℝ} (hx : 4 ≤ x) : x ^ 2 ≤ 2 * (2 : ℝ) ^ x := by
  let m := Nat.floor x
  have hm4 : 4 ≤ m := Nat.le_floor (by exact_mod_cast hx)
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnat : ((m + 1 : Nat) : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ m := by
    exact_mod_cast nat_succ_sq_le_two_mul_two_pow m hm4
  have h1 : x ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith
  have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmx
  push_cast at hnat
  linarith

/-- Symmetric binomial trade-off: whenever `c ≥ 1`, `k ≥ 1`, `L ≥ 1`, and
`(2 : ℝ) ^ L ≤ (Nat.choose (c + k) c : ℝ)`, we have `L ^ 2 ≤ 16 * (c : ℝ) * (k : ℝ)`. -/
theorem choose_ge_two_pow_mul_ge {c k : Nat} {L : ℝ} (hc : 1 ≤ c) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hbin : (2 : ℝ) ^ L ≤ (Nat.choose (c + k) c : ℝ)) :
    L ^ 2 ≤ 16 * (c : ℝ) * (k : ℝ) := by
  have one_branch :
      ∀ {a b : Nat}, 1 ≤ a → 1 ≤ b → (b : ℝ) < L / 4 →
        (2 : ℝ) ^ L ≤ (Nat.choose (a + b) b : ℝ) →
        L ^ 2 ≤ 16 * (a : ℝ) * (b : ℝ) := by
    intro a b ha hb hblt hbin'
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hch : (Nat.choose (a + b) b : ℝ) * (b : ℝ) ^ b ≤
        (4 : ℝ) ^ b * ((a : ℝ) + (b : ℝ)) ^ b := by
      exact_mod_cast choose_mul_pow_le_four_pow a b
    have hpowL : (2 : ℝ) ^ L = ((2 : ℝ) ^ (L / (b : ℝ))) ^ b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      field_simp
    have h2b_le : ((2 : ℝ) ^ (L / (b : ℝ))) ^ b ≤
        (4 * ((a : ℝ) + (b : ℝ)) / (b : ℝ)) ^ b := by
      have h1 : (2 : ℝ) ^ L * (b : ℝ) ^ b ≤ (4 : ℝ) ^ b * ((a : ℝ) + (b : ℝ)) ^ b :=
        (mul_le_mul_of_nonneg_right hbin' (by positivity)).trans hch
      have h2 : ((2 : ℝ) ^ (L / (b : ℝ))) ^ b * (b : ℝ) ^ b ≤
          (4 * ((a : ℝ) + (b : ℝ))) ^ b := by
        rw [← hpowL, mul_pow]
        exact h1
      have hdiv : ((2 : ℝ) ^ (L / (b : ℝ))) ^ b ≤
          (4 * ((a : ℝ) + (b : ℝ))) ^ b / (b : ℝ) ^ b :=
        (le_div_iff₀ (pow_pos hbpos b)).mpr h2
      rwa [← div_pow] at hdiv
    have hbase : (2 : ℝ) ^ (L / (b : ℝ)) ≤ 4 * ((a : ℝ) + (b : ℝ)) / (b : ℝ) := by
      by_contra hgt
      have hlt : 4 * ((a : ℝ) + (b : ℝ)) / (b : ℝ) < (2 : ℝ) ^ (L / (b : ℝ)) :=
        lt_of_not_ge hgt
      have hpow_lt := pow_lt_pow_left₀ hlt (by positivity) (by omega : b ≠ 0)
      linarith
    set x := L / (b : ℝ)
    have hx4 : 4 < x := by
      dsimp only [x]
      exact (lt_div_iff₀ hbpos).mpr (by linarith)
    have hsq := real_sq_le_two_mul_two_rpow hx4.le
    have h4x : (4 : ℝ) * ((a : ℝ) + (b : ℝ)) / (b : ℝ) = 4 * ((a : ℝ) / (b : ℝ) + 1) := by
      field_simp
    rw [h4x] at hbase
    have hfrac : (2 : ℝ) ^ x - 4 ≤ 4 * ((a : ℝ) / (b : ℝ)) := by linarith
    have hx16 : 16 ≤ x ^ 2 := by nlinarith
    have hquad : x ^ 2 ≤ 16 * ((a : ℝ) / (b : ℝ)) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hquad (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ 2)
    have hL_eq : x ^ 2 * (b : ℝ) ^ 2 = L ^ 2 := by
      dsimp only [x]
      field_simp
    have hR_eq : 16 * ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ 2 = 16 * (a : ℝ) * (b : ℝ) := by
      field_simp
    rw [hL_eq, hR_eq] at hmul
    exact hmul
  by_cases hkc : (k : ℝ) < L / 4
  · rw [Nat.choose_symm_add] at hbin
    exact one_branch hc hk hkc hbin
  · by_cases hcc : (c : ℝ) < L / 4
    · rw [Nat.add_comm c k] at hbin
      have hres := one_branch hk hc hcc hbin
      linarith
    · have h1 : L / 4 ≤ (c : ℝ) := le_of_not_gt hcc
      have h2 : L / 4 ≤ (k : ℝ) := le_of_not_gt hkc
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith

/-- Quadratic product bound for `ramseySplit`: whenever `2 ≤ S.card`,
`(Real.logb 2 S.card) ^ 2 ≤ 16 * C.card * I.card`. -/
theorem ramseySplit_prod_log_real {n : Nat} (G : BHGraph n) {S : Finset (Fin n)}
    (hS2 : 2 ≤ S.card) :
    (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
      16 * ((ramseySplit G S).1.card : ℝ) * ((ramseySplit G S).2.card : ℝ) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hCpos, hIpos⟩ := ramseySplit_nonempty_pos G hSne
  have hbin := ramseySplit_choose_bound G S
  set L := Real.logb 2 (S.card : ℝ)
  have hS_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  have hL1 : 1 ≤ L := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hS_real
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hpowL : (2 : ℝ) ^ L = (S.card : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hbin_real : (2 : ℝ) ^ L ≤
      (Nat.choose ((ramseySplit G S).1.card + (ramseySplit G S).2.card)
        (ramseySplit G S).1.card : ℝ) := by
    rw [hpowL]
    exact_mod_cast (by omega : S.card ≤ Nat.choose
      ((ramseySplit G S).1.card + (ramseySplit G S).2.card) (ramseySplit G S).1.card)
  exact choose_ge_two_pow_mul_ge hCpos hIpos hL1 hbin_real

/-- Exact recursive call count `ramseySplitCalls G S = 2 * S.card + 1`. -/
theorem ramseySplitCalls_eq {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      ramseySplitCalls G S = 2 * S.card + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · have hltN : (nbrsIn G S (S.min' h)).card < m := by
          rw [← hm]; exact nbrsIn_card_lt G (S.min'_mem h)
        have hltM : (nonNbrsIn G S (S.min' h)).card < m := by
          rw [← hm]; exact nonNbrsIn_card_lt G (S.min'_mem h)
        have ihN := ih _ hltN (nbrsIn G S (S.min' h)) rfl
        have ihM := ih _ hltM (nonNbrsIn G S (S.min' h)) rfl
        have hpart := nbrsIn_card_add_nonNbrsIn_card G (S.min'_mem h)
        rw [ramseySplitCalls]
        split_ifs
        dsimp only
        rw [ihN, ihM]
        omega
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [ramseySplitCalls]
        simp

/-- Quadratic adjacency-query bound `ramseySplitWork G S ≤ S.card * (S.card - 1) / 2`. -/
theorem ramseySplitWork_le_choose2 {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      ramseySplitWork G S ≤ S.card * (S.card - 1) / 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · have hltN : (nbrsIn G S (S.min' h)).card < m := by
          rw [← hm]; exact nbrsIn_card_lt G (S.min'_mem h)
        have hltM : (nonNbrsIn G S (S.min' h)).card < m := by
          rw [← hm]; exact nonNbrsIn_card_lt G (S.min'_mem h)
        have ihN := ih _ hltN (nbrsIn G S (S.min' h)) rfl
        have ihM := ih _ hltM (nonNbrsIn G S (S.min' h)) rfl
        have hpart := nbrsIn_card_add_nonNbrsIn_card G (S.min'_mem h)
        rw [ramseySplitWork]
        split_ifs
        set a := (nbrsIn G S (S.min' h)).card
        set b := (nonNbrsIn G S (S.min' h)).card
        have halg : 2 * ((S.card - 1) + ramseySplitWork G (nbrsIn G S (S.min' h)) +
            ramseySplitWork G (nonNbrsIn G S (S.min' h))) ≤ S.card * (S.card - 1) := by
          have ha2 : 2 * (a * (a - 1) / 2) ≤ a * (a - 1) := Nat.mul_div_le _ 2
          have hb2 : 2 * (b * (b - 1) / 2) ≤ b * (b - 1) := Nat.mul_div_le _ 2
          have hS1 : S.card - 1 = a + b := by
            change S.card - 1 = (nbrsIn G S (S.min' h)).card + (nonNbrsIn G S (S.min' h)).card
            omega
          have h1 : a * (a - 1) + b * (b - 1) ≤ (a + b) * (a + b - 1) := by
            by_cases ha0 : a = 0
            · rw [ha0]; simp
            · by_cases hb0 : b = 0
              · rw [hb0]; simp
              · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
                have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
                have hle1 : a - 1 ≤ a + b - 1 := by omega
                have hle2 : b - 1 ≤ a + b - 1 := by omega
                calc a * (a - 1) + b * (b - 1)
                    ≤ a * (a + b - 1) + b * (a + b - 1) :=
                      Nat.add_le_add (Nat.mul_le_mul_left a hle1) (Nat.mul_le_mul_left b hle2)
                  _ = (a + b) * (a + b - 1) := by ring
          have h2 : 2 * (a + b) + (a + b) * (a + b - 1) = (a + b + 1) * (a + b) := by
            rcases Nat.eq_zero_or_pos (a + b) with hab0 | hab1
            · rw [hab0]
            · zify [hab1]; ring
          have hle_work : (S.card - 1) + ramseySplitWork G (nbrsIn G S (S.min' h)) +
              ramseySplitWork G (nonNbrsIn G S (S.min' h)) ≤
              (a + b) + a * (a - 1) / 2 + b * (b - 1) / 2 := by
            rw [← hS1]
            exact Nat.add_le_add (Nat.add_le_add_left ihN _) ihM
          calc 2 * ((S.card - 1) + ramseySplitWork G (nbrsIn G S (S.min' h)) +
                  ramseySplitWork G (nonNbrsIn G S (S.min' h)))
              ≤ 2 * ((a + b) + a * (a - 1) / 2 + b * (b - 1) / 2) := Nat.mul_le_mul_left 2 hle_work
            _ = 2 * (a + b) + 2 * (a * (a - 1) / 2) + 2 * (b * (b - 1) / 2) := by ring
            _ ≤ 2 * (a + b) + a * (a - 1) + b * (b - 1) := by omega
            _ ≤ 2 * (a + b) + (a + b) * (a + b - 1) := by omega
            _ = (a + b + 1) * (a + b) := h2
            _ = S.card * (S.card - 1) := by
                have hs_eq : S.card = a + b + 1 := by
                  change S.card = (nbrsIn G S (S.min' h)).card + (nonNbrsIn G S (S.min' h)).card + 1
                  omega
                rw [← hs_eq, hS1]
        have hdiv := Nat.div_le_div_right halg (c := 2)
        have hm2 : 0 < (2 : Nat) := by decide
        rw [Nat.mul_div_right _ hm2] at hdiv
        exact hdiv
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [ramseySplitWork]
        simp

/-- Polynomial-time query bound `ramseySplitWork G S ≤ S.card ^ 2`. -/
theorem ramseySplitWork_le_sq {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    ramseySplitWork G S ≤ S.card ^ 2 := by
  have h1 := ramseySplitWork_le_choose2 G S.card S rfl
  have h2 : S.card * (S.card - 1) / 2 ≤ S.card * (S.card - 1) := Nat.div_le_self _ 2
  have h3 : S.card * (S.card - 1) ≤ S.card * S.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [Nat.pow_two]
  exact h1.trans (h2.trans h3)

end PNP.BH92RamseySubgraphCore
