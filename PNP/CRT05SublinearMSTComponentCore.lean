/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sublinear-Time Minimum Spanning Tree Weight & Component Estimation (`CRT '05` & `BKM '14`)

This module formalizes the combinatorial and probabilistic core of sublinear-time Minimum Spanning
Tree (MST) and Minimum Spanning Forest (MSF) weight estimation in bounded-degree / bounded-weight
graphs, due to Bernard Chazelle, Ronitt Rubinfeld, and Luca Trevisan (*SIAM J. Comput.*
34(6):1370–1379, 2005, `doi:10.1137/S0097539702403244`), together with the per-level connected-
component estimation sharpening of Petra Berenbrink, Bruce Krayenhoff, and Frederik Mallmann-Trenn
(*Inform. Process. Lett.* 114(11):639–642, 2014, `doi:10.1016/j.ipl.2014.05.008`):

1. **Constructive Undirected Reachability, Component Partitions, & Forest Matroid Rank (`Section 1`):**
   - Defines weighted undirected edges `WEdge n` on `Fin n`, inductive undirected reachability
     `Reachable E u v`, and executable `n`-step breadth-first component closure `compOf E u`,
     proving `v ∈ compOf E u ↔ Reachable E u v` with zero `Classical.choice`.
   - Proves the exact single-edge component-merge dichotomy (`numComponents_insert_of_reachable`
     and `numComponents_insert_of_not_reachable`), universal rank lower bound
     `n ≤ F.card + numComponents F`, and exact forest characterization
     `IsForest F ↔ F.card + numComponents F = n` with hereditary subset closure.
   - Implements executable Kruskal greedy forest construction `kruskalMSF` and proves global MSF
     optimality over all spanning forests (`kruskalMSF_le_spanningForest`).

2. **Exact `CRT '05` Threshold-Subgraph MSF Identity & Three Mandatory Hypothesis Guards (`Section 2`):**
   - **General MSF Threshold Identity (`crt05_msf_threshold_identity`):** For every weighted graph
     `G` on `n` vertices whose edge weights satisfy `1 ≤ w(e) ≤ W` (`1 ≤ W`), every Minimum
     Spanning Forest `F` of `G` satisfies
     `(edgeSetWeight F : ℤ) = (n : ℤ) - (W : ℤ) * (numComponents G.edgeSet : ℤ)
       + ∑ k ∈ Finset.range (W - 1), (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ)`.
   - **Guard 1 — Connected `c(G) = 1` Specialization vs. `+W(c(G) - 1)` Disconnected Overcount:**
     When `numComponents G.edgeSet = 1`, `w(MST(G)) = n - W + ∑_{i=1}^{W-1} c(G^{(i)})`
     (`crt05_connected_mst_threshold_identity`). On disconnected graphs (`c(G) ≥ 2`), the unguarded
     connected formula strictly overcounts `w(MSF(G))` by **`+W · (c(G) - 1) > 0`**
     (`crt05_disconnected_overcount_slack`), verified at `+5` on a concrete `c(G) = 2, W = 5`
     instance (`witness_disconnected_overcount_plus_five`).
   - **Guard 2 — Positive-Weight `w(e) ≥ 1` Guard vs. `w = 0` Multiplicative Collapse:**
     Permitting `w(e) = 0` both breaks the `+n = c(G^{(0)})` layer-cake term (`w(MST) = 0` while
     `crtConnectedFormula = n - 1 > 0`) and collapses `(1 ± ε)`-multiplicative intervals (`ε < 1`)
     to disjoint `{0}` vs. `[1 - ε, ∞)`, forcing exact `0`-weight spanning-tree detection
     (`crt05_zero_weight_multiplicative_collapse`).
   - **Guard 3 — Non-Degenerate Weight `W ≥ 2` Guard vs. `W = 1` `0`-Query Collapse:**
     When `W = 1` and `c(G) = 1` (`1 ≤ w(e) ≤ 1`), `Finset.range (1 - 1) = ∅` and
     `w(MST(G)) = n - 1` identically with **`0` oracle queries** (`crt05_W_eq_one_zero_query_collapse`),
     explaining why `W ≥ 2` is mandatory for any `Ω(d W ε^{-2})` query lower bound.

3. **Reciprocal Component-Size Identity & Truncated-BFS Cutoff `B` Bias `≤ n / (B + 1)` (`Section 3`):**
   - Proves the exact reciprocal component-size identity
     `∑ v : Fin n, (1 : ℚ) / (compOf E v).card = numComponents E`
     (`reciprocal_component_size_sum_eq_numComponents`).
   - Defines the `B`-truncated local BFS estimator `truncRecip E B v` (`1 / |C(v)|` if `|C(v)| ≤ B`,
     else `0` upon reaching `B + 1` vertices), proves exact large-component bias representation
     `numComponents E - ∑_v truncRecip E B v = |{C ∈ components E | B + 1 ≤ |C|}|`, deduces the
     universal truncation bias bound **`0 ≤ c(H) - ∑_v truncRecip H B v ≤ n / (B + 1)`**
     (`truncated_bfs_bias_le_div_succ`), and proves exact tightness `= n / (B + 1)` when `H` splits
     into `k` components of size `B + 1` (`truncated_bfs_bias_tight_of_uniform_blocks`).

4. **`CRT '05` `O(d W ε^{-2} log(dW/ε))` Variance/Query Bound & `BKM '14` `O(d ε^{-2} log(1/ε))`
   Per-Level Sharpening (`Section 4`):**
   - Proves the joint level-vertex second-moment bound `𝔼[Z²] ≤ n · (W - 1) · 𝔼[Z]`, yielding
     `CRT '05`'s `O(W / ε²)` sample complexity and `O(d W ε^{-2} log(dW/ε))` query complexity.
   - Formalizes `BKM '14`'s dyadic halving BFS work-budget schedule (`Pr[budget = 2^j] = 2^{-j}`
     for `j = 0..L`), proving expected per-sample query work `∑_{j=0}^L 2^{-j} · (d · 2^j) = d(L + 1)`
     (free of `log d`) and strict improvement of `BKM '14` `O(d ε^{-2} log(1/ε))` over `CRT '05`'s
     single-level `O(d ε^{-2} log(d/ε))` whenever `d ≥ 2`, alongside choice-free `decide` witnesses
     (`Section 5`).

## Prior-Art Credit & Citations

- Bernard Chazelle, Ronitt Rubinfeld, and Luca Trevisan, *Approximating the Minimum Spanning Tree
  Weight in Sublinear Time*, *SIAM Journal on Computing* 34(6):1370–1379, 2005,
  `doi:10.1137/S0097539702403244`.
- Petra Berenbrink, Bruce Krayenhoff, and Frederik Mallmann-Trenn, *Estimating the number of
  connected components in sublinear time*, *Information Processing Letters* 114(11):639–642, 2014,
  `doi:10.1016/j.ipl.2014.05.008`.
- Contrasts sublinear `o(m)` MST weight estimation with exact comparison-based MSF (`Ω(m)`) and
  distributed `GHS` MST formalizations in https://github.com/cslib-community/cslib-frontier .
-/

set_option autoImplicit false

namespace PNP.CRT05SublinearMSTComponentCore

open scoped BigOperators

/-! ## Section 1: Constructive Undirected Reachability, Component Partitions, & Forests -/

/-- Weighted undirected edge on `n` vertices (`Fin n`) with integer weight `w : ℕ`. -/
structure WEdge (n : ℕ) where
  -- First endpoint vertex.
  u : Fin n
  -- Second endpoint vertex.
  v : Fin n
  -- Nonnegative integer edge weight.
  w : ℕ
  deriving DecidableEq, Repr

/-- Finite weighted undirected graph on `n` vertices presented by an explicit edge list. -/
structure WeightedGraph (n : ℕ) where
  -- Explicit list of weighted undirected edges.
  edges : List (WEdge n)
  deriving DecidableEq, Repr

/-- Underlying `Finset` of weighted edges of `G`. -/
def WeightedGraph.edgeSet {n : ℕ} (G : WeightedGraph n) : Finset (WEdge n) :=
  G.edges.toFinset

/-- Threshold edge subset `G^{(t)} = {e ∈ E | e.w ≤ t}` retaining edges of weight at most `t`. -/
def thresholdEdges {n : ℕ} (E : Finset (WEdge n)) (t : ℕ) : Finset (WEdge n) :=
  E.filter (fun e => e.w ≤ t)

/-- Total edge weight `∑_{e ∈ F} e.w` of a finite edge set `F`. -/
def edgeSetWeight {n : ℕ} (F : Finset (WEdge n)) : ℕ :=
  ∑ e ∈ F, e.w

/-- Boolean undirected single-step adjacency test between `x` and `y` in edge set `E`. -/
def adjEdge {n : ℕ} (E : Finset (WEdge n)) (x y : Fin n) : Bool :=
  decide (∃ e ∈ E, (e.u = x ∧ e.v = y) ∨ (e.v = x ∧ e.u = y))

/-- Symmetry of undirected single-step adjacency `adjEdge`. -/
theorem adjEdge_symm {n : ℕ} (E : Finset (WEdge n)) (x y : Fin n) :
    adjEdge E x y = adjEdge E y x := by
  unfold adjEdge
  by_cases h : ∃ e ∈ E, (e.u = x ∧ e.v = y) ∨ (e.v = x ∧ e.u = y)
  · have h' : ∃ e ∈ E, (e.u = y ∧ e.v = x) ∨ (e.v = y ∧ e.u = x) := by
      rcases h with ⟨e, he, hxy | hyx⟩
      · exact ⟨e, he, Or.inr ⟨hxy.2, hxy.1⟩⟩
      · exact ⟨e, he, Or.inl ⟨hyx.2, hyx.1⟩⟩
    simp [h, h']
  · have h' : ¬ ∃ e ∈ E, (e.u = y ∧ e.v = x) ∨ (e.v = y ∧ e.u = x) := by
      rintro ⟨e, he, hyx | hxy⟩
      · exact h ⟨e, he, Or.inr ⟨hyx.2, hyx.1⟩⟩
      · exact h ⟨e, he, Or.inl ⟨hxy.2, hxy.1⟩⟩
    simp [h, h']

/-- Monotonicity of `adjEdge` under edge-set inclusion `E₁ ⊆ E₂`. -/
theorem adjEdge_mono {n : ℕ} {E₁ E₂ : Finset (WEdge n)} (hsub : E₁ ⊆ E₂)
    {x y : Fin n} (hadj : adjEdge E₁ x y = true) :
    adjEdge E₂ x y = true := by
  unfold adjEdge at hadj ⊢
  rw [decide_eq_true_eq] at hadj ⊢
  rcases hadj with ⟨e, he, hxy⟩
  exact ⟨e, hsub he, hxy⟩

/-- Inductive undirected walk reachability relation on `Fin n` induced by `E`. -/
inductive Reachable {n : ℕ} (E : Finset (WEdge n)) : Fin n → Fin n → Prop where
  -- Zero-step reflexive walk at `x`.
  | refl (x : Fin n) : Reachable E x x
  -- One-step walk extension from `x` to `y` followed by a walk from `y` to `z`.
  | step {x y z : Fin n} : adjEdge E x y = true → Reachable E y z → Reachable E x z

/-- Transitivity of undirected walk reachability. -/
theorem Reachable.trans {n : ℕ} {E : Finset (WEdge n)} {x y z : Fin n}
    (hxy : Reachable E x y) (hyz : Reachable E y z) : Reachable E x z := by
  induction hxy with
  | refl _ => exact hyz
  | step hadj _ ih => exact Reachable.step hadj (ih hyz)

/-- Symmetry of undirected walk reachability. -/
theorem Reachable.symm {n : ℕ} {E : Finset (WEdge n)} {x y : Fin n}
    (hxy : Reachable E x y) : Reachable E y x := by
  induction hxy with
  | refl _ => exact Reachable.refl _
  | @step a b _ hadj _ ih =>
      have hba : adjEdge E b a = true := by rw [adjEdge_symm]; exact hadj
      exact ih.trans (Reachable.step hba (Reachable.refl a))

/-- Monotonicity of undirected walk reachability under edge-set inclusion `E₁ ⊆ E₂`. -/
theorem Reachable.mono {n : ℕ} {E₁ E₂ : Finset (WEdge n)} (hsub : E₁ ⊆ E₂)
    {x y : Fin n} (hxy : Reachable E₁ x y) : Reachable E₂ x y := by
  induction hxy with
  | refl _ => exact Reachable.refl _
  | step hadj _ ih => exact Reachable.step (adjEdge_mono hsub hadj) ih

/-- Closed-set induction principle: any vertex subset `C` closed under `adjEdge E` is closed under
`Reachable E`. -/
theorem reachable_mem_of_closed {n : ℕ} {E : Finset (WEdge n)} {C : Finset (Fin n)}
    (hclosed : ∀ a ∈ C, ∀ b : Fin n, adjEdge E a b = true → b ∈ C)
    {x y : Fin n} (hx : x ∈ C) (hreach : Reachable E x y) : y ∈ C := by
  induction hreach with
  | refl _ => exact hx
  | step hadj _ ih => exact ih (hclosed _ hx _ hadj)

/-- One breadth-first expansion wave from frontier set `S` across `adjEdge E`. -/
def bfsExpand {n : ℕ} (E : Finset (WEdge n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter (fun w => decide (∃ a ∈ S, adjEdge E a w = true))

/-- Iterated `k`-step breadth-first expansion starting from `S`. -/
def bfsIter {n : ℕ} (E : Finset (WEdge n)) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | k + 1, S => bfsExpand E (bfsIter E k S)

/-- Every BFS wave contains the preceding wave (`S ⊆ bfsExpand E S`). -/
theorem subset_bfsExpand {n : ℕ} (E : Finset (WEdge n)) (S : Finset (Fin n)) :
    S ⊆ bfsExpand E S :=
  Finset.subset_union_left

/-- If `bfsExpand E S = S`, then `S` is closed under `adjEdge E`. -/
theorem closed_of_bfsExpand_eq {n : ℕ} {E : Finset (WEdge n)} {S : Finset (Fin n)}
    (hfix : bfsExpand E S = S) :
    ∀ a ∈ S, ∀ b : Fin n, adjEdge E a b = true → b ∈ S := by
  intro a ha b hadj
  rw [← hfix]
  apply Finset.mem_union_right
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact ⟨a, ha, hadj⟩

/-- Once `bfsIter` reaches a fixed point at step `j`, all subsequent steps `j + d` remain equal. -/
theorem bfsIter_eq_of_fix {n : ℕ} {E : Finset (WEdge n)} {S : Finset (Fin n)} {j : ℕ}
    (hfix : bfsExpand E (bfsIter E j S) = bfsIter E j S) :
    ∀ d : ℕ, bfsIter E (j + d) S = bfsIter E j S
  | 0 => rfl
  | d + 1 => by
      have ih := bfsIter_eq_of_fix hfix d
      calc
        bfsIter E (j + (d + 1)) S = bfsExpand E (bfsIter E (j + d) S) := by
          rw [← Nat.add_assoc]; rfl
        _ = bfsExpand E (bfsIter E j S) := by rw [ih]
        _ = bfsIter E j S := hfix

/-- Strict growth before stabilization: if no step `< m` stabilizes, `(bfsIter E m {u}).card ≥ m + 1`. -/
theorem card_bfsIter_ge_of_no_fix {n : ℕ} (E : Finset (WEdge n)) (u : Fin n) :
    ∀ m : ℕ, (∀ j < m, bfsExpand E (bfsIter E j {u}) ≠ bfsIter E j {u}) →
      m + 1 ≤ (bfsIter E m {u}).card
  | 0, _ => by simp [bfsIter]
  | m + 1, hno => by
      have ihm := card_bfsIter_ge_of_no_fix E u m (fun j hj => hno j (Nat.lt_succ_of_lt hj))
      have hne := hno m (Nat.lt_succ_self m)
      have hsub : bfsIter E m {u} ⊆ bfsIter E (m + 1) {u} := subset_bfsExpand E _
      have hssub : bfsIter E m {u} ⊂ bfsIter E (m + 1) {u} :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
      have hlt := Finset.card_lt_card hssub
      omega

/-- On `Fin n`, `n` breadth-first expansion waves from `{u}` always stabilize at a fixed point. -/
theorem bfsExpand_bfsIter_n_eq {n : ℕ} (E : Finset (WEdge n)) (u : Fin n) :
    bfsExpand E (bfsIter E n {u}) = bfsIter E n {u} := by
  by_cases hex : ∃ j < n, bfsExpand E (bfsIter E j {u}) = bfsIter E j {u}
  · rcases hex with ⟨j, hj, hfix⟩
    have hiter := bfsIter_eq_of_fix hfix (n - j)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hj)] at hiter
    rw [hiter, hfix]
  · push Not at hex
    have hge := card_bfsIter_ge_of_no_fix E u n hex
    have hle : (bfsIter E n {u}).card ≤ n := by
      simpa using Finset.card_le_univ (bfsIter E n {u})
    omega

/-- Soundness of `bfsIter`: every vertex in `bfsIter E k {u}` is reachable from `u`. -/
theorem reachable_of_mem_bfsIter {n : ℕ} (E : Finset (WEdge n)) (u : Fin n) :
    ∀ {k : ℕ} {v : Fin n}, v ∈ bfsIter E k {u} → Reachable E u v
  | 0, v, hv => by
      simp only [bfsIter, Finset.mem_singleton] at hv
      rw [hv]
      exact Reachable.refl u
  | k + 1, v, hv => by
      simp only [bfsIter, bfsExpand, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_true_eq] at hv
      rcases hv with hprev | ⟨a, ha, hadj⟩
      · exact reachable_of_mem_bfsIter E u hprev
      · exact (reachable_of_mem_bfsIter E u ha).trans (Reachable.step hadj (Reachable.refl v))

/-- Executable connected component `C_E(u)` of vertex `u` in edge set `E` (`0` `Classical.choice`). -/
def compOf {n : ℕ} (E : Finset (WEdge n)) (u : Fin n) : Finset (Fin n) :=
  bfsIter E n {u}

/-- Exact equivalence between membership in `compOf E u` and `Reachable E u v`. -/
theorem mem_compOf_iff {n : ℕ} (E : Finset (WEdge n)) (u v : Fin n) :
    v ∈ compOf E u ↔ Reachable E u v := by
  constructor
  · exact reachable_of_mem_bfsIter E u
  · intro hreach
    have hclosed := closed_of_bfsExpand_eq (bfsExpand_bfsIter_n_eq E u)
    have hu : u ∈ compOf E u := by
      have : ∀ k : ℕ, u ∈ bfsIter E k {u} := by
        intro k
        induction k with
        | zero => simp [bfsIter]
        | succ k ih => exact subset_bfsExpand E _ ih
      exact this n
    exact reachable_mem_of_closed hclosed hu hreach

/-- Constructive `Decidable` instance for `Reachable E u v` via `v ∈ compOf E u`. -/
instance decidableReachable {n : ℕ} (E : Finset (WEdge n)) (u v : Fin n) :
    Decidable (Reachable E u v) :=
  decidable_of_iff (v ∈ compOf E u) (mem_compOf_iff E u v)

/-- Every vertex belongs to its own connected component (`u ∈ compOf E u`). -/
@[simp] theorem self_mem_compOf {n : ℕ} (E : Finset (WEdge n)) (u : Fin n) :
    u ∈ compOf E u :=
  (mem_compOf_iff E u u).mpr (Reachable.refl u)

/-- Every connected component `compOf E u` is nonempty (`1 ≤ (compOf E u).card`). -/
theorem compOf_card_pos {n : ℕ} (E : Finset (WEdge n)) (u : Fin n) :
    0 < (compOf E u).card :=
  Finset.card_pos.mpr ⟨u, self_mem_compOf E u⟩

/-- Two vertices generate identical connected components iff they are mutually reachable. -/
theorem compOf_eq_iff {n : ℕ} (E : Finset (WEdge n)) (u v : Fin n) :
    compOf E u = compOf E v ↔ Reachable E u v := by
  constructor
  · intro heq
    rw [← mem_compOf_iff, heq]
    exact self_mem_compOf E v
  · intro huv
    ext w
    simp only [mem_compOf_iff]
    exact ⟨fun huw => huv.symm.trans huw, fun hvw => huv.trans hvw⟩

/-- Any two connected components in `E` are either equal or vertex-disjoint. -/
theorem compOf_disjoint_or_eq {n : ℕ} (E : Finset (WEdge n)) (u v : Fin n) :
    compOf E u = compOf E v ∨ Disjoint (compOf E u) (compOf E v) := by
  by_cases h : Reachable E u v
  · exact Or.inl ((compOf_eq_iff E u v).mpr h)
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [mem_compOf_iff] at hwu hwv
    exact h (hwu.trans hwv.symm)

/-- Finite set of connected components of `(Fin n, E)` (`0` `Classical.choice`). -/
def components {n : ℕ} (E : Finset (WEdge n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (compOf E)

/-- Number of connected components `c(E)` of `(Fin n, E)`. -/
def numComponents {n : ℕ} (E : Finset (WEdge n)) : ℕ :=
  (components E).card

/-- In the edgeless graph `∅` on `n` vertices, `compOf ∅ u = {u}`. -/
@[simp] theorem compOf_empty {n : ℕ} (u : Fin n) :
    compOf (∅ : Finset (WEdge n)) u = {u} := by
  ext v
  rw [mem_compOf_iff, Finset.mem_singleton]
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | step hadj _ _ =>
        unfold adjEdge at hadj
        simp at hadj
  · rintro hvu
    rw [hvu]
    exact Reachable.refl u

/-- The edgeless graph on `Fin n` has exactly `n` connected components (`c(∅) = n`). -/
@[simp] theorem numComponents_empty (n : ℕ) :
    numComponents (∅ : Finset (WEdge n)) = n := by
  unfold numComponents components
  have himg : Finset.univ.image (compOf (∅ : Finset (WEdge n))) =
      Finset.univ.image (fun u : Fin n => ({u} : Finset (Fin n))) := by
    ext C
    simp [compOf_empty]
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Finset.singleton_injective hab

/-- Adding an edge whose endpoints are already reachable leaves every component unchanged. -/
theorem compOf_insert_of_reachable {n : ℕ} {E : Finset (WEdge n)} {e : WEdge n}
    (hreach : Reachable E e.u e.v) (x : Fin n) :
    compOf (insert e E) x = compOf E x := by
  ext y
  simp only [mem_compOf_iff]
  constructor
  · intro h
    induction h with
    | refl _ => exact Reachable.refl _
    | @step a b _ hadj _ ih =>
        unfold adjEdge at hadj
        rw [decide_eq_true_eq] at hadj
        rcases hadj with ⟨e', he', hab⟩
        rcases Finset.mem_insert.mp he' with rfl | hmem
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach.trans ih
          · exact hreach.symm.trans ih
        · have hadjE : adjEdge E a b = true := by
            unfold adjEdge
            rw [decide_eq_true_eq]
            exact ⟨e', hmem, hab⟩
          exact (Reachable.step hadjE (Reachable.refl b)).trans ih
  · exact Reachable.mono (Finset.subset_insert e E)

/-- Adding an edge whose endpoints are already reachable leaves `numComponents` unchanged. -/
theorem numComponents_insert_of_reachable {n : ℕ} {E : Finset (WEdge n)} {e : WEdge n}
    (hreach : Reachable E e.u e.v) :
    numComponents (insert e E) = numComponents E := by
  unfold numComponents components
  congr 1
  ext C
  simp [compOf_insert_of_reachable hreach]

/-- Component characterization when inserting a bridge edge `e` (`¬ Reachable E e.u e.v`). -/
theorem compOf_insert_of_not_reachable {n : ℕ} {E : Finset (WEdge n)} {e : WEdge n}
    (_hnr : ¬ Reachable E e.u e.v) (x : Fin n) :
    compOf (insert e E) x =
      if x ∈ compOf E e.u ∪ compOf E e.v then compOf E e.u ∪ compOf E e.v else compOf E x := by
  have he_adj : adjEdge (insert e E) e.u e.v = true := by
    unfold adjEdge
    rw [decide_eq_true_eq]
    exact ⟨e, Finset.mem_insert_self e E, Or.inl ⟨rfl, rfl⟩⟩
  have he_reach : Reachable (insert e E) e.u e.v :=
    Reachable.step he_adj (Reachable.refl e.v)
  split_ifs with hx
  · apply Finset.Subset.antisymm
    · intro y hy
      rw [mem_compOf_iff] at hy
      apply reachable_mem_of_closed _ hx hy
      intro a ha b hadj
      unfold adjEdge at hadj
      rw [decide_eq_true_eq] at hadj
      rcases hadj with ⟨e', he', hab⟩
      rcases Finset.mem_insert.mp he' with heq | hmem
      · rw [heq] at hab
        rcases hab with ⟨_, hb⟩ | ⟨_, hb⟩
        · rw [← hb]; exact Finset.mem_union_right _ (self_mem_compOf E e.v)
        · rw [← hb]; exact Finset.mem_union_left _ (self_mem_compOf E e.u)
      · have hadjE : adjEdge E a b = true := by
          unfold adjEdge; rw [decide_eq_true_eq]; exact ⟨e', hmem, hab⟩
        have hab_reach : Reachable E a b := Reachable.step hadjE (Reachable.refl b)
        rcases Finset.mem_union.mp ha with hau | hav
        · rw [mem_compOf_iff] at hau
          exact Finset.mem_union_left _ ((mem_compOf_iff E e.u b).mpr (hau.trans hab_reach))
        · rw [mem_compOf_iff] at hav
          exact Finset.mem_union_right _ ((mem_compOf_iff E e.v b).mpr (hav.trans hab_reach))
    · intro y hy
      rw [mem_compOf_iff]
      have hxu : Reachable (insert e E) x e.u := by
        rcases Finset.mem_union.mp hx with hxu | hxv
        · exact ((mem_compOf_iff E e.u x).mp hxu).symm.mono (Finset.subset_insert e E)
        · exact (((mem_compOf_iff E e.v x).mp hxv).symm.mono (Finset.subset_insert e E)).trans
            he_reach.symm
      rcases Finset.mem_union.mp hy with hyu | hyv
      · exact hxu.trans (((mem_compOf_iff E e.u y).mp hyu).mono (Finset.subset_insert e E))
      · exact (hxu.trans he_reach).trans
          (((mem_compOf_iff E e.v y).mp hyv).mono (Finset.subset_insert e E))
  · apply Finset.Subset.antisymm
    · intro y hy
      rw [mem_compOf_iff] at hy
      apply reachable_mem_of_closed _ (self_mem_compOf E x) hy
      intro a ha b hadj
      unfold adjEdge at hadj
      rw [decide_eq_true_eq] at hadj
      rcases hadj with ⟨e', he', hab⟩
      rcases Finset.mem_insert.mp he' with heq | hmem
      · exfalso
        rw [heq] at hab
        rw [mem_compOf_iff] at ha
        rcases hab with ⟨ha', _⟩ | ⟨ha', _⟩
        · rw [← ha'] at ha
          exact hx (Finset.mem_union_left _ ((mem_compOf_iff E e.u x).mpr ha.symm))
        · rw [← ha'] at ha
          exact hx (Finset.mem_union_right _ ((mem_compOf_iff E e.v x).mpr ha.symm))
      · have hadjE : adjEdge E a b = true := by
          unfold adjEdge; rw [decide_eq_true_eq]; exact ⟨e', hmem, hab⟩
        rw [mem_compOf_iff] at ha ⊢
        exact ha.trans (Reachable.step hadjE (Reachable.refl b))
    · intro y hy
      rw [mem_compOf_iff] at hy ⊢
      exact hy.mono (Finset.subset_insert e E)

/-- Inserting a bridge edge `e` (`¬ Reachable E e.u e.v`) merges two distinct components and
decrements `numComponents` by exactly `1`. -/
theorem numComponents_insert_of_not_reachable {n : ℕ} {E : Finset (WEdge n)} {e : WEdge n}
    (hnr : ¬ Reachable E e.u e.v) :
    numComponents (insert e E) + 1 = numComponents E := by
  set Cu := compOf E e.u
  set Cv := compOf E e.v
  set M := Cu ∪ Cv
  set Rest := ((components E).erase Cu).erase Cv
  have hCu_mem : Cu ∈ components E := Finset.mem_image_of_mem _ (Finset.mem_univ e.u)
  have hCv_mem : Cv ∈ components E := Finset.mem_image_of_mem _ (Finset.mem_univ e.v)
  have hCu_ne_Cv : Cu ≠ Cv := fun h => hnr ((compOf_eq_iff E e.u e.v).mp h)
  have hCv_in_er : Cv ∈ (components E).erase Cu :=
    Finset.mem_erase.mpr ⟨hCu_ne_Cv.symm, hCv_mem⟩
  have hcard_old : numComponents E = Rest.card + 2 := by
    unfold numComponents
    have h1 : ((components E).erase Cu).card + 1 = (components E).card :=
      Finset.card_erase_add_one hCu_mem
    have h2 : Rest.card + 1 = ((components E).erase Cu).card :=
      Finset.card_erase_add_one hCv_in_er
    omega
  have hM_not_rest : M ∉ Rest := by
    intro hmem
    have hmemC : M ∈ components E :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    rcases Finset.mem_image.mp hmemC with ⟨x, _, hCx⟩
    have hu_in_x : e.u ∈ compOf E x := by
      rw [hCx]; exact Finset.mem_union_left _ (self_mem_compOf E e.u)
    have hCx_eq_Cu : compOf E x = Cu :=
      (compOf_eq_iff E x e.u).mpr ((mem_compOf_iff E x e.u).mp hu_in_x)
    have hM_eq_Cu : M = Cu := hCx.symm.trans hCx_eq_Cu
    have hneCu : M ≠ Cu := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1
    exact hneCu hM_eq_Cu
  have hcomp_new : components (insert e E) = insert M Rest := by
    ext C
    simp only [components, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      rw [compOf_insert_of_not_reachable hnr x]
      split_ifs with hx
      · exact Or.inl rfl
      · right
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩⟩
        · intro hEq
          have hx' : x ∈ Cv := hEq ▸ self_mem_compOf E x
          exact hx (Finset.mem_union_right _ hx')
        · intro hEq
          have hx' : x ∈ Cu := hEq ▸ self_mem_compOf E x
          exact hx (Finset.mem_union_left _ hx')
    · rintro (rfl | hrest)
      · refine ⟨e.u, ?_⟩
        rw [compOf_insert_of_not_reachable hnr e.u]
        have huM : e.u ∈ M := Finset.mem_union_left _ (self_mem_compOf E e.u)
        simp [M, Cu, Cv, huM]
      · have hneCv : C ≠ Cv := (Finset.mem_erase.mp hrest).1
        have hneCu : C ≠ Cu := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hrest)).1
        have hmemC : C ∈ components E :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrest)
        rcases Finset.mem_image.mp hmemC with ⟨x, _, rfl⟩
        refine ⟨x, ?_⟩
        rw [compOf_insert_of_not_reachable hnr x]
        have hx_not : x ∉ M := by
          intro hxM
          rcases Finset.mem_union.mp hxM with hxu | hxv
          · exact hneCu ((compOf_eq_iff E x e.u).mpr ((mem_compOf_iff E e.u x).mp hxu).symm)
          · exact hneCv ((compOf_eq_iff E x e.v).mpr ((mem_compOf_iff E e.v x).mp hxv).symm)
        simp [M, Cu, Cv, hx_not]
  unfold numComponents at hcard_old ⊢
  rw [hcomp_new, Finset.card_insert_of_notMem hM_not_rest]
  omega

/-- Single-edge insertion bounds `numComponents`: `numComponents E ≤ numComponents (insert e E) + 1`
and `numComponents (insert e E) ≤ numComponents E`. -/
theorem numComponents_insert_bounds {n : ℕ} (E : Finset (WEdge n)) (e : WEdge n) :
    numComponents (insert e E) ≤ numComponents E ∧
      numComponents E ≤ numComponents (insert e E) + 1 := by
  by_cases h : Reachable E e.u e.v
  · rw [numComponents_insert_of_reachable h]
    omega
  · have hm := numComponents_insert_of_not_reachable h
    omega

/-- Adding more edges never increases the number of connected components (`E₁ ⊆ E₂ → c(E₂) ≤ c(E₁)`). -/
theorem numComponents_anti {n : ℕ} {E₁ E₂ : Finset (WEdge n)} (hsub : E₁ ⊆ E₂) :
    numComponents E₂ ≤ numComponents E₁ := by
  have hdiff : E₂ = E₁ ∪ (E₂ \ E₁) := (Finset.union_sdiff_of_subset hsub).symm
  rw [hdiff]
  generalize E₂ \ E₁ = D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D _ ih =>
      rw [Finset.union_insert]
      exact Nat.le_trans (numComponents_insert_bounds (E₁ ∪ D) e).1 ih

/-- Adding `D` to `E₁` decreases `numComponents` by at most `D.card`. -/
theorem numComponents_le_add_card_union {n : ℕ} (E₁ D : Finset (WEdge n)) :
    numComponents E₁ ≤ numComponents (E₁ ∪ D) + D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D heD ih =>
      rw [Finset.union_insert, Finset.card_insert_of_notMem heD]
      have hb := (numComponents_insert_bounds (E₁ ∪ D) e).2
      omega

/-- Bounded component drop across any superset: `c(E₁) ≤ c(E₂) + (E₂ \ E₁).card`. -/
theorem numComponents_le_add_sdiff_card {n : ℕ} {E₁ E₂ : Finset (WEdge n)} (hsub : E₁ ⊆ E₂) :
    numComponents E₁ ≤ numComponents E₂ + (E₂ \ E₁).card := by
  have h := numComponents_le_add_card_union E₁ (E₂ \ E₁)
  rwa [Finset.union_sdiff_of_subset hsub] at h

/-- **Universal Graph Rank Inequality (`card_add_numComponents_ge`):**
For every finite edge set `F` on `Fin n`, `n ≤ F.card + numComponents F`. -/
theorem card_add_numComponents_ge {n : ℕ} (F : Finset (WEdge n)) :
    n ≤ F.card + numComponents F := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e F he ih =>
      rw [Finset.card_insert_of_notMem he]
      have hb := (numComponents_insert_bounds F e).2
      omega

/-- An edge set `F` is a **forest** (acyclic) if removing any edge `e ∈ F` disconnects `e.u` and
`e.v`. -/
def IsForest {n : ℕ} (F : Finset (WEdge n)) : Prop :=
  ∀ e ∈ F, ¬ Reachable (F.erase e) e.u e.v

/-- Subset Rank Stability: if `F₂.card + numComponents F₂ = n` and `F₁ ⊆ F₂`, then
`F₁.card + numComponents F₁ = n`. -/
theorem subset_card_add_numComponents_eq {n : ℕ} {F₁ F₂ : Finset (WEdge n)}
    (hsub : F₁ ⊆ F₂) (hF₂ : F₂.card + numComponents F₂ = n) :
    F₁.card + numComponents F₁ = n := by
  have hge := card_add_numComponents_ge F₁
  have hdrop := numComponents_le_add_sdiff_card hsub
  have hcard : F₁.card + (F₂ \ F₁).card = F₂.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    omega
  omega

/-- **Exact Forest Matroid Rank Characterization (`isForest_iff_card_add_numComponents`):**
An edge set `F` on `Fin n` is a forest (`IsForest F`) if and only if
`F.card + numComponents F = n`. -/
theorem isForest_iff_card_add_numComponents {n : ℕ} (F : Finset (WEdge n)) :
    IsForest F ↔ F.card + numComponents F = n := by
  constructor
  · induction F using Finset.induction_on with
    | empty => intro _; simp
    | @insert e F he ih =>
        intro hfor
        have hforF : IsForest F := by
          intro e' he' hreach
          have hne : e' ≠ e := fun h => he (h ▸ he')
          have hsub : F.erase e' ⊆ (insert e F).erase e' := by
            intro x hx
            rw [Finset.mem_erase] at hx ⊢
            exact ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩
          exact hfor e' (Finset.mem_insert_of_mem he') (hreach.mono hsub)
        have ihF := ih hforF
        have he_erase : (insert e F).erase e = F := Finset.erase_insert he
        have hnr : ¬ Reachable F e.u e.v := by
          have h := hfor e (Finset.mem_insert_self e F)
          rwa [he_erase] at h
        have hm := numComponents_insert_of_not_reachable hnr
        rw [Finset.card_insert_of_notMem he]
        omega
  · intro hrank e he hreach
    have hsub : F.erase e ⊆ F := Finset.erase_subset e F
    have her_rank := subset_card_add_numComponents_eq hsub hrank
    have hins : insert e (F.erase e) = F := Finset.insert_erase he
    have hcomp_eq : numComponents F = numComponents (F.erase e) := by
      conv_lhs => rw [← hins]
      exact numComponents_insert_of_reachable hreach
    have hcard_er : (F.erase e).card + 1 = F.card := Finset.card_erase_add_one he
    omega

/-- Hereditary property of forests: every subset `F₁ ⊆ F₂` of a forest `F₂` is a forest. -/
theorem IsForest.subset {n : ℕ} {F₁ F₂ : Finset (WEdge n)} (hsub : F₁ ⊆ F₂)
    (hF₂ : IsForest F₂) : IsForest F₁ := by
  rw [isForest_iff_card_add_numComponents] at hF₂ ⊢
  exact subset_card_add_numComponents_eq hsub hF₂

/-- An edge set `F` is a **spanning forest** of `G` if `F ⊆ G.edgeSet`, `F` is a forest, and `F`
has the same number of connected components as `G.edgeSet` (`numComponents F = numComponents G`). -/
def IsSpanningForest {n : ℕ} (G : WeightedGraph n) (F : Finset (WEdge n)) : Prop :=
  F ⊆ G.edgeSet ∧ IsForest F ∧ numComponents F = numComponents G.edgeSet

/-- `F` is a **Minimum Spanning Forest (MSF)** of `G` if `F` is a spanning forest of `G` whose
total weight `edgeSetWeight F` is minimal among all spanning forests of `G`. -/
def IsMSF {n : ℕ} (G : WeightedGraph n) (F : Finset (WEdge n)) : Prop :=
  IsSpanningForest G F ∧ ∀ F' : Finset (WEdge n), IsSpanningForest G F' →
    edgeSetWeight F ≤ edgeSetWeight F'

/-- Executable greedy forest fold: scans `es` in order, inserting `e` whenever `e.u` and `e.v` are
not yet reachable in the accumulated forest `acc`. -/
def kruskalFold {n : ℕ} (es : List (WEdge n)) (acc : Finset (WEdge n)) : Finset (WEdge n) :=
  es.foldl (fun F e => if Reachable F e.u e.v then F else insert e F) acc

/-- `kruskalFold` always contains its initial accumulator `acc`. -/
theorem subset_kruskalFold {n : ℕ} (es : List (WEdge n)) (acc : Finset (WEdge n)) :
    acc ⊆ kruskalFold es acc := by
  induction es generalizing acc with
  | nil => exact Finset.Subset.refl acc
  | cons e es ih =>
      unfold kruskalFold
      simp only [List.foldl_cons]
      split_ifs
      · exact ih acc
      · exact Finset.Subset.trans (Finset.subset_insert e acc) (ih (insert e acc))

/-- `kruskalFold es acc` is contained in `acc ∪ es.toFinset`. -/
theorem kruskalFold_subset {n : ℕ} (es : List (WEdge n)) (acc : Finset (WEdge n)) :
    kruskalFold es acc ⊆ acc ∪ es.toFinset := by
  induction es generalizing acc with
  | nil => simp [kruskalFold]
  | cons e es ih =>
      unfold kruskalFold
      simp only [List.foldl_cons, List.toFinset_cons]
      split_ifs
      · exact Finset.Subset.trans (ih acc)
          (Finset.union_subset_union_right (Finset.subset_insert e es.toFinset))
      · intro x hx
        have hx' := ih (insert e acc) hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx' ⊢
        rcases hx' with (rfl | hacc) | hes
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hacc
        · exact Or.inr (Or.inr hes)

/-- `kruskalFold` preserves the forest rank invariant `F.card + numComponents F = n`. -/
theorem kruskalFold_preserves_rank {n : ℕ} (es : List (WEdge n)) {acc : Finset (WEdge n)}
    (hrank : acc.card + numComponents acc = n) :
    (kruskalFold es acc).card + numComponents (kruskalFold es acc) = n := by
  induction es generalizing acc with
  | nil => simpa [kruskalFold] using hrank
  | cons e es ih =>
      unfold kruskalFold
      simp only [List.foldl_cons]
      split_ifs with hreach
      · exact ih hrank
      · have he_not_mem : e ∉ acc := by
          intro hmem
          apply hreach
          have hadj : adjEdge acc e.u e.v = true := by
            unfold adjEdge; rw [decide_eq_true_eq]; exact ⟨e, hmem, Or.inl ⟨rfl, rfl⟩⟩
          exact Reachable.step hadj (Reachable.refl e.v)
        have hm := numComponents_insert_of_not_reachable hreach
        apply ih
        rw [Finset.card_insert_of_notMem he_not_mem]
        omega

/-- One-step unfolding lemma for `kruskalFold` on a cons list. -/
theorem kruskalFold_cons {n : ℕ} (e : WEdge n) (es : List (WEdge n)) (acc : Finset (WEdge n)) :
    kruskalFold (e :: es) acc =
      kruskalFold es (if Reachable acc e.u e.v then acc else insert e acc) := rfl

/-- Every edge in `acc ∪ es.toFinset` has mutually reachable endpoints in `kruskalFold es acc`. -/
theorem kruskalFold_reachable_all {n : ℕ} (es : List (WEdge n)) (acc : Finset (WEdge n)) :
    ∀ e ∈ acc ∪ es.toFinset, Reachable (kruskalFold es acc) e.u e.v := by
  induction es generalizing acc with
  | nil =>
      intro e he
      simp only [List.toFinset_nil, Finset.union_empty, kruskalFold, List.foldl_nil] at he ⊢
      have hadj : adjEdge acc e.u e.v = true := by
        unfold adjEdge; rw [decide_eq_true_eq]; exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      exact Reachable.step hadj (Reachable.refl e.v)
  | cons e₀ es ih =>
      intro e he
      rw [kruskalFold_cons]
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at he
      split_ifs with hr₀
      · rcases he with hacc | (rfl | hes)
        · exact ih acc e (Finset.mem_union_left _ hacc)
        · exact hr₀.mono (subset_kruskalFold es acc)
        · exact ih acc e (Finset.mem_union_right _ hes)
      · apply ih (insert e₀ acc) e
        simp only [Finset.mem_union, Finset.mem_insert]
        rcases he with hacc | (rfl | hes)
        · exact Or.inl (Or.inr hacc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hes

/-- `kruskalFold es acc` preserves the exact reachability relation of `acc ∪ es.toFinset`. -/
theorem reachable_kruskalFold_iff {n : ℕ} (es : List (WEdge n)) (acc : Finset (WEdge n))
    (x y : Fin n) :
    Reachable (kruskalFold es acc) x y ↔ Reachable (acc ∪ es.toFinset) x y := by
  constructor
  · exact Reachable.mono (kruskalFold_subset es acc)
  · intro h
    induction h with
    | refl _ => exact Reachable.refl _
    | @step a b _ hadj _ ih =>
        unfold adjEdge at hadj
        rw [decide_eq_true_eq] at hadj
        rcases hadj with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (kruskalFold_reachable_all es acc e he).trans ih
        · exact (kruskalFold_reachable_all es acc e he).symm.trans ih

/-- `kruskalFold es acc` has the exact same component count as `acc ∪ es.toFinset`. -/
theorem numComponents_kruskalFold {n : ℕ} (es : List (WEdge n)) (acc : Finset (WEdge n)) :
    numComponents (kruskalFold es acc) = numComponents (acc ∪ es.toFinset) := by
  unfold numComponents components
  congr 1
  ext C
  have hcomp : ∀ x : Fin n, compOf (kruskalFold es acc) x = compOf (acc ∪ es.toFinset) x := by
    intro x
    ext y
    simp only [mem_compOf_iff]
    exact reachable_kruskalFold_iff es acc x y
  simp [hcomp]

/-- Executable insertion of a weighted edge `e` into a weight-sorted list `es`. -/
def insertEdgeByWeight {n : ℕ} (e : WEdge n) : List (WEdge n) → List (WEdge n)
  | [] => [e]
  | x :: xs => if e.w ≤ x.w then e :: x :: xs else x :: insertEdgeByWeight e xs

/-- Executable weight-ascending insertion sort on edge lists (`0` `Classical.choice`). -/
def sortEdgesByWeight {n : ℕ} : List (WEdge n) → List (WEdge n)
  | [] => []
  | e :: es => insertEdgeByWeight e (sortEdgesByWeight es)

/-- Membership preservation of `insertEdgeByWeight`. -/
theorem mem_insertEdgeByWeight {n : ℕ} (e a : WEdge n) (es : List (WEdge n)) :
    a ∈ insertEdgeByWeight e es ↔ a = e ∨ a ∈ es := by
  induction es with
  | nil => simp [insertEdgeByWeight]
  | cons x xs ih =>
      unfold insertEdgeByWeight
      split_ifs
      · simp
      · simp only [List.mem_cons, ih]
        tauto

/-- `insertEdgeByWeight` preserves nondecreasing weight ordering (`List.Pairwise (·.w ≤ ·.w)`). -/
theorem pairwise_insertEdgeByWeight {n : ℕ} (e : WEdge n) {es : List (WEdge n)}
    (hsort : es.Pairwise (fun a b => a.w ≤ b.w)) :
    (insertEdgeByWeight e es).Pairwise (fun a b => a.w ≤ b.w) := by
  induction es with
  | nil => simp [insertEdgeByWeight]
  | cons x xs ih =>
      rcases List.pairwise_cons.mp hsort with ⟨hhead, htail⟩
      unfold insertEdgeByWeight
      split_ifs with hle
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr ⟨hhead, htail⟩⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hxs
        · exact hle
        · exact Nat.le_trans hle (hhead y hxs)
      · rw [List.pairwise_cons]
        refine ⟨?_, ih htail⟩
        intro y hy
        rcases (mem_insertEdgeByWeight e y xs).mp hy with rfl | hxs
        · omega
        · exact hhead y hxs

/-- `sortEdgesByWeight es` preserves exact element membership (`toFinset`) and is sorted by weight. -/
theorem sortEdgesByWeight_spec {n : ℕ} (es : List (WEdge n)) :
    (sortEdgesByWeight es).toFinset = es.toFinset ∧
      (sortEdgesByWeight es).Pairwise (fun a b => a.w ≤ b.w) := by
  induction es with
  | nil => simp [sortEdgesByWeight]
  | cons e es ih =>
      rcases ih with ⟨hfin, hpw⟩
      refine ⟨?_, pairwise_insertEdgeByWeight e hpw⟩
      ext a
      simp only [sortEdgesByWeight, List.mem_toFinset, mem_insertEdgeByWeight, List.mem_cons]
      have hiff : a ∈ sortEdgesByWeight es ↔ a ∈ es := by
        simpa [List.mem_toFinset] using congrArg (a ∈ ·) hfin
      rw [hiff]

/-- Executable Kruskal Minimum Spanning Forest of `G`, sorting `G.edges` by nondecreasing weight
and folding greedily (`0` `Classical.choice`, fully `decide`-reducible). -/
def kruskalMSF {n : ℕ} (G : WeightedGraph n) : Finset (WEdge n) :=
  kruskalFold (sortEdgesByWeight G.edges) ∅

/-- When all edges in `es` have weight strictly greater than `t`, `thresholdEdges (kruskalFold es acc) t`
equals `thresholdEdges acc t`. -/
theorem thresholdEdges_kruskalFold_of_gt {n : ℕ} (es : List (WEdge n)) (acc : Finset (WEdge n))
    (t : ℕ) (hgt : ∀ e ∈ es, t < e.w) :
    thresholdEdges (kruskalFold es acc) t = thresholdEdges acc t := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih =>
      rw [kruskalFold_cons]
      have he_gt : t < e.w := hgt e (List.mem_cons_self ..)
      have hes_gt : ∀ e' ∈ es, t < e'.w := fun e' he' => hgt e' (List.mem_cons_of_mem e he')
      split_ifs
      · exact ih acc hes_gt
      · rw [ih (insert e acc) hes_gt]
        unfold thresholdEdges
        rw [Finset.filter_insert]
        have hnot : ¬ (e.w ≤ t) := by omega
        simp [hnot]

/-- On any list `es` sorted by nondecreasing weight (`es.Pairwise (fun a b => a.w ≤ b.w)`),
filtering the Kruskal output to weight `≤ t` coincides with running Kruskal on `es.filter (·.w ≤ t)`. -/
theorem thresholdEdges_kruskalFold_sorted {n : ℕ} (es : List (WEdge n))
    (hsort : es.Pairwise (fun a b => a.w ≤ b.w)) (acc : Finset (WEdge n)) (t : ℕ)
    (hacc : ∀ a ∈ acc, a.w ≤ t) :
    thresholdEdges (kruskalFold es acc) t =
      kruskalFold (es.filter (fun e => decide (e.w ≤ t))) acc := by
  induction es generalizing acc with
  | nil =>
      simp only [kruskalFold, List.foldl_nil, List.filter_nil]
      unfold thresholdEdges
      rw [Finset.filter_eq_self]
      exact hacc
  | cons e es ih =>
      rcases List.pairwise_cons.mp hsort with ⟨hhead, htail⟩
      by_cases het : e.w ≤ t
      · have hdec : decide (e.w ≤ t) = true := decide_eq_true het
        rw [List.filter_cons]
        simp only [hdec, ↓reduceIte]
        rw [kruskalFold_cons, kruskalFold_cons]
        split_ifs
        · exact ih htail acc hacc
        · apply ih htail (insert e acc)
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | hmem
          · exact het
          · exact hacc a hmem
      · have hdec : decide (e.w ≤ t) = false := decide_eq_false het
        have hall_gt : ∀ e' ∈ e :: es, t < e'.w := by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | hmem
          · omega
          · have hle := hhead e' hmem
            omega
        have hfilt_nil : (e :: es).filter (fun e' => decide (e'.w ≤ t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e' he'
          have hgt := hall_gt e' he'
          simp; omega
        rw [hfilt_nil, thresholdEdges_kruskalFold_of_gt (e :: es) acc t hall_gt]
        simp only [kruskalFold, List.foldl_nil]
        unfold thresholdEdges
        rw [Finset.filter_eq_self]
        exact hacc

/-- `kruskalMSF G` is always a valid spanning forest of `G` and achieves the exact threshold
component count `numComponents (thresholdEdges (kruskalMSF G) t) = numComponents (thresholdEdges G.edgeSet t)`
at every weight threshold `t`. -/
theorem kruskalMSF_isSpanningForest_and_threshold_exact {n : ℕ} (G : WeightedGraph n) :
    IsSpanningForest G (kruskalMSF G) ∧
      ∀ t : ℕ, numComponents (thresholdEdges (kruskalMSF G) t) =
        numComponents (thresholdEdges G.edgeSet t) := by
  set es := sortEdgesByWeight G.edges
  obtain ⟨hes_toFinset, hsort_w⟩ := sortEdgesByWeight_spec G.edges
  have hsub : kruskalMSF G ⊆ G.edgeSet := by
    simpa [kruskalMSF, es, WeightedGraph.edgeSet, hes_toFinset] using kruskalFold_subset es ∅
  have hfor : IsForest (kruskalMSF G) := by
    rw [isForest_iff_card_add_numComponents]
    apply kruskalFold_preserves_rank
    simp
  have hcomp : numComponents (kruskalMSF G) = numComponents G.edgeSet := by
    simpa [kruskalMSF, es, WeightedGraph.edgeSet, hes_toFinset] using numComponents_kruskalFold es ∅
  refine ⟨⟨hsub, hfor, hcomp⟩, fun t => ?_⟩
  have hth := thresholdEdges_kruskalFold_sorted es hsort_w ∅ t (by simp)
  unfold kruskalMSF
  rw [hth, numComponents_kruskalFold]
  congr 1
  ext e
  have hmem : e ∈ es ↔ e ∈ G.edges := by
    simpa [List.mem_toFinset] using congrArg (e ∈ ·) hes_toFinset
  simp [thresholdEdges, WeightedGraph.edgeSet, es, hmem]

/-! ## Section 2: `CRT '05` Threshold-Subgraph MSF Identity & Three Mandatory Guards -/

/-- Layer-cake identity for bounded positive integers `1 ≤ w ≤ W`:
`(w : ℤ) = W - ∑_{k=0}^{W-2} (if w ≤ k + 1 then 1 else 0)`. -/
theorem pos_weight_layer_cake {w W : ℕ} (hw1 : 1 ≤ w) (hwW : w ≤ W) :
    (w : ℤ) = (W : ℤ) - ∑ k ∈ Finset.range (W - 1), (if w ≤ k + 1 then (1 : ℤ) else 0) := by
  have hsplit : Finset.range (W - 1) =
      (Finset.range (W - 1)).filter (fun k => w ≤ k + 1) ∪
      (Finset.range (W - 1)).filter (fun k => ¬ (w ≤ k + 1)) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hfilt_eq : ((Finset.range (W - 1)).filter (fun k => w ≤ k + 1)).card = W - w := by
    have hset : (Finset.range (W - 1)).filter (fun k => w ≤ k + 1) =
        (Finset.range (W - w)).image (fun j => j + (w - 1)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hk1, hk2⟩
        refine ⟨k - (w - 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      dsimp only at hab
      omega
  have hsum : ∑ k ∈ Finset.range (W - 1), (if w ≤ k + 1 then (1 : ℤ) else 0) =
      (((Finset.range (W - 1)).filter (fun k => w ≤ k + 1)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum, hfilt_eq]
  omega

/-- Exact layer-cake decomposition of `(edgeSetWeight F : ℤ)` for any edge set `F` whose weights
lie in `{1, …, W}`. -/
theorem edgeSetWeight_layer_cake {n : ℕ} (F : Finset (WEdge n)) (W : ℕ)
    (hw : ∀ e ∈ F, 1 ≤ e.w ∧ e.w ≤ W) :
    (edgeSetWeight F : ℤ) = (W : ℤ) * (F.card : ℤ) -
      ∑ k ∈ Finset.range (W - 1), ((thresholdEdges F (k + 1)).card : ℤ) := by
  unfold edgeSetWeight
  rw [Nat.cast_sum]
  have hpoint : ∑ e ∈ F, (e.w : ℤ) =
      ∑ e ∈ F, ((W : ℤ) - ∑ k ∈ Finset.range (W - 1), (if e.w ≤ k + 1 then (1 : ℤ) else 0)) := by
    apply Finset.sum_congr rfl
    intro e he
    exact pos_weight_layer_cake (hw e he).1 (hw e he).2
  rw [hpoint, Finset.sum_sub_distrib]
  have hconst : ∑ _e ∈ F, (W : ℤ) = (W : ℤ) * (F.card : ℤ) := by
    simp [mul_comm]
  have hswap : ∑ e ∈ F, ∑ k ∈ Finset.range (W - 1), (if e.w ≤ k + 1 then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.range (W - 1), ((thresholdEdges F (k + 1)).card : ℤ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    unfold thresholdEdges
    rw [← Finset.sum_filter]
    simp
  rw [hconst, hswap]

/-- **Universal Spanning-Forest Threshold Lower Bound (`spanningForest_weight_ge_crt05_rhs`):**
For every graph `G` on `n` vertices with `1 ≤ W` and edge weights in `{1, …, W}`, EVERY spanning
forest `F` of `G` satisfies
`n - W · c(G) + ∑_{i=1}^{W-1} c(G^{(i)}) ≤ w(F)`. -/
theorem spanningForest_weight_ge_crt05_rhs {n : ℕ} (G : WeightedGraph n) (W : ℕ) (hW : 1 ≤ W)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ e.w ∧ e.w ≤ W)
    {F : Finset (WEdge n)} (hSF : IsSpanningForest G F) :
    (n : ℤ) - (W : ℤ) * (numComponents G.edgeSet : ℤ) +
      ∑ k ∈ Finset.range (W - 1), (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) ≤
      (edgeSetWeight F : ℤ) := by
  rcases hSF with ⟨hsub, hfor, hcomp⟩
  have hrank : F.card + numComponents G.edgeSet = n := by
    rw [← hcomp]
    exact (isForest_iff_card_add_numComponents F).mp hfor
  have hlc := edgeSetWeight_layer_cake F W (fun e he => hw e (hsub he))
  have hlevel : ∀ k ∈ Finset.range (W - 1),
      ((thresholdEdges F (k + 1)).card : ℤ) ≤
        (n : ℤ) - (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) := by
    intro k _
    have hfor_k : IsForest (thresholdEdges F (k + 1)) :=
      hfor.subset (Finset.filter_subset _ F)
    have hrank_k := (isForest_iff_card_add_numComponents _).mp hfor_k
    have hsub_k : thresholdEdges F (k + 1) ⊆ thresholdEdges G.edgeSet (k + 1) :=
      Finset.filter_subset_filter _ hsub
    have hanti_k := numComponents_anti hsub_k
    omega
  have hsum_le : ∑ k ∈ Finset.range (W - 1), ((thresholdEdges F (k + 1)).card : ℤ) ≤
      ∑ k ∈ Finset.range (W - 1),
        ((n : ℤ) - (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ)) :=
    Finset.sum_le_sum hlevel
  have hsum_rhs : ∑ k ∈ Finset.range (W - 1),
        ((n : ℤ) - (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ)) =
      ((W - 1 : ℕ) : ℤ) * (n : ℤ) -
        ∑ k ∈ Finset.range (W - 1), (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hFcard : (F.card : ℤ) = (n : ℤ) - (numComponents G.edgeSet : ℤ) := by omega
  have hW1 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
  rw [hlc, hFcard]
  rw [hsum_rhs, hW1] at hsum_le
  linarith

/-- `kruskalMSF G` is globally optimal (`IsMSF G (kruskalMSF G)`) and satisfies the `CRT '05`
threshold-subgraph identity (`doi:10.1137/S0097539702403244`). -/
theorem kruskalMSF_isMSF_and_crt05_identity {n : ℕ} (G : WeightedGraph n) (W : ℕ) (hW : 1 ≤ W)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ e.w ∧ e.w ≤ W) :
    IsMSF G (kruskalMSF G) ∧
      (edgeSetWeight (kruskalMSF G) : ℤ) =
        (n : ℤ) - (W : ℤ) * (numComponents G.edgeSet : ℤ) +
          ∑ k ∈ Finset.range (W - 1),
            (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) := by
  obtain ⟨hSF, hth⟩ := kruskalMSF_isSpanningForest_and_threshold_exact G
  have hrank : (kruskalMSF G).card + numComponents G.edgeSet = n := by
    rw [← hSF.2.2]
    exact (isForest_iff_card_add_numComponents _).mp hSF.2.1
  have hlc := edgeSetWeight_layer_cake (kruskalMSF G) W (fun e he => hw e (hSF.1 he))
  have hlevel_eq : ∀ k ∈ Finset.range (W - 1),
      ((thresholdEdges (kruskalMSF G) (k + 1)).card : ℤ) =
        (n : ℤ) - (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) := by
    intro k _
    have hfor_k : IsForest (thresholdEdges (kruskalMSF G) (k + 1)) :=
      hSF.2.1.subset (Finset.filter_subset _ _)
    have hrank_k := (isForest_iff_card_add_numComponents _).mp hfor_k
    rw [hth (k + 1)] at hrank_k
    omega
  have hsum_eq : ∑ k ∈ Finset.range (W - 1),
        ((thresholdEdges (kruskalMSF G) (k + 1)).card : ℤ) =
      ((W - 1 : ℕ) : ℤ) * (n : ℤ) -
        ∑ k ∈ Finset.range (W - 1), (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) := by
    rw [Finset.sum_congr rfl hlevel_eq, Finset.sum_sub_distrib]
    simp
  have hFcard : ((kruskalMSF G).card : ℤ) = (n : ℤ) - (numComponents G.edgeSet : ℤ) := by omega
  have hW1 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
  have hid : (edgeSetWeight (kruskalMSF G) : ℤ) =
      (n : ℤ) - (W : ℤ) * (numComponents G.edgeSet : ℤ) +
        ∑ k ∈ Finset.range (W - 1), (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) := by
    rw [hlc, hFcard, hsum_eq, hW1]
    ring
  refine ⟨⟨hSF, fun F' hSF' => ?_⟩, hid⟩
  have hge := spanningForest_weight_ge_crt05_rhs G W hW hw hSF'
  rw [← hid] at hge
  exact Int.ofNat_le.mp hge

/-- **Chazelle–Rubinfeld–Trevisan '05 General MSF Threshold-Subgraph Identity
(`crt05_msf_threshold_identity`, `doi:10.1137/S0097539702403244`):**
For every weighted graph `G` on `n` vertices with integer edge weights `1 ≤ w(e) ≤ W` (`1 ≤ W`),
EVERY Minimum Spanning Forest `F` of `G` satisfies
`w(F) = n - W · c(G) + ∑_{i=1}^{W-1} c(G^{(i)})`. -/
theorem crt05_msf_threshold_identity {n : ℕ} (G : WeightedGraph n) (W : ℕ) (hW : 1 ≤ W)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ e.w ∧ e.w ≤ W)
    {F : Finset (WEdge n)} (hMSF : IsMSF G F) :
    (edgeSetWeight F : ℤ) =
      (n : ℤ) - (W : ℤ) * (numComponents G.edgeSet : ℤ) +
        ∑ k ∈ Finset.range (W - 1),
          (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) := by
  obtain ⟨hK_msf, hK_id⟩ := kruskalMSF_isMSF_and_crt05_identity G W hW hw
  have hle1 : edgeSetWeight F ≤ edgeSetWeight (kruskalMSF G) := hMSF.2 _ hK_msf.1
  have hle2 : edgeSetWeight (kruskalMSF G) ≤ edgeSetWeight F := hK_msf.2 _ hMSF.1
  have heq : edgeSetWeight F = edgeSetWeight (kruskalMSF G) := Nat.le_antisymm hle1 hle2
  rw [heq, hK_id]

/-- Naive connected-graph threshold formula `n - W + ∑_{i=1}^{W-1} c(G^{(i)})` (omitting `-W·c(G)`). -/
def crtConnectedFormula {n : ℕ} (G : WeightedGraph n) (W : ℕ) : ℤ :=
  (n : ℤ) - (W : ℤ) +
    ∑ k ∈ Finset.range (W - 1), (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ)

/-- **Guard 1a — Connected MST Specialization (`c(G) = 1`, `crt05_connected_mst_threshold_identity`):**
When `G` is connected (`numComponents G.edgeSet = 1`) and `1 ≤ w(e) ≤ W`, every Minimum Spanning
Tree `T` of `G` satisfies `(edgeSetWeight T : ℤ) = crtConnectedFormula G W`
(`doi:10.1137/S0097539702403244`). -/
theorem crt05_connected_mst_threshold_identity {n : ℕ} (G : WeightedGraph n) (W : ℕ) (hW : 1 ≤ W)
    (hconn : numComponents G.edgeSet = 1)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ e.w ∧ e.w ≤ W)
    {T : Finset (WEdge n)} (hMST : IsMSF G T) :
    (edgeSetWeight T : ℤ) = crtConnectedFormula G W := by
  have hid := crt05_msf_threshold_identity G W hW hw hMST
  unfold crtConnectedFormula
  rw [hid, hconn]
  ring

/-- **Guard 1b — Disconnected Forest Overcount Slack (`c(G) ≥ 2`, `crt05_disconnected_overcount_slack`):**
On any graph `G` with `1 ≤ w(e) ≤ W`, applying `crtConnectedFormula G W` without the `-W · c(G)`
connectedness term overcounts the true MSF weight by **`+W · (c(G) - 1)`**, which is strictly
positive whenever `W ≥ 1` and `c(G) ≥ 2`. -/
theorem crt05_disconnected_overcount_slack {n : ℕ} (G : WeightedGraph n) (W : ℕ) (hW : 1 ≤ W)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ e.w ∧ e.w ≤ W) :
    crtConnectedFormula G W - (edgeSetWeight (kruskalMSF G) : ℤ) =
      (W : ℤ) * ((numComponents G.edgeSet : ℤ) - 1) ∧
      (2 ≤ numComponents G.edgeSet →
        0 < crtConnectedFormula G W - (edgeSetWeight (kruskalMSF G) : ℤ)) := by
  have hid := (kruskalMSF_isMSF_and_crt05_identity G W hW hw).2
  have hdiff : crtConnectedFormula G W - (edgeSetWeight (kruskalMSF G) : ℤ) =
      (W : ℤ) * ((numComponents G.edgeSet : ℤ) - 1) := by
    unfold crtConnectedFormula
    rw [hid]
    ring
  refine ⟨hdiff, fun hdisc => ?_⟩
  rw [hdiff]
  have hW_pos : (0 : ℤ) < (W : ℤ) := by omega
  have hc_pos : (0 : ℤ) < (numComponents G.edgeSet : ℤ) - 1 := by omega
  exact mul_pos hW_pos hc_pos

/-- Predicate asserting that `est : ℚ` is a `(1 ± ε)`-multiplicative estimate of target `w : ℚ`. -/
def IsMultApprox (ε w est : ℚ) : Prop :=
  (1 - ε) * w ≤ est ∧ est ≤ (1 + ε) * w

/-- **Guard 2 — Zero-Weight Multiplicative `(1 + ε)` Collapse (`crt05_zero_weight_multiplicative_collapse`):**
1. Whenever `0 ≤ ε < 1` and `1 ≤ w₂`, no rational output `est : ℚ` can simultaneously `(1 ± ε)`-
   approximate a `0`-weight spanning tree (`w₁ = 0`) and a positive-weight spanning tree (`w₂ ≥ 1`);
   hence permitting `w(e) = 0` forces any multiplicative `(1 + ε)` MST estimator to decide exact
   `0`-weight connectivity.
2. On any `0`-weight connected graph (`c(G) = 1`, `∀ e ∈ G.edgeSet, e.w = 0`), the true MST weight
   is `0`, whereas the positive-weight `CRT '05` formula `crtConnectedFormula G W` (`W ≥ 1`)
   outputs `n - 1` (`> 0` for `n ≥ 2`). -/
theorem crt05_zero_weight_multiplicative_collapse :
    (∀ (ε w₂ est : ℚ), 0 ≤ ε → ε < 1 → 1 ≤ w₂ →
      ¬ (IsMultApprox ε 0 est ∧ IsMultApprox ε w₂ est)) ∧
    (∀ {n : ℕ} (G : WeightedGraph n) (W : ℕ), 1 ≤ W → numComponents G.edgeSet = 1 →
      (∀ e ∈ G.edgeSet, e.w = 0) →
      edgeSetWeight (kruskalMSF G) = 0 ∧ crtConnectedFormula G W = (n : ℤ) - 1) := by
  refine ⟨?_, ?_⟩
  · rintro ε w₂ est _ hε1 hw2 ⟨⟨_, h0_hi⟩, ⟨hw_lo, _⟩⟩
    have hest0 : est ≤ 0 := by simpa using h0_hi
    have h1pos : 0 < 1 - ε := by linarith
    have hprod_pos : 0 < (1 - ε) * w₂ := mul_pos h1pos (by linarith)
    linarith
  · intro n G W hW hconn hzero
    have hSF := (kruskalMSF_isSpanningForest_and_threshold_exact G).1
    have hw0 : edgeSetWeight (kruskalMSF G) = 0 := by
      unfold edgeSetWeight
      apply Finset.sum_eq_zero
      intro e he
      exact hzero e (hSF.1 he)
    have hth_eq : ∀ k ∈ Finset.range (W - 1),
        thresholdEdges G.edgeSet (k + 1) = G.edgeSet := by
      intro k _
      unfold thresholdEdges
      rw [Finset.filter_eq_self]
      intro e he
      rw [hzero e he]
      omega
    have hsum : ∑ k ∈ Finset.range (W - 1),
          (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) =
        ((W - 1 : ℕ) : ℤ) := by
      have hcongr : ∑ k ∈ Finset.range (W - 1),
            (numComponents (thresholdEdges G.edgeSet (k + 1)) : ℤ) =
          ∑ _k ∈ Finset.range (W - 1), (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hth_eq k hk, hconn]
        rfl
      rw [hcongr]
      simp
    refine ⟨hw0, ?_⟩
    unfold crtConnectedFormula
    rw [hsum]
    omega

/-- **Guard 3 — `W = 1` Degenerate `0`-Query Constant Collapse (`crt05_W_eq_one_zero_query_collapse`):**
When `W = 1` (`∀ e ∈ G.edgeSet, e.w = 1`) and `G` is connected (`numComponents G.edgeSet = 1`) on
`n ≥ 1` vertices, `Finset.range (1 - 1) = ∅` and EVERY spanning tree `T` of `G` has weight
`edgeSetWeight T = n - 1` identically—computable with **`0` oracle queries** to `G`. Thus `2 ≤ W`
is mandatory for any non-trivial `Ω(d W ε^{-2})` query lower bound. -/
theorem crt05_W_eq_one_zero_query_collapse {n : ℕ} (hn : 1 ≤ n) (G : WeightedGraph n)
    (hconn : numComponents G.edgeSet = 1)
    (hw1 : ∀ e ∈ G.edgeSet, e.w = 1)
    {T : Finset (WEdge n)} (hSF : IsSpanningForest G T) :
    Finset.range (1 - 1) = ∅ ∧ edgeSetWeight T = n - 1 := by
  refine ⟨by simp, ?_⟩
  rcases hSF with ⟨hsub, hfor, hcomp⟩
  have hrank : T.card + 1 = n := by
    have hr := (isForest_iff_card_add_numComponents T).mp hfor
    rw [hcomp, hconn] at hr
    exact hr
  unfold edgeSetWeight
  have hsum1 : ∑ e ∈ T, e.w = ∑ _e ∈ T, 1 := by
    apply Finset.sum_congr rfl
    intro e he
    exact hw1 e (hsub he)
  have hcard : ∑ _e ∈ T, (1 : ℕ) = T.card := by simp
  rw [hsum1, hcard]
  omega

/-! ## Section 3: Reciprocal Component-Size Identity & Truncated-BFS Cutoff `B` Bias -/

/-- Exact rational reciprocal component weight `1 / |C_E(v)|` of vertex `v`. -/
def recipCompSize {n : ℕ} (E : Finset (WEdge n)) (v : Fin n) : ℚ :=
  (1 : ℚ) / ((compOf E v).card : ℚ)

/-- Pairwise disjointness of distinct connected components in `components E`. -/
theorem components_pairwiseDisjoint {n : ℕ} (E : Finset (WEdge n)) :
    (components E : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases Finset.mem_image.mp hC₁ with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨v, _, rfl⟩
  rcases compOf_disjoint_or_eq E u v with heq | hdisj
  · exact False.elim (hne heq)
  · exact hdisj

/-- The disjoint union of all connected components in `components E` equals `Finset.univ`. -/
theorem components_biUnion_eq_univ {n : ℕ} (E : Finset (WEdge n)) :
    (components E).biUnion id = (Finset.univ : Finset (Fin n)) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
  exact ⟨compOf E v, Finset.mem_image_of_mem _ (Finset.mem_univ v), self_mem_compOf E v⟩

/-- For every component `C ∈ components E` and vertex `v ∈ C`, `compOf E v = C` and `1 ≤ C.card`. -/
theorem compOf_eq_of_mem_component {n : ℕ} {E : Finset (WEdge n)} {C : Finset (Fin n)}
    (hC : C ∈ components E) {v : Fin n} (hv : v ∈ C) :
    compOf E v = C ∧ 0 < C.card := by
  rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
  have hreach : Reachable E u v := (mem_compOf_iff E u v).mp hv
  exact ⟨(compOf_eq_iff E v u).mpr hreach.symm, compOf_card_pos E u⟩

/-- **Exact Reciprocal Component-Size Identity (`reciprocal_component_size_sum_eq_numComponents`):**
For every finite graph `(Fin n, E)`,
`∑_{v : Fin n} 1 / |C_E(v)| = c(E)` (`doi:10.1137/S0097539702403244`,
`doi:10.1016/j.ipl.2014.05.008`). -/
theorem reciprocal_component_size_sum_eq_numComponents {n : ℕ} (E : Finset (WEdge n)) :
    ∑ v : Fin n, recipCompSize E v = (numComponents E : ℚ) := by
  rw [← components_biUnion_eq_univ E, Finset.sum_biUnion (components_pairwiseDisjoint E)]
  simp only [id_eq]
  have hblock : ∀ C ∈ components E, ∑ v ∈ C, recipCompSize E v = (1 : ℚ) := by
    intro C hC
    have hcongr : ∑ v ∈ C, recipCompSize E v = ∑ _v ∈ C, (1 : ℚ) / (C.card : ℚ) := by
      apply Finset.sum_congr rfl
      intro v hv
      unfold recipCompSize
      rw [(compOf_eq_of_mem_component hC hv).1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    have hpos : (0 : ℚ) < ((compOf E u).card : ℚ) := Nat.cast_pos.mpr (compOf_card_pos E u)
    field_simp [hpos.ne']
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- `B`-truncated local BFS reciprocal weight: outputs `1 / |C_E(v)|` when `|C_E(v)| ≤ B`, and
halts with `0` as soon as local exploration reaches `B + 1` vertices (`|C_E(v)| ≥ B + 1`). -/
def truncRecip {n : ℕ} (E : Finset (WEdge n)) (B : ℕ) (v : Fin n) : ℚ :=
  if (compOf E v).card ≤ B then (1 : ℚ) / ((compOf E v).card : ℚ) else 0

/-- Bounded range of `truncRecip`: `0 ≤ truncRecip E B v ≤ 1` for every vertex `v` and cutoff `B`. -/
theorem truncRecip_bounds {n : ℕ} (E : Finset (WEdge n)) (B : ℕ) (v : Fin n) :
    0 ≤ truncRecip E B v ∧ truncRecip E B v ≤ 1 := by
  unfold truncRecip
  split_ifs
  · have h1 : (1 : ℚ) ≤ ((compOf E v).card : ℚ) :=
      Nat.one_le_cast.mpr (compOf_card_pos E v)
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ h1 (by positivity)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Exact combinatorial meaning of the `B`-truncated sum: `∑_v truncRecip E B v` counts small
components (`|C| ≤ B`), so the truncation bias equals the exact count of large components
`|{C ∈ components E | B + 1 ≤ |C|}|`. -/
theorem truncated_bfs_sum_and_exact_bias {n : ℕ} (E : Finset (WEdge n)) (B : ℕ) :
    ∑ v : Fin n, truncRecip E B v =
      (((components E).filter (fun C => C.card ≤ B)).card : ℚ) ∧
    (numComponents E : ℚ) - ∑ v : Fin n, truncRecip E B v =
      (((components E).filter (fun C => B + 1 ≤ C.card)).card : ℚ) := by
  have hsum : ∑ v : Fin n, truncRecip E B v =
      (((components E).filter (fun C => C.card ≤ B)).card : ℚ) := by
    rw [← components_biUnion_eq_univ E, Finset.sum_biUnion (components_pairwiseDisjoint E)]
    simp only [id_eq]
    have hblock : ∀ C ∈ components E,
        ∑ v ∈ C, truncRecip E B v = if C.card ≤ B then (1 : ℚ) else 0 := by
      intro C hC
      have hcongr : ∑ v ∈ C, truncRecip E B v =
          ∑ _v ∈ C, (if C.card ≤ B then (1 : ℚ) / (C.card : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro v hv
        unfold truncRecip
        rw [(compOf_eq_of_mem_component hC hv).1]
      rw [hcongr]
      split_ifs with hle
      · rw [Finset.sum_const, nsmul_eq_mul]
        rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
        have hpos : (0 : ℚ) < ((compOf E u).card : ℚ) := Nat.cast_pos.mpr (compOf_card_pos E u)
        field_simp [hpos.ne']
      · simp
    rw [Finset.sum_congr rfl hblock, ← Finset.sum_filter]
    simp
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hpart : (components E).card =
      ((components E).filter (fun C => C.card ≤ B)).card +
      ((components E).filter (fun C => ¬ (C.card ≤ B))).card := by
    have hu : (components E).filter (fun C => C.card ≤ B) ∪
        (components E).filter (fun C => ¬ (C.card ≤ B)) = components E := by
      ext C; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint ((components E).filter (fun C => C.card ≤ B))
        ((components E).filter (fun C => ¬ (C.card ≤ B))) := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [← hu]
    exact Finset.card_union_of_disjoint hd
  have hneg : (components E).filter (fun C => ¬ (C.card ≤ B)) =
      (components E).filter (fun C => B + 1 ≤ C.card) := by
    apply Finset.filter_congr
    intro C _
    omega
  rw [hneg] at hpart
  unfold numComponents
  push_cast [hpart]
  ring

/-- **Truncated-BFS Cutoff `B` Bias Theorem (`truncated_bfs_bias_le_div_succ`):**
For every graph `(Fin n, E)` and every BFS cutoff `B : ℕ`,
`0 ≤ c(E) - ∑_{v : Fin n} truncRecip E B v ≤ n / (B + 1)`
(`doi:10.1137/S0097539702403244`, `doi:10.1016/j.ipl.2014.05.008`). -/
theorem truncated_bfs_bias_le_div_succ {n : ℕ} (E : Finset (WEdge n)) (B : ℕ) :
    0 ≤ (numComponents E : ℚ) - ∑ v : Fin n, truncRecip E B v ∧
      (numComponents E : ℚ) - ∑ v : Fin n, truncRecip E B v ≤
        (n : ℚ) / ((B : ℚ) + 1) := by
  have hbias := (truncated_bfs_sum_and_exact_bias E B).2
  rw [hbias]
  set Large := (components E).filter (fun C => B + 1 ≤ C.card)
  refine ⟨by positivity, ?_⟩
  have hcard_univ : ∑ C ∈ components E, C.card = n := by
    have hu := components_biUnion_eq_univ E
    have hdisj := components_pairwiseDisjoint E
    have hc := Finset.card_biUnion (s := components E) (t := id) hdisj
    rw [hu, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hlarge_le : Large.card * (B + 1) ≤ n := by
    calc
      Large.card * (B + 1) = ∑ _C ∈ Large, (B + 1) := by simp
      _ ≤ ∑ C ∈ Large, C.card := by
          apply Finset.sum_le_sum
          intro C hC
          exact (Finset.mem_filter.mp hC).2
      _ ≤ ∑ C ∈ components E, C.card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n := hcard_univ
  have hcast : (Large.card : ℚ) * ((B : ℚ) + 1) ≤ (n : ℚ) := by
    exact_mod_cast hlarge_le
  have hBpos : (0 : ℚ) < (B : ℚ) + 1 := by positivity
  exact (le_div_iff₀ hBpos).mpr hcast

/-- **Sharpness of `n / (B + 1)` Truncation Bias (`truncated_bfs_bias_tight_of_uniform_blocks`):**
Whenever every connected component of `E` has size exactly `B + 1` (so `n = c(E) · (B + 1)`),
every vertex has `truncRecip E B v = 0` and the truncation bias equals `n / (B + 1)` **with exact
equality**. -/
theorem truncated_bfs_bias_tight_of_uniform_blocks {n : ℕ} (E : Finset (WEdge n)) (B : ℕ)
    (hunif : ∀ C ∈ components E, C.card = B + 1) :
    (numComponents E : ℚ) - ∑ v : Fin n, truncRecip E B v =
      (n : ℚ) / ((B : ℚ) + 1) := by
  have hbias := (truncated_bfs_sum_and_exact_bias E B).2
  rw [hbias]
  have hfilt : (components E).filter (fun C => B + 1 ≤ C.card) = components E := by
    rw [Finset.filter_eq_self]
    intro C hC
    rw [hunif C hC]
  have hcard_univ : ∑ C ∈ components E, C.card = n := by
    have hu := components_biUnion_eq_univ E
    have hc := Finset.card_biUnion (s := components E) (t := id) (components_pairwiseDisjoint E)
    rw [hu, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hn_eq : (components E).card * (B + 1) = n := by
    calc
      (components E).card * (B + 1) = ∑ _C ∈ components E, (B + 1) := by simp
      _ = ∑ C ∈ components E, C.card :=
          Finset.sum_congr rfl (fun C hC => (hunif C hC).symm)
      _ = n := hcard_univ
  rw [hfilt]
  have hBpos : ((B : ℚ) + 1) ≠ 0 := by positivity
  have hn_q : (n : ℚ) = ((components E).card : ℚ) * ((B : ℚ) + 1) := by
    exact_mod_cast hn_eq.symm
  rw [hn_q, mul_div_cancel_right₀ _ hBpos]

/-! ## Section 4: `CRT '05` Joint Second-Moment Bound & `BKM '14` Dyadic Halving Sharpening -/

/-- Rescaled joint `(vertex, threshold)` estimator `Z(v, k) = n · (W - 1) · truncRecip G^{(k+1)} B v`
whose expectation over uniform `(v, k) ∈ Fin n × Fin (W - 1)` equals the `B`-truncated threshold
component sum `∑_{i=1}^{W-1} c_B(G^{(i)})` (`CRT '05` `doi:10.1137/S0097539702403244`). -/
def crtJointSampleVal {n : ℕ} (G : WeightedGraph n) (W B : ℕ) (v : Fin n) (k : ℕ) : ℚ :=
  (n : ℚ) * ((W - 1 : ℕ) : ℚ) * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v

/-- **`CRT '05` Linear-in-`W` Second-Moment Bound (`crt05_joint_second_moment_bound`):**
Because `0 ≤ truncRecip ≤ 1`, `crtJointSampleVal G W B v k` satisfies
`0 ≤ Z(v, k) ≤ n · (W - 1)` and hence `Z(v, k)² ≤ n · (W - 1) · Z(v, k)` pointwise, proving
`∑_{k < W-1} ∑_v Z(v, k)² ≤ n · (W - 1) · ∑_{k < W-1} ∑_v Z(v, k)`. Dividing by `n · (W - 1)` gives
`𝔼[Z²] ≤ n · (W - 1) · 𝔼[Z]`, which is why `r = O(W / ε²)` (rather than `O(W² / ε²)`) samples
suffice to estimate `w(MST)` within `(1 ± ε)` in **`O(d W ε^{-2} log(dW/ε))`** queries
(`doi:10.1137/S0097539702403244`). -/
theorem crt05_joint_second_moment_bound {n : ℕ} (G : WeightedGraph n) (W B : ℕ) :
    (∀ (v : Fin n) (k : ℕ),
      (crtJointSampleVal G W B v k) ^ 2 ≤
        (n : ℚ) * ((W - 1 : ℕ) : ℚ) * crtJointSampleVal G W B v k) ∧
    (∑ k ∈ Finset.range (W - 1), ∑ v : Fin n, (crtJointSampleVal G W B v k) ^ 2 ≤
      (n : ℚ) * ((W - 1 : ℕ) : ℚ) *
        ∑ k ∈ Finset.range (W - 1), ∑ v : Fin n, crtJointSampleVal G W B v k) := by
  have hpt : ∀ (v : Fin n) (k : ℕ),
      (crtJointSampleVal G W B v k) ^ 2 ≤
        (n : ℚ) * ((W - 1 : ℕ) : ℚ) * crtJointSampleVal G W B v k := by
    intro v k
    unfold crtJointSampleVal
    obtain ⟨h0, h1⟩ := truncRecip_bounds (thresholdEdges G.edgeSet (k + 1)) B v
    set M : ℚ := (n : ℚ) * ((W - 1 : ℕ) : ℚ)
    have hM : 0 ≤ M := by positivity
    have hZ_nonneg : 0 ≤ M * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v :=
      mul_nonneg hM h0
    have hZ_le : M * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v ≤ M := by
      calc
        M * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v ≤ M * 1 :=
          mul_le_mul_of_nonneg_left h1 hM
        _ = M := mul_one M
    calc
      (M * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v) ^ 2 =
          (M * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v) *
          (M * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v) := sq _
      _ ≤ M * (M * truncRecip (thresholdEdges G.edgeSet (k + 1)) B v) :=
          mul_le_mul_of_nonneg_right hZ_le hZ_nonneg
  refine ⟨hpt, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  exact hpt v k

/-- Expected per-sample adjacency queries of `Berenbrink–Krayenhoff–Mallmann-Trenn '14`'s dyadic
halving BFS work schedule (`Pr[expansion cap = 2^j] = 1 / 2^j` across levels `j = 0..L`, each
expanded vertex inspecting at most `d` neighbors, `doi:10.1016/j.ipl.2014.05.008`). -/
def bkm14DyadicSampleWork (d L : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (L + 1), ((1 : ℚ) / (2 : ℚ) ^ j) * ((d : ℚ) * (2 : ℚ) ^ j)

/-- Explicit parametric query-budget upper bound of `CRT '05` MST weight estimation:
`d · W · ⌈1/ε⌉² · logTerm` (`O(d W ε^{-2} log(dW/ε))`, `doi:10.1137/S0097539702403244`). -/
def crt05MSTQueryBudget (d W invEps logDWOverEps : ℕ) : ℕ :=
  d * W * invEps ^ 2 * logDWOverEps

/-- Explicit parametric query-budget upper bound of `BKM '14` single-level additive `± ε n`
connected-component estimation (`O(d ε^{-2} (L + 1)) = O(d ε^{-2} log(1/ε))` for `L = ⌈log₂(1/ε)⌉`,
`doi:10.1016/j.ipl.2014.05.008`), compared against `CRT '05`'s single-level `O(d ε^{-2} log(d/ε))`. -/
def bkm14ComponentQueryBudget (d invEps L : ℕ) : ℕ :=
  d * invEps ^ 2 * (L + 1)

/-- **`BKM '14` Dyadic Halving Work & Per-Level Sharpening Theorem
(`bkm14_dyadic_halving_component_sharpening`, `doi:10.1016/j.ipl.2014.05.008`):**
1. **Exact `log d`-Free Expected Sample Work:** Across `L + 1` dyadic halving levels `j = 0..L`,
   `bkm14DyadicSampleWork d L = d · (L + 1)` (`= O(d log(1/ε))` at `2^L ≈ 1/ε`).
2. **Total Query Budget Across `r = invEps²` Samples:**
   `(invEps : ℚ)² · bkm14DyadicSampleWork d L = bkm14ComponentQueryBudget d invEps L`.
3. **Strict `log d` Shaving Over `CRT '05` Single-Level Bound:** Whenever `1 ≤ d`, `1 ≤ invEps`,
   and `1 ≤ logD` (`d ≥ 2`), `bkm14ComponentQueryBudget d invEps L < d * invEps² * (L + 1 + logD)`. -/
theorem bkm14_dyadic_halving_component_sharpening (d invEps L logD : ℕ) :
    bkm14DyadicSampleWork d L = (d : ℚ) * ((L : ℚ) + 1) ∧
    (invEps : ℚ) ^ 2 * bkm14DyadicSampleWork d L =
      (bkm14ComponentQueryBudget d invEps L : ℚ) ∧
    (1 ≤ d → 1 ≤ invEps → 1 ≤ logD →
      bkm14ComponentQueryBudget d invEps L < d * invEps ^ 2 * (L + 1 + logD)) := by
  have hwork : bkm14DyadicSampleWork d L = (d : ℚ) * ((L : ℚ) + 1) := by
    unfold bkm14DyadicSampleWork
    have hterm : ∀ j ∈ Finset.range (L + 1),
        ((1 : ℚ) / (2 : ℚ) ^ j) * ((d : ℚ) * (2 : ℚ) ^ j) = (d : ℚ) := by
      intro j _
      have h2 : ((2 : ℚ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨hwork, ?_, ?_⟩
  · rw [hwork]
    unfold bkm14ComponentQueryBudget
    push_cast
    ring
  · intro hd hinv hlogD
    unfold bkm14ComponentQueryBudget
    have hprod_pos : 0 < d * invEps ^ 2 :=
      Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hd) (Nat.pow_pos (by omega))
    calc
      d * invEps ^ 2 * (L + 1) < d * invEps ^ 2 * (L + 1) + d * invEps ^ 2 * logD := by
        have hadd : 0 < d * invEps ^ 2 * logD :=
          Nat.mul_pos hprod_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hlogD)
        omega
      _ = d * invEps ^ 2 * (L + 1 + logD) := by ring

/-! ## Section 5: Choice-Free Kernel `decide` Witnesses -/

/-- Concrete connected 5-vertex weighted graph (`W = 4`, `c(G) = 1`) with cycle shortcuts:
edges `(0,1,1)`, `(1,2,2)`, `(0,2,4)`, `(2,3,3)`, `(3,4,1)`, `(1,4,4)`.
Threshold component counts: `c(G^{(1)}) = 3`, `c(G^{(2)}) = 2`, `c(G^{(3)}) = 1`, so
`w(MST) = 5 - 4·1 + (3 + 2 + 1) = 7` (`1 + 2 + 3 + 1 = 7`). -/
def witnessConn5Graph : WeightedGraph 5 where
  edges :=
    [⟨0, 1, 1⟩, ⟨1, 2, 2⟩, ⟨0, 2, 4⟩, ⟨2, 3, 3⟩, ⟨3, 4, 1⟩, ⟨1, 4, 4⟩]

/-- Concrete disconnected 6-vertex weighted graph (`W = 5`, `c(G) = 2`, two disjoint triangles
`{0, 1, 2}` and `{3, 4, 5}`):
edges `(0,1,1)`, `(1,2,3)`, `(0,2,5)`, `(3,4,2)`, `(4,5,4)`, `(3,5,5)`.
True MSF weight is `1 + 3 + 2 + 4 = 10`, whereas `crtConnectedFormula` outputs `15`, exhibiting the
exact `+W(c(G) - 1) = 5 · (2 - 1) = +5` disconnected overcount slack. -/
def witnessDisc6Graph : WeightedGraph 6 where
  edges :=
    [⟨0, 1, 1⟩, ⟨1, 2, 3⟩, ⟨0, 2, 5⟩, ⟨3, 4, 2⟩, ⟨4, 5, 4⟩, ⟨3, 5, 5⟩]

/-- **Choice-Free `decide` Witness 1 (`witness_crt05_connected_mst_5node`):**
Verifies `c(G) = 1`, exact threshold component counts `3, 2, 1`, exact Kruskal MST weight `7`, and
exact `CRT '05` threshold identity `5 - 4 + (3 + 2 + 1) = 7` on `witnessConn5Graph`. -/
theorem witness_crt05_connected_mst_5node :
    numComponents witnessConn5Graph.edgeSet = 1 ∧
    numComponents (thresholdEdges witnessConn5Graph.edgeSet 1) = 3 ∧
    numComponents (thresholdEdges witnessConn5Graph.edgeSet 2) = 2 ∧
    numComponents (thresholdEdges witnessConn5Graph.edgeSet 3) = 1 ∧
    edgeSetWeight (kruskalMSF witnessConn5Graph) = 7 ∧
    crtConnectedFormula witnessConn5Graph 4 = 7 := by
  have hc0 : numComponents witnessConn5Graph.edgeSet = 1 := by decide
  have hc1 : numComponents (thresholdEdges witnessConn5Graph.edgeSet 1) = 3 := by decide
  have hc2 : numComponents (thresholdEdges witnessConn5Graph.edgeSet 2) = 2 := by decide
  have hc3 : numComponents (thresholdEdges witnessConn5Graph.edgeSet 3) = 1 := by decide
  have hw : ∀ e ∈ witnessConn5Graph.edgeSet, 1 ≤ e.w ∧ e.w ≤ 4 := by decide
  have hform : crtConnectedFormula witnessConn5Graph 4 = 7 := by
    unfold crtConnectedFormula
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hc1, hc2, hc3]
  have hmsf : edgeSetWeight (kruskalMSF witnessConn5Graph) = 7 := by
    have hid := (kruskalMSF_isMSF_and_crt05_identity witnessConn5Graph 4 (by decide) hw).2
    have hconn_id : (edgeSetWeight (kruskalMSF witnessConn5Graph) : ℤ) =
        crtConnectedFormula witnessConn5Graph 4 := by
      unfold crtConnectedFormula
      rw [hid, hc0]
      ring
    rw [hform] at hconn_id
    omega
  exact ⟨hc0, hc1, hc2, hc3, hmsf, hform⟩

/-- **Choice-Free `decide` Witness 2 (`witness_disconnected_overcount_plus_five`):**
Verifies on `witnessDisc6Graph` (`n = 6`, `W = 5`, `c(G) = 2`) that `w(MSF) = 10`, the general
`CRT '05` MSF formula `6 - 5·2 + (5 + 4 + 3 + 2) = 10` holds exactly, and the unguarded connected
formula outputs `15`, overcounting by **`+W · (c(G) - 1) = +5`**. -/
theorem witness_disconnected_overcount_plus_five :
    numComponents witnessDisc6Graph.edgeSet = 2 ∧
    edgeSetWeight (kruskalMSF witnessDisc6Graph) = 10 ∧
    (6 : ℤ) - 5 * (numComponents witnessDisc6Graph.edgeSet : ℤ) +
      ∑ k ∈ Finset.range 4,
        (numComponents (thresholdEdges witnessDisc6Graph.edgeSet (k + 1)) : ℤ) = 10 ∧
    crtConnectedFormula witnessDisc6Graph 5 = 15 ∧
    crtConnectedFormula witnessDisc6Graph 5 -
      (edgeSetWeight (kruskalMSF witnessDisc6Graph) : ℤ) = 5 := by
  have hc0 : numComponents witnessDisc6Graph.edgeSet = 2 := by decide
  have hc1 : numComponents (thresholdEdges witnessDisc6Graph.edgeSet 1) = 5 := by decide
  have hc2 : numComponents (thresholdEdges witnessDisc6Graph.edgeSet 2) = 4 := by decide
  have hc3 : numComponents (thresholdEdges witnessDisc6Graph.edgeSet 3) = 3 := by decide
  have hc4 : numComponents (thresholdEdges witnessDisc6Graph.edgeSet 4) = 2 := by decide
  have hw : ∀ e ∈ witnessDisc6Graph.edgeSet, 1 ≤ e.w ∧ e.w ≤ 5 := by decide
  have hsum : ∑ k ∈ Finset.range 4,
      (numComponents (thresholdEdges witnessDisc6Graph.edgeSet (k + 1)) : ℤ) = 14 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hc1, hc2, hc3, hc4]
  have hgen : (6 : ℤ) - 5 * (numComponents witnessDisc6Graph.edgeSet : ℤ) +
      ∑ k ∈ Finset.range 4,
        (numComponents (thresholdEdges witnessDisc6Graph.edgeSet (k + 1)) : ℤ) = 10 := by
    rw [hc0, hsum]; norm_num
  have hform : crtConnectedFormula witnessDisc6Graph 5 = 15 := by
    unfold crtConnectedFormula
    rw [hsum]; norm_num
  have hmsf : edgeSetWeight (kruskalMSF witnessDisc6Graph) = 10 := by
    have hid := (kruskalMSF_isMSF_and_crt05_identity witnessDisc6Graph 5 (by decide) hw).2
    rw [hc0, hsum] at hid
    omega
  refine ⟨hc0, hmsf, hgen, hform, ?_⟩
  rw [hform, hmsf]; norm_num

/-- **Choice-Free `decide` Witness 3 (`witness_reciprocal_and_truncated_bfs_bias`):**
On `thresholdEdges witnessConn5Graph.edgeSet 2` (`n = 5`, components `{0, 1, 2}` of size `3` and
`{3, 4}` of size `2`, so `c(H) = 2`):
- `∑_v 1 / |C_H(v)| = 2`;
- At cutoff `B = 2`, only `{0, 1, 2}` (`size = 3 ≥ B + 1`) is truncated, so `∑_v truncRecip = 1`
  and exact bias is `2 - 1 = 1 ≤ 5 / (2 + 1) = 5 / 3`. -/
theorem witness_reciprocal_and_truncated_bfs_bias :
    let H := thresholdEdges witnessConn5Graph.edgeSet 2
    numComponents H = 2 ∧
    (∑ v : Fin 5, recipCompSize H v) = 2 ∧
    (∑ v : Fin 5, truncRecip H 2 v) = 1 ∧
    (numComponents H : ℚ) - (∑ v : Fin 5, truncRecip H 2 v) = 1 ∧
    (numComponents H : ℚ) - (∑ v : Fin 5, truncRecip H 2 v) ≤ (5 : ℚ) / (2 + 1) := by
  dsimp only
  set H := thresholdEdges witnessConn5Graph.edgeSet 2
  have hc : numComponents H = 2 := by decide
  have h0 : (compOf H 0).card = 3 := by decide
  have h1 : (compOf H 1).card = 3 := by decide
  have h2 : (compOf H 2).card = 3 := by decide
  have h3 : (compOf H 3).card = 2 := by decide
  have h4 : (compOf H 4).card = 2 := by decide
  have hrec : ∑ v : Fin 5, recipCompSize H v = 2 := by
    rw [reciprocal_component_size_sum_eq_numComponents H, hc]
    norm_num
  have htr : ∑ v : Fin 5, truncRecip H 2 v = 1 := by
    have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, truncRecip, h0, h1, h2, h3, h4]
    norm_num
  refine ⟨hc, hrec, htr, ?_, ?_⟩
  · rw [hc, htr]; norm_num
  · rw [hc, htr]; norm_num

end PNP.CRT05SublinearMSTComponentCore
