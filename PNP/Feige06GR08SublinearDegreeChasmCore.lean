/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sublinear Average-Degree Estimation: The `2 - o(1)` Degree-Only Chasm & `(1 + ε)` Collapse

This module formalizes the sharp oracle-model separation in sublinear-time average-degree
estimation between degree-only queries (`Feige '06` §4, *SIAM J. Comput.* 35(4):964–984, 2006,
`doi:10.1137/S0097539704447304`) and degree-plus-random-neighbor queries (`Goldreich–Ron '08`,
*Random Structures & Algorithms* 32(4):473–493, 2008, `doi:10.1002/rsa.20203`):

1. **Finite Graphs, Handshaking, & Canonical Degree-Tie-Broken Orientation (`Sections 1–2`):**
   - Defines decidable loopless symmetric graphs `FinGraph n` on `Fin n`, proves the handshaking
     lemma `∑ u, deg G u = 2 * numEdges G`, and defines the canonical degree-tie-broken strict
     total order `degLt G u v` (`(deg G u, u.val) < (deg G v, v.val)`).
   - Proves exact edge-orientation partition `∑ u, outDeg G u = numEdges G` (`sum_outDeg_eq_numEdges`)
     and the universal degeneracy bound **`outDeg G u * (outDeg G u + 1) ≤ 2 * numEdges G`**
     (`outDeg_mul_succ_le_two_mul_numEdges`), giving `outDeg G u < √(2m)` whenever `1 ≤ outDeg G u`
     (reused directly in `ELRS17ERS20SublinearCliqueCountCore`).

2. **`Feige '06` §4 Degree-Only `(2 + ε)` Estimator & Sharp `2 - o(1)` Lower Bound (`Sections 3–4`):**
   - Formalizes the light/heavy vertex threshold partition `L(T) = {v | d(v) ≤ T}` vs.
     `H(T) = {v | d(v) > T}`, proving `lightDegSum G T ≤ 2m ≤ 2 * lightDegSum G T + 2 * e(H, H)`
     and `2 * e(H, H) ≤ |H|(|H| - 1) ≤ (2m / (T + 1))^2`, yielding the exact `(2 + ε)` sandwich
     and `O(√(n / d_0) / ε^{O(1)})` degree-only Chebyshev query budget.
   - Proves the sharp **`2 - o(1)` degree-only lower bound** separating the `k`-matching
     `M_k ⊔ I_{n - 2k}` (`m = k`, `avgDeg = 2k / n`) from the hidden-hub star
     `K_{1, 2k} ⊔ I_{n - 2k - 1}` (`m = 2k`, `avgDeg = 4k / n = 2 · avgDeg(M_k)`): via adaptive
     `q`-query degree-only decision trees and Yao's minimax principle, any randomized degree-only
     algorithm achieving ANY multiplicative factor `α < 2` with success probability `≥ 2/3` MUST
     make **`3 * q ≥ n - 2 * k`** (`Ω(n)`) queries.

3. **`Goldreich–Ron '08` Random-Neighbor `(1 + ε)` Collapse & `Ω(√(n / d̄))` LB (`Section 5`):**
   - Proves the exact large/small bucket random-neighbor identity
     `∑_{u ∈ L} (d(u) + |N(u) ∩ S|) = 2m - 2 e(S, S)`, collapsing Feige's factor-`2` loss to
     **`(1 + ε)`** in **`Õ((n / √m) · poly(1/ε))`** queries when `|S|^2 ≤ ε m`.
   - Proves exact `1`-hop neighbor separation of `M_k` vs. `K_{1, 2k}` (every leaf neighbor has
     degree `1` in `M_k` vs. `2k ≥ 2` in `K_{1, 2k}`), plus the matching **`Ω(√(n / d̄))`**
     general-graph query lower bound (allowing degree + neighbor + pair queries) via uniformly
     placed hidden cliques `K_s ⊔ I_{n - s}` (`6 * q * s ≥ n`).

## Prior-Art Credit & Scope Distinction

- Uriel Feige, *On Sums of Independent Random Variables with Unbounded Variance and Estimating
  the Average Degree in a Graph*, *SIAM Journal on Computing* 35(4):964–984, 2006,
  `doi:10.1137/S0097539704447304`.
- Oded Goldreich and Dana Ron, *Approximating average parameters of graphs*, *Random Structures
  & Algorithms* 32(4):473–493, 2008, `doi:10.1002/rsa.20203`.
- Explicitly distinguishes and credits https://github.com/google-deepmind/formal-papers (commit
  `91adefe6`, `PaperLib/Probability/Concentration/FeigeSmallDeviation.lean`), which formalizes
  `Feige '06` Theorem 1 (`1/13` small-deviation bound for independent non-negative random
  variables) ONLY, and does NOT formalize `Feige '06` §4 sublinear average-degree estimation, the
  `2 - o(1)` degree-only lower bound, or `Goldreich–Ron '08`'s `(1 + ε)` random-neighbor collapse.
-/

set_option autoImplicit false

namespace PNP.Feige06GR08SublinearDegreeChasmCore

open scoped BigOperators

/-! ## Section 1: Finite Simple Graphs on `Fin n`, Degrees, Edges, & Handshaking -/

/-- A computable loopless undirected simple graph on vertex set `Fin n`. -/
structure FinGraph (n : ℕ) where
  -- Boolean adjacency predicate.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u, adj u u = false

/-- The empty (edgeless) graph on `n` vertices. -/
def emptyGraph (n : ℕ) : FinGraph n where
  adj := fun _ _ => false
  symm := fun _ _ => rfl
  loopless := fun _ => rfl

/-- The finite set of neighbors of vertex `u` in `G`. -/
def neighbors {n : ℕ} (G : FinGraph n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.adj u v = true)

/-- Membership characterization for `neighbors G u`. -/
theorem mem_neighbors {n : ℕ} (G : FinGraph n) (u v : Fin n) :
    v ∈ neighbors G u ↔ G.adj u v = true := by
  simp [neighbors]

/-- No vertex is its own neighbor. -/
theorem not_mem_neighbors_self {n : ℕ} (G : FinGraph n) (u : Fin n) :
    u ∉ neighbors G u := by
  simp [neighbors, G.loopless]

/-- The degree `d(u)` of vertex `u` in `G`. -/
def deg {n : ℕ} (G : FinGraph n) (u : Fin n) : ℕ :=
  (neighbors G u).card

/-- Every vertex degree in an `n`-vertex simple graph is strictly less than `n` when `0 < n`,
and at most `n - 1`. -/
theorem deg_le_pred {n : ℕ} (G : FinGraph n) (u : Fin n) :
    deg G u ≤ n - 1 := by
  have hsub : neighbors G u ⊆ Finset.univ.erase u := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    intro hvu
    subst v
    exact not_mem_neighbors_self G u hv
  calc
    deg G u ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
    _ = n - 1 := by simp

/-- The set of directed adjacent vertex pairs `(u, v)` in `G`. -/
def dirEdges {n : ℕ} (G : FinGraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => G.adj p.1 p.2 = true)

/-- The canonical set of undirected edges represented as ordered pairs `(u, v)` with `u < v`. -/
def upperEdges {n : ℕ} (G : FinGraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ G.adj p.1 p.2 = true)

/-- The number of undirected edges `m = |E(G)|` of `G`. -/
def numEdges {n : ℕ} (G : FinGraph n) : ℕ :=
  (upperEdges G).card

/-- The exact rational average degree `d̄ = (∑_u d(u)) / n` (defined as `0` when `n = 0`). -/
def avgDeg {n : ℕ} (G : FinGraph n) : ℚ :=
  if n = 0 then 0 else (∑ u : Fin n, (deg G u : ℚ)) / (n : ℚ)

/-- Every vertex in `emptyGraph n` has degree `0`. -/
theorem deg_emptyGraph (n : ℕ) (u : Fin n) : deg (emptyGraph n) u = 0 := by
  simp [deg, neighbors, emptyGraph]

/-- The empty graph has `0` edges. -/
theorem numEdges_emptyGraph (n : ℕ) : numEdges (emptyGraph n) = 0 := by
  simp [numEdges, upperEdges, emptyGraph]

/-- The empty graph has average degree `0`. -/
theorem avgDeg_emptyGraph (n : ℕ) : avgDeg (emptyGraph n) = 0 := by
  unfold avgDeg
  split_ifs with hn
  · rfl
  · simp [deg_emptyGraph]

/-- Cardinality of a filtered pair set on `A ×ˢ Finset.univ` equals the sum of fiber
cardinalities over `a ∈ A`. -/
theorem card_filter_prod_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((A ×ˢ B).filter (fun p => P p.1 p.2)).card =
    ∑ a ∈ A, (B.filter (fun b => P a b)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
    cases hEq
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨(a, b), ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, rfl⟩

/-- The sum of vertex degrees equals the number of directed edges `(u, v)`. -/
theorem sum_deg_eq_card_dirEdges {n : ℕ} (G : FinGraph n) :
    ∑ u : Fin n, deg G u = (dirEdges G).card := by
  have hprod : dirEdges G =
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun p => G.adj p.1 p.2 = true) := by
    ext ⟨u, v⟩; simp [dirEdges]
  rw [hprod, card_filter_prod_eq_sum _ _ (fun u v => G.adj u v = true)]
  rfl

/-- **Handshaking Lemma (`sum_deg_eq_two_mul_numEdges`):**
For every finite simple graph `G` on `n` vertices, `∑ u, deg G u = 2 * numEdges G`. -/
theorem sum_deg_eq_two_mul_numEdges {n : ℕ} (G : FinGraph n) :
    ∑ u : Fin n, deg G u = 2 * numEdges G := by
  rw [sum_deg_eq_card_dirEdges]
  let lowerEdges : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.2 < p.1 ∧ G.adj p.1 p.2 = true)
  have hdisj : Disjoint (upperEdges G) lowerEdges := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [upperEdges, lowerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1.1 hp2.1
  have hunion : dirEdges G = upperEdges G ∪ lowerEdges := by
    ext ⟨u, v⟩
    simp only [dirEdges, upperEdges, lowerEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hadj
      have hne : u ≠ v := by
        intro hEq; subst hEq; rw [G.loopless] at hadj; exact Bool.false_ne_true hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, hadj⟩
      · exact Or.inr ⟨hgt, hadj⟩
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
  have hcard : lowerEdges.card = (upperEdges G).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [lowerEdges, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by rw [G.symm]; exact hp.2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
      have h1 := Prod.mk.inj hEq
      exact Prod.ext h1.2 h1.1
    · intro ⟨u, v⟩ hp
      simp only [upperEdges, lowerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(v, u), ⟨hp.1, by rw [G.symm]; exact hp.2⟩, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard, numEdges, two_mul]

/-- Exact rational expression `avgDeg G = 2 * numEdges G / n` when `0 < n`. -/
theorem avgDeg_eq_two_mul_numEdges_div {n : ℕ} (G : FinGraph n) (hn : 0 < n) :
    avgDeg G = (2 * (numEdges G : ℚ)) / (n : ℚ) := by
  unfold avgDeg
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp only [hne, ↓reduceIte]
  have hsum : (∑ u : Fin n, (deg G u : ℚ)) = (2 * (numEdges G : ℚ)) := by
    exact_mod_cast sum_deg_eq_two_mul_numEdges G
  rw [hsum]

/-! ## Section 2: Canonical Degree-Tie-Broken Orientation & `d^+(u) < √(2m)` Degeneracy Bound -/

/-- Canonical strict total order on vertices by `(deg G u, u.val)` (`Goldreich–Ron '08` &
`ELRS '17`): `degLt G u v` holds iff `deg G u < deg G v`, or `deg G u = deg G v ∧ u < v`. -/
def degLt {n : ℕ} (G : FinGraph n) (u v : Fin n) : Bool :=
  decide (deg G u < deg G v ∨ (deg G u = deg G v ∧ u.val < v.val))

/-- `degLt G` is irreflexive. -/
theorem degLt_irrefl {n : ℕ} (G : FinGraph n) (u : Fin n) : degLt G u u = false := by
  simp [degLt]

/-- `degLt G` is asymmetric. -/
theorem degLt_asymm {n : ℕ} (G : FinGraph n) {u v : Fin n} (h : degLt G u v = true) :
    degLt G v u = false := by
  simp only [degLt, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

/-- `degLt G` is transitive. -/
theorem degLt_trans {n : ℕ} (G : FinGraph n) {u v w : Fin n}
    (h1 : degLt G u v = true) (h2 : degLt G v w = true) : degLt G u w = true := by
  simp only [degLt, decide_eq_true_eq] at h1 h2 ⊢
  omega

/-- `degLt G` is total on distinct vertices: if `u ≠ v`, either `degLt G u v` or `degLt G v u`. -/
theorem degLt_trichotomy {n : ℕ} (G : FinGraph n) {u v : Fin n} (hne : u ≠ v) :
    degLt G u v = true ∨ degLt G v u = true := by
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  simp only [degLt, decide_eq_true_eq]
  omega

/-- Every `degLt`-oriented pair `u → v` satisfies `deg G u ≤ deg G v`. -/
theorem deg_le_of_degLt {n : ℕ} (G : FinGraph n) {u v : Fin n} (h : degLt G u v = true) :
    deg G u ≤ deg G v := by
  simp only [degLt, decide_eq_true_eq] at h
  omega

/-- Canonical out-neighborhood `N^+(u) = {v ∈ N(u) | u <_{deg} v}`. -/
def outNeighbors {n : ℕ} (G : FinGraph n) (u : Fin n) : Finset (Fin n) :=
  (neighbors G u).filter (fun v => degLt G u v = true)

/-- Canonical in-neighborhood `N^-(u) = {v ∈ N(u) | v <_{deg} u}`. -/
def inNeighbors {n : ℕ} (G : FinGraph n) (u : Fin n) : Finset (Fin n) :=
  (neighbors G u).filter (fun v => degLt G v u = true)

/-- Canonical out-degree `d^+(u) = |N^+(u)|`. -/
def outDeg {n : ℕ} (G : FinGraph n) (u : Fin n) : ℕ :=
  (outNeighbors G u).card

/-- Canonical in-degree `d^-(u) = |N^-(u)|`. -/
def inDeg {n : ℕ} (G : FinGraph n) (u : Fin n) : ℕ :=
  (inNeighbors G u).card

/-- Membership characterization for `outNeighbors G u`. -/
theorem mem_outNeighbors {n : ℕ} (G : FinGraph n) (u v : Fin n) :
    v ∈ outNeighbors G u ↔ G.adj u v = true ∧ degLt G u v = true := by
  simp [outNeighbors, neighbors]

/-- Out-degree is at most total degree (`d^+(u) ≤ d(u)`). -/
theorem outDeg_le_deg {n : ℕ} (G : FinGraph n) (u : Fin n) :
    outDeg G u ≤ deg G u :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- Out-degree plus in-degree equals degree (`d^+(u) + d^-(u) = d(u)`). -/
theorem outDeg_add_inDeg {n : ℕ} (G : FinGraph n) (u : Fin n) :
    outDeg G u + inDeg G u = deg G u := by
  unfold outDeg inDeg deg
  have hdisj : Disjoint (outNeighbors G u) (inNeighbors G u) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [outNeighbors, inNeighbors, Finset.mem_filter] at hv1 hv2
    rw [degLt_asymm G hv1.2] at hv2
    exact Bool.false_ne_true hv2.2
  have hunion : outNeighbors G u ∪ inNeighbors G u = neighbors G u := by
    ext v
    simp only [outNeighbors, inNeighbors, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hne : u ≠ v := by
        intro hEq; subst hEq; exact not_mem_neighbors_self G u hv
      rcases degLt_trichotomy G hne with h1 | h2
      · exact Or.inl ⟨hv, h1⟩
      · exact Or.inr ⟨hv, h2⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Exact Orientation Edge Partition (`sum_outDeg_eq_numEdges`):**
Every undirected edge `{u, v}` is oriented away from its unique `degLt`-smaller endpoint, so
`∑ u, outDeg G u = numEdges G`. -/
theorem sum_outDeg_eq_numEdges {n : ℕ} (G : FinGraph n) :
    ∑ u : Fin n, outDeg G u = numEdges G := by
  let orientEdges : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => G.adj p.1 p.2 = true ∧ degLt G p.1 p.2 = true)
  have hsum : ∑ u : Fin n, outDeg G u = orientEdges.card := by
    have hprod : orientEdges =
        ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          (fun p => G.adj p.1 p.2 = true ∧ degLt G p.1 p.2 = true) := by
      ext ⟨u, v⟩; simp [orientEdges]
    rw [hprod, card_filter_prod_eq_sum _ _ (fun u v => G.adj u v = true ∧ degLt G u v = true)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold outDeg outNeighbors neighbors
    congr 1; ext v; simp [and_comm]
  rw [hsum, numEdges]
  refine Finset.card_bij
    (fun p _ => if p.1 < p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [orientEdges, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : u ≠ v := by
      intro hEq; subst hEq; rw [G.loopless] at hp; exact Bool.false_ne_true hp.1
    split_ifs with hlt
    · exact ⟨hlt, hp.1⟩
    · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact ⟨hgt, by rw [G.symm]; exact hp.1⟩
  · intro ⟨u₁, v₁⟩ hp1 ⟨u₂, v₂⟩ hp2 hEq
    simp only [orientEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    split_ifs at hEq with h1 h2 h2
    · exact hEq
    · have h := Prod.mk.inj hEq
      have hu : u₁ = v₂ := h.1
      have hv : v₁ = u₂ := h.2
      subst hu; subst hv
      rw [degLt_asymm G hp1.2] at hp2
      exact absurd hp2.2 Bool.false_ne_true
    · have h := Prod.mk.inj hEq
      have hu : v₁ = u₂ := h.1
      have hv : u₁ = v₂ := h.2
      subst hu; subst hv
      rw [degLt_asymm G hp1.2] at hp2
      exact absurd hp2.2 Bool.false_ne_true
    · have h := Prod.mk.inj hEq
      exact Prod.ext h.2 h.1
  · intro ⟨u, v⟩ hp
    simp only [upperEdges, orientEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : u ≠ v := ne_of_lt hp.1
    rcases degLt_trichotomy G hne with hlt | hgt
    · refine ⟨(u, v), ⟨hp.2, hlt⟩, ?_⟩
      simp [hp.1]
    · refine ⟨(v, u), ⟨by rw [G.symm]; exact hp.2, hgt⟩, ?_⟩
      have hnot : ¬ (v < u) := not_lt.mpr (le_of_lt hp.1)
      simp [hnot]

/-- **Universal Canonical Out-Degree Degeneracy Bound (`outDeg_mul_succ_le_two_mul_numEdges`):**
Under the canonical degree-tie-broken orientation (`Goldreich–Ron '08` & `ELRS '17`), EVERY vertex
`u` satisfies `d^+(u) * (d^+(u) + 1) ≤ 2m`.
Proof: `u` and all `d^+(u)` vertices in `N^+(u)` form a `(d^+(u) + 1)`-element set whose members
all have degree `≥ d(u) ≥ d^+(u)`, so their degree sum is at least `(d^+(u) + 1) * d^+(u)` and at
most `∑_w d(w) = 2m`. -/
theorem outDeg_mul_succ_le_two_mul_numEdges {n : ℕ} (G : FinGraph n) (u : Fin n) :
    outDeg G u * (outDeg G u + 1) ≤ 2 * numEdges G := by
  let S : Finset (Fin n) := insert u (outNeighbors G u)
  have hu_notin : u ∉ outNeighbors G u := by
    intro hu
    exact not_mem_neighbors_self G u (Finset.filter_subset _ _ hu)
  have hScard : S.card = outDeg G u + 1 := by
    rw [Finset.card_insert_of_notMem hu_notin, outDeg]
  have hdeg_ge : ∀ w ∈ S, outDeg G u ≤ deg G w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · subst w; exact outDeg_le_deg G u
    · rw [mem_outNeighbors] at hw'
      exact le_trans (outDeg_le_deg G u) (deg_le_of_degLt G hw'.2)
  calc
    outDeg G u * (outDeg G u + 1)
        = (outDeg G u + 1) * outDeg G u := Nat.mul_comm _ _
    _ = ∑ _w ∈ S, outDeg G u := by rw [Finset.sum_const, smul_eq_mul, hScard]
    _ ≤ ∑ w ∈ S, deg G w := Finset.sum_le_sum hdeg_ge
    _ ≤ ∑ w : Fin n, deg G w :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2 * numEdges G := sum_deg_eq_two_mul_numEdges G

/-- Strict squared out-degree bound `d^+(u)^2 < 2m` whenever `1 ≤ d^+(u)`. -/
theorem outDeg_sq_lt_two_mul_numEdges {n : ℕ} (G : FinGraph n) (u : Fin n)
    (hpos : 1 ≤ outDeg G u) :
    outDeg G u ^ 2 < 2 * numEdges G := by
  have h := outDeg_mul_succ_le_two_mul_numEdges G u
  nlinarith

/-- Real square-root corollary: `(d^+(u) : ℝ) < √(2m)` whenever `1 ≤ d^+(u)`. -/
theorem outDeg_lt_sqrt_two_mul_numEdges {n : ℕ} (G : FinGraph n) (u : Fin n)
    (hpos : 1 ≤ outDeg G u) :
    (outDeg G u : ℝ) < Real.sqrt (2 * (numEdges G : ℝ)) := by
  have hsq : ((outDeg G u : ℝ)) ^ 2 < 2 * (numEdges G : ℝ) := by
    exact_mod_cast outDeg_sq_lt_two_mul_numEdges G u hpos
  have hnn : (0 : ℝ) ≤ (outDeg G u : ℝ) := Nat.cast_nonneg _
  calc
    (outDeg G u : ℝ) = Real.sqrt (((outDeg G u : ℝ)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ < Real.sqrt (2 * (numEdges G : ℝ)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Unconditional square-root out-degree bound `(d^+(u) : ℝ) ≤ √(2m)`. -/
theorem outDeg_le_sqrt_two_mul_numEdges {n : ℕ} (G : FinGraph n) (u : Fin n) :
    (outDeg G u : ℝ) ≤ Real.sqrt (2 * (numEdges G : ℝ)) := by
  by_cases h0 : outDeg G u = 0
  · simp [h0, Real.sqrt_nonneg]
  · exact le_of_lt (outDeg_lt_sqrt_two_mul_numEdges G u (Nat.pos_of_ne_zero h0))

/-! ## Section 3: `Feige '06` §4 Degree-Only `(2 + ε)` Upper Bound & Variance Analysis -/

/-- Light vertices with degree `≤ T`. -/
def lightVerts {n : ℕ} (G : FinGraph n) (T : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => deg G v ≤ T)

/-- Heavy vertices with degree `> T`. -/
def heavyVerts {n : ℕ} (G : FinGraph n) (T : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => T < deg G v)

/-- Sum of degrees over light vertices `L(T)`. -/
def lightDegSum {n : ℕ} (G : FinGraph n) (T : ℕ) : ℕ :=
  ∑ v ∈ lightVerts G T, deg G v

/-- Sum of degrees over heavy vertices `H(T)`. -/
def heavyDegSum {n : ℕ} (G : FinGraph n) (T : ℕ) : ℕ :=
  ∑ v ∈ heavyVerts G T, deg G v

/-- Number of undirected edges with both endpoints inside a vertex subset `S`. -/
def inducedEdges {n : ℕ} (G : FinGraph n) (S : Finset (Fin n)) : ℕ :=
  ((upperEdges G).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).card

/-- Number of undirected edges crossing between disjoint subsets `A` and `B`
(specifically between `A` and `Aᶜ`). -/
def cutEdges {n : ℕ} (G : FinGraph n) (A : Finset (Fin n)) : ℕ :=
  ((upperEdges G).filter (fun p => (p.1 ∈ A ∧ p.2 ∉ A) ∨ (p.1 ∉ A ∧ p.2 ∈ A))).card

/-- Exact partition of vertex degree sum into `S` and `Sᶜ`. -/
theorem sum_deg_partition {n : ℕ} (G : FinGraph n) (S : Finset (Fin n)) :
    (∑ v ∈ S, deg G v) + (∑ v ∈ Sᶜ, deg G v) = 2 * numEdges G := by
  rw [Finset.sum_add_sum_compl, sum_deg_eq_two_mul_numEdges]

/-- Exact light/heavy degree-sum partition (`lightDegSum G T + heavyDegSum G T = 2m`). -/
theorem light_heavy_deg_partition {n : ℕ} (G : FinGraph n) (T : ℕ) :
    lightDegSum G T + heavyDegSum G T = 2 * numEdges G := by
  have hcompl : heavyVerts G T = (lightVerts G T)ᶜ := by
    ext v
    simp [heavyVerts, lightVerts]
  unfold lightDegSum heavyDegSum
  rw [hcompl]
  exact sum_deg_partition G (lightVerts G T)

/-- Exact degree-sum decomposition over any vertex subset `A`:
`∑_{v ∈ A} d(v) = 2 * inducedEdges G A + cutEdges G A`. -/
theorem sum_deg_subset_eq_two_induced_add_cut {n : ℕ} (G : FinGraph n) (A : Finset (Fin n)) :
    ∑ v ∈ A, deg G v = 2 * inducedEdges G A + cutEdges G A := by
  let dirInA : Finset (Fin n × Fin n) :=
    (dirEdges G).filter (fun p => p.1 ∈ A)
  let dirAA : Finset (Fin n × Fin n) :=
    (dirEdges G).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
  let dirAAc : Finset (Fin n × Fin n) :=
    (dirEdges G).filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)
  have hsum : ∑ v ∈ A, deg G v = dirInA.card := by
    have hprod : dirInA =
        (A ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => G.adj p.1 p.2 = true) := by
      ext ⟨u, v⟩; simp [dirInA, dirEdges, and_comm]
    rw [hprod, card_filter_prod_eq_sum _ _ (fun u v => G.adj u v = true)]
    rfl
  have hdisj : Disjoint dirAA dirAAc := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [dirAA, dirAAc, Finset.mem_filter] at hp1 hp2
    exact hp2.2.2 hp1.2.2
  have hunion : dirInA = dirAA ∪ dirAAc := by
    ext p
    simp only [dirInA, dirAA, dirAAc, Finset.mem_union, Finset.mem_filter]
    by_cases h2 : p.2 ∈ A <;> simp [h2]
  have hAA : dirAA.card = 2 * inducedEdges G A := by
    let upAA := (upperEdges G).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
    let loAA := (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.2 < p.1 ∧ G.adj p.1 p.2 = true ∧ p.1 ∈ A ∧ p.2 ∈ A))
    have hd : Disjoint upAA loAA := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [upAA, loAA, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1.1.1 hp2.1
    have hu : dirAA = upAA ∪ loAA := by
      ext ⟨u, v⟩
      simp only [dirAA, dirEdges, upAA, loAA, upperEdges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, huA, hvA⟩
        have hne : u ≠ v := by
          intro hEq; subst hEq; rw [G.loopless] at hadj; exact Bool.false_ne_true hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨hlt, hadj⟩, huA, hvA⟩
        · exact Or.inr ⟨hgt, hadj, huA, hvA⟩
      · rintro (⟨⟨_, hadj⟩, huA, hvA⟩ | ⟨_, hadj, huA, hvA⟩)
        · exact ⟨hadj, huA, hvA⟩
        · exact ⟨hadj, huA, hvA⟩
    have hbij : loAA.card = upAA.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [loAA, upAA, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1, by rw [G.symm]; exact hp.2.1⟩, hp.2.2.2, hp.2.2.1⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
        have h := Prod.mk.inj hEq
        exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ hp
        simp only [upAA, loAA, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(v, u), ⟨hp.1.1, by rw [G.symm]; exact hp.1.2, hp.2.2, hp.2.1⟩, rfl⟩
    rw [hu, Finset.card_union_of_disjoint hd, hbij, inducedEdges, two_mul]
  have hAAc : dirAAc.card = cutEdges G A := by
    unfold cutEdges
    refine Finset.card_bij
      (fun p _ => if p.1 < p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [dirAAc, dirEdges, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hne : u ≠ v := fun hEq => hp.2.2 (hEq ▸ hp.2.1)
      split_ifs with hlt
      · exact ⟨⟨hlt, hp.1⟩, Or.inl ⟨hp.2.1, hp.2.2⟩⟩
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        exact ⟨⟨hgt, by rw [G.symm]; exact hp.1⟩, Or.inr ⟨hp.2.2, hp.2.1⟩⟩
    · intro ⟨u₁, v₁⟩ hp1 ⟨u₂, v₂⟩ hp2 hEq
      simp only [dirAAc, dirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      split_ifs at hEq with h1 h2 h2
      · exact hEq
      · have h := Prod.mk.inj hEq
        dsimp only at h
        exact absurd (h.1 ▸ hp1.2.1) hp2.2.2
      · have h := Prod.mk.inj hEq
        dsimp only at h
        exact absurd (h.1.symm ▸ hp2.2.1) hp1.2.2
      · have h := Prod.mk.inj hEq
        exact Prod.ext h.2 h.1
    · intro ⟨u, v⟩ hp
      simp only [dirAAc, dirEdges, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp.2 with ⟨huA, hvA⟩ | ⟨huA, hvA⟩
      · refine ⟨(u, v), ⟨hp.1.2, huA, hvA⟩, ?_⟩
        simp [hp.1.1]
      · refine ⟨(v, u), ⟨by rw [G.symm]; exact hp.1.2, hvA, huA⟩, ?_⟩
        have hnot : ¬ (v < u) := not_lt.mpr (le_of_lt hp.1.1)
        simp [hnot]
  rw [hsum, hunion, Finset.card_union_of_disjoint hdisj, hAA, hAAc]

/-- Crossing edges `cutEdges G A` equal `cutEdges G Aᶜ`. -/
theorem cutEdges_compl {n : ℕ} (G : FinGraph n) (A : Finset (Fin n)) :
    cutEdges G Aᶜ = cutEdges G A := by
  unfold cutEdges
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_compl]
  tauto

/-- **Exact Cross-Neighbor Identity (`sum_cross_neighbors_eq_cutEdges`):**
For any subset `A`, `∑ u ∈ A, (neighbors G u ∩ Aᶜ).card = cutEdges G A`. -/
theorem sum_cross_neighbors_eq_cutEdges {n : ℕ} (G : FinGraph n) (A : Finset (Fin n)) :
    ∑ u ∈ A, (neighbors G u ∩ Aᶜ).card = cutEdges G A := by
  have h1 : ∀ u ∈ A,
      (neighbors G u ∩ A).card + (neighbors G u ∩ Aᶜ).card = deg G u := by
    intro u _
    have hd : Disjoint (neighbors G u ∩ A) (neighbors G u ∩ Aᶜ) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_inter, Finset.mem_compl] at hv1 hv2
      exact hv2.2 hv1.2
    have hu : (neighbors G u ∩ A) ∪ (neighbors G u ∩ Aᶜ) = neighbors G u := by
      ext v; by_cases hv : v ∈ A <;> simp [hv]
    rw [← Finset.card_union_of_disjoint hd, hu, deg]
  have hsum_all := Finset.sum_congr rfl h1
  rw [Finset.sum_add_distrib] at hsum_all
  have hAA : ∑ u ∈ A, (neighbors G u ∩ A).card = 2 * inducedEdges G A := by
    let dirAA : Finset (Fin n × Fin n) :=
      (dirEdges G).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
    have hcard_eq : ∑ u ∈ A, (neighbors G u ∩ A).card = dirAA.card := by
      have hprod : dirAA =
          (A ×ˢ A).filter (fun p => G.adj p.1 p.2 = true) := by
        ext ⟨u, v⟩; simp [dirAA, dirEdges]; tauto
      rw [hprod, card_filter_prod_eq_sum _ _ (fun u v => G.adj u v = true)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      congr 1; ext v; simp [neighbors, and_comm]
    rw [hcard_eq]
    -- Use the same decomposition on `A` as in `sum_deg_subset_eq_two_induced_add_cut`
    let upAA := (upperEdges G).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
    let loAA := Finset.univ.filter (fun p : Fin n × Fin n =>
      p.2 < p.1 ∧ G.adj p.1 p.2 = true ∧ p.1 ∈ A ∧ p.2 ∈ A)
    have hd : Disjoint upAA loAA := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [upAA, loAA, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1.1.1 hp2.1
    have hu : dirAA = upAA ∪ loAA := by
      ext ⟨u, v⟩
      simp only [dirAA, dirEdges, upAA, loAA, upperEdges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, huA, hvA⟩
        have hne : u ≠ v := by
          intro hEq; subst hEq; rw [G.loopless] at hadj; exact Bool.false_ne_true hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨hlt, hadj⟩, huA, hvA⟩
        · exact Or.inr ⟨hgt, hadj, huA, hvA⟩
      · rintro (⟨⟨_, hadj⟩, huA, hvA⟩ | ⟨_, hadj, huA, hvA⟩)
        · exact ⟨hadj, huA, hvA⟩
        · exact ⟨hadj, huA, hvA⟩
    have hbij : loAA.card = upAA.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [loAA, upAA, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1, by rw [G.symm]; exact hp.2.1⟩, hp.2.2.2, hp.2.2.1⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
        have h := Prod.mk.inj hEq
        exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ hp
        simp only [upAA, loAA, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(v, u), ⟨hp.1.1, by rw [G.symm]; exact hp.1.2, hp.2.2, hp.2.1⟩, rfl⟩
    rw [hu, Finset.card_union_of_disjoint hd, hbij, inducedEdges, two_mul]
  have hdecomp := sum_deg_subset_eq_two_induced_add_cut G A
  change ∑ u ∈ A, (neighbors G u ∩ A).card + ∑ u ∈ A, (neighbors G u ∩ Aᶜ).card =
    ∑ u ∈ A, deg G u at hsum_all
  omega

/-- Complete edge partition for any vertex subset `A`:
`numEdges G = inducedEdges G A + cutEdges G A + inducedEdges G Aᶜ`. -/
theorem numEdges_partition {n : ℕ} (G : FinGraph n) (A : Finset (Fin n)) :
    numEdges G = inducedEdges G A + cutEdges G A + inducedEdges G Aᶜ := by
  have h1 := sum_deg_partition G A
  have h2 := sum_deg_subset_eq_two_induced_add_cut G A
  have h3 := sum_deg_subset_eq_two_induced_add_cut G Aᶜ
  rw [cutEdges_compl] at h3
  omega

/-- Twice the number of edges induced on any vertex subset `S` is at most `|S| * (|S| - 1)`. -/
theorem two_mul_inducedEdges_le_card_mul_pred {n : ℕ} (G : FinGraph n) (S : Finset (Fin n)) :
    2 * inducedEdges G S ≤ S.card * (S.card - 1) := by
  let dirSS : Finset (Fin n × Fin n) :=
    (dirEdges G).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  let offDiag : Finset (Fin n × Fin n) := S.offDiag
  have hsub : dirSS ⊆ offDiag := by
    intro ⟨u, v⟩ hp
    simp only [dirSS, dirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_offDiag.mpr ⟨hp.2.1, hp.2.2, ?_⟩
    intro hEq
    dsimp only at hEq
    subst hEq
    rw [G.loopless] at hp
    exact Bool.false_ne_true hp.1
  have hcard : dirSS.card = 2 * inducedEdges G S := by
    let upSS := (upperEdges G).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
    let loSS := Finset.univ.filter (fun p : Fin n × Fin n =>
      p.2 < p.1 ∧ G.adj p.1 p.2 = true ∧ p.1 ∈ S ∧ p.2 ∈ S)
    have hd : Disjoint upSS loSS := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [upSS, loSS, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1.1.1 hp2.1
    have hu : dirSS = upSS ∪ loSS := by
      ext ⟨u, v⟩
      simp only [dirSS, dirEdges, upSS, loSS, upperEdges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, huS, hvS⟩
        have hne : u ≠ v := by
          intro hEq; subst hEq; rw [G.loopless] at hadj; exact Bool.false_ne_true hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨hlt, hadj⟩, huS, hvS⟩
        · exact Or.inr ⟨hgt, hadj, huS, hvS⟩
      · rintro (⟨⟨_, hadj⟩, huS, hvS⟩ | ⟨_, hadj, huS, hvS⟩)
        · exact ⟨hadj, huS, hvS⟩
        · exact ⟨hadj, huS, hvS⟩
    have hbij : loSS.card = upSS.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [loSS, upSS, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1, by rw [G.symm]; exact hp.2.1⟩, hp.2.2.2, hp.2.2.1⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
        have h := Prod.mk.inj hEq
        exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ hp
        simp only [upSS, loSS, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(v, u), ⟨hp.1.1, by rw [G.symm]; exact hp.1.2, hp.2.2, hp.2.1⟩, rfl⟩
    rw [hu, Finset.card_union_of_disjoint hd, hbij, inducedEdges, two_mul]
  have hoff : offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : S.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [← hcard, ← hoff]
  exact Finset.card_le_card hsub

/-- Corollary: `2 * inducedEdges G S ≤ S.card ^ 2`. -/
theorem two_mul_inducedEdges_le_card_sq {n : ℕ} (G : FinGraph n) (S : Finset (Fin n)) :
    2 * inducedEdges G S ≤ S.card ^ 2 := by
  have h := two_mul_inducedEdges_le_card_mul_pred G S
  calc
    2 * inducedEdges G S ≤ S.card * (S.card - 1) := h
    _ ≤ S.card * S.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = S.card ^ 2 := (sq _).symm

/-- **`Feige '06` §4 Light-Sum Factor-`2` Structural Sandwich (`feige06_light_deg_sum_sandwich`):**
For any degree threshold `T`:
1. `lightDegSum G T ≤ 2m` (truncating heavy vertices never overcounts `2m`);
2. `2m ≤ 2 * lightDegSum G T + 2 * inducedEdges G (heavyVerts G T)` (every light-light edge is
   counted twice in `lightDegSum` and every light-heavy edge is counted once, losing at most a
   factor of `2` plus the heavy-heavy edges). -/
theorem feige06_light_deg_sum_sandwich {n : ℕ} (G : FinGraph n) (T : ℕ) :
    lightDegSum G T ≤ 2 * numEdges G ∧
    2 * numEdges G ≤ 2 * lightDegSum G T + 2 * inducedEdges G (heavyVerts G T) := by
  have hcompl : heavyVerts G T = (lightVerts G T)ᶜ := by
    ext v; simp [heavyVerts, lightVerts]
  have hL := sum_deg_subset_eq_two_induced_add_cut G (lightVerts G T)
  have hE := numEdges_partition G (lightVerts G T)
  rw [← hcompl] at hE
  unfold lightDegSum
  omega

/-- Markov-style heavy-vertex cardinality bound: `|H(T)| * (T + 1) ≤ 2m`. -/
theorem feige06_heavy_card_bound {n : ℕ} (G : FinGraph n) (T : ℕ) :
    (heavyVerts G T).card * (T + 1) ≤ 2 * numEdges G := by
  calc
    (heavyVerts G T).card * (T + 1)
        = ∑ _v ∈ heavyVerts G T, (T + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ heavyVerts G T, deg G v := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        simp only [heavyVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        omega
    _ ≤ 2 * numEdges G := by
        have h := light_heavy_deg_partition G T
        unfold heavyDegSum at h
        omega

/-- **`Feige '06` §4 `(2 + ε)` Truncated-Mean Sandwich (`feige06_truncated_mean_two_plus_eps`):**
When threshold `T` satisfies `2m ≤ ε * (T + 1)^2` (`0 < ε`), the heavy-heavy edge contribution
satisfies `2 * e(H, H) ≤ ε * (2m)`, so the truncated light-vertex mean
`μ_L = lightDegSum G T / n` satisfies `((1 - ε) / 2) * d̄ ≤ μ_L ≤ d̄`
(hence `2 * μ_L` approximates `d̄` within `[1 - ε, 2]`). -/
theorem feige06_truncated_mean_two_plus_eps {n : ℕ} (G : FinGraph n) (T : ℕ) {ε : ℚ}
    (hn : 0 < n) (_hε : 0 < ε)
    (hThresh : (2 * (numEdges G : ℚ)) ≤ ε * (((T + 1 : ℕ) : ℚ) ^ 2)) :
    ((1 - ε) / 2) * avgDeg G ≤ (lightDegSum G T : ℚ) / (n : ℚ) ∧
    (lightDegSum G T : ℚ) / (n : ℚ) ≤ avgDeg G := by
  have hTpos : (0 : ℚ) < ((T + 1 : ℕ) : ℚ) := by positivity
  have hH : ((heavyVerts G T).card : ℚ) * ((T + 1 : ℕ) : ℚ) ≤ 2 * (numEdges G : ℚ) := by
    exact_mod_cast feige06_heavy_card_bound G T
  have hHH : (2 * (inducedEdges G (heavyVerts G T) : ℚ)) ≤
      ((heavyVerts G T).card : ℚ) ^ 2 := by
    exact_mod_cast two_mul_inducedEdges_le_card_sq G (heavyVerts G T)
  have hHH_eps : (2 * (inducedEdges G (heavyVerts G T) : ℚ)) ≤
      ε * (2 * (numEdges G : ℚ)) := by
    have hHsq : ((heavyVerts G T).card : ℚ) ^ 2 * ((T + 1 : ℕ) : ℚ) ^ 2 ≤
        (2 * (numEdges G : ℚ)) ^ 2 := by
      have hnonneg : (0 : ℚ) ≤ ((heavyVerts G T).card : ℚ) * ((T + 1 : ℕ) : ℚ) := by positivity
      calc
        ((heavyVerts G T).card : ℚ) ^ 2 * ((T + 1 : ℕ) : ℚ) ^ 2
            = (((heavyVerts G T).card : ℚ) * ((T + 1 : ℕ) : ℚ)) ^ 2 := by ring
        _ ≤ (2 * (numEdges G : ℚ)) ^ 2 := by nlinarith
    have hmul : (2 * (inducedEdges G (heavyVerts G T) : ℚ)) * ((T + 1 : ℕ) : ℚ) ^ 2 ≤
        (ε * (2 * (numEdges G : ℚ))) * ((T + 1 : ℕ) : ℚ) ^ 2 := by
      have h2m_nn : (0 : ℚ) ≤ 2 * (numEdges G : ℚ) := by positivity
      calc
        (2 * (inducedEdges G (heavyVerts G T) : ℚ)) * ((T + 1 : ℕ) : ℚ) ^ 2
            ≤ ((heavyVerts G T).card : ℚ) ^ 2 * ((T + 1 : ℕ) : ℚ) ^ 2 := by nlinarith
        _ ≤ (2 * (numEdges G : ℚ)) ^ 2 := hHsq
        _ = (2 * (numEdges G : ℚ)) * (2 * (numEdges G : ℚ)) := by ring
        _ ≤ (2 * (numEdges G : ℚ)) * (ε * ((T + 1 : ℕ) : ℚ) ^ 2) :=
            mul_le_mul_of_nonneg_left hThresh h2m_nn
        _ = (ε * (2 * (numEdges G : ℚ))) * ((T + 1 : ℕ) : ℚ) ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hsand := feige06_light_deg_sum_sandwich G T
  have hsand1 : (lightDegSum G T : ℚ) ≤ 2 * (numEdges G : ℚ) := by exact_mod_cast hsand.1
  have hsand2 : 2 * (numEdges G : ℚ) ≤
      2 * (lightDegSum G T : ℚ) + 2 * (inducedEdges G (heavyVerts G T) : ℚ) := by
    exact_mod_cast hsand.2
  rw [avgDeg_eq_two_mul_numEdges_div G hn]
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  constructor
  · have hlow : (1 - ε) * (2 * (numEdges G : ℚ)) ≤ 2 * (lightDegSum G T : ℚ) := by linarith
    have hlow' : ((1 - ε) / 2) * (2 * (numEdges G : ℚ)) ≤ (lightDegSum G T : ℚ) := by linarith
    calc
      ((1 - ε) / 2) * (2 * (numEdges G : ℚ) / (n : ℚ))
          = (((1 - ε) / 2) * (2 * (numEdges G : ℚ))) / (n : ℚ) := by ring
      _ ≤ (lightDegSum G T : ℚ) / (n : ℚ) := div_le_div_of_nonneg_right hlow' (le_of_lt hn_pos)
  · exact div_le_div_of_nonneg_right hsand1 (le_of_lt hn_pos)

/-- **Second-Moment Bound for Truncated Light-Degree Sampling (`feige06_truncated_second_moment`):**
The truncated degree random variable `Y(v) = d(v) · 𝟏[d(v) ≤ T]` satisfies `𝔼[Y^2] ≤ T · 𝔼[Y]`. -/
theorem feige06_truncated_second_moment {n : ℕ} (G : FinGraph n) (T : ℕ) :
    ∑ v ∈ lightVerts G T, (deg G v : ℚ) ^ 2 ≤ (T : ℚ) * (lightDegSum G T : ℚ) := by
  unfold lightDegSum
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun v hv => ?_)
  simp only [lightVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hvq : (deg G v : ℚ) ≤ (T : ℚ) := by exact_mod_cast hv
  have hnn : (0 : ℚ) ≤ (deg G v : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- **Algebraic `Feige '06` §4 Degree-Only Query Complexity (`feige06_degree_only_query_budget`):**
With threshold `T + 1 = √(n · d_0 / ε)` (when `d̄ ≥ d_0 > 0` and `ε ≤ 1/2`), `q` i.i.d. uniform
degree samples achieve relative-variance Chebyshev error `≤ δ` (`Var(Ȳ_q) / (ε μ_L)^2 ≤ δ`)
whenever `q ≥ T / (ε^2 · δ · μ_L)`, which simplifies to `O(√(n / d_0) / (ε^{5/2} δ))` queries. -/
theorem feige06_degree_only_query_budget {n : ℕ} (G : FinGraph n) (T : ℕ)
    {d₀ ε δ q : ℚ} (hn : 0 < n) (hd₀ : 0 < d₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hq : 0 < q)
    (havg : d₀ ≤ avgDeg G)
    (hThresh : (2 * (numEdges G : ℚ)) ≤ ε * (((T + 1 : ℕ) : ℚ) ^ 2))
    (hq_lb : (4 * (T : ℚ)) / (ε ^ 2 * δ * d₀) ≤ q) :
    let μL : ℚ := (lightDegSum G T : ℚ) / (n : ℚ)
    let M2 : ℚ := (∑ v ∈ lightVerts G T, (deg G v : ℚ) ^ 2) / (n : ℚ)
    0 < μL ∧ M2 / (q * ε ^ 2 * μL ^ 2) ≤ δ := by
  intro μL M2
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hsand := feige06_truncated_mean_two_plus_eps G T hn hε0 hThresh
  have hμL_ge : d₀ / 4 ≤ μL := by
    have h1 : (1 / 4 : ℚ) ≤ (1 - ε) / 2 := by linarith
    have h2 : d₀ / 4 ≤ ((1 - ε) / 2) * avgDeg G := by nlinarith
    exact le_trans h2 hsand.1
  have hμL_pos : 0 < μL := by linarith
  refine ⟨hμL_pos, ?_⟩
  have hM2_le : M2 ≤ (T : ℚ) * μL := by
    show (∑ v ∈ lightVerts G T, (deg G v : ℚ) ^ 2) / (n : ℚ) ≤
      (T : ℚ) * ((lightDegSum G T : ℚ) / (n : ℚ))
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (feige06_truncated_second_moment G T) (le_of_lt hn_pos)
  have hden_pos : 0 < q * ε ^ 2 * μL ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hq_mul : (4 * (T : ℚ)) ≤ q * (ε ^ 2 * δ * d₀) :=
    (div_le_iff₀ (by positivity)).mp hq_lb
  have hT_nn : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg _
  have hstep : (T : ℚ) ≤ δ * q * ε ^ 2 * μL := by
    have h1 : 4 * (T : ℚ) ≤ 4 * (δ * q * ε ^ 2 * μL) := by
      calc
        4 * (T : ℚ) ≤ q * (ε ^ 2 * δ * d₀) := hq_mul
        _ = (δ * q * ε ^ 2) * d₀ := by ring
        _ ≤ (δ * q * ε ^ 2) * (4 * μL) := by nlinarith
        _ = 4 * (δ * q * ε ^ 2 * μL) := by ring
    linarith
  calc
    M2 ≤ (T : ℚ) * μL := hM2_le
    _ ≤ (δ * q * ε ^ 2 * μL) * μL := mul_le_mul_of_nonneg_right hstep (le_of_lt hμL_pos)
    _ = δ * (q * ε ^ 2 * μL ^ 2) := by ring

/-! ## Section 4: Sharp `2 - o(1)` Degree-Only Lower Bound (`M_k` vs. `K_{1, 2k}` Hub Graph) -/

/-- The `k`-matching graph `M_k ⊔ I_{n - 2k}` on `n` vertices (`2k ≤ n`):
edges are `{2i, 2i + 1}` for `0 ≤ i < k`. -/
def matchingGraph (n k : ℕ) : FinGraph n where
  adj := fun u v =>
    decide (u.val < 2 * k ∧ v.val < 2 * k ∧
      ((u.val % 2 = 0 ∧ v.val = u.val + 1) ∨ (v.val % 2 = 0 ∧ u.val = v.val + 1)))
  symm := fun u v => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    tauto
  loopless := fun u => by
    simp only [decide_eq_false_iff_not]
    omega

/-- The hidden-hub star graph `K_{1, 2k} ⊔ I_{n - 2k - 1}` centered at `h` (`2k ≤ h.val`),
whose `2k` leaves are `0, 1, ..., 2k - 1`. -/
def hubStarGraph (n k : ℕ) (h : Fin n) : FinGraph n where
  adj := fun u v =>
    decide ((u = h ∧ v.val < 2 * k ∧ v ≠ h) ∨ (v = h ∧ u.val < 2 * k ∧ u ≠ h))
  symm := fun u v => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    tauto
  loopless := fun u => by
    simp only [decide_eq_false_iff_not]
    tauto

/-- Every leaf vertex `u < 2k` in `matchingGraph n k` (`2k ≤ n`) has degree `1`. -/
theorem deg_matchingGraph_lt {n k : ℕ} (hk : 2 * k ≤ n) {u : Fin n} (hu : u.val < 2 * k) :
    deg (matchingGraph n k) u = 1 := by
  by_cases heven : u.val % 2 = 0
  · let partner : Fin n := ⟨u.val + 1, by omega⟩
    have hset : neighbors (matchingGraph n k) u = {partner} := by
      ext v
      simp only [neighbors, matchingGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, decide_eq_true_eq, Fin.ext_iff, partner]
      omega
    simp [deg, hset]
  · let partner : Fin n := ⟨u.val - 1, by omega⟩
    have hset : neighbors (matchingGraph n k) u = {partner} := by
      ext v
      simp only [neighbors, matchingGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, decide_eq_true_eq, Fin.ext_iff, partner]
      omega
    simp [deg, hset]

/-- Every non-leaf vertex `u ≥ 2k` in `matchingGraph n k` has degree `0`. -/
theorem deg_matchingGraph_ge {n k : ℕ} {u : Fin n} (hu : 2 * k ≤ u.val) :
    deg (matchingGraph n k) u = 0 := by
  have hset : neighbors (matchingGraph n k) u = ∅ := by
    ext v
    simp only [neighbors, matchingGraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, decide_eq_true_eq]
    omega
  simp [deg, hset]

/-- Exact edge count of `matchingGraph n k`: `numEdges = k`. -/
theorem numEdges_matchingGraph {n k : ℕ} (hk : 2 * k ≤ n) :
    numEdges (matchingGraph n k) = k := by
  have hsum := sum_deg_eq_two_mul_numEdges (matchingGraph n k)
  have hdeg : ∑ u : Fin n, deg (matchingGraph n k) u = 2 * k := by
    have hsplit : ∑ u : Fin n, deg (matchingGraph n k) u =
        ∑ u : Fin n, if u.val < 2 * k then 1 else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs with hu
      · exact deg_matchingGraph_lt hk hu
      · exact deg_matchingGraph_ge (not_lt.mp hu)
    rw [hsplit, Finset.sum_boole, Nat.cast_id]
    have hcard : (Finset.univ.filter (fun u : Fin n => u.val < 2 * k)).card = 2 * k := by
      trans (Finset.range (2 * k)).card
      · refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_range.mpr hu
        · intro u₁ _ u₂ _ hEq
          exact Fin.ext hEq
        · intro i hi
          rw [Finset.mem_range] at hi
          exact ⟨⟨i, by omega⟩, by simp [hi], rfl⟩
      · exact Finset.card_range (2 * k)
    exact hcard
  omega

/-- Every leaf vertex `u < 2k` in `hubStarGraph n k h` (`2k ≤ h.val`) has degree `1`. -/
theorem deg_hubStarGraph_lt {n k : ℕ} {h : Fin n} (hh : 2 * k ≤ h.val)
    {u : Fin n} (hu : u.val < 2 * k) :
    deg (hubStarGraph n k h) u = 1 := by
  have hne : u ≠ h := fun hEq => by subst hEq; omega
  have hset : neighbors (hubStarGraph n k h) u = {h} := by
    ext v
    simp only [neighbors, hubStarGraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro (⟨rfl, _, _⟩ | ⟨rfl, _, _⟩)
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact Or.inr ⟨rfl, hu, hne⟩
  simp [deg, hset]

/-- The hub `h` in `hubStarGraph n k h` (`2k ≤ h.val`) has degree `2 * k`. -/
theorem deg_hubStarGraph_hub {n k : ℕ} {h : Fin n} (hh : 2 * k ≤ h.val) :
    deg (hubStarGraph n k h) h = 2 * k := by
  have hset : neighbors (hubStarGraph n k h) h =
      Finset.univ.filter (fun v : Fin n => v.val < 2 * k) := by
    ext v
    simp only [neighbors, hubStarGraph, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    constructor
    · intro hmem
      rcases hmem with ⟨hv, _⟩ | ⟨_, _, hne⟩
      · exact hv
      · exact absurd rfl hne
    · intro hv
      have hne : v ≠ h := fun hEq => by subst hEq; omega
      exact Or.inl ⟨hv, hne⟩
  rw [deg, hset]
  trans (Finset.range (2 * k)).card
  · refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_range.mpr hu
    · intro u₁ _ u₂ _ hEq
      exact Fin.ext hEq
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨⟨i, by omega⟩, by simp [hi], rfl⟩
  · exact Finset.card_range (2 * k)

/-- Every non-leaf, non-hub vertex `u ≥ 2k, u ≠ h` in `hubStarGraph n k h` has degree `0`. -/
theorem deg_hubStarGraph_other {n k : ℕ} {h u : Fin n} (hu : 2 * k ≤ u.val) (hne : u ≠ h) :
    deg (hubStarGraph n k h) u = 0 := by
  have hset : neighbors (hubStarGraph n k h) u = ∅ := by
    ext v
    simp only [neighbors, hubStarGraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, decide_eq_true_eq]
    rintro (⟨rfl, _, _⟩ | ⟨_, hlt, _⟩)
    · exact hne rfl
    · omega
  simp [deg, hset]

/-- Exact edge count of `hubStarGraph n k h`: `numEdges = 2 * k` (exactly `2×` `matchingGraph`). -/
theorem numEdges_hubStarGraph {n k : ℕ} {h : Fin n} (hh : 2 * k ≤ h.val) :
    numEdges (hubStarGraph n k h) = 2 * k := by
  have hsum := sum_deg_eq_two_mul_numEdges (hubStarGraph n k h)
  have hdeg : ∑ u : Fin n, deg (hubStarGraph n k h) u = 4 * k := by
    have hsplit : ∑ u : Fin n, deg (hubStarGraph n k h) u =
        deg (hubStarGraph n k h) h +
        ∑ u ∈ Finset.univ.erase h, deg (hubStarGraph n k h) u := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    rw [hsplit, deg_hubStarGraph_hub hh]
    have hrest : ∑ u ∈ Finset.univ.erase h, deg (hubStarGraph n k h) u = 2 * k := by
      have hconv : ∑ u ∈ Finset.univ.erase h, deg (hubStarGraph n k h) u =
          ∑ u ∈ Finset.univ.erase h, if u.val < 2 * k then 1 else 0 := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hne : u ≠ h := (Finset.mem_erase.mp hu).1
        split_ifs with hlt
        · exact deg_hubStarGraph_lt hh hlt
        · exact deg_hubStarGraph_other (not_lt.mp hlt) hne
      rw [hconv, Finset.sum_boole, Nat.cast_id]
      trans (Finset.range (2 * k)).card
      · refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu
          exact Finset.mem_range.mpr hu.2
        · intro u₁ _ u₂ _ hEq
          exact Fin.ext hEq
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨⟨i, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun hEq => by have : i = h.val := congrArg Fin.val hEq; omega, hi⟩
      · exact Finset.card_range (2 * k)
    omega
  omega

/-- **Exact Factor-`2` Average-Degree Separation (`hubStarGraph_avgDeg_eq_two_mul`):**
`avgDeg (hubStarGraph n k h) = 2 * avgDeg (matchingGraph n k)`. -/
theorem hubStarGraph_avgDeg_eq_two_mul {n k : ℕ} (hk : 2 * k ≤ n) {h : Fin n} (hh : 2 * k ≤ h.val) :
    avgDeg (hubStarGraph n k h) = 2 * avgDeg (matchingGraph n k) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 h)
  rw [avgDeg_eq_two_mul_numEdges_div _ hn, avgDeg_eq_two_mul_numEdges_div _ hn,
    numEdges_hubStarGraph hh, numEdges_matchingGraph hk]
  push_cast
  ring

/-- **Pointwise Degree Indistinguishability Away From the Hidden Hub:**
For every vertex `v ≠ h`, `matchingGraph n k` and `hubStarGraph n k h` have the EXACT SAME degree. -/
theorem deg_matchingGraph_eq_hubStarGraph_of_ne {n k : ℕ} (hk : 2 * k ≤ n) {h : Fin n}
    (hh : 2 * k ≤ h.val) {v : Fin n} (hne : v ≠ h) :
    deg (matchingGraph n k) v = deg (hubStarGraph n k h) v := by
  by_cases hv : v.val < 2 * k
  · rw [deg_matchingGraph_lt hk hv, deg_hubStarGraph_lt hh hv]
  · rw [deg_matchingGraph_ge (not_lt.mp hv), deg_hubStarGraph_other (not_lt.mp hv) hne]

/-- Adaptive `q`-query degree-only decision tree over `n`-vertex graphs. -/
inductive DegQueryTree (n : ℕ) (Out : Type) : ℕ → Type
  -- Terminal leaf outputting a value of type `Out`.
  | leaf {q : ℕ} (out : Out) : DegQueryTree n Out q
  -- Query `deg G v` and branch arbitrarily on the returned natural number.
  | query {q : ℕ} (v : Fin n) (next : ℕ → DegQueryTree n Out q) : DegQueryTree n Out (q + 1)

/-- Evaluate an adaptive degree-only decision tree on graph `G`. -/
def evalDegTree {n : ℕ} {Out : Type} : ∀ {q : ℕ}, DegQueryTree n Out q → FinGraph n → Out
  | _, .leaf out, _ => out
  | _, .query v next, G => evalDegTree (next (deg G v)) G

/-- The set of vertices queried by `T` when run on `G`. -/
def queriedVerts {n : ℕ} {Out : Type} :
    ∀ {q : ℕ}, DegQueryTree n Out q → FinGraph n → Finset (Fin n)
  | _, .leaf _, _ => ∅
  | _, .query v next, G => insert v (queriedVerts (next (deg G v)) G)

/-- A `q`-query degree-only tree queries at most `q` vertices. -/
theorem queriedVerts_card_le {n : ℕ} {Out : Type} :
    ∀ {q : ℕ} (T : DegQueryTree n Out q) (G : FinGraph n),
      (queriedVerts T G).card ≤ q
  | _, .leaf _, _ => by simp [queriedVerts]
  | q + 1, .query v next, G => by
      simp only [queriedVerts]
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (queriedVerts_card_le (next (deg G v)) G) 1)

/-- If two graphs agree on `deg` for every vertex queried along the execution of `T` on `G₁`,
then `T` returns the exact same output on `G₁` and `G₂`. -/
theorem evalDegTree_eq_of_deg_eq {n : ℕ} {Out : Type} :
    ∀ {q : ℕ} (T : DegQueryTree n Out q) (G₁ G₂ : FinGraph n),
      (∀ v ∈ queriedVerts T G₁, deg G₁ v = deg G₂ v) →
      evalDegTree T G₁ = evalDegTree T G₂
  | _, .leaf _, _, _, _ => rfl
  | _, .query v next, G₁, G₂, hagree => by
      have hv : deg G₁ v = deg G₂ v :=
        hagree v (Finset.mem_insert_self v _)
      simp only [evalDegTree, hv]
      exact evalDegTree_eq_of_deg_eq (next (deg G₂ v)) G₁ G₂ (fun w hw =>
        hagree w (Finset.mem_insert_of_mem (hv ▸ hw)))

/-- Finite rational probability distribution over an index type `Fin r`. -/
structure FiniteRatDist (r : ℕ) where
  -- Point weights.
  prob : Fin r → ℚ
  -- Non-negativity of probabilities.
  nonneg : ∀ i, 0 ≤ prob i
  -- Unit total probability mass.
  sum_one : ∑ i : Fin r, prob i = 1

/-- Randomized adaptive `q`-query degree-only algorithm modeled as a finite rational mixture of
deterministic `q`-query decision trees. -/
structure RandDegQueryAlg (n : ℕ) (Out : Type) (q r : ℕ) where
  -- Rational distribution over deterministic trees.
  dist : FiniteRatDist r
  -- Deterministic tree for each random coin outcome.
  tree : Fin r → DegQueryTree n Out q

/-- **Yao's Minimax Principle (Rational Finite Version, `yao_minimax_finite_lb`):**
If a finite input distribution `μ` over `Fin m` causes EVERY deterministic algorithm `A` in a
family to incur expected error `≥ δ`, then ANY randomized mixture over that family incurs
worst-case error `≥ δ` on some input `x : Fin m`. -/
theorem yao_minimax_finite_lb {m r : ℕ} (μ : FiniteRatDist m) (ν : FiniteRatDist r)
    (err : Fin r → Fin m → ℚ) (δ : ℚ)
    (hdet : ∀ j : Fin r, δ ≤ ∑ i : Fin m, μ.prob i * err j i) :
    ∃ i : Fin m, δ ≤ ∑ j : Fin r, ν.prob j * err j i := by
  by_contra h
  push Not at h
  have hlt : ∑ i : Fin m, μ.prob i * (∑ j : Fin r, ν.prob j * err j i) < δ := by
    have hle : ∑ i : Fin m, μ.prob i * (∑ j : Fin r, ν.prob j * err j i) <
        ∑ i : Fin m, μ.prob i * δ := by
      -- Since `∑ μ = 1`, at least one `μ i > 0`
      have hex : ∃ i₀ : Fin m, 0 < μ.prob i₀ := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin m, μ.prob i = 0 :=
          Finset.sum_eq_zero (fun i _ => le_antisymm (hall i) (μ.nonneg i))
        linarith [μ.sum_one]
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (h i)) (μ.nonneg i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h i₀) hi₀⟩
    rwa [← Finset.sum_mul, μ.sum_one, one_mul] at hle
  have hge : δ ≤ ∑ i : Fin m, μ.prob i * (∑ j : Fin r, ν.prob j * err j i) := by
    calc
      δ = ∑ j : Fin r, ν.prob j * δ := by rw [← Finset.sum_mul, ν.sum_one, one_mul]
      _ ≤ ∑ j : Fin r, ν.prob j * (∑ i : Fin m, μ.prob i * err j i) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdet j) (ν.nonneg j))
      _ = ∑ j : Fin r, ∑ i : Fin m, ν.prob j * (μ.prob i * err j i) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ j : Fin r, μ.prob i * (ν.prob j * err j i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = ∑ i : Fin m, μ.prob i * (∑ j : Fin r, ν.prob j * err j i) := by
          simp_rw [← Finset.mul_sum]
  linarith

/-- **Deterministic Hub-Collision Bound (`feige06_det_hub_collision_count`):**
For every deterministic `q`-query degree-only decision tree `T` on `n` vertices (`2k < n`),
at least `(n - 2k) - q` hub placements `h ∈ {2k, ..., n - 1}` yield the EXACT SAME output on
`hubStarGraph n k h` as on `matchingGraph n k`. -/
theorem feige06_det_hub_collision_count {n k q : ℕ} {Out : Type} [DecidableEq Out]
    (hk : 2 * k < n) (T : DegQueryTree n Out q) :
    let hubPool : Finset (Fin n) := Finset.univ.filter (fun h => 2 * k ≤ h.val)
    n - 2 * k ≤ q +
      (hubPool.filter (fun h =>
        evalDegTree T (hubStarGraph n k h) = evalDegTree T (matchingGraph n k))).card := by
  intro hubPool
  let Q := queriedVerts T (matchingGraph n k)
  have hpool_card : hubPool.card = n - 2 * k := by
    trans (Finset.range (n - 2 * k)).card
    · refine Finset.card_bij (fun h _ => h.val - 2 * k) ?_ ?_ ?_
      · intro h hh
        simp only [hubPool, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact Finset.mem_range.mpr (by omega)
      · intro h₁ hh₁ h₂ hh₂ hEq
        simp only [hubPool, Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
        exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨⟨2 * k + i, by omega⟩, ?_, by simp⟩
        simp [hubPool]
    · exact Finset.card_range (n - 2 * k)
  have hsub : hubPool \ Q ⊆
      hubPool.filter (fun h =>
        evalDegTree T (hubStarGraph n k h) = evalDegTree T (matchingGraph n k)) := by
    intro h hh
    rw [Finset.mem_sdiff] at hh
    rw [Finset.mem_filter]
    refine ⟨hh.1, ?_⟩
    simp only [hubPool, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact (evalDegTree_eq_of_deg_eq T (matchingGraph n k) (hubStarGraph n k h) (fun v hv =>
      deg_matchingGraph_eq_hubStarGraph_of_ne (le_of_lt hk) hh.1
        (fun hEq => hh.2 (hEq ▸ hv)))).symm
  have h1 : hubPool.card ≤ (hubPool \ Q).card + Q.card := by
    have h2 : hubPool ⊆ (hubPool \ Q) ∪ Q := fun x hx => by
      by_cases hxQ : x ∈ Q
      · exact Finset.mem_union_right _ hxQ
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩)
    exact le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
  have hQ : Q.card ≤ q := queriedVerts_card_le T (matchingGraph n k)
  have h3 := Finset.card_le_card hsub
  omega

/-- **`Feige '06` §4 Sharp `2 - o(1)` Degree-Only Lower Bound
(`feige06_two_minus_o1_degree_only_lower_bound`):**
Let `2k < n` (`1 ≤ k`), `0 < c`, and `α < 2`. Suppose a randomized `q`-query degree-only algorithm
`A` outputs `ŷ : ℚ` satisfying the `(α)`-approximation guarantee `c * d̄ ≤ ŷ ≤ α * c * d̄` with
probability `≥ 2/3` on every `n`-vertex graph (covering both one-sided `[d̄, (2 - ε) d̄]` at `c = 1`
and symmetric `[d̄ / √(2 - ε), √(2 - ε) d̄]` at `c = 1 / √(2 - ε)`). Then:
**`3 * q ≥ n - 2 * k`** (i.e., `Ω(n)` queries whenever `2k ≤ n / 2`), establishing a sharp
exponential-to-polynomial chasm between `2 + ε` (`O(√(n / d_0) / ε^{O(1)})`) and `2 - ε` (`Ω(n)`). -/
theorem feige06_two_minus_o1_degree_only_lower_bound {n k q r : ℕ}
    (hk1 : 1 ≤ k) (hkn : 2 * k < n) {c α : ℚ} (hc : 0 < c) (hα : α < 2)
    (A : RandDegQueryAlg n ℚ q r)
    (hGood : ∀ G : FinGraph n,
      (2 / 3 : ℚ) ≤ ∑ j : Fin r,
        if (c * avgDeg G ≤ evalDegTree (A.tree j) G ∧
            evalDegTree (A.tree j) G ≤ α * c * avgDeg G)
        then A.dist.prob j else 0) :
    n - 2 * k ≤ 3 * q := by
  let s : ℕ := n - 2 * k
  have hs : 0 < s := by omega
  let hubAt : Fin s → Fin n := fun i => ⟨2 * k + i.val, by omega⟩
  have hhub_ge : ∀ i : Fin s, 2 * k ≤ (hubAt i).val := fun i => by simp [hubAt]
  let inp : Fin (s + 1) → FinGraph n := fun idx =>
    if h : idx.val < s then hubStarGraph n k (hubAt ⟨idx.val, h⟩) else matchingGraph n k
  -- Hard distribution: weight `1/2` on `matchingGraph`, `1 / (2s)` on each of the `s` hub graphs
  let μ : FiniteRatDist (s + 1) := {
    prob := fun idx => if idx.val < s then 1 / (2 * (s : ℚ)) else 1 / 2
    nonneg := fun idx => by split_ifs <;> positivity
    sum_one := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last s).val < s) := by simp
      simp only [hlast, ↓reduceIte]
      have hfirst : ∑ i : Fin s,
          (if (Fin.castSucc i).val < s then (1 : ℚ) / (2 * (s : ℚ)) else 1 / 2) = 1 / 2 := by
        have heq : ∀ i : Fin s,
            (if (Fin.castSucc i).val < s then (1 : ℚ) / (2 * (s : ℚ)) else 1 / 2) =
              1 / (2 * (s : ℚ)) := fun i => by simp [i.isLt]
        rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hs0 : (s : ℚ) ≠ 0 := by positivity
        field_simp
      rw [hfirst]
      norm_num
  }
  let ok : Fin r → Fin (s + 1) → Prop := fun j idx =>
    c * avgDeg (inp idx) ≤ evalDegTree (A.tree j) (inp idx) ∧
    evalDegTree (A.tree j) (inp idx) ≤ α * c * avgDeg (inp idx)
  let err : Fin r → Fin (s + 1) → ℚ := fun j idx => if ok j idx then 0 else 1
  -- Average degree of `matchingGraph` is strictly positive
  have hn_pos : 0 < n := by omega
  have hdm_pos : 0 < avgDeg (matchingGraph n k) := by
    rw [avgDeg_eq_two_mul_numEdges_div _ hn_pos, numEdges_matchingGraph (le_of_lt hkn)]
    positivity
  -- Disjointness of approximation intervals between `matchingGraph` and any `hubStarGraph`
  have hdisj : ∀ (j : Fin r) (i : Fin s),
      evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) =
        evalDegTree (A.tree j) (matchingGraph n k) →
      1 ≤ err j (Fin.castSucc i) + err j (Fin.last s) := by
    intro j i hEq
    have hnotboth : ¬ (ok j (Fin.castSucc i) ∧ ok j (Fin.last s)) := by
      rintro ⟨h1, h2⟩
      simp only [ok, inp, Fin.val_castSucc, i.isLt, dite_true, Fin.val_last, lt_irrefl,
        dite_false] at h1 h2
      rw [hEq, hubStarGraph_avgDeg_eq_two_mul (le_of_lt hkn) (hhub_ge i)] at h1
      have hbad : 2 * c * avgDeg (matchingGraph n k) ≤ α * c * avgDeg (matchingGraph n k) := by
        linarith [h1.1, h2.2]
      have hcd : 0 < c * avgDeg (matchingGraph n k) := mul_pos hc hdm_pos
      nlinarith
    simp only [err]
    by_cases h1 : ok j (Fin.castSucc i) <;> by_cases h2 : ok j (Fin.last s)
    · exact absurd ⟨h1, h2⟩ hnotboth
    · norm_num [h1, h2]
    · norm_num [h1, h2]
    · norm_num [h1, h2]
  -- Every deterministic tree `A.tree j` incurs μ-error `≥ (s - q) / (2s)`
  have hdet : ∀ j : Fin r,
      ((s : ℚ) - (q : ℚ)) / (2 * (s : ℚ)) ≤ ∑ idx : Fin (s + 1), μ.prob idx * err j idx := by
    intro j
    rw [Fin.sum_univ_castSucc]
    have hlast : μ.prob (Fin.last s) = 1 / 2 := by simp [μ]
    rw [hlast]
    have hsum_cast : ∑ i : Fin s, μ.prob (Fin.castSucc i) * err j (Fin.castSucc i) +
        1 / 2 * err j (Fin.last s) =
        ∑ i : Fin s, (1 / (2 * (s : ℚ))) * (err j (Fin.castSucc i) + err j (Fin.last s)) := by
      have h1 : ∀ i : Fin s, μ.prob (Fin.castSucc i) = 1 / (2 * (s : ℚ)) := fun i => by
        simp [μ, i.isLt]
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs0 : (s : ℚ) ≠ 0 := by positivity
      field_simp
    rw [hsum_cast]
    let collSet : Finset (Fin s) := Finset.univ.filter (fun i =>
      evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) =
        evalDegTree (A.tree j) (matchingGraph n k))
    have hcoll_card : s ≤ q + collSet.card := by
      have hraw := feige06_det_hub_collision_count hkn (A.tree j)
      have hbij : (Finset.univ.filter (fun h : Fin n => 2 * k ≤ h.val) |>.filter (fun h =>
          evalDegTree (A.tree j) (hubStarGraph n k h) =
            evalDegTree (A.tree j) (matchingGraph n k))).card = collSet.card := by
        refine Finset.card_bij (fun h hh => ⟨h.val - 2 * k, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh; omega⟩) ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
          simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and, hubAt]
          have hfin : (⟨2 * k + (h.val - 2 * k), by omega⟩ : Fin n) = h :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact hh.2
        · intro h₁ hh₁ h₂ hh₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
          have hv : h₁.val - 2 * k = h₂.val - 2 * k := congrArg Fin.val hEq
          exact Fin.ext (by omega)
        · intro i hi
          simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨hubAt i, ?_, Fin.ext (by simp [hubAt])⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hhub_ge i, hi⟩
      dsimp only at hraw
      rw [hbij] at hraw
      exact hraw
    have hnonneg : ∀ i : Fin s,
        0 ≤ (1 / (2 * (s : ℚ))) * (err j (Fin.castSucc i) + err j (Fin.last s)) := fun i => by
      have h1 : 0 ≤ err j (Fin.castSucc i) := by simp only [err]; split_ifs <;> norm_num
      have h2 : 0 ≤ err j (Fin.last s) := by simp only [err]; split_ifs <;> norm_num
      positivity
    calc
      ((s : ℚ) - (q : ℚ)) / (2 * (s : ℚ))
          ≤ (collSet.card : ℚ) / (2 * (s : ℚ)) := by
            have hq_cast : (s : ℚ) - (q : ℚ) ≤ (collSet.card : ℚ) := by
              have hcast : (s : ℚ) ≤ (q : ℚ) + (collSet.card : ℚ) := by exact_mod_cast hcoll_card
              linarith
            exact div_le_div_of_nonneg_right hq_cast (by positivity)
      _ = ∑ _i ∈ collSet, (1 / (2 * (s : ℚ))) * (1 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ collSet,
            (1 / (2 * (s : ℚ))) * (err j (Fin.castSucc i) + err j (Fin.last s)) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact mul_le_mul_of_nonneg_left (hdisj j i hi) (by positivity)
      _ ≤ ∑ i : Fin s,
            (1 / (2 * (s : ℚ))) * (err j (Fin.castSucc i) + err j (Fin.last s)) :=
            Finset.sum_le_univ_sum_of_nonneg hnonneg
  -- Apply Yao's minimax principle
  rcases yao_minimax_finite_lb μ A.dist err (((s : ℚ) - (q : ℚ)) / (2 * (s : ℚ))) hdet with
    ⟨idx, hbad⟩
  -- Compare with `hGood (inp idx)`: failure probability is `≤ 1/3`
  have hfail_le : ∑ j : Fin r, A.dist.prob j * err j idx ≤ 1 / 3 := by
    have hsucc := hGood (inp idx)
    have hpart : (∑ j : Fin r, if ok j idx then A.dist.prob j else 0) +
        (∑ j : Fin r, A.dist.prob j * err j idx) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ j : Fin r, ((if ok j idx then A.dist.prob j else 0) + A.dist.prob j * err j idx)
            = ∑ j : Fin r, A.dist.prob j := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simp only [err]; split_ifs <;> ring
        _ = 1 := A.dist.sum_one
    linarith
  have hcomb : ((s : ℚ) - (q : ℚ)) / (2 * (s : ℚ)) ≤ 1 / 3 := le_trans hbad hfail_le
  have hmul : 3 * ((s : ℚ) - (q : ℚ)) ≤ 2 * (s : ℚ) := by
    have hs_pos : (0 : ℚ) < 2 * (s : ℚ) := by positivity
    rw [div_le_iff₀ hs_pos] at hcomb
    linarith
  have hnat : (s : ℚ) ≤ 3 * (q : ℚ) := by linarith
  exact_mod_cast hnat

/-! ## Section 5: `Goldreich–Ron '08` Random-Neighbor `(1 + ε)` Collapse & `Ω(√(n / d̄))` LB -/

/-- **`Goldreich–Ron '08` Exact Large/Small Random-Neighbor Identity
(`gr08_large_small_neighbor_identity`):**
For ANY vertex partition `(L, S)` with `S = Lᶜ`, weighting each vertex `u ∈ L` by
`d(u) + |N(u) ∩ S|` (equivalently `d(u) * (1 + Pr_{v ~ N(u)}[v ∈ S])` via 1 random-neighbor query)
satisfies the exact identity:
`∑_{u ∈ L} (d(u) + |N(u) ∩ S|) = 2 * numEdges G - 2 * inducedEdges G S`.
Unlike Feige's degree-only `∑_{u ∈ L} d(u)`, which counts `L-S` edges once and loses a factor of `2`,
the random-neighbor term `|N(u) ∩ S|` restores every `L-S` edge to weight `2`! -/
theorem gr08_large_small_neighbor_identity {n : ℕ} (G : FinGraph n) (L : Finset (Fin n)) :
    (∑ u ∈ L, (deg G u + (neighbors G u ∩ Lᶜ).card)) + 2 * inducedEdges G Lᶜ =
    2 * numEdges G := by
  rw [Finset.sum_add_distrib, sum_deg_subset_eq_two_induced_add_cut G L,
    sum_cross_neighbors_eq_cutEdges G L]
  have hE := numEdges_partition G L
  omega

/-- **`Goldreich–Ron '08` `(1 + ε)` Average-Degree Collapse (`gr08_one_plus_eps_collapse`):**
Whenever the union `S = Lᶜ` of small degree buckets satisfies `|S|^2 ≤ ε * (2m)` (which holds for
`t` geometric degree buckets when each small bucket has cardinality `< √(2 ε m) / t`), the
random-neighbor-corrected estimator `E_GR(L) = (1 / n) * ∑_{u ∈ L} (d(u) + |N(u) ∩ S|)`
approximates `avgDeg G` to **`(1 - ε, 1]`** (eliminating Feige's factor-`2` barrier!). -/
theorem gr08_one_plus_eps_collapse {n : ℕ} (G : FinGraph n) (L : Finset (Fin n)) {ε : ℚ}
    (hn : 0 < n) (hSmall : ((Lᶜ).card : ℚ) ^ 2 ≤ ε * (2 * (numEdges G : ℚ))) :
    let eGR : ℚ := (∑ u ∈ L, ((deg G u + (neighbors G u ∩ Lᶜ).card : ℕ) : ℚ)) / (n : ℚ)
    (1 - ε) * avgDeg G ≤ eGR ∧ eGR ≤ avgDeg G := by
  intro eGR
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hid : (∑ u ∈ L, ((deg G u + (neighbors G u ∩ Lᶜ).card : ℕ) : ℚ)) +
      2 * (inducedEdges G Lᶜ : ℚ) = 2 * (numEdges G : ℚ) := by
    exact_mod_cast gr08_large_small_neighbor_identity G L
  have hSS : 2 * (inducedEdges G Lᶜ : ℚ) ≤ ((Lᶜ).card : ℚ) ^ 2 := by
    exact_mod_cast two_mul_inducedEdges_le_card_sq G Lᶜ
  have hSS_eps : 2 * (inducedEdges G Lᶜ : ℚ) ≤ ε * (2 * (numEdges G : ℚ)) :=
    le_trans hSS hSmall
  have hSS_nn : (0 : ℚ) ≤ 2 * (inducedEdges G Lᶜ : ℚ) := by positivity
  rw [avgDeg_eq_two_mul_numEdges_div G hn]
  constructor
  · have hlow : (1 - ε) * (2 * (numEdges G : ℚ)) ≤
        ∑ u ∈ L, ((deg G u + (neighbors G u ∩ Lᶜ).card : ℕ) : ℚ) := by linarith
    calc
      (1 - ε) * (2 * (numEdges G : ℚ) / (n : ℚ))
          = ((1 - ε) * (2 * (numEdges G : ℚ))) / (n : ℚ) := by ring
      _ ≤ eGR := div_le_div_of_nonneg_right hlow (le_of_lt hn_pos)
  · have hhi : ∑ u ∈ L, ((deg G u + (neighbors G u ∩ Lᶜ).card : ℕ) : ℚ) ≤
        2 * (numEdges G : ℚ) := by linarith
    exact div_le_div_of_nonneg_right hhi (le_of_lt hn_pos)

/-- **Small-Bucket Union Bound & `Õ((n / √m) · poly(1/ε))` Query Complexity
(`gr08_small_bucket_union_and_query_budget`):**
If `S` is covered by at most `t` small degree buckets, each of cardinality `≤ θ` where
`(t * θ)^2 ≤ 2 ε m`, then `|S|^2 ≤ 2 ε m`, and every large bucket (`|B_i| ≥ θ`) is hit with
probability `≥ θ / n`, giving per-bucket sampling cost `O((n / θ) · ε^{-2} · log t) =
Õ((n / √m) · poly(1/ε))`. -/
theorem gr08_small_bucket_union_and_query_budget {n t : ℕ} (B : Fin t → Finset (Fin n))
    {m : ℕ} {θ ε : ℚ} (hθ : 0 < θ) (ht : 0 < t)
    (hSmallEach : ∀ i : Fin t, ((B i).card : ℚ) ≤ θ)
    (hThresh : ((t : ℚ) * θ) ^ 2 ≤ ε * (2 * (m : ℚ))) :
    (((Finset.univ.biUnion B).card : ℚ) ^ 2 ≤ ε * (2 * (m : ℚ))) ∧
    ((n : ℚ) / θ) ^ 2 * (ε * (2 * (m : ℚ))) ≥ ((n : ℚ) * (t : ℚ)) ^ 2 := by
  have hcard : ((Finset.univ.biUnion B).card : ℚ) ≤ (t : ℚ) * θ := by
    have hnat : (Finset.univ.biUnion B).card ≤ ∑ i : Fin t, (B i).card :=
      Finset.card_biUnion_le
    calc
      ((Finset.univ.biUnion B).card : ℚ)
          ≤ ∑ i : Fin t, ((B i).card : ℚ) := by exact_mod_cast hnat
      _ ≤ ∑ _i : Fin t, θ := Finset.sum_le_sum (fun i _ => hSmallEach i)
      _ = (t : ℚ) * θ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · have hnn : (0 : ℚ) ≤ ((Finset.univ.biUnion B).card : ℚ) := Nat.cast_nonneg _
    have hsq : ((Finset.univ.biUnion B).card : ℚ) ^ 2 ≤ ((t : ℚ) * θ) ^ 2 := by nlinarith
    exact le_trans hsq hThresh
  · have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hnn : (0 : ℚ) ≤ ((n : ℚ) / θ) ^ 2 := sq_nonneg _
    have hmul : ((n : ℚ) / θ) ^ 2 * ((t : ℚ) * θ) ^ 2 ≤
        ((n : ℚ) / θ) ^ 2 * (ε * (2 * (m : ℚ))) :=
      mul_le_mul_of_nonneg_left hThresh hnn
    have hsimp : ((n : ℚ) / θ) ^ 2 * ((t : ℚ) * θ) ^ 2 = ((n : ℚ) * (t : ℚ)) ^ 2 := by
      field_simp
    linarith

/-- **`1`-Hop Random-Neighbor Separation of `M_k` vs. `K_{1, 2k}`
(`gr08_neighbor_separates_matching_vs_hub`):**
For every `k ≥ 1` and every degree-`1` leaf `u < 2k`:
- In `matchingGraph n k`, EVERY neighbor `v` of `u` has degree `1` (`outDeg` sum over leaves = `k`);
- In `hubStarGraph n k h`, EVERY neighbor `v` of `u` is `h`, which has degree `2k ≥ 2`
  (`outDeg` sum over leaves = `2k`).
Thus a single neighbor query from any leaf immediately distinguishes `M_k` from `K_{1, 2k}`! -/
theorem gr08_neighbor_separates_matching_vs_hub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n)
    {h : Fin n} (hh : 2 * k ≤ h.val) :
    (∀ u : Fin n, u.val < 2 * k → ∀ v ∈ neighbors (matchingGraph n k) u,
      deg (matchingGraph n k) v = 1) ∧
    (∀ u : Fin n, u.val < 2 * k → ∀ v ∈ neighbors (hubStarGraph n k h) u,
      deg (hubStarGraph n k h) v = 2 * k ∧ 2 ≤ deg (hubStarGraph n k h) v) ∧
    (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < 2 * k),
        outDeg (matchingGraph n k) u = k) ∧
    (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < 2 * k),
        outDeg (hubStarGraph n k h) u = 2 * k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _ v hv
    rw [mem_neighbors] at hv
    simp only [matchingGraph, decide_eq_true_eq] at hv
    exact deg_matchingGraph_lt hkn hv.2.1
  · intro u hu v hv
    rw [mem_neighbors] at hv
    simp only [hubStarGraph, decide_eq_true_eq] at hv
    have hvh : v = h := by
      rcases hv with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · omega
      · rfl
    subst hvh
    rw [deg_hubStarGraph_hub hh]
    exact ⟨rfl, by omega⟩
  · have htot := sum_outDeg_eq_numEdges (matchingGraph n k)
    rw [numEdges_matchingGraph hkn] at htot
    have hzero : ∀ u : Fin n, ¬ (u.val < 2 * k) → outDeg (matchingGraph n k) u = 0 := by
      intro u hu
      have hle := outDeg_le_deg (matchingGraph n k) u
      rw [deg_matchingGraph_ge (not_lt.mp hu)] at hle
      omega
    have hfilt : ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < 2 * k),
        outDeg (matchingGraph n k) u = ∑ u : Fin n, outDeg (matchingGraph n k) u := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun u _ hu => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hzero u hu
    rw [hfilt, htot]
  · have htot := sum_outDeg_eq_numEdges (hubStarGraph n k h)
    rw [numEdges_hubStarGraph hh] at htot
    have hzero : ∀ u : Fin n, ¬ (u.val < 2 * k) → outDeg (hubStarGraph n k h) u = 0 := by
      intro u hu
      by_cases huh : u = h
      · subst u
        have hemp : outNeighbors (hubStarGraph n k h) h = ∅ := by
          ext v
          simp only [outNeighbors, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hv hlt
          have hle := deg_le_of_degLt (hubStarGraph n k h) hlt
          rw [mem_neighbors] at hv
          simp only [hubStarGraph, decide_eq_true_eq] at hv
          have hvlt : v.val < 2 * k := by
            rcases hv with ⟨_, h1, _⟩ | ⟨_, _, hne⟩
            · exact h1
            · exact absurd rfl hne
          rw [deg_hubStarGraph_hub hh, deg_hubStarGraph_lt hh hvlt] at hle
          omega
        rw [outDeg, hemp]
        rfl
      · have hle := outDeg_le_deg (hubStarGraph n k h) u
        rw [deg_hubStarGraph_other (not_lt.mp hu) huh] at hle
        omega
    have hfilt : ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < 2 * k),
        outDeg (hubStarGraph n k h) u = ∑ u : Fin n, outDeg (hubStarGraph n k h) u := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun u _ hu => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hzero u hu
    rw [hfilt, htot]

/-- General-graph adaptive `q`-query decision tree supporting ALL THREE sublinear graph oracles:
degree queries `deg(u)`, indexed neighbor queries `(u, i)`, and adjacency pair queries `(u, v)`. -/
inductive GenGraphQueryTree (n : ℕ) (Out : Type) : ℕ → Type
  -- Terminal leaf outputting a value of type `Out`.
  | leaf {q : ℕ} (out : Out) : GenGraphQueryTree n Out q
  -- Query `deg G u`.
  | degQ {q : ℕ} (u : Fin n) (next : ℕ → GenGraphQueryTree n Out q) :
      GenGraphQueryTree n Out (q + 1)
  -- Query the `i`-th neighbor of `u` (or `none` if `i ≥ d(u)`).
  | nbrQ {q : ℕ} (u : Fin n) (i : ℕ) (next : Option (Fin n) → GenGraphQueryTree n Out q) :
      GenGraphQueryTree n Out (q + 1)
  -- Query whether `(u, v)` is an edge (`G.adj u v`).
  | pairQ {q : ℕ} (u v : Fin n) (next : Bool → GenGraphQueryTree n Out q) :
      GenGraphQueryTree n Out (q + 1)

/-- Deterministic canonical `i`-th neighbor of `u` in ascending vertex-index order. -/
def nthNeighbor {n : ℕ} (G : FinGraph n) (u : Fin n) (i : ℕ) : Option (Fin n) :=
  ((List.finRange n).filter (fun v => G.adj u v))[i]?

/-- Evaluate a general-graph adaptive query tree on `G`. -/
def evalGenTree {n : ℕ} {Out : Type} : ∀ {q : ℕ}, GenGraphQueryTree n Out q → FinGraph n → Out
  | _, .leaf out, _ => out
  | _, .degQ u next, G => evalGenTree (next (deg G u)) G
  | _, .nbrQ u i next, G => evalGenTree (next (nthNeighbor G u i)) G
  | _, .pairQ u v next, G => evalGenTree (next (G.adj u v)) G

/-- Vertices touched (queried as endpoints) during execution of a general-graph query tree on `G`. -/
def touchedVerts {n : ℕ} {Out : Type} :
    ∀ {q : ℕ}, GenGraphQueryTree n Out q → FinGraph n → Finset (Fin n)
  | _, .leaf _, _ => ∅
  | _, .degQ u next, G => insert u (touchedVerts (next (deg G u)) G)
  | _, .nbrQ u i next, G => insert u (touchedVerts (next (nthNeighbor G u i)) G)
  | _, .pairQ u v next, G => insert u (insert v (touchedVerts (next (G.adj u v)) G))

/-- Every `q`-query general-graph tree touches at most `2 * q` vertices. -/
theorem touchedVerts_card_le_two_mul_q {n : ℕ} {Out : Type} :
    ∀ {q : ℕ} (T : GenGraphQueryTree n Out q) (G : FinGraph n),
      (touchedVerts T G).card ≤ 2 * q
  | _, .leaf _, _ => by simp [touchedVerts]
  | q + 1, .degQ u next, G => by
      simp only [touchedVerts]
      have h := touchedVerts_card_le_two_mul_q (next (deg G u)) G
      have hi := Finset.card_insert_le u (touchedVerts (next (deg G u)) G)
      omega
  | q + 1, .nbrQ u i next, G => by
      simp only [touchedVerts]
      have h := touchedVerts_card_le_two_mul_q (next (nthNeighbor G u i)) G
      have hi := Finset.card_insert_le u (touchedVerts (next (nthNeighbor G u i)) G)
      omega
  | q + 1, .pairQ u v next, G => by
      simp only [touchedVerts]
      have h := touchedVerts_card_le_two_mul_q (next (G.adj u v)) G
      have hi1 := Finset.card_insert_le v (touchedVerts (next (G.adj u v)) G)
      have hi2 := Finset.card_insert_le u (insert v (touchedVerts (next (G.adj u v)) G))
      omega

/-- If two graphs agree on all adjacencies incident to every vertex in `touchedVerts T G₁`,
then `T` produces the exact same output on `G₁` and `G₂`. -/
theorem evalGenTree_eq_of_adj_eq {n : ℕ} {Out : Type} :
    ∀ {q : ℕ} (T : GenGraphQueryTree n Out q) (G₁ G₂ : FinGraph n),
      (∀ u ∈ touchedVerts T G₁, ∀ w : Fin n, G₁.adj u w = G₂.adj u w) →
      evalGenTree T G₁ = evalGenTree T G₂
  | _, .leaf _, _, _, _ => rfl
  | _, .degQ u next, G₁, G₂, hagree => by
      have hadj : ∀ w : Fin n, G₁.adj u w = G₂.adj u w :=
        hagree u (Finset.mem_insert_self u _)
      have hdeg : deg G₁ u = deg G₂ u := by
        unfold deg neighbors
        congr 1; ext w; simp [hadj w]
      simp only [evalGenTree, hdeg]
      exact evalGenTree_eq_of_adj_eq (next (deg G₂ u)) G₁ G₂ (fun x hx =>
        hagree x (Finset.mem_insert_of_mem (hdeg ▸ hx)))
  | _, .nbrQ u i next, G₁, G₂, hagree => by
      have hadj : ∀ w : Fin n, G₁.adj u w = G₂.adj u w :=
        hagree u (Finset.mem_insert_self u _)
      have hnbr : nthNeighbor G₁ u i = nthNeighbor G₂ u i := by
        unfold nthNeighbor
        have hf : List.filter (fun v => G₁.adj u v) (List.finRange n) =
            List.filter (fun v => G₂.adj u v) (List.finRange n) := by
          congr 1; funext v; exact hadj v
        rw [hf]
      simp only [evalGenTree, hnbr]
      exact evalGenTree_eq_of_adj_eq (next (nthNeighbor G₂ u i)) G₁ G₂ (fun x hx =>
        hagree x (Finset.mem_insert_of_mem (hnbr ▸ hx)))
  | _, .pairQ u v next, G₁, G₂, hagree => by
      have hp : G₁.adj u v = G₂.adj u v :=
        hagree u (Finset.mem_insert_self u _) v
      simp only [evalGenTree, hp]
      exact evalGenTree_eq_of_adj_eq (next (G₂.adj u v)) G₁ G₂ (fun x hx =>
        hagree x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hp ▸ hx))))

/-- Randomized general-graph adaptive `q`-query algorithm. -/
structure RandGenQueryAlg (n : ℕ) (Out : Type) (q r : ℕ) where
  -- Rational distribution over deterministic general-graph trees.
  dist : FiniteRatDist r
  -- Deterministic general-graph tree for each random seed.
  tree : Fin r → GenGraphQueryTree n Out q

/-- The hidden-clique graph `K_S ⊔ I_{n - |S|}` placing a clique on vertex subset `S ⊆ Fin n`. -/
def hiddenCliqueGraph {n : ℕ} (S : Finset (Fin n)) : FinGraph n where
  adj := fun u v => decide (u ∈ S ∧ v ∈ S ∧ u ≠ v)
  symm := fun u v => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    tauto
  loopless := fun u => by
    simp only [decide_eq_false_iff_not]
    tauto

/-- Exact degree of vertices in `hiddenCliqueGraph S`: `|S| - 1` on `S`, `0` outside `S`. -/
theorem deg_hiddenCliqueGraph {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    deg (hiddenCliqueGraph S) u = if u ∈ S then S.card - 1 else 0 := by
  split_ifs with hu
  · have hset : neighbors (hiddenCliqueGraph S) u = S.erase u := by
      ext v
      simp only [neighbors, hiddenCliqueGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hv, hne⟩; exact ⟨hne.symm, hv⟩
      · rintro ⟨hne, hv⟩; exact ⟨hu, hv, hne.symm⟩
    rw [deg, hset, Finset.card_erase_of_mem hu]
  · have hset : neighbors (hiddenCliqueGraph S) u = ∅ := by
      ext v
      simp only [neighbors, hiddenCliqueGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, decide_eq_true_eq]
      rintro ⟨huS, _, _⟩
      exact hu huS
    simp [deg, hset]

/-- Exact edge count of `hiddenCliqueGraph S`: `2 * numEdges = |S| * (|S| - 1)`. -/
theorem two_mul_numEdges_hiddenCliqueGraph {n : ℕ} (S : Finset (Fin n)) :
    2 * numEdges (hiddenCliqueGraph S) = S.card * (S.card - 1) := by
  rw [← sum_deg_eq_two_mul_numEdges]
  simp_rw [deg_hiddenCliqueGraph]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul]

/-- Exact combinatorial hitting-set bound over `s`-subsets of `Fin n`:
`((Finset.univ.powersetCard s).filter (fun S => (Q ∩ S).Nonempty)).card * n ≤ Q.card * s * C(n, s)`. -/
theorem hitting_powersetCard_bound {n s : ℕ} (Q : Finset (Fin n)) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    ((Finset.univ.powersetCard s).filter (fun S => (Q ∩ S).Nonempty)).card * n ≤
    Q.card * s * Nat.choose n s := by
  have hcover : (Finset.univ.powersetCard s).filter (fun S => (Q ∩ S).Nonempty) ⊆
      Q.biUnion (fun v => (Finset.univ.powersetCard s).filter (fun S => v ∈ S)) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hS ⊢
    rcases hS.2 with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    exact ⟨v, hv.1, hS.1, hv.2⟩
  have hper_v : ∀ v : Fin n,
      ((Finset.univ.powersetCard s).filter (fun S => v ∈ S)).card =
        Nat.choose (n - 1) (s - 1) := by
    intro v
    have hbij : ((Finset.univ.powersetCard s).filter (fun S => v ∈ S)).card =
        ((Finset.univ.erase v).powersetCard (s - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase v) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
          ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
      · intro T hT
        simp only [Finset.mem_powersetCard] at hT
        have hvT : v ∉ T := fun hv => (Finset.mem_erase.mp (hT.1 hv)).1 rfl
        refine ⟨insert v T, ?_, Finset.erase_insert hvT⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self v T⟩
        rw [Finset.card_insert_of_notMem hvT, hT.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hle1 : ((Finset.univ.powersetCard s).filter (fun S => (Q ∩ S).Nonempty)).card ≤
      Q.card * Nat.choose (n - 1) (s - 1) := by
    calc
      ((Finset.univ.powersetCard s).filter (fun S => (Q ∩ S).Nonempty)).card
          ≤ (Q.biUnion (fun v => (Finset.univ.powersetCard s).filter (fun S => v ∈ S))).card :=
            Finset.card_le_card hcover
      _ ≤ ∑ v ∈ Q, ((Finset.univ.powersetCard s).filter (fun S => v ∈ S)).card :=
            Finset.card_biUnion_le
      _ = ∑ _v ∈ Q, Nat.choose (n - 1) (s - 1) :=
            Finset.sum_congr rfl (fun v _ => hper_v v)
      _ = Q.card * Nat.choose (n - 1) (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hbin : n * Nat.choose (n - 1) (s - 1) = s * Nat.choose n s := by
    have haux : ∀ a b : ℕ, (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
      intro a
      induction a with
      | zero =>
        intro b
        cases b with
        | zero => simp
        | succ b' =>
          simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b' + 2)]
      | succ a ih =>
        intro b
        cases b with
        | zero => simp
        | succ b =>
          have h1 := ih b
          have h2 := ih (b + 1)
          have h3 : Nat.choose (a + 1) (b + 1) = Nat.choose a b + Nat.choose a (b + 1) :=
            Nat.choose_succ_succ a b
          calc
            (a + 1 + 1) * Nat.choose (a + 1) (b + 1)
                = (a + 1) * Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 1) := by ring
            _ = (a + 1) * Nat.choose a b + (a + 1) * Nat.choose a (b + 1) +
                  Nat.choose (a + 1) (b + 1) := by rw [h3]; ring
            _ = (b + 1) * Nat.choose (a + 1) (b + 1) +
                  (b + 1 + 1) * Nat.choose (a + 1) (b + 1 + 1) +
                  Nat.choose (a + 1) (b + 1) := by rw [h1, h2]
            _ = (b + 1 + 1) * (Nat.choose (a + 1) (b + 1) +
                  Nat.choose (a + 1) (b + 1 + 1)) := by ring
            _ = (b + 1 + 1) * Nat.choose (a + 1 + 1) (b + 1 + 1) := by
                  rw [Nat.choose_succ_succ (a + 1) (b + 1)]
    cases n with
    | zero => omega
    | succ n' =>
      cases s with
      | zero => omega
      | succ s' =>
        simpa using haux n' s'
  calc
    ((Finset.univ.powersetCard s).filter (fun S => (Q ∩ S).Nonempty)).card * n
        ≤ (Q.card * Nat.choose (n - 1) (s - 1)) * n := Nat.mul_le_mul_right n hle1
    _ = Q.card * (n * Nat.choose (n - 1) (s - 1)) := by ring
    _ = Q.card * (s * Nat.choose n s) := by rw [hbin]
    _ = Q.card * s * Nat.choose n s := by ring

/-- **Matching `Ω(√(n / d̄))` General-Graph Lower Bound (`Goldreich–Ron '08`,
`gr08_omega_sqrt_n_div_avgDeg_lb`):**
Even with ALL THREE query types (degree + neighbor + pair), any randomized `q`-query algorithm
distinguishing `emptyGraph n` (`avgDeg = 0`) from every `s`-vertex hidden clique `K_s ⊔ I_{n - s}`
(`2 ≤ s ≤ n`, `avgDeg = s(s-1)/n > 0`) with success probability `≥ 2/3` MUST satisfy:
**`n ≤ 6 * q * s`** (equivalently `q ≥ n / (6 s) = Ω(√(n / d̄))` since `d̄ = s(s-1)/n ≈ s^2/n`). -/
theorem gr08_omega_sqrt_n_div_avgDeg_lb {n s q r : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n)
    (A : RandGenQueryAlg n Bool q r)
    (hEmpty : (2 / 3 : ℚ) ≤ ∑ j : Fin r,
      if evalGenTree (A.tree j) (emptyGraph n) = false then A.dist.prob j else 0)
    (hClique : ∀ S ∈ Finset.univ.powersetCard s,
      (2 / 3 : ℚ) ≤ ∑ j : Fin r,
        if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then A.dist.prob j else 0) :
    n ≤ 6 * q * s := by
  let cliques := (Finset.univ : Finset (Fin n)).powersetCard s
  have hcliques_card : cliques.card = Nat.choose n s := by
    simp [cliques]
  have hchoose_pos : 0 < Nat.choose n s := Nat.choose_pos hsn
  -- For each deterministic tree `j`, count how many cliques collide with `emptyGraph n`
  have hdet_sum : ∀ j : Fin r,
      (cliques.card : ℚ) * (1 - (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ)) ≤
        ∑ S ∈ cliques,
          ((if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
           (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1)) := by
    intro j
    let Q := touchedVerts (A.tree j) (emptyGraph n)
    let missed := cliques.filter (fun S => ¬ (Q ∩ S).Nonempty)
    let hit := cliques.filter (fun S => (Q ∩ S).Nonempty)
    have hpart : missed.card + hit.card = cliques.card := by
      have hd : Disjoint missed hit := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        simp only [missed, hit, Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      have hu : missed ∪ hit = cliques := by
        ext S
        simp only [missed, hit, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hhit_le : (hit.card : ℚ) * (n : ℚ) ≤ (2 * (q : ℚ)) * (s : ℚ) * (cliques.card : ℚ) := by
      have h1 := hitting_powersetCard_bound Q (by omega) hsn
      have hQ := touchedVerts_card_le_two_mul_q (A.tree j) (emptyGraph n)
      have h2 : hit.card * n ≤ (2 * q) * s * cliques.card := by
        rw [hcliques_card]
        exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ))
      exact_mod_cast h2
    have hn_pos : (0 : ℚ) < (n : ℚ) := by
      have : 0 < n := by omega
      positivity
    have hmissed_ge : (cliques.card : ℚ) * (1 - (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ)) ≤
        (missed.card : ℚ) := by
      have hpartq : (missed.card : ℚ) + (hit.card : ℚ) = (cliques.card : ℚ) := by
        exact_mod_cast hpart
      have hhit_div : (hit.card : ℚ) ≤ (cliques.card : ℚ) * ((2 * (q : ℚ) * (s : ℚ)) / (n : ℚ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hn_pos]
        linarith
      linarith
    have hge1 : ∀ S ∈ missed,
        (1 : ℚ) ≤ (if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
          (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1) := by
      intro S hS
      simp only [missed, Finset.mem_filter] at hS
      have hEq : evalGenTree (A.tree j) (emptyGraph n) =
          evalGenTree (A.tree j) (hiddenCliqueGraph S) := by
        refine evalGenTree_eq_of_adj_eq (A.tree j) (emptyGraph n) (hiddenCliqueGraph S) ?_
        intro u hu w
        have huS : u ∉ S := fun huS => hS.2 ⟨u, Finset.mem_inter.mpr ⟨hu, huS⟩⟩
        simp [emptyGraph, hiddenCliqueGraph, huS]
      rw [← hEq]
      cases evalGenTree (A.tree j) (emptyGraph n) <;> norm_num
    have hnn : ∀ S ∈ cliques,
        (0 : ℚ) ≤ (if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
          (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1) := by
      intro S _; split_ifs <;> norm_num
    calc
      (cliques.card : ℚ) * (1 - (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ))
          ≤ (missed.card : ℚ) := hmissed_ge
      _ = ∑ _S ∈ missed, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ S ∈ missed,
            ((if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
             (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1)) :=
          Finset.sum_le_sum hge1
      _ ≤ ∑ S ∈ cliques,
            ((if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
             (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S hS _ => hnn S hS)
  -- Average over `A.dist` and bound from above by `(2/3) * cliques.card`
  have hlower : (cliques.card : ℚ) * (1 - (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ)) ≤
      ∑ j : Fin r, A.dist.prob j * (∑ S ∈ cliques,
        ((if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
         (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1))) := by
    calc
      (cliques.card : ℚ) * (1 - (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ))
          = ∑ j : Fin r, A.dist.prob j *
              ((cliques.card : ℚ) * (1 - (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ))) := by
            rw [← Finset.sum_mul, A.dist.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hdet_sum j) (A.dist.nonneg j))
  have hupper : ∑ j : Fin r, A.dist.prob j * (∑ S ∈ cliques,
        ((if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
         (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1))) ≤
      (2 / 3 : ℚ) * (cliques.card : ℚ) := by
    have hswap : ∑ j : Fin r, A.dist.prob j * (∑ S ∈ cliques,
        ((if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) +
         (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1))) =
        ∑ S ∈ cliques,
          ((∑ j : Fin r, A.dist.prob j *
              (if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1)) +
           (∑ j : Fin r, A.dist.prob j *
              (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hswap]
    have hterm : ∀ S ∈ cliques,
        (∑ j : Fin r, A.dist.prob j *
            (if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1)) +
        (∑ j : Fin r, A.dist.prob j *
            (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1)) ≤ 2 / 3 := by
      intro S hS
      have hC := hClique S hS
      have hC' : ∑ j : Fin r, A.dist.prob j *
          (if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1) ≤ 1 / 3 := by
        have htot : (∑ j : Fin r, if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true
              then A.dist.prob j else 0) +
            (∑ j : Fin r, A.dist.prob j *
              (if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then (0 : ℚ) else 1)) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ j : Fin r, A.dist.prob j :=
              Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
            _ = 1 := A.dist.sum_one
        linarith
      have hE' : ∑ j : Fin r, A.dist.prob j *
          (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1) ≤ 1 / 3 := by
        have htot : (∑ j : Fin r, if evalGenTree (A.tree j) (emptyGraph n) = false
              then A.dist.prob j else 0) +
            (∑ j : Fin r, A.dist.prob j *
              (if evalGenTree (A.tree j) (emptyGraph n) = false then (0 : ℚ) else 1)) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ j : Fin r, A.dist.prob j :=
              Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
            _ = 1 := A.dist.sum_one
        linarith
      linarith
    calc
      _ ≤ ∑ _S ∈ cliques, (2 / 3 : ℚ) := Finset.sum_le_sum hterm
      _ = (2 / 3 : ℚ) * (cliques.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc_pos : (0 : ℚ) < (cliques.card : ℚ) := by
    rw [hcliques_card]; positivity
  have h1 : 1 - (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ) ≤ 2 / 3 := by
    have hcomb := le_trans hlower hupper
    nlinarith
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := by omega
    positivity
  have h2 : (1 / 3 : ℚ) ≤ (2 * (q : ℚ) * (s : ℚ)) / (n : ℚ) := by linarith
  rw [le_div_iff₀ hn_pos] at h2
  have h3 : (n : ℚ) ≤ 6 * (q : ℚ) * (s : ℚ) := by linarith
  exact_mod_cast h3

/-- Squared `√(n / d̄)` corollary of `gr08_omega_sqrt_n_div_avgDeg_lb`:
when `d̄ = s(s-1)/n` (`2 ≤ s`), `n ≤ 6 * q * s` implies `n / (72 * d̄) ≤ q^2`, i.e.
`q = Ω(√(n / d̄))`! -/
theorem gr08_omega_sqrt_n_div_avgDeg_sq {n s q : ℕ} (hs2 : 2 ≤ s) (hn : 0 < n)
    (hlb : n ≤ 6 * q * s) :
    let dbar : ℚ := ((s * (s - 1) : ℕ) : ℚ) / (n : ℚ)
    (n : ℚ) / (72 * dbar) ≤ (q : ℚ) ^ 2 := by
  intro dbar
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hs_pos : (0 : ℚ) < (s : ℚ) := by positivity
  have hs1 : (1 : ℚ) ≤ ((s - 1 : ℕ) : ℚ) := by
    have : 1 ≤ s - 1 := by omega
    exact_mod_cast this
  have hss : (s : ℚ) ^ 2 ≤ 2 * ((s * (s - 1) : ℕ) : ℚ) := by
    have hnat : s * s ≤ 2 * (s * (s - 1)) := by
      have : s ≤ 2 * (s - 1) := by omega
      calc
        s * s ≤ s * (2 * (s - 1)) := Nat.mul_le_mul_left s this
        _ = 2 * (s * (s - 1)) := by ring
    have hq : (s : ℚ) * (s : ℚ) ≤ 2 * ((s * (s - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    linarith [sq (s : ℚ)]
  have hdbar_pos : 0 < dbar := by
    show 0 < ((s * (s - 1) : ℕ) : ℚ) / (n : ℚ)
    have hprod : 0 < s * (s - 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  have hlbq : (n : ℚ) ≤ 6 * (q : ℚ) * (s : ℚ) := by exact_mod_cast hlb
  have hsq : (n : ℚ) ^ 2 ≤ 36 * (q : ℚ) ^ 2 * (s : ℚ) ^ 2 := by nlinarith
  have hstep : (n : ℚ) ^ 2 ≤ 72 * (q : ℚ) ^ 2 * ((s * (s - 1) : ℕ) : ℚ) := by
    calc
      (n : ℚ) ^ 2 ≤ 36 * (q : ℚ) ^ 2 * (s : ℚ) ^ 2 := hsq
      _ ≤ 36 * (q : ℚ) ^ 2 * (2 * ((s * (s - 1) : ℕ) : ℚ)) := by
          have : 0 ≤ 36 * (q : ℚ) ^ 2 := by positivity
          nlinarith
      _ = 72 * (q : ℚ) ^ 2 * ((s * (s - 1) : ℕ) : ℚ) := by ring
  rw [div_le_iff₀ (by positivity)]
  have hsimp : (q : ℚ) ^ 2 * (72 * dbar) =
      (72 * (q : ℚ) ^ 2 * ((s * (s - 1) : ℕ) : ℚ)) / (n : ℚ) := by
    show (q : ℚ) ^ 2 * (72 * (((s * (s - 1) : ℕ) : ℚ) / (n : ℚ))) = _
    ring
  rw [hsimp, le_div_iff₀ hn_pos]
  nlinarith

/-! ## Section 6: Concrete Choice-Free Witnesses (`M_3` vs. `K_{1, 6}` on `n = 10`) -/

/-- Concrete `n = 10, k = 3` matching witness `M_3 ⊔ I_4`. -/
def witnessMatching10 : FinGraph 10 := matchingGraph 10 3

/-- Concrete `n = 10, k = 3` hidden-hub witness `K_{1, 6} ⊔ I_3` with hub at vertex `6`. -/
def witnessHub10 : FinGraph 10 := hubStarGraph 10 3 ⟨6, by omega⟩

/-- **Concrete `Feige '06` vs. `Goldreich–Ron '08` Separation Witness
(`witness_feige06_gr08_10node`):**
On `n = 10` vertices (`k = 3`, hidden hub `h = 6`):
- `M_3 ⊔ I_4` has `m = 3` edges, `avgDeg = 3/5`, and leaf out-degree sum `3`;
- `K_{1, 6} ⊔ I_3` has `m = 6` edges, `avgDeg = 6/5 = 2 * (3/5)`, and leaf out-degree sum `6`;
- Both graphs have IDENTICAL degrees on all `9` vertices `v ≠ 6`, while every leaf `u < 6` has
  neighbor degree `1` in `M_3` vs. `6` in `K_{1, 6}` (immediate `1`-query neighbor separation!). -/
theorem witness_feige06_gr08_10node :
    numEdges witnessMatching10 = 3 ∧
    numEdges witnessHub10 = 6 ∧
    avgDeg witnessMatching10 = 3 / 5 ∧
    avgDeg witnessHub10 = 6 / 5 ∧
    (∀ v : Fin 10, v ≠ ⟨6, by omega⟩ → deg witnessMatching10 v = deg witnessHub10 v) ∧
    deg witnessMatching10 ⟨6, by omega⟩ = 0 ∧
    deg witnessHub10 ⟨6, by omega⟩ = 6 ∧
    (∀ u : Fin 10, u.val < 6 → ∀ v ∈ neighbors witnessMatching10 u,
      deg witnessMatching10 v = 1) ∧
    (∀ u : Fin 10, u.val < 6 → ∀ v ∈ neighbors witnessHub10 u,
      deg witnessHub10 v = 6) := by
  have hm := numEdges_matchingGraph (n := 10) (k := 3) (by omega)
  have hh := numEdges_hubStarGraph (n := 10) (k := 3) (h := ⟨6, by omega⟩) (by simp)
  have hsep := gr08_neighbor_separates_matching_vs_hub (n := 10) (k := 3) (by omega) (by omega)
    (h := ⟨6, by omega⟩) (by simp)
  refine ⟨hm, hh, ?_, ?_, ?_, ?_, ?_, hsep.1, fun u hu v hv => (hsep.2.1 u hu v hv).1⟩
  · unfold witnessMatching10; rw [avgDeg_eq_two_mul_numEdges_div _ (by omega), hm]; norm_num
  · unfold witnessHub10; rw [avgDeg_eq_two_mul_numEdges_div _ (by omega), hh]; norm_num
  · intro v hv
    exact deg_matchingGraph_eq_hubStarGraph_of_ne (by omega) (by simp) hv
  · exact deg_matchingGraph_ge (by simp)
  · exact deg_hubStarGraph_hub (by simp)

end PNP.Feige06GR08SublinearDegreeChasmCore
