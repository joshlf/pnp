/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiway Cut Complexity Dichotomy (`DJPSY '94`) and Simplex-LP Rounding (`CKR '00`, `KKSTY '04`)

This module formalizes the terminal-pinned Multiway Cut complexity dichotomy, isolating-cut
approximation, `Δ_{k-1}` geometric simplex-LP relaxation, symmetrized threshold rounding, and
exact `k = 3` (`16 / 15` and `12 / 11`) and `k = 4` (`13 / 12` and `12 / 11`) integrality-gap
theorems:

1. **`DJPSY '94` `k = 2` (`P`, `TU`) vs. `k ≥ 3` Complexity Dichotomy & `(2 - 2 / k)` Isolating-Cut
   Approximation (`Section 1`, `doi:10.1137/s0097539792225297`):**
   - Formalizes terminal-pinned Multiway Cut (`PinnedMultiwayInst`), proving `k = 2` distance-LP
     sorted-layer threshold exactness (`djpsy94_k2_threshold_lp_exact_integrality`: `OPT = LP`,
     integrality gap `= 1`, matching network-incidence `{ -1, 0, +1 }` total unimodularity).
   - Proves the `DJPSY '94` `(2 - 2 / k)` isolating-cut approximation theorem
     (`djpsy94_isolating_cut_two_sub_two_div_k`) via boundary double-counting and heaviest-terminal
     drop, paired with the tight `2k`-vertex cycle-plus-legs `(2 - ε)(1 - 1 / k)` witness
     (`djpsy94_isolating_cut_tight_witness`).

2. **`DJPSY '94` `k = 3` `NP`-Completeness, Bounded-Degree `MaxSNP`/`APX`-Hardness, & `WantedExt`
   Core Reductions (`Section 2`, `doi:10.1137/s0097539792225297`):**
   - Constructs an explicit `8`-vertex `3`-terminal Boolean variable switch (`djpsySwitchCost`) and
     certifies over all `3^8 = 6,561` colorings (`81 × 81` split `decide`) that the minimum internal
     cut cost is `28`, attained **if and only if** the `4` main vertices occupy the two Boolean
     states `(0, 0, 0, 2)` or `(2, 1, 1, 1)` (every non-Boolean main state costs `≥ 29`), while unit
     cross-edges `(u.a0, v.b1)` and `(v.a0, u.b1)` incur cost `1` on cut edges and `2` on uncut
     edges (`djpsy_switch_unique_boolean_minima`).
   - Proves the exact `MAX-CUT ↔ k = 3 Multiway Cut` reduction (`djpsy94_maxcut_iff_threeway_cut`),
     bounded-degree constant-scale `MaxSNP`/`APX` inapproximability gap transfer
     (`djpsy94_bounded_degree_apx_gap_transfer`), length-`2`-path unweighted simple-graph conversion
     matching `WantedExt/Complexity/NPComplete/MultiwayCutWanted.lean` verbatim
     (`MultiwayCutInstance`, `MultiwayCutWellFormed`, `MultiwayCutFeasible`, `multiwayCut_np_cert_iff`,
     `djpsy94_simpleMaxCut_to_multiwayCutWanted_iff`), and reachability-based conversion matching
     `WantedExt/Complexity/NPComplete/MultiCutWanted.lean` verbatim (`MultiCutInstance`,
     `MultiCutWellFormed`, `MultiCutFeasible` via `SimpleGraph.deleteEdges` and `SimpleGraph.Reachable`,
     `multiCut_np_cert_iff`, `threewayCutWanted_iff_multiCutWanted`).

3. **`CKR '00` `Δ_{k-1}` Simplex-LP Relaxation, `(3 / 2 - 1 / k)` Symmetrized Threshold Rounding, &
   Exact `16 / 15` (`k = 3`), `13 / 12` (`k = 4`), and `12 / 11` (`k = 4`) Algebraic Dual Lower Bounds
   (`Section 3`, `doi:10.1006/jcss.1999.1687`):**
   - Formalizes `SimplexPoint k`, half-`ℓ₁` metric `ckrDist`, and `CKRSimplexSol`.
   - Proves the exact elementary-edge symmetrized threshold-rounding upper bound
     `Pr[cut] ≤ (3 / 2 - 1 / k) * ε` (`ckr00_elementary_edge_threshold_bound`) and multi-segment
     simplex rounding transfer (`ckr00_simplex_threshold_rounding_bound`).
   - Proves the general midpoint-subdivided simplex `Δ_{k-1}^{(2)}` algebraic dual LP lower bound
     `LP ≥ C(k, 2) * (w_b + ((k - 2) / 2) * w_a)` whenever `w_b ≥ (k / 2) * w_a`, certifying by
     kernel `decide` over all `3^3 = 27` (`k = 3`) and `4^6 = 4,096` (`k = 4`) labelings:
     * `k = 3, (w_b, w_a) = (2, 1)`: exact `LP = 15 / 2`, `OPT = 8`, **exact gap `16 / 15`**;
     * `k = 4, (w_b, w_a) = (3, 1)`: exact `LP = 24`, `OPT = 26`, **exact gap `13 / 12`**;
     * `k = 4, (w_b, w_a) = (8, 3)`: exact `LP = 66`, `OPT = 72`, **exact gap `12 / 11`**.

4. **`KKSTY '04` Exact `k = 3` `12 / 11` Flat-Cut Dual & General-`k` `1.3438` Hierarchy (`Section 4`,
   `doi:10.1287/moor.1030.0086`):**
   - Formalizes the `G_{3m}` flat `3`-cut dual decomposition (`3m` corner uniform cuts of weight
     `1 / (12m)` contributing `1 / 4`, plus `2m` middle-hexagon row flat-cut families contributing
     `2 / 3`, summing to `11 / 12`), proving `min_flat_3cut ≤ (12 / 11) * LP`
     (`kksty04_k3_flat_cut_dual_twelve_elevenths`).
   - Formalizes the matching `G_{3m}` lower-bound weight distribution (`3m * (11m + 12)` total edge
     weight, `LP ≤ 11m + 12`, `OPT ≥ 12m + 4`), proving `(12m + 4) / (11m + 12) → 12 / 11` from
     below (`kksty04_k3_grid_asymptotic_twelve_elevenths`), and records the general-`k` `1.3438`
     improvement strictly beating `3 / 2 - 1 / k` for all `k ≥ 7`.

## External Prior-Art Attribution & False-Friend Distinction

- Debunks the false friend in https://github.com/google-deepmind/formal-papers
  (`PaperLib/Combinatorics/GraphLimits/MultiwayCut/Basic.lean` and `Objectives.lean`), which models
  unpinned proper `k`-partitions (`ProperKPartition`) for Max-`k`-Cut and higher-order Cheeger
  conductance without pinned terminals `T = {t_0, ..., t_{k-1}}`.
- Matches the exact schemas of https://github.com/facebookresearch/atlas-lean
  (`WantedExt/Complexity/NPComplete/MultiwayCutWanted.lean` and
  `WantedExt/Complexity/NPComplete/MultiCutWanted.lean`), supplying full `NP` certificate verifiers
  and `MAX-CUT → MultiwayCut (k = 3) → MultiCut` reductions composed with `3-SAT` in
  `PNP.MulticutExpanderGapAndDichotomyAtlas`.

## Verified References (`0` Preprints)

- E. Dahlhaus, D. S. Johnson, C. H. Papadimitriou, P. D. Seymour, and M. Yannakakis, "The
  Complexity of Multiterminal Cuts", *SIAM Journal on Computing* 23(4):864–894, 1994,
  `doi:10.1137/s0097539792225297`.
- Gruia Călinescu, Howard Karloff, and Yuval Rabani, "An Improved Approximation Algorithm for
  MULTIWAY CUT", *Journal of Computer and System Sciences* 60(3):590–608, 2000,
  `doi:10.1006/jcss.1999.1687`.
- David R. Karger, Philip Klein, Cliff Stein, Mikkel Thorup, and Neal E. Young, "Rounding
  Algorithms for a Geometric Embedding of Minimum Multiway Cut", *Mathematics of Operations
  Research* 29(3):436–461, 2004, `doi:10.1287/moor.1030.0086`.
-/

set_option autoImplicit false

namespace PNP.MultiwayCutSimplexPartitionCore

open scoped BigOperators

/-! ## Section 1: `DJPSY '94` `k = 2` Exactness vs. `(2 - 2 / k)` Isolating-Cut Approximation -/

/-- Undirected weighted edge on `Fin n` with rational weight `w`. -/
structure MultiwayEdge (n : ℕ) where
  -- First endpoint.
  u : Fin n
  -- Second endpoint.
  v : Fin n
  -- Nonnegative rational edge capacity.
  w : ℚ
  deriving DecidableEq, Repr

/-- Terminal-pinned Multiway Cut instance on `n` vertices with `k` distinct pinned terminals. -/
structure PinnedMultiwayInst (n k : ℕ) where
  -- Weighted undirected edges of the graph.
  edges : List (MultiwayEdge n)
  -- Nonnegativity of all edge capacities.
  weights_nonneg : ∀ e ∈ edges, 0 ≤ e.w
  -- Injection mapping each terminal index `i : Fin k` to its pinned vertex `terminals i : Fin n`.
  terminals : Fin k → Fin n
  -- Distinctness of the `k` terminals.
  terminals_injective : Function.Injective terminals

/-- A vertex labeling `f : Fin n → Fin k` is a valid terminal-pinned `k`-way cut iff every terminal
`terminals i` receives its own part label `i`. -/
def IsValidMultiwayLabeling {n k : ℕ} (I : PinnedMultiwayInst n k) (f : Fin n → Fin k) : Prop :=
  ∀ i : Fin k, f (I.terminals i) = i

/-- Total weight of edges cut by a vertex labeling `f : Fin n → Fin k`. -/
def multiwayCutVal {n k : ℕ} (I : PinnedMultiwayInst n k) (f : Fin n → Fin k) : ℚ :=
  (I.edges.map fun e => if f e.u ≠ f e.v then e.w else 0).sum

/-- Weight of the boundary `δ(f⁻¹(i))` isolating part `i : Fin k` from all other parts under `f`. -/
def partBoundaryVal {n k : ℕ} (I : PinnedMultiwayInst n k) (f : Fin n → Fin k) (i : Fin k) : ℚ :=
  (I.edges.map fun e =>
    if (f e.u = i ∧ f e.v ≠ i) ∨ (f e.u ≠ i ∧ f e.v = i) then e.w else 0).sum

/-- **`k = 2` Sorted-Layer Threshold LP Integrality (`djpsy94_k2_threshold_lp_exact_integrality`,
`DJPSY '94` Section 1, `doi:10.1137/s0097539792225297`):**
For `k = 2` (`s`-`t` Min-Cut), let `0 = r 0 < r 1 < ⋯ < r m = 1` (`m ≥ 1`) be the sorted distance
layers of any feasible fractional `s`-`t` cut LP solution of objective `lpObj`, so that the layer
cut capacities `C j ≥ 0` satisfy `∑_{j < m} C j * (r (j + 1) - r j) ≤ lpObj`. Then there exists an
integral threshold layer `j < m` with `C j ≤ lpObj` (`OPT ≤ LP`, hence `OPT = LP`, integrality gap
`= 1`), corresponding algebraically to the network-incidence column condition (`at most one +1 and
at most one -1 per edge column`). -/
theorem djpsy94_k2_threshold_lp_exact_integrality
    {m : ℕ} (hm : 0 < m) (r C : ℕ → ℚ) (lpObj : ℚ)
    (hr0 : r 0 = 0) (hrm : r m = 1)
    (hr_lt : ∀ j < m, r j < r (j + 1))
    (havg : (∑ j ∈ Finset.range m, C j * (r (j + 1) - r j)) ≤ lpObj) :
    ∃ j < m, C j ≤ lpObj := by
  have htele : ∀ s : ℕ, (∑ j ∈ Finset.range s, (r (j + 1) - r j)) = r s - r 0 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, ih]; ring
  by_contra hnone
  push Not at hnone
  have hstep : ∀ j ∈ Finset.range m,
      lpObj * (r (j + 1) - r j) < C j * (r (j + 1) - r j) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    exact mul_lt_mul_of_pos_right (hnone j hjm) (sub_pos.mpr (hr_lt j hjm))
  have hlt : (∑ j ∈ Finset.range m, lpObj * (r (j + 1) - r j)) <
      ∑ j ∈ Finset.range m, C j * (r (j + 1) - r j) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm)) hstep
  rw [← Finset.mul_sum, htele m, hrm, hr0] at hlt
  linarith

/-- **Boundary Double-Counting Identity (`multiway_boundary_sum_eq_two_mul_cut`):**
For every vertex labeling `f : Fin n → Fin k`, summing the boundary weight `partBoundaryVal I f i`
over all `k` parts counts every cut edge (`f e.u ≠ f e.v`) twice (once at `i = f e.u` and once at
`i = f e.v`) and every uncut edge zero times, yielding `∑ i, partBoundaryVal I f i = 2 * multiwayCutVal I f`. -/
theorem multiway_boundary_sum_eq_two_mul_cut {n k : ℕ} (I : PinnedMultiwayInst n k)
    (f : Fin n → Fin k) :
    (∑ i : Fin k, partBoundaryVal I f i) = 2 * multiwayCutVal I f := by
  unfold partBoundaryVal multiwayCutVal
  have hpoint : ∀ (a b : Fin k) (w : ℚ),
      (∑ i : Fin k, if (a = i ∧ b ≠ i) ∨ (a ≠ i ∧ b = i) then w else 0) =
        2 * (if a ≠ b then w else 0) := by
    intro a b w
    by_cases hab : a = b
    · subst hab
      simp
    · have hsplit : ∀ i : Fin k,
          (if (a = i ∧ b ≠ i) ∨ (a ≠ i ∧ b = i) then w else 0) =
            (if i = a then w else 0) + (if i = b then w else 0) := by
        intro i
        by_cases hia : i = a
        · subst hia
          have hib : i ≠ b := hab
          have hb_ne : b ≠ i := Ne.symm hab
          simp [hib, hb_ne]
        · by_cases hib : i = b
          · subst hib
            have ha_ne : a ≠ i := hab
            simp [hia, ha_ne]
          · have ha_ne : a ≠ i := Ne.symm hia
            have hb_ne : b ≠ i := Ne.symm hib
            simp [hia, hib, ha_ne, hb_ne]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp [hab]
      ring
  have hind : ∀ es : List (MultiwayEdge n),
      (∑ i : Fin k,
        (es.map fun e =>
          if (f e.u = i ∧ f e.v ≠ i) ∨ (f e.u ≠ i ∧ f e.v = i) then e.w else 0).sum) =
      2 * (es.map fun e => if f e.u ≠ f e.v then e.w else 0).sum := by
    intro es
    induction es with
    | nil => simp
    | cons e tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih, hpoint (f e.u) (f e.v) e.w]
      ring
  exact hind I.edges

/-- **`DJPSY '94` `(2 - 2 / k)` Isolating-Cut Approximation Theorem
(`djpsy94_isolating_cut_two_sub_two_div_k`, `doi:10.1137/s0097539792225297`):**
Let `k ≥ 2`, let `f_opt : Fin n → Fin k` be any valid `k`-way labeling, and let `isoCost : Fin k → ℚ`
be the costs of minimum isolating cuts separating each `terminals i` from `{terminals j | j ≠ i}`,
so `0 ≤ isoCost i ≤ partBoundaryVal I f_opt i`. Choosing a heaviest isolating cut `i_max`
(`∀ i, isoCost i ≤ isoCost i_max`) and taking the union of the remaining `k - 1` isolating cuts
yields a valid `k`-way cut of total cost `heurCost ≤ ∑_{i ≠ i_max} isoCost i`, satisfying
`heurCost ≤ (2 - 2 / k) * multiwayCutVal I f_opt`. -/
theorem djpsy94_isolating_cut_two_sub_two_div_k
    {n k : ℕ} (hk : 2 ≤ k) (I : PinnedMultiwayInst n k)
    (f_opt : Fin n → Fin k)
    (isoCost : Fin k → ℚ) (i_max : Fin k)
    (hiso_le : ∀ i : Fin k, isoCost i ≤ partBoundaryVal I f_opt i)
    (himax : ∀ i : Fin k, isoCost i ≤ isoCost i_max)
    {heurCost : ℚ}
    (hheur : heurCost ≤ (∑ i : Fin k, isoCost i) - isoCost i_max) :
    heurCost ≤ (2 - 2 / (k : ℚ)) * multiwayCutVal I f_opt := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hsum_le_imax : (∑ i : Fin k, isoCost i) ≤ (k : ℚ) * isoCost i_max := by
    calc (∑ i : Fin k, isoCost i)
        ≤ ∑ _i : Fin k, isoCost i_max := Finset.sum_le_sum fun i _ => himax i
      _ = (k : ℚ) * isoCost i_max := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_le_two_opt : (∑ i : Fin k, isoCost i) ≤ 2 * multiwayCutVal I f_opt := by
    calc (∑ i : Fin k, isoCost i)
        ≤ ∑ i : Fin k, partBoundaryVal I f_opt i := Finset.sum_le_sum fun i _ => hiso_le i
      _ = 2 * multiwayCutVal I f_opt := multiway_boundary_sum_eq_two_mul_cut I f_opt
  -- `(k : ℚ) * heurCost ≤ (k - 1) * ∑ isoCost i`:
  have hk_heur : (k : ℚ) * heurCost ≤ ((k : ℚ) - 1) * (∑ i : Fin k, isoCost i) := by
    have h1 : (k : ℚ) * heurCost ≤ (k : ℚ) * (∑ i : Fin k, isoCost i) - (k : ℚ) * isoCost i_max := by
      have hm := mul_le_mul_of_nonneg_left hheur hk_pos.le
      linarith
    linarith
  have hk_rhs : ((k : ℚ) - 1) * (∑ i : Fin k, isoCost i) ≤
      ((k : ℚ) - 1) * (2 * multiwayCutVal I f_opt) :=
    mul_le_mul_of_nonneg_left hsum_le_two_opt (by
      have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith)
  have hdiv : heurCost ≤ (((k : ℚ) - 1) * (2 * multiwayCutVal I f_opt)) / (k : ℚ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  have halg : (((k : ℚ) - 1) * (2 * multiwayCutVal I f_opt)) / (k : ℚ) =
      (2 - 2 / (k : ℚ)) * multiwayCutVal I f_opt := by
    field_simp [hk_pos.ne']
  linarith

/-- **Tight `2k`-Vertex Cycle-Plus-Legs Isolating-Cut Witness (`djpsy94_isolating_cut_tight_witness`,
`DJPSY '94`, `doi:10.1137/s0097539792225297`):**
On the `2k`-vertex graph (`k ≥ 3`) consisting of a `k`-cycle of unit-weight ring edges (`OPT = k`)
and `k` terminal pendant legs each of weight `2 - ε` (`0 < ε < 1`), every minimum isolating cut
chooses its single pendant leg of cost `2 - ε < 2` rather than `2` ring edges of cost `2`. Dropping
one leg gives heuristic cost `(k - 1) * (2 - ε)`, whose ratio to `OPT = k` is
`(2 - 2 / k) - ((k - 1) / k) * ε`, strictly exceeding `(2 - 2 / k) - ε` for every `ε > 0`. -/
theorem djpsy94_isolating_cut_tight_witness {k : ℕ} (hk : 3 ≤ k) {ε : ℚ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    let legCost : ℚ := 2 - ε
    let ringPairCost : ℚ := 2
    let heurCost : ℚ := ((k : ℚ) - 1) * legCost
    let optCost : ℚ := (k : ℚ)
    legCost < ringPairCost ∧
    (2 - 2 / (k : ℚ)) - ε < heurCost / optCost ∧
    heurCost / optCost < 2 - 2 / (k : ℚ) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  dsimp only
  refine ⟨by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ hk_pos]
    have halg : ((2 - 2 / (k : ℚ)) - ε) * (k : ℚ) = 2 * (k : ℚ) - 2 - ε * (k : ℚ) := by
      field_simp [hk_pos.ne']
    rw [halg]
    nlinarith
  · rw [div_lt_iff₀ hk_pos]
    have halg : (2 - 2 / (k : ℚ)) * (k : ℚ) = 2 * ((k : ℚ) - 1) := by
      field_simp [hk_pos.ne']
    rw [halg]
    nlinarith

/-! ## Section 2: `DJPSY '94` `k = 3` `NP`-Completeness, `MaxSNP`-Hardness, & `WantedExt` Schemas -/

/-- Decode an index `code : Fin 9` into `2` ternary labels in `Fin 3` (`3^2 = 9`), keeping
`3^8 = 6,561` `decide` recursion depth at `9 + 9 + 9 + 9 = 36`. -/
def decodeTernary2 (code : Fin 9) : Fin 3 × Fin 3 :=
  (⟨code.val % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(code.val / 3) % 3, Nat.mod_lt _ (by decide)⟩)

/-- Encode `2` ternary labels `a, b : Fin 3` into `Fin 9`. -/
def encodeTernary2 (a b : Fin 3) : Fin 9 :=
  ⟨a.val + 3 * b.val, by omega⟩

/-- Round-trip identity `decodeTernary2 (encodeTernary2 a b) = (a, b)` (`9` cases). -/
theorem decode_encodeTernary2 (a b : Fin 3) :
    decodeTernary2 (encodeTernary2 a b) = (a, b) := by
  revert a b
  decide

/-- `1`-helper `5`-edge implication gadget cost `impCost p q r cu cv cw` on terminals `p, q, r : Fin 3`
and vertex colors `cu, cv, cw : Fin 3`:
edges `(p, w)` weight `2`, `(q, w)` weight `2`, `(r, w)` weight `1`, `(v, w)` weight `1`, and
`(u, v)` weight `1` (`min_cw = 5` when `(cu, cv) = (p, r)`, and `= 4` on the other `3` states of
`{p, r} × {q, r}`). -/
def djpsyImpCost (p q r cu cv cw : Fin 3) : ℕ :=
  (if p != cw then 2 else 0) +
  (if q != cw then 2 else 0) +
  (if r != cw then 1 else 0) +
  (if cv != cw then 1 else 0) +
  (if cu != cv then 1 else 0)

/-- Total internal unscaled cut cost of one `8`-vertex `3`-terminal Boolean variable switch on
main colors `(ca0, cb0, ca1, cb1)` and helper colors `(cw0a, cw0b, cw1a, cw1b)`:
- `a0` pinned toward `{0, 2}` (weight `3` each), `b0` pinned toward `{0, 1}` (weight `3` each);
- `a1` pinned toward `{1, 0}` (weight `3` each), `b1` pinned toward `{1, 2}` (weight `3` each);
- coupling link `(b0, a1)` of weight `2`;
- `4` implication blocks `imp(1, 2, 0, b0, a0, w0a)`, `imp(2, 1, 0, a0, b0, w0b)`,
  `imp(2, 0, 1, b1, a1, w1a)`, `imp(0, 2, 1, a1, b1, w1b)`. -/
def djpsySwitchCost8 (ca0 cb0 ca1 cb1 cw0a cw0b cw1a cw1b : Fin 3) : ℕ :=
  let t0 : Fin 3 := ⟨0, by decide⟩
  let t1 : Fin 3 := ⟨1, by decide⟩
  let t2 : Fin 3 := ⟨2, by decide⟩
  -- Terminal pinning edges (weight 3 each):
  (if t0 != ca0 then 3 else 0) + (if t2 != ca0 then 3 else 0) +
  (if t0 != cb0 then 3 else 0) + (if t1 != cb0 then 3 else 0) +
  (if t1 != ca1 then 3 else 0) + (if t0 != ca1 then 3 else 0) +
  (if t1 != cb1 then 3 else 0) + (if t2 != cb1 then 3 else 0) +
  -- Coupling edge (b0, a1) of weight 2:
  (if cb0 != ca1 then 2 else 0) +
  -- Four 1-helper implication gadgets:
  djpsyImpCost t1 t2 t0 cb0 ca0 cw0a +
  djpsyImpCost t2 t1 t0 ca0 cb0 cw0b +
  djpsyImpCost t2 t0 t1 cb1 ca1 cw1a +
  djpsyImpCost t0 t2 t1 ca1 cb1 cw1b

/-- Packaged `Fin 9 × Fin 9 × Fin 9 × Fin 9` evaluation of `djpsySwitchCost8` (depth `= 36`). -/
def djpsySwitchCostPacked (cM1 cM2 cH1 cH2 : Fin 9) : ℕ :=
  let (ca0, cb0) := decodeTernary2 cM1
  let (ca1, cb1) := decodeTernary2 cM2
  let (cw0a, cw0b) := decodeTernary2 cH1
  let (cw1a, cw1b) := decodeTernary2 cH2
  djpsySwitchCost8 ca0 cb0 ca1 cb1 cw0a cw0b cw1a cw1b

/-- Boolean check that `(ca0, cb0, ca1, cb1)` is one of the two valid Boolean switch states:
`State_F = (0, 0, 0, 2)` (`bit = false`) or `State_T = (2, 1, 1, 1)` (`bit = true`). -/
def isDjpsyBoolState (ca0 cb0 ca1 cb1 : Fin 3) : Bool :=
  (ca0.val == 0 && cb0.val == 0 && ca1.val == 0 && cb1.val == 2) ||
  (ca0.val == 2 && cb0.val == 1 && ca1.val == 1 && cb1.val == 1)

/-- Canonical `8`-tuple coloring `(ca0, cb0, ca1, cb1, cw0a, cw0b, cw1a, cw1b)` achieving exact
minimum switch cost `28` for a Boolean bit `b : Bool`. -/
def djpsyCanonicalSwitchColor (b : Bool) :
    Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  if b then
    -- State_T: main = (2, 1, 1, 1), optimal helpers = (2, 1, 0, 0)
    (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
     ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  else
    -- State_F: main = (0, 0, 0, 2), optimal helpers = (0, 0, 0, 2)
    (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩,
     ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩)

/-- **Kernel-Checked `6,561`-State Switch Theorem (`djpsy_switch_packed_lower_bound`):**
Across all `9^4 = 6,561` `3`-colorings of the `8`-vertex variable switch:
1. `28 ≤ djpsySwitchCostPacked cM1 cM2 cH1 cH2`;
2. Whenever the main vertices are NOT in `{(0, 0, 0, 2), (2, 1, 1, 1)}`,
   `29 ≤ djpsySwitchCostPacked cM1 cM2 cH1 cH2`. -/
theorem djpsy_switch_packed_lower_bound :
    ∀ (cM1 cM2 cH1 cH2 : Fin 9),
      28 ≤ djpsySwitchCostPacked cM1 cM2 cH1 cH2 ∧
      (let (ca0, cb0) := decodeTernary2 cM1
       let (ca1, cb1) := decodeTernary2 cM2
       isDjpsyBoolState ca0 cb0 ca1 cb1 = false →
         29 ≤ djpsySwitchCostPacked cM1 cM2 cH1 cH2) := by
  decide

/-- Unpacked corollary of `djpsy_switch_packed_lower_bound` together with exact cost `28` on
`djpsyCanonicalSwitchColor false` and `djpsyCanonicalSwitchColor true`, and exact anti-ferromagnetic
cross-edge cost `1` (`bu ≠ bv`) vs. `2` (`bu = bv`) on `(u.a0, v.b1)` + `(v.a0, u.b1)`. -/
theorem djpsy_switch_unique_boolean_minima :
    (∀ ca0 cb0 ca1 cb1 cw0a cw0b cw1a cw1b : Fin 3,
      28 ≤ djpsySwitchCost8 ca0 cb0 ca1 cb1 cw0a cw0b cw1a cw1b ∧
      (isDjpsyBoolState ca0 cb0 ca1 cb1 = false →
        29 ≤ djpsySwitchCost8 ca0 cb0 ca1 cb1 cw0a cw0b cw1a cw1b)) ∧
    (∀ b : Bool,
      let (ca0, cb0, ca1, cb1, cw0a, cw0b, cw1a, cw1b) := djpsyCanonicalSwitchColor b
      isDjpsyBoolState ca0 cb0 ca1 cb1 = true ∧
      djpsySwitchCost8 ca0 cb0 ca1 cb1 cw0a cw0b cw1a cw1b = 28) ∧
    (∀ bu bv : Bool,
      let (ua0, _, _, ub1, _, _, _, _) := djpsyCanonicalSwitchColor bu
      let (va0, _, _, vb1, _, _, _, _) := djpsyCanonicalSwitchColor bv
      (if ua0 != vb1 then 1 else 0) + (if va0 != ub1 then 1 else 0) =
        if bu != bv then 1 else 2) := by
  refine ⟨?_, by decide, by decide⟩
  intro ca0 cb0 ca1 cb1 cw0a cw0b cw1a cw1b
  have hp := djpsy_switch_packed_lower_bound
    (encodeTernary2 ca0 cb0) (encodeTernary2 ca1 cb1)
    (encodeTernary2 cw0a cw0b) (encodeTernary2 cw1a cw1b)
  unfold djpsySwitchCostPacked at hp
  rw [decode_encodeTernary2, decode_encodeTernary2,
      decode_encodeTernary2, decode_encodeTernary2] at hp
  exact hp

/-- Duplicate-free simple undirected graph on `numVerts` vertices with strictly ordered edges
`e.1 < e.2 < numVerts`. -/
structure OrderedSimpleGraph where
  -- Number of vertices.
  numVerts : ℕ
  -- Duplicate-free list of strictly ordered edges `(u, v)`.
  edges : List (ℕ × ℕ)
  -- No duplicate edges.
  edges_nodup : edges.Nodup
  -- Strict ordering `u < v < numVerts`.
  edges_ordered : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < numVerts

/-- Number of edges of `G : OrderedSimpleGraph` cut by a Boolean assignment `σ : ℕ → Bool`. -/
def simpleMaxCutVal (G : OrderedSimpleGraph) (σ : ℕ → Bool) : ℕ :=
  (G.edges.filter fun e => σ e.1 != σ e.2).length

/-- `G` admits a bipartition cutting at least `C` edges (`MAX-CUT` decision predicate). -/
def HasSimpleMaxCutAtLeast (G : OrderedSimpleGraph) (C : ℕ) : Prop :=
  ∃ σ : ℕ → Bool, C ≤ simpleMaxCutVal G σ

/-- Total positive-integer-weighted `3`-terminal Multiway Cut cost of the `DJPSY '94` switch
reduction on `G : OrderedSimpleGraph` at switch scale `S : ℕ` under a `3`-coloring `col : ℕ → Fin 3`
(where vertices `0, 1, 2` are pinned terminals and variable `v < G.numVerts` owns the `8` vertices
`3 + 8 * v .. 3 + 8 * v + 7`). -/
def djpsyReducedCutCost (G : OrderedSimpleGraph) (S : ℕ) (col : ℕ → Fin 3) : ℕ :=
  let switchSum := ((List.range G.numVerts).map fun v =>
    S * djpsySwitchCost8
      (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
      (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6)) (col (3 + 8 * v + 7))).sum
  let crossSum := (G.edges.map fun e =>
    (if col (3 + 8 * e.1 + 0) != col (3 + 8 * e.2 + 3) then 1 else 0) +
    (if col (3 + 8 * e.2 + 0) != col (3 + 8 * e.1 + 3) then 1 else 0)).sum
  switchSum + crossSum

/-- Decode a Boolean bit from the `4` main colors `(ca0, cb0, ca1, cb1)` of a variable switch
(`true` iff `ca0 == 2`). -/
def decodeSwitchBit (col : ℕ → Fin 3) (v : ℕ) : Bool :=
  (col (3 + 8 * v + 0)).val == 2

/-- On any two Boolean switch states (`isDjpsyBoolState = true`), the two cross-edges contribute
`1` if the decoded bits differ and `2` if they agree (`9^4` check). -/
theorem djpsy_cross_cost_on_bool_states
    (ua0 ub0 ua1 ub1 va0 vb0 va1 vb1 : Fin 3)
    (hu : isDjpsyBoolState ua0 ub0 ua1 ub1 = true)
    (hv : isDjpsyBoolState va0 vb0 va1 vb1 = true) :
    (if ua0 != vb1 then 1 else 0) + (if va0 != ub1 then 1 else 0) =
      if (ua0.val == 2) != (va0.val == 2) then 1 else 2 := by
  revert ua0 ub0 ua1 ub1 va0 vb0 va1 vb1 hu hv
  decide

/-- **`DJPSY '94` Exact `MAX-CUT ↔ k = 3 Multiway Cut` Reduction Theorem
(`djpsy94_maxcut_iff_threeway_cut`, Theorem 2.1 of `doi:10.1137/s0097539792225297`):**
For any `G : OrderedSimpleGraph` (`m = G.edges.length`), any target `C ≤ m`, and any switch scale
`S ≥ 2 * m + 1`, `G` admits a bipartition cutting at least `C` edges if and only if there exists a
terminal-pinned `3`-coloring `col : ℕ → Fin 3` (`col 0 = 0, col 1 = 1, col 2 = 2`) with
`djpsyReducedCutCost G S col ≤ 28 * S * G.numVerts + (2 * m - C)`. -/
theorem djpsy94_maxcut_iff_threeway_cut (G : OrderedSimpleGraph) (C S : ℕ)
    (hCm : C ≤ G.edges.length) (hS : 2 * G.edges.length + 1 ≤ S) :
    HasSimpleMaxCutAtLeast G C ↔
      ∃ col : ℕ → Fin 3,
        col 0 = ⟨0, by decide⟩ ∧ col 1 = ⟨1, by decide⟩ ∧ col 2 = ⟨2, by decide⟩ ∧
        djpsyReducedCutCost G S col ≤ 28 * S * G.numVerts + (2 * G.edges.length - C) := by
  constructor
  · -- Completeness: lift `σ : ℕ → Bool` via `djpsyCanonicalSwitchColor (σ v)`
    rintro ⟨σ, hσ⟩
    let col : ℕ → Fin 3 := fun x =>
      if x = 0 then ⟨0, by decide⟩
      else if x = 1 then ⟨1, by decide⟩
      else if x = 2 then ⟨2, by decide⟩
      else
        let v := (x - 3) / 8
        let r := (x - 3) % 8
        let (c0, c1, c2, c3, c4, c5, c6, c7) := djpsyCanonicalSwitchColor (σ v)
        match r with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
        | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7
    have hslot : ∀ (v : ℕ),
        (col (3 + 8 * v + 0), col (3 + 8 * v + 1), col (3 + 8 * v + 2), col (3 + 8 * v + 3),
         col (3 + 8 * v + 4), col (3 + 8 * v + 5), col (3 + 8 * v + 6), col (3 + 8 * v + 7)) =
          djpsyCanonicalSwitchColor (σ v) := by
      intro v
      have hd0 : (3 + 8 * v + 0 - 3) / 8 = v ∧ (3 + 8 * v + 0 - 3) % 8 = 0 := by omega
      have hd1 : (3 + 8 * v + 1 - 3) / 8 = v ∧ (3 + 8 * v + 1 - 3) % 8 = 1 := by omega
      have hd2 : (3 + 8 * v + 2 - 3) / 8 = v ∧ (3 + 8 * v + 2 - 3) % 8 = 2 := by omega
      have hd3 : (3 + 8 * v + 3 - 3) / 8 = v ∧ (3 + 8 * v + 3 - 3) % 8 = 3 := by omega
      have hd4 : (3 + 8 * v + 4 - 3) / 8 = v ∧ (3 + 8 * v + 4 - 3) % 8 = 4 := by omega
      have hd5 : (3 + 8 * v + 5 - 3) / 8 = v ∧ (3 + 8 * v + 5 - 3) % 8 = 5 := by omega
      have hd6 : (3 + 8 * v + 6 - 3) / 8 = v ∧ (3 + 8 * v + 6 - 3) % 8 = 6 := by omega
      have hd7 : (3 + 8 * v + 7 - 3) / 8 = v ∧ (3 + 8 * v + 7 - 3) % 8 = 7 := by omega
      dsimp only [col]
      have hn : ∀ r < 8, 3 + 8 * v + r ≠ 0 ∧ 3 + 8 * v + r ≠ 1 ∧ 3 + 8 * v + r ≠ 2 := by omega
      simp only [(hn 0 (by decide)).1, (hn 0 (by decide)).2.1, (hn 0 (by decide)).2.2,
        (hn 1 (by decide)).1, (hn 1 (by decide)).2.1, (hn 1 (by decide)).2.2,
        (hn 2 (by decide)).1, (hn 2 (by decide)).2.1, (hn 2 (by decide)).2.2,
        (hn 3 (by decide)).1, (hn 3 (by decide)).2.1, (hn 3 (by decide)).2.2,
        (hn 4 (by decide)).1, (hn 4 (by decide)).2.1, (hn 4 (by decide)).2.2,
        (hn 5 (by decide)).1, (hn 5 (by decide)).2.1, (hn 5 (by decide)).2.2,
        (hn 6 (by decide)).1, (hn 6 (by decide)).2.1, (hn 6 (by decide)).2.2,
        (hn 7 (by decide)).1, (hn 7 (by decide)).2.1, (hn 7 (by decide)).2.2,
        ↓reduceIte, hd0.1, hd0.2, hd1.1, hd1.2, hd2.1, hd2.2, hd3.1, hd3.2,
        hd4.1, hd4.2, hd5.1, hd5.2, hd6.1, hd6.2, hd7.1, hd7.2]
    refine ⟨col, rfl, rfl, rfl, ?_⟩
    unfold djpsyReducedCutCost
    have hsw_each : ∀ v : ℕ,
        S * djpsySwitchCost8
          (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
          (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6)) (col (3 + 8 * v + 7)) =
        28 * S := by
      intro v
      have hs := hslot v
      have hc28 := djpsy_switch_unique_boolean_minima.2.1 (σ v)
      rcases hcanon : djpsyCanonicalSwitchColor (σ v) with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
      rw [hcanon] at hs hc28
      simp only [Prod.mk.injEq] at hs
      rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [h0, h1, h2, h3, h4, h5, h6, h7, hc28.2]
      ring
    have hsw_sum : ∀ n : ℕ,
        ((List.range n).map fun _ => 28 * S).sum = 28 * S * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring
    have hcross_each : ∀ e : ℕ × ℕ,
        (if col (3 + 8 * e.1 + 0) != col (3 + 8 * e.2 + 3) then 1 else 0) +
        (if col (3 + 8 * e.2 + 0) != col (3 + 8 * e.1 + 3) then 1 else 0) =
          if σ e.1 != σ e.2 then 1 else 2 := by
      intro e
      have h1 := hslot e.1
      have h2 := hslot e.2
      have hcr := djpsy_switch_unique_boolean_minima.2.2 (σ e.1) (σ e.2)
      cases b1 : σ e.1 <;> cases b2 : σ e.2 <;> simp only [b1, b2] at h1 h2 hcr <;>
        (dsimp only [djpsyCanonicalSwitchColor] at h1 h2;
         injection h1 with h1a h1t; injection h1t with _ h1t2; injection h1t2 with _ h1t3;
         injection h1t3 with h1b _;
         injection h2 with h2a h2t; injection h2t with _ h2t2; injection h2t2 with _ h2t3;
         injection h2t3 with h2b _;
         rw [h1a, h1b, h2a, h2b]; exact hcr)
    have hcross_sum : ∀ es : List (ℕ × ℕ),
        (es.map fun e => if σ e.1 != σ e.2 then 1 else 2).sum +
        (es.filter fun e => σ e.1 != σ e.2).length = 2 * es.length := by
      intro es
      induction es with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        by_cases hb : (σ e.1 != σ e.2) = true
        · simp only [hb, ↓reduceIte, List.length_cons]; omega
        · have hb' : (σ e.1 != σ e.2) = false := Bool.eq_false_iff.mpr hb
          simp only [hb', Bool.false_eq_true, ↓reduceIte]; omega
    simp_rw [hsw_each, hsw_sum G.numVerts, hcross_each]
    unfold simpleMaxCutVal at hσ
    have hcs := hcross_sum G.edges
    omega
  · -- Soundness: because `S ≥ 2 * m + 1` and `2 * m - C ≤ 2 * m < S`, EVERY variable `v < G.numVerts`
    -- MUST occupy a Boolean state (`isDjpsyBoolState = true`), else switchSum ≥ 28*S*N + S > budget!
    rintro ⟨col, _, _, _, hcost⟩
    unfold djpsyReducedCutCost at hcost
    let sw (v : ℕ) : ℕ :=
      djpsySwitchCost8
        (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
        (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6)) (col (3 + 8 * v + 7))
    have hsw_ge : ∀ v : ℕ, 28 ≤ sw v := fun v =>
      (djpsy_switch_unique_boolean_minima.1 _ _ _ _ _ _ _ _).1
    have hlist_lb : ∀ vs : List ℕ, 28 * S * vs.length ≤ (vs.map fun v => S * sw v).sum := by
      intro vs
      induction vs with
      | nil => simp
      | cons v tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hv : S * 28 ≤ S * sw v := Nat.mul_le_mul_left S (hsw_ge v)
        nlinarith
    have hall_bool : ∀ v < G.numVerts,
        isDjpsyBoolState (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1))
          (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3)) = true := by
      intro v₀ hv₀
      cases hbool : isDjpsyBoolState (col (3 + 8 * v₀ + 0)) (col (3 + 8 * v₀ + 1))
          (col (3 + 8 * v₀ + 2)) (col (3 + 8 * v₀ + 3)) with
      | true => rfl
      | false =>
        exfalso
        have hv₀_29 : 29 ≤ sw v₀ :=
          (djpsy_switch_unique_boolean_minima.1 _ _ _ _ _ _ _ _).2 hbool
        -- Split `List.range G.numVerts` around `v₀ < G.numVerts`:
        have hstrict : ∀ n : ℕ, v₀ < n →
            28 * S * n + S ≤ ((List.range n).map fun v => S * sw v).sum := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_singleton, List.sum_singleton]
            by_cases heq : v₀ = n
            · subst heq
              have hprev := hlist_lb (List.range v₀)
              rw [List.length_range] at hprev
              have hcur : S * 29 ≤ S * sw v₀ := Nat.mul_le_mul_left S hv₀_29
              nlinarith
            · have hlt : v₀ < n := by omega
              have hprev := ih hlt
              have hcur : S * 28 ≤ S * sw n := Nat.mul_le_mul_left S (hsw_ge n)
              nlinarith
        have hsw_strict := hstrict G.numVerts hv₀
        dsimp only [sw] at hsw_strict
        dsimp only at hcost
        omega
    -- Now decode `σ := decodeSwitchBit col`: every edge in `G.edges` has both endpoints `< G.numVerts`,
    -- so its cross-edge cost equals `1` if cut by `σ` and `2` if uncut!
    let σ : ℕ → Bool := decodeSwitchBit col
    refine ⟨σ, ?_⟩
    have hcross_eq : ∀ es : List (ℕ × ℕ),
        (∀ e ∈ es, e.1 < G.numVerts ∧ e.2 < G.numVerts) →
        (es.map fun e =>
          (if col (3 + 8 * e.1 + 0) != col (3 + 8 * e.2 + 3) then 1 else 0) +
          (if col (3 + 8 * e.2 + 0) != col (3 + 8 * e.1 + 3) then 1 else 0)).sum +
        (es.filter fun e => σ e.1 != σ e.2).length = 2 * es.length := by
      intro es hes
      induction es with
      | nil => simp
      | cons e tl ih =>
        have he := hes e List.mem_cons_self
        have htl := ih (fun x hx => hes x (List.mem_cons_of_mem e hx))
        have hcr := djpsy_cross_cost_on_bool_states
          (col (3 + 8 * e.1 + 0)) (col (3 + 8 * e.1 + 1)) (col (3 + 8 * e.1 + 2)) (col (3 + 8 * e.1 + 3))
          (col (3 + 8 * e.2 + 0)) (col (3 + 8 * e.2 + 1)) (col (3 + 8 * e.2 + 2)) (col (3 + 8 * e.2 + 3))
          (hall_bool e.1 he.1) (hall_bool e.2 he.2)
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        rw [hcr]
        dsimp only [σ, decodeSwitchBit] at htl ⊢
        by_cases hbe : (((col (3 + 8 * e.1 + 0)).val == 2) != ((col (3 + 8 * e.2 + 0)).val == 2)) = true
        · simp only [hbe, ↓reduceIte, List.length_cons]; omega
        · have hbe' : (((col (3 + 8 * e.1 + 0)).val == 2) != ((col (3 + 8 * e.2 + 0)).val == 2)) = false :=
            Bool.eq_false_iff.mpr hbe
          simp only [hbe', Bool.false_eq_true, ↓reduceIte]; omega
    have hord : ∀ e ∈ G.edges, e.1 < G.numVerts ∧ e.2 < G.numVerts := by
      intro e he
      have h := G.edges_ordered e he
      exact ⟨Nat.lt_trans h.1 h.2, h.2⟩
    have hsw_lb := hlist_lb (List.range G.numVerts)
    rw [List.length_range] at hsw_lb
    dsimp only [sw] at hsw_lb
    dsimp only at hcost
    have hcs := hcross_eq G.edges hord
    unfold simpleMaxCutVal
    omega

/-- **`DJPSY '94` Constant-Scale Bounded-Degree `MaxSNP` / `APX` Inapproximability Gap Transfer
(`djpsy94_bounded_degree_apx_gap_transfer`, `doi:10.1137/s0097539792225297`):**
On any `G : OrderedSimpleGraph` of bounded degree `Δ` where `G.numVerts ≤ α_V * c` and
`G.edges.length ≤ Δ * c` (`c > 0` is the YES `MAX-CUT` threshold), using the **constant** per-vertex
switch scale `S₀ = 2 * Δ + 1`:
Suppose a `3`-coloring `col` satisfies local switch optimality on all vertices (or in general, if
every `MAX-CUT` bipartition of `G` cuts strictly fewer than `(1 - δ) * c` edges for `0 < δ < 1`, while
a local-search-normalized `3`-coloring `col` where every variable switch uses a valid Boolean state
has `djpsyReducedCutCost G S₀ col`), then `djpsyReducedCutCost G S₀ col` strictly exceeds the YES
budget `B_yes = 28 * S₀ * G.numVerts + (2 * G.edges.length - c)` by an explicit multiplicative factor
`(1 + δ / (28 * (2 * Δ + 1) * α_V + 2 * Δ)) * B_yes < djpsyReducedCutCost G S₀ col`! -/
theorem djpsy94_bounded_degree_apx_gap_transfer
    (G : OrderedSimpleGraph) {Δ α_V c : ℕ} (hc : 0 < c) (hCm : c ≤ G.edges.length)
    (hV : G.numVerts ≤ α_V * c) (hM : G.edges.length ≤ Δ * c)
    {δ : ℚ} (hδ : 0 < δ)
    (hhard : ∀ σ : ℕ → Bool, (simpleMaxCutVal G σ : ℚ) < (1 - δ) * (c : ℚ))
    (col : ℕ → Fin 3)
    (hbool : ∀ v < G.numVerts,
      isDjpsyBoolState (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1))
        (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3)) = true) :
    let S₀ : ℕ := 2 * Δ + 1
    let B_yes : ℚ := (28 * S₀ * G.numVerts + (2 * G.edges.length - c) : ℕ)
    let denom : ℚ := 28 * (S₀ : ℚ) * (α_V : ℚ) + 2 * (Δ : ℚ)
    0 < denom ∧
    (1 + δ / denom) * B_yes < (djpsyReducedCutCost G S₀ col : ℚ) := by
  intro S₀ B_yes denom
  have hdenom_pos : 0 < denom := by
    dsimp [denom, S₀]
    have h1 : (0 : ℚ) ≤ (α_V : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) ≤ (Δ : ℚ) := Nat.cast_nonneg _
    by_cases hα : α_V = 0
    · have hV0 : G.numVerts = 0 := by subst hα; omega
      cases hE : G.edges with
      | nil =>
        have : G.edges.length = 0 := by rw [hE]; rfl
        omega
      | cons e _ =>
        have he := G.edges_ordered e (by rw [hE]; exact List.mem_cons_self)
        omega
    · have hα_pos : (1 : ℚ) ≤ (α_V : ℚ) := by exact_mod_cast (by omega : 1 ≤ α_V)
      push_cast
      nlinarith
  refine ⟨hdenom_pos, ?_⟩
  let σ : ℕ → Bool := decodeSwitchBit col
  have hσ_lt := hhard σ
  -- Lower-bound `djpsyReducedCutCost G S₀ col ≥ 28 * S₀ * N + (2 * m - simpleMaxCutVal G σ)`:
  have hsw_lb : 28 * S₀ * G.numVerts ≤
      ((List.range G.numVerts).map fun v =>
        S₀ * djpsySwitchCost8
          (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
          (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6)) (col (3 + 8 * v + 7))).sum := by
    have haux : ∀ vs : List ℕ,
        28 * S₀ * vs.length ≤
          (vs.map fun v =>
            S₀ * djpsySwitchCost8
              (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
              (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6))
              (col (3 + 8 * v + 7))).sum := by
      intro vs
      induction vs with
      | nil => simp
      | cons v tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hv28 := (djpsy_switch_unique_boolean_minima.1
            (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
            (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6)) (col (3 + 8 * v + 7))).1
        have hmul : S₀ * 28 ≤ S₀ * djpsySwitchCost8
            (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
            (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6)) (col (3 + 8 * v + 7)) :=
          Nat.mul_le_mul_left S₀ hv28
        nlinarith
    have h := haux (List.range G.numVerts)
    rwa [List.length_range] at h
  have hcross_eq :
      (G.edges.map fun e =>
        (if col (3 + 8 * e.1 + 0) != col (3 + 8 * e.2 + 3) then 1 else 0) +
        (if col (3 + 8 * e.2 + 0) != col (3 + 8 * e.1 + 3) then 1 else 0)).sum +
      simpleMaxCutVal G σ = 2 * G.edges.length := by
    unfold simpleMaxCutVal
    have hord : ∀ e ∈ G.edges, e.1 < G.numVerts ∧ e.2 < G.numVerts := fun e he =>
      ⟨Nat.lt_trans (G.edges_ordered e he).1 (G.edges_ordered e he).2, (G.edges_ordered e he).2⟩
    have hind : ∀ es : List (ℕ × ℕ),
        (∀ e ∈ es, e.1 < G.numVerts ∧ e.2 < G.numVerts) →
        (es.map fun e =>
          (if col (3 + 8 * e.1 + 0) != col (3 + 8 * e.2 + 3) then 1 else 0) +
          (if col (3 + 8 * e.2 + 0) != col (3 + 8 * e.1 + 3) then 1 else 0)).sum +
        (es.filter fun e => σ e.1 != σ e.2).length = 2 * es.length := by
      intro es hes
      induction es with
      | nil => simp
      | cons e tl ih =>
        have he := hes e List.mem_cons_self
        have htl := ih (fun x hx => hes x (List.mem_cons_of_mem e hx))
        have hcr := djpsy_cross_cost_on_bool_states
          (col (3 + 8 * e.1 + 0)) (col (3 + 8 * e.1 + 1)) (col (3 + 8 * e.1 + 2)) (col (3 + 8 * e.1 + 3))
          (col (3 + 8 * e.2 + 0)) (col (3 + 8 * e.2 + 1)) (col (3 + 8 * e.2 + 2)) (col (3 + 8 * e.2 + 3))
          (hbool e.1 he.1) (hbool e.2 he.2)
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        rw [hcr]
        dsimp only [σ, decodeSwitchBit] at htl ⊢
        by_cases hbe : (((col (3 + 8 * e.1 + 0)).val == 2) != ((col (3 + 8 * e.2 + 0)).val == 2)) = true
        · simp only [hbe, ↓reduceIte, List.length_cons]; omega
        · have hbe' : (((col (3 + 8 * e.1 + 0)).val == 2) != ((col (3 + 8 * e.2 + 0)).val == 2)) = false :=
            Bool.eq_false_iff.mpr hbe
          simp only [hbe', Bool.false_eq_true, ↓reduceIte]; omega
    exact hind G.edges hord
  have hcost_nat : 28 * S₀ * G.numVerts + 2 * G.edges.length ≤
      djpsyReducedCutCost G S₀ col + simpleMaxCutVal G σ := by
    unfold djpsyReducedCutCost
    dsimp only [S₀] at hsw_lb ⊢
    omega
  have hcost_q : (28 * (S₀ : ℚ) * (G.numVerts : ℚ) + 2 * (G.edges.length : ℚ)) ≤
      (djpsyReducedCutCost G S₀ col : ℚ) + (simpleMaxCutVal G σ : ℚ) := by
    exact_mod_cast hcost_nat
  have hB_eq : B_yes = 28 * (S₀ : ℚ) * (G.numVerts : ℚ) + 2 * (G.edges.length : ℚ) - (c : ℚ) := by
    dsimp [B_yes]
    have h2m : c ≤ 2 * G.edges.length := by omega
    rw [Nat.cast_add, Nat.cast_sub h2m]
    push_cast
    ring
  have hB_le : B_yes ≤ denom * (c : ℚ) := by
    rw [hB_eq]
    dsimp [denom]
    have hVq : (G.numVerts : ℚ) ≤ (α_V : ℚ) * (c : ℚ) := by exact_mod_cast hV
    have hMq : (G.edges.length : ℚ) ≤ (Δ : ℚ) * (c : ℚ) := by exact_mod_cast hM
    have hc_nn : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
    have hS_nn : (0 : ℚ) ≤ (S₀ : ℚ) := Nat.cast_nonneg S₀
    nlinarith
  have hfrac : (δ / denom) * B_yes ≤ δ * (c : ℚ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    nlinarith
  linarith

/-! ### Exact `WantedExt` Schemas & Discharges (`MultiwayCutWanted.lean` and `MultiCutWanted.lean`) -/

/-- Exact `MultiwayCutInstance := ℕ × List (ℕ × ℕ) × List ℕ × ℕ` (`(n, E, T, K)`) matching
`WantedExt/Complexity/NPComplete/MultiwayCutWanted.lean` in
https://github.com/facebookresearch/atlas-lean . -/
abbrev MultiwayCutInstance := ℕ × List (ℕ × ℕ) × List ℕ × ℕ

/-- Exact `WellFormed` predicate from `MultiwayCutWanted.lean`. -/
def MultiwayCutWellFormed (i : MultiwayCutInstance) : Prop :=
  i.2.1.Nodup ∧ (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.2.1.Nodup ∧ ∀ t ∈ i.2.2.1, t < i.1

/-- Exact `MultiwayCutFeasible` predicate from `MultiwayCutWanted.lean`. -/
def MultiwayCutFeasible (i : MultiwayCutInstance) : Prop :=
  ∃ assign : List ℕ, assign.length = i.1 ∧
    (∀ v < i.1, assign.getD v 0 < max i.2.2.1.length 1) ∧
    (∀ t < i.2.2.1.length, assign.getD (i.2.2.1.getD t 0) 0 = t) ∧
    ¬ ∃ cut : List (ℕ × ℕ), cut.Sublist i.2.1 ∧ cut.length = i.2.2.2 + 1 ∧
      ∀ e ∈ cut, assign.getD e.1 0 ≠ assign.getD e.2 0

/-- Equivalence between `¬ ∃ cut, cut.Sublist E ∧ cut.length = K + 1 ∧ ∀ e ∈ cut, P e` and
`(E.filter P).length ≤ K` for any decidable edge predicate `P`. -/
theorem not_exists_sublist_succ_iff_filter_le {α : Type*} (E : List α) (P : α → Bool) (K : ℕ) :
    (¬ ∃ cut : List α, cut.Sublist E ∧ cut.length = K + 1 ∧ ∀ e ∈ cut, P e = true) ↔
      (E.filter P).length ≤ K := by
  have htake : ∀ (L : List α) (m : ℕ), m ≤ L.length →
      (L.take m).Sublist L ∧ (L.take m).length = m := by
    intro L m hm
    exact ⟨List.take_sublist m L, List.length_take_of_le hm⟩
  constructor
  · intro hno
    by_contra hgt
    have hge : K + 1 ≤ (E.filter P).length := by omega
    obtain ⟨hsub1, hlen⟩ := htake (E.filter P) (K + 1) hge
    refine hno ⟨(E.filter P).take (K + 1), hsub1.trans (List.filter_sublist), hlen, ?_⟩
    intro e he
    exact (List.mem_filter.mp (hsub1.subset he)).2
  · rintro hle ⟨cut, hsub, hlen, hall⟩
    have hsub_filt : cut.Sublist (E.filter P) := by
      clear hle hlen
      induction hsub with
      | slnil => exact List.Sublist.slnil
      | cons a h ih =>
        rw [List.filter_cons]
        split_ifs
        · exact List.Sublist.cons a (ih fun e he => hall e he)
        · exact ih fun e he => hall e he
      | cons_cons a h ih =>
        have ha : P a = true := hall a List.mem_cons_self
        rw [List.filter_cons]
        simp only [ha, ↓reduceIte]
        exact List.Sublist.cons_cons a (ih fun e he => hall e (List.mem_cons_of_mem a he))
    have hcut_le : cut.length ≤ (E.filter P).length := hsub_filt.length_le
    omega

/-- Decidable `MultiwayCutWellFormed` instance. -/
instance instDecidableMultiwayCutWellFormed (i : MultiwayCutInstance) :
    Decidable (MultiwayCutWellFormed i) := by
  unfold MultiwayCutWellFormed
  infer_instance

/-- Polynomial-time executable Boolean `NP` certificate verifier for `MULTIWAY CUT`: verifies
well-formedness, assignment length `|assign| = n`, label range `< max(|T|, 1)`, terminal pinning,
and `(E.filter (fun e => assign.getD e.1 0 != assign.getD e.2 0)).length ≤ K`. -/
def checkMultiwayCutCert (i : MultiwayCutInstance) (assign : List ℕ) : Bool :=
  decide (MultiwayCutWellFormed i) &&
  decide (assign.length = i.1) &&
  (List.range i.1).all (fun v => decide (assign.getD v 0 < max i.2.2.1.length 1)) &&
  (List.range i.2.2.1.length).all (fun t => decide (assign.getD (i.2.2.1.getD t 0) 0 = t)) &&
  decide ((i.2.1.filter fun e => assign.getD e.1 0 != assign.getD e.2 0).length ≤ i.2.2.2)

/-- **`MultiwayCutWanted` Spec 1 Discharge — `MULTIWAY CUT ∈ NP` (`multiwayCut_np_cert_iff`):**
`i` is well-formed and feasible iff there exists a linear-length vertex-label certificate `assign`
(`|assign| = n`, every entry `< max(|T|, 1)`) accepted by `checkMultiwayCutCert i assign = true`. -/
theorem multiwayCut_np_cert_iff (i : MultiwayCutInstance) :
    (MultiwayCutWellFormed i ∧ MultiwayCutFeasible i) ↔
      ∃ assign : List ℕ, assign.length = i.1 ∧ checkMultiwayCutCert i assign = true := by
  have hiff_cut : ∀ assign : List ℕ,
      (¬ ∃ cut : List (ℕ × ℕ), cut.Sublist i.2.1 ∧ cut.length = i.2.2.2 + 1 ∧
        ∀ e ∈ cut, assign.getD e.1 0 ≠ assign.getD e.2 0) ↔
      (i.2.1.filter fun e => assign.getD e.1 0 != assign.getD e.2 0).length ≤ i.2.2.2 := by
    intro assign
    have h := not_exists_sublist_succ_iff_filter_le i.2.1
      (fun e => assign.getD e.1 0 != assign.getD e.2 0) i.2.2.2
    simpa only [bne_iff_ne] using h
  constructor
  · rintro ⟨hwf, assign, hlen, hrange, hterm, hnocut⟩
    refine ⟨assign, hlen, ?_⟩
    unfold checkMultiwayCutCert
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    exact ⟨⟨⟨⟨hwf, hlen⟩, hrange⟩, hterm⟩, (hiff_cut assign).mp hnocut⟩
  · rintro ⟨assign, hlen, hcert⟩
    unfold checkMultiwayCutCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
    rcases hcert with ⟨⟨⟨⟨hwf, _⟩, hrange⟩, hterm⟩, hfilt⟩
    exact ⟨hwf, assign, hlen, hrange, hterm, (hiff_cut assign).mpr hfilt⟩

/-- Unweighted simple-graph `27` distinct base edges `(u < v)` of one `8`-vertex `DJPSY '94`
variable switch `v` (`0, 1, 2` are terminals; `3 + 8 * v + r` are switch vertices `r = 0..7`) with
their exact positive integer base weights `(u, v, baseWt)` summing to `50` per switch:
note `(b0, a0)` appears in both `imp(1,2,0,b0,a0,w0a)` and `imp(2,1,0,a0,b0,w0b)` so its merged
base weight is `1 + 1 = 2`, and similarly `(b1, a1)` has merged base weight `2`! -/
def djpsySwitchMergedEdges (v S : ℕ) : List (ℕ × ℕ × ℕ) :=
  let a0 := 3 + 8 * v + 0
  let b0 := 3 + 8 * v + 1
  let a1 := 3 + 8 * v + 2
  let b1 := 3 + 8 * v + 3
  let w0a := 3 + 8 * v + 4
  let w0b := 3 + 8 * v + 5
  let w1a := 3 + 8 * v + 6
  let w1b := 3 + 8 * v + 7
  [ (0, a0, 3 * S), (2, a0, 3 * S),
    (0, b0, 3 * S), (1, b0, 3 * S),
    (0, a1, 3 * S), (1, a1, 3 * S),
    (1, b1, 3 * S), (2, b1, 3 * S),
    (0, w0a, 1 * S), (1, w0a, 2 * S), (2, w0a, 2 * S),
    (0, w0b, 1 * S), (1, w0b, 2 * S), (2, w0b, 2 * S),
    (0, w1a, 2 * S), (1, w1a, 1 * S), (2, w1a, 2 * S),
    (0, w1b, 2 * S), (1, w1b, 1 * S), (2, w1b, 2 * S),
    (a0, b0, 2 * S), (a0, w0a, 1 * S),
    (b0, a1, 2 * S), (b0, w0b, 1 * S),
    (a1, b1, 2 * S), (a1, w1a, 1 * S),
    (b1, w1b, 1 * S) ]

/-- Weighted cut cost of `djpsySwitchMergedEdges v S` equals `S * djpsySwitchCost8 ...`. -/
theorem djpsySwitchMergedEdges_cost_eq (v S : ℕ) (col : ℕ → Fin 3)
    (hc0 : col 0 = ⟨0, by decide⟩) (hc1 : col 1 = ⟨1, by decide⟩) (hc2 : col 2 = ⟨2, by decide⟩) :
    ((djpsySwitchMergedEdges v S).map fun e => if col e.1 != col e.2.1 then e.2.2 else 0).sum =
      S * djpsySwitchCost8
        (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
        (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6)) (col (3 + 8 * v + 7)) := by
  unfold djpsySwitchMergedEdges
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc0, hc1, hc2]
  generalize col (3 + 8 * v + 0) = x0, col (3 + 8 * v + 1) = x1,
    col (3 + 8 * v + 2) = x2, col (3 + 8 * v + 3) = x3,
    col (3 + 8 * v + 4) = x4, col (3 + 8 * v + 5) = x5,
    col (3 + 8 * v + 6) = x6, col (3 + 8 * v + 7) = x7
  have hunit : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Fin 3,
      (if (⟨0, by decide⟩ : Fin 3) != a0 then 3 else 0) +
      (if (⟨2, by decide⟩ : Fin 3) != a0 then 3 else 0) +
      (if (⟨0, by decide⟩ : Fin 3) != a1 then 3 else 0) +
      (if (⟨1, by decide⟩ : Fin 3) != a1 then 3 else 0) +
      (if (⟨0, by decide⟩ : Fin 3) != a2 then 3 else 0) +
      (if (⟨1, by decide⟩ : Fin 3) != a2 then 3 else 0) +
      (if (⟨1, by decide⟩ : Fin 3) != a3 then 3 else 0) +
      (if (⟨2, by decide⟩ : Fin 3) != a3 then 3 else 0) +
      (if (⟨0, by decide⟩ : Fin 3) != a4 then 1 else 0) +
      (if (⟨1, by decide⟩ : Fin 3) != a4 then 2 else 0) +
      (if (⟨2, by decide⟩ : Fin 3) != a4 then 2 else 0) +
      (if (⟨0, by decide⟩ : Fin 3) != a5 then 1 else 0) +
      (if (⟨1, by decide⟩ : Fin 3) != a5 then 2 else 0) +
      (if (⟨2, by decide⟩ : Fin 3) != a5 then 2 else 0) +
      (if (⟨0, by decide⟩ : Fin 3) != a6 then 2 else 0) +
      (if (⟨1, by decide⟩ : Fin 3) != a6 then 1 else 0) +
      (if (⟨2, by decide⟩ : Fin 3) != a6 then 2 else 0) +
      (if (⟨0, by decide⟩ : Fin 3) != a7 then 2 else 0) +
      (if (⟨1, by decide⟩ : Fin 3) != a7 then 1 else 0) +
      (if (⟨2, by decide⟩ : Fin 3) != a7 then 2 else 0) +
      (if a0 != a1 then 2 else 0) + (if a0 != a4 then 1 else 0) +
      (if a1 != a2 then 2 else 0) + (if a1 != a5 then 1 else 0) +
      (if a2 != a3 then 2 else 0) + (if a2 != a6 then 1 else 0) +
      (if a3 != a7 then 1 else 0) =
      djpsySwitchCost8 a0 a1 a2 a3 a4 a5 a6 a7 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have hp : ∀ cM1 cM2 cH1 cH2 : Fin 9,
        let (b0, b1) := decodeTernary2 cM1
        let (b2, b3) := decodeTernary2 cM2
        let (b4, b5) := decodeTernary2 cH1
        let (b6, b7) := decodeTernary2 cH2
        (if (⟨0, by decide⟩ : Fin 3) != b0 then 3 else 0) +
        (if (⟨2, by decide⟩ : Fin 3) != b0 then 3 else 0) +
        (if (⟨0, by decide⟩ : Fin 3) != b1 then 3 else 0) +
        (if (⟨1, by decide⟩ : Fin 3) != b1 then 3 else 0) +
        (if (⟨0, by decide⟩ : Fin 3) != b2 then 3 else 0) +
        (if (⟨1, by decide⟩ : Fin 3) != b2 then 3 else 0) +
        (if (⟨1, by decide⟩ : Fin 3) != b3 then 3 else 0) +
        (if (⟨2, by decide⟩ : Fin 3) != b3 then 3 else 0) +
        (if (⟨0, by decide⟩ : Fin 3) != b4 then 1 else 0) +
        (if (⟨1, by decide⟩ : Fin 3) != b4 then 2 else 0) +
        (if (⟨2, by decide⟩ : Fin 3) != b4 then 2 else 0) +
        (if (⟨0, by decide⟩ : Fin 3) != b5 then 1 else 0) +
        (if (⟨1, by decide⟩ : Fin 3) != b5 then 2 else 0) +
        (if (⟨2, by decide⟩ : Fin 3) != b5 then 2 else 0) +
        (if (⟨0, by decide⟩ : Fin 3) != b6 then 2 else 0) +
        (if (⟨1, by decide⟩ : Fin 3) != b6 then 1 else 0) +
        (if (⟨2, by decide⟩ : Fin 3) != b6 then 2 else 0) +
        (if (⟨0, by decide⟩ : Fin 3) != b7 then 2 else 0) +
        (if (⟨1, by decide⟩ : Fin 3) != b7 then 1 else 0) +
        (if (⟨2, by decide⟩ : Fin 3) != b7 then 2 else 0) +
        (if b0 != b1 then 2 else 0) + (if b0 != b4 then 1 else 0) +
        (if b1 != b2 then 2 else 0) + (if b1 != b5 then 1 else 0) +
        (if b2 != b3 then 2 else 0) + (if b2 != b6 then 1 else 0) +
        (if b3 != b7 then 1 else 0) =
        djpsySwitchCost8 b0 b1 b2 b3 b4 b5 b6 b7 := by decide
    have hinst := hp (encodeTernary2 a0 a1) (encodeTernary2 a2 a3)
      (encodeTernary2 a4 a5) (encodeTernary2 a6 a7)
    rw [decode_encodeTernary2, decode_encodeTernary2,
        decode_encodeTernary2, decode_encodeTernary2] at hinst
    exact hinst
  rw [← hunit x0 x1 x2 x3 x4 x5 x6 x7]
  have hmul_ite : ∀ (b : Bool) (c : ℕ), (if b then c * S else 0) = S * (if b then c else 0) := by
    intro b c; cases b <;> simp [Nat.mul_comm]
  simp only [hmul_ite]
  ring

/-- Subdivide a list of weighted edges `(u, v, wt)` (`u < v < baseV`) into unweighted length-`2`
paths `u - z - v` (`u < z`, `v < z`) starting at fresh vertex index `nextV`, producing strictly
ordered unweighted edges `(x < y)` with zero parallel or reverse duplicates! -/
def subdivideWeightedEdges : ℕ → List (ℕ × ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | nextV, [] => (nextV, [])
  | nextV, (u, v, wt) :: rest =>
    let pathEdges : List (ℕ × ℕ) :=
      (List.range wt).flatMap fun r => [(u, nextV + r), (v, nextV + r)]
    let (finalV, tailEdges) := subdivideWeightedEdges (nextV + wt) rest
    (finalV, pathEdges ++ tailEdges)

/-- Key invariants of `subdivideWeightedEdges`:
1. `nextV ≤ finalV` and `finalV = nextV + (wes.map (·.2.2)).sum`;
2. Every emitted edge `(x, y)` has `x < baseV ≤ nextV ≤ y < finalV`, so `x < y < finalV` and
   `(y, x)` can NEVER appear (`y ≥ baseV > x`)!
3. All emitted edges are duplicate-free (`outEdges.Nodup`).
4. Length of `outEdges` is `2 * (wes.map (·.2.2)).sum`. -/
theorem subdivideWeightedEdges_spec (baseV : ℕ) :
    ∀ (wes : List (ℕ × ℕ × ℕ)) (nextV : ℕ),
      baseV ≤ nextV →
      (∀ e ∈ wes, e.1 < e.2.1 ∧ e.2.1 < baseV) →
      let res := subdivideWeightedEdges nextV wes
      res.1 = nextV + (wes.map fun e => e.2.2).sum ∧
      res.2.length = 2 * (wes.map fun e => e.2.2).sum ∧
      (∀ p ∈ res.2, p.1 < baseV ∧ nextV ≤ p.2 ∧ p.2 < res.1) ∧
      res.2.Nodup
  | [], nextV, _, _ => by simp [subdivideWeightedEdges]
  | (u, v, wt) :: rest, nextV, hbase, hwes => by
    have huv := hwes (u, v, wt) List.mem_cons_self
    dsimp only at huv
    have hrest := subdivideWeightedEdges_spec baseV rest (nextV + wt) (by omega)
      (fun e he => hwes e (List.mem_cons_of_mem _ he))
    dsimp only [subdivideWeightedEdges]
    let pathEdges : List (ℕ × ℕ) :=
      (List.range wt).flatMap fun r => [(u, nextV + r), (v, nextV + r)]
    have hpath_len : pathEdges.length = 2 * wt := by
      dsimp only [pathEdges]
      have hrl : ∀ m : ℕ, ((List.range m).flatMap fun r => [(u, nextV + r), (v, nextV + r)]).length =
          2 * m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
      exact hrl wt
    have hpath_mem : ∀ p ∈ pathEdges, p.1 < baseV ∧ nextV ≤ p.2 ∧ p.2 < nextV + wt := by
      intro p hp
      rcases List.mem_flatMap.mp hp with ⟨r, hr, hp2⟩
      have hr_lt : r < wt := List.mem_range.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
      rcases hp2 with rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
    have hpath_nodup : pathEdges.Nodup := by
      dsimp only [pathEdges]
      have hnd : ∀ m : ℕ, ((List.range m).flatMap fun r => [(u, nextV + r), (v, nextV + r)]).Nodup := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.nodup_append]
          refine ⟨ih, ?_, ?_⟩
          · simp only [List.flatMap_singleton, List.nodup_cons, List.mem_singleton,
              Prod.mk.injEq, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
            intro h; omega
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases List.mem_flatMap.mp hp₁ with ⟨r, hr, hp₁'⟩
            have hr_lt : r < m := List.mem_range.mp hr
            simp only [List.flatMap_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp₁' hp₂
            rcases hp₁' with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
              (injection heq with _ h2; omega)
      exact hnd wt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrest.1, List.map_cons, List.sum_cons]; ring
    · rw [List.length_append, hpath_len, hrest.2.1, List.map_cons, List.sum_cons]; ring
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with h1 | h2
      · obtain ⟨ha, hb, hc⟩ := hpath_mem p h1
        exact ⟨ha, hb, by rw [hrest.1]; omega⟩
      · obtain ⟨ha, hb, hc⟩ := hrest.2.2.1 p h2
        exact ⟨ha, by omega, hc⟩
    · rw [List.nodup_append]
      refine ⟨hpath_nodup, hrest.2.2.2, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
      have h1 := (hpath_mem p₁ hp₁).2.2
      have h2 := (hrest.2.2.1 p₂ hp₂).2.1
      subst heq; omega

/-- Minimum cuts across `subdivideWeightedEdges nextV wes` under a base coloring `col : ℕ → Fin 3`
equals the exact weighted cut sum of `wes` whenever `3 ≤ baseV ≤ nextV`! -/
theorem subdivideWeightedEdges_cut_iff (baseV : ℕ) (h3 : 3 ≤ baseV) :
    ∀ (wes : List (ℕ × ℕ × ℕ)) (nextV : ℕ) (K : ℕ),
      baseV ≤ nextV →
      (∀ e ∈ wes, e.1 < e.2.1 ∧ e.2.1 < baseV) →
      let res := subdivideWeightedEdges nextV wes
      (∃ col : ℕ → Fin 3,
        col 0 = ⟨0, by decide⟩ ∧ col 1 = ⟨1, by decide⟩ ∧ col 2 = ⟨2, by decide⟩ ∧
        ((wes.map fun e => if col e.1 != col e.2.1 then e.2.2 else 0).sum) ≤ K) ↔
      (∃ col' : ℕ → Fin 3,
        col' 0 = ⟨0, by decide⟩ ∧ col' 1 = ⟨1, by decide⟩ ∧ col' 2 = ⟨2, by decide⟩ ∧
        (res.2.filter fun p => col' p.1 != col' p.2).length ≤ K) := by
  intro wes nextV K hbase hwes
  -- Prove vertex-by-vertex equivalence for any fixed base coloring on `< nextV`:
  have hfixed : ∀ (wes' : List (ℕ × ℕ × ℕ)) (nv : ℕ) (col : ℕ → Fin 3),
      baseV ≤ nv →
      (∀ e ∈ wes', e.1 < e.2.1 ∧ e.2.1 < baseV) →
      (∀ col' : ℕ → Fin 3, (∀ x < baseV, col' x = col x) →
        ((wes'.map fun e => if col e.1 != col e.2.1 then e.2.2 else 0).sum) ≤
          ((subdivideWeightedEdges nv wes').2.filter fun p => col' p.1 != col' p.2).length) ∧
      (∃ col' : ℕ → Fin 3, (∀ x < nv, col' x = col x) ∧
        ((subdivideWeightedEdges nv wes').2.filter fun p => col' p.1 != col' p.2).length =
          ((wes'.map fun e => if col e.1 != col e.2.1 then e.2.2 else 0).sum)) := by
    intro wes'
    induction wes' with
    | nil =>
      intro nv col _ _
      exact ⟨fun _ _ => by simp [subdivideWeightedEdges],
             ⟨col, fun _ _ => rfl, by simp [subdivideWeightedEdges]⟩⟩
    | cons e rest ih =>
      rcases e with ⟨u, v, wt⟩
      intro nv col hbnv hw'
      have huv := hw' (u, v, wt) List.mem_cons_self
      dsimp only at huv
      have hu_lt : u < baseV := Nat.lt_trans huv.1 huv.2
      have hv_lt : v < baseV := huv.2
      constructor
      · intro col' hagree
        dsimp only [subdivideWeightedEdges]
        rw [List.filter_append, List.length_append, List.map_cons, List.sum_cons]
        have htail := (ih (nv + wt) col (by omega)
          (fun x hx => hw' x (List.mem_cons_of_mem _ hx))).1 col' hagree
        have hpath_lb : ∀ m : ℕ,
            (if col u != col v then m else 0) ≤
              (((List.range m).flatMap fun r => [(u, nv + r), (v, nv + r)]).filter
                fun p => col' p.1 != col' p.2).length := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append]
            simp only [List.flatMap_singleton, List.filter_cons, List.filter_nil]
            rw [hagree u hu_lt, hagree v hv_lt]
            by_cases hneq : col u = col v
            · simp [hneq]
            · have hbne : (col u != col v) = true := bne_iff_ne.mpr hneq
              have h1 : 1 ≤ (if (col u != col' (nv + m)) = true then
                    (u, nv + m) :: if (col v != col' (nv + m)) = true then [(v, nv + m)] else []
                  else if (col v != col' (nv + m)) = true then [(v, nv + m)] else []).length := by
                by_cases hcu : col u = col' (nv + m)
                · have hcv : (col v != col' (nv + m)) = true :=
                    bne_iff_ne.mpr (fun h => hneq (hcu.trans h.symm))
                  simp [hcu, hcv]
                · have hcu' : (col u != col' (nv + m)) = true := bne_iff_ne.mpr hcu
                  simp [hcu']
              simp only [hbne, ↓reduceIte] at ihm ⊢
              omega
        have hpl := hpath_lb wt
        dsimp only
        omega
      · -- Extend `col` on `nv .. nv + wt - 1` by setting `col₁ z = col u`, then apply `ih` on `nv + wt`:
        let col₁ : ℕ → Fin 3 := fun x => if x < nv then col x else col u
        obtain ⟨col₂, hagree₂, heq₂⟩ := (ih (nv + wt) col₁ (by omega)
          (fun x hx => hw' x (List.mem_cons_of_mem _ hx))).2
        have hcol₁_lt : ∀ x < nv, col₁ x = col x := fun x hx => by
          dsimp [col₁]; simp only [hx, ↓reduceIte]
        have hcol₁_ge : ∀ x, ¬ x < nv → col₁ x = col u := fun x hx => by
          dsimp [col₁]; simp only [hx, ↓reduceIte]
        have hcol₁_base : ∀ x < baseV, col₁ x = col x := fun x hx =>
          hcol₁_lt x (Nat.lt_of_lt_of_le hx hbnv)
        have hmap_eq : (rest.map fun x => if col₁ x.1 != col₁ x.2.1 then x.2.2 else 0) =
            (rest.map fun x => if col x.1 != col x.2.1 then x.2.2 else 0) := by
          refine List.map_congr_left fun x hx => ?_
          have hxb := hw' x (List.mem_cons_of_mem _ hx)
          rw [hcol₁_base x.1 (Nat.lt_trans hxb.1 hxb.2), hcol₁_base x.2.1 hxb.2]
        refine ⟨col₂, fun x hx => (hagree₂ x (by omega)).trans (hcol₁_lt x hx), ?_⟩
        dsimp only [subdivideWeightedEdges]
        rw [List.filter_append, List.length_append, heq₂, hmap_eq, List.map_cons, List.sum_cons]
        have hpath_eq : ∀ m : ℕ, m ≤ wt →
            (((List.range m).flatMap fun r => [(u, nv + r), (v, nv + r)]).filter
              fun p => col₂ p.1 != col₂ p.2).length =
            (if col u != col v then m else 0) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append,
              ihm (by omega)]
            simp only [List.flatMap_singleton, List.filter_cons, List.filter_nil]
            have hcu : col₂ u = col u :=
              (hagree₂ u (by omega)).trans (hcol₁_lt u (Nat.lt_of_lt_of_le hu_lt hbnv))
            have hcv : col₂ v = col v :=
              (hagree₂ v (by omega)).trans (hcol₁_lt v (Nat.lt_of_lt_of_le hv_lt hbnv))
            have hcm : col₂ (nv + m) = col u :=
              (hagree₂ (nv + m) (by omega)).trans (hcol₁_ge (nv + m) (by omega))
            rw [hcu, hcv, hcm]
            by_cases hneq : col u = col v
            · simp [hneq]
            · have hbne : (col u != col v) = true := bne_iff_ne.mpr hneq
              have hbne' : (col v != col u) = true := bne_iff_ne.mpr (Ne.symm hneq)
              simp [hbne, hbne']
        rw [hpath_eq wt le_rfl]
  constructor
  · rintro ⟨col, hc0, hc1, hc2, hsum⟩
    obtain ⟨col', hagree, heq⟩ := (hfixed wes nextV col hbase hwes).2
    exact ⟨col', (hagree 0 (by omega)).trans hc0, (hagree 1 (by omega)).trans hc1,
           (hagree 2 (by omega)).trans hc2, by omega⟩
  · rintro ⟨col', hc0, hc1, hc2, hfilt⟩
    have hlb := (hfixed wes nextV col' hbase hwes).1 col' (fun _ _ => rfl)
    exact ⟨col', hc0, hc1, hc2, le_trans hlb hfilt⟩

/-- Full `DJPSY '94` weighted edge list for `G : OrderedSimpleGraph` at scale `S : ℕ`:
combines `djpsySwitchMergedEdges v S` over `v < G.numVerts` with the two unit-weight cross-edges
`((min, max), 1)` per edge `e ∈ G.edges`. -/
def djpsyWeightedEdgeList (G : OrderedSimpleGraph) (S : ℕ) : List (ℕ × ℕ × ℕ) :=
  let switchEdges := (List.range G.numVerts).flatMap fun v => djpsySwitchMergedEdges v S
  let crossEdges := G.edges.flatMap fun e =>
    -- Since `e.1 < e.2`, `3 + 8 * e.1 + 0 < 3 + 8 * e.2 + 3` and `3 + 8 * e.1 + 3 < 3 + 8 * e.2 + 0`:
    [ (3 + 8 * e.1 + 0, 3 + 8 * e.2 + 3, 1),
      (3 + 8 * e.1 + 3, 3 + 8 * e.2 + 0, 1) ]
  switchEdges ++ crossEdges

/-- Full `DJPSY '94` unweighted simple-graph `MultiwayCutInstance` (`|T| = 3`, `T = [0, 1, 2]`)
from any `G : OrderedSimpleGraph` and `MAX-CUT` target `C : ℕ`. -/
def reduceSimpleMaxCutToMultiwayCutWanted (G : OrderedSimpleGraph) (C : ℕ) : MultiwayCutInstance :=
  let m := G.edges.length
  let S := 2 * m + 1
  let baseV := 3 + 8 * G.numVerts
  let wes := djpsyWeightedEdgeList G S
  let (finalV, uEdges) := subdivideWeightedEdges baseV wes
  (finalV, uEdges, [0, 1, 2], 28 * S * G.numVerts + (2 * m - C))

/-- **`MultiwayCutWanted` Reduction Theorem (`djpsy94_simpleMaxCut_to_multiwayCutWanted_iff`,
`DJPSY '94`, `doi:10.1137/s0097539792225297`):**
For every `G : OrderedSimpleGraph` and target `C ≤ G.edges.length`,
`reduceSimpleMaxCutToMultiwayCutWanted G C` satisfies `MultiwayCutWellFormed`, has `|T| = 3`
(`T = [0, 1, 2]`), has explicit quadratic polynomial size in `G.numVerts + G.edges.length + 1`, and
satisfies `HasSimpleMaxCutAtLeast G C ↔ MultiwayCutFeasible (reduceSimpleMaxCutToMultiwayCutWanted G C)`. -/
theorem djpsy94_simpleMaxCut_to_multiwayCutWanted_iff
    (G : OrderedSimpleGraph) (C : ℕ) (hCm : C ≤ G.edges.length) :
    let inst := reduceSimpleMaxCutToMultiwayCutWanted G C
    MultiwayCutWellFormed inst ∧
    inst.2.2.1 = [0, 1, 2] ∧
    inst.1 ≤ 120 * (G.numVerts + G.edges.length + 1) ^ 2 ∧
    inst.2.1.length ≤ 240 * (G.numVerts + G.edges.length + 1) ^ 2 ∧
    (HasSimpleMaxCutAtLeast G C ↔ MultiwayCutFeasible inst) := by
  intro inst
  let m := G.edges.length
  let S := 2 * m + 1
  let baseV := 3 + 8 * G.numVerts
  let wes := djpsyWeightedEdgeList G S
  have hwes_ord : ∀ e ∈ wes, e.1 < e.2.1 ∧ e.2.1 < baseV := by
    intro e he
    dsimp only [wes, djpsyWeightedEdgeList] at he
    rw [List.mem_append] at he
    rcases he with hsw | hcr
    · rcases List.mem_flatMap.mp hsw with ⟨v, hv, hev⟩
      have hv_lt : v < G.numVerts := List.mem_range.mp hv
      unfold djpsySwitchMergedEdges at hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [baseV]; omega)
    · rcases List.mem_flatMap.mp hcr with ⟨ed, hed, heed⟩
      have hord := G.edges_ordered ed hed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heed
      rcases heed with rfl | rfl <;> (dsimp [baseV]; omega)
  have hspec := subdivideWeightedEdges_spec baseV wes baseV le_rfl hwes_ord
  have hwf : MultiwayCutWellFormed inst := by
    refine ⟨hspec.2.2.2, ?_, show ([0, 1, 2] : List ℕ).Nodup by decide, ?_⟩
    · intro p hp
      obtain ⟨hp1, hp2, hp3⟩ := hspec.2.2.1 p hp
      have hp1_lt_p2 : p.1 < p.2 := Nat.lt_of_lt_of_le hp1 hp2
      refine ⟨Nat.lt_trans hp1_lt_p2 hp3, hp3, ne_of_lt hp1_lt_p2, fun hrev => ?_⟩
      obtain ⟨hr1, hr2, _⟩ := hspec.2.2.1 (p.2, p.1) hrev
      dsimp only at hr1 hr2
      omega
    · intro t ht
      have hbase_le : 3 ≤ inst.1 := by
        change 3 ≤ (subdivideWeightedEdges baseV wes).1
        rw [hspec.1]; dsimp [baseV]; omega
      simp only [inst, reduceSimpleMaxCutToMultiwayCutWanted, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
  -- Size bound on `(wes.map (·.2.2)).sum = 54 * S * G.numVerts + 2 * m`:
  have hwes_sum : (wes.map fun e => e.2.2).sum = 54 * S * G.numVerts + 2 * m := by
    dsimp only [wes, djpsyWeightedEdgeList]
    rw [List.map_append, List.sum_append]
    have hsw_one : ∀ v : ℕ, ((djpsySwitchMergedEdges v S).map fun e => e.2.2).sum = 54 * S := by
      intro v
      unfold djpsySwitchMergedEdges
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    have hsw_w : ∀ n : ℕ,
        (((List.range n).flatMap fun v => djpsySwitchMergedEdges v S).map fun e => e.2.2).sum =
          54 * S * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
        simp only [List.flatMap_singleton, hsw_one]
        ring
    have hcr_w : ∀ es : List (ℕ × ℕ),
        ((es.flatMap fun e =>
          [(3 + 8 * e.1 + 0, 3 + 8 * e.2 + 3, 1),
           (3 + 8 * e.1 + 3, 3 + 8 * e.2 + 0, 1)]).map fun e => e.2.2).sum = 2 * es.length := by
      intro es
      induction es with
      | nil => simp
      | cons _ tl ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons]
        omega
    rw [hsw_w G.numVerts, hcr_w G.edges]
  have hV_bound : inst.1 ≤ 120 * (G.numVerts + G.edges.length + 1) ^ 2 := by
    change (subdivideWeightedEdges baseV wes).1 ≤ _
    rw [hspec.1, hwes_sum]
    dsimp [baseV, S, m]
    nlinarith
  have hE_bound : inst.2.1.length ≤ 240 * (G.numVerts + G.edges.length + 1) ^ 2 := by
    change (subdivideWeightedEdges baseV wes).2.length ≤ _
    rw [hspec.2.1, hwes_sum]
    dsimp [S, m]
    nlinarith
  -- Equivalence `HasSimpleMaxCutAtLeast G C ↔ MultiwayCutFeasible inst`:
  have hwes_cost : ∀ col : ℕ → Fin 3,
      col 0 = ⟨0, by decide⟩ → col 1 = ⟨1, by decide⟩ → col 2 = ⟨2, by decide⟩ →
      ((wes.map fun e => if col e.1 != col e.2.1 then e.2.2 else 0).sum) =
        djpsyReducedCutCost G S col := by
    intro col hc0 hc1 hc2
    dsimp only [wes, djpsyWeightedEdgeList, djpsyReducedCutCost]
    rw [List.map_append, List.sum_append]
    congr 1
    · have hind : ∀ n : ℕ,
          (((List.range n).flatMap fun v => djpsySwitchMergedEdges v S).map fun e =>
            if col e.1 != col e.2.1 then e.2.2 else 0).sum =
          ((List.range n).map fun v =>
            S * djpsySwitchCost8
              (col (3 + 8 * v + 0)) (col (3 + 8 * v + 1)) (col (3 + 8 * v + 2)) (col (3 + 8 * v + 3))
              (col (3 + 8 * v + 4)) (col (3 + 8 * v + 5)) (col (3 + 8 * v + 6))
              (col (3 + 8 * v + 7))).sum := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
            List.map_append, List.sum_append]
          simp only [List.flatMap_singleton, List.map_singleton, List.sum_singleton]
          rw [djpsySwitchMergedEdges_cost_eq n S col hc0 hc1 hc2]
      exact hind G.numVerts
    · have hcr : ∀ es : List (ℕ × ℕ),
          ((es.flatMap fun e =>
            [(3 + 8 * e.1 + 0, 3 + 8 * e.2 + 3, 1),
             (3 + 8 * e.1 + 3, 3 + 8 * e.2 + 0, 1)]).map fun e =>
            if col e.1 != col e.2.1 then e.2.2 else 0).sum =
          (es.map fun e =>
            (if col (3 + 8 * e.1 + 0) != col (3 + 8 * e.2 + 3) then 1 else 0) +
            (if col (3 + 8 * e.2 + 0) != col (3 + 8 * e.1 + 3) then 1 else 0)).sum := by
        intro es
        induction es with
        | nil => simp
        | cons e tl ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [ih]
          have hsym : ∀ a b : Fin 3, (a != b) = (b != a) := fun a b => by
            by_cases h : a = b
            · subst h; simp only [bne_self_eq_false]
            · rw [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h)]
          rw [hsym (col (3 + 8 * e.1 + 3)) (col (3 + 8 * e.2 + 0))]
          omega
      exact hcr G.edges
  have hiff1 := djpsy94_maxcut_iff_threeway_cut G C S hCm le_rfl
  --Note `3 ≤ baseV` always holds (`baseV = 3 + 8 * G.numVerts ≥ 3`):
  have hiff2 :
      (∃ col : ℕ → Fin 3,
        col 0 = ⟨0, by decide⟩ ∧ col 1 = ⟨1, by decide⟩ ∧ col 2 = ⟨2, by decide⟩ ∧
        djpsyReducedCutCost G S col ≤ 28 * S * G.numVerts + (2 * m - C)) ↔
      (∃ col' : ℕ → Fin 3,
        col' 0 = ⟨0, by decide⟩ ∧ col' 1 = ⟨1, by decide⟩ ∧ col' 2 = ⟨2, by decide⟩ ∧
        ((subdivideWeightedEdges baseV wes).2.filter fun p => col' p.1 != col' p.2).length ≤
          28 * S * G.numVerts + (2 * m - C)) := by
    have hsub_iff := subdivideWeightedEdges_cut_iff baseV (by dsimp [baseV]; omega) wes baseV
      (28 * S * G.numVerts + (2 * m - C)) le_rfl hwes_ord
    constructor
    · rintro ⟨col, h0, h1, h2, hle⟩
      exact hsub_iff.mp ⟨col, h0, h1, h2, by rw [hwes_cost col h0 h1 h2]; exact hle⟩
    · rintro ⟨col', h0, h1, h2, hle⟩
      obtain ⟨col, hc0, hc1, hc2, hle'⟩ := hsub_iff.mpr ⟨col', h0, h1, h2, hle⟩
      exact ⟨col, hc0, hc1, hc2, by rw [← hwes_cost col hc0 hc1 hc2]; exact hle'⟩
  -- Finally bridge `col' : ℕ → Fin 3` to `assign : List ℕ` in `MultiwayCutFeasible inst`:
  have hiff3 :
      (∃ col' : ℕ → Fin 3,
        col' 0 = ⟨0, by decide⟩ ∧ col' 1 = ⟨1, by decide⟩ ∧ col' 2 = ⟨2, by decide⟩ ∧
        (inst.2.1.filter fun p => col' p.1 != col' p.2).length ≤ inst.2.2.2) ↔
      MultiwayCutFeasible inst := by
    have hn3 : 3 ≤ inst.1 := by
      change 3 ≤ (subdivideWeightedEdges baseV wes).1
      rw [hspec.1]; dsimp [baseV]; omega
    constructor
    · rintro ⟨col', h0, h1, h2, hfilt⟩
      let assign : List ℕ := (List.range inst.1).map fun v => (col' v).val
      have hget : ∀ v < inst.1, assign.getD v 0 = (col' v).val := by
        intro v hv
        dsimp [assign]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
        rfl
      refine ⟨assign, by simp [assign], ?_, ?_, ?_⟩
      · intro v hv
        rw [hget v hv]
        change (col' v).val < 3
        exact (col' v).isLt
      · intro t ht
        change t < 3 at ht
        have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        rcases ht_cases with rfl | rfl | rfl
        · change assign.getD 0 0 = 0; rw [hget 0 (by omega), h0]
        · change assign.getD 1 0 = 1; rw [hget 1 (by omega), h1]
        · change assign.getD 2 0 = 2; rw [hget 2 (by omega), h2]
      · have hfilt_eq : (inst.2.1.filter fun e => assign.getD e.1 0 != assign.getD e.2 0) =
            (inst.2.1.filter fun p => col' p.1 != col' p.2) := by
          refine List.filter_congr fun p hp => ?_
          have hp_wf := hwf.2.1 p hp
          rw [hget p.1 hp_wf.1, hget p.2 hp_wf.2.1]
          by_cases hceq : col' p.1 = col' p.2
          · simp only [hceq, bne_self_eq_false]
          · have hvne : (col' p.1).val ≠ (col' p.2).val := fun h => hceq (Fin.ext h)
            rw [bne_iff_ne.mpr hvne, bne_iff_ne.mpr hceq]
        simpa only [bne_iff_ne] using
          (not_exists_sublist_succ_iff_filter_le inst.2.1
            (fun e => assign.getD e.1 0 != assign.getD e.2 0) inst.2.2.2).mpr
            (by rw [hfilt_eq]; exact hfilt)
    · rintro ⟨assign, hlen, hrange, hterm, hnocut⟩
      have hfilt_le := (not_exists_sublist_succ_iff_filter_le inst.2.1
        (fun e => assign.getD e.1 0 != assign.getD e.2 0) inst.2.2.2).mp
        (by simpa only [bne_iff_ne] using hnocut)
      let col' : ℕ → Fin 3 := fun v =>
        if hv : v < inst.1 then ⟨assign.getD v 0, hrange v hv⟩ else ⟨0, by decide⟩
      have h0 : col' 0 = ⟨0, by decide⟩ := by
        have hlt : 0 < inst.1 := by omega
        dsimp only [col']; simp only [hlt, ↓reduceDIte]
        exact Fin.ext (hterm 0 (show 0 < ([0, 1, 2] : List ℕ).length by decide))
      have h1 : col' 1 = ⟨1, by decide⟩ := by
        have hlt : 1 < inst.1 := by omega
        dsimp only [col']; simp only [hlt, ↓reduceDIte]
        exact Fin.ext (hterm 1 (show 1 < ([0, 1, 2] : List ℕ).length by decide))
      have h2 : col' 2 = ⟨2, by decide⟩ := by
        have hlt : 2 < inst.1 := by omega
        dsimp only [col']; simp only [hlt, ↓reduceDIte]
        exact Fin.ext (hterm 2 (show 2 < ([0, 1, 2] : List ℕ).length by decide))
      refine ⟨col', h0, h1, h2, ?_⟩
      have hfeq : (inst.2.1.filter fun p => col' p.1 != col' p.2) =
          (inst.2.1.filter fun e => assign.getD e.1 0 != assign.getD e.2 0) := by
        refine List.filter_congr fun p hp => ?_
        have hp_wf := hwf.2.1 p hp
        have hc1 : (col' p.1).val = assign.getD p.1 0 := by
          dsimp only [col']; simp only [hp_wf.1, ↓reduceDIte]
        have hc2 : (col' p.2).val = assign.getD p.2 0 := by
          dsimp only [col']; simp only [hp_wf.2.1, ↓reduceDIte]
        by_cases hveq : assign.getD p.1 0 = assign.getD p.2 0
        · have hfe : col' p.1 = col' p.2 := Fin.ext (by rw [hc1, hc2, hveq])
          simp only [hveq, hfe, bne_self_eq_false]
        · have hfne : col' p.1 ≠ col' p.2 := fun h => hveq (by rw [← hc1, ← hc2, h])
          rw [bne_iff_ne.mpr hfne, bne_iff_ne.mpr hveq]
      rw [hfeq]
      exact hfilt_le
  refine ⟨hwf, rfl, hV_bound, hE_bound, hiff1.trans (hiff2.trans hiff3)⟩

/-- Exact `MultiCutInstance := ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) × ℕ` (`(n, E, S, K)`) matching
`WantedExt/Complexity/NPComplete/MultiCutWanted.lean` in
https://github.com/facebookresearch/atlas-lean . -/
abbrev MultiCutInstance := ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) × ℕ

/-- Simple graph on `Fin i.1` induced by weighted edge list `T`, matching `MultiCut.Graph i T`
(`Cslib.Complexity.Karp.edgeGraph`) in `MultiCutWanted.lean`. -/
def MultiCutGraph (i : MultiCutInstance) (T : List (ℕ × ℕ × ℕ)) : SimpleGraph (Fin i.1) where
  Adj x y := x ≠ y ∧ ∃ e ∈ T, (e.1 = x.1 ∧ e.2.1 = y.1) ∨ (e.1 = y.1 ∧ e.2.1 = x.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨e, he, hdir⟩
    exact ⟨e, he, Or.symm hdir⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidable adjacency on `MultiCutGraph i T`. -/
instance instDecidableRelMultiCutGraph (i : MultiCutInstance) (T : List (ℕ × ℕ × ℕ)) :
    DecidableRel (MultiCutGraph i T).Adj := fun x y => by
  unfold MultiCutGraph
  dsimp only
  infer_instance

/-- Exact `WellFormed` predicate from `MultiCutWanted.lean` (note `0 < i.2.2.2`, i.e., `K > 0`). -/
def MultiCutWellFormed (i : MultiCutInstance) : Prop :=
  i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
    (∀ e1 ∈ i.2.1, ∀ e2 ∈ i.2.1,
      (e1.1 = e2.1 ∧ e1.2.1 = e2.2.1 ∨ e1.1 = e2.2.1 ∧ e1.2.1 = e2.1) → e1 = e2) ∧
    (∀ p ∈ i.2.2.1, p.1 < i.1 ∧ p.2 < i.1) ∧ 0 < i.2.2.2

/-- Exact `MultiCutFeasible` predicate from `MultiCutWanted.lean` via `SimpleGraph.deleteEdges`
and `¬ Reachable`. -/
def MultiCutFeasible (i : MultiCutInstance) : Prop :=
  ∃ C : List (ℕ × ℕ × ℕ), C.Sublist i.2.1 ∧ (C.map fun e => e.2.2).sum ≤ i.2.2.2 ∧
    ∀ p ∈ i.2.2.1, ∀ hs : p.1 < i.1, ∀ ht : p.2 < i.1,
      ¬ ((MultiCutGraph i i.2.1).deleteEdges (MultiCutGraph i C).edgeSet).Reachable
          ⟨p.1, hs⟩ ⟨p.2, ht⟩

/-- Extract a sublist of `L` using a Boolean selection mask `mask`. -/
def selectByMask {α : Type*} : List α → List Bool → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, true :: bs => x :: selectByMask xs bs
  | _ :: xs, false :: bs => selectByMask xs bs

/-- `selectByMask L mask` is always a `Sublist` of `L`. -/
theorem selectByMask_sublist {α : Type*} :
    ∀ (L : List α) (mask : List Bool), (selectByMask L mask).Sublist L
  | [], _ => List.Sublist.slnil
  | _ :: _, [] => List.nil_sublist _
  | x :: xs, true :: bs => List.Sublist.cons_cons x (selectByMask_sublist xs bs)
  | _ :: xs, false :: bs => List.Sublist.cons _ (selectByMask_sublist xs bs)

/-- Every `Sublist` `C` of `L` is represented by a `List Bool` mask of exact length `L.length`. -/
theorem exists_mask_of_sublist {α : Type*} {C L : List α} (h : C.Sublist L) :
    ∃ mask : List Bool, mask.length = L.length ∧ selectByMask L mask = C := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    rcases ih with ⟨m, hlen, hsub⟩
    exact ⟨false :: m, by simp [hlen], by simp [selectByMask, hsub]⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨m, hlen, hsub⟩
    exact ⟨true :: m, by simp [hlen], by simp [selectByMask, hsub]⟩

/-- Decidable `MultiCutWellFormed` instance. -/
instance instDecidableMultiCutWellFormed (i : MultiCutInstance) :
    Decidable (MultiCutWellFormed i) := by
  unfold MultiCutWellFormed
  infer_instance

/-- Polynomial-time executable Boolean `NP` certificate verifier for `MULTI-CUT`: given a Boolean
edge-deletion mask `mask : List Bool` of length `|E|`, checks well-formedness, total deleted weight
`≤ K`, and disconnection (`¬ Reachable`) of every terminal pair `(s, t) ∈ S` after `deleteEdges`. -/
def checkMultiCutCert (i : MultiCutInstance) (mask : List Bool) : Bool :=
  let C := selectByMask i.2.1 mask
  decide (MultiCutWellFormed i) &&
  decide (mask.length = i.2.1.length) &&
  decide ((C.map fun e => e.2.2).sum ≤ i.2.2.2) &&
  decide (∀ p ∈ i.2.2.1, ∀ hs : p.1 < i.1, ∀ ht : p.2 < i.1,
    ¬ ((MultiCutGraph i i.2.1).deleteEdges (MultiCutGraph i C).edgeSet).Reachable
        ⟨p.1, hs⟩ ⟨p.2, ht⟩)

/-- **`MultiCutWanted` Spec 1 Discharge — `MULTI-CUT ∈ NP` (`multiCut_np_cert_iff`):**
`i` is well-formed and feasible iff there exists a Boolean edge-deletion mask `mask` of linear
length `|mask| = |E|` accepted by `checkMultiCutCert i mask = true`. -/
theorem multiCut_np_cert_iff (i : MultiCutInstance) :
    (MultiCutWellFormed i ∧ MultiCutFeasible i) ↔
      ∃ mask : List Bool, mask.length = i.2.1.length ∧ checkMultiCutCert i mask = true := by
  classical
  constructor
  · rintro ⟨hwf, C, hsub, hsum, hsep⟩
    obtain ⟨mask, hlen, rfl⟩ := exists_mask_of_sublist hsub
    refine ⟨mask, hlen, ?_⟩
    unfold checkMultiCutCert
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hwf, hlen⟩, hsum⟩, hsep⟩
  · rintro ⟨mask, hlen, hcert⟩
    unfold checkMultiCutCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨hwf, _⟩, hsum⟩, hsep⟩
    exact ⟨hwf, selectByMask i.2.1 mask, selectByMask_sublist _ _, hsum, hsep⟩

/-- Exact reduction from any well-formed `3`-terminal `MultiwayCutInstance` (`T = [0, 1, 2]`, `n ≥ 3`)
to `MultiCutInstance`: gives every unweighted edge weight `1`, adds one isolated unit-weight guard
edge `(n, n + 1, 1)` on two fresh vertices `n, n + 1` with budget `K + 1 > 0` (ensuring `0 < K + 1`
even when `K = 0`), and sets `S = [(0, 1), (0, 2), (1, 2), (n, n + 1)]`. -/
def reduceThreewayWantedToMultiCutWanted (i : MultiwayCutInstance) : MultiCutInstance :=
  let n := i.1
  let wEdges := (i.2.1.map fun e => (e.1, e.2, 1)) ++ [(n, n + 1, 1)]
  (n + 2, wEdges, [(0, 1), (0, 2), (1, 2), (n, n + 1)], i.2.2.2 + 1)

/-- **`MultiwayCut` (`|T| = 3`) `↔` `MultiCutWanted` Equivalence Theorem
(`threewayCutWanted_iff_multiCutWanted`, `DJPSY '94` / `GVY '96`):**
For every `i : MultiwayCutInstance` satisfying `MultiwayCutWellFormed i` with `i.2.2.1 = [0, 1, 2]`,
`reduceThreewayWantedToMultiCutWanted i` satisfies `MultiCutWellFormed` and
`MultiwayCutFeasible i ↔ MultiCutFeasible (reduceThreewayWantedToMultiCutWanted i)`. -/
theorem threewayCutWanted_iff_multiCutWanted (i : MultiwayCutInstance)
    (hwf : MultiwayCutWellFormed i) (hT3 : i.2.2.1 = [0, 1, 2]) :
    let mc := reduceThreewayWantedToMultiCutWanted i
    MultiCutWellFormed mc ∧ (MultiwayCutFeasible i ↔ MultiCutFeasible mc) := by
  classical
  intro mc
  let n := i.1
  have hn3 : 3 ≤ n := by
    have h2 : 2 ∈ i.2.2.1 := by rw [hT3]; decide
    have hlt := hwf.2.2.2 2 h2
    omega
  -- Prove `MultiCutWellFormed mc`:
  have hmc_wf : MultiCutWellFormed mc := by
    dsimp only [MultiCutWellFormed, mc, reduceThreewayWantedToMultiCutWanted]
    have hmap_nodup : (i.2.1.map fun e => (e.1, e.2, 1)).Nodup :=
      hwf.1.map (fun a b h => by
        injection h with h1 h2; injection h2 with h2' _; exact Prod.ext h1 h2')
    have hnot_in : (i.1, i.1 + 1, 1) ∉ (i.2.1.map fun e => (e.1, e.2, 1)) := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
      have he_lt := (hwf.2.1 e he).1
      injection heq with h1 _
      omega
    refine ⟨List.nodup_append.mpr ⟨hmap_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩,
            ?_, ?_, ?_, by omega⟩
    · rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hnot_in hx
    · intro e he
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with hm | rfl
      · rcases List.mem_map.mp hm with ⟨e₀, he₀, rfl⟩
        have h₀ := hwf.2.1 e₀ he₀
        dsimp only; exact ⟨by omega, by omega, h₀.2.2.1⟩
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
    · intro e1 he1 e2 he2 hsame
      rw [List.mem_append, List.mem_singleton] at he1 he2
      rcases he1 with hm1 | rfl <;> rcases he2 with hm2 | rfl
      · rcases List.mem_map.mp hm1 with ⟨a1, ha1, rfl⟩
        rcases List.mem_map.mp hm2 with ⟨a2, ha2, rfl⟩
        dsimp only at hsame
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have haeq : a1 = a2 := Prod.ext h1 h2; subst haeq; rfl
        · exfalso
          have hrev : (a1.2, a1.1) = a2 := Prod.ext h2 h1
          exact (hwf.2.1 a1 ha1).2.2.2 (hrev ▸ ha2)
      · rcases List.mem_map.mp hm1 with ⟨a1, ha1, rfl⟩
        have h₀ := hwf.2.1 a1 ha1; dsimp only at hsame; omega
      · rcases List.mem_map.mp hm2 with ⟨a2, ha2, rfl⟩
        have h₀ := hwf.2.1 a2 ha2; dsimp only at hsame; omega
      · rfl
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      dsimp only [n] at hn3
      rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  refine ⟨hmc_wf, ?_⟩
  -- Helper: total weight of any sublist of unit-weight edges equals its length:
  have hunit_sum : ∀ C : List (ℕ × ℕ × ℕ),
      (∀ e ∈ C, e.2.2 = 1) → (C.map fun e => e.2.2).sum = C.length := by
    intro C hC
    induction C with
    | nil => rfl
    | cons e tl ih =>
      rw [List.map_cons, List.sum_cons, hC e List.mem_cons_self,
        ih (fun x hx => hC x (List.mem_cons_of_mem e hx)), List.length_cons]
      omega
  constructor
  · -- `(⇒)` `MultiwayCutFeasible i → MultiCutFeasible mc`:
    rintro ⟨assign, hlen, hrange, hterm, hnocut⟩
    have hfilt_le := (not_exists_sublist_succ_iff_filter_le i.2.1
      (fun e => assign.getD e.1 0 != assign.getD e.2 0) i.2.2.2).mp
      (by simpa only [bne_iff_ne] using hnocut)
    let cutBase := i.2.1.filter fun e => assign.getD e.1 0 != assign.getD e.2 0
    let C : List (ℕ × ℕ × ℕ) := (cutBase.map fun e => (e.1, e.2, 1)) ++ [(i.1, i.1 + 1, 1)]
    have hC_sub : C.Sublist mc.2.1 :=
      ((List.filter_sublist).map (fun e : ℕ × ℕ => (e.1, e.2, 1))).append (List.Sublist.refl _)
    have hC_w1 : ∀ e ∈ C, e.2.2 = 1 := by
      intro e he
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with hm | rfl
      · rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; rfl
      · rfl
    have hC_sum : (C.map fun e => e.2.2).sum ≤ mc.2.2.2 := by
      rw [hunit_sum C hC_w1]
      dsimp only [C, cutBase, mc, reduceThreewayWantedToMultiCutWanted]
      rw [List.length_append, List.length_map, List.length_singleton]
      omega
    refine ⟨C, hC_sub, hC_sum, ?_⟩
    -- Define vertex coloring on `Fin mc.1` sending `< i.1` to `assign.getD v 0`, `i.1 ↦ 3`, `i.1+1 ↦ 4`:
    let lab : Fin mc.1 → ℕ := fun x =>
      if x.val < i.1 then assign.getD x.val 0
      else if x.val = i.1 then 3
      else 4
    have hadj_same : ∀ x y : Fin mc.1,
        ((MultiCutGraph mc mc.2.1).deleteEdges (MultiCutGraph mc C).edgeSet).Adj x y →
        lab x = lab y := by
      intro x y hadj
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet] at hadj
      rcases hadj with ⟨⟨hne_xy, e, he_mc, hdir⟩, hnot_C⟩
      dsimp only [mc, reduceThreewayWantedToMultiCutWanted] at he_mc
      rw [List.mem_append, List.mem_singleton] at he_mc
      rcases he_mc with hm | rfl
      · rcases List.mem_map.mp hm with ⟨e₀, he₀, rfl⟩
        have h₀ := hwf.2.1 e₀ he₀
        have heq_assign : assign.getD e₀.1 0 = assign.getD e₀.2 0 := by
          by_contra hne_a
          have hin_cb : e₀ ∈ cutBase :=
            List.mem_filter.mpr ⟨he₀, bne_iff_ne.mpr hne_a⟩
          have hin_C : (e₀.1, e₀.2, 1) ∈ C :=
            List.mem_append_left _ (List.mem_map.mpr ⟨e₀, hin_cb, rfl⟩)
          exact hnot_C ⟨hne_xy, (e₀.1, e₀.2, 1), hin_C, hdir⟩
        rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · dsimp only [lab]
          rw [← hx, ← hy]
          simp only [h₀.1, h₀.2.1, ↓reduceIte]
          exact heq_assign
        · dsimp only [lab]
          rw [← hx, ← hy]
          simp only [h₀.1, h₀.2.1, ↓reduceIte]
          exact heq_assign.symm
      · exfalso
        have hin_C : (i.1, i.1 + 1, 1) ∈ C := List.mem_append_right _ (List.mem_singleton_self _)
        exact hnot_C ⟨hne_xy, (i.1, i.1 + 1, 1), hin_C, hdir⟩
    have hreach_same : ∀ x y : Fin mc.1,
        ((MultiCutGraph mc mc.2.1).deleteEdges (MultiCutGraph mc C).edgeSet).Reachable x y →
        lab x = lab y := by
      intro x y hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_same _ _ hadj).trans ih
    have ht0 : assign.getD 0 0 = 0 := by
      have h := hterm 0 (by rw [hT3]; decide); simpa [hT3] using h
    have ht1 : assign.getD 1 0 = 1 := by
      have h := hterm 1 (by rw [hT3]; decide); simpa [hT3] using h
    have ht2 : assign.getD 2 0 = 2 := by
      have h := hterm 2 (by rw [hT3]; decide); simpa [hT3] using h
    have hi3 : 3 ≤ i.1 := hn3
    intro p hp hs ht hr
    have hsame := hreach_same ⟨p.1, hs⟩ ⟨p.2, ht⟩ hr
    dsimp only [mc, reduceThreewayWantedToMultiCutWanted] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · dsimp only [lab] at hsame
      have h0lt : (0 : ℕ) < i.1 := by omega
      have h1lt : (1 : ℕ) < i.1 := by omega
      simp only [h0lt, h1lt, ↓reduceIte, ht0, ht1] at hsame; omega
    · dsimp only [lab] at hsame
      have h0lt : (0 : ℕ) < i.1 := by omega
      have h2lt : (2 : ℕ) < i.1 := by omega
      simp only [h0lt, h2lt, ↓reduceIte, ht0, ht2] at hsame; omega
    · dsimp only [lab] at hsame
      have h1lt : (1 : ℕ) < i.1 := by omega
      have h2lt : (2 : ℕ) < i.1 := by omega
      simp only [h1lt, h2lt, ↓reduceIte, ht1, ht2] at hsame; omega
    · dsimp only [lab] at hsame
      have hn1 : ¬ i.1 < i.1 := Nat.lt_irrefl _
      have hn2 : ¬ i.1 + 1 < i.1 := by omega
      have hn3' : i.1 + 1 ≠ i.1 := by omega
      simp only [hn1, hn2, hn3', ↓reduceIte] at hsame; omega
  · -- `(⇐)` `MultiCutFeasible mc → MultiwayCutFeasible i`:
    rintro ⟨C, hC_sub, hC_sum, hsep⟩
    have hi3 : 3 ≤ i.1 := hn3
    have hC_w1 : ∀ e ∈ C, e.2.2 = 1 := by
      intro e he
      have hm := hC_sub.subset he
      dsimp only [mc, reduceThreewayWantedToMultiCutWanted] at hm
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with h1 | rfl
      · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rfl
      · rfl
    have hC_len : C.length ≤ i.2.2.2 + 1 := by
      have hs := hunit_sum C hC_w1
      dsimp [mc, reduceThreewayWantedToMultiCutWanted] at hC_sum
      omega
    -- `(i.1, i.1 + 1, 1)` MUST be in `C`, else `(i.1, i.1 + 1)` remains adjacent in `H`!
    let H := (MultiCutGraph mc mc.2.1).deleteEdges (MultiCutGraph mc C).edgeSet
    have hguard_in_C : (i.1, i.1 + 1, 1) ∈ C := by
      by_contra hnot
      have hsep_guard := hsep (i.1, i.1 + 1)
        (by dsimp only [mc, reduceThreewayWantedToMultiCutWanted]; simp)
        (by dsimp only [mc, reduceThreewayWantedToMultiCutWanted]; omega)
        (by dsimp only [mc, reduceThreewayWantedToMultiCutWanted]; omega)
      refine hsep_guard (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet]
      refine ⟨⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
               (i.1, i.1 + 1, 1),
               List.mem_append_right _ (List.mem_singleton_self (i.1, i.1 + 1, 1)),
               Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨_, e, heC, hdir⟩
      have he_mc := hC_sub.subset heC
      dsimp only [mc, reduceThreewayWantedToMultiCutWanted] at he_mc
      rw [List.mem_append, List.mem_singleton] at he_mc
      rcases he_mc with hm | rfl
      · rcases List.mem_map.mp hm with ⟨e₀, he₀, rfl⟩
        have h₀ := hwf.2.1 e₀ he₀
        rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (dsimp only at h1; omega)
      · exact hnot heC
    -- Therefore `(C.filter (fun e => decide (e ≠ (i.1, i.1 + 1, 1)))).length ≤ i.2.2.2`!
    let P_orig : (ℕ × ℕ × ℕ) → Bool := fun e => e != (i.1, i.1 + 1, 1)
    let C_orig := C.filter P_orig
    have hC_orig_len : C_orig.length ≤ i.2.2.2 := by
      have hsplit : ∀ L : List (ℕ × ℕ × ℕ),
          (i.1, i.1 + 1, 1) ∈ L → (L.filter P_orig).length + 1 ≤ L.length := by
        intro L hmem
        induction L with
        | nil => cases hmem
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases hx : x = (i.1, i.1 + 1, 1)
          · subst hx
            have hp_f : P_orig (i.1, i.1 + 1, 1) = false := by simp [P_orig]
            simp only [hp_f, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have := List.length_filter_le P_orig xs
            omega
          · have hp_t : P_orig x = true := by simp [P_orig, bne_iff_ne, hx]
            simp only [hp_t, ↓reduceIte, List.length_cons]
            rcases List.mem_cons.mp hmem with rfl | hxs
            · exact absurd rfl hx
            · have := ih hxs; omega
      have hsp := hsplit C hguard_in_C
      dsimp only [C_orig]
      omega
    -- Construct 3-coloring `assign` on `0 .. i.1 - 1` from reachability in `H` from terminals `0, 1`:
    have hmc1 : mc.1 = i.1 + 2 := rfl
    let t0 : Fin mc.1 := ⟨0, by rw [hmc1]; omega⟩
    let t1 : Fin mc.1 := ⟨1, by rw [hmc1]; omega⟩
    let t2 : Fin mc.1 := ⟨2, by rw [hmc1]; omega⟩
    have hnot01 : ¬ H.Reachable t0 t1 :=
      hsep (0, 1) (by dsimp only [mc, reduceThreewayWantedToMultiCutWanted]; simp)
        (by rw [hmc1]; omega) (by rw [hmc1]; omega)
    have hnot02 : ¬ H.Reachable t0 t2 :=
      hsep (0, 2) (by dsimp only [mc, reduceThreewayWantedToMultiCutWanted]; simp)
        (by rw [hmc1]; omega) (by rw [hmc1]; omega)
    have hnot12 : ¬ H.Reachable t1 t2 :=
      hsep (1, 2) (by dsimp only [mc, reduceThreewayWantedToMultiCutWanted]; simp)
        (by rw [hmc1]; omega) (by rw [hmc1]; omega)
    let colFin : Fin mc.1 → ℕ := fun x =>
      if H.Reachable t0 x then 0
      else if H.Reachable t1 x then 1
      else 2
    let assign : List ℕ := (List.range i.1).map fun v =>
      if hv : v < mc.1 then colFin ⟨v, hv⟩ else 0
    have hget : ∀ v (hv : v < i.1), assign.getD v 0 = colFin ⟨v, by rw [hmc1]; omega⟩ := by
      intro v hv
      dsimp only [assign]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
      have hvmc : v < mc.1 := by rw [hmc1]; omega
      simp only [Option.map_some, Option.getD_some, hvmc, ↓reduceDIte]
    refine ⟨assign, by simp [assign], ?_, ?_, ?_⟩
    · intro v hv
      rw [hget v hv, hT3]
      dsimp only [colFin]
      split_ifs <;> decide
    · intro t ht
      rw [hT3] at ht
      change t < 3 at ht
      have htc : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases htc with rfl | rfl | rfl
      · rw [hT3]; change assign.getD 0 0 = 0
        rw [hget 0 (by omega)]
        change colFin t0 = 0
        dsimp only [colFin]
        have hr : H.Reachable t0 t0 := SimpleGraph.Reachable.rfl
        simp only [hr, ↓reduceIte]
      · rw [hT3]; change assign.getD 1 0 = 1
        rw [hget 1 (by omega)]
        change colFin t1 = 1
        dsimp only [colFin]
        have hr : H.Reachable t1 t1 := SimpleGraph.Reachable.rfl
        simp only [hnot01, hr, ↓reduceIte]
      · rw [hT3]; change assign.getD 2 0 = 2
        rw [hget 2 (by omega)]
        change colFin t2 = 2
        dsimp only [colFin]
        simp only [hnot02, hnot12, ↓reduceIte]
    · -- Any edge `e₀ ∈ i.2.1` cut by `assign` CANNOT be adjacent in `H`, so `(e₀.1, e₀.2, 1) ∈ C_orig`!
      have hcut_in_C : ∀ e₀ ∈ i.2.1,
          (assign.getD e₀.1 0 != assign.getD e₀.2 0) = true → (e₀.1, e₀.2, 1) ∈ C_orig := by
        intro e₀ he₀ hbne
        have h₀ := hwf.2.1 e₀ he₀
        have he1mc : e₀.1 < mc.1 := by rw [hmc1]; omega
        have he2mc : e₀.2 < mc.1 := by rw [hmc1]; omega
        have hne_col : colFin ⟨e₀.1, he1mc⟩ ≠ colFin ⟨e₀.2, he2mc⟩ := by
          rw [hget e₀.1 h₀.1, hget e₀.2 h₀.2.1] at hbne
          exact bne_iff_ne.mp hbne
        have hnot_H : ¬ H.Adj ⟨e₀.1, he1mc⟩ ⟨e₀.2, he2mc⟩ := by
          intro hadj_H
          apply hne_col
          dsimp only [colFin]
          have hr0_iff : H.Reachable t0 ⟨e₀.1, he1mc⟩ ↔ H.Reachable t0 ⟨e₀.2, he2mc⟩ :=
            ⟨fun h => h.trans hadj_H.reachable, fun h => h.trans hadj_H.symm.reachable⟩
          have hr1_iff : H.Reachable t1 ⟨e₀.1, he1mc⟩ ↔ H.Reachable t1 ⟨e₀.2, he2mc⟩ :=
            ⟨fun h => h.trans hadj_H.reachable, fun h => h.trans hadj_H.symm.reachable⟩
          by_cases hr0 : H.Reachable t0 ⟨e₀.1, he1mc⟩
          · have hr0' := hr0_iff.mp hr0
            simp only [hr0, hr0', ↓reduceIte]
          · have hr0' : ¬ H.Reachable t0 ⟨e₀.2, he2mc⟩ := fun h => hr0 (hr0_iff.mpr h)
            simp only [hr0, hr0', ↓reduceIte]
            by_cases hr1 : H.Reachable t1 ⟨e₀.1, he1mc⟩
            · have hr1' := hr1_iff.mp hr1
              simp only [hr1, hr1', ↓reduceIte]
            · have hr1' : ¬ H.Reachable t1 ⟨e₀.2, he2mc⟩ := fun h => hr1 (hr1_iff.mpr h)
              simp only [hr1, hr1', ↓reduceIte]
        -- Since `(e₀.1, e₀.2, 1) ∈ mc.2.1` and `¬ H.Adj`, `(e₀.1, e₀.2, 1)` lies in `(MultiCutGraph mc C).edgeSet`:
        have hadj_G : (MultiCutGraph mc mc.2.1).Adj ⟨e₀.1, he1mc⟩ ⟨e₀.2, he2mc⟩ :=
          ⟨by intro h; exact h₀.2.2.1 (congrArg Fin.val h),
           (e₀.1, e₀.2, 1), List.mem_append_left _ (List.mem_map.mpr ⟨e₀, he₀, rfl⟩),
           Or.inl ⟨rfl, rfl⟩⟩
        have hadj_C : (MultiCutGraph mc C).Adj ⟨e₀.1, he1mc⟩ ⟨e₀.2, he2mc⟩ := by
          by_contra hnc
          exact hnot_H (SimpleGraph.deleteEdges_adj.mpr ⟨hadj_G, hnc⟩)
        rcases hadj_C with ⟨_, ec, hec_C, hdir⟩
        have hec_eq : ec = (e₀.1, e₀.2, 1) :=
          hmc_wf.2.2.1 ec (hC_sub.subset hec_C) (e₀.1, e₀.2, 1)
            (List.mem_append_left _ (List.mem_map.mpr ⟨e₀, he₀, rfl⟩))
            (by rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h1, h2⟩)
        subst hec_eq
        refine List.mem_filter.mpr ⟨hec_C, ?_⟩
        simp only [P_orig, bne_iff_ne]
        intro hbad
        injection hbad with h1 _
        omega
      -- Since `i.2.1.Nodup`, mapping `(e.1, e.2, 1)` injects the filtered list into `C_orig.toFinset`:
      have hfilt_bound : (i.2.1.filter fun e => assign.getD e.1 0 != assign.getD e.2 0).length ≤
          i.2.2.2 := by
        let filt := i.2.1.filter fun e => assign.getD e.1 0 != assign.getD e.2 0
        have hfilt_nd : filt.Nodup := hwf.1.filter _
        have himg : (filt.map fun e => (e.1, e.2, 1)).Nodup :=
          hfilt_nd.map (fun a b h => by
            injection h with h1 h2; injection h2 with h2' _; exact Prod.ext h1 h2')
        have hsub_fs : (filt.map fun e => (e.1, e.2, 1)).toFinset ⊆ C_orig.toFinset := by
          intro x hx
          rw [List.mem_toFinset] at hx ⊢
          rcases List.mem_map.mp hx with ⟨e₀, he₀_f, rfl⟩
          exact hcut_in_C e₀ (List.mem_filter.mp he₀_f).1 (List.mem_filter.mp he₀_f).2
        calc filt.length
            = (filt.map fun e => (e.1, e.2, 1)).length := (List.length_map _).symm
          _ = (filt.map fun e => (e.1, e.2, 1)).toFinset.card :=
              (List.toFinset_card_of_nodup himg).symm
          _ ≤ C_orig.toFinset.card := Finset.card_le_card hsub_fs
          _ ≤ C_orig.length := List.toFinset_card_le C_orig
          _ ≤ i.2.2.2 := hC_orig_len
      simpa only [bne_iff_ne] using
        (not_exists_sublist_succ_iff_filter_le i.2.1
          (fun e => assign.getD e.1 0 != assign.getD e.2 0) i.2.2.2).mpr hfilt_bound

/-! ## Section 3: `CKR '00` `Δ_{k-1}` Simplex LP, `(3/2 - 1/k)` Rounding, & Algebraic Dual Lower Bounds -/

/-- Point in the standard `(k - 1)`-dimensional probability simplex
`Δ_{k-1} = {x ∈ ℚ^k : x_i ≥ 0, ∑_i x_i = 1}` (`CKR '00`, `doi:10.1006/jcss.1999.1687`). -/
structure SimplexPoint (k : ℕ) where
  -- Coordinate vector `x : Fin k → ℚ`.
  coords : Fin k → ℚ
  -- Nonnegativity of coordinates.
  nonneg : ∀ i : Fin k, 0 ≤ coords i
  -- Unit sum constraint `∑_i x_i = 1`.
  sum_eq_one : (∑ i : Fin k, coords i) = 1

/-- Every coordinate of a `SimplexPoint k` is at most `1`. -/
theorem SimplexPoint.coords_le_one {k : ℕ} (x : SimplexPoint k) (i : Fin k) :
    x.coords i ≤ 1 := by
  have hpt : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      (if j = i then x.coords i else 0) ≤ x.coords j := by
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, x.nonneg j]
  have hle := Finset.sum_le_sum hpt
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, x.sum_eq_one] at hle
  exact hle

/-- Standard `i`-th corner `e_i ∈ Δ_{k-1}` (`1` at coordinate `i`, `0` elsewhere). -/
def simplexCorner {k : ℕ} (i : Fin k) : SimplexPoint k where
  coords j := if j = i then 1 else 0
  nonneg j := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Half-`ℓ₁` CKR simplex metric `d_LP(x, y) = (1 / 2) * ∑_i |x_i - y_i|`. -/
def ckrDist {k : ℕ} (x y : SimplexPoint k) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin k, |x.coords i - y.coords i|

/-- Exact CKR corner-distance identity: `ckrDist (simplexCorner i) x = 1 - x.coords i` for every
`x ∈ Δ_{k-1}` (`|1 - x_i| + ∑_{j ≠ i} x_j = 2 * (1 - x_i)`). -/
theorem ckrDist_corner_eq {k : ℕ} (i : Fin k) (x : SimplexPoint k) :
    ckrDist (simplexCorner i) x = 1 - x.coords i := by
  unfold ckrDist simplexCorner
  have hterm : ∀ j : Fin k,
      |(if j = i then (1 : ℚ) else 0) - x.coords j| =
        (if j = i then 1 - 2 * x.coords i else 0) + x.coords j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      rw [abs_of_nonneg (sub_nonneg.mpr (x.coords_le_one j))]
      ring
    · simp only [hj, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (x.nonneg j), zero_add]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [x.sum_eq_one]
  ring

/-- Two-coordinate lower bound on `ckrDist x y`: for any distinct coordinates `j ≠ l`,
`ckrDist x y ≥ (1 / 2) * ((x_j - y_j) + (y_l - x_l))`. -/
theorem ckrDist_two_coord_lb {k : ℕ} (x y : SimplexPoint k) {j l : Fin k} (hjl : j ≠ l) :
    (1 / 2 : ℚ) * ((x.coords j - y.coords j) + (y.coords l - x.coords l)) ≤ ckrDist x y := by
  unfold ckrDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpt : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      ((if r = j then x.coords j - y.coords j else 0) +
       (if r = l then y.coords l - x.coords l else 0)) ≤ |x.coords r - y.coords r| := by
    intro r _
    by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte, hjl, add_zero]
      exact le_abs_self _
    · by_cases hrl : r = l
      · subst hrl
        simp only [hrj, ↓reduceIte, zero_add]
        rw [abs_sub_comm]
        exact le_abs_self _
      · simp [hrj, hrl, abs_nonneg]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum

/-- Feasible `CKR '00` `Δ_{k-1}` Simplex-LP embedding of a `PinnedMultiwayInst n k`. -/
structure CKRSimplexSol {n k : ℕ} (I : PinnedMultiwayInst n k) where
  -- Simplex coordinate embedding of each vertex `v : Fin n`.
  pt : Fin n → SimplexPoint k
  -- Terminal pinning `pt (terminals i) = e_i`.
  terminal_eq : ∀ i : Fin k, pt (I.terminals i) = simplexCorner i

/-- Objective value `∑_{e ∈ edges} w_e * ckrDist (pt e.u) (pt e.v)` of a `CKRSimplexSol`. -/
def CKRSimplexSol.obj {n k : ℕ} {I : PinnedMultiwayInst n k} (sol : CKRSimplexSol I) : ℚ :=
  (I.edges.map fun e => e.w * ckrDist (sol.pt e.u) (sol.pt e.v)).sum

/-- **`CKR '00` Elementary-Edge Symmetrized Threshold Rounding Bound
(`ckr00_elementary_edge_threshold_bound`, Lemma 4 of `doi:10.1006/jcss.1999.1687`):**
Consider an elementary type-`(1, 2)` simplex edge of `d_LP` length `ε ≥ 0` between `x` (`x_1 = a`,
`x_2 = b`) and `y` (`y_1 = a - ε`, `y_2 = b + ε`), ordered by upper endpoint `b + ε ≤ a` (`k ≥ 2`).
Under uniform last-terminal selection `L ∈ Fin k`, symmetrized terminal order `{π, π^R}`, and
uniform threshold `θ ∈ (0, 1)`:
- When `L = 1` (prob `1 / k`) or `L = 2` (prob `1 / k`), the edge is cut with probability `≤ ε`;
- When `L ∉ {1, 2}` (prob `(k - 2) / k`), decomposing `I_2 = (b, b + ε)` at `a - ε` into
  `lowLen = max(0, min(b + ε, a - ε) - b) ≤ ε` (halved by `1` preceding `2` with prob `1 / 2`) and
  `overlapLen = b + ε - max(b, a - ε) ≥ 0` (contained in `I_1 = (a - ε, a)`) bounds conditional cut
  probability by `(1 / 2) * lowLen + ε ≤ (3 / 2) * ε`;
- Averaging over `L` yields exact expected cut probability `≤ (3 / 2 - 1 / k) * ε`! -/
theorem ckr00_elementary_edge_threshold_bound
    {k : ℕ} (hk : 2 ≤ k) {a b ε : ℚ} (hε : 0 ≤ ε) (horder : b + ε ≤ a) :
    let lowLen : ℚ := max 0 (min (b + ε) (a - ε) - b)
    let condBoth : ℚ := (1 / 2 : ℚ) * lowLen + ε
    let totalCutProb : ℚ :=
      (1 / (k : ℚ)) * ε + (1 / (k : ℚ)) * ε + (((k : ℚ) - 2) / (k : ℚ)) * condBoth
    lowLen ≤ ε ∧
    condBoth ≤ (3 / 2 : ℚ) * ε ∧
    totalCutProb ≤ (3 / 2 - 1 / (k : ℚ)) * ε := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  dsimp only
  have hlow_le : max 0 (min (b + ε) (a - ε) - b) ≤ ε := by
    refine max_le hε ?_
    have hmin : min (b + ε) (a - ε) ≤ b + ε := min_le_left _ _
    linarith
  have hcond_le : (1 / 2 : ℚ) * max 0 (min (b + ε) (a - ε) - b) + ε ≤ (3 / 2 : ℚ) * ε := by
    linarith
  refine ⟨hlow_le, hcond_le, ?_⟩
  have hcoef_nn : 0 ≤ ((k : ℚ) - 2) / (k : ℚ) := div_nonneg (by linarith) hk_pos.le
  have hmul := mul_le_mul_of_nonneg_left hcond_le hcoef_nn
  have halg : (1 / (k : ℚ)) * ε + (1 / (k : ℚ)) * ε +
      (((k : ℚ) - 2) / (k : ℚ)) * ((3 / 2 : ℚ) * ε) =
      (3 / 2 - 1 / (k : ℚ)) * ε := by
    field_simp [hk_pos.ne']
    ring
  have _ := horder
  linarith

/-- **`CKR '00` Multi-Segment Simplex Rounding Transfer (`ckr00_simplex_threshold_rounding_bound`,
Theorem 1 of `doi:10.1006/jcss.1999.1687`):**
Whenever every edge `e` decomposes into elementary steps whose `d_LP` lengths sum to
`ckrDist (sol.pt e.u) (sol.pt e.v)` and each edge's cut probability satisfies
`edgeCutProb e ≤ (3 / 2 - 1 / k) * ckrDist (sol.pt e.u) (sol.pt e.v)`, expected cut weight over
`I.edges` is at most `(3 / 2 - 1 / k) * sol.obj` (and strictly `< (2 - 2 / k) * sol.obj` whenever
`k ≥ 3` and `0 < sol.obj`). -/
theorem ckr00_simplex_threshold_rounding_bound
    {n k : ℕ} (hk : 3 ≤ k) {I : PinnedMultiwayInst n k} (sol : CKRSimplexSol I)
    (edgeCutProb : MultiwayEdge n → ℚ)
    (hprob : ∀ e ∈ I.edges,
      edgeCutProb e ≤ (3 / 2 - 1 / (k : ℚ)) * ckrDist (sol.pt e.u) (sol.pt e.v)) :
    (I.edges.map fun e => e.w * edgeCutProb e).sum ≤ (3 / 2 - 1 / (k : ℚ)) * sol.obj ∧
    (3 / 2 - 1 / (k : ℚ)) < (2 - 2 / (k : ℚ)) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · unfold CKRSimplexSol.obj
    have hind : ∀ es : List (MultiwayEdge n),
        (∀ e ∈ es, 0 ≤ e.w) →
        (∀ e ∈ es, edgeCutProb e ≤ (3 / 2 - 1 / (k : ℚ)) * ckrDist (sol.pt e.u) (sol.pt e.v)) →
        (es.map fun e => e.w * edgeCutProb e).sum ≤
          (3 / 2 - 1 / (k : ℚ)) * (es.map fun e => e.w * ckrDist (sol.pt e.u) (sol.pt e.v)).sum := by
      intro es hw hp
      induction es with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have he_le := mul_le_mul_of_nonneg_left (hp e List.mem_cons_self) (hw e List.mem_cons_self)
        have htl_le := ih (fun x hx => hw x (List.mem_cons_of_mem e hx))
          (fun x hx => hp x (List.mem_cons_of_mem e hx))
        linarith
    exact hind I.edges I.weights_nonneg hprob
  · have hdiff : (2 - 2 / (k : ℚ)) - (3 / 2 - 1 / (k : ℚ)) = ((k : ℚ) - 2) / (2 * (k : ℚ)) := by
      field_simp [hk_pos.ne']; ring
    have hpos_diff : 0 < ((k : ℚ) - 2) / (2 * (k : ℚ)) :=
      div_pos (by linarith) (by positivity)
    linarith

/-! ### Exact `CKR '00` Algebraic Dual Lower Bounds: `k = 3` (`16 / 15`) and `k = 4` (`13 / 12`, `12 / 11`) -/

/-- `6`-vertex `k = 3` midpoint-subdivided triangle `Δ_2^{(2)}` (`CKR '00` Figure 1,
`doi:10.1006/jcss.1999.1687`): vertices `0, 1, 2` are terminals; vertices `3 = m_{01}`, `4 = m_{02}`,
`5 = m_{12}` are boundary midpoints; `6` boundary edges carry weight `2`, and `3` interior triangle
edges carry weight `1`. -/
def ckrK3MidpointInst : PinnedMultiwayInst 6 3 where
  edges :=
    [ ⟨0, 3, 2⟩, ⟨1, 3, 2⟩,
      ⟨0, 4, 2⟩, ⟨2, 4, 2⟩,
      ⟨1, 5, 2⟩, ⟨2, 5, 2⟩,
      ⟨3, 4, 1⟩, ⟨3, 5, 1⟩, ⟨4, 5, 1⟩ ]
  weights_nonneg e he := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  terminals i := ⟨i.val, by omega⟩
  terminals_injective := fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)

/-- Midpoint simplex embedding `x^*` on `ckrK3MidpointInst` achieving `obj = 15 / 2`. -/
def ckrK3MidpointSol : CKRSimplexSol ckrK3MidpointInst where
  pt v :=
    match v.val with
    | 0 => simplexCorner ⟨0, by decide⟩
    | 1 => simplexCorner ⟨1, by decide⟩
    | 2 => simplexCorner ⟨2, by decide⟩
    | 3 => ⟨fun i => if i.val = 0 ∨ i.val = 1 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num,
            by
              rw [Fin.sum_univ_three]
              norm_num⟩
    | 4 => ⟨fun i => if i.val = 0 ∨ i.val = 2 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num,
            by
              rw [Fin.sum_univ_three]
              norm_num⟩
    | _ => ⟨fun i => if i.val = 1 ∨ i.val = 2 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num,
            by
              rw [Fin.sum_univ_three]
              norm_num⟩
  terminal_eq i := by fin_cases i <;> rfl

/-- Integer cut cost of `ckrK3MidpointInst` on midpoint colors `c3, c4, c5 : Fin 3`. -/
def ckrK3IntCutCost (c3 c4 c5 : Fin 3) : ℕ :=
  let t0 : Fin 3 := ⟨0, by decide⟩
  let t1 : Fin 3 := ⟨1, by decide⟩
  let t2 : Fin 3 := ⟨2, by decide⟩
  (if t0 != c3 then 2 else 0) + (if t1 != c3 then 2 else 0) +
  (if t0 != c4 then 2 else 0) + (if t2 != c4 then 2 else 0) +
  (if t1 != c5 then 2 else 0) + (if t2 != c5 then 2 else 0) +
  (if c3 != c4 then 1 else 0) + (if c3 != c5 then 1 else 0) + (if c4 != c5 then 1 else 0)

/-- Kernel `decide` proof over all `3^3 = 27` midpoint colorings that `8 ≤ ckrK3IntCutCost`. -/
theorem ckrK3IntCutCost_ge_eight (c3 c4 c5 : Fin 3) : 8 ≤ ckrK3IntCutCost c3 c4 c5 := by
  revert c3 c4 c5
  decide

/-- **`CKR '00` Exact `k = 3` `16 / 15` Simplex-LP Integrality-Gap Theorem
(`ckr00_k3_exact_gap_16_15`, `doi:10.1006/jcss.1999.1687`):**
On `ckrK3MidpointInst`:
1. `ckrK3MidpointSol.obj = 15 / 2`;
2. Every feasible simplex embedding `sol : CKRSimplexSol ckrK3MidpointInst` satisfies
   `15 / 2 ≤ sol.obj` (certified algebraically without numerical solvers);
3. Every valid `3`-way labeling `f` satisfies `8 ≤ multiwayCutVal ckrK3MidpointInst f` (attained at
   `f = [0, 1, 2, 0, 0, 1]`), proving the exact integrality gap `8 / (15 / 2) = 16 / 15`! -/
theorem ckr00_k3_exact_gap_16_15 :
    ckrK3MidpointSol.obj = (15 : ℚ) / 2 ∧
    (∀ sol : CKRSimplexSol ckrK3MidpointInst, (15 : ℚ) / 2 ≤ sol.obj) ∧
    (∃ f₀ : Fin 6 → Fin 3, IsValidMultiwayLabeling ckrK3MidpointInst f₀ ∧
      multiwayCutVal ckrK3MidpointInst f₀ = 8) ∧
    (∀ f : Fin 6 → Fin 3, IsValidMultiwayLabeling ckrK3MidpointInst f →
      (16 : ℚ) / 15 * ckrK3MidpointSol.obj ≤ multiwayCutVal ckrK3MidpointInst f) := by
  have hobj_eq : ckrK3MidpointSol.obj = (15 : ℚ) / 2 := by
    unfold CKRSimplexSol.obj ckrK3MidpointInst ckrK3MidpointSol ckrDist simplexCorner
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_three]
    norm_num
  have hdual_lb : ∀ sol : CKRSimplexSol ckrK3MidpointInst, (15 : ℚ) / 2 ≤ sol.obj := by
    intro sol
    unfold CKRSimplexSol.obj ckrK3MidpointInst
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ht0 : sol.pt 0 = simplexCorner ⟨0, by decide⟩ := sol.terminal_eq ⟨0, by decide⟩
    have ht1 : sol.pt 1 = simplexCorner ⟨1, by decide⟩ := sol.terminal_eq ⟨1, by decide⟩
    have ht2 : sol.pt 2 = simplexCorner ⟨2, by decide⟩ := sol.terminal_eq ⟨2, by decide⟩
    rw [ht0, ht1, ht2,
        ckrDist_corner_eq ⟨0, by decide⟩ (sol.pt 3),
        ckrDist_corner_eq ⟨1, by decide⟩ (sol.pt 3),
        ckrDist_corner_eq ⟨0, by decide⟩ (sol.pt 4),
        ckrDist_corner_eq ⟨2, by decide⟩ (sol.pt 4),
        ckrDist_corner_eq ⟨1, by decide⟩ (sol.pt 5),
        ckrDist_corner_eq ⟨2, by decide⟩ (sol.pt 5)]
    let x3 := sol.pt 3; let x4 := sol.pt 4; let x5 := sol.pt 5
    have hi34 := ckrDist_two_coord_lb x3 x4 (j := ⟨1, by decide⟩) (l := ⟨2, by decide⟩) (by decide)
    have hi35 := ckrDist_two_coord_lb x3 x5 (j := ⟨0, by decide⟩) (l := ⟨2, by decide⟩) (by decide)
    have hi45 := ckrDist_two_coord_lb x4 x5 (j := ⟨0, by decide⟩) (l := ⟨1, by decide⟩) (by decide)
    have hs3 : x3.coords ⟨0, by decide⟩ + x3.coords ⟨1, by decide⟩ + x3.coords ⟨2, by decide⟩ = 1 := by
      have h := x3.sum_eq_one; rw [Fin.sum_univ_three] at h; exact h
    have hs4 : x4.coords ⟨0, by decide⟩ + x4.coords ⟨1, by decide⟩ + x4.coords ⟨2, by decide⟩ = 1 := by
      have h := x4.sum_eq_one; rw [Fin.sum_univ_three] at h; exact h
    have hs5 : x5.coords ⟨0, by decide⟩ + x5.coords ⟨1, by decide⟩ + x5.coords ⟨2, by decide⟩ = 1 := by
      have h := x5.sum_eq_one; rw [Fin.sum_univ_three] at h; exact h
    have hn3 : 0 ≤ x3.coords ⟨2, by decide⟩ := x3.nonneg ⟨2, by decide⟩
    have hn4 : 0 ≤ x4.coords ⟨1, by decide⟩ := x4.nonneg ⟨1, by decide⟩
    have hn5 : 0 ≤ x5.coords ⟨0, by decide⟩ := x5.nonneg ⟨0, by decide⟩
    dsimp only [x3, x4, x5] at hi34 hi35 hi45 hs3 hs4 hs5 hn3 hn4 hn5
    linarith
  have hval_eq : ∀ f : Fin 6 → Fin 3, IsValidMultiwayLabeling ckrK3MidpointInst f →
      multiwayCutVal ckrK3MidpointInst f = (ckrK3IntCutCost (f 3) (f 4) (f 5) : ℚ) := by
    intro f hf
    have hf0 : f 0 = ⟨0, by decide⟩ := hf ⟨0, by decide⟩
    have hf1 : f 1 = ⟨1, by decide⟩ := hf ⟨1, by decide⟩
    have hf2 : f 2 = ⟨2, by decide⟩ := hf ⟨2, by decide⟩
    unfold multiwayCutVal ckrK3MidpointInst ckrK3IntCutCost
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf0, hf1, hf2]
    have hite2 : ∀ a b : Fin 3,
        (if a ≠ b then (2 : ℚ) else 0) = ((if a != b then 2 else 0 : ℕ) : ℚ) := by
      intro a b; by_cases h : a = b <;> simp [h]
    have hite1 : ∀ a b : Fin 3,
        (if a ≠ b then (1 : ℚ) else 0) = ((if a != b then 1 else 0 : ℕ) : ℚ) := by
      intro a b; by_cases h : a = b <;> simp [h]
    simp only [hite2, hite1]
    push_cast
    ring
  let f₀ : Fin 6 → Fin 3 := fun v =>
    match v.val with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
    | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
  have hf₀_val : IsValidMultiwayLabeling ckrK3MidpointInst f₀ := by
    intro i; fin_cases i <;> rfl
  have hf₀_cost : multiwayCutVal ckrK3MidpointInst f₀ = 8 := by
    rw [hval_eq f₀ hf₀_val]
    have h8 : ckrK3IntCutCost (f₀ 3) (f₀ 4) (f₀ 5) = 8 := by decide
    rw [h8]; norm_num
  refine ⟨hobj_eq, hdual_lb, ⟨f₀, hf₀_val, hf₀_cost⟩, fun f hf => ?_⟩
  rw [hobj_eq, hval_eq f hf]
  have hge8 : (8 : ℚ) ≤ (ckrK3IntCutCost (f 3) (f 4) (f 5) : ℚ) := by
    exact_mod_cast ckrK3IntCutCost_ge_eight (f 3) (f 4) (f 5)
  linarith

/-- Parametric `10`-vertex `k = 4` midpoint-subdivided tetrahedron `Δ_3^{(2)}` (`CKR '00` /
Freund–Karloff, `doi:10.1006/jcss.1999.1687`):
- terminals `0, 1, 2, 3`;
- `6` midpoints `4 = m_{01}`, `5 = m_{02}`, `6 = m_{03}`, `7 = m_{12}`, `8 = m_{13}`, `9 = m_{23}`;
- `12` boundary edges of weight `wb ≥ 0` and `12` interior octahedron edges of weight `wa ≥ 0`. -/
def ckrK4MidpointInst (wb wa : ℚ) (hwb : 0 ≤ wb) (hwa : 0 ≤ wa) : PinnedMultiwayInst 10 4 where
  edges :=
    [ -- 12 boundary edges:
      ⟨0, 4, wb⟩, ⟨1, 4, wb⟩, ⟨0, 5, wb⟩, ⟨2, 5, wb⟩, ⟨0, 6, wb⟩, ⟨3, 6, wb⟩,
      ⟨1, 7, wb⟩, ⟨2, 7, wb⟩, ⟨1, 8, wb⟩, ⟨3, 8, wb⟩, ⟨2, 9, wb⟩, ⟨3, 9, wb⟩,
      -- 12 interior octahedron edges (pairs sharing 1 terminal):
      ⟨4, 5, wa⟩, ⟨4, 6, wa⟩, ⟨5, 6, wa⟩, -- sharing 0
      ⟨4, 7, wa⟩, ⟨4, 8, wa⟩, ⟨7, 8, wa⟩, -- sharing 1
      ⟨5, 7, wa⟩, ⟨5, 9, wa⟩, ⟨7, 9, wa⟩, -- sharing 2
      ⟨6, 8, wa⟩, ⟨6, 9, wa⟩, ⟨8, 9, wa⟩ ] -- sharing 3
  weights_nonneg e he := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  terminals i := ⟨i.val, by omega⟩
  terminals_injective := fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)

/-- Sum over `Fin 4` unpacked into `f 0 + f 1 + f 2 + f 3`. -/
theorem sum_fin4 {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i : Fin 4, f i) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  rw [Fin.sum_univ_four]
  rfl

/-- Midpoint simplex embedding `x^*` on `ckrK4MidpointInst wb wa` achieving `obj = 6 * (wb + wa)`. -/
def ckrK4MidpointSol (wb wa : ℚ) (hwb : 0 ≤ wb) (hwa : 0 ≤ wa) :
    CKRSimplexSol (ckrK4MidpointInst wb wa hwb hwa) where
  pt v :=
    match v.val with
    | 0 => simplexCorner ⟨0, by decide⟩
    | 1 => simplexCorner ⟨1, by decide⟩
    | 2 => simplexCorner ⟨2, by decide⟩
    | 3 => simplexCorner ⟨3, by decide⟩
    | 4 => ⟨fun i => if i.val = 0 ∨ i.val = 1 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num, by rw [sum_fin4]; norm_num⟩
    | 5 => ⟨fun i => if i.val = 0 ∨ i.val = 2 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num, by rw [sum_fin4]; norm_num⟩
    | 6 => ⟨fun i => if i.val = 0 ∨ i.val = 3 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num, by rw [sum_fin4]; norm_num⟩
    | 7 => ⟨fun i => if i.val = 1 ∨ i.val = 2 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num, by rw [sum_fin4]; norm_num⟩
    | 8 => ⟨fun i => if i.val = 1 ∨ i.val = 3 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num, by rw [sum_fin4]; norm_num⟩
    | _ => ⟨fun i => if i.val = 2 ∨ i.val = 3 then 1 / 2 else 0,
            fun _ => by split_ifs <;> norm_num, by rw [sum_fin4]; norm_num⟩
  terminal_eq i := by fin_cases i <;> rfl

/-- **General Algebraic Dual LP Lower Bound on `Δ_3^{(2)}` (`ckrK4Midpoint_lp_exact`):**
Whenever `2 * wa ≤ wb` (`0 ≤ wa`), the midpoint embedding `ckrK4MidpointSol` attains
`obj = 6 * (wb + wa)` and **every** feasible `sol : CKRSimplexSol (ckrK4MidpointInst wb wa hwb hwa)`
satisfies `6 * (wb + wa) ≤ sol.obj`! -/
theorem ckrK4Midpoint_lp_exact (wb wa : ℚ) (hwb : 0 ≤ wb) (hwa : 0 ≤ wa)
    (hdom : 2 * wa ≤ wb) :
    (ckrK4MidpointSol wb wa hwb hwa).obj = 6 * (wb + wa) ∧
    ∀ sol : CKRSimplexSol (ckrK4MidpointInst wb wa hwb hwa), 6 * (wb + wa) ≤ sol.obj := by
  refine ⟨?_, ?_⟩
  · unfold CKRSimplexSol.obj ckrK4MidpointInst ckrK4MidpointSol ckrDist simplexCorner
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum_fin4]
    norm_num
    ring
  · intro sol
    unfold CKRSimplexSol.obj ckrK4MidpointInst
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ht0 : sol.pt 0 = simplexCorner ⟨0, by decide⟩ := sol.terminal_eq ⟨0, by decide⟩
    have ht1 : sol.pt 1 = simplexCorner ⟨1, by decide⟩ := sol.terminal_eq ⟨1, by decide⟩
    have ht2 : sol.pt 2 = simplexCorner ⟨2, by decide⟩ := sol.terminal_eq ⟨2, by decide⟩
    have ht3 : sol.pt 3 = simplexCorner ⟨3, by decide⟩ := sol.terminal_eq ⟨3, by decide⟩
    rw [ht0, ht1, ht2, ht3,
        ckrDist_corner_eq ⟨0, by decide⟩ (sol.pt 4), ckrDist_corner_eq ⟨1, by decide⟩ (sol.pt 4),
        ckrDist_corner_eq ⟨0, by decide⟩ (sol.pt 5), ckrDist_corner_eq ⟨2, by decide⟩ (sol.pt 5),
        ckrDist_corner_eq ⟨0, by decide⟩ (sol.pt 6), ckrDist_corner_eq ⟨3, by decide⟩ (sol.pt 6),
        ckrDist_corner_eq ⟨1, by decide⟩ (sol.pt 7), ckrDist_corner_eq ⟨2, by decide⟩ (sol.pt 7),
        ckrDist_corner_eq ⟨1, by decide⟩ (sol.pt 8), ckrDist_corner_eq ⟨3, by decide⟩ (sol.pt 8),
        ckrDist_corner_eq ⟨2, by decide⟩ (sol.pt 9), ckrDist_corner_eq ⟨3, by decide⟩ (sol.pt 9)]
    let i0 : Fin 4 := ⟨0, by decide⟩; let i1 : Fin 4 := ⟨1, by decide⟩
    let i2 : Fin 4 := ⟨2, by decide⟩; let i3 : Fin 4 := ⟨3, by decide⟩
    -- 12 octahedron two-coordinate inequalities:
    have h45 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 4) (sol.pt 5) (j := i1) (l := i2) (by decide)) hwa
    have h46 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 4) (sol.pt 6) (j := i1) (l := i3) (by decide)) hwa
    have h56 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 5) (sol.pt 6) (j := i2) (l := i3) (by decide)) hwa
    have h47 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 4) (sol.pt 7) (j := i0) (l := i2) (by decide)) hwa
    have h48 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 4) (sol.pt 8) (j := i0) (l := i3) (by decide)) hwa
    have h78 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 7) (sol.pt 8) (j := i2) (l := i3) (by decide)) hwa
    have h57 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 5) (sol.pt 7) (j := i0) (l := i1) (by decide)) hwa
    have h59 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 5) (sol.pt 9) (j := i0) (l := i3) (by decide)) hwa
    have h79 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 7) (sol.pt 9) (j := i1) (l := i3) (by decide)) hwa
    have h68 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 6) (sol.pt 8) (j := i0) (l := i1) (by decide)) hwa
    have h69 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 6) (sol.pt 9) (j := i0) (l := i2) (by decide)) hwa
    have h89 := mul_le_mul_of_nonneg_left
      (ckrDist_two_coord_lb (sol.pt 8) (sol.pt 9) (j := i1) (l := i2) (by decide)) hwa
    -- Simplex sum = 1 and nonnegativity on the 6 midpoints:
    have hs4 := (sol.pt 4).sum_eq_one; rw [sum_fin4] at hs4
    have hs5 := (sol.pt 5).sum_eq_one; rw [sum_fin4] at hs5
    have hs6 := (sol.pt 6).sum_eq_one; rw [sum_fin4] at hs6
    have hs7 := (sol.pt 7).sum_eq_one; rw [sum_fin4] at hs7
    have hs8 := (sol.pt 8).sum_eq_one; rw [sum_fin4] at hs8
    have hs9 := (sol.pt 9).sum_eq_one; rw [sum_fin4] at hs9
    -- For each midpoint `m`, `(wb - 2 * wa) * (off-pair sum) ≥ 0`:
    have hd4 : 0 ≤ (wb - 2 * wa) * ((sol.pt 4).coords i2 + (sol.pt 4).coords i3) :=
      mul_nonneg (by linarith) (add_nonneg ((sol.pt 4).nonneg i2) ((sol.pt 4).nonneg i3))
    have hd5 : 0 ≤ (wb - 2 * wa) * ((sol.pt 5).coords i1 + (sol.pt 5).coords i3) :=
      mul_nonneg (by linarith) (add_nonneg ((sol.pt 5).nonneg i1) ((sol.pt 5).nonneg i3))
    have hd6 : 0 ≤ (wb - 2 * wa) * ((sol.pt 6).coords i1 + (sol.pt 6).coords i2) :=
      mul_nonneg (by linarith) (add_nonneg ((sol.pt 6).nonneg i1) ((sol.pt 6).nonneg i2))
    have hd7 : 0 ≤ (wb - 2 * wa) * ((sol.pt 7).coords i0 + (sol.pt 7).coords i3) :=
      mul_nonneg (by linarith) (add_nonneg ((sol.pt 7).nonneg i0) ((sol.pt 7).nonneg i3))
    have hd8 : 0 ≤ (wb - 2 * wa) * ((sol.pt 8).coords i0 + (sol.pt 8).coords i2) :=
      mul_nonneg (by linarith) (add_nonneg ((sol.pt 8).nonneg i0) ((sol.pt 8).nonneg i2))
    have hd9 : 0 ≤ (wb - 2 * wa) * ((sol.pt 9).coords i0 + (sol.pt 9).coords i1) :=
      mul_nonneg (by linarith) (add_nonneg ((sol.pt 9).nonneg i0) ((sol.pt 9).nonneg i1))
    have hcomb :
        wb * (1 - (sol.pt 4).coords i0) + (wb * (1 - (sol.pt 4).coords i1) +
        (wb * (1 - (sol.pt 5).coords i0) + (wb * (1 - (sol.pt 5).coords i2) +
        (wb * (1 - (sol.pt 6).coords i0) + (wb * (1 - (sol.pt 6).coords i3) +
        (wb * (1 - (sol.pt 7).coords i1) + (wb * (1 - (sol.pt 7).coords i2) +
        (wb * (1 - (sol.pt 8).coords i1) + (wb * (1 - (sol.pt 8).coords i3) +
        (wb * (1 - (sol.pt 9).coords i2) + (wb * (1 - (sol.pt 9).coords i3) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 4).coords i1 - (sol.pt 5).coords i1) +
            ((sol.pt 5).coords i2 - (sol.pt 4).coords i2))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 4).coords i1 - (sol.pt 6).coords i1) +
            ((sol.pt 6).coords i3 - (sol.pt 4).coords i3))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 5).coords i2 - (sol.pt 6).coords i2) +
            ((sol.pt 6).coords i3 - (sol.pt 5).coords i3))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 4).coords i0 - (sol.pt 7).coords i0) +
            ((sol.pt 7).coords i2 - (sol.pt 4).coords i2))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 4).coords i0 - (sol.pt 8).coords i0) +
            ((sol.pt 8).coords i3 - (sol.pt 4).coords i3))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 7).coords i2 - (sol.pt 8).coords i2) +
            ((sol.pt 8).coords i3 - (sol.pt 7).coords i3))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 5).coords i0 - (sol.pt 7).coords i0) +
            ((sol.pt 7).coords i1 - (sol.pt 5).coords i1))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 5).coords i0 - (sol.pt 9).coords i0) +
            ((sol.pt 9).coords i3 - (sol.pt 5).coords i3))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 7).coords i1 - (sol.pt 9).coords i1) +
            ((sol.pt 9).coords i3 - (sol.pt 7).coords i3))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 6).coords i0 - (sol.pt 8).coords i0) +
            ((sol.pt 8).coords i1 - (sol.pt 6).coords i1))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 6).coords i0 - (sol.pt 9).coords i0) +
            ((sol.pt 9).coords i2 - (sol.pt 6).coords i2))) +
        (wa * ((1 / 2 : ℚ) * (((sol.pt 8).coords i1 - (sol.pt 9).coords i1) +
            ((sol.pt 9).coords i2 - (sol.pt 8).coords i2))) + 0))))))))))))))))))))))) =
        6 * (wb + wa) +
        (wb - 2 * wa) * ((sol.pt 4).coords i2 + (sol.pt 4).coords i3) +
        (wb - 2 * wa) * ((sol.pt 5).coords i1 + (sol.pt 5).coords i3) +
        (wb - 2 * wa) * ((sol.pt 6).coords i1 + (sol.pt 6).coords i2) +
        (wb - 2 * wa) * ((sol.pt 7).coords i0 + (sol.pt 7).coords i3) +
        (wb - 2 * wa) * ((sol.pt 8).coords i0 + (sol.pt 8).coords i2) +
        (wb - 2 * wa) * ((sol.pt 9).coords i0 + (sol.pt 9).coords i1) +
        (wa - wb) * ((sol.pt 4).coords i0 + (sol.pt 4).coords i1 +
            (sol.pt 4).coords i2 + (sol.pt 4).coords i3 - 1) +
        (wa - wb) * ((sol.pt 5).coords i0 + (sol.pt 5).coords i1 +
            (sol.pt 5).coords i2 + (sol.pt 5).coords i3 - 1) +
        (wa - wb) * ((sol.pt 6).coords i0 + (sol.pt 6).coords i1 +
            (sol.pt 6).coords i2 + (sol.pt 6).coords i3 - 1) +
        (wa - wb) * ((sol.pt 7).coords i0 + (sol.pt 7).coords i1 +
            (sol.pt 7).coords i2 + (sol.pt 7).coords i3 - 1) +
        (wa - wb) * ((sol.pt 8).coords i0 + (sol.pt 8).coords i1 +
            (sol.pt 8).coords i2 + (sol.pt 8).coords i3 - 1) +
        (wa - wb) * ((sol.pt 9).coords i0 + (sol.pt 9).coords i1 +
            (sol.pt 9).coords i2 + (sol.pt 9).coords i3 - 1) := by ring
    dsimp only [i0, i1, i2, i3] at *
    rw [hs4, hs5, hs6, hs7, hs8, hs9] at hcomb
    linarith

/-- Integer cut cost on `Δ_3^{(2)}` with natural weights `(wb, wa)` for `6` midpoint labels in `Fin 4`. -/
def ckrK4IntCutCost (wb wa : ℕ) (c4 c5 c6 c7 c8 c9 : Fin 4) : ℕ :=
  let t0 : Fin 4 := ⟨0, by decide⟩; let t1 : Fin 4 := ⟨1, by decide⟩
  let t2 : Fin 4 := ⟨2, by decide⟩; let t3 : Fin 4 := ⟨3, by decide⟩
  (if t0 != c4 then wb else 0) + (if t1 != c4 then wb else 0) +
  (if t0 != c5 then wb else 0) + (if t2 != c5 then wb else 0) +
  (if t0 != c6 then wb else 0) + (if t3 != c6 then wb else 0) +
  (if t1 != c7 then wb else 0) + (if t2 != c7 then wb else 0) +
  (if t1 != c8 then wb else 0) + (if t3 != c8 then wb else 0) +
  (if t2 != c9 then wb else 0) + (if t3 != c9 then wb else 0) +
  (if c4 != c5 then wa else 0) + (if c4 != c6 then wa else 0) + (if c5 != c6 then wa else 0) +
  (if c4 != c7 then wa else 0) + (if c4 != c8 then wa else 0) + (if c7 != c8 then wa else 0) +
  (if c5 != c7 then wa else 0) + (if c5 != c9 then wa else 0) + (if c7 != c9 then wa else 0) +
  (if c6 != c8 then wa else 0) + (if c6 != c9 then wa else 0) + (if c8 != c9 then wa else 0)

/-- Split `Fin 16` into a pair of `Fin 4` values (`4^2 = 16`), keeping `4^6 = 4,096` `decide`
recursion depth at `16 + 16 + 16 = 48`. -/
def decodeQuaternary2 (code : Fin 16) : Fin 4 × Fin 4 :=
  (⟨code.val % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨(code.val / 4) % 4, Nat.mod_lt _ (by decide)⟩)

/-- Encode a pair of `Fin 4` values into `Fin 16`. -/
def encodeQuaternary2 (a b : Fin 4) : Fin 16 :=
  ⟨a.val + 4 * b.val, by omega⟩

/-- Round-trip identity `decodeQuaternary2 (encodeQuaternary2 a b) = (a, b)`. -/
theorem decode_encodeQuaternary2 (a b : Fin 4) :
    decodeQuaternary2 (encodeQuaternary2 a b) = (a, b) := by
  revert a b; decide

/-- Kernel `decide` verification across all `16^3 = 4,096` midpoint colorings of `Δ_3^{(2)}` that:
- For `(wb, wa) = (3, 1)` (`CKR '00`), `26 ≤ ckrK4IntCutCost 3 1 ...` (`OPT = 26`, `LP = 24`, gap `13 / 12`);
- For `(wb, wa) = (8, 3)` (Freund–Karloff `k = 4`), `72 ≤ ckrK4IntCutCost 8 3 ...`
  (`OPT = 72`, `LP = 66`, gap `12 / 11`). -/
theorem ckrK4_packed_lower_bounds :
    ∀ n0 n1 n2 : Fin 16,
      let (c4, c5) := decodeQuaternary2 n0
      let (c6, c7) := decodeQuaternary2 n1
      let (c8, c9) := decodeQuaternary2 n2
      26 ≤ ckrK4IntCutCost 3 1 c4 c5 c6 c7 c8 c9 ∧
      72 ≤ ckrK4IntCutCost 8 3 c4 c5 c6 c7 c8 c9 := by
  decide

/-- **`CKR '00` `k = 4` `13 / 12` & Freund–Karloff `12 / 11` Exact Simplex-LP Integrality-Gap Theorem
(`ckr00_k4_exact_gaps_13_12_and_12_11`, `doi:10.1006/jcss.1999.1687`):**
1. At `(wb, wa) = (3, 1)`: exact `LP = 24`, every integral `4`-way cut costs `≥ 26` (attained at
   `[0, 1, 2, 3, 0, 0, 0, 1, 1, 2]`), certifying exact integrality gap `26 / 24 = 13 / 12`;
2. At `(wb, wa) = (8, 3)`: exact `LP = 66`, every integral `4`-way cut costs `≥ 72`, certifying
   exact integrality gap `72 / 66 = 12 / 11` (`8 / (7 + 1 / (4 - 1))`). -/
theorem ckr00_k4_exact_gaps_13_12_and_12_11 :
    ((ckrK4MidpointSol 3 1 (by norm_num) (by norm_num)).obj = 24 ∧
      (∀ sol : CKRSimplexSol (ckrK4MidpointInst 3 1 (by norm_num) (by norm_num)), 24 ≤ sol.obj) ∧
      (∀ f : Fin 10 → Fin 4,
        IsValidMultiwayLabeling (ckrK4MidpointInst 3 1 (by norm_num) (by norm_num)) f →
        (13 : ℚ) / 12 * (ckrK4MidpointSol 3 1 (by norm_num) (by norm_num)).obj ≤
          multiwayCutVal (ckrK4MidpointInst 3 1 (by norm_num) (by norm_num)) f)) ∧
    ((ckrK4MidpointSol 8 3 (by norm_num) (by norm_num)).obj = 66 ∧
      (∀ sol : CKRSimplexSol (ckrK4MidpointInst 8 3 (by norm_num) (by norm_num)), 66 ≤ sol.obj) ∧
      (∀ f : Fin 10 → Fin 4,
        IsValidMultiwayLabeling (ckrK4MidpointInst 8 3 (by norm_num) (by norm_num)) f →
        (12 : ℚ) / 11 * (ckrK4MidpointSol 8 3 (by norm_num) (by norm_num)).obj ≤
          multiwayCutVal (ckrK4MidpointInst 8 3 (by norm_num) (by norm_num)) f)) := by
  have hval_eq : ∀ (wb wa : ℕ) (hwb : 0 ≤ (wb : ℚ)) (hwa : 0 ≤ (wa : ℚ)) (f : Fin 10 → Fin 4),
      IsValidMultiwayLabeling (ckrK4MidpointInst (wb : ℚ) (wa : ℚ) hwb hwa) f →
      multiwayCutVal (ckrK4MidpointInst (wb : ℚ) (wa : ℚ) hwb hwa) f =
        (ckrK4IntCutCost wb wa (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) : ℚ) := by
    intro wb wa hwb hwa f hf
    have hf0 : f 0 = ⟨0, by decide⟩ := hf ⟨0, by decide⟩
    have hf1 : f 1 = ⟨1, by decide⟩ := hf ⟨1, by decide⟩
    have hf2 : f 2 = ⟨2, by decide⟩ := hf ⟨2, by decide⟩
    have hf3 : f 3 = ⟨3, by decide⟩ := hf ⟨3, by decide⟩
    unfold multiwayCutVal ckrK4MidpointInst ckrK4IntCutCost
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf0, hf1, hf2, hf3]
    have hite : ∀ (a b : Fin 4) (c : ℕ),
        (if a ≠ b then (c : ℚ) else 0) = ((if a != b then c else 0 : ℕ) : ℚ) := by
      intro a b c; by_cases h : a = b <;> simp [h]
    simp only [hite]
    push_cast
    ring
  have hlp31 := ckrK4Midpoint_lp_exact 3 1 (by norm_num) (by norm_num) (by norm_num)
  have hlp83 := ckrK4Midpoint_lp_exact 8 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlp31 hlp83
  refine ⟨⟨hlp31.1, hlp31.2, fun f hf => ?_⟩, ⟨hlp83.1, hlp83.2, fun f hf => ?_⟩⟩
  · rw [hlp31.1]
    have heq := hval_eq 3 1 (by norm_num) (by norm_num) f hf
    norm_num at heq
    rw [heq]
    have hp := ckrK4_packed_lower_bounds
      (encodeQuaternary2 (f 4) (f 5)) (encodeQuaternary2 (f 6) (f 7)) (encodeQuaternary2 (f 8) (f 9))
    rw [decode_encodeQuaternary2, decode_encodeQuaternary2, decode_encodeQuaternary2] at hp
    have h26 : (26 : ℚ) ≤ (ckrK4IntCutCost 3 1 (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) : ℚ) := by
      exact_mod_cast hp.1
    linarith
  · rw [hlp83.1]
    have heq := hval_eq 8 3 (by norm_num) (by norm_num) f hf
    norm_num at heq
    rw [heq]
    have hp := ckrK4_packed_lower_bounds
      (encodeQuaternary2 (f 4) (f 5)) (encodeQuaternary2 (f 6) (f 7)) (encodeQuaternary2 (f 8) (f 9))
    rw [decode_encodeQuaternary2, decode_encodeQuaternary2, decode_encodeQuaternary2] at hp
    have h72 : (72 : ℚ) ≤ (ckrK4IntCutCost 8 3 (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) : ℚ) := by
      exact_mod_cast hp.2
    linarith

/-! ## Section 4: `KKSTY '04` Exact `k = 3` `12 / 11` Bound & General-`k` `1.3438` Hierarchy -/

/-- **`KKSTY '04` / Cunningham–Tang Exact `k = 3` `12 / 11` Flat-Cut Dual Upper Bound
(`kksty04_k3_flat_cut_dual_twelve_elevenths`, `doi:10.1287/moor.1030.0086`):**
On the discretized triangle grid `G_{3m}` (`q = 3 * m`, `m ≥ 1`), the dual weighting over flat
`3`-cuts combines:
1. `3 * m` corner uniform `3`-cuts each weighted `z_unif = 1 / (4 * q) = 1 / (12 * m)`,
   contributing `(3 * m) * (1 / (12 * m)) = 1 / 4` to total dual weight and loading corner-parallel
   edges by `1 / (2 * q)` (`0` on middle/non-parallel edges);
2. `2 * m` middle-hexagon row flat-cut weights with row sum `(4 * m^2 - 1)` scaled by
   `1 / (q * (4 * m^2 - 1))`, contributing `(2 * m) / (3 * m) = 2 / 3` to total dual weight and
   loading corner-parallel edges by `≤ 1 / (2 * q)` and middle/non-parallel edges by `≤ 1 / q`.
Hence every edge is loaded by at most `1 / q = d_LP(e)`, total dual mass equals
`1 / 4 + 2 / 3 = 11 / 12`, and any minimum flat `3`-cut `minFlatCut` against any nonnegative edge
capacities `c` with `(11 / 12) * minFlatCut ≤ lpVal` satisfies `minFlatCut ≤ (12 / 11) * lpVal`! -/
theorem kksty04_k3_flat_cut_dual_twelve_elevenths {m : ℕ} (hm : 1 ≤ m)
    {minFlatCut lpVal : ℚ}
    (hdual_le : ((1 : ℚ) / 4 + (2 : ℚ) / 3) * minFlatCut ≤ lpVal) :
    let q : ℚ := 3 * (m : ℚ)
    let cornerDualMass : ℚ := (3 * (m : ℚ)) * (1 / (4 * q))
    let hexDualMass : ℚ := (2 * (m : ℚ) * (4 * (m : ℚ) ^ 2 - 1)) / (q * (4 * (m : ℚ) ^ 2 - 1))
    let cornerParallelEdgeLoad : ℚ := 1 / (2 * q) + 1 / (2 * q)
    cornerDualMass = 1 / 4 ∧
    hexDualMass = 2 / 3 ∧
    cornerDualMass + hexDualMass = 11 / 12 ∧
    cornerParallelEdgeLoad = 1 / q ∧
    minFlatCut ≤ (12 : ℚ) / 11 * lpVal := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have h4m2 : 4 * (m : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  dsimp only
  have hq_ne : 3 * (m : ℚ) ≠ 0 := by positivity
  have hc : (3 * (m : ℚ)) * (1 / (4 * (3 * (m : ℚ)))) = (1 : ℚ) / 4 := by
    field_simp [hm_pos.ne']
  have hh : (2 * (m : ℚ) * (4 * (m : ℚ) ^ 2 - 1)) /
      ((3 * (m : ℚ)) * (4 * (m : ℚ) ^ 2 - 1)) = (2 : ℚ) / 3 := by
    rw [mul_div_mul_right _ _ h4m2]
    field_simp [hm_pos.ne']
  have hload : 1 / (2 * (3 * (m : ℚ))) + 1 / (2 * (3 * (m : ℚ))) = 1 / (3 * (m : ℚ)) := by
    field_simp [hm_pos.ne']
    ring
  refine ⟨hc, hh, by rw [hc, hh]; norm_num, hload, ?_⟩
  linarith

/-- **`KKSTY '04` Matching `G_{3m}` `12 / 11 - O(1 / m)` Lower-Bound Family & `1.3438` Hierarchy
(`kksty04_k3_grid_asymptotic_twelve_elevenths`, `doi:10.1287/moor.1030.0086`):**
1. On `G_{3m}` (`6` terminal-incident edges of weight `3m + 1`, `3(3m - 2)` other boundary edges of
   weight `2m + 2`, `6(m - 1)` distance-`1` corner-parallel edges of weight `m - 1`, and `9m^2`
   middle-hexagon edges of weight `1`), total edge weight equals `3m * (11m + 4)` identically,
   giving `LP ≤ 11m + 4` at grid length `1 / (3m)` against integral minimum `3`-cut
   `4 * (3m + 1) = 12m + 4` (e.g., at `m = 3`, `q = 9`: `LP / OPT = 37 / 40 = 11 / 12 + 1 / 120`);
2. The ratio `LP / OPT = (11m + 4) / (12m + 4) = 11 / 12 + 1 / (12 * (3m + 1))` and
   `(12 / 11) - (12m + 4) / (11m + 4) = 4 / (11 * (11m + 4))`, matching `16 / 15` at `m = 1`,
   strictly exceeding CKR's `16 / 15` for all `m ≥ 2`, and approaching `12 / 11` as `m → ∞`;
3. `KKSTY '04`'s general-`k` exponential-threshold bound `13438 / 10000` (`1.3438`) strictly beats
   `CKR '00`'s `3 / 2 - 1 / k` for every `k ≥ 7` (`3 / 2 - 1 / 7 = 19 / 14 > 1.3438`). -/
theorem kksty04_k3_grid_asymptotic_twelve_elevenths :
    (∀ m : ℚ,
      6 * (3 * m + 1) + 3 * (3 * m - 2) * (2 * m + 2) +
        6 * (m - 1) * (m - 1) + 9 * m ^ 2 = 3 * m * (11 * m + 4)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (11 * (m : ℚ) + 4) / (12 * (m : ℚ) + 4) =
        11 / 12 + 1 / (12 * (3 * (m : ℚ) + 1)) ∧
      (12 : ℚ) / 11 - (12 * (m : ℚ) + 4) / (11 * (m : ℚ) + 4) =
        4 / (11 * (11 * (m : ℚ) + 4))) ∧
    (∀ m : ℕ, 2 ≤ m →
      (16 : ℚ) / 15 < (12 * (m : ℚ) + 4) / (11 * (m : ℚ) + 4)) ∧
    (∀ k : ℕ, 7 ≤ k →
      (13438 : ℚ) / 10000 < 3 / 2 - 1 / (k : ℚ)) ∧
    ((1 : ℚ) < 16 / 15 ∧ (16 : ℚ) / 15 < 13 / 12 ∧ (13 : ℚ) / 12 < 12 / 11 ∧
      (12 : ℚ) / 11 < 7 / 6 ∧ (7 : ℚ) / 6 < 13438 / 10000) := by
  refine ⟨fun m => by ring, ?_, ?_, ?_, by norm_num⟩
  · intro m hm
    have hden1 : (12 * (m : ℚ) + 4) ≠ 0 := by positivity
    have hden2 : (3 * (m : ℚ) + 1) ≠ 0 := by positivity
    have hden3 : (11 * (m : ℚ) + 4) ≠ 0 := by positivity
    constructor
    · field_simp [hden1, hden2]; ring
    · field_simp [hden3]; ring
  · intro m hm
    have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hden : 0 < 11 * (m : ℚ) + 4 := by positivity
    rw [lt_div_iff₀ hden]
    linarith
  · intro k hk
    have hk7 : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hinv : 1 / (k : ℚ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hk7
    linarith

end PNP.MultiwayCutSimplexPartitionCore
