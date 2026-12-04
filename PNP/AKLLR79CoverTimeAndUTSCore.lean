/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.AKLLR79GraphRandomWalkCore

/-!
# AKLLR (1979) Spanning-Tree Cover-Time Bound and Polynomial Universal Traversal Sequences

This module formalizes the spanning-tree Euler-tour cover-time theorem and the probabilistic-method
existence of polynomial-length Universal Traversal Sequences (`UTS`) from Romas Aleliunas,
Richard M. Karp, Richard J. Lipton, László Lovász, and Charles Rackoff,
*Random walks, universal traversal sequences, and the complexity of maze problems*,
*20th Annual Symposium on Foundations of Computer Science (FOCS 1979)*, pp. 218–223, 1979
(`doi:10.1109/sfcs.1979.34`).

## Main Components

1. **BFS Spanning Tree & Euler Tour (`Section 1`):**
   - For any connected `UndirGraph n` and root `s : Fin n`, constructs a rooted BFS spanning tree
     `(graphDist, treeParent)` with strictly decreasing distances to `s`, disjoint child subtrees
     partitioning `Finset.univ.erase s`, and a contiguous closed Euler tour `eulerTour` of exact
     length `2 * (n - 1)` visiting every vertex and summing adjacent commute times to at most
     `(n - 1) * numDarts G` (`eulerTour_hitTime_sum_le`).
2. **Exact Cover Time & AKLLR Cover-Time Bound (`Section 2`):**
   - Defines exact expected remaining cover time `coverTimeState G hdeg hconn S u` via downward
     induction on `(Finset.univ \ S).card` using Module 1's harmonic linear-system solver, proving
     monotonicity (`coverTimeState_mono`) and waypoint-tour domination
     (`coverTimeState_le_waypointTour`).
   - Proves **AKLLR (1979) Spanning-Tree Cover-Time Theorem (`akllr79_cover_time_le`):**
     `coverTime G hdeg hconn s ≤ ((n - 1 : Nat) : ℚ) * (numDarts G : ℚ)`, yielding
     `≤ 2 * |E| * (n - 1)` for fixed-point-free graphs, `≤ n * (n - 1)^2 < n^3` for simple graphs,
     and `≤ d * n * (n - 1)` for `d`-regular `PortGraph n d`.
3. **Finite-Horizon Markov Bound, Block Amplification, & Polynomial UTS Existence (`Section 3`):**
   - Connects recursive finite-horizon non-cover probabilities `qCov` to the exact combinatorial
     fraction `failCoverProb` over uniform port sequences `Fin L → Fin d` (`failCoverProb_eq_qCov`),
     establishing Markov's bound `portGraph_failCoverProb_le_half` at block length
     `L₀ = 4 * d * n * (n - 1)`.
   - Proves independent block amplification (`failCoverCount_mul_le`: `k` blocks cut failure
     probability to `≤ 2⁻ᵏ`) and the counting union bound proving **AKLLR (1979) Polynomial-Length
     UTS Existence** both at fixed size (`akllr79_exists_poly_uts`) and simultaneously across all
     component sizes `1 ≤ m ≤ n` (`akllr79_exists_poly_uts_all_sizes`), with explicit length
     `O(d² n³ log(n d))`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKLLR79CoverTimeAndUTSCore

open scoped BigOperators
open PNP.AKLLR79GraphRandomWalkCore

/-! ## Section 1: BFS Spanning Tree and Euler Tour on Connected `UndirGraph n` -/

section SpanningTreeEulerTour

/-- Decomposing a `(k + 1)`-step walk into a `k`-step prefix followed by a final adjacent edge. -/
theorem reachableIn_succ_last {n : Nat} (G : UndirGraph n) :
    ∀ {k : Nat} {s v : Fin n}, ReachableIn G s v (k + 1) →
      ∃ u : Fin n, ReachableIn G s u k ∧ Adj G u v
  | 0, s, v, h => by
    cases h with
    | step hadj hrest =>
      cases hrest with
      | refl => exact ⟨s, ReachableIn.refl s, hadj⟩
  | k + 1, s, v, h => by
    cases h with
    | @step _ w _ _ hadj hrest =>
      obtain ⟨u, hu, huv⟩ := reachableIn_succ_last G hrest
      exact ⟨u, ReachableIn.step hadj hu, huv⟩

/-- Shortest-path distance from root `s` to vertex `v` in a connected graph `G`. -/
noncomputable def graphDist {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s v : Fin n) :
    Nat := by
  classical
  exact Nat.find (hconn s v)

/-- Distance from `s` to itself is `0`. -/
theorem graphDist_self {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n) :
    graphDist G hconn s s = 0 := by
  classical
  unfold graphDist
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (hconn s s) (ReachableIn.refl s))

/-- Distance from `s` to `v` is `0` iff `v = s`. -/
theorem graphDist_eq_zero_iff {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s v : Fin n) :
    graphDist G hconn s v = 0 ↔ v = s := by
  classical
  constructor
  · intro h0
    have hspec : ReachableIn G s v (graphDist G hconn s v) := Nat.find_spec (hconn s v)
    rw [h0] at hspec
    cases hspec
    rfl
  · rintro rfl
    exact graphDist_self G hconn v

/-- Every vertex `v ≠ s` in a connected graph has a neighbor strictly closer to `s`. -/
theorem exists_parent_of_ne {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n)
    {v : Fin n} (hv : v ≠ s) :
    ∃ u : Fin n, Adj G u v ∧ graphDist G hconn s u < graphDist G hconn s v := by
  classical
  have hpos : 0 < graphDist G hconn s v :=
    Nat.pos_of_ne_zero (fun h0 => hv ((graphDist_eq_zero_iff G hconn s v).mp h0))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hwalk : ReachableIn G s v (k + 1) := by
    have hsp : ReachableIn G s v (graphDist G hconn s v) := Nat.find_spec (hconn s v)
    rwa [hk] at hsp
  obtain ⟨u, hsu, huv⟩ := reachableIn_succ_last G hwalk
  refine ⟨u, huv, ?_⟩
  have hle : graphDist G hconn s u ≤ k := Nat.find_min' (hconn s u) hsu
  omega

/-- Rooted BFS spanning-tree parent function (`treeParent s = s`, and for `v ≠ s` an adjacent
predecessor strictly closer to `s`). -/
noncomputable def treeParent {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s v : Fin n) :
    Fin n :=
  if hv : v = s then s else Classical.choose (exists_parent_of_ne G hconn s hv)

/-- For `v ≠ s`, `treeParent G hconn s v` is adjacent to `v`. -/
theorem treeParent_adj {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n)
    {v : Fin n} (hv : v ≠ s) : Adj G (treeParent G hconn s v) v := by
  unfold treeParent
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_of_ne G hconn s hv)).1

/-- For `v ≠ s`, `treeParent G hconn s v` has strictly smaller distance to `s`. -/
theorem treeParent_dist_lt {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n)
    {v : Fin n} (hv : v ≠ s) :
    graphDist G hconn s (treeParent G hconn s v) < graphDist G hconn s v := by
  unfold treeParent
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_of_ne G hconn s hv)).2

/-- Distance to `s` never increases under `treeParent`. -/
theorem treeParent_dist_le {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s v : Fin n) :
    graphDist G hconn s (treeParent G hconn s v) ≤ graphDist G hconn s v := by
  by_cases hv : v = s
  · subst hv; unfold treeParent; simp
  · exact le_of_lt (treeParent_dist_lt G hconn s hv)

/-- Iterated parent pointer `iterParent k x` walking `k` steps toward the root `s`. -/
noncomputable def iterParent {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n) :
    Nat → Fin n → Fin n
  | 0, x => x
  | k + 1, x => treeParent G hconn s (iterParent G hconn s k x)

/-- Distance to `s` is non-increasing along `iterParent`. -/
theorem iterParent_dist_le {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n) :
    ∀ (k : Nat) (x : Fin n),
      graphDist G hconn s (iterParent G hconn s k x) ≤ graphDist G hconn s x
  | 0, _ => le_refl _
  | k + 1, x =>
    le_trans (treeParent_dist_le G hconn s _) (iterParent_dist_le G hconn s k x)

/-- Monotonicity of `graphDist` along `iterParent` between indices `a ≤ b`. -/
theorem iterParent_dist_antitone {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n)
    {a b : Nat} (hab : a ≤ b) (x : Fin n) :
    graphDist G hconn s (iterParent G hconn s b x) ≤
      graphDist G hconn s (iterParent G hconn s a x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    simpa [Nat.add_assoc, iterParent] using
      le_trans (treeParent_dist_le G hconn s _) (ih (Nat.le_add_right a d))

/-- Composition law for `iterParent`. -/
theorem iterParent_add {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n)
    (a b : Nat) (x : Fin n) :
    iterParent G hconn s (a + b) x = iterParent G hconn s b (iterParent G hconn s a x) := by
  induction b with
  | zero => rfl
  | succ b ih => simpa [Nat.add_assoc, iterParent] using congrArg (treeParent G hconn s) ih

/-- Every vertex reaches the root `s` under finitely many `treeParent` steps. -/
theorem exists_iterParent_eq_root {n : Nat} (G : UndirGraph n) (hconn : IsConnected G)
    (s x : Fin n) : ∃ k : Nat, iterParent G hconn s k x = s := by
  suffices h : ∀ d : Nat, ∀ x : Fin n, graphDist G hconn s x ≤ d →
      ∃ k : Nat, iterParent G hconn s k x = s from
    h (graphDist G hconn s x) x (le_refl _)
  intro d
  induction d with
  | zero =>
    intro x hx
    have h0 : graphDist G hconn s x = 0 := Nat.eq_zero_of_le_zero hx
    exact ⟨0, (graphDist_eq_zero_iff G hconn s x).mp h0⟩
  | succ d ih =>
    intro x hx
    by_cases hxs : x = s
    · exact ⟨0, hxs⟩
    · have hlt := treeParent_dist_lt G hconn s hxs
      obtain ⟨k, hk⟩ := ih (treeParent G hconn s x) (by omega)
      refine ⟨1 + k, ?_⟩
      rw [iterParent_add]
      simpa [iterParent] using hk

/-- Maximum BFS distance from root `s` across all vertices. -/
noncomputable def maxGraphDist {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n) :
    Nat :=
  Finset.univ.sup (graphDist G hconn s)

/-- Every vertex has `graphDist ≤ maxGraphDist`. -/
theorem graphDist_le_maxGraphDist {n : Nat} (G : UndirGraph n) (hconn : IsConnected G)
    (s v : Fin n) : graphDist G hconn s v ≤ maxGraphDist G hconn s :=
  Finset.le_sup (f := graphDist G hconn s) (Finset.mem_univ v)

/-- Subtree rooted at `v`: all vertices whose ancestor chain reaches `v`. -/
noncomputable def subtreeSet {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => ∃ k : Nat, iterParent G hconn s k x = v)

/-- Children of `v` in the BFS spanning tree (`c ≠ s` and `treeParent c = v`). -/
noncomputable def treeChildren {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun c => c ≠ s ∧ treeParent G hconn s c = v)

/-- Every vertex belongs to its own subtree. -/
theorem self_mem_subtreeSet {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s v : Fin n) :
    v ∈ subtreeSet G hconn s v := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, 0, rfl⟩

/-- The subtree of the root `s` is all of `Finset.univ`. -/
theorem subtreeSet_root {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n) :
    subtreeSet G hconn s s = Finset.univ := by
  classical
  ext x
  simp [subtreeSet, exists_iterParent_eq_root G hconn s x]

/-- Every vertex in `subtreeSet v` has `graphDist v ≤ graphDist x`. -/
theorem dist_le_of_mem_subtreeSet {n : Nat} (G : UndirGraph n) (hconn : IsConnected G)
    (s v x : Fin n) (hx : x ∈ subtreeSet G hconn s v) :
    graphDist G hconn s v ≤ graphDist G hconn s x := by
  classical
  rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk⟩
  rw [← hk]
  exact iterParent_dist_le G hconn s k x

/-- Distinct children of `v` have disjoint subtrees. -/
theorem subtreeSet_disjoint_children {n : Nat} (G : UndirGraph n) (hconn : IsConnected G)
    (s v : Fin n) {c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ treeChildren G hconn s v) (hc₂ : c₂ ∈ treeChildren G hconn s v) (hne : c₁ ≠ c₂) :
    Disjoint (subtreeSet G hconn s c₁) (subtreeSet G hconn s c₂) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases (Finset.mem_filter.mp hc₁).2 with ⟨hc₁s, hp₁⟩
  rcases (Finset.mem_filter.mp hc₂).2 with ⟨hc₂s, hp₂⟩
  rcases (Finset.mem_filter.mp hx₁).2 with ⟨a, ha⟩
  rcases (Finset.mem_filter.mp hx₂).2 with ⟨b, hb⟩
  have hlt₁ : graphDist G hconn s v < graphDist G hconn s c₁ :=
    hp₁ ▸ treeParent_dist_lt G hconn s hc₁s
  have hlt₂ : graphDist G hconn s v < graphDist G hconn s c₂ :=
    hp₂ ▸ treeParent_dist_lt G hconn s hc₂s
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hle := iterParent_dist_antitone G hconn s (Nat.succ_le_of_lt hab) x
    have hstep : iterParent G hconn s (a + 1) x = v := by simp [iterParent, ha, hp₁]
    rw [hb, hstep] at hle
    omega
  · exact hne (ha.symm.trans hb)
  · have hle := iterParent_dist_antitone G hconn s (Nat.succ_le_of_lt hba) x
    have hstep : iterParent G hconn s (b + 1) x = v := by simp [iterParent, hb, hp₂]
    rw [ha, hstep] at hle
    omega

/-- Proper descendants of `v` equal the disjoint union of subtrees of `treeChildren v`. -/
theorem subtreeSet_erase_eq_biUnion {n : Nat} (G : UndirGraph n) (hconn : IsConnected G)
    (s v : Fin n) :
    (subtreeSet G hconn s v).erase v =
      (treeChildren G hconn s v).biUnion (subtreeSet G hconn s) := by
  classical
  ext x
  simp only [Finset.mem_erase, Finset.mem_biUnion, subtreeSet, treeChildren, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hxv, ⟨k, hk⟩⟩
    -- Take the smallest `k` with `iterParent k x = v`; since `x ≠ v`, `k = m + 1`.
    have hex : ∃ j, iterParent G hconn s j x = v := ⟨k, hk⟩
    let m0 := Nat.find hex
    have hm0_spec : iterParent G hconn s m0 x = v := Nat.find_spec hex
    have hm0_pos : 0 < m0 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hm0_spec
      exact hxv hm0_spec
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0_pos)
    let c := iterParent G hconn s m x
    have hpc : treeParent G hconn s c = v := by
      have : iterParent G hconn s (m + 1) x = v := by rwa [hm] at hm0_spec
      exact this
    have hc_ne_v : c ≠ v := by
      intro hcv
      have hlt : m < m0 := by omega
      exact Nat.find_min hex hlt hcv
    have hc_ne_s : c ≠ s := by
      intro hcs
      have : v = s := by
        rw [← hpc, hcs]; unfold treeParent; simp
      exact hc_ne_v (hcs.trans this.symm)
    exact ⟨c, ⟨hc_ne_s, hpc⟩, ⟨m, rfl⟩⟩
  · rintro ⟨c, ⟨hcs, hpc⟩, ⟨m, hm⟩⟩
    refine ⟨?_, ⟨m + 1, by simp [iterParent, hm, hpc]⟩⟩
    intro hxv
    have hle : graphDist G hconn s c ≤ graphDist G hconn s x := by
      rw [← hm]; exact iterParent_dist_le G hconn s m x
    have hlt : graphDist G hconn s v < graphDist G hconn s c :=
      hpc ▸ treeParent_dist_lt G hconn s hcs
    subst hxv
    omega

/-- Contiguous directed walk predicate on a list of edges `(a, b)` in `G`: starts at `u`, ends at
`v`, and every step is an adjacent edge of `G`. -/
def IsContigWalk {n : Nat} (G : UndirGraph n) : Fin n → Fin n → List (Fin n × Fin n) → Prop
  | u, v, [] => u = v
  | u, v, (a, b) :: rest => u = a ∧ Adj G a b ∧ IsContigWalk G b v rest

/-- Concatenation of contiguous walks. -/
theorem isContigWalk_append {n : Nat} (G : UndirGraph n) {u v w : Fin n}
    {es₁ es₂ : List (Fin n × Fin n)}
    (h₁ : IsContigWalk G u v es₁) (h₂ : IsContigWalk G v w es₂) :
    IsContigWalk G u w (es₁ ++ es₂) := by
  induction es₁ generalizing u with
  | nil =>
    dsimp only [IsContigWalk] at h₁
    subst h₁
    exact h₂
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rcases h₁ with ⟨rfl, hadj, hrest⟩
    exact ⟨rfl, hadj, ih hrest⟩

/-- Recursive Euler tour of the subtree rooted at `v`, bounded by structural `fuel`. -/
noncomputable def eulerTourAux {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n) :
    Nat → Fin n → List (Fin n × Fin n)
  | 0, _ => []
  | fuel + 1, v =>
    (treeChildren G hconn s v).toList.flatMap fun c =>
      (v, c) :: eulerTourAux G hconn s fuel c ++ [(c, v)]

/-- Structural properties of `eulerTourAux` whenever `maxGraphDist - graphDist v ≤ fuel`:
closed contiguous walk from `v` to `v`, covering every vertex in `subtreeSet v`, with exact length
`2 * ((subtreeSet v).erase v).card` and exact hitting-time sum equal to the sum of edge commute
times across all proper descendants of `v`. -/
theorem eulerTourAux_spec {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (s : Fin n) :
    ∀ (fuel : Nat) (v : Fin n),
      maxGraphDist G hconn s - graphDist G hconn s v ≤ fuel →
      let es := eulerTourAux G hconn s fuel v
      IsContigWalk G v v es ∧
      (∀ x ∈ (subtreeSet G hconn s v).erase v, x ∈ es.map Prod.snd) ∧
      es.length = 2 * ((subtreeSet G hconn s v).erase v).card ∧
      (es.map (fun e => hitTime G hdeg hconn e.1 e.2)).sum =
        ∑ x ∈ (subtreeSet G hconn s v).erase v,
          commuteTime G hdeg hconn (treeParent G hconn s x) x := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hfuel
    -- No children can exist since any child has strictly larger distance `≤ maxGraphDist`.
    have hno_kids : treeChildren G hconn s v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      classical
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcs, hpc⟩
      have hlt : graphDist G hconn s v < graphDist G hconn s c :=
        hpc ▸ treeParent_dist_lt G hconn s hcs
      have hle : graphDist G hconn s c ≤ maxGraphDist G hconn s :=
        graphDist_le_maxGraphDist G hconn s c
      omega
    have herase : (subtreeSet G hconn s v).erase v = ∅ := by
      rw [subtreeSet_erase_eq_biUnion, hno_kids, Finset.biUnion_empty]
    simp [eulerTourAux, IsContigWalk, herase]
  | succ fuel ih =>
    intro v hfuel
    let kids := treeChildren G hconn s v
    have hchild_fuel : ∀ c ∈ kids, maxGraphDist G hconn s - graphDist G hconn s c ≤ fuel := by
      intro c hc
      classical
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcs, hpc⟩
      have hlt : graphDist G hconn s v < graphDist G hconn s c :=
        hpc ▸ treeParent_dist_lt G hconn s hcs
      have hle : graphDist G hconn s c ≤ maxGraphDist G hconn s :=
        graphDist_le_maxGraphDist G hconn s c
      omega
    -- Properties of each child segment `(v, c) :: eulerTourAux fuel c ++ [(c, v)]`.
    let seg : Fin n → List (Fin n × Fin n) := fun c =>
      (v, c) :: eulerTourAux G hconn s fuel c ++ [(c, v)]
    have hseg_walk : ∀ c ∈ kids, IsContigWalk G v v (seg c) := by
      intro c hc
      classical
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcs, hpc⟩
      have hadj : Adj G v c := hpc ▸ treeParent_adj G hconn s hcs
      have hih := (ih c (hchild_fuel c hc)).1
      refine ⟨rfl, hadj, ?_⟩
      exact isContigWalk_append G hih ⟨rfl, adj_symm G hadj, rfl⟩
    have hseg_cov : ∀ c ∈ kids, ∀ x ∈ subtreeSet G hconn s c, x ∈ (seg c).map Prod.snd := by
      intro c hc x hx
      by_cases hxc : x = c
      · subst hxc
        simp [seg]
      · have hmem := (ih c (hchild_fuel c hc)).2.1 x (Finset.mem_erase.mpr ⟨hxc, hx⟩)
        simp only [seg, List.cons_append, List.map_cons, List.map_append, List.mem_cons,
          List.mem_append]
        exact Or.inr (Or.inl hmem)
    have hseg_len : ∀ c ∈ kids, (seg c).length = 2 * (subtreeSet G hconn s c).card := by
      intro c hc
      have hih := (ih c (hchild_fuel c hc)).2.2.1
      have hcard : ((subtreeSet G hconn s c).erase c).card + 1 = (subtreeSet G hconn s c).card :=
        Finset.card_erase_add_one (self_mem_subtreeSet G hconn s c)
      simp only [seg, List.cons_append, List.length_cons, List.length_append, List.length_nil]
      omega
    have hseg_sum : ∀ c ∈ kids,
        ((seg c).map (fun e => hitTime G hdeg hconn e.1 e.2)).sum =
          ∑ x ∈ subtreeSet G hconn s c, commuteTime G hdeg hconn (treeParent G hconn s x) x := by
      intro c hc
      classical
      rcases (Finset.mem_filter.mp hc).2 with ⟨_, hpc⟩
      have hih := (ih c (hchild_fuel c hc)).2.2.2
      have hsplit := (Finset.add_sum_erase (subtreeSet G hconn s c)
        (fun x => commuteTime G hdeg hconn (treeParent G hconn s x) x)
        (self_mem_subtreeSet G hconn s c)).symm
      rw [hsplit, hpc, ← hih]
      simp only [seg, List.cons_append, List.map_cons, List.map_append, List.map_nil,
        List.sum_cons, List.sum_append, List.sum_nil, commuteTime]
      ring
    -- Combine across `kids.toList` using `kids.nodup_toList` and disjointness of child subtrees.
    have hdisj : Set.PairwiseDisjoint (kids : Set (Fin n)) (subtreeSet G hconn s) := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact subtreeSet_disjoint_children G hconn s v hc₁ hc₂ hne
    have hwalk_all : ∀ ls : List (Fin n), (∀ c ∈ ls, c ∈ kids) →
        IsContigWalk G v v (ls.flatMap seg) := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons c rest ih_ls =>
        intro hall
        simp only [List.flatMap_cons]
        exact isContigWalk_append G
          (hseg_walk c (hall c (List.mem_cons_self ..)))
          (ih_ls fun y hy => hall y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hwalk_all kids.toList fun c hc => Finset.mem_toList.mp hc
    · intro x hx
      rw [subtreeSet_erase_eq_biUnion] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
      have hc_list : c ∈ kids.toList := Finset.mem_toList.mpr hc
      have hx_seg := hseg_cov c hc x hxc
      rw [List.mem_map] at hx_seg ⊢
      rcases hx_seg with ⟨e, he, rfl⟩
      exact ⟨e, List.mem_flatMap.mpr ⟨c, hc_list, he⟩, rfl⟩
    · rw [subtreeSet_erase_eq_biUnion, Finset.card_biUnion hdisj]
      change (kids.toList.flatMap seg).length = 2 * ∑ c ∈ kids, (subtreeSet G hconn s c).card
      rw [List.length_flatMap, Finset.mul_sum]
      calc
        (kids.toList.map (fun c => (seg c).length)).sum
            = (kids.toList.map (fun c => 2 * (subtreeSet G hconn s c).card)).sum := by
              congr 1
              refine List.map_congr_left fun c hc => hseg_len c (Finset.mem_toList.mp hc)
        _ = ∑ c ∈ kids, 2 * (subtreeSet G hconn s c).card := by
              simp
    · rw [subtreeSet_erase_eq_biUnion, Finset.sum_biUnion hdisj]
      change ((kids.toList.flatMap seg).map (fun e => hitTime G hdeg hconn e.1 e.2)).sum = _
      have hsum_flatMap : ∀ (ls : List (Fin n)),
          ((ls.flatMap seg).map (fun e => hitTime G hdeg hconn e.1 e.2)).sum =
            (ls.map (fun c => ((seg c).map (fun e => hitTime G hdeg hconn e.1 e.2)).sum)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons c rest ih_ls =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih_ls]
      rw [hsum_flatMap]
      calc
        (kids.toList.map (fun c =>
            ((seg c).map (fun e => hitTime G hdeg hconn e.1 e.2)).sum)).sum
            = (kids.toList.map (fun c =>
                ∑ x ∈ subtreeSet G hconn s c,
                  commuteTime G hdeg hconn (treeParent G hconn s x) x)).sum := by
              congr 1
              refine List.map_congr_left fun c hc => hseg_sum c (Finset.mem_toList.mp hc)
        _ = ∑ c ∈ kids, ∑ x ∈ subtreeSet G hconn s c,
              commuteTime G hdeg hconn (treeParent G hconn s x) x := by
              simp

/-- Full spanning-tree Euler tour of `G` starting and ending at root `s`. -/
noncomputable def eulerTour {n : Nat} (G : UndirGraph n) (hconn : IsConnected G) (s : Fin n) :
    List (Fin n × Fin n) :=
  eulerTourAux G hconn s (maxGraphDist G hconn s) s

/-- **Euler Tour Commute-Time Sum Bound (`eulerTour_hitTime_sum_le`):**
For every connected `UndirGraph n` with positive degrees and every root `s : Fin n`, `eulerTour`
is a closed contiguous walk of length `2 * (n - 1)` visiting every vertex other than `s` whose
sum of adjacent hitting times is at most `(n - 1) * numDarts G`. -/
theorem eulerTour_spec {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (s : Fin n) :
    let es := eulerTour G hconn s
    IsContigWalk G s s es ∧
    (∀ x : Fin n, x ≠ s → x ∈ es.map Prod.snd) ∧
    es.length = 2 * (n - 1) ∧
    (es.map (fun e => hitTime G hdeg hconn e.1 e.2)).sum ≤
      ((n - 1 : Nat) : ℚ) * (numDarts G : ℚ) := by
  have hspec := eulerTourAux_spec G hdeg hconn s (maxGraphDist G hconn s) s (by omega)
  rw [subtreeSet_root] at hspec
  have hcard : (Finset.univ.erase s).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
  refine ⟨hspec.1, fun x hxs => hspec.2.1 x (Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ x⟩), ?_, ?_⟩
  · dsimp only [eulerTour]; rw [hspec.2.2.1, hcard]
  · dsimp only [eulerTour]; rw [hspec.2.2.2]
    calc
      ∑ x ∈ Finset.univ.erase s, commuteTime G hdeg hconn (treeParent G hconn s x) x
          ≤ ∑ _x ∈ Finset.univ.erase s, (numDarts G : ℚ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact akllr79_edge_commute_le_two_m G hdeg hconn
              (treeParent_adj G hconn s (Finset.mem_erase.mp hx).1)
      _ = ((n - 1 : Nat) : ℚ) * (numDarts G : ℚ) := by
            simp [hcard, Finset.sum_const, nsmul_eq_mul]

end SpanningTreeEulerTour

/-! ## Section 2: Exact Cover Time, Waypoint Tours, and AKLLR Cover-Time Theorem -/

section ExactCoverTime

/-- Expected time for the simple random walk starting at `u` to visit the list of waypoints `W` in
sequential order. -/
noncomputable def waypointTourTime {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) : Fin n → List (Fin n) → ℚ
  | _, [] => 0
  | u, v :: rest => hitTime G hdeg hconn u v + waypointTourTime G hdeg hconn v rest

/-- Nonnegativity of `waypointTourTime`. -/
theorem waypointTourTime_nonneg {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (u : Fin n) (W : List (Fin n)) :
    0 ≤ waypointTourTime G hdeg hconn u W := by
  induction W generalizing u with
  | nil => simp [waypointTourTime]
  | cons v rest ih =>
    simp only [waypointTourTime]
    linarith [hitTime_nonneg G hdeg hconn u v, ih v]

/-- Along any contiguous walk `es` from `u` to `v`, `waypointTourTime u (es.map Prod.snd)` equals
the sum of `hitTime e.1 e.2` over `e ∈ es`. -/
theorem waypointTourTime_eq_sum_of_contigWalk {n : Nat} (G : UndirGraph n)
    (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G) :
    ∀ {u v : Fin n} (es : List (Fin n × Fin n)), IsContigWalk G u v es →
      waypointTourTime G hdeg hconn u (es.map Prod.snd) =
        (es.map (fun e => hitTime G hdeg hconn e.1 e.2)).sum
  | _, _, [], _ => rfl
  | u, v, (a, b) :: rest, h => by
    rcases h with ⟨rfl, _, hrest⟩
    simp only [List.map_cons, waypointTourTime, List.sum_cons]
    rw [waypointTourTime_eq_sum_of_contigWalk G hdeg hconn rest hrest]

private lemma card_sdiff_insert_lt {n : Nat} (S : Finset (Fin n)) {w : Fin n} (hw : w ∉ S) :
    (Finset.univ \ insert w S).card < (Finset.univ \ S).card := by
  refine Finset.card_lt_card ?_
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hx ⊢
    exact hx.2
  · intro heq
    have hw_in : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
    rw [← heq] at hw_in
    simp at hw_in

private lemma leak_of_ne_univ {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) {S : Finset (Fin n)} (hS : S ≠ Finset.univ) :
    ∀ x ∈ S, ∃ y, y ∉ S ∧ ChainReach (rwChain G hdeg) x y := by
  have hex : ∃ y : Fin n, y ∉ S := by
    by_contra hall
    push Not at hall
    apply hS
    ext y
    simp [hall y]
  rcases hex with ⟨y, hy⟩
  exact fun x _ => ⟨y, hy, rwChain_irreducible_of_connected G hdeg hconn x y⟩

/-- Downward-inductive definition of exact expected remaining cover time when `S` has already been
visited, parameterized by an upper bound `k ≥ (Finset.univ \ S).card`. -/
noncomputable def coverTimeByRem {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) : (k : Nat) → (S : Finset (Fin n)) → Fin n → ℚ
  | 0, _, _ => 0
  | k + 1, S, u =>
    if hS : S = Finset.univ then 0
    else
      let g : Fin n → ℚ := fun w => coverTimeByRem G hdeg hconn k (insert w S) w
      (Classical.choose <|
        exists_unique_harmonic_solution (rwChain G hdeg) S
          (leak_of_ne_univ G hdeg hconn hS) (fun _ => 1) g) u

/-- Independence of `coverTimeByRem` from the fuel parameter `k` once `(Finset.univ \ S).card ≤ k`. -/
theorem coverTimeByRem_indep {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) :
    ∀ (k₁ k₂ : Nat) (S : Finset (Fin n)),
      (Finset.univ \ S).card ≤ k₁ → (Finset.univ \ S).card ≤ k₂ →
      coverTimeByRem G hdeg hconn k₁ S = coverTimeByRem G hdeg hconn k₂ S := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ S h1 _
    have hS : S = Finset.univ := by
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h1)
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    cases k₂ with
    | zero => rfl
    | succ k₂ =>
      funext u
      simp [coverTimeByRem, hS]
  | succ k₁ ih =>
    intro k₂ S h1 h2
    by_cases hS : S = Finset.univ
    · cases k₂ with
      | zero => funext u; simp [coverTimeByRem, hS]
      | succ k₂ => funext u; simp [coverTimeByRem, hS]
    · have hpos : 0 < (Finset.univ \ S).card := by
        rw [Finset.card_pos]
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hS
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        let g₁ : Fin n → ℚ := fun w => coverTimeByRem G hdeg hconn k₁ (insert w S) w
        let g₂ : Fin n → ℚ := fun w => coverTimeByRem G hdeg hconn k₂ (insert w S) w
        have hg_eq : ∀ w, w ∉ S → g₁ w = g₂ w := by
          intro w hw
          have hlt := card_sdiff_insert_lt S hw
          exact congrFun (ih k₂ (insert w S) (by omega) (by omega)) w
        have hspec₁ := (Classical.choose_spec <|
          exists_unique_harmonic_solution (rwChain G hdeg) S
            (leak_of_ne_univ G hdeg hconn hS) (fun _ => 1) g₁).1
        have huniq₂ := (Classical.choose_spec <|
          exists_unique_harmonic_solution (rwChain G hdeg) S
            (leak_of_ne_univ G hdeg hconn hS) (fun _ => 1) g₂).2
        have heq_sol :
            Classical.choose (exists_unique_harmonic_solution (rwChain G hdeg) S
              (leak_of_ne_univ G hdeg hconn hS) (fun _ => 1) g₁) =
            Classical.choose (exists_unique_harmonic_solution (rwChain G hdeg) S
              (leak_of_ne_univ G hdeg hconn hS) (fun _ => 1) g₂) := by
          refine huniq₂ _ ⟨fun w hw => (hspec₁.1 w hw).trans (hg_eq w hw), hspec₁.2⟩
        funext u
        simp only [coverTimeByRem, hS, ↓reduceDIte]
        exact congrFun heq_sol u

/-- Exact expected remaining cover time starting at `u` when the set of already-visited vertices is
`S`. -/
noncomputable def coverTimeState {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (S : Finset (Fin n)) (u : Fin n) : ℚ :=
  coverTimeByRem G hdeg hconn n S u

/-- Exact expected cover time `Cover(G, s)` starting from vertex `s` (having initially visited
`{s}`). -/
noncomputable def coverTime {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (s : Fin n) : ℚ :=
  coverTimeState G hdeg hconn {s} s

private lemma card_sdiff_le_n {n : Nat} (S : Finset (Fin n)) :
    (Finset.univ \ S).card ≤ n := by
  calc
    (Finset.univ \ S).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card Finset.sdiff_subset
    _ = n := by simp

/-- When all vertices have been visited (`S = Finset.univ`), remaining cover time is `0`. -/
theorem coverTimeState_univ {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (u : Fin n) :
    coverTimeState G hdeg hconn Finset.univ u = 0 := by
  unfold coverTimeState
  rw [congrFun (coverTimeByRem_indep G hdeg hconn n 0 Finset.univ (by simp) (by simp)) u]
  rfl

/-- Boundary identification: for `w ∉ S`, `coverTimeState S w = coverTimeState (insert w S) w`. -/
theorem coverTimeState_notMem {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) {S : Finset (Fin n)} {w : Fin n} (hw : w ∉ S) :
    coverTimeState G hdeg hconn S w = coverTimeState G hdeg hconn (insert w S) w := by
  have hS : S ≠ Finset.univ := fun heq => hw (heq ▸ Finset.mem_univ w)
  have hle : (Finset.univ \ S).card ≤ n := card_sdiff_le_n S
  have hpos : 0 < (Finset.univ \ S).card := Finset.card_pos.mpr
    ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold coverTimeState
  rw [congrFun (coverTimeByRem_indep G hdeg hconn n (m + 1) S hle (by omega)) w]
  have hspec := (Classical.choose_spec <|
    exists_unique_harmonic_solution (rwChain G hdeg) S
      (leak_of_ne_univ G hdeg hconn hS) (fun _ => 1)
      (fun z => coverTimeByRem G hdeg hconn m (insert z S) z)).1
  have h1 : coverTimeByRem G hdeg hconn (m + 1) S w =
      coverTimeByRem G hdeg hconn m (insert w S) w := by
    simp only [coverTimeByRem, hS, ↓reduceDIte]
    exact hspec.1 w hw
  rw [h1]
  have hlt := card_sdiff_insert_lt S hw
  exact congrFun (coverTimeByRem_indep G hdeg hconn m n (insert w S) (by omega)
    (card_sdiff_le_n _)) w

/-- Exact one-step Markov recurrence for `coverTimeState` when `S ≠ Finset.univ` and `u ∈ S`. -/
theorem coverTimeState_step {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) {S : Finset (Fin n)} (hS : S ≠ Finset.univ)
    {u : Fin n} (hu : u ∈ S) :
    coverTimeState G hdeg hconn S u =
      1 + ∑ w : Fin n, rwProb G u w * coverTimeState G hdeg hconn (insert w S) w := by
  have hle : (Finset.univ \ S).card ≤ n := card_sdiff_le_n S
  have hpos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hS
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hemp] at this
    exact Finset.notMem_empty x this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hsol_eq : coverTimeState G hdeg hconn S = coverTimeByRem G hdeg hconn (m + 1) S :=
    coverTimeByRem_indep G hdeg hconn n (m + 1) S hle (by omega)
  have hspec := (Classical.choose_spec <|
    exists_unique_harmonic_solution (rwChain G hdeg) S
      (leak_of_ne_univ G hdeg hconn hS) (fun _ => 1)
      (fun z => coverTimeByRem G hdeg hconn m (insert z S) z)).1
  have hstep : coverTimeState G hdeg hconn S u =
      1 + ∑ w : Fin n, rwProb G u w * coverTimeState G hdeg hconn S w := by
    rw [hsol_eq]
    simp only [coverTimeByRem, hS, ↓reduceDIte]
    exact hspec.2 u hu
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ S
  · rw [Finset.insert_eq_of_mem hw]
  · rw [coverTimeState_notMem G hdeg hconn hw]

/-- Nonnegativity of `coverTimeState`. -/
theorem coverTimeState_nonneg {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) : ∀ (S : Finset (Fin n)) (u : Fin n),
    0 ≤ coverTimeState G hdeg hconn S u := by
  suffices h : ∀ (k : Nat) (S : Finset (Fin n)), (Finset.univ \ S).card ≤ k →
      ∀ u : Fin n, 0 ≤ coverTimeState G hdeg hconn S u from
    fun S u => h n S (card_sdiff_le_n S) u
  intro k
  induction k with
  | zero =>
    intro S h0 u
    have hS : S = Finset.univ := by
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      ext x; simp only [Finset.mem_univ, iff_true]; by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    rw [hS, coverTimeState_univ]
  | succ k ih =>
    intro S hk u
    by_cases hS : S = Finset.univ
    · rw [hS, coverTimeState_univ]
    · have hneg : ∀ x : Fin n, -coverTimeState G hdeg hconn S x ≤ 0 := by
        refine subharmonic_le_zero_of_leak (rwChain G hdeg) S
          (leak_of_ne_univ G hdeg hconn hS) (fun x => -coverTimeState G hdeg hconn S x) ?_ ?_
        · intro x hx
          rw [coverTimeState_notMem G hdeg hconn hx]
          have hlt := card_sdiff_insert_lt S hx
          linarith [ih (insert x S) (by omega) x]
        · intro x hx
          have hst := coverTimeState_step G hdeg hconn hS hx
          have hsum_eq :
              ∑ w : Fin n, rwProb G x w * (-coverTimeState G hdeg hconn S w) =
                -(∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S) w) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w ∈ S
            · rw [Finset.insert_eq_of_mem hw]; ring
            · rw [coverTimeState_notMem G hdeg hconn hw]; ring
          change -coverTimeState G hdeg hconn S x ≤
            ∑ w : Fin n, rwProb G x w * (-coverTimeState G hdeg hconn S w)
          rw [hsum_eq]
          linarith
      linarith [hneg u]

/-- Monotonicity of `coverTimeState` in the visited set: visiting more vertices only reduces
remaining expected cover time. -/
theorem coverTimeState_mono {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) :
    ∀ {S₁ S₂ : Finset (Fin n)}, S₁ ⊆ S₂ → ∀ u : Fin n,
      coverTimeState G hdeg hconn S₂ u ≤ coverTimeState G hdeg hconn S₁ u := by
  suffices h : ∀ (k : Nat) (S₁ S₂ : Finset (Fin n)), (Finset.univ \ S₁).card ≤ k → S₁ ⊆ S₂ →
      ∀ u : Fin n, coverTimeState G hdeg hconn S₂ u ≤ coverTimeState G hdeg hconn S₁ u from
    fun {S₁ S₂} hsub u => h n S₁ S₂ (card_sdiff_le_n S₁) hsub u
  intro k
  induction k with
  | zero =>
    intro S₁ S₂ h0 hsub u
    have hS₁ : S₁ = Finset.univ := by
      have hemp : Finset.univ \ S₁ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      ext x; simp only [Finset.mem_univ, iff_true]; by_contra hx
      have : x ∈ Finset.univ \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    have hS₂ : S₂ = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x => hsub (hS₁ ▸ Finset.mem_univ x)
    rw [hS₁, hS₂, coverTimeState_univ]
  | succ k ih =>
    intro S₁ S₂ hk hsub u
    by_cases hS₁ : S₁ = Finset.univ
    · have hS₂ : S₂ = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun x => hsub (hS₁ ▸ Finset.mem_univ x)
      rw [hS₁, hS₂, coverTimeState_univ]
    · have hdiff : ∀ x : Fin n,
          coverTimeState G hdeg hconn S₂ x - coverTimeState G hdeg hconn S₁ x ≤ 0 := by
        refine subharmonic_le_zero_of_leak (rwChain G hdeg) S₁
          (leak_of_ne_univ G hdeg hconn hS₁)
          (fun x => coverTimeState G hdeg hconn S₂ x - coverTimeState G hdeg hconn S₁ x) ?_ ?_
        · intro x hx
          rw [coverTimeState_notMem G hdeg hconn hx]
          have hlt := card_sdiff_insert_lt S₁ hx
          have hsub' : insert x S₁ ⊆ insert x S₂ := Finset.insert_subset_insert x hsub
          have h2 : coverTimeState G hdeg hconn S₂ x =
              coverTimeState G hdeg hconn (insert x S₂) x := by
            by_cases hx2 : x ∈ S₂
            · rw [Finset.insert_eq_of_mem hx2]
            · exact coverTimeState_notMem G hdeg hconn hx2
          rw [h2]
          linarith [ih (insert x S₁) (insert x S₂) (by omega) hsub' x]
        · intro x hx
          by_cases hS₂ : S₂ = Finset.univ
          · -- Since `S₂ = univ`, `coverTimeState S₂ = 0`, so on `S₁` the difference
            -- `-coverTimeState S₁` is subharmonic.
            have hst1 := coverTimeState_step G hdeg hconn hS₁ hx
            have hsum_eq :
                ∑ w : Fin n, rwProb G x w *
                    (coverTimeState G hdeg hconn S₂ w - coverTimeState G hdeg hconn S₁ w) =
                  -(∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S₁) w) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [hS₂, coverTimeState_univ]
              by_cases hw : w ∈ S₁
              · rw [Finset.insert_eq_of_mem hw]; ring
              · rw [coverTimeState_notMem G hdeg hconn hw]; ring
            change coverTimeState G hdeg hconn S₂ x - coverTimeState G hdeg hconn S₁ x ≤
              ∑ w : Fin n, rwProb G x w *
                (coverTimeState G hdeg hconn S₂ w - coverTimeState G hdeg hconn S₁ w)
            rw [hsum_eq, hS₂, coverTimeState_univ]
            linarith
          · have hst1 := coverTimeState_step G hdeg hconn hS₁ hx
            have hst2 := coverTimeState_step G hdeg hconn hS₂ (hsub hx)
            change coverTimeState G hdeg hconn S₂ x - coverTimeState G hdeg hconn S₁ x ≤
              ∑ w : Fin n, rwProb G x w *
                (coverTimeState G hdeg hconn S₂ w - coverTimeState G hdeg hconn S₁ w)
            have hsum_eq :
                ∑ w : Fin n, rwProb G x w *
                    (coverTimeState G hdeg hconn S₂ w - coverTimeState G hdeg hconn S₁ w) =
                  (∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S₂) w) -
                  (∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S₁) w) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              have h1 : coverTimeState G hdeg hconn S₁ w =
                  coverTimeState G hdeg hconn (insert w S₁) w := by
                by_cases hw : w ∈ S₁
                · rw [Finset.insert_eq_of_mem hw]
                · exact coverTimeState_notMem G hdeg hconn hw
              have h2 : coverTimeState G hdeg hconn S₂ w =
                  coverTimeState G hdeg hconn (insert w S₂) w := by
                by_cases hw : w ∈ S₂
                · rw [Finset.insert_eq_of_mem hw]
                · exact coverTimeState_notMem G hdeg hconn hw
              rw [h1, h2]
              ring
            rw [hsum_eq, hst1, hst2]
            linarith
      linarith [hdiff u]

/-- **Waypoint-Tour Domination (`coverTimeState_le_waypointTour`):**
If every unvisited vertex outside `S` appears in the waypoint list `W`, then the exact remaining
cover time `coverTimeState S u` is bounded above by `waypointTourTime u W`. -/
theorem coverTimeState_le_waypointTour {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) :
    ∀ (W : List (Fin n)) (S : Finset (Fin n)) (u : Fin n),
      u ∈ S → (∀ x : Fin n, x ∉ S → x ∈ W) →
      coverTimeState G hdeg hconn S u ≤ waypointTourTime G hdeg hconn u W := by
  intro W
  induction W with
  | nil =>
    intro S u _ hcov
    have hS : S = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact List.not_mem_nil (hcov x hx)
    rw [hS, coverTimeState_univ, waypointTourTime]
  | cons v rest ih =>
    intro S u huS hcov
    let f : Fin n → ℚ := fun x =>
      coverTimeState G hdeg hconn (insert x S) x -
        (hitTime G hdeg hconn x v + waypointTourTime G hdeg hconn v rest)
    let T : Finset (Fin n) := Finset.univ.filter (fun x => x ≠ v ∧ insert x S ≠ Finset.univ)
    have hT_leak : ∀ x ∈ T, ∃ y, y ∉ T ∧ ChainReach (rwChain G hdeg) x y := by
      intro x _
      refine ⟨v, ?_, rwChain_irreducible_of_connected G hdeg hconn x v⟩
      simp [T]
    have hf_le : ∀ x : Fin n, f x ≤ 0 := by
      refine subharmonic_le_zero_of_leak (rwChain G hdeg) T hT_leak f ?_ ?_
      · intro x hx
        by_cases hxv : x = v
        · subst hxv
          dsimp only [f]
          rw [hitTime_self G hdeg hconn x, zero_add]
          have hcov' : ∀ y : Fin n, y ∉ insert x S → y ∈ rest := by
            intro y hy
            have hyS : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
            have hyx : y ≠ x := fun h => hy (h ▸ Finset.mem_insert_self x S)
            rcases List.mem_cons.mp (hcov y hyS) with rfl | hrest
            · exact absurd rfl hyx
            · exact hrest
          linarith [ih (insert x S) x (Finset.mem_insert_self x S) hcov']
        · have huniv : insert x S = Finset.univ := by
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hne⟩)
          dsimp only [f]
          rw [huniv, coverTimeState_univ]
          linarith [hitTime_nonneg G hdeg hconn x v, waypointTourTime_nonneg G hdeg hconn v rest]
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxv, hne⟩
        have hst := coverTimeState_step G hdeg hconn hne (Finset.mem_insert_self x S)
        have hhit := hitTime_step G hdeg hconn hxv
        have hrow : ∑ w : Fin n, rwProb G x w = 1 := (rwChain G hdeg).row_sum x
        have hmono_sum :
            ∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w (insert x S)) w ≤
            ∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S) w := by
          refine Finset.sum_le_sum fun w _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ ((rwChain G hdeg).nonneg x w)
          exact coverTimeState_mono G hdeg hconn
            (Finset.insert_subset_insert w (Finset.subset_insert x S)) w
        have hrhs :
            ∑ w : Fin n, rwProb G x w * f w =
              (∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S) w) -
              (∑ w : Fin n, rwProb G x w * hitTime G hdeg hconn w v) -
              waypointTourTime G hdeg hconn v rest := by
          dsimp only [f]
          calc
            ∑ w : Fin n, rwProb G x w *
                (coverTimeState G hdeg hconn (insert w S) w -
                  (hitTime G hdeg hconn w v + waypointTourTime G hdeg hconn v rest))
                = ∑ w : Fin n,
                    (rwProb G x w * coverTimeState G hdeg hconn (insert w S) w -
                     rwProb G x w * hitTime G hdeg hconn w v -
                     rwProb G x w * waypointTourTime G hdeg hconn v rest) := by
                  refine Finset.sum_congr rfl fun w _ => by ring
            _ = (∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S) w) -
                (∑ w : Fin n, rwProb G x w * hitTime G hdeg hconn w v) -
                (∑ w : Fin n, rwProb G x w * waypointTourTime G hdeg hconn v rest) := by
                  simp only [Finset.sum_sub_distrib]
            _ = (∑ w : Fin n, rwProb G x w * coverTimeState G hdeg hconn (insert w S) w) -
                (∑ w : Fin n, rwProb G x w * hitTime G hdeg hconn w v) -
                (∑ w : Fin n, rwProb G x w) * waypointTourTime G hdeg hconn v rest := by
                  rw [Finset.sum_mul]
            _ = _ := by rw [hrow, one_mul]
        change f x ≤ ∑ w : Fin n, rwProb G x w * f w
        rw [hrhs]
        dsimp only [f]
        linarith
    have hfu := hf_le u
    dsimp only [f] at hfu
    rw [Finset.insert_eq_of_mem huS] at hfu
    simpa [waypointTourTime] using sub_nonpos.mp hfu

/-- **AKLLR (1979) Spanning-Tree Cover-Time Theorem (`akllr79_cover_time_le`):**
For every connected `n`-vertex undirected graph `G` with positive vertex degrees and every start
vertex `s : Fin n`, the expected cover time satisfies
`coverTime G hdeg hconn s ≤ (n - 1) * numDarts G`. -/
theorem akllr79_cover_time_le {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (s : Fin n) :
    coverTime G hdeg hconn s ≤ ((n - 1 : Nat) : ℚ) * (numDarts G : ℚ) := by
  obtain ⟨hwalk, hcov, _, hsum⟩ := eulerTour_spec G hdeg hconn s
  have hdom : coverTime G hdeg hconn s ≤
      waypointTourTime G hdeg hconn s ((eulerTour G hconn s).map Prod.snd) := by
    refine coverTimeState_le_waypointTour G hdeg hconn _ {s} s (Finset.mem_singleton_self s) ?_
    intro x hx
    exact hcov x (fun h => hx (Finset.mem_singleton.mpr h))
  rw [waypointTourTime_eq_sum_of_contigWalk G hdeg hconn _ hwalk] at hdom
  exact le_trans hdom hsum

/-- Fixed-point-free graph cover-time bound: `coverTime G s ≤ 2 * |E| * (n - 1)`. -/
theorem akllr79_cover_time_le_two_m_mul_n_sub_one {n : Nat} (G : UndirGraph n)
    (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G) (hfpf : IsFixedPointFree G) (s : Fin n) :
    coverTime G hdeg hconn s ≤ 2 * (numEdges G : ℚ) * ((n - 1 : Nat) : ℚ) := by
  have h := akllr79_cover_time_le G hdeg hconn s
  have he : (2 * (numEdges G : ℚ)) = (numDarts G : ℚ) := by
    exact_mod_cast two_mul_numEdges_eq_numDarts G hfpf
  rw [← he] at h
  linarith

/-- Simple graph cubic cover-time bound: `coverTime G s ≤ n * (n - 1)^2 < n^3` (for `n ≥ 1`). -/
theorem akllr79_simple_cover_time_lt_cube {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (hs : IsSimple G) (s : Fin n) :
    coverTime G hdeg hconn s ≤ (n : ℚ) * ((n - 1 : Nat) : ℚ) ^ 2 ∧
    coverTime G hdeg hconn s < (n : ℚ) ^ 3 := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ s))
  have hcov := akllr79_cover_time_le G hdeg hconn s
  have hD : (numDarts G : ℚ) ≤ (n : ℚ) * ((n - 1 : Nat) : ℚ) := by
    exact_mod_cast numDarts_le_of_isSimple G hs
  have hle : coverTime G hdeg hconn s ≤ (n : ℚ) * ((n - 1 : Nat) : ℚ) ^ 2 := by
    have hnn : (0 : ℚ) ≤ ((n - 1 : Nat) : ℚ) := by positivity
    calc
      coverTime G hdeg hconn s ≤ ((n - 1 : Nat) : ℚ) * (numDarts G : ℚ) := hcov
      _ ≤ ((n - 1 : Nat) : ℚ) * ((n : ℚ) * ((n - 1 : Nat) : ℚ)) :=
            mul_le_mul_of_nonneg_left hD hnn
      _ = (n : ℚ) * ((n - 1 : Nat) : ℚ) ^ 2 := by ring
  refine ⟨hle, ?_⟩
  have hlt_nat : n * (n - 1) ^ 2 < n ^ 3 := by
    have h1 : (n - 1) ^ 2 < n ^ 2 := by
      have : n - 1 < n := by omega
      nlinarith
    have : n * (n - 1) ^ 2 < n * n ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    simpa [pow_succ, pow_two, mul_assoc] using this
  have hlt_q : (n : ℚ) * ((n - 1 : Nat) : ℚ) ^ 2 < (n : ℚ) ^ 3 := by exact_mod_cast hlt_nat
  linarith

/-- `PortGraph n d` cover-time bound: `coverTime G.toUndirGraph s ≤ d * n * (n - 1)`. -/
theorem portGraph_cover_time_le {n d : Nat} (G : PortGraph n d) (hd : 0 < d)
    (hconn : G.IsConnected) (s : Fin n) :
    coverTime G.toUndirGraph (fun _ => hd) hconn s ≤
      (d : ℚ) * (n : ℚ) * ((n - 1 : Nat) : ℚ) := by
  have h := akllr79_cover_time_le G.toUndirGraph (fun _ => hd) hconn s
  have hD : (numDarts G.toUndirGraph : ℚ) = (n : ℚ) * (d : ℚ) := by
    rw [PortGraph.numDarts_toUndirGraph]; push_cast; rfl
  rw [hD] at h
  linarith

end ExactCoverTime

/-! ## Section 3: Finite-Horizon Survival, Markov Amplification, and Polynomial UTS Existence -/

section UTSExistence

/-- Exact finite-horizon probability that an `L`-step simple random walk starting at `u` (having
already visited `S`) fails to visit all vertices of `G`. -/
def qCov {n : Nat} (G : UndirGraph n) : Nat → Finset (Fin n) → Fin n → ℚ
  | 0, S, _ => if S = Finset.univ then 0 else 1
  | L + 1, S, u =>
    if S = Finset.univ then 0
    else ∑ w : Fin n, rwProb G u w * qCov G L (insert w S) w

/-- Nonnegativity of `qCov`. -/
theorem qCov_nonneg {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) :
    ∀ (L : Nat) (S : Finset (Fin n)) (u : Fin n), 0 ≤ qCov G L S u
  | 0, S, _ => by dsimp only [qCov]; split_ifs <;> norm_num
  | L + 1, S, u => by
    dsimp only [qCov]
    split_ifs
    · norm_num
    · exact Finset.sum_nonneg fun w _ =>
        mul_nonneg ((rwChain G hdeg).nonneg u w) (qCov_nonneg G hdeg L (insert w S) w)

/-- `qCov G L S u ≤ 1`. -/
theorem qCov_le_one {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) :
    ∀ (L : Nat) (S : Finset (Fin n)) (u : Fin n), qCov G L S u ≤ 1
  | 0, S, _ => by dsimp only [qCov]; split_ifs <;> norm_num
  | L + 1, S, u => by
    dsimp only [qCov]
    split_ifs
    · norm_num
    · calc
        ∑ w : Fin n, rwProb G u w * qCov G L (insert w S) w
            ≤ ∑ w : Fin n, rwProb G u w * 1 :=
              Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_left (qCov_le_one G hdeg L _ w) ((rwChain G hdeg).nonneg u w)
        _ = 1 := by
              have hrow : ∑ w : Fin n, rwProb G u w = 1 := (rwChain G hdeg).row_sum u
              simpa using hrow

/-- Survival probability `qCov` is non-increasing in the step horizon `L`. -/
theorem qCov_succ_le {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) :
    ∀ (L : Nat) (S : Finset (Fin n)) (u : Fin n), qCov G (L + 1) S u ≤ qCov G L S u
  | 0, S, u => by
    dsimp only [qCov]
    split_ifs
    · rfl
    · calc
        ∑ w : Fin n, rwProb G u w * (if insert w S = Finset.univ then 0 else 1)
            ≤ ∑ w : Fin n, rwProb G u w * 1 := by
              refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
                ((rwChain G hdeg).nonneg u w)
              split_ifs <;> norm_num
        _ = 1 := by
              have hrow : ∑ w : Fin n, rwProb G u w = 1 := (rwChain G hdeg).row_sum u
              simpa using hrow
  | L + 1, S, u => by
    dsimp only [qCov]
    split_ifs
    · rfl
    · exact Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (qCov_succ_le G hdeg L (insert w S) w)
          ((rwChain G hdeg).nonneg u w)

/-- Antitonicity of `qCov` in the horizon `k ≤ L`. -/
theorem qCov_antitone {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    {k L : Nat} (h : k ≤ L) (S : Finset (Fin n)) (u : Fin n) :
    qCov G L S u ≤ qCov G k S u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih => exact le_trans (qCov_succ_le G hdeg (k + d) S u) (ih (Nat.le_add_right k d))

/-- Tail-sum bound: the truncated sum `∑ k < L, qCov G k S u` is at most the exact cover time
`coverTimeState G hdeg hconn S u` for every `u ∈ S`. -/
theorem sum_qCov_le_coverTimeState {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) :
    ∀ (L : Nat) (S : Finset (Fin n)) (u : Fin n), u ∈ S →
      ∑ k ∈ Finset.range L, qCov G k S u ≤ coverTimeState G hdeg hconn S u
  | 0, S, u, _ => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact coverTimeState_nonneg G hdeg hconn S u
  | L + 1, S, u, hu => by
    by_cases hS : S = Finset.univ
    · subst hS
      rw [coverTimeState_univ]
      have hzero : ∀ k ∈ Finset.range (L + 1), qCov G k Finset.univ u = 0 := by
        intro k _
        cases k <;> simp [qCov]
      rw [Finset.sum_eq_zero hzero]
    · rw [Finset.sum_range_succ', coverTimeState_step G hdeg hconn hS hu]
      have h0 : qCov G 0 S u = 1 := by simp [qCov, hS]
      rw [h0]
      have htail :
          ∑ k ∈ Finset.range L, qCov G (k + 1) S u =
            ∑ w : Fin n, rwProb G u w * ∑ k ∈ Finset.range L, qCov G k (insert w S) w := by
        calc
          ∑ k ∈ Finset.range L, qCov G (k + 1) S u
              = ∑ k ∈ Finset.range L, ∑ w : Fin n, rwProb G u w * qCov G k (insert w S) w := by
                refine Finset.sum_congr rfl fun k _ => by simp [qCov, hS]
          _ = ∑ w : Fin n, ∑ k ∈ Finset.range L, rwProb G u w * qCov G k (insert w S) w :=
                Finset.sum_comm
          _ = ∑ w : Fin n, rwProb G u w * ∑ k ∈ Finset.range L, qCov G k (insert w S) w := by
                refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      rw [htail]
      have hle :
          ∑ w : Fin n, rwProb G u w * ∑ k ∈ Finset.range L, qCov G k (insert w S) w ≤
            ∑ w : Fin n, rwProb G u w * coverTimeState G hdeg hconn (insert w S) w := by
        refine Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left
            (sum_qCov_le_coverTimeState G hdeg hconn L (insert w S) w (Finset.mem_insert_self w S))
            ((rwChain G hdeg).nonneg u w)
      linarith

/-- **Finite-Horizon Markov Inequality for Cover Time (`markov_qCov`):**
`L * qCov G L S u ≤ coverTimeState G hdeg hconn S u` for every `L : Nat` and `u ∈ S`. -/
theorem markov_qCov {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (L : Nat) (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S) :
    (L : ℚ) * qCov G L S u ≤ coverTimeState G hdeg hconn S u := by
  calc
    (L : ℚ) * qCov G L S u = ∑ _k ∈ Finset.range L, qCov G L S u := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range L, qCov G k S u :=
      Finset.sum_le_sum fun k hk =>
        qCov_antitone G hdeg (le_of_lt (Finset.mem_range.mp hk)) S u
    _ ≤ coverTimeState G hdeg hconn S u := sum_qCov_le_coverTimeState G hdeg hconn L S u hu

/-- Number of length-`L` port sequences failing to cover `Finset.univ` from `u` with prior visited
set `S`. -/
def failCoverCount {n d : Nat} (G : PortGraph n d) (L : Nat) (S : Finset (Fin n)) (u : Fin n) :
    Nat :=
  (Finset.univ.filter fun w : Fin L → Fin d =>
    S ∪ G.visitedPort u (List.ofFn w) ≠ Finset.univ).card

/-- Exact rational fraction of length-`L` port sequences failing to cover `Finset.univ`. -/
def failCoverProb {n d : Nat} (G : PortGraph n d) (L : Nat) (S : Finset (Fin n)) (u : Fin n) :
    ℚ :=
  (failCoverCount G L S u : ℚ) / ((d : ℚ) ^ L)

private def splitFirstEquiv {d L : Nat} : (Fin (L + 1) → Fin d) ≃ Fin d × (Fin L → Fin d) where
  toFun := fun w => (w 0, fun i => w i.succ)
  invFun := fun p => Fin.cons p.1 p.2
  left_inv := fun w => by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv := fun ⟨p, r⟩ => by
    ext
    · simp
    · simp

/-- Exact combinatorial identity: for any `PortGraph n d` (`0 < d`) and `u ∈ S`, `failCoverProb`
over uniform length-`L` port words equals the Markov survival probability `qCov`. -/
theorem failCoverProb_eq_qCov {n d : Nat} (G : PortGraph n d) (hd : 0 < d) :
    ∀ (L : Nat) (S : Finset (Fin n)) (u : Fin n), u ∈ S →
      failCoverProb G L S u = qCov G.toUndirGraph L S u
  | 0, S, u, hu => by
    unfold failCoverProb failCoverCount qCov
    have hcard :
        (Finset.univ.filter fun w : Fin 0 → Fin d =>
          S ∪ G.visitedPort u (List.ofFn w) ≠ Finset.univ).card =
          if S = Finset.univ then 0 else 1 := by
      have hset : ∀ w : Fin 0 → Fin d, S ∪ G.visitedPort u (List.ofFn w) = S := by
        intro w
        have hnil : List.ofFn w = [] := by simp
        rw [hnil, PortGraph.visitedPort]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (fun hxu => hxu ▸ hu), Or.inl⟩
      split_ifs with hS
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _
        simp [hset w, hS]
      · have hall : Finset.univ.filter (fun w : Fin 0 → Fin d =>
            S ∪ G.visitedPort u (List.ofFn w) ≠ Finset.univ) = Finset.univ := by
          ext w
          rw [Finset.mem_filter, hset w]
          simp [hS]
        rw [hall, Finset.card_univ]
        simp
    rw [hcard]
    split_ifs <;> simp
  | L + 1, S, u, hu => by
    by_cases hS : S = Finset.univ
    · subst hS
      unfold failCoverProb failCoverCount qCov
      have hemp : (Finset.univ.filter fun w : Fin (L + 1) → Fin d =>
          Finset.univ ∪ G.visitedPort u (List.ofFn w) ≠ Finset.univ).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _
        simp
      rw [hemp]
      simp
    · have hrec :
          failCoverCount G (L + 1) S u =
            ∑ p : Fin d, failCoverCount G L (insert (G.stepPort u p) S) (G.stepPort u p) := by
        unfold failCoverCount
        have hbij :
            (Finset.univ.filter fun w : Fin (L + 1) → Fin d =>
              S ∪ G.visitedPort u (List.ofFn w) ≠ Finset.univ).card =
            (Finset.univ.filter fun pr : Fin d × (Fin L → Fin d) =>
              insert (G.stepPort u pr.1) S ∪ G.visitedPort (G.stepPort u pr.1) (List.ofFn pr.2) ≠
                Finset.univ).card := by
          refine Finset.card_bij (fun w _ => splitFirstEquiv w) ?_ ?_ ?_
          · intro w hw
            have hne := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hof : List.ofFn w = w 0 :: List.ofFn (fun i : Fin L => w i.succ) :=
              List.ofFn_succ (f := w)
            rw [hof, PortGraph.visitedPort] at hne
            have heq_set :
                S ∪ insert u (G.visitedPort (G.stepPort u (w 0))
                    (List.ofFn (fun i : Fin L => w i.succ))) =
                insert (G.stepPort u (w 0)) S ∪
                  G.visitedPort (G.stepPort u (w 0))
                    (List.ofFn (fun i : Fin L => w i.succ)) := by
              ext x
              simp only [Finset.mem_union, Finset.mem_insert]
              constructor
              · rintro (hx | rfl | hx)
                · exact Or.inl (Or.inr hx)
                · exact Or.inl (Or.inr hu)
                · exact Or.inr hx
              · rintro ((rfl | hx) | hx)
                · exact Or.inr (Or.inr (G.self_mem_visitedPort _ _))
                · exact Or.inl hx
                · exact Or.inr (Or.inr hx)
            simpa [splitFirstEquiv, heq_set] using hne
          · intro w₁ _ w₂ _ h
            exact splitFirstEquiv.injective h
          · intro pr hpr
            refine ⟨splitFirstEquiv.symm pr, ?_, splitFirstEquiv.apply_symm_apply pr⟩
            have hne := (Finset.mem_filter.mp hpr).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hof : List.ofFn (splitFirstEquiv.symm pr) = pr.1 :: List.ofFn pr.2 := by
              rw [List.ofFn_succ]
              simp [splitFirstEquiv]
            rw [hof, PortGraph.visitedPort]
            have heq_set :
                S ∪ insert u (G.visitedPort (G.stepPort u pr.1) (List.ofFn pr.2)) =
                insert (G.stepPort u pr.1) S ∪
                  G.visitedPort (G.stepPort u pr.1) (List.ofFn pr.2) := by
              ext x
              simp only [Finset.mem_union, Finset.mem_insert]
              constructor
              · rintro (hx | rfl | hx)
                · exact Or.inl (Or.inr hx)
                · exact Or.inl (Or.inr hu)
                · exact Or.inr hx
              · rintro ((rfl | hx) | hx)
                · exact Or.inr (Or.inr (G.self_mem_visitedPort _ _))
                · exact Or.inl hx
                · exact Or.inr (Or.inr hx)
            rw [heq_set]
            exact hne
        rw [hbij]
        have hprod :
            (Finset.univ.filter fun pr : Fin d × (Fin L → Fin d) =>
              insert (G.stepPort u pr.1) S ∪ G.visitedPort (G.stepPort u pr.1) (List.ofFn pr.2) ≠
                Finset.univ) =
            ((Finset.univ : Finset (Fin d)).sigma (fun p =>
              Finset.univ.filter fun r : Fin L → Fin d =>
                insert (G.stepPort u p) S ∪ G.visitedPort (G.stepPort u p) (List.ofFn r) ≠
                  Finset.univ)).map
              ⟨fun s => (s.1, s.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by cases h; rfl⟩ := by
          ext ⟨p, r⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_sigma, Function.Embedding.coeFn_mk]
          constructor
          · intro h; exact ⟨⟨p, r⟩, h, rfl⟩
          · rintro ⟨⟨a, b⟩, hb, heq⟩
            cases heq
            exact hb
        rw [hprod, Finset.card_map, Finset.card_sigma]
      have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      unfold failCoverProb
      rw [hrec]
      push_cast
      rw [pow_succ, ← div_div, Finset.sum_div]
      have hih_sum :
          (∑ p : Fin d, (failCoverCount G L (insert (G.stepPort u p) S) (G.stepPort u p) : ℚ) /
              (d : ℚ) ^ L) / (d : ℚ) =
          (∑ p : Fin d, qCov G.toUndirGraph L (insert (G.stepPort u p) S) (G.stepPort u p)) /
            (d : ℚ) := by
        congr 1
        refine Finset.sum_congr rfl fun p _ =>
          failCoverProb_eq_qCov G hd L (insert (G.stepPort u p) S) (G.stepPort u p)
            (Finset.mem_insert_self _ _)
      rw [hih_sum]
      simp only [qCov, hS, ↓reduceIte]
      have havg := sum_rwProb_mul G.toUndirGraph u
        (fun w => qCov G.toUndirGraph L (insert w S) w)
      exact havg.symm

/-- Single-block walk length `L₀ = 4 * d * n * (n - 1)` from AKLLR (1979). -/
def utsBlockLen (n d : Nat) : Nat := 4 * d * n * (n - 1)

/-- **Single-Block Markov Guarantee (`portGraph_failCover_le_half`):**
For every connected `d`-regular `PortGraph n d` (`0 < d`), every start vertex `s : Fin n`, and
any horizon `L ≥ 2 * d * n * (n - 1)` (in particular `L = utsBlockLen n d`), at most half of all
length-`L` port sequences fail to visit every vertex of `G`. -/
theorem portGraph_failCover_le_half {n d : Nat} (G : PortGraph n d) (hd : 0 < d)
    (hconn : G.IsConnected) (s : Fin n) {L : Nat} (hL : 2 * d * n * (n - 1) ≤ L) :
    2 * failCoverCount G L {s} s ≤ d ^ L := by
  by_cases hn1 : n ≤ 1
  · have huniv : ({s} : Finset (Fin n)) = Finset.univ := by
      ext x
      simp only [Finset.mem_singleton, Finset.mem_univ, iff_true]
      exact Fin.ext (by omega)
    have h0 : failCoverCount G L {s} s = 0 := by
      unfold failCoverCount
      rw [huniv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _; simp
    rw [h0]; simp
  · have hLpos : 0 < L := by
      have h1 : 2 * d * n * (n - 1) > 0 := by
        have hn2 : 2 ≤ n := by omega
        have hnm : 1 ≤ n - 1 := by omega
        positivity
      omega
    have hprob_eq := failCoverProb_eq_qCov G hd L {s} s (Finset.mem_singleton_self s)
    have hmark := markov_qCov G.toUndirGraph (fun _ => hd) hconn L {s} s
      (Finset.mem_singleton_self s)
    have hcov := portGraph_cover_time_le G hd hconn s
    have hLq : (2 : ℚ) * ((d : ℚ) * (n : ℚ) * ((n - 1 : Nat) : ℚ)) ≤ (L : ℚ) := by
      have hcast : ((2 * d * n * (n - 1) : Nat) : ℚ) ≤ (L : ℚ) := Nat.cast_le.mpr hL
      have heq : ((2 * d * n * (n - 1) : Nat) : ℚ) =
          (2 : ℚ) * ((d : ℚ) * (n : ℚ) * ((n - 1 : Nat) : ℚ)) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        ring
      linarith
    have hfail_le : failCoverProb G L {s} s ≤ 1 / 2 := by
      rw [hprob_eq]
      have hLpos_q : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hLpos
      have hmark' : (L : ℚ) * qCov G.toUndirGraph L {s} s ≤
          coverTime G.toUndirGraph (fun _ => hd) hconn s := hmark
      have hbound : (L : ℚ) * qCov G.toUndirGraph L {s} s ≤ (L : ℚ) * (1 / 2) := by
        linarith
      nlinarith
    unfold failCoverProb at hfail_le
    have hdL_pos : (0 : ℚ) < (d : ℚ) ^ L := by positivity
    rw [div_le_iff₀ hdL_pos] at hfail_le
    have hq : ((2 * failCoverCount G L {s} s : Nat) : ℚ) ≤ ((d ^ L : Nat) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hq

private def splitAddEquiv {d a b : Nat} :
    (Fin (a + b) → Fin d) ≃ (Fin a → Fin d) × (Fin b → Fin d) where
  toFun := fun w => (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨a + j.1, by omega⟩)
  invFun := fun p i =>
    if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  left_inv := fun w => by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv := fun ⟨p, q⟩ => by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (a + i.1 < a) := by omega
      simp [hnot]

private theorem ofFn_splitAddEquiv_symm {d a b : Nat}
    (p : Fin a → Fin d) (q : Fin b → Fin d) :
    List.ofFn (splitAddEquiv.symm (p, q)) = List.ofFn p ++ List.ofFn q := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, splitAddEquiv,
      Equiv.coe_fn_symm_mk]

/-- **Independent Block Amplification (`failCoverCount_mul_le`):**
If every start vertex has single-block failure rate `≤ 1/2` over `L₀` steps, then concatenating
`k` independent blocks of length `L₀` reduces the failure rate to `≤ 2⁻ᵏ`. -/
theorem failCoverCount_mul_le {n d : Nat} (G : PortGraph n d) (L₀ : Nat)
    (hblock : ∀ s : Fin n, 2 * failCoverCount G L₀ {s} s ≤ d ^ L₀) :
    ∀ (k : Nat) (s : Fin n), 2 ^ k * failCoverCount G (k * L₀) {s} s ≤ d ^ (k * L₀)
  | 0, s => by
    simp only [pow_zero, Nat.zero_mul, one_mul]
    calc
      failCoverCount G 0 {s} s ≤ (Finset.univ : Finset (Fin 0 → Fin d)).card :=
        Finset.card_filter_le _ _
      _ = 1 := by simp
  | k + 1, s => by
    have hsplit_len : (k + 1) * L₀ = k * L₀ + L₀ := Nat.succ_mul k L₀
    -- Count failing words of length `k * L₀ + L₀` via prefix-suffix decomposition.
    have hstep_cnt :
        failCoverCount G (k * L₀ + L₀) {s} s ≤
          ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Fin (k * L₀) → Fin d =>
              ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn w₁) ≠ Finset.univ),
            failCoverCount G L₀ {G.walkPort s (List.ofFn w₁)} (G.walkPort s (List.ofFn w₁)) := by
      let badAll := Finset.univ.filter fun w : Fin (k * L₀ + L₀) → Fin d =>
        ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn w) ≠ Finset.univ
      let badPref := Finset.univ.filter fun w₁ : Fin (k * L₀) → Fin d =>
        ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn w₁) ≠ Finset.univ
      let pairs := badPref.sigma fun w₁ =>
        Finset.univ.filter fun w₂ : Fin L₀ → Fin d =>
          ({G.walkPort s (List.ofFn w₁)} : Finset (Fin n)) ∪
            G.visitedPort (G.walkPort s (List.ofFn w₁)) (List.ofFn w₂) ≠ Finset.univ
      have hcard_pairs : pairs.card =
          ∑ w₁ ∈ badPref,
            failCoverCount G L₀ {G.walkPort s (List.ofFn w₁)} (G.walkPort s (List.ofFn w₁)) := by
        rw [Finset.card_sigma]; rfl
      rw [← hcard_pairs]
      change badAll.card ≤ pairs.card
      refine Finset.card_le_card_of_injOn
        (fun w => ⟨(splitAddEquiv w).1, (splitAddEquiv w).2⟩) ?_ ?_
      · intro w hw
        have hne := (Finset.mem_filter.mp hw).2
        have hof : List.ofFn w =
            List.ofFn (splitAddEquiv w).1 ++ List.ofFn (splitAddEquiv w).2 := by
          have := ofFn_splitAddEquiv_symm (splitAddEquiv w).1 (splitAddEquiv w).2
          simpa using this
        rw [hof, PortGraph.visitedPort_append] at hne
        have hne1 : ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn (splitAddEquiv w).1) ≠
            Finset.univ := by
          intro h1
          apply hne
          ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          have hx : x ∈ ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn (splitAddEquiv w).1) :=
            h1 ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hx with hs | hv
          · exact Or.inl hs
          · exact Or.inr (Or.inl hv)
        have hne2 : ({G.walkPort s (List.ofFn (splitAddEquiv w).1)} : Finset (Fin n)) ∪
            G.visitedPort (G.walkPort s (List.ofFn (splitAddEquiv w).1))
              (List.ofFn (splitAddEquiv w).2) ≠ Finset.univ := by
          intro h2
          apply hne
          ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          have hx := h2 ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hx with hw1 | hw2
          · rw [Finset.mem_singleton] at hw1
            subst hw1
            exact Or.inr (Or.inl (G.walkPort_mem_visitedPort _ _))
          · exact Or.inr (Or.inr hw2)
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2⟩⟩
      · intro w₁ _ w₂ _ heq
        have hpair : splitAddEquiv w₁ = splitAddEquiv w₂ := by
          have h1 : (splitAddEquiv w₁).1 = (splitAddEquiv w₂).1 := congrArg Sigma.fst heq
          have h2 : (splitAddEquiv w₁).2 = (splitAddEquiv w₂).2 :=
            eq_of_heq (Sigma.mk.inj heq).2
          exact Prod.ext h1 h2
        exact splitAddEquiv.injective hpair
    have hih := failCoverCount_mul_le G L₀ hblock k s
    rw [hsplit_len]
    calc
      2 ^ (k + 1) * failCoverCount G (k * L₀ + L₀) {s} s
          = 2 ^ k * (2 * failCoverCount G (k * L₀ + L₀) {s} s) := by ring
      _ ≤ 2 ^ k * ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Fin (k * L₀) → Fin d =>
            ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn w₁) ≠ Finset.univ),
            (2 * failCoverCount G L₀ {G.walkPort s (List.ofFn w₁)}
              (G.walkPort s (List.ofFn w₁))) := by
            rw [← Finset.mul_sum]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep_cnt)
      _ ≤ 2 ^ k * ∑ _w₁ ∈ Finset.univ.filter (fun w₁ : Fin (k * L₀) → Fin d =>
            ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn w₁) ≠ Finset.univ),
            d ^ L₀ := by
            refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun w₁ _ => hblock _)
      _ = (2 ^ k * failCoverCount G (k * L₀) {s} s) * d ^ L₀ := by
            simp only [Finset.sum_const, smul_eq_mul, failCoverCount]
            ring
      _ ≤ d ^ (k * L₀) * d ^ L₀ := Nat.mul_le_mul_right _ hih
      _ = d ^ (k * L₀ + L₀) := (pow_add d (k * L₀) L₀).symm

/-- Number of independent blocks `k(n, d) = n * d * (log₂(n d) + 1) + (log₂ n + 1)` sufficient to
union-bound over all labeled `(G, s)` pairs of fixed size `(n, d)`. -/
def utsNumBlocks (n d : Nat) : Nat :=
  n * d * (Nat.log 2 (n * d) + 1) + (Nat.log 2 n + 1)

/-- Total length of the AKLLR polynomial-length UTS for fixed `(n, d)`: `O(d² n³ log(n d))`. -/
def utsTotalLen (n d : Nat) : Nat :=
  utsNumBlocks n d * utsBlockLen n d

/-- Number of blocks sufficient to union-bound simultaneously over ALL component sizes `1 ≤ m ≤ n`. -/
def utsAllNumBlocks (n d : Nat) : Nat :=
  utsNumBlocks n d + (Nat.log 2 n + 1)

/-- Total length of the all-sizes AKLLR polynomial-length UTS (`1 ≤ m ≤ n`): `O(d² n³ log(n d))`. -/
def utsAllLen (n d : Nat) : Nat :=
  utsAllNumBlocks n d * utsBlockLen n d

/-- Strict counting inequality: `n * (n * d) ^ (n * d) < 2 ^ utsNumBlocks n d`. -/
theorem card_pairs_lt_two_pow_utsNumBlocks (n d : Nat) :
    n * (n * d) ^ (n * d) < 2 ^ utsNumBlocks n d := by
  have h1 : n * d < 2 ^ (Nat.log 2 (n * d) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n * d)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hpow : (n * d) ^ (n * d) ≤ 2 ^ (n * d * (Nat.log 2 (n * d) + 1)) := by
    calc
      (n * d) ^ (n * d) ≤ (2 ^ (Nat.log 2 (n * d) + 1)) ^ (n * d) :=
        Nat.pow_le_pow_left (le_of_lt h1) (n * d)
      _ = 2 ^ ((Nat.log 2 (n * d) + 1) * (n * d)) := (pow_mul 2 _ _).symm
      _ = 2 ^ (n * d * (Nat.log 2 (n * d) + 1)) := by rw [Nat.mul_comm]
  have hpos : 0 < 2 ^ (n * d * (Nat.log 2 (n * d) + 1)) := by positivity
  calc
    n * (n * d) ^ (n * d) ≤ n * 2 ^ (n * d * (Nat.log 2 (n * d) + 1)) :=
      Nat.mul_le_mul_left n hpow
    _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (n * d * (Nat.log 2 (n * d) + 1)) :=
      Nat.mul_lt_mul_of_pos_right h2 hpos
    _ = 2 ^ utsNumBlocks n d := by
      unfold utsNumBlocks
      rw [← pow_add, Nat.add_comm]

/-- **AKLLR (1979) Polynomial-Length Universal Traversal Sequence Existence
(`akllr79_exists_poly_uts`):**
For every `n ≥ 1` and `d ≥ 1`, there exists a deterministic port sequence `U : List (Fin d)` of
length `utsTotalLen n d = (n d (⌊log₂(n d)⌋ + 1) + ⌊log₂ n⌋ + 1) * 4 d n (n - 1)` that visits
every vertex of every connected `d`-regular `n`-vertex port graph from every start vertex. -/
theorem akllr79_exists_poly_uts (n d : Nat) (_hn : 0 < n) (hd : 0 < d) :
    ∃ U : List (Fin d), U.length = utsTotalLen n d ∧ IsUniversalTraversalSeq n d U := by
  classical
  let k := utsNumBlocks n d
  let L₀ := utsBlockLen n d
  let L := k * L₀
  let badOf : PortGraph n d × Fin n → Finset (Fin L → Fin d) := fun gs =>
    Finset.univ.filter fun w : Fin L → Fin d =>
      ({gs.2} : Finset (Fin n)) ∪ gs.1.visitedPort gs.2 (List.ofFn w) ≠ Finset.univ
  let connPairs : Finset (PortGraph n d × Fin n) :=
    Finset.univ.filter fun gs => gs.1.IsConnected
  let badUnion : Finset (Fin L → Fin d) := connPairs.biUnion badOf
  have hcard_each : ∀ gs ∈ connPairs, 2 ^ k * (badOf gs).card ≤ d ^ L := by
    intro gs hgs
    have hconn : gs.1.IsConnected := (Finset.mem_filter.mp hgs).2
    have hblk : ∀ s : Fin n, 2 * failCoverCount gs.1 L₀ {s} s ≤ d ^ L₀ := fun s =>
      portGraph_failCover_le_half gs.1 hd hconn s
        (by
          unfold L₀ utsBlockLen
          exact Nat.mul_le_mul_right (n - 1) (Nat.mul_le_mul_right n (by omega)))
    exact failCoverCount_mul_le gs.1 L₀ hblk k gs.2
  have hcard_pairs : connPairs.card ≤ n * (n * d) ^ (n * d) := by
    calc
      connPairs.card ≤ Fintype.card (PortGraph n d × Fin n) := Finset.card_filter_le _ _
      _ = Fintype.card (PortGraph n d) * n := by simp [Fintype.card_prod, Fintype.card_fin]
      _ = n * Fintype.card (PortGraph n d) := Nat.mul_comm _ _
      _ ≤ n * (n * d) ^ (n * d) := Nat.mul_le_mul_left n (card_portGraph_le n d)
  have hlt_pow : connPairs.card < 2 ^ k :=
    lt_of_le_of_lt hcard_pairs (card_pairs_lt_two_pow_utsNumBlocks n d)
  have hdL_pos : 0 < d ^ L := by positivity
  have hmul_lt : 2 ^ k * badUnion.card < 2 ^ k * d ^ L := by
    calc
      2 ^ k * badUnion.card
          ≤ 2 ^ k * ∑ gs ∈ connPairs, (badOf gs).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ gs ∈ connPairs, 2 ^ k * (badOf gs).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _gs ∈ connPairs, d ^ L := Finset.sum_le_sum hcard_each
      _ = connPairs.card * d ^ L := by simp [Finset.sum_const, smul_eq_mul]
      _ < 2 ^ k * d ^ L := Nat.mul_lt_mul_of_pos_right hlt_pow hdL_pos
  have hbad_lt : badUnion.card < (Finset.univ : Finset (Fin L → Fin d)).card := by
    have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hlt
  obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨List.ofFn w, List.length_ofFn, fun G hconn s => ?_⟩
  have hnot_bad : w ∉ badOf (G, s) := fun hmem =>
    hw_not (Finset.mem_biUnion.mpr ⟨(G, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconn⟩, hmem⟩)
  have heq : ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn w) = Finset.univ := by
    by_contra hne
    exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
  have hsub : ({s} : Finset (Fin n)) ∪ G.visitedPort s (List.ofFn w) =
      G.visitedPort s (List.ofFn w) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun hxs => hxs ▸ G.self_mem_visitedPort _ _) id, Or.inr⟩
  rwa [hsub] at heq

/-- **All-Sizes Polynomial-Length UTS Existence (`akllr79_exists_poly_uts_all_sizes`):**
For every `n ≥ 1` and `d ≥ 1`, there exists a SINGLE port sequence `U : List (Fin d)` of length
`utsAllLen n d = O(d² n³ log(n d))` that is simultaneously a Universal Traversal Sequence for EVERY
component size `m` with `1 ≤ m ≤ n`. -/
theorem akllr79_exists_poly_uts_all_sizes (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    ∃ U : List (Fin d), U.length = utsAllLen n d ∧
      ∀ m : Nat, 1 ≤ m → m ≤ n → IsUniversalTraversalSeq m d U := by
  classical
  let k := utsAllNumBlocks n d
  let L₀ := utsBlockLen n d
  let L := k * L₀
  -- Index all triples `(i : Fin n, G : PortGraph (i.1 + 1) d, s : Fin (i.1 + 1))` with `G` connected.
  let Triple := Σ i : Fin n, PortGraph (i.1 + 1) d × Fin (i.1 + 1)
  let badOf : Triple → Finset (Fin L → Fin d) := fun t =>
    Finset.univ.filter fun w : Fin L → Fin d =>
      ({t.2.2} : Finset (Fin (t.1.1 + 1))) ∪ t.2.1.visitedPort t.2.2 (List.ofFn w) ≠ Finset.univ
  let connTriples : Finset Triple :=
    Finset.univ.filter fun t => t.2.1.IsConnected
  let badUnion : Finset (Fin L → Fin d) := connTriples.biUnion badOf
  have hcard_each : ∀ t ∈ connTriples, 2 ^ k * (badOf t).card ≤ d ^ L := by
    intro t ht
    have hconn : t.2.1.IsConnected := (Finset.mem_filter.mp ht).2
    have hm_le : t.1.1 + 1 ≤ n := t.1.isLt
    have hL₀_ge : 2 * d * (t.1.1 + 1) * ((t.1.1 + 1) - 1) ≤ L₀ := by
      unfold L₀ utsBlockLen
      have h1 : (t.1.1 + 1) ≤ n := hm_le
      have h2 : (t.1.1 + 1) - 1 ≤ n - 1 := by omega
      have h3 : (t.1.1 + 1) * ((t.1.1 + 1) - 1) ≤ n * (n - 1) := Nat.mul_le_mul h1 h2
      have h4 : 2 * d * (n * (n - 1)) ≤ 4 * d * n * (n - 1) := by
        have ha : 2 * d * (n * (n - 1)) = (2 * d) * (n * (n - 1)) := rfl
        have hb : 4 * d * n * (n - 1) = (4 * d) * (n * (n - 1)) := by ring
        rw [ha, hb]
        exact Nat.mul_le_mul_right _ (by omega)
      calc
        2 * d * (t.1.1 + 1) * ((t.1.1 + 1) - 1)
            = 2 * d * ((t.1.1 + 1) * ((t.1.1 + 1) - 1)) := by ring
        _ ≤ 2 * d * (n * (n - 1)) := Nat.mul_le_mul_left _ h3
        _ ≤ 4 * d * n * (n - 1) := h4
    have hblk : ∀ s : Fin (t.1.1 + 1), 2 * failCoverCount t.2.1 L₀ {s} s ≤ d ^ L₀ := fun s =>
      portGraph_failCover_le_half t.2.1 hd hconn s hL₀_ge
    exact failCoverCount_mul_le t.2.1 L₀ hblk k t.2.2
  have hcard_triples : connTriples.card ≤ n * (n * (n * d) ^ (n * d)) := by
    calc
      connTriples.card ≤ Fintype.card Triple := Finset.card_filter_le _ _
      _ = ∑ i : Fin n, Fintype.card (PortGraph (i.1 + 1) d × Fin (i.1 + 1)) := by
            simp [Triple, Fintype.card_sigma]
      _ ≤ ∑ _i : Fin n, n * (n * d) ^ (n * d) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hm : i.1 + 1 ≤ n := i.isLt
            have hmd : (i.1 + 1) * d ≤ n * d := Nat.mul_le_mul_right d hm
            have hbase : 1 ≤ n * d := by nlinarith
            calc
              Fintype.card (PortGraph (i.1 + 1) d × Fin (i.1 + 1))
                  = (i.1 + 1) * Fintype.card (PortGraph (i.1 + 1) d) := by
                    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
              _ ≤ n * ((i.1 + 1) * d) ^ ((i.1 + 1) * d) :=
                    Nat.mul_le_mul hm (card_portGraph_le (i.1 + 1) d)
              _ ≤ n * (n * d) ^ (n * d) := by
                    refine Nat.mul_le_mul_left n ?_
                    calc
                      ((i.1 + 1) * d) ^ ((i.1 + 1) * d)
                          ≤ (n * d) ^ ((i.1 + 1) * d) := Nat.pow_le_pow_left hmd _
                      _ ≤ (n * d) ^ (n * d) := Nat.pow_le_pow_right hbase hmd
      _ = n * (n * (n * d) ^ (n * d)) := by simp [Finset.sum_const, smul_eq_mul]
  have hlt_pow : connTriples.card < 2 ^ k := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have h2 := card_pairs_lt_two_pow_utsNumBlocks n d
    have hpos : 0 < 2 ^ utsNumBlocks n d := by positivity
    calc
      connTriples.card ≤ n * (n * (n * d) ^ (n * d)) := hcard_triples
      _ ≤ n * 2 ^ utsNumBlocks n d := Nat.mul_le_mul_left n (le_of_lt h2)
      _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ utsNumBlocks n d := Nat.mul_lt_mul_of_pos_right h1 hpos
      _ = 2 ^ k := by unfold k utsAllNumBlocks; rw [← pow_add, Nat.add_comm]
  have hdL_pos : 0 < d ^ L := by positivity
  have hmul_lt : 2 ^ k * badUnion.card < 2 ^ k * d ^ L := by
    calc
      2 ^ k * badUnion.card
          ≤ 2 ^ k * ∑ t ∈ connTriples, (badOf t).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ t ∈ connTriples, 2 ^ k * (badOf t).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _t ∈ connTriples, d ^ L := Finset.sum_le_sum hcard_each
      _ = connTriples.card * d ^ L := by simp [Finset.sum_const, smul_eq_mul]
      _ < 2 ^ k * d ^ L := Nat.mul_lt_mul_of_pos_right hlt_pow hdL_pos
  have hbad_lt : badUnion.card < (Finset.univ : Finset (Fin L → Fin d)).card := by
    have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hlt
  obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨List.ofFn w, List.length_ofFn, fun m hm1 hmn G hconn s => ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let i : Fin n := ⟨m', by omega⟩
  let t : Triple := ⟨i, (G, s)⟩
  have hnot_bad : w ∉ badOf t := fun hmem =>
    hw_not (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconn⟩, hmem⟩)
  have heq : ({s} : Finset (Fin (m' + 1))) ∪ G.visitedPort s (List.ofFn w) = Finset.univ := by
    by_contra hne
    exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
  have hsub : ({s} : Finset (Fin (m' + 1))) ∪ G.visitedPort s (List.ofFn w) =
      G.visitedPort s (List.ofFn w) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun hxs => hxs ▸ G.self_mem_visitedPort _ _) id, Or.inr⟩
  rwa [hsub] at heq

/-- Explicit polynomial upper bound on `utsAllLen n d`: for `1 ≤ n, 1 ≤ d`,
`utsAllLen n d ≤ 12 * d^2 * n^3 * (Nat.log 2 (n * d) + 1)`. -/
theorem utsAllLen_le_poly (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    utsAllLen n d ≤ 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) := by
  unfold utsAllLen utsAllNumBlocks utsNumBlocks utsBlockLen
  have hlog : Nat.log 2 n ≤ Nat.log 2 (n * d) :=
    Nat.log_mono_right (Nat.le_mul_of_pos_right n hd)
  have hnd : 1 ≤ n * d := by nlinarith
  have hk : n * d * (Nat.log 2 (n * d) + 1) + (Nat.log 2 n + 1) + (Nat.log 2 n + 1) ≤
      3 * (n * d * (Nat.log 2 (n * d) + 1)) := by
    have h1 : Nat.log 2 n + 1 ≤ n * d * (Nat.log 2 (n * d) + 1) := by
      have : Nat.log 2 n + 1 ≤ Nat.log 2 (n * d) + 1 := by omega
      nlinarith
    omega
  have hnm : n - 1 ≤ n := Nat.sub_le n 1
  have hblk : 4 * d * n * (n - 1) ≤ 4 * d * n * n := Nat.mul_le_mul_left _ hnm
  calc
    (n * d * (Nat.log 2 (n * d) + 1) + (Nat.log 2 n + 1) + (Nat.log 2 n + 1)) *
        (4 * d * n * (n - 1))
        ≤ (3 * (n * d * (Nat.log 2 (n * d) + 1))) * (4 * d * n * n) :=
          Nat.mul_le_mul hk hblk
    _ = 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) := by ring

end UTSExistence

end PNP.AKLLR79CoverTimeAndUTSCore
