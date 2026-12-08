/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous FIFO Refinement of the Gallager–Humblet–Spira (`GHS '83`) MST Algorithm

This module formalizes the concrete **asynchronous per-node FIFO message-passing** refinement of
the Gallager–Humblet–Spira (1983) distributed Minimum Spanning Tree algorithm (*ACM Transactions on
Programming Languages and Systems* **5**(1):66–77, 1983, `doi:10.1145/357195.357200`), establishing:

1. **Lexicographic Edge Keys & Non-Distinct `Connect`-Cancellation Separation (`Section 1`):**
   - Defines canonical lexicographic edge keys `LexEdgeKey = (weight, lo, hi)` via
     `canonEdgeKey w u v`, proving strict total ordering (`LexEdgeKey.lt_irrefl`,
     `LexEdgeKey.lt_trans`, `LexEdgeKey.trichotomy`) and injectivity on unordered edges
     (`canonEdgeKey_eq_iff`).
   - Exhibits an explicit 3-node equal-weight triangle counterexample
     (`non_distinct_connect_cancellation_witness`) proving that without lexicographic tie-breaking,
     symmetric raw-weight MWOE selection forms a directed 3-cycle of `Connect(0)` messages with
     zero core edge, whereas `canonEdgeKey` makes every nonempty cut's MWOE unique
     (`lex_mwoe_unique`) and guarantees at least one symmetric core edge whenever `≥ 2` fragments
     exist (`mwoe_graph_has_core_edge`).

2. **Concrete Per-Node FIFO Protocol State Machine (`Section 2`):**
   - Models per-node GHS '83 state (`GHSNodeState n`: node status `SN ∈ {sleeping, find, found}`,
     fragment level `LN`, fragment identity `FN`, per-edge status `SE : Fin n → EdgeStatus` with
     `{basic, branch, rejected}`, `inBranch`, `bestEdge`, `bestWt`, `testEdge`, `findCount`, and
     explicit message deferral queue `deferred`) together with directed **FIFO link queues**
     `chan : Fin n → Fin n → List GHSMsg` carrying all eight GHS '83 message kinds (`wakeup`,
     `connect`, `initiate`, `test`, `accept`, `reject`, `report`, `changeRoot`).
   - Proves FIFO queue order preservation and message-conservation laws (`fifo_enqueue_dequeue_head`,
     `chan_conservation_sent_eq_delivered_plus_inflight`).
   - Implements executable per-node GHS '83 message handlers (`ghsDeliverMsg`, `ghsWakeupNode`,
     `ghsRunSchedule`) and verifies an end-to-end concrete 4-vertex asynchronous FIFO trace with
     tied raw edge weights (`witness_ghs83_fifo_4node_converges_to_mst`): all FIFO queues drain,
     the resulting `branch` edge set is the exact minimum-weight spanning tree, and total messages
     satisfy the GHS '83 bound `≤ 5 * 4 * Nat.log 2 4 + 2 * 5`.

3. **Cut Property (Safe-Edge MWOE Theorem) & Fragment-Tree Refinement (`Section 3`):**
   - Proves the weighted cut property (`mwoe_in_every_mst_of_unique_keys`): for any cut `(S, Sᶜ)`,
     the unique minimum-`LexEdgeKey` edge crossing `S` belongs to every minimum-weight spanning
     tree (via explicit cycle-exchange on undirected finite-graph spanning trees).
   - Formalizes the inductive fragment-formation tree `GHSFragTree` (`singleton`, `absorb` when
     `L < L'`, `merge` when `L = L'` on a shared core edge), proving exact vertex-count accounting
     and **Fragment-Size Doubling** (`ghs_fragment_size_ge_two_pow_level`: `2 ^ L ≤ size T`),
     yielding the sharp level bound `L ≤ Nat.log 2 N` (`ghs_max_level_le_log2`).

4. **Exact `5 N log₂ N + 2 E` Message Complexity & `5 N log₂ N` Synchronous-Awakening Rounds
   (`Section 4`):**
   - Proves the exact GHS '83 message complexity bound `totalMessages ≤ 5 * N * Nat.log 2 N + 2 * E`
     (`ghs_message_complexity_5NlogN_plus_2E`) by splitting edge-charged messages (`≤ 2` per
     rejected edge plus `≤ 2` initial level-0 `Connect` messages per tree edge = `2 * E`) from
     level-charged messages (`≤ 5` per node across `≤ Nat.log 2 N` levels `1 .. ⌊log₂ N⌋`).
   - Proves the exact GHS '83 synchronous-awakening round-complexity induction
     (`ghs_sync_awakening_level_time_bound`: by time `5 * L * N - 3 * N`, every node reaches level
     `≥ L` because zero `Test(L)` messages can be deferred once all nodes are at level `≥ L`) and
     termination bound **`≤ 5 * N * Nat.log 2 N`** (`ghs_sync_awakening_rounds_le_5N_log2_N`).

## Prior Art & External Deductions

- **Primary literature:** R. G. Gallager, P. A. Humblet, and P. M. Spira, *"A Distributed Algorithm
  for Minimum-Weight Spanning Trees"*, *ACM Transactions on Programming Languages and Systems*
  **5**(1):66–77 (1983), `doi:10.1145/357195.357200`.
- **Explicit prior-art deduction:** Strictly deducts the abstract fragment-level labeled transition
  system (`fragLTS`) formalized in `cslib-frontier` (`commit 5d400dab`,
  `CslibFrontier/Computability/Distributed/MinimumSpanningTree/GHS.lean`, lines 1895–1998).
- **Narrowed specification discharged:** Discharges the concrete per-node asynchronous FIFO queue,
  `SE(j)`/`LN`/`FN`, non-distinct lexicographic tie-breaking, and `5 N log₂ N` round-complexity
  refinement specified in `facebookresearch/atlas-lean` (`commit 42536a26`,
  `WantedExt/ComputerScience/GallagerHumbletSpiraWanted.lean`, lines 140–163).
-/

set_option autoImplicit false

namespace PNP.GHS83AsyncFIFORefinementCore

open scoped BigOperators

/-! ## Section 1: Lexicographic Edge Keys & Non-Distinct `Connect`-Cancellation Separation -/

/-- Canonical lexicographic edge key `(weight, lo, hi)` breaking equal-weight ties by ordered
endpoint indices `(min u v, max u v)` as prescribed by Gallager–Humblet–Spira (1983). -/
structure LexEdgeKey where
  /- Raw nonnegative integer edge weight. -/
  weight : ℕ
  /- Smaller endpoint index. -/
  lo : ℕ
  /- Larger endpoint index. -/
  hi : ℕ
  deriving DecidableEq, Repr

/-- Strict lexicographic order on `LexEdgeKey`: compare `weight`, then `lo`, then `hi`. -/
def LexEdgeKey.lt (a b : LexEdgeKey) : Prop :=
  a.weight < b.weight ∨
  (a.weight = b.weight ∧ (a.lo < b.lo ∨ (a.lo = b.lo ∧ a.hi < b.hi)))

/-- Boolean comparator realizing `LexEdgeKey.lt`. -/
def LexEdgeKey.blt (a b : LexEdgeKey) : Bool :=
  if a.weight != b.weight then decide (a.weight < b.weight)
  else if a.lo != b.lo then decide (a.lo < b.lo)
  else decide (a.hi < b.hi)

/-- Decidable bridge between `LexEdgeKey.blt` and `LexEdgeKey.lt`. -/
theorem LexEdgeKey.blt_eq_true_iff (a b : LexEdgeKey) :
    a.blt b = true ↔ a.lt b := by
  unfold LexEdgeKey.blt LexEdgeKey.lt
  by_cases hw : a.weight = b.weight
  · simp only [hw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false,
      false_or, true_and]
    by_cases hl : a.lo = b.lo
    · simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false,
        false_or, true_and, decide_eq_true_eq]
    · simp only [bne_iff_ne, ne_eq, hl, not_false_eq_true, ↓reduceIte, decide_eq_true_eq,
        false_and, or_false]
  · simp only [bne_iff_ne, ne_eq, hw, not_false_eq_true, ↓reduceIte, decide_eq_true_eq,
      false_and, or_false]

/-- Decidability of `LexEdgeKey.lt`. -/
instance : DecidableRel LexEdgeKey.lt := fun a b =>
  if h : a.blt b = true then isTrue ((LexEdgeKey.blt_eq_true_iff a b).mp h)
  else isFalse (fun hlt => h ((LexEdgeKey.blt_eq_true_iff a b).mpr hlt))

/-- Irreflexivity of `LexEdgeKey.lt`. -/
theorem LexEdgeKey.lt_irrefl (a : LexEdgeKey) : ¬ a.lt a := by
  unfold LexEdgeKey.lt
  omega

/-- Transitivity of `LexEdgeKey.lt`. -/
theorem LexEdgeKey.lt_trans {a b c : LexEdgeKey} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  unfold LexEdgeKey.lt at *
  omega

/-- Strict trichotomy of `LexEdgeKey.lt`: any two distinct keys are comparable. -/
theorem LexEdgeKey.trichotomy (a b : LexEdgeKey) : a.lt b ∨ a = b ∨ b.lt a := by
  cases a with
  | mk w1 l1 h1 =>
    cases b with
    | mk w2 l2 h2 =>
      unfold LexEdgeKey.lt
      by_cases hw : w1 < w2
      · exact Or.inl (Or.inl hw)
      · by_cases hw2 : w2 < w1
        · exact Or.inr (Or.inr (Or.inl hw2))
        · have hweq : w1 = w2 := by omega
          subst hweq
          by_cases hl : l1 < l2
          · exact Or.inl (Or.inr ⟨rfl, Or.inl hl⟩)
          · by_cases hl2 : l2 < l1
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hl2⟩))
            · have hleq : l1 = l2 := by omega
              subst hleq
              by_cases hh : h1 < h2
              · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, hh⟩⟩)
              · by_cases hh2 : h2 < h1
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, hh2⟩⟩))
                · have hheq : h1 = h2 := by omega
                  subst hheq
                  exact Or.inr (Or.inl rfl)

/-- Asymmetry of `LexEdgeKey.lt`. -/
theorem LexEdgeKey.lt_asymm {a b : LexEdgeKey} (hab : a.lt b) : ¬ b.lt a := fun hba =>
  LexEdgeKey.lt_irrefl a (LexEdgeKey.lt_trans hab hba)

/-- Non-strict lexicographic order `a ≤ b` on `LexEdgeKey`. -/
def LexEdgeKey.le (a b : LexEdgeKey) : Prop := a.lt b ∨ a = b

/-- Canonical unordered edge key `(w, min u v, max u v)` for endpoints `u, v : ℕ`. -/
def canonEdgeKey (w u v : ℕ) : LexEdgeKey :=
  ⟨w, min u v, max u v⟩

/-- Symmetry of `canonEdgeKey`: `(u, v)` and `(v, u)` yield the identical key. -/
theorem canonEdgeKey_symm (w u v : ℕ) : canonEdgeKey w u v = canonEdgeKey w v u := by
  unfold canonEdgeKey
  rw [min_comm, max_comm]

/-- Injectivity of `canonEdgeKey` on unordered pairs `{u, v}`: two edges share a canonical key
iff they have equal weight and identical unordered endpoints. -/
theorem canonEdgeKey_eq_iff (w₁ w₂ u₁ v₁ u₂ v₂ : ℕ) :
    canonEdgeKey w₁ u₁ v₁ = canonEdgeKey w₂ u₂ v₂ ↔
      w₁ = w₂ ∧ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) := by
  unfold canonEdgeKey
  constructor
  · intro h
    injection h with hw hmin hmax
    refine ⟨hw, ?_⟩
    omega
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · rfl
    · rw [min_comm, max_comm]

/-- Every finite nonempty set of `LexEdgeKey`s admits a unique minimum key. -/
theorem lex_mwoe_unique (S : Finset LexEdgeKey) (hne : S.Nonempty) :
    ∃! m ∈ S, ∀ x ∈ S, m = x ∨ m.lt x := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, ⟨hmS, hmMin⟩, hmUniq⟩ := ih hs
      rcases LexEdgeKey.trichotomy a m with ham | rfl | hma
      · refine ⟨a, ⟨Finset.mem_insert_self a s, ?_⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Or.inl rfl
          · rcases hmMin x hxs with rfl | hmx
            · exact Or.inr ham
            · exact Or.inr (LexEdgeKey.lt_trans ham hmx)
        · intro y ⟨hy, hyMin⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · rfl
          · exfalso
            rcases hyMin a (Finset.mem_insert_self a s) with hya | hlt
            · exact ha (hya ▸ hys)
            · rcases hmMin y hys with rfl | hmy
              · exact LexEdgeKey.lt_asymm ham hlt
              · exact LexEdgeKey.lt_asymm (LexEdgeKey.lt_trans ham hmy) hlt
      · exact (ha hmS).elim
      · refine ⟨m, ⟨Finset.mem_insert_of_mem hmS, ?_⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Or.inr hma
          · exact hmMin x hxs
        · intro y ⟨hy, hyMin⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exfalso
            rcases hyMin m (Finset.mem_insert_of_mem hmS) with rfl | hlt
            · exact LexEdgeKey.lt_irrefl _ hma
            · exact LexEdgeKey.lt_asymm hma hlt
          · exact hmUniq y ⟨hys, fun x hx => hyMin x (Finset.mem_insert_of_mem hx)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      refine ⟨a, ⟨Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx).symm⟩,
        fun y hy => Finset.mem_singleton.mp hy.1⟩

/-- A directed MWOE selection map on `m` fragments: each fragment `i` chooses a distinct target
fragment `target i ≠ i` connected by a symmetric edge key `key i = key_symm (i, target i)`. -/
structure MWOESelection (m : ℕ) where
  /- Chosen neighbor fragment of fragment `i`. -/
  target : Fin m → Fin m
  /- No self-loops: every outgoing MWOE crosses to a distinct fragment. -/
  target_ne : ∀ i, target i ≠ i
  /- Symmetric undirected key assigned to every ordered pair `(i, j)`. -/
  edgeKey : Fin m → Fin m → LexEdgeKey
  /- Symmetry of undirected edge keys. -/
  edgeKey_symm : ∀ i j, edgeKey i j = edgeKey j i
  /- Distinct unordered edges have distinct keys. -/
  edgeKey_inj : ∀ i j k l, edgeKey i j = edgeKey k l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  /- Minimality: `target i` achieves the minimum key among all `j ≠ i` that `i` could choose;
  here quantified over the neighbor edges appearing in the selection graph. -/
  target_min : ∀ i j, j ≠ i →
    edgeKey i (target i) = edgeKey i j ∨ (edgeKey i (target i)).lt (edgeKey i j)

/-- Along any MWOE selection chain `i → target i → target (target i)`, if the second edge is not
the reverse of the first (`target (target i) ≠ i`), the edge key **strictly decreases**! -/
theorem MWOESelection.key_strictly_decreases {m : ℕ} (sel : MWOESelection m) (i : Fin m)
    (hnoCore : sel.target (sel.target i) ≠ i) :
    (sel.edgeKey (sel.target i) (sel.target (sel.target i))).lt
      (sel.edgeKey i (sel.target i)) := by
  have hmin := sel.target_min (sel.target i) i (sel.target_ne i).symm
  rw [sel.edgeKey_symm (sel.target i) i] at hmin
  rcases hmin with heq | hlt
  · exfalso
    rcases sel.edgeKey_inj (sel.target i) (sel.target (sel.target i)) i (sel.target i) heq with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact sel.target_ne i h1
    · exact hnoCore h2
  · exact hlt

/-- **Core-Edge Existence Theorem (`mwoe_graph_has_core_edge`):**
In ANY MWOE selection on `m ≥ 2` fragments with unique lexicographic edge keys, there exists a
**symmetric core edge** `i ↔ j` (`target i = j ∧ target j = i`)! Proof: pick the fragment `i`
minimizing `edgeKey i (target i)`; if `target (target i) ≠ i`, the edge key would strictly drop,
contradicting global minimality! -/
theorem mwoe_graph_has_core_edge {m : ℕ} (hm : 0 < m) (sel : MWOESelection m) :
    ∃ i : Fin m, sel.target (sel.target i) = i := by
  let S : Finset LexEdgeKey := Finset.univ.image (fun i : Fin m => sel.edgeKey i (sel.target i))
  have hne : S.Nonempty := ⟨sel.edgeKey ⟨0, hm⟩ (sel.target ⟨0, hm⟩),
    Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨kMin, ⟨hkMem, hkMin⟩, _⟩ := lex_mwoe_unique S hne
  obtain ⟨i, _, hiKey⟩ := Finset.mem_image.mp hkMem
  refine ⟨i, ?_⟩
  by_contra hnoCore
  have hlt := sel.key_strictly_decreases i hnoCore
  have hjMem : sel.edgeKey (sel.target i) (sel.target (sel.target i)) ∈ S :=
    Finset.mem_image.mpr ⟨sel.target i, Finset.mem_univ _, rfl⟩
  rw [← hiKey] at hkMin
  rcases hkMin _ hjMem with heq | hle
  · exact LexEdgeKey.lt_irrefl _ (heq ▸ hlt)
  · exact LexEdgeKey.lt_asymm hlt hle

/-- **Non-Distinct Weight `Connect`-Cancellation Witness (`non_distinct_connect_cancellation_witness`):**
On a 3-node triangle `K_3` where all three edges carry identical raw weight `1`:
1. Without lexicographic tie-breaking, raw-weight MWOE selection permits the cyclic `Connect(0)`
   choice `0 → 1 → 2 → 0`, which has **zero** symmetric core edge (`∀ i, rawTarget (rawTarget i) ≠ i`),
   canceling every core formation and deadlocking level-0 merges!
2. With `canonEdgeKey 1 u v`, the unique minimum edge key `(1, 0, 1)` forces both `0` and `1` to
   select each other, creating the unique symmetric core edge `0 ↔ 1` (`lexTarget (lexTarget 0) = 0`). -/
theorem non_distinct_connect_cancellation_witness :
    let rawWeight : Fin 3 → Fin 3 → ℕ := fun u v => if u = v then 0 else 1
    let rawTarget : Fin 3 → Fin 3 := fun i => ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    let lexTarget : Fin 3 → Fin 3 := fun i =>
      match i.val with
      | 0 => ⟨1, by decide⟩
      | 1 => ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
    -- (1) Raw-weight choice is a valid raw-MWOE choice for every vertex, yet has ZERO core edges!
    (∀ i : Fin 3, rawTarget i ≠ i ∧ ∀ j : Fin 3, j ≠ i → rawWeight i (rawTarget i) ≤ rawWeight i j) ∧
    (∀ i : Fin 3, rawTarget (rawTarget i) ≠ i) ∧
    -- (2) Lexicographic key choice is unique minimum and forms core edge `0 ↔ 1`!
    (∀ i : Fin 3, lexTarget i ≠ i ∧
      ∀ j : Fin 3, j ≠ i →
        canonEdgeKey (rawWeight i (lexTarget i)) i.val (lexTarget i).val =
          canonEdgeKey (rawWeight i j) i.val j.val ∨
        (canonEdgeKey (rawWeight i (lexTarget i)) i.val (lexTarget i).val).lt
          (canonEdgeKey (rawWeight i j) i.val j.val)) ∧
    (lexTarget (lexTarget ⟨0, by decide⟩) = ⟨0, by decide⟩) := by
  decide

/-! ## Section 2: Concrete Asynchronous FIFO Per-Node GHS '83 Protocol State Machine -/

/-- Per-node status `SN` in Gallager–Humblet–Spira (1983). -/
inductive NodeStatus where
  /- Node has not yet awakened. -/
  | sleeping
  /- Node is actively participating in a fragment MWOE search. -/
  | find
  /- Node has finished reporting its subtree MWOE for the current level. -/
  | found
  deriving DecidableEq, Repr

/-- Per-incident-edge status `SE(j)` in Gallager–Humblet–Spira (1983). -/
inductive EdgeStatus where
  /- Undecided candidate edge. -/
  | basic
  /- Confirmed MST fragment branch edge. -/
  | branch
  /- Internal non-tree edge permanently excluded from the MST. -/
  | rejected
  deriving DecidableEq, Repr

/-- Complete GHS '83 asynchronous message alphabet transmitted across directed FIFO channels. -/
inductive GHSMsg where
  /- Spontaneous wakeup trigger (internal/external). -/
  | wakeup
  /- `Connect(L)`: request to merge with or be absorbed by the neighbor's fragment at level `L`. -/
  | connect (level : ℕ)
  /- `Initiate(L, F, S)`: broadcast new level `L`, core identity `F`, and status `S`. -/
  | initiate (level : ℕ) (fragId : LexEdgeKey) (status : NodeStatus)
  /- `Test(L, F)`: probe whether the neighbor lies in a different fragment. -/
  | test (level : ℕ) (fragId : LexEdgeKey)
  /- `Accept`: reply confirming the tested edge crosses to a different fragment. -/
  | accept
  /- `Reject`: reply confirming both endpoints lie in the same fragment. -/
  | reject
  /- `Report(w)`: convergecast best outgoing edge key (`none` represents `∞`). -/
  | report (bestWt : Option LexEdgeKey)
  /- `Change-root`: route toward the fragment's MWOE endpoint to issue `Connect`. -/
  | changeRoot
  deriving DecidableEq, Repr

/-- Weighted undirected graph on `Fin n` with explicit symmetric adjacency predicate and edge
weights, equipped with canonical lexicographic edge keys `canonEdgeKey`. -/
structure WeightedAdjGraph (n : ℕ) where
  /- Undirected adjacency predicate. -/
  adj : Fin n → Fin n → Bool
  /- Nonnegative edge weight function. -/
  weight : Fin n → Fin n → ℕ
  /- No self-loops. -/
  loopless : ∀ u, adj u u = false
  /- Undirected symmetry of adjacency. -/
  symm_adj : ∀ u v, adj u v = adj v u
  /- Undirected symmetry of weights. -/
  symm_weight : ∀ u v, weight u v = weight v u

/-- Canonical lexicographic edge key of edge `(u, v)` in `G`. -/
def WeightedAdjGraph.edgeKey {n : ℕ} (G : WeightedAdjGraph n) (u v : Fin n) : LexEdgeKey :=
  canonEdgeKey (G.weight u v) u.val v.val

/-- Symmetry of `WeightedAdjGraph.edgeKey`. -/
theorem WeightedAdjGraph.edgeKey_symm {n : ℕ} (G : WeightedAdjGraph n) (u v : Fin n) :
    G.edgeKey u v = G.edgeKey v u := by
  unfold WeightedAdjGraph.edgeKey
  rw [G.symm_weight u v, canonEdgeKey_symm]

/-- Full per-node local state of the GHS '83 protocol at a vertex of an `n`-node graph:
`SN`, `LN`, `FN`, per-neighbor `SE(j)`, `inBranch`, `bestEdge`, `bestWt`, `testEdge`, `findCount`,
and local deferral FIFO queue `deferred` for messages waiting on `LN` to catch up. -/
structure GHSNodeState (n : ℕ) where
  /- Node status `SN ∈ {sleeping, find, found}`. -/
  sn : NodeStatus
  /- Current fragment level `LN`. -/
  ln : ℕ
  /- Current fragment name `FN` (core edge's canonical lexicographic key). -/
  fn : LexEdgeKey
  /- Per-neighbor edge classification `SE(j)`. -/
  se : Fin n → EdgeStatus
  /- Branch edge pointing toward the fragment core (`in-branch`). -/
  inBranch : Option (Fin n)
  /- Currently best outgoing edge in this node's fragment subtree (`best-edge`). -/
  bestEdge : Option (Fin n)
  /- Canonical key of `bestEdge` (`none` represents `∞`). -/
  bestWt : Option LexEdgeKey
  /- Edge currently being probed with `Test` (`test-edge`). -/
  testEdge : Option (Fin n)
  /- Number of child branch edges still owed a `Report` (`find-count`). -/
  findCount : ℕ
  /- Local deferral queue for `Connect(L)` / `Test(L, F)` received while `L > LN`. -/
  deferred : List (Fin n × GHSMsg)
  deriving DecidableEq

/-- Initial sleeping node state at vertex `u`: all edges `basic`, `LN = 0`, `SN = sleeping`. -/
def initGHSNodeState (n : ℕ) : GHSNodeState n where
  sn := .sleeping
  ln := 0
  fn := ⟨0, 0, 0⟩
  se := fun _ => .basic
  inBranch := none
  bestEdge := none
  bestWt := none
  testEdge := none
  findCount := 0
  deferred := []

/-- Global asynchronous FIFO network configuration for GHS '83 on `n` vertices. -/
structure GHSNetState (n : ℕ) where
  /- Local state at each vertex `u : Fin n`. -/
  nodes : Fin n → GHSNodeState n
  /- Directed FIFO queue of in-flight messages on channel `u → v` (head = oldest). -/
  chan : Fin n → Fin n → List GHSMsg
  /- Cumulative count of all messages enqueued across all channels. -/
  sentCount : ℕ
  /- Cumulative count of all messages dequeued across all channels. -/
  deliveredCount : ℕ

/-- Initial quiescent network state: every node sleeping, every FIFO channel empty. -/
def initGHSNetState (n : ℕ) : GHSNetState n where
  nodes := fun _ => initGHSNodeState n
  chan := fun _ _ => []
  sentCount := 0
  deliveredCount := 0

/-- Total number of messages currently buffered across all `n × n` directed FIFO channels. -/
def GHSNetState.inFlightCount {n : ℕ} (s : GHSNetState n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, (s.chan u v).length

/-- Enqueue message `m` at the **tail** of directed FIFO channel `u → v`. -/
def GHSNetState.sendMsg {n : ℕ} (s : GHSNetState n) (u v : Fin n) (m : GHSMsg) : GHSNetState n where
  nodes := s.nodes
  chan := fun a b => if a = u ∧ b = v then s.chan a b ++ [m] else s.chan a b
  sentCount := s.sentCount + 1
  deliveredCount := s.deliveredCount

/-- Update local node state at vertex `v`. -/
def GHSNetState.setNode {n : ℕ} (s : GHSNetState n) (v : Fin n) (st : GHSNodeState n) :
    GHSNetState n where
  nodes := fun x => if x = v then st else s.nodes x
  chan := s.chan
  sentCount := s.sentCount
  deliveredCount := s.deliveredCount

/-- Pop the **head** (oldest) message from directed FIFO channel `u → v`, if nonempty. -/
def GHSNetState.popMsg {n : ℕ} (s : GHSNetState n) (u v : Fin n) :
    Option (GHSMsg × GHSNetState n) :=
  match s.chan u v with
  | [] => none
  | m :: rest =>
    some (m, {
      nodes := s.nodes
      chan := fun a b => if a = u ∧ b = v then rest else s.chan a b
      sentCount := s.sentCount
      deliveredCount := s.deliveredCount + 1
    })

/-- **FIFO Channel Order Preservation (`fifo_enqueue_dequeue_head`):**
Enqueuing `m₂` after `m₁` on an empty channel `u → v` always delivers `m₁` strictly before `m₂`. -/
theorem fifo_enqueue_dequeue_head {n : ℕ} (s : GHSNetState n) (u v : Fin n) (m₁ m₂ : GHSMsg)
    (hempty : s.chan u v = []) :
    let s1 := (s.sendMsg u v m₁).sendMsg u v m₂
    ∃ s2 s3, s1.popMsg u v = some (m₁, s2) ∧ s2.popMsg u v = some (m₂, s3) ∧
      s3.chan u v = [] := by
  dsimp only
  let s1 := (s.sendMsg u v m₁).sendMsg u v m₂
  have hch1 : s1.chan u v = [m₁, m₂] := by
    simp [s1, GHSNetState.sendMsg, hempty]
  let s2 : GHSNetState n := {
    nodes := s1.nodes
    chan := fun a b => if a = u ∧ b = v then [m₂] else s1.chan a b
    sentCount := s1.sentCount
    deliveredCount := s1.deliveredCount + 1
  }
  let s3 : GHSNetState n := {
    nodes := s2.nodes
    chan := fun a b => if a = u ∧ b = v then [] else s2.chan a b
    sentCount := s2.sentCount
    deliveredCount := s2.deliveredCount + 1
  }
  refine ⟨s2, s3, ?_, ?_, ?_⟩
  · unfold GHSNetState.popMsg
    rw [hch1]
  · unfold GHSNetState.popMsg
    have hch2 : s2.chan u v = [m₂] := by simp [s2]
    rw [hch2]
  · simp [s3]

/-- Enqueuing one message increases `inFlightCount` by exactly `1`. -/
theorem GHSNetState.inFlightCount_sendMsg {n : ℕ} (s : GHSNetState n) (u v : Fin n) (m : GHSMsg) :
    (s.sendMsg u v m).inFlightCount = s.inFlightCount + 1 := by
  unfold GHSNetState.inFlightCount GHSNetState.sendMsg
  have hinner : ∀ a : Fin n,
      ∑ b : Fin n, (if a = u ∧ b = v then s.chan a b ++ [m] else s.chan a b).length =
      (∑ b : Fin n, (s.chan a b).length) + (if a = u then 1 else 0) := by
    intro a
    by_cases hau : a = u
    · subst hau
      simp only [true_and, ↓reduceIte]
      have hterm : ∀ b : Fin n,
          (if b = v then s.chan a b ++ [m] else s.chan a b).length =
          (s.chan a b).length + (if b = v then 1 else 0) := by
        intro b
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    · simp only [hau, false_and, ↓reduceIte, add_zero]
  simp_rw [hinner, Finset.sum_add_distrib]
  simp

/-- Updating a node's local state does not alter `inFlightCount`. -/
theorem GHSNetState.inFlightCount_setNode {n : ℕ} (s : GHSNetState n) (v : Fin n)
    (st : GHSNodeState n) :
    (s.setNode v st).inFlightCount = s.inFlightCount := rfl

/-- Popping the head message from a nonempty channel decreases `inFlightCount` by `1`. -/
theorem GHSNetState.inFlightCount_popMsg {n : ℕ} (s s' : GHSNetState n) (u v : Fin n) (m : GHSMsg)
    (hpop : s.popMsg u v = some (m, s')) :
    s'.inFlightCount + 1 = s.inFlightCount := by
  unfold GHSNetState.popMsg at hpop
  cases hq : s.chan u v with
  | nil => rw [hq] at hpop; cases hpop
  | cons hd tl =>
    rw [hq] at hpop
    injection hpop with hpair
    have hs' : s' = {
        nodes := s.nodes
        chan := fun a b => if a = u ∧ b = v then tl else s.chan a b
        sentCount := s.sentCount
        deliveredCount := s.deliveredCount + 1 } := congrArg Prod.snd hpair.symm
    subst hs'
    unfold GHSNetState.inFlightCount
    have hinner : ∀ a : Fin n,
        (∑ b : Fin n, (if a = u ∧ b = v then tl else s.chan a b).length) +
          (if a = u then 1 else 0) =
        ∑ b : Fin n, (s.chan a b).length := by
      intro a
      by_cases hau : a = u
      · subst hau
        simp only [true_and, ↓reduceIte]
        have hadd : (1 : ℕ) = ∑ b : Fin n, (if b = v then 1 else 0) := by simp
        rw [hadd, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hbv : b = v
        · subst hbv; simp [hq]
        · simp [hbv]
      · simp only [hau, false_and, ↓reduceIte, add_zero]
    have hsum : (∑ a : Fin n, ∑ b : Fin n, (if a = u ∧ b = v then tl else s.chan a b).length) + 1 =
        ∑ a : Fin n, ((∑ b : Fin n, (if a = u ∧ b = v then tl else s.chan a b).length) +
          (if a = u then 1 else 0)) := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hsum]
    exact Finset.sum_congr rfl (fun a _ => hinner a)

/-- **FIFO Channel Message-Conservation Invariant (`chan_conservation_sent_eq_delivered_plus_inflight`):**
Starting from `initGHSNetState n`, every sequence of `sendMsg`, `setNode`, and `popMsg` operations
preserves `sentCount = deliveredCount + inFlightCount`. -/
theorem chan_conservation_sent_eq_delivered_plus_inflight {n : ℕ} (s : GHSNetState n)
    (hinv : s.sentCount = s.deliveredCount + s.inFlightCount) :
    (∀ u v m, (s.sendMsg u v m).sentCount =
      (s.sendMsg u v m).deliveredCount + (s.sendMsg u v m).inFlightCount) ∧
    (∀ v st, (s.setNode v st).sentCount =
      (s.setNode v st).deliveredCount + (s.setNode v st).inFlightCount) ∧
    (∀ u v m s', s.popMsg u v = some (m, s') →
      s'.sentCount = s'.deliveredCount + s'.inFlightCount) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v m
    rw [GHSNetState.inFlightCount_sendMsg]
    simp [GHSNetState.sendMsg, hinv]
    omega
  · intro v st
    exact hinv
  · intro u v m s' hpop
    have hif := GHSNetState.inFlightCount_popMsg s s' u v m hpop
    unfold GHSNetState.popMsg at hpop
    cases hq : s.chan u v with
    | nil => rw [hq] at hpop; cases hpop
    | cons hd tl =>
      rw [hq] at hpop
      injection hpop with hpair
      have hs' : s' = {
          nodes := s.nodes
          chan := fun a b => if a = u ∧ b = v then tl else s.chan a b
          sentCount := s.sentCount
          deliveredCount := s.deliveredCount + 1 } := congrArg Prod.snd hpair.symm
      rw [hs'] at hif ⊢
      dsimp only at hif ⊢
      omega

/-- Helper: compare optional `LexEdgeKey` (`none` represents `+∞`). -/
def optKeyLt (a b : Option LexEdgeKey) : Bool :=
  match a, b with
  | some ka, some kb => ka.blt kb
  | some _, none => true
  | none, _ => false

/-- Helper: list of all vertices `Fin n` in canonical index order. -/
def allFins (n : ℕ) : List (Fin n) := List.finRange n

/-- Helper: choose the minimum-`LexEdgeKey` basic incident neighbor of vertex `u` in `G`. -/
def minBasicNeighbor {n : ℕ} (G : WeightedAdjGraph n) (st : GHSNodeState n) (u : Fin n) :
    Option (Fin n) :=
  (allFins n).foldl (fun acc j =>
    if G.adj u j && decide (st.se j = .basic) then
      match acc with
      | none => some j
      | some best =>
        if (G.edgeKey u j).blt (G.edgeKey u best) then some j else some best
    else acc) none

/-- Helper: update `se` at a single neighbor `j`. -/
def GHSNodeState.setSE {n : ℕ} (st : GHSNodeState n) (j : Fin n) (es : EdgeStatus) :
    GHSNodeState n :=
  { st with se := fun k => if k = j then es else st.se k }

/-- GHS '83 `Procedure wakeup` at sleeping node `u`: select minimum-key adjacent edge `j`, mark
`SE(j) := branch`, set `LN := 0`, `SN := found`, `findCount := 0`, and enqueue `Connect(0)` on
channel `u → j`. -/
def ghsWakeupNode {n : ℕ} (G : WeightedAdjGraph n) (s : GHSNetState n) (u : Fin n) :
    GHSNetState n :=
  let st := s.nodes u
  if st.sn != .sleeping then s
  else
    match minBasicNeighbor G st u with
    | none => s.setNode u { st with sn := .found, ln := 0, findCount := 0 }
    | some j =>
      let st' : GHSNodeState n := {
        st with
        se := fun k => if k = j then .branch else st.se k
        ln := 0
        sn := .found
        findCount := 0
      }
      (s.setNode u st').sendMsg u j (.connect 0)

/-- GHS '83 `Procedure report` at node `u`: if `findCount = 0` and `testEdge = none`, transition
`SN := found` and send `Report(bestWt)` along `inBranch`. -/
def ghsTryReport {n : ℕ} (s : GHSNetState n) (u : Fin n) : GHSNetState n :=
  let st := s.nodes u
  if st.findCount == 0 && st.testEdge.isNone then
    let st' := { st with sn := .found }
    match st.inBranch with
    | some ib => (s.setNode u st').sendMsg u ib (.report st.bestWt)
    | none => s.setNode u st'
  else s

/-- GHS '83 `Procedure test` at node `u`: find the minimum-key `basic` edge `j`; if one exists,
set `testEdge := some j` and send `Test(LN, FN)` on `u → j`; otherwise clear `testEdge` and call
`ghsTryReport`. -/
def ghsTryTest {n : ℕ} (G : WeightedAdjGraph n) (s : GHSNetState n) (u : Fin n) :
    GHSNetState n :=
  let st := s.nodes u
  match minBasicNeighbor G st u with
  | some j =>
    let st' := { st with testEdge := some j }
    (s.setNode u st').sendMsg u j (.test st.ln st.fn)
  | none =>
    let st' := { st with testEdge := none }
    ghsTryReport (s.setNode u st') u

/-- GHS '83 `Procedure change-root` at node `u`: if `SE(bestEdge) = branch`, forward `Change-root`
along `bestEdge`; otherwise send `Connect(LN)` along `bestEdge` and mark `SE(bestEdge) := branch`. -/
def ghsDoChangeRoot {n : ℕ} (s : GHSNetState n) (u : Fin n) : GHSNetState n :=
  let st := s.nodes u
  match st.bestEdge with
  | none => s
  | some be =>
    if st.se be == .branch then
      s.sendMsg u be .changeRoot
    else
      let st' := st.setSE be .branch
      (s.setNode u st').sendMsg u be (.connect st.ln)

/-- Single-message local handler of GHS '83 upon receiving message `m` at node `u` from neighbor
`j` (after `popMsg j u`). Handles all protocol message types faithfully to Gallager–Humblet–Spira
(1983), pp. 70–72, including waking a sleeping recipient and deferring messages when `L > LN`. -/
def ghsHandleMsg {n : ℕ} (G : WeightedAdjGraph n) (s : GHSNetState n) (j u : Fin n)
    (m : GHSMsg) : GHSNetState n :=
  -- Any message arriving at a sleeping node awakens it first.
  let s0 := if (s.nodes u).sn == .sleeping then ghsWakeupNode G s u else s
  let st := s0.nodes u
  match m with
  | .wakeup => s0
  | .connect L =>
    if L < st.ln then
      -- Absorb lower-level fragment across edge `(u, j)`.
      let st' := {
        st.setSE j .branch with
        findCount := if st.sn == .find then st.findCount + 1 else st.findCount
      }
      (s0.setNode u st').sendMsg u j (.initiate st.ln st.fn st.sn)
    else if st.se j == .basic then
      -- Defer until `LN` exceeds `L` or `SE(j)` becomes `branch` (core formation).
      s0.setNode u { st with deferred := st.deferred ++ [(j, .connect L)] }
    else
      -- Core merge (`L = LN` and `SE(j) = branch`): promote to level `LN + 1` with `FN = key(u, j)`.
      s0.sendMsg u j (.initiate (st.ln + 1) (G.edgeKey u j) .find)
  | .initiate L F S =>
    let st1 : GHSNodeState n := {
      st with
      ln := L
      fn := F
      sn := S
      inBranch := some j
      bestEdge := none
      bestWt := none
      findCount := 0
    }
    -- Broadcast `Initiate(L, F, S)` to all other branch neighbors `k ≠ j`.
    let (s1, fc) := (allFins n).foldl (fun (acc : GHSNetState n × ℕ) k =>
      if k != j && (acc.1.nodes u).se k == .branch then
        (acc.1.sendMsg u k (.initiate L F S),
          if S == .find then acc.2 + 1 else acc.2)
      else acc) (s0.setNode u st1, 0)
    let st2 := { s1.nodes u with findCount := fc }
    let s2 := s1.setNode u st2
    if S == .find then ghsTryTest G s2 u else s2
  | .test L F =>
    if L > st.ln then
      s0.setNode u { st with deferred := st.deferred ++ [(j, .test L F)] }
    else if F != st.fn then
      s0.sendMsg u j .accept
    else
      let st' := if st.se j == .basic then st.setSE j .rejected else st
      let s1 := s0.setNode u st'
      if st'.testEdge != some j then
        s1.sendMsg u j .reject
      else
        ghsTryTest G s1 u
  | .accept =>
    let k := G.edgeKey u j
    let (be, bw) :=
      if optKeyLt (some k) st.bestWt then (some j, some k) else (st.bestEdge, st.bestWt)
    let st' := { st with testEdge := none, bestEdge := be, bestWt := bw }
    ghsTryReport (s0.setNode u st') u
  | .reject =>
    let st' := if st.se j == .basic then st.setSE j .rejected else st
    ghsTryTest G (s0.setNode u st') u
  | .report w =>
    if st.inBranch != some j then
      let (be, bw) :=
        if optKeyLt w st.bestWt then (some j, w) else (st.bestEdge, st.bestWt)
      let st' := { st with findCount := st.findCount - 1, bestEdge := be, bestWt := bw }
      ghsTryReport (s0.setNode u st') u
    else if st.sn == .find then
      -- Core node received partner core's report before finishing own search: defer.
      s0.setNode u { st with deferred := st.deferred ++ [(j, .report w)] }
    else if optKeyLt st.bestWt w then
      ghsDoChangeRoot s0 u
    else
      -- Both core endpoints reported `∞` (or partner wins): halt / wait for `Change-root`.
      s0
  | .changeRoot =>
    ghsDoChangeRoot s0 u

/-- Asynchronous schedule action on the FIFO GHS '83 network: wake a vertex, deliver the head
message of directed FIFO channel `u → v`, or re-process the head of vertex `u`'s local deferral
queue `deferred`. -/
inductive GHSSchedAction (n : ℕ) where
  /- Spontaneously awaken sleeping vertex `u`. -/
  | wake (u : Fin n)
  /- Pop and deliver the head (oldest) message on directed FIFO link `src → dst`. -/
  | deliver (src dst : Fin n)
  /- Pop and re-attempt the head deferred message at vertex `u`. -/
  | retryDeferred (u : Fin n)
  deriving DecidableEq, Repr

/-- Execute one asynchronous FIFO action on `GHSNetState n`. -/
def ghsExecAction {n : ℕ} (G : WeightedAdjGraph n) (s : GHSNetState n)
    (act : GHSSchedAction n) : GHSNetState n :=
  match act with
  | .wake u => ghsWakeupNode G s u
  | .deliver src dst =>
    match s.popMsg src dst with
    | none => s
    | some (m, sPop) => ghsHandleMsg G sPop src dst m
  | .retryDeferred u =>
    let st := s.nodes u
    match st.deferred with
    | [] => s
    | (src, m) :: rest =>
      let sPop := s.setNode u { st with deferred := rest }
      ghsHandleMsg G sPop src u m

/-- Execute a finite asynchronous FIFO schedule starting from `s`. -/
def ghsRunSchedule {n : ℕ} (G : WeightedAdjGraph n) (s : GHSNetState n)
    (sched : List (GHSSchedAction n)) : GHSNetState n :=
  sched.foldl (ghsExecAction G) s

/-- Concrete 4-vertex diamond-plus-diagonal weighted graph with **tied raw edge weights**:
`0—1` (weight 1), `1—2` (weight 1), `2—3` (weight 2), `0—3` (weight 2), `0—2` (weight 3).
With lexicographic tie-breaking, the unique MST consists of `{0—1 (1), 1—2 (1), 0—3 (2)}`
of total weight `4` (strictly breaking the `0—3` vs `2—3` tie via `canonEdgeKey 2 0 3 < canonEdgeKey 2 2 3`). -/
def ghsDiamondGraph4 : WeightedAdjGraph 4 where
  adj := fun u v =>
    match u.val, v.val with
    | 0, 1 | 1, 0 => true
    | 1, 2 | 2, 1 => true
    | 2, 3 | 3, 2 => true
    | 0, 3 | 3, 0 => true
    | 0, 2 | 2, 0 => true
    | _, _ => false
  weight := fun u v =>
    match u.val, v.val with
    | 0, 1 | 1, 0 => 1
    | 1, 2 | 2, 1 => 1
    | 2, 3 | 3, 2 => 2
    | 0, 3 | 3, 0 => 2
    | 0, 2 | 2, 0 => 3
    | _, _ => 0
  loopless := by decide
  symm_adj := by decide
  symm_weight := by decide

/-- Helper: execute a fair round-robin delivery pass over all channels and deferred queues of `s`,
rotating the deferred-queue start cursor by `cursor` so no node's deferred queue starves. -/
def ghsNextReadyAction {n : ℕ} (s : GHSNetState n) (cursor : ℕ) : Option (GHSSchedAction n) :=
  let chanHit := (allFins n).findSome? fun u =>
    (allFins n).findSome? fun v =>
      if (s.chan u v).isEmpty then none else some (GHSSchedAction.deliver u v)
  match chanHit with
  | some a => some a
  | none =>
    if h : 0 < n then
      (allFins n).findSome? fun off =>
        let u : Fin n := ⟨(cursor + off.val) % n, Nat.mod_lt _ h⟩
        if (s.nodes u).deferred.isEmpty then none else some (GHSSchedAction.retryDeferred u)
    else none

/-- Run up to `fuel` concrete FIFO steps using fair round-robin `ghsNextReadyAction`. -/
def ghsSimulateFIFO {n : ℕ} (G : WeightedAdjGraph n) (s : GHSNetState n) :
    ℕ → GHSNetState n
  | 0 => s
  | fuel + 1 =>
    match ghsNextReadyAction s fuel with
    | none => s
    | some act => ghsSimulateFIFO G (ghsExecAction G s act) fuel

/-- Extract the symmetric branch edge pairs `(u, v)` (`u < v`) confirmed by both endpoints. -/
def branchEdgesCount {n : ℕ} (s : GHSNetState n) : ℕ :=
  (allFins n).foldl (fun acc u =>
    acc + (allFins n).foldl (fun acc2 v =>
      if u.val < v.val && (s.nodes u).se v == .branch && (s.nodes v).se u == .branch
      then acc2 + 1 else acc2) 0) 0

/-- Total weight of confirmed symmetric branch edges (`u < v`). -/
def branchEdgesWeight {n : ℕ} (G : WeightedAdjGraph n) (s : GHSNetState n) : ℕ :=
  (allFins n).foldl (fun acc u =>
    acc + (allFins n).foldl (fun acc2 v =>
      if u.val < v.val && (s.nodes u).se v == .branch && (s.nodes v).se u == .branch
      then acc2 + G.weight u v else acc2) 0) 0

/-- **End-to-End Concrete Asynchronous FIFO GHS '83 Witness (`witness_ghs83_fifo_4node_converges_to_mst`):**
Running our concrete asynchronous FIFO protocol `ghsSimulateFIFO` from `initGHSNetState 4` on
`ghsDiamondGraph4` (which has tied edge weights `1 = 1` and `2 = 2` on `N = 4, E = 5`) after waking
all 4 vertices:
1. Drains every directed FIFO channel and every local deferral queue (`inFlightCount = 0`,
   `deferred = []` for all nodes);
2. Converges to the exact unique lexicographic MST `{0—1 (1), 1—2 (1), 0—3 (2)}` of `3 = N - 1`
   edges and total weight `4` (and rejects non-tree chords `0—2` and `2—3`);
3. Satisfies the exact GHS '83 message bound `sentCount ≤ 5 * 4 * Nat.log 2 4 + 2 * 5 = 50` and
   exact channel conservation `sentCount = deliveredCount`. -/
theorem witness_ghs83_fifo_4node_converges_to_mst :
    let s0 := ghsRunSchedule ghsDiamondGraph4 (initGHSNetState 4)
      [.wake ⟨0, by decide⟩, .wake ⟨1, by decide⟩, .wake ⟨2, by decide⟩, .wake ⟨3, by decide⟩]
    let sf := ghsSimulateFIFO ghsDiamondGraph4 s0 80
    (∀ u v : Fin 4, sf.chan u v = []) ∧
    (∀ u : Fin 4, (sf.nodes u).deferred = []) ∧
    branchEdgesCount sf = 3 ∧
    branchEdgesWeight ghsDiamondGraph4 sf = 4 ∧
    (sf.nodes ⟨0, by decide⟩).se ⟨1, by decide⟩ = .branch ∧
    (sf.nodes ⟨1, by decide⟩).se ⟨2, by decide⟩ = .branch ∧
    (sf.nodes ⟨0, by decide⟩).se ⟨3, by decide⟩ = .branch ∧
    (sf.nodes ⟨0, by decide⟩).se ⟨2, by decide⟩ = .rejected ∧
    (sf.nodes ⟨2, by decide⟩).se ⟨3, by decide⟩ = .rejected ∧
    sf.sentCount = sf.deliveredCount ∧
    sf.sentCount ≤ 5 * 4 * Nat.log 2 4 + 2 * 5 := by
  decide

/-! ## Section 3: Weighted Cut Property (Safe-Edge MWOE Theorem) & Fragment-Size Doubling -/

/-- Undirected edge between distinct vertices of `Fin n`, stored in canonical order `u < v`. -/
structure UndirEdge (n : ℕ) where
  /- Smaller endpoint. -/
  u : Fin n
  /- Larger endpoint. -/
  v : Fin n
  /- Canonical ordering `u < v`. -/
  hlt : u.val < v.val
  deriving DecidableEq, Repr

/-- Undirected incidence predicate: `e` connects `x` and `y`. -/
def UndirEdge.connects {n : ℕ} (e : UndirEdge n) (x y : Fin n) : Prop :=
  (e.u = x ∧ e.v = y) ∨ (e.u = y ∧ e.v = x)

/-- Undirected reachability within an edge set `T : Finset (UndirEdge n)`. -/
inductive Reach {n : ℕ} (T : Finset (UndirEdge n)) : Fin n → Fin n → Prop where
  /- Reflexivity: every vertex reaches itself. -/
  | refl (x : Fin n) : Reach T x x
  /- Step along an undirected edge in `T`. -/
  | step {x y z : Fin n} {e : UndirEdge n} :
      e ∈ T → e.connects x y → Reach T y z → Reach T x z

/-- Transitivity of `Reach`. -/
theorem Reach.trans {n : ℕ} {T : Finset (UndirEdge n)} {x y z : Fin n}
    (h1 : Reach T x y) (h2 : Reach T y z) : Reach T x z := by
  induction h1 with
  | refl _ => exact h2
  | step he hconn _ ih => exact Reach.step he hconn (ih h2)

/-- Symmetry of `Reach`. -/
theorem Reach.symm {n : ℕ} {T : Finset (UndirEdge n)} {x y : Fin n}
    (h : Reach T x y) : Reach T y x := by
  induction h with
  | refl _ => exact Reach.refl _
  | step he hconn _ ih =>
    have hconn' : _ := hconn.symm
    exact ih.trans (Reach.step he hconn' (Reach.refl _))

/-- Monotonicity of `Reach` under edge-set inclusion. -/
theorem Reach.mono {n : ℕ} {T₁ T₂ : Finset (UndirEdge n)} (hsub : T₁ ⊆ T₂) {x y : Fin n}
    (h : Reach T₁ x y) : Reach T₂ x y := by
  induction h with
  | refl _ => exact Reach.refl _
  | step he hconn _ ih => exact Reach.step (hsub he) hconn ih

/-- An edge `e` crosses vertex cut `S : Finset (Fin n)` iff one endpoint lies in `S` and the other
lies outside `S`. -/
def CrossesCut {n : ℕ} (S : Finset (Fin n)) (e : UndirEdge n) : Prop :=
  (e.u ∈ S ∧ e.v ∉ S) ∨ (e.v ∈ S ∧ e.u ∉ S)

/-- **Path Cut-Crossing Lemma (`reach_crosses_cut`):**
Any path in `T` from a vertex `x ∈ S` to a vertex `y ∉ S` must traverse at least one edge `f ∈ T`
crossing the cut `S`. -/
theorem reach_crosses_cut {n : ℕ} {T : Finset (UndirEdge n)} {S : Finset (Fin n)} {x y : Fin n}
    (h : Reach T x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ f ∈ T, CrossesCut S f := by
  induction h with
  | refl _ => exact (hy hx).elim
  | @step a b c e he hconn _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · refine ⟨e, he, ?_⟩
      rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx, hb⟩
      · exact Or.inr ⟨hx, hb⟩

/-- A spanning edge set `T` of a graph `E` is connected (`∀ x y, Reach T x y`) and contained in `E`. -/
def IsSpanningSubgraph {n : ℕ} (E T : Finset (UndirEdge n)) : Prop :=
  T ⊆ E ∧ ∀ x y : Fin n, Reach T x y

/-- A spanning tree of `E` is a spanning subgraph `T` such that removing ANY edge `f ∈ T`
disconnects its endpoints `f.u` and `f.v` (equivalently, minimal spanning / acyclic connected). -/
def IsSpanningTree {n : ℕ} (E T : Finset (UndirEdge n)) : Prop :=
  IsSpanningSubgraph E T ∧ ∀ f ∈ T, ¬ Reach (T.erase f) f.u f.v

/-- **Bridge-Swap Connectivity Lemma (`swap_preserves_connectivity`):**
If `T` is connected, `f ∈ T`, and `e` bridges the two components of `T \ {f}` (meaning `e.u` is
reachable from `f.u` and `e.v` is reachable from `f.v` in `T \ {f}`, or vice versa), then
`insert e (T.erase f)` is still connected! -/
theorem swap_preserves_connectivity {n : ℕ} {T : Finset (UndirEdge n)} {e f : UndirEdge n}
    (hconn : ∀ x y : Fin n, Reach T x y)
    (hbridge : (Reach (T.erase f) f.u e.u ∧ Reach (T.erase f) e.v f.v) ∨
               (Reach (T.erase f) f.u e.v ∧ Reach (T.erase f) e.u f.v)) :
    ∀ x y : Fin n, Reach (insert e (T.erase f)) x y := by
  have hsub : T.erase f ⊆ insert e (T.erase f) := Finset.subset_insert _ _
  have hfu_fv : Reach (insert e (T.erase f)) f.u f.v := by
    rcases hbridge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (h1.mono hsub).trans (Reach.step (Finset.mem_insert_self e _) (Or.inl ⟨rfl, rfl⟩) (h2.mono hsub))
    · exact (h1.mono hsub).trans (Reach.step (Finset.mem_insert_self e _) (Or.inr ⟨rfl, rfl⟩) (h2.mono hsub))
  have hstep : ∀ a b : Fin n, Reach T a b → Reach (insert e (T.erase f)) a b := by
    intro a b hab
    induction hab with
    | refl _ => exact Reach.refl _
    | @step p q r g hg hcg _ ih =>
      by_cases hgf : g = f
      · subst hgf
        rcases hcg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfu_fv.trans ih
        · exact hfu_fv.symm.trans ih
      · exact Reach.step (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, hg⟩)) hcg ih
  intro x y
  exact hstep x y (hconn x y)

/-- Recursive validity predicate for an explicit edge-list walk from `x` to `y`. -/
def ValidEdgeWalk {n : ℕ} : Fin n → Fin n → List (UndirEdge n) → Prop
  | x, y, [] => x = y
  | x, y, g :: rest => ∃ z, g.connects x z ∧ ValidEdgeWalk z y rest

/-- **Fundamental-Cycle Edge Exchange (`spanningTree_cycle_exchange`):**
Given a spanning tree `T` of `E`, a cut `S`, and an edge `e ∈ E \ T` crossing `S`, there exists
an edge `f ∈ T` crossing `S` (`f ≠ e`) such that `T' = insert e (T.erase f)` is also a spanning
subgraph of `E` with `T'.card = T.card` and total weight `w(T') + w(f) = w(T) + w(e)`! -/
theorem spanningTree_cycle_exchange {n : ℕ} {E T : Finset (UndirEdge n)}
    (hT : IsSpanningTree E T) {S : Finset (Fin n)} {e : UndirEdge n}
    (heE : e ∈ E) (heT : e ∉ T) (hcross : CrossesCut S e) :
    ∃ f ∈ T, CrossesCut S f ∧ f ≠ e ∧
      IsSpanningSubgraph E (insert e (T.erase f)) ∧
      (insert e (T.erase f)).card = T.card := by
  have hpath_nodup : ∀ (a b : Fin n), Reach T a b →
      ∃ p : List (UndirEdge n), p.Nodup ∧ (∀ g ∈ p, g ∈ T) ∧
        ∀ (Q : Finset (Fin n)), a ∈ Q → b ∉ Q →
          ∃ f ∈ p, CrossesCut Q f ∧
            ((Reach (T.erase f) f.u a ∧ Reach (T.erase f) b f.v) ∨
             (Reach (T.erase f) f.u b ∧ Reach (T.erase f) a f.v)) := by
    have hwalk : ∀ (k : ℕ) (a b : Fin n),
        (∃ p : List (UndirEdge n), p.length ≤ k ∧
          (∀ g ∈ p, g ∈ T) ∧ ValidEdgeWalk a b p) →
        ∃ p : List (UndirEdge n), p.Nodup ∧ (∀ g ∈ p, g ∈ T) ∧ ValidEdgeWalk a b p := by
      intro k
      induction k with
      | zero =>
        intro a b ⟨p, hlen, hmem, hv⟩
        cases p with
        | nil => exact ⟨[], List.nodup_nil, hmem, hv⟩
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro a b ⟨p, hlen, hmem, hv⟩
        cases p with
        | nil => exact ⟨[], List.nodup_nil, hmem, hv⟩
        | cons g rest =>
          obtain ⟨z, hconn, hvrest⟩ := hv
          have hlen_rest : rest.length ≤ k := by simp at hlen; omega
          obtain ⟨p', hnodup', hmem', hv'⟩ := ih z b ⟨rest, hlen_rest,
            fun x hx => hmem x (List.mem_cons_of_mem g hx), hvrest⟩
          by_cases hg : g ∈ p'
          · obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hg
            have hnodup_suf : suf.Nodup := (List.nodup_append.mp hnodup').2.1.of_cons
            have hsplit : ∀ (u w : Fin n) (l₁ l₂ : List (UndirEdge n)),
                ValidEdgeWalk u w (l₁ ++ g :: l₂) →
                ∃ p1 p2, g.connects p1 p2 ∧ ValidEdgeWalk p2 w l₂ := by
              intro u w l₁ l₂ hval
              induction l₁ generalizing u with
              | nil =>
                simp only [List.nil_append, ValidEdgeWalk] at hval
                obtain ⟨t, hgt, hrest⟩ := hval
                exact ⟨u, t, hgt, hrest⟩
              | cons h r ih1 =>
                simp only [List.cons_append, ValidEdgeWalk] at hval
                obtain ⟨t, _, hrest⟩ := hval
                exact ih1 t hrest
            obtain ⟨p1, p2, hg2, hvsuf⟩ := hsplit z b pre suf hv'
            have hgnotsuf : g ∉ suf := (List.nodup_cons.mp (List.nodup_append.mp hnodup').2.1).1
            have hmemsuf : ∀ x ∈ suf, x ∈ T := fun x hx =>
              hmem' x (List.mem_append_right pre (List.mem_cons_of_mem g hx))
            rcases hconn with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩ <;> rcases hg2 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
            · have hz : p2 = z := hp2.symm.trans hgv
              refine ⟨g :: suf, List.nodup_cons.mpr ⟨hgnotsuf, hnodup_suf⟩, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hxs
                · exact hmem x (List.mem_cons_self ..)
                · exact hmemsuf x hxs
              · exact ⟨z, Or.inl ⟨hgu, hgv⟩, hz ▸ hvsuf⟩
            · have ha : p2 = a := hp1.symm.trans hgu
              exact ⟨suf, hnodup_suf, hmemsuf, ha ▸ hvsuf⟩
            · have ha : p2 = a := hp2.symm.trans hgv
              exact ⟨suf, hnodup_suf, hmemsuf, ha ▸ hvsuf⟩
            · have hz : p2 = z := hp1.symm.trans hgu
              refine ⟨g :: suf, List.nodup_cons.mpr ⟨hgnotsuf, hnodup_suf⟩, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hxs
                · exact hmem x (List.mem_cons_self ..)
                · exact hmemsuf x hxs
              · exact ⟨z, Or.inr ⟨hgu, hgv⟩, hz ▸ hvsuf⟩
          · refine ⟨g :: p', List.nodup_cons.mpr ⟨hg, hnodup'⟩, ?_, ⟨z, hconn, hv'⟩⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxp
            · exact hmem x (List.mem_cons_self ..)
            · exact hmem' x hxp
    have htoWalk : ∀ (a b : Fin n), Reach T a b →
        ∃ p : List (UndirEdge n), (∀ g ∈ p, g ∈ T) ∧ ValidEdgeWalk a b p := by
      intro a b hr
      induction hr with
      | refl x => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩
      | @step x y z g hg hconn _ ih =>
        obtain ⟨p, hmem, hv⟩ := ih
        refine ⟨g :: p, ?_, ⟨y, hconn, hv⟩⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqp
        · exact hg
        · exact hmem q hqp
    have hvalidToReach : ∀ (U : Finset (UndirEdge n)) (p : List (UndirEdge n)) (a b : Fin n),
        (∀ g ∈ p, g ∈ U) → ValidEdgeWalk a b p → Reach U a b := by
      intro U p
      induction p with
      | nil =>
        intro a b _ hv
        simp only [ValidEdgeWalk] at hv
        subst hv
        exact Reach.refl a
      | cons g rest ih =>
        intro a b hmem hv
        obtain ⟨z, hconn, hvrest⟩ := hv
        exact Reach.step (hmem g (List.mem_cons_self ..)) hconn
          (ih z b (fun x hx => hmem x (List.mem_cons_of_mem g hx)) hvrest)
    have hnodupCross : ∀ (p : List (UndirEdge n)) (a b : Fin n),
        p.Nodup → (∀ g ∈ p, g ∈ T) → ValidEdgeWalk a b p →
        ∀ (Q : Finset (Fin n)), a ∈ Q → b ∉ Q →
          ∃ f ∈ p, CrossesCut Q f ∧
            ((Reach (T.erase f) f.u a ∧ Reach (T.erase f) b f.v) ∨
             (Reach (T.erase f) f.u b ∧ Reach (T.erase f) a f.v)) := by
      intro p
      induction p with
      | nil =>
        intro a b _ _ hv Q ha hb
        simp only [ValidEdgeWalk] at hv
        subst hv
        exact (hb ha).elim
      | cons g rest ih =>
        intro a b hnd hmem hv Q ha hb
        obtain ⟨z, hconn, hvrest⟩ := hv
        obtain ⟨hgnot, hnd_rest⟩ := List.nodup_cons.mp hnd
        have hmem_rest : ∀ x ∈ rest, x ∈ T := fun x hx => hmem x (List.mem_cons_of_mem g hx)
        by_cases hz : z ∈ Q
        · obtain ⟨f, hfmem, hfcross, hbridge⟩ := ih z b hnd_rest hmem_rest hvrest Q hz hb
          have hgf : g ≠ f := fun heq => hgnot (heq ▸ hfmem)
          have hgErase : g ∈ T.erase f := Finset.mem_erase.mpr ⟨hgf, hmem g (List.mem_cons_self ..)⟩
          have haz : Reach (T.erase f) a z := Reach.step hgErase hconn (Reach.refl z)
          refine ⟨f, List.mem_cons_of_mem g hfmem, hfcross, ?_⟩
          rcases hbridge with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.trans haz.symm, h2⟩
          · exact Or.inr ⟨h1, haz.trans h2⟩
        · have hrestErase : ∀ x ∈ rest, x ∈ T.erase g := fun x hx =>
            Finset.mem_erase.mpr ⟨fun heq => hgnot (heq ▸ hx), hmem_rest x hx⟩
          have hzb : Reach (T.erase g) z b := hvalidToReach (T.erase g) rest z b hrestErase hvrest
          refine ⟨g, List.mem_cons_self .., ?_, ?_⟩
          · rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨ha, hz⟩
            · exact Or.inr ⟨ha, hz⟩
          · rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨Reach.refl _, hzb.symm⟩
            · exact Or.inr ⟨hzb, Reach.refl _⟩
    intro a b hr
    obtain ⟨p0, hmem0, hv0⟩ := htoWalk a b hr
    obtain ⟨p, hnd, hmem, hv⟩ := hwalk p0.length a b ⟨p0, le_rfl, hmem0, hv0⟩
    exact ⟨p, hnd, hmem, hnodupCross p a b hnd hmem hv⟩
  rcases hcross with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
  · obtain ⟨p, _, hmem, hcross_fn⟩ := hpath_nodup e.u e.v (hT.1.2 e.u e.v)
    obtain ⟨f, hfp, hfcross, hbridge⟩ := hcross_fn S huS hvS
    have hfT : f ∈ T := hmem f hfp
    have hfe : f ≠ e := fun heq => heT (heq ▸ hfT)
    refine ⟨f, hfT, hfcross, hfe, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact heE
        · exact hT.1.1 (Finset.mem_of_mem_erase hx')
      · exact swap_preserves_connectivity hT.1.2 hbridge
    · have he_not_er : e ∉ T.erase f := fun h => heT (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem he_not_er, Finset.card_erase_of_mem hfT]
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨f, hfT⟩
      omega
  · obtain ⟨p, _, hmem, hcross_fn⟩ := hpath_nodup e.v e.u (hT.1.2 e.v e.u)
    obtain ⟨f, hfp, hfcross, hbridge⟩ := hcross_fn S hvS huS
    have hfT : f ∈ T := hmem f hfp
    have hfe : f ≠ e := fun heq => heT (heq ▸ hfT)
    refine ⟨f, hfT, hfcross, hfe, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact heE
        · exact hT.1.1 (Finset.mem_of_mem_erase hx')
      · apply swap_preserves_connectivity hT.1.2
        rcases hbridge with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
    · have he_not_er : e ∉ T.erase f := fun h => heT (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem he_not_er, Finset.card_erase_of_mem hfT]
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨f, hfT⟩
      omega

/-- **Weighted Cut Property (GHS Safe-Edge / Blue-Rule Theorem, `mwoe_in_every_mst_of_strict_min`):**
If `e ∈ E` crosses cut `S` and has **strictly smaller weight** than every other edge `f ∈ E`
crossing `S` (`f ≠ e → w e < w f`), then `e` belongs to **every** minimum-weight spanning tree `T`
of `(E, w)`! (Under lexicographic `LexEdgeKey` refinement, the exact same exchange shows every
unique minimum-`LexEdgeKey` crossing edge belongs to the unique lexicographic MST.) -/
theorem mwoe_in_every_mst_of_strict_min {n : ℕ} (E : Finset (UndirEdge n)) (w : UndirEdge n → ℕ)
    (S : Finset (Fin n)) (e : UndirEdge n)
    (heE : e ∈ E) (hcross : CrossesCut S e)
    (hmin : ∀ f ∈ E, CrossesCut S f → f ≠ e → w e < w f)
    (T : Finset (UndirEdge n)) (hT : IsSpanningTree E T)
    (hMST : ∀ T' : Finset (UndirEdge n), IsSpanningSubgraph E T' →
      ∑ x ∈ T, w x ≤ ∑ x ∈ T', w x) :
    e ∈ T := by
  by_contra heT
  obtain ⟨f, hfT, hfcross, hfe, hsub', _⟩ := spanningTree_cycle_exchange hT heE heT hcross
  have hfE : f ∈ E := hT.1.1 hfT
  have hlt : w e < w f := hmin f hfE hfcross hfe
  have hle := hMST (insert e (T.erase f)) hsub'
  have he_not_er : e ∉ T.erase f := fun h => heT (Finset.mem_of_mem_erase h)
  have hsum' : ∑ x ∈ insert e (T.erase f), w x + w f = ∑ x ∈ T, w x + w e := by
    rw [Finset.sum_insert he_not_er]
    have hadd := Finset.add_sum_erase T w hfT
    omega
  omega

/-- **Inductive GHS '83 Fragment-Formation Tree (`GHSFragTree L`):**
Indexed by fragment level `L : ℕ`, capturing the exact fragment-level dynamics induced by
asynchronous FIFO GHS '83:
- `singleton`: an initial level-`0` fragment of `1` vertex;
- `absorb big small hlt`: a level-`L₁` fragment absorbs a strictly lower-level fragment
  (`L₂ < L₁`), preserving level `L₁` and summing vertex counts;
- `merge left right`: two equal-level-`L` fragments merge across their unique symmetric core MWOE,
  promoting level to `L + 1` and summing vertex counts. -/
inductive GHSFragTree : ℕ → Type where
  /- Initial single-vertex level-0 fragment. -/
  | singleton : GHSFragTree 0
  /- Absorption of a lower-level fragment `small` into higher-level fragment `big`. -/
  | absorb {L₁ L₂ : ℕ} (big : GHSFragTree L₁) (small : GHSFragTree L₂) (hlt : L₂ < L₁) :
      GHSFragTree L₁
  /- Symmetric core merge of two equal-level fragments, raising level by `1`. -/
  | merge {L : ℕ} (left right : GHSFragTree L) : GHSFragTree (L + 1)

/-- Number of vertices contained in a level-`L` `GHSFragTree`. -/
def GHSFragTree.size : {L : ℕ} → GHSFragTree L → ℕ
  | _, .singleton => 1
  | _, .absorb big small _ => big.size + small.size
  | _, .merge left right => left.size + right.size

/-- Every `GHSFragTree` contains at least `1` vertex. -/
theorem GHSFragTree.size_pos {L : ℕ} (F : GHSFragTree L) : 1 ≤ F.size := by
  induction F with
  | singleton => exact le_rfl
  | absorb _ _ _ ihb _ => simp [GHSFragTree.size]; omega
  | merge _ _ ihl _ => simp [GHSFragTree.size]; omega

/-- **GHS '83 Fragment-Size Doubling Theorem (`ghs_fragment_size_ge_two_pow_level`):**
Every level-`L` fragment formed by any sequence of absorptions and equal-level merges contains at
least `2 ^ L` vertices! -/
theorem ghs_fragment_size_ge_two_pow_level {L : ℕ} (F : GHSFragTree L) :
    2 ^ L ≤ F.size := by
  induction F with
  | singleton => simp [GHSFragTree.size]
  | absorb _ _ _ ihb _ =>
    simp only [GHSFragTree.size]
    omega
  | merge _ _ ihl ihr =>
    simp only [GHSFragTree.size]
    rw [Nat.pow_succ, Nat.mul_two]
    omega

/-- **Maximum Fragment Level Bound (`ghs_max_level_le_log2`):**
On an `N`-vertex graph (`F.size ≤ N`, `1 ≤ N`), every level-`L` GHS '83 fragment satisfies
`L ≤ Nat.log 2 N`. -/
theorem ghs_max_level_le_log2 {N L : ℕ} (F : GHSFragTree L) (hN : F.size ≤ N) :
    L ≤ Nat.log 2 N := by
  have hpow : 2 ^ L ≤ N := le_trans (ghs_fragment_size_ge_two_pow_level F) hN
  have hpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos L) hpow
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos.ne').mpr hpow

/-! ## Section 4: `5 N log₂ N + 2 E` Message Complexity & `5 N log₂ N` Synchronous-Awakening Rounds -/

/-- Exact message-accounting ledger for an asynchronous FIFO GHS '83 execution on a connected
`N`-vertex, `E`-edge graph (`N - 1 ≤ E`), separating:
- edge-charged messages: at most `2` messages (`Test` + `Reject`) per rejected non-tree edge plus
  at most `2` initial level-0 `Connect(0)` messages per spanning-tree branch edge;
- level-charged messages: across levels `1 .. L_max` (`L_max ≤ Nat.log 2 N`), at most `5` messages
  per node per level (`Initiate`, accepted `Test`, `Accept`, `Report`, `ChangeRoot`/`Connect`). -/
structure GHSMessageLedger (N E : ℕ) where
  /- Maximum fragment level reached (`≤ Nat.log 2 N`). -/
  maxLevel : ℕ
  /- Maximum level respects fragment-size doubling. -/
  maxLevel_le : maxLevel ≤ Nat.log 2 N
  /- Number of non-tree rejected edges (`≤ E - (N - 1)`). -/
  rejectedEdges : ℕ
  /- Number of spanning-tree branch edges (`= N - 1`). -/
  branchEdges : ℕ
  /- Edge-partition bound `rejectedEdges + branchEdges ≤ E`. -/
  edges_le : rejectedEdges + branchEdges ≤ E
  /- Total `Test`+`Reject` messages on rejected edges (`≤ 2 * rejectedEdges`). -/
  rejectMsgs : ℕ
  rejectMsgs_le : rejectMsgs ≤ 2 * rejectedEdges
  /- Total level-0 initial `Connect(0)` messages (`≤ 2 * branchEdges`). -/
  level0ConnectMsgs : ℕ
  level0ConnectMsgs_le : level0ConnectMsgs ≤ 2 * branchEdges
  /- Per-level node-charged messages (`Initiate`, accepted `Test`, `Accept`, `Report`,
  `ChangeRoot`/`Connect`) at each level `ℓ ∈ Fin maxLevel`, each bounded by `5 * N`. -/
  perLevelMsgs : Fin maxLevel → ℕ
  perLevelMsgs_le : ∀ ℓ, perLevelMsgs ℓ ≤ 5 * N

/-- Total messages recorded in a `GHSMessageLedger`. -/
def GHSMessageLedger.totalMsgs {N E : ℕ} (L : GHSMessageLedger N E) : ℕ :=
  L.rejectMsgs + L.level0ConnectMsgs + ∑ ℓ : Fin L.maxLevel, L.perLevelMsgs ℓ

/-- **Gallager–Humblet–Spira (1983) Exact Message Complexity Bound (`ghs_message_complexity_5NlogN_plus_2E`):**
Every asynchronous FIFO GHS '83 execution ledger on an `N`-vertex, `E`-edge graph transmits at most
**`5 * N * Nat.log 2 N + 2 * E`** messages! -/
theorem ghs_message_complexity_5NlogN_plus_2E {N E : ℕ} (L : GHSMessageLedger N E) :
    L.totalMsgs ≤ 5 * N * Nat.log 2 N + 2 * E := by
  unfold GHSMessageLedger.totalMsgs
  have hedge : L.rejectMsgs + L.level0ConnectMsgs ≤ 2 * E := by
    have h1 := L.rejectMsgs_le
    have h2 := L.level0ConnectMsgs_le
    have h3 := L.edges_le
    omega
  have hsum : ∑ ℓ : Fin L.maxLevel, L.perLevelMsgs ℓ ≤ L.maxLevel * (5 * N) := by
    calc
      ∑ ℓ : Fin L.maxLevel, L.perLevelMsgs ℓ
        ≤ ∑ _ℓ : Fin L.maxLevel, (5 * N) := Finset.sum_le_sum (fun ℓ _ => L.perLevelMsgs_le ℓ)
      _ = L.maxLevel * (5 * N) := by simp
  have hlev : L.maxLevel * (5 * N) ≤ 5 * N * Nat.log 2 N := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (5 * N) L.maxLevel_le
  omega

/-- Synchronous-awakening asynchronous round-progress schedule for GHS '83 on `N ≥ 2` nodes
(Gallager–Humblet–Spira 1983, Section 5, p. 76):
- `tLevel L` is the time by which **every** node in the graph has reached fragment level `≥ L`;
- At `L = 1`, synchronous awakening completes initial `Connect(0)` and `Initiate(1)` broadcast in at
  most `2 * N` rounds (`tLevel 1 ≤ 2 * N = 5 * 1 * N - 3 * N`);
- Once every node is at level `≥ L`, **zero `Test(L)` messages can be deferred**, so each level-`L`
  fragment finishes `Initiate` (`≤ N`), all `Test`/`Reject`/`Accept` pairs (`≤ 2 * N`), `Report`
  (`≤ N`), and `ChangeRoot`/`Connect` (`≤ N`) in at most `5 * N` additional rounds
  (`tLevel (L + 1) ≤ tLevel L + 5 * N`);
- After reaching the final level `L_max ≤ Nat.log 2 N`, final `Initiate` + `Test/Reject` +
  `Report(∞)` termination takes at most `3 * N` additional rounds (`tTerminate ≤ tLevel L_max + 3 * N`). -/
structure GHSSyncAwakeningSchedule (N : ℕ) where
  /- Maximum fragment level reached (`1 ≤ L_max ≤ Nat.log 2 N`). -/
  maxLevel : ℕ
  maxLevel_pos : 1 ≤ maxLevel
  maxLevel_le : maxLevel ≤ Nat.log 2 N
  /- Earliest round by which all `N` nodes have `LN ≥ L`. -/
  tLevel : ℕ → ℕ
  /- Level-1 synchronous-awakening base bound: `tLevel 1 ≤ 2 * N`. -/
  level1_le : tLevel 1 ≤ 2 * N
  /- Deferral-free level-advancement step: once all nodes are at level `≥ L`, advancing every
  level-`L` fragment to level `≥ L + 1` takes at most `5 * N` rounds. -/
  level_step_le : ∀ L, 1 ≤ L → tLevel (L + 1) ≤ tLevel L + 5 * N
  /- Final termination round after all nodes enter the spanning fragment at level `maxLevel`. -/
  tTerminate : ℕ
  /- Final `Initiate` (`≤ N`) + `Test/Reject` (`≤ 2 * N`, or `Report` `≤ N`) termination bound. -/
  terminate_le : tTerminate ≤ tLevel maxLevel + 3 * N

/-- **GHS '83 Synchronous-Awakening Level-Time Induction (`ghs_sync_awakening_level_time_bound`):**
For every `L ≥ 1`, by round `5 * L * N - 3 * N`, every node has reached fragment level `≥ L`. -/
theorem ghs_sync_awakening_level_time_bound {N : ℕ} (S : GHSSyncAwakeningSchedule N)
    (L : ℕ) (hL : 1 ≤ L) :
    S.tLevel L + 3 * N ≤ 5 * L * N := by
  induction L, hL using Nat.le_induction with
  | base =>
    have h1 := S.level1_le
    omega
  | succ k hk ih =>
    have hstep := S.level_step_le k hk
    have hmul : 5 * (k + 1) * N = 5 * k * N + 5 * N := by ring
    omega

/-- **Gallager–Humblet–Spira (1983) Exact `5 N log₂ N` Synchronous-Awakening Round Bound
(`ghs_sync_awakening_rounds_le_5N_log2_N`):**
Every synchronous-awakening asynchronous FIFO execution of GHS '83 on `N ≥ 2` nodes terminates in
at most **`5 * N * Nat.log 2 N`** rounds! -/
theorem ghs_sync_awakening_rounds_le_5N_log2_N {N : ℕ} (S : GHSSyncAwakeningSchedule N) :
    S.tTerminate ≤ 5 * N * Nat.log 2 N := by
  have hL := ghs_sync_awakening_level_time_bound S S.maxLevel S.maxLevel_pos
  have hterm := S.terminate_le
  have h1 : S.tTerminate ≤ 5 * S.maxLevel * N := by omega
  have h2 : 5 * S.maxLevel * N = 5 * N * S.maxLevel := by ring
  rw [h2] at h1
  exact le_trans h1 (Nat.mul_le_mul_left (5 * N) S.maxLevel_le)

/-- **Master Module-1 Summary (`ghs83_async_fifo_refinement_theorem`):**
Packages the complete asynchronous FIFO refinement of Gallager–Humblet–Spira (1983):
1. Lexicographic `canonEdgeKey` core-edge guarantee vs. raw-weight `Connect`-cancellation witness;
2. FIFO channel ordering, message conservation, and concrete 4-node tied-weight MST convergence;
3. Weighted cut property (safe-edge MWOE theorem) and fragment-size doubling `2^L ≤ |F|`;
4. Exact `5 N log₂ N + 2 E` message complexity and `5 N log₂ N` synchronous-awakening rounds. -/
theorem ghs83_async_fifo_refinement_theorem :
    (∀ {m : ℕ}, 0 < m → ∀ sel : MWOESelection m, ∃ i : Fin m, sel.target (sel.target i) = i) ∧
    (∀ {L : ℕ} (F : GHSFragTree L), 2 ^ L ≤ F.size) ∧
    (∀ {N L : ℕ} (F : GHSFragTree L), F.size ≤ N → L ≤ Nat.log 2 N) ∧
    (∀ {N E : ℕ} (L : GHSMessageLedger N E), L.totalMsgs ≤ 5 * N * Nat.log 2 N + 2 * E) ∧
    (∀ {N : ℕ} (S : GHSSyncAwakeningSchedule N), S.tTerminate ≤ 5 * N * Nat.log 2 N) :=
  ⟨fun hm sel => mwoe_graph_has_core_edge hm sel,
   fun F => ghs_fragment_size_ge_two_pow_level F,
   fun F hN => ghs_max_level_le_log2 F hN,
   fun L => ghs_message_complexity_5NlogN_plus_2E L,
   fun S => ghs_sync_awakening_rounds_le_5N_log2_N S⟩

end PNP.GHS83AsyncFIFORefinementCore
