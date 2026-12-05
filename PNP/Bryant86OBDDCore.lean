/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation

/-!
# Bryant (`1986`) Ordered Binary Decision Diagrams & Bottom-Up Reduction Core

This module formalizes concrete Ordered Binary Decision Diagrams (`OBDD n`) over an explicit
linear variable ordering `π : Equiv.Perm (Fin n)`, their Boolean evaluation semantics, the two
Bryant reduction rules (elimination of redundant nodes and maximal sharing / merging of identical
nodes), reachability pruning, hash-consed node insertion (`mkNode`), and a concrete bottom-up
reduction algorithm `reduceOBDD`.

## Main Components

1. **Concrete DAG Representation & Strict `π`-Ordering:**
   - `BDDNode n` (`sink b` or `branch var lo hi`) and `OBDD n` (finite node table `nodes` with
     `root : Nat`), plus the explicit ordering wrapper `OBDDWithOrder n`.
   - `nodeRank π nd` assigns rank `(π.symm v).val < n` to internal nodes testing `v` and rank `n`
     to terminal sinks.
   - `WellOrdered π G` requires `G.root < G.nodes.length`, in-bounds children, and strict rank
     increase along every edge, which automatically implies acyclicity without forcing a fixed
     topological node index order.
2. **Total Evaluation Semantics:**
   - `evalNode G.nodes u x` and `evalOBDD G x` evaluate with fixed fuel `n + 1`, proved exact via
     fuel-independence (`evalNode_sink`, `evalNode_branch`) and suffix-only variable dependence
     (`evalNode_eq_of_agree_ge_rank`).
3. **Reachability, Reduction Rules & Pruning:**
   - `Reachable`, `AllReachable`, `NoRedundant` (Bryant's Elimination Rule), `NoDuplicate`
     (Bryant's Merging / Isomorphism Rule), and `IsReduced π G`, together with executable decidable
     checkers `wellOrderedBool` and `isReducedBool`.
   - `pruneUnreachable G` compacts any well-ordered OBDD to its reachable subgraph while preserving
     evaluation, well-orderedness, `NoRedundant`, `NoDuplicate`, and never increasing node count.
4. **Bottom-Up Reduction Algorithm (`reduceOBDD`):**
   - Hash-consing constructor `mkNode` enforces both Bryant reduction rules incrementally on an
     append-only table.
   - `reduceOBDD π G` sweeps ranks from `n` down to `0` and prunes unreachable nodes, proving:
     - `reduceOBDD_eval`: `evalOBDD (reduceOBDD π G) x = evalOBDD G x`,
     - `reduceOBDD_isReduced`: `IsReduced π (reduceOBDD π G)`,
     - `reduceOBDD_size_le`: `(reduceOBDD π G).size ≤ G.size`.

## References

- Randal E. Bryant, *"Graph-Based Algorithms for Boolean Function Manipulation"*,
  *IEEE Transactions on Computers* C-35(8):677–691 (August 1986),
  `doi:10.1109/tc.1986.1676819`.
-/

namespace PNP.Bryant86OBDDCore

/-! ## Section 1: Concrete OBDD Data Structures & Variable Ordering -/

/-- A single vertex in a Binary Decision Diagram over `n` Boolean variables: either a terminal
constant sink `sink b` or an internal decision vertex `branch var lo hi` branching on `var`. -/
inductive BDDNode (n : Nat) where
  | sink (b : Bool)
  | branch (var : Fin n) (lo hi : Nat)
  deriving DecidableEq, Repr

/-- A concrete Ordered Binary Decision Diagram over `n` variables, represented by a finite node
table `nodes` and a designated `root` index. -/
structure OBDD (n : Nat) where
  -- Table of terminal and internal BDD vertices.
  nodes : List (BDDNode n)
  -- Index of the root vertex in `nodes`.
  root : Nat
  deriving DecidableEq, Repr

/-- Node count (size) of a concrete `OBDD n`. -/
def OBDD.size {n : Nat} (G : OBDD n) : Nat :=
  G.nodes.length

/-- Explicit pairing of an `OBDD n` with its variable ordering `π : Equiv.Perm (Fin n)`. -/
structure OBDDWithOrder (n : Nat) where
  -- Linear variable ordering: variable `order k` is tested at level `k`.
  order : Equiv.Perm (Fin n)
  -- Underlying BDD DAG.
  bdd : OBDD n

/-- Canonical 1-node constant OBDD evaluating to `b`. -/
def OBDD.const (n : Nat) (b : Bool) : OBDD n :=
  ⟨[.sink b], 0⟩

/-- Canonical 3-node single-variable OBDD evaluating to `x v`. -/
def OBDD.var (n : Nat) (v : Fin n) : OBDD n :=
  ⟨[.sink false, .sink true, .branch v 0 1], 2⟩

/-- Size of `OBDD.const n b` is `1`. -/
@[simp] theorem OBDD.size_const (n : Nat) (b : Bool) : (OBDD.const n b).size = 1 := rfl

/-- Size of `OBDD.var n v` is `3`. -/
@[simp] theorem OBDD.size_var (n : Nat) (v : Fin n) : (OBDD.var n v).size = 3 := rfl

/-- Extended `π`-rank of a `BDDNode`: internal nodes testing `v` have rank `(π.symm v).val < n`,
while terminal sinks have rank `n`. -/
def nodeRank {n : Nat} (π : Equiv.Perm (Fin n)) : BDDNode n → Nat
  | .sink _ => n
  | .branch v _ _ => (π.symm v).val

/-- Every `BDDNode` has `nodeRank π nd ≤ n`. -/
theorem nodeRank_le {n : Nat} (π : Equiv.Perm (Fin n)) (nd : BDDNode n) :
    nodeRank π nd ≤ n := by
  cases nd with
  | sink _ => exact Nat.le_refl n
  | branch v _ _ => exact Nat.le_of_lt (π.symm v).isLt

/-- Extended `π`-rank of vertex index `u` in node table `nodes` (defaulting to `n` out of bounds). -/
def idxRank {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) (u : Nat) : Nat :=
  match nodes[u]? with
  | some nd => nodeRank π nd
  | none => n

/-- Every index has `idxRank π nodes u ≤ n`. -/
theorem idxRank_le {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) (u : Nat) :
    idxRank π nodes u ≤ n := by
  unfold idxRank
  cases h : nodes[u]? with
  | none => exact Nat.le_refl n
  | some nd => exact nodeRank_le π nd

/-- `idxRank` of an in-bounds index equals `nodeRank` of its entry. -/
@[simp] theorem idxRank_getElem {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n))
    (u : Nat) (hu : u < nodes.length) :
    idxRank π nodes u = nodeRank π nodes[u] := by
  unfold idxRank
  rw [List.getElem?_eq_getElem hu]

/-- Strict `π`-ordering invariant on a node table: every internal node's children are in bounds and
have strictly larger `π`-rank than the parent. -/
def WellOrderedNodes {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) : Prop :=
  ∀ (u : Nat) (hu : u < nodes.length) (v : Fin n) (lo hi : Nat),
    nodes[u] = .branch v lo hi →
      lo < nodes.length ∧ hi < nodes.length ∧
      (π.symm v).val < idxRank π nodes lo ∧ (π.symm v).val < idxRank π nodes hi

/-- A concrete `OBDD n` is well-ordered under `π` iff its root is in bounds and its node table
obeys strict `π`-ordering. -/
structure WellOrdered {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : Prop where
  -- The root index is in bounds.
  root_lt : G.root < G.nodes.length
  -- Every internal node points to in-bounds children of strictly greater `π`-rank.
  nodes_wo : WellOrderedNodes π G.nodes

/-- Any well-ordered OBDD has at least one vertex (`1 ≤ G.size`). -/
theorem WellOrdered.size_pos {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (h : WellOrdered π G) : 0 < G.size :=
  Nat.lt_of_le_of_lt (Nat.zero_le G.root) h.root_lt

/-- `OBDD.const n b` is well-ordered under every variable ordering `π`. -/
theorem wellOrdered_const {n : Nat} (π : Equiv.Perm (Fin n)) (b : Bool) :
    WellOrdered π (OBDD.const n b) where
  root_lt := Nat.zero_lt_one
  nodes_wo := by
    intro u hu v lo hi hnd
    have hu0 : u = 0 := by simp [OBDD.const] at hu; omega
    subst hu0
    simp [OBDD.const] at hnd

/-- `OBDD.var n v` is well-ordered under every variable ordering `π`. -/
theorem wellOrdered_var {n : Nat} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    WellOrdered π (OBDD.var n v) where
  root_lt := by simp [OBDD.var]
  nodes_wo := by
    intro u hu w lo hi hnd
    have hu3 : u < 3 := by simpa [OBDD.var] using hu
    match u with
    | 0 => simp [OBDD.var] at hnd
    | 1 => simp [OBDD.var] at hnd
    | 2 =>
      simp [OBDD.var] at hnd
      rcases hnd with ⟨rfl, rfl, rfl⟩
      refine ⟨by simp [OBDD.var], by simp [OBDD.var], ?_, ?_⟩
      · simp [OBDD.var, idxRank, nodeRank]
      · simp [OBDD.var, idxRank, nodeRank]
    | _ + 3 => omega

/-- Executable Boolean check for `WellOrderedNodes π nodes`. -/
def wellOrderedNodesBool {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) : Bool :=
  (List.range nodes.length).all fun u =>
    match nodes[u]? with
    | some (.branch v lo hi) =>
      decide (lo < nodes.length) && decide (hi < nodes.length) &&
      decide ((π.symm v).val < idxRank π nodes lo) &&
      decide ((π.symm v).val < idxRank π nodes hi)
    | _ => true

/-- Executable Boolean check for `WellOrdered π G`. -/
def wellOrderedBool {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : Bool :=
  decide (G.root < G.nodes.length) && wellOrderedNodesBool π G.nodes

/-- `wellOrderedNodesBool π nodes = true` iff `WellOrderedNodes π nodes`. -/
theorem wellOrderedNodesBool_iff {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) :
    wellOrderedNodesBool π nodes = true ↔ WellOrderedNodes π nodes := by
  unfold wellOrderedNodesBool WellOrderedNodes
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h u hu v lo hi hnd
    have hstep := h u hu
    rw [List.getElem?_eq_getElem hu, hnd] at hstep
    simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hstep
  · intro h u hu
    rw [List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink _ => rfl
    | branch v lo hi =>
      have hwo := h u hu v lo hi hnd
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hwo

/-- `wellOrderedBool π G = true` iff `WellOrdered π G`. -/
theorem wellOrderedBool_iff {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    wellOrderedBool π G = true ↔ WellOrdered π G := by
  unfold wellOrderedBool
  rw [Bool.and_eq_true, decide_eq_true_eq, wellOrderedNodesBool_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.root_lt, h.nodes_wo⟩⟩

/-! ## Section 2: Fuel-Bounded Exact Evaluation Semantics -/

/-- Fuel-bounded evaluator for vertex `u` in `nodes` on input assignment `x`. -/
def evalNodeFuel {n : Nat} (nodes : List (BDDNode n)) :
    Nat → Nat → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | fuel + 1, u, x =>
    match nodes[u]? with
    | some (.sink b) => b
    | some (.branch v lo hi) => evalNodeFuel nodes fuel (if x v then hi else lo) x
    | none => false

/-- Total Boolean semantics of vertex `u` in `nodes`, evaluated with sufficient fuel `n + 1`. -/
def evalNode {n : Nat} (nodes : List (BDDNode n)) (u : Nat) (x : Fin n → Bool) : Bool :=
  evalNodeFuel nodes (n + 1) u x

/-- Total Boolean function computed by an `OBDD n`. -/
def evalOBDD {n : Nat} (G : OBDD n) (x : Fin n → Bool) : Bool :=
  evalNode G.nodes G.root x

/-- On any well-ordered node table, `evalNodeFuel` is independent of fuel once `fuel ≥ n + 1 - r`
where `r = idxRank π nodes u`. -/
theorem evalNodeFuel_eq_of_ge {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) :
    ∀ (k : Nat) (u : Nat) (_hu : u < nodes.length) (x : Fin n → Bool) (f₁ f₂ : Nat),
      n - idxRank π nodes u ≤ k →
      n + 1 - idxRank π nodes u ≤ f₁ →
      n + 1 - idxRank π nodes u ≤ f₂ →
      evalNodeFuel nodes f₁ u x = evalNodeFuel nodes f₂ u x
  | 0, u, hu, x, f₁, f₂, hk, hf₁, hf₂ => by
    have hrank : idxRank π nodes u = n := by
      have hle := idxRank_le π nodes u
      omega
    have h1 : 1 ≤ f₁ := by omega
    have h2 : 1 ≤ f₂ := by omega
    obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    simp only [evalNodeFuel, List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink b => rfl
    | branch v lo hi =>
      rw [idxRank_getElem π nodes u hu, hnd] at hrank
      have hlt := (π.symm v).isLt
      simp [nodeRank] at hrank
      omega
  | k + 1, u, hu, x, f₁, f₂, hk, hf₁, hf₂ => by
    have hle := idxRank_le π nodes u
    have h1 : 1 ≤ f₁ := by omega
    have h2 : 1 ≤ f₂ := by omega
    obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    simp only [evalNodeFuel, List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink b => rfl
    | branch v lo hi =>
      dsimp only
      have hchild := hwo u hu v lo hi hnd
      rw [idxRank_getElem π nodes u hu, hnd] at hk hf₁ hf₂
      simp only [nodeRank] at hk hf₁ hf₂
      cases x v
      · exact evalNodeFuel_eq_of_ge hwo k lo hchild.1 x f₁' f₂'
          (by omega) (by omega) (by omega)
      · exact evalNodeFuel_eq_of_ge hwo k hi hchild.2.1 x f₁' f₂'
          (by omega) (by omega) (by omega)

/-- Exact evaluation of a terminal sink vertex. -/
theorem evalNode_sink {n : Nat} (nodes : List (BDDNode n)) (u : Nat) (b : Bool)
    (h : nodes[u]? = some (.sink b)) (x : Fin n → Bool) :
    evalNode nodes u x = b := by
  simp [evalNode, evalNodeFuel, h]

/-- Exact Shannon unfolding of an internal branch vertex in a well-ordered node table. -/
theorem evalNode_branch {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u : Nat} {v : Fin n} {lo hi : Nat}
    (h : nodes[u]? = some (.branch v lo hi)) (x : Fin n → Bool) :
    evalNode nodes u x = if x v then evalNode nodes hi x else evalNode nodes lo x := by
  have hu : u < nodes.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  have hnd : nodes[u] = .branch v lo hi := by
    rw [List.getElem?_eq_getElem hu] at h
    exact Option.some.inj h
  have hchild := hwo u hu v lo hi hnd
  unfold evalNode
  simp only [evalNodeFuel, h]
  cases hx : x v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalNodeFuel_eq_of_ge hwo (n - idxRank π nodes lo) lo hchild.1 x n (n + 1)
      (Nat.le_refl _) (by omega) (by omega)
  · simp only [↓reduceIte]
    exact evalNodeFuel_eq_of_ge hwo (n - idxRank π nodes hi) hi hchild.2.1 x n (n + 1)
      (Nat.le_refl _) (by omega) (by omega)

/-- `OBDD.const n b` evaluates to `b` on every input. -/
@[simp] theorem evalOBDD_const {n : Nat} (b : Bool) (x : Fin n → Bool) :
    evalOBDD (OBDD.const n b) x = b := by
  simp [evalOBDD, evalNode, evalNodeFuel, OBDD.const]

/-- `OBDD.var n v` evaluates to `x v` on every input. -/
@[simp] theorem evalOBDD_var {n : Nat} (v : Fin n) (x : Fin n → Bool) :
    evalOBDD (OBDD.var n v) x = x v := by
  have hwo := (wellOrdered_var (Equiv.refl (Fin n)) v).nodes_wo
  change evalNode (OBDD.var n v).nodes 2 x = x v
  rw [evalNode_branch hwo (u := 2) (v := v) (lo := 0) (hi := 1) rfl]
  cases x v <;> simp [OBDD.var, evalNode, evalNodeFuel]

/-- A well-ordered vertex `u` depends only on variables of `π`-rank `≥ idxRank π nodes u`. -/
theorem evalNode_eq_of_agree_ge_rank {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) :
    ∀ (k : Nat) (u : Nat) (_hu : u < nodes.length) (x y : Fin n → Bool),
      n - idxRank π nodes u ≤ k →
      (∀ j : Fin n, idxRank π nodes u ≤ (π.symm j).val → x j = y j) →
      evalNode nodes u x = evalNode nodes u y
  | 0, u, hu, x, y, hk, _ => by
    have hle := idxRank_le π nodes u
    have hrank : idxRank π nodes u = n := by omega
    cases hnd : nodes[u] with
    | sink b =>
      have hget : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      rw [evalNode_sink nodes u b hget x, evalNode_sink nodes u b hget y]
    | branch v lo hi =>
      rw [idxRank_getElem π nodes u hu, hnd] at hrank
      have hlt := (π.symm v).isLt
      simp [nodeRank] at hrank
      omega
  | k + 1, u, hu, x, y, hk, hagree => by
    cases hnd : nodes[u] with
    | sink b =>
      have hget : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      rw [evalNode_sink nodes u b hget x, evalNode_sink nodes u b hget y]
    | branch v lo hi =>
      have hget : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hchild := hwo u hu v lo hi hnd
      rw [idxRank_getElem π nodes u hu, hnd] at hk hagree
      simp only [nodeRank] at hk hagree
      have hv : x v = y v := hagree v (Nat.le_refl _)
      rw [evalNode_branch hwo hget x, evalNode_branch hwo hget y, hv]
      cases y v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact evalNode_eq_of_agree_ge_rank hwo k lo hchild.1 x y (by omega)
          (fun j hj => hagree j (Nat.le_trans (Nat.le_of_lt hchild.2.2.1) hj))
      · simp only [↓reduceIte]
        exact evalNode_eq_of_agree_ge_rank hwo k hi hchild.2.1 x y (by omega)
          (fun j hj => hagree j (Nat.le_trans (Nat.le_of_lt hchild.2.2.2) hj))

/-- Appending new nodes to a well-ordered table does not alter the rank of existing nodes. -/
theorem idxRank_append_of_lt {n : Nat} (π : Equiv.Perm (Fin n)) (nodes extra : List (BDDNode n))
    {u : Nat} (hu : u < nodes.length) :
    idxRank π (nodes ++ extra) u = idxRank π nodes u := by
  unfold idxRank
  rw [List.getElem?_append_left hu]

/-- Appending new nodes to a well-ordered table does not alter `evalNodeFuel` of existing nodes. -/
theorem evalNodeFuel_append {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (extra : List (BDDNode n)) (hwo : WellOrderedNodes π nodes) :
    ∀ (fuel u : Nat) (_hu : u < nodes.length) (x : Fin n → Bool),
      evalNodeFuel (nodes ++ extra) fuel u x = evalNodeFuel nodes fuel u x
  | 0, _, _, _ => rfl
  | fuel + 1, u, hu, x => by
    simp only [evalNodeFuel, List.getElem?_append_left hu, List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink b => rfl
    | branch v lo hi =>
      dsimp only
      have hchild := hwo u hu v lo hi hnd
      cases x v
      · exact evalNodeFuel_append extra hwo fuel lo hchild.1 x
      · exact evalNodeFuel_append extra hwo fuel hi hchild.2.1 x

/-- Appending new nodes to a well-ordered table preserves `evalNode` on all existing indices. -/
theorem evalNode_append {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (extra : List (BDDNode n)) (hwo : WellOrderedNodes π nodes) {u : Nat}
    (hu : u < nodes.length) (x : Fin n → Bool) :
    evalNode (nodes ++ extra) u x = evalNode nodes u x :=
  evalNodeFuel_append extra hwo (n + 1) u hu x

/-! ## Section 3: Reachability & Bryant's Two Reduction Rules -/

/-- One-step edge relation in a BDD node table (`u → lo` or `u → hi`). -/
inductive Step {n : Nat} (nodes : List (BDDNode n)) : Nat → Nat → Prop where
  | lo {u : Nat} {v : Fin n} {lo hi : Nat} :
      nodes[u]? = some (.branch v lo hi) → Step nodes u lo
  | hi {u : Nat} {v : Fin n} {lo hi : Nat} :
      nodes[u]? = some (.branch v lo hi) → Step nodes u hi

/-- Multi-step reachability in a BDD node table. -/
abbrev Reachable {n : Nat} (nodes : List (BDDNode n)) : Nat → Nat → Prop :=
  Relation.ReflTransGen (Step nodes)

/-- Every vertex in `G.nodes` is reachable from `G.root`. -/
def AllReachable {n : Nat} (G : OBDD n) : Prop :=
  ∀ u < G.nodes.length, Reachable G.nodes G.root u

/-- **Bryant Reduction Rule 1 (Elimination Rule):** no internal vertex has identical `lo` and `hi`
children. -/
def NoRedundant {n : Nat} (nodes : List (BDDNode n)) : Prop :=
  ∀ (u : Nat) (hu : u < nodes.length) (v : Fin n) (lo hi : Nat),
    nodes[u] = .branch v lo hi → lo ≠ hi

/-- **Bryant Reduction Rule 2 (Merging / Isomorphism Rule):** no two distinct vertices share the
same `BDDNode` label (neither duplicate sinks nor duplicate `(var, lo, hi)` triples). -/
def NoDuplicate {n : Nat} (nodes : List (BDDNode n)) : Prop :=
  ∀ (u w : Nat) (hu : u < nodes.length) (hw : w < nodes.length),
    nodes[u] = nodes[w] → u = w

/-- A **Reduced Ordered Binary Decision Diagram (ROBDD)** under variable ordering `π`: well-ordered,
all vertices reachable from the root, no redundant branch vertices, and maximal sharing. -/
structure IsReduced {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : Prop where
  -- Strict `π`-ordering and in-bounds root.
  wellOrdered : WellOrdered π G
  -- Every node in the table is reachable from `G.root`.
  allReachable : AllReachable G
  -- Elimination rule: no branch node has `lo = hi`.
  noRedundant : NoRedundant G.nodes
  -- Merging rule: all table entries are pairwise distinct.
  noDuplicate : NoDuplicate G.nodes

/-- Any single edge from an in-bounds vertex in a well-ordered table lands in bounds and strictly
increases `idxRank`. -/
theorem step_lt_and_rank {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u w : Nat} (hstep : Step nodes u w) :
    u < nodes.length ∧ w < nodes.length ∧ idxRank π nodes u < idxRank π nodes w := by
  cases hstep with
  | lo hget =>
    rename_i v hi
    have hu : u < nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hnd : nodes[u] = .branch v w hi := by
      rw [List.getElem?_eq_getElem hu] at hget
      exact Option.some.inj hget
    have hc := hwo u hu v w hi hnd
    refine ⟨hu, hc.1, ?_⟩
    rw [idxRank_getElem π nodes u hu, hnd]
    exact hc.2.2.1
  | hi hget =>
    rename_i v lo
    have hu : u < nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hnd : nodes[u] = .branch v lo w := by
      rw [List.getElem?_eq_getElem hu] at hget
      exact Option.some.inj hget
    have hc := hwo u hu v lo w hnd
    refine ⟨hu, hc.2.1, ?_⟩
    rw [idxRank_getElem π nodes u hu, hnd]
    exact hc.2.2.2

/-- Reachability preserves in-bounds indices and monotonicity of `idxRank`. -/
theorem reachable_lt_and_rank_le {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u w : Nat} (hu : u < nodes.length)
    (hreach : Reachable nodes u w) :
    w < nodes.length ∧ idxRank π nodes u ≤ idxRank π nodes w := by
  induction hreach with
  | refl => exact ⟨hu, Nat.le_refl _⟩
  | tail _ hstep ih =>
    have hs := step_lt_and_rank hwo hstep
    exact ⟨hs.2.1, Nat.le_trans ih.2 (Nat.le_of_lt hs.2.2)⟩

/-- `OBDD.const n b` is reduced under every ordering `π`. -/
theorem isReduced_const {n : Nat} (π : Equiv.Perm (Fin n)) (b : Bool) :
    IsReduced π (OBDD.const n b) where
  wellOrdered := wellOrdered_const π b
  allReachable := by
    intro u hu
    have hu0 : u = 0 := by simp [OBDD.const] at hu; omega
    subst hu0
    exact Relation.ReflTransGen.refl
  noRedundant := by
    intro u hu v lo hi hnd
    have hu0 : u = 0 := by simp [OBDD.const] at hu; omega
    subst hu0
    simp [OBDD.const] at hnd
  noDuplicate := by
    intro u w hu hw _
    simp [OBDD.const] at hu hw
    omega

/-- `OBDD.var n v` is reduced under every ordering `π`. -/
theorem isReduced_var {n : Nat} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    IsReduced π (OBDD.var n v) where
  wellOrdered := wellOrdered_var π v
  allReachable := by
    intro u hu
    have hu3 : u < 3 := by simpa [OBDD.var] using hu
    match u with
    | 0 => exact Relation.ReflTransGen.single (Step.lo (v := v) (lo := 0) (hi := 1) rfl)
    | 1 => exact Relation.ReflTransGen.single (Step.hi (v := v) (lo := 0) (hi := 1) rfl)
    | 2 => exact Relation.ReflTransGen.refl
    | k + 3 => omega
  noRedundant := by
    intro u hu w lo hi hnd
    have hu3 : u < 3 := by simpa [OBDD.var] using hu
    match u with
    | 0 => simp [OBDD.var] at hnd
    | 1 => simp [OBDD.var] at hnd
    | 2 =>
      simp [OBDD.var] at hnd
      rcases hnd with ⟨_, rfl, rfl⟩
      decide
    | k + 3 => omega
  noDuplicate := by
    intro u w hu hw heq
    have hu3 : u < 3 := by simpa [OBDD.var] using hu
    have hw3 : w < 3 := by simpa [OBDD.var] using hw
    match u, w with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [OBDD.var] at heq
    | _ + 3, _ | _, _ + 3 => omega

/-! ## Section 4: Executable Reachability & Decidable `IsReduced` Checker -/

/-- One breadth-first expansion step of reachable vertices, deduplicated to keep list size bounded. -/
def expandOnce {n : Nat} (nodes : List (BDDNode n)) (seen : List Nat) : List Nat :=
  (seen ++ seen.flatMap fun u =>
    match (nodes[u]? : Option (BDDNode n)) with
    | some (.branch _ lo hi) => [lo, hi]
    | _ => []).eraseDups

/-- Iterates `expandOnce` `k` times from an initial frontier. -/
def reachIter {n : Nat} (nodes : List (BDDNode n)) : Nat → List Nat → List Nat
  | 0, seen => seen
  | k + 1, seen => reachIter nodes k (expandOnce nodes seen)

/-- Sorted, duplicate-free list of all in-bounds vertices reachable from `G.root` in at most `n`
steps. -/
def reachableList {n : Nat} (G : OBDD n) : List Nat :=
  let raw := reachIter G.nodes n [G.root]
  (List.range G.nodes.length).filter (fun u => decide (u ∈ raw))

/-- `expandOnce` preserves membership of all previously seen vertices. -/
theorem mem_expandOnce_of_mem {n : Nat} (nodes : List (BDDNode n)) {seen : List Nat} {u : Nat}
    (hu : u ∈ seen) : u ∈ expandOnce nodes seen := by
  unfold expandOnce
  rw [List.mem_eraseDups]
  exact List.mem_append_left _ hu

/-- Any single edge from a vertex in `seen` enters `expandOnce nodes seen`. -/
theorem mem_expandOnce_of_step {n : Nat} (nodes : List (BDDNode n)) {seen : List Nat} {u w : Nat}
    (hu : u ∈ seen) (hs : Step nodes u w) : w ∈ expandOnce nodes seen := by
  unfold expandOnce
  rw [List.mem_eraseDups]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  cases hs with
  | lo hget => exact ⟨u, hu, by simp [hget]⟩
  | hi hget => exact ⟨u, hu, by simp [hget]⟩

/-- Every element of `expandOnce nodes seen` is reachable from some element of `seen`. -/
theorem exists_reachable_of_mem_expandOnce {n : Nat} (nodes : List (BDDNode n)) {seen : List Nat}
    {w : Nat} (hw : w ∈ expandOnce nodes seen) :
    ∃ u ∈ seen, Reachable nodes u w := by
  unfold expandOnce at hw
  rw [List.mem_eraseDups, List.mem_append] at hw
  rcases hw with hw | hw
  · exact ⟨w, hw, Relation.ReflTransGen.refl⟩
  · rw [List.mem_flatMap] at hw
    obtain ⟨u, hu, hmem⟩ := hw
    cases hget : nodes[u]? with
    | none => simp [hget] at hmem
    | some nd =>
      cases nd with
      | sink _ => simp [hget] at hmem
      | branch v lo hi =>
        simp [hget] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨u, hu, Relation.ReflTransGen.single (Step.lo hget)⟩
        · exact ⟨u, hu, Relation.ReflTransGen.single (Step.hi hget)⟩

/-- Every element of `reachIter nodes k seen` is reachable from some element of `seen`. -/
theorem exists_reachable_of_mem_reachIter {n : Nat} (nodes : List (BDDNode n)) :
    ∀ (k : Nat) (seen : List Nat) (w : Nat),
      w ∈ reachIter nodes k seen → ∃ u ∈ seen, Reachable nodes u w
  | 0, seen, w, hw => ⟨w, hw, Relation.ReflTransGen.refl⟩
  | k + 1, seen, w, hw => by
    obtain ⟨m, hm, hmw⟩ := exists_reachable_of_mem_reachIter nodes k (expandOnce nodes seen) w hw
    obtain ⟨u, hu, hum⟩ := exists_reachable_of_mem_expandOnce nodes hm
    exact ⟨u, hu, hum.trans hmw⟩

/-- `reachIter` is monotone in its initial `seen` list. -/
theorem mem_reachIter_of_mem {n : Nat} (nodes : List (BDDNode n)) :
    ∀ (k : Nat) (seen : List Nat) (u : Nat), u ∈ seen → u ∈ reachIter nodes k seen
  | 0, _, _, hu => hu
  | k + 1, seen, u, hu =>
    mem_reachIter_of_mem nodes k (expandOnce nodes seen) u (mem_expandOnce_of_mem nodes hu)

/-- In a well-ordered node table, any vertex reachable from `u` enters `reachIter` within
`idxRank w - idxRank u` iterations (hence within `n` iterations). -/
theorem mem_reachIter_of_reachable {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u w : Nat} (hreach : Reachable nodes u w) :
    ∀ (k : Nat) (seen : List Nat),
      u ∈ seen → idxRank π nodes w - idxRank π nodes u ≤ k → w ∈ reachIter nodes k seen := by
  induction hreach with
  | refl =>
    intro k seen hu _
    exact mem_reachIter_of_mem nodes k seen u hu
  | @tail b c hab hbc ih =>
    intro k seen hu hk
    have hstep := step_lt_and_rank hwo hbc
    have hrank_le : idxRank π nodes u ≤ idxRank π nodes b := by
      cases Relation.ReflTransGen.cases_head hab with
      | inl heq => subst heq; exact Nat.le_refl _
      | inr h =>
        obtain ⟨x, hux, _⟩ := h
        exact (reachable_lt_and_rank_le hwo (step_lt_and_rank hwo hux).1 hab).2
    have hkpos : 1 ≤ k := by omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    -- Reach `b` in `k'` steps from `seen`, wait: we need `reachIter (k' + 1)` = `reachIter k' (expandOnce)`.
    -- Wait: `reachIter` pushes `expandOnce` on the INSIDE, so let's instead prove `mem_reachIter_succ_of_step`!
    have h1 : b ∈ reachIter nodes k' seen := ih k' seen hu (by omega)
    have hcomm : ∀ (m : Nat) (s : List Nat) (x y : Nat),
        x ∈ reachIter nodes m s → Step nodes x y → y ∈ reachIter nodes (m + 1) s := by
      intro m
      induction m with
      | zero =>
        intro s x y hx hxy
        exact mem_expandOnce_of_step nodes hx hxy
      | succ m ihm =>
        intro s x y hx hxy
        exact ihm (expandOnce nodes s) x y hx hxy
    exact hcomm k' seen b c h1 hbc

/-- Exact characterization of membership in `reachableList G` for a well-ordered OBDD. -/
theorem mem_reachableList_iff {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (u : Nat) :
    u ∈ reachableList G ↔ u < G.nodes.length ∧ Reachable G.nodes G.root u := by
  unfold reachableList
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hmem⟩
    obtain ⟨r, hr, hreach⟩ := exists_reachable_of_mem_reachIter G.nodes n [G.root] u hmem
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨hu, hreach⟩
  · rintro ⟨hu, hreach⟩
    refine ⟨hu, mem_reachIter_of_reachable hwo.nodes_wo hreach n [G.root] (by simp) ?_⟩
    have hle := idxRank_le π G.nodes u
    omega

/-- `reachableList G` has no duplicate entries. -/
theorem reachableList_nodup {n : Nat} (G : OBDD n) : (reachableList G).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- `(reachableList G).length ≤ G.size`. -/
theorem reachableList_length_le {n : Nat} (G : OBDD n) : (reachableList G).length ≤ G.size := by
  unfold reachableList OBDD.size
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Every element of `reachableList G` is `< G.nodes.length`. -/
theorem lt_of_mem_reachableList {n : Nat} {G : OBDD n} {u : Nat} (hu : u ∈ reachableList G) :
    u < G.nodes.length := by
  unfold reachableList at hu
  simp only [List.mem_filter, List.mem_range] at hu
  exact hu.1

/-- Executable Boolean check for `NoRedundant nodes`. -/
def noRedundantBool {n : Nat} (nodes : List (BDDNode n)) : Bool :=
  nodes.all fun nd =>
    match nd with
    | .sink _ => true
    | .branch _ lo hi => decide (lo ≠ hi)

/-- Executable Boolean check for `NoDuplicate nodes`. -/
def noDuplicateBool {n : Nat} (nodes : List (BDDNode n)) : Bool :=
  decide nodes.Nodup

/-- Executable Boolean check for `AllReachable G` (on well-ordered `G`). -/
def allReachableBool {n : Nat} (G : OBDD n) : Bool :=
  decide ((reachableList G).length = G.nodes.length)

/-- Executable Boolean check for `IsReduced π G`. -/
def isReducedBool {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : Bool :=
  wellOrderedBool π G && allReachableBool G && noRedundantBool G.nodes && noDuplicateBool G.nodes

/-- `noRedundantBool nodes = true` iff `NoRedundant nodes`. -/
theorem noRedundantBool_iff {n : Nat} (nodes : List (BDDNode n)) :
    noRedundantBool nodes = true ↔ NoRedundant nodes := by
  unfold noRedundantBool NoRedundant
  rw [List.all_eq_true]
  constructor
  · intro h u hu v lo hi hnd
    have hstep := h nodes[u] (List.getElem_mem hu)
    rw [hnd] at hstep
    simpa using hstep
  · intro h nd hmem
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hmem
    cases hnd : nodes[u] with
    | sink _ => rfl
    | branch v lo hi =>
      simpa using h u hu v lo hi hnd

/-- `noDuplicateBool nodes = true` iff `NoDuplicate nodes`. -/
theorem noDuplicateBool_iff {n : Nat} (nodes : List (BDDNode n)) :
    noDuplicateBool nodes = true ↔ NoDuplicate nodes := by
  unfold noDuplicateBool NoDuplicate
  rw [decide_eq_true_eq, List.nodup_iff_injective_getElem]
  constructor
  · intro hinj u w hu hw heq
    have hfin := hinj (a₁ := ⟨u, hu⟩) (a₂ := ⟨w, hw⟩) heq
    exact congrArg Fin.val hfin
  · intro h a₁ a₂ heq
    exact Fin.ext (h a₁.val a₂.val a₁.isLt a₂.isLt heq)

/-- `allReachableBool G = true` iff `AllReachable G` (assuming `WellOrdered π G`). -/
theorem allReachableBool_iff {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) :
    allReachableBool G = true ↔ AllReachable G := by
  unfold allReachableBool AllReachable
  rw [decide_eq_true_eq]
  unfold reachableList
  have hlen : (List.range G.nodes.length).length = G.nodes.length := List.length_range
  constructor
  · intro h u hu
    dsimp only at h
    have hfilt : ((List.range G.nodes.length).filter
        (fun x => decide (x ∈ reachIter G.nodes n [G.root]))).length =
        (List.range G.nodes.length).length := by omega
    have hall : ∀ x ∈ List.range G.nodes.length,
        decide (x ∈ reachIter G.nodes n [G.root]) = true := by
      have heq := List.filter_eq_self.mp (List.Sublist.eq_of_length (List.filter_sublist) hfilt)
      exact fun x hx => heq x hx
    have hmem : u ∈ reachableList G := by
      unfold reachableList
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hu, hall u (List.mem_range.mpr hu)⟩
    exact ((mem_reachableList_iff hwo u).mp hmem).2
  · intro hall
    have heq : (List.range G.nodes.length).filter
        (fun x => decide (x ∈ reachIter G.nodes n [G.root])) = List.range G.nodes.length := by
      rw [List.filter_eq_self]
      intro u hu
      have hlt : u < G.nodes.length := List.mem_range.mp hu
      have hmem : u ∈ reachableList G := (mem_reachableList_iff hwo u).mpr ⟨hlt, hall u hlt⟩
      unfold reachableList at hmem
      exact (List.mem_filter.mp hmem).2
    rw [heq, hlen]

/-- `isReducedBool π G = true` iff `IsReduced π G`. -/
theorem isReducedBool_iff {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    isReducedBool π G = true ↔ IsReduced π G := by
  unfold isReducedBool
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hwo, har⟩, hnr⟩, hnd⟩
    have hwo' := (wellOrderedBool_iff π G).mp hwo
    exact ⟨hwo', (allReachableBool_iff hwo').mp har,
      (noRedundantBool_iff G.nodes).mp hnr, (noDuplicateBool_iff G.nodes).mp hnd⟩
  · intro h
    exact ⟨⟨⟨(wellOrderedBool_iff π G).mpr h.wellOrdered,
      (allReachableBool_iff h.wellOrdered).mpr h.allReachable⟩,
      (noRedundantBool_iff G.nodes).mpr h.noRedundant⟩,
      (noDuplicateBool_iff G.nodes).mpr h.noDuplicate⟩

/-! ## Section 5: Reachability Pruning (`pruneUnreachable`) -/

/-- Re-indexes the child pointers of a `BDDNode` via `f : Nat → Nat`. -/
def remapNode {n : Nat} (f : Nat → Nat) : BDDNode n → BDDNode n
  | .sink b => .sink b
  | .branch v lo hi => .branch v (f lo) (f hi)

/-- `nodeRank` is invariant under `remapNode`. -/
@[simp] theorem nodeRank_remapNode {n : Nat} (π : Equiv.Perm (Fin n)) (f : Nat → Nat)
    (nd : BDDNode n) : nodeRank π (remapNode f nd) = nodeRank π nd := by
  cases nd <;> rfl

/-- Compacts an `OBDD n` to its reachable subgraph `reachableList G`, re-indexing child pointers
via `List.idxOf`. -/
def pruneUnreachable {n : Nat} (G : OBDD n) : OBDD n :=
  let R := reachableList G
  let nodes' := R.map fun u => remapNode R.idxOf (G.nodes[u]?.getD (.sink false))
  ⟨nodes', R.idxOf G.root⟩

/-- `pruneUnreachable G` never increases node count. -/
theorem pruneUnreachable_size_le {n : Nat} (G : OBDD n) :
    (pruneUnreachable G).size ≤ G.size := by
  unfold pruneUnreachable OBDD.size
  simp only [List.length_map]
  exact reachableList_length_le G

/-- Helper: entry `i` of `(pruneUnreachable G).nodes` is the remapped entry at `(reachableList G)[i]`. -/
theorem pruneUnreachable_getElem {n : Nat} (G : OBDD n) (i : Nat)
    (hi : i < (pruneUnreachable G).nodes.length) :
    ∃ (hiR : i < (reachableList G).length)
      (hu : (reachableList G)[i] < G.nodes.length),
      (pruneUnreachable G).nodes[i] =
        remapNode (reachableList G).idxOf G.nodes[(reachableList G)[i]] := by
  have hiR : i < (reachableList G).length := by
    simpa [pruneUnreachable] using hi
  have hu : (reachableList G)[i] < G.nodes.length :=
    lt_of_mem_reachableList (List.getElem_mem hiR)
  refine ⟨hiR, hu, ?_⟩
  simp [pruneUnreachable, List.getElem?_eq_getElem hu]

/-- Helper: `idxRank` at index `i` of `pruneUnreachable G` equals `idxRank` at `(reachableList G)[i]`. -/
theorem pruneUnreachable_idxRank {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (i : Nat)
    (hi : i < (pruneUnreachable G).nodes.length) :
    ∃ (hiR : i < (reachableList G).length),
      idxRank π (pruneUnreachable G).nodes i = idxRank π G.nodes (reachableList G)[i] := by
  obtain ⟨hiR, hu, hget⟩ := pruneUnreachable_getElem G i hi
  refine ⟨hiR, ?_⟩
  rw [idxRank_getElem π _ i hi, hget, nodeRank_remapNode, idxRank_getElem π _ _ hu]

/-- Helper: in a `Nodup` list `R`, `R.idxOf x < R.length` and `R[R.idxOf x] = x` for `x ∈ R`. -/
theorem idxOf_getElem_of_mem {α : Type} [DecidableEq α] {R : List α} {x : α} (hx : x ∈ R) :
    ∃ hlt : R.idxOf x < R.length, R[R.idxOf x] = x := by
  exact ⟨List.idxOf_lt_length_of_mem hx, List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)⟩

/-- Helper: `idxOf` is injective on elements of a list `R`. -/
theorem idxOf_inj_of_mem {α : Type} [DecidableEq α] {R : List α} {x y : α}
    (hx : x ∈ R) (hy : y ∈ R) (heq : R.idxOf x = R.idxOf y) : x = y := by
  have hx' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have hy' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  calc x = R[R.idxOf x]'(List.idxOf_lt_length_of_mem hx) := hx'.symm
    _ = R[R.idxOf y]'(List.idxOf_lt_length_of_mem hy) := by simp [heq]
    _ = y := hy'

/-- `pruneUnreachable` preserves `WellOrdered π`. -/
theorem pruneUnreachable_wellOrdered {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) : WellOrdered π (pruneUnreachable G) := by
  have hroot_mem : G.root ∈ reachableList G :=
    (mem_reachableList_iff hwo G.root).mpr ⟨hwo.root_lt, Relation.ReflTransGen.refl⟩
  refine ⟨?_, ?_⟩
  · simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hroot_mem
  · intro i hi v lo' hi' hnd'
    obtain ⟨hiR, hu, hget⟩ := pruneUnreachable_getElem G i hi
    rw [hget] at hnd'
    have hu_mem : (reachableList G)[i] ∈ reachableList G := List.getElem_mem hiR
    have hu_reach : Reachable G.nodes G.root (reachableList G)[i] :=
      ((mem_reachableList_iff hwo _).mp hu_mem).2
    cases hnd : G.nodes[(reachableList G)[i]] with
    | sink _ => rw [hnd] at hnd'; simp [remapNode] at hnd'
    | branch v₀ lo₀ hi₀ =>
      rw [hnd] at hnd'
      simp [remapNode] at hnd'
      rcases hnd' with ⟨rfl, rfl, rfl⟩
      have hchild := hwo.nodes_wo _ hu v₀ lo₀ hi₀ hnd
      have hget_u : G.nodes[(reachableList G)[i]]? = some (.branch v₀ lo₀ hi₀) := by
        rw [List.getElem?_eq_getElem hu, hnd]
      have hlo_mem : lo₀ ∈ reachableList G :=
        (mem_reachableList_iff hwo lo₀).mpr ⟨hchild.1, hu_reach.tail (Step.lo hget_u)⟩
      have hhi_mem : hi₀ ∈ reachableList G :=
        (mem_reachableList_iff hwo hi₀).mpr ⟨hchild.2.1, hu_reach.tail (Step.hi hget_u)⟩
      have hlo_lt : (reachableList G).idxOf lo₀ < (pruneUnreachable G).nodes.length := by
        simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hlo_mem
      have hhi_lt : (reachableList G).idxOf hi₀ < (pruneUnreachable G).nodes.length := by
        simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hhi_mem
      obtain ⟨hloR, hrank_lo⟩ := pruneUnreachable_idxRank π G _ hlo_lt
      obtain ⟨hhiR, hrank_hi⟩ := pruneUnreachable_idxRank π G _ hhi_lt
      rw [List.getElem_idxOf hloR] at hrank_lo
      rw [List.getElem_idxOf hhiR] at hrank_hi
      rw [hrank_lo, hrank_hi]
      exact ⟨hlo_lt, hhi_lt, hchild.2.2.1, hchild.2.2.2⟩

/-- Reachability in `G` lifts to reachability in `pruneUnreachable G`. -/
theorem pruneUnreachable_reachable_of_reachable {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) {u : Nat} (hreach : Reachable G.nodes G.root u) :
    Reachable (pruneUnreachable G).nodes (pruneUnreachable G).root ((reachableList G).idxOf u) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hrb hbc ih =>
    have hb_lt := (reachable_lt_and_rank_le hwo.nodes_wo hwo.root_lt hrb).1
    have hb_mem : b ∈ reachableList G := (mem_reachableList_iff hwo b).mpr ⟨hb_lt, hrb⟩
    have hb_idx_lt : (reachableList G).idxOf b < (pruneUnreachable G).nodes.length := by
      simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hb_mem
    obtain ⟨hbR, hb_lt', hget'⟩ := pruneUnreachable_getElem G ((reachableList G).idxOf b) hb_idx_lt
    have hRb : (reachableList G)[(reachableList G).idxOf b] = b := List.getElem_idxOf hbR
    cases hbc with
    | lo hget =>
      rename_i v hi
      have hnd : G.nodes[b] = .branch v c hi := by
        rw [List.getElem?_eq_getElem hb_lt] at hget
        exact Option.some.inj hget
      have hstep_get : (pruneUnreachable G).nodes[(reachableList G).idxOf b]? =
          some (.branch v ((reachableList G).idxOf c) ((reachableList G).idxOf hi)) := by
        rw [List.getElem?_eq_getElem hb_idx_lt, hget']
        simp only [hRb, hnd, remapNode]
      exact ih.tail (Step.lo hstep_get)
    | hi hget =>
      rename_i v lo
      have hnd : G.nodes[b] = .branch v lo c := by
        rw [List.getElem?_eq_getElem hb_lt] at hget
        exact Option.some.inj hget
      have hstep_get : (pruneUnreachable G).nodes[(reachableList G).idxOf b]? =
          some (.branch v ((reachableList G).idxOf lo) ((reachableList G).idxOf c)) := by
        rw [List.getElem?_eq_getElem hb_idx_lt, hget']
        simp only [hRb, hnd, remapNode]
      exact ih.tail (Step.hi hstep_get)

/-- Every vertex in `pruneUnreachable G` is reachable from its root. -/
theorem pruneUnreachable_allReachable {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) : AllReachable (pruneUnreachable G) := by
  intro i hi
  have hiR : i < (reachableList G).length := by simpa [pruneUnreachable] using hi
  set u := (reachableList G)[i] with hu_def
  have hu_mem : u ∈ reachableList G := List.getElem_mem hiR
  have hreach := ((mem_reachableList_iff hwo u).mp hu_mem).2
  have hidx : (reachableList G).idxOf u = i := by
    rw [hu_def]
    exact List.Nodup.idxOf_getElem (reachableList_nodup G) i hiR
  rw [← hidx]
  exact pruneUnreachable_reachable_of_reachable hwo hreach

/-- `pruneUnreachable` preserves `NoRedundant`. -/
theorem pruneUnreachable_noRedundant {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (hnr : NoRedundant G.nodes) :
    NoRedundant (pruneUnreachable G).nodes := by
  intro i hi v lo' hi' hnd'
  obtain ⟨hiR, hu, hget⟩ := pruneUnreachable_getElem G i hi
  rw [hget] at hnd'
  have hu_reach := ((mem_reachableList_iff hwo _).mp (List.getElem_mem hiR)).2
  cases hnd : G.nodes[(reachableList G)[i]] with
  | sink _ => rw [hnd] at hnd'; simp [remapNode] at hnd'
  | branch v₀ lo₀ hi₀ =>
    rw [hnd] at hnd'
    simp [remapNode] at hnd'
    rcases hnd' with ⟨rfl, rfl, rfl⟩
    have hchild := hwo.nodes_wo _ hu v₀ lo₀ hi₀ hnd
    have hget_u : G.nodes[(reachableList G)[i]]? = some (.branch v₀ lo₀ hi₀) := by
      rw [List.getElem?_eq_getElem hu, hnd]
    have hlo_mem : lo₀ ∈ reachableList G :=
      (mem_reachableList_iff hwo lo₀).mpr ⟨hchild.1, hu_reach.tail (Step.lo hget_u)⟩
    have hhi_mem : hi₀ ∈ reachableList G :=
      (mem_reachableList_iff hwo hi₀).mpr ⟨hchild.2.1, hu_reach.tail (Step.hi hget_u)⟩
    intro heq
    exact hnr _ hu v₀ lo₀ hi₀ hnd (idxOf_inj_of_mem hlo_mem hhi_mem heq)

/-- `pruneUnreachable` preserves `NoDuplicate`. -/
theorem pruneUnreachable_noDuplicate {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (hndup : NoDuplicate G.nodes) :
    NoDuplicate (pruneUnreachable G).nodes := by
  intro i j hi hj heq
  obtain ⟨hiR, hu, hgeti⟩ := pruneUnreachable_getElem G i hi
  obtain ⟨hjR, hw, hgetj⟩ := pruneUnreachable_getElem G j hj
  rw [hgeti, hgetj] at heq
  set u := (reachableList G)[i]
  set w := (reachableList G)[j]
  have hu_reach := ((mem_reachableList_iff hwo u).mp (List.getElem_mem hiR)).2
  have hw_reach := ((mem_reachableList_iff hwo w).mp (List.getElem_mem hjR)).2
  have hraw : G.nodes[u] = G.nodes[w] := by
    cases hnu : G.nodes[u] with
    | sink b₁ =>
      cases hnw : G.nodes[w] with
      | sink b₂ =>
        rw [hnu, hnw] at heq
        simpa [remapNode] using heq
      | branch _ _ _ =>
        rw [hnu, hnw] at heq; simp [remapNode] at heq
    | branch v₁ lo₁ hi₁ =>
      cases hnw : G.nodes[w] with
      | sink _ =>
        rw [hnu, hnw] at heq; simp [remapNode] at heq
      | branch v₂ lo₂ hi₂ =>
        rw [hnu, hnw] at heq
        simp [remapNode] at heq
        rcases heq with ⟨rfl, hlo, hhi⟩
        have hc₁ := hwo.nodes_wo u hu v₁ lo₁ hi₁ hnu
        have hc₂ := hwo.nodes_wo w hw v₁ lo₂ hi₂ hnw
        have hgu : G.nodes[u]? = some (.branch v₁ lo₁ hi₁) := by
          rw [List.getElem?_eq_getElem hu, hnu]
        have hgw : G.nodes[w]? = some (.branch v₁ lo₂ hi₂) := by
          rw [List.getElem?_eq_getElem hw, hnw]
        have hlo₁ : lo₁ ∈ reachableList G :=
          (mem_reachableList_iff hwo lo₁).mpr ⟨hc₁.1, hu_reach.tail (Step.lo hgu)⟩
        have hlo₂ : lo₂ ∈ reachableList G :=
          (mem_reachableList_iff hwo lo₂).mpr ⟨hc₂.1, hw_reach.tail (Step.lo hgw)⟩
        have hhi₁ : hi₁ ∈ reachableList G :=
          (mem_reachableList_iff hwo hi₁).mpr ⟨hc₁.2.1, hu_reach.tail (Step.hi hgu)⟩
        have hhi₂ : hi₂ ∈ reachableList G :=
          (mem_reachableList_iff hwo hi₂).mpr ⟨hc₂.2.1, hw_reach.tail (Step.hi hgw)⟩
        rw [idxOf_inj_of_mem hlo₁ hlo₂ hlo, idxOf_inj_of_mem hhi₁ hhi₂ hhi]
  have huw : u = w := hndup u w hu hw hraw
  have hinj := List.nodup_iff_injective_getElem.mp (reachableList_nodup G)
  exact congrArg Fin.val (hinj (a₁ := ⟨i, hiR⟩) (a₂ := ⟨j, hjR⟩) huw)

/-- `evalNode` of `pruneUnreachable G` matches `evalNode` of `G` on every reachable vertex. -/
theorem pruneUnreachable_evalNode {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) :
    ∀ (k : Nat) (u : Nat) (_hu : u ∈ reachableList G) (x : Fin n → Bool),
      n - idxRank π G.nodes u ≤ k →
      evalNode (pruneUnreachable G).nodes ((reachableList G).idxOf u) x = evalNode G.nodes u x
  | 0, u, hu, x, hk => by
    have hlt := lt_of_mem_reachableList hu
    have hle := idxRank_le π G.nodes u
    have hrank : idxRank π G.nodes u = n := by omega
    have hidx_lt : (reachableList G).idxOf u < (pruneUnreachable G).nodes.length := by
      simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hu
    obtain ⟨hidxR, _, hget'⟩ := pruneUnreachable_getElem G ((reachableList G).idxOf u) hidx_lt
    have hRu : (reachableList G)[(reachableList G).idxOf u] = u := List.getElem_idxOf hidxR
    cases hnd : G.nodes[u] with
    | sink b =>
      have hg1 : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hlt, hnd]
      have hg2 : (pruneUnreachable G).nodes[(reachableList G).idxOf u]? = some (.sink b) := by
        rw [List.getElem?_eq_getElem hidx_lt, hget']
        simp only [hRu, hnd, remapNode]
      rw [evalNode_sink _ _ b hg2, evalNode_sink _ _ b hg1]
    | branch v lo hi =>
      rw [idxRank_getElem π G.nodes u hlt, hnd] at hrank
      have hvlt := (π.symm v).isLt
      simp [nodeRank] at hrank
      omega
  | k + 1, u, hu, x, hk => by
    have hlt := lt_of_mem_reachableList hu
    have hreach := ((mem_reachableList_iff hwo u).mp hu).2
    have hwo' := (pruneUnreachable_wellOrdered hwo).nodes_wo
    have hidx_lt : (reachableList G).idxOf u < (pruneUnreachable G).nodes.length := by
      simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hu
    obtain ⟨hidxR, _, hget'⟩ := pruneUnreachable_getElem G ((reachableList G).idxOf u) hidx_lt
    have hRu : (reachableList G)[(reachableList G).idxOf u] = u := List.getElem_idxOf hidxR
    cases hnd : G.nodes[u] with
    | sink b =>
      have hg1 : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hlt, hnd]
      have hg2 : (pruneUnreachable G).nodes[(reachableList G).idxOf u]? = some (.sink b) := by
        rw [List.getElem?_eq_getElem hidx_lt, hget']
        simp only [hRu, hnd, remapNode]
      rw [evalNode_sink _ _ b hg2, evalNode_sink _ _ b hg1]
    | branch v lo hi =>
      have hchild := hwo.nodes_wo u hlt v lo hi hnd
      have hg1 : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hlt, hnd]
      have hg2 : (pruneUnreachable G).nodes[(reachableList G).idxOf u]? =
          some (.branch v ((reachableList G).idxOf lo) ((reachableList G).idxOf hi)) := by
        rw [List.getElem?_eq_getElem hidx_lt, hget']
        simp only [hRu, hnd, remapNode]
      rw [evalNode_branch hwo' hg2, evalNode_branch hwo.nodes_wo hg1]
      rw [idxRank_getElem π G.nodes u hlt, hnd] at hk
      simp only [nodeRank] at hk
      have hlo_mem : lo ∈ reachableList G :=
        (mem_reachableList_iff hwo lo).mpr ⟨hchild.1, hreach.tail (Step.lo hg1)⟩
      have hhi_mem : hi ∈ reachableList G :=
        (mem_reachableList_iff hwo hi).mpr ⟨hchild.2.1, hreach.tail (Step.hi hg1)⟩
      cases x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact pruneUnreachable_evalNode hwo k lo hlo_mem x (by omega)
      · simp only [↓reduceIte]
        exact pruneUnreachable_evalNode hwo k hi hhi_mem x (by omega)

/-- `pruneUnreachable` preserves `evalOBDD` on every input. -/
theorem pruneUnreachable_eval {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (x : Fin n → Bool) :
    evalOBDD (pruneUnreachable G) x = evalOBDD G x := by
  have hroot_mem : G.root ∈ reachableList G :=
    (mem_reachableList_iff hwo G.root).mpr ⟨hwo.root_lt, Relation.ReflTransGen.refl⟩
  exact pruneUnreachable_evalNode hwo n G.root hroot_mem x (by omega)

/-! ## Section 6: Hash-Consing Smart Constructor (`mkNode`) -/

/-- Linear lookup for an existing `BDDNode` in a table, returning its index if present. -/
def findNodeAux {n : Nat} (nd : BDDNode n) : Nat → List (BDDNode n) → Option Nat
  | _, [] => none
  | idx, a :: as => if a = nd then some idx else findNodeAux nd (idx + 1) as

/-- Searches `table` for an entry equal to `nd`. -/
def findNode {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) : Option Nat :=
  findNodeAux nd 0 table

/-- Specification of `findNodeAux`: `some idx` gives an exact match; `none` means `nd` is absent. -/
theorem findNodeAux_spec {n : Nat} (nd : BDDNode n) :
    ∀ (base : Nat) (l : List (BDDNode n)),
      (∀ idx, findNodeAux nd base l = some idx →
        base ≤ idx ∧ idx - base < l.length ∧ l[idx - base]? = some nd) ∧
      (findNodeAux nd base l = none → nd ∉ l)
  | _, [] => by
    constructor
    · intro _ h; cases h
    · intro _; simp
  | base, a :: as => by
    unfold findNodeAux
    by_cases h : a = nd
    · subst h
      simp only [↓reduceIte]
      constructor
      · intro idx hidx
        have heq : base = idx := Option.some.inj hidx
        subst heq
        simp
      · intro hnone; cases hnone
    · simp only [h, ↓reduceIte]
      have ih := findNodeAux_spec nd (base + 1) as
      constructor
      · intro idx hidx
        obtain ⟨hle, hlt, hget⟩ := ih.1 idx hidx
        refine ⟨by omega, by simp; omega, ?_⟩
        have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget
      · intro hnone
        have hnot := ih.2 hnone
        simp [Ne.symm h, hnot]

/-- If `findNode table nd = some idx`, then `idx < table.length` and `table[idx] = nd`. -/
theorem findNode_some {n : Nat} {table : List (BDDNode n)} {nd : BDDNode n} {idx : Nat}
    (h : findNode table nd = some idx) :
    idx < table.length ∧ table[idx]? = some nd := by
  obtain ⟨_, hlt, hget⟩ := (findNodeAux_spec nd 0 table).1 idx h
  simpa using And.intro hlt hget

/-- If `findNode table nd = none`, then `nd ∉ table`. -/
theorem findNode_none {n : Nat} {table : List (BDDNode n)} {nd : BDDNode n}
    (h : findNode table nd = none) : nd ∉ table :=
  (findNodeAux_spec nd 0 table).2 h

/-- Hash-consing smart constructor enforcing both Bryant reduction rules:
eliminates `branch _ lo lo` directly to `lo`, reuses any existing equal node in `table`, and
otherwise appends `nd` to the end of `table`. -/
def mkNode {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) : List (BDDNode n) × Nat :=
  match nd with
  | .branch v lo hi =>
    if lo = hi then
      (table, lo)
    else
      match findNode table (.branch v lo hi) with
      | some idx => (table, idx)
      | none => (table ++ [.branch v lo hi], table.length)
  | .sink b =>
    match findNode table (.sink b) with
    | some idx => (table, idx)
    | none => (table ++ [.sink b], table.length)

/-- `mkNode` is append-only: its output table extends `table` by at most one appended element. -/
theorem mkNode_extends {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) :
    ∃ extra : List (BDDNode n), (mkNode table nd).1 = table ++ extra ∧ extra.length ≤ 1 := by
  cases nd with
  | sink b =>
    unfold mkNode
    cases hfind : findNode table (.sink b) with
    | some _ => simp only [hfind]; exact ⟨[], by simp, Nat.zero_le 1⟩
    | none => simp only [hfind]; exact ⟨[.sink b], rfl, Nat.le_refl 1⟩
  | branch v lo hi =>
    unfold mkNode
    by_cases h : lo = hi
    · simp only [h, ↓reduceIte]
      exact ⟨[], by simp, Nat.zero_le 1⟩
    · simp only [h, ↓reduceIte]
      cases hfind : findNode table (.branch v lo hi) with
      | some _ => exact ⟨[], by simp, Nat.zero_le 1⟩
      | none => exact ⟨[.branch v lo hi], rfl, Nat.le_refl 1⟩

/-- `mkNode` adds at most one node to `table`. -/
theorem mkNode_length_le {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) :
    (mkNode table nd).1.length ≤ table.length + 1 := by
  obtain ⟨extra, heq, hlen⟩ := mkNode_extends table nd
  rw [heq, List.length_append]
  omega

/-- Valid child-ordering precondition for inserting `nd` into a well-ordered `table`. -/
def ValidNewNode {n : Nat} (π : Equiv.Perm (Fin n)) (table : List (BDDNode n)) : BDDNode n → Prop
  | .sink _ => True
  | .branch v lo hi =>
    lo < table.length ∧ hi < table.length ∧
    (π.symm v).val < idxRank π table lo ∧ (π.symm v).val < idxRank π table hi

/-- Combined soundness invariants of `mkNode`: preserves `WellOrderedNodes`, `NoRedundant`, and
`NoDuplicate`; returns an in-bounds index with rank `≥ nodeRank π nd`; and matches exact
Shannon semantics. -/
theorem mkNode_invariants {n : Nat} {π : Equiv.Perm (Fin n)} {table : List (BDDNode n)}
    {nd : BDDNode n} (hwo : WellOrderedNodes π table) (hnr : NoRedundant table)
    (hndup : NoDuplicate table) (hval : ValidNewNode π table nd) :
    let res := mkNode table nd
    WellOrderedNodes π res.1 ∧
    NoRedundant res.1 ∧
    NoDuplicate res.1 ∧
    res.2 < res.1.length ∧
    nodeRank π nd ≤ idxRank π res.1 res.2 ∧
    (∀ x, evalNode res.1 res.2 x =
      match nd with
      | .sink b => b
      | .branch v lo hi => if x v then evalNode table hi x else evalNode table lo x) := by
  cases nd with
  | sink b =>
    unfold mkNode
    cases hfind : findNode table (.sink b) with
    | some idx =>
      simp only [hfind]
      obtain ⟨hlt, hget⟩ := findNode_some hfind
      refine ⟨hwo, hnr, hndup, hlt, ?_, ?_⟩
      · simp [idxRank, hget, nodeRank]
      · intro x
        exact evalNode_sink table idx b hget x
    | none =>
      simp only [hfind]
      have hnot := findNode_none hfind
      have hwo' : WellOrderedNodes π (table ++ [.sink b]) := by
        intro u hu v lo hi hnd
        by_cases hult : u < table.length
        · rw [List.getElem_append_left hult] at hnd
          have hc := hwo u hult v lo hi hnd
          rw [idxRank_append_of_lt π table [.sink b] hc.1,
              idxRank_append_of_lt π table [.sink b] hc.2.1]
          exact ⟨by simp; omega, by simp; omega, hc.2.2.1, hc.2.2.2⟩
        · have hu_eq : u = table.length := by simp at hu; omega
          subst hu_eq
          simp at hnd
      have hnr' : NoRedundant (table ++ [.sink b]) := by
        intro u hu v lo hi hnd
        by_cases hult : u < table.length
        · rw [List.getElem_append_left hult] at hnd
          exact hnr u hult v lo hi hnd
        · have hu_eq : u = table.length := by simp at hu; omega
          subst hu_eq; simp at hnd
      have hndup' : NoDuplicate (table ++ [.sink b]) := by
        intro u w hu hw heq
        by_cases hult : u < table.length <;> by_cases hwlt : w < table.length
        · rw [List.getElem_append_left hult, List.getElem_append_left hwlt] at heq
          exact hndup u w hult hwlt heq
        · have hw_eq : w = table.length := by simp at hw; omega
          subst hw_eq
          rw [List.getElem_append_left hult] at heq
          simp at heq
          exact False.elim (hnot (heq ▸ List.getElem_mem hult))
        · have hu_eq : u = table.length := by simp at hu; omega
          subst hu_eq
          rw [List.getElem_append_left hwlt] at heq
          simp at heq
          exact False.elim (hnot (heq.symm ▸ List.getElem_mem hwlt))
        · simp at hu hw; omega
      refine ⟨hwo', hnr', hndup', by simp, ?_, ?_⟩
      · simp [idxRank, nodeRank]
      · intro x
        exact evalNode_sink (table ++ [.sink b]) table.length b (by simp) x
  | branch v lo hi =>
    obtain ⟨hlo_lt, hhi_lt, hlo_rk, hhi_rk⟩ := hval
    unfold mkNode
    by_cases hEq : lo = hi
    · subst hEq
      simp only [↓reduceIte]
      refine ⟨hwo, hnr, hndup, hlo_lt, Nat.le_of_lt hlo_rk, ?_⟩
      intro x
      cases x v <;> rfl
    · simp only [hEq, ↓reduceIte]
      cases hfind : findNode table (.branch v lo hi) with
      | some idx =>
        obtain ⟨hlt, hget⟩ := findNode_some hfind
        refine ⟨hwo, hnr, hndup, hlt, ?_, ?_⟩
        · simp [idxRank, hget, nodeRank]
        · intro x
          exact evalNode_branch hwo hget x
      | none =>
        have hnot := findNode_none hfind
        have hwo' : WellOrderedNodes π (table ++ [.branch v lo hi]) := by
          intro u hu w l r hnd
          by_cases hult : u < table.length
          · rw [List.getElem_append_left hult] at hnd
            have hc := hwo u hult w l r hnd
            rw [idxRank_append_of_lt π table _ hc.1,
                idxRank_append_of_lt π table _ hc.2.1]
            exact ⟨by simp; omega, by simp; omega, hc.2.2.1, hc.2.2.2⟩
          · have hu_eq : u = table.length := by simp at hu; omega
            subst hu_eq
            simp at hnd
            rcases hnd with ⟨rfl, rfl, rfl⟩
            rw [idxRank_append_of_lt π table _ hlo_lt,
                idxRank_append_of_lt π table _ hhi_lt]
            exact ⟨by simp; omega, by simp; omega, hlo_rk, hhi_rk⟩
        have hnr' : NoRedundant (table ++ [.branch v lo hi]) := by
          intro u hu w l r hnd
          by_cases hult : u < table.length
          · rw [List.getElem_append_left hult] at hnd
            exact hnr u hult w l r hnd
          · have hu_eq : u = table.length := by simp at hu; omega
            subst hu_eq
            simp at hnd
            rcases hnd with ⟨_, rfl, rfl⟩
            exact hEq
        have hndup' : NoDuplicate (table ++ [.branch v lo hi]) := by
          intro u w hu hw heq
          by_cases hult : u < table.length <;> by_cases hwlt : w < table.length
          · rw [List.getElem_append_left hult, List.getElem_append_left hwlt] at heq
            exact hndup u w hult hwlt heq
          · have hw_eq : w = table.length := by simp at hw; omega
            subst hw_eq
            rw [List.getElem_append_left hult] at heq
            simp at heq
            exact False.elim (hnot (heq ▸ List.getElem_mem hult))
          · have hu_eq : u = table.length := by simp at hu; omega
            subst hu_eq
            rw [List.getElem_append_left hwlt] at heq
            simp at heq
            exact False.elim (hnot (heq.symm ▸ List.getElem_mem hwlt))
          · simp at hu hw; omega
        refine ⟨hwo', hnr', hndup', by simp, ?_, ?_⟩
        · simp [idxRank, nodeRank]
        · intro x
          have hget : (table ++ [.branch v lo hi])[table.length]? = some (.branch v lo hi) := by
            simp
          rw [evalNode_branch hwo' hget x,
              evalNode_append [.branch v lo hi] hwo hlo_lt x,
              evalNode_append [.branch v lo hi] hwo hhi_lt x]

/-! ## Section 7: Bottom-Up Reduction Algorithm (`reduceOBDD`) -/

/-- State threaded through bottom-up reduction: the reduced hash-consed node table and an
association list mapping reduced original node indices to their new indices in `table`. -/
structure ReduceState (n : Nat) where
  -- Accumulated reduced node table.
  table : List (BDDNode n)
  -- Association list `(oldIdx, newIdx)` for already-reduced vertices.
  remap : List (Nat × Nat)

/-- Reduces a single vertex `u` of `G` (assuming its children are already mapped in `st.remap`). -/
def reduceOneNode {n : Nat} (G : OBDD n) (u : Nat) (st : ReduceState n) : ReduceState n :=
  match G.nodes[u]? with
  | some (.sink b) =>
    let res := mkNode st.table (.sink b)
    ⟨res.1, (u, res.2) :: st.remap⟩
  | some (.branch v lo hi) =>
    let lo' := (st.remap.lookup lo).getD 0
    let hi' := (st.remap.lookup hi).getD 0
    let res := mkNode st.table (.branch v lo' hi')
    ⟨res.1, (u, res.2) :: st.remap⟩
  | none => st

/-- Processes a list of vertex indices at rank `r`, reducing each index whose `idxRank` equals `r`. -/
def reduceRankList {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (r : Nat) :
    List Nat → ReduceState n → ReduceState n
  | [], st => st
  | u :: us, st =>
    let st' := if idxRank π G.nodes u = r then reduceOneNode G u st else st
    reduceRankList π G r us st'

/-- Reduces all vertices of `G` at rank `r`. -/
def reduceAtRank {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (r : Nat)
    (st : ReduceState n) : ReduceState n :=
  reduceRankList π G r (List.range G.nodes.length) st

/-- Sweeps ranks from `r` down to `0` to build the full bottom-up reduced table. -/
def reduceRanks {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    Nat → ReduceState n → ReduceState n
  | 0, st => reduceAtRank π G 0 st
  | r + 1, st => reduceRanks π G r (reduceAtRank π G (r + 1) st)

/-- Concrete bottom-up **Bryant ROBDD Reduction Algorithm**: reduces every level from `n` (sinks)
down to `0` via hash-consing `mkNode`, then compacts to reachable vertices via `pruneUnreachable`. -/
def reduceOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : OBDD n :=
  let st := reduceRanks π G n ⟨[], []⟩
  let newRoot := (st.remap.lookup G.root).getD 0
  pruneUnreachable ⟨st.table, newRoot⟩

/-- Invariant maintained during bottom-up reduction at threshold rank `r`:
1. `st.table` satisfies `WellOrderedNodes`, `NoRedundant`, and `NoDuplicate`.
2. Every mapped entry `(u, out) ∈ st.remap` satisfies `out < st.table.length`, rank non-decrease,
   and exact semantic preservation.
3. Every original vertex `u < G.nodes.length` with `idxRank > r` is mapped in `st.remap`.
4. `st.table.length ≤ st.remap.length`, and keys in `st.remap` are duplicate-free and in bounds. -/
structure ReduceInv {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (r : Nat)
    (st : ReduceState n) : Prop where
  -- Table is strictly `π`-ordered.
  wo : WellOrderedNodes π st.table
  -- Table has no redundant branches.
  nr : NoRedundant st.table
  -- Table has no duplicate entries.
  ndup : NoDuplicate st.table
  -- Table length is bounded by the number of remapped vertices.
  len_le : st.table.length ≤ st.remap.length
  -- Keys in `st.remap` are duplicate-free.
  keys_nodup : (st.remap.map Prod.fst).Nodup
  -- Every key in `st.remap` is a valid vertex index of `G`.
  keys_lt : ∀ p ∈ st.remap, p.1 < G.nodes.length
  -- Every key in `st.remap` has rank `≥ r`.
  keys_rank_ge : ∀ p ∈ st.remap, r ≤ idxRank π G.nodes p.1
  -- Every lookup result is in bounds, has rank `≥` the original, and preserves semantics.
  lookup_ok : ∀ u out, st.remap.lookup u = some out →
    out < st.table.length ∧
    idxRank π G.nodes u ≤ idxRank π st.table out ∧
    (∀ x, evalNode st.table out x = evalNode G.nodes u x)
  -- Every vertex of `G` with rank strictly greater than `r` is already mapped.
  higher_mapped : ∀ u < G.nodes.length, r < idxRank π G.nodes u →
    ∃ out, st.remap.lookup u = some out

/-- Helper: extending a `ReduceState` by appending to `table` preserves `lookup_ok` on old entries. -/
theorem lookup_ok_append {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    {table extra : List (BDDNode n)} {remap : List (Nat × Nat)}
    (hwo : WellOrderedNodes π table)
    (hlookup : ∀ u out, remap.lookup u = some out →
      out < table.length ∧
      idxRank π G.nodes u ≤ idxRank π table out ∧
      (∀ x, evalNode table out x = evalNode G.nodes u x))
    (u out : Nat) (h : remap.lookup u = some out) :
    out < (table ++ extra).length ∧
    idxRank π G.nodes u ≤ idxRank π (table ++ extra) out ∧
    (∀ x, evalNode (table ++ extra) out x = evalNode G.nodes u x) := by
  obtain ⟨hlt, hrk, heval⟩ := hlookup u out h
  refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [idxRank_append_of_lt π table extra hlt]
    exact hrk
  · intro x
    rw [evalNode_append extra hwo hlt x]
    exact heval x

/-- Reducing a single fresh vertex `u` at rank `r` preserves `ReduceInv` and maps `u`. -/
theorem reduceOneNode_preserves {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwoG : WellOrdered π G) {r u : Nat} {st : ReduceState n}
    (hinv : ReduceInv π G r st) (hu : u < G.nodes.length) (hrk : idxRank π G.nodes u = r)
    (hfresh : u ∉ st.remap.map Prod.fst) :
    ReduceInv π G r (reduceOneNode G u st) ∧
    (∀ w, (∃ out, st.remap.lookup w = some out) →
      ∃ out, (reduceOneNode G u st).remap.lookup w = some out) ∧
    (∃ out, (reduceOneNode G u st).remap.lookup u = some out) := by
  unfold reduceOneNode
  rw [List.getElem?_eq_getElem hu]
  cases hnd : G.nodes[u] with
  | sink b =>
    dsimp only
    have hmk := mkNode_invariants hinv.wo hinv.nr hinv.ndup (nd := .sink b) trivial
    obtain ⟨extra, hextra, hlen_ex⟩ := mkNode_extends st.table (.sink b)
    have hget : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
    refine ⟨?_, ?_, ?_⟩
    · refine
      { wo := hmk.1
        nr := hmk.2.1
        ndup := hmk.2.2.1
        len_le := by
          have := mkNode_length_le st.table (.sink b)
          have := hinv.len_le
          simp; omega
        keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
        keys_lt := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hu
          · exact hinv.keys_lt p hp'
        keys_rank_ge := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only; omega
          · exact hinv.keys_rank_ge p hp'
        lookup_ok := by
          intro w out hlook
          by_cases hwu : w = u
          · subst hwu
            simp only [List.lookup_cons_self] at hlook
            have hout := Option.some.inj hlook
            subst hout
            refine ⟨hmk.2.2.2.1, ?_, ?_⟩
            · rw [idxRank_getElem π G.nodes w hu, hnd]
              exact hmk.2.2.2.2.1
            · intro x
              rw [hmk.2.2.2.2.2 x, evalNode_sink G.nodes w b hget x]
          · have hneq : (w == u) = false := beq_false_of_ne hwu
            simp only [List.lookup, hneq] at hlook
            rw [hextra]
            exact lookup_ok_append hinv.wo hinv.lookup_ok w out hlook
        higher_mapped := by
          intro w hw hgt
          obtain ⟨out, hout⟩ := hinv.higher_mapped w hw hgt
          have hwu : w ≠ u := by intro heq; subst heq; omega
          exact ⟨out, by simp [List.lookup, beq_false_of_ne hwu, hout]⟩ }
    · intro w ⟨out, hout⟩
      by_cases hwu : w = u
      · subst hwu; exact ⟨(mkNode st.table (.sink b)).2, by simp⟩
      · exact ⟨out, by simp [List.lookup, beq_false_of_ne hwu, hout]⟩
    · exact ⟨(mkNode st.table (.sink b)).2, by simp⟩
  | branch v lo hi =>
    dsimp only
    have hchild := hwoG.nodes_wo u hu v lo hi hnd
    have hrk_v : (π.symm v).val = r := by
      rw [idxRank_getElem π G.nodes u hu, hnd] at hrk
      simpa [nodeRank] using hrk
    obtain ⟨lo', hlo_look⟩ := hinv.higher_mapped lo hchild.1 (by omega)
    obtain ⟨hi', hhi_look⟩ := hinv.higher_mapped hi hchild.2.1 (by omega)
    obtain ⟨hlo'_lt, hlo'_rk, hlo'_eval⟩ := hinv.lookup_ok lo lo' hlo_look
    obtain ⟨hhi'_lt, hhi'_rk, hhi'_eval⟩ := hinv.lookup_ok hi hi' hhi_look
    have hval : ValidNewNode π st.table (.branch v lo' hi') :=
      ⟨hlo'_lt, hhi'_lt, Nat.lt_of_lt_of_le hchild.2.2.1 hlo'_rk,
        Nat.lt_of_lt_of_le hchild.2.2.2 hhi'_rk⟩
    have hmk := mkNode_invariants hinv.wo hinv.nr hinv.ndup hval
    obtain ⟨extra, hextra, hlen_ex⟩ := mkNode_extends st.table (.branch v lo' hi')
    have hget : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
    simp only [hlo_look, hhi_look, Option.getD_some]
    refine ⟨?_, ?_, ?_⟩
    · refine
      { wo := hmk.1
        nr := hmk.2.1
        ndup := hmk.2.2.1
        len_le := by
          have := mkNode_length_le st.table (.branch v lo' hi')
          have := hinv.len_le
          simp; omega
        keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
        keys_lt := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hu
          · exact hinv.keys_lt p hp'
        keys_rank_ge := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only; omega
          · exact hinv.keys_rank_ge p hp'
        lookup_ok := by
          intro w out hlook
          by_cases hwu : w = u
          · subst hwu
            simp only [List.lookup_cons_self] at hlook
            have hout := Option.some.inj hlook
            subst hout
            refine ⟨hmk.2.2.2.1, ?_, ?_⟩
            · rw [idxRank_getElem π G.nodes w hu, hnd]
              exact hmk.2.2.2.2.1
            · intro x
              have hev := hmk.2.2.2.2.2 x
              dsimp only at hev
              rw [hev, evalNode_branch hwoG.nodes_wo hget x, hlo'_eval x, hhi'_eval x]
          · have hneq : (w == u) = false := beq_false_of_ne hwu
            simp only [List.lookup, hneq] at hlook
            rw [hextra]
            exact lookup_ok_append hinv.wo hinv.lookup_ok w out hlook
        higher_mapped := by
          intro w hw hgt
          obtain ⟨out, hout⟩ := hinv.higher_mapped w hw hgt
          have hwu : w ≠ u := by intro heq; subst heq; omega
          exact ⟨out, by simp [List.lookup, beq_false_of_ne hwu, hout]⟩ }
    · intro w ⟨out, hout⟩
      by_cases hwu : w = u
      · subst hwu; exact ⟨(mkNode st.table (.branch v lo' hi')).2, by simp⟩
      · exact ⟨out, by simp [List.lookup, beq_false_of_ne hwu, hout]⟩
    · exact ⟨(mkNode st.table (.branch v lo' hi')).2, by simp⟩

/-- Processing a duplicate-free list of fresh indices at rank `r` preserves `ReduceInv` and maps
every element of `us` whose rank is `r`. -/
theorem reduceRankList_preserves {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwoG : WellOrdered π G) (r : Nat) :
    ∀ (us : List Nat) (st : ReduceState n),
      us.Nodup →
      (∀ u ∈ us, u < G.nodes.length) →
      (∀ u ∈ us, idxRank π G.nodes u = r → u ∉ st.remap.map Prod.fst) →
      ReduceInv π G r st →
      ReduceInv π G r (reduceRankList π G r us st) ∧
      (∀ w, (∃ out, st.remap.lookup w = some out) →
        ∃ out, (reduceRankList π G r us st).remap.lookup w = some out) ∧
      (∀ u ∈ us, idxRank π G.nodes u = r →
        ∃ out, (reduceRankList π G r us st).remap.lookup u = some out)
  | [], st, _, _, _, hinv => ⟨hinv, fun _ h => h, fun _ hu => by cases hu⟩
  | u :: us, st, hnodup, hlt, hfresh, hinv => by
    rw [List.nodup_cons] at hnodup
    unfold reduceRankList
    by_cases hrk : idxRank π G.nodes u = r
    · simp only [hrk, ↓reduceIte]
      have h1 := reduceOneNode_preserves hwoG hinv (hlt u (by simp)) hrk (hfresh u (by simp) hrk)
      have hfresh' : ∀ w ∈ us, idxRank π G.nodes w = r →
          w ∉ (reduceOneNode G u st).remap.map Prod.fst := by
        intro w hw hrkw
        have hwu : w ≠ u := fun heq => hnodup.1 (heq ▸ hw)
        have hbase := hfresh w (by simp [hw]) hrkw
        have hu_lt : u < G.nodes.length := hlt u (by simp)
        unfold reduceOneNode
        rw [List.getElem?_eq_getElem hu_lt]
        cases G.nodes[u] <;> simp [hwu, hbase]
      have h2 := reduceRankList_preserves hwoG r us (reduceOneNode G u st) hnodup.2
        (fun w hw => hlt w (by simp [hw])) hfresh' h1.1
      refine ⟨h2.1, fun w hw => h2.2.1 w (h1.2.1 w hw), ?_⟩
      intro w hw hrkw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact h2.2.1 w h1.2.2
      · exact h2.2.2 w hw' hrkw
    · simp only [hrk, ↓reduceIte]
      have h2 := reduceRankList_preserves hwoG r us st hnodup.2
        (fun w hw => hlt w (by simp [hw]))
        (fun w hw hrkw => hfresh w (by simp [hw]) hrkw) hinv
      refine ⟨h2.1, h2.2.1, ?_⟩
      intro w hw hrkw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact False.elim (hrk hrkw)
      · exact h2.2.2 w hw' hrkw

/-- One level step of bottom-up reduction: given `ReduceInv` at `r + 1` with all vertices of rank
`≥ r + 1` already mapped, `reduceAtRank π G r` produces `ReduceInv` at `r` with all vertices of
rank `≥ r` mapped. -/
theorem reduceAtRank_step {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwoG : WellOrdered π G) (r : Nat) (st : ReduceState n)
    (hinv_prev : ReduceInv π G (r + 1) st)
    (hmapped : ∀ u < G.nodes.length, r + 1 ≤ idxRank π G.nodes u →
      ∃ out, st.remap.lookup u = some out) :
    ReduceInv π G r (reduceAtRank π G r st) ∧
    (∀ u < G.nodes.length, r ≤ idxRank π G.nodes u →
      ∃ out, (reduceAtRank π G r st).remap.lookup u = some out) := by
  have hinv_r : ReduceInv π G r st :=
    { wo := hinv_prev.wo
      nr := hinv_prev.nr
      ndup := hinv_prev.ndup
      len_le := hinv_prev.len_le
      keys_nodup := hinv_prev.keys_nodup
      keys_lt := hinv_prev.keys_lt
      keys_rank_ge := fun p hp => Nat.le_of_succ_le (hinv_prev.keys_rank_ge p hp)
      lookup_ok := hinv_prev.lookup_ok
      higher_mapped := fun u hu hgt => hmapped u hu hgt }
  have hfresh : ∀ u ∈ List.range G.nodes.length,
      idxRank π G.nodes u = r → u ∉ st.remap.map Prod.fst := by
    intro u _ hrk hmem
    rw [List.mem_map] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    have hge := hinv_prev.keys_rank_ge p hp
    omega
  have hres := reduceRankList_preserves hwoG r (List.range G.nodes.length) st
    List.nodup_range (fun u hu => List.mem_range.mp hu) hfresh hinv_r
  refine ⟨hres.1, ?_⟩
  intro u hu hge
  by_cases heq : idxRank π G.nodes u = r
  · exact hres.2.2 u (List.mem_range.mpr hu) heq
  · exact hres.2.1 u (hmapped u hu (by omega))

/-- Sweeping `reduceRanks π G r` from a state where all vertices of rank `≥ r + 1` are mapped
yields `ReduceInv` at `0` with every vertex of `G` mapped. -/
theorem reduceRanks_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwoG : WellOrdered π G) :
    ∀ (r : Nat) (st : ReduceState n),
      ReduceInv π G (r + 1) st →
      (∀ u < G.nodes.length, r + 1 ≤ idxRank π G.nodes u →
        ∃ out, st.remap.lookup u = some out) →
      ReduceInv π G 0 (reduceRanks π G r st) ∧
      (∀ u < G.nodes.length, ∃ out, (reduceRanks π G r st).remap.lookup u = some out)
  | 0, st, hinv, hmapped => by
    have h := reduceAtRank_step hwoG 0 st hinv hmapped
    exact ⟨h.1, fun u hu => h.2 u hu (Nat.zero_le _)⟩
  | r + 1, st, hinv, hmapped => by
    have h := reduceAtRank_step hwoG (r + 1) st hinv hmapped
    exact reduceRanks_spec hwoG r (reduceAtRank π G (r + 1) st) h.1 h.2

/-- The initial empty reduction state satisfies `ReduceInv` at threshold `n + 1`. -/
theorem reduceInv_empty {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    ReduceInv π G (n + 1) ⟨[], []⟩ where
  wo := fun _ hu => by cases hu
  nr := fun _ hu => by cases hu
  ndup := fun _ _ hu => by cases hu
  len_le := Nat.le_refl 0
  keys_nodup := List.nodup_nil
  keys_lt := fun _ hp => by cases hp
  keys_rank_ge := fun _ hp => by cases hp
  lookup_ok := fun _ _ h => by cases h
  higher_mapped := fun u _ hgt => by
    have hle := idxRank_le π G.nodes u
    omega

/-- Helper: any duplicate-free list of naturals bounded by `m` has length `≤ m`. -/
theorem nodup_length_le_of_lt {l : List Nat} {m : Nat}
    (hnodup : l.Nodup) (hlt : ∀ x ∈ l, x < m) : l.length ≤ m := by
  have hsub : l ⊆ List.range m := fun x hx => List.mem_range.mpr (hlt x hx)
  calc l.length
      = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (List.range m).toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
    _ = (List.range m).length := List.toFinset_card_of_nodup List.nodup_range
    _ = m := List.length_range

/-- Main intermediate specification of the unpruned bottom-up reduction table. -/
theorem reduceRanks_full {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) :
    let st := reduceRanks π G n ⟨[], []⟩
    let raw : OBDD n := ⟨st.table, (st.remap.lookup G.root).getD 0⟩
    WellOrdered π raw ∧ NoRedundant raw.nodes ∧ NoDuplicate raw.nodes ∧
    raw.size ≤ G.size ∧ ∀ x, evalOBDD raw x = evalOBDD G x := by
  have hbase : ∀ u < G.nodes.length, n + 1 ≤ idxRank π G.nodes u →
      ∃ out, ([] : List (Nat × Nat)).lookup u = some out := by
    intro u _ hge
    have hle := idxRank_le π G.nodes u
    omega
  obtain ⟨hinv, hall⟩ := reduceRanks_spec hwo n ⟨[], []⟩ (reduceInv_empty π G) hbase
  obtain ⟨rootOut, hrootLook⟩ := hall G.root hwo.root_lt
  obtain ⟨hroot_lt, _, hroot_eval⟩ := hinv.lookup_ok G.root rootOut hrootLook
  refine ⟨⟨?_, hinv.wo⟩, hinv.nr, hinv.ndup, ?_, ?_⟩
  · simpa [hrootLook] using hroot_lt
  · change (reduceRanks π G n ⟨[], []⟩).table.length ≤ G.nodes.length
    have hkeys_lt : ∀ x ∈ (reduceRanks π G n ⟨[], []⟩).remap.map Prod.fst, x < G.nodes.length := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact hinv.keys_lt p hp
    have hlen_remap : (reduceRanks π G n ⟨[], []⟩).remap.length ≤ G.nodes.length := by
      have h1 := nodup_length_le_of_lt hinv.keys_nodup hkeys_lt
      simpa using h1
    exact Nat.le_trans hinv.len_le hlen_remap
  · intro x
    change evalNode (reduceRanks π G n ⟨[], []⟩).table
        ((reduceRanks π G n ⟨[], []⟩).remap.lookup G.root |>.getD 0) x =
      evalNode G.nodes G.root x
    simpa [hrootLook] using hroot_eval x

/-- **Bryant Reduction Semantics Preservation:** bottom-up reduction preserves the exact Boolean
function computed by every well-ordered `OBDD n`. -/
theorem reduceOBDD_eval {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (x : Fin n → Bool) :
    evalOBDD (reduceOBDD π G) x = evalOBDD G x := by
  have hfull := reduceRanks_full hwo
  unfold reduceOBDD
  rw [pruneUnreachable_eval hfull.1 x]
  exact hfull.2.2.2.2 x

/-- **Bryant Reduction Canonical-Form Theorem:** bottom-up reduction produces a fully reduced
`ROBDD` (`WellOrdered`, `AllReachable`, `NoRedundant`, `NoDuplicate`). -/
theorem reduceOBDD_isReduced {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) : IsReduced π (reduceOBDD π G) := by
  have hfull := reduceRanks_full hwo
  unfold reduceOBDD
  exact
    { wellOrdered := pruneUnreachable_wellOrdered hfull.1
      allReachable := pruneUnreachable_allReachable hfull.1
      noRedundant := pruneUnreachable_noRedundant hfull.1 hfull.2.1
      noDuplicate := pruneUnreachable_noDuplicate hfull.1 hfull.2.2.1 }

/-- **Bryant Reduction Size Monotonicity:** bottom-up reduction never increases the node count. -/
theorem reduceOBDD_size_le {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) : (reduceOBDD π G).size ≤ G.size := by
  have hfull := reduceRanks_full hwo
  unfold reduceOBDD
  exact Nat.le_trans (pruneUnreachable_size_le _) hfull.2.2.2.1

end PNP.Bryant86OBDDCore
