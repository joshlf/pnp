/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakPigeonholeResArbitraryMCore
import PNP.RegularResAndROBP

/-!
# Buss–Pitassi `WPHP` Binary-Tree & `b`-Way Hole-Splitting Core (`SearchROBP` / `RegularRes`)

This module establishes the combinatorial and proof-theoretic core of Samuel R. Buss and
Toniann Pitassi's (*Computer Science Logic (CSL 1997)*, LNCS 1414:149–156, 1998,
`doi:10.1007/bfb0028012`) subexponential resolution upper bound for the weak pigeonhole principle
`WPHP^m_n`, formulated simultaneously in:

1. **Monotone positive block-clause derivations (`ResDeriv`):**
   - `bpBlockClause m n P H` represents the positive disjunction `⋁_{i ∈ P} ⋁_{j ∈ H} p_{i, j}`
     with exact width `|P| * |H|`, positive-literal characterization, and exact semantics under
     truth assignments.
   - `bp_binary_hole_split_step`: given two disjoint pigeon blocks `P_L, P_R` covered over holes `H`,
     eliminating a single hole `h ∈ H` using hole-collision axioms `¬p_{i₁, h} ∨ ¬p_{i₂, h}` in
     at most `2 * |P_L| * |P_R| + |P_L|` resolution steps.
   - `bp_hole_split_step`: given `k + 1` pairwise disjoint pigeon blocks and `k` target holes `J`,
     eliminating all `k` holes simultaneously via subset-DP monotone resolution, tracking exact
     step-count, width, and tree/DAG size recurrences.

2. **Compositional Hole-Ordered `SearchROBP` & `RegularResProof` Tournament Engine:**
   - `ROBPState cnf` provides an append-only topological DAG builder with `addSink`, `addBranch`,
     prefix-invariance lemmas (`ROBPState.Extends`), and a hole-ordering predicate
     `IsHoleOrderedROBP`.
   - For any hole-block width `k ≥ 1`, depth `L ≥ 1` with `n ≤ k * L`, and `M = (k + 1) ^ L ≤ m`,
     `bp_wphp_holeOrdered_searchROBP_param` constructs an explicit, computable, hole-ordered
     `SearchROBP (wphpCNF m n)` of size at most `M + 12 * k * 2 ^ k * M ^ 2`.
   - Via `PNP.RegularResAndROBP.searchROBPToRegularRes`, `bp_wphp_regularRes_ub_param` and
     `bp_wphp_dagRes_ub_param` yield exact-size `RegularResProof` and `DAGResProof` refutations
     of both `wphpCNF m n` and `fwphpCNF m n` (tightening the cubic `M^3` DAG bound to quadratic
     `M^2` while strengthening general `DAGRes` to hole-ordered `RegularRes`).

All theorems are proved strictly within Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussPitassiWPHPBinaryTreeCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.ParallelKtAndWeakProofBarrier
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM

/-! ## Section 1: Monotone Block Clauses & Binary / `b`-Way Hole-Splitting Steps -/

/-- Positive Buss–Pitassi block clause `⋁_{i ∈ P} ⋁_{j ∈ H} p_{i, j}` asserting that at least one
pigeon in `P` lands in at least one hole in `H`. -/
abbrev bpBlockClause (m n : Nat) (P : List (Fin m)) (H : List (Fin n)) : Clause (m * n) :=
  blockClause m n P H

/-- Exact literal count (width) of `bpBlockClause m n P H`: `P.length * H.length`. -/
theorem bpBlockClause_length (m n : Nat) (P : List (Fin m)) (H : List (Fin n)) :
    (bpBlockClause m n P H).length = P.length * H.length := by
  dsimp only [bpBlockClause, blockClause]
  induction P with
  | nil => simp
  | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      ring

/-- Every literal occurring in `bpBlockClause m n P H` is positive (`sign = true`). -/
theorem bpBlockClause_all_pos {m n : Nat} {P : List (Fin m)} {H : List (Fin n)}
    {l : Lit (m * n)} (hl : l ∈ bpBlockClause m n P H) : l.sign = true := by
  obtain ⟨i, _, j, _, rfl⟩ := mem_blockClause.mp hl
  rfl

/-- Exact semantics of `bpBlockClause m n P H`: it evaluates to `true` under `a` iff some
pigeon `i ∈ P` maps to some hole `j ∈ H` under `a`. -/
theorem bpBlockClause_eval_iff {m n : Nat} (P : List (Fin m)) (H : List (Fin n))
    (a : Assignment (m * n)) :
    (bpBlockClause m n P H).eval a = true ↔
      ∃ i ∈ P, ∃ j ∈ H, a (wphpVar m n i j) = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hev⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_blockClause.mp hl
    refine ⟨i, hi, j, hj, ?_⟩
    simpa [Lit.eval, posVar] using hev
  · rintro ⟨i, hi, j, hj, ha⟩
    refine ⟨posVar m n i j, mem_blockClause.mpr ⟨i, hi, j, hj, rfl⟩, ?_⟩
    simpa [Lit.eval, posVar] using ha

/-- Disjointness of two pigeon lists: no pigeon belongs to both `P_L` and `P_R`. -/
def PigeonDisjoint {m : Nat} (P_L P_R : List (Fin m)) : Prop :=
  ∀ p, p ∈ P_L → p ∉ P_R

/-- **Buss–Pitassi Binary-Tree Hole-Splitting Step (`bp_binary_hole_split_step`):**
Given two disjoint pigeon blocks `P_L, P_R` whose monotone block clauses over hole list `H` are
already covered by `D`, eliminating a single hole `h` derives `bpBlockClause m n (P_L ++ P_R)
(H.filter (· ≠ h))` in at most `2 * (P_L.length + P_R.length) ^ 2 + (P_L.length + P_R.length)`
resolution steps. -/
theorem bp_binary_hole_split_step {m n : Nat} (P_L P_R : List (Fin m))
    (hdisj : PigeonDisjoint P_L P_R) (H : List (Fin n)) (h : Fin n)
    (D : ResDeriv (wphpCNF m n))
    (hL : D.Covers (bpBlockClause m n P_L H))
    (hR : D.Covers (bpBlockClause m n P_R H)) :
    ∃ D' : ResDeriv (wphpCNF m n), D.Le D' ∧
      D'.len ≤ D.len + (2 * (P_L.length + P_R.length) ^ 2 + (P_L.length + P_R.length)) ∧
      D'.Covers (bpBlockClause m n (P_L ++ P_R) (H.filter fun j => decide (j ≠ h))) := by
  let G : List (List (Fin m)) := [P_L, P_R]
  have hG : G.Pairwise GroupDisj := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
    intro B hB p hp q hq heq
    rw [List.mem_singleton] at hB
    subst hB; subst heq
    exact hdisj p hp hq
  have hF : G.flatten.length ≤ P_L.length + P_R.length := by
    simp [G]
  have hprev : ∀ T, T.Sublist G → 1 ≤ T.length → D.Covers (famClause m n H T []) := by
    intro T hT hTlen
    have hcov : ∀ g ∈ G, D.Covers (blockClause m n g H) := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg2
      · exact hL
      · rw [List.mem_singleton] at hg2; subst hg2; exact hR
    cases T with
    | nil => simp at hTlen
    | cons a rest =>
        have ha : a ∈ G := hT.subset List.mem_cons_self
        refine (hcov a ha).weaken ?_
        intro l hl
        obtain ⟨i, hi, j, hj, rfl⟩ := mem_blockClause.mp hl
        refine mem_blockClause.mpr ⟨i, List.mem_flatten.mpr ⟨a, List.mem_cons_self, hi⟩, j, ?_, rfl⟩
        exact List.mem_filter.mpr ⟨hj, by simp⟩
  obtain ⟨D', hle, hlen, hcov'⟩ :=
    bp_round_step G hG H (P_L.length + P_R.length) hF [] h 0 D hprev G (List.Sublist.refl G)
      (by simp [G]) D (ResDeriv.Le.refl D)
  refine ⟨D', hle, ?_, ?_⟩
  · have hsq : 2 * (P_L.length + P_R.length) ^ 2 =
        2 * (P_L.length + P_R.length) * (P_L.length + P_R.length) := by ring
    omega
  · refine hcov'.weaken ?_
    intro l hl
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_blockClause.mp hl
    obtain ⟨hjH, hjNot⟩ := List.mem_filter.mp hj
    have hne : j ≠ h := by
      have h1 : j ∉ [h] := of_decide_eq_true hjNot
      simpa using h1
    have hi' : i ∈ P_L ++ P_R := by simpa [G] using hi
    exact mem_blockClause.mpr ⟨i, hi', j, List.mem_filter.mpr ⟨hjH, decide_eq_true hne⟩, rfl⟩

/-- **Buss–Pitassi `b`-Way Hole-Splitting Step (`bp_hole_split_step`):**
Given `b = k + 1` pairwise disjoint pigeon blocks `G` (each covered over hole list `H`) and a
list `J` of at most `k` holes to eliminate, monotone subset-DP resolution derives the merged
block clause `bpBlockClause m n G.flatten (H.filter (· ∉ J))` in at most
`J.length * 2 ^ G.length * (2 * M * M + M)` additional steps, where `G.flatten.length ≤ M`. -/
theorem bp_hole_split_step {m n : Nat} (G : List (List (Fin m)))
    (hG : G.Pairwise fun A B => ∀ p, p ∈ A → p ∉ B)
    (H J : List (Fin n)) (hJG : J.length < G.length)
    (M : Nat) (hM : G.flatten.length ≤ M)
    (D : ResDeriv (wphpCNF m n))
    (hcov : ∀ g ∈ G, D.Covers (bpBlockClause m n g H)) :
    ∃ D' : ResDeriv (wphpCNF m n), D.Le D' ∧
      D'.len ≤ D.len + J.length * (2 ^ G.length * (2 * M * M + M)) ∧
      D'.Covers (bpBlockClause m n G.flatten (H.filter fun j => decide (j ∉ J))) := by
  have hG' : G.Pairwise GroupDisj :=
    hG.imp fun {A B} (h : ∀ p, p ∈ A → p ∉ B) p hp q hq (heq : p = q) => h p hp (heq ▸ hq)
  obtain ⟨D', hle, hlen, hall⟩ :=
    bp_subset_lemma G hG' H J M hM D hcov J.length (Nat.le_refl _)
  have hfull := hall G (List.Sublist.refl G) hJG
  rw [List.take_length] at hfull
  exact ⟨D', hle, hlen, hfull⟩

/-- **Binary-Tree Hole-Elimination Refutation (`bp_binary_tree_refutation`):**
Setting `b = 2` (`k = 1`, `L = n`), a complete binary tree on `2 ^ n` pigeons eliminates one
hole per level to refute `wphpCNF m n` for every `m ≥ 2 ^ n`. -/
theorem bp_binary_tree_refutation (m n : Nat) (hm : 2 ^ n ≤ m) :
    ∃ π : DAGResProof (wphpCNF m n),
      π.size ≤ 2 ^ n + n * (2 ^ n * bpRoundCost 1 (2 ^ n)) + 1 := by
  have hn : n ≤ 1 * n := by simp
  have hM : (1 + 1) ^ n ≤ m := by simpa using hm
  simpa using buss_pitassi_wphp_dagRes_ub_param 1 n m n hn hM

/-! ## Section 2: Compositional Hole-Ordered `SearchROBP` Builder -/

/-- A valid, topologically ordered prefix of `ROBPNode`s over `N` variables for CNF `cnf`. -/
structure ROBPState {N : Nat} (cnf : CNF N) where
  -- Accumulated nodes in topological order (children have strictly smaller indices).
  nodes : List (ROBPNode N)
  -- Syntactic validity and read-once invariant across `nodes`.
  valid : robpNodesValid cnf [] nodes = true

/-- Number of nodes currently stored in `s : ROBPState cnf`. -/
def ROBPState.len {N : Nat} {cnf : CNF N} (s : ROBPState cnf) : Nat :=
  s.nodes.length

/-- Prefix-extension relation between `ROBPState` snapshots: `s₂` extends `s₁` by appending nodes. -/
def ROBPState.Extends {N : Nat} {cnf : CNF N} (s₁ s₂ : ROBPState cnf) : Prop :=
  s₁.len ≤ s₂.len ∧ s₂.nodes.take s₁.len = s₁.nodes

/-- `ROBPState.Extends` is reflexive. -/
theorem ROBPState.Extends.refl {N : Nat} {cnf : CNF N} (s : ROBPState cnf) :
    s.Extends s :=
  ⟨Nat.le_refl _, List.take_length⟩

/-- `ROBPState.Extends` is transitive. -/
theorem ROBPState.Extends.trans {N : Nat} {cnf : CNF N} {s₁ s₂ s₃ : ROBPState cnf}
    (h₁₂ : s₁.Extends s₂) (h₂₃ : s₂.Extends s₃) : s₁.Extends s₃ := by
  refine ⟨Nat.le_trans h₁₂.1 h₂₃.1, ?_⟩
  have htake : (s₃.nodes.take s₂.len).take s₁.len = s₃.nodes.take s₁.len := by
    rw [List.take_take, Nat.min_eq_left h₁₂.1]
  rw [← htake, h₂₃.2, h₁₂.2]

/-- Prefix extension preserves `nodes[i]?` for all indices `i < s₁.len`. -/
theorem ROBPState.Extends.getElem?_eq {N : Nat} {cnf : CNF N} {s₁ s₂ : ROBPState cnf}
    (hext : s₁.Extends s₂) {i : Nat} (hi : i < s₁.len) :
    s₂.nodes[i]? = s₁.nodes[i]? := by
  have h := List.getElem?_take_of_lt (l := s₂.nodes) (j := s₁.len) hi
  rw [hext.2] at h
  exact h.symm

/-- Prefix extension preserves `robpEvalAt` at all indices `i < s₁.len`. -/
theorem ROBPState.Extends.eval_eq {N : Nat} {cnf : CNF N} {s₁ s₂ : ROBPState cnf}
    (hext : s₁.Extends s₂) (a : Assignment N) {i : Nat} (hi : i < s₁.len) :
    robpEvalAt s₂.nodes a i = robpEvalAt s₁.nodes a i := by
  have h := robpEvalAt_take s₂.valid a s₁.len i hi (Nat.lt_of_lt_of_le hi hext.1)
  rw [hext.2] at h
  exact h.symm

/-- Prefix extension preserves `robpQueriedAt` at all indices `i < s₁.len`. -/
theorem ROBPState.Extends.queried_eq {N : Nat} {cnf : CNF N} {s₁ s₂ : ROBPState cnf}
    (hext : s₁.Extends s₂) {i : Nat} (hi : i < s₁.len) :
    robpQueriedAt s₂.nodes i = robpQueriedAt s₁.nodes i := by
  have hsp : s₂.nodes = s₁.nodes ++ s₂.nodes.drop s₁.len := by
    conv_lhs => rw [← List.take_append_drop s₁.len s₂.nodes]
    rw [hext.2]
  dsimp only [robpQueriedAt]
  rw [hsp, robpQueriedRun_append]
  have hlen : (robpQueriedRun [] s₁.nodes).length = s₁.len := by
    rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]; rfl
  exact robpQueriedRun_getD_prefix (s₂.nodes.drop s₁.len) (robpQueriedRun [] s₁.nodes) i
    (by omega)

/-- Hole-ordering invariant on a list of `ROBPNode (m * n)` relative to a hole ranking
`σ : Fin n → Nat`: along every branch edge, no descendant queries a hole ranked strictly smaller
than the current node's hole. -/
def IsHoleOrderedROBP {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    (nodes : List (ROBPNode (m * n))) : Prop :=
  ∀ (i : Nat) (v : Fin (m * n)) (iF iT : Nat),
    nodes[i]? = some (.branch v iF iT) →
    ∀ w ∈ robpQueriedAt nodes iF ++ robpQueriedAt nodes iT,
      σ (decodeWphpHole hn v) ≤ σ (decodeWphpHole hn w)

/-- Standard increasing hole-ordering (`σ j = j.val`). -/
abbrev IsStdHoleOrderedROBP {m n : Nat} (hn : 0 < n)
    (nodes : List (ROBPNode (m * n))) : Prop :=
  IsHoleOrderedROBP hn (fun j => j.val) nodes

/-- Empty `ROBPState cnf`. -/
def ROBPState.empty {N : Nat} (cnf : CNF N) : ROBPState cnf where
  nodes := []
  valid := rfl

/-- The empty `ROBPState` is trivially hole-ordered. -/
theorem ROBPState.empty_holeOrdered {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    (cnf : CNF (m * n)) :
    IsHoleOrderedROBP hn σ (ROBPState.empty cnf).nodes := by
  intro i v iF iT hget
  simp [ROBPState.empty] at hget

private theorem memBool_false_of_not_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (h : x ∉ xs) : memBool x xs = false := by
  cases hm : memBool x xs with
  | false => rfl
  | true =>
      exfalso
      apply h
      dsimp only [memBool] at hm
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hm
      exact (of_decide_eq_true hxy) ▸ hy

/-- Append a single valid `ROBPNode` to `s : ROBPState cnf`. -/
def ROBPState.push {N : Nat} {cnf : CNF N} (s : ROBPState cnf) (nd : ROBPNode N)
    (hv : robpNodeValid cnf (robpQueriedRun [] s.nodes) nd = true) : ROBPState cnf where
  nodes := s.nodes ++ [nd]
  valid := by
    rw [robpNodesValid_append, s.valid, Bool.true_and]
    simp only [robpNodesValid, hv, Bool.and_true]

/-- Pushing a node extends `s`. -/
theorem ROBPState.push_extends {N : Nat} {cnf : CNF N} (s : ROBPState cnf) (nd : ROBPNode N)
    (hv : robpNodeValid cnf (robpQueriedRun [] s.nodes) nd = true) :
    s.Extends (s.push nd hv) := by
  refine ⟨?_, ?_⟩
  · dsimp only [ROBPState.len, ROBPState.push]; simp
  · dsimp only [ROBPState.len, ROBPState.push]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

/-- Length of `s.push nd hv` is `s.len + 1`. -/
theorem ROBPState.push_len {N : Nat} {cnf : CNF N} (s : ROBPState cnf) (nd : ROBPNode N)
    (hv : robpNodeValid cnf (robpQueriedRun [] s.nodes) nd = true) :
    (s.push nd hv).len = s.len + 1 := by
  dsimp only [ROBPState.len, ROBPState.push]; simp

/-- Lookup at the newly pushed index `s.len` returns `some nd`. -/
theorem ROBPState.push_getElem?_self {N : Nat} {cnf : CNF N} (s : ROBPState cnf) (nd : ROBPNode N)
    (hv : robpNodeValid cnf (robpQueriedRun [] s.nodes) nd = true) :
    (s.push nd hv).nodes[s.len]? = some nd := by
  dsimp only [ROBPState.len, ROBPState.push]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Append a sink node `c ∈ cnf` to `s`, returning the extended state and new node index `s.len`. -/
def ROBPState.addSink {N : Nat} {cnf : CNF N} (s : ROBPState cnf) (c : Clause N) (hc : c ∈ cnf) :
    ROBPState cnf :=
  s.push (.sink c) (by dsimp only [robpNodeValid]; exact decide_eq_true hc)

/-- `addSink` extends `s`. -/
theorem ROBPState.addSink_extends {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (c : Clause N) (hc : c ∈ cnf) :
    s.Extends (s.addSink c hc) :=
  s.push_extends _ _

/-- `addSink` increases length by `1`. -/
theorem ROBPState.addSink_len {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (c : Clause N) (hc : c ∈ cnf) :
    (s.addSink c hc).len = s.len + 1 :=
  s.push_len _ _

/-- Queried variables at a newly added sink are `[]`. -/
theorem ROBPState.addSink_queried {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (c : Clause N) (hc : c ∈ cnf) :
    robpQueriedAt (s.addSink c hc).nodes s.len = [] :=
  (robpNodesValid_at (s.addSink c hc).valid (s.push_getElem?_self _ _)).2

/-- Evaluating at a newly added sink returns `c`. -/
theorem ROBPState.addSink_eval {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (c : Clause N) (hc : c ∈ cnf) (a : Assignment N) :
    robpEvalAt (s.addSink c hc).nodes a s.len = c :=
  robpEvalAt_sink (s.push_getElem?_self _ _) a

/-- `addSink` preserves `IsHoleOrderedROBP`. -/
theorem ROBPState.addSink_holeOrdered {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    {cnf : CNF (m * n)} (s : ROBPState cnf) (hord : IsHoleOrderedROBP hn σ s.nodes)
    (c : Clause (m * n)) (hc : c ∈ cnf) :
    IsHoleOrderedROBP hn σ (s.addSink c hc).nodes := by
  intro i v iF iT hget w hw
  have hlen : i < (s.addSink c hc).len := (List.getElem?_eq_some_iff.mp hget).1
  rw [s.addSink_len] at hlen
  by_cases hi : i = s.len
  · subst hi
    dsimp only [ROBPState.addSink] at hget
    rw [s.push_getElem?_self] at hget
    cases hget
  · have hilt : i < s.len := by omega
    have hext := s.addSink_extends c hc
    have hget' : s.nodes[i]? = some (.branch v iF iT) := by
      rw [← hext.getElem?_eq hilt]; exact hget
    obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at s.valid hget'
    have hw' : w ∈ robpQueriedAt s.nodes iF ++ robpQueriedAt s.nodes iT := by
      rw [← hext.queried_eq (Nat.lt_trans hiF hilt),
        ← hext.queried_eq (Nat.lt_trans hiT hilt)]
      exact hw
    exact hord i v iF iT hget' w hw'

/-- Append a read-once branch node `branch v iF iT` to `s`. -/
def ROBPState.addBranch {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (v : Fin N) (iF iT : Nat) (hF : iF < s.len) (hT : iT < s.len)
    (hnF : v ∉ robpQueriedAt s.nodes iF) (hnT : v ∉ robpQueriedAt s.nodes iT) :
    ROBPState cnf :=
  s.push (.branch v iF iT) (by
    dsimp only [robpNodeValid]
    have hplen : (robpQueriedRun [] s.nodes).length = s.len := by
      rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]; rfl
    rw [hplen]
    have h1 : decide (iF < s.len) = true := decide_eq_true hF
    have h2 : decide (iT < s.len) = true := decide_eq_true hT
    have h3 : memBool v ((robpQueriedRun [] s.nodes).getD iF []) = false :=
      memBool_false_of_not_mem hnF
    have h4 : memBool v ((robpQueriedRun [] s.nodes).getD iT []) = false :=
      memBool_false_of_not_mem hnT
    simp only [h1, h2, h3, h4, Bool.not_false, Bool.and_true])

/-- `addBranch` extends `s`. -/
theorem ROBPState.addBranch_extends {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (v : Fin N) (iF iT : Nat) (hF : iF < s.len) (hT : iT < s.len)
    (hnF : v ∉ robpQueriedAt s.nodes iF) (hnT : v ∉ robpQueriedAt s.nodes iT) :
    s.Extends (s.addBranch v iF iT hF hT hnF hnT) :=
  s.push_extends _ _

/-- `addBranch` increases length by `1`. -/
theorem ROBPState.addBranch_len {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (v : Fin N) (iF iT : Nat) (hF : iF < s.len) (hT : iT < s.len)
    (hnF : v ∉ robpQueriedAt s.nodes iF) (hnT : v ∉ robpQueriedAt s.nodes iT) :
    (s.addBranch v iF iT hF hT hnF hnT).len = s.len + 1 :=
  s.push_len _ _

/-- Queried variables at a newly added branch node. -/
theorem ROBPState.addBranch_queried {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (v : Fin N) (iF iT : Nat) (hF : iF < s.len) (hT : iT < s.len)
    (hnF : v ∉ robpQueriedAt s.nodes iF) (hnT : v ∉ robpQueriedAt s.nodes iT) :
    robpQueriedAt (s.addBranch v iF iT hF hT hnF hnT).nodes s.len =
      v :: (robpQueriedAt s.nodes iF ++ robpQueriedAt s.nodes iT) := by
  have hloc := robpNodesValid_at (s.addBranch v iF iT hF hT hnF hnT).valid
    (s.push_getElem?_self _ _)
  have hext := s.addBranch_extends v iF iT hF hT hnF hnT
  rw [hloc.2.2.2.2, hext.queried_eq hF, hext.queried_eq hT]

/-- Evaluating at a newly added branch node dispatches on `a v`. -/
theorem ROBPState.addBranch_eval {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (v : Fin N) (iF iT : Nat) (hF : iF < s.len) (hT : iT < s.len)
    (hnF : v ∉ robpQueriedAt s.nodes iF) (hnT : v ∉ robpQueriedAt s.nodes iT)
    (a : Assignment N) :
    robpEvalAt (s.addBranch v iF iT hF hT hnF hnT).nodes a s.len =
      if a v then robpEvalAt s.nodes a iT else robpEvalAt s.nodes a iF := by
  have hext := s.addBranch_extends v iF iT hF hT hnF hnT
  rw [robpEvalAt_branch (s.addBranch v iF iT hF hT hnF hnT).valid (s.push_getElem?_self _ _),
    hext.eval_eq a hF, hext.eval_eq a hT]

/-- `addBranch` preserves `IsHoleOrderedROBP` whenever every queried descendant has hole rank
at least `σ (decodeWphpHole hn v)`. -/
theorem ROBPState.addBranch_holeOrdered {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    {cnf : CNF (m * n)} (s : ROBPState cnf) (hord : IsHoleOrderedROBP hn σ s.nodes)
    (v : Fin (m * n)) (iF iT : Nat) (hF : iF < s.len) (hT : iT < s.len)
    (hnF : v ∉ robpQueriedAt s.nodes iF) (hnT : v ∉ robpQueriedAt s.nodes iT)
    (hnew : ∀ w ∈ robpQueriedAt s.nodes iF ++ robpQueriedAt s.nodes iT,
      σ (decodeWphpHole hn v) ≤ σ (decodeWphpHole hn w)) :
    IsHoleOrderedROBP hn σ (s.addBranch v iF iT hF hT hnF hnT).nodes := by
  intro i v' iF' iT' hget w hw
  have hlen : i < (s.addBranch v iF iT hF hT hnF hnT).len :=
    (List.getElem?_eq_some_iff.mp hget).1
  rw [s.addBranch_len] at hlen
  have hext := s.addBranch_extends v iF iT hF hT hnF hnT
  by_cases hi : i = s.len
  · subst hi
    dsimp only [ROBPState.addBranch] at hget
    rw [s.push_getElem?_self] at hget
    injection hget with hnd
    injection hnd with hv' hiF' hiT'
    subst hv'; subst hiF'; subst hiT'
    have hw' : w ∈ robpQueriedAt s.nodes iF ++ robpQueriedAt s.nodes iT := by
      rw [← hext.queried_eq hF, ← hext.queried_eq hT]; exact hw
    exact hnew w hw'
  · have hilt : i < s.len := by omega
    have hget' : s.nodes[i]? = some (.branch v' iF' iT') := by
      rw [← hext.getElem?_eq hilt]; exact hget
    obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at s.valid hget'
    have hw' : w ∈ robpQueriedAt s.nodes iF' ++ robpQueriedAt s.nodes iT' := by
      rw [← hext.queried_eq (Nat.lt_trans hiF hilt),
        ← hext.queried_eq (Nat.lt_trans hiT hilt)]
      exact hw
    exact hord i v' iF' iT' hget' w hw'

/-- Convert a valid `ROBPState cnf` whose last node (or a selected root node `r < s.len`) falsifies
an axiom on every total assignment into a `SearchROBP cnf` of size `≤ r + 1 ≤ s.len`. -/
def ROBPState.toSearchROBP {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (r : Nat) (hr : r < s.len)
    (hcorr : ∀ a : Assignment N, Clause.eval (robpEvalAt s.nodes a r) a = false) :
    SearchROBP cnf where
  nodes := s.nodes.take (r + 1)
  valid := robpNodesValid_take s.valid (r + 1)
  nonempty := by
    intro h
    have hl := congrArg List.length h
    rw [List.length_take, List.length_nil] at hl
    have : r + 1 ≤ s.nodes.length := hr
    omega
  correct := fun a => by
    have hlen : (s.nodes.take (r + 1)).length = r + 1 := by
      rw [List.length_take]; exact Nat.min_eq_left hr
    rw [hlen, Nat.add_sub_cancel]
    rw [robpEvalAt_take s.valid a (r + 1) r (Nat.lt_succ_self r) hr]
    exact hcorr a

/-- Size of `s.toSearchROBP r hr hcorr` is `r + 1 ≤ s.len`. -/
theorem ROBPState.toSearchROBP_size {N : Nat} {cnf : CNF N} (s : ROBPState cnf)
    (r : Nat) (hr : r < s.len)
    (hcorr : ∀ a : Assignment N, Clause.eval (robpEvalAt s.nodes a r) a = false) :
    (s.toSearchROBP r hr hcorr).size = r + 1 ∧ (s.toSearchROBP r hr hcorr).size ≤ s.len := by
  have h : (s.toSearchROBP r hr hcorr).size = r + 1 := by
    dsimp only [ROBPState.toSearchROBP, SearchROBP.size]
    rw [List.length_take]
    exact Nat.min_eq_left hr
  exact ⟨h, by omega⟩

/-- Taking a prefix preserves `IsHoleOrderedROBP`. -/
theorem isHoleOrderedROBP_take {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    {cnf : CNF (m * n)} {nodes : List (ROBPNode (m * n))}
    (hv : robpNodesValid cnf [] nodes = true)
    (hord : IsHoleOrderedROBP hn σ nodes) (len : Nat) :
    IsHoleOrderedROBP hn σ (nodes.take len) := by
  intro i v iF iT hget w hw
  have hi : i < (nodes.take len).length := (List.getElem?_eq_some_iff.mp hget).1
  rw [List.length_take] at hi
  have hilt : i < len := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hin : i < nodes.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hget' : nodes[i]? = some (.branch v iF iT) := by
    rw [List.getElem?_take_of_lt hilt] at hget; exact hget
  obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at hv hget'
  have hq : ∀ j, j < len → j < nodes.length →
      robpQueriedAt (nodes.take len) j = robpQueriedAt nodes j := by
    intro j hj1 hj2
    have hsp : nodes = nodes.take len ++ nodes.drop len := (List.take_append_drop len nodes).symm
    dsimp only [robpQueriedAt]
    conv_rhs => rw [hsp, robpQueriedRun_append]
    symm
    refine robpQueriedRun_getD_prefix _ _ j ?_
    rw [robpQueriedRun_length, List.length_nil, Nat.zero_add, List.length_take]
    exact Nat.lt_min.mpr ⟨hj1, hj2⟩
  rw [hq iF (Nat.lt_trans hiF hilt) (Nat.lt_trans hiF hin),
    hq iT (Nat.lt_trans hiT hilt) (Nat.lt_trans hiT hin)] at hw
  exact hord i v iF iT hget' w hw

/-! ## Section 3: Hole-Ordered Buss–Pitassi `SearchROBP` & `RegularResProof` Construction -/

/-- Query-domain invariant on a node `idx`: every variable queried in `robpQueriedAt nodes idx`
either has hole index `> h` or has hole index `= h` and pigeon index in `P`. -/
def QueriesIn {m n : Nat} (hn : 0 < n) (nodes : List (ROBPNode (m * n))) (idx : Nat)
    (h : Nat) (P : List (Fin m)) : Prop :=
  ∀ w ∈ robpQueriedAt nodes idx,
    h < (decodeWphpHole hn w).val ∨
    ((decodeWphpHole hn w).val = h ∧ decodeWphpPigeon hn w ∈ P)

/-- Strictly-greater hole domain: every variable queried at `idx` has hole index `≥ hMin`. -/
def QueriesGeHole {m n : Nat} (hn : 0 < n) (nodes : List (ROBPNode (m * n)))
    (idx hMin : Nat) : Prop :=
  ∀ w ∈ robpQueriedAt nodes idx, hMin ≤ (decodeWphpHole hn w).val

/-- A `QueriesGeHole (h + 1)` node satisfies `QueriesIn h []`. -/
theorem queriesIn_of_ge_succ {m n : Nat} {hn : 0 < n} {nodes : List (ROBPNode (m * n))}
    {idx h : Nat} (hq : QueriesGeHole hn nodes idx (h + 1)) :
    QueriesIn hn nodes idx h [] := fun w hw => Or.inl (hq w hw)

/-- `QueriesIn` weakens monotonically in the allowed pigeon list `P`. -/
theorem QueriesIn.mono {m n : Nat} {hn : 0 < n} {nodes : List (ROBPNode (m * n))}
    {idx h : Nat} {P Q : List (Fin m)} (hq : QueriesIn hn nodes idx h P)
    (hPQ : ∀ p ∈ P, p ∈ Q) : QueriesIn hn nodes idx h Q := by
  intro w hw
  rcases hq w hw with hgt | ⟨heq, hp⟩
  · exact Or.inl hgt
  · exact Or.inr ⟨heq, hPQ _ hp⟩

/-- `QueriesIn` is preserved by `ROBPState.Extends`. -/
theorem QueriesIn.of_extends {m n : Nat} {hn : 0 < n} {s₁ s₂ : ROBPState (wphpCNF m n)}
    (hext : s₁.Extends s₂) {idx h : Nat} {P : List (Fin m)}
    (hidx : idx < s₁.len) (hq : QueriesIn hn s₁.nodes idx h P) :
    QueriesIn hn s₂.nodes idx h P := by
  intro w hw
  rw [hext.queried_eq hidx] at hw
  exact hq w hw

/-- `QueriesGeHole` is preserved by `ROBPState.Extends`. -/
theorem QueriesGeHole.of_extends {m n : Nat} {hn : 0 < n} {s₁ s₂ : ROBPState (wphpCNF m n)}
    (hext : s₁.Extends s₂) {idx hMin : Nat}
    (hidx : idx < s₁.len) (hq : QueriesGeHole hn s₁.nodes idx hMin) :
    QueriesGeHole hn s₂.nodes idx hMin := by
  intro w hw
  rw [hext.queried_eq hidx] at hw
  exact hq w hw

/-- Every `QueriesIn hn nodes idx h P` node satisfies `QueriesGeHole hn nodes idx h`. -/
theorem QueriesIn.to_ge {m n : Nat} {hn : 0 < n} {nodes : List (ROBPNode (m * n))}
    {idx h : Nat} {P : List (Fin m)} (hq : QueriesIn hn nodes idx h P) :
    QueriesGeHole hn nodes idx h := by
  intro w hw
  rcases hq w hw with hgt | ⟨heq, _⟩
  · omega
  · omega

/-- If `p ∉ P`, then `wphpVar m n p j` (for `j.val = h`) is not queried by a `QueriesIn h P` node. -/
theorem QueriesIn.not_mem_var {m n : Nat} {hn : 0 < n} {nodes : List (ROBPNode (m * n))}
    {idx : Nat} {P : List (Fin m)} {p : Fin m} {j : Fin n}
    (hq : QueriesIn hn nodes idx j.val P) (hp : p ∉ P) :
    wphpVar m n p j ∉ robpQueriedAt nodes idx := by
  intro hmem
  rcases hq _ hmem with hgt | ⟨_, hpin⟩
  · rw [decodeWphpHole_wphpVar] at hgt; omega
  · rw [decodeWphpPigeon_wphpVar] at hpin; exact hp hpin

/-- **After-hit collision scanner (`buildAfterHitChain`):**
Given a first-hit pigeon `i₁` on hole `j`, a list `ps` of strictly larger pigeons (`i₁ < p`), and
a fallback node `nextIdx` querying only holes `> j`, scans `ps` right-to-left: if any `p ∈ ps`
also satisfies `a (i₁, j) = true ∧ a (p, j) = true`, it outputs the falsified injectivity clause
`¬p_{i₁, j} ∨ ¬p_{p, j}`; if all `p ∈ ps` have `a (p, j) = false`, it jumps to `nextIdx`.
Adds exactly `2 * ps.length` nodes and preserves hole-ordering. -/
theorem buildAfterHitChain {m n : Nat} (hn : 0 < n) (i₁ : Fin m) (j : Fin n)
    (ps : List (Fin m)) (hnd : ps.Nodup) (hlt : ∀ p ∈ ps, i₁.val < p.val)
    (s : ROBPState (wphpCNF m n)) (hord : IsStdHoleOrderedROBP hn s.nodes)
    (nextIdx : Nat) (hnext : nextIdx < s.len)
    (hqNext : QueriesGeHole hn s.nodes nextIdx (j.val + 1)) :
    ∃ (s' : ROBPState (wphpCNF m n)) (idx : Nat),
      s.Extends s' ∧
      IsStdHoleOrderedROBP hn s'.nodes ∧
      s'.len = s.len + 2 * ps.length ∧
      idx < s'.len ∧
      QueriesIn hn s'.nodes idx j.val ps ∧
      ∀ a : Assignment (m * n),
        (a (wphpVar m n i₁ j) = true → (∃ p ∈ ps, a (wphpVar m n p j) = true) →
          Clause.eval (robpEvalAt s'.nodes a idx) a = false) ∧
        ((∀ p ∈ ps, a (wphpVar m n p j) = false) →
          robpEvalAt s'.nodes a idx = robpEvalAt s.nodes a nextIdx) := by
  induction ps with
  | nil =>
      refine ⟨s, nextIdx, ROBPState.Extends.refl s, hord, by simp, hnext,
        queriesIn_of_ge_succ hqNext, fun a => ⟨fun _ ⟨_, hp, _⟩ => (nomatch hp), fun _ => rfl⟩⟩
  | cons p rest ih =>
      obtain ⟨hpRest, hndRest⟩ := List.nodup_cons.mp hnd
      have hltRest : ∀ q ∈ rest, i₁.val < q.val :=
        fun q hq => hlt q (List.mem_cons_of_mem p hq)
      obtain ⟨s₁, restIdx, hext₁, hord₁, hlen₁, hrestLt, hqRest, hevalRest⟩ :=
        ih hndRest hltRest
      have hpi₁ : i₁.val < p.val := hlt p List.mem_cons_self
      have hmemInj : wphpInjectivityClause m n i₁ p j ∈ wphpCNF m n :=
        wphpInjectivityClause_mem (j := j) hpi₁
      let s₂ := s₁.addSink (wphpInjectivityClause m n i₁ p j) hmemInj
      let sinkIdx := s₁.len
      have hext₂ : s₁.Extends s₂ := s₁.addSink_extends _ _
      have hord₂ : IsStdHoleOrderedROBP hn s₂.nodes :=
        s₁.addSink_holeOrdered hn (fun x => x.val) hord₁ _ _
      have hrestLt₂ : restIdx < s₂.len := by rw [s₁.addSink_len]; omega
      have hsinkLt₂ : sinkIdx < s₂.len := by rw [s₁.addSink_len]; omega
      have hqRest₂ : QueriesIn hn s₂.nodes restIdx j.val rest :=
        hqRest.of_extends hext₂ hrestLt
      have hninF : wphpVar m n p j ∉ robpQueriedAt s₂.nodes restIdx :=
        hqRest₂.not_mem_var hpRest
      have hninT : wphpVar m n p j ∉ robpQueriedAt s₂.nodes sinkIdx := by
        rw [s₁.addSink_queried]; exact List.not_mem_nil
      let s₃ := s₂.addBranch (wphpVar m n p j) restIdx sinkIdx hrestLt₂ hsinkLt₂ hninF hninT
      let branchIdx := s₂.len
      have hext₃ : s₂.Extends s₃ := s₂.addBranch_extends _ _ _ _ _ _ _
      have hord₃ : IsStdHoleOrderedROBP hn s₃.nodes := by
        refine s₂.addBranch_holeOrdered hn (fun x => x.val) hord₂ _ _ _ _ _ _ _ ?_
        intro w hw
        rw [decodeWphpHole_wphpVar]
        rcases List.mem_append.mp hw with hwF | hwT
        · exact hqRest₂.to_ge w hwF
        · rw [s₁.addSink_queried] at hwT; exact nomatch hwT
      refine ⟨s₃, branchIdx, (hext₁.trans hext₂).trans hext₃, hord₃, ?_, ?_, ?_, ?_⟩
      · change s₃.len = s.len + 2 * (rest.length + 1)
        rw [s₂.addBranch_len, s₁.addSink_len, hlen₁]; ring
      · rw [s₂.addBranch_len]; omega
      · intro w hw
        rw [s₂.addBranch_queried] at hw
        rcases List.mem_cons.mp hw with rfl | hlr
        · exact Or.inr ⟨by rw [decodeWphpHole_wphpVar], by
            rw [decodeWphpPigeon_wphpVar]; exact List.mem_cons_self⟩
        · rcases List.mem_append.mp hlr with hwF | hwT
          · exact (hqRest₂.mono fun q hq => List.mem_cons_of_mem p hq) w hwF
          · rw [s₁.addSink_queried] at hwT; exact nomatch hwT
      · intro a
        have hev : robpEvalAt s₃.nodes a branchIdx =
            if a (wphpVar m n p j) then wphpInjectivityClause m n i₁ p j
            else robpEvalAt s₁.nodes a restIdx := by
          rw [s₂.addBranch_eval, s₁.addSink_eval, hext₂.eval_eq a hrestLt]
        constructor
        · intro hi₁ ⟨q, hq, haq⟩
          rw [hev]
          cases hap : a (wphpVar m n p j) with
          | true =>
              simp only [↓reduceIte]
              dsimp only [wphpInjectivityClause, weakPhpInjectivityClause, wphpVar] at hi₁ hap ⊢
              simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, hi₁, hap]
              rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases List.mem_cons.mp hq with rfl | hqr
              · rw [hap] at haq; cases haq
              · exact (hevalRest a).1 hi₁ ⟨q, hqr, haq⟩
        · intro hall
          have hap : a (wphpVar m n p j) = false := hall p List.mem_cons_self
          rw [hev, hap]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hevalRest a).2 fun q hq => hall q (List.mem_cons_of_mem p hq)

/-- **Within-child scanner (`buildChildScanChain`):**
Scans a single child's pigeon list `ps` on hole `j` when no hit has occurred yet.
If some `p ∈ ps` has `a (p, j) = true`, it dispatches to `buildAfterHitChain` over `tailPigeons`
with fallback `onHitNode`; if all `p ∈ ps` have `a (p, j) = false`, it continues to `restEntry`.
Adds `ps.length * (2 * tailPigeons.length + 1)` nodes. -/
theorem buildChildScanChain {m n : Nat} (hn : 0 < n) (j : Fin n)
    (ps tailPigeons : List (Fin m))
    (hndP : ps.Nodup) (hndTail : tailPigeons.Nodup)
    (hltPT : ∀ p ∈ ps, ∀ q ∈ tailPigeons, p.val < q.val)
    (s : ROBPState (wphpCNF m n)) (hord : IsStdHoleOrderedROBP hn s.nodes)
    (restEntry onHitNode : Nat)
    (hrestLt : restEntry < s.len) (hhitLt : onHitNode < s.len)
    (hqRest : QueriesIn hn s.nodes restEntry j.val tailPigeons)
    (hqHit : QueriesGeHole hn s.nodes onHitNode (j.val + 1)) :
    ∃ (s' : ROBPState (wphpCNF m n)) (idx : Nat),
      s.Extends s' ∧
      IsStdHoleOrderedROBP hn s'.nodes ∧
      s'.len = s.len + ps.length * (2 * tailPigeons.length + 1) ∧
      idx < s'.len ∧
      QueriesIn hn s'.nodes idx j.val (ps ++ tailPigeons) ∧
      ∀ a : Assignment (m * n),
        ((∃ p ∈ ps, a (wphpVar m n p j) = true) →
          Clause.eval (robpEvalAt s'.nodes a idx) a = false ∨
          ((∀ q ∈ tailPigeons, a (wphpVar m n q j) = false) ∧
            robpEvalAt s'.nodes a idx = robpEvalAt s.nodes a onHitNode)) ∧
        ((∀ p ∈ ps, a (wphpVar m n p j) = false) →
          robpEvalAt s'.nodes a idx = robpEvalAt s.nodes a restEntry) := by
  induction ps with
  | nil =>
      refine ⟨s, restEntry, ROBPState.Extends.refl s, hord, by simp, hrestLt,
        by simpa using hqRest, fun a => ⟨fun ⟨_, hp, _⟩ => (nomatch hp), fun _ => rfl⟩⟩
  | cons p psRest ih =>
      obtain ⟨hpRest, hndRest⟩ := List.nodup_cons.mp hndP
      have hltRest : ∀ r ∈ psRest, ∀ q ∈ tailPigeons, r.val < q.val :=
        fun r hr q hq => hltPT r (List.mem_cons_of_mem p hr) q hq
      obtain ⟨s₁, nextNoHit, hext₁, hord₁, hlen₁, hnextLt₁, hqNext₁, hevalNext⟩ :=
        ih hndRest hltRest
      have hhitLt₁ : onHitNode < s₁.len := Nat.lt_of_lt_of_le hhitLt hext₁.1
      have hqHit₁ : QueriesGeHole hn s₁.nodes onHitNode (j.val + 1) :=
        hqHit.of_extends hext₁ hhitLt
      obtain ⟨s₂, afterHit, hext₂, hord₂, hlen₂, hafterLt₂, hqAfter₂, hevalAfter⟩ :=
        buildAfterHitChain hn p j tailPigeons hndTail
          (fun q hq => hltPT p List.mem_cons_self q hq)
          s₁ hord₁ onHitNode hhitLt₁ hqHit₁
      have hnextLt₂ : nextNoHit < s₂.len := Nat.lt_of_lt_of_le hnextLt₁ hext₂.1
      have hqNext₂ : QueriesIn hn s₂.nodes nextNoHit j.val (psRest ++ tailPigeons) :=
        hqNext₁.of_extends hext₂ hnextLt₁
      have hpNotTail : p ∉ tailPigeons := fun hmem =>
        Nat.lt_irrefl p.val (hltPT p List.mem_cons_self p hmem)
      have hpNotBoth : p ∉ psRest ++ tailPigeons := by
        intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hpRest h1
        · exact hpNotTail h2
      have hninF : wphpVar m n p j ∉ robpQueriedAt s₂.nodes nextNoHit :=
        hqNext₂.not_mem_var hpNotBoth
      have hninT : wphpVar m n p j ∉ robpQueriedAt s₂.nodes afterHit :=
        hqAfter₂.not_mem_var hpNotTail
      let s₃ := s₂.addBranch (wphpVar m n p j) nextNoHit afterHit hnextLt₂ hafterLt₂ hninF hninT
      let branchIdx := s₂.len
      have hext₃ : s₂.Extends s₃ := s₂.addBranch_extends _ _ _ _ _ _ _
      have hord₃ : IsStdHoleOrderedROBP hn s₃.nodes := by
        refine s₂.addBranch_holeOrdered hn (fun x => x.val) hord₂ _ _ _ _ _ _ _ ?_
        intro w hw
        rw [decodeWphpHole_wphpVar]
        rcases List.mem_append.mp hw with hwF | hwT
        · exact hqNext₂.to_ge w hwF
        · exact hqAfter₂.to_ge w hwT
      refine ⟨s₃, branchIdx, (hext₁.trans hext₂).trans hext₃, hord₃, ?_, ?_, ?_, ?_⟩
      · change s₃.len = s.len + (psRest.length + 1) * (2 * tailPigeons.length + 1)
        rw [s₂.addBranch_len, hlen₂, hlen₁]; ring
      · rw [s₂.addBranch_len]; omega
      · intro w hw
        rw [s₂.addBranch_queried] at hw
        rcases List.mem_cons.mp hw with rfl | hlr
        · exact Or.inr ⟨by rw [decodeWphpHole_wphpVar], by
            rw [decodeWphpPigeon_wphpVar]; exact List.mem_cons_self⟩
        · rcases List.mem_append.mp hlr with hwF | hwT
          · exact (hqNext₂.mono fun q hq => List.mem_cons_of_mem p hq) w hwF
          · exact (hqAfter₂.mono fun q hq =>
              List.mem_cons_of_mem p (List.mem_append_right psRest hq)) w hwT
      · intro a
        have hev : robpEvalAt s₃.nodes a branchIdx =
            if a (wphpVar m n p j) then robpEvalAt s₂.nodes a afterHit
            else robpEvalAt s₁.nodes a nextNoHit := by
          rw [s₂.addBranch_eval, hext₂.eval_eq a hnextLt₁]
        constructor
        · intro ⟨r, hr, har⟩
          rw [hev]
          cases hap : a (wphpVar m n p j) with
          | true =>
              simp only [↓reduceIte]
              by_cases htail : ∃ q ∈ tailPigeons, a (wphpVar m n q j) = true
              · exact Or.inl ((hevalAfter a).1 hap htail)
              · refine Or.inr ⟨?_, ?_⟩
                · intro q hq
                  cases haq : a (wphpVar m n q j) with
                  | false => rfl
                  | true => exact False.elim (htail ⟨q, hq, haq⟩)
                · have hfa : ∀ q ∈ tailPigeons, a (wphpVar m n q j) = false := by
                    intro q hq
                    cases haq : a (wphpVar m n q j) with
                    | false => rfl
                    | true => exact False.elim (htail ⟨q, hq, haq⟩)
                  rw [(hevalAfter a).2 hfa, hext₁.eval_eq a hhitLt]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases List.mem_cons.mp hr with rfl | hrr
              · rw [hap] at har; cases har
              · exact (hevalNext a).1 ⟨r, hrr, har⟩
        · intro hall
          have hap : a (wphpVar m n p j) = false := hall p List.mem_cons_self
          rw [hev, hap]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hevalNext a).2 fun q hq => hall q (List.mem_cons_of_mem p hq)

/-- Strictly ordered child-block list invariant: every child's pigeon list is duplicate-free,
child IDs are distinct, and every pigeon in an earlier child is strictly smaller than every pigeon
in a later child. -/
def ChildrenOrdered {m : Nat} : List (Nat × List (Fin m)) → Prop
  | [] => True
  | (c, ps) :: rest =>
      ps.Nodup ∧
      (∀ e ∈ rest, c ≠ e.1) ∧
      (∀ p ∈ ps, ∀ q ∈ rest.flatMap Prod.snd, p.val < q.val) ∧
      ChildrenOrdered rest

/-- The flattened pigeon list of a `ChildrenOrdered` list is duplicate-free. -/
theorem ChildrenOrdered.flatten_nodup {m : Nat} :
    ∀ {cs : List (Nat × List (Fin m))}, ChildrenOrdered cs → (cs.flatMap Prod.snd).Nodup
  | [], _ => List.nodup_nil
  | (_, ps) :: rest, ⟨hnd, _, hlt, hrest⟩ => by
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hnd, hrest.flatten_nodup, fun a ha b hb heq => ?_⟩
      subst heq
      exact Nat.lt_irrefl a.val (hlt a ha a hb)

/-- **Multi-child hole scanner (`buildHoleScanChain`):**
Scans a `ChildrenOrdered` list `cs` of surviving `(childId, pigeons)` blocks on hole `j`, jumping
to `onHit c` if child `c` is the unique hit (all other children in `cs` have `0` on hole `j`),
jumping to `onMiss` if all children in `cs` have `0` on hole `j`, or hitting a falsified
injectivity sink if two children collide on hole `j`.
Adds at most `3 * (cs.flatMap Prod.snd).length ^ 2` nodes. -/
theorem buildHoleScanChain {m n : Nat} (hn : 0 < n) (j : Fin n)
    (cs : List (Nat × List (Fin m))) (hordC : ChildrenOrdered cs)
    (s : ROBPState (wphpCNF m n)) (hord : IsStdHoleOrderedROBP hn s.nodes)
    (onMiss : Nat) (onHit : Nat → Nat)
    (hmissLt : onMiss < s.len) (hhitLt : ∀ e ∈ cs, onHit e.1 < s.len)
    (hqMiss : QueriesGeHole hn s.nodes onMiss (j.val + 1))
    (hqHit : ∀ e ∈ cs, QueriesGeHole hn s.nodes (onHit e.1) (j.val + 1)) :
    ∃ (s' : ROBPState (wphpCNF m n)) (idx : Nat),
      s.Extends s' ∧
      IsStdHoleOrderedROBP hn s'.nodes ∧
      s'.len ≤ s.len + 3 * (cs.flatMap Prod.snd).length ^ 2 ∧
      idx < s'.len ∧
      QueriesIn hn s'.nodes idx j.val (cs.flatMap Prod.snd) ∧
      ∀ a : Assignment (m * n),
        Clause.eval (robpEvalAt s'.nodes a idx) a = false ∨
        ((∀ e ∈ cs, ∀ p ∈ e.2, a (wphpVar m n p j) = false) ∧
          robpEvalAt s'.nodes a idx = robpEvalAt s.nodes a onMiss) ∨
        (∃ e ∈ cs,
          (∀ e' ∈ cs, e'.1 ≠ e.1 → ∀ p ∈ e'.2, a (wphpVar m n p j) = false) ∧
          robpEvalAt s'.nodes a idx = robpEvalAt s.nodes a (onHit e.1)) := by
  induction cs with
  | nil =>
      refine ⟨s, onMiss, ROBPState.Extends.refl s, hord, by simp, hmissLt,
        queriesIn_of_ge_succ hqMiss, fun _ => Or.inr (Or.inl ⟨fun _ h => (nomatch h), rfl⟩)⟩
  | cons hd rest ih =>
      rcases hd with ⟨c, ps⟩
      obtain ⟨hndP, hcRest, hltPT, hordRest⟩ := hordC
      obtain ⟨s₁, restEntry, hext₁, hord₁, hlen₁, hrestLt₁, hqRest₁, hevalRest⟩ :=
        ih hordRest
          (fun e he => hhitLt e (List.mem_cons_of_mem _ he))
          (fun e he => hqHit e (List.mem_cons_of_mem _ he))
      have hhitCLt : onHit c < s₁.len :=
        Nat.lt_of_lt_of_le (hhitLt (c, ps) List.mem_cons_self) hext₁.1
      have hqHitC : QueriesGeHole hn s₁.nodes (onHit c) (j.val + 1) :=
        (hqHit (c, ps) List.mem_cons_self).of_extends hext₁ (hhitLt (c, ps) List.mem_cons_self)
      let tailP := rest.flatMap Prod.snd
      obtain ⟨s₂, idx, hext₂, hord₂, hlen₂, hidxLt₂, hqIdx₂, hevalChild⟩ :=
        buildChildScanChain hn j ps tailP hndP hordRest.flatten_nodup hltPT
          s₁ hord₁ restEntry (onHit c) hrestLt₁ hhitCLt hqRest₁ hqHitC
      refine ⟨s₂, idx, hext₁.trans hext₂, hord₂, ?_, hidxLt₂,
        by simpa [List.flatMap_cons, tailP] using hqIdx₂, ?_⟩
      · have htot : ((c, ps) :: rest).flatMap Prod.snd = ps ++ tailP := rfl
        rw [htot, List.length_append]
        have hlen₁' : s₁.len ≤ s.len + 3 * tailP.length ^ 2 := hlen₁
        have hsq : ps.length * (2 * tailP.length + 1) + 3 * tailP.length ^ 2 ≤
            3 * (ps.length + tailP.length) ^ 2 := by
          have hp1 : ps.length ≤ ps.length * ps.length := Nat.le_mul_self ps.length
          nlinarith
        omega
      · intro a
        by_cases hhit : ∃ p ∈ ps, a (wphpVar m n p j) = true
        · rcases (hevalChild a).1 hhit with hfals | ⟨htailFalse, hevHit⟩
          · exact Or.inl hfals
          · refine Or.inr (Or.inr ⟨(c, ps), List.mem_cons_self, ?_, ?_⟩)
            · intro e' he' hne p hp
              rcases List.mem_cons.mp he' with rfl | he'r
              · exact False.elim (hne rfl)
              · exact htailFalse p (List.mem_flatMap.mpr ⟨e', he'r, hp⟩)
            · rw [hevHit, hext₁.eval_eq a (hhitLt (c, ps) List.mem_cons_self)]
        · have hallP : ∀ p ∈ ps, a (wphpVar m n p j) = false := by
            intro p hp
            cases hap : a (wphpVar m n p j) with
            | false => rfl
            | true => exact False.elim (hhit ⟨p, hp, hap⟩)
          have hevR : robpEvalAt s₂.nodes a idx = robpEvalAt s₁.nodes a restEntry :=
            (hevalChild a).2 hallP
          rw [hevR]
          rcases hevalRest a with hfals | ⟨hrestFalse, hevMiss⟩ | ⟨e, heR, hrestOther, hevHit⟩
          · exact Or.inl hfals
          · refine Or.inr (Or.inl ⟨?_, hevMiss⟩)
            intro e he p hp
            rcases List.mem_cons.mp he with rfl | her
            · exact hallP p hp
            · exact hrestFalse e her p hp
          · refine Or.inr (Or.inr ⟨e, List.mem_cons_of_mem _ heR, ?_, hevHit⟩)
            intro e' he' hne p hp
            rcases List.mem_cons.mp he' with rfl | he'r
            · exact hallP p hp
            · exact hrestOther e' he'r hne p hp

/-- Number of bits `< k + 1` set in bitmask `mask`. -/
def maskPopcount (k mask : Nat) : Nat :=
  ((List.range (k + 1)).filter fun c => mask.testBit c).length

/-- If `maskPopcount k mask ≤ k`, then some index `c < k + 1` has `mask.testBit c = false`. -/
theorem exists_unset_bit_of_popcount_le {k mask : Nat} (h : maskPopcount k mask ≤ k) :
    ∃ c < k + 1, mask.testBit c = false := by
  by_contra hall
  have hfilt : (List.range (k + 1)).filter (fun c => mask.testBit c) = List.range (k + 1) := by
    apply List.filter_eq_self.mpr
    intro c hc
    have hlt := List.mem_range.mp hc
    cases hb : mask.testBit c with
    | true => rfl
    | false => exact False.elim (hall ⟨c, hlt, hb⟩)
  dsimp only [maskPopcount] at h
  rw [hfilt, List.length_range] at h
  omega

/-- Setting an unset bit `c < k + 1` in `mask < 2 ^ (k + 1)` keeps it `< 2 ^ (k + 1)` and increases
`maskPopcount k` by `1`. -/
theorem mask_setBit_spec {k mask c : Nat} (hm : mask < 2 ^ (k + 1)) (hc : c < k + 1)
    (hunset : mask.testBit c = false) :
    (mask ||| (1 <<< c)) < 2 ^ (k + 1) ∧
    (∀ d, (mask ||| (1 <<< c)).testBit d = (mask.testBit d || decide (d = c))) ∧
    maskPopcount k (mask ||| (1 <<< c)) = maskPopcount k mask + 1 := by
  have hbit : ∀ d, (mask ||| (1 <<< c)).testBit d = (mask.testBit d || decide (d = c)) := by
    intro d
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hdc : d = c
    · subst hdc; simp
    · by_cases hge : c ≤ d
      · have h0 : Nat.testBit 1 (d - c) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hdc, hge, h0]
      · simp [hdc, hge]
  have hlt : mask ||| (1 <<< c) < 2 ^ (k + 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro d hd
    rw [hbit d]
    have h1 : mask.testBit d = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by omega) hd))
    have h2 : d ≠ c := by omega
    simp [h1, h2]
  have hpop : maskPopcount k (mask ||| (1 <<< c)) = maskPopcount k mask + 1 := by
    dsimp only [maskPopcount]
    have hsum : ∀ l : List Nat, l.Nodup → c ∈ l →
        (l.filter fun d => (mask ||| (1 <<< c)).testBit d).length =
        (l.filter fun d => mask.testBit d).length + 1 := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons x xs ih =>
          obtain ⟨hx, hndxs⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons, hbit]
          rcases List.mem_cons.mp hmem with rfl | hxs
          · simp only [hunset, decide_true, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
              List.length_cons]
            congr 1
            have heq : xs.filter (fun d => mask.testBit d || decide (d = c)) =
                xs.filter (fun d => mask.testBit d) := by
              apply List.filter_congr
              intro d hd
              have hne : d ≠ c := fun h => hx (h ▸ hd)
              simp [hne]
            rw [heq]
          · have hne : x ≠ c := fun h => hx (h ▸ hxs)
            simp only [hne, decide_false, Bool.or_false]
            have hih := ih hndxs hxs
            simp only [hbit] at hih
            cases htx : mask.testBit x <;> simp [htx, hih]
    exact hsum (List.range (k + 1)) List.nodup_range (List.mem_range.mpr hc)
  exact ⟨hlt, hbit, hpop⟩

/-- Contiguous pigeon list `[base, base + sz)` inside `Fin m`. -/
def contigPigeons (m base sz : Nat) (hbound : base + sz ≤ m) : List (Fin m) :=
  (List.range sz).pmap (fun r hr => ⟨base + r, by omega⟩) (fun r hr => List.mem_range.mp hr)

/-- Length of `contigPigeons m base sz hbound` equals `sz`. -/
theorem contigPigeons_length (m base sz : Nat) (hbound : base + sz ≤ m) :
    (contigPigeons m base sz hbound).length = sz := by
  dsimp only [contigPigeons]; rw [List.length_pmap, List.length_range]

/-- Membership characterization of `contigPigeons m base sz hbound`. -/
theorem mem_contigPigeons {m base sz : Nat} {hbound : base + sz ≤ m} {p : Fin m} :
    p ∈ contigPigeons m base sz hbound ↔ base ≤ p.val ∧ p.val < base + sz := by
  dsimp only [contigPigeons]
  rw [List.mem_pmap]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have := List.mem_range.mp hr
    dsimp only
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p.val - base, List.mem_range.mpr (by omega), ?_⟩
    apply Fin.ext; dsimp only; omega

/-- `contigPigeons` is duplicate-free. -/
theorem contigPigeons_nodup (m base sz : Nat) (hbound : base + sz ≤ m) :
    (contigPigeons m base sz hbound).Nodup := by
  dsimp only [contigPigeons]
  refine List.Nodup.pmap ?_ List.nodup_range
  intro a _ b _ hab
  have hval := congrArg Fin.val hab
  dsimp only at hval
  omega

/-- Surviving `(childId, childPigeons)` list for bitmask `mask` among `k + 1` contiguous children
of size `childSz` starting at `base`. -/
def survivingChildren (m base childSz k mask : Nat)
    (hbound : base + (k + 1) * childSz ≤ m) : List (Nat × List (Fin m)) :=
  ((List.range (k + 1)).filter fun c => !(mask.testBit c)).pmap
    (fun c (hc : base + c * childSz + childSz ≤ m) =>
      (c, contigPigeons m (base + c * childSz) childSz hc))
    (fun c hc => by
      have hlt : c < k + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      have h1 : (c + 1) * childSz ≤ (k + 1) * childSz := Nat.mul_le_mul_right childSz hlt
      rw [Nat.succ_mul] at h1; omega)

/-- `survivingChildren` is `ChildrenOrdered`. -/
theorem survivingChildren_ordered (m base childSz k mask : Nat)
    (hbound : base + (k + 1) * childSz ≤ m) :
    ChildrenOrdered (survivingChildren m base childSz k mask hbound) := by
  have hgen : ∀ l : List Nat, l.Pairwise (· < ·) →
      ∀ (hb : ∀ c ∈ l, base + c * childSz + childSz ≤ m),
        ChildrenOrdered (l.pmap
          (fun c (hc : base + c * childSz + childSz ≤ m) =>
            (c, contigPigeons m (base + c * childSz) childSz hc)) hb) := by
    intro l
    induction l with
    | nil => intro _ _; trivial
    | cons c cs ih =>
        intro hpw hb
        obtain ⟨hclt, hpwcs⟩ := List.pairwise_cons.mp hpw
        refine ⟨contigPigeons_nodup _ _ _ _, ?_, ?_,
          ih hpwcs (fun d hd => hb d (List.mem_cons_of_mem c hd))⟩
        · intro e he
          obtain ⟨d, hd, rfl⟩ := List.mem_pmap.mp he
          exact Nat.ne_of_lt (hclt d hd)
        · intro p hp q hq
          obtain ⟨hpb1, hpb2⟩ := mem_contigPigeons.mp hp
          obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
          obtain ⟨d, hd, rfl⟩ := List.mem_pmap.mp he
          dsimp only at hqe
          obtain ⟨hqb1, _⟩ := mem_contigPigeons.mp hqe
          have hcd : c + 1 ≤ d := hclt d hd
          have hmul : (c + 1) * childSz ≤ d * childSz := Nat.mul_le_mul_right childSz hcd
          rw [Nat.succ_mul] at hmul
          omega
  exact hgen _ (List.pairwise_lt_range.filter _) (fun c hc => by
    have hlt : c < k + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
    have h1 : (c + 1) * childSz ≤ (k + 1) * childSz := Nat.mul_le_mul_right childSz hlt
    rw [Nat.succ_mul] at h1; omega)

/-- Membership in `survivingChildren`. -/
theorem mem_survivingChildren {m base childSz k mask : Nat}
    {hbound : base + (k + 1) * childSz ≤ m} {e : Nat × List (Fin m)} :
    e ∈ survivingChildren m base childSz k mask hbound ↔
      ∃ (hc : e.1 < k + 1), mask.testBit e.1 = false ∧
        e.2 = contigPigeons m (base + e.1 * childSz) childSz (by
          have h1 : (e.1 + 1) * childSz ≤ (k + 1) * childSz := Nat.mul_le_mul_right childSz hc
          rw [Nat.succ_mul] at h1; omega) := by
  dsimp only [survivingChildren]
  rw [List.mem_pmap]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
    have hlt := List.mem_range.mp hc1
    have hf : mask.testBit c = false := by cases hb : mask.testBit c <;> simp [hb] at hc2 ⊢
    exact ⟨hlt, hf, rfl⟩
  · rintro ⟨hlt, hf, h2⟩
    refine ⟨e.1, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hf]⟩, ?_⟩
    rcases e with ⟨c, ps⟩
    exact Prod.ext rfl h2.symm

/-- Total number of pigeons in `survivingChildren` is at most `(k + 1) * childSz`. -/
theorem survivingChildren_flatten_length_le (m base childSz k mask : Nat)
    (hbound : base + (k + 1) * childSz ≤ m) :
    ((survivingChildren m base childSz k mask hbound).flatMap Prod.snd).length ≤
      (k + 1) * childSz := by
  have hgen : ∀ l : List Nat, ∀ (hb : ∀ c ∈ l, base + c * childSz + childSz ≤ m),
      ((l.pmap
        (fun c (hc : base + c * childSz + childSz ≤ m) =>
          (c, contigPigeons m (base + c * childSz) childSz hc)) hb).flatMap Prod.snd).length =
        l.length * childSz := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons c cs ih =>
        intro hb
        simp only [List.pmap, List.flatMap_cons, List.length_append, contigPigeons_length,
          List.length_cons, ih (fun d hd => hb d (List.mem_cons_of_mem c hd))]
        rw [Nat.succ_mul, Nat.add_comm]
  rw [survivingChildren, hgen]
  refine Nat.mul_le_mul_right childSz ?_
  calc ((List.range (k + 1)).filter fun c => !(mask.testBit c)).length
      ≤ (List.range (k + 1)).length := List.length_filter_le _ _
    _ = k + 1 := List.length_range

/-- Sequential loop over a list `xs` threading a `ROBPState`, preserving hole-ordering and adding
at most `cost` nodes per element while populating a table `xs → Nat`. -/
theorem robp_forEach_table {m n : Nat} (hn : 0 < n) {α : Type} [DecidableEq α]
    (xs : List α) (cost : Nat) (P : ROBPState (wphpCNF m n) → α → Nat → Prop)
    (hPmono : ∀ {s₁ s₂ : ROBPState (wphpCNF m n)} {x idx},
      s₁.Extends s₂ → P s₁ x idx → P s₂ x idx)
    (s₀ : ROBPState (wphpCNF m n)) (hord₀ : IsStdHoleOrderedROBP hn s₀.nodes)
    (hstep : ∀ x ∈ xs, ∀ (s : ROBPState (wphpCNF m n)),
      s₀.Extends s → IsStdHoleOrderedROBP hn s.nodes →
      ∃ (s' : ROBPState (wphpCNF m n)) (idx : Nat),
        s.Extends s' ∧ IsStdHoleOrderedROBP hn s'.nodes ∧
        s'.len ≤ s.len + cost ∧ P s' x idx) :
    ∃ (s' : ROBPState (wphpCNF m n)) (tbl : α → Nat),
      s₀.Extends s' ∧ IsStdHoleOrderedROBP hn s'.nodes ∧
      s'.len ≤ s₀.len + xs.length * cost ∧
      ∀ x ∈ xs, P s' x (tbl x) := by
  induction xs with
  | nil =>
      exact ⟨s₀, fun _ => 0, ROBPState.Extends.refl s₀, hord₀, by simp, fun _ h => nomatch h⟩
  | cons x rest ih =>
      obtain ⟨s₁, tbl₁, hext₁, hord₁, hlen₁, hP₁⟩ :=
        ih (fun y hy => hstep y (List.mem_cons_of_mem x hy))
      obtain ⟨s₂, idx, hext₂, hord₂, hlen₂, hPx⟩ :=
        hstep x List.mem_cons_self s₁ hext₁ hord₁
      refine ⟨s₂, fun y => if y = x then idx else tbl₁ y, hext₁.trans hext₂, hord₂, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [Nat.succ_mul]
        omega
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simpa using hPx
        · simp only [hyx, ↓reduceIte]
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact False.elim (hyx rfl)
          · exact hPmono hext₂ (hP₁ y hyr)

/-- **Single tree-node hole-block reducer (`buildHoleBlockNode`):**
Given `k + 1` contiguous children of size `childSz` starting at `base`, each with an already-built
entry node `childEntry c < s.len` querying only holes `≥ hStart + hLen` and falsifying an axiom
whenever all pigeons in child `c` have `0` on all holes `< hStart + hLen`, builds an entry node
`rootIdx` for the merged block `[base, base + (k + 1) * childSz)` querying only holes `≥ hStart`
and falsifying an axiom whenever all pigeons in the merged block have `0` on all holes `< hStart`.
Adds at most `hLen * 2 ^ (k + 1) * (3 * ((k + 1) * childSz) ^ 2)` nodes. -/
theorem buildHoleBlockNode {m n : Nat} (hn : 0 < n) (base childSz k hStart hLen : Nat)
    (hhLen : hLen ≤ k) (hhEnd : hStart + hLen ≤ n)
    (hbound : base + (k + 1) * childSz ≤ m)
    (s₀ : ROBPState (wphpCNF m n)) (hord₀ : IsStdHoleOrderedROBP hn s₀.nodes)
    (childEntry : Nat → Nat)
    (hchildLt : ∀ c < k + 1, childEntry c < s₀.len)
    (hchildQ : ∀ c < k + 1, QueriesGeHole hn s₀.nodes (childEntry c) (hStart + hLen))
    (hchildCorr : ∀ c < k + 1, ∀ a : Assignment (m * n),
      (∀ (p : Fin m), base + c * childSz ≤ p.val → p.val < base + (c + 1) * childSz →
        ∀ (j : Fin n), j.val < hStart + hLen → a (wphpVar m n p j) = false) →
      Clause.eval (robpEvalAt s₀.nodes a (childEntry c)) a = false) :
    ∃ (s' : ROBPState (wphpCNF m n)) (rootIdx : Nat),
      s₀.Extends s' ∧
      IsStdHoleOrderedROBP hn s'.nodes ∧
      s'.len ≤ s₀.len + hLen * (2 ^ (k + 1) * (3 * ((k + 1) * childSz) ^ 2)) ∧
      rootIdx < s'.len ∧
      QueriesGeHole hn s'.nodes rootIdx hStart ∧
      ∀ a : Assignment (m * n),
        (∀ (p : Fin m), base ≤ p.val → p.val < base + (k + 1) * childSz →
          ∀ (j : Fin n), j.val < hStart → a (wphpVar m n p j) = false) →
        Clause.eval (robpEvalAt s'.nodes a rootIdx) a = false := by
  have hmain : ∀ r, r ≤ hLen →
      ∃ (s : ROBPState (wphpCNF m n)) (tbl : Nat → Nat),
        s₀.Extends s ∧
        IsStdHoleOrderedROBP hn s.nodes ∧
        s.len ≤ s₀.len + r * (2 ^ (k + 1) * (3 * ((k + 1) * childSz) ^ 2)) ∧
        ∀ mask, mask < 2 ^ (k + 1) → maskPopcount k mask ≤ hLen - r →
          tbl mask < s.len ∧
          QueriesGeHole hn s.nodes (tbl mask) (hStart + (hLen - r)) ∧
          ∀ a : Assignment (m * n),
            (∀ c < k + 1, mask.testBit c = false →
              ∀ (p : Fin m), base + c * childSz ≤ p.val → p.val < base + (c + 1) * childSz →
                ∀ (j : Fin n), j.val < hStart + (hLen - r) → a (wphpVar m n p j) = false) →
            Clause.eval (robpEvalAt s.nodes a (tbl mask)) a = false := by
    intro r
    induction r with
    | zero =>
        intro _
        let pickUnset : Nat → Nat := fun mask =>
          ((List.range (k + 1)).find? fun c => !(mask.testBit c)).getD 0
        refine ⟨s₀, fun mask => childEntry (pickUnset mask), ROBPState.Extends.refl s₀, hord₀,
          by simp, ?_⟩
        intro mask _ hpop
        have hpop' : maskPopcount k mask ≤ k := by omega
        obtain ⟨c₀, hc₀, hbit₀⟩ := exists_unset_bit_of_popcount_le hpop'
        have hfindSome : ∃ c, ((List.range (k + 1)).find? fun c => !(mask.testBit c)) = some c := by
          cases hf : (List.range (k + 1)).find? (fun c => !(mask.testBit c)) with
          | some c => exact ⟨c, rfl⟩
          | none =>
              have hnone := List.find?_eq_none.mp hf c₀ (List.mem_range.mpr hc₀)
              simp [hbit₀] at hnone
        obtain ⟨c, hfc⟩ := hfindSome
        have hmem := List.mem_of_find?_eq_some hfc
        have hclt : c < k + 1 := List.mem_range.mp hmem
        have hcb : mask.testBit c = false := by
          have hb := List.find?_some hfc
          cases h : mask.testBit c <;> simp [h] at hb ⊢
        have hpick : pickUnset mask = c := by dsimp only [pickUnset]; rw [hfc]; rfl
        dsimp only
        rw [hpick, Nat.sub_zero]
        refine ⟨hchildLt c hclt, hchildQ c hclt, fun a ha =>
          hchildCorr c hclt a (ha c hclt hcb)⟩
    | succ r ih =>
        intro hr
        obtain ⟨s₁, prevTbl, hext₁, hord₁, hlen₁, hprev⟩ := ih (by omega)
        let hOff := hLen - (r + 1)
        have hhOffSucc : hLen - r = hOff + 1 := by omega
        have hjLt : hStart + hOff < n := by omega
        let j : Fin n := ⟨hStart + hOff, hjLt⟩
        let masks := List.range (2 ^ (k + 1))
        let P : ROBPState (wphpCNF m n) → Nat → Nat → Prop := fun s mask idx =>
          maskPopcount k mask ≤ hOff →
            idx < s.len ∧
            QueriesGeHole hn s.nodes idx (hStart + hOff) ∧
            ∀ a : Assignment (m * n),
              (∀ c < k + 1, mask.testBit c = false →
                ∀ (p : Fin m), base + c * childSz ≤ p.val → p.val < base + (c + 1) * childSz →
                  ∀ (j' : Fin n), j'.val < hStart + hOff → a (wphpVar m n p j') = false) →
              Clause.eval (robpEvalAt s.nodes a idx) a = false
        have hPmono : ∀ {sa sb : ROBPState (wphpCNF m n)} {mask idx},
            sa.Extends sb → P sa mask idx → P sb mask idx := by
          intro sa sb mask idx hext hP hpop
          obtain ⟨hlt, hq, hcorr⟩ := hP hpop
          exact ⟨Nat.lt_of_lt_of_le hlt hext.1, hq.of_extends hext hlt, fun a ha => by
            rw [hext.eval_eq a hlt]; exact hcorr a ha⟩
        obtain ⟨s₂, tbl, hext₂, hord₂, hlen₂, hP₂⟩ :=
          robp_forEach_table hn masks (3 * ((k + 1) * childSz) ^ 2) P hPmono s₁ hord₁ (by
            intro mask hmask s hextS hordS
            have hmlt : mask < 2 ^ (k + 1) := List.mem_range.mp hmask
            by_cases hpop : maskPopcount k mask ≤ hOff
            · let cs := survivingChildren m base childSz k mask hbound
              have hprevMiss := hprev mask hmlt (by omega)
              have hmissLt : prevTbl mask < s.len := Nat.lt_of_lt_of_le hprevMiss.1 hextS.1
              have hqMiss : QueriesGeHole hn s.nodes (prevTbl mask) (j.val + 1) := by
                have hq := hprevMiss.2.1.of_extends hextS hprevMiss.1
                simpa [j, hhOffSucc, Nat.add_assoc] using hq
              let onHit : Nat → Nat := fun c => prevTbl (mask ||| (1 <<< c))
              have hhitSpec : ∀ e ∈ cs,
                  onHit e.1 < s.len ∧
                  QueriesGeHole hn s.nodes (onHit e.1) (j.val + 1) ∧
                  (mask ||| (1 <<< e.1)) < 2 ^ (k + 1) ∧
                  maskPopcount k (mask ||| (1 <<< e.1)) ≤ hLen - r := by
                intro e he
                obtain ⟨hclt, hunset, _⟩ := mem_survivingChildren.mp he
                obtain ⟨hm', _, hpop'⟩ := mask_setBit_spec hmlt hclt hunset
                have hpm := hprev (mask ||| (1 <<< e.1)) hm' (by omega)
                refine ⟨Nat.lt_of_lt_of_le hpm.1 hextS.1, ?_, hm', by omega⟩
                have hq := hpm.2.1.of_extends hextS hpm.1
                simpa [j, hhOffSucc, Nat.add_assoc] using hq
              obtain ⟨s', idx, hext', hord', hlen', hidxLt', hqIdx', heval⟩ :=
                buildHoleScanChain hn j cs (survivingChildren_ordered m base childSz k mask hbound)
                  s hordS (prevTbl mask) onHit hmissLt
                  (fun e he => (hhitSpec e he).1) hqMiss (fun e he => (hhitSpec e he).2.1)
              refine ⟨s', idx, hext', hord', ?_, ?_⟩
              · have hfl := survivingChildren_flatten_length_le m base childSz k mask hbound
                have hsq : (cs.flatMap Prod.snd).length ^ 2 ≤ ((k + 1) * childSz) ^ 2 :=
                  Nat.pow_le_pow_left hfl 2
                nlinarith
              · intro _
                refine ⟨hidxLt', hqIdx'.to_ge, fun a ha => ?_⟩
                rcases heval a with hfals | ⟨hallF, hevMiss⟩ | ⟨e, heCs, hotherF, hevHit⟩
                · exact hfals
                · rw [hevMiss, hextS.eval_eq a hprevMiss.1]
                  refine hprevMiss.2.2 a fun c hclt hcb p hp1 hp2 j' hj' => ?_
                  rw [hhOffSucc] at hj'
                  by_cases hjeq : j'.val = hStart + hOff
                  · have hjeq' : j' = j := Fin.ext hjeq
                    subst hjeq'
                    have hcbnd : base + c * childSz + childSz ≤ m := by
                      have h1 : (c + 1) * childSz ≤ (k + 1) * childSz :=
                        Nat.mul_le_mul_right childSz hclt
                      rw [Nat.succ_mul] at h1; omega
                    have hemem : (c, contigPigeons m (base + c * childSz) childSz hcbnd) ∈ cs :=
                      mem_survivingChildren.mpr ⟨hclt, hcb, rfl⟩
                    have hpmem : p ∈ contigPigeons m (base + c * childSz) childSz hcbnd :=
                      mem_contigPigeons.mpr ⟨hp1, by rw [Nat.succ_mul] at hp2; omega⟩
                    exact hallF _ hemem p hpmem
                  · exact ha c hclt hcb p hp1 hp2 j' (by omega)
                · obtain ⟨hcltE, hunsetE, _⟩ := mem_survivingChildren.mp heCs
                  obtain ⟨hm', hbit', hpop'⟩ := mask_setBit_spec hmlt hcltE hunsetE
                  have hpm := hprev (mask ||| (1 <<< e.1)) hm' (by omega)
                  rw [hevHit, hextS.eval_eq a hpm.1]
                  refine hpm.2.2 a fun c hclt hcb p hp1 hp2 j' hj' => ?_
                  rw [hbit' c] at hcb
                  have hcbMask : mask.testBit c = false := by
                    cases hb : mask.testBit c <;> simp [hb] at hcb ⊢
                  have hneC : c ≠ e.1 := by
                    intro heq; subst heq; simp at hcb
                  rw [hhOffSucc] at hj'
                  by_cases hjeq : j'.val = hStart + hOff
                  · have hjeq' : j' = j := Fin.ext hjeq
                    subst hjeq'
                    have hcbnd : base + c * childSz + childSz ≤ m := by
                      have h1 : (c + 1) * childSz ≤ (k + 1) * childSz :=
                        Nat.mul_le_mul_right childSz hclt
                      rw [Nat.succ_mul] at h1; omega
                    have hemem : (c, contigPigeons m (base + c * childSz) childSz hcbnd) ∈ cs :=
                      mem_survivingChildren.mpr ⟨hclt, hcbMask, rfl⟩
                    have hpmem : p ∈ contigPigeons m (base + c * childSz) childSz hcbnd :=
                      mem_contigPigeons.mpr ⟨hp1, by rw [Nat.succ_mul] at hp2; omega⟩
                    exact hotherF _ hemem hneC p hpmem
                  · exact ha c hclt hcbMask p hp1 hp2 j' (by omega)
            · exact ⟨s, 0, ROBPState.Extends.refl s, hordS, Nat.le_add_right _ _,
                fun hp => False.elim (hpop hp)⟩)
        refine ⟨s₂, tbl, hext₁.trans hext₂, hord₂, ?_, ?_⟩
        · have hmlen : masks.length = 2 ^ (k + 1) := List.length_range
          rw [hmlen] at hlen₂
          rw [Nat.succ_mul]
          omega
        · intro mask hmlt hpop
          exact hP₂ mask (List.mem_range.mpr hmlt) hpop
  obtain ⟨s, tbl, hext, hord, hlen, hspec⟩ := hmain hLen (Nat.le_refl hLen)
  have hzeroLt : 0 < 2 ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
  have hzeroPop : maskPopcount k 0 = 0 := by
    dsimp only [maskPopcount]
    have hfilt : (List.range (k + 1)).filter (fun c => Nat.testBit 0 c) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c _; simp
    rw [hfilt]; rfl
  obtain ⟨hrootLt, hrootQ, hrootCorr⟩ := hspec 0 hzeroLt (by omega)
  rw [Nat.sub_self, Nat.add_zero] at hrootQ hrootCorr
  refine ⟨s, tbl 0, hext, hord, hlen, hrootLt, hrootQ, fun a ha => ?_⟩
  refine hrootCorr a fun c hclt _ p hp1 hp2 j' hj' => ?_
  have hupper : (c + 1) * childSz ≤ (k + 1) * childSz := Nat.mul_le_mul_right childSz hclt
  exact ha p (by omega) (by omega) j' hj'

/-- Geometric sum bound: `∑_{d=1}^{L} (k + 1) ^ d ≤ 2 * (k + 1) ^ L` for `k ≥ 1`. -/
private theorem geom_sum_pow_le {k : Nat} (hk : 1 ≤ k) :
    ∀ L : Nat, (List.range L).foldl (fun acc d => acc + (k + 1) ^ (d + 1)) 0 ≤
      2 * (k + 1) ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpow : 2 * (k + 1) ^ L ≤ (k + 1) ^ (L + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2]
        have : 2 ≤ k + 1 := by omega
        exact Nat.mul_le_mul_left _ this
      omega

/-- **Buss–Pitassi Hole-Ordered `SearchROBP` Construction (`bp_wphp_holeOrdered_searchROBP_param`):**
For any `n ≥ 1`, `k ≥ 1`, `L ≥ 0` with `n ≤ k * L`, and `M := (k + 1) ^ L ≤ m`, constructs an
explicit, hole-ordered `SearchROBP (wphpCNF m n)` of size at most `M + 12 * k * 2 ^ k * M ^ 2`. -/
theorem bp_wphp_holeOrdered_searchROBP_param (k L m n : Nat) (hn : 0 < n) (hk : 1 ≤ k)
    (hcov : n ≤ k * L) (hM : (k + 1) ^ L ≤ m) :
    ∃ B : SearchROBP (wphpCNF m n),
      IsStdHoleOrderedROBP hn B.nodes ∧
      B.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2 := by
  let M := (k + 1) ^ L
  have hlevels : ∀ d, d ≤ L →
      ∃ (s : ROBPState (wphpCNF m n)) (entry : Nat → Nat),
        IsStdHoleOrderedROBP hn s.nodes ∧
        s.len ≤ M + (List.range d).foldl (fun acc r => acc + (k + 1) ^ (r + 1)) 0 *
          (k * (2 ^ (k + 1) * (3 * M))) ∧
        ∀ t, t < (k + 1) ^ (L - d) →
          entry t < s.len ∧
          QueriesGeHole hn s.nodes (entry t) (min n ((L - d) * k)) ∧
          ∀ a : Assignment (m * n),
            (∀ (p : Fin m), t * (k + 1) ^ d ≤ p.val → p.val < (t + 1) * (k + 1) ^ d →
              ∀ (j : Fin n), j.val < min n ((L - d) * k) → a (wphpVar m n p j) = false) →
            Clause.eval (robpEvalAt s.nodes a (entry t)) a = false := by
    intro d
    induction d with
    | zero =>
        intro _
        let P : ROBPState (wphpCNF m n) → Nat → Nat → Prop := fun s t idx =>
          t < M →
            idx < s.len ∧
            QueriesGeHole hn s.nodes idx n ∧
            ∀ a : Assignment (m * n),
              (∀ (p : Fin m), t ≤ p.val → p.val < t + 1 →
                ∀ (j : Fin n), j.val < n → a (wphpVar m n p j) = false) →
              Clause.eval (robpEvalAt s.nodes a idx) a = false
        have hPmono : ∀ {sa sb : ROBPState (wphpCNF m n)} {t idx},
            sa.Extends sb → P sa t idx → P sb t idx := by
          intro sa sb t idx hext hP ht
          obtain ⟨hlt, hq, hcorr⟩ := hP ht
          exact ⟨Nat.lt_of_lt_of_le hlt hext.1, hq.of_extends hext hlt, fun a ha => by
            rw [hext.eval_eq a hlt]; exact hcorr a ha⟩
        obtain ⟨s, entry, _, hord, hlen, hP⟩ :=
          robp_forEach_table hn (List.range M) 1 P hPmono
            (ROBPState.empty (wphpCNF m n))
            (ROBPState.empty_holeOrdered hn (fun j => j.val) (wphpCNF m n)) (by
              intro t ht s _ hordS
              have htM : t < M := List.mem_range.mp ht
              have htm : t < m := Nat.lt_of_lt_of_le htM hM
              let p₀ : Fin m := ⟨t, htm⟩
              let s' := s.addSink (wphpTotalityClause m n p₀) (wphpTotalityClause_mem p₀)
              refine ⟨s', s.len, s.addSink_extends _ _,
                s.addSink_holeOrdered hn (fun j => j.val) hordS _ _,
                by rw [s.addSink_len], ?_⟩
              intro _
              refine ⟨by rw [s.addSink_len]; omega, ?_, ?_⟩
              · intro w hw; rw [s.addSink_queried] at hw; exact nomatch hw
              · intro a ha
                rw [s.addSink_eval]
                cases hev : Clause.eval (wphpTotalityClause m n p₀) a with
                | false => rfl
                | true =>
                    exfalso
                    obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ a).mp hev
                    dsimp only [wphpTotalityClause, weakPhpTotalityClause] at hl
                    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
                    have hf := ha p₀ (Nat.le_refl _) (Nat.lt_succ_self _) j j.isLt
                    dsimp only [Lit.eval, wphpVar] at hlev hf
                    rw [hf] at hlev
                    cases hlev)
        refine ⟨s, entry, hord, ?_, ?_⟩
        · simp only [List.length_range, Nat.mul_one, ROBPState.empty, ROBPState.len,
            List.length_nil, Nat.zero_add] at hlen
          simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero]
          exact hlen
        · intro t ht
          have htM : t < M := by simpa [M] using ht
          obtain ⟨hlt, hq, hcorr⟩ := hP t (List.mem_range.mpr htM) htM
          have hmin : min n ((L - 0) * k) = n := Nat.min_eq_left (by rw [Nat.sub_zero, Nat.mul_comm]; exact hcov)
          rw [hmin]
          refine ⟨hlt, hq, fun a ha => hcorr a fun p hp1 hp2 j hj =>
            ha p (by simpa using hp1) (by simpa using hp2) j hj⟩
    | succ d ih =>
        intro hd
        obtain ⟨s₁, childEntry, hord₁, hlen₁, hchild⟩ := ih (by omega)
        let ℓ := L - (d + 1)
        have hℓsucc : L - d = ℓ + 1 := by omega
        let hStart := min n (ℓ * k)
        let hEnd := min n ((ℓ + 1) * k)
        let hLen := hEnd - hStart
        have hhLen : hLen ≤ k := by
          dsimp only [hLen, hEnd, hStart]
          rw [Nat.succ_mul]
          omega
        have hhEnd : hStart + hLen = hEnd := by
          dsimp only [hLen, hEnd, hStart]
          have : ℓ * k ≤ (ℓ + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ ℓ)
          omega
        have hhEndLe : hStart + hLen ≤ n := by rw [hhEnd]; exact Nat.min_le_left _ _
        let childSz := (k + 1) ^ d
        let blockSz := (k + 1) ^ (d + 1)
        have hblk : (k + 1) * childSz = blockSz := by
          dsimp only [childSz, blockSz]; rw [Nat.pow_succ, Nat.mul_comm]
        let P : ROBPState (wphpCNF m n) → Nat → Nat → Prop := fun s t idx =>
          t < (k + 1) ^ ℓ →
            idx < s.len ∧
            QueriesGeHole hn s.nodes idx hStart ∧
            ∀ a : Assignment (m * n),
              (∀ (p : Fin m), t * blockSz ≤ p.val → p.val < (t + 1) * blockSz →
                ∀ (j : Fin n), j.val < hStart → a (wphpVar m n p j) = false) →
              Clause.eval (robpEvalAt s.nodes a idx) a = false
        have hPmono : ∀ {sa sb : ROBPState (wphpCNF m n)} {t idx},
            sa.Extends sb → P sa t idx → P sb t idx := by
          intro sa sb t idx hext hP ht
          obtain ⟨hlt, hq, hcorr⟩ := hP ht
          exact ⟨Nat.lt_of_lt_of_le hlt hext.1, hq.of_extends hext hlt, fun a ha => by
            rw [hext.eval_eq a hlt]; exact hcorr a ha⟩
        let nodeCost := k * (2 ^ (k + 1) * (3 * blockSz ^ 2))
        obtain ⟨s₂, entry, _, hord₂, hlen₂, hP₂⟩ :=
          robp_forEach_table hn (List.range ((k + 1) ^ ℓ)) nodeCost P hPmono s₁ hord₁ (by
            intro t ht s hextS hordS
            have htLt : t < (k + 1) ^ ℓ := List.mem_range.mp ht
            have hbound : t * blockSz + (k + 1) * childSz ≤ m := by
              rw [hblk]
              have h1 : (t + 1) * blockSz ≤ (k + 1) ^ ℓ * (k + 1) ^ (d + 1) :=
                Nat.mul_le_mul_right blockSz htLt
              rw [← Nat.pow_add] at h1
              have h2 : ℓ + (d + 1) = L := by omega
              rw [h2] at h1
              have h3 : t * blockSz + blockSz = (t + 1) * blockSz := by ring
              omega
            let cEntry : Nat → Nat := fun c => childEntry (t * (k + 1) + c)
            have hcSub : ∀ c < k + 1, t * (k + 1) + c < (k + 1) ^ (L - d) := by
              intro c hc
              rw [hℓsucc, Nat.pow_succ]
              have : (t + 1) * (k + 1) ≤ (k + 1) ^ ℓ * (k + 1) :=
                Nat.mul_le_mul_right (k + 1) htLt
              rw [Nat.succ_mul] at this
              omega
            obtain ⟨s', rootIdx, hext', hord', hlen', hrootLt', hrootQ', hrootCorr'⟩ :=
              buildHoleBlockNode hn (t * blockSz) childSz k hStart hLen hhLen hhEndLe hbound
                s hordS cEntry
                (fun c hc => Nat.lt_of_lt_of_le (hchild _ (hcSub c hc)).1 hextS.1)
                (fun c hc => by
                  have hq := (hchild _ (hcSub c hc)).2.1.of_extends hextS (hchild _ (hcSub c hc)).1
                  rw [hhEnd]; simpa [hℓsucc, hEnd] using hq)
                (fun c hc a ha => by
                  have hcSp := hchild (t * (k + 1) + c) (hcSub c hc)
                  rw [hextS.eval_eq a hcSp.1]
                  refine hcSp.2.2 a fun p hp1 hp2 j hj => ?_
                  have hmul1 : (t * (k + 1) + c) * childSz = t * blockSz + c * childSz := by
                    rw [Nat.add_mul, Nat.mul_assoc, hblk]
                  have hmul2 : (t * (k + 1) + c + 1) * childSz = t * blockSz + (c + 1) * childSz := by
                    rw [Nat.add_assoc, Nat.add_mul, Nat.mul_assoc, hblk]
                  have hj' : j.val < hStart + hLen := by
                    rw [hhEnd]; simpa [hℓsucc, hEnd] using hj
                  exact ha p (by rw [← hmul1]; exact hp1) (by rw [← hmul2]; exact hp2) j hj')
            refine ⟨s', rootIdx, hext', hord', ?_, ?_⟩
            · have hcost : hLen * (2 ^ (k + 1) * (3 * ((k + 1) * childSz) ^ 2)) ≤ nodeCost := by
                rw [hblk]; dsimp only [nodeCost]
                exact Nat.mul_le_mul_right _ hhLen
              omega
            · intro _
              refine ⟨hrootLt', hrootQ', fun a ha => hrootCorr' a fun p hp1 hp2 j hj => ?_⟩
              rw [hblk] at hp2
              have h3 : t * blockSz + blockSz = (t + 1) * blockSz := by ring
              exact ha p hp1 (by omega) j hj)
        refine ⟨s₂, entry, hord₂, ?_, fun t ht => hP₂ t (List.mem_range.mpr ht) ht⟩
        rw [List.length_range] at hlen₂
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hprod : (k + 1) ^ ℓ * blockSz = M := by
          dsimp only [blockSz, M]
          rw [← Nat.pow_add]
          congr 1; omega
        have hstepEq : (k + 1) ^ ℓ * nodeCost =
            (k + 1) ^ (d + 1) * (k * (2 ^ (k + 1) * (3 * M))) := by
          dsimp only [nodeCost]
          have hsq : blockSz ^ 2 = blockSz * blockSz := Nat.pow_two blockSz
          rw [hsq]
          calc (k + 1) ^ ℓ * (k * (2 ^ (k + 1) * (3 * (blockSz * blockSz))))
              = blockSz * (k * (2 ^ (k + 1) * (3 * ((k + 1) ^ ℓ * blockSz)))) := by ring
            _ = (k + 1) ^ (d + 1) * (k * (2 ^ (k + 1) * (3 * M))) := by rw [hprod]
        rw [Nat.add_mul, ← hstepEq]
        omega
  obtain ⟨s, entry, hord, hlen, hspec⟩ := hlevels L (Nat.le_refl L)
  have h0lt : 0 < (k + 1) ^ (L - L) := by simp
  obtain ⟨hrootLt, _, hrootCorr⟩ := hspec 0 h0lt
  have hcorrAll : ∀ a : Assignment (m * n),
      Clause.eval (robpEvalAt s.nodes a (entry 0)) a = false := by
    intro a
    refine hrootCorr a fun _ _ _ j hj => ?_
    simp at hj
  let B := s.toSearchROBP (entry 0) hrootLt hcorrAll
  refine ⟨B, isHoleOrderedROBP_take hn (fun j => j.val) s.valid hord (entry 0 + 1), ?_⟩
  have hsz : B.size ≤ s.len := (s.toSearchROBP_size (entry 0) hrootLt hcorrAll).2
  have hgeom := geom_sum_pow_le hk L
  have hmul : (List.range L).foldl (fun acc r => acc + (k + 1) ^ (r + 1)) 0 *
      (k * (2 ^ (k + 1) * (3 * M))) ≤ 12 * k * 2 ^ k * M ^ 2 := by
    calc (List.range L).foldl (fun acc r => acc + (k + 1) ^ (r + 1)) 0 *
          (k * (2 ^ (k + 1) * (3 * M)))
        ≤ (2 * M) * (k * (2 ^ (k + 1) * (3 * M))) := Nat.mul_le_mul_right _ hgeom
      _ = 12 * k * 2 ^ k * M ^ 2 := by rw [Nat.pow_succ]; ring
  change B.size ≤ M + 12 * k * 2 ^ k * M ^ 2
  omega

/-- **Buss–Pitassi Parametric `RegularRes` Upper Bound (`bp_wphp_regularRes_ub_param`):**
Compiles `bp_wphp_holeOrdered_searchROBP_param` via `searchROBPToRegularRes` to an exact-size
`RegularResProof (wphpCNF m n)` of size at most `M + 12 * k * 2 ^ k * M ^ 2` where
`M = (k + 1) ^ L`. -/
theorem bp_wphp_regularRes_ub_param (k L m n : Nat) (hn : 0 < n) (hk : 1 ≤ k)
    (hcov : n ≤ k * L) (hM : (k + 1) ^ L ≤ m) :
    ∃ π : RegularResProof (wphpCNF m n),
      π.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2 := by
  obtain ⟨B, _, hB⟩ := bp_wphp_holeOrdered_searchROBP_param k L m n hn hk hcov hM
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (wphpCNF m n)).2 B
  exact ⟨π, hπ ▸ hB⟩

/-- **Buss–Pitassi Parametric `DAGRes` Upper Bound (`bp_wphp_dagRes_ub_param`):**
Immediate embedding of `bp_wphp_regularRes_ub_param` into `DAGResProof (wphpCNF m n)` with the
same quadratic-in-`M` bound `M + 12 * k * 2 ^ k * M ^ 2`. -/
theorem bp_wphp_dagRes_ub_param (k L m n : Nat) (hn : 0 < n) (hk : 1 ≤ k)
    (hcov : n ≤ k * L) (hM : (k + 1) ^ L ≤ m) :
    ∃ π : DAGResProof (wphpCNF m n),
      π.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2 := by
  obtain ⟨π, hπ⟩ := bp_wphp_regularRes_ub_param k L m n hn hk hcov hM
  exact ⟨regularRes_to_dagRes π, by simpa [regularRes_to_dagRes_size] using hπ⟩

/-- Lift any `SearchROBP` of `wphpCNF m n` to `fwphpCNF m n` with identical nodes and size. -/
def searchROBP_fwphp_of_wphp {m n : Nat} (B : SearchROBP (wphpCNF m n)) :
    SearchROBP (fwphpCNF m n) where
  nodes := B.nodes
  valid := by
    have hmono : ∀ (prev : List (List (Fin (m * n)))) (nds : List (ROBPNode (m * n))),
        robpNodesValid (wphpCNF m n) prev nds = true →
        robpNodesValid (fwphpCNF m n) prev nds = true := by
      intro prev nds
      induction nds generalizing prev with
      | nil => intro _; rfl
      | cons nd ns ih =>
          intro h
          simp only [robpNodesValid, Bool.and_eq_true] at h ⊢
          refine ⟨?_, ih _ h.2⟩
          cases nd with
          | sink c =>
              dsimp only [robpNodeValid] at h ⊢
              exact decide_eq_true (mem_fwphpCNF_of_mem_wphpCNF (of_decide_eq_true h.1))
          | branch v iF iT => exact h.1
    exact hmono [] B.nodes B.valid
  nonempty := B.nonempty
  correct := B.correct

/-- **Buss–Pitassi Parametric `RegularRes` Upper Bound for `fwphpCNF m n`:**
Every `SearchROBP` / `RegularRes` refutation of `wphpCNF m n` transfers verbatim to `fwphpCNF m n`
with identical size. -/
theorem bp_fwphp_regularRes_ub_param (k L m n : Nat) (hn : 0 < n) (hk : 1 ≤ k)
    (hcov : n ≤ k * L) (hM : (k + 1) ^ L ≤ m) :
    ∃ π : RegularResProof (fwphpCNF m n),
      π.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2 := by
  obtain ⟨B, _, hB⟩ := bp_wphp_holeOrdered_searchROBP_param k L m n hn hk hcov hM
  let Bf := searchROBP_fwphp_of_wphp B
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (fwphpCNF m n)).2 Bf
  exact ⟨π, hπ ▸ hB⟩

end PNP.BussPitassiWPHPBinaryTreeCore
