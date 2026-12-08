/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Syntactic Read-k Branching Programs, Hyperplanar Predicates, and Linear-Size Upper Bounds

Formalizes deterministic (`BP_k`), nondeterministic (`NBP_k`), and bounded-error probabilistic
(`BPBP_k^ε`) syntactic read-`k` branching programs together with the hyperplanar sum-of-products
(`HSP_q^{k+1}`) and conjunction of hyperplanar sum-of-products (`CHSP_q^{k+1}`) Boolean function
families of Thathachar (1998, `doi:10.1145/276698.276881`).

## Contents

1. **Deterministic Syntactic Read-`k` Branching Programs (`Section 1`):**
   - Defines `BoolInput n`, `SyntacticBP n` with explicit acyclic topological rank, `eval`,
     `Computes`, graph-level syntactic paths `DetWalk`, and `SyntacticBP.IsReadK`.
2. **Nondeterministic Syntactic Read-`k` Branching Programs (`Section 2`):**
   - Defines `NBPEdge`, `SyntacticNBP n`, `IsNBPWalk`, `SyntacticNBP.eval`,
     `SyntacticNBP.IsReadK`, and the size-preserving deterministic embedding `SyntacticBP.toNBP`.
3. **Probabilistic Syntactic Read-`k` Branching Programs (`Section 3`):**
   - Defines `SyntacticBPBP n`, exact DP acceptance probability `evalProb`, coin-collapse
     derandomization `collapseCoins` preserving size and syntactic read-`k`, and Yao averaging
     `sum_collapseCoins_eval_eq`.
4. **Hyperplanar Predicates & Explicit Deterministic `BP_{k+1}` Upper Bounds (`Section 4`):**
   - Defines `GridIdx k s`, base-`s` flattening `gridEquiv`, hyperplane enumeration
     `hyperplaneScan`, `HSP q k s`, and `CHSP q k s`.
   - Constructs explicit `O(k * q^2 * n)`-size deterministic syntactic read-`(k+1)` branching
     programs `hspUpperBP` and `chspUpperBP`, proving exact correctness, size bounds, and
     `IsReadK _ (k + 1)`.
-/

set_option autoImplicit false

namespace PNP.Thathachar98

open scoped BigOperators

/-! ## Section 1: Deterministic Syntactic Read-k Branching Programs -/

/-- A Boolean input vector on `n` coordinates. -/
abbrev BoolInput (n : Nat) : Type := Fin n → Bool

/-- A deterministic Boolean branching program on `n` inputs represented as an explicit ranked
directed acyclic graph. Every non-sink vertex queries a variable `var u : Fin n` and branches
to a vertex of strictly smaller `rank`. -/
structure SyntacticBP (n : Nat) where
  -- Number of vertices in the branching program DAG.
  numVertices : Nat
  -- Distinguished initial vertex.
  start : Fin numVertices
  -- Sink indicator: `true` for terminal output nodes.
  isSink : Fin numVertices → Bool
  -- Input coordinate queried at each non-sink vertex.
  var : Fin numVertices → Fin n
  -- Transition function from non-sink vertices on Boolean input values.
  next : Fin numVertices → Bool → Fin numVertices
  -- Output bit at sink vertices.
  out : Fin numVertices → Bool
  -- Acyclic topological rank decreasing strictly along every non-sink edge.
  rank : Fin numVertices → Nat
  -- Strict rank decrease across every non-sink outgoing edge.
  rank_lt : ∀ u b, isSink u = false → rank (next u b) < rank u

/-- Number of non-trivial vertices in a deterministic branching program. -/
def SyntacticBP.size {n : Nat} (B : SyntacticBP n) : Nat := B.numVertices

/-- Evaluate a deterministic `SyntacticBP` starting at vertex `u` on input `x`. -/
def SyntacticBP.evalFrom {n : Nat} (B : SyntacticBP n) (x : BoolInput n)
    (u : Fin B.numVertices) : Bool :=
  if h : B.isSink u = false then
    have : B.rank (B.next u (x (B.var u))) < B.rank u := B.rank_lt u (x (B.var u)) h
    B.evalFrom x (B.next u (x (B.var u)))
  else
    B.out u
termination_by B.rank u

/-- Evaluate a deterministic `SyntacticBP` from its start vertex on input `x`. -/
def SyntacticBP.eval {n : Nat} (B : SyntacticBP n) (x : BoolInput n) : Bool :=
  B.evalFrom x B.start

/-- Unfolding equation for `SyntacticBP.evalFrom` at a sink vertex. -/
theorem SyntacticBP.evalFrom_sink {n : Nat} (B : SyntacticBP n) (x : BoolInput n)
    {u : Fin B.numVertices} (hu : B.isSink u = true) :
    B.evalFrom x u = B.out u := by
  rw [SyntacticBP.evalFrom]
  simp [hu]

/-- Unfolding equation for `SyntacticBP.evalFrom` at a non-sink vertex. -/
theorem SyntacticBP.evalFrom_step {n : Nat} (B : SyntacticBP n) (x : BoolInput n)
    {u : Fin B.numVertices} (hu : B.isSink u = false) :
    B.evalFrom x u = B.evalFrom x (B.next u (x (B.var u))) := by
  rw [SyntacticBP.evalFrom]
  simp [hu]

/-- Predicate asserting that deterministic branching program `B` computes `f`. -/
def SyntacticBP.Computes {n : Nat} (B : SyntacticBP n) (f : BoolInput n → Bool) : Prop :=
  ∀ x, B.eval x = f x

/-- A syntactic edge walk in `B` from vertex `u` to vertex `w`, recording each traversed
`(vertex, branchBit, queriedVar)` step regardless of input consistency. -/
inductive DetWalk {n : Nat} (B : SyntacticBP n) :
    Fin B.numVertices → Fin B.numVertices → List (Fin B.numVertices × Bool × Fin n) → Prop where
  -- Empty walk from `u` to `u`.
  | nil (u : Fin B.numVertices) : DetWalk B u u []
  -- Single non-sink edge followed by a remaining walk to `w`.
  | step {u v w : Fin B.numVertices} (b : Bool)
      (hNonSink : B.isSink u = false) (hv : v = B.next u b)
      {rest : List (Fin B.numVertices × Bool × Fin n)} (hRest : DetWalk B v w rest) :
      DetWalk B u w ((u, b, B.var u) :: rest)

/-- Concatenation of two syntactic deterministic walks. -/
theorem DetWalk.append {n : Nat} {B : SyntacticBP n} {u v w : Fin B.numVertices}
    {t1 t2 : List (Fin B.numVertices × Bool × Fin n)}
    (h1 : DetWalk B u v t1) (h2 : DetWalk B v w t2) :
    DetWalk B u w (t1 ++ t2) := by
  induction h1 with
  | nil _ => simpa using h2
  | step b hNonSink hv _ ih => exact DetWalk.step b hNonSink hv (ih h2)

/-- List of variable indices queried along a deterministic walk. -/
def detWalkVars {n m : Nat} (tr : List (Fin m × Bool × Fin n)) : List (Fin n) :=
  tr.map (fun e => e.2.2)

/-- Every variable appearing in `tr1 ++ tr2` has count equal to the sum of counts. -/
theorem count_detWalkVars_append {n m : Nat}
    (t1 t2 : List (Fin m × Bool × Fin n)) (v : Fin n) :
    (detWalkVars (t1 ++ t2)).count v =
      (detWalkVars t1).count v + (detWalkVars t2).count v := by
  simp [detWalkVars, List.map_append, List.count_append]

/-- Every non-empty `DetWalk` strictly decreases rank from start to end. -/
theorem DetWalk.rank_le {n : Nat} {B : SyntacticBP n} {u w : Fin B.numVertices}
    {tr : List (Fin B.numVertices × Bool × Fin n)} (h : DetWalk B u w tr) :
    B.rank w ≤ B.rank u ∧ tr.length + B.rank w ≤ B.rank u := by
  induction h with
  | nil _ => exact ⟨le_rfl, by simp⟩
  | @step u v w b hNonSink hv rest hRest ih =>
      have hlt : B.rank v < B.rank u := by simpa [hv] using B.rank_lt u b hNonSink
      rcases ih with ⟨hle, hlen⟩
      simp only [List.length_cons]
      constructor <;> omega

/-- An input `x` is consistent with every branch label along a deterministic trace `tr`. -/
def DetWalkConsistent {n m : Nat} (x : BoolInput n)
    (tr : List (Fin m × Bool × Fin n)) : Prop :=
  ∀ e ∈ tr, x e.2.2 = e.2.1

/-- Along any consistent deterministic walk where each step queries `B.var u`, `evalFrom` at the
start equals `evalFrom` at the destination. -/
theorem DetWalk.evalFrom_eq {n : Nat} {B : SyntacticBP n} (x : BoolInput n)
    {u w : Fin B.numVertices} {tr : List (Fin B.numVertices × Bool × Fin n)}
    (hWalk : DetWalk B u w tr) (hCons : DetWalkConsistent x tr) :
    B.evalFrom x u = B.evalFrom x w := by
  induction hWalk with
  | nil _ => rfl
  | @step u v w b hNonSink hv rest hRest ih =>
      have hb : x (B.var u) = b := hCons (u, b, B.var u) (by simp)
      have hConsRest : DetWalkConsistent x rest := fun e he => hCons e (by simp [he])
      rw [SyntacticBP.evalFrom_step B x hNonSink, hb, ← hv]
      exact ih hConsRest

/-- Canonical execution trace of `B` on `x` starting from vertex `u`. -/
def SyntacticBP.runTraceFrom {n : Nat} (B : SyntacticBP n) (x : BoolInput n)
    (u : Fin B.numVertices) : List (Fin B.numVertices × Bool × Fin n) :=
  if h : B.isSink u = false then
    have : B.rank (B.next u (x (B.var u))) < B.rank u := B.rank_lt u (x (B.var u)) h
    (u, x (B.var u), B.var u) :: B.runTraceFrom x (B.next u (x (B.var u)))
  else
    []
termination_by B.rank u

/-- Terminal vertex reached by `SyntacticBP.runTraceFrom`. -/
def SyntacticBP.runSinkFrom {n : Nat} (B : SyntacticBP n) (x : BoolInput n)
    (u : Fin B.numVertices) : Fin B.numVertices :=
  if h : B.isSink u = false then
    have : B.rank (B.next u (x (B.var u))) < B.rank u := B.rank_lt u (x (B.var u)) h
    B.runSinkFrom x (B.next u (x (B.var u)))
  else
    u
termination_by B.rank u

/-- The canonical run trace is a valid consistent `DetWalk` ending at a sink whose output agrees
with `B.evalFrom x u`. -/
theorem SyntacticBP.runTraceFrom_spec {n : Nat} (B : SyntacticBP n) (x : BoolInput n)
    (u : Fin B.numVertices) :
    DetWalk B u (B.runSinkFrom x u) (B.runTraceFrom x u) ∧
      DetWalkConsistent x (B.runTraceFrom x u) ∧
      B.isSink (B.runSinkFrom x u) = true ∧
      B.evalFrom x u = B.out (B.runSinkFrom x u) := by
  by_cases h : B.isSink u = false
  · have hlt : B.rank (B.next u (x (B.var u))) < B.rank u := B.rank_lt u (x (B.var u)) h
    have ih := B.runTraceFrom_spec x (B.next u (x (B.var u)))
    rcases ih with ⟨hw, hc, hs, hev⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [SyntacticBP.runSinkFrom, SyntacticBP.runTraceFrom]
      simp only [h, ↓reduceDIte]
      exact DetWalk.step (x (B.var u)) h rfl hw
    · rw [SyntacticBP.runTraceFrom]
      simp only [h, ↓reduceDIte]
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact hc e he
    · rw [SyntacticBP.runSinkFrom]
      simpa [h] using hs
    · rw [SyntacticBP.evalFrom_step B x h, SyntacticBP.runSinkFrom]
      simpa [h] using hev
  · have hu : B.isSink u = true := Bool.eq_true_of_not_eq_false h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [SyntacticBP.runSinkFrom, SyntacticBP.runTraceFrom]
      simp only [h]
      exact DetWalk.nil u
    · rw [SyntacticBP.runTraceFrom]
      simp [DetWalkConsistent, h]
    · rw [SyntacticBP.runSinkFrom]
      simp [h]
    · rw [SyntacticBP.evalFrom_sink B x hu, SyntacticBP.runSinkFrom]
      simp [h]
termination_by B.rank u

/-- Syntactic read-`k` predicate for deterministic branching programs: along every syntactic walk
in `B`, each variable is queried at most `k` times. -/
def SyntacticBP.IsReadK {n : Nat} (B : SyntacticBP n) (k : Nat) : Prop :=
  ∀ u w tr, DetWalk B u w tr → ∀ v : Fin n, (detWalkVars tr).count v ≤ k

/-- Monotonicity of `SyntacticBP.IsReadK` in the read bound `k`. -/
theorem SyntacticBP.IsReadK.mono {n : Nat} {B : SyntacticBP n} {k1 k2 : Nat}
    (hk : B.IsReadK k1) (hle : k1 ≤ k2) : B.IsReadK k2 :=
  fun u w tr hw v => le_trans (hk u w tr hw v) hle

/-! ## Section 2: Nondeterministic Syntactic Read-k Branching Programs -/

/-- A directed edge in a nondeterministic branching program, optionally querying `(var, val)`.
Edges with `label = none` represent silent nondeterministic transitions. -/
structure NBPEdge (numVertices n : Nat) where
  -- Source vertex of the edge.
  src : Fin numVertices
  -- Destination vertex of the edge.
  dst : Fin numVertices
  -- Optional variable test `(var, expectedBit)` guarding traversal.
  label : Option (Fin n × Bool)
  deriving DecidableEq, Repr

/-- A nondeterministic branching program on `n` Boolean inputs represented as an explicit ranked
directed acyclic graph with a single distinguished accepting vertex. -/
structure SyntacticNBP (n : Nat) where
  -- Number of vertices in the DAG.
  numVertices : Nat
  -- Distinguished start vertex.
  start : Fin numVertices
  -- Distinguished accepting sink vertex.
  accept : Fin numVertices
  -- Directed labeled edges of the program.
  edges : List (NBPEdge numVertices n)
  -- Acyclic topological rank strictly decreasing across every edge.
  rank : Fin numVertices → Nat
  -- Strict rank decrease invariant along every edge in `edges`.
  rank_lt : ∀ e ∈ edges, rank e.dst < rank e.src

/-- Vertex count of a nondeterministic branching program. -/
def SyntacticNBP.size {n : Nat} (P : SyntacticNBP n) : Nat := P.numVertices

/-- Valid syntactic edge walk in `P` from `u` to `w`. -/
inductive IsNBPWalk {n : Nat} (P : SyntacticNBP n) :
    Fin P.numVertices → Fin P.numVertices → List (NBPEdge P.numVertices n) → Prop where
  -- Empty walk at `u`.
  | nil (u : Fin P.numVertices) : IsNBPWalk P u u []
  -- Prepending a valid edge `e ∈ P.edges` from `u` to `e.dst`.
  | cons {e : NBPEdge P.numVertices n} {w : Fin P.numVertices}
      {rest : List (NBPEdge P.numVertices n)}
      (he : e ∈ P.edges) (hRest : IsNBPWalk P e.dst w rest) :
      IsNBPWalk P e.src w (e :: rest)

/-- Concatenation of two syntactic NBP walks. -/
theorem IsNBPWalk.append {n : Nat} {P : SyntacticNBP n} {u v w : Fin P.numVertices}
    {t1 t2 : List (NBPEdge P.numVertices n)}
    (h1 : IsNBPWalk P u v t1) (h2 : IsNBPWalk P v w t2) :
    IsNBPWalk P u w (t1 ++ t2) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons he _ ih => exact IsNBPWalk.cons he (ih h2)

/-- Every NBP walk strictly bounds its length by rank drop. -/
theorem IsNBPWalk.rank_le {n : Nat} {P : SyntacticNBP n} {u w : Fin P.numVertices}
    {tr : List (NBPEdge P.numVertices n)} (h : IsNBPWalk P u w tr) :
    P.rank w ≤ P.rank u ∧ tr.length + P.rank w ≤ P.rank u := by
  induction h with
  | nil _ => exact ⟨le_rfl, by simp⟩
  | @cons e w rest he hRest ih =>
      have hlt := P.rank_lt e he
      rcases ih with ⟨hle, hlen⟩
      simp only [List.length_cons]
      constructor <;> omega

/-- List of variable indices queried along an NBP walk. -/
def nbpWalkVars {numV n : Nat} (tr : List (NBPEdge numV n)) : List (Fin n) :=
  tr.filterMap (fun e => e.label.map Prod.fst)

/-- Additivity of queried-variable counts under NBP walk concatenation. -/
theorem count_nbpWalkVars_append {numV n : Nat} (t1 t2 : List (NBPEdge numV n)) (v : Fin n) :
    (nbpWalkVars (t1 ++ t2)).count v =
      (nbpWalkVars t1).count v + (nbpWalkVars t2).count v := by
  simp [nbpWalkVars, List.filterMap_append, List.count_append]

/-- Consistency of an NBP edge trace with input `x`. -/
def NBPTraceConsistent {numV n : Nat} (x : BoolInput n)
    (tr : List (NBPEdge numV n)) : Prop :=
  ∀ e ∈ tr, ∀ v b, e.label = some (v, b) → x v = b

/-- Concatenation preserves trace consistency. -/
theorem nbpTraceConsistent_append {numV n : Nat} (x : BoolInput n)
    {t1 t2 : List (NBPEdge numV n)} :
    NBPTraceConsistent x (t1 ++ t2) ↔
      NBPTraceConsistent x t1 ∧ NBPTraceConsistent x t2 := by
  constructor
  · intro h
    exact ⟨fun e he => h e (by simp [he]), fun e he => h e (by simp [he])⟩
  · rintro ⟨h1, h2⟩ e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact h1 e he
    · exact h2 e he

/-- Nondeterministic acceptance predicate: existence of a consistent walk from `P.start`
to `P.accept`. -/
def SyntacticNBP.eval {n : Nat} (P : SyntacticNBP n) (x : BoolInput n) : Prop :=
  ∃ tr, IsNBPWalk P P.start P.accept tr ∧ NBPTraceConsistent x tr

/-- Predicate asserting that nondeterministic branching program `P` computes `f`. -/
def SyntacticNBP.Computes {n : Nat} (P : SyntacticNBP n) (f : BoolInput n → Bool) : Prop :=
  ∀ x, P.eval x ↔ f x = true

/-- Syntactic read-`k` predicate for nondeterministic branching programs. -/
def SyntacticNBP.IsReadK {n : Nat} (P : SyntacticNBP n) (k : Nat) : Prop :=
  ∀ u w tr, IsNBPWalk P u w tr → ∀ v : Fin n, (nbpWalkVars tr).count v ≤ k

/-- Monotonicity of `SyntacticNBP.IsReadK` in the read bound `k`. -/
theorem SyntacticNBP.IsReadK.mono {n : Nat} {P : SyntacticNBP n} {k1 k2 : Nat}
    (hk : P.IsReadK k1) (hle : k1 ≤ k2) : P.IsReadK k2 :=
  fun u w tr hw v => le_trans (hk u w tr hw v) hle

private def toNBPVertex {m : Nat} (u : Fin m) : Fin (m + 1) :=
  ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩

private def toNBPAccept (m : Nat) : Fin (m + 1) :=
  ⟨m, Nat.lt_succ_self m⟩

private def detEdgeList {n : Nat} (B : SyntacticBP n) : List (NBPEdge (B.numVertices + 1) n) :=
  (List.finRange B.numVertices).flatMap fun u =>
    if B.isSink u = false then
      [⟨toNBPVertex u, toNBPVertex (B.next u false), some (B.var u, false)⟩,
       ⟨toNBPVertex u, toNBPVertex (B.next u true), some (B.var u, true)⟩]
    else if B.out u = true then
      [⟨toNBPVertex u, toNBPAccept B.numVertices, none⟩]
    else
      []

private def toNBPRank {n : Nat} (B : SyntacticBP n) (w : Fin (B.numVertices + 1)) : Nat :=
  if h : w.val < B.numVertices then B.rank ⟨w.val, h⟩ + 1 else 0

/-- Embed a deterministic `SyntacticBP` into a `SyntacticNBP` of size `B.numVertices + 1`,
preserving both exact semantics and the syntactic read-`k` bound. -/
@[reducible] def SyntacticBP.toNBP {n : Nat} (B : SyntacticBP n) : SyntacticNBP n where
  numVertices := B.numVertices + 1
  start := toNBPVertex B.start
  accept := toNBPAccept B.numVertices
  edges := detEdgeList B
  rank := toNBPRank B
  rank_lt := by
    intro e he
    simp only [detEdgeList, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨u, hu⟩
    by_cases hs : B.isSink u = false
    · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp only [toNBPRank, toNBPVertex, Fin.eta, Fin.isLt, ↓reduceDIte]
        have := B.rank_lt u false hs
        omega
      · simp only [toNBPRank, toNBPVertex, Fin.eta, Fin.isLt, ↓reduceDIte]
        have := B.rank_lt u true hs
        omega
    · have hst : B.isSink u = true := Bool.eq_true_of_not_eq_false hs
      simp only [hst, Bool.true_eq_false, ↓reduceIte] at hu
      by_cases ho : B.out u = true
      · simp only [ho, ↓reduceIte, List.mem_singleton] at hu
        subst hu
        simp [toNBPRank, toNBPVertex, toNBPAccept]
      · simp [ho] at hu

private theorem detEdge_mem_iff {n : Nat} (B : SyntacticBP n)
    (e : NBPEdge (B.numVertices + 1) n) :
    e ∈ B.toNBP.edges ↔
      (∃ u : Fin B.numVertices, B.isSink u = false ∧ e.src = toNBPVertex u ∧
        ((e.dst = toNBPVertex (B.next u false) ∧ e.label = some (B.var u, false)) ∨
         (e.dst = toNBPVertex (B.next u true) ∧ e.label = some (B.var u, true)))) ∨
      (∃ u : Fin B.numVertices, B.isSink u = true ∧ B.out u = true ∧
        e.src = toNBPVertex u ∧ e.dst = toNBPAccept B.numVertices ∧ e.label = none) := by
  constructor
  · intro he
    simp only [SyntacticBP.toNBP, detEdgeList, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨u, hu⟩
    by_cases hs : B.isSink u = false
    · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
      left
      refine ⟨u, hs, ?_⟩
      rcases hu with rfl | rfl <;> simp
    · have hst : B.isSink u = true := Bool.eq_true_of_not_eq_false hs
      simp only [hst, Bool.true_eq_false, ↓reduceIte] at hu
      by_cases ho : B.out u = true
      · right
        simp only [ho, ↓reduceIte, List.mem_singleton] at hu
        subst hu
        exact ⟨u, hst, ho, rfl, rfl, rfl⟩
      · simp [ho] at hu
  · rintro (⟨u, hs, hsrc, hd⟩ | ⟨u, hs, ho, hsrc, hdst, hlab⟩)
    · simp only [SyntacticBP.toNBP, detEdgeList, List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨u, ?_⟩
      simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rcases hd with ⟨hdst, hlab⟩ | ⟨hdst, hlab⟩
      · left; cases e; simp only at hsrc hdst hlab; subst hsrc hdst hlab; rfl
      · right; cases e; simp only at hsrc hdst hlab; subst hsrc hdst hlab; rfl
    · simp only [SyntacticBP.toNBP, detEdgeList, List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨u, ?_⟩
      simp only [hs, Bool.true_eq_false, ↓reduceIte, ho, List.mem_singleton]
      cases e; simp only at hsrc hdst hlab; subst hsrc hdst hlab; rfl

private theorem toNBP_walk_lift {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    ∀ u w tr, IsNBPWalk B.toNBP u w tr →
      (∀ u' : Fin B.numVertices, u = toNBPVertex u' →
        (∃ w' dtr, w = toNBPVertex w' ∧ DetWalk B u' w' dtr ∧
          detWalkVars dtr = nbpWalkVars tr ∧
          (DetWalkConsistent x dtr ↔ NBPTraceConsistent x tr)) ∨
        (w = toNBPAccept B.numVertices ∧
          ∃ s dtr, DetWalk B u' s dtr ∧ B.isSink s = true ∧ B.out s = true ∧
            detWalkVars dtr = nbpWalkVars tr ∧
            (DetWalkConsistent x dtr ↔ NBPTraceConsistent x tr))) ∧
      (u = toNBPAccept B.numVertices → w = toNBPAccept B.numVertices ∧ tr = []) := by
  intro u w tr hw
  induction hw with
  | nil a =>
      constructor
      · intro u' hu'
        left
        refine ⟨u', [], hu', DetWalk.nil u', rfl, ?_⟩
        simp [DetWalkConsistent, NBPTraceConsistent]
      · intro ha
        exact ⟨ha, rfl⟩
  | @cons e w rest he hRest ih =>
      have hEdge := (detEdge_mem_iff B e).mp he
      constructor
      · intro u' hu'
        rcases hEdge with ⟨s', hs, hsrc, hbr⟩ | ⟨s', hs, ho, hsrc, hdst, hlab⟩
        · have hBranch : ∃ b : Bool, e.dst = toNBPVertex (B.next s' b) ∧
              e.label = some (B.var s', b) := by
            rcases hbr with ⟨hd, hl⟩ | ⟨hd, hl⟩
            · exact ⟨false, hd, hl⟩
            · exact ⟨true, hd, hl⟩
          rcases hBranch with ⟨b, hdst, hlab⟩
          have huEq : s' = u' := by
            apply Fin.ext
            have := congrArg Fin.val (hsrc.symm.trans hu')
            simpa [toNBPVertex] using this
          subst huEq
          rcases ih.1 (B.next s' b) hdst with
            ⟨w', dtr, hw', hdWalk, hVars, hCons⟩ |
            ⟨hw', s, dtr, hdWalk, hSink, hOut, hVars, hCons⟩
          · left
            refine ⟨w', (s', b, B.var s') :: dtr, hw',
              DetWalk.step b hs rfl hdWalk, ?_, ?_⟩
            · dsimp [detWalkVars, nbpWalkVars] at hVars ⊢
              rw [List.filterMap_cons, hlab, Option.map_some]
              simpa [List.map_cons] using congrArg (B.var s' :: ·) hVars
            · constructor
              · intro hc e0 he0 v0 b0 hl0
                simp only [List.mem_cons] at he0
                rcases he0 with rfl | he0
                · rw [hlab] at hl0
                  cases hl0
                  exact hc (s', b, B.var s') (by simp)
                · exact (hCons.mp (fun t ht => hc t (by simp [ht]))) e0 he0 v0 b0 hl0
              · intro hc e0 he0
                simp only [List.mem_cons] at he0
                rcases he0 with rfl | he0
                · exact hc e (by simp) (B.var s') b hlab
                · exact (hCons.mpr (fun t ht => hc t (by simp [ht]))) e0 he0
          · right
            refine ⟨hw', s, (s', b, B.var s') :: dtr,
              DetWalk.step b hs rfl hdWalk, hSink, hOut, ?_, ?_⟩
            · dsimp [detWalkVars, nbpWalkVars] at hVars ⊢
              rw [List.filterMap_cons, hlab, Option.map_some]
              simpa [List.map_cons] using congrArg (B.var s' :: ·) hVars
            · constructor
              · intro hc e0 he0 v0 b0 hl0
                simp only [List.mem_cons] at he0
                rcases he0 with rfl | he0
                · rw [hlab] at hl0
                  cases hl0
                  exact hc (s', b, B.var s') (by simp)
                · exact (hCons.mp (fun t ht => hc t (by simp [ht]))) e0 he0 v0 b0 hl0
              · intro hc e0 he0
                simp only [List.mem_cons] at he0
                rcases he0 with rfl | he0
                · exact hc e (by simp) (B.var s') b hlab
                · exact (hCons.mpr (fun t ht => hc t (by simp [ht]))) e0 he0
        · have huEq : s' = u' := by
            apply Fin.ext
            have := congrArg Fin.val (hsrc.symm.trans hu')
            simpa [toNBPVertex] using this
          subst huEq
          rcases ih.2 hdst with ⟨hwEq, hRestNil⟩
          subst hRestNil
          right
          refine ⟨hwEq, s', [], DetWalk.nil s', hs, ho, ?_, ?_⟩
          · simp [detWalkVars, nbpWalkVars, hlab]
          · constructor
            · intro _ e0 he0 v0 b0 hl0
              simp only [List.mem_singleton] at he0
              subst he0
              rw [hlab] at hl0
              cases hl0
            · intro _ e0 he0
              simp at he0
      · intro hAcc
        exfalso
        rcases hEdge with ⟨s', _, hsrc, _⟩ | ⟨s', _, _, hsrc, _⟩
        · have := congrArg Fin.val (hsrc.symm.trans hAcc)
          simp [toNBPVertex, toNBPAccept] at this
          omega
        · have := congrArg Fin.val (hsrc.symm.trans hAcc)
          simp [toNBPVertex, toNBPAccept] at this
          omega

/-- Exact preservation of syntactic read-`k` under `SyntacticBP.toNBP`. -/
theorem SyntacticBP.toNBP_isReadK {n k : Nat} {B : SyntacticBP n} (hk : B.IsReadK k) :
    B.toNBP.IsReadK k := by
  intro u w tr hw v
  by_cases hu : u.val < B.numVertices
  · have hEq : u = toNBPVertex ⟨u.val, hu⟩ := by ext; rfl
    rcases (toNBP_walk_lift B (fun _ => false) u w tr hw).1 ⟨u.val, hu⟩ hEq with
      ⟨w', dtr, _, hdWalk, hVars, _⟩ | ⟨_, s, dtr, hdWalk, _, _, hVars, _⟩
    · rw [← hVars]
      exact hk ⟨u.val, hu⟩ w' dtr hdWalk v
    · rw [← hVars]
      exact hk ⟨u.val, hu⟩ s dtr hdWalk v
  · have huAcc : u = toNBPAccept B.numVertices := by
      ext
      have hLt : u.val < B.numVertices + 1 := u.isLt
      simp only [toNBPAccept]
      omega
    rcases (toNBP_walk_lift B (fun _ => false) u w tr hw).2 huAcc with ⟨_, rfl⟩
    simp [nbpWalkVars]

private theorem detWalk_to_nbpWalk {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    ∀ u w dtr, DetWalk B u w dtr → DetWalkConsistent x dtr →
      ∃ tr : List (NBPEdge B.toNBP.numVertices n),
        IsNBPWalk B.toNBP (toNBPVertex u) (toNBPVertex w) tr ∧ NBPTraceConsistent x tr := by
  intro u w dtr hd hc
  induction hd with
  | nil u =>
      exact ⟨[], IsNBPWalk.nil _, fun _ h => by simp at h⟩
  | @step u v w b hNonSink hv rest hRest ih =>
      have hbx : x (B.var u) = b := hc (u, b, B.var u) (by simp)
      have hcRest : DetWalkConsistent x rest := fun e he => hc e (by simp [he])
      rcases ih hcRest with ⟨tr, hWalk, hCons⟩
      let e : NBPEdge B.toNBP.numVertices n :=
        ⟨toNBPVertex u, toNBPVertex v, some (B.var u, b)⟩
      have heMem : e ∈ B.toNBP.edges := by
        rw [detEdge_mem_iff]
        left
        refine ⟨u, hNonSink, rfl, ?_⟩
        cases b
        · left; exact ⟨by simp [e, hv], rfl⟩
        · right; exact ⟨by simp [e, hv], rfl⟩
      refine ⟨e :: tr, IsNBPWalk.cons heMem hWalk, ?_⟩
      intro e0 he0 v0 b0 hl0
      simp only [List.mem_cons] at he0
      rcases he0 with rfl | he0
      · simp only [e] at hl0
        cases hl0
        exact hbx
      · exact hCons e0 he0 v0 b0 hl0

/-- Exact semantic preservation under `SyntacticBP.toNBP`. -/
theorem SyntacticBP.toNBP_eval_iff {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    B.toNBP.eval x ↔ B.eval x = true := by
  constructor
  · rintro ⟨tr, hw, hc⟩
    rcases (toNBP_walk_lift B x B.toNBP.start B.toNBP.accept tr hw).1 B.start rfl with
      ⟨w', dtr, hwEq, _, _, _⟩ | ⟨_, s, dtr, hdWalk, hSink, hOut, _, hCons⟩
    · exfalso
      have hVal := congrArg Fin.val hwEq
      change (toNBPAccept B.numVertices).val = (toNBPVertex w').val at hVal
      simp [toNBPVertex, toNBPAccept] at hVal
      have := w'.isLt
      omega
    · have hdc := hCons.mpr hc
      have hev := DetWalk.evalFrom_eq x hdWalk hdc
      rw [SyntacticBP.eval, hev, SyntacticBP.evalFrom_sink B x hSink, hOut]
  · intro hEval
    have hSpec := B.runTraceFrom_spec x B.start
    rcases hSpec with ⟨hdWalk, hdCons, hSink, hOutEq⟩
    have hOutTrue : B.out (B.runSinkFrom x B.start) = true := by
      rw [← hOutEq]
      exact hEval
    rcases detWalk_to_nbpWalk B x B.start (B.runSinkFrom x B.start)
      (B.runTraceFrom x B.start) hdWalk hdCons with ⟨tr, hWalk, hCons⟩
    let eFinal : NBPEdge B.toNBP.numVertices n :=
      ⟨toNBPVertex (B.runSinkFrom x B.start), toNBPAccept B.numVertices, none⟩
    have heFinal : eFinal ∈ B.toNBP.edges := by
      rw [detEdge_mem_iff]
      right
      exact ⟨B.runSinkFrom x B.start, hSink, hOutTrue, rfl, rfl, rfl⟩
    refine ⟨tr ++ [eFinal], IsNBPWalk.append hWalk (IsNBPWalk.cons heFinal (IsNBPWalk.nil _)), ?_⟩
    rw [nbpTraceConsistent_append]
    refine ⟨hCons, ?_⟩
    intro e0 he0 v0 b0 hl0
    simp only [List.mem_singleton] at he0
    subst he0
    simp [eFinal] at hl0

private theorem isNBPWalk_nil_inv {n : Nat} {P : SyntacticNBP n} {u w : Fin P.numVertices}
    (h : IsNBPWalk P u w []) : u = w := by
  cases h; rfl

private theorem isNBPWalk_cons_inv {n : Nat} {P : SyntacticNBP n}
    {u w : Fin P.numVertices} {e : NBPEdge P.numVertices n}
    {rest : List (NBPEdge P.numVertices n)} (h : IsNBPWalk P u w (e :: rest)) :
    e ∈ P.edges ∧ e.src = u ∧ IsNBPWalk P e.dst w rest := by
  cases h with
  | cons he hRest => exact ⟨he, rfl, hRest⟩

/-- Determinism along accepting `toNBP` paths: any two valid accepting traces from the same
vertex `u` consistent with `x` are identical. -/
theorem SyntacticBP.toNBP_accept_walk_unique {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    ∀ {u : Fin B.toNBP.numVertices} {t1 t2 : List (NBPEdge B.toNBP.numVertices n)},
      IsNBPWalk B.toNBP u B.toNBP.accept t1 →
      IsNBPWalk B.toNBP u B.toNBP.accept t2 →
      NBPTraceConsistent x t1 → NBPTraceConsistent x t2 → t1 = t2
  | _, [], [], _, _, _, _ => rfl
  | _, [], e2 :: _, h1, h2, _, _ => by
      have hu := isNBPWalk_nil_inv h1
      rcases isNBPWalk_cons_inv h2 with ⟨he2, hsrc2, _⟩
      exfalso
      rcases (detEdge_mem_iff B e2).mp he2 with ⟨s, _, hsrc, _⟩ | ⟨s, _, _, hsrc, _⟩
      · have hVal := congrArg Fin.val (hsrc.symm.trans (hsrc2.trans hu))
        change (toNBPVertex s).val = (toNBPAccept B.numVertices).val at hVal
        simp [toNBPVertex, toNBPAccept] at hVal
        have := s.isLt; omega
      · have hVal := congrArg Fin.val (hsrc.symm.trans (hsrc2.trans hu))
        change (toNBPVertex s).val = (toNBPAccept B.numVertices).val at hVal
        simp [toNBPVertex, toNBPAccept] at hVal
        have := s.isLt; omega
  | _, e1 :: _, [], h1, h2, _, _ => by
      have hu := isNBPWalk_nil_inv h2
      rcases isNBPWalk_cons_inv h1 with ⟨he1, hsrc1, _⟩
      exfalso
      rcases (detEdge_mem_iff B e1).mp he1 with ⟨s, _, hsrc, _⟩ | ⟨s, _, _, hsrc, _⟩
      · have hVal := congrArg Fin.val (hsrc.symm.trans (hsrc1.trans hu))
        change (toNBPVertex s).val = (toNBPAccept B.numVertices).val at hVal
        simp [toNBPVertex, toNBPAccept] at hVal
        have := s.isLt; omega
      · have hVal := congrArg Fin.val (hsrc.symm.trans (hsrc1.trans hu))
        change (toNBPVertex s).val = (toNBPAccept B.numVertices).val at hVal
        simp [toNBPVertex, toNBPAccept] at hVal
        have := s.isLt; omega
  | _, e1 :: r1, e2 :: r2, h1, h2, hc1, hc2 => by
      rcases isNBPWalk_cons_inv h1 with ⟨he1, hsrc1, hRest1⟩
      rcases isNBPWalk_cons_inv h2 with ⟨he2, hsrc2, hRest2⟩
      have hEqSrc : e1.src = e2.src := hsrc1.trans hsrc2.symm
      have hEdgeEq : e1 = e2 := by
        rcases (detEdge_mem_iff B e1).mp he1 with
          ⟨s1, hs1, hsrc1', hd1⟩ | ⟨s1, hs1, _, hsrc1', hdst1, hlab1⟩ <;>
        rcases (detEdge_mem_iff B e2).mp he2 with
          ⟨s2, hs2, hsrc2', hd2⟩ | ⟨s2, hs2, _, hsrc2', hdst2, hlab2⟩
        · have hsEq : s1 = s2 := Fin.ext (by
            have hv := congrArg Fin.val (hsrc1'.symm.trans (hEqSrc.trans hsrc2'))
            simpa [toNBPVertex] using hv)
          subst hsEq
          have hb1 : ∃ b1, e1.dst = toNBPVertex (B.next s1 b1) ∧
              e1.label = some (B.var s1, b1) := by
            rcases hd1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨_, a, b⟩
          have hb2 : ∃ b2, e2.dst = toNBPVertex (B.next s1 b2) ∧
              e2.label = some (B.var s1, b2) := by
            rcases hd2 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨_, a, b⟩
          rcases hb1 with ⟨b1, hdst1, hlab1⟩
          rcases hb2 with ⟨b2, hdst2, hlab2⟩
          have hx1 : x (B.var s1) = b1 := hc1 e1 (by simp) _ _ hlab1
          have hx2 : x (B.var s1) = b2 := hc2 e2 (by simp) _ _ hlab2
          have hbEq : b1 = b2 := hx1.symm.trans hx2
          subst hbEq
          cases e1; cases e2
          simp only at hsrc1' hsrc2' hdst1 hdst2 hlab1 hlab2
          have hsrc : _ := hsrc1'.trans hsrc2'.symm
          have hdst : _ := hdst1.trans hdst2.symm
          have hlab : _ := hlab1.trans hlab2.symm
          subst hsrc; subst hdst; subst hlab; rfl
        · have hsEq : s1 = s2 := Fin.ext (by
            have hv := congrArg Fin.val (hsrc1'.symm.trans (hEqSrc.trans hsrc2'))
            simpa [toNBPVertex] using hv)
          subst hsEq
          simp [hs1] at hs2
        · have hsEq : s1 = s2 := Fin.ext (by
            have hv := congrArg Fin.val (hsrc1'.symm.trans (hEqSrc.trans hsrc2'))
            simpa [toNBPVertex] using hv)
          subst hsEq
          simp [hs1] at hs2
        · have hsEq : s1 = s2 := Fin.ext (by
            have hv := congrArg Fin.val (hsrc1'.symm.trans (hEqSrc.trans hsrc2'))
            simpa [toNBPVertex] using hv)
          subst hsEq
          cases e1; cases e2
          simp only at hsrc1' hsrc2' hdst1 hdst2 hlab1 hlab2
          have hsrc : _ := hsrc1'.trans hsrc2'.symm
          have hdst : _ := hdst1.trans hdst2.symm
          have hlab : _ := hlab1.trans hlab2.symm
          subst hsrc; subst hdst; subst hlab; rfl
      have hc1' : NBPTraceConsistent x r1 := fun e he => hc1 e (by simp [he])
      have hc2' : NBPTraceConsistent x r2 := fun e he => hc2 e (by simp [he])
      have hrEq : r1 = r2 := by
        rw [hEdgeEq] at hRest1
        exact SyntacticBP.toNBP_accept_walk_unique B x hRest1 hRest2 hc1' hc2'
      rw [hEdgeEq, hrEq]

/-! ## Section 3: Probabilistic Syntactic Read-k Branching Programs & Yao Averaging -/

/-- Node kind in a probabilistic branching program: terminal sink, variable query, or fair
coin flip. -/
inductive BPBPNodeKind (numVertices n : Nat) where
  -- Terminal output sink.
  | sink (out : Bool)
  -- Query variable `v` and transition to `d0` on `false` or `d1` on `true`.
  | query (v : Fin n) (d0 d1 : Fin numVertices)
  -- Uniform random coin flip transitioning with probability `1/2` each to `d0` or `d1`.
  | coin (d0 d1 : Fin numVertices)
  deriving DecidableEq, Repr

/-- A 2-sided bounded-error probabilistic branching program (`BPBP_k^ε`) represented as an
acyclic ranked DAG with query and fair coin-flip nodes. -/
structure SyntacticBPBP (n : Nat) where
  -- Number of vertices in the DAG.
  numVertices : Nat
  -- Distinguished initial vertex.
  start : Fin numVertices
  -- Node classification function.
  node : Fin numVertices → BPBPNodeKind numVertices n
  -- Acyclic topological rank strictly decreasing along every non-sink outgoing edge.
  rank : Fin numVertices → Nat
  -- Rank decreases strictly across every `query` child.
  rank_query_lt : ∀ u v d0 d1, node u = .query v d0 d1 →
    rank d0 < rank u ∧ rank d1 < rank u
  -- Rank decreases strictly across every `coin` child.
  rank_coin_lt : ∀ u d0 d1, node u = .coin d0 d1 →
    rank d0 < rank u ∧ rank d1 < rank u

/-- Vertex count of a probabilistic branching program. -/
def SyntacticBPBP.size {n : Nat} (P : SyntacticBPBP n) : Nat := P.numVertices

/-- Exact rational acceptance probability of `P` starting from vertex `u` on input `x`. -/
def SyntacticBPBP.evalProbFrom {n : Nat} (P : SyntacticBPBP n) (x : BoolInput n)
    (u : Fin P.numVertices) : ℚ :=
  match h : P.node u with
  | .sink b => if b then 1 else 0
  | .query v d0 d1 =>
      have hlt := P.rank_query_lt u v d0 d1 h
      have _ : P.rank d0 < P.rank u := hlt.1
      have _ : P.rank d1 < P.rank u := hlt.2
      if x v then P.evalProbFrom x d1 else P.evalProbFrom x d0
  | .coin d0 d1 =>
      have hlt := P.rank_coin_lt u d0 d1 h
      have _ : P.rank d0 < P.rank u := hlt.1
      have _ : P.rank d1 < P.rank u := hlt.2
      (P.evalProbFrom x d0 + P.evalProbFrom x d1) / 2
termination_by P.rank u

/-- Exact rational acceptance probability of `P` from `P.start` on input `x`. -/
def SyntacticBPBP.evalProb {n : Nat} (P : SyntacticBPBP n) (x : BoolInput n) : ℚ :=
  P.evalProbFrom x P.start

/-- Unfolding lemma for `SyntacticBPBP.evalProbFrom` on a sink node. -/
theorem SyntacticBPBP.evalProbFrom_sink {n : Nat} (P : SyntacticBPBP n) (x : BoolInput n)
    {u : Fin P.numVertices} {b : Bool} (hu : P.node u = .sink b) :
    P.evalProbFrom x u = if b then 1 else 0 := by
  conv_lhs => unfold SyntacticBPBP.evalProbFrom
  split <;> simp_all

/-- Unfolding lemma for `SyntacticBPBP.evalProbFrom` on a query node. -/
theorem SyntacticBPBP.evalProbFrom_query {n : Nat} (P : SyntacticBPBP n) (x : BoolInput n)
    {u : Fin P.numVertices} {v : Fin n} {d0 d1 : Fin P.numVertices}
    (hu : P.node u = .query v d0 d1) :
    P.evalProbFrom x u = if x v then P.evalProbFrom x d1 else P.evalProbFrom x d0 := by
  conv_lhs => unfold SyntacticBPBP.evalProbFrom
  split <;> simp_all

/-- Unfolding lemma for `SyntacticBPBP.evalProbFrom` on a coin node. -/
theorem SyntacticBPBP.evalProbFrom_coin {n : Nat} (P : SyntacticBPBP n) (x : BoolInput n)
    {u d0 d1 : Fin P.numVertices} (hu : P.node u = .coin d0 d1) :
    P.evalProbFrom x u = (P.evalProbFrom x d0 + P.evalProbFrom x d1) / 2 := by
  conv_lhs => unfold SyntacticBPBP.evalProbFrom
  split <;> simp_all

/-- Probability `evalProbFrom` always lies in `[0, 1]`. -/
theorem SyntacticBPBP.evalProbFrom_bounds {n : Nat} (P : SyntacticBPBP n) (x : BoolInput n)
    (u : Fin P.numVertices) :
    0 ≤ P.evalProbFrom x u ∧ P.evalProbFrom x u ≤ 1 := by
  cases h : P.node u with
  | sink b =>
      rw [P.evalProbFrom_sink x h]
      cases b <;> norm_num
  | query v d0 d1 =>
      have hlt := P.rank_query_lt u v d0 d1 h
      have _ := hlt.1; have _ := hlt.2
      have h0 := P.evalProbFrom_bounds x d0
      have h1 := P.evalProbFrom_bounds x d1
      rw [P.evalProbFrom_query x h]
      cases x v <;> simp [h0, h1]
  | coin d0 d1 =>
      have hlt := P.rank_coin_lt u d0 d1 h
      have _ := hlt.1; have _ := hlt.2
      have h0 := P.evalProbFrom_bounds x d0
      have h1 := P.evalProbFrom_bounds x d1
      rw [P.evalProbFrom_coin x h]
      constructor <;> linarith
termination_by P.rank u

/-- Predicate asserting that `P` computes `f` with two-sided error at most `ε`. -/
def SyntacticBPBP.ComputesWithError {n : Nat} (P : SyntacticBPBP n)
    (f : BoolInput n → Bool) (ε : ℚ) : Prop :=
  ∀ x, (f x = true → 1 - ε ≤ P.evalProb x) ∧ (f x = false → P.evalProb x ≤ ε)

/-- A syntactic walk in a probabilistic branching program, recording `(vertex, branch, optVar)`
at every query (`some v`) and coin (`none`) step. -/
inductive BPBPWalk {n : Nat} (P : SyntacticBPBP n) :
    Fin P.numVertices → Fin P.numVertices →
      List (Fin P.numVertices × Bool × Option (Fin n)) → Prop where
  -- Empty walk at `u`.
  | nil (u : Fin P.numVertices) : BPBPWalk P u u []
  -- Query edge from a `query` vertex.
  | queryStep {u w : Fin P.numVertices} {v : Fin n} {d0 d1 : Fin P.numVertices} (b : Bool)
      (hNode : P.node u = .query v d0 d1) {rest}
      (hRest : BPBPWalk P (if b then d1 else d0) w rest) :
      BPBPWalk P u w ((u, b, some v) :: rest)
  -- Coin-flip edge from a `coin` vertex.
  | coinStep {u w d0 d1 : Fin P.numVertices} (b : Bool)
      (hNode : P.node u = .coin d0 d1) {rest}
      (hRest : BPBPWalk P (if b then d1 else d0) w rest) :
      BPBPWalk P u w ((u, b, none) :: rest)

/-- Variable indices queried along a `BPBPWalk`. -/
def bpbpWalkVars {numV n : Nat} (tr : List (Fin numV × Bool × Option (Fin n))) : List (Fin n) :=
  tr.filterMap (fun e => e.2.2)

/-- Concatenation of two `BPBPWalk`s. -/
theorem BPBPWalk.append {n : Nat} {P : SyntacticBPBP n} {u v w : Fin P.numVertices}
    {t1 t2 : List (Fin P.numVertices × Bool × Option (Fin n))}
    (h1 : BPBPWalk P u v t1) (h2 : BPBPWalk P v w t2) :
    BPBPWalk P u w (t1 ++ t2) := by
  induction h1 with
  | nil _ => simpa using h2
  | queryStep b hNode _ ih => exact BPBPWalk.queryStep b hNode (ih h2)
  | coinStep b hNode _ ih => exact BPBPWalk.coinStep b hNode (ih h2)

/-- Additivity of queried-variable counts along `BPBPWalk` concatenation. -/
theorem count_bpbpWalkVars_append {numV n : Nat}
    (t1 t2 : List (Fin numV × Bool × Option (Fin n))) (v : Fin n) :
    (bpbpWalkVars (t1 ++ t2)).count v =
      (bpbpWalkVars t1).count v + (bpbpWalkVars t2).count v := by
  simp [bpbpWalkVars, List.filterMap_append, List.count_append]

/-- Syntactic read-`k` predicate for probabilistic branching programs: every syntactic walk
(across all query and coin choices) reads each variable at most `k` times. -/
def SyntacticBPBP.IsReadK {n : Nat} (P : SyntacticBPBP n) (k : Nat) : Prop :=
  ∀ u w tr, BPBPWalk P u w tr → ∀ v : Fin n, (bpbpWalkVars tr).count v ≤ k

private def coinChild {n : Nat} (P : SyntacticBPBP n) (ω : Fin P.numVertices → Bool)
    (u : Fin P.numVertices) : Option { v : Fin P.numVertices // P.rank v < P.rank u } :=
  match h : P.node u with
  | .coin d0 d1 =>
      let hlt := P.rank_coin_lt u d0 d1 h
      if ω u then some ⟨d1, hlt.2⟩ else some ⟨d0, hlt.1⟩
  | _ => none

/-- Shortcut any chain of coin nodes from `u` according to coin vector `ω`, returning the first
reached `sink` or `query` node together with the coin-only prefix walk witness. -/
def skipCoin {n : Nat} (P : SyntacticBPBP n) (ω : Fin P.numVertices → Bool)
    (u : Fin P.numVertices) : Fin P.numVertices :=
  match coinChild P ω u with
  | some ⟨v, hv⟩ =>
      have _ : P.rank v < P.rank u := hv
      skipCoin P ω v
  | none => u
termination_by P.rank u

private theorem skipCoin_coin {n : Nat} (P : SyntacticBPBP n) (ω : Fin P.numVertices → Bool)
    {u d0 d1 : Fin P.numVertices} (h : P.node u = .coin d0 d1) :
    skipCoin P ω u = skipCoin P ω (if ω u then d1 else d0) := by
  have hc : ∃ hv, coinChild P ω u = some ⟨if ω u then d1 else d0, hv⟩ := by
    cases hω : ω u
    · refine ⟨(P.rank_coin_lt u d0 d1 h).1, ?_⟩
      unfold coinChild
      split
      · rename_i heq
        rw [h] at heq
        cases heq
        simp [hω]
      · rename_i hne
        exact absurd h (hne d0 d1)
    · refine ⟨(P.rank_coin_lt u d0 d1 h).2, ?_⟩
      unfold coinChild
      split
      · rename_i heq
        rw [h] at heq
        cases heq
        simp [hω]
      · rename_i hne
        exact absurd h (hne d0 d1)
  rcases hc with ⟨hv, hEq⟩
  conv_lhs => unfold skipCoin
  split <;> simp_all

private theorem skipCoin_sink {n : Nat} (P : SyntacticBPBP n) (ω : Fin P.numVertices → Bool)
    {u : Fin P.numVertices} {b : Bool} (h : P.node u = .sink b) :
    skipCoin P ω u = u := by
  have hc : coinChild P ω u = none := by
    unfold coinChild
    split <;> simp_all
  conv_lhs => unfold skipCoin
  split <;> simp_all

private theorem skipCoin_query {n : Nat} (P : SyntacticBPBP n) (ω : Fin P.numVertices → Bool)
    {u : Fin P.numVertices} {v : Fin n} {d0 d1 : Fin P.numVertices}
    (h : P.node u = .query v d0 d1) :
    skipCoin P ω u = u := by
  have hc : coinChild P ω u = none := by
    unfold coinChild
    split <;> simp_all
  conv_lhs => unfold skipCoin
  split <;> simp_all

private theorem skipCoin_spec {n : Nat} (P : SyntacticBPBP n) (ω : Fin P.numVertices → Bool)
    (u : Fin P.numVertices) :
    P.rank (skipCoin P ω u) ≤ P.rank u ∧
      (∀ d0 d1, P.node (skipCoin P ω u) ≠ .coin d0 d1) ∧
      (∃ tr, BPBPWalk P u (skipCoin P ω u) tr ∧ bpbpWalkVars tr = []) := by
  cases h : P.node u with
  | coin d0 d1 =>
      have hlt := P.rank_coin_lt u d0 d1 h
      have hltb : P.rank (if ω u then d1 else d0) < P.rank u := by
        cases ω u <;> simp [hlt]
      have ih := skipCoin_spec P ω (if ω u then d1 else d0)
      rcases ih with ⟨hle, hNoCoin, tr, hw, hv⟩
      have hUnf := skipCoin_coin P ω h
      refine ⟨?_, ?_, ?_⟩
      · rw [hUnf]; omega
      · rw [hUnf]; exact hNoCoin
      · refine ⟨(u, ω u, none) :: tr, ?_, ?_⟩
        · rw [hUnf]; exact BPBPWalk.coinStep (ω u) h hw
        · simpa [bpbpWalkVars] using hv
  | sink b =>
      have hUnf := skipCoin_sink P ω h
      refine ⟨by rw [hUnf], ?_, [], by rw [hUnf]; exact BPBPWalk.nil u, rfl⟩
      intro d0 d1; rw [hUnf, h]; simp
  | query v d0 d1 =>
      have hUnf := skipCoin_query P ω h
      refine ⟨by rw [hUnf], ?_, [], by rw [hUnf]; exact BPBPWalk.nil u, rfl⟩
      intro c0 c1; rw [hUnf, h]; simp
termination_by P.rank u

/-- Collapse all coin nodes in `P` using a fixed random vector `ω : Fin P.numVertices → Bool`,
producing a deterministic `SyntacticBP n` of the exact same vertex count `P.numVertices`. -/
def SyntacticBPBP.collapseCoins {n : Nat} (P : SyntacticBPBP n) (hn : 0 < n)
    (ω : Fin P.numVertices → Bool) : SyntacticBP n where
  numVertices := P.numVertices
  start := skipCoin P ω P.start
  isSink := fun u => match P.node u with
    | .query _ _ _ => false
    | _ => true
  var := fun u => match P.node u with
    | .query v _ _ => v
    | _ => ⟨0, hn⟩
  next := fun u b => match P.node u with
    | .query _ d0 d1 => skipCoin P ω (if b then d1 else d0)
    | _ => u
  out := fun u => match P.node u with
    | .sink b => b
    | _ => false
  rank := P.rank
  rank_lt := by
    intro u b hNonSink
    cases h : P.node u with
    | sink _ => simp [h] at hNonSink
    | coin _ _ => simp [h] at hNonSink
    | query v d0 d1 =>
        dsimp only
        have hlt := P.rank_query_lt u v d0 d1 h
        have hSc := (skipCoin_spec P ω (if b then d1 else d0)).1
        have hChild : P.rank (if b then d1 else d0) < P.rank u := by
          cases b <;> simp [hlt]
        omega

/-- Coin collapse preserves syntactic read-`k` for every outcome `ω`. -/
theorem SyntacticBPBP.collapseCoins_isReadK {n k : Nat} (P : SyntacticBPBP n) (hn : 0 < n)
    (ω : Fin P.numVertices → Bool) (hk : P.IsReadK k) :
    (P.collapseCoins hn ω).IsReadK k := by
  intro u w tr hw v
  have hLift : ∃ ptr, BPBPWalk P u w ptr ∧ detWalkVars tr = bpbpWalkVars ptr := by
    induction hw with
    | nil a => exact ⟨[], BPBPWalk.nil a, rfl⟩
    | @step a c w b hNonSink hc rest hRest ih =>
        rcases ih with ⟨ptr, hpWalk, hpVars⟩
        have hNode : ∃ qv d0 d1, P.node a = .query qv d0 d1 := by
          dsimp [SyntacticBPBP.collapseCoins] at hNonSink
          cases h : P.node a with
          | sink _ => simp [h] at hNonSink
          | coin _ _ => simp [h] at hNonSink
          | query qv d0 d1 => exact ⟨qv, d0, d1, rfl⟩
        rcases hNode with ⟨qv, d0, d1, ha⟩
        have hVar : (P.collapseCoins hn ω).var a = qv := by
          simp [SyntacticBPBP.collapseCoins, ha]
        have hcEq : c = skipCoin P ω (if b then d1 else d0) := by
          rw [hc]
          simp [SyntacticBPBP.collapseCoins, ha]
        have hSc := (skipCoin_spec P ω (if b then d1 else d0)).2.2
        rcases hSc with ⟨ctr, hcWalk, hcVars⟩
        rw [← hcEq] at hcWalk
        refine ⟨(a, b, some qv) :: (ctr ++ ptr),
          BPBPWalk.queryStep b ha (BPBPWalk.append hcWalk hpWalk), ?_⟩
        simp only [detWalkVars, bpbpWalkVars, List.map_cons, List.filterMap_cons,
          List.filterMap_append, hVar]
        change qv :: detWalkVars rest = qv :: (bpbpWalkVars ctr ++ bpbpWalkVars ptr)
        rw [hcVars, hpVars, List.nil_append]
  rcases hLift with ⟨ptr, hpWalk, hpVars⟩
  rw [hpVars]
  exact hk u w ptr hpWalk v

private theorem skipCoin_indep {n : Nat} (P : SyntacticBPBP n) (hn : 0 < n)
    (x : BoolInput n) :
    ∀ m u ω1 ω2, P.rank u ≤ m →
      (∀ z : Fin P.numVertices, P.rank z ≤ m → ω1 z = ω2 z) →
      skipCoin P ω1 u = skipCoin P ω2 u ∧
        (P.collapseCoins hn ω1).evalFrom x (skipCoin P ω1 u) =
          (P.collapseCoins hn ω2).evalFrom x (skipCoin P ω2 u) := by
  intro m
  induction m with
  | zero =>
      intro u ω1 ω2 hu hAgree
      have hRank0 : P.rank u = 0 := Nat.eq_zero_of_le_zero hu
      have hSink : ∃ b, P.node u = .sink b := by
        cases h : P.node u with
        | sink b => exact ⟨b, rfl⟩
        | query v d0 d1 =>
            have hlt := (P.rank_query_lt u v d0 d1 h).1
            omega
        | coin d0 d1 =>
            have hlt := (P.rank_coin_lt u d0 d1 h).1
            omega
      rcases hSink with ⟨b, hb⟩
      have hs1 := skipCoin_sink P ω1 hb
      have hs2 := skipCoin_sink P ω2 hb
      have hSinkC : ∀ ω, (P.collapseCoins hn ω).isSink u = true := by
        intro ω; simp [SyntacticBPBP.collapseCoins, hb]
      refine ⟨by rw [hs1, hs2], ?_⟩
      rw [hs1, hs2, SyntacticBP.evalFrom_sink _ x (hSinkC ω1),
        SyntacticBP.evalFrom_sink _ x (hSinkC ω2)]
      simp [SyntacticBPBP.collapseCoins, hb]
  | succ m ih =>
      intro u ω1 ω2 hu hAgree
      cases h : P.node u with
      | sink b =>
          have hs1 := skipCoin_sink P ω1 h
          have hs2 := skipCoin_sink P ω2 h
          have hSinkC : ∀ ω, (P.collapseCoins hn ω).isSink u = true := by
            intro ω; simp [SyntacticBPBP.collapseCoins, h]
          refine ⟨by rw [hs1, hs2], ?_⟩
          rw [hs1, hs2, SyntacticBP.evalFrom_sink _ x (hSinkC ω1),
            SyntacticBP.evalFrom_sink _ x (hSinkC ω2)]
          simp [SyntacticBPBP.collapseCoins, h]
      | coin d0 d1 =>
          have hlt := P.rank_coin_lt u d0 d1 h
          have hω : ω1 u = ω2 u := hAgree u hu
          let c := if ω1 u then d1 else d0
          have hcRank : P.rank c ≤ m := by
            dsimp [c]; cases ω1 u <;> simp <;> omega
          have hAgreeSub : ∀ z, P.rank z ≤ m → ω1 z = ω2 z :=
            fun z hz => hAgree z (Nat.le_succ_of_le hz)
          have hIH := ih c ω1 ω2 hcRank hAgreeSub
          have hs1 : skipCoin P ω1 u = skipCoin P ω1 c := skipCoin_coin P ω1 h
          have hs2 : skipCoin P ω2 u = skipCoin P ω2 c := by
            rw [skipCoin_coin P ω2 h, ← hω]
          rw [hs1, hs2]
          exact hIH
      | query v d0 d1 =>
          have hlt := P.rank_query_lt u v d0 d1 h
          have hs1 := skipCoin_query P ω1 h
          have hs2 := skipCoin_query P ω2 h
          have hNonSink : ∀ ω, (P.collapseCoins hn ω).isSink u = false := by
            intro ω; simp [SyntacticBPBP.collapseCoins, h]
          refine ⟨by rw [hs1, hs2], ?_⟩
          rw [hs1, hs2, SyntacticBP.evalFrom_step _ x (hNonSink ω1),
            SyntacticBP.evalFrom_step _ x (hNonSink ω2)]
          have hVar : ∀ ω, (P.collapseCoins hn ω).var u = v := by
            intro ω; simp [SyntacticBPBP.collapseCoins, h]
          have hNext : ∀ ω, (P.collapseCoins hn ω).next u (x v) =
              skipCoin P ω (if x v then d1 else d0) := by
            intro ω; simp [SyntacticBPBP.collapseCoins, h]
          rw [hVar ω1, hVar ω2, hNext ω1, hNext ω2]
          have hcRank : P.rank (if x v then d1 else d0) ≤ m := by
            cases x v <;> simp <;> omega
          exact (ih (if x v then d1 else d0) ω1 ω2 hcRank
            (fun z hz => hAgree z (Nat.le_succ_of_le hz))).2

private theorem sum_flip_half {m : Nat} (u : Fin m) (g : (Fin m → Bool) → ℚ)
    (hg : ∀ ω, g (Function.update ω u (!ω u)) = g ω) :
    (Finset.univ : Finset (Fin m → Bool)).sum (fun ω => g ω) =
      2 * (Finset.univ.filter (fun ω : Fin m → Bool => ω u = true)).sum (fun ω => g ω) := by
  have hSplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin m → Bool)) (fun ω => ω u = true) g
  have hSwap : (Finset.univ.filter (fun ω : Fin m → Bool => ¬ ω u = true)).sum (fun ω => g ω) =
      (Finset.univ.filter (fun ω : Fin m → Bool => ω u = true)).sum (fun ω => g ω) := by
    refine Finset.sum_bij (fun ω _ => Function.update ω u (!ω u)) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have hf : ω u = false := Bool.eq_false_of_not_eq_true hω
      simp [Function.update_self, hf]
    · intro ω1 _ ω2 _ hEq
      have hAt := congrFun hEq u
      simp only [Function.update_self] at hAt
      ext z
      by_cases hz : z = u
      · subst hz; cases h1 : ω1 z <;> cases h2 : ω2 z <;> simp_all
      · have hZ := congrFun hEq z
        simpa [Function.update_of_ne hz] using hZ
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine ⟨Function.update ω u (!ω u), ?_, ?_⟩
      · simp [Function.update_self, hω]
      · ext z
        by_cases hz : z = u
        · subst hz; simp [Function.update_self]
        · simp [Function.update_of_ne hz]
    · intro ω _
      exact (hg ω).symm
  rw [← hSplit, hSwap, two_mul]

private theorem sum_collapseCoins_evalFrom_eq {n : Nat} (P : SyntacticBPBP n) (hn : 0 < n)
    (x : BoolInput n) :
    ∀ m u, P.rank u ≤ m →
      (Finset.univ : Finset (Fin P.numVertices → Bool)).sum
        (fun ω => if (P.collapseCoins hn ω).evalFrom x (skipCoin P ω u) then (1 : ℚ) else 0) =
      (2 ^ P.numVertices : ℚ) * P.evalProbFrom x u := by
  intro m
  induction m with
  | zero =>
      intro u hu
      have hRank0 : P.rank u = 0 := Nat.eq_zero_of_le_zero hu
      have hSink : ∃ b, P.node u = .sink b := by
        cases h : P.node u with
        | sink b => exact ⟨b, rfl⟩
        | query v d0 d1 => have := (P.rank_query_lt u v d0 d1 h).1; omega
        | coin d0 d1 => have := (P.rank_coin_lt u d0 d1 h).1; omega
      rcases hSink with ⟨b, hb⟩
      rw [P.evalProbFrom_sink x hb]
      have hTerm : ∀ ω, (if (P.collapseCoins hn ω).evalFrom x (skipCoin P ω u)
          then (1 : ℚ) else 0) = if b then 1 else 0 := by
        intro ω
        have hs := skipCoin_sink P ω hb
        have hSc : (P.collapseCoins hn ω).isSink u = true := by
          simp [SyntacticBPBP.collapseCoins, hb]
        rw [hs, SyntacticBP.evalFrom_sink _ x hSc]
        simp [SyntacticBPBP.collapseCoins, hb]
      simp_rw [hTerm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp [nsmul_eq_mul, mul_comm]
  | succ m ih =>
      intro u hu
      cases h : P.node u with
      | sink b =>
          rw [P.evalProbFrom_sink x h]
          have hTerm : ∀ ω, (if (P.collapseCoins hn ω).evalFrom x (skipCoin P ω u)
              then (1 : ℚ) else 0) = if b then 1 else 0 := by
            intro ω
            have hs := skipCoin_sink P ω h
            have hSc : (P.collapseCoins hn ω).isSink u = true := by
              simp [SyntacticBPBP.collapseCoins, h]
            rw [hs, SyntacticBP.evalFrom_sink _ x hSc]
            simp [SyntacticBPBP.collapseCoins, h]
          simp_rw [hTerm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          simp [nsmul_eq_mul, mul_comm]
      | query v d0 d1 =>
          have hlt := P.rank_query_lt u v d0 d1 h
          have hTerm : ∀ ω, (P.collapseCoins hn ω).evalFrom x (skipCoin P ω u) =
              (P.collapseCoins hn ω).evalFrom x (skipCoin P ω (if x v then d1 else d0)) := by
            intro ω
            have hs := skipCoin_query P ω h
            have hNonSink : (P.collapseCoins hn ω).isSink u = false := by
              simp [SyntacticBPBP.collapseCoins, h]
            rw [hs, SyntacticBP.evalFrom_step _ x hNonSink]
            simp [SyntacticBPBP.collapseCoins, h]
          simp_rw [hTerm, P.evalProbFrom_query x h]
          cases hx : x v
          · simpa [hx] using ih d0 (by omega)
          · simpa [hx] using ih d1 (by omega)
      | coin d0 d1 =>
          have hlt := P.rank_coin_lt u d0 d1 h
          have hd0Rank : P.rank d0 ≤ m := by omega
          have hd1Rank : P.rank d1 ≤ m := by omega
          have ih0 := ih d0 hd0Rank
          have ih1 := ih d1 hd1Rank
          let g0 : (Fin P.numVertices → Bool) → ℚ := fun ω =>
            if (P.collapseCoins hn ω).evalFrom x (skipCoin P ω d0) then 1 else 0
          let g1 : (Fin P.numVertices → Bool) → ℚ := fun ω =>
            if (P.collapseCoins hn ω).evalFrom x (skipCoin P ω d1) then 1 else 0
          have hUnf : ∀ ω, (if (P.collapseCoins hn ω).evalFrom x (skipCoin P ω u)
              then (1 : ℚ) else 0) = if ω u = true then g1 ω else g0 ω := by
            intro ω
            rw [skipCoin_coin P ω h]
            cases ω u <;> simp [g0, g1]
          simp_rw [hUnf]
          have hSplit := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin P.numVertices → Bool)) (fun ω => ω u = true)
            (fun ω => if ω u = true then g1 ω else g0 ω)
          have hTrue : (Finset.univ.filter (fun ω : Fin P.numVertices → Bool => ω u = true)).sum
              (fun ω => if ω u = true then g1 ω else g0 ω) =
              (Finset.univ.filter (fun ω : Fin P.numVertices → Bool => ω u = true)).sum g1 := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            simp only [Finset.mem_filter] at hω
            simp [hω.2]
          have hFalse : (Finset.univ.filter
              (fun ω : Fin P.numVertices → Bool => ¬ ω u = true)).sum
              (fun ω => if ω u = true then g1 ω else g0 ω) =
              (Finset.univ.filter (fun ω : Fin P.numVertices → Bool => ¬ ω u = true)).sum g0 := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            simp only [Finset.mem_filter] at hω
            simp [hω.2]
          have hg1Inv : ∀ ω, g1 (Function.update ω u (!ω u)) = g1 ω := by
            intro ω
            dsimp [g1]
            have hInd := (skipCoin_indep P hn x (P.rank d1) d1 (Function.update ω u (!ω u)) ω
              le_rfl (fun z hz => by
                have hne : z ≠ u := fun hEq => by subst hEq; omega
                exact Function.update_of_ne hne (!ω u) ω)).2
            rw [hInd]
          have hg0Inv : ∀ ω, g0 (Function.update ω u (!ω u)) = g0 ω := by
            intro ω
            dsimp [g0]
            have hInd := (skipCoin_indep P hn x (P.rank d0) d0 (Function.update ω u (!ω u)) ω
              le_rfl (fun z hz => by
                have hne : z ≠ u := fun hEq => by subst hEq; omega
                exact Function.update_of_ne hne (!ω u) ω)).2
            rw [hInd]
          have hHalf1 := sum_flip_half u g1 hg1Inv
          have hHalf0 := sum_flip_half u g0 hg0Inv
          have hSplit0 := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin P.numVertices → Bool)) (fun ω => ω u = true) g0
          have hSum0 : (Finset.univ.filter
              (fun ω : Fin P.numVertices → Bool => ¬ ω u = true)).sum g0 =
              (Finset.univ.sum g0) / 2 := by
            linarith
          have hSum1 : (Finset.univ.filter (fun ω : Fin P.numVertices → Bool => ω u = true)).sum g1 =
              (Finset.univ.sum g1) / 2 := by
            linarith
          rw [← hSplit, hTrue, hFalse, hSum1, hSum0, P.evalProbFrom_coin x h]
          change Finset.univ.sum g0 = _ at ih0
          change Finset.univ.sum g1 = _ at ih1
          linarith

/-- Yao averaging identity: summing acceptance of `collapseCoins ω` over all `2^|V|` coin vectors
equals `2^|V| * P.evalProb x`. -/
theorem SyntacticBPBP.sum_collapseCoins_eval_eq {n : Nat} (P : SyntacticBPBP n) (hn : 0 < n)
    (x : BoolInput n) :
    (Finset.univ : Finset (Fin P.numVertices → Bool)).sum
      (fun ω => if (P.collapseCoins hn ω).eval x then (1 : ℚ) else 0) =
      (2 ^ P.numVertices : ℚ) * P.evalProb x :=
  sum_collapseCoins_evalFrom_eq P hn x (P.rank P.start) P.start le_rfl

/-- Exact probabilistic-to-deterministic Yao derandomization on any finite distribution `μ`:
a `BPBP_k^ε` induces a single deterministic `SyntacticBP` of size `≤ P.numVertices` preserving
`IsReadK` and achieving `μ`-agreement at least `1 - ε`. -/
theorem SyntacticBPBP.yao_derandomize {n k : Nat} (P : SyntacticBPBP n) (hn : 0 < n)
    (hk : P.IsReadK k) {f : BoolInput n → Bool} {ε : ℚ} (hComp : P.ComputesWithError f ε)
    (μ : BoolInput n → ℚ) (hNonneg : ∀ x, 0 ≤ μ x)
    (hMass : (Finset.univ : Finset (BoolInput n)).sum μ = 1) :
    ∃ ω : Fin P.numVertices → Bool,
      (P.collapseCoins hn ω).IsReadK k ∧
      (P.collapseCoins hn ω).size ≤ P.size ∧
      1 - ε ≤ (Finset.univ : Finset (BoolInput n)).sum
        (fun x => μ x * if (P.collapseCoins hn ω).eval x = f x then (1 : ℚ) else 0) := by
  have hPointwise : ∀ x : BoolInput n,
      (2 ^ P.numVertices : ℚ) * (1 - ε) ≤
        (Finset.univ : Finset (Fin P.numVertices → Bool)).sum
          (fun ω => if (P.collapseCoins hn ω).eval x = f x then (1 : ℚ) else 0) := by
    intro x
    have hPowPos : (0 : ℚ) < 2 ^ P.numVertices := by positivity
    cases hf : f x
    · have hProb : P.evalProb x ≤ ε := (hComp x).2 hf
      have hSum := P.sum_collapseCoins_eval_eq hn x
      have hCompSum : (Finset.univ : Finset (Fin P.numVertices → Bool)).sum
          (fun ω => (if (P.collapseCoins hn ω).eval x then (1 : ℚ) else 0) +
            (if (P.collapseCoins hn ω).eval x = false then (1 : ℚ) else 0)) =
          (2 ^ P.numVertices : ℚ) := by
        have hOne : ∀ ω : Fin P.numVertices → Bool,
            (if (P.collapseCoins hn ω).eval x then (1 : ℚ) else 0) +
              (if (P.collapseCoins hn ω).eval x = false then (1 : ℚ) else 0) = 1 := by
          intro ω; cases (P.collapseCoins hn ω).eval x <;> norm_num
        simp_rw [hOne]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        norm_num
      rw [Finset.sum_add_distrib, hSum] at hCompSum
      nlinarith
    · have hProb : 1 - ε ≤ P.evalProb x := (hComp x).1 hf
      have hSum := P.sum_collapseCoins_eval_eq hn x
      have hEq : (fun ω : Fin P.numVertices → Bool =>
          if (P.collapseCoins hn ω).eval x = true then (1 : ℚ) else 0) =
          (fun ω => if (P.collapseCoins hn ω).eval x then (1 : ℚ) else 0) := by
        ext ω; simp
      rw [hEq, hSum]
      nlinarith
  have hAvg : (2 ^ P.numVertices : ℚ) * (1 - ε) ≤
      (Finset.univ : Finset (Fin P.numVertices → Bool)).sum (fun ω =>
        (Finset.univ : Finset (BoolInput n)).sum
          (fun x => μ x * if (P.collapseCoins hn ω).eval x = f x then (1 : ℚ) else 0)) := by
    rw [Finset.sum_comm]
    calc
      (2 ^ P.numVertices : ℚ) * (1 - ε)
          = (Finset.univ : Finset (BoolInput n)).sum
              (fun x => μ x * ((2 ^ P.numVertices : ℚ) * (1 - ε))) := by
            rw [← Finset.sum_mul, hMass, one_mul]
      _ ≤ (Finset.univ : Finset (BoolInput n)).sum (fun x => μ x *
            (Finset.univ : Finset (Fin P.numVertices → Bool)).sum
              (fun ω => if (P.collapseCoins hn ω).eval x = f x then (1 : ℚ) else 0)) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hPointwise x) (hNonneg x)
      _ = (Finset.univ : Finset (BoolInput n)).sum (fun x =>
            (Finset.univ : Finset (Fin P.numVertices → Bool)).sum
              (fun ω => μ x * if (P.collapseCoins hn ω).eval x = f x then (1 : ℚ) else 0)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  by_contra hNeg
  push Not at hNeg
  have hCardPos : (0 : ℚ) < (Finset.univ : Finset (Fin P.numVertices → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    positivity
  have hStrict : (Finset.univ : Finset (Fin P.numVertices → Bool)).sum (fun ω =>
      (Finset.univ : Finset (BoolInput n)).sum
        (fun x => μ x * if (P.collapseCoins hn ω).eval x = f x then (1 : ℚ) else 0)) <
      (2 ^ P.numVertices : ℚ) * (1 - ε) := by
    have hLt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ =>
      hNeg ω (P.collapseCoins_isReadK hn ω hk) le_rfl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hLt
    simpa [nsmul_eq_mul] using hLt
  linarith

/-! ## Section 4: Hypercube Indexing, Hyperplanar Predicates, and Deterministic `BP_{k+1}` Upper Bounds -/

private def tupleToFin : {m : Nat} → (s : Nat) → (hs : 0 < s) → (Fin m → Fin s) → Fin (s ^ m)
  | 0, _, _, _ => ⟨0, by simp⟩
  | m + 1, s, hs, f =>
      let head := f ⟨0, Nat.zero_lt_succ m⟩
      let tail := tupleToFin s hs (fun i => f i.succ)
      ⟨head.val + s * tail.val, by
        have h1 : head.val < s := head.isLt
        have h2 : tail.val < s ^ m := tail.isLt
        rw [Nat.pow_succ']
        nlinarith⟩

private def finToTuple : {m : Nat} → (s : Nat) → (hs : 0 < s) → Fin (s ^ m) → (Fin m → Fin s)
  | 0, _, _, _ => fun i => Fin.elim0 i
  | m + 1, s, hs, x =>
      let hd : Fin s := ⟨x.val % s, Nat.mod_lt x.val hs⟩
      let tl : Fin (s ^ m) := ⟨x.val / s, by
        have hx : x.val < s * s ^ m := by simpa [Nat.pow_succ'] using x.isLt
        exact Nat.div_lt_of_lt_mul hx⟩
      Fin.cases hd (finToTuple s hs tl)

private theorem finToTuple_tupleToFin :
    ∀ (m s : Nat) (hs : 0 < s) (f : Fin m → Fin s),
      finToTuple s hs (tupleToFin s hs f) = f
  | 0, _, _, f => by funext i; exact Fin.elim0 i
  | m + 1, s, hs, f => by
      funext i
      refine Fin.cases ?_ ?_ i
      · ext
        change (tupleToFin s hs f).val % s = (f 0).val
        dsimp only [tupleToFin]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f ⟨0, Nat.zero_lt_succ m⟩).isLt]
        rfl
      · intro j
        change (finToTuple s hs ⟨(tupleToFin s hs f).val / s, _⟩) j = f j.succ
        have hDiv : (tupleToFin s hs f).val / s =
            (tupleToFin s hs (fun i => f i.succ)).val := by
          dsimp only [tupleToFin]
          rw [Nat.add_mul_div_left _ _ hs,
            Nat.div_eq_of_lt (f ⟨0, Nat.zero_lt_succ m⟩).isLt, Nat.zero_add]
        have hEq : (⟨(tupleToFin s hs f).val / s, by
            have hx : (tupleToFin s hs f).val < s * s ^ m := by
              simpa [Nat.pow_succ'] using (tupleToFin s hs f).isLt
            exact Nat.div_lt_of_lt_mul hx⟩ : Fin (s ^ m)) =
            tupleToFin s hs (fun i => f i.succ) := by
          ext; exact hDiv
        rw [hEq, finToTuple_tupleToFin m s hs (fun i => f i.succ)]

private theorem tupleToFin_finToTuple :
    ∀ (m s : Nat) (hs : 0 < s) (x : Fin (s ^ m)),
      tupleToFin s hs (finToTuple s hs x) = x
  | 0, _, _, x => by
      ext
      have hx : x.val < 1 := by simpa using x.isLt
      change 0 = x.val
      omega
  | m + 1, s, hs, x => by
      ext
      dsimp only [tupleToFin, finToTuple]
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, Fin.cases_zero]
      have hSub : (fun i : Fin m => Fin.cases
          (⟨x.val % s, Nat.mod_lt x.val hs⟩ : Fin s)
          (finToTuple s hs ⟨x.val / s, by
            have hx : x.val < s * s ^ m := by simpa [Nat.pow_succ'] using x.isLt
            exact Nat.div_lt_of_lt_mul hx⟩) i.succ) =
          finToTuple s hs ⟨x.val / s, by
            have hx : x.val < s * s ^ m := by simpa [Nat.pow_succ'] using x.isLt
            exact Nat.div_lt_of_lt_mul hx⟩ := by
        funext i; simp
      rw [hSub]
      have ih := congrArg Fin.val (tupleToFin_finToTuple m s hs ⟨x.val / s, by
        have hx : x.val < s * s ^ m := by simpa [Nat.pow_succ'] using x.isLt
        exact Nat.div_lt_of_lt_mul hx⟩)
      dsimp only at ih
      rw [ih]
      exact Nat.mod_add_div x.val s

/-- Coordinate index on the `(k + 1)`-dimensional hypercube `[s]^{k+1}`. -/
abbrev GridIdx (k s : Nat) : Type := Fin (k + 1) → Fin s

/-- Bijection between `(k + 1)`-dimensional grid tuples `[s]^{k+1}` and linear variable
indices `Fin (s ^ (k + 1))`. -/
def gridEquiv (k s : Nat) (hs : 0 < s) : GridIdx k s ≃ Fin (s ^ (k + 1)) where
  toFun := tupleToFin s hs
  invFun := finToTuple s hs
  left_inv := finToTuple_tupleToFin (k + 1) s hs
  right_inv := tupleToFin_finToTuple (k + 1) s hs

/-- Insert coordinate `c` at axis `j` into a `k`-tuple `t`, enumerating points on hyperplane
`H_{j, c}`. -/
def insertCoord {k s : Nat} (j : Fin (k + 1)) (c : Fin s) (t : Fin k → Fin s) :
    GridIdx k s := fun i =>
  if h1 : i.val < j.val then t ⟨i.val, by omega⟩
  else if h2 : i.val = j.val then c
  else t ⟨i.val - 1, by omega⟩

/-- Remove coordinate `j` from a `(k + 1)`-tuple `v`. -/
def removeCoord {k s : Nat} (j : Fin (k + 1)) (v : GridIdx k s) : Fin k → Fin s := fun a =>
  if h : a.val < j.val then v ⟨a.val, by omega⟩ else v ⟨a.val + 1, by omega⟩

private theorem insertCoord_at_j {k s : Nat} (j : Fin (k + 1)) (c : Fin s) (t : Fin k → Fin s) :
    insertCoord j c t j = c := by
  simp [insertCoord]

private theorem removeCoord_insertCoord {k s : Nat} (j : Fin (k + 1)) (c : Fin s)
    (t : Fin k → Fin s) :
    removeCoord j (insertCoord j c t) = t := by
  funext a
  dsimp only [removeCoord, insertCoord]
  by_cases ha : a.val < j.val
  · simp only [ha, ↓reduceDIte]
  · have hNotLt : ¬ a.val + 1 < j.val := by omega
    have hNe : a.val + 1 ≠ j.val := by omega
    simp only [ha, hNotLt, hNe, ↓reduceDIte]
    exact congrArg t (Fin.ext (Nat.add_sub_cancel a.val 1))

private theorem insertCoord_removeCoord {k s : Nat} (j : Fin (k + 1)) (v : GridIdx k s) :
    insertCoord j (v j) (removeCoord j v) = v := by
  funext i
  dsimp only [insertCoord, removeCoord]
  by_cases h1 : i.val < j.val
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i.val = j.val
    · simp only [h2, ↓reduceDIte]
      congr 1; ext; exact h2.symm
    · have hSubLt : ¬ i.val - 1 < j.val := by omega
      simp only [h2, hSubLt, ↓reduceDIte]
      have hRec : i.val - 1 + 1 = i.val := by omega
      congr 1; ext; exact hRec

/-- Bijection between `(c, t) : Fin s × (Fin k → Fin s)` and points of `[s]^{k+1}`, grouping
the grid by hyperplanes perpendicular to axis `j`. -/
def hyperplaneTupleEquiv (k s : Nat) (j : Fin (k + 1)) :
    Fin s × (Fin k → Fin s) ≃ GridIdx k s where
  toFun := fun p => insertCoord j p.1 p.2
  invFun := fun v => (v j, removeCoord j v)
  left_inv := fun p => Prod.ext (insertCoord_at_j j p.1 p.2) (removeCoord_insertCoord j p.1 p.2)
  right_inv := fun v => insertCoord_removeCoord j v

/-- Linear variable index of the `r`-th point on hyperplane `H_{j, c}` (`r : Fin (s ^ k)`). -/
def hyperplaneGridPoint {k s : Nat} (hs : 0 < s) (j : Fin (k + 1)) (c : Fin s)
    (r : Fin (s ^ k)) : Fin (s ^ (k + 1)) :=
  gridEquiv k s hs (insertCoord j c (finToTuple s hs r))

/-- Linear order bijection `Fin (s ^ (k + 1)) ≃ Fin (s ^ (k + 1))` visiting every variable once
along hyperplanes `H_{j, 0}, H_{j, 1}, ..., H_{j, s - 1}` in direction `j`. -/
def hyperplaneScanEquiv {k s : Nat} (hs : 0 < s) (j : Fin (k + 1)) :
    Fin (s ^ (k + 1)) ≃ Fin (s ^ (k + 1)) where
  toFun := fun pos =>
    let c : Fin s := ⟨pos.val / s ^ k, by
      have hp : pos.val < s ^ k * s := by simpa [Nat.pow_succ] using pos.isLt
      exact Nat.div_lt_of_lt_mul hp⟩
    let r : Fin (s ^ k) := ⟨pos.val % s ^ k, Nat.mod_lt pos.val (Nat.pow_pos hs)⟩
    hyperplaneGridPoint hs j c r
  invFun := fun v =>
    let g := (gridEquiv k s hs).symm v
    let p := (hyperplaneTupleEquiv k s j).symm g
    let r := tupleToFin s hs p.2
    ⟨p.1.val * s ^ k + r.val, by
      have hc : p.1.val < s := p.1.isLt
      have hr : r.val < s ^ k := r.isLt
      rw [Nat.pow_succ']
      nlinarith⟩
  left_inv := fun pos => by
    ext
    dsimp only [hyperplaneGridPoint, hyperplaneTupleEquiv, gridEquiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    rw [finToTuple_tupleToFin, insertCoord_at_j, removeCoord_insertCoord, tupleToFin_finToTuple]
    dsimp only
    rw [Nat.mul_comm (pos.val / s ^ k)]
    exact Nat.div_add_mod pos.val (s ^ k)
  right_inv := fun v => by
    dsimp only [hyperplaneGridPoint, hyperplaneTupleEquiv, gridEquiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    have hsPos : 0 < s ^ k := Nat.pow_pos hs
    have hMod : ((((finToTuple s hs v) j).val * s ^ k +
        (tupleToFin s hs (removeCoord j (finToTuple s hs v))).val) % s ^ k) =
        (tupleToFin s hs (removeCoord j (finToTuple s hs v))).val := by
      rw [Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (tupleToFin s hs (removeCoord j (finToTuple s hs v))).isLt]
    have hDiv : ((((finToTuple s hs v) j).val * s ^ k +
        (tupleToFin s hs (removeCoord j (finToTuple s hs v))).val) / s ^ k) =
        ((finToTuple s hs v) j).val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hsPos,
        Nat.div_eq_of_lt (tupleToFin s hs (removeCoord j (finToTuple s hs v))).isLt, Nat.zero_add]
    have hcEq : (⟨((((finToTuple s hs v) j).val * s ^ k +
        (tupleToFin s hs (removeCoord j (finToTuple s hs v))).val) / s ^ k),
        by
          have hp : (((finToTuple s hs v) j).val * s ^ k +
              (tupleToFin s hs (removeCoord j (finToTuple s hs v))).val) < s ^ k * s := by
            have h1 := ((finToTuple s hs v) j).isLt
            have h2 := (tupleToFin s hs (removeCoord j (finToTuple s hs v))).isLt
            nlinarith
          exact Nat.div_lt_of_lt_mul hp⟩ : Fin s) = (finToTuple s hs v) j := by
      ext; exact hDiv
    have hrEq : (⟨((((finToTuple s hs v) j).val * s ^ k +
        (tupleToFin s hs (removeCoord j (finToTuple s hs v))).val) % s ^ k),
        Nat.mod_lt _ hsPos⟩ : Fin (s ^ k)) =
        tupleToFin s hs (removeCoord j (finToTuple s hs v)) := by
      ext; exact hMod
    rw [hcEq, hrEq, finToTuple_tupleToFin, insertCoord_removeCoord, tupleToFin_finToTuple]

/-- Sum modulo `q` of input bits along hyperplane `H_{j, c}` (`j : Fin (k + 1)`, `c : Fin s`). -/
def hyperplaneSum (q k s : Nat) (hs : 0 < s) (x : BoolInput (s ^ (k + 1)))
    (j : Fin (k + 1)) (c : Fin s) : ZMod q :=
  (Finset.univ : Finset (Fin (s ^ k))).sum
    (fun r => if x (hyperplaneGridPoint hs j c r) then (1 : ZMod q) else 0)

/-- Sum of squared hyperplane sums modulo `q` across all `s` hyperplanes in direction `j`. -/
def hspDirectionSum (q k s : Nat) (hs : 0 < s) (x : BoolInput (s ^ (k + 1)))
    (j : Fin (k + 1)) : ZMod q :=
  (Finset.univ : Finset (Fin s)).sum (fun c => (hyperplaneSum q k s hs x j c) ^ 2)

/-- Hyperplanar sum-of-products algebraic form modulo `q` over all `(k + 1) * s` axis-aligned
hyperplanes of `[s]^{k+1}`. -/
def hspForm (q k s : Nat) (hs : 0 < s) (x : BoolInput (s ^ (k + 1))) : ZMod q :=
  (Finset.univ : Finset (Fin (k + 1))).sum (fun j => hspDirectionSum q k s hs x j)

/-- The **Hyperplanar Sum-of-Products predicate** `HSP_q^{k+1}`: accepts iff `hspForm = 0` in
`ZMod q`. -/
def HSP (q k s : Nat) (hs : 0 < s) (x : BoolInput (s ^ (k + 1))) : Bool :=
  decide (hspForm q k s hs x = 0)

/-- Left `(k + 1)`-dimensional block projection of a `CHSP` input. -/
def chspLeft {k s : Nat} (x : BoolInput (2 * s ^ (k + 1))) :
    BoolInput (s ^ (k + 1)) :=
  fun i => x ⟨i.val, by omega⟩

/-- Right `(k + 1)`-dimensional block projection of a `CHSP` input. -/
def chspRight {k s : Nat} (x : BoolInput (2 * s ^ (k + 1))) :
    BoolInput (s ^ (k + 1)) :=
  fun i => x ⟨s ^ (k + 1) + i.val, by omega⟩

/-- The **Conjunction of Hyperplanar Sum-of-Products predicate** `CHSP_q^{k+1}`: conjunction of
two independent nonzero-`hspForm` hyperplanar predicates on disjoint `[s]^{k+1}` blocks. -/
def CHSP (q k s : Nat) (hs : 0 < s) (x : BoolInput (2 * s ^ (k + 1))) : Bool :=
  !(HSP q k s hs (chspLeft x)) && !(HSP q k s hs (chspRight x))

private def seqLiftLeft {n1 n2 : Nat} (B1 : SyntacticBP n1) (B2 : SyntacticBP n2)
    (u : Fin B1.numVertices) : Fin (B1.numVertices + B2.numVertices) :=
  if B1.isSink u && B1.out u then
    ⟨B1.numVertices + B2.start.val, by omega⟩
  else
    ⟨u.val, by omega⟩

private def seqRank {n1 n2 : Nat} (B1 : SyntacticBP n1) (B2 : SyntacticBP n2)
    (w : Fin (B1.numVertices + B2.numVertices)) : Nat :=
  if h : w.val < B1.numVertices then
    B1.rank ⟨w.val, h⟩ + B2.rank B2.start + 1
  else
    B2.rank ⟨w.val - B1.numVertices, by omega⟩

/-- Sequential conjunction combinator for deterministic syntactic branching programs on disjoint
coordinate blocks `Fin n1` and `Fin n2`. -/
@[reducible] def seqAndBP {n1 n2 : Nat} (B1 : SyntacticBP n1) (B2 : SyntacticBP n2) :
    SyntacticBP (n1 + n2) where
  numVertices := B1.numVertices + B2.numVertices
  start := seqLiftLeft B1 B2 B1.start
  isSink := fun w =>
    if h : w.val < B1.numVertices then B1.isSink ⟨w.val, h⟩
    else B2.isSink ⟨w.val - B1.numVertices, by omega⟩
  var := fun w =>
    if h : w.val < B1.numVertices then
      ⟨(B1.var ⟨w.val, h⟩).val, by omega⟩
    else
      ⟨n1 + (B2.var ⟨w.val - B1.numVertices, by omega⟩).val, by omega⟩
  next := fun w b =>
    if h : w.val < B1.numVertices then
      seqLiftLeft B1 B2 (B1.next ⟨w.val, h⟩ b)
    else
      ⟨B1.numVertices + (B2.next ⟨w.val - B1.numVertices, by omega⟩ b).val, by omega⟩
  out := fun w =>
    if h : w.val < B1.numVertices then B1.out ⟨w.val, h⟩
    else B2.out ⟨w.val - B1.numVertices, by omega⟩
  rank := seqRank B1 B2
  rank_lt := by
    intro w b hNonSink
    dsimp only [seqRank]
    by_cases h : w.val < B1.numVertices
    · simp only [h, ↓reduceDIte] at hNonSink ⊢
      dsimp only [seqLiftLeft]
      by_cases hAcc : (B1.isSink (B1.next ⟨w.val, h⟩ b) &&
          B1.out (B1.next ⟨w.val, h⟩ b)) = true
      · have hNotLt : ¬ (B1.numVertices + B2.start.val) < B1.numVertices := by omega
        simp only [hAcc, ↓reduceIte, hNotLt, ↓reduceDIte]
        have hEq : (⟨B1.numVertices + B2.start.val - B1.numVertices, by
            rw [Nat.add_sub_cancel_left]; exact B2.start.isLt⟩ : Fin B2.numVertices) = B2.start := by
          ext; exact Nat.add_sub_cancel_left _ _
        rw [hEq]
        omega
      · have hNextLt : (B1.next ⟨w.val, h⟩ b).val < B1.numVertices :=
          (B1.next ⟨w.val, h⟩ b).isLt
        simp only [hAcc, Bool.false_eq_true, ↓reduceIte, hNextLt, ↓reduceDIte]
        have hlt := B1.rank_lt ⟨w.val, h⟩ b hNonSink
        have hSub : (⟨(B1.next ⟨w.val, h⟩ b).val, hNextLt⟩ : Fin B1.numVertices) =
            B1.next ⟨w.val, h⟩ b := by ext; rfl
        rw [hSub]
        omega
    · simp only [h, ↓reduceDIte] at hNonSink ⊢
      have hNotLt : ¬ (B1.numVertices +
          (B2.next ⟨w.val - B1.numVertices, by omega⟩ b).val) < B1.numVertices := by omega
      simp only [hNotLt, ↓reduceDIte]
      have hlt := B2.rank_lt ⟨w.val - B1.numVertices, by omega⟩ b hNonSink
      have hSub : (⟨B1.numVertices +
          (B2.next ⟨w.val - B1.numVertices, by omega⟩ b).val - B1.numVertices, by
            rw [Nat.add_sub_cancel_left]
            exact (B2.next ⟨w.val - B1.numVertices, by omega⟩ b).isLt⟩ :
          Fin B2.numVertices) =
          B2.next ⟨w.val - B1.numVertices, by omega⟩ b := by
        ext; exact Nat.add_sub_cancel_left _ _
      rw [hSub]
      exact hlt

private theorem seqAndBP_evalFrom_right {n1 n2 : Nat} (B1 : SyntacticBP n1)
    (B2 : SyntacticBP n2) (x : BoolInput (n1 + n2)) :
    ∀ m (v : Fin B2.numVertices), B2.rank v ≤ m →
      (seqAndBP B1 B2).evalFrom x ⟨B1.numVertices + v.val,
        by have := v.isLt; exact Nat.add_lt_add_left this B1.numVertices⟩ =
        B2.evalFrom (fun i => x ⟨n1 + i.val, by have := i.isLt; omega⟩) v := by
  intro m
  induction m with
  | zero =>
      intro v hv
      have hRank0 : B2.rank v = 0 := Nat.eq_zero_of_le_zero hv
      have hSink : B2.isSink v = true := by
        cases hs : B2.isSink v with
        | true => rfl
        | false => have := B2.rank_lt v false hs; omega
      have hNotLt : ¬ B1.numVertices + v.val < B1.numVertices := by omega
      have hSinkSeq : (seqAndBP B1 B2).isSink ⟨B1.numVertices + v.val,
          Nat.add_lt_add_left v.isLt B1.numVertices⟩ = true := by
        dsimp only [seqAndBP]
        simp only [hNotLt, ↓reduceDIte]
        have hSub : (⟨B1.numVertices + v.val - B1.numVertices, by
            rw [Nat.add_sub_cancel_left]; exact v.isLt⟩ : Fin B2.numVertices) = v := by
          ext; exact Nat.add_sub_cancel_left _ _
        rw [hSub, hSink]
      rw [SyntacticBP.evalFrom_sink _ x hSinkSeq, SyntacticBP.evalFrom_sink B2 _ hSink]
      dsimp only [seqAndBP]
      simp only [hNotLt, ↓reduceDIte]
      have hSub : (⟨B1.numVertices + v.val - B1.numVertices, by
          rw [Nat.add_sub_cancel_left]; exact v.isLt⟩ : Fin B2.numVertices) = v := by
        ext; exact Nat.add_sub_cancel_left _ _
      rw [hSub]
  | succ m ih =>
      intro v hv
      cases hs : B2.isSink v with
      | true =>
          have hNotLt : ¬ B1.numVertices + v.val < B1.numVertices := by omega
          have hSinkSeq : (seqAndBP B1 B2).isSink ⟨B1.numVertices + v.val,
              Nat.add_lt_add_left v.isLt B1.numVertices⟩ = true := by
            dsimp only [seqAndBP]
            simp only [hNotLt, ↓reduceDIte]
            have hSub : (⟨B1.numVertices + v.val - B1.numVertices, by
                rw [Nat.add_sub_cancel_left]; exact v.isLt⟩ : Fin B2.numVertices) = v := by
              ext; exact Nat.add_sub_cancel_left _ _
            rw [hSub, hs]
          rw [SyntacticBP.evalFrom_sink _ x hSinkSeq, SyntacticBP.evalFrom_sink B2 _ hs]
          dsimp only [seqAndBP]
          simp only [hNotLt, ↓reduceDIte]
          have hSub : (⟨B1.numVertices + v.val - B1.numVertices, by
              rw [Nat.add_sub_cancel_left]; exact v.isLt⟩ : Fin B2.numVertices) = v := by
            ext; exact Nat.add_sub_cancel_left _ _
          rw [hSub]
      | false =>
          have hNotLt : ¬ B1.numVertices + v.val < B1.numVertices := by omega
          have hSub : (⟨B1.numVertices + v.val - B1.numVertices, by
              rw [Nat.add_sub_cancel_left]; exact v.isLt⟩ : Fin B2.numVertices) = v := by
            ext; exact Nat.add_sub_cancel_left _ _
          have hNonSink : (seqAndBP B1 B2).isSink ⟨B1.numVertices + v.val,
              Nat.add_lt_add_left v.isLt B1.numVertices⟩ = false := by
            dsimp only [seqAndBP]
            simp only [hNotLt, ↓reduceDIte, hSub, hs]
          rw [SyntacticBP.evalFrom_step _ x hNonSink, SyntacticBP.evalFrom_step B2 _ hs]
          have hVar : (seqAndBP B1 B2).var ⟨B1.numVertices + v.val,
              Nat.add_lt_add_left v.isLt B1.numVertices⟩ =
              ⟨n1 + (B2.var v).val, Nat.add_lt_add_left (B2.var v).isLt n1⟩ := by
            dsimp only [seqAndBP]
            simp only [hNotLt, ↓reduceDIte, hSub]
          have hNext : (seqAndBP B1 B2).next ⟨B1.numVertices + v.val,
              Nat.add_lt_add_left v.isLt B1.numVertices⟩
              (x ⟨n1 + (B2.var v).val, Nat.add_lt_add_left (B2.var v).isLt n1⟩) =
              ⟨B1.numVertices + (B2.next v (x ⟨n1 + (B2.var v).val,
                  Nat.add_lt_add_left (B2.var v).isLt n1⟩)).val,
                Nat.add_lt_add_left (B2.next v _).isLt B1.numVertices⟩ := by
            dsimp only [seqAndBP]
            simp only [hNotLt, ↓reduceDIte, hSub]
          rw [hVar, hNext]
          have hlt := B2.rank_lt v
            (x ⟨n1 + (B2.var v).val, Nat.add_lt_add_left (B2.var v).isLt n1⟩) hs
          exact ih (B2.next v
            (x ⟨n1 + (B2.var v).val, Nat.add_lt_add_left (B2.var v).isLt n1⟩)) (by omega)

private theorem seqAndBP_evalFrom_liftLeft {n1 n2 : Nat} (B1 : SyntacticBP n1)
    (B2 : SyntacticBP n2) (x : BoolInput (n1 + n2)) :
    ∀ m (u : Fin B1.numVertices), B1.rank u ≤ m →
      (seqAndBP B1 B2).evalFrom x (seqLiftLeft B1 B2 u) =
        (B1.evalFrom (fun i => x ⟨i.val, Nat.lt_add_right n2 i.isLt⟩) u &&
          B2.eval (fun i => x ⟨n1 + i.val, Nat.add_lt_add_left i.isLt n1⟩)) := by
  intro m
  induction m with
  | zero =>
      intro u hu
      have hRank0 : B1.rank u = 0 := Nat.eq_zero_of_le_zero hu
      have hSink : B1.isSink u = true := by
        cases hs : B1.isSink u with
        | true => rfl
        | false => have := B1.rank_lt u false hs; omega
      rw [SyntacticBP.evalFrom_sink B1 _ hSink]
      cases ho : B1.out u with
      | false =>
          have hLift : seqLiftLeft B1 B2 u = ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩ := by
            simp [seqLiftLeft, hSink, ho]
          have hSinkS : (seqAndBP B1 B2).isSink
              ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩ = true := by
            dsimp only [seqAndBP]
            simp only [u.isLt, ↓reduceDIte, hSink]
          rw [hLift, SyntacticBP.evalFrom_sink _ x hSinkS]
          dsimp only [seqAndBP]
          simp only [u.isLt, ↓reduceDIte, ho, Bool.false_and]
      | true =>
          have hLift : seqLiftLeft B1 B2 u =
              ⟨B1.numVertices + B2.start.val, Nat.add_lt_add_left B2.start.isLt B1.numVertices⟩ := by
            simp [seqLiftLeft, hSink, ho]
          rw [hLift, seqAndBP_evalFrom_right B1 B2 x (B2.rank B2.start) B2.start le_rfl]
          simp [SyntacticBP.eval]
  | succ m ih =>
      intro u hu
      cases hs : B1.isSink u with
      | true =>
          rw [SyntacticBP.evalFrom_sink B1 _ hs]
          cases ho : B1.out u with
          | false =>
              have hLift : seqLiftLeft B1 B2 u =
                  ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩ := by
                simp [seqLiftLeft, hs, ho]
              have hSinkS : (seqAndBP B1 B2).isSink
                  ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩ = true := by
                dsimp only [seqAndBP]
                simp only [u.isLt, ↓reduceDIte, hs]
              rw [hLift, SyntacticBP.evalFrom_sink _ x hSinkS]
              dsimp only [seqAndBP]
              simp only [u.isLt, ↓reduceDIte, ho, Bool.false_and]
          | true =>
              have hLift : seqLiftLeft B1 B2 u =
                  ⟨B1.numVertices + B2.start.val,
                    Nat.add_lt_add_left B2.start.isLt B1.numVertices⟩ := by
                simp [seqLiftLeft, hs, ho]
              rw [hLift, seqAndBP_evalFrom_right B1 B2 x (B2.rank B2.start) B2.start le_rfl]
              simp [SyntacticBP.eval]
      | false =>
          have hLift : seqLiftLeft B1 B2 u = ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩ := by
            simp [seqLiftLeft, hs]
          have hNonSink : (seqAndBP B1 B2).isSink
              ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩ = false := by
            dsimp only [seqAndBP]
            simp only [u.isLt, ↓reduceDIte, hs]
          rw [hLift, SyntacticBP.evalFrom_step _ x hNonSink, SyntacticBP.evalFrom_step B1 _ hs]
          have hVar : (seqAndBP B1 B2).var ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩ =
              ⟨(B1.var u).val, Nat.lt_add_right n2 (B1.var u).isLt⟩ := by
            dsimp only [seqAndBP]
            simp only [u.isLt, ↓reduceDIte]
          have hNext : (seqAndBP B1 B2).next ⟨u.val, Nat.lt_add_right B2.numVertices u.isLt⟩
              (x ⟨(B1.var u).val, Nat.lt_add_right n2 (B1.var u).isLt⟩) =
              seqLiftLeft B1 B2 (B1.next u (x ⟨(B1.var u).val,
                Nat.lt_add_right n2 (B1.var u).isLt⟩)) := by
            dsimp only [seqAndBP]
            simp only [u.isLt, ↓reduceDIte]
          rw [hVar, hNext]
          have hlt := B1.rank_lt u (x ⟨(B1.var u).val, Nat.lt_add_right n2 (B1.var u).isLt⟩) hs
          exact ih (B1.next u (x ⟨(B1.var u).val, Nat.lt_add_right n2 (B1.var u).isLt⟩))
            (by omega)

/-- Exact semantic conjunction law for `seqAndBP`. -/
theorem seqAndBP_eval {n1 n2 : Nat} (B1 : SyntacticBP n1) (B2 : SyntacticBP n2)
    (x : BoolInput (n1 + n2)) :
    (seqAndBP B1 B2).eval x =
      (B1.eval (fun i => x ⟨i.val, by omega⟩) && B2.eval (fun i => x ⟨n1 + i.val, by omega⟩)) :=
  seqAndBP_evalFrom_liftLeft B1 B2 x (B1.rank B1.start) B1.start le_rfl

private theorem seqAndBP_walk_right {n1 n2 : Nat} (B1 : SyntacticBP n1) (B2 : SyntacticBP n2) :
    ∀ {u w : Fin (seqAndBP B1 B2).numVertices}
      {tr : List (Fin (seqAndBP B1 B2).numVertices × Bool × Fin (n1 + n2))},
      DetWalk (seqAndBP B1 B2) u w tr →
      B1.numVertices ≤ u.val →
      B1.numVertices ≤ w.val ∧
        ∃ tr2, DetWalk B2
          ⟨u.val - B1.numVertices, by
            have hLt := u.isLt; have hPos := Fin.pos B2.start
            dsimp only [seqAndBP] at hLt; omega⟩
          ⟨w.val - B1.numVertices, by
            have hLt := w.isLt; have hPos := Fin.pos B2.start
            dsimp only [seqAndBP] at hLt; omega⟩ tr2 ∧
          detWalkVars tr = (detWalkVars tr2).map (fun v => ⟨n1 + v.val, by omega⟩) := by
  intro u w tr hw hu
  induction hw with
  | nil u =>
      exact ⟨hu, [], DetWalk.nil _, rfl⟩
  | @step u v w b hNonSink hv rest hRest ih =>
      have hNotLt : ¬ u.val < B1.numVertices := by omega
      have hu2Lt : u.val - B1.numVertices < B2.numVertices := by
        have hLt := u.isLt; dsimp only [seqAndBP] at hLt; omega
      have hv2Lt : v.val - B1.numVertices < B2.numVertices := by
        have hLt := v.isLt; have hPos := Fin.pos B2.start
        dsimp only [seqAndBP] at hLt; omega
      have hw2Lt : w.val - B1.numVertices < B2.numVertices := by
        have hLt := w.isLt; have hPos := Fin.pos B2.start
        dsimp only [seqAndBP] at hLt; omega
      have hNonSink2 : B2.isSink ⟨u.val - B1.numVertices, hu2Lt⟩ = false := by
        simpa [seqAndBP, hNotLt] using hNonSink
      have hvEq : v = ⟨B1.numVertices +
          (B2.next ⟨u.val - B1.numVertices, hu2Lt⟩ b).val,
          Nat.add_lt_add_left (B2.next _ b).isLt B1.numVertices⟩ := by
        apply Fin.ext
        rw [hv]
        dsimp only [seqAndBP]
        simp only [hNotLt, ↓reduceDIte]
      have hvGe : B1.numVertices ≤ v.val := by rw [hvEq]; simp
      rcases ih hvGe with ⟨hwGe, tr2, hw2, hVars⟩
      have hSub : (⟨v.val - B1.numVertices, hv2Lt⟩ : Fin B2.numVertices) =
          B2.next ⟨u.val - B1.numVertices, hu2Lt⟩ b := by
        apply Fin.ext
        dsimp only
        rw [hvEq]
        simp
      rw [hSub] at hw2
      refine ⟨hwGe, (⟨u.val - B1.numVertices, hu2Lt⟩, b,
        B2.var ⟨u.val - B1.numVertices, hu2Lt⟩) :: tr2,
        DetWalk.step b hNonSink2 rfl hw2, ?_⟩
      dsimp only [detWalkVars] at hVars ⊢
      simp only [hNotLt, ↓reduceDIte, List.map_cons, hVars]

private theorem seqAndBP_walk_split_left {n1 n2 : Nat} (B1 : SyntacticBP n1) (B2 : SyntacticBP n2) :
    ∀ {u w : Fin (seqAndBP B1 B2).numVertices}
      {tr : List (Fin (seqAndBP B1 B2).numVertices × Bool × Fin (n1 + n2))},
      DetWalk (seqAndBP B1 B2) u w tr → (hu : u.val < B1.numVertices) →
      ∃ t1 t2 w1, DetWalk B1 ⟨u.val, hu⟩ w1 t1 ∧ (∃ u2 w2, DetWalk B2 u2 w2 t2) ∧
        detWalkVars tr =
          (detWalkVars t1).map (fun v : Fin n1 => (⟨v.val, Nat.lt_add_right n2 v.isLt⟩ :
            Fin (n1 + n2))) ++
          (detWalkVars t2).map (fun v : Fin n2 => (⟨n1 + v.val, Nat.add_lt_add_left v.isLt n1⟩ :
            Fin (n1 + n2))) := by
  intro u w tr hw hu
  induction hw with
  | nil u =>
      exact ⟨[], [], ⟨u.val, hu⟩, DetWalk.nil _, ⟨B2.start, B2.start, DetWalk.nil _⟩, rfl⟩
  | @step u v w b hNonSink hv rest hRest ih =>
      have hNonSink1 : B1.isSink ⟨u.val, hu⟩ = false := by
        dsimp only [seqAndBP] at hNonSink
        simp only [hu, ↓reduceDIte] at hNonSink
        exact hNonSink
      have hvEq : v = seqLiftLeft B1 B2 (B1.next ⟨u.val, hu⟩ b) := by
        rw [hv]; dsimp only [seqAndBP]; simp only [hu, ↓reduceDIte]
      by_cases hJump : (B1.isSink (B1.next ⟨u.val, hu⟩ b) &&
          B1.out (B1.next ⟨u.val, hu⟩ b)) = true
      · have hvLift : v = ⟨B1.numVertices + B2.start.val,
            Nat.add_lt_add_left B2.start.isLt B1.numVertices⟩ := by
          rw [hvEq]; simp [seqLiftLeft, hJump]
        have hvGe : B1.numVertices ≤ v.val := by rw [hvLift]; simp
        rcases seqAndBP_walk_right B1 B2 hRest hvGe with ⟨_, tr2, hw2, hVars2⟩
        refine ⟨[(⟨u.val, hu⟩, b, B1.var ⟨u.val, hu⟩)], tr2, B1.next ⟨u.val, hu⟩ b,
          DetWalk.step b hNonSink1 rfl (DetWalk.nil _), ⟨_, _, hw2⟩, ?_⟩
        dsimp only [detWalkVars] at hVars2 ⊢
        simp only [hu, ↓reduceDIte, List.map_cons, List.map_nil, List.singleton_append, hVars2]
      · have hvLift : v = ⟨(B1.next ⟨u.val, hu⟩ b).val,
            Nat.lt_add_right B2.numVertices (B1.next ⟨u.val, hu⟩ b).isLt⟩ := by
          rw [hvEq]; simp [seqLiftLeft, hJump]
        have hvLt : v.val < B1.numVertices := by
          rw [hvLift]; exact (B1.next ⟨u.val, hu⟩ b).isLt
        rcases ih hvLt with ⟨t1, t2, w1, hw1, hw2, hVars⟩
        have hvSub : (⟨v.val, hvLt⟩ : Fin B1.numVertices) = B1.next ⟨u.val, hu⟩ b := by
          apply Fin.ext; dsimp only; rw [hvLift]
        rw [hvSub] at hw1
        refine ⟨(⟨u.val, hu⟩, b, B1.var ⟨u.val, hu⟩) :: t1, t2, w1,
          DetWalk.step b hNonSink1 rfl hw1, hw2, ?_⟩
        dsimp only [detWalkVars] at hVars ⊢
        simp only [hu, ↓reduceDIte, List.map_cons, List.cons_append, hVars]

private theorem seqAndBP_walk_split {n1 n2 : Nat} (B1 : SyntacticBP n1) (B2 : SyntacticBP n2)
    {u w : Fin (seqAndBP B1 B2).numVertices}
    {tr : List (Fin (seqAndBP B1 B2).numVertices × Bool × Fin (n1 + n2))}
    (hw : DetWalk (seqAndBP B1 B2) u w tr) :
    ∃ t1 t2, detWalkVars tr =
      (detWalkVars t1).map (fun v : Fin n1 => (⟨v.val, Nat.lt_add_right n2 v.isLt⟩ :
        Fin (n1 + n2))) ++
      (detWalkVars t2).map (fun v : Fin n2 => (⟨n1 + v.val, Nat.add_lt_add_left v.isLt n1⟩ :
        Fin (n1 + n2))) ∧
      (∃ u1 w1, DetWalk B1 u1 w1 t1) ∧
      (∃ u2 w2, DetWalk B2 u2 w2 t2) := by
  by_cases hu : u.val < B1.numVertices
  · rcases seqAndBP_walk_split_left B1 B2 hw hu with ⟨t1, t2, w1, hw1, hw2, hVars⟩
    exact ⟨t1, t2, hVars, ⟨⟨u.val, hu⟩, w1, hw1⟩, hw2⟩
  · have hGe : B1.numVertices ≤ u.val := by omega
    rcases seqAndBP_walk_right B1 B2 hw hGe with ⟨_, tr2, hw2, hVars2⟩
    refine ⟨[], tr2, ?_, ⟨B1.start, B1.start, DetWalk.nil _⟩, ⟨_, _, hw2⟩⟩
    dsimp only [detWalkVars] at hVars2 ⊢
    simpa using hVars2

/-- Sequential conjunction preserves syntactic read-`k` on disjoint blocks. -/
theorem seqAndBP_isReadK {n1 n2 k : Nat} {B1 : SyntacticBP n1} {B2 : SyntacticBP n2}
    (h1 : B1.IsReadK k) (h2 : B2.IsReadK k) : (seqAndBP B1 B2).IsReadK k := by
  intro u w tr hw v
  rcases seqAndBP_walk_split B1 B2 hw with ⟨t1, t2, hVars, ⟨u1, w1, hw1⟩, ⟨u2, w2, hw2⟩⟩
  rw [hVars, List.count_append]
  by_cases hv : v.val < n1
  · have hRight0 : List.count v
        ((detWalkVars t2).map
          (fun x : Fin n2 => (⟨n1 + x.val, Nat.add_lt_add_left x.isLt n1⟩ :
            Fin (n1 + n2)))) = 0 := by
      rw [List.count_eq_zero]
      intro hMem
      simp only [List.mem_map] at hMem
      rcases hMem with ⟨x, _, hx⟩
      have hVal := congrArg Fin.val hx
      simp only at hVal
      omega
    have hLeftLe : List.count v
        ((detWalkVars t1).map (fun x : Fin n1 => (⟨x.val, Nat.lt_add_right n2 x.isLt⟩ :
          Fin (n1 + n2)))) ≤
        (detWalkVars t1).count ⟨v.val, hv⟩ := by
      let f1 : Fin n1 → Fin (n1 + n2) := fun x => ⟨x.val, Nat.lt_add_right n2 x.isLt⟩
      have hInj : Function.Injective f1 := by
        intro a b hab
        exact Fin.ext (congrArg (Fin.val : Fin (n1 + n2) → Nat) hab)
      have hEqV : f1 ⟨v.val, hv⟩ = v := by ext; rfl
      conv_lhs => rw [← hEqV]
      exact Nat.le_of_eq (List.count_map_of_injective (detWalkVars t1) f1 hInj ⟨v.val, hv⟩)
    have hB1 := h1 u1 w1 t1 hw1 ⟨v.val, hv⟩
    omega
  · have hLeft0 : List.count v
        ((detWalkVars t1).map (fun x : Fin n1 => (⟨x.val, Nat.lt_add_right n2 x.isLt⟩ :
          Fin (n1 + n2)))) = 0 := by
      rw [List.count_eq_zero]
      intro hMem
      simp only [List.mem_map] at hMem
      rcases hMem with ⟨x, _, hx⟩
      have hVal := congrArg Fin.val hx
      simp only at hVal
      have hxLt := x.isLt
      omega
    have hv2 : v.val - n1 < n2 := by omega
    have hRightLe : List.count v
        ((detWalkVars t2).map
          (fun x : Fin n2 => (⟨n1 + x.val, Nat.add_lt_add_left x.isLt n1⟩ :
            Fin (n1 + n2)))) ≤
        (detWalkVars t2).count ⟨v.val - n1, hv2⟩ := by
      let f2 : Fin n2 → Fin (n1 + n2) := fun x => ⟨n1 + x.val, Nat.add_lt_add_left x.isLt n1⟩
      have hInj : Function.Injective f2 := by
        intro a b hab
        have hVal := congrArg (Fin.val : Fin (n1 + n2) → Nat) hab
        dsimp only [f2] at hVal
        exact Fin.ext (by omega)
      have hEqV : f2 ⟨v.val - n1, hv2⟩ = v := by
        ext; dsimp only [f2]; omega
      conv_lhs => rw [← hEqV]
      exact Nat.le_of_eq (List.count_map_of_injective (detWalkVars t2) f2 hInj ⟨v.val - n1, hv2⟩)
    have hB2 := h2 u2 w2 t2 hw2 ⟨v.val - n1, hv2⟩
    omega

private def hspEnc (M q step acc row : Nat) (hstep : step < M) (hacc : acc < q)
    (hrow : row < q) : Fin (M * q * q + 2) :=
  ⟨(step * q + acc) * q + row, by
    have h1 : step * q + acc < M * q := by nlinarith
    have h2 : (step * q + acc) * q + row < M * q * q := by nlinarith
    omega⟩

private def hspAccept (M q : Nat) : Fin (M * q * q + 2) :=
  ⟨M * q * q, by omega⟩

private def hspReject (M q : Nat) : Fin (M * q * q + 2) :=
  ⟨M * q * q + 1, by omega⟩

private theorem hspEnc_lt {M q step acc row : Nat}
    (hstep : step < M) (hacc : acc < q) (hrow : row < q) :
    (hspEnc M q step acc row hstep hacc hrow).val < M * q * q := by
  dsimp only [hspEnc]
  have h1 : step * q + acc < M * q := by nlinarith
  nlinarith

private theorem hspEnc_step {M q step acc row : Nat} (hq : 0 < q)
    (hstep : step < M) (hacc : acc < q) (hrow : row < q) :
    (hspEnc M q step acc row hstep hacc hrow).val / (q * q) = step := by
  dsimp only [hspEnc]
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have hlt : acc * q + row < q * q := by nlinarith
  rw [show (step * q + acc) * q + row = (acc * q + row) + step * (q * q) by ring,
    Nat.add_mul_div_right _ _ hqq, Nat.div_eq_of_lt hlt, Nat.zero_add]

private theorem hspEnc_acc {M q step acc row : Nat} (hq : 0 < q)
    (hstep : step < M) (hacc : acc < q) (hrow : row < q) :
    ((hspEnc M q step acc row hstep hacc hrow).val / q) % q = acc := by
  dsimp only [hspEnc]
  rw [Nat.add_comm ((step * q + acc) * q) row, Nat.add_mul_div_right _ _ hq,
    Nat.div_eq_of_lt hrow, Nat.zero_add, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hacc]

private theorem hspEnc_row {M q step acc row : Nat}
    (hstep : step < M) (hacc : acc < q) (hrow : row < q) :
    (hspEnc M q step acc row hstep hacc hrow).val % q = row := by
  dsimp only [hspEnc]
  rw [Nat.add_comm ((step * q + acc) * q) row, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrow]

private def hspNextNode (q k s : Nat) (hq : 0 < q) (targetZero : Bool)
    (u : Fin ((k + 1) * s ^ (k + 1) * q * q + 2)) (b : Bool) :
    Fin ((k + 1) * s ^ (k + 1) * q * q + 2) :=
  if hu : u.val < (k + 1) * s ^ (k + 1) * q * q then
    let step := u.val / (q * q)
    let acc := (u.val / q) % q
    let row := u.val % q
    let row1 := (row + if b then 1 else 0) % q
    let isEnd := decide ((step % s ^ (k + 1)) % s ^ k + 1 = s ^ k)
    let acc' := if isEnd then (acc + row1 * row1) % q else acc
    let row' := if isEnd then 0 else row1
    if hNext : step + 1 < (k + 1) * s ^ (k + 1) then
      have hacc' : acc' < q := by
        dsimp only [acc']; split_ifs
        · exact Nat.mod_lt _ hq
        · exact Nat.mod_lt _ hq
      have hrow' : row' < q := by
        dsimp only [row']; split_ifs
        · exact hq
        · exact Nat.mod_lt _ hq
      hspEnc ((k + 1) * s ^ (k + 1)) q (step + 1) acc' row' hNext hacc' hrow'
    else
      if decide (acc' = 0) == targetZero then
        hspAccept ((k + 1) * s ^ (k + 1)) q
      else
        hspReject ((k + 1) * s ^ (k + 1)) q
  else
    u

private theorem hspNextNode_lt_rank (q k s : Nat) (hq : 0 < q) (targetZero : Bool)
    (u : Fin ((k + 1) * s ^ (k + 1) * q * q + 2)) (b : Bool)
    (hNonSink : decide ((k + 1) * s ^ (k + 1) * q * q ≤ u.val) = false) :
    (if (hspNextNode q k s hq targetZero u b).val < (k + 1) * s ^ (k + 1) * q * q then
      (k + 1) * s ^ (k + 1) - (hspNextNode q k s hq targetZero u b).val / (q * q)
     else 0) <
    (if u.val < (k + 1) * s ^ (k + 1) * q * q then
      (k + 1) * s ^ (k + 1) - u.val / (q * q)
     else 0) := by
  have hu : u.val < (k + 1) * s ^ (k + 1) * q * q := by
    have := decide_eq_false_iff_not.mp hNonSink
    omega
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have hStepLt : u.val / (q * q) < (k + 1) * s ^ (k + 1) := by
    rw [Nat.div_lt_iff_lt_mul hqq, ← Nat.mul_assoc]
    exact hu
  dsimp only [hspNextNode]
  simp only [hu, ↓reduceDIte]
  by_cases hNext : u.val / (q * q) + 1 < (k + 1) * s ^ (k + 1)
  · simp only [hNext, ↓reduceDIte]
    let row1 := (u.val % q + if b then 1 else 0) % q
    let isEnd := decide ((u.val / (q * q) % s ^ (k + 1)) % s ^ k + 1 = s ^ k)
    let acc' := if isEnd then ((u.val / q) % q + row1 * row1) % q else (u.val / q) % q
    let row' := if isEnd then 0 else row1
    have hAcc' : acc' < q := by
      by_cases hE : isEnd = true
      · simp only [acc', hE, ↓reduceIte]; exact Nat.mod_lt _ hq
      · simp only [acc', hE, Bool.false_eq_true, ↓reduceIte]; exact Nat.mod_lt _ hq
    have hRow' : row' < q := by
      by_cases hE : isEnd = true
      · simp only [row', hE, ↓reduceIte]; exact hq
      · simp only [row', hE, Bool.false_eq_true, ↓reduceIte]; exact Nat.mod_lt _ hq
    have hNextLt : (hspEnc ((k + 1) * s ^ (k + 1)) q (u.val / (q * q) + 1) acc' row'
        hNext hAcc' hRow').val < (k + 1) * s ^ (k + 1) * q * q :=
      hspEnc_lt hNext hAcc' hRow'
    have hNextStep : (hspEnc ((k + 1) * s ^ (k + 1)) q (u.val / (q * q) + 1) acc' row'
        hNext hAcc' hRow').val / (q * q) = u.val / (q * q) + 1 :=
      hspEnc_step hq hNext hAcc' hRow'
    change (if (hspEnc ((k + 1) * s ^ (k + 1)) q (u.val / (q * q) + 1) acc' row'
        hNext hAcc' hRow').val < (k + 1) * s ^ (k + 1) * q * q then
      (k + 1) * s ^ (k + 1) - (hspEnc ((k + 1) * s ^ (k + 1)) q (u.val / (q * q) + 1) acc' row'
        hNext hAcc' hRow').val / (q * q) else 0) < (k + 1) * s ^ (k + 1) - u.val / (q * q)
    simp only [hNextLt, ↓reduceIte, hNextStep]
    omega
  · simp only [hNext, ↓reduceDIte]
    let row1 := (u.val % q + if b then 1 else 0) % q
    let isEnd := decide ((u.val / (q * q) % s ^ (k + 1)) % s ^ k + 1 = s ^ k)
    let acc' := if isEnd then ((u.val / q) % q + row1 * row1) % q else (u.val / q) % q
    by_cases hCmp : (decide (acc' = 0) == targetZero) = true
    · change (if (if decide (acc' = 0) == targetZero then
          hspAccept ((k + 1) * s ^ (k + 1)) q else hspReject ((k + 1) * s ^ (k + 1)) q).val <
          (k + 1) * s ^ (k + 1) * q * q then _ else 0) < (k + 1) * s ^ (k + 1) - u.val / (q * q)
      simp only [hCmp, ↓reduceIte]
      have hNot : ¬ (hspAccept ((k + 1) * s ^ (k + 1)) q).val < (k + 1) * s ^ (k + 1) * q * q := by
        dsimp only [hspAccept]; omega
      simp only [hNot, ↓reduceIte]
      omega
    · change (if (if decide (acc' = 0) == targetZero then
          hspAccept ((k + 1) * s ^ (k + 1)) q else hspReject ((k + 1) * s ^ (k + 1)) q).val <
          (k + 1) * s ^ (k + 1) * q * q then _ else 0) < (k + 1) * s ^ (k + 1) - u.val / (q * q)
      simp only [hCmp, Bool.false_eq_true, ↓reduceIte]
      have hNot : ¬ (hspReject ((k + 1) * s ^ (k + 1)) q).val < (k + 1) * s ^ (k + 1) * q * q := by
        dsimp only [hspReject]; omega
      simp only [hNot, ↓reduceIte]
      omega

/-- Deterministic syntactic read-`(k + 1)` branching program computing either `HSP`
(`targetZero = true`) or `!HSP` (`targetZero = false`) over `ZMod q`. -/
@[reducible] def hspBlockBP (q k s : Nat) (hq : 0 < q) (hs : 0 < s) (targetZero : Bool) :
    SyntacticBP (s ^ (k + 1)) where
  numVertices := (k + 1) * s ^ (k + 1) * q * q + 2
  start := hspEnc ((k + 1) * s ^ (k + 1)) q 0 0 0
    (Nat.mul_pos (Nat.succ_pos k) (Nat.pow_pos hs)) hq hq
  isSink := fun u => decide ((k + 1) * s ^ (k + 1) * q * q ≤ u.val)
  var := fun u =>
    let step := u.val / (q * q)
    let j : Fin (k + 1) := ⟨(step / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    let c : Fin s := ⟨((step % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
    let r : Fin (s ^ k) := ⟨(step % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩
    hyperplaneGridPoint hs j c r
  next := hspNextNode q k s hq targetZero
  out := fun u => decide (u.val = (k + 1) * s ^ (k + 1) * q * q)
  rank := fun u =>
    if u.val < (k + 1) * s ^ (k + 1) * q * q then
      (k + 1) * s ^ (k + 1) - u.val / (q * q)
    else 0
  rank_lt := fun u b hNonSink => hspNextNode_lt_rank q k s hq targetZero u b hNonSink

private theorem hspStep_div_sk {k s : Nat} (hs : 0 < s) (step : Nat) :
    step / s ^ k = (step / s ^ (k + 1)) * s + (step % s ^ (k + 1)) / s ^ k := by
  have hkPos : 0 < s ^ k := Nat.pow_pos hs
  have h1 : step = s ^ (k + 1) * (step / s ^ (k + 1)) + step % s ^ (k + 1) :=
    (Nat.div_add_mod step (s ^ (k + 1))).symm
  have h2 : step % s ^ (k + 1) =
      s ^ k * ((step % s ^ (k + 1)) / s ^ k) + (step % s ^ (k + 1)) % s ^ k :=
    (Nat.div_add_mod (step % s ^ (k + 1)) (s ^ k)).symm
  have hRem : (step % s ^ (k + 1)) % s ^ k < s ^ k := Nat.mod_lt _ hkPos
  have hEq : step = (step % s ^ (k + 1)) % s ^ k +
      ((step / s ^ (k + 1)) * s + (step % s ^ (k + 1)) / s ^ k) * s ^ k := by
    conv_lhs => rw [h1, h2, Nat.pow_succ']
    ring
  conv_lhs => rw [hEq]
  rw [Nat.add_mul_div_right _ _ hkPos, Nat.div_eq_of_lt hRem, Nat.zero_add]

private theorem hspStep_mod_sk {k s : Nat} (_ : 0 < s) (step : Nat) :
    (step % s ^ (k + 1)) % s ^ k = step % s ^ k :=
  Nat.mod_mod_of_dvd step ⟨s, by rw [Nat.pow_succ]⟩

private def hspPrefixAcc (q k s : Nat) (hs : 0 < s) (x : BoolInput (s ^ (k + 1)))
    (step : Nat) : ZMod q :=
  (Finset.univ : Finset (Fin (k + 1))).sum fun j0 =>
    (Finset.univ : Finset (Fin s)).sum fun c0 =>
      if j0.val * s + c0.val < step / s ^ k then
        (hyperplaneSum q k s hs x j0 c0) ^ 2
      else 0

private def hspPrefixRow (q k s : Nat) (hs : 0 < s) (x : BoolInput (s ^ (k + 1)))
    (step : Nat) : ZMod q :=
  let j : Fin (k + 1) := ⟨(step / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  let c : Fin s := ⟨((step % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
  (Finset.univ : Finset (Fin (s ^ k))).sum fun r0 =>
    if r0.val < (step % s ^ (k + 1)) % s ^ k then
      if x (hyperplaneGridPoint hs j c r0) then (1 : ZMod q) else 0
    else 0

private theorem hspNextNode_continue {q k s : Nat} (hq : 0 < q)
    (targetZero : Bool) (step acc row : Nat)
    (hstep : step < (k + 1) * s ^ (k + 1)) (hacc : acc < q) (hrow : row < q)
    (b : Bool) (hNext : step + 1 < (k + 1) * s ^ (k + 1)) :
    let u := hspEnc ((k + 1) * s ^ (k + 1)) q step acc row hstep hacc hrow
    let row1 := (row + if b then 1 else 0) % q
    let isEnd := decide ((step % s ^ (k + 1)) % s ^ k + 1 = s ^ k)
    let acc' := if isEnd then (acc + row1 * row1) % q else acc
    let row' := if isEnd then 0 else row1
    have hacc' : acc' < q := by
      dsimp only [acc']; split_ifs
      · exact Nat.mod_lt _ hq
      · exact hacc
    have hrow' : row' < q := by
      dsimp only [row']; split_ifs
      · exact hq
      · exact Nat.mod_lt _ hq
    hspNextNode q k s hq targetZero u b =
      hspEnc ((k + 1) * s ^ (k + 1)) q (step + 1) acc' row' hNext hacc' hrow' := by
  dsimp only [hspNextNode]
  have huLt := hspEnc_lt hstep hacc hrow
  have hStepU := hspEnc_step hq hstep hacc hrow
  have hAccU := hspEnc_acc hq hstep hacc hrow
  have hRowU := hspEnc_row hstep hacc hrow
  simp only [huLt, ↓reduceDIte, hStepU, hAccU, hRowU]
  simp only [hNext, ↓reduceDIte]

private theorem hspNextNode_finish {q k s : Nat} (hq : 0 < q)
    (targetZero : Bool) (step acc row : Nat)
    (hstep : step < (k + 1) * s ^ (k + 1)) (hacc : acc < q) (hrow : row < q)
    (b : Bool) (hNoNext : ¬ step + 1 < (k + 1) * s ^ (k + 1)) :
    let u := hspEnc ((k + 1) * s ^ (k + 1)) q step acc row hstep hacc hrow
    let row1 := (row + if b then 1 else 0) % q
    let isEnd := decide ((step % s ^ (k + 1)) % s ^ k + 1 = s ^ k)
    let acc' := if isEnd then (acc + row1 * row1) % q else acc
    hspNextNode q k s hq targetZero u b =
      if decide (acc' = 0) == targetZero then
        hspAccept ((k + 1) * s ^ (k + 1)) q
      else
        hspReject ((k + 1) * s ^ (k + 1)) q := by
  dsimp only [hspNextNode]
  have huLt := hspEnc_lt hstep hacc hrow
  have hStepU := hspEnc_step hq hstep hacc hrow
  have hAccU := hspEnc_acc hq hstep hacc hrow
  have hRowU := hspEnc_row hstep hacc hrow
  simp only [huLt, ↓reduceDIte, hStepU, hAccU, hRowU]
  simp only [hNoNext, ↓reduceDIte]

private theorem hspBlockBP_eval_inv {q k s : Nat} (hq : 0 < q) (hs : 0 < s) (targetZero : Bool)
    (x : BoolInput (s ^ (k + 1))) :
    ∀ rem step acc row (hstep : step < (k + 1) * s ^ (k + 1))
      (hacc : acc < q) (hrow : row < q),
      (k + 1) * s ^ (k + 1) - step ≤ rem →
      (acc : ZMod q) = hspPrefixAcc q k s hs x step →
      (row : ZMod q) = hspPrefixRow q k s hs x step →
      (hspBlockBP q k s hq hs targetZero).evalFrom x
        (hspEnc ((k + 1) * s ^ (k + 1)) q step acc row hstep hacc hrow) =
        (decide (hspForm q k s hs x = 0) == targetZero) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  intro rem
  induction rem with
  | zero =>
      intro step _ _ hstep _ _ hRem
      omega
  | succ rem ih =>
      intro step acc row hstep hacc hrow hRem hAccEq hRowEq
      let N := s ^ (k + 1)
      let M := (k + 1) * N
      let u := hspEnc M q step acc row hstep hacc hrow
      have huLt : u.val < M * q * q := hspEnc_lt hstep hacc hrow
      have hNonSink : (hspBlockBP q k s hq hs targetZero).isSink u = false :=
        decide_eq_false (Nat.not_le_of_lt huLt)
      rw [SyntacticBP.evalFrom_step _ x hNonSink]
      have hStepU : u.val / (q * q) = step := hspEnc_step hq hstep hacc hrow
      have hjLt : step / N < k + 1 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hs)]
        simpa [Nat.mul_comm, N] using hstep
      let j : Fin (k + 1) := ⟨step / N, hjLt⟩
      let pos := step % N
      have hPosLt : pos < N := Nat.mod_lt _ (Nat.pow_pos hs)
      have hcLt : pos / s ^ k < s := by
        have hp : pos < s ^ k * s := by simpa [N, Nat.pow_succ] using hPosLt
        exact Nat.div_lt_of_lt_mul hp
      let c : Fin s := ⟨pos / s ^ k, hcLt⟩
      let r := pos % s ^ k
      have hrLt : r < s ^ k := Nat.mod_lt _ (Nat.pow_pos hs)
      have hjFin : (⟨(step / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
          Fin (k + 1)) = j := by
        ext; exact Nat.mod_eq_of_lt hjLt
      have hcFin : (⟨((step % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩ : Fin s) = c := by
        ext; exact Nat.mod_eq_of_lt hcLt
      have hVarEq : (hspBlockBP q k s hq hs targetZero).var u =
          hyperplaneGridPoint hs j c ⟨r, hrLt⟩ := by
        dsimp only [hspBlockBP]
        congr 1
        · exact Fin.ext (by dsimp only [j, N]; rw [hStepU]; exact Nat.mod_eq_of_lt hjLt)
        · exact Fin.ext (by dsimp only [c, pos, N]; rw [hStepU]; exact Nat.mod_eq_of_lt hcLt)
        · exact Fin.ext (by dsimp only [r, pos, N]; rw [hStepU])
      let vBit := x (hyperplaneGridPoint hs j c ⟨r, hrLt⟩)
      let row1Nat := (row + if vBit then 1 else 0) % q
      have hRow1Z : (row1Nat : ZMod q) =
          hspPrefixRow q k s hs x step + if vBit then (1 : ZMod q) else 0 := by
        dsimp only [row1Nat]
        rw [ZMod.natCast_mod, Nat.cast_add, hRowEq]
        cases vBit <;> simp
      have hStepDecomp := @hspStep_div_sk k s hs step
      have hStepMod := @hspStep_mod_sk k s hs step
      have hStepSK : step = (step / s ^ k) * s ^ k + r := by
        dsimp only [r, pos, N]; rw [hStepMod]
        have hdm := Nat.div_add_mod step (s ^ k)
        rw [Nat.mul_comm (s ^ k)] at hdm
        exact hdm.symm
      have hStepN : step = (step / N) * N + pos := by
        dsimp only [pos]
        have hdm := Nat.div_add_mod step N
        rw [Nat.mul_comm N] at hdm
        exact hdm.symm
      have hPosSK : pos = (pos / s ^ k) * s ^ k + r := by
        dsimp only [r]
        have hdm := Nat.div_add_mod pos (s ^ k)
        rw [Nat.mul_comm (s ^ k)] at hdm
        exact hdm.symm
      have hRowSum : hspPrefixRow q k s hs x step +
          (if vBit then (1 : ZMod q) else 0) =
          (Finset.univ : Finset (Fin (s ^ k))).sum fun r0 =>
            if r0.val < r + 1 then
              (if x (hyperplaneGridPoint hs j c r0) then (1 : ZMod q) else 0)
            else 0 := by
        dsimp only [hspPrefixRow]
        rw [hjFin, hcFin]
        have hSplit : (Finset.univ : Finset (Fin (s ^ k))).sum (fun r0 =>
            if r0.val < r + 1 then
              (if x (hyperplaneGridPoint hs j c r0) then (1 : ZMod q) else 0)
            else 0) =
            (Finset.univ : Finset (Fin (s ^ k))).sum (fun r0 =>
              (if r0.val < r then
                (if x (hyperplaneGridPoint hs j c r0) then (1 : ZMod q) else 0)
               else 0) +
              (if r0 = ⟨r, hrLt⟩ then
                (if vBit then (1 : ZMod q) else 0) else 0)) := by
          refine Finset.sum_congr rfl fun r0 _ => ?_
          by_cases h1 : r0.val < r
          · have h2 : r0.val < r + 1 := Nat.lt_succ_of_lt h1
            have hne : r0 ≠ ⟨r, hrLt⟩ := fun heq => by
              have := congrArg Fin.val heq; simp at this; omega
            simp [h1, h2, hne]
          · by_cases hEqR : r0 = ⟨r, hrLt⟩
            · subst hEqR; simp [vBit]
            · have h2 : ¬ r0.val < r + 1 := by
                intro hlt; apply hEqR; ext; simp only at *; omega
              simp [h1, h2, hEqR]
        rw [hSplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, r, pos]
        rfl
      by_cases hEnd : r + 1 = s ^ k
      · have hHyper : hspPrefixRow q k s hs x step +
            (if vBit then (1 : ZMod q) else 0) = hyperplaneSum q k s hs x j c := by
          rw [hRowSum]
          dsimp only [hyperplaneSum]
          refine Finset.sum_congr rfl fun r0 _ => ?_
          have hr0 : r0.val < r + 1 := by rw [hEnd]; exact r0.isLt
          simp [hr0]
        have hAccNextZ : ((acc + row1Nat * row1Nat) % q : ZMod q) =
            hspPrefixAcc q k s hs x (step + 1) := by
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hAccEq, hRow1Z, hHyper]
          have hDivSucc : (step + 1) / s ^ k = step / s ^ k + 1 := by
            calc
              (step + 1) / s ^ k = ((step / s ^ k + 1) * s ^ k) / s ^ k := by
                congr 1
                conv_lhs => rw [hStepSK, Nat.add_assoc, hEnd]
                ring
              _ = step / s ^ k + 1 := Nat.mul_div_left _ (Nat.pow_pos hs)
          dsimp only [hspPrefixAcc]
          rw [hDivSucc, hStepDecomp]
          have hSplitAcc :
              (Finset.univ : Finset (Fin (k + 1))).sum (fun j0 =>
                (Finset.univ : Finset (Fin s)).sum (fun c0 =>
                  if j0.val * s + c0.val < (step / N) * s + pos / s ^ k + 1 then
                    (hyperplaneSum q k s hs x j0 c0) ^ 2
                  else 0)) =
              (Finset.univ : Finset (Fin (k + 1))).sum (fun j0 =>
                (Finset.univ : Finset (Fin s)).sum (fun c0 =>
                  (if j0.val * s + c0.val < (step / N) * s + pos / s ^ k then
                    (hyperplaneSum q k s hs x j0 c0) ^ 2 else 0) +
                  (if j0 = j ∧ c0 = c then
                    (hyperplaneSum q k s hs x j c) ^ 2 else 0))) := by
            refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun c0 _ => ?_
            by_cases hEq : j0 = j ∧ c0 = c
            · rcases hEq with ⟨rfl, rfl⟩
              simp [j, c]
            · have hNe : j0.val * s + c0.val ≠ (step / N) * s + pos / s ^ k := by
                intro hEqVal
                apply hEq
                have hc0 : c0.val < s := c0.isLt
                have hjEqVal : j0.val = step / N := by
                  have h1 : (j0.val * s + c0.val) / s = j0.val := by
                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs,
                      Nat.div_eq_of_lt hc0, Nat.zero_add]
                  have h2 : ((step / N) * s + pos / s ^ k) / s = step / N := by
                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs,
                      Nat.div_eq_of_lt hcLt, Nat.zero_add]
                  have hDivEq := congrArg (· / s) hEqVal
                  rw [h1, h2] at hDivEq
                  exact hDivEq
                have hcEqVal : c0.val = pos / s ^ k := by
                  rw [hjEqVal] at hEqVal
                  exact Nat.add_left_cancel hEqVal
                exact ⟨Fin.ext hjEqVal, Fin.ext hcEqVal⟩
              by_cases hlt : j0.val * s + c0.val < (step / N) * s + pos / s ^ k
              · have hlt2 : j0.val * s + c0.val < (step / N) * s + pos / s ^ k + 1 :=
                  Nat.lt_succ_of_lt hlt
                simp [hlt, hlt2, hEq]
              · have hlt2 : ¬ j0.val * s + c0.val < (step / N) * s + pos / s ^ k + 1 := by
                  omega
                simp [hlt, hlt2, hEq]
          rw [hSplitAcc]
          simp only [Finset.sum_add_distrib]
          have hSingle : (Finset.univ : Finset (Fin (k + 1))).sum (fun j0 =>
              (Finset.univ : Finset (Fin s)).sum (fun c0 =>
                if j0 = j ∧ c0 = c then (hyperplaneSum q k s hs x j c) ^ 2 else 0)) =
              (hyperplaneSum q k s hs x j c) ^ 2 := by
            have hInner : ∀ j0 : Fin (k + 1),
                (Finset.univ : Finset (Fin s)).sum (fun c0 =>
                  if j0 = j ∧ c0 = c then (hyperplaneSum q k s hs x j c) ^ 2 else 0) =
                if j0 = j then (hyperplaneSum q k s hs x j c) ^ 2 else 0 := by
              intro j0
              by_cases hj0 : j0 = j
              · subst hj0; simp
              · simp [hj0]
            simp_rw [hInner]
            simp
          rw [hSingle, sq]
        by_cases hNext : step + 1 < M
        · have hCont := hspNextNode_continue hq targetZero step acc row hstep hacc hrow vBit hNext
          change (hspBlockBP q k s hq hs targetZero).evalFrom x
              (hspNextNode q k s hq targetZero u (x ((hspBlockBP q k s hq hs targetZero).var u))) = _
          rw [hVarEq]
          have hEndD : decide ((step % s ^ (k + 1)) % s ^ k + 1 = s ^ k) = true :=
            decide_eq_true hEnd
          simp only [vBit, hEndD, ↓reduceIte] at hCont ⊢
          rw [hCont]
          have hRowNextZ : ((0 : Nat) : ZMod q) = hspPrefixRow q k s hs x (step + 1) := by
            have hModSucc : (step + 1) % s ^ k = 0 := by
              rw [hStepSK, show (step / s ^ k) * s ^ k + r + 1 = (step / s ^ k + 1) * s ^ k from by
                rw [Nat.add_assoc, hEnd]; ring]
              exact Nat.mul_mod_left _ _
            have hPosMod : ((step + 1) % s ^ (k + 1)) % s ^ k = 0 := by
              rw [@hspStep_mod_sk k s hs (step + 1), hModSucc]
            simp [hspPrefixRow, hPosMod]
          exact ih (step + 1) ((acc + row1Nat * row1Nat) % q) 0 hNext
            (Nat.mod_lt _ hq) hq (by omega) hAccNextZ hRowNextZ
        · have hStepLast : step + 1 = M := Nat.le_antisymm hstep (Nat.not_lt.mp hNext)
          have hTotalAcc : ((acc + row1Nat * row1Nat) % q : ZMod q) = hspForm q k s hs x := by
            rw [hAccNextZ]
            dsimp only [hspPrefixAcc, hspForm, hspDirectionSum]
            rw [hStepLast]
            have hDivM : M / s ^ k = (k + 1) * s := by
              dsimp only [M, N]
              rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos hs)]
            rw [hDivM]
            refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun c0 _ => ?_
            have hLtM : j0.val * s + c0.val < (k + 1) * s := by
              have hj0 : j0.val < k + 1 := j0.isLt
              have hc0 : c0.val < s := c0.isLt
              nlinarith
            simp [hLtM]
          have hZModZero : decide ((acc + row1Nat * row1Nat) % q = 0) =
              decide (hspForm q k s hs x = 0) := by
            congr 1
            rw [← hTotalAcc, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
            simp
          dsimp only [row1Nat] at hZModZero
          have hFin := hspNextNode_finish hq targetZero step acc row hstep hacc hrow vBit hNext
          change (hspBlockBP q k s hq hs targetZero).evalFrom x
              (hspNextNode q k s hq targetZero u (x ((hspBlockBP q k s hq hs targetZero).var u))) = _
          rw [hVarEq]
          have hEndD : decide ((step % s ^ (k + 1)) % s ^ k + 1 = s ^ k) = true :=
            decide_eq_true hEnd
          simp only [vBit, hEndD, ↓reduceIte] at hFin ⊢
          rw [hZModZero] at hFin
          rw [hFin]
          cases hT : (decide (hspForm q k s hs x = 0) == targetZero)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hSinkR : (hspBlockBP q k s hq hs targetZero).isSink (hspReject M q) = true := by
              dsimp only [hspBlockBP, hspReject, M, N]
              exact decide_eq_true (by omega)
            rw [SyntacticBP.evalFrom_sink _ x hSinkR]
            dsimp only [hspBlockBP, hspReject, M, N]
            exact decide_eq_false (by omega)
          · simp only [↓reduceIte]
            have hSinkA : (hspBlockBP q k s hq hs targetZero).isSink (hspAccept M q) = true := by
              dsimp only [hspBlockBP, hspAccept, M, N]
              exact decide_eq_true (by omega)
            rw [SyntacticBP.evalFrom_sink _ x hSinkA]
            dsimp only [hspBlockBP, hspAccept, M, N]
            exact decide_eq_true rfl
      · have hNext : step + 1 < M := by
          have hM : M = ((k + 1) * s) * s ^ k := by
            dsimp only [M, N]; rw [Nat.pow_succ', Nat.mul_assoc]
          have hStepMax : step / s ^ k < (k + 1) * s := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hs), ← hM]; exact hstep
          have hRLt : r + 1 < s ^ k := Nat.lt_of_le_of_ne hrLt hEnd
          rw [hM]; nlinarith [hStepSK]
        have hDivSucc : (step + 1) / s ^ k = step / s ^ k := by
          conv_lhs =>
            rw [hStepSK,
              show (step / s ^ k) * s ^ k + r + 1 = (r + 1) + (step / s ^ k) * s ^ k by ring]
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hs), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hModSucc : (step + 1) % s ^ k = r + 1 := by
          conv_lhs =>
            rw [hStepSK,
              show (step / s ^ k) * s ^ k + r + 1 = (r + 1) + (step / s ^ k) * s ^ k by ring]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hAccNextZ : (acc : ZMod q) = hspPrefixAcc q k s hs x (step + 1) := by
          dsimp only [hspPrefixAcc] at hAccEq ⊢
          rw [hDivSucc]; exact hAccEq
        have hRowNextZ : (row1Nat : ZMod q) = hspPrefixRow q k s hs x (step + 1) := by
          rw [hRow1Z, hRowSum]
          dsimp only [hspPrefixRow]
          have hPosLt1 : pos + 1 < N := by
            have hNS : N = s * s ^ k := Nat.pow_succ'
            have hRLt : r + 1 < s ^ k := Nat.lt_of_le_of_ne hrLt hEnd
            rw [hNS, hPosSK]; nlinarith
          have hjSucc : (step + 1) / N = step / N := by
            conv_lhs =>
              rw [hStepN,
                show (step / N) * N + pos + 1 = (pos + 1) + (step / N) * N by ring]
            rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hs), Nat.div_eq_of_lt hPosLt1, Nat.zero_add]
          have hcSucc : ((step + 1) % N) / s ^ k = pos / s ^ k := by
            have hModN : (step + 1) % N = pos + 1 := by
              conv_lhs =>
                rw [hStepN,
                  show (step / N) * N + pos + 1 = (pos + 1) + (step / N) * N by ring]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hPosLt1]
            rw [hModN]
            conv_lhs =>
              rw [hPosSK,
                show (pos / s ^ k) * s ^ k + r + 1 = (r + 1) + (pos / s ^ k) * s ^ k by ring]
            rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hs), Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
          have hrSucc : ((step + 1) % N) % s ^ k = r + 1 := by
            rw [@hspStep_mod_sk k s hs (step + 1), hModSucc]
          have hjEqS : (⟨((step + 1) / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
              Fin (k + 1)) = j := by
            ext; change ((step + 1) / N) % (k + 1) = step / N
            rw [hjSucc]; exact Nat.mod_eq_of_lt hjLt
          have hcEqS : (⟨(((step + 1) % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩ : Fin s) =
              c := by
            ext; change (((step + 1) % N) / s ^ k) % s = pos / s ^ k
            rw [hcSucc]; exact Nat.mod_eq_of_lt hcLt
          rw [hrSucc]
          refine Finset.sum_congr rfl fun r0 _ => ?_
          by_cases hr0 : r0.val < r + 1
          · simp [hr0, hjEqS, hcEqS]
          · simp [hr0]
        have hCont := hspNextNode_continue hq targetZero step acc row hstep hacc hrow vBit hNext
        change (hspBlockBP q k s hq hs targetZero).evalFrom x
            (hspNextNode q k s hq targetZero u (x ((hspBlockBP q k s hq hs targetZero).var u))) = _
        rw [hVarEq]
        have hEndD : decide ((step % s ^ (k + 1)) % s ^ k + 1 = s ^ k) = false :=
          decide_eq_false hEnd
        simp only [vBit, hEndD, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
        rw [hCont]
        exact ih (step + 1) acc row1Nat hNext hacc (Nat.mod_lt _ hq) (by omega)
          hAccNextZ hRowNextZ

/-- Exact correctness of `hspBlockBP`: evaluates `HSP` when `targetZero = true` and `!HSP` when
`targetZero = false`. -/
theorem hspBlockBP_eval (q k s : Nat) (hq : 0 < q) (hs : 0 < s) (targetZero : Bool)
    (x : BoolInput (s ^ (k + 1))) :
    (hspBlockBP q k s hq hs targetZero).eval x = (HSP q k s hs x == targetZero) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hM : 0 < (k + 1) * s ^ (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.pow_pos hs)
  have hAcc0 : ((0 : Nat) : ZMod q) = hspPrefixAcc q k s hs x 0 := by
    simp [hspPrefixAcc]
  have hRow0 : ((0 : Nat) : ZMod q) = hspPrefixRow q k s hs x 0 := by
    simp [hspPrefixRow]
  have hMain := hspBlockBP_eval_inv hq hs targetZero x ((k + 1) * s ^ (k + 1))
    0 0 0 hM hq hq le_rfl hAcc0 hRow0
  simpa [SyntacticBP.eval, hspBlockBP, HSP] using hMain

private theorem hspBlockBP_walk_step_div {q k s : Nat} (hq : 0 < q) (hs : 0 < s)
    (targetZero : Bool) :
    ∀ {u w : Fin (hspBlockBP q k s hq hs targetZero).numVertices}
      {tr : List (Fin (hspBlockBP q k s hq hs targetZero).numVertices ×
        Bool × Fin (s ^ (k + 1)))},
      DetWalk (hspBlockBP q k s hq hs targetZero) u w tr →
      detWalkVars tr =
        tr.map (fun e =>
          let step := e.1.val / (q * q)
          hyperplaneGridPoint hs
            ⟨(step / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
            ⟨((step % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
            ⟨(step % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩) ∧
      (∀ e ∈ tr, e.1.val / (q * q) < (k + 1) * s ^ (k + 1)) ∧
      (tr.map (fun e => e.1.val / (q * q))).Pairwise (· < ·) := by
  have hStepInc : ∀ u b, (hspBlockBP q k s hq hs targetZero).isSink u = false →
      u.val / (q * q) < (k + 1) * s ^ (k + 1) ∧
      ((hspBlockBP q k s hq hs targetZero).isSink
        ((hspBlockBP q k s hq hs targetZero).next u b) = false →
        u.val / (q * q) + 1 =
          ((hspBlockBP q k s hq hs targetZero).next u b).val / (q * q)) := by
    intro u b hNs
    have hqq : 0 < q * q := Nat.mul_pos hq hq
    have hu : u.val < (k + 1) * s ^ (k + 1) * q * q := by
      dsimp only [hspBlockBP] at hNs
      have := decide_eq_false_iff_not.mp hNs
      omega
    have hStepLt : u.val / (q * q) < (k + 1) * s ^ (k + 1) := by
      rw [Nat.div_lt_iff_lt_mul hqq, ← Nat.mul_assoc]; exact hu
    refine ⟨hStepLt, fun hNsNext => ?_⟩
    have hNextLt : ((hspBlockBP q k s hq hs targetZero).next u b).val <
        (k + 1) * s ^ (k + 1) * q * q := by
      dsimp only [hspBlockBP] at hNsNext ⊢
      have := decide_eq_false_iff_not.mp hNsNext
      omega
    change _ = (hspNextNode q k s hq targetZero u b).val / (q * q)
    dsimp only [hspNextNode] at hNextLt ⊢
    simp only [hu, ↓reduceDIte] at hNextLt ⊢
    by_cases hNext : u.val / (q * q) + 1 < (k + 1) * s ^ (k + 1)
    · simp only [hNext, ↓reduceDIte]
      have hAccLt : (if decide (u.val / (q * q) % s ^ (k + 1) % s ^ k + 1 = s ^ k) = true then
          (u.val / q % q +
            (u.val % q + if b = true then 1 else 0) % q *
              ((u.val % q + if b = true then 1 else 0) % q)) % q
        else u.val / q % q) < q := by
        by_cases hE : decide (u.val / (q * q) % s ^ (k + 1) % s ^ k + 1 = s ^ k) = true
        · simp only [hE, ↓reduceIte]; exact Nat.mod_lt _ hq
        · simp only [hE, Bool.false_eq_true, ↓reduceIte]; exact Nat.mod_lt _ hq
      have hRowLt : (if decide (u.val / (q * q) % s ^ (k + 1) % s ^ k + 1 = s ^ k) = true then 0
        else (u.val % q + if b = true then 1 else 0) % q) < q := by
        by_cases hE : decide (u.val / (q * q) % s ^ (k + 1) % s ^ k + 1 = s ^ k) = true
        · simp only [hE, ↓reduceIte]; exact hq
        · simp only [hE, Bool.false_eq_true, ↓reduceIte]; exact Nat.mod_lt _ hq
      exact (hspEnc_step hq hNext hAccLt hRowLt).symm
    · simp only [hNext, ↓reduceDIte] at hNextLt
      exfalso
      by_cases hE : decide (u.val / (q * q) % s ^ (k + 1) % s ^ k + 1 = s ^ k) = true
      · by_cases hC : (decide
            ((u.val / q % q +
              (u.val % q + if b = true then 1 else 0) % q *
                ((u.val % q + if b = true then 1 else 0) % q)) % q = 0) == targetZero) = true
        · simp only [hE, hC, ↓reduceIte] at hNextLt
          dsimp only [hspAccept] at hNextLt; omega
        · simp only [hE, hC, Bool.false_eq_true, ↓reduceIte] at hNextLt
          dsimp only [hspReject] at hNextLt; omega
      · by_cases hC : (decide (u.val / q % q = 0) == targetZero) = true
        · simp only [hE, hC, Bool.false_eq_true, ↓reduceIte] at hNextLt
          dsimp only [hspAccept] at hNextLt; omega
        · simp only [hE, hC, Bool.false_eq_true, ↓reduceIte] at hNextLt
          dsimp only [hspReject] at hNextLt; omega
  have hWalkInc : ∀ {u w tr}, DetWalk (hspBlockBP q k s hq hs targetZero) u w tr →
      detWalkVars tr =
        tr.map (fun e =>
          let step := e.1.val / (q * q)
          hyperplaneGridPoint hs
            ⟨(step / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
            ⟨((step % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
            ⟨(step % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩) ∧
      (∀ e ∈ tr, e.1.val / (q * q) < (k + 1) * s ^ (k + 1) ∧
        u.val / (q * q) ≤ e.1.val / (q * q)) ∧
      (tr.map (fun e => e.1.val / (q * q))).Pairwise (· < ·) := by
    intro u w tr hw
    induction hw with
    | nil u => exact ⟨rfl, (fun _ h => absurd h List.not_mem_nil), List.Pairwise.nil⟩
    | @step u v w b hNs hv rest hRest ih =>
        rcases hStepInc u b hNs with ⟨hStepLt, hEqNext⟩
        rcases ih with ⟨hVarsRest, hBoundRest, hPairRest⟩
        have hGeRest : ∀ e ∈ rest, u.val / (q * q) < e.1.val / (q * q) ∧
            e.1.val / (q * q) < (k + 1) * s ^ (k + 1) := by
          intro e he
          have hRestNonSink : (hspBlockBP q k s hq hs targetZero).isSink v = false := by
            cases hRest with
            | nil => cases he
            | step _ hNsV _ _ => exact hNsV
          have hStepV := hEqNext (hv ▸ hRestNonSink)
          rcases hBoundRest e he with ⟨h1, h2⟩
          rw [hv, ← hStepV] at h2
          exact ⟨by omega, h1⟩
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [detWalkVars] at hVarsRest ⊢
          rw [List.map_cons, List.map_cons, hVarsRest]
        · intro e he
          rcases List.mem_cons.mp he with rfl | heRest
          · exact ⟨hStepLt, le_rfl⟩
          · exact ⟨(hGeRest e heRest).2, Nat.le_of_lt (hGeRest e heRest).1⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun t ht => ?_, hPairRest⟩
          simp only [List.mem_map] at ht
          rcases ht with ⟨e, he, rfl⟩
          exact (hGeRest e he).1
  intro u w tr hw
  rcases hWalkInc hw with ⟨h1, h2, h3⟩
  exact ⟨h1, fun e he => (h2 e he).1, h3⟩

/-- `hspBlockBP` is syntactic read-`(k + 1)`: each direction `j : Fin (k + 1)` scans all
variables in `[s]^{k+1}` via a bijection, so any variable appears at most once per direction. -/
theorem hspBlockBP_isReadK (q k s : Nat) (hq : 0 < q) (hs : 0 < s) (targetZero : Bool) :
    (hspBlockBP q k s hq hs targetZero).IsReadK (k + 1) := by
  intro u w tr hw v
  rcases hspBlockBP_walk_step_div hq hs targetZero hw with ⟨hVars, hBound, hPair⟩
  let g : Fin (hspBlockBP q k s hq hs targetZero).numVertices × Bool × Fin (s ^ (k + 1)) →
      Fin (k + 1) := fun e =>
    ⟨((e.1.val / (q * q)) / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  let hit : List (Fin (hspBlockBP q k s hq hs targetZero).numVertices × Bool × Fin (s ^ (k + 1))) :=
    tr.filter (fun e => decide (
      hyperplaneGridPoint hs
        ⟨((e.1.val / (q * q)) / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
        ⟨(((e.1.val / (q * q)) % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
        ⟨((e.1.val / (q * q)) % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩ = v))
  have hCountEq : (detWalkVars tr).count v = hit.length := by
    rw [hVars]
    have hMapCount : ∀ (l : List (Fin (hspBlockBP q k s hq hs targetZero).numVertices ×
        Bool × Fin (s ^ (k + 1)))),
        (l.map (fun e =>
          let step := e.1.val / (q * q)
          hyperplaneGridPoint hs
            ⟨(step / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
            ⟨((step % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
            ⟨(step % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩)).count v =
        (l.filter (fun e => decide (
          hyperplaneGridPoint hs
            ⟨((e.1.val / (q * q)) / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
            ⟨(((e.1.val / (q * q)) % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
            ⟨((e.1.val / (q * q)) % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩ =
            v))).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.map_cons, List.filter_cons]
          by_cases ha :
              hyperplaneGridPoint hs
                ⟨((a.1.val / (q * q)) / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
                ⟨(((a.1.val / (q * q)) % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
                ⟨((a.1.val / (q * q)) % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩ = v
          · simp [ha, ih]
          · simp [ha, ih]
    exact hMapCount tr
  have hPairHit : (hit.map (fun e => e.1.val / (q * q))).Pairwise (· < ·) := by
    have hSub : List.Sublist hit tr := List.filter_sublist
    exact hPair.sublist (hSub.map _)
  have hHitProps : ∀ e ∈ hit,
      e.1.val / (q * q) < (k + 1) * s ^ (k + 1) ∧
      hyperplaneScanEquiv hs (g e) ⟨(e.1.val / (q * q)) % s ^ (k + 1),
        Nat.mod_lt _ (Nat.pow_pos hs)⟩ = v := by
    intro e he
    rcases List.mem_filter.mp he with ⟨heTr, heEq⟩
    refine ⟨hBound e heTr, ?_⟩
    have hStepModLt : ((e.1.val / (q * q)) % s ^ (k + 1)) / s ^ k < s := by
      have hp : (e.1.val / (q * q)) % s ^ (k + 1) < s ^ k * s := by
        simpa [Nat.pow_succ] using Nat.mod_lt (e.1.val / (q * q)) (Nat.pow_pos hs (n := k + 1))
      exact Nat.div_lt_of_lt_mul hp
    have hEqV := of_decide_eq_true heEq
    have hGridEq :
        hyperplaneScanEquiv hs (g e) ⟨(e.1.val / (q * q)) % s ^ (k + 1),
          Nat.mod_lt _ (Nat.pow_pos hs)⟩ =
        hyperplaneGridPoint hs
          ⟨((e.1.val / (q * q)) / s ^ (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
          ⟨(((e.1.val / (q * q)) % s ^ (k + 1)) / s ^ k) % s, Nat.mod_lt _ hs⟩
          ⟨((e.1.val / (q * q)) % s ^ (k + 1)) % s ^ k, Nat.mod_lt _ (Nat.pow_pos hs)⟩ := by
      dsimp only [hyperplaneScanEquiv, Equiv.coe_fn_mk, g]
      congr 1
      ext
      exact (Nat.mod_eq_of_lt hStepModLt).symm
    exact hGridEq.trans hEqV
  have hInjG : (hit.map g).Nodup := by
    have hGen : ∀ (l : List (Fin (hspBlockBP q k s hq hs targetZero).numVertices ×
        Bool × Fin (s ^ (k + 1)))),
        (l.map (fun e => e.1.val / (q * q))).Pairwise (· < ·) →
        (∀ e ∈ l, e.1.val / (q * q) < (k + 1) * s ^ (k + 1) ∧
          hyperplaneScanEquiv hs (g e) ⟨(e.1.val / (q * q)) % s ^ (k + 1),
            Nat.mod_lt _ (Nat.pow_pos hs)⟩ = v) →
        (l.map g).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons e0 es ih =>
          intro hP hPr
          rw [List.map_cons, List.pairwise_cons] at hP
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hP.2 (fun e he => hPr e (List.mem_cons_of_mem e0 he))⟩
          intro hMem
          simp only [List.mem_map] at hMem
          rcases hMem with ⟨e1, he1, hgEq⟩
          have hLt : e0.1.val / (q * q) < e1.1.val / (q * q) :=
            hP.1 (e1.1.val / (q * q)) (List.mem_map_of_mem he1)
          have hP0 := hPr e0 List.mem_cons_self
          have hP1 := hPr e1 (List.mem_cons_of_mem e0 he1)
          have hDiv0 : (e0.1.val / (q * q)) / s ^ (k + 1) < k + 1 :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hP0.1 (Nat.mul_comm (k + 1) (s ^ (k + 1))))
          have hDiv1 : (e1.1.val / (q * q)) / s ^ (k + 1) < k + 1 :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hP1.1 (Nat.mul_comm (k + 1) (s ^ (k + 1))))
          have hDivEq : (e0.1.val / (q * q)) / s ^ (k + 1) =
              (e1.1.val / (q * q)) / s ^ (k + 1) := by
            have hv := congrArg Fin.val hgEq
            dsimp only [g] at hv
            rw [Nat.mod_eq_of_lt hDiv1, Nat.mod_eq_of_lt hDiv0] at hv
            exact hv.symm
          have hScanEq : hyperplaneScanEquiv hs (g e1) ⟨(e1.1.val / (q * q)) % s ^ (k + 1),
              Nat.mod_lt _ (Nat.pow_pos hs)⟩ =
              hyperplaneScanEquiv hs (g e1) ⟨(e0.1.val / (q * q)) % s ^ (k + 1),
                Nat.mod_lt _ (Nat.pow_pos hs)⟩ := by
            rw [hP1.2, ← hP0.2, hgEq]
          have hPosEq := congrArg Fin.val ((hyperplaneScanEquiv hs (g e1)).injective hScanEq)
          dsimp only at hPosEq
          have hFullEq : e1.1.val / (q * q) = e0.1.val / (q * q) := by
            have hMod1 := Nat.div_add_mod (e1.1.val / (q * q)) (s ^ (k + 1))
            have hMod0 := Nat.div_add_mod (e0.1.val / (q * q)) (s ^ (k + 1))
            rw [← hMod1, ← hMod0, hDivEq, hPosEq]
          omega
    exact hGen hit hPairHit hHitProps
  calc
    (detWalkVars tr).count v = hit.length := hCountEq
    _ = (hit.map g).length := (List.length_map g).symm
    _ = (hit.map g).toFinset.card := (List.toFinset_card_of_nodup hInjG).symm
    _ ≤ Fintype.card (Fin (k + 1)) := Finset.card_le_univ _
    _ = k + 1 := Fintype.card_fin (k + 1)

/-- Explicit linear-size deterministic `BP_{k+1}` upper bound for `HSP_q^{k+1}`. -/
def hspUpperBP (q k s : Nat) (hq : 0 < q) (hs : 0 < s) : SyntacticBP (s ^ (k + 1)) :=
  hspBlockBP q k s hq hs true

/-- `hspUpperBP` computes `HSP_q^{k+1}` identically. -/
theorem hspUpperBP_computes (q k s : Nat) (hq : 0 < q) (hs : 0 < s) :
    (hspUpperBP q k s hq hs).Computes (HSP q k s hs) := by
  intro x
  simpa [hspUpperBP] using hspBlockBP_eval q k s hq hs true x

/-- `hspUpperBP` is syntactic read-`(k + 1)`. -/
theorem hspUpperBP_isReadK (q k s : Nat) (hq : 0 < q) (hs : 0 < s) :
    (hspUpperBP q k s hq hs).IsReadK (k + 1) :=
  hspBlockBP_isReadK q k s hq hs true

/-- Explicit linear size of `hspUpperBP`: `(k + 1) * s ^ (k + 1) * q^2 + 2`. -/
theorem hspUpperBP_size (q k s : Nat) (hq : 0 < q) (hs : 0 < s) :
    (hspUpperBP q k s hq hs).size = (k + 1) * s ^ (k + 1) * q * q + 2 := rfl

/-- Explicit linear-size deterministic `BP_{k+1}` upper bound for `CHSP_q^{k+1}`. -/
@[reducible] def chspUpperBP (q k s : Nat) (hq : 0 < q) (hs : 0 < s) :
    SyntacticBP (2 * s ^ (k + 1)) :=
  let raw := seqAndBP (hspBlockBP q k s hq hs false) (hspBlockBP q k s hq hs false)
  { numVertices := raw.numVertices
    start := raw.start
    isSink := raw.isSink
    var := fun u => ⟨(raw.var u).val, by omega⟩
    next := raw.next
    out := raw.out
    rank := raw.rank
    rank_lt := raw.rank_lt }

private theorem chspUpperBP_eval_raw (q k s : Nat) (hq : 0 < q) (hs : 0 < s)
    (x : BoolInput (2 * s ^ (k + 1))) :
    (chspUpperBP q k s hq hs).eval x =
      (seqAndBP (hspBlockBP q k s hq hs false) (hspBlockBP q k s hq hs false)).eval
        (fun i => x ⟨i.val, by have := i.isLt; omega⟩) := by
  let raw := seqAndBP (hspBlockBP q k s hq hs false) (hspBlockBP q k s hq hs false)
  have hGen : ∀ m u, raw.rank u ≤ m →
      (chspUpperBP q k s hq hs).evalFrom x u =
        raw.evalFrom (fun i => x ⟨i.val, by have := i.isLt; omega⟩) u := by
    intro m
    induction m with
    | zero =>
        intro u hu
        have hRank0 : raw.rank u = 0 := Nat.eq_zero_of_le_zero hu
        have hSink : raw.isSink u = true := by
          cases hs0 : raw.isSink u with
          | true => rfl
          | false => have := raw.rank_lt u false hs0; omega
        have hSinkC : (chspUpperBP q k s hq hs).isSink u = true := hSink
        rw [SyntacticBP.evalFrom_sink _ x hSinkC, SyntacticBP.evalFrom_sink raw _ hSink]
    | succ m ih =>
        intro u hu
        cases hs0 : raw.isSink u with
        | true =>
            have hSinkC : (chspUpperBP q k s hq hs).isSink u = true := hs0
            rw [SyntacticBP.evalFrom_sink _ x hSinkC, SyntacticBP.evalFrom_sink raw _ hs0]
        | false =>
            have hNonSinkC : (chspUpperBP q k s hq hs).isSink u = false := hs0
            rw [SyntacticBP.evalFrom_step _ x hNonSinkC, SyntacticBP.evalFrom_step raw _ hs0]
            have hlt := raw.rank_lt u (x ⟨(raw.var u).val, by omega⟩) hs0
            exact ih (raw.next u (x ⟨(raw.var u).val, by omega⟩)) (by omega)
  exact hGen (raw.rank raw.start) raw.start le_rfl

/-- `chspUpperBP` computes `CHSP_q^{k+1}` identically. -/
theorem chspUpperBP_computes (q k s : Nat) (hq : 0 < q) (hs : 0 < s) :
    (chspUpperBP q k s hq hs).Computes (CHSP q k s hs) := by
  intro x
  rw [chspUpperBP_eval_raw, seqAndBP_eval, hspBlockBP_eval, hspBlockBP_eval]
  have hBeqFalse : ∀ b : Bool, (b == false) = !b := by decide
  simp only [CHSP, hBeqFalse]
  rfl

/-- `chspUpperBP` is syntactic read-`(k + 1)`. -/
theorem chspUpperBP_isReadK (q k s : Nat) (hq : 0 < q) (hs : 0 < s) :
    (chspUpperBP q k s hq hs).IsReadK (k + 1) := by
  let raw := seqAndBP (hspBlockBP q k s hq hs false) (hspBlockBP q k s hq hs false)
  have hRaw := seqAndBP_isReadK (hspBlockBP_isReadK q k s hq hs false)
    (hspBlockBP_isReadK q k s hq hs false)
  intro u w tr hw v
  let emb : Fin (s ^ (k + 1) + s ^ (k + 1)) → Fin (2 * s ^ (k + 1)) :=
    fun a => ⟨a.val, by have := a.isLt; omega⟩
  have hLift : ∃ rtr, DetWalk raw u w rtr ∧
      (detWalkVars rtr).map emb = detWalkVars tr := by
    induction hw with
    | nil u =>
        let u' : Fin raw.numVertices := u
        exact ⟨[], DetWalk.nil u', rfl⟩
    | @step u v0 w b hNs hv rest _ ih =>
        rcases ih with ⟨rtr, hrWalk, hVars⟩
        have hNsRaw : raw.isSink u = false := hNs
        refine ⟨(u, b, raw.var u) :: rtr, DetWalk.step b hNsRaw hv hrWalk, ?_⟩
        change emb (raw.var u) :: List.map emb (detWalkVars rtr) =
          (chspUpperBP q k s hq hs).var u :: detWalkVars rest
        rw [hVars]
  rcases hLift with ⟨rtr, hrWalk, hVars⟩
  rw [← hVars]
  let v0 : Fin (s ^ (k + 1) + s ^ (k + 1)) := ⟨v.val, by have := v.isLt; omega⟩
  have hInj : Function.Injective emb := by
    intro a b hab
    exact Fin.ext (congrArg (Fin.val : Fin (2 * s ^ (k + 1)) → Nat) hab)
  have hEqV : emb v0 = v := by ext; rfl
  conv_lhs => rw [← hEqV]
  rw [List.count_map_of_injective (detWalkVars rtr) emb hInj v0]
  exact hRaw u w rtr hrWalk v0

/-- Explicit linear size of `chspUpperBP`: `2 * ((k + 1) * s ^ (k + 1) * q^2 + 2)`. -/
theorem chspUpperBP_size (q k s : Nat) (hq : 0 < q) (hs : 0 < s) :
    (chspUpperBP q k s hq hs).size = 2 * ((k + 1) * s ^ (k + 1) * q * q + 2) := by
  dsimp [SyntacticBP.size, chspUpperBP, seqAndBP, hspBlockBP]
  omega

end PNP.Thathachar98




