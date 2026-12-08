/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Read-Once Nondeterministic Branching Programs (`1-NBP`) & Binary Evasion Core

This module establishes the foundational model of **semantic read-once nondeterministic branching
programs** (`SemanticNBP n d`, or `1-NBP` over domain `Fin d`) and formalizes the `|D| = 2`
bottleneck-evasion phenomenon of Cook, Edmonds, Medabalimi, and Pitassi (2016,
`doi:10.4230/LIPIcs.ICALP.2016.36`):

1. **Branching Program Semantics & Guarded Programs (`Section 1`):**
   Defines `SemanticNBP n d` (vertices `Fin numVertices`, `start`, `accept`, labeled edges
   `NBPEdge numVertices n d`), walks (`IsWalkFrom`), input-consistent paths (`PathConsistent`),
   semantic read-once predicates (`IsSemanticReadOnceAllReachable`, `IsSemanticReadOnceAccept`),
   syntactic read-once (`IsSyntacticReadOnce`), generalized finite-alphabet programs
   (`GenSemanticNBP`), and multi-value guarded branching programs (`GuardedNBP`) with a
   vertex-preserving compiler `expandGuards`.
2. **Simple Paths & Syntactic Rectangle Lower Bounds (`Section 2`):**
   Proves that under `IsSemanticReadOnceAccept`, every consistent accepting path is a simple path
   with `p.length < P.numVertices` and `p.length ≤ n` (`simple_path_of_semantic_read_once`).
   Defines syntactic prefix/suffix variable sets `VarsPre` and `VarsSuf`, proving
   `varsPre_disjoint_varsSuf` and the single-cut combinatorial rectangle lower bound under
   `IsSyntacticReadOnce`.
3. **Semantic `(*)` Cross-Consistency & Multi-Cut Partition Decomposition (`Section 3`):**
   Defines semantic prefix/suffix fibers (`PrefixAccepts`, `SuffixAccepts`) and proves the
   exact semantic cross-consistency property `(*)` (`semantic_cross_consistency`): for any cut
   vertex `v` and distinct prefix variable subsets `S ≠ S'` of equal cardinality, every
   `a ∈ PrefixAccepts P v S` and `b' ∈ SuffixAccepts P v (univ \ S')` must disagree on some
   coordinate `i ∈ S \ S'`. Also proves the multi-cut partition decomposition
   (`twoCut_partition_decompose`) used for `|D| ≥ 3` lower bounds.
4. **CEMP '16 Binary `|D| = 2` Hamming-Weight `O(n^2)` Evasion (`Section 4`):**
   Constructs the explicit `≤ n^2 + 3`-vertex binary branching program `hwPhaseSplitNBP n w`
   computing `hammingWeight x = w`, proves the strongest read-once invariant
   `IsSemanticReadOnceAllReachable`, proves exact acceptance, and demonstrates maximal syntactic
   evasion at `n = 2 * m, w = m`: a single bottleneck vertex `mid` carries all
   `Nat.choose (2 * m) m ≥ 2 ^ (2 * m) / (2 * m + 1)` accepting inputs while every fixed-`S`
   cut rectangle has cardinality `1` and `VarsPre P mid = VarsSuf P mid = Finset.univ`.
-/

set_option autoImplicit false

namespace PNP.SemanticReadOnce

open scoped BigOperators

/-! ## Section 1: Branching Program Model, Guarded Compilation & Read-Once Predicates -/

/-- A directed transition edge in a `1-NBP` over `n` variables and domain `Fin d`. -/
structure NBPEdge (numVertices n d : Nat) where
  -- Source vertex of the edge.
  src : Fin numVertices
  -- Destination vertex of the edge.
  dst : Fin numVertices
  -- Input coordinate queried by the edge.
  var : Fin n
  -- Required value of coordinate `var`.
  val : Fin d
  deriving DecidableEq, Repr

/-- A nondeterministic branching program on `n` variables over alphabet `Fin d`.
Every vertex lies in `Fin numVertices`, ensuring `0 < numVertices` whenever `start` exists. -/
structure SemanticNBP (n d : Nat) where
  -- Number of vertices (state complexity) of the branching program.
  numVertices : Nat
  -- Distinguished initial vertex.
  start : Fin numVertices
  -- Distinguished accepting sink vertex.
  accept : Fin numVertices
  -- List of labeled directed edges.
  edges : List (NBPEdge numVertices n d)

/-- Generalized nondeterministic branching program over an arbitrary finite alphabet `D`. -/
structure GenSemanticNBP (n : Nat) (D : Type*) where
  -- Number of vertices of the branching program.
  numVertices : Nat
  -- Distinguished initial vertex.
  start : Fin numVertices
  -- Distinguished accepting sink vertex.
  accept : Fin numVertices
  -- Directed edges labeled by variable index and expected domain value.
  edges : List (Fin numVertices × Fin numVertices × Fin n × D)

/-- Valid directed walk in `P` starting at `u` and ending at `v`. -/
def IsWalkFrom {n d : Nat} (P : SemanticNBP n d) :
    Fin P.numVertices → Fin P.numVertices → List (NBPEdge P.numVertices n d) → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => e ∈ P.edges ∧ e.src = u ∧ IsWalkFrom P e.dst v rest

/-- Concatenation of two walks preserves `IsWalkFrom`. -/
theorem IsWalkFrom.append {n d : Nat} {P : SemanticNBP n d} {u v w : Fin P.numVertices}
    {p q : List (NBPEdge P.numVertices n d)}
    (hp : IsWalkFrom P u v p) (hq : IsWalkFrom P v w q) :
    IsWalkFrom P u w (p ++ q) := by
  induction p generalizing u with
  | nil =>
      subst hp
      simpa using hq
  | cons e rest ih =>
      rcases hp with ⟨he, hsrc, hrest⟩
      exact ⟨he, hsrc, ih hrest⟩

/-- Splitting a walk at an arbitrary prefix length `k ≤ p.length`. -/
theorem IsWalkFrom.split_at {n d : Nat} {P : SemanticNBP n d} {u w : Fin P.numVertices}
    {p : List (NBPEdge P.numVertices n d)} (hp : IsWalkFrom P u w p)
    {k : Nat} (hk : k ≤ p.length) :
    ∃ v : Fin P.numVertices,
      IsWalkFrom P u v (p.take k) ∧ IsWalkFrom P v w (p.drop k) := by
  induction p generalizing u k with
  | nil =>
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨u, rfl, hp⟩
  | cons e rest ih =>
      cases k with
      | zero => exact ⟨u, rfl, hp⟩
      | succ k' =>
          rcases hp with ⟨he, hsrc, hrest⟩
          have hk' : k' ≤ rest.length := Nat.le_of_succ_le_succ hk
          rcases ih hrest hk' with ⟨v, htake, hdrop⟩
          exact ⟨v, ⟨he, hsrc, htake⟩, hdrop⟩

/-- Input consistency of a sequence of edges with assignment `x : Fin n → Fin d`. -/
def PathConsistent {N n d : Nat} (x : Fin n → Fin d) (p : List (NBPEdge N n d)) : Prop :=
  ∀ e ∈ p, x e.var = e.val

/-- Input consistency distributes over list append. -/
theorem pathConsistent_append {N n d : Nat} {x : Fin n → Fin d}
    {p q : List (NBPEdge N n d)} :
    PathConsistent x (p ++ q) ↔ PathConsistent x p ∧ PathConsistent x q := by
  simp only [PathConsistent, List.mem_append]
  constructor
  · intro h
    exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨hp, hq⟩ e (he | he)
    · exact hp e he
    · exact hq e he

/-- A path is read-once if its sequence of queried variables has no duplicates. -/
def PathReadOnce {N n d : Nat} (p : List (NBPEdge N n d)) : Prop :=
  (p.map NBPEdge.var).Nodup

/-- Finset of variables queried along a path. -/
def PathVars {N n d : Nat} (p : List (NBPEdge N n d)) : Finset (Fin n) :=
  (p.map NBPEdge.var).toFinset

/-- For any read-once path, the cardinality of `PathVars p` equals `p.length`. -/
theorem pathVars_card_of_readOnce {N n d : Nat} {p : List (NBPEdge N n d)}
    (hro : PathReadOnce p) : (PathVars p).card = p.length := by
  unfold PathVars
  rw [List.toFinset_card_of_nodup hro, List.length_map]

/-- Membership in `PathVars p` means some edge in `p` queries that variable. -/
theorem mem_pathVars_iff {N n d : Nat} {p : List (NBPEdge N n d)} {i : Fin n} :
    i ∈ PathVars p ↔ ∃ e ∈ p, e.var = i := by
  simp [PathVars]

/-- Splitting a read-once concatenated path produces read-once halves with disjoint variable sets. -/
theorem pathReadOnce_append_iff {N n d : Nat} {p q : List (NBPEdge N n d)} :
    PathReadOnce (p ++ q) ↔
      PathReadOnce p ∧ PathReadOnce q ∧ Disjoint (PathVars p) (PathVars q) := by
  unfold PathReadOnce PathVars
  rw [List.map_append, List.nodup_append]
  simp only [Finset.disjoint_left, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hp, hq, hdisj⟩
    refine ⟨hp, hq, fun i ⟨e1, he1, he1v⟩ ⟨e2, he2, he2v⟩ => ?_⟩
    exact hdisj e1.var ⟨e1, he1, rfl⟩ e2.var ⟨e2, he2, rfl⟩ (he1v.trans he2v.symm)
  · rintro ⟨hp, hq, hdisj⟩
    refine ⟨hp, hq, fun _ ⟨e1, he1, he1v⟩ _ ⟨e2, he2, he2v⟩ heq => ?_⟩
    exact hdisj ⟨e1, he1, rfl⟩ ⟨e2, he2, he2v.trans (heq.symm.trans he1v.symm)⟩

/-- A consistent accepting computation path from `start` to `accept` on input `x`. -/
def AcceptsPath {n d : Nat} (P : SemanticNBP n d) (x : Fin n → Fin d)
    (p : List (NBPEdge P.numVertices n d)) : Prop :=
  IsWalkFrom P P.start P.accept p ∧ PathConsistent x p

/-- Exact acceptance of Boolean function `f : (Fin n → Fin d) → Bool` by `P`. -/
def Accepts {n d : Nat} (P : SemanticNBP n d) (f : (Fin n → Fin d) → Bool) : Prop :=
  ∀ x, f x = true ↔ ∃ p, AcceptsPath P x p

/-- Strong semantic read-once: every input-consistent walk from `start` to any vertex `v`
queries each variable at most once. -/
def IsSemanticReadOnceAllReachable {n d : Nat} (P : SemanticNBP n d) : Prop :=
  ∀ x v p, IsWalkFrom P P.start v p → PathConsistent x p → PathReadOnce p

/-- Weak semantic read-once: every input-consistent accepting walk from `start` to `accept`
queries each variable at most once. Lower bounds under this predicate hold a fortiori under
stronger semantic and syntactic read-once definitions. -/
def IsSemanticReadOnceAccept {n d : Nat} (P : SemanticNBP n d) : Prop :=
  ∀ x p, AcceptsPath P x p → PathReadOnce p

/-- Syntactic read-once: every structural walk from `start` to any vertex `v` queries each
variable at most once, regardless of input consistency. -/
def IsSyntacticReadOnce {n d : Nat} (P : SemanticNBP n d) : Prop :=
  ∀ v p, IsWalkFrom P P.start v p → PathReadOnce p

/-- Strict implication: syntactic read-once implies strong semantic read-once. -/
theorem isSyntacticReadOnce_implies_allReachable {n d : Nat} {P : SemanticNBP n d}
    (hsyn : IsSyntacticReadOnce P) : IsSemanticReadOnceAllReachable P :=
  fun _ v p hw _ => hsyn v p hw

/-- Strict implication: strong semantic read-once implies accepting-path semantic read-once. -/
theorem isAllReachable_implies_accept {n d : Nat} {P : SemanticNBP n d}
    (hall : IsSemanticReadOnceAllReachable P) : IsSemanticReadOnceAccept P :=
  fun x p ⟨hw, hcons⟩ => hall x P.accept p hw hcons

/-- A guarded edge carrying an allowed Finset of domain values on one variable. -/
structure GuardedEdge (numVertices n d : Nat) where
  -- Source vertex of the guarded edge.
  src : Fin numVertices
  -- Destination vertex of the guarded edge.
  dst : Fin numVertices
  -- Variable queried by the guarded edge.
  var : Fin n
  -- Allowed domain values on `var`.
  allowed : Finset (Fin d)

/-- Nondeterministic branching program with multi-value guarded edges. -/
structure GuardedNBP (n d : Nat) where
  -- Number of vertices of the guarded program.
  numVertices : Nat
  -- Distinguished initial vertex.
  start : Fin numVertices
  -- Distinguished accepting sink vertex.
  accept : Fin numVertices
  -- Guarded transition edges.
  edges : List (GuardedEdge numVertices n d)

/-- Vertex-preserving compiler expanding multi-value guarded edges into single-value `SemanticNBP`
edges without adding vertices. -/
def expandGuards {n d : Nat} (G : GuardedNBP n d) : SemanticNBP n d where
  numVertices := G.numVertices
  start := G.start
  accept := G.accept
  edges := G.edges.flatMap fun ge =>
    (List.finRange d).filterMap fun v =>
      if v ∈ ge.allowed then some ⟨ge.src, ge.dst, ge.var, v⟩ else none

/-- Guard expansion preserves `numVertices` identically. -/
theorem expandGuards_numVertices {n d : Nat} (G : GuardedNBP n d) :
    (expandGuards G).numVertices = G.numVertices := rfl

/-- Membership characterization for edges produced by `expandGuards`. -/
theorem mem_expandGuards_edges {n d : Nat} (G : GuardedNBP n d)
    (e : NBPEdge G.numVertices n d) :
    e ∈ (expandGuards G).edges ↔
      ∃ ge ∈ G.edges, e.src = ge.src ∧ e.dst = ge.dst ∧ e.var = ge.var ∧ e.val ∈ ge.allowed := by
  unfold expandGuards
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨ge, hge, v, hif⟩
    by_cases hv : v ∈ ge.allowed
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hif
      injection hif with heq
      subst heq
      exact ⟨ge, hge, rfl, rfl, rfl, hv⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
      cases hif
  · rintro ⟨ge, hge, hsrc, hdst, hvar, hmem⟩
    refine ⟨ge, hge, e.val, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
    cases e
    simp only at hsrc hdst hvar
    subst hsrc hdst hvar
    rfl

/-- Translation of a `GenSemanticNBP n (Fin d)` into a canonical `SemanticNBP n d`. -/
def genToSemanticNBP {n d : Nat} (G : GenSemanticNBP n (Fin d)) : SemanticNBP n d where
  numVertices := G.numVertices
  start := G.start
  accept := G.accept
  edges := G.edges.map fun ⟨s, t, i, v⟩ => ⟨s, t, i, v⟩

/-! ## Section 2: Simple-Path Bounds & Syntactic Rectangle Disjointness -/

/-- Sequence of vertices visited along a walk starting from `u`. -/
def WalkVertices {N n d : Nat} (u : Fin N) : List (NBPEdge N n d) → List (Fin N)
  | [] => [u]
  | e :: rest => u :: WalkVertices e.dst rest

/-- Length of `WalkVertices u p` equals `p.length + 1`. -/
theorem walkVertices_length {N n d : Nat} (u : Fin N) (p : List (NBPEdge N n d)) :
    (WalkVertices u p).length = p.length + 1 := by
  induction p generalizing u with
  | nil => rfl
  | cons e rest ih => simp [WalkVertices, ih]

/-- Splitting a walk `WalkVertices u p` at a repeated vertex extracts a non-empty sub-walk loop
whose endpoints coincide. -/
private theorem exists_cycle_of_not_nodup {n d : Nat} {P : SemanticNBP n d}
    {u v : Fin P.numVertices} {p : List (NBPEdge P.numVertices n d)}
    (hw : IsWalkFrom P u v p) (hnodup : ¬ (WalkVertices u p).Nodup) :
    ∃ (p1 cyc p2 : List (NBPEdge P.numVertices n d)) (w : Fin P.numVertices),
      p = p1 ++ cyc ++ p2 ∧ cyc ≠ [] ∧
      IsWalkFrom P u w p1 ∧ IsWalkFrom P w w cyc ∧ IsWalkFrom P w v p2 := by
  induction p generalizing u with
  | nil =>
      simp [WalkVertices] at hnodup
  | cons e rest ih =>
      rcases hw with ⟨he, hsrc, hrest⟩
      rw [WalkVertices, List.nodup_cons] at hnodup
      by_cases hmem : u ∈ WalkVertices e.dst rest
      · clear ih
        suffices h : ∀ (u0 : Fin P.numVertices) (r : List (NBPEdge P.numVertices n d)),
            IsWalkFrom P u0 v r → u ∈ WalkVertices u0 r →
            ∃ (c p2 : List (NBPEdge P.numVertices n d)),
              r = c ++ p2 ∧ IsWalkFrom P u0 u c ∧ IsWalkFrom P u v p2 by
          rcases h e.dst rest hrest hmem with ⟨c, p2, hr, hc, hp2⟩
          refine ⟨[], e :: c, p2, u, ?_, List.cons_ne_nil _ _, rfl, ⟨he, hsrc, hc⟩, hp2⟩
          simp [hr]
        intro u0 r
        induction r generalizing u0 with
        | nil =>
            intro hr hm
            simp [WalkVertices] at hm
            subst hm
            exact ⟨[], [], rfl, rfl, hr⟩
        | cons e' r' ihr =>
            intro hr hm
            rcases hr with ⟨he', hsrc', hr'⟩
            rw [WalkVertices, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact ⟨[], e' :: r', rfl, rfl, ⟨he', hsrc', hr'⟩⟩
            · rcases ihr e'.dst hr' hm' with ⟨c, p2, hr'_eq, hc, hp2⟩
              exact ⟨e' :: c, p2, by simp [hr'_eq], ⟨he', hsrc', hc⟩, hp2⟩
      · have hnot : ¬ (WalkVertices e.dst rest).Nodup := fun hnd => hnodup ⟨hmem, hnd⟩
        rcases ih hrest hnot with ⟨p1, cyc, p2, w, hr_eq, hne, hp1, hcyc, hp2⟩
        refine ⟨e :: p1, cyc, p2, w, ?_, hne, ⟨he, hsrc, hp1⟩, hcyc, hp2⟩
        simp [hr_eq, List.cons_append]

/-- Under weak semantic read-once (`IsSemanticReadOnceAccept`), every consistent accepting path
visits each vertex at most once (`(WalkVertices P.start p).Nodup`), hence has length strictly less
than `P.numVertices` and at most `n`. -/
theorem simple_path_of_semantic_read_once {n d : Nat} {P : SemanticNBP n d}
    (hsem : IsSemanticReadOnceAccept P) {x : Fin n → Fin d}
    {p : List (NBPEdge P.numVertices n d)} (hacc : AcceptsPath P x p) :
    (WalkVertices P.start p).Nodup ∧ p.length < P.numVertices ∧ p.length ≤ n := by
  have hro : PathReadOnce p := hsem x p hacc
  have hnd : (WalkVertices P.start p).Nodup := by
    by_contra hnot
    rcases exists_cycle_of_not_nodup hacc.1 hnot with
      ⟨p1, cyc, p2, w, hp_eq, hne, hp1, hcyc, hp2⟩
    have hcons : PathConsistent x (p1 ++ cyc ++ cyc ++ p2) := by
      have horig : PathConsistent x (p1 ++ cyc ++ p2) := hp_eq ▸ hacc.2
      rw [pathConsistent_append, pathConsistent_append] at horig
      rcases horig with ⟨⟨hc1, hc_cyc⟩, hc2⟩
      rw [pathConsistent_append, pathConsistent_append, pathConsistent_append]
      exact ⟨⟨⟨hc1, hc_cyc⟩, hc_cyc⟩, hc2⟩
    have hwalk : IsWalkFrom P P.start P.accept (p1 ++ cyc ++ cyc ++ p2) :=
      ((hp1.append hcyc).append hcyc).append hp2
    cases cyc with
    | nil => exact hne rfl
    | cons e0 rest0 =>
        have hro_dup : PathReadOnce ((p1 ++ (e0 :: rest0)) ++ ((e0 :: rest0) ++ p2)) := by
          simpa [List.append_assoc] using hsem x _ ⟨hwalk, hcons⟩
        rw [pathReadOnce_append_iff, pathReadOnce_append_iff] at hro_dup
        have hdisj : Disjoint (PathVars (p1 ++ (e0 :: rest0))) (PathVars (e0 :: rest0)) :=
          Finset.disjoint_of_subset_right
            (fun z hz => by
              rw [mem_pathVars_iff] at hz ⊢
              rcases hz with ⟨e, he, rfl⟩
              exact ⟨e, List.mem_append_left _ he, rfl⟩)
            hro_dup.2.2
        have hin1 : e0.var ∈ PathVars (p1 ++ (e0 :: rest0)) := by
          rw [mem_pathVars_iff]
          exact ⟨e0, List.mem_append_right _ List.mem_cons_self, rfl⟩
        have hin2 : e0.var ∈ PathVars (e0 :: rest0) := by
          rw [mem_pathVars_iff]
          exact ⟨e0, List.mem_cons_self, rfl⟩
        exact Finset.disjoint_left.mp hdisj hin1 hin2
  have hlen_lt : p.length < P.numVertices := by
    have hsub := hnd.length_le_card
    simp only [Fintype.card_fin, walkVertices_length] at hsub
    omega
  have hlen_le : p.length ≤ n := by
    have hsub := hro.length_le_card
    simp only [Fintype.card_fin, List.length_map] at hsub
    exact hsub
  exact ⟨hnd, hlen_lt, hlen_le⟩

open Classical in
/-- Syntactic prefix variables queried on any structural walk `start ~> v`. -/
noncomputable def VarsPre {n d : Nat} (P : SemanticNBP n d) (v : Fin P.numVertices) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ p, IsWalkFrom P P.start v p ∧ i ∈ PathVars p

open Classical in
/-- Syntactic suffix variables queried on any structural walk `v ~> accept`. -/
noncomputable def VarsSuf {n d : Nat} (P : SemanticNBP n d) (v : Fin P.numVertices) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ p, IsWalkFrom P v P.accept p ∧ i ∈ PathVars p

open Classical in
/-- Under syntactic read-once (`IsSyntacticReadOnce P`), prefix and suffix variable sets at every
vertex `v` are strictly disjoint: `Disjoint (VarsPre P v) (VarsSuf P v)`. -/
theorem varsPre_disjoint_varsSuf {n d : Nat} {P : SemanticNBP n d}
    (hsyn : IsSyntacticReadOnce P) (v : Fin P.numVertices) :
    Disjoint (VarsPre P v) (VarsSuf P v) := by
  rw [Finset.disjoint_left]
  intro i hi_pre hi_suf
  simp only [VarsPre, Finset.mem_filter, Finset.mem_univ, true_and] at hi_pre
  simp only [VarsSuf, Finset.mem_filter, Finset.mem_univ, true_and] at hi_suf
  rcases hi_pre with ⟨p, hwp, hip⟩
  rcases hi_suf with ⟨q, hwq, hiq⟩
  have hro := hsyn P.accept (p ++ q) (hwp.append hwq)
  rw [pathReadOnce_append_iff] at hro
  exact Finset.disjoint_left.mp hro.2.2 hip hiq

open Classical in
/-- Syntactic prefix acceptance set at vertex `v` over `VarsPre P v` (partial assignments
consistent with some walk `start ~> v`). -/
noncomputable def SyntacticPreRect {n d : Nat} (P : SemanticNBP n d) (v : Fin P.numVertices) :
    Finset (Fin n → Fin d) :=
  Finset.univ.filter fun x => ∃ p, IsWalkFrom P P.start v p ∧ PathConsistent x p

open Classical in
/-- Syntactic suffix acceptance set at vertex `v` over `VarsSuf P v`. -/
noncomputable def SyntacticSufRect {n d : Nat} (P : SemanticNBP n d) (v : Fin P.numVertices) :
    Finset (Fin n → Fin d) :=
  Finset.univ.filter fun x => ∃ q, IsWalkFrom P v P.accept q ∧ PathConsistent x q

open Classical in
/-- Under `IsSyntacticReadOnce P`, every pair `(x, y) ∈ SyntacticPreRect P v × SyntacticSufRect P v`
glues into an accepted input `z` matching `x` on `VarsPre P v` and `y` on `Finset.univ \ VarsPre P v`.
Therefore, syntactic `1-NBP` vertices induce genuine variable-disjoint combinatorial rectangles inside
`f⁻¹(true)`. -/
theorem syntactic_rectangle_property {n d : Nat} {P : SemanticNBP n d}
    {f : (Fin n → Fin d) → Bool} (hacc : Accepts P f) (hsyn : IsSyntacticReadOnce P)
    (v : Fin P.numVertices) {x y : Fin n → Fin d}
    (hx : x ∈ SyntacticPreRect P v) (hy : y ∈ SyntacticSufRect P v) :
    f (fun i => if i ∈ VarsPre P v then x i else y i) = true := by
  simp only [SyntacticPreRect, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp only [SyntacticSufRect, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rcases hx with ⟨p, hwp, hcx⟩
  rcases hy with ⟨q, hwq, hcy⟩
  have hdisj := varsPre_disjoint_varsSuf hsyn v
  let z : Fin n → Fin d := fun i => if i ∈ VarsPre P v then x i else y i
  have hcz_p : PathConsistent z p := by
    intro e he
    have hiv : e.var ∈ VarsPre P v := by
      simp only [VarsPre, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, hwp, mem_pathVars_iff.mpr ⟨e, he, rfl⟩⟩
    simpa [z, hiv] using hcx e he
  have hcz_q : PathConsistent z q := by
    intro e he
    have hisuf : e.var ∈ VarsSuf P v := by
      simp only [VarsSuf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, hwq, mem_pathVars_iff.mpr ⟨e, he, rfl⟩⟩
    have hinot : e.var ∉ VarsPre P v := Finset.disjoint_right.mp hdisj hisuf
    simpa [z, hinot] using hcy e he
  exact (hacc z).mpr ⟨p ++ q, hwp.append hwq, pathConsistent_append.mpr ⟨hcz_p, hcz_q⟩⟩

open Classical in
/-- Classical syntactic `1-NBP` lower bound: if every combinatorial rectangle `A × B ⊆ f⁻¹(true)`
over disjoint variable sets `(S, univ \ S)` has cardinality `≤ R`, then any syntactic `1-NBP`
for `f` in which every accepting path passes through some cut vertex `v` satisfies
`(Finset.univ.filter (fun x => f x = true)).card ≤ P.numVertices * R`. -/
theorem syntactic_rectangle_lb {n d : Nat} {P : SemanticNBP n d}
    {f : (Fin n → Fin d) → Bool} (hacc : Accepts P f) (hsyn : IsSyntacticReadOnce P)
    (R : Nat)
    (hrect : ∀ (S : Finset (Fin n)) (A : Finset (S → Fin d))
      (B : Finset ({i : Fin n // i ∉ S} → Fin d)),
      (∀ a ∈ A, ∀ b ∈ B, f (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else b ⟨i, hi⟩) = true) →
      A.card * B.card ≤ R)
    (hreach : ∀ x, f x = true → ∃ v, x ∈ SyntacticPreRect P v ∧ x ∈ SyntacticSufRect P v) :
    (Finset.univ.filter (fun x => f x = true)).card ≤ P.numVertices * R := by
  let Pos := Finset.univ.filter (fun x => f x = true)
  have hsub : Pos ⊆ Finset.univ.biUnion (fun v : Fin P.numVertices =>
      (SyntacticPreRect P v ∩ SyntacticSufRect P v)) := by
    intro x hx
    simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hreach x hx with ⟨v, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
  calc Pos.card
      ≤ (Finset.univ.biUnion (fun v : Fin P.numVertices =>
          SyntacticPreRect P v ∩ SyntacticSufRect P v)).card := Finset.card_le_card hsub
    _ ≤ ∑ v : Fin P.numVertices, (SyntacticPreRect P v ∩ SyntacticSufRect P v).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v : Fin P.numVertices, R := by
        apply Finset.sum_le_sum
        intro v _
        let S := VarsPre P v
        let A : Finset (S → Fin d) :=
          (SyntacticPreRect P v).image (fun x => fun i => x i.1)
        let B : Finset ({i : Fin n // i ∉ S} → Fin d) :=
          (SyntacticSufRect P v).image (fun y => fun i => y i.1)
        have hAB : ∀ a ∈ A, ∀ b ∈ B,
            f (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else b ⟨i, hi⟩) = true := by
          intro a ha b hb
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          have heq : (fun i => if hi : i ∈ S then x i else y i) =
              (fun i => if i ∈ VarsPre P v then x i else y i) := by
            funext i
            by_cases hi : i ∈ VarsPre P v <;> simp [S, hi]
          rw [heq]
          exact syntactic_rectangle_property hacc hsyn v hx hy
        have hR := hrect S A B hAB
        have hinj : (SyntacticPreRect P v ∩ SyntacticSufRect P v).card ≤ A.card * B.card := by
          let embed : (Fin n → Fin d) → (S → Fin d) × ({i : Fin n // i ∉ S} → Fin d) :=
            fun x => (fun i => x i.1, fun i => x i.1)
          have hinj_map : ∀ x ∈ SyntacticPreRect P v ∩ SyntacticSufRect P v,
              ∀ y ∈ SyntacticPreRect P v ∩ SyntacticSufRect P v,
              embed x = embed y → x = y := by
            intro x _ y _ heq
            funext i
            by_cases hi : i ∈ S
            · exact congrFun (Prod.ext_iff.mp heq).1 ⟨i, hi⟩
            · exact congrFun (Prod.ext_iff.mp heq).2 ⟨i, hi⟩
          have hmem : ∀ x ∈ SyntacticPreRect P v ∩ SyntacticSufRect P v,
              embed x ∈ A ×ˢ B := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
            exact Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨x, hx1, rfl⟩, Finset.mem_image.mpr ⟨x, hx2, rfl⟩⟩
          calc (SyntacticPreRect P v ∩ SyntacticSufRect P v).card
              ≤ (A ×ˢ B).card := Finset.card_le_card_of_injOn embed hmem hinj_map
            _ = A.card * B.card := Finset.card_product A B
        exact hinj.trans hR
    _ = P.numVertices * R := by simp

/-! ## Section 3: Semantic `(*)` Cross-Consistency & Multi-Cut Decomposition -/

/-- Partial assignment `a : S → Fin d` is consistent with edge `e` (if `e.var ∈ S`, then
`a ⟨e.var, _⟩ = e.val`). -/
def PartialConsistent {N n d : Nat} {S : Finset (Fin n)} (a : S → Fin d)
    (p : List (NBPEdge N n d)) : Prop :=
  ∀ e ∈ p, ∃ hi : e.var ∈ S, a ⟨e.var, hi⟩ = e.val

/-- Extension lemma: `PartialConsistent a p` holds whenever `PathVars p ⊆ S` and `p` agrees with
any global extension `x` of `a`. -/
theorem partialConsistent_of_pathConsistent {N n d : Nat} {S : Finset (Fin n)}
    {x : Fin n → Fin d} {p : List (NBPEdge N n d)}
    (hsub : PathVars p ⊆ S) (hcons : PathConsistent x p) :
    PartialConsistent (fun i : S => x i.1) p := by
  intro e he
  have hin : e.var ∈ S := hsub (mem_pathVars_iff.mpr ⟨e, he, rfl⟩)
  exact ⟨hin, hcons e he⟩

/-- Global extension preserves consistency from `PartialConsistent` when `PathVars p ⊆ S`. -/
theorem pathConsistent_of_partial {N n d : Nat} {S : Finset (Fin n)}
    {a : S → Fin d} {x : Fin n → Fin d} {p : List (NBPEdge N n d)}
    (hagree : ∀ (i : Fin n) (hi : i ∈ S), x i = a ⟨i, hi⟩)
    (hp : PartialConsistent a p) : PathConsistent x p := by
  intro e he
  rcases hp e he with ⟨hi, ha⟩
  rw [hagree e.var hi, ha]

/-- Semantic prefix fiber at vertex `v` over variable subset `S`: partial assignments `a : S → Fin d`
having a read-once walk `start ~> v` querying exactly `S` and consistent with `a`. -/
def PrefixAccepts {n d : Nat} (P : SemanticNBP n d) (v : Fin P.numVertices)
    (S : Finset (Fin n)) : Set (S → Fin d) :=
  {a | ∃ p, IsWalkFrom P P.start v p ∧ PathReadOnce p ∧ PathVars p = S ∧ PartialConsistent a p}

/-- Semantic suffix fiber at vertex `v` over variable subset `T`: partial assignments `b : T → Fin d`
having a read-once walk `v ~> accept` querying exactly `T` and consistent with `b`. -/
def SuffixAccepts {n d : Nat} (P : SemanticNBP n d) (v : Fin P.numVertices)
    (T : Finset (Fin n)) : Set (T → Fin d) :=
  {b | ∃ q, IsWalkFrom P v P.accept q ∧ PathReadOnce q ∧ PathVars q = T ∧ PartialConsistent b q}

open Classical in
/-- **CEMP '16 Semantic Cross-Consistency Property `(*)` (`semantic_cross_consistency`):**
For any semantic read-once `1-NBP` (`IsSemanticReadOnceAccept P`), any cut vertex `v`, and any two
distinct subsets `S ≠ S'` (satisfying `(S \ S').Nonempty`), every `a ∈ PrefixAccepts P v S` and
`b' ∈ SuffixAccepts P v (Finset.univ \ S')` **must disagree on at least one coordinate
`i ∈ S \ S'`**. Otherwise gluing the two half-paths gives a consistent accepting path querying
`i ∈ S ∩ (Finset.univ \ S')` twice. -/
theorem semantic_cross_consistency {n d : Nat} {P : SemanticNBP n d}
    (hsem : IsSemanticReadOnceAccept P) (v : Fin P.numVertices)
    {S S' : Finset (Fin n)} (hne : (S \ S').Nonempty)
    {a : S → Fin d} (ha : a ∈ PrefixAccepts P v S)
    {b' : (Finset.univ \ S' : Finset (Fin n)) → Fin d}
    (hb : b' ∈ SuffixAccepts P v (Finset.univ \ S')) :
    ∃ (i : Fin n) (hiS : i ∈ S) (hiS' : i ∈ Finset.univ \ S'),
      a ⟨i, hiS⟩ ≠ b' ⟨i, hiS'⟩ := by
  by_contra hagree
  push Not at hagree
  rcases ha with ⟨p, hwp, _, hpvars, hpa⟩
  rcases hb with ⟨q, hwq, _, hqvars, hqb⟩
  rcases hne with ⟨i0, hi0_diff⟩
  have hi0S : i0 ∈ S := (Finset.mem_sdiff.mp hi0_diff).1
  let d0 : Fin d := a ⟨i0, hi0S⟩
  let z' : Fin n → Fin d := fun i =>
    if hiS : i ∈ S then a ⟨i, hiS⟩
    else if hiT : i ∈ Finset.univ \ S' then b' ⟨i, hiT⟩
    else d0
  have hz_p : PathConsistent z' p := by
    refine pathConsistent_of_partial (fun i hi => ?_) hpa
    simp [z', hi]
  have hz_q : PathConsistent z' q := by
    refine pathConsistent_of_partial (fun i hi => ?_) hqb
    by_cases hiS : i ∈ S
    · rw [show z' i = a ⟨i, hiS⟩ from dite_eq_left_of_eq_true (eq_true hiS)]
      exact hagree i hiS hi
    · dsimp only [z']
      rw [dite_eq_right_of_eq_false (eq_false hiS), dite_eq_left_of_eq_true (eq_true hi)]
  have hacc : AcceptsPath P z' (p ++ q) :=
    ⟨hwp.append hwq, pathConsistent_append.mpr ⟨hz_p, hz_q⟩⟩
  have hro := hsem z' (p ++ q) hacc
  rw [pathReadOnce_append_iff, hpvars, hqvars] at hro
  have hi0T : i0 ∈ Finset.univ \ S' :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i0, (Finset.mem_sdiff.mp hi0_diff).2⟩
  exact Finset.disjoint_left.mp hro.2.2 hi0S hi0T

/-- Corollary of `semantic_cross_consistency` for equal-size distinct subsets `S ≠ S'` (`|S| = |S'|`). -/
theorem semantic_cross_consistency_of_card_eq {n d : Nat} {P : SemanticNBP n d}
    (hsem : IsSemanticReadOnceAccept P) (v : Fin P.numVertices)
    {S S' : Finset (Fin n)} (hcard : S.card = S'.card) (hne : S ≠ S')
    {a : S → Fin d} (ha : a ∈ PrefixAccepts P v S)
    {b' : (Finset.univ \ S' : Finset (Fin n)) → Fin d}
    (hb : b' ∈ SuffixAccepts P v (Finset.univ \ S')) :
    ∃ (i : Fin n) (hiS : i ∈ S) (hiS' : i ∈ Finset.univ \ S'),
      a ⟨i, hiS⟩ ≠ b' ⟨i, hiS'⟩ := by
  have hdiff : (S \ S').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hcard.symm))
  exact semantic_cross_consistency hsem v hdiff ha hb

/-- Semantic segment acceptance set between arbitrary vertices `u` and `v` over subset `S`. -/
def SegmentAccepts {n d : Nat} (P : SemanticNBP n d) (u v : Fin P.numVertices)
    (S : Finset (Fin n)) : Set (S → Fin d) :=
  {a | ∃ p, IsWalkFrom P u v p ∧ PathReadOnce p ∧ PathVars p = S ∧ PartialConsistent a p}

/-- Two-cut (`3`-part) ordered partition decomposition of full-length accepting paths in a semantic
`1-NBP`: if an accepting path for `x` has length `n`, cutting at steps `m1` and `m1 + m2`
(`m1 + m2 ≤ n`) yields a vertex pair `(v1, v2)` and three disjoint variable subsets
`S1, S2, S3` covering `Finset.univ` (`S1.card = m1`, `S2.card = m2`, `S3.card = n - m1 - m2`) such
that the restrictions of `x` lie in `SegmentAccepts P P.start v1 S1`, `SegmentAccepts P v1 v2 S2`,
and `SegmentAccepts P v2 P.accept S3`, and conversely any triple in those fibers for disjoint
`(S1, S2, S3)` composes to an accepted input of `P`. -/
theorem twoCut_partition_decompose {n d : Nat} {P : SemanticNBP n d}
    {f : (Fin n → Fin d) → Bool} (hacc : Accepts P f) (hsem : IsSemanticReadOnceAccept P)
    {m1 m2 : Nat} (hm : m1 + m2 ≤ n) :
    (∀ x, (∃ p, AcceptsPath P x p ∧ p.length = n) →
      ∃ (v1 v2 : Fin P.numVertices) (S1 S2 S3 : Finset (Fin n)),
        S1.card = m1 ∧ S2.card = m2 ∧ S3.card = n - (m1 + m2) ∧
        Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
        S1 ∪ S2 ∪ S3 = Finset.univ ∧
        (fun i : S1 => x i.1) ∈ SegmentAccepts P P.start v1 S1 ∧
        (fun i : S2 => x i.1) ∈ SegmentAccepts P v1 v2 S2 ∧
        (fun i : S3 => x i.1) ∈ SegmentAccepts P v2 P.accept S3) ∧
    (∀ (v1 v2 : Fin P.numVertices) (S1 S2 S3 : Finset (Fin n))
      (a1 : S1 → Fin d) (a2 : S2 → Fin d) (a3 : S3 → Fin d),
      Disjoint S1 S2 → Disjoint S1 S3 → Disjoint S2 S3 →
      a1 ∈ SegmentAccepts P P.start v1 S1 →
      a2 ∈ SegmentAccepts P v1 v2 S2 →
      a3 ∈ SegmentAccepts P v2 P.accept S3 →
      ∀ x : Fin n → Fin d,
        (∀ i (h : i ∈ S1), x i = a1 ⟨i, h⟩) →
        (∀ i (h : i ∈ S2), x i = a2 ⟨i, h⟩) →
        (∀ i (h : i ∈ S3), x i = a3 ⟨i, h⟩) →
        f x = true) := by
  constructor
  · intro x ⟨p, hp_acc, hlen⟩
    have hm1_le : m1 ≤ p.length := by omega
    rcases hp_acc.1.split_at hm1_le with ⟨v1, hw1, hrest1⟩
    let p1 := p.take m1
    let r1 := p.drop m1
    have hp_split1 : p = p1 ++ r1 := (List.take_append_drop m1 p).symm
    have hm2_le : m2 ≤ r1.length := by
      rw [List.length_drop, hlen]
      omega
    rcases hrest1.split_at hm2_le with ⟨v2, hw2, hw3⟩
    let p2 := r1.take m2
    let p3 := r1.drop m2
    have hr1_split : r1 = p2 ++ p3 := (List.take_append_drop m2 r1).symm
    have hp_full : p = p1 ++ p2 ++ p3 := by
      rw [hp_split1, hr1_split, ← List.append_assoc]
    have hro := hsem x p hp_acc
    rw [hp_full, pathReadOnce_append_iff, pathReadOnce_append_iff] at hro
    rcases hro with ⟨⟨hro1, hro2, hdisj12⟩, hro3, hdisj12_3⟩
    have hdisj13 : Disjoint (PathVars p1) (PathVars p3) := by
      refine Finset.disjoint_of_subset_left ?_ hdisj12_3
      intro z hz
      rw [mem_pathVars_iff] at hz ⊢
      rcases hz with ⟨e, he, rfl⟩
      exact ⟨e, List.mem_append_left _ he, rfl⟩
    have hdisj23 : Disjoint (PathVars p2) (PathVars p3) := by
      refine Finset.disjoint_of_subset_left ?_ hdisj12_3
      intro z hz
      rw [mem_pathVars_iff] at hz ⊢
      rcases hz with ⟨e, he, rfl⟩
      exact ⟨e, List.mem_append_right _ he, rfl⟩
    have hlen1 : p1.length = m1 := by simp [p1, hm1_le]
    have hlen2 : p2.length = m2 := by simp [p2, hm2_le]
    have hlen3 : p3.length = n - (m1 + m2) := by
      simp [p3, r1, hlen]
    have hc1 : (PathVars p1).card = m1 := (pathVars_card_of_readOnce hro1).trans hlen1
    have hc2 : (PathVars p2).card = m2 := (pathVars_card_of_readOnce hro2).trans hlen2
    have hc3 : (PathVars p3).card = n - (m1 + m2) := (pathVars_card_of_readOnce hro3).trans hlen3
    have hunion_card : (PathVars p1 ∪ PathVars p2 ∪ PathVars p3).card = n := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
          Finset.card_union_of_disjoint hdisj12, hc1, hc2, hc3]
      omega
    have hunion_univ : PathVars p1 ∪ PathVars p2 ∪ PathVars p3 = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hunion_card)
    have hcons_all := hp_full ▸ hp_acc.2
    rw [pathConsistent_append, pathConsistent_append] at hcons_all
    rcases hcons_all with ⟨⟨hcons1, hcons2⟩, hcons3⟩
    exact ⟨v1, v2, PathVars p1, PathVars p2, PathVars p3, hc1, hc2, hc3,
      hdisj12, hdisj13, hdisj23, hunion_univ,
      ⟨p1, hw1, hro1, rfl, partialConsistent_of_pathConsistent Finset.Subset.rfl hcons1⟩,
      ⟨p2, hw2, hro2, rfl, partialConsistent_of_pathConsistent Finset.Subset.rfl hcons2⟩,
      ⟨p3, hw3, hro3, rfl, partialConsistent_of_pathConsistent Finset.Subset.rfl hcons3⟩⟩
  · intro v1 v2 S1 S2 S3 a1 a2 a3 _ _ _ h1 h2 h3 x hx1 hx2 hx3
    rcases h1 with ⟨p1, hw1, _, _, hpa1⟩
    rcases h2 with ⟨p2, hw2, _, _, hpa2⟩
    rcases h3 with ⟨p3, hw3, _, _, hpa3⟩
    have hc1 := pathConsistent_of_partial hx1 hpa1
    have hc2 := pathConsistent_of_partial hx2 hpa2
    have hc3 := pathConsistent_of_partial hx3 hpa3
    exact (hacc x).mpr ⟨p1 ++ p2 ++ p3, (hw1.append hw2).append hw3,
      pathConsistent_append.mpr ⟨pathConsistent_append.mpr ⟨hc1, hc2⟩, hc3⟩⟩

/-! ## Section 4: CEMP '16 Binary `|D| = 2` Hamming-Weight `O(n^2)` Bottleneck Evasion -/

/-- Hamming weight (`# {i : x i = 1}`) of a binary vector `x : Fin n → Fin 2`. -/
def hammingWeight {n : Nat} (x : Fin n → Fin 2) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = 1).card

/-- Auxiliary state count for the `O(n^2)` two-phase Hamming-weight semantic `1-NBP`
(`hwPhaseSplitNBP n w`) when `1 ≤ w` and `w < n`. -/
def hwNumVertices (n w : Nat) : Nat :=
  3 + n * (w - 1) + n * (n - w - 1)

/-- Vertex budget bound `hwNumVertices n w ≤ n^2 + 3` for any `w ≤ n`. -/
theorem hwNumVertices_le (n w : Nat) (hw : w ≤ n) :
    hwNumVertices n w ≤ n ^ 2 + 3 := by
  unfold hwNumVertices
  have hsub : (w - 1) + (n - w - 1) ≤ n := by omega
  calc 3 + n * (w - 1) + n * (n - w - 1)
      = n * ((w - 1) + (n - w - 1)) + 3 := by ring
    _ ≤ n * n + 3 := Nat.add_le_add_right (Nat.mul_le_mul_left n hsub) 3
    _ = n ^ 2 + 3 := by ring

/-- Concrete start vertex `0 : Fin (hwNumVertices n w)`. -/
def hwStart (n w : Nat) : Fin (hwNumVertices n w) :=
  ⟨0, by unfold hwNumVertices; omega⟩

/-- Concrete bottleneck vertex `1 : Fin (hwNumVertices n w)`. -/
def hwMid (n w : Nat) : Fin (hwNumVertices n w) :=
  ⟨1, by unfold hwNumVertices; omega⟩

/-- Concrete accepting sink `2 : Fin (hwNumVertices n w)`. -/
def hwAccept (n w : Nat) : Fin (hwNumVertices n w) :=
  ⟨2, by unfold hwNumVertices; omega⟩

/-- Concrete Phase-1 intermediate vertex `(i, c)` (`c + 1` ones read, last at index `i`). -/
def hwP1 (n w : Nat) (i : Fin n) (c : Fin (w - 1)) : Fin (hwNumVertices n w) :=
  ⟨3 + i.1 * (w - 1) + c.1, by
    have hi : i.1 * (w - 1) + c.1 < n * (w - 1) := by
      calc i.1 * (w - 1) + c.1
          < i.1 * (w - 1) + (w - 1) := Nat.add_lt_add_left c.isLt _
        _ = (i.1 + 1) * (w - 1) := by ring
        _ ≤ n * (w - 1) := Nat.mul_le_mul_right (w - 1) i.isLt
    unfold hwNumVertices
    omega⟩

/-- Concrete Phase-2 intermediate vertex `(j, d)` (`d + 1` zeros read, last at index `j`). -/
def hwP2 (n w : Nat) (j : Fin n) (d : Fin (n - w - 1)) : Fin (hwNumVertices n w) :=
  ⟨3 + n * (w - 1) + j.1 * (n - w - 1) + d.1, by
    have hj : j.1 * (n - w - 1) + d.1 < n * (n - w - 1) := by
      calc j.1 * (n - w - 1) + d.1
          < j.1 * (n - w - 1) + (n - w - 1) := Nat.add_lt_add_left d.isLt _
        _ = (j.1 + 1) * (n - w - 1) := by ring
        _ ≤ n * (n - w - 1) := Nat.mul_le_mul_right (n - w - 1) j.isLt
    unfold hwNumVertices
    omega⟩

/-- Explicit CEMP '16 Phase-Split Binary Semantic `1-NBP` (`hwPhaseSplitNBP n w`) for `1 ≤ w < n`.
Phase 1 (`start ~> mid`) guesses strictly increasing coordinates `i_0 < ... < i_{w-1}` with
`x i_r = 1`. Phase 2 (`mid ~> accept`) guesses strictly increasing coordinates `j_0 < ... < j_{n-w-1}`
with `x j_s = 0`. Every consistent path from `start` is read-once, yet every accepting path passes
through `mid` with `VarsPre P mid = VarsSuf P mid = Finset.univ`. -/
def hwPhaseSplitNBP (n w : Nat) : SemanticNBP n 2 where
  numVertices := hwNumVertices n w
  start := hwStart n w
  accept := hwAccept n w
  edges :=
    let p1Init : List (NBPEdge (hwNumVertices n w) n 2) :=
      if h : w = 1 then
        (List.finRange n).map fun i => ⟨hwStart n w, hwMid n w, i, 1⟩
      else if hgt : 1 < w then
        (List.finRange n).map fun i =>
          ⟨hwStart n w, hwP1 n w i ⟨0, by omega⟩, i, 1⟩
      else []
    let p1Step : List (NBPEdge (hwNumVertices n w) n 2) :=
      (List.finRange n).flatMap fun i =>
        (List.finRange (w - 1)).flatMap fun c =>
          (List.finRange n).filterMap fun i' =>
            if hlt : i.1 < i'.1 then
              if hlast : c.1 + 2 = w then
                some ⟨hwP1 n w i c, hwMid n w, i', 1⟩
              else if hc : c.1 + 1 < w - 1 then
                some ⟨hwP1 n w i c, hwP1 n w i' ⟨c.1 + 1, hc⟩, i', 1⟩
              else none
            else none
    let p2Init : List (NBPEdge (hwNumVertices n w) n 2) :=
      if h : n - w = 1 then
        (List.finRange n).map fun j => ⟨hwMid n w, hwAccept n w, j, 0⟩
      else if hgt : 1 < n - w then
        (List.finRange n).map fun j =>
          ⟨hwMid n w, hwP2 n w j ⟨0, by omega⟩, j, 0⟩
      else []
    let p2Step : List (NBPEdge (hwNumVertices n w) n 2) :=
      (List.finRange n).flatMap fun j =>
        (List.finRange (n - w - 1)).flatMap fun d =>
          (List.finRange n).filterMap fun j' =>
            if hlt : j.1 < j'.1 then
              if hlast : d.1 + 2 = n - w then
                some ⟨hwP2 n w j d, hwAccept n w, j', 0⟩
              else if hd : d.1 + 1 < n - w - 1 then
                some ⟨hwP2 n w j d, hwP2 n w j' ⟨d.1 + 1, hd⟩, j', 0⟩
              else none
            else none
    p1Init ++ p1Step ++ p2Init ++ p2Step

/-- Bounds for `hwP1 n w i c` (`3 ≤ · < 3 + n * (w - 1)`). -/
private theorem hwP1_bounds {n w : Nat} (i : Fin n) (c : Fin (w - 1)) :
    3 ≤ (hwP1 n w i c).1 ∧ (hwP1 n w i c).1 < 3 + n * (w - 1) := by
  simp only [hwP1]
  have hi : i.1 * (w - 1) + c.1 < n * (w - 1) := by
    calc i.1 * (w - 1) + c.1
        < i.1 * (w - 1) + (w - 1) := Nat.add_lt_add_left c.isLt _
      _ = (i.1 + 1) * (w - 1) := by ring
      _ ≤ n * (w - 1) := Nat.mul_le_mul_right (w - 1) i.isLt
  omega

/-- Lower bound for `hwP2 n w j d` (`3 + n * (w - 1) ≤ ·`). -/
private theorem hwP2_bounds {n w : Nat} (j : Fin n) (d : Fin (n - w - 1)) :
    3 + n * (w - 1) ≤ (hwP2 n w j d).1 := by
  simp only [hwP2]
  omega

/-- Index recovery for `hwP1`. -/
private theorem hwP1_val_div {n w : Nat} (i : Fin n) (c : Fin (w - 1)) :
    ((hwP1 n w i c).1 - 3) / (w - 1) = i.1 := by
  simp only [hwP1]
  have h1 : 3 + i.1 * (w - 1) + c.1 - 3 = c.1 + i.1 * (w - 1) := by omega
  rw [h1, Nat.add_mul_div_right _ _ c.pos, Nat.div_eq_of_lt c.isLt, Nat.zero_add]

private theorem hwP1_val_mod {n w : Nat} (i : Fin n) (c : Fin (w - 1)) :
    ((hwP1 n w i c).1 - 3) % (w - 1) = c.1 := by
  simp only [hwP1]
  have h1 : 3 + i.1 * (w - 1) + c.1 - 3 = c.1 + i.1 * (w - 1) := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]

/-- Index recovery for `hwP2`. -/
private theorem hwP2_val_div {n w : Nat} (j : Fin n) (d : Fin (n - w - 1)) :
    ((hwP2 n w j d).1 - 3 - n * (w - 1)) / (n - w - 1) = j.1 := by
  simp only [hwP2]
  have h1 : 3 + n * (w - 1) + j.1 * (n - w - 1) + d.1 - 3 - n * (w - 1) =
      d.1 + j.1 * (n - w - 1) := by omega
  rw [h1, Nat.add_mul_div_right _ _ d.pos, Nat.div_eq_of_lt d.isLt, Nat.zero_add]

private theorem hwP2_val_mod {n w : Nat} (j : Fin n) (d : Fin (n - w - 1)) :
    ((hwP2 n w j d).1 - 3 - n * (w - 1)) % (n - w - 1) = d.1 := by
  simp only [hwP2]
  have h1 : 3 + n * (w - 1) + j.1 * (n - w - 1) + d.1 - 3 - n * (w - 1) =
      d.1 + j.1 * (n - w - 1) := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]

/-- Characterization of edges in `hwPhaseSplitNBP n w` as strictly increasing Phase-1 (`val = 1`)
or Phase-2 (`val = 0`) transitions. -/
private theorem mem_hwPhaseSplitNBP_edges {n w : Nat}
    (e : NBPEdge (hwNumVertices n w) n 2) (he : e ∈ (hwPhaseSplitNBP n w).edges) :
    (e.val = 1 ∧
      ((e.src = hwStart n w ∧
          ((w = 1 ∧ e.dst = hwMid n w) ∨
           (∃ hc : 0 < w - 1, e.dst = hwP1 n w e.var ⟨0, hc⟩))) ∨
       (∃ i c, e.src = hwP1 n w i c ∧ i.1 < e.var.1 ∧
          ((c.1 + 2 = w ∧ e.dst = hwMid n w) ∨
           (∃ hc : c.1 + 1 < w - 1, e.dst = hwP1 n w e.var ⟨c.1 + 1, hc⟩))))) ∨
    (e.val = 0 ∧
      ((e.src = hwMid n w ∧
          ((n - w = 1 ∧ e.dst = hwAccept n w) ∨
           (∃ hd : 0 < n - w - 1, e.dst = hwP2 n w e.var ⟨0, hd⟩))) ∨
       (∃ j d, e.src = hwP2 n w j d ∧ j.1 < e.var.1 ∧
          ((d.1 + 2 = n - w ∧ e.dst = hwAccept n w) ∨
           (∃ hd : d.1 + 1 < n - w - 1, e.dst = hwP2 n w e.var ⟨d.1 + 1, hd⟩))))) := by
  change e ∈ _ at he
  dsimp only [hwPhaseSplitNBP] at he
  rcases List.mem_append.mp he with h123 | hp2s
  · rcases List.mem_append.mp h123 with h12 | hp2i
    · rcases List.mem_append.mp h12 with hp1i | hp1s
      · left
        by_cases hw1 : w = 1
        · rw [dite_eq_left_of_eq_true (eq_true hw1)] at hp1i
          rcases List.mem_map.mp hp1i with ⟨i, _, rfl⟩
          exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨hw1, rfl⟩⟩⟩
        · rw [dite_eq_right_of_eq_false (eq_false hw1)] at hp1i
          by_cases hwgt : 1 < w
          · rw [dite_eq_left_of_eq_true (eq_true hwgt)] at hp1i
            rcases List.mem_map.mp hp1i with ⟨i, _, rfl⟩
            exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩⟩
          · rw [dite_eq_right_of_eq_false (eq_false hwgt)] at hp1i
            cases hp1i
      · left
        simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hp1s
        rcases hp1s with ⟨i, c, i', hif⟩
        by_cases hlt : i.1 < i'.1
        · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hif
          by_cases hlast : c.1 + 2 = w
          · rw [dite_eq_left_of_eq_true (eq_true hlast)] at hif
            injection hif with heq
            subst heq
            exact ⟨rfl, Or.inr ⟨i, c, rfl, hlt, Or.inl ⟨hlast, rfl⟩⟩⟩
          · rw [dite_eq_right_of_eq_false (eq_false hlast)] at hif
            by_cases hc : c.1 + 1 < w - 1
            · rw [dite_eq_left_of_eq_true (eq_true hc)] at hif
              injection hif with heq
              subst heq
              exact ⟨rfl, Or.inr ⟨i, c, rfl, hlt, Or.inr ⟨hc, rfl⟩⟩⟩
            · rw [dite_eq_right_of_eq_false (eq_false hc)] at hif
              cases hif
        · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hif
          cases hif
    · right
      by_cases hnw1 : n - w = 1
      · rw [dite_eq_left_of_eq_true (eq_true hnw1)] at hp2i
        rcases List.mem_map.mp hp2i with ⟨j, _, rfl⟩
        exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨hnw1, rfl⟩⟩⟩
      · rw [dite_eq_right_of_eq_false (eq_false hnw1)] at hp2i
        by_cases hnwgt : 1 < n - w
        · rw [dite_eq_left_of_eq_true (eq_true hnwgt)] at hp2i
          rcases List.mem_map.mp hp2i with ⟨j, _, rfl⟩
          exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩⟩
        · rw [dite_eq_right_of_eq_false (eq_false hnwgt)] at hp2i
          cases hp2i
  · right
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hp2s
    rcases hp2s with ⟨j, d, j', hif⟩
    by_cases hlt : j.1 < j'.1
    · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hif
      by_cases hlast : d.1 + 2 = n - w
      · rw [dite_eq_left_of_eq_true (eq_true hlast)] at hif
        injection hif with heq
        subst heq
        exact ⟨rfl, Or.inr ⟨j, d, rfl, hlt, Or.inl ⟨hlast, rfl⟩⟩⟩
      · rw [dite_eq_right_of_eq_false (eq_false hlast)] at hif
        by_cases hd : d.1 + 1 < n - w - 1
        · rw [dite_eq_left_of_eq_true (eq_true hd)] at hif
          injection hif with heq
          subst heq
          exact ⟨rfl, Or.inr ⟨j, d, rfl, hlt, Or.inr ⟨hd, rfl⟩⟩⟩
        · rw [dite_eq_right_of_eq_false (eq_false hd)] at hif
          cases hif
    · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hif
      cases hif

/-- `hwAccept n w` has no outgoing edges in `hwPhaseSplitNBP n w`. -/
private theorem hw_no_edge_from_accept {n w : Nat} (e : NBPEdge (hwNumVertices n w) n 2)
    (he : e ∈ (hwPhaseSplitNBP n w).edges) : e.src ≠ hwAccept n w := by
  intro hsrc
  rcases mem_hwPhaseSplitNBP_edges e he with ⟨_, h1⟩ | ⟨_, h2⟩
  · rcases h1 with ⟨h0, _⟩ | ⟨i, c, h0, _⟩
    · have hval := congrArg Fin.val (hsrc.symm.trans h0)
      simp [hwAccept, hwStart] at hval
    · have hval := congrArg Fin.val (hsrc.symm.trans h0)
      have _ := hwP1_bounds i c
      simp [hwAccept] at hval
      omega
  · rcases h2 with ⟨h0, _⟩ | ⟨j, d, h0, _⟩
    · have hval := congrArg Fin.val (hsrc.symm.trans h0)
      simp [hwAccept, hwMid] at hval
    · have hval := congrArg Fin.val (hsrc.symm.trans h0)
      have _ := hwP2_bounds j d
      simp [hwAccept] at hval
      omega

/-- Any walk starting from `hwAccept n w` must be empty. -/
private theorem hw_no_walk_from_accept {n w : Nat} {v : Fin (hwNumVertices n w)}
    {q : List (NBPEdge (hwNumVertices n w) n 2)}
    (hq : IsWalkFrom (hwPhaseSplitNBP n w) (hwAccept n w) v q) : q = [] := by
  cases q with
  | nil => rfl
  | cons e _ =>
      rcases hq with ⟨he, hsrc, _⟩
      exact absurd hsrc (hw_no_edge_from_accept e he)

/-- Any walk starting at `hwMid`, `hwAccept`, or `hwP2` has every edge labeled `val = 0`. -/
private theorem hw_walk_from_phase2_val0 {n w : Nat} :
    ∀ (u v : Fin (hwNumVertices n w)) (q : List (NBPEdge (hwNumVertices n w) n 2)),
      (u = hwMid n w ∨ u = hwAccept n w ∨ ∃ j d, u = hwP2 n w j d) →
      IsWalkFrom (hwPhaseSplitNBP n w) u v q →
      ∀ e ∈ q, e.val = 0 := by
  intro u v q hu hq e he
  induction q generalizing u with
  | nil => cases he
  | cons e1 r1 ih =>
      rcases hq with ⟨he1, hs1, hr1⟩
      have he1_spec : e1.val = 0 ∧
          (e1.dst = hwMid n w ∨ e1.dst = hwAccept n w ∨ ∃ j d, e1.dst = hwP2 n w j d) := by
        rcases mem_hwPhaseSplitNBP_edges e1 he1 with ⟨_, hbad⟩ | ⟨hv0, hok⟩
        · exfalso
          rcases hbad with ⟨h0, _⟩ | ⟨i1, c1, h1, _⟩
          · have hval : u.1 = 0 := congrArg Fin.val (hs1.symm.trans h0)
            rcases hu with rfl | rfl | ⟨j1, d1, rfl⟩
            · simp [hwMid] at hval
            · simp [hwAccept] at hval
            · have _ := hwP2_bounds j1 d1; omega
          · have hval : u.1 = (hwP1 n w i1 c1).1 := congrArg Fin.val (hs1.symm.trans h1)
            have _ := hwP1_bounds i1 c1
            rcases hu with rfl | rfl | ⟨j1, d1, rfl⟩
            · simp [hwMid] at hval; omega
            · simp [hwAccept] at hval; omega
            · have _ := hwP2_bounds j1 d1; omega
        · refine ⟨hv0, ?_⟩
          rcases hok with ⟨_, hdst⟩ | ⟨_, _, _, _, hdst⟩
          · rcases hdst with ⟨_, hd⟩ | ⟨_, hd⟩
            · exact Or.inr (Or.inl hd)
            · exact Or.inr (Or.inr ⟨_, _, hd⟩)
          · rcases hdst with ⟨_, hd⟩ | ⟨_, hd⟩
            · exact Or.inr (Or.inl hd)
            · exact Or.inr (Or.inr ⟨_, _, hd⟩)
      rw [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact he1_spec.1
      · exact ih e1.dst he1_spec.2 hr1 hmem

/-- No walk in `hwPhaseSplitNBP n w` leads from `hwP2 n w j d` back to `hwMid n w`. -/
private theorem hw_no_walk_from_p2_to_mid {n w : Nat} :
    ∀ (j : Fin n) (d : Fin (n - w - 1)) (q : List (NBPEdge (hwNumVertices n w) n 2)),
      IsWalkFrom (hwPhaseSplitNBP n w) (hwP2 n w j d) (hwMid n w) q → False := by
  intro j d q hq
  induction q generalizing j d with
  | nil =>
      have hval : (hwP2 n w j d).1 = (hwMid n w).1 := congrArg Fin.val hq
      have _ := hwP2_bounds j d
      simp [hwMid] at hval
      omega
  | cons e rest ih =>
      rcases hq with ⟨he, hsrc, hrest⟩
      rcases mem_hwPhaseSplitNBP_edges e he with ⟨_, hb⟩ | ⟨_, hok⟩
      · rcases hb with ⟨h0, _⟩ | ⟨i0, c0, h1, _⟩
        · have hval := congrArg Fin.val (hsrc.symm.trans h0)
          have _ := hwP2_bounds j d; simp [hwStart] at hval; omega
        · have hval := congrArg Fin.val (hsrc.symm.trans h1)
          have _ := hwP1_bounds i0 c0; have _ := hwP2_bounds j d; omega
      · rcases hok with ⟨h0, _⟩ | ⟨j0, d0, _, _, hdst⟩
        · have hval := congrArg Fin.val (hsrc.symm.trans h0)
          have _ := hwP2_bounds j d; simp [hwMid] at hval; omega
        · rcases hdst with ⟨_, hacc⟩ | ⟨hd1, hp2⟩
          · have hr0 := hw_no_walk_from_accept (hacc ▸ hrest)
            subst hr0
            have hval : (hwAccept n w).1 = (hwMid n w).1 :=
              congrArg Fin.val (hacc ▸ hrest)
            simp [hwAccept, hwMid] at hval
          · exact ih e.var ⟨d0.1 + 1, hd1⟩ (hp2 ▸ hrest)

/-- No non-empty walk from `hwMid n w` returns to `hwMid n w`. -/
private theorem hw_no_walk_from_mid_to_mid {n w : Nat}
    {q : List (NBPEdge (hwNumVertices n w) n 2)}
    (hq : IsWalkFrom (hwPhaseSplitNBP n w) (hwMid n w) (hwMid n w) q) : q = [] := by
  cases q with
  | nil => rfl
  | cons e rest =>
      exfalso
      rcases hq with ⟨he, hsrc, hrest⟩
      rcases mem_hwPhaseSplitNBP_edges e he with ⟨_, hb⟩ | ⟨_, hok⟩
      · rcases hb with ⟨h0, _⟩ | ⟨i0, c0, h1, _⟩
        · have hval := congrArg Fin.val (hsrc.symm.trans h0)
          simp [hwMid, hwStart] at hval
        · have hval := congrArg Fin.val (hsrc.symm.trans h1)
          have _ := hwP1_bounds i0 c0; simp [hwMid] at hval; omega
      · rcases hok with ⟨_, hdst⟩ | ⟨j0, d0, h1, _⟩
        · rcases hdst with ⟨_, hacc⟩ | ⟨hd1, hp2⟩
          · have hr0 := hw_no_walk_from_accept (hacc ▸ hrest)
            subst hr0
            have hval : (hwAccept n w).1 = (hwMid n w).1 :=
              congrArg Fin.val (hacc ▸ hrest)
            simp [hwAccept, hwMid] at hval
          · exact hw_no_walk_from_p2_to_mid e.var ⟨0, hd1⟩ rest (hp2 ▸ hrest)
        · have hval := congrArg Fin.val (hsrc.symm.trans h1)
          have _ := hwP2_bounds j0 d0; simp [hwMid] at hval; omega

/-- Phase monotonicity along any Phase-1 walk starting at `hwP1 n w i c`: every edge queried along
the walk either has `val = 0` or queries a variable strictly greater than `i.1`. -/
private theorem hw_walk_from_p1_vars {n w : Nat} {i : Fin n} {c : Fin (w - 1)}
    {v : Fin (hwNumVertices n w)} {p : List (NBPEdge (hwNumVertices n w) n 2)}
    (hw : IsWalkFrom (hwPhaseSplitNBP n w) (hwP1 n w i c) v p) :
    ∀ e ∈ p, (e.val = 1 → i.1 < e.var.1) := by
  induction p generalizing i c with
  | nil => intro e he; cases he
  | cons e0 rest ih =>
      rcases hw with ⟨he0, hsrc0, hrest⟩
      rcases mem_hwPhaseSplitNBP_edges e0 he0 with ⟨hv1, h1⟩ | ⟨_, h2⟩
      · rcases h1 with ⟨hs0, _⟩ | ⟨i0, c0, hs0, hlt0, hdst0⟩
        · exfalso
          have _ := (hwP1_bounds i c).1
          have hval : (hwP1 n w i c).1 = 0 := congrArg Fin.val (hsrc0.symm.trans hs0)
          omega
        · have hsrc_eq : hwP1 n w i c = hwP1 n w i0 c0 := hsrc0.symm.trans hs0
          have hi_eq : i.1 = i0.1 := by
            have := congrArg (fun u : Fin (hwNumVertices n w) => (u.1 - 3) / (w - 1)) hsrc_eq
            simpa [hwP1_val_div] using this
          have hlt_e0 : i.1 < e0.var.1 := hi_eq ▸ hlt0
          intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | hmem
          · intro _; exact hlt_e0
          · intro hev
            rcases hdst0 with ⟨_, hmid⟩ | ⟨hc1, hp1_dst⟩
            · have := hw_walk_from_phase2_val0 (hwMid n w) v rest (Or.inl rfl)
                (hmid ▸ hrest) e hmem
              omega
            · exact Nat.lt_trans hlt_e0 (ih (hp1_dst ▸ hrest) e hmem hev)
      · exfalso
        have _ := hwP1_bounds i c
        rcases h2 with ⟨hs0, _⟩ | ⟨j0, d0, hs0, _⟩
        · have hval : (hwP1 n w i c).1 = 1 := congrArg Fin.val (hsrc0.symm.trans hs0)
          omega
        · have hval : (hwP1 n w i c).1 = (hwP2 n w j0 d0).1 := congrArg Fin.val (hsrc0.symm.trans hs0)
          have _ := hwP2_bounds j0 d0; omega

/-- Phase monotonicity along any Phase-2 walk starting at `hwP2 n w j d`: every edge queried along
the rest of the walk has `val = 0` and queries a variable strictly greater than `j.1`. -/
private theorem hw_walk_from_p2_vars {n w : Nat} {j : Fin n} {d : Fin (n - w - 1)}
    {v : Fin (hwNumVertices n w)} {p : List (NBPEdge (hwNumVertices n w) n 2)}
    (hw : IsWalkFrom (hwPhaseSplitNBP n w) (hwP2 n w j d) v p) :
    ∀ e ∈ p, e.val = 0 ∧ j.1 < e.var.1 := by
  induction p generalizing j d with
  | nil => intro e he; cases he
  | cons e0 rest ih =>
      rcases hw with ⟨he0, hsrc0, hrest⟩
      rcases mem_hwPhaseSplitNBP_edges e0 he0 with ⟨_, h1⟩ | ⟨hv0, h2⟩
      · exfalso
        have _ := hwP2_bounds j d
        rcases h1 with ⟨hs0, _⟩ | ⟨i0, c0, hs0, _⟩
        · have hval : (hwP2 n w j d).1 = 0 := congrArg Fin.val (hsrc0.symm.trans hs0)
          omega
        · have hval : (hwP2 n w j d).1 = (hwP1 n w i0 c0).1 := congrArg Fin.val (hsrc0.symm.trans hs0)
          have _ := hwP1_bounds i0 c0; omega
      · rcases h2 with ⟨hs0, _⟩ | ⟨j0, d0, hs0, hlt0, hdst0⟩
        · exfalso
          have _ := hwP2_bounds j d
          have hval : (hwP2 n w j d).1 = 1 := congrArg Fin.val (hsrc0.symm.trans hs0)
          omega
        · have hsrc_eq : hwP2 n w j d = hwP2 n w j0 d0 := hsrc0.symm.trans hs0
          have hj_eq : j.1 = j0.1 := by
            have := congrArg (fun u : Fin (hwNumVertices n w) =>
              (u.1 - 3 - n * (w - 1)) / (n - w - 1)) hsrc_eq
            simpa [hwP2_val_div] using this
          have hlt_e0 : j.1 < e0.var.1 := hj_eq ▸ hlt0
          intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | hmem
          · exact ⟨hv0, hlt_e0⟩
          · rcases hdst0 with ⟨_, hacc⟩ | ⟨hd1, hp2_dst⟩
            · have hr0 := hw_no_walk_from_accept (hacc ▸ hrest)
              subst hr0
              cases hmem
            · have hrec := ih (hp2_dst ▸ hrest) e hmem
              exact ⟨hrec.1, Nat.lt_trans hlt_e0 hrec.2⟩

/-- **Strong semantic read-once invariant for `hwPhaseSplitNBP n w`:**
Every consistent walk between *any* two vertices `u, v` is read-once! This holds in particular for
`IsSemanticReadOnceAllReachable` and `IsSemanticReadOnceAccept`. -/
theorem hwPhaseSplitNBP_all_walks_readOnce (n w : Nat) :
    ∀ x u v p, IsWalkFrom (hwPhaseSplitNBP n w) u v p → PathConsistent x p → PathReadOnce p := by
  intro x u v p hw hc
  induction p generalizing u with
  | nil => simp [PathReadOnce]
  | cons e rest ih =>
      rcases hw with ⟨he, _, hrest⟩
      have he_x : x e.var = e.val := hc e List.mem_cons_self
      have hc_rest : PathConsistent x rest := fun e' he' => hc e' (List.mem_cons_of_mem e he')
      have ih_rest : PathReadOnce rest := ih e.dst hrest hc_rest
      rw [PathReadOnce, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih_rest⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨e', he'_mem, he'_var⟩
      have he'_x : x e'.var = e'.val := hc_rest e' he'_mem
      have hval_eq : e.val = e'.val := by rw [← he_x, ← he'_var, he'_x]
      rcases mem_hwPhaseSplitNBP_edges e he with ⟨hv1, h1⟩ | ⟨_, h2⟩
      · have he'_val1 : e'.val = 1 := hval_eq.symm.trans hv1
        rcases h1 with ⟨_, hdst⟩ | ⟨i, c, _, _, hdst⟩
        · rcases hdst with ⟨_, hmid⟩ | ⟨_, hp1⟩
          · have := hw_walk_from_phase2_val0 (hwMid n w) v rest (Or.inl rfl)
              (hmid ▸ hrest) e' he'_mem
            omega
          · have hlt := hw_walk_from_p1_vars (hp1 ▸ hrest) e' he'_mem he'_val1
            rw [he'_var] at hlt
            exact Nat.lt_irrefl _ hlt
        · rcases hdst with ⟨_, hmid⟩ | ⟨_, hp1⟩
          · have := hw_walk_from_phase2_val0 (hwMid n w) v rest (Or.inl rfl)
              (hmid ▸ hrest) e' he'_mem
            omega
          · have hlt := hw_walk_from_p1_vars (hp1 ▸ hrest) e' he'_mem he'_val1
            rw [he'_var] at hlt
            exact Nat.lt_irrefl _ hlt
      · rcases h2 with ⟨_, hdst⟩ | ⟨j, d, _, _, hdst⟩
        · rcases hdst with ⟨_, hacc⟩ | ⟨_, hp2⟩
          · have hr0 := hw_no_walk_from_accept (hacc ▸ hrest)
            subst hr0
            cases he'_mem
          · have hlt := (hw_walk_from_p2_vars (hp2 ▸ hrest) e' he'_mem).2
            rw [he'_var] at hlt
            exact Nat.lt_irrefl _ hlt
        · rcases hdst with ⟨_, hacc⟩ | ⟨_, hp2⟩
          · have hr0 := hw_no_walk_from_accept (hacc ▸ hrest)
            subst hr0
            cases he'_mem
          · have hlt := (hw_walk_from_p2_vars (hp2 ▸ hrest) e' he'_mem).2
            rw [he'_var] at hlt
            exact Nat.lt_irrefl _ hlt

/-- `hwPhaseSplitNBP n w` satisfies `IsSemanticReadOnceAllReachable`. -/
theorem hwPhaseSplitNBP_semantic_readOnce (n w : Nat) :
    IsSemanticReadOnceAllReachable (hwPhaseSplitNBP n w) :=
  fun x _ p hw hc => hwPhaseSplitNBP_all_walks_readOnce n w x _ _ p hw hc

/-- Helper: strictly increasing list of elements in `S : Finset (Fin n)`. -/
private def sortedFinList {n : Nat} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∈ S)

private theorem sortedFinList_pairwise {n : Nat} (S : Finset (Fin n)) :
    (sortedFinList S).Pairwise (· < ·) := by
  unfold sortedFinList
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simpa using hab

private theorem sortedFinList_toFinset {n : Nat} (S : Finset (Fin n)) :
    (sortedFinList S).toFinset = S := by
  ext i
  simp [sortedFinList]

private theorem sortedFinList_length {n : Nat} (S : Finset (Fin n)) :
    (sortedFinList S).length = S.card := by
  have hnd : (sortedFinList S).Nodup :=
    (sortedFinList_pairwise S).imp fun h => ne_of_lt h
  rw [← List.toFinset_card_of_nodup hnd, sortedFinList_toFinset]

/-- Exact length and step count of any walk from `hwStart n w` to `hwMid n w`: length `w`,
all edges query `val = 1`, plus constructive witness for any `w`-subset `S`. -/
private theorem hw_p1_walk_spec {n w : Nat} (hw_pos : 1 ≤ w) (hw_lt : w < n) :
    (∀ p, IsWalkFrom (hwPhaseSplitNBP n w) (hwStart n w) (hwMid n w) p →
      p.length = w ∧ ∀ e ∈ p, e.val = 1) ∧
    (∀ S : Finset (Fin n), S.card = w →
      ∃ p, IsWalkFrom (hwPhaseSplitNBP n w) (hwStart n w) (hwMid n w) p ∧
        PathReadOnce p ∧ PathVars p = S ∧ ∀ e ∈ p, e.val = 1) := by
  constructor
  · intro p hw
    cases p with
    | nil =>
        have hval : (hwStart n w).1 = (hwMid n w).1 := congrArg Fin.val hw
        simp [hwStart, hwMid] at hval
    | cons e0 rest =>
        rcases hw with ⟨he0, hsrc0, hrest⟩
        rcases mem_hwPhaseSplitNBP_edges e0 he0 with ⟨hv1, h1⟩ | ⟨_, h2⟩
        · rcases h1 with ⟨_, hdst0⟩ | ⟨i, c, hs0, _⟩
          · rcases hdst0 with ⟨hw1, hmid⟩ | ⟨hc1, hp1⟩
            · have hr0 := hw_no_walk_from_mid_to_mid (hmid ▸ hrest)
              subst hr0
              refine ⟨by change 1 = w; exact hw1.symm, fun e' he' => ?_⟩
              change e' ∈ [e0] at he'
              rw [List.mem_singleton] at he'
              subst he'; exact hv1
            · suffices htail : ∀ (i : Fin n) (c : Fin (w - 1)) (q : List _),
                  IsWalkFrom (hwPhaseSplitNBP n w) (hwP1 n w i c) (hwMid n w) q →
                  q.length + c.1 + 1 = w ∧ ∀ e' ∈ q, e'.val = 1 by
                rcases htail e0.var ⟨0, hc1⟩ rest (hp1 ▸ hrest) with ⟨hlen_r, hval_r⟩
                refine ⟨by simp; omega, fun e' he' => ?_⟩
                rw [List.mem_cons] at he'
                rcases he' with rfl | hm
                · exact hv1
                · exact hval_r e' hm
              intro i c q hq
              induction q generalizing i c with
              | nil =>
                  have hval : (hwP1 n w i c).1 = (hwMid n w).1 := congrArg Fin.val hq
                  have _ := hwP1_bounds i c; simp [hwMid] at hval; omega
              | cons e1 r1 ih1 =>
                  rcases hq with ⟨he1, hs1, hr1⟩
                  rcases mem_hwPhaseSplitNBP_edges e1 he1 with ⟨hv1', h1'⟩ | ⟨_, h2'⟩
                  · rcases h1' with ⟨h0, _⟩ | ⟨i0, c0, hs1', _, hdst1'⟩
                    · have hval : (hwP1 n w i c).1 = 0 := congrArg Fin.val (hs1.symm.trans h0)
                      have _ := hwP1_bounds i c; omega
                    · have hsrc_eq : hwP1 n w i c = hwP1 n w i0 c0 := hs1.symm.trans hs1'
                      have hc_eq : c.1 = c0.1 := by
                        have := congrArg (fun u : Fin (hwNumVertices n w) =>
                          (u.1 - 3) % (w - 1)) hsrc_eq
                        simpa [hwP1_val_mod] using this
                      rcases hdst1' with ⟨hlast, hmid1⟩ | ⟨hc_next, hp1_next⟩
                      · have hr1_0 := hw_no_walk_from_mid_to_mid (hmid1 ▸ hr1)
                        subst hr1_0
                        refine ⟨by change 1 + c.1 + 1 = w; omega, fun e'' he'' => ?_⟩
                        change e'' ∈ [e1] at he''
                        rw [List.mem_singleton] at he''
                        subst he''; exact hv1'
                      · rcases ih1 e1.var ⟨c0.1 + 1, hc_next⟩ (hp1_next ▸ hr1) with
                            ⟨hlen_r1, hval_r1⟩
                        dsimp only at hlen_r1
                        have hlen_c : (e1 :: r1).length = r1.length + 1 := rfl
                        refine ⟨by rw [hlen_c]; omega, fun e'' he'' => ?_⟩
                        rw [List.mem_cons] at he''
                        rcases he'' with rfl | hm1
                        · exact hv1'
                        · exact hval_r1 e'' hm1
                  · exfalso
                    have _ := hwP1_bounds i c
                    rcases h2' with ⟨h0, _⟩ | ⟨j0, d0, h0, _⟩
                    · have hval : (hwP1 n w i c).1 = 1 := congrArg Fin.val (hs1.symm.trans h0)
                      omega
                    · have hval : (hwP1 n w i c).1 = (hwP2 n w j0 d0).1 :=
                        congrArg Fin.val (hs1.symm.trans h0)
                      have _ := hwP2_bounds j0 d0; omega
          · exfalso
            have hval : (hwStart n w).1 = (hwP1 n w i c).1 := congrArg Fin.val (hsrc0.symm.trans hs0)
            have _ := hwP1_bounds i c; simp [hwStart] at hval; omega
        · exfalso
          rcases h2 with ⟨h0, _⟩ | ⟨j0, d0, h0, _⟩
          · have hval : (hwStart n w).1 = 1 := congrArg Fin.val (hsrc0.symm.trans h0)
            simp [hwStart] at hval
          · have hval : (hwStart n w).1 = (hwP2 n w j0 d0).1 :=
              congrArg Fin.val (hsrc0.symm.trans h0)
            have _ := hwP2_bounds j0 d0; simp [hwStart] at hval; omega
  · intro S hcard
    let sorted := sortedFinList S
    have hsorted_len : sorted.length = w := by simp [sorted, sortedFinList_length, hcard]
    have hpw : sorted.Pairwise (· < ·) := sortedFinList_pairwise S
    have hex_sorted : ∀ (k : Nat) (l : List (Fin n))
        (hlen : l.length = k) (hk1 : 1 ≤ k) (hkw : k ≤ w), l.Pairwise (· < ·) →
        ∃ (u : Fin (hwNumVertices n w)) (p : List (NBPEdge (hwNumVertices n w) n 2)),
          IsWalkFrom (hwPhaseSplitNBP n w) (hwStart n w) u p ∧
          p.map NBPEdge.var = l ∧ (∀ e ∈ p, e.val = 1) ∧
          (k = w → u = hwMid n w) ∧
          (∀ hlt : k < w,
            u = hwP1 n w (l.getLast (by intro h; simp [h] at hlen; omega))
              ⟨k - 1, by omega⟩) := by
      intro k
      induction k with
      | zero => intro l _ hk0; omega
      | succ k' ih =>
          intro l hlen _ hle hpw_l
          cases k' with
          | zero =>
              cases l with
              | nil => simp at hlen
              | cons i0 rest =>
                  cases rest with
                  | cons _ _ => simp at hlen
                  | nil =>
                      by_cases hw1 : w = 1
                      · subst hw1
                        refine ⟨hwMid n 1, [⟨hwStart n 1, hwMid n 1, i0, 1⟩],
                          ?_, rfl, by simp, fun _ => rfl, fun hlt => by omega⟩
                        refine ⟨?_, rfl, rfl⟩
                        dsimp only [hwPhaseSplitNBP]
                        exact List.mem_append_left _ (List.mem_append_left _
                          (List.mem_append_left _ (by
                            rw [dite_eq_left_of_eq_true (eq_true rfl)]
                            exact List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩)))
                      · have hc0 : 0 < w - 1 := by omega
                        refine ⟨hwP1 n w i0 ⟨0, hc0⟩,
                          [⟨hwStart n w, hwP1 n w i0 ⟨0, hc0⟩, i0, 1⟩],
                          ?_, rfl, by simp, fun heq => absurd heq.symm hw1, fun _ => rfl⟩
                        refine ⟨?_, rfl, rfl⟩
                        dsimp only [hwPhaseSplitNBP]
                        exact List.mem_append_left _ (List.mem_append_left _
                          (List.mem_append_left _ (by
                            rw [dite_eq_right_of_eq_false (eq_false hw1),
                                dite_eq_left_of_eq_true (eq_true (show 1 < w by omega))]
                            exact List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩)))
          | succ m =>
              have hne_l : l ≠ [] := by intro h; simp [h] at hlen
              let init := l.dropLast
              let i_last := l.getLast hne_l
              have hl_eq : l = init ++ [i_last] := (List.dropLast_append_getLast hne_l).symm
              have hinit_len : init.length = m + 1 := by simp [init, List.length_dropLast, hlen]
              have hinit_ne : init ≠ [] := by intro h; simp [h] at hinit_len
              have hinit_pw : init.Pairwise (· < ·) := by
                rw [hl_eq, List.pairwise_append] at hpw_l
                exact hpw_l.1
              rcases ih init hinit_len (by omega) (by omega) hinit_pw with
                ⟨u0, p0, hwp0, hmap0, hval0, _, hu0_lt⟩
              have hu0_eq : u0 = hwP1 n w (init.getLast hinit_ne) ⟨m, by omega⟩ :=
                hu0_lt (by omega)
              rw [hu0_eq] at hwp0
              let i_prev := init.getLast hinit_ne
              have hlt_prev : i_prev.1 < i_last.1 := by
                rw [hl_eq, List.pairwise_append] at hpw_l
                exact hpw_l.2.2 i_prev (List.getLast_mem hinit_ne) i_last (List.mem_singleton_self i_last)
              let u_next : Fin (hwNumVertices n w) :=
                if hdone : m + 2 = w then hwMid n w
                else hwP1 n w i_last ⟨m + 1, by omega⟩
              let he_edge : NBPEdge (hwNumVertices n w) n 2 :=
                ⟨hwP1 n w i_prev ⟨m, by omega⟩, u_next, i_last, 1⟩
              have he_mem : he_edge ∈ (hwPhaseSplitNBP n w).edges := by
                dsimp only [hwPhaseSplitNBP]
                apply List.mem_append_left
                apply List.mem_append_left
                apply List.mem_append_right
                simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
                refine ⟨i_prev, ⟨m, by omega⟩, i_last, ?_⟩
                rw [dite_eq_left_of_eq_true (eq_true hlt_prev)]
                by_cases hdone : m + 2 = w
                · rw [dite_eq_left_of_eq_true (eq_true hdone)]
                  dsimp only [he_edge, u_next]
                  rw [dite_eq_left_of_eq_true (eq_true hdone)]
                · rw [dite_eq_right_of_eq_false (eq_false hdone)]
                  have hlt1 : m + 1 < w - 1 := by omega
                  rw [dite_eq_left_of_eq_true (eq_true hlt1)]
                  dsimp only [he_edge, u_next]
                  rw [dite_eq_right_of_eq_false (eq_false hdone)]
              refine ⟨u_next, p0 ++ [he_edge], hwp0.append ⟨he_mem, rfl, rfl⟩,
                by rw [List.map_append, hmap0, hl_eq]; rfl, ?_, ?_, ?_⟩
              · intro e he
                rw [List.mem_append] at he
                rcases he with hm | hm
                · exact hval0 e hm
                · rw [List.mem_singleton] at hm
                  subst hm; rfl
              · intro hdone
                dsimp only [u_next]
                exact dite_eq_left_of_eq_true (eq_true hdone)
              · intro hlt
                dsimp only [u_next]
                exact dite_eq_right_of_eq_false (eq_false (by omega))
    rcases hex_sorted w sorted hsorted_len hw_pos (le_refl w) hpw with
      ⟨u, p, hwp, hmap, hval, hu_mid, _⟩
    rw [hu_mid rfl] at hwp
    have hro : PathReadOnce p := by
      unfold PathReadOnce
      rw [hmap]
      exact hpw.imp fun h => ne_of_lt h
    have hpv : PathVars p = S := by
      unfold PathVars
      rw [hmap]
      exact sortedFinList_toFinset S
    exact ⟨p, hwp, hro, hpv, hval⟩

/-- Exact length and step count of any walk from `hwMid n w` to `hwAccept n w`: length `n - w`,
all edges query `val = 0`, plus constructive witness for any `(n - w)`-subset `T`. -/
private theorem hw_p2_walk_spec {n w : Nat} (_hw_pos : 1 ≤ w) (hw_lt : w < n) :
    (∀ q, IsWalkFrom (hwPhaseSplitNBP n w) (hwMid n w) (hwAccept n w) q →
      q.length = n - w ∧ ∀ e ∈ q, e.val = 0) ∧
    (∀ T : Finset (Fin n), T.card = n - w →
      ∃ q, IsWalkFrom (hwPhaseSplitNBP n w) (hwMid n w) (hwAccept n w) q ∧
        PathReadOnce q ∧ PathVars q = T ∧ ∀ e ∈ q, e.val = 0) := by
  constructor
  · intro q hw
    cases q with
    | nil =>
        have hval : (hwMid n w).1 = (hwAccept n w).1 := congrArg Fin.val hw
        simp [hwMid, hwAccept] at hval
    | cons e0 rest =>
        rcases hw with ⟨he0, hsrc0, hrest⟩
        rcases mem_hwPhaseSplitNBP_edges e0 he0 with ⟨_, h1⟩ | ⟨hv0, h2⟩
        · exfalso
          rcases h1 with ⟨hs0, _⟩ | ⟨i0, c0, hs0, _⟩
          · have hval : (hwMid n w).1 = 0 := congrArg Fin.val (hsrc0.symm.trans hs0)
            simp [hwMid] at hval
          · have hval : (hwMid n w).1 = (hwP1 n w i0 c0).1 := congrArg Fin.val (hsrc0.symm.trans hs0)
            have _ := hwP1_bounds i0 c0; simp [hwMid] at hval; omega
        · rcases h2 with ⟨_, hdst0⟩ | ⟨j, d, hs0, _⟩
          · rcases hdst0 with ⟨hnw1, hacc⟩ | ⟨hd1, hp2⟩
            · have hr0 := hw_no_walk_from_accept (hacc ▸ hrest)
              subst hr0
              refine ⟨by change 1 = n - w; exact hnw1.symm, fun e' he' => ?_⟩
              change e' ∈ [e0] at he'
              rw [List.mem_singleton] at he'
              subst he'; exact hv0
            · suffices htail : ∀ (j : Fin n) (d : Fin (n - w - 1)) (r : List _),
                  IsWalkFrom (hwPhaseSplitNBP n w) (hwP2 n w j d) (hwAccept n w) r →
                  r.length + d.1 + 1 = n - w ∧ ∀ e' ∈ r, e'.val = 0 by
                rcases htail e0.var ⟨0, hd1⟩ rest (hp2 ▸ hrest) with ⟨hlen_r, hval_r⟩
                refine ⟨by simp; omega, fun e' he' => ?_⟩
                rw [List.mem_cons] at he'
                rcases he' with rfl | hm
                · exact hv0
                · exact hval_r e' hm
              intro j d r hr
              induction r generalizing j d with
              | nil =>
                  have hval : (hwP2 n w j d).1 = (hwAccept n w).1 := congrArg Fin.val hr
                  have _ := hwP2_bounds j d; simp [hwAccept] at hval; omega
              | cons e1 r1 ih1 =>
                  rcases hr with ⟨he1, hs1, hr1⟩
                  rcases mem_hwPhaseSplitNBP_edges e1 he1 with ⟨_, hb⟩ | ⟨hv0', h2'⟩
                  · exfalso
                    have _ := hwP2_bounds j d
                    rcases hb with ⟨h0, _⟩ | ⟨i0, c0, h0, _⟩
                    · have hval : (hwP2 n w j d).1 = 0 := congrArg Fin.val (hs1.symm.trans h0)
                      omega
                    · have hval : (hwP2 n w j d).1 = (hwP1 n w i0 c0).1 :=
                        congrArg Fin.val (hs1.symm.trans h0)
                      have _ := hwP1_bounds i0 c0; omega
                  · rcases h2' with ⟨h0, _⟩ | ⟨j0, d0, hs1', _, hdst1'⟩
                    · exfalso
                      have _ := hwP2_bounds j d
                      have hval : (hwP2 n w j d).1 = 1 := congrArg Fin.val (hs1.symm.trans h0)
                      omega
                    · have hsrc_eq : hwP2 n w j d = hwP2 n w j0 d0 := hs1.symm.trans hs1'
                      have hd_eq : d.1 = d0.1 := by
                        have := congrArg (fun u : Fin (hwNumVertices n w) =>
                          (u.1 - 3 - n * (w - 1)) % (n - w - 1)) hsrc_eq
                        simpa [hwP2_val_mod] using this
                      rcases hdst1' with ⟨hlast, hacc1⟩ | ⟨hd_next, hp2_next⟩
                      · have hr1_0 := hw_no_walk_from_accept (hacc1 ▸ hr1)
                        subst hr1_0
                        refine ⟨by change 1 + d.1 + 1 = n - w; omega, fun e'' he'' => ?_⟩
                        change e'' ∈ [e1] at he''
                        rw [List.mem_singleton] at he''
                        subst he''; exact hv0'
                      · rcases ih1 e1.var ⟨d0.1 + 1, hd_next⟩ (hp2_next ▸ hr1) with
                            ⟨hlen_r1, hval_r1⟩
                        dsimp only at hlen_r1
                        have hlen_c : (e1 :: r1).length = r1.length + 1 := rfl
                        refine ⟨by rw [hlen_c]; omega, fun e'' he'' => ?_⟩
                        rw [List.mem_cons] at he''
                        rcases he'' with rfl | hm1
                        · exact hv0'
                        · exact hval_r1 e'' hm1
          · exfalso
            have _ := hwP2_bounds j d
            have hval : (hwMid n w).1 = (hwP2 n w j d).1 := congrArg Fin.val (hsrc0.symm.trans hs0)
            simp [hwMid] at hval; omega
  · intro T hcard
    let sorted := sortedFinList T
    have hsorted_len : sorted.length = n - w := by simp [sorted, sortedFinList_length, hcard]
    have hpw : sorted.Pairwise (· < ·) := sortedFinList_pairwise T
    let u := n - w
    have hu_pos : 1 ≤ u := by omega
    have hex_sorted : ∀ (k : Nat) (l : List (Fin n))
        (hlen : l.length = k) (hk1 : 1 ≤ k) (hku : k ≤ u), l.Pairwise (· < ·) →
        ∃ (v : Fin (hwNumVertices n w)) (q : List (NBPEdge (hwNumVertices n w) n 2)),
          IsWalkFrom (hwPhaseSplitNBP n w) (hwMid n w) v q ∧
          q.map NBPEdge.var = l ∧ (∀ e ∈ q, e.val = 0) ∧
          (k = u → v = hwAccept n w) ∧
          (∀ hlt : k < u,
            v = hwP2 n w (l.getLast (by intro h; simp [h] at hlen; omega))
              ⟨k - 1, by omega⟩) := by
      intro k
      induction k with
      | zero => intro l _ hk0; omega
      | succ k' ih =>
          intro l hlen _ hle hpw_l
          cases k' with
          | zero =>
              cases l with
              | nil => simp at hlen
              | cons j0 rest =>
                  cases rest with
                  | cons _ _ => simp at hlen
                  | nil =>
                      by_cases hu1 : u = 1
                      · refine ⟨hwAccept n w, [⟨hwMid n w, hwAccept n w, j0, 0⟩],
                          ?_, rfl, by simp, fun _ => rfl, fun hlt => by omega⟩
                        refine ⟨?_, rfl, rfl⟩
                        dsimp only [hwPhaseSplitNBP]
                        apply List.mem_append_left
                        apply List.mem_append_right
                        rw [dite_eq_left_of_eq_true (eq_true (show n - w = 1 from hu1))]
                        exact List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
                      · have hd0 : 0 < n - w - 1 := by omega
                        refine ⟨hwP2 n w j0 ⟨0, hd0⟩,
                          [⟨hwMid n w, hwP2 n w j0 ⟨0, hd0⟩, j0, 0⟩],
                          ?_, rfl, by simp, fun heq => absurd heq.symm hu1, fun _ => rfl⟩
                        refine ⟨?_, rfl, rfl⟩
                        dsimp only [hwPhaseSplitNBP]
                        apply List.mem_append_left
                        apply List.mem_append_right
                        rw [dite_eq_right_of_eq_false (eq_false (show u ≠ 1 from hu1)),
                            dite_eq_left_of_eq_true (eq_true (show 1 < n - w by omega))]
                        exact List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
          | succ m =>
              have hne_l : l ≠ [] := by intro h; simp [h] at hlen
              let init := l.dropLast
              let j_last := l.getLast hne_l
              have hl_eq : l = init ++ [j_last] := (List.dropLast_append_getLast hne_l).symm
              have hinit_len : init.length = m + 1 := by simp [init, List.length_dropLast, hlen]
              have hinit_ne : init ≠ [] := by intro h; simp [h] at hinit_len
              have hinit_pw : init.Pairwise (· < ·) := by
                rw [hl_eq, List.pairwise_append] at hpw_l
                exact hpw_l.1
              rcases ih init hinit_len (by omega) (by omega) hinit_pw with
                ⟨v0, q0, hwq0, hmap0, hval0, _, hv0_lt⟩
              have hv0_eq : v0 = hwP2 n w (init.getLast hinit_ne) ⟨m, by omega⟩ :=
                hv0_lt (by omega)
              rw [hv0_eq] at hwq0
              let j_prev := init.getLast hinit_ne
              have hlt_prev : j_prev.1 < j_last.1 := by
                rw [hl_eq, List.pairwise_append] at hpw_l
                exact hpw_l.2.2 j_prev (List.getLast_mem hinit_ne) j_last
                  (List.mem_singleton_self j_last)
              let v_next : Fin (hwNumVertices n w) :=
                if hdone : m + 2 = n - w then hwAccept n w
                else hwP2 n w j_last ⟨m + 1, by omega⟩
              let he_edge : NBPEdge (hwNumVertices n w) n 2 :=
                ⟨hwP2 n w j_prev ⟨m, by omega⟩, v_next, j_last, 0⟩
              have he_mem : he_edge ∈ (hwPhaseSplitNBP n w).edges := by
                dsimp only [hwPhaseSplitNBP]
                apply List.mem_append_right
                simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
                refine ⟨j_prev, ⟨m, by omega⟩, j_last, ?_⟩
                rw [dite_eq_left_of_eq_true (eq_true hlt_prev)]
                by_cases hdone : m + 2 = n - w
                · rw [dite_eq_left_of_eq_true (eq_true hdone)]
                  dsimp only [he_edge, v_next]
                  rw [dite_eq_left_of_eq_true (eq_true hdone)]
                · rw [dite_eq_right_of_eq_false (eq_false hdone)]
                  have hlt1 : m + 1 < n - w - 1 := by omega
                  rw [dite_eq_left_of_eq_true (eq_true hlt1)]
                  dsimp only [he_edge, v_next]
                  rw [dite_eq_right_of_eq_false (eq_false hdone)]
              refine ⟨v_next, q0 ++ [he_edge], hwq0.append ⟨he_mem, rfl, rfl⟩,
                by rw [List.map_append, hmap0, hl_eq]; rfl, ?_, ?_, ?_⟩
              · intro e he
                rw [List.mem_append] at he
                rcases he with hm | hm
                · exact hval0 e hm
                · rw [List.mem_singleton] at hm
                  subst hm; rfl
              · intro hdone
                dsimp only [v_next]
                exact dite_eq_left_of_eq_true (eq_true hdone)
              · intro hlt
                dsimp only [v_next]
                exact dite_eq_right_of_eq_false (eq_false (by omega))
    rcases hex_sorted u sorted hsorted_len hu_pos (le_refl u) hpw with
      ⟨v, q, hwq, hmap, hval, hv_acc, _⟩
    rw [hv_acc rfl] at hwq
    have hro : PathReadOnce q := by
      unfold PathReadOnce
      rw [hmap]
      exact hpw.imp fun h => ne_of_lt h
    have hqv : PathVars q = T := by
      unfold PathVars
      rw [hmap]
      exact sortedFinList_toFinset T
    exact ⟨q, hwq, hro, hqv, hval⟩

/-- Every accepting path in `hwPhaseSplitNBP n w` (`1 ≤ w < n`) passes through `hwMid n w` at
exact step `w`. -/
private theorem hwPhaseSplitNBP_passes_mid {n w : Nat} (hw_pos : 1 ≤ w) (hw_lt : w < n)
    {x : Fin n → Fin 2} {p : List (NBPEdge (hwNumVertices n w) n 2)}
    (hacc : AcceptsPath (hwPhaseSplitNBP n w) x p) :
    ∃ (p1 p2 : List (NBPEdge (hwNumVertices n w) n 2)),
      p = p1 ++ p2 ∧
      IsWalkFrom (hwPhaseSplitNBP n w) (hwStart n w) (hwMid n w) p1 ∧
      IsWalkFrom (hwPhaseSplitNBP n w) (hwMid n w) (hwAccept n w) p2 ∧
      p1.length = w ∧ p2.length = n - w ∧
      (∀ e ∈ p1, e.val = 1) ∧ (∀ e ∈ p2, e.val = 0) := by
  have hvis : ∃ (p1 p2 : List (NBPEdge (hwNumVertices n w) n 2)),
      p = p1 ++ p2 ∧ IsWalkFrom (hwPhaseSplitNBP n w) (hwStart n w) (hwMid n w) p1 ∧
      IsWalkFrom (hwPhaseSplitNBP n w) (hwMid n w) (hwAccept n w) p2 := by
    suffices h : ∀ (u : Fin (hwNumVertices n w)) (r : List _),
        (u = hwStart n w ∨ ∃ i c, u = hwP1 n w i c) →
        IsWalkFrom (hwPhaseSplitNBP n w) u (hwAccept n w) r →
        ∃ (p1 p2 : List _), r = p1 ++ p2 ∧
          IsWalkFrom (hwPhaseSplitNBP n w) u (hwMid n w) p1 ∧
          IsWalkFrom (hwPhaseSplitNBP n w) (hwMid n w) (hwAccept n w) p2 by
      exact h (hwStart n w) p (Or.inl rfl) hacc.1
    intro u r hu hr
    induction r generalizing u with
    | nil =>
        exfalso
        rcases hu with rfl | ⟨i, c, rfl⟩
        · have hval : (hwStart n w).1 = (hwAccept n w).1 := congrArg Fin.val hr
          simp [hwStart, hwAccept] at hval
        · have hval : (hwP1 n w i c).1 = (hwAccept n w).1 := congrArg Fin.val hr
          have := hwP1_bounds i c; simp [hwAccept] at hval; omega
    | cons e rest ih =>
        rcases hr with ⟨he, hs, hrest⟩
        rcases mem_hwPhaseSplitNBP_edges e he with ⟨_, h1⟩ | ⟨_, h2⟩
        · rcases h1 with ⟨_, hdst⟩ | ⟨i, c, _, _, hdst⟩
          · rcases hdst with ⟨_, hm⟩ | ⟨hc1, hp1_dst⟩
            · exact ⟨[e], rest, rfl, ⟨he, hs, hm⟩, hm ▸ hrest⟩
            · rcases ih e.dst (Or.inr ⟨_, _, hp1_dst⟩) hrest with ⟨q1, q2, hr_eq, hq1, hq2⟩
              exact ⟨e :: q1, q2, by simp [hr_eq], ⟨he, hs, hq1⟩, hq2⟩
          · rcases hdst with ⟨_, hm⟩ | ⟨hc1, hp1_dst⟩
            · exact ⟨[e], rest, rfl, ⟨he, hs, hm⟩, hm ▸ hrest⟩
            · rcases ih e.dst (Or.inr ⟨_, _, hp1_dst⟩) hrest with ⟨q1, q2, hr_eq, hq1, hq2⟩
              exact ⟨e :: q1, q2, by simp [hr_eq], ⟨he, hs, hq1⟩, hq2⟩
        · exfalso
          rcases h2 with ⟨h0, _⟩ | ⟨j, d, h0, _⟩
          · have hval : u.1 = 1 := congrArg Fin.val (hs.symm.trans h0)
            rcases hu with rfl | ⟨i, c, rfl⟩
            · simp [hwStart] at hval
            · have := hwP1_bounds i c; omega
          · have hval : u.1 = (hwP2 n w j d).1 := congrArg Fin.val (hs.symm.trans h0)
            have hlb := hwP2_bounds j d
            rcases hu with rfl | ⟨i, c, rfl⟩
            · simp [hwStart] at hval; omega
            · have := hwP1_bounds i c; omega
  rcases hvis with ⟨p1, p2, hp_eq, hp1, hp2⟩
  rcases (hw_p1_walk_spec hw_pos hw_lt).1 p1 hp1 with ⟨hl1, hv1⟩
  rcases (hw_p2_walk_spec hw_pos hw_lt).1 p2 hp2 with ⟨hl2, hv2⟩
  exact ⟨p1, p2, hp_eq, hp1, hp2, hl1, hl2, hv1, hv2⟩

/-- Exact acceptance of `{x : hammingWeight x = w}` by `hwPhaseSplitNBP n w` whenever `1 ≤ w < n`. -/
theorem hwPhaseSplitNBP_accepts {n w : Nat} (hw_pos : 1 ≤ w) (hw_lt : w < n) :
    Accepts (hwPhaseSplitNBP n w) (fun x => decide (hammingWeight x = w)) := by
  intro x
  rw [decide_eq_true_eq]
  constructor
  · intro hwt
    let S := Finset.univ.filter fun i : Fin n => x i = 1
    let T := Finset.univ.filter fun j : Fin n => x j = 0
    have hScard : S.card = w := hwt
    have hST_disj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro i hi1 hi0
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi0
      rw [hi1] at hi0
      exact absurd hi0 (by decide)
    have hST_univ : S ∪ T = Finset.univ := by
      ext i
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases Nat.lt_succ_iff_lt_or_eq.mp (x i).isLt with h0 | h1
      · right; exact Fin.ext (by omega)
      · left; exact Fin.ext h1
    have hTcard : T.card = n - w := by
      have hsum : S.card + T.card = n := by
        rw [← Finset.card_union_of_disjoint hST_disj, hST_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases (hw_p1_walk_spec hw_pos hw_lt).2 S hScard with ⟨p1, hp1, _, hpv1, hv1⟩
    rcases (hw_p2_walk_spec hw_pos hw_lt).2 T hTcard with ⟨p2, hp2, _, hqv2, hv2⟩
    have hc1 : PathConsistent x p1 := by
      intro e he
      have him : e.var ∈ PathVars p1 := mem_pathVars_iff.mpr ⟨e, he, rfl⟩
      rw [hpv1] at him
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at him
      rw [him, hv1 e he]
    have hc2 : PathConsistent x p2 := by
      intro e he
      have him : e.var ∈ PathVars p2 := mem_pathVars_iff.mpr ⟨e, he, rfl⟩
      rw [hqv2] at him
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at him
      rw [him, hv2 e he]
    exact ⟨p1 ++ p2, hp1.append hp2, pathConsistent_append.mpr ⟨hc1, hc2⟩⟩
  · rintro ⟨p, hacc⟩
    rcases hwPhaseSplitNBP_passes_mid hw_pos hw_lt hacc with ⟨p1, p2, hp_eq, _, _, hl1, hl2, hv1, hv2⟩
    have hro : PathReadOnce (p1 ++ p2) :=
      hp_eq ▸ hwPhaseSplitNBP_semantic_readOnce n w x (hwAccept n w) p hacc.1 hacc.2
    rw [pathReadOnce_append_iff] at hro
    rcases hro with ⟨hro1, hro2, hdisj⟩
    have hcons : PathConsistent x (p1 ++ p2) := hp_eq ▸ hacc.2
    rw [pathConsistent_append] at hcons
    rcases hcons with ⟨hc1, hc2⟩
    have hc_p1 : PathVars p1 ⊆ Finset.univ.filter (fun i => x i = 1) := by
      intro i hi
      rcases mem_pathVars_iff.mp hi with ⟨e, he, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc1 e he, hv1 e he]
    have hc_p2 : PathVars p2 ⊆ Finset.univ.filter (fun j => x j ≠ 1) := by
      intro j hj
      rcases mem_pathVars_iff.mp hj with ⟨e, he, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc2 e he, hv2 e he]
      decide
    have hw1 : (PathVars p1).card = w := (pathVars_card_of_readOnce hro1).trans hl1
    have hw2 : (PathVars p2).card = n - w := (pathVars_card_of_readOnce hro2).trans hl2
    have hcard_all : (PathVars p1 ∪ PathVars p2).card = n := by
      rw [Finset.card_union_of_disjoint hdisj, hw1, hw2]
      omega
    have huniv : PathVars p1 ∪ PathVars p2 = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard_all)
    have hEq : Finset.univ.filter (fun i => x i = 1) = PathVars p1 := by
      apply Finset.Subset.antisymm _ hc_p1
      intro i hi
      have hmem : i ∈ PathVars p1 ∪ PathVars p2 := huniv ▸ Finset.mem_univ i
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · exact h1
      · exfalso
        have hnot1 := (Finset.mem_filter.mp (hc_p2 h2)).2
        exact hnot1 (Finset.mem_filter.mp hi).2
    simpa [hammingWeight, hEq] using hw1

/-- Lower bound on central binomial coefficients: `2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m`. -/
private theorem choose_central_lower (m : Nat) :
    2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  rw [← hsum]
  calc ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k
      ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
        apply Finset.sum_le_sum
        intro k _
        have hdiv : 2 * m / 2 = m := by omega
        simpa [hdiv] using Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp

open Classical in
/-- **CEMP '16 Complete Binary `|D| = 2` Bottleneck Evasion Theorem
(`cemp16_binary_bottleneck_evasion`):**
For `n = 2 * m` (`1 ≤ m`) and `w = m`, `P := hwPhaseSplitNBP (2 * m) m` satisfies:
1. Polynomial size: `P.numVertices ≤ (2 * m)^2 + 3`;
2. Strong semantic read-once: `IsSemanticReadOnceAllReachable P`;
3. Exact computation of `hammingWeight x = m`;
4. Maximal syntactic violation at `mid`: `VarsPre P mid = Finset.univ` and
   `VarsSuf P mid = Finset.univ` (hence `VarsPre P mid ∩ VarsSuf P mid = Finset.univ`);
5. Exponential bottleneck capacity vs. size-1 semantic rectangles: all
   `Nat.choose (2 * m) m` accepting inputs (at least `2 ^ (2 * m) / (2 * m + 1)`) pass through the
   single vertex `mid`, yet for every `m`-subset `S` the semantic cut fibers `PrefixAccepts P mid S`
   and `SuffixAccepts P mid (univ \ S)` are singletons `{const 1}` and `{const 0}`. -/
theorem cemp16_binary_bottleneck_evasion {m : Nat} (hm : 1 ≤ m) :
    let n := 2 * m
    let P := hwPhaseSplitNBP n m
    let mid := hwMid n m
    P.numVertices ≤ n ^ 2 + 3 ∧
    IsSemanticReadOnceAllReachable P ∧
    Accepts P (fun x => decide (hammingWeight x = m)) ∧
    VarsPre P mid = Finset.univ ∧
    VarsSuf P mid = Finset.univ ∧
    2 ^ n ≤ (n + 1) * (Finset.univ.filter fun x : Fin n → Fin 2 => hammingWeight x = m).card ∧
    (∀ x : Fin n → Fin 2, hammingWeight x = m →
      ∃ p1 p2, IsWalkFrom P P.start mid p1 ∧ IsWalkFrom P mid P.accept p2 ∧
        PathConsistent x (p1 ++ p2) ∧ p1.length = m) ∧
    (∀ S : Finset (Fin n), S.card = m →
      (∀ a ∈ PrefixAccepts P mid S, a = fun _ => 1) ∧
      (∀ b ∈ SuffixAccepts P mid (Finset.univ \ S), b = fun _ => 0)) := by
  intro n P mid
  have hm_lt : m < n := by omega
  have h1 : P.numVertices ≤ n ^ 2 + 3 := hwNumVertices_le n m (by omega)
  have h2 : IsSemanticReadOnceAllReachable P := hwPhaseSplitNBP_semantic_readOnce n m
  have h3 : Accepts P (fun x => decide (hammingWeight x = m)) := hwPhaseSplitNBP_accepts hm hm_lt
  have h4 : VarsPre P mid = Finset.univ := by
    ext i
    unfold VarsPre
    rw [Finset.mem_filter]
    refine ⟨fun _ => Finset.mem_univ i, fun _ => ⟨Finset.mem_univ i, ?_⟩⟩
    have hi_card : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1 := by
      simp [Finset.card_sdiff]
    rcases Finset.exists_subset_card_eq
        (show m - 1 ≤ (Finset.univ \ ({i} : Finset (Fin n))).card by rw [hi_card]; omega) with
      ⟨T, hTsub, hTcard⟩
    let S := insert i T
    have hiT : i ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_singleton_self i)
    have hScard : S.card = m := by
      rw [Finset.card_insert_of_notMem hiT, hTcard]
      omega
    rcases (hw_p1_walk_spec hm hm_lt).2 S hScard with ⟨p1, hp1, _, hpv1, _⟩
    exact ⟨p1, hp1, by rw [hpv1]; exact Finset.mem_insert_self i T⟩
  have h5 : VarsSuf P mid = Finset.univ := by
    ext j
    unfold VarsSuf
    rw [Finset.mem_filter]
    refine ⟨fun _ => Finset.mem_univ j, fun _ => ⟨Finset.mem_univ j, ?_⟩⟩
    have hj_card : (Finset.univ \ ({j} : Finset (Fin n))).card = n - 1 := by
      simp [Finset.card_sdiff]
    rcases Finset.exists_subset_card_eq
        (show (n - m) - 1 ≤ (Finset.univ \ ({j} : Finset (Fin n))).card by rw [hj_card]; omega) with
      ⟨U, hUsub, hUcard⟩
    let T := insert j U
    have hjU : j ∉ U := fun h => (Finset.mem_sdiff.mp (hUsub h)).2 (Finset.mem_singleton_self j)
    have hTcard : T.card = n - m := by
      rw [Finset.card_insert_of_notMem hjU, hUcard]
      omega
    rcases (hw_p2_walk_spec hm hm_lt).2 T hTcard with ⟨p2, hp2, _, hqv2, _⟩
    exact ⟨p2, hp2, by rw [hqv2]; exact Finset.mem_insert_self j U⟩
  have h6 : 2 ^ n ≤ (n + 1) * (Finset.univ.filter fun x : Fin n → Fin 2 => hammingWeight x = m).card := by
    let φ : (Fin n → Fin 2) → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i = 1
    have hbij : (Finset.univ.filter fun x : Fin n → Fin 2 => hammingWeight x = m).card =
        Nat.choose n m := by
      have hcard_eq : (Finset.univ.filter fun x : Fin n → Fin 2 => hammingWeight x = m).card =
          (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact (Finset.mem_filter.mp hx).2
        · intro x _ y _ hxy
          funext i
          have hmem : (i ∈ φ x) ↔ (i ∈ φ y) := by rw [hxy]
          simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases Nat.lt_succ_iff_lt_or_eq.mp (x i).isLt with hx0 | hx1 <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp (y i).isLt with hy0 | hy1
          · exact Fin.ext (by omega)
          · have : x i = 1 := hmem.mpr (Fin.ext hy1)
            omega
          · have : y i = 1 := hmem.mp (Fin.ext hx1)
            omega
          · exact Fin.ext (hx1.trans hy1.symm)
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          refine ⟨fun i => if i ∈ S then 1 else 0, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            unfold hammingWeight
            have hfilt : (Finset.univ.filter fun i : Fin n =>
                (if i ∈ S then (1 : Fin 2) else 0) = 1) = S := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S <;> simp [hi]
            rw [hfilt]
            exact hS.2
          · ext i
            simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S <;> simp [hi]
      rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hbij]
    exact choose_central_lower m
  have h7 : ∀ x : Fin n → Fin 2, hammingWeight x = m →
      ∃ p1 p2, IsWalkFrom P P.start mid p1 ∧ IsWalkFrom P mid P.accept p2 ∧
        PathConsistent x (p1 ++ p2) ∧ p1.length = m := by
    intro x hwt
    rcases (h3 x).mp (decide_eq_true hwt) with ⟨p, hp⟩
    rcases hwPhaseSplitNBP_passes_mid hm hm_lt hp with ⟨p1, p2, hp_eq, hp1, hp2, hl1, _⟩
    exact ⟨p1, p2, hp1, hp2, hp_eq ▸ hp.2, hl1⟩
  have h8 : ∀ S : Finset (Fin n), S.card = m →
      (∀ a ∈ PrefixAccepts P mid S, a = fun _ => 1) ∧
      (∀ b ∈ SuffixAccepts P mid (Finset.univ \ S), b = fun _ => 0) := by
    intro S _
    constructor
    · rintro a ⟨p, hwp, _, hpv, hpa⟩
      have hv1 := ((hw_p1_walk_spec hm hm_lt).1 p hwp).2
      funext i
      have hi_pv : i.1 ∈ PathVars p := by rw [hpv]; exact i.2
      rcases mem_pathVars_iff.mp hi_pv with ⟨e, he, hvar⟩
      rcases hpa e he with ⟨hinS, hae⟩
      have hidx : (⟨e.var, hinS⟩ : S) = i := Subtype.ext hvar
      rw [← hidx, hae, hv1 e he]
    · rintro b ⟨q, hwq, _, hqv, hqb⟩
      have hv0 := ((hw_p2_walk_spec hm hm_lt).1 q hwq).2
      funext j
      have hj_qv : j.1 ∈ PathVars q := by rw [hqv]; exact j.2
      rcases mem_pathVars_iff.mp hj_qv with ⟨e, he, hvar⟩
      rcases hqb e he with ⟨hinT, hbe⟩
      have hidx : (⟨e.var, hinT⟩ : (Finset.univ \ S : Finset (Fin n))) = j := Subtype.ext hvar
      rw [← hidx, hbe, hv0 e he]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end PNP.SemanticReadOnce
