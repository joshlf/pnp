/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricted-Parity & Nondeterministic Read-Once Branching Program Core (Savický–Sieling '01)

This module establishes the syntactic deterministic read-once branching program (`SyntacticROBP`),
`(⊕, k)` / `(∨, k)` / `(∧, k)`-branching program models, constructive `(2n + 1) |P|` complete-ROBP
compiler (`completeROBP_exists`), covering projections, `(m, k)`-full-degree and
`(m, k)`-full-sensitive Boolean properties, and exact `ℕ`/`ℚ` Cauchy–Schwarz rectangular-set
density induction from Section 2 of Petr Savický and Detlef Sieling, *A Hierarchy Result for
Read-Once Branching Programs with Restricted Parity Nondeterminism*, *ECCC* TR01-017
(`https://eccc.weizmann.ac.il/report/2001/017/`), *MFCS 2000*
(`https://doi.org/10.1007/3-540-44612-5_60`), and *Theoretical Computer Science*
(`https://doi.org/10.1016/j.tcs.2005.03.016`).

## Main Components

1. **Deterministic DAG Branching Programs & Restricted-Parity/Or/And Models (`Section 1`):**
   - `ROBPNode n`, `DetBP n` (with explicit topological `rank`), `SyntacticROBP n` (`IsReadOnce`),
     `IsComplete`, `IsOBDD π`, `XorKBP n k`, `OrKBP n k`, and `AndKBP n k`.
2. **Constructive `(2n + 1) |P|` Complete-ROBP Compiler (`Section 2`):**
   - `completeROBP_exists` turns any `P : SyntacticROBP n` (including `n = 0`) into an equivalent
     complete `SyntacticROBP n` of size at most `(2 * n + 1) * P.size` in which every walk from
     `start` to any node `v` queries the same variable set `V_pre v`.
3. **Covering Projections, Full-Degree & Full-Sensitive Properties (`Section 3`):**
   - `Projection A d`, `Projection.IsCovering`, `MultilinearF2Poly d`, `IsFullDegreeFun m k f`,
     `IsImplicant`, and `IsFullSensitiveFun m k f`.
4. **Rectangular Sets & Exact `ℕ`/`ℚ` Cauchy–Schwarz Density Induction (`Section 4`):**
   - `SymPair α`, `rectSucc`, `density_rect_succ_ge` (`Lemma 7` without real convexity), and
     `rect_density_induction` producing a covering `d`-cube inside any dense subset `T`.
-/

set_option autoImplicit false

namespace PNP.SavickySielingRestrictedBPModelCore

open scoped BigOperators

/-! ## Section 1: Deterministic DAG Branching Programs & Restricted Models -/

/-- A node in a deterministic branching program over `n` Boolean variables: either a terminal
sink labeled by `out : Bool`, or an internal query node testing `var : Fin n` with `0`-child
`lo` and `1`-child `hi`. Notice `ROBPNode 0` still admits `.sink out`. -/
inductive ROBPNode (n : Nat) where
  | sink (out : Bool)
  | branch (var : Fin n) (lo hi : Nat)
  deriving DecidableEq, Repr

/-- A deterministic DAG branching program over `n` Boolean variables, with an explicit
topological rank witness `rank : Nat → Nat` strictly increasing along every directed edge. -/
structure DetBP (n : Nat) where
  -- Table of terminal sinks and internal decision nodes.
  nodes : List (ROBPNode n)
  -- Index of the distinguished source node.
  start : Nat
  -- Non-emptiness / in-bounds invariant for `start`.
  start_lt : start < nodes.length
  -- Every branch node's children are valid node indices.
  children_lt : ∀ u (hu : u < nodes.length) v lo hi,
    nodes[u] = .branch v lo hi → lo < nodes.length ∧ hi < nodes.length
  -- Topological node rank strictly increasing along all edges.
  rank : Nat → Nat
  -- Strict topological rank progress along both outgoing edges of every branch node.
  rank_lt : ∀ u (hu : u < nodes.length) v lo hi,
    nodes[u] = .branch v lo hi → rank u < rank lo ∧ rank u < rank hi

namespace DetBP

/-- Number of nodes in `P : DetBP n`. -/
def size {n : Nat} (P : DetBP n) : Nat :=
  P.nodes.length

/-- Every `DetBP n` has positive node count. -/
theorem size_pos {n : Nat} (P : DetBP n) : 0 < P.size :=
  Nat.zero_lt_of_lt P.start_lt

/-- Maximum `P.rank` over indices `< m`. -/
def maxRankPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => max (maxRankPrefix f m) (f m)

/-- Every index `u < m` satisfies `f u ≤ maxRankPrefix f m`. -/
theorem le_maxRankPrefix (f : Nat → Nat) : ∀ {m u : Nat}, u < m → f u ≤ maxRankPrefix f m
  | 0, _, hu => by omega
  | m + 1, u, hu => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact le_trans (le_maxRankPrefix f hlt) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _

/-- Upper bound on `P.rank` across all valid node indices. -/
def maxRank {n : Nat} (P : DetBP n) : Nat :=
  maxRankPrefix P.rank P.nodes.length

/-- Every valid node index `u < P.nodes.length` satisfies `P.rank u ≤ P.maxRank`. -/
theorem rank_le_maxRank {n : Nat} (P : DetBP n) {u : Nat} (hu : u < P.nodes.length) :
    P.rank u ≤ P.maxRank :=
  le_maxRankPrefix P.rank hu

/-- Evaluate `P` starting from node `u < P.nodes.length` on Boolean assignment `x`. -/
def evalFrom {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu : u < P.nodes.length) : Bool :=
  match hnd : P.nodes[u] with
  | .sink b => b
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      if x v then evalFrom P x hi hch.2 else evalFrom P x lo hch.1
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals omega

/-- Evaluate `P` from `P.start` on Boolean assignment `x`. -/
def eval {n : Nat} (P : DetBP n) (x : Fin n → Bool) : Bool :=
  P.evalFrom x P.start P.start_lt

/-- Unfolding of `evalFrom` at a terminal sink node. -/
theorem evalFrom_sink {n : Nat} (P : DetBP n) (x : Fin n → Bool) {u : Nat}
    (hu : u < P.nodes.length) {b : Bool} (hb : P.nodes[u] = .sink b) :
    P.evalFrom x u hu = b := by
  rw [evalFrom]
  split
  next b' heq =>
    rw [hb] at heq
    injection heq with out_eq
    exact out_eq.symm
  next v lo hi heq =>
    rw [hb] at heq
    cases heq

/-- Unfolding of `evalFrom` at an internal branch node. -/
theorem evalFrom_branch {n : Nat} (P : DetBP n) (x : Fin n → Bool) {u : Nat}
    (hu : u < P.nodes.length) {v : Fin n} {lo hi : Nat}
    (hbr : P.nodes[u] = .branch v lo hi) :
    P.evalFrom x u hu =
      if x v then P.evalFrom x hi (P.children_lt u hu v lo hi hbr).2
      else P.evalFrom x lo (P.children_lt u hu v lo hi hbr).1 := by
  conv_lhs => rw [evalFrom]
  split
  next b' heq =>
    rw [hbr] at heq
    cases heq
  next v' lo' hi' heq =>
    rw [hbr] at heq
    injection heq with hv hlo hhi
    subst hv hlo hhi
    rfl

/-- Unfolding of `evalFrom` via `nodes[u]? = some (.sink b)`. -/
theorem evalFrom_sink? {n : Nat} (P : DetBP n) (x : Fin n → Bool) {u : Nat}
    (hu : u < P.nodes.length) {b : Bool} (hb : P.nodes[u]? = some (.sink b)) :
    P.evalFrom x u hu = b := by
  rw [List.getElem?_eq_getElem hu] at hb
  exact P.evalFrom_sink x hu (Option.some.inj hb)

/-- Unfolding of `evalFrom` via `nodes[u]? = some (.branch v lo hi)`. -/
theorem evalFrom_branch? {n : Nat} (P : DetBP n) (x : Fin n → Bool) {u : Nat}
    (hu : u < P.nodes.length) {v : Fin n} {lo hi : Nat}
    (hbr : P.nodes[u]? = some (.branch v lo hi)) :
    let hch := P.children_lt u hu v lo hi (by rw [List.getElem?_eq_getElem hu] at hbr; exact Option.some.inj hbr)
    P.evalFrom x u hu = if x v then P.evalFrom x hi hch.2 else P.evalFrom x lo hch.1 := by
  rw [List.getElem?_eq_getElem hu] at hbr
  exact P.evalFrom_branch x hu (Option.some.inj hbr)

/-- Predicate characterizing terminal sink node indices of `P`. -/
def IsSink {n : Nat} (P : DetBP n) (u : Nat) : Prop :=
  ∃ b : Bool, P.nodes[u]? = some (.sink b)

/-- A directed walk in `P` from `u` to `v` recorded as `(node, var, dir)` steps. -/
def Walk {n : Nat} (P : DetBP n) : Nat → Nat → List (Nat × Fin n × Bool) → Prop
  | u, v, [] => u = v ∧ u < P.nodes.length
  | u, v, (w, var, dir) :: rest =>
      w = u ∧ ∃ (hu : u < P.nodes.length) (lo hi : Nat),
        P.nodes[u] = .branch var lo hi ∧ Walk P (if dir then hi else lo) v rest

/-- Both endpoints of any `Walk` lie in bounds `< P.nodes.length`. -/
theorem Walk.src_lt {n : Nat} {P : DetBP n} {u v : Nat}
    {p : List (Nat × Fin n × Bool)} (hw : P.Walk u v p) : u < P.nodes.length := by
  cases p with
  | nil => exact hw.2
  | cons s rest => exact hw.2.1

/-- Target endpoint of any `Walk` lies in bounds `< P.nodes.length`. -/
theorem Walk.dst_lt {n : Nat} {P : DetBP n} {u v : Nat}
    {p : List (Nat × Fin n × Bool)} (hw : P.Walk u v p) : v < P.nodes.length := by
  induction p generalizing u with
  | nil => exact hw.1 ▸ hw.2
  | cons s rest ih =>
      rcases hw with ⟨_, _, _, _, _, hrest⟩
      exact ih hrest

/-- Concatenation of two valid walks in `P`. -/
theorem Walk.append {n : Nat} {P : DetBP n} {u v w : Nat}
    {p q : List (Nat × Fin n × Bool)}
    (hp : P.Walk u v p) (hq : P.Walk v w q) : P.Walk u w (p ++ q) := by
  induction p generalizing u with
  | nil =>
      rcases hp with ⟨rfl, _⟩
      exact hq
  | cons s rest ih =>
      rcases hp with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      exact ⟨rfl, hu, lo, hi, hbr, ih hrest⟩

/-- Splitting a valid walk at prefix length `k ≤ p.length`. -/
theorem Walk.split_at {n : Nat} {P : DetBP n} {u w : Nat}
    {p : List (Nat × Fin n × Bool)} (hp : P.Walk u w p) {k : Nat} (hk : k ≤ p.length) :
    ∃ v : Nat, P.Walk u v (p.take k) ∧ P.Walk v w (p.drop k) := by
  induction p generalizing u k with
  | nil =>
      cases k with
      | zero => exact ⟨u, ⟨rfl, hp.2⟩, hp⟩
      | succ _ => simp at hk
  | cons s rest ih =>
      cases k with
      | zero => exact ⟨u, ⟨rfl, hp.src_lt⟩, hp⟩
      | succ k' =>
          rcases hp with ⟨rfl, hu, lo, hi, hbr, hrest⟩
          rcases ih hrest (Nat.le_of_succ_le_succ hk) with ⟨v, htk, hdr⟩
          exact ⟨v, ⟨rfl, hu, lo, hi, hbr, htk⟩, hdr⟩

/-- Every non-empty walk strictly increases `P.rank`. -/
theorem Walk.rank_le {n : Nat} {P : DetBP n} {u v : Nat}
    {p : List (Nat × Fin n × Bool)} (hw : P.Walk u v p) : P.rank u + p.length ≤ P.rank v := by
  induction p generalizing u with
  | nil =>
      rcases hw with ⟨rfl, _⟩
      simp
  | cons s rest ih =>
      rcases hw with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      have hrk := P.rank_lt s.1 hu s.2.1 lo hi hbr
      have hih := ih hrest
      simp only [List.length_cons]
      cases hdir : s.2.2
      · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hih
        have := hrk.1
        omega
      · simp only [hdir, ↓reduceIte] at hih
        have := hrk.2
        omega

/-- Any walk from `u` to `u` must be empty. -/
theorem Walk.self_nil {n : Nat} {P : DetBP n} {u : Nat}
    {p : List (Nat × Fin n × Bool)} (hw : P.Walk u u p) : p = [] := by
  have hle := hw.rank_le
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Variables queried along a walk `p`. -/
def walkVars {n : Nat} (p : List (Nat × Fin n × Bool)) : Finset (Fin n) :=
  (p.map (fun s => s.2.1)).toFinset

/-- Membership characterization for `walkVars p`. -/
theorem mem_walkVars_iff {n : Nat} {p : List (Nat × Fin n × Bool)} {v : Fin n} :
    v ∈ walkVars p ↔ ∃ s ∈ p, s.2.1 = v := by
  simp [walkVars]

/-- Consistency of a walk `p` with Boolean input `x`. -/
def WalkConsistent {n : Nat} (x : Fin n → Bool) (p : List (Nat × Fin n × Bool)) : Prop :=
  ∀ s ∈ p, x s.2.1 = s.2.2

/-- `WalkConsistent` distributes over `++`. -/
theorem walkConsistent_append {n : Nat} {x : Fin n → Bool}
    {p q : List (Nat × Fin n × Bool)} :
    WalkConsistent x (p ++ q) ↔ WalkConsistent x p ∧ WalkConsistent x q := by
  simp only [WalkConsistent, List.mem_append]
  exact ⟨fun h => ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩,
    fun ⟨hp, hq⟩ s hs => hs.elim (hp s) (hq s)⟩

/-- Trace the unique computation walk from node `u` on assignment `x` until reaching a sink. -/
def compWalk {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu : u < P.nodes.length) : List (Nat × Fin n × Bool) :=
  match hnd : P.nodes[u] with
  | .sink _ => []
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      (u, v, x v) :: compWalk P x (if x v then hi else lo) (by split_ifs <;> [exact hch.2; exact hch.1])
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals (split_ifs <;> omega)

/-- Endpoint sink reached by `compWalk P x u hu`. -/
def compSink {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu : u < P.nodes.length) : Nat :=
  match hnd : P.nodes[u] with
  | .sink _ => u
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      compSink P x (if x v then hi else lo) (by split_ifs <;> [exact hch.2; exact hch.1])
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals (split_ifs <;> omega)

private theorem compWalk_sink {n : Nat} (P : DetBP n) (x : Fin n → Bool) {u : Nat}
    (hu : u < P.nodes.length) {b : Bool} (hb : P.nodes[u] = .sink b) :
    P.compWalk x u hu = [] ∧ P.compSink x u hu = u := by
  constructor
  · rw [compWalk]; split
    · rfl
    · next heq => rw [hb] at heq; cases heq
  · rw [compSink]; split
    · rfl
    · next heq => rw [hb] at heq; cases heq

private theorem compWalk_branch {n : Nat} (P : DetBP n) (x : Fin n → Bool) {u : Nat}
    (hu : u < P.nodes.length) {v : Fin n} {lo hi : Nat}
    (hbr : P.nodes[u] = .branch v lo hi) :
    let hch := P.children_lt u hu v lo hi hbr
    let hnxt : (if x v then hi else lo) < P.nodes.length := by split_ifs <;> [exact hch.2; exact hch.1]
    P.compWalk x u hu = (u, v, x v) :: P.compWalk x (if x v then hi else lo) hnxt ∧
    P.compSink x u hu = P.compSink x (if x v then hi else lo) hnxt := by
  constructor
  · conv_lhs => rw [compWalk]
    split
    · next heq => rw [hbr] at heq; cases heq
    · next v' lo' hi' heq =>
        rw [hbr] at heq; injection heq with hv hlo hhi; subst hv hlo hhi; rfl
  · conv_lhs => rw [compSink]
    split
    · next heq => rw [hbr] at heq; cases heq
    · next v' lo' hi' heq =>
        rw [hbr] at heq; injection heq with hv hlo hhi; subst hv hlo hhi; rfl

/-- `compWalk` yields a valid consistent walk from `u` to the sink `compSink P x u hu`, and
`P.evalFrom x u hu` equals the output of that sink. -/
theorem compWalk_spec {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu : u < P.nodes.length) :
    P.Walk u (P.compSink x u hu) (P.compWalk x u hu) ∧
    WalkConsistent x (P.compWalk x u hu) ∧
    P.IsSink (P.compSink x u hu) ∧
    ∃ b : Bool, P.nodes[P.compSink x u hu]? = some (.sink b) ∧ P.evalFrom x u hu = b := by
  match hnd : P.nodes[u] with
  | .sink b =>
      obtain ⟨hc, hs⟩ := compWalk_sink P x hu hnd
      rw [hc, hs]
      refine ⟨⟨rfl, hu⟩, (fun _ hm => by cases hm), ⟨b, ?_⟩, b, ?_, P.evalFrom_sink x hu hnd⟩
      · rw [List.getElem?_eq_getElem hu, hnd]
      · rw [List.getElem?_eq_getElem hu, hnd]
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      let hnxt : (if x v then hi else lo) < P.nodes.length := by split_ifs <;> [exact hch.2; exact hch.1]
      have hih := compWalk_spec P x (if x v then hi else lo) hnxt
      obtain ⟨hc, hs⟩ := compWalk_branch P x hu hnd
      rw [hc, hs]
      refine ⟨⟨rfl, hu, lo, hi, hnd, hih.1⟩, ?_, hih.2.2.1, ?_⟩
      · intro s hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · rfl
        · exact hih.2.1 s hm'
      · rcases hih.2.2.2 with ⟨b, hsb, hev⟩
        refine ⟨b, hsb, ?_⟩
        rw [P.evalFrom_branch x hu hnd]
        cases hxv : x v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change P.evalFrom x lo hch.1 = b
          cases hxn : x v <;> simp_all
        · simp only [↓reduceIte]
          change P.evalFrom x hi hch.2 = b
          cases hxn : x v <;> simp_all
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals (split_ifs <;> omega)

/-- Any consistent walk `u ~> v` preserves `evalFrom`. -/
theorem evalFrom_eq_of_walk {n : Nat} {P : DetBP n} {x : Fin n → Bool} {u v : Nat}
    {p : List (Nat × Fin n × Bool)} (hw : P.Walk u v p) (hc : WalkConsistent x p) :
    P.evalFrom x u hw.src_lt = P.evalFrom x v hw.dst_lt := by
  induction p generalizing u with
  | nil =>
      rcases hw with ⟨rfl, _⟩
      rfl
  | cons s rest ih =>
      rcases hw with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      have hsx : x s.2.1 = s.2.2 := hc s List.mem_cons_self
      have hcr : WalkConsistent x rest := fun t ht => hc t (List.mem_cons_of_mem _ ht)
      rw [P.evalFrom_branch x hu hbr, hsx]
      have hih := ih hrest hcr
      by_cases hb : s.2.2 = true
      · simp only [hb] at hih ⊢; exact hih
      · simp only [hb] at hih ⊢; exact hih

/-- Agreement on `walkVars p` transfers `WalkConsistent`. -/
theorem walk_agree_prefix {n : Nat} {P : DetBP n} {x y : Fin n → Bool} {u v : Nat}
    {p : List (Nat × Fin n × Bool)} (hw : P.Walk u v p) (hc : WalkConsistent x p)
    (hag : ∀ i ∈ walkVars p, x i = y i) : WalkConsistent y p := by
  let _ := hw
  intro s hs
  rw [← hag s.2.1 (mem_walkVars_iff.mpr ⟨s, hs, rfl⟩)]
  exact hc s hs

/-- Two consistent walks of the same length from `u` coincide identically. -/
theorem walk_unique_of_consistent {n : Nat} {P : DetBP n} {x : Fin n → Bool} {u v₁ v₂ : Nat}
    {p₁ p₂ : List (Nat × Fin n × Bool)}
    (hw₁ : P.Walk u v₁ p₁) (hc₁ : WalkConsistent x p₁)
    (hw₂ : P.Walk u v₂ p₂) (hc₂ : WalkConsistent x p₂) (hlen : p₁.length = p₂.length) :
    p₁ = p₂ ∧ v₁ = v₂ := by
  induction p₁ generalizing u p₂ with
  | nil =>
      have hp2 : p₂ = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hp2
      exact ⟨rfl, hw₁.1.symm.trans hw₂.1⟩
  | cons s₁ r₁ ih =>
      cases p₂ with
      | nil => simp at hlen
      | cons s₂ r₂ =>
          rcases hw₁ with ⟨hs₁_eq, hu₁, lo₁, hi₁, hbr₁, hr₁⟩
          rcases hw₂ with ⟨hs₂_eq, hu₂, lo₂, hi₂, hbr₂, hr₂⟩
          have hs12 : s₁.1 = s₂.1 := hs₁_eq.trans hs₂_eq.symm
          rw [hbr₁] at hbr₂
          injection hbr₂ with hv hlo hhi
          have hs1x : x s₁.2.1 = s₁.2.2 := hc₁ s₁ List.mem_cons_self
          have hs2x : x s₂.2.1 = s₂.2.2 := hc₂ s₂ List.mem_cons_self
          have hdir : s₁.2.2 = s₂.2.2 := by rw [← hs1x, hv, hs2x]
          have hcr1 : WalkConsistent x r₁ := fun t ht => hc₁ t (List.mem_cons_of_mem _ ht)
          have hcr2 : WalkConsistent x r₂ := fun t ht => hc₂ t (List.mem_cons_of_mem _ ht)
          have hr₂' : P.Walk (if s₁.2.2 then hi₁ else lo₁) v₂ r₂ := by
            rw [hdir, hlo, hhi]; exact hr₂
          obtain ⟨hr_eq, hv_eq⟩ := ih hr₁ hcr1 hr₂' hcr2 (Nat.succ.inj hlen)
          have hs_eq : s₁ = s₂ := Prod.ext hs12 (Prod.ext hv hdir)
          exact ⟨by rw [hs_eq, hr_eq], hv_eq⟩

/-- Syntactic read-once predicate: every walk starting from `P.start` queries each variable at
most once. -/
def IsReadOnce {n : Nat} (P : DetBP n) : Prop :=
  ∀ v p, P.Walk P.start v p → (p.map (fun s => s.2.1)).Nodup

/-- Equivalence between `IsReadOnce` on all reachable nodes and `IsReadOnce` on sink walks. -/
theorem isReadOnce_iff_sink_walks {n : Nat} (P : DetBP n) :
    P.IsReadOnce ↔ ∀ s p, P.Walk P.start s p → P.IsSink s → (p.map (fun e => e.2.1)).Nodup := by
  constructor
  · intro hro s p hw _
    exact hro s p hw
  · intro hsink v p hw
    let y : Fin n → Bool := fun _ => false
    let q := P.compWalk y v hw.dst_lt
    have hq := P.compWalk_spec y v hw.dst_lt
    have hnd := hsink (P.compSink y v hw.dst_lt) (p ++ q) (hw.append hq.1) hq.2.2.1
    rw [List.map_append, List.nodup_append] at hnd
    exact hnd.1

/-- Splitting a read-once walk yields read-once halves with disjoint variable sets. -/
theorem walk_readOnce_append_iff {n : Nat} {p q : List (Nat × Fin n × Bool)} :
    ((p ++ q).map (fun s => s.2.1)).Nodup ↔
      (p.map (fun s => s.2.1)).Nodup ∧ (q.map (fun s => s.2.1)).Nodup ∧
        Disjoint (walkVars p) (walkVars q) := by
  unfold walkVars
  rw [List.map_append, List.nodup_append]
  simp only [Finset.disjoint_left, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hp, hq, hdisj⟩
    refine ⟨hp, hq, fun i ⟨s₁, hs₁, hv₁⟩ ⟨s₂, hs₂, hv₂⟩ => ?_⟩
    exact hdisj s₁.2.1 ⟨s₁, hs₁, rfl⟩ s₂.2.1 ⟨s₂, hs₂, rfl⟩ (hv₁.trans hv₂.symm)
  · rintro ⟨hp, hq, hdisj⟩
    refine ⟨hp, hq, fun _ ⟨s₁, hs₁, hv₁⟩ _ ⟨s₂, hs₂, hv₂⟩ heq => ?_⟩
    exact hdisj ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hv₂.trans (heq.symm.trans hv₁.symm)⟩

/-- Completeness predicate: every walk from `P.start` to a sink has length `n`. -/
def IsComplete {n : Nat} (P : DetBP n) : Prop :=
  ∀ s p, P.Walk P.start s p → P.IsSink s → p.length = n

/-- For a complete read-once `DetBP n`, every walk `P.start ~> v` to a node `v` queries the
exact same subset of variables, and every walk to `v` has the same length. -/
theorem complete_readOnce_walkVars_eq {n : Nat} {P : DetBP n}
    (hro : P.IsReadOnce) (hcomp : P.IsComplete) {v : Nat}
    {p q : List (Nat × Fin n × Bool)} (hp : P.Walk P.start v p) (hq : P.Walk P.start v q) :
    walkVars p = walkVars q ∧ p.length = q.length := by
  let y : Fin n → Bool := fun _ => false
  let r := P.compWalk y v hp.dst_lt
  have hr := P.compWalk_spec y v hp.dst_lt
  have hp_nd := hro _ (p ++ r) (hp.append hr.1)
  have hq_nd := hro _ (q ++ r) (hq.append hr.1)
  have hp_len : (p ++ r).length = n := hcomp _ (p ++ r) (hp.append hr.1) hr.2.2.1
  have hq_len : (q ++ r).length = n := hcomp _ (q ++ r) (hq.append hr.1) hr.2.2.1
  have hpr_card : (walkVars (p ++ r)).card = n := by
    unfold walkVars
    rw [List.toFinset_card_of_nodup hp_nd, List.length_map, hp_len]
  have hqr_card : (walkVars (q ++ r)).card = n := by
    unfold walkVars
    rw [List.toFinset_card_of_nodup hq_nd, List.length_map, hq_len]
  have hpr_univ : walkVars (p ++ r) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hpr_card)
  have hqr_univ : walkVars (q ++ r) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hqr_card)
  rw [walk_readOnce_append_iff] at hp_nd hq_nd
  have hvu : ∀ A B : Finset (Fin n), Disjoint A B → A ∪ B = Finset.univ →
      A = Finset.univ \ B := by
    intro A B hdisj huniv
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hiA hiB
      exact Finset.disjoint_left.mp hdisj hiA hiB
    · intro hiB
      have hm : i ∈ A ∪ B := huniv ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hm).resolve_right hiB
  have hvp_un : walkVars p ∪ walkVars r = Finset.univ := by
    simpa [walkVars] using hpr_univ
  have hvq_un : walkVars q ∪ walkVars r = Finset.univ := by
    simpa [walkVars] using hqr_univ
  have heqv : walkVars p = walkVars q :=
    (hvu _ _ hp_nd.2.2 hvp_un).trans (hvu _ _ hq_nd.2.2 hvq_un).symm
  have hlen_pq : p.length = q.length := by
    simp only [List.length_append] at hp_len hq_len
    omega
  exact ⟨heqv, hlen_pq⟩

/-- OBDD ordering predicate with respect to variable permutation `π : Equiv.Perm (Fin n)`:
along every internal edge `u → w` between branch nodes, the `π`-index strictly increases. -/
def IsOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (P : DetBP n) : Prop :=
  ∀ u (hu : u < P.nodes.length) v lo hi, P.nodes[u] = .branch v lo hi →
    (∀ v' lo' hi', P.nodes[lo]? = some (.branch v' lo' hi') → (π.symm v).val < (π.symm v').val) ∧
    (∀ v' lo' hi', P.nodes[hi]? = some (.branch v' lo' hi') → (π.symm v).val < (π.symm v').val)

private theorem obdd_walk_var_gt {n : Nat} {π : Equiv.Perm (Fin n)} {P : DetBP n}
    (hob : P.IsOBDD π) {u v : Nat} {p : List (Nat × Fin n × Bool)}
    (hw : P.Walk u v p) {v₀ : Fin n} {lo₀ hi₀ : Nat}
    (hu₀ : P.nodes[u]? = some (.branch v₀ lo₀ hi₀)) :
    ∀ s ∈ p, (π.symm v₀).val ≤ (π.symm s.2.1).val := by
  induction p generalizing u v₀ lo₀ hi₀ with
  | nil => intro s hs; cases hs
  | cons s rest ih =>
      intro t ht
      rcases hw with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      rw [List.getElem?_eq_getElem hu, hbr] at hu₀
      injection hu₀ with hnd
      injection hnd with hv _ _
      rw [← hv]
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact le_rfl
      · cases rest with
        | nil => cases ht'
        | cons s' rest' =>
            rcases hrest with ⟨hs'_eq, hnxt, lo', hi', hbr', hr'⟩
            have hstep : (π.symm s.2.1).val < (π.symm s'.2.1).val := by
              have h := hob s.1 hu s.2.1 lo hi hbr
              cases hdir : s.2.2
              · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hnxt hbr'
                exact h.1 s'.2.1 lo' hi' (by rw [List.getElem?_eq_getElem hnxt, hbr'])
              · simp only [hdir, ↓reduceIte] at hnxt hbr'
                exact h.2 s'.2.1 lo' hi' (by rw [List.getElem?_eq_getElem hnxt, hbr'])
            have hrest' : P.Walk (if s.2.2 then hi else lo) v (s' :: rest') :=
              ⟨hs'_eq, hnxt, lo', hi', hbr', hr'⟩
            have hrec := ih hrest' (by rw [List.getElem?_eq_getElem hnxt, hbr']) t ht'
            exact le_of_lt (lt_of_lt_of_le hstep hrec)

/-- Every `IsOBDD π P` is syntactically read-once (`IsReadOnce`). -/
theorem isReadOnce_of_isOBDD {n : Nat} {π : Equiv.Perm (Fin n)} {P : DetBP n}
    (hob : P.IsOBDD π) : P.IsReadOnce := by
  intro v p hw
  suffices h : ∀ u w (q : List (Nat × Fin n × Bool)), P.Walk u w q →
      (q.map (fun s => s.2.1)).Nodup from h P.start v p hw
  intro u w q hq
  induction q generalizing u with
  | nil => simp
  | cons s rest ih =>
      rcases hq with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _ hrest⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨t, ht, htv⟩
      cases rest with
      | nil => cases ht
      | cons s' rest' =>
          rcases hrest with ⟨hs'_eq, hnxt, lo', hi', hbr', hr'⟩
          have hstep : (π.symm s.2.1).val < (π.symm s'.2.1).val := by
            have h := hob s.1 hu s.2.1 lo hi hbr
            cases hdir : s.2.2
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hnxt hbr'
              exact h.1 s'.2.1 lo' hi' (by rw [List.getElem?_eq_getElem hnxt, hbr'])
            · simp only [hdir, ↓reduceIte] at hnxt hbr'
              exact h.2 s'.2.1 lo' hi' (by rw [List.getElem?_eq_getElem hnxt, hbr'])
          have hw' : P.Walk (if s.2.2 then hi else lo) w (s' :: rest') :=
            ⟨hs'_eq, hnxt, lo', hi', hbr', hr'⟩
          have hle := obdd_walk_var_gt hob hw'
            (by rw [List.getElem?_eq_getElem hnxt, hbr']) t ht
          rw [htv] at hle
          exact absurd (lt_of_lt_of_le hstep hle) (Nat.lt_irrefl _)

end DetBP

/-- A syntactic read-once deterministic branching program (`1-BP` / `ROBP`) on `n` variables. -/
structure SyntacticROBP (n : Nat) where
  -- Underlying deterministic DAG branching program.
  toDetBP : DetBP n
  -- Syntactic read-once property on all walks from `start`.
  readOnce : toDetBP.IsReadOnce

/-- Node count of a `SyntacticROBP n`. -/
def SyntacticROBP.size {n : Nat} (P : SyntacticROBP n) : Nat :=
  P.toDetBP.size

/-- Positive size of every `SyntacticROBP n`. -/
theorem SyntacticROBP.size_pos {n : Nat} (P : SyntacticROBP n) : 0 < P.size :=
  P.toDetBP.size_pos

/-- Evaluation of a `SyntacticROBP n` on input `x : Fin n → Bool`. -/
def SyntacticROBP.eval {n : Nat} (P : SyntacticROBP n) (x : Fin n → Bool) : Bool :=
  P.toDetBP.eval x

/-- `(⊕, k)`-branching program (`XorKBP n k`): parity at the source over `k` syntactic ROBPs. -/
structure XorKBP (n k : Nat) where
  -- The `k` deterministic syntactic read-once branching programs under the top parity node.
  branches : Fin k → SyntacticROBP n

/-- Total node count of an `XorKBP n k` (`1` root parity node plus the `k` branch sizes). -/
def XorKBP.size {n k : Nat} (P : XorKBP n k) : Nat :=
  1 + ∑ i : Fin k, (P.branches i).size

/-- Boolean evaluation of `P : XorKBP n k` on `x` (`1` iff an odd number of `P.branches` output `1`). -/
def XorKBP.eval {n k : Nat} (P : XorKBP n k) (x : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin k, if (P.branches i).eval x then (1 : ZMod 2) else 0) = 1)

/-- `XorKBP.IsOBDD`: each branch `P_i` is an OBDD under some variable permutation `π_i`. -/
def XorKBP.IsOBDD {n k : Nat} (P : XorKBP n k) : Prop :=
  ∀ i : Fin k, ∃ π : Equiv.Perm (Fin n), (P.branches i).toDetBP.IsOBDD π

/-- `(∨, k)`-branching program (`OrKBP n k`): disjunction at the source over `k` syntactic ROBPs. -/
structure OrKBP (n k : Nat) where
  -- The `k` deterministic syntactic read-once branching programs under the top disjunction node.
  branches : Fin k → SyntacticROBP n

/-- Total node count of an `OrKBP n k`. -/
def OrKBP.size {n k : Nat} (P : OrKBP n k) : Nat :=
  1 + ∑ i : Fin k, (P.branches i).size

/-- Boolean evaluation of `P : OrKBP n k` on `x`. -/
def OrKBP.eval {n k : Nat} (P : OrKBP n k) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin k, (P.branches i).eval x = true)

/-- `OrKBP.IsOBDD`: each branch `P_i` is an OBDD under some variable permutation `π_i`. -/
def OrKBP.IsOBDD {n k : Nat} (P : OrKBP n k) : Prop :=
  ∀ i : Fin k, ∃ π : Equiv.Perm (Fin n), (P.branches i).toDetBP.IsOBDD π

/-- `(∧, k)`-branching program (`AndKBP n k`): conjunction at the source over `k` syntactic ROBPs. -/
structure AndKBP (n k : Nat) where
  -- The `k` deterministic syntactic read-once branching programs under the top conjunction node.
  branches : Fin k → SyntacticROBP n

/-- Total node count of an `AndKBP n k`. -/
def AndKBP.size {n k : Nat} (P : AndKBP n k) : Nat :=
  1 + ∑ i : Fin k, (P.branches i).size

/-- Boolean evaluation of `P : AndKBP n k` on `x`. -/
def AndKBP.eval {n k : Nat} (P : AndKBP n k) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin k, (P.branches i).eval x = true)

/-- Flip every sink output bit in a `DetBP n` (De Morgan negation dual). -/
def DetBP.negateSinks {n : Nat} (P : DetBP n) : DetBP n where
  nodes := P.nodes.map fun nd => match nd with
    | .sink b => .sink (!b)
    | .branch v lo hi => .branch v lo hi
  start := P.start
  start_lt := by simp [P.start_lt]
  children_lt u hu v lo hi hnd := by
    simp only [List.length_map] at hu
    rw [List.getElem_map] at hnd
    cases h : P.nodes[u] with
    | sink b => simp [h] at hnd
    | branch v' lo' hi' =>
        simp only [h] at hnd
        injection hnd with hv hlo hhi
        subst hv hlo hhi
        simpa [List.length_map] using P.children_lt u hu v' lo' hi' h
  rank := P.rank
  rank_lt u hu v lo hi hnd := by
    simp only [List.length_map] at hu
    rw [List.getElem_map] at hnd
    cases h : P.nodes[u] with
    | sink b => simp [h] at hnd
    | branch v' lo' hi' =>
        simp only [h] at hnd
        injection hnd with hv hlo hhi
        subst hv hlo hhi
        exact P.rank_lt u hu v' lo' hi' h

private theorem negateSinks_getElem? {n : Nat} (P : DetBP n) (u : Nat) :
    P.negateSinks.nodes[u]? = (P.nodes[u]?).map (fun nd => match nd with
      | .sink b => .sink (!b)
      | .branch v lo hi => .branch v lo hi) := by
  simp [DetBP.negateSinks]

private theorem negateSinks_walk {n : Nat} (P : DetBP n) {u v : Nat}
    {p : List (Nat × Fin n × Bool)} (hw : P.negateSinks.Walk u v p) : P.Walk u v p := by
  induction p generalizing u with
  | nil =>
      rcases hw with ⟨rfl, hu⟩
      simp only [DetBP.negateSinks, List.length_map] at hu
      exact ⟨rfl, hu⟩
  | cons s rest ih =>
      rcases hw with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      have hu' : s.1 < P.nodes.length := by
        simpa [DetBP.negateSinks] using hu
      have hbr? : P.negateSinks.nodes[s.1]? = some (.branch s.2.1 lo hi) := by
        rw [List.getElem?_eq_getElem hu, hbr]
      rw [negateSinks_getElem?, List.getElem?_eq_getElem hu'] at hbr?
      cases h : P.nodes[s.1] with
      | sink b => simp [h] at hbr?
      | branch v' lo' hi' =>
          simp only [h, Option.map_some, Option.some.injEq] at hbr?
          injection hbr? with hv' hlo' hhi'
          rw [hv', hlo', hhi'] at h
          exact ⟨rfl, hu', lo, hi, h, ih hrest⟩

private theorem negateSinks_evalFrom {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu : u < P.nodes.length) (hu' : u < P.negateSinks.nodes.length) :
    P.negateSinks.evalFrom x u hu' = !P.evalFrom x u hu := by
  match hnd : P.nodes[u] with
  | .sink b =>
      have hnd' : P.negateSinks.nodes[u] = .sink (!b) := by
        simp only [DetBP.negateSinks, List.getElem_map, hnd]
      rw [P.evalFrom_sink x hu hnd, P.negateSinks.evalFrom_sink x hu' hnd']
  | .branch v lo hi =>
      have hnd' : P.negateSinks.nodes[u] = .branch v lo hi := by
        simp only [DetBP.negateSinks, List.getElem_map, hnd]
      have hch := P.children_lt u hu v lo hi hnd
      have hch' := P.negateSinks.children_lt u hu' v lo hi hnd'
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      rw [P.evalFrom_branch x hu hnd, P.negateSinks.evalFrom_branch x hu' hnd']
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact negateSinks_evalFrom P x lo hch.1 hch'.1
      · simp only [↓reduceIte]
        exact negateSinks_evalFrom P x hi hch.2 hch'.2
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals omega

/-- Size-preserving negation of a `SyntacticROBP n`. -/
def SyntacticROBP.negate {n : Nat} (P : SyntacticROBP n) : SyntacticROBP n where
  toDetBP := P.toDetBP.negateSinks
  readOnce v p hw := P.readOnce v p (negateSinks_walk P.toDetBP hw)

/-- `SyntacticROBP.negate` preserves size and flips `eval`. -/
theorem SyntacticROBP.negate_spec {n : Nat} (P : SyntacticROBP n) :
    P.negate.size = P.size ∧ ∀ x, P.negate.eval x = !P.eval x := by
  refine ⟨by simp [SyntacticROBP.negate, SyntacticROBP.size, DetBP.size, DetBP.negateSinks],
    fun x => negateSinks_evalFrom P.toDetBP x P.toDetBP.start P.toDetBP.start_lt _⟩

/-- Size-preserving De Morgan dual converting an `AndKBP n k` computing `f` into an `OrKBP n k`
computing `!f`. -/
def AndKBP.toOrDual {n k : Nat} (P : AndKBP n k) : OrKBP n k where
  branches i := (P.branches i).negate

/-- `AndKBP.toOrDual` preserves total node count and satisfies De Morgan duality. -/
theorem AndKBP.toOrDual_spec {n k : Nat} (P : AndKBP n k) :
    P.toOrDual.size = P.size ∧ ∀ x, P.toOrDual.eval x = !P.eval x := by
  refine ⟨?_, fun x => ?_⟩
  · unfold OrKBP.size AndKBP.size AndKBP.toOrDual
    congr 1
    exact Finset.sum_congr rfl fun i _ => (P.branches i).negate_spec.1
  · unfold OrKBP.eval AndKBP.eval AndKBP.toOrDual
    by_cases hex : ∃ i : Fin k, ((P.branches i).negate).eval x = true
    · obtain ⟨i, hi⟩ := hex
      have hfalse : (P.branches i).eval x = false := by
        have hneg := (P.branches i).negate_spec.2 x
        rw [hneg] at hi
        cases hb : (P.branches i).eval x <;> simp_all
      have hnotall : ¬ (∀ j : Fin k, (P.branches j).eval x = true) :=
        fun hall => by have := hall i; rw [this] at hfalse; cases hfalse
      have hex' : (∃ i : Fin k, ((P.branches i).negate).eval x = true) := ⟨i, hi⟩
      simp [hex', hnotall]
    · have hall : ∀ i : Fin k, (P.branches i).eval x = true := by
        intro i
        have hnot : ((P.branches i).negate).eval x ≠ true := fun h => hex ⟨i, h⟩
        have hneg := (P.branches i).negate_spec.2 x
        cases hb : (P.branches i).eval x <;> simp_all
      simp [hex, hall]

/-- Size-preserving De Morgan dual converting an `OrKBP n k` computing `f` into an `AndKBP n k`
computing `!f`. -/
def OrKBP.toAndDual {n k : Nat} (P : OrKBP n k) : AndKBP n k where
  branches i := (P.branches i).negate

/-- `OrKBP.toAndDual` preserves total node count and satisfies De Morgan duality. -/
theorem OrKBP.toAndDual_spec {n k : Nat} (P : OrKBP n k) :
    P.toAndDual.size = P.size ∧ ∀ x, P.toAndDual.eval x = !P.eval x := by
  refine ⟨?_, fun x => ?_⟩
  · unfold AndKBP.size OrKBP.size OrKBP.toAndDual
    congr 1
    exact Finset.sum_congr rfl fun i _ => (P.branches i).negate_spec.1
  · unfold AndKBP.eval OrKBP.eval OrKBP.toAndDual
    by_cases hall : ∀ i : Fin k, ((P.branches i).negate).eval x = true
    · have hnone : ¬ ∃ i : Fin k, (P.branches i).eval x = true := by
        rintro ⟨i, hi⟩
        have hneg := (P.branches i).negate_spec.2 x
        have := hall i
        rw [hneg, hi] at this
        cases this
      simp [hall, hnone]
    · have hex : ∃ i : Fin k, (P.branches i).eval x = true := by
        by_contra hnone
        apply hall
        intro i
        have hnf : (P.branches i).eval x = false := by
          cases hb : (P.branches i).eval x
          · rfl
          · exfalso; exact hnone ⟨i, hb⟩
        rw [(P.branches i).negate_spec.2 x, hnf]
        rfl
      simp [hall, hex]

/-! ## Section 2: Constructive `(2n + 1) |P|` Complete-ROBP Compiler (`[SS-E4]`) -/

section CompleteROBPCompiler

open Classical

private noncomputable def Reachable {n : Nat} (P : DetBP n) (u : Nat) : Prop :=
  ∃ p, P.Walk P.start u p

private theorem reachable_start {n : Nat} (P : DetBP n) : Reachable P P.start :=
  ⟨[], rfl, P.start_lt⟩

private noncomputable def VPre {n : Nat} (P : DetBP n) (u : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ p, P.Walk P.start u p ∧ x ∈ DetBP.walkVars p

private theorem vpre_start_empty {n : Nat} (P : DetBP n) : VPre P P.start = ∅ := by
  ext x
  simp only [VPre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_exists, not_and]
  intro p hp hmem
  rw [hp.self_nil] at hmem
  simp [DetBP.walkVars] at hmem

private theorem vpre_branch_not_mem {n : Nat} (P : SyntacticROBP n) {u : Nat}
    (_hru : Reachable P.toDetBP u) (hu : u < P.toDetBP.nodes.length) {v : Fin n} {lo hi : Nat}
    (hbr : P.toDetBP.nodes[u] = .branch v lo hi) : v ∉ VPre P.toDetBP u := by
  intro hv
  simp only [VPre, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨p, hwp, hvp⟩
  have hstep : P.toDetBP.Walk u lo [(u, v, false)] :=
    ⟨rfl, hu, lo, hi, hbr, ⟨rfl, (P.toDetBP.children_lt u hu v lo hi hbr).1⟩⟩
  have hro := P.readOnce lo (p ++ [(u, v, false)]) (hwp.append hstep)
  rw [DetBP.walk_readOnce_append_iff] at hro
  exact Finset.disjoint_left.mp hro.2.2 hvp (by simp [DetBP.walkVars])

private theorem vpre_step_subset {n : Nat} (P : DetBP n) {u : Nat}
    (hru : Reachable P u) (hu : u < P.nodes.length) {v : Fin n} {lo hi : Nat}
    (hbr : P.nodes[u] = .branch v lo hi) (b : Bool) :
    insert v (VPre P u) ⊆ VPre P (if b then hi else lo) := by
  intro x hx
  simp only [VPre, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have hstep : P.Walk u (if b then hi else lo) [(u, v, b)] :=
    ⟨rfl, hu, lo, hi, hbr, ⟨rfl, by cases b <;> [exact (P.children_lt u hu v lo hi hbr).1;
      exact (P.children_lt u hu v lo hi hbr).2]⟩⟩
  rcases hx with rfl | ⟨p, hwp, hxp⟩
  · rcases hru with ⟨p, hwp⟩
    refine ⟨p ++ [(u, x, b)], hwp.append hstep, ?_⟩
    simp [DetBP.walkVars]
  · refine ⟨p ++ [(u, v, b)], hwp.append hstep, ?_⟩
    simp [DetBP.walkVars, DetBP.mem_walkVars_iff.mp hxp]

private noncomputable def edgeDiff {n : Nat} (P : DetBP n) (u : Nat) (v : Fin n)
    (w : Nat) : List (Fin n) :=
  if Reachable P u then
    (List.finRange n).filter (fun x => decide (x ∈ VPre P w ∧ x ∉ insert v (VPre P u)))
  else []

private noncomputable def sinkDiff {n : Nat} (P : DetBP n) (u : Nat) : List (Fin n) :=
  if Reachable P u then
    (List.finRange n).filter (fun x => decide (x ∉ VPre P u))
  else []

private theorem edgeDiff_nodup {n : Nat} (P : DetBP n) (u : Nat) (v : Fin n) (w : Nat) :
    (edgeDiff P u v w).Nodup := by
  unfold edgeDiff
  split_ifs
  · exact (List.nodup_finRange n).filter _
  · exact List.nodup_nil

private theorem edgeDiff_length_le {n : Nat} (P : DetBP n) (u : Nat) (v : Fin n) (w : Nat) :
    (edgeDiff P u v w).length ≤ n := by
  unfold edgeDiff
  split_ifs
  · exact (List.length_filter_le _ _).trans (by simp)
  · simp

private theorem sinkDiff_nodup {n : Nat} (P : DetBP n) (u : Nat) :
    (sinkDiff P u).Nodup := by
  unfold sinkDiff
  split_ifs
  · exact (List.nodup_finRange n).filter _
  · exact List.nodup_nil

private theorem sinkDiff_length_le {n : Nat} (P : DetBP n) (u : Nat) :
    (sinkDiff P u).length ≤ n := by
  unfold sinkDiff
  split_ifs
  · exact (List.length_filter_le _ _).trans (by simp)
  · simp

private theorem mem_edgeDiff_iff {n : Nat} {P : DetBP n} {u : Nat} (hru : Reachable P u)
    {v : Fin n} {w : Nat} {x : Fin n} :
    x ∈ edgeDiff P u v w ↔ x ∈ VPre P w ∧ x ∉ insert v (VPre P u) := by
  simp [edgeDiff, hru]

private theorem mem_sinkDiff_iff {n : Nat} {P : DetBP n} {u : Nat} (hru : Reachable P u)
    {x : Fin n} : x ∈ sinkDiff P u ↔ x ∉ VPre P u := by
  simp [sinkDiff, hru]

private def slot0 (N n u j : Nat) : Nat := N + 2 * n * u + j

private def slot1 (N n u j : Nat) : Nat := N + 2 * n * u + n + j

private theorem slot0_lt {N n u j : Nat} (hu : u < N) (hj : j < n) :
    slot0 N n u j < (2 * n + 1) * N := by
  unfold slot0
  have h1 : 2 * n * u + j < 2 * n * N := by
    have hu1 : u + 1 ≤ N := hu
    calc 2 * n * u + j < 2 * n * u + 2 * n := by omega
      _ = 2 * n * (u + 1) := by ring
      _ ≤ 2 * n * N := Nat.mul_le_mul_left _ hu1
  have h2 : (2 * n + 1) * N = N + 2 * n * N := by ring
  omega

private theorem slot1_lt {N n u j : Nat} (hu : u < N) (hj : j < n) :
    slot1 N n u j < (2 * n + 1) * N := by
  unfold slot1
  have h1 : 2 * n * u + n + j < 2 * n * N := by
    have hu1 : u + 1 ≤ N := hu
    calc 2 * n * u + n + j < 2 * n * u + 2 * n := by omega
      _ = 2 * n * (u + 1) := by ring
      _ ≤ 2 * n * N := Nat.mul_le_mul_left _ hu1
  have h2 : (2 * n + 1) * N = N + 2 * n * N := by ring
  omega

private theorem slot0_div {N n u j : Nat} (hn : 0 < n) (hj : j < n) :
    (slot0 N n u j - N) / (2 * n) = u ∧ (slot0 N n u j - N) % (2 * n) = j := by
  unfold slot0
  have hsub : N + 2 * n * u + j - N = j + 2 * n * u := by omega
  have h2n : 0 < 2 * n := by omega
  have hj2 : j < 2 * n := by omega
  rw [hsub, Nat.add_mul_div_left _ _ h2n, Nat.div_eq_of_lt hj2, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2]
  exact ⟨rfl, rfl⟩

private theorem slot1_div {N n u j : Nat} (hn : 0 < n) (hj : j < n) :
    (slot1 N n u j - N) / (2 * n) = u ∧ (slot1 N n u j - N) % (2 * n) = n + j := by
  unfold slot1
  have hsub : N + 2 * n * u + n + j - N = (n + j) + 2 * n * u := by omega
  have h2n : 0 < 2 * n := by omega
  have hj2 : n + j < 2 * n := by omega
  rw [hsub, Nat.add_mul_div_left _ _ h2n, Nat.div_eq_of_lt hj2, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2]
  exact ⟨rfl, rfl⟩

private noncomputable def completeNodeAt {n : Nat} (P : DetBP n) (idx : Nat) : ROBPNode n :=
  let N := P.nodes.length
  if hidx : idx < N then
    match P.nodes[idx] with
    | .branch v lo hi =>
        let d0 := edgeDiff P idx v lo
        let d1 := edgeDiff P idx v hi
        let lo' := if d0 = [] then lo else slot0 N n idx 0
        let hi' := if d1 = [] then hi else slot1 N n idx 0
        .branch v lo' hi'
    | .sink b =>
        match sinkDiff P idx with
        | [] => .sink b
        | x₀ :: _ => .branch x₀ (slot0 N n idx 0) (slot0 N n idx 0)
  else
    let u := (idx - N) / (2 * n)
    let rem := (idx - N) % (2 * n)
    if hu : u < N then
      if rem < n then
        let j := rem
        match P.nodes[u] with
        | .branch v lo _ =>
            let d0 := edgeDiff P u v lo
            if hj : j < d0.length then
              let nxt := if j + 1 < d0.length then slot0 N n u (j + 1) else lo
              .branch (d0[j]) nxt nxt
            else .sink false
        | .sink b =>
            match sinkDiff P u with
            | [] => .sink false
            | _ :: xs =>
                if hj : j < xs.length then
                  .branch (xs[j]) (slot0 N n u (j + 1)) (slot0 N n u (j + 1))
                else if j = xs.length then .sink b
                else .sink false
      else
        let j := rem - n
        match P.nodes[u] with
        | .branch v _ hi =>
            let d1 := edgeDiff P u v hi
            if hj : j < d1.length then
              let nxt := if j + 1 < d1.length then slot1 N n u (j + 1) else hi
              .branch (d1[j]) nxt nxt
            else .sink false
        | .sink _ => .sink false
    else .sink false

private def completeRank {n : Nat} (P : DetBP n) (idx : Nat) : Nat :=
  let N := P.nodes.length
  if idx < N then (n + 2) * P.rank idx
  else
    let u := (idx - N) / (2 * n)
    let rem := (idx - N) % (2 * n)
    let j := if rem < n then rem else rem - n
    (n + 2) * P.rank u + j + 1

private noncomputable def completeNodesList {n : Nat} (P : DetBP n) : List (ROBPNode n) :=
  (List.range ((2 * n + 1) * P.nodes.length)).map (completeNodeAt P)

private theorem completeNodesList_length {n : Nat} (P : DetBP n) :
    (completeNodesList P).length = (2 * n + 1) * P.nodes.length := by
  simp [completeNodesList]

private theorem completeNodesList_getElem? {n : Nat} (P : DetBP n) {idx : Nat}
    (hidx : idx < (2 * n + 1) * P.nodes.length) :
    (completeNodesList P)[idx]? = some (completeNodeAt P idx) := by
  simp [completeNodesList, hidx]

private theorem iteT {α : Type*} {c : Prop} [Decidable c] {t e : α} (h : c) :
    (if c then t else e) = t := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
  · exact False.elim (hc h)

private theorem iteF {α : Type*} {c : Prop} [Decidable c] {t e : α} (h : ¬c) :
    (if c then t else e) = e := by
  by_cases hc : c
  · exact False.elim (h hc)
  · simp only [hc, ↓reduceIte]

private theorem diteT {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : (c → False) → α}
    (h : c) : (if hc : c then t hc else e hc) = t h := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]
  · exact False.elim (hc h)

private theorem diteF {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : (c → False) → α}
    (h : c → False) : (if hc : c then t hc else e hc) = e h := by
  by_cases hc : c
  · exact False.elim (h hc)
  · simp only [hc, ↓reduceDIte]

private theorem nodup_getElem_not_mem_take {α : Type*} {l : List α} (hnd : l.Nodup) {i : Nat}
    (hi : i < l.length) : l[i] ∉ l.take i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      cases i with
      | zero => simp
      | succ k =>
          intro hm
          rw [List.take_succ_cons, List.mem_cons] at hm
          rcases hm with heq | hmem
          · exact hnd.1 (heq ▸ List.getElem_mem (by simpa using hi))
          · exact ih hnd.2 (by simpa using hi) hmem

private theorem completeNodesList_getElem {n : Nat} (P : DetBP n) {idx : Nat}
    (hidx : idx < (completeNodesList P).length) :
    (completeNodesList P)[idx] = completeNodeAt P idx := by
  have _hlt : idx < (2 * n + 1) * P.nodes.length := by
    rw [completeNodesList_length] at hidx; exact hidx
  simp [completeNodesList]

private theorem completeNodeAt_children_rank {n : Nat} (P : DetBP n) :
    ∀ idx, idx < (2 * n + 1) * P.nodes.length →
      ∀ v' lo' hi', completeNodeAt P idx = .branch v' lo' hi' →
        (lo' < (2 * n + 1) * P.nodes.length ∧ hi' < (2 * n + 1) * P.nodes.length) ∧
        (completeRank P idx < completeRank P lo' ∧ completeRank P idx < completeRank P hi') := by
  intro idx hidx v' lo' hi' hbr
  let N := P.nodes.length
  have hn_pos_of_ne : ∀ {l : List (Fin n)}, l ≠ [] → l.length ≤ n → 0 < n := by
    intro l hne hle; cases l with | nil => exact absurd rfl hne | cons _ _ => simp at hle; omega
  by_cases hltN : idx < N
  · have hbr' := hbr
    unfold completeNodeAt at hbr'
    rw [diteT hltN] at hbr'
    cases hnd : P.nodes[idx] with
    | branch v lo hi =>
        rw [hnd] at hbr'
        dsimp only at hbr'
        injection hbr' with hv' hlo' hhi'
        subst hv' hlo' hhi'
        have hch := P.children_lt idx hltN v lo hi hnd
        have hrk := P.rank_lt idx hltN v lo hi hnd
        have hc0 : (if edgeDiff P idx v lo = [] then lo else slot0 N n idx 0) < (2 * n + 1) * N ∧
            completeRank P idx <
              completeRank P (if edgeDiff P idx v lo = [] then lo else slot0 N n idx 0) := by
          by_cases he : edgeDiff P idx v lo = []
          · simp only [he, ↓reduceIte]
            have hlo_lt : lo < (2 * n + 1) * N :=
              lt_of_lt_of_le hch.1 (Nat.le_mul_of_pos_left N (by omega))
            have hr0 : completeRank P idx = (n + 2) * P.rank idx := by
              unfold completeRank; rw [iteT hltN]
            have hr1 : completeRank P lo = (n + 2) * P.rank lo := by
              unfold completeRank; rw [iteT hch.1]
            rw [hr0, hr1]
            exact ⟨hlo_lt, Nat.mul_lt_mul_of_pos_left hrk.1 (by omega)⟩
          · simp only [he, ↓reduceIte]
            have hn : 0 < n := hn_pos_of_ne he (edgeDiff_length_le P idx v lo)
            have hs_ge : ¬ slot0 N n idx 0 < N := by unfold slot0; omega
            have hsd := slot0_div (N := N) (u := idx) hn hn
            have hr0 : completeRank P idx = (n + 2) * P.rank idx := by
              unfold completeRank; rw [iteT hltN]
            have hr1 : completeRank P (slot0 N n idx 0) = (n + 2) * P.rank idx + 0 + 1 := by
              unfold completeRank; rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2, iteT hn]
            rw [hr0, hr1]
            exact ⟨slot0_lt hltN hn, by omega⟩
        have hc1 : (if edgeDiff P idx v hi = [] then hi else slot1 N n idx 0) < (2 * n + 1) * N ∧
            completeRank P idx <
              completeRank P (if edgeDiff P idx v hi = [] then hi else slot1 N n idx 0) := by
          by_cases he : edgeDiff P idx v hi = []
          · simp only [he, ↓reduceIte]
            have hhi_lt : hi < (2 * n + 1) * N :=
              lt_of_lt_of_le hch.2 (Nat.le_mul_of_pos_left N (by omega))
            have hr0 : completeRank P idx = (n + 2) * P.rank idx := by
              unfold completeRank; rw [iteT hltN]
            have hr1 : completeRank P hi = (n + 2) * P.rank hi := by
              unfold completeRank; rw [iteT hch.2]
            rw [hr0, hr1]
            exact ⟨hhi_lt, Nat.mul_lt_mul_of_pos_left hrk.2 (by omega)⟩
          · simp only [he, ↓reduceIte]
            have hn : 0 < n := hn_pos_of_ne he (edgeDiff_length_le P idx v hi)
            have hs_ge : ¬ slot1 N n idx 0 < N := by unfold slot1; omega
            have hsd := slot1_div (N := N) (u := idx) hn hn
            have hn_not : ¬ (n + 0 < n) := by omega
            have hr0 : completeRank P idx = (n + 2) * P.rank idx := by
              unfold completeRank; rw [iteT hltN]
            have hr1 : completeRank P (slot1 N n idx 0) = (n + 2) * P.rank idx + 0 + 1 := by
              unfold completeRank
              rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2, iteF hn_not, Nat.add_sub_cancel_left]
            rw [hr0, hr1]
            exact ⟨slot1_lt hltN hn, by omega⟩
        exact ⟨⟨hc0.1, hc1.1⟩, ⟨hc0.2, hc1.2⟩⟩
    | sink b =>
        rw [hnd] at hbr'
        dsimp only at hbr'
        cases hsd : sinkDiff P idx with
        | nil => rw [hsd] at hbr'; cases hbr'
        | cons x₀ xs =>
            rw [hsd] at hbr'
            injection hbr' with hv' hlo' hhi'
            subst hv' hlo' hhi'
            have hlen := sinkDiff_length_le P idx
            rw [hsd] at hlen
            have hn : 0 < n := by simp at hlen; omega
            have hs_ge : ¬ slot0 N n idx 0 < N := by unfold slot0; omega
            have hdiv := slot0_div (N := N) (u := idx) hn hn
            have hs_lt := slot0_lt hltN hn
            have hr0 : completeRank P idx = (n + 2) * P.rank idx := by
              unfold completeRank; rw [iteT hltN]
            have hr1 : completeRank P (slot0 N n idx 0) = (n + 2) * P.rank idx + 0 + 1 := by
              unfold completeRank; rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2, iteT hn]
            rw [hr0, hr1]
            exact ⟨⟨hs_lt, hs_lt⟩, by omega, by omega⟩
  · have hbr' := hbr
    unfold completeNodeAt at hbr'
    rw [diteF hltN] at hbr'
    let u := (idx - N) / (2 * n)
    let rem := (idx - N) % (2 * n)
    change (if hu : u < N then _ else _) = ROBPNode.branch v' lo' hi' at hbr'
    by_cases hu : u < N
    · rw [diteT hu] at hbr'
      by_cases hrem : rem < n
      · have hn : 0 < n := by omega
        rw [iteT hrem] at hbr'
        cases hnd : P.nodes[u] with
        | branch v lo hi =>
            rw [hnd] at hbr'
            dsimp only at hbr'
            by_cases hj : rem < (edgeDiff P u v lo).length
            · rw [diteT hj] at hbr'
              injection hbr' with hv' hlo' hhi'
              subst hv' hlo' hhi'
              have hch := P.children_lt u hu v lo hi hnd
              have hrk := P.rank_lt u hu v lo hi hnd
              have hle := edgeDiff_length_le P u v lo
              have hrk_eq : completeRank P idx = (n + 2) * P.rank u + rem + 1 := by
                unfold completeRank; rw [iteF hltN]; dsimp only; rw [iteT hrem]
              by_cases hj1 : rem + 1 < (edgeDiff P u v lo).length
              · rw [iteT hj1]
                have hs_lt := slot0_lt hu (by omega : rem + 1 < n)
                have hs_ge : ¬ slot0 N n u (rem + 1) < N := by unfold slot0; omega
                have hsd := slot0_div (N := N) (u := u) hn (by omega : rem + 1 < n)
                have hrk_nxt : completeRank P (slot0 N n u (rem + 1)) =
                    (n + 2) * P.rank u + (rem + 1) + 1 := by
                  unfold completeRank
                  rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2, iteT (by omega : rem + 1 < n)]
                rw [hrk_eq, hrk_nxt]
                exact ⟨⟨hs_lt, hs_lt⟩, by omega, by omega⟩
              · rw [iteF hj1]
                have hlo_lt : lo < (2 * n + 1) * N :=
                  lt_of_lt_of_le hch.1 (Nat.le_mul_of_pos_left N (by omega))
                have hrk_lo : completeRank P lo = (n + 2) * P.rank lo := by
                  unfold completeRank; rw [iteT hch.1]
                have hstep : (n + 2) * P.rank u + rem + 1 < (n + 2) * P.rank lo := by
                  have hmul : (n + 2) * (P.rank u + 1) ≤ (n + 2) * P.rank lo :=
                    Nat.mul_le_mul_left _ hrk.1
                  rw [Nat.mul_add, Nat.mul_one] at hmul
                  omega
                rw [hrk_eq, hrk_lo]
                exact ⟨⟨hlo_lt, hlo_lt⟩, hstep, hstep⟩
            · rw [diteF hj] at hbr'; cases hbr'
        | sink b =>
            rw [hnd] at hbr'
            dsimp only at hbr'
            cases hsd : sinkDiff P u with
            | nil => rw [hsd] at hbr'; cases hbr'
            | cons x₀ xs =>
                rw [hsd] at hbr'
                dsimp only at hbr'
                by_cases hj : rem < xs.length
                · rw [diteT hj] at hbr'
                  injection hbr' with hv' hlo' hhi'
                  subst hv' hlo' hhi'
                  have hle := sinkDiff_length_le P u
                  rw [hsd, List.length_cons] at hle
                  have hs_lt := slot0_lt hu (by omega : rem + 1 < n)
                  have hs_ge : ¬ slot0 N n u (rem + 1) < N := by unfold slot0; omega
                  have hdiv := slot0_div (N := N) (u := u) hn (by omega : rem + 1 < n)
                  have hrk_eq : completeRank P idx = (n + 2) * P.rank u + rem + 1 := by
                    unfold completeRank; rw [iteF hltN]; dsimp only; rw [iteT hrem]
                  have hrk_nxt : completeRank P (slot0 N n u (rem + 1)) =
                      (n + 2) * P.rank u + (rem + 1) + 1 := by
                    unfold completeRank
                    rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2, iteT (by omega : rem + 1 < n)]
                  rw [hrk_eq, hrk_nxt]
                  exact ⟨⟨hs_lt, hs_lt⟩, by omega, by omega⟩
                · rw [diteF hj] at hbr'
                  split_ifs at hbr'
      · have hn : 0 < n := by
          by_contra hn0
          have h0 : n = 0 := by omega
          subst h0
          simp only [Nat.mul_zero] at hidx
          omega
        rw [iteF hrem] at hbr'
        cases hnd : P.nodes[u] with
        | sink b => rw [hnd] at hbr'; cases hbr'
        | branch v lo hi =>
            rw [hnd] at hbr'
            dsimp only at hbr'
            by_cases hj : rem - n < (edgeDiff P u v hi).length
            · rw [diteT hj] at hbr'
              injection hbr' with hv' hlo' hhi'
              subst hv' hlo' hhi'
              have hch := P.children_lt u hu v lo hi hnd
              have hrk := P.rank_lt u hu v lo hi hnd
              have hle := edgeDiff_length_le P u v hi
              have hrk_eq : completeRank P idx = (n + 2) * P.rank u + (rem - n) + 1 := by
                unfold completeRank; rw [iteF hltN]; dsimp only; rw [iteF hrem]
              by_cases hj1 : (rem - n) + 1 < (edgeDiff P u v hi).length
              · rw [iteT hj1]
                have hs_lt := slot1_lt hu (by omega : (rem - n) + 1 < n)
                have hs_ge : ¬ slot1 N n u ((rem - n) + 1) < N := by unfold slot1; omega
                have hsd := slot1_div (N := N) (u := u) hn (by omega : (rem - n) + 1 < n)
                have hn_not : ¬ (n + ((rem - n) + 1) < n) := by omega
                have hrk_nxt : completeRank P (slot1 N n u ((rem - n) + 1)) =
                    (n + 2) * P.rank u + ((rem - n) + 1) + 1 := by
                  unfold completeRank
                  rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2, iteF hn_not, Nat.add_sub_cancel_left]
                rw [hrk_eq, hrk_nxt]
                exact ⟨⟨hs_lt, hs_lt⟩, by omega, by omega⟩
              · rw [iteF hj1]
                have hhi_lt : hi < (2 * n + 1) * N :=
                  lt_of_lt_of_le hch.2 (Nat.le_mul_of_pos_left N (by omega))
                have hrk_hi : completeRank P hi = (n + 2) * P.rank hi := by
                  unfold completeRank; rw [iteT hch.2]
                have hstep : (n + 2) * P.rank u + (rem - n) + 1 < (n + 2) * P.rank hi := by
                  have hmul : (n + 2) * (P.rank u + 1) ≤ (n + 2) * P.rank hi :=
                    Nat.mul_le_mul_left _ hrk.2
                  rw [Nat.mul_add, Nat.mul_one] at hmul
                  omega
                rw [hrk_eq, hrk_hi]
                exact ⟨⟨hhi_lt, hhi_lt⟩, hstep, hstep⟩
            · rw [diteF hj] at hbr'; cases hbr'
    · rw [diteF hu] at hbr'; cases hbr'

private noncomputable def completeDetBP {n : Nat} (P : DetBP n) : DetBP n where
  nodes := completeNodesList P
  start := P.start
  start_lt := by
    rw [completeNodesList_length]
    exact lt_of_lt_of_le P.start_lt (Nat.le_mul_of_pos_left _ (by omega))
  children_lt u hu v lo hi hnd := by
    rw [completeNodesList_getElem P hu] at hnd
    rw [completeNodesList_length] at hu ⊢
    exact (completeNodeAt_children_rank P u hu v lo hi hnd).1
  rank := completeRank P
  rank_lt u hu v lo hi hnd := by
    rw [completeNodesList_getElem P hu] at hnd
    rw [completeNodesList_length] at hu
    exact (completeNodeAt_children_rank P u hu v lo hi hnd).2

private theorem completeDetBP_length {n : Nat} (P : DetBP n) :
    (completeDetBP P).nodes.length = (2 * n + 1) * P.nodes.length :=
  completeNodesList_length P

private theorem completeDetBP_getElem? {n : Nat} (P : DetBP n) {idx : Nat}
    (hidx : idx < (2 * n + 1) * P.nodes.length) :
    (completeDetBP P).nodes[idx]? = some (completeNodeAt P idx) :=
  completeNodesList_getElem? P hidx

private theorem completeDetBP_getElem {n : Nat} (P : DetBP n) {idx : Nat}
    (hidx : idx < (completeDetBP P).nodes.length) :
    (completeDetBP P).nodes[idx] = completeNodeAt P idx :=
  completeNodesList_getElem P hidx

private noncomputable def completeChainOK {n : Nat} (P : DetBP n) (idx : Nat) : Prop :=
  let N := P.nodes.length
  if idx < N then Reachable P idx
  else
    let u := (idx - N) / (2 * n)
    let rem := (idx - N) % (2 * n)
    idx < (2 * n + 1) * N ∧
    ∃ hu : u < N, Reachable P u ∧
      match P.nodes[u] with
      | .branch v lo hi =>
          if rem < n then rem < (edgeDiff P u v lo).length
          else rem - n < (edgeDiff P u v hi).length
      | .sink _ => rem < n ∧ ∃ x₀ xs, sinkDiff P u = x₀ :: xs ∧ rem ≤ xs.length

private noncomputable def completeExpVars {n : Nat} (P : DetBP n) (idx : Nat) : Finset (Fin n) :=
  let N := P.nodes.length
  if idx < N then VPre P idx
  else
    let u := (idx - N) / (2 * n)
    let rem := (idx - N) % (2 * n)
    if hu : u < N then
      match P.nodes[u] with
      | .branch v lo hi =>
          if rem < n then insert v (VPre P u) ∪ ((edgeDiff P u v lo).take rem).toFinset
          else insert v (VPre P u) ∪ ((edgeDiff P u v hi).take (rem - n)).toFinset
      | .sink _ =>
          if rem < n then VPre P u ∪ ((sinkDiff P u).take (rem + 1)).toFinset
          else ∅
    else ∅

private theorem edgeDiff_union_eq {n : Nat} (P : SyntacticROBP n) {u : Nat}
    (hru : Reachable P.toDetBP u) (hu : u < P.toDetBP.nodes.length) {v : Fin n} {lo hi : Nat}
    (hbr : P.toDetBP.nodes[u] = .branch v lo hi) (b : Bool) :
    insert v (VPre P.toDetBP u) ∪ (edgeDiff P.toDetBP u v (if b then hi else lo)).toFinset =
      VPre P.toDetBP (if b then hi else lo) := by
  ext x
  simp only [Finset.mem_union, List.mem_toFinset, mem_edgeDiff_iff hru]
  constructor
  · rintro (hx | ⟨hxw, _⟩)
    · exact vpre_step_subset P.toDetBP hru hu hbr b hx
    · exact hxw
  · intro hxw
    by_cases hxi : x ∈ insert v (VPre P.toDetBP u)
    · exact Or.inl hxi
    · exact Or.inr ⟨hxw, hxi⟩

private theorem sinkDiff_union_univ {n : Nat} (P : DetBP n) {u : Nat} (hru : Reachable P u) :
    VPre P u ∪ (sinkDiff P u).toFinset = Finset.univ := by
  ext x
  simp only [Finset.mem_union, List.mem_toFinset, mem_sinkDiff_iff hru, Finset.mem_univ, iff_true]
  exact Classical.em (x ∈ VPre P u)

private theorem list_take_succ_toFinset {α : Type} [DecidableEq α] (l : List α) {j : Nat}
    (hj : j < l.length) :
    (l.take (j + 1)).toFinset = insert (l[j]) (l.take j).toFinset := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_insert]
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mem_append,
    List.mem_singleton]
  exact or_comm

private theorem complete_step_invariant {n : Nat} (P : SyntacticROBP n) {idx : Nat}
    (hidx : idx < (completeDetBP P.toDetBP).nodes.length) (hok : completeChainOK P.toDetBP idx) :
    (∀ b : Bool, (completeDetBP P.toDetBP).nodes[idx] = .sink b →
      completeExpVars P.toDetBP idx = Finset.univ) ∧
    (∀ v' lo' hi', (completeDetBP P.toDetBP).nodes[idx] = .branch v' lo' hi' →
      v' ∉ completeExpVars P.toDetBP idx ∧
      completeChainOK P.toDetBP lo' ∧
      completeChainOK P.toDetBP hi' ∧
      completeExpVars P.toDetBP lo' = insert v' (completeExpVars P.toDetBP idx) ∧
      completeExpVars P.toDetBP hi' = insert v' (completeExpVars P.toDetBP idx)) := by
  let N := P.toDetBP.nodes.length
  have hget : (completeDetBP P.toDetBP).nodes[idx] = completeNodeAt P.toDetBP idx :=
    completeDetBP_getElem P.toDetBP hidx
  rw [completeDetBP_length] at hidx
  constructor
  · intro b hsk
    rw [hget] at hsk
    by_cases hltN : idx < N
    · have hok' := hok
      unfold completeChainOK at hok'
      rw [iteT hltN] at hok'
      unfold completeNodeAt at hsk
      rw [diteT hltN] at hsk
      cases hnd : P.toDetBP.nodes[idx] with
      | branch v lo hi => rw [hnd] at hsk; cases hsk
      | sink b' =>
          rw [hnd] at hsk
          dsimp only at hsk
          cases hsd : sinkDiff P.toDetBP idx with
          | cons x₀ xs => rw [hsd] at hsk; cases hsk
          | nil =>
              have hun := sinkDiff_union_univ P.toDetBP hok'
              rw [hsd] at hun
              unfold completeExpVars
              rw [iteT hltN]
              simpa using hun
    · have hok' := hok
      unfold completeChainOK at hok'
      rw [iteF hltN] at hok'
      rcases hok' with ⟨_, hu, hru, hmatch⟩
      unfold completeNodeAt at hsk
      rw [diteF hltN, diteT hu] at hsk
      let u := (idx - N) / (2 * n)
      let rem := (idx - N) % (2 * n)
      cases hnd : P.toDetBP.nodes[u] with
      | branch v lo hi =>
          change match P.toDetBP.nodes[u] with | _ => _ at hmatch
          change match P.toDetBP.nodes[u] with | _ => _ = ROBPNode.sink b at hsk
          rw [hnd] at hmatch hsk
          dsimp only at hmatch hsk
          by_cases hrem : rem < n
          · rw [iteT hrem] at hmatch hsk
            rw [diteT hmatch] at hsk
            cases hsk
          · rw [iteF hrem] at hmatch hsk
            rw [diteT hmatch] at hsk
            cases hsk
      | sink b' =>
          change match P.toDetBP.nodes[u] with | _ => _ at hmatch
          change match P.toDetBP.nodes[u] with | _ => _ = ROBPNode.sink b at hsk
          rw [hnd] at hmatch hsk
          dsimp only at hmatch hsk
          rcases hmatch with ⟨hrem, x₀, xs, hsd, hle⟩
          rw [iteT hrem, hsd] at hsk
          dsimp only at hsk
          have hj_not : ¬ rem < xs.length := by
            intro hlt; rw [diteT hlt] at hsk; cases hsk
          rw [diteF hj_not] at hsk
          have hreq : rem = xs.length := by
            dsimp only [rem, N] at hj_not hle ⊢
            omega
          have hun := sinkDiff_union_univ P.toDetBP hru
          have htk : (sinkDiff P.toDetBP u).take (rem + 1) = sinkDiff P.toDetBP u := by
            refine List.take_of_length_le ?_
            rw [hsd, List.length_cons, hreq]
          unfold completeExpVars
          rw [iteF hltN]; dsimp only; rw [diteT hu]
          change match P.toDetBP.nodes[u] with | _ => _ = Finset.univ
          rw [hnd]
          dsimp only
          rw [iteT hrem, htk]
          exact hun
  · intro v' lo' hi' hbr
    rw [hget] at hbr
    by_cases hltN : idx < N
    · have hok' := hok
      unfold completeChainOK at hok'
      rw [iteT hltN] at hok'
      unfold completeNodeAt at hbr
      rw [diteT hltN] at hbr
      cases hnd : P.toDetBP.nodes[idx] with
      | branch v lo hi =>
          rw [hnd] at hbr
          dsimp only at hbr
          injection hbr with hv' hlo' hhi'
          subst v; subst lo' hi'
          have hv_not : v' ∉ VPre P.toDetBP idx := vpre_branch_not_mem P hok' hltN hnd
          have hch := P.toDetBP.children_lt idx hltN v' lo hi hnd
          have hbranch : ∀ (b : Bool),
              let w := if b then hi else lo
              let d := edgeDiff P.toDetBP idx v' w
              let nxt := if d = [] then w else if b then slot1 N n idx 0 else slot0 N n idx 0
              completeChainOK P.toDetBP nxt ∧
              completeExpVars P.toDetBP nxt = insert v' (completeExpVars P.toDetBP idx) := by
            intro b w d nxt
            have hw_lt : w < N := by dsimp [w]; cases b <;> [exact hch.1; exact hch.2]
            have hrw : Reachable P.toDetBP w := by
              rcases hok' with ⟨p, hp⟩
              exact ⟨p ++ [(idx, v', b)], hp.append ⟨rfl, hltN, lo, hi, hnd, ⟨rfl, hw_lt⟩⟩⟩
            by_cases hd : d = []
            · have hev : VPre P.toDetBP w = insert v' (VPre P.toDetBP idx) := by
                have hu := edgeDiff_union_eq P hok' hltN hnd b
                change insert v' (VPre P.toDetBP idx) ∪ d.toFinset = VPre P.toDetBP w at hu
                rw [hd] at hu
                simpa using hu.symm
              have hnxt_eq : nxt = w := iteT hd
              rw [hnxt_eq]
              refine ⟨by unfold completeChainOK; rw [iteT hw_lt]; exact hrw, ?_⟩
              unfold completeExpVars
              rw [iteT hw_lt, iteT hltN, hev]
            · have hpos : 0 < d.length := List.length_pos_iff.mpr hd
              have hn : 0 < n := lt_of_lt_of_le hpos (edgeDiff_length_le P.toDetBP idx v' w)
              cases b
              · have hnx : nxt = slot0 N n idx 0 := by simp [nxt, hd]
                have hs_ge : ¬ slot0 N n idx 0 < N := by unfold slot0; omega
                have hsd := slot0_div (N := N) (u := idx) hn hn
                rw [hnx]
                refine ⟨?_, ?_⟩
                · unfold completeChainOK
                  rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2]
                  refine ⟨slot0_lt hltN hn, hltN, hok', ?_⟩
                  change match P.toDetBP.nodes[idx] with | _ => _
                  rw [hnd]
                  dsimp only
                  rw [iteT hn]
                  exact hpos
                · unfold completeExpVars
                  rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2, diteT hltN, iteT hltN]
                  change match P.toDetBP.nodes[idx] with | _ => _ = _
                  rw [hnd]
                  dsimp only
                  rw [iteT hn]
                  simp
              · have hnx : nxt = slot1 N n idx 0 := by simp [nxt, hd]
                have hs_ge : ¬ slot1 N n idx 0 < N := by unfold slot1; omega
                have hsd := slot1_div (N := N) (u := idx) hn hn
                have hn_not : ¬ n + 0 < n := by omega
                rw [hnx]
                refine ⟨?_, ?_⟩
                · unfold completeChainOK
                  rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2]
                  refine ⟨slot1_lt hltN hn, hltN, hok', ?_⟩
                  change match P.toDetBP.nodes[idx] with | _ => _
                  rw [hnd]
                  dsimp only
                  rw [iteF hn_not]
                  simpa only [Nat.add_zero, Nat.sub_self, ↓reduceIte, d, w] using hpos
                · unfold completeExpVars
                  rw [iteF hs_ge]; dsimp only; rw [hsd.1, hsd.2, diteT hltN, iteT hltN]
                  change match P.toDetBP.nodes[idx] with | _ => _ = _
                  rw [hnd]
                  dsimp only
                  rw [iteF hn_not]
                  simp
          have h0 := hbranch false
          have h1 := hbranch true
          simp only [Bool.false_eq_true, ↓reduceIte] at h0
          simp only [↓reduceIte] at h1
          have hexp_idx : completeExpVars P.toDetBP idx = VPre P.toDetBP idx := by
            unfold completeExpVars; rw [iteT hltN]
          rw [← hexp_idx] at hv_not
          exact ⟨hv_not, h0.1, h1.1, h0.2, h1.2⟩
      | sink b =>
          rw [hnd] at hbr
          dsimp only at hbr
          cases hsd : sinkDiff P.toDetBP idx with
          | nil => rw [hsd] at hbr; cases hbr
          | cons x₀ xs =>
              rw [hsd] at hbr
              injection hbr with hv' hlo' hhi'
              subst x₀; subst lo' hi'
              have hx0_mem : v' ∈ sinkDiff P.toDetBP idx := by rw [hsd]; exact List.mem_cons_self
              have hv_not_vpre : v' ∉ VPre P.toDetBP idx := (mem_sinkDiff_iff hok').mp hx0_mem
              have hlen_sd := sinkDiff_length_le P.toDetBP idx
              rw [hsd, List.length_cons] at hlen_sd
              have hn : 0 < n := by omega
              have hs_ge : ¬ slot0 N n idx 0 < N := by unfold slot0; omega
              have hsd_div := slot0_div (N := N) (u := idx) hn hn
              have hch_ok : completeChainOK P.toDetBP (slot0 N n idx 0) := by
                unfold completeChainOK
                rw [iteF hs_ge]; dsimp only; rw [hsd_div.1, hsd_div.2]
                refine ⟨slot0_lt hltN hn, hltN, hok', ?_⟩
                change match P.toDetBP.nodes[idx] with | _ => _
                rw [hnd]
                exact ⟨hn, v', xs, hsd, Nat.zero_le _⟩
              have hexp_idx : completeExpVars P.toDetBP idx = VPre P.toDetBP idx := by
                unfold completeExpVars; rw [iteT hltN]
              have hexp_eq : completeExpVars P.toDetBP (slot0 N n idx 0) =
                  insert v' (completeExpVars P.toDetBP idx) := by
                unfold completeExpVars
                rw [iteF hs_ge]; dsimp only; rw [hsd_div.1, hsd_div.2, diteT hltN, iteT hltN]
                change match P.toDetBP.nodes[idx] with | _ => _ = _
                rw [hnd]
                dsimp only
                rw [iteT hn, hsd, List.take_succ_cons, List.take_zero]
                ext z
                simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
                  Finset.mem_union, Finset.mem_insert]
                tauto
              exact ⟨hexp_idx ▸ hv_not_vpre, hch_ok, hch_ok, hexp_eq, hexp_eq⟩
    · have hok' := hok
      unfold completeChainOK at hok'
      rw [iteF hltN] at hok'
      rcases hok' with ⟨_, hu, hru, hmatch⟩
      unfold completeNodeAt at hbr
      dsimp only at hbr
      rw [diteF hltN] at hbr
      rw [diteT hu] at hbr
      let u := (idx - N) / (2 * n)
      let rem := (idx - N) % (2 * n)
      cases hnd : P.toDetBP.nodes[u] with
      | branch v lo hi =>
          change match P.toDetBP.nodes[u] with | _ => _ at hmatch
          change match P.toDetBP.nodes[u] with | _ => _ = ROBPNode.branch v' lo' hi' at hbr
          rw [hnd] at hmatch hbr
          dsimp only at hmatch hbr
          have hch := P.toDetBP.children_lt u hu v lo hi hnd
          by_cases hrem : rem < n
          · rw [iteT hrem] at hmatch hbr
            rw [diteT hmatch] at hbr
            injection hbr with hv' hlo' hhi'
            subst lo' hi'
            have hn : 0 < n := by omega
            let d0 := edgeDiff P.toDetBP u v lo
            have hdv0 : d0[rem] = v' := hv'
            have hmem_d0 : v' ∈ d0 := hdv0 ▸ List.getElem_mem hmatch
            have hnot_ins : v' ∉ insert v (VPre P.toDetBP u) :=
              ((mem_edgeDiff_iff hru).mp hmem_d0).2
            have hnot_tk : v' ∉ ((d0.take rem).toFinset) := by
              intro hm
              rw [List.mem_toFinset, ← hdv0] at hm
              exact nodup_getElem_not_mem_take (edgeDiff_nodup P.toDetBP u v lo) hmatch hm
            have hexp_idx : completeExpVars P.toDetBP idx =
                insert v (VPre P.toDetBP u) ∪ (d0.take rem).toFinset := by
              unfold completeExpVars
              rw [iteF hltN]; dsimp only; rw [diteT hu]
              change match P.toDetBP.nodes[u] with | _ => _ = _
              rw [hnd]
              dsimp only
              rw [iteT hrem]
            have hv_not : v' ∉ completeExpVars P.toDetBP idx := by
              rw [hexp_idx, Finset.mem_union]
              rintro (hm | hm)
              · exact hnot_ins hm
              · exact hnot_tk (by simpa [d0] using hm)
            by_cases hj1 : rem + 1 < d0.length
            · have hle_n := edgeDiff_length_le P.toDetBP u v lo
              have hr1 : rem + 1 < n := lt_of_lt_of_le hj1 hle_n
              have hs_ge : ¬ slot0 N n u (rem + 1) < N := by unfold slot0; omega
              have hdiv := slot0_div (N := N) (u := u) hn hr1
              have hnxt_eq : (if rem + 1 < d0.length then slot0 N n u (rem + 1) else lo) =
                  slot0 N n u (rem + 1) := iteT hj1
              have hok_nxt : completeChainOK P.toDetBP (slot0 N n u (rem + 1)) := by
                unfold completeChainOK
                rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2]
                refine ⟨slot0_lt hu hr1, hu, hru, ?_⟩
                change match P.toDetBP.nodes[u] with | _ => _
                rw [hnd]
                dsimp only
                rw [iteT hr1]
                exact hj1
              have hexp_eq : completeExpVars P.toDetBP (slot0 N n u (rem + 1)) =
                  insert v' (completeExpVars P.toDetBP idx) := by
                conv_lhs => unfold completeExpVars
                rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2, diteT hu]
                change match P.toDetBP.nodes[u] with | _ => _ = _
                rw [hnd]
                dsimp only
                rw [iteT hr1, hexp_idx]
                change insert v (VPre P.toDetBP u) ∪ (d0.take (rem + 1)).toFinset = _
                have hrem_lt : rem < d0.length := hmatch
                rw [list_take_succ_toFinset d0 hrem_lt, hdv0, Finset.union_insert]
              change v' ∉ _ ∧ completeChainOK P.toDetBP (if rem + 1 < d0.length then _ else _) ∧ _
              rw [hnxt_eq]
              exact ⟨hv_not, hok_nxt, hok_nxt, hexp_eq, hexp_eq⟩
            · have hrem_eq : rem + 1 = d0.length := by
                dsimp only [rem, d0, u, N] at hmatch hj1 ⊢
                omega
              have hnxt_eq : (if rem + 1 < d0.length then slot0 N n u (rem + 1) else lo) = lo :=
                iteF hj1
              have hrlo : Reachable P.toDetBP lo := by
                rcases hru with ⟨p, hp⟩
                exact ⟨p ++ [(u, v, false)], hp.append ⟨rfl, hu, lo, hi, hnd, ⟨rfl, hch.1⟩⟩⟩
              have hok_nxt : completeChainOK P.toDetBP lo := by
                unfold completeChainOK; rw [iteT hch.1]; exact hrlo
              have htk_all : d0.take (rem + 1) = d0 := List.take_of_length_le (by rw [hrem_eq])
              have hexp_eq : completeExpVars P.toDetBP lo =
                  insert v' (completeExpVars P.toDetBP idx) := by
                have hun := edgeDiff_union_eq P hru hu hnd false
                simp only [Bool.false_eq_true, ↓reduceIte] at hun
                change insert v (VPre P.toDetBP u) ∪ d0.toFinset = VPre P.toDetBP lo at hun
                have hrem_lt : rem < d0.length := hmatch
                rw [← htk_all, list_take_succ_toFinset d0 hrem_lt, hdv0] at hun
                conv_lhs => unfold completeExpVars
                rw [iteT hch.1, hexp_idx, ← hun, Finset.union_insert]
              change v' ∉ _ ∧ completeChainOK P.toDetBP (if rem + 1 < d0.length then _ else _) ∧ _
              rw [hnxt_eq]
              exact ⟨hv_not, hok_nxt, hok_nxt, hexp_eq, hexp_eq⟩
          · rw [iteF hrem] at hmatch hbr
            rw [diteT hmatch] at hbr
            injection hbr with hv' hlo' hhi'
            subst lo' hi'
            have hn : 0 < n := by
              by_contra hn0; have h0 : n = 0 := by omega
              subst h0; exact Fin.elim0 v
            let d1 := edgeDiff P.toDetBP u v hi
            have hdv1 : d1[rem - n] = v' := hv'
            have hmem_d1 : v' ∈ d1 := hdv1 ▸ List.getElem_mem hmatch
            have hnot_ins : v' ∉ insert v (VPre P.toDetBP u) :=
              ((mem_edgeDiff_iff hru).mp hmem_d1).2
            have hnot_tk : v' ∉ ((d1.take (rem - n)).toFinset) := by
              intro hm
              rw [List.mem_toFinset, ← hdv1] at hm
              exact nodup_getElem_not_mem_take (edgeDiff_nodup P.toDetBP u v hi) hmatch hm
            have hexp_idx : completeExpVars P.toDetBP idx =
                insert v (VPre P.toDetBP u) ∪ (d1.take (rem - n)).toFinset := by
              unfold completeExpVars
              rw [iteF hltN]; dsimp only; rw [diteT hu]
              change match P.toDetBP.nodes[u] with | _ => _ = _
              rw [hnd]
              dsimp only
              rw [iteF hrem]
            have hv_not : v' ∉ completeExpVars P.toDetBP idx := by
              rw [hexp_idx, Finset.mem_union]
              rintro (hm | hm)
              · exact hnot_ins hm
              · exact hnot_tk (by simpa [d1] using hm)
            by_cases hj1 : (rem - n) + 1 < d1.length
            · have hle_n := edgeDiff_length_le P.toDetBP u v hi
              have hr1 : (rem - n) + 1 < n := lt_of_lt_of_le hj1 hle_n
              have hs_ge : ¬ slot1 N n u ((rem - n) + 1) < N := by unfold slot1; omega
              have hdiv := slot1_div (N := N) (u := u) hn hr1
              have hn_not : ¬ n + ((rem - n) + 1) < n := by omega
              have hnxt_eq :
                  (if (rem - n) + 1 < d1.length then slot1 N n u ((rem - n) + 1) else hi) =
                    slot1 N n u ((rem - n) + 1) := iteT hj1
              have hok_nxt : completeChainOK P.toDetBP (slot1 N n u ((rem - n) + 1)) := by
                unfold completeChainOK
                rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2]
                refine ⟨slot1_lt hu hr1, hu, hru, ?_⟩
                change match P.toDetBP.nodes[u] with | _ => _
                rw [hnd]
                dsimp only
                rw [iteF hn_not, Nat.add_sub_cancel_left]
                exact hj1
              have hexp_eq : completeExpVars P.toDetBP (slot1 N n u ((rem - n) + 1)) =
                  insert v' (completeExpVars P.toDetBP idx) := by
                conv_lhs => unfold completeExpVars
                rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2, diteT hu]
                change match P.toDetBP.nodes[u] with | _ => _ = _
                rw [hnd]
                dsimp only
                rw [iteF hn_not, Nat.add_sub_cancel_left, hexp_idx]
                change insert v (VPre P.toDetBP u) ∪ (d1.take ((rem - n) + 1)).toFinset = _
                have hrem_lt : rem - n < d1.length := hmatch
                rw [list_take_succ_toFinset d1 hrem_lt, hdv1, Finset.union_insert]
              change v' ∉ _ ∧ completeChainOK P.toDetBP (if (rem - n) + 1 < d1.length then _ else _) ∧ _
              rw [hnxt_eq]
              exact ⟨hv_not, hok_nxt, hok_nxt, hexp_eq, hexp_eq⟩
            · have hrem_eq : (rem - n) + 1 = d1.length := by
                dsimp only [rem, d1, u, N] at hmatch hj1 ⊢
                omega
              have hnxt_eq :
                  (if (rem - n) + 1 < d1.length then slot1 N n u ((rem - n) + 1) else hi) = hi :=
                iteF hj1
              have hrhi : Reachable P.toDetBP hi := by
                rcases hru with ⟨p, hp⟩
                exact ⟨p ++ [(u, v, true)], hp.append ⟨rfl, hu, lo, hi, hnd, ⟨rfl, hch.2⟩⟩⟩
              have hok_nxt : completeChainOK P.toDetBP hi := by
                unfold completeChainOK; rw [iteT hch.2]; exact hrhi
              have htk_all : d1.take ((rem - n) + 1) = d1 := List.take_of_length_le (by rw [hrem_eq])
              have hexp_eq : completeExpVars P.toDetBP hi =
                  insert v' (completeExpVars P.toDetBP idx) := by
                have hun := edgeDiff_union_eq P hru hu hnd true
                simp only [↓reduceIte] at hun
                change insert v (VPre P.toDetBP u) ∪ d1.toFinset = VPre P.toDetBP hi at hun
                have hrem_lt : rem - n < d1.length := hmatch
                rw [← htk_all, list_take_succ_toFinset d1 hrem_lt, hdv1] at hun
                conv_lhs => unfold completeExpVars
                rw [iteT hch.2, hexp_idx, ← hun, Finset.union_insert]
              change v' ∉ _ ∧ completeChainOK P.toDetBP (if (rem - n) + 1 < d1.length then _ else _) ∧ _
              rw [hnxt_eq]
              exact ⟨hv_not, hok_nxt, hok_nxt, hexp_eq, hexp_eq⟩
      | sink b =>
          change match P.toDetBP.nodes[u] with | _ => _ at hmatch
          change match P.toDetBP.nodes[u] with | _ => _ = ROBPNode.branch v' lo' hi' at hbr
          rw [hnd] at hmatch hbr
          dsimp only at hmatch hbr
          rcases hmatch with ⟨hrem, x₀, xs, hsd, hle⟩
          rw [iteT hrem, hsd] at hbr
          dsimp only at hbr
          by_cases hj : rem < xs.length
          · rw [diteT hj] at hbr
            injection hbr with hv' hlo' hhi'
            subst lo' hi'
            have hsd_len := sinkDiff_length_le P.toDetBP u
            rw [hsd, List.length_cons] at hsd_len
            have hn : 0 < n := by omega
            have hr1 : rem + 1 < n := by omega
            have hmem_sd : v' ∈ sinkDiff P.toDetBP u := by
              rw [hsd, ← hv']; exact List.mem_cons_of_mem x₀ (List.getElem_mem hj)
            have hv_not_u : v' ∉ VPre P.toDetBP u := (mem_sinkDiff_iff hru).mp hmem_sd
            have hget_sd : (sinkDiff P.toDetBP u)[rem + 1]'(by rw [hsd]; simp; omega) = v' := by
              simp only [show sinkDiff P.toDetBP u = x₀ :: xs from hsd, List.getElem_cons_succ]
              exact hv'
            have hnot_tk : v' ∉ ((sinkDiff P.toDetBP u).take (rem + 1)).toFinset := by
              intro hm
              rw [List.mem_toFinset] at hm
              have hnd_sd := sinkDiff_nodup P.toDetBP u
              have h1 := nodup_getElem_not_mem_take hnd_sd (i := rem + 1) (by rw [hsd]; simp; omega)
              rw [hget_sd] at h1
              exact h1 hm
            have hexp_idx : completeExpVars P.toDetBP idx =
                VPre P.toDetBP u ∪ ((sinkDiff P.toDetBP u).take (rem + 1)).toFinset := by
              unfold completeExpVars
              rw [iteF hltN]; dsimp only; rw [diteT hu]
              change match P.toDetBP.nodes[u] with | _ => _ = _
              rw [hnd]
              dsimp only
              rw [iteT hrem]
            have hv_not : v' ∉ completeExpVars P.toDetBP idx := by
              rw [hexp_idx]
              simp [hv_not_u, hnot_tk]
            have hs_ge : ¬ slot0 N n u (rem + 1) < N := by unfold slot0; omega
            have hdiv := slot0_div (N := N) (u := u) hn hr1
            have hok_nxt : completeChainOK P.toDetBP (slot0 N n u (rem + 1)) := by
              unfold completeChainOK
              rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2]
              refine ⟨slot0_lt hu hr1, hu, hru, ?_⟩
              change match P.toDetBP.nodes[u] with | _ => _
              rw [hnd]
              exact ⟨hr1, x₀, xs, hsd, by omega⟩
            have hexp_eq : completeExpVars P.toDetBP (slot0 N n u (rem + 1)) =
                insert v' (completeExpVars P.toDetBP idx) := by
              conv_lhs => unfold completeExpVars
              rw [iteF hs_ge]; dsimp only; rw [hdiv.1, hdiv.2, diteT hu]
              change match P.toDetBP.nodes[u] with | _ => _ = _
              rw [hnd]
              dsimp only
              rw [iteT hr1, hexp_idx]
              rw [list_take_succ_toFinset (sinkDiff P.toDetBP u) (by rw [hsd]; simp; omega), hget_sd,
                Finset.union_insert]
            exact ⟨hv_not, hok_nxt, hok_nxt, hexp_eq, hexp_eq⟩
          · rw [diteF hj] at hbr
            split_ifs at hbr

private theorem complete_walk_invariant {n : Nat} (P : SyntacticROBP n) :
    ∀ {idx : Nat} {p : List (Nat × Fin n × Bool)},
      (completeDetBP P.toDetBP).Walk P.toDetBP.start idx p →
      completeChainOK P.toDetBP idx ∧
      (p.map (fun s => s.2.1)).Nodup ∧
      DetBP.walkVars p = completeExpVars P.toDetBP idx := by
  intro idx p hw
  suffices h : ∀ u v (q : List (Nat × Fin n × Bool)),
      (completeDetBP P.toDetBP).Walk u v q →
      completeChainOK P.toDetBP u →
      completeChainOK P.toDetBP v ∧
      (q.map (fun s => s.2.1)).Nodup ∧
      completeExpVars P.toDetBP v = completeExpVars P.toDetBP u ∪ DetBP.walkVars q ∧
      Disjoint (completeExpVars P.toDetBP u) (DetBP.walkVars q) by
    have hst : completeChainOK P.toDetBP P.toDetBP.start := by
      unfold completeChainOK
      rw [iteT P.toDetBP.start_lt]
      exact reachable_start P.toDetBP
    have hs := h P.toDetBP.start idx p hw hst
    have hem : completeExpVars P.toDetBP P.toDetBP.start = ∅ := by
      unfold completeExpVars
      rw [iteT P.toDetBP.start_lt]
      exact vpre_start_empty P.toDetBP
    rw [hem, Finset.empty_union] at hs
    exact ⟨hs.1, hs.2.1, hs.2.2.1.symm⟩
  intro u v q hq hok
  induction q generalizing u with
  | nil =>
      rcases hq with ⟨rfl, _⟩
      exact ⟨hok, List.nodup_nil, by simp [DetBP.walkVars], Finset.disjoint_empty_right _⟩
  | cons s rest ih =>
      rcases hq with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      have hinv := (complete_step_invariant P hu hok).2 s.2.1 lo hi hbr
      have hok_nxt : completeChainOK P.toDetBP (if s.2.2 then hi else lo) := by
        cases s.2.2 <;> [exact hinv.2.1; exact hinv.2.2.1]
      have hexp_nxt : completeExpVars P.toDetBP (if s.2.2 then hi else lo) =
          insert s.2.1 (completeExpVars P.toDetBP s.1) := by
        cases s.2.2 <;> [exact hinv.2.2.2.1; exact hinv.2.2.2.2]
      obtain ⟨hok_v, hnd_r, hexp_v, hdisj_r⟩ := ih _ hrest hok_nxt
      have hs_notin_r : s.2.1 ∉ (rest.map (fun e => e.2.1)).toFinset := by
        intro hm
        have hm' : s.2.1 ∈ DetBP.walkVars rest := hm
        have hin : s.2.1 ∈ completeExpVars P.toDetBP (if s.2.2 then hi else lo) := by
          rw [hexp_nxt]; exact Finset.mem_insert_self _ _
        exact Finset.disjoint_left.mp hdisj_r hin hm'
      have hnd : ((s :: rest).map (fun e => e.2.1)).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨by simpa using hs_notin_r, hnd_r⟩
      have hvars : DetBP.walkVars (s :: rest) = insert s.2.1 (DetBP.walkVars rest) := by
        ext z; simp [DetBP.walkVars]
      have hdisj : Disjoint (completeExpVars P.toDetBP s.1) (DetBP.walkVars (s :: rest)) := by
        rw [hvars, Finset.disjoint_insert_right]
        refine ⟨hinv.1, Finset.disjoint_of_subset_left ?_ hdisj_r⟩
        rw [hexp_nxt]
        exact Finset.subset_insert _ _
      have hexp_eq : completeExpVars P.toDetBP v =
          completeExpVars P.toDetBP s.1 ∪ DetBP.walkVars (s :: rest) := by
        rw [hexp_v, hexp_nxt, hvars]
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      exact ⟨hok_v, hnd, hexp_eq, hdisj⟩

private theorem completeDetBP_eval_chain {n : Nat} (P : SyntacticROBP n) (x : Fin n → Bool) :
    (∀ u (hu : u < P.toDetBP.nodes.length) v lo hi (hbr : P.toDetBP.nodes[u] = .branch v lo hi)
      (_hru : Reachable P.toDetBP u) (b : Bool) j (hj : j < (edgeDiff P.toDetBP u v (if b then hi else lo)).length),
      let N := P.toDetBP.nodes.length
      let w := if b then hi else lo
      let idx := if b then slot1 N n u j else slot0 N n u j
      have hidx : idx < (completeDetBP P.toDetBP).nodes.length := by
        have hle := edgeDiff_length_le P.toDetBP u v w
        rw [completeDetBP_length]
        cases b <;> [exact slot0_lt hu (lt_of_lt_of_le hj hle); exact slot1_lt hu (lt_of_lt_of_le hj hle)]
      have hw : w < (completeDetBP P.toDetBP).nodes.length := by
        rw [completeDetBP_length]
        have hch := P.toDetBP.children_lt u hu v lo hi hbr
        have hw_lt : w < N := by dsimp [w]; cases b <;> [exact hch.1; exact hch.2]
        exact lt_of_lt_of_le hw_lt (Nat.le_mul_of_pos_left N (by omega))
      (completeDetBP P.toDetBP).evalFrom x idx hidx = (completeDetBP P.toDetBP).evalFrom x w hw) ∧
    (∀ u (hu : u < P.toDetBP.nodes.length) b (_hsk : P.toDetBP.nodes[u] = .sink b)
      (_hru : Reachable P.toDetBP u) x₀ xs (hsd : sinkDiff P.toDetBP u = x₀ :: xs) j (hj : j ≤ xs.length),
      let N := P.toDetBP.nodes.length
      let idx := slot0 N n u j
      have hidx : idx < (completeDetBP P.toDetBP).nodes.length := by
        have hle := sinkDiff_length_le P.toDetBP u
        rw [hsd, List.length_cons] at hle
        rw [completeDetBP_length]
        exact slot0_lt hu (by omega)
      (completeDetBP P.toDetBP).evalFrom x idx hidx = b) := by
  constructor
  · intro u hu v lo hi hbr _hru b j hj
    let N := P.toDetBP.nodes.length
    let d := edgeDiff P.toDetBP u v (if b then hi else lo)
    suffices hsub : ∀ k j (hj : j < d.length), d.length - j = k →
        let idx := if b then slot1 N n u j else slot0 N n u j
        let w := if b then hi else lo
        have hidx : idx < (completeDetBP P.toDetBP).nodes.length := by
          have hle := edgeDiff_length_le P.toDetBP u v w
          rw [completeDetBP_length]
          cases b <;> [exact slot0_lt hu (lt_of_lt_of_le hj hle); exact slot1_lt hu (lt_of_lt_of_le hj hle)]
        have hw : w < (completeDetBP P.toDetBP).nodes.length := by
          rw [completeDetBP_length]
          have hch := P.toDetBP.children_lt u hu v lo hi hbr
          have hw_lt : w < N := by dsimp [w]; cases b <;> [exact hch.1; exact hch.2]
          exact lt_of_lt_of_le hw_lt (Nat.le_mul_of_pos_left N (by omega))
        (completeDetBP P.toDetBP).evalFrom x idx hidx = (completeDetBP P.toDetBP).evalFrom x w hw from
      hsub (d.length - j) j hj rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro j hj hk
        have hle := edgeDiff_length_le P.toDetBP u v (if b then hi else lo)
        have hj_n : j < n := lt_of_lt_of_le hj hle
        have hn : 0 < n := by omega
        have hch := P.toDetBP.children_lt u hu v lo hi hbr
        cases b
        · have hge : ¬ slot0 N n u j < N := by unfold slot0; omega
          have hdiv := slot0_div (N := N) (u := u) hn hj_n
          have hidx : slot0 N n u j < (completeDetBP P.toDetBP).nodes.length := by
            rw [completeDetBP_length]; exact slot0_lt hu hj_n
          have hnd : (completeDetBP P.toDetBP).nodes[slot0 N n u j]? = some (.branch (d[j])
              (if j + 1 < d.length then slot0 N n u (j + 1) else lo)
              (if j + 1 < d.length then slot0 N n u (j + 1) else lo)) := by
            rw [completeDetBP_getElem? P.toDetBP (slot0_lt hu hj_n)]
            congr 1
            unfold completeNodeAt
            dsimp only
            rw [diteF hge, hdiv.1, hdiv.2, diteT hu, iteT hj_n, hbr]
            dsimp only
            have hj' : j < (edgeDiff P.toDetBP u v lo).length := by
              simpa [d] using hj
            rw [diteT hj']
            rfl
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(completeDetBP P.toDetBP).evalFrom_branch? x hidx hnd]
          by_cases hj1 : j + 1 < d.length
          · have hrec := ih (d.length - (j + 1)) (by omega) (j + 1) hj1 rfl
            simp only [hj1, ↓reduceIte, Bool.false_eq_true] at hrec ⊢
            cases x (d[j]) <;> exact hrec
          · simp only [hj1, ↓reduceIte]
            cases x (d[j]) <;> rfl
        · have hge : ¬ slot1 N n u j < N := by unfold slot1; omega
          have hdiv := slot1_div (N := N) (u := u) hn hj_n
          have hn_not : ¬ n + j < n := by omega
          have hidx : slot1 N n u j < (completeDetBP P.toDetBP).nodes.length := by
            rw [completeDetBP_length]; exact slot1_lt hu hj_n
          have hnd : (completeDetBP P.toDetBP).nodes[slot1 N n u j]? = some (.branch (d[j])
              (if j + 1 < d.length then slot1 N n u (j + 1) else hi)
              (if j + 1 < d.length then slot1 N n u (j + 1) else hi)) := by
            rw [completeDetBP_getElem? P.toDetBP (slot1_lt hu hj_n)]
            congr 1
            unfold completeNodeAt
            dsimp only
            rw [diteF hge, hdiv.1, hdiv.2, diteT hu, iteF hn_not, Nat.add_sub_cancel_left, hbr]
            dsimp only
            have hj' : j < (edgeDiff P.toDetBP u v hi).length := by
              simpa [d] using hj
            rw [diteT hj']
            rfl
          dsimp only
          simp only [↓reduceIte]
          rw [(completeDetBP P.toDetBP).evalFrom_branch? x hidx hnd]
          by_cases hj1 : j + 1 < d.length
          · have hrec := ih (d.length - (j + 1)) (by omega) (j + 1) hj1 rfl
            simp only [hj1, ↓reduceIte] at hrec ⊢
            cases x (d[j]) <;> exact hrec
          · simp only [hj1, ↓reduceIte]
            cases x (d[j]) <;> rfl
  · intro u hu b hsk hru x₀ xs hsd j hj
    let N := P.toDetBP.nodes.length
    suffices hsub : ∀ k j (hj : j ≤ xs.length), xs.length - j = k →
        let idx := slot0 N n u j
        have hidx : idx < (completeDetBP P.toDetBP).nodes.length := by
          have hle := sinkDiff_length_le P.toDetBP u
          rw [hsd, List.length_cons] at hle
          rw [completeDetBP_length]
          exact slot0_lt hu (by omega)
        (completeDetBP P.toDetBP).evalFrom x idx hidx = b from
      hsub (xs.length - j) j hj rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro j hj hk
        have hle := sinkDiff_length_le P.toDetBP u
        rw [hsd, List.length_cons] at hle
        have hj_n : j < n := by omega
        have hn : 0 < n := by omega
        have hge : ¬ slot0 N n u j < N := by unfold slot0; omega
        have hdiv := slot0_div (N := N) (u := u) hn hj_n
        have hidx : slot0 N n u j < (completeDetBP P.toDetBP).nodes.length := by
          rw [completeDetBP_length]; exact slot0_lt hu hj_n
        by_cases hj_lt : j < xs.length
        · have hnd : (completeDetBP P.toDetBP).nodes[slot0 N n u j]? =
              some (.branch (xs[j]) (slot0 N n u (j + 1)) (slot0 N n u (j + 1))) := by
            rw [completeDetBP_getElem? P.toDetBP (slot0_lt hu hj_n)]
            congr 1
            unfold completeNodeAt
            dsimp only
            rw [diteF hge, hdiv.1, hdiv.2, diteT hu, iteT hj_n, hsk]
            dsimp only
            rw [hsd]; dsimp only; rw [diteT hj_lt]
          dsimp only
          rw [(completeDetBP P.toDetBP).evalFrom_branch? x hidx hnd]
          have hrec := ih (xs.length - (j + 1)) (by omega) (j + 1) hj_lt rfl
          cases x (xs[j]) <;> exact hrec
        · have hjeq : j = xs.length := by omega
          have hnd : (completeDetBP P.toDetBP).nodes[slot0 N n u j]? = some (.sink b) := by
            rw [completeDetBP_getElem? P.toDetBP (slot0_lt hu hj_n)]
            congr 1
            unfold completeNodeAt
            dsimp only
            rw [diteF hge, hdiv.1, hdiv.2, diteT hu, iteT hj_n, hsk]
            dsimp only
            rw [hsd]; dsimp only; rw [diteF hj_lt, iteT hjeq]
          exact (completeDetBP P.toDetBP).evalFrom_sink? x hidx hnd

private theorem completeDetBP_evalFrom_eq {n : Nat} (P : SyntacticROBP n) (x : Fin n → Bool)
    (u : Nat) (hu : u < P.toDetBP.nodes.length) (hru : Reachable P.toDetBP u) :
    have hu' : u < (completeDetBP P.toDetBP).nodes.length := by
      rw [completeDetBP_length]; exact lt_of_lt_of_le hu (Nat.le_mul_of_pos_left _ (by omega))
    (completeDetBP P.toDetBP).evalFrom x u hu' = P.toDetBP.evalFrom x u hu := by
  intro hu'
  have hch_eval := completeDetBP_eval_chain P x
  match hnd : P.toDetBP.nodes[u] with
  | .sink b =>
      rw [P.toDetBP.evalFrom_sink x hu hnd]
      cases hsd : sinkDiff P.toDetBP u with
      | nil =>
          have hnd' : (completeDetBP P.toDetBP).nodes[u]? = some (.sink b) := by
            rw [completeDetBP_getElem? P.toDetBP (by rw [completeDetBP_length] at hu'; exact hu')]
            congr 1; unfold completeNodeAt; rw [diteT hu, hnd, hsd]
          exact (completeDetBP P.toDetBP).evalFrom_sink? x hu' hnd'
      | cons x₀ xs =>
          have hlen := sinkDiff_length_le P.toDetBP u
          rw [hsd, List.length_cons] at hlen
          have hnd' : (completeDetBP P.toDetBP).nodes[u]? = some (.branch x₀ (slot0 P.toDetBP.nodes.length n u 0)
              (slot0 P.toDetBP.nodes.length n u 0)) := by
            rw [completeDetBP_getElem? P.toDetBP (by rw [completeDetBP_length] at hu'; exact hu')]
            congr 1; unfold completeNodeAt; rw [diteT hu, hnd, hsd]
          rw [(completeDetBP P.toDetBP).evalFrom_branch? x hu' hnd']
          have hs0 := hch_eval.2 u hu b hnd hru x₀ xs hsd 0 (Nat.zero_le _)
          cases x x₀ <;> exact hs0
  | .branch v lo hi =>
      have hch := P.toDetBP.children_lt u hu v lo hi hnd
      have hrk := P.toDetBP.rank_lt u hu v lo hi hnd
      have _hrm1 := P.toDetBP.rank_le_maxRank hch.1
      have _hrm2 := P.toDetBP.rank_le_maxRank hch.2
      have hnd' : (completeDetBP P.toDetBP).nodes[u]? = some (.branch v
          (if edgeDiff P.toDetBP u v lo = [] then lo else slot0 P.toDetBP.nodes.length n u 0)
          (if edgeDiff P.toDetBP u v hi = [] then hi else slot1 P.toDetBP.nodes.length n u 0)) := by
        rw [completeDetBP_getElem? P.toDetBP (by rw [completeDetBP_length] at hu'; exact hu')]
        congr 1; unfold completeNodeAt; rw [diteT hu, hnd]
      rw [P.toDetBP.evalFrom_branch x hu hnd, (completeDetBP P.toDetBP).evalFrom_branch? x hu' hnd']
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrlo : Reachable P.toDetBP lo := by
          rcases hru with ⟨p, hp⟩
          exact ⟨p ++ [(u, v, false)], hp.append ⟨rfl, hu, lo, hi, hnd, ⟨rfl, hch.1⟩⟩⟩
        have hih := completeDetBP_evalFrom_eq P x lo hch.1 hrlo
        by_cases he : edgeDiff P.toDetBP u v lo = []
        · simpa [he] using hih
        · have hpos : 0 < (edgeDiff P.toDetBP u v lo).length := List.length_pos_iff.mpr he
          have hc := hch_eval.1 u hu v lo hi hnd hru false 0 hpos
          simp only [he, ↓reduceIte, Bool.false_eq_true] at hc ⊢
          exact hc.trans hih
      · simp only [↓reduceIte]
        have hrhi : Reachable P.toDetBP hi := by
          rcases hru with ⟨p, hp⟩
          exact ⟨p ++ [(u, v, true)], hp.append ⟨rfl, hu, lo, hi, hnd, ⟨rfl, hch.2⟩⟩⟩
        have hih := completeDetBP_evalFrom_eq P x hi hch.2 hrhi
        by_cases he : edgeDiff P.toDetBP u v hi = []
        · simpa [he] using hih
        · have hpos : 0 < (edgeDiff P.toDetBP u v hi).length := List.length_pos_iff.mpr he
          have hc := hch_eval.1 u hu v lo hi hnd hru true 0 hpos
          simp only [he, ↓reduceIte] at hc ⊢
          exact hc.trans hih
termination_by P.toDetBP.maxRank - P.toDetBP.rank u
decreasing_by
  all_goals omega

end CompleteROBPCompiler

/-- **Constructive Complete-ROBP Compiler (`[SS-E4]`, `completeROBP_exists`):**
Given any `P : SyntacticROBP n` (including `n = 0`), constructs an equivalent complete
`SyntacticROBP n` `P'` of size at most `(2 * n + 1) * P.size`, satisfying:
1. `P'.toDetBP.IsComplete` (every walk from `start` to a sink has length `n`),
2. `∀ x, P'.eval x = P.eval x`,
3. for every node `v` reached from `start`, all walks `start ~> v` query the exact same set
   `X(v)` of cardinality equal to their common length. -/
theorem completeROBP_exists {n : Nat} (P : SyntacticROBP n) :
    ∃ P' : SyntacticROBP n,
      P'.size ≤ (2 * n + 1) * P.size ∧
      P'.toDetBP.IsComplete ∧
      (∀ x : Fin n → Bool, P'.eval x = P.eval x) ∧
      (∀ v p q, P'.toDetBP.Walk P'.toDetBP.start v p →
        P'.toDetBP.Walk P'.toDetBP.start v q →
        DetBP.walkVars p = DetBP.walkVars q ∧ p.length = q.length) := by
  let D := completeDetBP P.toDetBP
  have hro : D.IsReadOnce := fun v p hw => (complete_walk_invariant P hw).2.1
  let P' : SyntacticROBP n := ⟨D, hro⟩
  have hsize : P'.size ≤ (2 * n + 1) * P.size := by
    simp [P', D, SyntacticROBP.size, DetBP.size, completeDetBP, completeNodesList_length]
  have hcomp : D.IsComplete := by
    intro s p hw ⟨b, hsk⟩
    obtain ⟨hok, hnd, hvars⟩ := complete_walk_invariant P hw
    have hs_lt : s < D.nodes.length := hw.dst_lt
    rw [List.getElem?_eq_getElem hs_lt] at hsk
    injection hsk with hsk_eq
    have huniv := (complete_step_invariant P hs_lt hok).1 b hsk_eq
    rw [huniv] at hvars
    have hcard : (DetBP.walkVars p).card = n := by rw [hvars]; simp
    unfold DetBP.walkVars at hcard
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard
  have hev : ∀ x, P'.eval x = P.eval x := fun x =>
    completeDetBP_evalFrom_eq P x P.toDetBP.start P.toDetBP.start_lt (reachable_start P.toDetBP)
  have hvars_eq : ∀ v p q, D.Walk D.start v p → D.Walk D.start v q →
      DetBP.walkVars p = DetBP.walkVars q ∧ p.length = q.length :=
    fun v p q hp hq => DetBP.complete_readOnce_walkVars_eq hro hcomp hp hq
  exact ⟨P', hsize, hcomp, hev, hvars_eq⟩

/-! ## Section 3: Projections, Full-Degree & Full-Sensitive Properties -/

/-- A coordinate descriptor in a projection `φ : {0, 1}^d → {0, 1}^A` (Definition 1):
each output bit is either constant, a positive literal `y_j`, or a negative literal `¬y_j`. -/
inductive ProjCoord (d : Nat) where
  | const (b : Bool)
  | pos (j : Fin d)
  | neg (j : Fin d)
  deriving DecidableEq, Repr

/-- Evaluate a `ProjCoord d` on `y : Fin d → Bool`. -/
def ProjCoord.eval {d : Nat} (c : ProjCoord d) (y : Fin d → Bool) : Bool :=
  match c with
  | .const b => b
  | .pos j => y j
  | .neg j => !(y j)

/-- A projection `φ : {0, 1}^d → {0, 1}^A` of degree `d` (`Definition 1` of Savický–Sieling '01):
every `y_j` (`j : Fin d`) occurs positively or negatively in at least one `A`-coordinate. -/
structure Projection {n : Nat} (A : Finset (Fin n)) (d : Nat) where
  -- Coordinate specification for each variable in `A`.
  coord : A → ProjCoord d
  -- Every parameter `y_j` (`j : Fin d`) occurs at least once.
  uses_all : ∀ j : Fin d, ∃ i : A, coord i = .pos j ∨ coord i = .neg j

/-- Evaluate a `Projection A d` on `y : Fin d → Bool` to obtain an `A`-assignment. -/
def Projection.eval {n : Nat} {A : Finset (Fin n)} {d : Nat}
    (φ : Projection A d) (y : Fin d → Bool) : A → Bool :=
  fun i => (φ.coord i).eval y

/-- Covering projection predicate (`Definition 4` of Savický–Sieling '01): for every `i : Fin k`,
some variable `y_j` occurs ONLY in coordinates belonging to `X i`. -/
def Projection.IsCovering {n k d : Nat} {A : Finset (Fin n)}
    (φ : Projection A d) (X : Fin k → Finset (Fin n)) : Prop :=
  ∀ i : Fin k, ∃ j : Fin d, ∀ a : A, (φ.coord a = .pos j ∨ φ.coord a = .neg j) → a.1 ∈ X i

/-- Combine partial assignment `a : A → Bool` with complementary assignment `b : (X \ A) → Bool`. -/
def substAssign {n : Nat} {A : Finset (Fin n)} [DecidablePred (· ∈ A)]
    (a : A → Bool) (b : {i : Fin n // i ∉ A} → Bool) : Fin n → Bool :=
  fun i => if hi : i ∈ A then a ⟨i, hi⟩ else b ⟨i, hi⟩

/-- Multilinear `𝔽_2`-polynomial on `d` Boolean variables, represented by its coefficient table
`Finset (Fin d) → ZMod 2`. -/
def MultilinearF2Poly (d : Nat) : Type := Finset (Fin d) → ZMod 2

/-- Evaluate a multilinear `𝔽_2`-polynomial on `y : Fin d → Bool`. -/
def MultilinearF2Poly.eval {d : Nat} (P : MultilinearF2Poly d) (y : Fin d → Bool) : ZMod 2 :=
  ∑ S : Finset (Fin d), P S * ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0)

/-- Predicate stating that `P` has total degree at most `m` (`P S = 0` for all `S.card > m`). -/
def MultilinearF2Poly.HasDegreeAtMost {d : Nat} (P : MultilinearF2Poly d) (m : Nat) : Prop :=
  ∀ S : Finset (Fin d), m < S.card → P S = 0

/-- Boolean function `g : (Fin d → Bool) → Bool` has full `𝔽_2`-degree `d` (equivalently, no
`𝔽_2`-polynomial of degree `< d` represents `g`). -/
def IsFullDegreeBoolFn {d : Nat} (g : (Fin d → Bool) → Bool) : Prop :=
  (∑ y : Fin d → Bool, if g y then (1 : ZMod 2) else 0) = 1

private theorem sum_bool_prod_eq_zero_of_ne_univ {d : Nat} {S : Finset (Fin d)}
    (hS : S ≠ Finset.univ) :
    (∑ y : Fin d → Bool, ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0)) = 0 := by
  have hex : ∃ j₀ : Fin d, j₀ ∉ S := by
    by_contra hnone
    apply hS
    ext j
    simp only [Finset.mem_univ, iff_true]
    by_contra hnj
    exact hnone ⟨j, hnj⟩
  rcases hex with ⟨j₀, hj₀⟩
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun y j => if j = j₀ then !(y j₀) else y j
  have hflip_inv : ∀ y, flip (flip y) = y := by
    intro y; funext j; by_cases hj : j = j₀ <;> simp [flip, hj]
  have hprod_eq : ∀ y : Fin d → Bool,
      (∏ j ∈ S, (if (flip y) j then (1 : ZMod 2) else 0)) =
        ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0) := by
    intro y
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ j₀ := fun he => hj₀ (he ▸ hj)
    simp [flip, hne]
  let f : (Fin d → Bool) → ZMod 2 := fun y => ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0)
  have hpart : (∑ y : Fin d → Bool, f y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = true), f y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin d → Bool => y j₀ = false)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp [Bool.not_eq_false]
  have hmatch : (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = true), f y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) := by
    refine Finset.sum_bij (fun y _ => flip y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [flip, hy]
    · intro y₁ _ y₂ _ heq
      rw [← hflip_inv y₁, ← hflip_inv y₂, heq]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨flip y, by simp [flip, hy], hflip_inv y⟩
    · intro y _
      exact (hprod_eq y).symm
  rw [hpart, hmatch]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  calc (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) +
        (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y)
      = (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) * (1 + 1) := by ring
    _ = 0 := by rw [h2, mul_zero]

/-- Any Boolean function `g` represented by a `MultilinearF2Poly d` of degree `< d` (`1 ≤ d`)
cannot satisfy `IsFullDegreeBoolFn g`. -/
theorem not_isFullDegreeBoolFn_of_deg_lt {d : Nat} (hd : 1 ≤ d) {g : (Fin d → Bool) → Bool}
    (P : MultilinearF2Poly d) (hdeg : P.HasDegreeAtMost (d - 1))
    (hrep : ∀ y : Fin d → Bool, (if g y then (1 : ZMod 2) else 0) = P.eval y) :
    ¬ IsFullDegreeBoolFn g := by
  intro hfull
  unfold IsFullDegreeBoolFn at hfull
  have hsum : (∑ y : Fin d → Bool, P.eval y) = 1 := by
    simpa only [← hrep] using hfull
  unfold MultilinearF2Poly.eval at hsum
  rw [Finset.sum_comm] at hsum
  have hzero : (∑ S : Finset (Fin d),
      ∑ y : Fin d → Bool, P S * ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [← Finset.mul_sum]
    by_cases hSu : S = Finset.univ
    · subst hSu
      have hlt : d - 1 < (Finset.univ : Finset (Fin d)).card := by simp; omega
      rw [hdeg Finset.univ hlt, zero_mul]
    · rw [sum_bool_prod_eq_zero_of_ne_univ hSu, mul_zero]
  rw [hzero] at hsum
  exact absurd hsum (by decide)

/-- Every function `g : (Fin d → Bool) → Bool` omitting variable `j₀` fails `IsFullDegreeBoolFn g`. -/
theorem not_isFullDegreeBoolFn_of_indep {d : Nat} {g : (Fin d → Bool) → Bool} (j₀ : Fin d)
    (hindep : ∀ y : Fin d → Bool, g (Function.update y j₀ (!(y j₀))) = g y) :
    ¬ IsFullDegreeBoolFn g := by
  intro hfull
  unfold IsFullDegreeBoolFn at hfull
  let f : (Fin d → Bool) → ZMod 2 := fun y => if g y then (1 : ZMod 2) else 0
  have hpart : (∑ y : Fin d → Bool, f y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = true), f y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin d → Bool => y j₀ = false)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp [Bool.not_eq_false]
  have hflip_inv : ∀ y : Fin d → Bool,
      Function.update (Function.update y j₀ (!(y j₀))) j₀ (!(Function.update y j₀ (!(y j₀)) j₀)) = y := by
    intro y
    funext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [Function.update, hj]
  have hmatch : (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = true), f y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) := by
    refine Finset.sum_bij (fun y _ => Function.update y j₀ (!(y j₀))) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [hy]
    · intro y₁ _ y₂ _ heq
      rw [← hflip_inv y₁, ← hflip_inv y₂, heq]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨Function.update y j₀ (!(y j₀)), by simp [hy], hflip_inv y⟩
    · intro y _
      simp [f, hindep y]
  rw [hpart, hmatch] at hfull
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have hsum0 : (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) = 0 := by
    calc _ = (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) * (1 + 1) := by ring
      _ = 0 := by rw [h2, mul_zero]
  rw [hsum0] at hfull
  exact absurd hfull (by decide)

/-- `(m, k)`-full-degree property (`Definition 2` of Savický–Sieling '01): for every `A` with
`|A| ≤ m` and every degree-`d` projection `φ` (`1 ≤ d ≤ k`), there exists `b` on `X \ A` such that
`y ↦ f(φ(y), b)` has full `𝔽_2`-degree `d`. -/
def IsFullDegreeFun {n : Nat} (m k : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (A : Finset (Fin n)), A.card ≤ m → ∀ (d : Nat), 1 ≤ d → d ≤ k →
    ∀ (φ : Projection A d), ∃ b : {i : Fin n // i ∉ A} → Bool,
      IsFullDegreeBoolFn (fun y => f (substAssign (φ.eval y) b))

/-- An implicant of `g : (Fin d → Bool) → Bool`: a subset `S` of coordinates and fixed values
`vals` on `S` such that every extension `y` matching `vals` on `S` satisfies `g y = true`. -/
def IsImplicant {d : Nat} (g : (Fin d → Bool) → Bool) (S : Finset (Fin d))
    (vals : Fin d → Bool) : Prop :=
  ∀ y : Fin d → Bool, (∀ j ∈ S, y j = vals j) → g y = true

/-- Full-sensitive Boolean function on `d` variables (`Definition 8` of Savický–Sieling '01):
there exists `c` with `g c = true` such that every implicant covering `c` has length `≥ d`. -/
def IsFullSensitiveBoolFn {d : Nat} (g : (Fin d → Bool) → Bool) : Prop :=
  ∃ c : Fin d → Bool, g c = true ∧
    ∀ S : Finset (Fin d), IsImplicant g S c → S = Finset.univ

/-- Equivalence between `IsFullSensitiveBoolFn g` and the 1-flip condition (`g c = true` and
every single-coordinate flip `c'` satisfies `g c' = false`). -/
theorem isFullSensitiveBoolFn_iff_flip {d : Nat} (g : (Fin d → Bool) → Bool) :
    IsFullSensitiveBoolFn g ↔
      ∃ c : Fin d → Bool, g c = true ∧ ∀ j : Fin d, g (Function.update c j (!(c j))) = false := by
  constructor
  · rintro ⟨c, hc, himp⟩
    refine ⟨c, hc, fun j => ?_⟩
    by_contra htrue
    have htr : g (Function.update c j (!(c j))) = true := by
      cases hval : g (Function.update c j (!(c j))) <;> simp_all
    have hi : IsImplicant g (Finset.univ.erase j) c := by
      intro y hy
      by_cases hyj : y j = c j
      · have heq : y = c := by
          funext i
          by_cases hij : i = j
          · subst hij; exact hyj
          · exact hy i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        simpa [heq] using hc
      · have heq : y = Function.update c j (!(c j)) := by
          funext i
          by_cases hij : i = j
          · subst hij
            cases hc0 : c i <;> cases hy0 : y i <;> simp_all
          · simpa [Function.update, hij] using hy i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        simpa [heq] using htr
    have huniv := himp (Finset.univ.erase j) hi
    have hj_mem : j ∈ Finset.univ.erase j := by rw [huniv]; exact Finset.mem_univ j
    exact (Finset.mem_erase.mp hj_mem).1 rfl
  · rintro ⟨c, hc, hflip⟩
    refine ⟨c, hc, fun S himp => ?_⟩
    by_contra hne
    have hex : ∃ j : Fin d, j ∉ S := by
      by_contra hnone
      apply hne
      ext j
      simp only [Finset.mem_univ, iff_true]
      by_contra hnj
      exact hnone ⟨j, hnj⟩
    rcases hex with ⟨j, hj⟩
    have hgt : g (Function.update c j (!(c j))) = true :=
      himp (Function.update c j (!(c j))) fun i hi => by
        have hij : i ≠ j := fun he => hj (he ▸ hi)
        simp [Function.update, hij]
    have hgf := hflip j
    rw [hgt] at hgf
    cases hgf

/-- `(m, k)`-full-sensitive property (`Definition 8` of Savický–Sieling '01). -/
def IsFullSensitiveFun {n : Nat} (m k : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (A : Finset (Fin n)), A.card ≤ m → ∀ (d : Nat), 1 ≤ d → d ≤ k →
    ∀ (φ : Projection A d), ∃ b : {i : Fin n // i ∉ A} → Bool,
      IsFullSensitiveBoolFn (fun y => f (substAssign (φ.eval y) b))

/-! ## Section 4: Rectangular Sets & Exact `ℕ`/`ℚ` Cauchy–Schwarz (`[SS-E2]`, `Lemma 7`) -/

/-- Exact `ℕ` Cauchy–Schwarz pair-count inequality (`[SS-E2]`):
`N * ∑ l_i (l_i - 1) + N * ∑ l_i ≥ (∑ l_i)^2` (with zero real numbers or convexity). -/
theorem nat_cauchy_schwarz_pair_sum {Ω : Type*} [Fintype Ω] (l : Ω → Nat) :
    (∑ ω : Ω, l ω) ^ 2 ≤
      Fintype.card Ω * (∑ ω : Ω, l ω * (l ω - 1)) + Fintype.card Ω * (∑ ω : Ω, l ω) := by
  have hsq : ∀ ω : Ω, l ω * (l ω - 1) + l ω = (l ω) ^ 2 := by
    intro ω
    cases h : l ω with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  have hsum_sq : (∑ ω : Ω, l ω * (l ω - 1)) + (∑ ω : Ω, l ω) = ∑ ω : Ω, (l ω) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => hsq ω
  rw [← Nat.mul_add, hsum_sq]
  have hnonneg : (0 : Int) ≤ ∑ ω₁ : Ω, ∑ ω₂ : Ω, ((l ω₁ : Int) - (l ω₂ : Int)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ ω₁ : Ω, ∑ ω₂ : Ω, ((l ω₁ : Int) - (l ω₂ : Int)) ^ 2) =
      2 * ((Fintype.card Ω : Int) * ∑ ω : Ω, (l ω : Int) ^ 2 - (∑ ω : Ω, (l ω : Int)) ^ 2) := by
    have h1 : ∀ ω₁ : Ω, (∑ ω₂ : Ω, ((l ω₁ : Int) - (l ω₂ : Int)) ^ 2) =
        (Fintype.card Ω : Int) * (l ω₁ : Int) ^ 2 -
          2 * (l ω₁ : Int) * (∑ ω₂ : Ω, (l ω₂ : Int)) +
          ∑ ω₂ : Ω, (l ω₂ : Int) ^ 2 := by
      intro ω₁
      have heq : ∀ ω₂ : Ω, ((l ω₁ : Int) - (l ω₂ : Int)) ^ 2 =
          (l ω₁ : Int) ^ 2 - 2 * (l ω₁ : Int) * (l ω₂ : Int) + (l ω₂ : Int) ^ 2 := fun ω₂ => by ring
      simp only [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp] at hnonneg
  have hz : (∑ ω : Ω, (l ω : Int)) ^ 2 ≤ (Fintype.card Ω : Int) * ∑ ω : Ω, (l ω : Int) ^ 2 := by
    linarith
  exact_mod_cast hz

/-- Unordered 2-element subsets of a finite type `α` (`α^{(2)}`). -/
abbrev SymPair (α : Type*) [Fintype α] [DecidableEq α] : Type _ :=
  { p : Finset α // p.card = 2 }

/-- Cardinality of `SymPair α` equals `(Fintype.card α).choose 2`. -/
theorem card_symPair (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (SymPair α) = (Fintype.card α).choose 2 := by
  have heq : Fintype.card (SymPair α) =
      (Finset.powersetCard 2 (Finset.univ : Finset α)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp
  rw [heq, Finset.card_powersetCard, Finset.card_univ]

/-- Successor rectangular-set operator (`T_{s+1}` from `T_s`): pairs `(ω, {u, v})` such that
both `(ω, u)` and `(ω, v)` belong to `S`. -/
noncomputable def rectSucc {Ω α : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype α] [DecidableEq α]
    (S : Finset (Ω × α)) : Finset (Ω × SymPair α) :=
  Finset.univ.filter fun q => ∀ x ∈ q.2.1, (q.1, x) ∈ S

/-- Rational density `|S| / |U|` of a Finset `S : Finset U`. -/
noncomputable def finsetDensity {U : Type*} [Fintype U] (S : Finset U) : ℚ :=
  (S.card : ℚ) / (Fintype.card U : ℚ)

private theorem sum_choose2_eq {Ω : Type*} [Fintype Ω] (l : Ω → Nat) :
    2 * ∑ ω : Ω, (l ω).choose 2 = ∑ ω : Ω, l ω * (l ω - 1) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Nat.choose_two_right]
  have heven : 2 ∣ l ω * (l ω - 1) := by
    cases h : l ω with
    | zero => simp
    | succ m =>
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨k * (2 * k + 1), ?_⟩
          have hm : m = 2 * k := by omega
          subst hm; simp; ring
        · refine ⟨(k + 1) * (2 * k + 1), ?_⟩
          have hm : m = 2 * k + 1 := by omega
          subst hm; simp; ring
  exact Nat.mul_div_cancel' heven

private theorem card_rectSucc_eq {Ω α : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] (S : Finset (Ω × α)) :
    (rectSucc S).card = ∑ ω : Ω, (S.filter (fun p => p.1 = ω)).card.choose 2 := by
  let fib (ω : Ω) : Finset α := (S.filter (fun p => p.1 = ω)).image Prod.snd
  have hfib_card : ∀ ω : Ω, (fib ω).card = (S.filter (fun p => p.1 = ω)).card := by
    intro ω
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hsnd
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (h1.trans h2.symm) hsnd
  have hpart : (rectSucc S).card =
      (Finset.univ.sigma fun ω : Ω => Finset.powersetCard 2 (fib ω)).card := by
    refine Finset.card_bij (fun q _ => ⟨q.1, q.2.1⟩) ?_ ?_ ?_
    · intro q hq
      simp only [rectSucc, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, true_and]
      refine ⟨fun x hx => ?_, q.2.2⟩
      simp only [fib, Finset.mem_image, Finset.mem_filter, Prod.exists]
      exact ⟨q.1, x, ⟨hq x hx, rfl⟩, rfl⟩
    · intro q₁ _ q₂ _ heq
      have h1 : q₁.1 = q₂.1 := congrArg Sigma.fst heq
      rcases q₁ with ⟨ω₁, ⟨p₁, hp₁⟩⟩
      rcases q₂ with ⟨ω₂, ⟨p₂, hp₂⟩⟩
      simp only at h1 heq
      subst h1
      have h2 : p₁ = p₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
      subst h2
      rfl
    · intro ⟨ω, p⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, true_and] at hp
      refine ⟨(ω, ⟨p, hp.2⟩), ?_, rfl⟩
      simp only [rectSucc, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      have hmem := hp.1 hx
      simp only [fib, Finset.mem_image, Finset.mem_filter, Prod.exists] at hmem
      rcases hmem with ⟨ω', y, ⟨hy, hω'⟩, hyx⟩
      subst hω' hyx
      exact hy
  rw [hpart, Finset.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.card_powersetCard, hfib_card ω]

/-- **Lemma 7 (`density_rect_succ_ge`, `[SS-E2]`):**
Pure `ℕ`/`ℚ` Cauchy–Schwarz rectangular density bound (zero real convexity):
if `2 ≤ Fintype.card α` and `1 ≤ finsetDensity S * Fintype.card α`, then
`(finsetDensity S)^2 * (1 - 1 / (finsetDensity S * Fintype.card α)) ≤ finsetDensity (rectSucc S)`. -/
theorem density_rect_succ_ge {Ω α : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype α] [DecidableEq α]
    (hΩ : 0 < Fintype.card Ω) (hα : 2 ≤ Fintype.card α) (S : Finset (Ω × α))
    (hprod : 1 ≤ finsetDensity S * (Fintype.card α : ℚ)) :
    (finsetDensity S) ^ 2 * (1 - 1 / (finsetDensity S * (Fintype.card α : ℚ))) ≤
      finsetDensity (rectSucc S) := by
  let N : Nat := Fintype.card Ω
  let a : Nat := Fintype.card α
  let l : Ω → Nat := fun ω => (S.filter (fun p => p.1 = ω)).card
  have hsum_l : ∑ ω : Ω, l ω = S.card := by
    have hpart : S = Finset.univ.biUnion (fun ω : Ω => S.filter (fun p => p.1 = ω)) := by
      ext p; simp
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro ω₁ _ ω₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne (((Finset.mem_filter.mp hp1).2).symm.trans (Finset.mem_filter.mp hp2).2)
  have hcs := nat_cauchy_schwarz_pair_sum l
  rw [hsum_l, ← sum_choose2_eq l, ← card_rectSucc_eq S] at hcs
  have hcs_q : (S.card : ℚ) ^ 2 - (N : ℚ) * (S.card : ℚ) ≤
      2 * (N : ℚ) * ((rectSucc S).card : ℚ) := by
    have hnat : (S.card : ℚ) ^ 2 ≤
        (N : ℚ) * (2 * ((rectSucc S).card : ℚ)) + (N : ℚ) * (S.card : ℚ) := by
      exact_mod_cast hcs
    linarith
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have ha1_pos : (0 : ℚ) < (a : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hα
    linarith
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hΩ
  have hcard_rect : (Fintype.card (Ω × SymPair α) : ℚ) =
      (N : ℚ) * ((a : ℚ) * ((a : ℚ) - 1) / 2) := by
    rw [Fintype.card_prod, card_symPair]
    dsimp only [N, a]
    rw [Nat.cast_mul, Nat.choose_two_right]
    have heven : 2 ∣ Fintype.card α * (Fintype.card α - 1) := by
      rcases Nat.even_or_odd (Fintype.card α) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (Fintype.card α - 1), by rw [hk]; ring⟩
      · exact ⟨Fintype.card α * k, by rw [hk, Nat.add_sub_cancel]; ring⟩
    have hdiv : ((Fintype.card α * (Fintype.card α - 1) / 2 : Nat) : ℚ) =
        (Fintype.card α : ℚ) * ((Fintype.card α : ℚ) - 1) / 2 := by
      have hm : (Fintype.card α * (Fintype.card α - 1) / 2) * 2 =
          Fintype.card α * (Fintype.card α - 1) := Nat.div_mul_cancel heven
      have hm_q : ((Fintype.card α * (Fintype.card α - 1) / 2 : Nat) : ℚ) * 2 =
          (Fintype.card α : ℚ) * ((Fintype.card α : ℚ) - 1) := by
        have h1 : (1 : Nat) ≤ Fintype.card α := by omega
        have hm' : ((Fintype.card α * (Fintype.card α - 1) / 2 : Nat) : ℚ) * 2 =
            ((Fintype.card α * (Fintype.card α - 1) : Nat) : ℚ) := by
          exact_mod_cast hm
        rw [hm', Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
      linarith
    rw [hdiv]
  have hcard_prod : (Fintype.card (Ω × α) : ℚ) = (N : ℚ) * (a : ℚ) := by
    rw [Fintype.card_prod]; push_cast; rfl
  let ε : ℚ := finsetDensity S
  have hε_def : (S.card : ℚ) = ε * ((N : ℚ) * (a : ℚ)) := by
    dsimp [ε, finsetDensity]
    rw [hcard_prod]
    field_simp
  have hε_pos : 0 < ε := by
    by_contra hle
    have hle' : ε ≤ 0 := not_lt.mp hle
    have hmul : ε * (a : ℚ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' ha_pos.le
    linarith
  have hrect_lb : ε * (ε * (a : ℚ) - 1) / ((a : ℚ) - 1) ≤ finsetDensity (rectSucc S) := by
    unfold finsetDensity
    rw [hcard_rect]
    have hden : 0 < (N : ℚ) * ((a : ℚ) * ((a : ℚ) - 1) / 2) :=
      mul_pos hN_pos (div_pos (mul_pos ha_pos ha1_pos) (by decide))
    rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ ha1_pos]
    rw [hε_def] at hcs_q
    nlinarith [hN_pos, ha_pos, ha1_pos]
  have hmono : ε ^ 2 * (1 - 1 / (ε * (a : ℚ))) ≤ ε * (ε * (a : ℚ) - 1) / ((a : ℚ) - 1) := by
    have heqa : ε ^ 2 * (1 - 1 / (ε * (a : ℚ))) = ε * (ε * (a : ℚ) - 1) / (a : ℚ) := by
      field_simp
    rw [heqa, div_le_div_iff₀ ha_pos ha1_pos]
    have hnum_nn : 0 ≤ ε * (ε * (a : ℚ) - 1) := mul_nonneg hε_pos.le (by linarith)
    nlinarith
  exact le_trans hmono hrect_lb

/-- Corollary of `density_rect_succ_ge`: when `2 ≤ Fintype.card α` and
`2 ≤ finsetDensity S * Fintype.card α`, `finsetDensity (rectSucc S) ≥ (finsetDensity S)^2 / 2`. -/
theorem density_rect_succ_ge_half_sq {Ω α : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] (hΩ : 0 < Fintype.card Ω) (hα : 2 ≤ Fintype.card α)
    (S : Finset (Ω × α)) (hprod : 2 ≤ finsetDensity S * (Fintype.card α : ℚ)) :
    (finsetDensity S) ^ 2 / 2 ≤ finsetDensity (rectSucc S) := by
  have h1 : 1 ≤ finsetDensity S * (Fintype.card α : ℚ) := by linarith
  have hge := density_rect_succ_ge hΩ hα S h1
  have hinv : 1 / (finsetDensity S * (Fintype.card α : ℚ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by decide : (0 : ℚ) < 2)]
    linarith
  have hhalf : (finsetDensity S) ^ 2 / 2 ≤
      (finsetDensity S) ^ 2 * (1 - 1 / (finsetDensity S * (Fintype.card α : ℚ))) := by
    have hsq : 0 ≤ (finsetDensity S) ^ 2 := sq_nonneg _
    nlinarith
  exact le_trans hhalf hge

/-- Product of partial assignments along a list of variable blocks. -/
def AssignTuple {n : Nat} : List (Finset (Fin n)) → Type
  | [] => PUnit
  | S :: rest => (S → Bool) × AssignTuple rest

/-- Product of distinct pairs of partial assignments along a list of variable blocks. -/
def PairTuple {n : Nat} : List (Finset (Fin n)) → Type
  | [] => PUnit
  | S :: rest => SymPair (S → Bool) × PairTuple rest

instance instFintypeAssignTuple {n : Nat} : ∀ L : List (Finset (Fin n)), Fintype (AssignTuple L)
  | [] => inferInstanceAs (Fintype PUnit)
  | S :: rest =>
      letI := instFintypeAssignTuple rest
      inferInstanceAs (Fintype ((S → Bool) × AssignTuple rest))

instance instDecidableEqAssignTuple {n : Nat} :
    ∀ L : List (Finset (Fin n)), DecidableEq (AssignTuple L)
  | [] => inferInstanceAs (DecidableEq PUnit)
  | S :: rest =>
      letI := instDecidableEqAssignTuple rest
      inferInstanceAs (DecidableEq ((S → Bool) × AssignTuple rest))

instance instFintypePairTuple {n : Nat} : ∀ L : List (Finset (Fin n)), Fintype (PairTuple L)
  | [] => inferInstanceAs (Fintype PUnit)
  | S :: rest =>
      letI := instFintypePairTuple rest
      inferInstanceAs (Fintype (SymPair (S → Bool) × PairTuple rest))

instance instDecidableEqPairTuple {n : Nat} :
    ∀ L : List (Finset (Fin n)), DecidableEq (PairTuple L)
  | [] => inferInstanceAs (DecidableEq PUnit)
  | S :: rest =>
      letI := instDecidableEqPairTuple rest
      inferInstanceAs (DecidableEq (SymPair (S → Bool) × PairTuple rest))

/-- `AssignTuple L` is always nonempty (`Fintype.card > 0`). -/
theorem card_assignTuple_pos {n : Nat} (L : List (Finset (Fin n))) :
    0 < Fintype.card (AssignTuple L) := by
  induction L with
  | nil => exact Fintype.card_pos_iff.mpr ⟨PUnit.unit⟩
  | cons S rest ih =>
      have hcard : Fintype.card (AssignTuple (S :: rest)) =
          Fintype.card (S → Bool) * Fintype.card (AssignTuple rest) := by
        have hc := @Fintype.card_congr (AssignTuple (S :: rest)) ((S → Bool) × AssignTuple rest)
          (instFintypeAssignTuple (S :: rest))
          (@instFintypeProd (S → Bool) (AssignTuple rest) inferInstance (instFintypeAssignTuple rest))
          ⟨id, id, fun _ => rfl, fun _ => rfl⟩
        rw [hc]
        exact @Fintype.card_prod (S → Bool) (AssignTuple rest) inferInstance (instFintypeAssignTuple rest)
      rw [hcard]
      exact Nat.mul_pos Fintype.card_pos ih

/-- `PairTuple L` is nonempty whenever every block `S ∈ L` is nonempty. -/
theorem card_pairTuple_pos {n : Nat} (L : List (Finset (Fin n)))
    (hne : ∀ S ∈ L, S.Nonempty) : 0 < Fintype.card (PairTuple L) := by
  induction L with
  | nil => exact Fintype.card_pos_iff.mpr ⟨PUnit.unit⟩
  | cons S rest ih =>
      have hcard : Fintype.card (PairTuple (S :: rest)) =
          (Fintype.card (S → Bool)).choose 2 * Fintype.card (PairTuple rest) := by
        have hc := @Fintype.card_congr (PairTuple (S :: rest)) (SymPair (S → Bool) × PairTuple rest)
          (instFintypePairTuple (S :: rest))
          (@instFintypeProd (SymPair (S → Bool)) (PairTuple rest) inferInstance (instFintypePairTuple rest))
          ⟨id, id, fun _ => rfl, fun _ => rfl⟩
        rw [hc, @Fintype.card_prod (SymPair (S → Bool)) (PairTuple rest) inferInstance
          (instFintypePairTuple rest), card_symPair]
      rw [hcard]
      have hS : 2 ≤ Fintype.card (S → Bool) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos (hne S List.mem_cons_self)
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by decide) hpos
      have hch : 0 < (Fintype.card (S → Bool)).choose 2 := by
        rw [Nat.choose_two_right]
        have hmul : 2 ≤ Fintype.card (S → Bool) * (Fintype.card (S → Bool) - 1) := by
          calc 2 = 2 * 1 := by decide
            _ ≤ Fintype.card (S → Bool) * (Fintype.card (S → Bool) - 1) :=
                Nat.mul_le_mul hS (Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide) hS))
        exact Nat.div_pos hmul (by decide)
      exact Nat.mul_pos hch (ih fun T hT => hne T (List.mem_cons_of_mem _ hT))

/-- Rectangular-set tuple at stage `(pre, post)` over remainder `rem`. -/
abbrev RectTuple {n : Nat} (pre post : List (Finset (Fin n))) (rem : Finset (Fin n)) : Type :=
  PairTuple pre × AssignTuple post × (rem → Bool)

section RectEval

open Classical

/-- Override a base assignment `f : A → Bool` on coordinates belonging to `S`. -/
noncomputable def overrideOn {n : Nat} {A : Finset (Fin n)} (S : Finset (Fin n))
    (u : S → Bool) (f : A → Bool) : A → Bool :=
  fun x => if hx : x.1 ∈ S then u ⟨x.1, hx⟩ else f x

private theorem overrideOn_comm {n : Nat} {A : Finset (Fin n)} {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) (u : S → Bool) (v : T → Bool) (f : A → Bool) :
    overrideOn S u (overrideOn T v f) = overrideOn T v (overrideOn S u f) := by
  funext x
  unfold overrideOn
  by_cases hS : x.1 ∈ S <;> by_cases hT : x.1 ∈ T
  · exact False.elim (Finset.disjoint_left.mp hdisj hS hT)
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

/-- Evaluate a list of single-block assignments into `A → Bool`. -/
noncomputable def assignListEval {n : Nat} {A : Finset (Fin n)} :
    ∀ L : List (Finset (Fin n)), AssignTuple L → (A → Bool) → (A → Bool)
  | [], _, f => f
  | S :: rest, (u, a), f => overrideOn S u (assignListEval rest a f)

/-- Evaluate a list of unordered-pair blocks into a `Finset (A → Bool)`. -/
noncomputable def pairListEvalSet {n : Nat} {A : Finset (Fin n)} :
    ∀ L : List (Finset (Fin n)), PairTuple L → (A → Bool) → Finset (A → Bool)
  | [], _, f => {f}
  | S :: rest, (sp, p), f =>
      sp.1.biUnion fun u => (pairListEvalSet rest p f).image (overrideOn S u)

private theorem pairListEvalSet_override_comm {n : Nat} {A : Finset (Fin n)}
    (L : List (Finset (Fin n))) (S : Finset (Fin n)) (hdisj : ∀ T ∈ L, Disjoint S T)
    (p : PairTuple L) (u : S → Bool) (f : A → Bool) :
    (pairListEvalSet L p f).image (overrideOn S u) = pairListEvalSet L p (overrideOn S u f) := by
  induction L generalizing f with
  | nil => simp [pairListEvalSet]
  | cons T rest ih =>
      rcases p with ⟨sp, p'⟩
      simp only [pairListEvalSet]
      have himg : ((sp.1).biUnion fun v => (pairListEvalSet rest p' f).image (overrideOn T v)).image
          (overrideOn S u) =
          (sp.1).biUnion fun v =>
            ((pairListEvalSet rest p' f).image (overrideOn T v)).image (overrideOn S u) := by
        ext y; simp
      rw [himg]
      refine Finset.biUnion_congr rfl fun v _ => ?_
      conv_lhs => rw [Finset.image_image]
      have hcomm : overrideOn (A := A) S u ∘ overrideOn (A := A) T v =
          overrideOn (A := A) T v ∘ overrideOn (A := A) S u := by
        funext g
        exact overrideOn_comm (hdisj T List.mem_cons_self) u v g
      rw [hcomm, ← Finset.image_image, ih (fun T' hT' => hdisj T' (List.mem_cons_of_mem _ hT'))]

/-- Concrete set of `A → Bool` assignments spanned by a `RectTuple pre post rem`. -/
noncomputable def RectTuple.toFinset {n : Nat} {A : Finset (Fin n)}
    (pre post : List (Finset (Fin n))) (rem : Finset (Fin n))
    (r : RectTuple pre post rem) : Finset (A → Bool) :=
  pairListEvalSet pre r.1 (assignListEval post r.2.1 (overrideOn rem r.2.2 (fun _ => false)))

private def rectPreStep {n : Nat} (pre : List (Finset (Fin n))) (S : Finset (Fin n))
    (post : List (Finset (Fin n))) (rem : Finset (Fin n)) :
    RectTuple pre (S :: post) rem ≃ (PairTuple pre × AssignTuple post × (rem → Bool)) × (S → Bool) where
  toFun r := ((r.1, r.2.1.2, r.2.2), r.2.1.1)
  invFun x := (x.1.1, (x.2, x.1.2.1), x.1.2.2)
  left_inv r := by rcases r with ⟨p, ⟨u, a⟩, rm⟩; rfl
  right_inv x := by rcases x with ⟨⟨p, a, rm⟩, u⟩; rfl

private def rectPostStep {n : Nat} (pre : List (Finset (Fin n))) (S : Finset (Fin n))
    (post : List (Finset (Fin n))) (rem : Finset (Fin n)) :
    RectTuple (S :: pre) post rem ≃
      (PairTuple pre × AssignTuple post × (rem → Bool)) × SymPair (S → Bool) where
  toFun r := ((r.1.2, r.2.1, r.2.2), r.1.1)
  invFun x := ((x.2, x.1.1), x.1.2.1, x.1.2.2)
  left_inv r := by rcases r with ⟨⟨sp, p⟩, a, rm⟩; rfl
  right_inv x := by rcases x with ⟨⟨p, a, rm⟩, sp⟩; rfl

private theorem rect_toFinset_step {n : Nat} {A : Finset (Fin n)}
    (pre : List (Finset (Fin n))) (S : Finset (Fin n)) (post : List (Finset (Fin n)))
    (rem : Finset (Fin n)) (hdisj : ∀ T ∈ pre, Disjoint S T)
    (r : RectTuple (S :: pre) post rem) :
    ∀ g ∈ RectTuple.toFinset (A := A) (S :: pre) post rem r,
      ∃ u ∈ r.1.1.1, g ∈ RectTuple.toFinset (A := A) pre (S :: post) rem (r.1.2, (u, r.2.1), r.2.2) := by
  intro g hg
  rcases r with ⟨⟨sp, p⟩, a, rm⟩
  simp only [RectTuple.toFinset, pairListEvalSet, Finset.mem_biUnion] at hg ⊢
  rcases hg with ⟨u, hu, hgu⟩
  rw [pairListEvalSet_override_comm pre S hdisj] at hgu
  exact ⟨u, hu, hgu⟩

private theorem rect_evalSet_succ_mem {n : Nat} (pre : List (Finset (Fin n))) (S : Finset (Fin n))
    (post : List (Finset (Fin n))) (rem : Finset (Fin n))
    (T : Finset (RectTuple pre (S :: post) rem))
    (r : RectTuple (S :: pre) post rem)
    (hr : rectPostStep pre S post rem r ∈ rectSucc (T.map (rectPreStep pre S post rem).toEmbedding)) :
    ∀ u ∈ r.1.1.1, (r.1.2, (u, r.2.1), r.2.2) ∈ T := by
  intro u hu
  simp only [rectSucc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map] at hr
  rcases hr u hu with ⟨t, ht, hteq⟩
  rcases t with ⟨tp, ⟨tu, ta⟩, tr⟩
  rcases r with ⟨⟨rsp, rp⟩, ra, rrm⟩
  simp only [rectPreStep, rectPostStep, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Prod.mk.injEq] at hteq
  rcases hteq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  exact ht

private theorem pairwise_append_cons_swap {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) :
    ∀ {pre post : List α} {S : α}, (pre ++ S :: post).Pairwise R →
      ((S :: pre) ++ post).Pairwise R ∧ (∀ T ∈ pre, R S T) := by
  intro pre post S hpw
  induction pre with
  | nil => exact ⟨hpw, fun _ h => by cases h⟩
  | cons A pre' ih =>
      rw [List.cons_append, List.pairwise_cons] at hpw
      obtain ⟨hpw', hS⟩ := ih hpw.2
      have hAS : R A S := hpw.1 S (List.mem_append_right _ List.mem_cons_self)
      refine ⟨?_, fun T hT => ?_⟩
      · rw [List.cons_append, List.pairwise_cons]
        refine ⟨fun B hB => ?_, List.pairwise_cons.mpr ⟨fun B hB => ?_, (List.pairwise_cons.mp hpw').2⟩⟩
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact hsym hAS
          · exact (List.pairwise_cons.mp hpw').1 B hB'
        · rcases List.mem_append.mp hB with hB1 | hB2
          · exact hpw.1 B (List.mem_append_left _ hB1)
          · exact hpw.1 B (List.mem_append_right _ (List.mem_cons_of_mem _ hB2))
      · rcases List.mem_cons.mp hT with rfl | hT'
        · exact hsym hAS
        · exact hS T hT'

private theorem rect_toFinset_cast {n : Nat} {A : Finset (Fin n)}
    {L₁ L₂ : List (Finset (Fin n))} (h : L₁ = L₂) (rem : Finset (Fin n))
    (R : RectTuple L₁ [] rem) (g : A → Bool)
    (hg : g ∈ RectTuple.toFinset (A := A) L₂ [] rem (h ▸ R)) :
    g ∈ RectTuple.toFinset (A := A) L₁ [] rem R := by
  subst h; exact hg

/-- **Rectangular-Set Density Induction (`rect_density_induction`, `Lemma 5` core):**
Given pairwise-disjoint blocks `post : List (Finset (Fin n))` and parameter `r : Nat` such that
every `S ∈ post` has `r * 2 ^ (pre.length + post.length - 1) ≤ S.card` and `1 ≤ S.card`, and
`T : Finset (RectTuple pre post rem)` has `finsetDensity T ≥ 2 / 2 ^ (r * 2 ^ pre.length)`,
there exists a full-dimensional rectangular tuple `R : RectTuple (post.reverse ++ pre) [] rem`
all of whose generated assignments `A → Bool` belong to some element of `T`. -/
theorem rect_density_induction {n : Nat} {A : Finset (Fin n)} (r : Nat) (rem : Finset (Fin n)) :
    ∀ (post pre : List (Finset (Fin n)))
      (T : Finset (RectTuple pre post rem)),
      (pre ++ post).Pairwise Disjoint →
      (∀ S ∈ pre, S.Nonempty) →
      (∀ S ∈ post, 1 ≤ S.card ∧ r * 2 ^ (pre.length + post.length - 1) ≤ S.card) →
      (2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ pre.length) ≤ finsetDensity T →
      ∃ R : RectTuple (post.reverse ++ pre) [] rem,
        ∀ g ∈ RectTuple.toFinset (A := A) (post.reverse ++ pre) [] rem R,
          ∃ t ∈ T, g ∈ RectTuple.toFinset (A := A) pre post rem t := by
  intro post
  induction post with
  | nil =>
      intro pre T _ _ _ hdens
      have hpos : 0 < T.card := by
        by_contra h0
        have he : T.card = 0 := by omega
        unfold finsetDensity at hdens
        rw [he] at hdens
        simp only [Nat.cast_zero, zero_div] at hdens
        have hpos2 : (0 : ℚ) < (2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ pre.length) :=
          div_pos (by decide) (pow_pos (by decide) _)
        linarith
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      exact ⟨t, fun g hg => ⟨t, ht, hg⟩⟩
  | cons S post' ih =>
      intro pre T hpw hpre_ne hpost_sz hdens
      have hS_pos : 1 ≤ S.card := (hpost_sz S List.mem_cons_self).1
      have hS_lb : r * 2 ^ (pre.length + (S :: post').length - 1) ≤ S.card :=
        (hpost_sz S List.mem_cons_self).2
      have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
      let e1 := rectPreStep pre S post' rem
      let e2 := rectPostStep pre S post' rem
      let T_map := T.map e1.toEmbedding
      let T_next_map := rectSucc T_map
      let T_next : Finset (RectTuple (S :: pre) post' rem) := T_next_map.map e2.symm.toEmbedding
      have hΩ_pos : 0 < Fintype.card (PairTuple pre × AssignTuple post' × (rem → Bool)) := by
        rw [Fintype.card_prod, Fintype.card_prod]
        exact Nat.mul_pos (card_pairTuple_pos pre hpre_ne)
          (Nat.mul_pos (card_assignTuple_pos post') Fintype.card_pos)
      have ha_lb : 2 ^ (r * 2 ^ pre.length) ≤ Fintype.card (S → Bool) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        refine Nat.pow_le_pow_right (by decide) ?_
        have hpow_le : 2 ^ pre.length ≤ 2 ^ (pre.length + (S :: post').length - 1) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          simp only [List.length_cons]
          omega
        exact le_trans (Nat.mul_le_mul_left r hpow_le) hS_lb
      have ha_ge2 : 2 ≤ Fintype.card (S → Bool) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by decide) hS_pos
      have hdens_map : finsetDensity T_map = finsetDensity T := by
        unfold finsetDensity T_map
        rw [Finset.card_map, Fintype.card_congr e1]
      have hprod : 2 ≤ finsetDensity T_map * (Fintype.card (S → Bool) : ℚ) := by
        rw [hdens_map]
        have ha_q : (2 : ℚ) ^ (r * 2 ^ pre.length) ≤ (Fintype.card (S → Bool) : ℚ) := by
          exact_mod_cast ha_lb
        have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (r * 2 ^ pre.length) := pow_pos (by decide) _
        calc (2 : ℚ) = ((2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ pre.length)) * (2 : ℚ) ^ (r * 2 ^ pre.length) := by
              field_simp
          _ ≤ finsetDensity T * (2 : ℚ) ^ (r * 2 ^ pre.length) :=
              mul_le_mul_of_nonneg_right hdens hpow_pos.le
          _ ≤ finsetDensity T * (Fintype.card (S → Bool) : ℚ) := by
              have hnn : 0 ≤ finsetDensity T :=
                le_trans (div_nonneg (by decide) (pow_nonneg (by decide) _)) hdens
              exact mul_le_mul_of_nonneg_left ha_q hnn
      have hstep_dens : (finsetDensity T) ^ 2 / 2 ≤ finsetDensity T_next := by
        have h1 := density_rect_succ_ge_half_sq hΩ_pos ha_ge2 T_map hprod
        rw [hdens_map] at h1
        have h2 : finsetDensity T_next = finsetDensity (rectSucc T_map) := by
          unfold finsetDensity T_next T_next_map
          rw [Finset.card_map, Fintype.card_congr e2]
        simpa [h2] using h1
      have hdens_next : (2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ (S :: pre).length) ≤ finsetDensity T_next := by
        have hsq_pow : (2 : ℚ) ^ (r * 2 ^ (S :: pre).length) = ((2 : ℚ) ^ (r * 2 ^ pre.length)) ^ 2 := by
          rw [← pow_mul]
          congr 1
          simp only [List.length_cons, Nat.pow_succ]
          ring
        have hsq_lb : (2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ (S :: pre).length) ≤
            ((2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ pre.length)) ^ 2 / 2 := by
          rw [hsq_pow]
          have hp_pos : (0 : ℚ) < (2 : ℚ) ^ (r * 2 ^ pre.length) := pow_pos (by decide) _
          field_simp
          norm_num
        have hsq_mono : ((2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ pre.length)) ^ 2 / 2 ≤
            (finsetDensity T) ^ 2 / 2 := by
          have hpos2 : (0 : ℚ) ≤ (2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ pre.length) :=
            div_nonneg (by decide) (pow_nonneg (by decide) _)
          have hsq : ((2 : ℚ) / (2 : ℚ) ^ (r * 2 ^ pre.length)) ^ 2 ≤ (finsetDensity T) ^ 2 :=
            pow_le_pow_left₀ hpos2 hdens 2
          linarith
        exact le_trans hsq_lb (le_trans hsq_mono hstep_dens)
      obtain ⟨hpw', hdisj_S_pre⟩ := pairwise_append_cons_swap (fun h => h.symm) hpw
      have hpre_ne' : ∀ T' ∈ S :: pre, T'.Nonempty := fun T' hT' =>
        (List.mem_cons.mp hT').elim (fun he => he ▸ hS_ne) (hpre_ne T')
      have hpost_sz' : ∀ T' ∈ post',
          1 ≤ T'.card ∧ r * 2 ^ ((S :: pre).length + post'.length - 1) ≤ T'.card := by
        intro T' hT'
        have hlen_eq : (S :: pre).length + post'.length = pre.length + (S :: post').length := by
          simp only [List.length_cons]; omega
        rw [hlen_eq]
        exact hpost_sz T' (List.mem_cons_of_mem _ hT')
      obtain ⟨R, hR⟩ := ih (S :: pre) T_next hpw' hpre_ne' hpost_sz' hdens_next
      have hassoc : (post'.reverse ++ S :: pre) = ((S :: post').reverse ++ pre) := by
        simp [List.reverse_cons, List.append_assoc]
      let R' : RectTuple ((S :: post').reverse ++ pre) [] rem := hassoc ▸ R
      refine ⟨R', fun g hg => ?_⟩
      have hg' : g ∈ RectTuple.toFinset (A := A) (post'.reverse ++ S :: pre) [] rem R :=
        rect_toFinset_cast hassoc rem R g hg
      obtain ⟨t_next, ht_next, hg_next⟩ := hR g hg'
      have ht_mem_succ : e2 t_next ∈ rectSucc T_map := by
        simp only [T_next, T_next_map, Finset.mem_map] at ht_next
        rcases ht_next with ⟨w, hw, hweq⟩
        rw [← hweq, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
        exact hw
      have hpair_mem := rect_evalSet_succ_mem pre S post' rem T t_next ht_mem_succ
      obtain ⟨u, hu, hgu⟩ := rect_toFinset_step pre S post' rem hdisj_S_pre t_next g hg_next
      exact ⟨(t_next.1.2, (u, t_next.2.1), t_next.2.2), hpair_mem u hu, hgu⟩

end RectEval

section RectToProj

open Classical

private noncomputable def symPairWitness {α : Type*} [Fintype α] [DecidableEq α]
    (sp : SymPair α) : α × α :=
  let a := Classical.choose (Finset.card_eq_two.mp sp.2)
  let p := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp sp.2))
  (a, p)

private theorem symPairWitness_spec {α : Type*} [Fintype α] [DecidableEq α] (sp : SymPair α) :
    (symPairWitness sp).1 ≠ (symPairWitness sp).2 ∧
    (symPairWitness sp).1 ∈ sp.1 ∧ (symPairWitness sp).2 ∈ sp.1 := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp sp.2))
  let a := (symPairWitness sp).1
  let p := (symPairWitness sp).2
  have ha : a ∈ ({a, p} : Finset α) := by simp
  have hp : p ∈ ({a, p} : Finset α) := by simp
  have heq : ({a, p} : Finset α) = sp.1 := hspec.2.symm
  exact ⟨hspec.1, heq ▸ ha, heq ▸ hp⟩

private noncomputable def pairTuplePick {n : Nat} :
    ∀ (L : List (Finset (Fin n))) (_p : PairTuple L) (_y : Fin L.length → Bool)
      (j : Fin L.length), L[j] → Bool
  | [], _, _, j => Fin.elim0 j
  | _ :: _, (sp, _), y, ⟨0, _⟩ =>
      let w := symPairWitness sp
      if y 0 then w.2 else w.1
  | _ :: rest, (_, p'), y, ⟨k + 1, hk⟩ =>
      pairTuplePick rest p' (fun i => y i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem pairTuplePick_spec {n : Nat} :
    ∀ (L : List (Finset (Fin n))) (p : PairTuple L) (y : Fin L.length → Bool)
      (j : Fin L.length) (z : L[j]),
      pairTuplePick L p y j z =
        if y j then pairTuplePick L p (fun _ => true) j z
        else pairTuplePick L p (fun _ => false) j z
  | [], _, _, j, _ => Fin.elim0 j
  | _ :: _, (_, _), y, ⟨0, _⟩, z => by
      cases hy : y 0 <;> simp [pairTuplePick, hy]
  | _ :: rest, (_, p'), y, ⟨k + 1, hk⟩, z =>
      pairTuplePick_spec rest p' (fun i => y i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ z

private theorem pairTuplePick_ne {n : Nat} :
    ∀ (L : List (Finset (Fin n))) (p : PairTuple L) (j : Fin L.length),
      pairTuplePick L p (fun _ => false) j ≠ pairTuplePick L p (fun _ => true) j
  | [], _, j => Fin.elim0 j
  | _ :: _, (sp, _), ⟨0, _⟩ => by
      exact (symPairWitness_spec sp).1
  | _ :: rest, (_, p'), ⟨k + 1, hk⟩ =>
      pairTuplePick_ne rest p' ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem pairTuplePick_congr_idx {n : Nat} {L : List (Finset (Fin n))} {p : PairTuple L}
    {y : Fin L.length → Bool} {j₁ j₂ : Fin L.length} (hj : j₁ = j₂)
    {a : Fin n} (h₁ : a ∈ L[j₁]) (h₂ : a ∈ L[j₂]) :
    pairTuplePick L p y j₁ ⟨a, h₁⟩ = pairTuplePick L p y j₂ ⟨a, h₂⟩ := by
  cases hj; rfl

private noncomputable def pairTupleEval {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))) (_p : PairTuple L) (_y : Fin L.length → Bool),
      (A → Bool) → (A → Bool)
  | [], _, _, f => f
  | S :: rest, (sp, p'), y, f =>
      let w := symPairWitness sp
      overrideOn S (if y 0 then w.2 else w.1) (pairTupleEval rest p' (fun i => y i.succ) f)

private theorem pairTupleEval_mem {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))) (p : PairTuple L) (y : Fin L.length → Bool) (f : A → Bool),
      pairTupleEval L p y f ∈ pairListEvalSet L p f
  | [], _, _, f => by simp [pairTupleEval, pairListEvalSet]
  | S :: rest, (sp, p'), y, f => by
      simp only [pairTupleEval, pairListEvalSet, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨if y 0 then (symPairWitness sp).2 else (symPairWitness sp).1, ?_, ?_⟩
      · cases y 0
        · exact (symPairWitness_spec sp).2.1
        · exact (symPairWitness_spec sp).2.2
      · exact ⟨_, pairTupleEval_mem rest p' (fun i => y i.succ) f, rfl⟩

private theorem pairwise_disjoint_getElem_unique {n : Nat} {L : List (Finset (Fin n))}
    (hpw : L.Pairwise Disjoint) {j₁ j₂ : Fin L.length} {a : Fin n}
    (h₁ : a ∈ L[j₁]) (h₂ : a ∈ L[j₂]) : j₁ = j₂ := by
  have hp := List.pairwise_iff_getElem.mp hpw
  rcases Nat.lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · exact False.elim (Finset.disjoint_left.mp (hp j₁.1 j₂.1 j₁.2 j₂.2 hlt) h₁ h₂)
  · exact Fin.ext heq
  · exact False.elim (Finset.disjoint_left.mp (hp j₂.1 j₁.1 j₂.2 j₁.2 hgt) h₂ h₁)

private theorem pairTupleEval_at_mem {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))) (_hpw : L.Pairwise Disjoint) (p : PairTuple L)
      (y : Fin L.length → Bool) (f : A → Bool) (x : {a : Fin n // a ∈ A})
      (j : Fin L.length) (hx : x.1 ∈ L[j]),
      pairTupleEval L p y f x = pairTuplePick L p y j ⟨x.1, hx⟩
  | [], _, _, _, _, _, j, _ => Fin.elim0 j
  | S :: rest, _, (_, _), y, f, x, ⟨0, _⟩, hx => by
      dsimp only [pairTupleEval, pairTuplePick, overrideOn]
      have hxS : x.1 ∈ S := hx
      rw [diteT hxS]
  | S :: rest, hpw, (_, p'), y, f, x, ⟨k + 1, hk⟩, hx => by
      have hpc := List.pairwise_cons.mp hpw
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hdisj : Disjoint S (rest[k]'hk') := hpc.1 (rest[k]'hk') (List.getElem_mem hk')
      have hx_notS : x.1 ∉ S := Finset.disjoint_right.mp hdisj hx
      dsimp only [pairTupleEval, pairTuplePick, overrideOn]
      rw [diteF hx_notS]
      exact pairTupleEval_at_mem rest hpc.2 p' (fun i => y i.succ) f x ⟨k, hk'⟩ hx

private theorem pairTupleEval_at_not_mem {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))) (p : PairTuple L) (y : Fin L.length → Bool) (f : A → Bool)
      (x : {a : Fin n // a ∈ A}) (_hnot : ∀ j : Fin L.length, x.1 ∉ L[j]),
      pairTupleEval L p y f x = f x
  | [], _, _, f, _, _ => rfl
  | S :: rest, (_, p'), y, f, x, hnot => by
      have hx_notS : x.1 ∉ S := hnot ⟨0, Nat.succ_pos _⟩
      dsimp only [pairTupleEval, overrideOn]
      rw [diteF hx_notS]
      exact pairTupleEval_at_not_mem rest p' (fun i => y i.succ) f x
        fun j => hnot j.succ

/-- Convert a full-dimensional rectangular set `R : RectTuple L [] rem` (with pairwise-disjoint
blocks `L` satisfying `L[j] ⊆ A`) into a concrete `Projection A L.length` whose image lies in
`RectTuple.toFinset L [] rem R` and whose `j`-th variable occurs only on `L[j]`. -/
theorem rectTuple_to_projection {n : Nat} {A : Finset (Fin n)}
    (L : List (Finset (Fin n))) (rem : Finset (Fin n))
    (hpw : L.Pairwise Disjoint) (hsub : ∀ j : Fin L.length, L[j] ⊆ A)
    (R : RectTuple L [] rem) :
    ∃ φ : Projection A L.length,
      (∀ y : Fin L.length → Bool, φ.eval y ∈ RectTuple.toFinset (A := A) L [] rem R) ∧
      (∀ (j : Fin L.length) (x : {a : Fin n // a ∈ A}),
        (φ.coord x = .pos j ∨ φ.coord x = .neg j) → x.1 ∈ L[j]) := by
  let coordFn (x : {a : Fin n // a ∈ A}) : ProjCoord L.length :=
    if hex : ∃ j : Fin L.length, x.1 ∈ L[j] then
      let j := Classical.choose hex
      let hx : x.1 ∈ L[j] := Classical.choose_spec hex
      match pairTuplePick L R.1 (fun _ => false) j ⟨x.1, hx⟩,
            pairTuplePick L R.1 (fun _ => true) j ⟨x.1, hx⟩ with
      | false, false => .const false
      | true, true => .const true
      | false, true => .pos j
      | true, false => .neg j
    else
      if hr : x.1 ∈ rem then .const (R.2.2 ⟨x.1, hr⟩) else .const false
  have hused : ∀ j : Fin L.length, ∃ x : {a : Fin n // a ∈ A},
      coordFn x = .pos j ∨ coordFn x = .neg j := by
    intro j
    have hne := pairTuplePick_ne L R.1 j
    have hex_z : ∃ z : L[j],
        pairTuplePick L R.1 (fun _ => false) j z ≠
          pairTuplePick L R.1 (fun _ => true) j z := by
      by_contra hnone
      apply hne
      funext z
      by_contra hdz
      exact hnone ⟨z, hdz⟩
    rcases hex_z with ⟨z, hz⟩
    let x : {a : Fin n // a ∈ A} := ⟨z.1, hsub j z.2⟩
    have hex : ∃ j' : Fin L.length, x.1 ∈ L[j'] := ⟨j, z.2⟩
    have hj_eq : Classical.choose hex = j :=
      pairwise_disjoint_getElem_unique hpw (Classical.choose_spec hex) z.2
    refine ⟨x, ?_⟩
    dsimp only [coordFn]
    rw [diteT hex]
    have h0eq :
        pairTuplePick L R.1 (fun _ => false) (Classical.choose hex) ⟨x.1, Classical.choose_spec hex⟩ =
        pairTuplePick L R.1 (fun _ => false) j z :=
      pairTuplePick_congr_idx hj_eq _ z.2
    have h1eq :
        pairTuplePick L R.1 (fun _ => true) (Classical.choose hex) ⟨x.1, Classical.choose_spec hex⟩ =
        pairTuplePick L R.1 (fun _ => true) j z :=
      pairTuplePick_congr_idx hj_eq _ z.2
    rw [h0eq, h1eq]
    cases h0 : pairTuplePick L R.1 (fun _ => false) j z <;>
      cases h1 : pairTuplePick L R.1 (fun _ => true) j z
    · exact False.elim (hz (h0.trans h1.symm))
    · exact Or.inl (by dsimp only; rw [hj_eq])
    · exact Or.inr (by dsimp only; rw [hj_eq])
    · exact False.elim (hz (h0.trans h1.symm))
  let φ : Projection A L.length := ⟨coordFn, hused⟩
  refine ⟨φ, ?_, ?_⟩
  · intro y
    have hev_eq : φ.eval y =
        pairTupleEval L R.1 y (overrideOn rem R.2.2 (fun _ => false)) := by
      funext x
      dsimp only [Projection.eval, φ, coordFn]
      by_cases hex : ∃ j : Fin L.length, x.1 ∈ L[j]
      · rw [diteT hex]
        let hx : x.1 ∈ L[Classical.choose hex] := Classical.choose_spec hex
        rw [pairTupleEval_at_mem L hpw R.1 y _ x (Classical.choose hex) hx,
          pairTuplePick_spec L R.1 y (Classical.choose hex) ⟨x.1, hx⟩]
        cases h0 : pairTuplePick L R.1 (fun _ => false) (Classical.choose hex) ⟨x.1, hx⟩ <;>
          cases h1 : pairTuplePick L R.1 (fun _ => true) (Classical.choose hex) ⟨x.1, hx⟩ <;>
          cases hy : y (Classical.choose hex) <;>
          simp [ProjCoord.eval, hy]
      · rw [diteF hex, pairTupleEval_at_not_mem L R.1 y _ x (fun j hmem => hex ⟨j, hmem⟩)]
        dsimp only [overrideOn]
        by_cases hr : x.1 ∈ rem
        · simp [diteT hr, ProjCoord.eval]
        · simp [diteF hr, ProjCoord.eval]
    rw [hev_eq]
    exact pairTupleEval_mem L R.1 y _
  · intro j x hocc
    dsimp only [φ, coordFn] at hocc
    by_cases hex : ∃ j : Fin L.length, x.1 ∈ L[j]
    · rw [diteT hex] at hocc
      let hx' : x.1 ∈ L[Classical.choose hex] := Classical.choose_spec hex
      have hj_eq : Classical.choose hex = j := by
        have h0c :
            pairTuplePick L R.1 (fun _ => false) (Classical.choose hex) ⟨x.1, hx'⟩ = false ∨
              pairTuplePick L R.1 (fun _ => false) (Classical.choose hex) ⟨x.1, hx'⟩ = true := by
          cases pairTuplePick L R.1 (fun _ => false) (Classical.choose hex) ⟨x.1, hx'⟩ <;> simp
        have h1c :
            pairTuplePick L R.1 (fun _ => true) (Classical.choose hex) ⟨x.1, hx'⟩ = false ∨
              pairTuplePick L R.1 (fun _ => true) (Classical.choose hex) ⟨x.1, hx'⟩ = true := by
          cases pairTuplePick L R.1 (fun _ => true) (Classical.choose hex) ⟨x.1, hx'⟩ <;> simp
        rcases h0c with h0 | h0 <;> rcases h1c with h1 | h1 <;>
          simp only [h0, h1] at hocc <;>
          rcases hocc with h | h <;>
          cases h <;>
          rfl
      exact hj_eq ▸ hx'
    · rw [diteF hex] at hocc
      by_cases hr : x.1 ∈ rem
      · simp [diteT hr] at hocc
      · simp [diteF hr] at hocc

end RectToProj

end PNP.SavickySielingRestrictedBPModelCore
