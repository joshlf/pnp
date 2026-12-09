/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPT22DirectionalAffineExtractorCore

/-!
# Read-Once Linear Branching Programs and Affine-Mixedness (Gryaznov–Pudlák–Talebanfard 2022)

This module formalizes deterministic linear branching programs, weakly and strongly read-once
conditions, parity-decision-tree compilation, affine-mixed worst-case lower bounds, and the
repaired full-program transformation from Sections 1.2, 2, 3, and 5 of Svyatoslav Gryaznov,
Pavel Pudlák, and Navid Talebanfard (*Linear Branching Programs and Directional Affine Extractors*,
*CCC 2022*, LIPIcs Vol. 234, Art. 4, pp. 4:1–4:16, `https://doi.org/10.4230/LIPIcs.CCC.2022.4`):

1. **Linear Branching Programs, Paths, & Read-Once Conditions (`Definition 1` & `Definition 3`):**
   - Topologically ordered DAGs `LinearBP n` with inner linear-form queries `f2Dot q x` and labeled
     Boolean sinks, together with path reachability (`BPPath`, `CanReach`), `PreSubspace`,
     `PostSubspace`, effective downstream span `EffPostSubspace` (excluding degenerate multipath
     nodes `child0 = child1`), `IsWeaklyReadOnce`, `IsStronglyReadOnce` (guarded with `q ≠ 0` on
     all reachable inner nodes), and canonical affine coset shifts (`Definition 3`).
2. **Parity Decision Tree Compilation (`Lemma 4`):**
   - Compiles any `ParityDT n Bool` into an equivalent strongly read-once `LinearBP n` without
     increasing leaf or inner-node count via complement subspace projection.
3. **Affine-Mixedness & Worst-Case `2^{n - d} - 1` Lower Bound (`Lemma 9`, `Theorem 11`):**
   - Formalizes `IsDMixed`, `IsDAffineMixed`, `Lemma 9`, the directional-disperser implication,
     and **Theorem 11** (`2^{n - d} - 1` size lower bound against strongly read-once linear BPs).
- (`IsFullBP`, `splitSinks`, `mkFullBP`, `Lemma 16` refutation, and repaired downstream-orthogonal
  bounds are formalized cleanly in `PNP/GPT22FullBPAndRefutationCore.lean`.)
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPT22LinearBPAndAffineMixedCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right
    vecXor_cancel_right vecXor_cancel_left f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right
    f2Dot_xor_left f2Dot_xor_right f2Dot_unit_left f2Dot_unit_right ParityDT)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim orthComp mem_orthComp subspaceDim_add_subspaceCodim
    subspaceDim_orthComp subspaceDim_add_orthComp orthComp_orthComp card_linearSubspace
    card_orthComp subspaceEmbed vecZMod_subspaceEmbed_mem subspaceEmbed_zero
    subspaceEmbed_xor subspaceEmbed_injective mem_subspace_iff_exists_subspaceEmbed
    dotDualEquiv cosetComplement)
open PNP.GPT22DirectionalAffineExtractorCore
  (IsAffineDisperser IsDirectionalAffineDisperser dirDeriv)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem zmod2_eq_one_or_zero (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

@[simp] private theorem zmodToVec_vecZMod {n : Nat} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).left_inv u

private theorem f2Dot_eq_true_iff_dot {n : Nat} (q x : Assignment n) :
    f2Dot q x = true ↔ vecZMod q ⬝ᵥ vecZMod x = 1 := by
  dsimp only [f2Dot]
  simp

private theorem f2Dot_eq_false_iff_dot {n : Nat} (q x : Assignment n) :
    f2Dot q x = false ↔ vecZMod q ⬝ᵥ vecZMod x = 0 := by
  dsimp only [f2Dot]
  rcases zmod2_eq_one_or_zero (vecZMod q ⬝ᵥ vecZMod x) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem add_eq_sub_zmod2 {n : Nat} (u v : Fin n → ZMod 2) : u - v = u + v := by
  ext i
  rcases zmod2_eq_one_or_zero (v i) with h | h <;> simp [sub_eq_add_neg, h]

private theorem vecZMod_sub_eq_xor {n : Nat} (x y : Assignment n) :
    vecZMod x - vecZMod y = vecZMod (vecXor x y) := by
  rw [add_eq_sub_zmod2, vecZMod_xor]

private theorem inf_span_singleton_eq_bot {n : Nat} {Q : LinearSubspace n}
    {w : Fin n → ZMod 2} (hw : w ∉ Q) :
    Q ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hxQ, c, rfl⟩
    rcases zmod2_eq_one_or_zero c with rfl | rfl
    · simp
    · simp only [one_smul] at hxQ
      exact False.elim (hw hxQ)
  · rintro rfl
    exact ⟨Q.zero_mem, 0, zero_smul _ _⟩

/-! ## Section 1: `LinearBP`, Reachability, `Pre`/`Post`/`EffPost`, & Read-Once Models -/

/-- A single inner decision node of a linear branching program over `Assignment n`, branching on
the linear parity query `f2Dot query x` to `child0` (when `false`) or `child1` (when `true`). -/
structure LinearBPNode (n : Nat) where
  query : Assignment n
  child0 : Nat
  child1 : Nat
  deriving DecidableEq

/-- A topologically ordered deterministic linear branching program (`LinearBP n`) over
`Assignment n`: inner nodes occupy indices `0 .. numInner - 1` (root `0` when `0 < numInner`),
sinks occupy `numInner .. numInner + numSinks - 1`, and every edge strictly increases index. -/
structure LinearBP (n : Nat) where
  numInner : Nat
  numSinks : Nat
  nonempty : 0 < numInner + numSinks
  nodes : Fin numInner → LinearBPNode n
  sinkLabel : Fin numSinks → Bool
  child0_gt : ∀ i : Fin numInner, i.val < (nodes i).child0
  child0_lt : ∀ i : Fin numInner, (nodes i).child0 < numInner + numSinks
  child1_gt : ∀ i : Fin numInner, i.val < (nodes i).child1
  child1_lt : ∀ i : Fin numInner, (nodes i).child1 < numInner + numSinks

/-- Total vertex count (inner nodes plus sinks) of `P : LinearBP n`. -/
abbrev LinearBP.size {n : Nat} (P : LinearBP n) : Nat :=
  P.numInner + P.numSinks

/-- Number of inner query nodes of `P : LinearBP n`. -/
def LinearBP.innerSize {n : Nat} (P : LinearBP n) : Nat :=
  P.numInner

/-- Outgoing target node along branch `b : Bool` from inner node `u : Fin P.numInner`. -/
def LinearBP.child {n : Nat} (P : LinearBP n) (u : Fin P.numInner) (b : Bool) : Nat :=
  if b then (P.nodes u).child1 else (P.nodes u).child0

/-- Topological edge progress: `u.val < P.child u b`. -/
theorem LinearBP.child_gt {n : Nat} (P : LinearBP n) (u : Fin P.numInner) (b : Bool) :
    u.val < P.child u b := by
  cases b
  · exact P.child0_gt u
  · exact P.child1_gt u

/-- Index bound for outgoing targets: `P.child u b < P.size`. -/
theorem LinearBP.child_lt {n : Nat} (P : LinearBP n) (u : Fin P.numInner) (b : Bool) :
    P.child u b < P.size := by
  cases b
  · exact P.child0_lt u
  · exact P.child1_lt u

/-- Evaluate `P : LinearBP n` starting from vertex `v < P.size` on assignment `x`. -/
def LinearBP.evalAt {n : Nat} (P : LinearBP n) (v : Nat) (hv : v < P.size)
    (x : Assignment n) : Bool :=
  if h : v < P.numInner then
    P.evalAt (P.child ⟨v, h⟩ (f2Dot (P.nodes ⟨v, h⟩).query x))
      (P.child_lt ⟨v, h⟩ (f2Dot (P.nodes ⟨v, h⟩).query x)) x
  else
    P.sinkLabel ⟨v - P.numInner, by dsimp only [LinearBP.size] at hv; omega⟩
termination_by P.size - v
decreasing_by
  have hgt := P.child_gt ⟨v, h⟩ (f2Dot (P.nodes ⟨v, h⟩).query x)
  have hlt := P.child_lt ⟨v, h⟩ (f2Dot (P.nodes ⟨v, h⟩).query x)
  dsimp only [LinearBP.size] at *
  omega

/-- Evaluation at an inner node reduces one step along `f2Dot (P.nodes ⟨v, hv⟩).query x`. -/
theorem LinearBP.evalAt_inner {n : Nat} (P : LinearBP n) {v : Nat} (hv : v < P.numInner)
    (x : Assignment n) :
    P.evalAt v (Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _)) x =
      P.evalAt (P.child ⟨v, hv⟩ (f2Dot (P.nodes ⟨v, hv⟩).query x))
        (P.child_lt ⟨v, hv⟩ (f2Dot (P.nodes ⟨v, hv⟩).query x)) x := by
  rw [LinearBP.evalAt]
  simp only [hv, ↓reduceDIte]

/-- Evaluation at a sink returns `P.sinkLabel`. -/
theorem LinearBP.evalAt_sink {n : Nat} (P : LinearBP n) {v : Nat} (hv : v < P.size)
    (hs : P.numInner ≤ v) (x : Assignment n) :
    P.evalAt v hv x = P.sinkLabel ⟨v - P.numInner, by dsimp only [LinearBP.size] at hv; omega⟩ := by
  rw [LinearBP.evalAt]
  have hnot : ¬ v < P.numInner := by omega
  simp only [hnot, ↓reduceDIte]

/-- Evaluate `P : LinearBP n` from the root `0` on assignment `x`. -/
def LinearBP.eval {n : Nat} (P : LinearBP n) (x : Assignment n) : Bool :=
  P.evalAt 0 P.nonempty x

/-- Predicate asserting that `P : LinearBP n` computes `f : Assignment n → Bool`. -/
def LinearBP.ComputesFn {n : Nat} (P : LinearBP n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, P.eval x = f x

/-- Directed edge-labeled path from vertex `u` to vertex `v` in `P : LinearBP n`. -/
inductive BPPath {n : Nat} (P : LinearBP n) : Nat → Nat → Type where
  | nil (v : Nat) (hv : v < P.size) : BPPath P v v
  | cons {u w v : Nat} (hu : u < P.numInner) (b : Bool)
      (hchild : P.child ⟨u, hu⟩ b = w) (rest : BPPath P w v) : BPPath P u v

/-- Length (number of edges) of a `BPPath`. -/
def BPPath.length {n : Nat} {P : LinearBP n} {u v : Nat} : BPPath P u v → Nat
  | .nil _ _ => 0
  | .cons _ _ _ rest => rest.length + 1

/-- List of `(node, branch)` steps along a `BPPath`. -/
def BPPath.edges {n : Nat} {P : LinearBP n} {u v : Nat} : BPPath P u v → List (Nat × Bool)
  | .nil _ _ => []
  | .cons (u := u) _ b _ rest => (u, b) :: rest.edges

/-- List of linear-form queries encountered along a `BPPath`. -/
def BPPath.queries {n : Nat} {P : LinearBP n} {u v : Nat} : BPPath P u v → List (Assignment n)
  | .nil _ _ => []
  | .cons (u := u) hu _ _ rest => (P.nodes ⟨u, hu⟩).query :: rest.queries

/-- Boolean check whether assignment `x` follows every edge of `p : BPPath P u v`. -/
def BPPath.accepts {n : Nat} {P : LinearBP n} {u v : Nat} :
    BPPath P u v → Assignment n → Bool
  | .nil _ _, _ => true
  | .cons (u := u) hu b _ rest, x =>
      decide (f2Dot (P.nodes ⟨u, hu⟩).query x = b) && rest.accepts x

/-- Linear span of the queries traversed along `p : BPPath P u v` in `𝔽₂^n`. -/
def BPPath.querySpan {n : Nat} {P : LinearBP n} {u v : Nat} (p : BPPath P u v) :
    LinearSubspace n :=
  Submodule.span (ZMod 2) { w | ∃ q ∈ p.queries, w = vecZMod q }

/-- Starting endpoint bound of any `BPPath`. -/
theorem BPPath.start_lt {n : Nat} {P : LinearBP n} {u v : Nat} (p : BPPath P u v) :
    u < P.size := by
  cases p with
  | nil _ hv => exact hv
  | cons hu _ _ _ => exact Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)

/-- Ending endpoint bound of any `BPPath`. -/
theorem BPPath.end_lt {n : Nat} {P : LinearBP n} {u v : Nat} :
    BPPath P u v → v < P.size
  | .nil _ hv => hv
  | .cons _ _ _ rest => rest.end_lt

/-- Topological monotonicity along any `BPPath`. -/
theorem BPPath.start_le_end {n : Nat} {P : LinearBP n} {u v : Nat} :
    BPPath P u v → u ≤ v
  | .nil _ _ => Nat.le_refl _
  | .cons (u := u) hu b hchild rest => by
      have h1 := P.child_gt ⟨u, hu⟩ b
      have h2 := rest.start_le_end
      dsimp only at h1
      rw [hchild] at h1
      omega

/-- Concatenate two compatible `BPPath`s. -/
def BPPath.append {n : Nat} {P : LinearBP n} {u v w : Nat} :
    BPPath P u v → BPPath P v w → BPPath P u w
  | .nil _ _, q => q
  | .cons hu b hc rest, q => .cons hu b hc (rest.append q)

/-- Append a single edge at the end of a `BPPath`. -/
def BPPath.snoc {n : Nat} {P : LinearBP n} {u v w : Nat} (p : BPPath P u v)
    (hv : v < P.numInner) (b : Bool) (hc : P.child ⟨v, hv⟩ b = w) : BPPath P u w :=
  p.append (.cons hv b hc (.nil w (hc ▸ P.child_lt ⟨v, hv⟩ b)))

/-- Concatenated path length equals the sum of component path lengths. -/
@[simp] theorem BPPath.append_length {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (q : BPPath P v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ _ => simp [BPPath.append, BPPath.length]
  | cons hu b hc rest ih =>
      dsimp only [BPPath.append, BPPath.length]
      rw [ih]
      omega

/-- Edge list of a concatenated path equals the concatenation of edge lists. -/
@[simp] theorem BPPath.append_edges {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (q : BPPath P v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil _ _ => rfl
  | cons hu b hc rest ih => simp [BPPath.append, BPPath.edges, ih]

/-- Query list of a concatenated path equals the concatenation of query lists. -/
@[simp] theorem BPPath.append_queries {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (q : BPPath P v w) :
    (p.append q).queries = p.queries ++ q.queries := by
  induction p with
  | nil _ _ => rfl
  | cons hu b hc rest ih => simp [BPPath.append, BPPath.queries, ih]

/-- Concatenated path acceptance equals the conjunction of segment acceptances. -/
@[simp] theorem BPPath.append_accepts {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (q : BPPath P v w) (x : Assignment n) :
    (p.append q).accepts x = (p.accepts x && q.accepts x) := by
  induction p with
  | nil _ _ => simp [BPPath.append, BPPath.accepts]
  | cons hu b hc rest ih =>
      simp only [BPPath.append, BPPath.accepts, ih, Bool.and_assoc]

/-- Query span of a concatenated path equals the supremum of segment query spans. -/
@[simp] theorem BPPath.querySpan_append {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (q : BPPath P v w) :
    (p.append q).querySpan = p.querySpan ⊔ q.querySpan := by
  dsimp only [BPPath.querySpan]
  rw [BPPath.append_queries]
  have hset : { z | ∃ r ∈ p.queries ++ q.queries, z = vecZMod r } =
      { z | ∃ r ∈ p.queries, z = vecZMod r } ∪ { z | ∃ r ∈ q.queries, z = vecZMod r } := by
    ext z
    simp [List.mem_append, or_and_right, exists_or]
  rw [hset, Submodule.span_union]

/-- Appending a single edge increases `BPPath.length` by `1`. -/
@[simp] theorem BPPath.snoc_length {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (hv : v < P.numInner) (b : Bool) (hc : P.child ⟨v, hv⟩ b = w) :
    (p.snoc hv b hc).length = p.length + 1 := by
  simp [BPPath.snoc, BPPath.length]

/-- Appending a single edge appends `(v, b)` to `BPPath.edges`. -/
@[simp] theorem BPPath.snoc_edges {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (hv : v < P.numInner) (b : Bool) (hc : P.child ⟨v, hv⟩ b = w) :
    (p.snoc hv b hc).edges = p.edges ++ [(v, b)] := by
  simp [BPPath.snoc, BPPath.edges]

/-- Appending a single edge appends `v`'s query to `BPPath.queries`. -/
@[simp] theorem BPPath.snoc_queries {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (hv : v < P.numInner) (b : Bool) (hc : P.child ⟨v, hv⟩ b = w) :
    (p.snoc hv b hc).queries = p.queries ++ [(P.nodes ⟨v, hv⟩).query] := by
  simp [BPPath.snoc, BPPath.queries]

/-- Appending a single edge joins `span{vecZMod q_v}` into `BPPath.querySpan`. -/
@[simp] theorem BPPath.snoc_querySpan {n : Nat} {P : LinearBP n} {u v w : Nat}
    (p : BPPath P u v) (hv : v < P.numInner) (b : Bool) (hc : P.child ⟨v, hv⟩ b = w) :
    (p.snoc hv b hc).querySpan =
      p.querySpan ⊔ Submodule.span (ZMod 2) {vecZMod (P.nodes ⟨v, hv⟩).query} := by
  dsimp only [BPPath.snoc]
  rw [BPPath.querySpan_append]
  congr 1
  dsimp only [BPPath.querySpan, BPPath.queries]
  ext z
  simp [Submodule.mem_span_singleton]

/-- Length of `BPPath.queries` equals `BPPath.length`. -/
theorem BPPath.queries_length_eq {n : Nat} {P : LinearBP n} {u v : Nat} (p : BPPath P u v) :
    p.queries.length = p.length := by
  induction p with
  | nil _ _ => rfl
  | cons _ _ _ rest ih => simp [BPPath.queries, BPPath.length, ih]

/-- Graph reachability predicate `CanReach P u v` (existence of a directed `BPPath`). -/
def CanReach {n : Nat} (P : LinearBP n) (u v : Nat) : Prop :=
  Nonempty (BPPath P u v)

/-- Reflexivity of reachability for valid vertex indices `< P.size`. -/
theorem CanReach.refl {n : Nat} (P : LinearBP n) {v : Nat} (hv : v < P.size) :
    CanReach P v v :=
  ⟨.nil v hv⟩

/-- Transitivity of reachability. -/
theorem CanReach.trans {n : Nat} {P : LinearBP n} {u v w : Nat}
    (h1 : CanReach P u v) (h2 : CanReach P v w) : CanReach P u w :=
  ⟨h1.some.append h2.some⟩

/-- Single-edge reachability step. -/
theorem CanReach.step {n : Nat} {P : LinearBP n} {u v : Nat} (hu : u < P.numInner)
    (b : Bool) (hc : P.child ⟨u, hu⟩ b = v) : CanReach P u v :=
  ⟨.cons hu b hc (.nil v (hc ▸ P.child_lt ⟨u, hu⟩ b))⟩

/-- Reachable vertices satisfy topological ordering `u ≤ v` and `v < P.size`. -/
theorem CanReach.le_and_lt {n : Nat} {P : LinearBP n} {u v : Nat} (h : CanReach P u v) :
    u ≤ v ∧ v < P.size :=
  ⟨h.some.start_le_end, h.some.end_lt⟩

/-- Computable Boolean reachability checker from `u` to `v` in `P : LinearBP n`. -/
def canReachBool {n : Nat} (P : LinearBP n) (u v : Nat) : Bool :=
  if u == v then decide (v < P.size)
  else if h : u < P.numInner then
    have h0 : P.size - (P.nodes ⟨u, h⟩).child0 < P.size - u := by
      have hgt := P.child0_gt ⟨u, h⟩
      have hlt := P.child0_lt ⟨u, h⟩
      dsimp only [LinearBP.size] at *
      omega
    have h1 : P.size - (P.nodes ⟨u, h⟩).child1 < P.size - u := by
      have hgt := P.child1_gt ⟨u, h⟩
      have hlt := P.child1_lt ⟨u, h⟩
      dsimp only [LinearBP.size] at *
      omega
    canReachBool P (P.nodes ⟨u, h⟩).child0 v ||
    canReachBool P (P.nodes ⟨u, h⟩).child1 v
  else false
termination_by P.size - u

/-- Exact equivalence between `canReachBool P u v = true` and `CanReach P u v`. -/
theorem canReachBool_eq_true_iff {n : Nat} (P : LinearBP n) (u v : Nat) :
    canReachBool P u v = true ↔ CanReach P u v := by
  rw [canReachBool]
  by_cases huv : u = v
  · subst huv
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact ⟨fun hv => .refl P hv, fun h => h.le_and_lt.2⟩
  · have hbeq : (u == v) = false := beq_false_of_ne huv
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : u < P.numInner
    · simp only [hu, ↓reduceDIte, Bool.or_eq_true]
      have ih0 := canReachBool_eq_true_iff P (P.nodes ⟨u, hu⟩).child0 v
      have ih1 := canReachBool_eq_true_iff P (P.nodes ⟨u, hu⟩).child1 v
      rw [ih0, ih1]
      constructor
      · rintro (h | h)
        · exact (CanReach.step hu false rfl).trans h
        · exact (CanReach.step hu true rfl).trans h
      · rintro ⟨p⟩
        cases p with
        | nil _ _ => exact False.elim (huv rfl)
        | cons hu' b hc rest =>
            cases b
            · exact Or.inl ⟨by subst hc; exact rest⟩
            · exact Or.inr ⟨by subst hc; exact rest⟩
    · simp only [hu, ↓reduceDIte, Bool.false_eq_true, false_iff]
      rintro ⟨p⟩
      cases p with
      | nil _ _ => exact huv rfl
      | cons hu' _ _ _ => exact hu hu'
termination_by P.size - u
decreasing_by
  all_goals
    have hgt0 := P.child0_gt ⟨u, hu⟩
    have hlt0 := P.child0_lt ⟨u, hu⟩
    have hgt1 := P.child1_gt ⟨u, hu⟩
    have hlt1 := P.child1_lt ⟨u, hu⟩
    dsimp only [LinearBP.size] at *
    omega

instance instDecidableCanReach {n : Nat} (P : LinearBP n) (u v : Nat) :
    Decidable (CanReach P u v) :=
  decidable_of_iff (canReachBool P u v = true) (canReachBool_eq_true_iff P u v)

/-- If `x` follows `p : BPPath P u v`, evaluation from `u` equals evaluation from `v`. -/
theorem evalAt_of_bpPath_accepts {n : Nat} {P : LinearBP n} {u v : Nat}
    (p : BPPath P u v) (x : Assignment n) (ha : p.accepts x = true) :
    P.evalAt u p.start_lt x = P.evalAt v p.end_lt x := by
  induction p with
  | nil _ _ => rfl
  | cons hu b hc rest ih =>
      dsimp only [BPPath.accepts] at ha
      obtain ⟨hb, hrest⟩ := Bool.and_eq_true_iff.mp ha
      have hdot : f2Dot (P.nodes ⟨_, hu⟩).query x = b := of_decide_eq_true hb
      rw [P.evalAt_inner hu x]
      subst hc
      rw [hdot]
      exact ih hrest

/-- Two paths from `u` ending at mutually unreachable vertices (`v₁ = v₂` or antichain) cannot
both accept `x` unless they reach the same vertex along the exact same edge list. -/
theorem bpPath_accepts_disjoint_of_not_reach {n : Nat} {P : LinearBP n} {u v₁ v₂ : Nat}
    (p₁ : BPPath P u v₁) (p₂ : BPPath P u v₂)
    (hanti : v₁ ≠ v₂ → ¬ CanReach P v₁ v₂ ∧ ¬ CanReach P v₂ v₁)
    (x : Assignment n) (h1 : p₁.accepts x = true) (h2 : p₂.accepts x = true) :
    v₁ = v₂ ∧ p₁.edges = p₂.edges := by
  induction p₁ generalizing v₂ with
  | nil v hv =>
      have hv_eq : v = v₂ := by
        by_contra hne
        exact (hanti hne).1 ⟨p₂⟩
      subst hv_eq
      cases p₂ with
      | nil _ _ => exact ⟨rfl, rfl⟩
      | cons hu₂ b₂ hc₂ rest₂ =>
          have hgt := P.child_gt ⟨v, hu₂⟩ b₂
          have hle := rest₂.start_le_end
          dsimp only at hgt
          rw [hc₂] at hgt
          omega
  | @cons u_src w₁ v₁ hu₁ b₁ hc₁ rest₁ ih =>
      cases p₂ with
      | nil _ _ =>
          have hveq : v₁ = u_src := by
            by_contra hne
            exact (hanti hne).2 ⟨.cons hu₁ b₁ hc₁ rest₁⟩
          have hgt := P.child_gt ⟨u_src, hu₁⟩ b₁
          have hle := rest₁.start_le_end
          dsimp only at hgt
          rw [hc₁] at hgt
          omega
      | cons hu₂ b₂ hc₂ rest₂ =>
          dsimp only [BPPath.accepts] at h1 h2
          obtain ⟨hb1, hr1⟩ := Bool.and_eq_true_iff.mp h1
          obtain ⟨hb2, hr2⟩ := Bool.and_eq_true_iff.mp h2
          have hbeq : b₁ = b₂ := (of_decide_eq_true hb1).symm.trans (of_decide_eq_true hb2)
          subst hbeq
          cases hc₁
          cases hc₂
          obtain ⟨hveq, hedge⟩ := ih rest₂ hanti hr1 hr2
          exact ⟨hveq, by simp [BPPath.edges, hedge]⟩

/-- Two distinct `BPPath`s with identical endpoints cannot both accept the same assignment `x`. -/
theorem bpPath_accepts_disjoint_of_edges_ne {n : Nat} {P : LinearBP n} {u v : Nat}
    (p₁ p₂ : BPPath P u v) (hne : p₁.edges ≠ p₂.edges)
    (x : Assignment n) (h1 : p₁.accepts x = true) (h2 : p₂.accepts x = true) : False :=
  hne (bpPath_accepts_disjoint_of_not_reach p₁ p₂ (fun h => False.elim (h rfl)) x h1 h2).2

/-- Trace the canonical root-to-sink path of `x` starting from `u < P.size`. -/
def tracePathToSink {n : Nat} (P : LinearBP n) (u : Nat) (hu : u < P.size)
    (x : Assignment n) :
    Σ s : Nat, { p : BPPath P u s //
      ∃ (hge : P.numInner ≤ s) (hs : s < P.size), p.accepts x = true ∧
      P.evalAt u hu x = P.sinkLabel ⟨s - P.numInner, by dsimp only [LinearBP.size] at hs; omega⟩ } :=
  if h : u < P.numInner then
    let b := f2Dot (P.nodes ⟨u, h⟩).query x
    have hlt : P.child ⟨u, h⟩ b < P.size := P.child_lt ⟨u, h⟩ b
    let res := tracePathToSink P (P.child ⟨u, h⟩ b) hlt x
    ⟨res.1, .cons h b rfl res.2.1, res.2.2.1, res.2.2.2.1, by
      dsimp only [BPPath.accepts]
      rw [decide_eq_true rfl, Bool.true_and]
      exact res.2.2.2.2.1, by
      rw [P.evalAt_inner h x]
      exact res.2.2.2.2.2⟩
  else
    ⟨u, .nil u hu, Nat.le_of_not_lt h, hu, rfl, P.evalAt_sink hu (Nat.le_of_not_lt h) x⟩
termination_by P.size - u
decreasing_by
  have hgt := P.child_gt ⟨u, h⟩ (f2Dot (P.nodes ⟨u, h⟩).query x)
  have hlt := P.child_lt ⟨u, h⟩ (f2Dot (P.nodes ⟨u, h⟩).query x)
  dsimp only [LinearBP.size] at *
  omega

/-- Trace at most `d` steps from `u < P.size` on `x`, stopping early only if a sink is hit. -/
def tracePrefixBounded {n : Nat} (P : LinearBP n) (d u : Nat) (hu : u < P.size)
    (x : Assignment n) :
    Σ v : Nat, { p : BPPath P u v //
      p.length ≤ d ∧ p.accepts x = true ∧ (p.length < d → P.numInner ≤ v) } :=
  Nat.rec
    (motive := fun k => ∀ (w : Nat), w < P.size →
      Σ v : Nat, { p : BPPath P w v //
        p.length ≤ k ∧ p.accepts x = true ∧ (p.length < k → P.numInner ≤ v) })
    (fun w hw => ⟨w, .nil w hw, Nat.le_refl 0, rfl, fun h =>
      False.elim (Nat.not_lt_zero _ h)⟩)
    (fun _ ih w hw =>
      if h : w < P.numInner then
        let b := f2Dot (P.nodes ⟨w, h⟩).query x
        let recRes := ih (P.child ⟨w, h⟩ b) (P.child_lt ⟨w, h⟩ b)
        ⟨recRes.1, .cons h b rfl recRes.2.1, by
          simp only [BPPath.length]; exact Nat.add_le_add_right recRes.2.2.1 1, by
          dsimp only [BPPath.accepts]; rw [decide_eq_true rfl, Bool.true_and]
          exact recRes.2.2.2.1, fun hlt => recRes.2.2.2.2 (by simp only [BPPath.length] at hlt; omega)⟩
      else
        ⟨w, .nil w hw, Nat.zero_le _, rfl, fun _ => Nat.le_of_not_lt h⟩)
    d u hu

/-- Set of linear-form vectors queried on any root-to-`v` path before reaching `v`. -/
def PreQueries {n : Nat} (P : LinearBP n) (v : Nat) : Set (Fin n → ZMod 2) :=
  { w | ∃ (u : Fin P.numInner) (b : Bool),
      CanReach P 0 u.val ∧ CanReach P (P.child u b) v ∧ w = vecZMod (P.nodes u).query }

/-- Subspace `Pre(v)` spanned by all linear forms appearing on paths from the root to `v`. -/
def PreSubspace {n : Nat} (P : LinearBP n) (v : Nat) : LinearSubspace n :=
  Submodule.span (ZMod 2) (PreQueries P v)

/-- Set of linear-form vectors queried at or below `v` in `P`. -/
def PostQueries {n : Nat} (P : LinearBP n) (v : Nat) : Set (Fin n → ZMod 2) :=
  { w | ∃ u : Fin P.numInner, CanReach P v u.val ∧ w = vecZMod (P.nodes u).query }

/-- Subspace `Post(v)` spanned by all queries in the subprogram rooted at `v`. -/
def PostSubspace {n : Nat} (P : LinearBP n) (v : Nat) : LinearSubspace n :=
  Submodule.span (ZMod 2) (PostQueries P v)

/-- Set of effective downstream queries at or below `v` (nodes with `child0 ≠ child1`), excluding
degenerate multipath nodes whose two outgoing edges are identical. -/
def EffPostQueries {n : Nat} (P : LinearBP n) (v : Nat) : Set (Fin n → ZMod 2) :=
  { w | ∃ u : Fin P.numInner,
      CanReach P v u.val ∧ (P.nodes u).child0 ≠ (P.nodes u).child1 ∧
      w = vecZMod (P.nodes u).query }

/-- Effective downstream query subspace `EffPost(v)` (span of `EffPostQueries P v`). -/
def EffPostSubspace {n : Nat} (P : LinearBP n) (v : Nat) : LinearSubspace n :=
  Submodule.span (ZMod 2) (EffPostQueries P v)

/-- At the root `0`, `PreSubspace P 0 = ⊥`. -/
@[simp] theorem preSubspace_root {n : Nat} (P : LinearBP n) : PreSubspace P 0 = ⊥ := by
  have hzero : PreQueries P 0 = ∅ := by
    ext w
    dsimp only [PreQueries]
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro u b ⟨_, hreach, _⟩
    have hle := hreach.le_and_lt.1
    have hgt := P.child_gt u b
    omega
  dsimp only [PreSubspace]
  rw [hzero, Submodule.span_empty]

/-- At any sink `s ≥ P.numInner`, `PostSubspace P s = ⊥`. -/
theorem postSubspace_sink {n : Nat} (P : LinearBP n) {s : Nat} (hs : P.numInner ≤ s) :
    PostSubspace P s = ⊥ := by
  have hemp : PostQueries P s = ∅ := by
    ext w
    dsimp only [PostQueries]
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro u ⟨hreach, _⟩
    have hle := hreach.le_and_lt.1
    have hu := u.isLt
    omega
  dsimp only [PostSubspace]
  rw [hemp, Submodule.span_empty]

/-- Always `EffPostSubspace P v ≤ PostSubspace P v`. -/
theorem effPostSubspace_le_postSubspace {n : Nat} (P : LinearBP n) (v : Nat) :
    EffPostSubspace P v ≤ PostSubspace P v :=
  Submodule.span_mono fun _ ⟨u, hr, _, hw⟩ => ⟨u, hr, hw⟩

/-- At any sink `s ≥ P.numInner`, `EffPostSubspace P s = ⊥`. -/
theorem effPostSubspace_sink {n : Nat} (P : LinearBP n) {s : Nat} (hs : P.numInner ≤ s) :
    EffPostSubspace P s = ⊥ :=
  le_bot_iff.mp ((effPostSubspace_le_postSubspace P s).trans (le_of_eq (postSubspace_sink P hs)))

/-- Edge monotonicity of `PreSubspace`: along a reachable edge `u →_b w`,
`PreSubspace P u ⊔ span{q_u} ≤ PreSubspace P w`. -/
theorem preSubspace_edge_le {n : Nat} (P : LinearBP n) {u : Fin P.numInner}
    (hu : CanReach P 0 u.val) (b : Bool) :
    PreSubspace P u.val ⊔ Submodule.span (ZMod 2) {vecZMod (P.nodes u).query} ≤
      PreSubspace P (P.child u b) := by
  refine sup_le (Submodule.span_mono ?_) ?_
  · rintro z ⟨u', b', hu', hreach, rfl⟩
    exact ⟨u', b', hu', hreach.trans (.step u.isLt b rfl), rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨u, b, hu, .refl P (P.child_lt u b), rfl⟩

/-- Monotonicity of `PreSubspace` along any directed path `p : BPPath P u v` from a reachable `u`. -/
theorem preSubspace_le_of_reach {n : Nat} (P : LinearBP n) {u v : Nat}
    (_hu : CanReach P 0 u) (huv : CanReach P u v) : PreSubspace P u ≤ PreSubspace P v :=
  Submodule.span_mono fun _ ⟨u', b', hu', hreach, hw⟩ =>
    ⟨u', b', hu', hreach.trans huv, hw⟩

/-- Anti-monotonicity of `PostSubspace` along reachable vertices. -/
theorem postSubspace_anti_of_reach {n : Nat} (P : LinearBP n) {u v : Nat}
    (huv : CanReach P u v) : PostSubspace P v ≤ PostSubspace P u :=
  Submodule.span_mono fun _ ⟨w, hr, hw⟩ => ⟨w, huv.trans hr, hw⟩

/-- Anti-monotonicity of `EffPostSubspace` along reachable vertices. -/
theorem effPostSubspace_anti_of_reach {n : Nat} (P : LinearBP n) {u v : Nat}
    (huv : CanReach P u v) : EffPostSubspace P v ≤ EffPostSubspace P u :=
  Submodule.span_mono fun _ ⟨w, hr, hne, hw⟩ => ⟨w, huv.trans hr, hne, hw⟩

/-- For every path `p : BPPath P u v` from a reachable `u`,
`PreSubspace P u ⊔ p.querySpan ≤ PreSubspace P v`. -/
theorem preSubspace_sup_bpPath_querySpan_le {n : Nat} {P : LinearBP n} {u v : Nat}
    (hu : CanReach P 0 u) (p : BPPath P u v) :
    PreSubspace P u ⊔ p.querySpan ≤ PreSubspace P v := by
  induction p with
  | nil _ _ =>
      dsimp only [BPPath.querySpan, BPPath.queries]
      have hemp : { w : Fin n → ZMod 2 | ∃ q ∈ ([] : List (Assignment n)), w = vecZMod q } = ∅ := by
        ext; simp
      rw [hemp, Submodule.span_empty, sup_bot_eq]
  | @cons u_src w v_end hu_in b hc rest ih =>
      have hw : CanReach P 0 w := hu.trans (.step hu_in b hc)
      have h1 := preSubspace_edge_le P (u := ⟨u_src, hu_in⟩) hu b
      rw [hc] at h1
      have h2 := ih hw
      have hq : BPPath.querySpan (.cons hu_in b hc rest) =
          Submodule.span (ZMod 2) {vecZMod (P.nodes ⟨u_src, hu_in⟩).query} ⊔ rest.querySpan := by
        dsimp only [BPPath.querySpan, BPPath.queries]
        have hset : { z | ∃ r ∈ (P.nodes ⟨u_src, hu_in⟩).query :: rest.queries, z = vecZMod r } =
            {vecZMod (P.nodes ⟨u_src, hu_in⟩).query} ∪
            { z | ∃ r ∈ rest.queries, z = vecZMod r } := by
          ext z; simp [eq_comm]
        rw [hset, Submodule.span_union]
      rw [hq, ← sup_assoc]
      exact sup_le ((h1.trans le_sup_left).trans h2) (le_sup_right.trans h2)

/-- Every root-to-`v` path's query span is contained in `PreSubspace P v`. -/
theorem bpPath_querySpan_le_preSubspace {n : Nat} {P : LinearBP n} {v : Nat}
    (p : BPPath P 0 v) : p.querySpan ≤ PreSubspace P v := by
  have h := preSubspace_sup_bpPath_querySpan_le (.refl P P.nonempty) p
  rw [preSubspace_root, bot_sup_eq] at h
  exact h

private theorem evalAt_congr {n : Nat} (P : LinearBP n) {v₁ v₂ : Nat}
    (hv₁ : v₁ < P.size) (hv₂ : v₂ < P.size) (heq : v₁ = v₂) (x : Assignment n) :
    P.evalAt v₁ hv₁ x = P.evalAt v₂ hv₂ x := by
  subst heq; rfl

/-- Shifting an assignment by any vector `b` annihilated by `EffPostSubspace P v` leaves `evalAt v`
completely invariant. -/
theorem effEval_invariant_of_orthComp_effPost {n : Nat} (P : LinearBP n) (v : Nat) (hv : v < P.size)
    {b : Assignment n} (hb : vecZMod b ∈ orthComp (EffPostSubspace P v)) (x : Assignment n) :
    P.evalAt v hv (vecXor x b) = P.evalAt v hv x := by
  by_cases h : v < P.numInner
  · rw [P.evalAt_inner h (vecXor x b), P.evalAt_inner h x]
    set q := (P.nodes ⟨v, h⟩).query
    have hchild_eq :
        P.child ⟨v, h⟩ (f2Dot q (vecXor x b)) = P.child ⟨v, h⟩ (f2Dot q x) := by
      by_cases heq : (P.nodes ⟨v, h⟩).child0 = (P.nodes ⟨v, h⟩).child1
      · cases f2Dot q (vecXor x b) <;> cases f2Dot q x <;> simp [LinearBP.child, heq]
      · have hq_mem : vecZMod q ∈ EffPostSubspace P v :=
          Submodule.subset_span ⟨⟨v, h⟩, .refl P hv, heq, rfl⟩
        have hdot0 : vecZMod q ⬝ᵥ vecZMod b = 0 := by
          rw [dotProduct_comm]
          exact hb _ hq_mem
        have hfb : f2Dot q b = false := (f2Dot_eq_false_iff_dot q b).mpr hdot0
        rw [f2Dot_xor_right, hfb, Bool.xor_false]
    have hlt := P.child_lt ⟨v, h⟩ (f2Dot q x)
    have hgt := P.child_gt ⟨v, h⟩ (f2Dot q x)
    rw [evalAt_congr P _ hlt hchild_eq]
    have hb' : vecZMod b ∈ orthComp (EffPostSubspace P (P.child ⟨v, h⟩ (f2Dot q x))) := by
      intro w hw
      exact hb w (effPostSubspace_anti_of_reach P (.step h (f2Dot q x) rfl) hw)
    exact effEval_invariant_of_orthComp_effPost P (P.child ⟨v, h⟩ (f2Dot q x)) hlt hb' x
  · rw [P.evalAt_sink hv (Nat.le_of_not_lt h), P.evalAt_sink hv (Nat.le_of_not_lt h)]
termination_by P.size - v
decreasing_by
  have hgt := P.child_gt ⟨v, h⟩ (f2Dot (P.nodes ⟨v, h⟩).query x)
  have hlt := P.child_lt ⟨v, h⟩ (f2Dot (P.nodes ⟨v, h⟩).query x)
  dsimp only [LinearBP.size] at *
  omega

/-- **Definition 1a (Weakly Read-Once Linear BP):** every reachable inner node queries a linear
form outside `Pre(v)`. -/
def IsWeaklyReadOnce {n : Nat} (P : LinearBP n) : Prop :=
  ∀ v : Fin P.numInner, CanReach P 0 v.val → vecZMod (P.nodes v).query ∉ PreSubspace P v.val

/-- **Definition 1b (Strongly Read-Once Linear BP):** every reachable inner node queries a nonzero
linear form and satisfies `Pre(v) ⊓ Post(v) = ⊥`. -/
def IsStronglyReadOnce {n : Nat} (P : LinearBP n) : Prop :=
  (∀ v : Fin P.numInner, CanReach P 0 v.val → (P.nodes v).query ≠ vecZero n) ∧
  (∀ v : Fin P.numInner, CanReach P 0 v.val → PreSubspace P v.val ⊓ PostSubspace P v.val = ⊥)

/-- Every strongly read-once linear branching program is weakly read-once. -/
theorem isStronglyReadOnce_to_weaklyReadOnce {n : Nat} {P : LinearBP n}
    (hs : IsStronglyReadOnce P) : IsWeaklyReadOnce P := by
  intro v hv hmem
  have hq0 : (P.nodes v).query ≠ vecZero n := hs.1 v hv
  have hpost : vecZMod (P.nodes v).query ∈ PostSubspace P v.val :=
    Submodule.subset_span ⟨v, .refl P (Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)), rfl⟩
  have hinf : vecZMod (P.nodes v).query ∈ PreSubspace P v.val ⊓ PostSubspace P v.val :=
    ⟨hmem, hpost⟩
  rw [hs.2 v hv, Submodule.mem_bot] at hinf
  apply hq0
  apply vecZMod_injective
  rw [vecZMod_zero]
  exact hinf

/-- In a strongly read-once program, `Pre(v) ⊓ Post(v) = ⊥` holds at every reachable vertex
(including sinks). -/
theorem stronglyRO_pre_inf_post_eq_bot {n : Nat} {P : LinearBP n} (hs : IsStronglyReadOnce P)
    {v : Nat} (hv : CanReach P 0 v) : PreSubspace P v ⊓ PostSubspace P v = ⊥ := by
  by_cases hin : v < P.numInner
  · exact hs.2 ⟨v, hin⟩ hv
  · rw [postSubspace_sink P (Nat.le_of_not_lt hin), inf_bot_eq]

private theorem get_append_last {α : Type*} :
    ∀ (qs : List α) (q : α) (i : Fin (qs ++ [q]).length),
      i.val = qs.length → List.get (qs ++ [q]) i = q
  | [], _, ⟨0, _⟩, _ => rfl
  | _ :: qs, q, ⟨i + 1, hi⟩, heq => by
      have heq' : i = qs.length := by simp at heq; omega
      exact get_append_last qs q ⟨i, by simp at hi ⊢; omega⟩ heq'

private theorem linearIndependent_append_singleton {n : Nat}
    {qs qs' : List (Assignment n)} {q : Assignment n} (hqs' : qs' = qs ++ [q])
    (hli : LinearIndependent (ZMod 2) (fun i : Fin qs.length => vecZMod (qs[i])))
    (hq : vecZMod q ∉ Submodule.span (ZMod 2) { w | ∃ r ∈ qs, w = vecZMod r }) :
    LinearIndependent (ZMod 2) (fun i : Fin qs'.length => vecZMod (qs'[i])) := by
  subst hqs'
  have haux : LinearIndependent (ZMod 2) (fun j : Fin (qs.length + 1) =>
      vecZMod (if hj : j.val < qs.length then qs[j.val] else q)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc i
    have hsum : (∑ j : Fin (qs.length + 1),
          c j • vecZMod (if hj : j.val < qs.length then qs[j.val] else q)) =
        (∑ j : Fin qs.length, c j.castSucc • vecZMod (qs[j])) +
        c (Fin.last qs.length) • vecZMod q := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [Fin.val_castSucc, j.isLt]
      · simp
    rw [hsum] at hc
    have hprev_mem : (∑ j : Fin qs.length, c j.castSucc • vecZMod (qs[j])) ∈
        Submodule.span (ZMod 2) { w | ∃ r ∈ qs, w = vecZMod r } := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨qs[j], List.getElem_mem j.isLt, rfl⟩
    have hcq_mem : c (Fin.last qs.length) • vecZMod q ∈
        Submodule.span (ZMod 2) { w | ∃ r ∈ qs, w = vecZMod r } := by
      have heq : c (Fin.last qs.length) • vecZMod q =
          -(∑ j : Fin qs.length, c j.castSucc • vecZMod (qs[j])) :=
        eq_neg_of_add_eq_zero_right hc
      rw [heq]
      exact Submodule.neg_mem _ hprev_mem
    have hclast : c (Fin.last qs.length) = 0 := by
      rcases zmod2_eq_one_or_zero (c (Fin.last qs.length)) with h0 | h1
      · exact h0
      · rw [h1, one_smul] at hcq_mem
        exact False.elim (hq hcq_mem)
    rw [hclast, zero_smul, add_zero] at hc
    by_cases hi : i.val < qs.length
    · have hzero := hli (fun j : Fin qs.length => c j.castSucc) hc ⟨i.val, hi⟩
      exact hzero
    · have hieq : i = Fin.last qs.length := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hieq, hclast]
  let e : Fin (qs ++ [q]).length ≃ Fin (qs.length + 1) :=
    Fin.castOrderIso (by simp) |>.toEquiv
  let xs : List (Assignment n) := qs ++ [q]
  have heq : (fun i : Fin xs.length => vecZMod (xs[i])) =
      (fun j : Fin (qs.length + 1) =>
        vecZMod (if hj : j.val < qs.length then qs[j.val] else q)) ∘ e := by
    funext i
    dsimp only [Function.comp_apply, e]
    split_ifs with hi
    · exact congrArg vecZMod (List.getElem_append_left hi)
    · have hi_lt := i.isLt
      have hi_len : xs.length = qs.length + 1 := by dsimp only [xs]; simp
      have hi_not : ¬ i.val < qs.length := by simpa [e] using hi
      have hi_eq : i.val = qs.length := by omega
      have hget : xs[i] = q := by
        simpa [xs, List.get_eq_getElem] using get_append_last qs q i hi_eq
      exact congrArg vecZMod hget
  exact (show LinearIndependent (ZMod 2) (fun i : Fin xs.length => vecZMod (xs[i])) from by
    rw [heq]; exact haux.comp e e.injective)

private theorem bpPath_split_last {n : Nat} {P : LinearBP n} :
    ∀ {u v : Nat} (p : BPPath P u v) {l : Nat}, p.length = l + 1 →
      ∃ (w : Nat) (hw : w < P.numInner) (b : Bool),
        P.child ⟨w, hw⟩ b = v ∧
        ∃ (pref : BPPath P u w),
          pref.length = l ∧
          p.queries = pref.queries ++ [(P.nodes ⟨w, hw⟩).query] ∧
          p.querySpan = pref.querySpan ⊔ Submodule.span (ZMod 2) {vecZMod (P.nodes ⟨w, hw⟩).query} := by
  intro u v p
  induction p with
  | nil _ _ =>
      intro l hl
      simp [BPPath.length] at hl
  | @cons u_src w_mid v_end hu b hc rest ih =>
      intro l hl
      dsimp only [BPPath.length] at hl
      have hl_eq : rest.length = l := by omega
      cases rest with
      | nil v' hv' =>
          have hl0 : l = 0 := by simpa [BPPath.length] using hl_eq.symm
          subst hl0
          refine ⟨u_src, hu, b, hc, .nil u_src (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)),
            rfl, rfl, ?_⟩
          dsimp only [BPPath.querySpan, BPPath.queries]
          have hbot : { z : Fin n → ZMod 2 |
              ∃ q ∈ ([] : List (Assignment n)), z = vecZMod q } = ∅ := by ext; simp
          have h1 : { z : Fin n → ZMod 2 |
              ∃ q ∈ [(P.nodes ⟨u_src, hu⟩).query], z = vecZMod q } =
              {vecZMod (P.nodes ⟨u_src, hu⟩).query} := by ext; simp
          rw [hbot, Submodule.span_empty, bot_sup_eq, h1]
      | cons hu' b' hc' rest' =>
          obtain ⟨w_last, hw_last, b_last, hc_last, pref', hlen', hq', hsp'⟩ :=
            ih (l := rest'.length) rfl
          have hlen_l : pref'.length + 1 = l := by
            dsimp only [BPPath.length] at hl_eq; omega
          refine ⟨w_last, hw_last, b_last, hc_last, .cons hu b hc pref', hlen_l, ?_, ?_⟩
          · show (P.nodes ⟨u_src, hu⟩).query :: (BPPath.cons hu' b' hc' rest').queries =
                (P.nodes ⟨u_src, hu⟩).query :: pref'.queries ++ [(P.nodes ⟨w_last, hw_last⟩).query]
            rw [hq']; rfl
          · have hset : { z : Fin n → ZMod 2 |
                ∃ q ∈ (P.nodes ⟨u_src, hu⟩).query :: (BPPath.cons hu' b' hc' rest').queries,
                z = vecZMod q } =
                {vecZMod (P.nodes ⟨u_src, hu⟩).query} ∪
                { z | ∃ q ∈ (BPPath.cons hu' b' hc' rest').queries, z = vecZMod q } := by
              ext z; simp [eq_comm]
            have hset2 : { z : Fin n → ZMod 2 |
                ∃ q ∈ (P.nodes ⟨u_src, hu⟩).query :: pref'.queries, z = vecZMod q } =
                {vecZMod (P.nodes ⟨u_src, hu⟩).query} ∪
                { z | ∃ q ∈ pref'.queries, z = vecZMod q } := by
              ext z; simp [eq_comm]
            change Submodule.span (ZMod 2) { z | ∃ q ∈ (P.nodes ⟨u_src, hu⟩).query ::
                (BPPath.cons hu' b' hc' rest').queries, z = vecZMod q } = _
            rw [hset, Submodule.span_union]
            change Submodule.span (ZMod 2) {vecZMod (P.nodes ⟨u_src, hu⟩).query} ⊔
                (BPPath.cons hu' b' hc' rest').querySpan = _
            rw [hsp']
            dsimp only [BPPath.querySpan, BPPath.queries]
            rw [hset2, Submodule.span_union, sup_assoc]

/-- In a weakly read-once linear BP, the queries along any root-to-`v` path are linearly
independent over `𝔽₂`, and hence the path length is at most `n`. -/
theorem weaklyReadOnce_path_linearIndependent {n : Nat} {P : LinearBP n}
    (hw : IsWeaklyReadOnce P) {v : Nat} (p : BPPath P 0 v) :
    LinearIndependent (ZMod 2) (fun i : Fin p.queries.length => vecZMod (p.queries[i])) ∧
    p.length ≤ n := by
  have haux : ∀ (l : Nat) (w : Nat) (q : BPPath P 0 w), q.length = l →
      LinearIndependent (ZMod 2) (fun i : Fin q.queries.length => vecZMod (q.queries[i])) := by
    intro l
    induction l with
    | zero =>
        intro w q hl
        cases q with
        | nil _ _ =>
            simp only [BPPath.queries, List.length_nil]
            exact linearIndependent_empty_type
        | cons _ _ _ rest => simp [BPPath.length] at hl
    | succ l ih =>
        intro w q hl
        obtain ⟨u, hu, b, hc, pref, hlen, hq, _⟩ := bpPath_split_last q hl
        have hli_pref := ih u pref hlen
        have hreach : CanReach P 0 u := ⟨pref⟩
        have hnot_pre : vecZMod (P.nodes ⟨u, hu⟩).query ∉ PreSubspace P u :=
          hw ⟨u, hu⟩ hreach
        have hnot_span : vecZMod (P.nodes ⟨u, hu⟩).query ∉ pref.querySpan :=
          fun hmem => hnot_pre (bpPath_querySpan_le_preSubspace pref hmem)
        exact linearIndependent_append_singleton hq hli_pref hnot_span
  have hli := haux p.length v p rfl
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  rw [p.queries_length_eq] at hcard
  exact ⟨hli, hcard⟩

/-- **Canonical Coset Shift (`Definition 3` algebraic core):**
whenever `Q ⊓ R = ⊥`, any point `x₀` admits a shift `b` vanishing on `R` (`vecZMod b ∈ R^⊥`)
and agreeing with `x₀` on `Q` (`vecZMod x₀ - vecZMod b ∈ Q^⊥`). -/
theorem canonical_coset_shift_exists {n : Nat} (Q R : LinearSubspace n) (hQR : Q ⊓ R = ⊥)
    (x₀ : Assignment n) :
    ∃ b : Assignment n, vecZMod b ∈ orthComp R ∧ vecZMod x₀ - vecZMod b ∈ orthComp Q := by
  obtain ⟨C, hC⟩ := (Q ⊔ R).exists_isCompl
  let R' : LinearSubspace n := R ⊔ C
  have hR_le : R ≤ R' := le_sup_left
  have hQR'_compl : IsCompl Q R' := by
    constructor
    · rw [disjoint_iff]
      ext z
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hzQ, hzR'⟩
        rcases Submodule.mem_sup.mp hzR' with ⟨r, hr, c, hc, rfl⟩
        have hc_in : c ∈ (Q ⊔ R) ⊓ C := by
          refine ⟨?_, hc⟩
          have hceq : c = (r + c) - r := by simp
          rw [hceq]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hzQ) (Submodule.mem_sup_right hr)
        rw [hC.disjoint.eq_bot, Submodule.mem_bot] at hc_in
        rw [hc_in, add_zero] at hzQ ⊢
        have hr_in : r ∈ Q ⊓ R := ⟨hzQ, hr⟩
        rw [hQR, Submodule.mem_bot] at hr_in
        exact hr_in
      · rintro rfl
        exact ⟨Q.zero_mem, R'.zero_mem⟩
    · rw [codisjoint_iff]
      rw [eq_top_iff]
      intro z _
      have hz_top : z ∈ (Q ⊔ R) ⊔ C := by
        rw [hC.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hz_top with ⟨qr, hqr, c, hc, rfl⟩
      rcases Submodule.mem_sup.mp hqr with ⟨q, hq, r, hr, rfl⟩
      rw [add_assoc]
      exact Submodule.add_mem_sup hq (Submodule.add_mem_sup hr hc)
  let proj : (Fin n → ZMod 2) →ₗ[ZMod 2] Q :=
    LinearMap.fst (ZMod 2) Q R' ∘ₗ (Q.prodEquivOfIsCompl R' hQR'_compl).symm.toLinearMap
  let evalX0 : Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun q => q.1 ⬝ᵥ vecZMod x₀
      map_add' := fun a b => add_dotProduct a.1 b.1 _
      map_smul' := fun c a => smul_dotProduct c a.1 _ }
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := evalX0.comp proj
  let w : Fin n → ZMod 2 := (dotDualEquiv n).symm ψ
  refine ⟨zmodToVec w, ?_, ?_⟩
  · intro r hr
    have hdot : r ⬝ᵥ vecZMod (zmodToVec w) = ψ r := by
      rw [vecZMod_zmodToVec, dotProduct_comm]
      have hw : dotDualEquiv n w = ψ := (dotDualEquiv n).apply_symm_apply ψ
      exact LinearMap.congr_fun hw r
    rw [dotProduct_comm, hdot]
    have hp : (Q.prodEquivOfIsCompl R' hQR'_compl).symm r = (0, ⟨r, hR_le hr⟩) := by
      apply (Q.prodEquivOfIsCompl R' hQR'_compl).injective
      rw [(Q.prodEquivOfIsCompl R' hQR'_compl).apply_symm_apply]
      simp
    dsimp only [ψ, LinearMap.comp_apply, proj, evalX0, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_coe, LinearMap.fst_apply]
    rw [hp]
    simp
  · intro q hq
    have hdot : q ⬝ᵥ vecZMod (zmodToVec w) = ψ q := by
      rw [vecZMod_zmodToVec, dotProduct_comm]
      have hw : dotDualEquiv n w = ψ := (dotDualEquiv n).apply_symm_apply ψ
      exact LinearMap.congr_fun hw q
    rw [dotProduct_comm, dotProduct_sub, hdot]
    have hp : (Q.prodEquivOfIsCompl R' hQR'_compl).symm q = (⟨q, hq⟩, 0) := by
      apply (Q.prodEquivOfIsCompl R' hQR'_compl).injective
      rw [(Q.prodEquivOfIsCompl R' hQR'_compl).apply_symm_apply]
      simp
    dsimp only [ψ, LinearMap.comp_apply, proj, evalX0, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_coe, LinearMap.fst_apply]
    rw [hp]
    dsimp only
    rw [dotProduct_comm, sub_self]

private theorem bpPath_dot_sub_zero_of_accepts {n : Nat} {P : LinearBP n} {x x₀ : Assignment n} :
    ∀ {u v : Nat} (q : BPPath P u v),
      q.accepts x = true → q.accepts x₀ = true →
      ∀ r ∈ q.queries, vecZMod r ⬝ᵥ (vecZMod x - vecZMod x₀) = 0
  | _, _, .nil _ _, _, _, _, hr => by cases hr
  | _, _, .cons hu _ _ rest, hqx, hqx0, r, hr => by
      dsimp only [BPPath.accepts] at hqx hqx0
      obtain ⟨hb1, hr1⟩ := Bool.and_eq_true_iff.mp hqx
      obtain ⟨hb2, hr2⟩ := Bool.and_eq_true_iff.mp hqx0
      rcases List.mem_cons.mp hr with rfl | hmem
      · have hdot : f2Dot (P.nodes ⟨_, hu⟩).query x = f2Dot (P.nodes ⟨_, hu⟩).query x₀ :=
          (of_decide_eq_true hb1).trans (of_decide_eq_true hb2).symm
        rw [dotProduct_sub]
        rcases h0 : f2Dot (P.nodes ⟨_, hu⟩).query x₀ with _ | _
        · have hx' := hdot.trans h0
          rw [(f2Dot_eq_false_iff_dot _ _).mp hx', (f2Dot_eq_false_iff_dot _ _).mp h0, sub_self]
        · have hx' := hdot.trans h0
          rw [(f2Dot_eq_true_iff_dot _ _).mp hx', (f2Dot_eq_true_iff_dot _ _).mp h0, sub_self]
      · exact bpPath_dot_sub_zero_of_accepts rest hr1 hr2 r hmem

private theorem bpPath_accepts_of_dot_sub_zero {n : Nat} {P : LinearBP n} {x x₀ : Assignment n} :
    ∀ {u v : Nat} (q : BPPath P u v),
      q.accepts x₀ = true →
      (∀ r ∈ q.queries, vecZMod r ⬝ᵥ (vecZMod x - vecZMod x₀) = 0) →
      q.accepts x = true
  | _, _, .nil _ _, _, _ => rfl
  | _, _, .cons hu _ _ rest, hqx0, hzero => by
      dsimp only [BPPath.accepts] at hqx0 ⊢
      obtain ⟨hb0, hr0⟩ := Bool.and_eq_true_iff.mp hqx0
      have hzd := hzero _ List.mem_cons_self
      rw [dotProduct_sub, sub_eq_zero] at hzd
      have hfeq : f2Dot (P.nodes ⟨_, hu⟩).query x = f2Dot (P.nodes ⟨_, hu⟩).query x₀ := by
        dsimp only [f2Dot]; rw [hzd]
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hfeq.trans (of_decide_eq_true hb0),
        bpPath_accepts_of_dot_sub_zero rest hr0 fun r hr => hzero r (List.mem_cons_of_mem _ hr)⟩

/-- **Canonical Affine Subspace (`Definition 3`):**
For any path `p : BPPath P 0 v` accepted by `x₀` whose query span is disjoint from `R` (e.g.
`R = PostSubspace P v` for strongly read-once or `R = EffPostSubspace P v` for downstream-
orthogonal programs), there exists a canonical shift `b` vanishing on `R` such that
`p` accepts `x` iff `x ⊕ b ∈ orthComp p.querySpan`. -/
theorem bpPath_canonical_rep {n : Nat} {P : LinearBP n} {v : Nat} (p : BPPath P 0 v)
    (R : LinearSubspace n) (hdisj : p.querySpan ⊓ R = ⊥)
    {x₀ : Assignment n} (hx₀ : p.accepts x₀ = true) :
    ∃ b : Assignment n, vecZMod b ∈ orthComp R ∧
      ∀ x : Assignment n, p.accepts x = true ↔ vecZMod (vecXor x b) ∈ orthComp p.querySpan := by
  obtain ⟨b, hbR, hbx⟩ := canonical_coset_shift_exists p.querySpan R hdisj x₀
  refine ⟨b, hbR, fun x => ?_⟩
  have hacc_iff : p.accepts x = true ↔ vecZMod x - vecZMod x₀ ∈ orthComp p.querySpan := by
    constructor
    · intro hx
      rw [mem_orthComp]
      intro w hw
      rw [dotProduct_comm]
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (vecZMod x - vecZMod x₀) = 0)
        (fun _ hz => by
          obtain ⟨r, hr, rfl⟩ := hz
          exact bpPath_dot_sub_zero_of_accepts p hx hx₀ r hr)
        (zero_dotProduct _) (fun _ _ _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
        (fun c _ _ ha => by rw [smul_dotProduct, ha, smul_zero]) hw
    · intro hmem
      exact bpPath_accepts_of_dot_sub_zero p hx₀ fun r hr => by
        have hdot := hmem (vecZMod r) (Submodule.subset_span ⟨r, hr, rfl⟩)
        rwa [dotProduct_comm] at hdot
  rw [hacc_iff]
  have heq : vecZMod (vecXor x b) = (vecZMod x - vecZMod x₀) + (vecZMod x₀ - vecZMod b) := by
    ext i
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [vecZMod_xor, Pi.add_apply]
    rcases zmod2_eq_one_or_zero (vecZMod x i) with h1 | h1 <;>
      rcases zmod2_eq_one_or_zero (vecZMod x₀ i) with h2 | h2 <;>
      rcases zmod2_eq_one_or_zero (vecZMod b i) with h3 | h3 <;>
      simp only [h1, h2, h3] <;> decide
  rw [heq]
  exact ⟨fun h => (orthComp p.querySpan).add_mem h hbx,
    fun h => by
      have h1 : vecZMod x - vecZMod x₀ =
          ((vecZMod x - vecZMod x₀) + (vecZMod x₀ - vecZMod b)) - (vecZMod x₀ - vecZMod b) := by
        abel
      rw [h1]
      exact (orthComp p.querySpan).sub_mem h hbx⟩

/-! ## Section 2: Compiling Parity Decision Trees (`Lemma 4`) -/

/-- Split a complement `W` (`IsCompl Q W`) along a nonzero vector `q ∈ W` into
`Q ⊔ span{q}` and a nested complement `W' ≤ W`. -/
private theorem splitComplementOfMem {n : Nat} {Q W : LinearSubspace n} (hQW : IsCompl Q W)
    {q : Fin n → ZMod 2} (hqW : q ∈ W) (_hq0 : q ≠ 0) :
    ∃ W' : LinearSubspace n, W' ≤ W ∧ IsCompl (Q ⊔ Submodule.span (ZMod 2) {q}) W' := by
  let L : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {⟨q, hqW⟩}
  obtain ⟨W'_sub, h_sub⟩ := L.exists_isCompl
  refine ⟨W'_sub.map W.subtype, fun z hz => by
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hz; exact y.2, ?_⟩
  constructor
  · rw [disjoint_iff]
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hzQ', hzW'⟩
      obtain ⟨y, hy_mem, rfl⟩ := Submodule.mem_map.mp hzW'
      have hyW : y.1 ∈ W := y.2
      rcases Submodule.mem_sup.mp hzQ' with ⟨a, haQ, s, hsL, haeq⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hsL
      have haW : a ∈ W := by
        have heq : a = y.1 - c • q := eq_sub_of_add_eq haeq
        rw [heq]
        exact W.sub_mem hyW (W.smul_mem c hqW)
      have ha0 : a = 0 := by
        have hinf : a ∈ Q ⊓ W := ⟨haQ, haW⟩
        rw [hQW.disjoint.eq_bot, Submodule.mem_bot] at hinf
        exact hinf
      rw [ha0, zero_add] at haeq
      have hyL : y ∈ L := Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext haeq⟩
      have hyinf : y ∈ L ⊓ W'_sub := ⟨hyL, hy_mem⟩
      rw [h_sub.disjoint.eq_bot, Submodule.mem_bot] at hyinf
      exact congrArg Subtype.val hyinf
    · rintro rfl
      exact ⟨(Q ⊔ Submodule.span (ZMod 2) {q}).zero_mem, Submodule.zero_mem _⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hz_top : z ∈ Q ⊔ W := by rw [hQW.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hz_top with ⟨a, haQ, w, hwW, rfl⟩
    have hw_top : (⟨w, hwW⟩ : W) ∈ L ⊔ W'_sub := by rw [h_sub.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hw_top with ⟨l, hlL, y, hyW', hwy⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hlL
    rw [← hc] at hwy
    have hweq : w = c • q + y.1 := by
      have h1 := congrArg Subtype.val hwy.symm
      exact h1
    rw [hweq, ← add_assoc]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup haQ (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))
      (Submodule.mem_map_of_mem hyW')

private theorem exists_coset_point_for_split {n : Nat} {Q W : LinearSubspace n}
    (hQW : IsCompl Q W) {q : Fin n → ZMod 2} (hqW : q ∈ W) (hq0 : q ≠ 0)
    (W' : LinearSubspace n) (_hW'W : W' ≤ W)
    (hQ'W' : IsCompl (Q ⊔ Submodule.span (ZMod 2) {q}) W')
    (x₀ : Fin n → ZMod 2) (b : Bool) :
    ∃ x₁ : Fin n → ZMod 2,
      (∀ r ∈ Q, r ⬝ᵥ x₁ = r ⬝ᵥ x₀) ∧ q ⬝ᵥ x₁ = if b then 1 else 0 := by
  have hq_not_Q : q ∉ Q := fun hmem => by
    have hinf : q ∈ Q ⊓ W := ⟨hmem, hqW⟩
    rw [hQW.disjoint.eq_bot, Submodule.mem_bot] at hinf
    exact hq0 hinf
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, q i₀ ≠ 0 := by
    by_contra hnone
    apply hq0
    ext i
    by_contra hne
    exact hnone ⟨i, hne⟩
  have hqi1 : q i₀ = 1 := by
    rcases zmod2_eq_one_or_zero (q i₀) with h0 | h1
    · exact False.elim (hi₀ h0)
    · exact h1
  let y₀ : Fin n → ZMod 2 := Pi.single i₀ (1 : ZMod 2)
  have hqy₀ : q ⬝ᵥ y₀ = 1 := by
    dsimp only [dotProduct, y₀]
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [Pi.single_apply, hj])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp [hqi1]
  let Q' := Q ⊔ Submodule.span (ZMod 2) {q}
  let pQ' : (Fin n → ZMod 2) →ₗ[ZMod 2] Q' :=
    LinearMap.fst (ZMod 2) Q' W' ∘ₗ (Q'.prodEquivOfIsCompl W' hQ'W').symm.toLinearMap
  let Q_sub : Submodule (ZMod 2) Q' := Q.comap Q'.subtype
  let L_sub : Submodule (ZMod 2) Q' := (Submodule.span (ZMod 2) {q}).comap Q'.subtype
  have hQL_sub : IsCompl Q_sub L_sub := by
    constructor
    · rw [disjoint_iff]; ext ⟨z, hz⟩
      simp only [Submodule.mem_inf, Submodule.mem_bot, Q_sub, L_sub, Submodule.mem_comap,
        Submodule.coe_subtype]
      constructor
      · rintro ⟨hzQ, hzL⟩
        have hinf := inf_span_singleton_eq_bot hq_not_Q
        have hmem : z ∈ Q ⊓ Submodule.span (ZMod 2) {q} := ⟨hzQ, hzL⟩
        rw [hinf, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · intro h0
        have hz0 : z = 0 := congrArg Subtype.val h0
        subst hz0; exact ⟨Q.zero_mem, Submodule.zero_mem _⟩
    · rw [codisjoint_iff, eq_top_iff]; rintro ⟨z, hz⟩ _
      rcases Submodule.mem_sup.mp hz with ⟨a, ha, s, hs, rfl⟩
      exact Submodule.add_mem_sup (show (⟨a, Submodule.mem_sup_left ha⟩ : Q') ∈ Q_sub from ha)
        (show (⟨s, Submodule.mem_sup_right hs⟩ : Q') ∈ L_sub from hs)
  let eQL := (Q_sub.prodEquivOfIsCompl L_sub hQL_sub).symm.toLinearMap
  let evalSplit : Q' →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z => (eQL z).1.1.1 ⬝ᵥ x₀ + (if b then (eQL z).2.1.1 ⬝ᵥ y₀ else 0)
      map_add' := fun u v => by
        simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_dotProduct]
        split_ifs <;> ring
      map_smul' := fun c u => by
        rw [map_smul]
        change ((c • (eQL u).1).1.1 ⬝ᵥ x₀ + if b then (c • (eQL u).2).1.1 ⬝ᵥ y₀ else 0) = _
        simp only [SetLike.val_smul, smul_dotProduct, smul_eq_mul]
        dsimp only [RingHom.id_apply]
        split_ifs <;> ring }
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := evalSplit.comp pQ'
  let x₁ : Fin n → ZMod 2 := (dotDualEquiv n).symm ψ
  refine ⟨x₁, ?_, ?_⟩
  · intro r hr
    have hdot : r ⬝ᵥ x₁ = ψ r := by
      rw [dotProduct_comm]
      exact LinearMap.congr_fun ((dotDualEquiv n).apply_symm_apply ψ) r
    rw [hdot]
    have hrQ' : r ∈ Q' := Submodule.mem_sup_left hr
    have hp : (Q'.prodEquivOfIsCompl W' hQ'W').symm r = (⟨r, hrQ'⟩, 0) := by
      apply (Q'.prodEquivOfIsCompl W' hQ'W').injective
      rw [(Q'.prodEquivOfIsCompl W' hQ'W').apply_symm_apply]; simp
    have he : eQL ⟨r, hrQ'⟩ = (⟨⟨r, hrQ'⟩, hr⟩, 0) := by
      dsimp only [eQL, LinearEquiv.coe_coe]
      apply (Q_sub.prodEquivOfIsCompl L_sub hQL_sub).injective
      rw [(Q_sub.prodEquivOfIsCompl L_sub hQL_sub).apply_symm_apply]; simp
    dsimp only [ψ, LinearMap.comp_apply, pQ', evalSplit, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_coe, LinearMap.fst_apply]
    rw [hp]
    dsimp only
    rw [he]
    split_ifs <;> simp
  · have hdot : q ⬝ᵥ x₁ = ψ q := by
      rw [dotProduct_comm]
      exact LinearMap.congr_fun ((dotDualEquiv n).apply_symm_apply ψ) q
    rw [hdot]
    have hqQ' : q ∈ Q' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have hp : (Q'.prodEquivOfIsCompl W' hQ'W').symm q = (⟨q, hqQ'⟩, 0) := by
      apply (Q'.prodEquivOfIsCompl W' hQ'W').injective
      rw [(Q'.prodEquivOfIsCompl W' hQ'W').apply_symm_apply]; simp
    have he : eQL ⟨q, hqQ'⟩ = (0, ⟨⟨q, hqQ'⟩, Submodule.subset_span (Set.mem_singleton _)⟩) := by
      dsimp only [eQL, LinearEquiv.coe_coe]
      apply (Q_sub.prodEquivOfIsCompl L_sub hQL_sub).injective
      rw [(Q_sub.prodEquivOfIsCompl L_sub hQL_sub).apply_symm_apply]; simp
    dsimp only [ψ, LinearMap.comp_apply, pQ', evalSplit, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_coe, LinearMap.fst_apply]
    rw [hp]
    dsimp only
    rw [he]
    simp only [Submodule.coe_zero, ZeroMemClass.coe_zero, zero_dotProduct, zero_add]
    split_ifs <;> simp [hqy₀]

private inductive SRTree (n : Nat) where
  | leaf (out : Bool)
  | node (q : Assignment n) (c0 c1 : SRTree n)

private def SRTree.eval {n : Nat} : SRTree n → Assignment n → Bool
  | .leaf out, _ => out
  | .node q c0 c1, x => if f2Dot q x then c1.eval x else c0.eval x

private def SRTree.innerCount {n : Nat} : SRTree n → Nat
  | .leaf _ => 0
  | .node _ c0 c1 => 1 + c0.innerCount + c1.innerCount

private def SRTree.leafCount {n : Nat} : SRTree n → Nat
  | .leaf _ => 1
  | .node _ c0 c1 => c0.leafCount + c1.leafCount

private def SRTree.AllQueriesIn {n : Nat} (W : LinearSubspace n) : SRTree n → Prop
  | .leaf _ => True
  | .node q c0 c1 => q ≠ vecZero n ∧ vecZMod q ∈ W ∧ c0.AllQueriesIn W ∧ c1.AllQueriesIn W

private def SRTree.IsTreeStronglyRO {n : Nat} : SRTree n → Prop
  | .leaf _ => True
  | .node q c0 c1 =>
      ∃ W' : LinearSubspace n,
        q ≠ vecZero n ∧
        Submodule.span (ZMod 2) {vecZMod q} ⊓ W' = ⊥ ∧
        c0.AllQueriesIn W' ∧ c1.AllQueriesIn W' ∧
        c0.IsTreeStronglyRO ∧ c1.IsTreeStronglyRO

private theorem srTree_allQueriesIn_mono {n : Nat} {W₁ W₂ : LinearSubspace n} (hle : W₁ ≤ W₂) :
    ∀ {t : SRTree n}, t.AllQueriesIn W₁ → t.AllQueriesIn W₂
  | .leaf _, h => h
  | .node _ _c0 _c1, ⟨hq0, hqW, h0, h1⟩ =>
      ⟨hq0, hle hqW, srTree_allQueriesIn_mono hle h0, srTree_allQueriesIn_mono hle h1⟩

private theorem srTree_innerCount_eq_leafCount_sub_one {n : Nat} :
    ∀ t : SRTree n, t.innerCount + 1 = t.leafCount ∧ 1 ≤ t.leafCount
  | .leaf _ => ⟨rfl, le_refl 1⟩
  | .node _ c0 c1 => by
      obtain ⟨h0, hl0⟩ := srTree_innerCount_eq_leafCount_sub_one c0
      obtain ⟨h1, hl1⟩ := srTree_innerCount_eq_leafCount_sub_one c1
      dsimp only [SRTree.innerCount, SRTree.leafCount]
      omega

private theorem parityDT_leaves_branch_le {n : Nat} (q : Assignment n)
    (k : Bool → ParityDT n Bool) (b : Bool) :
    (k b).leaves ≤ (ParityDT.branch q k).leaves := by
  cases b <;> dsimp only [ParityDT.leaves] <;> omega

private theorem parityDT_leaves_branch_eq {n : Nat} (q : Assignment n)
    (k : Bool → ParityDT n Bool) (c : Bool) :
    (k c).leaves + (k (!c)).leaves = (ParityDT.branch q k).leaves := by
  cases c
  · rfl
  · exact Nat.add_comm _ _

private noncomputable def compileParityDTAux {n : Nat} :
    (t : ParityDT n Bool) → (Q W : LinearSubspace n) → IsCompl Q W →
      (x₀ : Fin n → ZMod 2) →
      { tr : SRTree n //
        tr.leafCount ≤ t.leaves ∧
        tr.AllQueriesIn W ∧
        tr.IsTreeStronglyRO ∧
        (∀ x : Assignment n, (∀ r ∈ Q, r ⬝ᵥ vecZMod x = r ⬝ᵥ x₀) →
          tr.eval x = t.eval x) }
  | .leaf out, Q, W, _, x₀ =>
      ⟨.leaf out, le_refl 1, trivial, trivial, fun _ _ => rfl⟩
  | .branch q k, Q, W, hQW, x₀ => by
      classical
      let p := (Q.prodEquivOfIsCompl W hQW).symm (vecZMod q)
      let qQ : Fin n → ZMod 2 := p.1.1
      let qW : Fin n → ZMod 2 := p.2.1
      have hdecomp : qQ + qW = vecZMod q :=
        (Q.prodEquivOfIsCompl W hQW).apply_symm_apply (vecZMod q)
      by_cases hqW0 : qW = 0
      · have hqQ_eq : qQ = vecZMod q := by rw [← hdecomp, hqW0, add_zero]
        let b : Bool := decide (qQ ⬝ᵥ x₀ = 1)
        have recRes := compileParityDTAux (k b) Q W hQW x₀
        refine ⟨recRes.1, recRes.2.1.trans (parityDT_leaves_branch_le q k b),
          recRes.2.2.1, recRes.2.2.2.1, fun x hx => ?_⟩
        have hagree : f2Dot q x = b := by
          have hdot : vecZMod q ⬝ᵥ vecZMod x = qQ ⬝ᵥ x₀ := by
            rw [← hqQ_eq]
            exact hx qQ p.1.2
          dsimp only [b, f2Dot]
          rw [hdot]
        rw [recRes.2.2.2.2 x hx]
        dsimp only [ParityDT.eval]
        rw [hagree]
      · let q_assgn : Assignment n := zmodToVec qW
        have hq_ne : q_assgn ≠ vecZero n := fun h0 => by
          apply hqW0
          have := congrArg vecZMod h0
          simpa [q_assgn, vecZMod_zero] using this
        have hqW_mem : qW ∈ W := p.2.2
        let W' : LinearSubspace n := Classical.choose (splitComplementOfMem hQW hqW_mem hqW0)
        have hW'_spec := Classical.choose_spec (splitComplementOfMem hQW hqW_mem hqW0)
        have hW'W : W' ≤ W := hW'_spec.1
        have hQ'W' : IsCompl (Q ⊔ Submodule.span (ZMod 2) {qW}) W' := hW'_spec.2
        let x₀F : Fin n → ZMod 2 :=
          Classical.choose (exists_coset_point_for_split hQW hqW_mem hqW0 W' hW'W hQ'W' x₀ false)
        have hx₀F :=
          Classical.choose_spec (exists_coset_point_for_split hQW hqW_mem hqW0 W' hW'W hQ'W' x₀ false)
        let x₀T : Fin n → ZMod 2 :=
          Classical.choose (exists_coset_point_for_split hQW hqW_mem hqW0 W' hW'W hQ'W' x₀ true)
        have hx₀T :=
          Classical.choose_spec (exists_coset_point_for_split hQW hqW_mem hqW0 W' hW'W hQ'W' x₀ true)
        let c : Bool := decide (qQ ⬝ᵥ x₀ = 1)
        let rec0 := compileParityDTAux (k c) (Q ⊔ Submodule.span (ZMod 2) {qW}) W' hQ'W' x₀F
        let rec1 := compileParityDTAux (k (!c)) (Q ⊔ Submodule.span (ZMod 2) {qW}) W' hQ'W' x₀T
        have hdisj : Submodule.span (ZMod 2) {vecZMod q_assgn} ⊓ W' = ⊥ := by
          have hqeq : vecZMod q_assgn = qW := vecZMod_zmodToVec qW
          rw [hqeq]
          exact le_bot_iff.mp (le_trans (inf_le_inf_right W' le_sup_right) hQ'W'.disjoint.le_bot)
        refine ⟨.node q_assgn rec0.1 rec1.1, ?_, ?_, ?_, fun x hx => ?_⟩
        · dsimp only [SRTree.leafCount]
          calc
            rec0.1.leafCount + rec1.1.leafCount ≤ (k c).leaves + (k (!c)).leaves :=
              Nat.add_le_add rec0.2.1 rec1.2.1
            _ = (ParityDT.branch q k).leaves := parityDT_leaves_branch_eq q k c
        · exact ⟨hq_ne, by simpa [q_assgn] using hqW_mem,
            srTree_allQueriesIn_mono hW'W rec0.2.2.1,
            srTree_allQueriesIn_mono hW'W rec1.2.2.1⟩
        · exact ⟨W', hq_ne, hdisj, rec0.2.2.1, rec1.2.2.1, rec0.2.2.2.1, rec1.2.2.2.1⟩
        · have hqx_dot : qQ ⬝ᵥ vecZMod x = qQ ⬝ᵥ x₀ := hx qQ p.1.2
          dsimp only [SRTree.eval, ParityDT.eval]
          have hqeq : vecZMod q_assgn = qW := vecZMod_zmodToVec qW
          by_cases hqb : f2Dot q_assgn x = true
          · have hdot1 : qW ⬝ᵥ vecZMod x = 1 := by
              rw [← hqeq]; exact (f2Dot_eq_true_iff_dot _ _).mp hqb
            have hxT_agree : ∀ r ∈ Q ⊔ Submodule.span (ZMod 2) {qW}, r ⬝ᵥ vecZMod x = r ⬝ᵥ x₀T := by
              intro r hr
              rcases Submodule.mem_sup.mp hr with ⟨a, haQ, s, hsL, rfl⟩
              obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hsL
              rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
                smul_eq_mul, hx a haQ, hx₀T.1 a haQ, hdot1, hx₀T.2]; rfl
            have hfq : f2Dot q x = !c := by
              dsimp only [f2Dot]
              rw [← hdecomp, add_dotProduct, hqx_dot, hdot1]
              dsimp only [c]
              rcases zmod2_eq_one_or_zero (qQ ⬝ᵥ x₀) with hq0 | hq1
              · simp [hq0]
              · simp only [hq1, ↓reduceIte, Bool.not_true, decide_eq_false_iff_not]; decide
            simp only [hqb, ↓reduceIte, hfq]
            exact rec1.2.2.2.2 x hxT_agree
          · have hqb_f : f2Dot q_assgn x = false := Bool.eq_false_iff.mpr hqb
            have hdot0 : qW ⬝ᵥ vecZMod x = 0 := by
              rw [← hqeq]; exact (f2Dot_eq_false_iff_dot _ _).mp hqb_f
            have hxF_agree : ∀ r ∈ Q ⊔ Submodule.span (ZMod 2) {qW}, r ⬝ᵥ vecZMod x = r ⬝ᵥ x₀F := by
              intro r hr
              rcases Submodule.mem_sup.mp hr with ⟨a, haQ, s, hsL, rfl⟩
              obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hsL
              rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
                smul_eq_mul, hx a haQ, hx₀F.1 a haQ, hdot0, hx₀F.2]; rfl
            have hfq : f2Dot q x = c := by
              dsimp only [f2Dot]
              rw [← hdecomp, add_dotProduct, hqx_dot, hdot0, add_zero]
            simp only [hqb_f, Bool.false_eq_true, ↓reduceIte, hfq]
            exact rec0.2.2.2.2 x hxF_agree

private def leafBP (n : Nat) (out : Bool) : LinearBP n where
  numInner := 0
  numSinks := 1
  nonempty := by decide
  nodes i := Fin.elim0 i
  sinkLabel _ := out
  child0_gt i := Fin.elim0 i
  child0_lt i := Fin.elim0 i
  child1_gt i := Fin.elim0 i
  child1_lt i := Fin.elim0 i

private abbrev liftNodeL {n : Nat} (P0 P1 : LinearBP n) (v : Nat) : Nat :=
  if v < P0.numInner then 1 + v else (1 + P0.numInner + P1.numInner) + (v - P0.numInner)

private abbrev liftNodeR {n : Nat} (P0 P1 : LinearBP n) (v : Nat) : Nat :=
  if v < P1.numInner then 1 + P0.numInner + v
  else (1 + P0.numInner + P1.numInner) + P0.numSinks + (v - P1.numInner)

private def mkNodeBP {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n) : LinearBP n where
  numInner := 1 + P0.numInner + P1.numInner
  numSinks := P0.numSinks + P1.numSinks
  nonempty := by omega
  nodes i :=
    if h0 : i.val = 0 then
      ⟨q, liftNodeL P0 P1 0, liftNodeR P0 P1 0⟩
    else if hL : i.val < 1 + P0.numInner then
      let nd := P0.nodes ⟨i.val - 1, by omega⟩
      ⟨nd.query, liftNodeL P0 P1 nd.child0, liftNodeL P0 P1 nd.child1⟩
    else
      let nd := P1.nodes ⟨i.val - (1 + P0.numInner), by have hi := i.isLt; omega⟩
      ⟨nd.query, liftNodeR P0 P1 nd.child0, liftNodeR P0 P1 nd.child1⟩
  sinkLabel s :=
    if hs : s.val < P0.numSinks then P0.sinkLabel ⟨s.val, hs⟩
    else P1.sinkLabel ⟨s.val - P0.numSinks, by omega⟩
  child0_gt i := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; dsimp only [liftNodeL]; split_ifs <;> omega
    · by_cases hL : i.val < 1 + P0.numInner
      · simp only [h0, ↓reduceDIte, hL]
        have hgt := P0.child0_gt ⟨i.val - 1, by omega⟩
        have hlt := P0.child0_lt ⟨i.val - 1, by omega⟩
        dsimp only at *; dsimp only [liftNodeL] at *; split_ifs <;> omega
      · simp only [h0, ↓reduceDIte, hL]
        have hgt := P1.child0_gt ⟨i.val - (1 + P0.numInner), by omega⟩
        have hlt := P1.child0_lt ⟨i.val - (1 + P0.numInner), by omega⟩
        dsimp only at *; dsimp only [liftNodeR] at *; split_ifs <;> omega
  child0_lt i := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      have hP0 := P0.nonempty
      dsimp only [liftNodeL, LinearBP.size] at *; split_ifs <;> omega
    · by_cases hL : i.val < 1 + P0.numInner
      · simp only [h0, ↓reduceDIte, hL]
        have hlt := P0.child0_lt ⟨i.val - 1, by omega⟩
        dsimp only [liftNodeL, LinearBP.size] at *; split_ifs <;> omega
      · simp only [h0, ↓reduceDIte, hL]
        have hlt := P1.child0_lt ⟨i.val - (1 + P0.numInner), by omega⟩
        dsimp only [liftNodeR, LinearBP.size] at *; split_ifs <;> omega
  child1_gt i := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; dsimp only [liftNodeR] at *; split_ifs <;> omega
    · by_cases hL : i.val < 1 + P0.numInner
      · simp only [h0, ↓reduceDIte, hL]
        have hgt := P0.child1_gt ⟨i.val - 1, by omega⟩
        have hlt := P0.child1_lt ⟨i.val - 1, by omega⟩
        dsimp only at *; dsimp only [liftNodeL] at *; split_ifs <;> omega
      · simp only [h0, ↓reduceDIte, hL]
        have hgt := P1.child1_gt ⟨i.val - (1 + P0.numInner), by omega⟩
        have hlt := P1.child1_lt ⟨i.val - (1 + P0.numInner), by omega⟩
        dsimp only at *; dsimp only [liftNodeR] at *; split_ifs <;> omega
  child1_lt i := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      have hP1 := P1.nonempty
      dsimp only [liftNodeR, LinearBP.size] at *; split_ifs <;> omega
    · by_cases hL : i.val < 1 + P0.numInner
      · simp only [h0, ↓reduceDIte, hL]
        have hlt := P0.child1_lt ⟨i.val - 1, by omega⟩
        dsimp only [liftNodeL, LinearBP.size] at *; split_ifs <;> omega
      · simp only [h0, ↓reduceDIte, hL]
        have hlt := P1.child1_lt ⟨i.val - (1 + P0.numInner), by omega⟩
        dsimp only [liftNodeR, LinearBP.size] at *; split_ifs <;> omega

private theorem mkNodeBP_nodes_zero {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n)
    (i : Fin (mkNodeBP q P0 P1).numInner) (hi : i.val = 0) :
    (mkNodeBP q P0 P1).nodes i = ⟨q, liftNodeL P0 P1 0, liftNodeR P0 P1 0⟩ := by
  dsimp only [mkNodeBP]; simp [hi]

private theorem mkNodeBP_nodes_left {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n)
    (i : Fin (mkNodeBP q P0 P1).numInner) (hi0 : i.val ≠ 0) (hiL : i.val < 1 + P0.numInner) :
    (mkNodeBP q P0 P1).nodes i =
      let nd := P0.nodes ⟨i.val - 1, by omega⟩
      ⟨nd.query, liftNodeL P0 P1 nd.child0, liftNodeL P0 P1 nd.child1⟩ := by
  dsimp only [mkNodeBP]; simp [hi0, hiL]

private theorem mkNodeBP_nodes_right {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n)
    (i : Fin (mkNodeBP q P0 P1).numInner) (hi0 : i.val ≠ 0) (hiL : ¬ i.val < 1 + P0.numInner) :
    (mkNodeBP q P0 P1).nodes i =
      let nd := P1.nodes ⟨i.val - (1 + P0.numInner), by
        have hlt := i.isLt; dsimp only [mkNodeBP] at hlt; omega⟩
      ⟨nd.query, liftNodeR P0 P1 nd.child0, liftNodeR P0 P1 nd.child1⟩ := by
  dsimp only [mkNodeBP]; simp [hi0, hiL]

private theorem mkNodeBP_sinkLabel_left {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n)
    (s : Fin (mkNodeBP q P0 P1).numSinks) (hs : s.val < P0.numSinks) :
    (mkNodeBP q P0 P1).sinkLabel s = P0.sinkLabel ⟨s.val, hs⟩ := by
  dsimp only [mkNodeBP]; simp [hs]

private theorem mkNodeBP_sinkLabel_right {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n)
    (s : Fin (mkNodeBP q P0 P1).numSinks) (hs : ¬ s.val < P0.numSinks) :
    (mkNodeBP q P0 P1).sinkLabel s = P1.sinkLabel ⟨s.val - P0.numSinks, by
      have hlt := s.isLt; dsimp only [mkNodeBP] at hlt; omega⟩ := by
  dsimp only [mkNodeBP]; simp [hs]

private def srTreeToLinearBP {n : Nat} : SRTree n → LinearBP n
  | .leaf out => leafBP n out
  | .node q c0 c1 => mkNodeBP q (srTreeToLinearBP c0) (srTreeToLinearBP c1)

private theorem srTreeToLinearBP_sizes {n : Nat} :
    ∀ t : SRTree n,
      (srTreeToLinearBP t).numInner = t.innerCount ∧
      (srTreeToLinearBP t).numSinks = t.leafCount
  | .leaf _ => ⟨rfl, rfl⟩
  | .node _ c0 c1 => by
      obtain ⟨h0i, h0s⟩ := srTreeToLinearBP_sizes c0
      obtain ⟨h1i, h1s⟩ := srTreeToLinearBP_sizes c1
      change 1 + (srTreeToLinearBP c0).numInner + (srTreeToLinearBP c1).numInner =
          1 + c0.innerCount + c1.innerCount ∧
        (srTreeToLinearBP c0).numSinks + (srTreeToLinearBP c1).numSinks =
          c0.leafCount + c1.leafCount
      omega

private theorem mkNodeBP_eval_liftL {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n)
    (x : Assignment n) (v : Nat) (hv : v < P0.size)
    (hlv : liftNodeL P0 P1 v < (mkNodeBP q P0 P1).size) :
    (mkNodeBP q P0 P1).evalAt (liftNodeL P0 P1 v) hlv x = P0.evalAt v hv x := by
  by_cases h : v < P0.numInner
  · have hvL : liftNodeL P0 P1 v < (mkNodeBP q P0 P1).numInner := by
      dsimp only [liftNodeL, mkNodeBP]; simp [h]; omega
    have hpos : liftNodeL P0 P1 v ≠ 0 := by dsimp only [liftNodeL]; simp [h]
    have hlt1 : liftNodeL P0 P1 v < 1 + P0.numInner := by dsimp only [liftNodeL]; simp [h]
    rw [(mkNodeBP q P0 P1).evalAt_inner hvL x, P0.evalAt_inner h x]
    have hnd := mkNodeBP_nodes_left q P0 P1 ⟨liftNodeL P0 P1 v, hvL⟩ hpos hlt1
    have hidx : liftNodeL P0 P1 v - 1 = v := by dsimp only [liftNodeL]; simp [h]
    have hnd' : (mkNodeBP q P0 P1).nodes ⟨liftNodeL P0 P1 v, hvL⟩ =
        ⟨(P0.nodes ⟨v, h⟩).query, liftNodeL P0 P1 (P0.nodes ⟨v, h⟩).child0,
          liftNodeL P0 P1 (P0.nodes ⟨v, h⟩).child1⟩ := by
      rw [hnd]; simp only [hidx]
    have hch : (mkNodeBP q P0 P1).child ⟨liftNodeL P0 P1 v, hvL⟩
          (f2Dot ((mkNodeBP q P0 P1).nodes ⟨liftNodeL P0 P1 v, hvL⟩).query x) =
        liftNodeL P0 P1 (P0.child ⟨v, h⟩ (f2Dot (P0.nodes ⟨v, h⟩).query x)) := by
      dsimp only [LinearBP.child]; rw [hnd']; cases f2Dot (P0.nodes ⟨v, h⟩).query x <;> rfl
    have hlt_c := P0.child_lt ⟨v, h⟩ (f2Dot (P0.nodes ⟨v, h⟩).query x)
    have hgt_c := P0.child_gt ⟨v, h⟩ (f2Dot (P0.nodes ⟨v, h⟩).query x)
    have hlt_Lc : liftNodeL P0 P1 (P0.child ⟨v, h⟩ (f2Dot (P0.nodes ⟨v, h⟩).query x)) <
        (mkNodeBP q P0 P1).size := by
      dsimp only [liftNodeL, mkNodeBP, LinearBP.size] at *; split_ifs <;> omega
    rw [evalAt_congr (mkNodeBP q P0 P1) _ hlt_Lc hch]
    exact mkNodeBP_eval_liftL q P0 P1 x (P0.child ⟨v, h⟩ (f2Dot (P0.nodes ⟨v, h⟩).query x))
      hlt_c hlt_Lc
  · have hvS : (mkNodeBP q P0 P1).numInner ≤ liftNodeL P0 P1 v := by
      dsimp only [liftNodeL, mkNodeBP]; simp [h]
    rw [(mkNodeBP q P0 P1).evalAt_sink hlv hvS x, P0.evalAt_sink hv (Nat.le_of_not_lt h) x]
    have hltS : v - P0.numInner < P0.numSinks := by dsimp only [LinearBP.size] at hv; omega
    have hsub_eq : liftNodeL P0 P1 v - (mkNodeBP q P0 P1).numInner = v - P0.numInner := by
      dsimp only [liftNodeL, mkNodeBP]; simp [h]
    have hs_lt : liftNodeL P0 P1 v - (mkNodeBP q P0 P1).numInner < P0.numSinks := by
      rw [hsub_eq]; exact hltS
    rw [mkNodeBP_sinkLabel_left q P0 P1 _ hs_lt]
    congr 1; exact Fin.ext hsub_eq
termination_by P0.size - v
decreasing_by
  dsimp only [LinearBP.size] at *; omega

private theorem mkNodeBP_eval_liftR {n : Nat} (q : Assignment n) (P0 P1 : LinearBP n)
    (x : Assignment n) (v : Nat) (hv : v < P1.size)
    (hlv : liftNodeR P0 P1 v < (mkNodeBP q P0 P1).size) :
    (mkNodeBP q P0 P1).evalAt (liftNodeR P0 P1 v) hlv x = P1.evalAt v hv x := by
  by_cases h : v < P1.numInner
  · have hvR : liftNodeR P0 P1 v < (mkNodeBP q P0 P1).numInner := by
      dsimp only [liftNodeR, mkNodeBP]; simp [h]
    have hpos : liftNodeR P0 P1 v ≠ 0 := by dsimp only [liftNodeR]; simp [h]
    have hnL : ¬ liftNodeR P0 P1 v < 1 + P0.numInner := by
      dsimp only [liftNodeR]; simp [h]
    rw [(mkNodeBP q P0 P1).evalAt_inner hvR x, P1.evalAt_inner h x]
    have hnd := mkNodeBP_nodes_right q P0 P1 ⟨liftNodeR P0 P1 v, hvR⟩ hpos hnL
    have hidx : liftNodeR P0 P1 v - (1 + P0.numInner) = v := by
      dsimp only [liftNodeR]; simp [h]
    have hnd' : (mkNodeBP q P0 P1).nodes ⟨liftNodeR P0 P1 v, hvR⟩ =
        ⟨(P1.nodes ⟨v, h⟩).query, liftNodeR P0 P1 (P1.nodes ⟨v, h⟩).child0,
          liftNodeR P0 P1 (P1.nodes ⟨v, h⟩).child1⟩ := by
      rw [hnd]; simp only [hidx]
    have hch : (mkNodeBP q P0 P1).child ⟨liftNodeR P0 P1 v, hvR⟩
          (f2Dot ((mkNodeBP q P0 P1).nodes ⟨liftNodeR P0 P1 v, hvR⟩).query x) =
        liftNodeR P0 P1 (P1.child ⟨v, h⟩ (f2Dot (P1.nodes ⟨v, h⟩).query x)) := by
      dsimp only [LinearBP.child]; rw [hnd']; cases f2Dot (P1.nodes ⟨v, h⟩).query x <;> rfl
    have hlt_c := P1.child_lt ⟨v, h⟩ (f2Dot (P1.nodes ⟨v, h⟩).query x)
    have hgt_c := P1.child_gt ⟨v, h⟩ (f2Dot (P1.nodes ⟨v, h⟩).query x)
    have hlt_Rc : liftNodeR P0 P1 (P1.child ⟨v, h⟩ (f2Dot (P1.nodes ⟨v, h⟩).query x)) <
        (mkNodeBP q P0 P1).size := by
      dsimp only [liftNodeR, mkNodeBP, LinearBP.size] at *; split_ifs <;> omega
    rw [evalAt_congr (mkNodeBP q P0 P1) _ hlt_Rc hch]
    exact mkNodeBP_eval_liftR q P0 P1 x (P1.child ⟨v, h⟩ (f2Dot (P1.nodes ⟨v, h⟩).query x))
      hlt_c hlt_Rc
  · have hvS : (mkNodeBP q P0 P1).numInner ≤ liftNodeR P0 P1 v := by
      dsimp only [liftNodeR, mkNodeBP]; simp [h]; omega
    rw [(mkNodeBP q P0 P1).evalAt_sink hlv hvS x, P1.evalAt_sink hv (Nat.le_of_not_lt h) x]
    have hnS : ¬ liftNodeR P0 P1 v - (mkNodeBP q P0 P1).numInner < P0.numSinks := by
      dsimp only [liftNodeR, mkNodeBP]; simp [h]; omega
    have hsub_eq : liftNodeR P0 P1 v - (mkNodeBP q P0 P1).numInner - P0.numSinks =
        v - P1.numInner := by
      dsimp only [liftNodeR, mkNodeBP]; simp [h]; omega
    rw [mkNodeBP_sinkLabel_right q P0 P1 _ hnS]
    congr 1; exact Fin.ext hsub_eq
termination_by P1.size - v
decreasing_by
  dsimp only [LinearBP.size] at *; omega

private theorem srTreeToLinearBP_eval_lift {n : Nat} (t : SRTree n) (x : Assignment n) :
    (srTreeToLinearBP t).eval x = t.eval x := by
  induction t with
  | leaf out =>
      dsimp only [LinearBP.eval, SRTree.eval]
      rw [LinearBP.evalAt_sink _ _ (Nat.le_refl 0)]
      rfl
  | node q c0 c1 ih0 ih1 =>
      dsimp only [LinearBP.eval, SRTree.eval, srTreeToLinearBP]
      set P0 := srTreeToLinearBP c0
      set P1 := srTreeToLinearBP c1
      have h0in : 0 < (mkNodeBP q P0 P1).numInner := by dsimp only [mkNodeBP]; omega
      rw [(mkNodeBP q P0 P1).evalAt_inner h0in x]
      have hroot := mkNodeBP_nodes_zero q P0 P1 ⟨0, h0in⟩ rfl
      by_cases hq : f2Dot q x = true
      · have hch : (mkNodeBP q P0 P1).child ⟨0, h0in⟩
              (f2Dot ((mkNodeBP q P0 P1).nodes ⟨0, h0in⟩).query x) = liftNodeR P0 P1 0 := by
          dsimp only [LinearBP.child]; rw [hroot]; simp [hq]
        have hltR : liftNodeR P0 P1 0 < (mkNodeBP q P0 P1).size := by
          have := P1.nonempty; dsimp only [liftNodeR, mkNodeBP, LinearBP.size] at *; split_ifs <;> omega
        rw [evalAt_congr (mkNodeBP q P0 P1) _ hltR hch,
          mkNodeBP_eval_liftR q P0 P1 x 0 P1.nonempty hltR]
        simp [hq]; exact ih1
      · have hqf : f2Dot q x = false := Bool.eq_false_iff.mpr hq
        have hch : (mkNodeBP q P0 P1).child ⟨0, h0in⟩
              (f2Dot ((mkNodeBP q P0 P1).nodes ⟨0, h0in⟩).query x) = liftNodeL P0 P1 0 := by
          dsimp only [LinearBP.child]; rw [hroot]; simp [hqf]
        have hltL : liftNodeL P0 P1 0 < (mkNodeBP q P0 P1).size := by
          have := P0.nonempty; dsimp only [liftNodeL, mkNodeBP, LinearBP.size] at *; split_ifs <;> omega
        rw [evalAt_congr (mkNodeBP q P0 P1) _ hltL hch,
          mkNodeBP_eval_liftL q P0 P1 x 0 P0.nonempty hltL]
        simp [hqf]; exact ih0

private theorem mkNodeBP_stronglyRO {n : Nat} (q : Assignment n) (W' : LinearSubspace n)
    (P0 P1 : LinearBP n)
    (hq0 : q ≠ vecZero n) (hdisj : Submodule.span (ZMod 2) {vecZMod q} ⊓ W' = ⊥)
    (hP0_ro : IsStronglyReadOnce P0) (hP1_ro : IsStronglyReadOnce P1)
    (hP0_W' : ∀ i : Fin P0.numInner, vecZMod (P0.nodes i).query ∈ W')
    (hP1_W' : ∀ i : Fin P1.numInner, vecZMod (P1.nodes i).query ∈ W') :
    IsStronglyReadOnce (mkNodeBP q P0 P1) := by
  let P := mkNodeBP q P0 P1
  have hLiftL_no_R : ∀ (u w : Nat), u < P0.size →
      CanReach P (liftNodeL P0 P1 u) w → ∃ v < P0.size, w = liftNodeL P0 P1 v ∧ CanReach P0 u v := by
    intro u w hu hreach
    obtain ⟨p⟩ := hreach
    have aux : ∀ {a b : Nat} (q_p : BPPath P a b) (u0 : Nat), u0 < P0.size → a = liftNodeL P0 P1 u0 →
        ∃ v < P0.size, b = liftNodeL P0 P1 v ∧ CanReach P0 u0 v := by
      intro a b q_p
      induction q_p with
      | nil a ha => intro u0 hu0 haeq; exact ⟨u0, hu0, haeq, .refl P0 hu0⟩
      | @cons a c b ha_in br hc rest ih_q =>
          intro u0 hu0 haeq
          have ha0 : a ≠ 0 := by subst haeq; dsimp only [liftNodeL]; split_ifs <;> omega
          have hu0_in : u0 < P0.numInner := by
            subst haeq
            by_contra hnot
            dsimp only [liftNodeL, P, mkNodeBP] at ha_in
            simp only [hnot, ↓reduceIte] at ha_in
            omega
          have haL : a < 1 + P0.numInner := by subst haeq; dsimp only [liftNodeL]; simp [hu0_in]
          have ha_sub : a - 1 = u0 := by subst haeq; dsimp only [liftNodeL]; simp [hu0_in]
          have hnd := mkNodeBP_nodes_left q P0 P1 ⟨a, ha_in⟩ ha0 haL
          have hnd' : P.nodes ⟨a, ha_in⟩ =
              ⟨(P0.nodes ⟨u0, hu0_in⟩).query, liftNodeL P0 P1 (P0.nodes ⟨u0, hu0_in⟩).child0,
                liftNodeL P0 P1 (P0.nodes ⟨u0, hu0_in⟩).child1⟩ := by
            dsimp only [P]; rw [hnd]; simp only [ha_sub]
          have hc_eq : c = liftNodeL P0 P1 (P0.child ⟨u0, hu0_in⟩ br) := by
            rw [← hc]; dsimp only [LinearBP.child]; rw [hnd']; cases br <;> rfl
          obtain ⟨v, hv, hbv, hrc⟩ := ih_q (P0.child ⟨u0, hu0_in⟩ br) (P0.child_lt _ br) hc_eq
          exact ⟨v, hv, hbv, (CanReach.step hu0_in br rfl).trans hrc⟩
    exact aux p u hu rfl
  have hLiftR_no_L : ∀ (u w : Nat), u < P1.size →
      CanReach P (liftNodeR P0 P1 u) w → ∃ v < P1.size, w = liftNodeR P0 P1 v ∧ CanReach P1 u v := by
    intro u w hu hreach
    obtain ⟨p⟩ := hreach
    have aux : ∀ {a b : Nat} (q_p : BPPath P a b) (u0 : Nat), u0 < P1.size → a = liftNodeR P0 P1 u0 →
        ∃ v < P1.size, b = liftNodeR P0 P1 v ∧ CanReach P1 u0 v := by
      intro a b q_p
      induction q_p with
      | nil a ha => intro u0 hu0 haeq; exact ⟨u0, hu0, haeq, .refl P1 hu0⟩
      | @cons a c b ha_in br hc rest ih_q =>
          intro u0 hu0 haeq
          have ha0 : a ≠ 0 := by subst haeq; dsimp only [liftNodeR]; split_ifs <;> omega
          have hu0_in : u0 < P1.numInner := by
            subst haeq
            by_contra hnot
            dsimp only [liftNodeR, P, mkNodeBP] at ha_in
            simp only [hnot, ↓reduceIte] at ha_in
            omega
          have hnotL : ¬ a < 1 + P0.numInner := by
            subst haeq; dsimp only [liftNodeR]; simp [hu0_in]
          have ha_sub : a - (1 + P0.numInner) = u0 := by
            subst haeq; dsimp only [liftNodeR]; simp [hu0_in]
          have hnd := mkNodeBP_nodes_right q P0 P1 ⟨a, ha_in⟩ ha0 hnotL
          have hnd' : P.nodes ⟨a, ha_in⟩ =
              ⟨(P1.nodes ⟨u0, hu0_in⟩).query, liftNodeR P0 P1 (P1.nodes ⟨u0, hu0_in⟩).child0,
                liftNodeR P0 P1 (P1.nodes ⟨u0, hu0_in⟩).child1⟩ := by
            dsimp only [P]; rw [hnd]; simp only [ha_sub]
          have hc_eq : c = liftNodeR P0 P1 (P1.child ⟨u0, hu0_in⟩ br) := by
            rw [← hc]; dsimp only [LinearBP.child]; rw [hnd']; cases br <;> rfl
          obtain ⟨v, hv, hbv, hrc⟩ := ih_q (P1.child ⟨u0, hu0_in⟩ br) (P1.child_lt _ br) hc_eq
          exact ⟨v, hv, hbv, (CanReach.step hu0_in br rfl).trans hrc⟩
    exact aux p u hu rfl
  have hLiftL_inj : ∀ a b, a < P0.size → b < P0.size → liftNodeL P0 P1 a = liftNodeL P0 P1 b → a = b := by
    intro a b ha hb h; dsimp only [liftNodeL] at h; split_ifs at h <;> omega
  have hLiftR_inj : ∀ a b, a < P1.size → b < P1.size → liftNodeR P0 P1 a = liftNodeR P0 P1 b → a = b := by
    intro a b ha hb h; dsimp only [liftNodeR] at h; split_ifs at h <;> omega
  have hL_ne_R : ∀ a b, a < P0.size → b < P1.size → liftNodeL P0 P1 a ≠ liftNodeR P0 P1 b := by
    intro a b ha hb h; dsimp only [liftNodeL, liftNodeR] at h
    dsimp only [LinearBP.size] at ha hb
    split_ifs at h <;> omega
  have hreach_stepL : ∀ {u : Nat}, u < P0.numInner → CanReach P 0 (liftNodeL P0 P1 u) →
      CanReach P0 0 u := by
    intro u hu hreach
    have hpos : liftNodeL P0 P1 u ≠ 0 := by dsimp only [liftNodeL]; simp [hu]
    generalize htgt : liftNodeL P0 P1 u = tgt at hpos hreach
    obtain ⟨p⟩ := hreach
    cases p with
    | nil _ _ => exact False.elim (hpos rfl)
    | @cons _ w _ ha0 br hc rest =>
        cases br
        · have hc' : P.child ⟨0, ha0⟩ false = liftNodeL P0 P1 0 := by
            dsimp only [LinearBP.child]; rw [mkNodeBP_nodes_zero]; rfl; rfl
          obtain ⟨v', _, hbv, hrc⟩ := hLiftL_no_R 0 tgt P0.nonempty (by
            rw [← hc', hc]; exact ⟨rest⟩)
          have hveq := hLiftL_inj _ _ (by dsimp only [LinearBP.size]; omega)
            (by dsimp only [LinearBP.size]; omega) (htgt.trans hbv)
          exact hveq ▸ hrc
        · have hc' : P.child ⟨0, ha0⟩ true = liftNodeR P0 P1 0 := by
            dsimp only [LinearBP.child]; rw [mkNodeBP_nodes_zero]; rfl; rfl
          obtain ⟨v', hv', hbv, _⟩ := hLiftR_no_L 0 tgt P1.nonempty (by
            rw [← hc', hc]; exact ⟨rest⟩)
          exact False.elim (hL_ne_R _ _ (by dsimp only [LinearBP.size]; omega) hv' (htgt.trans hbv))
  have hreach_stepR : ∀ {u : Nat}, u < P1.numInner → CanReach P 0 (liftNodeR P0 P1 u) →
      CanReach P1 0 u := by
    intro u hu hreach
    have hpos : liftNodeR P0 P1 u ≠ 0 := by dsimp only [liftNodeR]; simp [hu]
    generalize htgt : liftNodeR P0 P1 u = tgt at hpos hreach
    obtain ⟨p⟩ := hreach
    cases p with
    | nil _ _ => exact False.elim (hpos rfl)
    | @cons _ w _ ha0 br hc rest =>
        cases br
        · have hc' : P.child ⟨0, ha0⟩ false = liftNodeL P0 P1 0 := by
            dsimp only [LinearBP.child]; rw [mkNodeBP_nodes_zero]; rfl; rfl
          obtain ⟨v', hv', hbv, _⟩ := hLiftL_no_R 0 tgt P0.nonempty (by
            rw [← hc', hc]; exact ⟨rest⟩)
          exact False.elim (hL_ne_R _ _ hv' (by dsimp only [LinearBP.size]; omega)
            (hbv.symm.trans htgt.symm))
        · have hc' : P.child ⟨0, ha0⟩ true = liftNodeR P0 P1 0 := by
            dsimp only [LinearBP.child]; rw [mkNodeBP_nodes_zero]; rfl; rfl
          obtain ⟨v', _, hbv, hrc⟩ := hLiftR_no_L 0 tgt P1.nonempty (by
            rw [← hc', hc]; exact ⟨rest⟩)
          have hveq := hLiftR_inj _ _ (by dsimp only [LinearBP.size]; omega)
            (by dsimp only [LinearBP.size]; omega) (htgt.trans hbv)
          exact hveq ▸ hrc
  constructor
  · intro v hv
    by_cases hv0 : v.val = 0
    · rw [mkNodeBP_nodes_zero q P0 P1 v hv0]; exact hq0
    · by_cases hL : v.val < 1 + P0.numInner
      · rw [mkNodeBP_nodes_left q P0 P1 v hv0 hL]
        have hv_eq : v.val = liftNodeL P0 P1 (v.val - 1) := by
          dsimp only [liftNodeL]; simp [show v.val - 1 < P0.numInner by omega]; omega
        rw [hv_eq] at hv
        exact hP0_ro.1 ⟨v.val - 1, by omega⟩ (hreach_stepL (by omega) hv)
      · rw [mkNodeBP_nodes_right q P0 P1 v hv0 hL]
        have hlt1 : v.val - (1 + P0.numInner) < P1.numInner := by
          have := v.isLt; dsimp only [mkNodeBP] at this; omega
        have hv_eq : v.val = liftNodeR P0 P1 (v.val - (1 + P0.numInner)) := by
          dsimp only [liftNodeR]; simp [hlt1]; omega
        rw [hv_eq] at hv
        exact hP1_ro.1 ⟨v.val - (1 + P0.numInner), hlt1⟩ (hreach_stepR hlt1 hv)
  · intro v hv
    by_cases hv0 : v.val = 0
    · rw [hv0, preSubspace_root, bot_inf_eq]
    · by_cases hL : v.val < 1 + P0.numInner
      · have hv_sub_lt : v.val - 1 < P0.numInner := by omega
        have hv_eq : v.val = liftNodeL P0 P1 (v.val - 1) := by
          dsimp only [liftNodeL]; simp [hv_sub_lt]; omega
        have hreach0 : CanReach P0 0 (v.val - 1) := hreach_stepL hv_sub_lt (hv_eq ▸ hv)
        have hPre_le : PreSubspace P v.val ≤
            Submodule.span (ZMod 2) {vecZMod q} ⊔ PreSubspace P0 (v.val - 1) := by
          dsimp only [PreSubspace]
          refine Submodule.span_le.mpr ?_
          rintro z ⟨u, br, hu_r, huc_r, rfl⟩
          by_cases hu0 : u.val = 0
          · rw [mkNodeBP_nodes_zero q P0 P1 u hu0]
            exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
          · by_cases huL : u.val < 1 + P0.numInner
            · have hu_sub_lt : u.val - 1 < P0.numInner := by omega
              have hu_eq : u.val = liftNodeL P0 P1 (u.val - 1) := by
                dsimp only [liftNodeL]; simp [hu_sub_lt]; omega
              have hur0 : CanReach P0 0 (u.val - 1) := hreach_stepL hu_sub_lt (hu_eq ▸ hu_r)
              have hnd := mkNodeBP_nodes_left q P0 P1 u hu0 huL
              have hch_eq : P.child u br = liftNodeL P0 P1 (P0.child ⟨u.val - 1, hu_sub_lt⟩ br) := by
                dsimp only [LinearBP.child, P]; rw [hnd]; cases br <;> rfl
              rw [hch_eq] at huc_r
              obtain ⟨w', hw', hbw, hrw⟩ := hLiftL_no_R _ v.val (P0.child_lt _ br) huc_r
              have hw_eq := hLiftL_inj _ _ hw' (by dsimp only [LinearBP.size]; omega) (hbw.symm.trans hv_eq)
              subst hw_eq
              have hqeq : (P.nodes u).query = (P0.nodes ⟨u.val - 1, hu_sub_lt⟩).query := by
                dsimp only [P]; rw [hnd]
              rw [hqeq]
              exact Submodule.mem_sup_right
                (Submodule.subset_span ⟨⟨u.val - 1, hu_sub_lt⟩, br, hur0, hrw, rfl⟩)
            · have hu_sub_lt : u.val - (1 + P0.numInner) < P1.numInner := by
                have := u.isLt; dsimp only [P, mkNodeBP] at this; omega
              have hnd := mkNodeBP_nodes_right q P0 P1 u hu0 huL
              have hch_eq : P.child u br =
                  liftNodeR P0 P1 (P1.child ⟨u.val - (1 + P0.numInner), hu_sub_lt⟩ br) := by
                dsimp only [LinearBP.child, P]; rw [hnd]; cases br <;> rfl
              rw [hch_eq] at huc_r
              obtain ⟨w', hw', hbw, _⟩ := hLiftR_no_L _ v.val (P1.child_lt _ br) huc_r
              exact False.elim (hL_ne_R _ _ (by dsimp only [LinearBP.size]; omega) hw' (hv_eq.symm.trans hbw))
        have hPost_le : PostSubspace P v.val ≤ PostSubspace P0 (v.val - 1) := by
          dsimp only [PostSubspace]
          refine Submodule.span_le.mpr ?_
          rintro z ⟨u, hvu, rfl⟩
          rw [hv_eq] at hvu
          obtain ⟨w', hw', hwu, hr0⟩ :=
            hLiftL_no_R (v.val - 1) u.val (by dsimp only [LinearBP.size]; omega) hvu
          have hw_in : w' < P0.numInner := by
            by_contra hnot
            have hu_lt := u.isLt
            dsimp only [liftNodeL, P, mkNodeBP] at hwu hu_lt
            simp only [hnot, ↓reduceIte] at hwu
            omega
          have hu0 : u.val ≠ 0 := by have hle := hvu.le_and_lt.1; rw [← hv_eq] at hle; omega
          have huL : u.val < 1 + P0.numInner := by rw [hwu]; dsimp only [liftNodeL]; simp [hw_in]
          have hnd := mkNodeBP_nodes_left q P0 P1 u hu0 huL
          have hqeq : (P.nodes u).query = (P0.nodes ⟨u.val - 1, by omega⟩).query := by
            dsimp only [P]; rw [hnd]
          have hw_eq : w' = u.val - 1 := by
            apply hLiftL_inj w' (u.val - 1) hw' (by dsimp only [LinearBP.size]; omega)
            rw [← hwu]; dsimp only [liftNodeL]; simp [show u.val - 1 < P0.numInner by omega]; omega
          subst hw_eq
          rw [hqeq]
          exact Submodule.subset_span ⟨⟨u.val - 1, hw_in⟩, hr0, rfl⟩
        have hPostW' : PostSubspace P0 (v.val - 1) ≤ W' := by
          dsimp only [PostSubspace]
          refine Submodule.span_le.mpr ?_
          rintro z ⟨u0, _, rfl⟩
          exact hP0_W' u0
        rw [eq_bot_iff]
        intro z ⟨hzPre, hzPost⟩
        have hzPre' := hPre_le hzPre
        have hzPost0 := hPost_le hzPost
        have hzW' : z ∈ W' := hPostW' hzPost0
        rcases Submodule.mem_sup.mp hzPre' with ⟨s, hs, p0, hp0, rfl⟩
        have hp0W' : p0 ∈ W' := by
          dsimp only [PreSubspace] at hp0
          refine Submodule.span_le.mpr ?_ hp0
          rintro y ⟨u0, _, _, _, rfl⟩
          exact hP0_W' u0
        have hsW' : s ∈ W' := by
          have heq : s = (s + p0) - p0 := by simp
          rw [heq]; exact W'.sub_mem hzW' hp0W'
        have hs0 : s = 0 := by
          have hinf : s ∈ Submodule.span (ZMod 2) {vecZMod q} ⊓ W' := ⟨hs, hsW'⟩
          rwa [hdisj, Submodule.mem_bot] at hinf
        rw [hs0, zero_add] at hzPost0 ⊢
        have hinf0 : p0 ∈ PreSubspace P0 (v.val - 1) ⊓ PostSubspace P0 (v.val - 1) :=
          ⟨hp0, hzPost0⟩
        rw [hP0_ro.2 ⟨v.val - 1, hv_sub_lt⟩ hreach0, Submodule.mem_bot] at hinf0
        exact hinf0
      · have hv_sub_lt : v.val - (1 + P0.numInner) < P1.numInner := by
          have := v.isLt; dsimp only [mkNodeBP] at this; omega
        have hv_eq : v.val = liftNodeR P0 P1 (v.val - (1 + P0.numInner)) := by
          dsimp only [liftNodeR]; simp [hv_sub_lt]; omega
        have hreach1 : CanReach P1 0 (v.val - (1 + P0.numInner)) := hreach_stepR hv_sub_lt (hv_eq ▸ hv)
        have hPre_le : PreSubspace P v.val ≤
            Submodule.span (ZMod 2) {vecZMod q} ⊔ PreSubspace P1 (v.val - (1 + P0.numInner)) := by
          dsimp only [PreSubspace]
          refine Submodule.span_le.mpr ?_
          rintro z ⟨u, br, hu_r, huc_r, rfl⟩
          by_cases hu0 : u.val = 0
          · rw [mkNodeBP_nodes_zero q P0 P1 u hu0]
            exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
          · by_cases huL : u.val < 1 + P0.numInner
            · have hu_sub_lt : u.val - 1 < P0.numInner := by omega
              have hnd := mkNodeBP_nodes_left q P0 P1 u hu0 huL
              have hch_eq : P.child u br = liftNodeL P0 P1 (P0.child ⟨u.val - 1, hu_sub_lt⟩ br) := by
                dsimp only [LinearBP.child, P]; rw [hnd]; cases br <;> rfl
              rw [hch_eq] at huc_r
              obtain ⟨w', hw', hbw, _⟩ := hLiftL_no_R _ v.val (P0.child_lt _ br) huc_r
              exact False.elim (hL_ne_R _ _ hw' (by dsimp only [LinearBP.size]; omega) (hbw.symm.trans hv_eq))
            · have hu_sub_lt : u.val - (1 + P0.numInner) < P1.numInner := by
                have := u.isLt; dsimp only [P, mkNodeBP] at this; omega
              have hu_eq : u.val = liftNodeR P0 P1 (u.val - (1 + P0.numInner)) := by
                dsimp only [liftNodeR]; simp [hu_sub_lt]; omega
              have hur1 : CanReach P1 0 (u.val - (1 + P0.numInner)) := hreach_stepR hu_sub_lt (hu_eq ▸ hu_r)
              have hnd := mkNodeBP_nodes_right q P0 P1 u hu0 huL
              have hch_eq : P.child u br =
                  liftNodeR P0 P1 (P1.child ⟨u.val - (1 + P0.numInner), hu_sub_lt⟩ br) := by
                dsimp only [LinearBP.child, P]; rw [hnd]; cases br <;> rfl
              rw [hch_eq] at huc_r
              obtain ⟨w', hw', hbw, hrw⟩ := hLiftR_no_L _ v.val (P1.child_lt _ br) huc_r
              have hw_eq := hLiftR_inj _ _ hw' (by dsimp only [LinearBP.size]; omega) (hbw.symm.trans hv_eq)
              subst hw_eq
              have hqeq : (P.nodes u).query = (P1.nodes ⟨u.val - (1 + P0.numInner), hu_sub_lt⟩).query := by
                dsimp only [P]; rw [hnd]
              rw [hqeq]
              exact Submodule.mem_sup_right
                (Submodule.subset_span ⟨⟨u.val - (1 + P0.numInner), hu_sub_lt⟩, br, hur1, hrw, rfl⟩)
        have hPost_le : PostSubspace P v.val ≤ PostSubspace P1 (v.val - (1 + P0.numInner)) := by
          dsimp only [PostSubspace]
          refine Submodule.span_le.mpr ?_
          rintro z ⟨u, hvu, rfl⟩
          rw [hv_eq] at hvu
          obtain ⟨w', hw', hwu, hr1⟩ :=
            hLiftR_no_L (v.val - (1 + P0.numInner)) u.val (by dsimp only [LinearBP.size]; omega) hvu
          have hw_in : w' < P1.numInner := by
            by_contra hnot
            have hu_lt := u.isLt
            dsimp only [liftNodeR, P, mkNodeBP] at hwu hu_lt
            simp only [hnot, ↓reduceIte] at hwu
            omega
          have hu0 : u.val ≠ 0 := by have hle := hvu.le_and_lt.1; rw [← hv_eq] at hle; omega
          have hnL : ¬ u.val < 1 + P0.numInner := by
            rw [hwu]; dsimp only [liftNodeR]; simp [hw_in]
          have hnd := mkNodeBP_nodes_right q P0 P1 u hu0 hnL
          have hqeq : (P.nodes u).query =
              (P1.nodes ⟨u.val - (1 + P0.numInner), by
                have := u.isLt; dsimp only [P, mkNodeBP] at this; omega⟩).query := by
            dsimp only [P]; rw [hnd]
          have hw_eq : w' = u.val - (1 + P0.numInner) := by
            have hu_lt := u.isLt
            dsimp only [P, mkNodeBP, LinearBP.size] at hu_lt
            apply hLiftR_inj w' (u.val - (1 + P0.numInner)) hw' (by
              dsimp only [LinearBP.size]; omega)
            rw [← hwu]; dsimp only [liftNodeR]
            simp [show u.val - (1 + P0.numInner) < P1.numInner by omega]
            omega
          subst hw_eq
          rw [hqeq]
          exact Submodule.subset_span ⟨⟨u.val - (1 + P0.numInner), hw_in⟩, hr1, rfl⟩
        have hPostW' : PostSubspace P1 (v.val - (1 + P0.numInner)) ≤ W' := by
          dsimp only [PostSubspace]
          refine Submodule.span_le.mpr ?_
          rintro z ⟨u1, _, rfl⟩
          exact hP1_W' u1
        rw [eq_bot_iff]
        intro z ⟨hzPre, hzPost⟩
        have hzPre' := hPre_le hzPre
        have hzPost1 := hPost_le hzPost
        have hzW' : z ∈ W' := hPostW' hzPost1
        rcases Submodule.mem_sup.mp hzPre' with ⟨s, hs, p1, hp1, rfl⟩
        have hp1W' : p1 ∈ W' := by
          dsimp only [PreSubspace] at hp1
          refine Submodule.span_le.mpr ?_ hp1
          rintro y ⟨u1, _, _, _, rfl⟩
          exact hP1_W' u1
        have hsW' : s ∈ W' := by
          have heq : s = (s + p1) - p1 := by simp
          rw [heq]; exact W'.sub_mem hzW' hp1W'
        have hs0 : s = 0 := by
          have hinf : s ∈ Submodule.span (ZMod 2) {vecZMod q} ⊓ W' := ⟨hs, hsW'⟩
          rwa [hdisj, Submodule.mem_bot] at hinf
        rw [hs0, zero_add] at hzPost1 ⊢
        have hinf1 : p1 ∈ PreSubspace P1 (v.val - (1 + P0.numInner)) ⊓
            PostSubspace P1 (v.val - (1 + P0.numInner)) := ⟨hp1, hzPost1⟩
        rw [hP1_ro.2 ⟨v.val - (1 + P0.numInner), hv_sub_lt⟩ hreach1, Submodule.mem_bot] at hinf1
        exact hinf1

private theorem srTreeToLinearBP_stronglyRO {n : Nat} :
    ∀ t : SRTree n, t.IsTreeStronglyRO →
      IsStronglyReadOnce (srTreeToLinearBP t) ∧
      ∀ W : LinearSubspace n, t.AllQueriesIn W →
        ∀ i : Fin (srTreeToLinearBP t).numInner, vecZMod ((srTreeToLinearBP t).nodes i).query ∈ W := by
  intro t
  induction t with
  | leaf _ =>
      intro _
      refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun _ _ i => Fin.elim0 i⟩
  | node q c0 c1 ih0 ih1 =>
      rintro ⟨W', hq0, hdisj, hc0W', hc1W', hc0RO, hc1RO⟩
      obtain ⟨hP0_ro, hP0_W⟩ := ih0 hc0RO
      obtain ⟨hP1_ro, hP1_W⟩ := ih1 hc1RO
      dsimp only [srTreeToLinearBP]
      refine ⟨mkNodeBP_stronglyRO q W' _ _ hq0 hdisj hP0_ro hP1_ro
        (hP0_W W' hc0W') (hP1_W W' hc1W'), fun W hW i => ?_⟩
      rcases hW with ⟨_, hqW, h0W, h1W⟩
      by_cases hi0 : i.val = 0
      · rw [mkNodeBP_nodes_zero q _ _ i hi0]; exact hqW
      · by_cases hL : i.val < 1 + (srTreeToLinearBP c0).numInner
        · rw [mkNodeBP_nodes_left q _ _ i hi0 hL]
          exact hP0_W W h0W ⟨i.val - 1, by omega⟩
        · rw [mkNodeBP_nodes_right q _ _ i hi0 hL]
          exact hP1_W W h1W ⟨i.val - (1 + (srTreeToLinearBP c0).numInner), by
            have hlt := i.isLt; dsimp only [mkNodeBP] at hlt; omega⟩

/-- **Lemma 4 (`gpt22_lemma4_pdt_to_strongly_ro_bp`):**
Every deterministic parity decision tree `T : ParityDT n Bool` compiles to an equivalent
strongly read-once linear branching program `P : LinearBP n` of no larger leaf count
(`P.numInner ≤ T.leaves - 1`, `P.size ≤ 2 * T.leaves - 1`). -/
theorem gpt22_lemma4_pdt_to_strongly_ro_bp {n : Nat} (T : ParityDT n Bool) :
    ∃ P : LinearBP n,
      P.ComputesFn T.eval ∧
      IsStronglyReadOnce P ∧
      P.numInner ≤ T.leaves - 1 ∧
      P.size ≤ 2 * T.leaves - 1 := by
  have res := compileParityDTAux T ⊥ ⊤ isCompl_bot_top 0
  let P := srTreeToLinearBP res.1
  obtain ⟨hi, hs⟩ := srTreeToLinearBP_sizes res.1
  obtain ⟨hc, _hpos⟩ := srTree_innerCount_eq_leafCount_sub_one res.1
  refine ⟨P, ?_, (srTreeToLinearBP_stronglyRO res.1 res.2.2.2.1).1, ?_, ?_⟩
  · intro x
    rw [srTreeToLinearBP_eval_lift]
    exact res.2.2.2.2 x (fun r hr => by
      have hr0 : r = 0 := by simpa using hr
      rw [hr0, zero_dotProduct, zero_dotProduct])
  · rw [hi]; have := res.2.1; omega
  · dsimp only [LinearBP.size]; rw [hi, hs]; have := res.2.1; omega

/-! ## Section 3: Affine-Mixedness & Worst-Case `2^{n - d} - 1` Lower Bound (`Lemma 9`, `Theorem 11`) -/

/-- **Definition 7 (`IsDMixed`):** `f : Assignment n → Bool` is `d`-mixed if for every coordinate
subset `I` of size at most `n - d` and any two distinct partial assignments `σ ≠ τ` on `I`, the
restrictions `f|_σ` and `f|_τ` differ on at least one completion of `I`. -/
def IsDMixed (n d : Nat) (f : Assignment n → Bool) : Prop :=
  ∀ (I : Finset (Fin n)), I.card ≤ n - d →
    ∀ σ τ : I → Bool, σ ≠ τ →
      ∃ x : Assignment n,
        (∀ i : I, x i.1 = σ i) ∧
        f x ≠ f (fun j => if hj : j ∈ I then τ ⟨j, hj⟩ else x j)

/-- **Lemma 9 (`gpt22_lemma9_d_mixed_iff`):** `f` is `d`-mixed iff for every partial assignment
`σ` on `I` (`|I| ≤ n - d`) and every nonzero shift `c ≠ 0` supported inside `I`, there exists an
extension `x` of `σ` with `f x ≠ f (vecXor x c)`. -/
theorem gpt22_lemma9_d_mixed_iff (n d : Nat) (f : Assignment n → Bool) :
    IsDMixed n d f ↔
      ∀ (I : Finset (Fin n)), I.card ≤ n - d →
        ∀ (σ : I → Bool) (c : Assignment n), c ≠ vecZero n →
          (∀ j : Fin n, c j = true → j ∈ I) →
          ∃ x : Assignment n, (∀ i : I, x i.1 = σ i) ∧ f x ≠ f (vecXor x c) := by
  constructor
  · intro hMixed I hI σ c hc0 hsupp
    let τ : I → Bool := fun i => xor (σ i) (c i.1)
    have hne : σ ≠ τ := by
      intro heq
      apply hc0
      funext j
      by_cases hj : j ∈ I
      · have hjeq := congrFun heq ⟨j, hj⟩
        dsimp only [τ] at hjeq
        cases hs : σ ⟨j, hj⟩ <;> cases hc : c j <;> simp_all [vecZero]
      · cases hc : c j
        · rfl
        · exact False.elim (hj (hsupp j hc))
    obtain ⟨x, hxσ, hdiff⟩ := hMixed I hI σ τ hne
    refine ⟨x, hxσ, ?_⟩
    have hrep : (fun j => if hj : j ∈ I then τ ⟨j, hj⟩ else x j) = vecXor x c := by
      funext j
      by_cases hj : j ∈ I
      · simp only [hj, ↓reduceDIte, τ, vecXor, hxσ ⟨j, hj⟩]
      · have hcf : c j = false := by
          cases hc : c j
          · rfl
          · exact False.elim (hj (hsupp j hc))
        simp only [hj, ↓reduceDIte, vecXor, hcf, Bool.xor_false]
    rwa [← hrep]
  · intro hDiff I hI σ τ hne
    let c : Assignment n := fun j => if hj : j ∈ I then xor (σ ⟨j, hj⟩) (τ ⟨j, hj⟩) else false
    have hc0 : c ≠ vecZero n := by
      intro heq
      apply hne
      funext ⟨j, hj⟩
      have hj0 := congrFun heq j
      dsimp only [c, vecZero] at hj0
      simp only [hj, ↓reduceDIte] at hj0
      cases hs : σ ⟨j, hj⟩ <;> cases ht : τ ⟨j, hj⟩ <;> simp_all
    have hsupp : ∀ j : Fin n, c j = true → j ∈ I := by
      intro j hj
      by_contra hnot
      dsimp only [c] at hj
      simp only [hnot, ↓reduceDIte] at hj
      cases hj
    obtain ⟨x, hxσ, hdiff⟩ := hDiff I hI σ c hc0 hsupp
    refine ⟨x, hxσ, ?_⟩
    have hrep : vecXor x c = fun j => if hj : j ∈ I then τ ⟨j, hj⟩ else x j := by
      funext j
      by_cases hj : j ∈ I
      · simp only [vecXor, c, hj, ↓reduceDIte, hxσ ⟨j, hj⟩]
        cases hs : σ ⟨j, hj⟩ <;> cases ht : τ ⟨j, hj⟩ <;> rfl
      · simp only [vecXor, c, hj, ↓reduceDIte, Bool.xor_false]
    rwa [← hrep]

/-- **Definition 10 (`IsDAffineMixed`):** `f : Assignment n → Bool` is `d`-affine mixed if for
every affine subspace `a + V` with `d ≤ dim V` and every shift `c ∉ V`, there exists `z ∈ V` such
that `f (z ⊕ a) ≠ f ((z ⊕ a) ⊕ c)`. -/
def IsDAffineMixed (n d : Nat) (f : Assignment n → Bool) : Prop :=
  ∀ (V : LinearSubspace n) (a c : Assignment n),
    d ≤ subspaceDim V → vecZMod c ∉ V →
      ∃ z : Assignment n, vecZMod z ∈ V ∧ f (vecXor z a) ≠ f (vecXor (vecXor z a) c)

private theorem span_list_finrank_le {n : Nat} :
    ∀ l : List (Assignment n),
      subspaceDim (Submodule.span (ZMod 2) { w | ∃ q ∈ l, w = vecZMod q }) ≤ l.length
  | [] => by
      have hemp : { w : Fin n → ZMod 2 | ∃ q ∈ ([] : List (Assignment n)), w = vecZMod q } = ∅ := by
        ext; simp
      rw [hemp, Submodule.span_empty]
      simp [subspaceDim]
  | q :: qs => by
      have hset : { w : Fin n → ZMod 2 | ∃ r ∈ q :: qs, w = vecZMod r } =
          {vecZMod q} ∪ { w | ∃ r ∈ qs, w = vecZMod r } := by
        ext w; simp [eq_comm]
      rw [hset, Submodule.span_union]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) {vecZMod q})
        (Submodule.span (ZMod 2) { w | ∃ r ∈ qs, w = vecZMod r })
      have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {vecZMod q}) ≤ 1 := by
        by_cases hq : vecZMod q = 0
        · rw [hq, Submodule.span_zero_singleton]
          simp
        · rw [finrank_span_singleton hq]
      have hih := span_list_finrank_le qs
      dsimp only [subspaceDim] at hih ⊢
      simp only [List.length_cons]
      omega

/-- Every `d`-affine mixed Boolean function is `d`-mixed (`Lemma 9` + `Definition 10`). -/
theorem isDAffineMixed_to_isDMixed {n d : Nat} {f : Assignment n → Bool}
    (hAff : IsDAffineMixed n d f) : IsDMixed n d f := by
  classical
  rw [gpt22_lemma9_d_mixed_iff]
  intro I hI σ c hc0 hsupp
  by_cases hdn : n < d
  · have hI0 : I.card = 0 := by omega
    rw [Finset.card_eq_zero] at hI0
    subst hI0
    exfalso
    apply hc0
    funext j
    cases hc : c j
    · rfl
    · exact False.elim (Finset.notMem_empty j (hsupp j hc))
  · let l : List (Assignment n) := I.toList.map (fun i => vecUnit n i)
    let U : LinearSubspace n := Submodule.span (ZMod 2) { w | ∃ q ∈ l, w = vecZMod q }
    let V : LinearSubspace n := orthComp U
    have hUdim : subspaceDim U ≤ I.card := by
      calc subspaceDim U ≤ l.length := span_list_finrank_le l
        _ = I.toList.length := List.length_map _
        _ = I.card := Finset.length_toList I
    have hdimV : d ≤ subspaceDim V := by
      have hsum := subspaceDim_add_orthComp U
      change subspaceDim U + subspaceDim V = n at hsum
      omega
    have hc_not_V : vecZMod c ∉ V := by
      intro hcV
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, c j₀ = true := by
        by_contra hnone
        apply hc0
        funext j
        cases hc : c j
        · rfl
        · exact False.elim (hnone ⟨j, hc⟩)
      have hjI : j₀ ∈ I := hsupp j₀ hj₀
      have hunit_mem : vecZMod (vecUnit n j₀) ∈ U := by
        refine Submodule.subset_span ⟨vecUnit n j₀, ?_, rfl⟩
        exact List.mem_map.mpr ⟨j₀, Finset.mem_toList.mpr hjI, rfl⟩
      have hdot : vecZMod c ⬝ᵥ vecZMod (vecUnit n j₀) = 0 := hcV _ hunit_mem
      have hdot1 : f2Dot c (vecUnit n j₀) = true := by
        rw [f2Dot_unit_right]; exact hj₀
      have hdot0 : f2Dot c (vecUnit n j₀) = false := (f2Dot_eq_false_iff_dot _ _).mpr hdot
      rw [hdot1] at hdot0
      cases hdot0
    let a : Assignment n := fun j => if hj : j ∈ I then σ ⟨j, hj⟩ else false
    obtain ⟨z, hzV, hdiff⟩ := hAff V a c hdimV hc_not_V
    refine ⟨vecXor z a, ?_, hdiff⟩
    rintro ⟨j, hj⟩
    have hunit_mem : vecZMod (vecUnit n j) ∈ U := by
      refine Submodule.subset_span ⟨vecUnit n j, ?_, rfl⟩
      exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩
    have hdot : vecZMod z ⬝ᵥ vecZMod (vecUnit n j) = 0 := hzV _ hunit_mem
    have hzj : f2Dot z (vecUnit n j) = false := (f2Dot_eq_false_iff_dot _ _).mpr hdot
    rw [f2Dot_unit_right] at hzj
    simp only [vecXor, hzj, Bool.false_xor, a, hj, ↓reduceDIte]

/-- Every `d`-directional affine disperser is `d`-affine mixed (`Definition 12` → `Definition 10`). -/
theorem isDirectionalAffineDisperser_to_dAffineMixed {n d : Nat} {f : Assignment n → Bool}
    (hDisp : IsDirectionalAffineDisperser n d f) : IsDAffineMixed n d f := by
  intro V a c hdim hc_not_V
  have hc0 : c ≠ vecZero n := by
    intro h0
    subst h0
    rw [vecZMod_zero] at hc_not_V
    exact hc_not_V V.zero_mem
  obtain ⟨x, y, hxV, hyV, hdiff⟩ := hDisp c hc0 V a hdim
  rcases hbx : dirDeriv c f x with _ | _ <;> rcases hby : dirDeriv c f y with _ | _
  · exfalso; exact hdiff (hbx.trans hby.symm)
  · refine ⟨vecXor y a, hyV, ?_⟩
    have hya : vecXor (vecXor y a) a = y := vecXor_cancel_right y a
    rw [hya]
    dsimp only [dirDeriv] at hby
    cases fy : f y <;> cases fyc : f (vecXor y c) <;> simp_all
  · refine ⟨vecXor x a, hxV, ?_⟩
    have hxa : vecXor (vecXor x a) a = x := vecXor_cancel_right x a
    rw [hxa]
    dsimp only [dirDeriv] at hbx
    cases fx : f x <;> cases fxc : f (vecXor x c) <;> simp_all
  · exfalso; exact hdiff (hbx.trans hby.symm)

private theorem exists_subspace_lt_dim_diff {n d : Nat} {f : Assignment n → Bool}
    (hMixed : IsDAffineMixed n d f) {V : LinearSubspace n} (a : Assignment n)
    (hdim : d + 1 ≤ subspaceDim V) :
    ∃ x y : Assignment n, vecZMod x ∈ V ∧ vecZMod y ∈ V ∧ f (vecXor x a) ≠ f (vecXor y a) := by
  have hpos : 0 < subspaceDim V := by omega
  have hne_bot : V ≠ ⊥ := by
    intro hbot
    rw [hbot] at hpos
    simp [subspaceDim] at hpos
  obtain ⟨w, hwV, hw0⟩ : ∃ w ∈ V, w ≠ 0 := by
    by_contra hnone
    apply hne_bot
    ext z
    simp only [Submodule.mem_bot]
    constructor
    · intro hz
      by_contra hz0
      exact hnone ⟨z, hz, hz0⟩
    · rintro rfl; exact V.zero_mem
  let L : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {⟨w, hwV⟩}
  obtain ⟨V'_sub, h_sub⟩ := L.exists_isCompl
  let V' : LinearSubspace n := V'_sub.map V.subtype
  have hV'le : V' ≤ V := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hz
    exact y.2
  have hL1 : Module.finrank (ZMod 2) L = 1 := by
    refine finrank_span_singleton ?_
    intro h0
    exact hw0 (congrArg Subtype.val h0)
  have hdimV' : d ≤ subspaceDim V' := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V'_sub
    rw [h_sub.codisjoint.eq_top, h_sub.disjoint.eq_bot] at hsum
    simp only [finrank_top, finrank_bot, add_zero, hL1] at hsum
    have hmap : subspaceDim V' = Module.finrank (ZMod 2) V'_sub :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype V.injective_subtype V'_sub).symm
    have hV_fin : Module.finrank (ZMod 2) V = subspaceDim V := rfl
    rw [hmap]
    omega
  have hw_not_V' : vecZMod (zmodToVec w) ∉ V' := by
    rw [vecZMod_zmodToVec]
    intro hwV'
    obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp hwV'
    have hyL : y ∈ L := Submodule.mem_span_singleton.mpr ⟨1, Subtype.ext (by simp [hyw.symm])⟩
    have hyinf : y ∈ L ⊓ V'_sub := ⟨hyL, hy⟩
    rw [h_sub.disjoint.eq_bot, Submodule.mem_bot] at hyinf
    apply hw0
    simp [← hyw, hyinf]
  obtain ⟨z, hzV', hdiff⟩ := hMixed V' a (zmodToVec w) hdimV' hw_not_V'
  refine ⟨z, vecXor z (zmodToVec w), hV'le hzV', ?_, ?_⟩
  · rw [vecZMod_xor, vecZMod_zmodToVec]
    exact V.add_mem (hV'le hzV') hwV
  · rwa [vecXor_assoc, vecXor_comm (zmodToVec w) a, ← vecXor_assoc]

private theorem exists_assignment_of_linearIndependent {n : Nat} (qs : List (Assignment n))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin qs.length => vecZMod (qs[i])))
    (bs : Fin qs.length → Bool) :
    ∃ x : Assignment n, ∀ i : Fin qs.length, f2Dot (qs[i]) x = bs i := by
  classical
  let Q : LinearSubspace n := Submodule.span (ZMod 2) (Set.range (fun i : Fin qs.length => vecZMod (qs[i])))
  let toSpan : (Fin qs.length → ZMod 2) →ₗ[ZMod 2] Q :=
    { toFun := fun c => ⟨∑ i : Fin qs.length, c i • vecZMod (qs[i]),
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun c₁ c₂ => Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun r c => Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, SetLike.val_smul,
          RingHom.id_apply] }
  have hbij : Function.Bijective toSpan := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      have hc0 : ∑ i : Fin qs.length, c i • vecZMod (qs[i]) = 0 := congrArg Subtype.val hc
      funext i
      exact Fintype.linearIndependent_iff.mp hli c hc0 i
    · rintro ⟨v, hv⟩
      induction hv using Submodule.span_induction with
      | mem _ hmem =>
          obtain ⟨i, rfl⟩ := hmem
          refine ⟨Pi.single i (1 : ZMod 2), Subtype.ext ?_⟩
          dsimp only [toSpan, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj])
            (fun h => False.elim (h (Finset.mem_univ _)))]
          simp
      | zero => exact ⟨0, Subtype.ext (by simp [toSpan])⟩
      | add _ _ _ _ ha hb =>
          obtain ⟨ca, hca⟩ := ha
          obtain ⟨cb, hcb⟩ := hb
          exact ⟨ca + cb, by rw [map_add, hca, hcb]; rfl⟩
      | smul r _ _ ha =>
          obtain ⟨ca, hca⟩ := ha
          exact ⟨r • ca, by rw [map_smul, hca]; rfl⟩
  let e : (Fin qs.length → ZMod 2) ≃ₗ[ZMod 2] Q := LinearEquiv.ofBijective toSpan hbij
  let evalTarget : (Fin qs.length → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun c => ∑ i : Fin qs.length, c i * (if bs i then 1 else 0)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  obtain ⟨W, hQW⟩ := Q.exists_isCompl
  let proj : (Fin n → ZMod 2) →ₗ[ZMod 2] Q := Q.projectionOnto W hQW
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := evalTarget.comp (e.symm.toLinearMap.comp proj)
  let x : Assignment n := zmodToVec ((dotDualEquiv n).symm ψ)
  refine ⟨x, fun i => ?_⟩
  have hmem : vecZMod (qs[i]) ∈ Q := Submodule.subset_span ⟨i, rfl⟩
  have he_single : e (Pi.single i (1 : ZMod 2)) = ⟨vecZMod (qs[i]), hmem⟩ := by
    apply Subtype.ext
    dsimp only [e, LinearEquiv.ofBijective_apply, toSpan, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp
  have hdot : vecZMod (qs[i]) ⬝ᵥ vecZMod x = if bs i then 1 else 0 := by
    rw [vecZMod_zmodToVec, dotProduct_comm]
    have happly : dotDualEquiv n ((dotDualEquiv n).symm ψ) (vecZMod (qs[i])) = ψ (vecZMod (qs[i])) :=
      LinearMap.congr_fun ((dotDualEquiv n).apply_symm_apply ψ) _
    change dotDualEquiv n ((dotDualEquiv n).symm ψ) (vecZMod (qs[i])) = if bs i then 1 else 0
    rw [happly]
    dsimp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, proj]
    rw [Submodule.projectionOnto_apply_left hQW ⟨vecZMod (qs[i]), hmem⟩]
    rw [← he_single, e.symm_apply_apply]
    dsimp only [evalTarget, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp
  cases hbi : bs i
  · rw [hbi] at hdot
    exact (f2Dot_eq_false_iff_dot _ _).mpr (by simpa using hdot)
  · rw [hbi] at hdot
    exact (f2Dot_eq_true_iff_dot _ _).mpr (by simpa using hdot)

private theorem bpPath_edges_length {n : Nat} {P : LinearBP n} :
    ∀ {u w : Nat} (q : BPPath P u w), q.edges.length = q.queries.length
  | _, _, .nil _ _ => rfl
  | _, _, .cons _ _ _ rest => by simp [BPPath.edges, BPPath.queries, bpPath_edges_length rest]

private theorem bpPath_exists_accepts_of_weaklyRO {n : Nat} {P : LinearBP n}
    (hw : IsWeaklyReadOnce P) {v : Nat} (p : BPPath P 0 v) :
    ∃ x : Assignment n, p.accepts x = true := by
  obtain ⟨hli, _⟩ := weaklyReadOnce_path_linearIndependent hw p
  let target : Fin p.queries.length → Bool := fun i =>
    (p.edges.get ⟨i.val, by rw [bpPath_edges_length p]; exact i.isLt⟩).2
  obtain ⟨x, hx⟩ := exists_assignment_of_linearIndependent p.queries hli target
  refine ⟨x, ?_⟩
  suffices hgen : ∀ {u w : Nat} (q : BPPath P u w) (qs_bs : Fin q.queries.length → Bool),
      (∀ i : Fin q.queries.length, f2Dot (q.queries[i]) x = qs_bs i) →
      (∀ i : Fin q.queries.length, qs_bs i =
        (q.edges.get ⟨i.val, by rw [bpPath_edges_length q]; exact i.isLt⟩).2) →
      q.accepts x = true by
    exact hgen p target hx (fun _ => rfl)
  intro u w q qs_bs hq hbs
  induction q with
  | nil _ _ => rfl
  | cons hu b _ rest ih =>
      dsimp only [BPPath.accepts]
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨(hq ⟨0, by simp [BPPath.queries]⟩).trans (hbs ⟨0, by simp [BPPath.queries]⟩),
        ih (fun i => qs_bs ⟨i.val + 1, by simp [BPPath.queries]⟩)
          (fun i => hq ⟨i.val + 1, by simp [BPPath.queries]⟩)
          (fun i => hbs ⟨i.val + 1, by simp [BPPath.queries]⟩)⟩

private theorem bpPath_querySpan_dim_le {n : Nat} {P : LinearBP n} {u v : Nat} (p : BPPath P u v) :
    subspaceDim p.querySpan ≤ p.length := by
  rw [← p.queries_length_eq]
  exact span_list_finrank_le p.queries

private theorem sum_range_pow_two_eq (m : Nat) :
    ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hmul : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

private theorem list_ofFn_snoc_eq {α : Type*} {k : Nat} (w : Fin (k + 1) → α) :
    List.ofFn (fun i : Fin k => w i.castSucc) ++ [w (Fin.last k)] = List.ofFn w := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik])]
      simp [Fin.castSucc]
    · have hieq : i = k := by simp at hi1; omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      have h0 : i - (List.ofFn fun i_1 : Fin i => w i_1.castSucc).length = 0 := by simp
      simp only [h0, List.getElem_singleton]
      rfl

private theorem thm11_no_early_sink {n d : Nat} {f : Assignment n → Bool} {P : LinearBP n}
    (hComp : P.ComputesFn f) (hs : IsStronglyReadOnce P) (hMixed : IsDAffineMixed n d f)
    {v : Nat} (p : BPPath P 0 v) (hlen : p.length < n - d) : v < P.numInner := by
  by_contra hsink
  have hge : P.numInner ≤ v := Nat.le_of_not_lt hsink
  have hw := isStronglyReadOnce_to_weaklyReadOnce hs
  obtain ⟨x₀, hx₀⟩ := bpPath_exists_accepts_of_weaklyRO hw p
  have hpost0 : PostSubspace P v = ⊥ := postSubspace_sink P hge
  have hdisj : p.querySpan ⊓ PostSubspace P v = ⊥ := by rw [hpost0, inf_bot_eq]
  obtain ⟨b, _, hcan⟩ := bpPath_canonical_rep p (PostSubspace P v) hdisj hx₀
  let V : LinearSubspace n := orthComp p.querySpan
  have hdim_q : subspaceDim p.querySpan ≤ p.length := bpPath_querySpan_dim_le p
  have hdimV : d + 1 ≤ subspaceDim V := by
    have hsum := subspaceDim_add_orthComp p.querySpan
    change subspaceDim p.querySpan + subspaceDim V = n at hsum
    omega
  obtain ⟨z₁, z₂, hz₁, hz₂, hdiff⟩ := exists_subspace_lt_dim_diff hMixed b hdimV
  have hacc1 : p.accepts (vecXor z₁ b) = true := by
    rw [hcan, vecXor_assoc, vecXor_self, vecXor_zero_right]; exact hz₁
  have hacc2 : p.accepts (vecXor z₂ b) = true := by
    rw [hcan, vecXor_assoc, vecXor_self, vecXor_zero_right]; exact hz₂
  have hev1 : f (vecXor z₁ b) =
      P.sinkLabel ⟨v - P.numInner, by have := p.end_lt; dsimp only [LinearBP.size] at this; omega⟩ := by
    rw [← hComp, LinearBP.eval, evalAt_of_bpPath_accepts p (vecXor z₁ b) hacc1]
    exact P.evalAt_sink p.end_lt hge _
  have hev2 : f (vecXor z₂ b) =
      P.sinkLabel ⟨v - P.numInner, by have := p.end_lt; dsimp only [LinearBP.size] at this; omega⟩ := by
    rw [← hComp, LinearBP.eval, evalAt_of_bpPath_accepts p (vecXor z₂ b) hacc2]
    exact P.evalAt_sink p.end_lt hge _
  exact hdiff (hev1.trans hev2.symm)

private theorem thm11_paths_unique_at_vertex_half {n d : Nat} {f : Assignment n → Bool} {P : LinearBP n}
    (hComp : P.ComputesFn f) (hs : IsStronglyReadOnce P) (hMixed : IsDAffineMixed n d f)
    {v : Nat} (p q : BPPath P 0 v) (hp : p.length < n - d)
    {ℓ : Fin n → ZMod 2} (hℓ_q : ℓ ∈ q.querySpan) (hℓ_not_p : ℓ ∉ p.querySpan) : False := by
  have hw := isStronglyReadOnce_to_weaklyReadOnce hs
  obtain ⟨x₀, hx₀⟩ := bpPath_exists_accepts_of_weaklyRO hw p
  let Q' : LinearSubspace n := p.querySpan ⊔ Submodule.span (ZMod 2) {ℓ}
  have hQ'_pre : Q' ≤ PreSubspace P v := sup_le (bpPath_querySpan_le_preSubspace p)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bpPath_querySpan_le_preSubspace q hℓ_q)))
  have hreach : CanReach P 0 v := ⟨p⟩
  have hdisj_pre := stronglyRO_pre_inf_post_eq_bot hs hreach
  have hdisj : Q' ⊓ PostSubspace P v = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right (PostSubspace P v) hQ'_pre).trans (le_of_eq hdisj_pre))
  obtain ⟨C, hQC⟩ := p.querySpan.exists_isCompl
  have hℓ_split : ∃ c0 ∈ p.querySpan, ∃ c1 ∈ C, c0 + c1 = ℓ := by
    have htop : ℓ ∈ p.querySpan ⊔ C := by rw [hQC.codisjoint.eq_top]; trivial
    exact Submodule.mem_sup.mp htop
  obtain ⟨c0, hc0, c1, hc1, hc_sum⟩ := hℓ_split
  have hc1_ne : c1 ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hc_sum
    subst hc_sum
    exact hℓ_not_p hc0
  have hc1_mem : c1 ∈ Q' := by
    have heq : c1 = ℓ - c0 := eq_sub_of_add_eq' hc_sum
    rw [heq]
    exact Q'.sub_mem (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.mem_sup_left hc0)
  have hQ'_eq : Q' = p.querySpan ⊔ Submodule.span (ZMod 2) {c1} := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Submodule.span_singleton_le_iff_mem, ← hc_sum]
      exact Submodule.add_mem_sup hc0 (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hc1_mem
  obtain ⟨C', hC'le, hQ'C'⟩ := splitComplementOfMem hQC hc1 hc1_ne
  obtain ⟨x1, hx1_p, hx1_c1⟩ :=
    exists_coset_point_for_split hQC hc1 hc1_ne C' hC'le hQ'C' (vecZMod x₀) false
  obtain ⟨x2, hx2_p, hx2_c1⟩ :=
    exists_coset_point_for_split hQC hc1 hc1_ne C' hC'le hQ'C' (vecZMod x₀) true
  have hacc1 : p.accepts (zmodToVec x1) = true :=
    bpPath_accepts_of_dot_sub_zero p hx₀ fun r hr => by
      rw [vecZMod_zmodToVec, dotProduct_sub, sub_eq_zero]
      exact hx1_p (vecZMod r) (Submodule.subset_span ⟨r, hr, rfl⟩)
  have hacc2 : p.accepts (zmodToVec x2) = true :=
    bpPath_accepts_of_dot_sub_zero p hx₀ fun r hr => by
      rw [vecZMod_zmodToVec, dotProduct_sub, sub_eq_zero]
      exact hx2_p (vecZMod r) (Submodule.subset_span ⟨r, hr, rfl⟩)
  obtain ⟨a1, ha1_post, ha1_Q'⟩ := canonical_coset_shift_exists Q' (PostSubspace P v) hdisj (zmodToVec x1)
  obtain ⟨a2, ha2_post, ha2_Q'⟩ := canonical_coset_shift_exists Q' (PostSubspace P v) hdisj (zmodToVec x2)
  have hc1_not_orth : vecZMod (vecXor a1 a2) ∉ orthComp Q' := by
    intro hmem
    have hdot_xor := hmem c1 hc1_mem
    have hdot1 : c1 ⬝ᵥ vecZMod a1 = 0 := by
      have hsub := ha1_Q' c1 hc1_mem
      rw [dotProduct_comm, dotProduct_sub, vecZMod_zmodToVec, hx1_c1] at hsub
      simpa using hsub
    have hdot2 : c1 ⬝ᵥ vecZMod a2 = 1 := by
      have hsub := ha2_Q' c1 hc1_mem
      rw [dotProduct_comm, dotProduct_sub, vecZMod_zmodToVec, hx2_c1] at hsub
      exact (sub_eq_zero.mp (by simpa using hsub)).symm
    have hsum_dot : vecZMod (vecXor a1 a2) ⬝ᵥ c1 = 1 := by
      rw [vecZMod_xor, add_dotProduct, dotProduct_comm _ c1, dotProduct_comm _ c1, hdot1, hdot2, zero_add]
    rw [hsum_dot] at hdot_xor
    exact one_ne_zero hdot_xor
  have hdimQ' : subspaceDim Q' ≤ p.length + 1 := by
    rw [hQ'_eq]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq p.querySpan (Submodule.span (ZMod 2) {c1})
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {c1}) ≤ 1 := by
      rw [finrank_span_singleton hc1_ne]
    have hdp := bpPath_querySpan_dim_le p
    dsimp only [subspaceDim] at hdp ⊢
    omega
  have hdimV' : d ≤ subspaceDim (orthComp Q') := by
    have hsum := subspaceDim_add_orthComp Q'
    change subspaceDim Q' + subspaceDim (orthComp Q') = n at hsum
    omega
  obtain ⟨z, hzV', hdiff⟩ := hMixed (orthComp Q') a1 (vecXor a1 a2) hdimV' hc1_not_orth
  have hza1_acc : p.accepts (vecXor z a1) = true := by
    refine bpPath_accepts_of_dot_sub_zero p hacc1 fun r hr => ?_
    have hrQ' : vecZMod r ∈ Q' := Submodule.mem_sup_left (Submodule.subset_span ⟨r, hr, rfl⟩)
    have hzr : vecZMod z ⬝ᵥ vecZMod r = 0 := hzV' _ hrQ'
    have har : vecZMod r ⬝ᵥ (vecZMod (zmodToVec x1) - vecZMod a1) = 0 := by
      rw [dotProduct_comm]; exact ha1_Q' _ hrQ'
    rw [vecZMod_xor, dotProduct_sub, dotProduct_add, dotProduct_comm (vecZMod r) (vecZMod z), hzr,
      zero_add, ← dotProduct_sub, dotProduct_sub]
    rw [dotProduct_sub, sub_eq_zero] at har
    rw [har, sub_self]
  have hza2_eq : vecXor (vecXor z a1) (vecXor a1 a2) = vecXor z a2 := by
    rw [vecXor_assoc, ← vecXor_assoc a1 a1 a2, vecXor_self, vecXor_zero_left]
  rw [hza2_eq] at hdiff
  have hza2_acc : p.accepts (vecXor z a2) = true := by
    refine bpPath_accepts_of_dot_sub_zero p hacc2 fun r hr => ?_
    have hrQ' : vecZMod r ∈ Q' := Submodule.mem_sup_left (Submodule.subset_span ⟨r, hr, rfl⟩)
    have hzr : vecZMod z ⬝ᵥ vecZMod r = 0 := hzV' _ hrQ'
    have har : vecZMod r ⬝ᵥ (vecZMod (zmodToVec x2) - vecZMod a2) = 0 := by
      rw [dotProduct_comm]; exact ha2_Q' _ hrQ'
    rw [vecZMod_xor, dotProduct_sub, dotProduct_add, dotProduct_comm (vecZMod r) (vecZMod z), hzr,
      zero_add, ← dotProduct_sub, dotProduct_sub]
    rw [dotProduct_sub, sub_eq_zero] at har
    rw [har, sub_self]
  have hev1 : f (vecXor z a1) = P.evalAt v p.end_lt (vecXor z a1) := by
    rw [← hComp, LinearBP.eval, evalAt_of_bpPath_accepts p _ hza1_acc]
  have hev2 : f (vecXor z a2) = P.evalAt v p.end_lt (vecXor z a2) := by
    rw [← hComp, LinearBP.eval, evalAt_of_bpPath_accepts p _ hza2_acc]
  have ha12_orth : vecZMod (vecXor a1 a2) ∈ orthComp (EffPostSubspace P v) := by
    intro w hw
    have hw_post : w ∈ PostSubspace P v := effPostSubspace_le_postSubspace P v hw
    rw [vecZMod_xor, add_dotProduct]
    have h1 := ha1_post w hw_post
    have h2 := ha2_post w hw_post
    rw [h1, h2, add_zero]
  have hev_eq := effEval_invariant_of_orthComp_effPost P v p.end_lt ha12_orth (vecXor z a1)
  rw [hza2_eq] at hev_eq
  exact hdiff (hev1.trans (hev_eq.symm.trans hev2.symm))

private theorem thm11_paths_unique_at_vertex {n d : Nat} {f : Assignment n → Bool} {P : LinearBP n}
    (hComp : P.ComputesFn f) (hs : IsStronglyReadOnce P) (hMixed : IsDAffineMixed n d f)
    {v : Nat} (p q : BPPath P 0 v) (hp : p.length < n - d) (hq : q.length < n - d) :
    p.edges = q.edges := by
  classical
  by_contra hne
  by_cases hspan : p.querySpan = q.querySpan
  · have hw := isStronglyReadOnce_to_weaklyReadOnce hs
    obtain ⟨x1, hx1⟩ := bpPath_exists_accepts_of_weaklyRO hw p
    obtain ⟨x2, hx2⟩ := bpPath_exists_accepts_of_weaklyRO hw q
    have hreach : CanReach P 0 v := ⟨p⟩
    have hdisj_pre := stronglyRO_pre_inf_post_eq_bot hs hreach
    have hp_disj : p.querySpan ⊓ PostSubspace P v = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_right _ (bpPath_querySpan_le_preSubspace p)).trans (le_of_eq hdisj_pre))
    have hq_disj : q.querySpan ⊓ PostSubspace P v = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_right _ (bpPath_querySpan_le_preSubspace q)).trans (le_of_eq hdisj_pre))
    obtain ⟨a, ha_post, ha_can⟩ := bpPath_canonical_rep p (PostSubspace P v) hp_disj hx1
    obtain ⟨b, hb_post, hb_can⟩ := bpPath_canonical_rep q (PostSubspace P v) hq_disj hx2
    have hab_not_orth : vecZMod (vecXor a b) ∉ orthComp p.querySpan := by
      intro hmem
      have hpa : p.accepts a = true := by
        rw [ha_can, vecXor_self, vecZMod_zero]; exact (orthComp _).zero_mem
      have hqa : q.accepts a = true := by
        rw [hb_can, ← hspan]; exact hmem
      exact bpPath_accepts_disjoint_of_edges_ne p q hne a hpa hqa
    have hdimV : d ≤ subspaceDim (orthComp p.querySpan) := by
      have hsum := subspaceDim_add_orthComp p.querySpan
      have hdp := bpPath_querySpan_dim_le p
      change subspaceDim p.querySpan + subspaceDim (orthComp p.querySpan) = n at hsum
      omega
    obtain ⟨z, hzV, hdiff⟩ := hMixed (orthComp p.querySpan) a (vecXor a b) hdimV hab_not_orth
    have hzb_eq : vecXor (vecXor z a) (vecXor a b) = vecXor z b := by
      rw [vecXor_assoc, ← vecXor_assoc a a b, vecXor_self, vecXor_zero_left]
    rw [hzb_eq] at hdiff
    have hza_acc : p.accepts (vecXor z a) = true := by
      rw [ha_can, vecXor_assoc, vecXor_self, vecXor_zero_right]; exact hzV
    have hzb_acc : q.accepts (vecXor z b) = true := by
      rw [hb_can, vecXor_assoc, vecXor_self, vecXor_zero_right, ← hspan]; exact hzV
    have hev1 : f (vecXor z a) = P.evalAt v p.end_lt (vecXor z a) := by
      rw [← hComp, LinearBP.eval, evalAt_of_bpPath_accepts p _ hza_acc]
    have hev2 : f (vecXor z b) = P.evalAt v q.end_lt (vecXor z b) := by
      rw [← hComp, LinearBP.eval, evalAt_of_bpPath_accepts q _ hzb_acc]
    have hab_orth : vecZMod (vecXor a b) ∈ orthComp (EffPostSubspace P v) := by
      intro w hw
      have hw_post : w ∈ PostSubspace P v := effPostSubspace_le_postSubspace P v hw
      rw [vecZMod_xor, add_dotProduct]
      have h1 := ha_post w hw_post
      have h2 := hb_post w hw_post
      rw [h1, h2, add_zero]
    have hev_eq := effEval_invariant_of_orthComp_effPost P v p.end_lt hab_orth (vecXor z a)
    rw [hzb_eq] at hev_eq
    have hev2' : f (vecXor z b) = P.evalAt v p.end_lt (vecXor z b) := hev2
    exact hdiff (hev1.trans (hev_eq.symm.trans hev2'.symm))
  · have hsub : ∃ ℓ, (ℓ ∈ q.querySpan ∧ ℓ ∉ p.querySpan) ∨ (ℓ ∈ p.querySpan ∧ ℓ ∉ q.querySpan) := by
      by_contra hnone
      apply hspan
      ext ℓ
      constructor
      · intro hℓp
        by_contra hℓq
        exact hnone ⟨ℓ, Or.inr ⟨hℓp, hℓq⟩⟩
      · intro hℓq
        by_contra hℓp
        exact hnone ⟨ℓ, Or.inl ⟨hℓq, hℓp⟩⟩
    obtain ⟨ℓ, ⟨hℓq, hℓp⟩ | ⟨hℓp, hℓq⟩⟩ := hsub
    · exact thm11_paths_unique_at_vertex_half hComp hs hMixed p q hp hℓq hℓp
    · exact thm11_paths_unique_at_vertex_half hComp hs hMixed q p hq hℓp hℓq

private def traceWord {n d : Nat} (P : LinearBP n)
    (hNoSink : ∀ {v : Nat} (p : BPPath P 0 v), p.length < n - d → v < P.numInner) :
    ∀ {k : Nat} (_hk : k < n - d) (w : Fin k → Bool),
      Σ v : Nat, { p : BPPath P 0 v // p.length = k ∧ p.edges.map Prod.snd = List.ofFn w }
  | 0, _, _ => ⟨0, .nil 0 P.nonempty, rfl, rfl⟩
  | k + 1, hk, w =>
      let prev := traceWord P hNoSink (by omega) (fun i => w i.castSucc)
      have hv : prev.1 < P.numInner := hNoSink prev.2.1 (by rw [prev.2.2.1]; omega)
      ⟨P.child ⟨prev.1, hv⟩ (w (Fin.last k)),
       prev.2.1.snoc hv (w (Fin.last k)) rfl,
       by simp [prev.2.2.1],
       by simp [prev.2.2.2, list_ofFn_snoc_eq]⟩

private theorem thm11_trace_edges_eq {n d : Nat} {f : Assignment n → Bool} {P : LinearBP n}
    (hComp : P.ComputesFn f) (hs : IsStronglyReadOnce P) (hMixed : IsDAffineMixed n d f)
    {v₁ v₂ : Nat} (p₁ : BPPath P 0 v₁) (p₂ : BPPath P 0 v₂)
    (hp1 : p₁.length < n - d) (hp2 : p₂.length < n - d) (hveq : v₁ = v₂) :
    p₁.edges = p₂.edges := by
  subst hveq
  exact thm11_paths_unique_at_vertex hComp hs hMixed p₁ p₂ hp1 hp2

/-- **Theorem 11 (`gpt22_thm11_strongly_ro_worst_case_lb`):**
Any strongly read-once linear branching program computing a `d`-affine mixed Boolean function on
`n` variables has at least `2 ^ (n - d) - 1` inner vertices (and hence total size at least
`2 ^ (n - d) - 1`). -/
theorem gpt22_thm11_strongly_ro_worst_case_lb {n d : Nat} {f : Assignment n → Bool}
    {P : LinearBP n} (hComp : P.ComputesFn f) (hs : IsStronglyReadOnce P)
    (hMixed : IsDAffineMixed n d f) :
    2 ^ (n - d) - 1 ≤ P.numInner ∧ 2 ^ (n - d) - 1 ≤ P.size := by
  have hNoSink : ∀ {v : Nat} (p : BPPath P 0 v), p.length < n - d → v < P.numInner :=
    fun p hlen => thm11_no_early_sink hComp hs hMixed p hlen
  let Dom := Σ k : Fin (n - d), (Fin k.val → Bool)
  let φ : Dom → Fin P.numInner := fun ⟨k, w⟩ =>
    let res := traceWord P hNoSink k.isLt w
    ⟨res.1, hNoSink res.2.1 (by rw [res.2.2.1]; exact k.isLt)⟩
  have hinj : Function.Injective φ := by
    rintro ⟨k₁, w₁⟩ ⟨k₂, w₂⟩ heq
    have hv : (traceWord P hNoSink k₁.isLt w₁).1 = (traceWord P hNoSink k₂.isLt w₂).1 :=
      congrArg Fin.val heq
    have hed : (traceWord P hNoSink k₁.isLt w₁).2.1.edges =
        (traceWord P hNoSink k₂.isLt w₂).2.1.edges :=
      thm11_trace_edges_eq hComp hs hMixed
        (traceWord P hNoSink k₁.isLt w₁).2.1
        (traceWord P hNoSink k₂.isLt w₂).2.1
        (by rw [(traceWord P hNoSink k₁.isLt w₁).2.2.1]; exact k₁.isLt)
        (by rw [(traceWord P hNoSink k₂.isLt w₂).2.2.1]; exact k₂.isLt)
        hv
    have hofFn : List.ofFn w₁ = List.ofFn w₂ := by
      rw [← (traceWord P hNoSink k₁.isLt w₁).2.2.2,
          ← (traceWord P hNoSink k₂.isLt w₂).2.2.2, hed]
    have hlen : k₁.val = k₂.val := by
      have := congrArg List.length hofFn
      simpa [List.length_ofFn] using this
    have hk_eq : k₁ = k₂ := Fin.ext hlen
    subst hk_eq
    have hw_eq : w₁ = w₂ := by
      funext i
      have hget := congrArg (fun l => l[i.val]?) hofFn
      simpa [List.getElem?_ofFn, i.isLt] using hget
    exact congrArg (Sigma.mk k₁) hw_eq
  have hcard : Fintype.card Dom ≤ Fintype.card (Fin P.numInner) :=
    Fintype.card_le_of_injective φ hinj
  have hdom : Fintype.card Dom = 2 ^ (n - d) - 1 := by
    dsimp only [Dom]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Finset.sum_fin_eq_sum_range]
    have hsum_eq : ∑ x ∈ Finset.range (n - d),
        (if h : x < n - d then 2 ^ x else 0) = ∑ x ∈ Finset.range (n - d), 2 ^ x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      simp [hx]
    rw [hsum_eq, sum_range_pow_two_eq]
  rw [hdom, Fintype.card_fin] at hcard
  exact ⟨hcard, hcard.trans (Nat.le_add_right _ _)⟩

end PNP.GPT22LinearBPAndAffineMixedCore

