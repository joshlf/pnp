/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PropositionalRamseyCore
import PNP.ImplicitProofSystemsCore
import PNP.ProofComplexityGeneratorsCore

/-!
# Structured Pigeonhole Principle (`SPHP`), Circuit-Compressed Structures, & Tournament `DomSet`

This module formalizes the combinatorial and propositional foundations of Jan Krajíček's
*Structured Pigeonhole Principle, Search Problems and Hard Tautologies*
(*The Journal of Symbolic Logic* 70(2):619–630, 2005, `doi:10.2178/jsl/1120224731`),
uniting circuit-compressed exponential structures, the tournament dominating-set principle
`DomSet(n)`, the Erdős–Szekeres finite Ramsey principle, Erdős's (1963) paradoxical
tournaments, and exact propositional CNF encodings:

1. **Section 1 — Finite Relational Structures, Bit-Vector Vertices, & Circuit-Compressed
   Exponential Structures (`RelStruct`, `ExpStruct`, `ExpTournament`, `ExpGraph`, `PullbackMap`):**
   - Defines binary relational structures `RelStruct N` on `Fin N` (tournaments, graphs,
     linear orders), exact choice-free binary vertex encodings `vertexBits` / `bitsToVertex`
     on `Fin (2 ^ n)`, and Boolean-circuit-presented exponential structures `ExpStruct n`
     using the and-inverter gate model of `PNP.ImplicitProofSystemsCore`.
   - Defines relational pullbacks `pullbackGraph` and `pullbackTournament` along arbitrary
     maps `f : Fin N → Fin M`, proving that pulling back any tournament yields a tournament
     (`pullbackTournament_isTournament`).
2. **Section 2 — Krajíček's Tournament Dominating-Set Theorem (`tournament_domset_exists`):**
   - Proves constructively and choice-free via double counting (`two_mul_sum_outdeg_eq`) and
     max-outdegree halving (`tournament_domset_lt_pow`) that every tournament on `2 ^ n`
     vertices (`n ≥ 1`) has a dominating set of size at most `n` (and an exact `n`-element
     dominating set `tournament_domset_exact_size`).
3. **Section 3 — Unconditional Finite Ramsey / Erdős–Szekeres Principle (`ramsey_homog_exists`):**
   - Proves constructively and choice-free that every 2-coloring of `K_{4 ^ m}` (`4 ^ m = 2 ^ (2 * m)`)
     contains a strictly increasing monochromatic clique or independent set of size `m + 1`.
4. **Section 4 — Erdős (1963) Paradoxical Tournaments (`erdos_paradoxical_tournament_exists`):**
   - Uses a direct cut-edge product decomposition (`tourSplitEquiv`) and Bernoulli's inequality
     (`two_mul_pow_le_succ_pow`) to prove unconditionally that for every `k ≥ 1` and every
     `M ≥ paradoxThreshold k := k + (3 * k ^ 2 + 4 * k + 2) * (2 ^ k - 1)`, there exists a
     tournament on `Fin M` with no dominating set of size `≤ k`.
5. **Section 5 — Propositional CNF Encodings `domSetCNF`, `fixedTourDomSetCNF`, & `ramseyExpCNF`:**
   - Formalizes `domSetCNF N k` asserting that a tournament on `N` vertices has no dominating
     set of size `k`, proves exact semantic equivalence (`domSetCNF_sat_iff`), unconditional
     unsatisfiability at `N = 2 ^ n, k = n` (`domSetCNF_unsat`), satisfiability above
     `paradoxThreshold k` (`domSetCNF_sat_paradoxical`), specialized fixed-tournament CNFs
     `fixedTourDomSetCNF T k` (`fixedTourDomSetCNF_unsat`), and exponential Ramsey CNFs
     `ramseyExpCNF m` (`ramseyExpCNF_unsat`).

## References

- Jan Krajíček, *Structured pigeonhole principle, search problems and hard tautologies*,
  The Journal of Symbolic Logic 70(2):619–630, 2005, `doi:10.2178/jsl/1120224731`.
- Paul Erdős, *On a problem in graph theory*, The Mathematical Gazette 47(361):220–223, 1963.
- Paul Erdős and George Szekeres, *A combinatorial problem in geometry*,
  Compositio Mathematica 2:463–470, 1935.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StructuredPHP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.PropositionalRamseyCore
open PNP.ImplicitProofs

/-! ## Section 1: Finite Relational Structures, Bit-Vector Encoding, & `ExpStruct` -/

/-- A finite binary relational structure on `Fin N` given by a Boolean relation predicate. -/
structure RelStruct (N : Nat) where
  -- Binary relation predicate on `Fin N`.
  rel : Fin N → Fin N → Bool

/-- Irreflexivity of a binary relation on `Fin N`. -/
def IsIrrefl {N : Nat} (R : Fin N → Fin N → Bool) : Prop :=
  ∀ u : Fin N, R u u = false

/-- Symmetry of a binary relation on `Fin N`. -/
def IsSymm {N : Nat} (R : Fin N → Fin N → Bool) : Prop :=
  ∀ u v : Fin N, R u v = R v u

/-- A tournament on `Fin N`: irreflexive and strictly antisymmetric on all distinct pairs. -/
def IsTournament {N : Nat} (T : Fin N → Fin N → Bool) : Prop :=
  (∀ u : Fin N, T u u = false) ∧ ∀ u v : Fin N, u ≠ v → T u v = !(T v u)

/-- A strict linear order on `Fin N`: a transitive tournament. -/
def IsLinearOrder {N : Nat} (R : Fin N → Fin N → Bool) : Prop :=
  IsTournament R ∧ ∀ u v w : Fin N, R u v = true → R v w = true → R u w = true

/-- Every strict linear order is a tournament. -/
theorem IsLinearOrder.isTournament {N : Nat} {R : Fin N → Fin N → Bool} (h : IsLinearOrder R) :
    IsTournament R :=
  h.1

/-- Canonical ascending tournament on `Fin N`: `u` beats `v` iff `u.val < v.val`. -/
def linearOrderRel (N : Nat) : Fin N → Fin N → Bool :=
  fun u v => decide (u.val < v.val)

/-- `linearOrderRel N` is a strict linear order on `Fin N`. -/
theorem linearOrderRel_isLinearOrder (N : Nat) : IsLinearOrder (linearOrderRel N) := by
  refine ⟨⟨fun u => by simp [linearOrderRel], fun u v hne => ?_⟩, fun u v w huv hvw => ?_⟩
  · dsimp only [linearOrderRel]
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hn : ¬ v.val < u.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
      simp [hlt, hn]
    · have hn : ¬ u.val < v.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      simp [hgt, hn]
  · simp only [linearOrderRel, decide_eq_true_eq] at huv hvw ⊢
    exact Nat.lt_trans huv hvw

/-- Binary encoding of a vertex `u : Fin (2 ^ n)` as an `n`-bit vector (little-endian). -/
def vertexBits (n : Nat) (u : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => u.val.testBit i.val

/-- Evaluate a little-endian bit-vector `b : Fin n → Bool` to its natural number in `[0, 2 ^ n)`. -/
def bitsToNat : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, b => (if b ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      2 * bitsToNat n (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- `bitsToNat n b` is strictly less than `2 ^ n`. -/
theorem bitsToNat_lt : ∀ (n : Nat) (b : Fin n → Bool), bitsToNat n b < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, b => by
      have ih := bitsToNat_lt n (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      dsimp only [bitsToNat]
      rw [Nat.pow_succ]
      cases b ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega

/-- Decode an `n`-bit vector back to its vertex in `Fin (2 ^ n)`. -/
def bitsToVertex (n : Nat) (b : Fin n → Bool) : Fin (2 ^ n) :=
  ⟨bitsToNat n b, bitsToNat_lt n b⟩

/-- Little-endian bit decoding of `u.testBit` recovers `u` whenever `u < 2 ^ n`. -/
theorem bitsToNat_testBit : ∀ (n u : Nat), u < 2 ^ n →
    bitsToNat n (fun i : Fin n => u.testBit i.val) = u
  | 0, u, hu => by
      simp only [Nat.pow_zero] at hu
      simp only [bitsToNat]
      omega
  | n + 1, u, hu => by
      dsimp only [bitsToNat]
      have hdiv : u / 2 < 2 ^ n := by
        rw [Nat.pow_succ] at hu
        omega
      have hshift : (fun i : Fin n => u.testBit (i.val + 1)) =
          (fun i : Fin n => (u / 2).testBit i.val) := by
        funext i
        rw [Nat.testBit_div_two]
      rw [hshift, bitsToNat_testBit n (u / 2) hdiv]
      change (if u.testBit 0 = true then 1 else 0) + 2 * (u / 2) = u
      have hmod := Nat.div_add_mod u 2
      rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
      · have hb : u.testBit 0 = false := by rw [Nat.testBit_zero]; simp [h0]
        simp [hb]; omega
      · have hb : u.testBit 0 = true := by rw [Nat.testBit_zero]; simp [h1]
        simp [hb]; omega

/-- Testing bit `i` of `bitsToNat n b` recovers `b i`. -/
theorem testBit_bitsToNat : ∀ (n : Nat) (b : Fin n → Bool) (i : Fin n),
    (bitsToNat n b).testBit i.val = b i
  | 0, _, i => Fin.elim0 i
  | n + 1, b, i => by
      cases hi : i.val with
      | zero =>
          have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
          subst hi0
          dsimp only [bitsToNat]
          rw [Nat.testBit_zero]
          cases hb : b ⟨0, Nat.zero_lt_succ n⟩ <;> simp [hb]
      | succ j =>
          have hj : j < n := by have := i.isLt; omega
          have hieq : i = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext hi
          rw [hieq]
          dsimp only [bitsToNat]
          rw [← Nat.testBit_div_two]
          have hdiv : ((if b ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
              2 * bitsToNat n (fun k => b ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) / 2 =
              bitsToNat n (fun k => b ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
            cases b ⟨0, Nat.zero_lt_succ n⟩
            · simp
            · simp; omega
          rw [hdiv]
          exact testBit_bitsToNat n (fun k => b ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) ⟨j, hj⟩

/-- Round-trip identity: `bitsToVertex n (vertexBits n u) = u`. -/
@[simp] theorem bitsToVertex_vertexBits (n : Nat) (u : Fin (2 ^ n)) :
    bitsToVertex n (vertexBits n u) = u :=
  Fin.ext (bitsToNat_testBit n u.val u.isLt)

/-- Round-trip identity: `vertexBits n (bitsToVertex n b) = b`. -/
@[simp] theorem vertexBits_bitsToVertex (n : Nat) (b : Fin n → Bool) :
    vertexBits n (bitsToVertex n b) = b :=
  funext fun i => testBit_bitsToNat n b i

/-- Concatenate the `n`-bit encodings of two vertices `u, v : Fin (2 ^ n)` into a `2 * n`-bit
input list for a circuit on `2 * n` input wires. -/
def pairVertexList (n : Nat) (u v : Fin (2 ^ n)) : List Bool :=
  List.ofFn (vertexBits n u) ++ List.ofFn (vertexBits n v)

/-- Length of `pairVertexList n u v` is `2 * n`. -/
@[simp] theorem pairVertexList_length (n : Nat) (u v : Fin (2 ^ n)) :
    (pairVertexList n u v).length = 2 * n := by
  simp [pairVertexList]; omega

/-- A **circuit-compressed exponential relational structure** on `2 ^ n` vertices: an and-inverter
circuit on `2 * n` input wires (`u` on wires `0 .. n - 1`, `v` on wires `n .. 2n - 1`) with a
designated output wire. -/
structure ExpStruct (n : Nat) where
  -- Sequential and-inverter gates evaluated after the `2 * n` input wires.
  gates : List ImplicitProofs.Gate
  -- Output wire producing the binary relation bit on `(u, v)`.
  out : ImplicitProofs.Wire
  deriving DecidableEq, Repr

/-- Gate-count size of a circuit-compressed structure. -/
def ExpStruct.size {n : Nat} (S : ExpStruct n) : Nat :=
  S.gates.length

/-- Evaluate the binary relation of `S : ExpStruct n` on a pair of vertices `(u, v)`. -/
def ExpStruct.evalRel {n : Nat} (S : ExpStruct n) (u v : Fin (2 ^ n)) : Bool :=
  S.out.eval (ImplicitProofs.evalGates (pairVertexList n u v) S.gates)

/-- View `S : ExpStruct n` as an explicit relational structure on `Fin (2 ^ n)`. -/
def ExpStruct.toRelStruct {n : Nat} (S : ExpStruct n) : RelStruct (2 ^ n) :=
  ⟨S.evalRel⟩

/-- A **circuit-compressed exponential tournament** on `2 ^ n` vertices: an `ExpStruct n` whose
induced tournament relation orients each pair `u < v` by `S.evalRel u v` and `v > u` by its
negation, guaranteeing the tournament axioms unconditionally without extra promise clauses. -/
structure ExpTournament (n : Nat) where
  -- Underlying `2 * n`-input Boolean circuit defining edge orientations on ordered pairs.
  circuit : ExpStruct n
  deriving DecidableEq, Repr

/-- Gate-count size of an `ExpTournament n`. -/
def ExpTournament.size {n : Nat} (E : ExpTournament n) : Nat :=
  E.circuit.size

/-- Induced tournament relation on `Fin (2 ^ n)` for `E : ExpTournament n`. -/
def ExpTournament.toTournament {n : Nat} (E : ExpTournament n) (u v : Fin (2 ^ n)) : Bool :=
  if u.val < v.val then E.circuit.evalRel u v
  else if v.val < u.val then !(E.circuit.evalRel v u)
  else false

/-- `E.toTournament` is unconditionally a tournament on `Fin (2 ^ n)`. -/
theorem ExpTournament.toTournament_isTournament {n : Nat} (E : ExpTournament n) :
    IsTournament E.toTournament := by
  refine ⟨fun u => by simp [ExpTournament.toTournament], fun u v hne => ?_⟩
  dsimp only [ExpTournament.toTournament]
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hn : ¬ v.val < u.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
    simp [hlt, hn]
  · have hn : ¬ u.val < v.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    simp [hgt, hn]

/-- A **circuit-compressed exponential graph** on `2 ^ n` vertices: symmetrizes an `ExpStruct n`
across unordered pairs `{u, v}` (`false` on the diagonal). -/
structure ExpGraph (n : Nat) where
  -- Underlying `2 * n`-input Boolean circuit coloring ordered pairs `u < v`.
  circuit : ExpStruct n
  deriving DecidableEq, Repr

/-- Gate-count size of an `ExpGraph n`. -/
def ExpGraph.size {n : Nat} (G : ExpGraph n) : Nat :=
  G.circuit.size

/-- Induced undirected simple-graph adjacency on `Fin (2 ^ n)` for `G : ExpGraph n`. -/
def ExpGraph.toGraph {n : Nat} (G : ExpGraph n) (u v : Fin (2 ^ n)) : Bool :=
  if u.val < v.val then G.circuit.evalRel u v
  else if v.val < u.val then G.circuit.evalRel v u
  else false

/-- `G.toGraph` is irreflexive. -/
theorem ExpGraph.toGraph_isIrrefl {n : Nat} (G : ExpGraph n) : IsIrrefl G.toGraph :=
  fun u => by simp [ExpGraph.toGraph]

/-- `G.toGraph` is symmetric. -/
theorem ExpGraph.toGraph_isSymm {n : Nat} (G : ExpGraph n) : IsSymm G.toGraph := by
  intro u v
  dsimp only [ExpGraph.toGraph]
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · have hn : ¬ v.val < u.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
    simp [hlt, hn]
  · have hu : u = v := Fin.ext heq
    subst hu; simp
  · have hn : ¬ u.val < v.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    simp [hgt, hn]

/-- A pullback map between finite vertex domains `Fin N → Fin M`. -/
abbrev PullbackMap (N M : Nat) := Fin N → Fin M

/-- **Graph pullback (`pullbackGraph`):** pulls back a symmetric irreflexive graph `H` on `Fin M`
along `f : Fin N → Fin M`, assigning `false` to colliding pairs `f u = f v`. -/
def pullbackGraph {N M : Nat} (H : Fin M → Fin M → Bool) (f : PullbackMap N M)
    (u v : Fin N) : Bool :=
  decide (f u ≠ f v) && H (f u) (f v)

/-- `pullbackGraph H f` is irreflexive. -/
theorem pullbackGraph_isIrrefl {N M : Nat} (H : Fin M → Fin M → Bool) (f : PullbackMap N M) :
    IsIrrefl (pullbackGraph H f) :=
  fun u => by simp [pullbackGraph]

/-- `pullbackGraph H f` is symmetric whenever `H` is symmetric. -/
theorem pullbackGraph_isSymm {N M : Nat} {H : Fin M → Fin M → Bool} (hH : IsSymm H)
    (f : PullbackMap N M) : IsSymm (pullbackGraph H f) := by
  intro u v
  dsimp only [pullbackGraph]
  have hdec : decide (f u ≠ f v) = decide (f v ≠ f u) := by
    by_cases h : f u = f v <;> simp [h, eq_comm]
  rw [hdec, hH (f u) (f v)]

/-- **Tournament pullback (`pullbackTournament`):** pulls back a tournament `T` on `Fin M` along
any map `f : Fin N → Fin M`, using `T (f u) (f v)` when `f u ≠ f v` and breaking collisions
`f u = f v` consistently by vertex index `u.val < v.val`. -/
def pullbackTournament {N M : Nat} (T : Fin M → Fin M → Bool) (f : PullbackMap N M)
    (u v : Fin N) : Bool :=
  if f u ≠ f v then T (f u) (f v) else decide (u.val < v.val)

/-- Pulling back any tournament `T` along any map `f` produces a tournament on `Fin N`. -/
theorem pullbackTournament_isTournament {N M : Nat} {T : Fin M → Fin M → Bool}
    (hT : IsTournament T) (f : PullbackMap N M) :
    IsTournament (pullbackTournament T f) := by
  refine ⟨fun u => by simp [pullbackTournament], fun u v hne => ?_⟩
  dsimp only [pullbackTournament]
  by_cases hf : f u = f v
  · have h1 : ¬ f u ≠ f v := not_not.mpr hf
    have h2 : ¬ f v ≠ f u := not_not.mpr hf.symm
    simp only [h1, h2, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hn : ¬ v.val < u.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
      simp [hlt, hn]
    · have hn : ¬ u.val < v.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      simp [hgt, hn]
  · have hf' : f v ≠ f u := Ne.symm hf
    simp only [ne_eq, hf, hf', not_false_eq_true, ↓reduceIte]
    exact hT.2 (f u) (f v) hf

/-- A circuit-presented pullback map `{0,1}^n → {0,1}^m` using and-inverter gates. -/
structure CircuitPullbackMap (n m : Nat) where
  -- Sequential and-inverter gates over the `n` input wires.
  gates : List ImplicitProofs.Gate
  -- The `m` output wires encoding the target vertex in `Fin (2 ^ m)`.
  outs : Fin m → ImplicitProofs.Wire

/-- Evaluate a `CircuitPullbackMap n m` as a map `Fin (2 ^ n) → Fin (2 ^ m)`. -/
def CircuitPullbackMap.evalFin {n m : Nat} (g : CircuitPullbackMap n m)
    (u : Fin (2 ^ n)) : Fin (2 ^ m) :=
  let ws := ImplicitProofs.evalGates (List.ofFn (vertexBits n u)) g.gates
  bitsToVertex m (fun j => (g.outs j).eval ws)

/-! ## Section 2: Krajíček's Tournament Dominating-Set Theorem (`tournament_domset_exists`) -/

/-- A list `D : List (Fin N)` is a **dominating set** of tournament `T` if every vertex `v` either
lies in `D` or is beaten by some `u ∈ D` (`T u v = true`). -/
def IsDominatingSet {N : Nat} (T : Fin N → Fin N → Bool) (D : List (Fin N)) : Prop :=
  ∀ v : Fin N, v ∈ D ∨ ∃ u ∈ D, T u v = true

/-- Computable Boolean verifier for `IsDominatingSet T D`. -/
def isDominatingSetBool {N : Nat} (T : Fin N → Fin N → Bool) (D : List (Fin N)) : Bool :=
  (List.finRange N).all fun v => decide (v ∈ D) || D.any (fun u => T u v)

/-- Exact reflection: `isDominatingSetBool T D = true ↔ IsDominatingSet T D`. -/
theorem isDominatingSetBool_eq_true_iff {N : Nat} (T : Fin N → Fin N → Bool) (D : List (Fin N)) :
    isDominatingSetBool T D = true ↔ IsDominatingSet T D := by
  simp only [isDominatingSetBool, IsDominatingSet, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]

/-- Number of out-neighbors of `u` inside a vertex list `S` under tournament `T`. -/
def outdegIn {N : Nat} (T : Fin N → Fin N → Bool) (S : List (Fin N)) (u : Fin N) : Nat :=
  (S.filter (fun v => T u v)).length

private theorem count_filter_true_add_false {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := count_filter_true_add_false p xs
      cases hp : p x <;> simp [List.filter_cons, hp] <;> omega

private theorem filter_outdeg_add_indeg {N : Nat} {T : Fin N → Fin N → Bool}
    (hT : IsTournament T) {u : Fin N} :
    ∀ {S : List (Fin N)}, u ∉ S →
      (S.filter (fun v => T u v)).length + (S.filter (fun v => T v u)).length = S.length
  | [], _ => rfl
  | v :: vs, hnin => by
      have hne : u ≠ v := fun h => hnin (h ▸ List.mem_cons_self)
      have hnin' : u ∉ vs := fun hm => hnin (List.mem_cons_of_mem v hm)
      have ih := filter_outdeg_add_indeg hT hnin'
      have hanti := hT.2 u v hne
      cases hvu : T v u
      · rw [hvu] at hanti
        simp only [List.filter_cons, hanti, hvu, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          List.length_cons]
        omega
      · rw [hvu] at hanti
        simp only [List.filter_cons, hanti, hvu, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega

private theorem sum_map_add_local {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, sum_map_add_local f g xs]
      omega

private theorem sum_map_const_local {α : Type} (c : Nat) :
    ∀ xs : List α, (xs.map (fun _ => c)).sum = xs.length * c
  | [] => by simp
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const_local c xs,
        Nat.add_mul, Nat.one_mul]
      omega

private theorem sum_filter_cons_outdeg {N : Nat} (T : Fin N → Fin N → Bool) (x : Fin N) :
    ∀ xs : List (Fin N),
      (xs.map (fun u => ((x :: xs).filter (fun v => T u v)).length)).sum =
        (xs.filter (fun u => T u x)).length +
        (xs.map (fun u => (xs.filter (fun v => T u v)).length)).sum := by
  intro xs
  have haux : ∀ ys : List (Fin N),
      (ys.map (fun u => ((x :: xs).filter (fun v => T u v)).length)).sum =
        (ys.filter (fun u => T u x)).length +
        (ys.map (fun u => (xs.filter (fun v => T u v)).length)).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys' ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons, List.map_cons, List.sum_cons, ih]
        rw [List.filter_cons]
        cases hyx : T y x <;> simp [hyx, List.length_cons] <;> omega
  exact haux xs

/-- **Tournament Out-Degree Double-Counting (`two_mul_sum_outdeg_eq`):**
On every duplicate-free vertex subset `S` of a tournament `T`, twice the sum of internal
out-degrees equals `S.length * (S.length - 1)`. -/
theorem two_mul_sum_outdeg_eq {N : Nat} {T : Fin N → Fin N → Bool} (hT : IsTournament T) :
    ∀ {S : List (Fin N)}, S.Nodup →
      2 * (S.map (outdegIn T S)).sum = S.length * (S.length - 1)
  | [], _ => rfl
  | x :: xs, hnd => by
      obtain ⟨hx_nin, hnd_xs⟩ := List.nodup_cons.mp hnd
      have ih := two_mul_sum_outdeg_eq hT hnd_xs
      have hhead : outdegIn T (x :: xs) x = (xs.filter (fun v => T x v)).length := by
        simp [outdegIn, List.filter_cons, hT.1 x]
      have htail : (xs.map (outdegIn T (x :: xs))).sum =
          (xs.filter (fun u => T u x)).length + (xs.map (outdegIn T xs)).sum :=
        sum_filter_cons_outdeg T x xs
      have hpair := filter_outdeg_add_indeg hT hx_nin
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
      rw [hhead, htail]
      cases hlen : xs.length with
      | zero =>
          rw [List.length_eq_zero_iff.mp hlen] at ih hpair ⊢
          simp at ih hpair ⊢
      | succ m =>
          rw [hlen] at ih hpair
          simp only [Nat.add_sub_cancel] at ih
          have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          omega

/-- Choice-free maximizer over a non-empty list with respect to a natural-number score. -/
def argmaxNat {α : Type} (f : α → Nat) : (xs : List α) → xs ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ =>
      let m := argmaxNat f (y :: rest) (List.cons_ne_nil _ _)
      if f x ≥ f m then x else m

/-- `argmaxNat f xs hne` is a member of `xs`. -/
theorem argmaxNat_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (hne : xs ≠ []), argmaxNat f xs hne ∈ xs
  | [x], _ => List.mem_cons_self
  | x :: y :: rest, _ => by
      dsimp only [argmaxNat]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (argmaxNat_mem f (y :: rest) (List.cons_ne_nil _ _))

/-- `argmaxNat f xs hne` achieves the maximum value of `f` across `xs`. -/
theorem argmaxNat_ge {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (hne : xs ≠ []) (z : α), z ∈ xs → f z ≤ f (argmaxNat f xs hne)
  | [x], _, z, hz => by
      rw [List.mem_singleton.mp hz]; exact Nat.le_refl _
  | x :: y :: rest, _, z, hz => by
      have ihm := argmaxNat_ge f (y :: rest) (List.cons_ne_nil _ _)
      dsimp only [argmaxNat]
      split_ifs with hge
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Nat.le_refl _
        · exact Nat.le_trans (ihm z hz') hge
      · rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact ihm z hz'

private theorem sum_map_le_mul_max {α : Type} (f : α → Nat) (M : Nat) :
    ∀ xs : List α, (∀ z ∈ xs, f z ≤ M) → (xs.map f).sum ≤ xs.length * M
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have ih := sum_map_le_mul_max f M xs (fun z hz => h z (List.mem_cons_of_mem x hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- **Constructive Max-Outdegree Vertex Lemma (`exists_high_outdeg_vertex`):**
Every non-empty duplicate-free subset `S` of a tournament `T` contains an explicit vertex
`u ∈ S` with `S.length - 1 ≤ 2 * outdegIn T S u`. -/
theorem exists_high_outdeg_vertex {N : Nat} {T : Fin N → Fin N → Bool} (hT : IsTournament T)
    {S : List (Fin N)} (hnd : S.Nodup) (hne : S ≠ []) :
    ∃ u ∈ S, S.length - 1 ≤ 2 * outdegIn T S u := by
  let u := argmaxNat (outdegIn T S) S hne
  refine ⟨u, argmaxNat_mem (outdegIn T S) S hne, ?_⟩
  have hsum := two_mul_sum_outdeg_eq hT hnd
  have hle := sum_map_le_mul_max (outdegIn T S) (outdegIn T S u) S
    (fun z hz => argmaxNat_ge (outdegIn T S) S hne z hz)
  have hpos : 0 < S.length := List.length_pos_of_ne_nil hne
  have hmul : S.length * (S.length - 1) ≤ S.length * (2 * outdegIn T S u) := by
    calc S.length * (S.length - 1) = 2 * (S.map (outdegIn T S)).sum := hsum.symm
      _ ≤ 2 * (S.length * outdegIn T S u) := Nat.mul_le_mul_left 2 hle
      _ = S.length * (2 * outdegIn T S u) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

private theorem remain_length_add_outdeg {N : Nat} {T : Fin N → Fin N → Bool}
    (hT : IsTournament T) {u : Fin N} :
    ∀ {S : List (Fin N)}, S.Nodup → u ∈ S →
      (S.filter (fun v => decide (v ≠ u) && !(T u v))).length + outdegIn T S u + 1 = S.length := by
  intro S hnd hu
  induction S with
  | nil => cases hu
  | cons x xs ih =>
      obtain ⟨hx_nin, hnd_xs⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hu with hux_eq | hu'
      · subst hux_eq
        have h1 : outdegIn T (u :: xs) u = (xs.filter (fun v => T u v)).length := by
          simp [outdegIn, List.filter_cons, hT.1 u]
        have h2 : ((u :: xs).filter (fun v => decide (v ≠ u) && !(T u v))).length =
            (xs.filter (fun v => !(T u v))).length := by
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          congr 1
          apply List.filter_congr
          intro v hv
          have hne : v ≠ u := fun h => hx_nin (h ▸ hv)
          simp [hne]
        rw [h1, h2, List.length_cons]
        have hc := count_filter_true_add_false (fun v => T u v) xs
        omega
      · have hne : x ≠ u := fun h => hx_nin (h ▸ hu')
        have ih' := ih hnd_xs hu'
        change ((x :: xs).filter (fun v => decide (v ≠ u) && !(T u v))).length +
          ((x :: xs).filter (fun v => T u v)).length + 1 = (x :: xs).length
        rw [List.filter_cons, List.filter_cons, List.length_cons]
        cases hux : T u x
        · simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.not_false, Bool.and_self,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          change (xs.filter (fun v => decide (v ≠ u) && !(T u v))).length + 1 +
            outdegIn T xs u + 1 = xs.length + 1
          omega
        · simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]
          change (xs.filter (fun v => decide (v ≠ u) && !(T u v))).length +
            (outdegIn T xs u + 1) + 1 = xs.length + 1
          omega

/-- **Choice-Free Inductive Halving Lemma (`tournament_domset_lt_pow`):**
For every `k : Nat` and every duplicate-free subset `S` of a tournament `T` with
`S.length < 2 ^ k`, there exists a duplicate-free dominating subset `D ⊆ S` of length `≤ k`
such that every vertex in `S` either lies in `D` or is beaten by some vertex in `D`. -/
theorem tournament_domset_lt_pow {N : Nat} {T : Fin N → Fin N → Bool} (hT : IsTournament T) :
    ∀ (k : Nat) (S : List (Fin N)), S.Nodup → S.length < 2 ^ k →
      ∃ D : List (Fin N), D.Nodup ∧ D.length ≤ k ∧
        (∀ u ∈ D, u ∈ S) ∧ ∀ v ∈ S, v ∈ D ∨ ∃ u ∈ D, T u v = true
  | 0, S, _, hlt => by
      simp only [Nat.pow_zero] at hlt
      have hnil : S = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      exact ⟨[], List.nodup_nil, Nat.le_refl 0, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil⟩
  | k + 1, S, hnd, hlt => by
      by_cases hnil : S = []
      · subst hnil
        exact ⟨[], List.nodup_nil, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h List.not_mem_nil⟩
      · obtain ⟨u, huS, hdeg⟩ := exists_high_outdeg_vertex hT hnd hnil
        let S' := S.filter (fun v => decide (v ≠ u) && !(T u v))
        have hnd' : S'.Nodup := hnd.filter _
        have hrem := remain_length_add_outdeg hT hnd huS
        have hlt' : S'.length < 2 ^ k := by
          rw [Nat.pow_succ] at hlt
          change S'.length + outdegIn T S u + 1 = S.length at hrem
          omega
        obtain ⟨D', hD'nd, hD'len, hD'sub, hD'dom⟩ := tournament_domset_lt_pow hT k S' hnd' hlt'
        have hu_not_D' : u ∉ D' := by
          intro hm
          have hmem := List.mem_filter.mp (hD'sub u hm)
          simp at hmem
        refine ⟨u :: D', List.nodup_cons.mpr ⟨hu_not_D', hD'nd⟩, by simp; omega, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact huS
          · exact (List.mem_filter.mp (hD'sub w hw')).1
        · intro v hvS
          by_cases hvu : v = u
          · exact Or.inl (hvu ▸ List.mem_cons_self)
          · cases huv : T u v with
            | true => exact Or.inr ⟨u, List.mem_cons_self, huv⟩
            | false =>
                have hvS' : v ∈ S' := List.mem_filter.mpr ⟨hvS, by simp [hvu, huv]⟩
                rcases hD'dom v hvS' with hvD' | ⟨w, hwD', hwv⟩
                · exact Or.inl (List.mem_cons_of_mem u hvD')
                · exact Or.inr ⟨w, List.mem_cons_of_mem u hwD', hwv⟩

/-- **Krajíček's Tournament Dominating-Set Theorem (`tournament_domset_exists`):**
Unconditionally and choice-free, every tournament `T` on `2 ^ n` vertices (`n ≥ 1`) has a
duplicate-free dominating set `D` of size `≤ n` (and similarly for any `N ≤ 2 ^ n` with `n ≥ 1`). -/
theorem tournament_domset_exists_of_le {n N : Nat} (hn : 1 ≤ n) (hN : N ≤ 2 ^ n)
    {T : Fin N → Fin N → Bool} (hT : IsTournament T) :
    ∃ D : List (Fin N), D.Nodup ∧ D.length ≤ n ∧ IsDominatingSet T D := by
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨[], List.nodup_nil, Nat.zero_le n, fun v => Fin.elim0 v⟩
  · have hne : List.finRange N ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      exact hN0 this
    obtain ⟨u, _, hdeg⟩ := exists_high_outdeg_vertex hT (List.nodup_finRange N) hne
    let S' := (List.finRange N).filter (fun v => decide (v ≠ u) && !(T u v))
    have hnd' : S'.Nodup := (List.nodup_finRange N).filter _
    have hrem := remain_length_add_outdeg hT (List.nodup_finRange N) (List.mem_finRange u)
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv => lhs; rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    have hlt' : S'.length < 2 ^ (n - 1) := by
      simp only [List.length_finRange] at hdeg hrem
      change S'.length + outdegIn T (List.finRange N) u + 1 = N at hrem
      omega
    obtain ⟨D', hD'nd, hD'len, hD'sub, hD'dom⟩ := tournament_domset_lt_pow hT (n - 1) S' hnd' hlt'
    have hu_not_D' : u ∉ D' := by
      intro hm
      have hmem := List.mem_filter.mp (hD'sub u hm)
      simp at hmem
    refine ⟨u :: D', List.nodup_cons.mpr ⟨hu_not_D', hD'nd⟩, by simp; omega, fun v => ?_⟩
    by_cases hvu : v = u
    · exact Or.inl (hvu ▸ List.mem_cons_self)
    · cases huv : T u v with
      | true => exact Or.inr ⟨u, List.mem_cons_self, huv⟩
      | false =>
          have hvS' : v ∈ S' := List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hvu, huv]⟩
          rcases hD'dom v hvS' with hvD' | ⟨w, hwD', hwv⟩
          · exact Or.inl (List.mem_cons_of_mem u hvD')
          · exact Or.inr ⟨w, List.mem_cons_of_mem u hwD', hwv⟩

/-- **Tournament Dominating-Set Theorem on `2 ^ n` vertices (`tournament_domset_exists`):**
Every tournament `T` on `Fin (2 ^ n)` (`n ≥ 1`) admits a duplicate-free dominating set `D` of
length at most `n`. -/
theorem tournament_domset_exists {n : Nat} (hn : 1 ≤ n)
    {T : Fin (2 ^ n) → Fin (2 ^ n) → Bool} (hT : IsTournament T) :
    ∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧ IsDominatingSet T D :=
  tournament_domset_exists_of_le hn (Nat.le_refl _) hT

/-- Helper: pad any duplicate-free list `D` of length `≤ k ≤ N` inside `Fin N` to exact length `k`. -/
theorem pad_nodup_fin_list {N k : Nat} (hk : k ≤ N) :
    ∀ (D : List (Fin N)), D.Nodup → D.length ≤ k →
      ∃ D' : List (Fin N), D'.Nodup ∧ D'.length = k ∧ ∀ u ∈ D, u ∈ D' := by
  intro D hnd hlen
  have haux : ∀ (d : Nat) (L : List (Fin N)), L.Nodup → L.length + d = k →
      ∃ L' : List (Fin N), L'.Nodup ∧ L'.length = k ∧ ∀ u ∈ L, u ∈ L' := by
    intro d
    induction d with
    | zero =>
        intro L hLnd hLlen
        exact ⟨L, hLnd, by omega, fun _ h => h⟩
    | succ d ih =>
        intro L hLnd hLlen
        have hlt : L.length < (List.finRange N).length := by simp; omega
        have hfilt_ne : (List.finRange N).filter (fun v => !decide (v ∈ L)) ≠ [] := by
          intro heq
          have hsub : ∀ v ∈ List.finRange N, v ∈ L := by
            intro v hv
            by_contra hnin
            have hm : v ∈ (List.finRange N).filter (fun x => !decide (x ∈ L)) :=
              List.mem_filter.mpr ⟨hv, by simp [hnin]⟩
            rw [heq] at hm; cases hm
          have hle := nodup_length_le_of_subset (List.finRange N) L (List.nodup_finRange N) hsub
          omega
        cases hf : (List.finRange N).filter (fun v => !decide (v ∈ L)) with
        | nil => exact absurd hf hfilt_ne
        | cons x _ =>
            have hx_mem : x ∈ (List.finRange N).filter (fun v => !decide (v ∈ L)) :=
              hf ▸ List.mem_cons_self
            have hx_nin : x ∉ L := by
              have h2 := (List.mem_filter.mp hx_mem).2
              simpa using h2
            obtain ⟨L', hL'nd, hL'len, hL'sub⟩ :=
              ih (x :: L) (List.nodup_cons.mpr ⟨hx_nin, hLnd⟩) (by simp; omega)
            exact ⟨L', hL'nd, hL'len, fun u hu => hL'sub u (List.mem_cons_of_mem x hu)⟩
  exact haux (k - D.length) D hnd (by omega)

/-- Any superset of a dominating set is also a dominating set. -/
theorem IsDominatingSet.mono {N : Nat} {T : Fin N → Fin N → Bool} {D D' : List (Fin N)}
    (hD : IsDominatingSet T D) (hsub : ∀ u ∈ D, u ∈ D') : IsDominatingSet T D' := by
  intro v
  rcases hD v with hv | ⟨u, hu, huv⟩
  · exact Or.inl (hsub v hv)
  · exact Or.inr ⟨u, hsub u hu, huv⟩

/-- Elementary bound `n ≤ 2 ^ n` for all `n : Nat`. -/
theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

/-- **Exact-size Tournament Dominating-Set Theorem (`tournament_domset_exact_size`):**
For every `n ≥ 1`, every tournament `T` on `Fin (2 ^ n)` has a duplicate-free dominating set `D`
of exact cardinality `D.length = n`. -/
theorem tournament_domset_exact_size {n : Nat} (hn : 1 ≤ n)
    {T : Fin (2 ^ n) → Fin (2 ^ n) → Bool} (hT : IsTournament T) :
    ∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length = n ∧ IsDominatingSet T D := by
  obtain ⟨D₀, hnd₀, hlen₀, hdom₀⟩ := tournament_domset_exists hn hT
  obtain ⟨D, hnd, hlen, hsub⟩ := pad_nodup_fin_list (le_two_pow n) D₀ hnd₀ hlen₀
  exact ⟨D, hnd, hlen, hdom₀.mono hsub⟩

/-! ## Section 3: Unconditional Finite Ramsey / Erdős–Szekeres Principle -/

/-- Convert any symmetric irreflexive binary relation `G` on `Fin N` into its propositional
edge-variable assignment `Assignment (ramseyNumVars N)`. -/
def graphToEdgeAssign {N : Nat} (G : Fin N → Fin N → Bool) : Assignment (ramseyNumVars N) :=
  fun e =>
    let uv := (decodeEdgeVar e).1
    G uv.1 uv.2

/-- `graphEdge (graphToEdgeAssign G)` agrees everywhere with `G` when `G` is irreflexive and
symmetric. -/
theorem graphEdge_graphToEdgeAssign {N : Nat} {G : Fin N → Fin N → Bool}
    (hirr : IsIrrefl G) (hsym : IsSymm G) (u v : Fin N) :
    graphEdge (graphToEdgeAssign G) u v = G u v := by
  by_cases h : u = v
  · subst h; rw [graphEdge_irrefl, hirr]
  · rcases Nat.lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt
    · rw [graphEdge_of_lt _ hlt]
      simp [graphToEdgeAssign, decodeEdgeVar_edgeVar u v hlt]
    · rw [graphEdge_symm, graphEdge_of_lt _ hgt, hsym u v]
      simp [graphToEdgeAssign, decodeEdgeVar_edgeVar v u hgt]

/-- **Choice-Free Finite Ramsey / Erdős–Szekeres Principle (`ramsey_homog_exists`):**
Every 2-coloring of `K_{4 ^ m}` (`4 ^ m = 2 ^ (2 * m)`) given by a symmetric irreflexive
predicate `G : Fin (4 ^ m) → Fin (4 ^ m) → Bool` contains a monochromatic clique (`c = true`) or
independent set (`c = false`) of size `m + 1`. -/
theorem ramsey_homog_exists (m : Nat) {G : Fin (4 ^ m) → Fin (4 ^ m) → Bool}
    (hirr : IsIrrefl G) (hsym : IsSymm G) :
    ∃ (c : Bool) (S : List (Fin (4 ^ m))),
      S.length = m + 1 ∧ S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G u v = c := by
  have hbin : Nat.choose ((m + 1) + (m + 1) - 2) ((m + 1) - 1) ≤ 4 ^ m := by
    have heq : (m + 1) + (m + 1) - 2 = 2 * m := by omega
    rw [heq, Nat.add_sub_cancel, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    exact choose_le_two_pow (2 * m) m
  rcases erdos_szekeres_monochromatic_exists (Nat.succ_pos m) (Nat.succ_pos m) hbin
      (graphToEdgeAssign G) with ⟨S, hlen, hnd, hhom⟩ | ⟨S, hlen, hnd, hhom⟩
  · refine ⟨true, S, hlen, hnd, fun u hu v hv hne => ?_⟩
    rw [← graphEdge_graphToEdgeAssign hirr hsym]
    exact hhom u hu v hv hne
  · refine ⟨false, S, hlen, hnd, fun u hu v hv hne => ?_⟩
    rw [← graphEdge_graphToEdgeAssign hirr hsym]
    exact hhom u hu v hv hne

/-- **General Off-Diagonal Erdős–Szekeres Principle (`ramsey_homog_exists_choose`):**
For all `s, t ≥ 1` and `N ≥ Nat.choose (s + t - 2) (s - 1)`, every symmetric irreflexive
2-coloring `G` on `Fin N` has either an `s`-clique or a `t`-independent set. -/
theorem ramsey_homog_exists_choose {s t N : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : Nat.choose (s + t - 2) (s - 1) ≤ N) {G : Fin N → Fin N → Bool}
    (hirr : IsIrrefl G) (hsym : IsSymm G) :
    (∃ S : List (Fin N), S.length = s ∧ S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G u v = true) ∨
    (∃ T : List (Fin N), T.length = t ∧ T.Nodup ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G u v = false) := by
  rcases erdos_szekeres_monochromatic_exists hs ht hN (graphToEdgeAssign G) with
    ⟨S, hlen, hnd, hhom⟩ | ⟨T, hlen, hnd, hhom⟩
  · exact Or.inl ⟨S, hlen, hnd, fun u hu v hv hne => by
      rw [← graphEdge_graphToEdgeAssign hirr hsym]; exact hhom u hu v hv hne⟩
  · exact Or.inr ⟨T, hlen, hnd, fun u hu v hv hne => by
      rw [← graphEdge_graphToEdgeAssign hirr hsym]; exact hhom u hu v hv hne⟩

/-! ## Section 4: Tournament Edge Assignments & Erdős (1963) Paradoxical Tournaments -/

/-- Tournament relation on `Fin N` encoded by an assignment `σ : Assignment (ramseyNumVars N)`:
for `u < v`, `u → v` iff `σ (edgeVar u v h) = true`, and `v → u` iff `σ (edgeVar u v h) = false`. -/
def tourEdge {N : Nat} (σ : Assignment (ramseyNumVars N)) (u v : Fin N) : Bool :=
  if h : u.val < v.val then σ (edgeVar u v h)
  else if h' : v.val < u.val then !(σ (edgeVar v u h'))
  else false

/-- Every `σ : Assignment (ramseyNumVars N)` induces a valid tournament `tourEdge σ`. -/
theorem tourEdge_isTournament {N : Nat} (σ : Assignment (ramseyNumVars N)) :
    IsTournament (tourEdge σ) := by
  refine ⟨fun u => by simp [tourEdge], fun u v hne => ?_⟩
  dsimp only [tourEdge]
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hn : ¬ v.val < u.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
    simp [hlt, hn]
  · have hn : ¬ u.val < v.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    simp [hgt, hn]

/-- Convert any tournament `T` on `Fin N` into its edge assignment `Assignment (ramseyNumVars N)`. -/
def tournamentToAssign {N : Nat} (T : Fin N → Fin N → Bool) : Assignment (ramseyNumVars N) :=
  fun e =>
    let uv := (decodeEdgeVar e).1
    T uv.1 uv.2

/-- Round-trip: `tourEdge (tournamentToAssign T)` coincides identically with `T`. -/
theorem tourEdge_tournamentToAssign {N : Nat} {T : Fin N → Fin N → Bool} (hT : IsTournament T)
    (u v : Fin N) : tourEdge (tournamentToAssign T) u v = T u v := by
  dsimp only [tourEdge, tournamentToAssign]
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · simp [hlt, decodeEdgeVar_edgeVar u v hlt]
  · have huv : u = v := Fin.ext heq
    subst huv
    simp [hT.1]
  · have hn : ¬ u.val < v.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    have hne : u ≠ v := fun h => Nat.ne_of_gt hgt (congrArg Fin.val h)
    simp only [hn, hgt, ↓reduceDIte, decodeEdgeVar_edgeVar v u hgt]
    exact (hT.2 u v hne).symm

/-- Predicate testing whether undirected edge `e` crosses the cut `(D, Fin M \ D)`. -/
private def isCutEdge {M : Nat} (D : Finset (Fin M)) (e : Fin (ramseyNumVars M)) : Bool :=
  let uv := (decodeEdgeVar e).1
  (decide (uv.1 ∈ D) && !decide (uv.2 ∈ D)) || (!decide (uv.1 ∈ D) && decide (uv.2 ∈ D))

/-- Edge variable connecting `u ∈ D` and `v ∉ D`. -/
private def cutEdgeOf {M : Nat} (D : Finset (Fin M))
    (u : {x : Fin M // x ∈ D}) (v : {y : Fin M // y ∉ D}) : Fin (ramseyNumVars M) :=
  symEdgeVar u.1 v.1 (fun h => v.2 (h ▸ u.2))

private theorem tourEdge_cutEdgeOf {M : Nat} (D : Finset (Fin M))
    (σ : Assignment (ramseyNumVars M)) (u : {x : Fin M // x ∈ D}) (v : {y : Fin M // y ∉ D}) :
    tourEdge σ u.1 v.1 =
      if u.1.val < v.1.val then σ (cutEdgeOf D u v) else !(σ (cutEdgeOf D u v)) := by
  have hne : u.1 ≠ v.1 := fun h => v.2 (h ▸ u.2)
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · simp [tourEdge, cutEdgeOf, symEdgeVar_of_lt u.1 v.1 hlt, hlt]
  · have hn : ¬ u.1.val < v.1.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    have hsym : cutEdgeOf D u v = edgeVar v.1 u.1 hgt := by
      dsimp only [cutEdgeOf]
      rw [symEdgeVar_symm, symEdgeVar_of_lt v.1 u.1 hgt]
    simp [tourEdge, hsym, hgt, hn]

/-- Bijection splitting a tournament assignment on `Fin M` into cut orientations
`(v ∉ D) → (u ∈ D) → Bool` and remaining non-cut edges. -/
private def tourSplitEquiv {M : Nat} (D : Finset (Fin M)) :
    Assignment (ramseyNumVars M) ≃
      ((v : {y : Fin M // y ∉ D}) → {x : Fin M // x ∈ D} → Bool) ×
      ({e : Fin (ramseyNumVars M) // isCutEdge D e = false} → Bool) where
  toFun := fun σ => (fun v u => tourEdge σ u.1 v.1, fun e => σ e.1)
  invFun := fun fg e =>
    if hc : isCutEdge D e = false then
      fg.2 ⟨e, hc⟩
    else
      let uv := (decodeEdgeVar e).1
      if h1 : uv.1 ∈ D then
        have h2 : uv.2 ∉ D := by
          dsimp only [isCutEdge] at hc
          by_contra hm
          simp [uv, h1, hm] at hc
        fg.1 ⟨uv.2, h2⟩ ⟨uv.1, h1⟩
      else
        have h2 : uv.2 ∈ D := by
          dsimp only [isCutEdge] at hc
          by_contra hm
          simp [uv, h1, hm] at hc
        !(fg.1 ⟨uv.1, h1⟩ ⟨uv.2, h2⟩)
  left_inv := fun σ => by
    funext e
    dsimp only
    by_cases hc : isCutEdge D e = false
    · simp [hc]
    · simp only [hc, ↓reduceDIte]
      set uv := (decodeEdgeVar e).1 with huv
      have hlt : uv.1.val < uv.2.val := (decodeEdgeVar e).2
      have hre : edgeVar uv.1 uv.2 hlt = e := edgeVar_decodeEdgeVar e
      by_cases h1 : uv.1 ∈ D
      · simp only [h1, ↓reduceDIte, tourEdge, hlt, hre, Bool.true_eq_false]
      · have h2 : uv.2 ∈ D := by
          dsimp only [isCutEdge] at hc
          by_contra hm
          simp [uv, h1, hm] at hc
        have hn : ¬ uv.2.val < uv.1.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        simp only [h1, ↓reduceDIte, tourEdge, hn, hlt, Bool.not_not, hre, Bool.true_eq_false]
  right_inv := fun ⟨f, g⟩ => by
    apply Prod.ext
    · funext v u
      dsimp only
      have hne : u.1 ≠ v.1 := fun h => v.2 (h ▸ u.2)
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hcut : isCutEdge D (edgeVar u.1 v.1 hlt) = true := by
          simp [isCutEdge, decodeEdgeVar_edgeVar u.1 v.1 hlt, u.2, v.2]
        have hnf : ¬ isCutEdge D (edgeVar u.1 v.1 hlt) = false := by rw [hcut]; decide
        simp only [tourEdge, hlt, ↓reduceDIte, hnf, decodeEdgeVar_edgeVar u.1 v.1 hlt, u.2,
          Bool.true_eq_false]
      · have hn : ¬ u.1.val < v.1.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
        have hcut : isCutEdge D (edgeVar v.1 u.1 hgt) = true := by
          simp [isCutEdge, decodeEdgeVar_edgeVar v.1 u.1 hgt, u.2, v.2]
        have hnf : ¬ isCutEdge D (edgeVar v.1 u.1 hgt) = false := by rw [hcut]; decide
        simp only [tourEdge, hn, hgt, ↓reduceDIte, hnf, decodeEdgeVar_edgeVar v.1 u.1 hgt, v.2,
          Bool.not_not, Bool.true_eq_false]
    · funext ⟨e, hc⟩
      simp [hc]

private theorem card_dominated_by_fixed_subset {M k : Nat} (D : Finset (Fin M))
    (hcard : D.card = k) :
    (Finset.univ.filter (fun σ : Assignment (ramseyNumVars M) =>
      ∀ v : Fin M, v ∉ D → ∃ u ∈ D, tourEdge σ u v = true)).card =
    (2 ^ k - 1) ^ (M - k) *
      2 ^ Fintype.card {e : Fin (ramseyNumVars M) // isCutEdge D e = false} := by
  classical
  let E := tourSplitEquiv D
  let nonZero : Finset ({x : Fin M // x ∈ D} → Bool) :=
    Finset.univ.filter (fun h => ∃ u, h u = true)
  let goodCut : Finset ((v : {y : Fin M // y ∉ D}) → {x : Fin M // x ∈ D} → Bool) :=
    Fintype.piFinset (fun _ => nonZero)
  let goodPair := goodCut ×ˢ (Finset.univ : Finset ({e // isCutEdge D e = false} → Bool))
  have hbij : (Finset.univ.filter (fun σ : Assignment (ramseyNumVars M) =>
      ∀ v : Fin M, v ∉ D → ∃ u ∈ D, tourEdge σ u v = true)).card = goodPair.card := by
    refine Finset.card_bij (fun σ _ => E σ) ?_ ?_ ?_
    · intro σ hσ
      have hdom := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun v => ?_, Finset.mem_univ _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨u, huD, huv⟩ := hdom v.1 v.2
      exact ⟨⟨u, huD⟩, huv⟩
    · intro σ₁ _ σ₂ _ heq
      exact E.injective heq
    · intro p hp
      refine ⟨E.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, E.apply_symm_apply p⟩
      have hp1 := (Finset.mem_product.mp hp).1
      have hnv := Fintype.mem_piFinset.mp hp1 ⟨v, hv⟩
      obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hnv).2
      have hev : (E (E.symm p)).1 ⟨v, hv⟩ u = p.1 ⟨v, hv⟩ u := by rw [E.apply_symm_apply]
      exact ⟨u.1, u.2, by simpa [E, tourSplitEquiv] using hev.trans hu⟩
  rw [hbij, Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool]
  have hnonZero : nonZero.card = 2 ^ k - 1 := by
    have hcomp : nonZero = Finset.univ.erase (fun _ => false) := by
      ext h
      simp only [nonZero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      constructor
      · rintro ⟨u, hu⟩ heq
        have := congrFun heq u
        rw [hu] at this; cases this
      · intro hne
        by_contra hall
        apply hne
        funext u
        cases hu : h u
        · rfl
        · exact absurd ⟨u, hu⟩ hall
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, hcard]
  have hcompl : Fintype.card {y : Fin M // y ∉ D} = M - k := by
    have h1 : Fintype.card {y : Fin M // y ∉ D} = (Finset.univ.filter (fun y : Fin M => y ∉ D)).card := by
      rw [Fintype.card_subtype]
    rw [h1]
    have h2 : (Finset.univ.filter (fun y : Fin M => y ∉ D)) = Finset.univ \ D := by
      ext y; simp
    rw [h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  simp only [hnonZero, Finset.prod_const, Finset.card_univ, hcompl]

private theorem card_all_tour_assign_split {M k : Nat} (D : Finset (Fin M)) (hcard : D.card = k) :
    Fintype.card (Assignment (ramseyNumVars M)) =
      (2 ^ k) ^ (M - k) *
      2 ^ Fintype.card {e : Fin (ramseyNumVars M) // isCutEdge D e = false} := by
  classical
  rw [Fintype.card_congr (tourSplitEquiv D), Fintype.card_prod, Fintype.card_pi]
  have h1 : Fintype.card ({x : Fin M // x ∈ D} → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcard]
  have hcompl : Fintype.card {y : Fin M // y ∉ D} = M - k := by
    rw [Fintype.card_subtype]
    have h2 : (Finset.univ.filter (fun y : Fin M => y ∉ D)) = Finset.univ \ D := by
      ext y; simp
    rw [h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  have h2 : Fintype.card ({e : Fin (ramseyNumVars M) // isCutEdge D e = false} → Bool) =
      2 ^ Fintype.card {e : Fin (ramseyNumVars M) // isCutEdge D e = false} := by
    rw [Fintype.card_fun, Fintype.card_bool]
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, hcompl]

/-- **Pure Finite-Counting Paradoxical Tournament Criterion (`erdos_paradoxical_of_count_lt`):**
If `Nat.choose M k * (2 ^ k - 1) ^ (M - k) < (2 ^ k) ^ (M - k)`, then there exists a tournament
assignment `σ : Assignment (ramseyNumVars M)` such that no `k`-element subset of `Fin M` is a
dominating set of `tourEdge σ`. -/
theorem erdos_paradoxical_of_count_lt {M k : Nat} (hk : k ≤ M)
    (hlt : Nat.choose M k * (2 ^ k - 1) ^ (M - k) < (2 ^ k) ^ (M - k)) :
    ∃ σ : Assignment (ramseyNumVars M),
      ∀ D : List (Fin M), D.length ≤ k → ¬ IsDominatingSet (tourEdge σ) D := by
  classical
  let kSets : Finset (Finset (Fin M)) := Finset.powersetCard k Finset.univ
  let bad (D : Finset (Fin M)) : Finset (Assignment (ramseyNumVars M)) :=
    Finset.univ.filter (fun σ => ∀ v : Fin M, v ∉ D → ∃ u ∈ D, tourEdge σ u v = true)
  let totalBad : Finset (Assignment (ramseyNumVars M)) := kSets.biUnion bad
  have hD0 : ∃ D₀ ∈ kSets, D₀.card = k := by
    obtain ⟨D₀, hD₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
      (n := k) (by simp [hk])
    exact ⟨D₀, Finset.mem_powersetCard.mpr ⟨hD₀.1, hD₀.2⟩, hD₀.2⟩
  obtain ⟨D₀, _, hD₀card⟩ := hD0
  -- All `k`-subsets induce the exact same number of non-cut edges `ramseyNumVars M - k * (M - k)`.
  have hrest_eq : ∀ D ∈ kSets,
      (2 ^ k) ^ (M - k) *
        2 ^ Fintype.card {e : Fin (ramseyNumVars M) // isCutEdge D e = false} =
      Fintype.card (Assignment (ramseyNumVars M)) := by
    intro D hD
    exact (card_all_tour_assign_split D (Finset.mem_powersetCard.mp hD).2).symm
  have hrest_same : ∀ D ∈ kSets,
      2 ^ Fintype.card {e : Fin (ramseyNumVars M) // isCutEdge D e = false} =
      2 ^ Fintype.card {e : Fin (ramseyNumVars M) // isCutEdge D₀ e = false} := by
    intro D hD
    have h1 := hrest_eq D hD
    have h2 := (card_all_tour_assign_split D₀ hD₀card).symm
    have hpos : 0 < (2 ^ k) ^ (M - k) := Nat.pow_pos (Nat.pow_pos (by decide))
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  set R := 2 ^ Fintype.card {e : Fin (ramseyNumVars M) // isCutEdge D₀ e = false} with hR
  have hRpos : 0 < R := Nat.pow_pos (by decide)
  have hbad_le : totalBad.card ≤ Nat.choose M k * ((2 ^ k - 1) ^ (M - k) * R) := by
    calc totalBad.card
        ≤ ∑ D ∈ kSets, (bad D).card := Finset.card_biUnion_le
      _ = ∑ _D ∈ kSets, ((2 ^ k - 1) ^ (M - k) * R) := by
          refine Finset.sum_congr rfl fun D hD => ?_
          rw [card_dominated_by_fixed_subset D (Finset.mem_powersetCard.mp hD).2, hrest_same D hD]
      _ = kSets.card * ((2 ^ k - 1) ^ (M - k) * R) := by simp
      _ = Nat.choose M k * ((2 ^ k - 1) ^ (M - k) * R) := by
          simp [kSets, Finset.card_powersetCard]
  have hcard_lt : totalBad.card < (Finset.univ : Finset (Assignment (ramseyNumVars M))).card := by
    rw [Finset.card_univ, card_all_tour_assign_split D₀ hD₀card, ← hR]
    calc totalBad.card ≤ Nat.choose M k * ((2 ^ k - 1) ^ (M - k) * R) := hbad_le
      _ = (Nat.choose M k * (2 ^ k - 1) ^ (M - k)) * R := by ring
      _ < (2 ^ k) ^ (M - k) * R := Nat.mul_lt_mul_of_pos_right hlt hRpos
  have hne : (Finset.univ \ totalBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Assignment (ramseyNumVars M))) ⊆ totalBad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge := Finset.card_le_card hsub
    omega
  obtain ⟨σ, hσ⟩ := hne
  have hσ_not : σ ∉ totalBad := (Finset.mem_sdiff.mp hσ).2
  refine ⟨σ, fun L hLlen hLdom => ?_⟩
  have hcard_le : L.toFinset.card ≤ k := Nat.le_trans (List.toFinset_card_le L) hLlen
  obtain ⟨D, hsubD, hDcard⟩ := Finset.exists_superset_card_eq
    (s := L.toFinset) (n := k) hcard_le (by simp [hk])
  apply hσ_not
  refine Finset.mem_biUnion.mpr ⟨D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDcard⟩, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
  rcases hLdom v with hvL | ⟨u, huL, huv⟩
  · exact absurd (hsubD (List.mem_toFinset.mpr hvL)) hv
  · exact ⟨u, hsubD (List.mem_toFinset.mpr huL), huv⟩

/-- Elementary Bernoulli bound: for every `a ≥ 1`, `2 * a ^ a ≤ (a + 1) ^ a`. -/
theorem two_mul_pow_le_succ_pow {a : Nat} (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have hbern : ∀ r : Nat, a ^ r + r * a ^ (r - 1) ≤ (a + 1) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp
        | succ j =>
            simp only [Nat.add_sub_cancel] at ih ⊢
            rw [Nat.pow_succ (a + 1), Nat.mul_add, Nat.mul_one]
            have h1 : (a ^ (j + 1) + (j + 1) * a ^ j) * a ≤ (a + 1) ^ (j + 1) * a :=
              Nat.mul_le_mul_right a ih
            have h2 : a ^ (j + 1) ≤ (a + 1) ^ (j + 1) :=
              Nat.pow_le_pow_left (Nat.le_succ a) (j + 1)
            have h3 : (a ^ (j + 1) + (j + 1) * a ^ j) * a + a ^ (j + 1) =
                a ^ (j + 1 + 1) + (j + 1 + 1) * a ^ (j + 1) := by
              rw [Nat.pow_succ a (j + 1), Nat.pow_succ a j]; ring
            omega
  have h := hbern a
  cases a with
  | zero => omega
  | succ m =>
      simp only [Nat.add_sub_cancel] at h
      have hmul : (m + 1) * (m + 1) ^ m = (m + 1) ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hmul] at h
      omega

/-- Explicit Erdős (1963) paradoxical tournament threshold `M₀(k) = k + (3k² + 4k + 2)(2^k - 1)`. -/
def paradoxThreshold (k : Nat) : Nat :=
  k + (3 * k ^ 2 + 4 * k + 2) * (2 ^ k - 1)

private theorem paradox_r_le_two_pow (k : Nat) :
    3 * k ^ 2 + 4 * k + 3 ≤ 2 ^ (2 * k + 4) := by
  induction k with
  | zero => decide
  | succ m ih =>
      have hstep : 2 ^ (2 * (m + 1) + 4) = 4 * 2 ^ (2 * m + 4) := by
        rw [show 2 * (m + 1) + 4 = (2 * m + 4) + 2 by omega, Nat.pow_add]
        ring
      rw [hstep]
      have h4 : 3 * (m + 1) ^ 2 + 4 * (m + 1) + 3 ≤ 4 * (3 * m ^ 2 + 4 * m + 3) := by
        nlinarith
      omega

/-- Pulling back a paradoxical tournament along any surjection preserves having no `k`-dominating
set (so paradoxical tournaments exist for all `M ≥ paradoxThreshold k`). -/
theorem paradoxical_tournament_of_surj {M M' k : Nat} {T : Fin M → Fin M → Bool}
    (_hT : IsTournament T)
    (hno : ∀ D : List (Fin M), D.length ≤ k → ¬ IsDominatingSet T D)
    (f : Fin M' → Fin M) (hsurj : Function.Surjective f) :
    ∀ D : List (Fin M'), D.length ≤ k → ¬ IsDominatingSet (pullbackTournament T f) D := by
  intro D hDlen hDdom
  refine hno (D.map f) (by simpa using hDlen) (fun y => ?_)
  obtain ⟨v, rfl⟩ := hsurj y
  rcases hDdom v with hvD | ⟨u, huD, huv⟩
  · exact Or.inl (List.mem_map_of_mem hvD)
  · by_cases hfeq : f u = f v
    · exact Or.inl (hfeq ▸ List.mem_map_of_mem huD)
    · dsimp only [pullbackTournament] at huv
      simp only [hfeq, ne_eq, not_false_eq_true, ↓reduceIte] at huv
      exact Or.inr ⟨f u, List.mem_map_of_mem huD, huv⟩

/-- **Erdős (1963) Paradoxical Tournament Theorem (`erdos_paradoxical_tournament_exists`):**
For every `k ≥ 1` and every `M ≥ paradoxThreshold k`, there exists a tournament `T` on `Fin M`
(indeed realized by an edge assignment `σ : Assignment (ramseyNumVars M)`) admitting no
dominating set of size `≤ k`. -/
theorem erdos_paradoxical_tournament_exists {k M : Nat} (hk : 1 ≤ k)
    (hM : paradoxThreshold k ≤ M) :
    ∃ σ : Assignment (ramseyNumVars M),
      ∀ D : List (Fin M), D.length ≤ k → ¬ IsDominatingSet (tourEdge σ) D := by
  set M₀ := paradoxThreshold k with hM₀
  set r := 3 * k ^ 2 + 4 * k + 2 with hr
  have ha : 1 ≤ 2 ^ k - 1 := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hM₀_ge : k ≤ M₀ := by simp [hM₀, paradoxThreshold]
  have hsub : M₀ - k = r * (2 ^ k - 1) := by
    simp [hM₀, paradoxThreshold, hr]
  have hbern : 2 * (2 ^ k - 1) ^ (2 ^ k - 1) ≤ (2 ^ k) ^ (2 ^ k - 1) := by
    have h := two_mul_pow_le_succ_pow ha
    have heq : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.one_le_two_pow)
    rwa [heq] at h
  have hpow_r : 2 ^ r * (2 ^ k - 1) ^ (M₀ - k) ≤ (2 ^ k) ^ (M₀ - k) := by
    rw [hsub, Nat.mul_comm r, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hbern r
  have hM₀_lt : M₀ < 2 ^ (3 * k + 4) := by
    have h1 := paradox_r_le_two_pow k
    have h2 : M₀ < (r + 1) * 2 ^ k := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
      have : M₀ = k + r * (2 ^ k - 1) := rfl
      have hle : r * (2 ^ k - 1) ≤ r * 2 ^ k := Nat.mul_le_mul_left r (Nat.sub_le _ _)
      rw [Nat.add_one_mul]
      omega
    have h3 : (r + 1) * 2 ^ k ≤ 2 ^ (2 * k + 4) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) (by omega)
    have h4 : 2 ^ (2 * k + 4) * 2 ^ k = 2 ^ (3 * k + 4) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hchoose_lt : Nat.choose M₀ k < 2 ^ r := by
    have hchoose_le : ∀ (n j : Nat), Nat.choose n j ≤ n ^ j := by
      intro n j
      induction j generalizing n with
      | zero => simp
      | succ j ih =>
          cases n with
          | zero => simp
          | succ m =>
              have hstep : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
                rw [Nat.mul_comm (j + 1), ← Nat.add_one_mul_choose_eq]
              have hle1 : Nat.choose m j ≤ (m + 1) ^ j :=
                Nat.le_trans (ih m) (Nat.pow_le_pow_left (Nat.le_succ m) j)
              have hmul : Nat.choose (m + 1) (j + 1) ≤ (m + 1) * Nat.choose m j := by
                have : 1 * Nat.choose (m + 1) (j + 1) ≤ (j + 1) * Nat.choose (m + 1) (j + 1) :=
                  Nat.mul_le_mul_right _ (Nat.succ_pos j)
                omega
              calc Nat.choose (m + 1) (j + 1)
                  ≤ (m + 1) * Nat.choose m j := hmul
                _ ≤ (m + 1) * (m + 1) ^ j := Nat.mul_le_mul_left (m + 1) hle1
                _ = (m + 1) ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : Nat.choose M₀ k ≤ M₀ ^ k := hchoose_le M₀ k
    have h2 : M₀ ^ k < (2 ^ (3 * k + 4)) ^ k := Nat.pow_lt_pow_left hM₀_lt (by omega)
    have h3 : (2 ^ (3 * k + 4)) ^ k = 2 ^ (3 * k ^ 2 + 4 * k) := by
      rw [← Nat.pow_mul]; congr 1; ring
    have h4 : 2 ^ (3 * k ^ 2 + 4 * k) < 2 ^ r := by
      refine Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hlt : Nat.choose M₀ k * (2 ^ k - 1) ^ (M₀ - k) < (2 ^ k) ^ (M₀ - k) := by
    have hpos : 0 < (2 ^ k - 1) ^ (M₀ - k) := Nat.pow_pos ha
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hchoose_lt hpos) hpow_r
  obtain ⟨σ₀, hσ₀⟩ := erdos_paradoxical_of_count_lt hM₀_ge hlt
  have hM₀_pos : 0 < M₀ := by omega
  let f : Fin M → Fin M₀ := fun u =>
    if h : u.val < M₀ then ⟨u.val, h⟩ else ⟨0, hM₀_pos⟩
  have hsurj : Function.Surjective f := fun y =>
    ⟨⟨y.val, Nat.lt_of_lt_of_le y.isLt hM⟩, by simp [f, y.isLt]⟩
  let T := pullbackTournament (tourEdge σ₀) f
  have hT : IsTournament T := pullbackTournament_isTournament (tourEdge_isTournament σ₀) f
  refine ⟨tournamentToAssign T, fun D hDlen hDdom => ?_⟩
  have hdomT : IsDominatingSet T D := by
    intro v
    rcases hDdom v with hv | ⟨u, hu, huv⟩
    · exact Or.inl hv
    · rw [tourEdge_tournamentToAssign hT] at huv
      exact Or.inr ⟨u, hu, huv⟩
  exact paradoxical_tournament_of_surj (tourEdge_isTournament σ₀) hσ₀ f hsurj D hDlen hdomT

/-! ## Section 5: Propositional CNF Encodings `domSetCNF`, `fixedTourDomSetCNF`, & `ramseyExpCNF` -/

/-- Canonical enumeration of all `k`-element strictly increasing vertex subsets of `Fin N`. -/
def domSetSubsets (N k : Nat) : List (List (Fin N)) :=
  kSublists k (List.finRange N)

/-- Number of `k`-element subsets of `Fin N`, equal to `Nat.choose N k`. -/
def numKSubsets (N k : Nat) : Nat :=
  (domSetSubsets N k).length

/-- `numKSubsets N k = Nat.choose N k`. -/
@[simp] theorem numKSubsets_eq_choose (N k : Nat) : numKSubsets N k = Nat.choose N k := by
  simp [numKSubsets, domSetSubsets]

/-- The `idx`-th `k`-element subset of `Fin N`. -/
def kSubsetOf (N k : Nat) (idx : Fin (numKSubsets N k)) : List (Fin N) :=
  (domSetSubsets N k).get idx

private theorem length_mem_kSublists_local {α : Type} :
    ∀ {r : Nat} {xs S : List α}, S ∈ kSublists r xs → S.length = r
  | 0, _, _, h => by
      simp only [kSublists, List.mem_singleton] at h; rw [h]; rfl
  | _ + 1, [], _, h => by simp [kSublists] at h
  | r + 1, x :: xs, S, h => by
      simp only [kSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨T, hT, rfl⟩ | h
      · simp [length_mem_kSublists_local hT]
      · exact length_mem_kSublists_local h

private theorem nodup_mem_kSublists_local {α : Type} :
    ∀ {r : Nat} {xs S : List α}, xs.Nodup → S ∈ kSublists r xs → S.Nodup
  | 0, _, _, _, h => by
      simp only [kSublists, List.mem_singleton] at h; rw [h]; exact List.nodup_nil
  | _ + 1, [], _, _, h => by simp [kSublists] at h
  | r + 1, x :: xs, S, hnd, h => by
      obtain ⟨hx_nin, hnd_xs⟩ := List.nodup_cons.mp hnd
      simp only [kSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨T, hT, rfl⟩ | h
      · have hsub : ∀ y ∈ T, y ∈ xs := by
          have haux : ∀ {r' : Nat} {ys U : List α}, U ∈ kSublists r' ys → ∀ y ∈ U, y ∈ ys := by
            intro r' ys
            induction ys generalizing r' with
            | nil =>
                intro U hU y hy
                cases r' with
                | zero => simp [kSublists] at hU; subst hU; cases hy
                | succ _ => simp [kSublists] at hU
            | cons a as iha =>
                intro U hU y hy
                cases r' with
                | zero => simp [kSublists] at hU; subst hU; cases hy
                | succ r'' =>
                    simp only [kSublists, List.mem_append, List.mem_map] at hU
                    rcases hU with ⟨V, hV, rfl⟩ | hU'
                    · rcases List.mem_cons.mp hy with rfl | hy'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem a (iha hV y hy')
                    · exact List.mem_cons_of_mem a (iha hU' y hy)
          exact haux hT
        exact List.nodup_cons.mpr ⟨fun hm => hx_nin (hsub x hm), nodup_mem_kSublists_local hnd_xs hT⟩
      · exact nodup_mem_kSublists_local hnd_xs h

/-- Every `kSubsetOf N k idx` has length `k`. -/
theorem kSubsetOf_length (N k : Nat) (idx : Fin (numKSubsets N k)) :
    (kSubsetOf N k idx).length = k :=
  length_mem_kSublists_local (List.get_mem (domSetSubsets N k) idx)

/-- Every `kSubsetOf N k idx` is duplicate-free. -/
theorem kSubsetOf_nodup (N k : Nat) (idx : Fin (numKSubsets N k)) :
    (kSubsetOf N k idx).Nodup :=
  nodup_mem_kSublists_local (List.nodup_finRange N) (List.get_mem (domSetSubsets N k) idx)

/-- Every duplicate-free `k`-element vertex list `D` equals some `kSubsetOf N k idx` as a set. -/
theorem exists_kSubsetOf_equiv {N k : Nat} {D : List (Fin N)} (hnd : D.Nodup) (hlen : D.length = k) :
    ∃ idx : Fin (numKSubsets N k), ∀ v : Fin N, v ∈ kSubsetOf N k idx ↔ v ∈ D := by
  let S := (List.finRange N).filter (fun v => decide (v ∈ D))
  have hmemS : ∀ v : Fin N, v ∈ S ↔ v ∈ D := fun v => by simp [S, List.mem_finRange]
  have hndS : S.Nodup := (List.nodup_finRange N).filter _
  have hlenS : S.length = k :=
    ((List.perm_ext_iff_of_nodup hndS hnd).mpr hmemS).length_eq.trans hlen
  have hS_in : S ∈ domSetSubsets N k := hlenS ▸ filter_mem_kSublists (List.finRange N) _
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hS_in
  exact ⟨⟨i, hi⟩, fun v => by
    have hk : kSubsetOf N k ⟨i, hi⟩ = S := hget
    rw [hk]; exact hmemS v⟩

/-- Total number of propositional variables in `domSetCNF N k`:
`ramseyNumVars N` tournament edge variables plus `numKSubsets N k * N` witness variables `y_{idx, v}`. -/
def domSetNumVars (N k : Nat) : Nat :=
  ramseyNumVars N + numKSubsets N k * N

/-- Propositional variable for tournament edge `{u, v}` (`u < v`) inside `domSetCNF N k`. -/
def domSetEdgeVar {N k : Nat} (u v : Fin N) (h : u.val < v.val) : Fin (domSetNumVars N k) :=
  ⟨(edgeVar u v h).val, Nat.lt_of_lt_of_le (edgeVar u v h).isLt (Nat.le_add_right _ _)⟩

/-- Propositional variable `y_{idx, v}` asserting vertex `v` is undefeated by `kSubsetOf N k idx`. -/
def domSetWitVar {N k : Nat} (idx : Fin (numKSubsets N k)) (v : Fin N) : Fin (domSetNumVars N k) :=
  ⟨ramseyNumVars N + idx.val * N + v.val, by
    have h1 : idx.val * N + v.val < numKSubsets N k * N := by
      have hidx : idx.val + 1 ≤ numKSubsets N k := idx.isLt
      calc idx.val * N + v.val < idx.val * N + N := Nat.add_lt_add_left v.isLt _
        _ = (idx.val + 1) * N := (Nat.succ_mul idx.val N).symm
        _ ≤ numKSubsets N k * N := Nat.mul_le_mul_right N hidx
    unfold domSetNumVars; omega⟩

/-- Edge-variable indices are strictly below witness-variable indices. -/
theorem domSetEdgeVar_ne_witVar {N k : Nat} (u v : Fin N) (h : u.val < v.val)
    (idx : Fin (numKSubsets N k)) (w : Fin N) :
    domSetEdgeVar (k := k) u v h ≠ domSetWitVar idx w := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [domSetEdgeVar, domSetWitVar] at hval
  have hlt := (edgeVar u v h).isLt
  omega

/-- Injectivity of `domSetWitVar` in `(idx, v)`. -/
theorem domSetWitVar_inj {N k : Nat} {i₁ i₂ : Fin (numKSubsets N k)} {v₁ v₂ : Fin N}
    (heq : domSetWitVar i₁ v₁ = domSetWitVar i₂ v₂) : i₁ = i₂ ∧ v₁ = v₂ := by
  have hval := congrArg Fin.val heq
  dsimp only [domSetWitVar] at hval
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) v₁.isLt
  have hsub : i₁.val * N + v₁.val = i₂.val * N + v₂.val := by omega
  have hq : i₁.val = i₂.val := by
    have h1 : (i₁.val * N + v₁.val) / N = i₁.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt v₁.isLt,
        Nat.zero_add]
    have h2 : (i₂.val * N + v₂.val) / N = i₂.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt v₂.isLt,
        Nat.zero_add]
    rw [← h1, hsub, h2]
  exact ⟨Fin.ext hq, Fin.ext (by rw [hq] at hsub; omega)⟩

/-- Literal asserting `¬(u → v)` (i.e. `v → u`) for distinct `u ≠ v` in `domSetCNF N k`. -/
def notBeatsLit {N k : Nat} (u v : Fin N) (hne : u ≠ v) : Lit (domSetNumVars N k) :=
  if h : u.val < v.val then
    ⟨domSetEdgeVar u v h, false⟩
  else
    ⟨domSetEdgeVar v u (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h)
      fun he => hne (Fin.ext he.symm)), true⟩

/-- Extract the tournament edge assignment from a full assignment to `domSetCNF N k`. -/
def domSetProjEdge {N k : Nat} (a : Assignment (domSetNumVars N k)) :
    Assignment (ramseyNumVars N) :=
  fun e => a ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩

/-- `notBeatsLit u v hne` evaluates to `!(tourEdge (domSetProjEdge a) u v)`. -/
theorem notBeatsLit_eval {N k : Nat} (a : Assignment (domSetNumVars N k))
    (u v : Fin N) (hne : u ≠ v) :
    (notBeatsLit (k := k) u v hne).eval a = !(tourEdge (domSetProjEdge a) u v) := by
  dsimp only [notBeatsLit, tourEdge, domSetProjEdge, domSetEdgeVar]
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · simp only [hlt, ↓reduceDIte, Lit.eval]
    cases a ⟨(edgeVar u v hlt).val, _⟩ <;> rfl
  · have hn : ¬ u.val < v.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    simp only [hn, hgt, ↓reduceDIte, Lit.eval]
    cases a ⟨(edgeVar v u hgt).val, _⟩ <;> rfl

/-- Witness-existence clause `⋁_{v : Fin N} y_{idx, v}` for subset `idx`. -/
def domSetExistClause (N k : Nat) (idx : Fin (numKSubsets N k)) : Clause (domSetNumVars N k) :=
  (List.finRange N).map fun v => ⟨domSetWitVar idx v, true⟩

/-- Exclusion unit clauses `¬y_{idx, u}` for every `u ∈ kSubsetOf N k idx`. -/
def domSetExclClauses (N k : Nat) (idx : Fin (numKSubsets N k)) : CNF (domSetNumVars N k) :=
  (kSubsetOf N k idx).map fun u => [⟨domSetWitVar idx u, false⟩]

/-- Non-domination binary clauses `¬y_{idx, v} ∨ ¬(u → v)` for all `v : Fin N` and
`u ∈ kSubsetOf N k idx` with `u ≠ v`. -/
def domSetBeatClauses (N k : Nat) (idx : Fin (numKSubsets N k)) : CNF (domSetNumVars N k) :=
  (List.finRange N).flatMap fun v =>
    (kSubsetOf N k idx).filterMap fun u =>
      if hne : u ≠ v then
        some [⟨domSetWitVar idx v, false⟩, notBeatsLit u v hne]
      else none

/-- **Propositional Tournament Dominating-Set CNF (`domSetCNF N k`):**
Asserts that the tournament encoded by `e_{u, v}` has no dominating set of size `k`, via witness
variables `y_{idx, v}` naming an undefeated vertex `v ∉ D_idx` for every `k`-subset `D_idx`. -/
def domSetCNF (N k : Nat) : CNF (domSetNumVars N k) :=
  (List.finRange (numKSubsets N k)).flatMap fun idx =>
    domSetExistClause N k idx :: (domSetExclClauses N k idx ++ domSetBeatClauses N k idx)

/-- Exact clause membership characterization for `domSetCNF N k`. -/
theorem mem_domSetCNF_iff {N k : Nat} (c : Clause (domSetNumVars N k)) :
    c ∈ domSetCNF N k ↔
      (∃ idx : Fin (numKSubsets N k), c = domSetExistClause N k idx) ∨
      (∃ (idx : Fin (numKSubsets N k)) (u : Fin N),
        u ∈ kSubsetOf N k idx ∧ c = [⟨domSetWitVar idx u, false⟩]) ∨
      (∃ (idx : Fin (numKSubsets N k)) (v u : Fin N) (hne : u ≠ v),
        u ∈ kSubsetOf N k idx ∧ c = [⟨domSetWitVar idx v, false⟩, notBeatsLit u v hne]) := by
  simp only [domSetCNF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.mem_append, domSetExclClauses, List.mem_map, domSetBeatClauses, List.mem_filterMap]
  constructor
  · rintro ⟨idx, rfl | ⟨u, hu, rfl⟩ | ⟨v, u, hu, hopt⟩⟩
    · exact Or.inl ⟨idx, rfl⟩
    · exact Or.inr (Or.inl ⟨idx, u, hu, rfl⟩)
    · split_ifs at hopt with hne
      injection hopt with hceq
      exact Or.inr (Or.inr ⟨idx, v, u, hne, hu, hceq.symm⟩)
  · rintro (⟨idx, rfl⟩ | ⟨idx, u, hu, rfl⟩ | ⟨idx, v, u, hne, hu, rfl⟩)
    · exact ⟨idx, Or.inl rfl⟩
    · exact ⟨idx, Or.inr (Or.inl ⟨u, hu, rfl⟩)⟩
    · exact ⟨idx, Or.inr (Or.inr ⟨v, u, hu, by simp [hne]⟩)⟩

/-- **Exact Semantic Characterization of `domSetCNF N k` (`domSetCNF_sat_iff`):**
`domSetCNF N k` is satisfiable iff there exists a tournament `tourEdge σ` on `Fin N` with no
duplicate-free dominating set of exact size `k`. -/
theorem domSetCNF_sat_iff (N k : Nat) :
    (∃ a : Assignment (domSetNumVars N k), (domSetCNF N k).eval a = true) ↔
      ∃ σ : Assignment (ramseyNumVars N),
        ∀ D : List (Fin N), D.Nodup → D.length = k → ¬ IsDominatingSet (tourEdge σ) D := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨domSetProjEdge a, fun D hnd hlen hdom => ?_⟩
    obtain ⟨idx, hidx⟩ := exists_kSubsetOf_equiv hnd hlen
    have hall := (CNF.eval_eq_true_iff _ a).mp ha
    have hex := hall (domSetExistClause N k idx)
      ((mem_domSetCNF_iff _).mpr (Or.inl ⟨idx, rfl⟩))
    obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff _ a).mp hex
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt_mem
    have hyv : a (domSetWitVar idx v) = true := by simpa [Lit.eval] using hlt_ev
    rcases hdom v with hvD | ⟨u, huD, huv⟩
    · have hvK : v ∈ kSubsetOf N k idx := (hidx v).mpr hvD
      have hcl := hall [⟨domSetWitVar idx v, false⟩]
        ((mem_domSetCNF_iff _).mpr (Or.inr (Or.inl ⟨idx, v, hvK, rfl⟩)))
      simp [Clause.eval, Lit.eval, hyv] at hcl
    · have huK : u ∈ kSubsetOf N k idx := (hidx u).mpr huD
      have hne : u ≠ v := fun h => by
        subst h; rw [(tourEdge_isTournament _).1] at huv; cases huv
      have hcl := hall [⟨domSetWitVar idx v, false⟩, notBeatsLit u v hne]
        ((mem_domSetCNF_iff _).mpr (Or.inr (Or.inr ⟨idx, v, u, hne, huK, rfl⟩)))
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, notBeatsLit_eval,
        huv] at hcl
      simp [Lit.eval, hyv] at hcl
  · rintro ⟨σ, hσ⟩
    have hex_wit : ∀ idx : Fin (numKSubsets N k),
        ∃ v : Fin N, v ∉ kSubsetOf N k idx ∧ ∀ u ∈ kSubsetOf N k idx, tourEdge σ u v = false := by
      intro idx
      have hnot := hσ (kSubsetOf N k idx) (kSubsetOf_nodup N k idx) (kSubsetOf_length N k idx)
      have hfind : ∃ v ∈ List.finRange N,
          !(decide (v ∈ kSubsetOf N k idx) ||
            (kSubsetOf N k idx).any (fun u => tourEdge σ u v)) = true := by
        by_contra hnone
        apply hnot
        refine (isDominatingSetBool_eq_true_iff (tourEdge σ) (kSubsetOf N k idx)).mp ?_
        refine List.all_eq_true.mpr fun v hv => ?_
        cases hb : (decide (v ∈ kSubsetOf N k idx) ||
            (kSubsetOf N k idx).any (fun u => tourEdge σ u v)) with
        | true => rfl
        | false =>
            exfalso
            exact hnone ⟨v, hv, by simp [hb]⟩
      obtain ⟨v, _, hv⟩ := hfind
      have hv' : (decide (v ∈ kSubsetOf N k idx) ||
          (kSubsetOf N k idx).any (fun u => tourEdge σ u v)) = false := by
        cases h : (decide (v ∈ kSubsetOf N k idx) ||
            (kSubsetOf N k idx).any (fun u => tourEdge σ u v)) with
        | false => rfl
        | true => rw [h] at hv; simp at hv
      rw [Bool.or_eq_false_iff] at hv'
      have hv1 : v ∉ kSubsetOf N k idx := decide_eq_false_iff_not.mp hv'.1
      have hv2 : ∀ u ∈ kSubsetOf N k idx, tourEdge σ u v = false := by
        intro u hu
        have hfalse := List.any_eq_false.mp hv'.2 u hu
        cases h : tourEdge σ u v with
        | false => rfl
        | true => exact absurd h hfalse
      exact ⟨v, hv1, hv2⟩
    let chooseWit (idx : Fin (numKSubsets N k)) : Option (Fin N) :=
      (List.finRange N).find? fun v =>
        !decide (v ∈ kSubsetOf N k idx) &&
          (kSubsetOf N k idx).all (fun u => !(tourEdge σ u v))
    have hchoose : ∀ idx : Fin (numKSubsets N k),
        ∃ v : Fin N, chooseWit idx = some v ∧
          v ∉ kSubsetOf N k idx ∧ ∀ u ∈ kSubsetOf N k idx, tourEdge σ u v = false := by
      intro idx
      cases hf : chooseWit idx with
      | some v =>
          have hp := (List.find?_eq_some_iff_append.mp hf).1
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            List.all_eq_true] at hp
          exact ⟨v, rfl, hp.1, hp.2⟩
      | none =>
          exfalso
          obtain ⟨v, hvnin, hvbeat⟩ := hex_wit idx
          have hno := List.find?_eq_none.mp hf v (List.mem_finRange v)
          have hok : (!decide (v ∈ kSubsetOf N k idx) &&
              (kSubsetOf N k idx).all (fun u => !(tourEdge σ u v))) = true := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              List.all_eq_true]
            exact ⟨hvnin, hvbeat⟩
          exact hno hok
    let a : Assignment (domSetNumVars N k) := fun q =>
      if hlt : q.val < ramseyNumVars N then
        σ ⟨q.val, hlt⟩
      else
        if hN : 0 < N then
          let off := q.val - ramseyNumVars N
          let idxVal := off / N
          let vVal := off % N
          if hidx : idxVal < numKSubsets N k then
            chooseWit ⟨idxVal, hidx⟩ == some ⟨vVal, Nat.mod_lt off hN⟩
          else false
        else false
    have hproj : domSetProjEdge a = σ := by
      funext e
      simp [domSetProjEdge, a, e.isLt]
    have hwit_eval : ∀ (idx : Fin (numKSubsets N k)) (v : Fin N),
        a (domSetWitVar idx v) = (chooseWit idx == some v) := by
      intro idx v
      have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
      have hnot : ¬ (domSetWitVar idx v).val < ramseyNumVars N := by
        dsimp only [domSetWitVar]; omega
      have hoff : (domSetWitVar idx v).val - ramseyNumVars N = idx.val * N + v.val := by
        dsimp only [domSetWitVar]; omega
      have hdiv : (idx.val * N + v.val) / N = idx.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt v.isLt,
          Nat.zero_add]
      have hmod : (idx.val * N + v.val) % N = v.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
      dsimp only [a]
      simp only [hnot, hN, ↓reduceDIte, hoff, hdiv, idx.isLt]
      congr 2
      exact Fin.ext hmod
    refine ⟨a, (CNF.eval_eq_true_iff _ a).mpr fun c hc => ?_⟩
    rcases (mem_domSetCNF_iff c).mp hc with
      ⟨idx, rfl⟩ | ⟨idx, u, hu, rfl⟩ | ⟨idx, v, u, hne, hu, rfl⟩
    · obtain ⟨v, hv_eq, _, _⟩ := hchoose idx
      refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨domSetWitVar idx v, true⟩, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
      · simp [Lit.eval, hwit_eval, hv_eq]
    · obtain ⟨v, hv_eq, hvnin, _⟩ := hchoose idx
      have hne_uv : v ≠ u := fun h => hvnin (h ▸ hu)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, hwit_eval,
        hv_eq]
      have hbeq : (some v == some u) = false := by
        cases h : (some v == some u) with
        | false => rfl
        | true => exact absurd (Option.some.inj (eq_of_beq h)) hne_uv
      rw [hbeq]; rfl
    · obtain ⟨w, hw_eq, _, hwbeat⟩ := hchoose idx
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, notBeatsLit_eval,
        hproj]
      simp only [Lit.eval, hwit_eval, hw_eq]
      by_cases hvw : w = v
      · subst hvw
        simp [hwbeat u hu]
      · have hbeq : (some w == some v) = false := by
          cases h : (some w == some v) with
          | false => rfl
          | true => exact absurd (Option.some.inj (eq_of_beq h)) hvw
        rw [hbeq]; rfl

/-- **Unconditional Unsatisfiability of `domSetCNF (2 ^ n) n` (`domSetCNF_unsat`):**
For every `n ≥ 1`, `domSetCNF (2 ^ n) n` is unsatisfiable (choice-free!). -/
theorem domSetCNF_unsat {n : Nat} (hn : 1 ≤ n) : (domSetCNF (2 ^ n) n).Unsatisfiable := by
  intro a
  cases ha : (domSetCNF (2 ^ n) n).eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨σ, hσ⟩ := (domSetCNF_sat_iff (2 ^ n) n).mp ⟨a, ha⟩
      obtain ⟨D, hnd, hlen, hdom⟩ := tournament_domset_exact_size hn (tourEdge_isTournament σ)
      exact hσ D hnd hlen hdom

/-- Unsatisfiability of `domSetCNF N k` for any `N < 2 ^ k` with `k ≤ N`. -/
theorem domSetCNF_unsat_of_lt_pow {N k : Nat} (hkN : k ≤ N) (hN : N < 2 ^ k) :
    (domSetCNF N k).Unsatisfiable := by
  intro a
  cases ha : (domSetCNF N k).eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨σ, hσ⟩ := (domSetCNF_sat_iff N k).mp ⟨a, ha⟩
      obtain ⟨D₀, hnd₀, hlen₀, _, hdom₀⟩ :=
        tournament_domset_lt_pow (tourEdge_isTournament σ) k (List.finRange N)
          (List.nodup_finRange N) (by simpa using hN)
      obtain ⟨D, hnd, hlen, hsub⟩ := pad_nodup_fin_list hkN D₀ hnd₀ hlen₀
      exact hσ D hnd hlen
        (IsDominatingSet.mono (fun v => hdom₀ v (List.mem_finRange v)) hsub)

/-- **Paradoxical Satisfiability Phase (`domSetCNF_sat_paradoxical`):**
For every `k ≥ 1` and `M ≥ paradoxThreshold k`, `domSetCNF M k` is satisfiable. -/
theorem domSetCNF_sat_paradoxical {k M : Nat} (hk : 1 ≤ k) (hM : paradoxThreshold k ≤ M) :
    ∃ a : Assignment (domSetNumVars M k), (domSetCNF M k).eval a = true := by
  obtain ⟨σ, hσ⟩ := erdos_paradoxical_tournament_exists hk hM
  exact (domSetCNF_sat_iff M k).mpr ⟨σ, fun D _ hlen => hσ D (Nat.le_of_eq hlen)⟩

/-- Unit clauses fixing every edge variable of `domSetCNF N k` to match a fixed tournament `T`. -/
def fixedTourEdgeUnitClauses {N : Nat} (T : Fin N → Fin N → Bool) (k : Nat) :
    CNF (domSetNumVars N k) :=
  (List.finRange (ramseyNumVars N)).map fun e =>
    let uv := (decodeEdgeVar e).1
    [⟨⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩, T uv.1 uv.2⟩]

/-- **Fixed-Tournament `DomSet` CNF (`fixedTourDomSetCNF T k`):**
`domSetCNF N k` specialized to a fixed tournament `T` (such as a circuit-compressed tournament
`E.toTournament` or a pullback tournament `pullbackTournament T₀ g`) via unit edge clauses. -/
def fixedTourDomSetCNF {N : Nat} (T : Fin N → Fin N → Bool) (k : Nat) : CNF (domSetNumVars N k) :=
  fixedTourEdgeUnitClauses T k ++ domSetCNF N k

/-- `fixedTourDomSetCNF T k` is satisfiable iff `T` has no duplicate-free dominating set of exact
size `k`. -/
theorem fixedTourDomSetCNF_sat_iff {N : Nat} {T : Fin N → Fin N → Bool} (hT : IsTournament T)
    (k : Nat) :
    (∃ a : Assignment (domSetNumVars N k), (fixedTourDomSetCNF T k).eval a = true) ↔
      ∀ D : List (Fin N), D.Nodup → D.length = k → ¬ IsDominatingSet T D := by
  constructor
  · rintro ⟨a, ha⟩ D hnd hlen hdom
    rw [fixedTourDomSetCNF, cnf_eval_append, Bool.and_eq_true] at ha
    have hproj : domSetProjEdge a = tournamentToAssign T := by
      funext e
      have hcl := (CNF.eval_eq_true_iff _ a).mp ha.1
        [⟨⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩,
          T (decodeEdgeVar e).1.1 (decodeEdgeVar e).1.2⟩]
        (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        beq_iff_eq] at hcl
      exact hcl
    have hdom' : IsDominatingSet (tourEdge (domSetProjEdge a)) D := by
      rw [hproj]
      intro v
      rcases hdom v with hv | ⟨u, hu, huv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨u, hu, (tourEdge_tournamentToAssign hT u v).trans huv⟩
    obtain ⟨idx, hidx⟩ := exists_kSubsetOf_equiv hnd hlen
    have hall := (CNF.eval_eq_true_iff _ a).mp ha.2
    have hex := hall (domSetExistClause N k idx)
      ((mem_domSetCNF_iff _).mpr (Or.inl ⟨idx, rfl⟩))
    obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff _ a).mp hex
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt_mem
    have hyv : a (domSetWitVar idx v) = true := by simpa [Lit.eval] using hlt_ev
    rcases hdom' v with hvD | ⟨u, huD, huv⟩
    · have hcl := hall [⟨domSetWitVar idx v, false⟩]
        ((mem_domSetCNF_iff _).mpr (Or.inr (Or.inl ⟨idx, v, (hidx v).mpr hvD, rfl⟩)))
      simp [Clause.eval, Lit.eval, hyv] at hcl
    · have hne : u ≠ v := fun h => by
        subst h; rw [(tourEdge_isTournament _).1] at huv; cases huv
      have hcl := hall [⟨domSetWitVar idx v, false⟩, notBeatsLit u v hne]
        ((mem_domSetCNF_iff _).mpr (Or.inr (Or.inr ⟨idx, v, u, hne, (hidx u).mpr huD, rfl⟩)))
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, notBeatsLit_eval,
        huv] at hcl
      simp [Lit.eval, hyv] at hcl
  · intro hno
    have hσ : ∀ D : List (Fin N), D.Nodup → D.length = k →
        ¬ IsDominatingSet (tourEdge (tournamentToAssign T)) D := by
      intro D hnd hlen hdom
      refine hno D hnd hlen fun v => ?_
      rcases hdom v with hv | ⟨u, hu, huv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨u, hu, (tourEdge_tournamentToAssign hT u v).symm.trans huv⟩
    -- Build the exact assignment extending `tournamentToAssign T`
    let chooseWit (idx : Fin (numKSubsets N k)) : Option (Fin N) :=
      (List.finRange N).find? fun v =>
        !decide (v ∈ kSubsetOf N k idx) &&
          (kSubsetOf N k idx).all (fun u => !(T u v))
    have hchoose : ∀ idx : Fin (numKSubsets N k),
        ∃ v : Fin N, chooseWit idx = some v ∧
          v ∉ kSubsetOf N k idx ∧ ∀ u ∈ kSubsetOf N k idx, T u v = false := by
      intro idx
      cases hf : chooseWit idx with
      | some v =>
          have hp := (List.find?_eq_some_iff_append.mp hf).1
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            List.all_eq_true] at hp
          exact ⟨v, rfl, hp.1, hp.2⟩
      | none =>
          exfalso
          apply hno (kSubsetOf N k idx) (kSubsetOf_nodup N k idx) (kSubsetOf_length N k idx)
          refine (isDominatingSetBool_eq_true_iff T (kSubsetOf N k idx)).mp ?_
          refine List.all_eq_true.mpr fun v hv => ?_
          cases hb : (decide (v ∈ kSubsetOf N k idx) ||
              (kSubsetOf N k idx).any (fun u => T u v)) with
          | true => rfl
          | false =>
              exfalso
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hb
              have hok : (!decide (v ∈ kSubsetOf N k idx) &&
                  (kSubsetOf N k idx).all (fun u => !(T u v))) = true := by
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                  List.all_eq_true]
                exact ⟨hb.1, fun u hu => by
                  cases h : T u v with
                  | false => rfl
                  | true => exact absurd h (hb.2 u hu)⟩
              exact List.find?_eq_none.mp hf v hv hok
    let a : Assignment (domSetNumVars N k) := fun q =>
      if hlt : q.val < ramseyNumVars N then
        tournamentToAssign T ⟨q.val, hlt⟩
      else
        if hN : 0 < N then
          let off := q.val - ramseyNumVars N
          let idxVal := off / N
          let vVal := off % N
          if hidx : idxVal < numKSubsets N k then
            chooseWit ⟨idxVal, hidx⟩ == some ⟨vVal, Nat.mod_lt off hN⟩
          else false
        else false
    have hproj : domSetProjEdge a = tournamentToAssign T := by
      funext e; simp [domSetProjEdge, a, e.isLt]
    have hwit_eval : ∀ (idx : Fin (numKSubsets N k)) (v : Fin N),
        a (domSetWitVar idx v) = (chooseWit idx == some v) := by
      intro idx v
      have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
      have hnot : ¬ (domSetWitVar idx v).val < ramseyNumVars N := by
        dsimp only [domSetWitVar]; omega
      have hoff : (domSetWitVar idx v).val - ramseyNumVars N = idx.val * N + v.val := by
        dsimp only [domSetWitVar]; omega
      have hdiv : (idx.val * N + v.val) / N = idx.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt v.isLt,
          Nat.zero_add]
      have hmod : (idx.val * N + v.val) % N = v.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
      dsimp only [a]
      simp only [hnot, hN, ↓reduceDIte, hoff, hdiv, idx.isLt]
      congr 2; exact Fin.ext hmod
    refine ⟨a, ?_⟩
    rw [fixedTourDomSetCNF, cnf_eval_append, Bool.and_eq_true]
    refine ⟨(CNF.eval_eq_true_iff _ a).mpr fun c hc => ?_,
            (CNF.eval_eq_true_iff _ a).mpr fun c hc => ?_⟩
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
      simp [Clause.eval, Lit.eval, a, e.isLt, tournamentToAssign]
    · rcases (mem_domSetCNF_iff c).mp hc with
        ⟨idx, rfl⟩ | ⟨idx, u, hu, rfl⟩ | ⟨idx, v, u, hne, hu, rfl⟩
      · obtain ⟨v, hv_eq, _, _⟩ := hchoose idx
        refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨domSetWitVar idx v, true⟩, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
        · simp [Lit.eval, hwit_eval, hv_eq]
      · obtain ⟨v, hv_eq, hvnin, _⟩ := hchoose idx
        have hne_uv : v ≠ u := fun h => hvnin (h ▸ hu)
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, hwit_eval,
          hv_eq]
        have hbeq : (some v == some u) = false := by
          cases h : (some v == some u) with
          | false => rfl
          | true => exact absurd (Option.some.inj (eq_of_beq h)) hne_uv
        rw [hbeq]; rfl
      · obtain ⟨w, hw_eq, _, hwbeat⟩ := hchoose idx
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, notBeatsLit_eval,
          hproj, tourEdge_tournamentToAssign hT]
        simp only [Lit.eval, hwit_eval, hw_eq]
        by_cases hvw : w = v
        · subst hvw; simp [hwbeat u hu]
        · have hbeq : (some w == some v) = false := by
            cases h : (some w == some v) with
            | false => rfl
            | true => exact absurd (Option.some.inj (eq_of_beq h)) hvw
          rw [hbeq]; rfl

/-- **Unconditional Unsatisfiability of `fixedTourDomSetCNF T n` (`fixedTourDomSetCNF_unsat`):**
For every `n ≥ 1` and every tournament `T` on `Fin (2 ^ n)`, `fixedTourDomSetCNF T n` is
unsatisfiable. -/
theorem fixedTourDomSetCNF_unsat {n : Nat} (hn : 1 ≤ n)
    {T : Fin (2 ^ n) → Fin (2 ^ n) → Bool} (hT : IsTournament T) :
    (fixedTourDomSetCNF T n).Unsatisfiable := by
  intro a
  cases ha : (fixedTourDomSetCNF T n).eval a with
  | false => rfl
  | true =>
      exfalso
      have hno := (fixedTourDomSetCNF_sat_iff hT n).mp ⟨a, ha⟩
      obtain ⟨D, hnd, hlen, hdom⟩ := tournament_domset_exact_size hn hT
      exact hno D hnd hlen hdom

/-- **Exponential Ramsey CNF (`ramseyExpCNF m`):** the diagonal propositional Ramsey CNF on
`4 ^ m = 2 ^ (2 * m)` vertices asserting that no monochromatic `(m + 1)`-subset exists. -/
abbrev ramseyExpCNF (m : Nat) : CNF (ramseyNumVars (4 ^ m)) :=
  diagRamseyCNF (m + 1) (4 ^ m)

/-- **Unconditional Unsatisfiability of `ramseyExpCNF m` (`ramseyExpCNF_unsat`):**
For every `m : Nat`, `ramseyExpCNF m` is unsatisfiable (choice-free!). -/
theorem ramseyExpCNF_unsat (m : Nat) : (ramseyExpCNF m).Unsatisfiable :=
  diagRamseyCNF_four_pow_unsat (Nat.succ_pos m) (Nat.le_refl (4 ^ m))

end PNP.StructuredPHP
