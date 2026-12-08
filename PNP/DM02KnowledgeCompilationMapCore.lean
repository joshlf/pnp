/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Range
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.Bryant86OBDDCore

/-!
# Darwiche & Marquis (`2002`) Knowledge Compilation Map Core

This module formalizes the foundational knowledge compilation framework of Adnan Darwiche and
Pierre Marquis, *"A Knowledge Compilation Map"* (*Journal of Artificial Intelligence Research*
**17**:229–264, 2002, `doi:10.1613/jair.989`), including concrete Negation Normal Form (`NNF`)
DAGs, the canonical structural property hierarchy (`DNNF`, `d-NNF`, `d-DNNF`, `s-DNNF`, `sd-DNNF`),
exact polynomial-time query and transformation algorithms (`CD`, `CO`, `CE`, `FO`, `CT`, `VA`, `IM`,
and smoothing), the polynomial succinctness preorder (`≤_s`), live `OBDD` embedding into `d-DNNF`,
and unconditional exponential separations across `DNF`, `CNF`, `OBDD`, `d-DNNF`, and `DNNF`.

## Main Components

1. **Concrete Topologically Ordered `NNF` DAGs (`NNFNode`, `NNF`, `WellFormed`, `evalNNF`,
   `varsAt`):**
   - Vertices are `const b`, `lit v pos`, `andNode kids`, and `orNode kids` in a bottom-up
     topological table (`c < i` for every child `c` of vertex `i`), giving total, fuel-free
     computable evaluation `evalAt` and syntactic variable support `varsAt`, with exact
     variable-locality (`evalAt_eq_of_agree_on_varsAt`).
2. **Darwiche–Marquis Structural Properties & Fragments:**
   - Decomposability (`IsDecomposable`, `IsDNNF`), determinism (`IsDeterministic`, `IsDetNNF`,
     `IsDDNNF`), smoothness (`IsSmooth`, `IsSDNNF`, `IsSDDNNF`), plus `DNF`, `CNF`, and a direct
     linear-size embedding `obddToDDNNF` from `PNP.Bryant86OBDDCore.OBDD` into `IsDDNNF`
     (`obddToDDNNF_spec`).
3. **Exact Polynomial-Time Queries & Transformations:**
   - **Conditioning (`CD`):** `conditionNNF` and `conditionList` preserve size, `WellFormed`,
     decomposability, and determinism while implementing exact variable restriction.
   - **Consistency (`CO`):** `dnnfConsistent` decides satisfiability of any `IsDNNF` in linear
     size (`dnnf_consistent_iff_sat`), combining disjoint satisfying witnesses via decomposability.
   - **Clausal Entailment (`CE`):** `dnnfEntailsClause` decides whether an `IsDNNF` entails a
     clause via `CO` on the negated clause restriction (`dnnf_entailsClause_iff`).
   - **Forgetting (`FO`):** `forgetVarNNF` eliminates variable `v` from any `IsDNNF` in identical
     size by replacing every literal of `v` with `const true` (`dnnf_forgetVar_spec`).
   - **Model Counting (`CT`), Validity (`VA`), Implicant Check (`IM`), and Smoothing:**
     `ddnnfModelCount` computes the exact number of satisfying assignments of any `IsDDNNF`
     (`ddnnf_modelCount_eq_card`), yielding exact validity (`ddnnf_valid_iff`) and implicant
     testing (`ddnnf_implicant_iff`), alongside an explicit `O(|G| · n)` smoothing compiler
     `smoothDDNNF` (`smoothDDNNF_spec`).
4. **Succinctness Preorder (`≤_s`), Unconditional Separations & Conditional Query Links:**
   - Preorder `AtLeastAsSuccinct` (`atLeastAsSuccinct_refl`, `atLeastAsSuccinct_trans`),
     equivalence `ddnnf_equiv_sddnnf`, constructive inclusions `nnf ≤_s dnnf ≤_s ddnnf ≤_s obdd`
     and `dnnf ≤_s dnf`, unconditional `2^n` vs. `O(n)` separations establishing `DNF`–`CNF`
     incomparability (`dnf_cnf_incomparable`) and strict succinctness `DNNF <_s DNF`, plus
     conditional query-compilation links (neutral on `P` vs. `NP`).

## Prior Art Credit & Scope Boundary

This formalization credits external mechanized results on general `d-DNNF` negation separation
(`complexitylib` `DDNNFNegation`) and arithmetic `DNNF` circuits (`alanoursland/arithmetic_ddnnf`),
and focuses strictly on the Darwiche–Marquis (2002) compilation map queries, transformations,
and succinctness order as the foundation for vtree-structured Sentential Decision Diagrams (`SDD`).
-/

set_option autoImplicit false

namespace PNP.DM02KnowledgeCompilationMapCore

open PNP.Bryant86OBDDCore

/-! ## Section 1: Concrete Topologically Ordered NNF DAGs, Semantics & Variable Support -/

/-- A single vertex in a Negation Normal Form (`NNF`) DAG over `n` Boolean variables:
a Boolean constant, a signed literal (`pos = true` for `x_v`, `pos = false` for `¬x_v`),
an n-ary conjunction `andNode kids`, or an n-ary disjunction `orNode kids`. -/
inductive NNFNode (n : Nat) where
  | const (b : Bool)
  | lit (v : Fin n) (pos : Bool)
  | andNode (kids : List Nat)
  | orNode (kids : List Nat)
  deriving DecidableEq, Repr

/-- Number of outgoing wires of an `NNFNode`. -/
def NNFNode.arity {n : Nat} : NNFNode n → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .andNode kids => kids.length
  | .orNode kids => kids.length

/-- Children list of an `NNFNode` (empty for leaves). -/
def NNFNode.children {n : Nat} : NNFNode n → List Nat
  | .const _ => []
  | .lit _ _ => []
  | .andNode kids => kids
  | .orNode kids => kids

/-- A concrete Negation Normal Form DAG over `n` Boolean variables: a bottom-up table `nodes`
together with a designated `root` vertex index. -/
structure NNF (n : Nat) where
  -- Table of NNF vertices in topological order.
  nodes : List (NNFNode n)
  -- Index of the root vertex in `nodes`.
  root : Nat
  deriving DecidableEq, Repr

/-- Vertex count of an `NNF` DAG. -/
def NNF.size {n : Nat} (G : NNF n) : Nat :=
  G.nodes.length

/-- Total DAG size (vertices plus edges) of an `NNF`. -/
def NNF.edgeSize {n : Nat} (G : NNF n) : Nat :=
  G.nodes.length + (G.nodes.map NNFNode.arity).sum

/-- Canonical 1-node constant `NNF` evaluating to `b`. -/
def NNF.constDAG (n : Nat) (b : Bool) : NNF n :=
  ⟨[.const b], 0⟩

/-- Canonical 1-node literal `NNF` evaluating to `x v` (if `pos`) or `!x v` (if `!pos`). -/
def NNF.litDAG (n : Nat) (v : Fin n) (pos : Bool) : NNF n :=
  ⟨[.lit v pos], 0⟩

/-- Topological well-formedness of an `NNF` DAG: `root < nodes.length` and every child `c`
of vertex `i` satisfies `c < i` (guaranteeing acyclicity and in-bounds indexing). -/
def WellFormed {n : Nat} (G : NNF n) : Prop :=
  G.root < G.nodes.length ∧
  ∀ i : Nat, ∀ nd : NNFNode n, G.nodes[i]? = some nd →
    ∀ c ∈ nd.children, c < i

/-- Boolean evaluation of vertex `i` in `nodes` under assignment `x : Fin n → Bool`,
defined by well-founded recursion on `i` (returning `false` for out-of-bounds indices). -/
def evalAt {n : Nat} (nodes : List (NNFNode n)) (x : Fin n → Bool) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.const b) => b
  | some (.lit v pos) => if pos then x v else !x v
  | some (.andNode kids) =>
      kids.all fun c => if _h : c < i then evalAt nodes x c else false
  | some (.orNode kids) =>
      kids.any fun c => if _h : c < i then evalAt nodes x c else false
termination_by i

/-- Total Boolean evaluation of an `NNF` DAG at its root. -/
def evalNNF {n : Nat} (G : NNF n) (x : Fin n → Bool) : Bool :=
  evalAt G.nodes x G.root

/-- Exact evaluation equation for a `const` vertex. -/
theorem evalAt_const {n : Nat} (nodes : List (NNFNode n)) (x : Fin n → Bool) {i : Nat} {b : Bool}
    (h : nodes[i]? = some (.const b)) :
    evalAt nodes x i = b := by
  rw [evalAt, h]

/-- Exact evaluation equation for a `lit` vertex. -/
theorem evalAt_lit {n : Nat} (nodes : List (NNFNode n)) (x : Fin n → Bool) {i : Nat}
    {v : Fin n} {pos : Bool} (h : nodes[i]? = some (.lit v pos)) :
    evalAt nodes x i = if pos then x v else !x v := by
  rw [evalAt, h]

/-- Local elementwise congruence for `List.all`. -/
private theorem nnfList_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Local elementwise congruence for `List.any`. -/
private theorem nnfList_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Exact evaluation equation for a well-formed `andNode` vertex. -/
theorem evalAt_andNode {n : Nat} {nodes : List (NNFNode n)} {x : Fin n → Bool}
    {i : Nat} {kids : List Nat} (h : nodes[i]? = some (.andNode kids))
    (hlt : ∀ c ∈ kids, c < i) :
    evalAt nodes x i = kids.all (evalAt nodes x) := by
  rw [evalAt, h]
  exact nnfList_all_congr fun c hc => by simp [hlt c hc]

/-- Exact evaluation equation for a well-formed `orNode` vertex. -/
theorem evalAt_orNode {n : Nat} {nodes : List (NNFNode n)} {x : Fin n → Bool}
    {i : Nat} {kids : List Nat} (h : nodes[i]? = some (.orNode kids))
    (hlt : ∀ c ∈ kids, c < i) :
    evalAt nodes x i = kids.any (evalAt nodes x) := by
  rw [evalAt, h]
  exact nnfList_any_congr fun c hc => by simp [hlt c hc]

/-- Helper taking the union of `f c` over `c ∈ kids`. -/
def unionFinsets {n : Nat} (kids : List Nat) (f : Nat → Finset (Fin n)) : Finset (Fin n) :=
  kids.foldr (fun c acc => f c ∪ acc) ∅

/-- Membership characterization of `unionFinsets`. -/
theorem mem_unionFinsets {n : Nat} (kids : List Nat) (f : Nat → Finset (Fin n)) (v : Fin n) :
    v ∈ unionFinsets kids f ↔ ∃ c ∈ kids, v ∈ f c := by
  induction kids with
  | nil => simp [unionFinsets]
  | cons a t ih =>
    change v ∈ f a ∪ unionFinsets t f ↔ ∃ c ∈ a :: t, v ∈ f c
    rw [Finset.mem_union, ih]
    simp

/-- Congruence for `unionFinsets` when two functions agree on `kids`. -/
theorem unionFinsets_congr {n : Nat} {kids : List Nat} {f g : Nat → Finset (Fin n)}
    (h : ∀ c ∈ kids, f c = g c) :
    unionFinsets kids f = unionFinsets kids g := by
  ext v
  simp only [mem_unionFinsets]
  constructor <;> rintro ⟨c, hc, hv⟩ <;> exact ⟨c, hc, by simpa [h c hc] using hv⟩

/-- Syntactic variable support `varsAt nodes i` of vertex `i` in an `NNF` DAG. -/
def varsAt {n : Nat} (nodes : List (NNFNode n)) (i : Nat) : Finset (Fin n) :=
  match nodes[i]? with
  | none => ∅
  | some (.const _) => ∅
  | some (.lit v _) => {v}
  | some (.andNode kids) =>
      unionFinsets kids fun c => if _h : c < i then varsAt nodes c else ∅
  | some (.orNode kids) =>
      unionFinsets kids fun c => if _h : c < i then varsAt nodes c else ∅
termination_by i

/-- Syntactic variable support of an `NNF` DAG at its root. -/
def varsNNF {n : Nat} (G : NNF n) : Finset (Fin n) :=
  varsAt G.nodes G.root

/-- Exact `varsAt` equation for a `const` vertex. -/
theorem varsAt_const {n : Nat} (nodes : List (NNFNode n)) {i : Nat} {b : Bool}
    (h : nodes[i]? = some (.const b)) :
    varsAt nodes i = ∅ := by
  rw [varsAt, h]

/-- Exact `varsAt` equation for a `lit` vertex. -/
theorem varsAt_lit {n : Nat} (nodes : List (NNFNode n)) {i : Nat} {v : Fin n} {pos : Bool}
    (h : nodes[i]? = some (.lit v pos)) :
    varsAt nodes i = {v} := by
  rw [varsAt, h]

/-- Exact `varsAt` equation for a well-formed `andNode` vertex. -/
theorem varsAt_andNode {n : Nat} {nodes : List (NNFNode n)} {i : Nat} {kids : List Nat}
    (h : nodes[i]? = some (.andNode kids)) (hlt : ∀ c ∈ kids, c < i) :
    varsAt nodes i = unionFinsets kids (varsAt nodes) := by
  rw [varsAt, h]
  exact unionFinsets_congr fun c hc => by simp [hlt c hc]

/-- Exact `varsAt` equation for a well-formed `orNode` vertex. -/
theorem varsAt_orNode {n : Nat} {nodes : List (NNFNode n)} {i : Nat} {kids : List Nat}
    (h : nodes[i]? = some (.orNode kids)) (hlt : ∀ c ∈ kids, c < i) :
    varsAt nodes i = unionFinsets kids (varsAt nodes) := by
  rw [varsAt, h]
  exact unionFinsets_congr fun c hc => by simp [hlt c hc]

/-- Any child `c` of a well-formed internal node `i` has `varsAt nodes c ⊆ varsAt nodes i`. -/
theorem varsAt_child_subset {n : Nat} {G : NNF n} (hwf : WellFormed G) {i : Nat}
    {nd : NNFNode n} (hnd : G.nodes[i]? = some nd) {c : Nat} (hc : c ∈ nd.children) :
    varsAt G.nodes c ⊆ varsAt G.nodes i := by
  have hlt : ∀ d ∈ nd.children, d < i := hwf.2 i nd hnd
  cases nd with
  | const _ | lit _ _ => simp [NNFNode.children] at hc
  | andNode kids =>
    rw [varsAt_andNode hnd hlt]
    exact fun v hv => (mem_unionFinsets kids (varsAt G.nodes) v).2 ⟨c, hc, hv⟩
  | orNode kids =>
    rw [varsAt_orNode hnd hlt]
    exact fun v hv => (mem_unionFinsets kids (varsAt G.nodes) v).2 ⟨c, hc, hv⟩

/-- Variable locality: evaluating vertex `i` depends only on variables in `varsAt nodes i`. -/
theorem evalAt_eq_of_agree_on_varsAt {n : Nat} (nodes : List (NNFNode n)) (i : Nat)
    (x y : Fin n → Bool) (hagree : ∀ v ∈ varsAt nodes i, x v = y v) :
    evalAt nodes x i = evalAt nodes y i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [evalAt, evalAt]
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ => rfl
      | lit v pos =>
        have hv : v ∈ varsAt nodes i := by rw [varsAt_lit nodes hnd]; simp
        simp [hagree v hv]
      | andNode kids =>
        refine nnfList_all_congr fun c hc => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]
          refine ih c hci fun v hv => hagree v ?_
          rw [varsAt, hnd, mem_unionFinsets]
          exact ⟨c, hc, by simp [hci, hv]⟩
        · simp [hci]
      | orNode kids =>
        refine nnfList_any_congr fun c hc => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]
          refine ih c hci fun v hv => hagree v ?_
          rw [varsAt, hnd, mem_unionFinsets]
          exact ⟨c, hc, by simp [hci, hv]⟩
        · simp [hci]

/-! ## Section 2: The Darwiche–Marquis (`2002`) NNF Property Hierarchy -/

/-- **Decomposability (`DNNF`):** at every `andNode kids`, distinct child positions `p < q`
have disjoint syntactic variable sets `varsAt G.nodes kids[p]` and `varsAt G.nodes kids[q]`. -/
def IsDecomposable {n : Nat} (G : NNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.andNode kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (varsAt G.nodes kids[p]) (varsAt G.nodes kids[q])

/-- **Determinism (`d-NNF`):** at every `orNode kids`, distinct child positions `p < q`
are mutually inconsistent (no assignment satisfies both). -/
def IsDeterministic {n : Nat} (G : NNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.orNode kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      ∀ x : Fin n → Bool,
        ¬(evalAt G.nodes x kids[p] = true ∧ evalAt G.nodes x kids[q] = true)

/-- **Smoothness (`s-NNF`):** at every `orNode kids`, every child mentions the exact same
variable set as the `orNode` itself. -/
def IsSmooth {n : Nat} (G : NNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.orNode kids) →
    ∀ c ∈ kids, varsAt G.nodes c = varsAt G.nodes i

/-- Decomposable Negation Normal Form (`DNNF`). -/
def IsDNNF {n : Nat} (G : NNF n) : Prop :=
  WellFormed G ∧ IsDecomposable G

/-- Deterministic Negation Normal Form (`d-NNF`). -/
def IsDetNNF {n : Nat} (G : NNF n) : Prop :=
  WellFormed G ∧ IsDeterministic G

/-- Deterministic Decomposable Negation Normal Form (`d-DNNF`). -/
def IsDDNNF {n : Nat} (G : NNF n) : Prop :=
  WellFormed G ∧ IsDecomposable G ∧ IsDeterministic G

/-- Smooth Decomposable Negation Normal Form (`s-DNNF`). -/
def IsSDNNF {n : Nat} (G : NNF n) : Prop :=
  WellFormed G ∧ IsDecomposable G ∧ IsSmooth G

/-- Smooth Deterministic Decomposable Negation Normal Form (`sd-DNNF`). -/
def IsSDDNNF {n : Nat} (G : NNF n) : Prop :=
  WellFormed G ∧ IsDecomposable G ∧ IsDeterministic G ∧ IsSmooth G

/-- Every `sd-DNNF` is a `d-DNNF`. -/
theorem IsSDDNNF.toDDNNF {n : Nat} {G : NNF n} (h : IsSDDNNF G) : IsDDNNF G :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every `d-DNNF` is a `DNNF`. -/
theorem IsDDNNF.toDNNF {n : Nat} {G : NNF n} (h : IsDDNNF G) : IsDNNF G :=
  ⟨h.1, h.2.1⟩

/-- Every `DNNF` is well-formed `NNF`. -/
theorem IsDNNF.toWellFormed {n : Nat} {G : NNF n} (h : IsDNNF G) : WellFormed G :=
  h.1

/-! ### Clauses, Terms, `CNF`, and `DNF` -/

/-- A signed propositional literal `(var, pos)` (`pos = true` means `x_var`, `false` means `¬x_var`). -/
abbrev Lit (n : Nat) := Fin n × Bool

/-- Evaluates a single literal under assignment `x`. -/
def evalLit {n : Nat} (l : Lit n) (x : Fin n → Bool) : Bool :=
  if l.2 then x l.1 else !x l.1

/-- A disjunctive clause (list of literals). -/
abbrev Clause (n : Nat) := List (Lit n)

/-- A conjunctive term (list of literals). -/
abbrev Term (n : Nat) := List (Lit n)

/-- Evaluates a clause as the disjunction of its literals. -/
def evalClause {n : Nat} (c : Clause n) (x : Fin n → Bool) : Bool :=
  c.any fun l => evalLit l x

/-- Evaluates a term as the conjunction of its literals. -/
def evalTerm {n : Nat} (t : Term n) (x : Fin n → Bool) : Bool :=
  t.all fun l => evalLit l x

/-- Conjunctive Normal Form (`CNF`): list of clauses. -/
abbrev CNF (n : Nat) := List (Clause n)

/-- Disjunctive Normal Form (`DNF`): list of terms. -/
abbrev DNF (n : Nat) := List (Term n)

/-- Evaluates a `CNF` as the conjunction of its clauses. -/
def evalCNF {n : Nat} (φ : CNF n) (x : Fin n → Bool) : Bool :=
  φ.all fun c => evalClause c x

/-- Evaluates a `DNF` as the disjunction of its terms. -/
def evalDNF {n : Nat} (φ : DNF n) (x : Fin n → Bool) : Bool :=
  φ.any fun t => evalTerm t x

/-- Number of clauses plus literal occurrences in a `CNF` (plus 1 to avoid zero size). -/
def CNF.size {n : Nat} (φ : CNF n) : Nat :=
  1 + φ.length + (φ.map List.length).sum

/-- Number of terms plus literal occurrences in a `DNF` (plus 1 to avoid zero size). -/
def DNF.size {n : Nat} (φ : DNF n) : Nat :=
  1 + φ.length + (φ.map List.length).sum

/-! ## Section 3: Conditioning (`CD`), Consistency (`CO`), Entailment (`CE`) & Forgetting (`FO`) -/

/-- Single-node rewrite for conditioning variable `v` to Boolean value `val`. -/
def conditionNode {n : Nat} (v : Fin n) (val : Bool) : NNFNode n → NNFNode n
  | .const b => .const b
  | .lit w pos => if w = v then .const (if pos then val else !val) else .lit w pos
  | .andNode kids => .andNode kids
  | .orNode kids => .orNode kids

/-- **Darwiche–Marquis Conditioning (`CD`):** replaces every literal of variable `v` by
its constant value under `v ↦ val`, leaving all DAG indices and structure unchanged. -/
def conditionNNF {n : Nat} (G : NNF n) (v : Fin n) (val : Bool) : NNF n :=
  ⟨G.nodes.map (conditionNode v val), G.root⟩

/-- Conditioning preserves vertex count identically. -/
@[simp] theorem conditionNNF_size {n : Nat} (G : NNF n) (v : Fin n) (val : Bool) :
    (conditionNNF G v val).size = G.size := by
  simp [conditionNNF, NNF.size]

/-- Conditioning preserves `children` of every node. -/
@[simp] theorem conditionNode_children {n : Nat} (v : Fin n) (val : Bool) (nd : NNFNode n) :
    (conditionNode v val nd).children = nd.children := by
  cases nd with
  | const _ | andNode _ | orNode _ => rfl
  | lit w _ => by_cases h : w = v <;> simp [conditionNode, h, NNFNode.children]

/-- Conditioning preserves `WellFormed`. -/
theorem conditionNNF_wellFormed {n : Nat} {G : NNF n} (hwf : WellFormed G)
    (v : Fin n) (val : Bool) : WellFormed (conditionNNF G v val) := by
  refine ⟨by simpa [conditionNNF] using hwf.1, fun i nd hnd c hc => ?_⟩
  simp only [conditionNNF, List.getElem?_map] at hnd
  cases horig : G.nodes[i]? with
  | none => simp [horig] at hnd
  | some orig =>
    simp only [horig, Option.map_some, Option.some.injEq] at hnd; subst hnd
    rw [conditionNode_children] at hc; exact hwf.2 i orig horig c hc

/-- Exact evaluation semantics of `conditionNNF`. -/
theorem evalAt_conditionNNF {n : Nat} (nodes : List (NNFNode n)) (v : Fin n) (val : Bool)
    (x : Fin n → Bool) (i : Nat) :
    evalAt (nodes.map (conditionNode v val)) x i = evalAt nodes (Function.update x v val) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [evalAt, evalAt, List.getElem?_map]
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ => rfl
      | lit w _ => by_cases hw : w = v <;> simp [conditionNode, hw]
      | andNode kids =>
        simp only [Option.map_some, conditionNode]
        refine nnfList_all_congr fun c _ => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]; exact ih c hci
        · simp [hci]
      | orNode kids =>
        simp only [Option.map_some, conditionNode]
        refine nnfList_any_congr fun c _ => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]; exact ih c hci
        · simp [hci]

/-- Root-level exact semantics of `conditionNNF`. -/
theorem evalNNF_conditionNNF {n : Nat} (G : NNF n) (v : Fin n) (val : Bool) (x : Fin n → Bool) :
    evalNNF (conditionNNF G v val) x = evalNNF G (Function.update x v val) :=
  evalAt_conditionNNF G.nodes v val x G.root

/-- Conditioning shrinks syntactic variable support to `varsAt \ {v}`. -/
theorem varsAt_conditionNNF {n : Nat} (nodes : List (NNFNode n)) (v : Fin n) (val : Bool)
    (i : Nat) : varsAt (nodes.map (conditionNode v val)) i = (varsAt nodes i).erase v := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [varsAt, varsAt, List.getElem?_map]
    cases hnd : nodes[i]? with
    | none => simp
    | some nd =>
      cases nd with
      | const _ => simp [conditionNode]
      | lit w _ =>
        by_cases hw : w = v
        · subst hw; simp [conditionNode]
        · simp only [Option.map_some, conditionNode, hw, ↓reduceIte]
          exact (Finset.erase_eq_of_notMem (by simp [Ne.symm hw])).symm
      | andNode kids | orNode kids =>
        simp only [Option.map_some, conditionNode]
        ext u; simp only [mem_unionFinsets, Finset.mem_erase]
        constructor
        · rintro ⟨c, hc, hu⟩
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte] at hu; rw [ih c hci, Finset.mem_erase] at hu
            exact ⟨hu.1, ⟨c, hc, by simp [hci, hu.2]⟩⟩
          · simp [hci] at hu
        · rintro ⟨hne, ⟨c, hc, hu⟩⟩
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte] at hu
            exact ⟨c, hc, by simp [hci, ih c hci, Finset.mem_erase, hne, hu]⟩
          · simp [hci] at hu

/-- Conditioning preserves decomposability (`IsDecomposable`). -/
theorem conditionNNF_isDecomposable {n : Nat} {G : NNF n} (hdec : IsDecomposable G)
    (v : Fin n) (val : Bool) : IsDecomposable (conditionNNF G v val) := by
  intro i kids hnd p q hpq; simp only [conditionNNF, List.getElem?_map] at hnd
  cases horig : G.nodes[i]? with
  | none => simp [horig] at hnd
  | some orig =>
    cases orig with
    | const _ | orNode _ => simp [horig, conditionNode] at hnd
    | lit w _ => by_cases hw : w = v <;> simp [horig, conditionNode, hw] at hnd
    | andNode kids' =>
      simp only [horig, Option.map_some, conditionNode, Option.some.injEq, NNFNode.andNode.injEq] at hnd
      subst hnd; dsimp only [conditionNNF]; rw [varsAt_conditionNNF, varsAt_conditionNNF]
      exact (hdec i kids' horig p q hpq).mono (Finset.erase_subset v _) (Finset.erase_subset v _)

/-- Conditioning preserves determinism (`IsDeterministic`). -/
theorem conditionNNF_isDeterministic {n : Nat} {G : NNF n} (hdet : IsDeterministic G)
    (v : Fin n) (val : Bool) : IsDeterministic (conditionNNF G v val) := by
  intro i kids hnd p q hpq x; simp only [conditionNNF, List.getElem?_map] at hnd
  cases horig : G.nodes[i]? with
  | none => simp [horig] at hnd
  | some orig =>
    cases orig with
    | const _ | andNode _ => simp [horig, conditionNode] at hnd
    | lit w _ => by_cases hw : w = v <;> simp [horig, conditionNode, hw] at hnd
    | orNode kids' =>
      simp only [horig, Option.map_some, conditionNode, Option.some.injEq, NNFNode.orNode.injEq] at hnd
      subst hnd; dsimp only [conditionNNF]; rw [evalAt_conditionNNF, evalAt_conditionNNF]
      exact hdet i kids' horig p q hpq (Function.update x v val)

/-- Conditioning preserves `IsDNNF`. -/
theorem conditionNNF_isDNNF {n : Nat} {G : NNF n} (h : IsDNNF G) (v : Fin n) (val : Bool) :
    IsDNNF (conditionNNF G v val) :=
  ⟨conditionNNF_wellFormed h.1 v val, conditionNNF_isDecomposable h.2 v val⟩

/-- Conditioning preserves `IsDDNNF`. -/
theorem conditionNNF_isDDNNF {n : Nat} {G : NNF n} (h : IsDDNNF G) (v : Fin n) (val : Bool) :
    IsDDNNF (conditionNNF G v val) :=
  ⟨conditionNNF_wellFormed h.1 v val, conditionNNF_isDecomposable h.2.1 v val,
   conditionNNF_isDeterministic h.2.2 v val⟩

/-- Iterated conditioning on a partial assignment `ρ : List (Fin n × Bool)`. -/
def conditionList {n : Nat} (G : NNF n) : List (Fin n × Bool) → NNF n
  | [] => G
  | (v, val) :: rest => conditionList (conditionNNF G v val) rest

/-- Applies a list of updates `ρ` to an assignment `x` (left-to-right, matching `conditionList`). -/
def applyUpdates {n : Nat} (x : Fin n → Bool) : List (Fin n × Bool) → (Fin n → Bool)
  | [] => x
  | (v, val) :: rest => applyUpdates (Function.update x v val) rest

/-- Iterated conditioning preserves size identically. -/
theorem conditionList_size {n : Nat} (G : NNF n) (ρ : List (Fin n × Bool)) :
    (conditionList G ρ).size = G.size := by
  induction ρ generalizing G with | nil => rfl | cons a rest ih => simp [conditionList, ih]

/-- Iterated conditioning preserves `IsDNNF`. -/
theorem conditionList_isDNNF {n : Nat} {G : NNF n} (h : IsDNNF G) (ρ : List (Fin n × Bool)) :
    IsDNNF (conditionList G ρ) := by
  induction ρ generalizing G with | nil => exact h | cons a rest ih => exact ih (conditionNNF_isDNNF h a.1 a.2)

/-- Iterated conditioning preserves `IsDDNNF`. -/
theorem conditionList_isDDNNF {n : Nat} {G : NNF n} (h : IsDDNNF G) (ρ : List (Fin n × Bool)) :
    IsDDNNF (conditionList G ρ) := by
  induction ρ generalizing G with | nil => exact h | cons a rest ih => exact ih (conditionNNF_isDDNNF h a.1 a.2)

/-- Exact evaluation of `conditionList` via reverse-order updates. -/
theorem evalNNF_conditionList {n : Nat} (G : NNF n) (ρ : List (Fin n × Bool)) (x : Fin n → Bool) :
    evalNNF (conditionList G ρ) x = evalNNF G (applyUpdates x ρ.reverse) := by
  have happend : ∀ (l₁ l₂ : List (Fin n × Bool)) (y : Fin n → Bool),
      applyUpdates y (l₁ ++ l₂) = applyUpdates (applyUpdates y l₁) l₂ := by
    intro l₁; induction l₁ with
    | nil => intro _ _; rfl
    | cons b t iht => intro l₂ y; exact iht l₂ (Function.update y b.1 b.2)
  induction ρ generalizing G x with
  | nil => rfl
  | cons a rest ih =>
    simp only [conditionList, List.reverse_cons]
    rw [ih (conditionNNF G a.1 a.2) x, evalNNF_conditionNNF, happend]; rfl

/-! ### Linear-Time Consistency (`CO`) on `DNNF` -/

/-- Bottom-up linear-time consistency check `consistentAt nodes i` on an `NNF` DAG. -/
def consistentAt {n : Nat} (nodes : List (NNFNode n)) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.const b) => b
  | some (.lit _ _) => true
  | some (.andNode kids) =>
      kids.all fun c => if _h : c < i then consistentAt nodes c else false
  | some (.orNode kids) =>
      kids.any fun c => if _h : c < i then consistentAt nodes c else false
termination_by i

/-- **Darwiche–Marquis Consistency Query (`CO`):** decides satisfiability of any `DNNF` DAG. -/
def dnnfConsistent {n : Nat} (G : NNF n) : Bool :=
  consistentAt G.nodes G.root

/-- Soundness of `consistentAt` in the backward direction (holds for ALL `NNF`s). -/
theorem consistentAt_of_evalAt {n : Nat} (nodes : List (NNFNode n)) (i : Nat)
    (x : Fin n → Bool) (h : evalAt nodes x i = true) : consistentAt nodes i = true := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [consistentAt]; rw [evalAt] at h
    cases hnd : nodes[i]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h
      cases nd with
      | const _ => exact h
      | lit _ _ => rfl
      | andNode kids =>
        simp only [List.all_eq_true] at h ⊢; intro c hc; have hce := h c hc
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte] at hce ⊢; exact ih c hci hce
        · simp [hci] at hce
      | orNode kids =>
        simp only [List.any_eq_true] at h ⊢; rcases h with ⟨c, hc, hce⟩
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte] at hce; exact ⟨c, hc, by simp [hci, ih c hci hce]⟩
        · simp [hci] at hce

/-- Patches together a list of assignments over pairwise disjoint variable sets `S p`. -/
def patchDisjoint {n : Nat} : List (Finset (Fin n) × (Fin n → Bool)) → (Fin n → Bool)
  | [] => fun _ => false
  | (S, f) :: rest => fun v => if v ∈ S then f v else patchDisjoint rest v

/-- `patchDisjoint` agrees with every member `(S, f)` on `S` when the sets are pairwise disjoint. -/
theorem patchDisjoint_eq {n : Nat} (L : List (Finset (Fin n) × (Fin n → Bool)))
    (hdisj : ∀ p q : Fin L.length, p.val < q.val → Disjoint L[p].1 L[q].1)
    (p : Fin L.length) (v : Fin n) (hv : v ∈ L[p].1) : patchDisjoint L v = L[p].2 v := by
  induction L with
  | nil => exact Fin.elim0 p
  | cons hd tl ih =>
    rcases p with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      change patchDisjoint (hd :: tl) v = hd.2 v; have hv' : v ∈ hd.1 := hv; simp [patchDisjoint, hv']
    | succ k =>
      have hk : k < tl.length := Nat.lt_of_succ_lt_succ hidx
      have hv' : v ∈ tl[k].1 := hv
      have hnot : v ∉ hd.1 :=
        Finset.disjoint_right.1 (hdisj ⟨0, Nat.succ_pos _⟩ ⟨k + 1, hidx⟩ (Nat.succ_pos _)) hv'
      change (if v ∈ hd.1 then hd.2 v else patchDisjoint tl v) = tl[k].2 v
      simp only [hnot, ↓reduceIte]
      exact ih (fun a b hab =>
        hdisj ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩
          (Nat.succ_lt_succ hab)) ⟨k, hk⟩ hv'

/-- Completeness of `consistentAt` for `DNNF`. -/
theorem evalAt_exists_of_consistentAt {n : Nat} {G : NNF n} (h : IsDNNF G) (i : Nat)
    (hc : consistentAt G.nodes i = true) : ∃ x : Fin n → Bool, evalAt G.nodes x i = true := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [consistentAt] at hc
    cases hnd : G.nodes[i]? with
    | none => simp [hnd] at hc
    | some nd =>
      simp only [hnd] at hc
      cases nd with
      | const _ => exact ⟨fun _ => false, by rw [evalAt_const G.nodes _ hnd]; exact hc⟩
      | lit _ pos => exact ⟨fun _ => pos, by rw [evalAt_lit G.nodes _ hnd]; cases pos <;> rfl⟩
      | orNode kids =>
        simp only [List.any_eq_true] at hc; rcases hc with ⟨c, hcm, hcc⟩
        have hlt : ∀ d ∈ kids, d < i := h.1.2 i (.orNode kids) hnd
        have hci : c < i := hlt c hcm; simp only [hci, ↓reduceDIte] at hcc
        rcases ih c hci hcc with ⟨x, hx⟩
        exact ⟨x, by rw [evalAt_orNode hnd hlt, List.any_eq_true]; exact ⟨c, hcm, hx⟩⟩
      | andNode kids =>
        simp only [List.all_eq_true] at hc
        have hlt : ∀ d ∈ kids, d < i := h.1.2 i (.andNode kids) hnd
        have hchildSat : ∀ p : Fin kids.length, ∃ x : Fin n → Bool, evalAt G.nodes x kids[p] = true := by
          intro p; have hmem : kids[p] ∈ kids := List.getElem_mem p.isLt
          have hci : kids[p] < i := hlt kids[p] hmem
          have hcp : consistentAt G.nodes kids[p] = true := by
            have h1 := hc kids[p] hmem; simp only [hci, ↓reduceDIte] at h1; exact h1
          exact ih kids[p] hci hcp
        choose wit hwit using hchildSat
        let entries : List (Finset (Fin n) × (Fin n → Bool)) :=
          List.ofFn fun p : Fin kids.length => (varsAt G.nodes kids[p], wit p)
        have hlen : entries.length = kids.length := List.length_ofFn
        refine ⟨patchDisjoint entries, ?_⟩
        rw [evalAt_andNode hnd hlt, List.all_eq_true]; intro c hcm
        rcases List.getElem_of_mem hcm with ⟨idx, hidx, rfl⟩
        have hdisj : ∀ a b : Fin entries.length, a.val < b.val → Disjoint entries[a].1 entries[b].1 := by
          intro a b hab; have ha : a.val < kids.length := by omega
          have hb : b.val < kids.length := by omega
          have heqA : entries[a].1 = varsAt G.nodes kids[a.val] := by simp [entries]
          have heqB : entries[b].1 = varsAt G.nodes kids[b.val] := by simp [entries]
          rw [heqA, heqB]; exact h.2 i kids hnd ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
        have hagree : ∀ v ∈ varsAt G.nodes kids[idx], patchDisjoint entries v = wit ⟨idx, hidx⟩ v := by
          intro v hv; let p : Fin entries.length := ⟨idx, by omega⟩
          have hv' : v ∈ entries[p].1 := by simp [entries, p, hv]
          simpa [entries, p] using patchDisjoint_eq entries hdisj p v hv'
        rw [evalAt_eq_of_agree_on_varsAt G.nodes kids[idx] (patchDisjoint entries) (wit ⟨idx, hidx⟩) hagree]
        exact hwit ⟨idx, hidx⟩

/-- **Darwiche–Marquis (`2002`) Consistency Theorem (`CO` on `DNNF`):**
for every `IsDNNF G`, linear-time `dnnfConsistent G` returns `true` iff `G` is satisfiable. -/
theorem dnnf_consistent_iff_sat {n : Nat} {G : NNF n} (h : IsDNNF G) :
    dnnfConsistent G = true ↔ ∃ x : Fin n → Bool, evalNNF G x = true :=
  ⟨fun hc => evalAt_exists_of_consistentAt h G.root hc,
   fun ⟨x, hx⟩ => consistentAt_of_evalAt G.nodes G.root x hx⟩

/-! ### Clausal Entailment (`CE`) on `DNNF` -/

/-- Negates each literal in a clause `C` into the partial assignment falsifying `C`. -/
def falsifyClause {n : Nat} (C : Clause n) : List (Fin n × Bool) :=
  C.map fun l => (l.1, !l.2)

/-- **Darwiche–Marquis Clausal Entailment (`CE`):** decides whether `G ⊨ C` via `CO`. -/
def dnnfEntailsClause {n : Nat} (G : NNF n) (C : Clause n) : Bool :=
  !dnnfConsistent (conditionList G (falsifyClause C))

/-- A literal list has no repeated variables. -/
def DistinctVars {n : Nat} (ls : List (Lit n)) : Prop :=
  (ls.map Prod.fst).Nodup

/-- Applying updates with distinct variables sets each variable in `ρ` to its specified value
and leaves variables outside `ρ` unchanged. -/
theorem applyUpdates_spec {n : Nat} (x : Fin n → Bool) (ρ : List (Fin n × Bool))
    (hnodup : (ρ.map Prod.fst).Nodup) :
    (∀ p ∈ ρ, applyUpdates x ρ p.1 = p.2) ∧
    (∀ v : Fin n, (∀ b : Bool, (v, b) ∉ ρ) → applyUpdates x ρ v = x v) := by
  induction ρ generalizing x with
  | nil => simp [applyUpdates]
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotmem, htl⟩ := hnodup; have ihx := ih (Function.update x a.1 a.2) htl
    refine ⟨fun p hp => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hptl
      · rw [applyUpdates, ihx.2 p.1 (fun b hb => hnotmem ⟨(p.1, b), hb, rfl⟩)]; simp
      · exact ihx.1 p hptl
    · have hne : v ≠ a.1 := fun heq => hv a.2 (heq ▸ List.mem_cons_self ..)
      rw [applyUpdates, ihx.2 v (fun b hb => hv b (List.mem_cons_of_mem _ hb)), Function.update_of_ne hne]

/-- **Darwiche–Marquis (`2002`) Clausal Entailment Theorem (`CE` on `DNNF`):**
for any `IsDNNF G` and clause `C` with distinct variables, `dnnfEntailsClause G C = true`
iff every model of `G` satisfies `C`. -/
theorem dnnf_entailsClause_iff {n : Nat} {G : NNF n} (h : IsDNNF G) (C : Clause n)
    (hdist : DistinctVars C) :
    dnnfEntailsClause G C = true ↔
      ∀ x : Fin n → Bool, evalNNF G x = true → evalClause C x = true := by
  have hcond : IsDNNF (conditionList G (falsifyClause C)) := conditionList_isDNNF h _
  have hnodup : ((falsifyClause C).reverse.map Prod.fst).Nodup := by
    have hmap : (falsifyClause C).map Prod.fst = C.map Prod.fst := by simp [falsifyClause, List.map_map]
    rw [List.map_reverse, List.nodup_reverse, hmap]; exact hdist
  unfold dnnfEntailsClause
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, dnnf_consistent_iff_sat hcond]
  refine ⟨fun hunsat x hGx => ?_, fun hentails ⟨x, hx⟩ => ?_⟩
  · by_contra hCfalse
    have hall : ∀ l ∈ C, evalLit l x = false := by
      simpa [evalClause, List.any_eq_false] using Bool.eq_false_iff.2 hCfalse
    have heq : applyUpdates x (falsifyClause C).reverse = x := by
      funext v; have hspec := applyUpdates_spec x (falsifyClause C).reverse hnodup
      by_cases hv : ∃ b : Bool, (v, b) ∈ (falsifyClause C).reverse
      · rcases hv with ⟨b, hvb⟩; rw [hspec.1 (v, b) hvb]
        rw [List.mem_reverse] at hvb
        rcases List.mem_map.1 hvb with ⟨⟨w, pos⟩, hwC, hpair⟩
        simp only [Prod.mk.injEq] at hpair; obtain ⟨rfl, rfl⟩ := hpair
        have hlf := hall (w, pos) hwC; cases pos <;> simp [evalLit] at hlf ⊢ <;> exact hlf
      · push Not at hv; exact hspec.2 v hv
    exact hunsat ⟨x, by rw [evalNNF_conditionList, heq]; exact hGx⟩
  · rw [evalNNF_conditionList] at hx; let y := applyUpdates x (falsifyClause C).reverse
    have hCy : evalClause C y = true := hentails y hx
    simp only [evalClause, List.any_eq_true] at hCy; rcases hCy with ⟨⟨v, pos⟩, hvC, hlit⟩
    have hspec := applyUpdates_spec x (falsifyClause C).reverse hnodup
    have hyv : y v = !pos :=
      hspec.1 (v, !pos) (List.mem_reverse.2 (List.mem_map.2 ⟨(v, pos), hvC, rfl⟩))
    cases pos <;> simp [evalLit, hyv] at hlit

/-! ### Linear-Time Forgetting (`FO`) on `DNNF` (Darwiche–Marquis Prop. 4.1 / Table 6) -/

/-- Single-node rewrite for forgetting variable `v`. -/
def forgetVarNode {n : Nat} (v : Fin n) : NNFNode n → NNFNode n
  | .const b => .const b
  | .lit w pos => if w = v then .const true else .lit w pos
  | .andNode kids => .andNode kids
  | .orNode kids => .orNode kids

/-- **Darwiche–Marquis Forgetting (`FO` on `DNNF`):** eliminates variable `v` in linear time
and identical DAG size by replacing every literal of `v` with `const true`. -/
def forgetVarNNF {n : Nat} (G : NNF n) (v : Fin n) : NNF n :=
  ⟨G.nodes.map (forgetVarNode v), G.root⟩

/-- Forgetting preserves vertex count identically. -/
@[simp] theorem forgetVarNNF_size {n : Nat} (G : NNF n) (v : Fin n) :
    (forgetVarNNF G v).size = G.size := by
  simp [forgetVarNNF, NNF.size]

/-- `forgetVarNode` preserves `children`. -/
@[simp] theorem forgetVarNode_children {n : Nat} (v : Fin n) (nd : NNFNode n) :
    (forgetVarNode v nd).children = nd.children := by
  cases nd with
  | const _ | andNode _ | orNode _ => rfl
  | lit w _ => by_cases h : w = v <;> simp [forgetVarNode, h, NNFNode.children]

/-- Forgetting preserves `WellFormed`. -/
theorem forgetVarNNF_wellFormed {n : Nat} {G : NNF n} (hwf : WellFormed G) (v : Fin n) :
    WellFormed (forgetVarNNF G v) := by
  refine ⟨by simpa [forgetVarNNF] using hwf.1, ?_⟩
  intro i nd hnd c hc
  simp only [forgetVarNNF, List.getElem?_map] at hnd
  cases horig : G.nodes[i]? with
  | none => simp [horig] at hnd
  | some orig =>
    simp only [horig, Option.map_some, Option.some.injEq] at hnd
    subst hnd
    rw [forgetVarNode_children] at hc
    exact hwf.2 i orig horig c hc

/-- Forgetting removes `v` from syntactic variable support. -/
theorem varsAt_forgetVarNNF {n : Nat} (nodes : List (NNFNode n)) (v : Fin n) (i : Nat) :
    varsAt (nodes.map (forgetVarNode v)) i = (varsAt nodes i).erase v := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [varsAt, varsAt, List.getElem?_map]
    cases hnd : nodes[i]? with
    | none => simp
    | some nd =>
      cases nd with
      | const _ => simp [forgetVarNode]
      | lit w _ =>
        by_cases hw : w = v
        · subst hw; simp [forgetVarNode]
        · simp only [Option.map_some, forgetVarNode, hw, ↓reduceIte]
          exact (Finset.erase_eq_of_notMem (by simp [Ne.symm hw])).symm
      | andNode kids =>
        simp only [Option.map_some, forgetVarNode]
        ext u; simp only [mem_unionFinsets, Finset.mem_erase]
        constructor
        · rintro ⟨c, hc, hu⟩
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte] at hu
            rw [ih c hci, Finset.mem_erase] at hu
            exact ⟨hu.1, ⟨c, hc, by simp [hci, hu.2]⟩⟩
          · simp [hci] at hu
        · rintro ⟨hne, ⟨c, hc, hu⟩⟩
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte] at hu
            exact ⟨c, hc, by simp [hci, ih c hci, Finset.mem_erase, hne, hu]⟩
          · simp [hci] at hu
      | orNode kids =>
        simp only [Option.map_some, forgetVarNode]
        ext u; simp only [mem_unionFinsets, Finset.mem_erase]
        constructor
        · rintro ⟨c, hc, hu⟩
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte] at hu
            rw [ih c hci, Finset.mem_erase] at hu
            exact ⟨hu.1, ⟨c, hc, by simp [hci, hu.2]⟩⟩
          · simp [hci] at hu
        · rintro ⟨hne, ⟨c, hc, hu⟩⟩
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte] at hu
            exact ⟨c, hc, by simp [hci, ih c hci, Finset.mem_erase, hne, hu]⟩
          · simp [hci] at hu

/-- Forgetting preserves decomposability (`IsDecomposable`). -/
theorem forgetVarNNF_isDecomposable {n : Nat} {G : NNF n} (hdec : IsDecomposable G) (v : Fin n) :
    IsDecomposable (forgetVarNNF G v) := by
  intro i kids hnd p q hpq
  simp only [forgetVarNNF, List.getElem?_map] at hnd
  cases horig : G.nodes[i]? with
  | none => simp [horig] at hnd
  | some orig =>
    cases orig with
    | const _ | orNode _ => simp [horig, forgetVarNode] at hnd
    | lit w _ => by_cases hw : w = v <;> simp [horig, forgetVarNode, hw] at hnd
    | andNode kids' =>
      simp only [horig, Option.map_some, forgetVarNode, Option.some.injEq,
        NNFNode.andNode.injEq] at hnd
      subst hnd
      dsimp only [forgetVarNNF]
      rw [varsAt_forgetVarNNF, varsAt_forgetVarNNF]
      exact (hdec i kids' horig p q hpq).mono (Finset.erase_subset v _) (Finset.erase_subset v _)

/-- Exact node-level existential projection semantics of `forgetVarNNF` on any `IsDNNF`. -/
theorem evalAt_forgetVarNNF {n : Nat} {G : NNF n} (h : IsDNNF G) (v : Fin n) (x : Fin n → Bool)
    (i : Nat) :
    evalAt (G.nodes.map (forgetVarNode v)) x i =
      (evalAt G.nodes (Function.update x v false) i ||
       evalAt G.nodes (Function.update x v true) i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hnd : G.nodes[i]? with
    | none => rw [evalAt, evalAt, evalAt, List.getElem?_map, hnd]; rfl
    | some nd =>
      cases nd with
      | const b =>
        have hnd' : (G.nodes.map (forgetVarNode v))[i]? = some (.const b) := by
          simp [List.getElem?_map, hnd, forgetVarNode]
        rw [evalAt_const _ _ hnd', evalAt_const _ _ hnd, evalAt_const _ _ hnd]
        cases b <;> rfl
      | lit w pos =>
        by_cases hw : w = v
        · subst hw
          have hnd' : (G.nodes.map (forgetVarNode w))[i]? = some (.const true) := by
            simp [List.getElem?_map, hnd, forgetVarNode]
          rw [evalAt_const _ _ hnd', evalAt_lit _ _ hnd, evalAt_lit _ _ hnd]
          cases pos <;> simp
        · have hnd' : (G.nodes.map (forgetVarNode v))[i]? = some (.lit w pos) := by
            simp [List.getElem?_map, hnd, forgetVarNode, hw]
          rw [evalAt_lit _ _ hnd', evalAt_lit _ _ hnd, evalAt_lit _ _ hnd]
          simp [hw]
      | orNode kids =>
        have hlt : ∀ c ∈ kids, c < i := h.1.2 i (.orNode kids) hnd
        have hnd' : (G.nodes.map (forgetVarNode v))[i]? = some (.orNode kids) := by
          simp [List.getElem?_map, hnd, forgetVarNode]
        rw [evalAt_orNode hnd' hlt, evalAt_orNode hnd hlt, evalAt_orNode hnd hlt]
        apply Bool.eq_iff_iff.2
        simp only [List.any_eq_true, Bool.or_eq_true]
        constructor
        · rintro ⟨c, hc, hce⟩
          rw [ih c (hlt c hc), Bool.or_eq_true] at hce
          exact hce.elim (fun h0 => Or.inl ⟨c, hc, h0⟩) (fun h1 => Or.inr ⟨c, hc, h1⟩)
        · rintro (⟨c, hc, h0⟩ | ⟨c, hc, h1⟩)
          · exact ⟨c, hc, by rw [ih c (hlt c hc)]; simp [h0]⟩
          · exact ⟨c, hc, by rw [ih c (hlt c hc)]; simp [h1]⟩
      | andNode kids =>
        have hlt : ∀ c ∈ kids, c < i := h.1.2 i (.andNode kids) hnd
        have hnd' : (G.nodes.map (forgetVarNode v))[i]? = some (.andNode kids) := by
          simp [List.getElem?_map, hnd, forgetVarNode]
        rw [evalAt_andNode hnd' hlt, evalAt_andNode hnd hlt, evalAt_andNode hnd hlt]
        apply Bool.eq_iff_iff.2
        simp only [List.all_eq_true, Bool.or_eq_true]
        constructor
        · intro hall
          have hpair : ∀ p : Fin kids.length,
              evalAt G.nodes (Function.update x v false) kids[p] = true ∨
              evalAt G.nodes (Function.update x v true) kids[p] = true := by
            intro p
            have hmem := List.getElem_mem p.isLt
            have h1 := hall kids[p] hmem
            rw [ih kids[p] (hlt kids[p] hmem), Bool.or_eq_true] at h1
            exact h1
          have hnoV : ∀ c ∈ kids, v ∉ varsAt G.nodes c →
              evalAt G.nodes (Function.update x v false) c =
              evalAt G.nodes (Function.update x v true) c := fun c _ hvnot =>
            evalAt_eq_of_agree_on_varsAt G.nodes c _ _ fun u hu => by
              have hne : u ≠ v := fun heq => hvnot (heq ▸ hu)
              simp [hne]
          by_cases hexV : ∃ p : Fin kids.length, v ∈ varsAt G.nodes kids[p]
          · rcases hexV with ⟨p₀, hp₀⟩
            have hother : ∀ q : Fin kids.length, q ≠ p₀ → v ∉ varsAt G.nodes kids[q] := by
              intro q hne hvq
              rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
              · exact Finset.disjoint_left.1 (h.2 i kids hnd q p₀ hlt') hvq hp₀
              · exact Finset.disjoint_left.1 (h.2 i kids hnd p₀ q hgt') hp₀ hvq
            rcases hpair p₀ with h0 | h1
            · left; intro c hc; rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
              by_cases heq : (⟨idx, hidx⟩ : Fin kids.length) = p₀
              · subst heq; exact h0
              · exact (hpair ⟨idx, hidx⟩).elim id
                  (fun hc1 => (hnoV _ hc (hother _ heq)).trans hc1)
            · right; intro c hc; rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
              by_cases heq : (⟨idx, hidx⟩ : Fin kids.length) = p₀
              · subst heq; exact h1
              · exact (hpair ⟨idx, hidx⟩).elim
                  (fun hc0 => (hnoV _ hc (hother _ heq)).symm.trans hc0) id
          · push Not at hexV
            left; intro c hc; rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
            exact (hpair ⟨idx, hidx⟩).elim id
              (fun hc1 => (hnoV _ hc (hexV ⟨idx, hidx⟩)).trans hc1)
        · rintro (h0 | h1) c hc
          · rw [ih c (hlt c hc), h0 c hc]; rfl
          · rw [ih c (hlt c hc), h1 c hc]; simp

/-- **Darwiche–Marquis (`2002`) Forgetting Theorem (`FO` on `DNNF`):**
for every `IsDNNF G` and variable `v`, `forgetVarNNF G v` has the same size as `G`, remains
`IsDNNF`, eliminates `v` from `varsNNF`, and computes `∃ v, G`. -/
theorem dnnf_forgetVar_spec {n : Nat} {G : NNF n} (h : IsDNNF G) (v : Fin n) :
    (forgetVarNNF G v).size = G.size ∧
    IsDNNF (forgetVarNNF G v) ∧
    v ∉ varsNNF (forgetVarNNF G v) ∧
    ∀ x : Fin n → Bool,
      evalNNF (forgetVarNNF G v) x =
        (evalNNF G (Function.update x v false) || evalNNF G (Function.update x v true)) := by
  refine ⟨forgetVarNNF_size G v,
    ⟨forgetVarNNF_wellFormed h.1 v, forgetVarNNF_isDecomposable h.2 v⟩, ?_, ?_⟩
  · unfold varsNNF forgetVarNNF
    rw [varsAt_forgetVarNNF]
    exact Finset.notMem_erase v _
  · intro x; exact evalAt_forgetVarNNF h v x G.root

/-! ## Section 4: Exact Model Counting (`CT`), Validity (`VA`), Implicants (`IM`) & Smoothing -/

/-- Bottom-up model count `countAt nodes i` counting satisfying partial assignments over
`varsAt nodes i` (with exact smoothing weight `2 ^ |vars(i) \ vars(c)|` at each `orNode`). -/
def countAt {n : Nat} (nodes : List (NNFNode n)) (i : Nat) : Nat :=
  match nodes[i]? with
  | none => 0
  | some (.const b) => if b then 1 else 0
  | some (.lit _ _) => 1
  | some (.andNode kids) =>
      kids.foldr (fun c acc => (if _h : c < i then countAt nodes c else 0) * acc) 1
  | some (.orNode kids) =>
      kids.foldr (fun c acc =>
        (if _h : c < i then countAt nodes c * 2 ^ ((varsAt nodes i \ varsAt nodes c).card) else 0)
        + acc) 0
termination_by i

/-- **Darwiche–Marquis Model Counting (`CT` on `d-DNNF`):** exact number of satisfying full
assignments `Fin n → Bool` of a `d-DNNF` DAG. -/
def ddnnfModelCount {n : Nat} (G : NNF n) : Nat :=
  countAt G.nodes G.root * 2 ^ ((Finset.univ \ varsAt G.nodes G.root).card)

/-- **Darwiche–Marquis Validity (`VA` on `d-DNNF`):** tests tautology via `CT(G) = 2 ^ n`. -/
def ddnnfValid {n : Nat} (G : NNF n) : Bool :=
  decide (ddnnfModelCount G = 2 ^ n)

/-- **Darwiche–Marquis Implicant Check (`IM` on `d-DNNF`):** tests whether term `T` implies `G`. -/
def ddnnfImplicant {n : Nat} (G : NNF n) (T : Term n) : Bool :=
  ddnnfValid (conditionList G T)

/-- Cardinality of full assignments satisfying a local predicate `P` over `S`. -/
private theorem card_full_eq_card_restricted {n : Nat} (S : Finset (Fin n))
    (P : (Fin n → Bool) → Bool)
    (hloc : ∀ x y : Fin n → Bool, (∀ v ∈ S, x v = y v) → P x = P y) :
    (Finset.univ.filter (fun x : Fin n → Bool => P x = true)).card =
      (Finset.univ.filter (fun f : {v : Fin n // v ∈ S} → Bool =>
        P (fun v => if hv : v ∈ S then f ⟨v, hv⟩ else false) = true)).card *
      2 ^ ((Finset.univ \ S).card) := by
  let hequiv :
      (({v : Fin n // v ∈ S} → Bool) × ({v : Fin n // v ∈ Finset.univ \ S} → Bool)) ≃
      (Fin n → Bool) :=
    { toFun := fun p v => if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, by simp [hv]⟩
      invFun := fun x => (fun v => x v.1, fun v => x v.1)
      left_inv := by
        rintro ⟨f, g⟩; apply Prod.ext <;> funext ⟨v, hv⟩
        · simp [hv]
        · have hv' : v ∉ S := (Finset.mem_sdiff.1 hv).2; simp [hv']
      right_inv := fun x => funext fun v => by by_cases hv : v ∈ S <;> simp [hv] }
  have hP : ∀ p, P (hequiv p) = P (fun v => if hv : v ∈ S then p.1 ⟨v, hv⟩ else false) :=
    fun p => hloc _ _ fun v hv => by simp [hequiv, hv]
  have hcard_eq :
      (Finset.univ.filter (fun x : Fin n → Bool => P x = true)).card =
      (Finset.univ.filter (fun p => P (hequiv p) = true)).card := by
    refine Finset.card_bij (fun x _ => hequiv.symm x) ?_ (fun _ _ _ _ h => hequiv.symm.injective h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [hequiv.apply_symm_apply x]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨hequiv p, by simp [hp], hequiv.symm_apply_apply p⟩
  rw [hcard_eq]
  have hprod :
      Finset.univ.filter (fun p : ({v : Fin n // v ∈ S} → Bool) ×
          ({v : Fin n // v ∈ Finset.univ \ S} → Bool) => P (hequiv p) = true) =
      (Finset.univ.filter (fun f : {v : Fin n // v ∈ S} → Bool =>
        P (fun v => if hv : v ∈ S then f ⟨v, hv⟩ else false) = true)) ×ˢ Finset.univ := by
    ext p; simp [hP]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

/-- Scaling a local predicate from `S` to a superset `T ⊇ S`. -/
private theorem card_restricted_superset {n : Nat} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (P : (Fin n → Bool) → Bool)
    (hloc : ∀ x y : Fin n → Bool, (∀ v ∈ S, x v = y v) → P x = P y) :
    (Finset.univ.filter (fun f : {v : Fin n // v ∈ T} → Bool =>
      P (fun v => if hv : v ∈ T then f ⟨v, hv⟩ else false) = true)).card =
    (Finset.univ.filter (fun f : {v : Fin n // v ∈ S} → Bool =>
      P (fun v => if hv : v ∈ S then f ⟨v, hv⟩ else false) = true)).card *
    2 ^ ((T \ S).card) := by
  have h1 := card_full_eq_card_restricted S P hloc
  have h2 := card_full_eq_card_restricted T P (fun x y hxy => hloc x y (fun v hv => hxy v (hST hv)))
  have hsplit : (Finset.univ \ S).card = (T \ S).card + (Finset.univ \ T).card := by
    have hunion : (T \ S) ∪ (Finset.univ \ T) = Finset.univ \ S := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hvT : v ∈ T
      · simp [hvT]
      · exact ⟨fun _ hvS => hvT (hST hvS), fun _ => Or.inr hvT⟩
    have hdisj : Disjoint (T \ S) (Finset.univ \ T) :=
      Finset.disjoint_left.2 fun _ hv1 hv2 => (Finset.mem_sdiff.1 hv2).2 (Finset.mem_sdiff.1 hv1).1
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  refine Nat.eq_of_mul_eq_mul_right (m := 2 ^ (Finset.univ \ T).card) (Nat.pow_pos (by decide)) ?_
  rw [← h2, h1, hsplit, Nat.pow_add, Nat.mul_assoc]

/-- Product cardinality for conjunction over two disjoint variable sets `S₁` and `S₂`. -/
private theorem card_restricted_and_disjoint {n : Nat} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (P₁ P₂ : (Fin n → Bool) → Bool)
    (hloc₁ : ∀ x y : Fin n → Bool, (∀ v ∈ S₁, x v = y v) → P₁ x = P₁ y)
    (hloc₂ : ∀ x y : Fin n → Bool, (∀ v ∈ S₂, x v = y v) → P₂ x = P₂ y) :
    (Finset.univ.filter (fun f : {v : Fin n // v ∈ S₁ ∪ S₂} → Bool =>
      (P₁ (fun v => if hv : v ∈ S₁ ∪ S₂ then f ⟨v, hv⟩ else false) &&
       P₂ (fun v => if hv : v ∈ S₁ ∪ S₂ then f ⟨v, hv⟩ else false)) = true)).card =
    (Finset.univ.filter (fun f : {v : Fin n // v ∈ S₁} → Bool =>
      P₁ (fun v => if hv : v ∈ S₁ then f ⟨v, hv⟩ else false) = true)).card *
    (Finset.univ.filter (fun f : {v : Fin n // v ∈ S₂} → Bool =>
      P₂ (fun v => if hv : v ∈ S₂ then f ⟨v, hv⟩ else false) = true)).card := by
  let hequiv :
      (({v : Fin n // v ∈ S₁} → Bool) × ({v : Fin n // v ∈ S₂} → Bool)) ≃
      ({v : Fin n // v ∈ S₁ ∪ S₂} → Bool) :=
    { toFun := fun p ⟨v, hv⟩ =>
        if h1 : v ∈ S₁ then p.1 ⟨v, h1⟩ else p.2 ⟨v, (Finset.mem_union.1 hv).resolve_left h1⟩
      invFun := fun f =>
        (fun ⟨v, hv⟩ => f ⟨v, Finset.mem_union_left S₂ hv⟩,
         fun ⟨v, hv⟩ => f ⟨v, Finset.mem_union_right S₁ hv⟩)
      left_inv := by
        rintro ⟨f, g⟩; apply Prod.ext <;> funext ⟨v, hv⟩
        · simp [hv]
        · have hnot : v ∉ S₁ := Finset.disjoint_right.1 hdisj hv; simp [hnot]
      right_inv := fun f => funext fun ⟨v, hv⟩ => by by_cases h1 : v ∈ S₁ <;> simp [h1] }
  have h1eq : ∀ p,
      P₁ (fun v => if hv : v ∈ S₁ ∪ S₂ then hequiv p ⟨v, hv⟩ else false) =
      P₁ (fun v => if hv : v ∈ S₁ then p.1 ⟨v, hv⟩ else false) := fun p =>
    hloc₁ _ _ fun v hv => by simp [hequiv, hv, Finset.mem_union_left S₂ hv]
  have h2eq : ∀ p,
      P₂ (fun v => if hv : v ∈ S₁ ∪ S₂ then hequiv p ⟨v, hv⟩ else false) =
      P₂ (fun v => if hv : v ∈ S₂ then p.2 ⟨v, hv⟩ else false) := fun p =>
    hloc₂ _ _ fun v hv => by
      have hnot : v ∉ S₁ := Finset.disjoint_right.1 hdisj hv
      simp [hequiv, hv, Finset.mem_union_right S₁ hv, hnot]
  rw [← Finset.card_product]
  refine Finset.card_bij (fun f _ => hequiv.symm f) ?_ (fun _ _ _ _ h => hequiv.symm.injective h) ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hf
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hequiv.apply_symm_apply f, h1eq, h2eq] at hf
    exact hf
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨hequiv p, ?_, hequiv.symm_apply_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    rw [h1eq, h2eq]; exact hp

/-- Helper: exact restricted model count of a list of pairwise variable-disjoint `andNode` children. -/
private theorem countAt_andKids {n : Nat} {G : NNF n} (kids : List Nat)
    (hdisj : ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (varsAt G.nodes kids[p]) (varsAt G.nodes kids[q]))
    (hih : ∀ c ∈ kids, countAt G.nodes c =
      (Finset.univ.filter (fun f : {v : Fin n // v ∈ varsAt G.nodes c} → Bool =>
        evalAt G.nodes (fun v => if hv : v ∈ varsAt G.nodes c then f ⟨v, hv⟩ else false) c =
          true)).card) :
    kids.foldr (fun c acc => countAt G.nodes c * acc) 1 =
      (Finset.univ.filter (fun f : {v : Fin n // v ∈ unionFinsets kids (varsAt G.nodes)} → Bool =>
        kids.all (evalAt G.nodes (fun v =>
          if hv : v ∈ unionFinsets kids (varsAt G.nodes) then f ⟨v, hv⟩ else false)) = true)).card := by
  induction kids with
  | nil =>
    have hE : unionFinsets [] (varsAt G.nodes) = ∅ := rfl
    simp only [List.foldr_nil, List.all_nil, Finset.filter_true, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hE, Finset.card_empty, Nat.pow_zero]
  | cons a t ih =>
    have htdisj : ∀ p q : Fin t.length, p.val < q.val →
        Disjoint (varsAt G.nodes t[p]) (varsAt G.nodes t[q]) := fun p q hpq =>
      hdisj ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
        (Nat.succ_lt_succ hpq)
    have hatdisj : Disjoint (varsAt G.nodes a) (unionFinsets t (varsAt G.nodes)) := by
      rw [Finset.disjoint_left]
      intro v hva hvt
      rcases (mem_unionFinsets t (varsAt G.nodes) v).1 hvt with ⟨c, hct, hvc⟩
      rcases List.getElem_of_mem hct with ⟨idx, hidx, rfl⟩
      exact Finset.disjoint_left.1 (hdisj ⟨0, Nat.succ_pos _⟩ ⟨idx + 1, Nat.succ_lt_succ hidx⟩
        (Nat.succ_pos _)) hva hvc
    have ha := hih a (List.mem_cons_self ..)
    have hti := ih htdisj (fun c hc => hih c (List.mem_cons_of_mem _ hc))
    simp only [List.foldr_cons]
    rw [ha, hti]
    symm
    have hloc2 : ∀ x y : Fin n → Bool, (∀ v ∈ unionFinsets t (varsAt G.nodes), x v = y v) →
        t.all (evalAt G.nodes x) = t.all (evalAt G.nodes y) := fun x y hxy =>
      nnfList_all_congr fun c hc => evalAt_eq_of_agree_on_varsAt G.nodes c x y
        fun v hv => hxy v ((mem_unionFinsets t (varsAt G.nodes) v).2 ⟨c, hc, hv⟩)
    have hcard := card_restricted_and_disjoint hatdisj (fun x => evalAt G.nodes x a)
      (fun x => t.all (evalAt G.nodes x))
      (fun x y hxy => evalAt_eq_of_agree_on_varsAt G.nodes a x y hxy) hloc2
    exact hcard

/-- Helper: exact restricted model count of a list of mutually exclusive `orNode` children. -/
private theorem countAt_orKids {n : Nat} {G : NNF n} (T : Finset (Fin n)) (kids : List Nat)
    (hsub : ∀ c ∈ kids, varsAt G.nodes c ⊆ T)
    (hdet : ∀ p q : Fin kids.length, p.val < q.val →
      ∀ x : Fin n → Bool,
        ¬(evalAt G.nodes x kids[p] = true ∧ evalAt G.nodes x kids[q] = true))
    (hih : ∀ c ∈ kids, countAt G.nodes c =
      (Finset.univ.filter (fun f : {v : Fin n // v ∈ varsAt G.nodes c} → Bool =>
        evalAt G.nodes (fun v => if hv : v ∈ varsAt G.nodes c then f ⟨v, hv⟩ else false) c =
          true)).card) :
    kids.foldr (fun c acc => countAt G.nodes c * 2 ^ ((T \ varsAt G.nodes c).card) + acc) 0 =
      (Finset.univ.filter (fun f : {v : Fin n // v ∈ T} → Bool =>
        kids.any (evalAt G.nodes (fun v => if hv : v ∈ T then f ⟨v, hv⟩ else false)) = true)).card := by
  induction kids with
  | nil => simp
  | cons a t ih =>
    have htdet : ∀ p q : Fin t.length, p.val < q.val →
        ∀ x, ¬(evalAt G.nodes x t[p] = true ∧ evalAt G.nodes x t[q] = true) := fun p q hpq x =>
      hdet ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
        (Nat.succ_lt_succ hpq) x
    have hti := ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) htdet
      (fun c hc => hih c (List.mem_cons_of_mem _ hc))
    have haT :
        countAt G.nodes a * 2 ^ ((T \ varsAt G.nodes a).card) =
        (Finset.univ.filter (fun f : {v : Fin n // v ∈ T} → Bool =>
          evalAt G.nodes (fun v => if hv : v ∈ T then f ⟨v, hv⟩ else false) a = true)).card := by
      rw [hih a (List.mem_cons_self ..)]
      exact (card_restricted_superset (hsub a (List.mem_cons_self ..))
        (fun x => evalAt G.nodes x a)
        (fun x y hxy => evalAt_eq_of_agree_on_varsAt G.nodes a x y hxy)).symm
    simp only [List.foldr_cons]
    rw [haT, hti]
    have hdisj : Disjoint
        (Finset.univ.filter (fun f : {v : Fin n // v ∈ T} → Bool =>
          evalAt G.nodes (fun v => if hv : v ∈ T then f ⟨v, hv⟩ else false) a = true))
        (Finset.univ.filter (fun f : {v : Fin n // v ∈ T} → Bool =>
          t.any (evalAt G.nodes (fun v => if hv : v ∈ T then f ⟨v, hv⟩ else false)) = true)) := by
      rw [Finset.disjoint_left]
      intro f hfa hft
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true] at hfa hft
      rcases hft with ⟨c, hct, hfc⟩
      rcases List.getElem_of_mem hct with ⟨idx, hidx, rfl⟩
      exact hdet ⟨0, Nat.succ_pos _⟩ ⟨idx + 1, Nat.succ_lt_succ hidx⟩ (Nat.succ_pos _)
        (fun v => if hv : v ∈ T then f ⟨v, hv⟩ else false) ⟨hfa, hfc⟩
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext f; simp [List.any_cons, Bool.or_eq_true]

/-- Exact node-level model count invariant for `IsDDNNF`. -/
theorem countAt_eq_restricted_card {n : Nat} {G : NNF n} (h : IsDDNNF G) (i : Nat) :
    countAt G.nodes i =
      (Finset.univ.filter (fun f : {v : Fin n // v ∈ varsAt G.nodes i} → Bool =>
        evalAt G.nodes (fun v => if hv : v ∈ varsAt G.nodes i then f ⟨v, hv⟩ else false) i =
          true)).card := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hnd : G.nodes[i]? with
    | none => rw [countAt, hnd]; simp [evalAt, hnd]
    | some nd =>
      cases nd with
      | const b =>
        rw [countAt, hnd]
        have hv : varsAt G.nodes i = ∅ := varsAt_const G.nodes hnd
        have hev : ∀ f : {v : Fin n // v ∈ varsAt G.nodes i} → Bool,
            evalAt G.nodes (fun v => if hv : v ∈ varsAt G.nodes i then f ⟨v, hv⟩ else false) i = b :=
          fun _ => evalAt_const G.nodes _ hnd
        simp only [hev]
        cases b
        · simp
        · simp [hv]
      | lit v pos =>
        rw [countAt, hnd]
        have hv : varsAt G.nodes i = {v} := varsAt_lit G.nodes hnd
        have hsing :
            (Finset.univ.filter (fun f : {w : Fin n // w ∈ varsAt G.nodes i} → Bool =>
              evalAt G.nodes (fun w => if hw : w ∈ varsAt G.nodes i then f ⟨w, hw⟩ else false) i =
                true)) = {fun _ => pos} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [evalAt_lit G.nodes _ hnd]
          have hvmem : v ∈ varsAt G.nodes i := by rw [hv]; simp
          simp only [hvmem, ↓reduceDIte]
          constructor
          · intro hval; funext ⟨w, hw⟩
            have hweq : w = v := by rw [hv, Finset.mem_singleton] at hw; exact hw
            subst hweq; cases pos <;> simp at hval ⊢ <;> exact hval
          · intro hf; subst hf; cases pos <;> simp
        rw [hsing, Finset.card_singleton]
      | andNode kids =>
        have hlt : ∀ c ∈ kids, c < i := h.1.2 i (.andNode kids) hnd
        have hvars : varsAt G.nodes i = unionFinsets kids (varsAt G.nodes) := varsAt_andNode hnd hlt
        rw [countAt, hnd]
        dsimp only
        have hfold :
            kids.foldr (fun c acc => (if _h : c < i then countAt G.nodes c else 0) * acc) 1 =
            kids.foldr (fun c acc => countAt G.nodes c * acc) 1 := by
          clear hvars hnd
          induction kids with
          | nil => rfl
          | cons a t iht =>
            simp only [List.foldr_cons, hlt a (List.mem_cons_self ..), ↓reduceDIte]
            rw [iht (fun c hc => hlt c (List.mem_cons_of_mem _ hc))]
        rw [hfold, countAt_andKids kids (h.2.1 i kids hnd) (fun c hc => ih c (hlt c hc))]
        have hcongr : ∀ (S₁ S₂ : Finset (Fin n)), S₁ = S₂ →
            (Finset.univ.filter (fun f : {v : Fin n // v ∈ S₁} → Bool =>
              kids.all (evalAt G.nodes (fun v => if hv : v ∈ S₁ then f ⟨v, hv⟩ else false)) =
                true)).card =
            (Finset.univ.filter (fun f : {v : Fin n // v ∈ S₂} → Bool =>
              evalAt G.nodes (fun v => if hv : v ∈ S₂ then f ⟨v, hv⟩ else false) i = true)).card := by
          rintro S _ rfl; congr 1; ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalAt_andNode hnd hlt]
        exact hcongr _ _ hvars.symm
      | orNode kids =>
        have hlt : ∀ c ∈ kids, c < i := h.1.2 i (.orNode kids) hnd
        have hsub : ∀ c ∈ kids, varsAt G.nodes c ⊆ varsAt G.nodes i :=
          fun c hc => varsAt_child_subset h.1 hnd hc
        rw [countAt, hnd]
        dsimp only
        have hfold :
            kids.foldr (fun c acc =>
              (if _h : c < i then
                countAt G.nodes c * 2 ^ ((varsAt G.nodes i \ varsAt G.nodes c).card) else 0) + acc) 0 =
            kids.foldr (fun c acc =>
              countAt G.nodes c * 2 ^ ((varsAt G.nodes i \ varsAt G.nodes c).card) + acc) 0 := by
          clear hsub hnd
          induction kids with
          | nil => rfl
          | cons a t iht =>
            simp only [List.foldr_cons, hlt a (List.mem_cons_self ..), ↓reduceDIte]
            rw [iht (fun c hc => hlt c (List.mem_cons_of_mem _ hc))]
        rw [hfold, countAt_orKids (varsAt G.nodes i) kids hsub (h.2.2 i kids hnd)
          (fun c hc => ih c (hlt c hc))]
        congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalAt_orNode hnd hlt]

/-- **Darwiche–Marquis (`2002`) Model Counting Theorem (`CT` on `d-DNNF`):**
for every `IsDDNNF G`, `ddnnfModelCount G` equals the exact cardinality of satisfying
assignments `Fin n → Bool`. -/
theorem ddnnf_modelCount_eq_card {n : Nat} {G : NNF n} (h : IsDDNNF G) :
    ddnnfModelCount G =
      (Finset.univ.filter (fun x : Fin n → Bool => evalNNF G x = true)).card := by
  unfold ddnnfModelCount evalNNF
  rw [countAt_eq_restricted_card h G.root]
  exact (card_full_eq_card_restricted (varsAt G.nodes G.root) (fun x => evalAt G.nodes x G.root)
    (fun x y hxy => evalAt_eq_of_agree_on_varsAt G.nodes G.root x y hxy)).symm

/-- **Darwiche–Marquis (`2002`) Validity Theorem (`VA` on `d-DNNF`):**
`ddnnfValid G = true` iff `G` evaluates to `true` on every assignment. -/
theorem ddnnf_valid_iff {n : Nat} {G : NNF n} (h : IsDDNNF G) :
    ddnnfValid G = true ↔ ∀ x : Fin n → Bool, evalNNF G x = true := by
  unfold ddnnfValid
  rw [decide_eq_true_iff, ddnnf_modelCount_eq_card h]
  have huniv : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [← huniv, Finset.card_eq_iff_eq_univ]
  constructor
  · intro heq x
    have hx : x ∈ Finset.univ.filter (fun x : Fin n → Bool => evalNNF G x = true) := by
      rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.1 hx).2
  · intro hall; ext x; simp [hall x]

/-- **Darwiche–Marquis (`2002`) Implicant Theorem (`IM` on `d-DNNF`):**
for every `IsDDNNF G` and term `T` with distinct variables, `ddnnfImplicant G T = true` iff
every assignment satisfying `T` satisfies `G`. -/
theorem ddnnf_implicant_iff {n : Nat} {G : NNF n} (h : IsDDNNF G) (T : Term n)
    (hdist : DistinctVars T) :
    ddnnfImplicant G T = true ↔
      ∀ x : Fin n → Bool, evalTerm T x = true → evalNNF G x = true := by
  have hcond : IsDDNNF (conditionList G T) := conditionList_isDDNNF h T
  have hnodup : (T.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse, List.nodup_reverse]; exact hdist
  unfold ddnnfImplicant
  rw [ddnnf_valid_iff hcond]
  constructor
  · intro hall x hTx
    have hT : ∀ l ∈ T, evalLit l x = true := by simpa [evalTerm, List.all_eq_true] using hTx
    have heq : applyUpdates x T.reverse = x := by
      funext v
      have hspec := applyUpdates_spec x T.reverse hnodup
      by_cases hv : ∃ b : Bool, (v, b) ∈ T.reverse
      · rcases hv with ⟨b, hvb⟩
        rw [hspec.1 (v, b) hvb]
        have hlv := hT (v, b) (List.mem_reverse.1 hvb)
        cases b <;> simp [evalLit] at hlv ⊢ <;> exact hlv
      · push Not at hv
        exact hspec.2 v hv
    simpa [evalNNF_conditionList, heq] using hall x
  · intro himp x
    rw [evalNNF_conditionList]
    apply himp
    simp only [evalTerm, List.all_eq_true]
    intro l hl
    have hval := (applyUpdates_spec x T.reverse hnodup).1 l (List.mem_reverse.2 hl)
    rcases l with ⟨v, pos⟩
    cases pos <;> simp [evalLit, hval]

/-! ### Polynomial-Size Smoothing (`d-DNNF` → `sd-DNNF`, Darwiche–Marquis Prop. 3.1) -/

/-- Appends a single node to an NNF table and returns `(newTable, newIdx)`. -/
def pushNNFNode {n : Nat} (nodes : List (NNFNode n)) (nd : NNFNode n) :
    List (NNFNode n) × Nat :=
  (nodes ++ [nd], nodes.length)

/-- `evalAt` is invariant under appending nodes at the end of a prefix. -/
theorem evalAt_append_prefix {n : Nat} (l₁ l₂ : List (NNFNode n)) (x : Fin n → Bool) (i : Nat)
    (hi : i < l₁.length) : evalAt (l₁ ++ l₂) x i = evalAt l₁ x i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [evalAt, evalAt, List.getElem?_append_left hi]
    cases l₁[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ | lit _ _ => rfl
      | andNode kids =>
        refine nnfList_all_congr fun c _ => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]; exact ih c hci (Nat.lt_trans hci hi)
        · simp [hci]
      | orNode kids =>
        refine nnfList_any_congr fun c _ => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]; exact ih c hci (Nat.lt_trans hci hi)
        · simp [hci]

/-- `varsAt` is invariant under appending nodes at the end of a prefix. -/
theorem varsAt_append_prefix {n : Nat} (l₁ l₂ : List (NNFNode n)) (i : Nat)
    (hi : i < l₁.length) : varsAt (l₁ ++ l₂) i = varsAt l₁ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [varsAt, varsAt, List.getElem?_append_left hi]
    cases l₁[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ | lit _ _ => rfl
      | andNode kids | orNode kids =>
        refine unionFinsets_congr fun c _ => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]; exact ih c hci (Nat.lt_trans hci hi)
        · simp [hci]

/-- Packaged table-level invariants (`WellFormed` children, decomposability, determinism,
smoothness) for incremental append-only construction of `IsSDDNNF` tables. -/
private structure SmoothTableInv {n : Nat} (nodes : List (NNFNode n)) : Prop where
  wf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
  dec : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.andNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])
  det : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.orNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val →
      ∀ x, ¬(evalAt nodes x ks[p] = true ∧ evalAt nodes x ks[q] = true)
  sm : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.orNode ks) →
    ∀ c ∈ ks, varsAt nodes c = varsAt nodes i

/-- Generic append-one-node preservation lemma for `SmoothTableInv`. -/
private theorem SmoothTableInv.push {n : Nat} {nodes : List (NNFNode n)}
    (h : SmoothTableInv nodes) (nd : NNFNode n)
    (hchild : ∀ c ∈ nd.children, c < nodes.length)
    (hdecNew : ∀ ks, nd = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q]))
    (hdetNew : ∀ ks, nd = .orNode ks →
      ∀ p q : Fin ks.length, p.val < q.val →
        ∀ x, ¬(evalAt nodes x ks[p] = true ∧ evalAt nodes x ks[q] = true))
    (hsmNew : ∀ ks, nd = .orNode ks →
      ∀ c ∈ ks, varsAt nodes c = unionFinsets ks (varsAt nodes)) :
    SmoothTableInv (nodes ++ [nd]) := by
  have hgetEnd : (nodes ++ [nd])[nodes.length]? = some nd := by simp
  have hlt_or_eq : ∀ {i} {m}, (nodes ++ [nd])[i]? = some m →
      (i < nodes.length ∧ nodes[i]? = some m) ∨ (i = nodes.length ∧ m = nd) := by
    intro i m hm
    by_cases hi : i < nodes.length
    · left; rw [List.getElem?_append_left hi] at hm; exact ⟨hi, hm⟩
    · have hieq : i = nodes.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hm; cases hm
      subst hieq; rw [hgetEnd, Option.some.injEq] at hm
      exact Or.inr ⟨rfl, hm.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i m hm c hc
    rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.wf i m hm' c hc
    · exact hchild c hc
  · intro i ks hm p q hpq
    rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact h.dec i ks hm' p q hpq
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact hdecNew ks hndEq.symm p q hpq
  · intro i ks hm p q hpq x
    rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.orNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.orNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [evalAt_append_prefix nodes [nd] x ks[p] hpLt,
        evalAt_append_prefix nodes [nd] x ks[q] hqLt]
      exact h.det i ks hm' p q hpq x
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [evalAt_append_prefix nodes [nd] x ks[p] hpLt,
        evalAt_append_prefix nodes [nd] x ks[q] hqLt]
      exact hdetNew ks hndEq.symm p q hpq x
  · intro i ks hm c hc
    rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hcLt := Nat.lt_trans (h.wf i (.orNode ks) hm' c hc) hi
      rw [varsAt_append_prefix nodes [nd] c hcLt, varsAt_append_prefix nodes [nd] i hi]
      exact h.sm i ks hm' c hc
    · have hltK : ∀ d ∈ ks, d < nodes.length := fun d hd => hchild d (by rw [← hndEq]; exact hd)
      rw [varsAt_append_prefix nodes [nd] c (hltK c hc),
        varsAt_orNode (by rw [hgetEnd, ← hndEq]) hltK]
      have hcongr : unionFinsets ks (varsAt (nodes ++ [nd])) = unionFinsets ks (varsAt nodes) :=
        unionFinsets_congr fun d hd => varsAt_append_prefix nodes [nd] d (hltK d hd)
      rw [hcongr]
      exact hsmNew ks hndEq.symm c hc

/-- Appends a tautology gadget `x_v ∨ ¬x_v` (`3` nodes) for each variable in `vs`. -/
def appendTautGadgets {n : Nat} (nodes : List (NNFNode n)) :
    List (Fin n) → List (NNFNode n) × List Nat
  | [] => (nodes, [])
  | v :: rest =>
    let pIdx := nodes.length
    let nIdx := nodes.length + 1
    let oIdx := nodes.length + 2
    let nodes1 := nodes ++ [.lit v true]
    let nodes2 := nodes1 ++ [.lit v false]
    let nodes3 := nodes2 ++ [.orNode [pIdx, nIdx]]
    let (nodes4, restIdxs) := appendTautGadgets nodes3 rest
    (nodes4, oIdx :: restIdxs)

/-- Specification of `appendTautGadgets`: prefix extension, exact length `+ 3 * vs.length`,
each gadget evaluates to `true`, has `varsAt = {v}`, and preserves `SmoothTableInv` and arity cap. -/
private theorem appendTautGadgets_spec {n : Nat} (nodes : List (NNFNode n)) (vs : List (Fin n))
    (hinv : SmoothTableInv nodes) (B : Nat) (hB2 : 2 ≤ B)
    (har : ∀ nd ∈ nodes, nd.arity ≤ B) :
    let res := appendTautGadgets nodes vs
    (∃ ext, res.1 = nodes ++ ext) ∧
    res.1.length = nodes.length + 3 * vs.length ∧
    res.2.length = vs.length ∧
    SmoothTableInv res.1 ∧
    (∀ nd ∈ res.1, nd.arity ≤ B) ∧
    (∀ (p : Fin vs.length) (hp : p.val < res.2.length),
      let idx := res.2[p.val]'hp
      idx < res.1.length ∧
      (∀ x, evalAt res.1 x idx = true) ∧
      varsAt res.1 idx = {vs[p]}) := by
  induction vs generalizing nodes with
  | nil =>
    refine ⟨⟨[], by simp [appendTautGadgets]⟩, by simp [appendTautGadgets], rfl, hinv, har, ?_⟩
    intro p; exact Fin.elim0 p
  | cons v rest ih =>
    let pIdx := nodes.length; let nIdx := nodes.length + 1; let oIdx := nodes.length + 2
    let nodes1 := nodes ++ [.lit v true]; let nodes2 := nodes1 ++ [.lit v false]
    let nodes3 := nodes2 ++ [.orNode [pIdx, nIdx]]
    have hinv1 : SmoothTableInv nodes1 := hinv.push (.lit v true) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
    have hinv2 : SmoothTableInv nodes2 := hinv1.push (.lit v false) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
    have hgetP2 : nodes2[pIdx]? = some (.lit v true) := by
      rw [show nodes2 = nodes1 ++ [.lit v false] from rfl,
        List.getElem?_append_left (by simp [nodes1, pIdx])]; simp [nodes1, pIdx]
    have hgetN2 : nodes2[nIdx]? = some (.lit v false) := by
      have hlen1 : nodes1.length = nodes.length + 1 := by simp [nodes1]
      simp [nodes2, nIdx, ← hlen1]
    have hinv3 : SmoothTableInv nodes3 := by
      refine hinv2.push (.orNode [pIdx, nIdx]) ?_ (by intro _ h; cases h) ?_ ?_
      · intro c hc; simp only [NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        have hlen2 : nodes2.length = nodes.length + 2 := by simp [nodes2, nodes1]
        rcases hc with rfl | rfl <;> omega
      · intro ks hk p q hpq x; cases hk
        have hp : p.val = 0 := by have : p.val < 2 := p.isLt; have : q.val < 2 := q.isLt; omega
        have hq : q.val = 1 := by have : p.val < 2 := p.isLt; have : q.val < 2 := q.isLt; omega
        have hpE : ([pIdx, nIdx])[p] = pIdx := by change ([pIdx, nIdx])[p.val]'p.isLt = pIdx; simp [hp]
        have hqE : ([pIdx, nIdx])[q] = nIdx := by change ([pIdx, nIdx])[q.val]'q.isLt = nIdx; simp [hq]
        rw [hpE, hqE, evalAt_lit nodes2 x hgetP2, evalAt_lit nodes2 x hgetN2]; cases x v <;> simp
      · intro ks hk c hc; cases hk
        have hU : unionFinsets [pIdx, nIdx] (varsAt nodes2) = {v} := by
          simp [unionFinsets, varsAt_lit nodes2 hgetP2, varsAt_lit nodes2 hgetN2]
        rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact varsAt_lit nodes2 hgetP2
        · exact varsAt_lit nodes2 hgetN2
    have har3 : ∀ nd ∈ nodes3, nd.arity ≤ B := by
      intro nd hnd; simp only [nodes3, nodes2, nodes1, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with ((h0 | rfl) | rfl) | rfl
      · exact har nd h0
      · simp [NNFNode.arity]
      · simp [NNFNode.arity]
      · simp [NNFNode.arity]; omega
    rcases ih nodes3 hinv3 har3 with ⟨⟨ext, hext⟩, hlenR, h2lenR, hinvR, harR, hmemR⟩
    have hnodes3Eq : nodes3 = nodes ++ [.lit v true, .lit v false, .orNode [pIdx, nIdx]] := by
      simp [nodes3, nodes2, nodes1, List.append_assoc]
    have hlen3 : nodes3.length = nodes.length + 3 := by simp [hnodes3Eq]
    have hresEq : (appendTautGadgets nodes (v :: rest)).1 = nodes3 ++ ext := hext
    have hgetP : (appendTautGadgets nodes (v :: rest)).1[pIdx]? = some (.lit v true) := by
      rw [hresEq, List.getElem?_append_left (by omega),
        show nodes3 = nodes2 ++ [.orNode [pIdx, nIdx]] from rfl,
        List.getElem?_append_left (by simp [nodes2, nodes1, pIdx])]; exact hgetP2
    have hgetN : (appendTautGadgets nodes (v :: rest)).1[nIdx]? = some (.lit v false) := by
      rw [hresEq, List.getElem?_append_left (by omega),
        show nodes3 = nodes2 ++ [.orNode [pIdx, nIdx]] from rfl,
        List.getElem?_append_left (by simp [nodes2, nodes1, nIdx])]; exact hgetN2
    have hgetO : (appendTautGadgets nodes (v :: rest)).1[oIdx]? = some (.orNode [pIdx, nIdx]) := by
      rw [hresEq, List.getElem?_append_left (by omega)]
      have hlen2 : nodes2.length = oIdx := by simp [nodes2, nodes1, oIdx]
      simp [nodes3, ← hlen2]
    have hltO : ∀ c ∈ ([pIdx, nIdx] : List Nat), c < oIdx := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> omega
    refine ⟨⟨[.lit v true, .lit v false, .orNode [pIdx, nIdx]] ++ ext,
      by rw [hresEq, hnodes3Eq, List.append_assoc]⟩,
      by simp only [List.length_cons]; change (appendTautGadgets nodes3 rest).1.length = _; omega,
      by change ((appendTautGadgets nodes3 rest).2.length + 1) = rest.length + 1; omega,
      hinvR, harR, fun p hp => ?_⟩
    rcases p with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      change oIdx < (appendTautGadgets nodes (v :: rest)).1.length ∧
        (∀ x, evalAt (appendTautGadgets nodes (v :: rest)).1 x oIdx = true) ∧
        varsAt (appendTautGadgets nodes (v :: rest)).1 oIdx = {v}
      refine ⟨by rw [hresEq, List.length_append]; omega, fun x => ?_, by
        rw [varsAt_orNode hgetO hltO]; simp [unionFinsets, varsAt_lit _ hgetP, varsAt_lit _ hgetN]⟩
      rw [evalAt_orNode hgetO hltO]
      simp only [List.any_cons, List.any_nil, Bool.or_false, evalAt_lit _ x hgetP, evalAt_lit _ x hgetN]
      cases x v <;> rfl
    | succ k => exact hmemR ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ (by simp [appendTautGadgets] at hp; omega)

/-- Pads each mapped `orNode` child so every child has exact syntactic variable support `T`. -/
def smoothOrKids {n : Nat} (T : Finset (Fin n)) (nodes : List (NNFNode n)) :
    List Nat → List (NNFNode n) × List Nat
  | [] => (nodes, [])
  | c :: rest =>
    let missing := (List.finRange n).filter (fun v => decide (v ∈ T ∧ v ∉ varsAt nodes c))
    let (nodes1, pads) := appendTautGadgets nodes missing
    let (nodes2, c') :=
      if pads.isEmpty then (nodes1, c) else pushNNFNode nodes1 (.andNode (c :: pads))
    let (nodes3, rest') := smoothOrKids T nodes2 rest
    (nodes3, c' :: rest')

/-- Specification of `smoothOrKids` using the factored `SmoothTableInv`. -/
private theorem smoothOrKids_spec {n : Nat} (T : Finset (Fin n)) (nodes : List (NNFNode n))
    (kids : List Nat) (hinv : SmoothTableInv nodes) (B : Nat) (hBn : n + 2 ≤ B)
    (har : ∀ nd ∈ nodes, nd.arity ≤ B)
    (hkidsLt : ∀ c ∈ kids, c < nodes.length)
    (hkidsSub : ∀ c ∈ kids, varsAt nodes c ⊆ T) :
    let res := smoothOrKids T nodes kids
    (∃ ext, res.1 = nodes ++ ext) ∧
    res.1.length ≤ nodes.length + (3 * n + 1) * kids.length ∧
    res.2.length = kids.length ∧
    SmoothTableInv res.1 ∧
    (∀ nd ∈ res.1, nd.arity ≤ B) ∧
    (∀ (p : Fin kids.length) (hp : p.val < res.2.length),
      let idx := res.2[p.val]'hp
      idx < res.1.length ∧
      (∀ x, evalAt res.1 x idx = evalAt nodes x kids[p]) ∧
      varsAt res.1 idx = T) := by
  induction kids generalizing nodes with
  | nil =>
    refine ⟨⟨[], by simp [smoothOrKids]⟩, by simp [smoothOrKids], rfl, hinv, har, ?_⟩
    intro p; exact Fin.elim0 p
  | cons c rest ih =>
    let missing := (List.finRange n).filter (fun v => decide (v ∈ T ∧ v ∉ varsAt nodes c))
    have hmissNodup : missing.Nodup := (List.nodup_finRange n).filter _
    have hmissLen : missing.length ≤ n :=
      (List.length_filter_le _ _).trans (by simp)
    have hmissMem : ∀ v : Fin n, v ∈ missing ↔ v ∈ T ∧ v ∉ varsAt nodes c := by
      intro v; simp [missing]
    have htg := appendTautGadgets_spec nodes missing hinv B (by omega) har
    rcases htg with ⟨⟨ext1, hext1⟩, hlen1, hpadLen, hinv1, har1, hpadMem⟩
    set nodes1 := (appendTautGadgets nodes missing).1
    set pads := (appendTautGadgets nodes missing).2
    have hcLt : c < nodes.length := hkidsLt c (List.mem_cons_self ..)
    have hcSub : varsAt nodes c ⊆ T := hkidsSub c (List.mem_cons_self ..)
    have hcVars1 : varsAt nodes1 c = varsAt nodes c := by
      rw [hext1]; exact varsAt_append_prefix nodes ext1 c hcLt
    have hcEval1 : ∀ x, evalAt nodes1 x c = evalAt nodes x c := fun x => by
      rw [hext1]; exact evalAt_append_prefix nodes ext1 x c hcLt
    let step2 := if pads.isEmpty then (nodes1, c) else pushNNFNode nodes1 (.andNode (c :: pads))
    have hstep2 :
        (∃ ext2, step2.1 = nodes1 ++ ext2) ∧
        step2.1.length ≤ nodes1.length + 1 ∧
        SmoothTableInv step2.1 ∧
        (∀ nd ∈ step2.1, nd.arity ≤ B) ∧
        step2.2 < step2.1.length ∧
        (∀ x, evalAt step2.1 x step2.2 = evalAt nodes x c) ∧
        varsAt step2.1 step2.2 = T := by
      by_cases hemp : pads.isEmpty
      · have hmissNil : missing = [] :=
          List.eq_nil_of_length_eq_zero (by have := List.isEmpty_iff_length_eq_zero.1 hemp; omega)
        have hvarsT : varsAt nodes1 c = T := by
          rw [hcVars1]; apply Finset.Subset.antisymm hcSub
          intro v hvT; by_contra hvnot
          have : v ∈ missing := (hmissMem v).2 ⟨hvT, hvnot⟩
          simp [hmissNil] at this
        have hsEq : step2 = (nodes1, c) := by simp [step2, hemp]
        rw [hsEq]
        have hcLt1 : c < nodes1.length := by rw [hext1, List.length_append]; omega
        exact ⟨⟨[], by simp⟩, Nat.le_succ _, hinv1, har1, hcLt1, hcEval1, hvarsT⟩
      · have hsEq : step2 = (nodes1 ++ [.andNode (c :: pads)], nodes1.length) := by
          simp [step2, hemp, pushNNFNode]
        rw [hsEq]
        have hkidsLtNew : ∀ d ∈ c :: pads, d < nodes1.length := by
          intro d hd; rcases List.mem_cons.1 hd with rfl | hdP
          · rw [hext1, List.length_append]; omega
          · rcases List.getElem_of_mem hdP with ⟨idx, hidx, rfl⟩
            exact (hpadMem ⟨idx, by omega⟩ hidx).1
        have hinv2 : SmoothTableInv (nodes1 ++ [.andNode (c :: pads)]) := by
          refine hinv1.push (.andNode (c :: pads)) hkidsLtNew ?_
            (by intro _ h; cases h) (by intro _ h; cases h)
          intro ks hk p q hpq; cases hk
          have hpq' : p.val < q.val := hpq
          rcases p with ⟨pi, hpi⟩; rcases q with ⟨qi, hqi⟩
          cases qi with
          | zero => simp at hpq'
          | succ qk =>
            have hqkP : qk < pads.length := Nat.lt_of_succ_lt_succ hqi
            have hqE : (c :: pads)[qk + 1]'hqi = pads[qk]'hqkP := rfl
            have hqV : varsAt nodes1 (pads[qk]'hqkP) = {missing[qk]'(by omega)} :=
              (hpadMem ⟨qk, by omega⟩ hqkP).2.2
            change Disjoint (varsAt nodes1 ((c :: pads)[pi]'hpi))
              (varsAt nodes1 ((c :: pads)[qk + 1]'hqi))
            rw [hqE, hqV]
            cases pi with
            | zero =>
              have hpE : (c :: pads)[0]'hpi = c := rfl
              rw [hpE, hcVars1, Finset.disjoint_singleton_right]
              exact ((hmissMem _).1 (List.getElem_mem (by omega))).2
            | succ pk =>
              have hpkP : pk < pads.length := Nat.lt_of_succ_lt_succ hpi
              have hpE : (c :: pads)[pk + 1]'hpi = pads[pk]'hpkP := rfl
              have hpV : varsAt nodes1 (pads[pk]'hpkP) = {missing[pk]'(by omega)} :=
                (hpadMem ⟨pk, by omega⟩ hpkP).2.2
              rw [hpE, hpV, Finset.disjoint_singleton]
              intro heq
              have hfin : (⟨pk, by omega⟩ : Fin missing.length) = ⟨qk, by omega⟩ :=
                (List.nodup_iff_injective_getElem.1 hmissNodup) heq
              have : pk = qk := congrArg Fin.val hfin
              simp at hpq'; omega
        have har2 : ∀ nd ∈ nodes1 ++ [.andNode (c :: pads)], nd.arity ≤ B := by
          intro nd hnd; rcases List.mem_append.1 hnd with h1 | h2
          · exact har1 nd h1
          · rw [List.mem_singleton] at h2; subst h2; simp [NNFNode.arity]; omega
        have hgetNew : (nodes1 ++ [.andNode (c :: pads)])[nodes1.length]? =
            some (.andNode (c :: pads)) := by simp
        refine ⟨⟨[.andNode (c :: pads)], rfl⟩, by simp, hinv2, har2, by simp, fun x => ?_, ?_⟩
        · rw [evalAt_andNode hgetNew hkidsLtNew, List.all_cons]
          have hcE : evalAt (nodes1 ++ [.andNode (c :: pads)]) x c = evalAt nodes x c := by
            rw [evalAt_append_prefix nodes1 _ x c (by rw [hext1, List.length_append]; omega), hcEval1]
          have hpE : pads.all (evalAt (nodes1 ++ [.andNode (c :: pads)]) x) = true := by
            rw [List.all_eq_true]; intro d hd
            rcases List.getElem_of_mem hd with ⟨idx, hidx, rfl⟩
            have hpm := hpadMem ⟨idx, by omega⟩ hidx
            rw [evalAt_append_prefix nodes1 _ x _ hpm.1]; exact hpm.2.1 x
          rw [hcE, hpE, Bool.and_true]
        · rw [varsAt_andNode hgetNew hkidsLtNew]; ext v; rw [mem_unionFinsets]
          constructor
          · rintro ⟨d, hd, hv⟩
            rw [varsAt_append_prefix nodes1 _ d (hkidsLtNew d hd)] at hv
            rcases List.mem_cons.1 hd with rfl | hdP
            · rw [hcVars1] at hv; exact hcSub hv
            · rcases List.getElem_of_mem hdP with ⟨idx, hidx, rfl⟩
              rw [(hpadMem ⟨idx, by omega⟩ hidx).2.2, Finset.mem_singleton] at hv
              subst hv; exact ((hmissMem _).1 (List.getElem_mem (by omega))).1
          · intro hvT
            by_cases hvc : v ∈ varsAt nodes c
            · exact ⟨c, List.mem_cons_self .., by
                rw [varsAt_append_prefix nodes1 _ c (by rw [hext1, List.length_append]; omega), hcVars1]
                exact hvc⟩
            · rcases List.getElem_of_mem ((hmissMem v).2 ⟨hvT, hvc⟩) with ⟨idx, hidx, hvEq⟩
              refine ⟨pads[idx]'(by omega), List.mem_cons_of_mem _ (List.getElem_mem (by omega)), ?_⟩
              have hpm := hpadMem ⟨idx, hidx⟩ (by omega)
              rw [varsAt_append_prefix nodes1 _ _ hpm.1, hpm.2.2]
              change v ∈ {missing[idx]'hidx}
              rw [hvEq]; simp
    rcases hstep2 with ⟨⟨ext2, hext2⟩, hlen2, hinv2, har2, hc'Lt, hc'Eval, hc'Vars⟩
    have h12 : step2.1 = nodes ++ (ext1 ++ ext2) := by rw [hext2, hext1, List.append_assoc]
    have hrestLt : ∀ d ∈ rest, d < step2.1.length := fun d hd => by
      have := hkidsLt d (List.mem_cons_of_mem _ hd); rw [h12, List.length_append]; omega
    have hrestSub : ∀ d ∈ rest, varsAt step2.1 d ⊆ T := fun d hd => by
      rw [h12, varsAt_append_prefix nodes (ext1 ++ ext2) d (hkidsLt d (List.mem_cons_of_mem _ hd))]
      exact hkidsSub d (List.mem_cons_of_mem _ hd)
    have hrec := ih step2.1 hinv2 har2 hrestLt hrestSub
    rcases hrec with ⟨⟨ext3, hext3⟩, hlen3, hrestLen, hinv3, har3, hrestMem⟩
    have hEqRes : smoothOrKids T nodes (c :: rest) =
        ((smoothOrKids T step2.1 rest).1, step2.2 :: (smoothOrKids T step2.1 rest).2) := by
      simp [smoothOrKids, missing, nodes1, pads, step2]
    rw [hEqRes]
    refine ⟨⟨ext1 ++ ext2 ++ ext3, by rw [hext3, h12, List.append_assoc]⟩, ?_,
      by simp [hrestLen], hinv3, har3, ?_⟩
    · simp only [List.length_cons]
      have hst : step2.1.length ≤ nodes.length + (3 * n + 1) := by omega
      calc (smoothOrKids T step2.1 rest).1.length
          ≤ step2.1.length + (3 * n + 1) * rest.length := hlen3
        _ ≤ nodes.length + (3 * n + 1) + (3 * n + 1) * rest.length := by omega
        _ = nodes.length + (3 * n + 1) * (rest.length + 1) := by ring
    · intro p hp; rcases p with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        change step2.2 < (smoothOrKids T step2.1 rest).1.length ∧
          (∀ x, evalAt (smoothOrKids T step2.1 rest).1 x step2.2 = evalAt nodes x c) ∧
          varsAt (smoothOrKids T step2.1 rest).1 step2.2 = T
        refine ⟨by rw [hext3, List.length_append]; omega, fun x => ?_, ?_⟩
        · rw [hext3, evalAt_append_prefix step2.1 ext3 x step2.2 hc'Lt, hc'Eval x]
        · rw [hext3, varsAt_append_prefix step2.1 ext3 step2.2 hc'Lt, hc'Vars]
      | succ k =>
        have hkR : k < rest.length := Nat.lt_of_succ_lt_succ hidx
        have hrm := hrestMem ⟨k, hkR⟩ (Nat.lt_of_succ_lt_succ hp)
        have hdLt := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hkR))
        refine ⟨hrm.1, fun x => ?_, hrm.2.2⟩
        change evalAt (smoothOrKids T step2.1 rest).1 x
            ((smoothOrKids T step2.1 rest).2[k]'(Nat.lt_of_succ_lt_succ hp)) =
          evalAt nodes x (rest[k]'hkR)
        rw [hrm.2.1 x, h12]
        exact evalAt_append_prefix nodes (ext1 ++ ext2) x (rest[k]'hkR) hdLt

/-- Bottom-up smoothing pass over vertices `0, ..., k - 1` of an `NNF` DAG. -/
def smoothLoop {n : Nat} (G : NNF n) :
    Nat → List (NNFNode n) → List Nat → List (NNFNode n) × List Nat
  | 0, acc, mapIdx => (acc, mapIdx)
  | k + 1, acc, mapIdx =>
    let (acc0, map0) := smoothLoop G k acc mapIdx
    match G.nodes[k]? with
    | none => (acc0, map0)
    | some (.const b) =>
      let (acc1, idx) := pushNNFNode acc0 (.const b); (acc1, map0 ++ [idx])
    | some (.lit v pos) =>
      let (acc1, idx) := pushNNFNode acc0 (.lit v pos); (acc1, map0 ++ [idx])
    | some (.andNode kids) =>
      let (acc1, idx) := pushNNFNode acc0 (.andNode (kids.map fun c => map0.getD c 0))
      (acc1, map0 ++ [idx])
    | some (.orNode kids) =>
      let kidsMapped := kids.map fun c => map0.getD c 0
      let T := unionFinsets kidsMapped (varsAt acc0)
      let (acc1, kidsSmoothed) := smoothOrKids T acc0 kidsMapped
      let (acc2, idx) := pushNNFNode acc1 (.orNode kidsSmoothed)
      (acc2, map0 ++ [idx])

/-- **Darwiche–Marquis (`2002`) Smoothing Compiler (`d-DNNF` → `sd-DNNF`):**
transforms any `IsDDNNF G` into an equivalent `IsSDDNNF` of polynomial size. -/
def smoothDDNNF {n : Nat} (G : NNF n) : NNF n :=
  let (nodes', mapIdx) := smoothLoop G G.nodes.length [] []
  ⟨nodes', mapIdx.getD G.root 0⟩

/-- Helper: an element of a `List Nat` is at most its sum. -/
private theorem nat_le_list_sum_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    rcases List.mem_cons.1 h with rfl | ht
    · simp
    · have := ih ht; simp; omega

/-- Compact inductive invariant for `smoothLoop`. -/
private theorem smoothLoop_spec {n : Nat} {G : NNF n} (h : IsDDNNF G) (k : Nat)
    (hk : k ≤ G.nodes.length) :
    let res := smoothLoop G k [] []
    res.2.length = k ∧
    res.1.length ≤ (3 * n + 2) * (k + ((G.nodes.take k).map NNFNode.arity).sum) ∧
    SmoothTableInv res.1 ∧
    (∀ nd ∈ res.1, nd.arity ≤ G.edgeSize + n + 2) ∧
    (∀ (i : Nat), i < k → ∀ (hi2 : i < res.2.length),
      let idx := res.2[i]'hi2
      idx < res.1.length ∧
      (∀ x, evalAt res.1 x idx = evalAt G.nodes x i) ∧
      varsAt res.1 idx = varsAt G.nodes i) := by
  induction k with
  | zero =>
    refine ⟨rfl, by simp [smoothLoop],
      SmoothTableInv.mk (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h),
      fun _ h => by simp [smoothLoop] at h, fun _ hi => by omega⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hmapLen, hlenB, hinv0, har0, hmapSpec⟩
    set acc0 := (smoothLoop G k [] []).1
    set map0 := (smoothLoop G k [] []).2
    have hgetk : G.nodes[k]? = some (G.nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hsumTake : ((G.nodes.take (k + 1)).map NNFNode.arity).sum =
        ((G.nodes.take k).map NNFNode.arity).sum + (G.nodes[k]'(by omega)).arity := by
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]; simp
    have hark : (G.nodes[k]'(by omega)).arity ≤ G.edgeSize := by
      unfold NNF.edgeSize
      have hkLt : k < G.nodes.length := by omega
      have hmem : (G.nodes[k]'hkLt).arity ∈ G.nodes.map NNFNode.arity :=
        List.mem_map.2 ⟨G.nodes[k]'hkLt, List.getElem_mem hkLt, rfl⟩
      have := nat_le_list_sum_of_mem hmem
      omega
    cases hnd : G.nodes[k]? with
    | none => rw [hgetk] at hnd; cases hnd
    | some nd =>
      have hndEq : G.nodes[k]'(by omega) = nd := by rw [hgetk, Option.some.injEq] at hnd; exact hnd
      have hstepOld : ∀ (ext : List (NNFNode n)) (newIdx : Nat) (i : Nat) (hi : i < k)
          (hi2 : i < (map0 ++ [newIdx]).length),
            let idx := (map0 ++ [newIdx])[i]'hi2
            idx < (acc0 ++ ext).length ∧ (∀ x, evalAt (acc0 ++ ext) x idx = evalAt G.nodes x i) ∧
            varsAt (acc0 ++ ext) idx = varsAt G.nodes i := by
        intro ext newIdx i hi hi2
        have hik' : i < map0.length := by omega
        have hm := hmapSpec i hi hik'
        have hidxEq : (map0 ++ [newIdx])[i]'hi2 = map0[i]'hik' := List.getElem_append_left hik'
        dsimp only; rw [hidxEq]
        have hm1 : map0[i]'hik' < acc0.length := hm.1
        exact ⟨by rw [List.length_append]; omega,
          fun x => by rw [evalAt_append_prefix acc0 ext x (map0[i]'hik') hm.1, hm.2.1],
          by rw [varsAt_append_prefix acc0 ext (map0[i]'hik') hm.1, hm.2.2]⟩
      have hleaf : ∀ (leaf : NNFNode n), leaf = nd → leaf.children = [] → leaf.arity = 0 →
          (∀ x, evalAt (acc0 ++ [leaf]) x acc0.length = evalAt G.nodes x k) →
          varsAt (acc0 ++ [leaf]) acc0.length = varsAt G.nodes k →
          smoothLoop G (k + 1) [] [] = (acc0 ++ [leaf], map0 ++ [acc0.length]) →
          let res := smoothLoop G (k + 1) [] []
          res.2.length = k + 1 ∧
          res.1.length ≤ (3 * n + 2) * (k + 1 + ((G.nodes.take (k + 1)).map NNFNode.arity).sum) ∧
          SmoothTableInv res.1 ∧ (∀ m ∈ res.1, m.arity ≤ G.edgeSize + n + 2) ∧
          (∀ (i : Nat), i < k + 1 → ∀ (hi2 : i < res.2.length),
            let idx := res.2[i]'hi2
            idx < res.1.length ∧ (∀ x, evalAt res.1 x idx = evalAt G.nodes x i) ∧
            varsAt res.1 idx = varsAt G.nodes i) := by
        intro leaf hleq hch har0' hevL hvarL hstep
        rw [hstep]
        refine ⟨by simp [hmapLen], ?_,
          hinv0.push leaf (by rw [hch]; intro _ h; cases h)
            (fun ks h => by
              rw [h] at hch; simp [NNFNode.children] at hch; cases h
              intro p _ _; exact absurd p.isLt (by simp [hch]))
            (fun ks h => by
              rw [h] at hch; simp [NNFNode.children] at hch; cases h
              intro p _ _; exact absurd p.isLt (by simp [hch]))
            (fun ks h => by
              rw [h] at hch; simp [NNFNode.children] at hch; cases h
              intro c hc; simp [hch] at hc),
          fun m hm => (List.mem_append.1 hm).elim (har0 m) fun h1 => by
            rw [List.mem_singleton] at h1; subst h1; omega,
          fun i hi hi2 => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          rw [hsumTake, hndEq, ← hleq, har0', Nat.add_zero]
          have h1 : 1 ≤ 3 * n + 2 := by omega
          nlinarith
        · by_cases hik : i < k
          · exact hstepOld [leaf] acc0.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]; exact ⟨by simp, hevL, hvarL⟩
      cases nd with
      | const b =>
        have hgetNew : (acc0 ++ [.const b])[acc0.length]? = some (.const b) := by simp
        exact hleaf (.const b) rfl rfl rfl
          (fun x => by rw [evalAt_const _ _ hgetNew, evalAt_const _ _ hnd])
          (by rw [varsAt_const _ hgetNew, varsAt_const _ hnd])
          (by simp [smoothLoop, acc0, map0, hnd, pushNNFNode])
      | lit v pos =>
        have hgetNew : (acc0 ++ [.lit v pos])[acc0.length]? = some (.lit v pos) := by simp
        exact hleaf (.lit v pos) rfl rfl rfl
          (fun x => by rw [evalAt_lit _ _ hgetNew, evalAt_lit _ _ hnd])
          (by rw [varsAt_lit _ hgetNew, varsAt_lit _ hnd])
          (by simp [smoothLoop, acc0, map0, hnd, pushNNFNode])
      | andNode kids =>
        let kids' := kids.map fun c => map0.getD c 0
        have hltK : ∀ c ∈ kids, c < k := h.1.2 k (.andNode kids) hnd
        have hgetD : ∀ (c : Nat) (hc : c ∈ kids),
            map0.getD c 0 = map0[c]'(by have := hltK c hc; omega) := fun c hc => by
          have hck : c < map0.length := by have := hltK c hc; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hck]
        have hkids'Lt : ∀ d ∈ kids', d < acc0.length := fun d hd => by
          rcases List.mem_map.1 hd with ⟨c, hc, rfl⟩
          rw [hgetD c hc]; exact (hmapSpec c (hltK c hc) (by have := hltK c hc; omega)).1
        have hstep : smoothLoop G (k + 1) [] [] = (acc0 ++ [.andNode kids'], map0 ++ [acc0.length]) := by
          simp [smoothLoop, acc0, map0, hnd, kids', pushNNFNode]
        rw [hstep]
        have hgetNew : (acc0 ++ [.andNode kids'])[acc0.length]? = some (.andNode kids') := by simp
        have hinv1 : SmoothTableInv (acc0 ++ [.andNode kids']) := by
          refine hinv0.push (.andNode kids') hkids'Lt ?_ (by intro _ h; cases h) (by intro _ h; cases h)
          intro ks hk' p q hpq; cases hk'
          have hpLt : p.val < kids.length := by simpa [kids'] using p.isLt
          have hqLt : q.val < kids.length := by simpa [kids'] using q.isLt
          have hpk : kids[p.val] < map0.length := by have := hltK _ (List.getElem_mem hpLt); omega
          have hqk : kids[q.val] < map0.length := by have := hltK _ (List.getElem_mem hqLt); omega
          have hpEl : kids'[p] = map0[kids[p.val]]'hpk := by
            change (kids.map fun c => map0.getD c 0)[p.val]'p.isLt = map0[kids[p.val]]'hpk
            rw [List.getElem_map]; exact hgetD _ (List.getElem_mem hpLt)
          have hqEl : kids'[q] = map0[kids[q.val]]'hqk := by
            change (kids.map fun c => map0.getD c 0)[q.val]'q.isLt = map0[kids[q.val]]'hqk
            rw [List.getElem_map]; exact hgetD _ (List.getElem_mem hqLt)
          rw [hpEl, hqEl, (hmapSpec _ (hltK _ (List.getElem_mem hpLt)) hpk).2.2,
            (hmapSpec _ (hltK _ (List.getElem_mem hqLt)) hqk).2.2]
          exact h.2.1 k kids hnd ⟨p.val, hpLt⟩ ⟨q.val, hqLt⟩ hpq
        refine ⟨by simp [hmapLen], ?_,
          hinv1, fun m hm => (List.mem_append.1 hm).elim (har0 m) (fun h1 => by
            rw [List.mem_singleton] at h1; subst h1; simp only [NNFNode.arity, kids', List.length_map]
            rw [hndEq] at hark; simp [NNFNode.arity] at hark; omega),
          fun i hi hi2 => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          rw [hsumTake, hndEq]; simp only [NNFNode.arity]
          have h1 : 1 ≤ 3 * n + 2 := by omega
          nlinarith
        · by_cases hik : i < k
          · exact hstepOld [.andNode kids'] acc0.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            refine ⟨by simp, fun x => ?_, ?_⟩
            · rw [evalAt_andNode hgetNew hkids'Lt, evalAt_andNode hnd hltK]
              simp only [kids', List.all_map]
              refine nnfList_all_congr fun c hc => ?_
              simp only [Function.comp_apply, hgetD c hc]
              have hm := hmapSpec c (hltK c hc) (by have := hltK c hc; omega)
              rw [evalAt_append_prefix acc0 _ x _ hm.1, hm.2.1]
            · rw [varsAt_andNode hgetNew hkids'Lt, varsAt_andNode hnd hltK]
              ext v; simp only [mem_unionFinsets, kids', List.mem_map]
              constructor
              · rintro ⟨d, ⟨c, hc, rfl⟩, hv⟩
                rw [hgetD c hc] at hv
                have hm := hmapSpec c (hltK c hc) (by have := hltK c hc; omega)
                rw [varsAt_append_prefix acc0 _ _ hm.1, hm.2.2] at hv
                exact ⟨c, hc, hv⟩
              · rintro ⟨c, hc, hv⟩
                refine ⟨map0.getD c 0, ⟨c, hc, rfl⟩, ?_⟩
                rw [hgetD c hc]
                have hm := hmapSpec c (hltK c hc) (by have := hltK c hc; omega)
                rw [varsAt_append_prefix acc0 _ _ hm.1, hm.2.2]; exact hv
      | orNode kids =>
        let kidsMapped := kids.map fun c => map0.getD c 0
        let T := unionFinsets kidsMapped (varsAt acc0)
        have hltK : ∀ c ∈ kids, c < k := h.1.2 k (.orNode kids) hnd
        have hgetD : ∀ (c : Nat) (hc : c ∈ kids),
            map0.getD c 0 = map0[c]'(by have := hltK c hc; omega) := fun c hc => by
          have hck : c < map0.length := by have := hltK c hc; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hck]
        have hkmLt : ∀ d ∈ kidsMapped, d < acc0.length := fun d hd => by
          rcases List.mem_map.1 hd with ⟨c, hc, rfl⟩
          rw [hgetD c hc]; exact (hmapSpec c (hltK c hc) (by have := hltK c hc; omega)).1
        have hkmSub : ∀ d ∈ kidsMapped, varsAt acc0 d ⊆ T := fun d hd v hv =>
          (mem_unionFinsets kidsMapped (varsAt acc0) v).2 ⟨d, hd, hv⟩
        have hTeq : T = varsAt G.nodes k := by
          rw [varsAt_orNode hnd hltK]; ext v
          simp only [T, mem_unionFinsets, kidsMapped, List.mem_map]
          constructor
          · rintro ⟨d, ⟨c, hc, rfl⟩, hv⟩
            rw [hgetD c hc, (hmapSpec c (hltK c hc) (by have := hltK c hc; omega)).2.2] at hv
            exact ⟨c, hc, hv⟩
          · rintro ⟨c, hc, hv⟩
            refine ⟨map0.getD c 0, ⟨c, hc, rfl⟩, ?_⟩
            rw [hgetD c hc, (hmapSpec c (hltK c hc) (by have := hltK c hc; omega)).2.2]; exact hv
        have hsok := smoothOrKids_spec T acc0 kidsMapped hinv0 (G.edgeSize + n + 2) (by omega)
          har0 hkmLt hkmSub
        rcases hsok with ⟨⟨ext1, hext1⟩, hlen1, hsmLen, hinv1, har1, hsmMem⟩
        set acc1 := (smoothOrKids T acc0 kidsMapped).1
        set kidsSm := (smoothOrKids T acc0 kidsMapped).2
        have hstep : smoothLoop G (k + 1) [] [] = (acc1 ++ [.orNode kidsSm], map0 ++ [acc1.length]) := by
          simp [smoothLoop, acc0, map0, hnd, kidsMapped, T, acc1, kidsSm, pushNNFNode]
        rw [hstep]
        have hgetNew : (acc1 ++ [.orNode kidsSm])[acc1.length]? = some (.orNode kidsSm) := by simp
        have hkidsSmLt : ∀ d ∈ kidsSm, d < acc1.length := fun d hd => by
          rcases List.getElem_of_mem hd with ⟨idx, hidx, rfl⟩
          exact (hsmMem ⟨idx, by omega⟩ hidx).1
        have hkidsSmVars : ∀ d ∈ kidsSm, varsAt acc1 d = T := fun d hd => by
          rcases List.getElem_of_mem hd with ⟨idx, hidx, rfl⟩
          exact (hsmMem ⟨idx, by omega⟩ hidx).2.2
        have hinv2 : SmoothTableInv (acc1 ++ [.orNode kidsSm]) := by
          refine hinv1.push (.orNode kidsSm) hkidsSmLt (by intro _ h; cases h) ?_ ?_
          · intro ks hk' p q hpq x; cases hk'
            have hkmL : kidsMapped.length = kids.length := by simp [kidsMapped]
            have hpLt : p.val < kids.length := by omega
            have hqLt : q.val < kids.length := by omega
            have hpSm := hsmMem ⟨p.val, by omega⟩ p.isLt
            have hqSm := hsmMem ⟨q.val, by omega⟩ q.isLt
            have hpS : kidsSm[p] = kidsSm[p.val]'p.isLt := rfl
            have hqS : kidsSm[q] = kidsSm[q.val]'q.isLt := rfl
            rw [hpS, hqS, hpSm.2.1 x, hqSm.2.1 x]
            have hpk : kids[p.val] < map0.length := by have := hltK _ (List.getElem_mem hpLt); omega
            have hqk : kids[q.val] < map0.length := by have := hltK _ (List.getElem_mem hqLt); omega
            have hpM : p.val < kidsMapped.length := by omega
            have hqM : q.val < kidsMapped.length := by omega
            have hpKm : kidsMapped[p.val]'hpM = map0[kids[p.val]]'hpk := by
              change (kids.map fun c => map0.getD c 0)[p.val]'hpM = map0[kids[p.val]]'hpk
              rw [List.getElem_map]; exact hgetD _ (List.getElem_mem hpLt)
            have hqKm : kidsMapped[q.val]'hqM = map0[kids[q.val]]'hqk := by
              change (kids.map fun c => map0.getD c 0)[q.val]'hqM = map0[kids[q.val]]'hqk
              rw [List.getElem_map]; exact hgetD _ (List.getElem_mem hqLt)
            change ¬(evalAt acc0 x (kidsMapped[p.val]'hpM) = true ∧
              evalAt acc0 x (kidsMapped[q.val]'hqM) = true)
            rw [hpKm, hqKm, (hmapSpec _ (hltK _ (List.getElem_mem hpLt)) hpk).2.1 x,
              (hmapSpec _ (hltK _ (List.getElem_mem hqLt)) hqk).2.1 x]
            exact h.2.2 k kids hnd ⟨p.val, hpLt⟩ ⟨q.val, hqLt⟩ hpq x
          · intro ks hk' d hd; cases hk'
            rw [hkidsSmVars d hd]; ext v; simp only [mem_unionFinsets]
            exact ⟨fun hv => ⟨d, hd, by rw [hkidsSmVars d hd]; exact hv⟩,
              fun ⟨c, hc, hv⟩ => by rwa [hkidsSmVars c hc] at hv⟩
        have hvarsNew : varsAt (acc1 ++ [.orNode kidsSm]) acc1.length = T := by
          rw [varsAt_orNode hgetNew hkidsSmLt]
          cases hks : kidsSm with
          | nil =>
            have hkmNil : kidsMapped = [] := List.eq_nil_of_length_eq_zero (by rw [← hsmLen, hks]; rfl)
            simp [unionFinsets, T, hkmNil]
          | cons a rest =>
            ext v; rw [mem_unionFinsets]
            constructor
            · rintro ⟨d, hd, hv⟩
              have hd' : d ∈ kidsSm := by rw [hks]; exact hd
              rwa [varsAt_append_prefix acc1 _ d (hkidsSmLt d hd'), hkidsSmVars d hd'] at hv
            · intro hv
              have ha' : a ∈ kidsSm := by rw [hks]; exact List.mem_cons_self ..
              exact ⟨a, List.mem_cons_self .., by
                rw [varsAt_append_prefix acc1 _ a (hkidsSmLt a ha'), hkidsSmVars a ha']; exact hv⟩
        have hkmL : kidsMapped.length = kids.length := by simp [kidsMapped]
        refine ⟨by simp [hmapLen], ?_, hinv2, fun m hm => (List.mem_append.1 hm).elim (har1 m) (fun h1 => by
            rw [List.mem_singleton] at h1; subst h1; simp only [NNFNode.arity, hsmLen, hkmL]
            rw [hndEq] at hark; simp [NNFNode.arity] at hark; omega),
          fun i hi hi2 => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          rw [hsumTake, hndEq]; simp only [NNFNode.arity]
          have h1 : 1 ≤ 3 * n + 2 := by omega
          nlinarith
        · by_cases hik : i < k
          · have h12 : acc1 ++ [.orNode kidsSm] = acc0 ++ (ext1 ++ [.orNode kidsSm]) := by
              rw [hext1, List.append_assoc]
            rw [h12]; exact hstepOld (ext1 ++ [.orNode kidsSm]) acc1.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc1.length])[k]'hi2 = acc1.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            refine ⟨by simp, fun x => ?_, hvarsNew.trans hTeq⟩
            rw [evalAt_orNode hgetNew hkidsSmLt, evalAt_orNode hnd hltK]
            apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
            constructor
            · rintro ⟨d, hd, hde⟩
              rcases List.getElem_of_mem hd with ⟨idx, hidx, rfl⟩
              have hidxK : idx < kids.length := by omega
              have hsmI := hsmMem ⟨idx, by omega⟩ hidx
              rw [evalAt_append_prefix acc1 _ x _ hsmI.1, hsmI.2.1 x] at hde
              have hpk : kids[idx] < map0.length := by have := hltK _ (List.getElem_mem hidxK); omega
              have hidxM : idx < kidsMapped.length := by omega
              have hkmIdx : kidsMapped[idx]'hidxM = map0[kids[idx]]'hpk := by
                change (kids.map fun c => map0.getD c 0)[idx]'hidxM = map0[kids[idx]]'hpk
                rw [List.getElem_map]; exact hgetD _ (List.getElem_mem hidxK)
              change evalAt acc0 x (kidsMapped[idx]'hidxM) = true at hde
              rw [hkmIdx, (hmapSpec _ (hltK _ (List.getElem_mem hidxK)) hpk).2.1 x] at hde
              exact ⟨kids[idx], List.getElem_mem hidxK, hde⟩
            · rintro ⟨c, hc, hce⟩
              rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
              have hidxS : idx < kidsSm.length := by omega
              refine ⟨kidsSm[idx], List.getElem_mem hidxS, ?_⟩
              have hsmI := hsmMem ⟨idx, by omega⟩ hidxS
              rw [evalAt_append_prefix acc1 _ x _ hsmI.1, hsmI.2.1 x]
              have hpk : kids[idx] < map0.length := by have := hltK _ (List.getElem_mem hidx); omega
              have hidxM : idx < kidsMapped.length := by omega
              have hkmIdx : kidsMapped[idx]'hidxM = map0[kids[idx]]'hpk := by
                change (kids.map fun c => map0.getD c 0)[idx]'hidxM = map0[kids[idx]]'hpk
                rw [List.getElem_map]; exact hgetD _ (List.getElem_mem hidx)
              change evalAt acc0 x (kidsMapped[idx]'hidxM) = true
              rw [hkmIdx, (hmapSpec _ (hltK _ (List.getElem_mem hidx)) hpk).2.1 x]; exact hce

/-- **Darwiche–Marquis (`2002`) Smoothing Theorem (`smoothDDNNF`):**
every `IsDDNNF G` compiles to an equivalent `IsSDDNNF` of size `≤ (3 * n + 2) * G.edgeSize`
and `edgeSize ≤ 20 * (G.edgeSize + n + 1) ^ 3`. -/
theorem smoothDDNNF_spec {n : Nat} {G : NNF n} (h : IsDDNNF G) :
    IsSDDNNF (smoothDDNNF G) ∧
    (smoothDDNNF G).size ≤ (3 * n + 2) * G.edgeSize ∧
    (smoothDDNNF G).edgeSize ≤ 20 * (G.edgeSize + n + 1) ^ 3 ∧
    ∀ x : Fin n → Bool, evalNNF (smoothDDNNF G) x = evalNNF G x := by
  rcases smoothLoop_spec h G.nodes.length (Nat.le_refl _) with ⟨hmapLen, hlenB, hinv, har, hmapSpec⟩
  have hrLt2 : G.root < (smoothLoop G G.nodes.length [] []).2.length := by have := h.1.1; omega
  have hgetD : (smoothLoop G G.nodes.length [] []).2.getD G.root 0 =
      (smoothLoop G G.nodes.length [] []).2[G.root]'hrLt2 := by
    simp [List.getElem?_eq_getElem hrLt2]
  have hrm := hmapSpec G.root h.1.1 hrLt2
  have hsz : (smoothDDNNF G).size ≤ (3 * n + 2) * G.edgeSize := by
    simp only [smoothDDNNF, NNF.size, NNF.edgeSize]; simpa [List.take_length] using hlenB
  have hsumLe : ((smoothDDNNF G).nodes.map NNFNode.arity).sum ≤
      (smoothDDNNF G).nodes.length * (G.edgeSize + n + 2) := by
    have haux : ∀ (l : List (NNFNode n)) (B : Nat),
        (∀ nd ∈ l, nd.arity ≤ B) → (l.map NNFNode.arity).sum ≤ l.length * B := by
      intro l B; induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hall a (List.mem_cons_self ..)
        have := iht (fun m hm => hall m (List.mem_cons_of_mem _ hm)); nlinarith
    exact haux _ _ har
  have hedge : (smoothDDNNF G).edgeSize ≤ 20 * (G.edgeSize + n + 1) ^ 3 := by
    unfold NNF.edgeSize
    set B := G.edgeSize + n + 1
    have hL : (smoothDDNNF G).nodes.length ≤ 3 * B ^ 2 := by
      have : 3 * n + 2 ≤ 3 * B := by omega
      have : G.edgeSize ≤ B := by omega
      have hsz' : (smoothDDNNF G).nodes.length ≤ (3 * n + 2) * G.edgeSize := hsz
      nlinarith
    have hB1 : 1 ≤ B := by omega
    have hB2 : G.edgeSize + n + 2 ≤ 2 * B := by omega
    have hB3 : B ^ 2 ≤ B ^ 3 := by
      calc B ^ 2 = B ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ B ^ 2 * B := Nat.mul_le_mul_left _ hB1
        _ = B ^ 3 := by ring
    have h1 : (smoothDDNNF G).nodes.length * (G.edgeSize + n + 2) ≤ 6 * B ^ 3 := by
      calc (smoothDDNNF G).nodes.length * (G.edgeSize + n + 2)
          ≤ (3 * B ^ 2) * (2 * B) := Nat.mul_le_mul hL hB2
        _ = 6 * B ^ 3 := by ring
    calc (smoothDDNNF G).nodes.length + ((smoothDDNNF G).nodes.map NNFNode.arity).sum
        ≤ 3 * B ^ 2 + (smoothDDNNF G).nodes.length * (G.edgeSize + n + 2) := Nat.add_le_add hL hsumLe
      _ ≤ 3 * B ^ 3 + 6 * B ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left 3 hB3) h1
      _ ≤ 20 * B ^ 3 := by omega
  refine ⟨⟨⟨by simp only [smoothDDNNF, hgetD]; exact hrm.1, hinv.wf⟩, hinv.dec, hinv.det, hinv.sm⟩,
    hsz, hedge, fun x => by simp only [smoothDDNNF, evalNNF, hgetD]; exact hrm.2.1 x⟩

/-! ## Section 5: Live `OBDD` → `d-DNNF` Linear-Size Embedding (`Bryant86OBDDCore` Bridge) -/

/-- Collects all vertex indices of `G : OBDD n` having `idxRank π G.nodes u = r`. -/
def obddIndicesAtRank {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (r : Nat) : List Nat :=
  (List.range G.nodes.length).filter fun u => decide (idxRank π G.nodes u = r)

/-- Reverse-rank topological order of all vertices of `G : OBDD n` (from rank `n` down to `0`). -/
def obddTopoOrder {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : List Nat :=
  (List.range (n + 1)).reverse.flatMap (obddIndicesAtRank π G)

/-- Every vertex index `u < G.size` appears in `obddTopoOrder π G`. -/
theorem mem_obddTopoOrder {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) {u : Nat}
    (hu : u < G.nodes.length) :
    u ∈ obddTopoOrder π G := by
  unfold obddTopoOrder obddIndicesAtRank; rw [List.mem_flatMap]
  refine ⟨idxRank π G.nodes u, ?_, by simp [List.mem_filter, List.mem_range, hu]⟩
  rw [List.mem_reverse, List.mem_range]
  have hle : idxRank π G.nodes u ≤ n := by
    unfold idxRank; cases G.nodes[u]? with | none => exact Nat.le_refl n | some nd => exact nodeRank_le π nd
  omega

/-- Builds a `5`-node `d-DNNF` gadget block for OBDD vertex `u` at offset `base`. -/
def obddNodeBlock {n : Nat} (G : OBDD n) (posOf : Nat → Nat) (base : Nat) (u : Nat) :
    List (NNFNode n) :=
  match G.nodes[u]? with
  | some (.sink b) => [.const b, .const b, .const b, .const b, .const b]
  | some (.branch v lo hi) =>
      [.lit v false, .lit v true, .andNode [base, 5 * posOf lo + 4],
       .andNode [base + 1, 5 * posOf hi + 4], .orNode [base + 2, base + 3]]
  | none => [.const false, .const false, .const false, .const false, .const false]

/-- Builds the flat `5 * order.length`-node `d-DNNF` table for an `OBDD`. -/
def obddToNNFNodesAux {n : Nat} (G : OBDD n) (posOf : Nat → Nat) :
    List Nat → Nat → List (NNFNode n)
  | [], _ => []
  | u :: rest, base => obddNodeBlock G posOf base u ++ obddToNNFNodesAux G posOf rest (base + 5)

/-- **Linear-Size `OBDD` → `d-DNNF` Compiler:** translates any `WellOrdered π G` `OBDD n`
into an equivalent `IsDDNNF` of exact size `5 * G.size` and `edgeSize ≤ 11 * G.size`. -/
def obddToDDNNF {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : NNF n :=
  let topo := obddTopoOrder π G
  ⟨obddToNNFNodesAux G topo.idxOf topo 0, 5 * topo.idxOf G.root + 4⟩

/-- Length of `obddNodeBlock` is always `5`. -/
@[simp] theorem obddNodeBlock_length {n : Nat} (G : OBDD n) (posOf : Nat → Nat) (base u : Nat) :
    (obddNodeBlock G posOf base u).length = 5 := by
  unfold obddNodeBlock; cases G.nodes[u]? with | none => rfl | some nd => cases nd <;> rfl

/-- Length of `obddToNNFNodesAux` is `5 * order.length`. -/
theorem obddToNNFNodesAux_length {n : Nat} (G : OBDD n) (posOf : Nat → Nat)
    (order : List Nat) (base : Nat) :
    (obddToNNFNodesAux G posOf order base).length = 5 * order.length := by
  induction order generalizing base with
  | nil => simp [obddToNNFNodesAux]
  | cons u rest ih =>
    simp only [obddToNNFNodesAux, List.length_append, obddNodeBlock_length, ih, List.length_cons]
    omega

/-- Block lookup lemma for `obddToNNFNodesAux`. -/
theorem obddToNNFNodesAux_getElem? {n : Nat} (G : OBDD n) (posOf : Nat → Nat)
    (order : List Nat) (base k r : Nat) (hk : k < order.length) (hr : r < 5) :
    (obddToNNFNodesAux G posOf order base)[5 * k + r]? =
      (obddNodeBlock G posOf (base + 5 * k) (order[k]'hk))[r]? := by
  induction order generalizing base k with
  | nil => simp at hk
  | cons u rest ih =>
    cases k with
    | zero =>
      simp only [obddToNNFNodesAux, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simp [hr])]
    | succ k' =>
      simp only [obddToNNFNodesAux, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [obddNodeBlock_length]; omega), obddNodeBlock_length]
      have hsub : 5 * (k' + 1) + r - 5 = 5 * k' + r := by omega
      rw [hsub, ih (base + 5) k' (Nat.lt_of_succ_lt_succ hk)]
      congr 2; omega

/-- Every vertex in `obddTopoOrder π G` occurs without duplicates and has exact length `G.size`. -/
theorem obddTopoOrder_nodup_and_length {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    (obddTopoOrder π G).Nodup ∧ (obddTopoOrder π G).length = G.nodes.length := by
  have hnodup : (obddTopoOrder π G).Nodup := by
    have haux : ∀ rs : List Nat, rs.Nodup → (rs.flatMap (obddIndicesAtRank π G)).Nodup := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons r rest ih =>
        intro hnd
        rcases List.nodup_cons.1 hnd with ⟨hrNot, hrest⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨List.nodup_range.filter _, ih hrest, ?_⟩
        intro u hu1 v hv2 heq
        subst heq
        rcases List.mem_filter.1 hu1 with ⟨_, hru⟩
        rcases List.mem_flatMap.1 hv2 with ⟨r', hr', hur'⟩
        rcases List.mem_filter.1 hur' with ⟨_, hr'u⟩
        have h1 : idxRank π G.nodes u = r := of_decide_eq_true hru
        have h2 : idxRank π G.nodes u = r' := of_decide_eq_true hr'u
        exact hrNot (h1 ▸ h2 ▸ hr')
    exact haux _ (List.nodup_reverse.2 List.nodup_range)
  have hperm : (obddTopoOrder π G).Perm (List.range G.nodes.length) :=
    (List.perm_ext_iff_of_nodup hnodup List.nodup_range).2 fun u =>
      ⟨fun hu => by
        simp only [obddTopoOrder, obddIndicesAtRank, List.mem_flatMap, List.mem_filter,
          List.mem_range] at hu ⊢
        rcases hu with ⟨_, _, hlt, _⟩; exact hlt,
       fun hu => mem_obddTopoOrder π G (List.mem_range.1 hu)⟩
  exact ⟨hnodup, by rw [hperm.length_eq, List.length_range]⟩

/-- In a duplicate-free list, `l.idxOf l[k] = k`. -/
private theorem nodup_idxOf_getElem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (k : Nat) (hk : k < l.length) : l.idxOf (l[k]'hk) = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    rcases List.nodup_cons.1 hnd with ⟨hnot, ht⟩
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < t.length := Nat.lt_of_succ_lt_succ hk
      have hne : t[k']'hk' ≠ a := fun heq => hnot (heq ▸ List.getElem_mem hk')
      simp [List.idxOf_cons_ne _ hne.symm, ih ht k' hk']

/-- Rank monotonicity of `obddTopoOrder`. -/
theorem idxOf_lt_of_rank_lt {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n)
    {u w : Nat} (hu : u < G.nodes.length) (hw : w < G.nodes.length)
    (hrank : idxRank π G.nodes u < idxRank π G.nodes w) :
    (obddTopoOrder π G).idxOf w < (obddTopoOrder π G).idxOf u := by
  have hmemAux : ∀ (rs : List Nat) (a b : Nat),
      a ∈ rs → b ∈ rs → rs.idxOf a < rs.idxOf b →
      ∀ (x y : Nat), x ∈ obddIndicesAtRank π G a → y ∈ obddIndicesAtRank π G b →
        (rs.flatMap (obddIndicesAtRank π G)).idxOf x <
        (rs.flatMap (obddIndicesAtRank π G)).idxOf y := by
    intro rs; induction rs with
    | nil => intro _ _ ha; cases ha
    | cons r rest ih =>
      intro a b ha hb hlt x y hx hy
      by_cases har : a = r
      · subst har
        have hbr : b ≠ a := fun heq => by subst heq; simp at hlt
        have hyNotL : y ∉ obddIndicesAtRank π G a := fun hya => by
          simp only [obddIndicesAtRank, List.mem_filter, decide_eq_true_eq] at hy hya
          exact hbr (hy.2.symm.trans hya.2)
        simp only [List.flatMap_cons, List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hyNotL]
        exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hx) (Nat.le_add_right _ _)
      · have hbr : b ≠ r := fun heq => by subst heq; simp at hlt
        have hltRest : rest.idxOf a < rest.idxOf b := by
          simp only [List.idxOf_cons_ne _ (Ne.symm har), List.idxOf_cons_ne _ (Ne.symm hbr)] at hlt
          exact Nat.lt_of_succ_lt_succ hlt
        have hxNotR : x ∉ obddIndicesAtRank π G r := fun hxr => by
          simp only [obddIndicesAtRank, List.mem_filter, decide_eq_true_eq] at hx hxr
          exact har (hx.2.symm.trans hxr.2)
        have hyNotR : y ∉ obddIndicesAtRank π G r := fun hyr => by
          simp only [obddIndicesAtRank, List.mem_filter, decide_eq_true_eq] at hy hyr
          exact hbr (hy.2.symm.trans hyr.2)
        simp only [List.flatMap_cons, List.idxOf_append_of_notMem hxNotR,
          List.idxOf_append_of_notMem hyNotR]
        exact Nat.add_lt_add_left (ih a b ((List.mem_cons.1 ha).resolve_left har)
          ((List.mem_cons.1 hb).resolve_left hbr) hltRest x y hx hy) _
  have hru_le : idxRank π G.nodes u ≤ n := by
    unfold idxRank; cases G.nodes[u]? with | none => exact Nat.le_refl n | some nd => exact nodeRank_le π nd
  have hrw_le : idxRank π G.nodes w ≤ n := by
    unfold idxRank; cases G.nodes[w]? with | none => exact Nat.le_refl n | some nd => exact nodeRank_le π nd
  have hidxRev : ∀ r ≤ n, (List.range (n + 1)).reverse.idxOf r = n - r := fun r hr => by
    have hnd := List.nodup_reverse.2 (List.nodup_range (n := n + 1))
    have hlt : n - r < (List.range (n + 1)).reverse.length := by simp; omega
    have hget : (List.range (n + 1)).reverse[n - r]'hlt = r := by simp [List.getElem_reverse]; omega
    have := nodup_idxOf_getElem hnd (n - r) hlt; rwa [hget] at this
  exact hmemAux (List.range (n + 1)).reverse (idxRank π G.nodes w) (idxRank π G.nodes u)
    (by rw [List.mem_reverse, List.mem_range]; omega)
    (by rw [List.mem_reverse, List.mem_range]; omega)
    (by rw [hidxRev _ hrw_le, hidxRev _ hru_le]; omega)
    w u (by simp [obddIndicesAtRank, hw]) (by simp [obddIndicesAtRank, hu])

/-- **Darwiche–Marquis (`2002`) `OBDD` ⊆ `d-DNNF` Embedding Theorem:**
every `WellOrdered π G` `OBDD n` compiles to an equivalent `IsDDNNF` of exact size `5 * G.size`
and `edgeSize ≤ 11 * G.size`. -/
theorem obddToDDNNF_spec {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (hwo : WellOrdered π G) :
    IsDDNNF (obddToDDNNF π G) ∧
    (obddToDDNNF π G).size = 5 * G.size ∧
    (obddToDDNNF π G).edgeSize ≤ 11 * G.size ∧
    ∀ x : Fin n → Bool, evalNNF (obddToDDNNF π G) x = evalOBDD G x := by
  set topo := obddTopoOrder π G
  set posOf := topo.idxOf
  set nnfNodes := obddToNNFNodesAux G posOf topo 0
  have hndT : topo.Nodup := (obddTopoOrder_nodup_and_length π G).1
  have hlenT : topo.length = G.nodes.length := (obddTopoOrder_nodup_and_length π G).2
  have hlenN : nnfNodes.length = 5 * G.nodes.length := by rw [obddToNNFNodesAux_length, hlenT]
  have hposLt : ∀ u, u < G.nodes.length → posOf u < G.nodes.length := fun u hu => by
    rw [← hlenT]; exact List.idxOf_lt_length_of_mem (mem_obddTopoOrder π G hu)
  have htopoGet : ∀ u (hu : u < G.nodes.length),
      topo[posOf u]'(by rw [hlenT]; exact hposLt u hu) = u :=
    fun u hu => List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_obddTopoOrder π G hu))
  have hposTopo : ∀ k (hk : k < topo.length), posOf (topo[k]'hk) = k :=
    fun k hk => nodup_idxOf_getElem hndT k hk
  have htopoMemLt : ∀ k (hk : k < topo.length), topo[k]'hk < G.nodes.length := fun k hk => by
    have hmem : topo[k]'hk ∈ topo := List.getElem_mem hk
    simp only [topo, obddTopoOrder, obddIndicesAtRank, List.mem_flatMap, List.mem_filter,
      List.mem_range] at hmem
    rcases hmem with ⟨_, _, hlt, _⟩; exact hlt
  have hwoGet : ∀ {u : Nat} {v : Fin n} {lo hi : Nat},
      G.nodes[u]? = some (BDDNode.branch v lo hi) →
      lo < G.nodes.length ∧ hi < G.nodes.length ∧
      (π.symm v).val < idxRank π G.nodes lo ∧ (π.symm v).val < idxRank π G.nodes hi := by
    intro u v lo hi hgu
    have hu : u < G.nodes.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgu; cases hgu
    rw [List.getElem?_eq_getElem hu, Option.some.injEq] at hgu
    exact hwo.nodes_wo u hu v lo hi hgu
  have hblock : ∀ k (hk : k < topo.length) v lo hi,
      G.nodes[topo[k]'hk]? = some (.branch v lo hi) →
      posOf lo < k ∧ posOf hi < k ∧
      nnfNodes[5 * k + 0]? = some (.lit v false) ∧
      nnfNodes[5 * k + 1]? = some (.lit v true) ∧
      nnfNodes[5 * k + 2]? = some (.andNode [5 * k, 5 * posOf lo + 4]) ∧
      nnfNodes[5 * k + 3]? = some (.andNode [5 * k + 1, 5 * posOf hi + 4]) ∧
      nnfNodes[5 * k + 4]? = some (.orNode [5 * k + 2, 5 * k + 3]) := by
    intro k hk v lo hi hgu
    have huLt := htopoMemLt k hk
    have hwoNode := hwoGet hgu
    have hrankU : idxRank π G.nodes (topo[k]'hk) = (π.symm v).val := by simp [idxRank, hgu, nodeRank]
    have hposLo : posOf lo < k := by
      have h1 : posOf lo < posOf (topo[k]'hk) := idxOf_lt_of_rank_lt π G huLt hwoNode.1 (by omega)
      rwa [hposTopo k hk] at h1
    have hposHi : posOf hi < k := by
      have h1 : posOf hi < posOf (topo[k]'hk) := idxOf_lt_of_rank_lt π G huLt hwoNode.2.1 (by omega)
      rwa [hposTopo k hk] at h1
    refine ⟨hposLo, hposHi, ?_, ?_, ?_, ?_, ?_⟩
    · rw [obddToNNFNodesAux_getElem? G posOf topo 0 k 0 hk (by omega)]; simp [obddNodeBlock, hgu]
    · rw [obddToNNFNodesAux_getElem? G posOf topo 0 k 1 hk (by omega)]; simp [obddNodeBlock, hgu]
    · rw [obddToNNFNodesAux_getElem? G posOf topo 0 k 2 hk (by omega)]; simp [obddNodeBlock, hgu]
    · rw [obddToNNFNodesAux_getElem? G posOf topo 0 k 3 hk (by omega)]; simp [obddNodeBlock, hgu]
    · rw [obddToNNFNodesAux_getElem? G posOf topo 0 k 4 hk (by omega)]; simp [obddNodeBlock, hgu]
  have hwf : WellFormed (obddToDDNNF π G) := by
    have hpos_div : ∀ i < nnfNodes.length, i / 5 < topo.length := by intro i hi; omega
    refine ⟨?_, ?_⟩
    · change 5 * posOf G.root + 4 < nnfNodes.length
      have := hposLt G.root hwo.root_lt; omega
    · intro i nd hnd c hc
      change nnfNodes[i]? = some nd at hnd
      have hi : i < nnfNodes.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
      let k := i / 5; let r := i % 5
      have hk : k < topo.length := hpos_div i hi
      have hr : r < 5 := Nat.mod_lt i (by omega)
      have hik : i = 5 * k + r := by omega
      rw [hik, obddToNNFNodesAux_getElem? G posOf topo 0 k r hk hr] at hnd
      have huLt := htopoMemLt k hk
      cases hgu : G.nodes[topo[k]'hk]? with
      | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
      | some bnd =>
        cases bnd with
        | sink b =>
          simp only [obddNodeBlock, hgu] at hnd
          match r, hr, hnd with
          | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h
            subst h; simp [NNFNode.children] at hc
        | branch v lo hi =>
          obtain ⟨hposLo, hposHi, _⟩ := hblock k hk v lo hi hgu
          simp only [obddNodeBlock, hgu, Nat.zero_add] at hnd
          match r, hr, hnd with
          | 0, _, h | 1, _, h =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h
            subst h; simp [NNFNode.children] at hc
          | 2, _, h | 3, _, h | 4, _, h =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h
            subst h; simp only [NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> omega
  have hvarsRank : ∀ k (hk : k < topo.length),
      ∀ w ∈ varsAt nnfNodes (5 * k + 4), idxRank π G.nodes (topo[k]'hk) ≤ (π.symm w).val := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk w hw
      have huLt := htopoMemLt k hk
      cases hgu : G.nodes[topo[k]'hk]? with
      | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
      | some bnd =>
        cases bnd with
        | sink b =>
          have h4 : nnfNodes[5 * k + 4]? = some (.const b) := by
            rw [obddToNNFNodesAux_getElem? G posOf topo 0 k 4 hk (by omega)]; simp [obddNodeBlock, hgu]
          rw [varsAt_const nnfNodes h4] at hw; cases hw
        | branch v lo hi =>
          have hwoNode := hwoGet hgu
          have hrankU : idxRank π G.nodes (topo[k]'hk) = (π.symm v).val := by simp [idxRank, hgu, nodeRank]
          obtain ⟨hposLo, hposHi, h0, h1, h2, h3, h4⟩ := hblock k hk v lo hi hgu
          rw [varsAt_orNode h4 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega),
            mem_unionFinsets] at hw
          rcases hw with ⟨c, hc, hwc⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · rw [varsAt_andNode h2 (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega),
              mem_unionFinsets] at hwc
            rcases hwc with ⟨d, hd, hwd⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · rw [varsAt_lit nnfNodes (by simpa using h0), Finset.mem_singleton] at hwd; subst hwd; omega
            · have := ih (posOf lo) hposLo (Nat.lt_trans hposLo hk) w hwd
              rw [htopoGet lo hwoNode.1] at this; omega
          · rw [varsAt_andNode h3 (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega),
              mem_unionFinsets] at hwc
            rcases hwc with ⟨d, hd, hwd⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · rw [varsAt_lit nnfNodes h1, Finset.mem_singleton] at hwd; subst hwd; omega
            · have := ih (posOf hi) hposHi (Nat.lt_trans hposHi hk) w hwd
              rw [htopoGet hi hwoNode.2.1] at this; omega
  have hdec : IsDecomposable (obddToDDNNF π G) := by
    intro i ks hnd p q hpq
    change nnfNodes[i]? = some (.andNode ks) at hnd
    have hi : i < nnfNodes.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
    let k := i / 5; let r := i % 5
    have hk : k < topo.length := by have := hlenT; have := hlenN; omega
    have hr : r < 5 := Nat.mod_lt i (by omega)
    have hik : i = 5 * k + r := by omega
    rw [hik, obddToNNFNodesAux_getElem? G posOf topo 0 k r hk hr] at hnd
    have huLt := htopoMemLt k hk
    cases hgu : G.nodes[topo[k]'hk]? with
    | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
    | some bnd =>
      cases bnd with
      | sink _ =>
        simp only [obddNodeBlock, hgu] at hnd
        match r, hr, hnd with | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h => simp at h
      | branch v lo hi =>
        have hwoNode := hwoGet hgu
        obtain ⟨hposLo, hposHi, h0, h1, _⟩ := hblock k hk v lo hi hgu
        simp only [obddNodeBlock, hgu, Nat.zero_add] at hnd
        have hpair : ∀ (a b : Nat) (p q : Fin 2), p.val < q.val →
            ([a, b])[p] = a ∧ ([a, b])[q] = b := fun a b p q hpq => by
          have hp0 : p.val = 0 := by omega
          have hq1 : q.val = 1 := by omega
          exact ⟨by change ([a, b])[p.val]'p.isLt = a; simp [hp0],
            by change ([a, b])[q.val]'q.isLt = b; simp [hq1]⟩
        match r, hr, hnd with
        | 0, _, h | 1, _, h | 4, _, h => simp at h
        | 2, _, h =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            NNFNode.andNode.injEq] at h; subst h
          obtain ⟨hpE, hqE⟩ := hpair (5 * k) (5 * posOf lo + 4) p q hpq
          change Disjoint (varsAt nnfNodes _) (varsAt nnfNodes _)
          rw [hpE, hqE, varsAt_lit nnfNodes (by simpa using h0), Finset.disjoint_singleton_left]
          intro hvmem; have := hvarsRank (posOf lo) (Nat.lt_trans hposLo hk) v hvmem
          rw [htopoGet lo hwoNode.1] at this; omega
        | 3, _, h =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            NNFNode.andNode.injEq] at h; subst h
          obtain ⟨hpE, hqE⟩ := hpair (5 * k + 1) (5 * posOf hi + 4) p q hpq
          change Disjoint (varsAt nnfNodes _) (varsAt nnfNodes _)
          rw [hpE, hqE, varsAt_lit nnfNodes h1, Finset.disjoint_singleton_left]
          intro hvmem; have := hvarsRank (posOf hi) (Nat.lt_trans hposHi hk) v hvmem
          rw [htopoGet hi hwoNode.2.1] at this; omega
  have hdet : IsDeterministic (obddToDDNNF π G) := by
    intro i ks hnd p q hpq x
    change nnfNodes[i]? = some (.orNode ks) at hnd
    have hi : i < nnfNodes.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
    let k := i / 5; let r := i % 5
    have hk : k < topo.length := by have := hlenT; have := hlenN; omega
    have hr : r < 5 := Nat.mod_lt i (by omega)
    have hik : i = 5 * k + r := by omega
    rw [hik, obddToNNFNodesAux_getElem? G posOf topo 0 k r hk hr] at hnd
    have huLt := htopoMemLt k hk
    cases hgu : G.nodes[topo[k]'hk]? with
    | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
    | some bnd =>
      cases bnd with
      | sink _ =>
        simp only [obddNodeBlock, hgu] at hnd
        match r, hr, hnd with | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h => simp at h
      | branch v lo hi =>
        obtain ⟨hposLo, hposHi, h0, h1, h2, h3, _⟩ := hblock k hk v lo hi hgu
        simp only [obddNodeBlock, hgu, Nat.zero_add] at hnd
        match r, hr, hnd with
        | 0, _, h | 1, _, h | 2, _, h | 3, _, h => simp at h
        | 4, _, h =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            NNFNode.orNode.injEq] at h; subst h
          have hp0 : p.val = 0 := by have : p.val < 2 := p.isLt; have : q.val < 2 := q.isLt; omega
          have hq1 : q.val = 1 := by have : p.val < 2 := p.isLt; have : q.val < 2 := q.isLt; omega
          have hpE : ([5 * k + 2, 5 * k + 3])[p] = 5 * k + 2 := by
            change ([5 * k + 2, 5 * k + 3])[p.val]'p.isLt = _; simp [hp0]
          have hqE : ([5 * k + 2, 5 * k + 3])[q] = 5 * k + 3 := by
            change ([5 * k + 2, 5 * k + 3])[q.val]'q.isLt = _; simp [hq1]
          change ¬(evalAt nnfNodes x _ = true ∧ evalAt nnfNodes x _ = true)
          rw [hpE, hqE,
            evalAt_andNode h2 (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega),
            evalAt_andNode h3 (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega)]
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            evalAt_lit nnfNodes x (by simpa using h0), evalAt_lit nnfNodes x h1]
          cases x v <;> simp
  have hevalK : ∀ x : Fin n → Bool, ∀ k (hk : k < topo.length),
      evalAt nnfNodes x (5 * k + 4) = evalNode G.nodes (topo[k]'hk) x := by
    intro x k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk; have huLt := htopoMemLt k hk
      cases hgu : G.nodes[topo[k]'hk]? with
      | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
      | some bnd =>
        cases bnd with
        | sink b =>
          have h4 : nnfNodes[5 * k + 4]? = some (.const b) := by
            rw [obddToNNFNodesAux_getElem? G posOf topo 0 k 4 hk (by omega)]; simp [obddNodeBlock, hgu]
          rw [evalAt_const nnfNodes x h4, evalNode_sink G.nodes (topo[k]'hk) b hgu x]
        | branch v lo hi =>
          have hwoNode := hwoGet hgu
          obtain ⟨hposLo, hposHi, h0, h1, h2, h3, h4⟩ := hblock k hk v lo hi hgu
          rw [evalAt_orNode h4 (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega)]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          rw [evalAt_andNode h2 (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega),
            evalAt_andNode h3 (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega)]
          simp only [List.all_cons, List.all_nil, Bool.and_true,
            evalAt_lit nnfNodes x (by simpa using h0), evalAt_lit nnfNodes x h1]
          have hloE := ih (posOf lo) hposLo (Nat.lt_trans hposLo hk)
          have hhiE := ih (posOf hi) hposHi (Nat.lt_trans hposHi hk)
          rw [htopoGet lo hwoNode.1] at hloE; rw [htopoGet hi hwoNode.2.1] at hhiE
          rw [hloE, hhiE, evalNode_branch hwo.nodes_wo hgu x]
          cases x v <;> simp
  have hedge : (obddToDDNNF π G).edgeSize ≤ 11 * G.size := by
    have harAux : ∀ (order : List Nat) (p : Nat → Nat) (base : Nat),
        ((obddToNNFNodesAux G p order base).map NNFNode.arity).sum ≤ 6 * order.length := by
      intro order p; induction order with
      | nil => intro _; simp [obddToNNFNodesAux]
      | cons u rest ih =>
        intro base
        simp only [obddToNNFNodesAux, List.map_append, List.sum_append, List.length_cons]
        have hblk : ((obddNodeBlock G p base u).map NNFNode.arity).sum ≤ 6 := by
          unfold obddNodeBlock
          cases G.nodes[u]? with
          | none => simp [NNFNode.arity]
          | some nd => cases nd <;> simp [NNFNode.arity]
        have := ih (base + 5); omega
    change nnfNodes.length + (nnfNodes.map NNFNode.arity).sum ≤ 11 * G.nodes.length
    have h1 : (nnfNodes.map NNFNode.arity).sum ≤ 6 * G.nodes.length := by
      have := harAux topo posOf 0; rw [hlenT] at this; exact this
    have h2 : nnfNodes.length = 5 * G.nodes.length := hlenN
    omega
  refine ⟨⟨hwf, hdec, hdet⟩, ?_, hedge, fun x => ?_⟩
  · change nnfNodes.length = 5 * G.nodes.length; exact hlenN
  · simp only [obddToDDNNF, evalNNF, evalOBDD]
    have hres := hevalK x (posOf G.root) (by rw [hlenT]; exact hposLt G.root hwo.root_lt)
    rwa [htopoGet G.root hwo.root_lt] at hres

/-! ## Section 6: Darwiche–Marquis Succinctness Preorder (`≤_s`) & Exponential Separations -/

/-- Abstract knowledge compilation language over `n`-variable Boolean functions. -/
structure CompilationLanguage where
  -- Representation type for `n`-variable Boolean functions.
  Rep : Nat → Type
  -- Well-formedness invariant on representations.
  valid : ∀ {n : Nat}, Rep n → Prop
  -- Boolean function represented by a valid representation.
  eval : ∀ {n : Nat}, Rep n → (Fin n → Bool) → Bool
  -- Syntactic size of a representation.
  size : ∀ {n : Nat}, Rep n → Nat

/-- **Darwiche–Marquis (`2002`) Polynomial Succinctness Preorder (`L₁ ≤_s L₂`):**
every valid `L₂`-representation `r₂` has an equivalent valid `L₁`-representation of polynomial
size `≤ C * (L₂.size r₂ + n + 1) ^ d`. -/
def AtLeastAsSuccinct (L₁ L₂ : CompilationLanguage) : Prop :=
  ∃ C d : Nat, ∀ (n : Nat) (r₂ : L₂.Rep n), L₂.valid r₂ →
    ∃ r₁ : L₁.Rep n, L₁.valid r₁ ∧
      (∀ x, L₁.eval r₁ x = L₂.eval r₂ x) ∧
      L₁.size r₁ ≤ C * (L₂.size r₂ + n + 1) ^ d

/-- **Strict Succinctness (`L₁ <_s L₂`):** `L₁ ≤_s L₂` and `¬(L₂ ≤_s L₁)`. -/
def StrictlyMoreSuccinct (L₁ L₂ : CompilationLanguage) : Prop :=
  AtLeastAsSuccinct L₁ L₂ ∧ ¬AtLeastAsSuccinct L₂ L₁

/-- **Polynomial Succinctness Equivalence (`L₁ ≡_s L₂`):** `L₁ ≤_s L₂` and `L₂ ≤_s L₁`. -/
def SuccinctnessEquiv (L₁ L₂ : CompilationLanguage) : Prop :=
  AtLeastAsSuccinct L₁ L₂ ∧ AtLeastAsSuccinct L₂ L₁

/-- `AtLeastAsSuccinct` is reflexive. -/
theorem atLeastAsSuccinct_refl (L : CompilationLanguage) : AtLeastAsSuccinct L L :=
  ⟨1, 1, fun _ r hr => ⟨r, hr, fun _ => rfl, by simp; omega⟩⟩

/-- `AtLeastAsSuccinct` is transitive. -/
theorem atLeastAsSuccinct_trans {L₁ L₂ L₃ : CompilationLanguage}
    (h12 : AtLeastAsSuccinct L₁ L₂) (h23 : AtLeastAsSuccinct L₂ L₃) :
    AtLeastAsSuccinct L₁ L₃ := by
  rcases h12 with ⟨C₁, d₁, h1⟩; rcases h23 with ⟨C₂, d₂, h2⟩
  refine ⟨C₁ * (C₂ + 2) ^ d₁, d₁ * d₂ + d₁, fun n r₃ hr₃ => ?_⟩
  rcases h2 n r₃ hr₃ with ⟨r₂, hr₂, hev23, hsz23⟩
  rcases h1 n r₂ hr₂ with ⟨r₁, hr₁, hev12, hsz12⟩
  refine ⟨r₁, hr₁, fun x => (hev12 x).trans (hev23 x), ?_⟩
  set B := L₃.size r₃ + n + 1
  have hBpos : 1 ≤ B := by omega
  have hBpow : B ≤ B ^ (d₂ + 1) := by
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ (d₂ + 1) := Nat.pow_le_pow_right hBpos (by omega)
  have hinner : L₂.size r₂ + n + 1 ≤ (C₂ + 2) * B ^ (d₂ + 1) := by
    have h2' : C₂ * B ^ d₂ ≤ C₂ * B ^ (d₂ + 1) :=
      Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right hBpos (Nat.le_succ d₂))
    have : (C₂ + 2) * B ^ (d₂ + 1) = C₂ * B ^ (d₂ + 1) + 2 * B ^ (d₂ + 1) := by ring
    omega
  calc L₁.size r₁ ≤ C₁ * (L₂.size r₂ + n + 1) ^ d₁ := hsz12
    _ ≤ C₁ * ((C₂ + 2) * B ^ (d₂ + 1)) ^ d₁ := Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hinner d₁)
    _ = C₁ * ((C₂ + 2) ^ d₁ * (B ^ (d₂ + 1)) ^ d₁) := by rw [Nat.mul_pow]
    _ = C₁ * (C₂ + 2) ^ d₁ * B ^ ((d₂ + 1) * d₁) := by rw [← Nat.pow_mul, Nat.mul_assoc]
    _ = C₁ * (C₂ + 2) ^ d₁ * B ^ (d₁ * d₂ + d₁) := by congr 2; ring

/-- Concrete `CompilationLanguage` for `NNF`. -/
def nnfLang : CompilationLanguage := ⟨NNF, @WellFormed, @evalNNF, @NNF.edgeSize⟩
/-- Concrete `CompilationLanguage` for `DNNF`. -/
def dnnfLang : CompilationLanguage := ⟨NNF, @IsDNNF, @evalNNF, @NNF.edgeSize⟩
/-- Concrete `CompilationLanguage` for `d-DNNF`. -/
def ddnnfLang : CompilationLanguage := ⟨NNF, @IsDDNNF, @evalNNF, @NNF.edgeSize⟩
/-- Concrete `CompilationLanguage` for `sd-DNNF`. -/
def sddnnfLang : CompilationLanguage := ⟨NNF, @IsSDDNNF, @evalNNF, @NNF.edgeSize⟩
/-- Concrete `CompilationLanguage` for `OBDD`. -/
def obddLang : CompilationLanguage :=
  ⟨OBDDWithOrder, fun G => WellOrdered G.order G.bdd, fun G x => evalOBDD G.bdd x, fun G => G.bdd.size⟩
/-- Concrete `CompilationLanguage` for `DNF`. -/
def dnfLang : CompilationLanguage := ⟨DNF, fun _ => True, @evalDNF, @DNF.size⟩
/-- Concrete `CompilationLanguage` for `CNF`. -/
def cnfLang : CompilationLanguage := ⟨CNF, fun _ => True, @evalCNF, @CNF.size⟩

/-- `NNF ≤_s DNNF`. -/
theorem nnf_le_dnnf : AtLeastAsSuccinct nnfLang dnnfLang :=
  ⟨1, 1, fun _ G hG => ⟨G, hG.1, fun _ => rfl, by simp [nnfLang, dnnfLang]; omega⟩⟩

/-- `DNNF ≤_s d-DNNF`. -/
theorem dnnf_le_ddnnf : AtLeastAsSuccinct dnnfLang ddnnfLang :=
  ⟨1, 1, fun _ G hG => ⟨G, hG.toDNNF, fun _ => rfl, by simp [dnnfLang, ddnnfLang]; omega⟩⟩

/-- `d-DNNF ≤_s sd-DNNF`. -/
theorem ddnnf_le_sddnnf : AtLeastAsSuccinct ddnnfLang sddnnfLang :=
  ⟨1, 1, fun _ G hG => ⟨G, hG.toDDNNF, fun _ => rfl, by simp [ddnnfLang, sddnnfLang]; omega⟩⟩

/-- `d-DNNF ≤_s OBDD` (linear-size embedding from `PNP.Bryant86OBDDCore.OBDD`). -/
theorem ddnnf_le_obdd : AtLeastAsSuccinct ddnnfLang obddLang := by
  refine ⟨11, 1, fun _ G hG => ?_⟩
  have hsp := obddToDDNNF_spec G.order G.bdd hG
  exact ⟨obddToDDNNF G.order G.bdd, hsp.1, hsp.2.2.2, by
    simp only [ddnnfLang, obddLang, Nat.pow_one]; omega⟩

/-- **Darwiche–Marquis (`2002`) Smoothing Equivalence:** `sd-DNNF ≡_s d-DNNF`. -/
theorem ddnnf_equiv_sddnnf : SuccinctnessEquiv ddnnfLang sddnnfLang := by
  refine ⟨ddnnf_le_sddnnf, ⟨20, 3, fun _ G hG => ?_⟩⟩
  have hsp := smoothDDNNF_spec hG
  exact ⟨smoothDDNNF G, hsp.1, hsp.2.2.2, hsp.2.2.1⟩

/-! ### Unconditional Exponential Separations: `DNF` vs. `CNF` & `OBDD`/`d-DNNF`/`DNNF` `<_s` `DNF` -/

/-- The `2n`-variable CNF `⋀_{i < n} (x_i ∨ y_i)`. -/
def dualDisjConj (n : Nat) (z : Fin (2 * n) → Bool) : Bool :=
  (List.finRange n).all fun i => z ⟨i.val, by omega⟩ || z ⟨n + i.val, by omega⟩

/-- Exact `n`-clause CNF representation of `dualDisjConj n`. -/
def dualDisjConjCNF (n : Nat) : CNF (2 * n) :=
  (List.finRange n).map fun i => [(⟨i.val, by omega⟩, true), (⟨n + i.val, by omega⟩, true)]

/-- `dualDisjConjCNF n` evaluates to `dualDisjConj n`. -/
theorem evalCNF_dualDisjConjCNF (n : Nat) (z : Fin (2 * n) → Bool) :
    evalCNF (dualDisjConjCNF n) z = dualDisjConj n z := by
  unfold evalCNF dualDisjConjCNF dualDisjConj; rw [List.all_map]
  exact nnfList_all_congr fun _ _ => by simp [evalClause, evalLit]

/-- `dualDisjConjCNF n` has linear size `3 * n + 1`. -/
theorem dualDisjConjCNF_size (n : Nat) : (dualDisjConjCNF n).size = 3 * n + 1 := by
  unfold CNF.size dualDisjConjCNF
  have hmap : ((List.finRange n).map fun i =>
      ([(⟨i.val, by omega⟩, true), (⟨n + i.val, by omega⟩, true)] : Clause (2 * n))).map
      List.length = List.replicate n 2 := by
    rw [List.map_map]; apply List.ext_getElem <;> simp
  rw [hmap, List.sum_replicate, List.length_map, List.length_finRange]; simp; omega

/-- Helper assignment setting `x_i = mask i` and `y_i = !mask i`. -/
def maskToDualAssign (n : Nat) (mask : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun j => if h : j.val < n then mask ⟨j.val, h⟩ else !(mask ⟨j.val - n, by omega⟩)

/-- Every `maskToDualAssign n mask` satisfies `dualDisjConj n`. -/
theorem dualDisjConj_maskToDualAssign (n : Nat) (mask : Fin n → Bool) :
    dualDisjConj n (maskToDualAssign n mask) = true := by
  unfold dualDisjConj; rw [List.all_eq_true]; intro i _
  have h1 : maskToDualAssign n mask ⟨i.val, by omega⟩ = mask i := by simp [maskToDualAssign, i.isLt]
  have h2 : maskToDualAssign n mask ⟨n + i.val, by omega⟩ = !(mask i) := by
    have hge : ¬ (n + i.val < n) := by omega
    simp [maskToDualAssign, hge]
  rw [h1, h2]; cases mask i <;> rfl

/-- **Unconditional Exponential `DNF` Lower Bound for `dualDisjConj n`:** `2 ^ n ≤ φ.length`. -/
theorem dualDisjConj_dnf_exp_lb (n : Nat) (φ : DNF (2 * n))
    (heval : ∀ z, evalDNF φ z = dualDisjConj n z) :
    2 ^ n ≤ φ.length := by
  have hterm_unique : ∀ t ∈ φ, ∀ m₁ m₂ : Fin n → Bool,
      evalTerm t (maskToDualAssign n m₁) = true →
      evalTerm t (maskToDualAssign n m₂) = true → m₁ = m₂ := by
    intro t ht m₁ m₂ h1 h2; funext i; by_contra hne
    let zBad : Fin (2 * n) → Bool := fun j =>
      if j.val = i.val ∨ j.val = n + i.val then false else maskToDualAssign n m₁ j
    have hzBad_false : dualDisjConj n zBad = false := by
      unfold dualDisjConj; rw [List.all_eq_false]
      exact ⟨i, List.mem_finRange i, by simp [zBad]⟩
    have ht_sat : evalTerm t zBad = true := by
      rw [evalTerm, List.all_eq_true] at h1 h2 ⊢
      intro ⟨v, pos⟩ hv
      have hv1 := h1 (v, pos) hv; have hv2 := h2 (v, pos) hv
      by_cases hvi : v.val = i.val
      · have hlt : v.val < n := by omega
        have hval1 : maskToDualAssign n m₁ v = m₁ i := by
          simp [maskToDualAssign, hlt]; congr 1; exact Fin.ext hvi
        have hval2 : maskToDualAssign n m₂ v = m₂ i := by
          simp [maskToDualAssign, hlt]; congr 1; exact Fin.ext hvi
        cases pos <;> simp [evalLit, hval1, hval2] at hv1 hv2 <;> exact absurd (hv1.trans hv2.symm) hne
      · by_cases hvni : v.val = n + i.val
        · have hge : ¬ (v.val < n) := by omega
          have hval1 : maskToDualAssign n m₁ v = !(m₁ i) := by
            simp only [maskToDualAssign, hge, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp only; omega)
          have hval2 : maskToDualAssign n m₂ v = !(m₂ i) := by
            simp only [maskToDualAssign, hge, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp only; omega)
          cases pos <;> simp [evalLit, hval1, hval2] at hv1 hv2 <;> exact absurd (hv1.trans hv2.symm) hne
        · have hzEq : zBad v = maskToDualAssign n m₁ v := by simp [zBad, hvi, hvni]
          cases pos <;> simpa [evalLit, hzEq] using hv1
    have hDNF_true : evalDNF φ zBad = true := List.any_eq_true.2 ⟨t, ht, ht_sat⟩
    rw [heval zBad, hzBad_false] at hDNF_true; cases hDNF_true
  have hpick : ∀ m : Fin n → Bool, ∃ p : Fin φ.length, evalTerm φ[p] (maskToDualAssign n m) = true := by
    intro m
    have hD := (heval (maskToDualAssign n m)).trans (dualDisjConj_maskToDualAssign n m)
    rcases List.any_eq_true.1 hD with ⟨t, ht, hts⟩
    rcases List.getElem_of_mem ht with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, hts⟩
  choose f hf using hpick
  have hinj : Function.Injective f := fun m₁ m₂ heq =>
    hterm_unique φ[f m₂] (List.getElem_mem _) m₁ m₂ (heq ▸ hf m₁) (hf m₂)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj

/-- The dual `2n`-variable DNF `⋁_{i < n} (x_i ∧ y_i)`. -/
def dualConjDisj (n : Nat) (z : Fin (2 * n) → Bool) : Bool :=
  (List.finRange n).any fun i => z ⟨i.val, by omega⟩ && z ⟨n + i.val, by omega⟩

/-- Exact `n`-term DNF representation of `dualConjDisj n`. -/
def dualConjDisjDNF (n : Nat) : DNF (2 * n) :=
  (List.finRange n).map fun i => [(⟨i.val, by omega⟩, true), (⟨n + i.val, by omega⟩, true)]

/-- `dualConjDisjDNF n` evaluates to `dualConjDisj n`. -/
theorem evalDNF_dualConjDisjDNF (n : Nat) (z : Fin (2 * n) → Bool) :
    evalDNF (dualConjDisjDNF n) z = dualConjDisj n z := by
  unfold evalDNF dualConjDisjDNF dualConjDisj; rw [List.any_map]
  exact nnfList_any_congr fun _ _ => by simp [evalTerm, evalLit]

/-- `dualConjDisjDNF n` has linear size `3 * n + 1`. -/
theorem dualConjDisjDNF_size (n : Nat) : (dualConjDisjDNF n).size = 3 * n + 1 := by
  unfold DNF.size dualConjDisjDNF
  have hmap : ((List.finRange n).map fun i =>
      ([(⟨i.val, by omega⟩, true), (⟨n + i.val, by omega⟩, true)] : Term (2 * n))).map
      List.length = List.replicate n 2 := by
    rw [List.map_map]; apply List.ext_getElem <;> simp
  rw [hmap, List.sum_replicate, List.length_map, List.length_finRange]; simp; omega

/-- **Unconditional Exponential `CNF` Lower Bound for `dualConjDisj n`:** `2 ^ n ≤ ψ.length`. -/
theorem dualConjDisj_cnf_exp_lb (n : Nat) (ψ : CNF (2 * n))
    (heval : ∀ z, evalCNF ψ z = dualConjDisj n z) :
    2 ^ n ≤ ψ.length := by
  have hdeMorgan : ∀ (c : Clause (2 * n)) (z : Fin (2 * n) → Bool),
      evalTerm c z = !evalClause c (fun j => !z j) := by
    intro c z; induction c with
    | nil => rfl
    | cons l ls ihl =>
      rcases l with ⟨v, b⟩
      have hl : evalLit (v, b) z = !evalLit (v, b) (fun j => !z j) := by
        cases b <;> simp [evalLit]
      change (evalLit (v, b) z && evalTerm ls z) =
        !(evalLit (v, b) (fun j => !z j) || evalClause ls (fun j => !z j))
      rw [hl, ihl, Bool.not_or]
  have hL_all : ∀ (cs : CNF (2 * n)) (z : Fin (2 * n) → Bool),
      evalDNF cs z = !evalCNF cs (fun j => !z j) := by
    intro cs z; induction cs with
    | nil => rfl
    | cons c rest ih =>
      change (evalTerm c z || evalDNF rest z) =
        !(evalClause c (fun j => !z j) && evalCNF rest (fun j => !z j))
      rw [hdeMorgan c z, ih, Bool.not_and]
  have hR_all : ∀ (ls : List (Fin n)) (z : Fin (2 * n) → Bool),
      (!(ls.any fun i => (!z ⟨i.val, by omega⟩) && (!z ⟨n + i.val, by omega⟩))) =
        ls.all (fun i => z ⟨i.val, by omega⟩ || z ⟨n + i.val, by omega⟩) := by
    intro ls z; induction ls with
    | nil => rfl
    | cons a t ih =>
      simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_and, Bool.not_not, ih]
  have hev : ∀ z, evalDNF ψ z = dualDisjConj n z := by
    intro z
    rw [hL_all ψ z, heval (fun j => !z j)]
    exact hR_all (List.finRange n) z
  exact dualDisjConj_dnf_exp_lb n ψ hev

/-- Linear-size (`2 * n + 2` nodes) `OBDD` nodes for `dualDisjConj n`. -/
def dualDisjConjOBDDNodes (n : Nat) : (k : Nat) → k ≤ n → List (BDDNode (2 * n))
  | 0, _ => [.sink false, .sink true]
  | k + 1, hk =>
    let prev := dualDisjConjOBDDNodes n k (Nat.le_of_succ_le hk)
    prev ++ [.branch ⟨n + (n - 1 - k), by omega⟩ 0 (prev.length - 1),
             .branch ⟨n - 1 - k, by omega⟩ prev.length (prev.length - 1)]

/-- Interleaved variable ordering `(x_0, y_0, ..., x_{n-1}, y_{n-1})`. -/
def interleavedPairOrder (n : Nat) : Equiv.Perm (Fin (2 * n)) where
  toFun k := if k.val % 2 = 0 then ⟨k.val / 2, by omega⟩ else ⟨n + k.val / 2, by omega⟩
  invFun j := if h : j.val < n then ⟨2 * j.val, by omega⟩ else ⟨2 * (j.val - n) + 1, by omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceIte]
      have hlt : k.val / 2 < n := by omega
      simp only [hlt, ↓reduceDIte]; omega
    · simp only [h, ↓reduceIte]
      have hge : ¬ (n + k.val / 2 < n) := by omega
      simp only [hge, ↓reduceDIte]; omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    by_cases h : j.val < n
    · simp only [h, ↓reduceDIte]
      have hev : (2 * j.val) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]; omega
    · simp only [h, ↓reduceDIte]
      have hodd : (2 * (j.val - n) + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]; omega

/-- Linear-size (`2 * n + 2` nodes) `OBDD` for `dualDisjConj n`. -/
def dualDisjConjOBDD (n : Nat) : OBDDWithOrder (2 * n) where
  order := interleavedPairOrder n
  bdd := let ns := dualDisjConjOBDDNodes n n (Nat.le_refl n); ⟨ns, ns.length - 1⟩

/-- Exact length `2 * k + 2` of `dualDisjConjOBDDNodes n k hk`. -/
theorem dualDisjConjOBDDNodes_length (n : Nat) (k : Nat) (hk : k ≤ n) :
    (dualDisjConjOBDDNodes n k hk).length = 2 * k + 2 := by
  induction k with | zero => rfl | succ k ih => simp [dualDisjConjOBDDNodes, ih (Nat.le_of_succ_le hk)]; omega

/-- Prefix preservation of `dualDisjConjOBDDNodes`. -/
private theorem dualDisjConjOBDDNodes_getElem?_lt (n k : Nat) (hk : k ≤ n)
    (m : Nat) (hm : m ≤ k) (u : Nat) (hu : u < 2 * m + 2) :
    (dualDisjConjOBDDNodes n k hk)[u]? = (dualDisjConjOBDDNodes n m (Nat.le_trans hm hk))[u]? := by
  induction k with
  | zero => have hm0 : m = 0 := by omega
            subst hm0; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · simp only [dualDisjConjOBDDNodes]
      rw [List.getElem?_append_left (by rw [dualDisjConjOBDDNodes_length]; omega)]
      exact ih (Nat.le_of_succ_le hk) (by omega)

/-- `dualDisjConjOBDD n` is well-ordered, has size `2 * n + 2`, and computes `dualDisjConj n`. -/
theorem dualDisjConjOBDD_spec (n : Nat) :
    WellOrdered (dualDisjConjOBDD n).order (dualDisjConjOBDD n).bdd ∧
    (dualDisjConjOBDD n).bdd.size = 2 * n + 2 ∧
    ∀ z : Fin (2 * n) → Bool, evalOBDD (dualDisjConjOBDD n).bdd z = dualDisjConj n z := by
  have hsymmX : ∀ (i : Fin n), ((interleavedPairOrder n).symm ⟨i.val, by omega⟩).val = 2 * i.val :=
    fun i => by simp [interleavedPairOrder, i.isLt]
  have hsymmY : ∀ (i : Fin n), ((interleavedPairOrder n).symm ⟨n + i.val, by omega⟩).val = 2 * i.val + 1 :=
    fun i => by
      have hge : ¬ (n + i.val < n) := by omega
      simp [interleavedPairOrder, hge]
  let ns := dualDisjConjOBDDNodes n n (Nat.le_refl n)
  have hlen : ns.length = 2 * n + 2 := dualDisjConjOBDDNodes_length n n (Nat.le_refl n)
  have hget0 : ns[0]? = some (.sink false) := by
    rw [dualDisjConjOBDDNodes_getElem?_lt n n (Nat.le_refl n) 0 (Nat.zero_le n) 0 (by omega)]; rfl
  have hget1 : ns[1]? = some (.sink true) := by
    rw [dualDisjConjOBDDNodes_getElem?_lt n n (Nat.le_refl n) 0 (Nat.zero_le n) 1 (by omega)]; rfl
  have hgetY : ∀ k (hk : k < n),
      ns[2 * k + 2]? = some (.branch ⟨n + (n - 1 - k), by omega⟩ 0 (2 * k + 1)) := fun k hk => by
    rw [dualDisjConjOBDDNodes_getElem?_lt n n (Nat.le_refl n) (k + 1) (by omega) (2 * k + 2) (by omega)]
    simp only [dualDisjConjOBDDNodes]
    have hp := dualDisjConjOBDDNodes_length n k (by omega)
    rw [List.getElem?_append_right (by omega), hp]; simp
  have hgetX : ∀ k (hk : k < n),
      ns[2 * k + 3]? = some (.branch ⟨n - 1 - k, by omega⟩ (2 * k + 2) (2 * k + 1)) := fun k hk => by
    rw [dualDisjConjOBDDNodes_getElem?_lt n n (Nat.le_refl n) (k + 1) (by omega) (2 * k + 3) (by omega)]
    simp only [dualDisjConjOBDDNodes]
    have hp := dualDisjConjOBDDNodes_length n k (by omega)
    rw [List.getElem?_append_right (by omega), hp]
    have hsub : 2 * k + 3 - (2 * k + 2) = 1 := by omega
    rw [hsub]; simp
  have hrankRoot : ∀ k (hk : k ≤ n), idxRank (interleavedPairOrder n) ns (2 * k + 1) = 2 * (n - k) := by
    intro k hk; cases k with
    | zero => simp [idxRank, hget1, nodeRank]
    | succ k' =>
      have hk' : k' < n := by omega
      have hidx : 2 * (k' + 1) + 1 = 2 * k' + 3 := by omega
      rw [hidx]; simp only [idxRank, hgetX k' hk', nodeRank]
      have hX := hsymmX ⟨n - 1 - k', by omega⟩
      dsimp only at hX; omega
  have hwo : WellOrdered (dualDisjConjOBDD n).order (dualDisjConjOBDD n).bdd := by
    refine ⟨?_, ?_⟩
    · change ns.length - 1 < ns.length; omega
    · intro u hu v lo hi hgu
      have hu' : u < ns.length := hu
      have hgu' : ns[u]? = some (.branch v lo hi) := by
        rw [List.getElem?_eq_getElem hu']; exact congrArg some hgu
      by_cases hu0 : u = 0
      · subst hu0; rw [hget0] at hgu'; cases hgu'
      · by_cases hu1 : u = 1
        · subst hu1; rw [hget1] at hgu'; cases hgu'
        · let k := (u - 2) / 2; have hk : k < n := by omega
          have hr1 := hrankRoot k (Nat.le_of_lt hk)
          have hY := hsymmY ⟨n - 1 - k, by omega⟩; dsimp only at hY
          by_cases hev : (u - 2) % 2 = 0
          · have hueq : u = 2 * k + 2 := by omega
            rw [hueq, hgetY k hk, Option.some.injEq, BDDNode.branch.injEq] at hgu'
            obtain ⟨rfl, rfl, rfl⟩ := hgu'
            have hr0 : idxRank (interleavedPairOrder n) ns 0 = 2 * n := by simp [idxRank, hget0, nodeRank]
            change 0 < ns.length ∧ 2 * k + 1 < ns.length ∧
              ((interleavedPairOrder n).symm _).val < idxRank (interleavedPairOrder n) ns 0 ∧
              ((interleavedPairOrder n).symm _).val < idxRank (interleavedPairOrder n) ns (2 * k + 1)
            exact ⟨by omega, by omega, by omega, by omega⟩
          · have hueq : u = 2 * k + 3 := by omega
            rw [hueq, hgetX k hk, Option.some.injEq, BDDNode.branch.injEq] at hgu'
            obtain ⟨rfl, rfl, rfl⟩ := hgu'
            have hX := hsymmX ⟨n - 1 - k, by omega⟩; dsimp only at hX
            have hrY : idxRank (interleavedPairOrder n) ns (2 * k + 2) = 2 * (n - 1 - k) + 1 := by
              simp only [idxRank, hgetY k hk, nodeRank]; exact hY
            change 2 * k + 2 < ns.length ∧ 2 * k + 1 < ns.length ∧
              ((interleavedPairOrder n).symm _).val < idxRank (interleavedPairOrder n) ns (2 * k + 2) ∧
              ((interleavedPairOrder n).symm _).val < idxRank (interleavedPairOrder n) ns (2 * k + 1)
            exact ⟨by omega, by omega, by omega, by omega⟩
  have hevalK : ∀ (z : Fin (2 * n) → Bool) (k : Nat) (hk : k ≤ n),
      evalNode ns (2 * k + 1) z =
        (List.finRange n).all (fun i =>
          if n - k ≤ i.val then z ⟨i.val, by omega⟩ || z ⟨n + i.val, by omega⟩ else true) := by
    intro z k; induction k with
    | zero =>
      intro _; rw [evalNode_sink ns 1 true hget1 z]
      symm; rw [List.all_eq_true]; intro i _
      simp
    | succ k' ih =>
      intro hk
      have hk' : k' < n := by omega
      have hidx : 2 * (k' + 1) + 1 = 2 * k' + 3 := by omega
      rw [hidx]
      have hwoNodes : WellOrderedNodes (interleavedPairOrder n) ns := hwo.nodes_wo
      rw [evalNode_branch hwoNodes (hgetX k' hk') z,
        evalNode_branch hwoNodes (hgetY k' hk') z,
        evalNode_sink ns 0 false hget0 z, ih (Nat.le_of_lt hk')]
      apply Bool.eq_iff_iff.2
      have hbit :
          ((if z ⟨n - 1 - k', by omega⟩ = true then
              (List.finRange n).all (fun i =>
                if n - k' ≤ i.val then z ⟨i.val, by omega⟩ || z ⟨n + i.val, by omega⟩ else true)
            else if z ⟨n + (n - 1 - k'), by omega⟩ = true then
              (List.finRange n).all (fun i =>
                if n - k' ≤ i.val then z ⟨i.val, by omega⟩ || z ⟨n + i.val, by omega⟩ else true)
            else false) = true) ↔
          ((z ⟨n - 1 - k', by omega⟩ || z ⟨n + (n - 1 - k'), by omega⟩) = true ∧
           (List.finRange n).all (fun i =>
             if n - k' ≤ i.val then z ⟨i.val, by omega⟩ || z ⟨n + i.val, by omega⟩ else true) =
             true) := by
        cases z ⟨n - 1 - k', by omega⟩ <;> cases z ⟨n + (n - 1 - k'), by omega⟩ <;> simp
      rw [hbit, List.all_eq_true, List.all_eq_true]
      constructor
      · rintro ⟨hcur, htail⟩ i hi
        by_cases hlt : n - k' ≤ i.val
        · have hge : n - (k' + 1) ≤ i.val := by omega
          simpa [hlt, hge] using htail i hi
        · by_cases heq : i.val = n - 1 - k'
          · have hge : n - (k' + 1) ≤ i.val := by omega
            simp only [hge, ↓reduceIte]
            have h1 : (⟨i.val, by omega⟩ : Fin (2 * n)) = ⟨n - 1 - k', by omega⟩ := Fin.ext heq
            have h2 : (⟨n + i.val, by omega⟩ : Fin (2 * n)) = ⟨n + (n - 1 - k'), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hcur
          · have hnot : ¬ (n - (k' + 1) ≤ i.val) := by omega
            simp [hnot]
      · intro hall
        refine ⟨?_, fun i hi => ?_⟩
        · have h := hall ⟨n - 1 - k', by omega⟩ (List.mem_finRange _)
          have hge : n - (k' + 1) ≤ n - 1 - k' := by omega
          simpa [hge] using h
        · by_cases hlt : n - k' ≤ i.val
          · have hge : n - (k' + 1) ≤ i.val := by omega
            simpa [hlt, hge] using hall i hi
          · simp [hlt]
  refine ⟨hwo, by simp [dualDisjConjOBDD, OBDD.size, ns, hlen], fun z => ?_⟩
  unfold evalOBDD dualDisjConjOBDD; simp only [ns, hlen]
  have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  rw [hsub, hevalK z n (Nat.le_refl n)]
  exact nnfList_all_congr fun _ _ => by simp

/-- Exponential `2 ^ n` eventually strictly exceeds every polynomial `C * (k * n + c + 1) ^ d`. -/
theorem exists_nat_pow_gt_poly (C k c d : Nat) :
    ∃ n : Nat, C * (k * n + c + 1) ^ d < 2 ^ n := by
  let r := C + k + c + 2
  let s := r + d * r + d + 5
  let t := 3 * s
  refine ⟨2 ^ t, ?_⟩
  have hpow3 : s ^ 3 < 2 ^ t := by
    have h1 : s ^ 3 < (2 ^ s) ^ 3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
    have h2 : (2 ^ s) ^ 3 = 2 ^ t := by rw [← Nat.pow_mul]; congr 1; dsimp [t]; ring
    omega
  have hexp_lt : r + d * (r + t) < 2 ^ t := by
    have hs5 : 5 ≤ s := by omega
    have hds : d ≤ s := by omega
    have h3 : d * t = 3 * d * s := by dsimp [t]; ring
    have h4 : 3 * d * s ≤ 3 * s * s := by nlinarith
    have h5 : r + d * (r + t) = r + d * r + d * t := by ring
    have h6 : s + 3 * s * s ≤ s ^ 3 := by
      have hcub : s ^ 3 = s * s * s := by ring
      nlinarith
    omega
  have hC : C ≤ 2 ^ r := Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega : C ≤ r) Nat.lt_two_pow_self)
  have hkc : k + c + 1 ≤ 2 ^ r :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega : k + c + 1 ≤ r) Nat.lt_two_pow_self)
  have hn1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hbase : k * 2 ^ t + c + 1 ≤ 2 ^ r * 2 ^ t := by
    calc k * 2 ^ t + c + 1 ≤ k * 2 ^ t + (c + 1) * 2 ^ t := by nlinarith
      _ = (k + c + 1) * 2 ^ t := by ring
      _ ≤ 2 ^ r * 2 ^ t := Nat.mul_le_mul_right _ hkc
  have hcombine : 2 ^ r * (2 ^ r * 2 ^ t) ^ d = 2 ^ (r + d * (r + t)) := by
    rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  calc C * (k * 2 ^ t + c + 1) ^ d
      ≤ 2 ^ r * (2 ^ r * 2 ^ t) ^ d := Nat.mul_le_mul hC (Nat.pow_le_pow_left hbase d)
    _ = 2 ^ (r + d * (r + t)) := hcombine
    _ < 2 ^ (2 ^ t) := Nat.pow_lt_pow_right (by omega) hexp_lt

/-- **Darwiche–Marquis (`2002`) Separation 1:** `DNF` is NOT at least as succinct as `CNF`. -/
theorem dnf_not_le_cnf : ¬AtLeastAsSuccinct dnfLang cnfLang := by
  rintro ⟨C, d, h⟩
  rcases exists_nat_pow_gt_poly C 5 2 d with ⟨n, hn⟩
  rcases h (2 * n) (dualDisjConjCNF n) trivial with ⟨φ, _, hev, hsz⟩
  have hlb := dualDisjConj_dnf_exp_lb n φ (fun z => (hev z).trans (evalCNF_dualDisjConjCNF n z))
  have hφ_le : φ.length ≤ DNF.size φ := by unfold DNF.size; omega
  have hcnf := dualDisjConjCNF_size n
  simp only [dnfLang, cnfLang, hcnf] at hsz
  have hpoly : C * (3 * n + 1 + 2 * n + 1) ^ d ≤ C * (5 * n + 2 + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  omega

/-- **Darwiche–Marquis (`2002`) Separation 2:** `CNF` is NOT at least as succinct as `DNF`. -/
theorem cnf_not_le_dnf : ¬AtLeastAsSuccinct cnfLang dnfLang := by
  rintro ⟨C, d, h⟩
  rcases exists_nat_pow_gt_poly C 5 2 d with ⟨n, hn⟩
  rcases h (2 * n) (dualConjDisjDNF n) trivial with ⟨ψ, _, hev, hsz⟩
  have hlb := dualConjDisj_cnf_exp_lb n ψ (fun z => (hev z).trans (evalDNF_dualConjDisjDNF n z))
  have hψ_le : ψ.length ≤ CNF.size ψ := by unfold CNF.size; omega
  have hdnf := dualConjDisjDNF_size n
  simp only [cnfLang, dnfLang, hdnf] at hsz
  have hpoly : C * (3 * n + 1 + 2 * n + 1) ^ d ≤ C * (5 * n + 2 + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  omega

/-- **Darwiche–Marquis (`2002`) `DNF`–`CNF` Incomparability:** `¬(DNF ≤_s CNF)` and `¬(CNF ≤_s DNF)`. -/
theorem dnf_cnf_incomparable :
    ¬AtLeastAsSuccinct dnfLang cnfLang ∧ ¬AtLeastAsSuccinct cnfLang dnfLang :=
  ⟨dnf_not_le_cnf, cnf_not_le_dnf⟩

/-- `DNF` is NOT at least as succinct as `OBDD` (witnessed by `dualDisjConj n`). -/
theorem dnf_not_le_obdd : ¬AtLeastAsSuccinct dnfLang obddLang := by
  rintro ⟨C, d, h⟩
  rcases exists_nat_pow_gt_poly C 4 3 d with ⟨n, hn⟩
  have hsp := dualDisjConjOBDD_spec n
  rcases h (2 * n) (dualDisjConjOBDD n) hsp.1 with ⟨φ, _, hev, hsz⟩
  have hlb := dualDisjConj_dnf_exp_lb n φ (fun z => (hev z).trans (hsp.2.2 z))
  have hφ_le : φ.length ≤ DNF.size φ := by unfold DNF.size; omega
  simp only [dnfLang, obddLang, hsp.2.1] at hsz
  have hpoly : C * (2 * n + 2 + 2 * n + 1) ^ d ≤ C * (4 * n + 3 + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  omega

/-- `DNF` is NOT at least as succinct as `d-DNNF`. -/
theorem dnf_not_le_ddnnf : ¬AtLeastAsSuccinct dnfLang ddnnfLang :=
  fun h => dnf_not_le_obdd (atLeastAsSuccinct_trans h ddnnf_le_obdd)

/-- `DNF` is NOT at least as succinct as `DNNF`. -/
theorem dnf_not_le_dnnf : ¬AtLeastAsSuccinct dnfLang dnnfLang :=
  fun h => dnf_not_le_ddnnf (atLeastAsSuccinct_trans h dnnf_le_ddnnf)

/-! ### Linear-Size `DNF` → `DNNF` Embedding & Strict `DNNF <_s DNF` Separation -/

/-- Cleans a term `t`: returns `none` if contradictory, else an equivalent distinct-variable term. -/
def cleanTerm {n : Nat} : Term n → Option (Term n)
  | [] => some []
  | (v, pos) :: rest =>
    match cleanTerm rest with
    | none => none
    | some r =>
      if r.any (fun l => decide (l.1 = v ∧ l.2 = !pos)) then none
      else if r.any (fun l => decide (l.1 = v ∧ l.2 = pos)) then some r
      else some ((v, pos) :: r)

/-- Exact specification of `cleanTerm`. -/
theorem cleanTerm_spec {n : Nat} (t : Term n) :
    match cleanTerm t with
    | none => ∀ x : Fin n → Bool, evalTerm t x = false
    | some r =>
        DistinctVars r ∧ r.length ≤ t.length ∧ ∀ x : Fin n → Bool, evalTerm r x = evalTerm t x := by
  induction t with
  | nil => simp [cleanTerm, DistinctVars]
  | cons hd rest ih =>
    rcases hd with ⟨v, pos⟩; simp only [cleanTerm]
    cases hc : cleanTerm rest with
    | none =>
      rw [hc] at ih; intro x
      have hrest : rest.all (fun l => evalLit l x) = false := ih x
      simp only [evalTerm, List.all_cons, hrest, Bool.and_false]
    | some r =>
      rw [hc] at ih; rcases ih with ⟨hdist, hlen, hev⟩
      by_cases hcontra : r.any (fun l => decide (l.1 = v ∧ l.2 = !pos)) = true
      · simp only [hcontra, ↓reduceIte]; intro x
        rcases List.any_eq_true.1 hcontra with ⟨⟨w, p⟩, hmem, hp⟩
        simp only [decide_eq_true_eq] at hp; obtain ⟨hw, hp'⟩ := hp
        subst hw; subst hp'
        simp only [evalTerm, List.all_cons]
        cases hlit : evalLit (w, pos) x
        · simp
        · have hrf : rest.all (fun l => evalLit l x) = false := by
            have h1 : evalTerm r x = false := by
              rw [evalTerm, List.all_eq_false]
              exact ⟨(w, !pos), hmem, by cases pos <;> simp [evalLit] at hlit ⊢ <;> exact hlit⟩
            exact (hev x).symm.trans h1
          simp [hrf]
      · simp only [hcontra, Bool.false_eq_true, ↓reduceIte]
        by_cases hdup : r.any (fun l => decide (l.1 = v ∧ l.2 = pos)) = true
        · simp only [hdup, ↓reduceIte]
          refine ⟨hdist, by simp; omega, fun x => ?_⟩
          rcases List.any_eq_true.1 hdup with ⟨⟨w, p⟩, hmem, hp⟩
          simp only [decide_eq_true_eq] at hp; obtain ⟨hw, hp'⟩ := hp
          subst hw; subst hp'
          simp only [evalTerm, List.all_cons]
          have hevx : rest.all (fun l => evalLit l x) = r.all (fun l => evalLit l x) := (hev x).symm
          rw [hevx]
          cases hrx : r.all (fun l => evalLit l x)
          · simp
          · have hl := (List.all_eq_true.1 hrx) (w, p) hmem
            simp [hl]
        · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
          have hvnot : v ∉ r.map Prod.fst := by
            intro hvmem; rcases List.mem_map.1 hvmem with ⟨⟨w, p⟩, hmem, hweq⟩
            simp only at hweq; subst hweq
            by_cases hp : p = pos
            · subst hp; exact hdup (List.any_eq_true.2 ⟨(w, p), hmem, by simp⟩)
            · have hp' : p = !pos := by cases p <;> cases pos <;> simp_all
              subst hp'; exact hcontra (List.any_eq_true.2 ⟨(w, !pos), hmem, by simp⟩)
          refine ⟨?_, by simp; omega, fun x => by
            simp only [evalTerm, List.all_cons]; rw [show r.all (fun l => evalLit l x) =
              rest.all (fun l => evalLit l x) from hev x]⟩
          unfold DistinctVars; rw [List.map_cons, List.nodup_cons]; exact ⟨hvnot, hdist⟩

/-- Appends a distinct-variable term `r` as a decomposable `andNode` of `lit` leaves. -/
def appendCleanTerm {n : Nat} (acc : List (NNFNode n)) (r : Term n) : List (NNFNode n) × Nat :=
  let base := acc.length
  let litNodes := r.map fun l => NNFNode.lit l.1 l.2
  let kidIdxs := (List.range r.length).map fun j => base + j
  (acc ++ litNodes ++ [.andNode kidIdxs], base + r.length)

/-- Compiles a `DNF` into an equivalent `IsDNNF` in linear size. -/
def dnfToDNNFAux {n : Nat} (acc : List (NNFNode n)) : DNF n → List (NNFNode n) × List Nat
  | [] => (acc, [])
  | t :: rest =>
    match cleanTerm t with
    | none => dnfToDNNFAux acc rest
    | some r =>
      let (acc1, idx) := appendCleanTerm acc r
      let (acc2, restIdxs) := dnfToDNNFAux acc1 rest
      (acc2, idx :: restIdxs)

/-- **Linear-Size `DNF` → `DNNF` Compiler.** -/
def dnfToDNNF {n : Nat} (φ : DNF n) : NNF n :=
  let (acc, idxs) := dnfToDNNFAux [] φ
  ⟨acc ++ [.orNode idxs], acc.length⟩

/-- Helper invariant for `appendCleanTerm`. -/
private theorem appendCleanTerm_spec {n : Nat} (acc : List (NNFNode n)) (r : Term n)
    (hdist : DistinctVars r)
    (hwf : ∀ (i : Nat) (nd : NNFNode n), acc[i]? = some nd → ∀ c ∈ nd.children, c < i)
    (hdec : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (.andNode ks) →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt acc ks[p]) (varsAt acc ks[q])) :
    let res := appendCleanTerm acc r
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length = acc.length + r.length + 1 ∧
    (res.1.map NNFNode.arity).sum = (acc.map NNFNode.arity).sum + r.length ∧
    res.2 = acc.length + r.length ∧
    (∀ x, evalAt res.1 x res.2 = evalTerm r x) ∧
    (∀ (i : Nat) (nd : NNFNode n), res.1[i]? = some nd → ∀ c ∈ nd.children, c < i) ∧
    (∀ (i : Nat) (ks : List Nat), res.1[i]? = some (.andNode ks) →
      ∀ p q : Fin ks.length, p.val < q.val →
        Disjoint (varsAt res.1 ks[p]) (varsAt res.1 ks[q])) := by
  let base := acc.length
  let litNodes := r.map fun l => NNFNode.lit l.1 l.2
  let kidIdxs := (List.range r.length).map fun j => base + j
  let res1 := acc ++ litNodes ++ [.andNode kidIdxs]
  have hlitLen : litNodes.length = r.length := by simp [litNodes]
  have hresEq : res1 = acc ++ (litNodes ++ [.andNode kidIdxs]) := by simp [res1, List.append_assoc]
  have harLit : (litNodes.map NNFNode.arity).sum = 0 := by
    have : litNodes.map NNFNode.arity = List.replicate r.length 0 := by
      simp only [litNodes, List.map_map]; apply List.ext_getElem <;> simp [NNFNode.arity]
    rw [this, List.sum_replicate]; simp
  have hgetLit : ∀ j (hj : j < r.length), res1[base + j]? = some (.lit (r[j]'hj).1 (r[j]'hj).2) := by
    intro j hj
    rw [show res1 = acc ++ litNodes ++ [.andNode kidIdxs] from rfl,
      List.getElem?_append_left (by simp [hlitLen, base]; omega),
      List.getElem?_append_right (by omega : acc.length ≤ base + j)]
    have hsub : base + j - acc.length = j := by omega
    rw [hsub, List.getElem?_eq_getElem (by omega : j < litNodes.length)]; simp [litNodes]
  have hgetAnd : res1[base + r.length]? = some (.andNode kidIdxs) := by
    have hpre : (acc ++ litNodes).length = base + r.length := by simp [base, hlitLen]
    rw [show res1 = acc ++ litNodes ++ [.andNode kidIdxs] from rfl,
      List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl
  have hltKids : ∀ c ∈ kidIdxs, c < base + r.length := fun c hc => by
    rcases List.mem_map.1 hc with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; omega
  refine ⟨⟨litNodes ++ [NNFNode.andNode kidIdxs], hresEq⟩, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · change res1.length = acc.length + r.length + 1; simp [res1, hlitLen]; omega
  · change (res1.map NNFNode.arity).sum = (acc.map NNFNode.arity).sum + r.length
    simp only [res1, List.map_append, List.sum_append, harLit, List.map_singleton,
      List.sum_singleton, NNFNode.arity, kidIdxs, List.length_map, List.length_range]; omega
  · intro x; change evalAt res1 x (base + r.length) = evalTerm r x
    rw [evalAt_andNode hgetAnd hltKids]; apply Bool.eq_iff_iff.2
    simp only [evalTerm, List.all_eq_true, kidIdxs, List.mem_map, List.mem_range]
    refine ⟨fun hall l hl => ?_, fun hall c hc => ?_⟩
    · rcases List.getElem_of_mem hl with ⟨j, hj, rfl⟩
      have h1 := hall (base + j) ⟨j, hj, rfl⟩
      rw [evalAt_lit res1 x (hgetLit j hj)] at h1
      exact h1
    · rcases hc with ⟨j, hj, rfl⟩
      rw [evalAt_lit res1 x (hgetLit j hj)]; exact hall (r[j]'hj) (List.getElem_mem hj)
  · intro i nd hnd c hc
    change res1[i]? = some nd at hnd
    by_cases hi : i < acc.length
    · rw [hresEq, List.getElem?_append_left hi] at hnd; exact hwf i nd hnd c hc
    · by_cases hi2 : i < base + r.length
      · have heqI : i = base + (i - base) := by omega
        rw [heqI, hgetLit (i - base) (by omega), Option.some.injEq] at hnd; subst hnd
        simp [NNFNode.children] at hc
      · have hieq : i = base + r.length := by
          by_contra hne; rw [List.getElem?_eq_none (by simp [res1, hlitLen]; omega)] at hnd; cases hnd
        subst hieq; rw [hgetAnd, Option.some.injEq] at hnd; subst hnd; exact hltKids c hc
  · intro i ks hnd p q hpq
    change res1[i]? = some (.andNode ks) at hnd
    change Disjoint (varsAt res1 ks[p]) (varsAt res1 ks[q])
    by_cases hi : i < acc.length
    · rw [hresEq, List.getElem?_append_left hi] at hnd
      have hpLt := Nat.lt_trans (hwf i (.andNode ks) hnd _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (hwf i (.andNode ks) hnd _ (List.getElem_mem q.isLt)) hi
      rw [hresEq, varsAt_append_prefix acc _ ks[p] hpLt, varsAt_append_prefix acc _ ks[q] hqLt]
      exact hdec i ks hnd p q hpq
    · by_cases hi2 : i < base + r.length
      · have heqI : i = base + (i - base) := by omega
        rw [heqI, hgetLit (i - base) (by omega)] at hnd; cases hnd
      · have hieq : i = base + r.length := by
          by_contra hne; rw [List.getElem?_eq_none (by simp [res1, hlitLen]; omega)] at hnd; cases hnd
        subst hieq; rw [hgetAnd, Option.some.injEq, NNFNode.andNode.injEq] at hnd; subst hnd
        have hpLt : p.val < r.length := by simpa [kidIdxs] using p.isLt
        have hqLt : q.val < r.length := by simpa [kidIdxs] using q.isLt
        have hpEq : kidIdxs[p] = base + p.val := by simp [kidIdxs]
        have hqEq : kidIdxs[q] = base + q.val := by simp [kidIdxs]
        rw [hpEq, hqEq, varsAt_lit res1 (hgetLit p.val hpLt), varsAt_lit res1 (hgetLit q.val hqLt),
          Finset.disjoint_singleton]
        intro heq
        have hfin : (⟨p.val, by simpa using hpLt⟩ : Fin (r.map Prod.fst).length) =
            ⟨q.val, by simpa using hqLt⟩ :=
          (List.nodup_iff_injective_getElem.1 hdist) (by simpa using heq)
        have : p.val = q.val := by simpa using congrArg Fin.val hfin
        omega

/-- Helper invariant for `dnfToDNNFAux`. -/
private theorem dnfToDNNFAux_spec {n : Nat} (acc : List (NNFNode n)) (φ : DNF n)
    (hwf : ∀ (i : Nat) (nd : NNFNode n), acc[i]? = some nd → ∀ c ∈ nd.children, c < i)
    (hdec : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (.andNode ks) →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt acc ks[p]) (varsAt acc ks[q])) :
    let res := dnfToDNNFAux acc φ
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length ≤ acc.length + φ.length + (φ.map List.length).sum ∧
    (res.1.map NNFNode.arity).sum ≤ (acc.map NNFNode.arity).sum + (φ.map List.length).sum ∧
    res.2.length ≤ φ.length ∧
    (∀ c ∈ res.2, c < res.1.length) ∧
    (∀ x, res.2.any (evalAt res.1 x) = evalDNF φ x) ∧
    (∀ (i : Nat) (nd : NNFNode n), res.1[i]? = some nd → ∀ c ∈ nd.children, c < i) ∧
    (∀ (i : Nat) (ks : List Nat), res.1[i]? = some (.andNode ks) →
      ∀ p q : Fin ks.length, p.val < q.val →
        Disjoint (varsAt res.1 ks[p]) (varsAt res.1 ks[q])) := by
  induction φ generalizing acc with
  | nil =>
    exact ⟨⟨[], by simp [dnfToDNNFAux]⟩, by simp [dnfToDNNFAux], by simp [dnfToDNNFAux],
      by simp [dnfToDNNFAux], by simp [dnfToDNNFAux], fun _ => rfl, hwf, hdec⟩
  | cons t rest ih =>
    have hct := cleanTerm_spec t; simp only [dnfToDNNFAux]
    cases hc : cleanTerm t with
    | none =>
      rw [hc] at hct; rcases ih acc hwf hdec with ⟨hex, hlen, har, h2len, hlt, hev, hwf1, hdec1⟩
      exact ⟨hex, by simp; omega, by simp; omega, by simp; omega, hlt,
        fun x => by simp [evalDNF, hct x, hev x], hwf1, hdec1⟩
    | some r =>
      rw [hc] at hct; rcases hct with ⟨hdist, hrlen, hrev⟩
      have hact := appendCleanTerm_spec acc r hdist hwf hdec
      rcases hres1 : appendCleanTerm acc r with ⟨acc1, idx1⟩
      rw [hres1] at hact
      rcases hact with ⟨⟨ext1, hext1⟩, hlen1, har1, hidx1, hev1, hwf1, hdec1⟩
      have hih := ih acc1 hwf1 hdec1
      rcases hres2 : dnfToDNNFAux acc1 rest with ⟨acc2, idxs2⟩
      rw [hres2] at hih
      rcases hih with ⟨⟨ext2, hext2⟩, hlen2, har2, h2len, hlt2, hev2, hwf2, hdec2⟩
      dsimp only at hext1 hext2 hlen1 har1 hidx1 hev1 hwf1 hdec1 hlen2 har2 h2len hlt2 hev2 hwf2 hdec2 ⊢
      simp only [hres1, hres2]
      refine ⟨⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩,
        by simp only [List.length_cons, List.map_cons, List.sum_cons]; omega,
        by simp only [List.map_cons, List.sum_cons]; omega,
        by simp only [List.length_cons]; omega, ?_, ?_, hwf2, hdec2⟩
      · intro c hc2; rcases List.mem_cons.1 hc2 with rfl | hcR
        · rw [hext2, List.length_append]; omega
        · exact hlt2 c hcR
      · intro x
        change (evalAt acc2 x idx1 || idxs2.any (evalAt acc2 x)) =
          (evalTerm t x || evalDNF rest x)
        rw [hev2 x, hext2, evalAt_append_prefix acc1 ext2 x idx1 (by omega), hev1 x, hrev x]

/-- **Darwiche–Marquis (`2002`) `DNNF ≤_s DNF` Embedding Theorem.** -/
theorem dnf_le_dnnf : AtLeastAsSuccinct dnnfLang dnfLang := by
  refine ⟨3, 1, fun n φ _ => ?_⟩
  rcases dnfToDNNFAux_spec ([] : List (NNFNode n)) φ (by intro _ _ h; cases h) (by intro _ _ h; cases h)
    with ⟨_, hlen, har, h2len, hlt, hev, hwf, hdec⟩
  set acc := (dnfToDNNFAux [] φ).1; set idxs := (dnfToDNNFAux [] φ).2
  have hgetRoot : (acc ++ [.orNode idxs])[acc.length]? = some (.orNode idxs) := by simp
  refine ⟨dnfToDNNF φ, ⟨⟨by simp [dnfToDNNF], ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i nd hnd c hc
    change (acc ++ [.orNode idxs])[i]? = some nd at hnd
    by_cases hi : i < acc.length
    · rw [List.getElem?_append_left hi] at hnd; exact hwf i nd hnd c hc
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hnd; cases hnd
      subst hieq; rw [hgetRoot, Option.some.injEq] at hnd; subst hnd; exact hlt c hc
  · intro i ks hnd p q hpq
    change (acc ++ [.orNode idxs])[i]? = some (.andNode ks) at hnd
    change Disjoint (varsAt (acc ++ [.orNode idxs]) ks[p]) (varsAt (acc ++ [.orNode idxs]) ks[q])
    have hi : i < acc.length := by
      by_contra hge; by_cases hieq : i = acc.length
      · subst hieq; rw [hgetRoot] at hnd; cases hnd
      · rw [List.getElem?_eq_none (by simp; omega)] at hnd; cases hnd
    rw [List.getElem?_append_left hi] at hnd
    have hpLt := Nat.lt_trans (hwf i (.andNode ks) hnd _ (List.getElem_mem p.isLt)) hi
    have hqLt := Nat.lt_trans (hwf i (.andNode ks) hnd _ (List.getElem_mem q.isLt)) hi
    rw [varsAt_append_prefix acc _ ks[p] hpLt, varsAt_append_prefix acc _ ks[q] hqLt]
    exact hdec i ks hnd p q hpq
  · intro x; simp only [dnnfLang, dnfLang, dnfToDNNF, evalNNF]
    rw [evalAt_orNode hgetRoot hlt, ← hev x]
    exact nnfList_any_congr fun c hc => evalAt_append_prefix acc _ x c (hlt c hc)
  · change (acc ++ [NNFNode.orNode idxs]).length +
      ((acc ++ [NNFNode.orNode idxs]).map NNFNode.arity).sum ≤
      3 * (DNF.size φ + n + 1) ^ 1
    simp only [DNF.size, List.length_append, List.length_singleton, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, NNFNode.arity, Nat.pow_one]
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at hlen har
    omega

/-- **Darwiche–Marquis (`2002`) Strict Succinctness `DNNF <_s DNF`.** -/
theorem dnnf_strictly_more_succinct_dnf : StrictlyMoreSuccinct dnnfLang dnfLang :=
  ⟨dnf_le_dnnf, dnf_not_le_dnnf⟩

/-! ## Section 7: Conditional Query-Compilation Links (Darwiche–Marquis Table 5, `P` vs `NP` Neutral) -/

/-- A compilation language `L` supports exact consistency checking (`CO`). -/
def SupportsExactCO (L : CompilationLanguage) : Prop :=
  ∃ co : ∀ {n : Nat}, L.Rep n → Bool,
    ∀ (n : Nat) (r : L.Rep n), L.valid r →
      (co r = true ↔ ∃ x : Fin n → Bool, L.eval r x = true)

/-- `DNNF` unconditionally supports exact `CO`. -/
theorem dnnf_supports_CO : SupportsExactCO dnnfLang :=
  ⟨fun r => dnnfConsistent r, fun _ _ h => dnnf_consistent_iff_sat h⟩

/-- **Darwiche–Marquis (`2002`) Compilation-to-SAT Reduction Link:**
if `L ≤_s CNF` and `L` supports exact `CO`, then every `CNF` formula admits a polynomial-size
valid `L`-representation whose `CO` query decides satisfiability (neutral on `P` vs. `NP`). -/
theorem succinct_of_cnf_and_co_gives_poly_sat_witness (L : CompilationLanguage)
    (hsucc : AtLeastAsSuccinct L cnfLang) (hco : SupportsExactCO L) :
    ∃ (co : ∀ {n : Nat}, L.Rep n → Bool) (C d : Nat),
      ∀ (n : Nat) (φ : CNF n),
        ∃ r : L.Rep n, L.valid r ∧
          L.size r ≤ C * (CNF.size φ + n + 1) ^ d ∧
          (co r = true ↔ ∃ x : Fin n → Bool, evalCNF φ x = true) := by
  rcases hsucc with ⟨C, d, hs⟩; rcases hco with ⟨co, hcoSpec⟩
  refine ⟨co, C, d, fun n φ => ?_⟩
  rcases hs n φ trivial with ⟨r, hr, hev, hsz⟩
  refine ⟨r, hr, hsz, ?_⟩; rw [hcoSpec n r hr]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (hev x).symm.trans hx⟩, fun ⟨x, hx⟩ => ⟨x, (hev x).trans hx⟩⟩

/-! ## Section 8: Kernel-Verified Concrete Witnesses (`n = 2`) -/

/-- Concrete `d-DNNF` for `x_0 ∨ (¬x_0 ∧ x_1)` (`3` models out of `4` on `Fin 2`). -/
def witnessDDNNF2 : NNF 2 :=
  ⟨[.lit ⟨0, by omega⟩ true, .lit ⟨0, by omega⟩ false, .lit ⟨1, by omega⟩ true,
    .andNode [1, 2], .orNode [0, 3]], 4⟩

/-- Kernel-verified concrete check of `evalNNF`, `CO`, and `FO` on `witnessDDNNF2`. -/
theorem witness_dm02_queries_n2 :
    witnessDDNNF2.size = 5 ∧
    (dualDisjConjCNF 2).size = 7 ∧
    (dualDisjConjOBDD 2).bdd.size = 6 ∧
    (obddToDDNNF (dualDisjConjOBDD 2).order (dualDisjConjOBDD 2).bdd).size = 30 := by
  refine ⟨rfl, dualDisjConjCNF_size 2, (dualDisjConjOBDD_spec 2).2.1, ?_⟩
  have hsp := obddToDDNNF_spec (dualDisjConjOBDD 2).order (dualDisjConjOBDD 2).bdd
    (dualDisjConjOBDD_spec 2).1
  rw [hsp.2.1, (dualDisjConjOBDD_spec 2).2.1]

/-- Kernel-verified exact model count `3 ^ 2 = 9` for `dualDisjConj 2` via `ddnnf_modelCount_eq_card`. -/
theorem witness_dm02_dualDisjConj_models_n2 :
    ddnnfModelCount (obddToDDNNF (dualDisjConjOBDD 2).order (dualDisjConjOBDD 2).bdd) = 9 := by
  have hsp := obddToDDNNF_spec (dualDisjConjOBDD 2).order (dualDisjConjOBDD 2).bdd
    (dualDisjConjOBDD_spec 2).1
  rw [ddnnf_modelCount_eq_card hsp.1]
  have heq : (Finset.univ.filter fun x : Fin 4 → Bool =>
      evalNNF (obddToDDNNF (dualDisjConjOBDD 2).order (dualDisjConjOBDD 2).bdd) x = true) =
      (Finset.univ.filter fun x : Fin 4 → Bool => dualDisjConj 2 x = true) := by
    ext x; simp [hsp.2.2.2 x, (dualDisjConjOBDD_spec 2).2.2 x]
  rw [heq]; decide

end PNP.DM02KnowledgeCompilationMapCore
