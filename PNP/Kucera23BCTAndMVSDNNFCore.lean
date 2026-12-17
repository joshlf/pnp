/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import PNP.DM02KnowledgeCompilationMapCore
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.BF21StructuredDDNNFAndSimpleSmoothCore

/-!
# Binary Constraint Trees, Finite-Domain Multivalued NNF DAGs, and V-Trees (`Kučera 2023`)

Formalizes the core definitions of Sections 2–3 (`Definition 1`, `Definitions 4–7`, `Equations (4)–(6)`)
of Petr Kučera, *"Binary Constraint Trees and Structured Decomposability"* (*29th CP 2023*, LIPIcs
Vol. 280, Art. 22, pp. 22:1–22:19, `doi:10.4230/LIPIcs.CP.2023.22`), anchored in
`DM02KnowledgeCompilationMapCore`, `XCD12SDDCanonicityAndApplyCore` (`Vtree`), and
`BF21StructuredDDNNFAndSimpleSmoothCore`:

1. **Finite-Domain Multivalued NNF (`MVNNF`) DAGs (`Sections 2.2–2.3`):** Topologically ordered
   multivalued NNF DAGs over finite-domain variables `(v, a)`, evaluation, variable support,
   decomposability, determinism, smoothness, binary conjunctions, `Vtree`-respect, reachability,
   and `SmoothPrefixInv`.
2. **Binary CSPs, Rooted Constraint Trees, and BCT Constraints (`Section 2.1`):** Normalized binary
   CSPs `BinaryCSP m`, preorder-indexed `ConstraintTree m`, `BCT m`, subtree solutions, and
   `BCTConstraintRepresents`.
3. **BCT V-Trees and Variable-Restriction Reindexing (`Section 3`):** Bottom-up `bctVtree`
   construction and `restrictVtreeToOrig` reindexing via `BF21.restrictVtree`.
-/

set_option autoImplicit false

namespace PNP.Kucera23BCTAndMVSDNNFCore

open scoped BigOperators
open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.BF21StructuredDDNNFAndSimpleSmoothCore

/-- Pointwise inequality for `Nat`-valued finite sums. -/
theorem finset_sum_le {ι : Type*} {s : Finset ι} {f g : ι → Nat}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a t))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Right distributivity of `Nat` multiplication over finite sums. -/
theorem finset_sum_mul {ι : Type*} (s : Finset ι) (f : ι → Nat) (c : Nat) :
    (∑ x ∈ s, f x) * c = ∑ x ∈ s, f x * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mul, ih]

/-- Left distributivity of `Nat` multiplication over finite sums. -/
theorem finset_mul_sum {ι : Type*} (s : Finset ι) (c : Nat) (f : ι → Nat) :
    c * (∑ x ∈ s, f x) = ∑ x ∈ s, c * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.mul_add, ih]

private theorem map_attach_val {α β : Type} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

private theorem foldr_attach_val {α β : Type} (l : List α) (f : α → β → β) (init : β) :
    l.attach.foldr (fun x acc => f x.1 acc) init = l.foldr f init := by
  have h : (l.attach.map (fun x => x.1)).foldr f init =
      l.attach.foldr (fun x acc => f x.1 acc) init := List.foldr_map
  have hm : l.attach.map (fun x => x.1) = l := List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [← h, hm]

private theorem mem_foldr_union {α β : Type} [DecidableEq β] (l : List α) (f : α → Finset β)
    (x : β) : x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change x ∈ f a ∪ t.foldr (fun a acc => f a ∪ acc) ∅ ↔ _
    rw [Finset.mem_union, ih]; simp

/-- Case split on indexing into `l ++ [x]`. -/
theorem getElem?_append_one_cases {α : Type} {l : List α} {x y : α} {i : Nat}
    (h : (l ++ [x])[i]? = some y) : (i < l.length ∧ l[i]? = some y) ∨ (i = l.length ∧ y = x) := by
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at h; exact Or.inl ⟨hi, h⟩
  · have hlt : i < (l ++ [x]).length := by
      by_contra hg; rw [List.getElem?_eq_none (Nat.le_of_not_lt hg)] at h; cases h
    have heq : i = l.length := by simp at hlt; omega
    subst heq; simp at h; exact Or.inr ⟨rfl, h.symm⟩

/-! ## Section 1: Finite-Domain Multivalued NNF (`MVNNF`) DAGs and Prefix Invariants -/

/-- A single vertex in a finite-domain multivalued NNF (`MVNNF`) DAG over `n` variables. -/
inductive MVNNFNode (n : Nat) where
  | const (b : Bool)
  | lit (v : Fin n) (a : Nat)
  | andNode (kids : List Nat)
  | orNode (kids : List Nat)
  deriving DecidableEq, Repr

/-- Number of outgoing edges of an `MVNNFNode`. -/
def MVNNFNode.arity {n : Nat} : MVNNFNode n → Nat
  | .const _ | .lit _ _ => 0
  | .andNode kids | .orNode kids => kids.length

/-- Children index list of an `MVNNFNode` (empty for leaves). -/
def MVNNFNode.children {n : Nat} : MVNNFNode n → List Nat
  | .const _ | .lit _ _ => []
  | .andNode kids | .orNode kids => kids

/-- Concrete topologically ordered multivalued NNF DAG over `n` finite-domain variables. -/
structure MVNNF (n : Nat) where
  -- Table of vertices in bottom-up topological order.
  nodes : List (MVNNFNode n)
  -- Index of the designated root vertex in `nodes`.
  root : Nat
  deriving DecidableEq, Repr

/-- Number of vertices in an `MVNNF` DAG. -/
def MVNNF.size {n : Nat} (G : MVNNF n) : Nat := G.nodes.length
/-- Total number of directed edges in an `MVNNF` DAG. -/
def MVNNF.numEdges {n : Nat} (G : MVNNF n) : Nat := (G.nodes.map MVNNFNode.arity).sum
/-- Total DAG size (vertices plus edges) of an `MVNNF`. -/
def MVNNF.edgeSize {n : Nat} (G : MVNNF n) : Nat := G.size + G.numEdges
/-- Canonical single-vertex constant `MVNNF` DAG evaluating to `b`. -/
def MVNNF.constDAG (n : Nat) (b : Bool) : MVNNF n := ⟨[.const b], 0⟩
/-- Topological prefix well-formedness: every child `c` of vertex `i` satisfies `c < i`. -/
def MVWFPrefix {n : Nat} (nodes : List (MVNNFNode n)) : Prop :=
  ∀ i : Nat, ∀ nd : MVNNFNode n, nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
/-- Topological well-formedness of an `MVNNF` DAG. -/
def MVWellFormed {n : Nat} (G : MVNNF n) : Prop := G.root < G.nodes.length ∧ MVWFPrefix G.nodes

/-- Evaluation of vertex `i` in `nodes` on a finite-domain assignment `τ : Fin n → Nat`. -/
def mvEvalAt {n : Nat} (nodes : List (MVNNFNode n)) (τ : Fin n → Nat) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.const b) => b
  | some (.lit v a) => decide (τ v = a)
  | some (.andNode kids) => kids.all fun c => if _h : c < i then mvEvalAt nodes τ c else false
  | some (.orNode kids) => kids.any fun c => if _h : c < i then mvEvalAt nodes τ c else false
termination_by i

/-- Root evaluation of an `MVNNF` DAG on `τ : Fin n → Nat`. -/
def mvEval {n : Nat} (G : MVNNF n) (τ : Fin n → Nat) : Bool := mvEvalAt G.nodes τ G.root

private theorem mvList_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem mvList_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Evaluation equation for a constant vertex. -/
theorem mvEvalAt_const {n : Nat} (nodes : List (MVNNFNode n)) (τ : Fin n → Nat) {i : Nat}
    {b : Bool} (h : nodes[i]? = some (.const b)) : mvEvalAt nodes τ i = b := by rw [mvEvalAt, h]

/-- Evaluation equation for a literal vertex. -/
theorem mvEvalAt_lit {n : Nat} (nodes : List (MVNNFNode n)) (τ : Fin n → Nat) {i : Nat}
    {v : Fin n} {a : Nat} (h : nodes[i]? = some (.lit v a)) :
    mvEvalAt nodes τ i = decide (τ v = a) := by rw [mvEvalAt, h]

/-- Evaluation equation for a well-formed conjunction vertex. -/
theorem mvEvalAt_andNode {n : Nat} {nodes : List (MVNNFNode n)} {τ : Fin n → Nat}
    {i : Nat} {kids : List Nat} (h : nodes[i]? = some (.andNode kids))
    (hlt : ∀ c ∈ kids, c < i) : mvEvalAt nodes τ i = kids.all (mvEvalAt nodes τ) := by
  rw [mvEvalAt, h]; exact mvList_all_congr fun c hc => by simp [hlt c hc]

/-- Evaluation equation for a binary conjunction vertex. -/
theorem mvEvalAt_and2 {n : Nat} {nodes : List (MVNNFNode n)} {τ : Fin n → Nat} {i l r : Nat}
    (h : nodes[i]? = some (.andNode [l, r])) (hl : l < i) (hr : r < i) :
    mvEvalAt nodes τ i = true ↔ mvEvalAt nodes τ l = true ∧ mvEvalAt nodes τ r = true := by
  have hlt : ∀ c ∈ ([l, r] : List Nat), c < i := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> assumption
  rw [mvEvalAt_andNode h hlt]; simp

/-- Evaluation equation for a well-formed disjunction vertex. -/
theorem mvEvalAt_orNode {n : Nat} {nodes : List (MVNNFNode n)} {τ : Fin n → Nat}
    {i : Nat} {kids : List Nat} (h : nodes[i]? = some (.orNode kids))
    (hlt : ∀ c ∈ kids, c < i) : mvEvalAt nodes τ i = kids.any (mvEvalAt nodes τ) := by
  rw [mvEvalAt, h]; exact mvList_any_congr fun c hc => by simp [hlt c hc]

/-- Syntactic variable support `mvVarsAt nodes i` of vertex `i` in an `MVNNF` DAG. -/
def mvVarsAt {n : Nat} (nodes : List (MVNNFNode n)) (i : Nat) : Finset (Fin n) :=
  match nodes[i]? with
  | none | some (.const _) => ∅
  | some (.lit v _) => {v}
  | some (.andNode kids) | some (.orNode kids) =>
      unionFinsets kids fun c => if _h : c < i then mvVarsAt nodes c else ∅
termination_by i

/-- Syntactic variable support of an `MVNNF` DAG at its root. -/
def mvVarsNNF {n : Nat} (G : MVNNF n) : Finset (Fin n) := mvVarsAt G.nodes G.root

/-- Variable support of a constant vertex is empty. -/
theorem mvVarsAt_const {n : Nat} (nodes : List (MVNNFNode n)) {i : Nat} {b : Bool}
    (h : nodes[i]? = some (.const b)) : mvVarsAt nodes i = ∅ := by rw [mvVarsAt, h]

/-- Variable support of a literal vertex is `{v}`. -/
theorem mvVarsAt_lit {n : Nat} (nodes : List (MVNNFNode n)) {i : Nat} {v : Fin n} {a : Nat}
    (h : nodes[i]? = some (.lit v a)) : mvVarsAt nodes i = {v} := by rw [mvVarsAt, h]

/-- Variable support of a well-formed conjunction vertex is the union over its children. -/
theorem mvVarsAt_andNode {n : Nat} {nodes : List (MVNNFNode n)} {i : Nat} {kids : List Nat}
    (h : nodes[i]? = some (.andNode kids)) (hlt : ∀ c ∈ kids, c < i) :
    mvVarsAt nodes i = unionFinsets kids (mvVarsAt nodes) := by
  rw [mvVarsAt, h]; exact unionFinsets_congr fun c hc => by simp [hlt c hc]

/-- Variable support of a binary conjunction vertex. -/
theorem mvVarsAt_and2 {n : Nat} {nodes : List (MVNNFNode n)} {i l r : Nat}
    (h : nodes[i]? = some (.andNode [l, r])) (hl : l < i) (hr : r < i) :
    mvVarsAt nodes i = mvVarsAt nodes l ∪ mvVarsAt nodes r := by
  have hlt : ∀ c ∈ ([l, r] : List Nat), c < i := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> assumption
  rw [mvVarsAt_andNode h hlt]; simp [unionFinsets]

/-- Variable support of a well-formed disjunction vertex is the union over its children. -/
theorem mvVarsAt_orNode {n : Nat} {nodes : List (MVNNFNode n)} {i : Nat} {kids : List Nat}
    (h : nodes[i]? = some (.orNode kids)) (hlt : ∀ c ∈ kids, c < i) :
    mvVarsAt nodes i = unionFinsets kids (mvVarsAt nodes) := by
  rw [mvVarsAt, h]; exact unionFinsets_congr fun c hc => by simp [hlt c hc]

/-- Variable support of a non-empty disjunction whose children all share variable support `S`. -/
theorem mvVarsAt_orNode_const {n : Nat} {nodes : List (MVNNFNode n)} {i : Nat} {kids : List Nat}
    {S : Finset (Fin n)} (h : nodes[i]? = some (.orNode kids)) (hne : kids ≠ [])
    (hlt : ∀ c ∈ kids, c < i) (hconst : ∀ c ∈ kids, mvVarsAt nodes c = S) :
    mvVarsAt nodes i = S := by
  rw [mvVarsAt_orNode h hlt]; ext v; rw [mem_unionFinsets]
  constructor
  · rintro ⟨c, hc, hv⟩; rwa [hconst c hc] at hv
  · intro hv; cases hkl : kids with
    | nil => exact absurd hkl hne
    | cons k0 _ =>
      have hk0 : k0 ∈ kids := by rw [hkl]; exact List.mem_cons_self ..
      exact ⟨k0, List.mem_cons_self .., by rw [hconst k0 hk0]; exact hv⟩

/-- Any child of a well-formed internal vertex has variable support contained in its parent's. -/
theorem mvVarsAt_child_subset {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    {i : Nat} {nd : MVNNFNode n} (hnd : nodes[i]? = some nd) {c : Nat} (hc : c ∈ nd.children) :
    mvVarsAt nodes c ⊆ mvVarsAt nodes i := by
  have hlt := hwf i nd hnd
  cases nd with
  | const _ | lit _ _ => simp [MVNNFNode.children] at hc
  | andNode kids =>
    rw [mvVarsAt_andNode hnd hlt]; exact fun v hv => (mem_unionFinsets kids _ v).2 ⟨c, hc, hv⟩
  | orNode kids =>
    rw [mvVarsAt_orNode hnd hlt]; exact fun v hv => (mem_unionFinsets kids _ v).2 ⟨c, hc, hv⟩

/-- Variable locality: evaluating vertex `i` depends only on variables in `mvVarsAt nodes i`. -/
theorem mvEvalAt_eq_of_agree_on_varsAt {n : Nat} (nodes : List (MVNNFNode n)) (i : Nat)
    (τ₁ τ₂ : Fin n → Nat) (hagree : ∀ v ∈ mvVarsAt nodes i, τ₁ v = τ₂ v) :
    mvEvalAt nodes τ₁ i = mvEvalAt nodes τ₂ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [mvEvalAt, mvEvalAt]; cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ => rfl
      | lit v a => simp [hagree v (by rw [mvVarsAt_lit nodes hnd]; simp)]
      | andNode kids =>
        refine mvList_all_congr fun c hc => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]
          exact ih c hci fun v hv => hagree v (by
            rw [mvVarsAt, hnd, mem_unionFinsets]; exact ⟨c, hc, by simp [hci, hv]⟩)
        · simp [hci]
      | orNode kids =>
        refine mvList_any_congr fun c hc => ?_
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte]
          exact ih c hci fun v hv => hagree v (by
            rw [mvVarsAt, hnd, mem_unionFinsets]; exact ⟨c, hc, by simp [hci, hv]⟩)
        · simp [hci]

/-- Gluing two assignments along disjoint supports preserves evaluation on both vertices. -/
theorem mvEvalAt_disj_glue {n : Nat} (nodes : List (MVNNFNode n)) {l r : Nat}
    (hdisj : Disjoint (mvVarsAt nodes l) (mvVarsAt nodes r)) (σ₁ σ₂ : Fin n → Nat) :
    let σ : Fin n → Nat := fun u => if u ∈ mvVarsAt nodes l then σ₁ u else σ₂ u
    mvEvalAt nodes σ l = mvEvalAt nodes σ₁ l ∧ mvEvalAt nodes σ r = mvEvalAt nodes σ₂ r :=
  ⟨mvEvalAt_eq_of_agree_on_varsAt nodes l _ σ₁ fun _ hu => by simp [hu],
   mvEvalAt_eq_of_agree_on_varsAt nodes r _ σ₂ fun u hu => by
     have : u ∉ mvVarsAt nodes l := fun h1 => Finset.disjoint_left.1 hdisj h1 hu; simp [this]⟩

/-- Append-only evaluation invariance for topologically well-formed `MVNNF` prefixes. -/
theorem mvEvalAt_append {n : Nat} {nodes ext : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    {τ : Fin n → Nat} {i : Nat} (hi : i < nodes.length) :
    mvEvalAt (nodes ++ ext) τ i = mvEvalAt nodes τ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (nodes ++ ext)[i]? = nodes[i]? := List.getElem?_append_left hi
    cases hnd : nodes[i]? with
    | none => rw [List.getElem?_eq_getElem hi] at hnd; cases hnd
    | some nd =>
      have hlt := hwf i nd hnd; have hnd' : (nodes ++ ext)[i]? = some nd := by rw [hget, hnd]
      cases nd with
      | const _ => rw [mvEvalAt_const _ _ hnd', mvEvalAt_const _ _ hnd]
      | lit _ _ => rw [mvEvalAt_lit _ _ hnd', mvEvalAt_lit _ _ hnd]
      | andNode kids =>
        rw [mvEvalAt_andNode hnd' hlt, mvEvalAt_andNode hnd hlt]
        exact mvList_all_congr fun c hc => ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)
      | orNode kids =>
        rw [mvEvalAt_orNode hnd' hlt, mvEvalAt_orNode hnd hlt]
        exact mvList_any_congr fun c hc => ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)

/-- Append-only variable-support invariance for topologically well-formed `MVNNF` prefixes. -/
theorem mvVarsAt_append {n : Nat} {nodes ext : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    {i : Nat} (hi : i < nodes.length) : mvVarsAt (nodes ++ ext) i = mvVarsAt nodes i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (nodes ++ ext)[i]? = nodes[i]? := List.getElem?_append_left hi
    cases hnd : nodes[i]? with
    | none => rw [List.getElem?_eq_getElem hi] at hnd; cases hnd
    | some nd =>
      have hlt := hwf i nd hnd; have hnd' : (nodes ++ ext)[i]? = some nd := by rw [hget, hnd]
      cases nd with
      | const _ => rw [mvVarsAt_const _ hnd', mvVarsAt_const _ hnd]
      | lit _ _ => rw [mvVarsAt_lit _ hnd', mvVarsAt_lit _ hnd]
      | andNode kids =>
        rw [mvVarsAt_andNode hnd' hlt, mvVarsAt_andNode hnd hlt]
        exact unionFinsets_congr fun c hc => ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)
      | orNode kids =>
        rw [mvVarsAt_orNode hnd' hlt, mvVarsAt_orNode hnd hlt]
        exact unionFinsets_congr fun c hc => ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)

/-- Decomposability (`Definition 4`): distinct children of conjunctions have disjoint supports. -/
def MVIsDecomposable {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.andNode kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (mvVarsAt G.nodes kids[p]) (mvVarsAt G.nodes kids[q])

/-- Determinism (`Section 6`): distinct children of disjunctions are mutually inconsistent. -/
def MVIsDeterministic {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.orNode kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      ∀ τ : Fin n → Nat, ¬(mvEvalAt G.nodes τ kids[p] = true ∧ mvEvalAt G.nodes τ kids[q] = true)

/-- Smoothness (`Definition 4`): every child of a disjunction has the parent's variable set. -/
def MVIsSmooth {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.orNode kids) →
    ∀ c ∈ kids, mvVarsAt G.nodes c = mvVarsAt G.nodes i

/-- Binary conjunction restriction (`Section 2.3`). -/
def MVBinaryAnd {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.andNode kids) → ∃ l r : Nat, kids = [l, r]

/-- V-tree respect (`Definition 6`, matching `BF21.RespectsVtree`). -/
def MVRespectsVtree {n : Nat} (T : Vtree n) (G : MVNNF n) : Prop :=
  T.IsValid ∧
  (∀ i : Nat, ∀ w : Fin n, ∀ a : Nat, G.nodes[i]? = some (.lit w a) → w ∈ T.vars) ∧
  (∀ i : Nat, ∀ l r : Nat, G.nodes[i]? = some (.andNode [l, r]) →
    ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
      ((mvVarsAt G.nodes l ⊆ vL.vars ∧ mvVarsAt G.nodes r ⊆ vR.vars) ∨
       (mvVarsAt G.nodes l ⊆ vR.vars ∧ mvVarsAt G.nodes r ⊆ vL.vars)))

/-- Constant-free `MVNNF` DAG. -/
def MVNoConst {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, ∀ b : Bool, G.nodes[i]? ≠ some (.const b)

/-- Non-empty disjunctions in an `MVNNF` DAG. -/
def MVNonEmptyOr {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, G.nodes[i]? = some (.orNode kids) → kids ≠ []

/-- Structured DNNF (`Definition 7`). -/
def MVIsSDNNF {n : Nat} (T : Vtree n) (G : MVNNF n) : Prop :=
  MVWellFormed G ∧ MVBinaryAnd G ∧ MVRespectsVtree T G

/-- Smooth structured DNNF (`Section 2.3`). -/
def MVIsSmoothSDNNF {n : Nat} (T : Vtree n) (G : MVNNF n) : Prop := MVIsSDNNF T G ∧ MVIsSmooth G

/-- Every `MVIsSDNNF T G` is decomposable (`MVIsDecomposable G`). -/
theorem mvIsDecomposable_of_respectsVtree {n : Nat} {T : Vtree n} {G : MVNNF n}
    (hbin : MVBinaryAnd G) (hresp : MVRespectsVtree T G) : MVIsDecomposable G := by
  intro i kids hnd p q hpq; rcases hbin i kids hnd with ⟨l, r, rfl⟩
  have hp0 : p.val = 0 := by have := p.isLt; have := q.isLt; simp at *; omega
  have hq1 : q.val = 1 := by have := p.isLt; have := q.isLt; simp at *; omega
  have hpE : ([l, r])[p] = l := by change ([l, r])[p.val]'p.isLt = l; simp [hp0]
  have hqE : ([l, r])[q] = r := by change ([l, r])[q.val]'q.isLt = r; simp [hq1]
  rw [hpE, hqE]; rcases hresp.2.2 i l r hnd with ⟨vL, vR, hsub, hdir⟩
  have hdisj := (hsub.isValid hresp.1).2.2
  rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact hdisj.mono hl hr
  · exact hdisj.symm.mono hl hr

/-- Every vertex in a well-formed `MVNNF` respecting `T` has variable support inside `T.vars`. -/
theorem mvVarsAt_subset_vtree_of_respects {n : Nat} {T : Vtree n} {G : MVNNF n}
    (hwf : MVWellFormed G) (hbin : MVBinaryAnd G) (hresp : MVRespectsVtree T G) :
    ∀ i : Nat, mvVarsAt G.nodes i ⊆ T.vars := by
  intro i; induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [mvVarsAt]; cases hnd : G.nodes[i]? with
    | none => exact Finset.empty_subset _
    | some nd =>
      cases nd with
      | const _ => exact Finset.empty_subset _
      | lit w a => rw [Finset.singleton_subset_iff]; exact hresp.2.1 i w a hnd
      | andNode kids =>
        rcases hbin i kids hnd with ⟨l, r, rfl⟩; have hlt := hwf.2 i _ hnd
        have hl : l < i := hlt l (List.mem_cons_self ..)
        have hr : r < i := hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        intro w hw; rcases (mem_unionFinsets [l, r] _ w).1 hw with ⟨c, hc, hwc⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> (simp only [*, ↓reduceDIte] at hwc; exact ih _ ‹_› hwc)
      | orNode kids =>
        have hlt := hwf.2 i _ hnd; intro w hw
        rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
        have hci : c < i := hlt c hc; simp only [hci, ↓reduceDIte] at hwc; exact ih c hci hwc

/-- A constant single-vertex DAG is a deterministic smooth structured DNNF for any valid v-tree. -/
theorem constDAG_isSmoothSDNNF {n : Nat} {T : Vtree n} (hT : T.IsValid) (b : Bool) :
    MVIsSmoothSDNNF T (MVNNF.constDAG n b) ∧ MVIsDeterministic (MVNNF.constDAG n b) :=
  ⟨⟨⟨⟨by simp [MVNNF.constDAG], fun i nd hnd c hc => by
        cases i with
        | zero => simp [MVNNF.constDAG] at hnd; subst hnd; simp [MVNNFNode.children] at hc
        | succ _ => simp [MVNNF.constDAG] at hnd⟩,
      fun i _ hnd => by cases i <;> simp [MVNNF.constDAG] at hnd,
      ⟨hT, fun i _ _ hnd => by cases i <;> simp [MVNNF.constDAG] at hnd,
       fun i _ _ hnd => by cases i <;> simp [MVNNF.constDAG] at hnd⟩⟩,
    fun i _ hnd => by cases i <;> simp [MVNNF.constDAG] at hnd⟩,
   fun i _ hnd => by cases i <;> simp [MVNNF.constDAG] at hnd⟩

/-- Directed reachability relation inside an `MVNNF` DAG. -/
inductive MVReach {n : Nat} (nodes : List (MVNNFNode n)) : Nat → Nat → Prop where
  | refl (u : Nat) : MVReach nodes u u
  | step {u c w : Nat} {nd : MVNNFNode n} (hnd : nodes[u]? = some nd)
      (hc : c ∈ nd.children) (hrest : MVReach nodes c w) : MVReach nodes u w

/-- Transitivity of `MVReach`. -/
theorem MVReach.trans {n : Nat} {nodes : List (MVNNFNode n)} {u v w : Nat}
    (h₁ : MVReach nodes u v) (h₂ : MVReach nodes v w) : MVReach nodes u w := by
  induction h₁ with | refl _ => exact h₂ | step hnd hc _ ih => exact .step hnd hc (ih h₂)

/-- Every vertex in `G.nodes` is downward-reachable from `G.root`. -/
def MVAllReachable {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, i < G.nodes.length → MVReach G.nodes G.root i

/-- Every vertex in `G.nodes` is satisfiable by at least one assignment. -/
def MVAllSat {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, i < G.nodes.length → ∃ τ : Fin n → Nat, mvEvalAt G.nodes τ i = true

/-- Reusable prefix invariant for constant-free, non-empty-or smooth structured `MVNNF` prefixes. -/
structure SmoothPrefixInv {n : Nat} (T : Vtree n) (nodes : List (MVNNFNode n)) : Prop where
  -- Topological well-formedness.
  wf : MVWFPrefix nodes
  -- Binary conjunctions.
  bin : ∀ (idx : Nat) (kids : List Nat), nodes[idx]? = some (.andNode kids) → ∃ l r, kids = [l, r]
  -- Literal variables belong to `T.vars`.
  respL : ∀ (idx : Nat) (w : Fin n) (a : Nat), nodes[idx]? = some (.lit w a) → w ∈ T.vars
  -- Conjunctions respect internal nodes of `T`.
  respA : ∀ (idx l r : Nat), nodes[idx]? = some (.andNode [l, r]) →
    ∃ vL vR, (Vtree.node vL vR).Subtree T ∧
      ((mvVarsAt nodes l ⊆ vL.vars ∧ mvVarsAt nodes r ⊆ vR.vars) ∨
       (mvVarsAt nodes l ⊆ vR.vars ∧ mvVarsAt nodes r ⊆ vL.vars))
  -- Smoothness of all disjunctions.
  smooth : ∀ (idx : Nat) (kids : List Nat), nodes[idx]? = some (.orNode kids) →
    ∀ c ∈ kids, mvVarsAt nodes c = mvVarsAt nodes idx
  -- Constant-freedom.
  noConst : ∀ (idx : Nat) (b : Bool), nodes[idx]? ≠ some (.const b)
  -- Non-empty disjunctions.
  nonEmptyOr : ∀ (idx : Nat) (kids : List Nat), nodes[idx]? = some (.orNode kids) → kids ≠ []

/-- Empty prefix satisfies `SmoothPrefixInv T []`. -/
theorem smoothPrefixInv_nil {n : Nat} (T : Vtree n) : SmoothPrefixInv T [] :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ _ h => by simp at h,
   fun _ _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
   fun _ _ h => by simp at h⟩

/-- Appending one node satisfying local conditions preserves `SmoothPrefixInv`. -/
theorem SmoothPrefixInv.append_one {n : Nat} {T : Vtree n} {nodes : List (MVNNFNode n)}
    (h : SmoothPrefixInv T nodes) (nd : MVNNFNode n) (hlt : ∀ c ∈ nd.children, c < nodes.length)
    (hbin : ∀ kids, nd = .andNode kids → ∃ l r, kids = [l, r])
    (hrespL : ∀ w a, nd = .lit w a → w ∈ T.vars)
    (hrespA : ∀ l r, nd = .andNode [l, r] →
      ∃ vL vR, (Vtree.node vL vR).Subtree T ∧
        ((mvVarsAt nodes l ⊆ vL.vars ∧ mvVarsAt nodes r ⊆ vR.vars) ∨
         (mvVarsAt nodes l ⊆ vR.vars ∧ mvVarsAt nodes r ⊆ vL.vars)))
    (hsmooth : ∀ kids, nd = .orNode kids →
      ∀ c ∈ kids, mvVarsAt nodes c = mvVarsAt (nodes ++ [nd]) nodes.length)
    (hnoC : ∀ b, nd ≠ .const b) (hneOr : ∀ kids, nd = .orNode kids → kids ≠ []) :
    SmoothPrefixInv T (nodes ++ [nd]) :=
  ⟨fun i nd' hnd' c hc => by
      rcases getElem?_append_one_cases hnd' with ⟨_, h0⟩ | ⟨rfl, rfl⟩
      · exact h.wf i nd' h0 c hc
      · exact hlt c hc,
   fun idx ks hnd => by
      rcases getElem?_append_one_cases hnd with ⟨_, h0⟩ | ⟨_, h0⟩
      · exact h.bin idx ks h0
      · exact hbin ks h0.symm,
   fun idx w a hnd => by
      rcases getElem?_append_one_cases hnd with ⟨_, h0⟩ | ⟨_, h0⟩
      · exact h.respL idx w a h0
      · exact hrespL w a h0.symm,
   fun idx l r hnd => by
      rcases getElem?_append_one_cases hnd with ⟨hi, h0⟩ | ⟨_, h0⟩
      · rcases h.respA idx l r h0 with ⟨vL, vR, hsub, hdir⟩
        have hl := h.wf idx _ h0 l (List.mem_cons_self ..)
        have hr := h.wf idx _ h0 r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [mvVarsAt_append h.wf (Nat.lt_trans hl hi), mvVarsAt_append h.wf (Nat.lt_trans hr hi)]
        exact ⟨vL, vR, hsub, hdir⟩
      · rcases hrespA l r h0.symm with ⟨vL, vR, hsub, hdir⟩
        have hl : l < nodes.length := hlt l (by rw [← h0]; exact List.mem_cons_self ..)
        have hr : r < nodes.length := hlt r (by rw [← h0]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [mvVarsAt_append h.wf hl, mvVarsAt_append h.wf hr]; exact ⟨vL, vR, hsub, hdir⟩,
   fun idx ks hnd c hc => by
      rcases getElem?_append_one_cases hnd with ⟨hi, h0⟩ | ⟨rfl, h0⟩
      · have hci := h.wf idx _ h0 c hc
        rw [mvVarsAt_append h.wf (Nat.lt_trans hci hi), mvVarsAt_append h.wf hi]
        exact h.smooth idx ks h0 c hc
      · rw [mvVarsAt_append h.wf (hlt c (by rw [← h0]; exact hc))]; exact hsmooth ks h0.symm c hc,
   fun idx b hnd => by
      rcases getElem?_append_one_cases hnd with ⟨_, h0⟩ | ⟨_, h0⟩
      · exact h.noConst idx b h0
      · exact hnoC b h0.symm,
   fun idx ks hnd => by
      rcases getElem?_append_one_cases hnd with ⟨_, h0⟩ | ⟨_, h0⟩
      · exact h.nonEmptyOr idx ks h0
      · exact hneOr ks h0.symm⟩

/-! ## Section 2: Normalized Binary CSPs, Constraint Trees, and BCT Constraints (`Section 2.1`) -/

/-- Computable sorted duplicate-free list enumeration of a `Finset Nat`. -/
def finsetNatToList (s : Finset Nat) : List Nat :=
  (List.range (s.sup id + 1)).filter fun a => decide (a ∈ s)

/-- Membership characterization of `finsetNatToList`. -/
theorem mem_finsetNatToList (s : Finset Nat) (a : Nat) : a ∈ finsetNatToList s ↔ a ∈ s := by
  simp only [finsetNatToList, List.mem_filter, List.mem_range, decide_eq_true_eq,
    and_iff_right_iff_imp]
  intro ha; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)

/-- `finsetNatToList s` has no duplicate elements. -/
theorem nodup_finsetNatToList (s : Finset Nat) : (finsetNatToList s).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Length of `finsetNatToList s` equals `s.card`. -/
theorem length_finsetNatToList (s : Finset Nat) : (finsetNatToList s).length = s.card := by
  have h1 : (finsetNatToList s).toFinset = s := by ext a; simp [mem_finsetNatToList]
  have h2 := List.toFinset_card_of_nodup (nodup_finsetNatToList s)
  rw [h1] at h2; exact h2.symm

/-- Normalized binary CSP on `m` finite-domain variables (`Section 2.1`). -/
structure BinaryCSP (m : Nat) where
  -- Finite variable domains `dom(z_i)`.
  dom : Fin m → Finset Nat
  -- Undirected constraint-graph adjacency predicate.
  adj : Fin m → Fin m → Bool
  -- Symmetry of constraint-graph adjacency.
  adj_symm : ∀ i j : Fin m, adj i j = adj j i
  -- Constraint graph is loopless.
  adj_loopless : ∀ i : Fin m, adj i i = false
  -- Binary constraint relation `rel(c)` for edge `(i, j)`.
  rel : Fin m → Fin m → Nat → Nat → Bool
  -- Symmetry of binary constraint relations across undirected edges.
  rel_symm : ∀ i j : Fin m, ∀ a b : Nat, adj i j = true → rel i j a b = rel j i b a

/-- Solution predicate `sol(P)` for a binary CSP `P` (`Section 2.1`). -/
def BinaryCSP.IsSolution {m : Nat} (P : BinaryCSP m) (τ : Fin m → Nat) : Prop :=
  (∀ i : Fin m, τ i ∈ P.dom i) ∧ (∀ i j : Fin m, P.adj i j = true → P.rel i j (τ i) (τ j) = true)

/-- Domain-size upper bound `d` on a binary CSP `P`. -/
def BinaryCSP.DomBounded {m : Nat} (P : BinaryCSP m) (d : Nat) : Prop :=
  ∀ i : Fin m, (P.dom i).card ≤ d

/-- Number of satisfying pairs `|rel(c)|` on edge `(i, j)` of `P`. -/
def BinaryCSP.edgeRelCard {m : Nat} (P : BinaryCSP m) (i j : Fin m) : Nat :=
  ((P.dom i ×ˢ P.dom j).filter fun ab => P.rel i j ab.1 ab.2).card

/-- Every binary constraint relation has size at most `|dom(i)| * |dom(j)|`. -/
theorem BinaryCSP.edgeRelCard_le_mul {m : Nat} (P : BinaryCSP m) (i j : Fin m) :
    P.edgeRelCard i j ≤ (P.dom i).card * (P.dom j).card :=
  le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_product])

/-- Finite rooted tree on `Fin m` (`m > 0`) indexed in topological preorder (`parent < child`). -/
structure ConstraintTree (m : Nat) where
  -- Strictly positive vertex count.
  pos : 0 < m
  -- Parent pointer (`none` strictly at root `0`).
  parent : Fin m → Option (Fin m)
  -- Root `0` has no parent.
  root_none : parent ⟨0, pos⟩ = none
  -- Every non-root vertex has a parent of strictly smaller index.
  nonroot_parent : ∀ t : Fin m, t.val ≠ 0 → ∃ p : Fin m, parent t = some p ∧ p.val < t.val

/-- Root vertex `0` of a `ConstraintTree`. -/
def ConstraintTree.root {m : Nat} (T : ConstraintTree m) : Fin m := ⟨0, T.pos⟩

/-- Parent index is strictly smaller than child index. -/
theorem ConstraintTree.parent_lt {m : Nat} (T : ConstraintTree m) {t p : Fin m}
    (hp : T.parent t = some p) : p.val < t.val := by
  by_cases h0 : t.val = 0
  · have ht : t = ⟨0, T.pos⟩ := Fin.ext h0; rw [ht, T.root_none] at hp; cases hp
  · rcases T.nonroot_parent t h0 with ⟨p', hp', hlt⟩; rw [hp] at hp'; cases hp'; exact hlt

/-- Ordered list of children of vertex `i` in `T`. -/
def ConstraintTree.children {m : Nat} (T : ConstraintTree m) (i : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun c => T.parent c == some i

/-- Membership characterization of `ConstraintTree.children`. -/
theorem ConstraintTree.mem_children {m : Nat} (T : ConstraintTree m) (i c : Fin m) :
    c ∈ T.children i ↔ T.parent c = some i := by simp [ConstraintTree.children, List.mem_finRange]

/-- `ConstraintTree.children` has no duplicates. -/
theorem ConstraintTree.nodup_children {m : Nat} (T : ConstraintTree m) (i : Fin m) :
    (T.children i).Nodup := List.Nodup.filter _ (List.nodup_finRange m)

/-- Every child of `i` has strictly larger index than `i`. -/
theorem ConstraintTree.lt_of_mem_children {m : Nat} (T : ConstraintTree m) {i c : Fin m}
    (hc : c ∈ T.children i) : i.val < c.val := T.parent_lt ((T.mem_children i c).1 hc)

/-- Sum of child counts across all vertices of a tree on `m` nodes equals `m - 1`. -/
theorem ConstraintTree.sum_children_length {m : Nat} (T : ConstraintTree m) :
    ∑ i : Fin m, (T.children i).length = m - 1 := by
  have hcard : ∀ i : Fin m, (T.children i).length = (T.children i).toFinset.card := fun i =>
    (List.toFinset_card_of_nodup (T.nodup_children i)).symm
  simp_rw [hcard]
  rw [← Finset.card_biUnion fun i _ j _ hij => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro c hci hcj
    simp only [List.mem_toFinset, T.mem_children] at hci hcj; rw [hci] at hcj; cases hcj; exact hij rfl]
  have hunion : Finset.univ.biUnion (fun i => (T.children i).toFinset) = Finset.univ.erase T.root := by
    ext c; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      T.mem_children, Finset.mem_erase]
    exact ⟨fun ⟨p, hp⟩ => ⟨(fun h => by
        rw [h] at hp; change T.parent ⟨0, T.pos⟩ = some p at hp; rw [T.root_none] at hp; cases hp), trivial⟩,
      fun ⟨hne, _⟩ => by rcases T.nonroot_parent c (fun h => hne (Fin.ext h)) with ⟨p, hp, _⟩; exact ⟨p, hp⟩⟩
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Descendant relation `u ≤_T v` in a `ConstraintTree`. -/
inductive ConstraintTree.IsDesc {m : Nat} (T : ConstraintTree m) : Fin m → Fin m → Prop where
  | refl (u : Fin m) : T.IsDesc u u
  | step {u p v : Fin m} (hp : T.parent u = some p) (h : T.IsDesc p v) : T.IsDesc u v

/-- Ancestors have smaller-or-equal indices (`u ≤_T v → v.val ≤ u.val`). -/
theorem ConstraintTree.IsDesc.val_le {m : Nat} {T : ConstraintTree m} {u v : Fin m}
    (h : T.IsDesc u v) : v.val ≤ u.val := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hp _ ih => exact le_trans ih (Nat.le_of_lt (T.parent_lt hp))

/-- Transitivity of `ConstraintTree.IsDesc`. -/
theorem ConstraintTree.IsDesc.trans {m : Nat} {T : ConstraintTree m} {u v w : Fin m}
    (h₁ : T.IsDesc u v) (h₂ : T.IsDesc v w) : T.IsDesc u w := by
  induction h₁ with | refl _ => exact h₂ | step hp _ ih => exact .step hp (ih h₂)

/-- Every vertex is a descendant of `T.root`. -/
theorem ConstraintTree.isDesc_root {m : Nat} (T : ConstraintTree m) (u : Fin m) :
    T.IsDesc u T.root := by
  suffices ∀ k (u : Fin m), u.val = k → T.IsDesc u T.root from this u.val u rfl
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu; by_cases h0 : u.val = 0
    · have : u = T.root := Fin.ext h0; rw [this]; exact .refl _
    · rcases T.nonroot_parent u h0 with ⟨p, hp, hlt⟩
      exact .step hp (ih p.val (hu ▸ hlt) p rfl)

/-- Ancestors of any vertex are linearly ordered by `IsDesc`. -/
theorem ConstraintTree.ancestors_linear {m : Nat} {T : ConstraintTree m} {u v₁ v₂ : Fin m}
    (h₁ : T.IsDesc u v₁) (h₂ : T.IsDesc u v₂) : T.IsDesc v₁ v₂ ∨ T.IsDesc v₂ v₁ := by
  induction h₁ with
  | refl _ => exact Or.inl h₂
  | step hp h1 ih =>
    cases h₂ with
    | refl _ => exact Or.inr (.step hp h1)
    | step hp2 h2 => rw [hp] at hp2; cases hp2; exact ih h2

/-- Any strict descendant of `i` descends from a child of `i`. -/
theorem ConstraintTree.exists_child_of_desc_ne {m : Nat} {T : ConstraintTree m} {u i : Fin m}
    (h : T.IsDesc u i) (hne : u ≠ i) : ∃ c ∈ T.children i, T.IsDesc u c := by
  induction h with
  | refl _ => exact False.elim (hne rfl)
  | @step u₀ p₀ v₀ hp _ ih =>
    by_cases hpv : p₀ = v₀
    · subst hpv; exact ⟨u₀, (T.mem_children _ _).2 hp, .refl _⟩
    · rcases ih hpv with ⟨c, hc, hpc⟩; exact ⟨c, hc, .step hp hpc⟩

/-- Recursive subtree variable set `z_i` rooted at `i` in `T`. -/
def ConstraintTree.subtreeVars {m : Nat} (T : ConstraintTree m) (i : Fin m) : Finset (Fin m) :=
  insert i <| (T.children i).attach.foldr
    (fun ⟨c, hc⟩ acc =>
      have : m - 1 - c.val < m - 1 - i.val := by have := T.lt_of_mem_children hc; have := c.isLt; omega
      T.subtreeVars c ∪ acc) ∅
termination_by m - 1 - i.val

/-- Unfolding equation for `ConstraintTree.subtreeVars`. -/
theorem ConstraintTree.subtreeVars_eq {m : Nat} (T : ConstraintTree m) (i : Fin m) :
    T.subtreeVars i = insert i ((T.children i).foldr (fun c acc => T.subtreeVars c ∪ acc) ∅) := by
  conv_lhs => rw [ConstraintTree.subtreeVars]
  exact congrArg (insert i) (foldr_attach_val (T.children i) (fun c acc => T.subtreeVars c ∪ acc) ∅)

/-- Membership in `subtreeVars T i` equals descendant reachability `T.IsDesc u i`. -/
theorem ConstraintTree.mem_subtreeVars_iff {m : Nat} (T : ConstraintTree m) (i u : Fin m) :
    u ∈ T.subtreeVars i ↔ T.IsDesc u i := by
  suffices ∀ d (i : Fin m), m - 1 - i.val = d → (u ∈ T.subtreeVars i ↔ T.IsDesc u i) from
    this (m - 1 - i.val) i rfl
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i hi; rw [T.subtreeVars_eq, Finset.mem_insert, mem_foldr_union]
    constructor
    · rintro (rfl | ⟨c, hc, hu⟩)
      · exact .refl _
      · exact ((ih _ (by have := T.lt_of_mem_children hc; have := c.isLt; omega) c rfl).1 hu).trans
          (.step ((T.mem_children i c).1 hc) (.refl _))
    · intro hdesc; by_cases hui : u = i
      · exact Or.inl hui
      · rcases T.exists_child_of_desc_ne hdesc hui with ⟨c, hc, huc⟩
        exact Or.inr ⟨c, hc,
          (ih _ (by have := T.lt_of_mem_children hc; have := c.isLt; omega) c rfl).2 huc⟩

/-- The root's subtree covers all `m` variables. -/
theorem ConstraintTree.subtreeVars_root {m : Nat} (T : ConstraintTree m) :
    T.subtreeVars T.root = Finset.univ := by ext u; simp [T.mem_subtreeVars_iff, T.isDesc_root]

/-- A parent vertex does not lie in any child's subtree. -/
theorem ConstraintTree.not_mem_subtreeVars_child {m : Nat} (T : ConstraintTree m) {i c : Fin m}
    (hc : c ∈ T.children i) : i ∉ T.subtreeVars c := by
  rw [T.mem_subtreeVars_iff]; intro h; have := h.val_le; have := T.lt_of_mem_children hc; omega

/-- Distinct children of `i` have disjoint subtrees. -/
theorem ConstraintTree.disjoint_subtreeVars_children {m : Nat} (T : ConstraintTree m)
    {i c₁ c₂ : Fin m} (hc₁ : c₁ ∈ T.children i) (hc₂ : c₂ ∈ T.children i) (hne : c₁ ≠ c₂) :
    Disjoint (T.subtreeVars c₁) (T.subtreeVars c₂) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂; rw [T.mem_subtreeVars_iff] at hu₁ hu₂
  rcases T.ancestors_linear hu₁ hu₂ with h12 | h21
  · cases h12 with
    | refl _ => exact hne rfl
    | step hp hrest =>
      rw [(T.mem_children i c₁).1 hc₁] at hp; cases hp
      have := hrest.val_le; have := T.lt_of_mem_children hc₂; omega
  · cases h21 with
    | refl _ => exact hne rfl
    | step hp hrest =>
      rw [(T.mem_children i c₂).1 hc₂] at hp; cases hp
      have := hrest.val_le; have := T.lt_of_mem_children hc₁; omega

/-- A Binary Constraint Tree (`Definition 1`). -/
structure BCT (m : Nat) where
  -- Underlying normalized binary CSP.
  csp : BinaryCSP m
  -- Preorder-indexed rooted constraint tree.
  tree : ConstraintTree m
  -- Exact correspondence between binary constraint edges and tree edges.
  adj_eq_tree : ∀ i j : Fin m, csp.adj i j = true ↔ tree.parent i = some j ∨ tree.parent j = some i

/-- Total relation size `s = ∑_{c ∈ C} |rel(c)|` across all `m - 1` tree edges of a BCT. -/
def BCT.treeRelSize {m : Nat} (P : BCT m) : Nat :=
  ∑ i : Fin m, ((P.tree.children i).map fun c => P.csp.edgeRelCard i c).sum

/-- Total relation size is bounded by `(m - 1) * d^2` when all domains have size at most `d`. -/
theorem BCT.treeRelSize_le {m d : Nat} (P : BCT m) (hd : P.csp.DomBounded d) :
    P.treeRelSize ≤ (m - 1) * d ^ 2 := by
  have hstep : ∀ i : Fin m,
      ((P.tree.children i).map fun c => P.csp.edgeRelCard i c).sum ≤
        (P.tree.children i).length * (d * d) := fun i => by
    induction P.tree.children i with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := le_trans (P.csp.edgeRelCard_le_mul i c) (Nat.mul_le_mul (hd i) (hd c)); omega
  calc P.treeRelSize ≤ ∑ i : Fin m, (P.tree.children i).length * (d * d) :=
        finset_sum_le fun i _ => hstep i
    _ = (∑ i : Fin m, (P.tree.children i).length) * (d * d) := (finset_sum_mul ..).symm
    _ = (m - 1) * d ^ 2 := by rw [P.tree.sum_children_length, pow_two]

/-- BCT constraint representation (`Definition 1`): `R = sol(P)[x]`. -/
def BCTConstraintRepresents {n m : Nat} (orig : Fin n ↪ Fin m) (P : BCT m)
    (R : (Fin n → Nat) → Prop) : Prop :=
  ∀ τ : Fin n → Nat, R τ ↔ ∃ σ : Fin m → Nat, P.csp.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j

/-- Local subtree solution `sol(P_i)` restricted to subtree `G_i` rooted at `i`. -/
def BCT.IsSubtreeSol {m : Nat} (P : BCT m) (i : Fin m) (σ : Fin m → Nat) : Prop :=
  (∀ u : Fin m, P.tree.IsDesc u i → σ u ∈ P.csp.dom u) ∧
  (∀ u p : Fin m, P.tree.IsDesc u i → P.tree.parent u = some p → P.tree.IsDesc p i →
    P.csp.rel p u (σ p) (σ u) = true)

/-- Root subtree solutions coincide identically with full BCT solutions `sol(P)`. -/
theorem BCT.isSubtreeSol_root_iff {m : Nat} (P : BCT m) (σ : Fin m → Nat) :
    P.IsSubtreeSol P.tree.root σ ↔ P.csp.IsSolution σ := by
  constructor
  · rintro ⟨hdom, hrel⟩; refine ⟨fun u => hdom u (P.tree.isDesc_root u), fun u v hadj => ?_⟩
    rcases (P.adj_eq_tree u v).1 hadj with hp | hp
    · rw [P.csp.rel_symm u v _ _ hadj]
      exact hrel u v (P.tree.isDesc_root u) hp (P.tree.isDesc_root v)
    · exact hrel v u (P.tree.isDesc_root v) hp (P.tree.isDesc_root u)
  · rintro ⟨hdom, hrel⟩
    exact ⟨fun u _ => hdom u, fun u p _ hp _ => hrel p u ((P.adj_eq_tree p u).2 (Or.inr hp))⟩

/-- Recursive characterization of `IsSubtreeSol` at `i` in terms of its children. -/
theorem BCT.isSubtreeSol_iff_children {m : Nat} (P : BCT m) (i : Fin m) (σ : Fin m → Nat) :
    P.IsSubtreeSol i σ ↔
      σ i ∈ P.csp.dom i ∧
        ∀ c ∈ P.tree.children i, P.csp.rel i c (σ i) (σ c) = true ∧ P.IsSubtreeSol c σ := by
  constructor
  · rintro ⟨hdom, hrel⟩; refine ⟨hdom i (.refl i), fun c hc => ?_⟩
    have hpc := (P.tree.mem_children i c).1 hc; have hci : P.tree.IsDesc c i := .step hpc (.refl i)
    exact ⟨hrel c i hci hpc (.refl i),
      ⟨fun u hu => hdom u (hu.trans hci),
       fun u p hu hp hpi => hrel u p (hu.trans hci) hp (hpi.trans hci)⟩⟩
  · rintro ⟨hdi, hch⟩; refine ⟨fun u hu => ?_, fun u p hu hp hpi => ?_⟩
    · by_cases hui : u = i
      · exact hui ▸ hdi
      · rcases P.tree.exists_child_of_desc_ne hu hui with ⟨c, hc, huc⟩; exact (hch c hc).2.1 u huc
    · by_cases hpi' : p = i
      · subst hpi'; exact (hch u ((P.tree.mem_children _ _).2 hp)).1
      · rcases P.tree.exists_child_of_desc_ne hpi hpi' with ⟨c, hc, hpc⟩
        exact (hch c hc).2.2 u p (.step hp hpc) hp hpc

/-! ## Section 3: BCT V-Trees and Variable-Restriction Reindexing (`Section 3`) -/

/-- Left-associative v-tree composition fold `T_0 ◦ T_1 ◦ ⋯ ◦ T_k` (`Equations (4)–(5)`). -/
def bctFoldVtreeList {m : Nat} (acc : Vtree m) : List (Vtree m) → Vtree m
  | [] => acc | t :: rest => bctFoldVtreeList (.node acc t) rest

/-- Variable set of `bctFoldVtreeList`. -/
theorem bctFoldVtreeList_vars {m : Nat} (acc : Vtree m) (ts : List (Vtree m)) :
    (bctFoldVtreeList acc ts).vars = acc.vars ∪ ts.foldr (fun t s => t.vars ∪ s) ∅ := by
  induction ts generalizing acc with
  | nil => simp [bctFoldVtreeList]
  | cons t rest ih =>
    simp only [bctFoldVtreeList, ih, Vtree.vars, List.foldr_cons, Finset.union_assoc]

/-- `acc` is always a subtree of `bctFoldVtreeList acc ts`. -/
theorem bctFoldVtreeList_subtree_left {m : Nat} (acc : Vtree m) (ts : List (Vtree m)) :
    acc.Subtree (bctFoldVtreeList acc ts) := by
  induction ts generalizing acc with
  | nil => exact Vtree.Subtree.refl _
  | cons t rest ih =>
    exact (show acc.Subtree (.node acc t) from Or.inr (Or.inl (Vtree.Subtree.refl acc))).trans (ih (.node acc t))

/-- Every `t ∈ ts` is a subtree of `bctFoldVtreeList acc ts`. -/
theorem bctFoldVtreeList_subtree_mem {m : Nat} (acc : Vtree m) (ts : List (Vtree m))
    {t : Vtree m} (ht : t ∈ ts) : t.Subtree (bctFoldVtreeList acc ts) := by
  induction ts generalizing acc with
  | nil => cases ht
  | cons t₀ rest ih =>
    rcases List.mem_cons.1 ht with rfl | hmem
    · exact (show t.Subtree (.node acc t) from Or.inr (Or.inr (Vtree.Subtree.refl t))).trans
        (bctFoldVtreeList_subtree_left (.node acc t) rest)
    · exact ih (.node acc t₀) hmem

/-- Validity of `bctFoldVtreeList` under pairwise disjointness. -/
theorem bctFoldVtreeList_isValid {m : Nat} (acc : Vtree m) (ts : List (Vtree m))
    (hacc : acc.IsValid) (hvalid : ∀ t ∈ ts, t.IsValid)
    (hdisjAcc : ∀ t ∈ ts, Disjoint acc.vars t.vars)
    (hpair : ts.Pairwise fun t₁ t₂ => Disjoint t₁.vars t₂.vars) :
    (bctFoldVtreeList acc ts).IsValid := by
  induction ts generalizing acc with
  | nil => exact hacc
  | cons t₀ rest ih =>
    rw [List.pairwise_cons] at hpair
    exact ih (.node acc t₀) ⟨hacc, hvalid t₀ (List.mem_cons_self ..), hdisjAcc t₀ (List.mem_cons_self ..)⟩
      (fun t ht => hvalid t (List.mem_cons_of_mem _ ht))
      (fun t ht => by
        simp only [Vtree.vars, Finset.disjoint_union_left]
        exact ⟨hdisjAcc t (List.mem_cons_of_mem _ ht), hpair.1 t ht⟩)
      hpair.2

/-- Bottom-up v-tree `T_i` associated with subtree `G_i` of `T` (`Equations (4)–(6)`). -/
def bctVtreeAt {m : Nat} (T : ConstraintTree m) (i : Fin m) : Vtree m :=
  let childTrees : List (Vtree m) :=
    (T.children i).attach.map fun ⟨c, hc⟩ =>
      have : m - 1 - c.val < m - 1 - i.val := by have := T.lt_of_mem_children hc; have := c.isLt; omega
      bctVtreeAt T c
  match childTrees with | [] => .leaf i | t0 :: rest => .node (.leaf i) (bctFoldVtreeList t0 rest)
termination_by m - 1 - i.val

/-- Full v-tree `T_m` for a `ConstraintTree`. -/
def bctVtree {m : Nat} (T : ConstraintTree m) : Vtree m := bctVtreeAt T T.root

/-- Unfolding equation for `bctVtreeAt` at a leaf node. -/
theorem bctVtreeAt_unfold_nil {m : Nat} (T : ConstraintTree m) {i : Fin m}
    (hcs : T.children i = []) : bctVtreeAt T i = .leaf i := by
  conv_lhs => rw [bctVtreeAt]
  have hm : (T.children i).attach.map (fun x => bctVtreeAt T x.1) = [] := by
    rw [map_attach_val, hcs]; rfl
  simp only [hm]

/-- Unfolding equation for `bctVtreeAt` at an internal node. -/
theorem bctVtreeAt_unfold_cons {m : Nat} (T : ConstraintTree m) {i c0 : Fin m}
    {rest : List (Fin m)} (hcs : T.children i = c0 :: rest) :
    bctVtreeAt T i = .node (.leaf i) (bctFoldVtreeList (bctVtreeAt T c0) (rest.map (bctVtreeAt T))) := by
  conv_lhs => rw [bctVtreeAt]
  have hm : (T.children i).attach.map (fun x => bctVtreeAt T x.1) =
      bctVtreeAt T c0 :: rest.map (bctVtreeAt T) := by
    rw [map_attach_val, hcs]; rfl
  simp only [hm]

/-- Every `bctVtreeAt T i` is valid and has variable set exactly `T.subtreeVars i`. -/
theorem bctVtreeAt_valid_and_vars {m : Nat} (T : ConstraintTree m) (i : Fin m) :
    (bctVtreeAt T i).IsValid ∧ (bctVtreeAt T i).vars = T.subtreeVars i := by
  suffices ∀ d (i : Fin m), m - 1 - i.val = d →
      (bctVtreeAt T i).IsValid ∧ (bctVtreeAt T i).vars = T.subtreeVars i from
    this (m - 1 - i.val) i rfl
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i hi
    have hch : ∀ c ∈ T.children i, (bctVtreeAt T c).IsValid ∧ (bctVtreeAt T c).vars = T.subtreeVars c :=
      fun c hc => ih _ (by have := T.lt_of_mem_children hc; have := c.isLt; omega) c rfl
    cases hcs : T.children i with
    | nil => rw [bctVtreeAt_unfold_nil T hcs, T.subtreeVars_eq, hcs]; simp [Vtree.IsValid, Vtree.vars]
    | cons c0 rest =>
      have hc0 : c0 ∈ T.children i := by rw [hcs]; exact List.mem_cons_self ..
      have hrest : ∀ c ∈ rest, c ∈ T.children i := fun c hc => by rw [hcs]; exact List.mem_cons_of_mem _ hc
      have hnd : (c0 :: rest).Nodup := by rw [← hcs]; exact T.nodup_children i
      rw [List.nodup_cons] at hnd
      have hfoldEq : (rest.map (bctVtreeAt T)).foldr (fun t s => t.vars ∪ s) ∅ =
          rest.foldr (fun c acc => T.subtreeVars c ∪ acc) ∅ := by
        ext u; rw [mem_foldr_union, mem_foldr_union]
        exact ⟨fun ⟨_, ht, hu⟩ => by
            rcases List.mem_map.1 ht with ⟨c, hc, rfl⟩; exact ⟨c, hc, (hch c (hrest c hc)).2 ▸ hu⟩,
          fun ⟨c, hc, hu⟩ => ⟨bctVtreeAt T c, List.mem_map_of_mem hc, (hch c (hrest c hc)).2.symm ▸ hu⟩⟩
      have hfoldVars : (bctFoldVtreeList (bctVtreeAt T c0) (rest.map (bctVtreeAt T))).vars =
          T.subtreeVars c0 ∪ rest.foldr (fun c acc => T.subtreeVars c ∪ acc) ∅ := by
        rw [bctFoldVtreeList_vars, (hch c0 hc0).2, hfoldEq]
      have hfoldVal : (bctFoldVtreeList (bctVtreeAt T c0) (rest.map (bctVtreeAt T))).IsValid :=
        bctFoldVtreeList_isValid _ _ (hch c0 hc0).1
          (fun _ ht => by rcases List.mem_map.1 ht with ⟨c, hc, rfl⟩; exact (hch c (hrest c hc)).1)
          (fun _ ht => by
            rcases List.mem_map.1 ht with ⟨c, hc, rfl⟩
            rw [(hch c0 hc0).2, (hch c (hrest c hc)).2]
            exact T.disjoint_subtreeVars_children hc0 (hrest c hc) fun heq => hnd.1 (heq ▸ hc))
          (List.pairwise_map.2 <| hnd.2.imp_of_mem fun {a b} ha hb hne => by
            rw [(hch a (hrest a ha)).2, (hch b (hrest b hb)).2]
            exact T.disjoint_subtreeVars_children (hrest a ha) (hrest b hb) hne)
      have hdisjRoot : Disjoint ({i} : Finset (Fin m))
          (bctFoldVtreeList (bctVtreeAt T c0) (rest.map (bctVtreeAt T))).vars := by
        rw [hfoldVars, Finset.disjoint_singleton_left, Finset.mem_union, mem_foldr_union]
        rintro (h0 | ⟨c, hc, hci⟩)
        · exact T.not_mem_subtreeVars_child hc0 h0
        · exact T.not_mem_subtreeVars_child (hrest c hc) hci
      rw [bctVtreeAt_unfold_cons T hcs, T.subtreeVars_eq, hcs]
      refine ⟨⟨trivial, hfoldVal, hdisjRoot⟩, ?_⟩
      simp only [Vtree.vars, hfoldVars, List.foldr_cons]; ext u; simp

/-- Every `bctVtreeAt T i` is a subtree of `bctVtree T`. -/
theorem bctVtreeAt_subtree_root {m : Nat} (T : ConstraintTree m) (i : Fin m) :
    (bctVtreeAt T i).Subtree (bctVtree T) := by
  suffices ∀ {u v : Fin m}, T.IsDesc u v → (bctVtreeAt T u).Subtree (bctVtreeAt T v) from
    this (T.isDesc_root i)
  intro u v huv; induction huv with
  | refl _ => exact Vtree.Subtree.refl _
  | @step u₀ p₀ v₀ hp _ ih =>
    have hu : u₀ ∈ T.children p₀ := (T.mem_children p₀ u₀).2 hp
    have hchild : (bctVtreeAt T u₀).Subtree (bctVtreeAt T p₀) := by
      cases hcs : T.children p₀ with
      | nil => rw [hcs] at hu; cases hu
      | cons c0 rest =>
        rw [bctVtreeAt_unfold_cons T hcs]; rw [hcs, List.mem_cons] at hu
        rcases hu with rfl | hmem
        · exact (bctFoldVtreeList_subtree_left _ _).trans
            (show (bctFoldVtreeList _ _).Subtree (.node (.leaf p₀) _) from Or.inr (Or.inr (Vtree.Subtree.refl _)))
        · exact (bctFoldVtreeList_subtree_mem _ _ (List.mem_map_of_mem hmem)).trans
            (show (bctFoldVtreeList _ _).Subtree (.node (.leaf p₀) _) from Or.inr (Or.inr (Vtree.Subtree.refl _)))
    exact Vtree.Subtree.trans hchild ih

/-- `bctVtree T` is a full valid v-tree covering `Fin m`. -/
theorem bctVtree_isFull {m : Nat} (T : ConstraintTree m) : (bctVtree T).IsFull := by
  have h := bctVtreeAt_valid_and_vars T T.root
  exact ⟨h.1, by unfold bctVtree; rw [Vtree.CoversAll, h.2, T.subtreeVars_root]⟩


/-- Computable inverse lookup for an injection `orig : Fin n ↪ Fin m`. -/
def origInv {n m : Nat} (orig : Fin n ↪ Fin m) (v : Fin m) : Option (Fin n) :=
  (List.finRange n).find? fun j => orig j == v

/-- `origInv orig v = some j` iff `orig j = v`. -/
theorem origInv_eq_some_iff {n m : Nat} (orig : Fin n ↪ Fin m) (v : Fin m) (j : Fin n) :
    origInv orig v = some j ↔ orig j = v := by
  constructor
  · intro h; simpa using List.find?_some h
  · intro hv; cases h : origInv orig v with
    | none => have := List.find?_eq_none.1 h j (List.mem_finRange j); simp [hv] at this
    | some j' => exact congrArg some (orig.injective ((by simpa using List.find?_some h : orig j' = v).trans hv.symm))

/-- `origInv orig v = none` iff `v ∉ Finset.univ.image orig`. -/
theorem origInv_eq_none_iff {n m : Nat} (orig : Fin n ↪ Fin m) (v : Fin m) :
    origInv orig v = none ↔ v ∉ (Finset.univ.image orig) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  constructor
  · intro h j hj; have := (origInv_eq_some_iff orig v j).2 hj; rw [h] at this; cases this
  · intro h; cases ho : origInv orig v with
    | none => rfl
    | some j => exact False.elim (h j ((origInv_eq_some_iff orig v j).1 ho))

/-- Reindexes a `Vtree m` onto `Fin n` along an injection `orig`. -/
def reindexVtree {n m : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m) : Vtree m → Vtree n
  | .leaf v => .leaf ((origInv orig v).getD ⟨0, hn⟩)
  | .node l r => .node (reindexVtree hn orig l) (reindexVtree hn orig r)

/-- Reindexing preserves `Vtree.Subtree`. -/
theorem reindexVtree_subtree {n m : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m) {u v : Vtree m}
    (h : u.Subtree v) : (reindexVtree hn orig u).Subtree (reindexVtree hn orig v) := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at h; subst h; exact Vtree.Subtree.refl _
  | node l r ihl ihr =>
    rcases h with rfl | hl | hr
    · exact Vtree.Subtree.refl _
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- For a v-tree whose variables lie in `Finset.univ.image orig`, `reindexVtree` preserves validity
and maps variables by preimage `orig⁻¹`. -/
theorem reindexVtree_valid_and_vars {n m : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m) (T : Vtree m)
    (hval : T.IsValid) (hsub : T.vars ⊆ Finset.univ.image orig) :
    (reindexVtree hn orig T).IsValid ∧
    (reindexVtree hn orig T).vars = Finset.univ.filter fun j : Fin n => orig j ∈ T.vars := by
  induction T with
  | leaf v =>
    rcases Finset.mem_image.1 (hsub (Finset.mem_singleton_self v)) with ⟨j₀, _, rfl⟩
    refine ⟨trivial, ?_⟩; ext j
    simp only [reindexVtree, (origInv_eq_some_iff orig _ j₀).2 rfl, Option.getD_some, Vtree.vars,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, orig.injective.eq_iff]
  | node l r ihl ihr =>
    have hl := ihl hval.1 (Finset.subset_union_left.trans hsub)
    have hr := ihr hval.2.1 (Finset.subset_union_right.trans hsub)
    refine ⟨⟨hl.1, hr.1, ?_⟩, ?_⟩
    · rw [hl.2, hr.2, Finset.disjoint_left]; intro j hjl hjr
      exact Finset.disjoint_left.1 hval.2.2 (Finset.mem_filter.1 hjl).2 (Finset.mem_filter.1 hjr).2
    · ext j; simp [reindexVtree, Vtree.vars, hl.2, hr.2]

/-- Restricts a `Vtree m` to original variables `orig` via `BF21.restrictVtree` and reindexes. -/
def restrictVtreeToOrig {n m : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m) (T : Vtree m) : Vtree n :=
  match restrictVtree (Finset.univ.image orig) T with
  | some T' => reindexVtree hn orig T' | none => .leaf ⟨0, hn⟩

/-- `restrictVtreeToOrig` yields a full valid v-tree witnessing `restrictVtree = some T0`. -/
theorem restrictVtreeToOrig_spec {n m : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m)
    {T : Vtree m} (hTfull : T.IsFull) :
    (restrictVtreeToOrig hn orig T).IsFull ∧
    ∃ T0, restrictVtree (Finset.univ.image orig) T = some T0 ∧ T0.IsValid ∧
      T0.vars = Finset.univ.image orig ∧ restrictVtreeToOrig hn orig T = reindexVtree hn orig T0 := by
  cases h : restrictVtree (Finset.univ.image orig) T with
  | none =>
    have hd := (restrictVtree_eq_none_iff _ _).1 h; rw [hTfull.2] at hd
    exact False.elim (Finset.disjoint_left.1 hd
      (Finset.mem_image_of_mem orig (Finset.mem_univ ⟨0, hn⟩)) (Finset.mem_univ _))
  | some T0 =>
    have hv := restrictVtree_isValid_and_vars _ T hTfull.1 h
    have hT0v : T0.vars = Finset.univ.image orig := by rw [hv.2, hTfull.2, Finset.inter_univ]
    have hrv := reindexVtree_valid_and_vars hn orig T0 hv.1 (by rw [hT0v])
    have heq : restrictVtreeToOrig hn orig T = reindexVtree hn orig T0 := by simp [restrictVtreeToOrig, h]
    exact ⟨⟨heq ▸ hrv.1, by rw [Vtree.CoversAll, heq, hrv.2, hT0v]; ext j; simp⟩, T0, rfl, hv.1, hT0v, heq⟩

/-- `restrictVtree S` preserves `Subtree` for subtrees intersecting `S`. -/
theorem restrictVtree_subtree {m : Nat} (S : Finset (Fin m)) {u v u' v' : Vtree m}
    (huv : u.Subtree v) (hu : restrictVtree S u = some u') (hv : restrictVtree S v = some v') :
    u'.Subtree v' := by
  have hneU : (S ∩ u.vars).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have := (restrictVtree_eq_none_iff S u).2 (Finset.disjoint_iff_inter_eq_empty.2 he)
    rw [this] at hu; cases hu
  induction v generalizing v' with
  | leaf _ => simp [Vtree.Subtree] at huv; subst huv; rw [hu] at hv; cases hv; exact Vtree.Subtree.refl _
  | node l r ihl ihr =>
    rcases huv with rfl | hl | hr
    · rw [hu] at hv; cases hv; exact Vtree.Subtree.refl _
    · simp only [restrictVtree] at hv; cases hrl : restrictVtree S l with
      | none =>
        rcases hneU with ⟨w, hw⟩; rcases Finset.mem_inter.1 hw with ⟨hwS, hwu⟩
        exact False.elim (Finset.disjoint_left.1 ((restrictVtree_eq_none_iff S l).1 hrl) hwS (hl.vars_subset hwu))
      | some l' =>
        cases hrr : restrictVtree S r with
        | none => rw [hrl, hrr] at hv; cases hv; exact ihl hl hrl
        | some r' => rw [hrl, hrr] at hv; cases hv; exact Or.inr (Or.inl (ihl hl hrl))
    · simp only [restrictVtree] at hv; cases hrr : restrictVtree S r with
      | none =>
        rcases hneU with ⟨w, hw⟩; rcases Finset.mem_inter.1 hw with ⟨hwS, hwu⟩
        exact False.elim (Finset.disjoint_left.1 ((restrictVtree_eq_none_iff S r).1 hrr) hwS (hr.vars_subset hwu))
      | some r' =>
        cases hrl : restrictVtree S l with
        | none => rw [hrl, hrr] at hv; cases hv; exact ihr hr hrr
        | some l' => rw [hrl, hrr] at hv; cases hv; exact Or.inr (Or.inr (ihr hr hrr))


/-! ## Section 4: Computable Reachability and Reachability Compaction -/

/-- Computable downward reachability predicate inside a topologically ordered `MVNNF` DAG. -/
def mvReachBool {n : Nat} (nodes : List (MVNNFNode n)) (u w : Nat) : Bool :=
  if u == w then true
  else match nodes[u]? with
    | some nd => nd.children.any fun c => if _h : c < u then mvReachBool nodes c w else false
    | none => false
termination_by u

/-- Equivalence of `mvReachBool` and `MVReach` on well-formed `MVNNF` prefixes. -/
theorem mvReachBool_eq_true_iff {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    (u w : Nat) : mvReachBool nodes u w = true ↔ MVReach nodes u w := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rw [mvReachBool]
    by_cases huw : u = w
    · subst huw; simp [MVReach.refl]
    · have hbeq : (u == w) = false := beq_false_of_ne huw
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hnd : nodes[u]? with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        intro hr; cases hr with
        | refl => exact huw rfl
        | step h1 _ _ => rw [hnd] at h1; cases h1
      | some nd =>
        have hlt := hwf u nd hnd
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨c, hc, hrc⟩
          have hcu : c < u := hlt c hc; simp only [hcu, ↓reduceDIte] at hrc
          exact MVReach.step hnd hc ((ih c hcu).1 hrc)
        · intro hr; cases hr with
          | refl => exact False.elim (huw rfl)
          | @step _ c _ _ h1 hc hrest =>
            rw [hnd] at h1; cases h1; have hcu : c < u := hlt c hc
            exact ⟨c, hc, by simp only [hcu, ↓reduceDIte]; exact (ih c hcu).2 hrest⟩

/-- Every vertex reachable from an in-bounds vertex of a well-formed prefix is in bounds. -/
theorem mvReach_lt_length {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    {u w : Nat} (hr : MVReach nodes u w) (hu : u < nodes.length) : w < nodes.length := by
  induction hr with
  | refl _ => exact hu
  | step hnd hc _ ih => exact ih (Nat.lt_trans (hwf _ _ hnd _ hc) hu)

/-- Reachability moves downward in topological index (`w ≤ u`). -/
theorem mvReach_le {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    {u w : Nat} (hr : MVReach nodes u w) : w ≤ u := by
  induction hr with
  | refl _ => exact Nat.le_refl _
  | step hnd hc _ ih => exact le_trans ih (Nat.le_of_lt (hwf _ _ hnd _ hc))

/-- Variable support is monotone non-increasing along reachability paths. -/
theorem mvReach_vars_subset {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    {u w : Nat} (hr : MVReach nodes u w) : mvVarsAt nodes w ⊆ mvVarsAt nodes u := by
  induction hr with
  | refl _ => exact Finset.Subset.rfl
  | step hnd hc _ ih => exact ih.trans (mvVarsAt_child_subset hwf hnd hc)

/-- First index of `x` in a list of naturals (defaults to `0` if absent). -/
def listPosOf : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, x => if a == x then 0 else listPosOf rest x + 1

private theorem listPosOf_spec {l : List Nat} {x : Nat} (hx : x ∈ l) :
    listPosOf l x < l.length ∧ l[listPosOf l x]? = some x := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    by_cases hax : a = x
    · subst hax; simp [listPosOf]
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      rcases List.mem_cons.1 hx with rfl | hm
      · exact absurd rfl hax
      · rcases ih hm with ⟨hlt, hget⟩
        simp only [listPosOf, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.getElem?_cons_succ]
        exact ⟨Nat.succ_lt_succ hlt, hget⟩

private theorem listPosOf_strictMono {l : List Nat} (hsort : l.Pairwise (· < ·))
    {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (hxy : x < y) :
    listPosOf l x < listPosOf l y := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.1 hx with rfl | hxm
    · have hne : x ≠ y := Nat.ne_of_lt hxy
      simp [listPosOf, beq_false_of_ne hne]
    · have hay : a < y := Nat.lt_trans (hsort.1 x hxm) hxy
      have hneX : a ≠ x := Nat.ne_of_lt (hsort.1 x hxm)
      have hneY : a ≠ y := Nat.ne_of_lt hay
      rcases List.mem_cons.1 hy with rfl | hym
      · exact False.elim (Nat.lt_irrefl y hay)
      · simp only [listPosOf, beq_false_of_ne hneX, beq_false_of_ne hneY,
          Bool.false_eq_true, ↓reduceIte]
        exact Nat.succ_lt_succ (ih hsort.2 hxm hym)

private theorem pairwise_lt_range (k : Nat) : (List.range k).Pairwise (· < ·) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => by
      simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; subst hb; exact ha⟩

/-- Remaps child indices of an `MVNNFNode` through a position function `pos`. -/
def mvRemapNode {n : Nat} (pos : Nat → Nat) : MVNNFNode n → MVNNFNode n
  | .const b => .const b
  | .lit v a => .lit v a
  | .andNode kids => .andNode (kids.map pos)
  | .orNode kids => .orNode (kids.map pos)

/-- Compacts an `MVNNF` DAG to strictly the vertices reachable from `D.root`. -/
def mvCompactReachable {n : Nat} (D : MVNNF n) : MVNNF n :=
  let kept := (List.range D.nodes.length).filter fun i => mvReachBool D.nodes D.root i
  let pos := listPosOf kept
  ⟨kept.map fun i => mvRemapNode pos (D.nodes.getD i (.const false)), pos D.root⟩

/-- Full specification of `mvCompactReachable`: preserves smooth structured DNNF semantics,
constant-freedom, non-empty disjunctions, root variable support, and size `≤ D.size`, while
establishing `MVAllReachable`. -/
theorem mvCompactReachable_spec {n : Nat} {T : Vtree n} {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D) :
    let D' := mvCompactReachable D
    MVIsSmoothSDNNF T D' ∧ MVNoConst D' ∧ MVNonEmptyOr D' ∧ MVAllReachable D' ∧
    D'.size ≤ D.size ∧ mvVarsNNF D' = mvVarsNNF D ∧
    (∀ τ : Fin n → Nat, mvEval D' τ = mvEval D τ) := by
  have hwf := hsm.1.1
  set kept := (List.range D.nodes.length).filter fun i => mvReachBool D.nodes D.root i
  set pos := listPosOf kept
  set nodes' := kept.map fun i => mvRemapNode pos (D.nodes.getD i (.const false))
  have hsort : kept.Pairwise (· < ·) := List.Pairwise.filter _ (pairwise_lt_range D.nodes.length)
  have hmemKept : ∀ u, u ∈ kept ↔ u < D.nodes.length ∧ MVReach D.nodes D.root u := fun u => by
    simp [kept, mvReachBool_eq_true_iff hwf.2]
  have hrootMem : D.root ∈ kept := (hmemKept D.root).2 ⟨hwf.1, MVReach.refl D.root⟩
  have hgetNode : ∀ j (hj : j < kept.length),
      ∃ nd, D.nodes[kept[j]'hj]? = some nd ∧ nodes'[j]? = some (mvRemapNode pos nd) := by
    intro j hj
    have hm := (hmemKept (kept[j]'hj)).1 (List.getElem_mem hj)
    refine ⟨D.nodes[kept[j]'hj]'hm.1, List.getElem?_eq_getElem hm.1, ?_⟩
    simp [nodes', List.getElem?_map, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm.1]
  have hnodup : kept.Nodup := hsort.imp fun h => Nat.ne_of_lt h
  have hposOfGet : ∀ j (hj : j < kept.length), pos (kept[j]'hj) = j := fun j hj => by
    have hps := listPosOf_spec (List.getElem_mem hj)
    have hget1 : kept[pos (kept[j]'hj)]'hps.1 = kept[j]'hj := by
      have := hps.2; rw [List.getElem?_eq_getElem hps.1] at this; exact Option.some.inj this
    exact (List.Nodup.getElem_inj_iff hnodup).1 hget1
  have hgetOfPos : ∀ {u : Nat} (hu : u ∈ kept), kept[pos u]'(listPosOf_spec hu).1 = u := fun hu => by
    have hps := listPosOf_spec hu
    have := hps.2; rw [List.getElem?_eq_getElem hps.1] at this; exact Option.some.inj this
  have hwf' : MVWFPrefix nodes' := by
    intro j nd' hnd' c' hc'
    have hj : j < kept.length := by
      by_contra hg; have : nodes'.length ≤ j := by simp [nodes']; omega
      rw [List.getElem?_eq_none this] at hnd'; cases hnd'
    rcases hgetNode j hj with ⟨nd, hnd, hmap⟩; rw [hmap] at hnd'; cases hnd'
    have hchRemap : (mvRemapNode pos nd).children = nd.children.map pos := by cases nd <;> rfl
    rw [hchRemap] at hc'; rcases List.mem_map.1 hc' with ⟨c, hc, rfl⟩
    have hjm := (hmemKept (kept[j]'hj)).1 (List.getElem_mem hj)
    have hcu : c < kept[j]'hj := hwf.2 _ nd hnd c hc
    have hcm : c ∈ kept := (hmemKept c).2
      ⟨Nat.lt_trans hcu hjm.1, hjm.2.trans (MVReach.step hnd hc (MVReach.refl c))⟩
    rw [← hposOfGet j hj]; exact listPosOf_strictMono hsort hcm (List.getElem_mem hj) hcu
  have hposChild : ∀ {u c : Nat} {nd : MVNNFNode n}, u ∈ kept → D.nodes[u]? = some nd →
      c ∈ nd.children → c ∈ kept ∧ pos c < pos u := by
    intro u c nd hu hnd hc
    have hcu : c < u := hwf.2 u nd hnd c hc
    have hum := (hmemKept u).1 hu
    have hcm : c ∈ kept := (hmemKept c).2
      ⟨Nat.lt_trans hcu hum.1, hum.2.trans (MVReach.step hnd hc (MVReach.refl c))⟩
    exact ⟨hcm, listPosOf_strictMono hsort hcm hu hcu⟩
  have hvarsEq : ∀ j (hj : j < kept.length), mvVarsAt nodes' j = mvVarsAt D.nodes (kept[j]'hj) := by
    intro j; induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj; rcases hgetNode j hj with ⟨nd, hnd, hmap⟩
      have hjm := List.getElem_mem hj; have hlt := hwf.2 _ nd hnd; have hlt' := hwf' j _ hmap
      have hstepU : ∀ kids (hsub : ∀ c ∈ kids, c ∈ nd.children),
          unionFinsets (kids.map pos) (mvVarsAt nodes') = unionFinsets kids (mvVarsAt D.nodes) := by
        intro kids hsub; ext v; simp only [mem_unionFinsets, List.mem_map]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, hv⟩
          have hpc := hposChild hjm hnd (hsub c hc); have hps := listPosOf_spec hpc.1
          rw [ih (pos c) (hposOfGet j hj ▸ hpc.2) hps.1, hgetOfPos hpc.1] at hv; exact ⟨c, hc, hv⟩
        · rintro ⟨c, hc, hv⟩
          have hpc := hposChild hjm hnd (hsub c hc); have hps := listPosOf_spec hpc.1
          exact ⟨pos c, ⟨c, hc, rfl⟩, by rw [ih (pos c) (hposOfGet j hj ▸ hpc.2) hps.1, hgetOfPos hpc.1]; exact hv⟩
      cases nd with
      | const b => exact False.elim (hnc _ b hnd)
      | lit v a => rw [mvVarsAt_lit _ hmap, mvVarsAt_lit _ hnd]
      | andNode kids =>
        rw [mvVarsAt_andNode hmap hlt', mvVarsAt_andNode hnd hlt]; exact hstepU kids fun _ h => h
      | orNode kids =>
        rw [mvVarsAt_orNode hmap hlt', mvVarsAt_orNode hnd hlt]; exact hstepU kids fun _ h => h
  have hevalEq : ∀ τ j (hj : j < kept.length), mvEvalAt nodes' τ j = mvEvalAt D.nodes τ (kept[j]'hj) := by
    intro τ j; induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj; rcases hgetNode j hj with ⟨nd, hnd, hmap⟩
      have hjm := List.getElem_mem hj; have hlt := hwf.2 _ nd hnd; have hlt' := hwf' j _ hmap
      cases nd with
      | const b => exact False.elim (hnc _ b hnd)
      | lit v a => rw [mvEvalAt_lit _ _ hmap, mvEvalAt_lit _ _ hnd]
      | andNode kids =>
        rw [mvEvalAt_andNode hmap hlt', mvEvalAt_andNode hnd hlt]
        apply Bool.eq_iff_iff.2; simp only [List.all_eq_true, List.mem_map]
        constructor
        · intro h c hc; have hpc := hposChild hjm hnd hc; have hps := listPosOf_spec hpc.1
          have := h (pos c) ⟨c, hc, rfl⟩
          rw [ih (pos c) (hposOfGet j hj ▸ hpc.2) hps.1, hgetOfPos hpc.1] at this; exact this
        · rintro h _ ⟨c, hc, rfl⟩; have hpc := hposChild hjm hnd hc; have hps := listPosOf_spec hpc.1
          rw [ih (pos c) (hposOfGet j hj ▸ hpc.2) hps.1, hgetOfPos hpc.1]; exact h c hc
      | orNode kids =>
        rw [mvEvalAt_orNode hmap hlt', mvEvalAt_orNode hnd hlt]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, List.mem_map]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, hev⟩; have hpc := hposChild hjm hnd hc; have hps := listPosOf_spec hpc.1
          rw [ih (pos c) (hposOfGet j hj ▸ hpc.2) hps.1, hgetOfPos hpc.1] at hev; exact ⟨c, hc, hev⟩
        · rintro ⟨c, hc, hev⟩; have hpc := hposChild hjm hnd hc; have hps := listPosOf_spec hpc.1
          exact ⟨pos c, ⟨c, hc, rfl⟩, by rw [ih (pos c) (hposOfGet j hj ▸ hpc.2) hps.1, hgetOfPos hpc.1]; exact hev⟩
  have hreach' : ∀ {u w : Nat}, u ∈ kept → MVReach D.nodes u w → MVReach nodes' (pos u) (pos w) := by
    intro u w hu hr; induction hr with
    | refl _ => exact MVReach.refl _
    | @step u₀ c w₀ nd hnd hc hrest ih =>
      have hps := listPosOf_spec hu
      rcases hgetNode (pos u₀) hps.1 with ⟨nd0, hnd0, hmap0⟩
      rw [hgetOfPos hu, hnd] at hnd0; cases hnd0
      have hchM : pos c ∈ (mvRemapNode pos nd).children := by
        have hch : (mvRemapNode pos nd).children = nd.children.map pos := by cases nd <;> rfl
        rw [hch]; exact List.mem_map_of_mem hc
      exact MVReach.step hmap0 hchM (ih (hposChild hu hnd hc).1)
  have hrootSpec := listPosOf_spec hrootMem
  have hrootEq : kept[pos D.root]'hrootSpec.1 = D.root := hgetOfPos hrootMem
  have hszLe : kept.length ≤ D.nodes.length := by
    have := List.length_filter_le (fun i => mvReachBool D.nodes D.root i) (List.range D.nodes.length)
    simpa [kept] using this
  have hjOfGet : ∀ {j : Nat} {nd : MVNNFNode n}, nodes'[j]? = some nd → j < kept.length := fun {j _} hnd => by
    by_contra hg; rw [List.getElem?_eq_none (by simp [nodes']; omega)] at hnd; cases hnd
  change MVIsSmoothSDNNF T ⟨nodes', pos D.root⟩ ∧ MVNoConst ⟨nodes', pos D.root⟩ ∧
    MVNonEmptyOr ⟨nodes', pos D.root⟩ ∧ MVAllReachable ⟨nodes', pos D.root⟩ ∧
    (MVNNF.mk nodes' (pos D.root)).size ≤ D.size ∧
    mvVarsNNF ⟨nodes', pos D.root⟩ = mvVarsNNF D ∧
    (∀ τ : Fin n → Nat, mvEval ⟨nodes', pos D.root⟩ τ = mvEval D τ)
  refine ⟨⟨⟨⟨by simpa [nodes'] using hrootSpec.1, hwf'⟩, ?_, ⟨hsm.1.2.2.1, ?_, ?_⟩⟩, ?_⟩,
    ?_, ?_, ?_, by simpa [MVNNF.size, nodes'] using hszLe,
    by rw [mvVarsNNF, hvarsEq _ hrootSpec.1, hrootEq]; rfl,
    fun τ => by rw [mvEval, hevalEq τ _ hrootSpec.1, hrootEq]; rfl⟩
  · intro j ks hnd
    have hj := hjOfGet hnd
    rcases hgetNode j hj with ⟨nd, hnd0, hmap⟩; rw [hmap] at hnd
    cases nd with
    | const _ | lit _ _ | orNode _ => cases hnd
    | andNode ks0 =>
      rcases hsm.1.2.1 _ ks0 hnd0 with ⟨l, r, rfl⟩
      simp [mvRemapNode] at hnd; exact ⟨pos l, pos r, hnd.symm⟩
  · intro j w a hnd
    have hj := hjOfGet hnd
    rcases hgetNode j hj with ⟨nd, hnd0, hmap⟩; rw [hmap] at hnd
    cases nd with
    | const _ | andNode _ | orNode _ => cases hnd
    | lit w0 a0 =>
      simp only [mvRemapNode, Option.some.injEq, MVNNFNode.lit.injEq] at hnd
      rcases hnd with ⟨rfl, rfl⟩; exact hsm.1.2.2.2.1 _ _ _ hnd0
  · intro j l' r' hnd
    have hj := hjOfGet hnd
    rcases hgetNode j hj with ⟨nd, hnd0, hmap⟩; rw [hmap] at hnd
    cases nd with
    | const _ | lit _ _ | orNode _ => cases hnd
    | andNode ks0 =>
      rcases hsm.1.2.1 _ ks0 hnd0 with ⟨l, r, rfl⟩
      simp only [mvRemapNode, Option.some.injEq, MVNNFNode.andNode.injEq, List.map_cons,
        List.map_nil, List.cons.injEq, and_true] at hnd
      rcases hnd with ⟨rfl, rfl⟩
      have hpl := hposChild (List.getElem_mem hj) hnd0 (List.mem_cons_self ..)
      have hpr := hposChild (List.getElem_mem hj) hnd0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [hvarsEq (pos l) (listPosOf_spec hpl.1).1, hvarsEq (pos r) (listPosOf_spec hpr.1).1,
        hgetOfPos hpl.1, hgetOfPos hpr.1]
      exact hsm.1.2.2.2.2 _ l r hnd0
  · intro j ks hnd c' hc'
    have hj := hjOfGet hnd
    rcases hgetNode j hj with ⟨nd, hnd0, hmap⟩; rw [hmap] at hnd
    cases nd with
    | const _ | lit _ _ | andNode _ => cases hnd
    | orNode ks0 =>
      simp only [mvRemapNode, Option.some.injEq, MVNNFNode.orNode.injEq] at hnd; subst hnd
      rcases List.mem_map.1 hc' with ⟨c, hc, rfl⟩
      have hpc := hposChild (List.getElem_mem hj) hnd0 hc
      rw [hvarsEq (pos c) (listPosOf_spec hpc.1).1, hvarsEq j hj, hgetOfPos hpc.1]
      exact hsm.2 _ ks0 hnd0 c hc
  · intro j b hnd
    have hj := hjOfGet hnd
    rcases hgetNode j hj with ⟨nd, hnd0, hmap⟩; rw [hmap] at hnd
    cases nd with
    | const b0 => exact hnc _ b0 hnd0
    | lit _ _ | andNode _ | orNode _ => cases hnd
  · intro j ks hnd
    have hj := hjOfGet hnd
    rcases hgetNode j hj with ⟨nd, hnd0, hmap⟩; rw [hmap] at hnd
    cases nd with
    | const _ | lit _ _ | andNode _ => cases hnd
    | orNode ks0 =>
      simp only [mvRemapNode, Option.some.injEq, MVNNFNode.orNode.injEq] at hnd; subst hnd
      intro hemp; exact hneo _ ks0 hnd0 (List.map_eq_nil_iff.1 hemp)
  · intro j hj'
    have hj : j < kept.length := by simpa [nodes'] using hj'
    have hjm := (hmemKept (kept[j]'hj)).1 (List.getElem_mem hj)
    rw [← hposOfGet j hj]; exact hreach' hrootMem hjm.2


end PNP.Kucera23BCTAndMVSDNNFCore
