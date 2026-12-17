/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ErmelWalter18OrderedParityCore

/-!
# Cut Polytope 1-Skeleton and Barahona–Mahjoub Adjacency (Nikolaev 2024, Sections 1–3)

This zero-`Mathlib` (`ℚ`-rational) core formalizes Sections 1–3 of Andrei V. Nikolaev,
*"On 1-skeleton of the cut polytopes"*, *MOTOR 2024*, Springer LNCS 14766,
`doi:10.1007/978-3-031-62792-7_10` (`arXiv:2402.13591v1`):

1. **Finite Simple Graphs, Reachability, and Minimum-Index Component Counting (`Section 1`):**
   Computable graphs `FinGraph n`, canonical edge enumeration `edgeList`, inductive and
   Boolean-decided reachability (`Reachable`, `reachBool`), and connected-component counting via
   minimum-index representatives (`compCount`).
2. **Forests and Constructive Spanning-Forest Extraction (`Section 2`):**
   Bridge-based acyclicity (`IsForest`) and constructive spanning-forest extraction preserving
   exact reachability.
3. **Cut Polytope `CUT(G)` and Inline Barahona–Mahjoub Adjacency (`Section 3`):**
   Cut incidence vectors `cutVec`, exact vertex count `2^{|V|-1}` and extremality inside
   `InConvHull (IsCutVec G)` (anchored on `PNP.ErmelWalter18OrderedParityCore`), exposed 1-face
   (`CutEdgeExposed`) and segment-face (`CutEdgeSegment`) adjacency, and **Theorem 1** via
   spanning-tree `{-1, 0, +1}` functionals and pigeonhole component selection from a `≥ 2`-component
   side (fixing the arbitrary-component swap bug on `K_{1,2}`).
4. **1-Skeleton Metric and Subgraph Inheritance (`Section 4`):**
   Walks, diameter, cliques, chromatic bound `ω ≤ χ`, and **Theorem 2** (Neto subgraph
   monotonicity).
-/

set_option autoImplicit false

namespace PNP.Nikolaev24CutPolytopeAdjacencyCore

open PNP.ErmelWalter18OrderedParityCore

/-! ## Section 1: List Helpers, Finite Graphs, Reachability, and Component Counting -/

/-- `countP` of the constant `false` predicate is `0`. -/
@[simp] theorem list_countP_false {α : Type} (l : List α) : l.countP (fun _ => false) = 0 := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- `countP` of the constant `true` predicate is `l.length`. -/
@[simp] theorem list_countP_true {α : Type} (l : List α) : l.countP (fun _ => true) = l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Pointwise Boolean equality implies equal `countP`. -/
theorem list_countP_congr_eq {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q :=
  List.countP_congr fun x hx => by rw [h x hx]

/-- `countP` is monotone under pointwise Boolean implication. -/
theorem list_countP_mono {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    simp only [List.countP_cons]
    have hr := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; cases q a <;> simp <;> omega
    · simp [h a List.mem_cons_self hp]; omega

/-- Strict `countP` inequality when `p ≤ q` and `p x = false`, `q x = true` for some `x ∈ l`. -/
theorem list_countP_lt_of_witness {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) {x : α} (hx : x ∈ l)
    (hpx : p x = false) (hqx : q x = true) : l.countP p < l.countP q := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hxl
    · have hr := list_countP_mono fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp [hpx, hqx]; omega
    · have hr := ih (fun y hy => h y (List.mem_cons_of_mem a hy)) hxl
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; cases q a <;> simp <;> omega
      · simp [h a List.mem_cons_self hp]; omega

/-- Flipping `p` from `false` to `true` at one unique element of a `Nodup` list adds `1`. -/
theorem list_countP_flip_one {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {p q : α → Bool} {x : α} (hx : x ∈ l) (hpx : p x = false) (hqx : q x = true)
    (hother : ∀ y ∈ l, y ≠ x → p y = q y) : l.countP q = l.countP p + 1 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd; simp only [List.countP_cons]
    by_cases hax : a = x
    · subst hax
      have hr := list_countP_congr_eq (l := l) (p := q) (q := p) fun y hy =>
        (hother y (List.mem_cons_of_mem _ hy) fun h => hnd.1 (h ▸ hy)).symm
      simp [hpx, hqx, hr]
    · have hxl := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have ha := hother a List.mem_cons_self hax
      have hih := ih hnd.2 hxl fun y hy hyx => hother y (List.mem_cons_of_mem a hy) hyx
      rw [← ha, hih]; cases p a <;> simp <;> omega

/-- Splitting `countP` along a Boolean partition `p`. -/
theorem list_countP_split_by {α : Type} (l : List α) (p q : α → Bool) :
    l.countP q = l.countP (fun x => p x && q x) + l.countP (fun x => !p x && q x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega

/-- `countP` of a singleton indicator on a `Nodup` list equals `1`. -/
theorem list_countP_singleton {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x : α} (hx : x ∈ l) : l.countP (fun y => decide (y = x)) = 1 := by
  have h := list_countP_flip_one hnd hx (p := fun _ => false) (q := fun y => decide (y = x))
    rfl (by simp) (fun y _ hy => by simp [hy])
  simpa using h

/-- Positive `countP` yields a witness in `l`. -/
theorem exists_mem_of_countP_pos {α : Type} {l : List α} {p : α → Bool} (h : 0 < l.countP p) :
    ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.countP_cons] at h
    cases hp : p a
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      rcases ih h with ⟨x, hx, hpx⟩; exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
    · exact ⟨a, List.mem_cons_self, hp⟩

/-- Indexing into a `Nodup` list is injective. -/
theorem list_nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : l[i] = l[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.mp hnd
  by_cases hlt : i < j
  · exact absurd h (hp i j hi hj hlt)
  · by_cases hgt : j < i
    · exact absurd h.symm (hp j i hj hi hgt)
    · omega

/-- A list with injective `getElem` is `Nodup`. -/
theorem list_nodup_of_getElem_inj {α : Type} {l : List α}
    (hinj : ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) :
    l.Nodup :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hlt heq => by have := hinj i j hi hj heq; omega

/-- A `Nodup` list of elements of `Fin n` has length at most `n`. -/
theorem nodup_fin_length_le {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) : l.length ≤ n := by
  have hle := hnd.length_le_of_subset (l₂ := List.finRange n) fun x _ => List.mem_finRange x
  simpa using hle

/-- A finite undirected simple graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  -- Symmetric Boolean adjacency predicate.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ v, adj v v = false

/-- Extensionality for `FinGraph`. -/
theorem FinGraph.ext {n : Nat} {G₁ G₂ : FinGraph n}
    (h : ∀ u v, G₁.adj u v = G₂.adj u v) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only [FinGraph.mk.injEq]; funext u v; exact h u v

/-- Adjacent vertices are distinct. -/
theorem FinGraph.adj_ne {n : Nat} (G : FinGraph n) {u v : Fin n} (h : G.adj u v = true) :
    u ≠ v := fun he => by subst he; rw [G.loopless u] at h; cases h

/-- Spanning subgraph relation: every edge of `G'` is an edge of `G`. -/
def FinGraph.IsSubgraph {n : Nat} (G' G : FinGraph n) : Prop :=
  ∀ u v, G'.adj u v = true → G.adj u v = true

/-- Reflexivity of `IsSubgraph`. -/
theorem FinGraph.isSubgraph_refl {n : Nat} (G : FinGraph n) : G.IsSubgraph G := fun _ _ h => h

/-- Transitivity of `IsSubgraph`. -/
theorem FinGraph.isSubgraph_trans {n : Nat} {G₁ G₂ G₃ : FinGraph n}
    (h12 : G₁.IsSubgraph G₂) (h23 : G₂.IsSubgraph G₃) : G₁.IsSubgraph G₃ :=
  fun u v h => h23 u v (h12 u v h)

/-- The complete graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : FinGraph n where
  adj u v := decide (u ≠ v)
  symm u v := by by_cases h : u = v <;> simp [h, Ne.symm]
  loopless v := by simp

/-- Boolean unordered pair equality `{u, v} = {a, b}`. -/
def sameUnorderedEdge {n : Nat} (u v a b : Fin n) : Bool :=
  decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a))

/-- `sameUnorderedEdge` is symmetric in `(u, v)`. -/
theorem sameUnorderedEdge_symm {n : Nat} (u v a b : Fin n) :
    sameUnorderedEdge u v a b = sameUnorderedEdge v u a b := by
  unfold sameUnorderedEdge; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
         fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩

/-- `sameUnorderedEdge` is symmetric in `(a, b)`. -/
theorem sameUnorderedEdge_comm {n : Nat} (u v a b : Fin n) :
    sameUnorderedEdge u v a b = sameUnorderedEdge u v b a := by
  unfold sameUnorderedEdge; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

/-- Delete the undirected edge `{a, b}` from `G`. -/
def FinGraph.delEdge {n : Nat} (G : FinGraph n) (a b : Fin n) : FinGraph n where
  adj u v := G.adj u v && !sameUnorderedEdge u v a b
  symm u v := by rw [G.symm u v, sameUnorderedEdge_symm]
  loopless v := by simp [G.loopless v]

/-- Restrict `G` to edges with both endpoints in `S`. -/
def FinGraph.restrict {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : FinGraph n where
  adj u v := S u && S v && G.adj u v
  symm u v := by rw [G.symm u v, Bool.and_comm (S u) (S v)]
  loopless v := by simp [G.loopless v]

/-- The subgraph `H_S = (V, E \ δ(S))` keeping edges whose endpoints agree on `S`. -/
def FinGraph.cutRemain {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : FinGraph n where
  adj u v := G.adj u v && (S u == S v)
  symm u v := by rw [G.symm u v]; cases S u <;> cases S v <;> rfl
  loopless v := by simp [G.loopless v]

/-- Symmetry of `delEdge` in its endpoints. -/
theorem FinGraph.delEdge_comm {n : Nat} (G : FinGraph n) (a b : Fin n) :
    G.delEdge a b = G.delEdge b a :=
  FinGraph.ext fun u v => by simp only [FinGraph.delEdge, sameUnorderedEdge_comm]

/-- `G.delEdge a b` is a spanning subgraph of `G`. -/
theorem FinGraph.delEdge_isSubgraph {n : Nat} (G : FinGraph n) (a b : Fin n) :
    (G.delEdge a b).IsSubgraph G := fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1

/-- `G.restrict S` is a spanning subgraph of `G`. -/
theorem FinGraph.restrict_isSubgraph {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    (G.restrict S).IsSubgraph G := fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).2

/-- `G.cutRemain S` is a spanning subgraph of `G`. -/
theorem FinGraph.cutRemain_isSubgraph {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    (G.cutRemain S).IsSubgraph G := fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1

/-- Canonical ordered list of pairs `(u, v)` with `u < v` on `Fin n`. -/
def orderedPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v => if u.val < v.val then some (u, v) else none

/-- Canonical duplicate-free edge list `(u, v)` (`u < v`) of `G`. -/
def FinGraph.edgeList {n : Nat} (G : FinGraph n) : List (Fin n × Fin n) :=
  (orderedPairs n).filter fun p => G.adj p.1 p.2

/-- Number of edges `|E(G)|`. -/
def FinGraph.edgeCount {n : Nat} (G : FinGraph n) : Nat := G.edgeList.length

/-- The `i`-th canonical edge of `G`. -/
def FinGraph.edgeAt {n : Nat} (G : FinGraph n) (i : Fin G.edgeCount) : Fin n × Fin n :=
  G.edgeList[i.val]'i.isLt

/-- Membership characterization for `orderedPairs n`. -/
theorem mem_orderedPairs_iff {n : Nat} (p : Fin n × Fin n) :
    p ∈ orderedPairs n ↔ p.1.val < p.2.val := by
  unfold orderedPairs; rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, _, hp⟩; rw [List.mem_filterMap] at hp; rcases hp with ⟨v, _, hif⟩
    by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hif; subst hif; exact hlt
    · simp [hlt] at hif
  · intro hlt
    exact ⟨p.1, List.mem_finRange p.1, List.mem_filterMap.mpr
      ⟨p.2, List.mem_finRange p.2, by simp [hlt]⟩⟩

private theorem nodup_flatMap_disj {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hnd.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc x hxb =>
          hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc x hxb),
      fun x hx y hy hxy => ?_⟩
    subst hxy; rw [List.mem_flatMap] at hy; rcases hy with ⟨b, hbl, hxb⟩
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hbl)
      (fun h => hnd.1 (h ▸ hbl)) x hx hxb

private theorem nodup_filterMap_inj {α β : Type} {l : List α} {f : α → Option β}
    (hnd : l.Nodup) (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at hnd; simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih hnd.2
    | some c =>
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2⟩
      rcases List.mem_filterMap.mp hmem with ⟨b, hbl, hfb⟩
      exact hnd.1 (hinj a b c hf hfb ▸ hbl)

/-- `orderedPairs n` is duplicate-free. -/
theorem nodup_orderedPairs (n : Nat) : (orderedPairs n).Nodup := by
  unfold orderedPairs
  refine nodup_flatMap_disj (List.nodup_finRange n) (fun u _ => ?_) (fun u _ v _ huv x hx1 hx2 => ?_)
  · refine nodup_filterMap_inj (List.nodup_finRange n) fun a b c ha hb => ?_
    by_cases h1 : u.val < a.val <;> by_cases h2 : u.val < b.val <;>
      simp only [h1, h2, ↓reduceIte, Option.some.injEq] at ha hb
    · exact (Prod.mk.inj (ha.trans hb.symm)).2
    all_goals cases ha <;> cases hb
  · rw [List.mem_filterMap] at hx1 hx2
    rcases hx1 with ⟨w1, _, h1⟩; rcases hx2 with ⟨w2, _, h2⟩
    by_cases hlt1 : u.val < w1.val <;> by_cases hlt2 : v.val < w2.val <;>
      simp only [hlt1, hlt2, ↓reduceIte, Option.some.injEq] at h1 h2
    · exact huv (Prod.mk.inj (h1.trans h2.symm)).1
    all_goals cases h1 <;> cases h2

/-- Membership characterization for `G.edgeList`. -/
theorem FinGraph.mem_edgeList_iff {n : Nat} (G : FinGraph n) (p : Fin n × Fin n) :
    p ∈ G.edgeList ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  unfold FinGraph.edgeList; rw [List.mem_filter, mem_orderedPairs_iff]

/-- `G.edgeList` is duplicate-free. -/
theorem FinGraph.nodup_edgeList {n : Nat} (G : FinGraph n) : G.edgeList.Nodup :=
  (nodup_orderedPairs n).filter _

/-- Every indexed edge `G.edgeAt i` satisfies `u < v` and `G.adj u v = true`. -/
theorem FinGraph.edgeAt_spec {n : Nat} (G : FinGraph n) (i : Fin G.edgeCount) :
    (G.edgeAt i).1.val < (G.edgeAt i).2.val ∧ G.adj (G.edgeAt i).1 (G.edgeAt i).2 = true :=
  (G.mem_edgeList_iff _).mp (List.getElem_mem i.isLt)

/-- `G.edgeAt` is injective. -/
theorem FinGraph.edgeAt_inj {n : Nat} (G : FinGraph n) {i j : Fin G.edgeCount}
    (h : G.edgeAt i = G.edgeAt j) : i = j :=
  Fin.ext (list_nodup_getElem_inj G.nodup_edgeList i.isLt j.isLt h)

/-- Every adjacent pair `G.adj u v = true` has an index `i` with `G.edgeAt i = (u, v)` or `(v, u)`. -/
theorem FinGraph.exists_edgeIdx_symm {n : Nat} (G : FinGraph n) {u v : Fin n}
    (hadj : G.adj u v = true) :
    ∃ i : Fin G.edgeCount, G.edgeAt i = (u, v) ∨ G.edgeAt i = (v, u) := by
  have hne := G.adj_ne hadj
  by_cases hlt : u.val < v.val
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((G.mem_edgeList_iff (u, v)).mpr ⟨hlt, hadj⟩)
    exact ⟨⟨k, hk⟩, Or.inl hget⟩
  · have hlt' : v.val < u.val := by have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
      ((G.mem_edgeList_iff (v, u)).mpr ⟨hlt', G.symm u v ▸ hadj⟩)
    exact ⟨⟨k, hk⟩, Or.inr hget⟩

/-- `G.edgeCount` expressed as `countP` over `orderedPairs n`. -/
theorem FinGraph.edgeCount_eq_countP {n : Nat} (G : FinGraph n) :
    G.edgeCount = (orderedPairs n).countP (fun p => G.adj p.1 p.2) :=
  (List.countP_eq_length_filter ..).symm

/-- Spanning subgraph implies `G'.edgeCount ≤ G.edgeCount`. -/
theorem FinGraph.edgeCount_le_of_isSubgraph {n : Nat} {G' G : FinGraph n}
    (h : G'.IsSubgraph G) : G'.edgeCount ≤ G.edgeCount := by
  rw [FinGraph.edgeCount_eq_countP, FinGraph.edgeCount_eq_countP]
  exact list_countP_mono fun p _ hp => h p.1 p.2 hp

/-- Deleting an existing edge decreases `edgeCount` by `1`. -/
theorem FinGraph.edgeCount_delEdge {n : Nat} (G : FinGraph n) {a b : Fin n}
    (hadj : G.adj a b = true) : (G.delEdge a b).edgeCount + 1 = G.edgeCount := by
  have haux : ∀ x y : Fin n, x.val < y.val → G.adj x y = true →
      (G.delEdge x y).edgeCount + 1 = G.edgeCount := fun x y hlt hxy => by
    rw [FinGraph.edgeCount_eq_countP, FinGraph.edgeCount_eq_countP]; symm
    refine list_countP_flip_one (nodup_orderedPairs n) ((mem_orderedPairs_iff (x, y)).mpr hlt)
      (by simp [FinGraph.delEdge, sameUnorderedEdge]) hxy fun p hp hne => ?_
    have hplt := (mem_orderedPairs_iff p).mp hp
    have hf : sameUnorderedEdge p.1 p.2 x y = false := by
      simp only [sameUnorderedEdge, decide_eq_false_iff_not]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne (Prod.ext h1 h2)
      · rw [h1, h2] at hplt; omega
    simp [FinGraph.delEdge, hf]
  have hne := G.adj_ne hadj
  by_cases hlt : a.val < b.val
  · exact haux a b hlt hadj
  · have hlt' : b.val < a.val := by have : a.val ≠ b.val := fun h => hne (Fin.ext h); omega
    rw [G.delEdge_comm]; exact haux b a hlt' (G.symm a b ▸ hadj)

/-- Inductive reachability in `G`. -/
inductive Reachable {n : Nat} (G : FinGraph n) : Fin n → Fin n → Prop where
  -- Zero-step reachability.
  | refl (v : Fin n) : Reachable G v v
  -- Prepending one edge step.
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

/-- Transitivity of `Reachable`. -/
theorem Reachable.trans {n : Nat} {G : FinGraph n} {u v w : Fin n}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h1 with | refl => exact h2 | step hadj _ ih => exact Reachable.step hadj (ih h2)

/-- Symmetry of `Reachable`. -/
theorem Reachable.symm {n : Nat} {G : FinGraph n} {u v : Fin n} (h : Reachable G u v) :
    Reachable G v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step hadj _ ih => exact ih.trans (Reachable.step (G.symm _ _ ▸ hadj) (Reachable.refl _))

/-- Monotonicity of `Reachable` under spanning subgraphs. -/
theorem Reachable.mono {n : Nat} {G' G : FinGraph n} (hsub : G'.IsSubgraph G) {u v : Fin n}
    (h : Reachable G' u v) : Reachable G u v := by
  induction h with
  | refl => exact Reachable.refl _
  | step hadj _ ih => exact Reachable.step (hsub _ _ hadj) ih

/-- Step-bounded reachability in `G` (at most `k` steps). -/
inductive ReachableLe {n : Nat} (G : FinGraph n) : Nat → Fin n → Fin n → Prop where
  -- Zero steps within budget `k`.
  | refl (k : Nat) (v : Fin n) : ReachableLe G k v v
  -- One edge step consuming `1` from budget `k + 1`.
  | step {k : Nat} {u v w : Fin n} :
      G.adj u v = true → ReachableLe G k v w → ReachableLe G (k + 1) u w

/-- `ReachableLe` implies `Reachable`. -/
theorem ReachableLe.toReachable {n : Nat} {G : FinGraph n} {k : Nat} {u v : Fin n}
    (h : ReachableLe G k u v) : Reachable G u v := by
  induction h with | refl => exact Reachable.refl _ | step hadj _ ih => exact Reachable.step hadj ih

/-- Monotonicity of `ReachableLe` in the step bound. -/
theorem ReachableLe.mono_steps {n : Nat} {G : FinGraph n} {k₁ k₂ : Nat} {u v : Fin n}
    (hle : k₁ ≤ k₂) (h : ReachableLe G k₁ u v) : ReachableLe G k₂ u v := by
  induction h generalizing k₂ with
  | refl _ v => exact ReachableLe.refl k₂ v
  | step hadj _ ih => cases k₂ with | zero => omega | succ k₂' => exact ReachableLe.step hadj (ih (by omega))

/-- Vertex-list walk predicate in `G`. -/
def IsWalk {n : Nat} (G : FinGraph n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ IsWalk G (v :: rest)

private theorem walk_drop_to {n : Nat} (G : FinGraph n) {a : Fin n} {p : List (Fin n)}
    (hpw : IsWalk G p) (hpnd : p.Nodup) (ha : a ∈ p) :
    ∃ q : List (Fin n), IsWalk G q ∧ q.Nodup ∧ q.head? = some a ∧ q.getLast? = p.getLast? := by
  induction p with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hpnd
    by_cases hxa : x = a
    · subst hxa; exact ⟨x :: xs, hpw, List.nodup_cons.mpr hpnd, rfl, rfl⟩
    · have haxs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      cases xs with
      | nil => cases haxs
      | cons y ys =>
        rcases ih hpw.2 hpnd.2 haxs with ⟨q, hqw, hqnd, hqh, hql⟩
        exact ⟨q, hqw, hqnd, hqh, by simpa using hql⟩

/-- Every walk contains a duplicate-free (simple) subwalk with the same endpoints. -/
theorem exists_nodup_walk {n : Nat} (G : FinGraph n) (w : List (Fin n)) (hw : IsWalk G w) :
    ∃ p : List (Fin n), IsWalk G p ∧ p.Nodup ∧ p.head? = w.head? ∧ p.getLast? = w.getLast? := by
  induction w with
  | nil => cases hw
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨[a], trivial, by simp, rfl, rfl⟩
    | cons b tail =>
      obtain ⟨p, hpw, hpnd, hph, hpl⟩ := ih hw.2
      by_cases ha : a ∈ p
      · rcases walk_drop_to G hpw hpnd ha with ⟨q, hqw, hqnd, hqh, hql⟩
        exact ⟨q, hqw, hqnd, hqh, hql.trans hpl⟩
      · cases p with
        | nil => simp at hph
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hph; subst hph
          exact ⟨a :: x :: xs, ⟨hw.1, hpw⟩, List.nodup_cons.mpr ⟨ha, hpnd⟩, rfl, by simpa using hpl⟩

/-- Every reachable pair in `G : FinGraph n` is reachable in at most `n` steps. -/
theorem Reachable.toReachableLe_n {n : Nat} {G : FinGraph n} {u v : Fin n}
    (h : Reachable G u v) : ReachableLe G n u v := by
  have hwalk : ∃ w : List (Fin n), IsWalk G w ∧ w.head? = some u ∧ w.getLast? = some v := by
    induction h with
    | refl x => exact ⟨[x], trivial, rfl, rfl⟩
    | step hadj _ ih =>
      rcases ih with ⟨w, hw, hh, hl⟩
      cases w with
      | nil => simp at hh
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        exact ⟨_ :: y :: ys, ⟨hadj, hw⟩, rfl, by simpa using hl⟩
  rcases hwalk with ⟨w, hw, hh, hl⟩
  obtain ⟨p, hpw, hpnd, hph, hpl⟩ := exists_nodup_walk G w hw
  rw [hh] at hph; rw [hl] at hpl
  have hrec : ∀ (q : List (Fin n)) (x y : Fin n),
      IsWalk G q → q.head? = some x → q.getLast? = some y → ReachableLe G q.length x y := by
    intro q; induction q with
    | nil => intro _ _ hq; cases hq
    | cons a rest ihq =>
      intro x y hq hh' hl'
      simp only [List.head?_cons, Option.some.injEq] at hh'; subst hh'
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl'; subst hl'
        exact ReachableLe.refl 1 a
      | cons b tail => exact ReachableLe.step hq.1 (ihq b y hq.2 rfl (by simpa using hl'))
  exact (hrec p u v hpw hph hpl).mono_steps (nodup_fin_length_le p hpnd)

/-- One Boolean BFS expansion step. -/
def reachStep {n : Nat} (G : FinGraph n) (vis : Fin n → Bool) : Fin n → Bool :=
  fun v => vis v || (List.finRange n).any (fun u => vis u && G.adj u v)

/-- `k`-step Boolean BFS iteration. -/
def reachIter {n : Nat} (G : FinGraph n) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, vis => vis
  | k + 1, vis => reachStep G (reachIter G k vis)

/-- Computable Boolean reachability predicate in `G`. -/
def reachBool {n : Nat} (G : FinGraph n) (u v : Fin n) : Bool :=
  reachIter G n (fun x => decide (x = u)) v

private theorem reachableLe_snoc {n : Nat} {G : FinGraph n} {m : Nat} {a b c : Fin n}
    (hab : ReachableLe G m a b) (hbc : G.adj b c = true) : ReachableLe G (m + 1) a c := by
  induction hab with
  | refl _ _ => exact ReachableLe.step hbc (ReachableLe.refl _ c)
  | step h1 _ ih => exact ReachableLe.step h1 (ih hbc)

private theorem reachableLe_succ_pred {n : Nat} {G : FinGraph n} :
    ∀ (m : Nat) (a b : Fin n), ReachableLe G (m + 1) a b →
      ReachableLe G m a b ∨ ∃ w, ReachableLe G m a w ∧ G.adj w b = true
  | m, a, _, ReachableLe.refl _ _ => Or.inl (ReachableLe.refl m a)
  | 0, a, _, ReachableLe.step h1 (ReachableLe.refl _ _) => Or.inr ⟨a, ReachableLe.refl 0 a, h1⟩
  | m + 1, _, b, ReachableLe.step h1 hrest => by
    rcases reachableLe_succ_pred m _ b hrest with hstay | ⟨w, hw, hwb⟩
    · exact Or.inl (ReachableLe.step h1 hstay)
    · exact Or.inr ⟨w, ReachableLe.step h1 hw, hwb⟩

private theorem reachIter_iff_reachableLe {n : Nat} (G : FinGraph n) (k : Nat) (u v : Fin n) :
    reachIter G k (fun x => decide (x = u)) v = true ↔ ReachableLe G k u v := by
  induction k generalizing v with
  | zero =>
    simp only [reachIter, decide_eq_true_eq]
    exact ⟨fun h => h ▸ ReachableLe.refl 0 v, fun h => by cases h; rfl⟩
  | succ k ih =>
    simp only [reachIter, reachStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro (hstay | ⟨w, _, hw, hwu⟩)
      · exact ((ih v).mp hstay).mono_steps (Nat.le_succ k)
      · exact reachableLe_snoc ((ih w).mp hw) hwu
    · intro h
      rcases reachableLe_succ_pred k u v h with hstay | ⟨w, hw, hwv⟩
      · exact Or.inl ((ih v).mpr hstay)
      · exact Or.inr ⟨w, List.mem_finRange w, (ih w).mpr hw, hwv⟩

/-- `reachBool G u v = true` iff `Reachable G u v`. -/
theorem reachBool_eq_true_iff {n : Nat} (G : FinGraph n) (u v : Fin n) :
    reachBool G u v = true ↔ Reachable G u v := by
  unfold reachBool; rw [reachIter_iff_reachableLe]
  exact ⟨ReachableLe.toReachable, Reachable.toReachableLe_n⟩

/-- Decidability of `Reachable G u v`. -/
instance decidableReachable {n : Nat} (G : FinGraph n) (u v : Fin n) :
    Decidable (Reachable G u v) :=
  decidable_of_iff (reachBool G u v = true) (reachBool_eq_true_iff G u v)

/-- `v` is the minimum-index representative of its connected component in `G`. -/
def isCompRep {n : Nat} (G : FinGraph n) (v : Fin n) : Bool :=
  !(List.finRange n).any (fun u => decide (u.val < v.val) && reachBool G u v)

/-- Exact characterization of `isCompRep`. -/
theorem isCompRep_eq_true_iff {n : Nat} (G : FinGraph n) (v : Fin n) :
    isCompRep G v = true ↔ ∀ u : Fin n, Reachable G u v → v.val ≤ u.val := by
  unfold isCompRep
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
  constructor
  · intro h u huv
    by_cases hlt : u.val < v.val
    · exact absurd ((reachBool_eq_true_iff G u v).mpr huv) (h u (List.mem_finRange u) hlt)
    · omega
  · intro h u _ hlt hrb
    have := h u ((reachBool_eq_true_iff G u v).mp hrb); omega

/-- Number of connected components of `G` via minimum-index representatives. -/
def compCount {n : Nat} (G : FinGraph n) : Nat :=
  (List.finRange n).countP (isCompRep G)

/-- Every vertex reaches a minimum-index component representative. -/
theorem exists_compRep {n : Nat} (G : FinGraph n) (v : Fin n) :
    ∃ r : Fin n, isCompRep G r = true ∧ Reachable G r v ∧ r.val ≤ v.val := by
  suffices ∀ (k : Nat) (x : Fin n), x.val ≤ k →
      ∃ r : Fin n, isCompRep G r = true ∧ Reachable G r x ∧ r.val ≤ x.val from
    this v.val v (Nat.le_refl _)
  intro k; induction k with
  | zero =>
    intro x hx; exact ⟨x, (isCompRep_eq_true_iff G x).mpr (fun _ _ => by omega),
      Reachable.refl x, Nat.le_refl _⟩
  | succ k ih =>
    intro x hx
    cases hrep : isCompRep G x
    · unfold isCompRep at hrep
      simp only [Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrep
      rcases hrep with ⟨u, _, hlt, hrb⟩
      obtain ⟨r, hr, hru, hle⟩ := ih u (by omega)
      exact ⟨r, hr, hru.trans ((reachBool_eq_true_iff G u x).mp hrb), by omega⟩
    · exact ⟨x, hrep, Reachable.refl x, Nat.le_refl _⟩

/-- Two representatives in the same connected component are equal. -/
theorem compRep_eq_of_reachable {n : Nat} (G : FinGraph n) {r₁ r₂ : Fin n}
    (h1 : isCompRep G r₁ = true) (h2 : isCompRep G r₂ = true) (hr : Reachable G r₁ r₂) :
    r₁ = r₂ :=
  Fin.ext (Nat.le_antisymm ((isCompRep_eq_true_iff G r₁).mp h1 r₂ hr.symm)
    ((isCompRep_eq_true_iff G r₂).mp h2 r₁ hr))

/-- Connectedness of a finite graph (`n ≥ 1` and all pairs reachable). -/
def IsConnected {n : Nat} (G : FinGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reachable G u v

/-- Connectedness is equivalent to `compCount G = 1`. -/
theorem isConnected_iff_compCount_eq_one {n : Nat} (G : FinGraph n) :
    IsConnected G ↔ compCount G = 1 := by
  constructor
  · rintro ⟨hn, hall⟩
    have h0 : isCompRep G ⟨0, hn⟩ = true :=
      (isCompRep_eq_true_iff G _).mpr fun _ _ => Nat.zero_le _
    have huniq : ∀ v : Fin n, isCompRep G v = decide (v = ⟨0, hn⟩) := fun v => by
      by_cases hv : v = ⟨0, hn⟩
      · subst hv; simp [h0]
      · simp only [hv, decide_false]; cases h : isCompRep G v
        · rfl
        · exfalso; have hle := (isCompRep_eq_true_iff G v).mp h ⟨0, hn⟩ (hall ⟨0, hn⟩ v)
          exact hv (Fin.ext (Nat.le_zero.mp hle))
    unfold compCount; rw [list_countP_congr_eq fun v _ => huniq v]
    exact list_countP_singleton (List.nodup_finRange n) (List.mem_finRange ⟨0, hn⟩)
  · intro h1
    cases n with
    | zero => simp [compCount, List.finRange] at h1
    | succ m =>
      refine ⟨Nat.zero_lt_succ m, fun u v => ?_⟩
      obtain ⟨ru, hru, hru_u, _⟩ := exists_compRep G u
      obtain ⟨rv, hrv, hrv_v, _⟩ := exists_compRep G v
      have h0 : isCompRep G ⟨0, Nat.zero_lt_succ m⟩ = true :=
        (isCompRep_eq_true_iff G _).mpr fun _ _ => Nat.zero_le _
      have huniq : ∀ r : Fin (m + 1), isCompRep G r = true → r = ⟨0, Nat.zero_lt_succ m⟩ := by
        intro r hr; by_cases hr0 : r = ⟨0, Nat.zero_lt_succ m⟩
        · exact hr0
        · exfalso
          have hlt := list_countP_lt_of_witness (l := List.finRange (m + 1))
            (p := fun x => decide (x = ⟨0, Nat.zero_lt_succ m⟩)) (q := isCompRep G)
            (fun x _ hx => by simp only [decide_eq_true_eq] at hx; subst hx; exact h0)
            (List.mem_finRange r) (decide_eq_false hr0) hr
          have hc1 := list_countP_singleton (List.nodup_finRange (m + 1))
            (List.mem_finRange ⟨0, Nat.zero_lt_succ m⟩)
          unfold compCount at h1; omega
      rw [huniq ru hru] at hru_u; rw [huniq rv hrv] at hrv_v
      exact hru_u.symm.trans hrv_v

/-- Induced connectedness of a vertex subset `S` in `G`. -/
def InducedConnected {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : Prop :=
  (∃ v : Fin n, S v = true) ∧
  ∀ u v : Fin n, S u = true → S v = true → Reachable (G.restrict S) u v

/-- Reachability in `G.cutRemain S` starting inside `S` agrees with reachability in `G.restrict S`. -/
theorem reachable_cutRemain_iff_restrict {n : Nat} (G : FinGraph n) (S : Fin n → Bool)
    {u v : Fin n} (hu : S u = true) :
    Reachable (G.cutRemain S) u v ↔ S v = true ∧ Reachable (G.restrict S) u v := by
  constructor
  · intro h; induction h with
    | refl x => exact ⟨hu, Reachable.refl x⟩
    | step hadj _ ih =>
      simp only [FinGraph.cutRemain, Bool.and_eq_true, beq_iff_eq] at hadj
      have hv : S _ = true := hadj.2 ▸ hu
      rcases ih hv with ⟨hw, hr⟩
      exact ⟨hw, Reachable.step (by simp [FinGraph.restrict, hu, hv, hadj.1]) hr⟩
  · rintro ⟨_, h⟩
    exact h.mono fun a b hab => by
      simp only [FinGraph.restrict, Bool.and_eq_true] at hab
      simp [FinGraph.cutRemain, hab.1.1, hab.1.2, hab.2]

/-- Number of connected components of `G.cutRemain S` contained in `S`. -/
def compCountSide {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP (fun v => S v && isCompRep (G.cutRemain S) v)

/-- `compCount (G.cutRemain S)` splits into the `S`-side and `(V \ S)`-side component counts. -/
theorem compCount_cutRemain_split {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    compCount (G.cutRemain S) = compCountSide G S + compCountSide G (fun v => !S v) := by
  have heq : G.cutRemain (fun v => !S v) = G.cutRemain S := by
    apply FinGraph.ext; intro a b; simp only [FinGraph.cutRemain]; cases S a <;> cases S b <;> rfl
  unfold compCount compCountSide; rw [heq]
  exact list_countP_split_by (List.finRange n) S (isCompRep (G.cutRemain S))

/-- A nonempty side `S` contains at least `1` component of `G.cutRemain S`. -/
theorem compCountSide_pos {n : Nat} (G : FinGraph n) (S : Fin n → Bool)
    (hne : ∃ v : Fin n, S v = true) : 1 ≤ compCountSide G S := by
  rcases hne with ⟨v, hv⟩
  obtain ⟨r, hr, hrv, _⟩ := exists_compRep (G.cutRemain S) v
  have hSr := ((reachable_cutRemain_iff_restrict G S hv).mp hrv.symm).1
  have hlt := list_countP_lt_of_witness (l := List.finRange n) (p := fun _ => false)
    (q := fun x => S x && isCompRep (G.cutRemain S) x)
    (fun _ _ h => by cases h) (List.mem_finRange r) rfl (by simp [hSr, hr])
  rw [list_countP_false] at hlt; unfold compCountSide; omega

/-- `compCountSide G S = 1` holds iff `G[S]` is induced-connected. -/
theorem compCountSide_eq_one_iff {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    compCountSide G S = 1 ↔ InducedConnected G S := by
  constructor
  · intro h1
    have hpos : 0 < (List.finRange n).countP (fun v => S v && isCompRep (G.cutRemain S) v) := by
      unfold compCountSide at h1; omega
    obtain ⟨v₀, _, hv₀⟩ := exists_mem_of_countP_pos hpos
    refine ⟨⟨v₀, (Bool.and_eq_true _ _ |>.mp hv₀).1⟩, fun u v hu hv => ?_⟩
    obtain ⟨ru, hru, hru_u, _⟩ := exists_compRep (G.cutRemain S) u
    obtain ⟨rv, hrv, hrv_v, _⟩ := exists_compRep (G.cutRemain S) v
    have hSru := ((reachable_cutRemain_iff_restrict G S hu).mp hru_u.symm).1
    have hSrv := ((reachable_cutRemain_iff_restrict G S hv).mp hrv_v.symm).1
    have hrueq : ru = rv := by
      by_cases heq : ru = rv
      · exact heq
      · exfalso
        have hlt := list_countP_lt_of_witness (l := List.finRange n)
          (p := fun x => decide (x = ru)) (q := fun x => S x && isCompRep (G.cutRemain S) x)
          (fun x _ hx => by simp only [decide_eq_true_eq] at hx; subst hx; simp [hSru, hru])
          (List.mem_finRange rv) (decide_eq_false (Ne.symm heq)) (by simp [hSrv, hrv])
        have hc1 := list_countP_singleton (List.nodup_finRange n) (List.mem_finRange ru)
        unfold compCountSide at h1; omega
    subst hrueq
    exact ((reachable_cutRemain_iff_restrict G S hu).mp (hru_u.symm.trans hrv_v)).2
  · rintro ⟨⟨v₀, hv₀⟩, hall⟩
    obtain ⟨r, hr, hr_v0, _⟩ := exists_compRep (G.cutRemain S) v₀
    have hSr := ((reachable_cutRemain_iff_restrict G S hv₀).mp hr_v0.symm).1
    have huniq : ∀ x : Fin n, (S x && isCompRep (G.cutRemain S) x) = decide (x = r) := fun x => by
      by_cases hxr : x = r
      · subst hxr; simp [hSr, hr]
      · simp only [hxr, decide_false]; cases hSx : S x
        · rfl
        · cases hrx : isCompRep (G.cutRemain S) x
          · rfl
          · exfalso
            exact hxr (compRep_eq_of_reachable _ hrx hr
              ((reachable_cutRemain_iff_restrict G S hSx).mpr ⟨hSr, hall x r hSx hSr⟩))
    unfold compCountSide; rw [list_countP_congr_eq fun x _ => huniq x]
    exact list_countP_singleton (List.nodup_finRange n) (List.mem_finRange r)

/-- For a connected graph `G`, `compCount (G.cutRemain S) = 2` iff both `G[S]` and `G[V \ S]`
are induced-connected. -/
theorem compCount_cutRemain_eq_two_iff {n : Nat} (G : FinGraph n) (S : Fin n → Bool)
    (hconn : IsConnected G) :
    compCount (G.cutRemain S) = 2 ↔
      InducedConnected G S ∧ InducedConnected G (fun v => !S v) := by
  rw [compCount_cutRemain_split]
  constructor
  · intro h2
    have hne : ∀ b : Bool, ∃ v : Fin n, S v = b := fun b => by
      by_cases h : ∃ v, S v = b
      · exact h
      · exfalso
        have hall : ∀ v, S v = !b := fun v => by cases hv : S v <;> cases b <;> simp_all
        have hG : G.cutRemain S = G :=
          FinGraph.ext fun x y => by simp [FinGraph.cutRemain, hall x, hall y]
        have h1 : compCount (G.cutRemain S) = 1 := by
          rw [hG]; exact (isConnected_iff_compCount_eq_one G).mp hconn
        rw [compCount_cutRemain_split] at h1; omega
    have h1 := compCountSide_pos G S (hne true)
    have h2' := compCountSide_pos G (fun v => !S v) (let ⟨v, hv⟩ := hne false; ⟨v, by simp [hv]⟩)
    exact ⟨(compCountSide_eq_one_iff G S).mp (by omega),
           (compCountSide_eq_one_iff G (fun v => !S v)).mp (by omega)⟩
  · rintro ⟨h1, h2⟩
    rw [(compCountSide_eq_one_iff G S).mpr h1, (compCountSide_eq_one_iff G (fun v => !S v)).mpr h2]

/-! ## Section 2: Forests and Constructive Spanning-Forest Extraction -/

/-- A graph is a forest (acyclic) iff every edge is a bridge. -/
def IsForest {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → ¬ Reachable (G.delEdge u v) u v

/-- A graph is a tree iff it is connected and acyclic. -/
def IsTree {n : Nat} (G : FinGraph n) : Prop := IsConnected G ∧ IsForest G

/-- Every spanning subgraph of a forest is a forest. -/
theorem IsForest.of_isSubgraph {n : Nat} {G' G : FinGraph n}
    (hsub : G'.IsSubgraph G) (hf : IsForest G) : IsForest G' :=
  fun u v huv hr => hf u v (hsub u v huv) (hr.mono fun a b hab => by
    simp only [FinGraph.delEdge, Bool.and_eq_true] at hab ⊢; exact ⟨hsub a b hab.1, hab.2⟩)

/-- Deleting a non-bridge edge preserves all reachability relations. -/
theorem reachable_delEdge_of_reachable {n : Nat} (G : FinGraph n) {a b : Fin n}
    (hbr : Reachable (G.delEdge a b) a b) (u v : Fin n) (huv : Reachable G u v) :
    Reachable (G.delEdge a b) u v := by
  induction huv with
  | refl x => exact Reachable.refl x
  | @step x y w hadj _ ih =>
    cases hs : sameUnorderedEdge x y a b
    · exact Reachable.step (by simp [FinGraph.delEdge, hadj, hs]) ih
    · simp only [sameUnorderedEdge, decide_eq_true_eq] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbr.trans ih
      · exact hbr.symm.trans ih

/-- Every graph `G` contains a spanning forest `F ⊆ G` preserving exact reachability. -/
theorem exists_spanningForest {n : Nat} (G : FinGraph n) :
    ∃ F : FinGraph n, F.IsSubgraph G ∧ IsForest F ∧
      ∀ u v : Fin n, Reachable F u v ↔ Reachable G u v := by
  suffices ∀ (m : Nat) (H : FinGraph n), H.edgeCount ≤ m →
      ∃ F : FinGraph n, F.IsSubgraph H ∧ IsForest F ∧
        ∀ u v : Fin n, Reachable F u v ↔ Reachable H u v from
    this G.edgeCount G (Nat.le_refl _)
  intro m; induction m with
  | zero =>
    intro H hm
    exact ⟨H, H.isSubgraph_refl, fun u v huv => by
      obtain ⟨i, _⟩ := H.exists_edgeIdx_symm huv; exact absurd i.isLt (by omega), fun _ _ => Iff.rfl⟩
  | succ m ih =>
    intro H hm
    by_cases hf : IsForest H
    · exact ⟨H, H.isSubgraph_refl, hf, fun _ _ => Iff.rfl⟩
    · have hex : ∃ p ∈ H.edgeList, Reachable (H.delEdge p.1 p.2) p.1 p.2 := by
        by_cases h : ∃ p ∈ H.edgeList, Reachable (H.delEdge p.1 p.2) p.1 p.2
        · exact h
        · exfalso; apply hf; intro u v huv hr
          obtain ⟨i, hi⟩ := H.exists_edgeIdx_symm huv
          have hmem : H.edgeAt i ∈ H.edgeList := List.getElem_mem i.isLt
          rcases hi with h1 | h2
          · exact h ⟨(u, v), h1 ▸ hmem, hr⟩
          · exact h ⟨(v, u), h2 ▸ hmem, H.delEdge_comm u v ▸ hr.symm⟩
      rcases hex with ⟨⟨a, b⟩, hmem, hbr⟩
      have hadj := ((H.mem_edgeList_iff (a, b)).mp hmem).2
      have hcnt : (H.delEdge a b).edgeCount + 1 = H.edgeCount := H.edgeCount_delEdge hadj
      obtain ⟨F, hsub, hfF, hreach⟩ := ih (H.delEdge a b) (by omega)
      refine ⟨F, FinGraph.isSubgraph_trans hsub (H.delEdge_isSubgraph a b), hfF, fun u v => ?_⟩
      rw [hreach u v]
      exact ⟨fun h => h.mono (H.delEdge_isSubgraph a b), reachable_delEdge_of_reachable H hbr u v⟩

/-- Every connected graph `G` has a spanning tree `T ⊆ G`. -/
theorem exists_spanningTree {n : Nat} (G : FinGraph n) (hconn : IsConnected G) :
    ∃ T : FinGraph n, T.IsSubgraph G ∧ IsTree T := by
  obtain ⟨T, hsub, hf, hr⟩ := exists_spanningForest G
  exact ⟨T, hsub, ⟨⟨hconn.1, fun u v => (hr u v).mpr (hconn.2 u v)⟩, hf⟩⟩

/-! ## Section 3: Cut Polytope `CUT(G)` and Barahona–Mahjoub Adjacency (Theorem 1) -/

/-- A cut of a graph on `Fin n`, represented as a Boolean indicator `S : Fin n → Bool`. -/
abbrev Cut (n : Nat) := Fin n → Bool

/-- Symmetric difference `X Δ Y` of two cuts. -/
def symDiff {n : Nat} (X Y : Cut n) : Cut n := fun v => xor (X v) (Y v)

/-- Complement `V \ X` of a cut. -/
def complCut {n : Nat} (X : Cut n) : Cut n := fun v => !(X v)

/-- Associativity of `symDiff`. -/
theorem symDiff_assoc {n : Nat} (X Y Z : Cut n) :
    symDiff (symDiff X Y) Z = symDiff X (symDiff Y Z) := by
  funext v; simp only [symDiff]; cases X v <;> cases Y v <;> cases Z v <;> rfl

/-- Commutativity of `symDiff`. -/
theorem symDiff_comm {n : Nat} (X Y : Cut n) : symDiff X Y = symDiff Y X := by
  funext v; simp only [symDiff]; cases X v <;> cases Y v <;> rfl

/-- `symDiff X X = ∅`. -/
theorem symDiff_self {n : Nat} (X : Cut n) : symDiff X X = fun _ => false := by
  funext v; simp only [symDiff]; cases X v <;> rfl

/-- Boolean cut incidence vector `v(S) ∈ {0, 1}^{|E|}`. -/
def cutBits {n : Nat} (G : FinGraph n) (S : Cut n) : Fin G.edgeCount → Bool :=
  fun e => xor (S (G.edgeAt e).1) (S (G.edgeAt e).2)

/-- Rational `0/1` cut incidence vector `v(S) ∈ {0, 1}^{|E|} ⊂ ℚ^{|E|}`. -/
def cutVec {n : Nat} (G : FinGraph n) (S : Cut n) : Fin G.edgeCount → Rat :=
  fun e => if cutBits G S e then 1 else 0

/-- Predicate for cut incidence vectors of `G`. -/
def IsCutVec {n : Nat} (G : FinGraph n) (x : Fin G.edgeCount → Rat) : Prop :=
  ∃ S : Cut n, x = cutVec G S

/-- Cut polytope `CUT(G) = conv{v(S) : S ⊆ V} ⊂ ℚ^{|E|}`. -/
def InCutPolytope {n : Nat} (G : FinGraph n) (x : Fin G.edgeCount → Rat) : Prop :=
  InConvHull (IsCutVec G) x

/-- Cardinality `|δ(S)|` of the cut-set of `S` in `G`. -/
def cutCard {n : Nat} (G : FinGraph n) (S : Cut n) : Nat :=
  (List.finRange G.edgeCount).countP (cutBits G S)

/-- Hamming distance between two Boolean vectors of length `m`. -/
def hammingDist {m : Nat} (a b : Fin m → Bool) : Nat :=
  (List.finRange m).countP (fun i => xor (a i) (b i))

/-- Complement invariance `δ(V \ S) = δ(S)`. -/
theorem cutBits_compl {n : Nat} (G : FinGraph n) (S : Cut n) :
    cutBits G (complCut S) = cutBits G S := by
  funext e; simp only [cutBits, complCut]; cases S (G.edgeAt e).1 <;> cases S (G.edgeAt e).2 <;> rfl

/-- Complement invariance `v(V \ S) = v(S)`. -/
theorem cutVec_compl {n : Nat} (G : FinGraph n) (S : Cut n) :
    cutVec G (complCut S) = cutVec G S := by funext e; simp [cutVec, cutBits_compl]

/-- Symmetric-difference identity `δ(X) Δ δ(Y) = δ(X Δ Y)`. -/
theorem cutBits_symDiff {n : Nat} (G : FinGraph n) (X Y : Cut n) :
    cutBits G (symDiff X Y) = fun e => xor (cutBits G X e) (cutBits G Y e) := by
  funext e; simp only [cutBits, symDiff]
  cases X (G.edgeAt e).1 <;> cases X (G.edgeAt e).2 <;>
    cases Y (G.edgeAt e).1 <;> cases Y (G.edgeAt e).2 <;> rfl

/-- Rational cut-vector equality is equivalent to Boolean cut-vector equality. -/
theorem cutVec_eq_iff_cutBits_eq {n : Nat} (G : FinGraph n) (X Y : Cut n) :
    cutVec G X = cutVec G Y ↔ cutBits G X = cutBits G Y := by
  constructor
  · intro h; funext e; have he := congrFun h e; simp only [cutVec] at he
    cases hx : cutBits G X e <;> cases hy : cutBits G Y e <;> simp [hx, hy] at he ⊢
  · intro h; funext e; simp [cutVec, h]

/-- Hamming distance between `cutBits G X` and `cutBits G Y` equals `|δ(X Δ Y)|`. -/
theorem hammingDist_cutBits {n : Nat} (G : FinGraph n) (X Y : Cut n) :
    hammingDist (cutBits G X) (cutBits G Y) = cutCard G (symDiff X Y) := by
  unfold hammingDist cutCard; rw [cutBits_symDiff]

/-- Triangle inequality for Hamming distance. -/
theorem hammingDist_triangle {m : Nat} (a b c : Fin m → Bool) :
    hammingDist a c ≤ hammingDist a b + hammingDist b c := by
  unfold hammingDist
  suffices ∀ l : List (Fin m),
      l.countP (fun i => xor (a i) (c i)) ≤
        l.countP (fun i => xor (a i) (b i)) + l.countP (fun i => xor (b i) (c i)) from
    this (List.finRange m)
  intro l; induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => simp only [List.countP_cons]; cases a x <;> cases b x <;> cases c x <;> simp <;> omega

/-- In a connected graph `G`, `cutVec G X = cutVec G Y ↔ X = Y ∨ X = complCut Y`. -/
theorem cutVec_eq_iff_of_connected {n : Nat} (G : FinGraph n) (hconn : IsConnected G)
    (X Y : Cut n) : cutVec G X = cutVec G Y ↔ X = Y ∨ X = complCut Y := by
  constructor
  · intro h
    have hb := (cutVec_eq_iff_cutBits_eq G X Y).mp h
    let S := symDiff X Y
    have h0 : ∀ e, cutBits G S e = false := fun e => by
      change cutBits G (symDiff X Y) e = false
      rw [cutBits_symDiff, hb]; dsimp only; cases cutBits G Y e <;> rfl
    have hedge : ∀ u v, G.adj u v = true → S u = S v := fun u v huv => by
      obtain ⟨i, hi⟩ := G.exists_edgeIdx_symm huv
      have hbi := h0 i; simp only [cutBits] at hbi
      rcases hi with h1 | h2
      · rw [h1] at hbi; cases hu : S u <;> cases hv : S v <;> simp_all
      · rw [h2] at hbi; cases hu : S u <;> cases hv : S v <;> simp_all
    have hreach : ∀ u v, Reachable G u v → S u = S v := fun u v hr => by
      induction hr with | refl => rfl | step hadj _ ih => exact (hedge _ _ hadj).trans ih
    cases hv0 : S ⟨0, hconn.1⟩
    · left; funext v; have hv := (hreach v ⟨0, hconn.1⟩ (hconn.2 v _)).trans hv0
      simp only [S, symDiff] at hv; cases hX : X v <;> cases hY : Y v <;> simp_all
    · right; funext v; have hv := (hreach v ⟨0, hconn.1⟩ (hconn.2 v _)).trans hv0
      simp only [S, symDiff, complCut] at hv ⊢; cases hX : X v <;> cases hY : Y v <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · exact cutVec_compl G Y

/-- In a connected graph, `v(X) ≠ v(Y)` iff `X Δ Y` takes both `true` and `false`. -/
theorem cutVec_ne_iff_symDiff_splits {n : Nat} (G : FinGraph n) (hconn : IsConnected G)
    (X Y : Cut n) :
    cutVec G X ≠ cutVec G Y ↔
      (∃ u : Fin n, symDiff X Y u = true) ∧ (∃ v : Fin n, symDiff X Y v = false) := by
  rw [ne_eq, cutVec_eq_iff_of_connected G hconn X Y]
  constructor
  · intro hne; refine ⟨?_, ?_⟩
    · by_cases h : ∃ u, symDiff X Y u = true
      · exact h
      · exfalso; apply hne; left; funext u
        cases hu : symDiff X Y u
        · simp only [symDiff] at hu; cases hX : X u <;> cases hY : Y u <;> simp_all
        · exact absurd ⟨u, hu⟩ h
    · by_cases h : ∃ v, symDiff X Y v = false
      · exact h
      · exfalso; apply hne; right; funext v
        cases hv : symDiff X Y v
        · exact absurd ⟨v, hv⟩ h
        · simp only [symDiff, complCut] at hv ⊢; cases hX : X v <;> cases hY : Y v <;> simp_all
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ (rfl | rfl)
    · simp [symDiff] at hu
    · simp only [symDiff, complCut] at hv; cases Y v <;> simp at hv

/-- Strict `ratFinSum` inequality when `f ≤ g` everywhere and `f i < g i` at one index `i`. -/
theorem ratFinSum_lt_of_le_of_lt {d : Nat} {f g : Fin d → Rat}
    (hle : ∀ j, f j ≤ g j) {i : Fin d} (hlt : f i < g i) : ratFinSum f < ratFinSum g := by
  have hdiff := ratFinSum_sub g f
  have hge := le_ratFinSum_of_nonneg (f := fun j => g j - f j) (fun j => by have := hle j; grind) i
  have hge' : g i - f i ≤ ratFinSum g - ratFinSum f := by rw [← hdiff]; exact hge
  grind

/-- Every cut vector `v(S)` is a uniquely exposed extreme point of `CUT(G)`. -/
theorem cutVec_is_exposed_extreme {n : Nat} (G : FinGraph n) (S : Cut n) :
    ∃ c : Fin G.edgeCount → Rat,
      ∀ x : Fin G.edgeCount → Rat, InCutPolytope G x →
        dotQ c x ≤ dotQ c (cutVec G S) ∧
        (dotQ c x = dotQ c (cutVec G S) → x = cutVec G S) := by
  let c : Fin G.edgeCount → Rat := fun e => if cutBits G S e then 1 else -1
  have hstep : ∀ (T : Cut n) (e : Fin G.edgeCount), c e * cutVec G T e ≤ c e * cutVec G S e :=
    fun T e => by simp only [c, cutVec]; cases cutBits G S e <;> cases cutBits G T e <;> grind
  have hstrict : ∀ T : Cut n, cutVec G T ≠ cutVec G S →
      dotQ c (cutVec G T) < dotQ c (cutVec G S) := fun T hne => by
    have hneB : cutBits G T ≠ cutBits G S := fun h => hne ((cutVec_eq_iff_cutBits_eq G T S).mpr h)
    have hex : ∃ e, cutBits G T e ≠ cutBits G S e := by
      by_cases h : ∃ e, cutBits G T e ≠ cutBits G S e
      · exact h
      · exfalso; apply hneB; funext e; by_cases he : cutBits G T e = cutBits G S e
        · exact he
        · exact absurd ⟨e, he⟩ h
    rcases hex with ⟨e₀, he₀⟩
    refine ratFinSum_lt_of_le_of_lt (hstep T) (i := e₀) ?_
    simp only [c, cutVec]; cases h1 : cutBits G S e₀ <;> cases h2 : cutBits G T e₀
    · exact absurd (h2.trans h1.symm) he₀
    · grind
    · grind
    · exact absurd (h2.trans h1.symm) he₀
  refine ⟨c, fun x hx => ⟨inConvHull_valid_le (fun v ⟨T, hT⟩ => hT ▸ ratFinSum_le (hstep T)) hx,
    fun heq => ?_⟩⟩
  rcases hx with ⟨m, lam, v, ⟨hnn, hsum⟩, hv, rfl⟩
  have hcomb : ratFinSum (fun j => lam j * dotQ c (v j)) = dotQ c (cutVec G S) := by
    rw [← dotQ_convCombo]; exact heq
  have hall : ∀ j : Fin m, 0 < lam j → v j = cutVec G S := fun j hj => by
    by_cases hvj : v j = cutVec G S
    · exact hvj
    · exfalso; rcases hv j with ⟨T, hT⟩
      have hltT := hT ▸ hstrict T (hT ▸ hvj)
      have hterm_le : ∀ k, lam k * dotQ c (v k) ≤ lam k * dotQ c (cutVec G S) := fun k => by
        rcases hv k with ⟨Tk, hTk⟩
        exact Rat.mul_le_mul_of_nonneg_left (hTk ▸ ratFinSum_le (hstep Tk)) (hnn k)
      have hterm_lt : lam j * dotQ c (v j) < lam j * dotQ c (cutVec G S) := by
        have := Rat.mul_pos hj (show 0 < dotQ c (cutVec G S) - dotQ c (v j) by grind); grind
      have hltSum := ratFinSum_lt_of_le_of_lt hterm_le hterm_lt
      rw [ratFinSum_mul_right, hsum, Rat.one_mul] at hltSum; grind
  funext e; simp only [convCombo]
  have hcongr : ratFinSum (fun j => lam j * v j e) = ratFinSum (fun j => lam j * cutVec G S e) :=
    ratFinSum_congr fun j => by
      have := hnn j; by_cases hp : 0 < lam j
      · rw [hall j hp]
      · have hz : lam j = 0 := by grind
        simp [hz, Rat.zero_mul]
  rw [hcongr, ratFinSum_mul_right, hsum, Rat.one_mul]

/-- Exposed 1-face adjacency of two cut vertices in `CUT(G)`. -/
def CutEdgeExposed {n : Nat} (G : FinGraph n) (X Y : Cut n) : Prop :=
  cutVec G X ≠ cutVec G Y ∧
  ∃ c : Fin G.edgeCount → Rat,
    dotQ c (cutVec G X) = dotQ c (cutVec G Y) ∧
    ∀ Z : Cut n, cutVec G Z ≠ cutVec G X → cutVec G Z ≠ cutVec G Y →
      dotQ c (cutVec G Z) < dotQ c (cutVec G X)

/-- Geometric segment-face adjacency of two cut vertices in `CUT(G)`. -/
def CutEdgeSegment {n : Nat} (G : FinGraph n) (X Y : Cut n) : Prop :=
  cutVec G X ≠ cutVec G Y ∧
  ∀ (t : Rat), 0 ≤ t → t ≤ 1 →
    ∀ (m : Nat) (lam : Fin m → Rat) (v : Fin m → Fin G.edgeCount → Rat),
      IsConvexWeights lam → (∀ j, IsCutVec G (v j)) →
      convCombo lam v = (fun e => (1 - t) * cutVec G X e + t * cutVec G Y e) →
      ∀ j, 0 < lam j → v j = cutVec G X ∨ v j = cutVec G Y

/-- Exposed 1-face adjacency implies segment-face adjacency. -/
theorem cutEdgeExposed_imp_segment {n : Nat} {G : FinGraph n} {X Y : Cut n}
    (h : CutEdgeExposed G X Y) : CutEdgeSegment G X Y := by
  rcases h with ⟨hne, c, hXY, hstrict⟩
  refine ⟨hne, fun t _ _ m lam v ⟨hnn, hsum⟩ hv hcomb j hj => ?_⟩
  by_cases hmem : v j = cutVec G X ∨ v j = cutVec G Y
  · exact hmem
  · exfalso
    have hneX : v j ≠ cutVec G X := fun h => hmem (Or.inl h)
    have hneY : v j ≠ cutVec G Y := fun h => hmem (Or.inr h)
    rcases hv j with ⟨Zj, hZj⟩
    have hlt_j := hZj ▸ hstrict Zj (hZj ▸ hneX) (hZj ▸ hneY)
    have hle_k : ∀ k, lam k * dotQ c (v k) ≤ lam k * dotQ c (cutVec G X) := fun k => by
      rcases hv k with ⟨Zk, hZk⟩
      refine Rat.mul_le_mul_of_nonneg_left ?_ (hnn k)
      by_cases hkX : v k = cutVec G X
      · rw [hkX]; exact Rat.le_refl
      · by_cases hkY : v k = cutVec G Y
        · rw [hkY, ← hXY]; exact Rat.le_refl
        · exact Rat.le_of_lt (hZk ▸ hstrict Zk (hZk ▸ hkX) (hZk ▸ hkY))
    have hlt_term : lam j * dotQ c (v j) < lam j * dotQ c (cutVec G X) := by
      have := Rat.mul_pos hj (show 0 < dotQ c (cutVec G X) - dotQ c (v j) by grind); grind
    have hlt_lhs := ratFinSum_lt_of_le_of_lt hle_k hlt_term
    rw [ratFinSum_mul_right, hsum, Rat.one_mul, ← dotQ_convCombo] at hlt_lhs
    have hrhs : dotQ c (convCombo lam v) = dotQ c (cutVec G X) := by
      rw [hcomb]; unfold dotQ
      have hrew : ratFinSum (fun e => c e * ((1 - t) * cutVec G X e + t * cutVec G Y e)) =
          (1 - t) * ratFinSum (fun e => c e * cutVec G X e) +
          t * ratFinSum (fun e => c e * cutVec G Y e) := by
        rw [← ratFinSum_mul_left, ← ratFinSum_mul_left, ← ratFinSum_add]
        exact ratFinSum_congr fun e => by grind
      rw [hrew]; change (1 - t) * dotQ c (cutVec G X) + t * dotQ c (cutVec G Y) = _
      rw [← hXY, ← Rat.add_mul]; have h1 : (1 - t) + t = 1 := by grind
      rw [h1, Rat.one_mul]; rfl
    have hlt_comb : dotQ c (convCombo lam v) < dotQ c (cutVec G X) := hlt_lhs
    rw [hrhs] at hlt_comb
    exact Rat.lt_irrefl hlt_comb

/-- Barahona–Mahjoub spanning-tree linear functional `c_e ∈ {-1, 0, +1}` on `T₁ ∪ T₂`. -/
def bmWeight {n : Nat} (G T₁ T₂ : FinGraph n) (X Y : Cut n) : Fin G.edgeCount → Rat :=
  fun e =>
    let p := G.edgeAt e
    if T₁.adj p.1 p.2 || T₂.adj p.1 p.2 then
      if cutBits G X e && cutBits G Y e then 1 else -1
    else 0

/-- Barahona–Mahjoub sufficiency: `compCount (H_{X Δ Y}) = 2` implies `CutEdgeExposed G X Y`. -/
theorem barahona_mahjoub_suff {n : Nat} (G : FinGraph n) (hconn : IsConnected G)
    (X Y : Cut n) (h2 : compCount (G.cutRemain (symDiff X Y)) = 2) :
    CutEdgeExposed G X Y := by
  let S := symDiff X Y
  rcases (compCount_cutRemain_eq_two_iff G S hconn).mp h2 with ⟨hS, hSc⟩
  obtain ⟨T₁, hT1_sub, _, hT1_reach⟩ := exists_spanningForest (G.restrict S)
  obtain ⟨T₂, hT2_sub, _, hT2_reach⟩ := exists_spanningForest (G.restrict (fun v => !S v))
  have hne : cutVec G X ≠ cutVec G Y :=
    (cutVec_ne_iff_symDiff_splits G hconn X Y).mpr
      ⟨hS.1, let ⟨v, hv⟩ := hSc.1; ⟨v, by change S v = false; cases h : S v <;> simp_all⟩⟩
  have hagree : ∀ e, (T₁.adj (G.edgeAt e).1 (G.edgeAt e).2 ||
      T₂.adj (G.edgeAt e).1 (G.edgeAt e).2) = true → cutBits G X e = cutBits G Y e := fun e ht => by
    have hsame : S (G.edgeAt e).1 = S (G.edgeAt e).2 := by
      rcases Bool.or_eq_true_iff.mp ht with h1 | h2'
      · have hr := hT1_sub _ _ h1; simp only [FinGraph.restrict, Bool.and_eq_true] at hr; rw [hr.1.1, hr.1.2]
      · have hr := hT2_sub _ _ h2'; simp only [FinGraph.restrict, Bool.and_eq_true, Bool.not_eq_true'] at hr
        rw [hr.1.1, hr.1.2]
    have hbit : cutBits G S e = false := by simp only [cutBits, hsame]; cases S (G.edgeAt e).2 <;> rfl
    change cutBits G (symDiff X Y) e = false at hbit
    rw [cutBits_symDiff] at hbit; dsimp only at hbit
    cases hx : cutBits G X e <;> cases hy : cutBits G Y e <;> simp_all
  let c := bmWeight G T₁ T₂ X Y
  have hXY : dotQ c (cutVec G X) = dotQ c (cutVec G Y) :=
    ratFinSum_congr fun e => by
      simp only [c, bmWeight]
      cases ht : (T₁.adj (G.edgeAt e).1 (G.edgeAt e).2 || T₂.adj (G.edgeAt e).1 (G.edgeAt e).2)
      · simp
      · simp only [↓reduceIte, cutVec, hagree e ht]
  have hterm_le : ∀ (Z : Cut n) (e : Fin G.edgeCount), c e * cutVec G Z e ≤ c e * cutVec G X e :=
    fun Z e => by
      simp only [c, bmWeight]
      cases ht : (T₁.adj (G.edgeAt e).1 (G.edgeAt e).2 || T₂.adj (G.edgeAt e).1 (G.edgeAt e).2)
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.zero_mul]; exact Rat.le_refl
      · simp only [↓reduceIte, hagree e ht, Bool.and_self, cutVec]
        cases cutBits G Y e <;> cases cutBits G Z e <;> grind
  refine ⟨hne, c, hXY, fun Z hZX hZY => ?_⟩
  have hex : ∃ e, (T₁.adj (G.edgeAt e).1 (G.edgeAt e).2 ||
      T₂.adj (G.edgeAt e).1 (G.edgeAt e).2) = true ∧ cutBits G Z e ≠ cutBits G X e := by
    by_cases h : ∃ e, (T₁.adj (G.edgeAt e).1 (G.edgeAt e).2 ||
        T₂.adj (G.edgeAt e).1 (G.edgeAt e).2) = true ∧ cutBits G Z e ≠ cutBits G X e
    · exact h
    · exfalso
      have hall : ∀ e, (T₁.adj (G.edgeAt e).1 (G.edgeAt e).2 ||
          T₂.adj (G.edgeAt e).1 (G.edgeAt e).2) = true → cutBits G Z e = cutBits G X e :=
        fun e ht => by
          by_cases he : cutBits G Z e = cutBits G X e
          · exact he
          · exact absurd ⟨e, ht, he⟩ h
      let D := symDiff Z X
      have hD_edge : ∀ u v, (T₁.adj u v || T₂.adj u v) = true → D u = D v := fun u v huv => by
        have hg : G.adj u v = true := by
          rcases Bool.or_eq_true_iff.mp huv with h1 | h2'
          · exact (G.restrict_isSubgraph S) u v (hT1_sub u v h1)
          · exact (G.restrict_isSubgraph _) u v (hT2_sub u v h2')
        obtain ⟨i, hi⟩ := G.exists_edgeIdx_symm hg
        have hti : (T₁.adj (G.edgeAt i).1 (G.edgeAt i).2 ||
            T₂.adj (G.edgeAt i).1 (G.edgeAt i).2) = true := by
          rcases hi with h1 | h2
          · simpa [h1] using huv
          · rw [h2, T₁.symm, T₂.symm]; exact huv
        have hbit := congrFun (cutBits_symDiff G Z X) i
        rw [hall i hti] at hbit
        have hzf : cutBits G D i = false := by
          change cutBits G (symDiff Z X) i = false
          rw [hbit]; cases cutBits G X i <;> rfl
        simp only [cutBits] at hzf
        rcases hi with h1 | h2
        · rw [h1] at hzf; cases hu : D u <;> cases hv : D v <;> simp_all
        · rw [h2] at hzf; cases hu : D u <;> cases hv : D v <;> simp_all
      have hD1 : ∀ u v, Reachable T₁ u v → D u = D v := fun u v hr => by
        induction hr with | refl => rfl | step hadj _ ih => exact (hD_edge _ _ (by simp [hadj])).trans ih
      have hD2 : ∀ u v, Reachable T₂ u v → D u = D v := fun u v hr => by
        induction hr with | refl => rfl | step hadj _ ih => exact (hD_edge _ _ (by simp [hadj])).trans ih
      rcases hS.1 with ⟨v1, hv1⟩; rcases hSc.1 with ⟨v2, hv2⟩
      have hc1 : ∀ v, S v = true → D v = D v1 := fun v hv => hD1 v v1 ((hT1_reach v v1).mpr (hS.2 v v1 hv hv1))
      have hc2 : ∀ v, S v = false → D v = D v2 := fun v hv =>
        hD2 v v2 ((hT2_reach v v2).mpr (hSc.2 v v2 (by simp [hv]) hv2))
      cases hb1 : D v1 <;> cases hb2 : D v2
      · apply hZX; congr 1; funext v
        have hDv : D v = false := by
          cases hSv : S v
          · exact (hc2 v hSv).trans hb2
          · exact (hc1 v hSv).trans hb1
        simp only [D, symDiff] at hDv; cases hZ : Z v <;> cases hX : X v <;> simp_all
      · apply hZY; rw [← cutVec_compl G Y]; congr 1; funext v
        cases hSv : S v
        · have hDv := (hc2 v hSv).trans hb2; simp only [D, S, symDiff, complCut] at hDv hSv ⊢
          cases hZ : Z v <;> cases hX : X v <;> cases hY : Y v <;> simp_all
        · have hDv := (hc1 v hSv).trans hb1; simp only [D, S, symDiff, complCut] at hDv hSv ⊢
          cases hZ : Z v <;> cases hX : X v <;> cases hY : Y v <;> simp_all
      · apply hZY; congr 1; funext v
        cases hSv : S v
        · have hDv := (hc2 v hSv).trans hb2; simp only [D, S, symDiff] at hDv hSv
          cases hZ : Z v <;> cases hX : X v <;> cases hY : Y v <;> simp_all
        · have hDv := (hc1 v hSv).trans hb1; simp only [D, S, symDiff] at hDv hSv
          cases hZ : Z v <;> cases hX : X v <;> cases hY : Y v <;> simp_all
      · apply hZX; rw [← cutVec_compl G X]; congr 1; funext v
        have hDv : D v = true := by
          cases hSv : S v
          · exact (hc2 v hSv).trans hb2
          · exact (hc1 v hSv).trans hb1
        simp only [D, symDiff, complCut] at hDv ⊢; cases hZ : Z v <;> cases hX : X v <;> simp_all
  rcases hex with ⟨e₀, ht₀, hne₀⟩
  refine ratFinSum_lt_of_le_of_lt (hterm_le Z) (i := e₀) ?_
  have hag := hagree e₀ ht₀
  simp only [c, bmWeight, ht₀, ↓reduceIte, hag, Bool.and_self, cutVec]; rw [hag] at hne₀
  cases hY : cutBits G Y e₀ <;> cases hZ : cutBits G Z e₀
  · exact absurd (hZ.trans hY.symm) hne₀
  · grind
  · grind
  · exact absurd (hZ.trans hY.symm) hne₀

/-- Pigeonhole component selection (`[Nikolaev24-P2-2]`): when `compCount (H_{X Δ Y}) ≥ 3`,
selecting a component `L` from a side with `≥ 2` components produces a nontrivial midpoint
`v(X Δ L) + v(Y Δ L) = v(X) + v(Y)` with both `v(X Δ L)` and `v(Y Δ L)` distinct from `v(X), v(Y)`. -/
theorem exists_pigeonhole_midpoint {n : Nat} (G : FinGraph n) (hconn : IsConnected G)
    (X Y : Cut n) (h3 : 3 ≤ compCount (G.cutRemain (symDiff X Y))) :
    ∃ L : Cut n,
      (∀ e, cutVec G (symDiff X L) e + cutVec G (symDiff Y L) e =
            cutVec G X e + cutVec G Y e) ∧
      cutVec G (symDiff X L) ≠ cutVec G X ∧ cutVec G (symDiff X L) ≠ cutVec G Y ∧
      cutVec G (symDiff Y L) ≠ cutVec G X ∧ cutVec G (symDiff Y L) ≠ cutVec G Y := by
  let S := symDiff X Y
  have hsplit := compCount_cutRemain_split G S
  have hpig : ∃ side : Cut n, (side = S ∨ side = complCut S) ∧ 2 ≤ compCountSide G side := by
    by_cases h1 : 2 ≤ compCountSide G S
    · exact ⟨S, Or.inl rfl, h1⟩
    · refine ⟨complCut S, Or.inr rfl, ?_⟩
      change 2 ≤ compCountSide G (fun v => !S v)
      have h3' : 3 ≤ compCount (G.cutRemain S) := h3
      omega
  rcases hpig with ⟨side, hside, hge2⟩
  have hrem_eq : G.cutRemain side = G.cutRemain S := by
    rcases hside with rfl | rfl
    · rfl
    · apply FinGraph.ext; intro a b; simp only [FinGraph.cutRemain, complCut]
      cases S a <;> cases S b <;> rfl
  let p : Fin n → Bool := fun v => side v && isCompRep (G.cutRemain side) v
  have hfilt : 2 ≤ ((List.finRange n).filter p).length := by
    rw [← List.countP_eq_length_filter]; exact hge2
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  cases hfl : (List.finRange n).filter p with
  | nil => simp [hfl] at hfilt
  | cons r₁ rest =>
    cases rest with
    | nil => simp [hfl] at hfilt
    | cons r₂ tail =>
      rw [hfl, List.nodup_cons] at hnd
      have hrne : r₁ ≠ r₂ := fun h => hnd.1 (h ▸ List.mem_cons_self)
      have hm1 := (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).2
      have hm2 := (List.mem_filter.mp (hfl ▸ List.mem_cons_of_mem r₁ List.mem_cons_self)).2
      simp only [p, Bool.and_eq_true] at hm1 hm2
      let L : Cut n := fun v => reachBool (G.cutRemain side) r₁ v
      have hLr1 : L r₁ = true := (reachBool_eq_true_iff _ r₁ r₁).mpr (Reachable.refl r₁)
      have hLr2 : L r₂ = false := by
        cases h : L r₂
        · rfl
        · exact absurd (compRep_eq_of_reachable _ hm1.2 hm2.2 ((reachBool_eq_true_iff _ r₁ r₂).mp h)) hrne
      have hL_sub : ∀ v, L v = true → side v = true := fun v hv =>
        ((reachable_cutRemain_iff_restrict G side hm1.1).mp ((reachBool_eq_true_iff _ r₁ v).mp hv)).1
      have hdelta : ∀ e, cutBits G L e = true → cutBits G S e = true := fun e hLe => by
        cases hSe : cutBits G S e
        · exfalso
          have hsameS : S (G.edgeAt e).1 = S (G.edgeAt e).2 := by
            simp only [cutBits] at hSe
            cases h1 : S (G.edgeAt e).1 <;> cases h2 : S (G.edgeAt e).2 <;> simp_all
          have hsameSide : side (G.edgeAt e).1 = side (G.edgeAt e).2 := by
            rcases hside with rfl | rfl <;> simp [complCut, hsameS]
          have hedge : (G.cutRemain side).adj (G.edgeAt e).1 (G.edgeAt e).2 = true := by
            simp [FinGraph.cutRemain, (G.edgeAt_spec e).2, hsameSide]
          have hLeq : L (G.edgeAt e).1 = L (G.edgeAt e).2 := by
            apply Bool.eq_iff_iff.mpr; rw [reachBool_eq_true_iff, reachBool_eq_true_iff]
            exact ⟨fun h => h.trans (Reachable.step hedge (Reachable.refl _)),
                   fun h => h.trans (Reachable.step ((G.cutRemain side).symm _ _ ▸ hedge) (Reachable.refl _))⟩
          simp only [cutBits, hLeq] at hLe; cases L (G.edgeAt e).2 <;> simp at hLe
        · rfl
      have hother : ∃ v₀, side v₀ = false := by
        by_cases h : ∃ v₀, side v₀ = false
        · exact h
        · exfalso
          have hall : ∀ v, side v = true := fun v => by
            cases hv : side v
            · exact absurd ⟨v, hv⟩ h
            · rfl
          have hG : G.cutRemain side = G :=
            FinGraph.ext fun a b => by simp [FinGraph.cutRemain, hall a, hall b]
          have h1 : compCount (G.cutRemain S) = 1 := by
            rw [← hrem_eq, hG]; exact (isConnected_iff_compCount_eq_one G).mp hconn
          have h3' : 3 ≤ compCount (G.cutRemain S) := h3
          omega
      rcases hother with ⟨v₀, hv₀⟩
      have hLv0 : L v₀ = false := by
        cases h : L v₀
        · rfl
        · exfalso; have := hL_sub v₀ h; rw [hv₀] at this; cases this
      have hmid : ∀ e, cutVec G (symDiff X L) e + cutVec G (symDiff Y L) e =
          cutVec G X e + cutVec G Y e := fun e => by
        simp only [cutVec, cutBits_symDiff]
        cases hLe : cutBits G L e
        · simp
        · have hSe := hdelta e hLe
          change cutBits G (symDiff X Y) e = true at hSe
          rw [cutBits_symDiff] at hSe; dsimp only at hSe
          cases hx : cutBits G X e <;> cases hy : cutBits G Y e <;> simp [hx, hy] at hSe ⊢
          · grind
          · grind
      have hSL : (∃ a, symDiff S L a = true) ∧ (∃ b, symDiff S L b = false) := by
        rcases hside with rfl | rfl
        · exact ⟨⟨r₂, by simp [symDiff, hm2.1, hLr2]⟩, ⟨v₀, by simp [symDiff, hv₀, hLv0]⟩⟩
        · have hSr2 : S r₂ = false := by
            have := hm2.1; simp only [complCut] at this; cases h : S r₂ <;> simp_all
          have hSv0 : S v₀ = true := by
            simp only [complCut] at hv₀; cases h : S v₀ <;> simp_all
          exact ⟨⟨v₀, by simp [symDiff, hSv0, hLv0]⟩, ⟨r₂, by simp [symDiff, hSr2, hLr2]⟩⟩
      have hXLX : symDiff (symDiff X L) X = L := by
        funext v; simp only [symDiff]; cases X v <;> cases L v <;> rfl
      have hYLY : symDiff (symDiff Y L) Y = L := by
        funext v; simp only [symDiff]; cases Y v <;> cases L v <;> rfl
      have hXLY : symDiff (symDiff X L) Y = symDiff S L := by
        funext v; simp only [S, symDiff]; cases X v <;> cases Y v <;> cases L v <;> rfl
      have hYLX : symDiff (symDiff Y L) X = symDiff S L := by
        funext v; simp only [S, symDiff]; cases X v <;> cases Y v <;> cases L v <;> rfl
      refine ⟨L, hmid, ?_, ?_, ?_, ?_⟩
      · rw [cutVec_ne_iff_symDiff_splits G hconn, hXLX]; exact ⟨⟨r₁, hLr1⟩, ⟨r₂, hLr2⟩⟩
      · rw [cutVec_ne_iff_symDiff_splits G hconn, hXLY]; exact hSL
      · rw [cutVec_ne_iff_symDiff_splits G hconn, hYLX]; exact hSL
      · rw [cutVec_ne_iff_symDiff_splits G hconn, hYLY]; exact ⟨⟨r₁, hLr1⟩, ⟨r₂, hLr2⟩⟩

private theorem ratFinSum_two (f : Fin 2 → Rat) :
    ratFinSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rw [ratFinSum_snoc, ratFinSum_snoc, ratFinSum_zero_dim, Rat.zero_add]; rfl

/-- Barahona–Mahjoub necessity: segment-face adjacency implies `compCount (H_{X Δ Y}) = 2`. -/
theorem barahona_mahjoub_nec {n : Nat} (G : FinGraph n) (hconn : IsConnected G)
    (X Y : Cut n) (hseg : CutEdgeSegment G X Y) :
    compCount (G.cutRemain (symDiff X Y)) = 2 := by
  rcases (cutVec_ne_iff_symDiff_splits G hconn X Y).mp hseg.1 with ⟨hSt, ⟨v, hSf⟩⟩
  have hge2 : 2 ≤ compCount (G.cutRemain (symDiff X Y)) := by
    rw [compCount_cutRemain_split]
    have h1 := compCountSide_pos G (symDiff X Y) hSt
    have h2 := compCountSide_pos G (fun x => !(symDiff X Y x)) ⟨v, by simp [hSf]⟩; omega
  by_cases h3 : 3 ≤ compCount (G.cutRemain (symDiff X Y))
  · exfalso
    obtain ⟨L, hmid, hXL_X, hXL_Y, _, _⟩ := exists_pigeonhole_midpoint G hconn X Y h3
    let half : Rat := (1 : Rat) / 2
    let lam : Fin 2 → Rat := fun _ => half
    let pts : Fin 2 → Fin G.edgeCount → Rat := fun j =>
      if j.val == 0 then cutVec G (symDiff X L) else cutVec G (symDiff Y L)
    have hweights : IsConvexWeights lam := by
      refine ⟨fun _ => by grind, ?_⟩
      rw [ratFinSum_two]; simp only [lam, half]; grind
    have hcuts : ∀ j, IsCutVec G (pts j) := fun j => by
      cases hj : (j.val == 0)
      · exact ⟨symDiff Y L, by simp only [pts, hj, Bool.false_eq_true, ↓reduceIte]⟩
      · exact ⟨symDiff X L, by simp only [pts, hj, ↓reduceIte]⟩
    have hcomb : convCombo lam pts =
        (fun e => (1 - half) * cutVec G X e + half * cutVec G Y e) := by
      funext e; unfold convCombo; rw [ratFinSum_two]
      simp only [lam, pts, beq_self_eq_true, ↓reduceIte,
        show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true]
      have hm := hmid e; grind
    have hres := hseg.2 half (by grind) (by grind) 2 lam pts hweights hcuts hcomb
      ⟨0, by omega⟩ (by grind)
    simp only [pts, beq_self_eq_true, ↓reduceIte] at hres
    rcases hres with h1 | h2
    · exact hXL_X h1
    · exact hXL_Y h2
  · omega

/-- **Theorem 1 (Barahona and Mahjoub 1986):** For any connected graph `G`, exposed 1-face
adjacency, geometric segment-face adjacency, and `compCount (H_{X Δ Y}) = 2` are equivalent. -/
theorem theorem1_barahona_mahjoub {n : Nat} (G : FinGraph n) (hconn : IsConnected G)
    (X Y : Cut n) :
    (CutEdgeExposed G X Y ↔ compCount (G.cutRemain (symDiff X Y)) = 2) ∧
    (CutEdgeSegment G X Y ↔ compCount (G.cutRemain (symDiff X Y)) = 2) ∧
    (CutEdgeExposed G X Y ↔ CutEdgeSegment G X Y) :=
  ⟨⟨fun h => barahona_mahjoub_nec G hconn X Y (cutEdgeExposed_imp_segment h),
    barahona_mahjoub_suff G hconn X Y⟩,
   ⟨barahona_mahjoub_nec G hconn X Y,
    fun h => cutEdgeExposed_imp_segment (barahona_mahjoub_suff G hconn X Y h)⟩,
   ⟨cutEdgeExposed_imp_segment,
    fun h => barahona_mahjoub_suff G hconn X Y (barahona_mahjoub_nec G hconn X Y h)⟩⟩

/-! ## Section 4: 1-Skeleton Metric and Subgraph Monotonicity (Theorem 2) -/

/-- Canonical 1-skeleton adjacency predicate on `CUT(G)`. -/
def CutAdj {n : Nat} (G : FinGraph n) (X Y : Cut n) : Prop := CutEdgeExposed G X Y

/-- Symmetry of `CutAdj`. -/
theorem CutAdj.symm {n : Nat} {G : FinGraph n} {X Y : Cut n} (h : CutAdj G X Y) : CutAdj G Y X :=
  let ⟨hne, c, hXY, hs⟩ := h; ⟨Ne.symm hne, c, hXY.symm, fun Z hZY hZX => hXY ▸ hs Z hZX hZY⟩

/-- Adjacent cuts have distinct cut vectors. -/
theorem CutAdj.ne {n : Nat} {G : FinGraph n} {X Y : Cut n} (h : CutAdj G X Y) : cutVec G X ≠ cutVec G Y := h.1

/-- `CutAdj` respects cut-vector equality. -/
theorem CutAdj.congr {n : Nat} {G : FinGraph n} {X₁ X₂ Y₁ Y₂ : Cut n}
    (hX : cutVec G X₁ = cutVec G X₂) (hY : cutVec G Y₁ = cutVec G Y₂) (h : CutAdj G X₁ Y₁) :
    CutAdj G X₂ Y₂ :=
  let ⟨hne, c, hXY, hs⟩ := h
  ⟨hX ▸ hY ▸ hne, c, hX ▸ hY ▸ hXY, fun Z hZX hZY => hX ▸ hs Z (hX.symm ▸ hZX) (hY.symm ▸ hZY)⟩

/-- A walk of length `k` in the 1-skeleton of `CUT(G)`. -/
inductive CutWalk {n : Nat} (G : FinGraph n) : Nat → Cut n → Cut n → Prop where
  -- Length-`0` walk between cuts with equal incidence vector.
  | zero {X Y : Cut n} (h : cutVec G X = cutVec G Y) : CutWalk G 0 X Y
  -- Prepending one 1-skeleton edge step.
  | step {k : Nat} {X Y Z : Cut n} : CutAdj G X Y → CutWalk G k Y Z → CutWalk G (k + 1) X Z

/-- Concatenation of 1-skeleton walks adds their lengths. -/
theorem CutWalk.trans {n : Nat} {G : FinGraph n} {k₁ k₂ : Nat} {X Y Z : Cut n}
    (h1 : CutWalk G k₁ X Y) (h2 : CutWalk G k₂ Y Z) : CutWalk G (k₁ + k₂) X Z := by
  induction h1 with
  | zero hXY =>
    rw [Nat.zero_add]
    cases h2 with
    | zero hYZ => exact CutWalk.zero (hXY.trans hYZ)
    | step hadj hrest => exact CutWalk.step (hadj.congr hXY.symm rfl) hrest
  | step hadj _ ih => simpa [Nat.succ_add] using CutWalk.step hadj (ih h2)

/-- Distance upper bound `dist_{CUT(G)}(v(X), v(Y)) ≤ d`. -/
def HasCutDistLe {n : Nat} (G : FinGraph n) (X Y : Cut n) (d : Nat) : Prop := ∃ k ≤ d, CutWalk G k X Y

/-- Diameter upper bound `d(CUT(G)) ≤ d`. -/
def HasCutDiamLe {n : Nat} (G : FinGraph n) (d : Nat) : Prop := ∀ X Y : Cut n, HasCutDistLe G X Y d

/-- Diameter lower bound `d ≤ d(CUT(G))`. -/
def HasCutDiamGe {n : Nat} (G : FinGraph n) (d : Nat) : Prop := ∃ X Y : Cut n, ∀ k, CutWalk G k X Y → d ≤ k

/-- Exact diameter `d(CUT(G)) = d`. -/
def HasExactCutDiam {n : Nat} (G : FinGraph n) (d : Nat) : Prop := HasCutDiamLe G d ∧ HasCutDiamGe G d

/-- Uniqueness of exact diameter. -/
theorem HasExactCutDiam.unique {n : Nat} {G : FinGraph n} {d₁ d₂ : Nat}
    (h1 : HasExactCutDiam G d₁) (h2 : HasExactCutDiam G d₂) : d₁ = d₂ := by
  rcases h1.2 with ⟨X₁, Y₁, hg1⟩; rcases h2.1 X₁ Y₁ with ⟨k₁, hk1, hw1⟩
  rcases h2.2 with ⟨X₂, Y₂, hg2⟩; rcases h1.1 X₂ Y₂ with ⟨k₂, hk2, hw2⟩
  have hle1 := hg1 k₁ hw1; have hle2 := hg2 k₂ hw2; omega

/-- A list of cuts whose incidence vectors form a clique in `CUT(G)`. -/
def IsCutClique {n : Nat} (G : FinGraph n) (C : List (Cut n)) : Prop :=
  ∀ i j : Fin C.length, i ≠ j → CutAdj G C[i.val] C[j.val]

/-- Clique lower bound `k ≤ ω(CUT(G))`. -/
def HasCutCliqueGe {n : Nat} (G : FinGraph n) (k : Nat) : Prop := ∃ C : List (Cut n), C.length = k ∧ IsCutClique G C

/-- Clique upper bound `ω(CUT(G)) ≤ k`. -/
def HasCutCliqueLe {n : Nat} (G : FinGraph n) (k : Nat) : Prop := ∀ C : List (Cut n), IsCutClique G C → C.length ≤ k

/-- Exact clique number `ω(CUT(G)) = k`. -/
def HasExactCutClique {n : Nat} (G : FinGraph n) (k : Nat) : Prop := HasCutCliqueGe G k ∧ HasCutCliqueLe G k

/-- Uniqueness of exact clique number. -/
theorem HasExactCutClique.unique {n : Nat} {G : FinGraph n} {k₁ k₂ : Nat}
    (h1 : HasExactCutClique G k₁) (h2 : HasExactCutClique G k₂) : k₁ = k₂ := by
  rcases h1.1 with ⟨C₁, hl1, hc1⟩; rcases h2.1 with ⟨C₂, hl2, hc2⟩
  have hle1 := h2.2 C₁ hc1; have hle2 := h1.2 C₂ hc2; omega

/-- Proper `c`-coloring of the 1-skeleton of `CUT(G)`. -/
def IsProperCutColoring {n : Nat} (G : FinGraph n) (c : Nat) (col : Cut n → Fin c) : Prop :=
  ∀ X Y : Cut n, CutAdj G X Y → col X ≠ col Y

/-- Chromatic number upper bound `χ(CUT(G)) ≤ c`. -/
def HasCutChromLe {n : Nat} (G : FinGraph n) (c : Nat) : Prop := ∃ col : Cut n → Fin c, IsProperCutColoring G c col

/-- Chromatic bound `ω(CUT(G)) ≤ χ(CUT(G))`. -/
theorem hasCutCliqueLe_of_hasCutChromLe {n : Nat} {G : FinGraph n} {c : Nat}
    (h : HasCutChromLe G c) : HasCutCliqueLe G c := by
  rcases h with ⟨col, hprop⟩
  intro C hcl
  have hnd : (C.map col).Nodup := list_nodup_of_getElem_inj fun i j hi hj hij => by
    by_cases heq : i = j
    · exact heq
    · exfalso
      have hi' : i < C.length := by simpa using hi
      have hj' : j < C.length := by simpa using hj
      have hadj := hcl ⟨i, hi'⟩ ⟨j, hj'⟩ fun h => heq (congrArg Fin.val h)
      simp only [List.getElem_map] at hij
      exact hprop _ _ hadj hij
  simpa using nodup_fin_length_le (C.map col) hnd

/-- **Theorem 2 (Neto 2016):** Adjacency in `CUT(G')` for a connected spanning subgraph `G' ⊆ G`
is inherited by `CUT(G)`. -/
theorem theorem2_subgraph_adjacency {n : Nat} {G' G : FinGraph n}
    (hsub : G'.IsSubgraph G) (hconn' : IsConnected G') {X Y : Cut n}
    (hadj' : CutAdj G' X Y) : CutAdj G X Y := by
  have hconn : IsConnected G := ⟨hconn'.1, fun u v => (hconn'.2 u v).mono hsub⟩
  rw [CutAdj, (theorem1_barahona_mahjoub G hconn X Y).1, compCount_cutRemain_eq_two_iff G _ hconn]
  rw [CutAdj, (theorem1_barahona_mahjoub G' hconn' X Y).1,
      compCount_cutRemain_eq_two_iff G' _ hconn'] at hadj'
  have hsubR : ∀ S, (G'.restrict S).IsSubgraph (G.restrict S) := fun S u v h => by
    simp only [FinGraph.restrict, Bool.and_eq_true] at h ⊢; exact ⟨h.1, hsub u v h.2⟩
  exact ⟨⟨hadj'.1.1, fun u v hu hv => (hadj'.1.2 u v hu hv).mono (hsubR _)⟩,
         ⟨hadj'.2.1, fun u v hu hv => (hadj'.2.2 u v hu hv).mono (hsubR _)⟩⟩

/-- Subgraph monotonicity for 1-skeleton walks, diameter upper bounds, and clique lower bounds. -/
theorem subgraph_diam_and_clique_mono {n : Nat} {G' G : FinGraph n}
    (hsub : G'.IsSubgraph G) (hconn' : IsConnected G') :
    (∀ k X Y, CutWalk G' k X Y → CutWalk G k X Y) ∧
    (∀ d, HasCutDiamLe G' d → HasCutDiamLe G d) ∧
    (∀ k, HasCutCliqueGe G' k → HasCutCliqueGe G k) := by
  have hconn : IsConnected G := ⟨hconn'.1, fun u v => (hconn'.2 u v).mono hsub⟩
  have hwalk : ∀ k X Y, CutWalk G' k X Y → CutWalk G k X Y := fun k X Y hw => by
    induction hw with
    | zero hXY =>
      exact CutWalk.zero ((cutVec_eq_iff_of_connected G hconn _ _).mpr
        ((cutVec_eq_iff_of_connected G' hconn' _ _).mp hXY))
    | step hadj _ ih => exact CutWalk.step (theorem2_subgraph_adjacency hsub hconn' hadj) ih
  exact ⟨hwalk, fun d hd X Y => let ⟨k, hk, hw⟩ := hd X Y; ⟨k, hk, hwalk k X Y hw⟩,
    fun k ⟨C, hl, hc⟩ => ⟨C, hl, fun i j hij => theorem2_subgraph_adjacency hsub hconn' (hc i j hij)⟩⟩

end PNP.Nikolaev24CutPolytopeAdjacencyCore
