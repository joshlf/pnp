/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Cographs, Inline Seinsche Theorem, Kotzig's Bridge Theorem, and Nice Colourings

This module develops the graph-theoretic foundations for Dominic J. D. Hughes's combinatorial
proof system (*Proofs Without Syntax*, *Annals of Mathematics* 164(3):1065–1076, 2006) in pure
core Lean 4 without Mathlib (`0`-Mathlib, `Classical.choice`-free):

1. **Finite Simple Graphs (`CGraph V` and `FinGraph n`):**
   - Vertex-list graphs `CGraph V` over any `[DecidableEq V]` type and fixed-size `FinGraph n`,
     with induced subgraphs, complements, union/join splits, constructive BFS reachability, and
     connected component decompositions.
2. **Inline Seinsche (1974) / `[CLS81]` Theorem (`isCograph_iff_cotree`):**
   - Constructive proof that every `P₄`-free finite graph on `≥ 2` vertices is either disconnected
     or co-disconnected, yielding an equivalence between `P₄`-free non-empty graphs and binary
     `Cotree` expressions over single vertices, disjoint union (`∨`), and complete join (`∧`).
3. **Inline Kotzig's Bridge Theorem via Simple Alternating Paths (`kotzig_unique_pm_has_bridge`):**
   - Constructive proof using simple (vertex-disjoint) `M`-alternating paths `R_simple(x)` that
     every finite graph with a unique perfect matching `M` contains a bridge belonging to `M`.
4. **Nice Colourings, Fusion, Lemmas 7–8, and Polynomial Verifier (`checkNicePoly`):**
   - Coloured cographs, nice colourings (every class has `≤ 2` vertices and no union of two-vertex
     classes induces a matching), Lemma 7 (`fusion_preserves_nice`), Lemma 8
     (`nice_exists_nontrivial_fusion` with strict colour-class count decrease), and the computable
     `O(|V|⁴)` equivalence `checkNicePoly C = true ↔ HasKotzigFusionDecomp C ↔ IsNice C`.
-/

namespace PNP.Hughes06

/-! ## Section 1: List Utilities, Finite Graphs (`CGraph` / `FinGraph`), and Connectivity -/

/-- Singleton list is always duplicate-free. -/
theorem nodup_singleton {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

/-- Deduplicates a list while preserving membership and `Nodup`. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupList xs
      if x ∈ rest then rest else x :: rest

/-- Membership in `dedupList l` coincides with membership in `l`. -/
@[simp] theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ dedupList l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: ys => by
      dsimp only [dedupList]
      by_cases hy : y ∈ dedupList ys
      · simp only [hy, ↓reduceIte, mem_dedupList, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun h => h ▸ mem_dedupList.mp hy) id⟩
      · simp only [hy, ↓reduceIte, List.mem_cons, mem_dedupList]

/-- `dedupList l` is duplicate-free. -/
theorem nodup_dedupList {α : Type} [DecidableEq α] : ∀ l : List α, (dedupList l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte]; exact nodup_dedupList xs
      · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, nodup_dedupList xs⟩

/-- Length of `dedupList l` never exceeds `l.length`. -/
theorem length_dedupList_le {α : Type} [DecidableEq α] : ∀ l : List α, (dedupList l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [dedupList]
      have ih := length_dedupList_le xs
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte, List.length_cons]; omega
      · simp only [hx, ↓reduceIte, List.length_cons]; omega

/-- Filtering preserves `Nodup`. -/
theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p hl

/-- Mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hl => by
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, nodup_map_of_inj hinj hl.2⟩
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      exact hl.1 (hinj y x heq ▸ hy)

/-- Reversing a `Nodup` list preserves `Nodup`. -/
theorem nodup_reverse {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hl => by
      rw [List.nodup_cons] at hl
      rw [List.reverse_cons]
      refine List.nodup_append.mpr ⟨nodup_reverse hl.2, nodup_singleton x, fun a ha b hb => ?_⟩
      rw [List.mem_reverse] at ha
      rw [List.mem_singleton] at hb
      subst hb
      exact fun heq => hl.1 (heq ▸ ha)

/-- Removing a single element via `List.erase` preserves `Nodup`. -/
theorem nodup_erase {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → (l.erase a).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hl => by
      rw [List.nodup_cons] at hl
      dsimp only [List.erase]
      split
      · exact hl.2
      · rename_i hxa
        rw [List.nodup_cons]
        refine ⟨fun hmem => hl.1 ?_, nodup_erase hl.2⟩
        have hne : x ≠ a := fun heq => by rw [beq_iff_eq.mpr heq] at hxa; cases hxa
        exact (List.mem_erase_of_ne hne).mp hmem

/-- If `l.Nodup` and `a ∈ l`, then `a ∉ l.erase a`. -/
theorem not_mem_erase_self {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → a ∉ l.erase a
  | [], _ => by simp
  | x :: xs, hl => by
      rw [List.nodup_cons] at hl
      dsimp only [List.erase]
      split
      · rename_i hxa
        exact (beq_iff_eq.mp hxa) ▸ hl.1
      · rename_i hxa
        rw [List.mem_cons]
        have hne : a ≠ x := fun heq => by rw [beq_iff_eq.mpr heq.symm] at hxa; cases hxa
        intro hmem
        rcases hmem with rfl | hmem'
        · exact hne rfl
        · exact not_mem_erase_self hl.2 hmem'

/-- If `l₁` is `Nodup` and every element of `l₁` lies in `l₂`, then `l₁.length ≤ l₂.length`. -/
theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hl₁, hsub => by
      rw [List.nodup_cons] at hl₁
      have hx : x ∈ l₂ := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun heq => hl₁.1 (by rw [← heq]; exact hy))).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have ih := length_le_of_nodup_subset hl₁.2 hsub'
      have hlen := List.length_erase_of_mem hx
      have hpos : 0 < l₂.length := by
        cases l₂ with
        | nil => cases hx
        | cons _ _ => exact Nat.succ_pos _
      rw [List.length_cons]
      omega

/-- Any `Nodup` list admitting a fixed-point-free involution has even length. -/
theorem even_of_fixed_free_involution {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.Nodup →
      ∀ (f : α → α), (∀ x ∈ l, f x ∈ l ∧ f (f x) = x ∧ f x ≠ x) → l.length % 2 = 0
  | 0, [], _, _, _, _ => rfl
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ + 1, [], _, _, _, _ => rfl
  | n + 1, x :: xs, hlen, hnd, f, hf => by
      rw [List.nodup_cons] at hnd
      have hfx := hf x List.mem_cons_self
      have hfx_xs : f x ∈ xs := (List.mem_cons.mp hfx.1).resolve_left hfx.2.2
      have hlen_l' : (xs.erase (f x)).length + 1 = xs.length := by
        have h1 := List.length_erase_of_mem hfx_xs
        cases xs with | nil => cases hfx_xs | cons _ _ => simp only [List.length_cons] at h1 ⊢; omega
      have hf' : ∀ y ∈ xs.erase (f x), f y ∈ xs.erase (f x) ∧ f (f y) = y ∧ f y ≠ y := fun y hy => by
        have hy_xs : y ∈ xs := by
          by_cases hyfx : y = f x
          · exact absurd (hyfx ▸ hy) (not_mem_erase_self hnd.2)
          · exact (List.mem_erase_of_ne hyfx).mp hy
        have hfy := hf y (List.mem_cons_of_mem _ hy_xs)
        have hfy_ne_x : f y ≠ x := fun heq => not_mem_erase_self hnd.2 ((hfy.2.1 ▸ congrArg f heq : _).symm ▸ hy)
        have hfy_ne_fx : f y ≠ f x := fun heq => hnd.1 ((by rw [← hfy.2.1, heq, hfx.2.1] : y = x) ▸ hy_xs)
        exact ⟨(List.mem_erase_of_ne hfy_ne_fx).mpr ((List.mem_cons.mp hfy.1).resolve_left hfy_ne_x), hfy.2⟩
      have hl'_le : (xs.erase (f x)).length ≤ n := by rw [List.length_cons] at hlen; omega
      have ih := even_of_fixed_free_involution n (xs.erase (f x)) hl'_le (nodup_erase hnd.2) f hf'
      rw [List.length_cons]; omega

/-- A finite simple graph over an explicit duplicate-free vertex list `verts : List V`. -/
structure CGraph (V : Type) where
  verts : List V
  nodup : verts.Nodup
  adj : V → V → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- A finite simple graph on canonical vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

namespace FinGraph

/-- Converts a `FinGraph n` into a `CGraph (Fin n)`. -/
def toCGraph {n : Nat} (G : FinGraph n) : CGraph (Fin n) where
  verts := List.finRange n
  nodup := List.nodup_finRange n
  adj := G.adj
  symm := G.symm
  loopless := G.loopless

/-- Complement of a `FinGraph n`. -/
def compl {n : Nat} (G : FinGraph n) : FinGraph n where
  adj u v := if u == v then false else !(G.adj u v)
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have h1 : (u == v) = false := beq_false_of_ne huv
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm huv)
      simp only [h1, h2, G.symm u v]
  loopless u := by simp

/-- Disjoint union `G₁ ∨ G₂` of two `FinGraph`s. -/
def union {n₁ n₂ : Nat} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂) : FinGraph (n₁ + n₂) where
  adj u v :=
    if h1 : u.val < n₁ then
      if h2 : v.val < n₁ then G₁.adj ⟨u.val, h1⟩ ⟨v.val, h2⟩ else false
    else
      if h2 : v.val < n₁ then false
      else G₂.adj ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
  symm u v := by
    by_cases h1 : u.val < n₁ <;> by_cases h2 : v.val < n₁ <;>
      simp only [h1, h2, ↓reduceDIte]
    · exact G₁.symm _ _
    · exact G₂.symm _ _
  loopless u := by
    by_cases h1 : u.val < n₁ <;> simp only [h1, ↓reduceDIte]
    · exact G₁.loopless _
    · exact G₂.loopless _

/-- Complete join `G₁ ∧ G₂` of two `FinGraph`s. -/
def join {n₁ n₂ : Nat} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂) : FinGraph (n₁ + n₂) where
  adj u v :=
    if h1 : u.val < n₁ then
      if h2 : v.val < n₁ then G₁.adj ⟨u.val, h1⟩ ⟨v.val, h2⟩ else true
    else
      if h2 : v.val < n₁ then true
      else G₂.adj ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
  symm u v := by
    by_cases h1 : u.val < n₁ <;> by_cases h2 : v.val < n₁ <;>
      simp only [h1, h2, ↓reduceDIte]
    · exact G₁.symm _ _
    · exact G₂.symm _ _
  loopless u := by
    by_cases h1 : u.val < n₁ <;> simp only [h1, ↓reduceDIte]
    · exact G₁.loopless _
    · exact G₂.loopless _

end FinGraph

/-- Graph isomorphism between `FinGraph n₁` and `FinGraph n₂`. -/
structure FinGraphIso {n₁ n₂ : Nat} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂) where
  toFun : Fin n₁ → Fin n₂
  invFun : Fin n₂ → Fin n₁
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, G₂.adj (toFun u) (toFun v) = G₁.adj u v

namespace CGraph

/-- Empty `CGraph V`. -/
def empty (V : Type) : CGraph V where
  verts := []
  nodup := List.nodup_nil
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

/-- Induced subgraph `G[p]` on the vertices satisfying `p`. -/
def induce {V : Type} (G : CGraph V) (p : V → Bool) : CGraph V where
  verts := G.verts.filter p
  nodup := nodup_filter p G.nodup
  adj := G.adj
  symm := G.symm
  loopless := G.loopless

/-- Complement graph `Gᶜ` on the same vertex list `G.verts`. -/
def compl {V : Type} [DecidableEq V] (G : CGraph V) : CGraph V where
  verts := G.verts
  nodup := G.nodup
  adj u v := if u == v then false else !(G.adj u v)
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have h1 : (u == v) = false := beq_false_of_ne huv
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm huv)
      simp only [h1, h2, G.symm u v]
  loopless u := by simp

/-- `(G.compl).compl` agrees with `G` on `adj`. -/
theorem compl_compl_adj {V : Type} [DecidableEq V] (G : CGraph V) (u v : V) :
    G.compl.compl.adj u v = G.adj u v := by
  dsimp only [compl]
  by_cases huv : u = v
  · subst huv; simp [G.loopless]
  · have h1 : (u == v) = false := beq_false_of_ne huv
    simp [h1]

/-- Twice the number of edges (`2 * |E(G)|`), strictly decreasing when an edge is dropped. -/
def twoNumEdges {V : Type} (G : CGraph V) : Nat :=
  (G.verts.map (fun u => (G.verts.filter (fun v => G.adj u v)).length)).sum

/-- Compresses a `CGraph V` to a `FinGraph G.verts.length`. -/
def toFinGraph {V : Type} (G : CGraph V) : FinGraph G.verts.length where
  adj i j := G.adj (G.verts[i.val]) (G.verts[j.val])
  symm i j := G.symm _ _
  loopless i := G.loopless _

/-- Disjoint union of two `CGraph`s on `V₁ ⊕ V₂`. -/
def sumUnion {V₁ V₂ : Type} (G₁ : CGraph V₁) (G₂ : CGraph V₂) : CGraph (V₁ ⊕ V₂) where
  verts := G₁.verts.map Sum.inl ++ G₂.verts.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨nodup_map_of_inj (fun _ _ h => Sum.inl.inj h) G₁.nodup,
      nodup_map_of_inj (fun _ _ h => Sum.inr.inj h) G₂.nodup, fun a ha b hb => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact Sum.inl_ne_inr
  adj
    | .inl u, .inl v => G₁.adj u v
    | .inr u, .inr v => G₂.adj u v
    | _, _ => false
  symm u v := by cases u <;> cases v <;> simp [G₁.symm, G₂.symm]
  loopless u := by cases u <;> simp [G₁.loopless, G₂.loopless]

/-- Complete join of two `CGraph`s on `V₁ ⊕ V₂`. -/
def sumJoin {V₁ V₂ : Type} (G₁ : CGraph V₁) (G₂ : CGraph V₂) : CGraph (V₁ ⊕ V₂) where
  verts := G₁.verts.map Sum.inl ++ G₂.verts.map Sum.inr
  nodup := (sumUnion G₁ G₂).nodup
  adj
    | .inl u, .inl v => G₁.adj u v
    | .inr u, .inr v => G₂.adj u v
    | _, _ => true
  symm u v := by cases u <;> cases v <;> simp [G₁.symm, G₂.symm]
  loopless u := by cases u <;> simp [G₁.loopless, G₂.loopless]

/-- Walk in `CGraph V` whose vertices all belong to `G.verts`. -/
inductive Walk {V : Type} (G : CGraph V) : V → V → Type where
  | nil {u : V} (hu : u ∈ G.verts) : Walk G u u
  | cons {u v w : V} (hu : u ∈ G.verts) (hadj : G.adj u v = true) (rest : Walk G v w) :
      Walk G u w

namespace Walk

/-- Length (number of edges) of a `Walk`. -/
def length {V : Type} {G : CGraph V} : {u v : V} → Walk G u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.length + 1

/-- Start vertex of a `Walk` lies in `G.verts`. -/
theorem start_mem {V : Type} {G : CGraph V} : {u v : V} → Walk G u v → u ∈ G.verts
  | _, _, .nil hu => hu
  | _, _, .cons hu _ _ => hu

/-- End vertex of a `Walk` lies in `G.verts`. -/
theorem end_mem {V : Type} {G : CGraph V} : {u v : V} → Walk G u v → v ∈ G.verts
  | _, _, .nil hu => hu
  | _, _, .cons _ _ rest => rest.end_mem

/-- Concatenation of walks. -/
def append {V : Type} {G : CGraph V} : {u v w : V} → Walk G u v → Walk G v w → Walk G u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons hu hadj rest, q => .cons hu hadj (rest.append q)

/-- Length of concatenated walks. -/
theorem length_append {V : Type} {G : CGraph V} {u v w : V}
    (p : Walk G u v) (q : Walk G v w) : (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append, length]
  | cons _ _ _ ih => simp [append, length, ih]; omega

/-- Reversal of a walk. -/
def reverse {V : Type} {G : CGraph V} : {u v : V} → Walk G u v → Walk G v u
  | _, _, .nil hu => .nil hu
  | u, _, .cons hu hadj rest =>
      rest.reverse.append (.cons rest.start_mem (G.symm u _ ▸ hadj) (.nil hu))

/-- List of vertices visited by a walk (including start and end). -/
def vertices {V : Type} {G : CGraph V} : {u v : V} → Walk G u v → List V
  | u, _, .nil _ => [u]
  | u, _, .cons _ _ rest => u :: rest.vertices

/-- All vertices of a walk lie in `G.verts`. -/
theorem vertices_subset {V : Type} {G : CGraph V} :
    {u v : V} → (p : Walk G u v) → ∀ x ∈ p.vertices, x ∈ G.verts
  | _, _, .nil hu, _, hx => by simp [vertices] at hx; exact hx ▸ hu
  | _, _, .cons hu _ rest, x, hx => by
      simp only [vertices, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hu
      · exact rest.vertices_subset x hx'

/-- Length of `p.vertices` is `p.length + 1`. -/
theorem length_vertices {V : Type} {G : CGraph V} :
    {u v : V} → (p : Walk G u v) → p.vertices.length = p.length + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [vertices, length, rest.length_vertices]

/-- Splits a walk at an intermediate vertex appearing in `p.vertices`, preserving `Nodup`. -/
def dropUntil {V : Type} [DecidableEq V] {G : CGraph V} :
    {u v : V} → (p : Walk G u v) → (x : V) → x ∈ p.vertices → p.vertices.Nodup →
      Σ' (q : Walk G x v), q.vertices.Nodup ∧ q.length ≤ p.length
  | _, _, .nil hu, x, hx, _ => by
      simp only [vertices, List.mem_singleton] at hx
      subst hx
      exact ⟨.nil hu, nodup_singleton _, Nat.le_refl 0⟩
  | u, _, .cons hu hadj rest, x, hx, hnd => by
      by_cases hux : x = u
      · subst hux
        exact ⟨.cons hu hadj rest, hnd, Nat.le_refl _⟩
      · simp only [vertices, List.mem_cons] at hx
        have hx' : x ∈ rest.vertices := hx.elim (fun h => absurd h hux) id
        rw [vertices, List.nodup_cons] at hnd
        obtain ⟨q, hqnd, hqlen⟩ := dropUntil rest x hx' hnd.2
        exact ⟨q, hqnd, Nat.le_trans hqlen (Nat.le_succ _)⟩

/-- Extracts the prefix of a walk terminating at an intermediate vertex `x ∈ p.vertices`. -/
def prefixTo {V : Type} [DecidableEq V] {G : CGraph V} :
    {u v : V} → (p : Walk G u v) → (x : V) → x ∈ p.vertices →
      Σ' (q : Walk G u x), ∀ z ∈ q.vertices, z ∈ p.vertices
  | _, _, .nil hu, x, hx => by
      simp only [vertices, List.mem_singleton] at hx
      subst hx
      exact ⟨.nil hu, fun _ hz => hz⟩
  | u, _, .cons hu hadj rest, x, hx => by
      by_cases hux : u = x
      · subst hux
        exact ⟨.nil hu, fun z hz => by
          simp only [vertices, List.mem_singleton] at hz
          subst hz
          exact List.mem_cons_self⟩
      · simp only [vertices, List.mem_cons] at hx
        have hx' : x ∈ rest.vertices := hx.elim (fun h => absurd h.symm hux) id
        obtain ⟨q, hq⟩ := prefixTo rest x hx'
        exact ⟨.cons hu hadj q, fun z hz => by
          simp only [vertices, List.mem_cons] at hz ⊢
          exact hz.elim Or.inl (fun h => Or.inr (hq z h))⟩

/-- Shortens any walk to a duplicate-free walk with the same endpoints. -/
theorem toNodup {V : Type} [DecidableEq V] {G : CGraph V} :
    ∀ (n : Nat) {u v : V} (p : Walk G u v), p.length ≤ n →
      ∃ q : Walk G u v, q.vertices.Nodup ∧ q.length ≤ p.length
  | 0, _, _, p, hlen => by
      cases p with
      | nil hu => exact ⟨.nil hu, nodup_singleton _, Nat.le_refl 0⟩
      | cons _ _ _ => simp [length] at hlen
  | n + 1, u, _, p, hlen => by
      cases p with
      | nil hu => exact ⟨.nil hu, nodup_singleton _, Nat.le_refl 0⟩
      | cons hu hadj rest =>
          have hrest : rest.length ≤ n := by simp [length] at hlen; omega
          obtain ⟨q, hqnd, hqlen⟩ := toNodup n rest hrest
          by_cases huq : u ∈ q.vertices
          · obtain ⟨q', hq'nd, hq'len⟩ := dropUntil q u huq hqnd
            exact ⟨q', hq'nd, Nat.le_trans hq'len (Nat.le_trans hqlen (Nat.le_succ _))⟩
          · exact ⟨.cons hu hadj q, List.nodup_cons.mpr ⟨huq, hqnd⟩, Nat.succ_le_succ hqlen⟩

end Walk

/-- One BFS expansion step adding all `G`-neighbors of `cur` in `G.verts`. -/
def reachStep {V : Type} [DecidableEq V] (G : CGraph V) (cur : List V) : List V :=
  dedupList (cur ++ G.verts.filter (fun v => cur.any (G.adj · v)))

/-- Iterated BFS reachability over `k` steps. -/
def iterReach {V : Type} [DecidableEq V] (G : CGraph V) : Nat → List V → List V
  | 0, cur => cur
  | k + 1, cur => iterReach G k (reachStep G cur)

/-- All vertices reachable from `x` in `G` (empty if `x ∉ G.verts`). -/
def reachFrom {V : Type} [DecidableEq V] (G : CGraph V) (x : V) : List V :=
  if x ∈ G.verts then iterReach G G.verts.length [x] else []

/-- Every vertex in `reachStep G cur` is either in `cur` or has an edge from `cur`. -/
theorem mem_reachStep_iff {V : Type} [DecidableEq V] (G : CGraph V) (cur : List V) (v : V) :
    v ∈ reachStep G cur ↔ v ∈ cur ∨ (v ∈ G.verts ∧ ∃ u ∈ cur, G.adj u v = true) := by
  simp only [reachStep, mem_dedupList, List.mem_append, List.mem_filter, List.any_eq_true]

/-- Every vertex in `iterReach G k cur` has a `Walk` from `x` when every `u ∈ cur` does. -/
theorem walk_of_mem_iterReach {V : Type} [DecidableEq V] (G : CGraph V) (x : V) (hx : x ∈ G.verts) :
    ∀ (k : Nat) (cur : List V), (∀ u ∈ cur, Nonempty (Walk G x u)) →
      ∀ v ∈ iterReach G k cur, Nonempty (Walk G x v)
  | 0, cur, hcur, v, hv => hcur v hv
  | k + 1, cur, hcur, v, hv => by
      refine walk_of_mem_iterReach G x hx k (reachStep G cur) (fun u hu => ?_) v hv
      rw [mem_reachStep_iff] at hu
      rcases hu with hu | ⟨huV, w, hw, hadj⟩
      · exact hcur u hu
      · obtain ⟨pw⟩ := hcur w hw
        exact ⟨pw.append (.cons pw.end_mem hadj (.nil huV))⟩

/-- Every `Walk G u v` of length `≤ k` lands in `iterReach G k cur` when `u ∈ cur`. -/
theorem mem_iterReach_of_walk_le {V : Type} [DecidableEq V] (G : CGraph V) :
    ∀ (k : Nat) (cur : List V) {u v : V} (p : Walk G u v),
      u ∈ cur → p.length ≤ k → v ∈ iterReach G k cur
  | 0, cur, u, v, p, hu, hlen => by
      cases p with
      | nil _ => exact hu
      | cons _ _ _ => simp [Walk.length] at hlen
  | k + 1, cur, u, v, p, hu, hlen =>
      match p with
      | .nil _ => by
          refine mem_iterReach_of_walk_le G k (reachStep G cur) (.nil ‹_›) ?_ (Nat.zero_le _)
          exact (mem_reachStep_iff G cur u).mpr (Or.inl hu)
      | @Walk.cons _ _ _ w _ _ hadj rest => by
          have hw : w ∈ reachStep G cur :=
            (mem_reachStep_iff G cur w).mpr (Or.inr ⟨rest.start_mem, u, hu, hadj⟩)
          have hlen' : rest.length ≤ k := by simp [Walk.length] at hlen; omega
          exact mem_iterReach_of_walk_le G k (reachStep G cur) rest hw hlen'

/-- `v ∈ reachFrom G x` iff `x ∈ G.verts` and `G` has a walk from `x` to `v`. -/
theorem mem_reachFrom_iff_walk {V : Type} [DecidableEq V] (G : CGraph V) (x v : V) :
    v ∈ reachFrom G x ↔ x ∈ G.verts ∧ Nonempty (Walk G x v) := by
  dsimp only [reachFrom]
  split
  · rename_i hx
    refine ⟨fun hv => ⟨hx, walk_of_mem_iterReach G x hx G.verts.length [x] ?_ v hv⟩, fun ⟨_, ⟨p⟩⟩ => ?_⟩
    · intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      exact ⟨.nil hx⟩
    · obtain ⟨q, hqnd, _⟩ := Walk.toNodup p.length p (Nat.le_refl _)
      have hlen_v := length_le_of_nodup_subset hqnd q.vertices_subset
      have hqlen : q.length ≤ G.verts.length := by
        have := q.length_vertices
        omega
      exact mem_iterReach_of_walk_le G G.verts.length [x] q List.mem_cons_self hqlen
  · rename_i hx
    exact Iff.intro (fun hv => by cases hv) (fun ⟨hx', _⟩ => absurd hx' hx)

/-- `reachFrom G x` is closed under edges of `G`. -/
theorem reachFrom_closed {V : Type} [DecidableEq V] (G : CGraph V) {x u v : V}
    (hu : u ∈ reachFrom G x) (hv : v ∈ G.verts) (hadj : G.adj u v = true) :
    v ∈ reachFrom G x := by
  obtain ⟨hx, ⟨p⟩⟩ := (mem_reachFrom_iff_walk G x u).mp hu
  exact (mem_reachFrom_iff_walk G x v).mpr ⟨hx, ⟨p.append (.cons p.end_mem hadj (.nil hv))⟩⟩

/-- Reflexivity of `reachFrom`: `x ∈ G.verts → x ∈ reachFrom G x`. -/
theorem self_mem_reachFrom {V : Type} [DecidableEq V] (G : CGraph V) {x : V} (hx : x ∈ G.verts) :
    x ∈ reachFrom G x :=
  (mem_reachFrom_iff_walk G x x).mpr ⟨hx, ⟨.nil hx⟩⟩

/-- Symmetry of `reachFrom`: `v ∈ reachFrom G x → x ∈ reachFrom G v`. -/
theorem reachFrom_symm {V : Type} [DecidableEq V] (G : CGraph V) {x v : V}
    (h : v ∈ reachFrom G x) : x ∈ reachFrom G v := by
  obtain ⟨_, ⟨p⟩⟩ := (mem_reachFrom_iff_walk G x v).mp h
  exact (mem_reachFrom_iff_walk G v x).mpr ⟨p.end_mem, ⟨p.reverse⟩⟩

/-- Connectedness of a `CGraph V`: non-empty and pairwise connected by walks. -/
def IsConnected {V : Type} (G : CGraph V) : Prop :=
  G.verts ≠ [] ∧ ∀ u ∈ G.verts, ∀ v ∈ G.verts, Nonempty (Walk G u v)

private theorem walk_cross_cut {V : Type} (G : CGraph V) (W : V → Bool) :
    ∀ {u v : V}, Walk G u v → W u = true → W v = false →
      ∃ a ∈ G.verts, ∃ b ∈ G.verts, W a = true ∧ W b = false ∧ G.adj a b = true
  | _, _, .nil _, hWu, hWv => absurd (hWu.symm.trans hWv) (by decide)
  | u, _, @Walk.cons _ _ _ b _ hu hadj rest, hWu, hWv => by
      cases hWb : W b with
      | true => exact walk_cross_cut G W rest hWb hWv
      | false => exact ⟨u, hu, b, rest.start_mem, hWu, hWb, hadj⟩

/-- Connectedness is equivalent to having no edge-free non-trivial bipartition. -/
theorem isConnected_iff_no_cut {V : Type} [DecidableEq V] (G : CGraph V) :
    IsConnected G ↔
      G.verts ≠ [] ∧
      ∀ W : V → Bool, (∃ u ∈ G.verts, W u = true) → (∃ v ∈ G.verts, W v = false) →
        ∃ u ∈ G.verts, ∃ v ∈ G.verts, W u = true ∧ W v = false ∧ G.adj u v = true := by
  constructor
  · rintro ⟨hne, hconn⟩
    refine ⟨hne, fun W ⟨u, hu, hWu⟩ ⟨v, hv, hWv⟩ => ?_⟩
    obtain ⟨p⟩ := hconn u hu v hv
    exact walk_cross_cut G W p hWu hWv
  · rintro ⟨hne, hnocut⟩
    refine ⟨hne, fun u hu v hv => ?_⟩
    let W : V → Bool := fun z => decide (z ∈ reachFrom G u)
    by_cases hvW : W v = true
    · exact ((mem_reachFrom_iff_walk G u v).mp (of_decide_eq_true hvW)).2
    · have hvf : W v = false := Bool.eq_false_iff.mpr hvW
      have huW : W u = true := decide_eq_true (self_mem_reachFrom G hu)
      obtain ⟨a, _, b, hb, haW, hbW, hadj⟩ := hnocut W ⟨u, hu, huW⟩ ⟨v, hv, hvf⟩
      have hbr : b ∈ reachFrom G u := reachFrom_closed G (of_decide_eq_true haW) hb hadj
      exact absurd ((decide_eq_true hbr : W b = true).symm.trans hbW) (by decide)

private def componentsAux {V : Type} [DecidableEq V] (G : CGraph V) :
    (fuel : Nat) → List V → List (CGraph V)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, x :: xs =>
      let r := reachFrom G x
      let comp := G.induce (fun v => decide (v ∈ r))
      let rest := xs.filter (fun v => !(decide (v ∈ r)))
      comp :: componentsAux G fuel rest

/-- Connected components of `G : CGraph V`. -/
def components {V : Type} [DecidableEq V] (G : CGraph V) : List (CGraph V) :=
  componentsAux G G.verts.length G.verts

private def liftWalk_induce {V : Type} (G : CGraph V) (p : V → Bool) :
    ∀ {a b : V} (w : Walk G a b), (∀ z ∈ w.vertices, z ∈ (G.induce p).verts) → Walk (G.induce p) a b
  | _, _, .nil _, hz => .nil (hz _ (by simp [Walk.vertices]))
  | _, _, .cons _ hadj rest, hz =>
      .cons (hz _ (by simp [Walk.vertices])) hadj
        (liftWalk_induce G p rest (fun z hz' => hz z (by simp [Walk.vertices, hz'])))

private theorem componentsAux_spec {V : Type} [DecidableEq V] (G : CGraph V) :
    ∀ (fuel : Nat) (rem : List V),
      rem.length ≤ fuel → rem.Nodup →
      (∀ x ∈ rem, ∀ y ∈ G.verts, y ∈ reachFrom G x → y ∈ rem) →
      (∀ x ∈ rem, x ∈ G.verts) →
      (∀ K ∈ componentsAux G fuel rem,
        IsConnected K ∧
        (∀ v ∈ K.verts, v ∈ G.verts) ∧
        (∀ u ∈ K.verts, ∀ v ∈ G.verts, G.adj u v = true → v ∈ K.verts) ∧
        (∀ u v, K.adj u v = G.adj u v)) ∧
      (∀ x ∈ rem, ∃ K ∈ componentsAux G fuel rem, x ∈ K.verts) ∧
      (∀ K ∈ componentsAux G fuel rem, ∀ x ∈ K.verts, x ∈ rem) ∧
      (∀ K₁ K₂, K₁ ∈ componentsAux G fuel rem → K₂ ∈ componentsAux G fuel rem →
        K₁.verts = K₂.verts ∨ ∀ v, v ∈ K₁.verts → v ∉ K₂.verts)
  | 0, [], _, _, _, _ => by simp [componentsAux]
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ + 1, [], _, _, _, _ => by simp [componentsAux]
  | fuel + 1, x :: xs, hlen, hnd, hclosed, hsub => by
      dsimp only [componentsAux]
      let r := reachFrom G x
      let comp := G.induce (fun v => decide (v ∈ r))
      let rest := xs.filter (fun v => !(decide (v ∈ r)))
      have hxG : x ∈ G.verts := hsub x List.mem_cons_self
      have hrx : x ∈ r := self_mem_reachFrom G hxG
      have hcomp_mem : ∀ v, v ∈ comp.verts ↔ v ∈ G.verts ∧ v ∈ r := fun v => by
        simp [comp, CGraph.induce]
      have hcomp_closed : ∀ u ∈ comp.verts, ∀ v ∈ G.verts, G.adj u v = true → v ∈ comp.verts :=
        fun u hu v hv hadj => (hcomp_mem v).mpr ⟨hv, reachFrom_closed G ((hcomp_mem u).mp hu).2 hv hadj⟩
      have hcomp_conn : IsConnected comp := by
        refine ⟨?_, fun u hu v hv => ?_⟩
        · intro hnil
          have hxcomp : x ∈ comp.verts := (hcomp_mem x).mpr ⟨hxG, hrx⟩
          rw [hnil] at hxcomp; cases hxcomp
        · obtain ⟨_, ⟨pu⟩⟩ := (mem_reachFrom_iff_walk G x u).mp ((hcomp_mem u).mp hu).2
          obtain ⟨_, ⟨pv⟩⟩ := (mem_reachFrom_iff_walk G x v).mp ((hcomp_mem v).mp hv).2
          have hpu_r : ∀ z ∈ pu.vertices, z ∈ comp.verts := fun z hz => by
            obtain ⟨qz, _⟩ := Walk.prefixTo pu z hz
            exact (hcomp_mem z).mpr ⟨pu.vertices_subset z hz,
              (mem_reachFrom_iff_walk G x z).mpr ⟨hxG, ⟨qz⟩⟩⟩
          have hpv_r : ∀ z ∈ pv.vertices, z ∈ comp.verts := fun z hz => by
            obtain ⟨qz, _⟩ := Walk.prefixTo pv z hz
            exact (hcomp_mem z).mpr ⟨pv.vertices_subset z hz,
              (mem_reachFrom_iff_walk G x z).mpr ⟨hxG, ⟨qz⟩⟩⟩
          exact ⟨(liftWalk_induce G _ pu hpu_r).reverse.append (liftWalk_induce G _ pv hpv_r)⟩
      have hrest_len : rest.length ≤ fuel := by
        have hflt := List.length_filter_le (fun v => !(decide (v ∈ r))) xs
        dsimp only [rest]
        simp only [List.length_cons] at hlen
        omega
      rw [List.nodup_cons] at hnd
      have hrest_nd : rest.Nodup := nodup_filter _ hnd.2
      have hrest_sub : ∀ y ∈ rest, y ∈ G.verts := fun y hy => hsub y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1)
      have hrest_closed : ∀ y ∈ rest, ∀ z ∈ G.verts, z ∈ reachFrom G y → z ∈ rest := fun y hy z hzG hzy => by
        have hy_flt := List.mem_filter.mp hy
        have hy_nr : y ∉ r := by simpa using hy_flt.2
        have hz_nr : z ∉ r := fun hzr => by
          obtain ⟨_, ⟨pyz⟩⟩ := (mem_reachFrom_iff_walk G y z).mp hzy
          obtain ⟨_, ⟨pxz⟩⟩ := (mem_reachFrom_iff_walk G x z).mp hzr
          exact hy_nr ((mem_reachFrom_iff_walk G x y).mpr ⟨hxG, ⟨pxz.append pyz.reverse⟩⟩)
        rcases List.mem_cons.mp (hclosed y (List.mem_cons_of_mem _ hy_flt.1) z hzG hzy) with hzx | hz_xs
        · exact absurd hzx (fun heq => hz_nr (heq ▸ hrx))
        · exact List.mem_filter.mpr ⟨hz_xs, by simpa using hz_nr⟩
      obtain ⟨ih1, ih2, ih3, ih4⟩ := componentsAux_spec G fuel rest hrest_len hrest_nd hrest_closed hrest_sub
      refine ⟨fun K hK => ?_, fun y hy => ?_, fun K hK y hy => ?_, fun K₁ K₂ hK₁ hK₂ => ?_⟩
      · rcases List.mem_cons.mp hK with rfl | hK'
        · exact ⟨hcomp_conn, fun v hv => ((hcomp_mem v).mp hv).1, hcomp_closed, fun _ _ => rfl⟩
        · exact ih1 K hK'
      · by_cases hyr : y ∈ r
        · exact ⟨comp, List.mem_cons_self, (hcomp_mem y).mpr ⟨hsub y hy, hyr⟩⟩
        · have hy_xs := (List.mem_cons.mp hy).elim (fun h => absurd h (fun heq => hyr (heq ▸ hrx))) id
          obtain ⟨K, hK, hyK⟩ := ih2 y (List.mem_filter.mpr ⟨hy_xs, by simpa using hyr⟩)
          exact ⟨K, List.mem_cons_of_mem _ hK, hyK⟩
      · rcases List.mem_cons.mp hK with rfl | hK'
        · exact hclosed x List.mem_cons_self y ((hcomp_mem y).mp hy).1 ((hcomp_mem y).mp hy).2
        · exact List.mem_cons_of_mem _ (List.mem_filter.mp (ih3 K hK' y hy)).1
      · rcases List.mem_cons.mp hK₁ with rfl | hK₁' <;> rcases List.mem_cons.mp hK₂ with rfl | hK₂'
        · exact Or.inl rfl
        · exact Or.inr fun v hv₁ hv₂ =>
            absurd ((hcomp_mem v).mp hv₁).2 (by simpa using (List.mem_filter.mp (ih3 K₂ hK₂' v hv₂)).2)
        · exact Or.inr fun v hv₁ hv₂ =>
            absurd ((hcomp_mem v).mp hv₂).2 (by simpa using (List.mem_filter.mp (ih3 K₁ hK₁' v hv₁)).2)
        · exact ih4 K₁ K₂ hK₁' hK₂'

/-- Every connected component of `G` is connected, closed under edges, and partitions `G.verts`. -/
theorem components_spec {V : Type} [DecidableEq V] (G : CGraph V) :
    (∀ K ∈ G.components,
      IsConnected K ∧
      (∀ v ∈ K.verts, v ∈ G.verts) ∧
      (∀ u ∈ K.verts, ∀ v ∈ G.verts, G.adj u v = true → v ∈ K.verts) ∧
      (∀ u v, K.adj u v = G.adj u v)) ∧
    (∀ x ∈ G.verts, ∃ K ∈ G.components, x ∈ K.verts) ∧
    (∀ K₁ K₂, K₁ ∈ G.components → K₂ ∈ G.components →
      K₁.verts = K₂.verts ∨ ∀ v, v ∈ K₁.verts → v ∉ K₂.verts) := by
  have h := componentsAux_spec G G.verts.length G.verts (Nat.le_refl _) G.nodup
    (fun _ _ y hy _ => hy) (fun _ hx => hx)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end CGraph

/-! ## Section 2: `P₄`-Free Graphs, `Cotree`, and Inline Seinsche Theorem -/

/-- Four pairwise distinct vertices `(v, w, x, y)` induce a `P₄` (`v - w - x - y`) in `G`. -/
def InducesP4 {V : Type} (G : CGraph V) (v w x y : V) : Prop :=
  v ∈ G.verts ∧ w ∈ G.verts ∧ x ∈ G.verts ∧ y ∈ G.verts ∧
  v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
  G.adj v w = true ∧ G.adj w x = true ∧ G.adj x y = true ∧
  G.adj v x = false ∧ G.adj v y = false ∧ G.adj w y = false

/-- A graph is `P₄`-free if no four vertices induce a `P₄`. -/
def IsP4Free {V : Type} (G : CGraph V) : Prop :=
  ∀ v w x y, ¬ InducesP4 G v w x y

private def inducesP4Bool {V : Type} [DecidableEq V] (G : CGraph V) (v w x y : V) : Bool :=
  decide (v ∈ G.verts) && decide (w ∈ G.verts) && decide (x ∈ G.verts) && decide (y ∈ G.verts) &&
  (v != w) && (v != x) && (v != y) && (w != x) && (w != y) && (x != y) &&
  G.adj v w && G.adj w x && G.adj x y && !G.adj v x && !G.adj v y && !G.adj w y

private theorem inducesP4Bool_iff {V : Type} [DecidableEq V] (G : CGraph V) (v w x y : V) :
    inducesP4Bool G v w x y = true ↔ InducesP4 G v w x y := by
  simp only [inducesP4Bool, InducesP4, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    decide_eq_true_eq, and_assoc]

/-- Computable Boolean check for `IsP4Free`. -/
def isP4FreeBool {V : Type} [DecidableEq V] (G : CGraph V) : Bool :=
  G.verts.all fun v =>
    G.verts.all fun w =>
      G.verts.all fun x =>
        G.verts.all fun y =>
          !(inducesP4Bool G v w x y)

/-- `isP4FreeBool G = true` iff `IsP4Free G`. -/
theorem isP4FreeBool_iff {V : Type} [DecidableEq V] (G : CGraph V) :
    isP4FreeBool G = true ↔ IsP4Free G := by
  simp only [isP4FreeBool, IsP4Free, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h v w x y h4
    rcases h4 with ⟨hv, hw, hx, hy, rest⟩
    have hb := (inducesP4Bool_iff G v w x y).mpr ⟨hv, hw, hx, hy, rest⟩
    have hf := h v hv w hw x hx y hy
    exact absurd (hf.symm.trans hb) (by decide)
  · intro h v _ w _ x _ y _
    cases hb : inducesP4Bool G v w x y with
    | false => rfl
    | true => exact absurd ((inducesP4Bool_iff G v w x y).mp hb) (h v w x y)

/-- Constructive `Decidable` instance for `IsP4Free G`. -/
instance {V : Type} [DecidableEq V] (G : CGraph V) : Decidable (IsP4Free G) :=
  decidable_of_iff (isP4FreeBool G = true) (isP4FreeBool_iff G)

/-- A `CGraph` is a cograph iff its vertex set is non-empty and `P₄`-free. -/
def IsCograph {V : Type} (G : CGraph V) : Prop :=
  G.verts ≠ [] ∧ IsP4Free G

/-- Any induced subgraph of a `P₄`-free graph is `P₄`-free. -/
theorem isP4Free_induce {V : Type} (G : CGraph V) (p : V → Bool) (h : IsP4Free G) :
    IsP4Free (G.induce p) := by
  intro v w x y h4
  rcases h4 with ⟨hv, hw, hx, hy, rest⟩
  simp only [CGraph.induce, List.mem_filter] at hv hw hx hy
  exact h v w x y ⟨hv.1, hw.1, hx.1, hy.1, rest⟩

/-- `InducesP4` is preserved under complement via vertex permutation `(x, v, y, w)`. -/
theorem inducesP4_compl {V : Type} [DecidableEq V] {G : CGraph V} {v w x y : V}
    (h4 : InducesP4 G v w x y) : InducesP4 G.compl x v y w := by
  rcases h4 with ⟨hv, hw, hx, hy, hvw, hvx, hvy, hwx, hwy, hxy,
    evw, ewx, exy, nvx, nvy, nwy⟩
  have c_t : ∀ a b : V, a ≠ b → G.adj a b = false → G.compl.adj a b = true := by
    intro a b hab hadj
    dsimp only [CGraph.compl]
    have hne : (a == b) = false := beq_false_of_ne hab
    simp [hne, hadj]
  have c_f : ∀ a b : V, a ≠ b → G.adj a b = true → G.compl.adj a b = false := by
    intro a b hab hadj
    dsimp only [CGraph.compl]
    have hne : (a == b) = false := beq_false_of_ne hab
    simp [hne, hadj]
  refine ⟨hx, hv, hy, hw, hvx.symm, hxy, hwx.symm, hvy, hvw, hwy.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact c_t x v hvx.symm (G.symm v x ▸ nvx)
  · exact c_t v y hvy nvy
  · exact c_t y w hwy.symm (G.symm w y ▸ nwy)
  · exact c_f x y hxy exy
  · exact c_f x w hwx.symm (G.symm w x ▸ ewx)
  · exact c_f v w hvw evw

/-- A graph `G` is `P₄`-free iff its complement `G.compl` is `P₄`-free. -/
theorem isP4Free_compl_iff {V : Type} [DecidableEq V] (G : CGraph V) :
    IsP4Free G.compl ↔ IsP4Free G := by
  constructor
  · intro hc v w x y h4
    exact hc x v y w (inducesP4_compl h4)
  · intro hg v w x y h4
    have h4' := inducesP4_compl h4
    rcases h4' with ⟨hx, hv, hy, hw, hxv, hxy, hxw, hvy, hvw, hyw,
      e1, e2, e3, n1, n2, n3⟩
    rw [G.compl_compl_adj] at e1 e2 e3 n1 n2 n3
    exact hg x v y w ⟨hx, hv, hy, hw, hxv, hxy, hxw, hvy, hvw, hyw, e1, e2, e3, n1, n2, n3⟩

/-- If `W` gives a union or join split of `G` and both sides are `P₄`-free, then `G` is `P₄`-free. -/
theorem isP4Free_of_split {V : Type} (G : CGraph V) (W : V → Bool)
    (hsplit : (∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = false) ∨
              (∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = true))
    (h1 : IsP4Free (G.induce W))
    (h2 : IsP4Free (G.induce (fun v => !(W v)))) : IsP4Free G := by
  intro v w x y ⟨hv, hw, hx, hy, hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
  have in1 : ∀ z, z ∈ G.verts → W z = true → z ∈ (G.induce W).verts := fun z hz ht =>
    List.mem_filter.mpr ⟨hz, ht⟩
  have in2 : ∀ z, z ∈ G.verts → W z = false → z ∈ (G.induce (fun u => !(W u))).verts :=
    fun z hz hf => List.mem_filter.mpr ⟨hz, by simp [hf]⟩
  rcases hsplit with hunion | hjoin
  · by_cases h12 : W v = W w
    · by_cases h23 : W w = W x
      · by_cases h34 : W x = W y
        · cases hWv : W v
          · exact h2 v w x y ⟨in2 v hv hWv, in2 w hw (h12.symm.trans hWv),
              in2 x hx (h23.symm.trans (h12.symm.trans hWv)),
              in2 y hy (h34.symm.trans (h23.symm.trans (h12.symm.trans hWv))),
              hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
          · exact h1 v w x y ⟨in1 v hv hWv, in1 w hw (h12.symm.trans hWv),
              in1 x hx (h23.symm.trans (h12.symm.trans hWv)),
              in1 y hy (h34.symm.trans (h23.symm.trans (h12.symm.trans hWv))),
              hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
        · exact absurd ((hunion x hx y hy h34).symm.trans exy) (by decide)
      · exact absurd ((hunion w hw x hx h23).symm.trans ewx) (by decide)
    · exact absurd ((hunion v hv w hw h12).symm.trans evw) (by decide)
  · by_cases h13 : W v = W x
    · by_cases h14 : W v = W y
      · by_cases h24 : W w = W y
        · cases hWv : W v
          · exact h2 v w x y ⟨in2 v hv hWv, in2 w hw (h24.trans (h14.symm.trans hWv)),
              in2 x hx (h13.symm.trans hWv), in2 y hy (h14.symm.trans hWv),
              hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
          · exact h1 v w x y ⟨in1 v hv hWv, in1 w hw (h24.trans (h14.symm.trans hWv)),
              in1 x hx (h13.symm.trans hWv), in1 y hy (h14.symm.trans hWv),
              hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
        · exact absurd ((hjoin w hw y hy h24).symm.trans nwy) (by decide)
      · exact absurd ((hjoin v hv y hy h14).symm.trans nvy) (by decide)
    · exact absurd ((hjoin v hv x hx h13).symm.trans nvx) (by decide)

private theorem walk_adj_transition {V : Type} (G : CGraph V) (x : V) :
    ∀ {a b : V}, CGraph.Walk G a b → G.adj x a = true → G.adj x b = false →
      ∃ a' ∈ G.verts, ∃ u' ∈ G.verts,
        G.adj x a' = true ∧ G.adj x u' = false ∧ G.adj u' a' = true
  | _, _, .nil _, ha, hb => absurd (ha.symm.trans hb) (by decide)
  | a, _, @CGraph.Walk.cons _ _ _ c _ ha hadj rest, hxa, hxb => by
      cases hxc : G.adj x c with
      | true => exact walk_adj_transition G x rest hxc hxb
      | false => exact ⟨a, ha, c, rest.start_mem, hxa, hxc, G.symm a c ▸ hadj⟩

private def liftWalk_const {V : Type} {G₁ G₂ : CGraph V}
    (hv : ∀ v ∈ G₁.verts, v ∈ G₂.verts) (hadj : ∀ u v, G₁.adj u v = G₂.adj u v) :
    ∀ {a b : V}, CGraph.Walk G₁ a b → CGraph.Walk G₂ a b
  | _, _, .nil ha => .nil (hv _ ha)
  | u, _, @CGraph.Walk.cons _ _ _ b _ ha h rest =>
      .cons (hv _ ha) (hadj u b ▸ h) (liftWalk_const hv hadj rest)

private theorem exists_of_all_false {α : Type} :
    ∀ {l : List α} {p : α → Bool}, l.all p = false → ∃ x ∈ l, p x = false
  | [], _, h => by simp at h
  | a :: as, p, h => by
      cases ha : p a
      · exact ⟨a, List.mem_cons_self, ha⟩
      · simp only [List.all_cons, ha, Bool.true_and] at h
        obtain ⟨x, hx, hpx⟩ := exists_of_all_false h
        exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

private theorem seinsche_of_induce_disconn {V : Type} [DecidableEq V] (G : CGraph V)
    (hp4 : IsP4Free G) (x : V) (hx : x ∈ G.verts)
    (hdis : ¬ CGraph.IsConnected (G.induce (fun v => v != x)))
    (hne' : (G.induce (fun v => v != x)).verts ≠ []) :
    ∃ W : V → Bool,
      (∃ u ∈ G.verts, W u = true) ∧ (∃ v ∈ G.verts, W v = false) ∧
      ((∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = false) ∨
       (∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = true)) := by
  let G' := G.induce (fun v => v != x)
  have hG'_mem : ∀ v, v ∈ G'.verts ↔ v ∈ G.verts ∧ v ≠ x := fun v => by
    simp [G', CGraph.induce, bne_iff_ne]
  have hspec := CGraph.components_spec G'
  cases hno : G'.components.any (fun K => K.verts.all (fun v => !(G.adj x v))) with
  | true =>
      obtain ⟨K, hK, hKall⟩ := List.any_eq_true.mp hno
      have hKno : ∀ v ∈ K.verts, G.adj x v = false := fun v hv => by
        simpa using List.all_eq_true.mp hKall v hv
      have hKspec := hspec.1 K hK
      let W : V → Bool := fun v => decide (v ∈ K.verts)
      have hK_sub_G : ∀ v ∈ K.verts, v ∈ G.verts ∧ v ≠ x := fun v hv =>
        (hG'_mem v).mp (hKspec.2.1 v hv)
      have hK_wit : ∃ u ∈ G.verts, W u = true := by
        cases hKv : K.verts with
        | nil => exact absurd hKv hKspec.1.1
        | cons u _ =>
            have huK : u ∈ K.verts := hKv ▸ List.mem_cons_self
            exact ⟨u, (hK_sub_G u huK).1, decide_eq_true huK⟩
      have hx_not_K : x ∉ K.verts := fun hxK => (hK_sub_G x hxK).2 rfl
      refine ⟨W, hK_wit, ⟨x, hx, decide_eq_false hx_not_K⟩, Or.inl ?_⟩
      intro u hu v hv huv
      have half : ∀ a b, a ∈ G.verts → b ∈ G.verts → W a = true → W b = false → G.adj a b = false := by
        intro a b _ hb haW hbW
        have haK : a ∈ K.verts := of_decide_eq_true haW
        have hb_not : b ∉ K.verts := of_decide_eq_false hbW
        by_cases hbx : b = x
        · rw [hbx]; exact (G.symm a x).trans (hKno a haK)
        · cases hadj : G.adj a b with
          | false => rfl
          | true => exact absurd (hKspec.2.2.1 a haK b ((hG'_mem b).mpr ⟨hb, hbx⟩) hadj) hb_not
      cases huW : W u <;> cases hvW : W v
      · exact absurd (huW.trans hvW.symm) huv
      · rw [G.symm]; exact half v u hv hu hvW huW
      · exact half u v hu hv huW hvW
      · exact absurd (huW.trans hvW.symm) huv
  | false =>
      have hall_comp : ∀ K ∈ G'.components, ∃ b ∈ K.verts, G.adj x b = true := by
        intro K hK
        have hfalse : K.verts.all (fun v => !(G.adj x v)) = false := by
          cases hall : K.verts.all (fun v => !(G.adj x v)) with
          | false => rfl
          | true =>
              exact absurd (hno.symm.trans (List.any_eq_true.mpr ⟨K, hK, hall⟩)) (by decide)
        obtain ⟨b, hb, hnb⟩ := exists_of_all_false hfalse
        exact ⟨b, hb, by cases ha : G.adj x b <;> simp [ha] at hnb ⊢⟩
      cases hall_adj : G'.verts.all (fun v => G.adj x v) with
      | true =>
          have hall_t := List.all_eq_true.mp hall_adj
          let W : V → Bool := fun v => decide (v = x)
          cases hG'v : G'.verts with
          | nil => exact absurd hG'v hne'
          | cons y _ =>
              have hyG := (hG'_mem y).mp (hG'v ▸ List.mem_cons_self)
              refine ⟨W, ⟨x, hx, decide_eq_true rfl⟩, ⟨y, hyG.1, decide_eq_false hyG.2⟩, Or.inr ?_⟩
              intro u hu v hv huv
              by_cases hux : u = x
              · have hvx : v ≠ x := fun heq => huv (by simp [W, hux, heq])
                rw [hux]; exact hall_t v ((hG'_mem v).mpr ⟨hv, hvx⟩)
              · have hvx : v = x := by
                  by_cases h : v = x
                  · exact h
                  · exact absurd (by simp [W, hux, h]) huv
                rw [hvx]; exact (G.symm u x).trans (hall_t u ((hG'_mem u).mpr ⟨hu, hux⟩))
      | false =>
          obtain ⟨v₀, hv₀G', hxv₀⟩ := exists_of_all_false hall_adj
          obtain ⟨Kr, hKr, hv₀Kr⟩ := hspec.2.1 v₀ hv₀G'
          obtain ⟨a, haKr, hxa⟩ := hall_comp Kr hKr
          have hKr_spec := hspec.1 Kr hKr
          have hKr_adj : ∀ s t, Kr.adj s t = G.adj s t := hKr_spec.2.2.2
          obtain ⟨p⟩ := hKr_spec.1.2 a haKr v₀ hv₀Kr
          obtain ⟨a', ha'Kr, u', hu'Kr, hxa', hxu', hu'a'⟩ :=
            walk_adj_transition Kr x p ((hKr_adj x a).trans hxa) ((hKr_adj x v₀).trans hxv₀)
          rw [hKr_adj] at hxa' hxu' hu'a'
          have ex_outside : ∃ y₀ ∈ G'.verts, y₀ ∉ Kr.verts := by
            cases hall_in : G'.verts.all (fun y => decide (y ∈ Kr.verts)) with
            | false =>
                obtain ⟨y₀, hy₀, hny₀⟩ := exists_of_all_false hall_in
                exact ⟨y₀, hy₀, by simpa using hny₀⟩
            | true =>
                exfalso; apply hdis
                refine ⟨hne', fun u hu v hv => ?_⟩
                have huKr := of_decide_eq_true (List.all_eq_true.mp hall_in u hu)
                have hvKr := of_decide_eq_true (List.all_eq_true.mp hall_in v hv)
                obtain ⟨q⟩ := hKr_spec.1.2 u huKr v hvKr
                exact ⟨liftWalk_const hKr_spec.2.1 (fun s t => hKr_adj s t) q⟩
          obtain ⟨y₀, hy₀G', hy₀_not_Kr⟩ := ex_outside
          obtain ⟨Ks, hKs, hy₀Ks⟩ := hspec.2.1 y₀ hy₀G'
          have hdisj : ∀ z, z ∈ Kr.verts → z ∉ Ks.verts := by
            rcases hspec.2.2 Kr Ks hKr hKs with heq | hdj
            · exact absurd (heq ▸ hy₀Ks) hy₀_not_Kr
            · exact hdj
          obtain ⟨b, hbKs, hxb⟩ := hall_comp Ks hKs
          have hKs_spec := hspec.1 Ks hKs
          have ha'G := (hG'_mem a').mp (hKr_spec.2.1 a' ha'Kr)
          have hu'G := (hG'_mem u').mp (hKr_spec.2.1 u' hu'Kr)
          have hbG := (hG'_mem b).mp (hKs_spec.2.1 b hbKs)
          have hu'a'_ne : u' ≠ a' := fun heq => by rw [heq, G.loopless] at hu'a'; cases hu'a'
          have hu'b_nadj : G.adj u' b = false := by
            cases hadj : G.adj u' b with
            | false => rfl
            | true => exact absurd hbKs (hdisj b (hKr_spec.2.2.1 u' hu'Kr b (hKs_spec.2.1 b hbKs) hadj))
          have ha'b_nadj : G.adj a' b = false := by
            cases hadj : G.adj a' b with
            | false => rfl
            | true => exact absurd hbKs (hdisj b (hKr_spec.2.2.1 a' ha'Kr b (hKs_spec.2.1 b hbKs) hadj))
          exact absurd
            ⟨hu'G.1, ha'G.1, hx, hbG.1, hu'a'_ne, hu'G.2,
             fun heq => hdisj u' hu'Kr (heq ▸ hbKs), ha'G.2,
             fun heq => hdisj a' ha'Kr (heq ▸ hbKs), hbG.2.symm,
             hu'a', G.symm x a' ▸ hxa', hxb, G.symm x u' ▸ hxu', hu'b_nadj, ha'b_nadj⟩
            (hp4 u' a' x b)

private theorem filter_neq_self {V : Type} [DecidableEq V] (x : V) :
    ∀ (xs : List V), x ∉ xs → xs.filter (fun v => v != x) = xs
  | [], _ => rfl
  | z :: zs, hnx => by
      have hzx : z ≠ x := fun heq => hnx (heq ▸ List.mem_cons_self)
      rw [List.filter_cons, bne_iff_ne.mpr hzx]
      exact congrArg (z :: ·) (filter_neq_self x zs (fun h => hnx (List.mem_cons_of_mem _ h)))

/-- **Inline Seinsche (1974) / `[CLS81]` Theorem (`seinsche_split`):**
Every `P₄`-free graph on `≥ 2` vertices admits a non-trivial bipartition `W` that is either a
disjoint-union split or a complete-join split. -/
theorem seinsche_split {V : Type} [DecidableEq V] :
    ∀ (n : Nat) (G : CGraph V), G.verts.length ≤ n → IsP4Free G → 2 ≤ G.verts.length →
      ∃ W : V → Bool,
        (∃ u ∈ G.verts, W u = true) ∧ (∃ v ∈ G.verts, W v = false) ∧
        ((∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = false) ∨
         (∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = true))
  | 0, _, _, _, hge => by omega
  | 1, _, _, _, hge => by omega
  | 2, G, hlen, _, hge => by
      have hlen2 : G.verts.length = 2 := by omega
      cases hvs : G.verts with
      | nil => simp [hvs] at hlen2
      | cons x xs =>
          cases xs with
          | nil => simp [hvs] at hlen2
          | cons y ys =>
              cases ys with
              | cons _ _ => simp [hvs] at hlen2
              | nil =>
                  have hnd := G.nodup; rw [hvs, List.nodup_cons] at hnd
                  have hxy : x ≠ y := fun heq => hnd.1 (heq ▸ List.mem_cons_self)
                  let W : V → Bool := fun v => decide (v = x)
                  have hsame : ∀ b, G.adj x y = b → ∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = b := by
                    intro b hb u hu v hv huv
                    rw [hvs] at hu hv
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
                    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
                    · exact absurd rfl huv
                    · exact hb
                    · rw [G.symm]; exact hb
                    · exact absurd rfl huv
                  have hxV : x ∈ [x, y] := List.mem_cons_self
                  have hyV : y ∈ [x, y] := List.mem_cons_of_mem _ List.mem_cons_self
                  refine ⟨W, ⟨x, hvs ▸ hxV, decide_eq_true rfl⟩,
                    ⟨y, hvs ▸ hyV, decide_eq_false hxy.symm⟩, ?_⟩
                  cases hadj : G.adj x y with
                  | false => simpa [hvs] using Or.inl (hsame false hadj)
                  | true => simpa [hvs] using Or.inr (hsame true hadj)
  | n + 3, G, hlen, hp4, hge => by
      by_cases hle : G.verts.length ≤ n + 2
      · exact seinsche_split (n + 2) G hle hp4 hge
      · have hlen3 : G.verts.length = n + 3 := by omega
        cases hvs : G.verts with
        | nil => simp [hvs] at hlen3
        | cons x xs =>
            have hxs_len : xs.length = n + 2 := by simp [hvs] at hlen3; exact hlen3
            have hnd := G.nodup; rw [hvs, List.nodup_cons] at hnd
            let G' := G.induce (fun v => v != x)
            have hG'verts : G'.verts = xs := by
              dsimp only [G', CGraph.induce]
              rw [hvs, List.filter_cons, show (x != x) = false by simp]
              exact filter_neq_self x xs hnd.1
            have hG'len : G'.verts.length ≤ n + 2 := by rw [hG'verts, hxs_len]; exact Nat.le_refl _
            have hG'ge : 2 ≤ G'.verts.length := by rw [hG'verts, hxs_len]; omega
            have hG'ne : G'.verts ≠ [] := fun h0 => by simp [h0] at hG'ge
            obtain ⟨W', hW'1, hW'2, hW'split⟩ := seinsche_split (n + 2) G' hG'len (isP4Free_induce G _ hp4) hG'ge
            have hxG : x ∈ G.verts := hvs ▸ List.mem_cons_self
            rcases hW'split with hunion | hjoin
            · have hdis : ¬ CGraph.IsConnected G' := fun hconn => by
                obtain ⟨u, hu, v, hv, hWu, hWv, hadj⟩ := ((CGraph.isConnected_iff_no_cut G').mp hconn).2 W' hW'1 hW'2
                exact absurd ((hunion u hu v hv (by rw [hWu, hWv]; decide)).symm.trans hadj) (by decide)
              simpa [hvs] using seinsche_of_induce_disconn G hp4 x hxG hdis hG'ne
            · have hp4c : IsP4Free G.compl := (isP4Free_compl_iff G).mpr hp4
              have hdis_c : ¬ CGraph.IsConnected (G.compl.induce (fun v => v != x)) := fun hconn => by
                obtain ⟨u, hu, v, hv, hWu, hWv, hadj⟩ := ((CGraph.isConnected_iff_no_cut _).mp hconn).2 W' hW'1 hW'2
                have huv : u ≠ v := fun heq => by subst heq; rw [hWu] at hWv; cases hWv
                have hadj_c : G.compl.adj u v = true := hadj
                dsimp only [CGraph.compl] at hadj_c
                rw [beq_false_of_ne huv] at hadj_c
                have htrue : G.adj u v = true := hjoin u hu v hv (by rw [hWu, hWv]; decide)
                rw [htrue] at hadj_c; cases hadj_c
              obtain ⟨W, hW1, hW2, hWsplit⟩ := seinsche_of_induce_disconn G.compl hp4c x hxG hdis_c hG'ne
              have flip_compl : ∀ b (hc : ∀ u ∈ G.compl.verts, ∀ v ∈ G.compl.verts,
                  W u ≠ W v → G.compl.adj u v = b),
                  ∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = !b := fun b hc u hu v hv huv => by
                have hc' := hc u hu v hv huv; dsimp only [CGraph.compl] at hc'
                rw [beq_false_of_ne (fun heq => huv (congrArg W heq))] at hc'
                cases b <;> simp at hc' ⊢ <;> exact hc'
              have hres : ∃ W : V → Bool, (∃ u ∈ G.verts, W u = true) ∧ (∃ v ∈ G.verts, W v = false) ∧
                  ((∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = false) ∨
                   (∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = true)) :=
                ⟨W, hW1, hW2, hWsplit.elim
                  (fun hcU => Or.inr (flip_compl false hcU)) (fun hcJ => Or.inl (flip_compl true hcJ))⟩
              simpa [hvs] using hres

/-- Binary expression tree (`Cotree`) representing cographs built from singletons, `∨`, and `∧`. -/
inductive Cotree where
  | leaf
  | union (l r : Cotree)
  | join (l r : Cotree)
  deriving DecidableEq, Repr

namespace Cotree

/-- Number of vertices (`≥ 1`) of the graph denoted by a `Cotree`. -/
def size : Cotree → Nat
  | .leaf => 1
  | .union l r => l.size + r.size
  | .join l r => l.size + r.size

/-- Every `Cotree` has at least one vertex (`1 ≤ t.size`). -/
theorem size_pos : ∀ t : Cotree, 1 ≤ t.size
  | .leaf => Nat.le_refl 1
  | .union l _ => Nat.le_trans l.size_pos (Nat.le_add_right _ _)
  | .join l _ => Nat.le_trans l.size_pos (Nat.le_add_right _ _)

/-- Finite graph `FinGraph t.size` denoted by a `Cotree`. -/
def toFinGraph : (t : Cotree) → FinGraph t.size
  | .leaf => ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩
  | .union l r => l.toFinGraph.union r.toFinGraph
  | .join l r => l.toFinGraph.join r.toFinGraph

end Cotree

private theorem isP4Free_of_embed {V₁ V₂ : Type} {G₁ : CGraph V₁} {G₂ : CGraph V₂}
    (f : V₁ → V₂) (hinj : ∀ a b, a ∈ G₁.verts → b ∈ G₁.verts → f a = f b → a = b)
    (hmem : ∀ a ∈ G₁.verts, f a ∈ G₂.verts)
    (hadj : ∀ a ∈ G₁.verts, ∀ b ∈ G₁.verts, G₁.adj a b = G₂.adj (f a) (f b))
    (hp4 : IsP4Free G₂) : IsP4Free G₁ := by
  intro v w x y ⟨hv, hw, hx, hy, hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
  exact hp4 (f v) (f w) (f x) (f y)
    ⟨hmem v hv, hmem w hw, hmem x hx, hmem y hy,
     fun h => hvw (hinj v w hv hw h), fun h => hvx (hinj v x hv hx h),
     fun h => hvy (hinj v y hv hy h), fun h => hwx (hinj w x hw hx h),
     fun h => hwy (hinj w y hw hy h), fun h => hxy (hinj x y hx hy h),
     (hadj v hv w hw).symm.trans evw, (hadj w hw x hx).symm.trans ewx,
     (hadj x hx y hy).symm.trans exy, (hadj v hv x hx).symm.trans nvx,
     (hadj v hv y hy).symm.trans nvy, (hadj w hw y hy).symm.trans nwy⟩

private theorem isP4Free_fin_combine {n₁ n₂ : Nat} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (G₁ : FinGraph n₁) (G₂ : FinGraph n₂) (G : FinGraph (n₁ + n₂))
    (cross : Bool)
    (hL : ∀ a b : Fin (n₁ + n₂), ∀ ha : a.val < n₁, ∀ hb : b.val < n₁,
      G.adj a b = G₁.adj ⟨a.val, ha⟩ ⟨b.val, hb⟩)
    (hR : ∀ a b : Fin (n₁ + n₂), ¬ a.val < n₁ → ¬ b.val < n₁ →
      G.adj a b = G₂.adj ⟨a.val - n₁, by omega⟩ ⟨b.val - n₁, by omega⟩)
    (hC : ∀ a b : Fin (n₁ + n₂), decide (a.val < n₁) ≠ decide (b.val < n₁) → G.adj a b = cross)
    (hp₁ : IsP4Free G₁.toCGraph) (hp₂ : IsP4Free G₂.toCGraph) :
    IsP4Free G.toCGraph := by
  let W : Fin (n₁ + n₂) → Bool := fun i => decide (i.val < n₁)
  have hsplit : (∀ u ∈ G.toCGraph.verts, ∀ v ∈ G.toCGraph.verts, W u ≠ W v → G.toCGraph.adj u v = false) ∨
      (∀ u ∈ G.toCGraph.verts, ∀ v ∈ G.toCGraph.verts, W u ≠ W v → G.toCGraph.adj u v = true) := by
    cases hcross : cross
    · exact Or.inl fun u _ v _ huv => (hC u v huv).trans hcross
    · exact Or.inr fun u _ v _ huv => (hC u v huv).trans hcross
  refine isP4Free_of_split G.toCGraph W hsplit ?_ ?_
  · let mkL : Fin (n₁ + n₂) → Fin n₁ := fun i =>
      if hi : i.val < n₁ then ⟨i.val, hi⟩ else ⟨0, hn₁⟩
    refine isP4Free_of_embed mkL ?_ (fun _ _ => List.mem_finRange _) ?_ hp₁
    · intro a b ha hb heq
      have ha' : a.val < n₁ := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb' : b.val < n₁ := of_decide_eq_true (List.mem_filter.mp hb).2
      dsimp only [mkL] at heq; simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext heq
    · intro a ha b hb
      have ha' : a.val < n₁ := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb' : b.val < n₁ := of_decide_eq_true (List.mem_filter.mp hb).2
      dsimp only [CGraph.induce, FinGraph.toCGraph, mkL]; simp only [ha', hb', ↓reduceDIte]
      exact hL a b ha' hb'
  · let mkR : Fin (n₁ + n₂) → Fin n₂ := fun i =>
      if hi : i.val < n₁ then ⟨0, hn₂⟩ else ⟨i.val - n₁, by omega⟩
    refine isP4Free_of_embed mkR ?_ (fun _ _ => List.mem_finRange _) ?_ hp₂
    · intro a b ha hb heq
      have ha' : ¬ a.val < n₁ := by have h := (List.mem_filter.mp ha).2; simpa [W] using h
      have hb' : ¬ b.val < n₁ := by have h := (List.mem_filter.mp hb).2; simpa [W] using h
      dsimp only [mkR] at heq; simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    · intro a ha b hb
      have ha' : ¬ a.val < n₁ := by have h := (List.mem_filter.mp ha).2; simpa [W] using h
      have hb' : ¬ b.val < n₁ := by have h := (List.mem_filter.mp hb).2; simpa [W] using h
      dsimp only [CGraph.induce, FinGraph.toCGraph, mkR]; simp only [ha', hb', ↓reduceDIte]
      exact hR a b ha' hb'

private theorem cotree_isCograph (t : Cotree) : IsCograph t.toFinGraph.toCGraph := by
  induction t with
  | leaf =>
      refine ⟨by decide, fun v w x y h4 => ?_⟩
      rcases h4 with ⟨_, _, _, _, hvw, _⟩
      exact hvw (Fin.ext (by have := v.isLt; have := w.isLt; simp [Cotree.size] at *; omega))
  | union l r ihl ihr =>
      refine ⟨fun hnil => ?_, isP4Free_fin_combine l.size_pos r.size_pos l.toFinGraph r.toFinGraph
        (Cotree.union l r).toFinGraph false
        (fun a b ha hb => by simp [Cotree.toFinGraph, FinGraph.union, ha, hb])
        (fun a b ha hb => by simp [Cotree.toFinGraph, FinGraph.union, ha, hb])
        (fun a b hab => by
          dsimp only [Cotree.toFinGraph, FinGraph.union]
          by_cases ha : a.val < l.size <;> by_cases hb : b.val < l.size <;>
            simp [ha, hb] at hab ⊢)
        ihl.2 ihr.2⟩
      have hlen := congrArg List.length hnil
      simp only [FinGraph.toCGraph, List.length_finRange, List.length_nil] at hlen
      have := (Cotree.union l r).size_pos; omega
  | join l r ihl ihr =>
      refine ⟨fun hnil => ?_, isP4Free_fin_combine l.size_pos r.size_pos l.toFinGraph r.toFinGraph
        (Cotree.join l r).toFinGraph true
        (fun a b ha hb => by simp [Cotree.toFinGraph, FinGraph.join, ha, hb])
        (fun a b ha hb => by simp [Cotree.toFinGraph, FinGraph.join, ha, hb])
        (fun a b hab => by
          dsimp only [Cotree.toFinGraph, FinGraph.join]
          by_cases ha : a.val < l.size <;> by_cases hb : b.val < l.size <;>
            simp [ha, hb] at hab ⊢)
        ihl.2 ihr.2⟩
      have hlen := congrArg List.length hnil
      simp only [FinGraph.toCGraph, List.length_finRange, List.length_nil] at hlen
      have := (Cotree.join l r).size_pos; omega

private theorem filter_length_lt_of_false {V : Type} (W : V → Bool) :
    ∀ (l : List V) (u : V), u ∈ l → W u = false → (l.filter W).length < l.length
  | [], _, hu, _ => nomatch hu
  | z :: zs, u, hu, hWu => by
      rw [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hu with rfl | hmem
      · simp [hWu]; have := List.length_filter_le W zs; omega
      · have ih := filter_length_lt_of_false W zs u hmem hWu
        cases W z
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_lt_succ ih

private theorem cograph_exists_cotree_aux {V : Type} [DecidableEq V] :
    ∀ (m : Nat) (G : CGraph V), G.verts.length ≤ m → IsCograph G →
      ∃ t : Cotree, ∃ (toV : Fin t.size → V) (fromV : V → Fin t.size),
        (∀ i, toV i ∈ G.verts) ∧
        (∀ i, fromV (toV i) = i) ∧
        (∀ v ∈ G.verts, toV (fromV v) = v) ∧
        (∀ i j, G.adj (toV i) (toV j) = t.toFinGraph.adj i j)
  | 0, G, hlen, ⟨hne, _⟩ => by
      have h0 : G.verts = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact absurd h0 hne
  | 1, G, hlen, ⟨hne, _⟩ => by
      cases hvs : G.verts with
      | nil => exact absurd hvs hne
      | cons v vs =>
          cases vs with
          | cons _ _ => simp [hvs] at hlen
          | nil =>
              refine ⟨.leaf, fun _ => v, fun _ => ⟨0, Nat.zero_lt_one⟩,
                fun _ => List.mem_cons_self,
                fun i => Fin.ext (by have := i.isLt; simp [Cotree.size] at *; omega), ?_, ?_⟩
              · intro x hx
                rw [List.mem_singleton] at hx
                exact hx.symm
              · intro _ _; exact G.loopless v
  | m + 2, G, hlen, hcog => by
      by_cases hle1 : G.verts.length ≤ 1
      · exact cograph_exists_cotree_aux 1 G hle1 hcog
      · have hge2 : 2 ≤ G.verts.length := by omega
        obtain ⟨W, ⟨u1, hu1, hWu1⟩, ⟨u2, hu2, hWu2⟩, hsplit⟩ :=
          seinsche_split (m + 2) G hlen hcog.2 hge2
        let G₁ := G.induce W
        let G₂ := G.induce (fun v => !(W v))
        have hlen1 : G₁.verts.length ≤ m + 1 := by
          have := filter_length_lt_of_false W G.verts u2 hu2 hWu2
          dsimp only [G₁, CGraph.induce]; omega
        have hlen2 : G₂.verts.length ≤ m + 1 := by
          have := filter_length_lt_of_false (fun v => !(W v)) G.verts u1 hu1 (by simp [hWu1])
          dsimp only [G₂, CGraph.induce]; omega
        have hcog1 : IsCograph G₁ := ⟨(by
          intro h0
          have hu1' : u1 ∈ G₁.verts := List.mem_filter.mpr ⟨hu1, hWu1⟩
          rw [h0] at hu1'; cases hu1'), isP4Free_induce G W hcog.2⟩
        have hcog2 : IsCograph G₂ := ⟨(by
          intro h0
          have hu2' : u2 ∈ G₂.verts := List.mem_filter.mpr ⟨hu2, by simp [hWu2]⟩
          rw [h0] at hu2'; cases hu2'), isP4Free_induce G _ hcog.2⟩
        obtain ⟨t₁, to₁, from₁, hmem₁, hl₁, hr₁, hadj₁⟩ :=
          cograph_exists_cotree_aux (m + 1) G₁ hlen1 hcog1
        obtain ⟨t₂, to₂, from₂, hmem₂, hl₂, hr₂, hadj₂⟩ :=
          cograph_exists_cotree_aux (m + 1) G₂ hlen2 hcog2
        let combTo : Fin (t₁.size + t₂.size) → V := fun i =>
          if hi : i.val < t₁.size then to₁ ⟨i.val, hi⟩ else to₂ ⟨i.val - t₁.size, by omega⟩
        let combFrom : V → Fin (t₁.size + t₂.size) := fun v =>
          if W v then ⟨(from₁ v).val, Nat.lt_of_lt_of_le (from₁ v).isLt (Nat.le_add_right _ _)⟩
          else ⟨t₁.size + (from₂ v).val, by omega⟩
        have hmemComb : ∀ i : Fin (t₁.size + t₂.size), combTo i ∈ G.verts := fun i => by
          dsimp only [combTo]
          split
          · exact (List.mem_filter.mp (hmem₁ _)).1
          · exact (List.mem_filter.mp (hmem₂ _)).1
        have hW_to₁ : ∀ i, W (to₁ i) = true := fun i => (List.mem_filter.mp (hmem₁ i)).2
        have hW_to₂ : ∀ i, W (to₂ i) = false := fun i => by
          have := (List.mem_filter.mp (hmem₂ i)).2
          simpa using this
        have hleft : ∀ i : Fin (t₁.size + t₂.size), combFrom (combTo i) = i := fun i => by
          dsimp only [combTo, combFrom]
          by_cases hi : i.val < t₁.size
          · simp only [hi, ↓reduceDIte, hW_to₁, ↓reduceIte, hl₁]
          · simp only [hi, ↓reduceDIte, hW_to₂, Bool.false_eq_true, ↓reduceIte, hl₂]
            exact Fin.ext (by dsimp; omega)
        have hright : ∀ v ∈ G.verts, combTo (combFrom v) = v := fun v hv => by
          dsimp only [combFrom, combTo]
          cases hWv : W v
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hnot : ¬ (t₁.size + (from₂ v).val < t₁.size) := by omega
            simp only [hnot, ↓reduceDIte]
            have hv2 : v ∈ G₂.verts := List.mem_filter.mpr ⟨hv, by simp [hWv]⟩
            have heq : (⟨t₁.size + (from₂ v).val - t₁.size, by omega⟩ : Fin t₂.size) = from₂ v :=
              Fin.ext (by dsimp; omega)
            rw [heq, hr₂ v hv2]
          · simp only [↓reduceIte, (from₁ v).isLt, ↓reduceDIte, Fin.eta]
            exact hr₁ v (List.mem_filter.mpr ⟨hv, hWv⟩)
        have cross_adj : ∀ b (hcross : ∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = b)
            i j (hi : (i.val < t₁.size) ≠ (j.val < t₁.size)), G.adj (combTo i) (combTo j) = b :=
          fun b hcross i j hi => hcross (combTo i) (hmemComb i) (combTo j) (hmemComb j) (by
            dsimp only [combTo]
            by_cases hi' : i.val < t₁.size <;> by_cases hj' : j.val < t₁.size
            · exact absurd (by simp [hi', hj']) hi
            · simp only [hi', hj', ↓reduceDIte, hW_to₁, hW_to₂]; decide
            · simp only [hi', hj', ↓reduceDIte, hW_to₁, hW_to₂]; decide
            · exact absurd (by simp [hi', hj']) hi)
        rcases hsplit with hunion | hjoin
        · refine ⟨.union t₁ t₂, combTo, combFrom, hmemComb, hleft, hright, fun i j => ?_⟩
          dsimp only [Cotree.toFinGraph, FinGraph.union]
          by_cases hi : i.val < t₁.size <;> by_cases hj : j.val < t₁.size
          · simp only [combTo, hi, hj, ↓reduceDIte]; exact hadj₁ _ _
          · simpa [combTo, hi, hj] using cross_adj false hunion i j (by simp [hi, hj])
          · simpa [combTo, hi, hj] using cross_adj false hunion i j (by simp [hi, hj])
          · simp only [combTo, hi, hj, ↓reduceDIte]; exact hadj₂ _ _
        · refine ⟨.join t₁ t₂, combTo, combFrom, hmemComb, hleft, hright, fun i j => ?_⟩
          dsimp only [Cotree.toFinGraph, FinGraph.join]
          by_cases hi : i.val < t₁.size <;> by_cases hj : j.val < t₁.size
          · simp only [combTo, hi, hj, ↓reduceDIte]; exact hadj₁ _ _
          · simpa [combTo, hi, hj] using cross_adj true hjoin i j (by simp [hi, hj])
          · simpa [combTo, hi, hj] using cross_adj true hjoin i j (by simp [hi, hj])
          · simp only [combTo, hi, hj, ↓reduceDIte]; exact hadj₂ _ _

/-- Graph isomorphism preserves `IsCograph`. -/
theorem iso_isCograph {n₁ n₂ : Nat} {G₁ : FinGraph n₁} {G₂ : FinGraph n₂}
    (iso : FinGraphIso G₁ G₂) (h1 : IsCograph G₁.toCGraph) : IsCograph G₂.toCGraph := by
  refine ⟨?_, fun v w x y h4 => ?_⟩
  · intro hnil
    have hlen := congrArg List.length hnil
    simp only [FinGraph.toCGraph, List.length_finRange, List.length_nil] at hlen
    subst hlen
    have hn1 : 0 < n₁ := by
      cases h1n : n₁
      · subst h1n; exact absurd (by simp [FinGraph.toCGraph]) h1.1
      · omega
    exact (iso.toFun ⟨0, hn1⟩).elim0
  · rcases h4 with ⟨_, _, _, _, hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
    have inj : ∀ a b, iso.invFun a = iso.invFun b → a = b := fun a b h => by
      simpa [iso.right_inv] using congrArg iso.toFun h
    have madj : ∀ a b, G₁.adj (iso.invFun a) (iso.invFun b) = G₂.adj a b := fun a b => by
      rw [← iso.map_adj, iso.right_inv, iso.right_inv]
    exact h1.2 _ _ _ _ ⟨List.mem_finRange _, List.mem_finRange _, List.mem_finRange _, List.mem_finRange _,
      fun h => hvw (inj v w h), fun h => hvx (inj v x h), fun h => hvy (inj v y h),
      fun h => hwx (inj w x h), fun h => hwy (inj w y h), fun h => hxy (inj x y h),
      (madj v w).trans evw, (madj w x).trans ewx, (madj x y).trans exy,
      (madj v x).trans nvx, (madj v y).trans nvy, (madj w y).trans nwy⟩

/-- **Seinsche / `[CLS81]` Equivalence (`isCograph_iff_cotree`):**
A `FinGraph n` is a cograph (`n ≥ 1` and `P₄`-free) iff it is isomorphic to a `Cotree`. -/
theorem isCograph_iff_cotree {n : Nat} (G : FinGraph n) :
    IsCograph G.toCGraph ↔ ∃ t : Cotree, Nonempty (FinGraphIso t.toFinGraph G) :=
  ⟨fun hcog => let ⟨t, toV, fromV, _, hl, hr, hadj⟩ :=
      cograph_exists_cotree_aux n G.toCGraph (by simp [FinGraph.toCGraph]) hcog
    ⟨t, ⟨⟨toV, fromV, hl, fun v => hr v (List.mem_finRange v), fun u v => hadj u v⟩⟩⟩,
   fun ⟨t, ⟨iso⟩⟩ => iso_isCograph iso (cotree_isCograph t)⟩

/-! ## Section 3: Inline Kotzig's Bridge Theorem via Simple Alternating Paths -/

/-- A map `m : Fin n → Fin n` is a perfect matching of `G` iff it is a fixed-point-free
involution along edges of `G`. -/
def IsPerfectMatching {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) : Prop :=
  (∀ x, m (m x) = x) ∧ (∀ x, m x ≠ x) ∧ (∀ x, G.adj x (m x) = true)

/-- `m` is the unique perfect matching of `G`. -/
def IsUniquePM {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) : Prop :=
  IsPerfectMatching G m ∧ ∀ m' : Fin n → Fin n, IsPerfectMatching G m' → ∀ x, m' x = m x

/-- Expands a pair-chain `[a₀, ..., a_k]` into the vertex sequence `[a₀, m a₀, ..., a_k, m a_k]`. -/
def expandAlt {n : Nat} (m : Fin n → Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | a :: rest => a :: m a :: expandAlt m rest

/-- Checks consecutive non-`M` edge transitions `G.adj (m aᵢ) aᵢ₊₁ = true` along a pair-chain. -/
def altEdges {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => G.adj (m a) b && altEdges G m (b :: rest)

/-- `P` is a simple (vertex-disjoint) `M`-alternating path `x →^M m x → ... →^M w`. -/
def IsSimpleAltPath {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) (x w : Fin n)
    (P : List (Fin n)) : Prop :=
  P.head? = some x ∧ P.getLast?.map m = some w ∧ altEdges G m P = true ∧ (expandAlt m P).Nodup

/-- `C` is a simple `M`-alternating cycle of length `≥ 2` pairs. -/
def IsAltCycle {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) (C : List (Fin n)) : Prop :=
  2 ≤ C.length ∧ (expandAlt m C).Nodup ∧ altEdges G m C = true ∧
    match C.head?, C.getLast? with
    | some a0, some ak => G.adj (m ak) a0 = true
    | _, _ => false

/-- Flips a perfect matching `m` along a disjoint list of non-`M` edge pairs `(b, a)`. -/
def lookupFlip {n : Nat} (m : Fin n → Fin n) : List (Fin n × Fin n) → Fin n → Fin n
  | [], z => m z
  | (b, a) :: ps, z => if z == b then a else if z == a then b else lookupFlip m ps z

/-- Non-`M` edge pairs `(m aᵢ, aᵢ₊₁)` around a pair-chain `C` closing `m a_k → a₀`. -/
def cyclePairs {n : Nat} (m : Fin n → Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | a0 :: rest => ((a0 :: rest).zip (rest ++ [a0])).map (fun uv => (m uv.1, uv.2))

private def pairVerts {n : Nat} : List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | (b, a) :: ps => b :: a :: pairVerts ps

private theorem mem_expandAlt_iff {n : Nat} (m : Fin n → Fin n) (z : Fin n) :
    ∀ P : List (Fin n), z ∈ expandAlt m P ↔ ∃ a ∈ P, z = a ∨ z = m a
  | [] => by simp [expandAlt]
  | a :: rest => by
      simp only [expandAlt, List.mem_cons, mem_expandAlt_iff m z rest]
      constructor
      · intro h
        rcases h with h1 | h2 | ⟨b, hb, hzb⟩
        · exact ⟨a, Or.inl rfl, Or.inl h1⟩
        · exact ⟨a, Or.inl rfl, Or.inr h2⟩
        · exact ⟨b, Or.inr hb, hzb⟩
      · rintro ⟨b, hb, hzb⟩
        rcases hb with hba | hb
        · subst hba
          rcases hzb with hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr ⟨b, hb, hzb⟩)

private theorem expandAlt_append {n : Nat} (m : Fin n → Fin n) :
    ∀ P₁ P₂ : List (Fin n), expandAlt m (P₁ ++ P₂) = expandAlt m P₁ ++ expandAlt m P₂
  | [], _ => rfl
  | _ :: rest, P₂ => by simp [expandAlt, expandAlt_append m rest P₂]

private theorem expandAlt_length {n : Nat} (m : Fin n → Fin n) :
    ∀ P : List (Fin n), (expandAlt m P).length = 2 * P.length
  | [] => rfl
  | _ :: rest => by simp [expandAlt, expandAlt_length m rest]; omega

private theorem expandAlt_closed_m {n : Nat} (m : Fin n → Fin n) (hm : ∀ x, m (m x) = x)
    (P : List (Fin n)) {z : Fin n} (hz : z ∈ expandAlt m P) : m z ∈ expandAlt m P := by
  obtain ⟨a, ha, hza⟩ := (mem_expandAlt_iff m z P).mp hz
  rcases hza with h1 | h2
  · rw [h1]; exact (mem_expandAlt_iff m (m a) P).mpr ⟨a, ha, Or.inr rfl⟩
  · rw [h2, hm a]; exact (mem_expandAlt_iff m a P).mpr ⟨a, ha, Or.inl rfl⟩

private theorem expandAlt_nodup_rev_map {n : Nat} (m : Fin n → Fin n) (hm : ∀ x, m (m x) = x) :
    ∀ Q : List (Fin n), (expandAlt m Q).Nodup → (expandAlt m (Q.map m).reverse).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
      simp only [expandAlt, List.nodup_cons, List.mem_cons] at hnd
      have ih := expandAlt_nodup_rev_map m hm rest hnd.2.2
      rw [List.map_cons, List.reverse_cons, expandAlt_append]
      refine List.nodup_append.mpr ⟨ih, ?_, fun u hu v hv heq => ?_⟩
      · refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_singleton _⟩
        simp only [expandAlt, List.mem_cons, List.not_mem_nil, or_false] at h
        rw [hm a] at h
        exact hnd.1 (Or.inl h.symm)
      · subst heq
        simp only [expandAlt, List.mem_cons, List.not_mem_nil, or_false, hm a] at hv
        obtain ⟨b, hb, hbu⟩ := (mem_expandAlt_iff m u (rest.map m).reverse).mp hu
        have hb' : b ∈ rest.map m := List.mem_reverse.mp hb
        obtain ⟨c, hc, hcb⟩ := List.mem_map.mp hb'
        subst hcb
        have hc_exp : c ∈ expandAlt m rest := (mem_expandAlt_iff m c rest).mpr ⟨c, hc, Or.inl rfl⟩
        have hu_exp : u ∈ expandAlt m rest := by
          rcases hbu with rfl | rfl
          · exact expandAlt_closed_m m hm rest hc_exp
          · rw [hm c]; exact hc_exp
        rcases hv with h1 | h2
        · exact hnd.2.1 (h1 ▸ hu_exp)
        · exact hnd.1 (Or.inr (h2 ▸ hu_exp))

private theorem altEdges_append {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) :
    ∀ P₁ P₂ : List (Fin n), altEdges G m P₁ = true → altEdges G m P₂ = true →
      (∀ a b, P₁.getLast? = some a → P₂.head? = some b → G.adj (m a) b = true) →
      altEdges G m (P₁ ++ P₂) = true
  | [], _, _, h2, _ => h2
  | [_], [], h1, _, _ => h1
  | [a], b :: _, _, h2, hlink => by
      dsimp only [List.singleton_append, altEdges]
      rw [hlink a b rfl rfl, h2]
      rfl
  | _ :: a₂ :: as, P₂, h1, h2, hlink => by
      dsimp only [altEdges] at h1
      rw [Bool.and_eq_true] at h1
      have ih := altEdges_append G m (a₂ :: as) P₂ h1.2 h2 (fun x y hx hy => hlink x y hx hy)
      simpa [List.cons_append, altEdges, h1.1] using ih

private theorem altEdges_tail {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) :
    ∀ (a : Fin n) (as : List (Fin n)), altEdges G m (a :: as) = true → altEdges G m as = true
  | _, [], _ => rfl
  | _, _ :: _, h => (Bool.and_eq_true _ _ |>.mp h).2

private theorem altEdges_suffix {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) :
    ∀ P₁ P₂ : List (Fin n), altEdges G m (P₁ ++ P₂) = true → altEdges G m P₂ = true
  | [], _, h => h
  | a :: as, P₂, h => altEdges_suffix G m as P₂ (altEdges_tail G m a (as ++ P₂) h)

private theorem altEdges_rev_map {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : ∀ x, m (m x) = x) :
    ∀ Q : List (Fin n), altEdges G m Q = true → altEdges G m (Q.map m).reverse = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
      have h1 := (Bool.and_eq_true _ _).mp h
      have ih := altEdges_rev_map G m hm (b :: rest) h1.2
      rw [List.map_cons, List.reverse_cons]
      refine altEdges_append G m ((b :: rest).map m).reverse [m a] ih rfl ?_
      intro x y hx hy
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hy
      have hlast : (((b :: rest).map m).reverse).getLast? = some (m b) := by
        rw [List.getLast?_reverse]; rfl
      rw [hlast, Option.some.injEq] at hx
      subst hx
      rw [hm b, G.symm]
      exact h1.1

private theorem getLast?_eq_some_of_append {α : Type} :
    ∀ (l : List α) (x : α), (l ++ [x]).getLast? = some x
  | [], _ => rfl
  | _ :: xs, x => by
      have ih := getLast?_eq_some_of_append xs x
      cases xs with
      | nil => exact ih
      | cons _ _ => simpa [List.cons_append] using ih

private theorem getLast?_mem {α : Type} :
    ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _, h => by cases h
  | [x], a, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
  | _ :: y :: ys, a, h => by
      exact List.mem_cons_of_mem _ (getLast?_mem h)

private theorem getLast?_append_right {α : Type} :
    ∀ (l₁ l₂ : List α), l₂ ≠ [] → (l₁ ++ l₂).getLast? = l₂.getLast?
  | [], l₂, _ => rfl
  | [x], b :: bs, _ => by simp [List.getLast?_cons_cons]
  | x :: y :: ys, l₂, hne => by
      have ih := getLast?_append_right (y :: ys) l₂ hne
      simpa [List.cons_append, List.getLast?_cons_cons] using ih

private theorem head?_append_left {α : Type} :
    ∀ (l₁ l₂ : List α), l₁ ≠ [] → (l₁ ++ l₂).head? = l₁.head?
  | [], _, hne => absurd rfl hne
  | _ :: _, _, _ => rfl

private theorem list_split_at_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α), a ∈ l → ∃ l₁ l₂, l = l₁ ++ a :: l₂
  | [], _, h => nomatch h
  | x :: xs, a, h => by
      by_cases hxa : x = a
      · subst hxa; exact ⟨[], xs, rfl⟩
      · have hmem : a ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxa)
        obtain ⟨l₁, l₂, heq⟩ := list_split_at_mem xs a hmem
        exact ⟨x :: l₁, l₂, by rw [heq]; rfl⟩

private theorem altEdges_dropLast_prefix {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) :
    ∀ P₁ P₂ : List (Fin n), P₁ ≠ [] → altEdges G m (P₁ ++ P₂) = true →
      altEdges G m P₁ = true
  | [], _, hne, _ => absurd rfl hne
  | [_], _, _, _ => rfl
  | _ :: a₂ :: as, P₂, _, h => by
      dsimp only [List.cons_append, altEdges] at h ⊢
      have h' := (Bool.and_eq_true _ _).mp h
      exact (Bool.and_eq_true _ _).mpr ⟨h'.1, altEdges_dropLast_prefix G m (a₂ :: as) P₂ (by simp) h'.2⟩

private theorem altEdges_link_of_append {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) :
    ∀ (P₁ P₂ : List (Fin n)) (a b : Fin n),
      P₁.getLast? = some a → P₂.head? = some b → altEdges G m (P₁ ++ P₂) = true →
      G.adj (m a) b = true
  | [], _, _, _, ha, _, _ => by cases ha
  | [_], b :: _, _, b', ha, hb, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst ha; subst hb
      exact ((Bool.and_eq_true _ _).mp h).1
  | [_], [], _, _, _, hb, _ => by cases hb
  | _ :: x₂ :: xs, P₂, a, b, ha, hb, h => by
      have ha' : (x₂ :: xs).getLast? = some a := ha
      exact altEdges_link_of_append G m (x₂ :: xs) P₂ a b ha' hb ((Bool.and_eq_true _ _).mp h).2

private theorem lookupFlip_not_mem {n : Nat} (m : Fin n → Fin n) :
    ∀ (ps : List (Fin n × Fin n)) (z : Fin n), z ∉ pairVerts ps → lookupFlip m ps z = m z
  | [], _, _ => rfl
  | (b, a) :: ps, z, hz => by
      simp only [pairVerts, List.mem_cons, not_or] at hz
      dsimp only [lookupFlip]
      have hb : (z == b) = false := beq_false_of_ne hz.1
      have ha : (z == a) = false := beq_false_of_ne hz.2.1
      rw [hb, ha]
      exact lookupFlip_not_mem m ps z hz.2.2

private theorem lookupFlip_pair_spec {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) :
    ∀ (ps : List (Fin n × Fin n)),
      (pairVerts ps).Nodup →
      (∀ p ∈ ps, G.adj p.1 p.2 = true) →
      ∀ z ∈ pairVerts ps,
        lookupFlip m ps z ∈ pairVerts ps ∧
        lookupFlip m ps (lookupFlip m ps z) = z ∧
        G.adj z (lookupFlip m ps z) = true
  | [], _, _, _, hz => nomatch hz
  | (b, a) :: ps, hnd, hadj, z, hz => by
      dsimp only [pairVerts] at hnd hz
      rw [List.nodup_cons, List.nodup_cons] at hnd
      have hba_ne : b ≠ a := fun h => hnd.1 (h ▸ List.mem_cons_self)
      have hb_ps : b ∉ pairVerts ps := fun h => hnd.1 (List.mem_cons_of_mem _ h)
      have ha_ps : a ∉ pairVerts ps := hnd.2.1
      have hba_adj : G.adj b a = true := hadj (b, a) List.mem_cons_self
      have ih := lookupFlip_pair_spec G m ps hnd.2.2 (fun p hp => hadj p (List.mem_cons_of_mem _ hp))
      dsimp only [lookupFlip]
      by_cases hzb : z = b
      · subst hzb; simp [beq_false_of_ne hba_ne.symm, pairVerts, hba_adj]
      · by_cases hza : z = a
        · subst hza; simp [beq_false_of_ne hzb, pairVerts, (G.symm b z).symm ▸ hba_adj]
        · simp only [List.mem_cons] at hz
          have hz_ps := hz.elim (fun h => absurd h hzb) (fun h => h.elim (fun h' => absurd h' hza) id)
          obtain ⟨hy_ps, hy_inv, hy_adj⟩ := ih z hz_ps
          have hyb_f : (lookupFlip m ps z == b) = false :=
            beq_false_of_ne (fun h => hb_ps (h ▸ hy_ps))
          have hya_f : (lookupFlip m ps z == a) = false :=
            beq_false_of_ne (fun h => ha_ps (h ▸ hy_ps))
          simp only [beq_false_of_ne hzb, beq_false_of_ne hza, Bool.false_eq_true, ↓reduceIte, hyb_f, hya_f,
            pairVerts, List.mem_cons]
          exact ⟨Or.inr (Or.inr hy_ps), hy_inv, hy_adj⟩

private theorem isPM_lookupFlip {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsPerfectMatching G m) (ps : List (Fin n × Fin n)) (hnd : (pairVerts ps).Nodup)
    (hadj : ∀ p ∈ ps, G.adj p.1 p.2 = true) (hclosed : ∀ z ∈ pairVerts ps, m z ∈ pairVerts ps) :
    IsPerfectMatching G (lookupFlip m ps) := by
  have hspec := lookupFlip_pair_spec G m ps hnd hadj
  refine ⟨fun z => ?_, fun z heq => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ pairVerts ps
    · exact (hspec z hz).2.1
    · have hmz : m z ∉ pairVerts ps := fun h => hz (by have := hclosed (m z) h; rwa [hm.1 z] at this)
      rw [lookupFlip_not_mem m ps z hz, lookupFlip_not_mem m ps (m z) hmz, hm.1 z]
  · have ha : G.adj z (lookupFlip m ps z) = true := by
      by_cases hz : z ∈ pairVerts ps
      · exact (hspec z hz).2.2
      · rw [lookupFlip_not_mem m ps z hz]; exact hm.2.2 z
    rw [heq, G.loopless] at ha; cases ha
  · by_cases hz : z ∈ pairVerts ps
    · exact (hspec z hz).2.2
    · rw [lookupFlip_not_mem m ps z hz]; exact hm.2.2 z

private theorem mem_pairVerts_cyclePairs {n : Nat} (m : Fin n → Fin n) :
    ∀ (l₁ l₂ : List (Fin n)), l₁.length = l₂.length →
      ∀ z, z ∈ pairVerts ((l₁.zip l₂).map (fun uv => (m uv.1, uv.2))) ↔
        (∃ u ∈ l₁, z = m u) ∨ (∃ v ∈ l₂, z = v)
  | [], [], _, z => by simp [pairVerts]
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | u :: us, v :: vs, h, z => by
      simp only [List.zip_cons_cons, List.map_cons, pairVerts, List.mem_cons]
      rw [mem_pairVerts_cyclePairs m us vs (by simp at h; exact h) z]
      constructor
      · intro hz
        rcases hz with h1 | h2 | ⟨u', hu', hu'eq⟩ | ⟨v', hv', hv'eq⟩
        · exact Or.inl ⟨u, Or.inl rfl, h1⟩
        · exact Or.inr ⟨v, Or.inl rfl, h2⟩
        · exact Or.inl ⟨u', Or.inr hu', hu'eq⟩
        · exact Or.inr ⟨v', Or.inr hv', hv'eq⟩
      · rintro (⟨u', hu', h'⟩ | ⟨v', hv', h'⟩)
        · exact hu'.elim (fun r => Or.inl (r ▸ h')) (fun hu'' => Or.inr (Or.inr (Or.inl ⟨u', hu'', h'⟩)))
        · exact hv'.elim (fun r => Or.inr (Or.inl (r ▸ h'))) (fun hv'' => Or.inr (Or.inr (Or.inr ⟨v', hv'', h'⟩)))

private theorem expandAlt_nodup_pair_disj {n : Nat} (m : Fin n → Fin n) :
    ∀ L : List (Fin n), (expandAlt m L).Nodup → L.Nodup ∧ ∀ u ∈ L, ∀ v ∈ L, m u ≠ v
  | [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | y :: ys, hL => by
      simp only [expandAlt, List.nodup_cons, List.mem_cons] at hL
      obtain ⟨ih_nd, ih_dj⟩ := expandAlt_nodup_pair_disj m ys hL.2.2
      refine ⟨List.nodup_cons.mpr ⟨fun hy => hL.1 (Or.inr ((mem_expandAlt_iff m y ys).mpr ⟨y, hy, Or.inl rfl⟩)),
        ih_nd⟩, fun u hu v hv heq => ?_⟩
      rcases List.mem_cons.mp hu with h1 | hu' <;> rcases List.mem_cons.mp hv with h2 | hv'
      · rw [h1, h2] at heq; exact hL.1 (Or.inl heq.symm)
      · rw [h1] at heq; exact hL.2.1 ((mem_expandAlt_iff m (m y) ys).mpr ⟨v, hv', Or.inl heq⟩)
      · rw [h2] at heq; exact hL.1 (Or.inr ((mem_expandAlt_iff m y ys).mpr ⟨u, hu', Or.inr heq.symm⟩))
      · exact ih_dj u hu' v hv' heq

private theorem nodup_pairVerts_zip {n : Nat} (m : Fin n → Fin n) (hm : ∀ x, m (m x) = x) :
    ∀ (l₁ l₂ : List (Fin n)), l₁.length = l₂.length → l₁.Nodup → l₂.Nodup →
      (∀ u ∈ l₁, ∀ v ∈ l₂, m u ≠ v) → (pairVerts ((l₁.zip l₂).map (fun uv => (m uv.1, uv.2)))).Nodup
  | [], l₂, _, _, _, _ => by cases l₂ <;> simp [pairVerts]
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | u :: us, v :: vs, hlen, hnd1, hnd2, hdj => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd1 hnd2
      simp only [List.zip_cons_cons, List.map_cons, pairVerts, List.nodup_cons, List.mem_cons]
      have ih' := nodup_pairVerts_zip m hm us vs hlen hnd1.2 hnd2.2
        (fun a ha b hb => hdj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      have hmem_iff := mem_pairVerts_cyclePairs m us vs hlen
      have inj_m : ∀ x y, m x = m y → x = y := fun x y h => by simpa [hm] using congrArg m h
      refine ⟨fun hmu => hmu.elim (fun h => hdj u List.mem_cons_self v List.mem_cons_self h)
          (fun hrest => ((hmem_iff (m u)).mp hrest).elim
            (fun ⟨u', hu', heq⟩ => hnd1.1 (inj_m u u' heq ▸ hu'))
            (fun ⟨v', hv', heq⟩ => hdj u List.mem_cons_self v' (List.mem_cons_of_mem _ hv') heq)),
        fun hv => ((hmem_iff v).mp hv).elim
          (fun ⟨u', hu', heq⟩ => hdj u' (List.mem_cons_of_mem _ hu') v List.mem_cons_self heq.symm)
          (fun ⟨v', hv', heq⟩ => hnd2.1 (heq ▸ hv')), ih'⟩

private theorem nodup_pairVerts_cyclePairs {n : Nat} (m : Fin n → Fin n) (hm : ∀ x, m (m x) = x)
    (a0 : Fin n) (rest : List (Fin n)) (hnd : (expandAlt m (a0 :: rest)).Nodup) :
    (pairVerts (cyclePairs m (a0 :: rest))).Nodup := by
  obtain ⟨hnd_C, hdisj_mv⟩ := expandAlt_nodup_pair_disj m (a0 :: rest) hnd
  dsimp only [cyclePairs]
  refine nodup_pairVerts_zip m hm (a0 :: rest) (rest ++ [a0]) (by simp) hnd_C ?_ (fun u hu v hv =>
    (List.mem_append.mp hv).elim (fun h => hdisj_mv u hu v (List.mem_cons_of_mem _ h))
      (fun h => by rw [List.mem_singleton] at h; exact hdisj_mv u hu v (h ▸ List.mem_cons_self)))
  rw [List.nodup_cons] at hnd_C
  exact List.nodup_append.mpr ⟨hnd_C.2, nodup_singleton a0, fun _ hx _ hy => by
    rw [List.mem_singleton] at hy; exact fun heq => hnd_C.1 (hy ▸ heq ▸ hx)⟩

private theorem flipPM_of_cycle {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsPerfectMatching G m) (C : List (Fin n)) (hC : IsAltCycle G m C) :
    IsPerfectMatching G (lookupFlip m (cyclePairs m C)) ∧
    ∃ z, lookupFlip m (cyclePairs m C) z ≠ m z := by
  rcases hC with ⟨hlen, hnd, hedges, hclose⟩
  cases C with | nil => simp at hlen | cons a0 rest => cases rest with | nil => simp at hlen | cons a1 tail =>
    have hzip_edges : ∀ (xs : List (Fin n)) (start : Fin n), altEdges G m xs = true →
        (match xs.getLast? with | some ak => G.adj (m ak) start = true | none => True) →
        ∀ uv ∈ xs.zip (xs.tail ++ [start]), G.adj (m uv.1) uv.2 = true := fun xs start => by
      induction xs with
      | nil => intro _ _ _ h; cases h
      | cons z zs ih =>
          intro hxs hlast uv huv'
          cases zs with
          | nil =>
              simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
                List.mem_singleton] at huv'; subst huv'; exact hlast
          | cons z1 zs1 =>
              simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at huv'
              have hxs' := (Bool.and_eq_true _ _).mp hxs
              exact huv'.elim (fun r => r ▸ hxs'.1) (ih hxs'.2 hlast uv)
    have hadj_pairs : ∀ p ∈ cyclePairs m (a0 :: a1 :: tail), G.adj p.1 p.2 = true := fun p hp => by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hp
      have hclose' : match (a0 :: a1 :: tail).getLast? with
          | some ak => G.adj (m ak) a0 = true | none => True := by
        dsimp only [List.head?_cons] at hclose
        cases hgl : (a0 :: a1 :: tail).getLast? <;> simp [hgl] at hclose ⊢; exact hclose
      exact hzip_edges (a0 :: a1 :: tail) a0 hedges hclose' (u, v) huv
    have hclosed_pv : ∀ z ∈ pairVerts (cyclePairs m (a0 :: a1 :: tail)),
        m z ∈ pairVerts (cyclePairs m (a0 :: a1 :: tail)) := fun z hz => by
      have hmem := mem_pairVerts_cyclePairs m (a0 :: a1 :: tail) ((a1 :: tail) ++ [a0]) (by simp)
      dsimp only [cyclePairs] at hz ⊢
      rcases (hmem z).mp hz with ⟨u, hu, hzu⟩ | ⟨v, hv, hzv⟩
      · rw [hzu, hm.1 u]
        exact (hmem u).mpr (Or.inr ⟨u, (List.mem_cons.mp hu).elim
          (fun r => r ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
          (fun h => List.mem_append.mpr (Or.inl h)), rfl⟩)
      · rw [hzv]
        exact (hmem (m v)).mpr (Or.inl ⟨v, (List.mem_append.mp hv).elim (List.mem_cons_of_mem _)
          (fun h => by rw [List.mem_singleton] at h; exact h ▸ List.mem_cons_self), rfl⟩)
    refine ⟨isPM_lookupFlip G m hm _ (nodup_pairVerts_cyclePairs m hm.1 a0 (a1 :: tail) hnd)
      hadj_pairs hclosed_pv, m a0, ?_⟩
    have hflip_val : lookupFlip m (cyclePairs m (a0 :: a1 :: tail)) (m a0) = a1 := by
      have hcp : cyclePairs m (a0 :: a1 :: tail) =
          (m a0, a1) :: ((a1 :: tail).zip (tail ++ [a0])).map (fun uv => (m uv.1, uv.2)) := rfl
      rw [hcp]; dsimp only [lookupFlip]; simp
    rw [hflip_val, hm.1 a0]
    intro heq; simp only [expandAlt, List.nodup_cons, List.mem_cons] at hnd
    exact hnd.1 (Or.inr (Or.inl heq.symm))

private theorem unique_pm_absurd_cycle {n : Nat} {G : FinGraph n} {m : Fin n → Fin n}
    (hm : IsUniquePM G m) {C : List (Fin n)} (hC : IsAltCycle G m C) : False := by
  obtain ⟨hm', w, hw⟩ := flipPM_of_cycle G m hm.1 C hC
  exact hw (hm.2 _ hm' w)

private theorem nodup_expandAlt_append_disj {n : Nat} {m : Fin n → Fin n}
    (hm : ∀ x, m (m x) = x) {A B : List (Fin n)} (hA : (expandAlt m A).Nodup)
    (hB : (expandAlt m B).Nodup) (hdj : ∀ b ∈ B, b ∉ expandAlt m A) :
    (expandAlt m (A ++ B)).Nodup := by
  rw [expandAlt_append]
  refine List.nodup_append.mpr ⟨hA, hB, fun u hu w hw heq => ?_⟩
  subst heq
  obtain ⟨b, hb, hbu⟩ := (mem_expandAlt_iff m u B).mp hw
  rcases hbu with rfl | rfl
  · exact hdj u hb hu
  · exact hdj b hb (hm b ▸ expandAlt_closed_m m hm A hu)

private theorem mem_vis_cons_expandAlt {n : Nat} (m : Fin n → Fin n) (P_pref vis : List (Fin n))
    (hvis : ∀ z, z ∈ vis ↔ z ∈ expandAlt m P_pref) (u : Fin n) :
    ∀ z, z ∈ u :: m u :: vis ↔ z ∈ expandAlt m (P_pref ++ [u]) := by
  intro z
  rw [expandAlt_append]
  simp only [expandAlt, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hvis z]
  exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
         fun h => by rcases h with h | h | h <;> simp [h]⟩

private def dfsR {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) :
    Nat → Fin n → List (Fin n) → List (Fin n)
  | 0, cur, _ => [m cur]
  | k + 1, cur, vis =>
      m cur ::
        ((List.finRange n).filter (fun u =>
          G.adj (m cur) u && !(decide (u ∈ vis)) && !(decide (m u ∈ vis)) && (m u != u))).flatMap
          (fun u => dfsR G m k u (u :: m u :: vis))

/-- Enumerates all endpoints `w ∈ R_simple(x)` reachable from `x` by simple `M`-alternating paths. -/
def enumR {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) (x : Fin n) : List (Fin n) :=
  dedupList (dfsR G m n x [x, m x])

private theorem mem_dfsR_sound {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsPerfectMatching G m) :
    ∀ (k : Nat) (P_pref : List (Fin n)) (x cur : Fin n) (vis : List (Fin n)),
      P_pref.head? = some x →
      P_pref.getLast? = some cur →
      altEdges G m P_pref = true →
      (expandAlt m P_pref).Nodup →
      (∀ z, z ∈ vis ↔ z ∈ expandAlt m P_pref) →
      ∀ w ∈ dfsR G m k cur vis, ∃ P, IsSimpleAltPath G m x w P
  | 0, P_pref, x, cur, _, hhd, hlast, hedg, hnd, _, w, hw => by
      simp only [dfsR, List.mem_singleton] at hw
      subst hw
      exact ⟨P_pref, hhd, by simp [hlast], hedg, hnd⟩
  | k + 1, P_pref, x, cur, vis, hhd, hlast, hedg, hnd, hvis, w, hw => by
      simp only [dfsR, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_finRange,
        true_and] at hw
      rcases hw with rfl | ⟨u, hu_flt, hw_rec⟩
      · exact ⟨P_pref, hhd, by simp [hlast], hedg, hnd⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at hu_flt
        rcases hu_flt with ⟨⟨⟨hadj, hu_vis⟩, _⟩, hmu_ne⟩
        have hhd' : (P_pref ++ [u]).head? = some x :=
          (head?_append_left P_pref [u] (by cases P_pref <;> simp_all)).trans hhd
        have hedg' := altEdges_append G m P_pref [u] hedg rfl (fun a b ha hb => by
          rw [hlast, Option.some.injEq] at ha; simp only [List.head?_cons, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj)
        have hnd' := nodup_expandAlt_append_disj hm.1 hnd
          (show (expandAlt m [u]).Nodup from List.nodup_cons.mpr ⟨by simp [expandAlt, hmu_ne.symm], nodup_singleton _⟩)
          (fun b hb h => hu_vis ((hvis u).mpr (List.mem_singleton.mp hb ▸ h)))
        exact mem_dfsR_sound G m hm k (P_pref ++ [u]) x u (u :: m u :: vis) hhd'
          (getLast?_eq_some_of_append P_pref u) hedg' hnd' (mem_vis_cons_expandAlt m P_pref vis hvis u) w hw_rec

private theorem mem_dfsR_complete {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsPerfectMatching G m) :
    ∀ (tail : List (Fin n)) (k : Nat) (P_pref : List (Fin n)) (cur last : Fin n) (vis : List (Fin n)),
      tail.length ≤ k → P_pref.getLast? = some cur → (P_pref ++ tail).getLast? = some last →
      altEdges G m (P_pref ++ tail) = true → (expandAlt m (P_pref ++ tail)).Nodup →
      (∀ z, z ∈ vis ↔ z ∈ expandAlt m P_pref) → m last ∈ dfsR G m k cur vis
  | [], 0, P_pref, cur, last, _, _, hlast, hlast_all, _, _, _ => by
      rw [List.append_nil, hlast, Option.some.injEq] at hlast_all; subst hlast_all; exact List.mem_cons_self
  | [], _ + 1, P_pref, cur, last, _, _, hlast, hlast_all, _, _, _ => by
      rw [List.append_nil, hlast, Option.some.injEq] at hlast_all; subst hlast_all; exact List.mem_cons_self
  | _ :: _, 0, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | u :: rest, k + 1, P_pref, cur, last, vis, hlen, hlast, hlast_all, hedg, hnd, hvis => by
      have hadj := altEdges_link_of_append G m P_pref (u :: rest) cur u hlast rfl hedg
      have hnd_app := List.nodup_append.mp (expandAlt_append m P_pref (u :: rest) ▸ hnd)
      have hu_nvis : u ∉ vis := fun h => hnd_app.2.2 u ((hvis u).mp h) u (by simp [expandAlt]) rfl
      have hmu_nvis : m u ∉ vis := fun h => hnd_app.2.2 (m u) ((hvis (m u)).mp h) (m u) (by simp [expandAlt]) rfl
      have hu_flt : u ∈ (List.finRange n).filter (fun v =>
          G.adj (m cur) v && !(decide (v ∈ vis)) && !(decide (m v ∈ vis)) && (m v != v)) :=
        List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hadj, hu_nvis, hmu_nvis, hm.2.1 u]⟩
      have hassoc : P_pref ++ u :: rest = (P_pref ++ [u]) ++ rest := by simp [List.append_assoc]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu_flt,
        mem_dfsR_complete G m hm rest k (P_pref ++ [u]) u last (u :: m u :: vis)
          (by simp at hlen; omega) (getLast?_eq_some_of_append P_pref u) (hassoc ▸ hlast_all)
          (hassoc ▸ hedg) (hassoc ▸ hnd) (mem_vis_cons_expandAlt m P_pref vis hvis u)⟩)

/-- `w ∈ enumR G m x` iff `w` is reached by a simple `M`-alternating path starting at `x`. -/
theorem mem_enumR_iff {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsPerfectMatching G m) (x w : Fin n) :
    w ∈ enumR G m x ↔ ∃ P, IsSimpleAltPath G m x w P := by
  dsimp only [enumR]
  rw [mem_dedupList]
  constructor
  · intro hw
    exact mem_dfsR_sound G m hm n [x] x x [x, m x] rfl rfl rfl
      (List.nodup_cons.mpr ⟨by simp [expandAlt, (hm.2.1 x).symm], nodup_singleton _⟩)
      (fun z => by simp [expandAlt]) w hw
  · rintro ⟨P, hhd, hlast, hedg, hnd⟩
    cases P with
    | nil => cases hhd
    | cons a0 rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        have hlen_exp : (expandAlt m (a0 :: rest)).length ≤ n := by
          simpa [List.length_finRange] using
            length_le_of_nodup_subset hnd (fun z _ => List.mem_finRange z)
        have hlen_tail : rest.length ≤ n := by
          rw [expandAlt_length, List.length_cons] at hlen_exp; omega
        cases hgl : (a0 :: rest).getLast? with
        | none =>
            have : (a0 :: rest) = [] := by cases rest <;> simp at hgl
            simp at this
        | some last =>
            rw [hgl] at hlast
            simp only [Option.map_some, Option.some.injEq] at hlast
            subst hlast
            exact mem_dfsR_complete G m hm rest n [a0] a0 last [a0, m a0] hlen_tail rfl hgl
              hedg hnd (fun z => by simp [expandAlt])

/-- `m x` always lies in `enumR G m x`, while `x` never lies in `enumR G m x`. -/
theorem mx_mem_enumR_and_x_not_mem {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsPerfectMatching G m) (x : Fin n) :
    m x ∈ enumR G m x ∧ x ∉ enumR G m x := by
  refine ⟨(mem_enumR_iff G m hm x (m x)).mpr ⟨[x], rfl, rfl, rfl,
      List.nodup_cons.mpr ⟨by simp [expandAlt, (hm.2.1 x).symm], nodup_singleton _⟩⟩, fun hbad => ?_⟩
  obtain ⟨P, hhd, hlast, _, hnd⟩ := (mem_enumR_iff G m hm x x).mp hbad
  cases P with
  | nil => cases hhd
  | cons a0 rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
          exact hm.2.1 a0 hlast
      | cons a1 tail =>
          cases hgl : (a1 :: tail).getLast? with
          | none => simp at hgl
          | some ak =>
              have hgl' : (a0 :: a1 :: tail).getLast? = some ak := hgl
              rw [hgl', Option.map_some, Option.some.injEq] at hlast
              have hak_eq : ak = m a0 := by
                have := congrArg m hlast
                simpa [hm.1] using this
              have hmem_ak : m a0 ∈ expandAlt m (a1 :: tail) :=
                (mem_expandAlt_iff m (m a0) (a1 :: tail)).mpr ⟨ak, getLast?_mem hgl, Or.inl hak_eq.symm⟩
              simp only [expandAlt, List.nodup_cons] at hnd
              exact hnd.2.1 hmem_ak

/-- **Kotzig Lemma K1 (`kotzig_K1`):** under a unique perfect matching, if `y ∈ R_simple(x)`,
`z ∉ R_simple(x)`, `G.adj y z = true`, and `z ≠ m y`, then `m z ∈ R_simple(x)`. -/
theorem kotzig_K1 {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) (hm : IsUniquePM G m)
    {x y z : Fin n} (hy : y ∈ enumR G m x) (hz_not : z ∉ enumR G m x)
    (hadj : G.adj y z = true) (hne : z ≠ m y) :
    m z ∈ enumR G m x := by
  obtain ⟨P, hhd, hlast, hedg, hnd⟩ := (mem_enumR_iff G m hm.1 x y).mp hy
  by_cases hz_exp : z ∈ expandAlt m P
  · obtain ⟨a, ha, hza⟩ := (mem_expandAlt_iff m z P).mp hz_exp
    obtain ⟨P₁, P₂, hP⟩ := list_split_at_mem P a ha
    subst hP
    rcases hza with rfl | rfl
    · have hP₂_ne : P₂ ≠ [] := fun hnil => by
        subst hnil; rw [getLast?_eq_some_of_append] at hlast
        simp only [Option.map_some, Option.some.injEq] at hlast
        exact hne (by have := congrArg m hlast; simpa [hm.1.1] using this)
      refine absurd ?_ (unique_pm_absurd_cycle hm (C := z :: P₂))
      refine ⟨by cases P₂ <;> simp_all, (List.nodup_append.mp (expandAlt_append m P₁ (z :: P₂) ▸ hnd)).2.1,
        altEdges_suffix G m P₁ (z :: P₂) hedg, ?_⟩
      cases hgl : (z :: P₂).getLast? with
      | none => cases P₂ <;> simp at hgl
      | some ak =>
          have hglP : (P₁ ++ z :: P₂).getLast? = some ak :=
            (getLast?_append_right P₁ (z :: P₂) (by simp)).trans hgl
          rw [hglP, Option.map_some, Option.some.injEq] at hlast
          simpa [hlast] using (G.symm y z).symm ▸ hadj
    · have hP_pref : (P₁ ++ [a]) ++ P₂ = P₁ ++ a :: P₂ := by simp [List.append_assoc]
      have hhd_pref : (P₁ ++ [a]).head? = some x :=
        ((head?_append_left (P₁ ++ [a]) P₂ (by simp)).symm.trans (by rw [hP_pref, hhd]))
      have hedg_pref := altEdges_dropLast_prefix G m (P₁ ++ [a]) P₂ (by simp) (hP_pref ▸ hedg)
      have hnd_pref := (List.nodup_append.mp (expandAlt_append m (P₁ ++ [a]) P₂ ▸ (hP_pref ▸ hnd))).1
      exact absurd ((mem_enumR_iff G m hm.1 x (m a)).mpr
        ⟨P₁ ++ [a], hhd_pref, by rw [getLast?_eq_some_of_append]; rfl, hedg_pref, hnd_pref⟩) hz_not
  · have hhd' : (P ++ [z]).head? = some x := (head?_append_left P [z] (by cases P <;> simp_all)).trans hhd
    have hedg' := altEdges_append G m P [z] hedg rfl (fun _ b ha hb => by
      simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
      rw [ha, Option.map_some, Option.some.injEq] at hlast; exact hlast ▸ hadj)
    have hnd' := nodup_expandAlt_append_disj hm.1.1 hnd
      (show (expandAlt m [z]).Nodup from
        List.nodup_cons.mpr ⟨by simp [expandAlt, (hm.1.2.1 z).symm], nodup_singleton _⟩)
      (fun b hb h => hz_exp (List.mem_singleton.mp hb ▸ h))
    exact (mem_enumR_iff G m hm.1 x (m z)).mpr
      ⟨P ++ [z], hhd', by rw [getLast?_eq_some_of_append]; rfl, hedg', hnd'⟩

private theorem kotzig_K2_aux {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsUniquePM G m) {x z v : Fin n} (hzx : z ≠ x) (hz_not : z ∉ enumR G m x)
    {P : List (Fin n)} (hPhd : P.head? = some x) (hPlast : P.getLast? = some z)
    (hPedg : altEdges G m P = true) (hPnd : (expandAlt m P).Nodup) :
    ∀ (tail Q_mid : List (Fin n)) (cur : Fin n),
      (z :: Q_mid).getLast? = some cur → altEdges G m ((z :: Q_mid) ++ tail) = true →
      (expandAlt m ((z :: Q_mid) ++ tail)).Nodup → (∀ b ∈ Q_mid, b ∉ expandAlt m P) →
      ((z :: Q_mid) ++ tail).getLast?.map m = some v → v ∈ enumR G m x ∧ v ≠ m x
  | [], Q_mid, _, _, hedgQ, hndQ, hdisj, hv => by
      rw [List.append_nil] at hedgQ hndQ hv
      cases Q_mid with
      | nil =>
          simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hv; subst hv
          refine ⟨(mem_enumR_iff G m hm.1 x (m z)).mpr ⟨P, hPhd, by simp [hPlast], hPedg, hPnd⟩,
            fun heq => hzx (by have := congrArg m heq; simpa [hm.1.1] using this)⟩
      | cons q1 qs =>
          have hhdPQ := (head?_append_left P (q1 :: qs) (by cases P <;> simp_all)).trans hPhd
          have hlastPQ : (P ++ q1 :: qs).getLast?.map m = some v :=
            (getLast?_append_right P (q1 :: qs) (by simp)).symm ▸ hv
          have hedgPQ := altEdges_append G m P (q1 :: qs) hPedg (altEdges_tail G m z (q1 :: qs) hedgQ)
            (fun a b ha hb => by
              rw [hPlast, Option.some.injEq] at ha; simp only [List.head?_cons, Option.some.injEq] at hb
              subst ha; subst hb; exact ((Bool.and_eq_true _ _).mp hedgQ).1)
          have hnd_tail : (expandAlt m (q1 :: qs)).Nodup := by
            have h := hndQ; rw [expandAlt, List.nodup_cons, List.nodup_cons] at h; exact h.2.2
          have hndPQ := nodup_expandAlt_append_disj hm.1.1 hPnd hnd_tail hdisj
          refine ⟨(mem_enumR_iff G m hm.1 x v).mpr ⟨P ++ q1 :: qs, hhdPQ, hlastPQ, hedgPQ, hndPQ⟩, fun hvmx => ?_⟩
          subst hvmx
          cases hgl : (z :: q1 :: qs).getLast? with
          | none => simp at hgl
          | some qlast =>
              rw [hgl, Option.map_some, Option.some.injEq] at hv
              have hqx : qlast = x := by have := congrArg m hv; simpa [hm.1.1] using this
              have hxQ : x ∈ q1 :: qs := hqx ▸ getLast?_mem (by simpa [List.getLast?_cons_cons] using hgl)
              have hxP : x ∈ expandAlt m P := by
                cases P with | nil => cases hPhd | cons p0 _ =>
                  simp only [List.head?_cons, Option.some.injEq] at hPhd; subst hPhd; simp [expandAlt]
              exact hdisj x hxQ hxP
  | b :: rest, Q_mid, cur, hcur, hedgQ, hndQ, hdisj, hv => by
      by_cases hb_exp : b ∈ expandAlt m P
      · obtain ⟨a, ha, hba⟩ := (mem_expandAlt_iff m b P).mp hb_exp
        obtain ⟨P₁, P₂, hP⟩ := list_split_at_mem P a ha
        have hP₂_ne : P₂ ≠ [] := fun hnil => by
          subst hnil
          have ha_eq : a = z := Option.some.inj ((getLast?_eq_some_of_append P₁ a).symm.trans (hP ▸ hPlast))
          have hdj := (List.nodup_append.mp (expandAlt_append m (z :: Q_mid) (b :: rest) ▸ hndQ)).2.2
          have hb_right : b ∈ expandAlt m (b :: rest) := by simp [expandAlt]
          rcases hba with h1 | h2
          · have hbz : b = z := h1.trans ha_eq
            rw [← hbz] at hdj; exact hdj b (by simp [expandAlt]) b hb_right rfl
          · exact hdj (m z) (by simp [expandAlt]) b hb_right (by rw [h2, ha_eq])
        have hlink_cur_b := altEdges_link_of_append G m (z :: Q_mid) (b :: rest) cur b hcur rfl hedgQ
        have hedg_Qpref := altEdges_dropLast_prefix G m (z :: Q_mid) (b :: rest) (by simp) hedgQ
        have hnd_Qpref := (List.nodup_append.mp (expandAlt_append m (z :: Q_mid) (b :: rest) ▸ hndQ)).1
        rcases hba with rfl | rfl
        · have hC_edg : altEdges G m ((b :: P₂) ++ Q_mid) = true :=
            altEdges_append G m (b :: P₂) Q_mid (altEdges_suffix G m P₁ (b :: P₂) (hP ▸ hPedg))
              (altEdges_tail G m z Q_mid hedg_Qpref) (fun u w hu hw => by
                have huz : (b :: P₂).getLast? = some z :=
                  (getLast?_append_right P₁ (b :: P₂) (by simp)).symm.trans (hP ▸ hPlast)
                rw [huz, Option.some.injEq] at hu; subst hu
                cases Q_mid with | nil => cases hw | cons q1 qs =>
                  simp only [List.head?_cons, Option.some.injEq] at hw; subst hw
                  exact ((Bool.and_eq_true _ _).mp hedg_Qpref).1)
          have hnd_Qm : (expandAlt m Q_mid).Nodup := by
            have hq := hnd_Qpref; rw [expandAlt, List.nodup_cons, List.nodup_cons] at hq; exact hq.2.2
          have hC_nd := nodup_expandAlt_append_disj hm.1.1
            (List.nodup_append.mp (expandAlt_append m P₁ (b :: P₂) ▸ (hP ▸ hPnd))).2.1 hnd_Qm
            (fun q hq hu => hdisj q hq (by rw [hP, expandAlt_append]; exact List.mem_append.mpr (Or.inr hu)))
          have hglC : ((b :: P₂) ++ Q_mid).getLast? = some cur := by
            cases Q_mid with
            | nil =>
                rw [List.append_nil, ← show z = cur by simpa using hcur]
                exact (getLast?_append_right P₁ (b :: P₂) (by simp)).symm.trans (hP ▸ hPlast)
            | cons q1 qs => rw [getLast?_append_right (b :: P₂) (q1 :: qs) (by simp)]; exact hcur
          have hC_close : match ((b :: P₂) ++ Q_mid).head?, ((b :: P₂) ++ Q_mid).getLast? with
              | some a0, some ak => G.adj (m ak) a0 = true | _, _ => false := by
            rw [head?_append_left (b :: P₂) Q_mid (by simp), hglC]; exact hlink_cur_b
          exact False.elim (unique_pm_absurd_cycle hm ⟨by cases P₂ <;> simp_all [List.length_append],
            hC_nd, hC_edg, hC_close⟩)
        · have hP_pref : (P₁ ++ [a]) ++ P₂ = P := by simp [hP, List.append_assoc]
          have hhdP' : ((P₁ ++ [a]) ++ ((z :: Q_mid).map m).reverse).head? = some x :=
            (head?_append_left (P₁ ++ [a]) _ (by simp)).trans
              ((head?_append_left (P₁ ++ [a]) P₂ (by simp)).symm.trans (by rw [hP_pref, hPhd]))
          have hlastP' : ((P₁ ++ [a]) ++ ((z :: Q_mid).map m).reverse).getLast?.map m = some z := by
            rw [getLast?_append_right (P₁ ++ [a]) _ (by simp [List.map_cons, List.reverse_cons]),
                List.map_cons, List.reverse_cons, getLast?_eq_some_of_append]; simp [hm.1.1]
          have hQ_rev_hd : ((z :: Q_mid).map m).reverse.head? = some (m cur) :=
            (List.head?_reverse (l := (z :: Q_mid).map m)).trans (by rw [List.getLast?_map, hcur]; rfl)
          have hedgP' := altEdges_append G m (P₁ ++ [a]) ((z :: Q_mid).map m).reverse
            (altEdges_dropLast_prefix G m (P₁ ++ [a]) P₂ (by simp) (hP_pref.symm ▸ hPedg))
            (altEdges_rev_map G m hm.1.1 (z :: Q_mid) hedg_Qpref) (fun u w hu hw => by
              rw [getLast?_eq_some_of_append, Option.some.injEq] at hu; rw [hQ_rev_hd, Option.some.injEq] at hw
              subst hu; subst hw; exact (G.symm (m cur) (m a)).symm ▸ hlink_cur_b)
          have hndP₁ := (List.nodup_append.mp (expandAlt_append m (P₁ ++ [a]) P₂ ▸ (hP_pref.symm ▸ hPnd))).1
          have hnd_Qrev := expandAlt_nodup_rev_map m hm.1.1 (z :: Q_mid) hnd_Qpref
          have hndP' : (expandAlt m ((P₁ ++ [a]) ++ ((z :: Q_mid).map m).reverse)).Nodup := by
            rw [expandAlt_append]
            refine List.nodup_append.mpr ⟨hndP₁, hnd_Qrev, fun u hu w hw heq => ?_⟩
            subst heq
            obtain ⟨c, hc, hcu⟩ := (mem_expandAlt_iff m u ((z :: Q_mid).map m).reverse).mp hw
            obtain ⟨d, hd, hcd⟩ := List.mem_map.mp (List.mem_reverse.mp hc); subst hcd
            have hd_mem : d ∈ expandAlt m (P₁ ++ [a]) := by
              rcases hcu with h1 | h2
              · rw [h1] at hu; simpa [hm.1.1 d] using expandAlt_closed_m m hm.1.1 (P₁ ++ [a]) hu
              · rw [hm.1.1 d] at h2; exact h2 ▸ hu
            rcases List.mem_cons.mp hd with hdz | hd_mid
            · have hgl2 := (getLast?_append_right (P₁ ++ [a]) P₂ hP₂_ne).symm.trans (hP_pref ▸ hPlast)
              have hz_P₂ := (mem_expandAlt_iff m z P₂).mpr ⟨z, getLast?_mem hgl2, Or.inl rfl⟩
              exact (List.nodup_append.mp (expandAlt_append m (P₁ ++ [a]) P₂ ▸ (hP_pref.symm ▸ hPnd))).2.2
                z (hdz ▸ hd_mem) z hz_P₂ rfl
            · exact hdisj d hd_mid (by rw [← hP_pref, expandAlt_append]; exact List.mem_append.mpr (Or.inl hd_mem))
          exact absurd ((mem_enumR_iff G m hm.1 x z).mpr
            ⟨(P₁ ++ [a]) ++ ((z :: Q_mid).map m).reverse, hhdP', hlastP', hedgP', hndP'⟩) hz_not
      · have hassoc : (z :: (Q_mid ++ [b])) ++ rest = (z :: Q_mid) ++ (b :: rest) := by simp [List.append_assoc]
        have hdisj' : ∀ u ∈ Q_mid ++ [b], u ∉ expandAlt m P := fun u hu =>
          (List.mem_append.mp hu).elim (hdisj u) (fun h => by rw [List.mem_singleton] at h; exact h ▸ hb_exp)
        exact kotzig_K2_aux G m hm hzx hz_not hPhd hPlast hPedg hPnd rest (Q_mid ++ [b]) b
          (by simpa [List.cons_append] using getLast?_eq_some_of_append (z :: Q_mid) b)
          (hassoc ▸ hedgQ) (hassoc ▸ hndQ) hdisj' (hassoc ▸ hv)

/-- **Kotzig Lemma K2 (`kotzig_K2`):** under a unique perfect matching, if `z ≠ x`, `z ∉ R_simple(x)`,
and `m z ∈ R_simple(x)`, then `R_simple(z)` is strictly smaller than `R_simple(x)`. -/
theorem kotzig_K2 {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) (hm : IsUniquePM G m)
    {x z : Fin n} (hzx : z ≠ x) (hz_not : z ∉ enumR G m x) (hmz : m z ∈ enumR G m x) :
    (enumR G m z).length < (enumR G m x).length := by
  obtain ⟨P, hPhd, hPlast, hPedg, hPnd⟩ := (mem_enumR_iff G m hm.1 x (m z)).mp hmz
  have hPz : P.getLast? = some z := by
    cases hgl : P.getLast? with
    | none => simp [hgl] at hPlast
    | some pk =>
        rw [hgl, Option.map_some, Option.some.injEq] at hPlast
        have := congrArg m hPlast
        simpa [hm.1.1] using this
  have hsub : ∀ v ∈ enumR G m z, v ∈ enumR G m x ∧ v ≠ m x := fun v hv => by
    obtain ⟨Q, hQhd, hQlast, hQedg, hQnd⟩ := (mem_enumR_iff G m hm.1 z v).mp hv
    cases Q with
    | nil => cases hQhd
    | cons q0 tail =>
        simp only [List.head?_cons, Option.some.injEq] at hQhd; subst hQhd
        exact kotzig_K2_aux G m hm hzx hz_not hPhd hPz hPedg hPnd tail [] q0 rfl hQedg hQnd
          (fun _ h => nomatch h) hQlast
  have hmx := (mx_mem_enumR_and_x_not_mem G m hm.1 x).1
  have hle := length_le_of_nodup_subset
    (List.nodup_cons.mpr ⟨fun h => (hsub (m x) h).2 rfl, nodup_dedupList _⟩)
    (fun v hv => (List.mem_cons.mp hv).elim (fun r => r ▸ hmx) (fun hv' => (hsub v hv').1))
  simp only [List.length_cons] at hle; omega

/-- Deletes the single undirected edge `{u, v}` from a `FinGraph n`. -/
def FinGraph.eraseEdge {n : Nat} (G : FinGraph n) (u v : Fin n) : FinGraph n where
  adj a b := G.adj a b && !((decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u)))
  symm a b := by
    rw [G.symm a b, show ((decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u))) =
        ((decide (b = u) && decide (a = v)) || (decide (b = v) && decide (a = u))) by
      cases decide (a = u) <;> cases decide (b = v) <;> cases decide (a = v) <;> cases decide (b = u) <;> rfl]
  loopless a := by simp [G.loopless a]

/-- An edge `{u, v}` is a bridge of `G` iff deleting it leaves no walk between `u` and `v`. -/
def IsBridge {n : Nat} (G : FinGraph n) (u v : Fin n) : Prop :=
  G.adj u v = true ∧ ¬ Nonempty (CGraph.Walk (G.eraseEdge u v).toCGraph u v)

private theorem min_enumR_exists {n : Nat} (G : FinGraph n) (m : Fin n → Fin n) (hn : 0 < n) :
    ∃ x : Fin n, ∀ z : Fin n, (enumR G m x).length ≤ (enumR G m z).length := by
  have hne : ∀ (l : List (Fin n)), l ≠ [] →
      ∃ x ∈ l, ∀ z ∈ l, (enumR G m x).length ≤ (enumR G m z).length := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
        intro _
        cases as with
        | nil =>
            exact ⟨a, List.mem_cons_self, fun z hz => by
              rw [List.mem_singleton] at hz; subst hz; exact Nat.le_refl _⟩
        | cons b bs =>
            obtain ⟨y, hy, hymin⟩ := ih (by simp)
            by_cases hle : (enumR G m a).length ≤ (enumR G m y).length
            · exact ⟨a, List.mem_cons_self, fun z hz => (List.mem_cons.mp hz).elim
                (fun h => h ▸ Nat.le_refl _) (fun hz' => Nat.le_trans hle (hymin z hz'))⟩
            · exact ⟨y, List.mem_cons_of_mem _ hy, fun z hz => (List.mem_cons.mp hz).elim
                (fun h => by subst h; omega) (fun hz' => hymin z hz')⟩
  obtain ⟨x, _, hmin⟩ := hne (List.finRange n) (fun h => by
    have hlen := congrArg List.length h; simp at hlen; omega)
  exact ⟨x, fun z => hmin z (List.mem_finRange z)⟩

/-- **Kotzig's Bridge Theorem (`kotzig_unique_pm_has_bridge`):**
Every non-empty finite graph with a unique perfect matching `m` contains a bridge in `m`. -/
theorem kotzig_unique_pm_has_bridge {n : Nat} (G : FinGraph n) (m : Fin n → Fin n)
    (hm : IsUniquePM G m) (hn : 0 < n) :
    ∃ x : Fin n, IsBridge G x (m x) := by
  obtain ⟨x, hmin⟩ := min_enumR_exists G m hn
  refine ⟨x, hm.1.2.2 x, fun ⟨w⟩ => ?_⟩
  let W : Fin n → Bool := fun v => !(decide (v ∈ enumR G m x))
  have hx_not := (mx_mem_enumR_and_x_not_mem G m hm.1 x).2
  have hmx_mem := (mx_mem_enumR_and_x_not_mem G m hm.1 x).1
  obtain ⟨z, _, y, _, hWz, hWy, hadj'⟩ := CGraph.walk_cross_cut (G.eraseEdge x (m x)).toCGraph W w
    (by simp [W, hx_not]) (by simp [W, hmx_mem])
  have hz_not : z ∉ enumR G m x := by simpa [W] using hWz
  have hy_mem : y ∈ enumR G m x := by simpa [W] using hWy
  dsimp only [FinGraph.toCGraph, FinGraph.eraseEdge] at hadj'
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hadj'
  have hadj_yz : G.adj y z = true := G.symm z y ▸ hadj'.1
  have hne_pair : ¬((z = x ∧ y = m x) ∨ (z = m x ∧ y = x)) := by
    simpa [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] using hadj'.2
  by_cases hzmy : z = m y
  · have hzx : z ≠ x := fun hzx => hne_pair (Or.inl ⟨hzx, by rw [← hzx, hzmy, hm.1.1 y]⟩)
    exact Nat.not_lt_of_ge (hmin z) (kotzig_K2 G m hm hzx hz_not (by rw [hzmy, hm.1.1 y]; exact hy_mem))
  · have hzx : z ≠ x := fun hzx => by
      subst hzx
      obtain ⟨P, hPhd, hPlast, hPedg, hPnd⟩ := (mem_enumR_iff G m hm.1 z y).mp hy_mem
      have hP_ge2 : 2 ≤ P.length := by
        cases P with | nil => cases hPhd | cons p0 ps => cases ps with
          | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hPhd
              simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hPlast
              exact absurd (by rw [← hPhd, ← hPlast, hm.1.1 p0]) hzmy
          | cons _ _ => simp
      refine unique_pm_absurd_cycle hm ⟨hP_ge2, hPnd, hPedg, ?_⟩
      cases hP_hd : P.head? with
      | none => simp [hP_hd] at hPhd
      | some a0 => cases hP_gl : P.getLast? with
          | none => simp [hP_gl] at hPlast
          | some ak =>
              dsimp only
              rw [hP_hd, Option.some.injEq] at hPhd
              rw [hP_gl, Option.map_some, Option.some.injEq] at hPlast
              rw [hPhd, hPlast]; exact hadj_yz
    exact Nat.not_lt_of_ge (hmin z) (kotzig_K2 G m hm hzx hz_not (kotzig_K1 G m hm hy_mem hz_not hadj_yz hzmy))

end PNP.Hughes06

