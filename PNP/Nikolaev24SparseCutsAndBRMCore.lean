/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Nikolaev24CutPolytopeAdjacencyCore

/-!
# Trees, Almost Trees `(k)`, and Binary Representation Matrix Colorings (Nikolaev 2024, Section 4)

This zero-`Mathlib` (`ℚ`-rational) module formalizes the core structural and coloring results of
Section 4 of Andrei V. Nikolaev, *"On 1-skeleton of the cut polytopes"*, *MOTOR 2024*, Springer
LNCS 14766, `doi:10.1007/978-3-031-62792-7_10` (`arXiv:2402.13591v1`):

1. **Forest Euler Relation, Tree Edge Removal, and Trees (`Section 1`):**
   Exact Euler identity `compCount F + F.edgeCount = n`, repaired tree edge-deletion component
   count `k + 1` (fixing the published `k - 1` typo), forest bipartiteness and prescribed-cut
   realization, **Theorem 3** (`CUT(T) = [0, 1]^{|V|-1}` with Hamming-1 adjacency), guarded
   **Corollary 2** (`|V| ≥ 2`: `d = |V| - 1`, `ω = 2`), and the universal upper bound
   `d(CUT(G)) ≤ |V| - 1`.
2. **2-Connected Subgraphs, Almost Trees `(k)`, and Repaired Lemmas 1–2 (`Section 2`):**
   Explicit vertex-set subgraphs, 2-connectivity, biconnected components (`IsBlock`), subtraction-free
   cyclomatic monotonicity, `IsAlmostTree G k`, and a self-contained proof via minimal spanning
   subtrees `B = T₁* ∪ T₂* ∪ δ(S)` that `|δ(X Δ Y)| ≤ k + 1` for every `almost tree (k)`
   (**Lemma 1** for `k = 1`, **Lemma 2** for `k = 2`).
3. **Diameter Lower Bounds and `BRM` / `BRM*` Colorings (`Section 3`):**
   **Theorem 4** (cacti / `almost tree (1)`: `⌊|V|/2⌋ ≤ d ≤ |V| - 1`), sharpened **Theorem 6**
   (`almost tree (2)`: `⌊|V|/3⌋ ≤ ⌈(|V|-1)/3⌉ ≤ d ≤ |V| - 1`), exact `|E| × ⌈log₂(|E|+1)⌉` `BRM`
   coloring for **Theorem 5** (`|E| ≥ 1`, tight at `|E| = 2^r`), and exact `|E| × (⌈log₂ |E|⌉ + 1)`
   odd-weight `BRM*` coloring for **Theorem 7** (`|E| ≥ 1`).
-/

set_option autoImplicit false

namespace PNP.Nikolaev24SparseCutsAndBRMCore

open PNP.ErmelWalter18OrderedParityCore
open PNP.Nikolaev24CutPolytopeAdjacencyCore

/-! ## Section 1: Forest Euler Relation, Tree Edge Removal, and Trees (Theorem 3 & Corollary 2) -/

/-- Complementary predicate partition for `List.countP`. -/
theorem list_countP_compl {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.countP_cons, List.length_cons]; cases p a <;> simp <;> omega

/-- Extract a simple (`Nodup`) walk witnessing any `Reachable G u v`. -/
theorem reachable_to_nodup_walk {n : Nat} {G : FinGraph n} {u v : Fin n} (h : Reachable G u v) :
    ∃ p : List (Fin n), IsWalk G p ∧ p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v := by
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
  exact ⟨p, hpw, hpnd, hph.trans hh, hpl.trans hl⟩

/-- The empty (edgeless) graph on `Fin n`. -/
def emptyGraph (n : Nat) : FinGraph n where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

/-- Add the undirected edge `{a, b}` (`a ≠ b`) to `G`. -/
def addEdge {n : Nat} (G : FinGraph n) (a b : Fin n) (hab : a ≠ b) : FinGraph n where
  adj u v := G.adj u v || sameUnorderedEdge u v a b
  symm u v := by rw [G.symm u v, sameUnorderedEdge_symm]
  loopless v := by
    rw [G.loopless v]; simp only [sameUnorderedEdge, Bool.false_or, decide_eq_false_iff_not]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl

/-- Symmetry of `addEdge` in its endpoints. -/
theorem addEdge_comm {n : Nat} (G : FinGraph n) (a b : Fin n) (hab : a ≠ b) :
    addEdge G a b hab = addEdge G b a (Ne.symm hab) :=
  FinGraph.ext fun u v => by simp only [addEdge, sameUnorderedEdge_comm]

/-- `G` is a spanning subgraph of `addEdge G a b hab`. -/
theorem isSubgraph_addEdge {n : Nat} (G : FinGraph n) (a b : Fin n) (hab : a ≠ b) :
    G.IsSubgraph (addEdge G a b hab) := fun _ _ h => by simp [addEdge, h]

/-- Adding back a deleted edge that belonged to `G` recovers `G`. -/
theorem addEdge_delEdge {n : Nat} (G : FinGraph n) {a b : Fin n}
    (h : G.adj a b = true) (hab : a ≠ b) : addEdge (G.delEdge a b) a b hab = G := by
  apply FinGraph.ext; intro u v; simp only [addEdge, FinGraph.delEdge]
  cases hs : sameUnorderedEdge u v a b
  · simp
  · simp only [Bool.not_true, Bool.and_false, Bool.false_or]
    simp only [sameUnorderedEdge, decide_eq_true_eq] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.symm
    · rw [G.symm]; exact h.symm

/-- `emptyGraph n` has `0` edges. -/
@[simp] theorem emptyGraph_edgeCount (n : Nat) : (emptyGraph n).edgeCount = 0 := by
  rw [FinGraph.edgeCount_eq_countP]; exact list_countP_false _

/-- `compCount (emptyGraph n) = n`. -/
theorem compCount_emptyGraph (n : Nat) : compCount (emptyGraph n) = n := by
  have hall : ∀ v : Fin n, isCompRep (emptyGraph n) v = true := fun v =>
    (isCompRep_eq_true_iff _ v).mpr fun u huv => by
      cases huv with | refl => exact Nat.le_refl _ | step h _ => simp [emptyGraph] at h
  unfold compCount; rw [list_countP_congr_eq fun v _ => hall v, list_countP_true, List.length_finRange]

/-- Reachability after adding one edge `{a, b}`. -/
theorem reachable_addEdge_iff {n : Nat} (G : FinGraph n) {a b : Fin n} (hab : a ≠ b) (u v : Fin n) :
    Reachable (addEdge G a b hab) u v ↔
      Reachable G u v ∨ (Reachable G u a ∧ Reachable G b v) ∨ (Reachable G u b ∧ Reachable G a v) := by
  constructor
  · intro h; induction h with
    | refl x => exact Or.inl (Reachable.refl x)
    | step hadj _ ih =>
      simp only [addEdge, sameUnorderedEdge, Bool.or_eq_true, decide_eq_true_eq] at hadj
      rcases hadj with hg | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Reachable.step hg h1)
        · exact Or.inr (Or.inl ⟨Reachable.step hg h1, h2⟩)
        · exact Or.inr (Or.inr ⟨Reachable.step hg h1, h2⟩)
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, h1⟩)
        · exact Or.inr (Or.inl ⟨Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨Reachable.refl _, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨Reachable.refl _, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono (isSubgraph_addEdge G a b hab)
    · exact (h1.mono (isSubgraph_addEdge G a b hab)).trans
        (Reachable.step (by simp [addEdge, sameUnorderedEdge]) (h2.mono (isSubgraph_addEdge G a b hab)))
    · exact (h1.mono (isSubgraph_addEdge G a b hab)).trans
        (Reachable.step (by simp [addEdge, sameUnorderedEdge]) (h2.mono (isSubgraph_addEdge G a b hab)))

private theorem compCount_addEdge_lt {n : Nat} (G : FinGraph n) {a b ra rb : Fin n}
    (hab : a ≠ b) (hra_a : Reachable G ra a) (hrb : isCompRep G rb = true)
    (hrb_b : Reachable G rb b) (hlt : ra.val < rb.val) :
    compCount (addEdge G a b hab) + 1 = compCount G := by
  unfold compCount; symm
  refine list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange rb) ?_ hrb ?_
  · cases h : isCompRep (addEdge G a b hab) rb; · rfl
    · exfalso
      have hr := (reachable_addEdge_iff G hab ra rb).mpr (Or.inr (Or.inl ⟨hra_a, hrb_b.symm⟩))
      have hle := (isCompRep_eq_true_iff _ rb).mp h ra hr; omega
  · intro y _ hyrb
    apply Bool.eq_iff_iff.mpr; rw [isCompRep_eq_true_iff, isCompRep_eq_true_iff]
    refine ⟨fun h u huy => h u (huy.mono (isSubgraph_addEdge G a b hab)), fun hy u huy => ?_⟩
    rcases (reachable_addEdge_iff G hab u y).mp huy with hg | ⟨_, hby⟩ | ⟨hub, hay⟩
    · exact hy u hg
    · have hrby := hrb_b.trans hby
      exact absurd (Fin.ext (Nat.le_antisymm (hy rb hrby)
        ((isCompRep_eq_true_iff G rb).mp hrb y hrby.symm))) hyrb
    · have h1 := hy ra (hra_a.trans hay)
      have h2 := (isCompRep_eq_true_iff G rb).mp hrb u (hrb_b.trans hub.symm).symm; omega

/-- Adding an edge between two distinct components decreases `compCount` by `1`. -/
theorem compCount_addEdge_of_not_reachable {n : Nat} (G : FinGraph n) {a b : Fin n} (hab : a ≠ b)
    (hnot : ¬ Reachable G a b) : compCount (addEdge G a b hab) + 1 = compCount G := by
  obtain ⟨ra, hra, hra_a, _⟩ := exists_compRep G a; obtain ⟨rb, hrb, hrb_b, _⟩ := exists_compRep G b
  have hrne : ra ≠ rb := fun h => hnot (hra_a.symm.trans (h ▸ hrb_b))
  by_cases hlt : ra.val < rb.val
  · exact compCount_addEdge_lt G hab hra_a hrb hrb_b hlt
  · have hlt' : rb.val < ra.val := by have : ra.val ≠ rb.val := fun h => hrne (Fin.ext h); omega
    rw [addEdge_comm G a b hab]; exact compCount_addEdge_lt G (Ne.symm hab) hrb_b hra hra_a hlt'

/-- Adding a non-existing edge increases `edgeCount` by `1`. -/
theorem edgeCount_addEdge {n : Nat} (G : FinGraph n) {a b : Fin n}
    (hab : a ≠ b) (hnot : G.adj a b = false) : (addEdge G a b hab).edgeCount = G.edgeCount + 1 := by
  have h1 : (addEdge G a b hab).adj a b = true := by simp [addEdge, sameUnorderedEdge]
  have hdel : (addEdge G a b hab).delEdge a b = G := FinGraph.ext fun u v => by
    simp only [FinGraph.delEdge, addEdge]; cases hs : sameUnorderedEdge u v a b
    · simp
    · simp only [Bool.not_true, Bool.and_false]; simp only [sameUnorderedEdge, decide_eq_true_eq] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · exact hnot.symm
      · rw [G.symm]; exact hnot.symm
  have hcnt := (addEdge G a b hab).edgeCount_delEdge h1; rw [hdel] at hcnt; exact hcnt.symm

/-- Exact Euler identity for every forest: `compCount F + F.edgeCount = n`. -/
theorem forest_compCount_add_edgeCount {n : Nat} (G : FinGraph n) (hf : IsForest G) :
    compCount G + G.edgeCount = n := by
  suffices ∀ (m : Nat) (F : FinGraph n), F.edgeCount = m → IsForest F →
      compCount F + F.edgeCount = n from this G.edgeCount G rfl hf
  intro m; induction m with
  | zero =>
    intro F hm _
    have hempty : F = emptyGraph n := FinGraph.ext fun u v => by
      cases hadj : F.adj u v; · rfl
      · obtain ⟨i, _⟩ := F.exists_edgeIdx_symm hadj; exact absurd i.isLt (by omega)
    rw [hempty, compCount_emptyGraph, emptyGraph_edgeCount]; exact Nat.add_zero n
  | succ m ih =>
    intro F hm hfF
    let e := F.edgeAt ⟨0, by omega⟩; have hspec := F.edgeAt_spec ⟨0, by omega⟩; have hab := F.adj_ne hspec.2
    let F' := F.delEdge e.1 e.2; have hdel : F'.edgeCount + 1 = F.edgeCount := F.edgeCount_delEdge hspec.2
    have hcc := compCount_addEdge_of_not_reachable F' hab (hfF e.1 e.2 hspec.2)
    rw [addEdge_delEdge F hspec.2 hab] at hcc
    have hih := ih F' (by omega) (hfF.of_isSubgraph (F.delEdge_isSubgraph e.1 e.2)); omega

/-- Every tree on `n` vertices satisfies `T.edgeCount + 1 = n`. -/
theorem tree_edgeCount_add_one {n : Nat} {T : FinGraph n} (ht : IsTree T) : T.edgeCount + 1 = n := by
  have h1 := (isConnected_iff_compCount_eq_one T).mp ht.1
  have h2 := forest_compCount_add_edgeCount T ht.2; omega

/-- Removing `k` edges from a tree yields **exactly `k + 1` connected components**
(repairing the published `k - 1` typo in Nikolaev 2024, Section 4.1). -/
theorem tree_remove_edges_compCount {n : Nat} {T F : FinGraph n}
    (ht : IsTree T) (hsub : F.IsSubgraph T) {k : Nat} (hk : F.edgeCount + k = T.edgeCount) :
    compCount F = k + 1 := by
  have h1 := forest_compCount_add_edgeCount F (ht.2.of_isSubgraph hsub)
  have h2 := tree_edgeCount_add_one ht; omega

/-- Any forest `F` realizes any prescribed symmetric Boolean crossing pattern `b` on its edges. -/
theorem forest_exists_cut_matching {n : Nat} (F : FinGraph n) (hf : IsForest F)
    (b : Fin n → Fin n → Bool) (hbsym : ∀ u v, b u v = b v u) :
    ∃ S : Fin n → Bool, ∀ u v, F.adj u v = true → xor (S u) (S v) = b u v := by
  suffices ∀ (m : Nat) (H : FinGraph n), H.edgeCount = m → IsForest H →
      ∃ S : Fin n → Bool, ∀ u v, H.adj u v = true → xor (S u) (S v) = b u v from
    this F.edgeCount F rfl hf
  intro m; induction m with
  | zero =>
    intro H hm _
    exact ⟨fun _ => false, fun u v huv => by
      obtain ⟨i, _⟩ := H.exists_edgeIdx_symm huv; exact absurd i.isLt (by omega)⟩
  | succ m ih =>
    intro H hm hfH
    let e := H.edgeAt ⟨0, by omega⟩; have hspec := H.edgeAt_spec ⟨0, by omega⟩
    let H' := H.delEdge e.1 e.2
    have hdel : H'.edgeCount + 1 = H.edgeCount := H.edgeCount_delEdge hspec.2
    obtain ⟨S', hS'⟩ := ih H' (by omega) (hfH.of_isSubgraph (H.delEdge_isSubgraph e.1 e.2))
    let flip : Bool := xor (xor (S' e.1) (S' e.2)) (b e.1 e.2)
    let S : Fin n → Bool := fun x => if reachBool H' e.2 x then xor (S' x) flip else S' x
    have he1 : reachBool H' e.2 e.1 = false := by
      cases h : reachBool H' e.2 e.1
      · rfl
      · exact absurd ((reachBool_eq_true_iff H' e.2 e.1).mp h).symm (hfH e.1 e.2 hspec.2)
    have he2 : reachBool H' e.2 e.2 = true := (reachBool_eq_true_iff H' e.2 e.2).mpr (Reachable.refl e.2)
    refine ⟨S, fun u v huv => ?_⟩
    cases hs : sameUnorderedEdge u v e.1 e.2
    · have huv' : H'.adj u v = true := by simp [H', FinGraph.delEdge, huv, hs]
      have hsame : reachBool H' e.2 u = reachBool H' e.2 v := Bool.eq_iff_iff.mpr <| by
        rw [reachBool_eq_true_iff, reachBool_eq_true_iff]
        exact ⟨fun h => h.trans (Reachable.step huv' (Reachable.refl v)),
               fun h => h.trans (Reachable.step (H'.symm u v ▸ huv') (Reachable.refl u))⟩
      simp only [S, hsame]; cases reachBool H' e.2 v
      · exact hS' u v huv'
      · rw [← hS' u v huv']; cases S' u <;> cases S' v <;> cases flip <;> rfl
    · simp only [sameUnorderedEdge, decide_eq_true_eq] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [S, he1, he2, Bool.false_eq_true, ↓reduceIte, flip]
        cases S' e.1 <;> cases S' e.2 <;> cases b e.1 e.2 <;> rfl
      · simp only [S, he1, he2, Bool.false_eq_true, ↓reduceIte, flip]; rw [hbsym e.2 e.1]
        cases S' e.1 <;> cases S' e.2 <;> cases b e.1 e.2 <;> rfl

/-- Every forest is bipartite (every edge crosses some cut `S`). -/
theorem forest_bipartite {n : Nat} (F : FinGraph n) (hf : IsForest F) :
    ∃ S : Fin n → Bool, ∀ u v, F.adj u v = true → S u ≠ S v := by
  obtain ⟨S, hS⟩ := forest_exists_cut_matching F hf (fun _ _ => true) (fun _ _ => rfl)
  exact ⟨S, fun u v huv heq => by have h := hS u v huv; rw [heq] at h; cases S v <;> simp at h⟩

/-- Every point in `[0, 1]^d` lies in the convex hull of `{0, 1}^d`. -/
theorem unitHypercube_inConvHull (d : Nat) (x : Fin d → Rat)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    InConvHull (fun v : Fin d → Rat => ∀ i, v i = 0 ∨ v i = 1) x := by
  induction d with
  | zero => exact mem_inConvHull fun i => Fin.elim0 i
  | succ d ih =>
    let x' : Fin d → Rat := fun i => x i.castSucc
    have hx' := ih x' (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
    let lift (b : Rat) (w : Fin d → Rat) : Fin (d + 1) → Rat :=
      fun i => if h : i.val < d then w ⟨i.val, h⟩ else b
    have hlift : ∀ (b : Rat), (b = 0 ∨ b = 1) →
        InConvHull (fun v : Fin (d + 1) → Rat => ∀ i, v i = 0 ∨ v i = 1) (lift b x') := fun b hb => by
      rcases hx' with ⟨m, lam, v, hw, hv, hxeq⟩
      refine ⟨m, lam, fun j => lift b (v j), hw, fun j i => by
          by_cases hi : i.val < d <;> simp only [lift, hi, ↓reduceDIte]
          · exact hv j ⟨i.val, hi⟩
          · exact hb,
        funext fun i => by
          simp only [convCombo, lift]; by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte]
          · exact congrFun hxeq ⟨i.val, hi⟩
          · rw [ratFinSum_mul_right, hw.2, Rat.one_mul]⟩
    have hconv := inConvHull_convex2 (hlift 0 (Or.inl rfl)) (hlift 1 (Or.inr rfl))
      (h0 ⟨d, Nat.lt_succ_self d⟩) (h1 ⟨d, Nat.lt_succ_self d⟩)
    have hEq : (fun i : Fin (d + 1) => (1 - x ⟨d, Nat.lt_succ_self d⟩) * lift 0 x' i +
        x ⟨d, Nat.lt_succ_self d⟩ * lift 1 x' i) = x := funext fun i => by
      by_cases hi : i.val < d
      · simp only [lift, hi, ↓reduceDIte, x', Fin.castSucc]
        rw [show Fin.castAdd 1 ⟨i.val, hi⟩ = i from Fin.ext rfl, ← Rat.add_mul,
            show (1 - x ⟨d, Nat.lt_succ_self d⟩) + x ⟨d, Nat.lt_succ_self d⟩ = 1 by grind, Rat.one_mul]
      · have hid : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        subst hid; have hnot : ¬ ((⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).val < d) := Nat.lt_irrefl d
        simp only [lift, hnot, ↓reduceDIte]; grind
    exact hEq ▸ hconv

private theorem list_countP_and_eq_filter {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x && q x) = (l.filter p).countP q := by
  induction l with | nil => rfl | cons a l ih =>
    simp only [List.countP_cons, List.filter_cons]; cases p a <;> cases hqa : q a <;> simp [hqa, ih]

private theorem list_countP_eq_finRange {α : Type} (l : List α) (q : α → Bool) :
    l.countP q = (List.finRange l.length).countP (fun i => q (l[i.val]'i.isLt)) := by
  induction l with | nil => rfl | cons a l ih =>
    have hr : List.finRange (a :: l).length =
        ⟨0, Nat.zero_lt_succ l.length⟩ :: (List.finRange l.length).map Fin.succ := by
      apply List.ext_getElem; · simp
      · intro k _ _; cases k <;> simp
    rw [List.countP_cons, hr, List.countP_cons, List.countP_map, ih]; rfl

/-- **Theorem 3 (Neto 2016):** For any tree `T = (V, E)`, `|E| = |V| - 1`, `cutBits T` surjects
onto `{0, 1}^{|E|}`, `CUT(T) = [0, 1]^{|V|-1}`, and adjacency is exact Hamming distance `1`. -/
theorem theorem3_tree_hypercube {n : Nat} (T : FinGraph n) (ht : IsTree T) :
    T.edgeCount + 1 = n ∧
    (∀ b : Fin T.edgeCount → Bool, ∃ S : Cut n, cutBits T S = b) ∧
    (∀ x : Fin T.edgeCount → Rat, InCutPolytope T x ↔ ∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (∀ X Y : Cut n, CutAdj T X Y ↔ hammingDist (cutBits T X) (cutBits T Y) = 1) := by
  have hsurj : ∀ b : Fin T.edgeCount → Bool, ∃ S : Cut n, cutBits T S = b := fun b => by
    let bPair (u v : Fin n) : Bool :=
      match (List.finRange T.edgeCount).find?
          (fun e => sameUnorderedEdge (T.edgeAt e).1 (T.edgeAt e).2 u v) with
      | some e => b e | none => false
    have hsym : ∀ u v, bPair u v = bPair v u := fun u v => by
      simp only [bPair]; congr 1
      exact congrArg (List.find? · (List.finRange T.edgeCount)) (funext fun e => sameUnorderedEdge_comm _ _ u v)
    obtain ⟨S, hS⟩ := forest_exists_cut_matching T ht.2 bPair hsym
    refine ⟨S, funext fun e => ?_⟩
    have hmatch := hS (T.edgeAt e).1 (T.edgeAt e).2 (T.edgeAt_spec e).2
    change cutBits T S e = b e; rw [cutBits, hmatch]; simp only [bPair]
    cases hf : (List.finRange T.edgeCount).find?
        (fun i => sameUnorderedEdge (T.edgeAt i).1 (T.edgeAt i).2 (T.edgeAt e).1 (T.edgeAt e).2) with
    | none => exfalso; have := List.find?_eq_none.mp hf e (List.mem_finRange e); simp [sameUnorderedEdge] at this
    | some e' =>
      have hsome := List.find?_some hf; simp only [sameUnorderedEdge, decide_eq_true_eq] at hsome
      rcases hsome with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [T.edgeAt_inj (Prod.ext h1 h2)]
      · exfalso; have hs1 := (T.edgeAt_spec e).1; have hs2 := (T.edgeAt_spec e').1; rw [h1, h2] at hs2; omega
  have hpoly : ∀ x : Fin T.edgeCount → Rat, InCutPolytope T x ↔ ∀ e, 0 ≤ x e ∧ x e ≤ 1 := fun x =>
    ⟨fun hx e => inConvHull_coord_bounds (l := fun _ => 0) (u := fun _ => 1)
      (fun v ⟨S, hS⟩ i => by rw [hS]; simp only [cutVec]; cases cutBits T S i <;> grind) hx e,
     fun hb => inConvHull_mono (fun v hv => by
        obtain ⟨S, hS⟩ := hsurj fun e => decide (v e = 1)
        refine ⟨S, funext fun e => ?_⟩; simp only [cutVec, hS]
        rcases hv e with h0 | h1; · simp [h0]
        · simp [h1])
      (unitHypercube_inConvHull T.edgeCount x (fun e => (hb e).1) (fun e => (hb e).2))⟩
  have hadj : ∀ X Y : Cut n, CutAdj T X Y ↔ hammingDist (cutBits T X) (cutBits T Y) = 1 := fun X Y => by
    rw [CutAdj, (theorem1_barahona_mahjoub T ht.1 X Y).1, hammingDist_cutBits]
    let S := symDiff X Y
    have hrem : (T.cutRemain S).edgeCount = (List.finRange T.edgeCount).countP (fun e => !cutBits T S e) := by
      rw [FinGraph.edgeCount_eq_countP]; simp only [FinGraph.cutRemain]
      rw [list_countP_and_eq_filter (orderedPairs n) (fun p => T.adj p.1 p.2) (fun p => S p.1 == S p.2)]
      change T.edgeList.countP (fun p => S p.1 == S p.2) = _
      rw [list_countP_eq_finRange]; refine list_countP_congr_eq fun e _ => ?_
      change (S (T.edgeAt e).1 == S (T.edgeAt e).2) = !(xor (S (T.edgeAt e).1) (S (T.edgeAt e).2))
      cases S (T.edgeAt e).1 <;> cases S (T.edgeAt e).2 <;> rfl
    have hsplit := list_countP_compl (List.finRange T.edgeCount) (cutBits T S)
    rw [List.length_finRange] at hsplit
    have hsum : (T.cutRemain S).edgeCount + cutCard T S = T.edgeCount := by rw [hrem]; unfold cutCard; omega
    have hcc := tree_remove_edges_compCount ht (T.cutRemain_isSubgraph S) hsum
    change compCount (T.cutRemain S) = 2 ↔ cutCard T S = 1; omega
  exact ⟨tree_edgeCount_add_one ht, hsurj, hpoly, hadj⟩

/-- Exact shortest-path distance in `CUT(T)` for a tree `T` equals Hamming distance. -/
theorem tree_cutDist_eq_hamming {n : Nat} (T : FinGraph n) (ht : IsTree T) (X Y : Cut n) :
    CutWalk T (hammingDist (cutBits T X) (cutBits T Y)) X Y ∧
    ∀ k, CutWalk T k X Y → hammingDist (cutBits T X) (cutBits T Y) ≤ k := by
  have h3 := theorem3_tree_hypercube T ht
  constructor
  · suffices ∀ (d : Nat) (A B : Cut n), hammingDist (cutBits T A) (cutBits T B) = d →
        CutWalk T d A B from this _ X Y rfl
    intro d; induction d with
    | zero =>
      intro A B hd; refine CutWalk.zero ((cutVec_eq_iff_cutBits_eq T A B).mpr (funext fun e => ?_))
      cases hx : xor (cutBits T A e) (cutBits T B e)
      · cases hA : cutBits T A e <;> cases hB : cutBits T B e <;> simp_all
      · exfalso
        have hlt := list_countP_lt_of_witness (l := List.finRange T.edgeCount) (p := fun _ => false)
          (q := fun i => xor (cutBits T A i) (cutBits T B i)) (fun _ _ h => by cases h) (List.mem_finRange e) rfl hx
        rw [list_countP_false] at hlt; unfold hammingDist at hd; omega
    | succ d ih =>
      intro A B hd
      obtain ⟨e₀, _, he₀⟩ := exists_mem_of_countP_pos (by unfold hammingDist at hd; omega :
        0 < (List.finRange T.edgeCount).countP (fun i => xor (cutBits T A i) (cutBits T B i)))
      let b' : Fin T.edgeCount → Bool := fun e => if e = e₀ then cutBits T B e else cutBits T A e
      obtain ⟨C, hC⟩ := h3.2.1 b'
      have hadjAC : CutAdj T A C := by
        rw [h3.2.2.2]; unfold hammingDist; rw [hC]
        have hf := list_countP_flip_one (List.nodup_finRange T.edgeCount) (List.mem_finRange e₀)
          (p := fun _ => false) (q := fun i => xor (cutBits T A i) (b' i)) rfl
          (by simp [b', he₀]) (fun y _ hy => by simp [b', hy])
        rw [list_countP_false] at hf; omega
      have hdistCB : hammingDist (cutBits T C) (cutBits T B) = d := by
        unfold hammingDist at hd ⊢; rw [hC]
        have hf := list_countP_flip_one (List.nodup_finRange T.edgeCount) (List.mem_finRange e₀)
          (p := fun i => xor (b' i) (cutBits T B i)) (q := fun i => xor (cutBits T A i) (cutBits T B i))
          (by simp [b']) he₀ (fun y _ hy => by simp [b', hy])
        omega
      exact CutWalk.step hadjAC (ih C B hdistCB)
  · intro k hw; induction hw with
    | @zero A B hAB =>
      have hb := (cutVec_eq_iff_cutBits_eq T A B).mp hAB; unfold hammingDist; rw [hb]
      have hz := list_countP_congr_eq (l := List.finRange T.edgeCount)
        (p := fun i => xor (cutBits T B i) (cutBits T B i)) (q := fun _ => false)
        fun i _ => by cases cutBits T B i <;> rfl
      rw [hz, list_countP_false]; exact Nat.zero_le 0
    | @step _ A B C hadj _ ih =>
      have h1 := (h3.2.2.2 A B).mp hadj
      have htri := hammingDist_triangle (cutBits T A) (cutBits T B) (cutBits T C); omega

private theorem tree_cutDiam_le {n : Nat} (T : FinGraph n) (ht : IsTree T) :
    HasCutDiamLe T (n - 1) := fun X Y =>
  ⟨hammingDist (cutBits T X) (cutBits T Y), by
    have hlen := List.countP_le_length (l := List.finRange T.edgeCount)
      (p := fun i => xor (cutBits T X i) (cutBits T Y i))
    simp only [List.length_finRange] at hlen
    have hec := tree_edgeCount_add_one ht; unfold hammingDist; omega,
   (tree_cutDist_eq_hamming T ht X Y).1⟩

/-- **Corollary 2 (guarded `|V| ≥ 2`, `[Nikolaev24-E6]`):** For any tree `T` with `|V| ≥ 2`,
`d(CUT(T)) = |V| - 1` and `ω(CUT(T)) = 2`. -/
theorem corollary2_tree_diam_clique {n : Nat} (T : FinGraph n) (ht : IsTree T) (hn : 2 ≤ n) :
    HasExactCutDiam T (n - 1) ∧ HasExactCutClique T 2 := by
  have h3 := theorem3_tree_hypercube T ht; have hec : T.edgeCount = n - 1 := by omega
  have hdiamGe : HasCutDiamGe T (n - 1) := by
    obtain ⟨X, hX⟩ := h3.2.1 (fun _ => false); obtain ⟨Y, hY⟩ := h3.2.1 (fun _ => true)
    refine ⟨X, Y, fun k hw => ?_⟩
    have hge := (tree_cutDist_eq_hamming T ht X Y).2 k hw
    have hfull : hammingDist (cutBits T X) (cutBits T Y) = T.edgeCount := by
      unfold hammingDist; rw [hX, hY]; simp [list_countP_true]
    omega
  have hchrom2 : HasCutChromLe T 2 := by
    refine ⟨fun S => ⟨cutCard T S % 2, Nat.mod_lt _ (by omega)⟩, fun X Y hadj heq => ?_⟩
    have h1 := (h3.2.2.2 X Y).mp hadj
    have hpar : (cutCard T X + cutCard T Y) % 2 = hammingDist (cutBits T X) (cutBits T Y) % 2 := by
      unfold cutCard hammingDist
      suffices ∀ l : List (Fin T.edgeCount), (l.countP (cutBits T X) + l.countP (cutBits T Y)) % 2 =
          l.countP (fun i => xor (cutBits T X i) (cutBits T Y i)) % 2 from this _
      intro l; induction l with | nil => rfl | cons a l ih =>
        simp only [List.countP_cons]; cases cutBits T X a <;> cases cutBits T Y a <;> simp <;> omega
    have hmod : cutCard T X % 2 = cutCard T Y % 2 := congrArg Fin.val heq; rw [h1] at hpar; omega
  have hclGe : HasCutCliqueGe T 2 := by
    have hpos : 0 < T.edgeCount := by omega
    obtain ⟨X, hX⟩ := h3.2.1 (fun _ => false)
    obtain ⟨Y, hY⟩ := h3.2.1 (fun e => decide (e = ⟨0, hpos⟩))
    have hadjXY : CutAdj T X Y := by
      rw [h3.2.2.2]; unfold hammingDist; rw [hX, hY]
      simpa using list_countP_singleton (List.nodup_finRange T.edgeCount) (List.mem_finRange ⟨0, hpos⟩)
    refine ⟨[X, Y], rfl, fun ⟨iv, hi⟩ ⟨jv, hj⟩ hij => ?_⟩
    have hiv : iv = 0 ∨ iv = 1 := by simp at hi; omega
    have hjv : jv = 0 ∨ jv = 1 := by simp at hj; omega
    rcases hiv with rfl | rfl <;> rcases hjv with rfl | rfl
    · exact absurd rfl hij
    · exact hadjXY
    · exact hadjXY.symm
    · exact absurd rfl hij
  exact ⟨⟨tree_cutDiam_le T ht, hdiamGe⟩, ⟨hclGe, hasCutCliqueLe_of_hasCutChromLe hchrom2⟩⟩

/-- **General Diameter Upper Bound (Theorems 2 and 3):** Every connected graph `G` on `n`
vertices satisfies `d(CUT(G)) ≤ n - 1` (and for `n ≥ 2`, `ω(CUT(G)) ≥ 2`). -/
theorem connected_cutDiam_le_sub_one {n : Nat} (G : FinGraph n) (hconn : IsConnected G) :
    HasCutDiamLe G (n - 1) ∧ (2 ≤ n → HasCutCliqueGe G 2) := by
  obtain ⟨T, hsub, ht⟩ := exists_spanningTree G hconn
  have hmono := subgraph_diam_and_clique_mono hsub ht.1
  exact ⟨hmono.2.1 (n - 1) (tree_cutDiam_le T ht),
    fun hn => hmono.2.2 2 (corollary2_tree_diam_clique T ht hn).2.1⟩

/-! ## Section 2: 2-Connected Subgraphs, Almost Trees `(k)`, and Repaired Lemmas 1–2 -/

/-- A subgraph on `Fin n` with an explicit active vertex subset `verts`. -/
structure Subgraph (n : Nat) where
  -- Active vertex indicator.
  verts : Fin n → Bool
  -- Edge structure supported strictly on `verts`.
  graph : FinGraph n
  -- Every edge has both endpoints in `verts`.
  edges_in : ∀ u v, graph.adj u v = true → verts u = true ∧ verts v = true

/-- Number of active vertices `|V(H)|`. -/
def Subgraph.vertCount {n : Nat} (H : Subgraph n) : Nat := (List.finRange n).countP H.verts

/-- Number of edges `|E(H)|`. -/
def Subgraph.edgeCount {n : Nat} (H : Subgraph n) : Nat := H.graph.edgeCount

/-- Degree of vertex `v` in a graph `G`. -/
def deg {n : Nat} (G : FinGraph n) (v : Fin n) : Nat := (List.finRange n).countP (G.adj v)

/-- Containment `H ⊆ G`. -/
def Subgraph.InGraph {n : Nat} (H : Subgraph n) (G : FinGraph n) : Prop := H.graph.IsSubgraph G

/-- Subgraph inclusion `H₁ ⊆ H₂`. -/
def Subgraph.Sub {n : Nat} (H₁ H₂ : Subgraph n) : Prop :=
  (∀ v, H₁.verts v = true → H₂.verts v = true) ∧ H₁.graph.IsSubgraph H₂.graph

/-- Connectedness of `H` on `H.verts`. -/
def Subgraph.IsConn {n : Nat} (H : Subgraph n) : Prop :=
  (∃ v, H.verts v = true) ∧ ∀ u v, H.verts u = true → H.verts v = true → Reachable H.graph u v

/-- Delete vertex `w` and its incident edges from `H`. -/
def Subgraph.delVert {n : Nat} (H : Subgraph n) (w : Fin n) : Subgraph n where
  verts v := H.verts v && decide (v ≠ w)
  graph := H.graph.restrict (fun v => H.verts v && decide (v ≠ w))
  edges_in u v h := by
    simp only [FinGraph.restrict, Bool.and_eq_true] at h
    exact ⟨(Bool.and_eq_true _ _).mpr h.1.1, (Bool.and_eq_true _ _).mpr h.1.2⟩

/-- 2-connectivity: connected, `|V(H)| ≥ 3`, and `H - w` connected for every `w ∈ V(H)`. -/
def Subgraph.IsBiconnected {n : Nat} (H : Subgraph n) : Prop :=
  H.IsConn ∧ 3 ≤ H.vertCount ∧ ∀ w : Fin n, H.verts w = true → (H.delVert w).IsConn

/-- A biconnected component (maximal 2-connected subgraph) of `G`. -/
def IsBlock {n : Nat} (G : FinGraph n) (M : Subgraph n) : Prop :=
  M.InGraph G ∧ M.IsBiconnected ∧
  ∀ M' : Subgraph n, M'.InGraph G → M'.IsBiconnected → M.Sub M' → M'.Sub M

/-- **Almost tree `(k)`:** connected graph whose every biconnected component has at most `k`
non-tree edges (`|E(M)| + 1 ≤ |V(M)| + k`). -/
def IsAlmostTree {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  IsConnected G ∧ ∀ M : Subgraph n, IsBlock G M → M.edgeCount + 1 ≤ M.vertCount + k

/-- Exact spanning-forest edge count on a connected subgraph `H`: `F.edgeCount + 1 = H.vertCount`. -/
theorem subgraph_spanning_forest_edgeCount {n : Nat} (H : Subgraph n) (hc : H.IsConn)
    {F : FinGraph n} (hf : IsForest F)
    (hreach : ∀ u v, Reachable F u v ↔ Reachable H.graph u v) : F.edgeCount + 1 = H.vertCount := by
  rcases hc with ⟨⟨v₀, hv₀⟩, hall⟩; obtain ⟨r, hr, hr_v0, _⟩ := exists_compRep F v₀
  have hVr : H.verts r = true := by
    cases (hreach r v₀).mp hr_v0 with | refl => exact hv₀ | step hadj _ => exact (H.edges_in _ _ hadj).1
  have hrep : ∀ v : Fin n, isCompRep F v = (!H.verts v || decide (v = r)) := fun v => by
    cases hVv : H.verts v
    · simp only [Bool.not_false, Bool.true_or]
      refine (isCompRep_eq_true_iff F v).mpr fun u huv => ?_
      cases ((hreach u v).mp huv).symm with
      | refl => exact Nat.le_refl _
      | step hadj _ => exfalso; have := (H.edges_in _ _ hadj).1; rw [hVv] at this; cases this
    · simp only [Bool.not_true, Bool.false_or]
      by_cases hvr : v = r; · subst hvr; simp [hr]
      · simp only [decide_eq_false hvr]; cases hrv' : isCompRep F v; · rfl
        · exact absurd (compRep_eq_of_reachable F hrv' hr ((hreach v r).mpr (hall v r hVv hVr))) hvr
  have hcc : compCount F = (List.finRange n).countP (fun v => !H.verts v) + 1 := by
    unfold compCount; rw [list_countP_congr_eq fun v _ => hrep v]
    exact list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange r)
      (by simp [hVr]) (by simp) (fun y _ hy => by simp [hy])
  have hsplit := list_countP_compl (List.finRange n) H.verts; rw [List.length_finRange] at hsplit
  have heul := forest_compCount_add_edgeCount F hf; unfold Subgraph.vertCount; omega

/-- Subtraction-free cyclomatic monotonicity: if `B ⊆ M` are connected subgraphs, then
`B.edgeCount + M.vertCount ≤ M.edgeCount + B.vertCount`. -/
theorem subgraph_cyclomatic_mono {n : Nat} {B M : Subgraph n}
    (hsub : B.Sub M) (hBc : B.IsConn) (hMc : M.IsConn) :
    B.edgeCount + M.vertCount ≤ M.edgeCount + B.vertCount := by
  suffices ∀ (d : Nat) (H : Subgraph n), H.Sub M → H.IsConn → M.vertCount - H.vertCount = d →
      H.edgeCount + M.vertCount ≤ M.edgeCount + H.vertCount from
    this (M.vertCount - B.vertCount) B hsub hBc rfl
  intro d; induction d with
  | zero =>
    intro H hHM _ hd
    have hVle : H.vertCount ≤ M.vertCount := list_countP_mono fun v _ hv => hHM.1 v hv
    have hEle : H.edgeCount ≤ M.edgeCount := FinGraph.edgeCount_le_of_isSubgraph hHM.2; omega
  | succ d ih =>
    intro H hHM hHc hd
    have hex : ∃ z, M.verts z = true ∧ H.verts z = false := by
      by_cases h : ∃ z, M.verts z = true ∧ H.verts z = false
      · exact h
      · exfalso
        have hle : M.vertCount ≤ H.vertCount := list_countP_mono fun z _ hz => by
          cases hHz : H.verts z; · exact absurd ⟨z, hz, hHz⟩ h
          · rfl
        omega
    rcases hex with ⟨z, hMz, hHz⟩; rcases hHc.1 with ⟨u₀, hHu0⟩
    have hcross : ∀ u v, Reachable M.graph u v → H.verts u = true → H.verts v = false →
        ∃ a b, M.graph.adj a b = true ∧ H.verts a = true ∧ H.verts b = false := by
      intro u v hr; induction hr with
      | refl _ => intro h1 h2; rw [h1] at h2; cases h2
      | @step x y _ hadj _ ihr =>
        intro hx hw; cases hy : H.verts y; · exact ⟨x, y, hadj, hx, hy⟩
        · exact ihr hy hw
    obtain ⟨a, b, habM, hHa, hHb⟩ := hcross u₀ z (hMc.2 u₀ z (hHM.1 u₀ hHu0) hMz) hHu0 hHz
    have hab := M.graph.adj_ne habM
    have hnotH : H.graph.adj a b = false := by
      cases h : H.graph.adj a b; · rfl
      · exfalso; have := (H.edges_in a b h).2; rw [hHb] at this; cases this
    let H' : Subgraph n := ⟨fun v => H.verts v || decide (v = b), addEdge H.graph a b hab, fun u v huv => by
      simp only [addEdge, sameUnorderedEdge, Bool.or_eq_true, decide_eq_true_eq] at huv
      rcases huv with hH | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨by simp [(H.edges_in u v hH).1], by simp [(H.edges_in u v hH).2]⟩
      · exact ⟨by simp [hu, hHa], by simp [hv]⟩
      · exact ⟨by simp [hu], by simp [hv, hHa]⟩⟩
    have hV' : H'.vertCount = H.vertCount + 1 :=
      list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange b) hHb (by simp [H'])
        (fun y _ hy => by simp [H', hy])
    have hE' : H'.edgeCount = H.edgeCount + 1 := edgeCount_addEdge H.graph hab hnotH
    have hH'M : H'.Sub M := ⟨fun v hv => by
        simp only [H', Bool.or_eq_true, decide_eq_true_eq] at hv
        rcases hv with hHv | hvb; · exact hHM.1 v hHv
        · rw [hvb]; exact (M.edges_in a b habM).2,
      fun u v huv => by
        simp only [H', addEdge, sameUnorderedEdge, Bool.or_eq_true, decide_eq_true_eq] at huv
        rcases huv with hH | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hHM.2 u v hH
        · rw [hu, hv]; exact habM
        · rw [hu, hv]; exact M.graph.symm a b ▸ habM⟩
    have hH'c : H'.IsConn := ⟨⟨u₀, by simp [H', hHu0]⟩, fun u v hu hv => by
      have hra : ∀ x, H'.verts x = true → Reachable H'.graph x a := fun x hx => by
        simp only [H', Bool.or_eq_true, decide_eq_true_eq] at hx
        rcases hx with hHx | rfl
        · exact (hHc.2 x a hHx hHa).mono (isSubgraph_addEdge H.graph a b hab)
        · exact Reachable.step (by simp [H', addEdge, sameUnorderedEdge]) (Reachable.refl a)
      exact (hra u hu).trans (hra v hv).symm⟩
    have hMge : H'.vertCount ≤ M.vertCount := list_countP_mono fun v _ hv => hH'M.1 v hv
    have hih := ih H' hH'M hH'c (by omega); omega

private theorem subgraph_strict_size_lt {n : Nat} {H M' : Subgraph n}
    (hHM' : H.Sub M') (hnot : ¬ M'.Sub H) :
    H.vertCount < M'.vertCount ∨ H.edgeCount < M'.edgeCount := by
  by_cases hv : ∃ v, M'.verts v = true ∧ H.verts v = false
  · rcases hv with ⟨v, hMv, hHv⟩
    exact Or.inl (list_countP_lt_of_witness (fun x _ hx => hHM'.1 x hx)
      (List.mem_finRange v) hHv hMv)
  · right
    have hsubV : ∀ v, M'.verts v = true → H.verts v = true := fun v hMv => by
      cases hHv : H.verts v
      · exact absurd ⟨v, hMv, hHv⟩ hv
      · rfl
    have he : ∃ u v, M'.graph.adj u v = true ∧ H.graph.adj u v = false := by
      by_cases h : ∃ u v, M'.graph.adj u v = true ∧ H.graph.adj u v = false
      · exact h
      · exfalso; apply hnot; exact ⟨hsubV, fun u v huv => by
          cases hHu : H.graph.adj u v
          · exact absurd ⟨u, v, huv, hHu⟩ h
          · rfl⟩
    rcases he with ⟨u, v, hMuv, hHuv⟩
    obtain ⟨i, hi⟩ := M'.graph.exists_edgeIdx_symm hMuv
    rw [Subgraph.edgeCount, Subgraph.edgeCount, FinGraph.edgeCount_eq_countP, FinGraph.edgeCount_eq_countP]
    have hmem : M'.graph.edgeAt i ∈ orderedPairs n := (mem_orderedPairs_iff _).mpr (M'.graph.edgeAt_spec i).1
    have hf : H.graph.adj (M'.graph.edgeAt i).1 (M'.graph.edgeAt i).2 = false := by
      rcases hi with h1 | h2
      · rw [h1]; exact hHuv
      · rw [h2, H.graph.symm]; exact hHuv
    exact list_countP_lt_of_witness (fun p _ hp => hHM'.2 p.1 p.2 hp) hmem hf (M'.graph.edgeAt_spec i).2

/-- Every 2-connected subgraph `B` of `G` extends to a maximal biconnected block `M` of `G`. -/
theorem exists_block_containing {n : Nat} {G : FinGraph n} {B : Subgraph n}
    (hBG : B.InGraph G) (hBbi : B.IsBiconnected) :
    ∃ M : Subgraph n, IsBlock G M ∧ B.Sub M := by
  suffices ∀ (slack : Nat) (H : Subgraph n), H.InGraph G → H.IsBiconnected →
      (n - H.vertCount) + (G.edgeCount - H.edgeCount) = slack →
      ∃ M : Subgraph n, IsBlock G M ∧ H.Sub M from
    this ((n - B.vertCount) + (G.edgeCount - B.edgeCount)) B hBG hBbi rfl
  intro slack; refine Nat.strongRecOn slack fun s ih H hHG hHbi hsl => ?_
  by_cases hmax : ∀ M' : Subgraph n, M'.InGraph G → M'.IsBiconnected → H.Sub M' → M'.Sub H
  · exact ⟨H, ⟨hHG, hHbi, hmax⟩, ⟨fun _ h => h, H.graph.isSubgraph_refl⟩⟩
  · have hex : ∃ M' : Subgraph n, M'.InGraph G ∧ M'.IsBiconnected ∧ H.Sub M' ∧ ¬ M'.Sub H := by
      by_cases h : ∃ M' : Subgraph n, M'.InGraph G ∧ M'.IsBiconnected ∧ H.Sub M' ∧ ¬ M'.Sub H
      · exact h
      · exfalso; exact hmax fun M' h1 h2 h3 => by
          by_cases h4 : M'.Sub H
          · exact h4
          · exact absurd ⟨M', h1, h2, h3, h4⟩ h
    rcases hex with ⟨M', hM'G, hM'bi, hHM', hnot⟩
    have hVle : H.vertCount ≤ M'.vertCount := list_countP_mono fun v _ hv => hHM'.1 v hv
    have hEle : H.edgeCount ≤ M'.edgeCount := FinGraph.edgeCount_le_of_isSubgraph hHM'.2
    have hM'Vn : M'.vertCount ≤ n := by
      simpa [Subgraph.vertCount] using List.countP_le_length (l := List.finRange n) (p := M'.verts)
    have hM'Eg : M'.edgeCount ≤ G.edgeCount := FinGraph.edgeCount_le_of_isSubgraph hM'G
    have hstrict := subgraph_strict_size_lt hHM' hnot
    obtain ⟨M, hMblk, hM'M⟩ := ih ((n - M'.vertCount) + (G.edgeCount - M'.edgeCount))
      (by omega) M' hM'G hM'bi rfl
    exact ⟨M, hMblk, ⟨fun v hv => hM'M.1 v (hHM'.1 v hv), FinGraph.isSubgraph_trans hHM'.2 hM'M.2⟩⟩

/-- In an `almost tree (k)`, every 2-connected subgraph `B` satisfies `|E(B)| + 1 ≤ |V(B)| + k`. -/
theorem almostTree_biconnected_bound {n k : Nat} {G : FinGraph n} (hat : IsAlmostTree G k)
    {B : Subgraph n} (hBG : B.InGraph G) (hBbi : B.IsBiconnected) :
    B.edgeCount + 1 ≤ B.vertCount + k := by
  obtain ⟨M, hMblk, hBM⟩ := exists_block_containing hBG hBbi
  have hmono := subgraph_cyclomatic_mono hBM hBbi.1 hMblk.2.1.1
  have hMbd := hat.2 M hMblk; omega

private theorem list_getLast?_append_cons {α : Type} (l : List α) (a : α) (r : List α) :
    (l ++ a :: r).getLast? = (a :: r).getLast? := by
  induction l with | nil => rfl | cons _ xs ih =>
    simp only [List.cons_append]
    cases h : xs ++ a :: r with
    | nil => exfalso; have := congrArg List.length h; simp at this
    | cons _ _ => rw [List.getLast?_cons_cons, ← h, ih]

private theorem isWalk_to_reachable {n : Nat} {G H : FinGraph n} {P : Fin n → Prop}
    (hlift : ∀ x y, G.adj x y = true → P x → P y → H.adj x y = true)
    {p : List (Fin n)} (hp : IsWalk G p) {s t : Fin n}
    (hh : p.head? = some s) (hl : p.getLast? = some t) (hP : ∀ x ∈ p, P x) : Reachable H s t := by
  induction p generalizing s with
  | nil => cases hp
  | cons z zs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases zs with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact Reachable.refl z
    | cons z2 _ =>
      exact Reachable.step (hlift z z2 hp.1 (hP z List.mem_cons_self)
          (hP z2 (List.mem_cons_of_mem z List.mem_cons_self)))
        (ih hp.2 rfl (by simpa using hl) fun x hx => hP x (List.mem_cons_of_mem z hx))

private theorem sameUnorderedEdge_false_of_avoid {n : Nat} {a b c d : Fin n}
    (h : (a ≠ c ∧ b ≠ c) ∨ (a ≠ d ∧ b ≠ d)) : sameUnorderedEdge a b c d = false := by
  simp only [sameUnorderedEdge, decide_eq_false_iff_not]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1 rfl
  · exact h2 rfl
  · exact h2 rfl
  · exact h1 rfl

private theorem forest_nodup_walk_separates {n : Nat} {T : FinGraph n} (hf : IsForest T)
    {p : List (Fin n)} (hpw : IsWalk T p) (hpnd : p.Nodup) {u v w : Fin n}
    (hph : p.head? = some u) (hpl : p.getLast? = some v) (hw : w ∈ p) (hwu : w ≠ u) (hwv : w ≠ v) :
    ¬ Reachable (T.restrict fun x => decide (x ≠ w)) u v := by
  obtain ⟨pref, suff, rfl⟩ := List.append_of_mem hw
  have hp_ne : pref ≠ [] := fun h => by
    subst h; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hph; exact hwu hph
  have hs_ne : suff ≠ [] := fun h => by
    subst h; rw [list_getLast?_append_cons] at hpl
    simp only [List.getLast?_singleton, Option.some.injEq] at hpl; exact hwv hpl
  cases hsuff : suff with
  | nil => exact absurd hsuff hs_ne
  | cons y tail =>
    subst hsuff; intro hreach_avoid
    have hnd_split := List.nodup_append.mp hpnd
    have hy_not_pref : y ∉ pref := fun h => hnd_split.2.2 y h y (List.mem_cons_of_mem w List.mem_cons_self) rfl
    have hw_not_yt : w ∉ y :: tail := (List.nodup_cons.mp hnd_split.2.1).1
    have hwalk_split : ∀ (a : List (Fin n)), IsWalk T (a ++ w :: y :: tail) → a ≠ [] →
        IsWalk T (a ++ [w]) ∧ T.adj w y = true ∧ IsWalk T (y :: tail) := by
      intro a; induction a with
      | nil => intro _ h; exact absurd rfl h
      | cons _ zs ih => intro hwk _; cases zs with
        | nil => exact ⟨⟨hwk.1, trivial⟩, hwk.2.1, hwk.2.2⟩
        | cons _ _ => rcases ih hwk.2 (List.cons_ne_nil _ _) with ⟨h1, h2, h3⟩; exact ⟨⟨hwk.1, h1⟩, h2, h3⟩
    rcases hwalk_split pref hpw hp_ne with ⟨hw_pre, hwy, hw_suf⟩
    have hpre_head : (pref ++ [w]).head? = some u := by
      cases pref with | nil => exact absurd rfl hp_ne | cons _ _ => simpa using hph
    have hsuf_last : (y :: tail).getLast? = some v := by rw [list_getLast?_append_cons] at hpl; simpa using hpl
    have hr_uw : Reachable (T.delEdge w y) u w := isWalk_to_reachable (P := fun x => x ≠ y)
      (fun _ _ hab ha hb => by simp [FinGraph.delEdge, hab, sameUnorderedEdge_false_of_avoid (Or.inr ⟨ha, hb⟩)])
      hw_pre hpre_head (list_getLast?_append_cons pref w []) fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2; · exact fun h => hy_not_pref (h ▸ h1)
        · simp only [List.mem_singleton] at h2; subst h2; exact T.adj_ne hwy
    have hr_yv : Reachable (T.delEdge w y) y v := isWalk_to_reachable (P := fun x => x ≠ w)
      (fun _ _ hab ha hb => by simp [FinGraph.delEdge, hab, sameUnorderedEdge_false_of_avoid (Or.inl ⟨ha, hb⟩)])
      hw_suf rfl hsuf_last fun x hx h => hw_not_yt (h ▸ hx)
    have havoid_sub : (T.restrict fun x => decide (x ≠ w)).IsSubgraph (T.delEdge w y) := fun _ _ hab => by
      simp only [FinGraph.restrict, Bool.and_eq_true, decide_eq_true_eq] at hab
      simp [FinGraph.delEdge, hab.2, sameUnorderedEdge_false_of_avoid (Or.inl hab.1)]
    exact hf w y hwy ((hr_uw.symm.trans (hreach_avoid.mono havoid_sub)).trans hr_yv.symm)

/-- Minimal spanning subtree vertex set `V(T*)` of a forest `T` spanning a vertex subset `A`:
`v ∈ V(T*)` iff `v ∈ A` or removing `v` from `T` disconnects two vertices of `A`. -/
def inMinSubtree {n : Nat} (T : FinGraph n) (A : Fin n → Bool) (v : Fin n) : Bool :=
  A v || (List.finRange n).any fun a => A a && (List.finRange n).any fun b =>
    A b && !reachBool (T.restrict fun x => decide (x ≠ v)) a b

private theorem inMinSubtree_mem_side {n : Nat} {T : FinGraph n} {S A : Fin n → Bool}
    (hTin : ∀ u v, T.adj u v = true → S u = true ∧ S v = true)
    (hTconn : ∀ u v, S u = true → S v = true → Reachable T u v)
    (hAS : ∀ v, A v = true → S v = true) {v : Fin n} (hv : inMinSubtree T A v = true) :
    S v = true := by
  simp only [inMinSubtree, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hv
  rcases hv with hA | ⟨a, _, hAa, b, _, hAb, hnot⟩
  · exact hAS v hA
  · cases hSv : S v
    · exfalso
      have hsub : T.IsSubgraph (T.restrict fun x => decide (x ≠ v)) := fun x y hxy => by
        have hx := (hTin x y hxy).1; have hy := (hTin x y hxy).2
        have hxv : x ≠ v := fun h => by subst h; rw [hx] at hSv; cases hSv
        have hyv : y ≠ v := fun h => by subst h; rw [hy] at hSv; cases hSv
        simp [FinGraph.restrict, hxv, hyv, hxy]
      have := (reachBool_eq_true_iff _ a b).mpr ((hTconn a b (hAS a hAa) (hAS b hAb)).mono hsub)
      rw [hnot] at this; cases this
    · rfl

private theorem inMinSubtree_exists_A_avoid {n : Nat} {T : FinGraph n} {S A : Fin n → Bool}
    (hTconn : ∀ u v, S u = true → S v = true → Reachable T u v)
    (hAS : ∀ v, A v = true → S v = true) {u w : Fin n}
    (huS : S u = true) (hu : inMinSubtree T A u = true) (huw : u ≠ w) :
    ∃ a : Fin n, A a = true ∧ Reachable (T.restrict fun x => decide (x ≠ w)) u a := by
  simp only [inMinSubtree, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hu
  rcases hu with hAu | ⟨a₁, _, hAa1, a₂, _, hAa2, hnot⟩
  · exact ⟨u, hAu, Reachable.refl u⟩
  · have hnot12 : ¬ Reachable (T.restrict fun x => decide (x ≠ u)) a₁ a₂ := fun hr => by
      have := (reachBool_eq_true_iff _ a₁ a₂).mpr hr; rw [hnot] at this; cases this
    have hex_a : ∃ a : Fin n, A a = true ∧ ¬ Reachable (T.restrict fun x => decide (x ≠ u)) w a := by
      by_cases h1 : Reachable (T.restrict fun x => decide (x ≠ u)) w a₁
      · exact ⟨a₂, hAa2, fun h2 => hnot12 (h1.symm.trans h2)⟩
      · exact ⟨a₁, hAa1, h1⟩
    rcases hex_a with ⟨a, hAa, hwa⟩
    obtain ⟨q, hqw, hqnd, hqh, hql⟩ := reachable_to_nodup_walk (hTconn u a huS (hAS a hAa))
    have hwnq : w ∉ q := fun hwm => by
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hwm
      have hnd_s := List.nodup_append.mp hqnd
      have hu_pre : u ∈ pre := by
        cases pre with
        | nil => simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hqh; exact absurd hqh.symm huw
        | cons _ _ => simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hqh
                      rw [hqh]; exact List.mem_cons_self
      have hu_nsuf : u ∉ w :: suf := fun h => hnd_s.2.2 u hu_pre u h rfl
      have hwsuf : IsWalk T (w :: suf) := by
        clear hnd_s hu_pre hu_nsuf hqh hql hwa hqnd hwm
        induction pre with
        | nil => exact hqw
        | cons _ zs ih => cases zs with | nil => exact hqw.2 | cons _ _ => exact ih hqw.2
      exact hwa (isWalk_to_reachable (P := fun x => x ≠ u)
        (fun x y hxy hx hy => by simp [FinGraph.restrict, hx, hy, hxy])
        hwsuf rfl (by rw [list_getLast?_append_cons] at hql; exact hql) fun x hx h => hu_nsuf (h ▸ hx))
    exact ⟨a, hAa, isWalk_to_reachable (P := fun x => x ≠ w)
      (fun x y hxy hx hy => by simp [FinGraph.restrict, hx, hy, hxy]) hqw hqh hql fun x hx h => hwnq (h ▸ hx)⟩

private theorem inMinSubtree_walk_closed {n : Nat} {T : FinGraph n} {S A : Fin n → Bool}
    (hTf : IsForest T) (hTconn : ∀ u v, S u = true → S v = true → Reachable T u v)
    (hAS : ∀ v, A v = true → S v = true) {p : List (Fin n)} (hpw : IsWalk T p) (hpnd : p.Nodup)
    {u v : Fin n} (hph : p.head? = some u) (hpl : p.getLast? = some v) (huS : S u = true)
    (hvS : S v = true) (hu : inMinSubtree T A u = true) (hv : inMinSubtree T A v = true) :
    ∀ w ∈ p, inMinSubtree T A w = true := fun w hw => by
  by_cases hwu : w = u; · exact hwu ▸ hu
  · by_cases hwv : w = v; · exact hwv ▸ hv
    · have hsep := forest_nodup_walk_separates hTf hpw hpnd hph hpl hw hwu hwv
      obtain ⟨a, hAa, hua⟩ := inMinSubtree_exists_A_avoid hTconn hAS huS hu (Ne.symm hwu)
      obtain ⟨b, hAb, hvb⟩ := inMinSubtree_exists_A_avoid hTconn hAS hvS hv (Ne.symm hwv)
      have hbf : reachBool (T.restrict fun x => decide (x ≠ w)) a b = false := by
        cases h : reachBool (T.restrict fun x => decide (x ≠ w)) a b; · rfl
        · exact absurd ((hua.trans ((reachBool_eq_true_iff _ a b).mp h)).trans hvb.symm) hsep
      simp only [inMinSubtree, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      exact Or.inr ⟨a, List.mem_finRange a, hAa, b, List.mem_finRange b, hAb, hbf⟩

private theorem inMinSubtree_delVert_reaches_A {n : Nat} {T : FinGraph n} {S A : Fin n → Bool}
    {H : FinGraph n} (hTf : IsForest T) (hTin : ∀ u v, T.adj u v = true → S u = true ∧ S v = true)
    (hTconn : ∀ u v, S u = true → S v = true → Reachable T u v) (hAS : ∀ v, A v = true → S v = true)
    {w : Fin n} (hlift : ∀ u v, T.adj u v = true → inMinSubtree T A u = true →
      inMinSubtree T A v = true → u ≠ w → v ≠ w → H.adj u v = true)
    {x : Fin n} (hx : inMinSubtree T A x = true) (hxw : x ≠ w) :
    ∃ a : Fin n, A a = true ∧ a ≠ w ∧ Reachable H x a := by
  obtain ⟨a, hAa, hxa⟩ := inMinSubtree_exists_A_avoid hTconn hAS (inMinSubtree_mem_side hTin hTconn hAS hx) hx hxw
  obtain ⟨p, hpw, hpnd, hph, hpl⟩ := reachable_to_nodup_walk hxa
  have hpwT : IsWalk T p := by
    clear hpnd hph hpl; induction p with | nil => cases hpw | cons _ zs ih =>
      cases zs with | nil => trivial | cons _ _ => exact ⟨(T.restrict_isSubgraph _) _ _ hpw.1, ih hpw.2⟩
  have hpV := inMinSubtree_walk_closed hTf hTconn hAS hpwT hpnd hph hpl
    (inMinSubtree_mem_side hTin hTconn hAS hx) (hAS a hAa) hx (by simp [inMinSubtree, hAa])
  have hpnw : ∀ y ∈ p, y ≠ w := by
    clear hpnd hpwT hpV hpl hx hxa; induction p generalizing x with
    | nil => intro _ h; cases h
    | cons z zs ih =>
      simp only [List.head?_cons, Option.some.injEq] at hph; subst hph
      intro y hy; rcases List.mem_cons.mp hy with rfl | hmem; · exact hxw
      · cases zs with | nil => cases hmem | cons _ _ =>
          have he1 := hpw.1; simp only [FinGraph.restrict, Bool.and_eq_true, decide_eq_true_eq] at he1
          exact ih he1.1.2 hpw.2 rfl y hmem
  have ha_in : a ∈ p := by
    clear hpw hpnd hph hpwT hpV hpnw; induction p with
    | nil => simp at hpl
    | cons z zs ih => cases zs with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hpl; subst hpl; exact List.mem_cons_self
      | cons _ _ => exact List.mem_cons_of_mem z (ih (by simpa using hpl))
  exact ⟨a, hAa, hpnw a ha_in, isWalk_to_reachable (P := fun y => inMinSubtree T A y = true ∧ y ≠ w)
    (fun u v huv hu hv => hlift u v huv hu.1 hv.1 hu.2 hv.2) hpwT hph hpl fun y hy => ⟨hpV y hy, hpnw y hy⟩⟩

private theorem minSubtree_conn {n : Nat} {T : FinGraph n} {S A : Fin n → Bool}
    (hTf : IsForest T) (hTin : ∀ u v, T.adj u v = true → S u = true ∧ S v = true)
    (hTconn : ∀ u v, S u = true → S v = true → Reachable T u v)
    (hAS : ∀ v, A v = true → S v = true) (hAne : ∃ a, A a = true) :
    (⟨inMinSubtree T A, T.restrict (inMinSubtree T A), fun _ _ h =>
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1⟩ : Subgraph n).IsConn :=
  ⟨let ⟨a, ha⟩ := hAne; ⟨a, by simp [inMinSubtree, ha]⟩, fun u v hu hv => by
    obtain ⟨p, hpw, hpnd, hph, hpl⟩ := reachable_to_nodup_walk
      (hTconn u v (inMinSubtree_mem_side hTin hTconn hAS hu) (inMinSubtree_mem_side hTin hTconn hAS hv))
    exact isWalk_to_reachable (P := fun y => inMinSubtree T A y = true)
      (fun x y hxy hx hy => by simp [FinGraph.restrict, hx, hy, hxy]) hpw hph hpl
      (inMinSubtree_walk_closed hTf hTconn hAS hpw hpnd hph hpl
        (inMinSubtree_mem_side hTin hTconn hAS hu) (inMinSubtree_mem_side hTin hTconn hAS hv) hu hv)⟩

private theorem block_delVert_conn_side {n : Nat} {B : Subgraph n} {T₁ : FinGraph n} {S₁ A₁ : Fin n → Bool}
    {T2s : Subgraph n} {A₂ : Fin n → Bool} {w : Fin n}
    (hTf : IsForest T₁) (hTin : ∀ u v, T₁.adj u v = true → S₁ u = true ∧ S₁ v = true)
    (hTconn : ∀ u v, S₁ u = true → S₁ v = true → Reachable T₁ u v)
    (hAS : ∀ v, A₁ v = true → S₁ v = true) (hT2c : T2s.IsConn)
    (hA2V2 : ∀ b, A₂ b = true → T2s.verts b = true) (hA2ne : ∃ b, A₂ b = true)
    (hdisj : ∀ x, T2s.verts x = true → x ≠ w)
    (hBverts : ∀ x, B.verts x = true ↔ inMinSubtree T₁ A₁ x = true ∨ T2s.verts x = true)
    (hT1lift : ∀ p q, T₁.adj p q = true → inMinSubtree T₁ A₁ p = true →
      inMinSubtree T₁ A₁ q = true → p ≠ w → q ≠ w → (B.delVert w).graph.adj p q = true)
    (hT2lift : T2s.graph.IsSubgraph (B.delVert w).graph)
    (hpart : ∀ a, A₁ a = true → a ≠ w → ∃ b, A₂ b = true ∧ (B.delVert w).graph.adj a b = true) :
    (B.delVert w).IsConn := by
  rcases hA2ne with ⟨b0, hb0⟩
  have hb0V : T2s.verts b0 = true := hA2V2 b0 hb0
  refine ⟨⟨b0, by simp [Subgraph.delVert, (hBverts b0).mpr (Or.inr hb0V), hdisj b0 hb0V]⟩,
    fun u v hu hv => ?_⟩
  have hrb : ∀ x, (B.delVert w).verts x = true → Reachable (B.delVert w).graph x b0 := fun x hx => by
    simp only [Subgraph.delVert, Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases (hBverts x).mp hx.1 with hx1 | hx2
    · obtain ⟨a, hAa, haw, hxa⟩ := inMinSubtree_delVert_reaches_A (H := (B.delVert w).graph)
        hTf hTin hTconn hAS hT1lift hx1 hx.2
      obtain ⟨b, hb_A2, hstep⟩ := hpart a hAa haw
      exact (hxa.trans (Reachable.step hstep (Reachable.refl b))).trans
        ((hT2c.2 b b0 (hA2V2 b hb_A2) hb0V).mono hT2lift)
    · exact (hT2c.2 x b0 hx2 hb0V).mono hT2lift
  exact (hrb u hu).trans (hrb v hv).symm

/-- **Unified Repaired Lemma 2 for ALL Almost Trees `(k)` (`[Nikolaev24-P2-3, E5]`):**
If `G` is an `almost tree (k)` and `v(X), v(Y)` are adjacent in `CUT(G)`, then
`|δ(X Δ Y)| ≤ k + 1`, proved inline via the 2-connected block `B = T₁* ∪ T₂* ∪ δ(S)`. -/
theorem almostTree_adj_cut_card_le {n k : Nat} {G : FinGraph n} (hat : IsAlmostTree G k)
    {X Y : Cut n} (hadj : CutAdj G X Y) : cutCard G (symDiff X Y) ≤ k + 1 := by
  let S := symDiff X Y; change cutCard G S ≤ k + 1
  by_cases hr1 : cutCard G S ≤ 1
  · omega
  · have hr2 : 2 ≤ cutCard G S := by omega
    have h2cc := (theorem1_barahona_mahjoub G hat.1 X Y).1.mp hadj
    rcases (compCount_cutRemain_eq_two_iff G S hat.1).mp h2cc with ⟨hS, hSc⟩
    obtain ⟨T₁, hT1sub, hT1f, hT1r⟩ := exists_spanningForest (G.restrict S)
    obtain ⟨T₂, hT2sub, hT2f, hT2r⟩ := exists_spanningForest (G.restrict fun v => !S v)
    have hT1in : ∀ u v, T₁.adj u v = true → S u = true ∧ S v = true := fun u v h =>
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (hT1sub u v h)).1
    have hT2in : ∀ u v, T₂.adj u v = true → (!S u) = true ∧ (!S v) = true := fun u v h =>
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (hT2sub u v h)).1
    have hT1conn : ∀ u v, S u = true → S v = true → Reachable T₁ u v :=
      fun u v hu hv => (hT1r u v).mpr (hS.2 u v hu hv)
    have hT2conn : ∀ u v, (!S u) = true → (!S v) = true → Reachable T₂ u v :=
      fun u v hu hv => (hT2r u v).mpr (hSc.2 u v hu hv)
    let A₁ : Fin n → Bool := fun v => S v && (List.finRange n).any fun w => !S w && G.adj v w
    let A₂ : Fin n → Bool := fun v => !S v && (List.finRange n).any fun w => S w && G.adj v w
    have hA1S : ∀ v, A₁ v = true → S v = true := fun v h => ((Bool.and_eq_true _ _).mp h).1
    have hA2S : ∀ v, A₂ v = true → (!S v) = true := fun v h => ((Bool.and_eq_true _ _).mp h).1
    let V₁ := inMinSubtree T₁ A₁; let V₂ := inMinSubtree T₂ A₂
    have hA1V1 : ∀ a, A₁ a = true → V₁ a = true := fun a ha => by simp [V₁, inMinSubtree, ha]
    have hA2V2 : ∀ b, A₂ b = true → V₂ b = true := fun b hb => by simp [V₂, inMinSubtree, hb]
    have hV1S : ∀ v, V₁ v = true → S v = true := fun _ hv => inMinSubtree_mem_side hT1in hT1conn hA1S hv
    have hV2S : ∀ v, V₂ v = true → (!S v) = true := fun _ hv => inMinSubtree_mem_side hT2in hT2conn hA2S hv
    let Dcut : FinGraph n := ⟨fun u v => G.adj u v && xor (S u) (S v),
      fun u v => by rw [G.symm u v, Bool.xor_comm], fun v => by simp [G.loopless v]⟩
    have hDcut_ends : ∀ u v, Dcut.adj u v = true →
        (A₁ u = true ∧ A₂ v = true) ∨ (A₂ u = true ∧ A₁ v = true) := fun u v h => by
      rcases (Bool.and_eq_true _ _).mp h with ⟨huv, hxor⟩
      cases hSu : S u <;> cases hSv : S v <;> simp [hSu, hSv] at hxor
      · right; exact ⟨by simp [A₂, hSu]; exact ⟨v, hSv, huv⟩, by simp [A₁, hSv]; exact ⟨u, hSu, G.symm u v ▸ huv⟩⟩
      · left; exact ⟨by simp [A₁, hSu]; exact ⟨v, hSv, huv⟩, by simp [A₂, hSv]; exact ⟨u, hSu, G.symm u v ▸ huv⟩⟩
    have hDcut_cnt : Dcut.edgeCount = cutCard G S := by
      rw [FinGraph.edgeCount_eq_countP, list_countP_and_eq_filter (orderedPairs n) (fun p => G.adj p.1 p.2)]
      change G.edgeList.countP (fun p => xor (S p.1) (S p.2)) = _; rw [list_countP_eq_finRange]; rfl
    let T1s : Subgraph n := ⟨V₁, T₁.restrict V₁, fun _ _ h => (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1⟩
    let T2s : Subgraph n := ⟨V₂, T₂.restrict V₂, fun _ _ h => (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1⟩
    have hA1_ne : ∃ a, A₁ a = true := by
      rcases hDcut_ends _ _ (Dcut.edgeAt_spec ⟨0, by omega⟩).2 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact ⟨_, h1⟩
    have hA2_ne : ∃ b, A₂ b = true := by
      rcases hDcut_ends _ _ (Dcut.edgeAt_spec ⟨0, by omega⟩).2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact ⟨_, h2⟩
    have hT1s_conn : T1s.IsConn := minSubtree_conn hT1f hT1in hT1conn hA1S hA1_ne
    have hT2s_conn : T2s.IsConn := minSubtree_conn hT2f hT2in hT2conn hA2S hA2_ne
    have hT1s_e : T1s.edgeCount + 1 = T1s.vertCount :=
      subgraph_spanning_forest_edgeCount T1s hT1s_conn
        (hT1f.of_isSubgraph (T₁.restrict_isSubgraph V₁)) (fun _ _ => Iff.rfl)
    have hT2s_e : T2s.edgeCount + 1 = T2s.vertCount :=
      subgraph_spanning_forest_edgeCount T2s hT2s_conn
        (hT2f.of_isSubgraph (T₂.restrict_isSubgraph V₂)) (fun _ _ => Iff.rfl)
    let B : Subgraph n := ⟨fun v => V₁ v || V₂ v,
      ⟨fun u v => T1s.graph.adj u v || T2s.graph.adj u v || Dcut.adj u v,
       fun u v => by rw [T1s.graph.symm u v, T2s.graph.symm u v, Dcut.symm u v],
       fun v => by simp [T1s.graph.loopless v, T2s.graph.loopless v, Dcut.loopless v]⟩,
      fun u v h => by
        simp only [Bool.or_eq_true] at h
        rcases h with (h1 | h2) | h3
        · have hu : V₁ u = true := (T1s.edges_in u v h1).1; have hv : V₁ v = true := (T1s.edges_in u v h1).2
          exact ⟨by simp [hu], by simp [hv]⟩
        · have hu : V₂ u = true := (T2s.edges_in u v h2).1; have hv : V₂ v = true := (T2s.edges_in u v h2).2
          exact ⟨by simp [hu], by simp [hv]⟩
        · rcases hDcut_ends u v h3 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨by simp [hA1V1 u hu], by simp [hA2V2 v hv]⟩
          · exact ⟨by simp [hA2V2 u hu], by simp [hA1V1 v hv]⟩⟩
    have hBG : B.InGraph G := fun u v h => by
      simp only [B, Bool.or_eq_true] at h
      rcases h with (h1 | h2) | h3
      · exact (G.restrict_isSubgraph S) u v (hT1sub u v ((T₁.restrict_isSubgraph V₁) u v h1))
      · exact (G.restrict_isSubgraph _) u v (hT2sub u v ((T₂.restrict_isSubgraph V₂) u v h2))
      · exact ((Bool.and_eq_true _ _).mp h3).1
    have hV_disj : ∀ v, V₁ v = true → V₂ v = false := fun v h1 => by
      cases h2 : V₂ v; · rfl
      · exfalso; have := hV1S v h1; have := hV2S v h2; simp_all
    have hcount_disj : ∀ {α : Type} (l : List α) (p q : α → Bool),
        (∀ x ∈ l, p x = true → q x = false) → l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
      intro α l p q hd; induction l with | nil => rfl | cons x xs ih =>
        simp only [List.countP_cons]; cases hp : p x
        · simp [ih fun y hy => hd y (List.mem_cons_of_mem x hy)]; cases q x <;> simp <;> omega
        · simp [hd x List.mem_cons_self hp, ih fun y hy => hd y (List.mem_cons_of_mem x hy)]; omega
    have hBV : B.vertCount = T1s.vertCount + T2s.vertCount := hcount_disj (List.finRange n) V₁ V₂ fun v _ => hV_disj v
    have hBE : B.edgeCount = T1s.edgeCount + T2s.edgeCount + Dcut.edgeCount := by
      unfold Subgraph.edgeCount
      rw [FinGraph.edgeCount_eq_countP, FinGraph.edgeCount_eq_countP, FinGraph.edgeCount_eq_countP,
          FinGraph.edgeCount_eq_countP,
          hcount_disj (orderedPairs n) (fun p => T1s.graph.adj p.1 p.2 || T2s.graph.adj p.1 p.2)
            (fun p => Dcut.adj p.1 p.2) (fun p _ h12 => by
              cases h3 : Dcut.adj p.1 p.2; · rfl
              · exfalso; have hxor := ((Bool.and_eq_true _ _).mp h3).2
                rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                · have := hV1S p.1 (T1s.edges_in _ _ h1).1; have := hV1S p.2 (T1s.edges_in _ _ h1).2; simp_all
                · have := hV2S p.1 (T2s.edges_in _ _ h2).1; have := hV2S p.2 (T2s.edges_in _ _ h2).2
                  cases hSa : S p.1 <;> cases hSb : S p.2 <;> simp_all),
          hcount_disj (orderedPairs n) (fun p => T1s.graph.adj p.1 p.2) (fun p => T2s.graph.adj p.1 p.2)
            (fun p _ h1 => by
              cases h2 : T2s.graph.adj p.1 p.2; · rfl
              · exfalso; have hv1 : V₁ p.1 = true := (T1s.edges_in _ _ h1).1
                have hv2 : V₂ p.1 = true := (T2s.edges_in _ _ h2).1
                have := hV_disj p.1 hv1; rw [hv2] at this; cases this)]
    have hBge3 : 3 ≤ B.vertCount := by
      have hposV : ∀ (V : Fin n → Bool), (∃ a, V a = true) → 1 ≤ (List.finRange n).countP V := fun V ⟨a, ha⟩ => by
        have hlt := list_countP_lt_of_witness (l := List.finRange n) (p := fun _ => false) (q := V)
          (fun _ _ h => by cases h) (List.mem_finRange a) rfl ha
        rw [list_countP_false] at hlt; exact hlt
      have hge1 : 1 ≤ T1s.vertCount := hposV V₁ (let ⟨a, ha⟩ := hA1_ne; ⟨a, hA1V1 a ha⟩)
      have hge2 : 1 ≤ T2s.vertCount := hposV V₂ (let ⟨b, hb⟩ := hA2_ne; ⟨b, hA2V2 b hb⟩)
      by_cases h3 : 3 ≤ B.vertCount; · exact h3
      · exfalso; have h11 : T1s.vertCount = 1 ∧ T2s.vertCount = 1 := by omega
        have hene : Dcut.edgeAt ⟨0, by omega⟩ ≠ Dcut.edgeAt ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val (Dcut.edgeAt_inj h); simp at this
        have hsp0 := Dcut.edgeAt_spec ⟨0, by omega⟩; have hsp1 := Dcut.edgeAt_spec ⟨1, by omega⟩
        have huniq : ∀ (V : Fin n → Bool) (x y : Fin n),
            (List.finRange n).countP V = 1 → V x = true → V y = true → x = y := fun V x y hc hx hy => by
          by_cases hxy : x = y; · exact hxy
          · exfalso
            have hlt := list_countP_lt_of_witness (l := List.finRange n) (p := fun z => decide (z = x)) (q := V)
              (fun z _ hz => by simp only [decide_eq_true_eq] at hz; subst hz; exact hx)
              (List.mem_finRange y) (decide_eq_false (Ne.symm hxy)) hy
            have := list_countP_singleton (List.nodup_finRange n) (List.mem_finRange x); omega
        rcases hDcut_ends _ _ hsp0.2 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
        rcases hDcut_ends _ _ hsp1.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · exact hene (Prod.ext (huniq V₁ _ _ h11.1 (hA1V1 _ h0a) (hA1V1 _ h1a))
            (huniq V₂ _ _ h11.2 (hA2V2 _ h0b) (hA2V2 _ h1b)))
        · have hx := huniq V₁ _ _ h11.1 (hA1V1 _ h0a) (hA1V1 _ h1b)
          have hy := huniq V₂ _ _ h11.2 (hA2V2 _ h0b) (hA2V2 _ h1a)
          have := hsp0.1; have := hsp1.1; rw [hx, hy] at *; omega
        · have hx := huniq V₂ _ _ h11.2 (hA2V2 _ h0a) (hA2V2 _ h1b)
          have hy := huniq V₁ _ _ h11.1 (hA1V1 _ h0b) (hA1V1 _ h1a)
          have := hsp0.1; have := hsp1.1; rw [hx, hy] at *; omega
        · exact hene (Prod.ext (huniq V₂ _ _ h11.2 (hA2V2 _ h0a) (hA2V2 _ h1a))
            (huniq V₁ _ _ h11.1 (hA1V1 _ h0b) (hA1V1 _ h1b)))
    have hA1_partner : ∀ a, A₁ a = true → ∃ b, A₂ b = true ∧ Dcut.adj a b = true := fun a ha => by
      obtain ⟨b, _, hSb⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp ha).2
      have hD : Dcut.adj a b = true := by
        simp only [Dcut, ((Bool.and_eq_true _ _).mp hSb).2, Bool.true_and]
        have h1 := hA1S a ha; have h2 := ((Bool.and_eq_true _ _).mp hSb).1
        cases hS1 : S a <;> cases hS2 : S b <;> simp_all
      rcases hDcut_ends a b hD with ⟨_, hb⟩ | ⟨hb, _⟩; · exact ⟨b, hb, hD⟩
      · exfalso; have := hA1S a ha; have := hA2S a hb; simp_all
    have hA2_partner : ∀ b, A₂ b = true → ∃ a, A₁ a = true ∧ Dcut.adj b a = true := fun b hb => by
      obtain ⟨a, _, hSa⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hb).2
      have hD : Dcut.adj b a = true := by
        simp only [Dcut, ((Bool.and_eq_true _ _).mp hSa).2, Bool.true_and]
        have h1 := hA2S b hb; have h2 := ((Bool.and_eq_true _ _).mp hSa).1
        cases hS1 : S b <;> cases hS2 : S a <;> simp_all
      rcases hDcut_ends b a hD with ⟨ha, _⟩ | ⟨_, ha⟩
      · exfalso; have := hA2S b hb; have := hA1S b ha; simp_all
      · exact ⟨a, ha, hD⟩
    have hBconn : B.IsConn := by
      rcases hA1_ne with ⟨a0, ha0⟩; obtain ⟨b0, hb0, hD0⟩ := hA1_partner a0 ha0
      refine ⟨⟨a0, by simp [B, hA1V1 a0 ha0]⟩, fun u v hu hv => ?_⟩
      have hra : ∀ x, B.verts x = true → Reachable B.graph x a0 := fun x hx => by
        rcases Bool.or_eq_true_iff.mp hx with h1 | h2
        · exact (hT1s_conn.2 x a0 h1 (hA1V1 a0 ha0)).mono fun _ _ h => by simp [B, h]
        · exact ((hT2s_conn.2 x b0 h2 (hA2V2 b0 hb0)).mono fun _ _ h => by simp [B, h]).trans
            (Reachable.step (by simp [B, Dcut.symm a0 b0 ▸ hD0]) (Reachable.refl a0))
      exact (hra u hu).trans (hra v hv).symm
    have hBbi : B.IsBiconnected := ⟨hBconn, hBge3, fun w hw => by
      rcases Bool.or_eq_true_iff.mp hw with hw1 | hw2
      · have hV2_nw : ∀ x, V₂ x = true → x ≠ w := fun x hx h => by
          subst h; have := hV_disj x hw1; rw [hx] at this; cases this
        exact block_delVert_conn_side hT1f hT1in hT1conn hA1S hT2s_conn hA2V2 hA2_ne hV2_nw
          (fun x => by simp [B, V₁, T2s])
          (fun p q hpq hp hq hpw hqw => by
            have hp' : V₁ p = true := hp; have hq' : V₁ q = true := hq
            dsimp only [Subgraph.delVert, FinGraph.restrict, B, T1s]; simp [hp', hq', hpw, hqw, hpq])
          (fun u v h => by
            have hu : V₂ u = true := (T2s.edges_in u v h).1; have hv : V₂ v = true := (T2s.edges_in u v h).2
            dsimp only [Subgraph.delVert, FinGraph.restrict, B]; simp [hu, hv, hV2_nw u hu, hV2_nw v hv, h])
          (fun a hAa haw => by
            obtain ⟨b, hb, hD⟩ := hA1_partner a hAa
            exact ⟨b, hb, by dsimp only [Subgraph.delVert, FinGraph.restrict, B]
                             simp [hA1V1 a hAa, hA2V2 b hb, haw, hV2_nw b (hA2V2 b hb), hD]⟩)
      · have hV1_nw : ∀ x, V₁ x = true → x ≠ w := fun x hx h => by
          subst h; have := hV_disj x hx; rw [hw2] at this; cases this
        exact block_delVert_conn_side hT2f hT2in hT2conn hA2S hT1s_conn hA1V1 hA1_ne hV1_nw
          (fun x => by simp [B, V₂, T1s, or_comm])
          (fun p q hpq hp hq hpw hqw => by
            have hp' : V₂ p = true := hp; have hq' : V₂ q = true := hq
            dsimp only [Subgraph.delVert, FinGraph.restrict, B, T2s]; simp [hp', hq', hpw, hqw, hpq])
          (fun u v h => by
            have hu : V₁ u = true := (T1s.edges_in u v h).1; have hv : V₁ v = true := (T1s.edges_in u v h).2
            dsimp only [Subgraph.delVert, FinGraph.restrict, B]; simp [hu, hv, hV1_nw u hu, hV1_nw v hv, h])
          (fun b hAb hbw => by
            obtain ⟨a, ha, hD⟩ := hA2_partner b hAb
            exact ⟨a, ha, by dsimp only [Subgraph.delVert, FinGraph.restrict, B]
                             simp [hA1V1 a ha, hA2V2 b hAb, hbw, hV1_nw a (hA1V1 a ha), hD]⟩)⟩
    have hbd := almostTree_biconnected_bound hat hBG hBbi; omega

/-- **Lemma 2 (Nikolaev 2024):** If `G` is an `almost tree (2)` and `v(X), v(Y)` are adjacent
in `CUT(G)`, then `|δ(X Δ Y)| ≤ 3`. -/
theorem lemma2_almostTree2_adjacency {n : Nat} {G : FinGraph n} (hat : IsAlmostTree G 2)
    {X Y : Cut n} (hadj : CutAdj G X Y) : cutCard G (symDiff X Y) ≤ 3 :=
  almostTree_adj_cut_card_le hat hadj

/-- **Lemma 1 (Nikolaev 2024):** If `G` is an `almost tree (1)` (cactus) and `v(X), v(Y)` are
adjacent in `CUT(G)`, then `|δ(X Δ Y)| ≤ 2`. -/
theorem lemma1_cactus_adjacency {n : Nat} {G : FinGraph n} (hat : IsAlmostTree G 1)
    {X Y : Cut n} (hadj : CutAdj G X Y) : cutCard G (symDiff X Y) ≤ 2 :=
  almostTree_adj_cut_card_le hat hadj

/-! ## Section 3: Diameter Bounds (Theorems 4, 6) and `BRM` / `BRM*` Colorings (Theorems 5, 7) -/

/-- General diameter bounds for any `almost tree (k)`:
`⌈(|V| - 1) / (k + 1)⌉ ≤ d(CUT(G)) ≤ |V| - 1`. -/
theorem almostTree_cutDiam_bounds {n k : Nat} {G : FinGraph n} (hat : IsAlmostTree G k) :
    HasCutDiamGe G ((n - 1 + k) / (k + 1)) ∧ HasCutDiamLe G (n - 1) := by
  refine ⟨?_, (connected_cutDiam_le_sub_one G hat.1).1⟩
  obtain ⟨T, hsub, ht⟩ := exists_spanningTree G hat.1
  obtain ⟨S, hSbip⟩ := forest_bipartite T ht.2
  have hcard : n - 1 ≤ cutCard G S := by
    have hTe := tree_edgeCount_add_one ht
    have hsubT : T.edgeCount ≤ cutCard G S := by
      rw [FinGraph.edgeCount_eq_countP]
      have hG : cutCard G S =
          (orderedPairs n).countP (fun p => G.adj p.1 p.2 && xor (S p.1) (S p.2)) := by
        rw [list_countP_and_eq_filter (orderedPairs n) (fun p => G.adj p.1 p.2)]
        change cutCard G S = G.edgeList.countP (fun p => xor (S p.1) (S p.2))
        rw [list_countP_eq_finRange]; rfl
      rw [hG]
      refine list_countP_mono fun p _ hp => ?_
      have hne := hSbip p.1 p.2 hp
      have hxor : xor (S p.1) (S p.2) = true := by cases h1 : S p.1 <;> cases h2 : S p.2 <;> simp_all
      simp [hsub p.1 p.2 hp, hxor]
    omega
  refine ⟨fun _ => false, S, fun len hw => ?_⟩
  have hwalk_ham : ∀ m (A B : Cut n), CutWalk G m A B →
      hammingDist (cutBits G A) (cutBits G B) ≤ m * (k + 1) := by
    intro m A B hw'; induction hw' with
    | @zero A' B' hAB =>
      have hb := (cutVec_eq_iff_cutBits_eq G A' B').mp hAB
      unfold hammingDist; rw [hb]
      rw [list_countP_congr_eq (q := fun _ => false) fun i _ => by cases cutBits G B' i <;> rfl,
          list_countP_false]; exact Nat.zero_le _
    | @step m' A' B' C' hadj _ ih =>
      have hstep := almostTree_adj_cut_card_le hat hadj
      rw [← hammingDist_cutBits] at hstep
      have htri := hammingDist_triangle (cutBits G A') (cutBits G B') (cutBits G C')
      have hmul : (m' + 1) * (k + 1) = m' * (k + 1) + (k + 1) := Nat.succ_mul m' (k + 1); omega
  have hhd := hwalk_ham len (fun _ => false) S hw
  have h0S : hammingDist (cutBits G fun _ => false) (cutBits G S) = cutCard G S := by
    rw [hammingDist_cutBits]; congr 1; funext v; simp [symDiff]
  rw [h0S] at hhd
  have hle : n - 1 + k < (len + 1) * (k + 1) := by rw [Nat.succ_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hle)

/-- **Theorem 4 (Nikolaev 2024):** For every cactus (`almost tree (1)`),
`⌊|V| / 2⌋ ≤ d(CUT(G)) ≤ |V| - 1`. -/
theorem theorem4_cactus_diameter {n : Nat} {G : FinGraph n} (hat : IsAlmostTree G 1) :
    HasCutDiamGe G (n / 2) ∧ HasCutDiamLe G (n - 1) := by
  have h := almostTree_cutDiam_bounds hat; have hn : 0 < n := hat.1.1
  exact ⟨(show (n - 1 + 1) / (1 + 1) = n / 2 by congr 1; omega) ▸ h.1, h.2⟩

/-- **Theorem 6 (Nikolaev 2024, sharpened `[Nikolaev24-E5, P2-4]`):** For every `almost tree (2)`,
`⌊|V| / 3⌋ ≤ ⌈(|V| - 1) / 3⌉ ≤ d(CUT(G)) ≤ |V| - 1`. -/
theorem theorem6_almostTree2_diameter {n : Nat} {G : FinGraph n} (hat : IsAlmostTree G 2) :
    n / 3 ≤ (n + 1) / 3 ∧
    HasCutDiamGe G ((n + 1) / 3) ∧ HasCutDiamGe G (n / 3) ∧ HasCutDiamLe G (n - 1) := by
  have h := almostTree_cutDiam_bounds hat; have hn : 0 < n := hat.1.1
  have hsh : HasCutDiamGe G ((n + 1) / 3) := (show (n - 1 + 2) / (2 + 1) = (n + 1) / 3 by congr 1; omega) ▸ h.1
  have hcmp : n / 3 ≤ (n + 1) / 3 := Nat.div_le_div_right (by omega)
  exact ⟨hcmp, hsh, let ⟨X, Y, hg⟩ := hsh; ⟨X, Y, fun len hw => Nat.le_trans hcmp (hg len hw)⟩, h.2⟩

private def clog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else clog2Aux fuel ((n + 1) / 2) + 1

/-- Ceiling binary logarithm `⌈log₂ n⌉` (smallest `r` with `n ≤ 2^r`). -/
def clog2 (n : Nat) : Nat := clog2Aux n n

private theorem clog2Aux_spec (fuel n : Nat) (hfn : n ≤ fuel) :
    n ≤ 2 ^ clog2Aux fuel n ∧ (1 ≤ n → 2 ^ clog2Aux fuel n < 2 * n) ∧
    (∀ r, n ≤ 2 ^ r → clog2Aux fuel n ≤ r) := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [clog2Aux]
  | succ fuel ih =>
    simp only [clog2Aux]; by_cases h1 : n ≤ 1
    · simp only [h1, ↓reduceIte]
      exact ⟨by simp, fun hn1 => by simp; omega, fun _ _ => Nat.zero_le _⟩
    · simp only [h1, ↓reduceIte]
      have hpos : 1 ≤ (n + 1) / 2 := by omega
      rcases ih ((n + 1) / 2) (by omega) with ⟨hle, hlt, hmin⟩
      refine ⟨by rw [Nat.pow_succ']; omega, fun _ => ?_, fun r hr => ?_⟩
      · cases hq : clog2Aux fuel ((n + 1) / 2) with
        | zero => rw [hq, Nat.pow_zero] at hle; simp only [Nat.pow_succ', Nat.pow_zero]; omega
        | succ r => have hlt' := hlt hpos; rw [hq, Nat.pow_succ'] at hlt'; rw [Nat.pow_succ', Nat.pow_succ']; omega
      · cases r with
        | zero => simp only [Nat.pow_zero] at hr; omega
        | succ r => rw [Nat.pow_succ'] at hr; have := hmin r (by omega); omega

/-- `n ≤ 2 ^ clog2 n`. -/
theorem le_two_pow_clog2 (n : Nat) : n ≤ 2 ^ clog2 n := (clog2Aux_spec n n (Nat.le_refl n)).1

/-- For `1 ≤ n`, `2 ^ clog2 n < 2 * n`. -/
theorem two_pow_clog2_lt_two_mul {n : Nat} (hn : 1 ≤ n) : 2 ^ clog2 n < 2 * n :=
  (clog2Aux_spec n n (Nat.le_refl n)).2.1 hn

/-- For `1 ≤ m`, `2 ^ clog2 (m + 1) ≤ 2 * m` (with exact equality at `m = 2^r`, `[Nikolaev24-E3, P2-4]`). -/
theorem two_pow_clog2_succ_le_two_mul {m : Nat} (hm : 1 ≤ m) : 2 ^ clog2 (m + 1) ≤ 2 * m := by
  have hlt := two_pow_clog2_lt_two_mul (n := m + 1) (by omega); have hge := le_two_pow_clog2 (m + 1)
  have heven : 2 ^ clog2 (m + 1) % 2 = 0 := by
    cases hc : clog2 (m + 1) with | zero => rw [hc, Nat.pow_zero] at hge; omega | succ r => rw [Nat.pow_succ]; omega
  omega

/-- Exact tightness of `Theorem 5`'s bound at every power of two `|E| = 2^r` (`[Nikolaev24-P2-4]`). -/
theorem two_pow_clog2_pow2_eq (r : Nat) : 2 ^ clog2 (2 ^ r + 1) = 2 * 2 ^ r := by
  have hle : clog2 (2 ^ r + 1) ≤ r + 1 := (clog2Aux_spec _ _ (Nat.le_refl _)).2.2 (r + 1)
    (by rw [Nat.pow_succ']; have := Nat.pow_pos (a := 2) (n := r) (by omega); omega)
  have hge := le_two_pow_clog2 (2 ^ r + 1)
  have hgt : r < clog2 (2 ^ r + 1) := by
    by_cases h : clog2 (2 ^ r + 1) ≤ r; · exfalso; have := Nat.pow_le_pow_right (n := 2) (by omega) h; omega
    · omega
  rw [show clog2 (2 ^ r + 1) = r + 1 by omega, Nat.pow_succ']

/-- For `1 ≤ m`, `2 ^ (clog2 m + 1) ≤ 4 * m` (`[Nikolaev24-E3]`). -/
theorem two_pow_clog2_add_one_le_four_mul {m : Nat} (hm : 1 ≤ m) : 2 ^ (clog2 m + 1) ≤ 4 * m := by
  have hlt := two_pow_clog2_lt_two_mul hm; rw [Nat.pow_succ']; omega

/-- Encode a Boolean vector `Fin d → Bool` as an integer `< 2^d`. -/
def bitsToNat : {d : Nat} → (Fin d → Bool) → Nat
  | 0, _ => 0
  | d + 1, f => 2 * bitsToNat (fun i : Fin d => f i.castSucc) + if f ⟨d, Nat.lt_succ_self d⟩ then 1 else 0

/-- `bitsToNat f < 2^d`. -/
theorem bitsToNat_lt {d : Nat} (f : Fin d → Bool) : bitsToNat f < 2 ^ d := by
  induction d with | zero => simp [bitsToNat] | succ d ih =>
    simp only [bitsToNat, Nat.pow_succ']
    have := ih (fun i : Fin d => f i.castSucc); cases f ⟨d, Nat.lt_succ_self d⟩ <;> simp <;> omega

/-- `bitsToNat` is injective. -/
theorem bitsToNat_inj {d : Nat} {f g : Fin d → Bool} (h : bitsToNat f = bitsToNat g) : f = g := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    simp only [bitsToNat] at h
    have hlast : f ⟨d, Nat.lt_succ_self d⟩ = g ⟨d, Nat.lt_succ_self d⟩ := by
      cases hf : f ⟨d, Nat.lt_succ_self d⟩ <;> cases hg : g ⟨d, Nat.lt_succ_self d⟩
      · rfl
      · simp [hf, hg] at h; omega
      · simp [hf, hg] at h; omega
      · rfl
    have hih := ih (show bitsToNat (fun i : Fin d => f i.castSucc) =
      bitsToNat (fun i : Fin d => g i.castSucc) by rw [hlast] at h; omega)
    funext i; by_cases hi : i.val < d; · exact congrFun hih ⟨i.val, hi⟩
    · have hid : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      subst hid; exact hlast

/-- GF(2) vector-matrix product `v · M` (`Fin m → Bool` times `m × d` Boolean matrix). -/
def gf2VecMatProd {m d : Nat} (v : Fin m → Bool) (M : Fin m → Fin d → Bool) : Fin d → Bool :=
  fun j => (List.finRange m).foldl (fun acc e => xor acc (if v e then M e j else false)) false

private theorem boolFoldl_xor_shift {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => cases init <;> rfl
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]; rw [ih (xor init (f a)), ih (f a)]
    cases init <;> cases f a <;> cases l.foldl (fun acc x => xor acc (f x)) false <;> rfl

private theorem boolFoldl_xor_add {α : Type} (l : List α) (f g : α → Bool) :
    xor (l.foldl (fun acc x => xor acc (f x)) false) (l.foldl (fun acc x => xor acc (g x)) false) =
    l.foldl (fun acc x => xor acc (xor (f x) (g x))) false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [boolFoldl_xor_shift l f, boolFoldl_xor_shift l g,
        boolFoldl_xor_shift l (fun x => xor (f x) (g x)), ← ih]
    cases f a <;> cases g a <;> cases l.foldl (fun acc x => xor acc (f x)) false <;>
      cases l.foldl (fun acc x => xor acc (g x)) false <;> rfl

private theorem boolFoldl_xor_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Bool) :
    la.foldl (fun acc a => xor acc (lb.foldl (fun bacc b => xor bacc (f a b)) false)) false =
    lb.foldl (fun bacc b => xor bacc (la.foldl (fun acc a => xor acc (f a b)) false)) false := by
  induction la with
  | nil => induction lb with
    | nil => rfl | cons _ _ ihb => simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]; exact ihb
  | cons a as iha =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [boolFoldl_xor_shift as (fun a' => lb.foldl (fun bacc b => xor bacc (f a' b)) false), iha,
        boolFoldl_xor_add lb (f a) (fun b => as.foldl (fun acc a' => xor acc (f a' b)) false)]
    congr 1; funext bacc b; rw [boolFoldl_xor_shift as (fun a' => f a' b) (f a b)]

/-- Linearity of `gf2VecMatProd` over `GF(2)` XOR. -/
theorem gf2VecMatProd_xor {m d : Nat} (u v : Fin m → Bool) (M : Fin m → Fin d → Bool) (j : Fin d) :
    xor (gf2VecMatProd u M j) (gf2VecMatProd v M j) = gf2VecMatProd (fun e => xor (u e) (v e)) M j := by
  unfold gf2VecMatProd; rw [boolFoldl_xor_add]; congr 1; funext acc e; dsimp only
  rcases Bool.eq_false_or_eq_true (u e) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (v e) with h2 | h2 <;> simp [h1, h2]

private theorem gf2VecMatProd_support_le_two {m d : Nat} {v : Fin m → Bool} (M : Fin m → Fin d → Bool)
    (h1 : 1 ≤ (List.finRange m).countP v) (h2 : (List.finRange m).countP v ≤ 2) :
    (∃ e₁, ∀ j, gf2VecMatProd v M j = M e₁ j) ∨
    (∃ e₁ e₂, e₁ ≠ e₂ ∧ ∀ j, gf2VecMatProd v M j = xor (M e₁ j) (M e₂ j)) := by
  have hfilt : ((List.finRange m).filter v).length = (List.finRange m).countP v :=
    (List.countP_eq_length_filter ..).symm
  have hnd : ((List.finRange m).filter v).Nodup := (List.nodup_finRange m).filter v
  have hfold_filt : ∀ (l : List (Fin m)) (j : Fin d),
      l.foldl (fun acc e => xor acc (if v e then M e j else false)) false =
      (l.filter v).foldl (fun acc e => xor acc (M e j)) false := by
    intro l j; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons, List.filter_cons]; cases hva : v a
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]; exact ih
      · simp only [↓reduceIte, List.foldl_cons, Bool.false_xor]
        rw [boolFoldl_xor_shift l (fun e => if v e then M e j else false) (M a j),
            boolFoldl_xor_shift (l.filter v) (fun e => M e j) (M a j), ih]
  cases hf : (List.finRange m).filter v with
  | nil => rw [hf] at hfilt; simp at hfilt; omega
  | cons e₁ rest => cases rest with
    | nil => left; exact ⟨e₁, fun j => by unfold gf2VecMatProd; rw [hfold_filt, hf]; simp⟩
    | cons e₂ tail => cases tail with
      | nil =>
        rw [hf, List.nodup_cons] at hnd
        right; exact ⟨e₁, e₂, fun h => hnd.1 (h ▸ List.mem_cons_self),
          fun j => by unfold gf2VecMatProd; rw [hfold_filt, hf]; simp⟩
      | cons _ _ => rw [hf] at hfilt; simp at hfilt; omega

/-- Parity (XOR of all bits) of a Boolean vector `Fin d → Bool`. -/
def vecParity {d : Nat} (w : Fin d → Bool) : Bool :=
  (List.finRange d).foldl (fun acc j => xor acc (w j)) false

/-- Parity of `gf2VecMatProd v M` when every row of `M` has odd weight (`vecParity = true`)
equals the parity of the Hamming weight of `v`. -/
theorem vecParity_gf2VecMatProd_odd_rows {m d : Nat} (v : Fin m → Bool) (M : Fin m → Fin d → Bool)
    (hodd : ∀ e : Fin m, vecParity (M e) = true) :
    vecParity (gf2VecMatProd v M) = decide ((List.finRange m).countP v % 2 = 1) := by
  unfold vecParity gf2VecMatProd
  rw [boolFoldl_xor_swap (List.finRange d) (List.finRange m) (fun j e => if v e then M e j else false)]
  have hrow : ∀ e : Fin m,
      (List.finRange d).foldl (fun acc j => xor acc (if v e then M e j else false)) false = v e := fun e => by
    cases hve : v e
    · have hz : ∀ l : List (Fin d), l.foldl (fun acc _ => xor acc false) false = false := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
      simpa using hz (List.finRange d)
    · simpa [vecParity] using hodd e
  have hcongr : (List.finRange m).foldl (fun bacc e => xor bacc
        ((List.finRange d).foldl (fun acc j => xor acc (if v e then M e j else false)) false)) false =
      (List.finRange m).foldl (fun bacc e => xor bacc (v e)) false := by congr 1; funext bacc e; rw [hrow e]
  rw [hcongr]
  suffices ∀ (l : List (Fin m)) (b : Bool),
      l.foldl (fun acc e => xor acc (v e)) b = xor b (decide (l.countP v % 2 = 1)) by
    simpa using this (List.finRange m) false
  intro l; induction l with | nil => intro b; cases b <;> rfl | cons x xs ih =>
    intro b; simp only [List.foldl_cons, List.countP_cons, ih]
    by_cases hmod : xs.countP v % 2 = 1
    · have hmod' : (xs.countP v + 1) % 2 ≠ 1 := (by omega)
      cases v x <;> cases b <;> simp [hmod, hmod']
    · have hmod' : (xs.countP v + 1) % 2 = 1 := (by omega)
      cases v x <;> cases b <;> simp [hmod, hmod']

private theorem nat_eq_of_testBit_lt {r a b : Nat} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (h : ∀ k, k < r → a.testBit k = b.testBit k) : a = b := by
  induction r generalizing a b with
  | zero => simp only [Nat.pow_zero] at ha hb; omega
  | succ r ih =>
    rw [Nat.pow_succ'] at ha hb; have h0 := h 0 (Nat.zero_lt_succ r); simp only [Nat.testBit_zero] at h0
    have hmod : a % 2 = b % 2 := by
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := (by omega)
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := (by omega)
      rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all
    have hdiv : a / 2 = b / 2 := ih (by omega) (by omega) fun k hk => by
      have := h (k + 1) (by omega); simpa [Nat.testBit_succ] using this
    omega

private theorem cutCard_symDiff_pos_of_cutAdj {n : Nat} {G : FinGraph n} {X Y : Cut n}
    (hadj : CutAdj G X Y) : 1 ≤ cutCard G (symDiff X Y) := by
  by_cases h0 : cutCard G (symDiff X Y) = 0
  · exfalso; apply hadj.ne; rw [cutVec_eq_iff_cutBits_eq]; funext e
    cases hx : xor (cutBits G X e) (cutBits G Y e)
    · cases h1 : cutBits G X e <;> cases h2 : cutBits G Y e <;> simp_all
    · exfalso
      have hlt := list_countP_lt_of_witness (l := List.finRange G.edgeCount) (p := fun _ => false)
        (q := cutBits G (symDiff X Y)) (fun _ _ h => by cases h) (List.mem_finRange e) rfl
        (by rw [cutBits_symDiff]; exact hx)
      rw [list_countP_false] at hlt; unfold cutCard at h0; omega
  · omega

private theorem gf2_color_diff_zero {n d : Nat} {G : FinGraph n}
    (M : Fin G.edgeCount → Fin d → Bool) {X Y : Cut n}
    (heq : (⟨bitsToNat (gf2VecMatProd (cutBits G X) M), bitsToNat_lt _⟩ : Fin (2 ^ d)) =
           ⟨bitsToNat (gf2VecMatProd (cutBits G Y) M), bitsToNat_lt _⟩) :
    ∀ j : Fin d, gf2VecMatProd (cutBits G (symDiff X Y)) M j = false := fun j => by
  rw [cutBits_symDiff, ← gf2VecMatProd_xor, bitsToNat_inj (congrArg Fin.val heq)]
  cases gf2VecMatProd (cutBits G Y) M j <;> rfl

/-- Exact `|E| × ⌈log₂(|E| + 1)⌉` Binary Representation Matrix `BRM` (`[Nikolaev24-E3]`):
row `e` (`0 ≤ e < m`) is the MSB-first binary expansion of `e + 1`. -/
def brmMatrix (m : Nat) (e : Fin m) (j : Fin (clog2 (m + 1))) : Bool :=
  (e.val + 1).testBit (clog2 (m + 1) - 1 - j.val)

/-- **Theorem 5 (Nikolaev 2024, guarded `|E| ≥ 1`, `[Nikolaev24-E3]`):** For any cactus
(`almost tree (1)`) `G` with `|E| ≥ 1`, `ω(CUT(G)) ≤ χ(CUT(G)) ≤ 2^{⌈log₂(|E|+1)⌉} ≤ 2|E|`. -/
theorem theorem5_cactus_clique {n : Nat} {G : FinGraph n} (hat : IsAlmostTree G 1)
    (hE : 1 ≤ G.edgeCount) :
    HasCutChromLe G (2 ^ clog2 (G.edgeCount + 1)) ∧
    HasCutCliqueLe G (2 ^ clog2 (G.edgeCount + 1)) ∧
    2 ^ clog2 (G.edgeCount + 1) ≤ 2 * G.edgeCount := by
  let col : Cut n → Fin (2 ^ clog2 (G.edgeCount + 1)) := fun S =>
    ⟨bitsToNat (gf2VecMatProd (cutBits G S) (brmMatrix G.edgeCount)), bitsToNat_lt _⟩
  have hprop : IsProperCutColoring G (2 ^ clog2 (G.edgeCount + 1)) col := fun X Y hadj heq => by
    have hzero := gf2_color_diff_zero (brmMatrix G.edgeCount) heq
    have hlt_pow : ∀ e : Fin G.edgeCount, e.val + 1 < 2 ^ clog2 (G.edgeCount + 1) := fun e => by
      have := le_two_pow_clog2 (G.edgeCount + 1); have := e.isLt; omega
    rcases gf2VecMatProd_support_le_two (brmMatrix G.edgeCount)
        (cutCard_symDiff_pos_of_cutAdj hadj) (lemma1_cactus_adjacency hat hadj) with ⟨e₁, he₁⟩ | ⟨e₁, e₂, hne, he12⟩
    · have := nat_eq_of_testBit_lt (hlt_pow e₁) (Nat.pow_pos (by omega)) fun k hk => by
        let j : Fin (clog2 (G.edgeCount + 1)) := ⟨clog2 (G.edgeCount + 1) - 1 - k, by omega⟩
        have hj := hzero j; rw [he₁ j] at hj
        simpa [brmMatrix, show clog2 (G.edgeCount + 1) - 1 - j.val = k by dsimp only [j]; omega] using hj
      omega
    · have := nat_eq_of_testBit_lt (hlt_pow e₁) (hlt_pow e₂) fun k hk => by
        let j : Fin (clog2 (G.edgeCount + 1)) := ⟨clog2 (G.edgeCount + 1) - 1 - k, by omega⟩
        have hj := hzero j; rw [he12 j] at hj
        simp only [brmMatrix, show clog2 (G.edgeCount + 1) - 1 - j.val = k by dsimp only [j]; omega] at hj
        cases h1 : (e₁.val + 1).testBit k <;> cases h2 : (e₂.val + 1).testBit k <;> simp_all
      exact hne (Fin.ext (by omega))
  exact ⟨⟨col, hprop⟩, hasCutCliqueLe_of_hasCutChromLe ⟨col, hprop⟩, two_pow_clog2_succ_le_two_mul hE⟩

/-- Exact `|E| × (⌈log₂ |E|⌉ + 1)` Modified Binary Representation Matrix `BRM*` (`[Nikolaev24-E3]`):
row `e` (`0 ≤ e < m`) is `(b_e, n_e)` where `b_e` is the MSB-first `⌈log₂ m⌉`-bit binary expansion
of `e` and `n_e` enforces odd Hamming weight. -/
def brmStarMatrix (m : Nat) (e : Fin m) (j : Fin (clog2 m + 1)) : Bool :=
  if _ : j.val < clog2 m then e.val.testBit (clog2 m - 1 - j.val)
  else !vecParity (fun k : Fin (clog2 m) => e.val.testBit (clog2 m - 1 - k.val))

/-- Every row of `brmStarMatrix m` has odd Hamming weight (`vecParity = true`). -/
theorem brmStarMatrix_odd_weight (m : Nat) (e : Fin m) : vecParity (brmStarMatrix m e) = true := by
  unfold vecParity
  have hr : List.finRange (clog2 m + 1) =
      (List.finRange (clog2 m)).map Fin.castSucc ++ [⟨clog2 m, Nat.lt_succ_self _⟩] := by
    apply List.ext_getElem; · simp
    · intro k hk1 _; simp only [List.length_finRange] at hk1
      by_cases hk : k < clog2 m; · simp [List.getElem_append_left, hk]
      · have hke : k = clog2 m := (by omega)
        subst hke; simp
  rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  have hpre : (List.finRange (clog2 m)).foldl (fun acc x => xor acc (brmStarMatrix m e x.castSucc)) false =
      vecParity (fun k : Fin (clog2 m) => e.val.testBit (clog2 m - 1 - k.val)) := by
    unfold vecParity; congr 1; funext acc x; simp [brmStarMatrix, Fin.castSucc, x.isLt]
  rw [hpre]
  have hnot : ¬ ((⟨clog2 m, Nat.lt_succ_self (clog2 m)⟩ : Fin (clog2 m + 1)).val < clog2 m) := Nat.lt_irrefl _
  simp only [brmStarMatrix, hnot, ↓reduceDIte]
  cases vecParity (fun k : Fin (clog2 m) => e.val.testBit (clog2 m - 1 - k.val)) <;> rfl

/-- **Theorem 7 (Nikolaev 2024, guarded `|E| ≥ 1`, `[Nikolaev24-E3]`):** For any `almost tree (2)`
`G` with `|E| ≥ 1`, `ω(CUT(G)) ≤ χ(CUT(G)) ≤ 2^{⌈log₂ |E|⌉ + 1} ≤ 4|E|`. -/
theorem theorem7_almostTree2_clique {n : Nat} {G : FinGraph n} (hat : IsAlmostTree G 2)
    (hE : 1 ≤ G.edgeCount) :
    HasCutChromLe G (2 ^ (clog2 G.edgeCount + 1)) ∧
    HasCutCliqueLe G (2 ^ (clog2 G.edgeCount + 1)) ∧
    2 ^ (clog2 G.edgeCount + 1) ≤ 4 * G.edgeCount := by
  let col : Cut n → Fin (2 ^ (clog2 G.edgeCount + 1)) := fun S =>
    ⟨bitsToNat (gf2VecMatProd (cutBits G S) (brmStarMatrix G.edgeCount)), bitsToNat_lt _⟩
  have hprop : IsProperCutColoring G (2 ^ (clog2 G.edgeCount + 1)) col := fun X Y hadj heq => by
    have hzero := gf2_color_diff_zero (brmStarMatrix G.edgeCount) heq
    have hle3 := lemma2_almostTree2_adjacency hat hadj
    have hpar0 : vecParity (gf2VecMatProd (cutBits G (symDiff X Y)) (brmStarMatrix G.edgeCount)) = false := by
      unfold vecParity
      have hz : ∀ l : List (Fin (clog2 G.edgeCount + 1)), l.foldl (fun acc j =>
          xor acc (gf2VecMatProd (cutBits G (symDiff X Y)) (brmStarMatrix G.edgeCount) j)) false = false := by
        intro l; induction l with | nil => rfl | cons x _ ih => simp [List.foldl_cons, hzero x, ih]
      exact hz _
    have hpar_eq := vecParity_gf2VecMatProd_odd_rows (cutBits G (symDiff X Y))
      (brmStarMatrix G.edgeCount) (brmStarMatrix_odd_weight G.edgeCount)
    rw [hpar0] at hpar_eq
    have heven : cutCard G (symDiff X Y) % 2 = 0 := by
      unfold cutCard; have hdec := hpar_eq.symm; rw [decide_eq_false_iff_not] at hdec; omega
    rcases gf2VecMatProd_support_le_two (brmStarMatrix G.edgeCount)
        (cutCard_symDiff_pos_of_cutAdj hadj) (by unfold cutCard at hle3 heven; omega) with
        ⟨e₁, he₁⟩ | ⟨e₁, e₂, hne, he12⟩
    · have heq0 : vecParity (brmStarMatrix G.edgeCount e₁) = false := by
        rw [show brmStarMatrix G.edgeCount e₁ =
          gf2VecMatProd (cutBits G (symDiff X Y)) (brmStarMatrix G.edgeCount) from funext fun j => (he₁ j).symm]
        exact hpar0
      rw [brmStarMatrix_odd_weight G.edgeCount e₁] at heq0; cases heq0
    · have hlt_pow : ∀ e : Fin G.edgeCount, e.val < 2 ^ clog2 G.edgeCount :=
        fun e => Nat.lt_of_lt_of_le e.isLt (le_two_pow_clog2 G.edgeCount)
      exact hne (Fin.ext (nat_eq_of_testBit_lt (hlt_pow e₁) (hlt_pow e₂) fun k hk => by
        let j : Fin (clog2 G.edgeCount + 1) := ⟨clog2 G.edgeCount - 1 - k, by omega⟩
        have hj := hzero j; rw [he12 j] at hj
        simp only [brmStarMatrix, show j.val < clog2 G.edgeCount by dsimp only [j]; omega, ↓reduceDIte,
          show clog2 G.edgeCount - 1 - j.val = k by dsimp only [j]; omega] at hj
        cases h1 : e₁.val.testBit k <;> cases h2 : e₂.val.testBit k <;> simp_all))
  exact ⟨⟨col, hprop⟩, hasCutCliqueLe_of_hasCutChromLe ⟨col, hprop⟩, two_pow_clog2_add_one_le_four_mul hE⟩

end PNP.Nikolaev24SparseCutsAndBRMCore
