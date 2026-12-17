/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Nikolaev24KPartiteDiameterCliqueTheorem

/-!
# Cut Polytope 1-Skeleton Atlas, Cactus Equivalence, and Complexity Bridges (Nikolaev 2024)

This zero-`Mathlib` (`ℚ`-rational) atlas module completes the formalization of Andrei V. Nikolaev,
*"On 1-skeleton of the cut polytopes"*, *MOTOR 2024*, Springer LNCS 14766,
`doi:10.1007/978-3-031-62792-7_10` (`arXiv:2402.13591v1`):

1. **Cactus / Almost-Tree-`(1)` Equivalence (`Section 1`):**
   Simple-cycle subgraphs (`IsCycleSubgraph`), edge-disjoint-cycle cacti (`IsCactus`), and the full
   biconditional `IsCactus G ↔ IsAlmostTree G 1` together with `IsCactus` wrappers for Lemma 1 and
   Theorems 4–5.
2. **Cycle Graph `C_n` Tightness (`Section 2`, Section 4.2):**
   Exact edge count `|E(C_n)| = n`, cactus membership `IsAlmostTree (cycleGraph n) 1`,
   exact diameter `d(CUT(C_n)) = ⌊n / 2⌋`, and clique lower bound `ω(CUT(C_n)) ≥ n`.
3. **1-Skeleton Complexity Bridges (`Section 3`, Section 1):**
   Dantzig (1991) simplex pivot-walk diameter lower bound and Bondarenko (1983/1993) direct-type
   clique elimination lower bound (paired with the Table 1 `K_{s,s}` phase transition from M3).
4. **Kernel-Checked Errata Suite and Unified Atlas (`Section 4`):**
   Complete concrete witnesses for all adversarial repairs (`[Nikolaev24-E1..E6, P2-1..4]`)
   bundled in `Nikolaev24CutPolytope1SkeletonPackage` and proved in
   `nikolaev24_cutPolytope1Skeleton_atlas`.
-/

set_option autoImplicit false

namespace PNP.Nikolaev24CutPolytope1SkeletonAtlas

open PNP.ErmelWalter18OrderedParityCore
open PNP.Nikolaev24CutPolytopeAdjacencyCore
open PNP.Nikolaev24SparseCutsAndBRMCore
open PNP.Nikolaev24KPartiteDiameterCliqueTheorem

private theorem bool_not_t {b : Bool} (h : (!b) = true) : b = false := by cases b <;> simp_all
private theorem bool_not_f {b : Bool} (h : (!b) = false) : b = true := by cases b <;> simp_all

/-! ## Section 1: Cactus / Almost-Tree-`(1)` Biconditional Equivalence -/

/-- A simple cycle subgraph: connected, `|V(C)| ≥ 3`, and every active vertex has degree `2`. -/
def IsCycleSubgraph {n : Nat} (C : Subgraph n) : Prop :=
  C.IsConn ∧ 3 ≤ C.vertCount ∧ ∀ v : Fin n, C.verts v = true → deg C.graph v = 2

/-- A cactus graph: connected graph in which every edge belongs to at most one simple cycle. -/
def IsCactus {n : Nat} (G : FinGraph n) : Prop :=
  IsConnected G ∧
  ∀ C₁ C₂ : Subgraph n, C₁.InGraph G → C₂.InGraph G →
    IsCycleSubgraph C₁ → IsCycleSubgraph C₂ →
    (∃ a b : Fin n, C₁.graph.adj a b = true ∧ C₂.graph.adj a b = true) →
    C₁.graph = C₂.graph

/-- Every simple cycle `C` satisfies `C.edgeCount = C.vertCount`. -/
theorem IsCycleSubgraph.edgeCount_eq_vertCount {n : Nat} {C : Subgraph n} (hc : IsCycleSubgraph C) :
    C.edgeCount = C.vertCount := by
  have hsum := sum_deg_eq_two_mul_edgeCount C.graph
  have hdeg : ∀ v : Fin n, deg C.graph v =
      (if C.verts v then 1 else 0) + (if C.verts v then 1 else 0) := fun v => by
    cases hv : C.verts v
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; unfold deg
      rw [list_countP_congr_eq (q := fun _ => false) fun u _ => by
        cases h : C.graph.adj v u
        · rfl
        · exfalso; have := (C.edges_in v u h).1; rw [hv] at this; cases this]
      exact list_countP_false _
    · simp only [↓reduceIte]; exact hc.2.2 v hv
  have heq : (List.finRange n).foldl (fun acc v => acc + deg C.graph v) 0 =
      (List.finRange n).foldl (fun acc v => acc + ((if C.verts v then 1 else 0) +
        (if C.verts v then 1 else 0))) 0 := by congr 1; funext acc v; rw [hdeg v]
  rw [heq, list_foldl_add_add, list_foldl_add_ite_one] at hsum
  unfold Subgraph.edgeCount Subgraph.vertCount; omega

/-- Deleting any edge `(w, x)` from a simple cycle `C` yields a connected forest spanning `C.verts`. -/
theorem IsCycleSubgraph.delEdge_conn_forest {n : Nat} {C : Subgraph n} (hc : IsCycleSubgraph C)
    {w x : Fin n} (hwx : C.graph.adj w x = true) :
    let D : Subgraph n := ⟨C.verts, C.graph.delEdge w x, fun u v h =>
      C.edges_in u v (C.graph.delEdge_isSubgraph w x u v h)⟩
    D.IsConn ∧ IsForest D.graph := by
  intro D
  have hconn_wx : Reachable D.graph w x := by
    by_cases h : Reachable D.graph w x
    · exact h
    · exfalso
      let K : Fin n → Bool := fun u => reachBool D.graph w u
      let G_K := D.graph.restrict K
      have hKw : K w = true := (reachBool_eq_true_iff D.graph w w).mpr (Reachable.refl w)
      have hKx : K x = false := by
        cases hx : K x with | false => rfl | true => exact absurd ((reachBool_eq_true_iff D.graph w x).mp hx) h
      have hKsub : ∀ u, K u = true → C.verts u = true := fun u hu => by
        cases ((reachBool_eq_true_iff D.graph w u).mp hu).symm with
        | refl => exact (C.edges_in w x hwx).1 | step hadj _ => exact (D.edges_in _ _ hadj).1
      have hdeg_GK : ∀ u : Fin n, deg G_K u =
          if u = w then 1 else if K u then 2 else 0 := fun u => by
        by_cases huw : u = w
        · subst u; simp only [↓reduceIte]
          have hCdeg := hc.2.2 w (C.edges_in w x hwx).1
          have hDdeg := deg_delEdge C.graph hwx w; simp only [true_or, decide_true, ↓reduceIte] at hDdeg
          change deg C.graph w = deg D.graph w + 1 at hDdeg
          have hEq : deg G_K w = deg D.graph w := list_countP_congr_eq fun y _ => by
            simp only [G_K, FinGraph.restrict, hKw, Bool.true_and]
            cases hwy : D.graph.adj w y
            · simp
            · have hKy : K y = true := (reachBool_eq_true_iff D.graph w y).mpr
                (Reachable.step hwy (Reachable.refl y)); simp [hKy]
          omega
        · simp only [huw, ↓reduceIte]; cases hKu : K u
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold deg
            rw [list_countP_congr_eq (q := fun _ => false) fun y _ => by simp [G_K, FinGraph.restrict, hKu]]
            exact list_countP_false _
          · simp only [↓reduceIte]
            have hux : u ≠ x := fun he => by subst he; rw [hKu] at hKx; cases hKx
            have hEq : deg G_K u = deg C.graph u := list_countP_congr_eq fun y _ => by
              have hs : sameUnorderedEdge u y w x = false := by
                simp only [sameUnorderedEdge, decide_eq_false_iff_not]
                rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                · exact huw h1
                · exact hux h1
              simp only [G_K, D, FinGraph.restrict, FinGraph.delEdge, hKu, hs, Bool.true_and,
                Bool.not_false, Bool.and_true]
              cases huy : C.graph.adj u y
              · simp
              · have hKy : K y = true := (reachBool_eq_true_iff D.graph w y).mpr
                  (((reachBool_eq_true_iff D.graph w u).mp hKu).trans
                    (Reachable.step (by simp [D, FinGraph.delEdge, huy, hs]) (Reachable.refl y)))
                simp [hKy]
            rw [hEq]; exact hc.2.2 u (hKsub u hKu)
      have hpar : ∀ (l : List (Fin n)), l.Nodup → w ∈ l →
          (l.foldl (fun a u => a + deg G_K u) 0) % 2 = 1 := by
        intro l hnd hwl; induction l with
        | nil => cases hwl
        | cons z zs ih =>
          rw [List.nodup_cons] at hnd; simp only [List.foldl_cons, Nat.zero_add]; rw [list_foldl_add_shift zs (deg G_K)]
          by_cases hzw : z = w
          · subst z; rw [hdeg_GK w]; simp only [↓reduceIte]
            have heven : ∀ (r : List (Fin n)), w ∉ r → (r.foldl (fun a u => a + deg G_K u) 0) % 2 = 0 := by
              intro r hr; induction r with
              | nil => rfl
              | cons u us ihu =>
                simp only [List.foldl_cons, Nat.zero_add]; rw [list_foldl_add_shift us (deg G_K)]
                have huw : u ≠ w := fun h => hr (h ▸ List.mem_cons_self)
                rw [hdeg_GK u]; simp only [huw, ↓reduceIte]
                have := ihu (fun h => hr (List.mem_cons_of_mem u h)); cases K u <;> simp <;> omega
            have := heven zs hnd.1; omega
          · rw [hdeg_GK z]; simp only [hzw, ↓reduceIte]
            have := ih hnd.2 ((List.mem_cons.mp hwl).resolve_left (Ne.symm hzw)); cases K z <;> simp <;> omega
      have hodd := hpar (List.finRange n) (List.nodup_finRange n) (List.mem_finRange w)
      have hev := sum_deg_eq_two_mul_edgeCount G_K; omega
  have hDconn : D.IsConn := ⟨hc.1.1, fun u v hu hv =>
    reachable_delEdge_of_reachable C.graph hconn_wx u v (hc.1.2 u v hu hv)⟩
  obtain ⟨F, hFD, hFf, hFr⟩ := exists_spanningForest D.graph
  have hFe : F.edgeCount + 1 = C.vertCount := subgraph_spanning_forest_edgeCount D hDconn hFf hFr
  have hDe : D.edgeCount + 1 = C.vertCount := by
    have h1 : D.edgeCount + 1 = C.edgeCount := C.graph.edgeCount_delEdge hwx
    have h2 := hc.edgeCount_eq_vertCount; omega
  have hF_eq : F = D.graph := FinGraph.ext fun u v => by
    cases hDu : D.graph.adj u v <;> cases hFu : F.adj u v
    · rfl
    · exfalso; have := hFD u v hFu; rw [hDu] at this; cases this
    · exfalso; obtain ⟨i, hi⟩ := D.graph.exists_edgeIdx_symm hDu
      have hlt : F.edgeCount < D.edgeCount := by
        rw [Subgraph.edgeCount, FinGraph.edgeCount_eq_countP, FinGraph.edgeCount_eq_countP]
        have hmem : D.graph.edgeAt i ∈ orderedPairs n := (mem_orderedPairs_iff _).mpr (D.graph.edgeAt_spec i).1
        have hf : F.adj (D.graph.edgeAt i).1 (D.graph.edgeAt i).2 = false := by
          rcases hi with h1 | h2
          · rw [h1]; exact hFu
          · rw [h2, F.symm]; exact hFu
        exact list_countP_lt_of_witness (fun p _ hp => hFD p.1 p.2 hp) hmem hf (D.graph.edgeAt_spec i).2
      omega
    · rfl
  exact ⟨hDconn, hF_eq ▸ hFf⟩

/-- Every simple cycle is 2-connected. -/
theorem IsCycleSubgraph.isBiconnected {n : Nat} {C : Subgraph n} (hc : IsCycleSubgraph C) :
    C.IsBiconnected := by
  refine ⟨hc.1, hc.2.1, fun w hw => ?_⟩
  have hpos : 0 < (List.finRange n).countP (C.graph.adj w) := by have := hc.2.2 w hw; unfold deg at this; omega
  obtain ⟨x, _, hwx⟩ := exists_mem_of_countP_pos hpos
  have hD := hc.delEdge_conn_forest hwx
  have hDdeg1 : deg (C.graph.delEdge w x) w = 1 := by
    have h1 := deg_delEdge C.graph hwx w; simp only [true_or, decide_true, ↓reduceIte] at h1
    have h2 := hc.2.2 w hw; omega
  have huniq_nbr : ∀ y₁ y₂, (C.graph.delEdge w x).adj w y₁ = true →
      (C.graph.delEdge w x).adj w y₂ = true → y₁ = y₂ := fun y₁ y₂ h1 h2 => by
    by_cases h : y₁ = y₂
    · exact h
    · exfalso
      have hlt := list_countP_lt_of_witness (l := List.finRange n)
        (p := fun z => decide (z = y₁)) (q := (C.graph.delEdge w x).adj w)
        (fun z _ hz => by simp only [decide_eq_true_eq] at hz; rw [hz]; exact h1)
        (List.mem_finRange y₂) (decide_eq_false (Ne.symm h)) h2
      have := list_countP_singleton (List.nodup_finRange n) (List.mem_finRange y₁); unfold deg at hDdeg1; omega
  have hno_w : ∀ (p : List (Fin n)) (u v : Fin n), IsWalk (C.graph.delEdge w x) p → p.Nodup →
      p.head? = some u → p.getLast? = some v → u ≠ w → v ≠ w → w ∉ p := by
    intro p; induction p with
    | nil => intro _ _ hp; cases hp
    | cons a rest ih =>
      intro u v hp hnd hh hl hu hv hmem; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases rest with
      | nil => simp only [List.mem_singleton] at hmem; exact hu hmem.symm
      | cons b tail =>
        rw [List.nodup_cons] at hnd; rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hu rfl
        · cases tail with
          | nil => simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
                   subst hl; simp only [List.mem_singleton] at hmem'; exact hv hmem'.symm
          | cons c _ =>
            by_cases hbw : b = w
            · subst b; have hac := huniq_nbr a c ((C.graph.delEdge w x).symm a w ▸ hp.1) hp.2.1
              subst hac; exact hnd.1 (List.mem_cons_of_mem w List.mem_cons_self)
            · exact ih b v hp.2 hnd.2 rfl (by simpa using hl) hbw hv hmem'
  have hwalk_del : ∀ (p : List (Fin n)) (u v : Fin n), IsWalk (C.graph.delEdge w x) p →
      p.head? = some u → p.getLast? = some v → w ∉ p → Reachable (C.delVert w).graph u v := by
    intro p; induction p with
    | nil => intro _ _ hp; cases hp
    | cons a rest ih =>
      intro u v hp hh hl hnw; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases rest with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact Reachable.refl a
      | cons b _ =>
        have haw : a ≠ w := fun h => hnw (h ▸ List.mem_cons_self)
        have hbw : b ≠ w := fun h => hnw (h ▸ List.mem_cons_of_mem a List.mem_cons_self)
        have habC := C.graph.delEdge_isSubgraph w x a b hp.1
        have habD : (C.delVert w).graph.adj a b = true := by
          simp [Subgraph.delVert, FinGraph.restrict, (C.edges_in a b habC).1, (C.edges_in a b habC).2, haw, hbw, habC]
        exact Reachable.step habD (ih b v hp.2 rfl (by simpa using hl) fun hm => hnw (List.mem_cons_of_mem a hm))
  refine ⟨⟨x, by simp [Subgraph.delVert, (C.edges_in w x hwx).2, Ne.symm (C.graph.adj_ne hwx)]⟩, fun u v hu hv => ?_⟩
  simp only [Subgraph.delVert, Bool.and_eq_true, decide_eq_true_eq] at hu hv
  obtain ⟨p, hpw, hpnd, hph, hpl⟩ := reachable_to_nodup_walk (hD.1.2 u v hu.1 hv.1)
  exact hwalk_del p u v hpw hph hpl (hno_w p u v hpw hpnd hph hpl hu.2 hv.2)

/-- Every `almost tree (1)` is a cactus (Nikolaev 2024, Section 4). -/
theorem isAlmostTree_one_imp_isCactus {n : Nat} {G : FinGraph n} (hat : IsAlmostTree G 1) :
    IsCactus G := by
  refine ⟨hat.1, fun C₁ C₂ h1G h2G hc1 hc2 ⟨a, b, hab1, hab2⟩ => ?_⟩
  by_cases heq : C₁.graph = C₂.graph
  · exact heq
  · exfalso
    have hab : a ≠ b := C₁.graph.adj_ne hab1
    have hbi1 := hc1.isBiconnected; have hbi2 := hc2.isBiconnected
    let B : Subgraph n := ⟨fun v => C₁.verts v || C₂.verts v,
      ⟨fun u v => C₁.graph.adj u v || C₂.graph.adj u v, fun u v => by rw [C₁.graph.symm u v, C₂.graph.symm u v],
       fun v => by simp [C₁.graph.loopless v, C₂.graph.loopless v]⟩,
      fun u v h => (Bool.or_eq_true_iff.mp h).elim
        (fun h1 => ⟨by simp [(C₁.edges_in u v h1).1], by simp [(C₁.edges_in u v h1).2]⟩)
        (fun h2 => ⟨by simp [(C₂.edges_in u v h2).1], by simp [(C₂.edges_in u v h2).2]⟩)⟩
    have hBG : B.InGraph G := fun u v h => (Bool.or_eq_true_iff.mp h).elim (h1G u v) (h2G u v)
    have hBconn : B.IsConn := ⟨⟨a, by simp [B, (C₁.edges_in a b hab1).1]⟩, fun u v hu hv => by
      have hra : ∀ x, B.verts x = true → Reachable B.graph x a := fun x hx => (Bool.or_eq_true_iff.mp hx).elim
        (fun h1 => (hc1.1.2 x a h1 (C₁.edges_in a b hab1).1).mono fun _ _ h => by simp [B, h])
        (fun h2 => (hc2.1.2 x a h2 (C₂.edges_in a b hab2).1).mono fun _ _ h => by simp [B, h])
      exact (hra u hu).trans (hra v hv).symm⟩
    have hBbi : B.IsBiconnected := ⟨hBconn,
      by have : C₁.vertCount ≤ B.vertCount := list_countP_mono fun v _ hv => by simp [B, hv]
         have := hc1.2.1; omega,
      fun w _ => by
        have hsurv : ∃ s : Fin n, s ≠ w ∧ C₁.verts s = true ∧ C₂.verts s = true := by
          by_cases haw : a = w
          · subst a; exact ⟨b, Ne.symm hab, (C₁.edges_in w b hab1).2, (C₂.edges_in w b hab2).2⟩
          · exact ⟨a, haw, (C₁.edges_in a b hab1).1, (C₂.edges_in a b hab2).1⟩
        rcases hsurv with ⟨s, hsw, hs1, hs2⟩
        have hside : ∀ (C : Subgraph n), C.IsBiconnected → (∀ v, C.verts v = true → B.verts v = true) →
            C.graph.IsSubgraph B.graph → ∀ x, C.verts x = true → x ≠ w → C.verts s = true →
            Reachable (B.delVert w).graph x s := fun C hbi hV hE x hx hxw hsC => by
          cases hCw : C.verts w
          · exact (hbi.1.2 x s hx hsC).mono fun p q hpq => by
              have hp := (C.edges_in p q hpq).1; have hq := (C.edges_in p q hpq).2
              have hpw : p ≠ w := fun h => by subst h; rw [hp] at hCw; cases hCw
              have hqw : q ≠ w := fun h => by subst h; rw [hq] at hCw; cases hCw
              simp [Subgraph.delVert, FinGraph.restrict, hV p hp, hV q hq, hpw, hqw, hE p q hpq]
          · exact ((hbi.2.2 w hCw).2 x s (by simp [Subgraph.delVert, hx, hxw])
              (by simp [Subgraph.delVert, hsC, hsw])).mono fun u v h => by
                simp only [Subgraph.delVert, FinGraph.restrict, Bool.and_eq_true] at h ⊢
                exact ⟨⟨⟨hV u h.1.1.1, h.1.1.2⟩, ⟨hV v h.1.2.1, h.1.2.2⟩⟩, hE u v h.2⟩
        refine ⟨⟨s, by simp [Subgraph.delVert, B, hs1, hsw]⟩, fun u v hu hv => ?_⟩
        have hrs : ∀ x, (B.delVert w).verts x = true → Reachable (B.delVert w).graph x s := fun x hx => by
          simp only [Subgraph.delVert, B, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx
          exact hx.1.elim
            (fun h1 => hside C₁ hbi1 (fun _ h => by simp [B, h]) (fun _ _ h => by simp [B, h]) x h1 hx.2 hs1)
            (fun h2 => hside C₂ hbi2 (fun _ h => by simp [B, h]) (fun _ _ h => by simp [B, h]) x h2 hx.2 hs2)
        exact (hrs u hu).trans (hrs v hv).symm⟩
    let I : Subgraph n := ⟨fun v => C₁.verts v && C₂.verts v,
      ⟨fun u v => C₁.graph.adj u v && C₂.graph.adj u v, fun u v => by rw [C₁.graph.symm u v, C₂.graph.symm u v],
       fun v => by simp [C₁.graph.loopless v]⟩,
      fun u v h => by rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
                      exact ⟨by simp [(C₁.edges_in u v h1).1, (C₂.edges_in u v h2).1],
                             by simp [(C₁.edges_in u v h1).2, (C₂.edges_in u v h2).2]⟩⟩
    have hIf : IsForest I.graph := by
      have hsub_del : ∀ (C A : Subgraph n), IsCycleSubgraph C →
          (∀ x y, I.graph.adj x y = true → C.graph.adj x y = true ∧ A.graph.adj x y = true) →
          (∃ u v, C.graph.adj u v = true ∧ A.graph.adj u v = false) → IsForest I.graph :=
        fun C A hC hIA ⟨u, v, h1, h2⟩ => (hC.delEdge_conn_forest h1).2.of_isSubgraph fun x y hxy => by
          rcases hIA x y hxy with ⟨hxy1, hxy2⟩
          have hns : sameUnorderedEdge x y u v = false := by
            simp only [sameUnorderedEdge, decide_eq_false_iff_not]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rw [hxy2] at h2; cases h2
            · rw [A.graph.symm] at hxy2; rw [hxy2] at h2; cases h2
          simp [FinGraph.delEdge, hxy1, hns]
      by_cases h1 : ∃ u v, C₁.graph.adj u v = true ∧ C₂.graph.adj u v = false
      · exact hsub_del C₁ C₂ hc1 (fun _ _ h => (Bool.and_eq_true _ _).mp h) h1
      · by_cases h2 : ∃ u v, C₂.graph.adj u v = true ∧ C₁.graph.adj u v = false
        · exact hsub_del C₂ C₁ hc2 (fun _ _ h => ((Bool.and_eq_true _ _).mp h).symm) h2
        · exfalso; apply heq; apply FinGraph.ext; intro u v
          cases hu1 : C₁.graph.adj u v with
          | false => cases hu2 : C₂.graph.adj u v with | false => rfl | true => exact absurd ⟨u, v, hu2, hu1⟩ h2
          | true => cases hu2 : C₂.graph.adj u v with | false => exact absurd ⟨u, v, hu1, hu2⟩ h1 | true => rfl
    have hIe : I.edgeCount + 1 ≤ I.vertCount := by
      have heul := forest_compCount_add_edgeCount I.graph hIf; obtain ⟨r, hr, hra, _⟩ := exists_compRep I.graph a
      have hIr : I.verts r = true := by
        cases hra with | refl => simp [I, (C₁.edges_in a b hab1).1, (C₂.edges_in a b hab2).1]
                       | step hadj _ => exact (I.edges_in _ _ hadj).1
      have hcc_ge : (List.finRange n).countP (fun v => !I.verts v) + 1 ≤ compCount I.graph := by
        have hflip := list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange r)
          (p := fun v => !I.verts v) (q := fun v => !I.verts v || decide (v = r))
          (by simp [hIr]) (by simp) (fun y _ hy => by simp [hy])
        rw [← hflip]; unfold compCount; refine list_countP_mono fun v _ hv => ?_
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv; rcases hv with hIv | rfl
        · refine (isCompRep_eq_true_iff I.graph v).mpr fun u huv => ?_
          cases huv.symm with | refl => exact Nat.le_refl _
                              | step hadj _ => exfalso; have := (I.edges_in _ _ hadj).1; rw [hIv] at this; cases this
        · exact hr
      have hcompl := list_countP_compl (List.finRange n) I.verts
      rw [List.length_finRange] at hcompl; unfold Subgraph.edgeCount Subgraph.vertCount; omega
    have hincl : ∀ {α : Type} (l : List α) (p q : α → Bool),
        l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) = l.countP p + l.countP q := by
      intro α l p q; induction l with
      | nil => rfl | cons x xs ih => simp only [List.countP_cons]; cases p x <;> cases q x <;> simp <;> omega
    have hV_ie : B.vertCount + I.vertCount = C₁.vertCount + C₂.vertCount := hincl (List.finRange n) C₁.verts C₂.verts
    have hE_ie : B.edgeCount + I.edgeCount = C₁.edgeCount + C₂.edgeCount := by
      unfold Subgraph.edgeCount; simp only [FinGraph.edgeCount_eq_countP]
      exact hincl (orderedPairs n) (fun p => C₁.graph.adj p.1 p.2) (fun p => C₂.graph.adj p.1 p.2)
    have := hc1.edgeCount_eq_vertCount; have := hc2.edgeCount_eq_vertCount
    have := almostTree_biconnected_bound hat hBG hBbi; omega

private def pathEdgesAdj {n : Nat} : List (Fin n) → Fin n → Fin n → Bool
  | [], _, _ => false
  | [_], _, _ => false
  | a :: b :: rest, x, y => sameUnorderedEdge x y a b || pathEdgesAdj (b :: rest) x y

private theorem pathEdgesAdj_symm {n : Nat} (p : List (Fin n)) (x y : Fin n) :
    pathEdgesAdj p x y = pathEdgesAdj p y x := by
  induction p with
  | nil => rfl
  | cons _ rest ih => cases rest with | nil => rfl | cons _ _ => simp only [pathEdgesAdj, sameUnorderedEdge_symm, ih]

private theorem pathEdgesAdj_loopless {n : Nat} {p : List (Fin n)} (hnd : p.Nodup) (v : Fin n) :
    pathEdgesAdj p v v = false := by
  induction p with
  | nil => rfl
  | cons a rest ih => cases rest with
    | nil => rfl
    | cons b _ =>
      rw [List.nodup_cons] at hnd
      have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      have hse : sameUnorderedEdge v v a b = false := by
        simp only [sameUnorderedEdge, decide_eq_false_iff_not]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hab (h1.symm.trans h2)
        · exact hab (h2.symm.trans h1)
      simp [pathEdgesAdj, hse, ih hnd.2]

private def pathGraph {n : Nat} (p : List (Fin n)) (hnd : p.Nodup) : FinGraph n where
  adj := pathEdgesAdj p
  symm := pathEdgesAdj_symm p
  loopless := pathEdgesAdj_loopless hnd

private theorem pathEdgesAdj_mem {n : Nat} {p : List (Fin n)} {x y : Fin n}
    (h : pathEdgesAdj p x y = true) : x ∈ p ∧ y ∈ p := by
  induction p with
  | nil => simp [pathEdgesAdj] at h
  | cons a rest ih => cases rest with
    | nil => simp [pathEdgesAdj] at h
    | cons b _ =>
      rcases Bool.or_eq_true_iff.mp h with hse | htl
      · simp only [sameUnorderedEdge, decide_eq_true_eq] at hse
        rcases hse with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · rw [hx, hy]; exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · rcases ih htl with ⟨hx, hy⟩; exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private theorem walk_mono {n : Nat} {G' G : FinGraph n} (hsub : G'.IsSubgraph G) :
    ∀ {p : List (Fin n)}, IsWalk G' p → IsWalk G p
  | [], h => h
  | [_], h => h
  | a :: b :: _, h => ⟨hsub a b h.1, walk_mono hsub h.2⟩

private theorem pathGraph_isSubgraph {n : Nat} {G : FinGraph n} {p : List (Fin n)}
    (hpw : IsWalk G p) (hnd : p.Nodup) : (pathGraph p hnd).IsSubgraph G := by
  induction p with
  | nil => cases hpw
  | cons a rest ih => cases rest with
    | nil => intro _ _ h; simp [pathGraph, pathEdgesAdj] at h
    | cons b _ =>
      intro x y h; rcases Bool.or_eq_true_iff.mp h with hse | htl
      · simp only [sameUnorderedEdge, decide_eq_true_eq] at hse
        rcases hse with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact hpw.1
        · rw [hx, hy]; exact G.symm a b ▸ hpw.1
      · exact ih hpw.2 (List.nodup_cons.mp hnd).2 x y htl

private theorem pathGraph_reach_head {n : Nat} {p : List (Fin n)} (hnd : p.Nodup) {u : Fin n}
    (hh : p.head? = some u) : ∀ x ∈ p, Reachable (pathGraph p hnd) x u := by
  induction p generalizing u with
  | nil => simp at hh
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; rcases hh with rfl
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
    · exact Reachable.refl _
    · cases rest with
      | nil => cases hxr
      | cons b tl =>
        have hstep : (pathGraph (a :: b :: tl) hnd).adj b a = true := by
          simp [pathGraph, pathEdgesAdj, sameUnorderedEdge]
        have hsub : (pathGraph (b :: tl) (List.nodup_cons.mp hnd).2).IsSubgraph (pathGraph (a :: b :: tl) hnd) :=
          fun _ _ h => by simp only [pathGraph, pathEdgesAdj] at h ⊢; simp [h]
        exact ((ih (List.nodup_cons.mp hnd).2 rfl x hxr).mono hsub).trans (Reachable.step hstep (Reachable.refl a))

private theorem pathGraph_deg {n : Nat} : ∀ (p : List (Fin n)) (hnd : p.Nodup)
    {u v : Fin n}, 2 ≤ p.length → p.head? = some u → p.getLast? = some v →
    ∀ x : Fin n, deg (pathGraph p hnd) x =
      if decide (x ∈ p) then (if decide (x = u ∨ x = v) then 1 else 2) else 0
  | [], _, _, _, hlen, _, _, _ => by simp at hlen
  | [_], _, _, _, hlen, _, _, _ => by simp at hlen
  | [a, b], hnd, u, v, _, hh, hl, x => by
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    subst u; subst v
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hEq : pathGraph [a, b] hnd = addEdge (emptyGraph n) a b hab :=
      FinGraph.ext fun _ _ => by simp [pathGraph, pathEdgesAdj, addEdge, emptyGraph]
    rw [hEq, deg_addEdge (emptyGraph n) hab rfl x, show deg (emptyGraph n) x = 0 from list_countP_false _]
    by_cases hxa : x = a
    · subst x; simp
    · by_cases hxb : x = b
      · subst x; simp [hxa]
      · simp [hxa, hxb]
  | a :: b :: c :: tl, hnd, u, v, _, hh, hl, x => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst u
    have hnd_a := List.nodup_cons.mp hnd; have hnd_b := List.nodup_cons.mp hnd_a.2
    have hab : a ≠ b := fun h => hnd_a.1 (h ▸ List.mem_cons_self)
    have hl' : (b :: c :: tl).getLast? = some v := by simpa using hl
    have hv_in : v ∈ c :: tl := List.mem_of_getLast? (by simpa using hl')
    have hvb : v ≠ b := fun h => hnd_b.1 (h ▸ hv_in)
    have hva : v ≠ a := fun h => hnd_a.1 (h ▸ List.mem_cons_of_mem b hv_in)
    have hnot_ab : (pathGraph (b :: c :: tl) hnd_a.2).adj a b = false := by
      change pathEdgesAdj (b :: c :: tl) a b = false
      cases h : pathEdgesAdj (b :: c :: tl) a b
      · rfl
      · exact absurd (pathEdgesAdj_mem h).1 hnd_a.1
    have hEq : pathGraph (a :: b :: c :: tl) hnd = addEdge (pathGraph (b :: c :: tl) hnd_a.2) a b hab :=
      FinGraph.ext fun _ _ => by simp only [pathGraph, pathEdgesAdj, addEdge, Bool.or_comm]
    rw [hEq, deg_addEdge (pathGraph (b :: c :: tl) hnd_a.2) hab hnot_ab x,
        pathGraph_deg (b :: c :: tl) hnd_a.2 (by simp) rfl hl' x]
    by_cases hxa : x = a
    · subst x; simp [hnd_a.1]
    · by_cases hxb : x = b
      · subst x; simp [hxa, Ne.symm hvb]
      · by_cases hxq : x ∈ b :: c :: tl
        · by_cases hxv : x = v
          · subst x; simp [hva, hvb, hxq]
          · simp [hxa, hxb, hxv, hxq]
        · simp [hxa, hxb, hxq, show x ∉ a :: b :: c :: tl from fun hm => (List.mem_cons.mp hm).elim hxa hxq]

private theorem pathCycle_exists {n : Nat} {M : Subgraph n} {p : List (Fin n)}
    (hpw : IsWalk M.graph p) (hnd : p.Nodup) (hlen : 3 ≤ p.length)
    {u v : Fin n} (hh : p.head? = some u) (hl : p.getLast? = some v) (huv : M.graph.adj u v = true) :
    ∃ C : Subgraph n, C.InGraph M.graph ∧ IsCycleSubgraph C ∧
      C.graph.adj u v = true ∧ ∀ a b, pathEdgesAdj p a b = true → C.graph.adj a b = true := by
  have hne : u ≠ v := M.graph.adj_ne huv
  have hnot_uv : (pathGraph p hnd).adj u v = false := by
    cases p with
    | nil => simp at hlen | cons a rest => cases rest with
      | nil => simp at hlen | cons b tl => cases tl with
        | nil => simp at hlen | cons c tl2 =>
          simp only [List.head?_cons, Option.some.injEq] at hh; subst u
          have hnd_a := List.nodup_cons.mp hnd; have hnd_b := List.nodup_cons.mp hnd_a.2
          have hvb : v ≠ b := fun h => hnd_b.1 (h ▸ List.mem_of_getLast? (by simpa using hl))
          have hab : a ≠ b := fun h => hnd_a.1 (h ▸ List.mem_cons_self)
          have h1 : sameUnorderedEdge a v a b = false := by
            simp only [sameUnorderedEdge, decide_eq_false_iff_not]; rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hvb h2
            · exact hab h1
          have h2 : pathEdgesAdj (b :: c :: tl2) a v = false := by
            cases h : pathEdgesAdj (b :: c :: tl2) a v with
            | false => rfl | true => exact absurd (pathEdgesAdj_mem h).1 hnd_a.1
          change (sameUnorderedEdge a v a b || pathEdgesAdj (b :: c :: tl2) a v) = false; rw [h1, h2]; rfl
  let C : Subgraph n := ⟨fun x => decide (x ∈ p), addEdge (pathGraph p hnd) u v hne, fun x y hxy => by
    rcases Bool.or_eq_true_iff.mp hxy with hp | hse
    · rcases pathEdgesAdj_mem hp with ⟨hx, hy⟩; exact ⟨decide_eq_true hx, decide_eq_true hy⟩
    · simp only [sameUnorderedEdge, decide_eq_true_eq] at hse
      have hu := List.mem_of_head? hh; have hv := List.mem_of_getLast? hl
      rcases hse with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · exact ⟨decide_eq_true hu, decide_eq_true hv⟩
      · exact ⟨decide_eq_true hv, decide_eq_true hu⟩⟩
  have hCM : C.InGraph M.graph := fun x y hxy => (Bool.or_eq_true_iff.mp hxy).elim
    (pathGraph_isSubgraph hpw hnd x y) (fun hse => by
      simp only [sameUnorderedEdge, decide_eq_true_eq] at hse
      rcases hse with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · exact huv
      · exact M.graph.symm u v ▸ huv)
  have hConn : C.IsConn := ⟨⟨u, decide_eq_true (List.mem_of_head? hh)⟩, fun x y hx hy =>
    ((pathGraph_reach_head hnd hh x (decide_eq_true_eq.mp hx)).mono (isSubgraph_addEdge _ u v hne)).trans
    ((pathGraph_reach_head hnd hh y (decide_eq_true_eq.mp hy)).mono (isSubgraph_addEdge _ u v hne)).symm⟩
  have hVC : C.vertCount = p.length := by
    unfold Subgraph.vertCount
    suffices ∀ l : List (Fin n), l.Nodup → (List.finRange n).countP (fun x => decide (x ∈ l)) = l.length from this p hnd
    intro l; induction l with
    | nil => intro _; simp [list_countP_false]
    | cons a l ih =>
      intro hndl; rw [List.nodup_cons] at hndl
      rw [list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange a)
        (p := fun x => decide (x ∈ l)) (q := fun x => decide (x ∈ a :: l))
        (decide_eq_false hndl.1) (by simp) (fun y _ hy => by simp [hy]), ih hndl.2]; rfl
  have hdegC : ∀ x : Fin n, C.verts x = true → deg C.graph x = 2 := fun x hx => by
    have hxp : x ∈ p := decide_eq_true_eq.mp hx
    rw [show C.graph = addEdge (pathGraph p hnd) u v hne from rfl,
        deg_addEdge (pathGraph p hnd) hne hnot_uv x, pathGraph_deg p hnd (by omega) hh hl x]
    by_cases hxe : x = u ∨ x = v <;> simp [hxp, hxe]
  exact ⟨C, hCM, ⟨hConn, by omega, hdegC⟩, by simp [C, addEdge, sameUnorderedEdge],
         fun a b h => by change (pathEdgesAdj p a b || sameUnorderedEdge a b u v) = true; rw [h]; rfl⟩

private theorem walk_append_nodup {n : Nat} {G : FinGraph n} {p q : List (Fin n)} {z : Fin n}
    (hpw : IsWalk G p) (hqw : IsWalk G (z :: q)) (hpnd : p.Nodup) (hqnd : (z :: q).Nodup)
    (hpl : p.getLast? = some z) (hdisj : ∀ x ∈ p, x ∉ q) :
    IsWalk G (p ++ q) ∧ (p ++ q).Nodup ∧ (p ++ q).head? = p.head? ∧
      (p ++ q).getLast? = (z :: q).getLast? := by
  have hwalk : IsWalk G (p ++ q) := by
    induction p with
    | nil => cases hpw
    | cons a rest ih => cases rest with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hpl; subst hpl; simpa using hqw
      | cons b _ =>
        exact ⟨hpw.1, ih hpw.2 (List.nodup_cons.mp hpnd).2 (by simpa using hpl)
          (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
  have hnd : (p ++ q).Nodup :=
    List.nodup_append.mpr ⟨hpnd, (List.nodup_cons.mp hqnd).2, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  have hh : (p ++ q).head? = p.head? := by cases p with | nil => cases hpw | cons _ _ => rfl
  have hl : ∀ l : List (Fin n), l.getLast? = some z → (l ++ q).getLast? = (z :: q).getLast? := by
    intro l; induction l with
    | nil => intro h; simp at h
    | cons a rest ih => cases rest with
      | nil => intro h; simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; rfl
      | cons b tl =>
        intro h; change (a :: b :: (tl ++ q)).getLast? = (z :: q).getLast?
        rw [List.getLast?_cons_cons]; exact ih (by simpa using h)
  exact ⟨hwalk, hnd, hh, hl p hpl⟩

private theorem walk_suffix_after_last_in {n : Nat} {G : FinGraph n} (S : Fin n → Bool) :
    ∀ (w : List (Fin n)), IsWalk G w → w.Nodup → (∃ a ∈ w, S a = true) →
      ∀ y, w.getLast? = some y → S y = false →
      ∃ z q, IsWalk G (z :: q) ∧ (z :: q).Nodup ∧ S z = true ∧ (z :: q).getLast? = some y ∧
        (∀ x ∈ q, S x = false) ∧ (∀ x ∈ z :: q, x ∈ w)
  | [], hw, _, _, _, _, _ => by cases hw
  | [a], _, _, ⟨b, hb, hSb⟩, y, hl, hSy => by
    simp only [List.mem_singleton] at hb; subst hb
    simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; rw [hSb] at hSy; cases hSy
  | a :: b :: rest, hw, hnd, hex, y, hl, hSy => by
    have hnd' := List.nodup_cons.mp hnd; have hl' : (b :: rest).getLast? = some y := by simpa using hl
    by_cases htail : ∃ c ∈ b :: rest, S c = true
    · obtain ⟨z, q, hqw, hqnd, hSz, hql, hqf, hsub⟩ :=
        walk_suffix_after_last_in S (b :: rest) hw.2 hnd'.2 htail y hl' hSy
      exact ⟨z, q, hqw, hqnd, hSz, hql, hqf, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
    · have hSa : S a = true := by
        rcases hex with ⟨c, hc, hSc⟩; exact (List.mem_cons.mp hc).elim (· ▸ hSc) (fun h => absurd ⟨c, h, hSc⟩ htail)
      have hqf : ∀ x ∈ b :: rest, S x = false := fun x hx => by
        cases hSx : S x
        · rfl
        · exact absurd ⟨x, hx, hSx⟩ htail
      exact ⟨a, b :: rest, hw, hnd, hSa, hl, hqf, fun _ hx => hx⟩

/-- Converse of the cactus characterization: every cactus is an `almost tree (1)`
(completing the biconditional `IsCactus G ↔ IsAlmostTree G 1`). -/
theorem isCactus_imp_isAlmostTree_one {n : Nat} {G : FinGraph n} (hcac : IsCactus G) :
    IsAlmostTree G 1 := by
  refine ⟨hcac.1, fun M ⟨hMG, hMbi, _⟩ => ?_⟩
  by_cases hle : M.edgeCount ≤ M.vertCount
  · omega
  · exfalso
    have hlen2 : ∀ {G' : FinGraph n} {l : List (Fin n)} {a b : Fin n},
        IsWalk G' l → l.head? = some a → l.getLast? = some b → a ≠ b → 2 ≤ l.length := by
      intro G' l a b hw hh hl hne; cases l with
      | nil => cases hw
      | cons _ r => cases r with
        | nil => simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
                 exact absurd (hh.symm.trans hl) hne
        | cons _ _ => simp
    have hlen3 : ∀ {G' : FinGraph n} {l : List (Fin n)} {a b : Fin n},
        IsWalk G' l → l.head? = some a → l.getLast? = some b → a ≠ b → G'.adj a b = false → 3 ≤ l.length := by
      intro G' l a b hw hh hl hne hna; cases l with
      | nil => cases hw
      | cons _ r1 => cases r1 with
        | nil => simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
                 exact absurd (hh.symm.trans hl) hne
        | cons _ r2 => cases r2 with
          | nil => simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
                     Option.some.injEq] at hh hl; subst hh; subst hl; rw [hw.1] at hna; cases hna
          | cons _ _ => simp
    have hfirst_edge : ∀ {G' : FinGraph n} {l q : List (Fin n)}, IsWalk G' l → 2 ≤ l.length →
        ∃ a b, pathEdgesAdj (l ++ q) a b = true ∧ G'.adj a b = true := by
      intro G' l q hw hl; cases l with
      | nil => simp at hl
      | cons a r => cases r with
        | nil => simp at hl
        | cons b _ => exact ⟨a, b, by simp [pathEdgesAdj, sameUnorderedEdge], hw.1⟩
    obtain ⟨F, hFM, hFf, hFr⟩ := exists_spanningForest M.graph
    have hFe := subgraph_spanning_forest_edgeCount M hMbi.1 hFf hFr
    have hex1 : ∃ u₁ v₁, M.graph.adj u₁ v₁ = true ∧ F.adj u₁ v₁ = false := by
      by_cases h : ∃ u₁ v₁, M.graph.adj u₁ v₁ = true ∧ F.adj u₁ v₁ = false
      · exact h
      · exfalso
        have hle' := FinGraph.edgeCount_le_of_isSubgraph (show M.graph.IsSubgraph F from fun u v huv => by
          cases hF : F.adj u v with | false => exact absurd ⟨u, v, huv, hF⟩ h | true => rfl)
        unfold Subgraph.edgeCount at hle; omega
    rcases hex1 with ⟨u₁, v₁, huvM, huvF⟩
    obtain ⟨p₁, hp1w, hp1nd, hp1h, hp1l⟩ :=
      reachable_to_nodup_walk ((hFr u₁ v₁).mpr (Reachable.step huvM (Reachable.refl v₁)))
    have hp1len := hlen3 hp1w hp1h hp1l (M.graph.adj_ne huvM) huvF
    obtain ⟨C₁, hC1M, hC1cyc, _, _⟩ := pathCycle_exists (walk_mono hFM hp1w) hp1nd hp1len hp1h hp1l huvM
    have hC1G : C₁.InGraph G := FinGraph.isSubgraph_trans hC1M hMG
    have hC1V : ∀ v, C₁.verts v = true → M.verts v = true := fun v hv => by
      obtain ⟨w, _, hvw⟩ := exists_mem_of_countP_pos (by have := hC1cyc.2.2 v hv; unfold deg at this; omega :
        0 < (List.finRange n).countP (C₁.graph.adj v))
      exact (M.edges_in v w (hC1M v w hvw)).1
    have hC1ec := hC1cyc.edgeCount_eq_vertCount
    have hC1Vle : C₁.vertCount ≤ M.vertCount := list_countP_mono fun v _ hv => hC1V v hv
    have hex_xy : ∃ x y, M.graph.adj x y = true ∧ C₁.graph.adj x y = false ∧ C₁.verts x = true := by
      by_cases hall : ∀ v, M.verts v = true → C₁.verts v = true
      · by_cases h : ∃ x y, M.graph.adj x y = true ∧ C₁.graph.adj x y = false
        · rcases h with ⟨x, y, hMxy, hCxy⟩; exact ⟨x, y, hMxy, hCxy, hall x (M.edges_in x y hMxy).1⟩
        · exfalso
          have hle' := FinGraph.edgeCount_le_of_isSubgraph (show M.graph.IsSubgraph C₁.graph from fun u v huv => by
            cases hC : C₁.graph.adj u v with | false => exact absurd ⟨u, v, huv, hC⟩ h | true => rfl)
          unfold Subgraph.edgeCount at hle hC1ec; omega
      · have hexz : ∃ z, M.verts z = true ∧ C₁.verts z = false := by
          by_cases h : ∃ z, M.verts z = true ∧ C₁.verts z = false
          · exact h
          · exfalso; exact hall fun v hv => by
              cases hC : C₁.verts v with | false => exact absurd ⟨v, hv, hC⟩ h | true => rfl
        rcases hexz with ⟨z, hMz, hCz⟩; rcases hC1cyc.1.1 with ⟨a₀, hCa0⟩
        have hcross : ∀ u v, Reachable M.graph u v → C₁.verts u = true → C₁.verts v = false →
            ∃ x y, M.graph.adj x y = true ∧ C₁.verts x = true ∧ C₁.verts y = false := by
          intro u v hr; induction hr with
          | refl _ => intro h1 h2; rw [h1] at h2; cases h2
          | @step a b _ hadj _ ihr =>
            intro ha hv; cases hb : C₁.verts b with | false => exact ⟨a, b, hadj, ha, hb⟩ | true => exact ihr hb hv
        obtain ⟨x, y, hMxy, hCx, hCy⟩ := hcross a₀ z (hMbi.1.2 a₀ z (hC1V a₀ hCa0) hMz) hCa0 hCz
        have hnotC : C₁.graph.adj x y = false := by
          cases h : C₁.graph.adj x y with
          | false => rfl | true => exfalso; have := (C₁.edges_in x y h).2; rw [hCy] at this; cases this
        exact ⟨x, y, hMxy, hnotC, hCx⟩
    rcases hex_xy with ⟨x, y, hMxy, hnotCxy, hCx⟩
    have hcontra : ∀ (p : List (Fin n)), IsWalk M.graph p → p.Nodup → 3 ≤ p.length →
        p.head? = some x → p.getLast? = some y →
        (∃ a b, pathEdgesAdj p a b = true ∧ C₁.graph.adj a b = true) → False := by
      intro p hpw hpnd hplen hph hpl ⟨a, b, habp, habC1⟩
      obtain ⟨C₂, hC2M, hC2cyc, hC2xy, hC2p⟩ := pathCycle_exists hpw hpnd hplen hph hpl hMxy
      have heq := hcac.2 C₁ C₂ hC1G (FinGraph.isSubgraph_trans hC2M hMG) hC1cyc hC2cyc ⟨a, b, habC1, hC2p a b habp⟩
      rw [heq, hC2xy] at hnotCxy; cases hnotCxy
    have walk_verts_prop : ∀ {H : Subgraph n} {l : List (Fin n)}, IsWalk H.graph l → 2 ≤ l.length →
        ∀ v ∈ l, H.verts v = true := by
      intro H l; induction l with
      | nil => intro hw; cases hw
      | cons a r ih => intro hw hl v hv; cases r with
        | nil => simp at hl
        | cons b tl =>
          rcases List.mem_cons.mp hv with rfl | hvr
          · exact (H.edges_in v b hw.1).1
          · cases tl with
            | nil => simp only [List.mem_singleton] at hvr; subst hvr; exact (H.edges_in a v hw.1).2
            | cons _ _ => exact ih hw.2 (by simp) v hvr
    cases hCy : C₁.verts y
    · have hexw : ∃ w₀, C₁.verts w₀ = true ∧ w₀ ≠ x := by
        by_cases h : ∃ w₀, C₁.verts w₀ = true ∧ w₀ ≠ x
        · exact h
        · exfalso; have := list_countP_singleton (List.nodup_finRange n) (List.mem_finRange x)
          have hm : C₁.vertCount ≤ (List.finRange n).countP (fun v => decide (v = x)) :=
            list_countP_mono fun v _ hv => by
              by_cases hvx : v = x
              · simp [hvx]
              · exact absurd ⟨v, hv, hvx⟩ h
          have := hC1cyc.2.1; omega
      rcases hexw with ⟨w₀, hCw0, hw0x⟩
      have hreachD := (hMbi.2.2 x (hC1V x hCx)).2 w₀ y
        (by simp [Subgraph.delVert, hC1V w₀ hCw0, hw0x])
        (by simp [Subgraph.delVert, (M.edges_in x y hMxy).2, Ne.symm (M.graph.adj_ne hMxy)])
      obtain ⟨q₀, hq0w, hq0nd, hq0h, hq0l⟩ := reachable_to_nodup_walk hreachD
      obtain ⟨z, q, hqw, hqnd, hCz, hql, hqf, hqsub⟩ := walk_suffix_after_last_in C₁.verts q₀ hq0w hq0nd
        ⟨w₀, List.mem_of_head? hq0h, hCw0⟩ y hq0l hCy
      have hq0len := hlen2 hq0w hq0h hq0l (fun he => by subst he; rw [hCw0] at hCy; cases hCy)
      have hzx : z ≠ x := by
        have := walk_verts_prop (H := M.delVert x) hq0w hq0len z (hqsub z List.mem_cons_self)
        simp only [Subgraph.delVert, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
      obtain ⟨p, hpw, hpnd, hph, hpl⟩ := reachable_to_nodup_walk (hC1cyc.1.2 x z hCx hCz)
      have hp_ge2 := hlen2 hpw hph hpl (Ne.symm hzx)
      have hdisj : ∀ v ∈ p, v ∉ q := fun v hvp hvq => by
        have h1 := walk_verts_prop hpw hp_ge2 v hvp; have h2 := hqf v hvq; rw [h1] at h2; cases h2
      obtain ⟨hcat_w, hcat_nd, hcat_h, hcat_l⟩ := walk_append_nodup (walk_mono hC1M hpw)
        (walk_mono (M.graph.restrict_isSubgraph _) hqw) hpnd hqnd hpl hdisj
      have hq_ge1 : 1 ≤ q.length := by
        cases q with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hql; subst hql; rw [hCz] at hCy; cases hCy
        | cons _ _ => simp
      exact hcontra (p ++ q) hcat_w hcat_nd (by rw [List.length_append]; omega)
        (hcat_h.trans hph) (hcat_l.trans hql) (hfirst_edge hpw hp_ge2)
    · obtain ⟨p, hpw, hpnd, hph, hpl⟩ := reachable_to_nodup_walk (hC1cyc.1.2 x y hCx hCy)
      have hplen := hlen3 hpw hph hpl (M.graph.adj_ne hMxy) hnotCxy
      exact hcontra p (walk_mono hC1M hpw) hpnd hplen hph hpl (by simpa using hfirst_edge (q := []) hpw (by omega))

/-- Full cactus characterization: a graph `G` is a cactus iff `G` is an `almost tree (1)`. -/
theorem isCactus_iff_isAlmostTree_one {n : Nat} {G : FinGraph n} :
    IsCactus G ↔ IsAlmostTree G 1 :=
  ⟨isCactus_imp_isAlmostTree_one, isAlmostTree_one_imp_isCactus⟩

/-- **Lemma 1 (cactus form):** If `G` is a cactus and `v(X), v(Y)` are adjacent, `|δ(X Δ Y)| ≤ 2`. -/
theorem lemma1_isCactus_adjacency {n : Nat} {G : FinGraph n} (hc : IsCactus G)
    {X Y : Cut n} (hadj : CutAdj G X Y) : cutCard G (symDiff X Y) ≤ 2 :=
  lemma1_cactus_adjacency (isCactus_imp_isAlmostTree_one hc) hadj

/-- **Theorem 4 (cactus form):** For any cactus `G`, `⌊|V|/2⌋ ≤ d(CUT(G)) ≤ |V| - 1`. -/
theorem theorem4_isCactus_diameter {n : Nat} {G : FinGraph n} (hc : IsCactus G) :
    HasCutDiamGe G (n / 2) ∧ HasCutDiamLe G (n - 1) :=
  theorem4_cactus_diameter (isCactus_imp_isAlmostTree_one hc)

/-- **Theorem 5 (cactus form, guarded `|E| ≥ 1`):** For any cactus `G` with `|E| ≥ 1`,
`ω(CUT(G)) ≤ χ(CUT(G)) ≤ 2^{⌈log₂(|E|+1)⌉} ≤ 2|E|`. -/
theorem theorem5_isCactus_clique {n : Nat} {G : FinGraph n} (hc : IsCactus G)
    (hE : 1 ≤ G.edgeCount) :
    HasCutChromLe G (2 ^ clog2 (G.edgeCount + 1)) ∧
    HasCutCliqueLe G (2 ^ clog2 (G.edgeCount + 1)) ∧
    2 ^ clog2 (G.edgeCount + 1) ≤ 2 * G.edgeCount :=
  theorem5_cactus_clique (isCactus_imp_isAlmostTree_one hc) hE

/-! ## Section 2: Cycle Graph `C_n` Tightness (Section 4.2) -/

private theorem nat_sub_add_mod {n x y : Nat} (hx : x < n) (hy : y < n) :
    (x + n - y) % n = if y ≤ x then x - y else x + n - y := by
  by_cases h : y ≤ x
  · simp only [h, ↓reduceIte]
    rw [show x + n - y = n + (x - y) by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
  · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)

private theorem nat_add_mod_lt {n x y : Nat} (hx : x < n) (hy : y < n) :
    (x + y) % n = if x + y < n then x + y else x + y - n := by
  by_cases h : x + y < n
  · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt h
  · simp only [h, ↓reduceIte]
    calc (x + y) % n = (n + (x + y - n)) % n := congrArg (· % n) (by omega)
      _ = (x + y - n) % n := Nat.add_mod_left _ _
      _ = x + y - n := Nat.mod_eq_of_lt (by omega)

/-- The cycle graph `C_n` on `Fin n` (`n ≥ 3`). -/
def cycleGraph (n : Nat) : FinGraph n where
  adj u v := decide (u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val))
  symm u v := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2.symm⟩⟩
  loopless v := by simp

/-- Connectedness of `C_n` (`n ≥ 3`). -/
theorem cycleGraph_connected {n : Nat} (hn : 3 ≤ n) : IsConnected (cycleGraph n) := by
  refine ⟨by omega, fun u v => ?_⟩
  have hstep : ∀ k : Nat, (hk : k < n) → Reachable (cycleGraph n) ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk; refine (ih (by omega)).trans (Reachable.step ?_ (Reachable.refl _))
      simp only [cycleGraph, decide_eq_true_eq]
      exact ⟨fun h => by have := congrArg Fin.val h; simp at this, Or.inl (Nat.mod_eq_of_lt hk)⟩
  exact (hstep u.val u.isLt).symm.trans (hstep v.val v.isLt)

/-- Every vertex of `C_n` (`n ≥ 3`) has degree exactly `2`. -/
theorem cycleGraph_deg {n : Nat} (hn : 3 ≤ n) (v : Fin n) : deg (cycleGraph n) v = 2 := by
  let nxt : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prv : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hvlt := v.isLt
  have hnp : nxt ≠ prv := fun h => by
    have hv := congrArg Fin.val h; dsimp only [nxt, prv] at hv
    rw [nat_add_mod_lt hvlt (by omega : 1 < n), nat_sub_add_mod hvlt (by omega : 1 < n)] at hv
    split at hv <;> split at hv <;> omega
  have hadj_iff : ∀ u : Fin n, (cycleGraph n).adj v u = decide (u = nxt ∨ u = prv) := fun u => by
    apply Bool.eq_iff_iff.mpr; simp only [cycleGraph, decide_eq_true_eq]; have hult := u.isLt
    constructor
    · rintro ⟨_, h1 | h2⟩
      · left; exact Fin.ext h1.symm
      · right; apply Fin.ext; dsimp only [prv]
        rw [nat_add_mod_lt hult (by omega : 1 < n)] at h2
        rw [nat_sub_add_mod hvlt (by omega : 1 < n)]; split at h2 <;> split <;> omega
    · rintro (rfl | rfl)
      · refine ⟨fun h => ?_, Or.inl rfl⟩
        have hv := congrArg Fin.val h; dsimp only [nxt] at hv
        rw [nat_add_mod_lt hvlt (by omega : 1 < n)] at hv; split at hv <;> omega
      · refine ⟨fun h => ?_, Or.inr ?_⟩
        · have hv := congrArg Fin.val h; dsimp only [prv] at hv
          rw [nat_sub_add_mod hvlt (by omega : 1 < n)] at hv; split at hv <;> omega
        · dsimp only [prv]; rw [nat_sub_add_mod hvlt (by omega : 1 < n)]
          split
          · rw [show v.val - 1 + 1 = v.val by omega, Nat.mod_eq_of_lt hvlt]
          · rw [show v.val + n - 1 + 1 = n + v.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hvlt]
  unfold deg; rw [list_countP_congr_eq fun u _ => hadj_iff u]
  have h1 := list_countP_singleton (List.nodup_finRange n) (List.mem_finRange nxt)
  have h2 := list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange prv)
    (p := fun u => decide (u = nxt)) (q := fun u => decide (u = nxt ∨ u = prv))
    (decide_eq_false (Ne.symm hnp)) (by simp) (fun y _ hy => by simp [hy])
  omega

/-- Exact edge count `|E(C_n)| = n` (`n ≥ 3`). -/
theorem cycleGraph_edgeCount {n : Nat} (hn : 3 ≤ n) : (cycleGraph n).edgeCount = n := by
  have hsum := sum_deg_eq_two_mul_edgeCount (cycleGraph n)
  have h2 : (List.finRange n).foldl (fun acc v => acc + deg (cycleGraph n) v) 0 =
      (List.finRange n).foldl (fun acc _ => acc + ((if true then 1 else 0) + (if true then 1 else 0))) 0 := by
    congr 1; funext acc v; rw [cycleGraph_deg hn v]; rfl
  rw [h2, list_foldl_add_add, list_foldl_add_ite_one, list_countP_true, List.length_finRange] at hsum; omega

/-- Every cycle `C_n` (`n ≥ 3`) is an `almost tree (1)` (hence a cactus). -/
theorem cycleGraph_isAlmostTree_one {n : Nat} (hn : 3 ≤ n) : IsAlmostTree (cycleGraph n) 1 := by
  refine ⟨cycleGraph_connected hn, fun M ⟨hMG, _, _⟩ => ?_⟩
  have hsum := sum_deg_eq_two_mul_edgeCount M.graph
  have hdeg_le : ∀ v ∈ List.finRange n, deg M.graph v ≤
      (if M.verts v then 1 else 0) + (if M.verts v then 1 else 0) := fun v _ => by
    cases hv : M.verts v
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; unfold deg
      rw [list_countP_congr_eq (q := fun _ => false) fun u _ => by
        cases h : M.graph.adj v u
        · rfl
        · exfalso; have := (M.edges_in v u h).1; rw [hv] at this; cases this]
      rw [list_countP_false]; exact Nat.le_refl 0
    · simp only [↓reduceIte]
      have hle : deg M.graph v ≤ deg (cycleGraph n) v := list_countP_mono fun u _ hu => hMG v u hu
      have hd := cycleGraph_deg hn v; omega
  have hle := list_foldl_add_le (List.finRange n) (deg M.graph)
    (fun v => (if M.verts v then 1 else 0) + (if M.verts v then 1 else 0)) hdeg_le
  rw [hsum, list_foldl_add_add, list_foldl_add_ite_one] at hle
  unfold Subgraph.edgeCount Subgraph.vertCount; omega

/-- Contiguous cyclic arc `{a, a + 1, ..., a + L - 1} mod n` on `Fin n`. -/
def cycleArc (n a L : Nat) : Cut n := fun v => decide ((v.val + n - a % n) % n < L)

private theorem cycleArc_compl {n a L : Nat} (ha : a < n) (hL1 : 1 ≤ L) (hLn : L < n) :
    complCut (cycleArc n a L) = cycleArc n ((a + L) % n) (n - L) := by
  funext v; apply Bool.eq_iff_iff.mpr
  simp only [complCut, cycleArc, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_mod]
  have hmod : (a + L) % n < n := Nat.mod_lt _ (by omega)
  rw [nat_sub_add_mod v.isLt ha, nat_sub_add_mod v.isLt hmod, nat_add_mod_lt ha hLn]
  split <;> split <;> split <;> omega

private theorem cycleArc_inducedConnected {n a L : Nat} (hn : 3 ≤ n) (ha : a < n)
    (hL1 : 1 ≤ L) (hLn : L < n) : InducedConnected (cycleGraph n) (cycleArc n a L) := by
  have hmem : ∀ d, d < L → cycleArc n a L ⟨(a + d) % n, Nat.mod_lt _ (by omega)⟩ = true := fun d hd => by
    simp only [cycleArc, decide_eq_true_eq, Nat.mod_eq_of_lt ha]
    rw [nat_sub_add_mod (Nat.mod_lt _ (by omega)) ha, nat_add_mod_lt ha (by omega : d < n)]
    split <;> split <;> omega
  have hup : ∀ d, d < L →
      Reachable ((cycleGraph n).restrict (cycleArc n a L)) ⟨a, ha⟩ ⟨(a + d) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro d; induction d with
    | zero => intro _
              simpa [Nat.mod_eq_of_lt ha] using
                Reachable.refl (G := (cycleGraph n).restrict (cycleArc n a L)) ⟨a, ha⟩
    | succ d ih =>
      intro hd; refine (ih (by omega)).trans (Reachable.step ?_ (Reachable.refl _))
      simp only [FinGraph.restrict, cycleGraph, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hmem d (by omega), hmem (d + 1) hd⟩, fun h => ?_, Or.inl ?_⟩
      · have hv := congrArg Fin.val h; dsimp only at hv
        rw [nat_add_mod_lt ha (by omega : d < n), nat_add_mod_lt ha (by omega : d + 1 < n)] at hv
        split at hv <;> split at hv <;> omega
      · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  refine ⟨⟨⟨a, ha⟩, by simpa [Nat.mod_eq_of_lt ha] using hmem 0 hL1⟩, fun u v hu hv => ?_⟩
  have hpos : ∀ x : Fin n, cycleArc n a L x = true → ∃ d < L, (a + d) % n = x.val := fun x hx => by
    simp only [cycleArc, decide_eq_true_eq, Nat.mod_eq_of_lt ha] at hx
    refine ⟨(x.val + n - a) % n, hx, ?_⟩
    rw [nat_add_mod_lt ha (Nat.mod_lt _ (by omega)), nat_sub_add_mod x.isLt ha]
    split <;> split <;> omega
  obtain ⟨du, hdu, hequ⟩ := hpos u hu; obtain ⟨dv, hdv, heqv⟩ := hpos v hv
  exact ((Fin.ext hequ : (⟨(a + du) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u) ▸ hup du hdu).symm.trans
        ((Fin.ext heqv : (⟨(a + dv) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v) ▸ hup dv hdv)

private theorem cycleArc_cutAdj {n a L : Nat} (hn : 3 ≤ n) (ha : a < n) (hL1 : 1 ≤ L) (hLn : L < n)
    (X : Cut n) : CutAdj (cycleGraph n) X (symDiff X (cycleArc n a L)) := by
  have hconn := cycleGraph_connected hn
  rw [CutAdj, (theorem1_barahona_mahjoub (cycleGraph n) hconn _ _).1,
      compCount_cutRemain_eq_two_iff _ _ hconn]
  have hsd : symDiff X (symDiff X (cycleArc n a L)) = cycleArc n a L :=
    funext fun v => by simp only [symDiff]; cases X v <;> cases cycleArc n a L v <;> rfl
  rw [hsd]; refine ⟨cycleArc_inducedConnected hn ha hL1 hLn, ?_⟩
  change InducedConnected (cycleGraph n) (complCut (cycleArc n a L))
  rw [cycleArc_compl ha hL1 hLn]
  exact cycleArc_inducedConnected hn (Nat.mod_lt _ (by omega)) (by omega) (by omega)

/-- Tight clique lower bound `ω(CUT(C_n)) ≥ n` on `C_n` (`n ≥ 3`, Nikolaev 2024, Section 4.2). -/
theorem cycleGraph_clique_ge {n : Nat} (hn : 3 ≤ n) : HasCutCliqueGe (cycleGraph n) n := by
  let S (r : Fin n) : Cut n := fun v => decide (v.val < r.val)
  let C : List (Cut n) := (List.finRange n).map S
  refine ⟨C, by simp [C], fun i j hij => ?_⟩
  have hi : i.val < n := by simpa [C] using i.isLt
  have hj : j.val < n := by simpa [C] using j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hci : C[i.val] = S ⟨i.val, hi⟩ := by simp [C]
  have hcj : C[j.val] = S ⟨j.val, hj⟩ := by simp [C]
  rw [hci, hcj]
  have hadj_lt : ∀ a b : Nat, (hab : a < b) → (hbn : b < n) →
      CutAdj (cycleGraph n) (S ⟨a, by omega⟩) (S ⟨b, by omega⟩) := fun a b hab hbn => by
    have hEq : S ⟨b, by omega⟩ = symDiff (S ⟨a, by omega⟩) (cycleArc n a (b - a)) := funext fun v => by
      have hv := v.isLt; simp only [symDiff, S, cycleArc, Nat.mod_eq_of_lt (by omega : a < n)]
      rw [nat_sub_add_mod hv (by omega : a < n)]
      by_cases h1 : v.val < a
      · simp [h1, show ¬(a ≤ v.val) by omega, show v.val < b by omega, show ¬(v.val + n - a < b - a) by omega]
      · by_cases h2 : v.val < b <;>
          simp [h1, show a ≤ v.val by omega, h2, show (v.val - a < b - a) ↔ v.val < b by omega]
    rw [hEq]; exact cycleArc_cutAdj hn (by omega) (by omega) (by omega) _
  by_cases hlt : i.val < j.val
  · exact hadj_lt i.val j.val hlt hj
  · exact (hadj_lt j.val i.val (by omega) hi).symm

private theorem cycleArc_cross_edge {n a L : Nat} (hn : 3 ≤ n) (ha : a < n) (hLn : L < n)
    {x y : Fin n} (hadj : (cycleGraph n).adj x y = true)
    (hx : cycleArc n a L x = false) (hy : cycleArc n a L y = true) :
    (x = ⟨(a + n - 1) % n, Nat.mod_lt _ (by omega)⟩ ∧ y = ⟨a, ha⟩) ∨
    (x = ⟨(a + L) % n, Nat.mod_lt _ (by omega)⟩ ∧ y = ⟨(a + (L - 1)) % n, Nat.mod_lt _ (by omega)⟩) := by
  simp only [cycleArc, decide_eq_true_eq, decide_eq_false_iff_not, Nat.mod_eq_of_lt ha] at hx hy
  simp only [cycleGraph, decide_eq_true_eq] at hadj
  rw [nat_sub_add_mod x.isLt ha] at hx; rw [nat_sub_add_mod y.isLt ha] at hy
  rcases hadj.2 with hxy | hyx
  · rw [nat_add_mod_lt x.isLt (by omega : 1 < n)] at hxy
    left; refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · dsimp only; rw [nat_sub_add_mod ha (by omega : 1 < n)]
      split at hx <;> split at hy <;> split at hxy <;> split <;> omega
    · dsimp only; split at hx <;> split at hy <;> split at hxy <;> omega
  · rw [nat_add_mod_lt y.isLt (by omega : 1 < n)] at hyx
    right; refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · dsimp only; rw [nat_add_mod_lt ha hLn]; split at hx <;> split at hy <;> split at hyx <;> split <;> omega
    · dsimp only; rw [nat_add_mod_lt ha (by omega : L - 1 < n)]
      split at hx <;> split at hy <;> split at hyx <;> split <;> omega

/-- Exact diameter `d(CUT(C_n)) = ⌊n / 2⌋` for every cycle `C_n` (`n ≥ 3`), witnessing exact
tightness of Theorem 4's lower bound (Nikolaev 2024, Section 4.2). -/
theorem cycleGraph_exact_diam {n : Nat} (hn : 3 ≤ n) : HasExactCutDiam (cycleGraph n) (n / 2) := by
  have hge := (theorem4_cactus_diameter (cycleGraph_isAlmostTree_one hn)).1
  have hleast : ∀ (P : Nat → Bool) (M : Nat), (∃ m ≤ M, P m = true) →
      ∃ k ≤ M, P k = true ∧ ∀ j < k, P j = false := by
    intro P M; induction M with
    | zero =>
      rintro ⟨m, hm, hPm⟩; have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0
      exact ⟨0, Nat.le_refl 0, hPm, fun _ h => by omega⟩
    | succ M ih =>
      rintro ⟨m, hm, hPm⟩; by_cases hex : ∃ j ≤ M, P j = true
      · obtain ⟨k, hkM, hPk, hmin⟩ := ih hex; exact ⟨k, by omega, hPk, hmin⟩
      · have hmM : m = M + 1 := by
          by_cases he : m ≤ M
          · exact absurd ⟨m, he, hPm⟩ hex
          · omega
        subst hmM; exact ⟨M + 1, Nat.le_refl _, hPm, fun j hj => by
          cases hPj : P j with | false => rfl | true => exact absurd ⟨j, by omega, hPj⟩ hex⟩
  have hstep_dec : ∀ (X Y : Cut n), 0 < cutCard (cycleGraph n) (symDiff X Y) →
      ∃ X' : Cut n, CutAdj (cycleGraph n) X X' ∧
        cutCard (cycleGraph n) (symDiff X' Y) + 2 = cutCard (cycleGraph n) (symDiff X Y) := by
    intro X Y hpos; let S := symDiff X Y
    obtain ⟨e₀, _, he₀⟩ := exists_mem_of_countP_pos hpos
    have hsplit : (∃ u : Fin n, S u = true) ∧ (∃ v : Fin n, S v = false) := by
      change cutBits (cycleGraph n) S e₀ = true at he₀; simp only [cutBits] at he₀
      cases h1 : S ((cycleGraph n).edgeAt e₀).1 <;> cases h2 : S ((cycleGraph n).edgeAt e₀).2 <;> simp_all
      · exact ⟨⟨_, h2⟩, ⟨_, h1⟩⟩
      · exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    rcases hsplit with ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩
    let d_back : Nat := (u₀.val + n - v₀.val) % n
    have hdb_lt : d_back < n := Nat.mod_lt _ (by omega)
    have hdb_eq : (u₀.val + n - d_back) % n = v₀.val := by
      simp only [nat_sub_add_mod u₀.isLt hdb_lt]; simp only [d_back, nat_sub_add_mod u₀.isLt v₀.isLt]
      split <;> split <;> omega
    obtain ⟨kb, hkb_le, hkb_f, hkb_min⟩ := hleast (fun k => !S ⟨(u₀.val + n - k) % n, Nat.mod_lt _ (by omega)⟩)
      (n - 1) ⟨d_back, by omega, by
        have hv' : (⟨(u₀.val + n - d_back) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v₀ := Fin.ext hdb_eq
        rw [hv', hv₀]; rfl⟩
    have hkb_pos : 1 ≤ kb := by
      by_cases h0 : kb = 0
      · subst h0; simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt u₀.isLt] at hkb_f
        have : (⟨u₀.val, u₀.isLt⟩ : Fin n) = u₀ := rfl; rw [this, hu₀] at hkb_f; cases hkb_f
      · omega
    let a : Nat := (u₀.val + n - (kb - 1)) % n
    have ha_lt : a < n := Nat.mod_lt _ (by omega)
    let p_prev : Fin n := ⟨(a + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    let p_a : Fin n := ⟨a, ha_lt⟩
    have hSa : S p_a = true := bool_not_f (hkb_min (kb - 1) (by omega))
    have hprev_eq : (a + n - 1) % n = (u₀.val + n - kb) % n := by
      simp only [nat_sub_add_mod ha_lt (by omega : 1 < n)]
      simp only [a, nat_sub_add_mod u₀.isLt (by omega : kb - 1 < n), nat_sub_add_mod u₀.isLt (by omega : kb < n)]
      split <;> split <;> split <;> omega
    have hSprev : S p_prev = false := by
      have : p_prev = ⟨(u₀.val + n - kb) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hprev_eq
      rw [this]; exact bool_not_t hkb_f
    obtain ⟨L, hL_le, hL_f, hL_min⟩ := hleast (fun d => !S ⟨(a + d) % n, Nat.mod_lt _ (by omega)⟩)
      (n - 1) ⟨n - 1, Nat.le_refl _, by
        have : (⟨(a + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = p_prev :=
          Fin.ext (show (a + (n - 1)) % n = (a + n - 1) % n by rw [show a + (n - 1) = a + n - 1 by omega])
        rw [this, hSprev]; rfl⟩
    have hL1 : 1 ≤ L := by
      by_cases h0 : L = 0
      · subst h0; simp only [Nat.add_zero, Nat.mod_eq_of_lt ha_lt] at hL_f
        rw [show (⟨a, ha_lt⟩ : Fin n) = p_a from rfl, hSa] at hL_f; cases hL_f
      · omega
    have hLn : L < n := by omega
    have hSinA : ∀ v : Fin n, cycleArc n a L v = true → S v = true := fun v hv => by
      simp only [cycleArc, decide_eq_true_eq, Nat.mod_eq_of_lt ha_lt] at hv
      let d := (v.val + n - a) % n; have hd_lt : d < n := Nat.mod_lt _ (by omega)
      have hd_eq : (a + d) % n = v.val := by
        simp only [nat_add_mod_lt ha_lt hd_lt]; simp only [d, nat_sub_add_mod v.isLt ha_lt]
        split <;> split <;> omega
      exact (show (⟨(a + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v from Fin.ext hd_eq) ▸ bool_not_f (hL_min d hv)
    let A : Cut n := cycleArc n a L; let X' : Cut n := symDiff X A
    have hS' : symDiff X' Y = symDiff S A := funext fun v => by
      simp only [X', S, symDiff]; cases X v <;> cases Y v <;> cases A v <;> rfl
    let p_end : Fin n := ⟨(a + (L - 1)) % n, Nat.mod_lt _ (by omega)⟩
    let p_next : Fin n := ⟨(a + L) % n, Nat.mod_lt _ (by omega)⟩
    have hSend : S p_end = true := bool_not_f (hL_min (L - 1) (by omega))
    have hSnext : S p_next = false := bool_not_t hL_f
    have hadj1 : (cycleGraph n).adj p_prev p_a = true := by
      simp only [cycleGraph, decide_eq_true_eq]
      refine ⟨(fun h => by have := congrArg S h; rw [hSprev, hSa] at this; cases this), Or.inl ?_⟩
      dsimp only [p_prev, p_a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a + n - 1 + 1 = n + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha_lt]
    have hadj2 : (cycleGraph n).adj p_end p_next = true := by
      simp only [cycleGraph, decide_eq_true_eq]
      refine ⟨(fun h => by have := congrArg S h; rw [hSend, hSnext] at this; cases this), Or.inl ?_⟩
      dsimp only [p_end, p_next]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a + (L - 1) + 1 = a + L by omega]
    obtain ⟨e₁, he₁⟩ := (cycleGraph n).exists_edgeIdx_symm hadj1
    obtain ⟨e₂, he₂⟩ := (cycleGraph n).exists_edgeIdx_symm hadj2
    have hAp_prev : A p_prev = false := by
      cases h : A p_prev with | false => rfl | true => have := hSinA p_prev h; rw [hSprev] at this; cases this
    have hAp_a : A p_a = true := by
      simp only [A, cycleArc, p_a, decide_eq_true_eq, Nat.mod_eq_of_lt ha_lt,
        show a + n - a = n by omega, Nat.mod_self]; omega
    have hAp_end : A p_end = true := by
      simp only [A, cycleArc, p_end, decide_eq_true_eq, Nat.mod_eq_of_lt ha_lt]
      rw [nat_sub_add_mod (Nat.mod_lt _ (by omega)) ha_lt, nat_add_mod_lt ha_lt (by omega : L - 1 < n)]
      split <;> split <;> omega
    have hAp_next : A p_next = false := by
      cases h : A p_next with | false => rfl | true => have := hSinA p_next h; rw [hSnext] at this; cases this
    have he12 : e₁ ≠ e₂ := fun heq => by
      have hpe : (cycleGraph n).edgeAt e₁ = (cycleGraph n).edgeAt e₂ := congrArg _ heq
      have hsame : (p_prev = p_end ∧ p_a = p_next) ∨ (p_prev = p_next ∧ p_a = p_end) := by
        rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2 <;> rw [h1, h2] at hpe
        · exact Or.inl (Prod.mk.inj hpe)
        · exact Or.inr (Prod.mk.inj hpe)
        · exact Or.inr (Prod.mk.inj hpe).symm
        · exact Or.inl (Prod.mk.inj hpe).symm
      rcases hsame with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have : S p_a = S p_next := congrArg S h2; rw [hSa, hSnext] at this; cases this
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
        dsimp only [p_prev, p_next, p_a, p_end] at hv1 hv2
        rw [nat_add_mod_lt ha_lt (by omega : L - 1 < n)] at hv2
        have hL_eq1 : L = 1 := by split at hv2 <;> omega
        subst hL_eq1
        rw [nat_sub_add_mod ha_lt (by omega : 1 < n), nat_add_mod_lt ha_lt (by omega : 1 < n)] at hv1
        split at hv1 <;> split at hv1 <;> omega
    have hbit_e1 : cutBits (cycleGraph n) S e₁ = true ∧ cutBits (cycleGraph n) (symDiff S A) e₁ = false := by
      rcases he₁ with h1 | h1 <;> simp [cutBits, h1, symDiff, hSprev, hSa, hAp_prev, hAp_a]
    have hbit_e2 : cutBits (cycleGraph n) S e₂ = true ∧ cutBits (cycleGraph n) (symDiff S A) e₂ = false := by
      rcases he₂ with h2 | h2 <;> simp [cutBits, h2, symDiff, hSend, hSnext, hAp_end, hAp_next]
    have hedge_eq : ∀ {e i : Fin (cycleGraph n).edgeCount} {x y : Fin n},
        ((cycleGraph n).edgeAt e = (x, y) ∨ (cycleGraph n).edgeAt e = (y, x)) →
        ((cycleGraph n).edgeAt i = (x, y) ∨ (cycleGraph n).edgeAt i = (y, x)) → e = i := by
      intro e i x y he hi; apply (cycleGraph n).edgeAt_inj
      have h1 := ((cycleGraph n).edgeAt_spec e).1; have h2 := ((cycleGraph n).edgeAt_spec i).1
      rcases he with he | he <;> rcases hi with hi | hi <;> (rw [he] at h1 ⊢; rw [hi] at h2 ⊢) <;>
        (dsimp only at h1 h2; omega)
    have hbit_other : ∀ e : Fin (cycleGraph n).edgeCount, e ≠ e₁ → e ≠ e₂ →
        cutBits (cycleGraph n) (symDiff S A) e = cutBits (cycleGraph n) S e := fun e h1 h2 => by
      let u := ((cycleGraph n).edgeAt e).1; let v := ((cycleGraph n).edgeAt e).2
      have huv := ((cycleGraph n).edgeAt_spec e).2
      change xor (xor (S u) (A u)) (xor (S v) (A v)) = xor (S u) (S v)
      cases hAu : A u <;> cases hAv : A v
      · simp
      · exfalso; rcases cycleArc_cross_edge hn ha_lt hLn huv hAu hAv with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
        · exact h1 (hedge_eq (Or.inl (Prod.ext hu' hv')) he₁)
        · exact h2 (hedge_eq (Or.inr (Prod.ext hu' hv')) he₂)
      · exfalso
        rcases cycleArc_cross_edge hn ha_lt hLn ((cycleGraph n).symm u v ▸ huv) hAv hAu with
          ⟨hv', hu'⟩ | ⟨hv', hu'⟩
        · exact h1 (hedge_eq (Or.inr (Prod.ext hu' hv')) he₁)
        · exact h2 (hedge_eq (Or.inl (Prod.ext hu' hv')) he₂)
      · cases S u <;> cases S v <;> rfl
    let mid : Fin (cycleGraph n).edgeCount → Bool :=
      fun e => if e = e₁ then true else cutBits (cycleGraph n) (symDiff S A) e
    have hf1 := list_countP_flip_one (List.nodup_finRange (cycleGraph n).edgeCount) (List.mem_finRange e₁)
      (p := cutBits (cycleGraph n) (symDiff S A)) (q := mid) hbit_e1.2 (by simp [mid]) (fun y _ hy => by simp [mid, hy])
    have hf2 := list_countP_flip_one (List.nodup_finRange (cycleGraph n).edgeCount) (List.mem_finRange e₂)
      (p := mid) (q := cutBits (cycleGraph n) S) (by simp [mid, Ne.symm he12, hbit_e2.2]) hbit_e2.1
      (fun y _ hy => by
        by_cases hy1 : y = e₁
        · subst hy1; simp [mid, hbit_e1.1]
        · simp [mid, hy1, hbit_other y hy1 hy])
    refine ⟨X', cycleArc_cutAdj hn ha_lt hL1 hLn X, ?_⟩
    rw [hS']; change cutCard (cycleGraph n) (symDiff S A) + 2 = cutCard (cycleGraph n) S; unfold cutCard; omega
  have hle : HasCutDiamLe (cycleGraph n) (n / 2) := fun X Y => by
    suffices ∀ m (A B : Cut n), cutCard (cycleGraph n) (symDiff A B) = m →
        HasCutDistLe (cycleGraph n) A B (m / 2) by
      obtain ⟨k, hk, hw⟩ := this _ X Y rfl
      have hcard_le : cutCard (cycleGraph n) (symDiff X Y) ≤ n := by
        have hlen := List.countP_le_length (l := List.finRange (cycleGraph n).edgeCount)
          (p := cutBits (cycleGraph n) (symDiff X Y))
        simp only [List.length_finRange, cycleGraph_edgeCount hn] at hlen; exact hlen
      exact ⟨k, Nat.le_trans hk (Nat.div_le_div_right hcard_le), hw⟩
    intro m; refine Nat.strongRecOn m fun m ih A B hm => ?_
    by_cases h0 : m = 0
    · refine ⟨0, Nat.zero_le _, CutWalk.zero ((cutVec_eq_iff_cutBits_eq _ A B).mpr (funext fun e => ?_))⟩
      cases hx : xor (cutBits (cycleGraph n) A e) (cutBits (cycleGraph n) B e)
      · cases hA : cutBits (cycleGraph n) A e <;> cases hB : cutBits (cycleGraph n) B e <;> simp_all
      · exfalso
        have hlt := list_countP_lt_of_witness (l := List.finRange (cycleGraph n).edgeCount)
          (p := fun _ => false) (q := cutBits (cycleGraph n) (symDiff A B)) (fun _ _ h => by cases h)
          (List.mem_finRange e) rfl (by rw [cutBits_symDiff]; exact hx)
        rw [list_countP_false] at hlt; unfold cutCard at hm; omega
    · obtain ⟨A', hAA', hdec⟩ := hstep_dec A B (by omega)
      obtain ⟨k, hk, hw⟩ := ih (cutCard (cycleGraph n) (symDiff A' B)) (by omega) A' B rfl
      exact ⟨k + 1, by omega, CutWalk.step hAA' hw⟩
  exact ⟨hle, hge⟩

/-! ## Section 3: 1-Skeleton Complexity Bridges (Dantzig 1991 & Bondarenko 1983/1993) -/

/-- A 1-skeleton pivot trajectory (simplex-type walk) on `CUT(G)` from `X` to `Y`. -/
structure SimplexPivotRun {n : Nat} (G : FinGraph n) (X Y : Cut n) where
  -- Number of 1-skeleton edge pivots executed.
  steps : Nat
  -- Verified `CutWalk` along adjacent extreme points of `CUT(G)`.
  trajectory : CutWalk G steps X Y

/-- **Dantzig (1991) Simplex 1-Skeleton Lower Bound (Nikolaev 2024, Section 1):**
Any diameter lower bound `d ≤ d(CUT(G))` yields a hard pair `(X, Y)` forcing every 1-skeleton
pivot algorithm to execute at least `d` iterations. -/
theorem dantzig_simplex_pivot_lower_bound {n d : Nat} {G : FinGraph n} (hd : HasCutDiamGe G d) :
    ∃ X Y : Cut n, ∀ run : SimplexPivotRun G X Y, d ≤ run.steps :=
  let ⟨X, Y, hg⟩ := hd; ⟨X, Y, fun run => hg run.steps run.trajectory⟩

/-- Direct-type linear-decision-tree algorithm eliminating at most `1` vertex per step from a
pairwise-adjacent clique `C` of `CUT(G)` (Bondarenko 1983/1993; Nikolaev 2024, Section 1). -/
structure DirectTypeAlgorithm {n : Nat} (G : FinGraph n) (C : List (Cut n)) where
  -- Number of comparison iterations before halting.
  steps : Nat
  -- Surviving candidate indices from clique `C` at step `t ∈ {0, ..., steps}`.
  active : Fin (steps + 1) → List (Fin C.length)
  -- All `C.length` clique vertices start active.
  init_all : (active ⟨0, Nat.zero_lt_succ steps⟩).length = C.length
  -- Each iteration discards at most `1` vertex of the pairwise-adjacent clique `C`.
  step_elim_le_one : IsCutClique G C → ∀ t : Fin steps,
    (active ⟨t.val, by omega⟩).length ≤ (active ⟨t.val + 1, by omega⟩).length + 1
  -- Termination leaves at most `1` optimal candidate.
  halt_singleton : (active ⟨steps, Nat.lt_succ_self steps⟩).length ≤ 1

/-- **Bondarenko (1983/1993) Direct-Type Clique Lower Bound (Nikolaev 2024, Section 1):**
On any clique `C` of `CUT(G)` of size `ω`, every direct-type algorithm takes at least `ω - 1` steps. -/
theorem bondarenko_directType_lower_bound {n ω : Nat} {G : FinGraph n} (hω : HasCutCliqueGe G ω) :
    ∃ C : List (Cut n), C.length = ω ∧ IsCutClique G C ∧
      ∀ alg : DirectTypeAlgorithm G C, ω - 1 ≤ alg.steps := by
  rcases hω with ⟨C, hlen, hcl⟩
  refine ⟨C, hlen, hcl, fun alg => ?_⟩
  have hstep : ∀ t : Nat, (ht : t ≤ alg.steps) → C.length ≤ (alg.active ⟨t, by omega⟩).length + t := by
    intro t; induction t with
    | zero => intro _; rw [alg.init_all, Nat.add_zero]; exact Nat.le_refl _
    | succ t ih =>
      intro ht; have h1 := ih (by omega); have h2 := alg.step_elim_le_one hcl ⟨t, by omega⟩; dsimp only at h2; omega
  have hfin := hstep alg.steps (Nat.le_refl _); have hhalt := alg.halt_singleton; omega

/-! ## Section 4: Complete Concrete Errata Suite (`[Nikolaev24-E1..E6, P2-1..4]`) and Unified Atlas -/

/-- **`[Nikolaev24-P2-2]` Concrete `K_{1,2}` witness:** for `X = {0}`, `Y = ∅` on `K_{1,2}`,
`compCount (H_{X Δ Y}) = 3`; choosing `L_bad = {0}` trivially swaps `X` and `Y`, whereas
pigeonhole `L_good = {1}` yields a genuinely new midpoint `v(X Δ L_good) + v(Y Δ L_good) = v(X) + v(Y)`. -/
theorem erratum_P2_2_K12_trivial_swap_vs_pigeonhole :
    let G := completeBipartite 1 2; let X : Cut 3 := fun v => decide (v.val = 0); let Y : Cut 3 := fun _ => false
    let L_bad : Cut 3 := fun v => decide (v.val = 0); let L_good : Cut 3 := fun v => decide (v.val = 1)
    compCount (G.cutRemain (symDiff X Y)) = 3 ∧
    cutVec G (symDiff X L_bad) = cutVec G Y ∧ cutVec G (symDiff Y L_bad) = cutVec G X ∧
    (∀ e, cutVec G (symDiff X L_good) e + cutVec G (symDiff Y L_good) e = cutVec G X e + cutVec G Y e) ∧
    cutVec G (symDiff X L_good) ≠ cutVec G X ∧ cutVec G (symDiff X L_good) ≠ cutVec G Y ∧
    cutVec G (symDiff Y L_good) ≠ cutVec G X ∧ cutVec G (symDiff Y L_good) ≠ cutVec G Y := by
  intro G X Y L_bad L_good
  have hconn : IsConnected G := (completeBipartite_one_isTree (m := 2) (by omega)).1
  have hrem_empty : G.cutRemain (symDiff X Y) = emptyGraph 3 := FinGraph.ext (by decide)
  have hsw1 : symDiff X L_bad = Y := funext (by decide); have hsw2 : symDiff Y L_bad = X := funext (by decide)
  have hmid : ∀ e, cutVec G (symDiff X L_good) e + cutVec G (symDiff Y L_good) e =
      cutVec G X e + cutVec G Y e := fun e => by
    have hX : cutBits G X e = true := (by decide : ∀ e', cutBits G X e' = true) e
    have hY : cutBits G Y e = false := (by decide : ∀ e', cutBits G Y e' = false) e
    simp only [cutVec, cutBits_symDiff, hX, hY]; cases cutBits G L_good e <;> simp <;> grind
  exact ⟨by rw [hrem_empty, compCount_emptyGraph], by rw [hsw1], by rw [hsw2], hmid,
    (cutVec_ne_iff_symDiff_splits G hconn _ _).mpr ⟨⟨⟨1, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, rfl⟩⟩,
    (cutVec_ne_iff_symDiff_splits G hconn _ _).mpr ⟨⟨⟨0, by omega⟩, rfl⟩, ⟨⟨2, by omega⟩, rfl⟩⟩,
    (cutVec_ne_iff_symDiff_splits G hconn _ _).mpr ⟨⟨⟨0, by omega⟩, rfl⟩, ⟨⟨2, by omega⟩, rfl⟩⟩,
    (cutVec_ne_iff_symDiff_splits G hconn _ _).mpr ⟨⟨⟨1, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, rfl⟩⟩⟩

/-- **`[Nikolaev24-E3, P2-4]` Empty-edge refutation (`K_1`), verbatim `BRM*(5)` check,
and `|E| = 2^r` tightness:** verifies why `|E| ≥ 1` is required in Theorems 5 and 7, checks all
5 rows of `brmStarMatrix 5` against Nikolaev (2024, p. 9), and re-exports power-of-two tightness. -/
theorem erratum_E3_empty_edge_refutation_and_brmStar5 :
    (completeGraph 1).edgeCount = 0 ∧
    2 * (completeGraph 1).edgeCount < 2 ^ clog2 ((completeGraph 1).edgeCount + 1) ∧
    4 * (completeGraph 1).edgeCount < 2 ^ (clog2 (completeGraph 1).edgeCount + 1) ∧
    (List.finRange 5).map (fun e => (List.finRange (clog2 5 + 1)).map (brmStarMatrix 5 e)) =
      [[false, false, false, true], [false, false, true, false], [false, true, false, false],
       [false, true, true, true], [true, false, false, false]] ∧
    (∀ r : Nat, 2 ^ clog2 (2 ^ r + 1) = 2 * 2 ^ r) := by
  have hK1 : (completeGraph 1).edgeCount = 0 := by decide
  exact ⟨hK1, by rw [hK1]; decide, by rw [hK1]; decide, by decide, two_pow_clog2_pow2_eq⟩

/-- The path graph `P_n` on `Fin n`. -/
def pathGraphN (n : Nat) : FinGraph n where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact ⟨Or.symm, Or.symm⟩
  loopless v := by simp

/-- **`[Nikolaev24-E4]` Concrete `P_4` witness:** deleting `k = 2` edges from the tree `P_4`
leaves `k + 1 = 3` connected components (refuting the published `k - 1 = 1` typo in Section 4.1). -/
theorem erratum_E4_path4_remove_two_edges :
    let T := pathGraphN 4
    let F := (T.delEdge ⟨0, by omega⟩ ⟨1, by omega⟩).delEdge ⟨1, by omega⟩ ⟨2, by omega⟩
    IsTree T ∧ F.IsSubgraph T ∧ F.edgeCount + 2 = T.edgeCount ∧ compCount F = 3 := by
  intro T F
  have hTconn : IsConnected T := ⟨by omega, fun u v => by
    have h0 : ∀ k, (hk : k < 4) → Reachable T ⟨0, by omega⟩ ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih => intro hk; exact (ih (by omega)).trans (Reachable.step (by simp [T, pathGraphN]) (Reachable.refl _))
    exact (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)⟩
  have hTf : IsForest T := fun u v huv hr => by
    have hsep : ∀ (p q : Fin 4), p.val + 1 = q.val →
        ∀ x y : Fin 4, Reachable (T.delEdge p q) x y → (x.val ≤ p.val ↔ y.val ≤ p.val) := fun p q hpq x y hxy => by
      induction hxy with
      | refl _ => exact Iff.rfl
      | @step a b _ hadj _ ih =>
        have hstep : a.val ≤ p.val ↔ b.val ≤ p.val := by
          simp only [FinGraph.delEdge, T, pathGraphN, sameUnorderedEdge, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hadj
          rcases hadj with ⟨hab1 | hab2, hnot⟩
          · exact ⟨fun h => by by_cases hbc : b.val ≤ p.val
                               · exact hbc
                               · exact absurd (Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩) hnot, fun _ => by omega⟩
          · exact ⟨fun _ => by omega, fun h => by by_cases hac : a.val ≤ p.val
                                                  · exact hac
                                                  · exact absurd (Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩) hnot⟩
        exact hstep.trans ih
    simp only [T, pathGraphN, decide_eq_true_eq] at huv; rcases huv with h1 | h2
    · have := (hsep u v h1 u v hr).mp (Nat.le_refl _); omega
    · rw [T.delEdge_comm] at hr; have := (hsep v u h2 v u hr.symm).mp (Nat.le_refl _); omega
  have hsub : F.IsSubgraph T := FinGraph.isSubgraph_trans
    ((T.delEdge ⟨0, by omega⟩ ⟨1, by omega⟩).delEdge_isSubgraph _ _) (T.delEdge_isSubgraph _ _)
  have hk2 : F.edgeCount + 2 = T.edgeCount := by decide
  exact ⟨⟨hTconn, hTf⟩, hsub, hk2, tree_remove_edges_compCount ⟨hTconn, hTf⟩ hsub hk2⟩

/-- **`[Nikolaev24-E5, P2-4]` Concrete `K_{2,3}`, `K_4` (`k = 3`), and `CUT(K_3)` (`Fig. 1`) witnesses:**
1. `K_{2,3}` (`|V| = 5`) is an `almost tree (2)` with `⌊5/3⌋ = 1 < 2 = ⌈(5-1)/3⌉ = d(CUT(K_{2,3}))`.
2. `K_4` is an `almost tree (3)` with adjacent cut `S = {0, 1}` attaining `|δ(S)| = 4 = 3 + 1`.
3. `CUT(K_3)` (`Fig. 1`) has `4` canonical vertices `(0,0,0), (1,0,1), (0,1,1), (1,1,0)`, `d = 1`, `ω = 4`. -/
theorem erratum_E5_K23_K4_CUTK3 :
    (IsAlmostTree (completeBipartite 2 3) 2 ∧ 5 / 3 < (5 + 1) / 3 ∧ HasExactCutDiam (completeBipartite 2 3) 2) ∧
    (IsAlmostTree (completeGraph 4) 3 ∧
      CutAdj (completeGraph 4) (fun v : Fin 4 => decide (v.val < 2)) (fun _ => false) ∧
      cutCard (completeGraph 4) (fun v : Fin 4 => decide (v.val < 2)) = 4) ∧
    ((completeGraph 3).edgeCount = 3 ∧ HasExactCutDiam (completeGraph 3) 1 ∧ HasExactCutClique (completeGraph 3) 4 ∧
      (canonicalCuts 3 (by omega)).map
        (fun S => (List.finRange (completeGraph 3).edgeCount).map (cutBits (completeGraph 3) S)) =
        [[false, false, false], [true, false, true], [false, true, true], [true, true, false]]) := by
  have hsub_restrict : ∀ {n : Nat} {G : FinGraph n} {M : Subgraph n},
      M.InGraph G → M.graph.IsSubgraph (G.restrict M.verts) := fun {_ _ M} hMG u v huv => by
    simp [FinGraph.restrict, (M.edges_in u v huv).1, (M.edges_in u v huv).2, hMG u v huv]
  have hK23_at2 : IsAlmostTree (completeBipartite 2 3) 2 := by
    have hps := bipartitePart_partSize 2 3
    have hconn : IsConnected (completeBipartite 2 3) := completeKPartite_connected (Nat.le_refl 2) fun r => by
      cases r with | mk rv hlt => have : rv = 0 ∨ rv = 1 := (by omega); rcases this with rfl | rfl <;> omega
    have hall : ∀ S ∈ allBoolVecs 5, 3 ≤ (List.finRange 5).countP S →
        ((completeBipartite 2 3).restrict S).edgeCount + 1 ≤ (List.finRange 5).countP S + 2 := by decide
    refine ⟨hconn, fun M ⟨hMG, hMbi, _⟩ => ?_⟩
    have := FinGraph.edgeCount_le_of_isSubgraph (hsub_restrict hMG)
    have : ((completeBipartite 2 3).restrict M.verts).edgeCount + 1 ≤ M.vertCount + 2 :=
      hall M.verts (mem_allBoolVecs 5 M.verts) hMbi.2.1
    unfold Subgraph.edgeCount; omega
  have hK4_at3 : IsAlmostTree (completeGraph 4) 3 := by
    have hall : ∀ S ∈ allBoolVecs 4, 3 ≤ (List.finRange 4).countP S →
        ((completeGraph 4).restrict S).edgeCount + 1 ≤ (List.finRange 4).countP S + 3 := by decide
    refine ⟨completeGraph_connected (by omega), fun M ⟨hMG, hMbi, _⟩ => ?_⟩
    have := FinGraph.edgeCount_le_of_isSubgraph (hsub_restrict hMG)
    have : ((completeGraph 4).restrict M.verts).edgeCount + 1 ≤ M.vertCount + 3 :=
      hall M.verts (mem_allBoolVecs 4 M.verts) hMbi.2.1
    unfold Subgraph.edgeCount; omega
  have hK4_adj : CutAdj (completeGraph 4) (fun v : Fin 4 => decide (v.val < 2)) (fun _ => false) :=
    (completeGraph_cutAdj_iff (by omega) _ _).mpr
      ((cutVec_ne_iff_symDiff_splits (completeGraph 4) (completeGraph_connected (by omega)) _ _).mpr
        ⟨⟨⟨0, by omega⟩, rfl⟩, ⟨⟨2, by omega⟩, rfl⟩⟩)
  have hK3 := corollary1_completeGraph (n := 3) (by omega)
  exact ⟨⟨hK23_at2, by omega, theorem8_completeBipartite_diam (by omega) (by omega)⟩,
         ⟨hK4_at3, hK4_adj, by decide⟩, ⟨by decide, hK3.1, hK3.2, by decide⟩⟩

/-- **`[Nikolaev24-E6]` Concrete `K_1` boundary witness:** `K_1` is a tree on `1` vertex with
`d(CUT(K_1)) = 0` and exact clique number `ω(CUT(K_1)) = 1 ≠ 2`, proving `|V| ≥ 2` is essential
in Corollary 2. -/
theorem erratum_E6_K1_tree_clique_one :
    IsTree (completeGraph 1) ∧ HasExactCutDiam (completeGraph 1) 0 ∧ HasExactCutClique (completeGraph 1) 1 := by
  have hec : (completeGraph 1).edgeCount = 0 := by decide
  have htree : IsTree (completeGraph 1) := ⟨completeGraph_connected (Nat.le_refl 1), fun u v huv => by
    have : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega); subst this; simp [completeGraph] at huv⟩
  have hno_adj : ∀ X Y : Cut 1, ¬ CutAdj (completeGraph 1) X Y := fun X Y hadj => by
    apply hadj.ne; funext e; exfalso; have hlt := e.isLt; omega
  have hdiam : HasExactCutDiam (completeGraph 1) 0 :=
    ⟨fun X Y => ⟨0, Nat.le_refl 0, CutWalk.zero (funext fun e => by exfalso; have hlt := e.isLt; omega)⟩,
     ⟨fun _ => false, fun _ => false, fun k _ => Nat.zero_le k⟩⟩
  have hclGe : HasCutCliqueGe (completeGraph 1) 1 := ⟨[fun _ => false], rfl, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    simp only [List.length_singleton] at hi hj; exact absurd (Fin.ext (by dsimp only; omega)) hij⟩
  have hclLe : HasCutCliqueLe (completeGraph 1) 1 := fun C hC => by
    cases C with
    | nil => exact Nat.zero_le 1
    | cons X rest => cases rest with
      | nil => exact Nat.le_refl 1
      | cons Y _ =>
        exact absurd (hC ⟨0, by simp⟩ ⟨1, by simp⟩ (fun h => by have := congrArg Fin.val h; simp at this)) (hno_adj X Y)
  exact ⟨htree, hdiam, hclGe, hclLe⟩

/-- Unified formalization package bundling all theorems, corollaries, lemmas, tightness results,
complexity bridges, and kernel-checked errata witnesses for Nikolaev (2024). -/
structure Nikolaev24CutPolytope1SkeletonPackage : Prop where
  -- Theorem 1 (Barahona-Mahjoub 1986): 1-skeleton adjacency equivalence.
  thm1_barahona_mahjoub : ∀ {n : Nat} (G : FinGraph n), IsConnected G → ∀ X Y : Cut n,
    (CutEdgeExposed G X Y ↔ compCount (G.cutRemain (symDiff X Y)) = 2) ∧
    (CutEdgeSegment G X Y ↔ compCount (G.cutRemain (symDiff X Y)) = 2) ∧ (CutEdgeExposed G X Y ↔ CutEdgeSegment G X Y)
  -- Corollary 1 (Barahona-Mahjoub 1986): `K_n` (`n ≥ 2`) has `d = 1` and `ω = 2^(n - 1)`.
  cor1_completeGraph : ∀ {n : Nat}, 2 ≤ n →
    HasExactCutDiam (completeGraph n) 1 ∧ HasExactCutClique (completeGraph n) (2 ^ (n - 1))
  -- Theorem 2 (Neto 2016): connected spanning subgraph adjacency inheritance.
  thm2_subgraph_adjacency : ∀ {n : Nat} {G' G : FinGraph n},
    G'.IsSubgraph G → IsConnected G' → ∀ {X Y : Cut n}, CutAdj G' X Y → CutAdj G X Y
  -- Theorem 3 (Neto 2016): `CUT(T) = [0, 1]^{|V| - 1}` with Hamming-1 adjacency.
  thm3_tree_hypercube : ∀ {n : Nat} (T : FinGraph n), IsTree T → T.edgeCount + 1 = n ∧
    (∀ b : Fin T.edgeCount → Bool, ∃ S : Cut n, cutBits T S = b) ∧
    (∀ x : Fin T.edgeCount → Rat, InCutPolytope T x ↔ ∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (∀ X Y : Cut n, CutAdj T X Y ↔ hammingDist (cutBits T X) (cutBits T Y) = 1)
  -- Corollary 2 (guarded `|V| ≥ 2`, `[Nikolaev24-E6]`): tree exact diameter `|V| - 1` and clique `2`.
  cor2_tree_diam_clique : ∀ {n : Nat} (T : FinGraph n), IsTree T → 2 ≤ n →
    HasExactCutDiam T (n - 1) ∧ HasExactCutClique T 2
  -- Cactus characterization biconditional `IsCactus G ↔ IsAlmostTree G 1`.
  cactus_iff_almostTree1 : ∀ {n : Nat} {G : FinGraph n}, IsCactus G ↔ IsAlmostTree G 1
  -- Lemma 1 (Nikolaev 2024): cactus adjacent cut cardinality `|δ(X Δ Y)| ≤ 2`.
  lem1_cactus_adj : ∀ {n : Nat} {G : FinGraph n}, IsCactus G → ∀ {X Y : Cut n},
    CutAdj G X Y → cutCard G (symDiff X Y) ≤ 2
  -- Theorem 4 (Nikolaev 2024): cactus diameter `⌊|V|/2⌋ ≤ d ≤ |V| - 1`.
  thm4_cactus_diam : ∀ {n : Nat} {G : FinGraph n}, IsCactus G → HasCutDiamGe G (n / 2) ∧ HasCutDiamLe G (n - 1)
  -- Theorem 5 (Nikolaev 2024, guarded `|E| ≥ 1`, `[Nikolaev24-E3]`): cactus BRM clique upper bound.
  thm5_cactus_clique : ∀ {n : Nat} {G : FinGraph n}, IsCactus G → 1 ≤ G.edgeCount →
    HasCutChromLe G (2 ^ clog2 (G.edgeCount + 1)) ∧ HasCutCliqueLe G (2 ^ clog2 (G.edgeCount + 1)) ∧
    2 ^ clog2 (G.edgeCount + 1) ≤ 2 * G.edgeCount
  -- Cycle tightness (`C_n`, `n ≥ 3`): `d = ⌊n/2⌋` and `ω ≥ n`.
  cycle_tightness : ∀ {n : Nat}, 3 ≤ n → (cycleGraph n).edgeCount = n ∧ IsAlmostTree (cycleGraph n) 1 ∧
    HasExactCutDiam (cycleGraph n) (n / 2) ∧ HasCutCliqueGe (cycleGraph n) n
  -- Lemma 2 (Nikolaev 2024, all `almost tree (k)`): `|δ(X Δ Y)| ≤ k + 1`.
  lem2_almostTree_adj : ∀ {n k : Nat} {G : FinGraph n}, IsAlmostTree G k → ∀ {X Y : Cut n},
    CutAdj G X Y → cutCard G (symDiff X Y) ≤ k + 1
  -- Theorem 6 (Nikolaev 2024, sharpened `[Nikolaev24-E5]`): `⌊|V|/3⌋ ≤ ⌈(|V|-1)/3⌉ ≤ d ≤ |V| - 1`.
  thm6_almostTree2_diam : ∀ {n : Nat} {G : FinGraph n}, IsAlmostTree G 2 →
    n / 3 ≤ (n + 1) / 3 ∧ HasCutDiamGe G ((n + 1) / 3) ∧ HasCutDiamGe G (n / 3) ∧ HasCutDiamLe G (n - 1)
  -- Theorem 7 (Nikolaev 2024, guarded `|E| ≥ 1`, `[Nikolaev24-E3]`): almost-tree-`(2)` `BRM*` bound.
  thm7_almostTree2_clique : ∀ {n : Nat} {G : FinGraph n}, IsAlmostTree G 2 → 1 ≤ G.edgeCount →
    HasCutChromLe G (2 ^ (clog2 G.edgeCount + 1)) ∧ HasCutCliqueLe G (2 ^ (clog2 G.edgeCount + 1)) ∧
    2 ^ (clog2 G.edgeCount + 1) ≤ 4 * G.edgeCount
  -- Theorem 8 (Neto 2016): `d(CUT(K_{n₁,n₂})) = 2` for `n₁, n₂ ≥ 2`.
  thm8_bipartite_diam : ∀ {n₁ n₂ : Nat}, 2 ≤ n₁ → 2 ≤ n₂ → HasExactCutDiam (completeBipartite n₁ n₂) 2
  -- Theorem 9 (Nikolaev 2024): `ω(CUT(K_{n₁,n₂})) ≥ 2^(min n₁ n₂ - 1)` for `n₁, n₂ ≥ 1`.
  thm9_bipartite_clique : ∀ {n₁ n₂ : Nat}, 1 ≤ n₁ → 1 ≤ n₂ →
    HasCutCliqueGe (completeBipartite n₁ n₂) (2 ^ (min n₁ n₂ - 1))
  -- Theorem 10 (Nikolaev 2024, repaired `[Nikolaev24-E1]`): `d(CUT(K_{n₁,n₂,n₃})) = 2`.
  thm10_tripartite_diam : ∀ {n₁ n₂ n₃ : Nat}, 2 ≤ n₁ → 2 ≤ n₂ → 2 ≤ n₃ →
    HasExactCutDiam (completeTripartite n₁ n₂ n₃) 2
  -- Theorem 11 (Nikolaev 2024, repaired `[Nikolaev24-E1, P2-1]`): `d(CUT(K_{n_1,...,n_k})) = 2`.
  thm11_kPartite_diam : ∀ {n k : Nat} {part : Fin n → Fin k},
    2 ≤ k → (∀ r : Fin k, 2 ≤ partSize part r) → HasExactCutDiam (completeKPartite part) 2
  -- Theorem 12 (Nikolaev 2024, guarded `[Nikolaev24-E2]`): `ω(CUT(K_{n_1,...,n_k})) ≥ 2^(n_2 - 1)`.
  thm12_kPartite_clique : ∀ {n k : Nat} {part : Fin n → Fin k} (hk : 2 ≤ k),
    (∀ i j : Fin k, i.val ≤ j.val → partSize part j ≤ partSize part i) → 1 ≤ partSize part ⟨1, by omega⟩ →
    HasCutCliqueGe (completeKPartite part) (2 ^ (partSize part ⟨1, by omega⟩ - 1))
  -- Section 1 complexity bridges: Dantzig pivots, Bondarenko direct-type lower bound, Table 1 leap.
  complexity_bridges :
    (∀ {n d : Nat} {G : FinGraph n}, HasCutDiamGe G d → ∃ X Y : Cut n, ∀ run : SimplexPivotRun G X Y, d ≤ run.steps) ∧
    (∀ {n ω : Nat} {G : FinGraph n}, HasCutCliqueGe G ω →
      ∃ C : List (Cut n), C.length = ω ∧ IsCutClique G C ∧ ∀ alg : DirectTypeAlgorithm G C, ω - 1 ≤ alg.steps) ∧
    (∀ {s : Nat}, 12 ≤ s → (completeBipartite s s).edgeCount = s * s ∧
      HasCutCliqueGe (completeBipartite s s) (2 ^ (s - 1)) ∧ 4 * (completeBipartite s s).edgeCount < 2 ^ (s - 1))
  -- `[Nikolaev24-E1, P2-1, E2]` K-partite refutations and sharpness witnesses.
  errata_kPartite :
    (let G := completeTripartite 2 2 2; let p := tripartitePart 2 2 2
     let X : Cut 6 := fun v => decide (v.val < 4); let Y : Cut 6 := fun _ => false
     let Z : Cut 6 := fun v => xor (X v) (decide (v.val = 0 ∨ v.val = 4))
     ¬ ((∃ v : Fin 6, p v = ⟨0, by omega⟩ ∧ X v = false) ∧ (∃ v : Fin 6, p v = ⟨1, by omega⟩ ∧ Y v = false)) ∧
     ¬ ((∃ v : Fin 6, p v = ⟨0, by omega⟩ ∧ Y v = false) ∧ (∃ v : Fin 6, p v = ⟨1, by omega⟩ ∧ X v = false)) ∧
     ¬ CutAdj G X Y ∧ CutAdj G X Z ∧ CutAdj G Y Z) ∧
    (let G := completeBipartite 3 3; let X : Cut 6 := fun v => decide (v.val < 2); let Y : Cut 6 := fun _ => false
     let Zb : Cut 6 := fun v => xor (X v) (decide (v.val = 0 ∨ v.val = 2))
     let Zg : Cut 6 := fun v => xor (X v) (decide (v.val = 0 ∨ v.val = 3))
     ¬ CutAdj G X Y ∧ ¬ CutAdj G X Zb ∧ ¬ CutAdj G Y Zb ∧ CutAdj G X Zg ∧ CutAdj G Y Zg) ∧
    (IsTree (completeBipartite 1 3) ∧ HasExactCutDiam (completeBipartite 1 3) 3) ∧
    HasExactCutDiam (completeTripartite 1 2 2) 2 ∧
    (∀ n : Nat, let G1 := completeKPartite (fun _ : Fin n => (⟨0, Nat.zero_lt_one⟩ : Fin 1))
      G1.edgeCount = 0 ∧ HasExactCutClique G1 1 ∧ HasCutCliqueGe (completeBipartite 3 1) (2 ^ (min 3 1 - 1)))
  -- `[Nikolaev24-P2-2, E3, E4, E5, E6, P2-4]` Sparse-graph & BRM errata witnesses.
  errata_sparse_and_brm :
    (let G := completeBipartite 1 2; let X : Cut 3 := fun v => decide (v.val = 0); let Y : Cut 3 := fun _ => false
     let Lb : Cut 3 := fun v => decide (v.val = 0); let Lg : Cut 3 := fun v => decide (v.val = 1)
     compCount (G.cutRemain (symDiff X Y)) = 3 ∧ cutVec G (symDiff X Lb) = cutVec G Y ∧
     cutVec G (symDiff Y Lb) = cutVec G X ∧ cutVec G (symDiff X Lg) ≠ cutVec G X ∧
     cutVec G (symDiff X Lg) ≠ cutVec G Y) ∧
    ((completeGraph 1).edgeCount = 0 ∧ 2 * (completeGraph 1).edgeCount < 2 ^ clog2 ((completeGraph 1).edgeCount + 1) ∧
     4 * (completeGraph 1).edgeCount < 2 ^ (clog2 (completeGraph 1).edgeCount + 1) ∧
     ∀ r : Nat, 2 ^ clog2 (2 ^ r + 1) = 2 * 2 ^ r) ∧
    (let T := pathGraphN 4; let F := (T.delEdge ⟨0, by omega⟩ ⟨1, by omega⟩).delEdge ⟨1, by omega⟩ ⟨2, by omega⟩
     IsTree T ∧ F.IsSubgraph T ∧ F.edgeCount + 2 = T.edgeCount ∧ compCount F = 3) ∧
    (IsAlmostTree (completeBipartite 2 3) 2 ∧ 5 / 3 < (5 + 1) / 3 ∧ HasExactCutDiam (completeBipartite 2 3) 2 ∧
     IsAlmostTree (completeGraph 4) 3 ∧ cutCard (completeGraph 4) (fun v : Fin 4 => decide (v.val < 2)) = 4 ∧
     HasExactCutClique (completeGraph 3) 4) ∧
    (IsTree (completeGraph 1) ∧ HasExactCutDiam (completeGraph 1) 0 ∧ HasExactCutClique (completeGraph 1) 1)

/-- **Master Atlas Theorem (Nikolaev 2024):** Complete zero-`Mathlib` formalization of
*"On 1-skeleton of the cut polytopes"* (*MOTOR 2024*, LNCS 14766 / `arXiv:2402.13591v1`),
including all theorems (`Thms 1–12`, `Cors 1–2`, `Lems 1–2`), the cactus biconditional,
`C_n` tightness, complexity bridges, and all concrete errata & sharpness witnesses. -/
theorem nikolaev24_cutPolytope1Skeleton_atlas : Nikolaev24CutPolytope1SkeletonPackage :=
  { thm1_barahona_mahjoub := theorem1_barahona_mahjoub, cor1_completeGraph := corollary1_completeGraph
    thm2_subgraph_adjacency := theorem2_subgraph_adjacency, thm3_tree_hypercube := theorem3_tree_hypercube
    cor2_tree_diam_clique := corollary2_tree_diam_clique, cactus_iff_almostTree1 := isCactus_iff_isAlmostTree_one
    lem1_cactus_adj := lemma1_isCactus_adjacency, thm4_cactus_diam := theorem4_isCactus_diameter
    thm5_cactus_clique := theorem5_isCactus_clique
    cycle_tightness := fun hn =>
      ⟨cycleGraph_edgeCount hn, cycleGraph_isAlmostTree_one hn, cycleGraph_exact_diam hn, cycleGraph_clique_ge hn⟩
    lem2_almostTree_adj := almostTree_adj_cut_card_le, thm6_almostTree2_diam := theorem6_almostTree2_diameter
    thm7_almostTree2_clique := theorem7_almostTree2_clique, thm8_bipartite_diam := theorem8_completeBipartite_diam
    thm9_bipartite_clique := theorem9_completeBipartite_clique
    thm10_tripartite_diam := theorem10_completeTripartite_diam
    thm11_kPartite_diam := theorem11_completeKPartite_diam, thm12_kPartite_clique := theorem12_completeKPartite_clique
    complexity_bridges :=
      ⟨dantzig_simplex_pivot_lower_bound, bondarenko_directType_lower_bound, table1_phase_transition_Kss⟩
    errata_kPartite :=
      ⟨let h := refutation_thm10_case3_K222; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
       refutation_same_part_witness_K33, sharpness_thm8_K13, sharpness_thm10_K122, boundary_thm12_k1_and_n2_one⟩
    errata_sparse_and_brm :=
      ⟨let h := erratum_P2_2_K12_trivial_swap_vs_pigeonhole; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
       let h := erratum_E3_empty_edge_refutation_and_brmStar5; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
       erratum_E4_path4_remove_two_edges,
       let h := erratum_E5_K23_K4_CUTK3; ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2.2, h.2.2.2.2.1⟩,
       erratum_E6_K1_tree_clique_one⟩ }

end PNP.Nikolaev24CutPolytope1SkeletonAtlas
