/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BarrettVHL05BilinearRankCore

/-!
# Structural Forbidden-Subgraph Core for Minimum Rank Two (`BarrettVHL05`)

This module develops the graph-theoretic and forbidden-subgraph foundations used in
Barrett, van der Holst, and Loewy (2005), *"Graphs whose minimal rank is two:
The finite fields case"* (*Electronic Journal of Linear Algebra*, Vol. 14, pp. 32--42),
inlining all structural lemmas cited from the infinite-field companion paper (2004) in
pure Lean 4 Core.

## Contents

1. Induced-subgraph combinatorics (`IsFree`, complements, unions, joins, isomorphisms,
   and disjoint-union / join-extension constructors).
2. Explicit definitions and Figure 1.1 complement identities for `pathGraph`, `graphRep`,
   `completeTripartite`, `pawGraph`, `diamondGraph`, `wHat4Graph`, `ltimesGraph`,
   and `dartGraph`.
3. **Proposition 7:** Characterization and four-way component partition (`CompPartition`)
   of `(P_4, paw, diamond)`-free graphs, together with slot-allocation lemmas and
   component-tracked induced-subgraph extractors (`CompEmbed`).
4. **Theorem 9:** Dominating-vertex reduction characterizing
   `(K_{s_1} u ... u K_{p_1,q_1} u ...) v K_r` as `(P_4, paw u K_1, diamond u K_1,
   W_hat_4, K_{2,2,2})`-free graphs.
5. **Corollary 17 & Proposition 18:** Connected `P_4`-free join-extension lemma
   (via Seinsche's theorem) eliminating `P_3 u K_1`, `K_2 u 2 K_1`, `P_3 u K_2`,
   and `3 K_2` on connected graphs.
-/

namespace PNP.BarrettVHL05

open PNP.Hughes06
open PNP.DingK06

/-! ## Section 1: Induced-Subgraph Combinatorics -/

private theorem nodup_getElem_inj {alpha_T : Type} :
    forall {l : List alpha_T}, l.Nodup ->
      forall {i j : Nat} (hi : i < l.length) (hj : j < l.length),
        l[i] = l[j] -> i = j
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | x :: xs, hnd, i, j, hi, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd'.1 (by rw [heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd'.1 (by rw [<- heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (nodup_getElem_inj hnd'.2 (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) heq)

/-- A graph `G` is `H`-free when `G` contains no induced subgraph isomorphic to `H`. -/
def IsFree {n m : Nat} (H : FinGraph m) (G : FinGraph n) : Prop :=
  Not (HasInducedSubgraph G H)

/-- Extensionality for `FinGraph n`: two graphs with identical adjacency are equal. -/
theorem finGraph_ext {n : Nat} {G1 G2 : FinGraph n}
    (h : forall u v : Fin n, G1.adj u v = G2.adj u v) : G1 = G2 := by
  cases G1 with
  | mk a1 s1 l1 =>
    cases G2 with
    | mk a2 s2 l2 =>
      have ha : a1 = a2 := funext fun u => funext fun v => h u v
      subst ha; rfl

/-- Double complement of a `FinGraph` is the original graph. -/
theorem finGraph_compl_compl {n : Nat} (G : FinGraph n) : G.compl.compl = G := by
  apply finGraph_ext
  intro u v
  dsimp only [FinGraph.compl]
  by_cases huv : u = v
  . subst huv; simp [G.loopless]
  . simp [beq_false_of_ne huv]

/-- Complement of a disjoint union equals the join of the complements. -/
theorem finGraph_union_compl {n1 n2 : Nat} (G1 : FinGraph n1) (G2 : FinGraph n2) :
    (G1.union G2).compl = G1.compl.join G2.compl := by
  apply finGraph_ext
  intro u v
  dsimp only [FinGraph.compl, FinGraph.union, FinGraph.join]
  by_cases h1 : u.val < n1 <;> by_cases h2 : v.val < n1
  . simp only [h1, h2, dite_true]
    by_cases huv : u = v
    . subst huv; simp
    . have hne1 : (u == v) = false := beq_false_of_ne huv
      have hne2 : ((Fin.mk u.val h1 : Fin n1) == Fin.mk v.val h2) = false :=
        beq_false_of_ne (fun h => huv (Fin.ext (by
          have hv := congrArg Fin.val h; exact hv)))
      simp [hne1, hne2]
  . have huv : Ne u v := fun h => h2 (by rw [<- h]; exact h1)
    simp [h1, h2, beq_false_of_ne huv]
  . have huv : Ne u v := fun h => h1 (by rw [h]; exact h2)
    simp [h1, h2, beq_false_of_ne huv]
  . simp only [h1, h2, dite_false]
    by_cases huv : u = v
    . subst huv; simp
    . have hne1 : (u == v) = false := beq_false_of_ne huv
      have hne2 : ((Fin.mk (u.val - n1) (by omega) : Fin n2) ==
          Fin.mk (v.val - n1) (by omega)) = false :=
        beq_false_of_ne (fun h => huv (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp only at hv; omega)))
      simp [hne1, hne2]

/-- Complement of a join equals the disjoint union of the complements. -/
theorem finGraph_join_compl {n1 n2 : Nat} (G1 : FinGraph n1) (G2 : FinGraph n2) :
    (G1.join G2).compl = G1.compl.union G2.compl := by
  have h := finGraph_union_compl G1.compl G2.compl
  rw [finGraph_compl_compl, finGraph_compl_compl] at h
  rw [<- h, finGraph_compl_compl]

/-- Identity graph isomorphism. -/
def finGraphIsoRefl {n : Nat} (G : FinGraph n) : FinGraphIso G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj _ _ := rfl

/-- Reflexivity of `HasInducedSubgraph`. -/
theorem hasInduced_refl {n : Nat} (G : FinGraph n) : HasInducedSubgraph G G :=
  Exists.intro id (And.intro (fun _ _ h => h) (fun _ _ => rfl))

/-- An isomorphism `G1 ~= G2` yields an induced subgraph embedding of `G1` into `G2`. -/
theorem hasInduced_of_iso {n1 n2 : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2}
    (iso : FinGraphIso G1 G2) : HasInducedSubgraph G2 G1 :=
  Exists.intro iso.toFun
    (And.intro
      (fun i j hij => by
        have h := congrArg iso.invFun hij
        rw [iso.left_inv, iso.left_inv] at h
        exact h)
      (fun i j => (iso.map_adj i j).symm))

/-- `HasInducedSubgraph` is invariant under isomorphism of the host graph. -/
theorem hasInduced_iso_left {n1 n2 m : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2} {H : FinGraph m}
    (iso : FinGraphIso G1 G2) : HasInducedSubgraph G1 H <-> HasInducedSubgraph G2 H :=
  Iff.intro
    (fun h => hasInducedSubgraph_trans h (hasInduced_of_iso iso))
    (fun h => hasInducedSubgraph_trans h (hasInduced_of_iso (finGraphIsoSymm iso)))

/-- `HasInducedSubgraph` is invariant under isomorphism of the pattern graph. -/
theorem hasInduced_iso_right {n m1 m2 : Nat} {G : FinGraph n} {H1 : FinGraph m1} {H2 : FinGraph m2}
    (iso : FinGraphIso H1 H2) : HasInducedSubgraph G H1 <-> HasInducedSubgraph G H2 :=
  Iff.intro
    (fun h => hasInducedSubgraph_trans (hasInduced_of_iso (finGraphIsoSymm iso)) h)
    (fun h => hasInducedSubgraph_trans (hasInduced_of_iso iso) h)

/-- `IsFree` is invariant under isomorphism of the host graph. -/
theorem isFree_iso_left {n1 n2 m : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2} {H : FinGraph m}
    (iso : FinGraphIso G1 G2) : IsFree H G1 <-> IsFree H G2 :=
  not_congr (hasInduced_iso_left iso)

/-- `IsFree` is invariant under isomorphism of the pattern graph. -/
theorem isFree_iso_right {n m1 m2 : Nat} {G : FinGraph n} {H1 : FinGraph m1} {H2 : FinGraph m2}
    (iso : FinGraphIso H1 H2) : IsFree H1 G <-> IsFree H2 G :=
  not_congr (hasInduced_iso_right iso)

/-- `H`-freeness is hereditary under induced subgraphs. -/
theorem isFree_of_hasInduced {n m1 m2 : Nat} {G : FinGraph n} {H1 : FinGraph m1} {H2 : FinGraph m2}
    (hsub : HasInducedSubgraph H2 H1) (hfree : IsFree H1 G) : IsFree H2 G :=
  fun h2 => hfree (hasInducedSubgraph_trans hsub h2)

/-- Induced subgraph embeddings commute with graph complementation. -/
theorem hasInduced_compl_iff {n m : Nat} (G : FinGraph n) (H : FinGraph m) :
    HasInducedSubgraph G.compl H.compl <-> HasInducedSubgraph G H := by
  have fwd : forall (A : FinGraph n) (B : FinGraph m),
      HasInducedSubgraph A B -> HasInducedSubgraph A.compl B.compl := by
    intro A B h
    let (Exists.intro f (And.intro hinj hadj)) := h
    refine Exists.intro f (And.intro hinj (fun i j => ?_))
    dsimp only [FinGraph.compl]
    by_cases hij : i = j
    . subst hij; simp
    . have hne1 : (i == j) = false := beq_false_of_ne hij
      have hne2 : (f i == f j) = false := beq_false_of_ne (fun heq => hij (hinj i j heq))
      simp only [hne1, hne2, Bool.false_eq_true, ite_false, hadj i j]
  refine Iff.intro (fun h => ?_) (fwd G H)
  have h2 := fwd G.compl H.compl h
  rw [finGraph_compl_compl, finGraph_compl_compl] at h2
  exact h2

/-- Forbidden-subgraph freeness commutes with graph complementation. -/
theorem isFree_compl_iff {n m : Nat} (G : FinGraph n) (H : FinGraph m) :
    IsFree H.compl G.compl <-> IsFree H G :=
  not_congr (hasInduced_compl_iff G H)

/-- Equivalence of `H^c`-freeness in `G` and `H`-freeness in `G^c`. -/
theorem isFree_compl_left_iff {n m : Nat} (G : FinGraph n) (H : FinGraph m) :
    IsFree H.compl G <-> IsFree H G.compl := by
  have h := isFree_compl_iff G.compl H
  rw [finGraph_compl_compl] at h
  exact h

/-- Graph isomorphism commutes with complementation. -/
def finGraphIsoCompl {n1 n2 : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2}
    (iso : FinGraphIso G1 G2) : FinGraphIso G1.compl G2.compl where
  toFun := iso.toFun
  invFun := iso.invFun
  left_inv := iso.left_inv
  right_inv := iso.right_inv
  map_adj u v := by
    dsimp only [FinGraph.compl]
    by_cases huv : u = v
    . subst huv; simp
    . have hne1 : (u == v) = false := beq_false_of_ne huv
      have hne2 : (iso.toFun u == iso.toFun v) = false := beq_false_of_ne (fun h => huv (by
        have h' := congrArg iso.invFun h
        rw [iso.left_inv, iso.left_inv] at h'; exact h'))
      simp only [hne1, hne2, Bool.false_eq_true, ite_false, iso.map_adj u v]

/-- Commutativity isomorphism `G1 u G2 ~= G2 u G1`. -/
def finGraphUnionComm {n1 n2 : Nat} (G1 : FinGraph n1) (G2 : FinGraph n2) :
    FinGraphIso (G1.union G2) (G2.union G1) where
  toFun i :=
    if h : i.val < n1 then Fin.mk (n2 + i.val) (by omega)
    else Fin.mk (i.val - n1) (by omega)
  invFun j :=
    if h : j.val < n2 then Fin.mk (n1 + j.val) (by omega)
    else Fin.mk (j.val - n2) (by omega)
  left_inv i := by
    by_cases h : i.val < n1
    . simp only [h, dite_true, show Not (n2 + i.val < n2) by omega, dite_false]
      apply Fin.ext; dsimp only; omega
    . simp only [h, dite_false, show i.val - n1 < n2 by omega, dite_true]
      apply Fin.ext; dsimp only; omega
  right_inv j := by
    by_cases h : j.val < n2
    . simp only [h, dite_true, show Not (n1 + j.val < n1) by omega, dite_false]
      apply Fin.ext; dsimp only; omega
    . simp only [h, dite_false, show j.val - n2 < n1 by omega, dite_true]
      apply Fin.ext; dsimp only; omega
  map_adj u v := by
    dsimp only [FinGraph.union]
    by_cases hu : u.val < n1 <;> by_cases hv : v.val < n1
    . simp only [hu, hv, show Not (n2 + u.val < n2) by omega, show Not (n2 + v.val < n2) by omega,
        dite_true, dite_false]
      have hfu : (Fin.mk (n2 + u.val - n2) (by omega) : Fin n1) = Fin.mk u.val hu := Fin.ext (by dsimp only; omega)
      have hfv : (Fin.mk (n2 + v.val - n2) (by omega) : Fin n1) = Fin.mk v.val hv := Fin.ext (by dsimp only; omega)
      rw [hfu, hfv]
    . simp only [hu, hv, show Not (n2 + u.val < n2) by omega, show v.val - n1 < n2 by omega, dite_true, dite_false]
    . simp only [hu, hv, show u.val - n1 < n2 by omega, show Not (n2 + v.val < n2) by omega, dite_true, dite_false]
    . simp only [hu, hv, show u.val - n1 < n2 by omega, show v.val - n1 < n2 by omega, dite_true, dite_false]

/-- Associativity isomorphism `(G1 u G2) u G3 ~= G1 u (G2 u G3)`. -/
def finGraphUnionAssoc {n1 n2 n3 : Nat} (G1 : FinGraph n1) (G2 : FinGraph n2) (G3 : FinGraph n3) :
    FinGraphIso ((G1.union G2).union G3) (G1.union (G2.union G3)) where
  toFun i := Fin.mk i.val (by omega)
  invFun j := Fin.mk j.val (by omega)
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl
  map_adj u v := by
    dsimp only [FinGraph.union]
    by_cases hu1 : u.val < n1 <;> by_cases hv1 : v.val < n1
    . simp only [hu1, hv1, show u.val < n1 + n2 by omega, show v.val < n1 + n2 by omega, dite_true]
    . by_cases hv12 : v.val < n1 + n2 <;>
        simp only [hu1, hv1, show u.val < n1 + n2 by omega, hv12, dite_true, dite_false]
    . by_cases hu12 : u.val < n1 + n2 <;>
        simp only [hu1, hv1, hu12, show v.val < n1 + n2 by omega, dite_true, dite_false]
    . by_cases hu12 : u.val < n1 + n2 <;> by_cases hv12 : v.val < n1 + n2
      . simp only [hu1, hv1, hu12, hv12, show u.val - n1 < n2 by omega,
          show v.val - n1 < n2 by omega, dite_true, dite_false]
      . simp only [hu1, hv1, hu12, hv12, show u.val - n1 < n2 by omega,
          show Not (v.val - n1 < n2) by omega, dite_true, dite_false]
      . simp only [hu1, hv1, hu12, hv12, show Not (u.val - n1 < n2) by omega,
          show v.val - n1 < n2 by omega, dite_true, dite_false]
      . simp only [hu1, hv1, hu12, hv12, show Not (u.val - n1 < n2) by omega,
          show Not (v.val - n1 < n2) by omega, dite_false]
        have hfu : (Fin.mk (u.val - n1 - n2) (by omega) : Fin n3) =
            Fin.mk (u.val - (n1 + n2)) (by omega) := Fin.ext (by dsimp only; omega)
        have hfv : (Fin.mk (v.val - n1 - n2) (by omega) : Fin n3) =
            Fin.mk (v.val - (n1 + n2)) (by omega) := Fin.ext (by dsimp only; omega)
        rw [hfu, hfv]

/-- Congruence of `FinGraph.union` under graph isomorphisms. -/
def finGraphUnionCong {n1 n2 m1 m2 : Nat}
    {G1 : FinGraph n1} {G2 : FinGraph n2} {H1 : FinGraph m1} {H2 : FinGraph m2}
    (iso1 : FinGraphIso G1 H1) (iso2 : FinGraphIso G2 H2) :
    FinGraphIso (G1.union G2) (H1.union H2) where
  toFun i :=
    if h : i.val < n1 then Fin.mk (iso1.toFun (Fin.mk i.val h)).val (by omega)
    else Fin.mk (m1 + (iso2.toFun (Fin.mk (i.val - n1) (by omega))).val) (by omega)
  invFun j :=
    if h : j.val < m1 then Fin.mk (iso1.invFun (Fin.mk j.val h)).val (by omega)
    else Fin.mk (n1 + (iso2.invFun (Fin.mk (j.val - m1) (by omega))).val) (by omega)
  left_inv i := by
    by_cases h : i.val < n1
    . have hlt : (iso1.toFun (Fin.mk i.val h)).val < m1 := (iso1.toFun _).isLt
      simp only [h, hlt, dite_true]
      have hinv := congrArg Fin.val (iso1.left_inv (Fin.mk i.val h))
      exact Fin.ext hinv
    . have hge : Not (m1 + (iso2.toFun (Fin.mk (i.val - n1) (by omega))).val < m1) := by omega
      simp only [h, hge, dite_false]
      apply Fin.ext; dsimp only
      have harg : (Fin.mk (m1 + (iso2.toFun (Fin.mk (i.val - n1) (by omega))).val - m1) (by omega) :
          Fin m2) = iso2.toFun (Fin.mk (i.val - n1) (by omega)) := Fin.ext (by dsimp only; omega)
      have hinv := congrArg Fin.val ((congrArg iso2.invFun harg).trans (iso2.left_inv _))
      dsimp only at hinv; omega
  right_inv j := by
    by_cases h : j.val < m1
    . have hlt : (iso1.invFun (Fin.mk j.val h)).val < n1 := (iso1.invFun _).isLt
      simp only [h, hlt, dite_true]
      have hinv := congrArg Fin.val (iso1.right_inv (Fin.mk j.val h))
      exact Fin.ext hinv
    . have hge : Not (n1 + (iso2.invFun (Fin.mk (j.val - m1) (by omega))).val < n1) := by omega
      simp only [h, hge, dite_false]
      apply Fin.ext; dsimp only
      have harg : (Fin.mk (n1 + (iso2.invFun (Fin.mk (j.val - m1) (by omega))).val - n1) (by omega) :
          Fin n2) = iso2.invFun (Fin.mk (j.val - m1) (by omega)) := Fin.ext (by dsimp only; omega)
      have hinv := congrArg Fin.val ((congrArg iso2.toFun harg).trans (iso2.right_inv _))
      dsimp only at hinv; omega
  map_adj u v := by
    dsimp only [FinGraph.union]
    by_cases hu : u.val < n1 <;> by_cases hv : v.val < n1
    . simp only [hu, hv, (iso1.toFun (Fin.mk u.val hu)).isLt, (iso1.toFun (Fin.mk v.val hv)).isLt, dite_true]
      exact iso1.map_adj (Fin.mk u.val hu) (Fin.mk v.val hv)
    . simp only [hu, hv, (iso1.toFun (Fin.mk u.val hu)).isLt,
        show Not (m1 + (iso2.toFun (Fin.mk (v.val - n1) (by omega))).val < m1) by omega, dite_true, dite_false]
    . simp only [hu, hv, (iso1.toFun (Fin.mk v.val hv)).isLt,
        show Not (m1 + (iso2.toFun (Fin.mk (u.val - n1) (by omega))).val < m1) by omega, dite_true, dite_false]
    . simp only [hu, hv,
        show Not (m1 + (iso2.toFun (Fin.mk (u.val - n1) (by omega))).val < m1) by omega,
        show Not (m1 + (iso2.toFun (Fin.mk (v.val - n1) (by omega))).val < m1) by omega, dite_false]
      have hfu : (Fin.mk (m1 + (iso2.toFun (Fin.mk (u.val - n1) (by omega))).val - m1) (by omega) :
          Fin m2) = iso2.toFun (Fin.mk (u.val - n1) (by omega)) := Fin.ext (by dsimp only; omega)
      have hfv : (Fin.mk (m1 + (iso2.toFun (Fin.mk (v.val - n1) (by omega))).val - m1) (by omega) :
          Fin m2) = iso2.toFun (Fin.mk (v.val - n1) (by omega)) := Fin.ext (by dsimp only; omega)
      rw [hfu, hfv]; exact iso2.map_adj _ _

/-- Congruence of `FinGraph.join` under graph isomorphisms. -/
def finGraphJoinCong {n1 n2 m1 m2 : Nat}
    {G1 : FinGraph n1} {G2 : FinGraph n2} {H1 : FinGraph m1} {H2 : FinGraph m2}
    (iso1 : FinGraphIso G1 H1) (iso2 : FinGraphIso G2 H2) :
    FinGraphIso (G1.join G2) (H1.join H2) := by
  have h1 : G1.join G2 = (G1.compl.union G2.compl).compl := by
    rw [finGraph_union_compl, finGraph_compl_compl, finGraph_compl_compl]
  have h2 : H1.join H2 = (H1.compl.union H2.compl).compl := by
    rw [finGraph_union_compl, finGraph_compl_compl, finGraph_compl_compl]
  rw [h1, h2]
  exact finGraphIsoCompl (finGraphUnionCong (finGraphIsoCompl iso1) (finGraphIsoCompl iso2))

/-- Right identity isomorphism `G u emptyGraph 0 ~= G`. -/
def finGraphUnionEmptyRight {n : Nat} (G : FinGraph n) :
    FinGraphIso (G.union (emptyGraph 0)) G where
  toFun i := Fin.mk i.val (by omega)
  invFun j := Fin.mk j.val (by omega)
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl
  map_adj u v := by
    dsimp only [FinGraph.union]
    have hu : u.val < n := by omega
    have hv : v.val < n := by omega
    simp only [hu, hv, dite_true]

/-- Left identity isomorphism `emptyGraph 0 u G ~= G`. -/
def finGraphUnionEmptyLeft {n : Nat} (G : FinGraph n) :
    FinGraphIso ((emptyGraph 0).union G) G :=
  finGraphIsoTrans (finGraphUnionComm (emptyGraph 0) G) (finGraphUnionEmptyRight G)

/-- `G1` is an induced subgraph of `G1.union G2`. -/
theorem hasInduced_union_left {n1 n2 : Nat} (G1 : FinGraph n1) (G2 : FinGraph n2) :
    HasInducedSubgraph (G1.union G2) G1 := by
  refine Exists.intro (fun i => Fin.mk i.val (by omega)) (And.intro ?_ ?_)
  . intro i j hij; have hv := congrArg Fin.val hij; exact Fin.ext hv
  . intro i j; dsimp only [FinGraph.union]; simp [i.isLt, j.isLt]

/-- `G2` is an induced subgraph of `G1.union G2`. -/
theorem hasInduced_union_right {n1 n2 : Nat} (G1 : FinGraph n1) (G2 : FinGraph n2) :
    HasInducedSubgraph (G1.union G2) G2 :=
  (hasInduced_iso_left (finGraphUnionComm G2 G1)).mp (hasInduced_union_left G2 G1)

/-- `G1` is an induced subgraph of `G1.join G2`. -/
theorem hasInduced_join_left {n1 n2 : Nat} (G1 : FinGraph n1) (G2 : FinGraph n2) :
    HasInducedSubgraph (G1.join G2) G1 := by
  refine Exists.intro (fun i => Fin.mk i.val (by omega)) (And.intro ?_ ?_)
  . intro i j hij; have hv := congrArg Fin.val hij; exact Fin.ext hv
  . intro i j; dsimp only [FinGraph.join]; simp [i.isLt, j.isLt]

/-- Monotonicity of `HasInducedSubgraph` under `FinGraph.union`. -/
theorem hasInduced_union_mono {n1 n2 m1 m2 : Nat}
    {G1 : FinGraph n1} {G2 : FinGraph n2} {H1 : FinGraph m1} {H2 : FinGraph m2}
    (h1 : HasInducedSubgraph G1 H1) (h2 : HasInducedSubgraph G2 H2) :
    HasInducedSubgraph (G1.union G2) (H1.union H2) := by
  let (Exists.intro f1 (And.intro hinj1 hadj1)) := h1
  let (Exists.intro f2 (And.intro hinj2 hadj2)) := h2
  let f : Fin (m1 + m2) -> Fin (n1 + n2) := fun i =>
    if h : i.val < m1 then Fin.mk (f1 (Fin.mk i.val h)).val (by omega)
    else Fin.mk (n1 + (f2 (Fin.mk (i.val - m1) (by omega))).val) (by omega)
  refine Exists.intro f (And.intro ?_ ?_)
  . intro i j hij
    by_cases hi : i.val < m1 <;> by_cases hj : j.val < m1
    . simp only [f, hi, hj, dite_true] at hij
      have hval := congrArg Fin.val hij; dsimp only at hval
      have heq := hinj1 (Fin.mk i.val hi) (Fin.mk j.val hj) (Fin.ext hval)
      have hv := congrArg Fin.val heq; exact Fin.ext hv
    . simp only [f, hi, hj, dite_true, dite_false] at hij
      have hval := congrArg Fin.val hij; dsimp only at hval
      have hlt := (f1 (Fin.mk i.val hi)).isLt; omega
    . simp only [f, hi, hj, dite_true, dite_false] at hij
      have hval := congrArg Fin.val hij; dsimp only at hval
      have hlt := (f1 (Fin.mk j.val hj)).isLt; omega
    . simp only [f, hi, hj, dite_false] at hij
      have hval := congrArg Fin.val hij; dsimp only at hval
      have heq := hinj2 (Fin.mk (i.val - m1) (by omega)) (Fin.mk (j.val - m1) (by omega))
        (Fin.ext (by omega))
      have hval2 := congrArg Fin.val heq; dsimp only at hval2
      exact Fin.ext (by omega)
  . intro i j
    dsimp only [FinGraph.union, f]
    by_cases hi : i.val < m1 <;> by_cases hj : j.val < m1
    . simp only [hi, hj, (f1 (Fin.mk i.val hi)).isLt, (f1 (Fin.mk j.val hj)).isLt, dite_true]; exact hadj1 _ _
    . simp only [hi, hj, (f1 (Fin.mk i.val hi)).isLt,
        show Not (n1 + (f2 (Fin.mk (j.val - m1) (by omega))).val < n1) by omega, dite_true, dite_false]
    . simp only [hi, hj, (f1 (Fin.mk j.val hj)).isLt,
        show Not (n1 + (f2 (Fin.mk (i.val - m1) (by omega))).val < n1) by omega, dite_true, dite_false]
    . simp only [hi, hj,
        show Not (n1 + (f2 (Fin.mk (i.val - m1) (by omega))).val < n1) by omega,
        show Not (n1 + (f2 (Fin.mk (j.val - m1) (by omega))).val < n1) by omega, dite_false]
      have hfi : (Fin.mk (n1 + (f2 (Fin.mk (i.val - m1) (by omega))).val - n1) (by omega) :
          Fin n2) = f2 (Fin.mk (i.val - m1) (by omega)) := Fin.ext (by dsimp only; omega)
      have hfj : (Fin.mk (n1 + (f2 (Fin.mk (j.val - m1) (by omega))).val - n1) (by omega) :
          Fin n2) = f2 (Fin.mk (j.val - m1) (by omega)) := Fin.ext (by dsimp only; omega)
      rw [hfi, hfj]; exact hadj2 _ _

/-- Combine two disjoint, non-adjacent embeddings into an embedding of `H1.union H2`. -/
theorem hasInduced_union_of_disjoint {n m1 m2 : Nat}
    {G : FinGraph n} {H1 : FinGraph m1} {H2 : FinGraph m2}
    (f1 : Fin m1 -> Fin n) (f2 : Fin m2 -> Fin n)
    (hinj1 : forall i j, f1 i = f1 j -> i = j)
    (hinj2 : forall i j, f2 i = f2 j -> i = j)
    (hadj1 : forall i j, H1.adj i j = G.adj (f1 i) (f1 j))
    (hadj2 : forall i j, H2.adj i j = G.adj (f2 i) (f2 j))
    (hdisj : forall i j, Ne (f1 i) (f2 j))
    (hcross : forall i j, G.adj (f1 i) (f2 j) = false) :
    HasInducedSubgraph G (H1.union H2) := by
  let f : Fin (m1 + m2) -> Fin n := fun i =>
    if h : i.val < m1 then f1 (Fin.mk i.val h) else f2 (Fin.mk (i.val - m1) (by omega))
  refine Exists.intro f (And.intro ?_ ?_)
  . intro i j hij
    by_cases hi : i.val < m1 <;> by_cases hj : j.val < m1
    . simp only [f, hi, hj, dite_true] at hij
      have hv := congrArg Fin.val (hinj1 _ _ hij); exact Fin.ext hv
    . simp only [f, hi, hj, dite_true, dite_false] at hij
      exact False.elim (hdisj _ _ hij)
    . simp only [f, hi, hj, dite_true, dite_false] at hij
      exact False.elim (hdisj _ _ hij.symm)
    . simp only [f, hi, hj, dite_false] at hij
      have hv := congrArg Fin.val (hinj2 _ _ hij); dsimp only at hv
      exact Fin.ext (by omega)
  . intro i j
    dsimp only [FinGraph.union, f]
    by_cases hi : i.val < m1 <;> by_cases hj : j.val < m1
    . simp only [hi, hj, dite_true]; exact hadj1 _ _
    . simp only [hi, hj, dite_true, dite_false]; exact (hcross _ _).symm
    . simp only [hi, hj, dite_true, dite_false]; rw [G.symm]; exact (hcross _ _).symm
    . simp only [hi, hj, dite_false]; exact hadj2 _ _

/-- Extend an induced embedding of `H` by a vertex `e` adjacent to every vertex of `f` to get `H v K_1`. -/
theorem hasInduced_join_k1_of_dom {n m : Nat} {G : FinGraph n} {H : FinGraph m}
    (f : Fin m -> Fin n) (e : Fin n)
    (hinj : forall i j, f i = f j -> i = j)
    (hadj : forall i j, H.adj i j = G.adj (f i) (f j))
    (hdom : forall i, G.adj (f i) e = true) :
    HasInducedSubgraph G (H.join (completeGraph 1)) := by
  let f' : Fin (m + 1) -> Fin n := fun i =>
    if h : i.val < m then f (Fin.mk i.val h) else e
  refine Exists.intro f' (And.intro ?_ ?_)
  . intro i j hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    . simp only [f', hi, hj, dite_true] at hij
      have hv := congrArg Fin.val (hinj _ _ hij); exact Fin.ext hv
    . simp only [f', hi, hj, dite_true, dite_false] at hij
      have h1 := hdom (Fin.mk i.val hi); rw [hij, G.loopless] at h1
      exact False.elim (Bool.noConfusion h1)
    . simp only [f', hi, hj, dite_true, dite_false] at hij
      have h1 := hdom (Fin.mk j.val hj); rw [<- hij, G.loopless] at h1
      exact False.elim (Bool.noConfusion h1)
    . exact Fin.ext (by omega)
  . intro i j
    dsimp only [FinGraph.join, f']
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    . simp only [hi, hj, dite_true]; exact hadj _ _
    . simp only [hi, hj, dite_true, dite_false]; exact (hdom _).symm
    . simp only [hi, hj, dite_true, dite_false]; rw [G.symm]; exact (hdom _).symm
    . simp only [hi, hj, dite_false]
      have h1 : (Fin.mk (i.val - m) (by omega) : Fin 1) = Fin.mk (j.val - m) (by omega) :=
        Fin.ext (by dsimp only; omega)
      rw [h1, (completeGraph 1).loopless, G.loopless]

/-- `induceList H vs` is an induced subgraph of `H` whenever `vs` has no duplicates. -/
theorem hasInduced_induceList {n : Nat} (H : FinGraph n) (vs : List (Fin n)) (hnd : vs.Nodup) :
    HasInducedSubgraph H (induceList H vs) :=
  Exists.intro (fun i => vs[i.val])
    (And.intro (fun i j hij => Fin.ext (nodup_getElem_inj hnd i.isLt j.isLt hij)) (fun _ _ => rfl))

/-- Induced-subgraph freeness passes to `induceList H vs` for duplicate-free `vs`. -/
theorem isFree_induceList {n m : Nat} {H : FinGraph n} {F : FinGraph m} {vs : List (Fin n)}
    (hnd : vs.Nodup) (hf : IsFree F H) : IsFree F (induceList H vs) :=
  fun h => hf (hasInducedSubgraph_trans h (hasInduced_induceList H vs hnd))

/-! ## Section 2: Special Graphs and Figure 1.1 Complement Identities -/

/-- Path graph `P_m` on `Fin m` with edges `{i, i + 1}`. -/
def pathGraph (m : Nat) : FinGraph m where
  adj u v := decide (u.val + 1 = v.val \/ v.val + 1 = u.val)
  symm u v := by
    by_cases h : u.val + 1 = v.val \/ v.val + 1 = u.val
    . have h' : v.val + 1 = u.val \/ u.val + 1 = v.val := Or.elim h Or.inr Or.inl
      simp [h, h']
    . have h' : Not (v.val + 1 = u.val \/ u.val + 1 = v.val) :=
        fun hor => h (Or.elim hor Or.inr Or.inl)
      simp [h, h']
  loopless u := by
    have h : Not (u.val + 1 = u.val \/ u.val + 1 = u.val) := by omega
    exact decide_eq_false h

/-- Disjoint union `r H` of `r` copies of `H : FinGraph m` on `Fin (r * m)`. -/
def graphRep (r : Nat) {m : Nat} (H : FinGraph m) : FinGraph (r * m) where
  adj u v :=
    if hm : 0 < m then
      if u.val / m == v.val / m then
        H.adj (Fin.mk (u.val % m) (Nat.mod_lt _ hm)) (Fin.mk (v.val % m) (Nat.mod_lt _ hm))
      else false
    else false
  symm u v := by
    by_cases hm : 0 < m
    . simp only [hm, dite_true]
      by_cases hq : u.val / m = v.val / m
      . simp only [beq_iff_eq.mpr hq, beq_iff_eq.mpr hq.symm, ite_true]
        exact H.symm _ _
      . simp only [beq_false_of_ne hq, beq_false_of_ne (Ne.symm hq), Bool.false_eq_true, ite_false]
    . simp only [hm, dite_false]
  loopless u := by
    by_cases hm : 0 < m
    . simp only [hm, dite_true, beq_self_eq_true, ite_true]
      exact H.loopless _
    . simp only [hm, dite_false]

/-- Complete tripartite graph `K_{p,q,r} = (K_p u K_q u K_r)^c` on `Fin (p + q + r)`. -/
def completeTripartite (p q r : Nat) : FinGraph (p + q + r) :=
  (((completeGraph p).union (completeGraph q)).union (completeGraph r)).compl

/-- The `paw` graph `(K_1 u P_3)^c` on `Fin 4` (Figure 1.1). -/
def pawGraph : FinGraph 4 :=
  ((completeGraph 1).union (pathGraph 3)).compl

/-- The `diamond` graph `(2 K_1 u K_2)^c` on `Fin 4` (Figure 1.1). -/
def diamondGraph : FinGraph 4 :=
  ((emptyGraph 2).union (completeGraph 2)).compl

/-- The graph `W_hat_4 = (K_2 u P_3)^c` on `Fin 5` (Figure 1.1). -/
def wHat4Graph : FinGraph 5 :=
  ((completeGraph 2).union (pathGraph 3)).compl

/-- The graph `ltimes = (diamond u K_1)^c` on `Fin 5` (Figure 1.1). -/
def ltimesGraph : FinGraph 5 :=
  (diamondGraph.union (completeGraph 1)).compl

/-- The graph `dart = (K_1 u paw)^c` on `Fin 5` (Figure 1.1). -/
def dartGraph : FinGraph 5 :=
  ((completeGraph 1).union pawGraph).compl

/-- `P_4` is self-complementary (`P_4^c ~= P_4`). -/
def pathGraph4ComplIso : FinGraphIso (pathGraph 4).compl (pathGraph 4) where
  toFun i := match i.val with
    | 0 => Fin.mk 1 (by omega)
    | 1 => Fin.mk 3 (by omega)
    | 2 => Fin.mk 0 (by omega)
    | _ => Fin.mk 2 (by omega)
  invFun j := match j.val with
    | 0 => Fin.mk 2 (by omega)
    | 1 => Fin.mk 0 (by omega)
    | 2 => Fin.mk 3 (by omega)
    | _ => Fin.mk 1 (by omega)
  left_inv i := by
    match i with
    | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ | Fin.mk 3 _ => rfl
  right_inv j := by
    match j with
    | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ | Fin.mk 3 _ => rfl
  map_adj u v := by
    match u, v with
    | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 0 _, Fin.mk 1 _ | Fin.mk 0 _, Fin.mk 2 _ | Fin.mk 0 _, Fin.mk 3 _
    | Fin.mk 1 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 1 _, Fin.mk 2 _ | Fin.mk 1 _, Fin.mk 3 _
    | Fin.mk 2 _, Fin.mk 0 _ | Fin.mk 2 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ | Fin.mk 2 _, Fin.mk 3 _
    | Fin.mk 3 _, Fin.mk 0 _ | Fin.mk 3 _, Fin.mk 1 _ | Fin.mk 3 _, Fin.mk 2 _ | Fin.mk 3 _, Fin.mk 3 _ => rfl

/-- `completeGraph 1` equals `emptyGraph 1`. -/
theorem completeGraph_one_eq_emptyGraph_one : completeGraph 1 = emptyGraph 1 := by
  apply finGraph_ext; intro u v
  match u, v with
  | Fin.mk 0 _, Fin.mk 0 _ => rfl

/-- `graphRep 1 H ~= H`. -/
def graphRepOneIso {m : Nat} (H : FinGraph m) : FinGraphIso (graphRep 1 H) H where
  toFun i := Fin.mk i.val (by omega)
  invFun j := Fin.mk j.val (by omega)
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl
  map_adj u v := by
    dsimp only [graphRep]
    have hu_lt := u.isLt; simp at hu_lt
    have hv_lt := v.isLt; simp at hv_lt
    have hm : 0 < m := by omega
    simp only [hm, dite_true, Nat.div_eq_of_lt hu_lt, Nat.div_eq_of_lt hv_lt, beq_self_eq_true, ite_true]
    have hmu : (Fin.mk (u.val % m) (Nat.mod_lt _ hm) : Fin m) = Fin.mk u.val hu_lt :=
      Fin.ext (Nat.mod_eq_of_lt hu_lt)
    have hmv : (Fin.mk (v.val % m) (Nat.mod_lt _ hm) : Fin m) = Fin.mk v.val hv_lt :=
      Fin.ext (Nat.mod_eq_of_lt hv_lt)
    rw [hmu, hmv]

/-- `graphRep r (completeGraph 1) ~= emptyGraph r`. -/
def graphRepOneVertIso (r : Nat) : FinGraphIso (graphRep r (completeGraph 1)) (emptyGraph r) where
  toFun i := Fin.mk i.val (by omega)
  invFun j := Fin.mk j.val (by omega)
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl
  map_adj u v := by
    dsimp only [emptyGraph, graphRep, completeGraph]
    by_cases h : u.val / 1 == v.val / 1
    . simp only [Nat.zero_lt_one, dite_true, h, ite_true]
      have h1 : (Fin.mk (u.val % 1) (Nat.mod_lt _ Nat.zero_lt_one) : Fin 1) =
          Fin.mk (v.val % 1) (Nat.mod_lt _ Nat.zero_lt_one) := Fin.ext (by dsimp only; omega)
      rw [h1]; simp
    . simp only [Nat.zero_lt_one, dite_true, h, Bool.false_eq_true, ite_false]

/-- `graphRep (r1 + r2) H ~= (graphRep r1 H).union (graphRep r2 H)`. -/
def graphRepAddIso (r1 r2 : Nat) {m : Nat} (H : FinGraph m) :
    FinGraphIso (graphRep (r1 + r2) H) ((graphRep r1 H).union (graphRep r2 H)) where
  toFun i := Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (Nat.add_mul r1 r2 m))
  invFun j := Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt (Nat.add_mul r1 r2 m).symm)
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl
  map_adj u v := by
    by_cases hm : 0 < m
    . dsimp only [FinGraph.union, graphRep]
      simp only [hm, dite_true]
      by_cases hu : u.val < r1 * m <;> by_cases hv : v.val < r1 * m
      . simp only [hu, hv, dite_true]
      . simp only [hu, hv, dite_true, dite_false]
        have h1 : u.val / m < r1 := (Nat.div_lt_iff_lt_mul hm).mpr hu
        have h2 : r1 <= v.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
        have hq : Ne (u.val / m) (v.val / m) := by omega
        simp [beq_false_of_ne hq]
      . simp only [hu, hv, dite_true, dite_false]
        have h1 : r1 <= u.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
        have h2 : v.val / m < r1 := (Nat.div_lt_iff_lt_mul hm).mpr hv
        have hq : Ne (u.val / m) (v.val / m) := by omega
        simp [beq_false_of_ne hq]
      . simp only [hu, hv]
        have hdu : (u.val - r1 * m) / m = u.val / m - r1 := by
          have h1 : (u.val - r1 * m) + r1 * m = u.val := by omega
          have h2 := Nat.add_mul_div_right (u.val - r1 * m) r1 hm
          rw [h1] at h2; rw [h2, Nat.add_sub_cancel]
        have hdv : (v.val - r1 * m) / m = v.val / m - r1 := by
          have h1 : (v.val - r1 * m) + r1 * m = v.val := by omega
          have h2 := Nat.add_mul_div_right (v.val - r1 * m) r1 hm
          rw [h1] at h2; rw [h2, Nat.add_sub_cancel]
        have hmu : (u.val - r1 * m) % m = u.val % m := by
          have h1 : (u.val - r1 * m) + r1 * m = u.val := by omega
          have h2 := Nat.add_mul_mod_self_right (u.val - r1 * m) r1 m
          rw [h1] at h2; exact h2.symm
        have hmv : (v.val - r1 * m) % m = v.val % m := by
          have h1 : (v.val - r1 * m) + r1 * m = v.val := by omega
          have h2 := Nat.add_mul_mod_self_right (v.val - r1 * m) r1 m
          rw [h1] at h2; exact h2.symm
        have hru : r1 <= u.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
        have hrv : r1 <= v.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
        simp only [dite_false]
        by_cases hq : u.val / m = v.val / m
        . have hq' : (u.val - r1 * m) / m = (v.val - r1 * m) / m := by omega
          simp only [beq_iff_eq.mpr hq, beq_iff_eq.mpr hq', ite_true]
          have hfu : (Fin.mk ((u.val - r1 * m) % m) (Nat.mod_lt _ hm) : Fin m) =
              Fin.mk (u.val % m) (Nat.mod_lt _ hm) := Fin.ext hmu
          have hfv : (Fin.mk ((v.val - r1 * m) % m) (Nat.mod_lt _ hm) : Fin m) =
              Fin.mk (v.val % m) (Nat.mod_lt _ hm) := Fin.ext hmv
          rw [hfu, hfv]
        . have hq' : Ne ((u.val - r1 * m) / m) ((v.val - r1 * m) / m) := by omega
          simp only [beq_false_of_ne hq, beq_false_of_ne hq', Bool.false_eq_true, ite_false]
    . have hm0 : m = 0 := by omega
      subst hm0
      have hlt := u.isLt; simp at hlt

/-- Complement of `K_{p,p,p}` is isomorphic to `graphRep 3 (completeGraph p)`. -/
def completeTripartiteDiagComplIso (p : Nat) :
    FinGraphIso (completeTripartite p p p).compl (graphRep 3 (completeGraph p)) := by
  have h1 : (completeTripartite p p p).compl =
      ((completeGraph p).union (completeGraph p)).union (completeGraph p) := by
    dsimp only [completeTripartite]; exact finGraph_compl_compl _
  rw [h1]
  have i2 : FinGraphIso ((completeGraph p).union (completeGraph p)) (graphRep 2 (completeGraph p)) :=
    finGraphIsoTrans
      (finGraphUnionCong (finGraphIsoSymm (graphRepOneIso (completeGraph p)))
        (finGraphIsoSymm (graphRepOneIso (completeGraph p))))
      (finGraphIsoSymm (graphRepAddIso 1 1 (completeGraph p)))
  exact finGraphIsoTrans
    (finGraphUnionCong i2 (finGraphIsoSymm (graphRepOneIso (completeGraph p))))
    (finGraphIsoSymm (graphRepAddIso 2 1 (completeGraph p)))

/-- `(P_3)^c ~= K_2 u K_1`. -/
def pathGraph3ComplIso : FinGraphIso (pathGraph 3).compl ((completeGraph 2).union (completeGraph 1)) where
  toFun i := match i.val with
    | 0 => Fin.mk 0 (by omega)
    | 1 => Fin.mk 2 (by omega)
    | _ => Fin.mk 1 (by omega)
  invFun j := match j.val with
    | 0 => Fin.mk 0 (by omega)
    | 1 => Fin.mk 2 (by omega)
    | _ => Fin.mk 1 (by omega)
  left_inv i := by match i with | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ => rfl
  right_inv j := by match j with | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ => rfl
  map_adj u v := by
    match u, v with
    | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 0 _, Fin.mk 1 _ | Fin.mk 0 _, Fin.mk 2 _
    | Fin.mk 1 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 1 _, Fin.mk 2 _
    | Fin.mk 2 _, Fin.mk 0 _ | Fin.mk 2 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => rfl

/-- `(P_3 v P_3)^c ~= 2 K_2 u 2 K_1`. -/
def path3JoinPath3ComplIso :
    FinGraphIso ((pathGraph 3).join (pathGraph 3)).compl
      ((graphRep 2 (completeGraph 2)).union (emptyGraph 2)) := by
  have h1 : ((pathGraph 3).join (pathGraph 3)).compl = (pathGraph 3).compl.union (pathGraph 3).compl :=
    finGraph_join_compl (pathGraph 3) (pathGraph 3)
  rw [h1]
  let i1 := finGraphUnionCong pathGraph3ComplIso pathGraph3ComplIso
  let k2 := completeGraph 2
  let k1 := completeGraph 1
  let i2 : FinGraphIso ((k2.union k1).union (k2.union k1)) ((k2.union k2).union (k1.union k1)) :=
    finGraphIsoTrans (finGraphUnionAssoc k2 k1 (k2.union k1))
      (finGraphIsoTrans
        (finGraphUnionCong (finGraphIsoRefl k2)
          (finGraphIsoTrans (finGraphIsoSymm (finGraphUnionAssoc k1 k2 k1))
            (finGraphIsoTrans (finGraphUnionCong (finGraphUnionComm k1 k2) (finGraphIsoRefl k1))
              (finGraphUnionAssoc k2 k1 k1))))
        (finGraphIsoSymm (finGraphUnionAssoc k2 k2 (k1.union k1))))
  let i3 : FinGraphIso (k2.union k2) (graphRep 2 k2) :=
    finGraphIsoTrans
      (finGraphUnionCong (finGraphIsoSymm (graphRepOneIso k2)) (finGraphIsoSymm (graphRepOneIso k2)))
      (finGraphIsoSymm (graphRepAddIso 1 1 k2))
  let i4 : FinGraphIso (k1.union k1) (emptyGraph 2) :=
    finGraphIsoTrans
      (finGraphUnionCong (finGraphIsoSymm (graphRepOneIso k1)) (finGraphIsoSymm (graphRepOneIso k1)))
      (finGraphIsoTrans (finGraphIsoSymm (graphRepAddIso 1 1 k1)) (graphRepOneVertIso 2))
  exact finGraphIsoTrans i1 (finGraphIsoTrans i2 (finGraphUnionCong i3 i4))

/-- `pawGraph.compl = K_1 u P_3`. -/
theorem pawGraph_compl : pawGraph.compl = (completeGraph 1).union (pathGraph 3) :=
  finGraph_compl_compl _

/-- `diamondGraph.compl = 2 K_1 u K_2`. -/
theorem diamondGraph_compl : diamondGraph.compl = (emptyGraph 2).union (completeGraph 2) :=
  finGraph_compl_compl _

/-- `wHat4Graph.compl = K_2 u P_3`. -/
theorem wHat4Graph_compl : wHat4Graph.compl = (completeGraph 2).union (pathGraph 3) :=
  finGraph_compl_compl _

/-- `ltimesGraph.compl = diamond u K_1`. -/
theorem ltimesGraph_compl : ltimesGraph.compl = diamondGraph.union (completeGraph 1) :=
  finGraph_compl_compl _

/-- `dartGraph.compl = K_1 u paw`. -/
theorem dartGraph_compl : dartGraph.compl = (completeGraph 1).union pawGraph :=
  finGraph_compl_compl _

/-- `dart ~= (P_3 u K_1) v K_1`. -/
def dartIsoP3K1JoinK1 :
    FinGraphIso dartGraph (((pathGraph 3).union (completeGraph 1)).join (completeGraph 1)) := by
  have h1 : dartGraph = (completeGraph 1).compl.join pawGraph.compl := finGraph_union_compl _ _
  have hk1 : (completeGraph 1).compl = completeGraph 1 := by
    apply finGraph_ext; intro u v; match u, v with | Fin.mk 0 _, Fin.mk 0 _ => rfl
  rw [h1, hk1, pawGraph_compl]
  let jComm : FinGraphIso ((completeGraph 1).join ((completeGraph 1).union (pathGraph 3)))
      (((completeGraph 1).union (pathGraph 3)).join (completeGraph 1)) := by
    have ha : (completeGraph 1).join ((completeGraph 1).union (pathGraph 3)) =
        ((completeGraph 1).compl.union ((completeGraph 1).union (pathGraph 3)).compl).compl := by
      rw [finGraph_union_compl, finGraph_compl_compl, finGraph_compl_compl]
    have hb : ((completeGraph 1).union (pathGraph 3)).join (completeGraph 1) =
        (((completeGraph 1).union (pathGraph 3)).compl.union (completeGraph 1).compl).compl := by
      rw [finGraph_union_compl, finGraph_compl_compl, finGraph_compl_compl]
    rw [ha, hb]
    exact finGraphIsoCompl (finGraphUnionComm _ _)
  exact finGraphIsoTrans jComm
    (finGraphJoinCong (finGraphUnionComm (completeGraph 1) (pathGraph 3)) (finGraphIsoRefl _))

/-- `ltimes ~= (K_2 u 2 K_1) v K_1`. -/
def ltimesIsoK22K1JoinK1 :
    FinGraphIso ltimesGraph (((completeGraph 2).union (emptyGraph 2)).join (completeGraph 1)) := by
  have h1 : ltimesGraph = diamondGraph.compl.join (completeGraph 1).compl := finGraph_union_compl _ _
  have hk1 : (completeGraph 1).compl = completeGraph 1 := by
    apply finGraph_ext; intro u v; match u, v with | Fin.mk 0 _, Fin.mk 0 _ => rfl
  rw [h1, hk1, diamondGraph_compl]
  exact finGraphJoinCong (finGraphUnionComm (emptyGraph 2) (completeGraph 2)) (finGraphIsoRefl _)

private theorem fin4_embed {n : Nat} {G : FinGraph n} {H : FinGraph 4} {v0 v1 v2 v3 : Fin n}
    (h01 : Ne v0 v1) (h02 : Ne v0 v2) (h03 : Ne v0 v3)
    (h12 : Ne v1 v2) (h13 : Ne v1 v3) (h23 : Ne v2 v3)
    (e01 : H.adj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) = G.adj v0 v1)
    (e02 : H.adj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega)) = G.adj v0 v2)
    (e03 : H.adj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega)) = G.adj v0 v3)
    (e12 : H.adj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) = G.adj v1 v2)
    (e13 : H.adj (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega)) = G.adj v1 v3)
    (e23 : H.adj (Fin.mk 2 (by omega)) (Fin.mk 3 (by omega)) = G.adj v2 v3) :
    HasInducedSubgraph G H := by
  let f : Fin 4 -> Fin n := fun i => match i.val with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
  refine Exists.intro f (And.intro ?_ ?_)
  . intro i j hij
    match i, j with
    | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _
    | Fin.mk 2 _, Fin.mk 2 _ | Fin.mk 3 _, Fin.mk 3 _ => rfl
    | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (h01 hij)
    | Fin.mk 0 _, Fin.mk 2 _ => exact False.elim (h02 hij)
    | Fin.mk 0 _, Fin.mk 3 _ => exact False.elim (h03 hij)
    | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (h01 hij.symm)
    | Fin.mk 1 _, Fin.mk 2 _ => exact False.elim (h12 hij)
    | Fin.mk 1 _, Fin.mk 3 _ => exact False.elim (h13 hij)
    | Fin.mk 2 _, Fin.mk 0 _ => exact False.elim (h02 hij.symm)
    | Fin.mk 2 _, Fin.mk 1 _ => exact False.elim (h12 hij.symm)
    | Fin.mk 2 _, Fin.mk 3 _ => exact False.elim (h23 hij)
    | Fin.mk 3 _, Fin.mk 0 _ => exact False.elim (h03 hij.symm)
    | Fin.mk 3 _, Fin.mk 1 _ => exact False.elim (h13 hij.symm)
    | Fin.mk 3 _, Fin.mk 2 _ => exact False.elim (h23 hij.symm)
  . intro i j
    match i, j with
    | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _
    | Fin.mk 2 _, Fin.mk 2 _ | Fin.mk 3 _, Fin.mk 3 _ => rw [H.loopless, G.loopless]
    | Fin.mk 0 _, Fin.mk 1 _ => exact e01
    | Fin.mk 1 _, Fin.mk 0 _ => rw [H.symm, G.symm]; exact e01
    | Fin.mk 0 _, Fin.mk 2 _ => exact e02
    | Fin.mk 2 _, Fin.mk 0 _ => rw [H.symm, G.symm]; exact e02
    | Fin.mk 0 _, Fin.mk 3 _ => exact e03
    | Fin.mk 3 _, Fin.mk 0 _ => rw [H.symm, G.symm]; exact e03
    | Fin.mk 1 _, Fin.mk 2 _ => exact e12
    | Fin.mk 2 _, Fin.mk 1 _ => rw [H.symm, G.symm]; exact e12
    | Fin.mk 1 _, Fin.mk 3 _ => exact e13
    | Fin.mk 3 _, Fin.mk 1 _ => rw [H.symm, G.symm]; exact e13
    | Fin.mk 2 _, Fin.mk 3 _ => exact e23
    | Fin.mk 3 _, Fin.mk 2 _ => rw [H.symm, G.symm]; exact e23

/-- `Hughes06.IsP4Free G.toCGraph` is equivalent to `IsFree (pathGraph 4) G`. -/
theorem isP4Free_iff_isFree_pathGraph4 {n : Nat} (G : FinGraph n) :
    IsP4Free G.toCGraph <-> IsFree (pathGraph 4) G := by
  refine Iff.intro (fun hp4 hind => ?_) (fun hfree v w x y hp => ?_)
  . let (Exists.intro f (And.intro hinj hadj)) := hind
    have hne : forall a b : Fin 4, Ne a b -> Ne (f a) (f b) := fun a b hab heq => hab (hinj a b heq)
    apply hp4 (f (Fin.mk 0 (by omega))) (f (Fin.mk 1 (by omega)))
      (f (Fin.mk 2 (by omega))) (f (Fin.mk 3 (by omega)))
    exact And.intro (List.mem_finRange _) (And.intro (List.mem_finRange _)
      (And.intro (List.mem_finRange _) (And.intro (List.mem_finRange _)
      (And.intro (hne _ _ (by decide)) (And.intro (hne _ _ (by decide))
      (And.intro (hne _ _ (by decide)) (And.intro (hne _ _ (by decide))
      (And.intro (hne _ _ (by decide)) (And.intro (hne _ _ (by decide))
      (And.intro (hadj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))).symm
      (And.intro (hadj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega))).symm
      (And.intro (hadj (Fin.mk 2 (by omega)) (Fin.mk 3 (by omega))).symm
      (And.intro (hadj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))).symm
      (And.intro (hadj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega))).symm
        (hadj (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega))).symm))))))))))))))
  . let (And.intro _ (And.intro _ (And.intro _ (And.intro _
      (And.intro hvw (And.intro hvx (And.intro hvy (And.intro hwx (And.intro hwy (And.intro hxy
      (And.intro e1 (And.intro e2 (And.intro e3 (And.intro n1 (And.intro n2 n3))))))))))))))) := hp
    exact hfree (fin4_embed hvw hvx hvy hwx hwy hxy e1.symm n1.symm n2.symm e2.symm n3.symm e3.symm)

/-- Direct witness constructor for an induced `pawGraph` (triangle `{a, b, c}` + leaf `d` adj `a`). -/
theorem hasInduced_paw_of_verts {n : Nat} {G : FinGraph n} {a b c d : Fin n}
    (hab : Ne a b) (hac : Ne a c) (had : Ne a d) (hbc : Ne b c) (hbd : Ne b d) (hcd : Ne c d)
    (eab : G.adj a b = true) (eac : G.adj a c = true) (ead : G.adj a d = true)
    (ebc : G.adj b c = true) (nbd : G.adj b d = false) (ncd : G.adj c d = false) :
    HasInducedSubgraph G pawGraph :=
  fin4_embed hab had hac hbd hbc hcd.symm eab.symm ead.symm eac.symm nbd.symm ebc.symm
    (by rw [G.symm]; exact ncd.symm)

/-- Direct witness constructor for an induced `diamondGraph` (`K_4` minus edge `{c, d}`). -/
theorem hasInduced_diamond_of_verts {n : Nat} {G : FinGraph n} {a b c d : Fin n}
    (hab : Ne a b) (hac : Ne a c) (had : Ne a d) (hbc : Ne b c) (hbd : Ne b d) (hcd : Ne c d)
    (eab : G.adj a b = true) (eac : G.adj a c = true) (ead : G.adj a d = true)
    (ebc : G.adj b c = true) (ebd : G.adj b d = true) (ncd : G.adj c d = false) :
    HasInducedSubgraph G diamondGraph :=
  fin4_embed hab hac had hbc hbd hcd eab.symm eac.symm ead.symm ebc.symm ebd.symm ncd.symm

/-- `diamond` is an induced subgraph of `W_hat_4`. -/
theorem hasInduced_wHat4_diamond : HasInducedSubgraph wHat4Graph diamondGraph := by
  rw [<- hasInduced_compl_iff, wHat4Graph_compl, diamondGraph_compl]
  exact fin4_embed (v0 := Fin.mk 2 (by omega)) (v1 := Fin.mk 4 (by omega))
    (v2 := Fin.mk 0 (by omega)) (v3 := Fin.mk 1 (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl

/-- `diamond` is an induced subgraph of `K_{2,2,2}`. -/
theorem hasInduced_k222_diamond : HasInducedSubgraph (completeTripartite 2 2 2) diamondGraph := by
  rw [<- hasInduced_compl_iff, diamondGraph_compl]
  rw [hasInduced_iso_left (completeTripartiteDiagComplIso 2)]
  exact fin4_embed (v0 := Fin.mk 2 (by omega)) (v1 := Fin.mk 4 (by omega))
    (v2 := Fin.mk 0 (by omega)) (v3 := Fin.mk 1 (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `P_3 u K_1` is an induced subgraph of `P_3 u K_2`. -/
theorem hasInduced_p3k2_p3k1 :
    HasInducedSubgraph ((pathGraph 3).union (completeGraph 2))
      ((pathGraph 3).union (completeGraph 1)) := by
  apply hasInduced_union_mono (hasInduced_refl (pathGraph 3))
  refine Exists.intro (fun _ => Fin.mk 0 (by omega)) (And.intro ?_ ?_)
  . intro i j _; match i, j with | Fin.mk 0 _, Fin.mk 0 _ => rfl
  . intro i j; match i, j with | Fin.mk 0 _, Fin.mk 0 _ => rfl

/-- `K_2 u 2 K_1` is an induced subgraph of `3 K_2`. -/
theorem hasInduced_3k2_k22k1 :
    HasInducedSubgraph (graphRep 3 (completeGraph 2))
      ((completeGraph 2).union (emptyGraph 2)) := by
  have h := hasInduced_k222_diamond
  rw [<- hasInduced_compl_iff, diamondGraph_compl] at h
  rw [hasInduced_iso_left (completeTripartiteDiagComplIso 2)] at h
  exact (hasInduced_iso_right (finGraphUnionComm (emptyGraph 2) (completeGraph 2))).mp h

/-! ## Section 3: Slot Exclusivity, Proposition 7, and Component Partition -/

/-- Extracts the non-dominating component slot of a `DecompRole`. -/
def roleSlot {t k : Nat} : DecompRole t k -> Option (Sum (Fin t) (Fin k))
  | .dom => none
  | .clique i => some (Sum.inl i)
  | .bipL j => some (Sum.inr j)
  | .bipR j => some (Sum.inr j)

/-- Two adjacent vertices in a union decomposition must occupy the same slot. -/
theorem roleSlot_eq_of_adj {n t k : Nat} {H : FinGraph n} {lbl : Fin n -> DecompRole t k}
    (hnodom : forall u, Ne (lbl u) DecompRole.dom)
    (hlbl : forall u v, Ne u v -> H.adj u v = decompAdj (lbl u) (lbl v))
    {u v : Fin n} (hadj : H.adj u v = true) :
    roleSlot (lbl u) = roleSlot (lbl v) := by
  have huv : Ne u v := fun h => by subst h; rw [H.loopless] at hadj; exact Bool.noConfusion hadj
  rw [hlbl u v huv] at hadj
  cases hu : lbl u with
  | dom => exact False.elim (hnodom u hu)
  | clique i1 =>
    cases hv : lbl v with
    | dom => exact False.elim (hnodom v hv)
    | clique i2 =>
      rw [hu, hv] at hadj; dsimp only [decompAdj] at hadj
      rw [beq_iff_eq.mp hadj]
    | bipL _ | bipR _ => rw [hu, hv] at hadj; exact False.elim (Bool.noConfusion hadj)
  | bipL j1 =>
    cases hv : lbl v with
    | dom => exact False.elim (hnodom v hv)
    | bipR j2 =>
      rw [hu, hv] at hadj; dsimp only [decompAdj] at hadj
      dsimp only [roleSlot]; rw [beq_iff_eq.mp hadj]
    | clique _ | bipL _ => rw [hu, hv] at hadj; exact False.elim (Bool.noConfusion hadj)
  | bipR j1 =>
    cases hv : lbl v with
    | dom => exact False.elim (hnodom v hv)
    | bipL j2 =>
      rw [hu, hv] at hadj; dsimp only [decompAdj] at hadj
      dsimp only [roleSlot]; rw [beq_iff_eq.mp hadj]
    | clique _ | bipR _ => rw [hu, hv] at hadj; exact False.elim (Bool.noConfusion hadj)

/-- A vertex non-adjacent to both endpoints of an edge cannot share that edge's slot. -/
theorem roleSlot_ne_of_nonadj_edge {n t k : Nat} {H : FinGraph n} {lbl : Fin n -> DecompRole t k}
    (hnodom : forall u, Ne (lbl u) DecompRole.dom)
    (hlbl : forall u v, Ne u v -> H.adj u v = decompAdj (lbl u) (lbl v))
    {u v w : Fin n} (hadj : H.adj u v = true)
    (hwu : Ne w u) (hwv : Ne w v)
    (nwu : H.adj w u = false) (nwv : H.adj w v = false) :
    Ne (roleSlot (lbl w)) (roleSlot (lbl u)) := by
  have huv : Ne u v := fun h => by subst h; rw [H.loopless] at hadj; exact Bool.noConfusion hadj
  rw [hlbl u v huv] at hadj; rw [hlbl w u hwu] at nwu; rw [hlbl w v hwv] at nwv
  intro hslot
  cases hu : lbl u with
  | dom => exact False.elim (hnodom u hu)
  | clique i1 =>
    cases hw : lbl w with
    | dom => exact False.elim (hnodom w hw)
    | clique i2 =>
      rw [hu, hw] at hslot nwu; dsimp only [roleSlot] at hslot
      have hi : i2 = i1 := by injection hslot with h; injection h
      rw [hi] at nwu; simp [decompAdj] at nwu
    | bipL _ | bipR _ => rw [hu, hw] at hslot; simp [roleSlot] at hslot
  | bipL j1 =>
    cases hv : lbl v with
    | dom => exact False.elim (hnodom v hv)
    | bipR j2 =>
      rw [hu, hv] at hadj; have hj : j1 = j2 := beq_iff_eq.mp hadj
      cases hw : lbl w with
      | dom => exact False.elim (hnodom w hw)
      | clique _ => rw [hu, hw] at hslot; simp [roleSlot] at hslot
      | bipL j3 =>
        rw [hu, hw] at hslot; rw [hw, hv] at nwv
        have hjeq : j3 = j1 := by injection hslot with h; injection h
        rw [hjeq, hj] at nwv; simp [decompAdj] at nwv
      | bipR j3 =>
        rw [hu, hw] at hslot; rw [hw, hu] at nwu
        have hjeq : j3 = j1 := by injection hslot with h; injection h
        rw [hjeq] at nwu; simp [decompAdj] at nwu
    | clique _ | bipL _ => rw [hu, hv] at hadj; exact False.elim (Bool.noConfusion hadj)
  | bipR j1 =>
    cases hv : lbl v with
    | dom => exact False.elim (hnodom v hv)
    | bipL j2 =>
      rw [hu, hv] at hadj; have hj : j1 = j2 := beq_iff_eq.mp hadj
      cases hw : lbl w with
      | dom => exact False.elim (hnodom w hw)
      | clique _ => rw [hu, hw] at hslot; simp [roleSlot] at hslot
      | bipL j3 =>
        rw [hu, hw] at hslot; rw [hw, hu] at nwu
        have hjeq : j3 = j1 := by injection hslot with h; injection h
        rw [hjeq] at nwu; simp [decompAdj] at nwu
      | bipR j3 =>
        rw [hu, hw] at hslot; rw [hw, hv] at nwv
        have hjeq : j3 = j1 := by injection hslot with h; injection h
        rw [hjeq, hj] at nwv; simp [decompAdj] at nwv
    | clique _ | bipR _ => rw [hu, hv] at hadj; exact False.elim (Bool.noConfusion hadj)

/-- Every triangle in a union decomposition occupies a clique slot. -/
theorem roleSlot_clique_of_triangle {n t k : Nat} {H : FinGraph n} {lbl : Fin n -> DecompRole t k}
    (hnodom : forall u, Ne (lbl u) DecompRole.dom)
    (hlbl : forall u v, Ne u v -> H.adj u v = decompAdj (lbl u) (lbl v))
    {a b c : Fin n} (eab : H.adj a b = true) (eac : H.adj a c = true) (ebc : H.adj b c = true) :
    exists i : Fin t, lbl a = DecompRole.clique i /\
      lbl b = DecompRole.clique i /\ lbl c = DecompRole.clique i := by
  have hab : Ne a b := fun h => by subst h; rw [H.loopless] at eab; exact Bool.noConfusion eab
  have hac : Ne a c := fun h => by subst h; rw [H.loopless] at eac; exact Bool.noConfusion eac
  have hbc : Ne b c := fun h => by subst h; rw [H.loopless] at ebc; exact Bool.noConfusion ebc
  rw [hlbl a b hab] at eab; rw [hlbl a c hac] at eac; rw [hlbl b c hbc] at ebc
  cases ha : lbl a with
  | dom => exact False.elim (hnodom a ha)
  | clique i1 =>
    cases hb : lbl b with
    | dom => exact False.elim (hnodom b hb)
    | clique i2 =>
      cases hc : lbl c with
      | dom => exact False.elim (hnodom c hc)
      | clique i3 =>
        rw [ha, hb] at eab; rw [ha, hc] at eac
        have h12 : i1 = i2 := beq_iff_eq.mp eab
        have h13 : i1 = i3 := beq_iff_eq.mp eac
        exact Exists.intro i1 (And.intro rfl (And.intro (by rw [<- h12]) (by rw [<- h13])))
      | bipL _ | bipR _ => rw [ha, hc] at eac; exact False.elim (Bool.noConfusion eac)
    | bipL _ | bipR _ => rw [ha, hb] at eab; exact False.elim (Bool.noConfusion eab)
  | bipL _ =>
    cases hb : lbl b with
    | dom => exact False.elim (hnodom b hb)
    | bipR _ =>
      cases hc : lbl c with
      | dom => exact False.elim (hnodom c hc)
      | bipR _ => rw [hb, hc] at ebc; exact False.elim (Bool.noConfusion ebc)
      | clique _ | bipL _ => rw [ha, hc] at eac; exact False.elim (Bool.noConfusion eac)
    | clique _ | bipL _ => rw [ha, hb] at eab; exact False.elim (Bool.noConfusion eab)
  | bipR _ =>
    cases hb : lbl b with
    | dom => exact False.elim (hnodom b hb)
    | bipL _ =>
      cases hc : lbl c with
      | dom => exact False.elim (hnodom c hc)
      | bipL _ => rw [hb, hc] at ebc; exact False.elim (Bool.noConfusion ebc)
      | clique _ | bipR _ => rw [ha, hc] at eac; exact False.elim (Bool.noConfusion eac)
    | clique _ | bipR _ => rw [ha, hb] at eab; exact False.elim (Bool.noConfusion eab)

/-- Every induced `P_3` (`a - b - c`, non-edge `a, c`) in a union decomposition occupies a bipartite slot. -/
theorem roleSlot_bip_of_p3 {n t k : Nat} {H : FinGraph n} {lbl : Fin n -> DecompRole t k}
    (hnodom : forall u, Ne (lbl u) DecompRole.dom)
    (hlbl : forall u v, Ne u v -> H.adj u v = decompAdj (lbl u) (lbl v))
    {a b c : Fin n} (hac : Ne a c)
    (eab : H.adj a b = true) (ebc : H.adj b c = true) (nac : H.adj a c = false) :
    exists j : Fin k,
      roleSlot (lbl a) = some (Sum.inr j) /\
      roleSlot (lbl b) = some (Sum.inr j) /\
      roleSlot (lbl c) = some (Sum.inr j) := by
  have hab : Ne a b := fun h => by subst h; rw [H.loopless] at eab; exact Bool.noConfusion eab
  have hbc : Ne b c := fun h => by subst h; rw [H.loopless] at ebc; exact Bool.noConfusion ebc
  rw [hlbl a b hab] at eab; rw [hlbl b c hbc] at ebc; rw [hlbl a c hac] at nac
  cases ha : lbl a with
  | dom => exact False.elim (hnodom a ha)
  | clique i1 =>
    cases hb : lbl b with
    | dom => exact False.elim (hnodom b hb)
    | clique i2 =>
      cases hc : lbl c with
      | dom => exact False.elim (hnodom c hc)
      | clique i3 =>
        rw [ha, hb] at eab; rw [hb, hc] at ebc; rw [ha, hc] at nac
        have h12 : i1 = i2 := beq_iff_eq.mp eab
        have h23 : i2 = i3 := beq_iff_eq.mp ebc
        rw [h12, h23] at nac; simp [decompAdj] at nac
      | bipL _ | bipR _ => rw [hb, hc] at ebc; exact False.elim (Bool.noConfusion ebc)
    | bipL _ | bipR _ => rw [ha, hb] at eab; exact False.elim (Bool.noConfusion eab)
  | bipL j1 =>
    cases hb : lbl b with
    | dom => exact False.elim (hnodom b hb)
    | bipR j2 =>
      cases hc : lbl c with
      | dom => exact False.elim (hnodom c hc)
      | bipL j3 =>
        rw [ha, hb] at eab; rw [hb, hc] at ebc
        have h12 : j1 = j2 := beq_iff_eq.mp eab
        have h23 : j2 = j3 := beq_iff_eq.mp ebc
        exact Exists.intro j1 (And.intro rfl
          (And.intro (by dsimp only [roleSlot]; rw [<- h12])
            (by dsimp only [roleSlot]; rw [<- h23, <- h12])))
      | clique _ | bipR _ => rw [hb, hc] at ebc; exact False.elim (Bool.noConfusion ebc)
    | clique _ | bipL _ => rw [ha, hb] at eab; exact False.elim (Bool.noConfusion eab)
  | bipR j1 =>
    cases hb : lbl b with
    | dom => exact False.elim (hnodom b hb)
    | bipL j2 =>
      cases hc : lbl c with
      | dom => exact False.elim (hnodom c hc)
      | bipR j3 =>
        rw [ha, hb] at eab; rw [hb, hc] at ebc
        have h12 : j1 = j2 := beq_iff_eq.mp eab
        have h23 : j2 = j3 := beq_iff_eq.mp ebc
        exact Exists.intro j1 (And.intro rfl
          (And.intro (by dsimp only [roleSlot]; rw [<- h12])
            (by dsimp only [roleSlot]; rw [<- h23, <- h12])))
      | clique _ | bipL _ => rw [hb, hc] at ebc; exact False.elim (Bool.noConfusion ebc)
    | clique _ | bipR _ => rw [ha, hb] at eab; exact False.elim (Bool.noConfusion eab)

/-- Forward direction of Proposition 7: any union of cliques and complete bipartite graphs
is `(P_4, paw, diamond)`-free. -/
theorem prop7_fwd {n t k : Nat} {H : FinGraph n} (h : HasUnionDecomp H t k) :
    IsFree (pathGraph 4) H /\ IsFree pawGraph H /\ IsFree diamondGraph H := by
  let (Exists.intro lbl (And.intro hnodom hlbl)) := h
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hp4
    let (Exists.intro f (And.intro hinj hadj)) := hp4
    let v0 := f (Fin.mk 0 (by omega)); let v1 := f (Fin.mk 1 (by omega))
    let v2 := f (Fin.mk 2 (by omega)); let v3 := f (Fin.mk 3 (by omega))
    have e01 : H.adj v0 v1 = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))).symm
    have e12 : H.adj v1 v2 = true := (hadj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega))).symm
    have e23 : H.adj v2 v3 = true := (hadj (Fin.mk 2 (by omega)) (Fin.mk 3 (by omega))).symm
    have n02 : H.adj v0 v2 = false := (hadj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))).symm
    have n03 : H.adj v0 v3 = false := (hadj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega))).symm
    have hne : forall a b : Fin 4, Ne a b -> Ne (f a) (f b) := fun a b hab heq => hab (hinj a b heq)
    let (Exists.intro j (And.intro hs0 _)) :=
      roleSlot_bip_of_p3 hnodom hlbl (hne _ _ (by decide)) e01 e12 n02
    rw [hlbl v0 v1 (hne _ _ (by decide))] at e01; rw [hlbl v1 v2 (hne _ _ (by decide))] at e12
    rw [hlbl v2 v3 (hne _ _ (by decide))] at e23; rw [hlbl v0 v3 (hne _ _ (by decide))] at n03
    have hstepL : forall {x y : Fin n} {jx : Fin k}, lbl x = DecompRole.bipL jx ->
        decompAdj (lbl x) (lbl y) = true -> lbl y = DecompRole.bipR jx := by
      intro x y jx hx he
      cases hy : lbl y with
      | dom => exact False.elim (hnodom y hy)
      | bipR jy => rw [hx, hy] at he; simp [decompAdj] at he; rw [he]
      | clique _ | bipL _ => rw [hx, hy] at he; exact False.elim (Bool.noConfusion he)
    have hstepR : forall {x y : Fin n} {jx : Fin k}, lbl x = DecompRole.bipR jx ->
        decompAdj (lbl x) (lbl y) = true -> lbl y = DecompRole.bipL jx := by
      intro x y jx hx he
      cases hy : lbl y with
      | dom => exact False.elim (hnodom y hy)
      | bipL jy => rw [hx, hy] at he; simp [decompAdj] at he; rw [he]
      | clique _ | bipR _ => rw [hx, hy] at he; exact False.elim (Bool.noConfusion he)
    cases h0 : lbl v0 <;> rw [h0] at hs0 <;> simp [roleSlot] at hs0
    . subst hs0
      have h1 := hstepL h0 e01; have h2 := hstepR h1 e12; have h3 := hstepL h2 e23
      rw [h0, h3] at n03; simp [decompAdj] at n03
    . subst hs0
      have h1 := hstepR h0 e01; have h2 := hstepL h1 e12; have h3 := hstepR h2 e23
      rw [h0, h3] at n03; simp [decompAdj] at n03
  . intro hpaw
    let (Exists.intro f (And.intro hinj hadj)) := hpaw
    let v0 := f (Fin.mk 0 (by omega)); let v1 := f (Fin.mk 1 (by omega))
    let v2 := f (Fin.mk 2 (by omega)); let v3 := f (Fin.mk 3 (by omega))
    have e01 : H.adj v0 v1 = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))).symm
    have e03 : H.adj v0 v3 = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega))).symm
    have e13 : H.adj v1 v3 = true := (hadj (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega))).symm
    have e02 : H.adj v0 v2 = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))).symm
    have n12 : H.adj v1 v2 = false := (hadj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega))).symm
    have hne : forall a b : Fin 4, Ne a b -> Ne (f a) (f b) := fun a b hab heq => hab (hinj a b heq)
    let (Exists.intro i (And.intro h0 (And.intro h1 _))) :=
      roleSlot_clique_of_triangle hnodom hlbl e01 e03 e13
    rw [hlbl v0 v2 (hne _ _ (by decide)), h0] at e02
    cases h2 : lbl v2 with
    | dom => exact False.elim (hnodom v2 h2)
    | clique i2 =>
      rw [h2] at e02; have hi : i = i2 := beq_iff_eq.mp e02
      rw [hlbl v1 v2 (hne _ _ (by decide)), h1, h2, hi] at n12; simp [decompAdj] at n12
    | bipL _ | bipR _ => rw [h2] at e02; exact False.elim (Bool.noConfusion e02)
  . intro hdia
    let (Exists.intro f (And.intro hinj hadj)) := hdia
    let v0 := f (Fin.mk 0 (by omega)); let v1 := f (Fin.mk 1 (by omega))
    let v2 := f (Fin.mk 2 (by omega)); let v3 := f (Fin.mk 3 (by omega))
    have e01 : H.adj v0 v1 = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))).symm
    have e02 : H.adj v0 v2 = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))).symm
    have e12 : H.adj v1 v2 = true := (hadj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega))).symm
    have e03 : H.adj v0 v3 = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega))).symm
    have n23 : H.adj v2 v3 = false := (hadj (Fin.mk 2 (by omega)) (Fin.mk 3 (by omega))).symm
    have hne : forall a b : Fin 4, Ne a b -> Ne (f a) (f b) := fun a b hab heq => hab (hinj a b heq)
    let (Exists.intro i (And.intro h0 (And.intro _ h2))) :=
      roleSlot_clique_of_triangle hnodom hlbl e01 e02 e12
    rw [hlbl v0 v3 (hne _ _ (by decide)), h0] at e03
    cases h3 : lbl v3 with
    | dom => exact False.elim (hnodom v3 h3)
    | clique i2 =>
      rw [h3] at e03; have hi : i = i2 := beq_iff_eq.mp e03
      rw [hlbl v2 v3 (hne _ _ (by decide)), h2, h3, hi] at n23; simp [decompAdj] at n23
    | bipL _ | bipR _ => rw [h3] at e03; exact False.elim (Bool.noConfusion e03)

private theorem triangle_expand_of_paw_diamond_free {n : Nat} {H : FinGraph n}
    (hpaw : IsFree pawGraph H) (hdia : IsFree diamondGraph H)
    {a b c x : Fin n}
    (eab : H.adj a b = true) (eac : H.adj a c = true) (ebc : H.adj b c = true)
    (hxa : Ne x a) (hxb : Ne x b) (hxc : Ne x c)
    (exa : H.adj x a = true) :
    H.adj x b = true /\ H.adj x c = true := by
  have hab : Ne a b := fun h => by subst h; rw [H.loopless] at eab; exact Bool.noConfusion eab
  have hac : Ne a c := fun h => by subst h; rw [H.loopless] at eac; exact Bool.noConfusion eac
  have hbc : Ne b c := fun h => by subst h; rw [H.loopless] at ebc; exact Bool.noConfusion ebc
  have eax : H.adj a x = true := by rw [H.symm]; exact exa
  cases hxb_adj : H.adj x b <;> cases hxc_adj : H.adj x c
  . exact False.elim (hpaw (hasInduced_paw_of_verts hab hac hxa.symm hbc hxb.symm hxc.symm
      eab eac eax ebc (by rw [H.symm]; exact hxb_adj) (by rw [H.symm]; exact hxc_adj)))
  . exact False.elim (hdia (hasInduced_diamond_of_verts hac hab hxa.symm hbc.symm hxc.symm hxb.symm
      eac eab eax (by rw [H.symm]; exact ebc) (by rw [H.symm]; exact hxc_adj)
      (by rw [H.symm]; exact hxb_adj)))
  . exact False.elim (hdia (hasInduced_diamond_of_verts hab hac hxa.symm hbc hxb.symm hxc.symm
      eab eac eax ebc (by rw [H.symm]; exact hxb_adj) (by rw [H.symm]; exact hxc_adj)))
  . exact And.intro rfl rfl

private theorem connected_clique_of_triangle {n : Nat} {H : FinGraph n}
    (hpaw : IsFree pawGraph H) (hdia : IsFree diamondGraph H)
    (C : CGraph (Fin n)) (hconn : CGraph.IsConnected C)
    (hadjC : forall u v, C.adj u v = H.adj u v)
    (a b c : Fin n) (ha : Membership.mem C.verts a)
    (eab : H.adj a b = true) (eac : H.adj a c = true) (ebc : H.adj b c = true) :
    forall u v : Fin n, Membership.mem C.verts u -> Membership.mem C.verts v ->
      Ne u v -> H.adj u v = true := by
  have hab : Ne a b := fun h => by subst h; rw [H.loopless] at eab; exact Bool.noConfusion eab
  have hac : Ne a c := fun h => by subst h; rw [H.loopless] at eac; exact Bool.noConfusion eac
  have hbc : Ne b c := fun h => by subst h; rw [H.loopless] at ebc; exact Bool.noConfusion ebc
  let inK : Fin n -> Bool := fun v =>
    (v == a) || (v == b) || (v == c) || (H.adj v a && H.adj v b && H.adj v c)
  have hinK_all : forall v : Fin n, Membership.mem C.verts v -> inK v = true := by
    by_cases hall : forall v : Fin n, Membership.mem C.verts v -> inK v = true
    . exact hall
    . exfalso
      have hex : exists v : Fin n, Membership.mem C.verts v /\ inK v = false := by
        cases hdec : C.verts.all inK with
        | true => exact False.elim (hall (fun v hv => List.all_eq_true.mp hdec v hv))
        | false =>
          let (Exists.intro v (And.intro hv hvf)) := List.all_eq_false.mp hdec
          exact Exists.intro v (And.intro hv (Bool.eq_false_iff.mpr hvf))
      let (Exists.intro v0 (And.intro hv0 hv0f)) := hex
      have haK : inK a = true := by simp [inK]
      have hnocut := ((CGraph.isConnected_iff_no_cut C).mp hconn).2 inK
        (Exists.intro a (And.intro ha haK)) (Exists.intro v0 (And.intro hv0 hv0f))
      let (Exists.intro u (And.intro _ (Exists.intro v (And.intro _ (And.intro huK (And.intro hvK huvC)))))) :=
        hnocut
      have huv : H.adj u v = true := by rw [<- hadjC u v]; exact huvC
      have hvu : H.adj v u = true := by rw [H.symm]; exact huv
      have hne_a : Ne v a := fun heq => by subst heq; simp [inK] at hvK
      have hne_b : Ne v b := fun heq => by subst heq; simp [inK] at hvK
      have hne_c : Ne v c := fun heq => by subst heq; simp [inK] at hvK
      have hv_all : H.adj v a = true /\ H.adj v b = true /\ H.adj v c = true := by
        by_cases hua : u = a
        . subst hua
          exact And.intro hvu (triangle_expand_of_paw_diamond_free hpaw hdia eab eac ebc hne_a hne_b hne_c hvu)
        . by_cases hub : u = b
          . subst hub
            have h := triangle_expand_of_paw_diamond_free hpaw hdia
              (by rw [H.symm]; exact eab) ebc eac hne_b hne_a hne_c hvu
            exact And.intro h.1 (And.intro hvu h.2)
          . by_cases huc : u = c
            . subst huc
              have h := triangle_expand_of_paw_diamond_free hpaw hdia
                (by rw [H.symm]; exact eac) (by rw [H.symm]; exact ebc) eab hne_c hne_a hne_b hvu
              exact And.intro h.1 (And.intro h.2 hvu)
            . have hu3 : H.adj u a = true /\ H.adj u b = true /\ H.adj u c = true := by
                simp [inK, beq_false_of_ne hua, beq_false_of_ne hub, beq_false_of_ne huc] at huK
                exact And.intro huK.1.1 (And.intro huK.1.2 huK.2)
              have hvu_ne : Ne v u := fun heq => by subst heq; rw [huK] at hvK; exact Bool.noConfusion hvK
              have hvab := triangle_expand_of_paw_diamond_free hpaw hdia
                hu3.1 hu3.2.1 eab hvu_ne hne_a hne_b hvu
              have hvac := triangle_expand_of_paw_diamond_free hpaw hdia
                eab eac ebc hne_a hne_b hne_c hvab.1
              exact And.intro hvab.1 hvac
      have hvT : inK v = true := by simp [inK, hv_all.1, hv_all.2.1, hv_all.2.2]
      rw [hvT] at hvK; exact Bool.noConfusion hvK
  intro u v hu hv huv
  have mem_adj_abc : forall z, inK z = true ->
      (z = a \/ z = b \/ z = c) \/ (H.adj z a = true /\ H.adj z b = true /\ H.adj z c = true) := by
    intro z hz
    by_cases hza : z = a
    . exact Or.inl (Or.inl hza)
    . by_cases hzb : z = b
      . exact Or.inl (Or.inr (Or.inl hzb))
      . by_cases hzc : z = c
        . exact Or.inl (Or.inr (Or.inr hzc))
        . simp [inK, beq_false_of_ne hza, beq_false_of_ne hzb, beq_false_of_ne hzc] at hz
          exact Or.inr (And.intro hz.1.1 (And.intro hz.1.2 hz.2))
  rcases mem_adj_abc u (hinK_all u hu) with (rfl | rfl | rfl) | hu3
  . rcases mem_adj_abc v (hinK_all v hv) with (rfl | rfl | rfl) | hv3
    . exact False.elim (huv rfl)
    . exact eab
    . exact eac
    . rw [H.symm]; exact hv3.1
  . rcases mem_adj_abc v (hinK_all v hv) with (rfl | rfl | rfl) | hv3
    . rw [H.symm]; exact eab
    . exact False.elim (huv rfl)
    . exact ebc
    . rw [H.symm]; exact hv3.2.1
  . rcases mem_adj_abc v (hinK_all v hv) with (rfl | rfl | rfl) | hv3
    . rw [H.symm]; exact eac
    . rw [H.symm]; exact ebc
    . exact False.elim (huv rfl)
    . rw [H.symm]; exact hv3.2.2
  . rcases mem_adj_abc v (hinK_all v hv) with (rfl | rfl | rfl) | hv3
    . exact hu3.1
    . exact hu3.2.1
    . exact hu3.2.2
    . cases huv_adj : H.adj u v with
      | true => rfl
      | false =>
        have hua : Ne u a := fun h => by subst h; rw [H.loopless] at hu3; exact Bool.noConfusion hu3.1
        have hub : Ne u b := fun h => by subst h; rw [H.loopless] at hu3; exact Bool.noConfusion hu3.2.1
        have hva : Ne v a := fun h => by subst h; rw [H.loopless] at hv3; exact Bool.noConfusion hv3.1
        have hvb : Ne v b := fun h => by subst h; rw [H.loopless] at hv3; exact Bool.noConfusion hv3.2.1
        exact False.elim (hdia (hasInduced_diamond_of_verts hab hua.symm hva.symm hub.symm hvb.symm huv
          eab (by rw [H.symm]; exact hu3.1) (by rw [H.symm]; exact hv3.1)
          (by rw [H.symm]; exact hu3.2.1) (by rw [H.symm]; exact hv3.2.1) huv_adj))

private theorem connected_bip_of_triangle_free {n : Nat} {H : FinGraph n}
    (hp4 : IsFree (pathGraph 4) H)
    (C : CGraph (Fin n)) (hconn : CGraph.IsConnected C)
    (hadjC : forall u v, C.adj u v = H.adj u v)
    (hlen : 3 <= C.verts.length)
    (hnotri : forall a b c : Fin n, Membership.mem C.verts a -> Membership.mem C.verts b ->
      Membership.mem C.verts c -> Not (H.adj a b = true /\ H.adj a c = true /\ H.adj b c = true)) :
    exists W : Fin n -> Bool,
      2 <= (C.verts.filter (fun v => !(W v))).length /\
      1 <= (C.verts.filter (fun v => W v)).length /\
      forall u v, Membership.mem C.verts u -> Membership.mem C.verts v ->
        H.adj u v = (W u != W v) := by
  have hp4C : IsP4Free C := by
    intro v w x y hp
    have hp4H := (isP4Free_iff_isFree_pathGraph4 H).mpr hp4
    apply hp4H v w x y
    let (And.intro _ (And.intro _ (And.intro _ (And.intro _
      (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6
      (And.intro e1 (And.intro e2 (And.intro e3 (And.intro n1 (And.intro n2 n3))))))))))))))) := hp
    exact And.intro (List.mem_finRange v) (And.intro (List.mem_finRange w)
      (And.intro (List.mem_finRange x) (And.intro (List.mem_finRange y)
      (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6
      (And.intro (by dsimp only [FinGraph.toCGraph]; rw [<- hadjC]; exact e1)
      (And.intro (by dsimp only [FinGraph.toCGraph]; rw [<- hadjC]; exact e2)
      (And.intro (by dsimp only [FinGraph.toCGraph]; rw [<- hadjC]; exact e3)
      (And.intro (by dsimp only [FinGraph.toCGraph]; rw [<- hadjC]; exact n1)
      (And.intro (by dsimp only [FinGraph.toCGraph]; rw [<- hadjC]; exact n2)
        (by dsimp only [FinGraph.toCGraph]; rw [<- hadjC]; exact n3)))))))))))))))
  let (Exists.intro W (And.intro (Exists.intro u0 (And.intro hu0 hWu0))
      (And.intro (Exists.intro v0 (And.intro hv0 hWv0)) hsplit))) :=
    seinsche_split C.verts.length C (Nat.le_refl _) hp4C (by omega)
  rcases hsplit with hunion | hjoin
  . exfalso
    let (Exists.intro a (And.intro ha (Exists.intro b (And.intro hb (And.intro hWa (And.intro hWb hab)))))) :=
      ((CGraph.isConnected_iff_no_cut C).mp hconn).2 W
        (Exists.intro u0 (And.intro hu0 hWu0)) (Exists.intro v0 (And.intro hv0 hWv0))
    have hne : Ne (W a) (W b) := by rw [hWa, hWb]; exact fun h => Bool.noConfusion h
    have hf := hunion a ha b hb hne
    rw [hf] at hab; exact Bool.noConfusion hab
  . have hW_adj : forall u v, Membership.mem C.verts u -> Membership.mem C.verts v ->
        H.adj u v = (W u != W v) := by
      intro u v hu hv
      by_cases hW : W u = W v
      . rw [hW]; simp only [bne_self_eq_false]
        cases hadj : H.adj u v with
        | false => rfl
        | true =>
          exfalso
          cases hWu : W u with
          | true =>
            have hWv : W v = true := hW.symm.trans hWu
            have e1 : H.adj u v0 = true := by
              rw [<- hadjC]; exact hjoin u hu v0 hv0 (by rw [hWu, hWv0]; exact fun h => Bool.noConfusion h)
            have e2 : H.adj v v0 = true := by
              rw [<- hadjC]; exact hjoin v hv v0 hv0 (by rw [hWv, hWv0]; exact fun h => Bool.noConfusion h)
            exact hnotri u v v0 hu hv hv0 (And.intro hadj (And.intro e1 e2))
          | false =>
            have hWv : W v = false := hW.symm.trans hWu
            have e1 : H.adj u u0 = true := by
              rw [<- hadjC]; exact hjoin u hu u0 hu0 (by rw [hWu, hWu0]; exact fun h => Bool.noConfusion h)
            have e2 : H.adj v u0 = true := by
              rw [<- hadjC]; exact hjoin v hv u0 hu0 (by rw [hWv, hWu0]; exact fun h => Bool.noConfusion h)
            exact hnotri u v u0 hu hv hu0 (And.intro hadj (And.intro e1 e2))
      . rw [bne_iff_ne.mpr hW, <- hadjC]; exact hjoin u hu v hv hW
    have hsum : forall (l : List (Fin n)) (p : Fin n -> Bool),
        (l.filter (fun x => !(p x))).length + (l.filter p).length = l.length := by
      intro l p; induction l with
      | nil => rfl
      | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
    have hlen_sum := hsum C.verts W
    have hposT : 1 <= (C.verts.filter W).length :=
      List.length_pos_of_mem (List.mem_filter.mpr (And.intro hu0 hWu0))
    have hposF : 1 <= (C.verts.filter (fun v => !(W v))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr (And.intro hv0 (by simp [hWv0])))
    by_cases hF2 : 2 <= (C.verts.filter (fun v => !(W v))).length
    . exact Exists.intro W (And.intro hF2 (And.intro hposT hW_adj))
    . -- Flip `W` so the `false` side has >= 2 vertices.
      refine Exists.intro (fun v => !(W v)) (And.intro ?_ (And.intro ?_ ?_))
      . have heq : C.verts.filter (fun v => !(!(W v))) = C.verts.filter W := by
          congr 1; funext v; simp
        rw [heq]; omega
      . exact hposF
      . intro u v hu hv
        rw [hW_adj u v hu hv]
        dsimp only; cases W u <;> cases W v <;> rfl

/-- Vertex role in a four-way component partition of a `(P_4, paw, diamond)`-free graph. -/
inductive CompRole (j l e z : Nat) where
  | cliq (i : Fin j) : CompRole j l e z
  | bipL (i : Fin l) : CompRole j l e z
  | bipR (i : Fin l) : CompRole j l e z
  | edgeL (i : Fin e) : CompRole j l e z
  | edgeR (i : Fin e) : CompRole j l e z
  | iso (i : Fin z) : CompRole j l e z
  deriving DecidableEq

/-- Component identifier associated with a `CompRole` (merging left/right sides of bip and edge slots). -/
def compRoleId {j l e z : Nat} :
    CompRole j l e z -> Sum (Sum (Fin j) (Fin l)) (Sum (Fin e) (Fin z))
  | .cliq i => Sum.inl (Sum.inl i)
  | .bipL i => Sum.inl (Sum.inr i)
  | .bipR i => Sum.inl (Sum.inr i)
  | .edgeL i => Sum.inr (Sum.inl i)
  | .edgeR i => Sum.inr (Sum.inl i)
  | .iso i => Sum.inr (Sum.inr i)

/-- Adjacency predicate between two distinct vertices carrying `CompRole` labels. -/
def compRoleAdj {j l e z : Nat} : CompRole j l e z -> CompRole j l e z -> Bool
  | .cliq i1, .cliq i2 => i1 == i2
  | .bipL i1, .bipR i2 => i1 == i2
  | .bipR i1, .bipL i2 => i1 == i2
  | .edgeL i1, .edgeR i2 => i1 == i2
  | .edgeR i1, .edgeL i2 => i1 == i2
  | _, _ => false

/-- Four-way component decomposition of a `(P_4, paw, diamond)`-free graph `H` into `j` large
cliques (`>= 3`), `l` large complete bipartite components (`>= 3`), `e` single edges (`K_2`),
and `z` isolated vertices (`K_1`), together with witness maps (`cliqW`, `bipW`, `edgeW`, `isoW`). -/
structure CompPartition {n : Nat} (H : FinGraph n) where
  j : Nat
  l : Nat
  e : Nat
  z : Nat
  role : Fin n -> CompRole j l e z
  adj_spec : forall u v : Fin n, Ne u v -> H.adj u v = compRoleAdj (role u) (role v)
  edgeL_unique : forall (i : Fin e) (u v : Fin n),
    role u = CompRole.edgeL i -> role v = CompRole.edgeL i -> u = v
  edgeR_unique : forall (i : Fin e) (u v : Fin n),
    role u = CompRole.edgeR i -> role v = CompRole.edgeR i -> u = v
  iso_unique : forall (i : Fin z) (u v : Fin n),
    role u = CompRole.iso i -> role v = CompRole.iso i -> u = v
  cliqW : Fin j -> Fin 3 -> Fin n
  cliqW_inj : forall i a b, cliqW i a = cliqW i b -> a = b
  cliqW_role : forall i a, role (cliqW i a) = CompRole.cliq i
  bipW : Fin l -> Fin 3 -> Fin n
  bipW_inj : forall i a b, bipW i a = bipW i b -> a = b
  bipW_role : forall i,
    role (bipW i (Fin.mk 0 (by omega))) = CompRole.bipL i /\
    role (bipW i (Fin.mk 1 (by omega))) = CompRole.bipR i /\
    role (bipW i (Fin.mk 2 (by omega))) = CompRole.bipL i
  edgeW : Fin e -> Prod (Fin n) (Fin n)
  edgeW_role : forall i,
    role (edgeW i).1 = CompRole.edgeL i /\ role (edgeW i).2 = CompRole.edgeR i
  isoW : Fin z -> Fin n
  isoW_role : forall i, role (isoW i) = CompRole.iso i

private def dedupComps {n : Nat} : List (CGraph (Fin n)) -> List (CGraph (Fin n))
  | [] => []
  | c :: cs =>
    if cs.any (fun c' => c'.verts == c.verts) then dedupComps cs else c :: dedupComps cs

private theorem mem_dedupComps_subset {n : Nat} :
    forall (cs : List (CGraph (Fin n))) (c : CGraph (Fin n)),
      Membership.mem (dedupComps cs) c -> Membership.mem cs c
  | [], _, h => h
  | a :: as, c, h => by
    dsimp only [dedupComps] at h
    cases hcond : as.any (fun c' => c'.verts == a.verts) with
    | true => rw [hcond] at h; exact List.mem_cons_of_mem _ (mem_dedupComps_subset as c h)
    | false =>
      rw [hcond] at h
      rcases List.mem_cons.mp h with rfl | h'
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem _ (mem_dedupComps_subset as c h')

private theorem exists_same_verts_dedupComps {n : Nat} :
    forall (cs : List (CGraph (Fin n))) (c : CGraph (Fin n)),
      Membership.mem cs c ->
      exists c', Membership.mem (dedupComps cs) c' /\ c'.verts = c.verts
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: as, c, h => by
    dsimp only [dedupComps]
    cases hcond : as.any (fun c' => c'.verts == a.verts) with
    | true =>
      rcases List.mem_cons.mp h with rfl | h'
      . let (Exists.intro b (And.intro hb hbeq)) := List.any_eq_true.mp hcond
        let (Exists.intro c' (And.intro hc' hveq)) := exists_same_verts_dedupComps as b hb
        exact Exists.intro c' (And.intro hc' (hveq.trans (beq_iff_eq.mp hbeq)))
      . exact exists_same_verts_dedupComps as c h'
    | false =>
      rcases List.mem_cons.mp h with rfl | h'
      . exact Exists.intro c (And.intro List.mem_cons_self rfl)
      . let (Exists.intro c' (And.intro hc' hveq)) := exists_same_verts_dedupComps as c h'
        exact Exists.intro c' (And.intro (List.mem_cons_of_mem _ hc') hveq)

private theorem nodup_verts_dedupComps {n : Nat} :
    forall (cs : List (CGraph (Fin n))), ((dedupComps cs).map CGraph.verts).Nodup
  | [] => List.nodup_nil
  | a :: as => by
    dsimp only [dedupComps]
    cases hcond : as.any (fun c' => c'.verts == a.verts) with
    | true => exact nodup_verts_dedupComps as
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.map_cons, List.nodup_cons]
      refine And.intro ?_ (nodup_verts_dedupComps as)
      intro hmem
      let (Exists.intro b (And.intro hb hbeq)) := List.mem_map.mp hmem
      have hany : as.any (fun c' => c'.verts == a.verts) = true :=
        List.any_eq_true.mpr (Exists.intro b (And.intro (mem_dedupComps_subset as b hb) (beq_iff_eq.mpr hbeq)))
      rw [hany] at hcond; exact Bool.noConfusion hcond

private inductive SingleComp (n : Nat) where
  | cliq (vs : List (Fin n)) (a b c : Fin n)
  | bip (vs : List (Fin n)) (W : Fin n -> Bool) (l0 r0 l1 : Fin n)
  | edge (u v : Fin n)
  | iso (u : Fin n)

private def singleCompVerts {n : Nat} : SingleComp n -> List (Fin n)
  | .cliq vs _ _ _ => vs
  | .bip vs _ _ _ _ => vs
  | .edge u v => [u, v]
  | .iso u => [u]

private def singleCompOk {n : Nat} (H : FinGraph n) : SingleComp n -> Prop
  | .cliq vs a b c =>
    Membership.mem vs a /\ Membership.mem vs b /\ Membership.mem vs c /\
    Ne a b /\ Ne a c /\ Ne b c /\
    forall u v, Membership.mem vs u -> Membership.mem vs v -> Ne u v -> H.adj u v = true
  | .bip vs W l0 r0 l1 =>
    Membership.mem vs l0 /\ Membership.mem vs r0 /\ Membership.mem vs l1 /\
    Ne l0 l1 /\ W l0 = false /\ W r0 = true /\ W l1 = false /\
    forall u v, Membership.mem vs u -> Membership.mem vs v -> H.adj u v = (W u != W v)
  | .edge u v => Ne u v /\ H.adj u v = true
  | .iso _ => True

private def compHasTriBool {n : Nat} (H : FinGraph n) (vs : List (Fin n)) : Bool :=
  vs.any fun a => vs.any fun b => vs.any fun c => H.adj a b && H.adj a c && H.adj b c

private theorem classify_single_comp {n : Nat} (H : FinGraph n)
    (hp4 : IsFree (pathGraph 4) H) (hpaw : IsFree pawGraph H) (hdia : IsFree diamondGraph H)
    (K : CGraph (Fin n)) (hconn : CGraph.IsConnected K) (hadjK : forall u v, K.adj u v = H.adj u v) :
    exists sc : SingleComp n, singleCompVerts sc = K.verts /\ singleCompOk H sc := by
  have hne : Ne K.verts [] := hconn.1
  cases hvs : K.verts with
  | nil => exact False.elim (hne hvs)
  | cons u rest =>
    cases rest with
    | nil =>
      exact Exists.intro (SingleComp.iso u) (And.intro rfl True.intro)
    | cons v rest2 =>
      cases rest2 with
      | nil =>
        have hnd := K.nodup; rw [hvs, List.nodup_cons] at hnd
        have huv : Ne u v := fun h => hnd.1 (by rw [h]; exact List.mem_cons_self)
        have euv : H.adj u v = true := by
          let W : Fin n -> Bool := fun z => z == u
          let (Exists.intro a (And.intro _ (Exists.intro b (And.intro hb
              (And.intro hWa (And.intro hWb habC)))))) :=
            ((CGraph.isConnected_iff_no_cut K).mp hconn).2 W
              (Exists.intro u (And.intro (by rw [hvs]; exact List.mem_cons_self) (by simp [W])))
              (Exists.intro v (And.intro (by rw [hvs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                (beq_false_of_ne huv.symm)))
          have ha_eq : a = u := beq_iff_eq.mp hWa
          rw [hvs] at hb
          rcases List.mem_cons.mp hb with rfl | hb'
          . simp [W] at hWb
          . have hb_eq : b = v := List.mem_singleton.mp hb'
            subst ha_eq; subst hb_eq; rw [<- hadjK]; exact habC
        exact Exists.intro (SingleComp.edge u v) (And.intro rfl (And.intro huv euv))
      | cons w rest3 =>
        have hge3 : 3 <= K.verts.length := by rw [hvs]; simp
        have hnd := K.nodup; rw [hvs] at hnd
        have hnd1 := List.nodup_cons.mp hnd
        have hnd2 := List.nodup_cons.mp hnd1.2
        have huv : Ne u v := fun h => hnd1.1 (by rw [h]; exact List.mem_cons_self)
        have huw : Ne u w := fun h => hnd1.1 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hvw : Ne v w := fun h => hnd2.1 (by rw [h]; exact List.mem_cons_self)
        cases htri : compHasTriBool H K.verts with
        | true =>
          dsimp only [compHasTriBool] at htri
          let (Exists.intro a (And.intro ha ht1)) := List.any_eq_true.mp htri
          let (Exists.intro b (And.intro _ ht2)) := List.any_eq_true.mp ht1
          let (Exists.intro c (And.intro _ ht3)) := List.any_eq_true.mp ht2
          simp only [Bool.and_eq_true] at ht3
          have hcl := connected_clique_of_triangle hpaw hdia K hconn hadjK a b c ha ht3.1.1 ht3.1.2 ht3.2
          refine Exists.intro (SingleComp.cliq K.verts u v w) (And.intro hvs ?_)
          refine And.intro (by rw [hvs]; exact List.mem_cons_self)
            (And.intro (by rw [hvs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            (And.intro (by rw [hvs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (And.intro huv (And.intro huw (And.intro hvw hcl)))))
        | false =>
          have hnotri : forall a b c : Fin n,
              Membership.mem K.verts a -> Membership.mem K.verts b -> Membership.mem K.verts c ->
              Not (H.adj a b = true /\ H.adj a c = true /\ H.adj b c = true) := by
            intro a b c ha hb hc h3
            have ht : compHasTriBool H K.verts = true := by
              dsimp only [compHasTriBool]
              apply List.any_eq_true.mpr; refine Exists.intro a (And.intro ha ?_)
              apply List.any_eq_true.mpr; refine Exists.intro b (And.intro hb ?_)
              apply List.any_eq_true.mpr; refine Exists.intro c (And.intro hc ?_)
              simp [h3.1, h3.2.1, h3.2.2]
            rw [ht] at htri; exact Bool.noConfusion htri
          let (Exists.intro W (And.intro hL2 (And.intro hR1 hW_adj))) :=
            connected_bip_of_triangle_free hp4 K hconn hadjK hge3 hnotri
          let ls := K.verts.filter (fun z => !(W z))
          let rs := K.verts.filter (fun z => W z)
          have hls_len : 2 <= ls.length := hL2
          have hrs_len : 1 <= rs.length := hR1
          have hls_nd : ls.Nodup := nodup_filter _ K.nodup
          let l0 := ls[0]'(by omega)
          let l1 := ls[1]'(by omega)
          let r0 := rs[0]'(by omega)
          have hl0 := List.mem_filter.mp (List.getElem_mem (by omega : 0 < ls.length))
          have hl1 := List.mem_filter.mp (List.getElem_mem (by omega : 1 < ls.length))
          have hr0 := List.mem_filter.mp (List.getElem_mem (by omega : 0 < rs.length))
          have hl01 : Ne l0 l1 := fun heq => by
            have := nodup_getElem_inj hls_nd (by omega) (by omega) heq; omega
          refine Exists.intro (SingleComp.bip K.verts W l0 r0 l1) (And.intro hvs ?_)
          exact And.intro hl0.1 (And.intro hr0.1 (And.intro hl1.1 (And.intro hl01
            (And.intro (by simpa using hl0.2) (And.intro hr0.2
              (And.intro (by simpa using hl1.2) hW_adj))))))

private def isSingletonRole {j l e z : Nat} : CompRole j l e z -> Prop
  | .edgeL _ | .edgeR _ | .iso _ => True
  | _ => False

private structure PartialCompPart {n : Nat} (H : FinGraph n) (scs : List (SingleComp n)) where
  j : Nat
  l : Nat
  e : Nat
  z : Nat
  role : Fin n -> Option (CompRole j l e z)
  dom_iff : forall v, (exists r, role v = some r) <->
    (exists sc, Membership.mem scs sc /\ Membership.mem (singleCompVerts sc) v)
  adj_spec : forall u v ru rv, Ne u v -> role u = some ru -> role v = some rv ->
    H.adj u v = compRoleAdj ru rv
  singleton_unique : forall r u v, isSingletonRole r -> role u = some r -> role v = some r -> u = v
  cliqW : Fin j -> Fin 3 -> Fin n
  cliqW_inj : forall i a b, cliqW i a = cliqW i b -> a = b
  cliqW_role : forall i a, role (cliqW i a) = some (CompRole.cliq i)
  bipW : Fin l -> Fin 3 -> Fin n
  bipW_inj : forall i a b, bipW i a = bipW i b -> a = b
  bipW_role : forall i,
    role (bipW i (Fin.mk 0 (by omega))) = some (CompRole.bipL i) /\
    role (bipW i (Fin.mk 1 (by omega))) = some (CompRole.bipR i) /\
    role (bipW i (Fin.mk 2 (by omega))) = some (CompRole.bipL i)
  edgeW : Fin e -> Prod (Fin n) (Fin n)
  edgeW_role : forall i,
    role (edgeW i).1 = some (CompRole.edgeL i) /\ role (edgeW i).2 = some (CompRole.edgeR i)
  isoW : Fin z -> Fin n
  isoW_role : forall i, role (isoW i) = some (CompRole.iso i)

private def liftCliq {j l e z : Nat} : CompRole j l e z -> CompRole (j + 1) l e z
  | .cliq i => .cliq i.succ
  | .bipL i => .bipL i
  | .bipR i => .bipR i
  | .edgeL i => .edgeL i
  | .edgeR i => .edgeR i
  | .iso i => .iso i

private def liftBip {j l e z : Nat} : CompRole j l e z -> CompRole j (l + 1) e z
  | .cliq i => .cliq i
  | .bipL i => .bipL i.succ
  | .bipR i => .bipR i.succ
  | .edgeL i => .edgeL i
  | .edgeR i => .edgeR i
  | .iso i => .iso i

private def liftEdge {j l e z : Nat} : CompRole j l e z -> CompRole j l (e + 1) z
  | .cliq i => .cliq i
  | .bipL i => .bipL i
  | .bipR i => .bipR i
  | .edgeL i => .edgeL i.succ
  | .edgeR i => .edgeR i.succ
  | .iso i => .iso i

private def liftIso {j l e z : Nat} : CompRole j l e z -> CompRole j l e (z + 1)
  | .cliq i => .cliq i
  | .bipL i => .bipL i
  | .bipR i => .bipR i
  | .edgeL i => .edgeL i
  | .edgeR i => .edgeR i
  | .iso i => .iso i.succ

private theorem fin_succ_beq {m : Nat} (a b : Fin m) : (a.succ == b.succ) = (a == b) := by
  by_cases h : a = b
  . subst h; simp
  . have hne : Ne a.succ b.succ := fun heq => h (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this))
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem fin_zero_ne_succ {m : Nat} (i : Fin m) :
    Ne (Fin.mk 0 (Nat.zero_lt_succ m) : Fin (m + 1)) i.succ :=
  fun heq => by have := congrArg Fin.val heq; simp at this

private theorem compRoleAdj_liftCliq {j l e z : Nat} (a b : CompRole j l e z) :
    compRoleAdj (liftCliq a) (liftCliq b) = compRoleAdj a b := by
  cases a <;> cases b <;> dsimp only [liftCliq, compRoleAdj] <;> try rfl
  exact fin_succ_beq _ _

private theorem compRoleAdj_liftBip {j l e z : Nat} (a b : CompRole j l e z) :
    compRoleAdj (liftBip a) (liftBip b) = compRoleAdj a b := by
  cases a <;> cases b <;> dsimp only [liftBip, compRoleAdj] <;> try rfl
  . exact fin_succ_beq _ _
  . exact fin_succ_beq _ _

private theorem compRoleAdj_liftEdge {j l e z : Nat} (a b : CompRole j l e z) :
    compRoleAdj (liftEdge a) (liftEdge b) = compRoleAdj a b := by
  cases a <;> cases b <;> dsimp only [liftEdge, compRoleAdj] <;> try rfl
  . exact fin_succ_beq _ _
  . exact fin_succ_beq _ _

private theorem compRoleAdj_liftIso {j l e z : Nat} (a b : CompRole j l e z) :
    compRoleAdj (liftIso a) (liftIso b) = compRoleAdj a b := by
  cases a <;> cases b <;> dsimp only [liftIso, compRoleAdj] <;> rfl

private theorem compRoleAdj_zero_cliq_lift {j l e z : Nat} (r : CompRole j l e z) :
    compRoleAdj (CompRole.cliq (Fin.mk 0 (Nat.zero_lt_succ j))) (liftCliq r) = false := by
  cases r <;> rfl

private theorem compRoleAdj_lift_zero_cliq {j l e z : Nat} (r : CompRole j l e z) :
    compRoleAdj (liftCliq r) (CompRole.cliq (Fin.mk 0 (Nat.zero_lt_succ j))) = false := by
  cases r <;> rfl

private theorem compRoleAdj_zero_bip_lift {j l e z : Nat} (s : Bool) (r : CompRole j l e z) :
    compRoleAdj (if s then CompRole.bipR (Fin.mk 0 (Nat.zero_lt_succ l))
      else CompRole.bipL (Fin.mk 0 (Nat.zero_lt_succ l))) (liftBip r) = false := by
  cases s <;> cases r <;> rfl

private theorem compRoleAdj_lift_zero_bip {j l e z : Nat} (s : Bool) (r : CompRole j l e z) :
    compRoleAdj (liftBip r) (if s then CompRole.bipR (Fin.mk 0 (Nat.zero_lt_succ l))
      else CompRole.bipL (Fin.mk 0 (Nat.zero_lt_succ l))) = false := by
  cases s <;> cases r <;> rfl

private theorem compRoleAdj_zero_edge_lift {j l e z : Nat} (s : Bool) (r : CompRole j l e z) :
    compRoleAdj (if s then CompRole.edgeR (Fin.mk 0 (Nat.zero_lt_succ e))
      else CompRole.edgeL (Fin.mk 0 (Nat.zero_lt_succ e))) (liftEdge r) = false := by
  cases s <;> cases r <;> rfl

private theorem compRoleAdj_lift_zero_edge {j l e z : Nat} (s : Bool) (r : CompRole j l e z) :
    compRoleAdj (liftEdge r) (if s then CompRole.edgeR (Fin.mk 0 (Nat.zero_lt_succ e))
      else CompRole.edgeL (Fin.mk 0 (Nat.zero_lt_succ e))) = false := by
  cases s <;> cases r <;> rfl

private theorem stepPartial_dom {n j2 l2 e2 z2 : Nat}
    (H : FinGraph n) (sc : SingleComp n) (rest : List (SingleComp n))
    (P : PartialCompPart H rest)
    (lift : CompRole P.j P.l P.e P.z -> CompRole j2 l2 e2 z2)
    (hdRole : Fin n -> CompRole j2 l2 e2 z2)
    (v : Fin n) :
    (exists r, (if decide (Membership.mem (singleCompVerts sc) v) then some (hdRole v)
      else (P.role v).map lift) = some r) <->
    (exists s, Membership.mem (sc :: rest) s /\ Membership.mem (singleCompVerts s) v) := by
  by_cases hv : Membership.mem (singleCompVerts sc) v
  . simp only [decide_eq_true hv, ite_true]
    exact Iff.intro (fun _ => Exists.intro sc (And.intro List.mem_cons_self hv))
      (fun _ => Exists.intro (hdRole v) rfl)
  . simp only [decide_eq_false hv, Bool.false_eq_true, ite_false]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . let (Exists.intro _ hr) := h
      cases hpr : P.role v with
      | none => rw [hpr] at hr; simp at hr
      | some r0 =>
        let (Exists.intro s (And.intro hs hvs)) := (P.dom_iff v).mp (Exists.intro r0 hpr)
        exact Exists.intro s (And.intro (List.mem_cons_of_mem _ hs) hvs)
    . let (Exists.intro s (And.intro hs hvs)) := h
      rcases List.mem_cons.mp hs with rfl | hs'
      . exact False.elim (hv hvs)
      . let (Exists.intro r0 hr0) := (P.dom_iff v).mpr (Exists.intro s (And.intro hs' hvs))
        rw [hr0]; exact Exists.intro (lift r0) rfl

private theorem stepPartial_adj {n j2 l2 e2 z2 : Nat}
    (H : FinGraph n) (sc : SingleComp n) (rest : List (SingleComp n))
    (P : PartialCompPart H rest)
    (lift : CompRole P.j P.l P.e P.z -> CompRole j2 l2 e2 z2)
    (hdRole : Fin n -> CompRole j2 l2 e2 z2)
    (hhd_cross : forall u v, Membership.mem (singleCompVerts sc) u ->
      (exists s, Membership.mem rest s /\ Membership.mem (singleCompVerts s) v) -> H.adj u v = false)
    (hlift_adj : forall a b, compRoleAdj (lift a) (lift b) = compRoleAdj a b)
    (hhd_adj : forall u v, Membership.mem (singleCompVerts sc) u -> Membership.mem (singleCompVerts sc) v ->
      Ne u v -> H.adj u v = compRoleAdj (hdRole u) (hdRole v))
    (hcross_l : forall u r, Membership.mem (singleCompVerts sc) u -> compRoleAdj (hdRole u) (lift r) = false)
    (hcross_r : forall u r, Membership.mem (singleCompVerts sc) u -> compRoleAdj (lift r) (hdRole u) = false)
    (u v : Fin n) (ru rv : CompRole j2 l2 e2 z2) (huv : Ne u v)
    (hru : (if decide (Membership.mem (singleCompVerts sc) u) then some (hdRole u)
      else (P.role u).map lift) = some ru)
    (hrv : (if decide (Membership.mem (singleCompVerts sc) v) then some (hdRole v)
      else (P.role v).map lift) = some rv) :
    H.adj u v = compRoleAdj ru rv := by
  by_cases hu : Membership.mem (singleCompVerts sc) u <;>
    by_cases hv : Membership.mem (singleCompVerts sc) v
  . simp only [decide_eq_true hu, decide_eq_true hv, ite_true] at hru hrv
    injection hru with h1; injection hrv with h2; rw [<- h1, <- h2]
    exact hhd_adj u v hu hv huv
  . simp only [decide_eq_true hu, decide_eq_false hv, Bool.false_eq_true, ite_true, ite_false] at hru hrv
    injection hru with h1
    cases hpv : P.role v with
    | none => rw [hpv] at hrv; simp at hrv
    | some rv0 =>
      rw [hpv] at hrv; simp only [Option.map_some] at hrv; injection hrv with h2
      rw [<- h1, <- h2, hcross_l u rv0 hu]
      exact hhd_cross u v hu ((P.dom_iff v).mp (Exists.intro rv0 hpv))
  . simp only [decide_eq_false hu, decide_eq_true hv, Bool.false_eq_true, ite_true, ite_false] at hru hrv
    injection hrv with h2
    cases hpu : P.role u with
    | none => rw [hpu] at hru; simp at hru
    | some ru0 =>
      rw [hpu] at hru; simp only [Option.map_some] at hru; injection hru with h1
      rw [<- h1, <- h2, hcross_r v ru0 hv, H.symm]
      exact hhd_cross v u hv ((P.dom_iff u).mp (Exists.intro ru0 hpu))
  . simp only [decide_eq_false hu, decide_eq_false hv, Bool.false_eq_true, ite_false] at hru hrv
    cases hpu : P.role u with
    | none => rw [hpu] at hru; simp at hru
    | some ru0 =>
      cases hpv : P.role v with
      | none => rw [hpv] at hrv; simp at hrv
      | some rv0 =>
        rw [hpu] at hru; rw [hpv] at hrv; simp only [Option.map_some] at hru hrv
        injection hru with h1; injection hrv with h2
        rw [<- h1, <- h2, hlift_adj]
        exact P.adj_spec u v ru0 rv0 huv hpu hpv

private theorem stepPartial_uniq {n j2 l2 e2 z2 : Nat}
    (H : FinGraph n) (sc : SingleComp n) (rest : List (SingleComp n))
    (P : PartialCompPart H rest)
    (lift : CompRole P.j P.l P.e P.z -> CompRole j2 l2 e2 z2)
    (hdRole : Fin n -> CompRole j2 l2 e2 z2)
    (hlift_inj : forall a b, lift a = lift b -> a = b)
    (hlift_sing : forall a, isSingletonRole (lift a) -> isSingletonRole a)
    (hdisj_im : forall u r, Membership.mem (singleCompVerts sc) u -> Ne (hdRole u) (lift r))
    (hhd_uniq : forall r u v, Membership.mem (singleCompVerts sc) u ->
      Membership.mem (singleCompVerts sc) v -> isSingletonRole r ->
      hdRole u = r -> hdRole v = r -> u = v)
    (r : CompRole j2 l2 e2 z2) (u v : Fin n) (hs : isSingletonRole r)
    (hu : (if decide (Membership.mem (singleCompVerts sc) u) then some (hdRole u)
      else (P.role u).map lift) = some r)
    (hv : (if decide (Membership.mem (singleCompVerts sc) v) then some (hdRole v)
      else (P.role v).map lift) = some r) : u = v := by
  by_cases h1 : Membership.mem (singleCompVerts sc) u <;>
    by_cases h2 : Membership.mem (singleCompVerts sc) v
  . simp only [decide_eq_true h1, decide_eq_true h2, ite_true] at hu hv
    injection hu with e1; injection hv with e2; exact hhd_uniq r u v h1 h2 hs e1 e2
  . simp only [decide_eq_true h1, decide_eq_false h2, Bool.false_eq_true, ite_true, ite_false] at hu hv
    injection hu with e1
    cases hpv : P.role v with
    | none => rw [hpv] at hv; simp at hv
    | some rv0 =>
      rw [hpv] at hv; simp only [Option.map_some] at hv; injection hv with e2
      exact False.elim (hdisj_im u rv0 h1 (e1.trans e2.symm))
  . simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ite_true, ite_false] at hu hv
    injection hv with e2
    cases hpu : P.role u with
    | none => rw [hpu] at hu; simp at hu
    | some ru0 =>
      rw [hpu] at hu; simp only [Option.map_some] at hu; injection hu with e1
      exact False.elim (hdisj_im v ru0 h2 (e2.trans e1.symm))
  . simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ite_false] at hu hv
    cases hpu : P.role u with
    | none => rw [hpu] at hu; simp at hu
    | some ru0 =>
      cases hpv : P.role v with
      | none => rw [hpv] at hv; simp at hv
      | some rv0 =>
        rw [hpu] at hu; rw [hpv] at hv; simp only [Option.map_some] at hu hv
        injection hu with e1; injection hv with e2
        have heq : ru0 = rv0 := hlift_inj ru0 rv0 (e1.trans e2.symm)
        subst heq; rw [<- e1] at hs
        exact P.singleton_unique ru0 u v (hlift_sing ru0 hs) hpu hpv

private theorem buildPartialCompPart {n : Nat} (H : FinGraph n) :
    forall (scs : List (SingleComp n)),
    (forall sc, Membership.mem scs sc -> singleCompOk H sc) ->
    (forall i j : Fin scs.length, Ne i j ->
      forall v, Membership.mem (singleCompVerts scs[i.val]) v ->
        Not (Membership.mem (singleCompVerts scs[j.val]) v)) ->
    (forall i j : Fin scs.length, Ne i j ->
      forall u v, Membership.mem (singleCompVerts scs[i.val]) u ->
        Membership.mem (singleCompVerts scs[j.val]) v -> H.adj u v = false) ->
    Nonempty (PartialCompPart H scs)
  | [], _, _, _ =>
    Nonempty.intro {
      j := 0, l := 0, e := 0, z := 0
      role := fun _ => none
      dom_iff := fun _ => Iff.intro (fun h => let (Exists.intro _ he) := h; by cases he)
        (fun h => let (Exists.intro _ (And.intro hm _)) := h; False.elim (List.not_mem_nil hm))
      adj_spec := fun _ _ _ _ _ h _ => by cases h
      singleton_unique := fun _ _ _ _ h _ => by cases h
      cliqW := fun i => i.elim0, cliqW_inj := fun i => i.elim0, cliqW_role := fun i => i.elim0
      bipW := fun i => i.elim0, bipW_inj := fun i => i.elim0, bipW_role := fun i => i.elim0
      edgeW := fun i => i.elim0, edgeW_role := fun i => i.elim0
      isoW := fun i => i.elim0, isoW_role := fun i => i.elim0
    }
  | sc :: rest, hok, hdisj, hcross => by
    have hrest_ok : forall s, Membership.mem rest s -> singleCompOk H s :=
      fun s hs => hok s (List.mem_cons_of_mem _ hs)
    have hrest_disj : forall i j : Fin rest.length, Ne i j ->
        forall v, Membership.mem (singleCompVerts rest[i.val]) v ->
          Not (Membership.mem (singleCompVerts rest[j.val]) v) := by
      intro i j hij v
      exact hdisj i.succ j.succ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))) v
    have hrest_cross : forall i j : Fin rest.length, Ne i j ->
        forall u v, Membership.mem (singleCompVerts rest[i.val]) u ->
          Membership.mem (singleCompVerts rest[j.val]) v -> H.adj u v = false := by
      intro i j hij u v
      exact hcross i.succ j.succ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))) u v
    let (Nonempty.intro P) := buildPartialCompPart H rest hrest_ok hrest_disj hrest_cross
    have hhd_ok := hok sc List.mem_cons_self
    have hhd_disj : forall v, Membership.mem (singleCompVerts sc) v ->
        Not (exists s, Membership.mem rest s /\ Membership.mem (singleCompVerts s) v) := by
      intro v hv hex
      let (Exists.intro s (And.intro hs hvs)) := hex
      let (Exists.intro idx (Exists.intro hlt hget)) := List.getElem_of_mem hs
      have h1 := hdisj (Fin.mk 0 (Nat.zero_lt_succ _)) (Fin.mk (idx + 1) (Nat.succ_lt_succ hlt))
        (by intro h; have := congrArg Fin.val h; simp at this) v hv
      apply h1; dsimp only [List.getElem_cons_succ]; rw [hget]; exact hvs
    have hhd_cross : forall u v, Membership.mem (singleCompVerts sc) u ->
        (exists s, Membership.mem rest s /\ Membership.mem (singleCompVerts s) v) ->
        H.adj u v = false := by
      intro u v hu hex
      let (Exists.intro s (And.intro hs hvs)) := hex
      let (Exists.intro idx (Exists.intro hlt hget)) := List.getElem_of_mem hs
      have h1 := hcross (Fin.mk 0 (Nat.zero_lt_succ _)) (Fin.mk (idx + 1) (Nat.succ_lt_succ hlt))
        (by intro h; have := congrArg Fin.val h; simp at this) u v hu
      apply h1; dsimp only [List.getElem_cons_succ]; rw [hget]; exact hvs
    have hnot_hd_of_some : forall v r, P.role v = some r -> Not (Membership.mem (singleCompVerts sc) v) :=
      fun v r hr hmem => hhd_disj v hmem ((P.dom_iff v).mp (Exists.intro r hr))
    cases sc with
    | cliq vs a b c =>
      let sc0 := SingleComp.cliq vs a b c
      let hdR : Fin n -> CompRole (P.j + 1) P.l P.e P.z :=
        fun _ => CompRole.cliq (Fin.mk 0 (Nat.zero_lt_succ P.j))
      let role' : Fin n -> Option (CompRole (P.j + 1) P.l P.e P.z) := fun v =>
        if decide (Membership.mem (singleCompVerts sc0) v) then some (hdR v) else (P.role v).map liftCliq
      refine Nonempty.intro {
        j := P.j + 1, l := P.l, e := P.e, z := P.z, role := role'
        dom_iff := stepPartial_dom H sc0 rest P liftCliq hdR
        adj_spec := stepPartial_adj H sc0 rest P liftCliq hdR hhd_cross compRoleAdj_liftCliq
          (fun u v hu hv huv => hhd_ok.2.2.2.2.2.2 u v hu hv huv)
          (fun _ r _ => compRoleAdj_zero_cliq_lift r)
          (fun _ r _ => compRoleAdj_lift_zero_cliq r)
        singleton_unique := stepPartial_uniq H sc0 rest P liftCliq hdR
          (fun x y h => by cases x <;> cases y <;> simp [liftCliq] at h <;> subst h <;> rfl)
          (fun x hx => by cases x <;> exact hx)
          (fun _ r _ h => by cases r <;> simp [hdR, liftCliq] at h; exact fin_zero_ne_succ _ h)
          (fun r _ _ _ _ hs e1 _ => by rw [<- e1] at hs; exact False.elim hs)
        cliqW := fun i =>
          if h0 : i.val = 0 then fun k => match k.val with | 0 => a | 1 => b | _ => c
          else P.cliqW (Fin.mk (i.val - 1) (by omega))
        cliqW_inj := fun i x y hxy => by
          by_cases h0 : i.val = 0
          . simp only [h0, dite_true] at hxy
            match x, y with
            | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => rfl
            | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (hhd_ok.2.2.2.1 hxy)
            | Fin.mk 0 _, Fin.mk 2 _ => exact False.elim (hhd_ok.2.2.2.2.1 hxy)
            | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (hhd_ok.2.2.2.1 hxy.symm)
            | Fin.mk 1 _, Fin.mk 2 _ => exact False.elim (hhd_ok.2.2.2.2.2.1 hxy)
            | Fin.mk 2 _, Fin.mk 0 _ => exact False.elim (hhd_ok.2.2.2.2.1 hxy.symm)
            | Fin.mk 2 _, Fin.mk 1 _ => exact False.elim (hhd_ok.2.2.2.2.2.1 hxy.symm)
          . simp only [h0, dite_false] at hxy; exact P.cliqW_inj _ _ _ hxy
        cliqW_role := fun i k => by
          by_cases h0 : i.val = 0
          . have hi0 : i = Fin.mk 0 (Nat.zero_lt_succ P.j) := Fin.ext h0
            simp only [h0, dite_true, role', hdR, sc0, singleCompVerts]
            match k with
            | Fin.mk 0 _ => dsimp only; simp only [decide_eq_true hhd_ok.1, ite_true, hi0]
            | Fin.mk 1 _ => dsimp only; simp only [decide_eq_true hhd_ok.2.1, ite_true, hi0]
            | Fin.mk 2 _ => dsimp only; simp only [decide_eq_true hhd_ok.2.2.1, ite_true, hi0]
          . simp only [h0, dite_false, role']
            have hr := P.cliqW_role (Fin.mk (i.val - 1) (by omega)) k
            rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]
            have his : (Fin.mk (i.val - 1) (by omega) : Fin P.j).succ = i :=
              Fin.ext (by dsimp only [Fin.succ]; omega)
            simp [liftCliq, his]
        bipW := P.bipW, bipW_inj := P.bipW_inj
        bipW_role := fun i => by
          have hr := P.bipW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2.1),
              decide_eq_false (hnot_hd_of_some _ _ hr.2.2), hr.1, hr.2.1, hr.2.2]
          exact And.intro rfl (And.intro rfl rfl)
        edgeW := P.edgeW
        edgeW_role := fun i => by
          have hr := P.edgeW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2), hr.1, hr.2]
          exact And.intro rfl rfl
        isoW := P.isoW
        isoW_role := fun i => by
          have hr := P.isoW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]; rfl
      }
    | bip vs W l0 r0 l1 =>
      let sc0 := SingleComp.bip vs W l0 r0 l1
      let hdR : Fin n -> CompRole P.j (P.l + 1) P.e P.z := fun v =>
        if W v then CompRole.bipR (Fin.mk 0 (Nat.zero_lt_succ P.l))
        else CompRole.bipL (Fin.mk 0 (Nat.zero_lt_succ P.l))
      let role' : Fin n -> Option (CompRole P.j (P.l + 1) P.e P.z) := fun v =>
        if decide (Membership.mem (singleCompVerts sc0) v) then some (hdR v) else (P.role v).map liftBip
      refine Nonempty.intro {
        j := P.j, l := P.l + 1, e := P.e, z := P.z, role := role'
        dom_iff := stepPartial_dom H sc0 rest P liftBip hdR
        adj_spec := stepPartial_adj H sc0 rest P liftBip hdR hhd_cross compRoleAdj_liftBip
          (fun u v hu hv _ => by rw [hhd_ok.2.2.2.2.2.2.2 u v hu hv]; dsimp only [hdR]; cases W u <;> cases W v <;> rfl)
          (fun u r _ => compRoleAdj_zero_bip_lift (W u) r)
          (fun u r _ => compRoleAdj_lift_zero_bip (W u) r)
        singleton_unique := stepPartial_uniq H sc0 rest P liftBip hdR
          (fun x y h => by cases x <;> cases y <;> simp [liftBip] at h <;> subst h <;> rfl)
          (fun x hx => by cases x <;> exact hx)
          (fun u r _ h => by
            dsimp only [hdR] at h; cases hWu : W u <;> rw [hWu] at h <;> cases r <;> simp [liftBip] at h
            . exact fin_zero_ne_succ _ h
            . exact fin_zero_ne_succ _ h)
          (fun r u _ _ _ hs e1 _ => by
            rw [<- e1] at hs; dsimp only [hdR] at hs; cases hW : W u <;> rw [hW] at hs <;> exact False.elim hs)
        cliqW := P.cliqW, cliqW_inj := P.cliqW_inj
        cliqW_role := fun i k => by
          have hr := P.cliqW_role i k; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]; rfl
        bipW := fun i =>
          if h0 : i.val = 0 then fun k => match k.val with | 0 => l0 | 1 => r0 | _ => l1
          else P.bipW (Fin.mk (i.val - 1) (by omega))
        bipW_inj := fun i x y hxy => by
          by_cases h0 : i.val = 0
          . simp only [h0, dite_true] at hxy
            have hlr0 : Ne l0 r0 := fun h => by
              have := hhd_ok.2.2.2.2.1.symm.trans ((congrArg W h).trans hhd_ok.2.2.2.2.2.1)
              exact Bool.noConfusion this
            have hlr1 : Ne l1 r0 := fun h => by
              have := hhd_ok.2.2.2.2.2.2.1.symm.trans ((congrArg W h).trans hhd_ok.2.2.2.2.2.1)
              exact Bool.noConfusion this
            match x, y with
            | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => rfl
            | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (hlr0 hxy)
            | Fin.mk 0 _, Fin.mk 2 _ => exact False.elim (hhd_ok.2.2.2.1 hxy)
            | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (hlr0 hxy.symm)
            | Fin.mk 1 _, Fin.mk 2 _ => exact False.elim (hlr1 hxy.symm)
            | Fin.mk 2 _, Fin.mk 0 _ => exact False.elim (hhd_ok.2.2.2.1 hxy.symm)
            | Fin.mk 2 _, Fin.mk 1 _ => exact False.elim (hlr1 hxy)
          . simp only [h0, dite_false] at hxy; exact P.bipW_inj _ _ _ hxy
        bipW_role := fun i => by
          by_cases h0 : i.val = 0
          . have hi0 : i = Fin.mk 0 (Nat.zero_lt_succ P.l) := Fin.ext h0
            subst hi0
            simp [role', hdR, sc0, singleCompVerts, hhd_ok.1, hhd_ok.2.1, hhd_ok.2.2.1,
              hhd_ok.2.2.2.2.1, hhd_ok.2.2.2.2.2.1, hhd_ok.2.2.2.2.2.2.1]
          . simp only [h0, dite_false, role']
            have hr := P.bipW_role (Fin.mk (i.val - 1) (by omega))
            have his : (Fin.mk (i.val - 1) (by omega) : Fin P.l).succ = i :=
              Fin.ext (by dsimp only [Fin.succ]; omega)
            rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2.1),
                decide_eq_false (hnot_hd_of_some _ _ hr.2.2), hr.1, hr.2.1, hr.2.2]
            simp [liftBip, his]
        edgeW := P.edgeW
        edgeW_role := fun i => by
          have hr := P.edgeW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2), hr.1, hr.2]
          exact And.intro rfl rfl
        isoW := P.isoW
        isoW_role := fun i => by
          have hr := P.isoW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]; rfl
      }
    | edge u0 v0 =>
      let sc0 := SingleComp.edge u0 v0
      let hdR : Fin n -> CompRole P.j P.l (P.e + 1) P.z := fun v =>
        if v == u0 then CompRole.edgeL (Fin.mk 0 (Nat.zero_lt_succ P.e))
        else CompRole.edgeR (Fin.mk 0 (Nat.zero_lt_succ P.e))
      let role' : Fin n -> Option (CompRole P.j P.l (P.e + 1) P.z) := fun v =>
        if decide (Membership.mem (singleCompVerts sc0) v) then some (hdR v) else (P.role v).map liftEdge
      refine Nonempty.intro {
        j := P.j, l := P.l, e := P.e + 1, z := P.z, role := role'
        dom_iff := stepPartial_dom H sc0 rest P liftEdge hdR
        adj_spec := stepPartial_adj H sc0 rest P liftEdge hdR hhd_cross compRoleAdj_liftEdge
          (fun u v hu hv huv => by
            rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
            . exact False.elim (huv rfl)
            . rw [List.mem_singleton.mp hv']; dsimp only [hdR]
              simp only [beq_self_eq_true, beq_false_of_ne hhd_ok.1.symm, Bool.false_eq_true, ite_true, ite_false]
              exact hhd_ok.2
            . rw [List.mem_singleton.mp hu']; dsimp only [hdR]
              simp only [beq_self_eq_true, beq_false_of_ne hhd_ok.1.symm, Bool.false_eq_true, ite_true, ite_false]
              rw [H.symm]; exact hhd_ok.2
            . exact False.elim (huv ((List.mem_singleton.mp hu').trans (List.mem_singleton.mp hv').symm)))
          (fun u r _ => by
            dsimp only [hdR]; cases u == u0
            . exact compRoleAdj_zero_edge_lift true r
            . exact compRoleAdj_zero_edge_lift false r)
          (fun u r _ => by
            dsimp only [hdR]; cases u == u0
            . exact compRoleAdj_lift_zero_edge true r
            . exact compRoleAdj_lift_zero_edge false r)
        singleton_unique := stepPartial_uniq H sc0 rest P liftEdge hdR
          (fun x y h => by cases x <;> cases y <;> simp [liftEdge] at h <;> subst h <;> rfl)
          (fun x hx => by cases x <;> exact hx)
          (fun u r _ h => by
            dsimp only [hdR] at h; cases hb : u == u0 <;> rw [hb] at h <;> cases r <;> simp [liftEdge] at h
            . exact fin_zero_ne_succ _ h
            . exact fin_zero_ne_succ _ h)
          (fun _ u v hu hv _ e1 e2 => by
            have heq := e1.trans e2.symm
            have hne_vu : (v0 == u0) = false := beq_false_of_ne hhd_ok.1.symm
            rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
            . rfl
            . rw [List.mem_singleton.mp hv'] at heq
              dsimp only [hdR] at heq; rw [beq_self_eq_true, hne_vu] at heq; simp at heq
            . rw [List.mem_singleton.mp hu'] at heq
              dsimp only [hdR] at heq; rw [beq_self_eq_true, hne_vu] at heq; simp at heq
            . exact (List.mem_singleton.mp hu').trans (List.mem_singleton.mp hv').symm)
        cliqW := P.cliqW, cliqW_inj := P.cliqW_inj
        cliqW_role := fun i k => by
          have hr := P.cliqW_role i k; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]; rfl
        bipW := P.bipW, bipW_inj := P.bipW_inj
        bipW_role := fun i => by
          have hr := P.bipW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2.1),
              decide_eq_false (hnot_hd_of_some _ _ hr.2.2), hr.1, hr.2.1, hr.2.2]
          exact And.intro rfl (And.intro rfl rfl)
        edgeW := fun i => if h0 : i.val = 0 then (u0, v0) else P.edgeW (Fin.mk (i.val - 1) (by omega))
        edgeW_role := fun i => by
          by_cases h0 : i.val = 0
          . have hi0 : i = Fin.mk 0 (Nat.zero_lt_succ P.e) := Fin.ext h0
            subst hi0
            simp [role', hdR, sc0, singleCompVerts, hhd_ok.1.symm]
          . simp only [h0, dite_false, role']
            have hr := P.edgeW_role (Fin.mk (i.val - 1) (by omega))
            have his : (Fin.mk (i.val - 1) (by omega) : Fin P.e).succ = i :=
              Fin.ext (by dsimp only [Fin.succ]; omega)
            rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2),
                hr.1, hr.2]
            simp [liftEdge, his]
        isoW := P.isoW
        isoW_role := fun i => by
          have hr := P.isoW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]; rfl
      }
    | iso u0 =>
      let sc0 := SingleComp.iso u0
      let hdR : Fin n -> CompRole P.j P.l P.e (P.z + 1) :=
        fun _ => CompRole.iso (Fin.mk 0 (Nat.zero_lt_succ P.z))
      let role' : Fin n -> Option (CompRole P.j P.l P.e (P.z + 1)) := fun v =>
        if decide (Membership.mem (singleCompVerts sc0) v) then some (hdR v) else (P.role v).map liftIso
      refine Nonempty.intro {
        j := P.j, l := P.l, e := P.e, z := P.z + 1, role := role'
        dom_iff := stepPartial_dom H sc0 rest P liftIso hdR
        adj_spec := stepPartial_adj H sc0 rest P liftIso hdR hhd_cross compRoleAdj_liftIso
          (fun u v hu hv huv =>
            False.elim (huv ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)))
          (fun _ _ _ => rfl)
          (fun _ r _ => by cases r <;> rfl)
        singleton_unique := stepPartial_uniq H sc0 rest P liftIso hdR
          (fun x y h => by cases x <;> cases y <;> simp [liftIso] at h <;> subst h <;> rfl)
          (fun x hx => by cases x <;> exact hx)
          (fun _ r _ h => by cases r <;> simp [hdR, liftIso] at h; exact fin_zero_ne_succ _ h)
          (fun _ u v hu hv _ _ _ => (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)
        cliqW := P.cliqW, cliqW_inj := P.cliqW_inj
        cliqW_role := fun i k => by
          have hr := P.cliqW_role i k; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]; rfl
        bipW := P.bipW, bipW_inj := P.bipW_inj
        bipW_role := fun i => by
          have hr := P.bipW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2.1),
              decide_eq_false (hnot_hd_of_some _ _ hr.2.2), hr.1, hr.2.1, hr.2.2]
          exact And.intro rfl (And.intro rfl rfl)
        edgeW := P.edgeW
        edgeW_role := fun i => by
          have hr := P.edgeW_role i; dsimp only [role']
          rw [decide_eq_false (hnot_hd_of_some _ _ hr.1), decide_eq_false (hnot_hd_of_some _ _ hr.2), hr.1, hr.2]
          exact And.intro rfl rfl
        isoW := fun i => if h0 : i.val = 0 then u0 else P.isoW (Fin.mk (i.val - 1) (by omega))
        isoW_role := fun i => by
          by_cases h0 : i.val = 0
          . have hi0 : i = Fin.mk 0 (Nat.zero_lt_succ P.z) := Fin.ext h0
            subst hi0
            simp [role', hdR, sc0, singleCompVerts]
          . simp only [h0, dite_false, role']
            have hr := P.isoW_role (Fin.mk (i.val - 1) (by omega))
            have his : (Fin.mk (i.val - 1) (by omega) : Fin P.z).succ = i :=
              Fin.ext (by dsimp only [Fin.succ]; omega)
            rw [decide_eq_false (hnot_hd_of_some _ _ hr), hr]; simp [liftIso, his]
      }

/-- Every `(P_4, paw, diamond)`-free graph admits a four-way `CompPartition`. -/
theorem prop7_compPartition {n : Nat} (H : FinGraph n)
    (hp4 : IsFree (pathGraph 4) H) (hpaw : IsFree pawGraph H) (hdia : IsFree diamondGraph H) :
    Nonempty (CompPartition H) := by
  let cs := dedupComps H.toCGraph.components
  have hspec := CGraph.components_spec H.toCGraph
  have hcs_prop : forall K, Membership.mem cs K ->
      CGraph.IsConnected K /\
      (forall u, Membership.mem K.verts u -> forall v, H.adj u v = true -> Membership.mem K.verts v) /\
      (forall u v, K.adj u v = H.adj u v) := by
    intro K hK
    have hK0 := hspec.1 K (mem_dedupComps_subset _ K hK)
    exact And.intro hK0.1 (And.intro (fun u hu v huv => hK0.2.2.1 u hu v (List.mem_finRange v) huv) hK0.2.2.2)
  have hcs_disj : forall (i j : Fin cs.length), Ne i j ->
      forall v, Membership.mem (cs[i.val]).verts v -> Not (Membership.mem (cs[j.val]).verts v) := by
    intro i j hij v hvi hvj
    have h1 := mem_dedupComps_subset _ _ (List.getElem_mem i.isLt)
    have h2 := mem_dedupComps_subset _ _ (List.getElem_mem j.isLt)
    rcases hspec.2.2 _ _ h1 h2 with hveq | hdisj
    . have hnd := nodup_verts_dedupComps H.toCGraph.components
      have hidx : i.val = j.val := nodup_getElem_inj hnd (by simp; exact i.isLt) (by simp; exact j.isLt)
        (by simp only [List.getElem_map]; exact hveq)
      exact hij (Fin.ext hidx)
    . exact hdisj v hvi hvj
  let scs : List (SingleComp n) := (List.finRange cs.length).map fun i =>
    Classical.choose (classify_single_comp H hp4 hpaw hdia (cs[i.val])
      (hcs_prop _ (List.getElem_mem i.isLt)).1 (hcs_prop _ (List.getElem_mem i.isLt)).2.2)
  have hscs_len : scs.length = cs.length := by simp [scs]
  have hscs_spec : forall i : Fin cs.length,
      singleCompVerts (scs[i.val]'(by rw [hscs_len]; exact i.isLt)) = (cs[i.val]).verts /\
      singleCompOk H (scs[i.val]'(by rw [hscs_len]; exact i.isLt)) := by
    intro i
    have hget : scs[i.val]'(by rw [hscs_len]; exact i.isLt) =
        Classical.choose (classify_single_comp H hp4 hpaw hdia (cs[i.val])
          (hcs_prop _ (List.getElem_mem i.isLt)).1 (hcs_prop _ (List.getElem_mem i.isLt)).2.2) := by
      dsimp only [scs]; rw [List.getElem_map]; simp
    rw [hget]
    exact Classical.choose_spec (classify_single_comp H hp4 hpaw hdia (cs[i.val])
      (hcs_prop _ (List.getElem_mem i.isLt)).1 (hcs_prop _ (List.getElem_mem i.isLt)).2.2)
  have hscs_ok : forall sc, Membership.mem scs sc -> singleCompOk H sc := by
    intro sc hsc
    let (Exists.intro idx (Exists.intro hlt hget)) := List.getElem_of_mem hsc
    rw [<- hget]; exact (hscs_spec (Fin.mk idx (by rw [<- hscs_len]; exact hlt))).2
  have hscs_disj : forall i j : Fin scs.length, Ne i j ->
      forall v, Membership.mem (singleCompVerts scs[i.val]) v ->
        Not (Membership.mem (singleCompVerts scs[j.val]) v) := by
    intro i j hij v
    let i' : Fin cs.length := Fin.mk i.val (by rw [<- hscs_len]; exact i.isLt)
    let j' : Fin cs.length := Fin.mk j.val (by rw [<- hscs_len]; exact j.isLt)
    rw [(hscs_spec i').1, (hscs_spec j').1]
    exact hcs_disj i' j' (fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv))) v
  have hscs_cross : forall i j : Fin scs.length, Ne i j ->
      forall u v, Membership.mem (singleCompVerts scs[i.val]) u ->
        Membership.mem (singleCompVerts scs[j.val]) v -> H.adj u v = false := by
    intro i j hij u v hu hv
    let i' : Fin cs.length := Fin.mk i.val (by rw [<- hscs_len]; exact i.isLt)
    let j' : Fin cs.length := Fin.mk j.val (by rw [<- hscs_len]; exact j.isLt)
    rw [(hscs_spec i').1] at hu; rw [(hscs_spec j').1] at hv
    cases hadj : H.adj u v with
    | false => rfl
    | true =>
      have hv_in_i := (hcs_prop _ (List.getElem_mem i'.isLt)).2.1 u hu v hadj
      have hne' : Ne i' j' := fun h => by
        have hv : i'.val = j'.val := congrArg Fin.val h
        exact hij (Fin.ext hv)
      exact False.elim (hcs_disj i' j' hne' v hv_in_i hv)
  let (Nonempty.intro P) := buildPartialCompPart H scs hscs_ok hscs_disj hscs_cross
  have hcover : forall v : Fin n, exists r, P.role v = some r := by
    intro v
    apply (P.dom_iff v).mpr
    let (Exists.intro K (And.intro hK hvK)) := hspec.2.1 v (List.mem_finRange v)
    let (Exists.intro K' (And.intro hK' hveq)) := exists_same_verts_dedupComps _ K hK
    let (Exists.intro idx (Exists.intro hlt hget)) := List.getElem_of_mem hK'
    refine Exists.intro (scs[idx]'(by rw [hscs_len]; exact hlt))
      (And.intro (List.getElem_mem _) ?_)
    rw [(hscs_spec (Fin.mk idx hlt)).1, hget, hveq]; exact hvK
  let roleTotal : Fin n -> CompRole P.j P.l P.e P.z := fun v => Classical.choose (hcover v)
  have hrole_eq : forall v : Fin n, P.role v = some (roleTotal v) := fun v => Classical.choose_spec (hcover v)
  have hrole_inj : forall v r, P.role v = some r -> roleTotal v = r := fun v r hr => by
    have h1 := (hrole_eq v).symm.trans hr; injection h1
  exact Nonempty.intro {
    j := P.j, l := P.l, e := P.e, z := P.z
    role := roleTotal
    adj_spec := fun u v huv => P.adj_spec u v (roleTotal u) (roleTotal v) huv (hrole_eq u) (hrole_eq v)
    edgeL_unique := fun i u v hu hv =>
      P.singleton_unique (CompRole.edgeL i) u v True.intro (by rw [hrole_eq, hu]) (by rw [hrole_eq, hv])
    edgeR_unique := fun i u v hu hv =>
      P.singleton_unique (CompRole.edgeR i) u v True.intro (by rw [hrole_eq, hu]) (by rw [hrole_eq, hv])
    iso_unique := fun i u v hu hv =>
      P.singleton_unique (CompRole.iso i) u v True.intro (by rw [hrole_eq, hu]) (by rw [hrole_eq, hv])
    cliqW := P.cliqW
    cliqW_inj := P.cliqW_inj
    cliqW_role := fun i a => hrole_inj _ _ (P.cliqW_role i a)
    bipW := P.bipW
    bipW_inj := P.bipW_inj
    bipW_role := fun i =>
      And.intro (hrole_inj _ _ (P.bipW_role i).1)
        (And.intro (hrole_inj _ _ (P.bipW_role i).2.1) (hrole_inj _ _ (P.bipW_role i).2.2))
    edgeW := P.edgeW
    edgeW_role := fun i => And.intro (hrole_inj _ _ (P.edgeW_role i).1) (hrole_inj _ _ (P.edgeW_role i).2)
    isoW := P.isoW
    isoW_role := fun i => hrole_inj _ _ (P.isoW_role i)
  }

private theorem compPartition_alloc_core {n t k : Nat} {H : FinGraph n} (P : CompPartition H)
    (ec : Nat) (hec : ec <= P.e) (ht0 : P.j + ec <= t) (hk0 : P.l + (P.e - ec) <= k)
    (isoMap : Fin P.z -> DecompRole t k)
    (hiso_nodom : forall i, Ne (isoMap i) DecompRole.dom)
    (hiso_adj_cliq : forall i (c : Fin t), c.val < P.j + ec ->
      decompAdj (isoMap i) (DecompRole.clique c) = false)
    (hiso_adj_bipL : forall i (b : Fin k), b.val < P.l + (P.e - ec) ->
      decompAdj (isoMap i) (DecompRole.bipL b) = false)
    (hiso_adj_bipR : forall i (b : Fin k), b.val < P.l + (P.e - ec) ->
      decompAdj (isoMap i) (DecompRole.bipR b) = false)
    (hiso_adj_iso : forall i1 i2, Ne i1 i2 -> decompAdj (isoMap i1) (isoMap i2) = false) :
    HasUnionDecomp H t k := by
  let mapR : CompRole P.j P.l P.e P.z -> DecompRole t k
    | .cliq i => DecompRole.clique (Fin.mk i.val (by omega))
    | .bipL i => DecompRole.bipL (Fin.mk i.val (by omega))
    | .bipR i => DecompRole.bipR (Fin.mk i.val (by omega))
    | .edgeL i =>
      if h : i.val < ec then DecompRole.clique (Fin.mk (P.j + i.val) (by omega))
      else DecompRole.bipL (Fin.mk (P.l + (i.val - ec)) (by omega))
    | .edgeR i =>
      if h : i.val < ec then DecompRole.clique (Fin.mk (P.j + i.val) (by omega))
      else DecompRole.bipR (Fin.mk (P.l + (i.val - ec)) (by omega))
    | .iso i => isoMap i
  refine Exists.intro (fun v => mapR (P.role v)) (And.intro ?_ (fun u v huv => ?_))
  . intro v
    cases hr : P.role v with
    | cliq _ | bipL _ | bipR _ => dsimp only; rw [hr]; intro h; cases h
    | edgeL i => dsimp only; rw [hr]; dsimp only [mapR]; by_cases h : i.val < ec <;> simp [h]
    | edgeR i => dsimp only; rw [hr]; dsimp only [mapR]; by_cases h : i.val < ec <;> simp [h]
    | iso i => dsimp only; rw [hr]; exact hiso_nodom i
  . rw [P.adj_spec u v huv]
    have fin_neq : forall {m : Nat} {a b : Nat} (ha : a < m) (hb : b < m), Ne a b ->
        ((Fin.mk a ha : Fin m) == Fin.mk b hb) = false :=
      fun ha hb hab => beq_false_of_ne (fun heq => hab (congrArg Fin.val heq))
    have fin_same : forall {m1 m2 : Nat} (i1 i2 : Fin m1) (h1 : i1.val < m2) (h2 : i2.val < m2),
        (i1 == i2) = ((Fin.mk i1.val h1 : Fin m2) == Fin.mk i2.val h2) := by
      intro m1 m2 i1 i2 h1 h2
      by_cases h : i1 = i2
      . subst h; simp
      . exact (beq_false_of_ne h).trans (fin_neq h1 h2 (fun heq => h (Fin.ext heq))).symm
    have fin_shift : forall {m1 m2 s : Nat} (i1 i2 : Fin m1)
        (h1 : s + i1.val < m2) (h2 : s + i2.val < m2),
        (i1 == i2) = ((Fin.mk (s + i1.val) h1 : Fin m2) == Fin.mk (s + i2.val) h2) := by
      intro m1 m2 s i1 i2 h1 h2
      by_cases h : i1 = i2
      . subst h; simp
      . exact (beq_false_of_ne h).trans (fin_neq h1 h2 (fun heq => h (Fin.ext (by omega)))).symm
    have fin_sub : forall {m1 m2 s c : Nat} (i1 i2 : Fin m1)
        (hc1 : Not (i1.val < c)) (hc2 : Not (i2.val < c))
        (h1 : s + (i1.val - c) < m2) (h2 : s + (i2.val - c) < m2),
        (i1 == i2) = ((Fin.mk (s + (i1.val - c)) h1 : Fin m2) == Fin.mk (s + (i2.val - c)) h2) := by
      intro m1 m2 s c i1 i2 hc1 hc2 h1 h2
      by_cases h : i1 = i2
      . subst h; simp
      . exact (beq_false_of_ne h).trans (fin_neq h1 h2 (fun heq => h (Fin.ext (by omega)))).symm
    dsimp only
    cases hu : P.role u <;> cases hv : P.role v <;>
      dsimp only [mapR, compRoleAdj] <;> try rfl
    all_goals first
      | exact fin_same _ _ _ _
      | (rename_i i1 i2
         have hne : Ne i1 i2 := fun heq => huv (P.iso_unique i1 u v hu (by rw [heq]; exact hv))
         exact (hiso_adj_iso i1 i2 hne).symm)
      | (rw [decompAdj_symm]; exact (hiso_adj_cliq _ (Fin.mk _ (by omega)) (by dsimp only; omega)).symm)
      | (rw [decompAdj_symm]; exact (hiso_adj_bipL _ (Fin.mk _ (by omega)) (by dsimp only; omega)).symm)
      | (rw [decompAdj_symm]; exact (hiso_adj_bipR _ (Fin.mk _ (by omega)) (by dsimp only; omega)).symm)
      | exact (hiso_adj_cliq _ (Fin.mk _ (by omega)) (by dsimp only; omega)).symm
      | exact (hiso_adj_bipL _ (Fin.mk _ (by omega)) (by dsimp only; omega)).symm
      | exact (hiso_adj_bipR _ (Fin.mk _ (by omega)) (by dsimp only; omega)).symm
      | (rename_i i1 i2; by_cases h2 : i2.val < ec <;> simp only [h2, dite_true, dite_false] <;>
         first
           | (simp only [decompAdj]; done)
           | (simp only [decompAdj]; exact (fin_neq _ _ (by omega)).symm)
           | exact (hiso_adj_cliq i1 _ (by dsimp only; omega)).symm
           | exact (hiso_adj_bipL i1 _ (by dsimp only; omega)).symm
           | exact (hiso_adj_bipR i1 _ (by dsimp only; omega)).symm)
      | (rename_i i1 i2; by_cases h1 : i1.val < ec <;> simp only [h1, dite_true, dite_false] <;>
         first
           | (simp only [decompAdj]; done)
           | (simp only [decompAdj]; exact (fin_neq _ _ (by omega)).symm)
           | (rw [decompAdj_symm]; exact (hiso_adj_cliq i2 _ (by dsimp only; omega)).symm)
           | (rw [decompAdj_symm]; exact (hiso_adj_bipL i2 _ (by dsimp only; omega)).symm)
           | (rw [decompAdj_symm]; exact (hiso_adj_bipR i2 _ (by dsimp only; omega)).symm))
      | (rename_i i1 i2; by_cases h1 : i1.val < ec <;> by_cases h2 : i2.val < ec <;>
         simp only [h1, h2, dite_true, dite_false, decompAdj]
         all_goals first
           | exact fin_shift i1 i2 _ _
           | exact fin_sub i1 i2 h1 h2 _ _
           | exact beq_false_of_ne (fun h => h2 (by rw [<- h]; exact h1))
           | exact beq_false_of_ne (fun h => h1 (by rw [h]; exact h2))
           | (have hne : Ne i1 i2 := fun heq => huv (P.edgeL_unique i1 u v hu (by rw [heq]; exact hv))
              exact (fin_neq _ _ (fun h => hne (Fin.ext (by omega)))).symm)
           | (have hne : Ne i1 i2 := fun heq => huv (P.edgeR_unique i1 u v hu (by rw [heq]; exact hv))
              exact (fin_neq _ _ (fun h => hne (Fin.ext (by omega)))).symm))

/-- Allocation Pattern 1: place all isolates into one dedicated bipartite slot (when `z > 0`),
`ec` single edges into clique slots, and `e - ec` single edges into bipartite slots. -/
theorem compPartition_alloc_iso_to_bip {n t k : Nat} {H : FinGraph n} (P : CompPartition H)
    (ec : Nat) (hec : ec <= P.e)
    (ht : P.j + ec <= t)
    (hk : P.l + (P.e - ec) + (if P.z = 0 then 0 else 1) <= k) :
    HasUnionDecomp H t k :=
  compPartition_alloc_core P ec hec ht (by omega)
    (fun i => DecompRole.bipL (Fin.mk (P.l + (P.e - ec)) (by
      have hz : Not (P.z = 0) := by have := i.isLt; omega
      simp [hz] at hk; omega)))
    (fun _ h => by cases h)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ b hb => beq_false_of_ne (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega))
    (fun _ _ _ => rfl)

/-- Allocation Pattern 2: place each isolated vertex into its own clique slot,
`ec` single edges into clique slots, and `e - ec` single edges into bipartite slots. -/
theorem compPartition_alloc_iso_to_clique {n t k : Nat} {H : FinGraph n} (P : CompPartition H)
    (ec : Nat) (hec : ec <= P.e)
    (ht : P.j + ec + P.z <= t)
    (hk : P.l + (P.e - ec) <= k) :
    HasUnionDecomp H t k :=
  compPartition_alloc_core P ec hec (by omega) hk
    (fun i => DecompRole.clique (Fin.mk (P.j + ec + i.val) (by omega)))
    (fun _ h => by cases h)
    (fun i c hc => beq_false_of_ne (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega))
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun i1 i2 hne => beq_false_of_ne (fun heq => hne (Fin.ext (by
      have := congrArg Fin.val heq; dsimp only at this; omega))))

/-- **Proposition 7 (Inline `[1]`):** A graph `H` can be expressed as the disjoint union of
complete graphs and complete bipartite graphs iff `H` is `(P_4, paw, diamond)`-free. -/
theorem prop7_iff {n : Nat} (H : FinGraph n) :
    (exists t k : Nat, HasUnionDecomp H t k) <->
    (IsFree (pathGraph 4) H /\ IsFree pawGraph H /\ IsFree diamondGraph H) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . let (Exists.intro _ (Exists.intro _ hu)) := h; exact prop7_fwd hu
  . let (Nonempty.intro P) := prop7_compPartition H h.1 h.2.1 h.2.2
    exact Exists.intro (P.j + P.e + P.z) (Exists.intro P.l
      (compPartition_alloc_iso_to_clique P P.e (Nat.le_refl _) (Nat.le_refl _) (by omega)))

/-- Component identifier type of a `CompPartition H`. -/
abbrev CompId {n : Nat} {H : FinGraph n} (P : CompPartition H) :=
  Sum (Sum (Fin P.j) (Fin P.l)) (Sum (Fin P.e) (Fin P.z))

/-- An induced embedding of `F` into `H` via injective `f` preserving adjacency (`map_adj`)
whose image vertices all belong to components listed in `used` (`mem_used`). -/
structure CompEmbed {n m : Nat} {H : FinGraph n} (P : CompPartition H)
    (F : FinGraph m) (used : List (CompId P)) where
  f : Fin m -> Fin n
  inj : forall i j, f i = f j -> i = j
  map_adj : forall i j, F.adj i j = H.adj (f i) (f j)
  mem_used : forall i, Membership.mem used (compRoleId (P.role (f i)))

/-- Forget component tracking to obtain `HasInducedSubgraph H F`. -/
theorem compEmbed_hasInduced {n m : Nat} {H : FinGraph n} {P : CompPartition H}
    {F : FinGraph m} {used : List (CompId P)} (e : CompEmbed P F used) :
    HasInducedSubgraph H F :=
  Exists.intro e.f (And.intro e.inj e.map_adj)

private theorem compRoleAdj_false_of_id_ne {j l e z : Nat} {a b : CompRole j l e z}
    (h : Ne (compRoleId a) (compRoleId b)) : compRoleAdj a b = false := by
  cases a <;> cases b <;> dsimp only [compRoleId, compRoleAdj] at h |- <;> try rfl
  all_goals exact beq_false_of_ne (fun heq => h (by rw [heq]))

/-- Combine two `CompEmbed`s with disjoint component lists into an embedding of `F1.union F2`. -/
def compEmbed_union {n m1 m2 : Nat} {H : FinGraph n} {P : CompPartition H}
    {F1 : FinGraph m1} {F2 : FinGraph m2} {u1 u2 : List (CompId P)}
    (e1 : CompEmbed P F1 u1) (e2 : CompEmbed P F2 u2)
    (hdisj : forall c, Membership.mem u1 c -> Not (Membership.mem u2 c)) :
    CompEmbed P (F1.union F2) (u1 ++ u2) where
  f i := if h : i.val < m1 then e1.f (Fin.mk i.val h) else e2.f (Fin.mk (i.val - m1) (by omega))
  inj i j hij := by
    by_cases hi : i.val < m1 <;> by_cases hj : j.val < m1
    . simp only [hi, hj, dite_true] at hij
      have hv := congrArg Fin.val (e1.inj _ _ hij); exact Fin.ext hv
    . simp only [hi, hj, dite_true, dite_false] at hij
      have hm1 := e1.mem_used (Fin.mk i.val hi)
      rw [hij] at hm1; exact False.elim (hdisj _ hm1 (e2.mem_used _))
    . simp only [hi, hj, dite_true, dite_false] at hij
      have hm1 := e1.mem_used (Fin.mk j.val hj)
      rw [<- hij] at hm1; exact False.elim (hdisj _ hm1 (e2.mem_used _))
    . simp only [hi, hj, dite_false] at hij
      have hv := congrArg Fin.val (e2.inj _ _ hij); dsimp only at hv; exact Fin.ext (by omega)
  map_adj i j := by
    dsimp only [FinGraph.union]
    by_cases hi : i.val < m1 <;> by_cases hj : j.val < m1
    . simp only [hi, hj, dite_true]; exact e1.map_adj _ _
    . simp only [hi, hj, dite_true, dite_false]
      have hne_id : Ne (compRoleId (P.role (e1.f (Fin.mk i.val hi))))
          (compRoleId (P.role (e2.f (Fin.mk (j.val - m1) (by omega))))) :=
        fun h => hdisj _ (e1.mem_used _) (by rw [h]; exact e2.mem_used _)
      have hne : Ne (e1.f (Fin.mk i.val hi)) (e2.f (Fin.mk (j.val - m1) (by omega))) :=
        fun h => hne_id (congrArg (fun x => compRoleId (P.role x)) h)
      rw [P.adj_spec _ _ hne, compRoleAdj_false_of_id_ne hne_id]
    . simp only [hi, hj, dite_true, dite_false]
      have hne_id : Ne (compRoleId (P.role (e2.f (Fin.mk (i.val - m1) (by omega)))))
          (compRoleId (P.role (e1.f (Fin.mk j.val hj)))) :=
        fun h => hdisj _ (e1.mem_used _) (by rw [<- h]; exact e2.mem_used _)
      have hne : Ne (e2.f (Fin.mk (i.val - m1) (by omega))) (e1.f (Fin.mk j.val hj)) :=
        fun h => hne_id (congrArg (fun x => compRoleId (P.role x)) h)
      rw [P.adj_spec _ _ hne, compRoleAdj_false_of_id_ne hne_id]
    . simp only [hi, hj, dite_false]; exact e2.map_adj _ _
  mem_used i := by
    by_cases hi : i.val < m1
    . simp only [hi, dite_true]; exact List.mem_append_left _ (e1.mem_used _)
    . simp only [hi, dite_false]; exact List.mem_append_right _ (e2.mem_used _)

/-- Embed `graphRep cs.length F` across a duplicate-free list `cs` of components each hosting `F`. -/
def compEmbed_rep {n m : Nat} {H : FinGraph n} {P : CompPartition H} {F : FinGraph m}
    (hm : 0 < m) (cs : List (CompId P)) (hnd : cs.Nodup)
    (each : forall i : Fin cs.length, CompEmbed P F [cs[i.val]]) :
    CompEmbed P (graphRep cs.length F) cs where
  f idx :=
    let ci : Fin cs.length := Fin.mk (idx.val / m) ((Nat.div_lt_iff_lt_mul hm).mpr idx.isLt)
    let vi : Fin m := Fin.mk (idx.val % m) (Nat.mod_lt _ hm)
    (each ci).f vi
  inj i j hij := by
    let ci : Fin cs.length := Fin.mk (i.val / m) ((Nat.div_lt_iff_lt_mul hm).mpr i.isLt)
    let cj : Fin cs.length := Fin.mk (j.val / m) ((Nat.div_lt_iff_lt_mul hm).mpr j.isLt)
    let vi : Fin m := Fin.mk (i.val % m) (Nat.mod_lt _ hm)
    let vj : Fin m := Fin.mk (j.val % m) (Nat.mod_lt _ hm)
    have hmi := List.mem_singleton.mp ((each ci).mem_used vi)
    have hmj := List.mem_singleton.mp ((each cj).mem_used vj)
    have hc_eq : cs[ci.val] = cs[cj.val] :=
      hmi.symm.trans ((congrArg (fun x => compRoleId (P.role x)) hij).trans hmj)
    have hq_eq : ci.val = cj.val := nodup_getElem_inj hnd ci.isLt cj.isLt hc_eq
    have hci_eq : ci = cj := Fin.ext hq_eq
    change (each ci).f vi = (each cj).f vj at hij
    have h2 : (each cj).f vj = (each ci).f vj := by rw [hci_eq]
    have hv_eq : vi = vj := (each ci).inj vi vj (hij.trans h2)
    have hq_val : i.val / m = j.val / m := hq_eq
    have hr_eq : i.val % m = j.val % m := congrArg Fin.val hv_eq
    exact Fin.ext (by rw [<- Nat.div_add_mod i.val m, <- Nat.div_add_mod j.val m, hq_val, hr_eq])
  map_adj i j := by
    let ci : Fin cs.length := Fin.mk (i.val / m) ((Nat.div_lt_iff_lt_mul hm).mpr i.isLt)
    let cj : Fin cs.length := Fin.mk (j.val / m) ((Nat.div_lt_iff_lt_mul hm).mpr j.isLt)
    let vi : Fin m := Fin.mk (i.val % m) (Nat.mod_lt _ hm)
    let vj : Fin m := Fin.mk (j.val % m) (Nat.mod_lt _ hm)
    dsimp only [graphRep]; simp only [hm, dite_true]
    by_cases hq : i.val / m = j.val / m
    . have hci : ci = cj := Fin.ext hq
      simp only [beq_iff_eq.mpr hq, ite_true]
      have h1 : (each cj).f vj = (each ci).f vj := by rw [hci]
      rw [h1]; exact (each ci).map_adj vi vj
    . simp only [beq_false_of_ne hq, Bool.false_eq_true, ite_false]
      have hmi := List.mem_singleton.mp ((each ci).mem_used vi)
      have hmj := List.mem_singleton.mp ((each cj).mem_used vj)
      have hne_c : Ne cs[ci.val] cs[cj.val] := fun heq => hq (nodup_getElem_inj hnd ci.isLt cj.isLt heq)
      have hne_id : Ne (compRoleId (P.role ((each ci).f vi))) (compRoleId (P.role ((each cj).f vj))) := by
        rw [hmi, hmj]; exact hne_c
      have hne : Ne ((each ci).f vi) ((each cj).f vj) :=
        fun h => hne_id (congrArg (fun x => compRoleId (P.role x)) h)
      rw [P.adj_spec _ _ hne, compRoleAdj_false_of_id_ne hne_id]
  mem_used idx := by
    let ci : Fin cs.length := Fin.mk (idx.val / m) ((Nat.div_lt_iff_lt_mul hm).mpr idx.isLt)
    let vi : Fin m := Fin.mk (idx.val % m) (Nat.mod_lt _ hm)
    rw [List.mem_singleton.mp ((each ci).mem_used vi)]; exact List.getElem_mem ci.isLt

/-- Transport a `CompEmbed` along an isomorphism of the pattern graph. -/
def compEmbed_iso {n m1 m2 : Nat} {H : FinGraph n} {P : CompPartition H}
    {F1 : FinGraph m1} {F2 : FinGraph m2} {used : List (CompId P)}
    (iso : FinGraphIso F2 F1) (e : CompEmbed P F1 used) :
    CompEmbed P F2 used where
  f i := e.f (iso.toFun i)
  inj i j hij := by
    have h1 := congrArg iso.invFun (e.inj _ _ hij)
    rw [iso.left_inv, iso.left_inv] at h1; exact h1
  map_adj i j := by rw [<- iso.map_adj i j, e.map_adj]
  mem_used i := e.mem_used (iso.toFun i)

/-- Extract a `CompEmbed` of `K_3` from clique component `i`. -/
def compEmbed_k3 {n : Nat} {H : FinGraph n} (P : CompPartition H) (i : Fin P.j) :
    CompEmbed P (completeGraph 3) [Sum.inl (Sum.inl i)] where
  f := P.cliqW i
  inj := P.cliqW_inj i
  map_adj a b := by
    dsimp only [completeGraph]
    by_cases hab : a = b
    . subst hab; simp [H.loopless]
    . have hne : Ne (P.cliqW i a) (P.cliqW i b) := fun h => hab (P.cliqW_inj i a b h)
      rw [P.adj_spec _ _ hne, P.cliqW_role i a, P.cliqW_role i b, beq_false_of_ne hab]; simp [compRoleAdj]
  mem_used k := by rw [P.cliqW_role i k]; exact List.mem_cons_self

/-- Extract a `CompEmbed` of `P_3` from bipartite component `i`. -/
def compEmbed_p3 {n : Nat} {H : FinGraph n} (P : CompPartition H) (i : Fin P.l) :
    CompEmbed P (pathGraph 3) [Sum.inl (Sum.inr i)] where
  f := P.bipW i
  inj := P.bipW_inj i
  map_adj a b := by
    have hr := P.bipW_role i
    have hne : forall x y : Fin 3, Ne x y -> Ne (P.bipW i x) (P.bipW i y) :=
      fun x y hxy heq => hxy (P.bipW_inj i x y heq)
    match a, b with
    | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => exact (H.loopless _).symm
    | Fin.mk 0 _, Fin.mk 1 _ =>
      rw [P.adj_spec _ _ (hne _ _ (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)), hr.1, hr.2.1]
      simp [pathGraph, compRoleAdj]
    | Fin.mk 1 _, Fin.mk 0 _ =>
      rw [P.adj_spec _ _ (hne _ _ (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)), hr.2.1, hr.1]
      simp [pathGraph, compRoleAdj]
    | Fin.mk 1 _, Fin.mk 2 _ =>
      rw [P.adj_spec _ _ (hne _ _ (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)), hr.2.1, hr.2.2]
      simp [pathGraph, compRoleAdj]
    | Fin.mk 2 _, Fin.mk 1 _ =>
      rw [P.adj_spec _ _ (hne _ _ (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)), hr.2.2, hr.2.1]
      simp [pathGraph, compRoleAdj]
    | Fin.mk 0 _, Fin.mk 2 _ =>
      rw [P.adj_spec _ _ (hne _ _ (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)), hr.1, hr.2.2]
      rfl
    | Fin.mk 2 _, Fin.mk 0 _ =>
      rw [P.adj_spec _ _ (hne _ _ (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)), hr.2.2, hr.1]
      rfl
  mem_used k := by
    have hr := P.bipW_role i
    match k with
    | Fin.mk 0 _ => rw [hr.1]; exact List.mem_cons_self
    | Fin.mk 1 _ => rw [hr.2.1]; exact List.mem_cons_self
    | Fin.mk 2 _ => rw [hr.2.2]; exact List.mem_cons_self

/-- Extract a `CompEmbed` of `2 K_1` (`emptyGraph 2`) from bipartite component `i`. -/
def compEmbed_2k1 {n : Nat} {H : FinGraph n} (P : CompPartition H) (i : Fin P.l) :
    CompEmbed P (emptyGraph 2) [Sum.inl (Sum.inr i)] :=
  let ep3 := compEmbed_p3 P i
  {
    f := fun k => if k.val = 0 then ep3.f (Fin.mk 0 (by omega)) else ep3.f (Fin.mk 2 (by omega))
    inj := fun a b hab => by
      match a, b with
      | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => rfl
      | Fin.mk 0 _, Fin.mk 1 _ => have := ep3.inj _ _ hab; simp at this
      | Fin.mk 1 _, Fin.mk 0 _ => have := ep3.inj _ _ hab; simp at this
    map_adj := fun a b => by
      match a, b with
      | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => exact (H.loopless _).symm
      | Fin.mk 0 _, Fin.mk 1 _ => exact ep3.map_adj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))
      | Fin.mk 1 _, Fin.mk 0 _ => exact ep3.map_adj (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega))
    mem_used := fun k => by
      match k with
      | Fin.mk 0 _ => exact ep3.mem_used (Fin.mk 0 (by omega))
      | Fin.mk 1 _ => exact ep3.mem_used (Fin.mk 2 (by omega))
  }

/-- Extract a `CompEmbed` of `K_2` from any edge-bearing component (`cliq`, `bip`, or `edge`). -/
def compEmbed_k2 {n : Nat} {H : FinGraph n} (P : CompPartition H)
    (c : CompId P) (hc : match c with | Sum.inr (Sum.inr _) => False | _ => True) :
    CompEmbed P (completeGraph 2) [c] :=
  match c with
  | Sum.inl (Sum.inl i) =>
    let e3 := compEmbed_k3 P i
    { f := fun k => e3.f (Fin.mk k.val (by omega))
      inj := fun a b hab => Fin.ext (by have hv := congrArg Fin.val (e3.inj _ _ hab); exact hv)
      map_adj := fun a b => by
        match a, b with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => exact (H.loopless _).symm
        | Fin.mk 0 _, Fin.mk 1 _ => exact e3.map_adj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))
        | Fin.mk 1 _, Fin.mk 0 _ => exact e3.map_adj (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega))
      mem_used := fun k => e3.mem_used (Fin.mk k.val (by omega)) }
  | Sum.inl (Sum.inr i) =>
    let ep3 := compEmbed_p3 P i
    { f := fun k => ep3.f (Fin.mk k.val (by omega))
      inj := fun a b hab => Fin.ext (by have hv := congrArg Fin.val (ep3.inj _ _ hab); exact hv)
      map_adj := fun a b => by
        match a, b with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => exact (H.loopless _).symm
        | Fin.mk 0 _, Fin.mk 1 _ => exact ep3.map_adj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))
        | Fin.mk 1 _, Fin.mk 0 _ => exact ep3.map_adj (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega))
      mem_used := fun k => ep3.mem_used (Fin.mk k.val (by omega)) }
  | Sum.inr (Sum.inl i) =>
    let hr := P.edgeW_role i
    have hne : Ne (P.edgeW i).1 (P.edgeW i).2 := fun h => by
      have h1 := hr.1.symm.trans ((congrArg P.role h).trans hr.2); cases h1
    { f := fun k => if k.val = 0 then (P.edgeW i).1 else (P.edgeW i).2
      inj := fun a b hab => by
        match a, b with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => rfl
        | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (hne hab)
        | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (hne hab.symm)
      map_adj := fun a b => by
        match a, b with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => exact (H.loopless _).symm
        | Fin.mk 0 _, Fin.mk 1 _ =>
          dsimp only; simp only [ite_true, Nat.one_ne_zero, ite_false]
          rw [P.adj_spec _ _ hne, hr.1, hr.2]; simp [completeGraph, compRoleAdj]
        | Fin.mk 1 _, Fin.mk 0 _ =>
          dsimp only; simp only [ite_true, Nat.one_ne_zero, ite_false]
          rw [P.adj_spec _ _ hne.symm, hr.2, hr.1]; simp [completeGraph, compRoleAdj]
      mem_used := fun k => by
        match k with
        | Fin.mk 0 _ => dsimp only; simp only [ite_true]; rw [hr.1]; exact List.mem_cons_self
        | Fin.mk 1 _ => dsimp only; simp only [Nat.one_ne_zero, ite_false]; rw [hr.2]; exact List.mem_cons_self }
  | Sum.inr (Sum.inr _) => False.elim hc

/-- Extract a `CompEmbed` of `K_1` from any component `c : CompId P`. -/
def compEmbed_k1 {n : Nat} {H : FinGraph n} (P : CompPartition H) (c : CompId P) :
    CompEmbed P (completeGraph 1) [c] :=
  match c with
  | Sum.inl (Sum.inl i) =>
    { f := fun _ => P.cliqW i (Fin.mk 0 (by omega))
      inj := fun a b _ => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => rfl
      map_adj := fun a b => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => exact (H.loopless _).symm
      mem_used := fun _ => by rw [P.cliqW_role i _]; exact List.mem_cons_self }
  | Sum.inl (Sum.inr i) =>
    { f := fun _ => P.bipW i (Fin.mk 0 (by omega))
      inj := fun a b _ => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => rfl
      map_adj := fun a b => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => exact (H.loopless _).symm
      mem_used := fun _ => by rw [(P.bipW_role i).1]; exact List.mem_cons_self }
  | Sum.inr (Sum.inl i) =>
    { f := fun _ => (P.edgeW i).1
      inj := fun a b _ => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => rfl
      map_adj := fun a b => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => exact (H.loopless _).symm
      mem_used := fun _ => by rw [(P.edgeW_role i).1]; exact List.mem_cons_self }
  | Sum.inr (Sum.inr i) =>
    { f := fun _ => P.isoW i
      inj := fun a b _ => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => rfl
      map_adj := fun a b => by match a, b with | Fin.mk 0 _, Fin.mk 0 _ => exact (H.loopless _).symm
      mem_used := fun _ => by rw [P.isoW_role i]; exact List.mem_cons_self }

/-! ## Section 4: Dominating-Vertex Reduction and Theorem 9 -/

/-- Boolean test checking whether `v` is a dominating vertex of `H` (adjacent to all `u != v`). -/
def isDomVertex {n : Nat} (H : FinGraph n) (v : Fin n) : Bool :=
  (List.finRange n).all fun u => (u == v) || H.adj v u

/-- `isDomVertex H v = true` iff `v` is adjacent to every distinct vertex `u` of `H`. -/
theorem isDomVertex_iff {n : Nat} (H : FinGraph n) (v : Fin n) :
    isDomVertex H v = true <-> forall u : Fin n, Ne u v -> H.adj v u = true := by
  dsimp only [isDomVertex]
  rw [List.all_eq_true]
  refine Iff.intro (fun h u huv => ?_) (fun h u _ => ?_)
  . have h1 := h u (List.mem_finRange u)
    rw [beq_false_of_ne huv] at h1; simpa using h1
  . by_cases huv : u = v
    . subst huv; simp
    . simp [h u huv]

/-- List of non-dominating vertices of `H`. -/
def nonDomVerts {n : Nat} (H : FinGraph n) : List (Fin n) :=
  (List.finRange n).filter (fun v => !(isDomVertex H v))

/-- `nonDomVerts H` has no duplicates. -/
theorem nonDomVerts_nodup {n : Nat} (H : FinGraph n) : (nonDomVerts H).Nodup :=
  nodup_filter _ (List.nodup_finRange n)

/-- Induced subgraph `H[V \ D]` on the non-dominating vertices of `H`. -/
def nonDomGraph {n : Nat} (H : FinGraph n) : FinGraph (nonDomVerts H).length :=
  induceList H (nonDomVerts H)

/-- A graph `F` has no dominating vertex if every vertex has a distinct non-neighbor. -/
def HasNoDomVertex {m : Nat} (F : FinGraph m) : Prop :=
  forall a : Fin m, exists b : Fin m, Ne a b /\ F.adj a b = false

/-- `nonDomGraph H` itself has no dominating vertex. -/
theorem nonDomGraph_hasNoDom {n : Nat} (H : FinGraph n) : HasNoDomVertex (nonDomGraph H) := by
  intro a
  let v := (nonDomVerts H)[a.val]
  have hv_mem : Membership.mem (nonDomVerts H) v := List.getElem_mem a.isLt
  have hv_nd : isDomVertex H v = false := by
    have h := (List.mem_filter.mp hv_mem).2; simpa using h
  have hex : exists u : Fin n, Ne u v /\ H.adj v u = false := by
    cases hall : (List.finRange n).all (fun u => (u == v) || H.adj v u) with
    | true =>
      have ht : isDomVertex H v = true := hall
      rw [ht] at hv_nd; exact False.elim (Bool.noConfusion hv_nd)
    | false =>
      let (Exists.intro u (And.intro _ huf)) := List.all_eq_false.mp hall
      have hne : Ne u v := fun heq => by subst heq; simp at huf
      have hadj : H.adj v u = false := by
        cases h : H.adj v u with
        | false => rfl
        | true => simp [h] at huf
      exact Exists.intro u (And.intro hne hadj)
  let (Exists.intro u (And.intro huv nadj)) := hex
  have hu_nd : isDomVertex H u = false := by
    cases hdu : isDomVertex H u with
    | false => rfl
    | true =>
      have h1 := (isDomVertex_iff H u).mp hdu v huv.symm
      rw [H.symm, nadj] at h1; exact False.elim (Bool.noConfusion h1)
  have hu_mem : Membership.mem (nonDomVerts H) u :=
    List.mem_filter.mpr (And.intro (List.mem_finRange u) (by simp [hu_nd]))
  let (Exists.intro idx (Exists.intro hlt hget)) := List.getElem_of_mem hu_mem
  refine Exists.intro (Fin.mk idx hlt) (And.intro ?_ ?_)
  . intro hab
    have hveq : v = u := by dsimp only [v]; rw [hab]; exact hget
    exact huv hveq.symm
  . dsimp only [nonDomGraph, induceList]; rw [hget]; exact nadj

/-- If `F` has no dominating vertex, `F` embeds in `H` iff `F` embeds in `nonDomGraph H`. -/
theorem hasInduced_nonDom_iff {n m : Nat} (H : FinGraph n) (F : FinGraph m)
    (hnd : HasNoDomVertex F) :
    HasInducedSubgraph H F <-> HasInducedSubgraph (nonDomGraph H) F := by
  refine Iff.intro (fun h => ?_) (fun h => hasInducedSubgraph_trans h
    (hasInduced_induceList H (nonDomVerts H) (nonDomVerts_nodup H)))
  let (Exists.intro f (And.intro hinj hadj)) := h
  have hmem : forall i : Fin m, Membership.mem (nonDomVerts H) (f i) := by
    intro i
    let (Exists.intro j (And.intro hij nadj)) := hnd i
    have hne : Ne (f j) (f i) := fun heq => hij (hinj j i heq).symm
    have hnf : H.adj (f i) (f j) = false := by rw [<- hadj i j]; exact nadj
    have hnotdom : isDomVertex H (f i) = false := by
      cases hd : isDomVertex H (f i) with
      | false => rfl
      | true =>
        have h1 := (isDomVertex_iff H (f i)).mp hd (f j) hne
        rw [hnf] at h1; exact False.elim (Bool.noConfusion h1)
    exact List.mem_filter.mpr (And.intro (List.mem_finRange (f i)) (by simp [hnotdom]))
  let g : Fin m -> Fin (nonDomVerts H).length := fun i =>
    Fin.mk ((nonDomVerts H).idxOf (f i)) (List.idxOf_lt_length_iff.mpr (hmem i))
  have hg_get : forall i : Fin m, (nonDomVerts H)[(g i).val] = f i := fun i =>
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem i))
  refine Exists.intro g (And.intro ?_ ?_)
  . intro i j hij; exact hinj i j (by rw [<- hg_get i, <- hg_get j, hij])
  . intro i j; dsimp only [nonDomGraph, induceList]; rw [hg_get i, hg_get j]; exact hadj i j

/-- If `F` has no dominating vertex, `IsFree F H <-> IsFree F (nonDomGraph H)`. -/
theorem isFree_nonDom_iff {n m : Nat} (H : FinGraph n) (F : FinGraph m) (hnd : HasNoDomVertex F) :
    IsFree F H <-> IsFree F (nonDomGraph H) :=
  not_congr (hasInduced_nonDom_iff H F hnd)

/-- Exact equivalence between `HasStructDecomp H t k` and `HasUnionDecomp (nonDomGraph H) t k`. -/
theorem hasStructDecomp_iff_nonDom_hasUnionDecomp {n t k : Nat} (H : FinGraph n) :
    HasStructDecomp H t k <-> HasUnionDecomp (nonDomGraph H) t k := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . let (Exists.intro lbl hlbl) := h
    let lbl' : Fin (nonDomVerts H).length -> DecompRole t k := fun i => lbl ((nonDomVerts H)[i.val])
    have hnodom : forall i, Ne (lbl' i) DecompRole.dom := by
      intro i hdom
      have hv_nd : isDomVertex H ((nonDomVerts H)[i.val]) = false := by
        have hf := (List.mem_filter.mp (List.getElem_mem i.isLt)).2; simpa using hf
      have hv_dom : isDomVertex H ((nonDomVerts H)[i.val]) = true :=
        (isDomVertex_iff H _).mpr (fun u huv => by dsimp only [lbl'] at hdom; rw [hlbl _ u huv.symm, hdom]; rfl)
      rw [hv_dom] at hv_nd; exact Bool.noConfusion hv_nd
    refine Exists.intro lbl' (And.intro hnodom (fun i j hij => ?_))
    have hne : Ne ((nonDomVerts H)[i.val]) ((nonDomVerts H)[j.val]) :=
      fun heq => hij (Fin.ext (nodup_getElem_inj (nonDomVerts_nodup H) i.isLt j.isLt heq))
    exact hlbl _ _ hne
  . let (Exists.intro lbl' (And.intro _ hlbl')) := h
    let lbl : Fin n -> DecompRole t k := fun v =>
      if hm : isDomVertex H v = true then DecompRole.dom
      else
        have hmem : Membership.mem (nonDomVerts H) v :=
          List.mem_filter.mpr (And.intro (List.mem_finRange v) (by
            cases h : isDomVertex H v with | false => rfl | true => exact False.elim (hm h)))
        lbl' (Fin.mk ((nonDomVerts H).idxOf v) (List.idxOf_lt_length_iff.mpr hmem))
    refine Exists.intro lbl (fun u v huv => ?_)
    dsimp only [lbl]
    by_cases hu : isDomVertex H u = true
    . simp only [hu, dite_true, decompAdj]; exact (isDomVertex_iff H u).mp hu v huv.symm
    . by_cases hv : isDomVertex H v = true
      . simp only [hv, dite_true]; rw [decompAdj_symm, H.symm]
        exact (isDomVertex_iff H v).mp hv u huv
      . simp only [hu, hv]
        have hmu : Membership.mem (nonDomVerts H) u :=
          List.mem_filter.mpr (And.intro (List.mem_finRange u) (by
            cases h : isDomVertex H u with | false => rfl | true => exact False.elim (hu h)))
        have hmv : Membership.mem (nonDomVerts H) v :=
          List.mem_filter.mpr (And.intro (List.mem_finRange v) (by
            cases h : isDomVertex H v with | false => rfl | true => exact False.elim (hv h)))
        let iu : Fin (nonDomVerts H).length :=
          Fin.mk ((nonDomVerts H).idxOf u) (List.idxOf_lt_length_iff.mpr hmu)
        let iv : Fin (nonDomVerts H).length :=
          Fin.mk ((nonDomVerts H).idxOf v) (List.idxOf_lt_length_iff.mpr hmv)
        have hgu : (nonDomVerts H)[iu.val] = u := List.getElem_idxOf _
        have hgv : (nonDomVerts H)[iv.val] = v := List.getElem_idxOf _
        have hne_i : Ne iu iv := fun heq => huv (by rw [<- hgu, <- hgv, heq])
        have h1 := hlbl' iu iv hne_i
        dsimp only [nonDomGraph, induceList] at h1; rw [hgu, hgv] at h1; exact h1

/-- Any disjoint union of two nonempty graphs has no dominating vertex. -/
theorem hasNoDomVertex_union {m1 m2 : Nat} (G1 : FinGraph m1) (G2 : FinGraph m2)
    (h1 : 0 < m1) (h2 : 0 < m2) : HasNoDomVertex (G1.union G2) := by
  intro a
  by_cases ha : a.val < m1
  . refine Exists.intro (Fin.mk m1 (by omega)) (And.intro ?_ ?_)
    . intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    . dsimp only [FinGraph.union]; simp [ha]
  . refine Exists.intro (Fin.mk 0 (by omega)) (And.intro ?_ ?_)
    . intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    . dsimp only [FinGraph.union]; simp [ha, h1]

/-- `graphRep r H` has no dominating vertex whenever `r >= 2` and `m >= 1`. -/
theorem hasNoDomVertex_graphRep {r m : Nat} (H : FinGraph m) (hr : 2 <= r) (hm : 0 < m) :
    HasNoDomVertex (graphRep r H) := by
  intro a
  have h2m : 2 * m <= r * m := Nat.mul_le_mul_right m hr
  by_cases hq : a.val / m = 0
  . refine Exists.intro (Fin.mk m (by omega)) (And.intro ?_ ?_)
    . intro heq; have := congrArg Fin.val heq; dsimp only at this
      rw [this, Nat.div_self hm] at hq; exact Nat.noConfusion hq
    . dsimp only [graphRep]; simp only [hm, dite_true, hq, Nat.div_self hm]; rfl
  . refine Exists.intro (Fin.mk 0 (by omega)) (And.intro ?_ ?_)
    . intro heq; have := congrArg Fin.val heq; dsimp only at this; simp [this] at hq
    . dsimp only [graphRep]; simp only [hm, dite_true, Nat.zero_div]
      simp [beq_false_of_ne hq]

private theorem mkNonDom {n : Nat} {G : FinGraph n} {a : Fin n} (b : Fin n)
    (hne : Ne a.val b.val) (hadj : G.adj a b = false) :
    exists x : Fin n, Ne a x /\ G.adj a x = false :=
  Exists.intro b (And.intro (fun h => hne (congrArg Fin.val h)) hadj)

/-- `pathGraph 4` has no dominating vertex. -/
theorem hasNoDomVertex_pathGraph4 : HasNoDomVertex (pathGraph 4) := fun a =>
  match a with
  | Fin.mk 0 _ => mkNonDom (Fin.mk 2 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 1 _ => mkNonDom (Fin.mk 3 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 2 _ => mkNonDom (Fin.mk 0 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 3 _ => mkNonDom (Fin.mk 1 (by omega)) (by dsimp only; omega) rfl

/-- `wHat4Graph` has no dominating vertex. -/
theorem hasNoDomVertex_wHat4 : HasNoDomVertex wHat4Graph := fun a =>
  match a with
  | Fin.mk 0 _ => mkNonDom (Fin.mk 1 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 1 _ => mkNonDom (Fin.mk 0 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 2 _ => mkNonDom (Fin.mk 3 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 3 _ => mkNonDom (Fin.mk 2 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 4 _ => mkNonDom (Fin.mk 3 (by omega)) (by dsimp only; omega) rfl

/-- `completeTripartite 2 2 2` has no dominating vertex. -/
theorem hasNoDomVertex_k222 : HasNoDomVertex (completeTripartite 2 2 2) := fun a =>
  match a with
  | Fin.mk 0 _ => mkNonDom (Fin.mk 1 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 1 _ => mkNonDom (Fin.mk 0 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 2 _ => mkNonDom (Fin.mk 3 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 3 _ => mkNonDom (Fin.mk 2 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 4 _ => mkNonDom (Fin.mk 5 (by omega)) (by dsimp only; omega) rfl
  | Fin.mk 5 _ => mkNonDom (Fin.mk 4 (by omega)) (by dsimp only; omega) rfl

private theorem hasInduced_p4_of_verts {n : Nat} {G : FinGraph n} {a b c d : Fin n}
    (hab : Ne a b) (hac : Ne a c) (had : Ne a d) (hbc : Ne b c) (hbd : Ne b d) (hcd : Ne c d)
    (eab : G.adj a b = true) (ebc : G.adj b c = true) (ecd : G.adj c d = true)
    (nac : G.adj a c = false) (nad : G.adj a d = false) (nbd : G.adj b d = false) :
    HasInducedSubgraph G (pathGraph 4) := by
  have hp4 : Not (IsP4Free G.toCGraph) := fun h =>
    h a b c d (And.intro (List.mem_finRange a) (And.intro (List.mem_finRange b)
      (And.intro (List.mem_finRange c) (And.intro (List.mem_finRange d)
      (And.intro hab (And.intro hac (And.intro had (And.intro hbc (And.intro hbd (And.intro hcd
      (And.intro eab (And.intro ebc (And.intro ecd (And.intro nac (And.intro nad nbd)))))))))))))))
  cases h : Classical.em (HasInducedSubgraph G (pathGraph 4)) with
  | inl hy => exact hy
  | inr hn => exact False.elim (hp4 ((isP4Free_iff_isFree_pathGraph4 G).mpr hn))

private theorem hasInduced_p3_k1_of_verts {n : Nat} {G : FinGraph n} {a b c d : Fin n}
    (hab : Ne a b) (hac : Ne a c) (had : Ne a d) (hbc : Ne b c) (hbd : Ne b d) (hcd : Ne c d)
    (eab : G.adj a b = true) (ebc : G.adj b c = true) (nac : G.adj a c = false)
    (nad : G.adj a d = false) (nbd : G.adj b d = false) (ncd : G.adj c d = false) :
    HasInducedSubgraph G ((pathGraph 3).union (completeGraph 1)) :=
  fin4_embed hab hac had hbc hbd hcd eab.symm nac.symm nad.symm ebc.symm nbd.symm ncd.symm

private theorem hasInduced_k2_p3_of_verts {n : Nat} {G : FinGraph n} {u v a b c : Fin n}
    (huv : Ne u v) (hua : Ne u a) (hub : Ne u b) (huc : Ne u c)
    (hva : Ne v a) (hvb : Ne v b) (hvc : Ne v c)
    (hab : Ne a b) (hac : Ne a c) (hbc : Ne b c)
    (euv : G.adj u v = true) (eab : G.adj a b = true) (ebc : G.adj b c = true) (nac : G.adj a c = false)
    (nua : G.adj u a = false) (nub : G.adj u b = false) (nuc : G.adj u c = false)
    (nva : G.adj v a = false) (nvb : G.adj v b = false) (nvc : G.adj v c = false) :
    HasInducedSubgraph G ((completeGraph 2).union (pathGraph 3)) :=
  hasInduced_union_of_disjoint
    (fun i : Fin 2 => if i.val = 0 then u else v)
    (fun i : Fin 3 => match i.val with | 0 => a | 1 => b | _ => c)
    (fun i j h => by match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => rfl
      | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (huv h)
      | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (huv h.symm))
    (fun i j h => by match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => rfl
      | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (hab h)
      | Fin.mk 0 _, Fin.mk 2 _ => exact False.elim (hac h)
      | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (hab h.symm)
      | Fin.mk 1 _, Fin.mk 2 _ => exact False.elim (hbc h)
      | Fin.mk 2 _, Fin.mk 0 _ => exact False.elim (hac h.symm)
      | Fin.mk 2 _, Fin.mk 1 _ => exact False.elim (hbc h.symm))
    (fun i j => by match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => exact (G.loopless _).symm
      | Fin.mk 0 _, Fin.mk 1 _ => exact euv.symm
      | Fin.mk 1 _, Fin.mk 0 _ => rw [G.symm]; exact euv.symm)
    (fun i j => by match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => exact (G.loopless _).symm
      | Fin.mk 0 _, Fin.mk 1 _ => exact eab.symm
      | Fin.mk 1 _, Fin.mk 0 _ => rw [G.symm]; exact eab.symm
      | Fin.mk 1 _, Fin.mk 2 _ => exact ebc.symm
      | Fin.mk 2 _, Fin.mk 1 _ => rw [G.symm]; exact ebc.symm
      | Fin.mk 0 _, Fin.mk 2 _ => exact nac.symm
      | Fin.mk 2 _, Fin.mk 0 _ => rw [G.symm]; exact nac.symm)
    (fun i j => by match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ => exact hua | Fin.mk 0 _, Fin.mk 1 _ => exact hub
      | Fin.mk 0 _, Fin.mk 2 _ => exact huc | Fin.mk 1 _, Fin.mk 0 _ => exact hva
      | Fin.mk 1 _, Fin.mk 1 _ => exact hvb | Fin.mk 1 _, Fin.mk 2 _ => exact hvc)
    (fun i j => by match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ => exact nua | Fin.mk 0 _, Fin.mk 1 _ => exact nub
      | Fin.mk 0 _, Fin.mk 2 _ => exact nuc | Fin.mk 1 _, Fin.mk 0 _ => exact nva
      | Fin.mk 1 _, Fin.mk 1 _ => exact nvb | Fin.mk 1 _, Fin.mk 2 _ => exact nvc)

private theorem hasInduced_3k2_of_verts {n : Nat} {G : FinGraph n} {a b c x d y : Fin n}
    (eab : G.adj a b = true) (ecx : G.adj c x = true) (edy : G.adj d y = true)
    (nac : G.adj a c = false) (nax : G.adj a x = false) (nad : G.adj a d = false) (nay : G.adj a y = false)
    (nbc : G.adj b c = false) (nbx : G.adj b x = false) (nbd : G.adj b d = false) (nby : G.adj b y = false)
    (ncd : G.adj c d = false) (ncy : G.adj c y = false) (nxd : G.adj x d = false) (nxy : G.adj x y = false)
    (hab : Ne a b) (hcx : Ne c x) (hdy : Ne d y)
    (hac : Ne a c) (hax : Ne a x) (had : Ne a d) (hay : Ne a y)
    (hbc : Ne b c) (hbx : Ne b x) (hbd : Ne b d) (hby : Ne b y)
    (hcd : Ne c d) (hcy : Ne c y) (hxd : Ne x d) (hxy : Ne x y) :
    HasInducedSubgraph G (graphRep 3 (completeGraph 2)) := by
  have h1 : HasInducedSubgraph G (((completeGraph 2).union (completeGraph 2)).union (completeGraph 2)) := by
    let f12 : Fin 4 -> Fin n := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => x
    have hdisj : forall (i : Fin 4) (j : Fin 2), Ne (f12 i) (if j.val = 0 then d else y) := fun i j => by
      match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ => exact had | Fin.mk 0 _, Fin.mk 1 _ => exact hay
      | Fin.mk 1 _, Fin.mk 0 _ => exact hbd | Fin.mk 1 _, Fin.mk 1 _ => exact hby
      | Fin.mk 2 _, Fin.mk 0 _ => exact hcd | Fin.mk 2 _, Fin.mk 1 _ => exact hcy
      | Fin.mk 3 _, Fin.mk 0 _ => exact hxd | Fin.mk 3 _, Fin.mk 1 _ => exact hxy
    have hcross : forall (i : Fin 4) (j : Fin 2), G.adj (f12 i) (if j.val = 0 then d else y) = false := fun i j => by
      match i, j with
      | Fin.mk 0 _, Fin.mk 0 _ => exact nad | Fin.mk 0 _, Fin.mk 1 _ => exact nay
      | Fin.mk 1 _, Fin.mk 0 _ => exact nbd | Fin.mk 1 _, Fin.mk 1 _ => exact nby
      | Fin.mk 2 _, Fin.mk 0 _ => exact ncd | Fin.mk 2 _, Fin.mk 1 _ => exact ncy
      | Fin.mk 3 _, Fin.mk 0 _ => exact nxd | Fin.mk 3 _, Fin.mk 1 _ => exact nxy
    exact hasInduced_union_of_disjoint f12 (fun j : Fin 2 => if j.val = 0 then d else y)
      (fun i j h => by match i, j with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _
        | Fin.mk 2 _, Fin.mk 2 _ | Fin.mk 3 _, Fin.mk 3 _ => rfl
        | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (hab h)
        | Fin.mk 0 _, Fin.mk 2 _ => exact False.elim (hac h)
        | Fin.mk 0 _, Fin.mk 3 _ => exact False.elim (hax h)
        | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (hab h.symm)
        | Fin.mk 1 _, Fin.mk 2 _ => exact False.elim (hbc h)
        | Fin.mk 1 _, Fin.mk 3 _ => exact False.elim (hbx h)
        | Fin.mk 2 _, Fin.mk 0 _ => exact False.elim (hac h.symm)
        | Fin.mk 2 _, Fin.mk 1 _ => exact False.elim (hbc h.symm)
        | Fin.mk 2 _, Fin.mk 3 _ => exact False.elim (hcx h)
        | Fin.mk 3 _, Fin.mk 0 _ => exact False.elim (hax h.symm)
        | Fin.mk 3 _, Fin.mk 1 _ => exact False.elim (hbx h.symm)
        | Fin.mk 3 _, Fin.mk 2 _ => exact False.elim (hcx h.symm))
      (fun i j h => by match i, j with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => rfl
        | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (hdy h) | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (hdy h.symm))
      (fun i j => by match i, j with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _
        | Fin.mk 2 _, Fin.mk 2 _ | Fin.mk 3 _, Fin.mk 3 _ => exact (G.loopless _).symm
        | Fin.mk 0 _, Fin.mk 1 _ => exact eab.symm | Fin.mk 1 _, Fin.mk 0 _ => rw [G.symm]; exact eab.symm
        | Fin.mk 2 _, Fin.mk 3 _ => exact ecx.symm | Fin.mk 3 _, Fin.mk 2 _ => rw [G.symm]; exact ecx.symm
        | Fin.mk 0 _, Fin.mk 2 _ => exact nac.symm | Fin.mk 2 _, Fin.mk 0 _ => rw [G.symm]; exact nac.symm
        | Fin.mk 0 _, Fin.mk 3 _ => exact nax.symm | Fin.mk 3 _, Fin.mk 0 _ => rw [G.symm]; exact nax.symm
        | Fin.mk 1 _, Fin.mk 2 _ => exact nbc.symm | Fin.mk 2 _, Fin.mk 1 _ => rw [G.symm]; exact nbc.symm
        | Fin.mk 1 _, Fin.mk 3 _ => exact nbx.symm | Fin.mk 3 _, Fin.mk 1 _ => rw [G.symm]; exact nbx.symm)
      (fun i j => by match i, j with
        | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ => exact (G.loopless _).symm
        | Fin.mk 0 _, Fin.mk 1 _ => exact edy.symm | Fin.mk 1 _, Fin.mk 0 _ => rw [G.symm]; exact edy.symm)
      hdisj hcross
  have hiso := completeTripartiteDiagComplIso 2
  have h2 : (completeTripartite 2 2 2).compl =
      ((completeGraph 2).union (completeGraph 2)).union (completeGraph 2) := finGraph_compl_compl _
  rw [h2] at hiso
  exact (hasInduced_iso_right hiso).mp h1

private theorem no_iso_forb_imp_p3k1_k22k1_free {n : Nat} (G : FinGraph n)
    (hnoiso : forall v : Fin n, exists w : Fin n, G.adj v w = true)
    (hp4 : IsFree (pathGraph 4) G)
    (hdart : IsFree dartGraph G)
    (hltimes : IsFree ltimesGraph G)
    (hk2p3 : IsFree ((completeGraph 2).union (pathGraph 3)) G)
    (h3k2 : IsFree (graphRep 3 (completeGraph 2)) G) :
    IsFree ((pathGraph 3).union (completeGraph 1)) G /\
    IsFree ((completeGraph 2).union (emptyGraph 2)) G := by
  have hp3k1 : IsFree ((pathGraph 3).union (completeGraph 1)) G := by
    intro h
    let (Exists.intro f (And.intro hinj hadj)) := h
    let a := f (Fin.mk 0 (by omega)); let b := f (Fin.mk 1 (by omega))
    let c := f (Fin.mk 2 (by omega)); let d := f (Fin.mk 3 (by omega))
    have hne : forall i j : Fin 4, Ne i j -> Ne (f i) (f j) := fun i j hij heq => hij (hinj i j heq)
    have hab : Ne a b := hne _ _ (by decide); have hac : Ne a c := hne _ _ (by decide)
    have had : Ne a d := hne _ _ (by decide); have hbc : Ne b c := hne _ _ (by decide)
    have hbd : Ne b d := hne _ _ (by decide); have hcd : Ne c d := hne _ _ (by decide)
    have eab : G.adj a b = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))).symm
    have ebc : G.adj b c = true := (hadj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega))).symm
    have nac : G.adj a c = false := (hadj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))).symm
    have nad : G.adj a d = false := (hadj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega))).symm
    have nbd : G.adj b d = false := (hadj (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega))).symm
    have ncd : G.adj c d = false := (hadj (Fin.mk 2 (by omega)) (Fin.mk 3 (by omega))).symm
    let (Exists.intro e ede) := hnoiso d
    have hde : Ne d e := fun h => by subst h; rw [G.loopless] at ede; exact Bool.noConfusion ede
    have hae : Ne a e := fun h => by subst h; rw [G.symm, nad] at ede; exact Bool.noConfusion ede
    have hbe : Ne b e := fun h => by subst h; rw [G.symm, nbd] at ede; exact Bool.noConfusion ede
    have hce : Ne c e := fun h => by subst h; rw [G.symm, ncd] at ede; exact Bool.noConfusion ede
    cases hea : G.adj e a <;> cases heb : G.adj e b <;> cases hec : G.adj e c
    . exact hk2p3 (hasInduced_k2_p3_of_verts hde had.symm hbd.symm hcd.symm hae.symm hbe.symm hce.symm
        hab hac hbc ede eab ebc nac (by rw [G.symm]; exact nad) (by rw [G.symm]; exact nbd)
        (by rw [G.symm]; exact ncd) hea heb hec)
    . exact hp4 (hasInduced_p4_of_verts hde hcd.symm hbd.symm hce.symm hbe.symm hbc.symm
        ede hec (by rw [G.symm]; exact ebc) (by rw [G.symm]; exact ncd) (by rw [G.symm]; exact nbd) heb)
    . exact hp4 (hasInduced_p4_of_verts hde hbd.symm had.symm hbe.symm hae.symm hab.symm
        ede heb (by rw [G.symm]; exact eab) (by rw [G.symm]; exact nbd) (by rw [G.symm]; exact nad) hea)
    . exact hp4 (hasInduced_p4_of_verts hde hbd.symm had.symm hbe.symm hae.symm hab.symm
        ede heb (by rw [G.symm]; exact eab) (by rw [G.symm]; exact nbd) (by rw [G.symm]; exact nad) hea)
    . exact hp4 (hasInduced_p4_of_verts hde had.symm hbd.symm hae.symm hbe.symm hab
        ede hea eab (by rw [G.symm]; exact nad) (by rw [G.symm]; exact nbd) heb)
    . exact hp4 (hasInduced_p4_of_verts hde had.symm hbd.symm hae.symm hbe.symm hab
        ede hea eab (by rw [G.symm]; exact nad) (by rw [G.symm]; exact nbd) heb)
    . exact hp4 (hasInduced_p4_of_verts hde hbd.symm hcd.symm hbe.symm hce.symm hbc
        ede heb ebc (by rw [G.symm]; exact nbd) (by rw [G.symm]; exact ncd) hec)
    . exact hdart ((hasInduced_iso_right dartIsoP3K1JoinK1).mpr (hasInduced_join_k1_of_dom f e hinj hadj (fun i => by
        match i with
        | Fin.mk 0 _ => rw [G.symm]; exact hea | Fin.mk 1 _ => rw [G.symm]; exact heb
        | Fin.mk 2 _ => rw [G.symm]; exact hec | Fin.mk 3 _ => exact ede)))
  refine And.intro hp3k1 ?_
  intro h
  let (Exists.intro f (And.intro hinj hadj)) := h
  let a := f (Fin.mk 0 (by omega)); let b := f (Fin.mk 1 (by omega))
  let c := f (Fin.mk 2 (by omega)); let d := f (Fin.mk 3 (by omega))
  have hne : forall i j : Fin 4, Ne i j -> Ne (f i) (f j) := fun i j hij heq => hij (hinj i j heq)
  have hab : Ne a b := hne _ _ (by decide); have hac : Ne a c := hne _ _ (by decide)
  have had : Ne a d := hne _ _ (by decide); have hbc : Ne b c := hne _ _ (by decide)
  have hbd : Ne b d := hne _ _ (by decide); have hcd : Ne c d := hne _ _ (by decide)
  have eab : G.adj a b = true := (hadj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))).symm
  have nac : G.adj a c = false := (hadj (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))).symm
  have nad : G.adj a d = false := (hadj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega))).symm
  have nbc : G.adj b c = false := (hadj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega))).symm
  have nbd : G.adj b d = false := (hadj (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega))).symm
  have ncd : G.adj c d = false := (hadj (Fin.mk 2 (by omega)) (Fin.mk 3 (by omega))).symm
  have hno_common : forall z : Fin n, Not (G.adj z c = true /\ G.adj z d = true) := by
    intro z hcdz
    have hzc : Ne z c := fun h => by subst h; rw [G.loopless] at hcdz; exact Bool.noConfusion hcdz.1
    have hzd : Ne z d := fun h => by subst h; rw [G.loopless] at hcdz; exact Bool.noConfusion hcdz.2
    have hza : Ne z a := fun h => by subst h; rw [nac] at hcdz; exact Bool.noConfusion hcdz.1
    have hzb : Ne z b := fun h => by subst h; rw [nbc] at hcdz; exact Bool.noConfusion hcdz.1
    cases hza_adj : G.adj z a <;> cases hzb_adj : G.adj z b
    . exact hk2p3 (hasInduced_k2_p3_of_verts hab hac hza.symm had hbc hzb.symm hbd hzc.symm hcd hzd eab
        (by rw [G.symm]; exact hcdz.1) hcdz.2 ncd nac (by rw [G.symm]; exact hza_adj) nad nbc
        (by rw [G.symm]; exact hzb_adj) nbd)
    . exact hp4 (hasInduced_p4_of_verts hzc.symm hbc.symm hac.symm hzb hza hab.symm
        (by rw [G.symm]; exact hcdz.1) hzb_adj (by rw [G.symm]; exact eab)
        (by rw [G.symm]; exact nbc) (by rw [G.symm]; exact nac) hza_adj)
    . exact hp4 (hasInduced_p4_of_verts hzc.symm hac.symm hbc.symm hza hzb hab
        (by rw [G.symm]; exact hcdz.1) hza_adj eab (by rw [G.symm]; exact nac) (by rw [G.symm]; exact nbc) hzb_adj)
    . exact hltimes ((hasInduced_iso_right ltimesIsoK22K1JoinK1).mpr
        (hasInduced_join_k1_of_dom f z hinj hadj (fun i => by
        match i with
        | Fin.mk 0 _ => rw [G.symm]; exact hza_adj | Fin.mk 1 _ => rw [G.symm]; exact hzb_adj
        | Fin.mk 2 _ => rw [G.symm]; exact hcdz.1 | Fin.mk 3 _ => rw [G.symm]; exact hcdz.2)))
  let (Exists.intro x ecx) := hnoiso c; let (Exists.intro y edy) := hnoiso d
  have hcx : Ne c x := fun h => by subst h; rw [G.loopless] at ecx; exact Bool.noConfusion ecx
  have hdy : Ne d y := fun h => by subst h; rw [G.loopless] at edy; exact Bool.noConfusion edy
  have hax : Ne a x := fun h => by subst h; rw [G.symm, nac] at ecx; exact Bool.noConfusion ecx
  have hbx : Ne b x := fun h => by subst h; rw [G.symm, nbc] at ecx; exact Bool.noConfusion ecx
  have hxd : Ne x d := fun h => by subst h; rw [ncd] at ecx; exact Bool.noConfusion ecx
  have hay : Ne a y := fun h => by subst h; rw [G.symm, nad] at edy; exact Bool.noConfusion edy
  have hby : Ne b y := fun h => by subst h; rw [G.symm, nbd] at edy; exact Bool.noConfusion edy
  have hcy : Ne c y := fun h => by subst h; rw [G.symm, ncd] at edy; exact Bool.noConfusion edy
  have nxd : G.adj x d = false := by
    cases h1 : G.adj x d with
    | false => rfl | true => exact False.elim (hno_common x (And.intro (by rw [G.symm]; exact ecx) h1))
  have ncy : G.adj c y = false := by
    cases h1 : G.adj c y with
    | false => rfl
    | true => exact False.elim (hno_common y (And.intro (by rw [G.symm]; exact h1) (by rw [G.symm]; exact edy)))
  have hxy : Ne x y := fun h => by subst h; rw [G.symm, edy] at nxd; exact Bool.noConfusion nxd
  have hxab : G.adj x a = false /\ G.adj x b = false := by
    cases hxa : G.adj x a <;> cases hxb : G.adj x b
    . exact And.intro rfl rfl
    . exact False.elim (hp4 (hasInduced_p4_of_verts hcx hbc.symm hac.symm hbx.symm hax.symm hab.symm
        ecx hxb (by rw [G.symm]; exact eab) (by rw [G.symm]; exact nbc) (by rw [G.symm]; exact nac) hxa))
    . exact False.elim (hp4 (hasInduced_p4_of_verts hcx hac.symm hbc.symm hax.symm hbx.symm hab
        ecx hxa eab (by rw [G.symm]; exact nac) (by rw [G.symm]; exact nbc) hxb))
    . exact False.elim (hp3k1 (hasInduced_p3_k1_of_verts hax hac had hcx.symm hxd hcd
        (by rw [G.symm]; exact hxa) (by rw [G.symm]; exact ecx) nac nad nxd ncd))
  have hyab : G.adj y a = false /\ G.adj y b = false := by
    cases hya : G.adj y a <;> cases hyb : G.adj y b
    . exact And.intro rfl rfl
    . exact False.elim (hp4 (hasInduced_p4_of_verts hdy hbd.symm had.symm hby.symm hay.symm hab.symm
        edy hyb (by rw [G.symm]; exact eab) (by rw [G.symm]; exact nbd) (by rw [G.symm]; exact nad) hya))
    . exact False.elim (hp4 (hasInduced_p4_of_verts hdy had.symm hbd.symm hay.symm hby.symm hab
        edy hya eab (by rw [G.symm]; exact nad) (by rw [G.symm]; exact nbd) hyb))
    . exact False.elim (hp3k1 (hasInduced_p3_k1_of_verts hay had hac hdy.symm hcy.symm hcd.symm
        (by rw [G.symm]; exact hya) (by rw [G.symm]; exact edy) nad nac
        (by rw [G.symm]; exact ncy) (by rw [G.symm]; exact ncd)))
  cases hxy_adj : G.adj x y
  . exact h3k2 (hasInduced_3k2_of_verts eab ecx edy nac (by rw [G.symm]; exact hxab.1) nad
      (by rw [G.symm]; exact hyab.1) nbc (by rw [G.symm]; exact hxab.2) nbd (by rw [G.symm]; exact hyab.2)
      ncd ncy nxd hxy_adj hab hcx hdy hac hax had hay hbc hbx hbd hby hcd hcy hxd hxy)
  . exact hp4 (hasInduced_p4_of_verts hcx hcy hcd hxy hxd hdy.symm
      ecx hxy_adj (by rw [G.symm]; exact edy) ncy ncd nxd)

/-- **Theorem 9 (Inline `[1]`):** A graph `H` has structural decomposition
`(K_{s_1} u ... u K_{p_1,q_1} u ...) v K_r` iff `H` is
`(P_4, paw u K_1, diamond u K_1, W_hat_4, K_{2,2,2})`-free. -/
theorem theorem9_iff {n : Nat} (H : FinGraph n) :
    (exists t k : Nat, HasStructDecomp H t k) <->
    (IsFree (pathGraph 4) H /\
     IsFree (pawGraph.union (completeGraph 1)) H /\
     IsFree (diamondGraph.union (completeGraph 1)) H /\
     IsFree wHat4Graph H /\
     IsFree (completeTripartite 2 2 2) H) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . let (Exists.intro t (Exists.intro k hs)) := h
    have hu : HasUnionDecomp (nonDomGraph H) t k :=
      (hasStructDecomp_iff_nonDom_hasUnionDecomp H).mp hs
    have hf := prop7_fwd hu
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    . exact (isFree_nonDom_iff H (pathGraph 4) hasNoDomVertex_pathGraph4).mpr hf.1
    . exact (isFree_nonDom_iff H _ (hasNoDomVertex_union pawGraph (completeGraph 1) (by omega) (by omega))).mpr
        (isFree_of_hasInduced (hasInduced_union_left pawGraph (completeGraph 1)) hf.2.1)
    . exact (isFree_nonDom_iff H _
        (hasNoDomVertex_union diamondGraph (completeGraph 1) (by omega) (by omega))).mpr
        (isFree_of_hasInduced (hasInduced_union_left diamondGraph (completeGraph 1)) hf.2.2)
    . exact (isFree_nonDom_iff H wHat4Graph hasNoDomVertex_wHat4).mpr
        (isFree_of_hasInduced hasInduced_wHat4_diamond hf.2.2)
    . exact (isFree_nonDom_iff H (completeTripartite 2 2 2) hasNoDomVertex_k222).mpr
        (isFree_of_hasInduced hasInduced_k222_diamond hf.2.2)
  . let H' := nonDomGraph H
    have hp4' : IsFree (pathGraph 4) H' :=
      (isFree_nonDom_iff H (pathGraph 4) hasNoDomVertex_pathGraph4).mp h.1
    have hpawk1' : IsFree (pawGraph.union (completeGraph 1)) H' :=
      (isFree_nonDom_iff H _ (hasNoDomVertex_union pawGraph (completeGraph 1) (by omega) (by omega))).mp h.2.1
    have hdiak1' : IsFree (diamondGraph.union (completeGraph 1)) H' :=
      (isFree_nonDom_iff H _
        (hasNoDomVertex_union diamondGraph (completeGraph 1) (by omega) (by omega))).mp h.2.2.1
    have hw4' : IsFree wHat4Graph H' :=
      (isFree_nonDom_iff H wHat4Graph hasNoDomVertex_wHat4).mp h.2.2.2.1
    have hk222' : IsFree (completeTripartite 2 2 2) H' :=
      (isFree_nonDom_iff H (completeTripartite 2 2 2) hasNoDomVertex_k222).mp h.2.2.2.2
    let G' := H'.compl
    have hnoiso : forall v, exists w, G'.adj v w = true := by
      intro v
      let (Exists.intro w (And.intro hvw nadj)) := nonDomGraph_hasNoDom H v
      refine Exists.intro w ?_
      dsimp only [G', FinGraph.compl]; rw [beq_false_of_ne hvw, nadj]; rfl
    have hp4G : IsFree (pathGraph 4) G' :=
      (isFree_iso_right pathGraph4ComplIso).mp ((isFree_compl_iff H' (pathGraph 4)).mpr hp4')
    have hdartG : IsFree dartGraph G' :=
      (isFree_compl_iff H' _).mpr ((isFree_iso_right (finGraphUnionComm pawGraph (completeGraph 1))).mp hpawk1')
    have hltimesG : IsFree ltimesGraph G' := (isFree_compl_iff H' _).mpr hdiak1'
    have hk2p3G : IsFree ((completeGraph 2).union (pathGraph 3)) G' := by
      have h1 := (isFree_compl_iff H' wHat4Graph).mpr hw4'; rw [wHat4Graph_compl] at h1; exact h1
    have h3k2G : IsFree (graphRep 3 (completeGraph 2)) G' :=
      (isFree_iso_right (completeTripartiteDiagComplIso 2)).mp
        ((isFree_compl_iff H' (completeTripartite 2 2 2)).mpr hk222')
    have hres := no_iso_forb_imp_p3k1_k22k1_free G' hnoiso hp4G hdartG hltimesG hk2p3G h3k2G
    have hpaw' : IsFree pawGraph H' := by
      have h1 : IsFree ((completeGraph 1).union (pathGraph 3)) G' :=
        (isFree_iso_right (finGraphUnionComm (pathGraph 3) (completeGraph 1))).mp hres.1
      have h2 := (isFree_compl_iff G' ((completeGraph 1).union (pathGraph 3))).mpr h1
      dsimp only [G'] at h2; rw [finGraph_compl_compl] at h2; exact h2
    have hdia' : IsFree diamondGraph H' := by
      have h1 : IsFree ((emptyGraph 2).union (completeGraph 2)) G' :=
        (isFree_iso_right (finGraphUnionComm (completeGraph 2) (emptyGraph 2))).mp hres.2
      have h2 := (isFree_compl_iff G' ((emptyGraph 2).union (completeGraph 2))).mpr h1
      dsimp only [G'] at h2; rw [finGraph_compl_compl] at h2; exact h2
    let (Exists.intro t (Exists.intro k hu)) := (prop7_iff H').mpr (And.intro hp4' (And.intro hpaw' hdia'))
    exact Exists.intro t (Exists.intro k ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mpr hu))

/-! ## Section 5: Connected `P_4`-Free Join Extension (Corollary 17 & Proposition 18) -/

/-- **Inline `[1]` Proposition 5 (Seinsche Join Extension):** If `G` is connected and `P_4`-free,
and `H` is a disconnected induced subgraph of `G` with `m >= 2` vertices, then `G` contains
`H v K_1` as an induced subgraph. -/
theorem connected_p4Free_disconnected_induced_implies_join_K1 {n m : Nat}
    (G : FinGraph n) (H : FinGraph m)
    (hconn : CGraph.IsConnected G.toCGraph)
    (hp4 : IsFree (pathGraph 4) G)
    (hm : 2 <= m)
    (hdisc : Not (CGraph.IsConnected H.toCGraph))
    (hind : HasInducedSubgraph G H) :
    HasInducedSubgraph G (H.join (completeGraph 1)) := by
  let (Exists.intro f (And.intro hinj hadj)) := hind
  have hn2 : 2 <= G.toCGraph.verts.length := by
    have hle : m <= n := by
      have hmap_nd : ((List.finRange m).map f).Nodup :=
        nodup_map_of_inj hinj (List.nodup_finRange m)
      have hlen := length_le_of_nodup_subset hmap_nd (fun x _ => List.mem_finRange x)
      simpa using hlen
    simpa [FinGraph.toCGraph] using Nat.le_trans hm hle
  have hp4C : IsP4Free G.toCGraph := (isP4Free_iff_isFree_pathGraph4 G).mpr hp4
  let (Exists.intro W (And.intro (Exists.intro u0 (And.intro _ hWu0))
      (And.intro (Exists.intro v0 (And.intro _ hWv0)) hsplit))) :=
    seinsche_split G.toCGraph.verts.length G.toCGraph (Nat.le_refl _) hp4C hn2
  rcases hsplit with hunion | hjoin
  . exfalso
    let (Exists.intro a (And.intro ha (Exists.intro b (And.intro hb (And.intro hWa (And.intro hWb hab)))))) :=
      ((CGraph.isConnected_iff_no_cut G.toCGraph).mp hconn).2 W
        (Exists.intro u0 (And.intro (List.mem_finRange u0) hWu0))
        (Exists.intro v0 (And.intro (List.mem_finRange v0) hWv0))
    have hne : Ne (W a) (W b) := by rw [hWa, hWb]; exact fun h => Bool.noConfusion h
    have hf := hunion a ha b hb hne
    rw [hf] at hab; exact Bool.noConfusion hab
  . by_cases hallT : forall i : Fin m, W (f i) = true
    . exact hasInduced_join_k1_of_dom f v0 hinj hadj (fun i =>
        hjoin (f i) (List.mem_finRange _) v0 (List.mem_finRange _)
          (by rw [hallT i, hWv0]; exact fun h => Bool.noConfusion h))
    . by_cases hallF : forall i : Fin m, W (f i) = false
      . exact hasInduced_join_k1_of_dom f u0 hinj hadj (fun i =>
          hjoin (f i) (List.mem_finRange _) u0 (List.mem_finRange _)
            (by rw [hallF i, hWu0]; exact fun h => Bool.noConfusion h))
      . exfalso
        have hexF : exists iF : Fin m, W (f iF) = false := by
          cases hd : (List.finRange m).all (fun i => W (f i)) with
          | true => exact False.elim (hallT (fun i => List.all_eq_true.mp hd i (List.mem_finRange i)))
          | false =>
            let (Exists.intro i (And.intro _ hif)) := List.all_eq_false.mp hd
            exact Exists.intro i (Bool.eq_false_iff.mpr hif)
        have hexT : exists iT : Fin m, W (f iT) = true := by
          cases hd : (List.finRange m).all (fun i => !(W (f i))) with
          | true =>
            exact False.elim (hallF (fun i => by
              have h1 := List.all_eq_true.mp hd i (List.mem_finRange i); simpa using h1))
          | false =>
            let (Exists.intro i (And.intro _ hif)) := List.all_eq_false.mp hd
            cases hW : W (f i) with
            | true => exact Exists.intro i hW
            | false => simp [hW] at hif
        let (Exists.intro iF hiF) := hexF
        let (Exists.intro iT hiT) := hexT
        apply hdisc
        refine And.intro (fun hnil => by
          have hlen : (List.finRange m).length = 0 := by dsimp only [FinGraph.toCGraph] at hnil; rw [hnil]; rfl
          rw [List.length_finRange] at hlen; omega) ?_
        intro a _ b _
        have hstep : forall x y : Fin m, Ne (W (f x)) (W (f y)) -> H.toCGraph.adj x y = true := by
          intro x y hne
          dsimp only [FinGraph.toCGraph]; rw [hadj x y]
          exact hjoin (f x) (List.mem_finRange _) (f y) (List.mem_finRange _) hne
        cases hWa : W (f a) <;> cases hWb : W (f b)
        . exact Nonempty.intro (CGraph.Walk.cons (List.mem_finRange a)
            (hstep a iT (by rw [hWa, hiT]; exact fun h => Bool.noConfusion h))
            (CGraph.Walk.cons (List.mem_finRange iT)
              (hstep iT b (by rw [hiT, hWb]; exact fun h => Bool.noConfusion h))
              (CGraph.Walk.nil (List.mem_finRange b))))
        . exact Nonempty.intro (CGraph.Walk.cons (List.mem_finRange a)
            (hstep a b (by rw [hWa, hWb]; exact fun h => Bool.noConfusion h))
            (CGraph.Walk.nil (List.mem_finRange b)))
        . exact Nonempty.intro (CGraph.Walk.cons (List.mem_finRange a)
            (hstep a b (by rw [hWa, hWb]; exact fun h => Bool.noConfusion h))
            (CGraph.Walk.nil (List.mem_finRange b)))
        . exact Nonempty.intro (CGraph.Walk.cons (List.mem_finRange a)
            (hstep a iF (by rw [hWa, hiF]; exact fun h => Bool.noConfusion h))
            (CGraph.Walk.cons (List.mem_finRange iF)
              (hstep iF b (by rw [hiF, hWb]; exact fun h => Bool.noConfusion h))
              (CGraph.Walk.nil (List.mem_finRange b))))

private theorem not_isConnected_union {m1 m2 : Nat} (G1 : FinGraph m1) (G2 : FinGraph m2)
    (h1 : 0 < m1) (h2 : 0 < m2) :
    Not (CGraph.IsConnected (G1.union G2).toCGraph) := by
  intro hconn
  let W : Fin (m1 + m2) -> Bool := fun i => decide (i.val < m1)
  let (Exists.intro a (And.intro _ (Exists.intro b (And.intro _ (And.intro hWa (And.intro hWb hab)))))) :=
    ((CGraph.isConnected_iff_no_cut (G1.union G2).toCGraph).mp hconn).2 W
      (Exists.intro (Fin.mk 0 (by omega)) (And.intro (List.mem_finRange _) (decide_eq_true h1)))
      (Exists.intro (Fin.mk m1 (by omega)) (And.intro (List.mem_finRange _) (decide_eq_false (by dsimp only; omega))))
  have ha : a.val < m1 := of_decide_eq_true hWa
  have hb : Not (b.val < m1) := of_decide_eq_false hWb
  dsimp only [FinGraph.toCGraph, FinGraph.union] at hab
  simp only [ha, hb, dite_true, dite_false] at hab
  exact Bool.noConfusion hab

/-- Core equivalence for connected `P_4`-free graphs: `(dart, ltimes)`-free iff
`(P_3 u K_1, K_2 u 2 K_1)`-free. -/
theorem connected_p4_dart_ltimes_iff {n : Nat} (G : FinGraph n)
    (hconn : CGraph.IsConnected G.toCGraph) :
    (IsFree (pathGraph 4) G /\ IsFree dartGraph G /\ IsFree ltimesGraph G) <->
    (IsFree (pathGraph 4) G /\
     IsFree ((pathGraph 3).union (completeGraph 1)) G /\
     IsFree ((completeGraph 2).union (emptyGraph 2)) G) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . refine And.intro h.1 (And.intro ?_ ?_)
    . intro hp3k1
      have hjoin := connected_p4Free_disconnected_induced_implies_join_K1 G
        ((pathGraph 3).union (completeGraph 1)) hconn h.1 (by omega)
        (not_isConnected_union (pathGraph 3) (completeGraph 1) (by omega) (by omega)) hp3k1
      exact h.2.1 ((hasInduced_iso_right dartIsoP3K1JoinK1).mpr hjoin)
    . intro hk22k1
      have hjoin := connected_p4Free_disconnected_induced_implies_join_K1 G
        ((completeGraph 2).union (emptyGraph 2)) hconn h.1 (by omega)
        (not_isConnected_union (completeGraph 2) (emptyGraph 2) (by omega) (by omega)) hk22k1
      exact h.2.2 ((hasInduced_iso_right ltimesIsoK22K1JoinK1).mpr hjoin)
  . refine And.intro h.1 (And.intro ?_ ?_)
    . intro hdart
      exact h.2.1 (hasInducedSubgraph_trans (hasInduced_join_left _ _)
        ((hasInduced_iso_right dartIsoP3K1JoinK1).mp hdart))
    . intro hlt
      exact h.2.2 (hasInducedSubgraph_trans (hasInduced_join_left _ _)
        ((hasInduced_iso_right ltimesIsoK22K1JoinK1).mp hlt))

/-- For connected graphs, `(P_4, dart, ltimes)`-free implies `(P_3 u K_2, 3 K_2)`-free. -/
theorem connected_p4_dart_ltimes_imp_p3k2_3k2 {n : Nat} (G : FinGraph n)
    (hconn : CGraph.IsConnected G.toCGraph)
    (h : IsFree (pathGraph 4) G /\ IsFree dartGraph G /\ IsFree ltimesGraph G) :
    IsFree ((pathGraph 3).union (completeGraph 2)) G /\
    IsFree (graphRep 3 (completeGraph 2)) G := by
  have h1 := (connected_p4_dart_ltimes_iff G hconn).mp h
  exact And.intro
    (isFree_of_hasInduced hasInduced_p3k2_p3k1 h1.2.1)
    (isFree_of_hasInduced hasInduced_3k2_k22k1 h1.2.2)

/-- **Corollary 17 (Inline `[1]`):** For connected `G`, `G` is `(P_4, dart, ltimes, K_{3,3,3})`-free
iff `G` is `(P_4, P_3 u K_1, K_2 u 2 K_1, K_{3,3,3})`-free. -/
theorem corollary17_connected_iff {n : Nat} (G : FinGraph n)
    (hconn : CGraph.IsConnected G.toCGraph) :
    (IsFree (pathGraph 4) G /\ IsFree dartGraph G /\ IsFree ltimesGraph G /\
     IsFree (completeTripartite 3 3 3) G) <->
    (IsFree (pathGraph 4) G /\
     IsFree ((pathGraph 3).union (completeGraph 1)) G /\
     IsFree ((completeGraph 2).union (emptyGraph 2)) G /\
     IsFree (completeTripartite 3 3 3) G) := by
  have h := connected_p4_dart_ltimes_iff G hconn
  refine Iff.intro (fun x => ?_) (fun x => ?_)
  . have y := h.mp (And.intro x.1 (And.intro x.2.1 x.2.2.1))
    exact And.intro y.1 (And.intro y.2.1 (And.intro y.2.2 x.2.2.2))
  . have y := h.mpr (And.intro x.1 (And.intro x.2.1 x.2.2.1))
    exact And.intro y.1 (And.intro y.2.1 (And.intro y.2.2 x.2.2.2))

/-- **Proposition 18 (Inline `[1]`):** For connected `G`, `G` is
`(P_4, dart, ltimes, (P_3 u 2 K_3)^c)`-free iff `G` is
`(P_4, P_3 u K_1, K_2 u 2 K_1, (P_3 u 2 K_3)^c)`-free. -/
theorem proposition18_connected_iff {n : Nat} (G : FinGraph n)
    (hconn : CGraph.IsConnected G.toCGraph) :
    (IsFree (pathGraph 4) G /\ IsFree dartGraph G /\ IsFree ltimesGraph G /\
     IsFree (((pathGraph 3).union (graphRep 2 (completeGraph 3))).compl) G) <->
    (IsFree (pathGraph 4) G /\
     IsFree ((pathGraph 3).union (completeGraph 1)) G /\
     IsFree ((completeGraph 2).union (emptyGraph 2)) G /\
     IsFree (((pathGraph 3).union (graphRep 2 (completeGraph 3))).compl) G) := by
  have h := connected_p4_dart_ltimes_iff G hconn
  refine Iff.intro (fun x => ?_) (fun x => ?_)
  . have y := h.mp (And.intro x.1 (And.intro x.2.1 x.2.2.1))
    exact And.intro y.1 (And.intro y.2.1 (And.intro y.2.2 x.2.2.2))
  . have y := h.mpr (And.intro x.1 (And.intro x.2.1 x.2.2.1))
    exact And.intro y.1 (And.intro y.2.1 (And.intro y.2.2 x.2.2.2))

end PNP.BarrettVHL05
