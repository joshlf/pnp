/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BarrettVHL05BilinearRankCore
import PNP.BarrettVHL05StructuralForbCore

/-!
# Finite-Field Forbidden-Subgraph Characterization for Minimum Rank Two (`BarrettVHL05`)

This module proves the finite-field forbidden-subgraph theorems of Barrett, van der Holst,
and Loewy (2005), *"Graphs whose minimal rank is two: The finite fields case"*
(*Electronic Journal of Linear Algebra*, Vol. 14, pp. 32--42), in pure Lean 4 Core
without Mathlib.

## Contents

1. Parameterized forbidden-subgraph families for odd and characteristic-2 finite fields,
   together with a unified slot-counting pigeonhole bound on `HasUnionDecomp H t k`.
2. **Proposition 8:** Union-decomposition characterization for `(0, m + 1)` or `(2, m)`
   via 7 forbidden induced subgraphs (`3 K_3`, `K_2 u 2 K_1 u m P_3`, `K_1 u (m + 1) P_3`,
   `(m + 2) K_2 u K_1`, `P_4`, `paw`, `diamond`).
3. **Theorem 10 & Theorem 11:** Complete 9-graph forbidden-subgraph characterization of
   `mr(F_q, G) <= 2` for every finite field of odd order `q = 2 * m + 1`, with explicit
   `GF(3)` and `GF(5)` specializations.
4. **Proposition 13, Theorem 14, & Theorem 15:** Union-decomposition, explicit inline
   structural characterization (`Theorem 14`), and 10-graph forbidden-subgraph
   characterization of `mr(F_{2h}, G) <= 2` for every finite field of characteristic 2,
   with explicit `GF(4)` specialization.
5. **Theorem 16:** Exact 7-graph reduction over `GF(2)` (`P_4`, `dart`, `ltimes`,
   `P_3 u K_2`, `3 K_2`, `P_3 v P_3`, `(P_3 u 2 K_1)^c`).
6. **Theorems 19, 20, & 21:** Connected-graph reductions dropping `P_3 u K_2` and `3 K_2`
   (7 graphs for odd `q`, 8 graphs for char 2, and 5 graphs for `GF(2)`).
7. Concrete separation witnesses (`(P_3 u 2 K_1)^c`, `(3 K_2 u K_1)^c`, `K_{3,3,3}`,
   `(P_3 u 2 K_3)^c`), general finite-field separation `exists_graph_separating_fields`,
   and a disconnectedness witness showing connectedness is essential in Theorems 19--21.
-/

namespace PNP.BarrettVHL05

open PNP.Hughes06
open PNP.DingK06

/-! ## Section 1: Forbidden-Subgraph Families and Unified Slot-Counting Bound -/

/-- Canonical disjoint-union block graph `a K_3 u b P_3 u c K_2 u d K_1` used by the
unified slot-counting bound. -/
def blockGraph (a b c d : Nat) : FinGraph (a * 3 + b * 3 + (c * 2 + d)) :=
  ((graphRep a (completeGraph 3)).union (graphRep b (pathGraph 3))).union
    ((graphRep c (completeGraph 2)).union (emptyGraph d))

/-- Odd-characteristic forbidden complement graph `(m + 2) K_2 u K_1`. -/
def forbOddEdge (m : Nat) : FinGraph ((m + 2) * 2 + 1) :=
  (graphRep (m + 2) (completeGraph 2)).union (completeGraph 1)

/-- Odd-characteristic forbidden complement graph `K_2 u (2 K_1 u m P_3)`. -/
def forbOddMix (m : Nat) : FinGraph (2 + (2 + m * 3)) :=
  (completeGraph 2).union ((emptyGraph 2).union (graphRep m (pathGraph 3)))

/-- Odd-characteristic forbidden complement graph `K_1 u (m + 1) P_3`. -/
def forbOddBip (m : Nat) : FinGraph (1 + (m + 1) * 3) :=
  (completeGraph 1).union (graphRep (m + 1) (pathGraph 3))

/-- Characteristic-2 forbidden complement graph `P_3 u 2 K_3`. -/
def forbChar2P3K3 : FinGraph (3 + 2 * 3) :=
  (pathGraph 3).union (graphRep 2 (completeGraph 3))

/-- Characteristic-2 forbidden complement graph `(h + 1) K_2 u (h + 1) K_1`. -/
def forbChar2EdgeIso (h : Nat) : FinGraph ((h + 1) * 2 + (h + 1)) :=
  (graphRep (h + 1) (completeGraph 2)).union (emptyGraph (h + 1))

/-- Characteristic-2 forbidden complement graph `P_3 u (h K_2 u K_1)`. -/
def forbChar2P3EdgeIso (h : Nat) : FinGraph (3 + (h * 2 + 1)) :=
  (pathGraph 3).union ((graphRep h (completeGraph 2)).union (completeGraph 1))

/-- Characteristic-2 forbidden complement graph `2 K_3 u (2 * h) K_1`. -/
def forbChar2K3Iso (h : Nat) : FinGraph (2 * 3 + 2 * h) :=
  (graphRep 2 (completeGraph 3)).union (emptyGraph (2 * h))

/-- Characteristic-2 forbidden complement graph `h P_3 u 2 K_1`. -/
def forbChar2P3Iso (h : Nat) : FinGraph (h * 3 + 2) :=
  (graphRep h (pathGraph 3)).union (emptyGraph 2)

private def graphRepCastIso {r1 r2 m : Nat} (H : FinGraph m) (h : r1 = r2) :
    FinGraphIso (graphRep r1 H) (graphRep r2 H) := by
  subst h; exact finGraphIsoRefl (graphRep r1 H)

private def finGraphIsoZeroRight {n m : Nat} (G : FinGraph n) (E : FinGraph m) (hm : m = 0) :
    FinGraphIso (G.union E) G where
  toFun i := Fin.mk i.val (by omega)
  invFun i := Fin.mk i.val (by omega)
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj i j := by
    dsimp only [FinGraph.union]
    have hi : i.val < n := by omega
    have hj : j.val < n := by omega
    simp only [hi, hj, dite_true]

private def finGraphIsoZeroLeft {n m : Nat} (E : FinGraph m) (G : FinGraph n) (hm : m = 0) :
    FinGraphIso (E.union G) G :=
  finGraphIsoTrans (finGraphUnionComm E G) (finGraphIsoZeroRight G E hm)

private def sumInlOpt {alpha_T beta_T : Type} : Sum alpha_T beta_T -> Option alpha_T
  | Sum.inl a => some a
  | Sum.inr _ => none

private def sumInrOpt {alpha_T beta_T : Type} : Sum alpha_T beta_T -> Option beta_T
  | Sum.inl _ => none
  | Sum.inr b => some b

private theorem nodup_filterMap_inl {alpha_T beta_T : Type} :
    forall {l : List (Sum alpha_T beta_T)}, l.Nodup ->
      (l.filterMap sumInlOpt).Nodup
  | [], _ => List.nodup_nil
  | Sum.inl a :: rest, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.filterMap_cons, sumInlOpt]
    refine List.nodup_cons.mpr (And.intro ?_ (nodup_filterMap_inl hnd'.2))
    intro hmem
    let (Exists.intro s (And.intro hs heq)) := List.mem_filterMap.mp hmem
    cases s with
    | inl a' =>
      dsimp only [sumInlOpt] at heq; injection heq with ha; rw [ha] at hs; exact hnd'.1 hs
    | inr _ => dsimp only [sumInlOpt] at heq; cases heq
  | Sum.inr _ :: rest, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.filterMap_cons, sumInlOpt]
    exact nodup_filterMap_inl hnd'.2

private theorem nodup_filterMap_inr {alpha_T beta_T : Type} :
    forall {l : List (Sum alpha_T beta_T)}, l.Nodup ->
      (l.filterMap sumInrOpt).Nodup
  | [], _ => List.nodup_nil
  | Sum.inl _ :: rest, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.filterMap_cons, sumInrOpt]
    exact nodup_filterMap_inr hnd'.2
  | Sum.inr b :: rest, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.filterMap_cons, sumInrOpt]
    refine List.nodup_cons.mpr (And.intro ?_ (nodup_filterMap_inr hnd'.2))
    intro hmem
    let (Exists.intro s (And.intro hs heq)) := List.mem_filterMap.mp hmem
    cases s with
    | inl _ => dsimp only [sumInrOpt] at heq; cases heq
    | inr b' =>
      dsimp only [sumInrOpt] at heq; injection heq with hb; rw [hb] at hs; exact hnd'.1 hs

private theorem length_filterMap_sum {alpha_T beta_T : Type} :
    forall (l : List (Sum alpha_T beta_T)),
      (l.filterMap sumInlOpt).length + (l.filterMap sumInrOpt).length = l.length
  | [] => rfl
  | Sum.inl _ :: rest => by
    simp only [List.filterMap_cons, sumInlOpt, sumInrOpt, List.length_cons]
    have ih := length_filterMap_sum rest
    omega
  | Sum.inr _ :: rest => by
    simp only [List.filterMap_cons, sumInlOpt, sumInrOpt, List.length_cons]
    have ih := length_filterMap_sum rest
    omega

private def slotOfRole {t k : Nat} :
    (r : DecompRole t k) -> Ne r DecompRole.dom -> Sum (Fin t) (Fin k)
  | .dom, h => False.elim (h rfl)
  | .clique s, _ => Sum.inl s
  | .bipL s, _ => Sum.inr s
  | .bipR s, _ => Sum.inr s

private theorem roleSlot_eq_slotOfRole {t k : Nat} :
    forall (r : DecompRole t k) (hr : Ne r DecompRole.dom),
      roleSlot r = some (slotOfRole r hr)
  | .dom, h => False.elim (h rfl)
  | .clique _, _ => rfl
  | .bipL _, _ => rfl
  | .bipR _, _ => rfl

private def extractInl {alpha_T beta_T : Type} :
    (s : Sum alpha_T beta_T) -> (exists a, s = Sum.inl a) -> alpha_T
  | Sum.inl a, _ => a
  | Sum.inr _, h => False.elim (by let (Exists.intro _ heq) := h; cases heq)

private theorem eq_inl_extractInl {alpha_T beta_T : Type} :
    forall (s : Sum alpha_T beta_T) (h : exists a, s = Sum.inl a),
      s = Sum.inl (extractInl s h)
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => False.elim (by let (Exists.intro _ heq) := h; cases heq)

private def extractInr {alpha_T beta_T : Type} :
    (s : Sum alpha_T beta_T) -> (exists b, s = Sum.inr b) -> beta_T
  | Sum.inr b, _ => b
  | Sum.inl _, h => False.elim (by let (Exists.intro _ heq) := h; cases heq)

private theorem eq_inr_extractInr {alpha_T beta_T : Type} :
    forall (s : Sum alpha_T beta_T) (h : exists b, s = Sum.inr b),
      s = Sum.inr (extractInr s h)
  | Sum.inr _, _ => rfl
  | Sum.inl _, h => False.elim (by let (Exists.intro _ heq) := h; cases heq)

private theorem blockGraph_adj_k3 {a b c d : Nat} (i : Fin a) (r1 r2 : Fin 3) (hne : Ne r1 r2) :
    (blockGraph a b c d).adj
      (Fin.mk (i.val * 3 + r1.val) (by omega))
      (Fin.mk (i.val * 3 + r2.val) (by omega)) = true := by
  have hi := i.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
  have hlt1 : i.val * 3 + r1.val < a * 3 := by omega
  have hlt2 : i.val * 3 + r2.val < a * 3 := by omega
  have hlt1' : i.val * 3 + r1.val < a * 3 + b * 3 := by omega
  have hlt2' : i.val * 3 + r2.val < a * 3 + b * 3 := by omega
  dsimp only [blockGraph, FinGraph.union, graphRep, completeGraph]
  simp only [hlt1', hlt2', hlt1, hlt2, dite_true]
  have hpos : (0 : Nat) < 3 := by omega
  simp only [hpos, dite_true]
  have hq1 : (i.val * 3 + r1.val) / 3 = i.val := by omega
  have hq2 : (i.val * 3 + r2.val) / 3 = i.val := by omega
  simp only [hq1, hq2, beq_self_eq_true, ite_true]
  have hne_fin : Ne (Fin.mk ((i.val * 3 + r1.val) % 3) (Nat.mod_lt _ hpos))
      (Fin.mk ((i.val * 3 + r2.val) % 3) (Nat.mod_lt _ hpos)) := fun h =>
    hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
  rw [beq_false_of_ne hne_fin]; rfl

private theorem blockGraph_adj_p3_01 {a b c d : Nat} (i : Fin b) :
    (blockGraph a b c d).adj
      (Fin.mk (a * 3 + (i.val * 3 + 0)) (by omega))
      (Fin.mk (a * 3 + (i.val * 3 + 1)) (by omega)) = true := by
  have hlt1 : a * 3 + (i.val * 3 + 0) < a * 3 + b * 3 := by omega
  have hlt2 : a * 3 + (i.val * 3 + 1) < a * 3 + b * 3 := by omega
  have hn1 : Not (a * 3 + (i.val * 3 + 0) < a * 3) := by omega
  have hn2 : Not (a * 3 + (i.val * 3 + 1) < a * 3) := by omega
  dsimp only [blockGraph, FinGraph.union, graphRep, pathGraph]
  simp only [hlt1, hlt2, hn1, hn2, dite_true, dite_false]
  have hpos : (0 : Nat) < 3 := by omega
  simp only [hpos, dite_true]
  have hq1 : (a * 3 + (i.val * 3 + 0) - a * 3) / 3 = i.val := by omega
  have hq2 : (a * 3 + (i.val * 3 + 1) - a * 3) / 3 = i.val := by omega
  simp only [hq1, hq2, beq_self_eq_true, ite_true]
  exact decide_eq_true (Or.inl (by omega))

private theorem blockGraph_adj_p3_12 {a b c d : Nat} (i : Fin b) :
    (blockGraph a b c d).adj
      (Fin.mk (a * 3 + (i.val * 3 + 1)) (by omega))
      (Fin.mk (a * 3 + (i.val * 3 + 2)) (by omega)) = true := by
  have hlt1 : a * 3 + (i.val * 3 + 1) < a * 3 + b * 3 := by omega
  have hlt2 : a * 3 + (i.val * 3 + 2) < a * 3 + b * 3 := by omega
  have hn1 : Not (a * 3 + (i.val * 3 + 1) < a * 3) := by omega
  have hn2 : Not (a * 3 + (i.val * 3 + 2) < a * 3) := by omega
  dsimp only [blockGraph, FinGraph.union, graphRep, pathGraph]
  simp only [hlt1, hlt2, hn1, hn2, dite_true, dite_false]
  have hpos : (0 : Nat) < 3 := by omega
  simp only [hpos, dite_true]
  have hq1 : (a * 3 + (i.val * 3 + 1) - a * 3) / 3 = i.val := by omega
  have hq2 : (a * 3 + (i.val * 3 + 2) - a * 3) / 3 = i.val := by omega
  simp only [hq1, hq2, beq_self_eq_true, ite_true]
  exact decide_eq_true (Or.inl (by omega))

private theorem blockGraph_adj_p3_02 {a b c d : Nat} (i : Fin b) :
    (blockGraph a b c d).adj
      (Fin.mk (a * 3 + (i.val * 3 + 0)) (by omega))
      (Fin.mk (a * 3 + (i.val * 3 + 2)) (by omega)) = false := by
  have hlt1 : a * 3 + (i.val * 3 + 0) < a * 3 + b * 3 := by omega
  have hlt2 : a * 3 + (i.val * 3 + 2) < a * 3 + b * 3 := by omega
  have hn1 : Not (a * 3 + (i.val * 3 + 0) < a * 3) := by omega
  have hn2 : Not (a * 3 + (i.val * 3 + 2) < a * 3) := by omega
  dsimp only [blockGraph, FinGraph.union, graphRep, pathGraph]
  simp only [hlt1, hlt2, hn1, hn2, dite_true, dite_false]
  have hpos : (0 : Nat) < 3 := by omega
  simp only [hpos, dite_true]
  have hq1 : (a * 3 + (i.val * 3 + 0) - a * 3) / 3 = i.val := by omega
  have hq2 : (a * 3 + (i.val * 3 + 2) - a * 3) / 3 = i.val := by omega
  simp only [hq1, hq2, beq_self_eq_true, ite_true]
  exact decide_eq_false (by omega)

private theorem blockGraph_adj_k2 {a b c d : Nat} (i : Fin c) :
    (blockGraph a b c d).adj
      (Fin.mk (a * 3 + b * 3 + (i.val * 2 + 0)) (by omega))
      (Fin.mk (a * 3 + b * 3 + (i.val * 2 + 1)) (by omega)) = true := by
  have hn1 : Not (a * 3 + b * 3 + (i.val * 2 + 0) < a * 3 + b * 3) := by omega
  have hn2 : Not (a * 3 + b * 3 + (i.val * 2 + 1) < a * 3 + b * 3) := by omega
  have hlt1 : a * 3 + b * 3 + (i.val * 2 + 0) - (a * 3 + b * 3) < c * 2 := by omega
  have hlt2 : a * 3 + b * 3 + (i.val * 2 + 1) - (a * 3 + b * 3) < c * 2 := by omega
  dsimp only [blockGraph, FinGraph.union, graphRep, completeGraph]
  simp only [hn1, hn2, hlt1, hlt2, dite_true, dite_false]
  have hpos : (0 : Nat) < 2 := by omega
  simp only [hpos, dite_true]
  have hi := i.isLt
  have hq1 : (a * 3 + b * 3 + (i.val * 2 + 0) - (a * 3 + b * 3)) / 2 = i.val := by omega
  have hq2 : (a * 3 + b * 3 + (i.val * 2 + 1) - (a * 3 + b * 3)) / 2 = i.val := by omega
  simp only [hq1, hq2, beq_self_eq_true, ite_true]
  have hne : Ne (Fin.mk ((a * 3 + b * 3 + (i.val * 2 + 0) - (a * 3 + b * 3)) % 2) (Nat.mod_lt _ hpos))
      (Fin.mk ((a * 3 + b * 3 + (i.val * 2 + 1) - (a * 3 + b * 3)) % 2) (Nat.mod_lt _ hpos)) := fun h => by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  rw [beq_false_of_ne hne]; rfl

private theorem blockGraph_adj_false_of_diff_block {a b c d : Nat}
    (x y : Fin (a * 3 + b * 3 + (c * 2 + d)))
    (hdiff :
      (x.val < a * 3 /\ a * 3 <= y.val) \/
      (a * 3 <= x.val /\ y.val < a * 3) \/
      (x.val < a * 3 + b * 3 /\ a * 3 + b * 3 <= y.val) \/
      (a * 3 + b * 3 <= x.val /\ y.val < a * 3 + b * 3) \/
      (a * 3 + b * 3 <= x.val /\ x.val < a * 3 + b * 3 + c * 2 /\ a * 3 + b * 3 + c * 2 <= y.val) \/
      (a * 3 + b * 3 + c * 2 <= x.val /\ a * 3 + b * 3 <= y.val /\ y.val < a * 3 + b * 3 + c * 2) \/
      (a * 3 + b * 3 + c * 2 <= x.val /\ a * 3 + b * 3 + c * 2 <= y.val) \/
      (x.val < a * 3 /\ y.val < a * 3 /\ x.val / 3 != y.val / 3) \/
      (a * 3 <= x.val /\ x.val < a * 3 + b * 3 /\ a * 3 <= y.val /\ y.val < a * 3 + b * 3 /\
        (x.val - a * 3) / 3 != (y.val - a * 3) / 3) \/
      (a * 3 + b * 3 <= x.val /\ x.val < a * 3 + b * 3 + c * 2 /\
        a * 3 + b * 3 <= y.val /\ y.val < a * 3 + b * 3 + c * 2 /\
        (x.val - (a * 3 + b * 3)) / 2 != (y.val - (a * 3 + b * 3)) / 2)) :
    (blockGraph a b c d).adj x y = false := by
  dsimp only [blockGraph, FinGraph.union, graphRep, emptyGraph]
  rcases hdiff with h | h | h | h | h | h | h | h | h | h
  . have hx := h.1; have hy := h.2
    by_cases hy' : y.val < a * 3 + b * 3
    . have hx' : x.val < a * 3 + b * 3 := by omega
      have hny : Not (y.val < a * 3) := by omega
      simp only [hx', hy', hx, hny, dite_true, dite_false]
    . have hx' : x.val < a * 3 + b * 3 := by omega
      simp only [hx', hy', dite_true, dite_false]
  . have hx := h.1; have hy := h.2
    by_cases hx' : x.val < a * 3 + b * 3
    . have hy' : y.val < a * 3 + b * 3 := by omega
      have hnx : Not (x.val < a * 3) := by omega
      simp only [hx', hy', hnx, hy, dite_true, dite_false]
    . have hy' : y.val < a * 3 + b * 3 := by omega
      simp only [hx', hy', dite_true, dite_false]
  . have hx := h.1; have hy := h.2
    have hny : Not (y.val < a * 3 + b * 3) := by omega
    simp only [hx, hny, dite_true, dite_false]
  . have hx := h.1; have hy := h.2
    have hnx : Not (x.val < a * 3 + b * 3) := by omega
    simp only [hnx, hy, dite_true, dite_false]
  . have hx1 := h.1; have hx2 := h.2.1; have hy := h.2.2
    have hnx : Not (x.val < a * 3 + b * 3) := by omega
    have hny : Not (y.val < a * 3 + b * 3) := by omega
    have hx' : x.val - (a * 3 + b * 3) < c * 2 := by omega
    have hny' : Not (y.val - (a * 3 + b * 3) < c * 2) := by omega
    simp only [hnx, hny, hx', hny', dite_true, dite_false]
  . have hx := h.1; have hy1 := h.2.1; have hy2 := h.2.2
    have hnx : Not (x.val < a * 3 + b * 3) := by omega
    have hny : Not (y.val < a * 3 + b * 3) := by omega
    have hnx' : Not (x.val - (a * 3 + b * 3) < c * 2) := by omega
    have hy' : y.val - (a * 3 + b * 3) < c * 2 := by omega
    simp only [hnx, hny, hnx', hy', dite_true, dite_false]
  . have hx := h.1; have hy := h.2
    have hnx : Not (x.val < a * 3 + b * 3) := by omega
    have hny : Not (y.val < a * 3 + b * 3) := by omega
    have hnx' : Not (x.val - (a * 3 + b * 3) < c * 2) := by omega
    have hny' : Not (y.val - (a * 3 + b * 3) < c * 2) := by omega
    simp only [hnx, hny, hnx', hny', dite_false]
  . have hx := h.1; have hy := h.2.1; have hq := h.2.2
    have hx' : x.val < a * 3 + b * 3 := by omega
    have hy' : y.val < a * 3 + b * 3 := by omega
    have hpos : (0 : Nat) < 3 := by omega
    have hbeq : (x.val / 3 == y.val / 3) = false := beq_false_of_ne (bne_iff_ne.mp hq)
    simp only [hx', hy', hx, hy, hpos, dite_true, hbeq, Bool.false_eq_true, ite_false]
  . have hx1 := h.1; have hx2 := h.2.1; have hy1 := h.2.2.1; have hy2 := h.2.2.2.1; have hq := h.2.2.2.2
    have hnx : Not (x.val < a * 3) := by omega
    have hny : Not (y.val < a * 3) := by omega
    have hpos : (0 : Nat) < 3 := by omega
    have hbeq : ((x.val - a * 3) / 3 == (y.val - a * 3) / 3) = false :=
      beq_false_of_ne (bne_iff_ne.mp hq)
    simp only [hx2, hy2, hnx, hny, hpos, dite_true, dite_false, hbeq, Bool.false_eq_true, ite_false]
  . have hx1 := h.1; have hx2 := h.2.1; have hy1 := h.2.2.1; have hy2 := h.2.2.2.1; have hq := h.2.2.2.2
    have hnx : Not (x.val < a * 3 + b * 3) := by omega
    have hny : Not (y.val < a * 3 + b * 3) := by omega
    have hx' : x.val - (a * 3 + b * 3) < c * 2 := by omega
    have hy' : y.val - (a * 3 + b * 3) < c * 2 := by omega
    have hpos : (0 : Nat) < 2 := by omega
    have hbeq : ((x.val - (a * 3 + b * 3)) / 2 == (y.val - (a * 3 + b * 3)) / 2) = false :=
      beq_false_of_ne (bne_iff_ne.mp hq)
    simp only [hnx, hny, hx', hy', hpos, dite_true, dite_false, hbeq, Bool.false_eq_true, ite_false]

/-- **Unified Slot-Counting Pigeonhole Bound:** If `H` admits a union decomposition into at most
`t` cliques and `k` complete bipartite graphs, and contains `blockGraph a b c d`
(`a K_3 u b P_3 u c K_2 u d K_1`) as an induced subgraph, then the `c` edges partition as
`c = c1 + c2` with `a + c1 <= t`, `b + c2 <= k`, and either all `d` isolated vertices occupy
distinct remaining clique slots (`a + c1 + d <= t`) or at least one occupies a free bipartite
slot (`b + c2 + 1 <= k`). -/
theorem unionDecomp_slot_bound {n t k a b c d : Nat} {H : FinGraph n}
    (hu : HasUnionDecomp H t k)
    (hind : HasInducedSubgraph H (blockGraph a b c d)) :
    exists c1 c2 : Nat,
      c1 + c2 = c /\ a + c1 <= t /\ b + c2 <= k /\
      (a + c1 + d <= t \/ b + c2 + 1 <= k) := by
  let (Exists.intro lbl (And.intro hnodom hlbl)) := hu
  let (Exists.intro f (And.intro hinj hadj)) := hind
  let idxK3 : Fin a -> Fin 3 -> Fin (a * 3 + b * 3 + (c * 2 + d)) :=
    fun i r => Fin.mk (i.val * 3 + r.val) (by omega)
  let idxP3 : Fin b -> Fin 3 -> Fin (a * 3 + b * 3 + (c * 2 + d)) :=
    fun i r => Fin.mk (a * 3 + (i.val * 3 + r.val)) (by omega)
  let idxK2 : Fin c -> Fin 2 -> Fin (a * 3 + b * 3 + (c * 2 + d)) :=
    fun i r => Fin.mk (a * 3 + b * 3 + (i.val * 2 + r.val)) (by omega)
  let idxK1 : Fin d -> Fin (a * 3 + b * 3 + (c * 2 + d)) :=
    fun i => Fin.mk (a * 3 + b * 3 + (c * 2 + i.val)) (by omega)
  let slotOf : Fin n -> Sum (Fin t) (Fin k) := fun v => slotOfRole (lbl v) (hnodom v)
  have hslot_eq : forall v : Fin n, roleSlot (lbl v) = some (slotOf v) :=
    fun v => roleSlot_eq_slotOfRole (lbl v) (hnodom v)
  have hne_f : forall x y, Ne x y -> Ne (f x) (f y) := fun x y hxy heq => hxy (hinj x y heq)
  have hK3_slot : forall i : Fin a, exists s : Fin t, slotOf (f (idxK3 i (Fin.mk 0 (by omega)))) = Sum.inl s := by
    intro i
    have e01 : H.adj (f (idxK3 i (Fin.mk 0 (by omega)))) (f (idxK3 i (Fin.mk 1 (by omega)))) = true := by
      rw [<- hadj]; exact blockGraph_adj_k3 i _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have e02 : H.adj (f (idxK3 i (Fin.mk 0 (by omega)))) (f (idxK3 i (Fin.mk 2 (by omega)))) = true := by
      rw [<- hadj]; exact blockGraph_adj_k3 i _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have e12 : H.adj (f (idxK3 i (Fin.mk 1 (by omega)))) (f (idxK3 i (Fin.mk 2 (by omega)))) = true := by
      rw [<- hadj]; exact blockGraph_adj_k3 i _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    let (Exists.intro s (And.intro hs _)) := roleSlot_clique_of_triangle hnodom hlbl e01 e02 e12
    have h1 := hslot_eq (f (idxK3 i (Fin.mk 0 (by omega))))
    rw [hs] at h1; dsimp only [roleSlot] at h1; injection h1 with h2
    exact Exists.intro s h2.symm
  have hP3_slot : forall i : Fin b, exists s : Fin k, slotOf (f (idxP3 i (Fin.mk 0 (by omega)))) = Sum.inr s := by
    intro i
    have h02ne : Ne (f (idxP3 i (Fin.mk 0 (by omega)))) (f (idxP3 i (Fin.mk 2 (by omega)))) :=
      hne_f _ _ (fun h => by have := congrArg Fin.val h; dsimp only [idxP3] at this; omega)
    have e01 : H.adj (f (idxP3 i (Fin.mk 0 (by omega)))) (f (idxP3 i (Fin.mk 1 (by omega)))) = true := by
      rw [<- hadj]; exact blockGraph_adj_p3_01 i
    have e12 : H.adj (f (idxP3 i (Fin.mk 1 (by omega)))) (f (idxP3 i (Fin.mk 2 (by omega)))) = true := by
      rw [<- hadj]; exact blockGraph_adj_p3_12 i
    have n02 : H.adj (f (idxP3 i (Fin.mk 0 (by omega)))) (f (idxP3 i (Fin.mk 2 (by omega)))) = false := by
      rw [<- hadj]; exact blockGraph_adj_p3_02 i
    let (Exists.intro s (And.intro hs _)) := roleSlot_bip_of_p3 hnodom hlbl h02ne e01 e12 n02
    have h1 := hslot_eq (f (idxP3 i (Fin.mk 0 (by omega))))
    rw [hs] at h1; injection h1 with h2
    exact Exists.intro s h2.symm
  let sK3 : Fin a -> Fin t := fun i =>
    extractInl (slotOf (f (idxK3 i (Fin.mk 0 (by omega))))) (hK3_slot i)
  have hsK3_eq : forall i : Fin a, slotOf (f (idxK3 i (Fin.mk 0 (by omega)))) = Sum.inl (sK3 i) :=
    fun i => eq_inl_extractInl (slotOf (f (idxK3 i (Fin.mk 0 (by omega))))) (hK3_slot i)
  let sP3 : Fin b -> Fin k := fun i =>
    extractInr (slotOf (f (idxP3 i (Fin.mk 0 (by omega))))) (hP3_slot i)
  have hsP3_eq : forall i : Fin b, slotOf (f (idxP3 i (Fin.mk 0 (by omega)))) = Sum.inr (sP3 i) :=
    fun i => eq_inr_extractInr (slotOf (f (idxP3 i (Fin.mk 0 (by omega))))) (hP3_slot i)
  let sK2 : Fin c -> Sum (Fin t) (Fin k) := fun i => slotOf (f (idxK2 i (Fin.mk 0 (by omega))))
  let sK1 : Fin d -> Sum (Fin t) (Fin k) := fun i => slotOf (f (idxK1 i))
  have hne_slot_of_edge : forall (u v w : Fin (a * 3 + b * 3 + (c * 2 + d))),
      (blockGraph a b c d).adj u v = true ->
      Ne w u -> Ne w v ->
      (blockGraph a b c d).adj w u = false ->
      (blockGraph a b c d).adj w v = false ->
      Ne (slotOf (f w)) (slotOf (f u)) := by
    intro u v w huv hwu hwv nwu nwv hEq
    have hne_rs := roleSlot_ne_of_nonadj_edge hnodom hlbl
      (by rw [<- hadj]; exact huv) (hne_f w u hwu) (hne_f w v hwv)
      (by rw [<- hadj]; exact nwu) (by rw [<- hadj]; exact nwv)
    rw [hslot_eq, hslot_eq] at hne_rs
    exact hne_rs (congrArg some hEq)
  have hsK3_inj : forall i1 i2 : Fin a, sK3 i1 = sK3 i2 -> i1 = i2 := by
    intro i1 i2 heq
    by_cases h12 : i1 = i2
    . exact h12
    . exfalso
      have hne_val : Ne i1.val i2.val := fun hv => h12 (Fin.ext hv)
      have hne_s := hne_slot_of_edge (idxK3 i1 (Fin.mk 0 (by omega))) (idxK3 i1 (Fin.mk 1 (by omega)))
        (idxK3 i2 (Fin.mk 0 (by omega)))
        (blockGraph_adj_k3 i1 _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun h => by have := congrArg Fin.val h; dsimp only [idxK3] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [idxK3] at this; omega)
        (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (And.intro (by dsimp only [idxK3]; omega) (And.intro (by dsimp only [idxK3]; omega)
            (by dsimp only [idxK3]; exact bne_iff_ne.mpr (by omega)))))))))))))
        (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (And.intro (by dsimp only [idxK3]; omega) (And.intro (by dsimp only [idxK3]; omega)
            (by dsimp only [idxK3]; exact bne_iff_ne.mpr (by omega)))))))))))))
      rw [hsK3_eq i2, hsK3_eq i1, heq] at hne_s; exact hne_s rfl
  have hsP3_inj : forall i1 i2 : Fin b, sP3 i1 = sP3 i2 -> i1 = i2 := by
    intro i1 i2 heq
    by_cases h12 : i1 = i2
    . exact h12
    . exfalso
      have hne_val : Ne i1.val i2.val := fun hv => h12 (Fin.ext hv)
      have hne_s := hne_slot_of_edge (idxP3 i1 (Fin.mk 0 (by omega))) (idxP3 i1 (Fin.mk 1 (by omega)))
        (idxP3 i2 (Fin.mk 0 (by omega)))
        (blockGraph_adj_p3_01 i1)
        (fun h => by have := congrArg Fin.val h; dsimp only [idxP3] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [idxP3] at this; omega)
        (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (And.intro (by dsimp only [idxP3]; omega) (And.intro (by dsimp only [idxP3]; omega)
            (And.intro (by dsimp only [idxP3]; omega) (And.intro (by dsimp only [idxP3]; omega)
              (by dsimp only [idxP3]; exact bne_iff_ne.mpr (by omega))))))))))))))))
        (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (And.intro (by dsimp only [idxP3]; omega) (And.intro (by dsimp only [idxP3]; omega)
            (And.intro (by dsimp only [idxP3]; omega) (And.intro (by dsimp only [idxP3]; omega)
              (by dsimp only [idxP3]; exact bne_iff_ne.mpr (by omega))))))))))))))))
      rw [hsP3_eq i2, hsP3_eq i1, heq] at hne_s; exact hne_s rfl
  have hsK2_inj : forall i1 i2 : Fin c, sK2 i1 = sK2 i2 -> i1 = i2 := by
    intro i1 i2 heq
    by_cases h12 : i1 = i2
    . exact h12
    . exfalso
      have hne_val : Ne i1.val i2.val := fun hv => h12 (Fin.ext hv)
      have hne_s := hne_slot_of_edge (idxK2 i1 (Fin.mk 0 (by omega))) (idxK2 i1 (Fin.mk 1 (by omega)))
        (idxK2 i2 (Fin.mk 0 (by omega)))
        (blockGraph_adj_k2 i1)
        (fun h => by have := congrArg Fin.val h; dsimp only [idxK2] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [idxK2] at this; omega)
        (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (And.intro (by dsimp only [idxK2]; omega) (And.intro (by dsimp only [idxK2]; omega)
            (And.intro (by dsimp only [idxK2]; omega) (And.intro (by dsimp only [idxK2]; omega)
              (by dsimp only [idxK2]; exact bne_iff_ne.mpr (by omega))))))))))))))))
        (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (And.intro (by dsimp only [idxK2]; omega) (And.intro (by dsimp only [idxK2]; omega)
            (And.intro (by dsimp only [idxK2]; omega) (And.intro (by dsimp only [idxK2]; omega)
              (by dsimp only [idxK2]; exact bne_iff_ne.mpr (by omega))))))))))))))))
      exact hne_s heq.symm
  have hsK2_ne_K3 : forall (i : Fin c) (j : Fin a), Ne (sK2 i) (Sum.inl (sK3 j)) := by
    intro i j heq
    have hne_s := hne_slot_of_edge (idxK3 j (Fin.mk 0 (by omega))) (idxK3 j (Fin.mk 1 (by omega)))
      (idxK2 i (Fin.mk 0 (by omega)))
      (blockGraph_adj_k3 j _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK2, idxK3] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK2, idxK3] at this; omega)
      (blockGraph_adj_false_of_diff_block _ _
        (Or.inr (Or.inl (And.intro (by dsimp only [idxK2]; omega) (by dsimp only [idxK3]; omega)))))
      (blockGraph_adj_false_of_diff_block _ _
        (Or.inr (Or.inl (And.intro (by dsimp only [idxK2]; omega) (by dsimp only [idxK3]; omega)))))
    rw [hsK3_eq j] at hne_s; exact hne_s heq
  have hsK2_ne_P3 : forall (i : Fin c) (j : Fin b), Ne (sK2 i) (Sum.inr (sP3 j)) := by
    intro i j heq
    have hne_s := hne_slot_of_edge (idxP3 j (Fin.mk 0 (by omega))) (idxP3 j (Fin.mk 1 (by omega)))
      (idxK2 i (Fin.mk 0 (by omega)))
      (blockGraph_adj_p3_01 j)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK2, idxP3] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK2, idxP3] at this; omega)
      (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inl
        (And.intro (by dsimp only [idxK2]; omega) (by dsimp only [idxP3]; omega)))))))
      (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inl
        (And.intro (by dsimp only [idxK2]; omega) (by dsimp only [idxP3]; omega)))))))
    rw [hsP3_eq j] at hne_s; exact hne_s heq
  have hsK1_ne_K3 : forall (i : Fin d) (j : Fin a), Ne (sK1 i) (Sum.inl (sK3 j)) := by
    intro i j heq
    have hne_s := hne_slot_of_edge (idxK3 j (Fin.mk 0 (by omega))) (idxK3 j (Fin.mk 1 (by omega)))
      (idxK1 i)
      (blockGraph_adj_k3 j _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK1, idxK3] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK1, idxK3] at this; omega)
      (blockGraph_adj_false_of_diff_block _ _
        (Or.inr (Or.inl (And.intro (by dsimp only [idxK1]; omega) (by dsimp only [idxK3]; omega)))))
      (blockGraph_adj_false_of_diff_block _ _
        (Or.inr (Or.inl (And.intro (by dsimp only [idxK1]; omega) (by dsimp only [idxK3]; omega)))))
    rw [hsK3_eq j] at hne_s; exact hne_s heq
  have hsK1_ne_P3 : forall (i : Fin d) (j : Fin b), Ne (sK1 i) (Sum.inr (sP3 j)) := by
    intro i j heq
    have hne_s := hne_slot_of_edge (idxP3 j (Fin.mk 0 (by omega))) (idxP3 j (Fin.mk 1 (by omega)))
      (idxK1 i)
      (blockGraph_adj_p3_01 j)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK1, idxP3] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK1, idxP3] at this; omega)
      (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inl
        (And.intro (by dsimp only [idxK1]; omega) (by dsimp only [idxP3]; omega)))))))
      (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inl
        (And.intro (by dsimp only [idxK1]; omega) (by dsimp only [idxP3]; omega)))))))
    rw [hsP3_eq j] at hne_s; exact hne_s heq
  have hsK1_ne_K2 : forall (i : Fin d) (j : Fin c), Ne (sK1 i) (sK2 j) := by
    intro i j heq
    have hne_s := hne_slot_of_edge (idxK2 j (Fin.mk 0 (by omega))) (idxK2 j (Fin.mk 1 (by omega)))
      (idxK1 i)
      (blockGraph_adj_k2 j)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK1, idxK2] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [idxK1, idxK2] at this; omega)
      (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (And.intro (by dsimp only [idxK1]; omega)
          (And.intro (by dsimp only [idxK2]; omega) (by dsimp only [idxK2]; omega))))))))))
      (blockGraph_adj_false_of_diff_block _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (And.intro (by dsimp only [idxK1]; omega)
          (And.intro (by dsimp only [idxK2]; omega) (by dsimp only [idxK2]; omega))))))))))
    exact hne_s heq
  let listK2 : List (Sum (Fin t) (Fin k)) := (List.finRange c).map sK2
  have hndK2 : listK2.Nodup := nodup_map_of_inj hsK2_inj (List.nodup_finRange c)
  let L_c1 : List (Fin t) := listK2.filterMap sumInlOpt
  let L_c2 : List (Fin k) := listK2.filterMap sumInrOpt
  have hsum_c : L_c1.length + L_c2.length = c := by
    have h := length_filterMap_sum listK2
    change L_c1.length + L_c2.length = listK2.length at h
    rw [h]; simp only [listK2, List.length_map, List.length_finRange]
  let L_a : List (Fin t) := (List.finRange a).map sK3
  let L_b : List (Fin k) := (List.finRange b).map sP3
  have hnd_a : L_a.Nodup := nodup_map_of_inj hsK3_inj (List.nodup_finRange a)
  have hnd_b : L_b.Nodup := nodup_map_of_inj hsP3_inj (List.nodup_finRange b)
  have hnd_c1 : L_c1.Nodup := nodup_filterMap_inl hndK2
  have hnd_c2 : L_c2.Nodup := nodup_filterMap_inr hndK2
  have hnd_ac1 : (L_a ++ L_c1).Nodup := by
    refine List.nodup_append.mpr (And.intro hnd_a (And.intro hnd_c1 (fun x hx y hy heq => ?_)))
    subst heq
    let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hx
    let (Exists.intro s (And.intro hs hsf)) := List.mem_filterMap.mp hy
    let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hs
    rw [<- hi] at hsf
    cases hsi : sK2 i with
    | inl x' =>
      rw [hsi] at hsf; dsimp only [sumInlOpt] at hsf; injection hsf with hx'
      exact hsK2_ne_K3 i j (by rw [hsi, hx', <- hj])
    | inr _ => rw [hsi] at hsf; dsimp only [sumInlOpt] at hsf; cases hsf
  have hnd_bc2 : (L_b ++ L_c2).Nodup := by
    refine List.nodup_append.mpr (And.intro hnd_b (And.intro hnd_c2 (fun x hx y hy heq => ?_)))
    subst heq
    let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hx
    let (Exists.intro s (And.intro hs hsf)) := List.mem_filterMap.mp hy
    let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hs
    rw [<- hi] at hsf
    cases hsi : sK2 i with
    | inl _ => rw [hsi] at hsf; dsimp only [sumInrOpt] at hsf; cases hsf
    | inr y' =>
      rw [hsi] at hsf; dsimp only [sumInrOpt] at hsf; injection hsf with hy'
      exact hsK2_ne_P3 i j (by rw [hsi, hy', <- hj])
  have hle_t : a + L_c1.length <= t := by
    have h := length_le_of_nodup_subset hnd_ac1 (fun x _ => List.mem_finRange x)
    simpa [L_a] using h
  have hle_k : b + L_c2.length <= k := by
    have h := length_le_of_nodup_subset hnd_bc2 (fun x _ => List.mem_finRange x)
    simpa [L_b] using h
  refine Exists.intro L_c1.length (Exists.intro L_c2.length
    (And.intro hsum_c (And.intro hle_t (And.intro hle_k ?_))))
  by_cases hbip : exists i : Fin d, exists y : Fin k, sK1 i = Sum.inr y
  . right
    let (Exists.intro i (Exists.intro y hy)) := hbip
    have hnotmem : Not (Membership.mem (L_b ++ L_c2) y) := by
      intro hmem
      rcases List.mem_append.mp hmem with hmb | hmc
      . let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hmb
        exact hsK1_ne_P3 i j (by rw [hy, hj])
      . let (Exists.intro s (And.intro hs hsf)) := List.mem_filterMap.mp hmc
        let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hs
        rw [<- hj] at hsf
        cases hsj : sK2 j with
        | inl _ => rw [hsj] at hsf; dsimp only [sumInrOpt] at hsf; cases hsf
        | inr y' =>
          rw [hsj] at hsf; dsimp only [sumInrOpt] at hsf; injection hsf with hy'
          exact hsK1_ne_K2 i j (by rw [hy, hsj, hy'])
    have hnd_y : (y :: (L_b ++ L_c2)).Nodup := List.nodup_cons.mpr (And.intro hnotmem hnd_bc2)
    have h := length_le_of_nodup_subset hnd_y (fun x _ => List.mem_finRange x)
    simp only [List.length_cons, List.length_append, L_b, List.length_map, List.length_finRange] at h
    omega
  . left
    have hall_inl : forall i : Fin d, exists x : Fin t, sK1 i = Sum.inl x := by
      intro i
      cases hi : sK1 i with
      | inl x => exact Exists.intro x rfl
      | inr y => exact False.elim (hbip (Exists.intro i (Exists.intro y hi)))
    let sK1_cliq : Fin d -> Fin t := fun i => extractInl (sK1 i) (hall_inl i)
    have hsK1_cliq_eq : forall i : Fin d, sK1 i = Sum.inl (sK1_cliq i) :=
      fun i => eq_inl_extractInl (sK1 i) (hall_inl i)
    have hsK1_lbl : forall i : Fin d, lbl (f (idxK1 i)) = DecompRole.clique (sK1_cliq i) := by
      intro i
      have h1 := hslot_eq (f (idxK1 i))
      change roleSlot (lbl (f (idxK1 i))) = some (sK1 i) at h1
      rw [hsK1_cliq_eq i] at h1
      cases hl : lbl (f (idxK1 i)) with
      | dom => exact False.elim (hnodom _ hl)
      | clique x =>
        rw [hl] at h1; dsimp only [roleSlot] at h1
        injection h1 with h2; injection h2 with hx; rw [hx]
      | bipL _ | bipR _ => rw [hl] at h1; simp [roleSlot] at h1
    have hsK1_inj : forall i1 i2 : Fin d, sK1_cliq i1 = sK1_cliq i2 -> i1 = i2 := by
      intro i1 i2 heq
      by_cases h12 : i1 = i2
      . exact h12
      . exfalso
        have hne_idx : Ne (idxK1 i1) (idxK1 i2) := fun h =>
          h12 (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [idxK1] at hv; omega))
        have hnadj : H.adj (f (idxK1 i1)) (f (idxK1 i2)) = false := by
          rw [<- hadj]
          exact blockGraph_adj_false_of_diff_block _ _
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (And.intro (by dsimp only [idxK1]; omega) (by dsimp only [idxK1]; omega)))))))))
        rw [hlbl _ _ (hne_f _ _ hne_idx), hsK1_lbl i1, hsK1_lbl i2, heq] at hnadj
        simp only [decompAdj, beq_self_eq_true] at hnadj
        exact Bool.noConfusion hnadj
    let L_d : List (Fin t) := (List.finRange d).map sK1_cliq
    have hnd_d : L_d.Nodup := nodup_map_of_inj hsK1_inj (List.nodup_finRange d)
    have hnd_all : ((L_a ++ L_c1) ++ L_d).Nodup := by
      refine List.nodup_append.mpr (And.intro hnd_ac1 (And.intro hnd_d (fun x hx y hy heq => ?_)))
      subst heq
      let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hy
      rcases List.mem_append.mp hx with hma | hmc
      . let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hma
        exact hsK1_ne_K3 i j (by rw [hsK1_cliq_eq i, hi, <- hj])
      . let (Exists.intro s (And.intro hs hsf)) := List.mem_filterMap.mp hmc
        let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hs
        rw [<- hj] at hsf
        cases hsj : sK2 j with
        | inl x' =>
          rw [hsj] at hsf; dsimp only [sumInlOpt] at hsf; injection hsf with hx'
          exact hsK1_ne_K2 i j (by rw [hsK1_cliq_eq i, hsj, hi, hx'])
        | inr _ => rw [hsj] at hsf; dsimp only [sumInlOpt] at hsf; cases hsf
    have h := length_le_of_nodup_subset hnd_all (fun x _ => List.mem_finRange x)
    simp only [List.length_append, L_a, L_d, List.length_map, List.length_finRange] at h
    omega

/-! ### Isomorphisms Between Named Forbidden Graphs and `blockGraph` -/

private def iso_3k3_block : FinGraphIso (graphRep 3 (completeGraph 3)) (blockGraph 3 0 0 0) :=
  let e1 : FinGraphIso ((graphRep 3 (completeGraph 3)).union (graphRep 0 (pathGraph 3)))
      (graphRep 3 (completeGraph 3)) := finGraphIsoZeroRight _ _ (by omega)
  let e2 : FinGraphIso (blockGraph 3 0 0 0)
      ((graphRep 3 (completeGraph 3)).union (graphRep 0 (pathGraph 3))) :=
    finGraphIsoZeroRight _ _ (by omega)
  finGraphIsoSymm (finGraphIsoTrans e2 e1)

private def completeGraphOneIsoEmptyOne : FinGraphIso (completeGraph 1) (emptyGraph 1) := by
  rw [completeGraph_one_eq_emptyGraph_one]; exact finGraphIsoRefl (emptyGraph 1)

private def iso_forbOddEdge_block (m : Nat) :
    FinGraphIso (forbOddEdge m) (blockGraph 0 0 (m + 2) 1) :=
  let h0 : FinGraphIso (forbOddEdge m)
      ((graphRep (m + 2) (completeGraph 2)).union (emptyGraph 1)) :=
    finGraphUnionCong (finGraphIsoRefl _) completeGraphOneIsoEmptyOne
  let h1 : FinGraphIso (blockGraph 0 0 (m + 2) 1)
      ((graphRep (m + 2) (completeGraph 2)).union (emptyGraph 1)) :=
    finGraphIsoZeroLeft _ _ (by omega)
  finGraphIsoTrans h0 (finGraphIsoSymm h1)

private def iso_forbOddBip_block (m : Nat) :
    FinGraphIso (forbOddBip m) (blockGraph 0 (m + 1) 0 1) :=
  let h1 : FinGraphIso ((graphRep 0 (completeGraph 3)).union (graphRep (m + 1) (pathGraph 3)))
      (graphRep (m + 1) (pathGraph 3)) := finGraphIsoZeroLeft _ _ (by omega)
  let h2 : FinGraphIso ((graphRep 0 (completeGraph 2)).union (emptyGraph 1)) (completeGraph 1) :=
    finGraphIsoTrans (finGraphIsoZeroLeft _ _ (by omega))
      (finGraphIsoSymm completeGraphOneIsoEmptyOne)
  let h3 : FinGraphIso (blockGraph 0 (m + 1) 0 1)
      ((graphRep (m + 1) (pathGraph 3)).union (completeGraph 1)) :=
    finGraphUnionCong h1 h2
  finGraphIsoTrans (finGraphUnionComm _ _) (finGraphIsoSymm h3)

private def iso_forbOddMix_block (m : Nat) :
    FinGraphIso (forbOddMix m) (blockGraph 0 m 1 2) :=
  let h1 : FinGraphIso ((graphRep 0 (completeGraph 3)).union (graphRep m (pathGraph 3)))
      (graphRep m (pathGraph 3)) := finGraphIsoZeroLeft _ _ (by omega)
  let h2 : FinGraphIso ((graphRep 1 (completeGraph 2)).union (emptyGraph 2))
      ((completeGraph 2).union (emptyGraph 2)) :=
    finGraphUnionCong (graphRepOneIso (completeGraph 2)) (finGraphIsoRefl _)
  let h3 : FinGraphIso (blockGraph 0 m 1 2)
      ((graphRep m (pathGraph 3)).union ((completeGraph 2).union (emptyGraph 2))) :=
    finGraphUnionCong h1 h2
  let h4 : FinGraphIso (forbOddMix m)
      ((graphRep m (pathGraph 3)).union ((completeGraph 2).union (emptyGraph 2))) :=
    finGraphIsoTrans
      (finGraphIsoSymm (finGraphUnionAssoc (completeGraph 2) (emptyGraph 2) (graphRep m (pathGraph 3))))
      (finGraphUnionComm _ _)
  finGraphIsoTrans h4 (finGraphIsoSymm h3)

private def iso_forbChar2P3K3_block :
    FinGraphIso forbChar2P3K3 (blockGraph 2 1 0 0) :=
  let h1 : FinGraphIso (blockGraph 2 1 0 0)
      ((graphRep 2 (completeGraph 3)).union (graphRep 1 (pathGraph 3))) :=
    finGraphIsoZeroRight _ _ (by omega)
  let h2 : FinGraphIso ((graphRep 2 (completeGraph 3)).union (graphRep 1 (pathGraph 3)))
      ((graphRep 2 (completeGraph 3)).union (pathGraph 3)) :=
    finGraphUnionCong (finGraphIsoRefl _) (graphRepOneIso (pathGraph 3))
  let h3 : FinGraphIso ((graphRep 2 (completeGraph 3)).union (pathGraph 3)) forbChar2P3K3 :=
    finGraphUnionComm _ _
  finGraphIsoSymm (finGraphIsoTrans (finGraphIsoTrans h1 h2) h3)

private def iso_forbChar2EdgeIso_block (h : Nat) :
    FinGraphIso (forbChar2EdgeIso h) (blockGraph 0 0 (h + 1) (h + 1)) :=
  finGraphIsoSymm (finGraphIsoZeroLeft _ _ (by omega))

private def iso_forbChar2P3EdgeIso_block (h : Nat) :
    FinGraphIso (forbChar2P3EdgeIso h) (blockGraph 0 1 h 1) :=
  let h1 : FinGraphIso ((graphRep 0 (completeGraph 3)).union (graphRep 1 (pathGraph 3)))
      (pathGraph 3) :=
    finGraphIsoTrans (finGraphIsoZeroLeft _ _ (by omega)) (graphRepOneIso (pathGraph 3))
  let h2 : FinGraphIso ((graphRep h (completeGraph 2)).union (emptyGraph 1))
      ((graphRep h (completeGraph 2)).union (completeGraph 1)) :=
    finGraphUnionCong (finGraphIsoRefl _) (finGraphIsoSymm completeGraphOneIsoEmptyOne)
  finGraphIsoSymm (finGraphUnionCong h1 h2)

private def iso_forbChar2K3Iso_block (h : Nat) :
    FinGraphIso (forbChar2K3Iso h) (blockGraph 2 0 0 (2 * h)) :=
  let h1 : FinGraphIso ((graphRep 2 (completeGraph 3)).union (graphRep 0 (pathGraph 3)))
      (graphRep 2 (completeGraph 3)) := finGraphIsoZeroRight _ _ (by omega)
  let h2 : FinGraphIso ((graphRep 0 (completeGraph 2)).union (emptyGraph (2 * h)))
      (emptyGraph (2 * h)) := finGraphIsoZeroLeft _ _ (by omega)
  finGraphIsoSymm (finGraphUnionCong h1 h2)

private def iso_forbChar2P3Iso_block (h : Nat) :
    FinGraphIso (forbChar2P3Iso h) (blockGraph 0 h 0 2) :=
  let h1 : FinGraphIso ((graphRep 0 (completeGraph 3)).union (graphRep h (pathGraph 3)))
      (graphRep h (pathGraph 3)) := finGraphIsoZeroLeft _ _ (by omega)
  let h2 : FinGraphIso ((graphRep 0 (completeGraph 2)).union (emptyGraph 2))
      (emptyGraph 2) := finGraphIsoZeroLeft _ _ (by omega)
  finGraphIsoSymm (finGraphUnionCong h1 h2)

/-! ### Component-List Helpers for `CompEmbed` Constructions -/

private theorem nodup_take {alpha_T : Type} :
    forall (k : Nat) {l : List alpha_T}, l.Nodup -> (l.take k).Nodup
  | 0, _, _ => List.nodup_nil
  | _ + 1, [], _ => List.nodup_nil
  | k + 1, x :: xs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    exact List.nodup_cons.mpr (And.intro (fun hm => hnd'.1 (List.mem_of_mem_take hm))
      (nodup_take k hnd'.2))

private theorem nodup_drop {alpha_T : Type} :
    forall (k : Nat) {l : List alpha_T}, l.Nodup -> (l.drop k).Nodup
  | 0, _, hnd => hnd
  | _ + 1, [], _ => List.nodup_nil
  | k + 1, _ :: _, hnd => nodup_drop k (List.nodup_cons.mp hnd).2

private theorem nodup_take_drop_disj {alpha_T : Type} (k : Nat) {l : List alpha_T}
    (hnd : l.Nodup) :
    forall x, Membership.mem (l.take k) x -> Not (Membership.mem (l.drop k) x) := by
  have hsplit : l.take k ++ l.drop k = l := List.take_append_drop k l
  rw [<- hsplit] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  intro x hx hy
  exact hdisj x hx x hy rfl

private theorem take_append_left_eq {alpha_T : Type} (k : Nat) (l1 l2 : List alpha_T)
    (hk : k <= l1.length) : (l1 ++ l2).take k = l1.take k := by
  rw [List.take_append_of_le_length hk]

private def allCliqIds {n : Nat} {H : FinGraph n} (P : CompPartition H) : List (CompId P) :=
  (List.finRange P.j).map (fun i => Sum.inl (Sum.inl i))

private def allBipIds {n : Nat} {H : FinGraph n} (P : CompPartition H) : List (CompId P) :=
  (List.finRange P.l).map (fun i => Sum.inl (Sum.inr i))

private def allEdgeIds {n : Nat} {H : FinGraph n} (P : CompPartition H) : List (CompId P) :=
  (List.finRange P.e).map (fun i => Sum.inr (Sum.inl i))

private def allIsoIds {n : Nat} {H : FinGraph n} (P : CompPartition H) : List (CompId P) :=
  (List.finRange P.z).map (fun i => Sum.inr (Sum.inr i))

private theorem nodup_allCliqIds {n : Nat} {H : FinGraph n} (P : CompPartition H) :
    (allCliqIds P).Nodup :=
  nodup_map_of_inj (fun _ _ h => by injection h with h1; injection h1) (List.nodup_finRange P.j)

private theorem nodup_allBipIds {n : Nat} {H : FinGraph n} (P : CompPartition H) :
    (allBipIds P).Nodup :=
  nodup_map_of_inj (fun _ _ h => by injection h with h1; injection h1) (List.nodup_finRange P.l)

private theorem nodup_allEdgeIds {n : Nat} {H : FinGraph n} (P : CompPartition H) :
    (allEdgeIds P).Nodup :=
  nodup_map_of_inj (fun _ _ h => by injection h with h1; injection h1) (List.nodup_finRange P.e)

private theorem nodup_allIsoIds {n : Nat} {H : FinGraph n} (P : CompPartition H) :
    (allIsoIds P).Nodup :=
  nodup_map_of_inj (fun _ _ h => by injection h with h1; injection h1) (List.nodup_finRange P.z)

private theorem isCliq_of_mem_allCliqIds {n : Nat} {H : FinGraph n} (P : CompPartition H)
    {c : CompId P} (hc : Membership.mem (allCliqIds P) c) :
    exists i : Fin P.j, c = Sum.inl (Sum.inl i) := by
  let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hc
  exact Exists.intro i hi.symm

private theorem isBip_of_mem_allBipIds {n : Nat} {H : FinGraph n} (P : CompPartition H)
    {c : CompId P} (hc : Membership.mem (allBipIds P) c) :
    exists i : Fin P.l, c = Sum.inl (Sum.inr i) := by
  let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hc
  exact Exists.intro i hi.symm

private theorem isEdge_of_mem_allEdgeIds {n : Nat} {H : FinGraph n} (P : CompPartition H)
    {c : CompId P} (hc : Membership.mem (allEdgeIds P) c) :
    exists i : Fin P.e, c = Sum.inr (Sum.inl i) := by
  let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hc
  exact Exists.intro i hi.symm

private theorem isIso_of_mem_allIsoIds {n : Nat} {H : FinGraph n} (P : CompPartition H)
    {c : CompId P} (hc : Membership.mem (allIsoIds P) c) :
    exists i : Fin P.z, c = Sum.inr (Sum.inr i) := by
  let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hc
  exact Exists.intro i hi.symm

private theorem nodup_append_of_disj {alpha_T : Type} {l1 l2 : List alpha_T}
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : forall x, Membership.mem l1 x -> Not (Membership.mem l2 x)) :
    (l1 ++ l2).Nodup :=
  List.nodup_append.mpr (And.intro h1 (And.intro h2 (fun a ha _ hb heq =>
    hd a ha (by rw [heq]; exact hb))))

private def isEdgeComp {n : Nat} {H : FinGraph n} {P : CompPartition H} : CompId P -> Prop
  | Sum.inr (Sum.inr _) => False
  | _ => True

private def compEmbed_rep_exact {n m r : Nat} {H : FinGraph n} {P : CompPartition H}
    {F : FinGraph m} (hm : 0 < m) (cs : List (CompId P)) (hlen : cs.length = r)
    (hnd : cs.Nodup) (each : forall i : Fin cs.length, CompEmbed P F [cs[i.val]]) :
    CompEmbed P (graphRep r F) cs :=
  compEmbed_iso (graphRepCastIso F hlen.symm) (compEmbed_rep hm cs hnd each)

private def compEmbed_empty_of_list {n r : Nat} {H : FinGraph n} (P : CompPartition H)
    (cs : List (CompId P)) (hlen : cs.length = r) (hnd : cs.Nodup) :
    CompEmbed P (emptyGraph r) cs :=
  compEmbed_iso (finGraphIsoSymm (graphRepOneVertIso r))
    (compEmbed_rep_exact (by omega) cs hlen hnd (fun i => compEmbed_k1 P cs[i.val]))

private def compEmbed_k3_list {n r : Nat} {H : FinGraph n} (P : CompPartition H)
    (cs : List (CompId P)) (hlen : cs.length = r) (hnd : cs.Nodup)
    (hsub : forall c, Membership.mem cs c -> Membership.mem (allCliqIds P) c) :
    CompEmbed P (graphRep r (completeGraph 3)) cs :=
  compEmbed_rep_exact (by omega) cs hlen hnd (fun i =>
    match h : cs[i.val] with
    | Sum.inl (Sum.inl j) => compEmbed_k3 P j
    | Sum.inl (Sum.inr _) => False.elim (by
        let (Exists.intro _ hj) := isCliq_of_mem_allCliqIds P (hsub _ (List.getElem_mem i.isLt))
        rw [h] at hj; cases hj)
    | Sum.inr _ => False.elim (by
        let (Exists.intro _ hj) := isCliq_of_mem_allCliqIds P (hsub _ (List.getElem_mem i.isLt))
        rw [h] at hj; cases hj))

private def compEmbed_p3_list {n r : Nat} {H : FinGraph n} (P : CompPartition H)
    (cs : List (CompId P)) (hlen : cs.length = r) (hnd : cs.Nodup)
    (hsub : forall c, Membership.mem cs c -> Membership.mem (allBipIds P) c) :
    CompEmbed P (graphRep r (pathGraph 3)) cs :=
  compEmbed_rep_exact (by omega) cs hlen hnd (fun i =>
    match h : cs[i.val] with
    | Sum.inl (Sum.inr j) => compEmbed_p3 P j
    | Sum.inl (Sum.inl _) => False.elim (by
        let (Exists.intro _ hj) := isBip_of_mem_allBipIds P (hsub _ (List.getElem_mem i.isLt))
        rw [h] at hj; cases hj)
    | Sum.inr _ => False.elim (by
        let (Exists.intro _ hj) := isBip_of_mem_allBipIds P (hsub _ (List.getElem_mem i.isLt))
        rw [h] at hj; cases hj))

private def compEmbed_k2_list {n r : Nat} {H : FinGraph n} (P : CompPartition H)
    (cs : List (CompId P)) (hlen : cs.length = r) (hnd : cs.Nodup)
    (hedge : forall c, Membership.mem cs c -> isEdgeComp c) :
    CompEmbed P (graphRep r (completeGraph 2)) cs :=
  compEmbed_rep_exact (by omega) cs hlen hnd (fun i =>
    compEmbed_k2 P cs[i.val] (by
      have h := hedge _ (List.getElem_mem i.isLt)
      cases hci : cs[i.val] with
      | inl _ => trivial
      | inr x =>
        cases x with
        | inl _ => trivial
        | inr _ => rw [hci] at h; exact h))

private theorem isEdgeBearing_of_mem_cbe {n : Nat} {H : FinGraph n} (P : CompPartition H)
    {c : CompId P}
    (hc : Membership.mem (allCliqIds P ++ allBipIds P ++ allEdgeIds P) c) :
    isEdgeComp c := by
  rcases List.mem_append.mp hc with hcb | he
  . rcases List.mem_append.mp hcb with hcl | hb
    . let (Exists.intro _ hj) := isCliq_of_mem_allCliqIds P hcl; rw [hj]; trivial
    . let (Exists.intro _ hj) := isBip_of_mem_allBipIds P hb; rw [hj]; trivial
  . let (Exists.intro _ hj) := isEdge_of_mem_allEdgeIds P he; rw [hj]; trivial

private theorem nodup_cbe_iso {n : Nat} {H : FinGraph n} (P : CompPartition H) :
    ((allCliqIds P ++ allBipIds P ++ allEdgeIds P) ++ allIsoIds P).Nodup := by
  have hcb : (allCliqIds P ++ allBipIds P).Nodup :=
    nodup_append_of_disj (nodup_allCliqIds P) (nodup_allBipIds P) (fun x hx hy => by
      let (Exists.intro _ h1) := isCliq_of_mem_allCliqIds P hx
      let (Exists.intro _ h2) := isBip_of_mem_allBipIds P hy
      rw [h1] at h2; cases h2)
  have hcbe : (allCliqIds P ++ allBipIds P ++ allEdgeIds P).Nodup :=
    nodup_append_of_disj hcb (nodup_allEdgeIds P) (fun x hx hy => by
      let (Exists.intro _ h2) := isEdge_of_mem_allEdgeIds P hy
      rcases List.mem_append.mp hx with hcl | hb
      . let (Exists.intro _ h1) := isCliq_of_mem_allCliqIds P hcl; rw [h1] at h2; cases h2
      . let (Exists.intro _ h1) := isBip_of_mem_allBipIds P hb; rw [h1] at h2; cases h2)
  exact nodup_append_of_disj hcbe (nodup_allIsoIds P) (fun x hx hy => by
    let (Exists.intro _ h2) := isIso_of_mem_allIsoIds P hy
    have h1 := isEdgeBearing_of_mem_cbe P hx
    rw [h2] at h1; exact h1)

private theorem nodup_bcei {n : Nat} {H : FinGraph n} (P : CompPartition H) :
    (allBipIds P ++ (allCliqIds P ++ allEdgeIds P ++ allIsoIds P)).Nodup := by
  have hce : (allCliqIds P ++ allEdgeIds P).Nodup :=
    nodup_append_of_disj (nodup_allCliqIds P) (nodup_allEdgeIds P) (fun x hx hy => by
      let (Exists.intro _ h1) := isCliq_of_mem_allCliqIds P hx
      let (Exists.intro _ h2) := isEdge_of_mem_allEdgeIds P hy
      rw [h1] at h2; cases h2)
  have hcei : (allCliqIds P ++ allEdgeIds P ++ allIsoIds P).Nodup :=
    nodup_append_of_disj hce (nodup_allIsoIds P) (fun x hx hy => by
      let (Exists.intro _ h2) := isIso_of_mem_allIsoIds P hy
      rcases List.mem_append.mp hx with hcl | he
      . let (Exists.intro _ h1) := isCliq_of_mem_allCliqIds P hcl; rw [h1] at h2; cases h2
      . let (Exists.intro _ h1) := isEdge_of_mem_allEdgeIds P he; rw [h1] at h2; cases h2)
  exact nodup_append_of_disj (nodup_allBipIds P) hcei (fun x hx hy => by
    let (Exists.intro _ h1) := isBip_of_mem_allBipIds P hx
    rcases List.mem_append.mp hy with hce' | hi
    . rcases List.mem_append.mp hce' with hcl | he
      . let (Exists.intro _ h2) := isCliq_of_mem_allCliqIds P hcl; rw [h1] at h2; cases h2
      . let (Exists.intro _ h2) := isEdge_of_mem_allEdgeIds P he; rw [h1] at h2; cases h2
    . let (Exists.intro _ h2) := isIso_of_mem_allIsoIds P hi; rw [h1] at h2; cases h2)

private theorem nodup_cei {n : Nat} {H : FinGraph n} (P : CompPartition H) :
    (allCliqIds P ++ allEdgeIds P ++ allIsoIds P).Nodup :=
  (List.nodup_append.mp (nodup_bcei P)).2.1

/-! ## Section 2: Proposition 8 (Odd-Characteristic Union-Decomposition Characterization) -/

/-- **Proposition 8:** A graph `H` can be expressed as either the union of at most `2`
complete graphs and at most `m` complete bipartite graphs, or as the union of at most `m + 1`
complete bipartite graphs, iff `H` is `(3 K_3, K_2 u 2 K_1 u m P_3, K_1 u (m + 1) P_3,
(m + 2) K_2 u K_1, P_4, paw, diamond)`-free. -/
theorem prop8_iff {n : Nat} (m : Nat) (H : FinGraph n) :
    (HasUnionDecomp H 2 m \/ HasUnionDecomp H 0 (m + 1)) <->
    (IsFree (graphRep 3 (completeGraph 3)) H /\
     IsFree (forbOddMix m) H /\
     IsFree (forbOddBip m) H /\
     IsFree (forbOddEdge m) H /\
     IsFree (pathGraph 4) H /\
     IsFree pawGraph H /\
     IsFree diamondGraph H) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . have h7 : IsFree (pathGraph 4) H /\ IsFree pawGraph H /\ IsFree diamondGraph H :=
      Or.elim h prop7_fwd prop7_fwd
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro h7.1 (And.intro h7.2.1 h7.2.2)))))
    . intro hind
      have hb := (hasInduced_iso_right iso_3k3_block).mp hind
      rcases h with h2m | h0m
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h2m hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h0m hb; omega
    . intro hind
      have hb := (hasInduced_iso_right (iso_forbOddMix_block m)).mp hind
      rcases h with h2m | h0m
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h2m hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h0m hb; omega
    . intro hind
      have hb := (hasInduced_iso_right (iso_forbOddBip_block m)).mp hind
      rcases h with h2m | h0m
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h2m hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h0m hb; omega
    . intro hind
      have hb := (hasInduced_iso_right (iso_forbOddEdge_block m)).mp hind
      rcases h with h2m | h0m
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h2m hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h0m hb; omega
  . let (And.intro h3k3 (And.intro hmix (And.intro hbip (And.intro hedge
      (And.intro hp4 (And.intro hpaw hdia)))))) := h
    let (Nonempty.intro P) := prop7_compPartition H hp4 hpaw hdia
    have hno_oddBip : m + 1 <= P.l -> m + 2 <= P.j + P.l + P.e + P.z -> False := by
      intro hl htot
      let L := allBipIds P ++ (allCliqIds P ++ allEdgeIds P ++ allIsoIds P)
      have hndL : L.Nodup := nodup_bcei P
      have hlenL : L.length = P.l + P.j + P.e + P.z := by
        simp only [L, allBipIds, allCliqIds, allEdgeIds, allIsoIds,
          List.length_append, List.length_map, List.length_finRange]; omega
      have htake_eq : L.take (m + 1) = (allBipIds P).take (m + 1) :=
        take_append_left_eq (m + 1) (allBipIds P) _
          (by simp only [allBipIds, List.length_map, List.length_finRange]; omega)
      have hlen1 : (L.take (m + 1)).length = m + 1 := by simp only [List.length_take]; omega
      have hdrop_pos : 0 < (L.drop (m + 1)).length := by simp only [List.length_drop]; omega
      let c_k1 : CompId P := (L.drop (m + 1))[0]'hdrop_pos
      have ep3 := compEmbed_p3_list P (L.take (m + 1)) hlen1 (nodup_take (m + 1) hndL)
        (fun c hc => by rw [htake_eq] at hc; exact List.mem_of_mem_take hc)
      have ek1 := compEmbed_k1 P c_k1
      have hdisj : forall c, Membership.mem [c_k1] c -> Not (Membership.mem (L.take (m + 1)) c) := by
        intro c hc hmt
        rw [List.mem_singleton.mp hc] at hmt
        exact nodup_take_drop_disj (m + 1) hndL c_k1 hmt (List.getElem_mem hdrop_pos)
      exact hbip (compEmbed_hasInduced (compEmbed_union ek1 ep3 hdisj))
    have hno_oddEdge : m + 2 <= P.j + P.l + P.e -> m + 3 <= P.j + P.l + P.e + P.z -> False := by
      intro he htot
      let cbe := allCliqIds P ++ allBipIds P ++ allEdgeIds P
      let L := cbe ++ allIsoIds P
      have hndL : L.Nodup := nodup_cbe_iso P
      have hlencbe : cbe.length = P.j + P.l + P.e := by
        simp only [cbe, allCliqIds, allBipIds, allEdgeIds,
          List.length_append, List.length_map, List.length_finRange]
      have hlenL : L.length = P.j + P.l + P.e + P.z := by
        simp only [L, hlencbe, allIsoIds, List.length_append, List.length_map, List.length_finRange]
      have htake_eq : L.take (m + 2) = cbe.take (m + 2) :=
        take_append_left_eq (m + 2) cbe (allIsoIds P) (by omega)
      have hlen1 : (L.take (m + 2)).length = m + 2 := by simp only [List.length_take]; omega
      have hdrop_pos : 0 < (L.drop (m + 2)).length := by simp only [List.length_drop]; omega
      let c_k1 : CompId P := (L.drop (m + 2))[0]'hdrop_pos
      have ek2 := compEmbed_k2_list P (L.take (m + 2)) hlen1 (nodup_take (m + 2) hndL)
        (fun c hc => by rw [htake_eq] at hc; exact isEdgeBearing_of_mem_cbe P (List.mem_of_mem_take hc))
      have ek1 := compEmbed_k1 P c_k1
      have hdisj : forall c, Membership.mem (L.take (m + 2)) c -> Not (Membership.mem [c_k1] c) := by
        intro c hc hms
        rw [List.mem_singleton.mp hms] at hc
        exact nodup_take_drop_disj (m + 2) hndL c_k1 hc (List.getElem_mem hdrop_pos)
      exact hedge (compEmbed_hasInduced (compEmbed_union ek2 ek1 hdisj))
    have hj_le : P.j <= 2 := by
      by_cases hj : 3 <= P.j
      . exfalso
        let cs := (allCliqIds P).take 3
        have hlen : cs.length = 3 := by
          simp only [cs, allCliqIds, List.length_take, List.length_map, List.length_finRange]; omega
        exact h3k3 (compEmbed_hasInduced (compEmbed_k3_list P cs hlen
          (nodup_take 3 (nodup_allCliqIds P)) (fun _ hc => List.mem_of_mem_take hc)))
      . omega
    have hl_le : P.l <= m + 1 := by
      by_cases hl : m + 2 <= P.l
      . exact False.elim (hno_oddBip (by omega) (by omega))
      . omega
    by_cases hlm1 : P.l = m + 1
    . have hrest : P.j + P.e + P.z = 0 := by
        by_cases hr : 1 <= P.j + P.e + P.z
        . exact False.elim (hno_oddBip (by omega) (by omega))
        . omega
      exact Or.inr (compPartition_alloc_iso_to_bip P 0 (by omega) (by omega) (by
        have hz : P.z = 0 := by omega
        simp only [hz, ite_true]; omega))
    . have hl_le_m : P.l <= m := by omega
      have hsum_le : P.j + P.l + P.e <= m + 2 := by
        by_cases hs : m + 3 <= P.j + P.l + P.e
        . exact False.elim (hno_oddEdge (by omega) (by omega))
        . omega
      by_cases hz0 : P.z = 0
      . let ec := Nat.min P.e (2 - P.j)
        have hec : ec <= P.e := Nat.min_le_left _ _
        have hec2 : ec <= 2 - P.j := Nat.min_le_right _ _
        have hk : P.l + (P.e - ec) <= m := by
          by_cases hcmp : P.e <= 2 - P.j
          . have hmin : ec = P.e := Nat.min_eq_left hcmp; omega
          . have hmin : ec = 2 - P.j := Nat.min_eq_right (by omega); omega
        exact Or.inl (compPartition_alloc_iso_to_clique P ec hec (by omega) hk)
      . have hsum_le1 : P.j + P.l + P.e <= m + 1 := by
          by_cases hs : m + 2 <= P.j + P.l + P.e
          . exact False.elim (hno_oddEdge hs (by omega))
          . omega
        by_cases hlt : P.l < m
        . let ec := Nat.min P.e (2 - P.j)
          have hec : ec <= P.e := Nat.min_le_left _ _
          have hec2 : ec <= 2 - P.j := Nat.min_le_right _ _
          have hk : P.l + (P.e - ec) + (if P.z = 0 then 0 else 1) <= m := by
            simp only [hz0, ite_false]
            by_cases hcmp : P.e <= 2 - P.j
            . have hmin : ec = P.e := Nat.min_eq_left hcmp; omega
            . have hmin : ec = 2 - P.j := Nat.min_eq_right (by omega); omega
          exact Or.inl (compPartition_alloc_iso_to_bip P ec hec (by omega) hk)
        . have hlm : P.l = m := by omega
          by_cases hje0 : P.j + P.e = 0
          . exact Or.inr (compPartition_alloc_iso_to_bip P 0 (by omega) (by omega) (by
              simp only [hz0, ite_false]; omega))
          . by_cases hz1 : P.z = 1
            . exact Or.inl (compPartition_alloc_iso_to_clique P P.e (Nat.le_refl _) (by omega) (by omega))
            . exfalso
              have hje1 : 1 <= P.j + P.e := by omega
              have hz2 : 2 <= P.z := by omega
              let c_k2 : CompId P :=
                if hj1 : 0 < P.j then Sum.inl (Sum.inl (Fin.mk 0 hj1))
                else Sum.inr (Sum.inl (Fin.mk 0 (by omega)))
              have hc_k2_ok : match c_k2 with | Sum.inr (Sum.inr _) => False | _ => True := by
                dsimp only [c_k2]
                by_cases hj1 : 0 < P.j
                . simp only [hj1, dite_true]
                . simp only [hj1, dite_false]
              have ek2 := compEmbed_k2 P c_k2 hc_k2_ok
              let cs_iso := (allIsoIds P).take 2
              have hlen_iso : cs_iso.length = 2 := by
                simp only [cs_iso, allIsoIds, List.length_take, List.length_map, List.length_finRange]; omega
              have e2k1 := compEmbed_empty_of_list P cs_iso hlen_iso (nodup_take 2 (nodup_allIsoIds P))
              have hlen_bip : (allBipIds P).length = m := by
                simp only [allBipIds, List.length_map, List.length_finRange]; omega
              have emp3 := compEmbed_p3_list P (allBipIds P) hlen_bip (nodup_allBipIds P) (fun _ h => h)
              have hdisj1 : forall c, Membership.mem cs_iso c -> Not (Membership.mem (allBipIds P) c) := by
                intro c hc hmb
                let (Exists.intro _ h1) := isIso_of_mem_allIsoIds P (List.mem_of_mem_take hc)
                let (Exists.intro _ h2) := isBip_of_mem_allBipIds P hmb
                rw [h1] at h2; cases h2
              have eright := compEmbed_union e2k1 emp3 hdisj1
              have hdisj2 : forall c, Membership.mem [c_k2] c ->
                  Not (Membership.mem (cs_iso ++ allBipIds P) c) := by
                intro c hc hmr
                rw [List.mem_singleton.mp hc] at hmr
                rcases List.mem_append.mp hmr with hmi | hmb
                . let (Exists.intro _ h1) := isIso_of_mem_allIsoIds P (List.mem_of_mem_take hmi)
                  rw [h1] at hc_k2_ok; exact hc_k2_ok
                . let (Exists.intro _ h2) := isBip_of_mem_allBipIds P hmb
                  dsimp only [c_k2] at h2
                  by_cases hj1 : 0 < P.j
                  . simp only [hj1, dite_true] at h2; cases h2
                  . simp only [hj1, dite_false] at h2; cases h2
              exact hmix (compEmbed_hasInduced (compEmbed_union ek2 eright hdisj2))

/-! ## Section 3: Theorem 10 and Theorem 11 (Odd-Characteristic Finite Fields) -/

/-- **Theorem 10:** A graph `H` has form `(2.1)` (`HasStructDecomp H 0 (m + 1)`) or form `(2.2)`
(`HasStructDecomp H 2 m`) iff `H` avoids the 9 forbidden induced subgraphs
`P_4, paw u K_1, diamond u K_1, W_hat_4, K_{2,2,2}, 3 K_3, (m + 2) K_2 u K_1,
K_2 u (2 K_1 u m P_3), K_1 u (m + 1) P_3`. -/
theorem theorem10_odd_struct_iff {n : Nat} (m : Nat) (H : FinGraph n) :
    (HasStructDecomp H 0 (m + 1) \/ HasStructDecomp H 2 m) <->
    (IsFree (pathGraph 4) H /\
     IsFree (pawGraph.union (completeGraph 1)) H /\
     IsFree (diamondGraph.union (completeGraph 1)) H /\
     IsFree wHat4Graph H /\
     IsFree (completeTripartite 2 2 2) H /\
     IsFree (graphRep 3 (completeGraph 3)) H /\
     IsFree (forbOddEdge m) H /\
     IsFree (forbOddMix m) H /\
     IsFree (forbOddBip m) H) := by
  have hnd3k3 : HasNoDomVertex (graphRep 3 (completeGraph 3)) :=
    hasNoDomVertex_graphRep (completeGraph 3) (by omega) (by omega)
  have hndEdge : HasNoDomVertex (forbOddEdge m) :=
    hasNoDomVertex_union (graphRep (m + 2) (completeGraph 2)) (completeGraph 1) (by omega) (by omega)
  have hndMix : HasNoDomVertex (forbOddMix m) :=
    hasNoDomVertex_union (completeGraph 2) ((emptyGraph 2).union (graphRep m (pathGraph 3)))
      (by omega) (by omega)
  have hndBip : HasNoDomVertex (forbOddBip m) :=
    hasNoDomVertex_union (completeGraph 1) (graphRep (m + 1) (pathGraph 3)) (by omega) (by omega)
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . have hex : exists t k : Nat, HasStructDecomp H t k :=
      Or.elim h (fun h1 => Exists.intro 0 (Exists.intro (m + 1) h1))
        (fun h2 => Exists.intro 2 (Exists.intro m h2))
    have h9 := (theorem9_iff H).mp hex
    have hu : HasUnionDecomp (nonDomGraph H) 2 m \/ HasUnionDecomp (nonDomGraph H) 0 (m + 1) :=
      Or.elim h (fun h1 => Or.inr ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mp h1))
        (fun h2 => Or.inl ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mp h2))
    have h8 := (prop8_iff m (nonDomGraph H)).mp hu
    exact And.intro h9.1 (And.intro h9.2.1 (And.intro h9.2.2.1 (And.intro h9.2.2.2.1
      (And.intro h9.2.2.2.2 (And.intro
        ((isFree_nonDom_iff H _ hnd3k3).mpr h8.1)
        (And.intro ((isFree_nonDom_iff H _ hndEdge).mpr h8.2.2.2.1)
          (And.intro ((isFree_nonDom_iff H _ hndMix).mpr h8.2.1)
            ((isFree_nonDom_iff H _ hndBip).mpr h8.2.2.1))))))))
  . let (And.intro hp4 (And.intro hpaw1 (And.intro hdia1 (And.intro hw4 (And.intro hk222
      (And.intro h3k3 (And.intro hedge (And.intro hmix hbip)))))))) := h
    let (Exists.intro _ (Exists.intro _ hsd)) :=
      (theorem9_iff H).mpr (And.intro hp4 (And.intro hpaw1 (And.intro hdia1 (And.intro hw4 hk222))))
    have h7 := prop7_fwd ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mp hsd)
    have h8 := (prop8_iff m (nonDomGraph H)).mpr
      (And.intro ((isFree_nonDom_iff H _ hnd3k3).mp h3k3)
        (And.intro ((isFree_nonDom_iff H _ hndMix).mp hmix)
          (And.intro ((isFree_nonDom_iff H _ hndBip).mp hbip)
            (And.intro ((isFree_nonDom_iff H _ hndEdge).mp hedge)
              (And.intro h7.1 (And.intro h7.2.1 h7.2.2))))))
    exact Or.elim h8
      (fun h2m => Or.inr ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mpr h2m))
      (fun h0m => Or.inl ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mpr h0m))

private theorem compl_base5_iff {n : Nat} (G : FinGraph n) :
    (IsFree (pathGraph 4) G.compl /\
     IsFree (pawGraph.union (completeGraph 1)) G.compl /\
     IsFree (diamondGraph.union (completeGraph 1)) G.compl /\
     IsFree wHat4Graph G.compl /\
     IsFree (completeTripartite 2 2 2) G.compl) <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G) := by
  have hp4 : IsFree (pathGraph 4) G.compl <-> IsFree (pathGraph 4) G :=
    Iff.trans (isFree_iso_right (finGraphIsoSymm pathGraph4ComplIso))
      (isFree_compl_iff G (pathGraph 4))
  have hdart : IsFree (pawGraph.union (completeGraph 1)) G.compl <-> IsFree dartGraph G := by
    have h1 := isFree_iso_right (G := G.compl) (finGraphUnionComm pawGraph (completeGraph 1))
    have h2 : IsFree ((completeGraph 1).union pawGraph) G.compl <-> IsFree dartGraph G :=
      (isFree_compl_left_iff G ((completeGraph 1).union pawGraph)).symm
    exact Iff.trans h1 h2
  have hlt : IsFree (diamondGraph.union (completeGraph 1)) G.compl <-> IsFree ltimesGraph G :=
    (isFree_compl_left_iff G (diamondGraph.union (completeGraph 1))).symm
  have hp3k2 : IsFree wHat4Graph G.compl <-> IsFree ((pathGraph 3).union (completeGraph 2)) G := by
    have h1 := (isFree_compl_left_iff G wHat4Graph).symm
    rw [wHat4Graph_compl] at h1
    exact Iff.trans h1 (isFree_iso_right (finGraphUnionComm (completeGraph 2) (pathGraph 3)))
  have h3k2 : IsFree (completeTripartite 2 2 2) G.compl <-> IsFree (graphRep 3 (completeGraph 2)) G :=
    Iff.trans (isFree_compl_left_iff G (completeTripartite 2 2 2)).symm
      (isFree_iso_right (completeTripartiteDiagComplIso 2))
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . exact And.intro (hp4.mp h.1) (And.intro (hdart.mp h.2.1) (And.intro (hlt.mp h.2.2.1)
      (And.intro (hp3k2.mp h.2.2.2.1) (h3k2.mp h.2.2.2.2))))
  . exact And.intro (hp4.mpr h.1) (And.intro (hdart.mpr h.2.1) (And.intro (hlt.mpr h.2.2.1)
      (And.intro (hp3k2.mpr h.2.2.2.1) (h3k2.mpr h.2.2.2.2))))

/-- **Theorem 11 (Odd-Characteristic Forbidden-Subgraph Characterization):** For any finite
field `K` of odd order `q` (`m = (q - 1) / 2`), `mr(K, G) <= 2` iff `G` avoids the 9
forbidden induced subgraphs `P_4, dart, ltimes, P_3 u K_2, 3 K_2, K_{3,3,3},
((m + 2) K_2 u K_1)^c, (K_2 u (2 K_1 u m P_3))^c, (K_1 u (m + 1) P_3)^c`. -/
theorem theorem11_odd_iff {F : Type} (K : FinField F) (hc : Not (isChar2 K.toFieldOps))
    {n : Nat} (G : FinGraph n) :
    let m := (K.elems.length - 1) / 2
    MinRankLe K.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G /\
     IsFree (completeTripartite 3 3 3) G /\
     IsFree (forbOddEdge m).compl G /\
     IsFree (forbOddMix m).compl G /\
     IsFree (forbOddBip m).compl G) := by
  dsimp only
  have hodd := odd_elems_of_not_char2 K hc
  have hge3 := finField_elems_ge_three_of_not_char2 K hc
  have hplus : (K.elems.length + 1) / 2 = (K.elems.length - 1) / 2 + 1 := by omega
  have h34 := theorem3_4_odd_iff K hc G
  rw [hplus] at h34
  have h10 := theorem10_odd_struct_iff ((K.elems.length - 1) / 2) G.compl
  have hbase := compl_base5_iff G
  have hk333 : IsFree (graphRep 3 (completeGraph 3)) G.compl <-> IsFree (completeTripartite 3 3 3) G := by
    have h1 := isFree_compl_iff G (completeTripartite 3 3 3)
    have h2 := isFree_iso_right (G := G.compl) (completeTripartiteDiagComplIso 3)
    exact Iff.trans h2.symm h1
  refine Iff.trans (Iff.trans h34 h10) (Iff.intro (fun h => ?_) (fun h => ?_))
  . have hb := hbase.mp (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 h.2.2.2.2.1))))
    exact And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 (And.intro hb.2.2.2.1 (And.intro hb.2.2.2.2
      (And.intro (hk333.mp h.2.2.2.2.2.1)
        (And.intro ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.2.1)
          (And.intro ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.2.2.1)
            ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.2.2.2))))))))
  . have hb := hbase.mpr (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 h.2.2.2.2.1))))
    exact And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 (And.intro hb.2.2.2.1 (And.intro hb.2.2.2.2
      (And.intro (hk333.mpr h.2.2.2.2.2.1)
        (And.intro ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.2.1)
          (And.intro ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.2.2.1)
            ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.2.2.2))))))))

private theorem not_char2_gf3 : Not (isChar2 gf3.toFieldOps) := by
  intro h; dsimp only [isChar2, gf3, GFp] at h
  have hv := congrArg Fin.val h; dsimp only at hv; omega

private theorem not_char2_gf5 : Not (isChar2 gf5.toFieldOps) := by
  intro h; dsimp only [isChar2, gf5, GFp] at h
  have hv := congrArg Fin.val h; dsimp only at hv; omega

private theorem char2_gf2 : isChar2 gf2.toFieldOps := rfl

private theorem char2_GF4 : isChar2 GF4.toFieldOps := rfl

/-- `GF(3)` (`m = 1`) specialization of Theorem 11. -/
theorem theorem11_gf3_iff {n : Nat} (G : FinGraph n) :
    MinRankLe gf3.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G /\
     IsFree (completeTripartite 3 3 3) G /\
     IsFree (forbOddEdge 1).compl G /\
     IsFree (forbOddMix 1).compl G /\
     IsFree (forbOddBip 1).compl G) :=
  theorem11_odd_iff gf3 not_char2_gf3 G

/-- `GF(5)` (`m = 2`) specialization of Theorem 11. -/
theorem theorem11_gf5_iff {n : Nat} (G : FinGraph n) :
    MinRankLe gf5.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G /\
     IsFree (completeTripartite 3 3 3) G /\
     IsFree (forbOddEdge 2).compl G /\
     IsFree (forbOddMix 2).compl G /\
     IsFree (forbOddBip 2).compl G) :=
  theorem11_odd_iff gf5 not_char2_gf5 G

/-! ## Section 4: Proposition 13, Theorem 14, and Theorem 15 (Characteristic 2) -/

/-- **Proposition 13:** For `h >= 1` (representing `2^{t-1}`), a graph `H` can be expressed
as either the union of at most `2 * h + 1` complete graphs or as the union of at most `1`
complete graph and at most `h` complete bipartite graphs iff `H` avoids
`(P_3 u 2 K_3, P_4, paw, diamond, (h + 1) K_2 u (h + 1) K_1, P_3 u (h K_2 u K_1),
2 K_3 u (2 * h) K_1, h P_3 u 2 K_1)`. -/
theorem prop13_iff {n : Nat} (h : Nat) (hh : 1 <= h) (H : FinGraph n) :
    (HasUnionDecomp H (2 * h + 1) 0 \/ HasUnionDecomp H 1 h) <->
    (IsFree forbChar2P3K3 H /\
     IsFree (pathGraph 4) H /\
     IsFree pawGraph H /\
     IsFree diamondGraph H /\
     IsFree (forbChar2EdgeIso h) H /\
     IsFree (forbChar2P3EdgeIso h) H /\
     IsFree (forbChar2K3Iso h) H /\
     IsFree (forbChar2P3Iso h) H) := by
  refine Iff.intro (fun hu => ?_) (fun hf => ?_)
  . have h7 : IsFree (pathGraph 4) H /\ IsFree pawGraph H /\ IsFree diamondGraph H :=
      Or.elim hu prop7_fwd prop7_fwd
    refine And.intro ?_ (And.intro h7.1 (And.intro h7.2.1 (And.intro h7.2.2
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    . intro hind
      have hb := (hasInduced_iso_right iso_forbChar2P3K3_block).mp hind
      rcases hu with hcl | h1h
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound hcl hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h1h hb; omega
    . intro hind
      have hb := (hasInduced_iso_right (iso_forbChar2EdgeIso_block h)).mp hind
      rcases hu with hcl | h1h
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound hcl hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h1h hb; omega
    . intro hind
      have hb := (hasInduced_iso_right (iso_forbChar2P3EdgeIso_block h)).mp hind
      rcases hu with hcl | h1h
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound hcl hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h1h hb; omega
    . intro hind
      have hb := (hasInduced_iso_right (iso_forbChar2K3Iso_block h)).mp hind
      rcases hu with hcl | h1h
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound hcl hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h1h hb; omega
    . intro hind
      have hb := (hasInduced_iso_right (iso_forbChar2P3Iso_block h)).mp hind
      rcases hu with hcl | h1h
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound hcl hb; omega
      . let (Exists.intro c1 (Exists.intro c2 hbd)) := unionDecomp_slot_bound h1h hb; omega
  . let (And.intro hp3k3 (And.intro hp4 (And.intro hpaw (And.intro hdia
      (And.intro hedgeIso (And.intro hp3EdgeIso (And.intro hk3Iso hp3Iso))))))) := hf
    let (Nonempty.intro P) := prop7_compPartition H hp4 hpaw hdia
    by_cases hl0 : P.l = 0
    . by_cases htot : P.j + P.e + P.z <= 2 * h + 1
      . exact Or.inl (compPartition_alloc_iso_to_clique P P.e (Nat.le_refl _) (by omega) (by omega))
      . by_cases hje : h + 1 <= P.j + P.e
        . exfalso
          let ce := allCliqIds P ++ allEdgeIds P
          let L := ce ++ allIsoIds P
          have hndL : L.Nodup := nodup_cei P
          have hlence : ce.length = P.j + P.e := by
            simp only [ce, allCliqIds, allEdgeIds, List.length_append, List.length_map, List.length_finRange]
          have hlenL : L.length = P.j + P.e + P.z := by
            simp only [L, hlence, allIsoIds, List.length_append, List.length_map, List.length_finRange]
          have htake1 : L.take (h + 1) = ce.take (h + 1) :=
            take_append_left_eq (h + 1) ce (allIsoIds P) (by omega)
          have hlen1 : (L.take (h + 1)).length = h + 1 := by simp only [List.length_take]; omega
          let L2 := (L.drop (h + 1)).take (h + 1)
          have hlen2 : L2.length = h + 1 := by
            simp only [L2, List.length_take, List.length_drop]; omega
          have ek2 := compEmbed_k2_list P (L.take (h + 1)) hlen1 (nodup_take (h + 1) hndL)
            (fun c hc => by
              rw [htake1] at hc
              rcases List.mem_append.mp (List.mem_of_mem_take hc) with hcl | hed
              . let (Exists.intro _ h1) := isCliq_of_mem_allCliqIds P hcl; rw [h1]; trivial
              . let (Exists.intro _ h1) := isEdge_of_mem_allEdgeIds P hed; rw [h1]; trivial)
          have ek1 := compEmbed_empty_of_list P L2 hlen2 (nodup_take (h + 1) (nodup_drop (h + 1) hndL))
          have hdisj : forall c, Membership.mem (L.take (h + 1)) c -> Not (Membership.mem L2 c) :=
            fun c hc hm2 => nodup_take_drop_disj (h + 1) hndL c hc (List.mem_of_mem_take hm2)
          exact hedgeIso (compEmbed_hasInduced (compEmbed_union ek2 ek1 hdisj))
        . by_cases hj2 : 2 <= P.j
          . exfalso
            let L := allCliqIds P ++ (allEdgeIds P ++ allIsoIds P)
            have hndL : L.Nodup := by
              have h := nodup_cei P
              simpa [L, List.append_assoc] using h
            have hlenL : L.length = P.j + P.e + P.z := by
              simp only [L, allCliqIds, allEdgeIds, allIsoIds,
                List.length_append, List.length_map, List.length_finRange]; omega
            have htake1 : L.take 2 = (allCliqIds P).take 2 :=
              take_append_left_eq 2 (allCliqIds P) _
                (by simp only [allCliqIds, List.length_map, List.length_finRange]; omega)
            have hlen1 : (L.take 2).length = 2 := by simp only [List.length_take]; omega
            let L2 := (L.drop 2).take (2 * h)
            have hlen2 : L2.length = 2 * h := by
              simp only [L2, List.length_take, List.length_drop]; omega
            have ek3 := compEmbed_k3_list P (L.take 2) hlen1 (nodup_take 2 hndL)
              (fun c hc => by rw [htake1] at hc; exact List.mem_of_mem_take hc)
            have ek1 := compEmbed_empty_of_list P L2 hlen2 (nodup_take (2 * h) (nodup_drop 2 hndL))
            have hdisj : forall c, Membership.mem (L.take 2) c -> Not (Membership.mem L2 c) :=
              fun c hc hm2 => nodup_take_drop_disj 2 hndL c hc (List.mem_of_mem_take hm2)
            exact hk3Iso (compEmbed_hasInduced (compEmbed_union ek3 ek1 hdisj))
          . let ec := Nat.min P.e (1 - P.j)
            have hec : ec <= P.e := Nat.min_le_left _ _
            have hec1 : ec <= 1 - P.j := Nat.min_le_right _ _
            have hk : P.l + (P.e - ec) + (if P.z = 0 then 0 else 1) <= h := by
              by_cases hz : P.z = 0
              . simp only [hz, ite_true]; omega
              . simp only [hz, ite_false]
                by_cases hj0 : P.j = 0
                . by_cases he0 : P.e = 0
                  . have hmin : ec = 0 := by dsimp only [ec]; rw [he0]; exact Nat.min_eq_left (by omega)
                    omega
                  . have hmin : ec = 1 := by dsimp only [ec]; rw [hj0]; exact Nat.min_eq_right (by omega)
                    omega
                . have hj1 : P.j = 1 := by omega
                  have hmin : ec = 0 := by dsimp only [ec]; rw [hj1]; exact Nat.min_eq_right (by omega)
                  omega
            exact Or.inr (compPartition_alloc_iso_to_bip P ec hec (by omega) hk)
    . have hl1 : 1 <= P.l := by omega
      have hj_le : P.j <= 1 := by
        by_cases hj2 : 2 <= P.j
        . exfalso
          have ep3 := compEmbed_p3 P (Fin.mk 0 (by omega))
          let cs := (allCliqIds P).take 2
          have hlen : cs.length = 2 := by
            simp only [cs, allCliqIds, List.length_take, List.length_map, List.length_finRange]; omega
          have ek3 := compEmbed_k3_list P cs hlen (nodup_take 2 (nodup_allCliqIds P))
            (fun _ hc => List.mem_of_mem_take hc)
          have hdisj : forall c, Membership.mem [Sum.inl (Sum.inr (Fin.mk 0 (by omega)))] c ->
              Not (Membership.mem cs c) := by
            intro c hc hmc
            let (Exists.intro _ h2) := isCliq_of_mem_allCliqIds P (List.mem_of_mem_take hmc)
            rw [List.mem_singleton.mp hc] at h2; cases h2
          exact hp3k3 (compEmbed_hasInduced (compEmbed_union ep3 ek3 hdisj))
        . omega
      have hl_le : P.l <= h := by
        by_cases hlh : h + 1 <= P.l
        . exfalso
          let cs := (allBipIds P).take h
          have hlen : cs.length = h := by
            simp only [cs, allBipIds, List.length_take, List.length_map, List.length_finRange]; omega
          have ep3s := compEmbed_p3_list P cs hlen (nodup_take h (nodup_allBipIds P))
            (fun _ hc => List.mem_of_mem_take hc)
          let idx_h : Fin P.l := Fin.mk h (by omega)
          have e2k1 := compEmbed_2k1 P idx_h
          have hdisj : forall c, Membership.mem cs c -> Not (Membership.mem [Sum.inl (Sum.inr idx_h)] c) := by
            intro c hc hms
            rw [List.mem_singleton.mp hms] at hc
            have hdrop_mem : Membership.mem ((allBipIds P).drop h) (Sum.inl (Sum.inr idx_h)) := by
              have hlt : 0 < ((allBipIds P).drop h).length := by
                simp only [allBipIds, List.length_drop, List.length_map, List.length_finRange]; omega
              have hget : ((allBipIds P).drop h)[0]'hlt = Sum.inl (Sum.inr idx_h) := by
                simp only [allBipIds, List.getElem_drop, Nat.add_zero, List.getElem_map,
                  List.getElem_finRange]
                exact congrArg (fun x => Sum.inl (Sum.inr x)) (Fin.ext rfl)
              rw [<- hget]; exact List.getElem_mem hlt
            exact nodup_take_drop_disj h (nodup_allBipIds P) _ hc hdrop_mem
          exact hp3Iso (compEmbed_hasInduced (compEmbed_union ep3s e2k1 hdisj))
        . omega
      by_cases hlh : P.l = h
      . by_cases hrest : P.j + P.e + P.z <= 1
        . exact Or.inr (compPartition_alloc_iso_to_clique P P.e (Nat.le_refl _) (by omega) (by omega))
        . exfalso
          have hlen_bip : (allBipIds P).length = h := by
            simp only [allBipIds, List.length_map, List.length_finRange]; omega
          have ep3s := compEmbed_p3_list P (allBipIds P) hlen_bip (nodup_allBipIds P) (fun _ h => h)
          let L2 := (allCliqIds P ++ allEdgeIds P ++ allIsoIds P).take 2
          have hlen2 : L2.length = 2 := by
            simp only [L2, allCliqIds, allEdgeIds, allIsoIds, List.length_take,
              List.length_append, List.length_map, List.length_finRange]; omega
          have e2k1 := compEmbed_empty_of_list P L2 hlen2 (nodup_take 2 (nodup_cei P))
          have hdisj : forall c, Membership.mem (allBipIds P) c -> Not (Membership.mem L2 c) := by
            intro c hc hm2
            have hnd := (List.nodup_append.mp (nodup_bcei P)).2.2
            exact hnd c hc c (List.mem_of_mem_take hm2) rfl
          exact hp3Iso (compEmbed_hasInduced (compEmbed_union ep3s e2k1 hdisj))
      . have hlt : P.l < h := by omega
        have hno_p3EdgeIso : h + 1 <= P.j + P.l + P.e -> h + 2 <= P.j + P.l + P.e + P.z -> False := by
          intro hhe htot
          let b0 : CompId P := Sum.inl (Sum.inr (Fin.mk 0 (by omega)))
          have hb0_head : (allBipIds P).take 1 = [b0] := by
            cases hbl : allBipIds P with
            | nil =>
              have hlen : (allBipIds P).length = P.l := by simp [allBipIds]
              rw [hbl] at hlen; simp at hlen; omega
            | cons x xs =>
              have hx : x = b0 := by
                have h0 : (allBipIds P)[0]'(by simp [allBipIds]; omega) = b0 := by
                  simp [allBipIds, b0]
                simpa [hbl] using h0
              simp [hx]
          let bRest := (allBipIds P).drop 1
          let remEdge := bRest ++ allCliqIds P ++ allEdgeIds P
          let L := remEdge ++ allIsoIds P
          have hndFull : (allBipIds P ++ (allCliqIds P ++ allEdgeIds P ++ allIsoIds P)).Nodup :=
            nodup_bcei P
          have hsplitFull : allBipIds P ++ (allCliqIds P ++ allEdgeIds P ++ allIsoIds P) = b0 :: L := by
            have htake := List.take_append_drop 1 (allBipIds P)
            rw [hb0_head] at htake
            change [b0] ++ bRest = allBipIds P at htake
            rw [<- htake]
            simp only [L, remEdge, List.cons_append, List.nil_append, List.append_assoc]
          rw [hsplitFull] at hndFull
          have hb0_notmem : Not (Membership.mem L b0) := (List.nodup_cons.mp hndFull).1
          have hndL : L.Nodup := (List.nodup_cons.mp hndFull).2
          have hlenRemEdge : remEdge.length = (P.l - 1) + P.j + P.e := by
            simp only [remEdge, bRest, allBipIds, allCliqIds, allEdgeIds,
              List.length_append, List.length_drop, List.length_map, List.length_finRange]
          have hlenL : L.length = (P.l - 1) + P.j + P.e + P.z := by
            simp only [L, hlenRemEdge, allIsoIds, List.length_append, List.length_map, List.length_finRange]
          have htake_eq : L.take h = remEdge.take h :=
            take_append_left_eq h remEdge (allIsoIds P) (by omega)
          have hlen_h : (L.take h).length = h := by simp only [List.length_take]; omega
          have hdrop_pos : 0 < (L.drop h).length := by simp only [List.length_drop]; omega
          let c_k1 : CompId P := (L.drop h)[0]'hdrop_pos
          have ek2 := compEmbed_k2_list P (L.take h) hlen_h (nodup_take h hndL)
            (fun c hc => by
              rw [htake_eq] at hc
              rcases List.mem_append.mp (List.mem_of_mem_take hc) with hbc | hed
              . rcases List.mem_append.mp hbc with hb | hcl
                . let (Exists.intro _ h1) := isBip_of_mem_allBipIds P (List.mem_of_mem_drop hb); rw [h1]; trivial
                . let (Exists.intro _ h1) := isCliq_of_mem_allCliqIds P hcl; rw [h1]; trivial
              . let (Exists.intro _ h1) := isEdge_of_mem_allEdgeIds P hed; rw [h1]; trivial)
          have ek1 := compEmbed_k1 P c_k1
          have hdisj1 : forall c, Membership.mem (L.take h) c -> Not (Membership.mem [c_k1] c) := by
            intro c hc hms
            rw [List.mem_singleton.mp hms] at hc
            exact nodup_take_drop_disj h hndL c_k1 hc (List.getElem_mem hdrop_pos)
          have eright := compEmbed_union ek2 ek1 hdisj1
          have ep3 := compEmbed_p3 P (Fin.mk 0 (by omega))
          have hdisj2 : forall c, Membership.mem [b0] c ->
              Not (Membership.mem (L.take h ++ [c_k1]) c) := by
            intro c hc hmr
            rw [List.mem_singleton.mp hc] at hmr
            rcases List.mem_append.mp hmr with hmt | hms
            . exact hb0_notmem (List.mem_of_mem_take hmt)
            . rw [List.mem_singleton.mp hms] at hb0_notmem
              exact hb0_notmem (List.mem_of_mem_drop (List.getElem_mem hdrop_pos))
          exact hp3EdgeIso (compEmbed_hasInduced (compEmbed_union ep3 eright hdisj2))
        have hsum_le : P.j + P.l + P.e <= h + 1 := by
          by_cases hs : h + 2 <= P.j + P.l + P.e
          . exact False.elim (hno_p3EdgeIso (by omega) (by omega))
          . omega
        by_cases hz0 : P.z = 0
        . let ec := Nat.min P.e (1 - P.j)
          have hec : ec <= P.e := Nat.min_le_left _ _
          have hec1 : ec <= 1 - P.j := Nat.min_le_right _ _
          have hk : P.l + (P.e - ec) <= h := by
            by_cases hcmp : P.e <= 1 - P.j
            . have hmin : ec = P.e := Nat.min_eq_left hcmp; omega
            . have hmin : ec = 1 - P.j := Nat.min_eq_right (by omega); omega
          exact Or.inr (compPartition_alloc_iso_to_clique P ec hec (by omega) hk)
        . have hsum_le_h : P.j + P.l + P.e <= h := by
            by_cases hs : h + 1 <= P.j + P.l + P.e
            . exact False.elim (hno_p3EdgeIso hs (by omega))
            . omega
          let ec := Nat.min P.e (1 - P.j)
          have hec : ec <= P.e := Nat.min_le_left _ _
          have hec1 : ec <= 1 - P.j := Nat.min_le_right _ _
          have hk : P.l + (P.e - ec) + (if P.z = 0 then 0 else 1) <= h := by
            simp only [hz0, ite_false]
            by_cases hcmp : P.e <= 1 - P.j
            . have hmin : ec = P.e := Nat.min_eq_left hcmp; omega
            . have hmin : ec = 1 - P.j := Nat.min_eq_right (by omega); omega
          exact Or.inr (compPartition_alloc_iso_to_bip P ec hec (by omega) hk)

/-- **Theorem 14 (Explicit Inline Proof):** For `h >= 1`, a graph `H` has form `(2.3)`
(`HasStructDecomp H (2 * h + 1) 0`) or form `(2.4)` (`HasStructDecomp H 1 h`) iff `H` avoids
the 10 forbidden induced subgraphs `P_4, paw u K_1, diamond u K_1, W_hat_4, K_{2,2,2},
P_3 u 2 K_3, (h + 1) K_2 u (h + 1) K_1, P_3 u (h K_2 u K_1), 2 K_3 u (2 * h) K_1,
h P_3 u 2 K_1`. -/
theorem theorem14_char2_struct_iff {n : Nat} (h : Nat) (hh : 1 <= h) (H : FinGraph n) :
    (HasStructDecomp H (2 * h + 1) 0 \/ HasStructDecomp H 1 h) <->
    (IsFree (pathGraph 4) H /\
     IsFree (pawGraph.union (completeGraph 1)) H /\
     IsFree (diamondGraph.union (completeGraph 1)) H /\
     IsFree wHat4Graph H /\
     IsFree (completeTripartite 2 2 2) H /\
     IsFree forbChar2P3K3 H /\
     IsFree (forbChar2EdgeIso h) H /\
     IsFree (forbChar2P3EdgeIso h) H /\
     IsFree (forbChar2K3Iso h) H /\
     IsFree (forbChar2P3Iso h) H) := by
  have hnd1 : HasNoDomVertex forbChar2P3K3 :=
    hasNoDomVertex_union (pathGraph 3) (graphRep 2 (completeGraph 3)) (by omega) (by omega)
  have hnd2 : HasNoDomVertex (forbChar2EdgeIso h) :=
    hasNoDomVertex_union (graphRep (h + 1) (completeGraph 2)) (emptyGraph (h + 1)) (by omega) (by omega)
  have hnd3 : HasNoDomVertex (forbChar2P3EdgeIso h) :=
    hasNoDomVertex_union (pathGraph 3) ((graphRep h (completeGraph 2)).union (completeGraph 1))
      (by omega) (by omega)
  have hnd4 : HasNoDomVertex (forbChar2K3Iso h) :=
    hasNoDomVertex_union (graphRep 2 (completeGraph 3)) (emptyGraph (2 * h)) (by omega) (by omega)
  have hnd5 : HasNoDomVertex (forbChar2P3Iso h) :=
    hasNoDomVertex_union (graphRep h (pathGraph 3)) (emptyGraph 2) (by omega) (by omega)
  refine Iff.intro (fun hs => ?_) (fun hf => ?_)
  . have hex : exists t k : Nat, HasStructDecomp H t k :=
      Or.elim hs (fun h1 => Exists.intro (2 * h + 1) (Exists.intro 0 h1))
        (fun h2 => Exists.intro 1 (Exists.intro h h2))
    have h9 := (theorem9_iff H).mp hex
    have hu : HasUnionDecomp (nonDomGraph H) (2 * h + 1) 0 \/ HasUnionDecomp (nonDomGraph H) 1 h :=
      Or.elim hs (fun h1 => Or.inl ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mp h1))
        (fun h2 => Or.inr ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mp h2))
    have h13 := (prop13_iff h hh (nonDomGraph H)).mp hu
    exact And.intro h9.1 (And.intro h9.2.1 (And.intro h9.2.2.1 (And.intro h9.2.2.2.1
      (And.intro h9.2.2.2.2 (And.intro
        ((isFree_nonDom_iff H _ hnd1).mpr h13.1)
        (And.intro ((isFree_nonDom_iff H _ hnd2).mpr h13.2.2.2.2.1)
          (And.intro ((isFree_nonDom_iff H _ hnd3).mpr h13.2.2.2.2.2.1)
            (And.intro ((isFree_nonDom_iff H _ hnd4).mpr h13.2.2.2.2.2.2.1)
              ((isFree_nonDom_iff H _ hnd5).mpr h13.2.2.2.2.2.2.2)))))))))
  . let (And.intro hp4 (And.intro hpaw1 (And.intro hdia1 (And.intro hw4 (And.intro hk222
      (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5))))))))) := hf
    let (Exists.intro _ (Exists.intro _ hsd)) :=
      (theorem9_iff H).mpr (And.intro hp4 (And.intro hpaw1 (And.intro hdia1 (And.intro hw4 hk222))))
    have h7 := prop7_fwd ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mp hsd)
    have h13 := (prop13_iff h hh (nonDomGraph H)).mpr
      (And.intro ((isFree_nonDom_iff H _ hnd1).mp h1)
        (And.intro h7.1 (And.intro h7.2.1 (And.intro h7.2.2
          (And.intro ((isFree_nonDom_iff H _ hnd2).mp h2)
            (And.intro ((isFree_nonDom_iff H _ hnd3).mp h3)
              (And.intro ((isFree_nonDom_iff H _ hnd4).mp h4)
                ((isFree_nonDom_iff H _ hnd5).mp h5))))))))
    exact Or.elim h13
      (fun hcl => Or.inl ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mpr hcl))
      (fun h1h => Or.inr ((hasStructDecomp_iff_nonDom_hasUnionDecomp H).mpr h1h))

/-- **Theorem 15 (Characteristic-2 Forbidden-Subgraph Characterization):** For any finite field
`K` of characteristic 2 (`h = K.elems.length / 2 >= 1`), `mr(K, G) <= 2` iff `G` avoids the
10 forbidden induced subgraphs `P_4, dart, ltimes, P_3 u K_2, 3 K_2, (P_3 u 2 K_3)^c,
((h + 1) K_2 u (h + 1) K_1)^c, (P_3 u (h K_2 u K_1))^c, (2 K_3 u (2 * h) K_1)^c,
(h P_3 u 2 K_1)^c`. -/
theorem theorem15_char2_iff {F : Type} (K : FinField F) (hc : isChar2 K.toFieldOps)
    {n : Nat} (G : FinGraph n) :
    let h := K.elems.length / 2
    MinRankLe K.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G /\
     IsFree forbChar2P3K3.compl G /\
     IsFree (forbChar2EdgeIso h).compl G /\
     IsFree (forbChar2P3EdgeIso h).compl G /\
     IsFree (forbChar2K3Iso h).compl G /\
     IsFree (forbChar2P3Iso h).compl G) := by
  dsimp only
  have hev := even_elems_of_char2 K hc
  have hge2 := finField_elems_ge_two K
  have hh : 1 <= K.elems.length / 2 := by omega
  have hq : K.elems.length + 1 = 2 * (K.elems.length / 2) + 1 := by omega
  have h56 := theorem5_6_char2_iff K hc G
  rw [hq] at h56
  have h14 := theorem14_char2_struct_iff (K.elems.length / 2) hh G.compl
  have hbase := compl_base5_iff G
  refine Iff.trans (Iff.trans h56 h14) (Iff.intro (fun h => ?_) (fun h => ?_))
  . have hb := hbase.mp (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 h.2.2.2.2.1))))
    exact And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 (And.intro hb.2.2.2.1 (And.intro hb.2.2.2.2
      (And.intro ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.1)
        (And.intro ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.2.1)
          (And.intro ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.2.2.1)
            (And.intro ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.2.2.2.1)
              ((isFree_compl_left_iff G _).mpr h.2.2.2.2.2.2.2.2.2)))))))))
  . have hb := hbase.mpr (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 h.2.2.2.2.1))))
    exact And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 (And.intro hb.2.2.2.1 (And.intro hb.2.2.2.2
      (And.intro ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.1)
        (And.intro ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.2.1)
          (And.intro ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.2.2.1)
            (And.intro ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.2.2.2.1)
              ((isFree_compl_left_iff G _).mp h.2.2.2.2.2.2.2.2.2)))))))))

/-- `GF(4)` (`h = 2`) specialization of Theorem 15. -/
theorem theorem15_gf4_iff {n : Nat} (G : FinGraph n) :
    MinRankLe GF4.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G /\
     IsFree forbChar2P3K3.compl G /\
     IsFree (forbChar2EdgeIso 2).compl G /\
     IsFree (forbChar2P3EdgeIso 2).compl G /\
     IsFree (forbChar2K3Iso 2).compl G /\
     IsFree (forbChar2P3Iso 2).compl G) :=
  theorem15_char2_iff GF4 char2_GF4 G

/-! ## Section 5: Theorem 16 (`GF(2)` 7-Graph Reduction) -/

private theorem hasInduced_2k3_2k1 :
    HasInducedSubgraph (graphRep 2 (completeGraph 3)) (emptyGraph 2) :=
  Exists.intro (fun i => if i.val = 0 then Fin.mk 0 (by omega) else Fin.mk 3 (by omega))
    (And.intro (by decide) (by decide))

private theorem hasInduced_1k2k1_2k1 :
    HasInducedSubgraph ((graphRep 1 (completeGraph 2)).union (completeGraph 1)) (emptyGraph 2) :=
  Exists.intro (fun i => if i.val = 0 then Fin.mk 0 (by omega) else Fin.mk 2 (by omega))
    (And.intro (by decide) (by decide))

private theorem hasInduced_2k3_2k2 :
    HasInducedSubgraph (graphRep 2 (completeGraph 3)) (graphRep 2 (completeGraph 2)) :=
  Exists.intro (fun i => Fin.mk ((i.val / 2) * 3 + (i.val % 2)) (by omega))
    (And.intro (by decide) (by decide))

/-- Redundancy #1 in `GF(2)`: `(P_3 u 2 K_3)^c` contains `(P_3 u 2 K_1)^c` as an induced subgraph. -/
theorem gf2_redundancy_p3_2k3 :
    HasInducedSubgraph forbChar2P3K3.compl ((pathGraph 3).union (emptyGraph 2)).compl :=
  (hasInduced_compl_iff _ _).mpr (hasInduced_union_mono (hasInduced_refl _) hasInduced_2k3_2k1)

/-- Redundancy #2 in `GF(2)`: `(P_3 u (1 K_2 u K_1))^c` contains `(P_3 u 2 K_1)^c` as an
induced subgraph. -/
theorem gf2_redundancy_p3_k2_k1 :
    HasInducedSubgraph (forbChar2P3EdgeIso 1).compl ((pathGraph 3).union (emptyGraph 2)).compl :=
  (hasInduced_compl_iff _ _).mpr (hasInduced_union_mono (hasInduced_refl _) hasInduced_1k2k1_2k1)

/-- Redundancy #3 in `GF(2)`: `(2 K_3 u 2 K_1)^c` contains `P_3 v P_3` as an induced subgraph. -/
theorem gf2_redundancy_2k3_2k1 :
    HasInducedSubgraph (forbChar2K3Iso 1).compl ((pathGraph 3).join (pathGraph 3)) := by
  have h1 : HasInducedSubgraph (forbChar2K3Iso 1) (forbChar2EdgeIso 1) :=
    hasInduced_union_mono hasInduced_2k3_2k2 (hasInduced_refl _)
  have h2 : HasInducedSubgraph (forbChar2K3Iso 1).compl (forbChar2EdgeIso 1).compl :=
    (hasInduced_compl_iff _ _).mpr h1
  have hiso : FinGraphIso (forbChar2EdgeIso 1).compl ((pathGraph 3).join (pathGraph 3)) := by
    have h := finGraphIsoCompl path3JoinPath3ComplIso
    rw [finGraph_compl_compl] at h
    exact finGraphIsoSymm h
  exact (hasInduced_iso_right hiso).mp h2

/-- **Theorem 16 (`GF(2)` 7-Graph Characterization):** For any graph `G`, `mr(GF(2), G) <= 2`
iff `G` avoids the 7 forbidden induced subgraphs `P_4, dart, ltimes, P_3 u K_2, 3 K_2,
P_3 v P_3, (P_3 u 2 K_1)^c`. -/
theorem theorem16_gf2_iff {n : Nat} (G : FinGraph n) :
    MinRankLe gf2.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G /\
     IsFree ((pathGraph 3).join (pathGraph 3)) G /\
     IsFree (((pathGraph 3).union (emptyGraph 2)).compl) G) := by
  have h15 := theorem15_char2_iff gf2 char2_gf2 G
  have hiso_p3v : FinGraphIso (forbChar2EdgeIso 1).compl ((pathGraph 3).join (pathGraph 3)) := by
    have h := finGraphIsoCompl path3JoinPath3ComplIso
    rw [finGraph_compl_compl] at h
    exact finGraphIsoSymm h
  have hiso_p32k1 : FinGraphIso (forbChar2P3Iso 1).compl ((pathGraph 3).union (emptyGraph 2)).compl :=
    finGraphIsoCompl (finGraphUnionCong (graphRepOneIso (pathGraph 3)) (finGraphIsoRefl _))
  refine Iff.trans h15 (Iff.intro (fun h => ?_) (fun h => ?_))
  . exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1
      (And.intro ((isFree_iso_right hiso_p3v).mp h.2.2.2.2.2.2.1)
        ((isFree_iso_right hiso_p32k1).mp h.2.2.2.2.2.2.2.2.2))))))
  . let (And.intro hp4 (And.intro hdart (And.intro hlt (And.intro hp3k2
      (And.intro h3k2 (And.intro hp3v hp32k1)))))) := h
    exact And.intro hp4 (And.intro hdart (And.intro hlt (And.intro hp3k2 (And.intro h3k2
      (And.intro (isFree_of_hasInduced gf2_redundancy_p3_2k3 hp32k1)
        (And.intro ((isFree_iso_right hiso_p3v).mpr hp3v)
          (And.intro (isFree_of_hasInduced gf2_redundancy_p3_k2_k1 hp32k1)
            (And.intro (isFree_of_hasInduced gf2_redundancy_2k3_2k1 hp3v)
              ((isFree_iso_right hiso_p32k1).mpr hp32k1)))))))))

/-! ## Section 6: Connected-Graph Reductions (Theorems 19, 20, and 21) -/

/-- **Theorem 19 (Odd Characteristic, Connected Graphs):** For a connected graph `G` and any
finite field `K` of odd order `q` (`m = (q - 1) / 2`), `mr(K, G) <= 2` iff `G` avoids the
7 forbidden induced subgraphs `P_4, dart, ltimes, K_{3,3,3}, ((m + 2) K_2 u K_1)^c,
(K_2 u (2 K_1 u m P_3))^c, (K_1 u (m + 1) P_3)^c`. -/
theorem theorem19_odd_connected_iff {F : Type} (K : FinField F) (hc : Not (isChar2 K.toFieldOps))
    {n : Nat} (G : FinGraph n) (hconn : CGraph.IsConnected G.toCGraph) :
    let m := (K.elems.length - 1) / 2
    MinRankLe K.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree (completeTripartite 3 3 3) G /\
     IsFree (forbOddEdge m).compl G /\
     IsFree (forbOddMix m).compl G /\
     IsFree (forbOddBip m).compl G) := by
  dsimp only
  refine Iff.trans (theorem11_odd_iff K hc G) (Iff.intro (fun h => ?_) (fun h => ?_))
  . exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.2.2))
  . have hdrop := connected_p4_dart_ltimes_imp_p3k2_3k2 G hconn (And.intro h.1 (And.intro h.2.1 h.2.2.1))
    exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
      (And.intro hdrop.1 (And.intro hdrop.2 h.2.2.2))))

/-- **Theorem 20 (Characteristic 2, Connected Graphs):** For a connected graph `G` and any
finite field `K` of characteristic 2 (`h = K.elems.length / 2`), `mr(K, G) <= 2` iff `G` avoids
the 8 forbidden induced subgraphs `P_4, dart, ltimes, (P_3 u 2 K_3)^c,
((h + 1) K_2 u (h + 1) K_1)^c, (P_3 u (h K_2 u K_1))^c, (2 K_3 u (2 * h) K_1)^c,
(h P_3 u 2 K_1)^c`. -/
theorem theorem20_char2_connected_iff {F : Type} (K : FinField F) (hc : isChar2 K.toFieldOps)
    {n : Nat} (G : FinGraph n) (hconn : CGraph.IsConnected G.toCGraph) :
    let h := K.elems.length / 2
    MinRankLe K.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree forbChar2P3K3.compl G /\
     IsFree (forbChar2EdgeIso h).compl G /\
     IsFree (forbChar2P3EdgeIso h).compl G /\
     IsFree (forbChar2K3Iso h).compl G /\
     IsFree (forbChar2P3Iso h).compl G) := by
  dsimp only
  refine Iff.trans (theorem15_char2_iff K hc G) (Iff.intro (fun h => ?_) (fun h => ?_))
  . exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.2.2))
  . have hdrop := connected_p4_dart_ltimes_imp_p3k2_3k2 G hconn (And.intro h.1 (And.intro h.2.1 h.2.2.1))
    exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
      (And.intro hdrop.1 (And.intro hdrop.2 h.2.2.2))))

/-- **Theorem 21 (`GF(2)`, Connected Graphs):** For a connected graph `G`, `mr(GF(2), G) <= 2`
iff `G` avoids the 5 forbidden induced subgraphs `P_4, dart, ltimes, P_3 v P_3,
(P_3 u 2 K_1)^c`. -/
theorem theorem21_gf2_connected_iff {n : Nat} (G : FinGraph n)
    (hconn : CGraph.IsConnected G.toCGraph) :
    MinRankLe gf2.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).join (pathGraph 3)) G /\
     IsFree (((pathGraph 3).union (emptyGraph 2)).compl) G) := by
  refine Iff.trans (theorem16_gf2_iff G) (Iff.intro (fun h => ?_) (fun h => ?_))
  . exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.2.2))
  . have hdrop := connected_p4_dart_ltimes_imp_p3k2_3k2 G hconn (And.intro h.1 (And.intro h.2.1 h.2.2.1))
    exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
      (And.intro hdrop.1 (And.intro hdrop.2 h.2.2.2))))

/-! ## Section 7: Concrete Witnesses, Field Separation, and Connectedness Necessity -/

private theorem hasStructDecomp_forbOddEdge_cliques (m : Nat) :
    HasStructDecomp (forbOddEdge m) (m + 3) 0 := by
  refine Exists.intro (fun v =>
    if h : v.val < (m + 2) * 2 then
      DecompRole.clique (Fin.mk (v.val / 2) (by omega))
    else
      DecompRole.clique (Fin.mk (m + 2) (by omega))) ?_
  intro u v huv
  dsimp only [forbOddEdge, FinGraph.union, graphRep, completeGraph]
  by_cases hu : u.val < (m + 2) * 2 <;> by_cases hv : v.val < (m + 2) * 2
  . simp only [hu, hv, dite_true, decompAdj]
    have hpos : (0 : Nat) < 2 := by omega
    simp only [hpos, dite_true]
    by_cases hq : u.val / 2 = v.val / 2
    . have hmod_ne : Ne (u.val % 2) (v.val % 2) := fun hm =>
        huv (Fin.ext (by omega))
      have hne_fin : Ne (Fin.mk (u.val % 2) (Nat.mod_lt _ hpos))
          (Fin.mk (v.val % 2) (Nat.mod_lt _ hpos)) := fun h => hmod_ne (congrArg Fin.val h)
      have hfin_eq : (Fin.mk (u.val / 2) (by omega) : Fin (m + 3)) =
          Fin.mk (v.val / 2) (by omega) := Fin.ext hq
      simp only [beq_iff_eq.mpr hq, ite_true, beq_false_of_ne hne_fin, beq_iff_eq.mpr hfin_eq]; rfl
    . have hfin_ne : Ne (Fin.mk (u.val / 2) (by omega) : Fin (m + 3))
          (Fin.mk (v.val / 2) (by omega)) := fun h => hq (congrArg Fin.val h)
      simp only [beq_false_of_ne hq, Bool.false_eq_true, ite_false, beq_false_of_ne hfin_ne]
  . simp only [hu, hv, dite_true, dite_false, decompAdj]
    have hne : Ne (Fin.mk (u.val / 2) (by omega) : Fin (m + 3)) (Fin.mk (m + 2) (by omega)) :=
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    exact (beq_false_of_ne hne).symm
  . simp only [hu, hv, dite_true, dite_false, decompAdj]
    have hne : Ne (Fin.mk (m + 2) (by omega) : Fin (m + 3)) (Fin.mk (v.val / 2) (by omega)) :=
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    exact (beq_false_of_ne hne).symm
  . exfalso; exact huv (Fin.ext (by omega))

private theorem hasStructDecomp_forbOddEdge_2_m1 (m : Nat) :
    HasStructDecomp (forbOddEdge m) 2 (m + 1) := by
  refine Exists.intro (fun v =>
    if h : v.val < (m + 2) * 2 then
      if h2 : v.val / 2 < 2 then
        DecompRole.clique (Fin.mk (v.val / 2) h2)
      else
        if v.val % 2 = 0 then DecompRole.bipL (Fin.mk (v.val / 2 - 2) (by omega))
        else DecompRole.bipR (Fin.mk (v.val / 2 - 2) (by omega))
    else
      DecompRole.bipL (Fin.mk m (by omega))) ?_
  intro u v huv
  dsimp only [forbOddEdge, FinGraph.union, graphRep, completeGraph]
  have hpos : (0 : Nat) < 2 := by omega
  by_cases hu : u.val < (m + 2) * 2 <;> by_cases hv : v.val < (m + 2) * 2
  . simp only [hu, hv, hpos, dite_true]
    by_cases hu2 : u.val / 2 < 2 <;> by_cases hv2 : v.val / 2 < 2
    . simp only [hu2, hv2, dite_true, decompAdj]
      by_cases hq : u.val / 2 = v.val / 2
      . have hne_fin : Ne (Fin.mk (u.val % 2) (Nat.mod_lt _ hpos))
            (Fin.mk (v.val % 2) (Nat.mod_lt _ hpos)) := fun h =>
          huv (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        have hfeq : (Fin.mk (u.val / 2) hu2 : Fin 2) = Fin.mk (v.val / 2) hv2 := Fin.ext hq
        simp only [beq_iff_eq.mpr hq, ite_true, beq_false_of_ne hne_fin, beq_iff_eq.mpr hfeq]; rfl
      . have hfne : Ne (Fin.mk (u.val / 2) hu2 : Fin 2) (Fin.mk (v.val / 2) hv2) :=
          fun h => hq (congrArg Fin.val h)
        simp only [beq_false_of_ne hq, Bool.false_eq_true, ite_false, beq_false_of_ne hfne]
    . have hq : Ne (u.val / 2) (v.val / 2) := by omega
      simp only [hu2, hv2, dite_true, dite_false, beq_false_of_ne hq, Bool.false_eq_true, ite_false]
      by_cases hvm : v.val % 2 = 0 <;> simp [hvm, decompAdj]
    . have hq : Ne (u.val / 2) (v.val / 2) := by omega
      simp only [hu2, hv2, dite_true, dite_false, beq_false_of_ne hq, Bool.false_eq_true, ite_false]
      by_cases hum : u.val % 2 = 0 <;> simp [hum, decompAdj]
    . simp only [hu2, hv2, dite_false]
      by_cases hq : u.val / 2 = v.val / 2
      . have hne_mod : Ne (u.val % 2) (v.val % 2) := fun hm => huv (Fin.ext (by omega))
        have hne_fin : Ne (Fin.mk (u.val % 2) (Nat.mod_lt _ hpos))
            (Fin.mk (v.val % 2) (Nat.mod_lt _ hpos)) := fun h => hne_mod (congrArg Fin.val h)
        have hfeq : (Fin.mk (u.val / 2 - 2) (by omega) : Fin (m + 1)) =
            Fin.mk (v.val / 2 - 2) (by omega) := Fin.ext (by dsimp only; omega)
        simp only [beq_iff_eq.mpr hq, ite_true, beq_false_of_ne hne_fin]
        by_cases hum : u.val % 2 = 0
        . have hvm : Not (v.val % 2 = 0) := by omega
          simp only [hum, hvm, ite_true, ite_false, decompAdj, beq_iff_eq.mpr hfeq]; rfl
        . have hvm : v.val % 2 = 0 := by omega
          simp only [hum, hvm, ite_true, ite_false, decompAdj, beq_iff_eq.mpr hfeq]; rfl
      . have hfne : Ne (Fin.mk (u.val / 2 - 2) (by omega) : Fin (m + 1))
            (Fin.mk (v.val / 2 - 2) (by omega)) := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [beq_false_of_ne hq, Bool.false_eq_true, ite_false]
        by_cases hum : u.val % 2 = 0 <;> by_cases hvm : v.val % 2 = 0 <;>
          simp [hum, hvm, decompAdj, beq_false_of_ne hfne]
  . simp only [hu, hv, dite_true, dite_false]
    by_cases hu2 : u.val / 2 < 2
    . simp only [hu2, dite_true, decompAdj]
    . simp only [hu2, dite_false]
      by_cases hum : u.val % 2 = 0
      . simp only [hum, ite_true, decompAdj]
      . simp only [hum, ite_false, decompAdj]
        have hfne : Ne (Fin.mk (u.val / 2 - 2) (by omega) : Fin (m + 1)) (Fin.mk m (by omega)) :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        exact (beq_false_of_ne hfne).symm
  . simp only [hu, hv, dite_true, dite_false]
    by_cases hv2 : v.val / 2 < 2
    . simp only [hv2, dite_true, decompAdj]
    . simp only [hv2, dite_false]
      by_cases hvm : v.val % 2 = 0
      . simp only [hvm, ite_true, decompAdj]
      . simp only [hvm, ite_false, decompAdj]
        have hfne : Ne (Fin.mk m (by omega) : Fin (m + 1)) (Fin.mk (v.val / 2 - 2) (by omega)) :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        exact (beq_false_of_ne hfne).symm
  . exfalso; exact huv (Fin.ext (by omega))

private theorem hasStructDecomp_forbChar2P3Iso_bips (h : Nat) :
    HasStructDecomp (forbChar2P3Iso h) 0 (h + 1) := by
  refine Exists.intro (fun v =>
    if hv : v.val < h * 3 then
      if v.val % 3 = 1 then DecompRole.bipR (Fin.mk (v.val / 3) (by omega))
      else DecompRole.bipL (Fin.mk (v.val / 3) (by omega))
    else
      DecompRole.bipL (Fin.mk h (by omega))) ?_
  intro u v huv
  dsimp only [forbChar2P3Iso, FinGraph.union, graphRep, pathGraph, emptyGraph]
  have hpos : (0 : Nat) < 3 := by omega
  by_cases hu : u.val < h * 3 <;> by_cases hv : v.val < h * 3
  . simp only [hu, hv, hpos, dite_true]
    by_cases hq : u.val / 3 = v.val / 3
    . have hfeq : (Fin.mk (u.val / 3) (by omega) : Fin (h + 1)) =
          Fin.mk (v.val / 3) (by omega) := Fin.ext hq
      have hne_mod : Ne (u.val % 3) (v.val % 3) := fun hm => huv (Fin.ext (by omega))
      simp only [beq_iff_eq.mpr hq, ite_true]
      by_cases hum : u.val % 3 = 1 <;> by_cases hvm : v.val % 3 = 1
      . exfalso; exact hne_mod (by omega)
      . simp only [hum, hvm, ite_true, ite_false, decompAdj, beq_iff_eq.mpr hfeq]
        exact decide_eq_true (by omega)
      . simp only [hum, hvm, ite_true, ite_false, decompAdj, beq_iff_eq.mpr hfeq]
        exact decide_eq_true (by omega)
      . simp only [hum, hvm, ite_false, decompAdj]
        exact decide_eq_false (by omega)
    . have hfne : Ne (Fin.mk (u.val / 3) (by omega) : Fin (h + 1))
          (Fin.mk (v.val / 3) (by omega)) := fun h => hq (congrArg Fin.val h)
      simp only [beq_false_of_ne hq, Bool.false_eq_true, ite_false]
      by_cases hum : u.val % 3 = 1 <;> by_cases hvm : v.val % 3 = 1 <;>
        simp [hum, hvm, decompAdj, beq_false_of_ne hfne]
  . simp only [hu, hv, dite_true, dite_false]
    by_cases hum : u.val % 3 = 1
    . simp only [hum, ite_true, decompAdj]
      have hfne : Ne (Fin.mk (u.val / 3) (by omega) : Fin (h + 1)) (Fin.mk h (by omega)) :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      exact (beq_false_of_ne hfne).symm
    . simp only [hum, ite_false, decompAdj]
  . simp only [hu, hv, dite_true, dite_false]
    by_cases hvm : v.val % 3 = 1
    . simp only [hvm, ite_true, decompAdj]
      have hfne : Ne (Fin.mk h (by omega) : Fin (h + 1)) (Fin.mk (v.val / 3) (by omega)) :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      exact (beq_false_of_ne hfne).symm
    . simp only [hvm, ite_false, decompAdj]
  . simp only [hu, hv, dite_false, decompAdj]

/-- Paper Introduction Witness #1 (`(P_3 u 2 K_1)^c`): has `mr(GF(2), G) > 2`, while
`mr(K, G) <= 2` for every finite field `K` with `|K| >= 3` (including `GF(3)` and `GF(4)`). -/
theorem witness_p3_2k1_compl_separates :
    Not (MinRankLe gf2.toFieldOps ((pathGraph 3).union (emptyGraph 2)).compl 2) /\
    (forall {F : Type} (K : FinField F), 3 <= K.elems.length ->
      MinRankLe K.toFieldOps ((pathGraph 3).union (emptyGraph 2)).compl 2) := by
  refine And.intro ?_ ?_
  . intro hmr
    exact ((theorem16_gf2_iff _).mp hmr).2.2.2.2.2.2 (hasInduced_refl _)
  . intro F K hq3
    have hiso : FinGraphIso (forbChar2P3Iso 1) ((pathGraph 3).union (emptyGraph 2)) :=
      finGraphUnionCong (graphRepOneIso (pathGraph 3)) (finGraphIsoRefl _)
    have hsd : HasStructDecomp ((pathGraph 3).union (emptyGraph 2)).compl.compl 0 2 := by
      rw [finGraph_compl_compl]
      exact hasStructDecomp_iso hiso (hasStructDecomp_forbChar2P3Iso_bips 1)
    cases decIsChar2 K.toFieldOps with
    | isTrue hc =>
      have hev := even_elems_of_char2 K hc
      exact theorem6_char2_struct_imp_minRankLe_two K hc _
        (Or.inr (hasStructDecomp_mono (by omega) (by omega) hsd))
    | isFalse hc =>
      have hodd := odd_elems_of_not_char2 K hc
      exact theorem4_odd_struct_imp_minRankLe_two K hc _
        (Or.inl (hasStructDecomp_mono (Nat.le_refl 0) (by omega) hsd))

/-- Paper Introduction Witness #2 (`(3 K_2 u K_1)^c`): has `mr(GF(2), G) > 2` and
`mr(GF(3), G) > 2`, while `mr(K, G) <= 2` for every finite field `K` with `|K| >= 4`
(including `GF(4)` and `GF(5)`). -/
theorem witness_3k2_k1_compl_separates :
    Not (MinRankLe gf2.toFieldOps (forbOddEdge 1).compl 2) /\
    Not (MinRankLe gf3.toFieldOps (forbOddEdge 1).compl 2) /\
    (forall {F : Type} (K : FinField F), 4 <= K.elems.length ->
      MinRankLe K.toFieldOps (forbOddEdge 1).compl 2) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hmr
    have hp3v := ((theorem16_gf2_iff _).mp hmr).2.2.2.2.2.1
    have hsub : HasInducedSubgraph (forbOddEdge 1) (forbChar2EdgeIso 1) :=
      Exists.intro (fun i =>
        match i.val with
        | 0 => Fin.mk 0 (by omega) | 1 => Fin.mk 1 (by omega)
        | 2 => Fin.mk 2 (by omega) | 3 => Fin.mk 3 (by omega)
        | 4 => Fin.mk 4 (by omega) | _ => Fin.mk 6 (by omega))
        (And.intro (by decide) (by decide))
    have hsubc : HasInducedSubgraph (forbOddEdge 1).compl (forbChar2EdgeIso 1).compl :=
      (hasInduced_compl_iff _ _).mpr hsub
    have hiso : FinGraphIso (forbChar2EdgeIso 1).compl ((pathGraph 3).join (pathGraph 3)) := by
      have h := finGraphIsoCompl path3JoinPath3ComplIso
      rw [finGraph_compl_compl] at h
      exact finGraphIsoSymm h
    exact hp3v ((hasInduced_iso_right hiso).mp hsubc)
  . intro hmr
    exact ((theorem11_gf3_iff _).mp hmr).2.2.2.2.2.2.1 (hasInduced_refl _)
  . intro F K hq4
    cases decIsChar2 K.toFieldOps with
    | isTrue hc =>
      have hsd : HasStructDecomp (forbOddEdge 1).compl.compl 4 0 := by
        rw [finGraph_compl_compl]; exact hasStructDecomp_forbOddEdge_cliques 1
      exact theorem6_char2_struct_imp_minRankLe_two K hc _
        (Or.inl (hasStructDecomp_mono (by omega) (Nat.le_refl 0) hsd))
    | isFalse hc =>
      have hodd := odd_elems_of_not_char2 K hc
      have hsd : HasStructDecomp (forbOddEdge 1).compl.compl 2 2 := by
        rw [finGraph_compl_compl]; exact hasStructDecomp_forbOddEdge_2_m1 1
      exact theorem4_odd_struct_imp_minRankLe_two K hc _
        (Or.inr (hasStructDecomp_mono (Nat.le_refl 2) (by omega) hsd))

/-- Characteristic separation witness 1 (`K_{3,3,3}`): `mr(K, K_{3,3,3}) > 2` over every
odd-characteristic finite field, while `mr(K, K_{3,3,3}) <= 2` over every characteristic-2
finite field. -/
theorem witness_k333_separates_char :
    (forall {F : Type} (K : FinField F), Not (isChar2 K.toFieldOps) ->
      Not (MinRankLe K.toFieldOps (completeTripartite 3 3 3) 2)) /\
    (forall {F : Type} (K : FinField F), isChar2 K.toFieldOps ->
      MinRankLe K.toFieldOps (completeTripartite 3 3 3) 2) := by
  refine And.intro ?_ ?_
  . intro F K hc hmr
    exact ((theorem11_odd_iff K hc _).mp hmr).2.2.2.2.2.1 (hasInduced_refl _)
  . intro F K hc
    have hge2 := finField_elems_ge_two K
    have hsd3 : HasStructDecomp (graphRep 3 (completeGraph 3)) 3 0 := by
      refine Exists.intro (fun v => DecompRole.clique (Fin.mk (v.val / 3) (by omega))) ?_
      intro u v huv
      dsimp only [graphRep, completeGraph, decompAdj]
      have hpos : (0 : Nat) < 3 := by omega
      simp only [hpos, dite_true]
      by_cases hq : u.val / 3 = v.val / 3
      . have hne_fin : Ne (Fin.mk (u.val % 3) (Nat.mod_lt _ hpos))
            (Fin.mk (v.val % 3) (Nat.mod_lt _ hpos)) := fun h =>
          huv (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        have hfeq : (Fin.mk (u.val / 3) (by omega) : Fin 3) = Fin.mk (v.val / 3) (by omega) :=
          Fin.ext hq
        simp only [beq_iff_eq.mpr hq, ite_true, beq_false_of_ne hne_fin, beq_iff_eq.mpr hfeq]; rfl
      . have hfne : Ne (Fin.mk (u.val / 3) (by omega) : Fin 3) (Fin.mk (v.val / 3) (by omega)) :=
          fun h => hq (congrArg Fin.val h)
        simp only [beq_false_of_ne hq, Bool.false_eq_true, ite_false, beq_false_of_ne hfne]
    have hsd : HasStructDecomp (completeTripartite 3 3 3).compl 3 0 :=
      hasStructDecomp_iso (finGraphIsoSymm (completeTripartiteDiagComplIso 3)) hsd3
    exact theorem6_char2_struct_imp_minRankLe_two K hc _
      (Or.inl (hasStructDecomp_mono (by omega) (Nat.le_refl 0) hsd))

/-- Characteristic separation witness 2 (`(P_3 u 2 K_3)^c`): `mr(K, (P_3 u 2 K_3)^c) > 2` over
every characteristic-2 finite field, while `mr(K, (P_3 u 2 K_3)^c) <= 2` over every
odd-characteristic finite field. -/
theorem witness_p3_2k3_compl_separates_char :
    (forall {F : Type} (K : FinField F), isChar2 K.toFieldOps ->
      Not (MinRankLe K.toFieldOps forbChar2P3K3.compl 2)) /\
    (forall {F : Type} (K : FinField F), Not (isChar2 K.toFieldOps) ->
      MinRankLe K.toFieldOps forbChar2P3K3.compl 2) := by
  refine And.intro ?_ ?_
  . intro F K hc hmr
    exact ((theorem15_char2_iff K hc _).mp hmr).2.2.2.2.2.1 (hasInduced_refl _)
  . intro F K hc
    have hge3 := finField_elems_ge_three_of_not_char2 K hc
    have hsd : HasStructDecomp forbChar2P3K3.compl.compl 2 1 := by
      rw [finGraph_compl_compl]
      refine Exists.intro (fun v =>
        if hv : v.val < 3 then
          if v.val = 1 then DecompRole.bipR (Fin.mk 0 (by omega))
          else DecompRole.bipL (Fin.mk 0 (by omega))
        else
          DecompRole.clique (Fin.mk ((v.val - 3) / 3) (by omega))) ?_
      intro u v huv
      dsimp only [forbChar2P3K3, FinGraph.union, pathGraph, graphRep, completeGraph]
      by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
      . simp only [hu, hv, dite_true]
        by_cases hu1 : u.val = 1 <;> by_cases hv1 : v.val = 1
        . exfalso; exact huv (Fin.ext (by omega))
        . simp only [hu1, hv1, ite_true, ite_false, decompAdj, beq_self_eq_true]
          exact decide_eq_true (by omega)
        . simp only [hu1, hv1, ite_true, ite_false, decompAdj, beq_self_eq_true]
          exact decide_eq_true (by omega)
        . simp only [hu1, hv1, ite_false, decompAdj]
          exact decide_eq_false (by omega)
      . simp only [hu, hv, dite_true, dite_false]
        by_cases hu1 : u.val = 1 <;> simp [hu1, decompAdj]
      . simp only [hu, hv, dite_true, dite_false]
        by_cases hv1 : v.val = 1 <;> simp [hv1, decompAdj]
      . have hpos : (0 : Nat) < 3 := by omega
        simp only [hu, hv, hpos, dite_true, dite_false, decompAdj]
        by_cases hq : (u.val - 3) / 3 = (v.val - 3) / 3
        . have hne_fin : Ne (Fin.mk ((u.val - 3) % 3) (Nat.mod_lt _ hpos))
              (Fin.mk ((v.val - 3) % 3) (Nat.mod_lt _ hpos)) := fun h =>
            huv (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          have hfeq : (Fin.mk ((u.val - 3) / 3) (by omega) : Fin 2) =
              Fin.mk ((v.val - 3) / 3) (by omega) := Fin.ext hq
          simp only [beq_iff_eq.mpr hq, ite_true, beq_false_of_ne hne_fin, beq_iff_eq.mpr hfeq]; rfl
        . have hfne : Ne (Fin.mk ((u.val - 3) / 3) (by omega) : Fin 2)
              (Fin.mk ((v.val - 3) / 3) (by omega)) := fun h => hq (congrArg Fin.val h)
          simp only [beq_false_of_ne hq, Bool.false_eq_true, ite_false, beq_false_of_ne hfne]
    exact theorem4_odd_struct_imp_minRankLe_two K hc _
      (Or.inr (hasStructDecomp_mono (Nat.le_refl 2) (by omega) hsd))

/-- **General Finite-Field Separation Theorem:** For any two finite fields `K1` and `K2` with
`K1.elems.length < K2.elems.length`, there exists an explicit finite graph `G` with
`mr(K1, G) > 2` and `mr(K2, G) <= 2`. -/
theorem exists_graph_separating_fields {F1 F2 : Type}
    (K1 : FinField F1) (K2 : FinField F2)
    (hlt : K1.elems.length < K2.elems.length) :
    exists (n : Nat) (G : FinGraph n),
      Not (MinRankLe K1.toFieldOps G 2) /\ MinRankLe K2.toFieldOps G 2 := by
  cases decIsChar2 K1.toFieldOps with
  | isFalse hc1 =>
    let m1 := (K1.elems.length - 1) / 2
    have hodd1 := odd_elems_of_not_char2 K1 hc1
    have hge3 := finField_elems_ge_three_of_not_char2 K1 hc1
    refine Exists.intro ((m1 + 2) * 2 + 1) (Exists.intro (forbOddEdge m1).compl (And.intro ?_ ?_))
    . intro hmr
      exact ((theorem11_odd_iff K1 hc1 _).mp hmr).2.2.2.2.2.2.1 (hasInduced_refl _)
    . cases decIsChar2 K2.toFieldOps with
      | isFalse hc2 =>
        have hodd2 := odd_elems_of_not_char2 K2 hc2
        have hsd : HasStructDecomp (forbOddEdge m1).compl.compl 2 (m1 + 1) := by
          rw [finGraph_compl_compl]; exact hasStructDecomp_forbOddEdge_2_m1 m1
        exact theorem4_odd_struct_imp_minRankLe_two K2 hc2 _
          (Or.inr (hasStructDecomp_mono (Nat.le_refl 2) (by omega) hsd))
      | isTrue hc2 =>
        have hev2 := even_elems_of_char2 K2 hc2
        have hsd : HasStructDecomp (forbOddEdge m1).compl.compl (m1 + 3) 0 := by
          rw [finGraph_compl_compl]; exact hasStructDecomp_forbOddEdge_cliques m1
        exact theorem6_char2_struct_imp_minRankLe_two K2 hc2 _
          (Or.inl (hasStructDecomp_mono (by omega) (Nat.le_refl 0) hsd))
  | isTrue hc1 =>
    let h1 := K1.elems.length / 2
    have hev1 := even_elems_of_char2 K1 hc1
    have hge2 := finField_elems_ge_two K1
    refine Exists.intro (h1 * 3 + 2) (Exists.intro (forbChar2P3Iso h1).compl (And.intro ?_ ?_))
    . intro hmr
      exact ((theorem15_char2_iff K1 hc1 _).mp hmr).2.2.2.2.2.2.2.2.2 (hasInduced_refl _)
    . have hsd : HasStructDecomp (forbChar2P3Iso h1).compl.compl 0 (h1 + 1) := by
        rw [finGraph_compl_compl]; exact hasStructDecomp_forbChar2P3Iso_bips h1
      cases decIsChar2 K2.toFieldOps with
      | isTrue hc2 =>
        have hev2 := even_elems_of_char2 K2 hc2
        exact theorem6_char2_struct_imp_minRankLe_two K2 hc2 _
          (Or.inr (hasStructDecomp_mono (by omega) (by omega) hsd))
      | isFalse hc2 =>
        have hodd2 := odd_elems_of_not_char2 K2 hc2
        exact theorem4_odd_struct_imp_minRankLe_two K2 hc2 _
          (Or.inl (hasStructDecomp_mono (Nat.le_refl 0) (by omega) hsd))

private theorem graphRep3K2_deg_le_one (u v w : Fin (3 * 2))
    (huv : (graphRep 3 (completeGraph 2)).adj u v = true)
    (huw : (graphRep 3 (completeGraph 2)).adj u w = true) : v = w := by
  dsimp only [graphRep, completeGraph] at huv huw
  have hpos : (0 : Nat) < 2 := by omega
  simp only [hpos, dite_true] at huv huw
  by_cases hqv : u.val / 2 = v.val / 2
  . by_cases hqw : u.val / 2 = w.val / 2
    . simp only [beq_iff_eq.mpr hqv, ite_true] at huv
      simp only [beq_iff_eq.mpr hqw, ite_true] at huw
      have hne_v : Ne (u.val % 2) (v.val % 2) := fun hm => by
        have hfeq : (Fin.mk (u.val % 2) (Nat.mod_lt _ hpos) : Fin 2) =
            Fin.mk (v.val % 2) (Nat.mod_lt _ hpos) := Fin.ext hm
        rw [beq_iff_eq.mpr hfeq] at huv; exact Bool.noConfusion huv
      have hne_w : Ne (u.val % 2) (w.val % 2) := fun hm => by
        have hfeq : (Fin.mk (u.val % 2) (Nat.mod_lt _ hpos) : Fin 2) =
            Fin.mk (w.val % 2) (Nat.mod_lt _ hpos) := Fin.ext hm
        rw [beq_iff_eq.mpr hfeq] at huw; exact Bool.noConfusion huw
      exact Fin.ext (by omega)
    . simp only [beq_false_of_ne hqw, Bool.false_eq_true, ite_false] at huw
  . simp only [beq_false_of_ne hqv, Bool.false_eq_true, ite_false] at huv

private theorem isFree_3k2_of_deg_ge_two {m : Nat} (F : FinGraph m) (u v w : Fin m)
    (hvw : Ne v w) (huv : F.adj u v = true) (huw : F.adj u w = true) :
    IsFree F (graphRep 3 (completeGraph 2)) := by
  intro hind
  let (Exists.intro f (And.intro hinj hadj)) := hind
  have e1 : (graphRep 3 (completeGraph 2)).adj (f u) (f v) = true := (hadj u v).symm.trans huv
  have e2 : (graphRep 3 (completeGraph 2)).adj (f u) (f w) = true := (hadj u w).symm.trans huw
  exact hvw (hinj v w (graphRep3K2_deg_le_one (f u) (f v) (f w) e1 e2))

/-- **Connectedness Necessity Witness (`3 K_2`):** The disconnected graph `3 K_2` avoids all
5 connected-`GF(2)` forbidden induced subgraphs (`P_4, dart, ltimes, P_3 v P_3,
(P_3 u 2 K_1)^c`), yet `mr(GF(2), 3 K_2) > 2`, confirming that `IsConnected` is essential in
Theorems 19--21. -/
theorem connectedness_necessity_3k2 :
    Not (CGraph.IsConnected (graphRep 3 (completeGraph 2)).toCGraph) /\
    IsFree (pathGraph 4) (graphRep 3 (completeGraph 2)) /\
    IsFree dartGraph (graphRep 3 (completeGraph 2)) /\
    IsFree ltimesGraph (graphRep 3 (completeGraph 2)) /\
    IsFree ((pathGraph 3).join (pathGraph 3)) (graphRep 3 (completeGraph 2)) /\
    IsFree (((pathGraph 3).union (emptyGraph 2)).compl) (graphRep 3 (completeGraph 2)) /\
    Not (MinRankLe gf2.toFieldOps (graphRep 3 (completeGraph 2)) 2) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  . intro hconn
    let W : Fin (3 * 2) -> Bool := fun i => decide (i.val < 2)
    let (Exists.intro a (And.intro _ (Exists.intro b (And.intro _ (And.intro hWa (And.intro hWb hab)))))) :=
      ((CGraph.isConnected_iff_no_cut (graphRep 3 (completeGraph 2)).toCGraph).mp hconn).2 W
        (Exists.intro (Fin.mk 0 (by omega)) (And.intro (List.mem_finRange _) (by decide)))
        (Exists.intro (Fin.mk 2 (by omega)) (And.intro (List.mem_finRange _) (by decide)))
    have ha : a.val < 2 := of_decide_eq_true hWa
    have hb : Not (b.val < 2) := of_decide_eq_false hWb
    dsimp only [FinGraph.toCGraph, graphRep] at hab
    have hpos : (0 : Nat) < 2 := by omega
    have hq : Ne (a.val / 2) (b.val / 2) := by omega
    simp only [hpos, dite_true, beq_false_of_ne hq, Bool.false_eq_true, ite_false] at hab
  . exact isFree_3k2_of_deg_ge_two (pathGraph 4) (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega))
      (Fin.mk 2 (by omega)) (by decide) (by decide) (by decide)
  . exact isFree_3k2_of_deg_ge_two dartGraph (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))
      (Fin.mk 2 (by omega)) (by decide) (by decide) (by decide)
  . exact isFree_3k2_of_deg_ge_two ltimesGraph (Fin.mk 4 (by omega)) (Fin.mk 0 (by omega))
      (Fin.mk 1 (by omega)) (by decide) (by decide) (by decide)
  . exact isFree_3k2_of_deg_ge_two ((pathGraph 3).join (pathGraph 3)) (Fin.mk 0 (by omega))
      (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega)) (by decide) (by decide) (by decide)
  . exact isFree_3k2_of_deg_ge_two (((pathGraph 3).union (emptyGraph 2)).compl)
      (Fin.mk 3 (by omega)) (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))
      (by decide) (by decide) (by decide)
  . intro hmr
    exact ((theorem16_gf2_iff _).mp hmr).2.2.2.2.1 (hasInduced_refl _)

end PNP.BarrettVHL05
