/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.ZhiR24CFLOBDDCore
import PNP.ZhiR24CanonicityAndQuasiOBDD

/-!
# Zhi–Reps (`2025`) Polynomial Upper Bounds & Tight Cubic Separation Theorems

This module formalizes Sections 5 and 6 of Zhi & Reps (*Polynomial Bounds of CFLOBDDs against
BDDs*, *ACM TOPLAS* 47(1) 2025, `10.1145/3716313` / `arXiv:2406.01525v2`), together with a clean
bridge to `PNP.Bryant86OrderingSeparationTheorem`:

1. **Section 5 Polynomial Upper Bounds (`0`-BB, including level-`0` and entry/call edges):**
   - `lemma52_bddpatch_le`: for `(u, l) ∈ NS(B)` at depth `d = idxRank π B.nodes u`, the middle
     vertex count (`l ≥ 1`) is at most `D(d + 2^(l - 1))` and the exit vertex count is at most
     `D(d + 2^l)`.
   - `thm51_groupings_bound`: `numGroupings C ≤ (k + 1) * B.size ≤ (Nat.log2 B.size + 1) * B.size`.
   - `thm53_vertices_bound`: `numVertices C ≤ 3 * B.size ^ 2`.
   - `lemma54_bReturn_le` and `thm55_edges_bound`: `numEdges C ≤ 8 * B.size ^ 3` via injective
     depth triples `(d, d + 2^(l - 1), d + 2^l)` (repairing the paper's `D(i_0) × D(i_2) × D(i_2)`
     typographical slip to `D(i_0) × D(i_1) × D(i_2)`).
   - `cor54_robdd_polynomial_bounds`: lifting the bounds to arbitrary well-ordered / reduced OBDDs
     `G` via constructive `fillSkips`.

2. **Section 6 Tight Cubic Witness `f_k` (`k ≥ 7`), Exact Footnote 11 Quasi-OBDD, & Lower Bounds:**
   - Half-open intervals `[a_i - k, a_i)` and `[a_i, a_i + k)` centered at `2^(k-1)`,
     `5 * 2^(k-3)`, and `3 * 2^(k-2)` (`k ≥ 7` disjointness `2 * k ≤ 2^(k-3)`).
   - Constructive layered quasi-reduced OBDD `quasiFk k` matching exact Footnote 11 node count
     `(21 / 2) * 2^k - 6 * k - 8` in both `ℕ` (`21 * 2^(k-1) - 6*k - 8`) and `ℚ` (`1294` at `k = 7`,
     `2632` at `k = 8`).
   - `lemma62_phi_inj` (`Nat.clog 2 k ≤ l < k`) and `thm63_tight_cubic_bounds` proving simultaneous
     `Ω(|B| log |B|)` groupings, `Ω(|B|^2)` vertices, and `Ω(|B|^3)` edges, plus a bridge to
     `Bryant86OrderingSeparationTheorem`.
-/

namespace PNP
namespace ZhiR24SeparationTheorems

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.ZhiR24CFLOBDDCore
open PNP.ZhiR24CanonicityAndQuasiOBDD

/-! ## Section 1: Grouping, Vertex, and Edge Counters & Section 5 Polynomial Upper Bounds -/

/-- Total number of vertices inside a single proto-CFLOBDD grouping (entry + middle + exit). -/
def protoVertices : MockProto → Nat
  | .dc => 2
  | .fork => 3
  | .node numMiddle numExits _ _ _ => 1 + numMiddle + numExits

/-- Total number of edges owned by a single proto-CFLOBDD grouping (A-call, B-calls, A-returns,
and B-return edges, or internal transitions at level `0`). -/
def protoEdges : MockProto → Nat
  | .dc => 1
  | .fork => 2
  | .node numMiddle _ _ _ bConns =>
    1 + numMiddle + numMiddle + (bConns.map (fun c => c.2.length)).sum

/-- Total number of distinct proto-CFLOBDD groupings `|G(C)|` across levels `0 .. k`. -/
def numGroupings {k : Nat} (C : CFLOBDD k Bool) : Nat :=
  ∑ l ∈ Finset.range (k + 1), (collectSubProtos k C.proto l).length

/-- Total number of vertices `|V(C)|` across all distinct groupings at levels `0 .. k`. -/
def numVertices {k : Nat} (C : CFLOBDD k Bool) : Nat :=
  ∑ l ∈ Finset.range (k + 1), ((collectSubProtos k C.proto l).map protoVertices).sum

/-- Total number of edges `|E(C)|` across all distinct groupings at levels `0 .. k`. -/
def numEdges {k : Nat} (C : CFLOBDD k Bool) : Nat :=
  ∑ l ∈ Finset.range (k + 1), ((collectSubProtos k C.proto l).map protoEdges).sum

/-- Sum of `w` mapped over a duplicate-free list equals the finite sum over its `.toFinset`. -/
theorem list_sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (w : α → Nat) :
    ∀ (L : List α), L.Nodup → (L.map w).sum = ∑ x ∈ L.toFinset, w x
  | [], _ => rfl
  | x :: xs, hnd => by
    have hcons := List.nodup_cons.mp hnd
    have hnotin : x ∉ xs.toFinset := by simp [hcons.1]
    rw [List.map_cons, List.sum_cons, list_sum_map_eq_sum_toFinset w xs hcons.2,
      List.toFinset_cons, Finset.sum_insert hnotin]

/-- Summing `w` over `s.image f` is at most summing `w (f a)` over `a ∈ s`. -/
theorem finset_sum_image_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (w : β → Nat) :
    ∑ y ∈ s.image f, w y ≤ ∑ a ∈ s, w (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hmem]
      exact Nat.add_le_add_left ih _

/-- Partition a finite sum `∑ a ∈ s, g (f a)` into fibers indexed by `t`. -/
theorem finset_sum_fiberwise_nat {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (g : β → Nat) :
    ∑ a ∈ s, g (f a) = ∑ b ∈ t, (s.filter (fun a => decide (f a = b))).card * g b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ x ∈ s, f x ∈ t := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfa : f a ∈ t := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, ih hf_s]
    have hsplit : ∀ b ∈ t,
        ((insert a s).filter (fun x => decide (f x = b))).card * g b =
          (s.filter (fun x => decide (f x = b))).card * g b +
            (if b = f a then g (f a) else 0) := by
      intro b _
      rw [Finset.filter_insert]
      by_cases hbf : f a = b
      · have hnot : a ∉ s.filter (fun x => decide (f x = b)) := fun h => ha (Finset.mem_filter.mp h).1
        simp only [hbf, decide_true, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hnot, Nat.succ_mul, Nat.add_comm]
      · have hne : b ≠ f a := Ne.symm hbf
        simp [hbf, hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' t (f a)]
    simp [hfa, Nat.add_comm]

/-- Stepping `reachProtoAt` from `l + 1` down to `l` enters `aCallee` when landing on `.node`. -/
theorem reachProtoAt_pred_aCallee :
    ∀ (k : Nat) (p : MockProto) (l j : Nat) (x : Fin (2 ^ k) → Bool)
      (m e : Nat) (a : MockProto) (aRet : List Nat) (bConns : List (MockProto × List Nat)),
      reachProtoAt k p (l + 1) j x = some (.node m e a aRet bConns) →
      reachProtoAt k p l j x = some a
  | 0, p, l, j, x, m, e, a, aRet, bConns, hr => by
    have hle := reachProtoAt_le 0 p (l + 1) j x (.node m e a aRet bConns) hr
    omega
  | k + 1, p, l, j, x, m, e, a, aRet, bConns, hr => by
    by_cases hkl : l + 1 = k + 1
    · have hkl' : l = k := by omega
      subst hkl'
      rw [reachProtoAt.eq_def] at hr
      dsimp only at hr
      simp only [↓reduceIte] at hr
      split_ifs at hr with hj0
      · subst hj0
        simp only [Option.some.injEq] at hr
        subst hr
        rw [reachProtoAt.eq_def]
        dsimp only
        have hne : ¬ l + 1 = l := by omega
        simp only [hne, ↓reduceIte]
        have h0 : (0 : Nat) < 2 ^ l := Nat.two_pow_pos l
        simp only [h0, ↓reduceIte]
        rw [reachProtoAt.eq_def]
        simp
    · rw [reachProtoAt.eq_def] at hr
      dsimp only at hr
      have hne1 : ¬ k + 1 = l + 1 := Ne.symm hkl
      simp only [hne1, ↓reduceIte] at hr
      have hle := reachProtoAt_le (k + 1) p (l + 1) j x (.node m e a aRet bConns)
        (by rw [reachProtoAt.eq_def]; dsimp only; simp only [hne1, ↓reduceIte]; exact hr)
      have hne : ¬ k + 1 = l := by omega
      cases hp : p with
      | dc => rw [hp] at hr; cases hr
      | fork => rw [hp] at hr; cases hr
      | node m' e' a' aRet' bConns' =>
        rw [hp] at hr
        dsimp only at hr
        rw [reachProtoAt.eq_def]
        dsimp only
        simp only [hne, ↓reduceIte]
        split_ifs at hr with hhalf
        · simp only [hhalf, ↓reduceIte]
          exact reachProtoAt_pred_aCallee k a' l j (leftHalf x) m e a aRet bConns hr
        · simp only [hhalf, ↓reduceIte]
          cases hget : bConns'[evalProto k a' (leftHalf x)]? with
          | none => rw [hget] at hr; cases hr
          | some c =>
            rw [hget] at hr
            dsimp only at hr
            exact reachProtoAt_pred_aCallee k c.1 l (j - 2 ^ k) (rightHalf x) m e a aRet bConns hr

/-- Every leaf in `BDDpatchLeaves B l u` belongs to `nodesAtRank π B (idxRank π B.nodes u + 2 ^ l)`,
so `(BDDpatchLeaves B l u).card ≤ depthCount π B (idxRank π B.nodes u + 2 ^ l)`. -/
theorem bddpatchLeaves_card_le_depthCount {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} (hB : IsQuasiReduced π B) {u l : Nat}
    (hu : u < B.size) (hle : idxRank π B.nodes u + 2 ^ l ≤ 2 ^ k) :
    (BDDpatchLeaves B l u).card ≤ depthCount π B (idxRank π B.nodes u + 2 ^ l) := by
  obtain ⟨α, hα⟩ := quasi_exists_prefix_of_reachable hB hu
  have hsub : BDDpatchLeaves B l u ⊆
      (nodesAtRank π B (idxRank π B.nodes u + 2 ^ l)).image Fin.val := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨m, _, rfl⟩
    have hw_eq := walkSteps_walkQ hB α (2 ^ l) hle m
    rw [← hα] at hw_eq
    have hw_spec := walkQ_spec hB (idxRank π B.nodes u + 2 ^ l) hle
      (fun i => if h : i.val < idxRank π B.nodes u then α ⟨i.val, h⟩
        else m ⟨i.val - idxRank π B.nodes u, by have := i.isLt; omega⟩)
    rw [← hw_eq] at hw_spec
    exact Finset.mem_image.mpr ⟨⟨walkSteps B.nodes u (2 ^ l) m, hw_spec.1⟩,
      by simp [nodesAtRank, hw_spec.2.1], rfl⟩
  calc (BDDpatchLeaves B l u).card
      ≤ ((nodesAtRank π B (idxRank π B.nodes u + 2 ^ l)).image Fin.val).card :=
          Finset.card_le_card hsub
    _ ≤ (nodesAtRank π B (idxRank π B.nodes u + 2 ^ l)).card := Finset.card_image_le
    _ = depthCount π B (idxRank π B.nodes u + 2 ^ l) := rfl

/-- Lemma 5.2: for `(u, l) ∈ NS(B)` at depth `d = idxRank π B.nodes u`, `Φ(u, l)` has at most
`D(d + 2 ^ l)` exit vertices, and (when `1 ≤ l`) at most `D(d + 2 ^ (l - 1))` middle vertices. -/
theorem lemma52_bddpatch_le {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {u l : Nat} (hns : InNS π B u l) :
    (phi π B C u l).numExits ≤ depthCount π B (idxRank π B.nodes u + 2 ^ l) ∧
    (1 ≤ l → ∀ (m e : Nat) (a : MockProto) (aRet : List Nat)
        (bConns : List (MockProto × List Nat)),
      phi π B C u l = .node m e a aRet bConns →
      m ≤ depthCount π B (idxRank π B.nodes u + 2 ^ (l - 1))) := by
  obtain ⟨hsim, _⟩ := phi_spec hB hC hns
  rcases hsim with ⟨hlk, hu, hr_lt, hdvd, x, hu_eq, hreach⟩
  have hle_sum : idxRank π B.nodes u + 2 ^ l ≤ 2 ^ k := add_pow_le_of_dvd hlk hr_lt hdvd
  have hexits : (phi π B C u l).numExits ≤ depthCount π B (idxRank π B.nodes u + 2 ^ l) := by
    rw [← lemma47_vertex_eq hB hC heq ⟨hlk, hu, hr_lt, hdvd, x, hu_eq, hreach⟩]
    exact bddpatchLeaves_card_le_depthCount hB hu hle_sum
  refine ⟨hexits, fun hl m e a aRet bConns hnode => ?_⟩
  have hl1 : l = (l - 1) + 1 := by omega
  have hreach_pred : reachProtoAt k C.proto (l - 1) (idxRank π B.nodes u) x = some a := by
    rw [hnode] at hreach
    rw [hl1] at hreach
    exact reachProtoAt_pred_aCallee k C.proto (l - 1) (idxRank π B.nodes u) x m e a aRet bConns hreach
  have hdvd' : 2 ^ (l - 1) ∣ idxRank π B.nodes u :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le l 1)) hdvd
  have hsim_pred : SimRel π B C (l - 1) a u :=
    ⟨by omega, hu, hr_lt, hdvd', x, hu_eq, hreach_pred⟩
  have hval := valid_of_reachProtoAt hC.1 x (hl1 ▸ hnode ▸ hreach)
  have hm_eq : m = a.numExits := by
    have hv := hval.1
    rw [hl1] at hv
    exact hv.2.2.2.1
  have hle_pred : idxRank π B.nodes u + 2 ^ (l - 1) ≤ 2 ^ k :=
    add_pow_le_of_dvd (by omega) hr_lt hdvd'
  rw [hm_eq, ← lemma47_vertex_eq hB hC heq hsim_pred]
  exact bddpatchLeaves_card_le_depthCount hB hu hle_pred

/-- Any quasi-reduced OBDD on `2 ^ k` variables has size at least `2 ^ k + 1` (at least one
vertex at each depth `0 .. 2 ^ k`). -/
theorem quasi_size_ge_two_pow_add_one {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} (hB : IsQuasiReduced π B) :
    2 ^ k + 1 ≤ B.size := by
  rw [quasi_size_eq_sum_depthCount π B]
  calc 2 ^ k + 1
      = ∑ _i ∈ Finset.range (2 ^ k + 1), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (2 ^ k + 1), depthCount π B i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact quasi_depthCount_pos hB (Nat.lt_succ_iff.mp hi)

/-- For any quasi-reduced OBDD on `2 ^ k` variables, `k ≤ Nat.log2 B.size`. -/
theorem level_le_log2_quasi_size {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} (hB : IsQuasiReduced π B) :
    k ≤ Nat.log2 B.size := by
  have hpow : 2 ^ k ≤ B.size := Nat.le_of_succ_le (quasi_size_ge_two_pow_add_one hB)
  have h1 := Nat.one_le_two_pow (n := k)
  have hne : B.size ≠ 0 := by omega
  exact (Nat.le_log2 hne).mpr hpow

/-- Theorem 5.1: `|G(C)| ≤ (k + 1) * |B| ≤ (Nat.log2 |B| + 1) * |B|`. -/
theorem thm51_groupings_bound {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x) :
    numGroupings C ≤ (k + 1) * B.size ∧
    numGroupings C ≤ (Nat.log2 B.size + 1) * B.size := by
  have h1 : numGroupings C ≤ (k + 1) * B.size := by
    unfold numGroupings
    calc ∑ l ∈ Finset.range (k + 1), (collectSubProtos k C.proto l).length
        ≤ ∑ _l ∈ Finset.range (k + 1), B.size := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [Finset.mem_range] at hl
          have hloc := cor411_level_locality hB hC heq (Nat.lt_succ_iff.mp hl)
          exact Nat.le_trans hloc.1 hloc.2
      _ = (k + 1) * B.size := by simp [Finset.sum_const]
  have hlog : k ≤ Nat.log2 B.size := level_le_log2_quasi_size hB
  exact ⟨h1, Nat.le_trans h1 (Nat.mul_le_mul_right B.size (Nat.succ_le_succ hlog))⟩

/-- Every level-`0` sub-proto-CFLOBDD is either `.dc` or `.fork`. -/
theorem collectSubProtos_level0_mem_dc_or_fork {k : Nat} {C : CFLOBDD k Bool}
    (hC : IsCFLOBDD C) {g : MockProto} (hg : g ∈ collectSubProtos k C.proto 0) :
    g = .dc ∨ g = .fork := by
  obtain ⟨j, x, _, _, hreach⟩ := exists_reachProtoAt_of_mem_collectSubProtos hC.1 hg
  have hv := (valid_of_reachProtoAt hC.1 x hreach).1
  cases g with
  | dc => exact Or.inl rfl
  | fork => exact Or.inr rfl
  | node => exact False.elim hv

/-- Level-`0` vertices and edges are bounded by `5` and `3` respectively (and at most `3` and `2`
when `k = 0`). -/
theorem level0_vertices_edges_le {k : Nat} {C : CFLOBDD k Bool} (hC : IsCFLOBDD C) :
    ((collectSubProtos k C.proto 0).map protoVertices).sum ≤ 5 ∧
    ((collectSubProtos k C.proto 0).map protoEdges).sum ≤ 3 ∧
    (k = 0 → ((collectSubProtos k C.proto 0).map protoVertices).sum ≤ 3) := by
  have hnd := collectSubProtos_nodup k C.proto 0
  have hsub : (collectSubProtos k C.proto 0).toFinset ⊆ ({.dc, .fork} : Finset MockProto) := by
    intro g hg
    rw [List.mem_toFinset] at hg
    rcases collectSubProtos_level0_mem_dc_or_fork hC hg with rfl | rfl <;> simp
  have hv : ((collectSubProtos k C.proto 0).map protoVertices).sum ≤ 5 := by
    rw [list_sum_map_eq_sum_toFinset protoVertices _ hnd]
    calc ∑ g ∈ (collectSubProtos k C.proto 0).toFinset, protoVertices g
        ≤ ∑ g ∈ ({.dc, .fork} : Finset MockProto), protoVertices g :=
          Finset.sum_le_sum_of_subset hsub
      _ = 5 := by decide
  have he : ((collectSubProtos k C.proto 0).map protoEdges).sum ≤ 3 := by
    rw [list_sum_map_eq_sum_toFinset protoEdges _ hnd]
    calc ∑ g ∈ (collectSubProtos k C.proto 0).toFinset, protoEdges g
        ≤ ∑ g ∈ ({.dc, .fork} : Finset MockProto), protoEdges g :=
          Finset.sum_le_sum_of_subset hsub
      _ = 3 := by decide
  refine ⟨hv, he, fun hk0 => ?_⟩
  subst hk0
  have hv0 : IsProtoCFLOBDD 0 C.proto := hC.1
  have hlen : collectSubProtos 0 C.proto 0 = [C.proto] := by
    cases hpr : C.proto <;> simp [collectSubProtos]
  rw [hlen]
  cases hpr : C.proto with
  | dc => decide
  | fork => decide
  | node => rw [hpr] at hv0; exact False.elim hv0

/-- Fiberwise grouping of a sum over `nsLevel π B l` (`l ≤ k`) by rank quotient `q < 2 ^ (k - l)`. -/
theorem nsLevel_sum_eq_depthCount_sum {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {l : Nat} (hlk : l ≤ k) (f : Nat → Nat) :
    ∑ u ∈ nsLevel π B l, f (idxRank π B.nodes u.val) =
      ∑ q ∈ Finset.range (2 ^ (k - l)), depthCount π B (q * 2 ^ l) * f (q * 2 ^ l) := by
  let quo : Fin B.size → Nat := fun u => idxRank π B.nodes u.val / 2 ^ l
  have hmaps : ∀ u ∈ nsLevel π B l, quo u ∈ Finset.range (2 ^ (k - l)) := by
    intro u hu
    simp only [nsLevel, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
    rw [Finset.mem_range]
    have hpow : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hlk]
    have hlt : idxRank π B.nodes u.val < 2 ^ (k - l) * 2 ^ l := hpow ▸ hu.1
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ l) (2 ^ (k - l)) ▸ hlt)
  have hcongr : ∑ u ∈ nsLevel π B l, f (idxRank π B.nodes u.val) =
      ∑ u ∈ nsLevel π B l, (fun q => f (q * 2 ^ l)) (quo u) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [nsLevel, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
    dsimp only [quo]
    rw [Nat.div_mul_cancel hu.2]
  rw [hcongr, finset_sum_fiberwise_nat (nsLevel π B l) (Finset.range (2 ^ (k - l))) quo hmaps
    (fun q => f (q * 2 ^ l))]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  congr 1
  congr 1
  ext u
  simp only [nsLevel, nodesAtRank, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq, quo]
  constructor
  · rintro ⟨⟨hu_lt, hdvd⟩, hq_eq⟩
    rw [← hq_eq, Nat.div_mul_cancel hdvd]
  · intro hr_eq
    have hpow : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hlk]
    have hr_lt : q * 2 ^ l < 2 ^ k := by
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right hq (Nat.two_pow_pos l)
    have hdvd : 2 ^ l ∣ q * 2 ^ l := ⟨q, Nat.mul_comm _ _⟩
    have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
    exact ⟨⟨hr_eq ▸ hr_lt, hr_eq ▸ hdvd⟩, by rw [hr_eq, Nat.mul_div_cancel q hpos]⟩

/-- Injectivity of stride-`2 ^ l` half-step pairs `(l, q) ↦ (q * 2 ^ l, q * 2 ^ l + 2 ^ (l - 1))`
for `1 ≤ l`. -/
theorem stride_half_pair_inj {l₁ q₁ l₂ q₂ : Nat} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (heq : (q₁ * 2 ^ l₁, q₁ * 2 ^ l₁ + 2 ^ (l₁ - 1)) =
      (q₂ * 2 ^ l₂, q₂ * 2 ^ l₂ + 2 ^ (l₂ - 1))) :
    l₁ = l₂ ∧ q₁ = q₂ := by
  have h1 : q₁ * 2 ^ l₁ = q₂ * 2 ^ l₂ := (Prod.ext_iff.mp heq).1
  have h2 : q₁ * 2 ^ l₁ + 2 ^ (l₁ - 1) = q₂ * 2 ^ l₂ + 2 ^ (l₂ - 1) := (Prod.ext_iff.mp heq).2
  have hpow_eq : 2 ^ (l₁ - 1) = 2 ^ (l₂ - 1) := by omega
  have hl_pred : l₁ - 1 = l₂ - 1 := Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
  have hl_eq : l₁ = l₂ := by omega
  subst hl_eq
  have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos l₁) h1
  exact ⟨rfl, hq_eq⟩

/-- Injectivity of stride-`2 ^ l` full-step pairs `(l, q) ↦ (q * 2 ^ l, q * 2 ^ l + 2 ^ l)`. -/
theorem stride_full_pair_inj {l₁ q₁ l₂ q₂ : Nat}
    (heq : (q₁ * 2 ^ l₁, q₁ * 2 ^ l₁ + 2 ^ l₁) = (q₂ * 2 ^ l₂, q₂ * 2 ^ l₂ + 2 ^ l₂)) :
    l₁ = l₂ ∧ q₁ = q₂ := by
  have h1 : q₁ * 2 ^ l₁ = q₂ * 2 ^ l₂ := (Prod.ext_iff.mp heq).1
  have h2 : q₁ * 2 ^ l₁ + 2 ^ l₁ = q₂ * 2 ^ l₂ + 2 ^ l₂ := (Prod.ext_iff.mp heq).2
  have hpow_eq : 2 ^ l₁ = 2 ^ l₂ := by omega
  have hl_eq : l₁ = l₂ := Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
  subst hl_eq
  have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos l₁) h1
  exact ⟨rfl, hq_eq⟩

/-- Injectivity of stride-`2 ^ l` triples `(l, q) ↦ (q * 2 ^ l, q * 2 ^ l + 2 ^ (l - 1), q * 2 ^ l + 2 ^ l)`
(Theorem 5.5, repairing `D(i₀) × D(i₂) × D(i₂)` to `D(i₀) × D(i₁) × D(i₂)`). -/
theorem stride_triple_inj {l₁ q₁ l₂ q₂ : Nat}
    (heq : (q₁ * 2 ^ l₁, q₁ * 2 ^ l₁ + 2 ^ (l₁ - 1), q₁ * 2 ^ l₁ + 2 ^ l₁) =
      (q₂ * 2 ^ l₂, q₂ * 2 ^ l₂ + 2 ^ (l₂ - 1), q₂ * 2 ^ l₂ + 2 ^ l₂)) :
    l₁ = l₂ ∧ q₁ = q₂ := by
  have h1 : q₁ * 2 ^ l₁ = q₂ * 2 ^ l₂ := (Prod.ext_iff.mp heq).1
  have h2 : q₁ * 2 ^ l₁ + 2 ^ l₁ = q₂ * 2 ^ l₂ + 2 ^ l₂ :=
    (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
  have hpow_eq : 2 ^ l₁ = 2 ^ l₂ := by omega
  have hl_eq : l₁ = l₂ := Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
  subst hl_eq
  have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos l₁) h1
  exact ⟨rfl, hq_eq⟩

/-- Double sum over `l ∈ [1, k]` and `q < 2^(k - l)` rewritten as a single sum over `(l, q)` pairs. -/
theorem pairs_sum_eq (k : Nat) (w : Nat × Nat → Nat) :
    ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)), w (l, q) =
    ∑ p ∈ (Finset.Icc 1 k).biUnion
        (fun l => (Finset.range (2 ^ (k - l))).image (fun q => (l, q))), w p := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact (Prod.ext_iff.mp hab).2
  · intro l₁ _ l₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, _, hq₁⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, _, hq₂⟩
    exact hne (Prod.ext_iff.mp (hq₁.trans hq₂.symm)).1

/-- Shared double-summation bound `∑ D(q * 2^l) * D(g (l, q)) ≤ B.size ^ 2`. -/
theorem sum_stride_pairs_le_sq {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k))
    (g : Nat × Nat → Nat)
    (hg_lt : ∀ l q, 1 ≤ l → l ≤ k → q < 2 ^ (k - l) → g (l, q) < 2 ^ k + 1)
    (hinj_g : ∀ l₁ q₁ l₂ q₂, 1 ≤ l₁ → 1 ≤ l₂ → q₁ * 2 ^ l₁ = q₂ * 2 ^ l₂ →
      g (l₁, q₁) = g (l₂, q₂) → l₁ = l₂ ∧ q₁ = q₂) :
    ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
      depthCount π B (q * 2 ^ l) * depthCount π B (g (l, q)) ≤ B.size ^ 2 := by
  let pairs : Finset (Nat × Nat) :=
    (Finset.Icc 1 k).biUnion fun l => (Finset.range (2 ^ (k - l))).image (fun q => (l, q))
  let f : Nat × Nat → Nat × Nat := fun p => (p.2 * 2 ^ p.1, g p)
  have hsum_eq := pairs_sum_eq k (fun p => depthCount π B (p.2 * 2 ^ p.1) * depthCount π B (g p))
  have hinj : Set.InjOn f pairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨l₁, hl₁, q₁, _, rfl⟩
    rcases hp₂ with ⟨l₂, hl₂, q₂, _, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    obtain ⟨hl_eq, hq_eq⟩ := hinj_g l₁ q₁ l₂ q₂ hl₁.1 hl₂.1 h1 h2
    ext <;> assumption
  have hsub : pairs.image f ⊆ Finset.range (2 ^ k + 1) ×ˢ Finset.range (2 ^ k + 1) := by
    intro xy hxy
    rcases Finset.mem_image.mp hxy with ⟨p, hp, rfl⟩
    simp only [pairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨l, hl, q, hq, rfl⟩
    have hpow : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hl.2]
    have h1 : q * 2 ^ l + 2 ^ l ≤ 2 ^ k := by
      rw [hpow, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hq
    have hpow_pos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only [f]
    exact ⟨by omega, hg_lt l q hl.1 hl.2 hq⟩
  dsimp only at hsum_eq
  rw [hsum_eq]
  change ∑ p ∈ pairs, depthCount π B (f p).1 * depthCount π B (f p).2 ≤ B.size ^ 2
  rw [← Finset.sum_image (f := fun xy : Nat × Nat => depthCount π B xy.1 * depthCount π B xy.2) hinj]
  calc ∑ xy ∈ pairs.image f, depthCount π B xy.1 * depthCount π B xy.2
      ≤ ∑ xy ∈ Finset.range (2 ^ k + 1) ×ˢ Finset.range (2 ^ k + 1),
          depthCount π B xy.1 * depthCount π B xy.2 := Finset.sum_le_sum_of_subset hsub
    _ = (∑ i ∈ Finset.range (2 ^ k + 1), depthCount π B i) *
          (∑ j ∈ Finset.range (2 ^ k + 1), depthCount π B j) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = B.size ^ 2 := by rw [← quasi_size_eq_sum_depthCount π B, sq]

/-- Double-summation bound: summing `D(q * 2^l) * D(q * 2^l + 2^(l - 1))` over all `1 ≤ l ≤ k`
and `q < 2^(k - l)` is at most `B.size ^ 2`. -/
theorem sum_half_stride_pairs_le_sq {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) :
    ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
      depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) ≤ B.size ^ 2 :=
  sum_stride_pairs_le_sq π B (fun p => p.2 * 2 ^ p.1 + 2 ^ (p.1 - 1))
    (fun l q _ hl hq => by
      dsimp only
      have hpow : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by rw [← Nat.pow_add, Nat.sub_add_cancel hl]
      have h1 : q * 2 ^ l + 2 ^ l ≤ 2 ^ k := by
        rw [hpow, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le l 1)
      have := Nat.one_le_two_pow (n := l); omega)
    (fun _ _ _ _ hl₁ hl₂ h1 h2 => stride_half_pair_inj hl₁ hl₂ (Prod.ext h1 h2))

/-- Double-summation bound: summing `D(q * 2^l) * D(q * 2^l + 2^l)` over all `1 ≤ l ≤ k`
and `q < 2^(k - l)` is at most `B.size ^ 2`. -/
theorem sum_full_stride_pairs_le_sq {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) :
    ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
      depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) ≤ B.size ^ 2 :=
  sum_stride_pairs_le_sq π B (fun p => p.2 * 2 ^ p.1 + 2 ^ p.1)
    (fun l q _ hl hq => by
      dsimp only
      have hpow : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by rw [← Nat.pow_add, Nat.sub_add_cancel hl]
      have h1 : q * 2 ^ l + 2 ^ l ≤ 2 ^ k := by
        rw [hpow, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
      have := Nat.one_le_two_pow (n := l); omega)
    (fun _ _ _ _ _ _ h1 h2 => stride_full_pair_inj (Prod.ext h1 h2))

/-- Triple-summation bound: summing `D(q * 2^l) * D(q * 2^l + 2^(l - 1)) * D(q * 2^l + 2^l)`
over all `1 ≤ l ≤ k` and `q < 2^(k - l)` is at most `B.size ^ 3`. -/
theorem sum_stride_triples_le_cube {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) :
    ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
      depthCount π B (q * 2 ^ l) *
        (depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) * depthCount π B (q * 2 ^ l + 2 ^ l)) ≤
      B.size ^ 3 := by
  let pairs : Finset (Nat × Nat) :=
    (Finset.Icc 1 k).biUnion fun l => (Finset.range (2 ^ (k - l))).image (fun q => (l, q))
  let f : Nat × Nat → Nat × Nat × Nat :=
    fun p => (p.2 * 2 ^ p.1, p.2 * 2 ^ p.1 + 2 ^ (p.1 - 1), p.2 * 2 ^ p.1 + 2 ^ p.1)
  have hsum_eq := pairs_sum_eq k (fun p => depthCount π B (f p).1 *
    (depthCount π B (f p).2.1 * depthCount π B (f p).2.2))
  have hinj : Set.InjOn f pairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨l₁, _, q₁, _, rfl⟩
    rcases hp₂ with ⟨l₂, _, q₂, _, rfl⟩
    obtain ⟨hl_eq, hq_eq⟩ := stride_triple_inj heq
    ext <;> assumption
  have hsub : pairs.image f ⊆
      Finset.range (2 ^ k + 1) ×ˢ (Finset.range (2 ^ k + 1) ×ˢ Finset.range (2 ^ k + 1)) := by
    intro xyz hxyz
    rcases Finset.mem_image.mp hxyz with ⟨p, hp, rfl⟩
    simp only [pairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨l, hl, q, hq, rfl⟩
    have hpow : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hl.2]
    have h1 : q * 2 ^ l + 2 ^ l ≤ 2 ^ k := by
      rw [hpow, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
    have hpow_le : 2 ^ (l - 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (Nat.sub_le l 1)
    have hpow_pos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    dsimp only [f]
    exact ⟨by omega, by omega, by omega⟩
  rw [hsum_eq, ← Finset.sum_image
    (f := fun xyz : Nat × Nat × Nat =>
      depthCount π B xyz.1 * (depthCount π B xyz.2.1 * depthCount π B xyz.2.2)) hinj]
  calc ∑ xyz ∈ pairs.image f,
        depthCount π B xyz.1 * (depthCount π B xyz.2.1 * depthCount π B xyz.2.2)
      ≤ ∑ xyz ∈ Finset.range (2 ^ k + 1) ×ˢ
          (Finset.range (2 ^ k + 1) ×ˢ Finset.range (2 ^ k + 1)),
          depthCount π B xyz.1 * (depthCount π B xyz.2.1 * depthCount π B xyz.2.2) :=
        Finset.sum_le_sum_of_subset hsub
    _ = (∑ i ∈ Finset.range (2 ^ k + 1), depthCount π B i) ^ 3 := by
        rw [Finset.sum_product]
        calc ∑ i ∈ Finset.range (2 ^ k + 1),
              ∑ yz ∈ Finset.range (2 ^ k + 1) ×ˢ Finset.range (2 ^ k + 1),
                depthCount π B i * (depthCount π B yz.1 * depthCount π B yz.2)
            = ∑ i ∈ Finset.range (2 ^ k + 1),
                depthCount π B i *
                  ∑ yz ∈ Finset.range (2 ^ k + 1) ×ˢ Finset.range (2 ^ k + 1),
                    depthCount π B yz.1 * depthCount π B yz.2 := by
              refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
          _ = (∑ i ∈ Finset.range (2 ^ k + 1), depthCount π B i) *
                ((∑ j ∈ Finset.range (2 ^ k + 1), depthCount π B j) *
                  (∑ r ∈ Finset.range (2 ^ k + 1), depthCount π B r)) := by
              rw [← Finset.sum_mul]; congr 1; rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
          _ = (∑ i ∈ Finset.range (2 ^ k + 1), depthCount π B i) ^ 3 := by ring
    _ = B.size ^ 3 := by rw [← quasi_size_eq_sum_depthCount π B]

/-- Per-grouping vertex bound for `(u, l) ∈ NS(B)` with `1 ≤ l`. -/
theorem protoVertices_phi_le {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {u l : Nat} (hns : InNS π B u l) (hl : 1 ≤ l) :
    protoVertices (phi π B C u l) ≤
      1 + depthCount π B (idxRank π B.nodes u + 2 ^ (l - 1)) +
        depthCount π B (idxRank π B.nodes u + 2 ^ l) := by
  have hl_succ : l = (l - 1) + 1 := by omega
  obtain ⟨hsim, _⟩ := phi_spec hB hC hns
  rcases hsim with ⟨_, _, _, _, x, _, hreach⟩
  have hv := (valid_of_reachProtoAt hC.1 x hreach).1
  conv at hv => arg 1; rw [hl_succ]
  cases hphi : phi π B C u l with
  | dc => rw [hphi] at hv; exact False.elim hv
  | fork => rw [hphi] at hv; exact False.elim hv
  | node m e a aRet bConns =>
    have hm := (lemma52_bddpatch_le hB hC heq hns).2 hl m e a aRet bConns hphi
    have he := (lemma52_bddpatch_le hB hC heq hns).1
    rw [hphi] at he
    change e ≤ depthCount π B (idxRank π B.nodes u + 2 ^ l) at he
    simp only [protoVertices]
    omega

/-- Theorem 5.3: `|V(C)| ≤ 3 * |B| ^ 2` (counting all levels `0 .. k` and entry vertices). -/
theorem thm53_vertices_bound {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x) :
    numVertices C ≤ 3 * B.size ^ 2 := by
  have hsplit : numVertices C =
      ((collectSubProtos k C.proto 0).map protoVertices).sum +
        ∑ l ∈ Finset.Icc 1 k, ((collectSubProtos k C.proto l).map protoVertices).sum := by
    unfold numVertices
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0notin : 0 ∉ Finset.Icc 1 k := by simp
    rw [hrange, Finset.sum_insert h0notin]
  have hpos_levels :
      ∑ l ∈ Finset.Icc 1 k, ((collectSubProtos k C.proto l).map protoVertices).sum ≤
        k * B.size + 2 * B.size ^ 2 := by
    have h1 : ∀ l ∈ Finset.Icc 1 k,
        ((collectSubProtos k C.proto l).map protoVertices).sum ≤
          (nsLevel π B l).card +
            ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
            ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      have hnd := collectSubProtos_nodup k C.proto l
      rw [list_sum_map_eq_sum_toFinset protoVertices _ hnd]
      have hsub : (collectSubProtos k C.proto l).toFinset ⊆
          (nsLevel π B l).image (fun u : Fin B.size => phi π B C u.val l) := by
        intro g hg
        rw [List.mem_toFinset] at hg
        obtain ⟨u, ⟨hu, _, hr_lt, hdvd⟩, hphi⟩ := thm410_phi_onto hB hC heq hl.2 hg
        exact Finset.mem_image.mpr ⟨⟨u, hu⟩, by simp [nsLevel, hr_lt, hdvd], hphi⟩
      calc ∑ g ∈ (collectSubProtos k C.proto l).toFinset, protoVertices g
          ≤ ∑ g ∈ (nsLevel π B l).image (fun u : Fin B.size => phi π B C u.val l),
              protoVertices g := Finset.sum_le_sum_of_subset hsub
        _ ≤ ∑ u ∈ nsLevel π B l, protoVertices (phi π B C u.val l) :=
            finset_sum_image_le (nsLevel π B l) (fun u => phi π B C u.val l) protoVertices
        _ ≤ ∑ u ∈ nsLevel π B l,
              (1 + depthCount π B (idxRank π B.nodes u.val + 2 ^ (l - 1)) +
                depthCount π B (idxRank π B.nodes u.val + 2 ^ l)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [nsLevel, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
            exact protoVertices_phi_le hB hC heq ⟨u.isLt, hl.2, hu.1, hu.2⟩ hl.1
        _ = (nsLevel π B l).card +
              ∑ u ∈ nsLevel π B l, depthCount π B (idxRank π B.nodes u.val + 2 ^ (l - 1)) +
              ∑ u ∈ nsLevel π B l, depthCount π B (idxRank π B.nodes u.val + 2 ^ l) := by
            simp [Finset.sum_add_distrib, Finset.sum_const]
        _ = (nsLevel π B l).card +
              ∑ q ∈ Finset.range (2 ^ (k - l)),
                depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
              ∑ q ∈ Finset.range (2 ^ (k - l)),
                depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) := by
            rw [nsLevel_sum_eq_depthCount_sum hl.2 (fun d => depthCount π B (d + 2 ^ (l - 1))),
              nsLevel_sum_eq_depthCount_sum hl.2 (fun d => depthCount π B (d + 2 ^ l))]
    have hns_sum : ∑ l ∈ Finset.Icc 1 k, (nsLevel π B l).card ≤ k * B.size := by
      calc ∑ l ∈ Finset.Icc 1 k, (nsLevel π B l).card
          ≤ ∑ _l ∈ Finset.Icc 1 k, B.size := by
            refine Finset.sum_le_sum fun l hl => ?_
            rw [Finset.mem_Icc] at hl
            exact (cor411_level_locality hB hC heq hl.2).2
        _ = k * B.size := by simp [Finset.sum_const]
    calc ∑ l ∈ Finset.Icc 1 k, ((collectSubProtos k C.proto l).map protoVertices).sum
        ≤ ∑ l ∈ Finset.Icc 1 k, ((nsLevel π B l).card +
            ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
            ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l)) :=
          Finset.sum_le_sum h1
      _ = ∑ l ∈ Finset.Icc 1 k, (nsLevel π B l).card +
            ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
            ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ k * B.size + B.size ^ 2 + B.size ^ 2 := by
          exact Nat.add_le_add
            (Nat.add_le_add hns_sum (sum_half_stride_pairs_le_sq π B))
            (sum_full_stride_pairs_le_sq π B)
      _ = k * B.size + 2 * B.size ^ 2 := by ring
  have hB_ge := quasi_size_ge_two_pow_add_one hB
  have hlev0 := level0_vertices_edges_le hC
  rw [hsplit]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h0 := hlev0.2.2 rfl
    have hIcc : (Finset.Icc 1 0 : Finset Nat) = ∅ := by simp
    rw [hIcc, Finset.sum_empty]
    nlinarith
  · by_cases hk1 : k = 1
    · subst hk1
      have h3 : 3 ≤ B.size := by simpa using hB_ge
      nlinarith
    · have hk2 : 2 ≤ k := by omega
      have hpow_ge : k + 2 ≤ 2 ^ k + 1 := by
        clear hsplit hpos_levels hB_ge hlev0
        refine Nat.le_induction (by decide) (fun m hm ih => ?_) k hk2
        rw [Nat.pow_succ]
        omega
      have hkb : k + 2 ≤ B.size := Nat.le_trans hpow_ge hB_ge
      have hlin : k * B.size + 5 ≤ B.size ^ 2 := by nlinarith
      omega

/-- Lemma 5.4: a valid level-`(l + 1)` grouping with `M` middle vertices and `E` exit vertices
has at most `M * E` B-return edges (each B-return map is injective into `{0, ..., E - 1}`). -/
theorem lemma54_bReturn_le {l m e : Nat} {a : MockProto} {aRet : List Nat}
    {bConns : List (MockProto × List Nat)}
    (hp : IsProtoCFLOBDD (l + 1) (.node m e a aRet bConns)) :
    (bConns.map (fun c => c.2.length)).sum ≤ m * e := by
  have hlen : bConns.length = m := hp.2.2.2.2.2.1
  have hscan := scanBConns_spec bConns 0 e hp.2.2.2.2.2.2.1
  have hle_each : ∀ i (hi : i < bConns.length), bConns[i].2.length ≤ e := by
    intro i hi
    have hs := hscan.2.1 i hi
    have hsub : bConns[i].2.toFinset ⊆ Finset.range e := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_range]
      exact hs.2.2 x hx
    rw [← List.toFinset_card_of_nodup hs.2.1]
    calc bConns[i].2.toFinset.card
        ≤ (Finset.range e).card := Finset.card_le_card hsub
      _ = e := Finset.card_range e
  have hsum : ∀ (L : List (MockProto × List Nat)),
      (∀ c ∈ L, c.2.length ≤ e) → (L.map (fun c => c.2.length)).sum ≤ L.length * e := by
    intro L hL
    induction L with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hL c (by simp)
      have h2 := ih (fun x hx => hL x (by simp [hx]))
      nlinarith
  calc (bConns.map (fun c => c.2.length)).sum
      ≤ bConns.length * e := hsum bConns (fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact hle_each i hi)
    _ = m * e := by rw [hlen]

/-- Per-grouping edge bound for `(u, l) ∈ NS(B)` with `1 ≤ l`: at most `2 * protoVertices (Φ(u,l))`
call/A-return edges plus `D(d + 2^(l - 1)) * D(d + 2^l)` B-return edges. -/
theorem protoEdges_phi_le {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {u l : Nat} (hns : InNS π B u l) (hl : 1 ≤ l) :
    protoEdges (phi π B C u l) ≤
      2 * protoVertices (phi π B C u l) +
        depthCount π B (idxRank π B.nodes u + 2 ^ (l - 1)) *
          depthCount π B (idxRank π B.nodes u + 2 ^ l) := by
  have hl_succ : l = (l - 1) + 1 := by omega
  obtain ⟨hsim, _⟩ := phi_spec hB hC hns
  rcases hsim with ⟨_, _, _, _, x, _, hreach⟩
  have hv := (valid_of_reachProtoAt hC.1 x hreach).1
  conv at hv => arg 1; rw [hl_succ]
  cases hphi : phi π B C u l with
  | dc => rw [hphi] at hv; exact False.elim hv
  | fork => rw [hphi] at hv; exact False.elim hv
  | node m e a aRet bConns =>
    rw [hphi] at hv
    have hret := lemma54_bReturn_le hv
    have hm := (lemma52_bddpatch_le hB hC heq hns).2 hl m e a aRet bConns hphi
    have he := (lemma52_bddpatch_le hB hC heq hns).1
    rw [hphi] at he
    change e ≤ depthCount π B (idxRank π B.nodes u + 2 ^ l) at he
    have hme : m * e ≤ depthCount π B (idxRank π B.nodes u + 2 ^ (l - 1)) *
        depthCount π B (idxRank π B.nodes u + 2 ^ l) := Nat.mul_le_mul hm he
    simp only [protoEdges, protoVertices]
    omega

/-- Theorem 5.5: `|E(C)| ≤ 8 * |B| ^ 3` (counting all levels `0 .. k` plus call and A-return edges,
via injective depth triples `(i₀, i₁, i₂)`). -/
theorem thm55_edges_bound {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x) :
    numEdges C ≤ 8 * B.size ^ 3 := by
  have hsplit : numEdges C =
      ((collectSubProtos k C.proto 0).map protoEdges).sum +
        ∑ l ∈ Finset.Icc 1 k, ((collectSubProtos k C.proto l).map protoEdges).sum := by
    unfold numEdges
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0notin : 0 ∉ Finset.Icc 1 k := by simp
    rw [hrange, Finset.sum_insert h0notin]
  have hper_g : ∀ l ∈ Finset.Icc 1 k, ∀ g ∈ collectSubProtos k C.proto l,
      ∃ d : Nat, ∃ u : Nat, InNS π B u l ∧ d = idxRank π B.nodes u ∧ phi π B C u l = g := by
    intro l hl g hg
    rw [Finset.mem_Icc] at hl
    obtain ⟨u, hns, hphi⟩ := thm410_phi_onto hB hC heq hl.2 hg
    exact ⟨idxRank π B.nodes u, u, hns, rfl, hphi⟩
  have hsum_pos :
      ∑ l ∈ Finset.Icc 1 k, ((collectSubProtos k C.proto l).map protoEdges).sum ≤
        2 * (k * B.size + 2 * B.size ^ 2) + B.size ^ 3 := by
    have h1 : ∀ l ∈ Finset.Icc 1 k,
        ((collectSubProtos k C.proto l).map protoEdges).sum ≤
          2 * (nsLevel π B l).card +
            2 * ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
            2 * ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) +
            ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) *
                (depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) * depthCount π B (q * 2 ^ l + 2 ^ l)) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      have hnd := collectSubProtos_nodup k C.proto l
      rw [list_sum_map_eq_sum_toFinset protoEdges _ hnd]
      have hsub : (collectSubProtos k C.proto l).toFinset ⊆
          (nsLevel π B l).image (fun u : Fin B.size => phi π B C u.val l) := by
        intro g hg
        rw [List.mem_toFinset] at hg
        obtain ⟨u, ⟨hu, _, hr_lt, hdvd⟩, hphi⟩ := thm410_phi_onto hB hC heq hl.2 hg
        exact Finset.mem_image.mpr ⟨⟨u, hu⟩, by simp [nsLevel, hr_lt, hdvd], hphi⟩
      calc ∑ g ∈ (collectSubProtos k C.proto l).toFinset, protoEdges g
          ≤ ∑ g ∈ (nsLevel π B l).image (fun u : Fin B.size => phi π B C u.val l),
              protoEdges g := Finset.sum_le_sum_of_subset hsub
        _ ≤ ∑ u ∈ nsLevel π B l, protoEdges (phi π B C u.val l) :=
            finset_sum_image_le (nsLevel π B l) (fun u => phi π B C u.val l) protoEdges
        _ ≤ ∑ u ∈ nsLevel π B l,
              (2 * (1 + depthCount π B (idxRank π B.nodes u.val + 2 ^ (l - 1)) +
                  depthCount π B (idxRank π B.nodes u.val + 2 ^ l)) +
                depthCount π B (idxRank π B.nodes u.val + 2 ^ (l - 1)) *
                  depthCount π B (idxRank π B.nodes u.val + 2 ^ l)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [nsLevel, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
            have hns_u : InNS π B u.val l := ⟨u.isLt, hl.2, hu.1, hu.2⟩
            have hpe := protoEdges_phi_le hB hC heq hns_u hl.1
            have hpv := protoVertices_phi_le hB hC heq hns_u hl.1
            omega
        _ = 2 * (nsLevel π B l).card +
              2 * ∑ u ∈ nsLevel π B l, depthCount π B (idxRank π B.nodes u.val + 2 ^ (l - 1)) +
              2 * ∑ u ∈ nsLevel π B l, depthCount π B (idxRank π B.nodes u.val + 2 ^ l) +
              ∑ u ∈ nsLevel π B l,
                depthCount π B (idxRank π B.nodes u.val + 2 ^ (l - 1)) *
                  depthCount π B (idxRank π B.nodes u.val + 2 ^ l) := by
            simp only [Nat.mul_add, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ = 2 * (nsLevel π B l).card +
              2 * ∑ q ∈ Finset.range (2 ^ (k - l)),
                depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
              2 * ∑ q ∈ Finset.range (2 ^ (k - l)),
                depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) +
              ∑ q ∈ Finset.range (2 ^ (k - l)),
                depthCount π B (q * 2 ^ l) *
                  (depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) * depthCount π B (q * 2 ^ l + 2 ^ l)) := by
            rw [nsLevel_sum_eq_depthCount_sum hl.2 (fun d => depthCount π B (d + 2 ^ (l - 1))),
              nsLevel_sum_eq_depthCount_sum hl.2 (fun d => depthCount π B (d + 2 ^ l)),
              nsLevel_sum_eq_depthCount_sum hl.2
                (fun d => depthCount π B (d + 2 ^ (l - 1)) * depthCount π B (d + 2 ^ l))]
    have hns_sum : ∑ l ∈ Finset.Icc 1 k, (nsLevel π B l).card ≤ k * B.size := by
      calc ∑ l ∈ Finset.Icc 1 k, (nsLevel π B l).card
          ≤ ∑ _l ∈ Finset.Icc 1 k, B.size := by
            refine Finset.sum_le_sum fun l hl => ?_
            rw [Finset.mem_Icc] at hl
            exact (cor411_level_locality hB hC heq hl.2).2
        _ = k * B.size := by simp [Finset.sum_const]
    calc ∑ l ∈ Finset.Icc 1 k, ((collectSubProtos k C.proto l).map protoEdges).sum
        ≤ ∑ l ∈ Finset.Icc 1 k, (2 * (nsLevel π B l).card +
            2 * ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
            2 * ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) +
            ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) *
                (depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) * depthCount π B (q * 2 ^ l + 2 ^ l))) :=
          Finset.sum_le_sum h1
      _ = 2 * ∑ l ∈ Finset.Icc 1 k, (nsLevel π B l).card +
            2 * ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) +
            2 * ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) * depthCount π B (q * 2 ^ l + 2 ^ l) +
            ∑ l ∈ Finset.Icc 1 k, ∑ q ∈ Finset.range (2 ^ (k - l)),
              depthCount π B (q * 2 ^ l) *
                (depthCount π B (q * 2 ^ l + 2 ^ (l - 1)) * depthCount π B (q * 2 ^ l + 2 ^ l)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (k * B.size) + 2 * B.size ^ 2 + 2 * B.size ^ 2 + B.size ^ 3 := by
          exact Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_left 2 hns_sum)
                (Nat.mul_le_mul_left 2 (sum_half_stride_pairs_le_sq π B)))
              (Nat.mul_le_mul_left 2 (sum_full_stride_pairs_le_sq π B)))
            (sum_stride_triples_le_cube π B)
      _ = 2 * (k * B.size + 2 * B.size ^ 2) + B.size ^ 3 := by ring
  have hB_ge := quasi_size_ge_two_pow_add_one hB
  have hlev0 := level0_vertices_edges_le hC
  have hk_le : k ≤ B.size := by
    have hkl : k ≤ Nat.log2 B.size := level_le_log2_quasi_size hB
    exact Nat.le_trans hkl (Nat.log2_le_self B.size)
  have hB2 : 2 ≤ B.size := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  rw [hsplit]
  calc ((collectSubProtos k C.proto 0).map protoEdges).sum +
        ∑ l ∈ Finset.Icc 1 k, ((collectSubProtos k C.proto l).map protoEdges).sum
      ≤ 3 + (2 * (B.size * B.size + 2 * B.size ^ 2) + B.size ^ 3) := by
        have h1 : k * B.size ≤ B.size * B.size := Nat.mul_le_mul_right B.size hk_le
        omega
    _ ≤ 8 * B.size ^ 3 := by nlinarith

/-- Corollary 5.4 (ROBDD Polynomial Upper Bounds): for any well-ordered OBDD (in particular any
reduced ROBDD) `G` computing the same Boolean function as `C` under ordering `π`, constructive
`fillSkips` yields `|G(C)| ≤ (k + 1)(2^k + 1)|G|`, `|V(C)| ≤ 3 ((2^k + 1)|G|)^2`, and
`|E(C)| ≤ 8 ((2^k + 1)|G|)^3`. -/
theorem cor54_robdd_polynomial_bounds {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {G : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hG : WellOrdered π G) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD G x = evalWithOrder π C x) :
    numGroupings C ≤ (k + 1) * ((2 ^ k + 1) * G.size) ∧
    numVertices C ≤ 3 * ((2 ^ k + 1) * G.size) ^ 2 ∧
    numEdges C ≤ 8 * ((2 ^ k + 1) * G.size) ^ 3 := by
  have hfs := fillSkips_spec hG
  set B := fillSkips π G
  have heqB : ∀ x, evalOBDD B x = evalWithOrder π C x := fun x => by
    rw [hfs.2.2 x, heq x]
  have h51 := (thm51_groupings_bound hfs.1 hC heqB).1
  have h53 := thm53_vertices_bound hfs.1 hC heqB
  have h55 := thm55_edges_bound hfs.1 hC heqB
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_trans h51 (Nat.mul_le_mul_left (k + 1) hfs.2.1)
  · exact Nat.le_trans h53 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hfs.2.1 2))
  · exact Nat.le_trans h55 (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hfs.2.1 3))

/-! ## Section 2: Tight Cubic Lower Bound Family `f_k`, Exact Footnote 11 Quasi-OBDD, & Separation -/

/-- Center index `a_0(k) = (1/2) * 2^k = 2^(k - 1)` of Definition 6.1. -/
def a0 (k : Nat) : Nat := 2 ^ (k - 1)

/-- Center index `a_1(k) = (5/8) * 2^k = 5 * 2^(k - 3)` of Definition 6.1. -/
def a1 (k : Nat) : Nat := 5 * 2 ^ (k - 3)

/-- Center index `a_2(k) = (3/4) * 2^k = 3 * 2^(k - 2)` of Definition 6.1. -/
def a2 (k : Nat) : Nat := 3 * 2 ^ (k - 2)

/-- Essential `k ≥ 7` threshold: `2 * k ≤ 2 ^ (k - 3)` (fails for `k ≤ 6`). -/
theorem two_mul_le_two_pow_sub_three {k : Nat} (hk : 7 ≤ k) :
    2 * k ≤ 2 ^ (k - 3) := by
  refine Nat.le_induction (by decide) (fun m hm ih => ?_) k hk
  have hsub : m + 1 - 3 = (m - 3) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- Half-open interval separation and power identities for `f_k` (`k ≥ 7`). -/
theorem fk_intervals_ok {k : Nat} (hk : 7 ≤ k) :
    a0 k = 4 * 2 ^ (k - 3) ∧
    a2 k = 6 * 2 ^ (k - 3) ∧
    2 ^ k = 8 * 2 ^ (k - 3) ∧
    2 * k ≤ 2 ^ (k - 3) ∧
    k ≤ a0 k ∧
    a0 k + k ≤ a1 k - k ∧
    a1 k + k ≤ a2 k - k ∧
    a2 k + k ≤ 2 ^ k := by
  have h2k := two_mul_le_two_pow_sub_three hk
  have ha0 : a0 k = 4 * 2 ^ (k - 3) := by
    unfold a0
    have h : k - 1 = (k - 3) + 2 := by omega
    rw [h, Nat.pow_add]
    ring
  have ha2 : a2 k = 6 * 2 ^ (k - 3) := by
    unfold a2
    have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_add]
    ring
  have hpow : 2 ^ k = 8 * 2 ^ (k - 3) := by
    have h : k = (k - 3) + 3 := by omega
    calc
      2 ^ k = 2 ^ ((k - 3) + 3) := congrArg (2 ^ ·) h
      _ = 8 * 2 ^ (k - 3) := by rw [Nat.pow_add]; ring
  unfold a1
  refine ⟨ha0, ha2, hpow, h2k, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Strict gap inequalities for `f_k` (`k ≥ 7`): `2 * k < 2 ^ (k - 3)` and disjointness with margin. -/
theorem fk_strict_gaps {k : Nat} (hk : 7 ≤ k) :
    2 * k < 2 ^ (k - 3) ∧
    a0 k + k < a1 k - k ∧
    a1 k + k < a2 k - k ∧
    a2 k + k < 2 ^ k := by
  have hi := fk_intervals_ok hk
  have hlt : 2 * k < 2 ^ (k - 3) := by
    refine Nat.le_induction (by decide) (fun m hm ih => ?_) k hk
    have hsub : m + 1 - 3 = (m - 3) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    omega
  unfold a1
  refine ⟨hlt, ?_, ?_, ?_⟩ <;> omega

/-- Half-open block equality check: tests whether `X[a - k, a) = X[a, a + k)`. -/
def eqBlock (a k : Nat) (x : Fin (2 ^ k) → Bool) : Bool :=
  (List.range k).all fun i =>
    (if h : a - k + i < 2 ^ k then x ⟨a - k + i, h⟩ else false) ==
      (if h : a + i < 2 ^ k then x ⟨a + i, h⟩ else false)

/-- Definition 6.1 (repaired with half-open intervals `[a - k, a)` and `[a, a + k)`):
`f_k(x) = (Y_0 = Z_0) ∧ (Y_1 = Z_1) ∧ (Y_2 = Z_2)` for `k ≥ 7`. -/
def fk (k : Nat) (x : Fin (2 ^ k) → Bool) : Bool :=
  eqBlock (a0 k) k x && eqBlock (a1 k) k x && eqBlock (a2 k) k x

/-- Semantic equivalence for `eqBlock a k x = true` when `k ≤ a` and `a + k ≤ 2 ^ k`. -/
theorem eqBlock_eq_true_iff {a k : Nat} (hk1 : k ≤ a) (hk2 : a + k ≤ 2 ^ k)
    (x : Fin (2 ^ k) → Bool) :
    eqBlock a k x = true ↔
      ∀ (t : Nat) (ht : t < k),
        x ⟨a - k + t, by omega⟩ = x ⟨a + t, by omega⟩ := by
  unfold eqBlock
  rw [List.all_eq_true]
  simp only [List.mem_range, beq_iff_eq]
  constructor
  · intro h t ht
    have ht' := h t ht
    have h1 : a - k + t < 2 ^ k := by omega
    have h2 : a + t < 2 ^ k := by omega
    simpa only [h1, h2, ↓reduceDIte] using ht'
  · intro h t ht
    have h1 : a - k + t < 2 ^ k := by omega
    have h2 : a + t < 2 ^ k := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact h t ht

/-- Exact characterization of `fk k x = true` for `k ≥ 7`. -/
theorem fk_eq_true_iff {k : Nat} (hk : 7 ≤ k) (x : Fin (2 ^ k) → Bool) :
    fk k x = true ↔
      (∀ (t : Nat) (ht : t < k), x ⟨a0 k - k + t, by
        have := fk_intervals_ok hk; omega⟩ = x ⟨a0 k + t, by
        have := fk_intervals_ok hk; omega⟩) ∧
      (∀ (t : Nat) (ht : t < k), x ⟨a1 k - k + t, by
        have := fk_intervals_ok hk; omega⟩ = x ⟨a1 k + t, by
        have := fk_intervals_ok hk; omega⟩) ∧
      (∀ (t : Nat) (ht : t < k), x ⟨a2 k - k + t, by
        have := fk_intervals_ok hk; omega⟩ = x ⟨a2 k + t, by
        have := fk_intervals_ok hk; omega⟩) := by
  have hi := fk_intervals_ok hk
  unfold fk
  simp only [Bool.and_eq_true, and_assoc]
  rw [eqBlock_eq_true_iff (by omega) (by omega),
    eqBlock_eq_true_iff (by omega) (by omega),
    eqBlock_eq_true_iff (by omega) (by omega)]

/-- Depth classification for the layered quasi-reduced OBDD `quasiFk k`. -/
inductive PassZone
  | yBlock (a j : Nat)
  | zBlock (a j : Nat)
  | gap
  deriving DecidableEq

/-- Classifies depth `d` into the six active intervals or the four passive gap strips. -/
def classifyDepth (k d : Nat) : PassZone :=
  if d < a0 k - k then .gap
  else if d < a0 k then .yBlock (a0 k) (d - (a0 k - k))
  else if d < a0 k + k then .zBlock (a0 k) (d - a0 k)
  else if d < a1 k - k then .gap
  else if d < a1 k then .yBlock (a1 k) (d - (a1 k - k))
  else if d < a1 k + k then .zBlock (a1 k) (d - a1 k)
  else if d < a2 k - k then .gap
  else if d < a2 k then .yBlock (a2 k) (d - (a2 k - k))
  else if d < a2 k + k then .zBlock (a2 k) (d - a2 k)
  else .gap

/-- Number of pass nodes at depth `d` in `quasiFk k`. -/
def passWidth (k d : Nat) : Nat :=
  match classifyDepth k d with
  | .yBlock _ j => 2 ^ j
  | .zBlock _ j => 2 ^ (k - j)
  | .gap => 1

/-- Total number of nodes (including fail node / leaf `false`) at depth `d` in `quasiFk k`. -/
def layerWidth (k d : Nat) : Nat :=
  (if a0 k < d then 1 else 0) + passWidth k d

/-- Starting node index of depth layer `d` in `quasiFkRaw k`. -/
def layerOff (k d : Nat) : Nat :=
  ((List.range d).map (layerWidth k)).sum

/-- Index of the unique fail node at depth `d` (`a0 k < d ≤ 2 ^ k`; at `d = 2 ^ k`, `.sink false`). -/
def failIdx (k d : Nat) : Nat :=
  layerOff k d

/-- Index of pass state `s` (`s < passWidth k d`) at depth `d ≤ 2 ^ k` (at `d = 2 ^ k`, `.sink true`). -/
def passIdx (k d s : Nat) : Nat :=
  layerOff k d + (if a0 k < d then 1 else 0) + s

/-- `(lo, hi)` child indices for pass node `(d, s)` in `quasiFkRaw k`. -/
def passNodeChildren (k d s : Nat) : Nat × Nat :=
  match classifyDepth k d with
  | .yBlock _ j =>
    (passIdx k (d + 1) s, passIdx k (d + 1) (s + 2 ^ j))
  | .zBlock _ _ =>
    if s % 2 == 1 then
      (failIdx k (d + 1), passIdx k (d + 1) (s / 2))
    else
      (passIdx k (d + 1) (s / 2), failIdx k (d + 1))
  | .gap =>
    (passIdx k (d + 1) 0, passIdx k (d + 1) 0)

/-- Constructs the explicit list of `BDDNode (2 ^ k)` entries for depth layer `d`. -/
def layerNodes (k d : Nat) : List (BDDNode (2 ^ k)) :=
  if d = 2 ^ k then
    [.sink false, .sink true]
  else if hd : d < 2 ^ k then
    let pNodes : List (BDDNode (2 ^ k)) :=
      (List.range (passWidth k d)).map fun s =>
        let ch := passNodeChildren k d s
        .branch ⟨d, hd⟩ ch.1 ch.2
    if a0 k < d then
      .branch ⟨d, hd⟩ (failIdx k (d + 1)) (failIdx k (d + 1)) :: pNodes
    else
      pNodes
  else
    []

/-- Explicit layered quasi-reduced OBDD for `f_k` (`k ≥ 7`). -/
def quasiFkRaw (k : Nat) : OBDD (2 ^ k) :=
  ⟨((List.range (2 ^ k + 1)).map (layerNodes k)).flatten, 0⟩

/-- Exact quasi-reduced OBDD for `f_k`: `quasiFkRaw k` for `k ≥ 7`, else constant `false`. -/
def quasiFk (k : Nat) : OBDD (2 ^ k) :=
  if k < 7 then OBDD.const (2 ^ k) false else quasiFkRaw k

/-- `passWidth k (2 ^ k) = 1` whenever `7 ≤ k`. -/
theorem passWidth_top {k : Nat} (hk : 7 ≤ k) : passWidth k (2 ^ k) = 1 := by
  have hi := fk_intervals_ok hk
  have h1 : ¬ 2 ^ k < a0 k - k := by omega
  have h2 : ¬ 2 ^ k < a0 k := by omega
  have h3 : ¬ 2 ^ k < a0 k + k := by omega
  have h4 : ¬ 2 ^ k < a1 k - k := by omega
  have h5 : ¬ 2 ^ k < a1 k := by omega
  have h6 : ¬ 2 ^ k < a1 k + k := by omega
  have h7 : ¬ 2 ^ k < a2 k - k := by omega
  have h8 : ¬ 2 ^ k < a2 k := by omega
  have h9 : ¬ 2 ^ k < a2 k + k := by omega
  simp [passWidth, classifyDepth, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- `(layerNodes k d).length = layerWidth k d` for every depth `d ≤ 2 ^ k` (`7 ≤ k`). -/
theorem layerNodes_length {k : Nat} (hk : 7 ≤ k) {d : Nat} (hd : d ≤ 2 ^ k) :
    (layerNodes k d).length = layerWidth k d := by
  have hi := fk_intervals_ok hk
  unfold layerNodes layerWidth
  by_cases htop : d = 2 ^ k
  · subst htop
    have ha0 : a0 k < 2 ^ k := by omega
    simp only [↓reduceIte, ha0, passWidth_top hk]
    rfl
  · have hlt : d < 2 ^ k := by omega
    simp only [htop, ↓reduceIte, hlt, ↓reduceDIte]
    split_ifs <;> simp [Nat.add_comm]

/-- `layerOff k (d + 1) = layerOff k d + layerWidth k d`. -/
theorem layerOff_succ (k d : Nat) :
    layerOff k (d + 1) = layerOff k d + layerWidth k d := by
  simp [layerOff, List.range_succ]

/-- `layerOff` monotonicity: `d₁ ≤ d₂ → layerOff k d₁ ≤ layerOff k d₂`. -/
theorem layerOff_mono {k d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    layerOff k d₁ ≤ layerOff k d₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [layerOff_succ]; omega

/-- Length of the first `m` flattened layers equals `layerOff k m` (`m ≤ 2 ^ k + 1`). -/
theorem nodes_prefix_len {k : Nat} (hk : 7 ≤ k) :
    ∀ m ≤ 2 ^ k + 1, ((List.range m).map (layerNodes k)).flatten.length = layerOff k m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      List.map_singleton, List.flatten_cons, List.flatten_nil, List.append_nil,
      nodes_prefix_len hk m (by omega), layerOff_succ, layerNodes_length hk (by omega)]

/-- Exact `(quasiFkRaw k).size = layerOff k (2 ^ k + 1)`. -/
theorem quasiFkRaw_size {k : Nat} (hk : 7 ≤ k) :
    (quasiFkRaw k).size = layerOff k (2 ^ k + 1) :=
  nodes_prefix_len hk (2 ^ k + 1) (Nat.le_refl _)

/-- Lookup theorem inside the first `m` flattened layers. -/
theorem nodes_prefix_getElem? {k : Nat} (hk : 7 ≤ k) :
    ∀ m ≤ 2 ^ k + 1, ∀ {d off : Nat}, d < m → off < layerWidth k d →
      (((List.range m).map (layerNodes k)).flatten)[layerOff k d + off]? =
        (layerNodes k d)[off]?
  | 0, _, _, _, hd, _ => by omega
  | m + 1, hm, d, off, hd, hoff => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    by_cases hdm : d < m
    · have hlt : layerOff k d + off < ((List.range m).map (layerNodes k)).flatten.length := by
        rw [nodes_prefix_len hk m (by omega)]
        have h1 : layerOff k (d + 1) ≤ layerOff k m := layerOff_mono hdm
        rw [layerOff_succ] at h1
        omega
      rw [List.getElem?_append_left hlt]
      exact nodes_prefix_getElem? hk m (by omega) hdm hoff
    · have hdeq : d = m := by omega
      subst hdeq
      have hge : ((List.range d).map (layerNodes k)).flatten.length ≤ layerOff k d + off := by
        rw [nodes_prefix_len hk d (by omega)]
        omega
      rw [List.getElem?_append_right hge, nodes_prefix_len hk d (by omega)]
      simp

/-- Direct layer-offset lookup in `(quasiFkRaw k).nodes` for `d ≤ 2 ^ k` and `off < layerWidth k d`. -/
theorem quasiFkRaw_getElem? {k : Nat} (hk : 7 ≤ k) {d off : Nat}
    (hd : d ≤ 2 ^ k) (hoff : off < layerWidth k d) :
    (quasiFkRaw k).nodes[layerOff k d + off]? = (layerNodes k d)[off]? :=
  nodes_prefix_getElem? hk (2 ^ k + 1) (Nat.le_refl _) (by omega) hoff

/-- Exact bound and lookup for `failIdx k d` when `a0 k < d ≤ 2 ^ k`. -/
theorem quasiFkRaw_fail_spec {k : Nat} (hk : 7 ≤ k) {d : Nat}
    (hda : a0 k < d) (hd : d ≤ 2 ^ k) :
    failIdx k d < (quasiFkRaw k).size ∧
    (d = 2 ^ k → (quasiFkRaw k).nodes[failIdx k d]? = some (.sink false)) ∧
    (∀ hlt : d < 2 ^ k, (quasiFkRaw k).nodes[failIdx k d]? =
      some (.branch ⟨d, hlt⟩ (failIdx k (d + 1)) (failIdx k (d + 1)))) := by
  have hi := fk_intervals_ok hk
  have hw : 0 < layerWidth k d := by unfold layerWidth; simp [hda]
  have hlt_sz : failIdx k d < (quasiFkRaw k).size := by
    rw [quasiFkRaw_size hk]
    have h1 := layerOff_mono (k := k) (Nat.add_le_add_right hd 1)
    rw [layerOff_succ] at h1
    unfold failIdx
    omega
  have hget : (quasiFkRaw k).nodes[failIdx k d]? = (layerNodes k d)[0]? := by
    simpa [failIdx] using quasiFkRaw_getElem? hk hd hw
  refine ⟨hlt_sz, fun htop => ?_, fun hlt => ?_⟩
  · subst htop
    rw [hget]
    simp [layerNodes]
  · rw [hget]
    have hne : d ≠ 2 ^ k := by omega
    simp [layerNodes, hne, hlt, hda]

/-- Exact bound and lookup for `passIdx k d s` when `d ≤ 2 ^ k` and `s < passWidth k d`. -/
theorem quasiFkRaw_pass_spec {k : Nat} (hk : 7 ≤ k) {d s : Nat}
    (hd : d ≤ 2 ^ k) (hs : s < passWidth k d) :
    passIdx k d s < (quasiFkRaw k).size ∧
    (d = 2 ^ k → (quasiFkRaw k).nodes[passIdx k d s]? = some (.sink true)) ∧
    (∀ hlt : d < 2 ^ k, (quasiFkRaw k).nodes[passIdx k d s]? =
      some (.branch ⟨d, hlt⟩ (passNodeChildren k d s).1 (passNodeChildren k d s).2)) := by
  have hpos : (if a0 k < d then 1 else 0) + s < layerWidth k d := by
    unfold layerWidth; omega
  have hlt_sz : passIdx k d s < (quasiFkRaw k).size := by
    rw [quasiFkRaw_size hk]
    have h1 := layerOff_mono (k := k) (Nat.add_le_add_right hd 1)
    rw [layerOff_succ] at h1
    unfold passIdx
    omega
  have hget : (quasiFkRaw k).nodes[passIdx k d s]? =
      (layerNodes k d)[(if a0 k < d then 1 else 0) + s]? := by
    simpa [passIdx, Nat.add_assoc] using quasiFkRaw_getElem? hk hd hpos
  refine ⟨hlt_sz, fun htop => ?_, fun hlt => ?_⟩
  · subst htop
    have ha0 : a0 k < 2 ^ k := by have := fk_intervals_ok hk; omega
    have hs0 : s = 0 := by have := passWidth_top hk; omega
    subst hs0
    rw [hget]
    simp [layerNodes, ha0]
  · rw [hget]
    have hne : d ≠ 2 ^ k := by omega
    by_cases hda : a0 k < d
    · simp only [layerNodes, hne, ↓reduceIte, hlt, ↓reduceDIte, hda, Nat.add_comm 1 s,
        List.getElem?_cons_succ]
      simp [hs]
    · simp [layerNodes, hne, hlt, hda, hs]

/-- Every node index `u < layerOff k m` (`m ≤ 2 ^ k + 1`) decomposes as `layerOff k d + off`
with `d < m` and `off < layerWidth k d`. -/
theorem index_decomp_prefix (k : Nat) :
    ∀ m u, u < layerOff k m → ∃ d < m, ∃ off < layerWidth k d, u = layerOff k d + off
  | 0, u, hu => by simp [layerOff] at hu
  | m + 1, u, hu => by
    rw [layerOff_succ] at hu
    by_cases hum : u < layerOff k m
    · obtain ⟨d, hdm, off, hoff, rfl⟩ := index_decomp_prefix k m u hum
      exact ⟨d, Nat.lt_succ_of_lt hdm, off, hoff, rfl⟩
    · exact ⟨m, Nat.lt_succ_self m, u - layerOff k m, by omega, by omega⟩

/-- Every vertex index `u < (quasiFkRaw k).size` (`7 ≤ k`) is either `failIdx k d`
(`a0 k < d ≤ 2 ^ k`) or `passIdx k d s` (`d ≤ 2 ^ k`, `s < passWidth k d`). -/
theorem quasiFkRaw_index_decomp {k : Nat} (hk : 7 ≤ k) {u : Nat} (hu : u < (quasiFkRaw k).size) :
    (∃ d, a0 k < d ∧ d ≤ 2 ^ k ∧ u = failIdx k d) ∨
    (∃ d s, d ≤ 2 ^ k ∧ s < passWidth k d ∧ u = passIdx k d s) := by
  rw [quasiFkRaw_size hk] at hu
  obtain ⟨d, hd, off, hoff, rfl⟩ := index_decomp_prefix k (2 ^ k + 1) u hu
  have hd_le : d ≤ 2 ^ k := Nat.lt_succ_iff.mp hd
  by_cases hda : a0 k < d
  · by_cases hoff0 : off = 0
    · exact Or.inl ⟨d, hda, hd_le, by simp [failIdx, hoff0]⟩
    · refine Or.inr ⟨d, off - 1, hd_le, ?_, ?_⟩
      · unfold layerWidth at hoff; simp [hda] at hoff; omega
      · simp [passIdx, hda]; omega
  · refine Or.inr ⟨d, off, hd_le, ?_, ?_⟩
    · unfold layerWidth at hoff; simp [hda] at hoff; exact hoff
    · simp [passIdx, hda]

/-- `idxRank id (quasiFkRaw k).nodes (failIdx k d) = d` for `a0 k < d ≤ 2 ^ k`. -/
theorem quasiFkRaw_idxRank_fail {k : Nat} (hk : 7 ≤ k) {d : Nat}
    (hda : a0 k < d) (hd : d ≤ 2 ^ k) :
    idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes (failIdx k d) = d := by
  have hsp := quasiFkRaw_fail_spec hk hda hd
  by_cases htop : d = 2 ^ k
  · subst htop
    simp [idxRank, hsp.2.1 rfl, nodeRank]
  · have hlt : d < 2 ^ k := by omega
    simp [idxRank, hsp.2.2 hlt, nodeRank]

/-- `idxRank id (quasiFkRaw k).nodes (passIdx k d s) = d` for `d ≤ 2 ^ k`, `s < passWidth k d`. -/
theorem quasiFkRaw_idxRank_pass {k : Nat} (hk : 7 ≤ k) {d s : Nat}
    (hd : d ≤ 2 ^ k) (hs : s < passWidth k d) :
    idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes (passIdx k d s) = d := by
  have hsp := quasiFkRaw_pass_spec hk hd hs
  by_cases htop : d = 2 ^ k
  · subst htop
    simp [idxRank, hsp.2.1 rfl, nodeRank]
  · have hlt : d < 2 ^ k := by omega
    simp [idxRank, hsp.2.2 hlt, nodeRank]

/-- `classifyDepth` on the leading gap `[0, a0 k - k)`. -/
theorem classifyDepth_pre0 {k d : Nat} (h : d < a0 k - k) :
    classifyDepth k d = .gap := by simp [classifyDepth, h]

/-- `classifyDepth` on `Y_0 = [a0 k - k, a0 k)`. -/
theorem classifyDepth_y0 {k d : Nat} (h1 : a0 k - k ≤ d) (h2 : d < a0 k) :
    classifyDepth k d = .yBlock (a0 k) (d - (a0 k - k)) := by
  unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on `Z_0 = [a0 k, a0 k + k)`. -/
theorem classifyDepth_z0 {k d : Nat} (hk : 7 ≤ k) (h1 : a0 k ≤ d) (h2 : d < a0 k + k) :
    classifyDepth k d = .zBlock (a0 k) (d - a0 k) := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on the gap `[a0 k + k, a1 k - k)`. -/
theorem classifyDepth_gap01 {k d : Nat} (hk : 7 ≤ k) (h1 : a0 k + k ≤ d) (h2 : d < a1 k - k) :
    classifyDepth k d = .gap := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on `Y_1 = [a1 k - k, a1 k)`. -/
theorem classifyDepth_y1 {k d : Nat} (hk : 7 ≤ k) (h1 : a1 k - k ≤ d) (h2 : d < a1 k) :
    classifyDepth k d = .yBlock (a1 k) (d - (a1 k - k)) := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on `Z_1 = [a1 k, a1 k + k)`. -/
theorem classifyDepth_z1 {k d : Nat} (hk : 7 ≤ k) (h1 : a1 k ≤ d) (h2 : d < a1 k + k) :
    classifyDepth k d = .zBlock (a1 k) (d - a1 k) := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on the gap `[a1 k + k, a2 k - k)`. -/
theorem classifyDepth_gap12 {k d : Nat} (hk : 7 ≤ k) (h1 : a1 k + k ≤ d) (h2 : d < a2 k - k) :
    classifyDepth k d = .gap := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on `Y_2 = [a2 k - k, a2 k)`. -/
theorem classifyDepth_y2 {k d : Nat} (hk : 7 ≤ k) (h1 : a2 k - k ≤ d) (h2 : d < a2 k) :
    classifyDepth k d = .yBlock (a2 k) (d - (a2 k - k)) := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on `Z_2 = [a2 k, a2 k + k)`. -/
theorem classifyDepth_z2 {k d : Nat} (hk : 7 ≤ k) (h1 : a2 k ≤ d) (h2 : d < a2 k + k) :
    classifyDepth k d = .zBlock (a2 k) (d - a2 k) := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- `classifyDepth` on the trailing gap `[a2 k + k, 2 ^ k]`. -/
theorem classifyDepth_post2 {k d : Nat} (hk : 7 ≤ k) (h1 : a2 k + k ≤ d) :
    classifyDepth k d = .gap := by
  have hi := fk_intervals_ok hk; unfold classifyDepth; split_ifs <;> first | rfl | omega

/-- Exact interval characterization when `classifyDepth k d = .yBlock a j`. -/
theorem classifyDepth_eq_yBlock_spec {k d a j : Nat}
    (hc : classifyDepth k d = .yBlock a j) :
    (a = a0 k ∧ a0 k - k ≤ d ∧ d < a0 k ∧ j = d - (a0 k - k)) ∨
    (a = a1 k ∧ a1 k - k ≤ d ∧ d < a1 k ∧ j = d - (a1 k - k)) ∨
    (a = a2 k ∧ a2 k - k ≤ d ∧ d < a2 k ∧ j = d - (a2 k - k)) := by
  unfold classifyDepth at hc
  split_ifs at hc <;> simp only [PassZone.yBlock.injEq] at hc <;> rcases hc with ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, by omega, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, rfl⟩)

/-- Exact interval characterization when `classifyDepth k d = .zBlock a j`. -/
theorem classifyDepth_eq_zBlock_spec {k d a j : Nat}
    (hc : classifyDepth k d = .zBlock a j) :
    (a = a0 k ∧ a0 k ≤ d ∧ d < a0 k + k ∧ j = d - a0 k) ∨
    (a = a1 k ∧ a1 k ≤ d ∧ d < a1 k + k ∧ j = d - a1 k) ∨
    (a = a2 k ∧ a2 k ≤ d ∧ d < a2 k + k ∧ j = d - a2 k) := by
  unfold classifyDepth at hc
  split_ifs at hc <;> simp only [PassZone.zBlock.injEq] at hc <;> rcases hc with ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, by omega, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, rfl⟩)

/-- Exact interval characterization when `classifyDepth k d = .gap`. -/
theorem classifyDepth_eq_gap_spec {k d : Nat}
    (hc : classifyDepth k d = .gap) :
    d < a0 k - k ∨
    (a0 k + k ≤ d ∧ d < a1 k - k) ∨
    (a1 k + k ≤ d ∧ d < a2 k - k) ∨
    a2 k + k ≤ d := by
  unfold classifyDepth at hc
  split_ifs at hc
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Zone-transition specification relating `classifyDepth k d` (`d < 2 ^ k`) to `d + 1`. -/
theorem classifyDepth_succ_spec {k : Nat} (hk : 7 ≤ k) {d : Nat} (_hd : d < 2 ^ k) :
    match classifyDepth k d with
    | .yBlock _ j => j < k ∧ passWidth k d = 2 ^ j ∧ passWidth k (d + 1) = 2 ^ (j + 1)
    | .zBlock _ j =>
      j < k ∧ a0 k ≤ d ∧ passWidth k d = 2 ^ (k - j) ∧ passWidth k (d + 1) = 2 ^ (k - (j + 1))
    | .gap => passWidth k d = 1 ∧ passWidth k (d + 1) = 1 := by
  have hi := fk_intervals_ok hk
  have hsg := fk_strict_gaps hk
  cases hc : classifyDepth k d with
  | yBlock a j =>
    dsimp only
    rcases classifyDepth_eq_yBlock_spec hc with
        ⟨rfl, h1, h2, rfl⟩ | ⟨rfl, h1, h2, rfl⟩ | ⟨rfl, h1, h2, rfl⟩
    · refine ⟨by omega, by simp [passWidth, hc], ?_⟩; unfold passWidth
      by_cases hn : d + 1 < a0 k
      · rw [classifyDepth_y0 (by omega) hn]; dsimp only; congr 1; omega
      · rw [classifyDepth_z0 hk (by omega) (by omega)]; dsimp only; congr 1; omega
    · refine ⟨by omega, by simp [passWidth, hc], ?_⟩; unfold passWidth
      by_cases hn : d + 1 < a1 k
      · rw [classifyDepth_y1 hk (by omega) hn]; dsimp only; congr 1; omega
      · rw [classifyDepth_z1 hk (by omega) (by omega)]; dsimp only; congr 1; omega
    · refine ⟨by omega, by simp [passWidth, hc], ?_⟩; unfold passWidth
      by_cases hn : d + 1 < a2 k
      · rw [classifyDepth_y2 hk (by omega) hn]; dsimp only; congr 1; omega
      · rw [classifyDepth_z2 hk (by omega) (by omega)]; dsimp only; congr 1; omega
  | zBlock a j =>
    dsimp only
    rcases classifyDepth_eq_zBlock_spec hc with
        ⟨rfl, h1, h2, rfl⟩ | ⟨rfl, h1, h2, rfl⟩ | ⟨rfl, h1, h2, rfl⟩
    · refine ⟨by omega, by omega, by simp [passWidth, hc], ?_⟩; unfold passWidth
      by_cases hn : d + 1 < a0 k + k
      · rw [classifyDepth_z0 hk (by omega) hn]; dsimp only; congr 1; omega
      · rw [classifyDepth_gap01 hk (by omega) (by omega)]; dsimp only
        rw [show k - (d - a0 k + 1) = 0 by omega, Nat.pow_zero]
    · refine ⟨by omega, by omega, by simp [passWidth, hc], ?_⟩; unfold passWidth
      by_cases hn : d + 1 < a1 k + k
      · rw [classifyDepth_z1 hk (by omega) hn]; dsimp only; congr 1; omega
      · rw [classifyDepth_gap12 hk (by omega) (by omega)]; dsimp only
        rw [show k - (d - a1 k + 1) = 0 by omega, Nat.pow_zero]
    · refine ⟨by omega, by omega, by simp [passWidth, hc], ?_⟩; unfold passWidth
      by_cases hn : d + 1 < a2 k + k
      · rw [classifyDepth_z2 hk (by omega) hn]; dsimp only; congr 1; omega
      · rw [classifyDepth_post2 hk (by omega)]; dsimp only
        rw [show k - (d - a2 k + 1) = 0 by omega, Nat.pow_zero]
  | gap =>
    dsimp only
    refine ⟨by simp [passWidth, hc], ?_⟩; unfold passWidth
    rcases classifyDepth_eq_gap_spec hc with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · by_cases hn : d + 1 < a0 k - k
      · rw [classifyDepth_pre0 hn]
      · rw [classifyDepth_y0 (by omega) (by omega)]; dsimp only
        rw [show d + 1 - (a0 k - k) = 0 by omega, Nat.pow_zero]
    · by_cases hn : d + 1 < a1 k - k
      · rw [classifyDepth_gap01 hk (by omega) hn]
      · rw [classifyDepth_y1 hk (by omega) (by omega)]; dsimp only
        rw [show d + 1 - (a1 k - k) = 0 by omega, Nat.pow_zero]
    · by_cases hn : d + 1 < a2 k - k
      · rw [classifyDepth_gap12 hk (by omega) hn]
      · rw [classifyDepth_y2 hk (by omega) (by omega)]; dsimp only
        rw [show d + 1 - (a2 k - k) = 0 by omega, Nat.pow_zero]
    · rw [classifyDepth_post2 hk (by omega)]

/-- Validity helper: every child of `passNodeChildren k d s` (`d < 2 ^ k`, `s < passWidth k d`)
is either a valid `passIdx` or valid `failIdx` at layer `d + 1`. -/
theorem passNodeChildren_valid {k : Nat} (hk : 7 ≤ k) {d s : Nat}
    (hd : d < 2 ^ k) (hs : s < passWidth k d) :
    let ch := passNodeChildren k d s
    (ch.1 < (quasiFkRaw k).size ∧
      idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes ch.1 = d + 1) ∧
    (ch.2 < (quasiFkRaw k).size ∧
      idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes ch.2 = d + 1) := by
  have hz := classifyDepth_succ_spec hk hd
  unfold passNodeChildren
  cases hc : classifyDepth k d with
  | yBlock a j =>
    rw [hc] at hz
    rcases hz with ⟨_, hw0, hw1⟩
    rw [hw0] at hs
    have hs1 : s < passWidth k (d + 1) := by
      rw [hw1, Nat.pow_succ]; exact Nat.lt_of_lt_of_le hs (by omega)
    have hs2 : s + 2 ^ j < passWidth k (d + 1) := by
      rw [hw1, Nat.pow_succ]; omega
    exact ⟨⟨(quasiFkRaw_pass_spec hk hd hs1).1, quasiFkRaw_idxRank_pass hk hd hs1⟩,
      ⟨(quasiFkRaw_pass_spec hk hd hs2).1, quasiFkRaw_idxRank_pass hk hd hs2⟩⟩
  | zBlock a j =>
    rw [hc] at hz
    rcases hz with ⟨hj, hda, hw0, hw1⟩
    rw [hw0] at hs
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    have hdiv : s / 2 < passWidth k (d + 1) := by
      rw [hw1]; rw [hsub, Nat.pow_succ] at hs; omega
    have hda1 : a0 k < d + 1 := by omega
    have hpf := quasiFkRaw_pass_spec hk hd hdiv
    have hff := quasiFkRaw_fail_spec hk hda1 hd
    split_ifs
    · exact ⟨⟨hff.1, quasiFkRaw_idxRank_fail hk hda1 hd⟩,
        ⟨hpf.1, quasiFkRaw_idxRank_pass hk hd hdiv⟩⟩
    · exact ⟨⟨hpf.1, quasiFkRaw_idxRank_pass hk hd hdiv⟩,
        ⟨hff.1, quasiFkRaw_idxRank_fail hk hda1 hd⟩⟩
  | gap =>
    rw [hc] at hz
    have hs0 : 0 < passWidth k (d + 1) := by rw [hz.2]; exact Nat.zero_lt_one
    have hpf := quasiFkRaw_pass_spec hk hd hs0
    exact ⟨⟨hpf.1, quasiFkRaw_idxRank_pass hk hd hs0⟩,
      ⟨hpf.1, quasiFkRaw_idxRank_pass hk hd hs0⟩⟩

/-- `quasiFkRaw k` (`7 ≤ k`) is `WellOrdered`, `NoDuplicate`, `StepByOne`, and has `rootRankZero`. -/
theorem quasiFkRaw_structural {k : Nat} (hk : 7 ≤ k) :
    WellOrdered (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k) ∧
    NoDuplicate (quasiFkRaw k).nodes ∧
    StepByOne (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes ∧
    idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes (quasiFkRaw k).root = 0 := by
  have hi := fk_intervals_ok hk
  have hroot_w : 0 < passWidth k 0 := by
    have hz := classifyDepth_succ_spec hk (Nat.two_pow_pos k)
    cases hc : classifyDepth k 0 <;> rw [hc] at hz <;> simp [passWidth, hc]
  have hroot_sp := quasiFkRaw_pass_spec hk (Nat.zero_le _) hroot_w
  have hroot_lt : (quasiFkRaw k).root < (quasiFkRaw k).size := by
    have h0 : ¬ a0 k < 0 := by omega
    simpa [quasiFkRaw, passIdx, layerOff, h0] using hroot_sp.1
  have hroot_rank : idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes (quasiFkRaw k).root = 0 := by
    have h0 : ¬ a0 k < 0 := by omega
    simpa [quasiFkRaw, passIdx, layerOff, h0] using quasiFkRaw_idxRank_pass hk (Nat.zero_le _) hroot_w
  have hbranch_succ : ∀ u, u < (quasiFkRaw k).size → ∀ v lo hi',
      (quasiFkRaw k).nodes[u]? = some (.branch v lo hi') →
      lo < (quasiFkRaw k).size ∧ hi' < (quasiFkRaw k).size ∧
      idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes lo =
        idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes u + 1 ∧
      idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes hi' =
        idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes u + 1 := by
    intro u hu v lo hi' heq
    rcases quasiFkRaw_index_decomp hk hu with ⟨d, hda, hd, rfl⟩ | ⟨d, s, hd, hs, rfl⟩
    · by_cases htop : d = 2 ^ k
      · subst htop; rw [(quasiFkRaw_fail_spec hk hda hd).2.1 rfl] at heq; cases heq
      · have hlt : d < 2 ^ k := by omega
        have hsp := (quasiFkRaw_fail_spec hk hda hd).2.2 hlt
        rw [hsp] at heq
        simp only [Option.some.injEq, BDDNode.branch.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hff := quasiFkRaw_fail_spec hk (by omega) (by omega : d + 1 ≤ 2 ^ k)
        have hrr := quasiFkRaw_idxRank_fail hk (by omega) (by omega : d + 1 ≤ 2 ^ k)
        have hru : idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes (failIdx k d) = d :=
          quasiFkRaw_idxRank_fail hk hda hd
        exact ⟨hff.1, hff.1, by rw [hrr, hru], by rw [hrr, hru]⟩
    · by_cases htop : d = 2 ^ k
      · subst htop; rw [(quasiFkRaw_pass_spec hk hd hs).2.1 rfl] at heq; cases heq
      · have hlt : d < 2 ^ k := by omega
        have hsp := (quasiFkRaw_pass_spec hk hd hs).2.2 hlt
        rw [hsp] at heq
        simp only [Option.some.injEq, BDDNode.branch.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hch := passNodeChildren_valid hk hlt hs
        have hru : idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes (passIdx k d s) = d :=
          quasiFkRaw_idxRank_pass hk hd hs
        exact ⟨hch.1.1, hch.2.1, by rw [hch.1.2, hru], by rw [hch.2.2, hru]⟩
  have hwo_nodes : WellOrderedNodes (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes := by
    intro u hu v lo hi' heq
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hu] at heq
    have h := hbranch_succ u hu v lo hi' heq
    have hur : idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes u = v.val := by
      simp [idxRank, heq, nodeRank]
    exact ⟨h.1, h.2.1, by simp [h.2.2.1, hur], by simp [h.2.2.2, hur]⟩
  have hstep : StepByOne (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes := by
    intro u hu v lo hi' heq
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hu] at heq
    have h := hbranch_succ u hu v lo hi' heq
    have hur : idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes u = v.val := by
      simp [idxRank, heq, nodeRank]
    exact ⟨by simpa [hur] using h.2.2.1, by simpa [hur] using h.2.2.2⟩
  have hnodup : NoDuplicate (quasiFkRaw k).nodes := by
    intro u w hu hw heq
    have hu_eq : (quasiFkRaw k).nodes[u]? = (quasiFkRaw k).nodes[w]? := by
      rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hw, heq]
    have hfail_ne_pass : ∀ d s, a0 k < d → failIdx k d ≠ passIdx k d s := by
      intro d s hda h; unfold failIdx passIdx at h; simp [hda] at h; omega
    have hfail_pass_contra : ∀ {d₁ d₂ s₂ : Nat}, a0 k < d₁ → d₁ ≤ 2 ^ k → d₂ ≤ 2 ^ k →
        s₂ < passWidth k d₂ →
        (quasiFkRaw k).nodes[failIdx k d₁]? = (quasiFkRaw k).nodes[passIdx k d₂ s₂]? → False := by
      intro d₁ d₂ s₂ hda₁ hd₁ hd₂ hs₂ hfp
      by_cases ht₁ : d₁ = 2 ^ k <;> by_cases ht₂ : d₂ = 2 ^ k
      · subst ht₁; subst ht₂
        rw [(quasiFkRaw_fail_spec hk hda₁ hd₁).2.1 rfl,
          (quasiFkRaw_pass_spec hk hd₂ hs₂).2.1 rfl] at hfp; cases hfp
      · subst ht₁
        rw [(quasiFkRaw_fail_spec hk hda₁ hd₁).2.1 rfl,
          (quasiFkRaw_pass_spec hk hd₂ hs₂).2.2 (by omega)] at hfp; cases hfp
      · subst ht₂
        rw [(quasiFkRaw_fail_spec hk hda₁ hd₁).2.2 (by omega),
          (quasiFkRaw_pass_spec hk hd₂ hs₂).2.1 rfl] at hfp; cases hfp
      · rw [(quasiFkRaw_fail_spec hk hda₁ hd₁).2.2 (by omega),
          (quasiFkRaw_pass_spec hk hd₂ hs₂).2.2 (by omega)] at hfp
        simp only [Option.some.injEq, BDDNode.branch.injEq, Fin.ext_iff] at hfp
        rcases hfp with ⟨rfl, hlo, hhi⟩
        unfold passNodeChildren at hlo hhi
        cases hc : classifyDepth k d₁ with
        | yBlock a j => rw [hc] at hlo; exact hfail_ne_pass (d₁ + 1) s₂ (by omega) hlo
        | zBlock a j =>
          rw [hc] at hlo hhi; dsimp only at hlo hhi; split_ifs at hlo hhi
          · exact hfail_ne_pass (d₁ + 1) (s₂ / 2) (by omega) hhi
          · exact hfail_ne_pass (d₁ + 1) (s₂ / 2) (by omega) hlo
        | gap => rw [hc] at hlo; exact hfail_ne_pass (d₁ + 1) 0 (by omega) hlo
    rcases quasiFkRaw_index_decomp hk hu with ⟨d₁, hda₁, hd₁, rfl⟩ | ⟨d₁, s₁, hd₁, hs₁, rfl⟩ <;>
      rcases quasiFkRaw_index_decomp hk hw with ⟨d₂, hda₂, hd₂, rfl⟩ | ⟨d₂, s₂, hd₂, hs₂, rfl⟩
    · by_cases ht₁ : d₁ = 2 ^ k <;> by_cases ht₂ : d₂ = 2 ^ k
      · subst ht₁; subst ht₂; rfl
      · subst ht₁; rw [(quasiFkRaw_fail_spec hk hda₁ hd₁).2.1 rfl,
          (quasiFkRaw_fail_spec hk hda₂ hd₂).2.2 (by omega)] at hu_eq; cases hu_eq
      · subst ht₂; rw [(quasiFkRaw_fail_spec hk hda₁ hd₁).2.2 (by omega),
          (quasiFkRaw_fail_spec hk hda₂ hd₂).2.1 rfl] at hu_eq; cases hu_eq
      · rw [(quasiFkRaw_fail_spec hk hda₁ hd₁).2.2 (by omega),
          (quasiFkRaw_fail_spec hk hda₂ hd₂).2.2 (by omega)] at hu_eq
        simp only [Option.some.injEq, BDDNode.branch.injEq, Fin.ext_iff] at hu_eq
        have hd_eq : d₁ = d₂ := hu_eq.1; subst hd_eq; rfl
    · exact False.elim (hfail_pass_contra hda₁ hd₁ hd₂ hs₂ hu_eq)
    · exact False.elim (hfail_pass_contra hda₂ hd₂ hd₁ hs₁ hu_eq.symm)
    · by_cases ht₁ : d₁ = 2 ^ k <;> by_cases ht₂ : d₂ = 2 ^ k
      · subst ht₁; subst ht₂
        have hw1 := passWidth_top hk; rw [hw1] at hs₁ hs₂; obtain rfl : s₁ = s₂ := by omega
        rfl
      · subst ht₁; rw [(quasiFkRaw_pass_spec hk hd₁ hs₁).2.1 rfl,
          (quasiFkRaw_pass_spec hk hd₂ hs₂).2.2 (by omega)] at hu_eq; cases hu_eq
      · subst ht₂; rw [(quasiFkRaw_pass_spec hk hd₁ hs₁).2.2 (by omega),
          (quasiFkRaw_pass_spec hk hd₂ hs₂).2.1 rfl] at hu_eq; cases hu_eq
      · have hlt₁ : d₁ < 2 ^ k := by omega
        rw [(quasiFkRaw_pass_spec hk hd₁ hs₁).2.2 hlt₁,
          (quasiFkRaw_pass_spec hk hd₂ hs₂).2.2 (by omega)] at hu_eq
        simp only [Option.some.injEq, BDDNode.branch.injEq, Fin.ext_iff] at hu_eq
        rcases hu_eq with ⟨rfl, hlo, hhi⟩
        have hz := classifyDepth_succ_spec hk hlt₁; unfold passNodeChildren at hlo hhi
        cases hc : classifyDepth k d₁ with
        | yBlock a j =>
          rw [hc] at hlo; dsimp only at hlo
          obtain rfl : s₁ = s₂ := by unfold passIdx at hlo; omega
          rfl
        | zBlock a j =>
          rw [hc] at hz hlo hhi; have hda1 : a0 k < d₁ + 1 := by omega
          dsimp only at hlo hhi
          by_cases hm₁ : s₁ % 2 = 1 <;> by_cases hm₂ : s₂ % 2 = 1 <;> simp [hm₁, hm₂] at hlo hhi
          · have : s₁ / 2 = s₂ / 2 := by unfold passIdx at hhi; omega
            obtain rfl : s₁ = s₂ := by omega
            rfl
          · exact False.elim (hfail_ne_pass (d₁ + 1) (s₁ / 2) hda1 hhi.symm)
          · exact False.elim (hfail_ne_pass (d₁ + 1) (s₂ / 2) hda1 hhi)
          · have : s₁ / 2 = s₂ / 2 := by unfold passIdx at hlo; omega
            obtain rfl : s₁ = s₂ := by omega
            rfl
        | gap =>
          rw [hc] at hz; rw [hz.1] at hs₁ hs₂; obtain rfl : s₁ = s₂ := by omega
          rfl
  exact ⟨⟨hroot_lt, hwo_nodes⟩, hnodup, hstep, hroot_rank⟩

/-- LSB-first `Nat` value encoded by `len` bits starting at `s` of `α : Fin r → Bool`. -/
def bitSum {r : Nat} (α : Fin r → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | s, len + 1 =>
    (if h : s < r then if α ⟨s, h⟩ then 1 else 0 else 0) + 2 * bitSum α (s + 1) len

/-- `bitSum α s len < 2 ^ len`. -/
theorem bitSum_lt {r : Nat} (α : Fin r → Bool) :
    ∀ s len, bitSum α s len < 2 ^ len
  | _, 0 => by simp [bitSum]
  | s, len + 1 => by
    unfold bitSum
    have ih := bitSum_lt α (s + 1) len
    rw [Nat.pow_succ]
    split_ifs <;> omega

/-- Parity of `bitSum α s (len + 1)` recovers bit `s`. -/
theorem bitSum_mod_two {r : Nat} (α : Fin r → Bool) (s len : Nat) (hs : s < r) :
    (bitSum α s (len + 1) % 2 == 1) = α ⟨s, hs⟩ := by
  unfold bitSum
  simp only [hs, ↓reduceDIte]
  cases α ⟨s, hs⟩ <;> simp

/-- Dividing `bitSum α s (len + 1)` by `2` shifts to `bitSum α (s + 1) len`. -/
theorem bitSum_div_two {r : Nat} (α : Fin r → Bool) (s len : Nat) :
    bitSum α s (len + 1) / 2 = bitSum α (s + 1) len := by
  conv_lhs => unfold bitSum
  split_ifs <;> omega

/-- Congruence of `bitSum` when two prefix assignments agree on indices `< s + len`. -/
theorem bitSum_congr {r₁ r₂ : Nat} (α₁ : Fin r₁ → Bool) (α₂ : Fin r₂ → Bool) :
    ∀ s len,
      (∀ i, s ≤ i → i < s + len →
        ∀ (h1 : i < r₁) (h2 : i < r₂), α₁ ⟨i, h1⟩ = α₂ ⟨i, h2⟩) →
      (∀ i, s ≤ i → i < s + len → (i < r₁ ↔ i < r₂)) →
      bitSum α₁ s len = bitSum α₂ s len
  | _, 0, _, _ => rfl
  | s, len + 1, hag, hdom => by
    unfold bitSum
    have h1 := hdom s (Nat.le_refl _) (by omega)
    have ih := bitSum_congr α₁ α₂ (s + 1) len
      (fun i hi1 hi2 => hag i (by omega) (by omega))
      (fun i hi1 hi2 => hdom i (by omega) (by omega))
    rw [ih]
    by_cases hs1 : s < r₁
    · have hs2 : s < r₂ := h1.mp hs1
      have heq := hag s (Nat.le_refl _) (by omega) hs1 hs2
      simp [hs1, hs2, heq]
    · have hs2 : ¬ s < r₂ := fun h => hs1 (h1.mpr h)
      simp [hs1, hs2]

/-- Appending bit `bit` at `s + len` increments `bitSum` by `if bit then 2 ^ len else 0`. -/
theorem bitSum_append_bit {r : Nat} (α : Fin r → Bool) (α' : Fin (r + 1) → Bool)
    (hpre : ∀ i : Fin r, α' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = α i) :
    ∀ s len, s + len = r →
      bitSum α' s (len + 1) = bitSum α s len + (if α' ⟨r, Nat.lt_succ_self r⟩ then 2 ^ len else 0)
  | s, 0, hsr => by
    subst hsr
    simp [bitSum]
  | s, len + 1, hsr => by
    have hs1 : s < r + 1 := by omega
    have hs2 : s < r := by omega
    have heq := hpre ⟨s, hs2⟩
    have ih := bitSum_append_bit α α' hpre (s + 1) len (by omega)
    unfold bitSum
    simp only [hs1, hs2, ↓reduceDIte, heq]
    rw [ih, Nat.pow_succ]
    cases α ⟨s, hs2⟩ <;> cases α' ⟨r, Nat.lt_succ_self r⟩ <;> simp <;> ring

/-- Checks whether equality block `[a - k, a) = [a, a + k)` already failed within prefix `r`. -/
def blockFailed (a k r : Nat) (α : Fin r → Bool) : Bool :=
  (List.range k).any fun t =>
    if h1 : a - k + t < r then
      if h2 : a + t < r then α ⟨a - k + t, h1⟩ != α ⟨a + t, h2⟩ else false
    else false

/-- Semantic fail state at prefix length `r`: true iff any block comparison mismatched before `r`. -/
def specFail (k r : Nat) (α : Fin r → Bool) : Bool :=
  blockFailed (a0 k) k r α || blockFailed (a1 k) k r α || blockFailed (a2 k) k r α

/-- Semantic pass state at prefix length `r` matching `passIdx` offsets. -/
def specState (k r : Nat) (α : Fin r → Bool) : Nat :=
  match classifyDepth k r with
  | .yBlock a j => bitSum α (a - k) j
  | .zBlock a j => bitSum α (a - k + j) (k - j)
  | .gap => 0

/-- At `r = 2 ^ k`, `specFail k (2 ^ k) x = !fk k x`. -/
theorem specFail_top_eq_not_fk {k : Nat} (hk : 7 ≤ k) (x : Fin (2 ^ k) → Bool) :
    specFail k (2 ^ k) x = !fk k x := by
  have hi := fk_intervals_ok hk
  have hblk : ∀ a, k ≤ a → a + k ≤ 2 ^ k →
      blockFailed a k (2 ^ k) x = !eqBlock a k x := by
    intro a ha1 ha2
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eqBlock_eq_true_iff ha1 ha2]
    simp only [blockFailed, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨t, ht, hne⟩ hforall
      have h1 : a - k + t < 2 ^ k := by omega
      have h2 : a + t < 2 ^ k := by omega
      simp only [h1, h2, ↓reduceDIte, bne_iff_ne] at hne
      exact hne (hforall t ht)
    · intro hnot
      by_contra hnone
      apply hnot
      intro t ht
      by_contra hne
      apply hnone
      have h1 : a - k + t < 2 ^ k := by omega
      have h2 : a + t < 2 ^ k := by omega
      exact ⟨t, ht, by simp [h1, h2, hne]⟩
  unfold specFail fk
  rw [hblk (a0 k) (by omega) (by omega), hblk (a1 k) (by omega) (by omega),
    hblk (a2 k) (by omega) (by omega)]
  cases eqBlock (a0 k) k x <;> cases eqBlock (a1 k) k x <;> cases eqBlock (a2 k) k x <;> rfl

/-- Updating `blockFailed` from prefix `r` to `r + 1`. -/
theorem blockFailed_succ {a k r : Nat} (ha1 : k ≤ a) (_ha2 : a + k ≤ 2 ^ k) (_hr : r < 2 ^ k)
    (α : Fin (r + 1) → Bool) :
    let α' : Fin r → Bool := fun i => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    blockFailed a k (r + 1) α =
      (blockFailed a k r α' ||
        if h : a ≤ r ∧ r < a + k then
          α ⟨a - k + (r - a), by omega⟩ != α ⟨r, Nat.lt_succ_self r⟩
        else false) := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [blockFailed, Bool.or_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨t, ht, hne⟩
    by_cases htr : a + t < r
    · refine Or.inl ⟨t, ht, ?_⟩
      have h1 : a - k + t < r := by omega
      have h1' : a - k + t < r + 1 := by omega
      have h2' : a + t < r + 1 := by omega
      simp only [h1', h2', ↓reduceDIte] at hne
      simp [h1, htr, hne]
    · have htr1 : a + t < r + 1 := by
        by_contra hnot
        simp [hnot] at hne
      have hteq : r = a + t := by omega
      have hrng : a ≤ r ∧ r < a + k := ⟨by omega, by omega⟩
      refine Or.inr ?_
      simp only [hrng.1, hrng.2, and_self, ↓reduceDIte]
      have h1' : a - k + t < r + 1 := by omega
      simp only [h1', htr1, ↓reduceDIte] at hne
      rw [← hne]
      exact congr_arg₂ (· != ·)
        (congrArg α (Fin.ext (by simp; omega)))
        (congrArg α (Fin.ext (by simp; omega)))
  · rintro (⟨t, ht, hne⟩ | hnew)
    · have h1 : a - k + t < r := by
        by_contra hnot; simp [hnot] at hne
      have h2 : a + t < r := by
        by_contra hnot; simp [h1, hnot] at hne
      simp only [h1, h2, ↓reduceDIte] at hne
      refine ⟨t, ht, ?_⟩
      have h1' : a - k + t < r + 1 := by omega
      have h2' : a + t < r + 1 := by omega
      simp [h1', h2', hne]
    · split_ifs at hnew with hrng
      refine ⟨r - a, by omega, ?_⟩
      have h1' : a - k + (r - a) < r + 1 := by omega
      have h2' : a + (r - a) < r + 1 := by omega
      have hcur : α ⟨a + (r - a), h2'⟩ = α ⟨r, Nat.lt_succ_self r⟩ :=
        congrArg α (Fin.ext (by simp; omega))
      simp only [h1', h2', ↓reduceDIte]
      rw [hcur]
      exact hnew

/-- If `r ≤ a0 k`, then `specFail k r α = false` (`7 ≤ k`). -/
theorem specFail_eq_false_of_le_a0 {k : Nat} (hk : 7 ≤ k) {r : Nat} (hr : r ≤ a0 k)
    (α : Fin r → Bool) : specFail k r α = false := by
  have hi := fk_intervals_ok hk
  have hblk : ∀ a, a0 k ≤ a → blockFailed a k r α = false := by
    intro a ha
    rw [Bool.eq_false_iff]
    intro hmem
    simp only [blockFailed, List.any_eq_true, List.mem_range] at hmem
    rcases hmem with ⟨t, _, hne⟩
    split_ifs at hne with h1 h2
    omega
  unfold specFail
  rw [hblk (a0 k) (Nat.le_refl _), hblk (a1 k) (by omega), hblk (a2 k) (by omega)]
  rfl

/-- `specState k r α < passWidth k r` for all `r` (`7 ≤ k`). -/
theorem specState_lt_passWidth {k r : Nat} (α : Fin r → Bool) :
    specState k r α < passWidth k r := by
  unfold specState passWidth
  cases hc : classifyDepth k r with
  | yBlock a j => simpa [hc] using bitSum_lt α (a - k) j
  | zBlock a j => simpa [hc] using bitSum_lt α (a - k + j) (k - j)
  | gap => simp

/-- Master `walkQ` state characterization for `quasiFkRaw k` (`7 ≤ k`): for every prefix
`α : Fin r → Bool` (`r ≤ 2 ^ k`), `walkQ` lands at `failIdx k r` iff `specFail k r α = true`,
and otherwise at `passIdx k r (specState k r α)`. -/
theorem walkQ_quasiFkRaw {k : Nat} (hk : 7 ≤ k) :
    ∀ (r : Nat), r ≤ 2 ^ k → ∀ (α : Fin r → Bool),
      walkQ (quasiFkRaw k) r α =
        if specFail k r α then failIdx k r else passIdx k r (specState k r α)
  | 0, _, α => by
    have hsf := specFail_eq_false_of_le_a0 hk (Nat.zero_le _) α
    have h0 : ¬ a0 k < 0 := by omega
    have hgap : specState k 0 α = 0 := by
      have hi := fk_intervals_ok hk
      simp [specState, classifyDepth_pre0 (k := k) (d := 0) (by omega)]
    simp [walkQ, hsf, quasiFkRaw, passIdx, layerOff, h0, hgap]
  | r + 1, _hr, α => by
    have hi := fk_intervals_ok hk
    have hsg := fk_strict_gaps hk
    let α' : Fin r → Bool := fun i => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih := walkQ_quasiFkRaw hk r (by omega) α'
    have hlt : r < 2 ^ k := by omega
    have hb0 := blockFailed_succ (a := a0 k) (by omega) (by omega) hlt α
    have hb1 := blockFailed_succ (a := a1 k) (by omega) (by omega) hlt α
    have hb2 := blockFailed_succ (a := a2 k) (by omega) (by omega) hlt α
    dsimp only at hb0 hb1 hb2
    rw [walkQ.eq_def]
    dsimp only
    rw [ih]
    by_cases hfail : specFail k r α' = true
    · have ha0 : a0 k < r := by
        by_contra hle
        rw [specFail_eq_false_of_le_a0 hk (by omega) α'] at hfail
        cases hfail
      have hfail1 : specFail k (r + 1) α = true := by
        unfold specFail at hfail ⊢
        rw [hb0, hb1, hb2]
        simp only [Bool.or_eq_true] at hfail ⊢
        rcases hfail with (h0 | h1) | h2
        · exact Or.inl (Or.inl (Or.inl h0))
        · exact Or.inl (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inl h2)
      have hsp := (quasiFkRaw_fail_spec hk ha0 (by omega)).2.2 hlt
      simp only [hfail, hfail1, ↓reduceIte, hsp]
      split_ifs <;> rfl
    · have hsf_false : specFail k r α' = false := Bool.eq_false_iff.mpr hfail
      have hbf : blockFailed (a0 k) k r α' = false ∧
          blockFailed (a1 k) k r α' = false ∧
          blockFailed (a2 k) k r α' = false := by
        have h' := hsf_false
        unfold specFail at h'
        cases h0 : blockFailed (a0 k) k r α' <;>
          cases h1 : blockFailed (a1 k) k r α' <;>
          cases h2 : blockFailed (a2 k) k r α' <;> simp_all
      rcases hbf with ⟨hb0f, hb1f, hb2f⟩
      dsimp only [α'] at hb0f hb1f hb2f
      have hst := specState_lt_passWidth (k := k) α'
      have hsp := (quasiFkRaw_pass_spec hk (by omega) hst).2.2 hlt
      simp only [hsf_false, Bool.false_eq_true, ↓reduceIte, hsp]
      unfold passNodeChildren
      cases hc : classifyDepth k r with
      | gap =>
        have hfail1 : specFail k (r + 1) α = false := by
          have hg := classifyDepth_eq_gap_spec hc
          have hr0 : ¬ (a0 k ≤ r ∧ r < a0 k + k) := by rcases hg with h | h | h | h <;> omega
          have hr1 : ¬ (a1 k ≤ r ∧ r < a1 k + k) := by rcases hg with h | h | h | h <;> omega
          have hr2 : ¬ (a2 k ≤ r ∧ r < a2 k + k) := by rcases hg with h | h | h | h <;> omega
          unfold specFail; rw [hb0, hb1, hb2]
          simp only [hr0, hr1, hr2, ↓reduceDIte, hb0f, hb1f, hb2f, Bool.or_false]
        have hst1 : specState k (r + 1) α = 0 := by
          unfold specState
          rcases classifyDepth_eq_gap_spec hc with hg | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
          · by_cases hn : r + 1 < a0 k - k
            · rw [classifyDepth_pre0 hn]
            · rw [classifyDepth_y0 (by omega) (by omega)]; dsimp only
              rw [show r + 1 - (a0 k - k) = 0 by omega]; rfl
          · by_cases hn : r + 1 < a1 k - k
            · rw [classifyDepth_gap01 hk (by omega) hn]
            · rw [classifyDepth_y1 hk (by omega) (by omega)]; dsimp only
              rw [show r + 1 - (a1 k - k) = 0 by omega]; rfl
          · by_cases hn : r + 1 < a2 k - k
            · rw [classifyDepth_gap12 hk (by omega) hn]
            · rw [classifyDepth_y2 hk (by omega) (by omega)]; dsimp only
              rw [show r + 1 - (a2 k - k) = 0 by omega]; rfl
          · rw [classifyDepth_post2 hk (by omega)]
        simp only [hfail1, Bool.false_eq_true, ↓reduceIte, hst1]
        cases α ⟨r, Nat.lt_succ_self r⟩ <;> rfl
      | yBlock a j =>
        have hrng := classifyDepth_eq_yBlock_spec hc
        have hnotz0 : ¬ (a0 k ≤ r ∧ r < a0 k + k) := by
          rcases hrng with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
        have hnotz1 : ¬ (a1 k ≤ r ∧ r < a1 k + k) := by
          rcases hrng with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
        have hnotz2 : ¬ (a2 k ≤ r ∧ r < a2 k + k) := by
          rcases hrng with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
        have hfail1 : specFail k (r + 1) α = false := by
          unfold specFail; rw [hb0, hb1, hb2]
          simp only [hnotz0, hnotz1, hnotz2, ↓reduceDIte, hb0f, hb1f, hb2f, Bool.or_false]
        have hsum_eq : bitSum α (a - k) (j + 1) =
            bitSum α' (a - k) j + (if α ⟨r, Nat.lt_succ_self r⟩ then 2 ^ j else 0) := by
          refine bitSum_append_bit α' α (fun _ => rfl) (a - k) j ?_
          rcases hrng with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
        have hst_r : specState k r α' = bitSum α' (a - k) j := by unfold specState; rw [hc]
        have hst1 : specState k (r + 1) α =
            bitSum α' (a - k) j + (if α ⟨r, Nat.lt_succ_self r⟩ then 2 ^ j else 0) := by
          rw [← hsum_eq]
          unfold specState
          rcases hrng with ⟨rfl, hge_a, hlt_a, rfl⟩ |
              ⟨rfl, hge_a, hlt_a, rfl⟩ | ⟨rfl, hge_a, hlt_a, rfl⟩
          · by_cases hn : r + 1 < a0 k
            · rw [classifyDepth_y0 (by omega) hn]; dsimp only; congr 1; omega
            · rw [classifyDepth_z0 hk (by omega) (by omega)]; dsimp only; congr 1 <;> omega
          · by_cases hn : r + 1 < a1 k
            · rw [classifyDepth_y1 hk (by omega) hn]; dsimp only; congr 1; omega
            · rw [classifyDepth_z1 hk (by omega) (by omega)]; dsimp only; congr 1 <;> omega
          · by_cases hn : r + 1 < a2 k
            · rw [classifyDepth_y2 hk (by omega) hn]; dsimp only; congr 1; omega
            · rw [classifyDepth_z2 hk (by omega) (by omega)]; dsimp only; congr 1 <;> omega
        simp only [hfail1, Bool.false_eq_true, ↓reduceIte, hst_r, hst1]
        cases α ⟨r, Nat.lt_succ_self r⟩ <;> simp
      | zBlock a j =>
        have hrng := classifyDepth_eq_zBlock_spec hc
        have hka : k ≤ a := by rcases hrng with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hjlt : j < k := by rcases hrng with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hsuf_eq : k - j = (k - (j + 1)) + 1 := by omega
        have hidx_lt : a - k + j < r := by
          rcases hrng with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hmod := bitSum_mod_two α' (a - k + j) (k - (j + 1)) hidx_lt
        rw [← hsuf_eq] at hmod
        have hdiv : bitSum α' (a - k + j) (k - j) / 2 = bitSum α (a - k + (j + 1)) (k - (j + 1)) := by
          rw [hsuf_eq, bitSum_div_two]
          refine bitSum_congr α' α (a - k + (j + 1)) (k - (j + 1)) (fun _ _ _ _ _ => rfl)
            (fun i _ hi2 => by
              have : i < r := by rcases hrng with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              simp [*, show i < r + 1 by omega])
        have hmatch_iff :
            specFail k (r + 1) α =
              (α ⟨a - k + j, by omega⟩ != α ⟨r, Nat.lt_succ_self r⟩) := by
          unfold specFail; rw [hb0, hb1, hb2]
          rcases hrng with ⟨rfl, hr1, hr2, hj_eq⟩ |
              ⟨rfl, hr1, hr2, hj_eq⟩ | ⟨rfl, hr1, hr2, hj_eq⟩
          · have hz1 : ¬ (a1 k ≤ r ∧ r < a1 k + k) := by omega
            have hz2 : ¬ (a2 k ≤ r ∧ r < a2 k + k) := by omega
            have hz0 : a0 k ≤ r ∧ r < a0 k + k := ⟨hr1, hr2⟩
            simp only [hb0f, hb1f, hb2f, Bool.false_or, hz1, hz2, hz0, ↓reduceDIte, Bool.or_false]
            exact congrArg (· != α ⟨r, Nat.lt_succ_self r⟩) (congrArg α (Fin.ext (by simp; omega)))
          · have hz0 : ¬ (a0 k ≤ r ∧ r < a0 k + k) := by omega
            have hz2 : ¬ (a2 k ≤ r ∧ r < a2 k + k) := by omega
            have hz1 : a1 k ≤ r ∧ r < a1 k + k := ⟨hr1, hr2⟩
            simp only [hb0f, hb1f, hb2f, Bool.false_or, hz0, hz2, hz1, ↓reduceDIte, Bool.or_false]
            exact congrArg (· != α ⟨r, Nat.lt_succ_self r⟩) (congrArg α (Fin.ext (by simp; omega)))
          · have hz0 : ¬ (a0 k ≤ r ∧ r < a0 k + k) := by omega
            have hz1 : ¬ (a1 k ≤ r ∧ r < a1 k + k) := by omega
            have hz2 : a2 k ≤ r ∧ r < a2 k + k := ⟨hr1, hr2⟩
            simp only [hb0f, hb1f, hb2f, Bool.false_or, hz0, hz1, hz2, ↓reduceDIte, Bool.or_false]
            exact congrArg (· != α ⟨r, Nat.lt_succ_self r⟩) (congrArg α (Fin.ext (by simp; omega)))
        have hst_r : specState k r α' = bitSum α' (a - k + j) (k - j) := by unfold specState; rw [hc]
        have hst1 : specState k (r + 1) α = bitSum α (a - k + (j + 1)) (k - (j + 1)) := by
          unfold specState
          rcases hrng with ⟨rfl, hr1, hr2, rfl⟩ |
              ⟨rfl, hr1, hr2, rfl⟩ | ⟨rfl, hr1, hr2, rfl⟩
          · by_cases hn : r + 1 < a0 k + k
            · rw [classifyDepth_z0 hk (by omega) hn]; dsimp only; congr 2 <;> omega
            · rw [classifyDepth_gap01 hk (by omega) (by omega)]
              dsimp only; simp [show k - (r - a0 k + 1) = 0 by omega, bitSum]
          · by_cases hn : r + 1 < a1 k + k
            · rw [classifyDepth_z1 hk (by omega) hn]; dsimp only; congr 2 <;> omega
            · rw [classifyDepth_gap12 hk (by omega) (by omega)]
              dsimp only; simp [show k - (r - a1 k + 1) = 0 by omega, bitSum]
          · by_cases hn : r + 1 < a2 k + k
            · rw [classifyDepth_z2 hk (by omega) hn]; dsimp only; congr 2 <;> omega
            · rw [classifyDepth_post2 hk (by omega)]
              dsimp only; simp [show k - (r - a2 k + 1) = 0 by omega, bitSum]
        have hα_pre : α' ⟨a - k + j, hidx_lt⟩ = α ⟨a - k + j, by omega⟩ := rfl
        rw [hα_pre] at hmod
        rw [hst_r, hmod, hmatch_iff, hst1, ← hdiv]
        cases hbit_prev : α ⟨a - k + j, by omega⟩ <;>
          cases hbit_cur : α ⟨r, Nat.lt_succ_self r⟩ <;> simp

/-- Any prefix `α : Fin r → Bool` (`r ≤ 2 ^ k`) walks via `Step` from `(quasiFkRaw k).root` to
`walkQ (quasiFkRaw k) r α`. -/
theorem quasiFkRaw_walkQ_reachable {k : Nat} (hk : 7 ≤ k)
    (hstep : StepByOne (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes)
    (hwo : WellOrderedNodes (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes)
    (hr_lt : (quasiFkRaw k).root < (quasiFkRaw k).nodes.length) :
    ∀ (r : Nat) (_hr : r ≤ 2 ^ k) (α : Fin r → Bool),
      Reachable (quasiFkRaw k).nodes (quasiFkRaw k).root (walkQ (quasiFkRaw k) r α) ∧
      idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes (walkQ (quasiFkRaw k) r α) = r
  | 0, _, _ => ⟨Relation.ReflTransGen.refl, by
      have hi := fk_intervals_ok hk
      have h0 : ¬ a0 k < 0 := by omega
      have hw : 0 < passWidth k 0 := by
        simp [passWidth, classifyDepth_pre0 (k := k) (d := 0) (by omega)]
      simpa [walkQ, quasiFkRaw, passIdx, layerOff, h0] using
        quasiFkRaw_idxRank_pass hk (Nat.zero_le _) hw⟩
  | r + 1, _hr, α => by
    let α' : Fin r → Bool := fun i => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih := quasiFkRaw_walkQ_reachable hk hstep hwo hr_lt r (by omega) α'
    have hlt_w : walkQ (quasiFkRaw k) r α' < (quasiFkRaw k).nodes.length := by
      have hw := walkQ_quasiFkRaw hk r (by omega) α'
      rw [hw]
      split_ifs
      · have hhi : a0 k < r := by
          by_contra hle; simp [specFail_eq_false_of_le_a0 hk (by omega) α'] at *
        exact (quasiFkRaw_fail_spec hk hhi (by omega)).1
      · exact (quasiFkRaw_pass_spec hk (by omega) (specState_lt_passWidth α')).1
    have hnd : ∃ v lo hi,
        (quasiFkRaw k).nodes[walkQ (quasiFkRaw k) r α']? = some (.branch v lo hi) ∧
          v.val = r := by
      cases hget : (quasiFkRaw k).nodes[walkQ (quasiFkRaw k) r α']? with
      | none =>
        rw [List.getElem?_eq_getElem hlt_w] at hget; cases hget
      | some nd =>
        cases nd with
        | sink _ =>
          have : idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes
              (walkQ (quasiFkRaw k) r α') = 2 ^ k := by
            simp [idxRank, hget, nodeRank]
          omega
        | branch v lo hi =>
          have hidx : idxRank (Equiv.refl (Fin (2 ^ k))) (quasiFkRaw k).nodes
              (walkQ (quasiFkRaw k) r α') = v.val := by
            simp [idxRank, hget, nodeRank]
          exact ⟨v, lo, hi, rfl, by simpa [hidx] using ih.2⟩
    rcases hnd with ⟨v, lo, hi, hget, hv⟩
    have hsb := hstep _ hlt_w v lo hi (Option.some.inj (List.getElem?_eq_getElem hlt_w ▸ hget))
    rw [walkQ.eq_def]; dsimp only; rw [hget]
    cases α ⟨r, Nat.lt_succ_self r⟩
    · refine ⟨Relation.ReflTransGen.tail ih.1 (Step.lo hget), ?_⟩
      simpa [hv] using hsb.1
    · refine ⟨Relation.ReflTransGen.tail ih.1 (Step.hi hget), ?_⟩
      simpa [hv] using hsb.2

/-- Decoding `bitSum α start len` when bits `start .. start + len - 1` match the binary digits of `s < 2 ^ len`. -/
theorem bitSum_of_shifted_digits {r : Nat} (α : Fin r → Bool)
    (len start s : Nat) (hs : s < 2 ^ len) (hlen : start + len ≤ r)
    (hbits : ∀ i (hi : i < len), α ⟨start + i, by omega⟩ = decide ((s / 2 ^ i) % 2 = 1)) :
    bitSum α start len = s := by
  induction len generalizing start s with
  | zero => simp [bitSum]; omega
  | succ len ih =>
    have hbit0 := hbits 0 (Nat.zero_lt_succ len)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at hbit0
    have hsub : s / 2 < 2 ^ len := by rw [Nat.pow_succ] at hs; omega
    have hih := ih (start + 1) (s / 2) hsub (by omega) (fun i hi => by
      have hb := hbits (i + 1) (Nat.succ_lt_succ hi)
      have hidx : (⟨start + (i + 1), by omega⟩ : Fin r) = ⟨start + 1 + i, by omega⟩ := by
        ext; simp; omega
      have hpow : s / 2 ^ (i + 1) = (s / 2) / 2 ^ i := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      simpa [hidx, hpow] using hb)
    have hst : start < r := by omega
    unfold bitSum
    simp only [hst, ↓reduceDIte, hbit0, hih]
    by_cases hm : s % 2 = 1 <;> simp [hm] <;> omega

/-- Constructive quasi-reduced OBDD invariant for `quasiFk k` (`k ≥ 7`). -/
theorem quasiFk_isQuasiReduced {k : Nat} (hk : 7 ≤ k) :
    IsQuasiReduced (Equiv.refl (Fin (2 ^ k))) (quasiFk k) := by
  have hk_not : ¬ k < 7 := by omega
  simp only [quasiFk, hk_not, ↓reduceIte]
  have hst := quasiFkRaw_structural hk
  have hi := fk_intervals_ok hk
  have hall : AllReachable (quasiFkRaw k) := by
    intro u hu
    rcases quasiFkRaw_index_decomp hk hu with ⟨d, hda, hd, rfl⟩ | ⟨d, s, hd, hs, rfl⟩
    · let α : Fin d → Bool := fun i => decide (i.val = a0 k)
      have hwalk := walkQ_quasiFkRaw hk d hd α
      have hfail : specFail k d α = true := by
        have hlt1 : a0 k - k < d := by omega
        have hlt2 : a0 k < d := hda
        have hneq : α ⟨a0 k - k, hlt1⟩ ≠ α ⟨a0 k, hlt2⟩ := by
          simp [α, show a0 k - k ≠ a0 k by omega]
        unfold specFail blockFailed
        rw [Bool.or_eq_true, Bool.or_eq_true]
        refine Or.inl (Or.inl ?_)
        rw [List.any_eq_true]
        refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
        simp [hlt1, hlt2, hneq]
      simp only [hfail, ↓reduceIte] at hwalk
      rw [← hwalk]
      exact (quasiFkRaw_walkQ_reachable hk hst.2.2.1 hst.1.nodes_wo hst.1.root_lt d hd α).1
    · let α : Fin d → Bool := fun i =>
        match classifyDepth k d with
        | .yBlock a _ =>
          if a - k ≤ i.val ∧ i.val < d then
            decide ((s / 2 ^ (i.val - (a - k))) % 2 = 1)
          else false
        | .zBlock a j =>
          if a - k + j ≤ i.val ∧ i.val < a then
            decide ((s / 2 ^ (i.val - (a - k + j))) % 2 = 1)
          else false
        | .gap => false
      have hwalk := walkQ_quasiFkRaw hk d hd α
      have hnofail : specFail k d α = false := by
        have hzero : ∀ a, (a = a0 k ∨ a = a1 k ∨ a = a2 k) →
            ∀ (t : Nat), t < k → ∀ (h1 : a - k + t < d) (h2 : a + t < d),
              α ⟨a - k + t, h1⟩ = false ∧ α ⟨a + t, h2⟩ = false := by
          intro a ha t ht h1 h2
          dsimp only [α]
          cases hc : classifyDepth k d with
          | gap => exact ⟨rfl, rfl⟩
          | yBlock a' j' =>
            have hy := classifyDepth_eq_yBlock_spec hc
            have halt : a < a' - k := by
              rcases hy with ⟨rfl, _, hdt, _⟩ | ⟨rfl, _, hdt, _⟩ | ⟨rfl, _, hdt, _⟩ <;>
                rcases ha with rfl | rfl | rfl <;> omega
            have hlt1 : ¬ (a' - k ≤ a - k + t ∧ a - k + t < d) := by omega
            have hlt2 : ¬ (a' - k ≤ a + t ∧ a + t < d) := by omega
            dsimp only
            simp only [hlt1, hlt2, ↓reduceIte]
            exact ⟨trivial, trivial⟩
          | zBlock a' j' =>
            have hz := classifyDepth_eq_zBlock_spec hc
            dsimp only
            rcases hz with ⟨rfl, hd1, hd2, rfl⟩ |
                ⟨rfl, hd1, hd2, rfl⟩ | ⟨rfl, hd1, hd2, rfl⟩ <;>
              rcases ha with rfl | rfl | rfl
            · have hlt1 : ¬ (a0 k - k + (d - a0 k) ≤ a0 k - k + t ∧ a0 k - k + t < a0 k) := by omega
              have hlt2 : ¬ (a0 k - k + (d - a0 k) ≤ a0 k + t ∧ a0 k + t < a0 k) := by omega
              simp only [hlt1, hlt2, ↓reduceIte]; exact ⟨trivial, trivial⟩
            · omega
            · omega
            · have hlt1 : ¬ (a1 k - k + (d - a1 k) ≤ a0 k - k + t ∧ a0 k - k + t < a1 k) := by omega
              have hlt2 : ¬ (a1 k - k + (d - a1 k) ≤ a0 k + t ∧ a0 k + t < a1 k) := by omega
              simp only [hlt1, hlt2, ↓reduceIte]; exact ⟨trivial, trivial⟩
            · have hlt1 : ¬ (a1 k - k + (d - a1 k) ≤ a1 k - k + t ∧ a1 k - k + t < a1 k) := by omega
              have hlt2 : ¬ (a1 k - k + (d - a1 k) ≤ a1 k + t ∧ a1 k + t < a1 k) := by omega
              simp only [hlt1, hlt2, ↓reduceIte]; exact ⟨trivial, trivial⟩
            · omega
            · have hlt1 : ¬ (a2 k - k + (d - a2 k) ≤ a0 k - k + t ∧ a0 k - k + t < a2 k) := by omega
              have hlt2 : ¬ (a2 k - k + (d - a2 k) ≤ a0 k + t ∧ a0 k + t < a2 k) := by omega
              simp only [hlt1, hlt2, ↓reduceIte]; exact ⟨trivial, trivial⟩
            · have hlt1 : ¬ (a2 k - k + (d - a2 k) ≤ a1 k - k + t ∧ a1 k - k + t < a2 k) := by omega
              have hlt2 : ¬ (a2 k - k + (d - a2 k) ≤ a1 k + t ∧ a1 k + t < a2 k) := by omega
              simp only [hlt1, hlt2, ↓reduceIte]; exact ⟨trivial, trivial⟩
            · have hlt1 : ¬ (a2 k - k + (d - a2 k) ≤ a2 k - k + t ∧ a2 k - k + t < a2 k) := by omega
              have hlt2 : ¬ (a2 k - k + (d - a2 k) ≤ a2 k + t ∧ a2 k + t < a2 k) := by omega
              simp only [hlt1, hlt2, ↓reduceIte]; exact ⟨trivial, trivial⟩
        have hblk : ∀ a, (a = a0 k ∨ a = a1 k ∨ a = a2 k) → blockFailed a k d α = false := by
          intro a ha
          rw [Bool.eq_false_iff]
          intro hmem
          simp only [blockFailed, List.any_eq_true, List.mem_range] at hmem
          rcases hmem with ⟨t, ht, hne⟩
          split_ifs at hne with h1 h2
          have hz := hzero a ha t ht h1 h2
          simp [hz.1, hz.2] at hne
        unfold specFail
        rw [hblk (a0 k) (Or.inl rfl), hblk (a1 k) (Or.inr (Or.inl rfl)),
          hblk (a2 k) (Or.inr (Or.inr rfl))]
        rfl
      have hstate : specState k d α = s := by
        unfold specState
        unfold passWidth at hs
        cases hc : classifyDepth k d with
        | gap =>
          rw [hc] at hs
          dsimp only at hs
          dsimp only
          omega
        | yBlock a' j' =>
          rw [hc] at hs
          dsimp only at hs
          dsimp only
          have hy := classifyDepth_eq_yBlock_spec hc
          have hlen : (a' - k) + j' = d := by
            rcases hy with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> omega
          refine bitSum_of_shifted_digits α j' (a' - k) s hs (by omega) (fun i hi' => ?_)
          have hrng : a' - k ≤ (a' - k) + i ∧ (a' - k) + i < d := ⟨by omega, by omega⟩
          dsimp only [α]
          rw [hc]
          dsimp only
          simp only [hrng.1, hrng.2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        | zBlock a' j' =>
          rw [hc] at hs
          dsimp only at hs
          dsimp only
          have hz := classifyDepth_eq_zBlock_spec hc
          have hka : k ≤ a' := by
            rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hjlt : j' < k := by
            rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hle_a : (a' - k + j') + (k - j') = a' := by omega
          have had : a' ≤ d := by
            rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          refine bitSum_of_shifted_digits α (k - j') (a' - k + j') s hs (by omega)
            (fun i hi' => ?_)
          have hrng : a' - k + j' ≤ (a' - k + j') + i ∧ (a' - k + j') + i < a' :=
            ⟨by omega, by omega⟩
          dsimp only [α]
          rw [hc]
          dsimp only
          simp only [hrng.1, hrng.2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      simp only [hnofail, Bool.false_eq_true, ↓reduceIte, hstate] at hwalk
      rw [← hwalk]
      exact (quasiFkRaw_walkQ_reachable hk hst.2.2.1 hst.1.nodes_wo hst.1.root_lt d hd α).1
  exact ⟨hst.1, hall, hst.2.1, hst.2.2.2, hst.2.2.1⟩

/-- Functional correctness of `quasiFk k` (`k ≥ 7`): `evalOBDD (quasiFk k) x = fk k x`. -/
theorem quasiFk_eval {k : Nat} (hk : 7 ≤ k) (x : Fin (2 ^ k) → Bool) :
    evalOBDD (quasiFk k) x = fk k x := by
  have hk_not : ¬ k < 7 := by omega
  have hqr := quasiFk_isQuasiReduced hk
  have hw := (walkQ_spec hqr (2 ^ k) (Nat.le_refl _) x).2.2.2
  have hev := congrFun hw x
  have hpatch : patchPrefix (Equiv.refl (Fin (2 ^ k))) (2 ^ k) x x = x := by
    funext i
    simp [patchPrefix, i.isLt]
  unfold cofactor at hev
  rw [hpatch] at hev
  rw [← hev]
  simp only [quasiFk, hk_not, ↓reduceIte]
  rw [walkQ_quasiFkRaw hk (2 ^ k) (Nat.le_refl _) x, specFail_top_eq_not_fk hk x]
  have hi := fk_intervals_ok hk
  cases hfx : fk k x
  · have hnd := (quasiFkRaw_fail_spec hk (by omega) (Nat.le_refl _)).2.1 rfl
    simp [evalNode_sink _ _ _ hnd]
  · have hnd := (quasiFkRaw_pass_spec hk (Nat.le_refl _) (specState_lt_passWidth x)).2.1 rfl
    simp [evalNode_sink _ _ _ hnd]

/-- `layerOff k m` as a `Finset.range` sum of `layerWidth k`. -/
theorem layerOff_eq_sum (k m : Nat) :
    layerOff k m = ∑ d ∈ Finset.range m, layerWidth k d := by
  induction m with
  | zero => simp [layerOff]
  | succ m ih => rw [layerOff_succ, ih, Finset.sum_range_succ]

/-- Geometric power sum `∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1`. -/
theorem sum_range_two_pow (m : Nat) :
    ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.one_le_two_pow (n := m)
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    omega

/-- Reverse geometric sum `∑ j ∈ Finset.range m, 2 ^ (m - j) = 2 * 2 ^ m - 2`. -/
theorem sum_range_two_pow_sub (m : Nat) :
    ∑ j ∈ Finset.range m, 2 ^ (m - j) = 2 * 2 ^ m - 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, Nat.pow_succ]
    have h1 := Nat.one_le_two_pow (n := m)
    omega

/-- Exact Footnote 11 node count of `quasiFk k` (`k ≥ 7`):
`21 * 2 ^ (k - 1) - 6 * k - 8` in `ℕ`, `2 * size = 21 * 2 ^ k - 12 * k - 16`, and
`(size : ℚ) = (21 / 2 : ℚ) * (2 : ℚ) ^ k - 6 * (k : ℚ) - 8` in `ℚ`. -/
theorem quasiFk_size_footnote11 {k : Nat} (hk : 7 ≤ k) :
    (quasiFk k).size = 21 * 2 ^ (k - 1) - 6 * k - 8 ∧
    2 * (quasiFk k).size = 21 * 2 ^ k - 12 * k - 16 ∧
    ((quasiFk k).size : ℚ) = (21 / 2 : ℚ) * (2 : ℚ) ^ k - 6 * (k : ℚ) - 8 := by
  have hk_not : ¬ k < 7 := by omega
  have hi := fk_intervals_ok hk
  have hsg := fk_strict_gaps hk
  have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have h : k = (k - 1) + 1 := by omega
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) h
      _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ]; ring
  have hsz_eq : (quasiFk k).size =
      ∑ d ∈ Finset.range (2 ^ k + 1), (if a0 k < d then 1 else 0) +
        ∑ d ∈ Finset.range (2 ^ k + 1), passWidth k d := by
    simp only [quasiFk, hk_not, ↓reduceIte, quasiFkRaw_size hk, layerOff_eq_sum]
    rw [← Finset.sum_add_distrib]
    rfl
  have hfail_sum : ∑ d ∈ Finset.range (2 ^ k + 1), (if a0 k < d then 1 else 0) = 2 ^ (k - 1) := by
    have hsp : Finset.range (2 ^ k + 1) = Finset.Ico 0 (2 ^ k + 1) := by
      ext x; simp
    have hsplit := Finset.sum_Ico_consecutive (fun d => if a0 k < d then (1 : Nat) else 0)
      (Nat.zero_le (a0 k + 1)) (by omega : a0 k + 1 ≤ 2 ^ k + 1)
    rw [hsp, ← hsplit]
    have hlo : ∑ d ∈ Finset.Ico 0 (a0 k + 1), (if a0 k < d then (1 : Nat) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      simp [show ¬ a0 k < d by omega]
    have hhi : ∑ d ∈ Finset.Ico (a0 k + 1) (2 ^ k + 1), (if a0 k < d then (1 : Nat) else 0) =
        2 ^ (k - 1) := by
      have hc : ∀ d ∈ Finset.Ico (a0 k + 1) (2 ^ k + 1),
          (if a0 k < d then (1 : Nat) else 0) = 1 := fun d hd => by
        rw [Finset.mem_Ico] at hd
        simp only [show a0 k < d by omega, ↓reduceIte]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      unfold a0 at *; omega
    rw [hlo, hhi, zero_add]
  have hico_y : ∀ a, (∀ d, a - k ≤ d → d < a → classifyDepth k d = .yBlock a (d - (a - k))) →
      k ≤ a → ∑ d ∈ Finset.Ico (a - k) a, passWidth k d = 2 ^ k - 1 := by
    intro a hc hka
    have heq : ∑ d ∈ Finset.Ico (a - k) a, passWidth k d = ∑ j ∈ Finset.range k, 2 ^ j := by
      let e : ℕ ↪ ℕ := ⟨fun j => (a - k) + j, fun _ _ h => by dsimp only at h; omega⟩
      have he_apply : ∀ j, e j = (a - k) + j := fun _ => rfl
      have hbij : Finset.Ico (a - k) a = (Finset.range k).map e := by
        ext d
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, he_apply]
        constructor
        · intro hd; exact ⟨d - (a - k), by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [he_apply]
      simp [passWidth, hc ((a - k) + j) (by omega) (by omega)]
    rw [heq, sum_range_two_pow]
  have hico_z : ∀ a, (∀ d, a ≤ d → d < a + k → classifyDepth k d = .zBlock a (d - a)) →
      ∑ d ∈ Finset.Ico a (a + k), passWidth k d = 2 * 2 ^ k - 2 := by
    intro a hc
    have heq : ∑ d ∈ Finset.Ico a (a + k), passWidth k d = ∑ j ∈ Finset.range k, 2 ^ (k - j) := by
      let e : ℕ ↪ ℕ := ⟨fun j => a + j, fun _ _ h => by dsimp only at h; omega⟩
      have he_apply : ∀ j, e j = a + j := fun _ => rfl
      have hbij : Finset.Ico a (a + k) = (Finset.range k).map e := by
        ext d
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, he_apply]
        constructor
        · intro hd; exact ⟨d - a, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [he_apply]
      simp [passWidth, hc (a + j) (by omega) (by omega)]
    rw [heq, sum_range_two_pow_sub]
  have hico_gap : ∀ l r, (∀ d, l ≤ d → d < r → classifyDepth k d = .gap) → l ≤ r →
      ∑ d ∈ Finset.Ico l r, passWidth k d = r - l := by
    intro l r hc hlr
    have hc1 : ∀ d ∈ Finset.Ico l r, passWidth k d = 1 := fun d hd => by
      rw [Finset.mem_Ico] at hd
      simp [passWidth, hc d hd.1 hd.2]
    rw [Finset.sum_congr rfl hc1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hp0 : ∑ d ∈ Finset.Ico 0 (a0 k - k), passWidth k d = a0 k - k :=
    hico_gap 0 (a0 k - k) (fun d _ hd => classifyDepth_pre0 hd) (by omega)
  have hy0 : ∑ d ∈ Finset.Ico (a0 k - k) (a0 k), passWidth k d = 2 ^ k - 1 :=
    hico_y (a0 k) (fun d h1 h2 => classifyDepth_y0 h1 h2) (by omega)
  have hz0 : ∑ d ∈ Finset.Ico (a0 k) (a0 k + k), passWidth k d = 2 * 2 ^ k - 2 :=
    hico_z (a0 k) (fun d h1 h2 => classifyDepth_z0 hk h1 h2)
  have hg01 : ∑ d ∈ Finset.Ico (a0 k + k) (a1 k - k), passWidth k d = (a1 k - k) - (a0 k + k) :=
    hico_gap (a0 k + k) (a1 k - k) (fun d h1 h2 => classifyDepth_gap01 hk h1 h2) (by omega)
  have hy1 : ∑ d ∈ Finset.Ico (a1 k - k) (a1 k), passWidth k d = 2 ^ k - 1 :=
    hico_y (a1 k) (fun d h1 h2 => classifyDepth_y1 hk h1 h2) (by omega)
  have hz1 : ∑ d ∈ Finset.Ico (a1 k) (a1 k + k), passWidth k d = 2 * 2 ^ k - 2 :=
    hico_z (a1 k) (fun d h1 h2 => classifyDepth_z1 hk h1 h2)
  have hg12 : ∑ d ∈ Finset.Ico (a1 k + k) (a2 k - k), passWidth k d = (a2 k - k) - (a1 k + k) :=
    hico_gap (a1 k + k) (a2 k - k) (fun d h1 h2 => classifyDepth_gap12 hk h1 h2) (by omega)
  have hy2 : ∑ d ∈ Finset.Ico (a2 k - k) (a2 k), passWidth k d = 2 ^ k - 1 :=
    hico_y (a2 k) (fun d h1 h2 => classifyDepth_y2 hk h1 h2) (by omega)
  have hz2 : ∑ d ∈ Finset.Ico (a2 k) (a2 k + k), passWidth k d = 2 * 2 ^ k - 2 :=
    hico_z (a2 k) (fun d h1 h2 => classifyDepth_z2 hk h1 h2)
  have hp2 : ∑ d ∈ Finset.Ico (a2 k + k) (2 ^ k + 1), passWidth k d = (2 ^ k + 1) - (a2 k + k) :=
    hico_gap (a2 k + k) (2 ^ k + 1) (fun d h1 _ => classifyDepth_post2 hk h1) (by omega)
  have hpass_sum : ∑ d ∈ Finset.range (2 ^ k + 1), passWidth k d =
      (a0 k - k) + (2 ^ k - 1) + (2 * 2 ^ k - 2) + ((a1 k - k) - (a0 k + k)) +
        (2 ^ k - 1) + (2 * 2 ^ k - 2) + ((a2 k - k) - (a1 k + k)) +
        (2 ^ k - 1) + (2 * 2 ^ k - 2) + ((2 ^ k + 1) - (a2 k + k)) := by
    have hr : Finset.range (2 ^ k + 1) = Finset.Ico 0 (2 ^ k + 1) := by ext x; simp
    rw [hr, ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a2 k + k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a2 k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a2 k - k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a1 k + k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a1 k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a1 k - k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a0 k + k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (by omega : 0 ≤ a0 k) (by omega),
      ← Finset.sum_Ico_consecutive (passWidth k) (Nat.zero_le (a0 k - k)) (by omega)]
    rw [hp0, hy0, hz0, hg01, hy1, hz1, hg12, hy2, hz2, hp2]
  have h1pow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1pow1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hnat : (quasiFk k).size = 21 * 2 ^ (k - 1) - 6 * k - 8 := by
    rw [hsz_eq, hfail_sum, hpass_sum]
    omega
  have hmul2 : 2 * (quasiFk k).size = 21 * 2 ^ k - 12 * k - 16 := by
    rw [hnat]
    omega
  have hle_big : 12 * k + 16 ≤ 21 * 2 ^ k := by omega
  have hrat : ((quasiFk k).size : ℚ) = (21 / 2 : ℚ) * (2 : ℚ) ^ k - 6 * (k : ℚ) - 8 := by
    have hmul_q : ((2 * (quasiFk k).size : Nat) : ℚ) =
        ((21 * 2 ^ k - 12 * k - 16 : Nat) : ℚ) := congrArg Nat.cast hmul2
    have h12 : 12 * k ≤ 21 * 2 ^ k := by omega
    have hsub1 : 16 ≤ 21 * 2 ^ k - 12 * k := by omega
    rw [Nat.cast_sub hsub1, Nat.cast_sub h12] at hmul_q
    push_cast at hmul_q
    linarith
  exact ⟨hnat, hmul2, hrat⟩

/-- Concrete Footnote 11 evaluation at `k = 7`: `(quasiFk 7).size = 1294`. -/
theorem quasiFk_size_7 : (quasiFk 7).size = 1294 := by
  rw [(quasiFk_size_footnote11 (by omega)).1]
  decide

/-- Concrete Footnote 11 evaluation at `k = 8`: `(quasiFk 8).size = 2632`. -/
theorem quasiFk_size_8 : (quasiFk 8).size = 2632 := by
  rw [(quasiFk_size_footnote11 (by omega)).1]
  decide

/-- Vertex at depth `a_0(k) = 2 ^ (k - 1)` in `quasiFk k` encoding state `i < 2 ^ k`. -/
def nHalf (k i : Nat) : Nat :=
  passIdx k (a0 k) i

/-- Auxiliary input agreeing with binary encoding `s < 2 ^ k` on half-open `[a - k, a)`. -/
def halfInput (k a s : Nat) : Fin (2 ^ k) → Bool := fun p =>
  if a - k ≤ p.val ∧ p.val < a then decide ((s / 2 ^ (p.val - (a - k))) % 2 = 1) else false

/-- `nHalf k i` belongs to `NS(quasiFk k)` at every level `l < k` (`7 ≤ k`, `i < 2 ^ k`). -/
theorem nHalf_inNS {k l i : Nat} (hk : 7 ≤ k) (hlk : l < k) (hi_lt : i < 2 ^ k) :
    InNS (Equiv.refl (Fin (2 ^ k))) (quasiFk k) (nHalf k i) l := by
  have hk_not : ¬ k < 7 := by omega
  have hi := fk_intervals_ok hk
  have hw : i < passWidth k (a0 k) := by
    have hzc : classifyDepth k (a0 k) = .zBlock (a0 k) 0 := by
      simpa using classifyDepth_z0 hk (Nat.le_refl _) (by omega)
    simpa [passWidth, hzc] using hi_lt
  have hsp := quasiFkRaw_pass_spec hk (by omega : a0 k ≤ 2 ^ k) hw
  have hrk := quasiFkRaw_idxRank_pass hk (by omega : a0 k ≤ 2 ^ k) hw
  have hdvd : 2 ^ l ∣ a0 k := by
    unfold a0
    exact Nat.pow_dvd_pow 2 (by omega : l ≤ k - 1)
  refine ⟨?_, by omega, ?_, ?_⟩
  · simpa [quasiFk, hk_not, nHalf] using hsp.1
  · simpa [quasiFk, hk_not, nHalf, hrk] using (by omega : a0 k < 2 ^ k)
  · simpa [quasiFk, hk_not, nHalf, hrk] using hdvd

/-- Walking `quasiFk k` to depth `d` (`d ∈ {a0 k, a1 k}`) on `halfInput k d s` reaches
`passIdx k d s`. -/
theorem walkQ_halfInput_eq_passIdx {k d s : Nat} (hk : 7 ≤ k) (hd : d = a0 k ∨ d = a1 k)
    (hs_lt : s < 2 ^ k) (x : Fin (2 ^ k) → Bool)
    (hag : ∀ p : Nat, p < d → (h : p < 2 ^ k) → x ⟨p, h⟩ = halfInput k d s ⟨p, h⟩) :
    walkQ (quasiFk k) d (fun t : Fin d =>
      x ⟨t.val, by have := fk_intervals_ok hk; have := t.isLt; rcases hd with rfl | rfl <;> omega⟩) =
      passIdx k d s := by
  have hk_not : ¬ k < 7 := by omega
  have hi := fk_intervals_ok hk
  simp only [quasiFk, hk_not, ↓reduceIte]
  let α : Fin d → Bool := fun t =>
    x ⟨t.val, by rcases hd with rfl | rfl <;> omega⟩
  have hwalk := walkQ_quasiFkRaw hk d (by rcases hd with rfl | rfl <;> omega) α
  have hsf : specFail k d α = false := by
    rcases hd with rfl | rfl
    · exact specFail_eq_false_of_le_a0 hk (Nat.le_refl _) α
    · have hz0 : blockFailed (a0 k) k (a1 k) α = false := by
        rw [Bool.eq_false_iff]; intro hm
        simp only [blockFailed, List.any_eq_true, List.mem_range] at hm
        rcases hm with ⟨t, _, hne⟩
        split_ifs at hne with h1 h2
        have hnp1 : ¬ (a1 k - k ≤ a0 k - k + t ∧ a0 k - k + t < a1 k) := by omega
        have hnp2 : ¬ (a1 k - k ≤ a0 k + t ∧ a0 k + t < a1 k) := by omega
        dsimp only [α] at hne
        rw [hag (a0 k - k + t) (by omega) (by omega), hag (a0 k + t) (by omega) (by omega)] at hne
        dsimp only [halfInput] at hne
        simp only [hnp1, hnp2, ↓reduceIte] at hne
        simp at hne
      have hz1 : blockFailed (a1 k) k (a1 k) α = false := by
        rw [Bool.eq_false_iff]; intro hm
        simp only [blockFailed, List.any_eq_true, List.mem_range] at hm
        rcases hm with ⟨t, _, hne⟩
        split_ifs at hne with h1 h2
        omega
      have hz2 : blockFailed (a2 k) k (a1 k) α = false := by
        rw [Bool.eq_false_iff]; intro hm
        simp only [blockFailed, List.any_eq_true, List.mem_range] at hm
        rcases hm with ⟨t, _, hne⟩
        split_ifs at hne with h1 h2
        omega
      unfold specFail; rw [hz0, hz1, hz2]; rfl
  have hst : specState k d α = s := by
    have hzc : classifyDepth k d = .zBlock d 0 := by
      rcases hd with rfl | rfl
      · simpa using classifyDepth_z0 hk (Nat.le_refl _) (by omega)
      · simpa using classifyDepth_z1 hk (Nat.le_refl _) (by omega)
    unfold specState; rw [hzc]; dsimp only; rw [Nat.add_zero, Nat.sub_zero]
    refine bitSum_of_shifted_digits α k (d - k) s hs_lt
      (by rcases hd with rfl | rfl <;> omega) (fun t ht => ?_)
    have hlt1 : d - k + t < d := by omega
    have hlt2 : d - k + t < 2 ^ k := by rcases hd with rfl | rfl <;> omega
    dsimp only [α]
    rw [hag (d - k + t) hlt1 hlt2]
    have hrng : d - k ≤ d - k + t ∧ d - k + t < d := ⟨by omega, by omega⟩
    dsimp only [halfInput]
    simp only [hrng.1, hrng.2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hwalk, hsf, hst]; rfl

/-- Walking `quasiFk k` to depth `a0 k` on `halfInput k (a0 k) i` reaches `nHalf k i`. -/
theorem walkQ_halfInput_eq_nHalf {k i : Nat} (hk : 7 ≤ k) (hi_lt : i < 2 ^ k)
    (x : Fin (2 ^ k) → Bool)
    (hag : ∀ p : Nat, p < a0 k → (h : p < 2 ^ k) → x ⟨p, h⟩ = halfInput k (a0 k) i ⟨p, h⟩) :
    walkQ (quasiFk k) (a0 k) (fun t : Fin (a0 k) =>
      x ⟨t.val, by have := fk_intervals_ok hk; have := t.isLt; omega⟩) = nHalf k i :=
  walkQ_halfInput_eq_passIdx hk (Or.inl rfl) hi_lt x hag

/-- Helper: distinct natural numbers `< 2 ^ k` differ at some binary bit `< k`. -/
theorem exists_diff_bit_lt :
    ∀ (m a b : Nat), a < 2 ^ m → b < 2 ^ m → a ≠ b →
      ∃ t < m, decide ((a / 2 ^ t) % 2 = 1) ≠ decide ((b / 2 ^ t) % 2 = 1)
  | 0, a, b, ha, hb, hne => by omega
  | m + 1, a, b, ha, hb, hne => by
    by_cases h0 : decide (a % 2 = 1) = decide (b % 2 = 1)
    · have hm_eq : a % 2 = b % 2 := by
        by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;> simp_all
      have hdiv_ne : a / 2 ≠ b / 2 := by omega
      have ha' : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
      obtain ⟨t, ht, hbit⟩ := exists_diff_bit_lt m (a / 2) (b / 2) ha' hb' hdiv_ne
      refine ⟨t + 1, Nat.succ_lt_succ ht, ?_⟩
      have hpa : a / 2 ^ (t + 1) = (a / 2) / 2 ^ t := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      have hpb : b / 2 ^ (t + 1) = (b / 2) / 2 ^ t := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hpa, hpb]
      exact hbit
    · exact ⟨0, Nat.zero_lt_succ m, by simpa using h0⟩

/-- Helper: `walkSteps (quasiFk k).nodes (passIdx k d s) (2 ^ l) m` equals `walkQ` on the
patched prefix at depth `d + 2 ^ l`. -/
theorem walkSteps_passIdx_eq_walkQ {k d l s : Nat} (hk : 7 ≤ k)
    (hd : d = a0 k ∨ d = a1 k) (hs_lt : s < 2 ^ k) (hle : d + 2 ^ l ≤ 2 ^ k)
    (m : Fin (2 ^ l) → Bool) :
    let β : Fin (d + 2 ^ l) → Bool := fun p =>
      if h : p.val < d then halfInput k d s ⟨p.val, by
        have := fk_intervals_ok hk; rcases hd with rfl | rfl <;> omega⟩
      else m ⟨p.val - d, by have := p.isLt; omega⟩
    walkSteps (quasiFk k).nodes (passIdx k d s) (2 ^ l) m =
      walkQ (quasiFk k) (d + 2 ^ l) β := by
  intro β
  have hqr := quasiFk_isQuasiReduced hk
  have hw := walkQ_halfInput_eq_passIdx hk hd hs_lt (halfInput k d s) (fun _ _ _ => rfl)
  rw [← hw]
  simpa [β] using walkSteps_walkQ hqr
    (fun t : Fin d => halfInput k d s ⟨t.val, by
      have := fk_intervals_ok hk; have := t.isLt; rcases hd with rfl | rfl <;> omega⟩)
    (2 ^ l) hle m

/-- Helper: `walkSteps (quasiFk k).nodes (nHalf k i) (2 ^ l) m` equals `walkQ` on the patched
prefix at depth `a0 k + 2 ^ l`. -/
theorem walkSteps_nHalf_eq_walkQ {k l i : Nat} (hk : 7 ≤ k) (hlk : l < k) (hi_lt : i < 2 ^ k)
    (m : Fin (2 ^ l) → Bool) :
    let hle : a0 k + 2 ^ l ≤ 2 ^ k := by
      have hp : 2 ^ l ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
          _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ]; ring
      unfold a0; omega
    let β : Fin (a0 k + 2 ^ l) → Bool := fun p =>
      if h : p.val < a0 k then halfInput k (a0 k) i ⟨p.val, by omega⟩
      else m ⟨p.val - a0 k, by have := p.isLt; omega⟩
    walkSteps (quasiFk k).nodes (nHalf k i) (2 ^ l) m = walkQ (quasiFk k) (a0 k + 2 ^ l) β := by
  intro hle β
  exact walkSteps_passIdx_eq_walkQ hk (Or.inl rfl) hi_lt hle m

/-- Lemma 6.2 (Injectivity on `N_half`): for `7 ≤ k`, `Nat.clog 2 k ≤ l < k` (`k ≤ 2 ^ l`),
`Φ(n_{half, i}, l) ≠ Φ(n_{half, j}, l)` whenever `i ≠ j` (`i, j < 2 ^ k`). -/
theorem lemma62_phi_inj {k l : Nat} (hk : 7 ≤ k) (hkl : k ≤ 2 ^ l) (hlk : l < k)
    {i j : Nat} (hi_lt : i < 2 ^ k) (hj_lt : j < 2 ^ k) (hij : i ≠ j) :
    phi (Equiv.refl (Fin (2 ^ k))) (quasiFk k) (foldCFLOBDD (fk k)) (nHalf k i) l ≠
      phi (Equiv.refl (Fin (2 ^ k))) (quasiFk k) (foldCFLOBDD (fk k)) (nHalf k j) l := by
  classical
  have hk_not : ¬ k < 7 := by omega
  have hi := fk_intervals_ok hk
  have hqr := quasiFk_isQuasiReduced hk
  have hfc := foldCFLOBDD_spec (fk k)
  have heq : ∀ x, evalOBDD (quasiFk k) x =
      evalWithOrder (Equiv.refl (Fin (2 ^ k))) (foldCFLOBDD (fk k)) x := by
    intro x
    rw [quasiFk_eval hk x]
    unfold evalWithOrder
    simpa using (hfc.2 x).symm
  have hle_sum : a0 k + 2 ^ l ≤ 2 ^ k := by
    have hp : 2 ^ l ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ]; ring
    unfold a0; omega
  have hns_i := nHalf_inNS hk hlk hi_lt
  have hns_j := nHalf_inNS hk hlk hj_lt
  intro hphi_eq
  have hsim_i := (phi_spec hqr hfc.1 hns_i).1
  have hsim_j := (phi_spec hqr hfc.1 hns_j).1
  rw [hphi_eq] at hsim_i
  have hequiv := lemma45_equiv hqr hfc.1 heq hsim_i
  have hequiv_j := lemma45_equiv hqr hfc.1 heq hsim_j
  have hws : ∀ m₁ m₂ : Fin (2 ^ l) → Bool,
      walkSteps (quasiFk k).nodes (nHalf k i) (2 ^ l) m₁ =
        walkSteps (quasiFk k).nodes (nHalf k i) (2 ^ l) m₂ ↔
      walkSteps (quasiFk k).nodes (nHalf k j) (2 ^ l) m₁ =
        walkSteps (quasiFk k).nodes (nHalf k j) (2 ^ l) m₂ := by
    intro m₁ m₂; rw [hequiv m₁ m₂, ← hequiv_j m₁ m₂]
  obtain ⟨t₀, ht₀, hdiff0⟩ := exists_diff_bit_lt k i j hi_lt hj_lt hij
  let t₁ : Nat := if t₀ = 0 then 1 else 0
  have ht₁ : t₁ < k := by dsimp only [t₁]; split_ifs <;> omega
  have ht_ne : t₁ ≠ t₀ := by dsimp only [t₁]; split_ifs <;> omega
  let m₁ : Fin (2 ^ l) → Bool := fun p =>
    if p.val < k then decide ((i / 2 ^ p.val) % 2 = 1) else false
  let m₂ : Fin (2 ^ l) → Bool := fun p =>
    if p.val = t₁ then !decide ((i / 2 ^ t₁) % 2 = 1)
    else if p.val < k then decide ((i / 2 ^ p.val) % 2 = 1) else false
  let extA : Nat → (Fin (2 ^ l) → Bool) → (Fin (a0 k + 2 ^ l) → Bool) := fun s m p =>
    if h : p.val < a0 k then halfInput k (a0 k) s ⟨p.val, by omega⟩
    else m ⟨p.val - a0 k, by have := p.isLt; omega⟩
  have hsf_i1 : specFail k (a0 k + 2 ^ l) (extA i m₁) = false := by
    have hzero : ∀ a, (a = a0 k ∨ a = a1 k ∨ a = a2 k) →
        ∀ t < k, ∀ (h1 : a - k + t < a0 k + 2 ^ l) (h2 : a + t < a0 k + 2 ^ l),
          extA i m₁ ⟨a - k + t, h1⟩ = extA i m₁ ⟨a + t, h2⟩ := by
      intro a ha t ht h1 h2
      rcases ha with rfl | rfl | rfl
      · have hp1 : a0 k - k + t < a0 k := by omega
        have hp2 : ¬ a0 k + t < a0 k := by omega
        have hrng : a0 k - k ≤ a0 k - k + t ∧ a0 k - k + t < a0 k := ⟨by omega, by omega⟩
        dsimp only [extA, halfInput, m₁]
        simp only [hp1, hp2, ↓reduceDIte, hrng.1, and_self, ↓reduceIte, ht,
          Nat.add_sub_cancel_left]
      · have hnp1 : ¬ a1 k - k + t < a0 k := by omega
        have hnp2 : ¬ a1 k + t < a0 k := by omega
        have hge1 : ¬ a1 k - k + t - a0 k < k := by omega
        have hge2 : ¬ a1 k + t - a0 k < k := by omega
        dsimp only [extA, m₁]
        simp only [hnp1, hnp2, ↓reduceDIte, hge1, hge2, ↓reduceIte]
      · have hnp1 : ¬ a2 k - k + t < a0 k := by omega
        have hnp2 : ¬ a2 k + t < a0 k := by omega
        have hge1 : ¬ a2 k - k + t - a0 k < k := by omega
        have hge2 : ¬ a2 k + t - a0 k < k := by omega
        dsimp only [extA, m₁]
        simp only [hnp1, hnp2, ↓reduceDIte, hge1, hge2, ↓reduceIte]
    have hblk : ∀ a, (a = a0 k ∨ a = a1 k ∨ a = a2 k) →
        blockFailed a k (a0 k + 2 ^ l) (extA i m₁) = false := by
      intro a ha
      rw [Bool.eq_false_iff]; intro hmem
      simp only [blockFailed, List.any_eq_true, List.mem_range] at hmem
      rcases hmem with ⟨t, ht, hne⟩
      split_ifs at hne with h1 h2
      simp [hzero a ha t ht h1 h2] at hne
    unfold specFail
    rw [hblk (a0 k) (Or.inl rfl), hblk (a1 k) (Or.inr (Or.inl rfl)),
      hblk (a2 k) (Or.inr (Or.inr rfl))]
    rfl
  have hfail_a0 : ∀ (s : Nat) (m : Fin (2 ^ l) → Bool) {t : Nat} (ht : t < k),
      decide ((s / 2 ^ t) % 2 = 1) ≠ m ⟨t, by omega⟩ →
      specFail k (a0 k + 2 ^ l) (extA s m) = true := by
    intro s m t ht hne
    have h1 : a0 k - k + t < a0 k + 2 ^ l := by omega
    have h2 : a0 k + t < a0 k + 2 ^ l := by omega
    have hp1 : a0 k - k + t < a0 k := by omega
    have hp2 : ¬ a0 k + t < a0 k := by omega
    have hrng : a0 k - k ≤ a0 k - k + t ∧ a0 k - k + t < a0 k := ⟨by omega, by omega⟩
    have hne_ext : extA s m ⟨a0 k - k + t, h1⟩ ≠ extA s m ⟨a0 k + t, h2⟩ := by
      dsimp only [extA, halfInput]
      simp only [hp1, hp2, ↓reduceDIte, hrng.1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      exact hne
    unfold specFail blockFailed
    rw [Bool.or_eq_true, Bool.or_eq_true]
    exact Or.inl (Or.inl (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [h1, h2, hne_ext]⟩))
  have hsf_i2 : specFail k (a0 k + 2 ^ l) (extA i m₂) = true := by
    refine hfail_a0 i m₂ ht₁ ?_
    dsimp only [m₂]
    split_ifs with h
    · cases decide ((i / 2 ^ t₁) % 2 = 1) <;> decide
    · exact absurd rfl h
  have hsf_j1 : specFail k (a0 k + 2 ^ l) (extA j m₁) = true := by
    refine hfail_a0 j m₁ ht₀ ?_
    dsimp only [m₁]; simp only [ht₀, ↓reduceIte]; exact hdiff0.symm
  have hsf_j2 : specFail k (a0 k + 2 ^ l) (extA j m₂) = true := by
    refine hfail_a0 j m₂ ht₀ ?_
    have hne01 : t₀ ≠ t₁ := ht_ne.symm
    dsimp only [m₂]; simp only [hne01, ht₀, ↓reduceIte]; exact hdiff0.symm
  have hstep_j :
      walkSteps (quasiFk k).nodes (nHalf k j) (2 ^ l) m₁ =
        walkSteps (quasiFk k).nodes (nHalf k j) (2 ^ l) m₂ := by
    rw [walkSteps_nHalf_eq_walkQ hk hlk hj_lt m₁, walkSteps_nHalf_eq_walkQ hk hlk hj_lt m₂]
    simp only [quasiFk, hk_not, ↓reduceIte]
    rw [walkQ_quasiFkRaw hk (a0 k + 2 ^ l) hle_sum (extA j m₁),
      walkQ_quasiFkRaw hk (a0 k + 2 ^ l) hle_sum (extA j m₂), hsf_j1, hsf_j2]
    rfl
  have hstep_i :
      walkSteps (quasiFk k).nodes (nHalf k i) (2 ^ l) m₁ ≠
        walkSteps (quasiFk k).nodes (nHalf k i) (2 ^ l) m₂ := by
    rw [walkSteps_nHalf_eq_walkQ hk hlk hi_lt m₁, walkSteps_nHalf_eq_walkQ hk hlk hi_lt m₂]
    simp only [quasiFk, hk_not, ↓reduceIte]
    rw [walkQ_quasiFkRaw hk (a0 k + 2 ^ l) hle_sum (extA i m₁),
      walkQ_quasiFkRaw hk (a0 k + 2 ^ l) hle_sum (extA i m₂), hsf_i1, hsf_i2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hfp
    unfold failIdx passIdx at hfp
    have hpos : a0 k < a0 k + 2 ^ l := Nat.lt_add_of_pos_right (Nat.two_pow_pos l)
    simp only [hpos, ↓reduceIte] at hfp
    omega
  exact hstep_i ((hws m₁ m₂).mpr hstep_j)

/-- Helper: descending `reachProtoAt` from `l + 1` to `l` at offset `j + 2 ^ l` extracts the
exact B-callee `bConns[evalProto l a sub]` when landing on `.node m e a aRet bConns`. -/
theorem reachProtoAt_bCallee_eq :
    ∀ (k : Nat) (p : MockProto) (l j : Nat) (x : Fin (2 ^ k) → Bool)
      (m e : Nat) (a : MockProto) (aRet : List Nat) (bConns : List (MockProto × List Nat)),
      2 ^ (l + 1) ∣ j →
      j < 2 ^ k →
      reachProtoAt k p (l + 1) j x = some (.node m e a aRet bConns) →
      ∀ (hle : j + 2 ^ l ≤ 2 ^ k),
        reachProtoAt k p l (j + 2 ^ l) x =
          (bConns[evalProto l a (fun t : Fin (2 ^ l) => x ⟨j + t.val, by omega⟩)]?).map Prod.fst
  | 0, p, l, j, x, m, e, a, aRet, bConns, _, _, hr, _ => by
    have hle := reachProtoAt_le 0 p (l + 1) j x (.node m e a aRet bConns) hr
    omega
  | k + 1, p, l, j, x, m, e, a, aRet, bConns, hdvd, hjk, hr, hle => by
    by_cases hkl : l + 1 = k + 1
    · have hkl' : l = k := by omega
      subst hkl'
      have hj0 : j = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq] at hjk
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · simp [hq]
        · have : 2 ^ (l + 1) ≤ 2 ^ (l + 1) * q := Nat.le_mul_of_pos_right _ hqp
          omega
      subst hj0
      rw [reachProtoAt.eq_def] at hr
      dsimp only at hr
      simp only [↓reduceIte] at hr
      simp only [Option.some.injEq] at hr
      subst hr
      rw [reachProtoAt.eq_def]
      dsimp only
      have hne : ¬ l + 1 = l := by omega
      have hnot_lt : ¬ (0 + 2 ^ l < 2 ^ l) := by omega
      simp only [hne, ↓reduceIte, hnot_lt]
      have harg : (fun t : Fin (2 ^ l) => x ⟨0 + t.val, by omega⟩) = leftHalf x := by
        funext t
        simp [leftHalf]
      rw [harg]
      cases hget : bConns[evalProto l a (leftHalf x)]? with
      | none => rfl
      | some c =>
        dsimp only [Option.map]
        rw [reachProtoAt.eq_def]
        dsimp only
        simp
    · rw [reachProtoAt.eq_def] at hr
      dsimp only at hr
      have hne1 : ¬ k + 1 = l + 1 := Ne.symm hkl
      simp only [hne1, ↓reduceIte] at hr
      have hlk_le := reachProtoAt_le (k + 1) p (l + 1) j x (.node m e a aRet bConns)
        (by rw [reachProtoAt.eq_def]; dsimp only; simp only [hne1, ↓reduceIte]; exact hr)
      have hne : ¬ k + 1 = l := by omega
      cases hp : p with
      | dc => rw [hp] at hr; cases hr
      | fork => rw [hp] at hr; cases hr
      | node m' e' a' aRet' bConns' =>
        rw [hp] at hr
        dsimp only at hr
        rw [reachProtoAt.eq_def]
        dsimp only
        simp only [hne, ↓reduceIte]
        by_cases hhalf : j < 2 ^ k
        · have hstep_le : j + 2 ^ (l + 1) ≤ 2 ^ k := add_pow_le_of_dvd (by omega) hhalf hdvd
          have hhalf2 : j + 2 ^ l < 2 ^ k := by
            have := Nat.pow_succ 2 l
            omega
          simp only [hhalf, ↓reduceIte] at hr
          simp only [hhalf2, ↓reduceIte]
          have ih := reachProtoAt_bCallee_eq k a' l j (leftHalf x) m e a aRet bConns
            hdvd hhalf hr (by omega)
          have harg : (fun t : Fin (2 ^ l) => (leftHalf x) ⟨j + t.val, by omega⟩) =
              fun t : Fin (2 ^ l) => x ⟨j + t.val, by omega⟩ := by
            funext t
            simp [leftHalf]
          rw [harg] at ih
          exact ih
        · have hnot2 : ¬ (j + 2 ^ l < 2 ^ k) := by omega
          simp only [hhalf, ↓reduceIte] at hr
          simp only [hnot2, ↓reduceIte]
          cases hget : bConns'[evalProto k a' (leftHalf x)]? with
          | none => rw [hget] at hr; cases hr
          | some c =>
            rw [hget] at hr
            dsimp only at hr
            have hdvd_k : 2 ^ (l + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
            have hdvd' : 2 ^ (l + 1) ∣ j - 2 ^ k := Nat.dvd_sub hdvd hdvd_k
            have hj' : j - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hjk; omega
            have hsub_add : (j - 2 ^ k) + 2 ^ l = j + 2 ^ l - 2 ^ k := by omega
            rw [← hsub_add]
            have ih := reachProtoAt_bCallee_eq k c.1 l (j - 2 ^ k) (rightHalf x)
              m e a aRet bConns hdvd' hj' hr (by omega)
            have harg : (fun t : Fin (2 ^ l) => (rightHalf x) ⟨j - 2 ^ k + t.val, by omega⟩) =
                fun t : Fin (2 ^ l) => x ⟨j + t.val, by omega⟩ := by
              funext t
              unfold rightHalf
              congr 1
              ext
              dsimp only
              omega
            rw [harg] at ih
            exact ih

/-- Step assignment of length `2 ^ l` taking `passIdx k d s` to `passIdx k d' t`. -/
def blockStepAssign (k d d' l s t : Nat) (p : Fin (2 ^ l)) : Bool :=
  if d + p.val < d + k then decide ((s / 2 ^ p.val) % 2 = 1)
  else if d' - k ≤ d + p.val ∧ d + p.val < d' then
    decide ((t / 2 ^ (d + p.val - (d' - k))) % 2 = 1)
  else false

/-- Failing step assignment at offset `0` mismatched against bit `0` of `s`. -/
def blockFailAssign (l s : Nat) (p : Fin (2 ^ l)) : Bool :=
  if p.val = 0 then !decide (s % 2 = 1) else false

/-- `walkSteps` from `passIdx k d s` along `blockStepAssign` lands at `passIdx k d' t`. -/
theorem walkSteps_blockStepAssign {k d d' l s t : Nat} (hk : 7 ≤ k)
    (hd : d = a0 k ∨ d = a1 k) (hd' : d' = a1 k ∨ d' = a2 k)
    (hdd : d + 2 ^ l = d') (hs : s < 2 ^ k) (ht : t < 2 ^ k) :
    walkSteps (quasiFk k).nodes (passIdx k d s) (2 ^ l) (blockStepAssign k d d' l s t) =
      passIdx k d' t := by
  have hk_not : ¬ k < 7 := by omega
  have hi := fk_intervals_ok hk
  have h1p : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hle : d + 2 ^ l ≤ 2 ^ k := by rcases hd' with rfl | rfl <;> omega
  rw [walkSteps_passIdx_eq_walkQ hk hd hs hle (blockStepAssign k d d' l s t)]
  simp only [quasiFk, hk_not, ↓reduceIte]
  let α : Fin (d + 2 ^ l) → Bool := fun p =>
    if h : p.val < d then halfInput k d s ⟨p.val, by rcases hd with rfl | rfl <;> omega⟩
    else blockStepAssign k d d' l s t ⟨p.val - d, by have := p.isLt; omega⟩
  have hwalk := walkQ_quasiFkRaw hk (d + 2 ^ l) hle α
  have hsf : specFail k (d + 2 ^ l) α = false := by
    have hzero : ∀ a, (a = a0 k ∨ a = a1 k ∨ a = a2 k) →
        ∀ q < k, ∀ (h1 : a - k + q < d + 2 ^ l) (h2 : a + q < d + 2 ^ l),
          α ⟨a - k + q, h1⟩ = α ⟨a + q, h2⟩ := by
      intro a ha q hq h1 h2
      rcases ha with rfl | rfl | rfl
      · rcases hd with rfl | rfl
        · have hp1 : a0 k - k + q < a0 k := by omega
          have hp2 : ¬ a0 k + q < a0 k := by omega
          have hrng : a0 k - k ≤ a0 k - k + q ∧ a0 k - k + q < a0 k := ⟨by omega, by omega⟩
          have hq_lt : a0 k + q < a0 k + k := by omega
          dsimp only [α, halfInput, blockStepAssign]
          simp only [hp1, hp2, ↓reduceDIte, hrng.1, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
            hq_lt]
        · have hp1 : a0 k - k + q < a1 k := by omega
          have hp2 : a0 k + q < a1 k := by omega
          have hnp1 : ¬ a1 k - k ≤ a0 k - k + q := by omega
          have hnp2 : ¬ a1 k - k ≤ a0 k + q := by omega
          dsimp only [α, halfInput]
          simp only [hp1, hp2, ↓reduceDIte, hnp1, hnp2, false_and, ↓reduceIte]
      · rcases hd with rfl | rfl
        · rcases hd' with rfl | rfl
          · omega
          · have hp1 : ¬ a1 k - k + q < a0 k := by omega
            have hp2 : ¬ a1 k + q < a0 k := by omega
            have hq1 : ¬ a0 k + (a1 k - k + q - a0 k) < a0 k + k := by omega
            have hq2 : ¬ a0 k + (a1 k + q - a0 k) < a0 k + k := by omega
            have hq3 : ¬ (a2 k - k ≤ a0 k + (a1 k - k + q - a0 k) ∧
                a0 k + (a1 k - k + q - a0 k) < a2 k) := by omega
            have hq4 : ¬ (a2 k - k ≤ a0 k + (a1 k + q - a0 k) ∧
                a0 k + (a1 k + q - a0 k) < a2 k) := by omega
            dsimp only [α, blockStepAssign]
            simp only [hp1, hp2, ↓reduceDIte, hq1, hq2, hq3, hq4, ↓reduceIte]
        · have hp1 : a1 k - k + q < a1 k := by omega
          have hp2 : ¬ a1 k + q < a1 k := by omega
          have hrng : a1 k - k ≤ a1 k - k + q ∧ a1 k - k + q < a1 k := ⟨by omega, by omega⟩
          have hq_lt : a1 k + q < a1 k + k := by omega
          dsimp only [α, halfInput, blockStepAssign]
          simp only [hp1, hp2, ↓reduceDIte, hrng.1, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
            hq_lt]
      · rcases hd' with rfl | rfl <;> omega
    have hblk : ∀ a, (a = a0 k ∨ a = a1 k ∨ a = a2 k) →
        blockFailed a k (d + 2 ^ l) α = false := by
      intro a ha
      rw [Bool.eq_false_iff]; intro hm
      simp only [blockFailed, List.any_eq_true, List.mem_range] at hm
      rcases hm with ⟨q, hq, hne⟩
      split_ifs at hne with h1 h2
      simp [hzero a ha q hq h1 h2] at hne
    unfold specFail
    rw [hblk (a0 k) (Or.inl rfl), hblk (a1 k) (Or.inr (Or.inl rfl)),
      hblk (a2 k) (Or.inr (Or.inr rfl))]
    rfl
  have hst : specState k (d + 2 ^ l) α = t := by
    have hzc : classifyDepth k d' = .zBlock d' 0 := by
      rcases hd' with rfl | rfl
      · simpa using classifyDepth_z1 hk (Nat.le_refl _) (by omega)
      · simpa using classifyDepth_z2 hk (Nat.le_refl _) (by omega)
    have hcd : classifyDepth k (d + 2 ^ l) = .zBlock d' 0 := by rw [hdd]; exact hzc
    unfold specState; rw [hcd]; dsimp only; rw [Nat.add_zero, Nat.sub_zero]
    refine bitSum_of_shifted_digits α k (d' - k) t ht
      (by rcases hd' with rfl | rfl <;> omega) (fun q hq => ?_)
    have hp_ge : ¬ d' - k + q < d := by
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega
    have h1 : ¬ d + (d' - k + q - d) < d + k := by
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega
    have h2 : d' - k ≤ d + (d' - k + q - d) ∧ d + (d' - k + q - d) < d' := by
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega
    have hsub : d + (d' - k + q - d) - (d' - k) = q := by
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega
    dsimp only [α, blockStepAssign]
    simp only [hp_ge, ↓reduceDIte, h1, h2, and_self, ↓reduceIte, hsub]
  rw [hwalk, hsf, hst]
  simp [hdd]

/-- `walkSteps` from `passIdx k d s` along `blockFailAssign l s` lands at `failIdx k d'`. -/
theorem walkSteps_blockFail {k d d' l s : Nat} (hk : 7 ≤ k)
    (hd : d = a0 k ∨ d = a1 k) (hd' : d' = a1 k ∨ d' = a2 k)
    (hdd : d + 2 ^ l = d') (hs : s < 2 ^ k) :
    walkSteps (quasiFk k).nodes (passIdx k d s) (2 ^ l) (blockFailAssign l s) =
      failIdx k d' := by
  have hk_not : ¬ k < 7 := by omega
  have hi := fk_intervals_ok hk
  have h1p : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hle : d + 2 ^ l ≤ 2 ^ k := by rcases hd' with rfl | rfl <;> omega
  rw [walkSteps_passIdx_eq_walkQ hk hd hs hle (blockFailAssign l s)]
  simp only [quasiFk, hk_not, ↓reduceIte]
  let α : Fin (d + 2 ^ l) → Bool := fun p =>
    if h : p.val < d then halfInput k d s ⟨p.val, by rcases hd with rfl | rfl <;> omega⟩
    else blockFailAssign l s ⟨p.val - d, by have := p.isLt; omega⟩
  have hwalk := walkQ_quasiFkRaw hk (d + 2 ^ l) hle α
  have hsf : specFail k (d + 2 ^ l) α = true := by
    have h1 : d - k < d + 2 ^ l := by rcases hd with rfl | rfl <;> omega
    have h2 : d < d + 2 ^ l := by omega
    have hne : α ⟨d - k, h1⟩ ≠ α ⟨d, h2⟩ := by
      have hp1 : d - k < d := by rcases hd with rfl | rfl <;> omega
      have hp2 : ¬ d < d := Nat.lt_irrefl d
      have hrng : d - k ≤ d - k := Nat.le_refl _
      dsimp only [α, halfInput, blockFailAssign]
      simp only [hp1, hp2, ↓reduceDIte, hrng, and_self, ↓reduceIte,
        Nat.sub_self, Nat.pow_zero, Nat.div_one]
      cases decide (s % 2 = 1) <;> decide
    unfold specFail blockFailed
    rw [Bool.or_eq_true, Bool.or_eq_true]
    have hmem : (List.range k).any (fun t =>
        if h1' : d - k + t < d + 2 ^ l then
          if h2' : d + t < d + 2 ^ l then α ⟨d - k + t, h1'⟩ != α ⟨d + t, h2'⟩ else false
        else false) = true :=
      List.any_eq_true.mpr ⟨0, List.mem_range.mpr (by omega), by simp [h1, h2, hne]⟩
    rcases hd with rfl | rfl
    · exact Or.inl (Or.inl hmem)
    · exact Or.inl (Or.inr hmem)
  rw [hwalk, hsf]
  simp [hdd]

/-- Patch-leaf cardinality lower bound `≥ 2 ^ k + 1` between adjacent block depths `d` and `d'`. -/
theorem bddpatchLeaves_block_ge {k d d' l s : Nat} (hk : 7 ≤ k)
    (hd : d = a0 k ∨ d = a1 k) (hd' : d' = a1 k ∨ d' = a2 k)
    (hdd : d + 2 ^ l = d') (hs : s < 2 ^ k) :
    2 ^ k + 1 ≤ (BDDpatchLeaves (quasiFk k) l (passIdx k d s)).card := by
  have hi := fk_intervals_ok hk
  have hsub : insert (failIdx k d')
      ((Finset.range (2 ^ k)).image (fun t => passIdx k d' t)) ⊆
      BDDpatchLeaves (quasiFk k) l (passIdx k d s) := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · rw [← walkSteps_blockFail hk hd hd' hdd hs]
      exact Finset.mem_image.mpr ⟨blockFailAssign l s, Finset.mem_univ _, rfl⟩
    · rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht
      rw [← walkSteps_blockStepAssign hk hd hd' hdd hs ht]
      exact Finset.mem_image.mpr ⟨blockStepAssign k d d' l s t, Finset.mem_univ _, rfl⟩
  have hnotmem : failIdx k d' ∉
      (Finset.range (2 ^ k)).image (fun t => passIdx k d' t) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, hfe⟩
    unfold failIdx passIdx at hfe
    have ha0_lt : a0 k < d' := by rcases hd' with rfl | rfl <;> omega
    simp [ha0_lt] at hfe
    omega
  have hinj_t : Set.InjOn (fun t => passIdx k d' t) (Finset.range (2 ^ k)) := by
    intro t₁ _ t₂ _ hte; unfold passIdx at hte; dsimp only at hte; omega
  calc 2 ^ k + 1
      = ((Finset.range (2 ^ k)).image (fun t => passIdx k d' t)).card + 1 := by
        rw [Finset.card_image_of_injOn hinj_t, Finset.card_range]
    _ = (insert (failIdx k d')
          ((Finset.range (2 ^ k)).image (fun t => passIdx k d' t))).card :=
        (Finset.card_insert_of_notMem hnotmem).symm
    _ ≤ (BDDpatchLeaves (quasiFk k) l (passIdx k d s)).card := Finset.card_le_card hsub

/-- Helper: `k ≤ 2 ^ (k - 2)` and `2 ≤ k - 2` whenever `7 ≤ k`. -/
theorem le_two_pow_sub_two {k : Nat} (hk : 7 ≤ k) : k ≤ 2 ^ (k - 2) := by
  refine Nat.le_induction (by decide) (fun m hm ih => ?_) k hk
  have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- Theorem 6.3 (Simultaneous Tight Cubic Lower Bounds): on `f_k` (`k ≥ 7`), the canonical
CFLOBDD `C = foldCFLOBDD (fk k)` satisfies simultaneous lower bounds matching Theorem 5.1/5.3/5.5
(`Ω(|B| log |B|)` groupings, `Ω(|B|^2)` vertices, `Ω(|B|^3)` edges, where `|B| = (quasiFk k).size ≤ 11 * 2^k`). -/
theorem thm63_tight_cubic_bounds {k : Nat} (hk : 7 ≤ k) :
    let B := quasiFk k
    let C := foldCFLOBDD (fk k)
    (k - Nat.clog 2 k) * 2 ^ k ≤ numGroupings C ∧
    2 ^ k * (2 * 2 ^ k + 3) ≤ numVertices C ∧
    2 ^ k * (2 ^ k * (2 ^ k + 1)) ≤ numEdges C ∧
    B.size ≤ 11 * 2 ^ k ∧
    (k - Nat.clog 2 k) * B.size ≤ 11 * numGroupings C ∧
    2 * B.size ^ 2 ≤ 121 * numVertices C ∧
    B.size ^ 3 ≤ 1331 * numEdges C := by
  intro B C
  have hk_not : ¬ k < 7 := by omega
  have hi := fk_intervals_ok hk
  have hqr := quasiFk_isQuasiReduced hk
  have hfc := foldCFLOBDD_spec (fk k)
  have heq : ∀ x, evalOBDD B x = evalWithOrder (Equiv.refl (Fin (2 ^ k))) C x := by
    intro x; rw [quasiFk_eval hk x]; unfold evalWithOrder; simpa using (hfc.2 x).symm
  have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ]; ring
  have hB_le : B.size ≤ 11 * 2 ^ k := by
    have hfn := (quasiFk_size_footnote11 hk).1
    rw [hfn, hpow2]; unfold a0 at *; omega
  -- Part 1: Groupings lower bound across `l ∈ Ico (clog 2 k) k`.
  have hgrp_l : ∀ l ∈ Finset.Ico (Nat.clog 2 k) k,
      2 ^ k ≤ (collectSubProtos k C.proto l).length := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have hkl : k ≤ 2 ^ l := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hl.1
    let f : Nat → MockProto := fun i => phi (Equiv.refl (Fin (2 ^ k))) B C (nHalf k i) l
    have hinj : Set.InjOn f (Finset.range (2 ^ k)) := by
      intro i hi_m j hj_m hij
      rw [Finset.coe_range, Set.mem_Iio] at hi_m hj_m
      by_contra hne
      exact lemma62_phi_inj hk hkl hl.2 hi_m hj_m hne hij
    have himg : (Finset.range (2 ^ k)).image f ⊆ (collectSubProtos k C.proto l).toFinset := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨i, hi_m, rfl⟩
      rw [Finset.mem_range] at hi_m; rw [List.mem_toFinset]
      exact (phi_spec hqr hfc.1 (nHalf_inNS hk hl.2 hi_m)).2
    calc 2 ^ k
        = (Finset.range (2 ^ k)).card := (Finset.card_range (2 ^ k)).symm
      _ = ((Finset.range (2 ^ k)).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (collectSubProtos k C.proto l).toFinset.card := Finset.card_le_card himg
      _ ≤ (collectSubProtos k C.proto l).length := List.toFinset_card_le _
  have hgrp : (k - Nat.clog 2 k) * 2 ^ k ≤ numGroupings C := by
    have hsub : Finset.Ico (Nat.clog 2 k) k ⊆ Finset.range (k + 1) := by
      intro l hl; rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
    calc (k - Nat.clog 2 k) * 2 ^ k
        = ∑ _l ∈ Finset.Ico (Nat.clog 2 k) k, 2 ^ k := by simp [Finset.sum_const]
      _ ≤ ∑ l ∈ Finset.Ico (Nat.clog 2 k) k, (collectSubProtos k C.proto l).length :=
          Finset.sum_le_sum hgrp_l
      _ ≤ ∑ l ∈ Finset.range (k + 1), (collectSubProtos k C.proto l).length :=
          Finset.sum_le_sum_of_subset hsub
      _ = numGroupings C := rfl
  -- Part 2 & 3: Level `l₀ = k - 2` distinct groupings `g_i` (`i < 2 ^ k`).
  have hl0_lt : k - 2 < k := by omega
  have hkl0 : k ≤ 2 ^ (k - 2) := le_two_pow_sub_two hk
  have hl0_pred : k - 2 = (k - 3) + 1 := by omega
  have ha0_k3 : a0 k + 2 ^ (k - 3) = a1 k := by rw [hi.1]; unfold a1; ring
  have ha0_k2 : a0 k + 2 ^ (k - 2) = a2 k := by
    rw [hi.1, hi.2.1]
    have hp : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      rw [show k - 2 = (k - 3) + 1 by omega, Nat.pow_succ]; ring
    omega
  have ha1_k3 : a1 k + 2 ^ (k - 3) = a2 k := by unfold a1; rw [hi.2.1]; ring
  have hper_g : ∀ i < 2 ^ k,
      let g_i := phi (Equiv.refl (Fin (2 ^ k))) B C (nHalf k i) (k - 2)
      protoVertices g_i ≥ 2 * 2 ^ k + 3 ∧ protoEdges g_i ≥ 2 ^ k * (2 ^ k + 1) := by
    intro i hi_lt g_i
    have hns_i := nHalf_inNS hk hl0_lt hi_lt
    have hsim_i := (phi_spec hqr hfc.1 hns_i).1
    obtain ⟨_x_i, _, hreach_i⟩ := hsim_i.2.2.2.2
    have hv_i := (valid_of_reachProtoAt hfc.1.1 _ hreach_i).1
    change IsProtoCFLOBDD (k - 2) g_i at hv_i
    change SimRel (Equiv.refl (Fin (2 ^ k))) B C (k - 2) g_i (nHalf k i) at hsim_i
    cases hg : g_i with
    | dc => rw [hg, hl0_pred] at hv_i; exact False.elim hv_i
    | fork => rw [hg, hl0_pred] at hv_i; exact False.elim hv_i
    | node m_i e_i a_i aRet_i bConns_i =>
      rw [hg] at hv_i hsim_i
      rw [hl0_pred] at hv_i
      have he_ge : 2 ^ k + 1 ≤ e_i := by
        have hlem := lemma47_vertex_eq hqr hfc.1 heq hsim_i
        change (BDDpatchLeaves B (k - 2) (nHalf k i)).card = e_i at hlem
        rw [← hlem]
        exact bddpatchLeaves_block_ge hk (Or.inl rfl) (Or.inr rfl) ha0_k2 hi_lt
      let p_pass := blockStepAssign k (a0 k) (a1 k) (k - 3) i
      have hp_walk : ∀ s < 2 ^ k,
          walkSteps B.nodes (nHalf k i) (2 ^ (k - 3)) (p_pass s) = passIdx k (a1 k) s :=
        fun s hs => walkSteps_blockStepAssign hk (Or.inl rfl) (Or.inl rfl) ha0_k3 hi_lt hs
      have hsim_a : SimRel (Equiv.refl (Fin (2 ^ k))) B C (k - 3) a_i (nHalf k i) := by
        rcases hsim_i with ⟨_, hu, hrk, hdvd, x0, hx0, hreach0⟩
        have hreach_pred := reachProtoAt_pred_aCallee k C.proto (k - 3)
          (idxRank (Equiv.refl (Fin (2 ^ k))) B.nodes (nHalf k i)) x0 m_i e_i a_i aRet_i bConns_i
          (by rw [← hl0_pred]; exact hreach0)
        have hdvd_pred : 2 ^ (k - 3) ∣ idxRank (Equiv.refl (Fin (2 ^ k))) B.nodes (nHalf k i) :=
          Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
        exact ⟨by omega, hu, hrk, hdvd_pred, x0, hx0, hreach_pred⟩
      have hm_eq : m_i = a_i.numExits := hv_i.2.2.2.1
      let midOf : Nat → Nat := fun s => evalProto (k - 3) a_i (p_pass s)
      have hmid_lt : ∀ s < 2 ^ k, midOf s < m_i := fun s _ => by
        rw [hm_eq]; exact evalProto_lt hv_i.1 (p_pass s)
      have hmid_inj : Set.InjOn midOf (Finset.range (2 ^ k)) := by
        intro s₁ hs₁ s₂ hs₂ hmeq
        rw [Finset.coe_range, Set.mem_Iio] at hs₁ hs₂
        have heq_ws := (lemma45_equiv hqr hfc.1 heq hsim_a (p_pass s₁) (p_pass s₂)).mpr hmeq
        rw [hp_walk s₁ hs₁, hp_walk s₂ hs₂] at heq_ws
        unfold passIdx at heq_ws
        omega
      let p_fail := blockFailAssign (k - 3) i
      have hp_fail : walkSteps B.nodes (nHalf k i) (2 ^ (k - 3)) p_fail = failIdx k (a1 k) :=
        walkSteps_blockFail hk (Or.inl rfl) (Or.inl rfl) ha0_k3 hi_lt
      let midFail := evalProto (k - 3) a_i p_fail
      have hmidFail_notmem : midFail ∉ (Finset.range (2 ^ k)).image midOf := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨s, hs, hEq⟩
        rw [Finset.mem_range] at hs
        have heq_ws := (lemma45_equiv hqr hfc.1 heq hsim_a p_fail (p_pass s)).mpr hEq.symm
        rw [hp_fail, hp_walk s hs] at heq_ws
        unfold failIdx passIdx at heq_ws
        have : a0 k < a1 k := by omega
        simp [this] at heq_ws; omega
      have hm_ge : 2 ^ k + 1 ≤ m_i := by
        have hsub : insert midFail ((Finset.range (2 ^ k)).image midOf) ⊆ Finset.range m_i := by
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · rw [Finset.mem_range, hm_eq]; exact evalProto_lt hv_i.1 p_fail
          · rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
            exact Finset.mem_range.mpr (hmid_lt s (Finset.mem_range.mp hs))
        calc 2 ^ k + 1
            = ((Finset.range (2 ^ k)).image midOf).card + 1 := by
              rw [Finset.card_image_of_injOn hmid_inj, Finset.card_range]
          _ = (insert midFail ((Finset.range (2 ^ k)).image midOf)).card :=
              (Finset.card_insert_of_notMem hmidFail_notmem).symm
          _ ≤ (Finset.range m_i).card := Finset.card_le_card hsub
          _ = m_i := Finset.card_range m_i
      have hscan := scanBConns_spec bConns_i 0 e_i hv_i.2.2.2.2.2.2.1
      have hlen_bConns : bConns_i.length = m_i := hv_i.2.2.2.2.2.1
      have hb_len_ge : ∀ s < 2 ^ k, ∀ (hmid : midOf s < bConns_i.length),
          2 ^ k + 1 ≤ bConns_i[midOf s].2.length := by
        intro s hs hmid
        let x_s : Fin (2 ^ k) → Bool := fun p =>
          if h1 : p.val < a0 k then halfInput k (a0 k) i ⟨p.val, by omega⟩
          else if h2 : p.val < a1 k then (p_pass s) ⟨p.val - a0 k, by omega⟩
          else false
        have hw_s0 : walkQ B (a0 k) (fun t : Fin (a0 k) => x_s ⟨t.val, by omega⟩) = nHalf k i :=
          walkQ_halfInput_eq_nHalf hk hi_lt x_s (fun p hp _ => by simp [x_s, hp])
        have hdvd_l0 : 2 ^ (k - 2) ∣ a0 k := by unfold a0; exact Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨g_s, hreach_s, _⟩ := reachProtoAt_isSome hfc.1.1 (by omega : k - 2 ≤ k)
          (by omega : a0 k < 2 ^ k) hdvd_l0 x_s
        have hrk_i : idxRank (Equiv.refl (Fin (2 ^ k))) B.nodes (nHalf k i) = a0 k := by
          simpa [B, quasiFk, hk_not, nHalf] using
            quasiFkRaw_idxRank_pass hk (by omega : a0 k ≤ 2 ^ k) (by
              have hzc := classifyDepth_z0 hk (Nat.le_refl _) (by omega : a0 k < a0 k + k)
              simpa [passWidth, hzc] using hi_lt)
        have hsim_gs : SimRel (Equiv.refl (Fin (2 ^ k))) B C (k - 2) g_s (nHalf k i) := by
          refine ⟨by omega, hns_i.1, ?_, ?_, x_s, ?_, ?_⟩
          · rw [hrk_i]; omega
          · rw [hrk_i]; exact hdvd_l0
          · have hcast : ∀ (r : Nat) (hr : r = a0 k),
                nHalf k i = walkQ B r (fun t : Fin r => x_s ⟨t.val, by
                  have := ZhiR24CanonicityAndQuasiOBDD.idxRank_le (Equiv.refl (Fin (2 ^ k)))
                    B.nodes (nHalf k i)
                  omega⟩) := fun r hr => by subst hr; exact hw_s0.symm
            exact hcast _ hrk_i
          · rw [hrk_i]; exact hreach_s
        have hgs_eq : g_s = .node m_i e_i a_i aRet_i bConns_i := by
          rw [← hg]; exact (phi_eq_of_simRel hqr hfc.1 heq hsim_gs).symm
        rw [hgs_eq, hl0_pred] at hreach_s
        have hb_reach := reachProtoAt_bCallee_eq k C.proto (k - 3) (a0 k) x_s
          m_i e_i a_i aRet_i bConns_i (by rw [← hl0_pred]; exact hdvd_l0)
          (by omega : a0 k < 2 ^ k) hreach_s (by omega)
        have hx_sub : (fun t : Fin (2 ^ (k - 3)) => x_s ⟨a0 k + t.val, by omega⟩) = p_pass s := by
          funext t
          have h1 : ¬ a0 k + t.val < a0 k := by omega
          have h2 : a0 k + t.val < a1 k := by have := t.isLt; omega
          simp [x_s, h1, h2]
        rw [hx_sub] at hb_reach
        have hget : bConns_i[midOf s]? = some bConns_i[midOf s] :=
          List.getElem?_eq_getElem hmid
        rw [ha0_k3, hget] at hb_reach
        dsimp only [Option.map] at hb_reach
        have hw_a1 : walkQ B (a1 k) (fun t : Fin (a1 k) => x_s ⟨t.val, by omega⟩) =
            passIdx k (a1 k) s := by
          have h1 : walkQ B (a0 k + 2 ^ (k - 3)) (fun t : Fin (a0 k + 2 ^ (k - 3)) =>
              if h : t.val < a0 k then halfInput k (a0 k) i ⟨t.val, by omega⟩
              else (p_pass s) ⟨t.val - a0 k, by have := t.isLt; omega⟩) =
              passIdx k (a1 k) s := by
            rw [← walkSteps_nHalf_eq_walkQ hk (by omega : k - 3 < k) hi_lt (p_pass s)]
            exact hp_walk s hs
          have hfx : (fun t : Fin (a1 k) => x_s ⟨t.val, by omega⟩) =
              (fun t : Fin (a1 k) => if h : t.val < a0 k then halfInput k (a0 k) i ⟨t.val, by omega⟩
                else (p_pass s) ⟨t.val - a0 k, by omega⟩) := by
            funext t; by_cases ht1 : t.val < a0 k <;> simp [x_s, ht1, t.isLt]
          have hcast_a1 : ∀ (r : Nat) (hr : r = a0 k + 2 ^ (k - 3)),
              walkQ B r (fun t : Fin r => if h : t.val < a0 k then
                halfInput k (a0 k) i ⟨t.val, by omega⟩
                else (p_pass s) ⟨t.val - a0 k, by omega⟩) = passIdx k (a1 k) s :=
            fun r hr => by subst hr; exact h1
          rw [hfx]
          exact hcast_a1 (a1 k) ha0_k3.symm
        have hw_s_lt : s < passWidth k (a1 k) := by
          have hzc := classifyDepth_z1 hk (Nat.le_refl _) (by omega : a1 k < a1 k + k)
          simpa [passWidth, hzc] using hs
        have hsp_a1 := quasiFkRaw_pass_spec hk (by omega : a1 k ≤ 2 ^ k) hw_s_lt
        have hrk_a1 : idxRank (Equiv.refl (Fin (2 ^ k))) B.nodes (passIdx k (a1 k) s) = a1 k := by
          simpa [B, quasiFk, hk_not] using quasiFkRaw_idxRank_pass hk (by omega : a1 k ≤ 2 ^ k) hw_s_lt
        have hdvd_a1 : 2 ^ (k - 3) ∣ a1 k := by unfold a1; exact Dvd.intro 5 (by ring)
        have hsim_b : SimRel (Equiv.refl (Fin (2 ^ k))) B C (k - 3)
            bConns_i[midOf s].1 (passIdx k (a1 k) s) := by
          refine ⟨by omega, ?_, ?_, ?_, x_s, ?_, ?_⟩
          · simpa [B, quasiFk, hk_not] using hsp_a1.1
          · rw [hrk_a1]; omega
          · rw [hrk_a1]; exact hdvd_a1
          · have hcast : ∀ (r : Nat) (hr : r = a1 k),
                passIdx k (a1 k) s = walkQ B r (fun t : Fin r => x_s ⟨t.val, by
                  have := ZhiR24CanonicityAndQuasiOBDD.idxRank_le (Equiv.refl (Fin (2 ^ k)))
                    B.nodes (passIdx k (a1 k) s)
                  omega⟩) := by
              intro r hr; subst hr; exact hw_a1.symm
            exact hcast _ hrk_a1
          · rw [hrk_a1]; exact hb_reach
        have hret_len : bConns_i[midOf s].2.length = bConns_i[midOf s].1.numExits :=
          (hscan.2.1 (midOf s) hmid).1
        rw [hret_len, ← lemma47_vertex_eq hqr hfc.1 heq hsim_b]
        exact bddpatchLeaves_block_ge hk (Or.inr rfl) (Or.inr rfl) ha1_k3 hs
      have hsum_bConns : 2 ^ k * (2 ^ k + 1) ≤ (bConns_i.map (fun c => c.2.length)).sum := by
        let w : MockProto × List Nat → Nat := fun c => c.2.length
        have hmap : ∀ (L : List (MockProto × List Nat)),
            (L.map w).sum = ∑ idx ∈ Finset.range L.length, (L[idx]?.map w).getD 0 := by
          intro L; induction L with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
            simp [ih, Nat.add_comm]
        rw [hmap bConns_i]
        have hsub : (Finset.range (2 ^ k)).image midOf ⊆ Finset.range bConns_i.length := by
          intro idx hidx
          rcases Finset.mem_image.mp hidx with ⟨s, hs, rfl⟩
          rw [Finset.mem_range] at hs ⊢; rw [hlen_bConns]; exact hmid_lt s hs
        calc 2 ^ k * (2 ^ k + 1)
            = ∑ _idx ∈ (Finset.range (2 ^ k)).image midOf, (2 ^ k + 1) := by
              simp only [Finset.sum_const, Finset.card_image_of_injOn hmid_inj, Finset.card_range,
                smul_eq_mul]
          _ ≤ ∑ idx ∈ (Finset.range (2 ^ k)).image midOf, (bConns_i[idx]?.map w).getD 0 := by
              refine Finset.sum_le_sum fun idx hidx => ?_
              rcases Finset.mem_image.mp hidx with ⟨s, hs, rfl⟩
              rw [Finset.mem_range] at hs
              have hmid : midOf s < bConns_i.length := by rw [hlen_bConns]; exact hmid_lt s hs
              rw [List.getElem?_eq_getElem hmid]; exact hb_len_ge s hs hmid
          _ ≤ ∑ idx ∈ Finset.range bConns_i.length, (bConns_i[idx]?.map w).getD 0 :=
              Finset.sum_le_sum_of_subset hsub
      exact ⟨by simp only [protoVertices]; omega,
        Nat.le_trans hsum_bConns (Nat.le_add_left _ (1 + m_i + m_i))⟩
  have hl0_in_range : k - 2 ∈ Finset.range (k + 1) := by rw [Finset.mem_range]; omega
  let f0 : Nat → MockProto := fun i => phi (Equiv.refl (Fin (2 ^ k))) B C (nHalf k i) (k - 2)
  have hinj0 : Set.InjOn f0 (Finset.range (2 ^ k)) := fun i hi_m j hj_m hij => by
    rw [Finset.coe_range, Set.mem_Iio] at hi_m hj_m
    by_contra hne; exact lemma62_phi_inj hk hkl0 hl0_lt hi_m hj_m hne hij
  have himg0 : (Finset.range (2 ^ k)).image f0 ⊆ (collectSubProtos k C.proto (k - 2)).toFinset := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨i, hi_m, rfl⟩
    rw [List.mem_toFinset]; exact (phi_spec hqr hfc.1 (nHalf_inNS hk hl0_lt (Finset.mem_range.mp hi_m))).2
  have hsum_lvl : ∀ (w : MockProto → Nat) (M : Nat), (∀ i < 2 ^ k, M ≤ w (f0 i)) →
      2 ^ k * M ≤ ((collectSubProtos k C.proto (k - 2)).map w).sum := fun w M hM => by
    calc 2 ^ k * M = ∑ _i ∈ Finset.range (2 ^ k), M := by simp [Finset.sum_const]
      _ ≤ ∑ i ∈ Finset.range (2 ^ k), w (f0 i) :=
          Finset.sum_le_sum fun i hi_m => hM i (Finset.mem_range.mp hi_m)
      _ = ∑ g ∈ (Finset.range (2 ^ k)).image f0, w g :=
          (Finset.sum_image (fun a ha b hb h => hinj0 ha hb h)).symm
      _ ≤ ∑ g ∈ (collectSubProtos k C.proto (k - 2)).toFinset, w g := Finset.sum_le_sum_of_subset himg0
      _ = ((collectSubProtos k C.proto (k - 2)).map w).sum :=
          (list_sum_map_eq_sum_toFinset w _ (collectSubProtos_nodup k C.proto (k - 2))).symm
  have hverts : 2 ^ k * (2 * 2 ^ k + 3) ≤ numVertices C :=
    Nat.le_trans (hsum_lvl protoVertices (2 * 2 ^ k + 3) (fun i hi_m => (hper_g i hi_m).1))
      (Finset.single_le_sum (f := fun l => ((collectSubProtos k C.proto l).map protoVertices).sum)
        (fun _ _ => Nat.zero_le _) hl0_in_range)
  have hedges : 2 ^ k * (2 ^ k * (2 ^ k + 1)) ≤ numEdges C :=
    Nat.le_trans (hsum_lvl protoEdges (2 ^ k * (2 ^ k + 1)) (fun i hi_m => (hper_g i hi_m).2))
      (Finset.single_le_sum (f := fun l => ((collectSubProtos k C.proto l).map protoEdges).sum)
        (fun _ _ => Nat.zero_le _) hl0_in_range)
  have hgrp_B : (k - Nat.clog 2 k) * B.size ≤ 11 * numGroupings C :=
    Nat.le_trans (Nat.mul_le_mul_left _ hB_le)
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 11 hgrp)
  have hverts_B : 2 * B.size ^ 2 ≤ 121 * numVertices C := by
    have hsq : B.size ^ 2 ≤ 121 * (2 ^ k) ^ 2 := by
      calc B.size ^ 2 ≤ (11 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left hB_le 2
        _ = 121 * (2 ^ k) ^ 2 := by ring
    calc 2 * B.size ^ 2 ≤ 2 * (121 * (2 ^ k) ^ 2) := Nat.mul_le_mul_left 2 hsq
      _ = 121 * (2 * (2 ^ k) ^ 2) := by ring
      _ ≤ 121 * numVertices C := Nat.mul_le_mul_left 121 (Nat.le_trans (by nlinarith) hverts)
  have hedges_B : B.size ^ 3 ≤ 1331 * numEdges C := by
    have hcu : B.size ^ 3 ≤ 1331 * (2 ^ k) ^ 3 := by
      calc B.size ^ 3 ≤ (11 * 2 ^ k) ^ 3 := Nat.pow_le_pow_left hB_le 3
        _ = 1331 * (2 ^ k) ^ 3 := by ring
    calc B.size ^ 3 ≤ 1331 * (2 ^ k * (2 ^ k * (2 ^ k + 1))) :=
          Nat.le_trans hcu (Nat.mul_le_mul_left 1331 (by nlinarith))
      _ ≤ 1331 * numEdges C := Nat.mul_le_mul_left 1331 hedges
  exact ⟨hgrp, hverts, hedges, hB_le, hgrp_B, hverts_B, hedges_B⟩

/-- Dimension cast for transporting `OBDD (2 * 2 ^ (k - 1))` across `2 * 2 ^ (k - 1) = 2 ^ k`. -/
def castOBDD {m n : Nat} (h : m = n) (G : OBDD m) : OBDD n := h ▸ G

/-- Permutation cast for transporting variable orderings across `m = n`. -/
def castPerm {m n : Nat} (h : m = n) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) := h ▸ π

/-- Correctness of `castOBDD` and `castPerm` via equality transport. -/
theorem castOBDD_spec {m n : Nat} (h : m = n) (π : Equiv.Perm (Fin m)) (G : OBDD m) :
    WellOrdered π G → WellOrdered (castPerm h π) (castOBDD h G) ∧
    (castOBDD h G).size = G.size ∧
    (∀ y : Fin n → Bool, evalOBDD (castOBDD h G) y = evalOBDD G (fun i => y ⟨i.val, by omega⟩)) := by
  subst h; intro hwo; exact ⟨hwo, rfl, fun _ => rfl⟩

/-- Bridge connecting `Bryant86OrderingSeparationTheorem` and `ZhiR24SeparationTheorems`:
for every `k ≥ 7` with `n = 2 ^ (k - 1)` (`2 * n = 2 ^ k`), `innerProd n` enjoys a linear ROBDD
(`≤ 2 ^ k + 2`) and polynomial CFLOBDD bounds via `cor54_robdd_polynomial_bounds`, requires
super-exponential size `≥ 2 ^ n` under `separatedOrder n`, while `fk k` forces Zhi–Reps' tight
cubic lower bounds `Ω(|B| log |B|)` / `Ω(|B|^2)` / `Ω(|B|^3)`. -/
theorem zhir24_bryant86_bridge {k : Nat} (hk : 7 ≤ k) :
    let n := 2 ^ (k - 1)
    let C_fk := foldCFLOBDD (fk k)
    (∃ (π_ip : Equiv.Perm (Fin (2 ^ k))) (G_ip : OBDD (2 ^ k)) (C_ip : CFLOBDD k Bool),
      WellOrdered π_ip G_ip ∧ IsCFLOBDD C_ip ∧
      (∀ x, evalOBDD G_ip x = evalWithOrder π_ip C_ip x) ∧
      G_ip.size ≤ 2 ^ k + 2 ∧
      numGroupings C_ip ≤ (k + 1) * ((2 ^ k + 1) * (2 ^ k + 2)) ∧
      numVertices C_ip ≤ 3 * ((2 ^ k + 1) * (2 ^ k + 2)) ^ 2 ∧
      numEdges C_ip ≤ 8 * ((2 ^ k + 1) * (2 ^ k + 2)) ^ 3) ∧
    (∀ G_sep : OBDD (2 * n), WellOrdered (separatedOrder n) G_sep →
      (∀ z, evalOBDD G_sep z = innerProd n z) → 2 ^ n ≤ G_sep.size) ∧
    ((quasiFk k).size = 21 * 2 ^ (k - 1) - 6 * k - 8 ∧
      (k - Nat.clog 2 k) * (quasiFk k).size ≤ 11 * numGroupings C_fk ∧
      2 * (quasiFk k).size ^ 2 ≤ 121 * numVertices C_fk ∧
      (quasiFk k).size ^ 3 ≤ 1331 * numEdges C_fk) := by
  intro n C_fk
  have hpow : 2 * n = 2 ^ k := by
    calc 2 * n = 2 ^ ((k - 1) + 1) := by rw [Nat.pow_succ]; ring
      _ = 2 ^ k := congrArg (2 ^ ·) (by omega)
  obtain ⟨G_good, hred_g, hev_g, hsz_g, _⟩ := bryant86_good_order_linear n
  let π_ip := castPerm hpow (interleavedOrder n)
  let G_ip := castOBDD hpow G_good
  have hcast := castOBDD_spec hpow (interleavedOrder n) G_good hred_g.wellOrdered
  let f_ip : (Fin (2 ^ k) → Bool) → Bool := fun y =>
    innerProd n (fun i : Fin (2 * n) => y (π_ip.symm ⟨i.val, by omega⟩))
  let C_ip := foldCFLOBDD f_ip
  have hfc_ip := foldCFLOBDD_spec f_ip
  have heq_ip : ∀ x, evalOBDD G_ip x = evalWithOrder π_ip C_ip x := fun x => by
    rw [hcast.2.2 x, hev_g]; unfold evalWithOrder; rw [hfc_ip.2]
    dsimp only [f_ip]; congr 1; funext i; simp
  have hcor := cor54_robdd_polynomial_bounds hcast.1 hfc_ip.1 heq_ip
  have hG_sz : G_ip.size ≤ 2 ^ k + 2 := by
    calc G_ip.size = G_good.size := hcast.2.1
      _ ≤ 2 * n + 2 := hsz_g
      _ = 2 ^ k + 2 := by rw [hpow]
  have h63 := thm63_tight_cubic_bounds hk
  refine ⟨⟨π_ip, G_ip, C_ip, hcast.1, hfc_ip.1, heq_ip, hG_sz,
    Nat.le_trans hcor.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG_sz)),
    Nat.le_trans hcor.2.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ hG_sz) 2)),
    Nat.le_trans hcor.2.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ hG_sz) 3))⟩,
    fun G_sep hwo hev => bryant86_bad_order_exponential n G_sep hwo hev,
    (quasiFk_size_footnote11 hk).1, h63.2.2.2.2.1, h63.2.2.2.2.2.1, h63.2.2.2.2.2.2⟩

end ZhiR24SeparationTheorems
end PNP
