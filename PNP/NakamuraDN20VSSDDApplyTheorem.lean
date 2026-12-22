/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.NakamuraDN20VSSDDCore

/-!
# Nakamura-Denzumi-Nishino (SEA 2020): VS-SDD Apply, Queries & Transformations

This module formalizes the algorithmic operations of Variable Shift SDDs (VS-SDDs) from
Kengo Nakamura, Shuhei Denzumi, and Masaaki Nishino,
*Variable Shift SDD: A More Succinct Sentential Decision Diagram* (SEA 2020, LIPIcs Vol. 160,
pp. 22:1-22:13; full 21-page version with Appendices A-B), including all algorithmic repairs
identified during formalization:

1. **Section 1 (Repaired `Consistent`, Algorithm 6):** fixes the paper typo `Consistent(q_i)`
   on Line 9 to `Consistent(s_i)` and proves offset-independent exactness plus linear-time
   bottom-up dynamic programming (`vssddConsistentTable`).
2. **Section 2 (Linear Negation `vssddNot`):** proves exact `2 * G.size` negation preserving
   vtree respect, normalization, compression, trimming, light trimming, and the identical
   vtree rule.
3. **Section 3 (Repaired Normalized `Apply`, Algorithm 1, Proposition 14):** fixes the paper
   typo `Apply(p_i, q_j, d + k, op)` on Line 10 to `Bool.and` and proves exactness,
   preservation of normalization and the identical vtree rule, and quadratic `O(|G1| * |G2|)`
   decomposition size.

The companion module `PNP.NakamuraDN20VSSDDQueriesTheorem` builds on these primitives to
formalize trimmed `Apply` (Algorithms 4-5, Lemma 17, Claim 18), offset-free model counting
(Algorithm 2), repaired conditioning (Algorithm 3), and Proposition 15 queries and
transformations.
-/

set_option autoImplicit false

namespace PNP.NakamuraDN20VSSDDApplyTheorem

open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.NakamuraDN20VSSDDCore

/-! ## Section 1: Repaired `Consistent` (Algorithm 6) -/

section Consistent

/-- Repaired Algorithm 6 (`Consistent`): decides whether vertex `idx` in `nodes` represents a
satisfiable Boolean function, checking both prime and sub consistency (`s_i`, not `q_i`). -/
def vssddConsistentAt (nodes : List VSSDDNode) (idx : Nat) : Bool :=
  match nodes[idx]? with
  | none => false
  | some (.const b) => b
  | some (.lit _) => true
  | some (.decomp elems) =>
      elems.any (fun e =>
        (if _hp : e.prime < idx then vssddConsistentAt nodes e.prime else false) &&
        (if _hs : e.sub < idx then vssddConsistentAt nodes e.sub else false))
termination_by idx

/-- Offset-independent consistency check `CO` for a concrete `VSSDD`. -/
def vssddConsistent (G : VSSDD) : Bool :=
  vssddConsistentAt G.nodes G.root

/-- Unfolding lemma for `vssddConsistentAt` on a constant vertex. -/
theorem vssddConsistentAt_const (nodes : List VSSDDNode) {idx : Nat} {b : Bool}
    (h : nodes[idx]? = some (.const b)) :
    vssddConsistentAt nodes idx = b := by
  rw [vssddConsistentAt]; simp [h]

/-- Unfolding lemma for `vssddConsistentAt` on a literal vertex. -/
theorem vssddConsistentAt_lit (nodes : List VSSDDNode) {idx : Nat} {pos : Bool}
    (h : nodes[idx]? = some (.lit pos)) :
    vssddConsistentAt nodes idx = true := by
  rw [vssddConsistentAt]; simp [h]

/-- Helper: congruence for `List.any` over pointwise-equal predicates on VS-SDD element lists. -/
private theorem vssdd_any_congr {alpha : Type} {l : List alpha} {p q : alpha -> Bool}
    (h : forall a, Membership.mem l a -> p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Unfolding lemma for `vssddConsistentAt` on a well-formed decomposition vertex. -/
theorem vssddConsistentAt_decomp {nodes : List VSSDDNode} {idx : Nat} {elems : List VSSDDElem}
    (h : nodes[idx]? = some (.decomp elems))
    (hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx) :
    vssddConsistentAt nodes idx =
      elems.any (fun e => vssddConsistentAt nodes e.prime && vssddConsistentAt nodes e.sub) := by
  rw [vssddConsistentAt]; simp only [h]
  apply vssdd_any_congr
  intro e he
  have hltE := hlt e he
  simp [hltE.1, hltE.2]

/-- Prefix stability: appending vertices after `l1` leaves `vssddConsistentAt` unchanged on `l1`. -/
theorem vssddConsistentAt_append_prefix (l1 l2 : List VSSDDNode) (idx : Nat) (hlt : idx < l1.length) :
    vssddConsistentAt (l1 ++ l2) idx = vssddConsistentAt l1 idx := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    rw [vssddConsistentAt, vssddConsistentAt, List.getElem?_append_left hlt]
    cases hnd : l1[idx]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ | lit _ => rfl
      | decomp elems =>
        apply vssdd_any_congr
        intro e _
        congr 1
        . by_cases hp : e.prime < idx
          . simp only [hp, dite_true]; exact ih e.prime hp (by omega)
          . simp [hp]
        . by_cases hs : e.sub < idx
          . simp only [hs, dite_true]; exact ih e.sub hs (by omega)
          . simp [hs]

/-- One topological step of `vssddConsistentTable`. -/
def vssddConsistentStep (acc : List Bool) (nd : VSSDDNode) : Bool :=
  match nd with
  | .const b => b
  | .lit _ => true
  | .decomp elems => elems.any (fun e => acc.getD e.prime false && acc.getD e.sub false)

/-- Linear-time bottom-up dynamic programming table for Algorithm 6 (`Consistent`), evaluating
every vertex in `nodes` once in topological order. -/
def vssddConsistentTable (nodes : List VSSDDNode) : List Bool :=
  nodes.foldl (fun acc nd => acc ++ [vssddConsistentStep acc nd]) []

/-- Helper: `foldl` prefix step for `vssddConsistentTable`. -/
private theorem vssddConsistentTable_foldl_spec (l1 l2 : List VSSDDNode) (acc : List Bool)
    (hlen : acc.length = l1.length)
    (hacc : forall j, j < l1.length -> acc[j]? = some (vssddConsistentAt (l1 ++ l2) j)) :
    let res := l2.foldl (fun a nd => a ++ [vssddConsistentStep a nd]) acc
    res.length = (l1 ++ l2).length /\
    forall j, j < (l1 ++ l2).length -> res[j]? = some (vssddConsistentAt (l1 ++ l2) j) := by
  induction l2 generalizing l1 acc with
  | nil =>
    simp only [List.append_nil] at hacc
    simp only [List.foldl_nil, List.append_nil]
    exact And.intro hlen hacc
  | cons nd rest ih =>
    simp only [List.foldl_cons]
    have hvalEq : vssddConsistentStep acc nd = vssddConsistentAt ((l1 ++ [nd]) ++ rest) l1.length := by
      have hndAt : ((l1 ++ [nd]) ++ rest)[l1.length]? = some nd := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [vssddConsistentAt, hndAt]
      cases nd with
      | const _ | lit _ => rfl
      | decomp elems =>
        unfold vssddConsistentStep
        apply vssdd_any_congr
        intro e _
        have hget : forall c, acc.getD c false =
            (if _hc : c < l1.length then
              vssddConsistentAt ((l1 ++ [VSSDDNode.decomp elems]) ++ rest) c else false) := by
          intro c
          by_cases hc : c < l1.length
          . have hlookup := hacc c hc
            rw [List.append_assoc]
            simp only [hc, dite_true, List.getD_eq_getElem?_getD, hlookup, Option.getD_some]
            rfl
          . simp only [hc, dite_false, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by omega)]
            rfl
        rw [hget e.prime, hget e.sub]
    have hstep := ih (l1 ++ [nd]) (acc ++ [vssddConsistentStep acc nd]) (by simp [hlen]) (fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < l1.length
      . rw [List.getElem?_append_left (by omega), hacc j hlt, List.append_assoc]
        rfl
      . have hjEq : j = l1.length := by omega
        subst hjEq
        rw [List.getElem?_append_right (by omega), show l1.length - acc.length = 0 by omega]
        simp only [List.getElem?_cons_zero, hvalEq])
    have happ : (l1 ++ [nd]) ++ rest = l1 ++ (nd :: rest) := by simp [List.append_assoc]
    rw [happ] at hstep
    exact hstep

/-- Exactness and `O(|G|)` table length of `vssddConsistentTable`. -/
theorem vssddConsistentTable_spec (nodes : List VSSDDNode) :
    (vssddConsistentTable nodes).length = nodes.length /\
    forall j, j < nodes.length ->
      (vssddConsistentTable nodes)[j]? = some (vssddConsistentAt nodes j) := by
  simpa [vssddConsistentTable] using
    vssddConsistentTable_foldl_spec [] nodes [] rfl (fun _ hj => by cases hj)

/-- **Soundness and Completeness of Repaired Algorithm 6 (`Consistent`):**
at any vertex `idx` respecting valid vtree `v` at offset `k`, `vssddConsistentAt nodes idx = true`
if and only if there exists a satisfying assignment `x` for `(idx, k)` (independent of `k`). -/
theorem vssddConsistentAt_iff_sat {n : Nat} {v : Vtree n} (hv : v.IsValid)
    {nodes : List VSSDDNode} {idx k : Nat} (hresp : VSSDDRespectsAt v nodes idx k) :
    vssddConsistentAt nodes idx = true <->
      exists x : Fin n -> Bool, evalVSSDDAt v nodes x idx k = true := by
  induction idx using Nat.strong_induction_on generalizing k with
  | h idx ih =>
    have hresp' := hresp
    rw [VSSDDRespectsAt] at hresp'
    cases hnd : nodes[idx]? with
    | none => simp [hnd] at hresp'
    | some nd =>
      simp only [hnd] at hresp'
      cases nd with
      | const b =>
        rw [vssddConsistentAt_const _ hnd]
        constructor
        . intro hb; exact Exists.intro (fun _ => false) (by rw [evalVSSDDAt_const _ _ _ hnd, hb])
        . intro hex; cases hex with | intro x hx =>
          rw [evalVSSDDAt_const _ _ _ hnd] at hx; exact hx
      | lit pos =>
        cases hresp' with | intro var hvar =>
        rw [vssddConsistentAt_lit _ hnd]
        constructor
        . intro _; exact Exists.intro (fun _ => pos) (by rw [evalVSSDDAt_lit _ _ _ hnd hvar]; simp)
        . intro _; rfl
      | decomp elems =>
        cases hresp' with | intro l hl => cases hl with | intro r hr =>
        have hku := hr.1; have helems := hr.2.1
        have hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx := fun e he => by
          cases helems e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
        have hvalidLR : (Vtree.node l r).IsValid := (vtreeNodeAtId_subtree hku).isValid hv
        rw [vssddConsistentAt_decomp hnd hlt]
        constructor
        . intro hcons
          rcases List.any_eq_true.1 hcons with hex
          cases hex with | intro e he =>
          have hps := (Bool.and_eq_true _ _).mp he.2
          cases helems e he.1 with | intro hp h1 => cases h1 with | intro hs hch =>
          have hP : exists x1 : Fin n -> Bool,
              evalVSSDDAt v nodes x1 e.prime (k + e.primeDelta) = true /\
              DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.prime (k + e.primeDelta)) l.vars := by
            rcases hch.1 with hbc | hnc
            . cases hbc with | intro b hb =>
              rw [vssddConsistentAt_const _ hb] at hps
              refine Exists.intro (fun _ => false) (And.intro ?_ ?_)
              . rw [evalVSSDDAt_const _ _ _ hb, hps.1]
              . intro x y _; dsimp only; rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
            . cases (ih e.prime hp hnc.2.2).1 hps.1 with | intro x1 hx1 =>
              have hupEq := vtreeNodeAtId_left_desc hku hnc.1 hnc.2.1
              cases (vtreeNodeAtId_isSome_iff l e.primeDelta).2 (And.intro hnc.1 hnc.2.1) with
              | intro up hup =>
                have hupV : vtreeNodeAtId v (k + e.primeDelta) = some up := hupEq.trans hup
                have hdep : DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.prime (k + e.primeDelta)) l.vars :=
                  fun x y hxy => hnc.2.2.dependsOnlyOn hupV x y
                    (fun w hw => hxy w ((vtreeNodeAtId_subtree hup).vars_subset hw))
                exact Exists.intro x1 (And.intro hx1 hdep)
          have hS : exists x2 : Fin n -> Bool,
              evalVSSDDAt v nodes x2 e.sub (k + e.subDelta) = true /\
              DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.sub (k + e.subDelta)) r.vars := by
            rcases hch.2 with hbc | hnc
            . cases hbc with | intro b hb =>
              rw [vssddConsistentAt_const _ hb] at hps
              refine Exists.intro (fun _ => false) (And.intro ?_ ?_)
              . rw [evalVSSDDAt_const _ _ _ hb, hps.2]
              . intro x y _; dsimp only; rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
            . cases (ih e.sub hs hnc.2.2).1 hps.2 with | intro x2 hx2 =>
              have husEq := vtreeNodeAtId_right_desc hku hnc.1 hnc.2.1
              cases (vtreeNodeAtId_isSome_iff r (e.subDelta - vtreeNodeCount l)).2
                (And.intro (by omega) (by omega)) with
              | intro us hus =>
                have husV : vtreeNodeAtId v (k + e.subDelta) = some us := husEq.trans hus
                have hdep : DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.sub (k + e.subDelta)) r.vars :=
                  fun x y hxy => hnc.2.2.dependsOnlyOn husV x y
                    (fun w hw => hxy w ((vtreeNodeAtId_subtree hus).vars_subset hw))
                exact Exists.intro x2 (And.intro hx2 hdep)
          cases hP with | intro x1 hx1 => cases hS with | intro x2 hx2 =>
          let x := spliceAssign l.vars x1 x2
          refine Exists.intro x ?_
          rw [evalVSSDDAt_decomp hnd hlt]
          apply List.any_eq_true.2
          refine Exists.intro e (And.intro he.1 ((Bool.and_eq_true _ _).mpr (And.intro ?_ ?_)))
          . rw [dependsOnlyOn_splice_left hx1.2 x1 x2]; exact hx1.1
          . rw [dependsOnlyOn_splice_right hvalidLR.2.2 hx2.2 x1 x2]; exact hx2.1
        . intro hex
          cases hex with | intro x hx =>
          rw [evalVSSDDAt_decomp hnd hlt] at hx
          cases List.any_eq_true.1 hx with | intro e he =>
          have hps := (Bool.and_eq_true _ _).mp he.2
          cases helems e he.1 with | intro hp h1 => cases h1 with | intro hs hch =>
          apply List.any_eq_true.2
          refine Exists.intro e (And.intro he.1 ((Bool.and_eq_true _ _).mpr (And.intro ?_ ?_)))
          . rcases hch.1 with hbc | hnc
            . cases hbc with | intro b hb =>
              rw [evalVSSDDAt_const _ _ _ hb] at hps
              rw [vssddConsistentAt_const _ hb, hps.1]
            . exact (ih e.prime hp hnc.2.2).2 (Exists.intro x hps.1)
          . rcases hch.2 with hbc | hnc
            . cases hbc with | intro b hb =>
              rw [evalVSSDDAt_const _ _ _ hb] at hps
              rw [vssddConsistentAt_const _ hb, hps.2]
            . exact (ih e.sub hs hnc.2.2).2 (Exists.intro x hps.2)

/-- Top-level consistency theorem (`CO`) for any vtree-respecting `VSSDD`. -/
theorem vssddConsistent_iff_sat {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) :
    vssddConsistent G = true <-> exists x : Fin n -> Bool, evalVSSDD v G x = true :=
  vssddConsistentAt_iff_sat hresp.1 hresp.2.2

end Consistent

/-! ## Section 2: Linear-Size VS-SDD Negation (`not-C`) -/

section Negation

/-- Negates a single VS-SDD node, keeping primes in `[0, offset)` and shifting subs to
`[offset, 2 * offset)` with unchanged differential vtree offsets. -/
def negateVSSDDNode (offset : Nat) : VSSDDNode -> VSSDDNode
  | .const b => .const (!b)
  | .lit pos => .lit (!pos)
  | .decomp elems =>
      .decomp (elems.map fun e => VSSDDElem.mk e.prime e.primeDelta (offset + e.sub) e.subDelta)

/-- **Linear-Size VS-SDD Negation (`not-C`):** keeps original vertices for primes and appends
negated copies for subs, doubling size identically while preserving all structural invariants. -/
def vssddNot (G : VSSDD) : VSSDD :=
  VSSDD.mk (G.nodes ++ G.nodes.map (negateVSSDDNode G.nodes.length))
    (G.nodes.length + G.root) G.offset

/-- `vssddNot` doubles vertex count identically. -/
theorem vssddNot_nodeCount (G : VSSDD) : (vssddNot G).nodeCount = 2 * G.nodeCount := by
  unfold vssddNot VSSDD.nodeCount
  simp only [List.length_append, List.length_map]
  omega

/-- `vssddNot` doubles decomposition size identically. -/
theorem vssddNot_decompSize (G : VSSDD) : (vssddNot G).decompSize = 2 * G.decompSize := by
  have hmapD : ((G.nodes.map (negateVSSDDNode G.nodes.length)).map VSSDDNode.decompSize) =
      G.nodes.map VSSDDNode.decompSize := by
    rw [List.map_map]; apply List.map_congr_left; intro nd _
    cases nd <;> simp [negateVSSDDNode, VSSDDNode.decompSize]
  unfold vssddNot VSSDD.decompSize
  simp only [List.map_append, List.sum_append, hmapD]; omega

/-- `vssddNot` doubles total size identically. -/
theorem vssddNot_size (G : VSSDD) : (vssddNot G).size = 2 * G.size := by
  unfold VSSDD.size
  rw [vssddNot_nodeCount, vssddNot_decompSize]; omega

/-- Helper: in any VS-SDD partition, for each `x` there is a unique index `k0` whose prime holds,
and evaluating `elems.any (fun e => prime(e, x) && g e)` reduces to `g elems[k0]`. -/
theorem vssdd_partition_any_eq_of_prime {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {k : Nat} {elems : List VSSDDElem} (hpart : IsVSSDDPartition v nodes k elems)
    (x : Fin n -> Bool) {k0 : Nat} (hk0 : k0 < elems.length)
    (hp0 : evalVSSDDAt v nodes x elems[k0].prime (k + elems[k0].primeDelta) = true)
    (g : VSSDDElem -> Bool) :
    elems.any (fun e => evalVSSDDAt v nodes x e.prime (k + e.primeDelta) && g e) = g elems[k0] := by
  have huniq : forall j (hj : j < elems.length),
      evalVSSDDAt v nodes x elems[j].prime (k + elems[j].primeDelta) = true -> j = k0 := by
    intro j hj hpj; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    . exact hpart.2.1 (Fin.mk j hj) (Fin.mk k0 hk0) hlt x (And.intro hpj hp0)
    . exact hpart.2.1 (Fin.mk k0 hk0) (Fin.mk j hj) hgt x (And.intro hp0 hpj)
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  . intro hex; cases hex with | intro e he =>
    cases List.getElem_of_mem he.1 with | intro j hj => cases hj with | intro hjLt hjEq =>
    subst hjEq
    have hjeq := huniq j hjLt he.2.1
    subst hjeq; exact he.2.2
  . intro hg
    exact Exists.intro elems[k0] (And.intro (List.getElem_mem hk0) (And.intro hp0 hg))

/-- Helper: negating every sub in a VS-SDD partition negates the entire disjunction. -/
theorem vssdd_partition_any_neg {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {k : Nat} {elems : List VSSDDElem} (hpart : IsVSSDDPartition v nodes k elems)
    (x : Fin n -> Bool) :
    elems.any (fun e =>
      evalVSSDDAt v nodes x e.prime (k + e.primeDelta) &&
      !evalVSSDDAt v nodes x e.sub (k + e.subDelta)) =
      !(elems.any (fun e =>
        evalVSSDDAt v nodes x e.prime (k + e.primeDelta) &&
        evalVSSDDAt v nodes x e.sub (k + e.subDelta))) := by
  cases hpart.2.2 x with | intro e0 he0 =>
  cases List.getElem_of_mem he0.1 with | intro k0 hk0 => cases hk0 with | intro hk0Lt hk0Eq =>
  subst hk0Eq
  rw [vssdd_partition_any_eq_of_prime hpart x hk0Lt he0.2
      (fun e => !evalVSSDDAt v nodes x e.sub (k + e.subDelta)),
    vssdd_partition_any_eq_of_prime hpart x hk0Lt he0.2
      (fun e => evalVSSDDAt v nodes x e.sub (k + e.subDelta))]

/-- Helper: node lookup in the negated second half of `vssddNot G`. -/
private theorem vssddNot_getElem_neg (G : VSSDD) {i : Nat} (hi : i < G.nodes.length) :
    (vssddNot G).nodes[G.nodes.length + i]? = some (negateVSSDDNode G.nodes.length (G.nodes[i]'hi)) := by
  unfold vssddNot
  rw [List.getElem?_append_right (by omega)]
  have hsub : G.nodes.length + i - G.nodes.length = i := by omega
  rw [hsub, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]

/-- Helper: well-formedness of `vssddNot G`. -/
private theorem vssddNot_wellFormed {G : VSSDD} (hwf : G.WellFormed) : (vssddNot G).WellFormed := by
  let N := G.nodes.length
  refine And.intro (by unfold vssddNot; simp; have := hwf.1; omega) (fun i elems hnd e he => ?_)
  by_cases hi : i < N
  . unfold vssddNot at hnd
    rw [List.getElem?_append_left hi] at hnd
    exact hwf.2 i elems hnd e he
  . have hi2 : i < 2 * N := by
      by_contra hge
      have hlen : (vssddNot G).nodes.length = 2 * N := by
        unfold vssddNot; simp [N]; omega
      rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
    have hiEq : i = N + (i - N) := by omega
    rw [hiEq, vssddNot_getElem_neg G (by omega)] at hnd
    cases hnd0 : G.nodes[i - N]'(by omega) with
    | const _ | lit _ => rw [hnd0] at hnd; simp [negateVSSDDNode] at hnd
    | decomp elems0 =>
      rw [hnd0] at hnd; simp only [negateVSSDDNode, Option.some.injEq, VSSDDNode.decomp.injEq] at hnd
      subst hnd
      cases List.mem_map.1 he with | intro e0 he0 =>
      have hlt0 := hwf.2 (i - N) elems0 (by rw [List.getElem?_eq_getElem (by omega), hnd0]) e0 he0.1
      rw [<- he0.2]; dsimp only
      exact And.intro (by omega) (by omega)

/-- Helper: vertex-level evaluation and respect of negated vertices in `vssddNot G`. -/
private theorem vssddNot_neg_eval_and_respects {n : Nat} {v : Vtree n} {G : VSSDD}
    (hwf : G.WellFormed) :
    forall (i : Nat), i < G.nodes.length -> forall k,
      VSSDDRespectsAt v G.nodes i k ->
      VSSDDRespectsAt v (vssddNot G).nodes (G.nodes.length + i) k /\
      forall x : Fin n -> Bool,
        evalVSSDDAt v (vssddNot G).nodes x (G.nodes.length + i) k = !evalVSSDDAt v G.nodes x i k := by
  let N := G.nodes.length
  let ns := (vssddNot G).nodes
  have hwfN := vssddNot_wellFormed hwf
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi k hresp
    have hresp' := hresp; rw [VSSDDRespectsAt] at hresp'
    have hnd : G.nodes[i]? = some (G.nodes[i]'hi) := List.getElem?_eq_getElem hi
    have hneg := vssddNot_getElem_neg G hi
    simp only [hnd] at hresp'
    cases hgi : G.nodes[i]'hi with
    | const b =>
      rw [hgi] at hnd hneg hresp'
      refine And.intro (by rw [VSSDDRespectsAt, hneg]; trivial) (fun x => ?_)
      rw [evalVSSDDAt_const _ _ _ hneg, evalVSSDDAt_const _ _ _ hnd]
    | lit pos =>
      rw [hgi] at hnd hneg hresp'
      cases hresp' with | intro var hvar =>
      refine And.intro (by rw [VSSDDRespectsAt, hneg]; exact Exists.intro var hvar) (fun x => ?_)
      rw [evalVSSDDAt_lit _ _ _ hneg hvar, evalVSSDDAt_lit _ _ _ hnd hvar]
      cases x var <;> cases pos <;> rfl
    | decomp elems =>
      rw [hgi] at hnd hneg hresp'
      simp only [negateVSSDDNode] at hneg
      cases hresp' with | intro l hl => cases hl with | intro r hr =>
      have hku := hr.1; have helems := hr.2.1; have hpart := hr.2.2
      have hlt0 : forall e, Membership.mem elems e -> e.prime < i /\ e.sub < i := fun e he => by
        cases helems e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
      have hpartN : IsVSSDDPartition v ns k
          (elems.map fun e => VSSDDElem.mk e.prime e.primeDelta (N + e.sub) e.subDelta) := by
        have hpeq : forall (e : VSSDDElem) (x : Fin n -> Bool), Membership.mem elems e ->
            evalVSSDDAt v ns x e.prime (k + e.primeDelta) =
              evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta) := fun e x he => by
          have hp := (hlt0 e he).1
          exact evalVSSDDAt_append_prefix v G.nodes _ x e.prime (k + e.primeDelta) (by omega)
        refine And.intro ?_ (And.intro ?_ ?_)
        . intro e' he'
          cases List.mem_map.1 he' with | intro e he =>
          rw [<- he.2]; dsimp only
          cases hpart.1 e he.1 with | intro x hx =>
          exact Exists.intro x (by rw [hpeq e x he.1]; exact hx)
        . intro a b hab x hboth
          have haLt : a.val < elems.length := by have := a.isLt; simp at this; exact this
          have hbLt : b.val < elems.length := by have := b.isLt; simp at this; exact this
          have h1 := hboth.1; have h2 := hboth.2
          simp only [Fin.getElem_fin, List.getElem_map] at h1 h2
          rw [hpeq elems[a.val] x (List.getElem_mem haLt)] at h1
          rw [hpeq elems[b.val] x (List.getElem_mem hbLt)] at h2
          exact hpart.2.1 (Fin.mk a.val haLt) (Fin.mk b.val hbLt) hab x (And.intro h1 h2)
        . intro x
          cases hpart.2.2 x with | intro e he =>
          refine Exists.intro (VSSDDElem.mk e.prime e.primeDelta (N + e.sub) e.subDelta)
            (And.intro (List.mem_map.2 (Exists.intro e (And.intro he.1 rfl))) ?_)
          dsimp only; rw [hpeq e x he.1]; exact he.2
      have hrespN : VSSDDRespectsAt v ns (N + i) k := by
        rw [VSSDDRespectsAt, hneg]
        refine Exists.intro l (Exists.intro r (And.intro hku (And.intro ?_ hpartN)))
        intro e' he'
        cases List.mem_map.1 he' with | intro e he =>
        rw [<- he.2]; dsimp only
        cases helems e he.1 with | intro hp h1 => cases h1 with | intro hs hch =>
        refine Exists.intro (by omega) (Exists.intro (by omega) (And.intro ?_ ?_))
        . rcases hch.1 with hbc | hnc
          . cases hbc with | intro b hb =>
            exact Or.inl (Exists.intro b (by unfold ns vssddNot; rw [List.getElem?_append_left (by omega), hb]))
          . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1 (hnc.2.2.append_prefix (by omega))))
        . rcases hch.2 with hbc | hnc
          . cases hbc with | intro b hb =>
            have hsubNeg := vssddNot_getElem_neg G (by omega : e.sub < G.nodes.length)
            have hgb : G.nodes[e.sub]'(by omega) = .const b := by
              rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb; exact hb
            rw [hgb] at hsubNeg
            exact Or.inl (Exists.intro (!b) hsubNeg)
          . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1 (ih e.sub hs (by omega) _ hnc.2.2).1))
      refine And.intro hrespN (fun x => ?_)
      rw [evalVSSDDAt_decomp hneg (hwfN.2 _ _ hneg), evalVSSDDAt_decomp hnd hlt0]
      rw [List.any_map, <- vssdd_partition_any_neg hpart x]
      apply vssdd_any_congr
      intro e he
      cases helems e he with | intro hp h1 => cases h1 with | intro hs hch =>
      dsimp only [Function.comp_apply]
      have hpeq : evalVSSDDAt v ns x e.prime (k + e.primeDelta) =
          evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta) :=
        evalVSSDDAt_append_prefix v G.nodes _ x e.prime (k + e.primeDelta) (by omega)
      have hseq : evalVSSDDAt v ns x (N + e.sub) (k + e.subDelta) =
          !evalVSSDDAt v G.nodes x e.sub (k + e.subDelta) := by
        rcases hch.2 with hbc | hnc
        . cases hbc with | intro b hb =>
          have hsubNeg := vssddNot_getElem_neg G (by omega : e.sub < G.nodes.length)
          have hgb : G.nodes[e.sub]'(by omega) = .const b := by
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb; exact hb
          rw [hgb] at hsubNeg
          rw [evalVSSDDAt_const _ _ _ hsubNeg, evalVSSDDAt_const _ _ _ hb]
        . exact (ih e.sub hs (by omega) _ hnc.2.2).2 x
      rw [hpeq, hseq]

/-- **Linear Negation Specification (`vssddNot`):** preserves `IsVSSDDRespecting v`, doubles size,
and negates the represented Boolean function pointwise. -/
theorem vssddNot_spec {n : Nat} {v : Vtree n} {G : VSSDD} (hresp : IsVSSDDRespecting v G) :
    IsVSSDDRespecting v (vssddNot G) /\
    (vssddNot G).size = 2 * G.size /\
    forall x : Fin n -> Bool, evalVSSDD v (vssddNot G) x = !evalVSSDD v G x := by
  have hwfN := vssddNot_wellFormed hresp.2.1
  have hmain := vssddNot_neg_eval_and_respects hresp.2.1 G.root hresp.2.1.1 G.offset hresp.2.2
  exact And.intro (And.intro hresp.1 (And.intro hwfN hmain.1))
    (And.intro (vssddNot_size G) hmain.2)

/-- Helper: every reachable `(idx, k)` in `vssddNot G` maps back to a reachable vertex of `G`
at the same offset `k`. -/
private theorem vssddNot_reachable_back {G : VSSDD} (hwf : G.WellFormed) :
    forall {idx k : Nat}, ReachableAt (vssddNot G) idx k ->
      (idx < G.nodes.length /\ ReachableAt G idx k) \/
      (G.nodes.length <= idx /\ idx < 2 * G.nodes.length /\ ReachableAt G (idx - G.nodes.length) k) := by
  let N := G.nodes.length
  intro idx k hr
  induction hr with
  | root =>
    have hlt := hwf.1
    unfold vssddNot; dsimp only
    exact Or.inr (And.intro (by omega) (And.intro (by omega) (by
      have hsub : N + G.root - N = G.root := by omega
      rw [hsub]; exact ReachableAt.root)))
  | @prime idx k elems e _ hnd he hnc ih =>
    rcases ih with hlo | hhi
    . unfold vssddNot at hnd; rw [List.getElem?_append_left hlo.1] at hnd
      have hpLt : e.prime < N := by have := (hwf.2 idx elems hnd e he).1; omega
      have hnc0 : IsNonConstNode G.nodes e.prime := fun b hb =>
        hnc b (by unfold vssddNot; rw [List.getElem?_append_left hpLt, hb])
      exact Or.inl (And.intro hpLt (ReachableAt.prime hlo.2 hnd he hnc0))
    . have hiEq : idx = N + (idx - N) := by omega
      rw [hiEq, vssddNot_getElem_neg G (by omega)] at hnd
      cases hnd0 : G.nodes[idx - N]'(by omega) with
      | const _ | lit _ => rw [hnd0] at hnd; simp [negateVSSDDNode] at hnd
      | decomp elems0 =>
        rw [hnd0] at hnd; simp only [negateVSSDDNode, Option.some.injEq, VSSDDNode.decomp.injEq] at hnd
        subst hnd
        cases List.mem_map.1 he with | intro e0 he0 =>
        have hnd0' : G.nodes[idx - N]? = some (.decomp elems0) := by
          rw [List.getElem?_eq_getElem (by omega), hnd0]
        have hpLt : e0.prime < N := by have := (hwf.2 _ _ hnd0' e0 he0.1).1; omega
        rw [<- he0.2] at hnc; rw [<- he0.2]; dsimp only at hnc; dsimp only
        have hnc0 : IsNonConstNode G.nodes e0.prime := fun b hb =>
          hnc b (by unfold vssddNot; rw [List.getElem?_append_left hpLt, hb])
        exact Or.inl (And.intro hpLt (ReachableAt.prime hhi.2.2 hnd0' he0.1 hnc0))
  | @sub idx k elems e _ hnd he hnc ih =>
    rcases ih with hlo | hhi
    . unfold vssddNot at hnd; rw [List.getElem?_append_left hlo.1] at hnd
      have hsLt : e.sub < N := by have := (hwf.2 idx elems hnd e he).2; omega
      have hnc0 : IsNonConstNode G.nodes e.sub := fun b hb =>
        hnc b (by unfold vssddNot; rw [List.getElem?_append_left hsLt, hb])
      exact Or.inl (And.intro hsLt (ReachableAt.sub hlo.2 hnd he hnc0))
    . have hiEq : idx = N + (idx - N) := by omega
      rw [hiEq, vssddNot_getElem_neg G (by omega)] at hnd
      cases hnd0 : G.nodes[idx - N]'(by omega) with
      | const _ | lit _ => rw [hnd0] at hnd; simp [negateVSSDDNode] at hnd
      | decomp elems0 =>
        rw [hnd0] at hnd; simp only [negateVSSDDNode, Option.some.injEq, VSSDDNode.decomp.injEq] at hnd
        subst hnd
        cases List.mem_map.1 he with | intro e0 he0 =>
        have hnd0' : G.nodes[idx - N]? = some (.decomp elems0) := by
          rw [List.getElem?_eq_getElem (by omega), hnd0]
        have hsLt : e0.sub < N := by have := (hwf.2 _ _ hnd0' e0 he0.1).2; omega
        rw [<- he0.2] at hnc; rw [<- he0.2]; dsimp only at hnc; dsimp only
        have hnc0 : IsNonConstNode G.nodes e0.sub := fun b hb => by
          have hsubNeg := vssddNot_getElem_neg G hsLt
          have hgb : G.nodes[e0.sub]'hsLt = .const b := by
            rw [List.getElem?_eq_getElem hsLt, Option.some.injEq] at hb; exact hb
          rw [hgb] at hsubNeg; exact hnc (!b) hsubNeg
        have hsubEq : N + e0.sub - N = e0.sub := by omega
        exact Or.inr (And.intro (by omega) (And.intro (by omega)
          (by rw [hsubEq]; exact ReachableAt.sub hhi.2.2 hnd0' he0.1 hnc0)))

/-- `vssddNot` preserves normalization (`IsNormalizedVSSDD v`). -/
theorem vssddNot_preserves_normalized {n : Nat} {v : Vtree n} {G : VSSDD}
    (hnorm : IsNormalizedVSSDD v G) :
    IsNormalizedVSSDD v (vssddNot G) := by
  let N := G.nodes.length
  have hwfN := vssddNot_wellFormed hnorm.2.1
  have hprefixNorm : forall i, i < N -> forall k,
      IsNormalizedVSSDDAt v G.nodes i k -> IsNormalizedVSSDDAt v (vssddNot G).nodes i k := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi k hn
      rw [IsNormalizedVSSDDAt] at hn; rw [IsNormalizedVSSDDAt]
      have hnd : (vssddNot G).nodes[i]? = G.nodes[i]? := by
        unfold vssddNot; exact List.getElem?_append_left hi
      rw [hnd]
      cases hgi : G.nodes[i]? with
      | none => simp [hgi] at hn
      | some nd =>
        simp only [hgi] at hn
        cases nd with
        | const _ | lit _ => exact hn
        | decomp elems =>
          cases hn with | intro l hl => cases hl with | intro r hr =>
          have hlt0 : forall e, Membership.mem elems e -> e.prime < i /\ e.sub < i := fun e he => by
            cases hr.2.1 e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
          refine Exists.intro l (Exists.intro r (And.intro hr.1 (And.intro ?_ ?_)))
          . intro e he
            cases hr.2.1 e he with | intro hp h1 => cases h1 with | intro hs hps =>
            refine Exists.intro hp (Exists.intro hs (And.intro ?_ ?_))
            . rcases hps.1 with hbc | hnp
              . cases hbc with | intro b hb =>
                exact Or.inl (Exists.intro b (by unfold vssddNot; rw [List.getElem?_append_left (by omega), hb]))
              . exact Or.inr (And.intro hnp.1 (ih e.prime hp (by omega) _ hnp.2))
            . rcases hps.2 with hbc | hns
              . cases hbc with | intro b hb =>
                exact Or.inl (Exists.intro b (by unfold vssddNot; rw [List.getElem?_append_left (by omega), hb]))
              . exact Or.inr (And.intro hns.1 (ih e.sub hs (by omega) _ hns.2))
          . have hpeq : forall e x, Membership.mem elems e ->
                evalVSSDDAt v (vssddNot G).nodes x e.prime (k + e.primeDelta) =
                  evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta) := fun e x he =>
              evalVSSDDAt_append_prefix v G.nodes _ x e.prime (k + e.primeDelta) (by have := (hlt0 e he).1; omega)
            refine And.intro (fun e he => by
              cases hr.2.2.1 e he with | intro x hx => exact Exists.intro x (by rw [hpeq e x he]; exact hx))
              (And.intro (fun a b hab x hboth =>
                hr.2.2.2.1 a b hab x (And.intro
                  (by rw [<- hpeq elems[a] x (List.getElem_mem a.isLt)]; exact hboth.1)
                  (by rw [<- hpeq elems[b] x (List.getElem_mem b.isLt)]; exact hboth.2)))
                (fun x => by
                  cases hr.2.2.2.2 x with | intro e he =>
                  exact Exists.intro e (And.intro he.1 (by rw [hpeq e x he.1]; exact he.2))))
  have hnegNorm : forall i, i < N -> forall k,
      IsNormalizedVSSDDAt v G.nodes i k -> IsNormalizedVSSDDAt v (vssddNot G).nodes (N + i) k := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi k hn
      have hrespN := (vssddNot_neg_eval_and_respects hnorm.2.1 i hi k hn.respectsAt).1
      rw [IsNormalizedVSSDDAt] at hn; rw [IsNormalizedVSSDDAt]
      have hnd : G.nodes[i]? = some (G.nodes[i]'hi) := List.getElem?_eq_getElem hi
      have hneg := vssddNot_getElem_neg G hi
      rw [hnd] at hn; rw [hneg]
      cases hgi : G.nodes[i]'hi with
      | const _ => trivial
      | lit _ => rw [hgi] at hn; exact hn
      | decomp elems =>
        rw [hgi] at hn
        simp only [negateVSSDDNode]
        cases hn with | intro l hl => cases hl with | intro r hr =>
        rw [VSSDDRespectsAt, hneg, hgi] at hrespN; simp only [negateVSSDDNode] at hrespN
        cases hrespN with | intro l' hl' => cases hl' with | intro r' hr' =>
        have hlrEq : Vtree.node l' r' = Vtree.node l r := by
          rw [hr.1] at hr'; simp only [Option.some.injEq] at hr'; exact hr'.1.symm
        cases hlrEq
        refine Exists.intro l (Exists.intro r (And.intro hr.1 (And.intro ?_ hr'.2.2)))
        intro e' he'
        cases List.mem_map.1 he' with | intro e he =>
        rw [<- he.2]; dsimp only
        cases hr.2.1 e he.1 with | intro hp h1 => cases h1 with | intro hs hps =>
        refine Exists.intro (by omega) (Exists.intro (by omega) (And.intro ?_ ?_))
        . rcases hps.1 with hbc | hnp
          . cases hbc with | intro b hb =>
            exact Or.inl (Exists.intro b (by unfold vssddNot; rw [List.getElem?_append_left (by omega), hb]))
          . exact Or.inr (And.intro hnp.1 (hprefixNorm e.prime (by omega) _ hnp.2))
        . rcases hps.2 with hbc | hns
          . cases hbc with | intro b hb =>
            have hsubNeg := vssddNot_getElem_neg G (by omega : e.sub < G.nodes.length)
            have hgb : G.nodes[e.sub]'(by omega) = .const b := by
              rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb; exact hb
            rw [hgb] at hsubNeg
            exact Or.inl (Exists.intro (!b) hsubNeg)
          . exact Or.inr (And.intro hns.1 (ih e.sub hs (by omega) _ hns.2))
  exact And.intro hnorm.1 (And.intro hwfN (hnegNorm G.root hnorm.2.1.1 G.offset hnorm.2.2))

/-- `vssddNot` preserves the identical vtree rule, compression, trimming, and light trimming. -/
theorem vssddNot_preserves_invariants {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) :
    (IdenticalVtreeRule v G -> IdenticalVtreeRule v (vssddNot G)) /\
    (IsCompressedVSSDD v G -> IsCompressedVSSDD v (vssddNot G)) /\
    (IsTrimmedVSSDD v G -> IsTrimmedVSSDD v (vssddNot G)) /\
    (IsLightlyTrimmedVSSDD v G -> IsLightlyTrimmedVSSDD v (vssddNot G)) := by
  let N := G.nodes.length
  have hwf := hresp.2.1
  have hSubEval : forall (idx k : Nat) (elems : List VSSDDElem),
      ReachableAt (vssddNot G) idx k -> (vssddNot G).nodes[idx]? = some (.decomp elems) ->
      (exists idx0, idx0 < N /\ ReachableAt G idx0 k /\ G.nodes[idx0]? = some (.decomp elems) /\
        forall e x, Membership.mem elems e ->
          evalVSSDDAt v (vssddNot G).nodes x e.sub (k + e.subDelta) =
            evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) \/
      (exists idx0 elems0, idx0 < N /\ ReachableAt G idx0 k /\ G.nodes[idx0]? = some (.decomp elems0) /\
        elems = elems0.map (fun e => VSSDDElem.mk e.prime e.primeDelta (N + e.sub) e.subDelta) /\
        forall e0 x, Membership.mem elems0 e0 ->
          evalVSSDDAt v (vssddNot G).nodes x (N + e0.sub) (k + e0.subDelta) =
            !evalVSSDDAt v G.nodes x e0.sub (k + e0.subDelta)) := by
    intro idx k elems hr hnd
    rcases vssddNot_reachable_back hwf hr with hlo | hhi
    . unfold vssddNot at hnd; rw [List.getElem?_append_left hlo.1] at hnd
      refine Or.inl (Exists.intro idx (And.intro hlo.1 (And.intro hlo.2 (And.intro hnd fun e x he => ?_))))
      have hs := (hwf.2 idx elems hnd e he).2
      exact evalVSSDDAt_append_prefix v G.nodes _ x e.sub (k + e.subDelta) (by omega)
    . have hiEq : idx = N + (idx - N) := by omega
      rw [hiEq, vssddNot_getElem_neg G (by omega)] at hnd
      cases hnd0 : G.nodes[idx - N]'(by omega) with
      | const _ | lit _ => rw [hnd0] at hnd; simp [negateVSSDDNode] at hnd
      | decomp elems0 =>
        rw [hnd0] at hnd; simp only [negateVSSDDNode, Option.some.injEq, VSSDDNode.decomp.injEq] at hnd
        have hnd0' : G.nodes[idx - N]? = some (.decomp elems0) := by
          rw [List.getElem?_eq_getElem (by omega), hnd0]
        refine Or.inr (Exists.intro (idx - N) (Exists.intro elems0
          (And.intro (by omega) (And.intro hhi.2.2 (And.intro hnd0' (And.intro hnd.symm fun e0 x he0 => ?_))))))
        have hresp0 := hhi.2.2.respectsAt hresp
        rw [VSSDDRespectsAt, hnd0'] at hresp0
        cases hresp0 with | intro _ hl => cases hl with | intro _ hr0 =>
        cases hr0.2.1 e0 he0 with | intro _ h1 => cases h1 with | intro hs hps =>
        rcases hps.2 with hbc | hnc
        . cases hbc with | intro b hb =>
          have hsubNeg := vssddNot_getElem_neg G (by omega : e0.sub < G.nodes.length)
          have hgb : G.nodes[e0.sub]'(by omega) = .const b := by
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb; exact hb
          rw [hgb] at hsubNeg
          rw [evalVSSDDAt_const _ _ _ hsubNeg, evalVSSDDAt_const _ _ _ hb]
        . exact (vssddNot_neg_eval_and_respects hwf e0.sub (by omega) _ hnc.2.2).2 x
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro hIV idx k1 k2 hr1 hr2 hnc
    rcases vssddNot_reachable_back hwf hr1 with h1lo | h1hi
    . rcases vssddNot_reachable_back hwf hr2 with h2lo | h2hi
      . exact hIV idx k1 k2 h1lo.2 h2lo.2 (fun b hb =>
          hnc b (by unfold vssddNot; rw [List.getElem?_append_left h1lo.1, hb]))
      . omega
    . rcases vssddNot_reachable_back hwf hr2 with h2lo | h2hi
      . omega
      . refine hIV (idx - N) k1 k2 h1hi.2.2 h2hi.2.2 (fun b hb => ?_)
        have hiEq : idx = N + (idx - N) := by omega
        have hneg := vssddNot_getElem_neg G (by omega : idx - N < G.nodes.length)
        have hgb : G.nodes[idx - N]'(by omega) = .const b := by
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb; exact hb
        rw [hgb] at hneg; rw [<- hiEq] at hneg; exact hnc (!b) hneg
  . intro hC idx k elems hr hnd a b hab
    rcases hSubEval idx k elems hr hnd with hlo | hhi
    . cases hlo with | intro idx0 h0 =>
      cases hC idx0 k elems h0.2.1 h0.2.2.1 a b hab with | intro x hx =>
      refine Exists.intro x ?_
      rw [h0.2.2.2 elems[a] x (List.getElem_mem a.isLt), h0.2.2.2 elems[b] x (List.getElem_mem b.isLt)]
      exact hx
    . cases hhi with | intro idx0 h0 => cases h0 with | intro elems0 h1 =>
      have hlenEq : elems.length = elems0.length := by
        have := congrArg List.length h1.2.2.2.1; rw [List.length_map] at this; exact this
      have haLt : a.val < elems0.length := by have := a.isLt; omega
      have hbLt : b.val < elems0.length := by have := b.isLt; omega
      cases hC idx0 k elems0 h1.2.1 h1.2.2.1 (Fin.mk a.val haLt) (Fin.mk b.val hbLt) hab with | intro x hx =>
      refine Exists.intro x ?_
      have heqA : elems[a] = VSSDDElem.mk elems0[a.val].prime elems0[a.val].primeDelta
          (N + elems0[a.val].sub) elems0[a.val].subDelta := by
        have := h1.2.2.2.1; subst this; simp
      have heqB : elems[b] = VSSDDElem.mk elems0[b.val].prime elems0[b.val].primeDelta
          (N + elems0[b.val].sub) elems0[b.val].subDelta := by
        have := h1.2.2.2.1; subst this; simp
      rw [heqA, heqB]; dsimp only
      rw [h1.2.2.2.2 _ x (List.getElem_mem haLt), h1.2.2.2.2 _ x (List.getElem_mem hbLt)]
      intro hEq; exact hx (Bool.not_inj hEq)
  . intro hT idx k elems hr hnd
    rcases hSubEval idx k elems hr hnd with hlo | hhi
    . cases hlo with | intro idx0 h0 =>
      have ht0 := hT idx0 k elems h0.2.1 h0.2.2.1
      refine And.intro ht0.1 ?_
      cases ht0.2 with | intro e he => cases he.2 with | intro x hx => cases hx with | intro y hxy =>
      refine Exists.intro e (And.intro he.1 (Exists.intro x (Exists.intro y ?_)))
      rw [h0.2.2.2 e x he.1, h0.2.2.2 e y he.1]; exact hxy
    . cases hhi with | intro idx0 h0 => cases h0 with | intro elems0 h1 =>
      have ht0 := hT idx0 k elems0 h1.2.1 h1.2.2.1
      refine And.intro (by rw [h1.2.2.2.1, List.length_map]; exact ht0.1) ?_
      cases ht0.2 with | intro e0 he0 => cases he0.2 with | intro x hx => cases hx with | intro y hxy =>
      refine Exists.intro (VSSDDElem.mk e0.prime e0.primeDelta (N + e0.sub) e0.subDelta)
        (And.intro (by rw [h1.2.2.2.1]; exact List.mem_map.2 (Exists.intro e0 (And.intro he0.1 rfl)))
          (Exists.intro x (Exists.intro y ?_)))
      dsimp only; rw [h1.2.2.2.2 e0 x he0.1, h1.2.2.2.2 e0 y he0.1]
      intro hEq; exact hxy (Bool.not_inj hEq)
  . intro hLT idx k elems hr hnd
    rcases hSubEval idx k elems hr hnd with hlo | hhi
    . cases hlo with | intro idx0 h0 =>
      rcases hLT idx0 k elems h0.2.1 h0.2.2.1 with h2 | h1
      . exact Or.inl h2
      . refine Or.inr (And.intro h1.1 ?_)
        cases h1.2 with | intro e he => cases he.2 with | intro x hx => cases hx with | intro y hxy =>
        refine Exists.intro e (And.intro he.1 (Exists.intro x (Exists.intro y ?_)))
        rw [h0.2.2.2 e x he.1, h0.2.2.2 e y he.1]; exact hxy
    . cases hhi with | intro idx0 h0 => cases h0 with | intro elems0 h1 =>
      rcases hLT idx0 k elems0 h1.2.1 h1.2.2.1 with h2 | h1'
      . exact Or.inl (by rw [h1.2.2.2.1, List.length_map]; exact h2)
      . refine Or.inr (And.intro (by rw [h1.2.2.2.1, List.length_map]; exact h1'.1) ?_)
        cases h1'.2 with | intro e0 he0 => cases he0.2 with | intro x hx => cases hx with | intro y hxy =>
        refine Exists.intro (VSSDDElem.mk e0.prime e0.primeDelta (N + e0.sub) e0.subDelta)
          (And.intro (by rw [h1.2.2.2.1]; exact List.mem_map.2 (Exists.intro e0 (And.intro he0.1 rfl)))
            (Exists.intro x (Exists.intro y ?_)))
        dsimp only; rw [h1.2.2.2.2 e0 x he0.1, h1.2.2.2.2 e0 y he0.1]
        intro hEq; exact hxy (Bool.not_inj hEq)

end Negation

/-! ## Section 3: Repaired Normalized `Apply` (Algorithm 1, Proposition 14) -/

section NormalizedApply

/-- Sorted list of indices of nonempty decomposition vertices in `nodes`. -/
def nonemptyDecompIds (nodes : List VSSDDNode) : List Nat :=
  (List.range nodes.length).filter (fun i =>
    match nodes[i]? with
    | some (.decomp elems) => !elems.isEmpty
    | _ => false)

/-- Helper: every element of `nonemptyDecompIds nodes` is strictly below `nodes.length` and points
to a nonempty `.decomp` node. -/
private theorem mem_nonemptyDecompIds_iff (nodes : List VSSDDNode) (i : Nat) :
    Membership.mem (nonemptyDecompIds nodes) i <->
      i < nodes.length /\ exists elems, nodes[i]? = some (.decomp elems) /\ elems != [] := by
  unfold nonemptyDecompIds
  rw [List.mem_filter, List.mem_range]
  constructor
  . intro h
    refine And.intro h.1 ?_
    cases hnd : nodes[i]? with
    | none => simp [hnd] at h
    | some nd =>
      rw [hnd] at h
      cases nd with
      | const _ | lit _ => simp at h
      | decomp elems =>
        refine Exists.intro elems (And.intro rfl ?_)
        cases elems with
        | nil => simp at h
        | cons _ _ => rfl
  . intro h
    cases h.2 with | intro elems he =>
    refine And.intro h.1 ?_
    rw [he.1]
    cases elems with
    | nil => simp at he
    | cons _ _ => rfl

/-- Helper: `nonemptyDecompIds nodes` is strictly increasing. -/
private theorem nonemptyDecompIds_pairwise_lt (nodes : List VSSDDNode) :
    (nonemptyDecompIds nodes).Pairwise (fun a b => a < b) := by
  unfold nonemptyDecompIds
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- Helper: `(nonemptyDecompIds nodes).length <= (nodes.map VSSDDNode.decompSize).sum`. -/
private theorem nonemptyDecompIds_length_le_decompSize (nodes : List VSSDDNode) :
    (nonemptyDecompIds nodes).length <= (nodes.map VSSDDNode.decompSize).sum := by
  have hsum : forall (l : List Nat), l.Pairwise (fun a b => a < b) ->
      (forall i, Membership.mem l i -> i < nodes.length /\
        1 <= (nodes[i]?.map VSSDDNode.decompSize).getD 0) ->
      l.length <= (nodes.map VSSDDNode.decompSize).sum := by
    intro l hpw hmem
    have haux : forall (k : Nat) (l' : List Nat), l'.Pairwise (fun a b => a < b) ->
        (forall i, Membership.mem l' i -> i < k /\ k <= nodes.length /\
          1 <= (nodes[i]?.map VSSDDNode.decompSize).getD 0) ->
        l'.length <= ((nodes.take k).map VSSDDNode.decompSize).sum := by
      intro k
      induction k with
      | zero =>
        intro l' _ hl'
        cases l' with
        | nil => simp
        | cons a _ => have := (hl' a (List.mem_cons_self)).1; omega
      | succ m ih =>
        intro l' hpw' hl'
        have htake : (nodes.take (m + 1)).map VSSDDNode.decompSize =
            (nodes.take m).map VSSDDNode.decompSize ++
              (match nodes[m]? with | some nd => [nd.decompSize] | none => []) := by
          by_cases hm : m < nodes.length
          . rw [List.take_add_one, List.getElem?_eq_getElem hm, List.map_append]
            simp
          . have hlen : nodes.length <= m := by omega
            rw [List.take_of_length_le (by omega), List.take_of_length_le hlen,
              List.getElem?_eq_none hlen]
            simp
        have hnodup : l'.Nodup := hpw'.imp (fun h => Nat.ne_of_lt h)
        let lSmall := l'.filter (fun x => decide (x < m))
        let lEq := l'.filter (fun x => decide (x == m))
        have hlenSplit : l'.length <= lSmall.length + lEq.length := by
          have hauxSplit : forall (xs : List Nat),
              (forall x, Membership.mem xs x -> x < m \/ x = m) ->
              xs.length <= (xs.filter (fun x => decide (x < m))).length +
                (xs.filter (fun x => decide (x == m))).length := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons a rest ihr =>
              intro hall
              have hrest := ihr (fun x hx => hall x (List.mem_cons_of_mem a hx))
              rcases hall a List.mem_cons_self with ham | haeq
              . have hne : decide (a == m) = false := by simp; omega
                simp only [List.filter_cons, decide_eq_true ham, hne, ite_true,
                  Bool.false_eq_true, ite_false, List.length_cons]
                omega
              . subst haeq
                have hltf : decide (a < a) = false := by simp
                have heqt : decide (a == a) = true := by simp
                simp only [List.filter_cons, hltf, heqt, ite_true,
                  Bool.false_eq_true, ite_false, List.length_cons]
                omega
          exact hauxSplit l' (fun x hx => by have := (hl' x hx).1; omega)
        have hihSmall : lSmall.length <= ((nodes.take m).map VSSDDNode.decompSize).sum := by
          apply ih lSmall (List.Pairwise.filter _ hpw')
          intro i hi
          have hfi := List.mem_filter.1 hi
          have hmi := hl' i hfi.1
          exact And.intro (of_decide_eq_true hfi.2) (And.intro (by omega) hmi.2.2)
        have hEqLe : lEq.length <=
            (match nodes[m]? with | some nd => [nd.decompSize] | none => []).sum := by
          have hndEq : lEq.Nodup := List.Nodup.filter _ hnodup
          cases hle : lEq with
          | nil => simp
          | cons a rest =>
            have haMem : Membership.mem lEq a := by rw [hle]; exact List.mem_cons_self
            have hfa := List.mem_filter.1 haMem
            have haEq : a = m := by simpa using of_decide_eq_true hfa.2
            have hrestNil : rest = [] := by
              cases rest with
              | nil => rfl
              | cons b bs =>
                have hbMem : Membership.mem lEq b := by
                  rw [hle]; exact List.mem_cons_of_mem a List.mem_cons_self
                have hfb := List.mem_filter.1 hbMem
                have hbEq : b = m := by simpa using of_decide_eq_true hfb.2
                rw [hle] at hndEq
                have hne := (List.nodup_cons.1 hndEq).1
                exact absurd (by rw [haEq, hbEq]; exact List.mem_cons_self) hne
            subst hrestNil
            have hge1 := (hl' a hfa.1).2.2
            rw [haEq] at hge1
            cases hndm : nodes[m]? with
            | none => rw [hndm] at hge1; simp at hge1
            | some nd => rw [hndm] at hge1; simp at hge1; simp; exact hge1
        rw [htake, List.sum_append]; omega
    have h0 := haux nodes.length l hpw (fun i hi =>
      And.intro (hmem i hi).1 (And.intro (Nat.le_refl _) (hmem i hi).2))
    rwa [List.take_length] at h0
  apply hsum (nonemptyDecompIds nodes) (nonemptyDecompIds_pairwise_lt nodes)
  intro i hi
  have hmi := (mem_nonemptyDecompIds_iff nodes i).1 hi
  cases hmi.2 with | intro elems he =>
  refine And.intro hmi.1 ?_
  rw [he.1]; simp only [Option.map_some, Option.getD_some, VSSDDNode.decompSize]
  cases elems with
  | nil => simp at he
  | cons _ _ => simp

/-- Helper: sum of `decompSize` over `nonemptyDecompIds nodes` equals `(nodes.map decompSize).sum`. -/
private theorem sum_decompSize_nonemptyDecompIds (nodes : List VSSDDNode) :
    ((nonemptyDecompIds nodes).map (fun i =>
      match nodes[i]? with | some nd => nd.decompSize | none => 0)).sum =
      (nodes.map VSSDDNode.decompSize).sum := by
  have haux : forall (k : Nat), k <= nodes.length ->
      (((List.range k).filter (fun i =>
        match nodes[i]? with
        | some (VSSDDNode.decomp elems) => !elems.isEmpty
        | _ => false)).map (fun i =>
          match nodes[i]? with | some nd => nd.decompSize | none => 0)).sum =
        ((nodes.take k).map VSSDDNode.decompSize).sum := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih (by omega)]
      have htake : (nodes.take (m + 1)).map VSSDDNode.decompSize =
          (nodes.take m).map VSSDDNode.decompSize ++ [(nodes[m]'(by omega)).decompSize] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_append]; simp
      rw [htake, List.sum_append]
      congr 1
      have hnd : nodes[m]? = some (nodes[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
      cases hmnd : nodes[m]'(by omega) with
      | const _ | lit _ => rw [hmnd] at hnd; simp [hnd, VSSDDNode.decompSize]
      | decomp elems =>
        rw [hmnd] at hnd
        cases elems with
        | nil => simp [hnd, VSSDDNode.decompSize]
        | cons a rest => simp [hnd, VSSDDNode.decompSize]
  have h0 := haux nodes.length (Nat.le_refl _)
  rw [List.take_length] at h0
  exact h0

/-- Position of a nonempty decomposition index `idx` inside `nonemptyDecompIds nodes`. -/
def decompPos (nodes : List VSSDDNode) (idx : Nat) : Nat :=
  (nonemptyDecompIds nodes).idxOf idx

/-- Canonical collapsed key for vertex `idx` of `nodes`:
`0 = const true`, `1 = const false`, `2 = lit true`, `3 = lit false`,
`4 + pos = nonempty .decomp` at position `pos` in `nonemptyDecompIds nodes`. -/
def normKeyOf (nodes : List VSSDDNode) (idx : Nat) : Nat :=
  match nodes[idx]? with
  | some (.const true) => 0
  | some (.const false) => 1
  | some (.lit true) => 2
  | some (.lit false) => 3
  | some (.decomp elems) => if elems.isEmpty then 1 else 4 + decompPos nodes idx
  | none => 1

/-- Number of canonical collapsed keys for `nodes`. -/
def normKeyCount (nodes : List VSSDDNode) : Nat :=
  4 + (nonemptyDecompIds nodes).length

/-- Helper: `normKeyOf nodes idx < normKeyCount nodes` for every `idx`. -/
private theorem normKeyOf_lt (nodes : List VSSDDNode) (idx : Nat) :
    normKeyOf nodes idx < normKeyCount nodes := by
  unfold normKeyOf normKeyCount decompPos
  cases hnd : nodes[idx]? with
  | none => dsimp only; omega
  | some nd =>
    cases nd with
    | const b => cases b <;> dsimp only <;> omega
    | lit pos => cases pos <;> dsimp only <;> omega
    | decomp elems =>
      cases elems with
      | nil => simp; omega
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
        have hlt : idx < nodes.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
        have hmem : Membership.mem (nonemptyDecompIds nodes) idx :=
          (mem_nonemptyDecompIds_iff nodes idx).2
            (And.intro hlt (Exists.intro (a :: rest) (And.intro hnd rfl)))
        have hidxLt := List.idxOf_lt_length_of_mem hmem
        omega

/-- Helper: recovering the vertex index from a canonical key `k >= 4`. -/
private theorem normKeyOf_decomp_recover {nodes : List VSSDDNode} {idx : Nat} {elems : List VSSDDElem}
    (hnd : nodes[idx]? = some (.decomp elems)) (hne : elems != []) :
    let pos := decompPos nodes idx
    pos < (nonemptyDecompIds nodes).length /\
    (nonemptyDecompIds nodes)[pos]? = some idx /\
    normKeyOf nodes idx = 4 + pos := by
  have hlt : idx < nodes.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
  have hmem : Membership.mem (nonemptyDecompIds nodes) idx :=
    (mem_nonemptyDecompIds_iff nodes idx).2 (And.intro hlt (Exists.intro elems (And.intro hnd hne)))
  have hposLt : decompPos nodes idx < (nonemptyDecompIds nodes).length :=
    List.idxOf_lt_length_of_mem hmem
  have hget : (nonemptyDecompIds nodes)[decompPos nodes idx]? = some idx := by
    rw [List.getElem?_eq_getElem hposLt, Option.some.injEq]
    exact List.getElem_idxOf hposLt
  have hneEmpty : elems.isEmpty = false := by cases elems with | nil => simp at hne | cons _ _ => rfl
  exact And.intro hposLt (And.intro hget (by unfold normKeyOf; simp [hnd, hneEmpty]))

/-- Helper: strict topological monotonicity of `normKeyOf` whenever `i < j` and `j` is a
nonempty decomposition vertex. -/
private theorem normKeyOf_lt_of_lt_decomp {nodes : List VSSDDNode} {i j : Nat}
    {elems : List VSSDDElem} (hij : i < j)
    (hj : nodes[j]? = some (.decomp elems)) (hne : elems != []) :
    normKeyOf nodes i < normKeyOf nodes j := by
  have hjRec := normKeyOf_decomp_recover hj hne
  rw [hjRec.2.2]
  unfold normKeyOf
  cases hi : nodes[i]? with
  | none => dsimp only; omega
  | some nd =>
    cases nd with
    | const b => cases b <;> dsimp only <;> omega
    | lit pos => cases pos <;> dsimp only <;> omega
    | decomp elemsI =>
      cases elemsI with
      | nil => simp; omega
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
        have hiRec := normKeyOf_decomp_recover hi (by simp : (a :: rest) != [])
        have hpw := nonemptyDecompIds_pairwise_lt nodes
        have hposLt : decompPos nodes i < decompPos nodes j := by
          by_contra hge
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hgt | heq
          . have hji := List.pairwise_iff_getElem.1 hpw
              (decompPos nodes j) (decompPos nodes i) hjRec.1 hiRec.1 hgt
            have hgi : (nonemptyDecompIds nodes)[decompPos nodes i]'(hiRec.1) = i :=
              List.getElem_idxOf hiRec.1
            have hgj : (nonemptyDecompIds nodes)[decompPos nodes j]'(hjRec.1) = j :=
              List.getElem_idxOf hjRec.1
            rw [hgi, hgj] at hji; omega
          . have hgi := hiRec.2.1; have hgj := hjRec.2.1
            rw [heq] at hgj; rw [hgi] at hgj; simp at hgj; omega
        omega

/-- Semantic truth value of a base collapsed key `k < 4` on variable value `b`. -/
def baseKeyVal (k : Nat) (b : Bool) : Bool :=
  match k with | 0 => true | 1 => false | 2 => b | _ => !b

/-- Base-case binary combination of two collapsed keys `k1, k2 < 4` under Boolean operator `op`. -/
def evalBaseKeyOp (op : Bool -> Bool -> Bool) (k1 k2 : Nat) : VSSDDNode :=
  let rF := op (baseKeyVal k1 false) (baseKeyVal k2 false)
  let rT := op (baseKeyVal k1 true) (baseKeyVal k2 true)
  if rF == rT then .const rF else .lit rT

/-- Helper: `evalBaseKeyOp` always produces a constant or literal, never a `.decomp`. -/
private theorem evalBaseKeyOp_not_decomp (op : Bool -> Bool -> Bool) (k1 k2 : Nat)
    (elems : List VSSDDElem) : Ne (evalBaseKeyOp op k1 k2) (.decomp elems) := by
  intro h
  unfold evalBaseKeyOp at h; dsimp only at h
  by_cases hc : (op (baseKeyVal k1 false) (baseKeyVal k2 false) ==
      op (baseKeyVal k1 true) (baseKeyVal k2 true)) = true
  . simp only [hc, ite_true] at h; cases h
  . simp only [Bool.eq_false_iff.2 hc, Bool.false_eq_true, ite_false] at h; cases h

/-- Helper: `evalBaseKeyOp` always has `decompSize = 0`. -/
private theorem evalBaseKeyOp_decompSize (op : Bool -> Bool -> Bool) (k1 k2 : Nat) :
    (evalBaseKeyOp op k1 k2).decompSize = 0 := by
  unfold evalBaseKeyOp; dsimp only
  by_cases hc : (op (baseKeyVal k1 false) (baseKeyVal k2 false) ==
      op (baseKeyVal k1 true) (baseKeyVal k2 true)) = true
  . simp only [hc, ite_true, VSSDDNode.decompSize]
  . simp only [Bool.eq_false_iff.2 hc, Bool.false_eq_true, ite_false, VSSDDNode.decompSize]

/-- Helper: semantic meaning of a canonical key `k < normKeyCount nodes` at offset `off`. -/
def evalNormKey {n : Nat} (v : Vtree n) (nodes : List VSSDDNode) (x : Fin n -> Bool)
    (k off : Nat) : Bool :=
  match k with
  | 0 => true
  | 1 => false
  | 2 => match vtreeNodeAtId v off with | some (.leaf var) => x var | _ => false
  | 3 => match vtreeNodeAtId v off with | some (.leaf var) => !(x var) | _ => false
  | k' + 4 =>
      match (nonemptyDecompIds nodes)[k']? with
      | some idx => evalVSSDDAt v nodes x idx off
      | none => false

/-- Helper: `evalNormKey` on `normKeyOf nodes idx` agrees with `evalVSSDDAt` on any valid node. -/
private theorem evalNormKey_normKeyOf {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {idx off : Nat} (hresp : VSSDDRespectsAt v nodes idx off) (x : Fin n -> Bool) :
    evalNormKey v nodes x (normKeyOf nodes idx) off = evalVSSDDAt v nodes x idx off := by
  have hresp' := hresp; rw [VSSDDRespectsAt] at hresp'
  cases hnd : nodes[idx]? with
  | none => simp [hnd] at hresp'
  | some nd =>
    simp only [hnd] at hresp'
    cases nd with
    | const b =>
      rw [evalVSSDDAt_const _ _ _ hnd]
      cases b <;> simp [normKeyOf, hnd, evalNormKey]
    | lit pos =>
      cases hresp' with | intro var hvar =>
      rw [evalVSSDDAt_lit _ _ _ hnd hvar]
      cases pos <;> simp [normKeyOf, hnd, evalNormKey, hvar]
    | decomp elems =>
      cases hresp' with | intro l hl => cases hl with | intro r hr =>
      cases elems with
      | nil =>
        cases hr.2.2.2.2 (fun _ => false) with | intro e he => cases he.1
      | cons a rest =>
        have hrec := normKeyOf_decomp_recover hnd (by simp : (a :: rest) != [])
        rw [hrec.2.2]
        have h4 : 4 + decompPos nodes idx = decompPos nodes idx + 4 := by omega
        rw [h4]; simp only [evalNormKey, hrec.2.1]

/-- Normalized respect predicate for a canonical key `k` at offset `off`. -/
def NormKeyRespects {n : Nat} (v : Vtree n) (nodes : List VSSDDNode) (k off : Nat) : Prop :=
  match k with
  | 0 | 1 => True
  | 2 | 3 => exists var : Fin n, vtreeNodeAtId v off = some (.leaf var)
  | k' + 4 =>
      exists idx : Nat,
        (nonemptyDecompIds nodes)[k']? = some idx /\ IsNormalizedVSSDDAt v nodes idx off

/-- Helper: `IsNormalizedVSSDDAt` transfers to `NormKeyRespects` under `normKeyOf`. -/
private theorem normKeyRespects_of_normalized {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {idx off : Nat} (hn : IsNormalizedVSSDDAt v nodes idx off) :
    NormKeyRespects v nodes (normKeyOf nodes idx) off := by
  have hn' := hn; rw [IsNormalizedVSSDDAt] at hn'
  cases hnd : nodes[idx]? with
  | none => simp [hnd] at hn'
  | some nd =>
    simp only [hnd] at hn'
    cases nd with
    | const b => cases b <;> simp [normKeyOf, hnd, NormKeyRespects]
    | lit pos => cases pos <;> simpa [normKeyOf, hnd, NormKeyRespects] using hn'
    | decomp elems =>
      cases hn' with | intro l hl => cases hl with | intro r hr =>
      cases elems with
      | nil => cases hr.2.2.2.2 (fun _ => false) with | intro e he => cases he.1
      | cons a rest =>
        have hrec := normKeyOf_decomp_recover hnd (by simp : (a :: rest) != [])
        rw [hrec.2.2]
        have h4 : 4 + decompPos nodes idx = decompPos nodes idx + 4 := by omega
        rw [h4]
        exact Exists.intro idx (And.intro hrec.2.1 hn)

/-- Helper: `Expand(k)` for Algorithm 1 returning `(primeKey, subKey, subDeltaIfNonConst)` triples. -/
def normExpand (nodes : List VSSDDNode) (k : Nat) : List (Prod Nat (Prod Nat Nat)) :=
  match k with
  | 0 => [(0, 0, 0)]
  | 1 => [(0, 1, 0)]
  | 2 | 3 => []
  | k' + 4 =>
      match (nonemptyDecompIds nodes)[k']? with
      | some idx =>
          match nodes[idx]? with
          | some (.decomp elems) =>
              elems.map fun e =>
                let sk := normKeyOf nodes e.sub
                (normKeyOf nodes e.prime, sk, if sk < 2 then 0 else e.subDelta)
          | _ => []
      | none => []

/-- Index encoding `(k1, k2, isOp)` in the flat normalized `Apply` table. -/
def normApplyIdx (K2 k1 k2 : Nat) (isOp : Bool) : Nat :=
  2 * (k1 * K2 + k2) + (if isOp then 1 else 0)

/-- Constructs one vertex of the repaired normalized `Apply` table (Algorithm 1, with Line 10
repaired to `Bool.and`), given the already-built topological prefix `acc`. -/
def normApplyStep (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) (K2 : Nat)
    (acc : List VSSDDNode) (pairIdx : Nat) : VSSDDNode :=
  let isOp := pairIdx % 2 == 1
  let curOp := if isOp then op else Bool.and
  let q := pairIdx / 2
  let k1 := q / K2
  let k2 := q % K2
  if k1 < 4 && k2 < 4 then
    evalBaseKeyOp curOp k1 k2
  else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then
    .const false
  else
    let ex1 := normExpand G1.nodes k1
    let ex2 := normExpand G2.nodes k2
    let elems := ex1.flatMap fun e1 =>
      ex2.filterMap fun e2 =>
        let pIdx := normApplyIdx K2 e1.1 e2.1 false
        if vssddConsistentAt acc pIdx then
          let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
          let pDelta := if (acc[pIdx]?.map VSSDDNode.isConst).getD true then 0 else 1
          let sDelta :=
            if (acc[sIdx]?.map VSSDDNode.isConst).getD true then 0
            else if e1.2.2 != 0 then e1.2.2 else e2.2.2
          some (VSSDDElem.mk pIdx pDelta sIdx sDelta)
        else none
    .decomp elems

/-- Builds the normalized `Apply` node array of length `m` in topological order `0 .. m - 1`. -/
def normApplyBuild (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) (K2 : Nat) : Nat -> List VSSDDNode
  | 0 => []
  | m + 1 =>
      let prev := normApplyBuild op G1 G2 K2 m
      prev ++ [normApplyStep op G1 G2 K2 prev m]

/-- **Repaired Normalized `Apply` (Algorithm 1, Proposition 14):**
computes a normalized VS-SDD for `eval(G1) op eval(G2)` when `G1` and `G2` share the same root
offset, caching without vtree offsets and using `Bool.and` for recursive prime conjunctions. -/
def vssddApplyNorm (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) : VSSDD :=
  let K1 := normKeyCount G1.nodes
  let K2 := normKeyCount G2.nodes
  let nodes := normApplyBuild op G1 G2 K2 (2 * K1 * K2)
  VSSDD.mk nodes (normApplyIdx K2 (normKeyOf G1.nodes G1.root) (normKeyOf G2.nodes G2.root) true)
    G1.offset

/-- Helper: length of `normApplyBuild`. -/
private theorem normApplyBuild_length (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) (K2 m : Nat) :
    (normApplyBuild op G1 G2 K2 m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [normApplyBuild, ih]

/-- Helper: prefix relation for `normApplyBuild`. -/
private theorem normApplyBuild_prefix (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) (K2 : Nat) :
    forall {a b : Nat}, a <= b ->
      exists tail, normApplyBuild op G1 G2 K2 b = normApplyBuild op G1 G2 K2 a ++ tail := by
  intro a b hab
  induction hab with
  | refl => exact Exists.intro [] (by simp)
  | @step m _ ih =>
    cases ih with | intro tail htail =>
    refine Exists.intro (tail ++ [normApplyStep op G1 G2 K2 (normApplyBuild op G1 G2 K2 m) m]) ?_
    simp [normApplyBuild, htail, List.append_assoc]

/-- Helper: exact element lookup at index `i < m` in `normApplyBuild`. -/
private theorem normApplyBuild_getElem (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) (K2 : Nat)
    {i m : Nat} (him : i < m) :
    (normApplyBuild op G1 G2 K2 m)[i]? =
      some (normApplyStep op G1 G2 K2 (normApplyBuild op G1 G2 K2 i) i) := by
  cases normApplyBuild_prefix op G1 G2 K2 (Nat.succ_le_of_lt him) with | intro tail htail =>
  rw [htail, List.getElem?_append_left (by rw [normApplyBuild_length]; omega)]
  simp only [normApplyBuild]
  rw [List.getElem?_append_right (by rw [normApplyBuild_length])]
  simp [normApplyBuild_length]

/-- Helper: every element produced by `normExpand` strictly decreases key when `k >= 4` and
never increases key when `k < 2`. -/
private theorem normExpand_key_bound {G : VSSDD} (hwf : G.WellFormed) {k : Nat}
    (hk : k < normKeyCount G.nodes) (hkNotLit : Ne k 2 /\ Ne k 3) :
    forall e, Membership.mem (normExpand G.nodes k) e ->
      (if 4 <= k then e.1 < k /\ e.2.1 < k else e.1 <= k /\ e.2.1 <= k) /\
      e.1 < normKeyCount G.nodes /\ e.2.1 < normKeyCount G.nodes := by
  intro e he
  match k with
  | 0 =>
    simp [normExpand] at he; subst he
    refine And.intro (by simp) (And.intro ?_ ?_) <;> (dsimp only; unfold normKeyCount; omega)
  | 1 =>
    simp [normExpand] at he; subst he
    refine And.intro (by simp) (And.intro ?_ ?_) <;> (dsimp only; unfold normKeyCount; omega)
  | 2 => exact absurd rfl hkNotLit.1
  | 3 => exact absurd rfl hkNotLit.2
  | k' + 4 =>
    simp only [normExpand] at he
    have hk'Lt : k' < (nonemptyDecompIds G.nodes).length := by unfold normKeyCount at hk; omega
    have hidx : (nonemptyDecompIds G.nodes)[k']? = some ((nonemptyDecompIds G.nodes)[k']'hk'Lt) :=
      List.getElem?_eq_getElem hk'Lt
    rw [hidx] at he
    let idx := (nonemptyDecompIds G.nodes)[k']'hk'Lt
    have hmemIdx : Membership.mem (nonemptyDecompIds G.nodes) idx := List.getElem_mem hk'Lt
    have hmi := (mem_nonemptyDecompIds_iff G.nodes idx).1 hmemIdx
    cases hmi.2 with | intro elems hde =>
    have hde1 := hde.1
    dsimp only [idx] at hde1
    dsimp only at he
    rw [hde1] at he
    cases List.mem_map.1 he with | intro el hel =>
    rw [<- hel.2]; dsimp only
    have hlt := hwf.2 idx elems hde.1 el hel.1
    have hkEq : normKeyOf G.nodes idx = k' + 4 := by
      have hrec := normKeyOf_decomp_recover hde.1 hde.2
      have hndup : (nonemptyDecompIds G.nodes).Nodup :=
        (nonemptyDecompIds_pairwise_lt G.nodes).imp (fun h => Nat.ne_of_lt h)
      have hposEq : decompPos G.nodes idx = k' := by
        unfold decompPos
        have hidxOf : forall (l : List Nat), l.Nodup -> forall (t : Nat) (ht : t < l.length),
            l.idxOf (l[t]'ht) = t := by
          intro l; induction l with
          | nil => intro _ _ ht; cases ht
          | cons a rest ihr =>
            intro hnd t ht
            have hndc := List.nodup_cons.1 hnd
            cases t with
            | zero => simp
            | succ t' =>
              have ht' : t' < rest.length := by simp at ht; omega
              have hne : (a == rest[t']'ht') = false := by
                apply Bool.eq_false_iff.2; intro heq
                have ha : a = rest[t']'ht' := by simpa using heq
                exact hndc.1 (by rw [ha]; exact List.getElem_mem ht')
              simp only [List.getElem_cons_succ, List.idxOf_cons, hne, Bool.false_eq_true, ite_false]
              rw [ihr hndc.2 t' ht']
        exact hidxOf (nonemptyDecompIds G.nodes) hndup k' hk'Lt
      rw [hrec.2.2, hposEq]; omega
    have hpLt : normKeyOf G.nodes el.prime < k' + 4 := by
      rw [<- hkEq]; exact normKeyOf_lt_of_lt_decomp hlt.1 hde.1 hde.2
    have hsLt : normKeyOf G.nodes el.sub < k' + 4 := by
      rw [<- hkEq]; exact normKeyOf_lt_of_lt_decomp hlt.2 hde.1 hde.2
    refine And.intro ?_ (And.intro (normKeyOf_lt G.nodes _) (normKeyOf_lt G.nodes _))
    simp only [show 4 <= k' + 4 by omega, ite_true]
    exact And.intro hpLt hsLt

/-- Helper: `vssddApplyNorm op G1 G2` is topologically well-formed. -/
private theorem vssddApplyNorm_wellFormed (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD}
    (hwf1 : G1.WellFormed) (hwf2 : G2.WellFormed) :
    (vssddApplyNorm op G1 G2).WellFormed := by
  let K1 := normKeyCount G1.nodes
  let K2 := normKeyCount G2.nodes
  have hK1 : 4 <= K1 := by unfold K1 normKeyCount; omega
  have hK2 : 4 <= K2 := by unfold K2 normKeyCount; omega
  have h2assoc : 2 * K1 * K2 = 2 * (K1 * K2) := Nat.mul_assoc 2 K1 K2
  refine And.intro ?_ (fun pairIdx elems hnd e he => ?_)
  . unfold vssddApplyNorm normApplyIdx
    dsimp only
    rw [normApplyBuild_length]
    simp only [ite_true]
    have h1 := normKeyOf_lt G1.nodes G1.root
    have h2 := normKeyOf_lt G2.nodes G2.root
    have hmul : normKeyOf G1.nodes G1.root * normKeyCount G2.nodes + normKeyOf G2.nodes G2.root <
        normKeyCount G1.nodes * normKeyCount G2.nodes := by
      have hle : normKeyOf G1.nodes G1.root + 1 <= normKeyCount G1.nodes := h1
      have := Nat.mul_le_mul_right (normKeyCount G2.nodes) hle
      simp only [Nat.add_mul, Nat.one_mul] at this
      omega
    have h2a : 2 * normKeyCount G1.nodes * normKeyCount G2.nodes =
        2 * (normKeyCount G1.nodes * normKeyCount G2.nodes) := Nat.mul_assoc _ _ _
    omega
  . have hltTot : pairIdx < 2 * K1 * K2 := by
      by_contra hge
      unfold vssddApplyNorm at hnd; dsimp only at hnd
      have hlen : (normApplyBuild op G1 G2 K2 (2 * K1 * K2)).length = 2 * K1 * K2 :=
        normApplyBuild_length op G1 G2 K2 _
      have hge' : (normApplyBuild op G1 G2 (normKeyCount G2.nodes)
          (2 * normKeyCount G1.nodes * normKeyCount G2.nodes)).length <= pairIdx := by
        change (normApplyBuild op G1 G2 K2 (2 * K1 * K2)).length <= pairIdx
        omega
      rw [List.getElem?_eq_none hge'] at hnd
      cases hnd
    unfold vssddApplyNorm at hnd
    rw [normApplyBuild_getElem op G1 G2 K2 hltTot] at hnd
    simp only [Option.some.injEq] at hnd
    unfold normApplyStep at hnd
    let isOp := pairIdx % 2 == 1
    let q := pairIdx / 2
    let k1 := q / K2
    let k2 := q % K2
    have hqLt : q < K1 * K2 := by omega
    have hk1Lt : k1 < K1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqLt)
    have hk2Lt : k2 < K2 := Nat.mod_lt q (by omega)
    have hpEq : pairIdx = 2 * (k1 * K2 + k2) + (if isOp then 1 else 0) := by
      have hdm : k1 * K2 + k2 = q := by
        have := Nat.div_add_mod q K2; rw [Nat.mul_comm] at this; exact this
      by_cases hp : pairIdx % 2 = 1
      . simp [isOp, hp]; omega
      . have hp0 : pairIdx % 2 = 0 := by omega
        simp [isOp, hp0]; omega
    by_cases hbase : (k1 < 4 && k2 < 4) = true
    . dsimp only at hnd
      simp only [show (pairIdx / 2 / K2 < 4 && pairIdx / 2 % K2 < 4) = true from hbase, ite_true] at hnd
      exact False.elim (evalBaseKeyOp_not_decomp _ _ _ elems hnd)
    . dsimp only at hnd
      simp only [show (pairIdx / 2 / K2 < 4 && pairIdx / 2 % K2 < 4) = false from
        Bool.eq_false_iff.2 hbase, Bool.false_eq_true, ite_false] at hnd
      by_cases hlit : (k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3) = true
      . simp only [show (pairIdx / 2 / K2 == 2 || pairIdx / 2 / K2 == 3 ||
            pairIdx / 2 % K2 == 2 || pairIdx / 2 % K2 == 3) = true from hlit, ite_true] at hnd
        cases hnd
      . simp only [show (pairIdx / 2 / K2 == 2 || pairIdx / 2 / K2 == 3 ||
            pairIdx / 2 % K2 == 2 || pairIdx / 2 % K2 == 3) = false from
          Bool.eq_false_iff.2 hlit, Bool.false_eq_true, ite_false, VSSDDNode.decomp.injEq] at hnd
        rw [<- hnd] at he
        cases List.mem_flatMap.1 he with | intro e1 he1 =>
        cases List.mem_filterMap.1 he1.2 with | intro e2 he2 =>
        have hnotLit1 : Ne k1 2 /\ Ne k1 3 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hlit
          exact And.intro (fun h => hlit (Or.inl (Or.inl (Or.inl h))))
            (fun h => hlit (Or.inl (Or.inl (Or.inr h))))
        have hnotLit2 : Ne k2 2 /\ Ne k2 3 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hlit
          exact And.intro (fun h => hlit (Or.inl (Or.inr h)))
            (fun h => hlit (Or.inr h))
        have hge4 : 4 <= k1 \/ 4 <= k2 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
          by_contra hlt4; exact hbase (And.intro (by omega) (by omega))
        have hb1 := normExpand_key_bound hwf1 hk1Lt hnotLit1 e1 he1.1
        have hb2 := normExpand_key_bound hwf2 hk2Lt hnotLit2 e2 he2.1
        have hmulStrict : forall a b,
            ((a < k1 /\ b <= k2) \/ (a <= k1 /\ b < k2)) -> a < K1 -> b < K2 ->
            a * K2 + b < k1 * K2 + k2 := by
          intro a b hab ha hb
          rcases hab with hlt1 | hlt2
          . have h1 : a + 1 <= k1 := hlt1.1
            have := Nat.mul_le_mul_right K2 h1
            simp only [Nat.add_mul, Nat.one_mul] at this
            omega
          . have := Nat.mul_le_mul_right K2 hlt2.1
            omega
        have hltP : e1.1 * K2 + e2.1 < k1 * K2 + k2 := by
          rcases hge4 with h41 | h42
          . have h1s := hb1.1; simp [h41] at h1s
            have h2le : e2.1 <= k2 := by
              by_cases h42' : 4 <= k2
              . have h2s := hb2.1; simp [h42'] at h2s; omega
              . have h2s := hb2.1; simp [h42'] at h2s; exact h2s.1
            exact hmulStrict _ _ (Or.inl (And.intro h1s.1 h2le)) hb1.2.1 hb2.2.1
          . have h2s := hb2.1; simp [h42] at h2s
            have h1le : e1.1 <= k1 := by
              by_cases h41' : 4 <= k1
              . have h1s := hb1.1; simp [h41'] at h1s; omega
              . have h1s := hb1.1; simp [h41'] at h1s; exact h1s.1
            exact hmulStrict _ _ (Or.inr (And.intro h1le h2s.1)) hb1.2.1 hb2.2.1
        have hltS : e1.2.1 * K2 + e2.2.1 < k1 * K2 + k2 := by
          rcases hge4 with h41 | h42
          . have h1s := hb1.1; simp [h41] at h1s
            have h2le : e2.2.1 <= k2 := by
              by_cases h42' : 4 <= k2
              . have h2s := hb2.1; simp [h42'] at h2s; omega
              . have h2s := hb2.1; simp [h42'] at h2s; exact h2s.2
            exact hmulStrict _ _ (Or.inl (And.intro h1s.2 h2le)) hb1.2.2 hb2.2.2
          . have h2s := hb2.1; simp [h42] at h2s
            have h1le : e1.2.1 <= k1 := by
              by_cases h41' : 4 <= k1
              . have h1s := hb1.1; simp [h41'] at h1s; omega
              . have h1s := hb1.1; simp [h41'] at h1s; exact h1s.2
            exact hmulStrict _ _ (Or.inr (And.intro h1le h2s.2)) hb1.2.2 hb2.2.2
        have hcond := he2.2
        by_cases hcons : vssddConsistentAt (normApplyBuild op G1 G2 K2 pairIdx)
            (normApplyIdx K2 e1.1 e2.1 false) = true
        . simp only [hcons, ite_true, Option.some.injEq] at hcond
          rw [<- hcond]; dsimp only [normApplyIdx]
          dsimp only [isOp] at hpEq
          cases hio : (pairIdx % 2 == 1)
          . simp only [hio, Bool.false_eq_true, ite_false] at hpEq
            simp only [Bool.false_eq_true, ite_false]
            exact And.intro (by omega) (by omega)
          . simp only [hio, ite_true] at hpEq
            simp only [Bool.false_eq_true, ite_false, ite_true]
            exact And.intro (by omega) (by omega)
        . simp [hcons] at hcond

/-- Helper: quadratic `decompSize` bound for `vssddApplyNorm`. -/
theorem vssddApplyNorm_size_le (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) :
    (vssddApplyNorm op G1 G2).nodeCount <= 2 * (G1.decompSize + 4) * (G2.decompSize + 4) /\
    (vssddApplyNorm op G1 G2).decompSize <=
      2 * G1.decompSize * G2.decompSize + 4 * G1.decompSize + 4 * G2.decompSize := by
  let K1 := normKeyCount G1.nodes
  let K2 := normKeyCount G2.nodes
  have hK1Le : K1 <= G1.decompSize + 4 := by
    have := nonemptyDecompIds_length_le_decompSize G1.nodes
    unfold K1 normKeyCount VSSDD.decompSize; omega
  have hK2Le : K2 <= G2.decompSize + 4 := by
    have := nonemptyDecompIds_length_le_decompSize G2.nodes
    unfold K2 normKeyCount VSSDD.decompSize; omega
  have hnc : (vssddApplyNorm op G1 G2).nodeCount <= 2 * (G1.decompSize + 4) * (G2.decompSize + 4) := by
    unfold vssddApplyNorm VSSDD.nodeCount
    rw [normApplyBuild_length]
    have h1 := Nat.mul_le_mul_left 2 hK1Le
    have h2 := Nat.mul_le_mul h1 hK2Le
    omega
  refine And.intro hnc ?_
  let w1 (k : Nat) : Nat := (normExpand G1.nodes k).length
  let w2 (k : Nat) : Nat := (normExpand G2.nodes k).length
  have hstepLe : forall pairIdx,
      (normApplyStep op G1 G2 K2 (normApplyBuild op G1 G2 K2 pairIdx) pairIdx).decompSize <=
        let q := pairIdx / 2
        let k1 := q / K2
        let k2 := q % K2
        if k1 < 4 && k2 < 4 then 0
        else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
        else w1 k1 * w2 k2 := by
    intro pairIdx
    unfold normApplyStep
    dsimp only
    by_cases hbase : (pairIdx / 2 / K2 < 4 && pairIdx / 2 % K2 < 4) = true
    . simp only [hbase, ite_true, evalBaseKeyOp_decompSize]
      exact Nat.le_refl 0
    . simp only [Bool.eq_false_iff.2 hbase, Bool.false_eq_true, ite_false]
      by_cases hlit : (pairIdx / 2 / K2 == 2 || pairIdx / 2 / K2 == 3 ||
          pairIdx / 2 % K2 == 2 || pairIdx / 2 % K2 == 3) = true
      . simp only [hlit, ite_true, VSSDDNode.decompSize]; exact Nat.le_refl 0
      . simp only [Bool.eq_false_iff.2 hlit, Bool.false_eq_true, ite_false, VSSDDNode.decompSize]
        have hfm : forall (l1 : List (Prod Nat (Prod Nat Nat)))
            (f : Prod Nat (Prod Nat Nat) -> List VSSDDElem) (M : Nat),
            (forall x, (f x).length <= M) -> (l1.flatMap f).length <= l1.length * M := by
          intro l1 f M hM
          induction l1 with
          | nil => simp
          | cons a rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
            have := hM a; omega
        apply hfm
        intro e1
        exact List.length_filterMap_le _ _
  have hbuildSum : forall m,
      ((normApplyBuild op G1 G2 K2 m).map VSSDDNode.decompSize).sum <=
        ((List.range m).map (fun pairIdx =>
          let q := pairIdx / 2
          let k1 := q / K2
          let k2 := q % K2
          if k1 < 4 && k2 < 4 then 0
          else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
          else w1 k1 * w2 k2)).sum := by
    intro m
    induction m with
    | zero => simp [normApplyBuild]
    | succ m ih =>
      rw [List.range_succ]
      simp only [normApplyBuild, List.map_append, List.sum_append]
      have hs := hstepLe m
      simp only [List.map_singleton, List.sum_singleton]
      exact Nat.add_le_add ih hs
  have hpairSum : forall (N : Nat) (g : Nat -> Nat),
      ((List.range (2 * N)).map (fun i => g (i / 2))).sum = 2 * ((List.range N).map g).sum := by
    intro N g
    induction N with
    | zero => simp
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, List.range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_append, List.sum_append, ih, List.range_succ, List.map_append, List.sum_append]
      have hd0 : (2 * m) / 2 = m := by omega
      have hd1 : (2 * m + 1) / 2 = m := by omega
      simp only [List.map_singleton, List.sum_singleton, hd0, hd1]; omega
  have hgridSum : forall (A B : Nat) (h : Nat -> Nat -> Nat),
      ((List.range (A * B)).map (fun q => h (q / B) (q % B))).sum =
        ((List.range A).map (fun a => ((List.range B).map (fun b => h a b)).sum)).sum := by
    intro A B h
    induction A with
    | zero => simp
    | succ a ih =>
      by_cases hB : B = 0
      . subst hB; simp
      . have hmul : (a + 1) * B = a * B + B := by rw [Nat.add_mul, Nat.one_mul]
        rw [hmul, List.range_add, List.map_append, List.sum_append, ih,
          List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        congr 1
        rw [List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro b hb
        have hbLt : b < B := List.mem_range.1 hb
        have hd : (a * B + b) / B = a := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hbLt]; omega
        have hm : (a * B + b) % B = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbLt]
        simp only [Function.comp_apply, hd, hm]
  have hsumW : forall (G : VSSDD),
      ((List.range (nonemptyDecompIds G.nodes).length).map (fun t =>
        (normExpand G.nodes (t + 4)).length)).sum = G.decompSize := by
    intro G
    unfold VSSDD.decompSize
    rw [<- sum_decompSize_nonemptyDecompIds G.nodes]
    have hmapRange : forall (l : List Nat) (f : Nat -> Nat),
        ((List.range l.length).map (fun t => match l[t]? with | some x => f x | none => 0)).sum =
          (l.map f).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, List.map_map]
        simp only [List.getElem?_cons_zero]
        have hfun : Function.comp
            (fun t => match (a :: rest)[t]? with | some x => f x | none => 0) Nat.succ =
            (fun t => match rest[t]? with | some x => f x | none => 0) :=
          funext fun _ => rfl
        rw [hfun, ih]
    have h0 := hmapRange (nonemptyDecompIds G.nodes)
      (fun idx => match G.nodes[idx]? with | some nd => nd.decompSize | none => 0)
    rw [<- h0]
    congr 1
    apply List.map_congr_left
    intro t ht
    have htLt : t < (nonemptyDecompIds G.nodes).length := List.mem_range.1 ht
    simp only [normExpand]
    rw [List.getElem?_eq_getElem htLt]
    have hmem := (mem_nonemptyDecompIds_iff G.nodes _).1 (List.getElem_mem htLt)
    cases hmem.2 with | intro elems he =>
    simp [he.1, VSSDDNode.decompSize]
  have h1 := hbuildSum (2 * K1 * K2)
  have h2eq : 2 * K1 * K2 = 2 * (K1 * K2) := Nat.mul_assoc 2 K1 K2
  rw [h2eq] at h1
  let gGrid (q : Nat) : Nat :=
    if q / K2 < 4 && q % K2 < 4 then 0
    else if q / K2 == 2 || q / K2 == 3 || q % K2 == 2 || q % K2 == 3 then 0
    else w1 (q / K2) * w2 (q % K2)
  have h1' : ((normApplyBuild op G1 G2 K2 (2 * (K1 * K2))).map VSSDDNode.decompSize).sum <=
      ((List.range (2 * (K1 * K2))).map (fun i => gGrid (i / 2))).sum := h1
  rw [hpairSum (K1 * K2) gGrid] at h1'
  have h1'' : ((normApplyBuild op G1 G2 K2 (2 * (K1 * K2))).map VSSDDNode.decompSize).sum <=
      2 * ((List.range (K1 * K2)).map (fun q =>
        if q / K2 < 4 && q % K2 < 4 then 0
        else if q / K2 == 2 || q / K2 == 3 || q % K2 == 2 || q % K2 == 3 then 0
        else w1 (q / K2) * w2 (q % K2))).sum := h1'
  rw [hgridSum K1 K2 (fun k1 k2 =>
      if k1 < 4 && k2 < 4 then 0
      else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
      else w1 k1 * w2 k2)] at h1''
  have h1 := h1''
  have hK1eq : K1 = 4 + (nonemptyDecompIds G1.nodes).length := rfl
  have hK2eq : K2 = 4 + (nonemptyDecompIds G2.nodes).length := rfl
  have hinner : forall k1,
      ((List.range K2).map (fun k2 =>
        if k1 < 4 && k2 < 4 then 0
        else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
        else w1 k1 * w2 k2)).sum =
      if k1 < 2 then G2.decompSize
      else if k1 < 4 then 0
      else w1 k1 * (2 + G2.decompSize) := by
    intro k1
    rw [hK2eq, List.range_add, List.map_append, List.sum_append]
    have hfirst4 : ((List.range 4).map (fun k2 =>
        if k1 < 4 && k2 < 4 then 0
        else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
        else w1 k1 * w2 k2)).sum = if k1 < 4 then 0 else 2 * w1 k1 := by
      have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
      rw [hr4]
      by_cases h4 : k1 < 4
      . simp [h4]
      . have hne2 : (k1 == 2) = false := by simp; omega
        have hne3 : (k1 == 3) = false := by simp; omega
        simp [h4, hne2, hne3, w2, normExpand]
        omega
    have htail : (((List.range (nonemptyDecompIds G2.nodes).length).map (fun t => 4 + t)).map (fun k2 =>
        if k1 < 4 && k2 < 4 then 0
        else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
        else w1 k1 * w2 k2)).sum =
      if k1 < 2 then G2.decompSize
      else if k1 < 4 then 0
      else w1 k1 * G2.decompSize := by
      rw [List.map_map]
      have hmapEq : (List.range (nonemptyDecompIds G2.nodes).length).map
          (Function.comp (fun k2 => if k1 < 4 && k2 < 4 then 0
            else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
            else w1 k1 * w2 k2) (fun t => 4 + t)) =
          (List.range (nonemptyDecompIds G2.nodes).length).map (fun t =>
            (if k1 < 2 then 1 else if k1 < 4 then 0 else w1 k1) * w2 (t + 4)) := by
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        have h4t : Not (4 + t < 4) := by omega
        have h4t2 : (4 + t == 2) = false := by simp; omega
        have h4t3 : (4 + t == 3) = false := by simp; omega
        have hcomm : 4 + t = t + 4 := by omega
        by_cases h2 : k1 < 2
        . have h1w : w1 k1 = 1 := by
            rcases (by omega : k1 = 0 \/ k1 = 1) with rfl | rfl <;> rfl
          have hne2 : (k1 == 2) = false := by simp; omega
          have hne3 : (k1 == 3) = false := by simp; omega
          simp [h2, hne2, hne3, h1w, hcomm]
        . by_cases h4 : k1 < 4
          . have h23 : (k1 == 2 || k1 == 3) = true := by
              rcases (by omega : k1 = 2 \/ k1 = 3) with rfl | rfl <;> rfl
            simp [h4t, h2, h4, h23]
          . have hne2 : (k1 == 2) = false := by simp; omega
            have hne3 : (k1 == 3) = false := by simp; omega
            simp [h2, h4, hne2, hne3, hcomm]
      rw [hmapEq]
      have hmulSum : forall (c : Nat) (l : List Nat) (f : Nat -> Nat),
          (l.map (fun t => c * f t)).sum = c * (l.map f).sum := by
        intro c l f; induction l with
        | nil => simp
        | cons a rest ih => simp [ih, Nat.mul_add]
      rw [hmulSum, hsumW G2]
      by_cases h2 : k1 < 2
      . simp [h2]
      . by_cases h4 : k1 < 4 <;> simp [h2, h4]
    rw [hfirst4, htail]
    by_cases h2 : k1 < 2
    . have h4 : k1 < 4 := by omega
      simp [h2, h4]
    . by_cases h4 : k1 < 4
      . simp [h2, h4]
      . simp only [h2, h4, ite_false]; rw [Nat.mul_add]; omega
  have houter : ((List.range K1).map (fun k1 =>
      ((List.range K2).map (fun k2 =>
        if k1 < 4 && k2 < 4 then 0
        else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
        else w1 k1 * w2 k2)).sum)).sum =
      2 * G2.decompSize + G1.decompSize * (2 + G2.decompSize) := by
    have hcong : ((List.range K1).map (fun k1 =>
        ((List.range K2).map (fun k2 =>
          if k1 < 4 && k2 < 4 then 0
          else if k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3 then 0
          else w1 k1 * w2 k2)).sum)) =
        (List.range K1).map (fun k1 =>
          if k1 < 2 then G2.decompSize
          else if k1 < 4 then 0
          else w1 k1 * (2 + G2.decompSize)) := by
      apply List.map_congr_left; intro k1 _; exact hinner k1
    rw [hcong, hK1eq, List.range_add, List.map_append, List.sum_append]
    have hf4 : ((List.range 4).map (fun k1 =>
        if k1 < 2 then G2.decompSize else if k1 < 4 then 0
        else w1 k1 * (2 + G2.decompSize))).sum = 2 * G2.decompSize := by
      have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
      rw [hr4]; simp; omega
    rw [hf4, List.map_map]
    have htail : (List.range (nonemptyDecompIds G1.nodes).length).map
        (Function.comp (fun k1 => if k1 < 2 then G2.decompSize else if k1 < 4 then 0
          else w1 k1 * (2 + G2.decompSize)) (fun t => 4 + t)) =
        (List.range (nonemptyDecompIds G1.nodes).length).map
          (fun t => w1 (t + 4) * (2 + G2.decompSize)) := by
      apply List.map_congr_left; intro t _
      simp only [Function.comp_apply]
      have h2 : Not (4 + t < 2) := by omega
      have h4 : Not (4 + t < 4) := by omega
      have hc : 4 + t = t + 4 := by omega
      simp [hc]
    rw [htail]
    have hmulR : forall (c : Nat) (l : List Nat) (f : Nat -> Nat),
        (l.map (fun t => f t * c)).sum = (l.map f).sum * c := by
      intro c l f; induction l with
      | nil => simp
      | cons a rest ih => simp [ih, Nat.add_mul]
    rw [hmulR, hsumW G1]
  rw [houter, <- h2eq] at h1
  have hmulEq : 2 * (2 * G2.decompSize + G1.decompSize * (2 + G2.decompSize)) =
      2 * G1.decompSize * G2.decompSize + 4 * G1.decompSize + 4 * G2.decompSize := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    have hcomm : 2 * (G1.decompSize * 2) = 4 * G1.decompSize := by omega
    omega
  rw [hmulEq] at h1
  exact h1

/-- Helper: every reachable `(idx, k)` in a normalized `VSSDD` satisfies `IsNormalizedVSSDDAt`. -/
private theorem reachableAt_normalizedAt {n : Nat} {v : Vtree n} {G : VSSDD}
    (hnorm : IsNormalizedVSSDD v G) {idx k : Nat} (hr : ReachableAt G idx k) :
    IsNormalizedVSSDDAt v G.nodes idx k := by
  induction hr with
  | root => exact hnorm.2.2
  | prime _ hnd he hnc ih =>
    rw [IsNormalizedVSSDDAt, hnd] at ih
    cases ih with | intro _ h1 => cases h1 with | intro _ h2 =>
    cases h2.2.1 _ he with | intro _ h3 => cases h3 with | intro _ hps =>
    rcases hps.1 with hbc | hnp
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . rw [hnp.1]; exact hnp.2
  | sub _ hnd he hnc ih =>
    rw [IsNormalizedVSSDDAt, hnd] at ih
    cases ih with | intro _ h1 => cases h1 with | intro _ h2 =>
    cases h2.2.1 _ he with | intro _ h3 => cases h3 with | intro _ hps =>
    rcases hps.2 with hbc | hns
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . rw [hns.1]; exact hns.2

/-- Helper: semantic and normalization specification of `evalBaseKeyOp`. -/
private theorem evalBaseKeyOp_spec {n : Nat} {v : Vtree n} {nodes1 nodes2 acc : List VSSDDNode}
    (op : Bool -> Bool -> Bool) {k1 k2 idx off : Nat}
    (hk1 : k1 < 4) (hk2 : k2 < 4)
    (hr1 : NormKeyRespects v nodes1 k1 off) (hr2 : NormKeyRespects v nodes2 k2 off)
    (hnd : acc[idx]? = some (evalBaseKeyOp op k1 k2)) :
    IsNormalizedVSSDDAt v acc idx off /\
    forall x : Fin n -> Bool,
      evalVSSDDAt v acc x idx off = op (evalNormKey v nodes1 x k1 off) (evalNormKey v nodes2 x k2 off) := by
  by_cases hconst : k1 < 2 /\ k2 < 2
  . have hv1 : baseKeyVal k1 false = baseKeyVal k1 true := by
      rcases (by omega : k1 = 0 \/ k1 = 1) with rfl | rfl <;> rfl
    have hv2 : baseKeyVal k2 false = baseKeyVal k2 true := by
      rcases (by omega : k2 = 0 \/ k2 = 1) with rfl | rfl <;> rfl
    have hndC : acc[idx]? = some (.const (op (baseKeyVal k1 false) (baseKeyVal k2 false))) := by
      rw [hnd]; unfold evalBaseKeyOp; dsimp only; rw [hv1, hv2]; simp
    refine And.intro (by rw [IsNormalizedVSSDDAt, hndC]; trivial) (fun x => ?_)
    rw [evalVSSDDAt_const _ _ _ hndC]
    rcases (by omega : k1 = 0 \/ k1 = 1) with rfl | rfl <;>
      rcases (by omega : k2 = 0 \/ k2 = 1) with rfl | rfl <;> rfl
  . have hleaf : exists var : Fin n, vtreeNodeAtId v off = some (.leaf var) := by
      rcases (by omega : k1 = 2 \/ k1 = 3 \/ k2 = 2 \/ k2 = 3) with rfl | rfl | rfl | rfl
      . exact hr1
      . exact hr1
      . exact hr2
      . exact hr2
    cases hleaf with | intro var hvar =>
    have he1 : forall x : Fin n -> Bool, evalNormKey v nodes1 x k1 off = baseKeyVal k1 (x var) := fun x => by
      rcases (by omega : k1 = 0 \/ k1 = 1 \/ k1 = 2 \/ k1 = 3) with rfl | rfl | rfl | rfl <;>
        simp [evalNormKey, hvar, baseKeyVal]
    have he2 : forall x : Fin n -> Bool, evalNormKey v nodes2 x k2 off = baseKeyVal k2 (x var) := fun x => by
      rcases (by omega : k2 = 0 \/ k2 = 1 \/ k2 = 2 \/ k2 = 3) with rfl | rfl | rfl | rfl <;>
        simp [evalNormKey, hvar, baseKeyVal]
    by_cases heq : (op (baseKeyVal k1 false) (baseKeyVal k2 false) ==
        op (baseKeyVal k1 true) (baseKeyVal k2 true)) = true
    . have hft : op (baseKeyVal k1 false) (baseKeyVal k2 false) =
          op (baseKeyVal k1 true) (baseKeyVal k2 true) := by simpa using heq
      have hndC : acc[idx]? = some (.const (op (baseKeyVal k1 false) (baseKeyVal k2 false))) := by
        rw [hnd]; unfold evalBaseKeyOp; dsimp only; simp only [heq, ite_true]
      refine And.intro (by rw [IsNormalizedVSSDDAt, hndC]; trivial) (fun x => ?_)
      rw [evalVSSDDAt_const _ _ _ hndC, he1 x, he2 x]
      cases x var
      . rfl
      . exact hft
    . have hne : Ne (op (baseKeyVal k1 false) (baseKeyVal k2 false))
          (op (baseKeyVal k1 true) (baseKeyVal k2 true)) := by
        intro h; exact heq (by simp [h])
      have hndL : acc[idx]? = some (.lit (op (baseKeyVal k1 true) (baseKeyVal k2 true))) := by
        rw [hnd]; unfold evalBaseKeyOp; dsimp only
        simp only [Bool.eq_false_iff.2 heq, Bool.false_eq_true, ite_false]
      refine And.intro (by rw [IsNormalizedVSSDDAt, hndL]; exact Exists.intro var hvar) (fun x => ?_)
      rw [evalVSSDDAt_lit _ _ _ hndL hvar, he1 x, he2 x]
      cases hx : x var
      . cases hF : op (baseKeyVal k1 false) (baseKeyVal k2 false) <;>
          cases hT : op (baseKeyVal k1 true) (baseKeyVal k2 true) <;> simp_all
      . cases hT : op (baseKeyVal k1 true) (baseKeyVal k2 true) <;> rfl

/-- Helper: filtering a pairwise-disjoint predicate list preserves pairwise disjointness. -/
private theorem filterMap_row_disj {alpha : Type} (pred : alpha -> Bool) (keep : alpha -> Bool)
    (M : List alpha)
    (hDM : forall u u' : Fin M.length, u.val < u'.val -> Not (pred M[u] = true /\ pred M[u'] = true)) :
    forall (u u' : Fin (M.filterMap fun a => if keep a then some a else none).length),
      u.val < u'.val ->
      Not (pred ((M.filterMap fun a => if keep a then some a else none)[u]) = true /\
           pred ((M.filterMap fun a => if keep a then some a else none)[u']) = true) := by
  induction M with
  | nil => intro u _ _; exact False.elim (Nat.not_lt_zero u.val u.isLt)
  | cons b1 rest ih =>
    intro u u' huu h2b
    have hDMrest : forall p q : Fin rest.length, p.val < q.val ->
        Not (pred rest[p] = true /\ pred rest[q] = true) := fun p q hpq =>
      hDM (Fin.mk (p.val + 1) (Nat.succ_lt_succ p.isLt))
        (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) (Nat.succ_lt_succ hpq)
    by_cases hcb : keep b1 = true
    . let tailR := rest.filterMap fun a => if keep a then some a else none
      have hfmEq : ((b1 :: rest).filterMap fun a => if keep a then some a else none) = b1 :: tailR := by
        simp [hcb, tailR]
      have hlenEq : ((b1 :: rest).filterMap fun a => if keep a then some a else none).length =
          tailR.length + 1 := by rw [hfmEq, List.length_cons]
      have hget0 : forall (x : Fin ((b1 :: rest).filterMap fun a => if keep a then some a else none).length),
          x.val = 0 -> ((b1 :: rest).filterMap fun a => if keep a then some a else none)[x] = b1 := by
        intro x hx
        have h' : ((b1 :: rest).filterMap fun a => if keep a then some a else none)[x.val]'(x.isLt) =
            (b1 :: tailR)[x.val]'(by rw [<- hfmEq]; exact x.isLt) := by
          congr 1
        rw [Fin.getElem_fin]; simpa [hx] using h'
      have hgetS : forall (x : Fin ((b1 :: rest).filterMap fun a => if keep a then some a else none).length)
          (k : Nat) (hk : k < tailR.length), x.val = k + 1 ->
          ((b1 :: rest).filterMap fun a => if keep a then some a else none)[x] = tailR[k]'hk := by
        intro x k hk hx
        have h' : ((b1 :: rest).filterMap fun a => if keep a then some a else none)[x.val]'(x.isLt) =
            (b1 :: tailR)[x.val]'(by rw [<- hfmEq]; exact x.isLt) := by
          congr 1
        rw [Fin.getElem_fin]; simpa [hx] using h'
      cases hu : u.val with
      | zero =>
        cases hu' : u'.val with
        | zero => omega
        | succ k' =>
          have hk'Lt : k' < tailR.length := by have := u'.isLt; omega
          have hmemK : Membership.mem tailR (tailR[k']'hk'Lt) := List.getElem_mem hk'Lt
          cases List.mem_filterMap.1 hmemK with | intro b2 hb2 =>
          cases List.getElem_of_mem hb2.1 with | intro q2 hq2 => cases hq2 with | intro hq2Lt hq2Eq =>
          have h1eq : pred b1 = true := by rw [<- hget0 u hu]; exact h2b.1
          have h2eq : pred b2 = true := by
            have htmp := h2b.2
            rw [hgetS u' k' hk'Lt hu'] at htmp
            by_cases hcb2 : keep b2 = true
            . simp only [hcb2, ite_true, Option.some.injEq] at hb2
              rw [<- hb2.2] at htmp; exact htmp
            . simp [hcb2] at hb2
          exact hDM (Fin.mk 0 (Nat.zero_lt_succ _))
            (Fin.mk (q2 + 1) (Nat.succ_lt_succ hq2Lt)) (Nat.zero_lt_succ _)
            (And.intro h1eq (by simp [hq2Eq, h2eq]))
      | succ k1' =>
        cases hu' : u'.val with
        | zero => omega
        | succ k2' =>
          have hk1Lt : k1' < tailR.length := by have := u.isLt; omega
          have hk2Lt : k2' < tailR.length := by have := u'.isLt; omega
          exact ih hDMrest (Fin.mk k1' hk1Lt) (Fin.mk k2' hk2Lt) (by dsimp only; omega)
            (And.intro (by rw [Fin.getElem_fin, <- hgetS u k1' hk1Lt hu]; exact h2b.1)
              (by rw [Fin.getElem_fin, <- hgetS u' k2' hk2Lt hu']; exact h2b.2))
    . let tailR := rest.filterMap fun a => if keep a then some a else none
      have hfmEq : ((b1 :: rest).filterMap fun a => if keep a then some a else none) = tailR := by
        simp [Bool.eq_false_iff.2 hcb, tailR]
      have hlenEq : ((b1 :: rest).filterMap fun a => if keep a then some a else none).length =
          tailR.length := by rw [hfmEq]
      have huLt : u.val < tailR.length := by have := u.isLt; omega
      have hu'Lt : u'.val < tailR.length := by have := u'.isLt; omega
      have hget : forall (x : Fin ((b1 :: rest).filterMap fun a => if keep a then some a else none).length)
          (hx : x.val < tailR.length),
          ((b1 :: rest).filterMap fun a => if keep a then some a else none)[x] = tailR[x.val]'hx := by
        intro x hx; congr 1
      exact ih hDMrest (Fin.mk u.val huLt) (Fin.mk u'.val hu'Lt) huu
        (And.intro (by rw [Fin.getElem_fin, <- hget u huLt]; exact h2b.1)
          (by rw [Fin.getElem_fin, <- hget u' hu'Lt]; exact h2b.2))

/-- Helper: filtered Cartesian product of two pairwise-disjoint predicate lists is pairwise disjoint. -/
private theorem normApply_disj_list {alpha beta : Type}
    (p1 : alpha -> Bool) (p2 : beta -> Bool) (keep : alpha -> beta -> Bool)
    (L1 : List alpha) (L2 : List beta)
    (hD1 : forall i j : Fin L1.length, i.val < j.val -> Not (p1 L1[i] = true /\ p1 L1[j] = true))
    (hD2 : forall i j : Fin L2.length, i.val < j.val -> Not (p2 L2[i] = true /\ p2 L2[j] = true)) :
    forall (i j : Fin (L1.flatMap fun a => L2.filterMap fun b =>
        if keep a b then some (a, b) else none).length),
      i.val < j.val ->
      Not ((p1 (L1.flatMap fun a => L2.filterMap fun b =>
              if keep a b then some (a, b) else none)[i].1 = true /\
            p2 (L1.flatMap fun a => L2.filterMap fun b =>
              if keep a b then some (a, b) else none)[i].2 = true) /\
           (p1 (L1.flatMap fun a => L2.filterMap fun b =>
              if keep a b then some (a, b) else none)[j].1 = true /\
            p2 (L1.flatMap fun a => L2.filterMap fun b =>
              if keep a b then some (a, b) else none)[j].2 = true)) := by
  induction L1 with
  | nil => intro i _ _; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | cons a1 rest1 ih1 =>
    intro i j hij hbb
    let row := L2.filterMap fun b => if keep a1 b then some (a1, b) else none
    let tail := rest1.flatMap fun a => L2.filterMap fun b => if keep a b then some (a, b) else none
    have hfl : (a1 :: rest1).flatMap (fun a => L2.filterMap fun b =>
        if keep a b then some (a, b) else none) = row ++ tail := rfl
    have hbb' : (p1 (row ++ tail)[i.val].1 = true /\ p2 (row ++ tail)[i.val].2 = true) /\
        (p1 (row ++ tail)[j.val].1 = true /\ p2 (row ++ tail)[j.val].2 = true) := hbb
    by_cases hj : j.val < row.length
    . have hi : i.val < row.length := by omega
      have h1b : p2 row[i.val].2 = true := by
        have := hbb'.1.2; rw [List.getElem_append_left hi] at this; exact this
      have h2b : p2 row[j.val].2 = true := by
        have := hbb'.2.2; rw [List.getElem_append_left hj] at this; exact this
      let rowB := L2.filterMap fun b => if keep a1 b then some b else none
      have hrowEq : row = rowB.map (fun b => (a1, b)) := by
        unfold row rowB
        rw [List.map_filterMap]
        apply List.filterMap_congr; intro b _
        by_cases hc : keep a1 b = true <;> simp [hc]
      have hlenR : row.length = rowB.length := by rw [hrowEq, List.length_map]
      have hiB : i.val < rowB.length := by omega
      have hjB : j.val < rowB.length := by omega
      have h1b' : p2 rowB[i.val] = true := by
        have hge : row[i.val] = (a1, rowB[i.val]) := by
          have := List.getElem_map (f := fun b => (a1, b)) (l := rowB) (i := i.val) (h := by simp [hiB])
          have hEq : row[i.val]'hi = (rowB.map fun b => (a1, b))[i.val]'(by rw [<- hrowEq]; exact hi) := by
            congr 1
          exact hEq.trans this
        rw [hge] at h1b; exact h1b
      have h2b' : p2 rowB[j.val] = true := by
        have hge : row[j.val] = (a1, rowB[j.val]) := by
          have := List.getElem_map (f := fun b => (a1, b)) (l := rowB) (i := j.val) (h := by simp [hjB])
          have hEq : row[j.val]'hj = (rowB.map fun b => (a1, b))[j.val]'(by rw [<- hrowEq]; exact hj) := by
            congr 1
          exact hEq.trans this
        rw [hge] at h2b; exact h2b
      exact filterMap_row_disj p2 (keep a1) L2 hD2 (Fin.mk i.val hiB) (Fin.mk j.val hjB) hij
        (And.intro h1b' h2b')
    . by_cases hi : i.val < row.length
      . have hlenFl : ((a1 :: rest1).flatMap fun a => L2.filterMap fun b =>
            if keep a b then some (a, b) else none).length = row.length + tail.length := by
          rw [hfl, List.length_append]
        have hjT : j.val - row.length < tail.length := by have := j.isLt; omega
        have hmemR : Membership.mem row row[i.val] := List.getElem_mem hi
        cases List.mem_filterMap.1 hmemR with | intro b1 hb1 =>
        have hrow1 : row[i.val].1 = a1 := by
          by_cases hc : keep a1 b1 = true
          . simp [hc] at hb1; rw [<- hb1.2]
          . simp [hc] at hb1
        have hmemT : Membership.mem tail tail[j.val - row.length] := List.getElem_mem hjT
        cases List.mem_flatMap.1 hmemT with | intro a2 ha2 =>
        cases List.mem_filterMap.1 ha2.2 with | intro b2 hb2 =>
        have htail1 : tail[j.val - row.length].1 = a2 := by
          by_cases hc : keep a2 b2 = true
          . simp [hc] at hb2; rw [<- hb2.2]
          . simp [hc] at hb2
        cases List.getElem_of_mem ha2.1 with | intro q1 hq1 => cases hq1 with | intro hq1Lt hq1Eq =>
        have h1a : p1 a1 = true := by
          have := hbb'.1.1; rw [List.getElem_append_left hi, hrow1] at this; exact this
        have h2a : p1 a2 = true := by
          have := hbb'.2.1; rw [List.getElem_append_right (by omega), htail1] at this; exact this
        exact hD1 (Fin.mk 0 (Nat.zero_lt_succ _))
          (Fin.mk (q1 + 1) (Nat.succ_lt_succ hq1Lt)) (Nat.zero_lt_succ _)
          (And.intro h1a (by simp [hq1Eq, h2a]))
      . have hlenFl : ((a1 :: rest1).flatMap fun a => L2.filterMap fun b =>
            if keep a b then some (a, b) else none).length = row.length + tail.length := by
          rw [hfl, List.length_append]
        have hiT : i.val - row.length < tail.length := by have := i.isLt; omega
        have hjT : j.val - row.length < tail.length := by have := j.isLt; omega
        have hD1rest : forall p q : Fin rest1.length, p.val < q.val ->
            Not (p1 rest1[p] = true /\ p1 rest1[q] = true) := fun p q hpq =>
          hD1 (Fin.mk (p.val + 1) (Nat.succ_lt_succ p.isLt))
            (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) (Nat.succ_lt_succ hpq)
        have h1a := hbb'.1; have h2a := hbb'.2
        rw [List.getElem_append_right (by omega)] at h1a
        rw [List.getElem_append_right (by omega)] at h2a
        exact ih1 hD1rest (Fin.mk (i.val - row.length) hiT)
          (Fin.mk (j.val - row.length) hjT) (by dsimp only; omega) (And.intro h1a h2a)

/-- Helper: semantic, partition, and normalization properties of `normExpand G.nodes k` at
an internal vtree node `ID^{-1}(off) = .node l r`. -/
private theorem normExpand_spec {n : Nat} {v l r : Vtree n} {G : VSSDD} {k off : Nat}
    (hlr : vtreeNodeAtId v off = some (.node l r))
    (_hk : k < normKeyCount G.nodes) (hnl : Ne k 2 /\ Ne k 3)
    (hrk : NormKeyRespects v G.nodes k off) :
    (forall e, Membership.mem (normExpand G.nodes k) e ->
      NormKeyRespects v G.nodes e.1 (off + 1) /\
      NormKeyRespects v G.nodes e.2.1 (off + (1 + vtreeNodeCount l)) /\
      (e.2.1 < 2 -> e.2.2 = 0) /\
      (2 <= e.2.1 -> e.2.2 = 1 + vtreeNodeCount l)) /\
    (forall x, exists e, Membership.mem (normExpand G.nodes k) e /\
      evalNormKey v G.nodes x e.1 (off + 1) = true) /\
    (forall e e' x, Membership.mem (normExpand G.nodes k) e ->
      Membership.mem (normExpand G.nodes k) e' ->
      evalNormKey v G.nodes x e.1 (off + 1) = true ->
      evalNormKey v G.nodes x e'.1 (off + 1) = true ->
      evalNormKey v G.nodes x e.2.1 (off + (1 + vtreeNodeCount l)) =
        evalNormKey v G.nodes x e'.2.1 (off + (1 + vtreeNodeCount l))) /\
    (forall x, evalNormKey v G.nodes x k off =
      (normExpand G.nodes k).any (fun e =>
        evalNormKey v G.nodes x e.1 (off + 1) &&
        evalNormKey v G.nodes x e.2.1 (off + (1 + vtreeNodeCount l)))) /\
    (forall x (i j : Fin (normExpand G.nodes k).length), i.val < j.val ->
      Not (evalNormKey v G.nodes x (normExpand G.nodes k)[i].1 (off + 1) = true /\
           evalNormKey v G.nodes x (normExpand G.nodes k)[j].1 (off + 1) = true)) := by
  match k with
  | 0 =>
    refine And.intro (fun e he => by simp [normExpand] at he; subst he; simp [NormKeyRespects])
      (And.intro (fun _ => Exists.intro (0, 0, 0) (And.intro (by simp [normExpand]) rfl))
        (And.intro (fun e e' _ he he' _ _ => by simp [normExpand] at he he'; subst he; subst he'; rfl)
          (And.intro (fun _ => by simp [normExpand, evalNormKey])
            (fun _ i j hij => by have := i.isLt; have := j.isLt; simp [normExpand] at *; omega))))
  | 1 =>
    refine And.intro (fun e he => by simp [normExpand] at he; subst he; simp [NormKeyRespects])
      (And.intro (fun _ => Exists.intro (0, 1, 0) (And.intro (by simp [normExpand]) rfl))
        (And.intro (fun e e' _ he he' _ _ => by simp [normExpand] at he he'; subst he; subst he'; rfl)
          (And.intro (fun _ => by simp [normExpand, evalNormKey])
            (fun _ i j hij => by have := i.isLt; have := j.isLt; simp [normExpand] at *; omega))))
  | 2 => exact absurd rfl hnl.1
  | 3 => exact absurd rfl hnl.2
  | k' + 4 =>
    cases hrk with | intro idx hidx =>
    have hmem := (mem_nonemptyDecompIds_iff G.nodes idx).1 (List.mem_of_getElem? hidx.1)
    cases hmem.2 with | intro elems hde =>
    have hn := hidx.2; rw [IsNormalizedVSSDDAt, hde.1] at hn
    cases hn with | intro l' hl' => cases hl' with | intro r' hr' =>
    have hlrEq : Vtree.node l' r' = Vtree.node l r := by
      rw [hlr] at hr'; simp only [Option.some.injEq] at hr'; exact hr'.1.symm
    cases hlrEq
    have hltEl : forall el, Membership.mem elems el -> el.prime < idx /\ el.sub < idx :=
      fun el hel => by
        cases hr'.2.1 el hel with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
    have hexEq : normExpand G.nodes (k' + 4) =
        elems.map (fun el =>
          let sk := normKeyOf G.nodes el.sub
          (normKeyOf G.nodes el.prime, sk, if sk < 2 then 0 else el.subDelta)) := by
      simp [normExpand, hidx.1, hde.1]
    have hElEval : forall el x, Membership.mem elems el ->
        evalNormKey v G.nodes x (normKeyOf G.nodes el.prime) (off + 1) =
          evalVSSDDAt v G.nodes x el.prime (off + el.primeDelta) /\
        evalNormKey v G.nodes x (normKeyOf G.nodes el.sub) (off + (1 + vtreeNodeCount l)) =
          evalVSSDDAt v G.nodes x el.sub (off + el.subDelta) := fun el x hel => by
      cases hr'.2.1 el hel with | intro _ h1 => cases h1 with | intro _ hps =>
      constructor
      . rcases hps.1 with hbc | hnp
        . cases hbc with | intro b hb =>
          rw [evalVSSDDAt_const _ _ _ hb]; cases b <;> simp [normKeyOf, hb, evalNormKey]
        . rw [hnp.1]; exact evalNormKey_normKeyOf hnp.2.respectsAt x
      . rcases hps.2 with hbc | hns
        . cases hbc with | intro b hb =>
          rw [evalVSSDDAt_const _ _ _ hb]; cases b <;> simp [normKeyOf, hb, evalNormKey]
        . rw [hns.1]; exact evalNormKey_normKeyOf hns.2.respectsAt x
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    . intro e he; rw [hexEq] at he
      cases List.mem_map.1 he with | intro el hel =>
      rw [<- hel.2]; dsimp only
      cases hr'.2.1 el hel.1 with | intro _ h1 => cases h1 with | intro _ hps =>
      refine And.intro ?_ (And.intro ?_ (And.intro (fun hlt2 => by simp [hlt2]) (fun hge2 => ?_)))
      . rcases hps.1 with hbc | hnp
        . cases hbc with | intro b hb => cases b <;> simp [normKeyOf, hb, NormKeyRespects]
        . exact normKeyRespects_of_normalized hnp.2
      . rcases hps.2 with hbc | hns
        . cases hbc with | intro b hb => cases b <;> simp [normKeyOf, hb, NormKeyRespects]
        . exact normKeyRespects_of_normalized hns.2
      . rcases hps.2 with hbc | hns
        . cases hbc with | intro b hb =>
          exfalso; cases b <;> simp [normKeyOf, hb] at hge2
        . have hnot2 : Not (normKeyOf G.nodes el.sub < 2) := by omega
          simp [hnot2, hns.1]
    . intro x
      cases hr'.2.2.2.2 x with | intro el hel =>
      refine Exists.intro (normKeyOf G.nodes el.prime, normKeyOf G.nodes el.sub,
          if normKeyOf G.nodes el.sub < 2 then 0 else el.subDelta)
        (And.intro (by rw [hexEq]; exact List.mem_map.2 (Exists.intro el (And.intro hel.1 rfl))) ?_)
      rw [(hElEval el x hel.1).1]; exact hel.2
    . intro e e' x he he' hpe hpe'
      rw [hexEq] at he he'
      cases List.mem_map.1 he with | intro el hel =>
      cases List.mem_map.1 he' with | intro el' hel' =>
      rw [<- hel.2] at hpe; rw [<- hel.2]
      rw [<- hel'.2] at hpe'; rw [<- hel'.2]
      dsimp only at hpe hpe'; dsimp only
      rw [(hElEval el x hel.1).1] at hpe; rw [(hElEval el' x hel'.1).1] at hpe'
      cases List.getElem_of_mem hel.1 with | intro a ha => cases ha with | intro haLt haEq =>
      cases List.getElem_of_mem hel'.1 with | intro b hb => cases hb with | intro hbLt hbEq =>
      have hab : a = b := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        . exact hr'.2.2.2.1 (Fin.mk a haLt) (Fin.mk b hbLt) hlt x
            (And.intro (by simp only [Fin.getElem_fin, haEq]; exact hpe)
              (by simp only [Fin.getElem_fin, hbEq]; exact hpe'))
        . exact hr'.2.2.2.1 (Fin.mk b hbLt) (Fin.mk a haLt) hgt x
            (And.intro (by simp only [Fin.getElem_fin, hbEq]; exact hpe')
              (by simp only [Fin.getElem_fin, haEq]; exact hpe))
      subst hab; rw [<- haEq, hbEq]
    . intro x
      have hlhs : evalNormKey v G.nodes x (k' + 4) off = evalVSSDDAt v G.nodes x idx off := by
        unfold evalNormKey; simp only [hidx.1]
      rw [hlhs, evalVSSDDAt_decomp hde.1 hltEl, hexEq, List.any_map]
      apply vssdd_any_congr; intro el hel
      dsimp only [Function.comp_apply]
      rw [(hElEval el x hel).1, (hElEval el x hel).2]
    . intro x i j hij h2
      have hlenHex : (normExpand G.nodes (k' + 4)).length = elems.length := by
        rw [hexEq, List.length_map]
      have hiLt : i.val < elems.length := by have := i.isLt; omega
      have hjLt : j.val < elems.length := by have := j.isLt; omega
      have hgetExp : forall u (hu : u < (normExpand G.nodes (k' + 4)).length) (hu' : u < elems.length),
          ((normExpand G.nodes (k' + 4))[u]'hu).1 = normKeyOf G.nodes elems[u].prime := by
        intro u hu hu'
        have hEq : (normExpand G.nodes (k' + 4))[u]'hu =
            (elems.map (fun el =>
              let sk := normKeyOf G.nodes el.sub
              (normKeyOf G.nodes el.prime, sk, if sk < 2 then 0 else el.subDelta)))[u]'(by
                rw [<- hexEq]; exact hu) := by congr 1
        rw [hEq, List.getElem_map]
      have hi1 : evalNormKey v G.nodes x (normKeyOf G.nodes elems[i.val].prime) (off + 1) = true := by
        have := h2.1; rw [Fin.getElem_fin, hgetExp i.val i.isLt hiLt] at this; exact this
      have hj1 : evalNormKey v G.nodes x (normKeyOf G.nodes elems[j.val].prime) (off + 1) = true := by
        have := h2.2; rw [Fin.getElem_fin, hgetExp j.val j.isLt hjLt] at this; exact this
      rw [(hElEval elems[i.val] x (List.getElem_mem hiLt)).1] at hi1
      rw [(hElEval elems[j.val] x (List.getElem_mem hjLt)).1] at hj1
      exact hr'.2.2.2.1 (Fin.mk i.val hiLt) (Fin.mk j.val hjLt) hij x (And.intro hi1 hj1)

/-- Helper: main topological induction for `vssddApplyNorm`, proving normalization and exact
semantics for every entry `pairIdx < 2 * K1 * K2` of the apply table. -/
private theorem normApply_main {n : Nat} {v : Vtree n}
    (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD}
    (h1 : IsNormalizedVSSDD v G1) (h2 : IsNormalizedVSSDD v G2)
    (pairIdx off : Nat) (hltTot : pairIdx < 2 * normKeyCount G1.nodes * normKeyCount G2.nodes)
    (hr1 : NormKeyRespects v G1.nodes (pairIdx / 2 / normKeyCount G2.nodes) off)
    (hr2 : NormKeyRespects v G2.nodes (pairIdx / 2 % normKeyCount G2.nodes) off) :
    IsNormalizedVSSDDAt v (vssddApplyNorm op G1 G2).nodes pairIdx off /\
    forall x : Fin n -> Bool,
      evalVSSDDAt v (vssddApplyNorm op G1 G2).nodes x pairIdx off =
        (if pairIdx % 2 == 1 then op else Bool.and)
          (evalNormKey v G1.nodes x (pairIdx / 2 / normKeyCount G2.nodes) off)
          (evalNormKey v G2.nodes x (pairIdx / 2 % normKeyCount G2.nodes) off) := by
  let K1 := normKeyCount G1.nodes
  let K2 := normKeyCount G2.nodes
  let R := vssddApplyNorm op G1 G2
  have hwfR : R.WellFormed := vssddApplyNorm_wellFormed op h1.2.1 h2.2.1
  have h2assoc : 2 * K1 * K2 = 2 * (K1 * K2) := Nat.mul_assoc 2 K1 K2
  induction pairIdx using Nat.strong_induction_on generalizing off with
  | h pairIdx ih =>
      let isOp := pairIdx % 2 == 1
      let curOp := if isOp then op else Bool.and
      let q := pairIdx / 2
      let k1 := q / K2
      let k2 := q % K2
      have hK1 : 4 <= K1 := by unfold K1 normKeyCount; omega
      have hK2 : 4 <= K2 := by unfold K2 normKeyCount; omega
      have hqLt : q < K1 * K2 := by
        dsimp only [q, K1, K2]
        rw [Nat.mul_assoc] at hltTot
        omega
      have hk1Lt : k1 < K1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqLt)
      have hk2Lt : k2 < K2 := Nat.mod_lt q (by omega)
      have hnd : R.nodes[pairIdx]? =
          some (normApplyStep op G1 G2 K2 (normApplyBuild op G1 G2 K2 pairIdx) pairIdx) :=
        normApplyBuild_getElem op G1 G2 K2 hltTot
      by_cases hbase : (k1 < 4 && k2 < 4) = true
      . have hk14 : k1 < 4 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbase).1
        have hk24 : k2 < 4 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbase).2
        have hndBase : R.nodes[pairIdx]? = some (evalBaseKeyOp curOp k1 k2) := by
          rw [hnd]; unfold normApplyStep; dsimp only
          simp only [show (pairIdx / 2 / K2 < 4 && pairIdx / 2 % K2 < 4) = true from hbase, ite_true]
          rfl
        exact evalBaseKeyOp_spec curOp hk14 hk24 hr1 hr2 hndBase
      . have hge4 : 4 <= k1 \/ 4 <= k2 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
          by_contra hlt4; exact hbase (And.intro (by omega) (by omega))
        have hnodeLR : exists l r : Vtree n, vtreeNodeAtId v off = some (.node l r) := by
          rcases hge4 with h41 | h42
          . have hk1Eq : k1 = (k1 - 4) + 4 := by omega
            have hr1' : NormKeyRespects v G1.nodes ((k1 - 4) + 4) off := by rw [<- hk1Eq]; exact hr1
            cases hr1' with | intro idx1 hidx1 =>
            have hmem := (mem_nonemptyDecompIds_iff G1.nodes idx1).1
              (List.mem_of_getElem? hidx1.1)
            cases hmem.2 with | intro elems1 he1 =>
            have hn1 := hidx1.2; rw [IsNormalizedVSSDDAt, he1.1] at hn1
            cases hn1 with | intro l hl => cases hl with | intro r hr =>
            exact Exists.intro l (Exists.intro r hr.1)
          . have hk2Eq : k2 = (k2 - 4) + 4 := by omega
            have hr2' : NormKeyRespects v G2.nodes ((k2 - 4) + 4) off := by rw [<- hk2Eq]; exact hr2
            cases hr2' with | intro idx2 hidx2 =>
            have hmem := (mem_nonemptyDecompIds_iff G2.nodes idx2).1
              (List.mem_of_getElem? hidx2.1)
            cases hmem.2 with | intro elems2 he2 =>
            have hn2 := hidx2.2; rw [IsNormalizedVSSDDAt, he2.1] at hn2
            cases hn2 with | intro l hl => cases hl with | intro r hr =>
            exact Exists.intro l (Exists.intro r hr.1)
        cases hnodeLR with | intro l hl => cases hl with | intro r hlr =>
        have hnotLit : (k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3) = false := by
          apply Bool.eq_false_iff.2; intro hlit
          simp only [Bool.or_eq_true, beq_iff_eq] at hlit
          have hleaf : exists var, vtreeNodeAtId v off = some (.leaf var) := by
            rcases hlit with ((hk | hk) | hk) | hk
            . change NormKeyRespects v G1.nodes k1 off at hr1; rw [hk] at hr1; exact hr1
            . change NormKeyRespects v G1.nodes k1 off at hr1; rw [hk] at hr1; exact hr1
            . change NormKeyRespects v G2.nodes k2 off at hr2; rw [hk] at hr2; exact hr2
            . change NormKeyRespects v G2.nodes k2 off at hr2; rw [hk] at hr2; exact hr2
          cases hleaf with | intro var hvar => rw [hlr] at hvar; cases hvar
        have hnotLit1 : Ne k1 2 /\ Ne k1 3 := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotLit
          exact And.intro hnotLit.1.1.1 hnotLit.1.1.2
        have hnotLit2 : Ne k2 2 /\ Ne k2 3 := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotLit
          exact And.intro hnotLit.1.2 hnotLit.2
        let acc := normApplyBuild op G1 G2 K2 pairIdx
        have hpref : exists tail, R.nodes = acc ++ tail :=
          normApplyBuild_prefix op G1 G2 K2 (Nat.le_of_lt hltTot)
        have haccLen : acc.length = pairIdx := normApplyBuild_length op G1 G2 K2 pairIdx
        have hndDecomp : R.nodes[pairIdx]? = some (.decomp (
            (normExpand G1.nodes k1).flatMap fun e1 =>
              (normExpand G2.nodes k2).filterMap fun e2 =>
                let pIdx := normApplyIdx K2 e1.1 e2.1 false
                if vssddConsistentAt acc pIdx then
                  let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
                  let pDelta := if (acc[pIdx]?.map VSSDDNode.isConst).getD true then 0 else 1
                  let sDelta :=
                    if (acc[sIdx]?.map VSSDDNode.isConst).getD true then 0
                    else if e1.2.2 != 0 then e1.2.2 else e2.2.2
                  some (VSSDDElem.mk pIdx pDelta sIdx sDelta)
                else none)) := by
          rw [hnd]; unfold normApplyStep; dsimp only
          simp only [show (pairIdx / 2 / K2 < 4 && pairIdx / 2 % K2 < 4) = false from
              Bool.eq_false_iff.2 hbase,
            show (pairIdx / 2 / K2 == 2 || pairIdx / 2 / K2 == 3 ||
              pairIdx / 2 % K2 == 2 || pairIdx / 2 % K2 == 3) = false from hnotLit,
            Bool.false_eq_true, ite_false]
          rfl
        have hE1 := normExpand_spec hlr hk1Lt hnotLit1 hr1
        have hE2 := normExpand_spec hlr hk2Lt hnotLit2 hr2
        have hPairLt : forall (e1 e2 : Prod Nat (Prod Nat Nat)),
            Membership.mem (normExpand G1.nodes k1) e1 ->
            Membership.mem (normExpand G2.nodes k2) e2 ->
            normApplyIdx K2 e1.1 e2.1 false < pairIdx /\
            normApplyIdx K2 e1.2.1 e2.2.1 isOp < pairIdx := by
          intro e1 e2 he1 he2
          have hb1 := normExpand_key_bound h1.2.1 hk1Lt hnotLit1 e1 he1
          have hb2 := normExpand_key_bound h2.2.1 hk2Lt hnotLit2 e2 he2
          have hpEq : pairIdx = 2 * (k1 * K2 + k2) + (if isOp then 1 else 0) := by
            have hdm : k1 * K2 + k2 = q := by
              have := Nat.div_add_mod q K2; rw [Nat.mul_comm] at this; exact this
            by_cases hp : pairIdx % 2 = 1
            . simp [isOp, hp]; omega
            . have hp0 : pairIdx % 2 = 0 := by omega
              simp [isOp, hp0]; omega
          have hmulStrict : forall a b,
              ((a < k1 /\ b <= k2) \/ (a <= k1 /\ b < k2)) -> a < K1 -> b < K2 ->
              a * K2 + b < k1 * K2 + k2 := by
            intro a b hab ha hb
            rcases hab with hlt1 | hlt2
            . have h1s : a + 1 <= k1 := hlt1.1
              have := Nat.mul_le_mul_right K2 h1s
              simp only [Nat.add_mul, Nat.one_mul] at this; omega
            . have := Nat.mul_le_mul_right K2 hlt2.1; omega
          have hltP : e1.1 * K2 + e2.1 < k1 * K2 + k2 := by
            rcases hge4 with h41 | h42
            . have h1s := hb1.1; simp [h41] at h1s
              have h2le : e2.1 <= k2 := by
                by_cases h42' : 4 <= k2
                . have h2s := hb2.1; simp [h42'] at h2s; omega
                . have h2s := hb2.1; simp [h42'] at h2s; exact h2s.1
              exact hmulStrict _ _ (Or.inl (And.intro h1s.1 h2le)) hb1.2.1 hb2.2.1
            . have h2s := hb2.1; simp [h42] at h2s
              have h1le : e1.1 <= k1 := by
                by_cases h41' : 4 <= k1
                . have h1s := hb1.1; simp [h41'] at h1s; omega
                . have h1s := hb1.1; simp [h41'] at h1s; exact h1s.1
              exact hmulStrict _ _ (Or.inr (And.intro h1le h2s.1)) hb1.2.1 hb2.2.1
          have hltS : e1.2.1 * K2 + e2.2.1 < k1 * K2 + k2 := by
            rcases hge4 with h41 | h42
            . have h1s := hb1.1; simp [h41] at h1s
              have h2le : e2.2.1 <= k2 := by
                by_cases h42' : 4 <= k2
                . have h2s := hb2.1; simp [h42'] at h2s; omega
                . have h2s := hb2.1; simp [h42'] at h2s; exact h2s.2
              exact hmulStrict _ _ (Or.inl (And.intro h1s.2 h2le)) hb1.2.2 hb2.2.2
            . have h2s := hb2.1; simp [h42] at h2s
              have h1le : e1.2.1 <= k1 := by
                by_cases h41' : 4 <= k1
                . have h1s := hb1.1; simp [h41'] at h1s; omega
                . have h1s := hb1.1; simp [h41'] at h1s; exact h1s.2
              exact hmulStrict _ _ (Or.inr (And.intro h1le h2s.2)) hb1.2.2 hb2.2.2
          unfold normApplyIdx
          cases hio : isOp
          . simp only [hio, Bool.false_eq_true, ite_false] at hpEq
            simp only [Bool.false_eq_true, ite_false]; omega
          . simp only [hio, ite_true] at hpEq
            simp only [Bool.false_eq_true, ite_false, ite_true]; omega
        have hDecode : forall a b (flag : Bool), a < K1 -> b < K2 ->
            let p := normApplyIdx K2 a b flag
            (p % 2 == 1) = flag /\ p / 2 / K2 = a /\ p / 2 % K2 = b := by
          intro a b flag ha hb
          unfold normApplyIdx
          have hq : (2 * (a * K2 + b) + (if flag then 1 else 0)) / 2 = a * K2 + b := by
            cases flag
            . simp
            . simp; omega
          have hd : (a * K2 + b) / K2 = a := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; omega
          have hm : (a * K2 + b) % K2 = b := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
          refine And.intro ?_ (And.intro (by rw [hq, hd]) (by rw [hq, hm]))
          cases flag <;> simp
        have hChildIH : forall e1 e2,
            Membership.mem (normExpand G1.nodes k1) e1 ->
            Membership.mem (normExpand G2.nodes k2) e2 ->
            let pIdx := normApplyIdx K2 e1.1 e2.1 false
            let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
            IsNormalizedVSSDDAt v R.nodes pIdx (off + 1) /\
            IsNormalizedVSSDDAt v R.nodes sIdx (off + (1 + vtreeNodeCount l)) /\
            (forall x, evalVSSDDAt v R.nodes x pIdx (off + 1) =
              (evalNormKey v G1.nodes x e1.1 (off + 1) && evalNormKey v G2.nodes x e2.1 (off + 1))) /\
            (forall x, evalVSSDDAt v R.nodes x sIdx (off + (1 + vtreeNodeCount l)) =
              curOp (evalNormKey v G1.nodes x e1.2.1 (off + (1 + vtreeNodeCount l)))
                (evalNormKey v G2.nodes x e2.2.1 (off + (1 + vtreeNodeCount l)))) := by
          intro e1 e2 he1 he2
          have hb1 := normExpand_key_bound h1.2.1 hk1Lt hnotLit1 e1 he1
          have hb2 := normExpand_key_bound h2.2.1 hk2Lt hnotLit2 e2 he2
          have hlt := hPairLt e1 e2 he1 he2
          have hdecP := hDecode e1.1 e2.1 false hb1.2.1 hb2.2.1
          have hdecS := hDecode e1.2.1 e2.2.1 isOp hb1.2.2 hb2.2.2
          have ihP := ih (normApplyIdx K2 e1.1 e2.1 false) hlt.1 (off + 1) (by omega)
            (by rw [hdecP.2.1]; exact (hE1.1 e1 he1).1)
            (by rw [hdecP.2.2]; exact (hE2.1 e2 he2).1)
          have ihS := ih (normApplyIdx K2 e1.2.1 e2.2.1 isOp) hlt.2
            (off + (1 + vtreeNodeCount l)) (by omega)
            (by rw [hdecS.2.1]; exact (hE1.1 e1 he1).2.1)
            (by rw [hdecS.2.2]; exact (hE2.1 e2 he2).2.1)
          rw [hdecP.1, hdecP.2.1, hdecP.2.2] at ihP
          rw [hdecS.1, hdecS.2.1, hdecS.2.2] at ihS
          exact And.intro ihP.1 (And.intro ihS.1 (And.intro (fun x => by simpa using ihP.2 x)
            (fun x => by simpa [curOp] using ihS.2 x)))
        have hConsIff : forall e1 e2,
            Membership.mem (normExpand G1.nodes k1) e1 ->
            Membership.mem (normExpand G2.nodes k2) e2 ->
            (vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) = true <->
              exists x : Fin n -> Bool,
                evalNormKey v G1.nodes x e1.1 (off + 1) = true /\
                evalNormKey v G2.nodes x e2.1 (off + 1) = true) := fun e1 e2 he1 he2 => by
          have hlt := (hPairLt e1 e2 he1 he2).1
          have hch := hChildIH e1 e2 he1 he2
          cases hpref with | intro tail htail =>
          have hceq : vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) =
              vssddConsistentAt R.nodes (normApplyIdx K2 e1.1 e2.1 false) := by
            rw [htail, vssddConsistentAt_append_prefix acc tail _ (by omega)]
          rw [hceq, vssddConsistentAt_iff_sat h1.1 hch.1.respectsAt]
          constructor
          . intro hex; cases hex with | intro x hx =>
            rw [hch.2.2.1 x, Bool.and_eq_true] at hx; exact Exists.intro x hx
          . intro hex; cases hex with | intro x hx =>
            exact Exists.intro x (by rw [hch.2.2.1 x, hx.1, hx.2]; rfl)
        have hAccEq : forall c, c < pairIdx -> acc[c]? = R.nodes[c]? := fun c hc => by
          cases hpref with | intro tail htail =>
          rw [htail, List.getElem?_append_left (by omega)]
        let elems := (normExpand G1.nodes k1).flatMap fun e1 =>
          (normExpand G2.nodes k2).filterMap fun e2 =>
            let pIdx := normApplyIdx K2 e1.1 e2.1 false
            if vssddConsistentAt acc pIdx then
              let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
              let pDelta := if (acc[pIdx]?.map VSSDDNode.isConst).getD true then 0 else 1
              let sDelta :=
                if (acc[sIdx]?.map VSSDDNode.isConst).getD true then 0
                else if e1.2.2 != 0 then e1.2.2 else e2.2.2
              some (VSSDDElem.mk pIdx pDelta sIdx sDelta)
            else none
        have hElemEval : forall e1 e2,
            Membership.mem (normExpand G1.nodes k1) e1 ->
            Membership.mem (normExpand G2.nodes k2) e2 ->
            let pIdx := normApplyIdx K2 e1.1 e2.1 false
            let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
            let pDelta := if (acc[pIdx]?.map VSSDDNode.isConst).getD true then 0 else 1
            let sDelta :=
              if (acc[sIdx]?.map VSSDDNode.isConst).getD true then 0
              else if e1.2.2 != 0 then e1.2.2 else e2.2.2
            ((exists b, R.nodes[pIdx]? = some (.const b)) \/
              (pDelta = 1 /\ IsNormalizedVSSDDAt v R.nodes pIdx (off + 1))) /\
            ((exists b, R.nodes[sIdx]? = some (.const b)) \/
              (sDelta = 1 + vtreeNodeCount l /\
                IsNormalizedVSSDDAt v R.nodes sIdx (off + (1 + vtreeNodeCount l)))) /\
            (forall x, evalVSSDDAt v R.nodes x pIdx (off + pDelta) =
              (evalNormKey v G1.nodes x e1.1 (off + 1) && evalNormKey v G2.nodes x e2.1 (off + 1))) /\
            (forall x, evalVSSDDAt v R.nodes x sIdx (off + sDelta) =
              curOp (evalNormKey v G1.nodes x e1.2.1 (off + (1 + vtreeNodeCount l)))
                (evalNormKey v G2.nodes x e2.2.1 (off + (1 + vtreeNodeCount l)))) := by
          intro e1 e2 he1 he2
          have hlt := hPairLt e1 e2 he1 he2
          have hch := hChildIH e1 e2 he1 he2
          have hP : ((exists b, R.nodes[normApplyIdx K2 e1.1 e2.1 false]? = some (.const b)) \/
              ((if (acc[normApplyIdx K2 e1.1 e2.1 false]?.map VSSDDNode.isConst).getD true then 0 else 1) = 1 /\
                IsNormalizedVSSDDAt v R.nodes (normApplyIdx K2 e1.1 e2.1 false) (off + 1))) /\
              forall x, evalVSSDDAt v R.nodes x (normApplyIdx K2 e1.1 e2.1 false)
                (off + (if (acc[normApplyIdx K2 e1.1 e2.1 false]?.map VSSDDNode.isConst).getD true then 0 else 1)) =
                (evalNormKey v G1.nodes x e1.1 (off + 1) && evalNormKey v G2.nodes x e2.1 (off + 1)) := by
            rw [hAccEq _ hlt.1]
            cases hndP : R.nodes[normApplyIdx K2 e1.1 e2.1 false]? with
            | none =>
              have := hch.1; rw [IsNormalizedVSSDDAt, hndP] at this; exact False.elim this
            | some nd =>
              cases nd with
              | const b =>
                refine And.intro (Or.inl (Exists.intro b rfl)) (fun x => ?_)
                have hcx := hch.2.2.1 x
                rw [evalVSSDDAt_const _ _ _ hndP] at hcx
                rw [evalVSSDDAt_const _ _ _ hndP, hcx]
              | lit _ | decomp _ =>
                dsimp only [Option.map, Option.getD, VSSDDNode.isConst]
                exact And.intro (Or.inr (And.intro rfl hch.1)) hch.2.2.1
          have hS : ((exists b, R.nodes[normApplyIdx K2 e1.2.1 e2.2.1 isOp]? = some (.const b)) \/
              ((if (acc[normApplyIdx K2 e1.2.1 e2.2.1 isOp]?.map VSSDDNode.isConst).getD true then 0
                else if e1.2.2 != 0 then e1.2.2 else e2.2.2) = 1 + vtreeNodeCount l /\
                IsNormalizedVSSDDAt v R.nodes (normApplyIdx K2 e1.2.1 e2.2.1 isOp)
                  (off + (1 + vtreeNodeCount l)))) /\
              forall x, evalVSSDDAt v R.nodes x (normApplyIdx K2 e1.2.1 e2.2.1 isOp)
                (off + (if (acc[normApplyIdx K2 e1.2.1 e2.2.1 isOp]?.map VSSDDNode.isConst).getD true then 0
                  else if e1.2.2 != 0 then e1.2.2 else e2.2.2)) =
                curOp (evalNormKey v G1.nodes x e1.2.1 (off + (1 + vtreeNodeCount l)))
                  (evalNormKey v G2.nodes x e2.2.1 (off + (1 + vtreeNodeCount l))) := by
            rw [hAccEq _ hlt.2]
            cases hndS : R.nodes[normApplyIdx K2 e1.2.1 e2.2.1 isOp]? with
            | none =>
              have := hch.2.1; rw [IsNormalizedVSSDDAt, hndS] at this; exact False.elim this
            | some nd =>
              cases nd with
              | const b =>
                refine And.intro (Or.inl (Exists.intro b rfl)) (fun x => ?_)
                have hcx := hch.2.2.2 x
                rw [evalVSSDDAt_const _ _ _ hndS] at hcx
                rw [evalVSSDDAt_const _ _ _ hndS, hcx]
              | lit _ | decomp _ =>
                have hge2 : 2 <= e1.2.1 \/ 2 <= e2.2.1 := by
                  by_contra hlt2
                  have h1lt2 : e1.2.1 < 2 := by omega
                  have h2lt2 : e2.2.1 < 2 := by omega
                  have hdecS := hDecode e1.2.1 e2.2.1 isOp
                    (normExpand_key_bound h1.2.1 hk1Lt hnotLit1 e1 he1).2.2
                    (normExpand_key_bound h2.2.1 hk2Lt hnotLit2 e2 he2).2.2
                  have hndBase := normApplyBuild_getElem op G1 G2 K2
                    (by omega : normApplyIdx K2 e1.2.1 e2.2.1 isOp < 2 * K1 * K2)
                  have hndS' : R.nodes[normApplyIdx K2 e1.2.1 e2.2.1 isOp]? =
                      some (normApplyStep op G1 G2 K2 _ (normApplyIdx K2 e1.2.1 e2.2.1 isOp)) := hndBase
                  rw [hndS] at hndS'
                  unfold normApplyStep at hndS'; dsimp only at hndS'
                  rw [hdecS.1, hdecS.2.1, hdecS.2.2] at hndS'
                  have hlt4 : (e1.2.1 < 4 && e2.2.1 < 4) = true := by simp; omega
                  simp only [hlt4, ite_true, evalBaseKeyOp] at hndS'
                  rcases (by omega : e1.2.1 = 0 \/ e1.2.1 = 1) with h10 | h11
                  . rcases (by omega : e2.2.1 = 0 \/ e2.2.1 = 1) with h20 | h21
                    . simp [h10, h20, baseKeyVal] at hndS'
                    . simp [h10, h21, baseKeyVal] at hndS'
                  . rcases (by omega : e2.2.1 = 0 \/ e2.2.1 = 1) with h20 | h21
                    . simp [h11, h20, baseKeyVal] at hndS'
                    . simp [h11, h21, baseKeyVal] at hndS'
                have hsdEq : (if e1.2.2 != 0 then e1.2.2 else e2.2.2) = 1 + vtreeNodeCount l := by
                  have hpos := vtreeNodeCount_pos l
                  by_cases h1ne : (e1.2.2 != 0) = true
                  . simp only [h1ne, ite_true]
                    have h1ge2 : 2 <= e1.2.1 := by
                      by_contra h1lt2
                      have h0 := (hE1.1 e1 he1).2.2.1 (by omega)
                      simp [h0] at h1ne
                    exact (hE1.1 e1 he1).2.2.2 h1ge2
                  . simp only [Bool.eq_false_iff.2 h1ne, Bool.false_eq_true, ite_false]
                    have h1eq0 : e1.2.2 = 0 := by simpa using h1ne
                    have h2ge2 : 2 <= e2.2.1 := by
                      rcases hge2 with h1g | h2g
                      . have := (hE1.1 e1 he1).2.2.2 h1g; omega
                      . exact h2g
                    exact (hE2.1 e2 he2).2.2.2 h2ge2
                dsimp only [Option.map, Option.getD, VSSDDNode.isConst]
                simp only [Bool.false_eq_true, ite_false, hsdEq]
                exact And.intro (Or.inr (And.intro trivial hch.2.1)) hch.2.2.2
          exact And.intro hP.1 (And.intro hS.1 (And.intro hP.2 hS.2))
        have hPart : IsVSSDDPartition v R.nodes off elems := by
          refine And.intro ?_ (And.intro ?_ ?_)
          . intro e he
            cases List.mem_flatMap.1 he with | intro e1 he1 =>
            cases List.mem_filterMap.1 he1.2 with | intro e2 he2 =>
            by_cases hcons : vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) = true
            . simp only [hcons, ite_true, Option.some.injEq] at he2
              rw [<- he2.2]; dsimp only
              cases (hConsIff e1 e2 he1.1 he2.1).1 hcons with | intro x hx =>
              refine Exists.intro x ?_
              rw [(hElemEval e1 e2 he1.1 he2.1).2.2.1 x, hx.1, hx.2]; rfl
            . simp [hcons] at he2
          . intro a b hab x hboth
            let flatPairs := (normExpand G1.nodes k1).flatMap fun e1 =>
              (normExpand G2.nodes k2).filterMap fun e2 =>
                if vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) then some (e1, e2) else none
            let mkElem : Prod (Prod Nat (Prod Nat Nat)) (Prod Nat (Prod Nat Nat)) -> VSSDDElem := fun pr =>
              let e1 := pr.1; let e2 := pr.2
              let pIdx := normApplyIdx K2 e1.1 e2.1 false
              let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
              let pDelta := if (acc[pIdx]?.map VSSDDNode.isConst).getD true then 0 else 1
              let sDelta :=
                if (acc[sIdx]?.map VSSDDNode.isConst).getD true then 0
                else if e1.2.2 != 0 then e1.2.2 else e2.2.2
              VSSDDElem.mk pIdx pDelta sIdx sDelta
            have helEq : elems = flatPairs.map mkElem := by
              unfold elems flatPairs
              rw [List.map_flatMap]
              apply congrArg List.flatten
              apply List.map_congr_left
              intro e1 _
              rw [List.map_filterMap]
              apply List.filterMap_congr
              intro e2 _
              by_cases hc : vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) = true
              . simp [hc, mkElem]
              . simp [hc]
            have hlenEl : elems.length = flatPairs.length := by rw [helEq, List.length_map]
            have haLt : a.val < flatPairs.length := by have := a.isLt; omega
            have hbLt : b.val < flatPairs.length := by have := b.isLt; omega
            have hmemFlat : forall u (hu : u < flatPairs.length),
                Membership.mem (normExpand G1.nodes k1) flatPairs[u].1 /\
                Membership.mem (normExpand G2.nodes k2) flatPairs[u].2 := fun u hu => by
              have hm := List.getElem_mem hu
              cases List.mem_flatMap.1 hm with | intro e1 he1 =>
              cases List.mem_filterMap.1 he1.2 with | intro e2 he2 =>
              by_cases hc : vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) = true
              . simp [hc] at he2; rw [<- he2.2]; exact And.intro he1.1 he2.1
              . simp [hc] at he2
            have haMem := hmemFlat a.val haLt
            have hbMem := hmemFlat b.val hbLt
            have haEl : elems[a] = mkElem flatPairs[a.val] := by
              have hEq : elems[a.val]'(a.isLt) =
                  (flatPairs.map mkElem)[a.val]'(by rw [<- helEq]; exact a.isLt) := by congr 1
              exact hEq.trans (List.getElem_map (f := mkElem) (l := flatPairs) (i := a.val) (h := by simp [haLt]))
            have hbEl : elems[b] = mkElem flatPairs[b.val] := by
              have hEq : elems[b.val]'(b.isLt) =
                  (flatPairs.map mkElem)[b.val]'(by rw [<- helEq]; exact b.isLt) := by congr 1
              exact hEq.trans (List.getElem_map (f := mkElem) (l := flatPairs) (i := b.val) (h := by simp [hbLt]))
            have h1b := hboth.1; have h2b := hboth.2
            rw [haEl] at h1b; rw [hbEl] at h2b
            dsimp only [mkElem] at h1b h2b
            rw [(hElemEval _ _ haMem.1 haMem.2).2.2.1 x, Bool.and_eq_true] at h1b
            rw [(hElemEval _ _ hbMem.1 hbMem.2).2.2.1 x, Bool.and_eq_true] at h2b
            have hDL := normApply_disj_list
              (fun e1 => evalNormKey v G1.nodes x e1.1 (off + 1))
              (fun e2 => evalNormKey v G2.nodes x e2.1 (off + 1))
              (fun e1 e2 => vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false))
              (normExpand G1.nodes k1) (normExpand G2.nodes k2)
              (hE1.2.2.2.2 x) (hE2.2.2.2.2 x)
            exact hDL (Fin.mk a.val haLt) (Fin.mk b.val hbLt) hab (And.intro h1b h2b)
          . intro x
            cases hE1.2.1 x with | intro e1 he1 =>
            cases hE2.2.1 x with | intro e2 he2 =>
            have hcons : vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) = true :=
              (hConsIff e1 e2 he1.1 he2.1).2 (Exists.intro x (And.intro he1.2 he2.2))
            let pIdx := normApplyIdx K2 e1.1 e2.1 false
            let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
            let pDelta := if (acc[pIdx]?.map VSSDDNode.isConst).getD true then 0 else 1
            let sDelta :=
              if (acc[sIdx]?.map VSSDDNode.isConst).getD true then 0
              else if e1.2.2 != 0 then e1.2.2 else e2.2.2
            refine Exists.intro (VSSDDElem.mk pIdx pDelta sIdx sDelta) (And.intro ?_ ?_)
            . apply List.mem_flatMap.2
              refine Exists.intro e1 (And.intro he1.1 ?_)
              apply List.mem_filterMap.2
              exact Exists.intro e2 (And.intro he2.1 (by simp [hcons, pIdx, sIdx, pDelta, sDelta]))
            . dsimp only
              rw [(hElemEval e1 e2 he1.1 he2.1).2.2.1 x, he1.2, he2.2]; rfl
        have hNormAt : IsNormalizedVSSDDAt v R.nodes pairIdx off := by
          rw [IsNormalizedVSSDDAt, hndDecomp]
          refine Exists.intro l (Exists.intro r (And.intro hlr (And.intro ?_ hPart)))
          intro e he
          cases List.mem_flatMap.1 he with | intro e1 he1 =>
          cases List.mem_filterMap.1 he1.2 with | intro e2 he2 =>
          by_cases hcons : vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) = true
          . simp only [hcons, ite_true, Option.some.injEq] at he2
            rw [<- he2.2]; dsimp only
            have hlt := hPairLt e1 e2 he1.1 he2.1
            have hev := hElemEval e1 e2 he1.1 he2.1
            exact Exists.intro hlt.1 (Exists.intro hlt.2 (And.intro hev.1 hev.2.1))
          . simp [hcons] at he2
        refine And.intro hNormAt (fun x => ?_)
        rw [evalVSSDDAt_decomp hndDecomp (hwfR.2 _ _ hndDecomp)]
        cases hE1.2.1 x with | intro e1 he1 =>
        cases hE2.2.1 x with | intro e2 he2 =>
        have hcons : vssddConsistentAt acc (normApplyIdx K2 e1.1 e2.1 false) = true :=
          (hConsIff e1 e2 he1.1 he2.1).2 (Exists.intro x (And.intro he1.2 he2.2))
        have hV1 : evalNormKey v G1.nodes x k1 off =
            evalNormKey v G1.nodes x e1.2.1 (off + (1 + vtreeNodeCount l)) := by
          rw [hE1.2.2.2.1 x]
          apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
          constructor
          . intro hex; cases hex with | intro e1' he1' =>
            rw [hE1.2.2.1 e1' e1 x he1'.1 he1.1 he1'.2.1 he1.2] at he1'; exact he1'.2.2
          . intro hsub; exact Exists.intro e1 (And.intro he1.1 (And.intro he1.2 hsub))
        have hV2 : evalNormKey v G2.nodes x k2 off =
            evalNormKey v G2.nodes x e2.2.1 (off + (1 + vtreeNodeCount l)) := by
          rw [hE2.2.2.2.1 x]
          apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
          constructor
          . intro hex; cases hex with | intro e2' he2' =>
            rw [hE2.2.2.1 e2' e2 x he2'.1 he2.1 he2'.2.1 he2.2] at he2'; exact he2'.2.2
          . intro hsub; exact Exists.intro e2 (And.intro he2.1 (And.intro he2.2 hsub))
        rw [hV1, hV2]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
        constructor
        . intro hex; cases hex with | intro e he =>
          cases List.mem_flatMap.1 he.1 with | intro e1' he1' =>
          cases List.mem_filterMap.1 he1'.2 with | intro e2' he2' =>
          by_cases hc : vssddConsistentAt acc (normApplyIdx K2 e1'.1 e2'.1 false) = true
          . simp only [hc, ite_true, Option.some.injEq] at he2'
            rw [<- he2'.2] at he; dsimp only at he
            have hev := hElemEval e1' e2' he1'.1 he2'.1
            rw [hev.2.2.1 x, Bool.and_eq_true] at he
            rw [hev.2.2.2 x] at he
            rw [hE1.2.2.1 e1' e1 x he1'.1 he1.1 he.2.1.1 he1.2,
              hE2.2.2.1 e2' e2 x he2'.1 he2.1 he.2.1.2 he2.2] at he
            exact he.2.2
          . simp [hc] at he2'
        . intro hopT
          let pIdx := normApplyIdx K2 e1.1 e2.1 false
          let sIdx := normApplyIdx K2 e1.2.1 e2.2.1 isOp
          let pDelta := if (acc[pIdx]?.map VSSDDNode.isConst).getD true then 0 else 1
          let sDelta :=
            if (acc[sIdx]?.map VSSDDNode.isConst).getD true then 0
            else if e1.2.2 != 0 then e1.2.2 else e2.2.2
          refine Exists.intro (VSSDDElem.mk pIdx pDelta sIdx sDelta) (And.intro ?_ ?_)
          . apply List.mem_flatMap.2
            refine Exists.intro e1 (And.intro he1.1 ?_)
            apply List.mem_filterMap.2
            exact Exists.intro e2 (And.intro he2.1 (by simp [hcons, pIdx, sIdx, pDelta, sDelta]))
          . dsimp only
            have hev := hElemEval e1 e2 he1.1 he2.1
            rw [hev.2.2.1 x, hev.2.2.2 x, he1.2, he2.2]
            exact And.intro rfl hopT

/-- **Proposition 14 (Normalized `Apply`, Algorithm 1, Repaired):**
given two normalized VS-SDDs `G1`, `G2` respecting valid vtree `v` at the same root offset
`G1.offset = G2.offset`, `vssddApplyNorm op G1 G2` is a normalized VS-SDD computing
`op (evalVSSDD v G1 x) (evalVSSDD v G2 x)`, preserves `IdenticalVtreeRule v`, and satisfies
`decompSize <= 2 * G1.decompSize * G2.decompSize + 4 * G1.decompSize + 4 * G2.decompSize`. -/
theorem proposition14_normalized_apply {n : Nat} {v : Vtree n}
    (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD}
    (h1 : IsNormalizedVSSDD v G1) (h2 : IsNormalizedVSSDD v G2)
    (hoff : G1.offset = G2.offset) :
    let R := vssddApplyNorm op G1 G2
    IsNormalizedVSSDD v R /\
    R.decompSize <= 2 * G1.decompSize * G2.decompSize + 4 * G1.decompSize + 4 * G2.decompSize /\
    R.nodeCount <= 2 * (G1.decompSize + 4) * (G2.decompSize + 4) /\
    (forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x)) /\
    (IdenticalVtreeRule v G1 -> IdenticalVtreeRule v G2 -> IdenticalVtreeRule v R) := by
  let K1 := normKeyCount G1.nodes
  let K2 := normKeyCount G2.nodes
  let R := vssddApplyNorm op G1 G2
  have hwfR : R.WellFormed := vssddApplyNorm_wellFormed op h1.2.1 h2.2.1
  have hsz := vssddApplyNorm_size_le op G1 G2
  have h2assoc : 2 * K1 * K2 = 2 * (K1 * K2) := Nat.mul_assoc 2 K1 K2
  have hkr1 := normKeyOf_lt G1.nodes G1.root
  have hkr2 := normKeyOf_lt G2.nodes G2.root
  have hK2pos : 0 < K2 := by unfold K2 normKeyCount; omega
  have hrtDec : (R.root % 2 == 1) = true /\ R.root / 2 / K2 = normKeyOf G1.nodes G1.root /\
      R.root / 2 % K2 = normKeyOf G2.nodes G2.root := by
    have hq : R.root / 2 = normKeyOf G1.nodes G1.root * K2 + normKeyOf G2.nodes G2.root := by
      unfold R vssddApplyNorm normApplyIdx; simp [K2]; omega
    have hm : R.root % 2 = 1 := by unfold R vssddApplyNorm normApplyIdx; simp
    have hd : (normKeyOf G1.nodes G1.root * K2 + normKeyOf G2.nodes G2.root) / K2 =
        normKeyOf G1.nodes G1.root := by
      rw [Nat.mul_comm, Nat.mul_add_div hK2pos, Nat.div_eq_of_lt hkr2]; omega
    have hmd : (normKeyOf G1.nodes G1.root * K2 + normKeyOf G2.nodes G2.root) % K2 =
        normKeyOf G2.nodes G2.root := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkr2]
    exact And.intro (by simp [hm]) (And.intro (by rw [hq, hd]) (by rw [hq, hmd]))
  have hRootSpec := normApply_main op h1 h2 R.root G1.offset
    (by have := hwfR.1; unfold R vssddApplyNorm at this; rw [normApplyBuild_length] at this; exact this)
    (by rw [hrtDec.2.1]; exact normKeyRespects_of_normalized h1.2.2)
    (by rw [hrtDec.2.2, hoff]; exact normKeyRespects_of_normalized h2.2.2)
  rw [hrtDec.1, hrtDec.2.1, hrtDec.2.2] at hRootSpec
  have hNormR : IsNormalizedVSSDD v R := And.intro h1.1 (And.intro hwfR hRootSpec.1)
  have hEvalR : forall x, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x) := fun x => by
    unfold evalVSSDD
    have hr := hRootSpec.2 x
    simp only [ite_true] at hr
    change evalVSSDDAt v R.nodes x R.root G1.offset = _
    rw [hr, evalNormKey_normKeyOf h1.2.2.respectsAt x, hoff,
      evalNormKey_normKeyOf h2.2.2.respectsAt x]
  refine And.intro hNormR (And.intro hsz.2 (And.intro hsz.1 (And.intro hEvalR ?_)))
  intro hIV1 hIV2
  have hReachProj : forall {idx off : Nat}, ReachableAt R idx off ->
      let q := idx / 2
      let k1 := q / K2
      let k2 := q % K2
      (forall t u1, k1 = t + 4 -> (nonemptyDecompIds G1.nodes)[t]? = some u1 -> ReachableAt G1 u1 off) /\
      (forall t u2, k2 = t + 4 -> (nonemptyDecompIds G2.nodes)[t]? = some u2 -> ReachableAt G2 u2 off) := by
    intro idx off hr
    induction hr with
    | root =>
      refine And.intro (fun t u1 hk1 hu1 => ?_) (fun t u2 hk2 hu2 => ?_)
      . rw [hrtDec.2.1] at hk1
        have hnd1 := h1.2.2; rw [IsNormalizedVSSDDAt] at hnd1
        cases hg : G1.nodes[G1.root]? with
        | none => simp [hg] at hnd1
        | some nd =>
          cases nd with
          | const b => cases b <;> simp [normKeyOf, hg] at hk1
          | lit pos => cases pos <;> simp [normKeyOf, hg] at hk1
          | decomp els =>
            cases els with
            | nil => simp [normKeyOf, hg] at hk1
            | cons a rest =>
              have hrec := normKeyOf_decomp_recover hg (by simp : (a :: rest) != [])
              rw [hrec.2.2] at hk1
              have htEq : decompPos G1.nodes G1.root = t := by omega
              rw [htEq] at hrec; rw [hrec.2.1] at hu1; simp at hu1; subst hu1
              exact ReachableAt.root
      . rw [hrtDec.2.2] at hk2
        have hnd2 := h2.2.2; rw [IsNormalizedVSSDDAt] at hnd2
        cases hg : G2.nodes[G2.root]? with
        | none => simp [hg] at hnd2
        | some nd =>
          cases nd with
          | const b => cases b <;> simp [normKeyOf, hg] at hk2
          | lit pos => cases pos <;> simp [normKeyOf, hg] at hk2
          | decomp els =>
            cases els with
            | nil => simp [normKeyOf, hg] at hk2
            | cons a rest =>
              have hrec := normKeyOf_decomp_recover hg (by simp : (a :: rest) != [])
              rw [hrec.2.2] at hk2
              have htEq : decompPos G2.nodes G2.root = t := by omega
              rw [htEq] at hrec; rw [hrec.2.1] at hu2; simp at hu2; subst hu2
              change ReachableAt G2 G2.root G1.offset
              rw [hoff]; exact ReachableAt.root
    | @prime idx off elems e hrP hnd he hnc ih =>
      have hrespIdx := hrP.respectsAt hNormR.isVSSDDRespecting
      have hltTot : idx < 2 * K1 * K2 := by
        by_contra hge
        have hlen : R.nodes.length = 2 * K1 * K2 := normApplyBuild_length op G1 G2 K2 _
        rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
      have hstep := normApplyBuild_getElem op G1 G2 K2 hltTot
      have hRn : R.nodes = normApplyBuild op G1 G2 K2 (2 * K1 * K2) := rfl
      rw [<- hRn, hnd] at hstep; simp only [Option.some.injEq] at hstep
      unfold normApplyStep at hstep
      let q := idx / 2; let k1 := q / K2; let k2 := q % K2
      by_cases hbase : (k1 < 4 && k2 < 4) = true
      . dsimp only at hstep
        simp only [show (idx / 2 / K2 < 4 && idx / 2 % K2 < 4) = true from hbase, ite_true] at hstep
        exact False.elim (evalBaseKeyOp_not_decomp _ _ _ elems hstep.symm)
      . dsimp only at hstep
        simp only [show (idx / 2 / K2 < 4 && idx / 2 % K2 < 4) = false from
          Bool.eq_false_iff.2 hbase, Bool.false_eq_true, ite_false] at hstep
        by_cases hlit : (k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3) = true
        . simp only [show (idx / 2 / K2 == 2 || idx / 2 / K2 == 3 ||
              idx / 2 % K2 == 2 || idx / 2 % K2 == 3) = true from hlit, ite_true] at hstep
          cases hstep
        . simp only [show (idx / 2 / K2 == 2 || idx / 2 / K2 == 3 ||
              idx / 2 % K2 == 2 || idx / 2 % K2 == 3) = false from
            Bool.eq_false_iff.2 hlit, Bool.false_eq_true, ite_false, VSSDDNode.decomp.injEq] at hstep
          have heOrig := he
          rw [hstep] at he
          cases List.mem_flatMap.1 he with | intro e1 he1 =>
          cases List.mem_filterMap.1 he1.2 with | intro e2 he2 =>
          by_cases hcons : vssddConsistentAt (normApplyBuild op G1 G2 K2 idx)
              (normApplyIdx K2 e1.1 e2.1 false) = true
          . simp only [hcons, ite_true, Option.some.injEq] at he2
            have heEq := he2.2
            have hnotLit1 : Ne k1 2 /\ Ne k1 3 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hlit
              exact And.intro (fun h => hlit (Or.inl (Or.inl (Or.inl h))))
                (fun h => hlit (Or.inl (Or.inl (Or.inr h))))
            have hnotLit2 : Ne k2 2 /\ Ne k2 3 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hlit
              exact And.intro (fun h => hlit (Or.inl (Or.inr h)))
                (fun h => hlit (Or.inr h))
            have hqLt : q < K1 * K2 := by omega
            have hb1 := normExpand_key_bound h1.2.1
              (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqLt)) hnotLit1 e1 he1.1
            have hb2 := normExpand_key_bound h2.2.1 (Nat.mod_lt q hK2pos) hnotLit2 e2 he2.1
            have hdecP : e.prime / 2 / K2 = e1.1 /\ e.prime / 2 % K2 = e2.1 := by
              rw [<- heEq]; dsimp only [normApplyIdx]
              simp only [Bool.false_eq_true, ite_false]
              have hq' : (2 * (e1.1 * K2 + e2.1) + 0) / 2 = e1.1 * K2 + e2.1 := by omega
              rw [hq', Nat.mul_comm e1.1 K2, Nat.mul_add_div hK2pos, Nat.div_eq_of_lt hb2.2.1,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hb2.2.1]
              exact And.intro (by omega) rfl
            have hpDelta1 : e.primeDelta = 1 := by
              rw [<- heEq]; dsimp only
              have hltP : normApplyIdx K2 e1.1 e2.1 false < idx := by
                have := (hwfR.2 idx elems hnd e heOrig).1; rw [<- heEq] at this; exact this
              cases normApplyBuild_prefix op G1 G2 K2 (Nat.le_of_lt hltTot) with | intro tail htail =>
              have haccEq : (normApplyBuild op G1 G2 K2 idx)[normApplyIdx K2 e1.1 e2.1 false]? =
                  R.nodes[normApplyIdx K2 e1.1 e2.1 false]? := by
                change _ = (normApplyBuild op G1 G2 K2 (2 * K1 * K2))[normApplyIdx K2 e1.1 e2.1 false]?
                rw [htail, List.getElem?_append_left (by rw [normApplyBuild_length]; exact hltP)]
              rw [haccEq]
              cases hnp : R.nodes[normApplyIdx K2 e1.1 e2.1 false]? with
              | none =>
                have hrp := (ReachableAt.prime hrP hnd heOrig hnc).respectsAt hNormR.isVSSDDRespecting
                rw [<- heEq] at hrp; dsimp only at hrp
                rw [VSSDDRespectsAt, hnp] at hrp; exact False.elim hrp
              | some nd =>
                cases nd with
                | const b => exfalso; rw [<- heEq] at hnc; exact hnc b hnp
                | lit _ | decomp _ => rfl
            have hStepOne : forall (G : VSSDD) (hG : IsNormalizedVSSDD v G) (k : Nat)
                (eX : Prod Nat (Prod Nat Nat)),
                (forall t u, k = t + 4 -> (nonemptyDecompIds G.nodes)[t]? = some u -> ReachableAt G u off) ->
                Membership.mem (normExpand G.nodes k) eX ->
                forall t u, eX.1 = t + 4 -> (nonemptyDecompIds G.nodes)[t]? = some u ->
                  ReachableAt G u (off + 1) := by
              intro G hG k eX hih heX t u heX4 hu
              match k with
              | 0 | 1 => simp [normExpand] at heX; subst heX; dsimp only at heX4; omega
              | 2 | 3 => simp [normExpand] at heX
              | k' + 4 =>
                simp only [normExpand] at heX
                cases hk' : (nonemptyDecompIds G.nodes)[k']? with
                | none => rw [hk'] at heX; cases heX
                | some idx0 =>
                  rw [hk'] at heX; dsimp only at heX
                  cases hnd0 : G.nodes[idx0]? with
                  | none => rw [hnd0] at heX; cases heX
                  | some nd0 =>
                    rw [hnd0] at heX
                    cases nd0 with
                    | const _ | lit _ => cases heX
                    | decomp els0 =>
                    cases List.mem_map.1 heX with | intro el0 hel0 =>
                    rw [<- hel0.2] at heX4; dsimp only at heX4
                    have hr0 := hih k' idx0 rfl hk'
                    have hnorm0 : IsNormalizedVSSDDAt v G.nodes idx0 off :=
                      reachableAt_normalizedAt hG hr0
                    have hnu : el0.prime = u := by
                      cases hnp0 : G.nodes[el0.prime]? with
                      | none => simp [normKeyOf, hnp0] at heX4
                      | some nd =>
                        cases nd with
                        | const b => cases b <;> simp [normKeyOf, hnp0] at heX4
                        | lit pos => cases pos <;> simp [normKeyOf, hnp0] at heX4
                        | decomp elsP =>
                          cases elsP with
                          | nil => simp [normKeyOf, hnp0] at heX4
                          | cons a rest =>
                            have hrec := normKeyOf_decomp_recover hnp0 (by simp : (a :: rest) != [])
                            rw [hrec.2.2] at heX4
                            have htEq : decompPos G.nodes el0.prime = t := by omega
                            rw [htEq] at hrec; rw [hrec.2.1] at hu; simp at hu; exact hu
                    subst hnu
                    have hncU : IsNonConstNode G.nodes el0.prime := fun b hb => by
                      have := (mem_nonemptyDecompIds_iff G.nodes el0.prime).1 (List.mem_of_getElem? hu)
                      cases this.2 with | intro _ h' => rw [hb] at h'; cases h'.1
                    have hd1 : el0.primeDelta = 1 := by
                      rw [IsNormalizedVSSDDAt, hnd0] at hnorm0
                      cases hnorm0 with | intro _ hl => cases hl with | intro _ hr =>
                      cases hr.2.1 el0 hel0.1 with | intro _ h1 => cases h1 with | intro _ hps =>
                      rcases hps.1 with hbc | hnp
                      . cases hbc with | intro b hb => exact absurd hb (hncU b)
                      . exact hnp.1
                    rw [<- hd1]; exact ReachableAt.prime hr0 hnd0 hel0.1 hncU
            dsimp only
            rw [hdecP.1, hdecP.2, hpDelta1]
            exact And.intro (hStepOne G1 h1 k1 e1 ih.1 he1.1) (hStepOne G2 h2 k2 e2 ih.2 he2.1)
          . simp [hcons] at he2
    | @sub idx off elems e hrP hnd he hnc ih =>
      have hltTot : idx < 2 * K1 * K2 := by
        by_contra hge
        have hlen : R.nodes.length = 2 * K1 * K2 := normApplyBuild_length op G1 G2 K2 _
        rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
      have hstep := normApplyBuild_getElem op G1 G2 K2 hltTot
      have hRn : R.nodes = normApplyBuild op G1 G2 K2 (2 * K1 * K2) := rfl
      rw [<- hRn, hnd] at hstep; simp only [Option.some.injEq] at hstep
      unfold normApplyStep at hstep
      let q := idx / 2; let k1 := q / K2; let k2 := q % K2
      by_cases hbase : (k1 < 4 && k2 < 4) = true
      . dsimp only at hstep
        simp only [show (idx / 2 / K2 < 4 && idx / 2 % K2 < 4) = true from hbase, ite_true] at hstep
        exact False.elim (evalBaseKeyOp_not_decomp _ _ _ elems hstep.symm)
      . dsimp only at hstep
        simp only [show (idx / 2 / K2 < 4 && idx / 2 % K2 < 4) = false from
          Bool.eq_false_iff.2 hbase, Bool.false_eq_true, ite_false] at hstep
        by_cases hlit : (k1 == 2 || k1 == 3 || k2 == 2 || k2 == 3) = true
        . simp only [show (idx / 2 / K2 == 2 || idx / 2 / K2 == 3 ||
              idx / 2 % K2 == 2 || idx / 2 % K2 == 3) = true from hlit, ite_true] at hstep
          cases hstep
        . simp only [show (idx / 2 / K2 == 2 || idx / 2 / K2 == 3 ||
              idx / 2 % K2 == 2 || idx / 2 % K2 == 3) = false from
            Bool.eq_false_iff.2 hlit, Bool.false_eq_true, ite_false, VSSDDNode.decomp.injEq] at hstep
          have heOrig := he
          rw [hstep] at he
          cases List.mem_flatMap.1 he with | intro e1 he1 =>
          cases List.mem_filterMap.1 he1.2 with | intro e2 he2 =>
          by_cases hcons : vssddConsistentAt (normApplyBuild op G1 G2 K2 idx)
              (normApplyIdx K2 e1.1 e2.1 false) = true
          . simp only [hcons, ite_true, Option.some.injEq] at he2
            have heEq := he2.2
            have hnotLit1 : Ne k1 2 /\ Ne k1 3 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hlit
              exact And.intro (fun h => hlit (Or.inl (Or.inl (Or.inl h))))
                (fun h => hlit (Or.inl (Or.inl (Or.inr h))))
            have hnotLit2 : Ne k2 2 /\ Ne k2 3 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hlit
              exact And.intro (fun h => hlit (Or.inl (Or.inr h)))
                (fun h => hlit (Or.inr h))
            have hqLt : q < K1 * K2 := by omega
            have hb1 := normExpand_key_bound h1.2.1
              (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqLt)) hnotLit1 e1 he1.1
            have hb2 := normExpand_key_bound h2.2.1 (Nat.mod_lt q hK2pos) hnotLit2 e2 he2.1
            have hdecS : e.sub / 2 / K2 = e1.2.1 /\ e.sub / 2 % K2 = e2.2.1 := by
              rw [<- heEq]; dsimp only [normApplyIdx]
              have hq' : (2 * (e1.2.1 * K2 + e2.2.1) + (if idx % 2 == 1 then 1 else 0)) / 2 =
                  e1.2.1 * K2 + e2.2.1 := by
                cases idx % 2 == 1
                . simp
                . simp; omega
              rw [hq', Nat.mul_comm e1.2.1 K2, Nat.mul_add_div hK2pos, Nat.div_eq_of_lt hb2.2.2,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hb2.2.2]
              exact And.intro (by omega) rfl
            have hSubDeltaEq : forall (l0 r0 : Vtree n),
                vtreeNodeAtId v off = some (.node l0 r0) -> e.subDelta = 1 + vtreeNodeCount l0 := by
              intro l0 r0 hlr0
              have hnormIdx : IsNormalizedVSSDDAt v R.nodes idx off :=
                reachableAt_normalizedAt hNormR hrP
              rw [IsNormalizedVSSDDAt, hnd] at hnormIdx
              cases hnormIdx with | intro l1 hl1 => cases hl1 with | intro r1 hr1 =>
              have hlrEq : Vtree.node l1 r1 = Vtree.node l0 r0 := by
                rw [hlr0] at hr1; simp only [Option.some.injEq] at hr1; exact hr1.1.symm
              cases hlrEq
              cases hr1.2.1 e heOrig with | intro _ h1' => cases h1' with | intro _ hps =>
              rcases hps.2 with hbc | hns
              . cases hbc with | intro b hb => exact absurd hb (hnc b)
              . exact hns.1
            have hStepOneS : forall (G : VSSDD) (hG : IsNormalizedVSSDD v G) (k : Nat)
                (eX : Prod Nat (Prod Nat Nat)),
                (forall t u, k = t + 4 -> (nonemptyDecompIds G.nodes)[t]? = some u -> ReachableAt G u off) ->
                Membership.mem (normExpand G.nodes k) eX ->
                forall t u, eX.2.1 = t + 4 -> (nonemptyDecompIds G.nodes)[t]? = some u ->
                  ReachableAt G u (off + e.subDelta) := by
              intro G hG k eX hih heX t u heX4 hu
              match k with
              | 0 | 1 => simp [normExpand] at heX; subst heX; dsimp only at heX4; omega
              | 2 | 3 => simp [normExpand] at heX
              | k' + 4 =>
                simp only [normExpand] at heX
                cases hk' : (nonemptyDecompIds G.nodes)[k']? with
                | none => rw [hk'] at heX; cases heX
                | some idx0 =>
                  rw [hk'] at heX; dsimp only at heX
                  cases hnd0 : G.nodes[idx0]? with
                  | none => rw [hnd0] at heX; cases heX
                  | some nd0 =>
                    rw [hnd0] at heX
                    cases nd0 with
                    | const _ | lit _ => cases heX
                    | decomp els0 =>
                    cases List.mem_map.1 heX with | intro el0 hel0 =>
                    rw [<- hel0.2] at heX4; dsimp only at heX4
                    have hr0 := hih k' idx0 rfl hk'
                    have hnorm0 : IsNormalizedVSSDDAt v G.nodes idx0 off :=
                      reachableAt_normalizedAt hG hr0
                    have hnu : el0.sub = u := by
                      cases hns0 : G.nodes[el0.sub]? with
                      | none => simp [normKeyOf, hns0] at heX4
                      | some nd =>
                        cases nd with
                        | const b => cases b <;> simp [normKeyOf, hns0] at heX4
                        | lit pos => cases pos <;> simp [normKeyOf, hns0] at heX4
                        | decomp elsS =>
                          cases elsS with
                          | nil => simp [normKeyOf, hns0] at heX4
                          | cons a rest =>
                            have hrec := normKeyOf_decomp_recover hns0 (by simp : (a :: rest) != [])
                            rw [hrec.2.2] at heX4
                            have htEq : decompPos G.nodes el0.sub = t := by omega
                            rw [htEq] at hrec; rw [hrec.2.1] at hu; simp at hu; exact hu
                    subst hnu
                    have hncU : IsNonConstNode G.nodes el0.sub := fun b hb => by
                      have := (mem_nonemptyDecompIds_iff G.nodes el0.sub).1 (List.mem_of_getElem? hu)
                      cases this.2 with | intro _ h' => rw [hb] at h'; cases h'.1
                    rw [IsNormalizedVSSDDAt, hnd0] at hnorm0
                    cases hnorm0 with | intro l0 hl0 => cases hl0 with | intro r0 hr0' =>
                    cases hr0'.2.1 el0 hel0.1 with | intro _ h1' => cases h1' with | intro _ hps =>
                    rcases hps.2 with hbc | hns
                    . cases hbc with | intro b hb => exact absurd hb (hncU b)
                    . have hsd := hSubDeltaEq l0 r0 hr0'.1
                      rw [hsd, <- hns.1]; exact ReachableAt.sub hr0 hnd0 hel0.1 hncU
            dsimp only
            rw [hdecS.1, hdecS.2]
            exact And.intro (hStepOneS G1 h1 k1 e1 ih.1 he1.1) (hStepOneS G2 h2 k2 e2 ih.2 he2.1)
          . simp [hcons] at he2
  intro idx k1' k2' hr1 hr2 hnc
  have h1p := hReachProj hr1
  have h2p := hReachProj hr2
  have hresp1 := hr1.respectsAt hNormR.isVSSDDRespecting
  have hresp2 := hr2.respectsAt hNormR.isVSSDDRespecting
  let q := idx / 2; let a1 := q / K2; let a2 := q % K2
  by_cases ha1 : 4 <= a1
  . have htLt : a1 - 4 < (nonemptyDecompIds G1.nodes).length := by
      have hltTot : idx < 2 * K1 * K2 := by
        by_contra hge
        have hlen : R.nodes.length = 2 * K1 * K2 := normApplyBuild_length op G1 G2 K2 _
        rw [VSSDDRespectsAt, List.getElem?_eq_none (by omega)] at hresp1; exact hresp1
      have hqLt : q < K1 * K2 := by omega
      have ha1Lt : a1 < K1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqLt)
      unfold K1 normKeyCount at ha1Lt; omega
    let u1 := (nonemptyDecompIds G1.nodes)[a1 - 4]'htLt
    have hu1 : (nonemptyDecompIds G1.nodes)[a1 - 4]? = some u1 := List.getElem?_eq_getElem htLt
    have hnc1 : IsNonConstNode G1.nodes u1 := fun b hb => by
      have := (mem_nonemptyDecompIds_iff G1.nodes u1).1 (List.getElem_mem htLt)
      cases this.2 with | intro _ h' => rw [hb] at h'; cases h'.1
    have ha1Eq : idx / 2 / K2 = a1 - 4 + 4 := by
      have h : idx / 2 / K2 = a1 := rfl; omega
    exact hIV1 u1 k1' k2' (h1p.1 (a1 - 4) u1 ha1Eq hu1) (h2p.1 (a1 - 4) u1 ha1Eq hu1) hnc1
  . by_cases ha2 : 4 <= a2
    . have htLt : a2 - 4 < (nonemptyDecompIds G2.nodes).length := by
        have ha2Lt : a2 < K2 := Nat.mod_lt q hK2pos
        unfold K2 normKeyCount at ha2Lt; omega
      let u2 := (nonemptyDecompIds G2.nodes)[a2 - 4]'htLt
      have hu2 : (nonemptyDecompIds G2.nodes)[a2 - 4]? = some u2 := List.getElem?_eq_getElem htLt
      have hnc2 : IsNonConstNode G2.nodes u2 := fun b hb => by
        have := (mem_nonemptyDecompIds_iff G2.nodes u2).1 (List.getElem_mem htLt)
        cases this.2 with | intro _ h' => rw [hb] at h'; cases h'.1
      have ha2Eq : idx / 2 % K2 = a2 - 4 + 4 := by
        have h : idx / 2 % K2 = a2 := rfl; omega
      exact hIV2 u2 k1' k2' (h1p.2 (a2 - 4) u2 ha2Eq hu2) (h2p.2 (a2 - 4) u2 ha2Eq hu2) hnc2
    . have hltTot : idx < 2 * K1 * K2 := by
        by_contra hge
        have hlen : R.nodes.length = 2 * K1 * K2 := normApplyBuild_length op G1 G2 K2 _
        rw [VSSDDRespectsAt, List.getElem?_eq_none (by omega)] at hresp1; exact hresp1
      have hstep := normApplyBuild_getElem op G1 G2 K2 hltTot
      have hRn : R.nodes = normApplyBuild op G1 G2 K2 (2 * K1 * K2) := rfl
      rw [<- hRn] at hstep
      have hbase : (a1 < 4 && a2 < 4) = true := by simp; omega
      unfold normApplyStep at hstep
      dsimp only at hstep
      simp only [show (idx / 2 / K2 < 4 && idx / 2 % K2 < 4) = true from hbase, ite_true] at hstep
      have hconstOrLit : (exists b, evalBaseKeyOp (if idx % 2 == 1 then op else Bool.and) a1 a2 = .const b) \/
          (exists pos, evalBaseKeyOp (if idx % 2 == 1 then op else Bool.and) a1 a2 = .lit pos) := by
        cases hbx : evalBaseKeyOp (if idx % 2 == 1 then op else Bool.and) a1 a2 with
        | const b => exact Or.inl (Exists.intro b rfl)
        | lit pos => exact Or.inr (Exists.intro pos rfl)
        | decomp elems => exact False.elim (evalBaseKeyOp_not_decomp _ _ _ elems hbx)
      rcases hconstOrLit with hbc | hlp
      . cases hbc with | intro b hb =>
        rw [hb] at hstep; exact absurd hstep (hnc b)
      . cases hlp with | intro pos hp =>
        rw [hp] at hstep
        rw [VSSDDRespectsAt, hstep] at hresp1 hresp2
        cases hresp1 with | intro v1 hv1 => cases hresp2 with | intro v2 hv2 =>
        exact Exists.intro (.leaf v1) (Exists.intro (.leaf v2) (And.intro hv1 (And.intro hv2 rfl)))

end NormalizedApply

end PNP.NakamuraDN20VSSDDApplyTheorem
