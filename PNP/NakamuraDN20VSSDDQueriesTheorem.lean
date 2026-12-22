/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.NakamuraDN20VSSDDCore
import PNP.NakamuraDN20VSSDDApplyTheorem
import PNP.NakamuraDN20VSSDDTrimCore
import PNP.NakamuraDN20VSSDDTrimApplyTheorem

/-!
# Nakamura-Denzumi-Nishino (SEA 2020): VS-SDD Model Counting, Conditioning & Proposition 15 Queries

This module formalizes the remaining algorithmic queries and transformations for Variable Shift
SDDs (VS-SDDs) from Kengo Nakamura, Shuhei Denzumi, and Masaaki Nishino,
*Variable Shift SDD: A More Succinct Sentential Decision Diagram* (SEA 2020, LIPIcs Vol. 160,
pp. 22:1-22:13; full 21-page version with Appendices A-B):

1. **Section 1 (Offset-Free Model Counting, Algorithm 2):**
   - Formalizes restricted model counts `modelCountOn` on variable domains, proving constant,
     superset-scaling, literal, disjoint-conjunction, partition-summation, and isomorphism
     invariance lemmas.
   - Implements the concrete offset-free memoized model counter `vssddModelCount` (caching
     strictly by vertex index without offset keys) and proves exact `#SAT` correctness plus the
     linear cache bound `<= G.nodeCount` under `IdenticalVtreeRule v G` (`vssddModelCount_spec`).
2. **Section 2 (Repaired Conditioning, Algorithm 3):**
   - Implements `vssddCond` with zero-copy reuse on variable-disjoint subtrees, canonical
     isomorphism unique-table sharing (`UniqTable(e(w), gamma)`), and bottom-prime pruning via
     `vssddConsistentAt` (repairing the paper's unpruned conditioning loop so every output
     decomposition satisfies `IsVSSDDPartition`).
   - Proves exact conditioning semantics, preservation of `IsVSSDDRespecting v` and
     `IdenticalVtreeRule v`, and the unpacking size bounds
     `decompSize <= (S.length + 1) * G.decompSize` and
     `nodeCount <= (S.length + 1) * G.nodeCount + 2` (`vssddCond_spec`).
3. **Section 3 (Proposition 15, Table 1 Queries & Transformations):**
   - Implements and certifies all polytime queries (`CO`, `VA`, `CE`, `IM`, `EQ`, `CT`, `SE`,
     `ME`) and polytime transformations (`not C`, `CD`, `SFO`, `and BC`, `or BC`), unified in
     `proposition15_vssdd_queries_and_transformations`.
-/

set_option autoImplicit false

namespace PNP.NakamuraDN20VSSDDQueriesTheorem

open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.NakamuraDN20VSSDDCore
open PNP.NakamuraDN20VSSDDApplyTheorem
open PNP.NakamuraDN20VSSDDTrimCore
open PNP.NakamuraDN20VSSDDTrimApplyTheorem

/-! ## Section 1: Offset-Free Model Counting (Algorithm 2) -/

section ModelCounting

/-- Number of Boolean assignments on `Fin n` that assign `false` outside variable domain `S` and
satisfy `f`. -/
def modelCountOn {n : Nat} (S : Finset (Fin n)) (f : (Fin n -> Bool) -> Bool) : Nat :=
  (Finset.univ.filter (fun x : Fin n -> Bool =>
    (forall i : Fin n, Not (Membership.mem S i) -> x i = false) /\ f x = true)).card

/-- Congruence of `modelCountOn` under functions agreeing on assignments supported in `S`. -/
theorem modelCountOn_congr {n : Nat} {S : Finset (Fin n)} {f g : (Fin n -> Bool) -> Bool}
    (h : forall x : Fin n -> Bool,
      (forall i : Fin n, Not (Membership.mem S i) -> x i = false) -> f x = g x) :
    modelCountOn S f = modelCountOn S g := by
  unfold modelCountOn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  . intro hx; exact And.intro hx.1 (by rw [<- h x hx.1]; exact hx.2)
  . intro hx; exact And.intro hx.1 (by rw [h x hx.1]; exact hx.2)

/-- Model count of constant `false` on any domain `S` is `0`. -/
theorem modelCountOn_const_false {n : Nat} (S : Finset (Fin n)) :
    modelCountOn S (fun _ => false) = 0 := by
  unfold modelCountOn
  have hempty : Finset.univ.filter (fun x : Fin n -> Bool =>
      (forall i : Fin n, Not (Membership.mem S i) -> x i = false) /\ false = true) =
      (EmptyCollection.emptyCollection : Finset (Fin n -> Bool)) := by
    ext x; simp
  rw [hempty]; rfl

/-- Model count on `Finset.univ` is the total `#SAT` model count over all assignments. -/
theorem modelCountOn_univ {n : Nat} (f : (Fin n -> Bool) -> Bool) :
    modelCountOn Finset.univ f = (Finset.univ.filter (fun x : Fin n -> Bool => f x = true)).card := by
  unfold modelCountOn
  congr 1
  ext x
  simp

/-- Model count of constant `true` on the empty variable domain is `1`. -/
private theorem modelCountOn_empty_true (n : Nat) :
    modelCountOn (EmptyCollection.emptyCollection : Finset (Fin n)) (fun _ => true) = 1 := by
  unfold modelCountOn
  have hsing : Finset.univ.filter (fun x : Fin n -> Bool =>
      (forall i : Fin n, Not (Membership.mem (EmptyCollection.emptyCollection : Finset (Fin n)) i) ->
        x i = false) /\ true = true) =
      ({(fun _ : Fin n => false)} : Finset (Fin n -> Bool)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    . intro hx; funext i; exact hx.1 i (by simp)
    . intro hx; subst hx; exact And.intro (fun _ _ => rfl) trivial
  rw [hsing, Finset.card_singleton]

/-- Inserting one fresh variable `a` outside `U` doubles `modelCountOn` when `f` ignores `a`. -/
private theorem modelCountOn_insert_fresh {n : Nat} {U : Finset (Fin n)} {a : Fin n}
    {f : (Fin n -> Bool) -> Bool} (ha : Not (Membership.mem U a))
    (hign : forall x : Fin n -> Bool, f (Function.update x a false) = f x /\
      f (Function.update x a true) = f x) :
    modelCountOn (insert a U) f = modelCountOn U f * 2 := by
  unfold modelCountOn
  let A := Finset.univ.filter (fun x : Fin n -> Bool =>
    (forall i : Fin n, Not (Membership.mem (insert a U) i) -> x i = false) /\ f x = true)
  let A0 := A.filter (fun x => x a = false)
  let A1 := A.filter (fun x => x a = true)
  let B := Finset.univ.filter (fun x : Fin n -> Bool =>
    (forall i : Fin n, Not (Membership.mem U i) -> x i = false) /\ f x = true)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have h0 : x a = false := (Finset.mem_filter.1 hx0).2
    have h1 : x a = true := (Finset.mem_filter.1 hx1).2
    rw [h0] at h1; cases h1
  have hunion : A = Union.union A0 A1 := by
    ext x
    simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
    constructor
    . intro hx
      cases hxa : x a
      . exact Or.inl (And.intro hx rfl)
      . exact Or.inr (And.intro hx rfl)
    . rintro (h | h) <;> exact h.1
  have hA0 : A0 = B := by
    ext x
    simp only [A0, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    . intro hx
      refine And.intro (fun i hi => ?_) hx.1.2
      by_cases hia : i = a
      . rw [hia]; exact hx.2
      . exact hx.1.1 i (fun hm => by
          rcases Finset.mem_insert.1 hm with rfl | hU
          . exact hia rfl
          . exact hi hU)
    . intro hx
      refine And.intro (And.intro (fun i hi => hx.1 i (fun hU => hi (Finset.mem_insert_of_mem hU)))
        hx.2) (hx.1 a ha)
  have hA1 : A1.card = B.card := by
    refine Finset.card_bij (fun x _ => Function.update x a false) ?_ ?_ ?_
    . intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hxA := (Finset.mem_filter.1 hx'.1).2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine And.intro (fun i hi => ?_) (by rw [(hign x).1]; exact hxA.2)
      by_cases hia : i = a
      . subst hia; simp
      . rw [Function.update_of_ne hia]
        exact hxA.1 i (fun hm => by
          rcases Finset.mem_insert.1 hm with rfl | hU
          . exact hia rfl
          . exact hi hU)
    . intro x1 hx1 x2 hx2 heq
      have h1t : x1 a = true := (Finset.mem_filter.1 hx1).2
      have h2t : x2 a = true := (Finset.mem_filter.1 hx2).2
      funext i
      by_cases hia : i = a
      . subst hia; rw [h1t, h2t]
      . have := congrFun heq i
        rw [Function.update_of_ne hia, Function.update_of_ne hia] at this
        exact this
    . intro y hy
      have hyB := (Finset.mem_filter.1 hy).2
      refine Exists.intro (Function.update y a true) (Exists.intro ?_ ?_)
      . simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine And.intro (And.intro (fun i hi => ?_) (by rw [(hign y).2]; exact hyB.2)) (by simp)
        have hia : Ne i a := fun h => by subst h; exact hi (Finset.mem_insert_self i U)
        rw [Function.update_of_ne hia]
        exact hyB.1 i (fun hU => hi (Finset.mem_insert_of_mem hU))
      . funext i
        by_cases hia : i = a
        . subst hia; simp [hyB.1 i ha]
        . rw [Function.update_of_ne hia, Function.update_of_ne hia]
  have hcard : A.card = A0.card + A1.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  change A.card = B.card * 2
  rw [hcard, hA0, hA1]; omega

/-- Disjoint-union scaling for `modelCountOn` when `f` depends only on `S`. -/
private theorem modelCountOn_union_disjoint {n : Nat} {S D : Finset (Fin n)}
    {f : (Fin n -> Bool) -> Bool} (hdisj : Disjoint S D) (hdep : DependsOnlyOn f S) :
    modelCountOn (Union.union S D) f = modelCountOn S f * 2 ^ D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D' ha ih =>
    have haNotS : Not (Membership.mem S a) :=
      fun h => Finset.disjoint_left.1 hdisj h (Finset.mem_insert_self a D')
    have hdisj' : Disjoint S D' :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a D') hdisj
    have haNotU : Not (Membership.mem (Union.union S D') a) := by
      intro hm
      rcases Finset.mem_union.1 hm with hS | hD'
      . exact haNotS hS
      . exact ha hD'
    have hign : forall x : Fin n -> Bool,
        f (Function.update x a false) = f x /\ f (Function.update x a true) = f x := by
      intro x
      constructor
      . exact hdep _ _ (fun v hv => by
          have hne : Ne v a := fun heq => by subst heq; exact haNotS hv
          exact Function.update_of_ne hne false x)
      . exact hdep _ _ (fun v hv => by
          have hne : Ne v a := fun heq => by subst heq; exact haNotS hv
          exact Function.update_of_ne hne true x)
    have hEq : Union.union S (insert a D') = insert a (Union.union S D') := by ext i; simp
    rw [hEq, modelCountOn_insert_fresh haNotU hign, ih hdisj', Finset.card_insert_of_notMem ha,
      Nat.pow_succ, Nat.mul_assoc]

/-- Superset scaling: if `S <= T` and `f` depends only on `S`, then
`modelCountOn T f = modelCountOn S f * 2 ^ (T.card - S.card)`. -/
theorem modelCountOn_superset {n : Nat} {S T : Finset (Fin n)} {f : (Fin n -> Bool) -> Bool}
    (hsub : S <= T) (hdep : DependsOnlyOn f S) :
    modelCountOn T f = modelCountOn S f * 2 ^ (T.card - S.card) := by
  have hun : Union.union S (T \ S) = T := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hcard : (T \ S).card = T.card - S.card := Finset.card_sdiff_of_subset hsub
  rw [<- hun, modelCountOn_union_disjoint hdisj hdep, hcard, hun]

/-- Model count of constant `true` on any variable domain `S` is `2 ^ S.card`. -/
theorem modelCountOn_const_true {n : Nat} (S : Finset (Fin n)) :
    modelCountOn S (fun _ => true) = 2 ^ S.card := by
  have h := modelCountOn_superset (S := EmptyCollection.emptyCollection) (T := S) (f := fun _ => true)
    (Finset.empty_subset S) (fun _ _ _ => rfl)
  rw [modelCountOn_empty_true, Nat.one_mul, Finset.card_empty, Nat.sub_zero] at h
  exact h

/-- Model count of a literal on variable `var` over any domain `S` containing `var` is
`2 ^ (S.card - 1)`. -/
theorem modelCountOn_lit {n : Nat} {S : Finset (Fin n)} {var : Fin n} (pos : Bool)
    (hmem : Membership.mem S var) :
    modelCountOn S (fun x => if pos then x var else !x var) = 2 ^ (S.card - 1) := by
  have hsing : modelCountOn ({var} : Finset (Fin n)) (fun x => if pos then x var else !x var) = 1 := by
    unfold modelCountOn
    have hEq : Finset.univ.filter (fun x : Fin n -> Bool =>
        (forall i : Fin n, Not (Membership.mem ({var} : Finset (Fin n)) i) -> x i = false) /\
        (if pos then x var else !x var) = true) =
        ({Function.update (fun _ : Fin n => false) var pos} : Finset (Fin n -> Bool)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      . intro hx
        funext i
        by_cases hiv : i = var
        . subst hiv; simp only [Function.update_self]
          have hv := hx.2
          cases pos <;> cases hxv : x i <;> simp [hxv] at hv <;> rfl
        . rw [Function.update_of_ne hiv]
          exact hx.1 i (fun hm => hiv hm)
      . intro hx; subst hx
        refine And.intro (fun i hi => ?_) ?_
        . exact Function.update_of_ne hi pos (fun _ => false)
        . cases pos <;> simp
    rw [hEq, Finset.card_singleton]
  have hdep : DependsOnlyOn (fun x : Fin n -> Bool => if pos then x var else !x var) {var} := by
    intro x y hxy; dsimp only; rw [hxy var (Finset.mem_singleton_self var)]
  have h := modelCountOn_superset (Finset.singleton_subset_iff.2 hmem) hdep
  rw [hsing, Nat.one_mul, Finset.card_singleton] at h
  exact h

/-- Disjoint-domain conjunction factorization for `modelCountOn` via `spliceAssign` bijection. -/
theorem modelCountOn_and_disjoint {n : Nat} {S1 S2 : Finset (Fin n)}
    {f1 f2 : (Fin n -> Bool) -> Bool} (hdisj : Disjoint S1 S2)
    (h1 : DependsOnlyOn f1 S1) (h2 : DependsOnlyOn f2 S2) :
    modelCountOn (Union.union S1 S2) (fun x => f1 x && f2 x) = modelCountOn S1 f1 * modelCountOn S2 f2 := by
  unfold modelCountOn
  let A := Finset.univ.filter (fun x : Fin n -> Bool =>
    (forall i : Fin n, Not (Membership.mem S1 i) -> x i = false) /\ f1 x = true)
  let B := Finset.univ.filter (fun x : Fin n -> Bool =>
    (forall i : Fin n, Not (Membership.mem S2 i) -> x i = false) /\ f2 x = true)
  let C := Finset.univ.filter (fun x : Fin n -> Bool =>
    (forall i : Fin n, Not (Membership.mem (Union.union S1 S2) i) -> x i = false) /\
    (f1 x && f2 x) = true)
  rw [<- Finset.card_product A B]
  symm
  refine Finset.card_bij (fun (p : Prod (Fin n -> Bool) (Fin n -> Bool)) _ =>
    spliceAssign S1 p.1 p.2) ?_ ?_ ?_
  . intro p hp
    have hp' := Finset.mem_product.1 hp
    have hp1 := (Finset.mem_filter.1 hp'.1).2
    have hp2 := (Finset.mem_filter.1 hp'.2).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    refine And.intro (fun i hi => ?_) (And.intro ?_ ?_)
    . have hi1 : Not (Membership.mem S1 i) := fun h => hi (Finset.mem_union_left S2 h)
      have hi2 : Not (Membership.mem S2 i) := fun h => hi (Finset.mem_union_right S1 h)
      unfold spliceAssign
      simp only [hi1, ite_false]
      exact hp2.1 i hi2
    . rw [dependsOnlyOn_splice_left h1]; exact hp1.2
    . have hEq2 : f2 (spliceAssign S1 p.1 p.2) = f2 p.2 :=
        h2 _ _ (fun i hi2 => by
          have hi1 : Not (Membership.mem S1 i) := Finset.disjoint_right.1 hdisj hi2
          unfold spliceAssign; simp only [hi1, ite_false])
      rw [hEq2]; exact hp2.2
  . intro p hp q hq heq
    have hp' := Finset.mem_product.1 hp
    have hq' := Finset.mem_product.1 hq
    have hp1 := (Finset.mem_filter.1 hp'.1).2.1
    have hp2 := (Finset.mem_filter.1 hp'.2).2.1
    have hq1 := (Finset.mem_filter.1 hq'.1).2.1
    have hq2 := (Finset.mem_filter.1 hq'.2).2.1
    apply Prod.ext
    . funext i
      by_cases hi1 : Membership.mem S1 i
      . have h := congrFun heq i
        unfold spliceAssign at h
        simp only [hi1, ite_true] at h; exact h
      . rw [hp1 i hi1, hq1 i hi1]
    . funext i
      by_cases hi2 : Membership.mem S2 i
      . have hi1 : Not (Membership.mem S1 i) := Finset.disjoint_right.1 hdisj hi2
        have h := congrFun heq i
        unfold spliceAssign at h
        simp only [hi1, ite_false] at h; exact h
      . rw [hp2 i hi2, hq2 i hi2]
  . intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    have hxf := (Bool.and_eq_true _ _).mp hx'.2
    let a : Fin n -> Bool := fun i => if Membership.mem S1 i then x i else false
    let b : Fin n -> Bool := fun i => if Membership.mem S2 i then x i else false
    refine Exists.intro (a, b) (Exists.intro ?_ ?_)
    . rw [Finset.mem_product]
      refine And.intro ?_ ?_
      . simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine And.intro (fun i hi1 => by simp only [a, hi1, ite_false]) ?_
        have hEq : f1 a = f1 x := h1 _ _ (fun i hi1 => by simp only [a, hi1, ite_true])
        rw [hEq]; exact hxf.1
      . simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        refine And.intro (fun i hi2 => by simp only [b, hi2, ite_false]) ?_
        have hEq : f2 b = f2 x := h2 _ _ (fun i hi2 => by simp only [b, hi2, ite_true])
        rw [hEq]; exact hxf.2
    . funext i
      unfold spliceAssign
      by_cases hi1 : Membership.mem S1 i
      . simp only [hi1, ite_true, a]
      . simp only [hi1, ite_false, b]
        by_cases hi2 : Membership.mem S2 i
        . simp only [hi2, ite_true]
        . simp only [hi2, ite_false]
          exact (hx'.1 i (fun hm => by rcases Finset.mem_union.1 hm with h1' | h2'
                                       . exact hi1 h1'
                                       . exact hi2 h2')).symm

/-- Disjoint-prime partition summation for `modelCountOn`. -/
theorem modelCountOn_partition {n : Nat} {alpha : Type} (S : Finset (Fin n))
    (elems : List alpha) (p s : alpha -> (Fin n -> Bool) -> Bool)
    (hdisj : forall a b : Fin elems.length, a.val < b.val ->
      forall x : Fin n -> Bool, Not (p elems[a] x = true /\ p elems[b] x = true)) :
    modelCountOn S (fun x => elems.any (fun e => p e x && s e x)) =
      (elems.map (fun e => modelCountOn S (fun x => p e x && s e x))).sum := by
  induction elems with
  | nil => simp [modelCountOn_const_false]
  | cons e rest ih =>
    have hdisjRest : forall a b : Fin rest.length, a.val < b.val ->
        forall x : Fin n -> Bool, Not (p rest[a] x = true /\ p rest[b] x = true) := by
      intro a b hab x
      exact hdisj (Fin.mk (a.val + 1) (Nat.succ_lt_succ a.isLt))
        (Fin.mk (b.val + 1) (Nat.succ_lt_succ b.isLt)) (Nat.succ_lt_succ hab) x
    have hdisjHead : forall e', Membership.mem rest e' ->
        forall x : Fin n -> Bool, Not (p e x = true /\ p e' x = true) := by
      intro e' he' x
      cases List.mem_iff_getElem.1 he' with | intro j hj =>
      cases hj with | intro hjlt hjEq =>
      subst hjEq
      exact hdisj (Fin.mk 0 (Nat.zero_lt_succ _))
        (Fin.mk (j + 1) (Nat.succ_lt_succ hjlt)) (Nat.zero_lt_succ _) x
    unfold modelCountOn
    let F1 := Finset.univ.filter (fun x : Fin n -> Bool =>
      (forall i : Fin n, Not (Membership.mem S i) -> x i = false) /\
      (p e x && s e x) = true)
    let F2 := Finset.univ.filter (fun x : Fin n -> Bool =>
      (forall i : Fin n, Not (Membership.mem S i) -> x i = false) /\
      rest.any (fun e' => p e' x && s e' x) = true)
    let Fall := Finset.univ.filter (fun x : Fin n -> Bool =>
      (forall i : Fin n, Not (Membership.mem S i) -> x i = false) /\
      (e :: rest).any (fun e' => p e' x && s e' x) = true)
    have hEqU : Fall = Union.union F1 F2 := by
      ext x
      simp only [Fall, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        List.any_cons, Bool.or_eq_true]
      constructor
      . intro hx; rcases hx.2 with hL | hR
        . exact Or.inl (And.intro hx.1 hL)
        . exact Or.inr (And.intro hx.1 hR)
      . rintro (h | h)
        . exact And.intro h.1 (Or.inl h.2)
        . exact And.intro h.1 (Or.inr h.2)
    have hD : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1p := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.1 hx1).2.2).1
      cases List.any_eq_true.1 (Finset.mem_filter.1 hx2).2.2 with | intro e' he' =>
      have h2p := ((Bool.and_eq_true _ _).mp he'.2).1
      exact hdisjHead e' he'.1 x (And.intro h1p h2p)
    have hrec := ih hdisjRest
    simp only [List.map_cons, List.sum_cons]
    change Fall.card = F1.card + (rest.map (fun e' => modelCountOn S (fun x => p e' x && s e' x))).sum
    rw [hEqU, Finset.card_union_of_disjoint hD, <- hrec]; rfl

/-- Every leaf variable of `u` has an image under `vtreeIsoLookup u w` when `vtreeIsIso u w = true`. -/
private theorem vtreeIsoLookup_isSome_of_mem {n : Nat} {u w : Vtree n}
    (hiso : vtreeIsIso u w = true) {x : Fin n} (hx : Membership.mem u.vars x) :
    exists y : Fin n, vtreeIsoLookup u w x = some y := by
  induction u generalizing w with
  | leaf a =>
    cases w with
    | node _ _ => simp [vtreeIsIso] at hiso
    | leaf b =>
      have hxa : x = a := Finset.mem_singleton.1 hx
      subst hxa
      exact Exists.intro b (by simp [vtreeIsoLookup])
  | node l1 r1 ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at hiso
    | node l2 r2 =>
      simp only [vtreeIsIso, Bool.and_eq_true] at hiso
      simp only [Vtree.vars, Finset.mem_union] at hx
      rcases hx with hl | hr
      . cases ihl hiso.1 hl with | intro y hy =>
        exact Exists.intro y (by simp [vtreeIsoLookup, hy])
      . cases hl : vtreeIsoLookup l1 l2 x with
        | some y => exact Exists.intro y (by simp [vtreeIsoLookup, hl])
        | none =>
          cases ihr hiso.2 hr with | intro y hy =>
          exact Exists.intro y (by simp [vtreeIsoLookup, hl, hy])

/-- `isoSwapFun u w` maps `w.vars` bijectively onto `u.vars`. -/
private theorem isoSwapFun_mem_iff {n : Nat} {v u w : Vtree n} (hv : v.IsValid)
    (huSub : u.Subtree v) (hwSub : w.Subtree v) (hiso : vtreeIsIso u w = true) (i : Fin n) :
    Membership.mem w.vars i <-> Membership.mem u.vars (isoSwapFun u w i) := by
  unfold isoSwapFun
  by_cases heq : u = w
  . subst heq; simp
  . simp only [heq, ite_false]
    have hdisj : Disjoint u.vars w.vars := by
      rcases valid_subtrees_eq_or_disjoint_of_nodeCount_eq hv huSub hwSub
        (vtreeIsIso_nodeCount hiso) with hsame | hd
      . exact absurd hsame heq
      . exact hd
    constructor
    . intro hiW
      cases vtreeIsoLookup_isSome_of_mem (vtreeIsIso_symm hiso) hiW with | intro y hy =>
      rw [hy]
      exact (vtreeIsoLookup_mem hy).2
    . intro hiU
      cases hw1 : vtreeIsoLookup w u i with
      | some y => exact (vtreeIsoLookup_mem hw1).1
      | none =>
        rw [hw1] at hiU
        cases hu1 : vtreeIsoLookup u w i with
        | some y =>
          rw [hu1] at hiU
          exact absurd hiU (Finset.disjoint_right.1 hdisj (vtreeIsoLookup_mem hu1).2)
        | none =>
          rw [hu1] at hiU
          cases vtreeIsoLookup_isSome_of_mem hiso hiU with | intro y hy =>
          rw [hu1] at hy; cases hy

/-- **Offset-Invariance of Model Counting under Vtree Isomorphism:** if `ID^{-1}(k1) = u1` and
`ID^{-1}(k2) = u2` are isomorphic subtrees of valid `v`, then any vertex `idx` respecting `v` at
`k1` has the exact same local model count at `k1` and `k2`. -/
theorem modelCountOn_iso {n : Nat} {v u1 u2 : Vtree n} {nodes : List VSSDDNode}
    {idx k1 k2 : Nat} (hv : v.IsValid)
    (h1 : vtreeNodeAtId v k1 = some u1) (h2 : vtreeNodeAtId v k2 = some u2)
    (hiso : vtreeIsIso u1 u2 = true) (hresp : VSSDDRespectsAt v nodes idx k1) :
    modelCountOn u1.vars (fun x => evalVSSDDAt v nodes x idx k1) =
      modelCountOn u2.vars (fun x => evalVSSDDAt v nodes x idx k2) := by
  let pi := isoPerm hv (vtreeNodeAtId_subtree h1) (vtreeNodeAtId_subtree h2) hiso
  have hshift := (vssdd_shift_invariance h1 h2 hiso
    (isoPerm_spec hv (vtreeNodeAtId_subtree h1) (vtreeNodeAtId_subtree h2) hiso) hresp).2
  have hmem : forall i : Fin n, Membership.mem u2.vars i <-> Membership.mem u1.vars (pi i) :=
    isoSwapFun_mem_iff hv (vtreeNodeAtId_subtree h1) (vtreeNodeAtId_subtree h2) hiso
  unfold modelCountOn
  refine Finset.card_bij (fun (x : Fin n -> Bool) _ => fun i => x (pi i)) ?_ ?_ ?_
  . intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine And.intro (fun i hi2 => hx'.1 (pi i) (fun hi1 => hi2 ((hmem i).2 hi1))) ?_
    rw [<- hshift x]; exact hx'.2
  . intro x1 _ x2 _ heq
    funext j
    have h := congrFun heq (pi.symm j)
    simpa using h
  . intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    let x : Fin n -> Bool := fun j => y (pi.symm j)
    have hxy : (fun i => x (pi i)) = y := by funext i; simp [x]
    refine Exists.intro x (Exists.intro ?_ hxy)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine And.intro (fun j hj1 => ?_) ?_
    . have hj2 : Not (Membership.mem u2.vars (pi.symm j)) := fun h =>
        hj1 (by have h' := (hmem (pi.symm j)).1 h; simpa using h')
      exact hy'.1 (pi.symm j) hj2
    . rw [hshift x, hxy]; exact hy'.2

/-- Concrete offset-free memoized model counting recursion (Algorithm 2): caches results strictly
by vertex index `idx` without storing offsets in the memo table. -/
def vssddCountGo {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (idx k : Nat) (cache : List (Prod Nat Nat)) : Prod (List (Prod Nat Nat)) Nat :=
  match cache.lookup idx with
  | some c => (cache, c)
  | none =>
    match nodes[idx]? with
    | some (.decomp elems) =>
      match vtreeNodeAtId v k with
      | some (.node wl wr) =>
        let step (st : Prod (List (Prod Nat Nat)) Nat) (e : VSSDDElem) :
            Prod (List (Prod Nat Nat)) Nat :=
          let pRes : Prod (List (Prod Nat Nat)) Nat :=
            if _hp : e.prime < idx then
              match nodes[e.prime]? with
              | some (.const false) => (st.1, 0)
              | some (.const true) => (st.1, 2 ^ vtreeLeafCount wl)
              | some (.lit _) => (st.1, 2 ^ (vtreeLeafCount wl - 1))
              | some (.decomp _) =>
                let r1 := vssddCountGo v nodes e.prime (k + e.primeDelta) st.1
                let cl := match vtreeNodeAtId v (k + e.primeDelta) with
                  | some wc => vtreeLeafCount wc
                  | none => 0
                (r1.1, r1.2 * 2 ^ (vtreeLeafCount wl - cl))
              | none => (st.1, 0)
            else (st.1, 0)
          let sRes : Prod (List (Prod Nat Nat)) Nat :=
            if _hs : e.sub < idx then
              match nodes[e.sub]? with
              | some (.const false) => (pRes.1, 0)
              | some (.const true) => (pRes.1, 2 ^ vtreeLeafCount wr)
              | some (.lit _) => (pRes.1, 2 ^ (vtreeLeafCount wr - 1))
              | some (.decomp _) =>
                let r2 := vssddCountGo v nodes e.sub (k + e.subDelta) pRes.1
                let cl := match vtreeNodeAtId v (k + e.subDelta) with
                  | some wc => vtreeLeafCount wc
                  | none => 0
                (r2.1, r2.2 * 2 ^ (vtreeLeafCount wr - cl))
              | none => (pRes.1, 0)
            else (pRes.1, 0)
          (sRes.1, st.2 + pRes.2 * sRes.2)
        let fin := elems.foldl step (cache, 0)
        ((idx, fin.2) :: fin.1, fin.2)
      | _ => (cache, 0)
    | _ => (cache, 0)
termination_by idx

/-- Top-level offset-free model counting (Algorithm 2) returning `(cache, count)`, scaling the root
count by `2 ^ (n - L(ID^{-1}(G.offset)))`. -/
def vssddModelCountWithCache {n : Nat} (v : Vtree n) (G : VSSDD) :
    Prod (List (Prod Nat Nat)) Nat :=
  match G.nodes[G.root]? with
  | none => ([], 0)
  | some (.const false) => ([], 0)
  | some (.const true) => ([], 2 ^ n)
  | some (.lit _) => ([], 2 ^ (n - 1))
  | some (.decomp _) =>
    let res := vssddCountGo v G.nodes G.root G.offset []
    let rLeaves := match vtreeNodeAtId v G.offset with
      | some wr => vtreeLeafCount wr
      | none => 0
    (res.1, res.2 * 2 ^ (n - rLeaves))

/-- Offset-free model count query `CT` for a concrete `VSSDD` respecting `v`. -/
def vssddModelCount {n : Nat} (v : Vtree n) (G : VSSDD) : Nat :=
  (vssddModelCountWithCache v G).2

/-- Cache invariant for `vssddCountGo`: every cached `(idx, cnt)` has `idx < G.nodes.length`,
is a reachable decomposition vertex of `G`, and stores its exact local model count. -/
private def CountCacheInv {n : Nat} (v : Vtree n) (G : VSSDD)
    (cache : List (Prod Nat Nat)) : Prop :=
  (cache.map Prod.fst).Nodup /\
  forall (idx cnt : Nat), Membership.mem cache (idx, cnt) ->
    idx < G.nodes.length /\
    IsNonConstNode G.nodes idx /\
    exists (k : Nat) (u : Vtree n),
      ReachableAt G idx k /\ vtreeNodeAtId v k = some u /\
      cnt = modelCountOn u.vars (fun x => evalVSSDDAt v G.nodes x idx k)

/-- Helper: a `Nodup` list of natural numbers all strictly below `N` has length `<= N`. -/
private theorem nodup_lt_length_le (L : List Nat) (N : Nat) (hnd : L.Nodup)
    (hlt : forall x, Membership.mem L x -> x < N) : L.length <= N := by
  have hsub : L.toFinset <= Finset.range N := by
    intro x hx
    exact Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
  exact hcard

/-- Core correctness and cache-preservation theorem for `vssddCountGo`. -/
private theorem vssddCountGo_spec {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G)
    (idx k : Nat) (u : Vtree n) (elems : List VSSDDElem) (cache : List (Prod Nat Nat))
    (hnd : G.nodes[idx]? = some (.decomp elems))
    (hreach : ReachableAt G idx k) (hu : vtreeNodeAtId v k = some u)
    (hinv : CountCacheInv v G cache) :
    let res := vssddCountGo v G.nodes idx k cache
    CountCacheInv v G res.1 /\
    res.2 = modelCountOn u.vars (fun x => evalVSSDDAt v G.nodes x idx k) /\
    (forall p, Membership.mem res.1 p -> Membership.mem cache p \/ p.1 <= idx) := by
  induction idx using Nat.strong_induction_on generalizing k u elems cache with
  | h idx ih =>
    have hidxLt : idx < G.nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
    have hnonconst : IsNonConstNode G.nodes idx := by
      intro b hb; rw [hnd] at hb; cases hb
    rw [vssddCountGo]
    cases hlook : cache.lookup idx with
    | some c =>
      have hmem := vssdd_mem_of_lookup_eq_some hlook
      have hspec := hinv.2 idx c hmem
      cases hspec.2.2 with | intro k0 h0 => cases h0 with | intro u0 hu0 =>
      have hisoAll := hIV idx k0 k hu0.1 hreach hnonconst
      cases hisoAll with | intro u0' h1 => cases h1 with | intro u' h2 =>
      rw [hu0.2.1] at h2; rw [hu] at h2
      simp only [Option.some.injEq] at h2
      have hu0Eq : u0 = u0' := h2.1
      have huEq : u = u' := h2.2.1
      subst hu0Eq; subst huEq
      have hcntEq := modelCountOn_iso hresp.1 hu0.2.1 hu h2.2.2 (hu0.1.respectsAt hresp)
      refine And.intro hinv (And.intro (hu0.2.2.trans hcntEq) (fun p hp => Or.inl hp))
    | none =>
      have hrAt := hreach.respectsAt hresp
      rw [VSSDDRespectsAt, hnd] at hrAt
      cases hrAt with | intro wl hwl => cases hwl with | intro wr hwr =>
      have hku : vtreeNodeAtId v k = some (.node wl wr) := hwr.1
      rw [hu] at hku; simp only [Option.some.injEq] at hku; subst hku
      have helems := hwr.2.1
      have hpart := hwr.2.2
      have hltAll : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx := by
        intro e he; cases helems e he with | intro hp h1 => cases h1 with | intro hs _ =>
        exact And.intro hp hs
      have hvalidW : (Vtree.node wl wr).IsValid := (vtreeNodeAtId_subtree hu).isValid hresp.1
      have hvalidL : wl.IsValid := hvalidW.1
      have hvalidR : wr.IsValid := hvalidW.2.1
      have hdisjLR : Disjoint wl.vars wr.vars := hvalidW.2.2
      simp only [hnd, hu]
      let step (st : Prod (List (Prod Nat Nat)) Nat) (e : VSSDDElem) :
          Prod (List (Prod Nat Nat)) Nat :=
        let pRes : Prod (List (Prod Nat Nat)) Nat :=
          if _hp : e.prime < idx then
            match G.nodes[e.prime]? with
            | some (.const false) => (st.1, 0)
            | some (.const true) => (st.1, 2 ^ vtreeLeafCount wl)
            | some (.lit _) => (st.1, 2 ^ (vtreeLeafCount wl - 1))
            | some (.decomp _) =>
              let r1 := vssddCountGo v G.nodes e.prime (k + e.primeDelta) st.1
              let cl := match vtreeNodeAtId v (k + e.primeDelta) with
                | some wc => vtreeLeafCount wc
                | none => 0
              (r1.1, r1.2 * 2 ^ (vtreeLeafCount wl - cl))
            | none => (st.1, 0)
          else (st.1, 0)
        let sRes : Prod (List (Prod Nat Nat)) Nat :=
          if _hs : e.sub < idx then
            match G.nodes[e.sub]? with
            | some (.const false) => (pRes.1, 0)
            | some (.const true) => (pRes.1, 2 ^ vtreeLeafCount wr)
            | some (.lit _) => (pRes.1, 2 ^ (vtreeLeafCount wr - 1))
            | some (.decomp _) =>
              let r2 := vssddCountGo v G.nodes e.sub (k + e.subDelta) pRes.1
              let cl := match vtreeNodeAtId v (k + e.subDelta) with
                | some wc => vtreeLeafCount wc
                | none => 0
              (r2.1, r2.2 * 2 ^ (vtreeLeafCount wr - cl))
            | none => (pRes.1, 0)
          else (pRes.1, 0)
        (sRes.1, st.2 + pRes.2 * sRes.2)
      have hstepSpec : forall (st : Prod (List (Prod Nat Nat)) Nat) (e : VSSDDElem),
          Membership.mem elems e -> CountCacheInv v G st.1 ->
          let st' := step st e
          CountCacheInv v G st'.1 /\
          st'.2 = st.2 + modelCountOn (Vtree.node wl wr).vars (fun x =>
            evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta) &&
            evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) /\
          (forall p, Membership.mem st'.1 p -> Membership.mem st.1 p \/ p.1 < idx) := by
        intro st e he hstInv
        cases helems e he with | intro hp h1 => cases h1 with | intro hs hps =>
        -- Prime factor
        have hP : let pRes :=
            if _hp : e.prime < idx then
              match G.nodes[e.prime]? with
              | some (.const false) => (st.1, 0)
              | some (.const true) => (st.1, 2 ^ vtreeLeafCount wl)
              | some (.lit _) => (st.1, 2 ^ (vtreeLeafCount wl - 1))
              | some (.decomp _) =>
                let r1 := vssddCountGo v G.nodes e.prime (k + e.primeDelta) st.1
                let cl := match vtreeNodeAtId v (k + e.primeDelta) with
                  | some wc => vtreeLeafCount wc
                  | none => 0
                (r1.1, r1.2 * 2 ^ (vtreeLeafCount wl - cl))
              | none => (st.1, 0)
            else (st.1, 0)
            CountCacheInv v G pRes.1 /\
            pRes.2 = modelCountOn wl.vars (fun x => evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta)) /\
            DependsOnlyOn (fun x => evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta)) wl.vars /\
            (forall p, Membership.mem pRes.1 p -> Membership.mem st.1 p \/ p.1 < idx) := by
          simp only [hp, dite_true]
          rcases hps.1 with hbc | hnc
          . cases hbc with | intro b hb =>
            simp only [hb]
            have hdepC : DependsOnlyOn (fun x => evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta)) wl.vars :=
              fun x y _ => by dsimp only; rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
            have hcntC : (match b with | false => 0 | true => 2 ^ vtreeLeafCount wl) =
                modelCountOn wl.vars (fun x => evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta)) := by
              cases b
              . symm
                rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hb), modelCountOn_const_false]
              . symm
                rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hb), modelCountOn_const_true,
                  vtree_card_vars_eq_leafCount hvalidL]
            cases b
            . exact And.intro hstInv (And.intro hcntC (And.intro hdepC (fun p hp' => Or.inl hp')))
            . exact And.intro hstInv (And.intro hcntC (And.intro hdepC (fun p hp' => Or.inl hp')))
          . have hld := vtreeNodeAtId_left_desc hu hnc.1 hnc.2.1
            cases (vtreeNodeAtId_isSome_iff wl e.primeDelta).2 (And.intro hnc.1 hnc.2.1) with
            | intro up hup =>
              have hupV : vtreeNodeAtId v (k + e.primeDelta) = some up := hld.trans hup
              have hupSubL : up.Subtree wl := vtreeNodeAtId_subtree hup
              have hdepP : DependsOnlyOn (fun x => evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta)) wl.vars :=
                fun x y hxy => hnc.2.2.dependsOnlyOn hupV x y (fun var hvar => hxy var (hupSubL.vars_subset hvar))
              have hrcP := hnc.2.2
              rw [VSSDDRespectsAt] at hrcP
              cases hndP : G.nodes[e.prime]? with
              | none => simp [hndP] at hrcP
              | some ndP =>
                simp only [hndP] at hrcP
                cases ndP with
                | const b =>
                  cases b
                  . refine And.intro hstInv (And.intro ?_ (And.intro hdepP (fun p hp' => Or.inl hp')))
                    symm; rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hndP),
                      modelCountOn_const_false]
                  . refine And.intro hstInv (And.intro ?_ (And.intro hdepP (fun p hp' => Or.inl hp')))
                    symm; rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hndP),
                      modelCountOn_const_true, vtree_card_vars_eq_leafCount hvalidL]
                | lit pos =>
                  cases hrcP with | intro var hvar =>
                  rw [hupV] at hvar; simp only [Option.some.injEq] at hvar; subst hvar
                  have hvarMem : Membership.mem wl.vars var :=
                    hupSubL.vars_subset (Finset.mem_singleton_self var)
                  refine And.intro hstInv (And.intro ?_ (And.intro hdepP (fun p hp' => Or.inl hp')))
                  rw [<- vtree_card_vars_eq_leafCount hvalidL, <- modelCountOn_lit pos hvarMem]
                  symm
                  exact modelCountOn_congr (fun x _ => evalVSSDDAt_lit _ _ _ hndP hupV)
                | decomp elsP =>
                  simp only [hupV]
                  have hncNodeP : IsNonConstNode G.nodes e.prime := by
                    intro b hb; rw [hndP] at hb; cases hb
                  have hreachP : ReachableAt G e.prime (k + e.primeDelta) :=
                    ReachableAt.prime hreach hnd he hncNodeP
                  have hihP := ih e.prime hp (k + e.primeDelta) up elsP st.1 hndP hreachP hupV hstInv
                  dsimp only at hihP
                  refine And.intro hihP.1 (And.intro ?_ (And.intro hdepP ?_))
                  . rw [hihP.2.1, <- vtree_card_vars_eq_leafCount hvalidL,
                      <- vtree_card_vars_eq_leafCount (hupSubL.isValid hvalidL)]
                    symm
                    exact modelCountOn_superset hupSubL.vars_subset (hnc.2.2.dependsOnlyOn hupV)
                  . intro p hp'
                    rcases hihP.2.2 p hp' with hOld | hLe
                    . exact Or.inl hOld
                    . exact Or.inr (Nat.lt_of_le_of_lt hLe hp)
        -- Sub factor
        let pRes :=
          if _hp : e.prime < idx then
            match G.nodes[e.prime]? with
            | some (.const false) => (st.1, 0)
            | some (.const true) => (st.1, 2 ^ vtreeLeafCount wl)
            | some (.lit _) => (st.1, 2 ^ (vtreeLeafCount wl - 1))
            | some (.decomp _) =>
              let r1 := vssddCountGo v G.nodes e.prime (k + e.primeDelta) st.1
              let cl := match vtreeNodeAtId v (k + e.primeDelta) with
                | some wc => vtreeLeafCount wc
                | none => 0
              (r1.1, r1.2 * 2 ^ (vtreeLeafCount wl - cl))
            | none => (st.1, 0)
          else (st.1, 0)
        have hS : let sRes :=
            if _hs : e.sub < idx then
              match G.nodes[e.sub]? with
              | some (.const false) => (pRes.1, 0)
              | some (.const true) => (pRes.1, 2 ^ vtreeLeafCount wr)
              | some (.lit _) => (pRes.1, 2 ^ (vtreeLeafCount wr - 1))
              | some (.decomp _) =>
                let r2 := vssddCountGo v G.nodes e.sub (k + e.subDelta) pRes.1
                let cl := match vtreeNodeAtId v (k + e.subDelta) with
                  | some wc => vtreeLeafCount wc
                  | none => 0
                (r2.1, r2.2 * 2 ^ (vtreeLeafCount wr - cl))
              | none => (pRes.1, 0)
            else (pRes.1, 0)
            CountCacheInv v G sRes.1 /\
            sRes.2 = modelCountOn wr.vars (fun x => evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) /\
            DependsOnlyOn (fun x => evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) wr.vars /\
            (forall p, Membership.mem sRes.1 p -> Membership.mem pRes.1 p \/ p.1 < idx) := by
          simp only [hs, dite_true]
          rcases hps.2 with hbc | hnc
          . cases hbc with | intro b hb =>
            simp only [hb]
            have hdepC : DependsOnlyOn (fun x => evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) wr.vars :=
              fun x y _ => by dsimp only; rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
            have hcntC : (match b with | false => 0 | true => 2 ^ vtreeLeafCount wr) =
                modelCountOn wr.vars (fun x => evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) := by
              cases b
              . symm
                rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hb), modelCountOn_const_false]
              . symm
                rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hb), modelCountOn_const_true,
                  vtree_card_vars_eq_leafCount hvalidR]
            cases b
            . exact And.intro hP.1 (And.intro hcntC (And.intro hdepC (fun p hp' => Or.inl hp')))
            . exact And.intro hP.1 (And.intro hcntC (And.intro hdepC (fun p hp' => Or.inl hp')))
          . have hrd := vtreeNodeAtId_right_desc hu hnc.1 hnc.2.1
            have hrbd : 1 <= e.subDelta - vtreeNodeCount wl /\
                e.subDelta - vtreeNodeCount wl <= vtreeNodeCount wr := by omega
            cases (vtreeNodeAtId_isSome_iff wr (e.subDelta - vtreeNodeCount wl)).2 hrbd with
            | intro us hus =>
              have husV : vtreeNodeAtId v (k + e.subDelta) = some us := hrd.trans hus
              have husSubR : us.Subtree wr := vtreeNodeAtId_subtree hus
              have hdepS : DependsOnlyOn (fun x => evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) wr.vars :=
                fun x y hxy => hnc.2.2.dependsOnlyOn husV x y (fun var hvar => hxy var (husSubR.vars_subset hvar))
              have hrcS := hnc.2.2
              rw [VSSDDRespectsAt] at hrcS
              cases hndS : G.nodes[e.sub]? with
              | none => simp [hndS] at hrcS
              | some ndS =>
                simp only [hndS] at hrcS
                cases ndS with
                | const b =>
                  cases b
                  . refine And.intro hP.1 (And.intro ?_ (And.intro hdepS (fun p hp' => Or.inl hp')))
                    symm; rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hndS),
                      modelCountOn_const_false]
                  . refine And.intro hP.1 (And.intro ?_ (And.intro hdepS (fun p hp' => Or.inl hp')))
                    symm; rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hndS),
                      modelCountOn_const_true, vtree_card_vars_eq_leafCount hvalidR]
                | lit pos =>
                  cases hrcS with | intro var hvar =>
                  rw [husV] at hvar; simp only [Option.some.injEq] at hvar; subst hvar
                  have hvarMem : Membership.mem wr.vars var :=
                    husSubR.vars_subset (Finset.mem_singleton_self var)
                  refine And.intro hP.1 (And.intro ?_ (And.intro hdepS (fun p hp' => Or.inl hp')))
                  rw [<- vtree_card_vars_eq_leafCount hvalidR, <- modelCountOn_lit pos hvarMem]
                  symm
                  exact modelCountOn_congr (fun x _ => evalVSSDDAt_lit _ _ _ hndS husV)
                | decomp elsS =>
                  simp only [husV]
                  have hncNodeS : IsNonConstNode G.nodes e.sub := by
                    intro b hb; rw [hndS] at hb; cases hb
                  have hreachS : ReachableAt G e.sub (k + e.subDelta) :=
                    ReachableAt.sub hreach hnd he hncNodeS
                  have hihS := ih e.sub hs (k + e.subDelta) us elsS pRes.1 hndS hreachS husV hP.1
                  dsimp only at hihS
                  refine And.intro hihS.1 (And.intro ?_ (And.intro hdepS ?_))
                  . rw [hihS.2.1, <- vtree_card_vars_eq_leafCount hvalidR,
                      <- vtree_card_vars_eq_leafCount (husSubR.isValid hvalidR)]
                    symm
                    exact modelCountOn_superset husSubR.vars_subset (hnc.2.2.dependsOnlyOn husV)
                  . intro p hp'
                    rcases hihS.2.2 p hp' with hOld | hLe
                    . exact Or.inl hOld
                    . exact Or.inr (Nat.lt_of_le_of_lt hLe hs)
        have hmulEq : pRes.2 * (let sRes :=
            if _hs : e.sub < idx then
              match G.nodes[e.sub]? with
              | some (.const false) => (pRes.1, 0)
              | some (.const true) => (pRes.1, 2 ^ vtreeLeafCount wr)
              | some (.lit _) => (pRes.1, 2 ^ (vtreeLeafCount wr - 1))
              | some (.decomp _) =>
                let r2 := vssddCountGo v G.nodes e.sub (k + e.subDelta) pRes.1
                let cl := match vtreeNodeAtId v (k + e.subDelta) with
                  | some wc => vtreeLeafCount wc
                  | none => 0
                (r2.1, r2.2 * 2 ^ (vtreeLeafCount wr - cl))
              | none => (pRes.1, 0)
            else (pRes.1, 0); sRes.2) =
            modelCountOn (Vtree.node wl wr).vars (fun x =>
              evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta) &&
              evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) := by
          rw [hP.2.1, hS.2.1]
          exact (modelCountOn_and_disjoint hdisjLR hP.2.2.1 hS.2.2.1).symm
        refine And.intro hS.1 (And.intro ?_ ?_)
        . change st.2 + _ = _
          rw [hmulEq]
        . intro p hp'
          rcases hS.2.2.2 p hp' with hInP | hLt
          . exact hP.2.2.2 p hInP
          . exact Or.inr hLt
      -- Foldl over elems
      have hfold : forall (ls : List VSSDDElem) (st : Prod (List (Prod Nat Nat)) Nat),
          (forall e, Membership.mem ls e -> Membership.mem elems e) ->
          CountCacheInv v G st.1 ->
          let fin := ls.foldl step st
          CountCacheInv v G fin.1 /\
          fin.2 = st.2 + (ls.map (fun e => modelCountOn (Vtree.node wl wr).vars (fun x =>
            evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta) &&
            evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)))).sum /\
          (forall p, Membership.mem fin.1 p -> Membership.mem st.1 p \/ p.1 < idx) := by
        intro ls
        induction ls with
        | nil =>
          intro st _ hstInv
          exact And.intro hstInv (And.intro (by simp) (fun p hp => Or.inl hp))
        | cons e rest ihL =>
          intro st hsub hstInv
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have h1 := hstepSpec st e (hsub e List.mem_cons_self) hstInv
          have h2 := ihL (step st e) (fun e' he' => hsub e' (List.mem_cons_of_mem e he')) h1.1
          refine And.intro h2.1 (And.intro ?_ ?_)
          . rw [h2.2.1, h1.2.1, Nat.add_assoc]
          . intro p hp
            rcases h2.2.2 p hp with hSt1 | hLt
            . exact h1.2.2 p hSt1
            . exact Or.inr hLt
      have hfin := hfold elems (cache, 0) (fun _ h => h) hinv
      dsimp only at hfin
      have hsumEq : (elems.foldl step (cache, 0)).2 =
          modelCountOn (Vtree.node wl wr).vars (fun x => evalVSSDDAt v G.nodes x idx k) := by
        rw [hfin.2.1, Nat.zero_add]
        rw [<- modelCountOn_partition (Vtree.node wl wr).vars elems
          (fun e x => evalVSSDDAt v G.nodes x e.prime (k + e.primeDelta))
          (fun e x => evalVSSDDAt v G.nodes x e.sub (k + e.subDelta)) hpart.2.1]
        symm
        exact modelCountOn_congr (fun x _ => evalVSSDDAt_decomp hnd hltAll)
      have hnotMemFin : Not (Membership.mem ((elems.foldl step (cache, 0)).1.map Prod.fst) idx) := by
        intro hm
        cases List.mem_map.1 hm with | intro p hp =>
        rcases hfin.2.2 p hp.1 with hInC | hLt
        . exact (vssdd_lookup_eq_none_iff.1 hlook) (List.mem_map.2 (Exists.intro p (And.intro hInC hp.2)))
        . omega
      refine And.intro ?_ (And.intro hsumEq ?_)
      . refine And.intro (by simp only [List.map_cons]; exact List.nodup_cons.2 (And.intro hnotMemFin hfin.1.1)) ?_
        intro i cnt hm
        simp only [List.mem_cons] at hm
        rcases hm with hEq | hOld
        . have hiEq : i = idx := congrArg Prod.fst hEq
          have hcEq : cnt = (elems.foldl step (cache, 0)).2 := congrArg Prod.snd hEq
          subst hiEq; subst hcEq
          exact And.intro hidxLt (And.intro hnonconst (Exists.intro k (Exists.intro (Vtree.node wl wr)
            (And.intro hreach (And.intro hu hsumEq)))))
        . exact hfin.1.2 i cnt hOld
      . intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hOld
        . exact Or.inr (Nat.le_refl _)
        . rcases hfin.2.2 p hOld with hC | hLt
          . exact Or.inl hC
          . exact Or.inr (Nat.le_of_lt hLt)

/-- **Soundness and Linear Cache Bound of Offset-Free Model Counting (Algorithm 2):**
under `v.IsFull`, `IsVSSDDRespecting v G`, and `IdenticalVtreeRule v G`, `vssddModelCount v G`
computes the exact `#SAT` count of `evalVSSDD v G` using at most `G.nodeCount` memo entries. -/
theorem vssddModelCount_spec {n : Nat} {v : Vtree n} {G : VSSDD}
    (hfull : v.IsFull) (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    vssddModelCount v G = (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true)).card /\
    (vssddModelCountWithCache v G).1.length <= G.nodeCount := by
  have hr := hresp.2.2
  rw [VSSDDRespectsAt] at hr
  unfold vssddModelCount vssddModelCountWithCache
  cases hnd : G.nodes[G.root]? with
  | none => simp [hnd] at hr
  | some nd =>
    simp only [hnd] at hr
    cases nd with
    | const b =>
      cases b
      . refine And.intro ?_ (Nat.zero_le _)
        rw [<- modelCountOn_univ]
        unfold evalVSSDD
        symm
        rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hnd), modelCountOn_const_false]
      . refine And.intro ?_ (Nat.zero_le _)
        rw [<- modelCountOn_univ]
        unfold evalVSSDD
        symm
        rw [modelCountOn_congr (fun x _ => evalVSSDDAt_const _ _ _ hnd), modelCountOn_const_true,
          Finset.card_univ, Fintype.card_fin]
    | lit pos =>
      cases hr with | intro var hvar =>
      refine And.intro ?_ (Nat.zero_le _)
      rw [<- modelCountOn_univ]
      unfold evalVSSDD
      symm
      rw [modelCountOn_congr (fun x _ => evalVSSDDAt_lit _ _ _ hnd hvar),
        modelCountOn_lit pos (Finset.mem_univ var), Finset.card_univ, Fintype.card_fin]
    | decomp elems =>
      cases hr with | intro wl hwl => cases hwl with | intro wr hwr =>
      have hu : vtreeNodeAtId v G.offset = some (.node wl wr) := hwr.1
      simp only [hu]
      have hinitInv : CountCacheInv v G [] := And.intro List.nodup_nil (fun _ _ h => by cases h)
      have hgo := vssddCountGo_spec hresp hIV G.root G.offset (.node wl wr) elems [] hnd
        ReachableAt.root hu hinitInv
      dsimp only at hgo
      refine And.intro ?_ ?_
      . rw [<- modelCountOn_univ, hgo.2.1]
        have hsub : (Vtree.node wl wr).vars <= Finset.univ := Finset.subset_univ _
        have hvalidW : (Vtree.node wl wr).IsValid := (vtreeNodeAtId_subtree hu).isValid hfull.1
        rw [<- vtree_card_vars_eq_leafCount hvalidW]
        have hsubCard : n - (Vtree.node wl wr).vars.card =
            (Finset.univ : Finset (Fin n)).card - (Vtree.node wl wr).vars.card := by
          rw [Finset.card_univ, Fintype.card_fin]
        rw [hsubCard]
        symm
        exact modelCountOn_superset hsub (hresp.2.2.dependsOnlyOn hu)
      . have hlen : (vssddCountGo v G.nodes G.root G.offset []).1.length =
            ((vssddCountGo v G.nodes G.root G.offset []).1.map Prod.fst).length := by simp
        rw [hlen]
        exact nodup_lt_length_le _ G.nodeCount hgo.1.1 (fun x hx => by
          cases List.mem_map.1 hx with | intro p hp =>
          rw [<- hp.2]
          exact (hgo.1.2 p.1 p.2 hp.1).1)

end ModelCounting

/-! ## Section 2: Repaired Conditioning (Algorithm 3) -/

section Conditioning

/-- First-match lookup of variable `var` in a literal list (term) `S`. -/
def termLookup {n : Nat} : List (Prod (Fin n) Bool) -> Fin n -> Option Bool
  | [], _ => none
  | (v, b) :: rest, var => if v == var then some b else termLookup rest var

/-- Applies conditioning term `S` to assignment `x`, overriding each variable bound in `S`. -/
def applyTerm {n : Nat} (S : List (Prod (Fin n) Bool)) (x : Fin n -> Bool) (var : Fin n) : Bool :=
  (termLookup S var).getD (x var)

/-- Decidable test checking whether any leaf variable of vtree `u` appears in term `S`. -/
def vtreeHasTermVar {n : Nat} : Vtree n -> List (Prod (Fin n) Bool) -> Bool
  | .leaf var, S => (termLookup S var).isSome
  | .node l r, S => vtreeHasTermVar l S || vtreeHasTermVar r S

/-- `termLookup S var = some b` implies `(var, b)` occurs in `S`. -/
theorem termLookup_some_mem {n : Nat} {S : List (Prod (Fin n) Bool)} {var : Fin n} {b : Bool}
    (h : termLookup S var = some b) : Membership.mem S (var, b) := by
  induction S with
  | nil => simp [termLookup] at h
  | cons p rest ih =>
    cases p with | mk v bv =>
    simp only [termLookup] at h
    by_cases hv : v == var
    . simp only [hv, ite_true, Option.some.injEq] at h
      have hvEq : v = var := beq_iff_eq.1 hv
      subst hvEq; subst h
      exact List.mem_cons_self
    . have hvF : (v == var) = false := Bool.eq_false_iff.2 hv
      simp only [hvF, Bool.false_eq_true, ite_false] at h
      exact List.mem_cons_of_mem (v, bv) (ih h)

/-- If `vtreeHasTermVar u S = false`, then `termLookup S var = none` for every `var` in `u.vars`. -/
theorem termLookup_none_of_vtreeHasTermVar_false {n : Nat} {u : Vtree n}
    {S : List (Prod (Fin n) Bool)} (h : vtreeHasTermVar u S = false)
    {var : Fin n} (hmem : Membership.mem u.vars var) : termLookup S var = none := by
  induction u with
  | leaf w =>
    have hEq : var = w := Finset.mem_singleton.1 hmem
    subst hEq
    simp only [vtreeHasTermVar, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    exact h
  | node l r ihl ihr =>
    simp only [vtreeHasTermVar, Bool.or_eq_false_iff] at h
    simp only [Vtree.vars, Finset.mem_union] at hmem
    rcases hmem with hl | hr
    . exact ihl h.1 hl
    . exact ihr h.2 hr

/-- If `vtreeHasTermVar u S = true`, then some entry of `S` has its variable in `u.vars`. -/
theorem exists_mem_of_vtreeHasTermVar_true {n : Nat} {u : Vtree n}
    {S : List (Prod (Fin n) Bool)} (h : vtreeHasTermVar u S = true) :
    exists p : Prod (Fin n) Bool, Membership.mem S p /\ Membership.mem u.vars p.1 := by
  induction u with
  | leaf w =>
    simp only [vtreeHasTermVar] at h
    cases hl : termLookup S w with
    | none => simp [hl] at h
    | some b =>
      exact Exists.intro (w, b) (And.intro (termLookup_some_mem hl) (Finset.mem_singleton_self w))
  | node l r ihl ihr =>
    simp only [vtreeHasTermVar, Bool.or_eq_true] at h
    rcases h with hl | hr
    . cases ihl hl with | intro p hp =>
      exact Exists.intro p (And.intro hp.1 (Finset.mem_union_left _ hp.2))
    . cases ihr hr with | intro p hp =>
      exact Exists.intro p (And.intro hp.1 (Finset.mem_union_right _ hp.2))

/-- Mutable state threaded through repaired Algorithm 3 (`Cond`):
`nodes` begins with prefix `G.nodes ++ [const false, const true]`, `nodeEw` records the canonical
minimum isomorphic vtree ID `e(w)` for newly interned nodes, `cache` memoizes `(idx, k)`, and
`uniqTable` interns `(e(w), gamma)`. -/
structure CondState where
  -- Topologically ordered VS-SDD node table (prefixed by `G.nodes ++ [const false, const true]`).
  nodes : List VSSDDNode
  -- Canonical minimum isomorphic vtree ID `e(w)` per vertex (`0` for constants / prefix slots).
  nodeEw : List Nat
  -- Memoization cache keyed by `(idx, k)`.
  cache : List (Prod (Prod Nat Nat) Nat)
  -- Unique-table keyed by `(e(w), gamma)` enforcing the identical vtree rule.
  uniqTable : List (Prod (Prod Nat (List VSSDDElem)) Nat)
  deriving DecidableEq, Repr

/-- Initial conditioning state preserving `G.nodes` verbatim as prefix `[0 .. G.nodes.length)`
and appending dedicated constants `cFalse = G.nodes.length`, `cTrue = G.nodes.length + 1`. -/
def CondState.init (G : VSSDD) : CondState :=
  { nodes := G.nodes ++ [.const false, .const true]
    nodeEw := List.replicate (G.nodes.length + 2) 0
    cache := []
    uniqTable := [] }

/-- Unique-table interning step for repaired Algorithm 3, keyed by `(e(w), gamma)`. -/
def condIntern (st : CondState) (ew : Nat) (gamma : List VSSDDElem) : Prod CondState Nat :=
  match st.uniqTable.lookup (ew, gamma) with
  | some outIdx => (st, outIdx)
  | none =>
    let outIdx := st.nodes.length
    ({ nodes := st.nodes ++ [.decomp gamma]
       nodeEw := st.nodeEw ++ [ew]
       cache := st.cache
       uniqTable := ((ew, gamma), outIdx) :: st.uniqTable }, outIdx)

/-- Repaired Algorithm 3 (`Cond`): conditions vertex `idx` of `G` at offset `k` on term `S`,
with zero-copy reuse on variable-disjoint subtrees, `UniqTable(e(w), gamma)` sharing, and
`vssddConsistentAt` bottom-prime pruning to preserve `IsVSSDDPartition`. -/
def vssddCondGo {n : Nat} (v : Vtree n) (G : VSSDD) (S : List (Prod (Fin n) Bool))
    (idx k : Nat) (st : CondState) : Prod CondState Nat :=
  match G.nodes[idx]? with
  | none => (st, G.nodes.length)
  | some (.const _) => (st, idx)
  | some (.lit pos) =>
    match vtreeNodeAtId v k with
    | some (.leaf var) =>
      match termLookup S var with
      | some val => (st, if val == pos then G.nodes.length + 1 else G.nodes.length)
      | none => (st, idx)
    | _ => (st, idx)
  | some (.decomp elems) =>
    match vtreeNodeAtId v k with
    | none => (st, idx)
    | some w =>
      if vtreeHasTermVar w S then
        match st.cache.lookup (idx, k) with
        | some outIdx => (st, outIdx)
        | none =>
          let step (acc : Prod CondState (List VSSDDElem)) (e : VSSDDElem) :
              Prod CondState (List VSSDDElem) :=
            let pRes :=
              if _hp : e.prime < idx then vssddCondGo v G S e.prime (k + e.primeDelta) acc.1
              else (acc.1, G.nodes.length)
            if vssddConsistentAt pRes.1.nodes pRes.2 then
              let sRes :=
                if _hs : e.sub < idx then vssddCondGo v G S e.sub (k + e.subDelta) pRes.1
                else (pRes.1, G.nodes.length)
              let pDelta := match sRes.1.nodes[pRes.2]? with
                | some (.const _) => 0
                | _ => e.primeDelta
              let sDelta := match sRes.1.nodes[sRes.2]? with
                | some (.const _) => 0
                | _ => e.subDelta
              (sRes.1, acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])
            else (pRes.1, acc.2)
          let fin := elems.foldl step (st, [])
          let ew := vtreeMinIsoId v k
          let res := condIntern fin.1 ew fin.2
          let stFinal : CondState :=
            { nodes := res.1.nodes
              nodeEw := res.1.nodeEw
              cache := ((idx, k), res.2) :: res.1.cache
              uniqTable := res.1.uniqTable }
          (stFinal, res.2)
      else (st, idx)
termination_by idx

/-- Top-level repaired conditioning transformation `CD` (Algorithm 3). -/
def vssddCond {n : Nat} (v : Vtree n) (G : VSSDD) (S : List (Prod (Fin n) Bool)) : VSSDD :=
  let res := vssddCondGo v G S G.root G.offset (CondState.init G)
  let outOff := match res.1.nodes[res.2]? with
    | some (.const _) => 0
    | _ => G.offset
  { nodes := res.1.nodes, root := res.2, offset := outOff }

/-- Sum of decomposition element counts over a node list. -/
private def condNodesDecompSize (nodes : List VSSDDNode) : Nat :=
  (nodes.map VSSDDNode.decompSize).sum

/-- Decomposition size of a single vertex index in `nodes` (`0` for non-decompositions). -/
private def condDecompLen (nodes : List VSSDDNode) (idx : Nat) : Nat :=
  match nodes[idx]? with
  | some (.decomp elems) => elems.length
  | _ => 0

/-- Helper: decomposition size of a prefix equals the sum of `condDecompLen` over `List.range`. -/
private theorem sum_condDecompLen_range (nodes : List VSSDDNode) :
    ((List.range nodes.length).map (condDecompLen nodes)).sum = condNodesDecompSize nodes := by
  have haux : forall (k : Nat), k <= nodes.length ->
      ((List.range k).map (condDecompLen nodes)).sum =
      condNodesDecompSize (nodes.take k) := by
    intro k
    induction k with
    | zero => intro _; simp [condNodesDecompSize]
    | succ k ih =>
      intro hk
      have hlt : k < nodes.length := by omega
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), List.take_succ_eq_append_getElem hlt]
      simp only [List.map_singleton, List.sum_singleton, condNodesDecompSize, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      congr 1
      unfold condDecompLen
      rw [List.getElem?_eq_getElem hlt]
      cases nodes[k] <;> rfl
  have h := haux nodes.length (Nat.le_refl _)
  rw [List.take_length] at h
  exact h

/-- Choice-free injective-relation sum bound on a `Nodup` list. -/
private theorem cond_list_sum_le_of_rel {alpha beta : Type}
    (L : List alpha) (T : List beta) (w : alpha -> Nat) (wt : beta -> Nat) (R : alpha -> beta -> Prop)
    (hnd : L.Nodup)
    (hex : forall a, Membership.mem L a -> exists b, Membership.mem T b /\ R a b /\ w a <= wt b)
    (hinj : forall a1 a2 b, Membership.mem L a1 -> Membership.mem L a2 -> R a1 b -> R a2 b -> a1 = a2) :
    (L.map w).sum <= (T.map wt).sum := by
  induction L generalizing T with
  | nil => simp
  | cons a rest ih =>
    have hndC := List.nodup_cons.1 hnd
    cases hex a List.mem_cons_self with | intro b hb =>
    cases List.append_of_mem hb.1 with | intro t1 h1 =>
    cases h1 with | intro t2 htEq =>
    have hexRest : forall x, Membership.mem rest x ->
        exists b', Membership.mem (t1 ++ t2) b' /\ R x b' /\ w x <= wt b' := by
      intro x hx
      cases hex x (List.mem_cons_of_mem a hx) with | intro b' hb' =>
      refine Exists.intro b' (And.intro ?_ hb'.2)
      have hmb := hb'.1; rw [htEq] at hmb
      simp only [List.mem_append, List.mem_cons] at hmb
      simp only [List.mem_append]
      rcases hmb with hL | hEq | hR
      . exact Or.inl hL
      . exfalso
        rw [hEq] at hb'
        have hxa : x = a := hinj x a b (List.mem_cons_of_mem a hx) List.mem_cons_self hb'.2.1 hb.2.1
        subst hxa; exact hndC.1 hx
      . exact Or.inr hR
    have hrec := ih (t1 ++ t2) hndC.2 hexRest
      (fun x y b' hx hy => hinj x y b' (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))
    rw [htEq]
    simp only [List.map_append, List.sum_append] at hrec
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    omega

/-- Helper: sum of `flatMap` equals sum of mapped inner sums. -/
private theorem cond_list_sum_flatMap {alpha beta : Type} (L : List alpha) (f : alpha -> List beta)
    (w : beta -> Nat) :
    ((L.flatMap f).map w).sum = (L.map (fun a => ((f a).map w).sum)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Helper: sum of a constant list. -/
private theorem cond_list_sum_const {alpha : Type} (L : List alpha) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a rest ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Helper: pulling a right factor out of a list sum. -/
private theorem cond_list_sum_mul_right (c : Nat) (L : List Nat) :
    (L.map (fun x => x * c)).sum = L.sum * c := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.add_mul]

/-- Output vertex canonical-vtree invariant for `vssddCondGo`: every non-constant vertex in
`st.nodes` either belongs to the original prefix `G.nodes` (with a reachable offset in `G` whose
vtree subtree is isomorphic to `ID^{-1}(k)`) or is a newly interned vertex `>= G.nodes.length + 2`
recording `nodeEw[outIdx]? = some (vtreeMinIsoId v k)`. -/
private def CondOutEw {n : Nat} (v : Vtree n) (G : VSSDD) (st : CondState)
    (outIdx k : Nat) : Prop :=
  outIdx < st.nodes.length /\
  ((exists b, st.nodes[outIdx]? = some (.const b)) \/
   (outIdx < G.nodes.length /\ exists (k0 : Nat) (u0 u : Vtree n),
      ReachableAt G outIdx k0 /\ vtreeNodeAtId v k0 = some u0 /\ vtreeNodeAtId v k = some u /\
      vtreeIsIso u0 u = true) \/
   (G.nodes.length + 2 <= outIdx /\ exists u : Vtree n,
      vtreeNodeAtId v k = some u /\ st.nodeEw[outIdx]? = some (vtreeMinIsoId v k)))

/-- `CondOutEw` is preserved when extending `st.nodes` and `st.nodeEw` by appending. -/
private theorem condOutEw_extend {n : Nat} {v : Vtree n} {G : VSSDD}
    {st1 st2 : CondState} {outIdx k : Nat}
    (hprefN : exists sufN, st2.nodes = st1.nodes ++ sufN)
    (hprefE : exists sufE, st2.nodeEw = st1.nodeEw ++ sufE)
    (hlenE1 : st1.nodeEw.length = st1.nodes.length)
    (h : CondOutEw v G st1 outIdx k) : CondOutEw v G st2 outIdx k := by
  cases hprefN with | intro sufN hsufN =>
  cases hprefE with | intro sufE hsufE =>
  have hlt2 : outIdx < st2.nodes.length := by have := h.1; rw [hsufN, List.length_append]; omega
  refine And.intro hlt2 ?_
  rcases h.2 with hbc | hOld | hNew
  . cases hbc with | intro b hb =>
    exact Or.inl (Exists.intro b (by rw [hsufN, List.getElem?_append_left h.1]; exact hb))
  . exact Or.inr (Or.inl hOld)
  . exact Or.inr (Or.inr (And.intro hNew.1 (by
      cases hNew.2 with | intro u hu =>
      exact Exists.intro u (And.intro hu.1 (by
        have := h.1; rw [hsufE, List.getElem?_append_left (by omega)]; exact hu.2)))))

/-- Global structural, semantic, cache, and size invariant for `CondState` during Algorithm 3. -/
private def CondStateInv {n : Nat} (v : Vtree n) (G : VSSDD) (S : List (Prod (Fin n) Bool))
    (st : CondState) : Prop :=
  (exists sufN, st.nodes = (G.nodes ++ [.const false, .const true]) ++ sufN) /\
  st.nodeEw.length = st.nodes.length /\
  (forall (j : Nat) (elems : List VSSDDElem),
    st.nodes[j]? = some (.decomp elems) ->
      forall e, Membership.mem elems e -> e.prime < j /\ e.sub < j) /\
  (forall (j : Nat) (gamma : List VSSDDElem),
    G.nodes.length + 2 <= j -> st.nodes[j]? = some (.decomp gamma) ->
      exists (k1 : Nat) (u1 : Vtree n),
        vtreeNodeAtId v k1 = some u1 /\
        st.nodeEw[j]? = some (vtreeMinIsoId v k1) /\
        VSSDDRespectsAt v st.nodes j k1 /\
        forall e, Membership.mem gamma e ->
          CondOutEw v G st e.prime (k1 + e.primeDelta) /\
          CondOutEw v G st e.sub (k1 + e.subDelta)) /\
  (forall (ew : Nat) (gamma : List VSSDDElem) (outIdx : Nat),
    Membership.mem st.uniqTable ((ew, gamma), outIdx) ->
      G.nodes.length + 2 <= outIdx /\ outIdx < st.nodes.length /\
      st.nodes[outIdx]? = some (.decomp gamma) /\ st.nodeEw[outIdx]? = some ew) /\
  (st.cache.map Prod.fst).Nodup /\
  (forall (idx k outIdx : Nat), Membership.mem st.cache ((idx, k), outIdx) ->
    idx < G.nodes.length /\
    (exists els, G.nodes[idx]? = some (.decomp els)) /\
    ReachableAt G idx k /\
    (exists w : Vtree n, vtreeNodeAtId v k = some w /\ vtreeHasTermVar w S = true) /\
    CondOutEw v G st outIdx k /\
    VSSDDRespectsAt v st.nodes outIdx k /\
    (forall x : Fin n -> Bool,
      evalVSSDDAt v st.nodes x outIdx k = evalVSSDDAt v G.nodes (applyTerm S x) idx k)) /\
  st.nodes.length <= G.nodes.length + 2 + st.cache.length /\
  condNodesDecompSize st.nodes <= G.decompSize + (st.cache.map (fun p => condDecompLen G.nodes p.1.1)).sum

/-- `CondState.init G` satisfies `CondStateInv`. -/
private theorem condStateInit_inv {n : Nat} {v : Vtree n} {G : VSSDD}
    (S : List (Prod (Fin n) Bool)) (hresp : IsVSSDDRespecting v G) :
    CondStateInv v G S (CondState.init G) := by
  refine And.intro (Exists.intro [] (by simp [CondState.init]))
    (And.intro (by simp [CondState.init]) (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro List.nodup_nil (And.intro ?_ (And.intro ?_ ?_)))))))
  . intro j elems hj e he
    simp only [CondState.init] at hj
    by_cases hlt : j < G.nodes.length
    . rw [List.getElem?_append_left hlt] at hj
      exact hresp.2.1.2 j elems hj e he
    . rw [List.getElem?_append_right (by omega)] at hj
      cases hrem : j - G.nodes.length with
      | zero => rw [hrem] at hj; simp at hj
      | succ d =>
        cases d with
        | zero => rw [hrem] at hj; simp at hj
        | succ _ => rw [hrem] at hj; simp at hj
  . intro j gamma hge hj
    simp only [CondState.init] at hj
    rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  . intro _ _ _ h; cases h
  . intro _ _ _ h; cases h
  . simp [CondState.init]
  . simp [CondState.init, condNodesDecompSize, VSSDD.decompSize, VSSDDNode.decompSize]

/-- Helper: `condIntern` preserves `CondStateInv` (modulo adding the cache entry afterward) and
establishes `CondOutEw` and `VSSDDRespectsAt` at `k`. -/
private theorem condIntern_spec {n : Nat} {v : Vtree n} {G : VSSDD} {S : List (Prod (Fin n) Bool)}
    {st : CondState} {k : Nat} {u : Vtree n} {gamma : List VSSDDElem}
    (hv : v.IsValid) (hinv : CondStateInv v G S st)
    (hu : vtreeNodeAtId v k = some u)
    (hgammaLt : forall e, Membership.mem gamma e -> e.prime < st.nodes.length /\ e.sub < st.nodes.length)
    (hgammaCh : forall e, Membership.mem gamma e ->
      CondOutEw v G st e.prime (k + e.primeDelta) /\ CondOutEw v G st e.sub (k + e.subDelta))
    (hgammaResp : VSSDDRespectsAt v (st.nodes ++ [.decomp gamma]) st.nodes.length k) :
    let res := condIntern st (vtreeMinIsoId v k) gamma
    (exists sufN, res.1.nodes = st.nodes ++ sufN) /\
    (exists sufE, res.1.nodeEw = st.nodeEw ++ sufE) /\
    res.1.cache = st.cache /\
    res.1.nodes.length <= st.nodes.length + 1 /\
    condNodesDecompSize res.1.nodes <= condNodesDecompSize st.nodes + gamma.length /\
    res.1.nodeEw.length = res.1.nodes.length /\
    (forall (j : Nat) (els : List VSSDDElem),
      res.1.nodes[j]? = some (.decomp els) ->
        forall e, Membership.mem els e -> e.prime < j /\ e.sub < j) /\
    (forall (j : Nat) (g' : List VSSDDElem),
      G.nodes.length + 2 <= j -> res.1.nodes[j]? = some (.decomp g') ->
        exists (k1 : Nat) (u1 : Vtree n),
          vtreeNodeAtId v k1 = some u1 /\
          res.1.nodeEw[j]? = some (vtreeMinIsoId v k1) /\
          VSSDDRespectsAt v res.1.nodes j k1 /\
          forall e, Membership.mem g' e ->
            CondOutEw v G res.1 e.prime (k1 + e.primeDelta) /\
            CondOutEw v G res.1 e.sub (k1 + e.subDelta)) /\
    (forall (ew : Nat) (g' : List VSSDDElem) (outIdx : Nat),
      Membership.mem res.1.uniqTable ((ew, g'), outIdx) ->
        G.nodes.length + 2 <= outIdx /\ outIdx < res.1.nodes.length /\
        res.1.nodes[outIdx]? = some (.decomp g') /\ res.1.nodeEw[outIdx]? = some ew) /\
    CondOutEw v G res.1 res.2 k /\
    VSSDDRespectsAt v res.1.nodes res.2 k /\
    res.1.nodes[res.2]? = some (.decomp gamma) /\
    (forall x : Fin n -> Bool,
      evalVSSDDAt v res.1.nodes x res.2 k =
        gamma.any (fun e => evalVSSDDAt v st.nodes x e.prime (k + e.primeDelta) &&
          evalVSSDDAt v st.nodes x e.sub (k + e.subDelta))) := by
  dsimp only
  unfold condIntern
  cases hlook : st.uniqTable.lookup (vtreeMinIsoId v k, gamma) with
  | some outIdx =>
    have hmem := vssdd_mem_of_lookup_eq_some hlook
    have hspec := hinv.2.2.2.2.1 (vtreeMinIsoId v k) gamma outIdx hmem
    have hjSpec := hinv.2.2.2.1 outIdx gamma hspec.1 hspec.2.2.1
    cases hjSpec with | intro k1 hk1 => cases hk1 with | intro u1 hu1 =>
    have hminEq : vtreeMinIsoId v k1 = vtreeMinIsoId v k := by
      have h1 := hu1.2.1; rw [hspec.2.2.2] at h1; exact Option.some.inj h1.symm
    have hiso : vtreeIsIso u1 u = true := (vtreeMinIsoId_eq_iff hu1.1 hu).1 hminEq
    have hrespK : VSSDDRespectsAt v st.nodes outIdx k :=
      (vssdd_shift_invariance hu1.1 hu hiso
        (isoPerm_spec hv (vtreeNodeAtId_subtree hu1.1) (vtreeNodeAtId_subtree hu) hiso)
        hu1.2.2.1).1
    have hwfOut : forall e, Membership.mem gamma e -> e.prime < outIdx /\ e.sub < outIdx :=
      hinv.2.2.1 outIdx gamma hspec.2.2.1
    refine And.intro (Exists.intro [] (by simp))
      (And.intro (Exists.intro [] (by simp)) (And.intro rfl (And.intro (Nat.le_succ _)
        (And.intro (Nat.le_add_right _ _) (And.intro hinv.2.1 (And.intro hinv.2.2.1
          (And.intro hinv.2.2.2.1 (And.intro hinv.2.2.2.2.1
            (And.intro (And.intro hspec.2.1 (Or.inr (Or.inr (And.intro hspec.1
              (Exists.intro u (And.intro hu hspec.2.2.2))))))
              (And.intro hrespK (And.intro hspec.2.2.1 (fun x =>
                evalVSSDDAt_decomp hspec.2.2.1 hwfOut))))))))))))
  | none =>
    let outIdx := st.nodes.length
    have hgeOut : G.nodes.length + 2 <= outIdx := by
      cases hinv.1 with | intro sufN hsufN =>
      have : st.nodes.length = G.nodes.length + 2 + sufN.length := by
        rw [hsufN]; simp; omega
      omega
    have hndNew : (st.nodes ++ [.decomp gamma])[outIdx]? = some (.decomp gamma) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    have hewNew : (st.nodeEw ++ [vtreeMinIsoId v k])[outIdx]? = some (vtreeMinIsoId v k) := by
      have hlenE := hinv.2.1
      rw [List.getElem?_append_right (by dsimp only [outIdx]; omega)]; simp [outIdx, hlenE]
    have hprefN : exists sufN, st.nodes ++ [.decomp gamma] = st.nodes ++ sufN :=
      Exists.intro [.decomp gamma] rfl
    have hprefE : exists sufE, st.nodeEw ++ [vtreeMinIsoId v k] = st.nodeEw ++ sufE :=
      Exists.intro [vtreeMinIsoId v k] rfl
    refine And.intro hprefN (And.intro hprefE (And.intro rfl (And.intro (by simp)
      (And.intro (by simp [condNodesDecompSize, VSSDDNode.decompSize])
        (And.intro (by simp [hinv.2.1]) (And.intro ?_ (And.intro ?_ (And.intro ?_
          (And.intro ?_ (And.intro hgammaResp (And.intro hndNew ?_)))))))))))
    . intro j els hj e he
      by_cases hlt : j < st.nodes.length
      . rw [List.getElem?_append_left hlt] at hj
        exact hinv.2.2.1 j els hj e he
      . by_cases heq : j = st.nodes.length
        . subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hj
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
            VSSDDNode.decomp.injEq] at hj
          subst hj
          exact hgammaLt e he
        . rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
    . intro j g' hge hj
      by_cases hlt : j < st.nodes.length
      . rw [List.getElem?_append_left hlt] at hj
        cases hinv.2.2.2.1 j g' hge hj with | intro k1 hk1 => cases hk1 with | intro u1 hu1 =>
        refine Exists.intro k1 (Exists.intro u1 (And.intro hu1.1 (And.intro ?_ (And.intro ?_ ?_))))
        . have hlenE := hinv.2.1; rw [List.getElem?_append_left (by omega)]; exact hu1.2.1
        . exact hu1.2.2.1.append_prefix hlt
        . intro e he
          have hc := hu1.2.2.2 e he
          exact And.intro (condOutEw_extend hprefN hprefE hinv.2.1 hc.1)
            (condOutEw_extend hprefN hprefE hinv.2.1 hc.2)
      . by_cases heq : j = st.nodes.length
        . subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hj
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
            VSSDDNode.decomp.injEq] at hj
          subst hj
          refine Exists.intro k (Exists.intro u (And.intro hu (And.intro hewNew
            (And.intro hgammaResp (fun e he => ?_)))))
          have hc := hgammaCh e he
          exact And.intro (condOutEw_extend hprefN hprefE hinv.2.1 hc.1)
            (condOutEw_extend hprefN hprefE hinv.2.1 hc.2)
        . rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
    . intro ew g' idx' hm
      simp only [List.mem_cons] at hm
      rcases hm with hEq | hOld
      . have h1 : ew = vtreeMinIsoId v k := congrArg (fun p => p.1.1) hEq
        have h2 : g' = gamma := congrArg (fun p => p.1.2) hEq
        have h3 : idx' = outIdx := congrArg Prod.snd hEq
        subst h1; subst h2; subst h3
        exact And.intro hgeOut (And.intro (by simp [outIdx]) (And.intro hndNew hewNew))
      . have ho := hinv.2.2.2.2.1 ew g' idx' hOld
        have hlenE := hinv.2.1
        refine And.intro ho.1 (And.intro (by simp; omega) (And.intro ?_ ?_))
        . rw [List.getElem?_append_left ho.2.1]; exact ho.2.2.1
        . have := ho.2.1; rw [List.getElem?_append_left (by omega)]; exact ho.2.2.2
    . exact And.intro (by simp) (Or.inr (Or.inr (And.intro hgeOut
        (Exists.intro u (And.intro hu hewNew)))))
    . intro x
      rw [evalVSSDDAt_decomp hndNew hgammaLt]
      apply q_any_congr
      intro e he
      have hlt := hgammaLt e he
      rw [evalVSSDDAt_append_prefix v st.nodes [.decomp gamma] x e.prime (k + e.primeDelta) hlt.1,
        evalVSSDDAt_append_prefix v st.nodes [.decomp gamma] x e.sub (k + e.subDelta) hlt.2]

/-- Core soundness, prefix-monotonicity, and cache-preservation theorem for `vssddCondGo`. -/
private theorem vssddCondGo_spec {n : Nat} {v : Vtree n} {G : VSSDD}
    (S : List (Prod (Fin n) Bool)) (hresp : IsVSSDDRespecting v G) (_hIV : IdenticalVtreeRule v G)
    (idx k : Nat) (st : CondState)
    (hidxLt : idx < G.nodes.length) (hrAt : VSSDDRespectsAt v G.nodes idx k)
    (hreach : IsNonConstNode G.nodes idx -> ReachableAt G idx k)
    (hinv : CondStateInv v G S st) :
    let res := vssddCondGo v G S idx k st
    CondStateInv v G S res.1 /\
    (exists sufN, res.1.nodes = st.nodes ++ sufN) /\
    (exists sufE, res.1.nodeEw = st.nodeEw ++ sufE) /\
    (forall p, Membership.mem res.1.cache p -> Membership.mem st.cache p \/ p.1.1 <= idx) /\
    CondOutEw v G res.1 res.2 k /\
    VSSDDRespectsAt v res.1.nodes res.2 k /\
    (forall x : Fin n -> Bool,
      evalVSSDDAt v res.1.nodes x res.2 k = evalVSSDDAt v G.nodes (applyTerm S x) idx k) := by
  induction idx using Nat.strong_induction_on generalizing k st with
  | h idx ih =>
    have hrespG := hrAt
    rw [VSSDDRespectsAt] at hrespG
    have hGpref : exists suf0, st.nodes = G.nodes ++ suf0 := by
      cases hinv.1 with | intro sufN hsufN =>
      exact Exists.intro ([.const false, .const true] ++ sufN) (by rw [hsufN, List.append_assoc])
    have hcFalseAt : st.nodes[G.nodes.length]? = some (.const false) := by
      cases hinv.1 with | intro sufN hsufN =>
      rw [hsufN, List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hcTrueAt : st.nodes[G.nodes.length + 1]? = some (.const true) := by
      cases hinv.1 with | intro sufN hsufN =>
      rw [hsufN, List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
      simp [show G.nodes.length + 1 - G.nodes.length = 1 by omega]
    have hcTrueLt : G.nodes.length + 1 < st.nodes.length := by
      cases hinv.1 with | intro sufN hsufN => rw [hsufN]; simp
    have hcFalseLt : G.nodes.length < st.nodes.length := by omega
    rw [vssddCondGo]
    cases hnd : G.nodes[idx]? with
    | none => simp [hnd] at hrespG
    | some nd =>
      simp only [hnd] at hrespG
      cases nd with
      | const b =>
        have hndSt : st.nodes[idx]? = some (.const b) := by
          cases hGpref with | intro suf0 hsuf0 =>
          rw [hsuf0, List.getElem?_append_left hidxLt]; exact hnd
        refine And.intro hinv (And.intro (Exists.intro [] (by simp))
          (And.intro (Exists.intro [] (by simp)) (And.intro (fun p hp => Or.inl hp)
            (And.intro (And.intro (Nat.lt_trans hidxLt hcFalseLt) (Or.inl (Exists.intro b hndSt)))
              (And.intro (by rw [VSSDDRespectsAt, hndSt]; trivial) (fun x => by
                rw [evalVSSDDAt_const _ _ _ hndSt, evalVSSDDAt_const _ _ _ hnd]))))))
      | lit pos =>
        cases hrespG with | intro var hvar =>
        simp only [hvar]
        cases htl : termLookup S var with
        | none =>
          have hnc : IsNonConstNode G.nodes idx := by intro b hb; rw [hnd] at hb; cases hb
          have hndSt : st.nodes[idx]? = some (.lit pos) := by
            cases hGpref with | intro suf0 hsuf0 =>
            rw [hsuf0, List.getElem?_append_left hidxLt]; exact hnd
          refine And.intro hinv (And.intro (Exists.intro [] (by simp))
            (And.intro (Exists.intro [] (by simp)) (And.intro (fun p hp => Or.inl hp)
              (And.intro (And.intro (Nat.lt_trans hidxLt hcFalseLt) (Or.inr (Or.inl (And.intro hidxLt
                (Exists.intro k (Exists.intro (.leaf var) (Exists.intro (.leaf var)
                  (And.intro (hreach hnc) (And.intro hvar (And.intro hvar (vtreeIsIso_refl _)))))))))))
                (And.intro (by rw [VSSDDRespectsAt, hndSt]; exact Exists.intro var hvar) (fun x => by
                  rw [evalVSSDDAt_lit _ _ _ hndSt hvar, evalVSSDDAt_lit _ _ _ hnd hvar]
                  simp [applyTerm, htl]))))))
        | some val =>
          by_cases heqv : val == pos
          . simp only [heqv, ite_true]
            have hvp : val = pos := beq_iff_eq.1 heqv
            subst hvp
            refine And.intro hinv (And.intro (Exists.intro [] (by simp))
              (And.intro (Exists.intro [] (by simp)) (And.intro (fun p hp => Or.inl hp)
                (And.intro (And.intro hcTrueLt (Or.inl (Exists.intro true hcTrueAt)))
                  (And.intro (by rw [VSSDDRespectsAt, hcTrueAt]; trivial) (fun x => by
                    rw [evalVSSDDAt_const _ _ _ hcTrueAt, evalVSSDDAt_lit _ _ _ hnd hvar]
                    simp [applyTerm, htl]))))))
          . have hF : (val == pos) = false := Bool.eq_false_iff.2 heqv
            simp only [hF, Bool.false_eq_true, ite_false]
            have hne : Ne val pos := fun h => heqv (beq_iff_eq.2 h)
            refine And.intro hinv (And.intro (Exists.intro [] (by simp))
              (And.intro (Exists.intro [] (by simp)) (And.intro (fun p hp => Or.inl hp)
                (And.intro (And.intro hcFalseLt (Or.inl (Exists.intro false hcFalseAt)))
                  (And.intro (by rw [VSSDDRespectsAt, hcFalseAt]; trivial) (fun x => by
                    rw [evalVSSDDAt_const _ _ _ hcFalseAt, evalVSSDDAt_lit _ _ _ hnd hvar]
                    simp [applyTerm, htl]
                    cases val <;> cases pos <;> simp at hne <;> rfl))))))
      | decomp elems =>
        have hnc : IsNonConstNode G.nodes idx := by intro b hb; rw [hnd] at hb; cases hb
        have hreachIdx : ReachableAt G idx k := hreach hnc
        cases hrespG with | intro wl hwl => cases hwl with | intro wr hwr =>
        have hkw : vtreeNodeAtId v k = some (.node wl wr) := hwr.1
        have helems := hwr.2.1
        have hpart := hwr.2.2
        simp only [hkw]
        by_cases hhas : vtreeHasTermVar (.node wl wr) S = true
        . simp only [hhas, ite_true]
          cases hlook : st.cache.lookup (idx, k) with
          | some outIdx =>
            have hmem := vssdd_mem_of_lookup_eq_some hlook
            have hcs := hinv.2.2.2.2.2.2.1 idx k outIdx hmem
            refine And.intro hinv (And.intro (Exists.intro [] (by simp))
              (And.intro (Exists.intro [] (by simp)) (And.intro (fun p hp => Or.inl hp)
                (And.intro hcs.2.2.2.2.1 (And.intro hcs.2.2.2.2.2.1 hcs.2.2.2.2.2.2)))))
          | none =>
            let step (acc : Prod CondState (List VSSDDElem)) (e : VSSDDElem) :
                Prod CondState (List VSSDDElem) :=
              let pRes :=
                if _hp : e.prime < idx then vssddCondGo v G S e.prime (k + e.primeDelta) acc.1
                else (acc.1, G.nodes.length)
              if vssddConsistentAt pRes.1.nodes pRes.2 then
                let sRes :=
                  if _hs : e.sub < idx then vssddCondGo v G S e.sub (k + e.subDelta) pRes.1
                  else (pRes.1, G.nodes.length)
                let pDelta := match sRes.1.nodes[pRes.2]? with
                  | some (.const _) => 0
                  | _ => e.primeDelta
                let sDelta := match sRes.1.nodes[sRes.2]? with
                  | some (.const _) => 0
                  | _ => e.subDelta
                (sRes.1, acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])
              else (pRes.1, acc.2)
            -- Element-by-element fold invariant over `elems = pref ++ rem`
            let FoldInv (pref rem : List VSSDDElem) (acc : Prod CondState (List VSSDDElem)) : Prop :=
              CondStateInv v G S acc.1 /\
              (exists sufN, acc.1.nodes = st.nodes ++ sufN) /\
              (exists sufE, acc.1.nodeEw = st.nodeEw ++ sufE) /\
              (forall p, Membership.mem acc.1.cache p -> Membership.mem st.cache p \/ p.1.1 < idx) /\
              acc.2.length <= pref.length /\
              (forall e', Membership.mem acc.2 e' ->
                e'.prime < acc.1.nodes.length /\ e'.sub < acc.1.nodes.length /\
                CondOutEw v G acc.1 e'.prime (k + e'.primeDelta) /\
                CondOutEw v G acc.1 e'.sub (k + e'.subDelta) /\
                ((exists b, acc.1.nodes[e'.prime]? = some (.const b)) \/
                  (1 <= e'.primeDelta /\ e'.primeDelta <= vtreeNodeCount wl /\
                    VSSDDRespectsAt v acc.1.nodes e'.prime (k + e'.primeDelta))) /\
                ((exists b, acc.1.nodes[e'.sub]? = some (.const b)) \/
                  (vtreeNodeCount wl < e'.subDelta /\
                    e'.subDelta <= vtreeNodeCount wl + vtreeNodeCount wr /\
                    VSSDDRespectsAt v acc.1.nodes e'.sub (k + e'.subDelta))) /\
                (exists x : Fin n -> Bool,
                  evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) = true)) /\
              (forall a b : Fin acc.2.length, a.val < b.val ->
                forall x : Fin n -> Bool,
                  Not (evalVSSDDAt v acc.1.nodes x acc.2[a].prime (k + acc.2[a].primeDelta) = true /\
                       evalVSSDDAt v acc.1.nodes x acc.2[b].prime (k + acc.2[b].primeDelta) = true)) /\
              (forall e', Membership.mem acc.2 e' -> forall er, Membership.mem rem er ->
                forall x : Fin n -> Bool,
                  Not (evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) = true /\
                       evalVSSDDAt v G.nodes (applyTerm S x) er.prime (k + er.primeDelta) = true)) /\
              (forall x : Fin n -> Bool,
                acc.2.any (fun e' => evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) &&
                  evalVSSDDAt v acc.1.nodes x e'.sub (k + e'.subDelta)) =
                pref.any (fun e => evalVSSDDAt v G.nodes (applyTerm S x) e.prime (k + e.primeDelta) &&
                  evalVSSDDAt v G.nodes (applyTerm S x) e.sub (k + e.subDelta))) /\
              (forall x : Fin n -> Bool,
                (exists e', Membership.mem acc.2 e' /\
                  evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) = true) <->
                (exists e, Membership.mem pref e /\
                  evalVSSDDAt v G.nodes (applyTerm S x) e.prime (k + e.primeDelta) = true))
            have hfoldStep : forall (pref : List VSSDDElem) (e : VSSDDElem) (remTail : List VSSDDElem)
                (acc : Prod CondState (List VSSDDElem)),
                elems = pref ++ (e :: remTail) ->
                FoldInv pref (e :: remTail) acc ->
                FoldInv (pref ++ [e]) remTail (step acc e) := by
              intro pref e remTail acc heqElems hfi
              have heMem : Membership.mem elems e := by rw [heqElems]; simp
              cases helems e heMem with | intro hp h1 => cases h1 with | intro hs hps =>
              have hprimeResp : VSSDDRespectsAt v G.nodes e.prime (k + e.primeDelta) := by
                rcases hps.1 with hbc | hncP
                . cases hbc with | intro b hb => rw [VSSDDRespectsAt, hb]; trivial
                . exact hncP.2.2
              have hprimeReach : IsNonConstNode G.nodes e.prime ->
                  ReachableAt G e.prime (k + e.primeDelta) :=
                fun hncP => ReachableAt.prime hreachIdx hnd heMem hncP
              have hsubResp : VSSDDRespectsAt v G.nodes e.sub (k + e.subDelta) := by
                rcases hps.2 with hbc | hncS
                . cases hbc with | intro b hb => rw [VSSDDRespectsAt, hb]; trivial
                . exact hncS.2.2
              have hsubReach : IsNonConstNode G.nodes e.sub ->
                  ReachableAt G e.sub (k + e.subDelta) :=
                fun hncS => ReachableAt.sub hreachIdx hnd heMem hncS
              have hpResSpec := ih e.prime hp (k + e.primeDelta) acc.1 (by omega)
                hprimeResp hprimeReach hfi.1
              dsimp only at hpResSpec
              let pRes := vssddCondGo v G S e.prime (k + e.primeDelta) acc.1
              have hstepEq : step acc e =
                  if vssddConsistentAt pRes.1.nodes pRes.2 then
                    let sRes := vssddCondGo v G S e.sub (k + e.subDelta) pRes.1
                    let pDelta := match sRes.1.nodes[pRes.2]? with | some (.const _) => 0 | _ => e.primeDelta
                    let sDelta := match sRes.1.nodes[sRes.2]? with | some (.const _) => 0 | _ => e.subDelta
                    (sRes.1, acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])
                  else (pRes.1, acc.2) := by
                simp only [step, hp, hs, dite_true, pRes]
              rw [hstepEq]
              -- Helper to lift existing `acc.2` invariants across node/ew extension
              have liftAcc : forall (stNew : CondState),
                  (exists sufN, stNew.nodes = acc.1.nodes ++ sufN) ->
                  (exists sufE, stNew.nodeEw = acc.1.nodeEw ++ sufE) ->
                  (forall e', Membership.mem acc.2 e' ->
                    e'.prime < stNew.nodes.length /\ e'.sub < stNew.nodes.length /\
                    CondOutEw v G stNew e'.prime (k + e'.primeDelta) /\
                    CondOutEw v G stNew e'.sub (k + e'.subDelta) /\
                    ((exists b, stNew.nodes[e'.prime]? = some (.const b)) \/
                      (1 <= e'.primeDelta /\ e'.primeDelta <= vtreeNodeCount wl /\
                        VSSDDRespectsAt v stNew.nodes e'.prime (k + e'.primeDelta))) /\
                    ((exists b, stNew.nodes[e'.sub]? = some (.const b)) \/
                      (vtreeNodeCount wl < e'.subDelta /\
                        e'.subDelta <= vtreeNodeCount wl + vtreeNodeCount wr /\
                        VSSDDRespectsAt v stNew.nodes e'.sub (k + e'.subDelta))) /\
                    (exists x : Fin n -> Bool,
                      evalVSSDDAt v stNew.nodes x e'.prime (k + e'.primeDelta) = true)) /\
                  (forall e', Membership.mem acc.2 e' -> forall x : Fin n -> Bool,
                    evalVSSDDAt v stNew.nodes x e'.prime (k + e'.primeDelta) =
                      evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) /\
                    evalVSSDDAt v stNew.nodes x e'.sub (k + e'.subDelta) =
                      evalVSSDDAt v acc.1.nodes x e'.sub (k + e'.subDelta)) := by
                intro stNew hpn hpe
                cases hpn with | intro sufN hsufN =>
                have hevEq : forall e', Membership.mem acc.2 e' -> forall x : Fin n -> Bool,
                    evalVSSDDAt v stNew.nodes x e'.prime (k + e'.primeDelta) =
                      evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) /\
                    evalVSSDDAt v stNew.nodes x e'.sub (k + e'.subDelta) =
                      evalVSSDDAt v acc.1.nodes x e'.sub (k + e'.subDelta) := by
                  intro e' he' x
                  have h' := hfi.2.2.2.2.2.1 e' he'
                  rw [hsufN]
                  exact And.intro (evalVSSDDAt_append_prefix v acc.1.nodes sufN x e'.prime _ h'.1)
                    (evalVSSDDAt_append_prefix v acc.1.nodes sufN x e'.sub _ h'.2.1)
                refine And.intro (fun e' he' => ?_) hevEq
                have h' := hfi.2.2.2.2.2.1 e' he'
                refine And.intro (by rw [hsufN, List.length_append]; omega)
                  (And.intro (by rw [hsufN, List.length_append]; omega)
                    (And.intro (condOutEw_extend (Exists.intro sufN hsufN) hpe hfi.1.2.1 h'.2.2.1)
                      (And.intro (condOutEw_extend (Exists.intro sufN hsufN) hpe hfi.1.2.1 h'.2.2.2.1)
                        (And.intro ?_ (And.intro ?_ ?_)))))
                . rcases h'.2.2.2.2.1 with hbc | hnc'
                  . cases hbc with | intro b hb =>
                    exact Or.inl (Exists.intro b (by rw [hsufN, List.getElem?_append_left h'.1]; exact hb))
                  . exact Or.inr (And.intro hnc'.1 (And.intro hnc'.2.1
                      (by rw [hsufN]; exact hnc'.2.2.append_prefix h'.1)))
                . rcases h'.2.2.2.2.2.1 with hbc | hnc'
                  . cases hbc with | intro b hb =>
                    exact Or.inl (Exists.intro b (by rw [hsufN, List.getElem?_append_left h'.2.1]; exact hb))
                  . exact Or.inr (And.intro hnc'.1 (And.intro hnc'.2.1
                      (by rw [hsufN]; exact hnc'.2.2.append_prefix h'.2.1)))
                . cases h'.2.2.2.2.2.2 with | intro x hx =>
                  exact Exists.intro x (by rw [(hevEq e' he' x).1]; exact hx)
              have hdisjErem : forall er, Membership.mem remTail er -> forall x : Fin n -> Bool,
                  Not (evalVSSDDAt v G.nodes (applyTerm S x) e.prime (k + e.primeDelta) = true /\
                       evalVSSDDAt v G.nodes (applyTerm S x) er.prime (k + er.primeDelta) = true) := by
                intro er her x
                cases List.mem_iff_getElem.1 her with | intro j hj =>
                cases hj with | intro hjlt hjEq =>
                have haLt : pref.length < elems.length := by rw [heqElems]; simp
                have hbLt : pref.length + 1 + j < elems.length := by rw [heqElems]; simp; omega
                have haEq : elems[pref.length]'haLt = e := by
                  simp [heqElems]
                have hbEq : elems[pref.length + 1 + j]'hbLt = er := by
                  have h1 : (pref ++ (e :: remTail))[pref.length + 1 + j]'(by rw [<- heqElems]; exact hbLt) =
                      (e :: remTail)[j + 1]'(by simp; omega) := by
                    rw [List.getElem_append_right (by omega)]
                    congr 1; omega
                  have h2 : elems[pref.length + 1 + j]'hbLt =
                      (pref ++ (e :: remTail))[pref.length + 1 + j]'(by rw [<- heqElems]; exact hbLt) := by
                    congr 1
                  rw [h2, h1]
                  exact hjEq
                have hpt := hpart.2.1 (Fin.mk pref.length haLt) (Fin.mk (pref.length + 1 + j) hbLt)
                  (by dsimp only; omega) (applyTerm S x)
                simpa [haEq, hbEq] using hpt
              by_cases hcons : vssddConsistentAt pRes.1.nodes pRes.2 = true
              . simp only [hcons, ite_true]
                have hsResSpec := ih e.sub hs (k + e.subDelta) pRes.1 (by omega)
                  hsubResp hsubReach hpResSpec.1
                dsimp only at hsResSpec
                let sRes := vssddCondGo v G S e.sub (k + e.subDelta) pRes.1
                have hpnComb : exists sufN, sRes.1.nodes = acc.1.nodes ++ sufN := by
                  cases hpResSpec.2.1 with | intro s1 hs1 =>
                  cases hsResSpec.2.1 with | intro s2 hs2 =>
                  exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
                have hpeComb : exists sufE, sRes.1.nodeEw = acc.1.nodeEw ++ sufE := by
                  cases hpResSpec.2.2.1 with | intro s1 hs1 =>
                  cases hsResSpec.2.2.1 with | intro s2 hs2 =>
                  exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
                have hpnSt : exists sufN, sRes.1.nodes = st.nodes ++ sufN := by
                  cases hfi.2.1 with | intro s1 hs1 =>
                  cases hpnComb with | intro s2 hs2 =>
                  exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
                have hpeSt : exists sufE, sRes.1.nodeEw = st.nodeEw ++ sufE := by
                  cases hfi.2.2.1 with | intro s1 hs1 =>
                  cases hpeComb with | intro s2 hs2 =>
                  exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
                have hlifted := liftAcc sRes.1 hpnComb hpeComb
                let pDelta := match sRes.1.nodes[pRes.2]? with | some (.const _) => 0 | _ => e.primeDelta
                let sDelta := match sRes.1.nodes[sRes.2]? with | some (.const _) => 0 | _ => e.subDelta
                have hpLtS : pRes.2 < sRes.1.nodes.length := by
                  cases hsResSpec.2.1 with | intro s2 hs2 =>
                  have hpLt1 : pRes.2 < pRes.1.nodes.length := hpResSpec.2.2.2.2.1.1
                  rw [hs2, List.length_append]; omega
                have hsLtS : sRes.2 < sRes.1.nodes.length := hsResSpec.2.2.2.2.1.1
                have hpEvalS : forall x : Fin n -> Bool,
                    evalVSSDDAt v sRes.1.nodes x pRes.2 (k + pDelta) =
                      evalVSSDDAt v G.nodes (applyTerm S x) e.prime (k + e.primeDelta) := by
                  intro x
                  cases hsResSpec.2.1 with | intro s2 hs2 =>
                  have hpEv : evalVSSDDAt v sRes.1.nodes x pRes.2 (k + e.primeDelta) =
                      evalVSSDDAt v G.nodes (applyTerm S x) e.prime (k + e.primeDelta) := by
                    rw [hs2, evalVSSDDAt_append_prefix v pRes.1.nodes s2 x pRes.2 _ hpResSpec.2.2.2.2.1.1]
                    exact hpResSpec.2.2.2.2.2.2 x
                  dsimp only [pDelta]
                  cases hndP : sRes.1.nodes[pRes.2]? with
                  | none => exact hpEv
                  | some ndP =>
                    cases ndP with
                    | const b =>
                      rw [evalVSSDDAt_const _ _ _ hndP]
                      rw [evalVSSDDAt_const _ _ _ hndP] at hpEv
                      exact hpEv
                    | lit _ | decomp _ => exact hpEv
                have hsEvalS : forall x : Fin n -> Bool,
                    evalVSSDDAt v sRes.1.nodes x sRes.2 (k + sDelta) =
                      evalVSSDDAt v G.nodes (applyTerm S x) e.sub (k + e.subDelta) := by
                  intro x
                  have hsEv := hsResSpec.2.2.2.2.2.2 x
                  dsimp only [sDelta]
                  cases hndS : sRes.1.nodes[sRes.2]? with
                  | none => exact hsEv
                  | some ndS =>
                    cases ndS with
                    | const b =>
                      rw [evalVSSDDAt_const _ _ _ hndS]
                      rw [evalVSSDDAt_const _ _ _ hndS] at hsEv
                      exact hsEv
                    | lit _ | decomp _ => exact hsEv
                have hpSat : exists x : Fin n -> Bool,
                    evalVSSDDAt v sRes.1.nodes x pRes.2 (k + pDelta) = true := by
                  cases (vssddConsistentAt_iff_sat hresp.1 hpResSpec.2.2.2.2.2.1).1 hcons with
                  | intro x hx =>
                    exact Exists.intro x (by rw [hpEvalS x, <- hpResSpec.2.2.2.2.2.2 x]; exact hx)
                have hpOutEw : CondOutEw v G sRes.1 pRes.2 (k + pDelta) := by
                  have h1 := condOutEw_extend hsResSpec.2.1 hsResSpec.2.2.1 hpResSpec.1.2.1
                    hpResSpec.2.2.2.2.1
                  dsimp only [pDelta]
                  cases hndP : sRes.1.nodes[pRes.2]? with
                  | none => exact h1
                  | some ndP =>
                    cases ndP with
                    | const b => exact And.intro hpLtS (Or.inl (Exists.intro b hndP))
                    | lit _ | decomp _ => exact h1
                have hsOutEw : CondOutEw v G sRes.1 sRes.2 (k + sDelta) := by
                  have h1 := hsResSpec.2.2.2.2.1
                  dsimp only [sDelta]
                  cases hndS : sRes.1.nodes[sRes.2]? with
                  | none => exact h1
                  | some ndS =>
                    cases ndS with
                    | const b => exact And.intro hsLtS (Or.inl (Exists.intro b hndS))
                    | lit _ | decomp _ => exact h1
                have hpChildResp : (exists b, sRes.1.nodes[pRes.2]? = some (.const b)) \/
                    (1 <= pDelta /\ pDelta <= vtreeNodeCount wl /\
                      VSSDDRespectsAt v sRes.1.nodes pRes.2 (k + pDelta)) := by
                  cases hndP : sRes.1.nodes[pRes.2]? with
                  | none =>
                    exfalso
                    have := (List.getElem?_eq_none_iff.1 hndP); omega
                  | some ndP =>
                    cases ndP with
                    | const b => exact Or.inl (Exists.intro b rfl)
                    | lit _ | decomp _ =>
                      have hpDeltaEq : pDelta = e.primeDelta := by simp [pDelta, hndP]
                      rw [hpDeltaEq]
                      rcases hps.1 with hbc | hncP
                      . exfalso
                        cases hbc with | intro b hb =>
                        have hEqC : pRes.2 = e.prime := by
                          dsimp only [pRes]; rw [vssddCondGo, hb]
                        have hGprefS : exists suf0, sRes.1.nodes = G.nodes ++ suf0 := by
                          cases hsResSpec.1.1 with | intro sufN hsufN =>
                          exact Exists.intro ([.const false, .const true] ++ sufN)
                            (by rw [hsufN, List.append_assoc])
                        cases hGprefS with | intro suf0 hsuf0 =>
                        rw [hEqC, hsuf0, List.getElem?_append_left (by omega), hb] at hndP
                        cases hndP
                      . refine Or.inr (And.intro hncP.1 (And.intro hncP.2.1 ?_))
                        cases hsResSpec.2.1 with | intro s2 hs2 =>
                        rw [hs2]
                        exact hpResSpec.2.2.2.2.2.1.append_prefix hpResSpec.2.2.2.2.1.1
                have hsChildResp : (exists b, sRes.1.nodes[sRes.2]? = some (.const b)) \/
                    (vtreeNodeCount wl < sDelta /\
                      sDelta <= vtreeNodeCount wl + vtreeNodeCount wr /\
                      VSSDDRespectsAt v sRes.1.nodes sRes.2 (k + sDelta)) := by
                  cases hndS : sRes.1.nodes[sRes.2]? with
                  | none =>
                    exfalso
                    have := (List.getElem?_eq_none_iff.1 hndS); omega
                  | some ndS =>
                    cases ndS with
                    | const b => exact Or.inl (Exists.intro b rfl)
                    | lit _ | decomp _ =>
                      have hsDeltaEq : sDelta = e.subDelta := by simp [sDelta, hndS]
                      rw [hsDeltaEq]
                      rcases hps.2 with hbc | hncS
                      . exfalso
                        cases hbc with | intro b hb =>
                        have hEqC : sRes.2 = e.sub := by
                          dsimp only [sRes]; rw [vssddCondGo, hb]
                        have hGprefS : exists suf0, sRes.1.nodes = G.nodes ++ suf0 := by
                          cases hsResSpec.1.1 with | intro sufN hsufN =>
                          exact Exists.intro ([.const false, .const true] ++ sufN)
                            (by rw [hsufN, List.append_assoc])
                        cases hGprefS with | intro suf0 hsuf0 =>
                        rw [hEqC, hsuf0, List.getElem?_append_left (by omega), hb] at hndS
                        cases hndS
                      . exact Or.inr (And.intro hncS.1 (And.intro hncS.2.1 hsResSpec.2.2.2.2.2.1))
                refine And.intro hsResSpec.1 (And.intro hpnSt (And.intro hpeSt
                  (And.intro ?_ (And.intro (by simp; have := hfi.2.2.2.2.1; omega)
                    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
                . intro p hp'
                  rcases hsResSpec.2.2.2.1 p hp' with hInP | hLeS
                  . rcases hpResSpec.2.2.2.1 p hInP with hInA | hLeP
                    . exact hfi.2.2.2.1 p hInA
                    . exact Or.inr (Nat.lt_of_le_of_lt hLeP hp)
                  . exact Or.inr (Nat.lt_of_le_of_lt hLeS hs)
                . intro e' he'
                  simp only [List.mem_append, List.mem_singleton] at he'
                  rcases he' with hOld | rfl
                  . exact hlifted.1 e' hOld
                  . exact And.intro hpLtS (And.intro hsLtS (And.intro hpOutEw (And.intro hsOutEw
                      (And.intro hpChildResp (And.intro hsChildResp hpSat)))))
                . intro a b hab x hboth
                  have haLt := a.isLt; have hbLt := b.isLt
                  simp only [List.length_append, List.length_singleton] at haLt hbLt
                  by_cases hbl : b.val < acc.2.length
                  . have hal : a.val < acc.2.length := by omega
                    have haEq : (acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])[a] =
                        acc.2[a.val]'hal := List.getElem_append_left hal
                    have hbEq : (acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])[b] =
                        acc.2[b.val]'hbl := List.getElem_append_left hbl
                    rw [haEq, hbEq] at hboth
                    have h1 := (hlifted.2 (acc.2[a.val]'hal) (List.getElem_mem hal) x).1
                    have h2 := (hlifted.2 (acc.2[b.val]'hbl) (List.getElem_mem hbl) x).1
                    rw [h1, h2] at hboth
                    exact hfi.2.2.2.2.2.2.1 (Fin.mk a.val hal) (Fin.mk b.val hbl) hab x hboth
                  . have hbEqV : b.val = acc.2.length := by omega
                    have hal : a.val < acc.2.length := by omega
                    have haEq : (acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])[a] =
                        acc.2[a.val]'hal := List.getElem_append_left hal
                    have hbEq : (acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])[b] =
                        VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta := by
                      change (acc.2 ++ [VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta])[b.val]'b.isLt = _
                      rw [List.getElem_append_right (by omega)]; simp [hbEqV]
                    rw [haEq, hbEq] at hboth
                    have h1 := (hlifted.2 (acc.2[a.val]'hal) (List.getElem_mem hal) x).1
                    rw [h1, hpEvalS x] at hboth
                    exact hfi.2.2.2.2.2.2.2.1 (acc.2[a.val]'hal) (List.getElem_mem hal) e
                      List.mem_cons_self x hboth
                . intro e' he' er her x hboth
                  simp only [List.mem_append, List.mem_singleton] at he'
                  rcases he' with hOld | rfl
                  . rw [(hlifted.2 e' hOld x).1] at hboth
                    exact hfi.2.2.2.2.2.2.2.1 e' hOld er (List.mem_cons_of_mem e her) x hboth
                  . rw [hpEvalS x] at hboth
                    exact hdisjErem er her x hboth
                . intro x
                  simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
                  have hcong : acc.2.any (fun e' =>
                      evalVSSDDAt v sRes.1.nodes x e'.prime (k + e'.primeDelta) &&
                      evalVSSDDAt v sRes.1.nodes x e'.sub (k + e'.subDelta)) =
                      acc.2.any (fun e' =>
                      evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) &&
                      evalVSSDDAt v acc.1.nodes x e'.sub (k + e'.subDelta)) :=
                    q_any_congr (fun e' he' => by
                      have h := hlifted.2 e' he' x; rw [h.1, h.2])
                  rw [hcong, hfi.2.2.2.2.2.2.2.2.1 x, hpEvalS x, hsEvalS x]
                . intro x
                  constructor
                  . intro hex; cases hex with | intro e' he' =>
                    simp only [List.mem_append, List.mem_singleton] at he'
                    rcases he'.1 with hOld | rfl
                    . rw [(hlifted.2 e' hOld x).1] at he'
                      cases (hfi.2.2.2.2.2.2.2.2.2 x).1 (Exists.intro e' (And.intro hOld he'.2)) with
                      | intro e0 he0 =>
                        exact Exists.intro e0 (And.intro (List.mem_append_left _ he0.1) he0.2)
                    . rw [hpEvalS x] at he'
                      exact Exists.intro e (And.intro (by simp) he'.2)
                  . intro hex; cases hex with | intro e0 he0 =>
                    simp only [List.mem_append, List.mem_singleton] at he0
                    rcases he0.1 with hOld | rfl
                    . cases (hfi.2.2.2.2.2.2.2.2.2 x).2 (Exists.intro e0 (And.intro hOld he0.2)) with
                      | intro e' he' =>
                        refine Exists.intro e' (And.intro (List.mem_append_left _ he'.1) ?_)
                        rw [(hlifted.2 e' he'.1 x).1]; exact he'.2
                    . refine Exists.intro (VSSDDElem.mk pRes.2 pDelta sRes.2 sDelta)
                        (And.intro (List.mem_append_right _ List.mem_cons_self) ?_)
                      rw [hpEvalS x]; exact he0.2
              . -- Inconsistent conditioned prime: drop element cleanly
                have hconsF : vssddConsistentAt pRes.1.nodes pRes.2 = false :=
                  Bool.eq_false_iff.2 hcons
                simp only [hconsF, Bool.false_eq_true, ite_false]
                have hpFalse : forall x : Fin n -> Bool,
                    evalVSSDDAt v G.nodes (applyTerm S x) e.prime (k + e.primeDelta) = false := by
                  intro x
                  cases hval : evalVSSDDAt v G.nodes (applyTerm S x) e.prime (k + e.primeDelta)
                  . rfl
                  . exfalso
                    have hsat : exists y : Fin n -> Bool,
                        evalVSSDDAt v pRes.1.nodes y pRes.2 (k + e.primeDelta) = true :=
                      Exists.intro x (by rw [hpResSpec.2.2.2.2.2.2 x]; exact hval)
                    exact hcons ((vssddConsistentAt_iff_sat hresp.1 hpResSpec.2.2.2.2.2.1).2 hsat)
                have hpnSt : exists sufN, pRes.1.nodes = st.nodes ++ sufN := by
                  cases hfi.2.1 with | intro s1 hs1 =>
                  cases hpResSpec.2.1 with | intro s2 hs2 =>
                  exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
                have hpeSt : exists sufE, pRes.1.nodeEw = st.nodeEw ++ sufE := by
                  cases hfi.2.2.1 with | intro s1 hs1 =>
                  cases hpResSpec.2.2.1 with | intro s2 hs2 =>
                  exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
                have hlifted := liftAcc pRes.1 hpResSpec.2.1 hpResSpec.2.2.1
                refine And.intro hpResSpec.1 (And.intro hpnSt (And.intro hpeSt
                  (And.intro ?_ (And.intro (by simp; have := hfi.2.2.2.2.1; omega)
                    (And.intro hlifted.1 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
                . intro p hp'
                  rcases hpResSpec.2.2.2.1 p hp' with hInA | hLeP
                  . exact hfi.2.2.2.1 p hInA
                  . exact Or.inr (Nat.lt_of_le_of_lt hLeP hp)
                . intro a b hab x hboth
                  have h1 := (hlifted.2 acc.2[a] (List.getElem_mem a.isLt) x).1
                  have h2 := (hlifted.2 acc.2[b] (List.getElem_mem b.isLt) x).1
                  rw [h1, h2] at hboth
                  exact hfi.2.2.2.2.2.2.1 a b hab x hboth
                . intro e' he' er her x hboth
                  rw [(hlifted.2 e' he' x).1] at hboth
                  exact hfi.2.2.2.2.2.2.2.1 e' he' er (List.mem_cons_of_mem e her) x hboth
                . intro x
                  simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
                    hpFalse x, Bool.false_and]
                  have hcong : acc.2.any (fun e' =>
                      evalVSSDDAt v pRes.1.nodes x e'.prime (k + e'.primeDelta) &&
                      evalVSSDDAt v pRes.1.nodes x e'.sub (k + e'.subDelta)) =
                      acc.2.any (fun e' =>
                      evalVSSDDAt v acc.1.nodes x e'.prime (k + e'.primeDelta) &&
                      evalVSSDDAt v acc.1.nodes x e'.sub (k + e'.subDelta)) :=
                    q_any_congr (fun e' he' => by
                      have h := hlifted.2 e' he' x; rw [h.1, h.2])
                  rw [hcong, hfi.2.2.2.2.2.2.2.2.1 x]
                . intro x
                  constructor
                  . intro hex; cases hex with | intro e' he' =>
                    rw [(hlifted.2 e' he'.1 x).1] at he'
                    cases (hfi.2.2.2.2.2.2.2.2.2 x).1 (Exists.intro e' he') with | intro e0 he0 =>
                    exact Exists.intro e0 (And.intro (List.mem_append_left _ he0.1) he0.2)
                  . intro hex; cases hex with | intro e0 he0 =>
                    simp only [List.mem_append, List.mem_singleton] at he0
                    rcases he0.1 with hOld | rfl
                    . cases (hfi.2.2.2.2.2.2.2.2.2 x).2 (Exists.intro e0 (And.intro hOld he0.2)) with
                      | intro e' he' =>
                        refine Exists.intro e' (And.intro he'.1 ?_)
                        rw [(hlifted.2 e' he'.1 x).1]; exact he'.2
                    . rw [hpFalse x] at he0; cases he0.2
            -- Run fold induction over `rem`
            have hfoldAll : forall (rem pref : List VSSDDElem) (acc : Prod CondState (List VSSDDElem)),
                elems = pref ++ rem -> FoldInv pref rem acc ->
                FoldInv (pref ++ rem) [] (rem.foldl step acc) := by
              intro rem
              induction rem with
              | nil => intro pref acc _ hfi; simpa using hfi
              | cons e rest ihR =>
                intro pref acc heq hfi
                simp only [List.foldl_cons]
                have hnext := hfoldStep pref e rest acc heq hfi
                have hrec := ihR (pref ++ [e]) (step acc e)
                  (by rw [heq, List.append_assoc]; rfl) hnext
                simpa [List.append_assoc] using hrec
            have hinitFI : FoldInv [] elems (st, []) := by
              refine And.intro hinv (And.intro (Exists.intro [] (by simp))
                (And.intro (Exists.intro [] (by simp)) (And.intro (fun p hp => Or.inl hp)
                  (And.intro (by simp) (And.intro (fun _ h => by cases h)
                    (And.intro (fun a _ _ _ _ => by cases a.isLt)
                      (And.intro (fun _ h => by cases h)
                        (And.intro (fun _ => rfl) (fun _ => by simp)))))))))
            have hfinFI := hfoldAll elems [] (st, []) rfl hinitFI
            simp only [List.nil_append] at hfinFI
            let fin := elems.foldl step (st, [])
            -- Show `VSSDDRespectsAt` for the newly interned decomposition node
            have hgammaResp : VSSDDRespectsAt v (fin.1.nodes ++ [.decomp fin.2]) fin.1.nodes.length k := by
              rw [VSSDDRespectsAt]
              have hndAt : (fin.1.nodes ++ [.decomp fin.2])[fin.1.nodes.length]? = some (.decomp fin.2) := by
                rw [List.getElem?_append_right (Nat.le_refl _)]; simp
              rw [hndAt]
              refine Exists.intro wl (Exists.intro wr (And.intro hkw (And.intro ?_ ?_)))
              . intro e' he'
                have h' := hfinFI.2.2.2.2.2.1 e' he'
                refine Exists.intro h'.1 (Exists.intro h'.2.1 (And.intro ?_ ?_))
                . rcases h'.2.2.2.2.1 with hbc | hnc'
                  . cases hbc with | intro b hb =>
                    exact Or.inl (Exists.intro b (by rw [List.getElem?_append_left h'.1]; exact hb))
                  . exact Or.inr (And.intro hnc'.1 (And.intro hnc'.2.1
                      (hnc'.2.2.append_prefix h'.1)))
                . rcases h'.2.2.2.2.2.1 with hbc | hnc'
                  . cases hbc with | intro b hb =>
                    exact Or.inl (Exists.intro b (by rw [List.getElem?_append_left h'.2.1]; exact hb))
                  . exact Or.inr (And.intro hnc'.1 (And.intro hnc'.2.1
                      (hnc'.2.2.append_prefix h'.2.1)))
              . refine And.intro ?_ (And.intro ?_ ?_)
                . intro e' he'
                  have h' := hfinFI.2.2.2.2.2.1 e' he'
                  cases h'.2.2.2.2.2.2 with | intro x hx =>
                  exact Exists.intro x (by
                    rw [evalVSSDDAt_append_prefix v fin.1.nodes [.decomp fin.2] x e'.prime _ h'.1]; exact hx)
                . intro a b hab x hboth
                  have ha' := hfinFI.2.2.2.2.2.1 fin.2[a] (List.getElem_mem a.isLt)
                  have hb' := hfinFI.2.2.2.2.2.1 fin.2[b] (List.getElem_mem b.isLt)
                  rw [evalVSSDDAt_append_prefix v fin.1.nodes [.decomp fin.2] x _ _ ha'.1,
                    evalVSSDDAt_append_prefix v fin.1.nodes [.decomp fin.2] x _ _ hb'.1] at hboth
                  exact hfinFI.2.2.2.2.2.2.1 a b hab x hboth
                . intro x
                  cases hpart.2.2 (applyTerm S x) with | intro e0 he0 =>
                  cases (hfinFI.2.2.2.2.2.2.2.2.2 x).2 (Exists.intro e0 he0) with | intro e' he' =>
                  have h' := hfinFI.2.2.2.2.2.1 e' he'.1
                  exact Exists.intro e' (And.intro he'.1 (by
                    rw [evalVSSDDAt_append_prefix v fin.1.nodes [.decomp fin.2] x e'.prime _ h'.1]; exact he'.2))
            have hintern := condIntern_spec hresp.1 hfinFI.1 hkw
              (fun e' he' => And.intro (hfinFI.2.2.2.2.2.1 e' he').1 (hfinFI.2.2.2.2.2.1 e' he').2.1)
              (fun e' he' => And.intro (hfinFI.2.2.2.2.2.1 e' he').2.2.1
                (hfinFI.2.2.2.2.2.1 e' he').2.2.2.1)
              hgammaResp
            dsimp only at hintern
            let res := condIntern fin.1 (vtreeMinIsoId v k) fin.2
            have hevalOut : forall x : Fin n -> Bool,
                evalVSSDDAt v res.1.nodes x res.2 k =
                  evalVSSDDAt v G.nodes (applyTerm S x) idx k := by
              intro x
              rw [hintern.2.2.2.2.2.2.2.2.2.2.2.2 x, hfinFI.2.2.2.2.2.2.2.2.1 x]
              have hltAll : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx :=
                fun e he => by
                  cases helems e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
              exact (evalVSSDDAt_decomp hnd hltAll).symm
            have hnotMemFin : Not (Membership.mem (res.1.cache.map Prod.fst) (idx, k)) := by
              rw [hintern.2.2.1]
              intro hm
              cases List.mem_map.1 hm with | intro p hp =>
              rcases hfinFI.2.2.2.1 p hp.1 with hInSt | hLt
              . exact (vssdd_lookup_eq_none_iff.1 hlook)
                  (List.mem_map.2 (Exists.intro p (And.intro hInSt hp.2)))
              . rw [hp.2] at hLt; omega
            have hpnTotal : exists sufN, res.1.nodes = st.nodes ++ sufN := by
              cases hfinFI.2.1 with | intro s1 hs1 =>
              cases hintern.1 with | intro s2 hs2 =>
              exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
            have hpeTotal : exists sufE, res.1.nodeEw = st.nodeEw ++ sufE := by
              cases hfinFI.2.2.1 with | intro s1 hs1 =>
              cases hintern.2.1 with | intro s2 hs2 =>
              exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
            have hprefInit : exists sufN, res.1.nodes = (G.nodes ++ [.const false, .const true]) ++ sufN := by
              cases hfinFI.1.1 with | intro s1 hs1 =>
              cases hintern.1 with | intro s2 hs2 =>
              exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])
            -- Build final `CondStateInv` after inserting `((idx, k), res.2)` into `cache`
            let stFinal : CondState :=
              { nodes := res.1.nodes
                nodeEw := res.1.nodeEw
                cache := ((idx, k), res.2) :: res.1.cache
                uniqTable := res.1.uniqTable }
            have hinvFinal : CondStateInv v G S stFinal := by
              refine And.intro hprefInit (And.intro hintern.2.2.2.2.2.1
                (And.intro hintern.2.2.2.2.2.2.1 (And.intro hintern.2.2.2.2.2.2.2.1
                  (And.intro hintern.2.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
              . simp only [stFinal, List.map_cons]
                refine List.nodup_cons.2 (And.intro hnotMemFin ?_)
                rw [hintern.2.2.1]; exact hfinFI.1.2.2.2.2.2.1
              . intro i' k' o' hm
                simp only [stFinal, List.mem_cons] at hm
                rcases hm with hEq | hOld
                . have h1 : i' = idx := congrArg (fun p => p.1.1) hEq
                  have h2 : k' = k := congrArg (fun p => p.1.2) hEq
                  have h3 : o' = res.2 := congrArg Prod.snd hEq
                  subst h1; subst h2; subst h3
                  exact And.intro hidxLt (And.intro (Exists.intro elems hnd) (And.intro hreachIdx
                    (And.intro (Exists.intro (.node wl wr) (And.intro hkw hhas))
                      (And.intro hintern.2.2.2.2.2.2.2.2.2.1
                        (And.intro hintern.2.2.2.2.2.2.2.2.2.2.1 hevalOut)))))
                . rw [hintern.2.2.1] at hOld
                  have ho := hfinFI.1.2.2.2.2.2.2.1 i' k' o' hOld
                  refine And.intro ho.1 (And.intro ho.2.1 (And.intro ho.2.2.1 (And.intro ho.2.2.2.1
                    (And.intro (condOutEw_extend hintern.1 hintern.2.1 hfinFI.1.2.1 ho.2.2.2.2.1)
                      (And.intro ?_ ?_)))))
                  . cases hintern.1 with | intro s2 hs2 =>
                    rw [hs2]; exact ho.2.2.2.2.2.1.append_prefix ho.2.2.2.2.1.1
                  . intro x
                    cases hintern.1 with | intro s2 hs2 =>
                    rw [hs2, evalVSSDDAt_append_prefix v fin.1.nodes s2 x o' k' ho.2.2.2.2.1.1]
                    exact ho.2.2.2.2.2.2 x
              . simp only [stFinal, List.length_cons]
                have h1 : res.1.nodes.length <= fin.1.nodes.length + 1 := hintern.2.2.2.1
                have h2 : fin.1.nodes.length <= G.nodes.length + 2 + fin.1.cache.length :=
                  hfinFI.1.2.2.2.2.2.2.2.1
                have h3 : res.1.cache = fin.1.cache := hintern.2.2.1
                rw [h3]; omega
              . simp only [stFinal, List.map_cons, List.sum_cons]
                have h1 : condNodesDecompSize res.1.nodes <= condNodesDecompSize fin.1.nodes + fin.2.length :=
                  hintern.2.2.2.2.1
                have h2 : condNodesDecompSize fin.1.nodes <=
                    G.decompSize + (fin.1.cache.map (fun p => condDecompLen G.nodes p.1.1)).sum :=
                  hfinFI.1.2.2.2.2.2.2.2.2
                have h3 : fin.2.length <= condDecompLen G.nodes idx := by
                  simp only [condDecompLen, hnd]; exact hfinFI.2.2.2.2.1
                have h4 : res.1.cache = fin.1.cache := hintern.2.2.1
                rw [h4]; omega
            refine And.intro hinvFinal (And.intro hpnTotal (And.intro hpeTotal
              (And.intro ?_ (And.intro hintern.2.2.2.2.2.2.2.2.2.1
                (And.intro hintern.2.2.2.2.2.2.2.2.2.2.1 hevalOut)))))
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hOld
            . exact Or.inr (Nat.le_refl _)
            . rw [hintern.2.2.1] at hOld
              rcases hfinFI.2.2.2.1 p hOld with hInSt | hLt
              . exact Or.inl hInSt
              . exact Or.inr (Nat.le_of_lt hLt)
        . -- Zero-copy reuse: `vtreeHasTermVar (.node wl wr) S = false`
          have hhasF : vtreeHasTermVar (.node wl wr) S = false := by
            cases hv' : vtreeHasTermVar (.node wl wr) S
            . rfl
            . exact absurd hv' hhas
          simp only [hhasF, Bool.false_eq_true, ite_false]
          have hrespSt : VSSDDRespectsAt v st.nodes idx k := by
            cases hGpref with | intro suf0 hsuf0 =>
            rw [hsuf0]; exact hrAt.append_prefix hidxLt
          have hevalSt : forall x : Fin n -> Bool,
              evalVSSDDAt v st.nodes x idx k = evalVSSDDAt v G.nodes (applyTerm S x) idx k := by
            intro x
            cases hGpref with | intro suf0 hsuf0 =>
            rw [hsuf0, evalVSSDDAt_append_prefix v G.nodes suf0 x idx k hidxLt]
            exact hrAt.dependsOnlyOn hkw x (applyTerm S x) (fun var hvar => by
              have hnone := termLookup_none_of_vtreeHasTermVar_false hhasF hvar
              simp [applyTerm, hnone])
          refine And.intro hinv (And.intro (Exists.intro [] (by simp))
            (And.intro (Exists.intro [] (by simp)) (And.intro (fun p hp => Or.inl hp)
              (And.intro (And.intro (by omega) (Or.inr (Or.inl (And.intro hidxLt
                (Exists.intro k (Exists.intro (.node wl wr) (Exists.intro (.node wl wr)
                  (And.intro hreachIdx (And.intro hkw (And.intro hkw (vtreeIsIso_refl _)))))))))))
                (And.intro hrespSt hevalSt)))))

/-- Every vertex reachable in `vssddCond v G S` satisfies `CondOutEw`, implying
`IdenticalVtreeRule v (vssddCond v G S)`. -/
private theorem vssddCond_identicalVtreeRule {n : Nat} {v : Vtree n} {G : VSSDD}
    (S : List (Prod (Fin n) Bool)) (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    IdenticalVtreeRule v (vssddCond v G S) := by
  have hgo := vssddCondGo_spec S hresp hIV G.root G.offset (CondState.init G)
    hresp.2.1.1 hresp.2.2 (fun _ => ReachableAt.root) (condStateInit_inv S hresp)
  dsimp only at hgo
  let res := vssddCondGo v G S G.root G.offset (CondState.init G)
  let R := vssddCond v G S
  have hreachEw : forall idx k, ReachableAt R idx k -> IsNonConstNode R.nodes idx ->
      CondOutEw v G res.1 idx k := by
    intro idx k hr
    induction hr with
    | root =>
      intro hnc
      have hoff : R.offset = G.offset := by
        dsimp only [R, vssddCond]
        cases hnd : res.1.nodes[res.2]? with
        | none => rfl
        | some nd =>
          cases nd with
          | const b => exact absurd hnd (hnc b)
          | lit _ | decomp _ => rfl
      rw [hoff]
      exact hgo.2.2.2.2.1
    | @prime pIdx pk elems e hrp hndP he hncC ih =>
      have hncP : IsNonConstNode R.nodes pIdx := by intro b hb; rw [hndP] at hb; cases hb
      have hpEw := ih hncP
      intro _
      have hpResp : VSSDDRespectsAt v res.1.nodes pIdx pk := by
        have hRresp : IsVSSDDRespecting v R := by
          refine And.intro hresp.1 (And.intro (And.intro hgo.2.2.2.2.1.1 hgo.1.2.2.1) ?_)
          dsimp only [R, vssddCond]
          cases hnd : res.1.nodes[res.2]? with
          | none => exact hgo.2.2.2.2.2.1
          | some nd =>
            cases nd with
            | const _ => rw [VSSDDRespectsAt, hnd]; trivial
            | lit _ | decomp _ => exact hgo.2.2.2.2.2.1
        exact hrp.respectsAt hRresp
      have hndP' : res.1.nodes[pIdx]? = some (.decomp elems) := hndP
      rw [VSSDDRespectsAt, hndP'] at hpResp
      cases hpResp with | intro wl hwl => cases hwl with | intro wr hwr =>
      cases hwr.2.1 e he with | intro hpLt h1 => cases h1 with | intro _ hps =>
      have hdBd : e.primeDelta < vtreeNodeCount (.node wl wr) := by
        rcases hps.1 with hbc | hnc'
        . cases hbc with | intro b hb => exact absurd hb (hncC b)
        . simp only [vtreeNodeCount]; omega
      rcases hpEw.2 with hbc | hOld | hNew
      . cases hbc with | intro b hb => exact absurd hb (hncP b)
      . cases hOld.2 with | intro k0 hk0 => cases hk0 with | intro u0 hu0 =>
        cases hu0 with | intro u hu =>
        have huEq : u = .node wl wr := by
          have := hu.2.2.1; rw [hwr.1] at this; exact Option.some.inj this.symm
        subst huEq
        have hGpref : exists suf0, res.1.nodes = G.nodes ++ suf0 := by
          cases hgo.1.1 with | intro sufN hsufN =>
          exact Exists.intro ([.const false, .const true] ++ sufN) (by rw [hsufN, List.append_assoc])
        have hndPG : G.nodes[pIdx]? = some (.decomp elems) := by
          cases hGpref with | intro suf0 hsuf0 =>
          have h := hndP; change res.1.nodes[pIdx]? = _ at h
          rw [hsuf0, List.getElem?_append_left hOld.1] at h; exact h
        have hcLtG : e.prime < G.nodes.length := by
          have := hresp.2.1.2 pIdx elems hndPG e he; omega
        have hncCG : IsNonConstNode G.nodes e.prime := by
          intro b hb; apply hncC b
          cases hGpref with | intro suf0 hsuf0 =>
          change res.1.nodes[e.prime]? = _; rw [hsuf0, List.getElem?_append_left hcLtG]; exact hb
        have hreachC : ReachableAt G e.prime (k0 + e.primeDelta) :=
          ReachableAt.prime hu.1 hndPG he hncCG
        have hshift := preorder_shift_invariance hu.2.1 hwr.1 hu.2.2.2
          (by rw [vtreeIsIso_nodeCount hu.2.2.2]; exact hdBd)
        cases hshift.1 with | intro uc0 huc0 => cases huc0 with | intro uc huc =>
        exact And.intro (by cases hGpref with | intro suf0 hsuf0 => rw [hsuf0, List.length_append]; omega)
          (Or.inr (Or.inl (And.intro hcLtG
          (Exists.intro (k0 + e.primeDelta) (Exists.intro uc0 (Exists.intro uc
            (And.intro hreachC (And.intro huc.1 (And.intro huc.2.1 huc.2.2)))))))))
      . cases hNew.2 with | intro u hu =>
        have hjSpec := hgo.1.2.2.2.1 pIdx elems hNew.1 hndP
        cases hjSpec with | intro k1 hk1 => cases hk1 with | intro u1 hu1 =>
        have hminEq : vtreeMinIsoId v k1 = vtreeMinIsoId v pk := by
          have h1 := hu1.2.1; rw [hu.2] at h1; exact Option.some.inj h1.symm
        have hiso1 : vtreeIsIso u1 u = true := (vtreeMinIsoId_eq_iff hu1.1 hu.1).1 hminEq
        have huEq : u = .node wl wr := by
          have := hu.1; rw [hwr.1] at this; exact Option.some.inj this.symm
        subst huEq
        have hshift := preorder_shift_invariance hu1.1 hwr.1 hiso1
          (by rw [vtreeIsIso_nodeCount hiso1]; exact hdBd)
        cases hshift.1 with | intro uc1 huc1 => cases huc1 with | intro uc huc =>
        have hcEw1 := (hu1.2.2.2 e he).1
        rcases hcEw1.2 with hbc | hOldC | hNewC
        . cases hbc with | intro b hb => exact absurd hb (hncC b)
        . cases hOldC.2 with | intro k0 hk0 => cases hk0 with | intro u0 hu0 =>
          cases hu0 with | intro u1c hu1c =>
          have h1cEq : u1c = uc1 := by
            have := hu1c.2.2.1; rw [huc.1] at this; exact Option.some.inj this.symm
          subst h1cEq
          exact And.intro hcEw1.1 (Or.inr (Or.inl (And.intro hOldC.1
            (Exists.intro k0 (Exists.intro u0 (Exists.intro uc
              (And.intro hu1c.1 (And.intro hu1c.2.1 (And.intro huc.2.1
                (vtreeIsIso_trans hu1c.2.2.2 huc.2.2))))))))))
        . cases hNewC.2 with | intro u1c hu1c =>
          have h1cEq : u1c = uc1 := by
            have := hu1c.1; rw [huc.1] at this; exact Option.some.inj this.symm
          subst h1cEq
          have hminC : vtreeMinIsoId v (k1 + e.primeDelta) = vtreeMinIsoId v (pk + e.primeDelta) :=
            (vtreeMinIsoId_eq_iff huc.1 huc.2.1).2 huc.2.2
          exact And.intro hcEw1.1 (Or.inr (Or.inr (And.intro hNewC.1
            (Exists.intro uc (And.intro huc.2.1 (by rw [<- hminC]; exact hu1c.2))))))
    | @sub pIdx pk elems e hrp hndP he hncC ih =>
      have hncP : IsNonConstNode R.nodes pIdx := by intro b hb; rw [hndP] at hb; cases hb
      have hpEw := ih hncP
      intro _
      have hpResp : VSSDDRespectsAt v res.1.nodes pIdx pk := by
        have hRresp : IsVSSDDRespecting v R := by
          refine And.intro hresp.1 (And.intro (And.intro hgo.2.2.2.2.1.1 hgo.1.2.2.1) ?_)
          dsimp only [R, vssddCond]
          cases hnd : res.1.nodes[res.2]? with
          | none => exact hgo.2.2.2.2.2.1
          | some nd =>
            cases nd with
            | const _ => rw [VSSDDRespectsAt, hnd]; trivial
            | lit _ | decomp _ => exact hgo.2.2.2.2.2.1
        exact hrp.respectsAt hRresp
      have hndP' : res.1.nodes[pIdx]? = some (.decomp elems) := hndP
      rw [VSSDDRespectsAt, hndP'] at hpResp
      cases hpResp with | intro wl hwl => cases hwl with | intro wr hwr =>
      cases hwr.2.1 e he with | intro _ h1 => cases h1 with | intro hsLt hps =>
      have hdBd : e.subDelta < vtreeNodeCount (.node wl wr) := by
        rcases hps.2 with hbc | hnc'
        . cases hbc with | intro b hb => exact absurd hb (hncC b)
        . simp only [vtreeNodeCount]; omega
      rcases hpEw.2 with hbc | hOld | hNew
      . cases hbc with | intro b hb => exact absurd hb (hncP b)
      . cases hOld.2 with | intro k0 hk0 => cases hk0 with | intro u0 hu0 =>
        cases hu0 with | intro u hu =>
        have huEq : u = .node wl wr := by
          have := hu.2.2.1; rw [hwr.1] at this; exact Option.some.inj this.symm
        subst huEq
        have hGpref : exists suf0, res.1.nodes = G.nodes ++ suf0 := by
          cases hgo.1.1 with | intro sufN hsufN =>
          exact Exists.intro ([.const false, .const true] ++ sufN) (by rw [hsufN, List.append_assoc])
        have hndPG : G.nodes[pIdx]? = some (.decomp elems) := by
          cases hGpref with | intro suf0 hsuf0 =>
          have h := hndP; change res.1.nodes[pIdx]? = _ at h
          rw [hsuf0, List.getElem?_append_left hOld.1] at h; exact h
        have hcLtG : e.sub < G.nodes.length := by
          have := hresp.2.1.2 pIdx elems hndPG e he; omega
        have hncCG : IsNonConstNode G.nodes e.sub := by
          intro b hb; apply hncC b
          cases hGpref with | intro suf0 hsuf0 =>
          change res.1.nodes[e.sub]? = _; rw [hsuf0, List.getElem?_append_left hcLtG]; exact hb
        have hreachC : ReachableAt G e.sub (k0 + e.subDelta) :=
          ReachableAt.sub hu.1 hndPG he hncCG
        have hshift := preorder_shift_invariance hu.2.1 hwr.1 hu.2.2.2
          (by rw [vtreeIsIso_nodeCount hu.2.2.2]; exact hdBd)
        cases hshift.1 with | intro uc0 huc0 => cases huc0 with | intro uc huc =>
        exact And.intro (by cases hGpref with | intro suf0 hsuf0 => rw [hsuf0, List.length_append]; omega)
          (Or.inr (Or.inl (And.intro hcLtG
          (Exists.intro (k0 + e.subDelta) (Exists.intro uc0 (Exists.intro uc
            (And.intro hreachC (And.intro huc.1 (And.intro huc.2.1 huc.2.2)))))))))
      . cases hNew.2 with | intro u hu =>
        have hjSpec := hgo.1.2.2.2.1 pIdx elems hNew.1 hndP
        cases hjSpec with | intro k1 hk1 => cases hk1 with | intro u1 hu1 =>
        have hminEq : vtreeMinIsoId v k1 = vtreeMinIsoId v pk := by
          have h1 := hu1.2.1; rw [hu.2] at h1; exact Option.some.inj h1.symm
        have hiso1 : vtreeIsIso u1 u = true := (vtreeMinIsoId_eq_iff hu1.1 hu.1).1 hminEq
        have huEq : u = .node wl wr := by
          have := hu.1; rw [hwr.1] at this; exact Option.some.inj this.symm
        subst huEq
        have hshift := preorder_shift_invariance hu1.1 hwr.1 hiso1
          (by rw [vtreeIsIso_nodeCount hiso1]; exact hdBd)
        cases hshift.1 with | intro uc1 huc1 => cases huc1 with | intro uc huc =>
        have hcEw1 := (hu1.2.2.2 e he).2
        rcases hcEw1.2 with hbc | hOldC | hNewC
        . cases hbc with | intro b hb => exact absurd hb (hncC b)
        . cases hOldC.2 with | intro k0 hk0 => cases hk0 with | intro u0 hu0 =>
          cases hu0 with | intro u1c hu1c =>
          have h1cEq : u1c = uc1 := by
            have := hu1c.2.2.1; rw [huc.1] at this; exact Option.some.inj this.symm
          subst h1cEq
          exact And.intro hcEw1.1 (Or.inr (Or.inl (And.intro hOldC.1
            (Exists.intro k0 (Exists.intro u0 (Exists.intro uc
              (And.intro hu1c.1 (And.intro hu1c.2.1 (And.intro huc.2.1
                (vtreeIsIso_trans hu1c.2.2.2 huc.2.2))))))))))
        . cases hNewC.2 with | intro u1c hu1c =>
          have h1cEq : u1c = uc1 := by
            have := hu1c.1; rw [huc.1] at this; exact Option.some.inj this.symm
          subst h1cEq
          have hminC : vtreeMinIsoId v (k1 + e.subDelta) = vtreeMinIsoId v (pk + e.subDelta) :=
            (vtreeMinIsoId_eq_iff huc.1 huc.2.1).2 huc.2.2
          exact And.intro hcEw1.1 (Or.inr (Or.inr (And.intro hNewC.1
            (Exists.intro uc (And.intro huc.2.1 (by rw [<- hminC]; exact hu1c.2))))))
  intro idx k1 k2 hr1 hr2 hnc
  have hew1 := hreachEw idx k1 hr1 hnc
  have hew2 := hreachEw idx k2 hr2 hnc
  rcases hew1.2 with hbc | hOld1 | hNew1
  . cases hbc with | intro b hb => exact absurd hb (hnc b)
  . rcases hew2.2 with hbc | hOld2 | hNew2
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . cases hOld1.2 with | intro k01 hk01 => cases hk01 with | intro u01 hu01 =>
      cases hu01 with | intro u1 hu1 =>
      cases hOld2.2 with | intro k02 hk02 => cases hk02 with | intro u02 hu02 =>
      cases hu02 with | intro u2 hu2 =>
      have hGpref : exists suf0, res.1.nodes = G.nodes ++ suf0 := by
        cases hgo.1.1 with | intro sufN hsufN =>
        exact Exists.intro ([.const false, .const true] ++ sufN) (by rw [hsufN, List.append_assoc])
      have hncG : IsNonConstNode G.nodes idx := by
        intro b hb; apply hnc b
        cases hGpref with | intro suf0 hsuf0 =>
        change res.1.nodes[idx]? = _; rw [hsuf0, List.getElem?_append_left hOld1.1]; exact hb
      have hIVg := hIV idx k01 k02 hu1.1 hu2.1 hncG
      cases hIVg with | intro u01' h1' => cases h1' with | intro u02' h2' =>
      rw [hu1.2.1] at h2'; rw [hu2.2.1] at h2'
      simp only [Option.some.injEq] at h2'
      have hA : u01 = u01' := h2'.1; have hB : u02 = u02' := h2'.2.1
      subst hA; subst hB
      exact Exists.intro u1 (Exists.intro u2 (And.intro hu1.2.2.1 (And.intro hu2.2.2.1
        (vtreeIsIso_trans (vtreeIsIso_symm hu1.2.2.2) (vtreeIsIso_trans h2'.2.2 hu2.2.2.2)))))
    . omega
  . rcases hew2.2 with hbc | hOld2 | hNew2
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . omega
    . cases hNew1.2 with | intro u1 hu1 => cases hNew2.2 with | intro u2 hu2 =>
      have hminEq : vtreeMinIsoId v k1 = vtreeMinIsoId v k2 := by
        have h1 := hu1.2; rw [hu2.2] at h1; exact Option.some.inj h1.symm
      exact Exists.intro u1 (Exists.intro u2 (And.intro hu1.1 (And.intro hu2.1
        ((vtreeMinIsoId_eq_iff hu1.1 hu2.1).1 hminEq))))

/-- **Soundness, Identical Vtree Rule, and Unpacking Size Bound for Repaired Conditioning
(Algorithm 3):** under `IsVSSDDRespecting v G` and `IdenticalVtreeRule v G`, `vssddCond v G S`
preserves vtree respect and `IdenticalVtreeRule v`, computes `evalVSSDD v G (applyTerm S x)`, and
satisfies `decompSize <= (S.length + 1) * G.decompSize` and
`nodeCount <= (S.length + 1) * G.nodeCount + 2`. -/
theorem vssddCond_spec {n : Nat} {v : Vtree n} {G : VSSDD} (S : List (Prod (Fin n) Bool))
    (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    let R := vssddCond v G S
    IsVSSDDRespecting v R /\
    IdenticalVtreeRule v R /\
    (forall x : Fin n -> Bool, evalVSSDD v R x = evalVSSDD v G (applyTerm S x)) /\
    R.decompSize <= (S.length + 1) * G.decompSize /\
    R.nodeCount <= (S.length + 1) * G.nodeCount + 2 := by
  have hgo := vssddCondGo_spec S hresp hIV G.root G.offset (CondState.init G)
    hresp.2.1.1 hresp.2.2 (fun _ => ReachableAt.root) (condStateInit_inv S hresp)
  dsimp only at hgo
  let res := vssddCondGo v G S G.root G.offset (CondState.init G)
  let R := vssddCond v G S
  have hRresp : IsVSSDDRespecting v R := by
    refine And.intro hresp.1 (And.intro (And.intro hgo.2.2.2.2.1.1 hgo.1.2.2.1) ?_)
    dsimp only [R, vssddCond]
    cases hnd : res.1.nodes[res.2]? with
    | none => exact hgo.2.2.2.2.2.1
    | some nd =>
      cases nd with
      | const _ => rw [VSSDDRespectsAt, hnd]; trivial
      | lit _ | decomp _ => exact hgo.2.2.2.2.2.1
  have hReval : forall x : Fin n -> Bool, evalVSSDD v R x = evalVSSDD v G (applyTerm S x) := by
    intro x
    dsimp only [R, evalVSSDD, vssddCond]
    cases hnd : res.1.nodes[res.2]? with
    | none => exact hgo.2.2.2.2.2.2 x
    | some nd =>
      cases nd with
      | const b =>
        rw [evalVSSDDAt_const _ _ _ hnd]
        have hx := hgo.2.2.2.2.2.2 x
        rw [evalVSSDDAt_const _ _ _ hnd] at hx
        exact hx
      | lit _ | decomp _ => exact hgo.2.2.2.2.2.2 x
  -- Cache unpacking bound via `valid_subtrees_eq_or_disjoint_of_nodeCount_eq`
  let L : List (Prod Nat Nat) := res.1.cache.map Prod.fst
  let T : List (Prod Nat Nat) := (List.range G.nodes.length).flatMap (fun i =>
    (List.range S.length).map (fun pos => (i, pos)))
  let rel (a : Prod Nat Nat) (b : Prod Nat Nat) : Prop :=
    b.1 = a.1 /\ exists (hpos : b.2 < S.length) (w : Vtree n),
      vtreeNodeAtId v a.2 = some w /\ Membership.mem w.vars (S[b.2]'hpos).1
  have hLnd : L.Nodup := hgo.1.2.2.2.2.2.1
  have hex : forall a, Membership.mem L a -> exists b, Membership.mem T b /\ rel a b /\
      condDecompLen G.nodes a.1 <= condDecompLen G.nodes b.1 := by
    intro a ha
    cases List.mem_map.1 ha with | intro p hp =>
    have hcs := hgo.1.2.2.2.2.2.2.1 p.1.1 p.1.2 p.2 hp.1
    rw [hp.2] at hcs
    cases hcs.2.2.2.1 with | intro w hw =>
    cases exists_mem_of_vtreeHasTermVar_true hw.2 with | intro pr hpr =>
    cases List.mem_iff_getElem.1 hpr.1 with | intro pos hpos =>
    cases hpos with | intro hposLt hposEq =>
    refine Exists.intro (a.1, pos) (And.intro ?_ (And.intro (And.intro rfl
      (Exists.intro hposLt (Exists.intro w (And.intro hw.1 (by rw [hposEq]; exact hpr.2)))))
      (Nat.le_refl _)))
    dsimp only [T]
    rw [List.mem_flatMap]
    refine Exists.intro a.1 (And.intro (List.mem_range.2 hcs.1) ?_)
    rw [List.mem_map]
    exact Exists.intro pos (And.intro (List.mem_range.2 hposLt) rfl)
  have hinj : forall a1 a2 b, Membership.mem L a1 -> Membership.mem L a2 ->
      rel a1 b -> rel a2 b -> a1 = a2 := by
    intro a1 a2 b ha1 ha2 hr1 hr2
    have h1Eq : a1.1 = a2.1 := hr1.1.symm.trans hr2.1
    cases List.mem_map.1 ha1 with | intro p1 hp1 =>
    cases List.mem_map.1 ha2 with | intro p2 hp2 =>
    have hc1 := hgo.1.2.2.2.2.2.2.1 p1.1.1 p1.1.2 p1.2 hp1.1
    have hc2 := hgo.1.2.2.2.2.2.2.1 p2.1.1 p2.1.2 p2.2 hp2.1
    rw [hp1.2] at hc1; rw [hp2.2] at hc2
    cases hr1.2 with | intro hpos1 h1 => cases h1 with | intro w1 hw1 =>
    cases hr2.2 with | intro hpos2 h2 => cases h2 with | intro w2 hw2 =>
    have hnc1 : IsNonConstNode G.nodes a1.1 := by
      cases hc1.2.1 with | intro els hels => intro bt hbt; rw [hels] at hbt; cases hbt
    have hreach2 : ReachableAt G a1.1 a2.2 := by rw [h1Eq]; exact hc2.2.2.1
    have hIVa := hIV a1.1 a1.2 a2.2 hc1.2.2.1 hreach2 hnc1
    cases hIVa with | intro w1' h1' => cases h1' with | intro w2' h2' =>
    rw [hw1.1] at h2'; rw [hw2.1] at h2'
    simp only [Option.some.injEq] at h2'
    have hw1Eq : w1 = w1' := h2'.1; have hw2Eq : w2 = w2' := h2'.2.1
    subst hw1Eq; subst hw2Eq
    have hcntEq : vtreeNodeCount w1 = vtreeNodeCount w2 := vtreeIsIso_nodeCount h2'.2.2
    have hwEq : w1 = w2 := by
      rcases valid_subtrees_eq_or_disjoint_of_nodeCount_eq hresp.1
        (vtreeNodeAtId_subtree hw1.1) (vtreeNodeAtId_subtree hw2.1) hcntEq with heq | hdisj
      . exact heq
      . exact absurd hw2.2 (Finset.disjoint_left.1 hdisj hw1.2)
    subst hwEq
    have hkEq : a1.2 = a2.2 := vtreeNodeAtId_injective hresp.1 hw1.1 hw2.1
    exact Prod.ext h1Eq hkEq
  -- Bound 1: decomposition size
  have hDecompSum : (res.1.cache.map (fun p => condDecompLen G.nodes p.1.1)).sum <=
      S.length * G.decompSize := by
    have hmapEq : (res.1.cache.map (fun p => condDecompLen G.nodes p.1.1)) =
        L.map (fun a => condDecompLen G.nodes a.1) := by simp [L]
    rw [hmapEq]
    have hbd := cond_list_sum_le_of_rel L T (fun a => condDecompLen G.nodes a.1)
      (fun b => condDecompLen G.nodes b.1) rel hLnd hex hinj
    have hTsum : (T.map (fun b => condDecompLen G.nodes b.1)).sum = S.length * G.decompSize := by
      dsimp only [T]
      rw [cond_list_sum_flatMap]
      have hinner : (List.range G.nodes.length).map (fun i =>
            (((List.range S.length).map (fun pos => (i, pos))).map
              (fun b => condDecompLen G.nodes b.1)).sum) =
          (List.range G.nodes.length).map (fun i => condDecompLen G.nodes i * S.length) := by
        apply List.map_congr_left
        intro i _
        rw [List.map_map]
        have hcomp : (List.range S.length).map (Function.comp (fun b : Prod Nat Nat => condDecompLen G.nodes b.1)
            (fun pos => (i, pos))) = (List.range S.length).map (fun _ => condDecompLen G.nodes i) := rfl
        rw [hcomp, cond_list_sum_const, List.length_range, Nat.mul_comm]
      rw [hinner]
      have hM := cond_list_sum_mul_right S.length ((List.range G.nodes.length).map (condDecompLen G.nodes))
      rw [List.map_map] at hM
      change ((List.range G.nodes.length).map (Function.comp (fun x => x * S.length)
        (condDecompLen G.nodes))).sum = _
      rw [hM, sum_condDecompLen_range, Nat.mul_comm]
      rfl
    omega
  -- Bound 2: node count
  have hNodeSum : res.1.cache.length <= S.length * G.nodeCount := by
    have hlenEq : res.1.cache.length = (L.map (fun _ => 1)).sum := by
      rw [cond_list_sum_const, Nat.mul_one]; simp [L]
    rw [hlenEq]
    have hbd := cond_list_sum_le_of_rel L T (fun _ => 1) (fun _ => 1) rel hLnd
      (fun a ha => by
        cases hex a ha with | intro b hb =>
        exact Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (Nat.le_refl 1))))
      hinj
    have hTsum : (T.map (fun _ => 1)).sum = S.length * G.nodeCount := by
      dsimp only [T]
      rw [cond_list_sum_flatMap]
      have hinner : (List.range G.nodes.length).map (fun i =>
            (((List.range S.length).map (fun pos => (i, pos))).map (fun _ => 1)).sum) =
          (List.range G.nodes.length).map (fun _ => S.length) := by
        apply List.map_congr_left
        intro i _
        rw [cond_list_sum_const, List.length_map, List.length_range, Nat.mul_one]
      rw [hinner, cond_list_sum_const, List.length_range, Nat.mul_comm]
      rfl
    omega
  have hRdecomp : R.decompSize <= (S.length + 1) * G.decompSize := by
    have h1 : R.decompSize = condNodesDecompSize res.1.nodes := rfl
    have h2 : condNodesDecompSize res.1.nodes <=
        G.decompSize + (res.1.cache.map (fun p => condDecompLen G.nodes p.1.1)).sum :=
      hgo.1.2.2.2.2.2.2.2.2
    rw [Nat.add_mul, Nat.one_mul, h1]; omega
  have hRnode : R.nodeCount <= (S.length + 1) * G.nodeCount + 2 := by
    have h1 : R.nodeCount = res.1.nodes.length := rfl
    have h2 : res.1.nodes.length <= G.nodes.length + 2 + res.1.cache.length :=
      hgo.1.2.2.2.2.2.2.2.1
    have h3 : G.nodeCount = G.nodes.length := rfl
    rw [Nat.add_mul, Nat.one_mul, h1, h3]
    rw [h3] at hNodeSum
    omega
  exact And.intro hRresp (And.intro (vssddCond_identicalVtreeRule S hresp hIV)
    (And.intro hReval (And.intro hRdecomp hRnode)))

end Conditioning

/-! ## Section 3: Proposition 15 (Table 1 Queries & Transformations) -/

section Proposition15

/-- Validity query `VA`: decides whether `evalVSSDD v G x = true` for all assignments `x`,
implemented in linear time via `!vssddConsistent (vssddNot G)`. -/
def vssddValid (G : VSSDD) : Bool :=
  !vssddConsistent (vssddNot G)

/-- Soundness and completeness of validity query `VA`. -/
theorem vssddValid_iff_valid {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) :
    vssddValid G = true <-> forall x : Fin n -> Bool, evalVSSDD v G x = true := by
  have hnot := vssddNot_spec hresp
  unfold vssddValid
  constructor
  . intro hv x
    cases hx : evalVSSDD v G x
    . exfalso
      have hsat : vssddConsistent (vssddNot G) = true :=
        (vssddConsistent_iff_sat hnot.1).2 (Exists.intro x (by rw [hnot.2.2 x, hx]; rfl))
      rw [hsat] at hv; cases hv
    . rfl
  . intro hall
    cases hc : vssddConsistent (vssddNot G)
    . rfl
    . exfalso
      cases (vssddConsistent_iff_sat hnot.1).1 hc with | intro x hx =>
      rw [hnot.2.2 x, hall x] at hx; cases hx

/-- Equivalence between `vssddValid` and full-vtree model count comparison `CT == 2 ^ n`. -/
theorem vssddValid_eq_modelCount {n : Nat} {v : Vtree n} {G : VSSDD}
    (hfull : v.IsFull) (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    vssddValid G = (vssddModelCount v G == 2 ^ n) := by
  have hmc := (vssddModelCount_spec hfull hresp hIV).1
  apply Bool.eq_iff_iff.2
  rw [vssddValid_iff_valid hresp, beq_iff_eq, hmc]
  have hcardAll : (Finset.univ : Finset (Fin n -> Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  constructor
  . intro hall
    have hEq : Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true) = Finset.univ := by
      ext x; simp [hall x]
    rw [hEq, hcardAll]
  . intro hcard x
    have hEq : Finset.univ.filter (fun y : Fin n -> Bool => evalVSSDD v G y = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard, hcardAll])
    have hmem : Membership.mem (Finset.univ.filter (fun y : Fin n -> Bool => evalVSSDD v G y = true)) x := by
      rw [hEq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.1 hmem).2

/-- Sentential entailment query `SE` (Proposition 15, Appendix A): checks `G1 |= G2` by
comparing the model count of `vssddApplyTrimmed v Bool.and G1 G2` against `vssddModelCount v G1`. -/
def vssddEntails {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) : Bool :=
  vssddModelCount v (vssddApplyTrimmed v Bool.and G1 G2) == vssddModelCount v G1

/-- Soundness and completeness of sentential entailment query `SE`. -/
theorem vssddEntails_iff_entails {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hfull : v.IsFull) (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (hIV1 : IdenticalVtreeRule v G1) (hIV2 : IdenticalVtreeRule v G2) :
    vssddEntails v G1 G2 = true <->
      forall x : Fin n -> Bool, evalVSSDD v G1 x = true -> evalVSSDD v G2 x = true := by
  have happ := proposition14_trimmed_apply Bool.and h1 h2 hIV1 hIV2
  dsimp only at happ
  have hmc1 := (vssddModelCount_spec hfull h1 hIV1).1
  have hmc12 := (vssddModelCount_spec hfull happ.1 happ.2.1).1
  unfold vssddEntails
  rw [beq_iff_eq, hmc1, hmc12]
  let A1 := Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G1 x = true)
  let A12 := Finset.univ.filter (fun x : Fin n -> Bool =>
    evalVSSDD v (vssddApplyTrimmed v Bool.and G1 G2) x = true)
  have hsub : A12 <= A1 := by
    intro x hx
    have h' := (Finset.mem_filter.1 hx).2
    rw [happ.2.2.2.2 x, Bool.and_eq_true] at h'
    exact Finset.mem_filter.2 (And.intro (Finset.mem_univ x) h'.1)
  change A12.card = A1.card <-> _
  constructor
  . intro hcard x hx1
    have hEq : A12 = A1 := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : Membership.mem A12 x := by
      rw [hEq]; exact Finset.mem_filter.2 (And.intro (Finset.mem_univ x) hx1)
    have h' := (Finset.mem_filter.1 hmem).2
    rw [happ.2.2.2.2 x, Bool.and_eq_true] at h'
    exact h'.2
  . intro hent
    have hEq : A12 = A1 := by
      ext x
      simp only [A12, A1, Finset.mem_filter, Finset.mem_univ, true_and, happ.2.2.2.2 x,
        Bool.and_eq_true]
      exact Iff.intro (fun h => h.1) (fun h => And.intro h (hent x h))
    rw [hEq]

/-- Equivalence check query `EQ`: decides whether `G1` and `G2` represent the exact same Boolean
function via mutual sentential entailment. -/
def vssddEquiv {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) : Bool :=
  vssddEntails v G1 G2 && vssddEntails v G2 G1

/-- Soundness and completeness of equivalence check query `EQ`. -/
theorem vssddEquiv_iff_equiv {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hfull : v.IsFull) (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (hIV1 : IdenticalVtreeRule v G1) (hIV2 : IdenticalVtreeRule v G2) :
    vssddEquiv v G1 G2 = true <->
      forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x := by
  unfold vssddEquiv
  rw [Bool.and_eq_true, vssddEntails_iff_entails hfull h1 h2 hIV1 hIV2,
    vssddEntails_iff_entails hfull h2 h1 hIV2 hIV1]
  constructor
  . intro h x
    cases h1x : evalVSSDD v G1 x <;> cases h2x : evalVSSDD v G2 x
    . rfl
    . have := h.2 x h2x; rw [h1x] at this; cases this
    . have := h.1 x h1x; rw [h2x] at this; cases this
    . rfl
  . intro h
    exact And.intro (fun x hx => by rw [<- h x]; exact hx) (fun x hx => by rw [h x]; exact hx)

/-- Decidable check that literal list `S` contains no conflicting polarities for any variable. -/
def termIsConsistent {n : Nat} (S : List (Prod (Fin n) Bool)) : Bool :=
  S.all (fun p => termLookup S p.1 == some p.2)

/-- Disjunctive evaluation of a clause `C : List (Prod (Fin n) Bool)` on assignment `x`. -/
def evalClause {n : Nat} (C : List (Prod (Fin n) Bool)) (x : Fin n -> Bool) : Bool :=
  C.any (fun p => if p.2 then x p.1 else !x p.1)

/-- Conjunctive evaluation of a term `S : List (Prod (Fin n) Bool)` on assignment `x`. -/
def evalTerm {n : Nat} (S : List (Prod (Fin n) Bool)) (x : Fin n -> Bool) : Bool :=
  S.all (fun p => if p.2 then x p.1 else !x p.1)

/-- Negates every literal in a clause `C` to form the term `not C`. -/
def negTerm {n : Nat} (C : List (Prod (Fin n) Bool)) : List (Prod (Fin n) Bool) :=
  C.map (fun p => (p.1, !p.2))

/-- Helper: `termIsConsistent S = true` implies `evalTerm S (applyTerm S x) = true`. -/
private theorem evalTerm_applyTerm_of_consistent {n : Nat} {S : List (Prod (Fin n) Bool)}
    (hc : termIsConsistent S = true) (x : Fin n -> Bool) :
    evalTerm S (applyTerm S x) = true := by
  unfold evalTerm
  rw [List.all_eq_true]
  intro p hp
  have hlook : termLookup S p.1 = some p.2 :=
    beq_iff_eq.1 ((List.all_eq_true.1 hc) p hp)
  simp only [applyTerm, hlook, Option.getD_some]
  cases p.2 <;> rfl

/-- Helper: if `evalTerm S x = true`, then `applyTerm S x = x`. -/
private theorem applyTerm_eq_self_of_evalTerm {n : Nat} {S : List (Prod (Fin n) Bool)}
    {x : Fin n -> Bool} (h : evalTerm S x = true) : applyTerm S x = x := by
  funext var
  unfold applyTerm
  cases hl : termLookup S var with
  | none => rfl
  | some b =>
    have hmem := termLookup_some_mem hl
    have hp := (List.all_eq_true.1 h) (var, b) hmem
    dsimp only at hp
    cases b <;> cases hxv : x var <;> simp [hxv] at hp <;> rfl

/-- Helper: if `termIsConsistent S = false`, then `evalTerm S x = false` for all `x`. -/
private theorem evalTerm_false_of_inconsistent {n : Nat} {S : List (Prod (Fin n) Bool)}
    (hc : termIsConsistent S = false) (x : Fin n -> Bool) : evalTerm S x = false := by
  cases hev : evalTerm S x
  . rfl
  . exfalso
    have hself := applyTerm_eq_self_of_evalTerm hev
    have hconsT : termIsConsistent S = true := by
      unfold termIsConsistent
      rw [List.all_eq_true]
      intro p hp
      have hpx := (List.all_eq_true.1 hev) p hp
      have hxEq : x p.1 = p.2 := by cases h2 : p.2 <;> cases h1 : x p.1 <;> simp [h1, h2] at hpx <;> rfl
      cases hl : termLookup S p.1 with
      | none =>
        exfalso
        have haux : forall (L : List (Prod (Fin n) Bool)),
            Membership.mem L p -> termLookup L p.1 = none -> False := by
          intro L
          induction L with
          | nil => intro hm; cases hm
          | cons q rest ih =>
            intro hm hln
            simp only [termLookup] at hln
            by_cases hqv : q.1 == p.1
            . simp [hqv] at hln
            . have hqvF : (q.1 == p.1) = false := Bool.eq_false_iff.2 hqv
              simp only [hqvF, Bool.false_eq_true, ite_false] at hln
              rcases List.mem_cons.1 hm with rfl | hrest
              . exact hqv (beq_iff_eq.2 rfl)
              . exact ih hrest hln
        exact haux S hp hl
      | some b =>
        have hbEq : b = x p.1 := by
          have h := congrFun hself p.1
          simp only [applyTerm, hl, Option.getD_some] at h
          exact h
        rw [beq_iff_eq, hbEq, hxEq]
    rw [hconsT] at hc; cases hc

/-- Helper: `evalClause C x = !evalTerm (negTerm C) x`. -/
private theorem evalClause_eq_not_evalTerm_negTerm {n : Nat} (C : List (Prod (Fin n) Bool))
    (x : Fin n -> Bool) : evalClause C x = !evalTerm (negTerm C) x := by
  induction C with
  | nil => rfl
  | cons p rest ih =>
    change ((if p.2 then x p.1 else !x p.1) || evalClause rest x) =
      !((if !p.2 then x p.1 else !x p.1) && evalTerm (negTerm rest) x)
    rw [Bool.not_and, ih]
    cases p.2 <;> cases x p.1 <;> rfl

/-- Clausal entailment query `CE`: decides whether `G |= C` in `O(|C| * |G|)` time via
repaired conditioning and consistency checking. -/
def vssddClausalEntailment {n : Nat} (v : Vtree n) (G : VSSDD) (C : List (Prod (Fin n) Bool)) : Bool :=
  !termIsConsistent (negTerm C) || !vssddConsistent (vssddCond v G (negTerm C))

/-- Soundness and completeness of clausal entailment query `CE`. -/
theorem vssddClausalEntailment_iff {n : Nat} {v : Vtree n} {G : VSSDD}
    (C : List (Prod (Fin n) Bool)) (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    vssddClausalEntailment v G C = true <->
      forall x : Fin n -> Bool, evalVSSDD v G x = true -> evalClause C x = true := by
  have hcd := vssddCond_spec (negTerm C) hresp hIV
  dsimp only at hcd
  unfold vssddClausalEntailment
  cases hc : termIsConsistent (negTerm C)
  . simp only [Bool.not_false, Bool.true_or, true_iff]
    intro x _
    rw [evalClause_eq_not_evalTerm_negTerm, evalTerm_false_of_inconsistent hc x]; rfl
  . simp only [Bool.not_true, Bool.false_or]
    constructor
    . intro hnc x hxG
      rw [evalClause_eq_not_evalTerm_negTerm]
      cases hnt : evalTerm (negTerm C) x
      . rfl
      . exfalso
        have hsat : vssddConsistent (vssddCond v G (negTerm C)) = true :=
          (vssddConsistent_iff_sat hcd.1).2 (Exists.intro x (by
            rw [hcd.2.2.1 x, applyTerm_eq_self_of_evalTerm hnt]; exact hxG))
        rw [hsat] at hnc; cases hnc
    . intro hent
      cases hsat : vssddConsistent (vssddCond v G (negTerm C))
      . rfl
      . exfalso
        cases (vssddConsistent_iff_sat hcd.1).1 hsat with | intro x hx =>
        rw [hcd.2.2.1 x] at hx
        have hcl := hent (applyTerm (negTerm C) x) hx
        rw [evalClause_eq_not_evalTerm_negTerm, evalTerm_applyTerm_of_consistent hc x] at hcl
        cases hcl

/-- Implicant check query `IM`: decides whether term `S` entails `G` (`S |= G`) in
`O(|S| * |G|)` time via repaired conditioning and validity checking. -/
def vssddImplicantCheck {n : Nat} (v : Vtree n) (G : VSSDD) (S : List (Prod (Fin n) Bool)) : Bool :=
  !termIsConsistent S || vssddValid (vssddCond v G S)

/-- Soundness and completeness of implicant check query `IM`. -/
theorem vssddImplicantCheck_iff {n : Nat} {v : Vtree n} {G : VSSDD}
    (S : List (Prod (Fin n) Bool)) (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    vssddImplicantCheck v G S = true <->
      forall x : Fin n -> Bool, evalTerm S x = true -> evalVSSDD v G x = true := by
  have hcd := vssddCond_spec S hresp hIV
  dsimp only at hcd
  unfold vssddImplicantCheck
  cases hc : termIsConsistent S
  . simp only [Bool.not_false, Bool.true_or, true_iff]
    intro x hx
    rw [evalTerm_false_of_inconsistent hc x] at hx; cases hx
  . simp only [Bool.not_true, Bool.false_or]
    rw [vssddValid_iff_valid hcd.1]
    constructor
    . intro hall x hxS
      have hx := hall x
      rw [hcd.2.2.1 x, applyTerm_eq_self_of_evalTerm hxS] at hx
      exact hx
    . intro himp x
      rw [hcd.2.2.1 x]
      exact himp (applyTerm S x) (evalTerm_applyTerm_of_consistent hc x)

/-- Branch-and-bound model enumeration recursion for `ME`: prunes unsatisfiable branches via
`vssddConsistent` before recursing with single-literal `vssddCond`. -/
def vssddEnumModelsGo {n : Nat} (v : Vtree n) :
    (k : Nat) -> k <= n -> VSSDD -> (Fin n -> Bool) -> List (Fin n -> Bool)
  | 0, _, G, assign =>
      if vssddConsistent G then [assign] else []
  | k + 1, hk, G, assign =>
      if !vssddConsistent G then []
      else
        let var : Fin n := Fin.mk (n - (k + 1)) (by omega)
        let G0 := vssddCond v G [(var, false)]
        let G1 := vssddCond v G [(var, true)]
        vssddEnumModelsGo v k (by omega) G0 (Function.update assign var false) ++
        vssddEnumModelsGo v k (by omega) G1 (Function.update assign var true)

/-- Model enumeration query `ME`: enumerates all satisfying assignments of `G` without duplicates
using consistency-pruned branch-and-bound. -/
def vssddEnumModels {n : Nat} (v : Vtree n) (G : VSSDD) : List (Fin n -> Bool) :=
  vssddEnumModelsGo v n (Nat.le_refl n) G (fun _ => false)

/-- Helper: single-literal `applyTerm [(var, b)] x` equals `Function.update x var b`. -/
private theorem applyTerm_singleton {n : Nat} (var : Fin n) (b : Bool) (x : Fin n -> Bool) :
    applyTerm [(var, b)] x = Function.update x var b := by
  funext i
  unfold applyTerm termLookup
  by_cases hvi : var == i
  . have hEq : var = i := beq_iff_eq.1 hvi
    subst hEq; simp
  . have hne : Ne i var := fun h => hvi (beq_iff_eq.2 h.symm)
    have hviF : (var == i) = false := Bool.eq_false_iff.2 hvi
    simp only [hviF, Bool.false_eq_true, ite_false, termLookup, Option.getD_none]
    exact (Function.update_of_ne hne b x).symm

/-- Inductive specification of `vssddEnumModelsGo`. -/
private theorem vssddEnumModelsGo_spec {n : Nat} {v : Vtree n}
    (k : Nat) (hk : k <= n) (G : VSSDD) (assign : Fin n -> Bool)
    (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G)
    (hdep : DependsOnlyOn (evalVSSDD v G) (Finset.univ.filter (fun i : Fin n => n - k <= i.val))) :
    let res := vssddEnumModelsGo v k hk G assign
    res.Nodup /\
    forall x : Fin n -> Bool,
      Membership.mem res x <->
        (forall i : Fin n, i.val < n - k -> x i = assign i) /\ evalVSSDD v G x = true := by
  induction k generalizing G assign with
  | zero =>
    unfold vssddEnumModelsGo
    have hconst : forall x y : Fin n -> Bool, evalVSSDD v G x = evalVSSDD v G y := by
      intro x y
      exact hdep x y (fun i hi => by
        have hle : n - 0 <= i.val := (Finset.mem_filter.1 hi).2
        omega)
    cases hc : vssddConsistent G
    . simp only [Bool.false_eq_true, ite_false]
      refine And.intro List.nodup_nil (fun x => Iff.intro (fun h => by cases h) (fun h => ?_))
      have hsat : vssddConsistent G = true :=
        (vssddConsistent_iff_sat hresp).2 (Exists.intro x h.2)
      rw [hsat] at hc; cases hc
    . simp only [ite_true]
      cases (vssddConsistent_iff_sat hresp).1 hc with | intro x0 hx0 =>
      have hall : forall y : Fin n -> Bool, evalVSSDD v G y = true := fun y =>
        (hconst y x0).trans hx0
      refine And.intro (List.nodup_singleton _) (fun x => ?_)
      simp only [List.mem_singleton]
      constructor
      . intro hEq; subst hEq; exact And.intro (fun _ _ => rfl) (hall _)
      . intro hx; funext i; exact hx.1 i (by have := i.isLt; omega)
  | succ k ih =>
    unfold vssddEnumModelsGo
    cases hc : vssddConsistent G
    . simp only [Bool.not_false, ite_true]
      refine And.intro List.nodup_nil (fun x => Iff.intro (fun h => by cases h) (fun h => ?_))
      have hsat : vssddConsistent G = true :=
        (vssddConsistent_iff_sat hresp).2 (Exists.intro x h.2)
      rw [hsat] at hc; cases hc
    . simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      let var : Fin n := Fin.mk (n - (k + 1)) (by omega)
      let G0 := vssddCond v G [(var, false)]
      let G1 := vssddCond v G [(var, true)]
      have hcd0 := vssddCond_spec [(var, false)] hresp hIV
      have hcd1 := vssddCond_spec [(var, true)] hresp hIV
      dsimp only at hcd0 hcd1
      have hdepB : forall (b : Bool) (Gb : VSSDD),
          (forall x, evalVSSDD v Gb x = evalVSSDD v G (Function.update x var b)) ->
          DependsOnlyOn (evalVSSDD v Gb) (Finset.univ.filter (fun i : Fin n => n - k <= i.val)) := by
        intro b Gb hev x y hxy
        rw [hev x, hev y]
        apply hdep
        intro i hi
        have hge : n - (k + 1) <= i.val := (Finset.mem_filter.1 hi).2
        by_cases hiv : i = var
        . subst hiv; simp
        . have hge' : n - k <= i.val := by
            have hne : Ne i.val var.val := fun h => hiv (Fin.ext h)
            dsimp only [var] at hne; omega
          rw [Function.update_of_ne hiv, Function.update_of_ne hiv]
          exact hxy i (Finset.mem_filter.2 (And.intro (Finset.mem_univ i) hge'))
      have hev0 : forall x, evalVSSDD v G0 x = evalVSSDD v G (Function.update x var false) :=
        fun x => by rw [hcd0.2.2.1 x, applyTerm_singleton]
      have hev1 : forall x, evalVSSDD v G1 x = evalVSSDD v G (Function.update x var true) :=
        fun x => by rw [hcd1.2.2.1 x, applyTerm_singleton]
      have hih0 := ih (by omega) G0 (Function.update assign var false) hcd0.1 hcd0.2.1 (hdepB false G0 hev0)
      have hih1 := ih (by omega) G1 (Function.update assign var true) hcd1.1 hcd1.2.1 (hdepB true G1 hev1)
      dsimp only at hih0 hih1
      refine And.intro ?_ ?_
      . rw [List.nodup_append]
        refine And.intro hih0.1 (And.intro hih1.1 ?_)
        intro x hx0 y hy1 hxy
        subst hxy
        have h0v : x var = false := by
          have := ((hih0.2 x).1 hx0).1 var (by dsimp only [var]; omega)
          simpa using this
        have h1v : x var = true := by
          have := ((hih1.2 x).1 hy1).1 var (by dsimp only [var]; omega)
          simpa using this
        rw [h0v] at h1v; cases h1v
      . intro x
        rw [List.mem_append, hih0.2 x, hih1.2 x, hev0 x, hev1 x]
        constructor
        . rintro (h0 | h1)
          . have hxv : x var = false := by
              have := h0.1 var (by dsimp only [var]; omega); simpa using this
            have hupd : Function.update x var false = x := by
              funext i; by_cases hiv : i = var
              . subst hiv; simp [hxv]
              . exact Function.update_of_ne hiv false x
            refine And.intro (fun i hi => ?_) (by rw [<- hupd]; exact h0.2)
            have hiv : Ne i var := by intro h; subst h; dsimp only [var] at hi; omega
            have := h0.1 i (by omega)
            rw [Function.update_of_ne hiv] at this; exact this
          . have hxv : x var = true := by
              have := h1.1 var (by dsimp only [var]; omega); simpa using this
            have hupd : Function.update x var true = x := by
              funext i; by_cases hiv : i = var
              . subst hiv; simp [hxv]
              . exact Function.update_of_ne hiv true x
            refine And.intro (fun i hi => ?_) (by rw [<- hupd]; exact h1.2)
            have hiv : Ne i var := by intro h; subst h; dsimp only [var] at hi; omega
            have := h1.1 i (by omega)
            rw [Function.update_of_ne hiv] at this; exact this
        . intro hx
          cases hxv : x var
          . left
            have hupd : Function.update x var false = x := by
              funext i; by_cases hiv : i = var
              . subst hiv; simp [hxv]
              . exact Function.update_of_ne hiv false x
            refine And.intro (fun i hi => ?_) (by rw [hupd]; exact hx.2)
            by_cases hiv : i = var
            . subst hiv; simp [hxv]
            . rw [Function.update_of_ne hiv]
              have hlt : i.val < n - (k + 1) := by
                have hne : Ne i.val var.val := fun h => hiv (Fin.ext h)
                dsimp only [var] at hne; omega
              exact hx.1 i hlt
          . right
            have hupd : Function.update x var true = x := by
              funext i; by_cases hiv : i = var
              . subst hiv; simp [hxv]
              . exact Function.update_of_ne hiv true x
            refine And.intro (fun i hi => ?_) (by rw [hupd]; exact hx.2)
            by_cases hiv : i = var
            . subst hiv; simp [hxv]
            . rw [Function.update_of_ne hiv]
              have hlt : i.val < n - (k + 1) := by
                have hne : Ne i.val var.val := fun h => hiv (Fin.ext h)
                dsimp only [var] at hne; omega
              exact hx.1 i hlt

/-- **Soundness, Completeness, No-Duplicate, and Exact Cardinality of Model Enumeration (`ME`):**
`vssddEnumModels v G` enumerates the exact collection of satisfying assignments without duplicates,
with length equal to the `#SAT` count (and to `vssddModelCount v G` when `v.IsFull`). -/
theorem vssddEnumModels_spec {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    let ms := vssddEnumModels v G
    ms.Nodup /\
    (forall x : Fin n -> Bool, Membership.mem ms x <-> evalVSSDD v G x = true) /\
    ms.length = (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true)).card := by
  have hdep : DependsOnlyOn (evalVSSDD v G) (Finset.univ.filter (fun i : Fin n => n - n <= i.val)) := by
    intro x y hxy
    have hEq : x = y := by
      funext i
      exact hxy i (Finset.mem_filter.2 (And.intro (Finset.mem_univ i) (by omega)))
    rw [hEq]
  have hgo := vssddEnumModelsGo_spec n (Nat.le_refl n) G (fun _ => false) hresp hIV hdep
  dsimp only at hgo
  have hmem : forall x : Fin n -> Bool,
      Membership.mem (vssddEnumModels v G) x <-> evalVSSDD v G x = true := by
    intro x
    unfold vssddEnumModels
    rw [hgo.2 x]
    constructor
    . intro h; exact h.2
    . intro h; exact And.intro (fun i hi => by omega) h
  have hlen : (vssddEnumModels v G).length =
      (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true)).card := by
    have hnd : (vssddEnumModels v G).Nodup := hgo.1
    have hfin : (vssddEnumModels v G).toFinset =
        Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true) := by
      ext x; simp [List.mem_toFinset, hmem x]
    rw [<- List.toFinset_card_of_nodup hnd, hfin]
  exact And.intro hgo.1 (And.intro hmem hlen)

/-- Singleton forgetting transformation `SFO` (Proposition 15): existentially quantifies out
variable `var` via `vssddApplyTrimmed v Bool.or (vssddCond v G [(var, false)]) (vssddCond v G [(var, true)])`. -/
def vssddForgetVar {n : Nat} (v : Vtree n) (G : VSSDD) (var : Fin n) : VSSDD :=
  vssddApplyTrimmed v Bool.or (vssddCond v G [(var, false)]) (vssddCond v G [(var, true)])

/-- **Soundness, Identical Vtree Rule, and Polynomial Size Bound for Singleton Forgetting (`SFO`):**
computes `exists b, evalVSSDD v G (Function.update x var b)` with quadratic size in `G.decompSize`. -/
theorem vssddForgetVar_spec {n : Nat} {v : Vtree n} {G : VSSDD} (var : Fin n)
    (hresp : IsVSSDDRespecting v G) (hIV : IdenticalVtreeRule v G) :
    let R := vssddForgetVar v G var
    IsVSSDDRespecting v R /\
    IdenticalVtreeRule v R /\
    (forall x : Fin n -> Bool,
      evalVSSDD v R x =
        (evalVSSDD v G (Function.update x var false) || evalVSSDD v G (Function.update x var true))) /\
    R.decompSize <= 360 * (2 * G.decompSize + 1) * (2 * G.decompSize + 1) /\
    R.nodeCount <= 220 * (2 * G.decompSize + 1) * (2 * G.decompSize + 1) := by
  have hcd0 := vssddCond_spec [(var, false)] hresp hIV
  have hcd1 := vssddCond_spec [(var, true)] hresp hIV
  dsimp only at hcd0 hcd1
  have happ := proposition14_trimmed_apply Bool.or hcd0.1 hcd1.1 hcd0.2.1 hcd1.2.1
  dsimp only at happ
  have hd0 : (vssddCond v G [(var, false)]).decompSize <= 2 * G.decompSize := by
    simpa using hcd0.2.2.2.1
  have hd1 : (vssddCond v G [(var, true)]).decompSize <= 2 * G.decompSize := by
    simpa using hcd1.2.2.2.1
  have hmul : ((vssddCond v G [(var, false)]).decompSize + 1) *
      ((vssddCond v G [(var, true)]).decompSize + 1) <=
      (2 * G.decompSize + 1) * (2 * G.decompSize + 1) :=
    Nat.mul_le_mul (Nat.add_le_add_right hd0 1) (Nat.add_le_add_right hd1 1)
  have hdecB : (vssddForgetVar v G var).decompSize <=
      360 * (2 * G.decompSize + 1) * (2 * G.decompSize + 1) := by
    have h1 := happ.2.2.1
    rw [Nat.mul_assoc] at h1
    rw [Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 360 hmul)
  have hnodB : (vssddForgetVar v G var).nodeCount <=
      220 * (2 * G.decompSize + 1) * (2 * G.decompSize + 1) := by
    have h1 := happ.2.2.2.1
    rw [Nat.mul_assoc] at h1
    rw [Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 220 hmul)
  have hev : forall x : Fin n -> Bool,
      evalVSSDD v (vssddForgetVar v G var) x =
        (evalVSSDD v G (Function.update x var false) || evalVSSDD v G (Function.update x var true)) := by
    intro x
    unfold vssddForgetVar
    rw [happ.2.2.2.2 x, hcd0.2.2.1 x, hcd1.2.2.1 x, applyTerm_singleton, applyTerm_singleton]
  exact And.intro happ.1 (And.intro happ.2.1 (And.intro hev (And.intro hdecB hnodB)))

/-- **Proposition 15 (Table 1 Queries & Transformations for VS-SDDs):**
certifies all polytime queries (`CO`, `VA`, `CE`, `IM`, `EQ`, `CT`, `SE`, `ME`) and all polytime
transformations (`not C`, `CD`, `SFO`, `and BC`, `or BC`) for any vtree-respecting VS-SDDs
obeying the identical vtree rule over a full valid vtree `v`. -/
theorem proposition15_vssdd_queries_and_transformations {n : Nat} {v : Vtree n}
    (hfull : v.IsFull) {G1 G2 : VSSDD}
    (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (hIV1 : IdenticalVtreeRule v G1) (hIV2 : IdenticalVtreeRule v G2)
    (C : List (Prod (Fin n) Bool)) (S : List (Prod (Fin n) Bool)) (var : Fin n) :
    -- (CO) Consistency
    (vssddConsistent G1 = true <-> exists x : Fin n -> Bool, evalVSSDD v G1 x = true) /\
    -- (VA) Validity
    (vssddValid G1 = true <-> forall x : Fin n -> Bool, evalVSSDD v G1 x = true) /\
    -- (CE) Clausal entailment
    (vssddClausalEntailment v G1 C = true <->
      forall x : Fin n -> Bool, evalVSSDD v G1 x = true -> evalClause C x = true) /\
    -- (IM) Implicant check
    (vssddImplicantCheck v G1 S = true <->
      forall x : Fin n -> Bool, evalTerm S x = true -> evalVSSDD v G1 x = true) /\
    -- (EQ) Equivalence check
    (vssddEquiv v G1 G2 = true <->
      forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x) /\
    -- (CT) Offset-free model counting with linear cache bound
    (vssddModelCount v G1 =
      (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G1 x = true)).card /\
      (vssddModelCountWithCache v G1).1.length <= G1.nodeCount) /\
    -- (SE) Sentential entailment
    (vssddEntails v G1 G2 = true <->
      forall x : Fin n -> Bool, evalVSSDD v G1 x = true -> evalVSSDD v G2 x = true) /\
    -- (ME) Model enumeration (no duplicates, exact membership, exact cardinality)
    ((vssddEnumModels v G1).Nodup /\
      (forall x : Fin n -> Bool, Membership.mem (vssddEnumModels v G1) x <-> evalVSSDD v G1 x = true) /\
      (vssddEnumModels v G1).length = vssddModelCount v G1) /\
    -- (not C) Linear negation preserving respect and IdenticalVtreeRule
    (IsVSSDDRespecting v (vssddNot G1) /\ IdenticalVtreeRule v (vssddNot G1) /\
      (vssddNot G1).size = 2 * G1.size /\
      (forall x : Fin n -> Bool, evalVSSDD v (vssddNot G1) x = !evalVSSDD v G1 x)) /\
    -- (CD) Repaired conditioning with (|S| + 1) unpacking size bound
    (IsVSSDDRespecting v (vssddCond v G1 S) /\ IdenticalVtreeRule v (vssddCond v G1 S) /\
      (vssddCond v G1 S).decompSize <= (S.length + 1) * G1.decompSize /\
      (vssddCond v G1 S).nodeCount <= (S.length + 1) * G1.nodeCount + 2 /\
      (forall x : Fin n -> Bool, evalVSSDD v (vssddCond v G1 S) x = evalVSSDD v G1 (applyTerm S x))) /\
    -- (SFO) Singleton forgetting with quadratic size bound
    (IsVSSDDRespecting v (vssddForgetVar v G1 var) /\
      IdenticalVtreeRule v (vssddForgetVar v G1 var) /\
      (vssddForgetVar v G1 var).decompSize <= 360 * (2 * G1.decompSize + 1) * (2 * G1.decompSize + 1) /\
      (forall x : Fin n -> Bool, evalVSSDD v (vssddForgetVar v G1 var) x =
        (evalVSSDD v G1 (Function.update x var false) || evalVSSDD v G1 (Function.update x var true)))) /\
    -- (and BC) Bounded conjunction with quadratic size bound
    (IsVSSDDRespecting v (vssddApplyTrimmed v Bool.and G1 G2) /\
      IdenticalVtreeRule v (vssddApplyTrimmed v Bool.and G1 G2) /\
      (vssddApplyTrimmed v Bool.and G1 G2).decompSize <=
        360 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
      (forall x : Fin n -> Bool,
        evalVSSDD v (vssddApplyTrimmed v Bool.and G1 G2) x =
          (evalVSSDD v G1 x && evalVSSDD v G2 x))) /\
    -- (or BC) Bounded disjunction with quadratic size bound
    (IsVSSDDRespecting v (vssddApplyTrimmed v Bool.or G1 G2) /\
      IdenticalVtreeRule v (vssddApplyTrimmed v Bool.or G1 G2) /\
      (vssddApplyTrimmed v Bool.or G1 G2).decompSize <=
        360 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
      (forall x : Fin n -> Bool,
        evalVSSDD v (vssddApplyTrimmed v Bool.or G1 G2) x =
          (evalVSSDD v G1 x || evalVSSDD v G2 x))) := by
  have hmc := vssddModelCount_spec hfull h1 hIV1
  have hme := vssddEnumModels_spec h1 hIV1
  dsimp only at hme
  have hnotSpec := vssddNot_spec h1
  have hnotInv := vssddNot_preserves_invariants h1
  have hcd := vssddCond_spec S h1 hIV1
  dsimp only at hcd
  have hsfo := vssddForgetVar_spec var h1 hIV1
  dsimp only at hsfo
  have hand := proposition14_trimmed_apply Bool.and h1 h2 hIV1 hIV2
  dsimp only at hand
  have hor := proposition14_trimmed_apply Bool.or h1 h2 hIV1 hIV2
  dsimp only at hor
  refine And.intro (vssddConsistent_iff_sat h1)
    (And.intro (vssddValid_iff_valid h1)
    (And.intro (vssddClausalEntailment_iff C h1 hIV1)
    (And.intro (vssddImplicantCheck_iff S h1 hIV1)
    (And.intro (vssddEquiv_iff_equiv hfull h1 h2 hIV1 hIV2)
    (And.intro hmc
    (And.intro (vssddEntails_iff_entails hfull h1 h2 hIV1 hIV2)
    (And.intro (And.intro hme.1 (And.intro hme.2.1 (hme.2.2.trans hmc.1.symm)))
    (And.intro (And.intro hnotSpec.1 (And.intro (hnotInv.1 hIV1)
      (And.intro (vssddNot_size G1) hnotSpec.2.2)))
    (And.intro (And.intro hcd.1 (And.intro hcd.2.1
      (And.intro hcd.2.2.2.1 (And.intro hcd.2.2.2.2 hcd.2.2.1))))
    (And.intro (And.intro hsfo.1 (And.intro hsfo.2.1 (And.intro hsfo.2.2.2.1 hsfo.2.2.1)))
    (And.intro (And.intro hand.1 (And.intro hand.2.1 (And.intro hand.2.2.1 hand.2.2.2.2)))
      (And.intro hor.1 (And.intro hor.2.1 (And.intro hor.2.2.1 hor.2.2.2.2))))))))))))))

end Proposition15

end PNP.NakamuraDN20VSSDDQueriesTheorem
