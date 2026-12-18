/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
import PNP.CS63DyckAndCFGCore
import PNP.ChistikovM14UnaryPDASLPCore
import PNP.ChistikovM14DPNormalizationCore
import PNP.ChistikovM14TranslationTheorem
import PNP.ChistikovM14DecisionReductionsTheorem

/-!
# Chistikov and Majumdar (2014) Module 3b: SLP Comparison, UDPDA Inclusion, and Nondeterministic Universality

This module establishes the second half of the unary PDA decision-problem landscape (Sections 5.2,
6, and the partial-word matching corollary of Section 7) of Dmitry Chistikov and Rupak Majumdar,
*"Unary Pushdown Automata and Straight-Line Programs"* (*ICALP 2014*, Part II, LNCS 8573,
pp. 146-157, `doi:10.1007/978-3-662-43951-7_13`; full 24-page proof version `arXiv:1403.0509v1`,
2014).

## Main Components

- **Section 4 (`CompSLPOrder`, Theorem 4, Proposition 2, Theorem 5):** Self-contained Lohrey-word
  `SLP` construction reducing `SubsetSum` (`t <= w.sum` guarded, `gap = 0` safe) to componentwise
  `SLP` comparison `CompSLPBin`, general partial-order dichotomy `CompSLPOrder`, wildcard partial
  word matching `PartialWordMatch`, and `UDPDA` language non-inclusion `L(A1) \ L(A2)` together
  with an explicit exponential small-witness bound via indicator pairs.
- **Section 5 (`IntExpr`, Lemma 5, Theorem 6, Corollary 1):** Integer expressions over
  `{const, add, union, double, iter}`, repaired `GenSubsetSum -> IntExpr` universality reduction
  (`M > max (t + 1) (sum u + sum v)` and `t = 0` interval omission), binary `IntExpr -> CS63CFG`
  compilation, 3-state inline CFG-to-`UnaryPDA` simulation, and equivalence/inclusion corollaries.
-/

set_option autoImplicit false

namespace PNP.ChistikovM14UniversalityAndBoundsTheorem

open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.CS63DyckAndCFGCore
open PNP.ChistikovM14UnaryPDASLPCore
open PNP.ChistikovM14DPNormalizationCore
open PNP.ChistikovM14TranslationTheorem
open PNP.ChistikovM14DecisionReductionsTheorem

/-! ## Shared Helpers -/

private theorem getElem!_pos_local {a : Type} [Inhabited a] (xs : List a) (i : Nat)
    (hi : i < xs.length) : xs[i]! = xs[i] := by
  simp [hi]

private theorem list_eq_of_getElem! {a : Type} [Inhabited a] (xs ys : List a)
    (hlen : xs.length = ys.length)
    (hget : forall i, i < xs.length -> xs[i]! = ys[i]!) : xs = ys := by
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have h := hget i hi1
  rwa [getElem!_pos_local xs i hi1, getElem!_pos_local ys i hi2] at h

private theorem replicate_getElem! {a : Type} [Inhabited a] (n : Nat) (v : a) {i : Nat}
    (hi : i < n) : (List.replicate n v)[i]! = v := by
  rw [getElem!_pos_local _ i (by rw [List.length_replicate]; exact hi), List.getElem_replicate]

private theorem length_repeatList_false (k : Nat) :
    (ChistikovM14DPNormalizationCore.repeatList [false] k).length = k := by
  rw [ChistikovM14DPNormalizationCore.length_repeatList, List.length_singleton, Nat.mul_one]

private theorem repeatList_false_eq_replicate (k : Nat) :
    ChistikovM14DPNormalizationCore.repeatList [false] k = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ChistikovM14DPNormalizationCore.repeatList, ih, List.replicate_succ']

private theorem repeatList_true_eq_replicate (k : Nat) :
    ChistikovM14DPNormalizationCore.repeatList [true] k = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ChistikovM14DPNormalizationCore.repeatList, ih, List.replicate_succ']

/-! ## Section 4: SLP Comparison, Partial Word Matching, and UDPDA Inclusion -/

/-- Relabel a single `SLPRule` along `f : a -> b`. -/
def slpRuleMap {a b : Type} (f : a -> b) : SLPRule a -> SLPRule b
  | .term x => .term (f x)
  | .concat l r => .concat l r

/-- Relabeling an `SLPRule` preserves `ValidBelow`. -/
theorem slpRuleMap_validBelow {a b : Type} (f : a -> b) (r : SLPRule a) (idx : Nat)
    (hr : r.ValidBelow idx) : (slpRuleMap f r).ValidBelow idx := by
  cases r with
  | term _ => trivial
  | concat _ _ => exact hr

/-- Relabel all terminal symbols of an `SLP` in place without increasing its rule count. -/
def slpMap {a b : Type} (f : a -> b) (G : SLP a) : SLP b where
  rules := G.rules.map (slpRuleMap f)
  wf := by
    intro i r hr; rw [List.getElem?_map] at hr
    cases h0 : G.rules[i]? with
    | none => rw [h0] at hr; cases hr
    | some r0 =>
      rw [h0] at hr; simp only [Option.map_some] at hr; injection hr with hreq; subst hreq
      exact slpRuleMap_validBelow f r0 i (G.wf h0)

/-- `slpMap` preserves grammar size `G.size`. -/
theorem slpMap_size {a b : Type} (f : a -> b) (G : SLP a) : (slpMap f G).size = G.size := by simp [slpMap, SLP.size]

/-- `slpMap` maps evaluated words elementwise by `f`. -/
theorem slpMap_evalVar {a b : Type} (f : a -> b) (G : SLP a) :
    forall v : Nat, (slpMap f G).evalVar v = (G.evalVar v).map f := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases h0 : G.rules[v]? with
    | none =>
      have hnone : (slpMap f G).rules[v]? = none := by simp [slpMap, List.getElem?_map, h0]
      rw [SLP.evalVar_none G h0, SLP.evalVar_none (slpMap f G) hnone, List.map_nil]
    | some r0 =>
      cases r0 with
      | term x =>
        have hterm : (slpMap f G).rules[v]? = some (SLPRule.term (f x)) := by
          simp [slpMap, List.getElem?_map, h0, slpRuleMap]
        rw [SLP.evalVar_term G h0, SLP.evalVar_term (slpMap f G) hterm, List.map_singleton]
      | concat l r =>
        have hwf := G.wf h0; dsimp only [SLPRule.ValidBelow] at hwf
        have hcat : (slpMap f G).rules[v]? = some (SLPRule.concat l r) := by
          simp [slpMap, List.getElem?_map, h0, slpRuleMap]
        rw [SLP.evalVar_concat G h0, SLP.evalVar_concat (slpMap f G) hcat, List.map_append,
          ih l hwf.1, ih r hwf.2]

/-- Relabel all terminal symbols of a `RootedSLP` without changing its grammar size. -/
def rootedSLPMap {a b : Type} (f : a -> b) (P : RootedSLP a) : RootedSLP b where
  slp := slpMap f P.slp
  root := P.root
  root_lt := by rw [slpMap_size]; exact P.root_lt

/-- `rootedSLPMap` preserves grammar size. -/
@[simp] theorem rootedSLPMap_size {a b : Type} (f : a -> b) (P : RootedSLP a) :
    (rootedSLPMap f P).size = P.size := slpMap_size f P.slp

/-- `rootedSLPMap` evaluates to `(P.eval).map f`. -/
@[simp] theorem rootedSLPMap_eval {a b : Type} (f : a -> b) (P : RootedSLP a) :
    (rootedSLPMap f P).eval = P.eval.map f := slpMap_evalVar f P.slp P.root

/-- An instance of the `SubsetSum` problem `(weights, target)`. -/
structure SubsetSumInstance where
  -- Sequence of nonnegative integer weights.
  weights : List Nat
  -- Target sum.
  target : Nat
  deriving DecidableEq, Repr

/-- Boolean inner product `sum_i x_i * w_i` over aligned prefix positions. -/
def innerProd : List Bool -> List Nat -> Nat
  | b :: xs, a :: ws => (if b then a else 0) + innerProd xs ws
  | _, _ => 0

/-- `innerProd x w` is always bounded above by `w.sum`. -/
theorem innerProd_le_sum (x : List Bool) (w : List Nat) : innerProd x w <= w.sum := by
  induction x generalizing w with
  | nil => simp [innerProd]
  | cons b xs ih =>
    cases w with
    | nil => simp [innerProd]
    | cons a ws =>
      simp only [innerProd, List.sum_cons]; have ih1 := ih ws
      cases b with
    | false => simp; omega
    | true => simp; omega

/-- Splitting `innerProd` at an appended tail weight `wi`. -/
theorem innerProd_append_singleton (x : List Bool) (done : List Nat)
    (hx : x.length = done.length) (b : Bool) (wi : Nat) :
    innerProd (x ++ [b]) (done ++ [wi]) = innerProd x done + (if b then wi else 0) := by
  induction x generalizing done with
  | nil =>
    cases done with
    | nil => cases b <;> simp [innerProd]
    | cons _ _ => simp at hx
  | cons x0 xs ih =>
    cases done with
    | nil => simp at hx
    | cons d0 ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hx; simp only [List.cons_append, innerProd, ih ds hx]; omega

/-- Decision predicate for `SubsetSum`: existence of a Boolean selector `x` matching `weights`
with `innerProd x weights = target`. -/
def SubsetSumHolds (inst : SubsetSumInstance) : Prop :=
  Exists (fun x : List Bool => x.length = inst.weights.length /\ innerProd x inst.weights = inst.target)

/-- Componentwise order comparison `CompSLPOrder R P1 P2` for equal-length `RootedSLP`s over `Sigma`.
Holds iff `|P1| = |P2|` and `R (P1[i]) (P2[i]) = true` at every position `i`. -/
def CompSLPOrder {Sigma : Type} (R : Sigma -> Sigma -> Bool)
    (P1 P2 : RootedSLP Sigma) : Prop :=
  P1.eval.length = P2.eval.length /\
  forall i : Nat, i < P1.eval.length ->
    match P1.eval[i]?, P2.eval[i]? with
    | some x, some y => R x y = true
    | _, _ => False

/-- Binary componentwise comparison `CompSLPBin P1 P2` with respect to `false <= false`,
`false <= true`, `true <= true` (`!a || b`). -/
def CompSLPBin (P1 P2 : RootedSLP Bool) : Prop :=
  CompSLPOrder (fun a b => (!a) || b) P1 P2

/-- Pointwise `[i]!` characterization of `CompSLPBin`. -/
theorem compSLPBin_iff_getElem! (P1 P2 : RootedSLP Bool) :
    CompSLPBin P1 P2 <->
    (P1.eval.length = P2.eval.length /\
     forall i : Nat, i < P1.eval.length -> ((!P1.eval[i]!) || P2.eval[i]!) = true) := by
  unfold CompSLPBin CompSLPOrder
  constructor
  . intro h
    refine And.intro h.1 (fun i hi => ?_)
    have hi2 : i < P2.eval.length := by rw [<- h.1]; exact hi
    have hf := h.2 i hi; rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at hf
    dsimp only at hf
    rw [getElem!_pos_local P1.eval i hi, getElem!_pos_local P2.eval i hi2]; exact hf
  . intro h
    refine And.intro h.1 (fun i hi => ?_)
    have hi2 : i < P2.eval.length := by rw [<- h.1]; exact hi
    have hf := h.2 i hi; rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
    dsimp only
    rwa [<- getElem!_pos_local P1.eval i hi, <- getElem!_pos_local P2.eval i hi2]

/-- Reference word expansion of the Lohrey word construction, parameterized by total weight sum `S`,
current prefix word `cur`, accumulated prefix weight sum `prefSum`, and remaining weights `rem`. -/
def lohreyList (S : Nat) (cur : List Bool) (prefSum : Nat) : List Nat -> List Bool
  | [] => cur
  | wi :: rem =>
    let gap := (S - prefSum) + wi
    lohreyList S (cur ++ List.replicate gap false ++ cur) (prefSum + wi) rem

private def lohreyList_invariant (S : Nat) (done : List Nat) (cur : List Bool) : Prop :=
  cur.length = (2 ^ done.length - 1) * (S + 1) + done.sum + 1 /\
  (forall pos : Nat, pos < cur.length -> cur[pos]! = true ->
    Exists (fun x : List Bool => x.length = done.length /\ pos % (S + 1) = innerProd x done)) /\
  (forall x : List Bool, x.length = done.length ->
    Exists (fun pos : Nat => pos < cur.length /\ cur[pos]! = true /\ pos % (S + 1) = innerProd x done))

private theorem lohreyList_step_invariant (S : Nat) (done : List Nat) (cur : List Bool) (wi : Nat)
    (hle : done.sum + wi <= S) (hinv : lohreyList_invariant S done cur) :
    lohreyList_invariant S (done ++ [wi]) (cur ++ List.replicate ((S - done.sum) + wi) false ++ cur) := by
  have hlen := hinv.1; have hfwd := hinv.2.1; have hbwd := hinv.2.2
  have hpow : 1 <= 2 ^ done.length := Nat.one_le_two_pow; set k := done.length; set gap := (S - done.sum) + wi
  set next := cur ++ List.replicate gap false ++ cur
  have hoff : cur.length + gap = 2 ^ k * (S + 1) + wi := by
    have hmul : (2 ^ k - 1) * (S + 1) + (S + 1) = 2 ^ k * (S + 1) := by
      have h1 : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel hpow).symm
      conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]
    rw [hlen]; dsimp only [gap]; omega
  have hlen_next : next.length = (2 ^ (done ++ [wi]).length - 1) * (S + 1) + (done ++ [wi]).sum + 1 := by
    have hsum_app : (done ++ [wi]).sum = done.sum + wi := by simp
    have hlen_app : (done ++ [wi]).length = k + 1 := by simp [k]
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
    have hmul2 : (2 ^ (k + 1) - 1) * (S + 1) = (2 ^ k - 1) * (S + 1) + 2 ^ k * (S + 1) := by
      have ha : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by omega
      rw [ha, Nat.add_mul]
    rw [hsum_app, hlen_app, hmul2]; dsimp only [next]
    rw [List.length_append, List.length_append, List.length_replicate, hoff, hlen]; omega
  refine And.intro hlen_next (And.intro ?_ ?_)
  . intro pos hpos hbit
    dsimp only [next] at hpos hbit
    have hlen1 : (cur ++ List.replicate gap false).length = cur.length + gap := by
      rw [List.length_append, List.length_replicate]
    by_cases hp1 : pos < cur.length
    . have hpos1 : pos < (cur ++ List.replicate gap false).length := by omega
      have hleft : next[pos]! = cur[pos]! := by
        dsimp only [next]
        rw [getElem!_pos_local _ pos (by rw [List.length_append, hlen1]; omega),
          List.getElem_append_left hpos1, List.getElem_append_left hp1, <- getElem!_pos_local cur pos hp1]
      rw [hleft] at hbit; cases hfwd pos hp1 hbit with
      | intro x hx =>
        refine Exists.intro (x ++ [false]) (And.intro (by simp [k, hx.1]) ?_)
        rw [innerProd_append_singleton x done hx.1 false wi, hx.2]; simp
    . by_cases hp2 : pos < cur.length + gap
      . have hgap_bit : next[pos]! = false := by
          dsimp only [next]; have hge1 : cur.length <= pos := Nat.le_of_not_lt hp1
          rw [getElem!_pos_local _ pos (by rw [List.length_append, hlen1]; omega),
            List.getElem_append_left (by omega), List.getElem_append_right hge1, List.getElem_replicate]
        rw [hgap_bit] at hbit; cases hbit
      . have hge2 : cur.length + gap <= pos := Nat.le_of_not_lt hp2
        have hsub : pos - (cur.length + gap) < cur.length := by rw [List.length_append, hlen1] at hpos; omega
        have hright : next[pos]! = cur[pos - (cur.length + gap)]! := by
          dsimp only [next]
          have hsub' : pos - (cur ++ List.replicate gap false).length < cur.length := by rw [hlen1]; exact hsub
          rw [getElem!_pos_local _ pos (by rw [List.length_append, hlen1]; omega),
            List.getElem_append_right (by omega), <- getElem!_pos_local cur _ hsub', hlen1]
        rw [hright] at hbit; cases hfwd (pos - (cur.length + gap)) hsub hbit with
        | intro x hx =>
          refine Exists.intro (x ++ [true]) (And.intro (by simp [k, hx.1]) ?_)
          have hpos_eq : pos = 2 ^ k * (S + 1) + (wi + (pos - (cur.length + gap))) := by omega
          have hprod_lt : wi + innerProd x done < S + 1 := by have hle_sum := innerProd_le_sum x done; omega
          rw [innerProd_append_singleton x done hx.1 true wi, hpos_eq, Nat.add_comm _ (wi + _),
            Nat.add_mul_mod_self_right, Nat.add_mod wi _ (S + 1), hx.2,
            Nat.mod_eq_of_lt (show wi < S + 1 from by omega), Nat.mod_eq_of_lt hprod_lt]
          simp only [ite_true]; omega
  . intro x hxlen
    have hlen_app : (done ++ [wi]).length = k + 1 := by simp [k]
    have hxpos : 0 < x.length := by rw [hxlen, hlen_app]; omega
    have hxsplit : x = x.dropLast ++ [x.getLast (List.ne_nil_of_length_pos hxpos)] :=
      (List.dropLast_append_getLast (List.ne_nil_of_length_pos hxpos)).symm
    set x0 := x.dropLast; set b := x.getLast (List.ne_nil_of_length_pos hxpos)
    have hx0len : x0.length = done.length := by rw [List.length_dropLast, hxlen, hlen_app]; rfl
    cases hbwd x0 hx0len with
    | intro pos hpos_rest =>
      have hpos := hpos_rest.1; have hbit := hpos_rest.2.1; have hmod := hpos_rest.2.2
      rw [hxsplit, innerProd_append_singleton x0 done hx0len b wi]
      cases b
      . refine Exists.intro pos (And.intro
          (by dsimp only [next]; rw [List.length_append, List.length_append]; omega)
          (And.intro ?_ (by simp [hmod])))
        dsimp only [next]
        have hpos1 : pos < (cur ++ List.replicate gap false).length := by rw [List.length_append]; omega
        rw [getElem!_pos_local _ pos (by rw [List.length_append]; omega),
          List.getElem_append_left hpos1, List.getElem_append_left hpos, <- getElem!_pos_local cur pos hpos]
        exact hbit
      . set pos2 := (cur.length + gap) + pos
        refine Exists.intro pos2 (And.intro
          (by dsimp only [next]; rw [List.length_append, List.length_append, List.length_replicate]; omega)
          (And.intro ?_ ?_))
        . dsimp only [next]
          have hlen1 : (cur ++ List.replicate gap false).length = cur.length + gap := by
            rw [List.length_append, List.length_replicate]
          have hsub' : pos2 - (cur ++ List.replicate gap false).length < cur.length := by rw [hlen1]; omega
          rw [getElem!_pos_local _ pos2 (by rw [List.length_append, hlen1]; omega),
            List.getElem_append_right (by rw [hlen1]; omega), <- getElem!_pos_local cur _ hsub', hlen1]
          have hcongr : pos2 - (cur.length + gap) = pos := by omega
          rw [hcongr]; exact hbit
        . have hpos_eq : pos2 = 2 ^ k * (S + 1) + (wi + pos) := by omega
          have hprod_lt : innerProd x0 done + wi < S + 1 := by have hle_sum := innerProd_le_sum x0 done; omega
          rw [hpos_eq, Nat.add_comm _ (wi + pos), Nat.add_mul_mod_self_right,
            Nat.add_mod wi pos (S + 1), hmod,
            Nat.mod_eq_of_lt (show wi < S + 1 from by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [ite_true]; omega

private theorem lohreyList_spec (w : List Nat) :
    let L := lohreyList w.sum [true] 0 w
    L.length = 2 ^ w.length * (w.sum + 1) /\
    (forall pos : Nat, pos < L.length -> L[pos]! = true ->
      Exists (fun x : List Bool => x.length = w.length /\ pos % (w.sum + 1) = innerProd x w)) /\
    (forall x : List Bool, x.length = w.length ->
      Exists (fun pos : Nat => pos < L.length /\ L[pos]! = true /\ pos % (w.sum + 1) = innerProd x w)) := by
  have aux : forall (rem done : List Nat) (cur : List Bool),
      done.sum + rem.sum = w.sum ->
      lohreyList_invariant w.sum done cur ->
      lohreyList_invariant w.sum (done ++ rem) (lohreyList w.sum cur done.sum rem) := by
    intro rem
    induction rem with
    | nil =>
      intro done cur _ hinv
      simpa [lohreyList] using hinv
    | cons wi rest ih =>
      intro done cur hsum hinv
      have hle : done.sum + wi <= w.sum := by simp at hsum; omega
      have hnext := lohreyList_step_invariant w.sum done cur wi hle hinv
      have hsum' : (done ++ [wi]).sum + rest.sum = w.sum := by
        simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; simp only [List.sum_cons] at hsum
        omega
      have hdone : (done ++ [wi]).sum = done.sum + wi := by simp
      have hres := ih (done ++ [wi]) (cur ++ List.replicate ((w.sum - done.sum) + wi) false ++ cur) hsum' hnext
      simpa [lohreyList, List.append_assoc, hdone] using hres
  have hbase : lohreyList_invariant w.sum [] [true] := by
    refine And.intro (by simp) (And.intro ?_ ?_)
    . intro pos hpos _
      have hp0 : pos = 0 := by simp at hpos; omega
      subst hp0; exact Exists.intro [] (And.intro rfl (by simp [innerProd]))
    . intro x hx
      cases x with
      | nil => exact Exists.intro 0 (And.intro (by simp) (And.intro rfl (by simp [innerProd])))
      | cons _ _ => simp at hx
  have hfin := aux w [] [true] (by simp) hbase; dsimp only [lohreyList_invariant, List.nil_append] at hfin
  have hpow : (2 ^ w.length - 1) * (w.sum + 1) + w.sum + 1 = 2 ^ w.length * (w.sum + 1) := by
    have h1 : 1 <= 2 ^ w.length := Nat.one_le_two_pow
    have h2 : 2 ^ w.length = (2 ^ w.length - 1) + 1 := (Nat.sub_add_cancel h1).symm
    conv_rhs => rw [h2, Nat.add_mul, Nat.one_mul]
    omega
  rw [hpow] at hfin; exact hfin

private def lohreyBaseSLP : SLP Bool :=
  (((SLP.empty Bool).pushTerm false).1.pushTerm true).1

private theorem lohreyBaseSLP_spec :
    lohreyBaseSLP.size = 2 /\
    lohreyBaseSLP.evalVar 0 = [false] /\
    lohreyBaseSLP.evalVar 1 = [true] := by
  unfold lohreyBaseSLP
  have hp0 := (SLP.empty Bool).pushTerm_spec false
  have hp1 := (SLP.empty Bool).pushTerm false |>.1.pushTerm_spec true
  have hsz0 : ((SLP.empty Bool).pushTerm false).1.size = 1 := by rw [hp0.2.1]; rfl
  have h0lt : 0 < ((SLP.empty Bool).pushTerm false).1.size := by omega
  have hr0 : ((SLP.empty Bool).pushTerm false).1.rules[0]? = some (SLPRule.term false) := by
    have hr := hp0.2.2.2.2; rw [hp0.2.2.1] at hr; exact hr
  have hr1 : lohreyBaseSLP.rules[1]? = some (SLPRule.term true) := by
    unfold lohreyBaseSLP
    have hr := hp1.2.2.2.2; rw [hp1.2.2.1, hsz0] at hr; exact hr
  have hr0' : lohreyBaseSLP.rules[0]? = some (SLPRule.term false) := by
    unfold lohreyBaseSLP
    rw [hp1.1.getElem?_eq h0lt, hr0]
  refine And.intro ?_ (And.intro ?_ ?_)
  . rw [hp1.2.1, hsz0]
  . exact SLP.evalVar_term lohreyBaseSLP hr0'
  . exact SLP.evalVar_term lohreyBaseSLP hr1

private def lohreyStepSLP (S prefSum wi : Nat) (G : SLP Bool) (hVar : Nat) : Prod (SLP Bool) Nat :=
  let gap := (S - prefSum) + wi
  if gap = 0 then
    if hh : hVar < G.size then G.pushConcat hVar hVar hh hh else (G, hVar)
  else
    let rep := optRepeat G (some 0) gap
    match rep.2 with
    | none => (rep.1, hVar)
    | some g =>
      if hh : hVar < rep.1.size then
        if hg : g < rep.1.size then
          let p1 := rep.1.pushConcat hVar g hh hg
          if hp1 : p1.2 < p1.1.size then
            if hh1 : hVar < p1.1.size then p1.1.pushConcat p1.2 hVar hp1 hh1 else (p1.1, hVar)
          else (p1.1, hVar)
        else (rep.1, hVar)
      else (rep.1, hVar)

private theorem lohreyStepSLP_spec (S prefSum wi : Nat) (G : SLP Bool) (hVar : Nat)
    (h0 : 0 < G.size) (hf : G.evalVar 0 = [false]) (hh : hVar < G.size) :
    let res := lohreyStepSLP S prefSum wi G hVar; let gap := (S - prefSum) + wi
    G.Extends res.1 /\
    res.1.size <= G.size + 2 * (Nat.log 2 (gap + 1) + 1) + 2 /\
    res.2 < res.1.size /\
    res.1.evalVar res.2 = G.evalVar hVar ++ List.replicate gap false ++ G.evalVar hVar := by
  dsimp only [lohreyStepSLP]; set gap := (S - prefSum) + wi
  by_cases hgap : gap = 0
  . simp only [hgap, ite_true, hh, dite_true]
    have hps := G.pushConcat_spec hVar hVar hh hh
    have hpe : (G.pushConcat hVar hVar hh hh).1.evalVar (G.pushConcat hVar hVar hh hh).2 =
        G.evalVar hVar ++ G.evalVar hVar := by
      have hcat := G.pushConcat_spec hVar hVar hh hh; rw [SLP.evalVar_concat _ hcat.2.2.2.2, hcat.1.evalVar_eq hh]
    refine And.intro hps.1 (And.intro (by rw [hps.2.1]; omega) (And.intro hps.2.2.2.1 ?_))
    rw [hpe]; simp
  . simp only [hgap, ite_false]
    have hgap_pos : 0 < gap := Nat.pos_of_ne_zero hgap; set rep := optRepeat G (some 0) gap
    have hrep := optRepeat_spec G (some 0) gap h0
    dsimp only at hrep
    have hh1 : hVar < rep.1.size := Nat.lt_of_lt_of_le hh hrep.1.size_le
    cases hopt : rep.2 with
    | none =>
      have hlen0 : 0 = gap := by
        have h1 : OptVar.eval (optRepeat G (some 0) gap).1 (optRepeat G (some 0) gap).2 =
            repeatList (OptVar.eval G (some 0)) gap := hrep.2.2.2
        dsimp only [rep] at hopt; rw [hopt] at h1; have h2 := congrArg List.length h1
        simp only [OptVar.eval, List.length_nil] at h2
        rw [ChistikovM14DPNormalizationCore.length_repeatList, hf, List.length_singleton, Nat.mul_one] at h2
        exact h2
      omega
    | some g =>
      have hg : g < rep.1.size := by
        have hv := hrep.2.2.1; dsimp only [rep] at hopt; dsimp only [rep]
        simpa [OptVar.Valid, hopt] using hv
      simp only [hh1, hg, dite_true]; set p1 := rep.1.pushConcat hVar g hh1 hg
      have hps1 := rep.1.pushConcat_spec hVar g hh1 hg; have hp1_lt : p1.2 < p1.1.size := hps1.2.2.2.1
      have hh2 : hVar < p1.1.size := Nat.lt_of_lt_of_le hh1 hps1.1.size_le; simp only [hp1_lt, hh2, dite_true]
      have hps2 := p1.1.pushConcat_spec p1.2 hVar hp1_lt hh2
      have hlog : Nat.log 2 gap <= Nat.log 2 (gap + 1) := Nat.log_mono_right (Nat.le_succ gap)
      have hev_g : rep.1.evalVar g = List.replicate gap false := by
        have h1 := hrep.2.2.2; dsimp only [rep] at hopt; dsimp only [rep]; simp only [OptVar.eval, hopt, hf] at h1
        rw [h1, repeatList_false_eq_replicate]
      have hev_p1 : p1.1.evalVar p1.2 = G.evalVar hVar ++ List.replicate gap false := by
        rw [SLP.evalVar_concat _ hps1.2.2.2.2, hps1.1.evalVar_eq hh1, hrep.1.evalVar_eq hh,
          hps1.1.evalVar_eq hg, hev_g]
      have hev_p2 : (p1.1.pushConcat p1.2 hVar hp1_lt hh2).1.evalVar
          (p1.1.pushConcat p1.2 hVar hp1_lt hh2).2 =
          G.evalVar hVar ++ List.replicate gap false ++ G.evalVar hVar := by
        rw [SLP.evalVar_concat _ hps2.2.2.2.2, hps2.1.evalVar_eq hp1_lt, hev_p1,
          hps2.1.evalVar_eq hh2, hps1.1.evalVar_eq hh1, hrep.1.evalVar_eq hh]
      refine And.intro (hrep.1.trans (hps1.1.trans hps2.1))
        (And.intro ?_ (And.intro hps2.2.2.2.1 hev_p2))
      have hsz1 : rep.1.size <= G.size + 2 * (Nat.log 2 gap + 1) := hrep.2.1
      have hsz2 : p1.1.size <= rep.1.size + 1 := hps1.2.1.le
      have hsz3 : (p1.1.pushConcat p1.2 hVar hp1_lt hh2).1.size <= p1.1.size + 1 := hps2.2.1.le
      have hsz4 : G.size + 2 * (Nat.log 2 gap + 1) + 1 + 1 <=
          G.size + 2 * (Nat.log 2 (gap + 1) + 1) + 2 := by omega
      exact Nat.le_trans hsz3 (Nat.le_trans (Nat.add_le_add_right hsz2 1)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hsz1 1) 1) hsz4))

private def lohreyLoopSLP (S : Nat) (G : SLP Bool) (hVar prefSum : Nat) : List Nat -> Prod (SLP Bool) Nat
  | [] => (G, hVar)
  | wi :: rem =>
    let step := lohreyStepSLP S prefSum wi G hVar
    lohreyLoopSLP S step.1 step.2 (prefSum + wi) rem

private theorem lohreyLoopSLP_spec (w : List Nat) (rem : List Nat) (G : SLP Bool) (hVar prefSum : Nat)
    (hsum : prefSum + rem.sum = w.sum)
    (h0 : 0 < G.size) (hf : G.evalVar 0 = [false]) (hh : hVar < G.size) :
    let res := lohreyLoopSLP w.sum G hVar prefSum rem
    G.Extends res.1 /\
    res.1.size <= G.size + rem.length * (2 * (Nat.log 2 (2 * w.sum + 1) + 1) + 2) /\
    res.2 < res.1.size /\
    res.1.evalVar res.2 = lohreyList w.sum (G.evalVar hVar) prefSum rem := by
  induction rem generalizing G hVar prefSum with
  | nil =>
    exact And.intro (SLP.Extends.refl G)
      (And.intro (Nat.le_add_right _ _) (And.intro hh rfl))
  | cons wi rest ih =>
    dsimp only [lohreyLoopSLP, lohreyList]; have hstep := lohreyStepSLP_spec w.sum prefSum wi G hVar h0 hf hh
    dsimp only at hstep
    set step := lohreyStepSLP w.sum prefSum wi G hVar
    have h0' : 0 < step.1.size := Nat.lt_of_lt_of_le h0 hstep.1.size_le
    have hf' : step.1.evalVar 0 = [false] := (hstep.1.evalVar_eq h0).trans hf
    have hsum' : (prefSum + wi) + rest.sum = w.sum := by simp at hsum; omega
    have hih := ih step.1 step.2 (prefSum + wi) hsum' h0' hf' hstep.2.2.1
    dsimp only at hih
    have hgap_le : (w.sum - prefSum) + wi + 1 <= 2 * w.sum + 1 := by simp at hsum; omega
    have hlog : Nat.log 2 ((w.sum - prefSum) + wi + 1) <= Nat.log 2 (2 * w.sum + 1) :=
      Nat.log_mono_right hgap_le
    refine And.intro (hstep.1.trans hih.1) (And.intro ?_ (And.intro hih.2.2.1 ?_))
    . have hlen : (wi :: rest).length = rest.length + 1 := rfl
      rw [hlen, Nat.add_mul, Nat.one_mul]; have hs1 := hstep.2.1; have hs2 := hih.2.1; omega
    . rw [hih.2.2.2, hstep.2.2.2]

private def lohreyLeftWord (w : List Nat) :
    Subtype (fun P : RootedSLP Bool =>
      P.size <= 2 + w.length * (2 * (Nat.log 2 (2 * w.sum + 1) + 1) + 2) /\
      P.eval = lohreyList w.sum [true] 0 w) :=
  have hb := lohreyBaseSLP_spec
  have h0 : 0 < lohreyBaseSLP.size := by omega
  have h1 : 1 < lohreyBaseSLP.size := by omega
  have hloop := lohreyLoopSLP_spec w w lohreyBaseSLP 1 0 (by simp) h0 hb.2.1 h1
  let res := lohreyLoopSLP w.sum lohreyBaseSLP 1 0 w
  have heval : res.1.evalVar res.2 = lohreyList w.sum [true] 0 w := by rw [hloop.2.2.2, hb.2.2]
  Subtype.mk
    { slp := res.1
      root := res.2
      root_lt := hloop.2.2.1 }
    (And.intro (by have := hloop.2.1; change res.1.size <= _; rw [hb.1] at this; exact this) heval)

private def repeatCharSLP (b : Bool) (k : Nat) (hk : 1 <= k) :
    Subtype (fun P : RootedSLP Bool =>
      P.size <= 2 * (Nat.log 2 k + 1) + 1 /\ P.eval = List.replicate k b) :=
  let G0 := (unitBoolRootedSLP b).slp; let rep := optRepeat G0 (some 0) k
  have h0 : OptVar.Valid G0 (some 0) := (unitBoolRootedSLP b).root_lt; have hrep := optRepeat_spec G0 (some 0) k h0
  have hG0sz : G0.size = 1 := ((SLP.empty Bool).pushTerm_spec b).2.1
  have hG0ev : OptVar.eval G0 (some 0) = [b] := rfl
  match hopt : rep.2 with
  | none =>
    False.elim (by
      have h1 : OptVar.eval rep.1 rep.2 = repeatList (OptVar.eval G0 (some 0)) k := hrep.2.2.2
      rw [hopt, hG0ev] at h1; have h2 := congrArg List.length h1
      rw [OptVar.eval, List.length_nil, ChistikovM14DPNormalizationCore.length_repeatList,
        List.length_singleton, Nat.mul_one] at h2
      omega)
  | some r =>
    Subtype.mk
      { slp := rep.1
        root := r
        root_lt := by
          have hval := hrep.2.2.1; dsimp only [rep] at hopt; dsimp only [rep]
          simpa [OptVar.Valid, hopt] using hval }
      (And.intro
        (by
          have hs := hrep.2.1; dsimp only [rep]; change (optRepeat G0 (some 0) k).1.size <= _; rw [hG0sz] at hs
          omega)
        (by
          have h1 : OptVar.eval rep.1 rep.2 = repeatList (OptVar.eval G0 (some 0)) k := hrep.2.2.2
          rw [hopt, hG0ev] at h1
          have hrep_eq : repeatList [b] k = List.replicate k b := by
            cases b
            . exact repeatList_false_eq_replicate k
            . exact repeatList_true_eq_replicate k
          rw [<- hrep_eq]
          exact h1))

private def slpRuleShiftLocal {a : Type} (off : Nat) : SLPRule a -> SLPRule a
  | .term x => .term x
  | .concat l r => .concat (off + l) (off + r)

private theorem slpRuleShiftLocal_validBelow {a : Type} (off : Nat) {r : SLPRule a} {i : Nat}
    (h : r.ValidBelow i) : (slpRuleShiftLocal off r).ValidBelow (off + i) := by
  cases r with
  | term _ => trivial
  | concat l r => exact And.intro (Nat.add_lt_add_left h.1 off) (Nat.add_lt_add_left h.2 off)

private def slpImportLocal {a : Type} (G1 G2 : SLP a) : SLP a where
  rules := G1.rules ++ G2.rules.map (slpRuleShiftLocal G1.size)
  wf := by
    intro i r hi
    by_cases hlt : i < G1.rules.length
    . rw [List.getElem?_append_left hlt] at hi
      exact G1.wf hi
    . rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), List.getElem?_map] at hi
      cases hr0 : G2.rules[i - G1.rules.length]? with
      | none => rw [hr0] at hi; cases hi
      | some r0 =>
        rw [hr0] at hi; injection hi with hreq; subst hreq
        have hsub : G1.rules.length + (i - G1.rules.length) = i := by omega
        have hvb := slpRuleShiftLocal_validBelow G1.size (G2.wf hr0)
        change (slpRuleShiftLocal G1.rules.length r0).ValidBelow
          (G1.rules.length + (i - G1.rules.length)) at hvb
        rwa [hsub] at hvb

private theorem slpImportLocal_extends {a : Type} (G1 G2 : SLP a) :
    G1.Extends (slpImportLocal G1 G2) :=
  Exists.intro (G2.rules.map (slpRuleShiftLocal G1.size)) rfl

private theorem slpImportLocal_size {a : Type} (G1 G2 : SLP a) :
    (slpImportLocal G1 G2).size = G1.size + G2.size := by
  simp [slpImportLocal, SLP.size]

private theorem slpImportLocal_evalVar_add {a : Type} (G1 G2 : SLP a) :
    forall (i : Nat), i < G2.size ->
      (slpImportLocal G1 G2).evalVar (G1.size + i) = G2.evalVar i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hget : (slpImportLocal G1 G2).rules[G1.size + i]? =
        Option.map (slpRuleShiftLocal G1.size) (G2.rules[i]?) := by
      simp only [slpImportLocal, SLP.size]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_map,
        Nat.add_sub_cancel_left]
    cases hr : G2.rules[i]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hi)
    | some rule =>
      rw [hr] at hget
      cases rule with
      | term x => rw [(slpImportLocal G1 G2).evalVar_term hget, G2.evalVar_term hr]
      | concat l r =>
        have hwf := G2.wf hr; dsimp only [SLPRule.ValidBelow] at hwf
        rw [(slpImportLocal G1 G2).evalVar_concat hget, G2.evalVar_concat hr,
          ih l hwf.1 (Nat.lt_trans hwf.1 hi), ih r hwf.2 (Nat.lt_trans hwf.2 hi)]

private def concatRootedSLPs {a : Type} (P Q : RootedSLP a) :
    Subtype (fun R : RootedSLP a => R.size = P.size + Q.size + 1 /\ R.eval = P.eval ++ Q.eval) :=
  let G := slpImportLocal P.slp Q.slp
  have hl : P.root < G.size := by
    rw [slpImportLocal_size]; exact Nat.lt_of_lt_of_le P.root_lt (Nat.le_add_right _ _)
  have hr : P.size + Q.root < G.size := by rw [slpImportLocal_size]; exact Nat.add_lt_add_left Q.root_lt _
  let res := G.pushConcat P.root (P.size + Q.root) hl hr
  have hps := G.pushConcat_spec P.root (P.size + Q.root) hl hr
  have hsz : res.1.size = P.size + Q.size + 1 := by rw [hps.2.1, slpImportLocal_size]; rfl
  have hev : res.1.evalVar res.2 = P.eval ++ Q.eval := by
    rw [SLP.evalVar_concat _ hps.2.2.2.2, hps.1.evalVar_eq hl, hps.1.evalVar_eq hr]
    change (slpImportLocal P.slp Q.slp).evalVar P.root ++
        (slpImportLocal P.slp Q.slp).evalVar (P.slp.size + Q.root) = P.eval ++ Q.eval
    rw [SLP.Extends.evalVar_eq (slpImportLocal_extends P.slp Q.slp) P.root_lt,
      slpImportLocal_evalVar_add P.slp Q.slp Q.root Q.root_lt]
    rfl
  Subtype.mk { slp := res.1, root := res.2, root_lt := hps.2.2.2.1 } (And.intro hsz hev)

private def lohreyPeriodBlock (S t : Nat) (ht : t <= S) :
    Subtype (fun P : RootedSLP Bool =>
      P.size <= 4 * (Nat.log 2 (S + 1) + 1) + 5 /\
      P.eval = List.replicate t true ++ [false] ++ List.replicate (S - t) true) :=
  if ht0 : t = 0 then
    if hS0 : S = 0 then
      Subtype.mk (unitBoolRootedSLP false)
        (And.intro (by change 1 <= _; omega) (by subst ht0; subst hS0; rfl))
    else
      have hpos : 1 <= S := Nat.pos_of_ne_zero hS0; let suf := repeatCharSLP true S hpos
      let res := concatRootedSLPs (unitBoolRootedSLP false) suf.1
      Subtype.mk res.1
        (And.intro
          (by
            have h1 := res.2.1; have h2 := suf.2.1
            have hlog : Nat.log 2 S <= Nat.log 2 (S + 1) := Nat.log_mono_right (Nat.le_succ S)
            have hsz_u : (unitBoolRootedSLP false).size = 1 := rfl
            change res.1.size <= _; omega)
          (by
            have hu : (unitBoolRootedSLP false).eval = [false] := rfl
            rw [res.2.2, suf.2.2, ht0, hu]; simp))
  else
    have ht_pos : 1 <= t := Nat.pos_of_ne_zero ht0; let pref := repeatCharSLP true t ht_pos
    let lhs := concatRootedSLPs pref.1 (unitBoolRootedSLP false)
    if hrem : S - t = 0 then
      Subtype.mk lhs.1
        (And.intro
          (by
            have h1 := lhs.2.1; have h2 := pref.2.1
            have hlog : Nat.log 2 t <= Nat.log 2 (S + 1) := Nat.log_mono_right (by omega); change lhs.1.size <= _
            have hsz_u : (unitBoolRootedSLP false).size = 1 := rfl
            omega)
          (by
            have hu : (unitBoolRootedSLP false).eval = [false] := rfl
            rw [lhs.2.2, pref.2.2, hrem, hu]; simp))
    else
      have hrem_pos : 1 <= S - t := Nat.pos_of_ne_zero hrem; let suf := repeatCharSLP true (S - t) hrem_pos
      let res := concatRootedSLPs lhs.1 suf.1
      Subtype.mk res.1
        (And.intro
          (by
            have h1 := res.2.1; have h2 := lhs.2.1; have h3 := pref.2.1; have h4 := suf.2.1
            have hl1 : Nat.log 2 t <= Nat.log 2 (S + 1) := Nat.log_mono_right (by omega)
            have hl2 : Nat.log 2 (S - t) <= Nat.log 2 (S + 1) := Nat.log_mono_right (by omega)
            have hsz_u : (unitBoolRootedSLP false).size = 1 := rfl; change res.1.size <= _
            omega)
          (by rw [res.2.2, lhs.2.2, pref.2.2, suf.2.2]; rfl))

private def lohreyRightWord (n S t : Nat) (ht : t <= S) :
    Subtype (fun P : RootedSLP Bool =>
      P.size <= 4 * (Nat.log 2 (S + 1) + 1) + 2 * n + 8 /\
      P.eval.length = 2 ^ n * (S + 1) /\
      forall i : Nat, i < P.eval.length -> (P.eval[i]! = false <-> i % (S + 1) = t)) :=
  let blk := lohreyPeriodBlock S t ht; let rep := optRepeat blk.1.slp (some blk.1.root) (2 ^ n)
  have hrep := optRepeat_spec blk.1.slp (some blk.1.root) (2 ^ n) blk.1.root_lt
  have hpow_pos : 1 <= 2 ^ n := Nat.one_le_two_pow
  match hopt : rep.2 with
  | none =>
    False.elim (by
      have h1 : OptVar.eval rep.1 rep.2 = repeatList (OptVar.eval blk.1.slp (some blk.1.root)) (2 ^ n) :=
        hrep.2.2.2
      rw [hopt] at h1; have h2 := congrArg List.length h1
      rw [OptVar.eval, List.length_nil, ChistikovM14DPNormalizationCore.length_repeatList] at h2
      have hblen : blk.1.eval.length = S + 1 := by
        rw [blk.2.2, List.length_append, List.length_append, List.length_replicate,
          List.length_singleton, List.length_replicate]; omega
      have hne : OptVar.eval blk.1.slp (some blk.1.root) = blk.1.eval := rfl; rw [hne, hblen] at h2
      have hpos_m : 0 < 2 ^ n * (S + 1) := Nat.mul_pos hpow_pos (Nat.succ_pos S)
      omega)
  | some r =>
    have hblen : blk.1.eval.length = S + 1 := by
      rw [blk.2.2, List.length_append, List.length_append, List.length_replicate,
        List.length_singleton, List.length_replicate]; omega
    have hev : rep.1.evalVar r = ChistikovM14DPNormalizationCore.repeatList blk.1.eval (2 ^ n) := by
      have h1 := hrep.2.2.2; dsimp only [rep] at hopt; dsimp only [rep]
      simpa [OptVar.eval, hopt, RootedSLP.eval] using h1
    have hlog : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by decide : 1 < 2) n
    have hsz : rep.1.size <= 4 * (Nat.log 2 (S + 1) + 1) + 2 * n + 8 := by
      have h1 := hrep.2.1; have h2 := blk.2.1; rw [hlog] at h1; dsimp only [rep]
      change (optRepeat blk.1.slp (some blk.1.root) (2 ^ n)).1.size <= _ at h1; change blk.1.slp.size <= _ at h2
      omega
    have hlen : (rep.1.evalVar r).length = 2 ^ n * (S + 1) := by
      rw [hev, ChistikovM14DPNormalizationCore.length_repeatList, hblen]
    Subtype.mk
      { slp := rep.1
        root := r
        root_lt := by
          have hval := hrep.2.2.1; dsimp only [rep] at hopt
          simpa [OptVar.Valid, hopt] using hval }
      (And.intro hsz (And.intro hlen (by
        intro i hi; change i < (rep.1.evalVar r).length at hi
        change (rep.1.evalVar r)[i]! = false <-> i % (S + 1) = t; rw [hev]
        have himod : (ChistikovM14DPNormalizationCore.repeatList blk.1.eval (2 ^ n))[i]! =
            blk.1.eval[i % (S + 1)]! := by
          have hhi : i < 2 ^ n * blk.1.eval.length := by rw [hblen]; rw [hlen] at hi; exact hi
          have hbl : 0 < blk.1.eval.length := by omega
          have aux : forall (m j : Nat), j < m * blk.1.eval.length ->
              (ChistikovM14DPNormalizationCore.repeatList blk.1.eval m)[j]! =
                blk.1.eval[j % blk.1.eval.length]! := by
            intro m
            induction m with
            | zero => intro j hj; omega
            | succ k ih =>
              intro j hj; rw [ChistikovM14DPNormalizationCore.repeatList]
              have hrlen : (ChistikovM14DPNormalizationCore.repeatList blk.1.eval k).length =
                  k * blk.1.eval.length := ChistikovM14DPNormalizationCore.length_repeatList _ _
              by_cases hjk : j < k * blk.1.eval.length
              . rw [getElem!_pos_local _ j (by rw [List.length_append, hrlen]; omega),
                  List.getElem_append_left (by rw [hrlen]; exact hjk),
                  <- getElem!_pos_local _ j (by rw [hrlen]; exact hjk)]
                exact ih j hjk
              . have hge : k * blk.1.eval.length <= j := Nat.le_of_not_lt hjk
                have hsub : j - k * blk.1.eval.length < blk.1.eval.length := by rw [Nat.succ_mul] at hj; omega
                have hsub1 : j - (ChistikovM14DPNormalizationCore.repeatList blk.1.eval k).length <
                    blk.1.eval.length := by omega
                rw [getElem!_pos_local _ j (by rw [List.length_append, hrlen]; omega),
                  List.getElem_append_right (by rw [hrlen]; exact hge),
                  <- getElem!_pos_local blk.1.eval _ hsub1, hrlen]
                have hmod : (j - k * blk.1.eval.length) % blk.1.eval.length = j % blk.1.eval.length := by
                  have hsum : j = (j - k * blk.1.eval.length) + k * blk.1.eval.length := by omega
                  conv_rhs => rw [hsum, Nat.add_mul_mod_self_right]
                rw [Nat.mod_eq_of_lt hsub] at hmod; rw [hmod]
          rw [aux (2 ^ n) i hhi, hblen]
        rw [himod, blk.2.2]; set r0 := i % (S + 1); have hr0_lt : r0 < S + 1 := Nat.mod_lt i (Nat.succ_pos S)
        have hlen_p : (List.replicate t true ++ [false]).length = t + 1 := by
          rw [List.length_append, List.length_replicate, List.length_singleton]
        by_cases hlt_t : r0 < t
        . have hl : (List.replicate t true ++ [false] ++ List.replicate (S - t) true)[r0]! = true := by
            rw [getElem!_pos_local _ r0 (by rw [List.length_append, List.length_append,
                List.length_replicate, List.length_singleton, List.length_replicate]; omega),
              List.getElem_append_left (by omega), List.getElem_append_left (by simp [hlt_t]),
              List.getElem_replicate]
          rw [hl]; constructor <;> intro h <;> first | cases h | omega
        . by_cases heq_t : r0 = t
          . have hm : (List.replicate t true ++ [false] ++ List.replicate (S - t) true)[r0]! = false := by
              rw [getElem!_pos_local _ r0 (by rw [List.length_append, List.length_append,
                  List.length_replicate, List.length_singleton, List.length_replicate]; omega),
                List.getElem_append_left (by omega), List.getElem_append_right (by simp; omega)]
              simp [heq_t]
            rw [hm]; exact Iff.intro (fun _ => heq_t) (fun _ => rfl)
          . have hgt_t : t + 1 <= r0 := by omega
            have hr : (List.replicate t true ++ [false] ++ List.replicate (S - t) true)[r0]! = true := by
              rw [getElem!_pos_local _ r0 (by rw [List.length_append, List.length_append,
                  List.length_replicate, List.length_singleton, List.length_replicate]; omega),
                List.getElem_append_right (by omega), List.getElem_replicate]
            rw [hr]; constructor <;> intro h <;> first | cases h | omega)))

/-- Polynomial-size Lohrey-word `CompSLPBin` instance for a `SubsetSumInstance` (`[ChistikovM14-P2-3]`).
Guards `inst.target <= inst.weights.sum` with an equal trivial instance `[false] <= [false]`. -/
def lohreyCompSLPPair (inst : SubsetSumInstance) : Prod (RootedSLP Bool) (RootedSLP Bool) :=
  if ht : inst.target <= inst.weights.sum then
    ((lohreyLeftWord inst.weights).1, (lohreyRightWord inst.weights.length inst.weights.sum inst.target ht).1)
  else
    (unitBoolRootedSLP false, unitBoolRootedSLP false)

/-- **Theorem 4 (Part 1, `SubsetSum` -> complement of `CompSLPBin`, `[ChistikovM14-P2-3]`):**
`lohreyCompSLPPair inst` produces equal-length `RootedSLP Bool`s of polynomial size whose
`CompSLPBin` predicate fails iff `SubsetSumHolds inst` holds. -/
theorem theorem4_compSLPBin_hard_of_subsetSum (inst : SubsetSumInstance) :
    let pair := lohreyCompSLPPair inst
    pair.1.eval.length = pair.2.eval.length /\
    pair.1.size <= 2 + inst.weights.length * (2 * (Nat.log 2 (2 * inst.weights.sum + 1) + 1) + 2) /\
    pair.2.size <= 4 * (Nat.log 2 (inst.weights.sum + 1) + 1) + 2 * inst.weights.length + 8 /\
    (SubsetSumHolds inst <-> Not (CompSLPBin pair.1 pair.2)) := by
  unfold lohreyCompSLPPair
  by_cases ht : inst.target <= inst.weights.sum
  . simp [ht]
    set P1 := (lohreyLeftWord inst.weights).1
    set P2 := (lohreyRightWord inst.weights.length inst.weights.sum inst.target ht).1
    have hL1 := lohreyList_spec inst.weights
    have hL1_ev : P1.eval = lohreyList inst.weights.sum [true] 0 inst.weights := (lohreyLeftWord inst.weights).2.2
    have hL1_sz := (lohreyLeftWord inst.weights).2.1
    have hL2 := (lohreyRightWord inst.weights.length inst.weights.sum inst.target ht).2
    have hlen1 : P1.eval.length = 2 ^ inst.weights.length * (inst.weights.sum + 1) := by rw [hL1_ev]; exact hL1.1
    have hlen2 : P2.eval.length = 2 ^ inst.weights.length * (inst.weights.sum + 1) := hL2.2.1
    refine And.intro (hlen1.trans hlen2.symm) (And.intro hL1_sz (And.intro hL2.1 ?_))
    constructor
    . intro hss hcomp; cases hss with | intro x hx =>
      cases hL1.2.2 x hx.1 with | intro pos hp =>
      have hpos := hp.1; have hbit1 := hp.2.1; have hmod := hp.2.2; rw [<- hL1_ev] at hpos hbit1
      have hpos2 : pos < P2.eval.length := by rw [hlen2, <- hlen1]; exact hpos
      have hbit2 : P2.eval[pos]! = false := (hL2.2.2 pos hpos2).mpr (by rw [hmod, hx.2])
      have hrel := ((compSLPBin_iff_getElem! P1 P2).mp hcomp).2 pos hpos; rw [hbit1, hbit2] at hrel; cases hrel
    . intro hnot
      have hfail : Exists (fun pos : Nat =>
          pos < P1.eval.length /\ P1.eval[pos]! = true /\ P2.eval[pos]! = false) := by
        apply Classical.byContradiction; intro hno; apply hnot; rw [compSLPBin_iff_getElem!]
        refine And.intro (hlen1.trans hlen2.symm) (fun pos hpos => ?_)
        cases hb1 : P1.eval[pos]! with
        | false => simp
        | true => cases hb2 : P2.eval[pos]! with
          | true => simp | false => exact False.elim (hno (Exists.intro pos (And.intro hpos (And.intro hb1 hb2))))
      cases hfail with | intro pos hp =>
      have hpos := hp.1; have hbit1 := hp.2.1; have hbit2 := hp.2.2; rw [hL1_ev] at hpos hbit1
      cases hL1.2.1 pos hpos hbit1 with | intro x hx =>
      have hpos2 : pos < P2.eval.length := by rw [hlen2, <- hL1.1]; exact hpos
      exact Exists.intro x (And.intro hx.1 (hx.2.symm.trans ((hL2.2.2 pos hpos2).mp hbit2)))
  . simp [ht]
    have hnot_ss : Not (SubsetSumHolds inst) := by
      intro hss; cases hss with | intro x hx => have hle := innerProd_le_sum x inst.weights; have hsum_eq := hx.2; omega
    have hcomp : CompSLPBin (unitBoolRootedSLP false) (unitBoolRootedSLP false) := by
      rw [compSLPBin_iff_getElem!]; refine And.intro rfl (fun i hi => ?_)
      have hi0 : i = 0 := by change i < ([false] : List Bool).length at hi; simp at hi; exact hi
      subst hi0; rfl
    have hsz_u : (unitBoolRootedSLP false).size = 1 := rfl
    exact And.intro (by omega) (And.intro (by omega)
      (Iff.intro (fun hss => False.elim (hnot_ss hss)) (fun hn => False.elim (hn hcomp))))

/-- **Theorem 4 (Part 2, Dichotomy for `CompSLPOrder R`):**
For any decidable partial order `R : Sigma -> Sigma -> Bool` (reflexive and antisymmetric):
1. If there exist distinct `a != b` with `R a b = true`, then `CompSLPBin P1 P2` reduces in the exact
   same grammar sizes (`RootedSLP.map`) to `CompSLPOrder R`.
2. If `R` is the equality relation (`R x y = true <-> x = y`), then `CompSLPOrder R P1 P2` is
   equivalent to `SLP` equality `P1.eval = P2.eval`. -/
theorem theorem4_compSLPOrder_dichotomy {Sigma : Type} (R : Sigma -> Sigma -> Bool) :
    ((forall x, R x x = true) ->
     (forall x y, R x y = true -> R y x = true -> x = y) ->
     forall a b : Sigma, Not (a = b) -> R a b = true ->
     forall P1 P2 : RootedSLP Bool,
       let Q1 := rootedSLPMap (fun flag => if flag then b else a) P1
       let Q2 := rootedSLPMap (fun flag => if flag then b else a) P2
       Q1.size = P1.size /\ Q2.size = P2.size /\
       Q1.eval.length = Q1.eval.length /\
       (CompSLPBin P1 P2 <-> CompSLPOrder R Q1 Q2)) /\
    ((forall x y : Sigma, R x y = true <-> x = y) ->
     forall P1 P2 : RootedSLP Sigma,
       CompSLPOrder R P1 P2 <-> P1.eval = P2.eval) := by
  constructor
  . intro hrefl hanti a b hne hab P1 P2
    have hba : R b a = false := by
      cases h : R b a with | false => rfl | true => exact False.elim (hne (hanti a b hab h))
    set f : Bool -> Sigma := fun flag => if flag then b else a
    refine And.intro (rootedSLPMap_size f P1) (And.intro (rootedSLPMap_size f P2) (And.intro rfl ?_))
    have hlen1 : (rootedSLPMap f P1).eval.length = P1.eval.length := by simp [rootedSLPMap_eval]
    have hlen2 : (rootedSLPMap f P2).eval.length = P2.eval.length := by simp [rootedSLPMap_eval]
    have hm_get : forall (P : RootedSLP Bool) (i : Nat) (hi : i < P.eval.length),
        (rootedSLPMap f P).eval[i]? = some (f P.eval[i]!) := fun P i hi => by
      rw [rootedSLPMap_eval, List.getElem?_map, List.getElem?_eq_getElem hi, getElem!_pos_local P.eval i hi]; rfl
    constructor
    . intro hc0
      have hc := (compSLPBin_iff_getElem! P1 P2).mp hc0; have hlen := hc.1; have hfor := hc.2
      refine And.intro (by rw [hlen1, hlen2, hlen]) (fun i hi => ?_)
      rw [hlen1] at hi; have hi2 : i < P2.eval.length := by rw [<- hlen]; exact hi
      rw [hm_get P1 i hi, hm_get P2 i hi2]; dsimp only
      have hrel := hfor i hi
      cases hb1 : P1.eval[i]! <;> cases hb2 : P2.eval[i]! <;> simp only [f]
      . exact hrefl a
      . exact hab
      . rw [hb1, hb2] at hrel; cases hrel
      . exact hrefl b
    . intro hc
      have hlen := hc.1; have hfor := hc.2
      have hlen0 : P1.eval.length = P2.eval.length := by rw [<- hlen1, <- hlen2, hlen]
      rw [compSLPBin_iff_getElem!]; refine And.intro hlen0 (fun i hi => ?_)
      have hi2 : i < P2.eval.length := by rw [<- hlen0]; exact hi
      have hrel := hfor i (by rw [hlen1]; exact hi); rw [hm_get P1 i hi, hm_get P2 i hi2] at hrel; dsimp only at hrel
      cases hb1 : P1.eval[i]! <;> cases hb2 : P2.eval[i]!
      . simp
      . simp
      . simp [f, hb1, hb2] at hrel; rw [hrel] at hba; cases hba
      . simp
  . intro heq P1 P2; constructor
    . intro hc; refine List.ext_getElem hc.1 (fun i hi1 hi2 => ?_)
      have hrel := hc.2 i hi1; rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hrel
      exact (heq _ _).mp hrel
    . intro heval; refine And.intro (by rw [heval]) (fun i hi => ?_)
      have hi2 : i < P2.eval.length := by rw [<- heval]; exact hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]; exact (heq _ _).mpr (by simp [heval])

/-- Partial-word alphabet `{a, b, ?}` (`Proposition 2`). -/
inductive PWMSym : Type where
  | a
  | b
  | qmark
  deriving DecidableEq, Repr, Inhabited

/-- Partial-word matching predicate `PartialWordMatch P1 P2`: equal-length `RootedSLP PWMSym`s
agreeing at every position modulo `?` wildcards. -/
def PartialWordMatch (P1 P2 : RootedSLP PWMSym) : Prop :=
  P1.eval.length = P2.eval.length /\
  forall i : Nat, i < P1.eval.length ->
    P1.eval[i]! = P2.eval[i]! \/ P1.eval[i]! = PWMSym.qmark \/ P2.eval[i]! = PWMSym.qmark

/-- **Proposition 2 (Compressed Partial-Word Matching):**
`CompSLPBin P1 P2` reduces in exact grammar size `(P1.size, P2.size)` to `PartialWordMatch`. -/
theorem proposition2_partialWordMatch_hard (P1 P2 : RootedSLP Bool) :
    let Q1 := rootedSLPMap (fun flag => if flag then PWMSym.a else PWMSym.qmark) P1
    let Q2 := rootedSLPMap (fun flag => if flag then PWMSym.qmark else PWMSym.b) P2
    Q1.size = P1.size /\ Q2.size = P2.size /\
    (CompSLPBin P1 P2 <-> PartialWordMatch Q1 Q2) := by
  set f1 : Bool -> PWMSym := fun flag => if flag then PWMSym.a else PWMSym.qmark
  set f2 : Bool -> PWMSym := fun flag => if flag then PWMSym.qmark else PWMSym.b
  refine And.intro (rootedSLPMap_size f1 P1) (And.intro (rootedSLPMap_size f2 P2) ?_)
  have hlen1 : (rootedSLPMap f1 P1).eval.length = P1.eval.length := by simp [rootedSLPMap_eval]
  have hlen2 : (rootedSLPMap f2 P2).eval.length = P2.eval.length := by simp [rootedSLPMap_eval]
  have hbit : forall {b : Type} [Inhabited b] (g : Bool -> b) (P : RootedSLP Bool) i,
      i < P.eval.length -> (rootedSLPMap g P).eval[i]! = g P.eval[i]! := by
    intro b _ g P i hi
    have hlenP : (rootedSLPMap g P).eval.length = P.eval.length := by simp [rootedSLPMap_eval]
    rw [getElem!_pos_local (rootedSLPMap g P).eval i (by rw [hlenP]; exact hi),
      getElem!_pos_local P.eval i hi]
    simp only [rootedSLPMap_eval, List.getElem_map]
  constructor
  . intro hc0
    have hc := (compSLPBin_iff_getElem! P1 P2).mp hc0; have hlen := hc.1; have hfor := hc.2
    unfold PartialWordMatch
    refine And.intro (by rw [hlen1, hlen2, hlen]) (fun i hi => ?_)
    rw [hlen1] at hi
    have hi2 : i < P2.eval.length := by rw [<- hlen]; exact hi
    rw [hbit f1 P1 i hi, hbit f2 P2 i hi2]; have hrel := hfor i hi
    cases hb1 : P1.eval[i]! <;> cases hb2 : P2.eval[i]! <;> simp only [f1, f2]
    . exact Or.inr (Or.inl rfl)
    . exact Or.inl rfl
    . rw [hb1, hb2] at hrel; cases hrel
    . exact Or.inr (Or.inr rfl)
  . intro hc
    unfold PartialWordMatch at hc
    have hlen := hc.1; have hfor := hc.2
    have hlen0 : P1.eval.length = P2.eval.length := by rw [<- hlen1, <- hlen2, hlen]
    rw [compSLPBin_iff_getElem!]; refine And.intro hlen0 (fun i hi => ?_)
    have hi2 : i < P2.eval.length := by rw [<- hlen0]; exact hi
    have hrel := hfor i (by rw [hlen1]; exact hi); rw [hbit f1 P1 i hi, hbit f2 P2 i hi2] at hrel
    cases hb1 : P1.eval[i]! <;> cases hb2 : P2.eval[i]!
    . simp
    . simp
    . simp [f1, f2, hb1, hb2] at hrel
    . simp

/-- **Theorem 5 (Part 1, `CompSLPBin` -> `UDPDA-Inclusion`, `[ChistikovM14-E5]`):**
Given equal-length `P1, P2 : RootedSLP Bool`, compiling `(P_i, [false])` via `lemma2_ip_to_udpda`
yields two deterministic unary PDAs `A1`, `A2` of linear size `<= 54 * P_i.size + 63` such that
`A1.LangSubset A2 <-> CompSLPBin P1 P2`, and non-inclusion witnesses lie in `L(A1) \ L(A2)`. -/
theorem theorem5_udpda_inclusion_hard (P1 P2 : RootedSLP Bool)
    (hlen : P1.eval.length = P2.eval.length) :
    Exists (fun Q1 : Type => Exists (fun (_ : Fintype Q1) => Exists (fun (_ : DecidableEq Q1) =>
    Exists (fun A1 : UnaryPDA Q1 (Option Bool) =>
    Exists (fun Q2 : Type => Exists (fun (_ : Fintype Q2) => Exists (fun (_ : DecidableEq Q2) =>
    Exists (fun A2 : UnaryPDA Q2 (Option Bool) =>
      IsUDPDA A1 /\ IsUDPDA A2 /\
      pdaSize A1 <= 54 * P1.size + 63 /\
      pdaSize A2 <= 54 * P2.size + 63 /\
      (A1.LangSubset A2 <-> CompSLPBin P1 P2) /\
      (Not (A1.LangSubset A2) <->
        Exists (fun n : Nat => A1.Accepts n /\ Not (A2.Accepts n))))))))))) := by
  let ip1 : IndicatorPair := { pref := P1, loop := unitBoolRootedSLP false }
  let ip2 : IndicatorPair := { pref := P2, loop := unitBoolRootedSLP false }
  cases lemma2_ip_to_udpda ip1 with | intro Q1 hQ1 => cases hQ1 with | intro fQ1 hfQ1 =>
  cases hfQ1 with | intro dQ1 hdQ1 => cases hdQ1 with | intro A1 h1 =>
  cases lemma2_ip_to_udpda ip2 with | intro Q2 hQ2 => cases hQ2 with | intro fQ2 hfQ2 =>
  cases hfQ2 with | intro dQ2 hdQ2 => cases hdQ2 with | intro A2 h2 =>
  have hdet1 := h1.1; have hsz1 := h1.2.1; have hacc1 := h1.2.2
  have hdet2 := h2.1; have hsz2 := h2.2.1; have hacc2 := h2.2.2
  have hchar : forall (P : RootedSLP Bool) (n : Nat),
      ({ pref := P, loop := unitBoolRootedSLP false } : IndicatorPair).Accepts n <->
      (n < P.eval.length /\ P.eval[n]! = true) := by
    intro P n; unfold IndicatorPair.Accepts IndicatorPair.charAt
    have hpe : (unitBoolRootedSLP false).eval = [false] := rfl
    change (if n < P.eval.length then P.eval[n]!
      else (unitBoolRootedSLP false).eval[(n - P.eval.length) % (unitBoolRootedSLP false).eval.length]!) = true <->
      n < P.eval.length /\ P.eval[n]! = true
    by_cases hn : n < P.eval.length
    . simp only [hn, ite_true]; exact Iff.intro (fun h => And.intro trivial h) (fun h => h.2)
    . simp only [hn, ite_false, hpe, List.length_singleton, Nat.mod_one]
      exact Iff.intro (fun hf => by cases hf) (fun h => False.elim h.1)
  have hsub : A1.LangSubset A2 <-> CompSLPBin P1 P2 := by
    rw [compSLPBin_iff_getElem!]; constructor
    . intro hlang; refine And.intro hlen (fun n hn => ?_)
      cases hb1 : P1.eval[n]! with
      | false => simp
      | true =>
        have ha2 : A2.Accepts n := hlang n ((hacc1 n).mpr ((hchar P1 n).mpr (And.intro hn hb1)))
        simp [((hchar P2 n).mp ((hacc2 n).mp ha2)).2]
    . intro hcomp n ha1
      have hc1 := (hchar P1 n).mp ((hacc1 n).mp ha1)
      have hn2 : n < P2.eval.length := by rw [<- hlen]; exact hc1.1
      have hrel := hcomp.2 n hc1.1; rw [hc1.2] at hrel
      cases hb2 : P2.eval[n]! with
      | false => rw [hb2] at hrel; cases hrel
      | true => exact (hacc2 n).mpr ((hchar P2 n).mpr (And.intro hn2 hb2))
  have hwit : Not (A1.LangSubset A2) <-> Exists (fun n : Nat => A1.Accepts n /\ Not (A2.Accepts n)) := by
    constructor
    . intro hnot; apply Classical.byContradiction; intro hno; apply hnot; intro n ha1
      apply Classical.byContradiction; intro ha2; exact hno (Exists.intro n (And.intro ha1 ha2))
    . intro hex hsub0; cases hex with | intro n hn => exact hn.2 (hsub0 n hn.1)
  have hip1_sz : ip1.size = P1.size + 1 := rfl; have hip2_sz : ip2.size = P2.size + 1 := rfl
  exact Exists.intro Q1 (Exists.intro fQ1 (Exists.intro dQ1 (Exists.intro A1
    (Exists.intro Q2 (Exists.intro fQ2 (Exists.intro dQ2 (Exists.intro A2
      (And.intro hdet1 (And.intro hdet2 (And.intro (by omega) (And.intro (by omega) (And.intro hsub hwit))))))))))))

/-- **Theorem 5 (Part 2, Exponential Small-Witness Bound for `UDPDA` Non-Inclusion,
`[ChistikovM14-E5]`):** If `L(A1) \ L(A2)` is non-empty for deterministic unary PDAs `A1, A2`,
there exists a witness `n < 2 ^ (384 * (pdaSize A1 + pdaSize A2) + 442)` in `L(A1) \ L(A2)`. -/
theorem theorem5_udpda_inclusion_small_witness {Q1 G1 Q2 G2 : Type}
    [Fintype Q1] [DecidableEq Q1] [Fintype G1] [DecidableEq G1]
    [Fintype Q2] [DecidableEq Q2] [Fintype G2] [DecidableEq G2]
    (A1 : UnaryPDA Q1 G1) (hdet1 : IsUDPDA A1)
    (A2 : UnaryPDA Q2 G2) (hdet2 : IsUDPDA A2)
    (hnot : Not (A1.LangSubset A2)) :
    Exists (fun n : Nat =>
      n < 2 ^ (384 * (pdaSize A1 + pdaSize A2) + 442) /\
      A1.Accepts n /\ Not (A2.Accepts n)) := by
  cases theorem1_part1_udpda_to_ip A1 hdet1 with
  | intro ip1 hres1 =>
    cases theorem1_part1_udpda_to_ip A2 hdet2 with
    | intro ip2 hres2 =>
      have hsz1 := hres1.1; have hacc1 := hres1.2; have hsz2 := hres2.1; have hacc2 := hres2.2
      have hdiff : Exists (fun n : Nat => A1.Accepts n /\ Not (A2.Accepts n)) := by
        apply Classical.byContradiction
        intro hno; apply hnot; intro n ha1; apply Classical.byContradiction; intro ha2
        exact hno (Exists.intro n (And.intro ha1 ha2))
      cases hdiff with
      | intro n0 hn0 =>
        have ha1 := hn0.1; have ha2 := hn0.2; set P1 := ip1.pref.eval.length; set L1 := ip1.loop.eval.length
        set P2 := ip2.pref.eval.length; set L2 := ip2.loop.eval.length
        have hL1_pos : 1 <= L1 := ip1.loop.length_pos; have hL2_pos : 1 <= L2 := ip2.loop.length_pos
        have hK_pos : 1 <= L1 * L2 := Nat.mul_pos hL1_pos hL2_pos; set M := max P1 P2; set K := L1 * L2
        have hn_wit : Exists (fun n : Nat => n < M + K /\ A1.Accepts n /\ Not (A2.Accepts n)) := by
          by_cases hlt : n0 < M + K
          . exact Exists.intro n0 (And.intro hlt (And.intro ha1 ha2))
          . have hge : M <= n0 := by omega
            set n' := M + (n0 - M) % K
            have hn'_lt : n' < M + K := by have hmod := Nat.mod_lt (n0 - M) hK_pos; omega
            have hchar_eq : forall (ip : IndicatorPair) (hP : ip.pref.eval.length <= M)
                (hdvd : Dvd.dvd ip.loop.eval.length K),
                ip.charAt n' = ip.charAt n0 := by
              intro ip hP hdvd
              have hP_n0 : Not (n0 < ip.pref.eval.length) := by omega
              have hP_n' : Not (n' < ip.pref.eval.length) := by omega
              unfold IndicatorPair.charAt
              simp only [hP_n0, hP_n', ite_false]
              have hsub1 : n' - ip.pref.eval.length = (M - ip.pref.eval.length) + (n0 - M) % K := by omega
              have hsub2 : n0 - ip.pref.eval.length = (M - ip.pref.eval.length) + (n0 - M) := by omega
              rw [hsub1, hsub2, Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, <- Nat.add_mod]
            have hc1 : ip1.charAt n' = ip1.charAt n0 :=
              hchar_eq ip1 (Nat.le_max_left P1 P2) (dvd_mul_right L1 L2)
            have hc2 : ip2.charAt n' = ip2.charAt n0 :=
              hchar_eq ip2 (Nat.le_max_right P1 P2) (dvd_mul_left L2 L1)
            have ha1' : A1.Accepts n' := by
              have h0 := (hacc1 n0).mpr ha1
              have h1 : ip1.Accepts n' := by
                unfold IndicatorPair.Accepts at h0; unfold IndicatorPair.Accepts
                rw [hc1]; exact h0
              exact (hacc1 n').mp h1
            have ha2' : Not (A2.Accepts n') := by
              intro ha; apply ha2; have h0 := (hacc2 n').mpr ha
              have h1 : ip2.Accepts n0 := by
                unfold IndicatorPair.Accepts at h0; unfold IndicatorPair.Accepts
                rw [<- hc2]; exact h0
              exact (hacc2 n0).mp h1
            exact Exists.intro n' (And.intro hn'_lt (And.intro ha1' ha2'))
        cases hn_wit with
        | intro n hn_pair =>
          have hn_lt := hn_pair.1; have hn1 := hn_pair.2.1; have hn2 := hn_pair.2.2
          have hP1_bd : P1 <= 2 ^ ip1.pref.root := by
            change (ip1.pref.slp.evalVar ip1.pref.root).length <= _; rw [ip1.pref.slp.evalVar_length_eq_varLen]
            exact ip1.pref.slp.varLen_le_two_pow_idx ip1.pref.root_lt
          have hL1_bd : L1 <= 2 ^ ip1.loop.root := by
            change (ip1.loop.slp.evalVar ip1.loop.root).length <= _; rw [ip1.loop.slp.evalVar_length_eq_varLen]
            exact ip1.loop.slp.varLen_le_two_pow_idx ip1.loop.root_lt
          have hP2_bd : P2 <= 2 ^ ip2.pref.root := by
            change (ip2.pref.slp.evalVar ip2.pref.root).length <= _; rw [ip2.pref.slp.evalVar_length_eq_varLen]
            exact ip2.pref.slp.varLen_le_two_pow_idx ip2.pref.root_lt
          have hL2_bd : L2 <= 2 ^ ip2.loop.root := by
            change (ip2.loop.slp.evalVar ip2.loop.root).length <= _; rw [ip2.loop.slp.evalVar_length_eq_varLen]
            exact ip2.loop.slp.varLen_le_two_pow_idx ip2.loop.root_lt
          have hip_bd : forall (ip : IndicatorPair) (E : Nat), ip.size <= E ->
              ip.pref.root <= E /\ ip.loop.root <= E := by
            intro ip E hE; have hrp : ip.pref.root < ip.pref.size := ip.pref.root_lt
            have hrl : ip.loop.root < ip.loop.size := ip.loop.root_lt
            have hsz : ip.size = ip.pref.size + ip.loop.size := rfl; exact And.intro (by omega) (by omega)
          set E1 := 384 * pdaSize A1 + 220; set E2 := 384 * pdaSize A2 + 220
          have hb1 := hip_bd ip1 E1 hsz1; have hb2 := hip_bd ip2 E2 hsz2
          have hpow_le : forall a b : Nat, a <= b -> 2 ^ a <= 2 ^ b :=
            fun a b hab => Nat.pow_le_pow_right (by decide : 0 < 2) hab
          have hM_bd : M <= 2 ^ (E1 + E2) := Nat.max_le.mpr (And.intro
            (Nat.le_trans hP1_bd (hpow_le _ (E1 + E2) (by omega)))
            (Nat.le_trans hP2_bd (hpow_le _ (E1 + E2) (by omega))))
          have hK_bd : K <= 2 ^ (E1 + E2) := by
            have h3 := Nat.mul_le_mul (Nat.le_trans hL1_bd (hpow_le _ E1 hb1.2))
              (Nat.le_trans hL2_bd (hpow_le _ E2 hb2.2))
            rwa [<- Nat.pow_add] at h3
          have htot : M + K <= 2 ^ (384 * (pdaSize A1 + pdaSize A2) + 441) := by
            have hexp : 384 * (pdaSize A1 + pdaSize A2) + 441 = (E1 + E2) + 1 := by dsimp only [E1, E2]; omega
            rw [hexp, Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add hM_bd hK_bd
          have hstrict : 2 ^ (384 * (pdaSize A1 + pdaSize A2) + 441) <
              2 ^ (384 * (pdaSize A1 + pdaSize A2) + 442) :=
            Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
          exact Exists.intro n (And.intro (by omega) (And.intro hn1 hn2))

/-! ## Section 5: Integer Expressions, Unary CFG, and Nondeterministic PDA Universality -/

/-- Integer expressions over `{const, add, union, double, iter}` (Section 6 of Chistikov and
Majumdar 2014). -/
inductive IntExpr : Type where
  | const : Nat -> IntExpr
  | add : IntExpr -> IntExpr -> IntExpr
  | union : IntExpr -> IntExpr -> IntExpr
  | double : IntExpr -> IntExpr
  | iter : IntExpr -> IntExpr
  deriving DecidableEq, Repr

/-- Descriptional binary size of an `IntExpr`, charging `Nat.log 2 k + 1` for binary constants
`const k` and `1` per operator node. -/
def IntExpr.size : IntExpr -> Nat
  | .const k => Nat.log 2 k + 1
  | .add e1 e2 => e1.size + e2.size + 1
  | .union e1 e2 => e1.size + e2.size + 1
  | .double e => e.size + 1
  | .iter e => e.size + 1

/-- Kleene-sum closure of a predicate `S : Nat -> Prop`: finite sums of elements in `S`. -/
def IntExpr.KleeneClosure (S : Nat -> Prop) (n : Nat) : Prop :=
  Exists (fun xs : List Nat => (forall x : Nat, Membership.mem xs x -> S x) /\ n = xs.sum)

/-- Standard Kleene-star semantics of an `IntExpr` matching CFG production `N' -> eps | N N'`. -/
def IntExpr.evalSet : IntExpr -> Nat -> Prop
  | .const k, n => n = k
  | .add e1 e2, n => Exists (fun s1 => Exists (fun s2 => e1.evalSet s1 /\ e2.evalSet s2 /\ n = s1 + s2))
  | .union e1 e2, n => e1.evalSet n \/ e2.evalSet n
  | .double e, n => Exists (fun s1 => Exists (fun s2 => e.evalSet s1 /\ e.evalSet s2 /\ n = s1 + s2))
  | .iter e, n => IntExpr.KleeneClosure e.evalSet n

/-- Literal scalar-iteration semantics `{ k * s | s in S(E) }` (`[ChistikovM14-E4]`). -/
def IntExpr.evalSetScalar : IntExpr -> Nat -> Prop
  | .const k, n => n = k
  | .add e1 e2, n => Exists (fun s1 => Exists (fun s2 => e1.evalSetScalar s1 /\ e2.evalSetScalar s2 /\ n = s1 + s2))
  | .union e1 e2, n => e1.evalSetScalar n \/ e2.evalSetScalar n
  | .double e, n => Exists (fun s1 => Exists (fun s2 => e.evalSetScalar s1 /\ e.evalSetScalar s2 /\ n = s1 + s2))
  | .iter e, n => Exists (fun k : Nat => Exists (fun s : Nat => e.evalSetScalar s /\ n = k * s))

/-- Predicate checking that every `.iter` operator in `E` is applied only to a constant `.const c`. -/
def IntExpr.ConstIterOnly : IntExpr -> Bool
  | .const _ => true
  | .add e1 e2 => e1.ConstIterOnly && e2.ConstIterOnly
  | .union e1 e2 => e1.ConstIterOnly && e2.ConstIterOnly
  | .double e => e.ConstIterOnly
  | .iter (.const _) => true
  | .iter _ => false

private theorem kleeneClosure_const_iff (c n : Nat) :
    IntExpr.KleeneClosure (fun x => x = c) n <-> Exists (fun k : Nat => n = k * c) := by
  constructor
  . intro h
    cases h with | intro xs hxs =>
    have hsum : forall l : List Nat, (forall x, Membership.mem l x -> x = c) ->
        l.sum = l.length * c := by
      intro l hl
      induction l with
      | nil => simp
      | cons y ys ih =>
        have hy : y = c := hl y List.mem_cons_self
        have hys : ys.sum = ys.length * c := ih (fun x hx => hl x (List.mem_cons_of_mem y hx))
        simp only [List.sum_cons, List.length_cons, hy, hys]; ring
    rw [hxs.2, hsum xs hxs.1]; exact Exists.intro xs.length rfl
  . intro h
    have hsum_rep : forall m : Nat, (List.replicate m c).sum = m * c := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [List.replicate_succ, List.sum_cons, ihm, Nat.succ_mul, Nat.add_comm]
    cases h with | intro k hk =>
    refine Exists.intro (List.replicate k c) (And.intro ?_ ?_)
    . intro x hx; exact List.eq_of_mem_replicate hx
    . rw [hk, hsum_rep k]

/-- On `ConstIterOnly` expressions (which cover all expressions produced by `Lemma 5`), Kleene
iteration `evalSet` and scalar iteration `evalSetScalar` coincide everywhere. -/
theorem intExpr_evalSet_eq_scalar_of_constIterOnly (E : IntExpr) (hc : E.ConstIterOnly = true) :
    forall n : Nat, E.evalSet n <-> E.evalSetScalar n := by
  induction E with
  | const k => intro n; exact Iff.rfl
  | add e1 e2 ih1 ih2 =>
    intro n; simp only [IntExpr.ConstIterOnly, Bool.and_eq_true] at hc; constructor
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih1 hc.1 s1).mp hs2.1) (And.intro ((ih2 hc.2 s2).mp hs2.2.1) hs2.2.2)))
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih1 hc.1 s1).mpr hs2.1) (And.intro ((ih2 hc.2 s2).mpr hs2.2.1) hs2.2.2)))
  | union e1 e2 ih1 ih2 =>
    intro n; simp only [IntExpr.ConstIterOnly, Bool.and_eq_true] at hc; exact Iff.or (ih1 hc.1 n) (ih2 hc.2 n)
  | double e ih =>
    intro n; dsimp only [IntExpr.ConstIterOnly] at hc; dsimp only [IntExpr.evalSet, IntExpr.evalSetScalar]
    constructor
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih hc s1).mp hs2.1) (And.intro ((ih hc s2).mp hs2.2.1) hs2.2.2)))
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih hc s1).mpr hs2.1) (And.intro ((ih hc s2).mpr hs2.2.1) hs2.2.2)))
  | iter e _ =>
    intro n
    cases e with
    | const c =>
      dsimp only [IntExpr.evalSet, IntExpr.evalSetScalar]; rw [kleeneClosure_const_iff c n]; constructor
      . intro h; cases h with | intro k hk => exact Exists.intro k (Exists.intro c (And.intro rfl hk))
      . intro h
        cases h with | intro k hk => cases hk with | intro s hs =>
        rw [hs.1] at hs; exact Exists.intro k hs.2
    | add _ _ => simp [IntExpr.ConstIterOnly] at hc
    | union _ _ => simp [IntExpr.ConstIterOnly] at hc
    | double _ => simp [IntExpr.ConstIterOnly] at hc
    | iter _ => simp [IntExpr.ConstIterOnly] at hc

/-- Universality predicate for `IntExpr`: `E.evalSet n` holds for all `n : Nat`. -/
def IntExpr.IsUniversal (E : IntExpr) : Prop :=
  forall n : Nat, E.evalSet n

/-- An instance `(u, v, target)` of `GenSubsetSum` (`forall y in {0,1}^m, exists x in {0,1}^n`). -/
structure GenSubsetSumInstance where
  -- Quantified existential weights `u`.
  u : List Nat
  -- Quantified universal weights `v`.
  v : List Nat
  -- Target sum `t`.
  target : Nat
  deriving DecidableEq, Repr

/-- Decision predicate for `GenSubsetSum`. -/
def GenSubsetSumHolds (inst : GenSubsetSumInstance) : Prop :=
  forall y : List Bool, y.length = inst.v.length ->
    Exists (fun x : List Bool =>
      x.length = inst.u.length /\ innerProd x inst.u + innerProd y inst.v = inst.target)

/-- Compact binary-doubling `IntExpr` generating `[0, m]`. -/
def intRangeZero : Nat -> IntExpr
  | 0 => IntExpr.const 0
  | 1 => IntExpr.union (IntExpr.const 0) (IntExpr.const 1)
  | m + 2 =>
    IntExpr.add (IntExpr.double (intRangeZero ((m + 2) / 2)))
      (IntExpr.union (IntExpr.const 0) (IntExpr.const ((m + 2) % 2)))
termination_by m => m
decreasing_by omega

private theorem intRangeZero_evalSet (m r : Nat) : (intRangeZero m).evalSet r <-> r <= m := by
  induction m using Nat.strong_induction_on generalizing r with
  | h m ih =>
    cases m with
    | zero =>
      rw [intRangeZero]; dsimp only [IntExpr.evalSet]; exact Iff.intro (fun hr => by omega) (fun hr => by omega)
    | succ m1 =>
      cases m1 with
      | zero =>
        rw [intRangeZero]; dsimp only [IntExpr.evalSet]; constructor
        . intro h; cases h with | inl h0 => omega | inr h1 => omega
        . intro hr
          by_cases hr0 : r = 0
          . exact Or.inl hr0
          . exact Or.inr (by omega)
      | succ m2 =>
        set n := m2 + 2
        have hhalf : n / 2 < n := by omega
        have ihh := ih (n / 2) hhalf; rw [intRangeZero]; dsimp only [IntExpr.evalSet]; constructor
        . intro h
          cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
          cases hs2.1 with | intro a ha => cases ha with | intro b hb =>
          have ha_le : a <= n / 2 := (ihh a).mp hb.1; have hb_le : b <= n / 2 := (ihh b).mp hb.2.1
          cases hs2.2.1 with
          | inl hc0 => omega
          | inr hc1 => omega
        . intro hr
          by_cases hodd : n % 2 = 1 /\ r = n
          . refine Exists.intro (n / 2 + n / 2) (Exists.intro 1 (And.intro ?_ (And.intro ?_ ?_)))
            . exact Exists.intro (n / 2) (Exists.intro (n / 2)
                (And.intro ((ihh _).mpr (le_refl _)) (And.intro ((ihh _).mpr (le_refl _)) rfl)))
            . exact Or.inr hodd.1.symm
            . omega
          . have hr2 : r <= n / 2 + n / 2 := by omega
            set a := min r (n / 2); set b := r - a
            refine Exists.intro (a + b) (Exists.intro 0 (And.intro ?_ (And.intro ?_ ?_)))
            . exact Exists.intro a (Exists.intro b
                (And.intro ((ihh a).mpr (Nat.min_le_right _ _))
                  (And.intro ((ihh b).mpr (by dsimp only [a, b]; omega)) rfl)))
            . exact Or.inl rfl
            . omega

private theorem intRangeZero_constIter (m : Nat) : (intRangeZero m).ConstIterOnly = true := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [intRangeZero]; rfl
    | succ m1 =>
      cases m1 with
      | zero => rw [intRangeZero]; rfl
      | succ m2 => rw [intRangeZero]; simp only [IntExpr.ConstIterOnly, ih ((m2 + 2) / 2) (by omega), Bool.and_self]

/-- Compact `IntExpr` representing the closed interval `[a, b]` (`[a, b] = a + [0, b - a]`). -/
def intRange (a b : Nat) : IntExpr :=
  IntExpr.add (IntExpr.const a) (intRangeZero (b - a))

private theorem intRange_evalSet {a b : Nat} (hab : a <= b) (r : Nat) :
    (intRange a b).evalSet r <-> a <= r /\ r <= b := by
  dsimp only [intRange, IntExpr.evalSet]; constructor
  . intro h
    cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
    have hs2_le := (intRangeZero_evalSet (b - a) s2).mp hs2.2.1; rw [hs2.1] at hs2; omega
  . intro hr
    refine Exists.intro a (Exists.intro (r - a) (And.intro rfl (And.intro ?_ (by omega))))
    exact (intRangeZero_evalSet (b - a) (r - a)).mpr (by omega)

/-- Repaired modulus `M := max (t + 2) (sum u + sum v + 1)` (`[ChistikovM14-E4]`). -/
def genSSModulo (inst : GenSubsetSumInstance) : Nat :=
  max (inst.target + 2) (inst.u.sum + inst.v.sum + 1)

/-- Repaired remainder-exclusion expression covering `{0, ..., M - 1} \ {t}`, omitting `[0, t - 1]`
when `t = 0` (`[ChistikovM14-E4]`). -/
def badRemExpr (M t : Nat) (_ht : t + 2 <= M) : IntExpr :=
  if t = 0 then intRange 1 (M - 1)
  else IntExpr.union (intRange 0 (t - 1)) (intRange (t + 1) (M - 1))

private theorem badRemExpr_evalSet (M t : Nat) (ht : t + 2 <= M) (r : Nat) :
    (badRemExpr M t ht).evalSet r <-> r < M /\ Not (r = t) := by
  dsimp only [badRemExpr]
  by_cases ht0 : t = 0
  . simp only [ht0, ite_true]; rw [intRange_evalSet (by omega)]; omega
  . simp only [ht0, ite_false]; dsimp only [IntExpr.evalSet]
    rw [intRange_evalSet (by omega), intRange_evalSet (by omega)]; omega

private theorem badRemExpr_constIter (M t : Nat) (ht : t + 2 <= M) :
    (badRemExpr M t ht).ConstIterOnly = true := by
  dsimp only [badRemExpr]
  by_cases ht0 : t = 0
  . simp [ht0, intRange, IntExpr.ConstIterOnly, intRangeZero_constIter]
  . simp [ht0, intRange, IntExpr.ConstIterOnly, intRangeZero_constIter]

/-- Little-endian binary integer value starting at place weight `p`. -/
def bitsValFrom (p : Nat) : List Bool -> Nat
  | [] => 0
  | b :: ys => (if b then p else 0) + bitsValFrom (2 * p) ys

private theorem bitsValFrom_mul (p c : Nat) (ys : List Bool) :
    bitsValFrom (c * p) ys = c * bitsValFrom p ys := by
  induction ys generalizing p with
  | nil => simp [bitsValFrom]
  | cons b bs ih =>
    simp only [bitsValFrom]
    have hmul : 2 * (c * p) = c * (2 * p) := by ring
    rw [hmul, ih (2 * p)]
    cases b with
    | false => simp
    | true => simp; ring

private theorem bitsValFrom_lt (y : List Bool) : bitsValFrom 1 y < 2 ^ y.length := by
  induction y with
  | nil => simp [bitsValFrom]
  | cons b bs ih =>
    simp only [bitsValFrom, List.length_cons, Nat.pow_succ]
    have h2 : bitsValFrom 2 bs = 2 * bitsValFrom 1 bs := by simpa using bitsValFrom_mul 1 2 bs
    rw [h2]
    cases b with
    | false => simp; omega
    | true => simp; omega

/-- Little-endian `m`-bit representation of a natural number `k`. -/
def natToBits : Nat -> Nat -> List Bool
  | 0, _ => []
  | m + 1, k => decide (k % 2 = 1) :: natToBits m (k / 2)

private theorem natToBits_length (m k : Nat) : (natToBits m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [natToBits, ih]

private theorem bitsValFrom_natToBits (m k : Nat) (hk : k < 2 ^ m) :
    bitsValFrom 1 (natToBits m k) = k := by
  induction m generalizing k with
  | zero => simp only [Nat.pow_zero] at hk; simp [natToBits, bitsValFrom]; omega
  | succ m ih =>
    have hk2 : k / 2 < 2 ^ m := by rw [Nat.pow_succ] at hk; omega
    have hih := ih (k / 2) hk2; simp only [natToBits, bitsValFrom]
    have h2 : bitsValFrom 2 (natToBits m (k / 2)) = 2 * bitsValFrom 1 (natToBits m (k / 2)) := by
      simpa using bitsValFrom_mul 1 2 (natToBits m (k / 2))
    rw [h2, hih]
    by_cases hmod : k % 2 = 1
    . simp [hmod]; omega
    . have hmod0 : k % 2 = 0 := by omega
      simp [hmod0]; omega

private def sumVExpr (M : Nat) : List Nat -> Nat -> IntExpr
  | [], _ => IntExpr.const 0
  | v0 :: vs, p => IntExpr.add (IntExpr.union (IntExpr.const 0) (IntExpr.const (p * M + v0)))
      (sumVExpr M vs (2 * p))

private def sumUExpr : List Nat -> IntExpr
  | [] => IntExpr.const 0
  | u0 :: us => IntExpr.add (IntExpr.union (IntExpr.const 0) (IntExpr.const u0)) (sumUExpr us)

private theorem sumVExpr_evalSet (M : Nat) (vs : List Nat) (p s : Nat) :
    (sumVExpr M vs p).evalSet s <->
    Exists (fun y : List Bool => y.length = vs.length /\ s = M * bitsValFrom p y + innerProd y vs) := by
  induction vs generalizing p s with
  | nil =>
    dsimp only [sumVExpr, IntExpr.evalSet]; constructor
    . intro hs; exact Exists.intro [] (And.intro rfl (by simp [bitsValFrom, innerProd, hs]))
    . intro hy
      cases hy with | intro y hy0 =>
      cases y with
      | nil => simp [bitsValFrom, innerProd] at hy0; exact hy0
      | cons _ _ => simp at hy0
  | cons v0 rest ih =>
    dsimp only [sumVExpr, IntExpr.evalSet]; constructor
    . intro h
      cases h with | intro a ha => cases ha with | intro b hb =>
      cases (ih (2 * p) b).mp hb.2.1 with | intro ys hys =>
      cases hb.1 with
      | inl ha0 =>
        refine Exists.intro (false :: ys) (And.intro (by simp [hys.1]) ?_)
        simp [bitsValFrom, innerProd, hys.2, hb.2.2, ha0]
      | inr ha1 =>
        refine Exists.intro (true :: ys) (And.intro (by simp [hys.1]) ?_)
        simp only [bitsValFrom, innerProd, ite_true, hys.2, hb.2.2, ha1]; ring
    . intro hy
      cases hy with | intro y hy0 =>
      cases y with
      | nil => simp at hy0
      | cons b0 ys =>
        have hlen : ys.length = rest.length := by simpa using hy0.1
        have hs_rest := (ih (2 * p) (M * bitsValFrom (2 * p) ys + innerProd ys rest)).mpr
          (Exists.intro ys (And.intro hlen rfl))
        cases b0
        . refine Exists.intro 0 (Exists.intro (M * bitsValFrom (2 * p) ys + innerProd ys rest)
            (And.intro (Or.inl rfl) (And.intro hs_rest ?_)))
          simp [bitsValFrom, innerProd] at hy0; rw [Nat.zero_add]; exact hy0.2
        . refine Exists.intro (p * M + v0)
            (Exists.intro (M * bitsValFrom (2 * p) ys + innerProd ys rest)
              (And.intro (Or.inr rfl) (And.intro hs_rest ?_)))
          simp only [bitsValFrom, innerProd, ite_true] at hy0; rw [hy0.2]; ring

private theorem sumUExpr_evalSet (us : List Nat) (s : Nat) :
    (sumUExpr us).evalSet s <->
    Exists (fun x : List Bool => x.length = us.length /\ s = innerProd x us) := by
  induction us generalizing s with
  | nil =>
    dsimp only [sumUExpr, IntExpr.evalSet]; constructor
    . intro hs; exact Exists.intro [] (And.intro rfl (by simp [innerProd, hs]))
    . intro hx
      cases hx with | intro x hx0 =>
      cases x with
      | nil => simp [innerProd] at hx0; exact hx0
      | cons _ _ => simp at hx0
  | cons u0 rest ih =>
    dsimp only [sumUExpr, IntExpr.evalSet]; constructor
    . intro h
      cases h with | intro a ha => cases ha with | intro b hb =>
      cases (ih b).mp hb.2.1 with | intro xs hxs =>
      cases hb.1 with
      | inl ha0 =>
        refine Exists.intro (false :: xs) (And.intro (by simp [hxs.1]) ?_)
        simp [innerProd, hxs.2, hb.2.2, ha0]
      | inr ha1 =>
        refine Exists.intro (true :: xs) (And.intro (by simp [hxs.1]) ?_)
        simp [innerProd, hxs.2, hb.2.2, ha1]
    . intro hx
      cases hx with | intro x hx0 =>
      cases x with
      | nil => simp at hx0
      | cons b0 xs =>
        have hlen : xs.length = rest.length := by simpa using hx0.1
        have hs_rest := (ih (innerProd xs rest)).mpr (Exists.intro xs (And.intro hlen rfl))
        cases b0
        . refine Exists.intro 0 (Exists.intro (innerProd xs rest)
            (And.intro (Or.inl rfl) (And.intro hs_rest ?_)))
          simp [innerProd] at hx0; rw [Nat.zero_add]; exact hx0.2
        . refine Exists.intro u0 (Exists.intro (innerProd xs rest)
            (And.intro (Or.inr rfl) (And.intro hs_rest ?_)))
          simp [innerProd] at hx0; exact hx0.2

private theorem sumVExpr_constIter (M : Nat) (vs : List Nat) (p : Nat) :
    (sumVExpr M vs p).ConstIterOnly = true := by
  induction vs generalizing p with
  | nil => rfl
  | cons _ rest ih => simp [sumVExpr, IntExpr.ConstIterOnly, ih (2 * p)]

private theorem sumUExpr_constIter (us : List Nat) : (sumUExpr us).ConstIterOnly = true := by
  induction us with
  | nil => rfl
  | cons _ rest ih => simp [sumUExpr, IntExpr.ConstIterOnly, ih]

private theorem div_rem_unique {q1 r1 q2 r2 M : Nat} (heq : q1 * M + r1 = q2 * M + r2)
    (hr1 : r1 < M) (hr2 : r2 < M) : q1 = q2 /\ r1 = r2 := by
  have h1 : (q1 * M + r1) / M = q1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr1, Nat.zero_add]
  have h2 : (q2 * M + r2) / M = q2 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr2, Nat.zero_add]
  have hq : q1 = q2 := by rw [<- h1, <- h2, heq]
  exact And.intro hq (by rw [hq] at heq; omega)

/-- Repaired polynomial-size `IntExpr` reduction of `GenSubsetSum` (`Lemma 5`, `[ChistikovM14-E4]`). -/
def genSSExpr (inst : GenSubsetSumInstance) : IntExpr :=
  let M := genSSModulo inst; have hM : inst.target + 2 <= M := le_max_left _ _
  let eHi := IntExpr.add (IntExpr.const (2 ^ inst.v.length * M)) (IntExpr.iter (IntExpr.const 1))
  let eRem := IntExpr.add (IntExpr.iter (IntExpr.const M)) (badRemExpr M inst.target hM)
  let eE'' := IntExpr.add (sumVExpr M inst.v 1) (sumUExpr inst.u)
  IntExpr.union (IntExpr.union eHi eRem) eE''

/-- `genSSExpr` uses `.iter` strictly on constants (`1` and `M`). -/
theorem genSSExpr_constIterOnly (inst : GenSubsetSumInstance) :
    (genSSExpr inst).ConstIterOnly = true := by
  unfold genSSExpr
  simp only [IntExpr.ConstIterOnly, Bool.true_and, Bool.and_true, Bool.and_eq_true]
  exact And.intro (badRemExpr_constIter _ _ _) (And.intro (sumVExpr_constIter _ _ _) (sumUExpr_constIter _))

/-- **Lemma 5 (`GenSubsetSum` -> `IntExpr-Universality`, `[ChistikovM14-E4]`):**
`genSSExpr inst` is universal (under both Kleene and scalar `iter` semantics) iff
`GenSubsetSumHolds inst` holds. -/
theorem lemma5_genSubsetSum_to_intExpr_univ (inst : GenSubsetSumInstance) :
    ((genSSExpr inst).IsUniversal <-> GenSubsetSumHolds inst) /\
    ((forall n : Nat, (genSSExpr inst).evalSetScalar n) <-> GenSubsetSumHolds inst) := by
  set M := genSSModulo inst; have hMt : inst.target + 2 <= M := le_max_left _ _
  have hMsum : inst.u.sum + inst.v.sum + 1 <= M := le_max_right _ _
  have hM_pos : 0 < M := by omega
  have hE1 : forall n : Nat,
      (IntExpr.add (IntExpr.const (2 ^ inst.v.length * M)) (IntExpr.iter (IntExpr.const 1))).evalSet n <->
      2 ^ inst.v.length * M <= n := by
    intro n; dsimp only [IntExpr.evalSet]; simp only [kleeneClosure_const_iff]; constructor
    . intro h; cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 => omega
    . intro hle
      refine Exists.intro (2 ^ inst.v.length * M)
        (Exists.intro (n - 2 ^ inst.v.length * M) (And.intro rfl (And.intro ?_ (by omega))))
      exact Exists.intro (n - 2 ^ inst.v.length * M) (by ring)
  have hE2 : forall n : Nat,
      (IntExpr.add (IntExpr.iter (IntExpr.const M)) (badRemExpr M inst.target hMt)).evalSet n <->
      Not (n % M = inst.target) := by
    intro n; dsimp only [IntExpr.evalSet]; constructor
    . intro h; cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      cases (kleeneClosure_const_iff M s1).mp hs2.1 with | intro k hk_eq =>
      have hr := (badRemExpr_evalSet M inst.target hMt s2).mp hs2.2.1
      rw [hs2.2.2, hk_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1]; exact hr.2
    . intro hne
      refine Exists.intro ((n / M) * M) (Exists.intro (n % M)
        (And.intro ((kleeneClosure_const_iff M _).mpr (Exists.intro (n / M) rfl))
          (And.intro ((badRemExpr_evalSet M inst.target hMt _).mpr (And.intro (Nat.mod_lt n hM_pos) hne)) ?_)))
      rw [Nat.mul_comm (n / M) M]; exact (Nat.div_add_mod n M).symm
  have hE3 : forall n : Nat,
      (IntExpr.add (sumVExpr M inst.v 1) (sumUExpr inst.u)).evalSet n <->
      Exists (fun y : List Bool => Exists (fun x : List Bool =>
        y.length = inst.v.length /\ x.length = inst.u.length /\
        n = bitsValFrom 1 y * M + (innerProd x inst.u + innerProd y inst.v))) := by
    intro n; dsimp only [IntExpr.evalSet]; simp only [sumVExpr_evalSet, sumUExpr_evalSet]; constructor
    . intro h; cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      cases hs2.1 with | intro y hy => cases hs2.2.1 with | intro x hx =>
      exact Exists.intro y (Exists.intro x (And.intro hy.1 (And.intro hx.1 (by rw [hs2.2.2, hy.2, hx.2]; ring))))
    . intro h; cases h with | intro y hy => cases hy with | intro x hx =>
      exact Exists.intro (M * bitsValFrom 1 y + innerProd y inst.v) (Exists.intro (innerProd x inst.u)
        (And.intro (Exists.intro y (And.intro hx.1 rfl))
          (And.intro (Exists.intro x (And.intro hx.2.1 rfl)) (by rw [hx.2.2]; ring))))
  have hmain : (genSSExpr inst).IsUniversal <-> GenSubsetSumHolds inst := by
    constructor
    . intro huniv y hy
      have hk_lt : bitsValFrom 1 y < 2 ^ inst.v.length := by rw [<- hy]; exact bitsValFrom_lt y
      set n := bitsValFrom 1 y * M + inst.target
      have hn_lt : n < 2 ^ inst.v.length * M := by
        have h1 : (bitsValFrom 1 y + 1) * M <= 2 ^ inst.v.length * M := Nat.mul_le_mul_right M hk_lt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hn_mod : n % M = inst.target := by
        dsimp only [n]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hev := huniv n; change (IntExpr.union (IntExpr.union _ _) _).evalSet n at hev
      dsimp only [IntExpr.evalSet] at hev
      cases hev with
      | inl hE' => cases hE' with
        | inl h1 => exact False.elim (Nat.not_le_of_gt hn_lt ((hE1 n).mp h1))
        | inr h2 => exact False.elim ((hE2 n).mp h2 hn_mod)
      | inr hE'' =>
        cases (hE3 n).mp hE'' with | intro y' hy' => cases hy' with | intro x hx =>
        have hbound1 : inst.target < M := by omega
        have hbound2 : innerProd x inst.u + innerProd y' inst.v < M := by
          have h1 := innerProd_le_sum x inst.u; have h2 := innerProd_le_sum y' inst.v; omega
        have huniq := div_rem_unique hx.2.2 hbound1 hbound2
        have hbits : y' = y := by
          have aux_inj : forall m (l1 l2 : List Bool), l1.length = m -> l2.length = m ->
              bitsValFrom 1 l1 = bitsValFrom 1 l2 -> l1 = l2 := by
            intro m; induction m with
            | zero => intro l1 l2 hl1 hl2 _; cases l1 <;> cases l2 <;> simp_all
            | succ m ih =>
              intro l1 l2 hl1 hl2 heq
              cases l1 with | nil => simp at hl1 | cons b1 t1 =>
              cases l2 with | nil => simp at hl2 | cons b2 t2 =>
              simp only [bitsValFrom] at heq
              have h21 : bitsValFrom 2 t1 = 2 * bitsValFrom 1 t1 := by simpa using bitsValFrom_mul 1 2 t1
              have h22 : bitsValFrom 2 t2 = 2 * bitsValFrom 1 t2 := by simpa using bitsValFrom_mul 1 2 t2
              rw [h21, h22] at heq
              have hb_eq : b1 = b2 := by cases b1 <;> cases b2 <;> simp at heq <;> first | rfl | omega
              subst hb_eq
              have ht_eq : bitsValFrom 1 t1 = bitsValFrom 1 t2 := by cases b1 <;> simp at heq <;> omega
              congr 1; exact ih t1 t2 (by simpa using hl1) (by simpa using hl2) ht_eq
          exact aux_inj inst.v.length y' y hx.1 hy huniq.1.symm
        subst hbits; exact Exists.intro x (And.intro hx.2.1 huniq.2.symm)
    . intro hgss n
      change (IntExpr.union (IntExpr.union _ _) _).evalSet n; dsimp only [IntExpr.evalSet]
      by_cases hhi : 2 ^ inst.v.length * M <= n
      . exact Or.inl (Or.inl ((hE1 n).mpr hhi))
      . by_cases hrem : Not (n % M = inst.target)
        . exact Or.inl (Or.inr ((hE2 n).mpr hrem))
        . have hrem_eq : n % M = inst.target := Classical.byContradiction hrem
          have hk_lt : n / M < 2 ^ inst.v.length := by
            have hlt : n < 2 ^ inst.v.length * M := Nat.lt_of_not_le hhi
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
          set y := natToBits inst.v.length (n / M); have hy_len : y.length = inst.v.length := natToBits_length _ _
          cases hgss y hy_len with | intro x hx =>
          refine Or.inr ((hE3 n).mpr (Exists.intro y (Exists.intro x
            (And.intro hy_len (And.intro hx.1 ?_)))))
          rw [bitsValFrom_natToBits _ _ hk_lt, hx.2, <- hrem_eq, Nat.mul_comm (n / M) M]
          exact (Nat.div_add_mod n M).symm
  refine And.intro hmain ?_
  have heq := intExpr_evalSet_eq_scalar_of_constIterOnly (genSSExpr inst) (genSSExpr_constIterOnly inst)
  exact Iff.trans (forall_congr' (fun n => Iff.symm (heq n))) hmain

private def binaryConstExpr : Nat -> IntExpr
  | 0 => IntExpr.const 0
  | 1 => IntExpr.const 1
  | k + 2 =>
    let half := IntExpr.double (binaryConstExpr ((k + 2) / 2))
    if (k + 2) % 2 = 0 then half else IntExpr.add half (IntExpr.const 1)
termination_by k => k
decreasing_by omega

private theorem binaryConstExpr_spec (k : Nat) :
    (binaryConstExpr k).size <= 4 * (Nat.log 2 k + 1) /\
    forall n : Nat, (binaryConstExpr k).evalSet n <-> n = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [binaryConstExpr, IntExpr.size, IntExpr.evalSet]
    | succ k1 =>
      cases k1 with
      | zero => simp [binaryConstExpr, IntExpr.size, IntExpr.evalSet]
      | succ k2 =>
        set m := k2 + 2; have hih := ih (m / 2) (by omega)
        have hlog : Nat.log 2 (m / 2) + 1 = Nat.log 2 m := by
          rw [Nat.log_div_base (b := 2) (n := m)]
          exact Nat.sub_add_cancel (by
            have := Nat.log_mono_right (b := 2) (show 2 <= m from by omega)
            have h2 : Nat.log 2 2 = 1 := by decide
            omega)
        have hih_sz : (binaryConstExpr ((k2 + 2) / 2)).size <= 4 * (Nat.log 2 ((k2 + 2) / 2) + 1) := hih.1
        have hlog' : Nat.log 2 ((k2 + 2) / 2) + 1 = Nat.log 2 (k2 + 2) := hlog
        have hlog1 : Nat.log 2 1 = 0 := by decide
        rw [binaryConstExpr]
        by_cases hmod : (k2 + 2) % 2 = 0
        . simp only [hmod, ite_true]
          refine And.intro (by dsimp only [IntExpr.size, m]; omega) (fun n => ?_)
          dsimp only [IntExpr.evalSet]; constructor
          . intro h
            cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
            rw [(hih.2 s1).mp hs2.1, (hih.2 s2).mp hs2.2.1] at hs2; omega
          . intro hn
            exact Exists.intro (m / 2) (Exists.intro (m / 2)
              (And.intro ((hih.2 _).mpr rfl) (And.intro ((hih.2 _).mpr rfl) (by omega))))
        . simp only [hmod, ite_false]
          refine And.intro (by dsimp only [IntExpr.size, m]; omega) (fun n => ?_)
          dsimp only [IntExpr.evalSet]; constructor
          . intro h
            cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
            cases hs2.1 with | intro a ha => cases ha with | intro b hb =>
            rw [(hih.2 a).mp hb.1, (hih.2 b).mp hb.2.1] at hb; have hs2_eq : s2 = 1 := hs2.2.1; omega
          . intro hn
            refine Exists.intro (m / 2 + m / 2) (Exists.intro 1 (And.intro ?_ (And.intro rfl (by omega))))
            exact Exists.intro (m / 2) (Exists.intro (m / 2)
              (And.intro ((hih.2 _).mpr rfl) (And.intro ((hih.2 _).mpr rfl) rfl)))

private def lowerConsts : IntExpr -> IntExpr
  | .const k => binaryConstExpr k
  | .add e1 e2 => .add (lowerConsts e1) (lowerConsts e2)
  | .union e1 e2 => .union (lowerConsts e1) (lowerConsts e2)
  | .double e => .double (lowerConsts e)
  | .iter e => .iter (lowerConsts e)

private def HasSmallConsts : IntExpr -> Prop
  | .const k => k <= 1
  | .add e1 e2 => HasSmallConsts e1 /\ HasSmallConsts e2
  | .union e1 e2 => HasSmallConsts e1 /\ HasSmallConsts e2
  | .double e => HasSmallConsts e
  | .iter e => HasSmallConsts e

private theorem binaryConstExpr_small (k : Nat) : HasSmallConsts (binaryConstExpr k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [binaryConstExpr, HasSmallConsts]
    | succ k1 =>
      cases k1 with
      | zero => simp [binaryConstExpr, HasSmallConsts]
      | succ k2 =>
        rw [binaryConstExpr]; have hih := ih ((k2 + 1 + 1) / 2) (by omega)
        by_cases hm : (k2 + 1 + 1) % 2 = 0
        . simp only [hm, ite_true, HasSmallConsts]; exact hih
        . simp only [hm, ite_false, HasSmallConsts]; exact And.intro hih (by decide)

private theorem lowerConsts_spec (E : IntExpr) :
    HasSmallConsts (lowerConsts E) /\
    (lowerConsts E).size <= 4 * E.size /\
    forall n : Nat, (lowerConsts E).evalSet n <-> E.evalSet n := by
  induction E with
  | const k => have hb := binaryConstExpr_spec k; exact And.intro (binaryConstExpr_small k) (And.intro hb.1 hb.2)
  | add e1 e2 ih1 ih2 =>
    refine And.intro (And.intro ih1.1 ih2.1)
      (And.intro (by dsimp only [lowerConsts, IntExpr.size]; omega) (fun n => ?_))
    dsimp only [lowerConsts, IntExpr.evalSet]; constructor
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih1.2.2 s1).mp hs2.1) (And.intro ((ih2.2.2 s2).mp hs2.2.1) hs2.2.2)))
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih1.2.2 s1).mpr hs2.1) (And.intro ((ih2.2.2 s2).mpr hs2.2.1) hs2.2.2)))
  | union e1 e2 ih1 ih2 =>
    refine And.intro (And.intro ih1.1 ih2.1)
      (And.intro (by dsimp only [lowerConsts, IntExpr.size]; omega) (fun n => ?_))
    dsimp only [lowerConsts, IntExpr.evalSet]; exact Iff.or (ih1.2.2 n) (ih2.2.2 n)
  | double e ih =>
    refine And.intro ih.1 (And.intro (by dsimp only [lowerConsts, IntExpr.size]; omega) (fun n => ?_))
    dsimp only [lowerConsts, IntExpr.evalSet]; constructor
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih.2.2 s1).mp hs2.1) (And.intro ((ih.2.2 s2).mp hs2.2.1) hs2.2.2)))
    . intro h
      cases h with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
      exact Exists.intro s1 (Exists.intro s2
        (And.intro ((ih.2.2 s1).mpr hs2.1) (And.intro ((ih.2.2 s2).mpr hs2.2.1) hs2.2.2)))
  | iter e ih =>
    refine And.intro ih.1 (And.intro (by dsimp only [lowerConsts, IntExpr.size]; omega) (fun n => ?_))
    dsimp only [lowerConsts, IntExpr.evalSet, IntExpr.KleeneClosure]; constructor
    . intro h
      cases h with | intro xs hxs =>
      exact Exists.intro xs (And.intro (fun x hx => (ih.2.2 x).mp (hxs.1 x hx)) hxs.2)
    . intro h
      cases h with | intro xs hxs =>
      exact Exists.intro xs (And.intro (fun x hx => (ih.2.2 x).mpr (hxs.1 x hx)) hxs.2)

private structure CFGBuilder where
  nextId : Nat
  rules : List (Prod Nat (List (CS63DyckAndCFGCore.Symbol Unit Nat)))

private def SymListBounded (n : Nat) (alpha : List (CS63DyckAndCFGCore.Symbol Unit Nat)) : Prop :=
  forall s, Membership.mem alpha s ->
    match s with
    | Sum.inl () => True
    | Sum.inr q => q < n

private def CFGBuilder.Bounded (B : CFGBuilder) : Prop :=
  forall p rhs, Membership.mem B.rules (p, rhs) ->
    p < B.nextId /\ rhs.length <= 2 /\ SymListBounded B.nextId rhs

private def CFGBuilder.Extends (B1 B2 : CFGBuilder) : Prop :=
  B1.nextId <= B2.nextId /\
  (forall r, Membership.mem B1.rules r -> Membership.mem B2.rules r) /\
  (forall p rhs, Membership.mem B2.rules (p, rhs) -> p < B1.nextId -> Membership.mem B1.rules (p, rhs))

private theorem CFGBuilder.Extends.refl (B : CFGBuilder) : B.Extends B :=
  And.intro (le_refl _) (And.intro (fun _ h => h) (fun _ _ h _ => h))

private theorem CFGBuilder.Extends.trans {B1 B2 B3 : CFGBuilder}
    (h12 : B1.Extends B2) (h23 : B2.Extends B3) : B1.Extends B3 :=
  And.intro (le_trans h12.1 h23.1)
    (And.intro (fun r h => h23.2.1 r (h12.2.1 r h))
      (fun p rhs hp hlt => h12.2.2 p rhs (h23.2.2 p rhs hp (lt_of_lt_of_le hlt h12.1)) hlt))

private def CFGBuilder.toNatCFG (B : CFGBuilder) (entry : Nat) : CS63CFG Unit Nat where
  start := entry
  rules := B.rules

private theorem cfgBuilder_gen_stable {B1 B2 : CFGBuilder} {s1 s2 : Nat}
    (hB1 : B1.Bounded) (hExt : B1.Extends B2) :
    forall {alpha : List (CS63DyckAndCFGCore.Symbol Unit Nat)} {w : List Unit},
      SymListBounded B1.nextId alpha ->
      (Gen (B2.toNatCFG s2) alpha w <-> Gen (B1.toNatCFG s1) alpha w) := by
  have hfwd : forall {alpha : List (CS63DyckAndCFGCore.Symbol Unit Nat)} {w : List Unit},
      Gen (B2.toNatCFG s2) alpha w -> SymListBounded B1.nextId alpha -> Gen (B1.toNatCFG s1) alpha w := by
    intro alpha w hgen
    induction hgen with
    | nil => intro _; exact Gen.nil
    | cons_term _ ih => intro hbd; exact Gen.cons_term (ih (fun s hs => hbd s (List.mem_cons_of_mem _ hs)))
    | @cons_nonterm A rhs rest w1 w2 hr _ _ ih1 ih2 =>
      intro hbd; have hAlt : A < B1.nextId := hbd (Sum.inr A) List.mem_cons_self
      have hr1 : Membership.mem (B1.toNatCFG s1).rules (A, rhs) := hExt.2.2 A rhs hr hAlt
      have hrhs : SymListBounded B1.nextId rhs := (hB1 A rhs hr1).2.2
      have hrest : SymListBounded B1.nextId rest := fun s hs => hbd s (List.mem_cons_of_mem _ hs)
      exact Gen.cons_nonterm hr1 (ih1 hrhs) (ih2 hrest)
  have hbwd : forall {alpha : List (CS63DyckAndCFGCore.Symbol Unit Nat)} {w : List Unit},
      Gen (B1.toNatCFG s1) alpha w -> Gen (B2.toNatCFG s2) alpha w := by
    intro alpha w hgen
    induction hgen with
    | nil => exact Gen.nil
    | cons_term _ ih => exact Gen.cons_term ih
    | cons_nonterm hr _ _ ih1 ih2 => exact Gen.cons_nonterm (hExt.2.1 _ hr) ih1 ih2
  intro alpha w hbd; exact Iff.intro (fun h => hfwd h hbd) hbwd

private theorem cfgBuilder_push_spec (B : CFGBuilder) (hB : B.Bounded)
    (extra : List (Prod Nat (List (CS63DyckAndCFGCore.Symbol Unit Nat))))
    (hex : forall p rhs, Membership.mem extra (p, rhs) ->
      p = B.nextId /\ rhs.length <= 2 /\ SymListBounded (B.nextId + 1) rhs) :
    let B' : CFGBuilder := { nextId := B.nextId + 1, rules := extra ++ B.rules }
    B.Extends B' /\ B'.Bounded := by
  refine And.intro (And.intro (Nat.le_succ _) (And.intro (fun r hr => List.mem_append_right _ hr) ?_)) ?_
  . intro p rhs hp hlt
    cases List.mem_append.mp hp with
    | inl hm => have hp_eq := (hex p rhs hm).1; omega
    | inr hm => exact hm
  . intro p rhs hp
    cases List.mem_append.mp hp with
    | inl hm =>
      have hx := hex p rhs hm
      have hplt : p < B.nextId + 1 := by rw [hx.1]; exact Nat.lt_succ_self _
      exact And.intro hplt (And.intro hx.2.1 hx.2.2)
    | inr hm =>
      have hb := hB p rhs hm; refine And.intro (Nat.lt_succ_of_lt hb.1) (And.intro hb.2.1 (fun s hs => ?_))
      have h2 := hb.2.2 s hs
      cases s with
      | inl _ => trivial
      | inr q => exact Nat.lt_succ_of_lt h2

private theorem cfgBuilder_pushSum_spec (B : CFGBuilder) (hB : B.Bounded)
    {s1 s2 : Nat} (hs1 : s1 < B.nextId) (hs2 : s2 < B.nextId) {P1 P2 : Nat -> Prop}
    (h1 : forall u : List Unit, Gen (B.toNatCFG s1) [Sum.inr s1] u <-> P1 u.length)
    (h2 : forall u : List Unit, Gen (B.toNatCFG s2) [Sum.inr s2] u <-> P2 u.length) :
    let B' : CFGBuilder := { nextId := B.nextId + 1, rules := [(B.nextId, [Sum.inr s1, Sum.inr s2])] ++ B.rules }
    B.Extends B' /\ B'.Bounded /\
    forall w : List Unit, Gen (B'.toNatCFG B.nextId) [Sum.inr B.nextId] w <->
      Exists (fun n1 => Exists (fun n2 => P1 n1 /\ P2 n2 /\ w.length = n1 + n2)) := by
  have hp := cfgBuilder_push_spec B hB [(B.nextId, [Sum.inr s1, Sum.inr s2])] (fun p rhs hm => by
    cases List.mem_singleton.mp hm
    refine And.intro rfl (And.intro (by simp) (fun s hs => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    cases hs with | inl h => subst h; exact Nat.lt_succ_of_lt hs1 | inr h => subst h; exact Nat.lt_succ_of_lt hs2)
  set B' : CFGBuilder := { nextId := B.nextId + 1, rules := [(B.nextId, [Sum.inr s1, Sum.inr s2])] ++ B.rules }
  refine And.intro hp.1 (And.intro hp.2 (fun w => ?_))
  have hg1 := fun u => Iff.trans (cfgBuilder_gen_stable hB hp.1 (s1 := s1) (s2 := B.nextId)
    (fun s hs => by cases List.mem_singleton.mp hs; exact hs1) (w := u)) (h1 u)
  have hg2 := fun u => Iff.trans (cfgBuilder_gen_stable hB hp.1 (s1 := s2) (s2 := B.nextId)
    (fun s hs => by cases List.mem_singleton.mp hs; exact hs2) (w := u)) (h2 u)
  change Generates (B'.toNatCFG B.nextId) B.nextId w <-> _; rw [generates_iff_exists_rule]; constructor
  . intro h; cases h with | intro rhs hr =>
    cases List.mem_append.mp hr.1 with
    | inl hm =>
      cases List.mem_singleton.mp hm
      have hcat := gen_append_iff.mp (by
        simpa [List.singleton_append] using hr.2 : Gen (B'.toNatCFG B.nextId) ([Sum.inr s1] ++ [Sum.inr s2]) w)
      cases hcat with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
      exact Exists.intro w1.length (Exists.intro w2.length
        (And.intro ((hg1 w1).mp hw2.2.1) (And.intro ((hg2 w2).mp hw2.2.2) (by rw [hw2.1, List.length_append]))))
    | inr hm => exact False.elim (Nat.lt_irrefl _ (hB _ rhs hm).1)
  . intro hev; cases hev with | intro n1 hn1 => cases hn1 with | intro n2 hn2 =>
    refine Exists.intro [Sum.inr s1, Sum.inr s2] (And.intro (List.mem_append_left _ (List.mem_singleton.mpr rfl)) ?_)
    have g1 := (hg1 (List.replicate n1 ())).mpr (by simpa using hn2.1)
    have g2 := (hg2 (List.replicate n2 ())).mpr (by simpa using hn2.2.1)
    have hweq : w = List.replicate n1 () ++ List.replicate n2 () := by
      rw [<- List.replicate_add, <- hn2.2.2]; exact List.eq_replicate_iff.mpr (And.intro rfl (fun _ _ => rfl))
    rw [hweq]; simpa [List.singleton_append] using gen_append g1 g2

private def compileSmallExpr (E : IntExpr) (B : CFGBuilder) : Prod CFGBuilder Nat :=
  match E with
  | .const 0 => ({ nextId := B.nextId + 1, rules := [(B.nextId, [])] ++ B.rules }, B.nextId)
  | .const _ => ({ nextId := B.nextId + 1, rules := [(B.nextId, [Sum.inl ()])] ++ B.rules }, B.nextId)
  | .add e1 e2 =>
    let r1 := compileSmallExpr e1 B; let r2 := compileSmallExpr e2 r1.1
    ({ nextId := r2.1.nextId + 1, rules := [(r2.1.nextId, [Sum.inr r1.2, Sum.inr r2.2])] ++ r2.1.rules }, r2.1.nextId)
  | .union e1 e2 =>
    let r1 := compileSmallExpr e1 B; let r2 := compileSmallExpr e2 r1.1
    ({ nextId := r2.1.nextId + 1
       rules := [(r2.1.nextId, [Sum.inr r1.2]), (r2.1.nextId, [Sum.inr r2.2])] ++ r2.1.rules }, r2.1.nextId)
  | .double e =>
    let r1 := compileSmallExpr e B
    ({ nextId := r1.1.nextId + 1, rules := [(r1.1.nextId, [Sum.inr r1.2, Sum.inr r1.2])] ++ r1.1.rules }, r1.1.nextId)
  | .iter e =>
    let r1 := compileSmallExpr e B; let rid := r1.1.nextId
    ({ nextId := rid + 1, rules := [(rid, []), (rid, [Sum.inr r1.2, Sum.inr rid])] ++ r1.1.rules }, rid)

private theorem compileSmallExpr_spec (E : IntExpr) (hsm : HasSmallConsts E)
    (B : CFGBuilder) (hB : B.Bounded) :
    let res := compileSmallExpr E B
    B.Extends res.1 /\ res.1.Bounded /\ res.2 < res.1.nextId /\ res.1.nextId <= B.nextId + E.size /\
    forall w : List Unit, Gen (res.1.toNatCFG res.2) [Sum.inr res.2] w <-> E.evalSet w.length := by
  induction E generalizing B with
  | const k =>
    cases k with
    | zero =>
      have hp := cfgBuilder_push_spec B hB [(B.nextId, [])] (fun p rhs hm => by
        cases List.mem_singleton.mp hm; exact And.intro rfl (And.intro (by simp) (fun _ hs => by simp at hs)))
      refine And.intro hp.1 (And.intro hp.2 (And.intro (by simp [compileSmallExpr])
        (And.intro (by simp [compileSmallExpr, IntExpr.size]) (fun w => ?_))))
      change Generates ((compileSmallExpr (IntExpr.const 0) B).1.toNatCFG B.nextId) B.nextId w <-> _
      rw [generates_iff_exists_rule]; constructor
      . intro h; cases h with | intro rhs hr =>
        cases List.mem_append.mp hr.1 with
        | inl hm =>
          cases List.mem_singleton.mp hm
          have hw := (gen_nil_iff (G := (compileSmallExpr (IntExpr.const 0) B).1.toNatCFG B.nextId)).mp hr.2
          subst hw; rfl
        | inr hm => exact False.elim (Nat.lt_irrefl _ (hB _ rhs hm).1)
      . intro hw; have hw0 : w = [] := List.length_eq_zero_iff.mp hw; subst hw0
        exact Exists.intro [] (And.intro (List.mem_append_left _ (List.mem_singleton.mpr rfl)) Gen.nil)
    | succ k1 =>
      have hk1 : k1 = 0 := by simp [HasSmallConsts] at hsm; omega
      subst hk1
      have hp := cfgBuilder_push_spec B hB [(B.nextId, [Sum.inl ()])] (fun p rhs hm => by
        cases List.mem_singleton.mp hm
        exact And.intro rfl (And.intro (by simp) (fun s hs => by cases List.mem_singleton.mp hs; trivial)))
      refine And.intro hp.1 (And.intro hp.2 (And.intro (by simp [compileSmallExpr])
        (And.intro (by simp [compileSmallExpr, IntExpr.size]) (fun w => ?_))))
      change Generates ((compileSmallExpr (IntExpr.const 1) B).1.toNatCFG B.nextId) B.nextId w <-> _
      rw [generates_iff_exists_rule]; constructor
      . intro h; cases h with | intro rhs hr =>
        cases List.mem_append.mp hr.1 with
        | inl hm =>
          cases List.mem_singleton.mp hm
          have hw := (gen_singleton_term_iff
            (G := (compileSmallExpr (IntExpr.const 1) B).1.toNatCFG B.nextId)).mp hr.2; subst hw; rfl
        | inr hm => exact False.elim (Nat.lt_irrefl _ (hB _ rhs hm).1)
      . intro hw; have hlen : w.length = 1 := hw
        have hweq : w = [()] := List.eq_replicate_iff.mpr (And.intro hlen (fun _ _ => rfl)); subst hweq
        exact Exists.intro [Sum.inl ()]
          (And.intro (List.mem_append_left _ (List.mem_singleton.mpr rfl)) (Gen.cons_term Gen.nil))
  | add e1 e2 ih1 ih2 =>
    have hc1 := ih1 hsm.1 B hB; set r1 := compileSmallExpr e1 B; have hc2 := ih2 hsm.2 r1.1 hc1.2.1
    set r2 := compileSmallExpr e2 r1.1; have h1_lt : r1.2 < r2.1.nextId := Nat.lt_of_lt_of_le hc1.2.2.1 hc2.1.1
    have hg1 := fun u => Iff.trans (cfgBuilder_gen_stable hc1.2.1 hc2.1 (s1 := r1.2) (s2 := r1.2)
      (fun s hs => by cases List.mem_singleton.mp hs; exact hc1.2.2.1) (w := u)) (hc1.2.2.2.2 u)
    have hps := cfgBuilder_pushSum_spec r2.1 hc2.2.1 h1_lt hc2.2.2.1 hg1 hc2.2.2.2.2
    refine And.intro (hc1.1.trans (hc2.1.trans hps.1)) (And.intro hps.2.1 (And.intro (Nat.lt_succ_self _)
      (And.intro ?_ hps.2.2)))
    change r2.1.nextId + 1 <= B.nextId + (e1.size + e2.size + 1); have := hc1.2.2.2.1; have := hc2.2.2.2.1; omega
  | union e1 e2 ih1 ih2 =>
    have hc1 := ih1 hsm.1 B hB; set r1 := compileSmallExpr e1 B; have hc2 := ih2 hsm.2 r1.1 hc1.2.1
    set r2 := compileSmallExpr e2 r1.1; have h1_lt : r1.2 < r2.1.nextId := Nat.lt_of_lt_of_le hc1.2.2.1 hc2.1.1
    have hp := cfgBuilder_push_spec r2.1 hc2.2.1 [(r2.1.nextId, [Sum.inr r1.2]), (r2.1.nextId, [Sum.inr r2.2])]
      (fun p rhs hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        cases hm with
        | inl h0 =>
          injection h0 with hp0 hr0; subst hp0; subst hr0
          refine And.intro rfl (And.intro (by simp) (fun s hs => by
            cases List.mem_singleton.mp hs; exact Nat.lt_succ_of_lt h1_lt))
        | inr h1 =>
          injection h1 with hp1 hr1; subst hp1; subst hr1
          refine And.intro rfl (And.intro (by simp) (fun s hs => by
            cases List.mem_singleton.mp hs; exact Nat.lt_succ_of_lt hc2.2.2.1)))
    refine And.intro (hc1.1.trans (hc2.1.trans hp.1))
      (And.intro hp.2 (And.intro (Nat.lt_succ_self _) (And.intro ?_ (fun w => ?_))))
    . change r2.1.nextId + 1 <= B.nextId + (e1.size + e2.size + 1); have := hc1.2.2.2.1; have := hc2.2.2.2.1; omega
    have hg1 := fun u => Iff.trans (cfgBuilder_gen_stable hc1.2.1 (hc2.1.trans hp.1) (s1 := r1.2)
      (s2 := r2.1.nextId) (fun s hs => by cases List.mem_singleton.mp hs; exact hc1.2.2.1) (w := u)) (hc1.2.2.2.2 u)
    have hg2 := fun u => Iff.trans (cfgBuilder_gen_stable hc2.2.1 hp.1 (s1 := r2.2)
      (s2 := r2.1.nextId) (fun s hs => by cases List.mem_singleton.mp hs; exact hc2.2.2.1) (w := u)) (hc2.2.2.2.2 u)
    change Generates _ _ w <-> _; rw [generates_iff_exists_rule]; constructor
    . intro h; cases h with | intro rhs hr =>
      cases List.mem_append.mp hr.1 with
      | inl hm =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        cases hm with
        | inl h0 => injection h0 with _ hreq; subst hreq; exact Or.inl ((hg1 w).mp hr.2)
        | inr h1 => injection h1 with _ hreq; subst hreq; exact Or.inr ((hg2 w).mp hr.2)
      | inr hm => exact False.elim (Nat.lt_irrefl _ (hc2.2.1 _ rhs hm).1)
    . intro hev; cases hev with
      | inl h1 =>
        exact Exists.intro [Sum.inr r1.2] (And.intro (List.mem_append_left _ List.mem_cons_self) ((hg1 w).mpr h1))
      | inr h2 =>
        exact Exists.intro [Sum.inr r2.2]
          (And.intro (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) ((hg2 w).mpr h2))
  | double e ih =>
    have hc1 := ih hsm B hB; set r1 := compileSmallExpr e B
    have hps := cfgBuilder_pushSum_spec r1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.1 hc1.2.2.2.2 hc1.2.2.2.2
    refine And.intro (hc1.1.trans hps.1) (And.intro hps.2.1 (And.intro (Nat.lt_succ_self _) (And.intro ?_ hps.2.2)))
    change r1.1.nextId + 1 <= B.nextId + (e.size + 1); have := hc1.2.2.2.1; omega
  | iter e ih =>
    have hc1 := ih hsm B hB; set r1 := compileSmallExpr e B; set rid := r1.1.nextId
    have hp := cfgBuilder_push_spec r1.1 hc1.2.1
      [(rid, []), (rid, [Sum.inr r1.2, Sum.inr rid])]
      (fun p rhs hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        cases hm with
        | inl h0 =>
          injection h0 with hp0 hr0; subst hp0; subst hr0
          exact And.intro rfl (And.intro (by simp) (fun _ hs => by simp at hs))
        | inr h1 =>
          injection h1 with hp1 hr1; subst hp1; subst hr1
          refine And.intro rfl (And.intro (by simp) (fun s hs => ?_))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          cases hs with
          | inl ha => subst ha; exact Nat.lt_succ_of_lt hc1.2.2.1
          | inr hb => subst hb; exact Nat.lt_succ_self rid)
    set B2 : CFGBuilder :=
      { nextId := rid + 1
        rules := [(rid, []), (rid, [Sum.inr r1.2, Sum.inr rid])] ++ r1.1.rules }
    refine And.intro (hc1.1.trans hp.1) (And.intro hp.2 (And.intro (Nat.lt_succ_self _) (And.intro ?_ (fun w => ?_))))
    . change rid + 1 <= B.nextId + (e.size + 1); have := hc1.2.2.2.1; omega
    have hg1 := fun u => Iff.trans (cfgBuilder_gen_stable hc1.2.1 hp.1 (s1 := r1.2)
      (s2 := rid) (fun s hs => by cases List.mem_singleton.mp hs; exact hc1.2.2.1) (w := u)) (hc1.2.2.2.2 u)
    constructor
    . intro hgen
      have aux : forall alpha u, Gen (B2.toNatCFG rid) alpha u ->
          (alpha = [Sum.inr rid] -> IntExpr.KleeneClosure e.evalSet u.length) /\
          (alpha = [Sum.inr r1.2, Sum.inr rid] -> IntExpr.KleeneClosure e.evalSet u.length) := by
        intro alpha u hg; induction hg with
        | nil => constructor <;> intro h <;> cases h
        | cons_term _ => constructor <;> intro h <;> cases h
        | @cons_nonterm A rhs rest w1 w2 hr h1 h2 ih1 ih2 =>
          constructor
          . intro ha; injection ha with hA hrest
            have hA_eq : A = rid := Sum.inr.inj hA; subst hA_eq; subst hrest
            have hw2 : w2 = [] := (gen_nil_iff (G := B2.toNatCFG rid)).mp h2; subst hw2; rw [List.append_nil]
            cases List.mem_append.mp hr with
            | inl hm =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              cases hm with
              | inl h0 =>
                injection h0 with _ hr0; subst hr0
                have hw1 : w1 = [] := (gen_nil_iff (G := B2.toNatCFG rid)).mp h1; subst hw1
                exact Exists.intro [] (And.intro (fun _ hm => by simp at hm) rfl)
              | inr h1r => injection h1r with _ hr1; subst hr1; exact ih1.2 rfl
            | inr hm => exact False.elim (Nat.lt_irrefl _ (hc1.2.1 _ rhs hm).1)
          . intro ha; injection ha with hA hrest
            have hA_eq : A = r1.2 := Sum.inr.inj hA; subst hA_eq; subst hrest
            have hs1 : e.evalSet w1.length := (hg1 w1).mp (Generates.rule hr h1)
            cases ih2.1 rfl with | intro xs hxs =>
            exact Exists.intro (w1.length :: xs) (And.intro (fun x hx => by
              cases List.mem_cons.mp hx with | inl hx0 => rw [hx0]; exact hs1 | inr hx1 => exact hxs.1 x hx1)
              (by rw [List.length_append, List.sum_cons, hxs.2]))
      exact (aux [Sum.inr rid] w hgen).1 rfl
    . intro hk; cases hk with | intro xs hxs =>
      have aux_bwd : forall l : List Nat, (forall x, Membership.mem l x -> e.evalSet x) ->
          Gen (B2.toNatCFG rid) [Sum.inr rid] (List.replicate l.sum ()) := by
        intro l hl; induction l with
        | nil => exact Generates.rule (List.mem_append_left _ List.mem_cons_self) Gen.nil
        | cons y ys ihys =>
          have hy := (hg1 (List.replicate y ())).mpr (by simpa using hl y List.mem_cons_self)
          have hcat := gen_append hy (ihys (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
          rw [<- List.replicate_add] at hcat
          exact Generates.rule (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (by simpa [List.singleton_append, List.sum_cons] using hcat)
      have hweq : w = List.replicate xs.sum () := by
        rw [<- hxs.2]; exact List.eq_replicate_iff.mpr (And.intro rfl (fun _ _ => rfl))
      rw [hweq]; exact aux_bwd xs hxs.1

/-- Canonical bounded unary `CS63CFG` generated by compiling an `IntExpr`. -/
def intExprToCFG (E : IntExpr) :
    Subtype (fun N : Type =>
      Exists (fun (_ : Fintype N) => Exists (fun (_ : DecidableEq N) =>
      Exists (fun G : CS63CFG Unit N =>
        Fintype.card N <= 4 * E.size /\
        (forall p rhs, Membership.mem G.rules (p, rhs) -> rhs.length <= 2) /\
        (forall n : Nat, Membership.mem G.lang (List.replicate n ()) <-> E.evalSet n))))) :=
  let EL := lowerConsts E; have hEL := lowerConsts_spec E; let emptyB : CFGBuilder := { nextId := 0, rules := [] }
  have hEmpty : emptyB.Bounded := fun _ _ h => by simp [emptyB] at h
  have hcomp := compileSmallExpr_spec EL hEL.1 emptyB hEmpty; let B := (compileSmallExpr EL emptyB).1
  let entry := (compileSmallExpr EL emptyB).2; have hBd := hcomp.2.1; have hentry := hcomp.2.2.1
  have hsz := hcomp.2.2.2.1; have hgen := hcomp.2.2.2.2
  have hPos : 0 < B.nextId := Nat.lt_of_le_of_lt (Nat.zero_le _) hentry
  let liftFin (q : Nat) : Fin B.nextId :=
    if hq : q < B.nextId then Fin.mk q hq else Fin.mk 0 hPos
  let liftSym : CS63DyckAndCFGCore.Symbol Unit Nat -> CS63DyckAndCFGCore.Symbol Unit (Fin B.nextId)
    | Sum.inl () => Sum.inl ()
    | Sum.inr q => Sum.inr (liftFin q)
  let G : CS63CFG Unit (Fin B.nextId) :=
    { start := Fin.mk entry hentry
      rules := B.rules.map (fun r => (liftFin r.1, r.2.map liftSym)) }
  have hgen_iff : forall w : List Unit, Gen G [Sum.inr G.start] w <-> E.evalSet w.length := by
    intro w; rw [<- hEL.2.2 w.length, <- hgen w]
    have hmap_entry : ([Sum.inr entry] : List (CS63DyckAndCFGCore.Symbol Unit Nat)).map liftSym =
        [Sum.inr G.start] := by
      have hentry' : entry < B.nextId := hentry
      simp only [List.map_cons, List.map_nil, liftSym, liftFin, hentry', dite_true]; rfl
    constructor
    . intro hg
      have haux : forall (alphaF : List (CS63DyckAndCFGCore.Symbol Unit (Fin B.nextId))) (u : List Unit),
          Gen G alphaF u -> forall alpha0 : List (CS63DyckAndCFGCore.Symbol Unit Nat),
            SymListBounded B.nextId alpha0 -> alpha0.map liftSym = alphaF -> Gen (B.toNatCFG entry) alpha0 u := by
        intro alphaF u hg0; induction hg0 with
        | nil => intro alpha0 _ hm; cases alpha0 with | nil => exact Gen.nil | cons _ _ => cases hm
        | @cons_term a alphaF' u' _ ih =>
          intro alpha0 hbd0 hm; cases alpha0 with | nil => cases hm | cons s rs =>
          cases s with
          | inl _ =>
            injection hm with _ htl
            exact Gen.cons_term (ih rs (fun z hz => hbd0 z (List.mem_cons_of_mem _ hz)) htl)
          | inr _ => cases hm
        | @cons_nonterm A rhsF alphaF' w1 w2 hrF _ _ ih1 ih2 =>
          intro alpha0 hbd0 hm; cases alpha0 with | nil => cases hm | cons s rs =>
          cases s with
          | inl _ => cases hm
          | inr q =>
            have hq : q < B.nextId := hbd0 (Sum.inr q) List.mem_cons_self; injection hm with hqA htl
            cases List.mem_map.mp hrF with | intro r0 hr0 =>
            have hbd0_r := hBd r0.1 r0.2 hr0.1; have hr0lt : r0.1 < B.nextId := hbd0_r.1
            have hp0 : liftFin r0.1 = liftFin q := by rw [Sum.inr.inj hqA]; exact congrArg Prod.fst hr0.2
            have hp0_eq : r0.1 = q := by
              dsimp only [liftFin] at hp0; simp only [hr0lt, hq, dite_true] at hp0; injection hp0
            exact Gen.cons_nonterm (by rw [<- hp0_eq]; exact hr0.1) (ih1 r0.2 hbd0_r.2.2 (congrArg Prod.snd hr0.2))
              (ih2 rs (fun z hz => hbd0 z (List.mem_cons_of_mem _ hz)) htl)
      exact haux [Sum.inr G.start] w hg [Sum.inr entry] (fun s hs => by cases List.mem_singleton.mp hs; exact hentry)
        hmap_entry
    . intro hg
      have hbwd : forall alpha u, Gen (B.toNatCFG entry) alpha u -> Gen G (alpha.map liftSym) u := by
        intro alpha u hg0; induction hg0 with
        | nil => exact Gen.nil | cons_term _ ih => exact Gen.cons_term ih
        | @cons_nonterm A rhs rest w1 w2 hr _ _ ih1 ih2 =>
          have hrF : Membership.mem G.rules (liftFin A, rhs.map liftSym) :=
            List.mem_map.mpr (Exists.intro (A, rhs) (And.intro hr rfl))
          simpa only [List.map_cons, List.map_append, liftSym] using Gen.cons_nonterm hrF ih1 ih2
      rw [<- hmap_entry]; exact hbwd [Sum.inr entry] w hg
  have hSmall : forall p rhs, Membership.mem G.rules (p, rhs) -> rhs.length <= 2 := by
    intro p rhs hm; cases List.mem_map.mp hm with | intro r0 hr0 =>
    have hrhs : rhs = r0.2.map liftSym := (congrArg Prod.snd hr0.2).symm
    rw [hrhs, List.length_map]; exact (hBd r0.1 r0.2 hr0.1).2.1
  have hcard : Fintype.card (Fin B.nextId) <= 4 * E.size := by
    rw [Fintype.card_fin]; have h1 := hEL.2.1; have he0 : emptyB.nextId = 0 := rfl
    have hsz' : (compileSmallExpr EL emptyB).1.nextId <= emptyB.nextId + EL.size := hsz
    dsimp only [B, EL] at *; rw [he0, Nat.zero_add] at hsz'; omega
  Subtype.mk (Fin B.nextId) (Exists.intro inferInstance (Exists.intro inferInstance (Exists.intro G
    (And.intro hcard (And.intro hSmall (fun n => by
      rw [mem_lang_iff_generates]; change Gen G [Sum.inr G.start] (List.replicate n ()) <-> E.evalSet n
      have hlr : (List.replicate n () : List Unit).length = n := List.length_replicate
      rw [hgen_iff (List.replicate n ()), hlr]))))))

private def cfgPDATInit {N : Type} (G : CS63CFG Unit N) :
    UnaryTransition (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) :=
  { src := 0, readA := false, topSym := none, dst := 1, pushSyms := [some (Sum.inr G.start), none] }

private def cfgPDATRead {N : Type} : UnaryTransition (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) :=
  { src := 1, readA := true, topSym := some (Sum.inl ()), dst := 1, pushSyms := [] }

private def cfgPDATAcc {N : Type} : UnaryTransition (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) where
  src := 1
  readA := false
  topSym := none
  dst := 2
  pushSyms := []

/-- Direct 3-state `0`-BB top-down parser translating any `CS63CFG Unit N` (with RHS lengths
`<= 2`) into an equivalent `UnaryPDA (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N))`. -/
def cfgToUnaryPDA {N : Type} (G : CS63CFG Unit N)
    (hSmall : forall p rhs, Membership.mem G.rules (p, rhs) -> rhs.length <= 2) :
    UnaryPDA (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) where
  bot := none
  start := 0
  accept := fun q => decide (q = 2)
  transitions := [cfgPDATInit G, cfgPDATRead, cfgPDATAcc] ++
    G.rules.map (fun r =>
      { src := 1, readA := false, topSym := some (Sum.inr r.1), dst := 1, pushSyms := r.2.map some })
  wf := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl hm =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with
      | inl h0 =>
        subst h0
        exact And.intro (by simp [cfgPDATInit]) (And.intro (fun hne => False.elim (hne rfl))
          (fun _ => Or.inr (Exists.intro [some (Sum.inr G.start)]
            (And.intro rfl (fun h => by simp at h)))))
      | inr h12 =>
        cases h12 with
        | inl h1 =>
          subst h1
          exact And.intro (by simp [cfgPDATRead]) (And.intro (fun _ h => by simp [cfgPDATRead] at h)
            (fun heq => by cases heq))
        | inr h2 =>
          subst h2
          exact And.intro (by simp [cfgPDATAcc]) (And.intro (fun hne => False.elim (hne rfl))
            (fun _ => Or.inl rfl))
    | inr hm =>
      cases List.mem_map.mp hm with | intro r hr =>
      have hr_eq := hr.2; subst hr_eq; have hlen := hSmall r.1 r.2 hr.1
      refine And.intro (by simp; omega) (And.intro (fun _ h => ?_) (fun heq => by cases heq))
      cases List.mem_map.mp h with | intro s hs => cases hs.2

private theorem cfgToUnaryPDA_steps_from_two {N : Type} (G : CS63CFG Unit N)
    (hSmall : forall p rhs, Membership.mem G.rules (p, rhs) -> rhs.length <= 2)
    {s1 s2 : List (Option (CS63DyckAndCFGCore.Symbol Unit N))} {n : Nat}
    (hs : (cfgToUnaryPDA G hSmall).Steps (2, s1) n (2, s2)) : n = 0 /\ s1 = s2 := by
  cases hs with
  | refl _ => exact And.intro rfl rfl
  | step hstep _ =>
    cases hstep with | intro t ht =>
    have hsrc := ht.2.1
    cases List.mem_append.mp ht.1 with
    | inl hm =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with
      | inl h0 => subst h0; simp [cfgPDATInit] at hsrc
      | inr h12 =>
        cases h12 with
        | inl h1 => subst h1; simp [cfgPDATRead] at hsrc
        | inr h2 => subst h2; simp [cfgPDATAcc] at hsrc
    | inr hm =>
      cases List.mem_map.mp hm with | intro r hr =>
      rw [<- hr.2] at hsrc; simp at hsrc

private theorem cfgToUnaryPDA_sound {N : Type} (G : CS63CFG Unit N)
    (hSmall : forall p rhs, Membership.mem G.rules (p, rhs) -> rhs.length <= 2)
    {c1 c2 : Prod (Fin 3) (List (Option (CS63DyckAndCFGCore.Symbol Unit N)))} {n : Nat}
    (hsteps : (cfgToUnaryPDA G hSmall).Steps c1 n c2) :
    forall (alpha : List (CS63DyckAndCFGCore.Symbol Unit N)),
      c1 = (1, alpha.map some ++ [none]) -> c2.1 = 2 ->
      Gen G alpha (List.replicate n ()) := by
  induction hsteps with
  | refl c => intro alpha hc1 hc2; rw [hc1] at hc2; cases hc2
  | @step c1 cm c2 b m hstep hrest ih =>
    intro alpha hc1 hc2; subst hc1
    cases hstep with | intro t ht =>
    have hsrc := ht.2.1; have hb := ht.2.2.1; have hdst := ht.2.2.2.1; have hstk := ht.2.2.2.2
    cases List.mem_append.mp ht.1 with
    | inl hm =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with
      | inl h0 => subst h0; simp [cfgPDATInit] at hsrc
      | inr h12 =>
        cases h12 with
        | inl h1 =>
          subst h1
          have htop_ne : Ne cfgPDATRead.topSym (none : Option (CS63DyckAndCFGCore.Symbol Unit N)) := by
            simp [cfgPDATRead]
          have hstk_l : Exists (fun rest => alpha.map some ++ [none] = cfgPDATRead.topSym :: rest /\
              cm.2 = cfgPDATRead.pushSyms ++ rest) := by
            cases hstk with | inl hl => exact hl.2 | inr hr => exact False.elim (htop_ne hr.1)
          cases hstk_l with | intro rest hrest_p =>
          cases alpha with
          | nil => simp [cfgPDATRead] at hrest_p
          | cons s alpha' =>
            simp only [List.map_cons, List.cons_append, cfgPDATRead, List.cons.injEq] at hrest_p
            have hs_eq : s = Sum.inl () := by cases s with | inl _ => rfl | inr _ => cases hrest_p.1.1
            subst hs_eq; have hcm : cm = (1, alpha'.map some ++ [none]) :=
              Prod.ext (by rw [hdst]; rfl) (by rw [hrest_p.2, List.nil_append, <- hrest_p.1.2])
            have hsub := ih alpha' hcm hc2
            rw [hb]; simp [cfgPDATRead, List.replicate_succ]; exact Gen.cons_term hsub
        | inr h2 =>
          subst h2; have hpush : (@cfgPDATAcc N).pushSyms = [] := rfl
          have hbot : (@cfgPDATAcc N).topSym = (none : Option (CS63DyckAndCFGCore.Symbol Unit N)) := rfl
          have hstk_r : alpha.map some ++ [none] = [none] /\ cm.2 = [none] := by
            cases hstk with
            | inl hl =>
              exfalso
              cases hl.1 with | inl hne => exact hne hbot | inr hne => exact hne hpush
            | inr hr => exact And.intro hr.2.2.1 hr.2.2.2
          have halpha : alpha = [] := by cases alpha with | nil => rfl | cons _ _ => simp at hstk_r
          have h2s : (cfgToUnaryPDA G hSmall).Steps (2, cm.2) m (2, c2.2) := by
            have hc2_eq : c2 = (2, c2.2) := Prod.ext hc2 rfl
            have hcm_eq : cm = (2, cm.2) := Prod.ext (by rw [hdst]; rfl) rfl; rw [<- hc2_eq, <- hcm_eq]; exact hrest
          have hm0 := (cfgToUnaryPDA_steps_from_two G hSmall h2s).1
          subst hm0; subst halpha; rw [hb]; simp [cfgPDATAcc]
    | inr hm =>
      cases List.mem_map.mp hm with | intro r hr =>
      rw [<- hr.2] at hstk hb hdst; dsimp only at hstk hb hdst
      have htop_ne : Ne (some (Sum.inr r.1) : Option (CS63DyckAndCFGCore.Symbol Unit N)) none := by simp
      have hstk_l : Exists (fun rest => alpha.map some ++ [none] = some (Sum.inr r.1) :: rest /\
          cm.2 = r.2.map some ++ rest) := by
        cases hstk with | inl hl => exact hl.2 | inr hr0 => exact False.elim (htop_ne hr0.1)
      cases hstk_l with | intro rest hrest_p =>
      cases alpha with
      | nil => simp at hrest_p
      | cons s alpha' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at hrest_p
        have hs_eq : s = Sum.inr r.1 := Option.some.inj hrest_p.1.1; subst hs_eq
        have hcm : cm = (1, (r.2 ++ alpha').map some ++ [none]) :=
          Prod.ext (by rw [hdst]) (by rw [hrest_p.2, <- hrest_p.1.2, List.map_append, List.append_assoc])
        have hcat := gen_append_iff.mp (ih (r.2 ++ alpha') hcm hc2)
        cases hcat with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
        rw [hb]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; rw [hw2.1]
        exact Gen.cons_nonterm hr.1 hw2.2.1 hw2.2.2

private theorem cfgToUnaryPDA_complete {N : Type} (G : CS63CFG Unit N)
    (hSmall : forall p rhs, Membership.mem G.rules (p, rhs) -> rhs.length <= 2)
    {alpha : List (CS63DyckAndCFGCore.Symbol Unit N)} {w : List Unit} (hgen : Gen G alpha w) :
    forall tail : List (Option (CS63DyckAndCFGCore.Symbol Unit N)),
      ValidStack (none : Option (CS63DyckAndCFGCore.Symbol Unit N)) tail ->
      (cfgToUnaryPDA G hSmall).Steps (1, alpha.map some ++ tail) w.length (1, tail) := by
  induction hgen with
  | nil => intro tail _; simpa using UnaryPDA.Steps.refl (1, tail)
  | @cons_term a alpha' w' _ ih =>
    intro tail htail
    have hstep : (cfgToUnaryPDA G hSmall).Step (1, some (Sum.inl a) :: (alpha'.map some ++ tail))
        true (1, alpha'.map some ++ tail) := by
      cases a
      refine Exists.intro cfgPDATRead (And.intro (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
      exact Or.inl (And.intro (Or.inl (by simp [cfgPDATRead, cfgToUnaryPDA]))
        (Exists.intro (alpha'.map some ++ tail) (And.intro rfl rfl)))
    have hst := UnaryPDA.Steps.step hstep (ih tail htail)
    simpa [Nat.add_comm] using hst
  | @cons_nonterm A rhs alpha' w1 w2 hr _ _ ih1 ih2 =>
    intro tail htail
    have ht_mem : Membership.mem (cfgToUnaryPDA G hSmall).transitions
        { src := 1, readA := false, topSym := some (Sum.inr A), dst := 1, pushSyms := rhs.map some } :=
      List.mem_append_right _ (List.mem_map.mpr (Exists.intro (A, rhs) (And.intro hr rfl)))
    have hstep : (cfgToUnaryPDA G hSmall).Step
        (1, some (Sum.inr A) :: (alpha'.map some ++ tail)) false
        (1, rhs.map some ++ (alpha'.map some ++ tail)) := by
      refine Exists.intro _ (And.intro ht_mem (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
      exact Or.inl (And.intro (Or.inl (by simp [cfgToUnaryPDA]))
        (Exists.intro (alpha'.map some ++ tail) (And.intro rfl rfl)))
    have htail2 : ValidStack (none : Option (CS63DyckAndCFGCore.Symbol Unit N)) (alpha'.map some ++ tail) := by
      cases htail with | intro u hu =>
      refine Exists.intro (alpha'.map some ++ u) (And.intro (by rw [hu.1, List.append_assoc]) ?_)
      intro hmem
      cases List.mem_append.mp hmem with
      | inl hm1 => cases List.mem_map.mp hm1 with | intro _ h0 => cases h0.2
      | inr hm2 => exact hu.2 hm2
    have hcomp := (UnaryPDA.Steps.step hstep (ih1 (alpha'.map some ++ tail) htail2)).trans (ih2 tail htail)
    simpa [List.length_append, Nat.add_zero] using hcomp

/-- Equivalence between `UnaryPDA` acceptance and `CS63CFG` unary membership for `cfgToUnaryPDA`. -/
theorem cfgToUnaryPDA_accepts_iff {N : Type} (G : CS63CFG Unit N)
    (hSmall : forall p rhs, Membership.mem G.rules (p, rhs) -> rhs.length <= 2)
    (n : Nat) :
    (cfgToUnaryPDA G hSmall).Accepts n <-> Membership.mem G.lang (List.replicate n ()) := by
  rw [mem_lang_iff_generates]; constructor
  . intro hacc; cases hacc with | intro qf hq => cases hq with | intro stk hstk =>
    have hqf : qf = 2 := by simpa [cfgToUnaryPDA] using hstk.2
    subst hqf
    have hst0 : (cfgToUnaryPDA G hSmall).start = 0 := rfl; have hbt0 : (cfgToUnaryPDA G hSmall).bot = none := rfl
    have hsteps0 : (cfgToUnaryPDA G hSmall).Steps (0, [none]) n (2, stk) := by rw [<- hst0, <- hbt0]; exact hstk.1
    generalize hc0 : ((0 : Fin 3), [(none : Option (CS63DyckAndCFGCore.Symbol Unit N))]) = c0 at hsteps0
    generalize hcf : ((2 : Fin 3), stk) = cf at hsteps0
    cases hsteps0 with
    | refl _ => rw [<- hc0] at hcf; cases (congrArg Prod.fst hcf)
    | @step c1 c2 c3 b m hstep hrest =>
      rw [<- hc0] at hstep; rw [<- hcf] at hrest; cases hstep with | intro t ht =>
      have hsrc := ht.2.1; have hb := ht.2.2.1; have hdst := ht.2.2.2.1; have htr := ht.2.2.2.2
      have ht_eq : t = cfgPDATInit G := by
        cases List.mem_append.mp ht.1 with
        | inl hm =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          cases hm with | inl h0 => exact h0 | inr h12 => cases h12 with
            | inl h1 => subst h1; simp [cfgPDATRead] at hsrc
            | inr h2 => subst h2; simp [cfgPDATAcc] at hsrc
        | inr hm => cases List.mem_map.mp hm with | intro r hr => rw [<- hr.2] at hsrc; simp at hsrc
      subst ht_eq
      have hrest_nil : c2 = (1, [some (Sum.inr G.start), none]) := by
        cases htr with
        | inl hl =>
          cases hl.2 with | intro rest hr =>
          have hcons : [none] = none :: rest := hr.1; injection hcons with _ hrnil
          exact Prod.ext (by rw [hdst]; rfl) (by rw [hr.2, <- hrnil]; rfl)
        | inr hr => cases hr.2.1
      have hbf : b = false := hb; rw [hbf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact cfgToUnaryPDA_sound G hSmall hrest [Sum.inr G.start] hrest_nil rfl
  . intro hgen
    have hinit : (cfgToUnaryPDA G hSmall).Step (0, [none]) false (1, [some (Sum.inr G.start), none]) :=
      Exists.intro (cfgPDATInit G) (And.intro (List.mem_append_left _ List.mem_cons_self)
        (And.intro rfl (And.intro rfl (And.intro rfl
          (Or.inl (And.intro (Or.inr (by simp [cfgPDATInit])) (Exists.intro [] (And.intro rfl rfl))))))))
    have hmid := cfgToUnaryPDA_complete G hSmall hgen [none] (validStack_bot none)
    have hfin : (cfgToUnaryPDA G hSmall).Step (1, [none]) false (2, [none]) :=
      Exists.intro cfgPDATAcc
        (And.intro (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (And.intro rfl (And.intro rfl (And.intro rfl (Or.inr (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))))
    have htot := UnaryPDA.Steps.step hinit (hmid.trans (UnaryPDA.Steps.step hfin (UnaryPDA.Steps.refl (2, [none]))))
    have hlen : (List.replicate n () : List Unit).length = n := List.length_replicate; rw [hlen] at htot
    have hst0 : (cfgToUnaryPDA G hSmall).start = 0 := rfl; have hbt0 : (cfgToUnaryPDA G hSmall).bot = none := rfl
    exact Exists.intro 2 (Exists.intro [none] (And.intro (by rw [hst0, hbt0]; exact htot) rfl))

/-- **Theorem 6 (`IntExpr-Universality -> Unary-CFG-Universality -> UnaryPDA-Universality`):**
Every integer expression `E` compiles into a `CS63CFG` of nonterminal count `<= 4 * E.size` and
a `UnaryPDA` of descriptional size `<= 12 * E.size + 6` preserving exact universality. -/
theorem theorem6_intExpr_to_unaryPDA_univ (E : IntExpr) :
    Exists (fun N : Type => Exists (fun (_ : Fintype N) => Exists (fun (_ : DecidableEq N) =>
    Exists (fun A : UnaryPDA (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) =>
      pdaSize A <= 12 * E.size + 6 /\
      (A.IsUniversal <-> E.IsUniversal))))) := by
  let cg := intExprToCFG E
  cases cg.2 with | intro fN h1 => cases h1 with | intro dN h2 => cases h2 with | intro G hG =>
  have hcard := hG.1; have hSmall := hG.2.1; have hlang := hG.2.2; let A := cfgToUnaryPDA G hSmall
  refine Exists.intro cg.1 (Exists.intro fN (Exists.intro dN (Exists.intro A (And.intro ?_ ?_))))
  . dsimp only [pdaSize]
    rw [Fintype.card_fin, Fintype.card_option, Fintype.card_sum, Fintype.card_unit]; omega
  . constructor
    . intro huniv n; exact (hlang n).mp ((cfgToUnaryPDA_accepts_iff G hSmall n).mp (huniv n))
    . intro huniv n; exact (cfgToUnaryPDA_accepts_iff G hSmall n).mpr ((hlang n).mpr (huniv n))

/-- End-to-end `GenSubsetSum -> UnaryPDA-Universality` reduction (`Lemma 5` composed with
`Theorem 6`). -/
theorem theorem6_genSubsetSum_to_unaryPDA_univ (inst : GenSubsetSumInstance) :
    Exists (fun N : Type => Exists (fun (_ : Fintype N) => Exists (fun (_ : DecidableEq N) =>
    Exists (fun A : UnaryPDA (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) =>
      pdaSize A <= 12 * (genSSExpr inst).size + 6 /\
      (A.IsUniversal <-> GenSubsetSumHolds inst))))) := by
  cases theorem6_intExpr_to_unaryPDA_univ (genSSExpr inst) with | intro N h1 =>
  cases h1 with | intro fN h2 => cases h2 with | intro dN h3 => cases h3 with | intro A hA =>
  exact Exists.intro N (Exists.intro fN (Exists.intro dN (Exists.intro A
    (And.intro hA.1 (Iff.trans hA.2 (lemma5_genSubsetSum_to_intExpr_univ inst).1)))))

/-- Constant-size universal `UnaryPDA` used in `Corollary 1`. -/
def universalUnaryPDA : UnaryPDA Unit Unit :=
  { bot := (), start := (), accept := fun _ => true
    transitions := [{ src := (), readA := true, topSym := (), dst := (), pushSyms := [] }]
    wf := fun t ht => by
      cases List.mem_singleton.mp ht
      exact And.intro (by simp) (And.intro (fun hne => False.elim (hne rfl)) (fun _ => Or.inl rfl)) }

private theorem universalUnaryPDA_accepts (n : Nat) : universalUnaryPDA.Accepts n := by
  have hsteps : universalUnaryPDA.Steps ((), [()]) n ((), [()]) := by
    induction n with
    | zero => exact UnaryPDA.Steps.refl _
    | succ k ih =>
      have hs : universalUnaryPDA.Step ((), [()]) true ((), [()]) :=
        Exists.intro _ (And.intro (List.mem_singleton.mpr rfl)
          (And.intro rfl (And.intro rfl (And.intro rfl
            (Or.inr (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))))
      exact UnaryPDA.Steps.step hs ih
  exact Exists.intro () (Exists.intro [()] (And.intro hsteps rfl))

/-- Constant-size universal `CS63CFG Unit Unit` (`S -> eps | a S`). -/
def universalUnaryCFG : CS63CFG Unit Unit :=
  { start := (), rules := [((), []), ((), [Sum.inl (), Sum.inr ()])] }

private theorem universalUnaryCFG_mem (n : Nat) :
    Membership.mem universalUnaryCFG.lang (List.replicate n ()) := by
  rw [mem_lang_iff_generates]
  induction n with
  | zero => exact Generates.rule List.mem_cons_self Gen.nil
  | succ k ih => exact Generates.rule (List.mem_cons_of_mem _ List.mem_cons_self) (Gen.cons_term ih)

private theorem univ_equiv_incl_iff {T : Type} (P Q : T -> Prop) (hQ : forall t, Q t) :
    ((forall t, P t) <-> (forall t, P t <-> Q t)) /\ ((forall t, P t) <-> (forall t, Q t -> P t)) :=
  And.intro (Iff.intro (fun hu t => Iff.intro (fun _ => hQ t) (fun _ => hu t)) (fun heq t => (heq t).mpr (hQ t)))
    (Iff.intro (fun hu t _ => hu t) (fun hsub t => hsub t (hQ t)))

/-- **Corollary 1 (Universality, Equivalence, and Inclusion for `UnaryPDA`, `Unary-CFG`, and
`IntExpr`):** Universality reduces in constant size to equivalence and inclusion against
`universalUnaryPDA`, `universalUnaryCFG`, and `IntExpr.iter (IntExpr.const 1)`. -/
theorem corollary1_unpda_cfg_intexpr_equiv_incl :
    (forall (Q G : Type) (A : UnaryPDA Q G),
      (A.IsUniversal <-> A.LangEq universalUnaryPDA) /\
      (A.IsUniversal <-> universalUnaryPDA.LangSubset A)) /\
    (forall (N : Type) (G : CS63CFG Unit N),
      ((forall n : Nat, Membership.mem G.lang (List.replicate n ())) <->
        (forall n : Nat, Membership.mem G.lang (List.replicate n ()) <->
          Membership.mem universalUnaryCFG.lang (List.replicate n ()))) /\
      ((forall n : Nat, Membership.mem G.lang (List.replicate n ())) <->
        (forall n : Nat, Membership.mem universalUnaryCFG.lang (List.replicate n ()) ->
          Membership.mem G.lang (List.replicate n ())))) /\
    (forall E : IntExpr,
      (E.IsUniversal <-> (forall n : Nat, E.evalSet n <-> (IntExpr.iter (IntExpr.const 1)).evalSet n)) /\
      (E.IsUniversal <-> (forall n : Nat, (IntExpr.iter (IntExpr.const 1)).evalSet n -> E.evalSet n))) := by
  have hiter1 : forall n : Nat, (IntExpr.iter (IntExpr.const 1)).evalSet n := by
    intro n; dsimp only [IntExpr.evalSet]; rw [kleeneClosure_const_iff 1 n]; exact Exists.intro n (by ring)
  exact And.intro (fun _ _ A => univ_equiv_incl_iff A.Accepts _ universalUnaryPDA_accepts)
    (And.intro (fun _ G => univ_equiv_incl_iff (fun n => Membership.mem G.lang (List.replicate n ())) _
      universalUnaryCFG_mem)
      (fun E => univ_equiv_incl_iff E.evalSet _ hiter1))

end PNP.ChistikovM14UniversalityAndBoundsTheorem
