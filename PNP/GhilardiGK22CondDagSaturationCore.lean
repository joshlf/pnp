/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GhilardiGK22TableauxAlgorithmCore

/-!
# Ghilardi-Gianola-Kapur (2022) Conditional DAG Saturation Core

This module formalizes Algorithm 2 (the conditional Horn-clause saturation and conditional DAG
extraction algorithm), its constructive finite-universe termination proof, soundness of extracted
conditional DAG formulas (Lemma 4.1), persistence of functional congruence consequences
(Lemma 5.3, including Footnote 8), and the saturated clause-set interface for completeness from:
- Silvio Ghilardi, Alessandro Gianola, and Deepak Kapur,
  *"Uniform Interpolants in EUF: Algorithms using DAG-representations"*,
  *Logical Methods in Computer Science* **18**(2:2), pp. 2:1-2:24 (2022),
  `doi:10.46298/lmcs-18(2:2)2022`, `arXiv:2002.09784v3`.

## Contents

1. **Canonical Variable Pairs, Sorted Antecedents, Horn Clauses, and Subsumption (Section 1):**
   - `varRank`, `canonVarEq`, strict total order `pairLt` on canonical variable equalities,
     `StrictSorted`, `insertPair`, `normAnt`, `HornHead`, `HornClause`, clause evaluation,
     `Subsumes` (reflexive, transitive, antisymmetric on normalized clauses), and irredundant
     pruning `pruneSubsumed`.
2. **Steps 1-2 Saturation, Finite-Universe Termination, and Lemma 5.3 (Section 2, Paper Sec. 4.1, 5):**
   - `step1Clauses` (Step 1), `Step2Rewrite` and `Step2DerivN` (Step 2 ordered superposition of
     `Gamma -> e_j = e_i` for `i < j`), constructive finite clause universe `clauseUniverse`,
     `saturateStep2Fuel`, `saturateStep2`, `condS3`, subsumption-lifting completeness, and
     `lemma5_3_persistence` (Paper Lemma 5.3 including the Footnote 8 consequent case `b = e_j`).
3. **Conditional DAGs, Formula Extraction, Lemma 4.1, and Saturated `S_3` Interface (Section 3):**
   - `CondDagEntry`, `IsCondDag`, quantifier-free unravelling `phiDeltaAux` / `phiDeltaQF`,
     `lemma4_1_oneside` (Paper Lemma 4.1), model realization `condDagEval` / `CondDagRealized`,
     finite enumerator `allCondDags`, `condFlatUI`, `condUI`, and `IsSaturatedS3`.
-/

set_option autoImplicit false

namespace PNP.GhilardiGK22CondDagSaturationCore

open PNP.Huet80AbstractRewritingCore
open PNP.GhilardiGK22EUFSyntaxAndDagCore
open PNP.GhilardiGK22TableauxAlgorithmCore

/-! ## Section 1: Canonical Variable Pairs, Sorted Antecedents, Horn Clauses, and Subsumption -/

/-- A variable in `Sum Nat Z` is valid relative to parameter pool `zPool` when every `Sum.inr z`
belongs to `zPool`. -/
def ValidCondVar {Z : Type} (zPool : List Z) : Sum Nat Z -> Prop
  | .inl _ => True
  | .inr z => Membership.mem zPool z

/-- Index lookup `listIdxOf x l` is strictly bounded by `l.length` whenever `x` belongs to `l`. -/
theorem listIdxOf_lt_length {alpha : Type} [DecidableEq alpha] (x : alpha) :
    (l : List alpha) -> Membership.mem l x -> listIdxOf x l < l.length
  | [], h => by cases h
  | a :: rest, h => by
    unfold listIdxOf
    by_cases hxa : x = a
    . simp only [hxa, ite_true]; exact Nat.zero_lt_succ _
    . simp only [hxa, ite_false]
      have hrest : Membership.mem rest x := match List.mem_cons.mp h with
        | Or.inl heq => False.elim (hxa heq)
        | Or.inr hr => hr
      exact Nat.succ_lt_succ (listIdxOf_lt_length x rest hrest)

/-- Total injective rank on valid variables: parameters `z` receive `listIdxOf z zPool < |zPool|`
and existential variables `e_k` receive `|zPool| + k` (so `e_j > e_i` iff `j > i`, and every `e_k`
outranks every parameter `z`). -/
def varRank {Z : Type} [DecidableEq Z] (zPool : List Z) : Sum Nat Z -> Nat
  | .inr z => listIdxOf z zPool
  | .inl k => zPool.length + k

/-- `varRank zPool` is injective on valid variables. -/
theorem varRank_inj {Z : Type} [DecidableEq Z] (zPool : List Z) {a b : Sum Nat Z}
    (ha : ValidCondVar zPool a) (hb : ValidCondVar zPool b)
    (heq : varRank zPool a = varRank zPool b) : a = b := by
  cases a with
  | inl ka =>
    cases b with
    | inl kb =>
      simp only [varRank] at heq
      have hkab : ka = kb := by omega
      rw [hkab]
    | inr zb =>
      simp only [varRank] at heq
      have hlt := listIdxOf_lt_length zb zPool hb
      omega
  | inr za =>
    cases b with
    | inl kb =>
      simp only [varRank] at heq
      have hlt := listIdxOf_lt_length za zPool ha
      omega
    | inr zb =>
      simp only [varRank] at heq
      have hga := getElem?_listIdxOf za zPool ha
      have hgb := getElem?_listIdxOf zb zPool hb
      rw [heq] at hga
      rw [hga] at hgb
      exact congrArg Sum.inr (Option.some.inj hgb)

/-- Canonical orientation of a variable equality pair: places the higher-ranked variable first. -/
def canonVarEq {Z : Type} [DecidableEq Z] (zPool : List Z) (a b : Sum Nat Z) :
    Prod (Sum Nat Z) (Sum Nat Z) :=
  if varRank zPool b < varRank zPool a then (a, b) else (b, a)

/-- `canonVarEq` is symmetric on valid variables. -/
theorem canonVarEq_comm {Z : Type} [DecidableEq Z] (zPool : List Z) {a b : Sum Nat Z}
    (ha : ValidCondVar zPool a) (hb : ValidCondVar zPool b) :
    canonVarEq zPool a b = canonVarEq zPool b a := by
  unfold canonVarEq
  by_cases h1 : varRank zPool b < varRank zPool a
  . have h2 : Not (varRank zPool a < varRank zPool b) := Nat.not_lt.mpr (Nat.le_of_lt h1)
    simp only [h1, ite_true, h2, ite_false]
  . by_cases h2 : varRank zPool a < varRank zPool b
    . simp only [h1, ite_false, h2, ite_true]
    . have heq : varRank zPool a = varRank zPool b := by omega
      have hab : a = b := varRank_inj zPool ha hb heq
      subst hab; rfl

/-- `canonVarEq` is idempotent on valid variables. -/
theorem canonVarEq_idem {Z : Type} [DecidableEq Z] (zPool : List Z) {a b : Sum Nat Z}
    (ha : ValidCondVar zPool a) (hb : ValidCondVar zPool b) :
    canonVarEq zPool (canonVarEq zPool a b).1 (canonVarEq zPool a b).2 =
      canonVarEq zPool a b := by
  unfold canonVarEq
  by_cases h1 : varRank zPool b < varRank zPool a
  . simp only [h1, ite_true]
  . by_cases h2 : varRank zPool a < varRank zPool b
    . simp only [h1, ite_false, h2, ite_true]
    . have hab : a = b := varRank_inj zPool ha hb (by omega)
      subst hab; simp only [Nat.lt_irrefl, ite_false]

/-- Orientation of `canonVarEq` on two existential variables `e_j, e_i` with `i < j`. -/
theorem canonVarEq_inl_inl_gt {Z : Type} [DecidableEq Z] (zPool : List Z) {i j : Nat} (h : i < j) :
    canonVarEq zPool (.inl j) (.inl i) = (.inl j, .inl i) := by
  unfold canonVarEq varRank
  have hlt : zPool.length + i < zPool.length + j := by omega
  simp only [hlt, ite_true]

/-- Orientation of `canonVarEq` on two existential variables `e_i, e_j` with `i < j`. -/
theorem canonVarEq_inl_inl_lt {Z : Type} [DecidableEq Z] (zPool : List Z) {i j : Nat} (h : i < j) :
    canonVarEq zPool (.inl i) (.inl j) = (.inl j, .inl i) := by
  rw [@canonVarEq_comm Z _ zPool (.inl i) (.inl j) trivial trivial, canonVarEq_inl_inl_gt zPool h]

/-- Orientation of `canonVarEq` between an existential variable and a valid parameter. -/
theorem canonVarEq_inl_inr {Z : Type} [DecidableEq Z] (zPool : List Z) (k : Nat) {z : Z}
    (hz : Membership.mem zPool z) :
    canonVarEq zPool (.inl k) (.inr z) = (.inl k, .inr z) := by
  unfold canonVarEq varRank
  have hlt : listIdxOf z zPool < zPool.length + k :=
    Nat.lt_of_lt_of_le (listIdxOf_lt_length z zPool hz) (Nat.le_add_right _ _)
  simp only [hlt, ite_true]

/-- Semantic equivalence of `canonVarEq` with equality of its two endpoints. -/
theorem eval_canonVarEq {Z alpha : Type} [DecidableEq Z] (zPool : List Z) (env : Sum Nat Z -> alpha)
    (a b : Sum Nat Z) :
    (env (canonVarEq zPool a b).1 = env (canonVarEq zPool a b).2) <-> (env a = env b) := by
  unfold canonVarEq
  by_cases h : varRank zPool b < varRank zPool a
  . simp only [h, ite_true]
  . simp only [h, ite_false]; exact Iff.intro Eq.symm Eq.symm

/-- Predicate stating that a variable pair is valid, non-trivial, and canonically oriented. -/
def ValidCanonPair {Z : Type} [DecidableEq Z] (zPool : List Z)
    (p : Prod (Sum Nat Z) (Sum Nat Z)) : Prop :=
  ValidCondVar zPool p.1 /\ ValidCondVar zPool p.2 /\ Not (p.1 = p.2) /\
  varRank zPool p.2 < varRank zPool p.1

/-- `canonVarEq zPool a b` yields a `ValidCanonPair` whenever `a, b` are valid and distinct. -/
theorem validCanonPair_canonVarEq {Z : Type} [DecidableEq Z] (zPool : List Z) {a b : Sum Nat Z}
    (ha : ValidCondVar zPool a) (hb : ValidCondVar zPool b) (hne : Not (a = b)) :
    ValidCanonPair zPool (canonVarEq zPool a b) := by
  unfold canonVarEq ValidCanonPair
  by_cases h1 : varRank zPool b < varRank zPool a
  . simp only [h1, ite_true]; exact And.intro ha (And.intro hb (And.intro hne trivial))
  . simp only [h1, ite_false]
    have h2 : varRank zPool a < varRank zPool b := by
      have hneR : Not (varRank zPool a = varRank zPool b) := fun heq => hne (varRank_inj zPool ha hb heq)
      omega
    exact And.intro hb (And.intro ha (And.intro (fun h => hne h.symm) h2))

/-- A `ValidCanonPair` is fixed by `canonVarEq`. -/
theorem canonVarEq_of_validCanonPair {Z : Type} [DecidableEq Z] (zPool : List Z)
    {p : Prod (Sum Nat Z) (Sum Nat Z)} (hp : ValidCanonPair zPool p) :
    canonVarEq zPool p.1 p.2 = p := by
  unfold canonVarEq; simp only [hp.2.2.2, ite_true]

/-- Strict lexicographic ordering on variable equality pairs via `varRank`. -/
def pairLt {Z : Type} [DecidableEq Z] (zPool : List Z)
    (p q : Prod (Sum Nat Z) (Sum Nat Z)) : Bool :=
  let r1 := varRank zPool p.1
  let r2 := varRank zPool p.2
  let s1 := varRank zPool q.1
  let s2 := varRank zPool q.2
  decide (r1 < s1 \/ (r1 = s1 /\ r2 < s2))

/-- Irreflexivity of `pairLt`. -/
theorem pairLt_irrefl {Z : Type} [DecidableEq Z] (zPool : List Z)
    (p : Prod (Sum Nat Z) (Sum Nat Z)) : pairLt zPool p p = false := by
  unfold pairLt; simp

/-- Transitivity of `pairLt`. -/
theorem pairLt_trans {Z : Type} [DecidableEq Z] (zPool : List Z)
    {p q r : Prod (Sum Nat Z) (Sum Nat Z)}
    (hpq : pairLt zPool p q = true) (hqr : pairLt zPool q r = true) :
    pairLt zPool p r = true := by
  unfold pairLt at hpq hqr |-
  simp only [decide_eq_true_eq] at hpq hqr |-
  omega

/-- Trichotomy of `pairLt` on valid variable pairs. -/
theorem pairLt_trichotomy {Z : Type} [DecidableEq Z] (zPool : List Z)
    {p q : Prod (Sum Nat Z) (Sum Nat Z)}
    (hp1 : ValidCondVar zPool p.1) (hp2 : ValidCondVar zPool p.2)
    (hq1 : ValidCondVar zPool q.1) (hq2 : ValidCondVar zPool q.2) :
    pairLt zPool p q = true \/ p = q \/ pairLt zPool q p = true := by
  unfold pairLt
  by_cases h1 : varRank zPool p.1 < varRank zPool q.1
  . exact Or.inl (decide_eq_true (Or.inl h1))
  . by_cases h2 : varRank zPool q.1 < varRank zPool p.1
    . exact Or.inr (Or.inr (decide_eq_true (Or.inl h2)))
    . have he1 : varRank zPool p.1 = varRank zPool q.1 := by omega
      by_cases h3 : varRank zPool p.2 < varRank zPool q.2
      . exact Or.inl (decide_eq_true (Or.inr (And.intro he1 h3)))
      . by_cases h4 : varRank zPool q.2 < varRank zPool p.2
        . exact Or.inr (Or.inr (decide_eq_true (Or.inr (And.intro he1.symm h4))))
        . have he2 : varRank zPool p.2 = varRank zPool q.2 := by omega
          have hpq1 := varRank_inj zPool hp1 hq1 he1
          have hpq2 := varRank_inj zPool hp2 hq2 he2
          exact Or.inr (Or.inl (Prod.ext hpq1 hpq2))

/-- Strictly increasing sortedness of a list of variable pairs under `pairLt zPool`. -/
def StrictSorted {Z : Type} [DecidableEq Z] (zPool : List Z) :
    List (Prod (Sum Nat Z) (Sum Nat Z)) -> Prop
  | [] => True
  | x :: xs => (forall y, Membership.mem xs y -> pairLt zPool x y = true) /\ StrictSorted zPool xs

/-- Every `StrictSorted` list is `Nodup`. -/
theorem strictSorted_nodup {Z : Type} [DecidableEq Z] (zPool : List Z) :
    (l : List (Prod (Sum Nat Z) (Sum Nat Z))) -> StrictSorted zPool l -> l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hs =>
    List.nodup_cons.mpr (And.intro
      (fun hmem => by
        have hlt := hs.1 x hmem
        rw [pairLt_irrefl] at hlt; cases hlt)
      (strictSorted_nodup zPool xs hs.2))

/-- Extensionality of `StrictSorted` lists: equal membership implies syntactic list equality. -/
theorem strictSorted_eq_of_mem_iff {Z : Type} [DecidableEq Z] (zPool : List Z) :
    (l1 l2 : List (Prod (Sum Nat Z) (Sum Nat Z))) ->
    StrictSorted zPool l1 -> StrictSorted zPool l2 ->
    (forall x, Membership.mem l1 x <-> Membership.mem l2 x) -> l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hiff => False.elim (by cases (hiff y).mpr (List.mem_cons_self ..))
  | x :: _, [], _, _, hiff => False.elim (by cases (hiff x).mp (List.mem_cons_self ..))
  | x :: xs, y :: ys, hs1, hs2, hiff => by
    have hxy : x = y := by
      cases List.mem_cons.mp ((hiff x).mp (List.mem_cons_self ..)) with
      | inl heq => exact heq
      | inr hxys =>
        cases List.mem_cons.mp ((hiff y).mpr (List.mem_cons_self ..)) with
        | inl heq => exact heq.symm
        | inr hyxs =>
          have h1 := hs1.1 y hyxs
          have h2 := hs2.1 x hxys
          have h3 := pairLt_trans zPool h1 h2
          rw [pairLt_irrefl] at h3; cases h3
    subst hxy
    have htail : xs = ys := strictSorted_eq_of_mem_iff zPool xs ys hs1.2 hs2.2 (fun z => by
      constructor
      . intro hz
        have hne : Not (z = x) := fun heq => by
          rw [heq] at hz; have hlt := hs1.1 x hz; rw [pairLt_irrefl] at hlt; cases hlt
        cases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem _ hz)) with
        | inl heq => exact False.elim (hne heq)
        | inr hy => exact hy
      . intro hz
        have hne : Not (z = x) := fun heq => by
          rw [heq] at hz; have hlt := hs2.1 x hz; rw [pairLt_irrefl] at hlt; cases hlt
        cases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem _ hz)) with
        | inl heq => exact False.elim (hne heq)
        | inr hx => exact hx)
    rw [htail]

/-- Insert a variable pair into a `StrictSorted` list without duplicates. -/
def insertPair {Z : Type} [DecidableEq Z] (zPool : List Z)
    (p : Prod (Sum Nat Z) (Sum Nat Z)) :
    List (Prod (Sum Nat Z) (Sum Nat Z)) -> List (Prod (Sum Nat Z) (Sum Nat Z))
  | [] => [p]
  | x :: xs =>
    if p = x then x :: xs
    else if pairLt zPool p x then p :: x :: xs
    else x :: insertPair zPool p xs

/-- Exact membership specification for `insertPair`. -/
theorem mem_insertPair {Z : Type} [DecidableEq Z] (zPool : List Z)
    (p : Prod (Sum Nat Z) (Sum Nat Z)) :
    (l : List (Prod (Sum Nat Z) (Sum Nat Z))) ->
    forall q, Membership.mem (insertPair zPool p l) q <-> (q = p \/ Membership.mem l q)
  | [], q => by simp [insertPair]
  | x :: xs, q => by
    unfold insertPair
    by_cases hpx : p = x
    . simp only [hpx, ite_true, List.mem_cons]
      exact Iff.intro Or.inr (fun h => match h with | Or.inl hq => Or.inl hq | Or.inr hr => hr)
    . simp only [hpx, ite_false]
      cases hlt : pairLt zPool p x with
      | true => simp only [ite_true, List.mem_cons]
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.mem_cons, mem_insertPair zPool p xs q]
        exact Iff.intro
          (fun h => match h with
            | Or.inl hqx => Or.inr (Or.inl hqx)
            | Or.inr (Or.inl hqp) => Or.inl hqp
            | Or.inr (Or.inr hqxs) => Or.inr (Or.inr hqxs))
          (fun h => match h with
            | Or.inl hqp => Or.inr (Or.inl hqp)
            | Or.inr (Or.inl hqx) => Or.inl hqx
            | Or.inr (Or.inr hqxs) => Or.inr (Or.inr hqxs))

/-- `insertPair` preserves `StrictSorted` when all elements are valid pairs. -/
theorem insertPair_strictSorted {Z : Type} [DecidableEq Z] (zPool : List Z)
    {p : Prod (Sum Nat Z) (Sum Nat Z)} (hp1 : ValidCondVar zPool p.1) (hp2 : ValidCondVar zPool p.2) :
    (l : List (Prod (Sum Nat Z) (Sum Nat Z))) ->
    (forall q, Membership.mem l q -> ValidCondVar zPool q.1 /\ ValidCondVar zPool q.2) ->
    StrictSorted zPool l -> StrictSorted zPool (insertPair zPool p l)
  | [], _, _ => And.intro (fun _ h => by cases h) trivial
  | x :: xs, hval, hs => by
    unfold insertPair
    by_cases hpx : p = x
    . simp only [hpx, ite_true]; exact hs
    . simp only [hpx, ite_false]
      cases hlt : pairLt zPool p x with
      | true =>
        simp only [ite_true]
        refine And.intro (fun y hy => ?_) hs
        cases List.mem_cons.mp hy with
        | inl hyx => rw [hyx]; exact hlt
        | inr hyxs => exact pairLt_trans zPool hlt (hs.1 y hyxs)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hxval := hval x (List.mem_cons_self ..)
        have hxp : pairLt zPool x p = true :=
          match pairLt_trichotomy zPool hp1 hp2 hxval.1 hxval.2 with
          | Or.inl h1 => by rw [hlt] at h1; cases h1
          | Or.inr (Or.inl heq) => False.elim (hpx heq)
          | Or.inr (Or.inr h2) => h2
        refine And.intro (fun y hy => ?_)
          (insertPair_strictSorted zPool hp1 hp2 xs (fun q hq => hval q (List.mem_cons_of_mem _ hq)) hs.2)
        cases (mem_insertPair zPool p xs y).mp hy with
        | inl hyp => rw [hyp]; exact hxp
        | inr hyxs => exact hs.1 y hyxs

/-- Normalize a raw list of variable equalities by dropping identities `a = a`, canonically orienting
each pair via `canonVarEq zPool`, deduplicating, and sorting via `pairLt zPool`. -/
def normAnt {Z : Type} [DecidableEq Z] (zPool : List Z) :
    List (Prod (Sum Nat Z) (Sum Nat Z)) -> List (Prod (Sum Nat Z) (Sum Nat Z))
  | [] => []
  | (a, b) :: rest =>
    if a = b then normAnt zPool rest
    else insertPair zPool (canonVarEq zPool a b) (normAnt zPool rest)

/-- Exact membership characterization of `normAnt`. -/
theorem mem_normAnt_iff {Z : Type} [DecidableEq Z] (zPool : List Z) :
    (raw : List (Prod (Sum Nat Z) (Sum Nat Z))) ->
    forall q, Membership.mem (normAnt zPool raw) q <->
      Exists fun p => Membership.mem raw p /\ Not (p.1 = p.2) /\ q = canonVarEq zPool p.1 p.2
  | [], q => Iff.intro (fun h => by cases h) (fun h => by cases h with | intro _ hp => cases hp.1)
  | (a, b) :: rest, q => by
    unfold normAnt
    by_cases hab : a = b
    . simp only [hab, ite_true, mem_normAnt_iff zPool rest q]
      constructor
      . intro h; cases h with | intro p hp => exact Exists.intro p (And.intro (List.mem_cons_of_mem _ hp.1) hp.2)
      . intro h; cases h with | intro p hp =>
        cases List.mem_cons.mp hp.1 with
        | inl hpeq => rw [hpeq] at hp; exact False.elim (hp.2.1 rfl)
        | inr hpr => exact Exists.intro p (And.intro hpr hp.2)
    . simp only [hab, ite_false, mem_insertPair, mem_normAnt_iff zPool rest q]
      constructor
      . intro h; cases h with
        | inl hq => exact Exists.intro (a, b) (And.intro (List.mem_cons_self ..) (And.intro hab hq))
        | inr hr => cases hr with | intro p hp => exact Exists.intro p (And.intro (List.mem_cons_of_mem _ hp.1) hp.2)
      . intro h; cases h with | intro p hp =>
        cases List.mem_cons.mp hp.1 with
        | inl hpeq => rw [hpeq] at hp; exact Or.inl hp.2.2
        | inr hpr => exact Or.inr (Exists.intro p (And.intro hpr hp.2))

/-- Every pair in `normAnt zPool raw` is a `ValidCanonPair` when all raw variables are valid. -/
theorem normAnt_validCanon {Z : Type} [DecidableEq Z] (zPool : List Z)
    (raw : List (Prod (Sum Nat Z) (Sum Nat Z)))
    (hval : forall p, Membership.mem raw p -> ValidCondVar zPool p.1 /\ ValidCondVar zPool p.2) :
    forall q, Membership.mem (normAnt zPool raw) q -> ValidCanonPair zPool q := by
  intro q hq
  cases (mem_normAnt_iff zPool raw q).mp hq with
  | intro p hp =>
    rw [hp.2.2]
    exact validCanonPair_canonVarEq zPool (hval p hp.1).1 (hval p hp.1).2 hp.2.1

/-- `normAnt zPool raw` is `StrictSorted` whenever all raw variables are valid. -/
theorem normAnt_strictSorted {Z : Type} [DecidableEq Z] (zPool : List Z) :
    (raw : List (Prod (Sum Nat Z) (Sum Nat Z))) ->
    (forall p, Membership.mem raw p -> ValidCondVar zPool p.1 /\ ValidCondVar zPool p.2) ->
    StrictSorted zPool (normAnt zPool raw)
  | [], _ => trivial
  | (a, b) :: rest, hval => by
    unfold normAnt
    have hrest : forall p, Membership.mem rest p -> ValidCondVar zPool p.1 /\ ValidCondVar zPool p.2 :=
      fun p hp => hval p (List.mem_cons_of_mem _ hp)
    by_cases hab : a = b
    . simp only [hab, ite_true]; exact normAnt_strictSorted zPool rest hrest
    . simp only [hab, ite_false]
      have habV := hval (a, b) (List.mem_cons_self ..)
      have hc := validCanonPair_canonVarEq zPool habV.1 habV.2 hab
      exact insertPair_strictSorted zPool hc.1 hc.2.1 (normAnt zPool rest)
        (fun q hq => let hqc := normAnt_validCanon zPool rest hrest q hq; And.intro hqc.1 hqc.2.1)
        (normAnt_strictSorted zPool rest hrest)

/-- Semantic evaluation of a list of variable equality pairs. -/
def evalVarEqList {Z alpha : Type} (env : Sum Nat Z -> alpha)
    (ant : List (Prod (Sum Nat Z) (Sum Nat Z))) : Prop :=
  forall p, Membership.mem ant p -> env p.1 = env p.2

/-- Normalization preserves `evalVarEqList`. -/
theorem evalVarEqList_normAnt_iff {Z alpha : Type} [DecidableEq Z] (zPool : List Z)
    (env : Sum Nat Z -> alpha) (raw : List (Prod (Sum Nat Z) (Sum Nat Z))) :
    evalVarEqList env (normAnt zPool raw) <-> evalVarEqList env raw := by
  constructor
  . intro h p hp
    by_cases heq : p.1 = p.2
    . rw [heq]
    . exact (eval_canonVarEq zPool env p.1 p.2).mp
        (h (canonVarEq zPool p.1 p.2) ((mem_normAnt_iff zPool raw _).mpr
          (Exists.intro p (And.intro hp (And.intro heq rfl)))))
  . intro h q hq
    cases (mem_normAnt_iff zPool raw q).mp hq with
    | intro p hp =>
      rw [hp.2.2]; exact (eval_canonVarEq zPool env p.1 p.2).mpr (h p hp.1)

/-- Consequent head of a flat Horn clause in Algorithm 2. -/
inductive HornHead (sig : Sig) (Z : Type) : Type where
  -- Empty consequent (falsehood, representing a negative Horn clause `Gamma -> bot`).
  | bot
  -- Variable equality consequent `a = b`.
  | varEq (a b : Sum Nat Z)
  -- Flat functional equality consequent `f(a_1, ..., a_h) = rhs`.
  | appEq (t : FlatApp sig (Sum Nat Z)) (rhs : Sum Nat Z)
  deriving DecidableEq

/-- A flat Horn clause `ant -> head` over existential variables `Sum.inl` and parameters `Sum.inr`. -/
structure HornClause (sig : Sig) (Z : Type) where
  -- Antecedent conjunction of variable equalities `a_i = b_i`.
  ant : List (Prod (Sum Nat Z) (Sum Nat Z))
  -- At most one positive flat equality consequent (or `bot`).
  head : HornHead sig Z
  deriving DecidableEq

/-- Semantic evaluation of a `HornHead`. -/
def evalHornHead {sig : Sig} {Z : Type} (M : Struct sig) (env : Sum Nat Z -> M.Carrier) :
    HornHead sig Z -> Prop
  | .bot => False
  | .varEq a b => env a = env b
  | .appEq t rhs => evalFlatApp M env t = env rhs

/-- Semantic evaluation of a `HornClause`. -/
def evalHornClause {sig : Sig} {Z : Type} (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (c : HornClause sig Z) : Prop :=
  evalVarEqList env c.ant -> evalHornHead M env c.head

/-- Semantic evaluation of a list of Horn clauses. -/
def evalClauseList {sig : Sig} {Z : Type} (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (S : List (HornClause sig Z)) : Prop :=
  forall c, Membership.mem S c -> evalHornClause M env c

/-- Quantifier-free formula encoding a list of variable equalities. -/
def varEqListToQF {sig : Sig} {Z : Type} (ant : List (Prod (Sum Nat Z) (Sum Nat Z))) :
    QFForm sig (Sum Nat Z) :=
  QFForm.conj (ant.map (fun p => QFForm.eq (.var p.1) (.var p.2)))

/-- Semantic equivalence of `varEqListToQF` with `evalVarEqList`. -/
theorem evalQF_varEqListToQF {sig : Sig} {Z : Type} (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (ant : List (Prod (Sum Nat Z) (Sum Nat Z))) :
    evalQF M env (varEqListToQF ant) <-> evalVarEqList env ant := by
  unfold varEqListToQF evalVarEqList
  rw [evalQF_conj]
  constructor
  . intro h p hp
    exact h (.eq (.var p.1) (.var p.2)) (List.mem_map.mpr (Exists.intro p (And.intro hp rfl)))
  . intro h phi hphi
    cases List.mem_map.mp hphi with
    | intro p hp => rw [<- hp.2]; exact h p hp.1

/-- Quantifier-free formula encoding a `HornHead`. -/
def hornHeadToQF {sig : Sig} {Z : Type} : HornHead sig Z -> QFForm sig (Sum Nat Z)
  | .bot => .bot
  | .varEq a b => .eq (.var a) (.var b)
  | .appEq t rhs => .eq t.toTerm (.var rhs)

/-- Quantifier-free formula encoding a `HornClause`. -/
def hornClauseToQF {sig : Sig} {Z : Type} (c : HornClause sig Z) : QFForm sig (Sum Nat Z) :=
  .imp (varEqListToQF c.ant) (hornHeadToQF c.head)

/-- Semantic equivalence of `hornClauseToQF` with `evalHornClause`. -/
theorem evalQF_hornClauseToQF {sig : Sig} {Z : Type} (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (c : HornClause sig Z) :
    evalQF M env (hornClauseToQF c) <-> evalHornClause M env c := by
  unfold hornClauseToQF evalHornClause
  simp only [evalQF, evalQF_varEqListToQF]
  cases c.head with
  | bot => exact Iff.rfl
  | varEq a b => exact Iff.rfl
  | appEq t rhs => simp only [hornHeadToQF, evalHornHead, evalQF, evalFlatApp_eq_evalTerm]; exact Iff.rfl

/-- Canonical well-formedness predicate for a normalized `HornClause` relative to `zPool`. -/
def ClauseNorm {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z) (c : HornClause sig Z) : Prop :=
  StrictSorted zPool c.ant /\
  (forall p, Membership.mem c.ant p -> ValidCanonPair zPool p) /\
  match c.head with
  | .bot => True
  | .varEq a b => ValidCanonPair zPool (a, b)
  | .appEq t rhs => (forall i, ValidCondVar zPool (t.args i)) /\ ValidCondVar zPool rhs

/-- Subsumption relation on Horn clauses: `c1` subsumes `c2` when `c1.ant` is a subset of `c2.ant`
and either `c1.head = c2.head` or `c1.head = .bot`. -/
def Subsumes {sig : Sig} {Z : Type} (c1 c2 : HornClause sig Z) : Prop :=
  (forall p, Membership.mem c1.ant p -> Membership.mem c2.ant p) /\
  (c1.head = c2.head \/ c1.head = .bot)

/-- Decidable Boolean test for `Subsumes`. -/
def subsumesBool {sig : Sig} {Z : Type} [DecidableEq Z] (c1 c2 : HornClause sig Z) : Bool :=
  c1.ant.all (fun p => c2.ant.any (fun q => decide (q = p))) &&
  (decide (c1.head = c2.head) || decide (c1.head = .bot))

/-- Equivalence of `subsumesBool` with `Subsumes`. -/
theorem subsumesBool_eq_true_iff {sig : Sig} {Z : Type} [DecidableEq Z] (c1 c2 : HornClause sig Z) :
    subsumesBool c1 c2 = true <-> Subsumes c1 c2 := by
  unfold subsumesBool Subsumes
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  . intro h
    refine And.intro (fun p hp => ?_) h.2
    cases h.1 p hp with
    | intro q hq => rw [<- hq.2]; exact hq.1
  . intro h
    exact And.intro (fun p hp => Exists.intro p (And.intro (h.1 p hp) rfl)) h.2

/-- Reflexivity of `Subsumes`. -/
theorem subsumes_refl {sig : Sig} {Z : Type} (c : HornClause sig Z) : Subsumes c c :=
  And.intro (fun _ h => h) (Or.inl rfl)

/-- Transitivity of `Subsumes`. -/
theorem subsumes_trans {sig : Sig} {Z : Type} {c1 c2 c3 : HornClause sig Z}
    (h12 : Subsumes c1 c2) (h23 : Subsumes c2 c3) : Subsumes c1 c3 :=
  And.intro (fun p hp => h23.1 p (h12.1 p hp))
    (match h12.2 with
      | Or.inr hbot => Or.inr hbot
      | Or.inl heq => by rw [heq]; exact h23.2)

/-- Antisymmetry of `Subsumes` on normalized clauses. -/
theorem subsumes_antisymm {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z}
    {c1 c2 : HornClause sig Z} (hn1 : ClauseNorm zPool c1) (hn2 : ClauseNorm zPool c2)
    (h12 : Subsumes c1 c2) (h21 : Subsumes c2 c1) : c1 = c2 := by
  have hant : c1.ant = c2.ant :=
    strictSorted_eq_of_mem_iff zPool c1.ant c2.ant hn1.1 hn2.1
      (fun p => Iff.intro (h12.1 p) (h21.1 p))
  have hhead : c1.head = c2.head :=
    match h12.2, h21.2 with
    | Or.inl h, _ => h
    | _, Or.inl h => h.symm
    | Or.inr h1, Or.inr h2 => h1.trans h2.symm
  cases c1; cases c2; simp only at hant hhead; rw [hant, hhead]

/-- Semantic soundness of `Subsumes`: a subsuming clause logically implies the subsumed clause. -/
theorem subsumes_sound {sig : Sig} {Z : Type} {c1 c2 : HornClause sig Z}
    (hsub : Subsumes c1 c2) (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (h1 : evalHornClause M env c1) : evalHornClause M env c2 := by
  intro hant2
  have hh1 : evalHornHead M env c1.head := h1 (fun p hp => hant2 p (hsub.1 p hp))
  cases hsub.2 with
  | inl heq => rw [<- heq]; exact hh1
  | inr hbot => rw [hbot] at hh1; exact False.elim hh1

/-- Predicate stating that `c` is subsumed by some clause in `S`. -/
def SubsumedBy {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) (c : HornClause sig Z) : Prop :=
  Exists fun c0 => Membership.mem S c0 /\ Subsumes c0 c

/-- Decidable Boolean check for `SubsumedBy`. -/
def subsumedByBool {sig : Sig} {Z : Type} [DecidableEq Z]
    (S : List (HornClause sig Z)) (c : HornClause sig Z) : Bool :=
  S.any (fun c0 => subsumesBool c0 c)

/-- Equivalence of `subsumedByBool` with `SubsumedBy`. -/
theorem subsumedByBool_eq_true_iff {sig : Sig} {Z : Type} [DecidableEq Z]
    (S : List (HornClause sig Z)) (c : HornClause sig Z) :
    subsumedByBool S c = true <-> SubsumedBy S c := by
  unfold subsumedByBool SubsumedBy
  simp only [List.any_eq_true, subsumesBool_eq_true_iff]

/-- Measure strictly decreasing under proper subsumption between normalized clauses. -/
def clauseSubMeasure {sig : Sig} {Z : Type} (c : HornClause sig Z) : Nat :=
  2 * c.ant.length + match c.head with | .bot => 0 | _ => 1

/-- Proper subsumption between normalized clauses strictly decreases `clauseSubMeasure`. -/
theorem clauseSubMeasure_lt_of_strict_subsumes {sig : Sig} {Z : Type} [DecidableEq Z]
    {zPool : List Z} {c1 c2 : HornClause sig Z}
    (hn1 : ClauseNorm zPool c1) (hn2 : ClauseNorm zPool c2)
    (hsub : Subsumes c1 c2) (hne : Not (c1 = c2)) :
    clauseSubMeasure c1 < clauseSubMeasure c2 := by
  have hnd1 := strictSorted_nodup zPool c1.ant hn1.1
  by_cases hant : c1.ant = c2.ant
  . have hhead_ne : Not (c1.head = c2.head) := fun hh => hne (by
      cases c1; cases c2; simp only at hant hh; rw [hant, hh])
    have hbot : c1.head = .bot := match hsub.2 with
      | Or.inl hh => False.elim (hhead_ne hh)
      | Or.inr hb => hb
    unfold clauseSubMeasure
    rw [hant, hbot]
    cases hc2 : c2.head with
    | bot => rw [hc2] at hhead_ne; exact False.elim (hhead_ne hbot)
    | varEq _ _ => dsimp only; omega
    | appEq _ _ => dsimp only; omega
  . have hstrict : Exists fun q => Membership.mem c2.ant q /\ Not (Membership.mem c1.ant q) :=
      Classical.byContradiction (fun hno => hant (strictSorted_eq_of_mem_iff zPool c1.ant c2.ant
        hn1.1 hn2.1 (fun q => Iff.intro (hsub.1 q) (fun h2 =>
          Classical.byContradiction (fun h1 => hno (Exists.intro q (And.intro h2 h1)))))))
    have hlt := nodup_length_lt_of_ssubset c1.ant c2.ant hnd1 hsub.1 hstrict
    unfold clauseSubMeasure
    cases c1.head <;> cases c2.head <;> dsimp only <;> omega

/-- Filtering a `Nodup` list preserves `Nodup`. -/
theorem nodup_filter {alpha : Type} (p : alpha -> Bool) :
    (l : List alpha) -> l.Nodup -> (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    have hc := List.nodup_cons.mp hnd
    unfold List.filter
    cases hp : p a with
    | false => exact nodup_filter p rest hc.2
    | true =>
      exact List.nodup_cons.mpr (And.intro
        (fun hmem => hc.1 (List.mem_filter.mp hmem).1)
        (nodup_filter p rest hc.2))

/-- Remove all properly subsumed clauses from `S`, yielding an irredundant deduplicated list. -/
def pruneSubsumed {sig : Sig} {Z : Type} [DecidableEq Z] (S : List (HornClause sig Z)) :
    List (HornClause sig Z) :=
  (dedup S).filter (fun c => !(S.any (fun c' => subsumesBool c' c && !(decide (c' = c)))))

/-- `pruneSubsumed S` is a subset of `S`. -/
theorem pruneSubsumed_subset {sig : Sig} {Z : Type} [DecidableEq Z]
    (S : List (HornClause sig Z)) {c : HornClause sig Z}
    (hc : Membership.mem (pruneSubsumed S) c) : Membership.mem S c :=
  (mem_dedup S c).mp (List.mem_filter.mp hc).1

/-- `pruneSubsumed S` has no duplicate clauses. -/
theorem pruneSubsumed_nodup {sig : Sig} {Z : Type} [DecidableEq Z]
    (S : List (HornClause sig Z)) : (pruneSubsumed S).Nodup :=
  nodup_filter _ (dedup S) (nodup_dedup S)

/-- No two distinct clauses in `pruneSubsumed S` subsume one another. -/
theorem pruneSubsumed_irredundant {sig : Sig} {Z : Type} [DecidableEq Z]
    (S : List (HornClause sig Z)) {c1 c2 : HornClause sig Z}
    (h1 : Membership.mem (pruneSubsumed S) c1) (h2 : Membership.mem (pruneSubsumed S) c2)
    (hne : Not (c1 = c2)) : Not (Subsumes c1 c2) := by
  intro hsub
  have hf := (List.mem_filter.mp h2).2
  have hany : S.any (fun c' => subsumesBool c' c2 && !(decide (c' = c2))) = true :=
    List.any_eq_true.mpr (Exists.intro c1 (And.intro (pruneSubsumed_subset S h1) (by
      simp only [Bool.and_eq_true, subsumesBool_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
      exact And.intro hsub hne)))
  rw [hany] at hf; cases hf

/-- Every clause in a normalized list `S` is subsumed by some clause in `pruneSubsumed S`. -/
theorem pruneSubsumed_covers {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z}
    (S : List (HornClause sig Z)) (hnorm : forall c, Membership.mem S c -> ClauseNorm zPool c) :
    forall c, Membership.mem S c -> SubsumedBy (pruneSubsumed S) c := by
  intro c hc
  have haux : forall n c, clauseSubMeasure c = n -> Membership.mem S c ->
      SubsumedBy (pruneSubsumed S) c := by
    intro n
    refine Nat.strongRecOn (motive := fun m => forall c, clauseSubMeasure c = m ->
      Membership.mem S c -> SubsumedBy (pruneSubsumed S) c) n (fun m ih c hm hcm => ?_)
    by_cases hany : S.any (fun c' => subsumesBool c' c && !(decide (c' = c))) = true
    . cases List.any_eq_true.mp hany with
      | intro c' hc' =>
        simp only [Bool.and_eq_true, subsumesBool_eq_true_iff, Bool.not_eq_true',
          decide_eq_false_iff_not] at hc'
        have hlt : clauseSubMeasure c' < m := by
          rw [<- hm]; exact clauseSubMeasure_lt_of_strict_subsumes (hnorm c' hc'.1) (hnorm c hcm)
            hc'.2.1 hc'.2.2
        cases ih (clauseSubMeasure c') hlt c' rfl hc'.1 with
        | intro c0 hc0 =>
          exact Exists.intro c0 (And.intro hc0.1 (subsumes_trans hc0.2 hc'.2.1))
    . have hfalse : S.any (fun c' => subsumesBool c' c && !(decide (c' = c))) = false := by
        cases h : S.any (fun c' => subsumesBool c' c && !(decide (c' = c))) with
        | false => rfl
        | true => exact False.elim (hany h)
      refine Exists.intro c (And.intro ?_ (subsumes_refl c))
      exact List.mem_filter.mpr (And.intro ((mem_dedup S c).mpr hcm) (by simp [hfalse]))
  exact haux (clauseSubMeasure c) c rfl hc

/-! ## Section 2: Step 1 & Step 2 Saturation, Finite-Universe Termination, and Lemma 5.3 -/

/-- Parameter pool extracted from a flat constraint `lits`. -/
def condZPool {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) : List Z :=
  dedup (lits.flatMap (fun l => l.varList.filterMap (fun v => match v with
    | .inr z => some z | .inl _ => none)))

/-- Existential variable index pool extracted from a flat constraint `lits`. -/
def condEPool {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) : List Nat :=
  dedup (lits.flatMap (fun l => l.varList.filterMap (fun v => match v with
    | .inl k => some k | .inr _ => none)))

/-- Function symbol pool extracted from a flat constraint `lits`. -/
def condSymPool {sig : Sig} {Z : Type}
    (lits : List (FlatLit sig (Sum Nat Z))) : List sig.Sym :=
  dedup (lits.filterMap (fun l => match l with | .appEq t _ => some t.sym | _ => none))

/-- Membership of a variable inside `ePool` / `zPool`. -/
def VarInPool {Z : Type} (ePool : List Nat) (zPool : List Z) : Sum Nat Z -> Prop
  | .inl k => Membership.mem ePool k
  | .inr z => Membership.mem zPool z

/-- Every `VarInPool` variable is a `ValidCondVar`. -/
theorem validCondVar_of_varInPool {Z : Type} {ePool : List Nat} {zPool : List Z} {v : Sum Nat Z}
    (h : VarInPool ePool zPool v) : ValidCondVar zPool v := by
  cases v with
  | inl _ => trivial
  | inr _ => exact h

/-- Every variable occurring in a literal of `lits` belongs to `VarInPool (condEPool lits) (condZPool lits)`. -/
theorem varInPool_of_mem_lits {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) {l : FlatLit sig (Sum Nat Z)} (hl : Membership.mem lits l)
    {v : Sum Nat Z} (hv : Membership.mem l.varList v) :
    VarInPool (condEPool lits) (condZPool lits) v := by
  cases v with
  | inl k =>
    unfold VarInPool condEPool; dsimp only
    rw [mem_dedup, List.mem_flatMap]
    exact Exists.intro l (And.intro hl (List.mem_filterMap.mpr (Exists.intro (.inl k) (And.intro hv rfl))))
  | inr z =>
    unfold VarInPool condZPool; dsimp only
    rw [mem_dedup, List.mem_flatMap]
    exact Exists.intro l (And.intro hl (List.mem_filterMap.mpr (Exists.intro (.inr z) (And.intro hv rfl))))

/-- Every function symbol in an `.appEq` literal of `lits` belongs to `condSymPool lits`. -/
theorem mem_condSymPool_of_mem_lits {sig : Sig} {Z : Type}
    (lits : List (FlatLit sig (Sum Nat Z))) {t : FlatApp sig (Sum Nat Z)} {rhs : Sum Nat Z}
    (hl : Membership.mem lits (.appEq t rhs)) :
    Membership.mem (condSymPool lits) t.sym := by
  unfold condSymPool
  rw [mem_dedup, List.mem_filterMap]
  exact Exists.intro (.appEq t rhs) (And.intro hl rfl)

/-- Predicate stating that all variables and function symbols of a clause lie in the given pools. -/
def ClauseInPool {sig : Sig} {Z : Type} (ePool : List Nat) (zPool : List Z)
    (symPool : List sig.Sym) (c : HornClause sig Z) : Prop :=
  (forall p, Membership.mem c.ant p -> VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2) /\
  match c.head with
  | .bot => True
  | .varEq a b => VarInPool ePool zPool a /\ VarInPool ePool zPool b
  | .appEq t rhs =>
    Membership.mem symPool t.sym /\
    (forall i, VarInPool ePool zPool (t.args i)) /\ VarInPool ePool zPool rhs

/-- Translate a single input flat literal into an initial canonical Horn clause (dropping trivial
identities `a = a`). -/
def litToClause {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z) :
    FlatLit sig (Sum Nat Z) -> Option (HornClause sig Z)
  | .appEq t rhs => some { ant := [], head := .appEq t rhs }
  | .varEq a b =>
    if a = b then none
    else let p := canonVarEq zPool a b; some { ant := [], head := .varEq p.1 p.2 }
  | .varNeq a b =>
    if a = b then some { ant := [], head := .bot }
    else some { ant := [canonVarEq zPool a b], head := .bot }

/-- Step 1 congruence clause generated from a pair of flat functional equalities with the same
function symbol and distinct right-hand sides (Paper Eq. (3)). -/
def appPairClause {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (t1 : FlatApp sig (Sum Nat Z)) (r1 : Sum Nat Z)
    (t2 : FlatApp sig (Sum Nat Z)) (r2 : Sum Nat Z) : Option (HornClause sig Z) :=
  match decEq t1.sym t2.sym with
  | isFalse _ => none
  | isTrue hsym =>
    if r1 = r2 then none
    else
      let rawEqs := finToList (fun i : Fin (sig.arity t1.sym) =>
        (t1.args i, t2.args (Fin.cast (congrArg sig.arity hsym) i)))
      let p := canonVarEq zPool r1 r2
      some { ant := normAnt zPool rawEqs, head := .varEq p.1 p.2 }

/-- Complete Step 1 clause set `S_2` obtained from flat input literals `lits` by encoding each
input literal and adding all congruence Horn clauses `a_1 = a'_1, ..., a_h = a'_h -> b = b'`. -/
def step1Clauses {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (lits : List (FlatLit sig (Sum Nat Z))) : List (HornClause sig Z) :=
  let base := lits.filterMap (litToClause zPool)
  let pairs := lits.flatMap (fun l1 =>
    match l1 with
    | .appEq t1 r1 =>
      lits.filterMap (fun l2 =>
        match l2 with
        | .appEq t2 r2 => appPairClause zPool t1 r1 t2 r2
        | _ => none)
    | _ => [])
  dedup (base ++ pairs)

/-- Every clause in `step1Clauses zPool lits` is semantically implied by `lits`. -/
theorem step1Clauses_sound {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (lits : List (FlatLit sig (Sum Nat Z))) (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (hlits : evalFlatList M env lits) :
    evalClauseList M env (step1Clauses zPool lits) := by
  intro c hc
  unfold step1Clauses at hc
  rw [mem_dedup, List.mem_append] at hc
  cases hc with
  | inl hbase =>
    cases List.mem_filterMap.mp hbase with
    | intro l hl =>
      have hlM := hlits l hl.1
      cases l with
      | appEq t rhs =>
        have hce : c = { ant := [], head := .appEq t rhs } := (Option.some.inj hl.2).symm
        rw [hce]; intro _; exact hlM
      | varEq a b =>
        unfold litToClause at hl
        by_cases hab : a = b
        . simp only [hab, ite_true] at hl; cases hl.2
        . simp only [hab, ite_false] at hl
          have hce : c = { ant := [], head := .varEq (canonVarEq zPool a b).1 (canonVarEq zPool a b).2 } :=
            (Option.some.inj hl.2).symm
          rw [hce]; intro _
          exact (eval_canonVarEq zPool env a b).mpr hlM
      | varNeq a b =>
        unfold litToClause at hl
        by_cases hab : a = b
        . simp only [hab, ite_true] at hl
          have hce : c = { ant := [], head := .bot } := (Option.some.inj hl.2).symm
          rw [hce]; intro _; rw [hab] at hlM; exact hlM rfl
        . simp only [hab, ite_false] at hl
          have hce : c = { ant := [canonVarEq zPool a b], head := .bot } := (Option.some.inj hl.2).symm
          rw [hce]; intro hant
          exact hlM ((eval_canonVarEq zPool env a b).mp (hant _ (List.mem_cons_self ..)))
  | inr hpairs =>
    cases List.mem_flatMap.mp hpairs with
    | intro l1 hl1 =>
      cases l1 with
      | varEq _ _ => cases hl1.2
      | varNeq _ _ => cases hl1.2
      | appEq t1 r1 =>
        cases List.mem_filterMap.mp hl1.2 with
        | intro l2 hl2 =>
          cases l2 with
          | varEq _ _ => cases hl2.2
          | varNeq _ _ => cases hl2.2
          | appEq t2 r2 =>
            dsimp only at hl2; unfold appPairClause at hl2
            cases hdec : decEq t1.sym t2.sym with
            | isFalse _ => rw [hdec] at hl2; cases hl2.2
            | isTrue hsym =>
              rw [hdec] at hl2
              by_cases hr : r1 = r2
              . simp only [hr, ite_true] at hl2; cases hl2.2
              . simp only [hr, ite_false] at hl2
                have hce := (Option.some.inj hl2.2).symm
                rw [hce]; intro hant
                have hraw := (evalVarEqList_normAnt_iff zPool env _).mp hant
                have h1 := hlits (.appEq t1 r1) hl1.1
                have h2 := hlits (.appEq t2 r2) hl2.1
                cases t1 with
                | mk f1 a1 =>
                  cases t2 with
                  | mk f2 a2 =>
                    simp only at hsym
                    subst hsym
                    have harg : (fun i => env (a1 i)) = (fun i => env (a2 i)) := by
                      funext i
                      exact hraw (a1 i, a2 i) ((mem_finToList _ _).mpr (Exists.intro i rfl))
                    have heq : env r1 = env r2 := by
                      simp only [evalFlatLit, evalFlatApp] at h1 h2
                      rw [<- h1, <- h2, harg]
                    exact (eval_canonVarEq zPool env r1 r2).mpr heq

/-- Every clause in `step1Clauses (condZPool lits) lits` satisfies `ClauseNorm` and `ClauseInPool`. -/
theorem step1Clauses_norm_inPool {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) :
    forall c, Membership.mem (step1Clauses (condZPool lits) lits) c ->
      ClauseNorm (condZPool lits) c /\ ClauseInPool (condEPool lits) (condZPool lits) (condSymPool lits) c := by
  let zPool := condZPool lits
  let ePool := condEPool lits
  let symPool := condSymPool lits
  intro c hc
  unfold step1Clauses at hc
  rw [mem_dedup, List.mem_append] at hc
  cases hc with
  | inl hbase =>
    cases List.mem_filterMap.mp hbase with
    | intro l hl =>
      cases l with
      | appEq t rhs =>
        have hce := (Option.some.inj hl.2).symm; rw [hce]
        have hrhs : VarInPool ePool zPool rhs :=
          varInPool_of_mem_lits lits hl.1 (by simp [FlatLit.varList])
        have hargs : forall i, VarInPool ePool zPool (t.args i) := fun i =>
          varInPool_of_mem_lits lits hl.1 (by
            simp only [FlatLit.varList, List.mem_cons, mem_finToList]
            exact Or.inr (Exists.intro i rfl))
        exact And.intro
          (And.intro trivial (And.intro (fun _ h => by cases h)
            (And.intro (fun i => validCondVar_of_varInPool (hargs i)) (validCondVar_of_varInPool hrhs))))
          (And.intro (fun _ h => by cases h)
            (And.intro (mem_condSymPool_of_mem_lits lits hl.1) (And.intro hargs hrhs)))
      | varEq a b =>
        unfold litToClause at hl
        by_cases hab : a = b
        . simp only [hab, ite_true] at hl; cases hl.2
        . simp only [hab, ite_false] at hl
          have hce := (Option.some.inj hl.2).symm; rw [hce]
          have ha : VarInPool ePool zPool a := varInPool_of_mem_lits lits hl.1 (by simp [FlatLit.varList])
          have hb : VarInPool ePool zPool b := varInPool_of_mem_lits lits hl.1 (by simp [FlatLit.varList])
          have hcp := validCanonPair_canonVarEq zPool (validCondVar_of_varInPool ha)
            (validCondVar_of_varInPool hb) hab
          have hp_in : VarInPool ePool zPool (canonVarEq zPool a b).1 /\
              VarInPool ePool zPool (canonVarEq zPool a b).2 := by
            unfold canonVarEq; by_cases hlt : varRank zPool b < varRank zPool a
            . simp only [hlt, ite_true]; exact And.intro ha hb
            . simp only [hlt, ite_false]; exact And.intro hb ha
          exact And.intro (And.intro trivial (And.intro (fun _ h => by cases h) hcp))
            (And.intro (fun _ h => by cases h) hp_in)
      | varNeq a b =>
        unfold litToClause at hl
        by_cases hab : a = b
        . simp only [hab, ite_true] at hl
          have hce := (Option.some.inj hl.2).symm; rw [hce]
          exact And.intro (And.intro trivial (And.intro (fun _ h => by cases h) trivial))
            (And.intro (fun _ h => by cases h) trivial)
        . simp only [hab, ite_false] at hl
          have hce := (Option.some.inj hl.2).symm; rw [hce]
          have ha : VarInPool ePool zPool a := varInPool_of_mem_lits lits hl.1 (by simp [FlatLit.varList])
          have hb : VarInPool ePool zPool b := varInPool_of_mem_lits lits hl.1 (by simp [FlatLit.varList])
          have hcp := validCanonPair_canonVarEq zPool (validCondVar_of_varInPool ha)
            (validCondVar_of_varInPool hb) hab
          have hp_in : VarInPool ePool zPool (canonVarEq zPool a b).1 /\
              VarInPool ePool zPool (canonVarEq zPool a b).2 := by
            unfold canonVarEq; by_cases hlt : varRank zPool b < varRank zPool a
            . simp only [hlt, ite_true]; exact And.intro ha hb
            . simp only [hlt, ite_false]; exact And.intro hb ha
          exact And.intro
            (And.intro (And.intro (fun _ h => by cases h) trivial)
              (And.intro (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hcp) trivial))
            (And.intro (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hp_in) trivial)
  | inr hpairs =>
    cases List.mem_flatMap.mp hpairs with
    | intro l1 hl1 =>
      cases l1 with
      | varEq _ _ => cases hl1.2
      | varNeq _ _ => cases hl1.2
      | appEq t1 r1 =>
        cases List.mem_filterMap.mp hl1.2 with
        | intro l2 hl2 =>
          cases l2 with
          | varEq _ _ => cases hl2.2
          | varNeq _ _ => cases hl2.2
          | appEq t2 r2 =>
            dsimp only at hl2; unfold appPairClause at hl2
            cases hdec : decEq t1.sym t2.sym with
            | isFalse _ => rw [hdec] at hl2; cases hl2.2
            | isTrue hsym =>
              rw [hdec] at hl2
              by_cases hr : r1 = r2
              . simp only [hr, ite_true] at hl2; cases hl2.2
              . simp only [hr, ite_false] at hl2
                have hce := (Option.some.inj hl2.2).symm; rw [hce]
                have hr1 : VarInPool ePool zPool r1 := varInPool_of_mem_lits lits hl1.1 (by simp [FlatLit.varList])
                have hr2 : VarInPool ePool zPool r2 := varInPool_of_mem_lits lits hl2.1 (by simp [FlatLit.varList])
                have hraw_in : forall p, Membership.mem
                    (finToList (fun i : Fin (sig.arity t1.sym) =>
                      (t1.args i, t2.args (Fin.cast (congrArg sig.arity hsym) i)))) p ->
                    VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2 := by
                  intro p hp
                  cases (mem_finToList _ _).mp hp with
                  | intro i hi =>
                    rw [<- hi]
                    refine And.intro (varInPool_of_mem_lits lits hl1.1 ?_)
                      (varInPool_of_mem_lits lits hl2.1 ?_)
                    . simp only [FlatLit.varList, List.mem_cons, mem_finToList]
                      exact Or.inr (Exists.intro i rfl)
                    . simp only [FlatLit.varList, List.mem_cons, mem_finToList]
                      exact Or.inr (Exists.intro (Fin.cast (congrArg sig.arity hsym) i) rfl)
                have hraw_val : forall p, Membership.mem
                    (finToList (fun i : Fin (sig.arity t1.sym) =>
                      (t1.args i, t2.args (Fin.cast (congrArg sig.arity hsym) i)))) p ->
                    ValidCondVar zPool p.1 /\ ValidCondVar zPool p.2 := fun p hp =>
                  And.intro (validCondVar_of_varInPool (hraw_in p hp).1)
                    (validCondVar_of_varInPool (hraw_in p hp).2)
                have hcp := validCanonPair_canonVarEq zPool (validCondVar_of_varInPool hr1)
                  (validCondVar_of_varInPool hr2) hr
                have hp_in : VarInPool ePool zPool (canonVarEq zPool r1 r2).1 /\
                    VarInPool ePool zPool (canonVarEq zPool r1 r2).2 := by
                  unfold canonVarEq; by_cases hlt : varRank zPool r2 < varRank zPool r1
                  . simp only [hlt, ite_true]; exact And.intro hr1 hr2
                  . simp only [hlt, ite_false]; exact And.intro hr2 hr1
                refine And.intro
                  (And.intro (normAnt_strictSorted zPool _ hraw_val)
                    (And.intro (normAnt_validCanon zPool _ hraw_val) hcp))
                  (And.intro ?_ hp_in)
                intro q hq
                cases (mem_normAnt_iff zPool _ q).mp hq with
                | intro p hp =>
                  rw [hp.2.2]; unfold canonVarEq
                  by_cases hlt : varRank zPool p.2 < varRank zPool p.1
                  . simp only [hlt, ite_true]; exact hraw_in p hp.1
                  . simp only [hlt, ite_false]; exact And.intro (hraw_in p hp.1).2 (hraw_in p hp.1).1

/-- Helper: remove all occurrences of pair `q` from an antecedent list using `DecidableEq`. -/
def removePair {Z : Type} [DecidableEq Z] (q : Prod (Sum Nat Z) (Sum Nat Z))
    (l : List (Prod (Sum Nat Z) (Sum Nat Z))) : List (Prod (Sum Nat Z) (Sum Nat Z)) :=
  l.filter (fun x => !(decide (x = q)))

/-- Exact membership specification for `removePair`. -/
theorem mem_removePair_iff {Z : Type} [DecidableEq Z]
    (q : Prod (Sum Nat Z) (Sum Nat Z)) (l : List (Prod (Sum Nat Z) (Sum Nat Z)))
    (p : Prod (Sum Nat Z) (Sum Nat Z)) :
    Membership.mem (removePair q l) p <-> Membership.mem l p /\ Not (p = q) := by
  unfold removePair
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Helper: replace a single variable `.inl j` with `.inl i` (leaving all other variables fixed). -/
def substEVar {Z : Type} (j i : Nat) : Sum Nat Z -> Sum Nat Z
  | .inl k => if k = j then .inl i else .inl k
  | .inr z => .inr z

/-- Step 2 ordered rewriting rule of Algorithm 2 (Paper Sec. 4.1): using `r = (Gamma -> e_j = e_i)`
with `i < j`, rewrite one occurrence of `e_j` to `e_i` at position `p` in clause `C`, merging
`Gamma` into the normalized antecedent of `C[e_i]_p` (discarding tautological heads `e_i = e_i`). -/
inductive Step2Rewrite {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z) :
    HornClause sig Z -> HornClause sig Z -> HornClause sig Z -> Prop where
  -- Rewrite `e_j -> e_i` inside an antecedent equality `q` of `C`.
  | antPos {r C : HornClause sig Z} {j i : Nat}
      (hr : r.head = .varEq (.inl j) (.inl i)) (hij : i < j)
      {q : Prod (Sum Nat Z) (Sum Nat Z)} (hq : Membership.mem C.ant q)
      {u v : Sum Nat Z} (hquv : (q = (.inl j, u) /\ v = u) \/ (q = (u, .inl j) /\ v = u)) :
      Step2Rewrite zPool r C
        { ant := normAnt zPool (r.ant ++ ((.inl i, v) :: removePair q C.ant)), head := C.head }
  -- Rewrite `e_j -> e_i` inside a `.varEq` head of `C` (when the other side `u` differs from `e_i`).
  | headVarEq {r C : HornClause sig Z} {j i : Nat}
      (hr : r.head = .varEq (.inl j) (.inl i)) (hij : i < j)
      {u : Sum Nat Z} (hhead : C.head = .varEq (.inl j) u \/ C.head = .varEq u (.inl j))
      (hne : Not (u = .inl i)) :
      Step2Rewrite zPool r C
        { ant := normAnt zPool (r.ant ++ C.ant),
          head := .varEq (canonVarEq zPool (.inl i) u).1 (canonVarEq zPool (.inl i) u).2 }
  -- Rewrite `e_j -> e_i` at argument position `k` inside an `.appEq` head of `C`.
  | headAppArg {r C : HornClause sig Z} {j i : Nat}
      (hr : r.head = .varEq (.inl j) (.inl i)) (hij : i < j)
      {t : FlatApp sig (Sum Nat Z)} {rhs : Sum Nat Z}
      (hhead : C.head = .appEq t rhs) (k : Fin (sig.arity t.sym))
      (harg : t.args k = .inl j) :
      Step2Rewrite zPool r C
        { ant := normAnt zPool (r.ant ++ C.ant),
          head := .appEq (FlatApp.mk t.sym (finUpdate t.args k (.inl i))) rhs }
  -- Rewrite `e_j -> e_i` at the right-hand side of an `.appEq` head of `C`.
  | headAppRhs {r C : HornClause sig Z} {j i : Nat}
      (hr : r.head = .varEq (.inl j) (.inl i)) (hij : i < j)
      {t : FlatApp sig (Sum Nat Z)}
      (hhead : C.head = .appEq t (.inl j)) :
      Step2Rewrite zPool r C
        { ant := normAnt zPool (r.ant ++ C.ant), head := .appEq t (.inl i) }

/-- Soundness of `Step2Rewrite`: if `r` and `C` hold in `(M, env)`, so does `c'`. -/
theorem step2Rewrite_sound {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z}
    {r C c' : HornClause sig Z} (hstep : Step2Rewrite zPool r C c')
    (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (hrM : evalHornClause M env r) (hCM : evalHornClause M env C) :
    evalHornClause M env c' := by
  cases hstep with
  | @antPos j i hr _ q _ u v hquv =>
    intro hant
    have hraw := (evalVarEqList_normAnt_iff zPool env _).mp hant
    have hrAnt : evalVarEqList env r.ant := fun p hp => hraw p (List.mem_append_left _ hp)
    have hji : env (.inl j) = env (.inl i) := by
      have hh := hrM hrAnt; rw [hr] at hh; exact hh
    have hiv : env (.inl i) = env v := hraw _ (List.mem_append_right _ (List.mem_cons_self ..))
    have hCAnt : evalVarEqList env C.ant := fun p hp => by
      by_cases hpq : p = q
      . rw [hpq]
        cases hquv with
        | inl h1 => rw [h1.1, <- h1.2]; exact hji.trans hiv
        | inr h2 => rw [h2.1, <- h2.2]; exact (hji.trans hiv).symm
      . exact hraw p (List.mem_append_right _ (List.mem_cons_of_mem _
          ((mem_removePair_iff q C.ant p).mpr (And.intro hp hpq))))
    exact hCM hCAnt
  | @headVarEq j i hr _ u hhead _ =>
    intro hant
    have hraw := (evalVarEqList_normAnt_iff zPool env _).mp hant
    have hji : env (.inl j) = env (.inl i) := by
      have hh := hrM (fun p hp => hraw p (List.mem_append_left _ hp)); rw [hr] at hh; exact hh
    have hCh := hCM (fun p hp => hraw p (List.mem_append_right _ hp))
    have hiu : env (.inl i) = env u := by
      cases hhead with
      | inl h1 => rw [h1] at hCh; exact hji.symm.trans hCh
      | inr h2 => rw [h2] at hCh; exact hji.symm.trans hCh.symm
    exact (eval_canonVarEq zPool env (.inl i) u).mpr hiu
  | @headAppArg j i hr _ t rhs hhead k harg =>
    intro hant
    have hraw := (evalVarEqList_normAnt_iff zPool env _).mp hant
    have hji : env (.inl j) = env (.inl i) := by
      have hh := hrM (fun p hp => hraw p (List.mem_append_left _ hp)); rw [hr] at hh; exact hh
    have hCh := hCM (fun p hp => hraw p (List.mem_append_right _ hp))
    rw [hhead] at hCh
    simp only [evalHornHead, evalFlatApp] at hCh |-
    have hfun : (fun m => env (finUpdate t.args k (.inl i) m)) = (fun m => env (t.args m)) := by
      funext m
      by_cases hmk : m = k
      . rw [hmk, finUpdate_same, harg]; exact hji.symm
      . rw [finUpdate_ne _ _ hmk]
    rw [hfun]; exact hCh
  | @headAppRhs j i hr _ t hhead =>
    intro hant
    have hraw := (evalVarEqList_normAnt_iff zPool env _).mp hant
    have hji : env (.inl j) = env (.inl i) := by
      have hh := hrM (fun p hp => hraw p (List.mem_append_left _ hp)); rw [hr] at hh; exact hh
    have hCh := hCM (fun p hp => hraw p (List.mem_append_right _ hp))
    rw [hhead] at hCh
    exact hCh.trans hji

/-- `Step2Rewrite` preserves both `ClauseNorm` and `ClauseInPool`. -/
theorem step2Rewrite_norm_inPool {sig : Sig} {Z : Type} [DecidableEq Z]
    {ePool : List Nat} {zPool : List Z} {symPool : List sig.Sym}
    {r C c' : HornClause sig Z} (hstep : Step2Rewrite zPool r C c')
    (_hrn : ClauseNorm zPool r) (hrp : ClauseInPool ePool zPool symPool r)
    (hCn : ClauseNorm zPool C) (hCp : ClauseInPool ePool zPool symPool C) :
    ClauseNorm zPool c' /\ ClauseInPool ePool zPool symPool c' := by
  have hnorm_in : forall raw : List (Prod (Sum Nat Z) (Sum Nat Z)),
      (forall p, Membership.mem raw p -> VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2) ->
      StrictSorted zPool (normAnt zPool raw) /\
      (forall p, Membership.mem (normAnt zPool raw) p -> ValidCanonPair zPool p) /\
      (forall p, Membership.mem (normAnt zPool raw) p ->
        VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2) := by
    intro raw hraw
    have hval : forall p, Membership.mem raw p -> ValidCondVar zPool p.1 /\ ValidCondVar zPool p.2 :=
      fun p hp => And.intro (validCondVar_of_varInPool (hraw p hp).1)
        (validCondVar_of_varInPool (hraw p hp).2)
    refine And.intro (normAnt_strictSorted zPool raw hval)
      (And.intro (normAnt_validCanon zPool raw hval) (fun q hq => ?_))
    cases (mem_normAnt_iff zPool raw q).mp hq with
    | intro p hp =>
      rw [hp.2.2]; unfold canonVarEq
      by_cases hlt : varRank zPool p.2 < varRank zPool p.1
      . simp only [hlt, ite_true]; exact hraw p hp.1
      . simp only [hlt, ite_false]; exact And.intro (hraw p hp.1).2 (hraw p hp.1).1
  cases hstep with
  | @antPos j i hr _ q hq u v hquv =>
    have hiP : VarInPool ePool zPool (.inl i) := by
      have h2 := hrp.2; rw [hr] at h2; exact h2.2
    have hvP : VarInPool ePool zPool v := by
      have hqP := hCp.1 q hq
      cases hquv with
      | inl h1 => rw [h1.1] at hqP; rw [h1.2]; exact hqP.2
      | inr h2 => rw [h2.1] at hqP; rw [h2.2]; exact hqP.1
    have hraw : forall p, Membership.mem (r.ant ++ (.inl i, v) :: removePair q C.ant) p ->
        VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2 := by
      intro p hp
      cases List.mem_append.mp hp with
      | inl h1 => exact hrp.1 p h1
      | inr h2 =>
        cases List.mem_cons.mp h2 with
        | inl heq => rw [heq]; exact And.intro hiP hvP
        | inr her => exact hCp.1 p ((mem_removePair_iff q C.ant p).mp her).1
    have hni := hnorm_in _ hraw
    exact And.intro (And.intro hni.1 (And.intro hni.2.1 hCn.2.2))
      (And.intro hni.2.2 hCp.2)
  | @headVarEq j i hr _ u hhead hne =>
    have hiP : VarInPool ePool zPool (.inl i) := by
      have h2 := hrp.2; rw [hr] at h2; exact h2.2
    have huP : VarInPool ePool zPool u := by
      have h2 := hCp.2
      cases hhead with
      | inl h1 => rw [h1] at h2; exact h2.2
      | inr h2' => rw [h2'] at h2; exact h2.1
    have hraw : forall p, Membership.mem (r.ant ++ C.ant) p ->
        VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2 := fun p hp =>
      match List.mem_append.mp hp with | Or.inl h1 => hrp.1 p h1 | Or.inr h2 => hCp.1 p h2
    have hni := hnorm_in _ hraw
    have hcp := validCanonPair_canonVarEq zPool (show ValidCondVar zPool (.inl i) from trivial)
      (validCondVar_of_varInPool huP) (fun h => hne h.symm)
    have hp_in : VarInPool ePool zPool (canonVarEq zPool (.inl i) u).1 /\
        VarInPool ePool zPool (canonVarEq zPool (.inl i) u).2 := by
      unfold canonVarEq; by_cases hlt : varRank zPool u < varRank zPool (.inl i)
      . simp only [hlt, ite_true]; exact And.intro hiP huP
      . simp only [hlt, ite_false]; exact And.intro huP hiP
    exact And.intro (And.intro hni.1 (And.intro hni.2.1 hcp)) (And.intro hni.2.2 hp_in)
  | @headAppArg j i hr _ t rhs hhead k _ =>
    have hiP : VarInPool ePool zPool (.inl i) := by
      have h2 := hrp.2; rw [hr] at h2; exact h2.2
    have hC2 := hCp.2; rw [hhead] at hC2
    have hCn2 := hCn.2.2; rw [hhead] at hCn2
    have hraw : forall p, Membership.mem (r.ant ++ C.ant) p ->
        VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2 := fun p hp =>
      match List.mem_append.mp hp with | Or.inl h1 => hrp.1 p h1 | Or.inr h2 => hCp.1 p h2
    have hni := hnorm_in _ hraw
    have hargsP : forall m, VarInPool ePool zPool (finUpdate t.args k (.inl i) m) := fun m => by
      by_cases hmk : m = k
      . rw [hmk, finUpdate_same]; exact hiP
      . rw [finUpdate_ne _ _ hmk]; exact hC2.2.1 m
    exact And.intro
      (And.intro hni.1 (And.intro hni.2.1
        (And.intro (fun m => validCondVar_of_varInPool (hargsP m)) hCn2.2)))
      (And.intro hni.2.2 (And.intro hC2.1 (And.intro hargsP hC2.2.2)))
  | @headAppRhs j i hr _ t hhead =>
    have hiP : VarInPool ePool zPool (.inl i) := by
      have h2 := hrp.2; rw [hr] at h2; exact h2.2
    have hC2 := hCp.2; rw [hhead] at hC2
    have hCn2 := hCn.2.2; rw [hhead] at hCn2
    have hraw : forall p, Membership.mem (r.ant ++ C.ant) p ->
        VarInPool ePool zPool p.1 /\ VarInPool ePool zPool p.2 := fun p hp =>
      match List.mem_append.mp hp with | Or.inl h1 => hrp.1 p h1 | Or.inr h2 => hCp.1 p h2
    have hni := hnorm_in _ hraw
    exact And.intro
      (And.intro hni.1 (And.intro hni.2.1 (And.intro hCn2.1 trivial)))
      (And.intro hni.2.2 (And.intro hC2.1 (And.intro hC2.2.1 hiP)))

/-- Computable list of all one-step `Step2Rewrite` consequences of rule `r` applied to clause `C`. -/
def step2RewritesOf {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (r C : HornClause sig Z) : List (HornClause sig Z) :=
  match r.head with
  | .varEq (.inl j) (.inl i) =>
    if i < j then
      let antCands := C.ant.flatMap (fun q =>
        let c1 := if q.1 = .inl j then
            [{ ant := normAnt zPool (r.ant ++ ((.inl i, q.2) :: removePair q C.ant)), head := C.head }]
          else []
        let c2 := if q.2 = .inl j then
            [{ ant := normAnt zPool (r.ant ++ ((.inl i, q.1) :: removePair q C.ant)), head := C.head }]
          else []
        c1 ++ c2)
      let headCands := match C.head with
        | .bot => []
        | .varEq a b =>
          let c1 := if decide (a = .inl j) && !(decide (b = .inl i)) then
              let p := canonVarEq zPool (.inl i) b
              [{ ant := normAnt zPool (r.ant ++ C.ant), head := .varEq p.1 p.2 }]
            else []
          let c2 := if decide (b = .inl j) && !(decide (a = .inl i)) then
              let p := canonVarEq zPool (.inl i) a
              [{ ant := normAnt zPool (r.ant ++ C.ant), head := .varEq p.1 p.2 }]
            else []
          c1 ++ c2
        | .appEq t rhs =>
          let argCands := (List.finRange (sig.arity t.sym)).filterMap (fun k =>
            if t.args k = .inl j then
              some { ant := normAnt zPool (r.ant ++ C.ant),
                     head := .appEq (FlatApp.mk t.sym (finUpdate t.args k (.inl i))) rhs }
            else none)
          let rhsCands := if rhs = .inl j then
              [{ ant := normAnt zPool (r.ant ++ C.ant), head := .appEq t (.inl i) }]
            else []
          argCands ++ rhsCands
      antCands ++ headCands
    else []
  | _ => []

/-- Exact correspondence between `step2RewritesOf` and `Step2Rewrite`. -/
theorem mem_step2RewritesOf_iff {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (r C c' : HornClause sig Z) :
    Membership.mem (step2RewritesOf zPool r C) c' <-> Step2Rewrite zPool r C c' := by
  constructor
  . intro hmem
    unfold step2RewritesOf at hmem
    cases hr : r.head with
    | bot => rw [hr] at hmem; cases hmem
    | appEq _ _ => rw [hr] at hmem; cases hmem
    | varEq a b =>
      rw [hr] at hmem
      cases a with
      | inr _ => cases hmem
      | inl j =>
        cases b with
        | inr _ => cases hmem
        | inl i =>
          by_cases hij : i < j
          . simp only [hij, ite_true, List.mem_append] at hmem
            cases hmem with
            | inl hant =>
              cases List.mem_flatMap.mp hant with
              | intro q hq =>
                cases List.mem_append.mp hq.2 with
                | inl hc1 =>
                  by_cases hq1 : q.1 = .inl j
                  . simp only [hq1, ite_true, List.mem_singleton] at hc1
                    rw [hc1]
                    exact Step2Rewrite.antPos hr hij hq.1
                      (Or.inl (And.intro (Prod.ext hq1 rfl) rfl))
                  . simp only [hq1, ite_false] at hc1; cases hc1
                | inr hc2 =>
                  by_cases hq2 : q.2 = .inl j
                  . simp only [hq2, ite_true, List.mem_singleton] at hc2
                    rw [hc2]
                    exact Step2Rewrite.antPos hr hij hq.1
                      (Or.inr (And.intro (Prod.ext rfl hq2) rfl))
                  . simp only [hq2, ite_false] at hc2; cases hc2
            | inr hhead =>
              cases hCh : C.head with
              | bot => rw [hCh] at hhead; cases hhead
              | varEq x y =>
                rw [hCh] at hhead
                cases List.mem_append.mp hhead with
                | inl hc1 =>
                  by_cases h1 : x = .inl j /\ Not (y = .inl i)
                  . have hb1 : (decide (x = .inl j) && !(decide (y = .inl i))) = true := by
                      simp [h1.1, h1.2]
                    simp only [hb1, ite_true, List.mem_singleton] at hc1
                    rw [hc1]
                    exact Step2Rewrite.headVarEq hr hij (Or.inl (by rw [hCh, h1.1])) h1.2
                  . have hb1 : (decide (x = .inl j) && !(decide (y = .inl i))) = false := by
                      cases hx : decide (x = .inl j) <;> cases hy : decide (y = .inl i) <;> simp
                      exact False.elim (h1 (And.intro (of_decide_eq_true hx) (of_decide_eq_false hy)))
                    simp only [hb1, Bool.false_eq_true, ite_false] at hc1; cases hc1
                | inr hc2 =>
                  by_cases h2 : y = .inl j /\ Not (x = .inl i)
                  . have hb2 : (decide (y = .inl j) && !(decide (x = .inl i))) = true := by
                      simp [h2.1, h2.2]
                    simp only [hb2, ite_true, List.mem_singleton] at hc2
                    rw [hc2]
                    exact Step2Rewrite.headVarEq hr hij (Or.inr (by rw [hCh, h2.1])) h2.2
                  . have hb2 : (decide (y = .inl j) && !(decide (x = .inl i))) = false := by
                      cases hy : decide (y = .inl j) <;> cases hx : decide (x = .inl i) <;> simp
                      exact False.elim (h2 (And.intro (of_decide_eq_true hy) (of_decide_eq_false hx)))
                    simp only [hb2, Bool.false_eq_true, ite_false] at hc2; cases hc2
              | appEq t rhs =>
                rw [hCh] at hhead
                cases List.mem_append.mp hhead with
                | inl harg =>
                  cases List.mem_filterMap.mp harg with
                  | intro k hk =>
                    by_cases htk : t.args k = .inl j
                    . simp only [htk, ite_true] at hk
                      rw [<- Option.some.inj hk.2]
                      exact Step2Rewrite.headAppArg hr hij hCh k htk
                    . simp only [htk, ite_false] at hk; cases hk.2
                | inr hrhs =>
                  by_cases hreq : rhs = .inl j
                  . simp only [hreq, ite_true, List.mem_singleton] at hrhs
                    rw [hrhs]
                    exact Step2Rewrite.headAppRhs hr hij (by rw [hCh, hreq])
                  . simp only [hreq, ite_false] at hrhs; cases hrhs
          . simp only [hij, ite_false] at hmem; cases hmem
  . intro hstep
    cases hstep with
    | @antPos j i hr hij q hq u v hquv =>
      unfold step2RewritesOf; rw [hr]; simp only [hij, ite_true]
      apply List.mem_append_left
      refine List.mem_flatMap.mpr (Exists.intro q (And.intro hq ?_))
      cases hquv with
      | inl h1 =>
        apply List.mem_append_left
        rw [h1.1, h1.2]; simp
      | inr h2 =>
        apply List.mem_append_right
        rw [h2.1, h2.2]; simp
    | @headVarEq j i hr hij u hhead hne =>
      unfold step2RewritesOf; rw [hr]; simp only [hij, ite_true]
      apply List.mem_append_right
      cases hhead with
      | inl h1 =>
        rw [h1]; dsimp only; apply List.mem_append_left
        simp [hne]
      | inr h2 =>
        rw [h2]; dsimp only; apply List.mem_append_right
        simp [hne]
    | @headAppArg j i hr hij t rhs hhead k harg =>
      unfold step2RewritesOf; rw [hr]; simp only [hij, ite_true]
      apply List.mem_append_right; rw [hhead]
      apply List.mem_append_left
      refine List.mem_filterMap.mpr (Exists.intro k (And.intro (List.mem_finRange k) ?_))
      simp [harg]
    | headAppRhs hr hij hhead =>
      unfold step2RewritesOf; rw [hr]; simp only [hij, ite_true]
      apply List.mem_append_right; rw [hhead]
      apply List.mem_append_right; simp

/-- Find one Step 2 rewrite consequence of `S` not yet subsumed by `S`. -/
def findStep2New? {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (S : List (HornClause sig Z)) : Option (HornClause sig Z) :=
  S.findSome? (fun r =>
    S.findSome? (fun C =>
      (step2RewritesOf zPool r C).find? (fun c' => !(subsumedByBool S c'))))

/-- Helper: if `l.findSome? f = some y`, then some `x` in `l` satisfies `f x = some y`. -/
theorem findSome?_eq_some_mem {alpha beta : Type} (f : alpha -> Option beta) :
    (l : List alpha) -> {y : beta} -> l.findSome? f = some y ->
    Exists fun x => Membership.mem l x /\ f x = some y
  | [], _, h => by cases h
  | a :: rest, y, h => by
    unfold List.findSome? at h
    cases hf : f a with
    | some v =>
      rw [hf] at h
      exact Exists.intro a (And.intro (List.mem_cons_self ..) (hf.trans h))
    | none =>
      rw [hf] at h
      cases findSome?_eq_some_mem f rest h with
      | intro x hx => exact Exists.intro x (And.intro (List.mem_cons_of_mem _ hx.1) hx.2)

/-- Helper: if `l.findSome? f = none`, then `f x = none` for every `x` in `l`. -/
theorem findSome?_eq_none_forall {alpha beta : Type} (f : alpha -> Option beta) :
    (l : List alpha) -> l.findSome? f = none ->
    forall x, Membership.mem l x -> f x = none
  | [], _, _, h => by cases h
  | a :: rest, h, x, hx => by
    unfold List.findSome? at h
    cases hf : f a with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      cases List.mem_cons.mp hx with
      | inl hxa => rw [hxa]; exact hf
      | inr hxr => exact findSome?_eq_none_forall f rest h x hxr

/-- Specification of `findStep2New?`: `some c'` gives an unsubsumed Step 2 consequence; `none`
certifies closure of `S` under Step 2 modulo subsumption. -/
theorem findStep2New?_spec {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (S : List (HornClause sig Z)) :
    (forall c', findStep2New? zPool S = some c' ->
      (Exists fun r => Exists fun C => Membership.mem S r /\ Membership.mem S C /\
        Step2Rewrite zPool r C c') /\ Not (SubsumedBy S c')) /\
    (findStep2New? zPool S = none ->
      forall r C c', Membership.mem S r -> Membership.mem S C -> Step2Rewrite zPool r C c' ->
        SubsumedBy S c') := by
  constructor
  . intro c' hsome
    unfold findStep2New? at hsome
    cases findSome?_eq_some_mem _ S hsome with
    | intro r hr =>
      cases findSome?_eq_some_mem _ S hr.2 with
      | intro C hC =>
        have hfc := List.mem_of_find?_eq_some hC.2
        have hp := List.find?_some hC.2
        simp only [Bool.not_eq_true'] at hp
        exact And.intro
          (Exists.intro r (Exists.intro C (And.intro hr.1 (And.intro hC.1
            ((mem_step2RewritesOf_iff zPool r C c').mp hfc)))))
          (fun hsub => by rw [(subsumedByBool_eq_true_iff S c').mpr hsub] at hp; cases hp)
  . intro hnone r C c' hr hC hstep
    unfold findStep2New? at hnone
    have hrn := findSome?_eq_none_forall _ S hnone r hr
    have hCn := findSome?_eq_none_forall _ S hrn C hC
    have hfn := List.find?_eq_none.mp hCn c' ((mem_step2RewritesOf_iff zPool r C c').mpr hstep)
    cases hb : subsumedByBool S c' with
    | true => exact (subsumedByBool_eq_true_iff S c').mp hb
    | false => rw [hb] at hfn; simp at hfn

/-- Depth-indexed Step 2 derivation relation starting from `S_2`. The depth counts the number of
rewrites applied along the main clause spine `C -> c'`. -/
inductive Step2DerivN {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (S_2 : List (HornClause sig Z)) : Nat -> HornClause sig Z -> Prop where
  -- Base clause in `S_2`.
  | base {c : HornClause sig Z} : Membership.mem S_2 c -> Step2DerivN zPool S_2 0 c
  -- One Step 2 rewrite of `C` using an already-derivable rule `r`.
  | step {d1 d2 : Nat} {r C c' : HornClause sig Z} :
      Step2DerivN zPool S_2 d1 r -> Step2DerivN zPool S_2 d2 C ->
      Step2Rewrite zPool r C c' -> Step2DerivN zPool S_2 (d2 + 1) c'

/-- Unindexed Step 2 derivability. -/
def Step2Deriv {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z)
    (S_2 : List (HornClause sig Z)) (c : HornClause sig Z) : Prop :=
  Exists fun d => Step2DerivN zPool S_2 d c

/-- Every `Step2DerivN` clause is semantically implied by `S_2`. -/
theorem step2DerivN_sound {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z}
    {S_2 : List (HornClause sig Z)} {d : Nat} {c : HornClause sig Z}
    (h : Step2DerivN zPool S_2 d c) (M : Struct sig) (env : Sum Nat Z -> M.Carrier)
    (hS2 : evalClauseList M env S_2) : evalHornClause M env c := by
  induction h with
  | base hc => exact hS2 _ hc
  | step _ _ hstep ihr ihC => exact step2Rewrite_sound hstep M env ihr ihC

/-- Every `Step2DerivN` clause preserves `ClauseNorm` and `ClauseInPool`. -/
theorem step2DerivN_norm_inPool {sig : Sig} {Z : Type} [DecidableEq Z]
    {ePool : List Nat} {zPool : List Z} {symPool : List sig.Sym}
    {S_2 : List (HornClause sig Z)}
    (hS2 : forall c, Membership.mem S_2 c -> ClauseNorm zPool c /\ ClauseInPool ePool zPool symPool c)
    {d : Nat} {c : HornClause sig Z} (h : Step2DerivN zPool S_2 d c) :
    ClauseNorm zPool c /\ ClauseInPool ePool zPool symPool c := by
  induction h with
  | base hc => exact hS2 _ hc
  | step _ _ hstep ihr ihC =>
    exact step2Rewrite_norm_inPool hstep ihr.1 ihr.2 ihC.1 ihC.2

/-- Helper: `normAnt` preserves subset inclusion modulo `canonVarEq` when the raw lists are
normalized. -/
theorem normAnt_subset_of_raw_subset {Z : Type} [DecidableEq Z] (zPool : List Z)
    {raw1 raw2 : List (Prod (Sum Nat Z) (Sum Nat Z))}
    (h : forall p, Membership.mem raw1 p -> Not (p.1 = p.2) ->
      Exists fun q => Membership.mem raw2 q /\ Not (q.1 = q.2) /\
        canonVarEq zPool p.1 p.2 = canonVarEq zPool q.1 q.2) :
    forall x, Membership.mem (normAnt zPool raw1) x -> Membership.mem (normAnt zPool raw2) x := by
  intro x hx
  cases (mem_normAnt_iff zPool raw1 x).mp hx with
  | intro p hp =>
    cases h p hp.1 hp.2.1 with
    | intro q hq =>
      exact (mem_normAnt_iff zPool raw2 x).mpr
        (Exists.intro q (And.intro hq.1 (And.intro hq.2.1 (hp.2.2.trans hq.2.2))))

/-- Helper: every valid canonical pair `p` in `raw` belongs to `normAnt zPool raw`. -/
theorem mem_normAnt_of_validCanon {Z : Type} [DecidableEq Z] (zPool : List Z)
    {raw : List (Prod (Sum Nat Z) (Sum Nat Z))} {p : Prod (Sum Nat Z) (Sum Nat Z)}
    (hmem : Membership.mem raw p) (hvp : ValidCanonPair zPool p) :
    Membership.mem (normAnt zPool raw) p :=
  (mem_normAnt_iff zPool raw p).mpr
    (Exists.intro p (And.intro hmem (And.intro hvp.2.2.1 (canonVarEq_of_validCanonPair zPool hvp).symm)))

/-- Subsumption lifting for `Step2Rewrite`: if `S` is closed under `Step2Rewrite` modulo
`SubsumedBy` and contains clauses subsuming `r` and `C`, then `S` subsumes every Step 2 rewrite
consequence `c'` of `r` and `C`. -/
theorem step2_subsumes_lift {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z}
    {S : List (HornClause sig Z)}
    (hclosed : forall r0 C0 c0', Membership.mem S r0 -> Membership.mem S C0 ->
      Step2Rewrite zPool r0 C0 c0' -> SubsumedBy S c0')
    (hSnorm : forall c, Membership.mem S c -> ClauseNorm zPool c)
    {r C c' : HornClause sig Z} (_hCn : ClauseNorm zPool C)
    (hstep : Step2Rewrite zPool r C c')
    (hrS : SubsumedBy S r) (hCS : SubsumedBy S C) :
    SubsumedBy S c' := by
  cases hrS with
  | intro r0 hr0 =>
    cases hCS with
    | intro C0 hC0 =>
      have hr0n := hSnorm r0 hr0.1
      have hC0n := hSnorm C0 hC0.1
      have hsub_r0_ant : forall p, Membership.mem r0.ant p ->
          Membership.mem c'.ant p := fun p hp => by
        have hpr := hr0.2.1 p hp
        have hvp := hr0n.2.1 p hp
        cases hstep with
        | antPos _ _ _ _ =>
          exact mem_normAnt_of_validCanon zPool (List.mem_append_left _ hpr) hvp
        | headVarEq _ _ _ _ =>
          exact mem_normAnt_of_validCanon zPool (List.mem_append_left _ hpr) hvp
        | headAppArg _ _ _ _ _ =>
          exact mem_normAnt_of_validCanon zPool (List.mem_append_left _ hpr) hvp
        | headAppRhs _ _ _ =>
          exact mem_normAnt_of_validCanon zPool (List.mem_append_left _ hpr) hvp
      cases hr0.2.2 with
      | inr hr0bot =>
        exact Exists.intro r0 (And.intro hr0.1 (And.intro hsub_r0_ant (Or.inr hr0bot)))
      | inl hr0head =>
        cases hstep with
        | @antPos j i hr hij q hq u v hquv =>
          by_cases hqC0 : Membership.mem C0.ant q
          . have hstep0 : Step2Rewrite zPool r0 C0
                { ant := normAnt zPool (r0.ant ++ (.inl i, v) :: removePair q C0.ant), head := C0.head } :=
              Step2Rewrite.antPos (hr0head.trans hr) hij hqC0 hquv
            cases hclosed r0 C0 _ hr0.1 hC0.1 hstep0 with
            | intro d hd =>
              refine Exists.intro d (And.intro hd.1 (subsumes_trans hd.2 (And.intro ?_ hC0.2.2)))
              refine normAnt_subset_of_raw_subset zPool (fun p hp hpne => ?_)
              cases List.mem_append.mp hp with
              | inl h1 =>
                exact Exists.intro p (And.intro (List.mem_append_left _ (hr0.2.1 p h1))
                  (And.intro hpne rfl))
              | inr h2 =>
                cases List.mem_cons.mp h2 with
                | inl heq =>
                  exact Exists.intro p (And.intro
                    (List.mem_append_right _ (by rw [heq]; exact List.mem_cons_self ..))
                    (And.intro hpne rfl))
                | inr her =>
                  have hrm := (mem_removePair_iff q C0.ant p).mp her
                  exact Exists.intro p (And.intro
                    (List.mem_append_right _ (List.mem_cons_of_mem _
                      ((mem_removePair_iff q C.ant p).mpr (And.intro (hC0.2.1 p hrm.1) hrm.2))))
                    (And.intro hpne rfl))
          . refine Exists.intro C0 (And.intro hC0.1 (And.intro (fun p hp => ?_) hC0.2.2))
            have hpne : Not (p = q) := fun heq => hqC0 (by rw [<- heq]; exact hp)
            exact mem_normAnt_of_validCanon zPool
              (List.mem_append_right _ (List.mem_cons_of_mem _
                ((mem_removePair_iff q C.ant p).mpr (And.intro (hC0.2.1 p hp) hpne))))
              (hC0n.2.1 p hp)
        | @headVarEq j i hr hij u hhead hne =>
          cases hC0.2.2 with
          | inr hC0bot =>
            refine Exists.intro C0 (And.intro hC0.1 (And.intro (fun p hp => ?_) (Or.inr hC0bot)))
            exact mem_normAnt_of_validCanon zPool (List.mem_append_right _ (hC0.2.1 p hp)) (hC0n.2.1 p hp)
          | inl hC0head =>
            have hstep0 : Step2Rewrite zPool r0 C0
                { ant := normAnt zPool (r0.ant ++ C0.ant),
                  head := .varEq (canonVarEq zPool (.inl i) u).1 (canonVarEq zPool (.inl i) u).2 } :=
              Step2Rewrite.headVarEq (hr0head.trans hr) hij
                (match hhead with | Or.inl h => Or.inl (hC0head.trans h) | Or.inr h => Or.inr (hC0head.trans h))
                hne
            cases hclosed r0 C0 _ hr0.1 hC0.1 hstep0 with
            | intro d hd =>
              refine Exists.intro d (And.intro hd.1 (subsumes_trans hd.2 (And.intro ?_ (Or.inl rfl))))
              exact normAnt_subset_of_raw_subset zPool (fun p hp hpne =>
                match List.mem_append.mp hp with
                | Or.inl h1 => Exists.intro p (And.intro (List.mem_append_left _ (hr0.2.1 p h1)) (And.intro hpne rfl))
                | Or.inr h2 => Exists.intro p (And.intro (List.mem_append_right _ (hC0.2.1 p h2)) (And.intro hpne rfl)))
        | @headAppArg j i hr hij t rhs hhead k harg =>
          cases hC0.2.2 with
          | inr hC0bot =>
            refine Exists.intro C0 (And.intro hC0.1 (And.intro (fun p hp => ?_) (Or.inr hC0bot)))
            exact mem_normAnt_of_validCanon zPool (List.mem_append_right _ (hC0.2.1 p hp)) (hC0n.2.1 p hp)
          | inl hC0head =>
            have hstep0 : Step2Rewrite zPool r0 C0
                { ant := normAnt zPool (r0.ant ++ C0.ant),
                  head := .appEq (FlatApp.mk t.sym (finUpdate t.args k (.inl i))) rhs } :=
              Step2Rewrite.headAppArg (hr0head.trans hr) hij (hC0head.trans hhead) k harg
            cases hclosed r0 C0 _ hr0.1 hC0.1 hstep0 with
            | intro d hd =>
              refine Exists.intro d (And.intro hd.1 (subsumes_trans hd.2 (And.intro ?_ (Or.inl rfl))))
              exact normAnt_subset_of_raw_subset zPool (fun p hp hpne =>
                match List.mem_append.mp hp with
                | Or.inl h1 => Exists.intro p (And.intro (List.mem_append_left _ (hr0.2.1 p h1)) (And.intro hpne rfl))
                | Or.inr h2 => Exists.intro p (And.intro (List.mem_append_right _ (hC0.2.1 p h2)) (And.intro hpne rfl)))
        | @headAppRhs j i hr hij t hhead =>
          cases hC0.2.2 with
          | inr hC0bot =>
            refine Exists.intro C0 (And.intro hC0.1 (And.intro (fun p hp => ?_) (Or.inr hC0bot)))
            exact mem_normAnt_of_validCanon zPool (List.mem_append_right _ (hC0.2.1 p hp)) (hC0n.2.1 p hp)
          | inl hC0head =>
            have hstep0 : Step2Rewrite zPool r0 C0
                { ant := normAnt zPool (r0.ant ++ C0.ant), head := .appEq t (.inl i) } :=
              Step2Rewrite.headAppRhs (hr0head.trans hr) hij (hC0head.trans hhead)
            cases hclosed r0 C0 _ hr0.1 hC0.1 hstep0 with
            | intro d hd =>
              refine Exists.intro d (And.intro hd.1 (subsumes_trans hd.2 (And.intro ?_ (Or.inl rfl))))
              exact normAnt_subset_of_raw_subset zPool (fun p hp hpne =>
                match List.mem_append.mp hp with
                | Or.inl h1 => Exists.intro p (And.intro (List.mem_append_left _ (hr0.2.1 p h1)) (And.intro hpne rfl))
                | Or.inr h2 => Exists.intro p (And.intro (List.mem_append_right _ (hC0.2.1 p h2)) (And.intro hpne rfl)))

/-- Any list `S` containing `S_2` and closed under `Step2Rewrite` modulo `SubsumedBy` subsumes every
`Step2DerivN` clause. -/
theorem step2DerivN_subsumed_of_closed {sig : Sig} {Z : Type} [DecidableEq Z]
    {ePool : List Nat} {zPool : List Z} {symPool : List sig.Sym}
    {S_2 S : List (HornClause sig Z)}
    (hS2norm : forall c, Membership.mem S_2 c -> ClauseNorm zPool c /\ ClauseInPool ePool zPool symPool c)
    (hSnorm : forall c, Membership.mem S c -> ClauseNorm zPool c)
    (hS2sub : forall c, Membership.mem S_2 c -> SubsumedBy S c)
    (hclosed : forall r0 C0 c0', Membership.mem S r0 -> Membership.mem S C0 ->
      Step2Rewrite zPool r0 C0 c0' -> SubsumedBy S c0')
    {d : Nat} {c : HornClause sig Z} (h : Step2DerivN zPool S_2 d c) :
    SubsumedBy S c := by
  induction h with
  | base hc => exact hS2sub _ hc
  | step _ hC hstep ihr ihC =>
    exact step2_subsumes_lift hclosed hSnorm (step2DerivN_norm_inPool hS2norm hC).1 hstep ihr ihC

/-- All sublists of a list (preserving element order). -/
def sublists {alpha : Type} : List alpha -> List (List alpha)
  | [] => [[]]
  | x :: xs =>
    let ss := sublists xs
    ss ++ ss.map (fun s => x :: s)

/-- The empty list belongs to `sublists l`. -/
theorem nil_mem_sublists {alpha : Type} : (l : List alpha) -> Membership.mem (sublists l) []
  | [] => List.mem_cons_self ..
  | _ :: xs => List.mem_append_left _ (nil_mem_sublists xs)

/-- Every `StrictSorted` subset of a `StrictSorted` list `l` belongs to `sublists l`. -/
theorem mem_sublists_of_strictSorted_subset {Z : Type} [DecidableEq Z] (zPool : List Z) :
    (l s : List (Prod (Sum Nat Z) (Sum Nat Z))) ->
    StrictSorted zPool l -> StrictSorted zPool s ->
    (forall x, Membership.mem s x -> Membership.mem l x) ->
    Membership.mem (sublists l) s
  | [], [], _, _, _ => List.mem_cons_self ..
  | [], y :: _, _, _, hsub => False.elim (by cases hsub y (List.mem_cons_self ..))
  | x :: xs, [], _, _, _ => nil_mem_sublists (x :: xs)
  | x :: xs, y :: ys, hl, hs, hsub => by
    unfold sublists
    cases List.mem_cons.mp (hsub y (List.mem_cons_self ..)) with
    | inl hyx =>
      rw [hyx]
      apply List.mem_append_right
      refine List.mem_map.mpr (Exists.intro ys (And.intro ?_ rfl))
      apply mem_sublists_of_strictSorted_subset zPool xs ys hl.2 hs.2
      intro z hz
      cases List.mem_cons.mp (hsub z (List.mem_cons_of_mem _ hz)) with
      | inl hzx =>
        rw [hzx, <- hyx] at hz
        have hlt := hs.1 y hz; rw [pairLt_irrefl] at hlt; cases hlt
      | inr hzxs => exact hzxs
    | inr hyxs =>
      apply List.mem_append_left
      apply mem_sublists_of_strictSorted_subset zPool xs (y :: ys) hl.2 hs
      intro z hz
      cases List.mem_cons.mp (hsub z hz) with
      | inl hzx =>
        have hxy : pairLt zPool x y = true := hl.1 y hyxs
        cases List.mem_cons.mp hz with
        | inl hzy => rw [hzx] at hzy; rw [hzy, pairLt_irrefl] at hxy; cases hxy
        | inr hzys =>
          have hyz : pairLt zPool y z = true := hs.1 z hzys
          rw [hzx] at hyz
          have hxx := pairLt_trans zPool hxy hyz
          rw [pairLt_irrefl] at hxx; cases hxx
      | inr hzxs => exact hzxs

/-- Finite enumeration of all functions `Fin n -> alpha` with image in `pool`. -/
def allFinTuples {alpha : Type} (pool : List alpha) : (n : Nat) -> List (Fin n -> alpha)
  | 0 => [Fin.elim0]
  | n + 1 =>
    pool.flatMap (fun a => (allFinTuples pool n).map (fun g i => Fin.cases a g i))

/-- Every `Fin n`-tuple taking values in `pool` belongs to `allFinTuples pool n`. -/
theorem mem_allFinTuples {alpha : Type} (pool : List alpha) :
    {n : Nat} -> (g : Fin n -> alpha) ->
    (forall i, Membership.mem pool (g i)) -> Membership.mem (allFinTuples pool n) g
  | 0, g, _ => by
    have heq : g = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [heq]; exact List.mem_cons_self ..
  | n + 1, g, hg => by
    unfold allFinTuples
    refine List.mem_flatMap.mpr (Exists.intro (g (Fin.mk 0 (Nat.zero_lt_succ n)))
      (And.intro (hg _) (List.mem_map.mpr (Exists.intro (fun i : Fin n => g i.succ)
        (And.intro (mem_allFinTuples pool (fun i => g i.succ) (fun i => hg i.succ)) ?_)))))
    funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

/-- Explicit finite canonical variable pool combining `ePool` and `zPool`. -/
def allPoolVars {Z : Type} (ePool : List Nat) (zPool : List Z) : List (Sum Nat Z) :=
  ePool.map Sum.inl ++ zPool.map Sum.inr

/-- Every `VarInPool` variable belongs to `allPoolVars`. -/
theorem mem_allPoolVars_of_varInPool {Z : Type} {ePool : List Nat} {zPool : List Z}
    {v : Sum Nat Z} (h : VarInPool ePool zPool v) :
    Membership.mem (allPoolVars ePool zPool) v := by
  unfold allPoolVars
  cases v with
  | inl k => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro k (And.intro h rfl)))
  | inr z => exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro z (And.intro h rfl)))

/-- Sorted finite list of all canonical variable equality pairs over `ePool` and `zPool`. -/
def allCanonPairs {Z : Type} [DecidableEq Z] (ePool : List Nat) (zPool : List Z) :
    List (Prod (Sum Nat Z) (Sum Nat Z)) :=
  let vs := allPoolVars ePool zPool
  normAnt zPool (vs.flatMap (fun a => vs.map (fun b => (a, b))))

/-- Finite universe of all canonical `HornHead`s over `(ePool, zPool, symPool)`. -/
def allCanonHeads {sig : Sig} {Z : Type} [DecidableEq Z]
    (ePool : List Nat) (zPool : List Z) (symPool : List sig.Sym) : List (HornHead sig Z) :=
  let vs := allPoolVars ePool zPool
  let pairs := allCanonPairs ePool zPool
  [.bot] ++
  pairs.map (fun p => .varEq p.1 p.2) ++
  symPool.flatMap (fun f =>
    (allFinTuples vs (sig.arity f)).flatMap (fun args =>
      vs.map (fun rhs => .appEq (FlatApp.mk f args) rhs)))

/-- Constructive finite universe of all canonical `HornClause`s over `(ePool, zPool, symPool)`. -/
def clauseUniverse {sig : Sig} {Z : Type} [DecidableEq Z]
    (ePool : List Nat) (zPool : List Z) (symPool : List sig.Sym) : List (HornClause sig Z) :=
  let ants := sublists (allCanonPairs ePool zPool)
  let heads := allCanonHeads ePool zPool symPool
  ants.flatMap (fun ant => heads.map (fun head => HornClause.mk ant head))

/-- Every normalized clause over `(ePool, zPool, symPool)` belongs to `clauseUniverse`. -/
theorem mem_clauseUniverse_of_norm_inPool {sig : Sig} {Z : Type} [DecidableEq Z]
    {ePool : List Nat} {zPool : List Z} {symPool : List sig.Sym} {c : HornClause sig Z}
    (hn : ClauseNorm zPool c) (hp : ClauseInPool ePool zPool symPool c) :
    Membership.mem (clauseUniverse ePool zPool symPool) c := by
  let vs := allPoolVars ePool zPool
  have hrawVal : forall p, Membership.mem (vs.flatMap (fun a => vs.map (fun b => (a, b)))) p ->
      ValidCondVar zPool p.1 /\ ValidCondVar zPool p.2 := by
    intro p hmem
    cases List.mem_flatMap.mp hmem with
    | intro a ha =>
      cases List.mem_map.mp ha.2 with
      | intro b hb =>
        rw [<- hb.2]
        have hv : forall x, Membership.mem vs x -> ValidCondVar zPool x := fun x hx => by
          cases List.mem_append.mp hx with
          | inl h1 => cases List.mem_map.mp h1 with | intro k hk => rw [<- hk.2]; trivial
          | inr h2 => cases List.mem_map.mp h2 with | intro z hz => rw [<- hz.2]; exact hz.1
        exact And.intro (hv a ha.1) (hv b hb.1)
  have hpair_mem : forall p, ValidCanonPair zPool p ->
      VarInPool ePool zPool p.1 -> VarInPool ePool zPool p.2 ->
      Membership.mem (allCanonPairs ePool zPool) p := by
    intro p hvp h1 h2
    unfold allCanonPairs
    refine (mem_normAnt_iff zPool _ p).mpr (Exists.intro p (And.intro ?_
      (And.intro hvp.2.2.1 (canonVarEq_of_validCanonPair zPool hvp).symm)))
    exact List.mem_flatMap.mpr (Exists.intro p.1 (And.intro (mem_allPoolVars_of_varInPool h1)
      (List.mem_map.mpr (Exists.intro p.2 (And.intro (mem_allPoolVars_of_varInPool h2) rfl)))))
  have hant_mem : Membership.mem (sublists (allCanonPairs ePool zPool)) c.ant :=
    mem_sublists_of_strictSorted_subset zPool (allCanonPairs ePool zPool) c.ant
      (normAnt_strictSorted zPool _ hrawVal) hn.1
      (fun p hpm => hpair_mem p (hn.2.1 p hpm) (hp.1 p hpm).1 (hp.1 p hpm).2)
  have hhead_mem : Membership.mem (allCanonHeads ePool zPool symPool) c.head := by
    unfold allCanonHeads
    cases hc : c.head with
    | bot => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
    | varEq a b =>
      have hvp := hn.2.2; rw [hc] at hvp
      have hpi := hp.2; rw [hc] at hpi
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr (Exists.intro (a, b) (And.intro (hpair_mem (a, b) hvp hpi.1 hpi.2) rfl))))
    | appEq t rhs =>
      have hpi := hp.2; rw [hc] at hpi
      apply List.mem_append_right
      refine List.mem_flatMap.mpr (Exists.intro t.sym (And.intro hpi.1 ?_))
      refine List.mem_flatMap.mpr (Exists.intro t.args
        (And.intro (mem_allFinTuples vs t.args (fun i => mem_allPoolVars_of_varInPool (hpi.2.1 i))) ?_))
      exact List.mem_map.mpr (Exists.intro rhs (And.intro (mem_allPoolVars_of_varInPool hpi.2.2) rfl))
  unfold clauseUniverse
  exact List.mem_flatMap.mpr (Exists.intro c.ant (And.intro hant_mem
    (List.mem_map.mpr (Exists.intro c.head (And.intro hhead_mem rfl)))))

/-- Fuel-bounded Step 2 saturation loop: repeatedly prepends one unsubsumed Step 2 consequence until
fixpoint (returning immediately when `findStep2New?` returns `none`). -/
def saturateStep2Fuel {sig : Sig} {Z : Type} [DecidableEq Z] (zPool : List Z) :
    Nat -> List (HornClause sig Z) -> List (HornClause sig Z)
  | 0, S => S
  | fuel + 1, S =>
    match findStep2New? zPool S with
    | none => S
    | some c => saturateStep2Fuel zPool fuel (c :: S)

/-- `saturateStep2Fuel` preserves `Nodup`, `Step2DerivN` soundness, `ClauseNorm`, `ClauseInPool`,
and contains its starting clause list `S`. -/
theorem saturateStep2Fuel_inv {sig : Sig} {Z : Type} [DecidableEq Z]
    {ePool : List Nat} {zPool : List Z} {symPool : List sig.Sym}
    {S_2 : List (HornClause sig Z)} :
    (fuel : Nat) -> (S : List (HornClause sig Z)) ->
    S.Nodup ->
    (forall c, Membership.mem S c ->
      ClauseNorm zPool c /\ ClauseInPool ePool zPool symPool c /\ Step2Deriv zPool S_2 c) ->
    (saturateStep2Fuel zPool fuel S).Nodup /\
    (forall c, Membership.mem S c -> Membership.mem (saturateStep2Fuel zPool fuel S) c) /\
    (forall c, Membership.mem (saturateStep2Fuel zPool fuel S) c ->
      ClauseNorm zPool c /\ ClauseInPool ePool zPool symPool c /\ Step2Deriv zPool S_2 c)
  | 0, S, hnd, hinv => And.intro hnd (And.intro (fun _ h => h) hinv)
  | fuel + 1, S, hnd, hinv => by
    unfold saturateStep2Fuel
    cases hf : findStep2New? zPool S with
    | none => exact And.intro hnd (And.intro (fun _ h => h) hinv)
    | some c =>
      have hsp := (findStep2New?_spec zPool S).1 c hf
      cases hsp.1 with
      | intro r hr =>
        cases hr with
        | intro C hC =>
          have hnotmem : Not (Membership.mem S c) := fun hmem =>
            hsp.2 (Exists.intro c (And.intro hmem (subsumes_refl c)))
          have hnd' : (c :: S).Nodup := List.nodup_cons.mpr (And.intro hnotmem hnd)
          have hrI := hinv r hC.1
          have hCI := hinv C hC.2.1
          have hcNI := step2Rewrite_norm_inPool hC.2.2 hrI.1 hrI.2.1 hCI.1 hCI.2.1
          have hcD : Step2Deriv zPool S_2 c :=
            match hrI.2.2, hCI.2.2 with
            | Exists.intro d1 hd1, Exists.intro d2 hd2 =>
              Exists.intro (d2 + 1) (Step2DerivN.step hd1 hd2 hC.2.2)
          have hinv' : forall x, Membership.mem (c :: S) x ->
              ClauseNorm zPool x /\ ClauseInPool ePool zPool symPool x /\ Step2Deriv zPool S_2 x :=
            fun x hx => match List.mem_cons.mp hx with
              | Or.inl heq => by rw [heq]; exact And.intro hcNI.1 (And.intro hcNI.2 hcD)
              | Or.inr hs => hinv x hs
          have ih := saturateStep2Fuel_inv fuel (c :: S) hnd' hinv'
          exact And.intro ih.1 (And.intro (fun x hx => ih.2.1 x (List.mem_cons_of_mem _ hx)) ih.2.2)

/-- Constructive finite-universe termination theorem for Step 2 saturation: whenever the fuel is at
least `|clauseUniverse| - |S|`, `saturateStep2Fuel` reaches a Step 2 fixpoint. -/
theorem saturateStep2Fuel_closed {sig : Sig} {Z : Type} [DecidableEq Z]
    {ePool : List Nat} {zPool : List Z} {symPool : List sig.Sym} :
    (fuel : Nat) -> (S : List (HornClause sig Z)) ->
    S.Nodup ->
    (forall c, Membership.mem S c -> ClauseNorm zPool c /\ ClauseInPool ePool zPool symPool c) ->
    (clauseUniverse ePool zPool symPool).length - S.length <= fuel ->
    findStep2New? zPool (saturateStep2Fuel zPool fuel S) = none
  | 0, S, hnd, hinv, hle => by
    unfold saturateStep2Fuel
    cases hf : findStep2New? zPool S with
    | none => rfl
    | some c =>
      have hsp := (findStep2New?_spec zPool S).1 c hf
      cases hsp.1 with
      | intro r hr =>
        cases hr with
        | intro C hC =>
          have hnotmem : Not (Membership.mem S c) := fun hmem =>
            hsp.2 (Exists.intro c (And.intro hmem (subsumes_refl c)))
          have hcNI := step2Rewrite_norm_inPool hC.2.2 (hinv r hC.1).1 (hinv r hC.1).2
            (hinv C hC.2.1).1 (hinv C hC.2.1).2
          have hlt := nodup_length_lt_of_ssubset S (clauseUniverse ePool zPool symPool) hnd
            (fun x hx => mem_clauseUniverse_of_norm_inPool (hinv x hx).1 (hinv x hx).2)
            (Exists.intro c (And.intro (mem_clauseUniverse_of_norm_inPool hcNI.1 hcNI.2) hnotmem))
          omega
  | fuel + 1, S, hnd, hinv, hle => by
    unfold saturateStep2Fuel
    cases hf : findStep2New? zPool S with
    | none => exact hf
    | some c =>
      have hsp := (findStep2New?_spec zPool S).1 c hf
      cases hsp.1 with
      | intro r hr =>
        cases hr with
        | intro C hC =>
          have hnotmem : Not (Membership.mem S c) := fun hmem =>
            hsp.2 (Exists.intro c (And.intro hmem (subsumes_refl c)))
          have hcNI := step2Rewrite_norm_inPool hC.2.2 (hinv r hC.1).1 (hinv r hC.1).2
            (hinv C hC.2.1).1 (hinv C hC.2.1).2
          have hlt := nodup_length_lt_of_ssubset S (clauseUniverse ePool zPool symPool) hnd
            (fun x hx => mem_clauseUniverse_of_norm_inPool (hinv x hx).1 (hinv x hx).2)
            (Exists.intro c (And.intro (mem_clauseUniverse_of_norm_inPool hcNI.1 hcNI.2) hnotmem))
          apply saturateStep2Fuel_closed fuel (c :: S) (List.nodup_cons.mpr (And.intro hnotmem hnd))
            (fun x hx => match List.mem_cons.mp hx with
              | Or.inl heq => by rw [heq]; exact hcNI
              | Or.inr hs => hinv x hs)
          simp only [List.length_cons]; omega

/-- Computable Step 2 saturation `S_sat` over the finite clause universe. -/
def saturateStep2 {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) : List (HornClause sig Z) :=
  let ePool := condEPool lits
  let zPool := condZPool lits
  let symPool := condSymPool lits
  let S2 := step1Clauses zPool lits
  saturateStep2Fuel zPool (clauseUniverse ePool zPool symPool).length S2

/-- Computable irredundant saturated clause set `S_3` of Algorithm 2 (Paper Sec. 4.1). -/
def condS3 {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) : List (HornClause sig Z) :=
  pruneSubsumed (saturateStep2 lits)

/-- Helper: congruence antecedent pairs `a_1 = a'_1, ..., a_h = a'_h` for two argument tuples of
function symbol `f`. -/
def argEqPairs {sig : Sig} {Z : Type} (f : sig.Sym)
    (a a' : Fin (sig.arity f) -> Sum Nat Z) : List (Prod (Sum Nat Z) (Sum Nat Z)) :=
  finToList (fun i => (a i, a' i))

/-- Helper: rewriting one `e_j -> e_i` inside an antecedent atom `q` of a `Step2DerivN` clause, or
keeping the clause unchanged when `q` is absent from its antecedent. -/
theorem step2Deriv_rewrite_ant_opt {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z}
    {S_2 : List (HornClause sig Z)}
    {r d : HornClause sig Z} {dr dd : Nat} {j i : Nat}
    (hdr : Step2DerivN zPool S_2 dr r) (hdd : Step2DerivN zPool S_2 dd d)
    (hr : r.head = .varEq (.inl j) (.inl i)) (hij : i < j)
    {q : Prod (Sum Nat Z) (Sum Nat Z)} {u v : Sum Nat Z}
    (hquv : (q = (.inl j, u) /\ v = u) \/ (q = (u, .inl j) /\ v = u))
    (hAntValid : forall p, Membership.mem d.ant p -> ValidCanonPair zPool p) :
    Exists fun d' => Step2Deriv zPool S_2 d' /\
      Subsumes d' { ant := normAnt zPool (r.ant ++ (.inl i, v) :: removePair q d.ant), head := d.head } := by
  by_cases hq : Membership.mem d.ant q
  . have hstep : Step2Rewrite zPool r d
        { ant := normAnt zPool (r.ant ++ (.inl i, v) :: removePair q d.ant), head := d.head } :=
      Step2Rewrite.antPos hr hij hq hquv
    exact Exists.intro _ (And.intro (Exists.intro (dd + 1) (Step2DerivN.step hdr hdd hstep))
      (subsumes_refl _))
  . refine Exists.intro d (And.intro (Exists.intro dd hdd) (And.intro (fun p hp => ?_) (Or.inl rfl)))
    have hpne : Not (p = q) := fun heq => hq (by rw [<- heq]; exact hp)
    exact mem_normAnt_of_validCanon zPool
      (List.mem_append_right _ (List.mem_cons_of_mem _
        ((mem_removePair_iff q d.ant p).mpr (And.intro hp hpne))))
      (hAntValid p hp)

/-- **Paper Lemma 5.3 on Step 2 Derivations (including Footnote 8):**
If `Gamma -> f(a_1, ..., a_h) = b` and `Gamma' -> f(a'_1, ..., a'_h) = b'` are both derivable from
`S_2 = step1Clauses zPool lits` via Step 2, and `b != b'`, then some Step 2-derivable clause `d`
subsumes `normAnt (Gamma ++ Gamma' ++ [a_1 = a'_1, ..., a_h = a'_h]) -> canonVarEq b b'`. -/
theorem lemma5_3_derivable {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) :
    forall (n : Nat) (d1 d2 : Nat) (c1 c2 : HornClause sig Z)
      (f : sig.Sym) (a a' : Fin (sig.arity f) -> Sum Nat Z) (b b' : Sum Nat Z),
      d1 + d2 = n ->
      Step2DerivN (condZPool lits) (step1Clauses (condZPool lits) lits) d1 c1 ->
      Step2DerivN (condZPool lits) (step1Clauses (condZPool lits) lits) d2 c2 ->
      c1.head = .appEq (FlatApp.mk f a) b -> c2.head = .appEq (FlatApp.mk f a') b' ->
      Not (b = b') ->
      Exists fun d => Step2Deriv (condZPool lits) (step1Clauses (condZPool lits) lits) d /\
        Subsumes d
          { ant := normAnt (condZPool lits) (c1.ant ++ c2.ant ++ argEqPairs f a a'),
            head := .varEq (canonVarEq (condZPool lits) b b').1
              (canonVarEq (condZPool lits) b b').2 } := by
  let zPool := condZPool lits
  let S2 := step1Clauses zPool lits
  have hS2ni := step1Clauses_norm_inPool lits
  intro n
  refine Nat.strongRecOn (motive := fun m =>
    forall (d1 d2 : Nat) (c1 c2 : HornClause sig Z)
      (f : sig.Sym) (a a' : Fin (sig.arity f) -> Sum Nat Z) (b b' : Sum Nat Z),
      d1 + d2 = m ->
      Step2DerivN zPool S2 d1 c1 -> Step2DerivN zPool S2 d2 c2 ->
      c1.head = .appEq (FlatApp.mk f a) b -> c2.head = .appEq (FlatApp.mk f a') b' ->
      Not (b = b') ->
      Exists fun d => Step2Deriv zPool S2 d /\
        Subsumes d
          { ant := normAnt zPool (c1.ant ++ c2.ant ++ argEqPairs f a a'),
            head := .varEq (canonVarEq zPool b b').1 (canonVarEq zPool b b').2 }) n
    (fun m ih d1 d2 c1 c2 f a a' b b' hsum hd1 hd2 hh1 hh2 hne => ?_)
  -- Helper handling the asymmetric step where `hd2` is a `Step2DerivN.step`.
  have hstepRight : forall (c1 c2 : HornClause sig Z) (d1 d2' dr : Nat)
      (r C : HornClause sig Z) (f : sig.Sym) (a a' : Fin (sig.arity f) -> Sum Nat Z)
      (b b' : Sum Nat Z),
      d1 + (d2' + 1) = m ->
      Step2DerivN zPool S2 d1 c1 -> Step2DerivN zPool S2 dr r -> Step2DerivN zPool S2 d2' C ->
      Step2Rewrite zPool r C c2 ->
      c1.head = .appEq (FlatApp.mk f a) b -> c2.head = .appEq (FlatApp.mk f a') b' ->
      Not (b = b') ->
      Exists fun d => Step2Deriv zPool S2 d /\
        Subsumes d
          { ant := normAnt zPool (c1.ant ++ c2.ant ++ argEqPairs f a a'),
            head := .varEq (canonVarEq zPool b b').1 (canonVarEq zPool b b').2 } := by
    intro c1 c2 d1 d2' dr r C f a a' b b' hsm hd1' hdr hdC hrew hh1' hh2' hne'
    have hlt : d1 + d2' < m := by omega
    have hc1n := (step2DerivN_norm_inPool hS2ni hd1').1
    have hrn := (step2DerivN_norm_inPool hS2ni hdr).1
    have hCn := (step2DerivN_norm_inPool hS2ni hdC).1
    cases hrew with
    | @antPos j i hr hij q hq u v hquv =>
      -- Rewrite occurred inside the antecedent of `C`; `C.head = c2.head`.
      cases ih (d1 + d2') hlt d1 d2' c1 C f a a' b b' rfl hd1' hdC hh1' hh2' hne' with
      | intro d hd =>
        cases hd.1 with
        | intro dd hdd =>
          have hdn := (step2DerivN_norm_inPool hS2ni hdd).1
          cases step2Deriv_rewrite_ant_opt hdr hdd hr hij hquv hdn.2.1 with
          | intro d' hd' =>
            refine Exists.intro d' (And.intro hd'.1 (subsumes_trans hd'.2 (And.intro ?_ hd.2.2)))
            refine normAnt_subset_of_raw_subset zPool (fun p hp hpne => ?_)
            cases List.mem_append.mp hp with
            | inl hpr =>
              have hvp := hrn.2.1 p hpr
              exact Exists.intro p (And.intro
                (List.mem_append_left _ (List.mem_append_right _
                  (mem_normAnt_of_validCanon zPool (List.mem_append_left _ hpr) hvp)))
                (And.intro hpne rfl))
            | inr hp2 =>
              cases List.mem_cons.mp hp2 with
              | inl hpeq =>
                rw [hpeq] at hpne |-
                have hiv : Membership.mem (normAnt zPool (r.ant ++ (.inl i, v) :: removePair q C.ant))
                    (canonVarEq zPool (.inl i) v) :=
                  (mem_normAnt_iff zPool _ _).mpr
                    (Exists.intro (.inl i, v) (And.intro (List.mem_append_right _ (List.mem_cons_self ..))
                      (And.intro hpne rfl)))
                have hv_val : ValidCondVar zPool v := by
                  have hqv := hCn.2.1 q hq
                  cases hquv with
                  | inl h1 => rw [h1.1] at hqv; rw [h1.2]; exact hqv.2.1
                  | inr h2 => rw [h2.1] at hqv; rw [h2.2]; exact hqv.1
                have hvc := validCanonPair_canonVarEq zPool
                  (show ValidCondVar zPool (.inl i) from trivial) hv_val hpne
                exact Exists.intro (canonVarEq zPool (.inl i) v)
                  (And.intro (List.mem_append_left _ (List.mem_append_right _ hiv))
                    (And.intro hvc.2.2.1 (canonVarEq_of_validCanonPair zPool hvc).symm))
              | inr hper =>
                have hrm := (mem_removePair_iff q d.ant p).mp hper
                have hpin := hd.2.1 p hrm.1
                cases (mem_normAnt_iff zPool _ p).mp hpin with
                | intro p0 hp0 =>
                  cases List.mem_append.mp hp0.1 with
                  | inl h12 =>
                    cases List.mem_append.mp h12 with
                    | inl h1 =>
                      exact Exists.intro p0 (And.intro
                        (List.mem_append_left _ (List.mem_append_left _ h1))
                        (And.intro hp0.2.1
                                    ((canonVarEq_of_validCanonPair zPool (hdn.2.1 p hrm.1)).trans hp0.2.2)))
                    | inr h2 =>
                      have hp0ne_q : Not (p0 = q) := fun heq => by
                        rw [heq] at hp0
                        have hqv := hCn.2.1 q hq
                        rw [canonVarEq_of_validCanonPair zPool hqv] at hp0
                        exact hrm.2 hp0.2.2
                      have hp0v := hCn.2.1 p0 h2
                      have hp0mem : Membership.mem (normAnt zPool (r.ant ++ (.inl i, v) :: removePair q C.ant)) p0 :=
                        mem_normAnt_of_validCanon zPool
                          (List.mem_append_right _ (List.mem_cons_of_mem _
                            ((mem_removePair_iff q C.ant p0).mpr (And.intro h2 hp0ne_q)))) hp0v
                      exact Exists.intro p0 (And.intro (List.mem_append_left _ (List.mem_append_right _ hp0mem))
                        (And.intro hp0.2.1
                                    ((canonVarEq_of_validCanonPair zPool (hdn.2.1 p hrm.1)).trans hp0.2.2)))
                  | inr h3 =>
                    exact Exists.intro p0 (And.intro (List.mem_append_right _ h3)
                      (And.intro hp0.2.1
                                    ((canonVarEq_of_validCanonPair zPool (hdn.2.1 p hrm.1)).trans hp0.2.2)))
    | headVarEq _ _ _ _ => cases hh2'
    | @headAppArg j i hr hij t rhs hCh k harg =>
      -- Rewrite occurred at argument `k` of `f(a''_1..a''_h) = b'`.
      cases t with
      | mk ft at_ =>
        dsimp only at harg
        simp only [HornHead.appEq.injEq, FlatApp.mk.injEq] at hh2'
        cases hh2' with
        | intro hft hrb =>
          cases hft with
          | intro hsym hargs_eq =>
            cases hsym
            have hargs_eq' : finUpdate at_ k (.inl i) = a' := eq_of_heq hargs_eq
            cases hrb; cases hargs_eq'
            cases ih (d1 + d2') hlt d1 d2' c1 C f a at_ b b' rfl hd1' hdC hh1' hCh hne' with
            | intro d hd =>
              cases hd.1 with
              | intro dd hdd =>
                have hdn := (step2DerivN_norm_inPool hS2ni hdd).1
                have hval_ak : ValidCondVar zPool (a k) := by
                  have hc1h := hc1n.2.2; rw [hh1'] at hc1h; exact hc1h.1 k
                have hnorm_in_target : forall p, Membership.mem (r.ant ++ C.ant) p ->
                    ValidCanonPair zPool p ->
                    Membership.mem (normAnt zPool (r.ant ++ C.ant)) p :=
                  fun p hp hvp => mem_normAnt_of_validCanon zPool hp hvp
                by_cases hakj : a k = .inl j
                . -- `a k = e_j = at_ k`, so the `k`-th pair `(a k, at_ k)` was trivial anyway!
                  refine Exists.intro d (And.intro (Exists.intro dd hdd)
                    (And.intro (fun p hp => ?_) hd.2.2))
                  have hpin := hd.2.1 p hp
                  cases (mem_normAnt_iff zPool _ p).mp hpin with
                  | intro p0 hp0 =>
                    cases List.mem_append.mp hp0.1 with
                    | inl h12 =>
                      cases List.mem_append.mp h12 with
                      | inl h1 =>
                        exact (mem_normAnt_iff zPool _ p).mpr (Exists.intro p0
                          (And.intro (List.mem_append_left _ (List.mem_append_left _ h1)) hp0.2))
                      | inr h2 =>
                        have hp0v := hCn.2.1 p0 h2
                        exact (mem_normAnt_iff zPool _ p).mpr (Exists.intro p0
                          (And.intro (List.mem_append_left _ (List.mem_append_right _
                            (hnorm_in_target p0 (List.mem_append_right _ h2) hp0v))) hp0.2))
                    | inr h3 =>
                      cases (mem_finToList _ _).mp h3 with
                      | intro m hm =>
                        by_cases hmk : m = k
                        . rw [hmk, hakj, harg] at hm; rw [<- hm] at hp0; exact False.elim (hp0.2.1 rfl)
                        . refine (mem_normAnt_iff zPool _ p).mpr (Exists.intro p0
                            (And.intro (List.mem_append_right _ ((mem_finToList _ _).mpr
                              (Exists.intro m (by rw [finUpdate_ne _ _ hmk]; exact hm)))) hp0.2))
                . -- `a k != e_j`: optionally rewrite `q = canonVarEq (a k, e_j)` in `d.ant`.
                  let q := canonVarEq zPool (a k) (.inl j)
                  have hquv : (q = (.inl j, a k) /\ a k = a k) \/ (q = (a k, .inl j) /\ a k = a k) := by
                    unfold q canonVarEq
                    by_cases hltR : varRank zPool (.inl j) < varRank zPool (a k)
                    . simp only [hltR, ite_true]; exact Or.inr (And.intro trivial trivial)
                    . simp only [hltR, ite_false]; exact Or.inl (And.intro trivial trivial)
                  cases step2Deriv_rewrite_ant_opt hdr hdd hr hij hquv hdn.2.1 with
                  | intro d' hd' =>
                    refine Exists.intro d' (And.intro hd'.1 (subsumes_trans hd'.2 (And.intro ?_ hd.2.2)))
                    refine normAnt_subset_of_raw_subset zPool (fun p hp hpne => ?_)
                    cases List.mem_append.mp hp with
                    | inl hpr =>
                      have hvp := hrn.2.1 p hpr
                      exact Exists.intro p (And.intro
                        (List.mem_append_left _ (List.mem_append_right _
                          (hnorm_in_target p (List.mem_append_left _ hpr) hvp)))
                        (And.intro hpne rfl))
                    | inr hp2 =>
                      cases List.mem_cons.mp hp2 with
                      | inl hpeq =>
                        rw [hpeq] at hpne |-
                        refine Exists.intro (a k, finUpdate at_ k (.inl i) k)
                          (And.intro (List.mem_append_right _
                            ((mem_finToList _ _).mpr (Exists.intro k rfl))) ?_)
                        rw [finUpdate_same]
                        exact And.intro (fun h => hpne h.symm)
                          (@canonVarEq_comm Z _ zPool (.inl i) (a k) trivial hval_ak)
                      | inr hper =>
                        have hrm := (mem_removePair_iff q d.ant p).mp hper
                        have hpin := hd.2.1 p hrm.1
                        cases (mem_normAnt_iff zPool _ p).mp hpin with
                        | intro p0 hp0 =>
                          cases List.mem_append.mp hp0.1 with
                          | inl h12 =>
                            cases List.mem_append.mp h12 with
                            | inl h1 =>
                              exact Exists.intro p0 (And.intro
                                (List.mem_append_left _ (List.mem_append_left _ h1))
                                (And.intro hp0.2.1
                                    ((canonVarEq_of_validCanonPair zPool (hdn.2.1 p hrm.1)).trans hp0.2.2)))
                            | inr h2 =>
                              have hp0v := hCn.2.1 p0 h2
                              exact Exists.intro p0 (And.intro
                                (List.mem_append_left _ (List.mem_append_right _
                                  (hnorm_in_target p0 (List.mem_append_right _ h2) hp0v)))
                                (And.intro hp0.2.1
                                    ((canonVarEq_of_validCanonPair zPool (hdn.2.1 p hrm.1)).trans hp0.2.2)))
                          | inr h3 =>
                            cases (mem_finToList _ _).mp h3 with
                            | intro m hm =>
                              by_cases hmk : m = k
                              . rw [hmk, harg] at hm; rw [<- hm] at hp0
                                exact False.elim (hrm.2 hp0.2.2)
                              . exact Exists.intro p0 (And.intro (List.mem_append_right _
                                  ((mem_finToList _ _).mpr
                                    (Exists.intro m (by rw [finUpdate_ne _ _ hmk]; exact hm))))
                                  (And.intro hp0.2.1
                                    ((canonVarEq_of_validCanonPair zPool (hdn.2.1 p hrm.1)).trans hp0.2.2)))
    | @headAppRhs j i hr hij t hCh =>
      -- Rewrite occurred at the consequent RHS `e_j -> e_i` (Paper Footnote 8!).
      cases t with
      | mk ft at_ =>
        simp only [HornHead.appEq.injEq, FlatApp.mk.injEq] at hh2'
        cases hh2' with
        | intro hft hrb =>
          cases hft with
          | intro hsym hargs_eq =>
            cases hsym
            have hargs_eq' : at_ = a' := eq_of_heq hargs_eq
            cases hargs_eq'; cases hrb
            by_cases hbj : b = .inl j
            . -- Footnote 8 direct case: `b = e_j` and `b' = e_i`, so `r` itself subsumes the target!
              subst hbj
              refine Exists.intro r (And.intro (Exists.intro dr hdr) (And.intro ?_ ?_))
              . intro p hp
                have hvp := hrn.2.1 p hp
                exact mem_normAnt_of_validCanon zPool
                  (List.mem_append_left _ (List.mem_append_right _
                    (mem_normAnt_of_validCanon zPool (List.mem_append_left _ hp) hvp))) hvp
              . exact Or.inl (by rw [hr, canonVarEq_inl_inl_gt zPool hij])
            . -- Standard case: `b != e_j`, apply IH to `c1` and `C`, then rewrite `e_j -> e_i` in head.
              cases ih (d1 + d2') hlt d1 d2' c1 C f a a' b (.inl j) rfl hd1' hdC hh1' hCh hbj with
              | intro d hd =>
                cases hd.1 with
                | intro dd hdd =>
                  have hdn := (step2DerivN_norm_inPool hS2ni hdd).1
                  have hsub_ant : forall p, Membership.mem d.ant p ->
                      Membership.mem (normAnt zPool
                        (c1.ant ++ normAnt zPool (r.ant ++ C.ant) ++ argEqPairs f a a')) p := by
                    intro p hp
                    have hpin := hd.2.1 p hp
                    cases (mem_normAnt_iff zPool _ p).mp hpin with
                    | intro p0 hp0 =>
                      cases List.mem_append.mp hp0.1 with
                      | inl h12 =>
                        cases List.mem_append.mp h12 with
                        | inl h1 =>
                          exact (mem_normAnt_iff zPool _ p).mpr
                            (Exists.intro p0 (And.intro (List.mem_append_left _ (List.mem_append_left _ h1)) hp0.2))
                        | inr h2 =>
                          have hp0v := hCn.2.1 p0 h2
                          exact (mem_normAnt_iff zPool _ p).mpr (Exists.intro p0
                            (And.intro (List.mem_append_left _ (List.mem_append_right _
                              (mem_normAnt_of_validCanon zPool (List.mem_append_right _ h2) hp0v))) hp0.2))
                      | inr h3 =>
                        exact (mem_normAnt_iff zPool _ p).mpr
                          (Exists.intro p0 (And.intro (List.mem_append_right _ h3) hp0.2))
                  cases hd.2.2 with
                  | inr hdbot =>
                    exact Exists.intro d (And.intro (Exists.intro dd hdd) (And.intro hsub_ant (Or.inr hdbot)))
                  | inl hdhead =>
                    have hhead_or : d.head = .varEq (.inl j) b \/ d.head = .varEq b (.inl j) := by
                      rw [hdhead]; unfold canonVarEq
                      by_cases hltR : varRank zPool (.inl j) < varRank zPool b
                      . simp only [hltR, ite_true]; exact Or.inr trivial
                      . simp only [hltR, ite_false]; exact Or.inl trivial
                    have hstep : Step2Rewrite zPool r d
                        { ant := normAnt zPool (r.ant ++ d.ant),
                          head := .varEq (canonVarEq zPool (.inl i) b).1 (canonVarEq zPool (.inl i) b).2 } :=
                      Step2Rewrite.headVarEq hr hij hhead_or hne'
                    refine Exists.intro _ (And.intro (Exists.intro (dd + 1) (Step2DerivN.step hdr hdd hstep))
                      (And.intro ?_ ?_))
                    . intro p hp
                      cases (mem_normAnt_iff zPool _ p).mp hp with
                      | intro p0 hp0 =>
                        cases List.mem_append.mp hp0.1 with
                        | inl hpr =>
                          have hvp := hrn.2.1 p0 hpr
                          rw [hp0.2.2, canonVarEq_of_validCanonPair zPool hvp]
                          exact mem_normAnt_of_validCanon zPool
                            (List.mem_append_left _ (List.mem_append_right _
                              (mem_normAnt_of_validCanon zPool (List.mem_append_left _ hpr) hvp))) hvp
                        | inr hpd =>
                          have hvp := hdn.2.1 p0 hpd
                          rw [hp0.2.2, canonVarEq_of_validCanonPair zPool hvp]
                          exact hsub_ant p0 hpd
                    . have hval_b : ValidCondVar zPool b := by
                        have hc1h := hc1n.2.2; rw [hh1'] at hc1h; exact hc1h.2
                      exact Or.inl (by rw [@canonVarEq_comm Z _ zPool (.inl i) b trivial hval_b])
  -- Main case split on `hd1` and `hd2`.
  cases hd2 with
  | step hdr2 hdC2 hrew2 =>
    exact hstepRight c1 c2 d1 _ _ _ _ f a a' b b' hsum hd1 hdr2 hdC2 hrew2 hh1 hh2 hne
  | base hc2 =>
    cases hd1 with
    | @step dr1 d1' r1 C1 _ hdr1 hdC1 hrew1 =>
      -- Symmetric step: apply `hstepRight` with `c1` and `c2` swapped.
      have hsum' : 0 + (d1' + 1) = m := by omega
      cases hstepRight c2 c1 0 d1' dr1 r1 C1 f a' a b' b hsum' (Step2DerivN.base hc2) hdr1 hdC1 hrew1
          hh2 hh1 (fun h => hne h.symm) with
      | intro d hd =>
        have hc1n := (step2DerivN_norm_inPool hS2ni (Step2DerivN.step hdr1 hdC1 hrew1)).1
        have hc2n := (hS2ni c2 hc2).1
        have hvb : ValidCondVar zPool b := by have h := hc1n.2.2; rw [hh1] at h; exact h.2
        have hvb' : ValidCondVar zPool b' := by have h := hc2n.2.2; rw [hh2] at h; exact h.2
        refine Exists.intro d (And.intro hd.1 (And.intro (fun p hp => ?_) ?_))
        . have hpin := hd.2.1 p hp
          cases (mem_normAnt_iff zPool _ p).mp hpin with
          | intro p0 hp0 =>
            cases List.mem_append.mp hp0.1 with
            | inl h21 =>
              cases List.mem_append.mp h21 with
              | inl h2 =>
                exact (mem_normAnt_iff zPool _ p).mpr
                  (Exists.intro p0 (And.intro (List.mem_append_left _ (List.mem_append_right _ h2)) hp0.2))
              | inr h1 =>
                exact (mem_normAnt_iff zPool _ p).mpr
                  (Exists.intro p0 (And.intro (List.mem_append_left _ (List.mem_append_left _ h1)) hp0.2))
            | inr h3 =>
              cases (mem_finToList _ _).mp h3 with
              | intro k hk =>
                have hva : ValidCondVar zPool (a k) := by have h := hc1n.2.2; rw [hh1] at h; exact h.1 k
                have hva' : ValidCondVar zPool (a' k) := by have h := hc2n.2.2; rw [hh2] at h; exact h.1 k
                rw [<- hk] at hp0
                exact (mem_normAnt_iff zPool _ p).mpr
                  (Exists.intro (a k, a' k)
                    (And.intro (List.mem_append_right _ ((mem_finToList _ _).mpr (Exists.intro k rfl)))
                      (And.intro (fun h => hp0.2.1 h.symm)
                        (hp0.2.2.trans (canonVarEq_comm zPool hva' hva)))))
        . rw [canonVarEq_comm zPool hvb' hvb] at hd
          exact hd.2.2
    | base hc1 =>
      -- Base case `d1 = 0, d2 = 0`: both clauses are in `S_2`, hence come from `.appEq` literals in `lits`!
      have hfromLits : forall (c : HornClause sig Z) (args : Fin (sig.arity f) -> Sum Nat Z) (rhs : Sum Nat Z),
          Membership.mem S2 c -> c.head = .appEq (FlatApp.mk f args) rhs ->
          c.ant = [] /\ Membership.mem lits (.appEq (FlatApp.mk f args) rhs) := by
        intro c args rhs hmem hhd
        unfold S2 step1Clauses at hmem
        rw [mem_dedup, List.mem_append] at hmem
        cases hmem with
        | inl hbase =>
          cases List.mem_filterMap.mp hbase with
          | intro l hl =>
            cases l with
            | appEq t r =>
              have hce := (Option.some.inj hl.2).symm
              rw [hce] at hhd |-; simp only at hhd
              cases hhd; exact And.intro rfl hl.1
            | varEq x y =>
              unfold litToClause at hl
              by_cases hxy : x = y
              . simp only [hxy, ite_true] at hl; cases hl.2
              . simp only [hxy, ite_false] at hl
                rw [<- Option.some.inj hl.2] at hhd; cases hhd
            | varNeq x y =>
              unfold litToClause at hl
              by_cases hxy : x = y
              . simp only [hxy, ite_true] at hl; rw [<- Option.some.inj hl.2] at hhd; cases hhd
              . simp only [hxy, ite_false] at hl; rw [<- Option.some.inj hl.2] at hhd; cases hhd
        | inr hpairs =>
          cases List.mem_flatMap.mp hpairs with
          | intro l1 hl1 =>
            cases l1 with
            | varEq _ _ => cases hl1.2
            | varNeq _ _ => cases hl1.2
            | appEq t1 r1 =>
              cases List.mem_filterMap.mp hl1.2 with
              | intro l2 hl2 =>
                cases l2 with
                | varEq _ _ => cases hl2.2
                | varNeq _ _ => cases hl2.2
                | appEq t2 r2 =>
                  dsimp only at hl2; unfold appPairClause at hl2
                  cases hdec : decEq t1.sym t2.sym with
                  | isFalse _ => rw [hdec] at hl2; cases hl2.2
                  | isTrue hsym =>
                    rw [hdec] at hl2
                    by_cases hr : r1 = r2
                    . simp only [hr, ite_true] at hl2; cases hl2.2
                    . simp only [hr, ite_false] at hl2
                      rw [<- Option.some.inj hl2.2] at hhd; cases hhd
      have hl1 := hfromLits c1 a b hc1 hh1
      have hl2 := hfromLits c2 a' b' hc2 hh2
      have hpair_mem : Membership.mem S2
          { ant := normAnt zPool (argEqPairs f a a'),
            head := .varEq (canonVarEq zPool b b').1 (canonVarEq zPool b b').2 } := by
        unfold S2 step1Clauses
        rw [mem_dedup, List.mem_append]
        apply Or.inr
        refine List.mem_flatMap.mpr (Exists.intro (.appEq (FlatApp.mk f a) b) (And.intro hl1.2 ?_))
        refine List.mem_filterMap.mpr (Exists.intro (.appEq (FlatApp.mk f a') b') (And.intro hl2.2 ?_))
        unfold appPairClause; dsimp only
        cases hdec : decEq f f with
        | isFalse hne_f => exact False.elim (hne_f rfl)
        | isTrue _ =>
          simp only [hne, ite_false]; rfl
      refine Exists.intro _ (And.intro (Exists.intro 0 (Step2DerivN.base hpair_mem)) ?_)
      rw [hl1.1, hl2.1]; exact subsumes_refl _

/-- **Paper Lemma 5.3 (`lem:pers`, Persistence of Functional Congruence in `S_3`):**
For any clause set `S_3` that is contained in `Step2Deriv` and subsumes all `Step2Deriv` clauses
(in particular `condS3 lits`), whenever `Gamma -> f(a_1, ..., a_h) = b` and
`Gamma' -> f(a'_1, ..., a'_h) = b'` both belong to `S_3` with `b != b'`, `S_3` contains a clause
subsuming `normAnt (Gamma ++ Gamma' ++ [a_1 = a'_1, ..., a_h = a'_h]) -> canonVarEq b b'`. -/
theorem lemma5_3_persistence {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) (S_3 : List (HornClause sig Z))
    (hsub_deriv : forall c, Membership.mem S_3 c -> Step2Deriv (condZPool lits) (step1Clauses (condZPool lits) lits) c)
    (hcov_deriv : forall c, Step2Deriv (condZPool lits) (step1Clauses (condZPool lits) lits) c -> SubsumedBy S_3 c)
    {c1 c2 : HornClause sig Z} {f : sig.Sym} {a a' : Fin (sig.arity f) -> Sum Nat Z} {b b' : Sum Nat Z}
    (hc1 : Membership.mem S_3 c1) (hc2 : Membership.mem S_3 c2)
    (hh1 : c1.head = .appEq (FlatApp.mk f a) b) (hh2 : c2.head = .appEq (FlatApp.mk f a') b')
    (hne : Not (b = b')) :
    SubsumedBy S_3
      { ant := normAnt (condZPool lits) (c1.ant ++ c2.ant ++ argEqPairs f a a'),
        head := .varEq (canonVarEq (condZPool lits) b b').1 (canonVarEq (condZPool lits) b b').2 } := by
  cases hsub_deriv c1 hc1 with
  | intro d1 hd1 =>
    cases hsub_deriv c2 hc2 with
    | intro d2 hd2 =>
      cases lemma5_3_derivable lits (d1 + d2) d1 d2 c1 c2 f a a' b b' rfl hd1 hd2 hh1 hh2 hne with
      | intro d hd =>
        cases hcov_deriv d hd.1 with
        | intro c0 hc0 =>
          exact Exists.intro c0 (And.intro hc0.1 (subsumes_trans hc0.2 hd.2))

/-! ## Section 3: Conditional DAGs, Formula Extraction, Lemma 4.1, and Algorithm 2 Output -/

/-- Variable membership in the language `L_w` restricted to parameters `Z` and ordered subset `w`. -/
def InLangW {Z : Type} (w : List Nat) : Sum Nat Z -> Prop
  | .inl k => Membership.mem w k
  | .inr _ => True

/-- Decidable Boolean check for `InLangW`. -/
def inLangWBool {Z : Type} (w : List Nat) : Sum Nat Z -> Bool
  | .inl k => w.any (fun m => decide (m = k))
  | .inr _ => true

/-- Equivalence of `inLangWBool` with `InLangW`. -/
theorem inLangWBool_eq_true_iff {Z : Type} (w : List Nat) (v : Sum Nat Z) :
    inLangWBool w v = true <-> InLangW w v := by
  cases v with
  | inr _ => exact Iff.intro (fun _ => trivial) (fun _ => rfl)
  | inl k =>
    unfold inLangWBool InLangW
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact Iff.intro (fun h => match h with | Exists.intro m hm => by rw [<- hm.2]; exact hm.1)
      (fun h => Exists.intro k (And.intro h rfl))

/-- Predicate stating that a flat term lies in `L_w`. -/
def FlatTermInLangW {sig : Sig} {Z : Type} (w : List Nat) : FlatTerm sig (Sum Nat Z) -> Prop
  | .var v => InLangW w v
  | .app t => forall i, InLangW w (t.args i)

/-- Predicate stating that every variable in a Horn clause lies in `L_w`. -/
def ClauseInLangW {sig : Sig} {Z : Type} (w : List Nat) (c : HornClause sig Z) : Prop :=
  (forall p, Membership.mem c.ant p -> InLangW w p.1 /\ InLangW w p.2) /\
  match c.head with
  | .bot => True
  | .varEq a b => InLangW w a /\ InLangW w b
  | .appEq t rhs => (forall i, InLangW w (t.args i)) /\ InLangW w rhs

/-- Decidable Boolean test for `ClauseInLangW`. -/
def clauseInLangWBool {sig : Sig} {Z : Type} (w : List Nat) (c : HornClause sig Z) : Bool :=
  c.ant.all (fun p => inLangWBool w p.1 && inLangWBool w p.2) &&
  match c.head with
  | .bot => true
  | .varEq a b => inLangWBool w a && inLangWBool w b
  | .appEq t rhs => (List.finRange (sig.arity t.sym)).all (fun i => inLangWBool w (t.args i)) && inLangWBool w rhs

/-- Equivalence of `clauseInLangWBool` with `ClauseInLangW`. -/
theorem clauseInLangWBool_eq_true_iff {sig : Sig} {Z : Type} (w : List Nat) (c : HornClause sig Z) :
    clauseInLangWBool w c = true <-> ClauseInLangW w c := by
  unfold clauseInLangWBool ClauseInLangW
  simp only [Bool.and_eq_true, List.all_eq_true, inLangWBool_eq_true_iff]
  cases c.head with
  | bot => simp
  | varEq a b => simp only [Bool.and_eq_true, inLangWBool_eq_true_iff]
  | appEq t rhs =>
    simp only [Bool.and_eq_true, List.all_eq_true, inLangWBool_eq_true_iff]
    constructor
    . intro h
      exact And.intro h.1 (And.intro (fun i => h.2.1 i (List.mem_finRange i)) h.2.2)
    . intro h
      exact And.intro h.1 (And.intro (fun i _ => h.2.1 i) h.2.2)

/-- A single conditional definition `Gamma_i -> w_i = t_i` in a `w`-conditional DAG (Paper Eq. (4)). -/
structure CondDagEntry (sig : Sig) (Z : Type) where
  -- Existential variable index `w_i` conditionally defined by this entry.
  eIdx : Nat
  -- Antecedent equalities `Gamma_i` over `L_{i-1}`.
  ant : List (Prod (Sum Nat Z) (Sum Nat Z))
  -- Flat right-hand side term `t_i` over `L_{i-1}` (either a variable or flat application).
  rhs : FlatTerm sig (Sum Nat Z)
  deriving DecidableEq

/-- Matching relation stating that a Horn clause `c` supplies conditional definition `d`. -/
def CondEntryMatchesClause {sig : Sig} {Z : Type} (d : CondDagEntry sig Z) (c : HornClause sig Z) : Prop :=
  c.ant = d.ant /\
  match d.rhs with
  | .var v => c.head = .varEq (.inl d.eIdx) v \/ c.head = .varEq v (.inl d.eIdx)
  | .app t => c.head = .appEq t (.inl d.eIdx)

/-- Well-formedness of a conditional DAG `delta` built out of clause set `S` starting from already
defined existential indices `defined`. -/
def CondDagWFAux {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    List Nat -> List (CondDagEntry sig Z) -> Prop
  | _, [] => True
  | defined, d :: rest =>
    Not (Membership.mem defined d.eIdx) /\
    (forall p, Membership.mem d.ant p -> InLangW defined p.1 /\ InLangW defined p.2) /\
    FlatTermInLangW defined d.rhs /\
    (Exists fun c => Membership.mem S c /\ CondEntryMatchesClause d c) /\
    CondDagWFAux S (d.eIdx :: defined) rest

/-- A well-formed conditional DAG built out of clause set `S` (Paper Sec. 4.2). -/
def IsCondDag {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (delta : List (CondDagEntry sig Z)) : Prop :=
  CondDagWFAux S [] delta

/-- Ordered list of existential variable indices `w_1, ..., w_s` defined by conditional DAG `delta`. -/
def condDagVars {sig : Sig} {Z : Type} (delta : List (CondDagEntry sig Z)) : List Nat :=
  delta.map CondDagEntry.eIdx

/-- Monotonicity of `InLangW` under subset inclusion of variable lists. -/
theorem inLangW_mono {Z : Type} {w1 w2 : List Nat}
    (hsub : forall k, Membership.mem w1 k -> Membership.mem w2 k) {v : Sum Nat Z}
    (hv : InLangW w1 v) : InLangW w2 v := by
  cases v with | inl k => exact hsub k hv | inr _ => trivial

/-- Monotonicity of `FlatTermInLangW` under subset inclusion. -/
theorem flatTermInLangW_mono {sig : Sig} {Z : Type} {w1 w2 : List Nat}
    (hsub : forall k, Membership.mem w1 k -> Membership.mem w2 k) {t : FlatTerm sig (Sum Nat Z)}
    (ht : FlatTermInLangW w1 t) : FlatTermInLangW w2 t := by
  cases t with
  | var v => exact inLangW_mono hsub ht
  | app a => exact fun i => inLangW_mono hsub (ht i)

/-- Appending one fresh conditional definition entry over `defined ++ condDagVars delta` preserves
`CondDagWFAux`. -/
theorem condDagWFAux_append_singleton {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    (delta : List (CondDagEntry sig Z)) -> (defined : List Nat) -> (dNew : CondDagEntry sig Z) ->
    CondDagWFAux S defined delta ->
    Not (Membership.mem (defined ++ condDagVars delta) dNew.eIdx) ->
    (forall p, Membership.mem dNew.ant p ->
      InLangW (defined ++ condDagVars delta) p.1 /\ InLangW (defined ++ condDagVars delta) p.2) ->
    FlatTermInLangW (defined ++ condDagVars delta) dNew.rhs ->
    (Exists fun c => Membership.mem S c /\ CondEntryMatchesClause dNew c) ->
    CondDagWFAux S defined (delta ++ [dNew])
  | [], defined, dNew, _, hnot, hant, hrhs, hmatch => by
    simp only [condDagVars, List.map_nil, List.append_nil] at hnot hant hrhs
    exact And.intro hnot (And.intro hant (And.intro hrhs (And.intro hmatch trivial)))
  | d :: rest, defined, dNew, hwf, hnot, hant, hrhs, hmatch => by
    have hperm : forall k, Membership.mem (defined ++ condDagVars (d :: rest)) k <->
        Membership.mem ((d.eIdx :: defined) ++ condDagVars rest) k := fun k => by
      simp only [condDagVars, List.map_cons, List.mem_append, List.mem_cons]
      exact Iff.intro
        (fun h => match h with
          | Or.inl hd => Or.inl (Or.inr hd)
          | Or.inr (Or.inl he) => Or.inl (Or.inl he)
          | Or.inr (Or.inr hr) => Or.inr hr)
        (fun h => match h with
          | Or.inl (Or.inl he) => Or.inr (Or.inl he)
          | Or.inl (Or.inr hd) => Or.inl hd
          | Or.inr hr => Or.inr (Or.inr hr))
    refine And.intro hwf.1 (And.intro hwf.2.1 (And.intro hwf.2.2.1 (And.intro hwf.2.2.2.1 ?_)))
    exact condDagWFAux_append_singleton S rest (d.eIdx :: defined) dNew hwf.2.2.2.2
      (fun hm => hnot ((hperm dNew.eIdx).mpr hm))
      (fun p hp => And.intro (inLangW_mono (fun k hk => (hperm k).mp hk) (hant p hp).1)
        (inLangW_mono (fun k hk => (hperm k).mp hk) (hant p hp).2))
      (flatTermInLangW_mono (fun k hk => (hperm k).mp hk) hrhs) hmatch

/-- Single-variable substitution replacing existential variable `.inl k` by `t`. -/
def substSingleE {sig : Sig} {Z : Type} (k : Nat) (t : Term sig (Sum Nat Z)) :
    Sum Nat Z -> Term sig (Sum Nat Z)
  | .inl j => if j = k then t else .var (.inl j)
  | .inr z => .var (.inr z)

/-- Recursive quantifier-free unravelling `phi^i_delta` of a conditional DAG (Paper Sec. 4.2,
Footnote 3): `Gamma_i -> phi^{i+1}_delta[t_i / w_i]`. -/
def phiDeltaAux {sig : Sig} {Z : Type} :
    List (CondDagEntry sig Z) -> QFForm sig (Sum Nat Z) -> QFForm sig (Sum Nat Z)
  | [], body => body
  | d :: rest, body =>
    .imp (varEqListToQF d.ant) ((phiDeltaAux rest body).subst (substSingleE d.eIdx d.rhs.toTerm))

/-- Sequence a `Fin n`-indexed tuple of `Option alpha` values into an optional tuple. -/
def finSeqOpt {alpha : Type} : {n : Nat} -> (Fin n -> Option alpha) -> Option (Fin n -> alpha)
  | 0, _ => some Fin.elim0
  | n + 1, f =>
    match f (Fin.mk 0 (Nat.zero_lt_succ n)), finSeqOpt (fun i => f i.succ) with
    | some x0, some xs => some (fun i => Fin.cases x0 xs i)
    | _, _ => none

/-- Exact specification of `finSeqOpt`. -/
theorem finSeqOpt_spec {alpha : Type} :
    {n : Nat} -> (f : Fin n -> Option alpha) ->
    (forall g, finSeqOpt f = some g -> forall i, f i = some (g i)) /\
    ((forall i, Exists fun x => f i = some x) -> Exists fun g => finSeqOpt f = some g)
  | 0, f =>
    And.intro (fun _ _ i => Fin.elim0 i) (fun _ => Exists.intro Fin.elim0 rfl)
  | n + 1, f => by
    have ih := finSeqOpt_spec (fun i : Fin n => f i.succ)
    constructor
    . intro g hg i
      unfold finSeqOpt at hg
      cases h0 : f (Fin.mk 0 (Nat.zero_lt_succ n)) with
      | none => rw [h0] at hg; cases hg
      | some x0 =>
        rw [h0] at hg
        cases hr : finSeqOpt (fun j : Fin n => f j.succ) with
        | none => rw [hr] at hg; cases hg
        | some xs =>
          rw [hr] at hg
          have hgeq := Option.some.inj hg
          rw [<- hgeq]
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact ih.1 xs hr j
    . intro hall
      cases hall (Fin.mk 0 (Nat.zero_lt_succ n)) with
      | intro x0 hx0 =>
        cases ih.2 (fun j => hall j.succ) with
        | intro xs hxs =>
          exact Exists.intro (fun i => Fin.cases x0 xs i) (by unfold finSeqOpt; rw [hx0, hxs])

/-- Strip existential variables from an `e`-free term, returning `none` if any `.inl` occurs. -/
def stripTermE? {sig : Sig} {Z : Type} : Term sig (Sum Nat Z) -> Option (Term sig Z)
  | .var (.inl _) => none
  | .var (.inr z) => some (.var z)
  | .app f args =>
    match finSeqOpt (fun i => stripTermE? (args i)) with
    | some args' => some (.app f args')
    | none => none

/-- Exact semantic and completeness specification of `stripTermE?`. -/
theorem stripTermE?_spec {sig : Sig} {Z : Type} :
    (t : Term sig (Sum Nat Z)) ->
    (forall t', stripTermE? t = some t' ->
      forall (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier),
        evalTerm M rhoZ t' = evalTerm M (Sum.elim rhoE rhoZ) t) /\
    ((forall v, Membership.mem t.varList v -> InLangW [] v) -> Exists fun t' => stripTermE? t = some t')
  | .var (.inl _) =>
    And.intro (fun _ h => by cases h)
      (fun hv => False.elim (by cases hv (.inl _) (List.mem_cons_self ..)))
  | .var (.inr z) =>
    And.intro (fun t' h M _ rhoZ => by rw [<- Option.some.inj h]; rfl)
      (fun _ => Exists.intro (.var z) rfl)
  | .app f args => by
    have ih := fun i => stripTermE?_spec (args i)
    have hseq := finSeqOpt_spec (fun i => stripTermE? (args i))
    constructor
    . intro t' h M rhoE rhoZ
      unfold stripTermE? at h
      cases hs : finSeqOpt (fun i => stripTermE? (args i)) with
      | none => rw [hs] at h; cases h
      | some args' =>
        rw [hs] at h; rw [<- Option.some.inj h]
        unfold evalTerm; congr; funext i; exact (ih i).1 (args' i) (hseq.1 args' hs i) M rhoE rhoZ
    . intro hv
      have hall : forall i, Exists fun x => stripTermE? (args i) = some x := fun i =>
        (ih i).2 (fun v hvi => hv v ((mem_varList_app f args v).mpr (Exists.intro i hvi)))
      cases hseq.2 hall with
      | intro args' hargs' => exact Exists.intro (.app f args') (by unfold stripTermE?; rw [hargs'])

/-- Strip existential variables from an `e`-free quantifier-free formula. -/
def stripFormE? {sig : Sig} {Z : Type} : QFForm sig (Sum Nat Z) -> Option (QFForm sig Z)
  | .top => some .top
  | .bot => some .bot
  | .eq t u =>
    match stripTermE? t, stripTermE? u with
    | some t', some u' => some (.eq t' u')
    | _, _ => none
  | .neg p => (stripFormE? p).map QFForm.neg
  | .and p q =>
    match stripFormE? p, stripFormE? q with
    | some p', some q' => some (.and p' q')
    | _, _ => none
  | .or p q =>
    match stripFormE? p, stripFormE? q with
    | some p', some q' => some (.or p' q')
    | _, _ => none
  | .imp p q =>
    match stripFormE? p, stripFormE? q with
    | some p', some q' => some (.imp p' q')
    | _, _ => none

/-- Exact semantic and completeness specification of `stripFormE?`. -/
theorem stripFormE?_spec {sig : Sig} {Z : Type} :
    (phi : QFForm sig (Sum Nat Z)) ->
    (forall psi, stripFormE? phi = some psi ->
      forall (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier),
        evalQF M rhoZ psi <-> evalQF M (Sum.elim rhoE rhoZ) phi) /\
    ((forall v, Membership.mem phi.varList v -> InLangW [] v) -> Exists fun psi => stripFormE? phi = some psi)
  | .top => And.intro (fun psi h _ _ _ => by rw [<- Option.some.inj h]; exact Iff.rfl)
      (fun _ => Exists.intro .top rfl)
  | .bot => And.intro (fun psi h _ _ _ => by rw [<- Option.some.inj h]; exact Iff.rfl)
      (fun _ => Exists.intro .bot rfl)
  | .eq t u => by
    have ht := stripTermE?_spec t; have hu := stripTermE?_spec u
    constructor
    . intro psi h M rhoE rhoZ
      unfold stripFormE? at h
      cases h1 : stripTermE? t with
      | none => rw [h1] at h; cases h
      | some t' =>
        rw [h1] at h
        cases h2 : stripTermE? u with
        | none => rw [h2] at h; cases h
        | some u' =>
          rw [h2] at h; rw [<- Option.some.inj h]
          simp only [evalQF, ht.1 t' h1 M rhoE rhoZ, hu.1 u' h2 M rhoE rhoZ]
    . intro hv
      cases ht.2 (fun v hvt => hv v (List.mem_append_left _ hvt)) with
      | intro t' ht' =>
        cases hu.2 (fun v hvu => hv v (List.mem_append_right _ hvu)) with
        | intro u' hu' => exact Exists.intro (.eq t' u') (by unfold stripFormE?; rw [ht', hu'])
  | .neg p => by
    have ih := stripFormE?_spec p
    constructor
    . intro psi h M rhoE rhoZ
      unfold stripFormE? at h
      cases hp : stripFormE? p with
      | none => rw [hp] at h; cases h
      | some p' =>
        rw [hp] at h; simp only [Option.map_some] at h; rw [<- Option.some.inj h]
        simp only [evalQF, ih.1 p' hp M rhoE rhoZ]
    . intro hv
      cases ih.2 hv with
      | intro p' hp' => exact Exists.intro (.neg p') (by unfold stripFormE?; rw [hp']; rfl)
  | .and p q => by
    have ih1 := stripFormE?_spec p; have ih2 := stripFormE?_spec q
    constructor
    . intro psi h M rhoE rhoZ
      unfold stripFormE? at h
      cases hp : stripFormE? p with
      | none => rw [hp] at h; cases h
      | some p' =>
        rw [hp] at h; cases hq : stripFormE? q with
        | none => rw [hq] at h; cases h
        | some q' =>
          rw [hq] at h; rw [<- Option.some.inj h]
          simp only [evalQF, ih1.1 p' hp M rhoE rhoZ, ih2.1 q' hq M rhoE rhoZ]
    . intro hv
      cases ih1.2 (fun v hvp => hv v (List.mem_append_left _ hvp)) with
      | intro p' hp' =>
        cases ih2.2 (fun v hvq => hv v (List.mem_append_right _ hvq)) with
        | intro q' hq' => exact Exists.intro (.and p' q') (by unfold stripFormE?; rw [hp', hq'])
  | .or p q => by
    have ih1 := stripFormE?_spec p; have ih2 := stripFormE?_spec q
    constructor
    . intro psi h M rhoE rhoZ
      unfold stripFormE? at h
      cases hp : stripFormE? p with
      | none => rw [hp] at h; cases h
      | some p' =>
        rw [hp] at h; cases hq : stripFormE? q with
        | none => rw [hq] at h; cases h
        | some q' =>
          rw [hq] at h; rw [<- Option.some.inj h]
          simp only [evalQF, ih1.1 p' hp M rhoE rhoZ, ih2.1 q' hq M rhoE rhoZ]
    . intro hv
      cases ih1.2 (fun v hvp => hv v (List.mem_append_left _ hvp)) with
      | intro p' hp' =>
        cases ih2.2 (fun v hvq => hv v (List.mem_append_right _ hvq)) with
        | intro q' hq' => exact Exists.intro (.or p' q') (by unfold stripFormE?; rw [hp', hq'])
  | .imp p q => by
    have ih1 := stripFormE?_spec p; have ih2 := stripFormE?_spec q
    constructor
    . intro psi h M rhoE rhoZ
      unfold stripFormE? at h
      cases hp : stripFormE? p with
      | none => rw [hp] at h; cases h
      | some p' =>
        rw [hp] at h; cases hq : stripFormE? q with
        | none => rw [hq] at h; cases h
        | some q' =>
          rw [hq] at h; rw [<- Option.some.inj h]
          simp only [evalQF, ih1.1 p' hp M rhoE rhoZ, ih2.1 q' hq M rhoE rhoZ]
    . intro hv
      cases ih1.2 (fun v hvp => hv v (List.mem_append_left _ hvp)) with
      | intro p' hp' =>
        cases ih2.2 (fun v hvq => hv v (List.mem_append_right _ hvq)) with
        | intro q' hq' => exact Exists.intro (.imp p' q') (by unfold stripFormE?; rw [hp', hq'])

/-- Helper: substituting `substSingleE k t` eliminates `.inl k` when `t` lies in `L_defined`. -/
theorem term_substSingleE_inLangW {sig : Sig} {Z : Type} (defined : List Nat) (k : Nat)
    (t : Term sig (Sum Nat Z)) (ht : forall v, Membership.mem t.varList v -> InLangW defined v) :
    (s : Term sig (Sum Nat Z)) ->
    (forall v, Membership.mem s.varList v -> InLangW (k :: defined) v) ->
    forall v, Membership.mem (s.subst (substSingleE k t)).varList v -> InLangW defined v
  | .var (.inr z), _, v, hv => by
    simp only [Term.subst, substSingleE, Term.varList, List.mem_singleton] at hv
    rw [hv]; trivial
  | .var (.inl j), hs, v, hv => by
    unfold Term.subst substSingleE at hv
    by_cases hjk : j = k
    . simp only [hjk, ite_true] at hv; exact ht v hv
    . simp only [hjk, ite_false, Term.varList, List.mem_singleton] at hv
      rw [hv]
      have hj := hs (.inl j) (List.mem_cons_self ..)
      cases List.mem_cons.mp hj with
      | inl heq => exact False.elim (hjk heq)
      | inr hd => exact hd
  | .app f args, hs, v, hv => by
    unfold Term.subst at hv
    cases (mem_varList_app f _ v).mp hv with
    | intro i hi =>
      exact term_substSingleE_inLangW defined k t ht (args i)
        (fun u hu => hs u ((mem_varList_app f args u).mpr (Exists.intro i hu))) v hi

/-- Helper: substituting `substSingleE k t` inside a `QFForm` eliminates `.inl k`. -/
theorem form_substSingleE_inLangW {sig : Sig} {Z : Type} (defined : List Nat) (k : Nat)
    (t : Term sig (Sum Nat Z)) (ht : forall v, Membership.mem t.varList v -> InLangW defined v) :
    (phi : QFForm sig (Sum Nat Z)) ->
    (forall v, Membership.mem phi.varList v -> InLangW (k :: defined) v) ->
    forall v, Membership.mem (phi.subst (substSingleE k t)).varList v -> InLangW defined v
  | .top, _, _, hv => by cases hv
  | .bot, _, _, hv => by cases hv
  | .eq a b, hphi, v, hv => by
    cases List.mem_append.mp hv with
    | inl h1 =>
      exact term_substSingleE_inLangW defined k t ht a
        (fun u hu => hphi u (List.mem_append_left _ hu)) v h1
    | inr h2 =>
      exact term_substSingleE_inLangW defined k t ht b
        (fun u hu => hphi u (List.mem_append_right _ hu)) v h2
  | .neg p, hphi, v, hv => form_substSingleE_inLangW defined k t ht p hphi v hv
  | .and p q, hphi, v, hv => by
    cases List.mem_append.mp hv with
    | inl h1 =>
      exact form_substSingleE_inLangW defined k t ht p
        (fun u hu => hphi u (List.mem_append_left _ hu)) v h1
    | inr h2 =>
      exact form_substSingleE_inLangW defined k t ht q
        (fun u hu => hphi u (List.mem_append_right _ hu)) v h2
  | .or p q, hphi, v, hv => by
    cases List.mem_append.mp hv with
    | inl h1 =>
      exact form_substSingleE_inLangW defined k t ht p
        (fun u hu => hphi u (List.mem_append_left _ hu)) v h1
    | inr h2 =>
      exact form_substSingleE_inLangW defined k t ht q
        (fun u hu => hphi u (List.mem_append_right _ hu)) v h2
  | .imp p q, hphi, v, hv => by
    cases List.mem_append.mp hv with
    | inl h1 =>
      exact form_substSingleE_inLangW defined k t ht p
        (fun u hu => hphi u (List.mem_append_left _ hu)) v h1
    | inr h2 =>
      exact form_substSingleE_inLangW defined k t ht q
        (fun u hu => hphi u (List.mem_append_right _ hu)) v h2

/-- Helper: variables of `varEqListToQF ant` belong to `L_w` when every pair in `ant` lies in `L_w`. -/
theorem varEqListToQF_inLangW {sig : Sig} {Z : Type} (w : List Nat) :
    (ant : List (Prod (Sum Nat Z) (Sum Nat Z))) ->
    (forall p, Membership.mem ant p -> InLangW w p.1 /\ InLangW w p.2) ->
    forall v, Membership.mem (@varEqListToQF sig Z ant).varList v -> InLangW w v
  | [], _, _, hv => by cases hv
  | p :: rest, hant, v, hv => by
    unfold varEqListToQF at hv
    simp only [List.map_cons, QFForm.conj, QFForm.varList, Term.varList, List.mem_append, List.mem_singleton] at hv
    cases hv with
    | inl hp =>
      cases hp with
      | inl h1 => rw [h1]; exact (hant p (List.mem_cons_self ..)).1
      | inr h2 => rw [h2]; exact (hant p (List.mem_cons_self ..)).2
    | inr hr =>
      exact @varEqListToQF_inLangW sig Z w rest (fun q hq => hant q (List.mem_cons_of_mem _ hq)) v hr

/-- Every variable in `phiDeltaAux delta body` lies in `L_defined` whenever `body` lies in
`L(defined ++ condDagVars delta)`. -/
theorem phiDeltaAux_inLangW {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    (delta : List (CondDagEntry sig Z)) -> (defined : List Nat) -> (body : QFForm sig (Sum Nat Z)) ->
    CondDagWFAux S defined delta ->
    (forall v, Membership.mem body.varList v -> InLangW (defined ++ condDagVars delta) v) ->
    forall v, Membership.mem (phiDeltaAux delta body).varList v -> InLangW defined v
  | [], defined, body, _, hbody, v, hv => by
    simp only [condDagVars, List.map_nil, List.append_nil] at hbody
    exact hbody v hv
  | d :: rest, defined, body, hwf, hbody, v, hv => by
    unfold phiDeltaAux at hv
    cases List.mem_append.mp hv with
    | inl hant => exact varEqListToQF_inLangW defined d.ant hwf.2.1 v hant
    | inr hsub =>
      have ht : forall u, Membership.mem d.rhs.toTerm.varList u -> InLangW defined u := by
        intro u hu
        have hu' := (mem_varList_flatTerm_toTerm d.rhs u).mp hu
        have hrhs := hwf.2.2.1
        cases hr : d.rhs with
        | var x =>
          rw [hr] at hu' hrhs
          simp only [FlatTerm.varList, List.mem_singleton] at hu'
          rw [hu']; exact hrhs
        | app a =>
          rw [hr] at hu' hrhs
          cases (mem_finToList a.args u).mp hu' with
          | intro i hi => rw [<- hi]; exact hrhs i
      have hbody' : forall u, Membership.mem body.varList u ->
          InLangW ((d.eIdx :: defined) ++ condDagVars rest) u := fun u hu =>
        inLangW_mono (fun k hk => by
          simp only [condDagVars, List.map_cons, List.mem_append, List.mem_cons] at hk |-
          cases hk with
          | inl hd => exact Or.inl (Or.inr hd)
          | inr hr => cases hr with | inl he => exact Or.inl (Or.inl he) | inr hrr => exact Or.inr hrr)
          (hbody u hu)
      have hinner := phiDeltaAux_inLangW S rest (d.eIdx :: defined) body hwf.2.2.2.2 hbody'
      exact form_substSingleE_inLangW defined d.eIdx d.rhs.toTerm ht (phiDeltaAux rest body) hinner v hsub

/-- Unstripped quantifier-free formula `phi_delta` over `Sum Nat Z` for conditional DAG `delta`. -/
def phiDeltaRaw {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (delta : List (CondDagEntry sig Z)) : QFForm sig (Sum Nat Z) :=
  let body := QFForm.conj ((S.filter (clauseInLangWBool (condDagVars delta))).map hornClauseToQF)
  phiDeltaAux delta body

/-- Quantifier-free `L_0`-formula `phi_delta` over parameters `Z` extracted from conditional DAG
`delta` and clause set `S` (Paper Sec. 4.2). -/
def phiDeltaQF {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (delta : List (CondDagEntry sig Z)) : QFForm sig Z :=
  match stripFormE? (phiDeltaRaw S delta) with
  | some psi => psi
  | none => .top

/-- Exact semantic equivalence between `phiDeltaQF S delta` (over `Z`) and `phiDeltaRaw S delta`
(over `Sum Nat Z`) for every well-formed conditional DAG `delta`. -/
theorem evalQF_phiDeltaQF {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (delta : List (CondDagEntry sig Z)) (hwf : IsCondDag S delta)
    (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier) :
    evalQF M rhoZ (phiDeltaQF S delta) <-> evalQF M (Sum.elim rhoE rhoZ) (phiDeltaRaw S delta) := by
  have hconj_in : forall (phis : List (QFForm sig (Sum Nat Z))) (w : List Nat),
      (forall p, Membership.mem phis p -> forall v, Membership.mem p.varList v -> InLangW w v) ->
      forall v, Membership.mem (QFForm.conj phis).varList v -> InLangW w v := by
    intro phis w hall
    induction phis with
    | nil => intro _ hv; cases hv
    | cons p rest ih =>
      intro v hv
      cases List.mem_append.mp hv with
      | inl hp => exact hall p (List.mem_cons_self ..) v hp
      | inr hr => exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) v hr
  have hbody_in : forall v, Membership.mem
      (QFForm.conj ((S.filter (clauseInLangWBool (condDagVars delta))).map hornClauseToQF)).varList v ->
      InLangW ([] ++ condDagVars delta) v := by
    refine hconj_in _ (condDagVars delta) (fun p hp v hv => ?_)
    cases List.mem_map.mp hp with
    | intro c hc =>
      rw [<- hc.2] at hv
      have hcw := (clauseInLangWBool_eq_true_iff (condDagVars delta) c).mp (List.mem_filter.mp hc.1).2
      cases List.mem_append.mp hv with
      | inl hant => exact varEqListToQF_inLangW (condDagVars delta) c.ant hcw.1 v hant
      | inr hhd =>
        cases hch : c.head with
        | bot => rw [hch] at hhd; cases hhd
        | varEq a b =>
          have hcw2 := hcw.2; rw [hch] at hhd hcw2
          simp only [hornHeadToQF, QFForm.varList, Term.varList, List.mem_append, List.mem_singleton] at hhd
          cases hhd with | inl h1 => rw [h1]; exact hcw2.1 | inr h2 => rw [h2]; exact hcw2.2
        | appEq t rhs =>
          have hcw2 := hcw.2; rw [hch] at hhd hcw2
          simp only [hornHeadToQF, QFForm.varList, List.mem_append, Term.varList, List.mem_singleton] at hhd
          cases hhd with
          | inl ht =>
            have ht' := (mem_varList_flatTerm_toTerm (.app t) v).mp ht
            cases (mem_finToList t.args v).mp ht' with
            | intro i hi => rw [<- hi]; exact hcw2.1 i
          | inr hr => rw [hr]; exact hcw2.2
  have hefree : forall v, Membership.mem (phiDeltaRaw S delta).varList v -> InLangW [] v :=
    phiDeltaAux_inLangW S delta [] _ hwf hbody_in
  cases (stripFormE?_spec (phiDeltaRaw S delta)).2 hefree with
  | intro psi hpsi =>
    unfold phiDeltaQF; rw [hpsi]
    exact (stripFormE?_spec (phiDeltaRaw S delta)).1 psi hpsi M rhoE rhoZ

/-- Helper induction for Paper Lemma 4.1 (`phiDeltaAux` soundness). -/
theorem phiDeltaAux_sound {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier)
    (hS : evalClauseList M (Sum.elim rhoE rhoZ) S) :
    (delta : List (CondDagEntry sig Z)) -> (defined : List Nat) -> (body : QFForm sig (Sum Nat Z)) ->
    CondDagWFAux S defined delta ->
    evalQF M (Sum.elim rhoE rhoZ) body ->
    evalQF M (Sum.elim rhoE rhoZ) (phiDeltaAux delta body)
  | [], _, _, _, hbody => hbody
  | d :: rest, defined, body, hwf, hbody => by
    unfold phiDeltaAux; intro hant
    have hant' := (evalQF_varEqListToQF M (Sum.elim rhoE rhoZ) d.ant).mp hant
    have hval : rhoE d.eIdx = evalFlatTerm M (Sum.elim rhoE rhoZ) d.rhs := by
      cases hwf.2.2.2.1 with
      | intro c hc =>
        have hcM := hS c hc.1 (by rw [hc.2.1]; exact hant')
        cases hr : d.rhs with
        | var v =>
          have hm := hc.2.2; rw [hr] at hm
          cases hm with
          | inl h1 => rw [h1] at hcM; exact hcM
          | inr h2 => rw [h2] at hcM; exact hcM.symm
        | app t =>
          have hm := hc.2.2; rw [hr] at hm
          rw [hm] at hcM; exact hcM.symm
    rw [evalQF_subst]
    have henv : (fun v => evalTerm M (Sum.elim rhoE rhoZ) (substSingleE d.eIdx d.rhs.toTerm v)) =
        Sum.elim rhoE rhoZ := by
      funext v
      cases v with
      | inr z => rfl
      | inl j =>
        unfold substSingleE
        by_cases hjk : j = d.eIdx
        . simp only [hjk, ite_true, Sum.elim_inl]
          rw [<- evalFlatTerm_eq_evalTerm]; exact hval.symm
        . simp only [hjk, ite_false]; rfl
    rw [henv]
    exact phiDeltaAux_sound S M rhoE rhoZ hS rest (d.eIdx :: defined) body hwf.2.2.2.2 hbody

/-- **Paper Lemma 4.1 (`lem:oneside`):**
For every set of Horn clauses `S` and every well-formed conditional DAG `delta` built out of `S`,
`bigwedge S -> phi_delta` is valid in EUF. -/
theorem lemma4_1_oneside {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (delta : List (CondDagEntry sig Z)) (hwf : IsCondDag S delta)
    (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier)
    (hS : evalClauseList M (Sum.elim rhoE rhoZ) S) :
    evalQF M rhoZ (phiDeltaQF S delta) := by
  rw [evalQF_phiDeltaQF S delta hwf M rhoE rhoZ]
  refine phiDeltaAux_sound S M rhoE rhoZ hS delta [] _ hwf ?_
  rw [evalQF_conj]
  intro phi hphi
  cases List.mem_map.mp hphi with
  | intro c hc =>
    rw [<- hc.2]
    exact (evalQF_hornClauseToQF M (Sum.elim rhoE rhoZ) c).mpr
      (hS c (List.mem_filter.mp hc.1).1)

/-- Recursive evaluation of the conditional DAG assignment `sigma_delta` in structure `M`. -/
def condDagEvalAux {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    List (CondDagEntry sig Z) -> (Nat -> M.Carrier) -> (Nat -> M.Carrier)
  | [], rhoE => rhoE
  | d :: rest, rhoE =>
    let val := evalFlatTerm M (Sum.elim rhoE rhoZ) d.rhs
    condDagEvalAux M rhoZ rest (fun k => if k = d.eIdx then val else rhoE k)

/-- Evaluation `rhoW` of all existential variables defined by conditional DAG `delta` in `(M, rhoZ)`. -/
noncomputable def condDagEval {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (delta : List (CondDagEntry sig Z)) : Nat -> M.Carrier :=
  condDagEvalAux M rhoZ delta (fun _ => Classical.choice M.nonempty)

/-- Realization predicate (Paper Sec. 5): `delta` is realized in `(M, rhoZ)` starting from `rhoE`
when every antecedent `Gamma_i` evaluates to true along the sequential DAG assignment. -/
def CondDagRealizedAux {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    List (CondDagEntry sig Z) -> (Nat -> M.Carrier) -> Prop
  | [], _ => True
  | d :: rest, rhoE =>
    evalVarEqList (Sum.elim rhoE rhoZ) d.ant /\
    let val := evalFlatTerm M (Sum.elim rhoE rhoZ) d.rhs
    CondDagRealizedAux M rhoZ rest (fun k => if k = d.eIdx then val else rhoE k)

/-- Realization of conditional DAG `delta` in `(M, rhoZ)`. -/
def CondDagRealized {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (delta : List (CondDagEntry sig Z)) : Prop :=
  CondDagRealizedAux M rhoZ delta (fun _ => Classical.choice M.nonempty)

/-- Realization of `delta` together with `phiDeltaAux delta body` entails `body` under the DAG
evaluation `condDagEvalAux`. -/
theorem realized_phiDeltaAux {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    (delta : List (CondDagEntry sig Z)) -> (body : QFForm sig (Sum Nat Z)) -> (rhoE : Nat -> M.Carrier) ->
    CondDagRealizedAux M rhoZ delta rhoE ->
    evalQF M (Sum.elim rhoE rhoZ) (phiDeltaAux delta body) ->
    evalQF M (Sum.elim (condDagEvalAux M rhoZ delta rhoE) rhoZ) body
  | [], _, _, _, hphi => hphi
  | d :: rest, body, rhoE, hreal, hphi => by
    unfold phiDeltaAux at hphi
    have hsub := hphi ((evalQF_varEqListToQF M (Sum.elim rhoE rhoZ) d.ant).mpr hreal.1)
    rw [evalQF_subst] at hsub
    have henv : (fun v => evalTerm M (Sum.elim rhoE rhoZ) (substSingleE d.eIdx d.rhs.toTerm v)) =
        Sum.elim (fun k => if k = d.eIdx then evalFlatTerm M (Sum.elim rhoE rhoZ) d.rhs else rhoE k) rhoZ := by
      funext v
      cases v with
      | inr z => rfl
      | inl j =>
        unfold substSingleE
        by_cases hjk : j = d.eIdx
        . simp only [hjk, ite_true, Sum.elim_inl, evalFlatTerm_eq_evalTerm]
        . simp only [hjk, ite_false, Sum.elim_inl]; rfl
    rw [henv] at hsub
    exact realized_phiDeltaAux M rhoZ rest body _ hreal.2 hsub

/-- If `delta` is well-formed and realized in `(M, rhoZ)` and `M, rhoZ |= phiDeltaQF S delta`, then
every `L_w`-clause in `S` holds in `M` under `(condDagEval M rhoZ delta, rhoZ)`. -/
theorem realized_phiDeltaQF_entails_Lw {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (delta : List (CondDagEntry sig Z)) (hwf : IsCondDag S delta)
    (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (hreal : CondDagRealized M rhoZ delta) (hphi : evalQF M rhoZ (phiDeltaQF S delta)) :
    forall c, Membership.mem S c -> ClauseInLangW (condDagVars delta) c ->
      evalHornClause M (Sum.elim (condDagEval M rhoZ delta) rhoZ) c := by
  have hraw := (evalQF_phiDeltaQF S delta hwf M (fun _ => Classical.choice M.nonempty) rhoZ).mp hphi
  have hbody := realized_phiDeltaAux M rhoZ delta _ _ hreal hraw
  rw [evalQF_conj] at hbody
  intro c hc hcw
  exact (evalQF_hornClauseToQF M (Sum.elim (condDagEval M rhoZ delta) rhoZ) c).mp
    (hbody (hornClauseToQF c) (List.mem_map.mpr (Exists.intro c
      (And.intro (List.mem_filter.mpr (And.intro hc ((clauseInLangWBool_eq_true_iff _ c).mpr hcw))) rfl))))

/-- Appending an entry whose antecedent holds under `condDagEvalAux` preserves `CondDagRealizedAux`. -/
theorem condDagRealizedAux_append_singleton {sig : Sig} {Z : Type}
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    (delta : List (CondDagEntry sig Z)) -> (dNew : CondDagEntry sig Z) -> (rhoE : Nat -> M.Carrier) ->
    CondDagRealizedAux M rhoZ delta rhoE ->
    evalVarEqList (Sum.elim (condDagEvalAux M rhoZ delta rhoE) rhoZ) dNew.ant ->
    CondDagRealizedAux M rhoZ (delta ++ [dNew]) rhoE
  | [], _, _, _, hant => And.intro hant trivial
  | _ :: rest, dNew, _, hreal, hant =>
    And.intro hreal.1 (condDagRealizedAux_append_singleton M rhoZ rest dNew _ hreal.2 hant)

/-- Extract the unique conditional definition entry for variable `e` from clause `c` over `defined`,
if `c` defines `e` in terms of `L_defined`. -/
def extractDefFor {sig : Sig} {Z : Type} (defined : List Nat) (e : Nat)
    (c : HornClause sig Z) : Option (CondDagEntry sig Z) :=
  if c.ant.all (fun p => inLangWBool defined p.1 && inLangWBool defined p.2) then
    match c.head with
    | .bot => none
    | .varEq a b =>
      match a, b with
      | .inl ka, v =>
        if decide (ka = e) && inLangWBool defined v then some { eIdx := e, ant := c.ant, rhs := .var v }
        else match v with
          | .inl kb =>
            if decide (kb = e) && inLangWBool defined (.inl ka : Sum Nat Z) then
              some { eIdx := e, ant := c.ant, rhs := .var (.inl ka) }
            else none
          | .inr _ => none
      | .inr z, .inl kb =>
        if kb = e then some { eIdx := e, ant := c.ant, rhs := .var (.inr z) } else none
      | .inr _, .inr _ => none
    | .appEq t rhs =>
      match rhs with
      | .inl kr =>
        if decide (kr = e) &&
            (List.finRange (sig.arity t.sym)).all (fun i => inLangWBool defined (t.args i)) then
          some { eIdx := e, ant := c.ant, rhs := .app t }
        else none
      | .inr _ => none
  else none

/-- Soundness and completeness of `extractDefFor` relative to `CondEntryMatchesClause`. -/
theorem extractDefFor_spec {sig : Sig} {Z : Type} (defined : List Nat) (e : Nat)
    (c : HornClause sig Z) :
    (forall d, extractDefFor defined e c = some d ->
      d.eIdx = e /\
      (forall p, Membership.mem d.ant p -> InLangW defined p.1 /\ InLangW defined p.2) /\
      FlatTermInLangW defined d.rhs /\ CondEntryMatchesClause d c) /\
    (forall d, d.eIdx = e -> Not (Membership.mem defined e) ->
      (forall p, Membership.mem d.ant p -> InLangW defined p.1 /\ InLangW defined p.2) ->
      FlatTermInLangW defined d.rhs -> CondEntryMatchesClause d c ->
      extractDefFor defined e c = some d) := by
  constructor
  . intro d hd
    unfold extractDefFor at hd
    cases hant : c.ant.all (fun p => inLangWBool defined p.1 && inLangWBool defined p.2) with
    | false => rw [hant] at hd; cases hd
    | true =>
      rw [hant] at hd; simp only [ite_true] at hd
      have hantP : forall p, Membership.mem c.ant p -> InLangW defined p.1 /\ InLangW defined p.2 := by
        intro p hp
        have hb := List.all_eq_true.mp hant p hp
        simp only [Bool.and_eq_true, inLangWBool_eq_true_iff] at hb; exact hb
      cases hc : c.head with
      | bot => rw [hc] at hd; cases hd
      | varEq a b =>
        rw [hc] at hd; dsimp only at hd
        cases a with
        | inr za =>
          cases b with
          | inr _ => cases hd
          | inl kb =>
            dsimp only at hd
            by_cases hkb : kb = e
            . simp only [hkb, ite_true] at hd; rw [<- Option.some.inj hd]
              exact And.intro rfl (And.intro hantP (And.intro trivial
                (And.intro rfl (Or.inr (by rw [hc, hkb])))))
            . simp only [hkb, ite_false] at hd; cases hd
        | inl ka =>
          dsimp only at hd
          cases h1 : (decide (ka = e) && inLangWBool defined b) with
          | true =>
            rw [h1] at hd; simp only [ite_true] at hd; rw [<- Option.some.inj hd]
            simp only [Bool.and_eq_true, decide_eq_true_eq, inLangWBool_eq_true_iff] at h1
            exact And.intro rfl (And.intro hantP (And.intro h1.2
              (And.intro rfl (Or.inl (by rw [hc, h1.1])))))
          | false =>
            rw [h1] at hd; simp only [Bool.false_eq_true, ite_false] at hd
            cases b with
            | inr _ => cases hd
            | inl kb =>
              dsimp only at hd
              cases h2 : (decide (kb = e) && inLangWBool defined (.inl ka : Sum Nat Z)) with
              | false => rw [h2] at hd; cases hd
              | true =>
                rw [h2] at hd; simp only [ite_true] at hd; rw [<- Option.some.inj hd]
                simp only [Bool.and_eq_true, decide_eq_true_eq, inLangWBool_eq_true_iff] at h2
                exact And.intro rfl (And.intro hantP (And.intro h2.2
                  (And.intro rfl (Or.inr (by rw [hc, h2.1])))))
      | appEq t rhs =>
        rw [hc] at hd; dsimp only at hd
        cases rhs with
        | inr _ => cases hd
        | inl kr =>
          dsimp only at hd
          cases h1 : (decide (kr = e) &&
              (List.finRange (sig.arity t.sym)).all (fun i => inLangWBool defined (t.args i))) with
          | false => rw [h1] at hd; cases hd
          | true =>
            rw [h1] at hd; simp only [ite_true] at hd; rw [<- Option.some.inj hd]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              inLangWBool_eq_true_iff] at h1
            exact And.intro rfl (And.intro hantP
              (And.intro (fun i => h1.2 i (List.mem_finRange i))
                (And.intro rfl (by rw [hc, h1.1]))))
  . intro d he hnot hant hrhs hmatch
    cases d with
    | mk de dant drhs =>
      simp only at he hnot hant hrhs
      subst he
      unfold extractDefFor
      have hantB : c.ant.all (fun p => inLangWBool defined p.1 && inLangWBool defined p.2) = true := by
        rw [hmatch.1, List.all_eq_true]
        intro p hp
        simp only [Bool.and_eq_true, inLangWBool_eq_true_iff]; exact hant p hp
      rw [hantB]; simp only [ite_true]
      cases drhs with
      | var v =>
        have hvB : inLangWBool defined v = true := (inLangWBool_eq_true_iff defined v).mpr hrhs
        cases hmatch.2 with
        | inl h1 =>
          rw [h1]; dsimp only
          have hb : (decide (de = de) && inLangWBool defined v) = true := by simp [hvB]
          rw [hb]; simp only [ite_true, hmatch.1]
        | inr h2 =>
          rw [h2]; dsimp only
          cases v with
          | inr z => dsimp only; simp only [ite_true, hmatch.1]
          | inl kv =>
            dsimp only
            have hne : Not (kv = de) := fun heq => hnot (by rw [<- heq]; exact hrhs)
            have hb1 : (decide (kv = de) && inLangWBool defined (.inl de : Sum Nat Z)) = false := by
              simp [hne]
            rw [hb1]; simp only [Bool.false_eq_true, ite_false, decide_true, Bool.true_and, hvB,
              ite_true, hmatch.1]
      | app t =>
        rw [hmatch.2]; dsimp only
        have hallB : (List.finRange (sig.arity t.sym)).all (fun i => inLangWBool defined (t.args i)) = true := by
          rw [List.all_eq_true]; intro i _
          exact (inLangWBool_eq_true_iff defined _).mpr (hrhs i)
        have hb : (decide (de = de) &&
            (List.finRange (sig.arity t.sym)).all (fun i => inLangWBool defined (t.args i))) = true := by
          simp [hallB]
        rw [hb]; simp only [ite_true, hmatch.1]

/-- Finite recursive enumeration of all conditional DAGs built from clause set `S` using variables
drawn from `remE` on top of `defined`. -/
def allCondDagsAux {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    Nat -> List Nat -> List Nat -> List (List (CondDagEntry sig Z))
  | 0, _, _ => [[]]
  | fuel + 1, defined, remE =>
    [] :: remE.flatMap (fun e =>
      (S.filterMap (extractDefFor defined e)).flatMap (fun d =>
        (allCondDagsAux S fuel (e :: defined) (remE.filter (fun k => !(decide (k = e))))).map
          (fun rest => d :: rest)))

/-- Complete finite list of all conditional DAGs extractable from `S` over variable pool `ePool`. -/
def allCondDags {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) (ePool : List Nat) :
    List (List (CondDagEntry sig Z)) :=
  allCondDagsAux S ePool.length [] ePool

/-- Every conditional DAG produced by `allCondDagsAux` is well-formed when `remE` is disjoint from
`defined`. -/
theorem allCondDagsAux_wf {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    (fuel : Nat) -> (defined remE : List Nat) ->
    (forall e, Membership.mem remE e -> Not (Membership.mem defined e)) ->
    forall delta, Membership.mem (allCondDagsAux S fuel defined remE) delta ->
      CondDagWFAux S defined delta
  | 0, _, _, _, delta, hmem => by
    simp only [allCondDagsAux, List.mem_singleton] at hmem; rw [hmem]; trivial
  | fuel + 1, defined, remE, hdisj, delta, hmem => by
    unfold allCondDagsAux at hmem
    cases List.mem_cons.mp hmem with
    | inl hnil => rw [hnil]; trivial
    | inr hflat =>
      cases List.mem_flatMap.mp hflat with
      | intro e he =>
        cases List.mem_flatMap.mp he.2 with
        | intro d hd =>
          cases List.mem_filterMap.mp hd.1 with
          | intro c hc =>
            have hsp := (extractDefFor_spec defined e c).1 d hc.2
            cases List.mem_map.mp hd.2 with
            | intro rest hrest =>
              rw [<- hrest.2]
              have hdisj' : forall k, Membership.mem (remE.filter (fun m => !(decide (m = e)))) k ->
                  Not (Membership.mem (e :: defined) k) := by
                intro k hk hmem'
                have hkf := List.mem_filter.mp hk
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hkf
                cases List.mem_cons.mp hmem' with
                | inl hke => exact hkf.2 hke
                | inr hkd => exact hdisj k hkf.1 hkd
              have hrestWF := allCondDagsAux_wf S fuel (e :: defined) _ hdisj' rest hrest.1
              unfold CondDagWFAux; rw [hsp.1]
              exact And.intro (hdisj e he.1)
                (And.intro hsp.2.1 (And.intro hsp.2.2.1
                  (And.intro (Exists.intro c (And.intro hc.1 hsp.2.2.2)) hrestWF)))

/-- Completeness of `allCondDagsAux`: every well-formed conditional DAG of length `<= fuel` whose
variables lie in `remE` belongs to `allCondDagsAux S fuel defined remE`. -/
theorem mem_allCondDagsAux_of_wf {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    (delta : List (CondDagEntry sig Z)) -> (fuel : Nat) -> (defined remE : List Nat) ->
    delta.length <= fuel ->
    CondDagWFAux S defined delta ->
    (forall k, Membership.mem (condDagVars delta) k -> Membership.mem remE k) ->
    Membership.mem (allCondDagsAux S fuel defined remE) delta
  | [], 0, _, _, _, _, _ => List.mem_cons_self ..
  | [], _ + 1, _, _, _, _, _ => List.mem_cons_self ..
  | _ :: _, 0, _, _, hle, _, _ => False.elim (by simp at hle)
  | d :: rest, fuel + 1, defined, remE, hle, hwf, hsub => by
    unfold allCondDagsAux
    apply List.mem_cons_of_mem
    have hde : Membership.mem remE d.eIdx := hsub d.eIdx (List.mem_cons_self ..)
    refine List.mem_flatMap.mpr (Exists.intro d.eIdx (And.intro hde ?_))
    cases hwf.2.2.2.1 with
    | intro c hc =>
      have hext := (extractDefFor_spec defined d.eIdx c).2 d rfl hwf.1 hwf.2.1 hwf.2.2.1 hc.2
      refine List.mem_flatMap.mpr (Exists.intro d
        (And.intro (List.mem_filterMap.mpr (Exists.intro c (And.intro hc.1 hext))) ?_))
      refine List.mem_map.mpr (Exists.intro rest (And.intro ?_ rfl))
      have hnot_rest : forall k, Membership.mem (condDagVars rest) k -> Not (k = d.eIdx) := by
        have haux : forall (l : List (CondDagEntry sig Z)) (defL : List Nat),
            CondDagWFAux S defL l -> Membership.mem defL d.eIdx ->
            forall k, Membership.mem (condDagVars l) k -> Not (k = d.eIdx) := by
          intro l
          induction l with
          | nil => intro _ _ _ _ hk; cases hk
          | cons x xs ih =>
            intro defL hwx hmem k hk
            cases List.mem_cons.mp hk with
            | inl hkx => rw [hkx]; exact fun heq => hwx.1 (by rw [heq]; exact hmem)
            | inr hkxs => exact ih (x.eIdx :: defL) hwx.2.2.2.2 (List.mem_cons_of_mem _ hmem) k hkxs
        exact haux rest (d.eIdx :: defined) hwf.2.2.2.2 (List.mem_cons_self ..)
      exact mem_allCondDagsAux_of_wf S rest fuel (d.eIdx :: defined)
        (remE.filter (fun k => !(decide (k = d.eIdx)))) (by simp at hle; omega) hwf.2.2.2.2
        (fun k hk => List.mem_filter.mpr (And.intro (hsub k (List.mem_cons_of_mem _ hk))
          (by simp [hnot_rest k hk])))

/-- Every well-formed conditional DAG `delta` over `S` has a `Nodup` variable list `condDagVars delta`. -/
theorem condDagVars_nodup {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    (delta : List (CondDagEntry sig Z)) -> (defined : List Nat) ->
    CondDagWFAux S defined delta -> (condDagVars delta).Nodup
  | [], _, _ => List.nodup_nil
  | d :: rest, defined, hwf => by
    have hnot : Not (Membership.mem (condDagVars rest) d.eIdx) := by
      have haux : forall (l : List (CondDagEntry sig Z)) (defL : List Nat),
          CondDagWFAux S defL l -> Membership.mem defL d.eIdx ->
          Not (Membership.mem (condDagVars l) d.eIdx) := by
        intro l
        induction l with
        | nil => intro _ _ _ h; cases h
        | cons x xs ih =>
          intro defL hwx hmem h
          cases List.mem_cons.mp h with
          | inl heq => exact hwx.1 (by rw [<- heq]; exact hmem)
          | inr hr => exact ih (x.eIdx :: defL) hwx.2.2.2.2 (List.mem_cons_of_mem _ hmem) hr
      exact haux rest (d.eIdx :: defined) hwf.2.2.2.2 (List.mem_cons_self ..)
    exact List.nodup_cons.mpr (And.intro hnot (condDagVars_nodup S rest (d.eIdx :: defined) hwf.2.2.2.2))

/-- Exact completeness of `allCondDags`: every well-formed conditional DAG over `S` whose defined
variables belong to `ePool` appears in `allCondDags S ePool`. -/
theorem mem_allCondDags_of_wf {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (ePool : List Nat) (delta : List (CondDagEntry sig Z)) (hwf : IsCondDag S delta)
    (hsub : forall k, Membership.mem (condDagVars delta) k -> Membership.mem ePool k) :
    Membership.mem (allCondDags S ePool) delta := by
  have hlen : delta.length <= ePool.length := by
    have hnd := condDagVars_nodup S delta [] hwf
    have hle := nodup_length_le_of_subset (condDagVars delta) ePool hnd hsub
    simp only [condDagVars, List.length_map] at hle; exact hle
  exact mem_allCondDagsAux_of_wf S delta ePool.length [] ePool hlen hwf hsub

/-- Output formula of Algorithm 2 extracted from a saturated clause set `S_3` and variable pool
`ePool`: the conjunction of `phiDeltaQF S_3 delta` over all conditional DAGs `delta`. -/
def condFlatUI_of_S3 {sig : Sig} {Z : Type} (ePool : List Nat) (S_3 : List (HornClause sig Z)) :
    QFForm sig Z :=
  QFForm.conj ((allCondDags S_3 ePool).map (phiDeltaQF S_3))

/-- Computable Algorithm 2 EUF uniform interpolant for a flat constraint `lits`. -/
def condFlatUI {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) : QFForm sig Z :=
  condFlatUI_of_S3 (condEPool lits) (condS3 lits)

/-- Computable Algorithm 2 EUF uniform interpolant for an arbitrary quantifier-free formula `phi`
(via DNF + flattening + `condFlatUI` per disjunct). -/
def condUI {sig : Sig} {Z : Type} [DecidableEq Z]
    (phi : QFForm sig (Sum Nat Z)) : QFForm sig Z :=
  QFForm.disj ((toDNF phi).map (fun cube => condFlatUI (flattenCube cube)))

/-- Abstract saturation specification satisfied by any irredundant Step 2 fixpoint `S_3` (both
`condS3 lits` and any fuel-bounded `pruneSubsumed (saturateStep2Fuel ...)` reaching `none`). -/
structure IsSaturatedS3 {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) (S_3 : List (HornClause sig Z)) : Prop where
  -- Every clause in `S_3` is canonically normalized relative to `condZPool lits`.
  norm : forall c, Membership.mem S_3 c -> ClauseNorm (condZPool lits) c
  -- Every clause in `S_3` uses only variables and symbols from `lits`.
  inPool : forall c, Membership.mem S_3 c ->
    ClauseInPool (condEPool lits) (condZPool lits) (condSymPool lits) c
  -- Every clause in `S_3` is Step 2-derivable from `step1Clauses`.
  sub_deriv : forall c, Membership.mem S_3 c ->
    Step2Deriv (condZPool lits) (step1Clauses (condZPool lits) lits) c
  -- Every Step 2-derivable clause is subsumed by some clause in `S_3`.
  cov_deriv : forall c, Step2Deriv (condZPool lits) (step1Clauses (condZPool lits) lits) c ->
    SubsumedBy S_3 c

/-- Closure of any `IsSaturatedS3` clause set under Step 2 rewriting modulo subsumption. -/
theorem isSaturatedS3_closed_step2 {sig : Sig} {Z : Type} [DecidableEq Z]
    {lits : List (FlatLit sig (Sum Nat Z))} {S_3 : List (HornClause sig Z)}
    (hsat : IsSaturatedS3 lits S_3) {r C c' : HornClause sig Z}
    (hr : Membership.mem S_3 r) (hC : Membership.mem S_3 C)
    (hstep : Step2Rewrite (condZPool lits) r C c') : SubsumedBy S_3 c' := by
  cases hsat.sub_deriv r hr with
  | intro dr hdr =>
    cases hsat.sub_deriv C hC with
    | intro dC hdC =>
      exact hsat.cov_deriv c' (Exists.intro (dC + 1) (Step2DerivN.step hdr hdC hstep))

/-- Any fuel-bounded Step 2 run reaching `findStep2New? = none` produces an `IsSaturatedS3` set
after `pruneSubsumed`. -/
theorem isSaturatedS3_of_fuel_closed {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) (fuel : Nat)
    (hclosed : findStep2New? (condZPool lits)
      (saturateStep2Fuel (condZPool lits) fuel (step1Clauses (condZPool lits) lits)) = none) :
    IsSaturatedS3 lits
      (pruneSubsumed (saturateStep2Fuel (condZPool lits) fuel (step1Clauses (condZPool lits) lits))) := by
  let zPool := condZPool lits
  let S2 := step1Clauses zPool lits
  let Ssat := saturateStep2Fuel zPool fuel S2
  have hS2ni := step1Clauses_norm_inPool lits
  have hinv := saturateStep2Fuel_inv fuel S2 (nodup_dedup _)
    (fun c hc => And.intro (hS2ni c hc).1 (And.intro (hS2ni c hc).2 (Exists.intro 0 (Step2DerivN.base hc))))
  refine IsSaturatedS3.mk
    (fun c hc => (hinv.2.2 c (pruneSubsumed_subset Ssat hc)).1)
    (fun c hc => (hinv.2.2 c (pruneSubsumed_subset Ssat hc)).2.1)
    (fun c hc => (hinv.2.2 c (pruneSubsumed_subset Ssat hc)).2.2) ?_
  intro c hderiv
  cases hderiv with
  | intro d hd =>
    have hsubS : SubsumedBy Ssat c :=
      step2DerivN_subsumed_of_closed hS2ni (fun x hx => (hinv.2.2 x hx).1)
        (fun x hx => Exists.intro x (And.intro (hinv.2.1 x hx) (subsumes_refl x)))
        ((findStep2New?_spec zPool Ssat).2 hclosed) hd
    cases hsubS with
    | intro c0 hc0 =>
      cases pruneSubsumed_covers Ssat (fun x hx => (hinv.2.2 x hx).1) c0 hc0.1 with
      | intro c3 hc3 => exact Exists.intro c3 (And.intro hc3.1 (subsumes_trans hc3.2 hc0.2))

/-- The canonical computable clause set `condS3 lits` unconditionally satisfies `IsSaturatedS3`. -/
theorem condS3_isSaturatedS3 {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) : IsSaturatedS3 lits (condS3 lits) := by
  unfold condS3 saturateStep2
  exact isSaturatedS3_of_fuel_closed lits
    (clauseUniverse (condEPool lits) (condZPool lits) (condSymPool lits)).length
    (saturateStep2Fuel_closed _ (step1Clauses (condZPool lits) lits) (nodup_dedup _)
      (step1Clauses_norm_inPool lits) (Nat.sub_le _ _))

end PNP.GhilardiGK22CondDagSaturationCore
