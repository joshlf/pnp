/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GhilardiGK22CondDagSaturationCore

/-!
# Ghilardi-Gianola-Kapur (2022) Finite Ground Completion & Theorem 5.2

This module completes the finite ground completion proof and completeness theorem for Algorithm 2
(the Conditional Algorithm) from:
- Silvio Ghilardi, Alessandro Gianola, and Deepak Kapur,
  *"Uniform Interpolants in EUF: Algorithms using DAG-representations"*,
  *Logical Methods in Computer Science* **18**(2:2), pp. 2:1-2:24 (2022),
  `doi:10.46298/lmcs-18(2:2)2022`, `arXiv:2002.09784v3`.

## Contents

- Maximal realized conditional DAG selection (`list_exists_max`, `nil_mem_allCondDagsAux`,
  `allCondDagsAux_vars_subset`) and realization invariants (`RealizedPair`, `RealizedAnt`,
  `norm0`, `realizedAnt_normAnt`, `no_realized_bot`).
- Saturated `.appEq` rewriting (`rewriteAppArgs_aux`, `rewriteAppAllE`) and contradiction-freedom
  under representative evaluation (`no_evalNorm_false_bot`).
- Finite ground completion (`CompState`, `CompInv`, `lemma5_4_completion_inv`, Paper Lemma 5.4).
- Soundness and completeness of Algorithm 2 on any saturated clause set and on flat/general QF
  formulas (`theorem5_2_of_saturated`, `theorem5_2_condFlatUI`, `theorem5_2_condUI`, Paper
  Theorem 5.2), and semantic equivalence of Algorithms 1 and 2 (`alg1_equiv_alg2_flat`,
  `alg1_equiv_alg2`).
-/

set_option autoImplicit false

namespace PNP.GhilardiGK22CompletionTheorem

open PNP.Huet80AbstractRewritingCore
open PNP.GhilardiGK22EUFSyntaxAndDagCore
open PNP.GhilardiGK22TableauxAlgorithmCore
open PNP.GhilardiGK22CondDagSaturationCore

/-! ## Section 1: Finite Ground Completion, Lemma 5.4, Theorem 5.2, and Algorithm Equivalence -/

/-- Any list containing an element satisfying `P` contains one maximizing a `Nat` measure `f`. -/
theorem list_exists_max {alpha : Type} (f : alpha -> Nat) (P : alpha -> Prop) :
    (l : List alpha) -> (Exists fun x => Membership.mem l x /\ P x) ->
    Exists fun x => Membership.mem l x /\ P x /\ forall y, Membership.mem l y -> P y -> f y <= f x
  | [], Exists.intro _ hx => by cases hx.1
  | a :: rest, hex => by
    by_cases hrest : Exists fun x => Membership.mem rest x /\ P x
    . cases list_exists_max f P rest hrest with
      | intro m hm =>
        by_cases ha : P a
        . by_cases hcmp : f m <= f a
          . refine Exists.intro a (And.intro (List.mem_cons_self ..) (And.intro ha (fun y hy hPy => ?_)))
            cases List.mem_cons.mp hy with
            | inl hya => rw [hya]; exact Nat.le_refl _
            | inr hyr => exact Nat.le_trans (hm.2.2 y hyr hPy) hcmp
          . refine Exists.intro m (And.intro (List.mem_cons_of_mem _ hm.1) (And.intro hm.2.1 (fun y hy hPy => ?_)))
            cases List.mem_cons.mp hy with
            | inl hya => rw [hya]; omega
            | inr hyr => exact hm.2.2 y hyr hPy
        . refine Exists.intro m (And.intro (List.mem_cons_of_mem _ hm.1) (And.intro hm.2.1 (fun y hy hPy => ?_)))
          cases List.mem_cons.mp hy with
          | inl hya => rw [hya] at hPy; exact False.elim (ha hPy)
          | inr hyr => exact hm.2.2 y hyr hPy
    . cases hex with
      | intro x hx =>
        cases List.mem_cons.mp hx.1 with
        | inr hxr => exact False.elim (hrest (Exists.intro x (And.intro hxr hx.2)))
        | inl hxa =>
          rw [hxa] at hx
          refine Exists.intro a (And.intro (List.mem_cons_self ..) (And.intro hx.2 (fun y hy hPy => ?_)))
          cases List.mem_cons.mp hy with
          | inl hya => rw [hya]; exact Nat.le_refl _
          | inr hyr => exact False.elim (hrest (Exists.intro y (And.intro hyr hPy)))

/-- The empty conditional DAG `[]` always belongs to `allCondDagsAux`. -/
theorem nil_mem_allCondDagsAux {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
    (fuel : Nat) (defined remE : List Nat) :
    Membership.mem (allCondDagsAux S fuel defined remE) [] := by
  cases fuel <;> exact List.mem_cons_self ..

/-- Every variable defined in a conditional DAG produced by `allCondDagsAux` lies in `remE`. -/
theorem allCondDagsAux_vars_subset {sig : Sig} {Z : Type} (S : List (HornClause sig Z)) :
    (fuel : Nat) -> (defined remE : List Nat) ->
    forall delta, Membership.mem (allCondDagsAux S fuel defined remE) delta ->
      forall k, Membership.mem (condDagVars delta) k -> Membership.mem remE k
  | 0, _, _, delta, hmem, k, hk => by
    simp only [allCondDagsAux, List.mem_singleton] at hmem
    rw [hmem] at hk; cases hk
  | fuel + 1, defined, remE, delta, hmem, k, hk => by
    unfold allCondDagsAux at hmem
    cases List.mem_cons.mp hmem with
    | inl hnil => rw [hnil] at hk; cases hk
    | inr hflat =>
      cases List.mem_flatMap.mp hflat with
      | intro e he =>
        cases List.mem_flatMap.mp he.2 with
        | intro d hd =>
          cases List.mem_filterMap.mp hd.1 with
          | intro c hc =>
            have hde := (extractDefFor_spec defined e c).1 d hc.2
            cases List.mem_map.mp hd.2 with
            | intro rest hrest =>
              rw [<- hrest.2] at hk
              cases List.mem_cons.mp hk with
              | inl hkd => rw [hkd, hde.1]; exact he.1
              | inr hkr =>
                exact (List.mem_filter.mp
                  (allCondDagsAux_vars_subset S fuel (e :: defined)
                    (remE.filter (fun m => !(decide (m = e)))) rest hrest.1 k hkr)).1

/-- A variable pair `(a, b)` is realized in `(M, rhoW, rhoZ)` over `L_w` when both endpoints lie in
`L_w` and evaluate to the same carrier element. -/
def RealizedPair {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC)
    (p : Prod (Sum Nat Z) (Sum Nat Z)) : Prop :=
  InLangW w p.1 /\ InLangW w p.2 /\ Sum.elim rhoW rhoZ p.1 = Sum.elim rhoW rhoZ p.2

/-- An antecedent equality list is realized over `L_w` when every constituent pair is realized. -/
def RealizedAnt {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC)
    (ant : List (Prod (Sum Nat Z) (Sum Nat Z))) : Prop :=
  forall p, Membership.mem ant p -> RealizedPair w rhoW rhoZ p

/-- Normalization map sending `L_w`-variables to their concrete `M`-values (`Sum.inl`) and residual
`e \ w` variables to symbolic constants (`Sum.inr`). -/
def norm0 {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC) :
    Sum Nat Z -> Sum MC Nat
  | .inr z => .inl (rhoZ z)
  | .inl k => if w.any (fun m => decide (m = k)) then .inl (rhoW k) else .inr k

/-- On `L_w`-variables, `norm0` evaluates directly to `.inl (Sum.elim rhoW rhoZ v)`. -/
theorem norm0_of_inLangW {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC)
    {v : Sum Nat Z} (hv : InLangW w v) :
    norm0 w rhoW rhoZ v = .inl (Sum.elim rhoW rhoZ v) := by
  cases v with
  | inr _ => rfl
  | inl k =>
    have hb : w.any (fun m => decide (m = k)) = true :=
      List.any_eq_true.mpr (Exists.intro k (And.intro hv (decide_eq_true rfl)))
    unfold norm0; simp only [hb, ite_true, Sum.elim_inl]

/-- On `e_k` outside `w`, `norm0` leaves `k` symbolic as `.inr k`. -/
theorem norm0_of_not_mem {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC)
    {k : Nat} (hk : Not (Membership.mem w k)) :
    norm0 w rhoW rhoZ (.inl k) = .inr k := by
  have hb : w.any (fun m => decide (m = k)) = false := by
    cases h : w.any (fun m => decide (m = k)) with
    | false => rfl
    | true =>
      cases List.any_eq_true.mp h with
      | intro m hm => rw [of_decide_eq_true hm.2] at hm; exact False.elim (hk hm.1)
  unfold norm0; simp only [hb, Bool.false_eq_true, ite_false]

/-- Equal `norm0` images imply either syntactic equality or a `RealizedPair` over `L_w`. -/
theorem eq_or_realizedPair_of_norm0_eq {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC)
    (rhoZ : Z -> MC) {a b : Sum Nat Z} (heq : norm0 w rhoW rhoZ a = norm0 w rhoW rhoZ b) :
    a = b \/ RealizedPair w rhoW rhoZ (a, b) := by
  cases a with
  | inr za =>
    cases b with
    | inr zb =>
      exact Or.inr (And.intro trivial (And.intro trivial (Sum.inl.inj heq)))
    | inl kb =>
      simp only [norm0] at heq
      cases hb : w.any (fun m => decide (m = kb)) with
      | false => rw [hb] at heq; simp at heq
      | true =>
        rw [hb] at heq; simp only [ite_true] at heq
        have hmem : Membership.mem w kb := by
          cases List.any_eq_true.mp hb with | intro m hm => rw [<- of_decide_eq_true hm.2]; exact hm.1
        exact Or.inr (And.intro trivial (And.intro hmem (Sum.inl.inj heq)))
  | inl ka =>
    simp only [norm0] at heq
    cases ha : w.any (fun m => decide (m = ka)) with
    | true =>
      rw [ha] at heq; simp only [ite_true] at heq
      have hma : Membership.mem w ka := by
        cases List.any_eq_true.mp ha with | intro m hm => rw [<- of_decide_eq_true hm.2]; exact hm.1
      cases b with
      | inr zb => exact Or.inr (And.intro hma (And.intro trivial (Sum.inl.inj heq)))
      | inl kb =>
        dsimp only at heq
        cases hb : w.any (fun m => decide (m = kb)) with
        | false => rw [hb] at heq; simp at heq
        | true =>
          rw [hb] at heq; simp only [ite_true] at heq
          have hmb : Membership.mem w kb := by
            cases List.any_eq_true.mp hb with | intro m hm => rw [<- of_decide_eq_true hm.2]; exact hm.1
          exact Or.inr (And.intro hma (And.intro hmb (Sum.inl.inj heq)))
    | false =>
      rw [ha] at heq; simp only [Bool.false_eq_true, ite_false] at heq
      cases b with
      | inr _ => cases heq
      | inl kb =>
        dsimp only at heq
        cases hb : w.any (fun m => decide (m = kb)) with
        | true => rw [hb] at heq; simp at heq
        | false =>
          rw [hb] at heq; simp only [Bool.false_eq_true, ite_false] at heq
          exact Or.inl (congrArg Sum.inl (Sum.inr.inj heq))

/-- `normAnt` preserves `RealizedAnt` even when raw input pairs also include syntactic identities. -/
theorem realizedAnt_normAnt {Z MC : Type} [DecidableEq Z] (zPool : List Z) (w : List Nat)
    (rhoW : Nat -> MC) (rhoZ : Z -> MC) (raw : List (Prod (Sum Nat Z) (Sum Nat Z)))
    (hraw : forall p, Membership.mem raw p -> p.1 = p.2 \/ RealizedPair w rhoW rhoZ p) :
    RealizedAnt w rhoW rhoZ (normAnt zPool raw) := by
  intro q hq
  cases (mem_normAnt_iff zPool raw q).mp hq with
  | intro p hp =>
    cases hraw p hp.1 with
    | inl heq => exact False.elim (hp.2.1 heq)
    | inr hreal =>
      rw [hp.2.2]; unfold canonVarEq
      by_cases hlt : varRank zPool p.2 < varRank zPool p.1
      . simp only [hlt, ite_true]; exact hreal
      . simp only [hlt, ite_false]; exact And.intro hreal.2.1 (And.intro hreal.1 hreal.2.2.symm)

/-- No clause in `S_3` with a realized antecedent can have head `.bot` once all `L_w`-clauses of
`S_3` hold under `(rhoW, rhoZ)`. -/
theorem no_realized_bot {sig : Sig} {Z : Type} {S_3 : List (HornClause sig Z)}
    {w : List Nat} {M : Struct sig} {rhoW : Nat -> M.Carrier} {rhoZ : Z -> M.Carrier}
    (hLw : forall c, Membership.mem S_3 c -> ClauseInLangW w c ->
      evalHornClause M (Sum.elim rhoW rhoZ) c)
    {c : HornClause sig Z} (hc : Membership.mem S_3 c)
    (hreal : RealizedAnt w rhoW rhoZ c.ant) (hbot : c.head = .bot) : False := by
  have hcw : ClauseInLangW w c :=
    And.intro (fun p hp => And.intro (hreal p hp).1 (hreal p hp).2.1) (by rw [hbot]; trivial)
  have hev := hLw c hc hcw (fun p hp => (hreal p hp).2.2)
  rw [hbot] at hev; exact hev

/-- Helper: rewrite all occurrences of `.inl j` to `.inl i` (`i < j`) in arguments `< m` of a
realized `.appEq` clause inside a saturated `S_3`. -/
theorem rewriteAppArgs_aux {sig : Sig} {Z : Type} [DecidableEq Z]
    {lits : List (FlatLit sig (Sum Nat Z))} {S_3 : List (HornClause sig Z)}
    (hsat : IsSaturatedS3 lits S_3)
    {w : List Nat} {M : Struct sig} {rhoW : Nat -> M.Carrier} {rhoZ : Z -> M.Carrier}
    (hnoBot : forall c, Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant -> Not (c.head = .bot))
    {r : HornClause sig Z} {j i : Nat}
    (hr : Membership.mem S_3 r) (hrReal : RealizedAnt w rhoW rhoZ r.ant)
    (hrHead : r.head = .varEq (.inl j) (.inl i)) (hij : i < j)
    (f : sig.Sym) (rhs : Sum Nat Z) :
    forall (m : Nat), m <= sig.arity f ->
      forall (args : Fin (sig.arity f) -> Sum Nat Z) (c : HornClause sig Z),
      Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant ->
      c.head = .appEq (FlatApp.mk f args) rhs ->
      Exists fun c' => Membership.mem S_3 c' /\ RealizedAnt w rhoW rhoZ c'.ant /\
        c'.head = .appEq (FlatApp.mk f (fun idx =>
          if idx.val < m then substEVar j i (args idx) else args idx)) rhs
  | 0, _, args, c, hc, hcReal, hcHead =>
    Exists.intro c (And.intro hc (And.intro hcReal (by
      have hfn : (fun idx : Fin (sig.arity f) =>
          if idx.val < 0 then substEVar j i (args idx) else args idx) = args := by
        funext idx; simp
      rw [hfn]; exact hcHead)))
  | m + 1, hm, args, c, hc, hcReal, hcHead => by
    cases rewriteAppArgs_aux hsat hnoBot hr hrReal hrHead hij f rhs m (Nat.le_of_lt hm)
        args c hc hcReal hcHead with
    | intro c1 hc1 =>
      let a1 : Fin (sig.arity f) -> Sum Nat Z := fun idx =>
        if idx.val < m then substEVar j i (args idx) else args idx
      let k : Fin (sig.arity f) := Fin.mk m hm
      have ha1k : a1 k = args k := by simp [a1, k]
      by_cases hkj : args k = .inl j
      . have hstep : Step2Rewrite (condZPool lits) r c1
            { ant := normAnt (condZPool lits) (r.ant ++ c1.ant),
              head := .appEq (FlatApp.mk f (finUpdate a1 k (.inl i))) rhs } :=
          Step2Rewrite.headAppArg hrHead hij hc1.2.2 k (ha1k.trans hkj)
        cases isSaturatedS3_closed_step2 hsat hr hc1.1 hstep with
        | intro c' hc' =>
          have hc'Real : RealizedAnt w rhoW rhoZ c'.ant := fun p hp =>
            realizedAnt_normAnt (condZPool lits) w rhoW rhoZ (r.ant ++ c1.ant)
              (fun q hq => match List.mem_append.mp hq with
                | Or.inl h1 => Or.inr (hrReal q h1)
                | Or.inr h2 => Or.inr (hc1.2.1 q h2)) p (hc'.2.1 p hp)
          have hc'Head : c'.head = .appEq (FlatApp.mk f (finUpdate a1 k (.inl i))) rhs :=
            match hc'.2.2 with
            | Or.inl hh => hh
            | Or.inr hbot => False.elim (hnoBot c' hc'.1 hc'Real hbot)
          have hfn : finUpdate a1 k (.inl i) = fun idx : Fin (sig.arity f) =>
              if idx.val < m + 1 then substEVar j i (args idx) else args idx := by
            funext idx
            by_cases hidx : idx = k
            . rw [hidx, finUpdate_same, hkj]
              simp only [k, Nat.lt_succ_self, ite_true, substEVar]
            . rw [finUpdate_ne _ _ hidx]
              have hne : Not (idx.val = m) := fun heq => hidx (Fin.ext heq)
              by_cases hlt : idx.val < m
              . have hlt' : idx.val < m + 1 := Nat.lt_succ_of_lt hlt
                simp only [a1, hlt, hlt', ite_true]
              . have hlt' : Not (idx.val < m + 1) := by omega
                simp only [a1, hlt, hlt', ite_false]
          rw [hfn] at hc'Head
          exact Exists.intro c' (And.intro hc'.1 (And.intro hc'Real hc'Head))
      . have hsub_k : substEVar j i (args k) = args k := by
          cases hv : args k with
          | inr _ => rfl
          | inl n =>
            unfold substEVar
            have hne : Not (n = j) := fun heq => hkj (by rw [hv, heq])
            simp [hne]
        have hfn : a1 = fun idx : Fin (sig.arity f) =>
            if idx.val < m + 1 then substEVar j i (args idx) else args idx := by
          funext idx
          by_cases hidx : idx.val = m
          . have hik : idx = k := Fin.ext hidx
            rw [hik, ha1k]; simp only [k, Nat.lt_succ_self, ite_true]; exact hsub_k.symm
          . by_cases hlt : idx.val < m
            . have hlt' : idx.val < m + 1 := Nat.lt_succ_of_lt hlt
              simp only [a1, hlt, hlt', ite_true]
            . have hlt' : Not (idx.val < m + 1) := by omega
              simp only [a1, hlt, hlt', ite_false]
        have hh := hc1.2.2
        have hEq : (fun idx : Fin (sig.arity f) =>
            if idx.val < m then substEVar j i (args idx) else args idx) = a1 := rfl
        rw [hEq, hfn] at hh
        exact Exists.intro c1 (And.intro hc1.1 (And.intro hc1.2.1 hh))

/-- Rewrite every occurrence of `.inl j` to `.inl i` (`i < j`) across both arguments and right-hand
side of a realized `.appEq` clause in a saturated `S_3`. -/
theorem rewriteAppAllE {sig : Sig} {Z : Type} [DecidableEq Z]
    {lits : List (FlatLit sig (Sum Nat Z))} {S_3 : List (HornClause sig Z)}
    (hsat : IsSaturatedS3 lits S_3)
    {w : List Nat} {M : Struct sig} {rhoW : Nat -> M.Carrier} {rhoZ : Z -> M.Carrier}
    (hnoBot : forall c, Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant -> Not (c.head = .bot))
    {r c : HornClause sig Z} {j i : Nat} {t : FlatApp sig (Sum Nat Z)} {rhs : Sum Nat Z}
    (hr : Membership.mem S_3 r) (hrReal : RealizedAnt w rhoW rhoZ r.ant)
    (hrHead : r.head = .varEq (.inl j) (.inl i)) (hij : i < j)
    (hc : Membership.mem S_3 c) (hcReal : RealizedAnt w rhoW rhoZ c.ant)
    (hcHead : c.head = .appEq t rhs) :
    Exists fun c' => Membership.mem S_3 c' /\ RealizedAnt w rhoW rhoZ c'.ant /\
      c'.head = .appEq (t.mapVar (substEVar j i)) (substEVar j i rhs) := by
  cases t with
  | mk f args =>
    cases rewriteAppArgs_aux hsat hnoBot hr hrReal hrHead hij f rhs (sig.arity f) (Nat.le_refl _)
        args c hc hcReal hcHead with
    | intro c1 hc1 =>
      have hfn : (fun idx : Fin (sig.arity f) =>
          if idx.val < sig.arity f then substEVar j i (args idx) else args idx) =
          fun idx => substEVar j i (args idx) := by
        funext idx; simp [idx.isLt]
      have hh1 : c1.head = .appEq (FlatApp.mk f (fun idx => substEVar j i (args idx))) rhs := by
        rw [<- hfn]; exact hc1.2.2
      by_cases hrhs : rhs = .inl j
      . subst hrhs
        have hstep : Step2Rewrite (condZPool lits) r c1
            { ant := normAnt (condZPool lits) (r.ant ++ c1.ant),
              head := .appEq (FlatApp.mk f (fun idx => substEVar j i (args idx))) (.inl i) } :=
          Step2Rewrite.headAppRhs hrHead hij hh1
        cases isSaturatedS3_closed_step2 hsat hr hc1.1 hstep with
        | intro c' hc' =>
          have hc'Real : RealizedAnt w rhoW rhoZ c'.ant := fun p hp =>
            realizedAnt_normAnt (condZPool lits) w rhoW rhoZ (r.ant ++ c1.ant)
              (fun q hq => match List.mem_append.mp hq with
                | Or.inl h1 => Or.inr (hrReal q h1)
                | Or.inr h2 => Or.inr (hc1.2.1 q h2)) p (hc'.2.1 p hp)
          have hc'Head : c'.head =
              .appEq (FlatApp.mk f (fun idx => substEVar j i (args idx))) (.inl i) :=
            match hc'.2.2 with
            | Or.inl hh => hh
            | Or.inr hbot => False.elim (hnoBot c' hc'.1 hc'Real hbot)
          exact Exists.intro c' (And.intro hc'.1 (And.intro hc'Real
            (by simpa [FlatApp.mapVar, substEVar] using hc'Head)))
      . have hsub_r : substEVar j i rhs = rhs := by
          cases rhs with
          | inr _ => rfl
          | inl n =>
            unfold substEVar
            have hne : Not (n = j) := fun heq => hrhs (congrArg Sum.inl heq)
            simp [hne]
        rw [hsub_r]
        exact Exists.intro c1 (And.intro hc1.1 (And.intro hc1.2.1 (by simpa [FlatApp.mapVar] using hh1)))

/-- Lookup the one-step elimination target `i < k` for a residual variable `k` in `elim`. -/
def lookupElim : List (Prod Nat Nat) -> Nat -> Option Nat
  | [], _ => none
  | (j, i) :: rest, k => if k = j then some i else lookupElim rest k

/-- If `lookupElim elim k = some m`, then `(k, m)` belongs to `elim`. -/
theorem mem_of_lookupElim_eq_some :
    (elim : List (Prod Nat Nat)) -> {k m : Nat} ->
    lookupElim elim k = some m -> Membership.mem elim (k, m)
  | [], _, _, h => by cases h
  | (j, i) :: rest, k, m, h => by
    unfold lookupElim at h
    by_cases hkj : k = j
    . simp only [hkj, ite_true] at h
      rw [hkj, Option.some.inj h]; exact List.mem_cons_self ..
    . simp only [hkj, ite_false] at h
      exact List.mem_cons_of_mem _ (mem_of_lookupElim_eq_some rest h)

/-- Sum of a `Nat`-valued weight function over a list. -/
def listWeight {alpha : Type} (wt : alpha -> Nat) : List alpha -> Nat
  | [] => 0
  | x :: xs => wt x + listWeight wt xs

/-- `listWeight` distributes over list append. -/
theorem listWeight_append {alpha : Type} (wt : alpha -> Nat) (l1 l2 : List alpha) :
    listWeight wt (l1 ++ l2) = listWeight wt l1 + listWeight wt l2 := by
  induction l1 with
  | nil => simp [listWeight]
  | cons a _ ih => simp [listWeight, ih]; omega

/-- If `l1` is `Nodup` and every element of `l1` either has weight `0` or lies in `l2`, then
`listWeight wt l1 <= listWeight wt l2`. -/
theorem listWeight_le_of_nodup {alpha : Type} (wt : alpha -> Nat) :
    (l1 l2 : List alpha) -> l1.Nodup ->
    (forall x, Membership.mem l1 x -> wt x = 0 \/ Membership.mem l2 x) ->
    listWeight wt l1 <= listWeight wt l2
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l2, hnd, hsub => by
    have hnc := List.nodup_cons.mp hnd
    cases hsub a (List.mem_cons_self ..) with
    | inl hw0 =>
      simp only [listWeight, hw0, Nat.zero_add]
      exact listWeight_le_of_nodup wt rest l2 hnc.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    | inr hmem =>
      cases exists_split_of_mem hmem with
      | intro pre hp =>
        cases hp with
        | intro post hl2 =>
          have hsub' : forall x, Membership.mem rest x -> wt x = 0 \/ Membership.mem (pre ++ post) x := by
            intro x hx
            cases hsub x (List.mem_cons_of_mem _ hx) with
            | inl h0 => exact Or.inl h0
            | inr hm2 =>
              rw [hl2] at hm2
              cases List.mem_append.mp hm2 with
              | inl h1 => exact Or.inr (List.mem_append_left _ h1)
              | inr h2 =>
                cases List.mem_cons.mp h2 with
                | inl hxa => rw [hxa] at hx; exact False.elim (hnc.1 hx)
                | inr h3 => exact Or.inr (List.mem_append_right _ h3)
          have ih := listWeight_le_of_nodup wt rest (pre ++ post) hnc.2 hsub'
          rw [listWeight_append] at ih
          rw [hl2, listWeight_append]
          simp only [listWeight]
          omega

/-- Removing a member `q` from a `Nodup` antecedent list decreases `listWeight` by `wt q`. -/
theorem listWeight_removePair {Z : Type} [DecidableEq Z]
    (wt : Prod (Sum Nat Z) (Sum Nat Z) -> Nat) (q : Prod (Sum Nat Z) (Sum Nat Z)) :
    (l : List (Prod (Sum Nat Z) (Sum Nat Z))) -> l.Nodup -> Membership.mem l q ->
    listWeight wt (removePair q l) + wt q = listWeight wt l
  | [], _, h => by cases h
  | a :: rest, hnd, hmem => by
    have hnc := List.nodup_cons.mp hnd
    unfold removePair; simp only [List.filter_cons]
    by_cases haq : a = q
    . subst haq
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      have hfilt : rest.filter (fun x => !(decide (x = a))) = rest :=
        List.filter_eq_self.mpr (fun x hx => by
          have hne : Not (x = a) := fun heq => hnc.1 (by rw [<- heq]; exact hx)
          simp [hne])
      rw [hfilt]; simp only [listWeight]; omega
    . simp only [haq, decide_false, Bool.not_false, ite_true]
      have hqr : Membership.mem rest q := match List.mem_cons.mp hmem with
        | Or.inl h1 => False.elim (haq h1.symm)
        | Or.inr hr => hr
      have ih := listWeight_removePair wt q rest hnc.2 hqr
      unfold removePair at ih; simp only [listWeight]; omega

/-- Variable weight for `no_evalNorm_false_bot`: `0` on `L_w`, `k + 1` on residual `e_k` outside `w`. -/
def varUWeight {Z : Type} (w : List Nat) : Sum Nat Z -> Nat
  | .inr _ => 0
  | .inl k => if w.any (fun m => decide (m = k)) then 0 else k + 1

/-- Pair weight summing `varUWeight` over both endpoints. -/
def pairUWeight {Z : Type} (w : List Nat) (p : Prod (Sum Nat Z) (Sum Nat Z)) : Nat :=
  varUWeight w p.1 + varUWeight w p.2

/-- Total residual weight of an antecedent equality list. -/
def antUWeight {Z : Type} (w : List Nat) (ant : List (Prod (Sum Nat Z) (Sum Nat Z))) : Nat :=
  listWeight (pairUWeight w) ant

/-- `pairUWeight` is invariant under canonical orientation `canonVarEq`. -/
theorem pairUWeight_canonVarEq {Z : Type} [DecidableEq Z] (zPool : List Z) (w : List Nat)
    (a b : Sum Nat Z) :
    pairUWeight w (canonVarEq zPool a b) = varUWeight w a + varUWeight w b := by
  unfold canonVarEq pairUWeight
  by_cases h : varRank zPool b < varRank zPool a
  . simp only [h, ite_true]
  . simp only [h, ite_false]; omega

/-- Normalize a variable through `norm0` followed by representative map `rep` on residual indices. -/
def normRep {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC)
    (rep : Nat -> Nat) (v : Sum Nat Z) : Sum MC Nat :=
  match norm0 w rhoW rhoZ v with
  | .inl m => .inl m
  | .inr k => .inr (rep k)

/-- **Contradiction-Freedom Under Representative Evaluation (`no_evalNorm_false_bot`):**
No `.bot`-headed clause in a saturated `S_3` can have all of its antecedent equalities satisfied
by `normRep w rhoW rhoZ rep`, whenever `(activeU, elim, rep)` satisfies the algebraic and
realization invariants of ground completion. -/
theorem no_evalNorm_false_bot {sig : Sig} {Z : Type} [DecidableEq Z]
    {lits : List (FlatLit sig (Sum Nat Z))} {S_3 : List (HornClause sig Z)}
    (hsat : IsSaturatedS3 lits S_3)
    {w activeU : List Nat} {M : Struct sig} {rhoW : Nat -> M.Carrier} {rhoZ : Z -> M.Carrier}
    {elim : List (Prod Nat Nat)} {rep : Nat -> Nat}
    (hnoBot : forall c, Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant -> Not (c.head = .bot))
    (helim : forall p, Membership.mem elim p ->
      p.2 < p.1 /\ Not (Membership.mem w p.1) /\ Not (Membership.mem w p.2) /\
      Exists fun r => Membership.mem S_3 r /\ RealizedAnt w rhoW rhoZ r.ant /\
        r.head = .varEq (.inl p.1) (.inl p.2))
    (hactRep : forall k, Membership.mem activeU k -> rep k = k)
    (hinactRep : forall k, Membership.mem (condEPool lits) k -> Not (Membership.mem w k) ->
      Not (Membership.mem activeU k) ->
      Exists fun m => m < k /\ lookupElim elim k = some m /\ rep k = rep m) :
    forall c, Membership.mem S_3 c -> c.head = .bot ->
      (forall p, Membership.mem c.ant p ->
        normRep w rhoW rhoZ rep p.1 = normRep w rhoW rhoZ rep p.2) -> False := by
  let zPool := condZPool lits
  have haux : forall n c, antUWeight w c.ant = n -> Membership.mem S_3 c -> c.head = .bot ->
      (forall p, Membership.mem c.ant p ->
        normRep w rhoW rhoZ rep p.1 = normRep w rhoW rhoZ rep p.2) -> False := by
    intro n
    refine Nat.strongRecOn (motive := fun m => forall c, antUWeight w c.ant = m ->
      Membership.mem S_3 c -> c.head = .bot ->
      (forall p, Membership.mem c.ant p ->
        normRep w rhoW rhoZ rep p.1 = normRep w rhoW rhoZ rep p.2) -> False) n
      (fun m ih c hm hc hbot hsatAnt => ?_)
    have hcn := hsat.norm c hc
    have hcp := hsat.inPool c hc
    by_cases hallW : forall p, Membership.mem c.ant p -> InLangW w p.1 /\ InLangW w p.2
    . have hreal : RealizedAnt w rhoW rhoZ c.ant := fun p hp => by
        have h12 := hallW p hp
        have heq := hsatAnt p hp
        unfold normRep at heq
        rw [norm0_of_inLangW w rhoW rhoZ h12.1, norm0_of_inLangW w rhoW rhoZ h12.2] at heq
        exact And.intro h12.1 (And.intro h12.2 (Sum.inl.inj heq))
      exact hnoBot c hc hreal hbot
    . have hexPair : Exists fun q => Membership.mem c.ant q /\ Not (InLangW w q.1 /\ InLangW w q.2) :=
        Classical.byContradiction (fun hno => hallW (fun p hp =>
          Classical.byContradiction (fun hn => hno (Exists.intro p (And.intro hp hn)))))
      cases hexPair with
      | intro q hq =>
        have hqEq := hsatAnt q hq.1
        have hqNe : Not (q.1 = q.2) := (hcn.2.1 q hq.1).2.2.1
        have hqPool := hcp.1 q hq.1
        have hbothU : Exists fun k1 => Exists fun k2 =>
            q.1 = .inl k1 /\ q.2 = .inl k2 /\ Not (Membership.mem w k1) /\ Not (Membership.mem w k2) /\
            Not (k1 = k2) /\ rep k1 = rep k2 := by
          have hnotW : forall x y, normRep w rhoW rhoZ rep x = normRep w rhoW rhoZ rep y ->
              Not (InLangW w x) ->
              Exists fun k1 => Exists fun k2 =>
                x = .inl k1 /\ y = .inl k2 /\ Not (Membership.mem w k1) /\ Not (Membership.mem w k2) /\
                rep k1 = rep k2 := by
            intro x y hxy hnx
            cases x with
            | inr _ => exact False.elim (hnx trivial)
            | inl k1 =>
              unfold normRep at hxy
              rw [norm0_of_not_mem w rhoW rhoZ hnx] at hxy
              cases y with
              | inr _ => simp only [norm0] at hxy; cases hxy
              | inl k2 =>
                by_cases h2w : Membership.mem w k2
                . rw [norm0_of_inLangW w rhoW rhoZ (v := .inl k2) h2w] at hxy; cases hxy
                . rw [norm0_of_not_mem w rhoW rhoZ h2w] at hxy
                  exact Exists.intro k1 (Exists.intro k2
                    (And.intro rfl (And.intro rfl (And.intro hnx (And.intro h2w (Sum.inr.inj hxy))))))
          by_cases h1w : InLangW w q.1
          . have h2nw : Not (InLangW w q.2) := fun h2w => hq.2 (And.intro h1w h2w)
            cases hnotW q.2 q.1 hqEq.symm h2nw with
            | intro k2 hk2 => cases hk2 with | intro k1 hk1 =>
              exact Exists.intro k1 (Exists.intro k2 (And.intro hk1.2.1 (And.intro hk1.1
                (And.intro hk1.2.2.2.1 (And.intro hk1.2.2.1
                  (And.intro (fun heq => hqNe (by rw [hk1.2.1, hk1.1, heq])) hk1.2.2.2.2.symm))))))
          . cases hnotW q.1 q.2 hqEq h1w with
            | intro k1 hk1 => cases hk1 with | intro k2 hk2 =>
              exact Exists.intro k1 (Exists.intro k2 (And.intro hk2.1 (And.intro hk2.2.1
                (And.intro hk2.2.2.1 (And.intro hk2.2.2.2.1
                  (And.intro (fun heq => hqNe (by rw [hk2.1, hk2.2.1, heq])) hk2.2.2.2.2))))))
        cases hbothU with
        | intro k1 hk1 => cases hk1 with | intro k2 hk2 =>
          have hk1E : Membership.mem (condEPool lits) k1 := by
            have h1 := hqPool.1; rw [hk2.1] at h1; exact h1
          have hk2E : Membership.mem (condEPool lits) k2 := by
            have h2 := hqPool.2; rw [hk2.2.1] at h2; exact h2
          -- At least one of `k1, k2` must be inactive (since active variables satisfy `rep k = k`).
          have hpick : Exists fun j => Exists fun u => Exists fun i =>
              i < j /\ Not (Membership.mem w j) /\ Not (Membership.mem w i) /\
              rep j = rep i /\
              ((q = (.inl j, u) /\ u = .inl k2) \/ (q = (u, .inl j) /\ u = .inl k1)) /\
              Exists fun r => Membership.mem S_3 r /\ RealizedAnt w rhoW rhoZ r.ant /\
                r.head = .varEq (.inl j) (.inl i) := by
            by_cases ha1 : Membership.mem activeU k1
            . have ha2 : Not (Membership.mem activeU k2) := fun h2 =>
                hk2.2.2.2.2.1 ((hactRep k1 ha1).symm.trans (hk2.2.2.2.2.2.trans (hactRep k2 h2)))
              cases hinactRep k2 hk2E hk2.2.2.2.1 ha2 with
              | intro i hi =>
                have hel := helim (k2, i) (mem_of_lookupElim_eq_some elim hi.2.1)
                exact Exists.intro k2 (Exists.intro (.inl k1) (Exists.intro i
                  (And.intro hi.1 (And.intro hk2.2.2.2.1 (And.intro hel.2.2.1 (And.intro hi.2.2
                    (And.intro (Or.inr (And.intro (Prod.ext hk2.1 hk2.2.1) rfl)) hel.2.2.2)))))))
            . cases hinactRep k1 hk1E hk2.2.2.1 ha1 with
              | intro i hi =>
                have hel := helim (k1, i) (mem_of_lookupElim_eq_some elim hi.2.1)
                exact Exists.intro k1 (Exists.intro (.inl k2) (Exists.intro i
                  (And.intro hi.1 (And.intro hk2.2.2.1 (And.intro hel.2.2.1 (And.intro hi.2.2
                    (And.intro (Or.inl (And.intro (Prod.ext hk2.1 hk2.2.1) rfl)) hel.2.2.2)))))))
          cases hpick with
          | intro j hj => cases hj with | intro u hu => cases hu with | intro i hi =>
            cases hi.2.2.2.2.2 with
            | intro r hr =>
              have hquv : (q = (.inl j, u) /\ u = u) \/ (q = (u, .inl j) /\ u = u) :=
                match hi.2.2.2.2.1 with
                | Or.inl h1 => Or.inl (And.intro h1.1 rfl)
                | Or.inr h2 => Or.inr (And.intro h2.1 rfl)
              have hstep : Step2Rewrite zPool r c
                  { ant := normAnt zPool (r.ant ++ (.inl i, u) :: removePair q c.ant), head := c.head } :=
                Step2Rewrite.antPos hr.2.2 hi.1 hq.1 hquv
              cases isSaturatedS3_closed_step2 hsat hr.1 hc hstep with
              | intro c' hc' =>
                have hc'Bot : c'.head = .bot :=
                  match hc'.2.2 with | Or.inl hh => hh.trans hbot | Or.inr hb => hb
                have hsatAnt' : forall p, Membership.mem c'.ant p ->
                    normRep w rhoW rhoZ rep p.1 = normRep w rhoW rhoZ rep p.2 := by
                  intro p hp
                  cases (mem_normAnt_iff zPool _ p).mp (hc'.2.1 p hp) with
                  | intro p0 hp0 =>
                    have hp0Eq : normRep w rhoW rhoZ rep p0.1 = normRep w rhoW rhoZ rep p0.2 := by
                      cases List.mem_append.mp hp0.1 with
                      | inl hpr =>
                        have hreal := hr.2.1 p0 hpr
                        unfold normRep
                        rw [norm0_of_inLangW w rhoW rhoZ hreal.1, norm0_of_inLangW w rhoW rhoZ hreal.2.1,
                            hreal.2.2]
                      | inr hp2 =>
                        cases List.mem_cons.mp hp2 with
                        | inl heq =>
                          rw [heq]; unfold normRep
                          rw [norm0_of_not_mem w rhoW rhoZ hi.2.2.1]
                          cases hi.2.2.2.2.1 with
                          | inl h1 =>
                            have hjk1 : j = k1 := Sum.inl.inj ((congrArg Prod.fst h1.1).symm.trans hk2.1)
                            rw [h1.2, norm0_of_not_mem w rhoW rhoZ hk2.2.2.2.1]
                            exact congrArg Sum.inr (hi.2.2.2.1.symm.trans (by rw [hjk1]; exact hk2.2.2.2.2.2))
                          | inr h2 =>
                            have hjk2 : j = k2 := Sum.inl.inj ((congrArg Prod.snd h2.1).symm.trans hk2.2.1)
                            rw [h2.2, norm0_of_not_mem w rhoW rhoZ hk2.2.2.1]
                            exact congrArg Sum.inr (hi.2.2.2.1.symm.trans (by rw [hjk2]; exact hk2.2.2.2.2.2.symm))
                        | inr hrm =>
                          exact hsatAnt p0 ((mem_removePair_iff q c.ant p0).mp hrm).1
                    rw [hp0.2.2]
                    unfold canonVarEq
                    by_cases hlt : varRank zPool p0.2 < varRank zPool p0.1
                    . simp only [hlt, ite_true]; exact hp0Eq
                    . simp only [hlt, ite_false]; exact hp0Eq.symm
                -- Show `antUWeight w c'.ant < antUWeight w c.ant = m`.
                have hltW : antUWeight w c'.ant < m := by
                  have hnd' : c'.ant.Nodup := strictSorted_nodup zPool c'.ant (hsat.norm c' hc'.1).1
                  have hnd : c.ant.Nodup := strictSorted_nodup zPool c.ant hcn.1
                  let candL := canonVarEq zPool (.inl i) u :: removePair q c.ant
                  have hsubW : forall p, Membership.mem c'.ant p ->
                      pairUWeight w p = 0 \/ Membership.mem candL p := by
                    intro p hp
                    cases (mem_normAnt_iff zPool _ p).mp (hc'.2.1 p hp) with
                    | intro p0 hp0 =>
                      cases List.mem_append.mp hp0.1 with
                      | inl hpr =>
                        left
                        have hreal := hr.2.1 p0 hpr
                        rw [hp0.2.2, pairUWeight_canonVarEq]
                        have hw0 : forall v : Sum Nat Z, InLangW w v -> varUWeight w v = 0 := fun v hv => by
                          cases v with
                          | inr _ => rfl
                          | inl kv =>
                            have hb : w.any (fun x => decide (x = kv)) = true :=
                              List.any_eq_true.mpr (Exists.intro kv (And.intro hv (decide_eq_true rfl)))
                            unfold varUWeight; simp [hb]
                        rw [hw0 p0.1 hreal.1, hw0 p0.2 hreal.2.1]
                      | inr hp2 =>
                        right
                        cases List.mem_cons.mp hp2 with
                        | inl heq => rw [hp0.2.2, heq]; exact List.mem_cons_self ..
                        | inr hrm =>
                          have hrmP := (mem_removePair_iff q c.ant p0).mp hrm
                          rw [hp0.2.2, canonVarEq_of_validCanonPair zPool (hcn.2.1 p0 hrmP.1)]
                          exact List.mem_cons_of_mem _ hrm
                  have hle := listWeight_le_of_nodup (pairUWeight w) c'.ant candL hnd' hsubW
                  have hrem := listWeight_removePair (pairUWeight w) q c.ant hnd hq.1
                  have hwi : varUWeight w (.inl i : Sum Nat Z) = i + 1 := by
                    have hb : w.any (fun x => decide (x = i)) = false := by
                      cases h : w.any (fun x => decide (x = i)) with
                      | false => rfl
                      | true => cases List.any_eq_true.mp h with
                        | intro x hx => rw [of_decide_eq_true hx.2] at hx; exact False.elim (hi.2.2.1 hx.1)
                    unfold varUWeight; simp [hb]
                  have hwj : varUWeight w (.inl j : Sum Nat Z) = j + 1 := by
                    have hb : w.any (fun x => decide (x = j)) = false := by
                      cases h : w.any (fun x => decide (x = j)) with
                      | false => rfl
                      | true => cases List.any_eq_true.mp h with
                        | intro x hx => rw [of_decide_eq_true hx.2] at hx; exact False.elim (hi.2.1 hx.1)
                    unfold varUWeight; simp [hb]
                  have hqW : pairUWeight w q = varUWeight w (.inl j : Sum Nat Z) + varUWeight w u := by
                    cases hquv with
                    | inl h1 => rw [h1.1]; rfl
                    | inr h2 => rw [h2.1]; unfold pairUWeight; exact Nat.add_comm _ _
                  have hnewW : pairUWeight w (canonVarEq zPool (.inl i) u) < pairUWeight w q := by
                    rw [pairUWeight_canonVarEq, hqW, hwi, hwj]; have hij := hi.1; omega
                  unfold antUWeight at *; simp only [candL, listWeight] at hle; omega
                exact ih (antUWeight w c'.ant) hltW c' rfl hc'.1 hc'Bot hsatAnt'
  exact fun c hc hbot hsatAnt => haux (antUWeight w c.ant) c rfl hc hbot hsatAnt

/-- Single-index substitution on `Sum MC Nat` mapping `.inr j` to `.inr i`. -/
def substNR {MC : Type} (j i : Nat) : Sum MC Nat -> Sum MC Nat
  | .inl m => .inl m
  | .inr k => if k = j then .inr i else .inr k

/-- `substNR j i` commutes with `norm0` whenever neither `j` nor `i` belongs to `w`. -/
theorem substNR_norm0 {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC)
    {j i : Nat} (hj : Not (Membership.mem w j)) (hi : Not (Membership.mem w i)) (v : Sum Nat Z) :
    substNR j i (norm0 w rhoW rhoZ v) = norm0 w rhoW rhoZ (substEVar j i v) := by
  cases v with
  | inr _ => rfl
  | inl k =>
    by_cases hkw : Membership.mem w k
    . have hkj : Not (k = j) := fun heq => hj (by rw [<- heq]; exact hkw)
      rw [norm0_of_inLangW w rhoW rhoZ (v := .inl k) hkw]
      simp only [substNR, substEVar, hkj, ite_false]
      exact (norm0_of_inLangW w rhoW rhoZ (v := .inl k) hkw).symm
    . rw [norm0_of_not_mem w rhoW rhoZ hkw]
      unfold substNR substEVar
      by_cases hkj : k = j
      . simp only [hkj, ite_true]; exact (norm0_of_not_mem w rhoW rhoZ hi).symm
      . simp only [hkj, ite_false]; exact (norm0_of_not_mem w rhoW rhoZ hkw).symm

/-- `substNR j i` updates `normRep rep` to `normRep (fun k => if rep k = j then i else rep k)`. -/
theorem substNR_normRep {Z MC : Type} (w : List Nat) (rhoW : Nat -> MC) (rhoZ : Z -> MC)
    (rep : Nat -> Nat) (j i : Nat) (v : Sum Nat Z) :
    substNR j i (normRep w rhoW rhoZ rep v) =
      normRep w rhoW rhoZ (fun k => if rep k = j then i else rep k) v := by
  unfold normRep
  cases norm0 w rhoW rhoZ v with
  | inl _ => rfl
  | inr k => unfold substNR; by_cases h : rep k = j <;> simp [h]

/-- Equivalence relation on `Sum MC Nat` generated by pending residual equations `uEqs`. -/
inductive UEqRel {MC : Type} (uEqs : List (Prod Nat Nat)) : Sum MC Nat -> Sum MC Nat -> Prop where
  -- Reflexivity.
  | refl (x : Sum MC Nat) : UEqRel uEqs x x
  -- Direct edge from `(a, b)` in `uEqs`.
  | edge {a b : Nat} : Membership.mem uEqs (a, b) -> UEqRel uEqs (.inr a) (.inr b)
  -- Symmetry.
  | symm {x y : Sum MC Nat} : UEqRel uEqs x y -> UEqRel uEqs y x
  -- Transitivity.
  | trans {x y z : Sum MC Nat} : UEqRel uEqs x y -> UEqRel uEqs y z -> UEqRel uEqs x z

/-- With no pending `uEqs`, `UEqRel []` reduces to syntactic equality. -/
theorem eq_of_uEqRel_nil {MC : Type} {x y : Sum MC Nat} (h : UEqRel ([] : List (Prod Nat Nat)) x y) :
    x = y := by
  induction h with
  | refl _ => rfl
  | edge hm => cases hm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Monotonicity of `UEqRel` under subset inclusion of `uEqs`. -/
theorem uEqRel_mono {MC : Type} {u1 u2 : List (Prod Nat Nat)}
    (hsub : forall p, Membership.mem u1 p -> Membership.mem u2 p)
    {x y : Sum MC Nat} (h : UEqRel u1 x y) : UEqRel u2 x y := by
  induction h with
  | refl _ => exact UEqRel.refl _
  | edge hm => exact UEqRel.edge (hsub _ hm)
  | symm _ ih => exact UEqRel.symm ih
  | trans _ _ ih1 ih2 => exact UEqRel.trans ih1 ih2

/-- Rewriting `(j, i)` across `uEqs` maps `UEqRel ((j, i) :: rest)` into `UEqRel uEqs'`. -/
theorem uEqRel_subst_c1 {MC : Type} (j i : Nat) (rest : List (Prod Nat Nat)) :
    let uEqs' := rest.filterMap (fun p =>
      let a' := if p.1 = j then i else p.1
      let b' := if p.2 = j then i else p.2
      if a' = b' then none else some (max a' b', min a' b'))
    forall x y : Sum MC Nat, UEqRel ((j, i) :: rest) x y ->
      UEqRel uEqs' (substNR j i x) (substNR j i y) := by
  intro uEqs' x y h
  induction h with
  | refl _ => exact UEqRel.refl _
  | symm _ ih => exact UEqRel.symm ih
  | trans _ _ ih1 ih2 => exact UEqRel.trans ih1 ih2
  | @edge a b hab =>
    cases List.mem_cons.mp hab with
    | inl hji =>
      cases hji; simp only [substNR, ite_true]
      by_cases hij : i = j
      . subst hij; simp only [ite_true]; exact UEqRel.refl _
      . simp only [hij, ite_false]; exact UEqRel.refl _
    | inr hr =>
      let a' := if a = j then i else a
      let b' := if b = j then i else b
      have ha' : substNR j i (.inr a) = (Sum.inr a' : Sum MC Nat) := by
        unfold substNR a'; by_cases h : a = j <;> simp [h]
      have hb' : substNR j i (.inr b) = (Sum.inr b' : Sum MC Nat) := by
        unfold substNR b'; by_cases h : b = j <;> simp [h]
      rw [ha', hb']
      by_cases hab' : a' = b'
      . rw [hab']; exact UEqRel.refl _
      . have hmem : Membership.mem uEqs' (max a' b', min a' b') :=
          List.mem_filterMap.mpr (Exists.intro (a, b) (And.intro hr (by simp [a', b', hab'])))
        by_cases hlt : b' < a'
        . have hmx : max a' b' = a' := Nat.max_eq_left (Nat.le_of_lt hlt)
          have hmn : min a' b' = b' := Nat.min_eq_right (Nat.le_of_lt hlt)
          rw [hmx, hmn] at hmem; exact UEqRel.edge hmem
        . have hle : a' <= b' := by omega
          have hmx : max a' b' = b' := Nat.max_eq_right hle
          have hmn : min a' b' = a' := Nat.min_eq_left hle
          rw [hmx, hmn] at hmem; exact UEqRel.symm (UEqRel.edge hmem)

/-- State of the finite ground completion of `S_u` on residual variables `U = ePool \ w`. -/
structure CompState (sig : Sig) (MC : Type) where
  -- Remaining active residual existential indices in `U`.
  activeU : List Nat
  -- Oriented elimination rules `(j, i)` (`i < j`) already committed.
  elim : List (Prod Nat Nat)
  -- Current canonical representative map on `Nat`.
  rep : Nat -> Nat
  -- Active flat functional rules `f(a_1, ..., a_h) -> rhs` over `Sum MC Nat`.
  apps : List (Prod (FlatApp sig (Sum MC Nat)) (Sum MC Nat))
  -- Pending oriented residual variable equations `(j, i)` (`i < j`).
  uEqs : List (Prod Nat Nat)

/-- Full completion invariant (Paper Lemma 5.4) tying `CompState` back to realized clauses in `S_3`
and covering all input literals `lits`. -/
structure CompInv {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) (S_3 : List (HornClause sig Z))
    (w U : List Nat) (M : Struct sig) (rhoW : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier)
    (st : CompState sig M.Carrier) : Prop where
  -- `activeU` has no duplicate indices.
  activeU_nodup : st.activeU.Nodup
  -- Every index in `activeU` belongs to `U`.
  activeU_sub : forall k, Membership.mem st.activeU k -> Membership.mem U k
  -- Every committed `(j, i)` in `elim` has `i < j`, lies in `U`, and is realized in `S_3`.
  elim_inv : forall p, Membership.mem st.elim p ->
    p.2 < p.1 /\ Membership.mem U p.1 /\ Membership.mem U p.2 /\
    Exists fun r => Membership.mem S_3 r /\ RealizedAnt w rhoW rhoZ r.ant /\
      r.head = .varEq (.inl p.1) (.inl p.2)
  -- Every active index is uneliminated and fixed by `rep`.
  active_rep : forall k, Membership.mem st.activeU k -> lookupElim st.elim k = none /\ st.rep k = k
  -- Every eliminated index in `U \ activeU` steps strictly downward to an index with the same `rep`.
  inactive_rep : forall k, Membership.mem U k -> Not (Membership.mem st.activeU k) ->
    Exists fun m => m < k /\ Membership.mem U m /\ lookupElim st.elim k = some m /\ st.rep k = st.rep m
  -- `rep` maps every index of `U` into `activeU`.
  rep_in_active : forall k, Membership.mem U k -> Membership.mem st.activeU (st.rep k)
  -- Every pending `(j, i)` in `uEqs` is oriented (`i < j`), active, and realized in `S_3`.
  uEqs_inv : forall p, Membership.mem st.uEqs p ->
    p.2 < p.1 /\ Membership.mem st.activeU p.1 /\ Membership.mem st.activeU p.2 /\
    Exists fun r => Membership.mem S_3 r /\ RealizedAnt w rhoW rhoZ r.ant /\
      r.head = .varEq (.inl p.1) (.inl p.2)
  -- Every active functional rule has an active `U`-argument, active `U`-symbols, and a realized
  -- witness clause in `S_3` (Paper Lemma 5.4).
  apps_inv : forall p, Membership.mem st.apps p ->
    (Exists fun idx => Exists fun k => p.1.args idx = .inr k) /\
    (forall idx k, p.1.args idx = .inr k -> Membership.mem st.activeU k) /\
    (forall k, p.2 = .inr k -> Membership.mem st.activeU k) /\
    (Exists fun c => Exists fun t' => Exists fun rhs' =>
      Membership.mem S_3 c /\ RealizedAnt w rhoW rhoZ c.ant /\
      c.head = .appEq t' rhs' /\
      t'.mapVar (norm0 w rhoW rhoZ) = p.1 /\ norm0 w rhoW rhoZ rhs' = p.2)
  -- Every input `.varEq a b` holds modulo `st.rep` and pending `st.uEqs`.
  cov_varEq : forall a b, Membership.mem lits (.varEq a b) ->
    UEqRel st.uEqs (normRep w rhoW rhoZ st.rep a) (normRep w rhoW rhoZ st.rep b)
  -- Every input `.appEq t rhs` is either `L_w`-pure or represented in `st.apps` up to `st.uEqs`.
  cov_appEq : forall t rhs, Membership.mem lits (.appEq t rhs) ->
    (forall idx, InLangW w (t.args idx)) \/
    Exists fun rApp =>
      Membership.mem st.apps (t.mapVar (normRep w rhoW rhoZ st.rep), rApp) /\
      UEqRel st.uEqs (normRep w rhoW rhoZ st.rep rhs) rApp

/-- **Lemma 5.4 (Finite Ground Completion Invariant Preservation & Termination, Paper Lemma 5.4):**
From any initial `CompState` satisfying `CompInv`, repeated application of rules C1 (eliminate a
pending `u_j = u_i` equation) and C2 (deduce a critical pair from two functional rules sharing the
same LHS) preserves `CompInv` and terminates in a canonical state `st_final` with `uEqs = []` and
unique right-hand sides per functional LHS. -/
theorem lemma5_4_completion_inv {sig : Sig} {Z : Type} [DecidableEq Z]
    {lits : List (FlatLit sig (Sum Nat Z))} {S_3 : List (HornClause sig Z)}
    (hsat : IsSaturatedS3 lits S_3)
    {w U : List Nat} {M : Struct sig} {rhoW : Nat -> M.Carrier} {rhoZ : Z -> M.Carrier}
    (hU_def : forall k, Membership.mem U k <-> Membership.mem (condEPool lits) k /\ Not (Membership.mem w k))
    (hLw : forall c, Membership.mem S_3 c -> ClauseInLangW w c ->
      evalHornClause M (Sum.elim rhoW rhoZ) c)
    (hMax : forall (k : Nat) (c : HornClause sig Z) (v : Sum Nat Z),
      Membership.mem U k -> Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant ->
      InLangW w v -> (c.head = .varEq (.inl k) v \/ c.head = .varEq v (.inl k)) -> False)
    (st0 : CompState sig M.Carrier)
    (hinv0 : CompInv lits S_3 w U M rhoW rhoZ st0) :
    Exists fun stF : CompState sig M.Carrier =>
      CompInv lits S_3 w U M rhoW rhoZ stF /\
      stF.uEqs = [] /\
      (forall p1 p2, Membership.mem stF.apps p1 -> Membership.mem stF.apps p2 ->
        p1.1 = p2.1 -> p1.2 = p2.2) := by
  let zPool := condZPool lits
  have hnoBot : forall c, Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant -> Not (c.head = .bot) :=
    fun _ hc hr hb => no_realized_bot hLw hc hr hb
  have hmain : forall (p : Prod Nat Nat) (st : CompState sig M.Carrier),
      (st.activeU.length, st.apps.length) = p ->
      CompInv lits S_3 w U M rhoW rhoZ st ->
      Exists fun stF : CompState sig M.Carrier =>
        CompInv lits S_3 w U M rhoW rhoZ stF /\
        stF.uEqs = [] /\
        (forall x y, Membership.mem stF.apps x -> Membership.mem stF.apps y ->
          x.1 = y.1 -> x.2 = y.2) := by
    intro p
    refine WellFounded.induction prodLex_nat_wf p (C := fun q =>
      forall st : CompState sig M.Carrier, (st.activeU.length, st.apps.length) = q ->
      CompInv lits S_3 w U M rhoW rhoZ st ->
      Exists fun stF : CompState sig M.Carrier =>
        CompInv lits S_3 w U M rhoW rhoZ stF /\
        stF.uEqs = [] /\
        (forall x y, Membership.mem stF.apps x -> Membership.mem stF.apps y ->
          x.1 = y.1 -> x.2 = y.2)) ?_
    intro q ih st hq hinv
    cases hu : st.uEqs with
    | cons ji rest =>
      -- **Rule C1:** Pop `(j, i)` (`i < j`), eliminate `j -> i` across `activeU`, `rep`, `uEqs`, `apps`.
      cases ji with
      | mk j i =>
        have hji := hinv.uEqs_inv (j, i) (by rw [hu]; exact List.mem_cons_self ..)
        have hij : i < j := hji.1
        have hjAct : Membership.mem st.activeU j := hji.2.1
        have hiAct : Membership.mem st.activeU i := hji.2.2.1
        have hjU : Membership.mem U j := hinv.activeU_sub j hjAct
        have hiU : Membership.mem U i := hinv.activeU_sub i hiAct
        have hjNotW : Not (Membership.mem w j) := ((hU_def j).mp hjU).2
        have hiNotW : Not (Membership.mem w i) := ((hU_def i).mp hiU).2
        cases hji.2.2.2 with
        | intro rJI hrJI =>
          let activeU' := st.activeU.filter (fun k => !(decide (k = j)))
          let elim' := (j, i) :: st.elim
          let rep' : Nat -> Nat := fun k => if st.rep k = j then i else st.rep k
          let uEqs' := rest.filterMap (fun ab =>
            let a' := if ab.1 = j then i else ab.1
            let b' := if ab.2 = j then i else ab.2
            if a' = b' then none else some (max a' b', min a' b'))
          let apps' := st.apps.map (fun pr => (pr.1.mapVar (substNR j i), substNR j i pr.2))
          let st' : CompState sig M.Carrier := {
            activeU := activeU', elim := elim', rep := rep', apps := apps', uEqs := uEqs'
          }
          have hact_mem : forall k, Membership.mem activeU' k <->
              Membership.mem st.activeU k /\ Not (k = j) := fun k => by
            simp only [activeU', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          have hlen_lt : activeU'.length < st.activeU.length :=
            nodup_length_lt_of_ssubset activeU' st.activeU (nodup_filter _ st.activeU hinv.activeU_nodup)
              (fun k hk => ((hact_mem k).mp hk).1)
              (Exists.intro j (And.intro hjAct (fun hj' => ((hact_mem j).mp hj').2 rfl)))
          have hinv' : CompInv lits S_3 w U M rhoW rhoZ st' := {
            activeU_nodup := nodup_filter _ st.activeU hinv.activeU_nodup
            activeU_sub := fun k hk => hinv.activeU_sub k ((hact_mem k).mp hk).1
            elim_inv := fun pr hpr => by
              cases List.mem_cons.mp hpr with
              | inl heq =>
                rw [heq]; exact And.intro hij (And.intro hjU (And.intro hiU (Exists.intro rJI hrJI)))
              | inr hrest => exact hinv.elim_inv pr hrest
            active_rep := fun k hk => by
              have hka := (hact_mem k).mp hk
              have har := hinv.active_rep k hka.1
              refine And.intro ?_ ?_
              . dsimp only [st', elim', lookupElim]; simp only [hka.2, ite_false]; exact har.1
              . dsimp only [st', rep']; rw [har.2]; simp only [hka.2, ite_false]
            inactive_rep := fun k hkU hkn => by
              by_cases hkj : k = j
              . subst hkj
                refine Exists.intro i (And.intro hij (And.intro hiU (And.intro ?_ ?_)))
                . dsimp only [st', elim', lookupElim]; simp
                . dsimp only [st', rep']
                  rw [(hinv.active_rep k hjAct).2, (hinv.active_rep i hiAct).2]
                  have hne : Not (i = k) := Nat.ne_of_lt hij
                  simp [hne]
              . have hknOld : Not (Membership.mem st.activeU k) := fun hka => hkn ((hact_mem k).mpr (And.intro hka hkj))
                cases hinv.inactive_rep k hkU hknOld with
                | intro m hm =>
                  refine Exists.intro m (And.intro hm.1 (And.intro hm.2.1 (And.intro ?_ ?_)))
                  . dsimp only [st', elim', lookupElim]; simp only [hkj, ite_false]; exact hm.2.2.1
                  . dsimp only [st', rep']; rw [hm.2.2.2]
            rep_in_active := fun k hkU => by
              have hra := hinv.rep_in_active k hkU
              dsimp only [st', rep']
              by_cases hrj : st.rep k = j
              . simp only [hrj, ite_true]
                exact (hact_mem i).mpr (And.intro hiAct (Nat.ne_of_lt hij))
              . simp only [hrj, ite_false]
                exact (hact_mem (st.rep k)).mpr (And.intro hra hrj)
            uEqs_inv := fun pr hpr => by
              cases List.mem_filterMap.mp hpr with
              | intro ab hab =>
                let a' := if ab.1 = j then i else ab.1
                let b' := if ab.2 = j then i else ab.2
                have habInv := hinv.uEqs_inv ab (by rw [hu]; exact List.mem_cons_of_mem _ hab.1)
                have hne' : Not (a' = b') /\ pr = (max a' b', min a' b') := by
                  by_cases he : a' = b'
                  . dsimp only [a', b'] at he hab; simp only [he, ite_true] at hab; cases hab.2
                  . dsimp only [a', b'] at he hab; simp only [he, ite_false] at hab
                    exact And.intro he (Option.some.inj hab.2).symm
                rw [hne'.2]
                have ha'Act : Membership.mem activeU' a' := by
                  unfold a'; by_cases h1 : ab.1 = j
                  . simp only [h1, ite_true]; exact (hact_mem i).mpr (And.intro hiAct (Nat.ne_of_lt hij))
                  . simp only [h1, ite_false]; exact (hact_mem ab.1).mpr (And.intro habInv.2.1 h1)
                have hb'Act : Membership.mem activeU' b' := by
                  unfold b'; by_cases h2 : ab.2 = j
                  . simp only [h2, ite_true]; exact (hact_mem i).mpr (And.intro hiAct (Nat.ne_of_lt hij))
                  . simp only [h2, ite_false]; exact (hact_mem ab.2).mpr (And.intro habInv.2.2.1 h2)
                have hlt_mm : min a' b' < max a' b' := by have := hne'.1; omega
                have hmx_act : Membership.mem activeU' (max a' b') := by
                  by_cases hle : a' <= b'
                  . rw [Nat.max_eq_right hle]; exact hb'Act
                  . rw [Nat.max_eq_left (by omega)]; exact ha'Act
                have hmn_act : Membership.mem activeU' (min a' b') := by
                  by_cases hle : a' <= b'
                  . rw [Nat.min_eq_left hle]; exact ha'Act
                  . rw [Nat.min_eq_right (by omega)]; exact hb'Act
                refine And.intro hlt_mm (And.intro hmx_act (And.intro hmn_act ?_))
                cases habInv.2.2.2 with
                | intro rAB hrAB =>
                  have hcan : canonVarEq zPool (.inl a') (.inl b') =
                      (.inl (max a' b'), .inl (min a' b')) := by
                    by_cases hlt : b' < a'
                    . rw [Nat.max_eq_left (Nat.le_of_lt hlt), Nat.min_eq_right (Nat.le_of_lt hlt)]
                      exact canonVarEq_inl_inl_gt zPool hlt
                    . have hlt' : a' < b' := by have := hne'.1; omega
                      rw [Nat.max_eq_right (Nat.le_of_lt hlt'), Nat.min_eq_left (Nat.le_of_lt hlt')]
                      exact canonVarEq_inl_inl_lt zPool hlt'
                  by_cases h1 : ab.1 = j
                  . have h2 : Not (ab.2 = j) := by have := habInv.1; omega
                    have ha'eq : a' = i := by simp [a', h1]
                    have hb'eq : b' = ab.2 := by simp [b', h2]
                    have hbi : Not ((.inl ab.2 : Sum Nat Z) = .inl i) := fun heq =>
                      hne'.1 (ha'eq.trans ((Sum.inl.inj heq).symm.trans hb'eq.symm))
                    have hstep : Step2Rewrite zPool rJI rAB
                        { ant := normAnt zPool (rJI.ant ++ rAB.ant),
                          head := .varEq (canonVarEq zPool (.inl i) (.inl ab.2)).1
                            (canonVarEq zPool (.inl i) (.inl ab.2)).2 } :=
                      Step2Rewrite.headVarEq hrJI.2.2 hij (Or.inl (by rw [hrAB.2.2, h1])) hbi
                    cases isSaturatedS3_closed_step2 hsat hrJI.1 hrAB.1 hstep with
                    | intro c' hc' =>
                      have hc'Real : RealizedAnt w rhoW rhoZ c'.ant := fun x hx =>
                        realizedAnt_normAnt zPool w rhoW rhoZ (rJI.ant ++ rAB.ant)
                          (fun y hy => match List.mem_append.mp hy with
                            | Or.inl hL => Or.inr (hrJI.2.1 y hL)
                            | Or.inr hR => Or.inr (hrAB.2.1 y hR)) x (hc'.2.1 x hx)
                      have hc'H := match hc'.2.2 with
                        | Or.inl hh => hh
                        | Or.inr hbot => False.elim (hnoBot c' hc'.1 hc'Real hbot)
                      rw [<- ha'eq, <- hb'eq, hcan] at hc'H
                      exact Exists.intro c' (And.intro hc'.1 (And.intro hc'Real hc'H))
                  . by_cases h2 : ab.2 = j
                    . have ha'eq : a' = ab.1 := by simp [a', h1]
                      have hb'eq : b' = i := by simp [b', h2]
                      have hai : Not ((.inl ab.1 : Sum Nat Z) = .inl i) := fun heq =>
                        hne'.1 (ha'eq.trans ((Sum.inl.inj heq).trans hb'eq.symm))
                      have hstep : Step2Rewrite zPool rJI rAB
                          { ant := normAnt zPool (rJI.ant ++ rAB.ant),
                            head := .varEq (canonVarEq zPool (.inl i) (.inl ab.1)).1
                              (canonVarEq zPool (.inl i) (.inl ab.1)).2 } :=
                        Step2Rewrite.headVarEq hrJI.2.2 hij (Or.inr (by rw [hrAB.2.2, h2])) hai
                      cases isSaturatedS3_closed_step2 hsat hrJI.1 hrAB.1 hstep with
                      | intro c' hc' =>
                        have hc'Real : RealizedAnt w rhoW rhoZ c'.ant := fun x hx =>
                          realizedAnt_normAnt zPool w rhoW rhoZ (rJI.ant ++ rAB.ant)
                            (fun y hy => match List.mem_append.mp hy with
                              | Or.inl hL => Or.inr (hrJI.2.1 y hL)
                              | Or.inr hR => Or.inr (hrAB.2.1 y hR)) x (hc'.2.1 x hx)
                        have hc'H := match hc'.2.2 with
                          | Or.inl hh => hh
                          | Or.inr hbot => False.elim (hnoBot c' hc'.1 hc'Real hbot)
                        rw [@canonVarEq_comm Z _ zPool (.inl i) (.inl ab.1) trivial trivial,
                            <- ha'eq, <- hb'eq, hcan] at hc'H
                        exact Exists.intro c' (And.intro hc'.1 (And.intro hc'Real hc'H))
                    . have ha'eq : a' = ab.1 := by simp [a', h1]
                      have hb'eq : b' = ab.2 := by simp [b', h2]
                      have hmx : max a' b' = ab.1 := by
                        rw [ha'eq, hb'eq]; exact Nat.max_eq_left (Nat.le_of_lt habInv.1)
                      have hmn : min a' b' = ab.2 := by
                        rw [ha'eq, hb'eq]; exact Nat.min_eq_right (Nat.le_of_lt habInv.1)
                      rw [hmx, hmn]; exact Exists.intro rAB hrAB
            apps_inv := fun pr hpr => by
              cases List.mem_map.mp hpr with
              | intro p0 hp0 =>
                rw [<- hp0.2]
                have hp0Inv := hinv.apps_inv p0 hp0.1
                have hsub_act : forall (x : Sum M.Carrier Nat) (k : Nat), substNR j i x = .inr k ->
                    (forall m, x = .inr m -> Membership.mem st.activeU m) ->
                    Membership.mem activeU' k := by
                  intro x k hxk hact
                  cases x with
                  | inl _ => cases hxk
                  | inr m =>
                    unfold substNR at hxk
                    by_cases hmj : m = j
                    . simp only [hmj, ite_true] at hxk
                      rw [<- Sum.inr.inj hxk]; exact (hact_mem i).mpr (And.intro hiAct (Nat.ne_of_lt hij))
                    . simp only [hmj, ite_false] at hxk
                      rw [<- Sum.inr.inj hxk]; exact (hact_mem m).mpr (And.intro (hact m rfl) hmj)
                refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
                . cases hp0Inv.1 with
                  | intro idx hidx => cases hidx with | intro k hk =>
                    refine Exists.intro idx (Exists.intro (if k = j then i else k) ?_)
                    simp only [FlatApp.mapVar, hk, substNR]
                    by_cases hkj : k = j <;> simp [hkj]
                . intro idx k hk
                  exact hsub_act (p0.1.args idx) k hk (hp0Inv.2.1 idx)
                . intro k hk
                  exact hsub_act p0.2 k hk hp0Inv.2.2.1
                . cases hp0Inv.2.2.2 with
                  | intro c hc => cases hc with | intro t' ht' => cases ht' with | intro rhs' hrhs' =>
                    cases rewriteAppAllE hsat hnoBot hrJI.1 hrJI.2.1 hrJI.2.2 hij
                        hrhs'.1 hrhs'.2.1 hrhs'.2.2.1 with
                    | intro c' hc' =>
                      refine Exists.intro c' (Exists.intro (t'.mapVar (substEVar j i))
                        (Exists.intro (substEVar j i rhs')
                          (And.intro hc'.1 (And.intro hc'.2.1 (And.intro hc'.2.2 (And.intro ?_ ?_))))))
                      . rw [<- hrhs'.2.2.2.1]
                        cases t' with
                        | mk f args =>
                          simp only [FlatApp.mapVar]; congr; funext idx
                          exact (substNR_norm0 w rhoW rhoZ hjNotW hiNotW (args idx)).symm
                      . rw [<- hrhs'.2.2.2.2]
                        exact (substNR_norm0 w rhoW rhoZ hjNotW hiNotW rhs').symm
            cov_varEq := fun a b hab => by
              have h0 := hinv.cov_varEq a b hab; rw [hu] at h0
              rw [<- substNR_normRep w rhoW rhoZ st.rep j i a, <- substNR_normRep w rhoW rhoZ st.rep j i b]
              exact uEqRel_subst_c1 j i rest _ _ h0
            cov_appEq := fun t rhs htr => by
              cases hinv.cov_appEq t rhs htr with
              | inl hw => exact Or.inl hw
              | inr hex =>
                cases hex with
                | intro rApp hrApp =>
                  right
                  refine Exists.intro (substNR j i rApp) (And.intro ?_ ?_)
                  . have hmapEq : t.mapVar (normRep w rhoW rhoZ rep') =
                        (t.mapVar (normRep w rhoW rhoZ st.rep)).mapVar (substNR j i) := by
                      cases t with
                      | mk f args =>
                        simp only [FlatApp.mapVar]; congr; funext idx
                        exact (substNR_normRep w rhoW rhoZ st.rep j i (args idx)).symm
                    rw [hmapEq]
                    exact List.mem_map.mpr (Exists.intro (t.mapVar (normRep w rhoW rhoZ st.rep), rApp)
                      (And.intro hrApp.1 rfl))
                  . have hr2 := hrApp.2; rw [hu] at hr2
                    rw [<- substNR_normRep w rhoW rhoZ st.rep j i rhs]
                    exact uEqRel_subst_c1 j i rest _ _ hr2
          }
          have hlex : Prod.Lex (fun a b => a < b) (fun a b => a < b)
              (st'.activeU.length, st'.apps.length) q := by
            rw [<- hq]; exact Prod.Lex.left _ _ hlen_lt
          exact ih (st'.activeU.length, st'.apps.length) hlex st' rfl hinv'
    | nil =>
      -- No pending `uEqs`: check whether two occurrences in `st.apps` share the same LHS `t0`.
      by_cases hdup : Exists fun p1 => Exists fun p2 => Exists fun p3 =>
          Exists fun t0 => Exists fun r1 => Exists fun r2 =>
            st.apps = p1 ++ (t0, r1) :: p2 ++ (t0, r2) :: p3
      . -- **Rule C2:** Resolve critical pair `(t0, r1), (t0, r2)` via Lemma 5.3 + `hLw` + `hMax`.
        cases hdup with | intro p1 hp1 => cases hp1 with | intro p2 hp2 => cases hp2 with
        | intro p3 hp3 => cases hp3 with | intro t0 ht0 => cases ht0 with | intro r1 hr1 =>
        cases hr1 with | intro r2 happs =>
          let apps' := p1 ++ (t0, r1) :: p2 ++ p3
          have hlen_lt : apps'.length < st.apps.length := by
            simp only [apps', happs, List.length_append, List.length_cons]; omega
          have hmem1 : Membership.mem st.apps (t0, r1) := by rw [happs]; simp
          have hmem2 : Membership.mem st.apps (t0, r2) := by rw [happs]; simp
          have hsubApps : forall x, Membership.mem apps' x -> Membership.mem st.apps x := fun x hx => by
            rw [happs]
            have hx' : (Membership.mem p1 x \/ x = (t0, r1) \/ Membership.mem p2 x) \/
                Membership.mem p3 x := by
              simpa only [apps', List.mem_append, List.mem_cons] using hx
            cases hx' with
            | inl h => cases h with
              | inl h => simp [h]
              | inr h => cases h with | inl h => simp [h] | inr h => simp [h]
            | inr h => simp [h]
          have hmem_or : forall x, Membership.mem st.apps x ->
              Membership.mem apps' x \/ x = (t0, r2) := fun x hx => by
            have hx' : (Membership.mem p1 x \/ x = (t0, r1) \/ Membership.mem p2 x) \/
                (x = (t0, r2) \/ Membership.mem p3 x) := by
              rw [happs] at hx; simpa only [List.mem_append, List.mem_cons] using hx
            cases hx' with
            | inl h => cases h with
              | inl h => exact Or.inl (by simp [apps', h])
              | inr h => cases h with
                | inl h => exact Or.inl (by simp [apps', h])
                | inr h => exact Or.inl (by simp [apps', h])
            | inr h => cases h with
              | inl h => exact Or.inr h
              | inr h => exact Or.inl (by simp [apps', h])
          by_cases hr12 : r1 = r2
          . -- Duplicate RHS: drop `(t0, r2)` directly.
            let st' : CompState sig M.Carrier := { st with apps := apps' }
            have hinv' : CompInv lits S_3 w U M rhoW rhoZ st' := {
              activeU_nodup := hinv.activeU_nodup
              activeU_sub := hinv.activeU_sub
              elim_inv := hinv.elim_inv
              active_rep := hinv.active_rep
              inactive_rep := hinv.inactive_rep
              rep_in_active := hinv.rep_in_active
              uEqs_inv := hinv.uEqs_inv
              apps_inv := fun x hx => hinv.apps_inv x (hsubApps x hx)
              cov_varEq := hinv.cov_varEq
              cov_appEq := fun t rhs htr => match hinv.cov_appEq t rhs htr with
                | Or.inl hw => Or.inl hw
                | Or.inr (Exists.intro rApp hrApp) =>
                  match hmem_or _ hrApp.1 with
                  | Or.inl hm' => Or.inr (Exists.intro rApp (And.intro hm' hrApp.2))
                  | Or.inr heq => by
                    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
                    simp only at h1 h2
                    refine Or.inr (Exists.intro r1 (And.intro ?_ (by rw [hr12, <- h2]; exact hrApp.2)))
                    rw [h1]; simp [st', apps']
            }
            have hlex : Prod.Lex (fun a b => a < b) (fun a b => a < b)
                (st'.activeU.length, st'.apps.length) q := by
              rw [<- hq]; exact Prod.Lex.right _ hlen_lt
            exact ih (st'.activeU.length, st'.apps.length) hlex st' rfl hinv'
          . -- Distinct RHS `r1 != r2`: apply Lemma 5.3 + `hLw` + `hMax` to deduce `r1 = .inr k1, r2 = .inr k2`.
            have hi1 := hinv.apps_inv (t0, r1) hmem1
            have hi2 := hinv.apps_inv (t0, r2) hmem2
            cases hi1.2.2.2 with | intro c1 hc1 => cases hc1 with | intro t1 ht1 => cases ht1 with
            | intro b1 hb1 => cases hi2.2.2.2 with | intro c2 hc2 => cases hc2 with | intro t2 ht2 =>
            cases ht2 with | intro b2 hb2 =>
              have hbne : Not (b1 = b2) := fun heq =>
                hr12 (hb1.2.2.2.2.symm.trans ((congrArg (norm0 w rhoW rhoZ) heq).trans hb2.2.2.2.2))
              cases t0 with | mk f0 a0 =>
              cases t1 with | mk f1 a1 =>
              cases t2 with | mk f2 a2 =>
                have hm1 := hb1.2.2.2.1; have hm2 := hb2.2.2.2.1
                simp only [FlatApp.mapVar, FlatApp.mk.injEq] at hm1 hm2
                cases hm1 with | intro hf1 ha1 => cases hm2 with | intro hf2 ha2 =>
                cases hf1; cases hf2
                have ha1' : (fun idx => norm0 w rhoW rhoZ (a1 idx)) = a0 := eq_of_heq ha1
                have ha2' : (fun idx => norm0 w rhoW rhoZ (a2 idx)) = a0 := eq_of_heq ha2
                cases lemma5_3_persistence lits S_3 hsat.sub_deriv hsat.cov_deriv
                    hb1.1 hb2.1 hb1.2.2.1 hb2.2.2.1 hbne with
                | intro c0 hc0 =>
                  have hc0Real : RealizedAnt w rhoW rhoZ c0.ant := fun p hp =>
                    realizedAnt_normAnt zPool w rhoW rhoZ (c1.ant ++ c2.ant ++ argEqPairs f0 a1 a2)
                      (fun x hx => match List.mem_append.mp hx with
                        | Or.inl h12 => match List.mem_append.mp h12 with
                          | Or.inl h1 => Or.inr (hb1.2.1 x h1)
                          | Or.inr h2 => Or.inr (hb2.2.1 x h2)
                        | Or.inr h3 => match (mem_finToList _ _).mp h3 with
                          | Exists.intro idx hidx => by
                            rw [<- hidx]
                            exact eq_or_realizedPair_of_norm0_eq w rhoW rhoZ
                              ((congrFun ha1' idx).trans (congrFun ha2' idx).symm))
                      p (hc0.2.1 p hp)
                  have hc0Head : c0.head = .varEq (canonVarEq zPool b1 b2).1 (canonVarEq zPool b1 b2).2 :=
                    match hc0.2.2 with
                    | Or.inl hh => hh
                    | Or.inr hbot => False.elim (hnoBot c0 hc0.1 hc0Real hbot)
                  have hc0HeadOr : c0.head = .varEq b1 b2 \/ c0.head = .varEq b2 b1 := by
                    by_cases hlt : varRank zPool b2 < varRank zPool b1
                    . exact Or.inl (by rw [hc0Head]; unfold canonVarEq; simp [hlt])
                    . exact Or.inr (by rw [hc0Head]; unfold canonVarEq; simp [hlt])
                  have hnotW1 : Not (InLangW w b1) := fun hw1 => by
                    by_cases hw2 : InLangW w b2
                    . have hc0W : ClauseInLangW w c0 := And.intro
                        (fun p hp => And.intro (hc0Real p hp).1 (hc0Real p hp).2.1)
                        (by cases hc0HeadOr with
                          | inl h => rw [h]; exact And.intro hw1 hw2
                          | inr h => rw [h]; exact And.intro hw2 hw1)
                      have hev := hLw c0 hc0.1 hc0W (fun p hp => (hc0Real p hp).2.2)
                      have hbeq : Sum.elim rhoW rhoZ b1 = Sum.elim rhoW rhoZ b2 := by
                        cases hc0HeadOr with
                        | inl h => rw [h] at hev; exact hev
                        | inr h => rw [h] at hev; exact hev.symm
                      exact hr12 (hb1.2.2.2.2.symm.trans
                        ((norm0_of_inLangW w rhoW rhoZ hw1).trans
                          ((congrArg Sum.inl hbeq).trans
                            ((norm0_of_inLangW w rhoW rhoZ hw2).symm.trans hb2.2.2.2.2))))
                    . cases b2 with
                      | inr _ => exact hw2 trivial
                      | inl k2 =>
                        have hk2E : Membership.mem (condEPool lits) k2 := by
                          have h2 := (hsat.inPool c2 hb2.1).2; rw [hb2.2.2.1] at h2; exact h2.2.2
                        exact hMax k2 c0 b1 ((hU_def k2).mpr (And.intro hk2E hw2)) hc0.1 hc0Real hw1
                          (match hc0HeadOr with | Or.inl h => Or.inr h | Or.inr h => Or.inl h)
                  have hnotW2 : Not (InLangW w b2) := fun hw2 => by
                    cases b1 with
                    | inr _ => exact hnotW1 trivial
                    | inl k1 =>
                      have hk1E : Membership.mem (condEPool lits) k1 := by
                        have h1 := (hsat.inPool c1 hb1.1).2; rw [hb1.2.2.1] at h1; exact h1.2.2
                      exact hMax k1 c0 b2 ((hU_def k1).mpr (And.intro hk1E hnotW1)) hc0.1 hc0Real hw2 hc0HeadOr
                  cases b1 with
                  | inr _ => exact False.elim (hnotW1 trivial)
                  | inl k1 =>
                    cases b2 with
                    | inr _ => exact False.elim (hnotW2 trivial)
                    | inl k2 =>
                      have hr1eq : r1 = .inr k1 := hb1.2.2.2.2.symm.trans (norm0_of_not_mem w rhoW rhoZ hnotW1)
                      have hr2eq : r2 = .inr k2 := hb2.2.2.2.2.symm.trans (norm0_of_not_mem w rhoW rhoZ hnotW2)
                      have hk1Act : Membership.mem st.activeU k1 := hi1.2.2.1 k1 hr1eq
                      have hk2Act : Membership.mem st.activeU k2 := hi2.2.2.1 k2 hr2eq
                      have hk12 : Not (k1 = k2) := fun heq => hbne (congrArg Sum.inl heq)
                      let jNew := max k1 k2
                      let iNew := min k1 k2
                      have hltNew : iNew < jNew := by unfold iNew jNew; omega
                      have hjNewAct : Membership.mem st.activeU jNew := by
                        unfold jNew; by_cases hle : k1 <= k2
                        . rw [Nat.max_eq_right hle]; exact hk2Act
                        . rw [Nat.max_eq_left (by omega)]; exact hk1Act
                      have hiNewAct : Membership.mem st.activeU iNew := by
                        unfold iNew; by_cases hle : k1 <= k2
                        . rw [Nat.min_eq_left hle]; exact hk1Act
                        . rw [Nat.min_eq_right (by omega)]; exact hk2Act
                      have hc0HeadNew : c0.head = .varEq (.inl jNew) (.inl iNew) := by
                        rw [hc0Head]
                        by_cases hlt : k2 < k1
                        . have hmx : jNew = k1 := Nat.max_eq_left (Nat.le_of_lt hlt)
                          have hmn : iNew = k2 := Nat.min_eq_right (Nat.le_of_lt hlt)
                          rw [hmx, hmn, canonVarEq_inl_inl_gt zPool hlt]
                        . have hlt' : k1 < k2 := by omega
                          have hmx : jNew = k2 := Nat.max_eq_right (Nat.le_of_lt hlt')
                          have hmn : iNew = k1 := Nat.min_eq_left (Nat.le_of_lt hlt')
                          rw [hmx, hmn, canonVarEq_inl_inl_lt zPool hlt']
                      let st' : CompState sig M.Carrier := { st with apps := apps', uEqs := [(jNew, iNew)] }
                      have hr2_r1 : UEqRel [(jNew, iNew)] r2 r1 := by
                        rw [hr1eq, hr2eq]
                        by_cases hlt : k2 < k1
                        . have hmx : jNew = k1 := Nat.max_eq_left (Nat.le_of_lt hlt)
                          have hmn : iNew = k2 := Nat.min_eq_right (Nat.le_of_lt hlt)
                          exact UEqRel.symm (UEqRel.edge (by rw [hmx, hmn]; exact List.mem_cons_self ..))
                        . have hlt' : k1 < k2 := by omega
                          have hmx : jNew = k2 := Nat.max_eq_right (Nat.le_of_lt hlt')
                          have hmn : iNew = k1 := Nat.min_eq_left (Nat.le_of_lt hlt')
                          exact UEqRel.edge (by rw [hmx, hmn]; exact List.mem_cons_self ..)
                      have hinv' : CompInv lits S_3 w U M rhoW rhoZ st' := {
                        activeU_nodup := hinv.activeU_nodup
                        activeU_sub := hinv.activeU_sub
                        elim_inv := hinv.elim_inv
                        active_rep := hinv.active_rep
                        inactive_rep := hinv.inactive_rep
                        rep_in_active := hinv.rep_in_active
                        uEqs_inv := fun pr hpr => by
                          simp only [st', List.mem_singleton] at hpr; rw [hpr]
                          exact And.intro hltNew (And.intro hjNewAct (And.intro hiNewAct
                            (Exists.intro c0 (And.intro hc0.1 (And.intro hc0Real hc0HeadNew)))))
                        apps_inv := fun x hx => hinv.apps_inv x (hsubApps x hx)
                        cov_varEq := fun a b hab =>
                          uEqRel_mono (fun _ h => by rw [hu] at h; cases h) (hinv.cov_varEq a b hab)
                        cov_appEq := fun t rhs htr => match hinv.cov_appEq t rhs htr with
                          | Or.inl hw => Or.inl hw
                          | Or.inr (Exists.intro rApp hrApp) =>
                            have hrLift : UEqRel [(jNew, iNew)] (normRep w rhoW rhoZ st.rep rhs) rApp :=
                              uEqRel_mono (fun _ h => by rw [hu] at h; cases h) hrApp.2
                            match hmem_or _ hrApp.1 with
                            | Or.inl hm' => Or.inr (Exists.intro rApp (And.intro hm' hrLift))
                            | Or.inr heq => by
                              have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
                              simp only at h1 h2
                              refine Or.inr (Exists.intro r1 (And.intro ?_ ?_))
                              . rw [h1]; simp [st', apps']
                              . rw [h2] at hrLift; exact UEqRel.trans hrLift hr2_r1
                      }
                      have hlex : Prod.Lex (fun a b => a < b) (fun a b => a < b)
                          (st'.activeU.length, st'.apps.length) q := by
                        rw [<- hq]; exact Prod.Lex.right _ hlen_lt
                      exact ih (st'.activeU.length, st'.apps.length) hlex st' rfl hinv'
      . -- Terminal state: `st.uEqs = []` and all LHS in `st.apps` have unique RHS.
        refine Exists.intro st (And.intro hinv (And.intro hu (fun x y hx hy hfst => ?_)))
        cases x with | mk x1 x2 =>
        cases y with | mk y1 y2 =>
        simp only at hfst; subst hfst
        exact Classical.byContradiction (fun hne => by
          have hxy : Not ((x1, x2) = (x1, y2)) := fun heq => hne (congrArg Prod.snd heq)
          cases exists_pair_split_of_ne hx hy hxy with
          | inl h1 =>
            cases h1 with | intro p1 hp1 => cases hp1 with | intro p2 hp2 => cases hp2 with | intro p3 happs =>
              exact hdup (Exists.intro p1 (Exists.intro p2 (Exists.intro p3
                (Exists.intro x1 (Exists.intro x2 (Exists.intro y2 happs))))))
          | inr h2 =>
            cases h2 with | intro p1 hp1 => cases hp1 with | intro p2 hp2 => cases hp2 with | intro p3 happs =>
              exact hdup (Exists.intro p1 (Exists.intro p2 (Exists.intro p3
                (Exists.intro x1 (Exists.intro y2 (Exists.intro x2 happs)))))))
  exact hmain (st0.activeU.length, st0.apps.length) st0 rfl hinv0

/-- **Theorem 5.2 (Soundness & Completeness of Algorithm 2 on Any Saturated `S_3`, Paper Thm 5.2):**
For any flat constraint `lits` and any irredundant saturated clause set `S_3` satisfying
`IsSaturatedS3 lits S_3`, `condFlatUI_of_S3 (condEPool lits) S_3` satisfies `HasCoverByExtensions`
and is an EUF uniform interpolant of `Exists e. lits(e, z)`. -/
theorem theorem5_2_of_saturated {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) (S_3 : List (HornClause sig Z))
    (hsat : IsSaturatedS3 lits S_3) :
    HasCoverByExtensions (flatListToQF lits) (condFlatUI_of_S3 (condEPool lits) S_3) /\
    IsEUFUniformInterpolant (flatListToQF lits) (condFlatUI_of_S3 (condEPool lits) S_3) := by
  let zPool := condZPool lits
  let ePool := condEPool lits
  have hcbe : HasCoverByExtensions (flatListToQF lits) (condFlatUI_of_S3 ePool S_3) := by
    refine And.intro ?_ ?_
    . -- Direction (i): Soundness via Step 1 soundness, Step 2 soundness, and Lemma 4.1.
      intro M rhoE rhoZ hphi
      have hlits := (evalFlatList_eq_evalQF M (Sum.elim rhoE rhoZ) lits).mpr hphi
      have hS2 := step1Clauses_sound zPool lits M (Sum.elim rhoE rhoZ) hlits
      have hS3 : evalClauseList M (Sum.elim rhoE rhoZ) S_3 := fun c hc =>
        match hsat.sub_deriv c hc with
        | Exists.intro _ hd => step2DerivN_sound hd M (Sum.elim rhoE rhoZ) hS2
      unfold condFlatUI_of_S3; rw [evalQF_conj]
      intro psi hpsi
      cases List.mem_map.mp hpsi with
      | intro delta hdelta =>
        rw [<- hdelta.2]
        have hwf : IsCondDag S_3 delta :=
          allCondDagsAux_wf S_3 ePool.length [] ePool (fun _ _ h => by cases h) delta hdelta.1
        exact lemma4_1_oneside S_3 delta hwf M rhoE rhoZ hS3
    . -- Direction (ii): Completeness via maximal realized conditional DAG + Lemma 5.4 + Lemma 5.2.
      intro M rhoZ hout
      letI : DecidableEq M.Carrier := fun a b => Classical.propDecidable (a = b)
      have hnilMem : Membership.mem (allCondDags S_3 ePool) [] :=
        nil_mem_allCondDagsAux S_3 ePool.length [] ePool
      cases list_exists_max List.length (CondDagRealized M rhoZ) (allCondDags S_3 ePool)
          (Exists.intro [] (And.intro hnilMem trivial)) with
      | intro delta hdelta =>
        have hwf : IsCondDag S_3 delta :=
          allCondDagsAux_wf S_3 ePool.length [] ePool (fun _ _ h => by cases h) delta hdelta.1
        have hreal : CondDagRealized M rhoZ delta := hdelta.2.1
        have hvarsSub : forall k, Membership.mem (condDagVars delta) k -> Membership.mem ePool k :=
          allCondDagsAux_vars_subset S_3 ePool.length [] ePool delta hdelta.1
        let w := condDagVars delta
        let rhoW := condDagEval M rhoZ delta
        have hphiD : evalQF M rhoZ (phiDeltaQF S_3 delta) := by
          unfold condFlatUI_of_S3 at hout; rw [evalQF_conj] at hout
          exact hout _ (List.mem_map.mpr (Exists.intro delta (And.intro hdelta.1 rfl)))
        have hLw : forall c, Membership.mem S_3 c -> ClauseInLangW w c ->
            evalHornClause M (Sum.elim rhoW rhoZ) c :=
          realized_phiDeltaQF_entails_Lw S_3 delta hwf M rhoZ hreal hphiD
        have hnoBot : forall c, Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant ->
            Not (c.head = .bot) := fun _ hc hr hb => no_realized_bot hLw hc hr hb
        let U := ePool.filter (fun k => !(w.any (fun m => decide (m = k))))
        have hU_def : forall k, Membership.mem U k <-> Membership.mem ePool k /\ Not (Membership.mem w k) := by
          intro k; unfold U
          simp only [List.mem_filter, Bool.not_eq_true']
          constructor
          . intro h; refine And.intro h.1 (fun hkw => ?_)
            have ht : w.any (fun m => decide (m = k)) = true :=
              List.any_eq_true.mpr (Exists.intro k (And.intro hkw (decide_eq_true rfl)))
            rw [ht] at h; cases h.2
          . intro h; refine And.intro h.1 ?_
            cases hb : w.any (fun m => decide (m = k)) with
            | false => rfl
            | true => cases List.any_eq_true.mp hb with
              | intro m hm => rw [of_decide_eq_true hm.2] at hm; exact False.elim (h.2 hm.1)
        have hMaxEntry : forall (dNew : CondDagEntry sig Z),
            Membership.mem U dNew.eIdx ->
            RealizedAnt w rhoW rhoZ dNew.ant ->
            FlatTermInLangW w dNew.rhs ->
            (Exists fun c => Membership.mem S_3 c /\ CondEntryMatchesClause dNew c) -> False := by
          intro dNew hdU hdAnt hdRhs hdMatch
          have hwf' : IsCondDag S_3 (delta ++ [dNew]) :=
            condDagWFAux_append_singleton S_3 delta [] dNew hwf
              ((hU_def dNew.eIdx).mp hdU).2
              (fun p hp => And.intro (hdAnt p hp).1 (hdAnt p hp).2.1) hdRhs hdMatch
          have hsub' : forall k, Membership.mem (condDagVars (delta ++ [dNew])) k -> Membership.mem ePool k := by
            intro k hk; unfold condDagVars at hk; rw [List.map_append, List.mem_append] at hk
            cases hk with
            | inl h1 => exact hvarsSub k h1
            | inr h2 =>
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
              rw [h2]; exact ((hU_def dNew.eIdx).mp hdU).1
          have hmem' : Membership.mem (allCondDags S_3 ePool) (delta ++ [dNew]) :=
            mem_allCondDags_of_wf S_3 ePool (delta ++ [dNew]) hwf' hsub'
          have hreal' : CondDagRealized M rhoZ (delta ++ [dNew]) :=
            condDagRealizedAux_append_singleton M rhoZ delta dNew _ hreal (fun p hp => (hdAnt p hp).2.2)
          have hle := hdelta.2.2 (delta ++ [dNew]) hmem' hreal'
          simp only [List.length_append, List.length_cons, List.length_nil] at hle; omega
        have hMaxVar : forall (k : Nat) (c : HornClause sig Z) (v : Sum Nat Z),
            Membership.mem U k -> Membership.mem S_3 c -> RealizedAnt w rhoW rhoZ c.ant ->
            InLangW w v -> (c.head = .varEq (.inl k) v \/ c.head = .varEq v (.inl k)) -> False :=
          fun k c v hkU hc hcAnt hv hhd =>
            hMaxEntry { eIdx := k, ant := c.ant, rhs := .var v } hkU hcAnt hv
              (Exists.intro c (And.intro hc (And.intro rfl hhd)))
        have hS2_sub : forall c, Membership.mem (step1Clauses zPool lits) c -> SubsumedBy S_3 c :=
          fun c hc => hsat.cov_deriv c (Exists.intro 0 (Step2DerivN.base hc))
        have hLitClause : forall (l : FlatLit sig (Sum Nat Z)) (c : HornClause sig Z),
            Membership.mem lits l -> litToClause zPool l = some c -> SubsumedBy S_3 c := by
          intro l c hl hlc
          exact hS2_sub c (by
            unfold step1Clauses; rw [mem_dedup, List.mem_append]
            exact Or.inl (List.mem_filterMap.mpr (Exists.intro l (And.intro hl hlc))))
        -- Build initial completion state `st0`.
        let uEqs0 : List (Prod Nat Nat) := lits.filterMap (fun l => match l with
          | .varEq a b => match norm0 w rhoW rhoZ a, norm0 w rhoW rhoZ b with
            | .inr ka, .inr kb => if ka = kb then none else some (max ka kb, min ka kb)
            | _, _ => none
          | _ => none)
        let apps0 : List (Prod (FlatApp sig (Sum M.Carrier Nat)) (Sum M.Carrier Nat)) :=
          lits.filterMap (fun l => match l with
            | .appEq t rhs =>
              if (List.finRange (sig.arity t.sym)).any (fun idx =>
                  match norm0 w rhoW rhoZ (t.args idx) with | .inr _ => true | .inl _ => false) then
                some (t.mapVar (norm0 w rhoW rhoZ), norm0 w rhoW rhoZ rhs)
              else none
            | _ => none)
        let st0 : CompState sig M.Carrier := {
          activeU := U, elim := [], rep := fun k => k, apps := apps0, uEqs := uEqs0
        }
        have hnorm0_inr : forall v k, VarInPool ePool zPool v -> norm0 w rhoW rhoZ v = .inr k ->
            v = .inl k /\ Membership.mem U k := by
          intro v k hv hn
          cases v with
          | inr _ => simp only [norm0] at hn; cases hn
          | inl kv =>
            by_cases hkw : Membership.mem w kv
            . rw [norm0_of_inLangW w rhoW rhoZ (v := .inl kv) hkw] at hn; cases hn
            . rw [norm0_of_not_mem w rhoW rhoZ hkw] at hn
              have hkeq := Sum.inr.inj hn; subst hkeq
              exact And.intro rfl ((hU_def kv).mpr (And.intro hv hkw))
        have hinv0 : CompInv lits S_3 w U M rhoW rhoZ st0 := {
          activeU_nodup := nodup_filter _ ePool (nodup_dedup _)
          activeU_sub := fun _ h => h
          elim_inv := fun _ h => by cases h
          active_rep := fun _ _ => And.intro rfl rfl
          inactive_rep := fun _ hk hkn => False.elim (hkn hk)
          rep_in_active := fun _ hk => hk
          uEqs_inv := fun pr hpr => by
            cases List.mem_filterMap.mp hpr with
            | intro l hl =>
              cases l with
              | appEq _ _ => cases hl.2
              | varNeq _ _ => cases hl.2
              | varEq a b =>
                dsimp only at hl
                cases ha : norm0 w rhoW rhoZ a with
                | inl _ => rw [ha] at hl; cases hl.2
                | inr ka =>
                  rw [ha] at hl
                  cases hb : norm0 w rhoW rhoZ b with
                  | inl _ => rw [hb] at hl; cases hl.2
                  | inr kb =>
                    rw [hb] at hl
                    by_cases hkab : ka = kb
                    . simp only [hkab, ite_true] at hl; cases hl.2
                    . simp only [hkab, ite_false] at hl
                      have hpreq := (Option.some.inj hl.2).symm; rw [hpreq]
                      have haI := hnorm0_inr a ka
                        (varInPool_of_mem_lits lits hl.1 (v := a) (by simp [FlatLit.varList])) ha
                      have hbI := hnorm0_inr b kb
                        (varInPool_of_mem_lits lits hl.1 (v := b) (by simp [FlatLit.varList])) hb
                      have hne : Not (a = b) := fun heq => hkab (Sum.inl.inj (haI.1.symm.trans (heq.trans hbI.1)))
                      have hlt : min ka kb < max ka kb := by omega
                      have hmx : Membership.mem U (max ka kb) := by
                        by_cases hle : ka <= kb
                        . rw [Nat.max_eq_right hle]; exact hbI.2
                        . rw [Nat.max_eq_left (by omega)]; exact haI.2
                      have hmn : Membership.mem U (min ka kb) := by
                        by_cases hle : ka <= kb
                        . rw [Nat.min_eq_left hle]; exact haI.2
                        . rw [Nat.min_eq_right (by omega)]; exact hbI.2
                      refine And.intro hlt (And.intro hmx (And.intro hmn ?_))
                      have hlitC : litToClause zPool (.varEq a b : FlatLit sig (Sum Nat Z)) =
                          some { ant := [], head := .varEq (canonVarEq zPool a b).1 (canonVarEq zPool a b).2 } := by
                        unfold litToClause; simp [hne]
                      cases hLitClause (.varEq a b) _ hl.1 hlitC with
                      | intro c hc =>
                        have hcAnt : c.ant = [] := by
                          cases hcAnt' : c.ant with
                          | nil => rfl
                          | cons x _ =>
                            exact False.elim (by cases hc.2.1 x (by rw [hcAnt']; exact List.mem_cons_self ..))
                        have hcReal : RealizedAnt w rhoW rhoZ c.ant := fun _ h => by rw [hcAnt] at h; cases h
                        have hcHead := match hc.2.2 with
                          | Or.inl hh => hh
                          | Or.inr hbot => False.elim (hnoBot c hc.1 hcReal hbot)
                        rw [haI.1, hbI.1] at hcHead
                        have hcan : canonVarEq zPool (.inl ka) (.inl kb) =
                            (.inl (max ka kb), .inl (min ka kb)) := by
                          by_cases hlt' : kb < ka
                          . rw [Nat.max_eq_left (Nat.le_of_lt hlt'), Nat.min_eq_right (Nat.le_of_lt hlt')]
                            exact canonVarEq_inl_inl_gt zPool hlt'
                          . have hlt'' : ka < kb := by omega
                            rw [Nat.max_eq_right (Nat.le_of_lt hlt''), Nat.min_eq_left (Nat.le_of_lt hlt'')]
                            exact canonVarEq_inl_inl_lt zPool hlt''
                        rw [hcan] at hcHead
                        exact Exists.intro c (And.intro hc.1 (And.intro hcReal hcHead))
          apps_inv := fun pr hpr => by
            cases List.mem_filterMap.mp hpr with
            | intro l hl =>
              cases l with
              | varEq _ _ => cases hl.2
              | varNeq _ _ => cases hl.2
              | appEq t rhs =>
                dsimp only at hl
                cases hany : (List.finRange (sig.arity t.sym)).any (fun idx =>
                    match norm0 w rhoW rhoZ (t.args idx) with | .inr _ => true | .inl _ => false) with
                | false => rw [hany] at hl; simp at hl
                | true =>
                  rw [hany] at hl; simp only [ite_true] at hl
                  rw [<- Option.some.inj hl.2]
                  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
                  . cases List.any_eq_true.mp hany with
                    | intro idx hidx =>
                      cases hn : norm0 w rhoW rhoZ (t.args idx) with
                      | inl _ => rw [hn] at hidx; cases hidx.2
                      | inr k => exact Exists.intro idx (Exists.intro k (by simp [FlatApp.mapVar, hn]))
                  . intro idx k hk
                    have hv := varInPool_of_mem_lits lits hl.1 (by
                      simp only [FlatLit.varList, List.mem_cons, mem_finToList]
                      exact Or.inr (Exists.intro idx rfl))
                    exact (hnorm0_inr (t.args idx) k hv hk).2
                  . intro k hk
                    have hv := varInPool_of_mem_lits lits hl.1 (v := rhs) (by simp [FlatLit.varList])
                    exact (hnorm0_inr rhs k hv hk).2
                  . cases hLitClause (.appEq t rhs) { ant := [], head := .appEq t rhs } hl.1 rfl with
                    | intro c hc =>
                      have hcAnt : c.ant = [] := by
                        cases hcAnt' : c.ant with
                        | nil => rfl
                        | cons x _ => exact False.elim (by cases hc.2.1 x (by rw [hcAnt']; exact List.mem_cons_self ..))
                      have hcReal : RealizedAnt w rhoW rhoZ c.ant := fun _ h => by rw [hcAnt] at h; cases h
                      have hcHead := match hc.2.2 with
                        | Or.inl hh => hh
                        | Or.inr hbot => False.elim (hnoBot c hc.1 hcReal hbot)
                      exact Exists.intro c (Exists.intro t (Exists.intro rhs
                        (And.intro hc.1 (And.intro hcReal (And.intro hcHead (And.intro rfl rfl))))))
          cov_varEq := fun a b hab => by
            have hnr : forall v, normRep w rhoW rhoZ (fun k => k) v = norm0 w rhoW rhoZ v := fun v => by
              unfold normRep; cases norm0 w rhoW rhoZ v <;> rfl
            rw [hnr a, hnr b]
            by_cases heq : a = b
            . rw [heq]; exact UEqRel.refl _
            . have hlitC : litToClause zPool (.varEq a b : FlatLit sig (Sum Nat Z)) =
                  some { ant := [], head := .varEq (canonVarEq zPool a b).1 (canonVarEq zPool a b).2 } := by
                unfold litToClause; simp [heq]
              cases hLitClause (.varEq a b) _ hab hlitC with
              | intro c hc =>
                have hcAnt : c.ant = [] := by
                  cases hcAnt' : c.ant with
                  | nil => rfl
                  | cons x _ => exact False.elim (by cases hc.2.1 x (by rw [hcAnt']; exact List.mem_cons_self ..))
                have hcReal : RealizedAnt w rhoW rhoZ c.ant := fun _ h => by rw [hcAnt] at h; cases h
                have hcHead := match hc.2.2 with
                  | Or.inl hh => hh
                  | Or.inr hbot => False.elim (hnoBot c hc.1 hcReal hbot)
                have hcHeadOr : c.head = .varEq a b \/ c.head = .varEq b a := by
                  by_cases hlt : varRank zPool b < varRank zPool a
                  . exact Or.inl (by rw [hcHead]; unfold canonVarEq; simp [hlt])
                  . exact Or.inr (by rw [hcHead]; unfold canonVarEq; simp [hlt])
                by_cases hwa : InLangW w a
                . by_cases hwb : InLangW w b
                  . have hcw : ClauseInLangW w c := And.intro (fun _ h => by rw [hcAnt] at h; cases h)
                      (by cases hcHeadOr with
                        | inl h => rw [h]; exact And.intro hwa hwb
                        | inr h => rw [h]; exact And.intro hwb hwa)
                    have hev := hLw c hc.1 hcw (fun _ h => by rw [hcAnt] at h; cases h)
                    have hvalEq : Sum.elim rhoW rhoZ a = Sum.elim rhoW rhoZ b := by
                      cases hcHeadOr with
                      | inl h => rw [h] at hev; exact hev
                      | inr h => rw [h] at hev; exact hev.symm
                    rw [norm0_of_inLangW w rhoW rhoZ hwa, norm0_of_inLangW w rhoW rhoZ hwb, hvalEq]
                    exact UEqRel.refl _
                  . cases b with
                    | inr _ => exact False.elim (hwb trivial)
                    | inl kb =>
                      have hkbE : Membership.mem ePool kb :=
                        varInPool_of_mem_lits lits hab (v := .inl kb) (by simp [FlatLit.varList])
                      exact False.elim (hMaxVar kb c a ((hU_def kb).mpr (And.intro hkbE hwb)) hc.1 hcReal hwa
                        (match hcHeadOr with | Or.inl h => Or.inr h | Or.inr h => Or.inl h))
                . by_cases hwb : InLangW w b
                  . cases a with
                    | inr _ => exact False.elim (hwa trivial)
                    | inl ka =>
                      have hkaE : Membership.mem ePool ka :=
                        varInPool_of_mem_lits lits hab (v := .inl ka) (by simp [FlatLit.varList])
                      exact False.elim (hMaxVar ka c b ((hU_def ka).mpr (And.intro hkaE hwa)) hc.1 hcReal hwb hcHeadOr)
                  . cases a with
                    | inr _ => exact False.elim (hwa trivial)
                    | inl ka =>
                      cases b with
                      | inr _ => exact False.elim (hwb trivial)
                      | inl kb =>
                        have hkab : Not (ka = kb) := fun h => heq (congrArg Sum.inl h)
                        rw [norm0_of_not_mem w rhoW rhoZ hwa, norm0_of_not_mem w rhoW rhoZ hwb]
                        have hmem : Membership.mem uEqs0 (max ka kb, min ka kb) :=
                          List.mem_filterMap.mpr (Exists.intro (.varEq (.inl ka) (.inl kb)) (And.intro hab (by
                            simp [norm0_of_not_mem w rhoW rhoZ hwa, norm0_of_not_mem w rhoW rhoZ hwb, hkab])))
                        by_cases hlt : kb < ka
                        . rw [Nat.max_eq_left (Nat.le_of_lt hlt), Nat.min_eq_right (Nat.le_of_lt hlt)] at hmem
                          exact UEqRel.edge hmem
                        . have hle : ka <= kb := by omega
                          rw [Nat.max_eq_right hle, Nat.min_eq_left hle] at hmem
                          exact UEqRel.symm (UEqRel.edge hmem)
          cov_appEq := fun t rhs htr => by
            have hnr : forall v, normRep w rhoW rhoZ (fun k => k) v = norm0 w rhoW rhoZ v := fun v => by
              unfold normRep; cases norm0 w rhoW rhoZ v <;> rfl
            by_cases hall : forall idx, InLangW w (t.args idx)
            . exact Or.inl hall
            . right
              have hex : Exists fun idx => Not (InLangW w (t.args idx)) :=
                Classical.byContradiction (fun hno => hall (fun idx =>
                  Classical.byContradiction (fun hn => hno (Exists.intro idx hn))))
              cases hex with
              | intro idx hidx =>
                have hany : (List.finRange (sig.arity t.sym)).any (fun i =>
                    match norm0 w rhoW rhoZ (t.args i) with | .inr _ => true | .inl _ => false) = true := by
                  refine List.any_eq_true.mpr (Exists.intro idx (And.intro (List.mem_finRange idx) ?_))
                  cases hti : t.args idx with
                  | inr _ => rw [hti] at hidx; exact False.elim (hidx trivial)
                  | inl k => rw [hti] at hidx; rw [norm0_of_not_mem w rhoW rhoZ hidx]
                have hmem : Membership.mem apps0 (t.mapVar (norm0 w rhoW rhoZ), norm0 w rhoW rhoZ rhs) :=
                  List.mem_filterMap.mpr (Exists.intro (.appEq t rhs) (And.intro htr (by simp [hany])))
                have hfn : (normRep w rhoW rhoZ (fun k => k)) = norm0 w rhoW rhoZ := funext hnr
                rw [hfn]
                exact Exists.intro (norm0 w rhoW rhoZ rhs) (And.intro hmem (UEqRel.refl _))
        }
        -- Run finite ground completion (`lemma5_4_completion_inv`) to terminal `stF`.
        cases lemma5_4_completion_inv hsat hU_def hLw hMaxVar st0 hinv0 with
        | intro stF hstF =>
          have hinvF := hstF.1
          have huF := hstF.2.1
          have huniqF := hstF.2.2
          -- Build canonical `FlatGRS sig (Sum M.Carrier Nat)` from `M`'s diagram, `stF.elim`, `stF.apps`.
          let G : FlatGRS sig (Sum M.Carrier Nat) := {
            constRank := fun c => match c with | .inl _ => 0 | .inr k => k + 1
            constStep := fun c => match c with
              | .inl _ => none
              | .inr k => (lookupElim stF.elim k).map Sum.inr
            constStep_dec := fun c c' hc => by
              cases c with
              | inl _ => cases hc
              | inr k =>
                dsimp only at hc
                cases hl : lookupElim stF.elim k with
                | none => rw [hl] at hc; cases hc
                | some m =>
                  rw [hl] at hc; simp only [Option.map_some] at hc
                  rw [<- Option.some.inj hc]
                  have hlt := (hinvF.elim_inv (k, m) (mem_of_lookupElim_eq_some stF.elim hl)).1
                  dsimp only; omega
            appStep := fun f args =>
              letI := Classical.propDecidable
              if hm : Exists fun ms : Fin (sig.arity f) -> M.Carrier => args = fun idx => .inl (ms idx) then
                some (.inl (M.interp f (Classical.choose hm)))
              else
                match stF.apps.find? (fun pr => decide (pr.1 = FlatApp.mk f args)) with
                | some pr => some pr.2
                | none => none
          }
          have hdiagM : forall (f : sig.Sym) (ms : Fin (sig.arity f) -> M.Carrier),
              G.appStep f (fun idx => .inl (ms idx)) = some (.inl (M.interp f ms)) := by
            intro f ms; dsimp only [G]
            have hex : Exists fun ms' : Fin (sig.arity f) -> M.Carrier =>
                (fun idx => (Sum.inl (ms idx) : Sum M.Carrier Nat)) = fun idx => .inl (ms' idx) :=
              Exists.intro ms rfl
            simp only [hex, dite_true]
            rw [show Classical.choose hex = ms from
              funext (fun idx => (Sum.inl.inj (congrFun (Classical.choose_spec hex) idx)).symm)]
          have hnf_rep : forall k, Membership.mem U k -> nfConst G (.inr k) = .inr (stF.rep k) := by
            intro k
            refine Nat.strongRecOn (motive := fun n => Membership.mem U n -> nfConst G (.inr n) = .inr (stF.rep n)) k
              (fun n ih hnU => ?_)
            by_cases hna : Membership.mem stF.activeU n
            . have har := hinvF.active_rep n hna
              have hnone : G.constStep (.inr n) = none := by dsimp only [G]; rw [har.1]; rfl
              rw [nfConst_of_none G hnone, har.2]
            . cases hinvF.inactive_rep n hnU hna with
              | intro m hm =>
                have hstep : G.constStep (.inr n) = some (.inr m) := by dsimp only [G]; rw [hm.2.2.1]; rfl
                have hunf : nfConst G (.inr n) = nfConst G (.inr m) := by
                  conv => lhs; unfold nfConst
                  split
                  . rename_i h0; rw [hstep] at h0; cases h0
                  . rename_i c' hc'; rw [hstep] at hc'; rw [Option.some.inj hc']
                rw [hunf, ih m hm.1 hm.2.1, hm.2.2.2]
          have hconstNone_normRep : forall v, VarInPool ePool zPool v ->
              G.constStep (normRep w rhoW rhoZ stF.rep v) = none := by
            intro v hv
            cases v with
            | inr _ => rfl
            | inl k =>
              by_cases hkw : Membership.mem w k
              . unfold normRep; rw [norm0_of_inLangW w rhoW rhoZ (v := .inl k) hkw]
              . unfold normRep; rw [norm0_of_not_mem w rhoW rhoZ hkw]
                have hra := hinvF.rep_in_active k ((hU_def k).mpr (And.intro hv hkw))
                dsimp only [G]; rw [(hinvF.active_rep (stF.rep k) hra).1]; rfl
          let hC : Nonempty (Sum M.Carrier Nat) := M.nonempty.elim (fun m => Nonempty.intro (.inl m))
          let N := nfStruct G hC
          let mu : Emb M N := nfStruct_emb_of_diag M G (fun _ => rfl) hdiagM
          let rhoE' : Nat -> N.Carrier := fun k =>
            if w.any (fun m => decide (m = k)) then mu.fn (rhoW k) else nfEnv G hC (.inr k)
          have henv_eq : forall v, VarInPool ePool zPool v ->
              Sum.elim rhoE' (fun z => mu.fn (rhoZ z)) v = nfEnv G hC (normRep w rhoW rhoZ stF.rep v) := by
            intro v hv
            cases v with
            | inr z => rfl
            | inl k =>
              by_cases hkw : Membership.mem w k
              . have hb : w.any (fun m => decide (m = k)) = true :=
                  List.any_eq_true.mpr (Exists.intro k (And.intro hkw (decide_eq_true rfl)))
                simp only [Sum.elim_inl, rhoE', hb, ite_true]
                unfold normRep; rw [norm0_of_inLangW w rhoW rhoZ (v := .inl k) hkw]; rfl
              . have hb : w.any (fun m => decide (m = k)) = false := by
                  cases h : w.any (fun m => decide (m = k)) with
                  | false => rfl
                  | true => cases List.any_eq_true.mp h with
                    | intro m hm => rw [of_decide_eq_true hm.2] at hm; exact False.elim (hkw hm.1)
                simp only [Sum.elim_inl, rhoE', hb, Bool.false_eq_true, ite_false]
                unfold normRep; rw [norm0_of_not_mem w rhoW rhoZ hkw]
                apply Subtype.ext; simp only [nfEnv]
                have hhk : Membership.mem U k := (hU_def k).mpr (And.intro hv hkw)
                have hnone : G.constStep (.inr (stF.rep k)) = none := by
                  dsimp only [G]; rw [(hinvF.active_rep (stF.rep k) (hinvF.rep_in_active k hhk)).1]; rfl
                rw [hnf_rep k hhk, nfConst_of_none G hnone]
          refine Exists.intro N (Exists.intro mu (Exists.intro rhoE'
            ((evalFlatList_eq_evalQF N (Sum.elim rhoE' (fun z => mu.fn (rhoZ z))) lits).mp (fun l hl => ?_))))
          cases l with
          | varEq a b =>
            have haP := varInPool_of_mem_lits lits hl (v := a) (by simp [FlatLit.varList])
            have hbP := varInPool_of_mem_lits lits hl (v := b) (by simp [FlatLit.varList])
            simp only [evalFlatLit, henv_eq a haP, henv_eq b hbP]
            have hrel := hinvF.cov_varEq a b hl; rw [huF] at hrel
            rw [eq_of_uEqRel_nil hrel]
          | varNeq a b =>
            have haP := varInPool_of_mem_lits lits hl (v := a) (by simp [FlatLit.varList])
            have hbP := varInPool_of_mem_lits lits hl (v := b) (by simp [FlatLit.varList])
            simp only [evalFlatLit, henv_eq a haP, henv_eq b hbP]
            intro heq
            have hval := congrArg Subtype.val heq
            simp only [nfEnv, nfConst_of_none G (hconstNone_normRep a haP),
              nfConst_of_none G (hconstNone_normRep b hbP)] at hval
            have hnrEq := Term.var.inj hval
            have helimF : forall p, Membership.mem stF.elim p ->
                p.2 < p.1 /\ Not (Membership.mem w p.1) /\ Not (Membership.mem w p.2) /\
                Exists fun r => Membership.mem S_3 r /\ RealizedAnt w rhoW rhoZ r.ant /\
                  r.head = .varEq (.inl p.1) (.inl p.2) := fun p hp =>
              let he := hinvF.elim_inv p hp
              And.intro he.1 (And.intro ((hU_def p.1).mp he.2.1).2 (And.intro ((hU_def p.2).mp he.2.2.1).2 he.2.2.2))
            have hnoBotF := no_evalNorm_false_bot hsat hnoBot helimF
              (fun k hk => (hinvF.active_rep k hk).2)
              (fun k hkE hknW hknA => match hinvF.inactive_rep k ((hU_def k).mpr (And.intro hkE hknW)) hknA with
                | Exists.intro m hm => Exists.intro m (And.intro hm.1 (And.intro hm.2.2.1 hm.2.2.2)))
            by_cases hab : a = b
            . cases hLitClause (.varNeq a b) { ant := [], head := .bot } hl (by unfold litToClause; simp [hab]) with
              | intro c hc =>
                have hcAnt : c.ant = [] := by
                  cases hcA : c.ant with
                  | nil => rfl
                  | cons x _ => exact False.elim (by cases hc.2.1 x (by rw [hcA]; exact List.mem_cons_self ..))
                have hcBot : c.head = .bot := match hc.2.2 with | Or.inl h => h | Or.inr h => h
                exact hnoBotF c hc.1 hcBot (fun _ h => by rw [hcAnt] at h; cases h)
            . cases hLitClause (.varNeq a b) { ant := [canonVarEq zPool a b], head := .bot } hl
                  (by unfold litToClause; simp [hab]) with
              | intro c hc =>
                have hcBot : c.head = .bot := match hc.2.2 with | Or.inl h => h | Or.inr h => h
                refine hnoBotF c hc.1 hcBot (fun p hp => ?_)
                have hpm := hc.2.1 p hp; simp only [List.mem_singleton] at hpm; rw [hpm]
                unfold canonVarEq
                by_cases hlt : varRank zPool b < varRank zPool a
                . simp only [hlt, ite_true]; exact hnrEq
                . simp only [hlt, ite_false]; exact hnrEq.symm
          | appEq t rhs =>
            have hrhsP := varInPool_of_mem_lits lits hl (v := rhs) (by simp [FlatLit.varList])
            have hargsP : forall idx, VarInPool ePool zPool (t.args idx) := fun idx =>
              varInPool_of_mem_lits lits hl (by
                simp only [FlatLit.varList, List.mem_cons, mem_finToList]
                exact Or.inr (Exists.intro idx rfl))
            cases hinvF.cov_appEq t rhs hl with
            | inl hallW =>
              -- All arguments lie in `L_w`; `rhs` must also lie in `L_w` by `hMaxEntry`.
              have hrhsW : InLangW w rhs := by
                cases hrhs : rhs with
                | inr _ => trivial
                | inl kr =>
                  exact Classical.byContradiction (fun hknW => by
                    cases hLitClause (.appEq t (.inl kr)) { ant := [], head := .appEq t (.inl kr) }
                        (by rw [<- hrhs]; exact hl) rfl with
                    | intro c hc =>
                      have hcAnt : c.ant = [] := by
                        cases hcA : c.ant with
                        | nil => rfl
                        | cons x _ => exact False.elim (by cases hc.2.1 x (by rw [hcA]; exact List.mem_cons_self ..))
                      have hcReal : RealizedAnt w rhoW rhoZ c.ant := fun _ h => by rw [hcAnt] at h; cases h
                      have hcHead := match hc.2.2 with
                        | Or.inl hh => hh
                        | Or.inr hbot => False.elim (hnoBot c hc.1 hcReal hbot)
                      have hkrE : Membership.mem ePool kr := by rw [hrhs] at hrhsP; exact hrhsP
                      exact hMaxEntry { eIdx := kr, ant := c.ant, rhs := .app t }
                        ((hU_def kr).mpr (And.intro hkrE hknW)) hcReal hallW
                        (Exists.intro c (And.intro hc.1 (And.intro rfl hcHead))))
              cases hLitClause (.appEq t rhs) { ant := [], head := .appEq t rhs } hl rfl with
              | intro c hc =>
                have hcAnt : c.ant = [] := by
                  cases hcA : c.ant with
                  | nil => rfl
                  | cons x _ => exact False.elim (by cases hc.2.1 x (by rw [hcA]; exact List.mem_cons_self ..))
                have hcReal : RealizedAnt w rhoW rhoZ c.ant := fun _ h => by rw [hcAnt] at h; cases h
                have hcHead := match hc.2.2 with
                  | Or.inl hh => hh
                  | Or.inr hbot => False.elim (hnoBot c hc.1 hcReal hbot)
                have hcw : ClauseInLangW w c := And.intro (fun _ h => by rw [hcAnt] at h; cases h)
                  (by rw [hcHead]; exact And.intro hallW hrhsW)
                have hM : evalFlatApp M (Sum.elim rhoW rhoZ) t = Sum.elim rhoW rhoZ rhs := by
                  have hev := hLw c hc.1 hcw (fun _ h => by rw [hcAnt] at h; cases h)
                  rw [hcHead] at hev; exact hev
                have hargs_mu : (fun idx => Sum.elim rhoE' (fun z => mu.fn (rhoZ z)) (t.args idx)) =
                    fun idx => mu.fn (Sum.elim rhoW rhoZ (t.args idx)) := by
                  funext idx
                  rw [henv_eq (t.args idx) (hargsP idx), normRep, norm0_of_inLangW w rhoW rhoZ (hallW idx)]; rfl
                have hrhs_mu : Sum.elim rhoE' (fun z => mu.fn (rhoZ z)) rhs =
                    mu.fn (Sum.elim rhoW rhoZ rhs) := by
                  rw [henv_eq rhs hrhsP, normRep, norm0_of_inLangW w rhoW rhoZ hrhsW]; rfl
                simp only [evalFlatApp] at hM
                simp only [evalFlatLit, evalFlatApp, hargs_mu, hrhs_mu, <- mu.map_interp, hM]
            | inr hex =>
              cases hex with
              | intro rApp hrApp =>
                have hr2 := hrApp.2; rw [huF] at hr2
                have hrEq := eq_of_uEqRel_nil hr2
                have hmemApp : Membership.mem stF.apps
                    (t.mapVar (normRep w rhoW rhoZ stF.rep), normRep w rhoW rhoZ stF.rep rhs) := by
                  rw [hrEq]; exact hrApp.1
                have happInv := hinvF.apps_inv _ hmemApp
                have hnotM : Not (Exists fun ms : Fin (sig.arity t.sym) -> M.Carrier =>
                    (fun idx => normRep w rhoW rhoZ stF.rep (t.args idx)) = fun idx => .inl (ms idx)) := fun hm =>
                  match hm, happInv.1 with
                  | Exists.intro _ hms, Exists.intro idx (Exists.intro _ hk) => by
                    have hi := congrFun hms idx; simp only [FlatApp.mapVar] at hk; rw [hk] at hi; cases hi
                have hstepG : G.appStep t.sym (fun idx => normRep w rhoW rhoZ stF.rep (t.args idx)) =
                    some (normRep w rhoW rhoZ stF.rep rhs) := by
                  dsimp only [G]; simp only [hnotM, dite_false]
                  split
                  . rename_i pr hf
                    have hprMem := List.mem_of_find?_eq_some hf
                    have hprDec := List.find?_some hf
                    have hprEq := @of_decide_eq_true _ (Classical.propDecidable _) hprDec
                    have hpr2 := huniqF pr _ hprMem hmemApp (by simpa [FlatApp.mapVar] using hprEq)
                    exact congrArg some hpr2
                  . rename_i hf
                    have hfn := List.find?_eq_none.mp hf _ hmemApp
                    simp [FlatApp.mapVar] at hfn
                simp only [evalFlatLit, evalFlatApp]
                have hargs_nf : (fun idx => (Sum.elim rhoE' (fun z => mu.fn (rhoZ z)) (t.args idx)).val) =
                    fun idx => .var (normRep w rhoW rhoZ stF.rep (t.args idx)) := by
                  funext idx
                  rw [henv_eq (t.args idx) (hargsP idx)]
                  simp only [nfEnv, nfConst_of_none G (hconstNone_normRep (t.args idx) (hargsP idx))]
                apply Subtype.ext
                change nfTerm G (.app t.sym (fun idx => (Sum.elim rhoE' (fun z => mu.fn (rhoZ z)) (t.args idx)).val)) =
                  (Sum.elim rhoE' (fun z => mu.fn (rhoZ z)) rhs).val
                rw [hargs_nf, henv_eq rhs hrhsP]
                simp only [nfEnv, nfConst_of_none G (hconstNone_normRep rhs hrhsP)]
                have hnf1 : HasNormalForm (FlatRed G)
                    (.app t.sym (fun idx => .var (normRep w rhoW rhoZ stF.rep (t.args idx))))
                    (.var (normRep w rhoW rhoZ stF.rep rhs)) :=
                  And.intro (RedStar.single (FlatRed.appRule
                    (fun idx => hconstNone_normRep (t.args idx) (hargsP idx)) hstepG))
                    (by simpa [nfConst_of_none G (hconstNone_normRep rhs hrhsP)] using
                      nfConst_isNF G (normRep w rhoW rhoZ stF.rep rhs))
                exact (un_implies_unr (confluent_implies_un (flatRed_confluent G)) _ _ _
                  hnf1 (nfTerm_hasNormalForm G _)).symm
  exact And.intro hcbe (lemma5_1_cover_by_extensions_suff hcbe)

/-- **Theorem 5.2 (Algorithm 2 Correctness & Completeness on Flat Constraints, Paper Thm 5.2):**
`condFlatUI lits` satisfies `HasCoverByExtensions` and is an EUF uniform interpolant of `lits`. -/
theorem theorem5_2_condFlatUI {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) :
    HasCoverByExtensions (flatListToQF lits) (condFlatUI lits) /\
    IsEUFUniformInterpolant (flatListToQF lits) (condFlatUI lits) :=
  theorem5_2_of_saturated lits (condS3 lits) (condS3_isSaturatedS3 lits)

/-- **Theorem 5.2 (Algorithm 2 Correctness & Completeness on General QF Formulas):**
For every `phi : QFForm sig (Sum Nat Z)`, `condUI phi` satisfies `HasCoverByExtensions` and is an
EUF uniform interpolant of `Exists e. phi(e, z)`. -/
theorem theorem5_2_condUI {sig : Sig} {Z : Type} [DecidableEq Z]
    (phi : QFForm sig (Sum Nat Z)) :
    HasCoverByExtensions phi (condUI phi) /\
    IsEUFUniformInterpolant phi (condUI phi) := by
  have hcbe : HasCoverByExtensions phi (condUI phi) := And.intro
    (fun M rhoE rhoZ hphi => by
      cases (evalQF_iff_toDNF M (Sum.elim rhoE rhoZ) phi).mp hphi with
      | intro cube hc =>
        cases (flattenCube_equiv cube M rhoZ).mp (Exists.intro rhoE hc.2) with
        | intro rhoE' hflat =>
          have hsub := (theorem5_2_condFlatUI (flattenCube cube)).1.1 M rhoE' rhoZ
            ((evalFlatList_eq_evalQF M _ _).mp hflat)
          unfold condUI; rw [evalQF_disj]
          exact Exists.intro _ (And.intro (List.mem_map_of_mem hc.1) hsub))
    (fun M rhoZ hpsi => by
      unfold condUI at hpsi; rw [evalQF_disj] at hpsi
      cases hpsi with
      | intro _ hd =>
        rw [List.mem_map] at hd
        cases hd.1 with
        | intro cube hcube =>
          rw [<- hcube.2] at hd
          cases (theorem5_2_condFlatUI (flattenCube cube)).1.2 M rhoZ hd.2 with
          | intro N hN => cases hN with | intro mu hmu => cases hmu with | intro rhoE' hflatN =>
            cases (flattenCube_equiv cube N (fun z => mu.fn (rhoZ z))).mpr
                (Exists.intro rhoE' ((evalFlatList_eq_evalQF N _ _).mpr hflatN)) with
            | intro rhoE hcubeN =>
              exact Exists.intro N (Exists.intro mu (Exists.intro rhoE
                ((evalQF_iff_toDNF N _ phi).mpr (Exists.intro cube (And.intro hcube.1 hcubeN))))))
  exact And.intro hcbe (lemma5_1_cover_by_extensions_suff hcbe)

/-- **Semantic Equivalence of Algorithm 1 and Algorithm 2 on Flat Constraints:**
For any flat constraint `lits`, `tableauxFlatUI defaultZ lits` and `condFlatUI lits` are
EUF-equivalent. -/
theorem alg1_equiv_alg2_flat {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z)
    (lits : List (FlatLit sig (Sum Nat Z))) :
    EUFEquiv (tableauxFlatUI defaultZ lits) (condFlatUI lits) :=
  ui_unique (theorem5_1_tableauxFlatUI defaultZ lits).2 (theorem5_2_condFlatUI lits).2

/-- **Semantic Equivalence of Algorithm 1 and Algorithm 2 on General Quantifier-Free Formulas:**
For any `phi : QFForm sig (Sum Nat Z)`, `tableauxUI defaultZ phi` and `condUI phi` are
EUF-equivalent. -/
theorem alg1_equiv_alg2 {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z)
    (phi : QFForm sig (Sum Nat Z)) :
    EUFEquiv (tableauxUI defaultZ phi) (condUI phi) :=
  ui_unique (theorem5_1_tableauxUI defaultZ phi).2 (theorem5_2_condUI phi).2

end PNP.GhilardiGK22CompletionTheorem
