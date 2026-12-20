/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15FlattenCore

/-!
# AOTPS Flattening Simulation (`Theorem 16` / `Appendix E Step 1`)

Self-contained zero-Mathlib formalization proving `Theorem 16` (`Appendix E Step 1`) for
`flatSys` from `PNP.ClementePSW15FlattenCore`:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Appendix C and Appendix E Step 1 (`Theorem 16`).

## Contents

1. **Bottom-Up Encoding & Matching Correspondence:**
   - `encFlatRawTerm_termOrder`, `child_mem_properLhsSubterms`, `mpTerm_eq_encChildSetTerm`,
     and `encFlatRhs_subst_eq_encFlatRawTerm` linking `flatSys` bottom-up patterns and RHS
     translations to `encChildSetTerm` and `encFlatRawTerm`.
2. **One-Step Bisimulation & Master `Theorem 16` (`thm16_flattening`):**
   - `thm16_step_fwd` and `thm16_step_bwd` proving exact step-for-step correspondence
     between `sys` and `flatSys sys` on `encFlatCfg sys`.
   - `thm16_flat_preStar_iff` and `thm16_flattening` combining order preservation, `IsFlat`,
     `IsNonDet` preservation, exponential symbol/rule bounds, tree-order invariance, and
     `PreStar` equivalence.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Flattening Bisimulation and `PreStar` Equivalence (`Theorem 16`) -/

/-- Helper: `encFlatRawTerm` preserves `termOrder` on well-arity terms. -/
theorem encFlatRawTerm_termOrder {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    forall t : Term Sigma OVar, t.WellArity sys.sym.rank ->
      termOrder (flatOrdSym sys) (encFlatRawTerm sys t) = termOrder sys.sym t
  | .var x, _ => by simp only [encFlatRawTerm, termOrder]
  | .app a ts, hwa => by
      cases hwa with
      | app hlen _ =>
          simp only [encFlatRawTerm]; rw [dite_eq_left hlen]; rfl

/-- Helper: if `pat = .app d ps` lies in `properLhsSubterms sys`, every child `p in ps`
    also lies in `properLhsSubterms sys`. -/
theorem child_mem_properLhsSubterms {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) {d : Sigma} {ps : List (Term Sigma OVar)}
    (hmem : Membership.mem (properLhsSubterms sys) (Term.app d ps))
    {p : Term Sigma OVar} (hp : Membership.mem ps p) :
    Membership.mem (properLhsSubterms sys) p := by
  unfold properLhsSubterms at hmem |-
  rw [mem_listDedup_iff, List.mem_flatMap] at hmem |-
  match hmem with
  | Exists.intro rl (And.intro hrl hsub) =>
      refine Exists.intro rl (And.intro hrl ?_)
      cases hl : rl.lhs with
      | shallow a args =>
          rw [hl] at hsub
          dsimp only [RuleLHS.properSubterms] at hsub |-
          rw [List.mem_flatMap] at hsub |-
          match hsub with
          | Exists.intro u (And.intro hu hud) =>
              have h1 := (mem_termSubterms_iff_subterm u (.app d ps)).mp hud
              have h2 : Subterm (.app d ps) p :=
                (strictSubterm_app_iff.mpr (Exists.intro p (And.intro hp (Subterm.refl p)))).toSubterm
              exact Exists.intro u (And.intro hu ((mem_termSubterms_iff_subterm u p).mpr (Subterm.trans h1 h2)))
      | deep a la b lka ra =>
          rw [hl] at hsub
          dsimp only [RuleLHS.properSubterms] at hsub |-
          rw [List.mem_flatMap] at hsub |-
          match hsub with
          | Exists.intro u (And.intro hu hud) =>
              have h1 := (mem_termSubterms_iff_subterm u (.app d ps)).mp hud
              have h2 : Subterm (.app d ps) p :=
                (strictSubterm_app_iff.mpr (Exists.intro p (And.intro hp (Subterm.refl p)))).toSubterm
              exact Exists.intro u (And.intro hu ((mem_termSubterms_iff_subterm u p).mpr (Subterm.trans h1 h2)))

/-- Helper: `matchPattern.matchList` succeeds iff lengths match and every pair succeeds. -/
private theorem matchList_isSome_iff {Sigma : Type} [DecidableEq Sigma] (sym : OrdSym Sigma) :
    forall (ps ts : List (Term Sigma OVar)),
      (matchPattern.matchList sym ps ts).isSome = true <->
      ps.length = ts.length /\
      forall (i : Nat) (hp : i < ps.length) (ht : i < ts.length),
        (matchPattern sym (ps[i]'hp) (ts[i]'ht)).isSome = true
  | [], [] => by
      exact Iff.intro (fun _ => And.intro rfl (fun _ hp _ => False.elim (Nat.not_lt_zero _ hp)))
        (fun _ => rfl)
  | [], _ :: _ => by
      simp only [matchPattern.matchList, Option.isSome_none, Bool.false_eq_true, List.length_nil,
        List.length_cons]
      exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | _ :: _, [] => by
      simp only [matchPattern.matchList, Option.isSome_none, Bool.false_eq_true, List.length_nil,
        List.length_cons]
      exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | p :: ps, t :: ts => by
      have ih := matchList_isSome_iff sym ps ts
      constructor
      . intro h
        dsimp only [matchPattern.matchList] at h
        cases hm1 : matchPattern sym p t with
        | none => rw [hm1] at h; simp at h
        | some b1 =>
            rw [hm1] at h
            cases hm2 : matchPattern.matchList sym ps ts with
            | none => rw [hm2] at h; simp at h
            | some b2 =>
                have hrest := ih.mp (by rw [hm2]; rfl)
                refine And.intro (congrArg Nat.succ hrest.1) (fun i hp ht => ?_)
                cases i with
                | zero => dsimp only [List.getElem_cons_zero]; rw [hm1]; rfl
                | succ i' => exact hrest.2 i' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ ht)
      . intro h
        have h0 := h.2 0 (Nat.zero_lt_succ ps.length) (Nat.zero_lt_succ ts.length)
        have hrest := ih.mpr (And.intro (Nat.succ.inj h.1) (fun i hp ht =>
          h.2 (i + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ ht)))
        dsimp only [matchPattern.matchList]
        cases hm1 : matchPattern sym p t with
        | none => dsimp only [List.getElem_cons_zero] at h0; rw [hm1] at h0; cases h0
        | some b1 =>
            cases hm2 : matchPattern.matchList sym ps ts with
            | none => rw [hm2] at hrest; cases hrest
            | some b2 => rfl

/-- Exact agreement between `mpTerm` and `encChildSetTerm` under matching variable bindings. -/
theorem mpTerm_eq_encChildSetTerm {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar)))) (sigma : Subst Sigma OVar) :
    forall w : Term Sigma OVar,
      w.WellArity sys.sym.rank ->
      (forall x, w.hasVar x -> mpEnvLookup env x = encChildSetTerm sys (sigma x)) ->
      GroundSubstOn sys.sym w.hasVar sigma ->
      mpTerm sys env w = encChildSetTerm sys (w.subst sigma) := by
  intro w; induction w using Term.ind with
  | hvar x =>
      intro _ henv _
      dsimp only [mpTerm]; rw [Term.subst_var]
      exact henv x (by simp [Term.hasVar])
  | happ c ws ih =>
      intro hwa henv hgs
      cases hwa with
      | app _ hsub =>
          dsimp only [mpTerm]; rw [Term.subst_app]; dsimp only [encChildSetTerm]
          rw [mpTermList_eq_map]
          have hchild : forall u, Membership.mem ws u ->
              mpTerm sys env u = encChildSetTerm sys (u.subst sigma) := by
            intro u hu
            have hux : forall x, u.hasVar x -> Term.hasVar x (.app c ws) := by
              intro x hx; simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
              exact Exists.intro u (And.intro hu hx)
            exact ih u hu (hsub u hu) (fun x hx => henv x (hux x hx))
              (hgs.mono (fun x hx => hux x hx))
          have hmapEq : ws.map (mpTerm sys env) =
              (ws.map (Term.subst sigma)).map (encChildSetTerm sys) := by
            rw [List.map_map]; exact List.map_congr_left (fun u hu => hchild u hu)
          rw [hmapEq]
          refine List.filter_congr (fun pat hpat => ?_)
          cases pat with
          | var z =>
              simp only [matchPattern, termOrder]
              cases hord : (z.order == sys.sym.ord c) with
              | true =>
                  have heq : (sys.sym.ord c == z.order) = true := beq_iff_eq.mpr (beq_iff_eq.mp hord).symm
                  simp only [heq, ite_true, Option.isSome_some]
              | false =>
                  have hne : Not (sys.sym.ord c = z.order) := fun heq => by
                    rw [beq_iff_eq.mpr heq.symm] at hord; cases hord
                  have hbf : (sys.sym.ord c == z.order) = false := beq_false_of_ne hne
                  simp only [hbf, Bool.false_eq_true, ite_false, Option.isSome_none]
          | app d ps =>
              dsimp only [matchPattern]
              cases hdc : (d == c) with
              | false =>
                  simp only [Bool.false_and, Bool.false_eq_true, ite_false, Option.isSome_none]
              | true =>
                  simp only [Bool.true_and]
                  cases hlen : (ps.length == (ws.map (Term.subst sigma)).length) with
                  | false =>
                      simp only [Bool.false_eq_true, ite_false, Option.isSome_none]
                      cases hct : listAllContains ps ((ws.map (Term.subst sigma)).map (encChildSetTerm sys)) with
                      | false => rfl
                      | true =>
                          have h1 := ((listAllContains_eq_true_iff _ _).mp hct).1
                          rw [list_map_length] at h1
                          rw [beq_iff_eq.mpr h1] at hlen; cases hlen
                  | true =>
                      simp only [ite_true]
                      cases hct : listAllContains ps ((ws.map (Term.subst sigma)).map (encChildSetTerm sys)) with
                      | true =>
                          have hpair := (listAllContains_eq_true_iff _ _).mp hct
                          have hms := (matchList_isSome_iff sys.sym ps (ws.map (Term.subst sigma))).mpr
                            (And.intro (hpair.1.trans (list_map_length _ _))
                              (fun i hp ht => by
                                have hm : i < ((ws.map (Term.subst sigma)).map (encChildSetTerm sys)).length := by
                                  rw [list_map_length]; exact ht
                                have hmem := hpair.2 i hp hm
                                rw [List.getElem_map] at hmem
                                unfold encChildSetTerm at hmem
                                exact (List.mem_filter.mp hmem).2))
                          exact hms.symm
                      | false =>
                          cases hms : (matchPattern.matchList sys.sym ps (ws.map (Term.subst sigma))).isSome with
                          | false => rfl
                          | true =>
                              have hpair := (matchList_isSome_iff sys.sym ps (ws.map (Term.subst sigma))).mp hms
                              have htrue : listAllContains ps
                                  ((ws.map (Term.subst sigma)).map (encChildSetTerm sys)) = true := by
                                refine (listAllContains_eq_true_iff _ _).mpr
                                  (And.intro (by rw [list_map_length]; exact hpair.1) (fun i hp hm => ?_))
                                have ht : i < (ws.map (Term.subst sigma)).length := by
                                  rw [<- list_map_length (encChildSetTerm sys)]; exact hm
                                rw [List.getElem_map]
                                exact List.mem_filter.mpr (And.intro
                                  (child_mem_properLhsSubterms sys hpat (List.getElem_mem hp))
                                  (hpair.2 i hp ht))
                              rw [htrue] at hct; cases hct

/-- Exact correspondence between `(encFlatRhs sys env henv w).subst sigma'` and
    `encFlatRawTerm sys (w.subst sigma)`. -/
theorem encFlatRhs_subst_eq_encFlatRawTerm {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar))))
    (henv : forall pr : Prod OVar (List (Term Sigma OVar)),
      Membership.mem env pr -> Membership.mem (satAllSubsets (properLhsSubterms sys)) pr.2)
    (sigma : Subst Sigma OVar) (sigma' : Subst (FlatSym Sigma P sys) OVar) :
    forall w : Term Sigma OVar,
      w.WellArity sys.sym.rank ->
      (forall x, w.hasVar x -> mpEnvLookup env x = encChildSetTerm sys (sigma x)) ->
      GroundSubstOn sys.sym w.hasVar sigma ->
      (forall x, w.hasVar x -> sigma' x = encFlatRawTerm sys (sigma x)) ->
      (encFlatRhs sys env henv w).subst sigma' = encFlatRawTerm sys (w.subst sigma) := by
  intro w; induction w using Term.ind with
  | hvar x =>
      intro _ _ _ hsig
      simp only [encFlatRhs, Term.subst_var]
      exact hsig x (by simp [Term.hasVar])
  | happ c ws ih =>
      intro hwa henvSub hgs hsig
      cases hwa with
      | app hlen hsub =>
          simp only [encFlatRhs]; rw [dite_eq_left hlen]
          rw [Term.subst_app, Term.subst_app]
          have hlenSub : (ws.map (Term.subst sigma)).length = sys.sym.rank c := by
            rw [list_map_length]; exact hlen
          simp only [encFlatRawTerm]; rw [dite_eq_left hlenSub]
          refine congr (congrArg Term.app ?_) ?_
          . refine FlatSym.ext rfl ?_
            dsimp only [encFlatRhsSym, encFlatRootSym]
            rw [List.map_map]
            refine List.map_congr_left (fun u hu => ?_)
            have hux : forall x, u.hasVar x -> Term.hasVar x (.app c ws) := fun x hx => by
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
              exact Exists.intro u (And.intro hu hx)
            exact mpTerm_eq_encChildSetTerm sys env sigma u (hsub u hu)
              (fun x hx => henvSub x (hux x hx)) (hgs.mono (fun x hx => hux x hx))
          . rw [List.map_map, List.map_map]
            refine List.map_congr_left (fun u hu => ?_)
            have hux : forall x, u.hasVar x -> Term.hasVar x (.app c ws) := fun x hx => by
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
              exact Exists.intro u (And.intro hu hx)
            exact ih u hu (hsub u hu) (fun x hx => henvSub x (hux x hx))
              (hgs.mono (fun x hx => hux x hx)) (fun x hx => hsig x (hux x hx))

/-- Map slot list `(xs, us)` into `OVar -> Term (FlatSym Sigma P sys) OVar` bindings using `sigma`. -/
private def slotBindings {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (off : Nat) (us : List (Term Sigma OVar)) (sigma : Subst Sigma OVar) :
    List (Prod OVar (Term (FlatSym Sigma P sys) OVar)) :=
  (freshVarList sys.sym off us).zip (us.map (fun u => encFlatRawTerm sys (u.subst sigma)))

/-- Helper: `mpEnvLookup (xs.zip Xs) x` finds `Xs[i]` at any index `i` where `xs[i] = x` and `xs.Nodup`. -/
private theorem mpEnvLookup_zip_of_nodup {Sigma : Type} :
    forall (xs : List OVar) (Xs : List (List (Term Sigma OVar))) (x : OVar),
      xs.Nodup -> xs.length = Xs.length ->
      forall (i : Nat) (hx : i < xs.length) (hX : i < Xs.length),
        xs[i]'hx = x -> mpEnvLookup (xs.zip Xs) x = Xs[i]'hX
  | [], _, _, _, _, i, hx, _, _ => False.elim (Nat.not_lt_zero i hx)
  | _ :: _, [], _, _, hlen, _, _, _, _ => by cases hlen
  | y :: ys, X :: Xs, x, hnd, hlen, i, hx, hX, hxy => by
      have hc := List.nodup_cons.mp hnd
      cases i with
      | zero =>
          dsimp only [List.getElem_cons_zero] at hxy |-
          subst hxy
          dsimp only [mpEnvLookup, List.zip_cons_cons, List.find?]
          rw [beq_self_eq_true]
      | succ i' =>
          have hyx : (y == x) = false := beq_false_of_ne (fun heq => by
            subst heq; rw [<- hxy] at hc; exact hc.1 (List.getElem_mem (Nat.lt_of_succ_lt_succ hx)))
          dsimp only [mpEnvLookup, List.zip_cons_cons, List.find?]
          rw [hyx]
          exact mpEnvLookup_zip_of_nodup ys Xs x hc.2 (Nat.succ.inj hlen) i'
            (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hX) hxy

/-- Helper: `(envToSubst (xs.zip ts)) x` finds `ts[i]` when `xs[i] = x` and `xs.Nodup`. -/
private theorem envToSubst_zip_of_nodup {Sigma : Type} :
    forall (xs : List OVar) (ts : List (Term Sigma OVar)) (x : OVar),
      xs.Nodup -> xs.length = ts.length ->
      forall (i : Nat) (hx : i < xs.length) (ht : i < ts.length),
        xs[i]'hx = x -> envToSubst (xs.zip ts) x = ts[i]'ht
  | [], _, _, _, _, i, hx, _, _ => False.elim (Nat.not_lt_zero i hx)
  | _ :: _, [], _, _, hlen, _, _, _, _ => by cases hlen
  | y :: ys, t :: ts, x, hnd, hlen, i, hx, ht, hxy => by
      have hc := List.nodup_cons.mp hnd
      cases i with
      | zero =>
          dsimp only [List.getElem_cons_zero] at hxy |-
          subst hxy
          dsimp only [envToSubst, List.zip_cons_cons, List.find?]
          rw [beq_self_eq_true]
      | succ i' =>
          have hyx : (y == x) = false := beq_false_of_ne (fun heq => by
            subst heq; rw [<- hxy] at hc; exact hc.1 (List.getElem_mem (Nat.lt_of_succ_lt_succ hx)))
          dsimp only [envToSubst, List.zip_cons_cons, List.find?]
          rw [hyx]
          exact envToSubst_zip_of_nodup ys ts x hc.2 (Nat.succ.inj hlen) i'
            (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ ht) hxy

/-- Helper: finding a variable slot `(u = .var x)` inside `us` when `x in r.varList` and every
    member of `us` is `IsVarOrRelGround u r`. -/
private theorem exists_var_slot_of_hasVar {Sigma : Type} (r : Term Sigma OVar) :
    forall (us : List (Term Sigma OVar)) (x : OVar),
      (forall u, Membership.mem us u -> IsVarOrRelGround u r) ->
      r.hasVar x -> Membership.mem (us.flatMap Term.varList) x ->
      Exists (fun i : Nat => Exists (fun hi : i < us.length => us[i]'hi = .var x))
  | [], _, _, _, hxus => False.elim (List.not_mem_nil hxus)
  | u :: us, x, hvr, hxr, hxus => by
      simp only [List.flatMap_cons, List.mem_append] at hxus
      cases hxus with
      | inl hxu =>
          cases hvr u (List.mem_cons_self ..) with
          | inl hv =>
              match hv with
              | Exists.intro y hy =>
                  subst hy; simp only [Term.varList_var, List.mem_singleton] at hxu; subst hxu
                  exact Exists.intro 0 (Exists.intro (Nat.zero_lt_succ _) rfl)
          | inr hrg => exact False.elim (hrg x hxu hxr)
      | inr htl =>
          match exists_var_slot_of_hasVar r us x (fun w hw => hvr w (List.mem_cons_of_mem u hw)) hxr htl with
          | Exists.intro i (Exists.intro hi heq) =>
              exact Exists.intro (i + 1) (Exists.intro (Nat.succ_lt_succ hi) heq)

/-- Helper: at any index `i < us.length` where `us[i] = .var x`, `(freshVarList sym off us)[i] = x`. -/
private theorem freshVarList_getElem_of_var {Sigma : Type} (sym : OrdSym Sigma) :
    forall (off : Nat) (us : List (Term Sigma OVar)) (i : Nat) (hi : i < us.length)
      (hfi : i < (freshVarList sym off us).length) (x : OVar),
      us[i]'hi = .var x -> (freshVarList sym off us)[i]'hfi = x
  | _, [], i, hi, _, _, _ => False.elim (Nat.not_lt_zero i hi)
  | off, u :: us, 0, _, _, x, heq => by
      dsimp only [List.getElem_cons_zero] at heq |-
      simp only [freshVarList]; rw [heq]; rfl
  | off, _ :: us, i + 1, hi, hfi, x, heq =>
      freshVarList_getElem_of_var sym (off + 1) us i (Nat.lt_of_succ_lt_succ hi)
        (Nat.lt_of_succ_lt_succ hfi) x heq

/-- Helper: `c in flatCandsFor sys u` when `u in properLhsSubterms sys`, `u.WellArity`, `IsLinearTerm u`,
    and `GroundSubstOn sys.sym u.hasVar sigma`. -/
private theorem encChildSetTerm_mem_flatCandsFor {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) {u : Term Sigma OVar}
    (hu : Membership.mem (properLhsSubterms sys) u)
    (hwa : u.WellArity sys.sym.rank) (hlin : IsLinearTerm u)
    {sigma : Subst Sigma OVar} (hgs : GroundSubstOn sys.sym u.hasVar sigma) :
    Membership.mem (flatCandsFor sys u) (encChildSetTerm sys (u.subst sigma)) := by
  refine (mem_flatCandsFor_iff sys u (encChildSetTerm sys (u.subst sigma))).mpr
    (And.intro (encChildSetTerm_mem_powerset sys _) ?_)
  unfold encChildSetTerm; rw [List.mem_filter]; refine And.intro hu ?_
  match matchPattern_complete sys.sym sigma u hwa hlin hgs with
  | Exists.intro env (And.intro hm _) => rw [hm]; rfl

/-- Helper: `(encFlatRawTerm sys (u.subst sigma))` is well-arity, order-matching, and ground. -/
private theorem encFlatRawTerm_subst_props {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) {u : Term Sigma OVar} (hwa : u.WellArity sys.sym.rank)
    {sigma : Subst Sigma OVar} (hgs : GroundSubstOn sys.sym u.hasVar sigma) :
    (encFlatRawTerm sys (u.subst sigma)).WellArity (flatOrdSym sys).rank /\
    termOrder (flatOrdSym sys) (encFlatRawTerm sys (u.subst sigma)) = termOrder sys.sym u /\
    (encFlatRawTerm sys (u.subst sigma)).Ground := by
  have hwaS := Term.subst_wellArity hwa (fun x hx => (hgs x hx).1)
  have hgS := Term.ground_subst (fun x hx => (hgs x hx).2.2)
  refine And.intro (encFlatRawTerm_wellArity sys _ hwaS) (And.intro ?_ (encFlatRawTerm_ground sys _ hwaS hgS))
  rw [encFlatRawTerm_termOrder sys _ hwaS, termOrder_subst_on sys.sym hgs u (fun _ hx => hx)]

/-- Helper: `(Term.var x).subst` over `(freshVarList ...).map Term.var`. -/
private theorem subst_map_var_eq_slots {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) (off : Nat) (us : List (Term Sigma OVar))
    (sigma : Subst Sigma OVar) (sigma' : Subst (FlatSym Sigma P sys) OVar)
    (hagree : forall (i : Nat) (hf : i < (freshVarList sys.sym off us).length) (hu : i < us.length),
      sigma' ((freshVarList sys.sym off us)[i]'hf) = encFlatRawTerm sys ((us[i]'hu).subst sigma)) :
    ((freshVarList sys.sym off us).map (Term.var (F := FlatSym Sigma P sys))).map (Term.subst sigma') =
      us.map (fun u => encFlatRawTerm sys (u.subst sigma)) := by
  refine List.ext_getElem (by rw [list_map_length, list_map_length, freshVarList_length, list_map_length])
    (fun i h1 h2 => ?_)
  rw [List.getElem_map, List.getElem_map, Term.subst_var, List.getElem_map]
  exact hagree i (by rw [list_map_length, list_map_length] at h1; exact h1) (by rw [list_map_length] at h2; exact h2)

/-- Encoded configuration `(p, encFlatTree sys t)` in `flatSys sys`. -/
def encFlatCfg {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (c : AOTPSConfig sys.sym P) : AOTPSConfig (flatSys sys).sym P :=
  (c.1, encFlatTree sys c.2)

/-- Helper: for any RHS variable `x` of a deep rule `rl`, locate its LHS slot index `i` in
    `leftArgs ++ rightArgs ++ lookArgs` together with the matching fresh binder in `xsL ++ xsR ++ ysK`. -/
private theorem deep_rhs_var_slot {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {rl : AOTPSRule sys.sym P} (hwf : rl.WellFormed sys.orderBound)
    {a : Sigma} {leftArgs : List (Term Sigma OVar)} {lookRoot : Sigma}
    {lookArgs rightArgs : List (Term Sigma OVar)}
    (hl : rl.lhs = RuleLHS.deep a leftArgs lookRoot lookArgs rightArgs)
    {x : OVar} (hx : rl.rhs.hasVar x) :
    Exists (fun i : Nat =>
      Exists (fun hi : i < (leftArgs ++ rightArgs ++ lookArgs).length =>
        Exists (fun hfi : i < (freshVarList sys.sym (freshVarBase rl) leftArgs ++
            freshVarList sys.sym (freshVarBase rl + leftArgs.length) rightArgs ++
            freshVarList sys.sym (freshVarBase rl + leftArgs.length + rightArgs.length) lookArgs).length =>
          (leftArgs ++ rightArgs ++ lookArgs)[i]'hi = .var x /\
          (freshVarList sys.sym (freshVarBase rl) leftArgs ++
            freshVarList sys.sym (freshVarBase rl + leftArgs.length) rightArgs ++
            freshVarList sys.sym
              (freshVarBase rl + leftArgs.length + rightArgs.length) lookArgs)[i]'hfi = x))) := by
  let base := freshVarBase rl
  let xsL := freshVarList sys.sym base leftArgs
  let xsR := freshVarList sys.sym (base + leftArgs.length) rightArgs
  let ysK := freshVarList sys.sym (base + leftArgs.length + rightArgs.length) lookArgs
  have hxl : rl.lhs.toTerm.hasVar x := hwf.2.2.2.1 x hx
  rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxl
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Term.varList_app] at hxl
  have hwfD := hwf.2.2.2.2.2; rw [hl] at hwfD
  have hxl' : Membership.mem ((leftArgs ++ rightArgs ++ lookArgs).flatMap Term.varList) x := by
    simp only [List.flatMap_append, List.mem_append] at hxl |-
    cases hxl with
    | inl h12 =>
        cases h12 with
        | inl hL => exact Or.inl (Or.inl hL)
        | inr hLk => exact Or.inr hLk
    | inr hR => exact Or.inl (Or.inr hR)
  have hvrAll : forall u, Membership.mem (leftArgs ++ rightArgs ++ lookArgs) u ->
      IsVarOrRelGround u rl.rhs := fun u hu => by
    cases List.mem_append.mp hu with
    | inl hLR => exact hwfD.1 u hLR
    | inr hLk => exact hwfD.2.1 u hLk
  match exists_var_slot_of_hasVar rl.rhs (leftArgs ++ rightArgs ++ lookArgs) x hvrAll hx hxl' with
  | Exists.intro i (Exists.intro hi heq) =>
      have hfi : i < (xsL ++ xsR ++ ysK).length := by
        simp only [List.length_append, xsL, xsR, ysK, freshVarList_length]
        simp only [List.length_append] at hi; exact hi
      have hfx : (xsL ++ xsR ++ ysK)[i]'hfi = x := by
        cases Nat.lt_or_ge i (leftArgs ++ rightArgs).length with
        | inl hLR =>
            have heqLR : (leftArgs ++ rightArgs)[i]'hLR = .var x :=
              (List.getElem_append_left hLR).symm.trans heq
            rw [List.getElem_append_left (by
              rw [List.length_append, freshVarList_length, freshVarList_length, <- List.length_append]
              exact hLR)]
            cases Nat.lt_or_ge i leftArgs.length with
            | inl hL =>
                have heqL : leftArgs[i]'hL = .var x := (List.getElem_append_left hL).symm.trans heqLR
                rw [List.getElem_append_left (by rw [freshVarList_length]; exact hL)]
                exact freshVarList_getElem_of_var sys.sym base leftArgs i hL _ x heqL
            | inr hgeL =>
                have hR : i - leftArgs.length < rightArgs.length := by
                  have hlen := hLR; rw [List.length_append] at hlen
                  exact Nat.sub_lt_left_of_lt_add hgeL hlen
                have heqR : rightArgs[i - leftArgs.length]'hR = .var x :=
                  (List.getElem_append_right hgeL).symm.trans heqLR
                rw [List.getElem_append_right (by rw [freshVarList_length]; exact hgeL)]
                have hsubEq : i - xsL.length = i - leftArgs.length := by
                  dsimp only [xsL]; rw [freshVarList_length]
                refine Eq.trans (by congr 1)
                  (freshVarList_getElem_of_var sys.sym (base + leftArgs.length)
                    rightArgs (i - leftArgs.length) hR (by rw [freshVarList_length]; exact hR) x heqR)
        | inr hgeLR =>
            have hLk : i - (leftArgs ++ rightArgs).length < lookArgs.length := by
              have hlen := hi; rw [List.length_append] at hlen
              exact Nat.sub_lt_left_of_lt_add hgeLR hlen
            have heqLk : lookArgs[i - (leftArgs ++ rightArgs).length]'hLk = .var x :=
              (List.getElem_append_right hgeLR).symm.trans heq
            rw [List.getElem_append_right (by
              rw [List.length_append, freshVarList_length, freshVarList_length, <- List.length_append]
              exact hgeLR)]
            have hsubEq : i - (xsL ++ xsR).length = i - (leftArgs ++ rightArgs).length := by
              simp only [List.length_append, xsL, xsR, freshVarList_length]
            refine Eq.trans (by congr 1)
              (freshVarList_getElem_of_var sys.sym
                (base + leftArgs.length + rightArgs.length) lookArgs
                (i - (leftArgs ++ rightArgs).length) hLk
                (by rw [freshVarList_length]; exact hLk) x heqLk)
      exact Exists.intro i (Exists.intro hi (Exists.intro hfi (And.intro heq hfx)))

/-- Forward one-step simulation (`Theorem 16`): every step of `sys` from `c` to `U` is simulated
    by a step of `flatSys sys` from `encFlatCfg sys c` to `U.map (encFlatCfg sys)`. -/
theorem thm16_step_fwd {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {c : AOTPSConfig sys.sym P} {U : List (AOTPSConfig sys.sym P)}
    (hstep : StepCfg sys c U) :
    StepCfg (flatSys sys) (encFlatCfg sys c) (U.map (encFlatCfg sys)) := by
  match hstep with
  | Exists.intro rl (And.intro hrl (And.intro hsrc
      (Exists.intro sigma (And.intro hgs (And.intro hterm
        (Exists.intro u (And.intro huTerm hU))))))) =>
      have hwf := sys.rules_wf rl hrl
      let base := freshVarBase rl
      cases hl : rl.lhs with
      | shallow a args =>
          have hwaL := hwf.1; rw [hl, RuleLHS.toTerm] at hwaL
          cases hwaL with
          | app ha hsubA =>
              let candProd := listProd (args.map (flatCandsFor sys))
              let Xs := args.map (fun w => encChildSetTerm sys (w.subst sigma))
              have hXsMem : Membership.mem candProd Xs := by
                refine (mem_listProd_iff _ _).mpr ?_
                have hgen : forall ws : List (Term Sigma OVar),
                    (forall w, Membership.mem ws w ->
                      Membership.mem (properLhsSubterms sys) w /\ w.WellArity sys.sym.rank /\
                      IsLinearTerm w /\ GroundSubstOn sys.sym w.hasVar sigma) ->
                    ListRel Membership.mem (ws.map (flatCandsFor sys))
                      (ws.map (fun w => encChildSetTerm sys (w.subst sigma))) := by
                  intro ws hws; induction ws with
                  | nil => exact ListRel.nil
                  | cons w ws' ihw =>
                      simp only [List.map_cons]
                      have hw := hws w (List.mem_cons_self ..)
                      exact ListRel.cons (encChildSetTerm_mem_flatCandsFor sys hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)
                        (ihw (fun z hz => hws z (List.mem_cons_of_mem w hz)))
                exact hgen args (fun w hw => And.intro
                  (mem_properLhsSubterms_of_child_subterm sys hrl (by rw [hl]; exact hw) (Subterm.refl w))
                  (And.intro (hsubA w hw) (And.intro
                    (isLinearTerm_of_subterm hwf.2.2.1 (by
                      rw [hl, RuleLHS.toTerm]
                      exact (strictSubterm_app_iff.mpr (Exists.intro w (And.intro hw (Subterm.refl w)))).toSubterm))
                    (hgs.mono (fun x hx => by
                      rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                      exact Exists.intro w (And.intro hw hx))))))
              let xs := freshVarList sys.sym base args
              have hxsLen : xs.length = args.length := freshVarList_length sys.sym base args
              have hndXs : xs.Nodup := by
                refine nodup_freshVarList sys.sym base args ?_ (fun v hv => var_name_lt_freshVarBase rl v
                  (Or.inl (by rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]; exact hv)))
                have hl0 := hwf.2.2.1; unfold IsLinearTerm at hl0; rw [hl, RuleLHS.toTerm, Term.varList_app] at hl0
                exact hl0
              have hrelXs : ListRel Membership.mem (args.map (flatCandsFor sys)) Xs :=
                (mem_listProd_iff _ _).mp hXsMem
              have hlenXs : Xs.length = sys.sym.rank a := by
                rw [list_map_length]; exact ha
              have hmemP : forall X, Membership.mem Xs X ->
                  Membership.mem (satAllSubsets (properLhsSubterms sys)) X := fun X hX => by
                match List.mem_map.mp hX with
                | Exists.intro _ (And.intro _ heq) => subst heq; exact encChildSetTerm_mem_powerset sys _
              let newRoot : FlatSym Sigma P sys :=
                { root := a, childPats := Xs, childPats_len := hlenXs, childPats_mem := hmemP }
              let env := xs.zip Xs
              have henv : forall p, Membership.mem env p ->
                  Membership.mem (satAllSubsets (properLhsSubterms sys)) p.2 := fun p hp =>
                hmemP p.2 (List.of_mem_zip hp).2
              let rl' : AOTPSRule (flatOrdSym sys) P :=
                { src := rl.src
                  lhs := RuleLHS.shallow newRoot (xs.map Term.var)
                  dst := rl.dst
                  rhs := encFlatRhs sys env henv rl.rhs }
              have hrl'Mem : Membership.mem (flatSys sys).rules rl' := by
                refine List.mem_flatMap.mpr (Exists.intro (Subtype.mk rl hrl) (And.intro (List.mem_attach _ _) ?_))
                dsimp only [flatRulesForRule]; split
                . next a' args' heq =>
                    have hpair := hl.symm.trans heq; injection hpair with haeq hargeq
                    subst haeq; subst hargeq
                    exact List.mem_map.mpr (Exists.intro (Subtype.mk Xs hXsMem)
                      (And.intro (List.mem_attach _ _) rfl))
                . next a' la' b' lka' ra' heq => rw [hl] at heq; cases heq
              let binds := slotBindings sys base args sigma
              let sigma' := envToSubst binds
              have hgsSlot : forall (i : Nat) (hfx : i < xs.length) (hua : i < args.length),
                  sigma' (xs[i]'hfx) = encFlatRawTerm sys ((args[i]'hua).subst sigma) := by
                intro i hfx hua
                dsimp only [sigma', binds, slotBindings]
                have hblen : xs.length = (args.map (fun u => encFlatRawTerm sys (u.subst sigma))).length := by
                  rw [list_map_length]; exact hxsLen
                rw [envToSubst_zip_of_nodup xs _ (xs[i]'hfx) hndXs hblen i hfx
                  (by rw [list_map_length]; exact hua) rfl]
                rw [List.getElem_map]
              have hgs' : GroundSubstOn (flatOrdSym sys) rl'.lhs.toTerm.hasVar sigma' := by
                intro x hx
                rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app, flatMap_varList_map_var] at hx
                match List.mem_iff_getElem.mp hx with
                | Exists.intro i (Exists.intro hi heq) =>
                    have hua : i < args.length := by rw [<- hxsLen]; exact hi
                    have hsig := hgsSlot i hi hua; rw [heq] at hsig; rw [hsig]
                    have hordMatch : x.order = termOrder sys.sym (args[i]'hua) := by
                      have hgen : forall off' (us' : List (Term Sigma OVar)) (j : Nat)
                          (hj1 : j < (freshVarList sys.sym off' us').length) (hj2 : j < us'.length),
                          ((freshVarList sys.sym off' us')[j]'hj1).order = termOrder sys.sym (us'[j]'hj2) := by
                        intro off' us'; induction us' generalizing off' with
                        | nil => intro j hj1; cases Nat.not_lt_zero j hj1
                        | cons w ws ihw =>
                            intro j hj1 hj2; cases j with
                            | zero =>
                                dsimp only [freshVarList]; cases w <;> rfl
                            | succ j' =>
                                exact ihw (off' + 1) j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
                      rw [<- heq]; exact hgen base args i hi hua
                    have hpr := encFlatRawTerm_subst_props sys (hsubA _ (List.getElem_mem hua))
                      (hgs.mono (fun y hy => by
                        rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                        exact Exists.intro (args[i]'hua) (And.intro (List.getElem_mem hua) hy)))
                    rw [hordMatch]; exact hpr
              have hterm' : (encFlatCfg sys c).2.term = rl'.lhs.toTerm.subst sigma' := by
                dsimp only [encFlatCfg, encFlatTree]
                have hc2t : c.2.term = Term.app a (args.map (Term.subst sigma)) := by
                  rw [hterm, hl, RuleLHS.toTerm, Term.subst_app]
                rw [hc2t]
                have hlenSub : (args.map (Term.subst sigma)).length = sys.sym.rank a := by
                  rw [list_map_length]; exact ha
                simp only [encFlatRawTerm]; rw [dite_eq_left hlenSub]
                dsimp only [rl', RuleLHS.toTerm]; rw [Term.subst_app]
                rw [List.map_map]
                exact congr (congrArg Term.app (FlatSym.ext rfl List.map_map))
                  (subst_map_var_eq_slots sys base args sigma sigma' hgsSlot).symm
              have huEq : (encFlatRhs sys env henv rl.rhs).subst sigma' = (encFlatTree sys u).term := by
                dsimp only [encFlatTree]; rw [huTerm]
                refine encFlatRhs_subst_eq_encFlatRawTerm sys env henv sigma sigma' rl.rhs hwf.2.1
                  ?_ (hgs.mono (fun x hx => hwf.2.2.2.1 x hx)) ?_
                . intro x hx
                  have hxl : rl.lhs.toTerm.hasVar x := hwf.2.2.2.1 x hx
                  rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxl
                  have harg := hwf.2.2.2.2.2; rw [hl] at harg
                  match exists_var_slot_of_hasVar rl.rhs args x harg hx hxl with
                  | Exists.intro i (Exists.intro hi heq) =>
                      have hfi : i < xs.length := by rw [hxsLen]; exact hi
                      have hXi : i < Xs.length := by rw [list_map_length]; exact hi
                      have hfx := freshVarList_getElem_of_var sys.sym base args i hi hfi x heq
                      rw [mpEnvLookup_zip_of_nodup xs Xs x hndXs (hxsLen.trans (list_map_length _ _).symm)
                        i hfi hXi hfx]
                      dsimp only [Xs]; rw [List.getElem_map, heq, Term.subst_var]
                . intro x hx
                  have hxl : rl.lhs.toTerm.hasVar x := hwf.2.2.2.1 x hx
                  rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxl
                  have harg := hwf.2.2.2.2.2; rw [hl] at harg
                  match exists_var_slot_of_hasVar rl.rhs args x harg hx hxl with
                  | Exists.intro i (Exists.intro hi heq) =>
                      have hfi : i < xs.length := by rw [hxsLen]; exact hi
                      have hfx := freshVarList_getElem_of_var sys.sym base args i hi hfi x heq
                      have hsig := hgsSlot i hfi hi
                      rw [hfx] at hsig; rw [hsig, heq, Term.subst_var]
              refine Exists.intro rl' (And.intro hrl'Mem (And.intro hsrc
                (Exists.intro sigma' (And.intro hgs' (And.intro hterm'
                  (Exists.intro (encFlatTree sys u) (And.intro huEq.symm ?_)))))))
              rw [hU, List.map_map]; rfl
      | deep a leftArgs lookRoot lookArgs rightArgs =>
          have hwaL := hwf.1; rw [hl, RuleLHS.toTerm] at hwaL
          cases hwaL with
          | app ha hsubA =>
              have hwaLook := hsubA (.app lookRoot lookArgs)
                (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
              cases hwaLook with
              | app hlook hsubLk =>
                  have makeListRel : forall (ws : List (Term Sigma OVar)),
                      (forall w, Membership.mem ws w ->
                        Membership.mem (properLhsSubterms sys) w /\ w.WellArity sys.sym.rank /\
                        IsLinearTerm w /\ GroundSubstOn sys.sym w.hasVar sigma) ->
                      ListRel Membership.mem (ws.map (flatCandsFor sys))
                        (ws.map (fun w => encChildSetTerm sys (w.subst sigma))) := by
                    intro ws hws; induction ws with
                    | nil => exact ListRel.nil
                    | cons w ws' ihw =>
                        simp only [List.map_cons]
                        have hw := hws w (List.mem_cons_self ..)
                        exact ListRel.cons (encChildSetTerm_mem_flatCandsFor sys hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)
                          (ihw (fun z hz => hws z (List.mem_cons_of_mem w hz)))
                  have hsubIn : forall u, Membership.mem (leftArgs ++ [.app lookRoot lookArgs] ++ rightArgs) u ->
                      Membership.mem (properLhsSubterms sys) u /\ u.WellArity sys.sym.rank /\
                      IsLinearTerm u /\ GroundSubstOn sys.sym u.hasVar sigma := fun u hu =>
                    And.intro (mem_properLhsSubterms_of_child_subterm sys hrl (by rw [hl]; exact hu) (Subterm.refl u))
                      (And.intro (hsubA u hu) (And.intro
                        (isLinearTerm_of_subterm hwf.2.2.1 (by
                          rw [hl, RuleLHS.toTerm]
                          exact (strictSubterm_app_iff.mpr (Exists.intro u (And.intro hu (Subterm.refl u)))).toSubterm))
                        (hgs.mono (fun x hx => by
                          rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                          exact Exists.intro u (And.intro hu hx)))))
                  have hsubLkIn : forall v, Membership.mem lookArgs v ->
                      Membership.mem (properLhsSubterms sys) v /\ v.WellArity sys.sym.rank /\
                      IsLinearTerm v /\ GroundSubstOn sys.sym v.hasVar sigma := fun v hv =>
                    have hmid := (strictSubterm_app_iff.mpr (Exists.intro (.app lookRoot lookArgs)
                      (And.intro (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
                        (Subterm.refl _)))).toSubterm
                    have hsubV := Subterm.trans hmid (strictSubterm_app_iff.mpr (Exists.intro v
                      (And.intro hv (Subterm.refl v)))).toSubterm
                    And.intro (mem_properLhsSubterms_of_child_subterm sys hrl
                      (by rw [hl]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
                      ((strictSubterm_app_iff.mpr (Exists.intro v (And.intro hv (Subterm.refl v)))).toSubterm))
                      (And.intro (hsubLk v hv) (And.intro
                        (isLinearTerm_of_subterm hwf.2.2.1 (by rw [hl, RuleLHS.toTerm]; exact hsubV))
                        (hgs.mono (fun x hx => by
                          rw [hl, RuleLHS.toTerm]; exact hasVar_of_subterm hsubV hx))))
                  let pL := leftArgs.map (fun w => encChildSetTerm sys (w.subst sigma))
                  let pR := rightArgs.map (fun w => encChildSetTerm sys (w.subst sigma))
                  let pK := encChildSetTerm sys ((Term.app lookRoot lookArgs).subst sigma)
                  let pLk := lookArgs.map (fun w => encChildSetTerm sys (w.subst sigma))
                  have hpLMem : Membership.mem (listProd (leftArgs.map (flatCandsFor sys))) pL :=
                    (mem_listProd_iff _ _).mpr (makeListRel leftArgs (fun u hu =>
                      hsubIn u (List.mem_append_left _ (List.mem_append_left _ hu))))
                  have hpRMem : Membership.mem (listProd (rightArgs.map (flatCandsFor sys))) pR :=
                    (mem_listProd_iff _ _).mpr (makeListRel rightArgs (fun u hu =>
                      hsubIn u (List.mem_append_right _ hu)))
                  have hpKInfo := hsubIn (.app lookRoot lookArgs) (by simp)
                  have hpKMem : Membership.mem (flatCandsFor sys (.app lookRoot lookArgs)) pK :=
                    encChildSetTerm_mem_flatCandsFor sys hpKInfo.1 hpKInfo.2.1 hpKInfo.2.2.1 hpKInfo.2.2.2
                  have hpLkMem : Membership.mem (listProd (lookArgs.map (flatCandsFor sys))) pLk :=
                    (mem_listProd_iff _ _).mpr (makeListRel lookArgs hsubLkIn)
                  let xsL := freshVarList sys.sym base leftArgs
                  let xsR := freshVarList sys.sym (base + leftArgs.length) rightArgs
                  let ysK := freshVarList sys.sym (base + leftArgs.length + rightArgs.length) lookArgs
                  have hlin0 : (leftArgs.flatMap Term.varList ++ lookArgs.flatMap Term.varList ++
                      rightArgs.flatMap Term.varList).Nodup := by
                    have hl0 := hwf.2.2.1; unfold IsLinearTerm at hl0
                    rw [hl, RuleLHS.toTerm, Term.varList_app] at hl0
                    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                      Term.varList_app] at hl0
                    exact hl0
                  have hsp1 := nodup_append_left_right hlin0
                  have hsp2 := nodup_append_left_right hsp1.1
                  have hdisj1 := List.nodup_append.mp hlin0
                  have hdisj2 := List.nodup_append.mp hsp1.1
                  have hltL : forall v, Membership.mem (leftArgs.flatMap Term.varList) v -> v.name < base :=
                    fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                      rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                      match List.mem_flatMap.mp hv with
                      | Exists.intro u (And.intro hu hvu) =>
                          exact Exists.intro u
                            (And.intro (List.mem_append_left _ (List.mem_append_left _ hu)) hvu)))
                  have hltLk : forall v, Membership.mem (lookArgs.flatMap Term.varList) v -> v.name < base :=
                    fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                      rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                        Term.varList_app]
                      exact List.mem_append_left _ (List.mem_append_right _ hv)))
                  have hltR : forall v, Membership.mem (rightArgs.flatMap Term.varList) v -> v.name < base :=
                    fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                      rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                      match List.mem_flatMap.mp hv with
                      | Exists.intro u (And.intro hu hvu) =>
                          exact Exists.intro u (And.intro (List.mem_append_right _ hu) hvu)))
                  have hndL := nodup_freshVarList sys.sym base leftArgs hsp2.1 hltL
                  have hndR := nodup_freshVarList sys.sym (base + leftArgs.length) rightArgs hsp1.2
                    (fun v hv => Nat.lt_of_lt_of_le (hltR v hv) (Nat.le_add_right _ _))
                  have hndLk := nodup_freshVarList sys.sym (base + leftArgs.length + rightArgs.length)
                    lookArgs hsp2.2 (fun v hv => Nat.lt_of_lt_of_le (hltLk v hv)
                      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                  have hdLLk := disjoint_freshVarList sys.sym
                    (off1 := base) (off2 := base + leftArgs.length + rightArgs.length)
                    (hoff := Nat.le_add_right _ _) hltL hltLk
                    (fun v hv hr => hdisj2.2.2 v hv v hr rfl)
                  have hdLR := disjoint_freshVarList sys.sym
                    (hoff := Nat.le_refl _) hltL hltR (fun v hv hr =>
                      hdisj1.2.2 v (List.mem_append_left _ hv) v hr rfl)
                  have hdRLk : forall x, Membership.mem xsR x -> Not (Membership.mem ysK x) :=
                    disjoint_freshVarList sys.sym (hoff := Nat.le_refl _)
                      (fun v hv => Nat.lt_of_lt_of_le (hltR v hv) (Nat.le_add_right _ _))
                      (fun v hv => Nat.lt_of_lt_of_le (hltLk v hv) (Nat.le_add_right _ _))
                      (fun v hv hr => hdisj1.2.2 v (List.mem_append_right _ hr) v hv rfl)
                  have hndAll : (xsL ++ xsR ++ ysK).Nodup := by
                    refine List.nodup_append.mpr (And.intro (List.nodup_append.mpr (And.intro hndL
                      (And.intro hndR (fun a ha b hb heq => by subst heq; exact hdLR a ha hb))))
                      (And.intro hndLk (fun a ha b hb heq => by
                        subst heq; cases List.mem_append.mp ha with
                        | inl haL => exact hdLLk a haL hb
                        | inr haR => exact hdRLk a haR hb)))
                  have hlenTop : (pL ++ [pK] ++ pR).length = sys.sym.rank a := by
                    simp only [List.length_append, List.length_singleton, pL, pR, list_map_length]
                    simp only [List.length_append, List.length_singleton] at ha; exact ha
                  have hmemPow : forall X, Membership.mem (pL ++ [pK] ++ pR) X ->
                      Membership.mem (satAllSubsets (properLhsSubterms sys)) X := fun X hX => by
                    simp only [List.mem_append, List.mem_singleton] at hX
                    cases hX with
                    | inl h12 =>
                        cases h12 with
                        | inl h1 => match List.mem_map.mp h1 with
                          | Exists.intro _ (And.intro _ heq) => subst heq; exact encChildSetTerm_mem_powerset sys _
                        | inr h2 => subst h2; exact encChildSetTerm_mem_powerset sys _
                    | inr h3 => match List.mem_map.mp h3 with
                      | Exists.intro _ (And.intro _ heq) => subst heq; exact encChildSetTerm_mem_powerset sys _
                  have hlenLk : pLk.length = sys.sym.rank lookRoot := by
                    rw [list_map_length]; exact hlook
                  have hmemPowLk : forall X, Membership.mem pLk X ->
                      Membership.mem (satAllSubsets (properLhsSubterms sys)) X := fun X hX => by
                    match List.mem_map.mp hX with
                    | Exists.intro _ (And.intro _ heq) => subst heq; exact encChildSetTerm_mem_powerset sys _
                  let newRoot : FlatSym Sigma P sys :=
                    { root := a, childPats := pL ++ [pK] ++ pR, childPats_len := hlenTop,
                      childPats_mem := hmemPow }
                  let newLook : FlatSym Sigma P sys :=
                    { root := lookRoot, childPats := pLk, childPats_len := hlenLk,
                      childPats_mem := hmemPowLk }
                  let env := (xsL ++ xsR ++ ysK).zip (pL ++ pR ++ pLk)
                  have henv : forall p, Membership.mem env p ->
                      Membership.mem (satAllSubsets (properLhsSubterms sys)) p.2 := fun p hp => by
                    have hm := (List.of_mem_zip hp).2
                    simp only [List.mem_append] at hm
                    cases hm with
                    | inl h12 => cases h12 with
                      | inl h1 => match List.mem_map.mp h1 with
                        | Exists.intro _ (And.intro _ heq) =>
                            rw [<- heq]; exact encChildSetTerm_mem_powerset sys _
                      | inr h2 => match List.mem_map.mp h2 with
                        | Exists.intro _ (And.intro _ heq) =>
                            rw [<- heq]; exact encChildSetTerm_mem_powerset sys _
                    | inr h3 => exact hmemPowLk p.2 h3
                  let rl' : AOTPSRule (flatOrdSym sys) P :=
                    { src := rl.src
                      lhs := RuleLHS.deep newRoot (xsL.map Term.var) newLook
                        (ysK.map Term.var) (xsR.map Term.var)
                      dst := rl.dst
                      rhs := encFlatRhs sys env henv rl.rhs }
                  have hrl'Mem : Membership.mem (flatSys sys).rules rl' := by
                    refine List.mem_flatMap.mpr (Exists.intro (Subtype.mk rl hrl)
                      (And.intro (List.mem_attach _ _) ?_))
                    dsimp only [flatRulesForRule]; split
                    . next a' args' heq => rw [hl] at heq; cases heq
                    . next a' la' b' lka' ra' heq =>
                        have hpair := hl.symm.trans heq
                        injection hpair with haeq hlaeq hbeq hlkaeq hraeq
                        subst haeq; subst hlaeq; subst hbeq; subst hlkaeq; subst hraeq
                        refine List.mem_flatMap.mpr (Exists.intro (Subtype.mk pL hpLMem)
                          (And.intro (List.mem_attach _ _) (List.mem_flatMap.mpr
                            (Exists.intro (Subtype.mk pR hpRMem) (And.intro (List.mem_attach _ _)
                              (List.mem_flatMap.mpr (Exists.intro (Subtype.mk pK hpKMem)
                                (And.intro (List.mem_attach _ _) (List.mem_map.mpr
                                  (Exists.intro (Subtype.mk pLk hpLkMem)
                                    (And.intro (List.mem_attach _ _) rfl)))))))))))
                  let binds := slotBindings sys base leftArgs sigma ++
                    slotBindings sys (base + leftArgs.length) rightArgs sigma ++
                    slotBindings sys (base + leftArgs.length + rightArgs.length) lookArgs sigma
                  let sigma' := envToSubst binds
                  have hbindsEq : binds = (xsL ++ xsR ++ ysK).zip
                      ((leftArgs ++ rightArgs ++ lookArgs).map (fun u => encFlatRawTerm sys (u.subst sigma))) := by
                    dsimp only [binds, slotBindings, xsL, xsR, ysK]
                    rw [List.map_append, List.map_append]
                    rw [List.zip_append (by
                      rw [List.length_append, List.length_append, list_map_length, list_map_length,
                        freshVarList_length, freshVarList_length])]
                    rw [List.zip_append (by rw [list_map_length, freshVarList_length])]
                  have hslotOrd : forall off' (us' : List (Term Sigma OVar)) (i : Nat)
                      (h1 : i < (freshVarList sys.sym off' us').length) (h2 : i < us'.length),
                      ((freshVarList sys.sym off' us')[i]'h1).order = termOrder sys.sym (us'[i]'h2) := by
                    intro off' us'; induction us' generalizing off' with
                    | nil => intro i h1; cases Nat.not_lt_zero i h1
                    | cons w ws ihw =>
                        intro i h1 h2; cases i with
                        | zero => dsimp only [freshVarList]; cases w <;> rfl
                        | succ i' => exact ihw (off' + 1) i' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                  have hlenAll : (xsL ++ xsR ++ ysK).length =
                      ((leftArgs ++ rightArgs ++ lookArgs).map
                        (fun u => encFlatRawTerm sys (u.subst sigma))).length := by
                    simp only [List.length_append, list_map_length, xsL, xsR, ysK, freshVarList_length]
                  have hsigAt : forall (i : Nat) (h1 : i < (xsL ++ xsR ++ ysK).length)
                      (h2 : i < (leftArgs ++ rightArgs ++ lookArgs).length),
                      sigma' ((xsL ++ xsR ++ ysK)[i]'h1) =
                        encFlatRawTerm sys (((leftArgs ++ rightArgs ++ lookArgs)[i]'h2).subst sigma) := by
                    intro i h1 h2
                    dsimp only [sigma']; rw [hbindsEq]
                    rw [envToSubst_zip_of_nodup (xsL ++ xsR ++ ysK) _ _ hndAll hlenAll i h1
                      (by rw [list_map_length]; exact h2) rfl, List.getElem_map]
                  have hsigL : forall (i : Nat) (h1 : i < xsL.length) (h2 : i < leftArgs.length),
                      sigma' (xsL[i]'h1) = encFlatRawTerm sys ((leftArgs[i]'h2).subst sigma) := by
                    intro i h1 h2
                    have h1m : i < (xsL ++ xsR).length :=
                      Nat.lt_of_lt_of_le h1 (by rw [List.length_append]; exact Nat.le_add_right _ _)
                    have hlenX1 : (xsL ++ xsR ++ ysK).length = (xsL ++ xsR).length + ysK.length :=
                      List.length_append
                    have h1' : i < (xsL ++ xsR ++ ysK).length :=
                      Nat.lt_of_lt_of_le h1m (by rw [hlenX1]; exact Nat.le_add_right _ _)
                    have h2m : i < (leftArgs ++ rightArgs).length :=
                      Nat.lt_of_lt_of_le h2 (by rw [List.length_append]; exact Nat.le_add_right _ _)
                    have hlenL1 : (leftArgs ++ rightArgs ++ lookArgs).length =
                        (leftArgs ++ rightArgs).length + lookArgs.length := List.length_append
                    have h2' : i < (leftArgs ++ rightArgs ++ lookArgs).length :=
                      Nat.lt_of_lt_of_le h2m (by rw [hlenL1]; exact Nat.le_add_right _ _)
                    have heq1 : (xsL ++ xsR ++ ysK)[i]'h1' = xsL[i]'h1 :=
                      (List.getElem_append_left h1m).trans (List.getElem_append_left h1)
                    have heq2 : (leftArgs ++ rightArgs ++ lookArgs)[i]'h2' = leftArgs[i]'h2 :=
                      (List.getElem_append_left h2m).trans (List.getElem_append_left h2)
                    rw [<- heq1, <- heq2]; exact hsigAt i h1' h2'
                  have hsigR : forall (i : Nat) (h1 : i < xsR.length) (h2 : i < rightArgs.length),
                      sigma' (xsR[i]'h1) = encFlatRawTerm sys ((rightArgs[i]'h2).subst sigma) := by
                    intro i h1 h2
                    have hlenL : xsL.length = leftArgs.length := freshVarList_length sys.sym base leftArgs
                    have hlenX : (xsL ++ xsR).length = xsL.length + xsR.length := List.length_append
                    have hlenX1 : (xsL ++ xsR ++ ysK).length = (xsL ++ xsR).length + ysK.length :=
                      List.length_append
                    have hlenLR0 : (leftArgs ++ rightArgs).length = leftArgs.length + rightArgs.length :=
                      List.length_append
                    have hlenL1 : (leftArgs ++ rightArgs ++ lookArgs).length =
                        (leftArgs ++ rightArgs).length + lookArgs.length := List.length_append
                    have h1m : leftArgs.length + i < (xsL ++ xsR).length := by
                      rw [hlenX, hlenL]; exact Nat.add_lt_add_left h1 leftArgs.length
                    have h1' : leftArgs.length + i < (xsL ++ xsR ++ ysK).length :=
                      Nat.lt_of_lt_of_le h1m (by rw [hlenX1]; exact Nat.le_add_right _ _)
                    have h2m : leftArgs.length + i < (leftArgs ++ rightArgs).length := by
                      rw [hlenLR0]; exact Nat.add_lt_add_left h2 leftArgs.length
                    have h2' : leftArgs.length + i < (leftArgs ++ rightArgs ++ lookArgs).length :=
                      Nat.lt_of_lt_of_le h2m (by rw [hlenL1]; exact Nat.le_add_right _ _)
                    have heq1 : (xsL ++ xsR ++ ysK)[leftArgs.length + i]'h1' = xsR[i]'h1 := by
                      refine (List.getElem_append_left h1m).trans ((List.getElem_append_right
                        (by rw [hlenL]; exact Nat.le_add_right _ _)).trans ?_)
                      congr 1; rw [hlenL]; exact Nat.add_sub_cancel_left _ _
                    have heq2 : (leftArgs ++ rightArgs ++ lookArgs)[leftArgs.length + i]'h2' = rightArgs[i]'h2 := by
                      refine (List.getElem_append_left h2m).trans ((List.getElem_append_right
                        (Nat.le_add_right _ _)).trans ?_)
                      congr 1; exact Nat.add_sub_cancel_left _ _
                    rw [<- heq1, <- heq2]; exact hsigAt (leftArgs.length + i) h1' h2'
                  have hsigLk : forall (i : Nat) (h1 : i < ysK.length) (h2 : i < lookArgs.length),
                      sigma' (ysK[i]'h1) = encFlatRawTerm sys ((lookArgs[i]'h2).subst sigma) := by
                    intro i h1 h2
                    have hlenLR : (xsL ++ xsR).length = (leftArgs ++ rightArgs).length := by
                      simp only [List.length_append, xsL, xsR, freshVarList_length]
                    have hlenX1 : (xsL ++ xsR ++ ysK).length = (xsL ++ xsR).length + ysK.length :=
                      List.length_append
                    have hlenL1 : (leftArgs ++ rightArgs ++ lookArgs).length =
                        (leftArgs ++ rightArgs).length + lookArgs.length := List.length_append
                    have h1' : (leftArgs ++ rightArgs).length + i < (xsL ++ xsR ++ ysK).length := by
                      rw [hlenX1, hlenLR]
                      exact Nat.add_lt_add_left h1 (leftArgs ++ rightArgs).length
                    have h2' : (leftArgs ++ rightArgs).length + i < (leftArgs ++ rightArgs ++ lookArgs).length := by
                      rw [hlenL1]
                      exact Nat.add_lt_add_left h2 (leftArgs ++ rightArgs).length
                    have heq1 : (xsL ++ xsR ++ ysK)[(leftArgs ++ rightArgs).length + i]'h1' = ysK[i]'h1 := by
                      refine (List.getElem_append_right (by rw [hlenLR]; exact Nat.le_add_right _ _)).trans ?_
                      congr 1; rw [hlenLR]; exact Nat.add_sub_cancel_left _ _
                    have heq2 : (leftArgs ++ rightArgs ++ lookArgs)[(leftArgs ++ rightArgs).length + i]'h2' =
                        lookArgs[i]'h2 := by
                      refine (List.getElem_append_right (Nat.le_add_right _ _)).trans ?_
                      congr 1; exact Nat.add_sub_cancel_left _ _
                    rw [<- heq1, <- heq2]; exact hsigAt ((leftArgs ++ rightArgs).length + i) h1' h2'
                  have hgs' : GroundSubstOn (flatOrdSym sys) rl'.lhs.toTerm.hasVar sigma' := by
                    intro x hx
                    dsimp only [rl', RuleLHS.toTerm] at hx
                    rw [Term.hasVar, Term.varList_app] at hx
                    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                      Term.varList_app, flatMap_varList_map_var, List.mem_append] at hx
                    cases hx with
                    | inl h12 => cases h12 with
                      | inl hL =>
                          match List.mem_iff_getElem.mp hL with
                          | Exists.intro i (Exists.intro hi heq) =>
                              have hi2 : i < leftArgs.length := by
                                rw [<- freshVarList_length sys.sym base leftArgs]; exact hi
                              have hpr := encFlatRawTerm_subst_props sys
                                (hsubIn _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hi2)))).2.1
                                (hsubIn _ (List.mem_append_left _
                                  (List.mem_append_left _ (List.getElem_mem hi2)))).2.2.2
                              rw [<- heq, hsigL i hi hi2, hslotOrd base leftArgs i hi hi2]; exact hpr
                      | inr hLk =>
                          match List.mem_iff_getElem.mp hLk with
                          | Exists.intro i (Exists.intro hi heq) =>
                              have hi2 : i < lookArgs.length := by
                                rw [<- freshVarList_length sys.sym (base + leftArgs.length + rightArgs.length) lookArgs]
                                exact hi
                              have hpr := encFlatRawTerm_subst_props sys
                                (hsubLkIn _ (List.getElem_mem hi2)).2.1
                                (hsubLkIn _ (List.getElem_mem hi2)).2.2.2
                              rw [<- heq, hsigLk i hi hi2,
                                hslotOrd (base + leftArgs.length + rightArgs.length) lookArgs i hi hi2]
                              exact hpr
                    | inr hR =>
                        match List.mem_iff_getElem.mp hR with
                        | Exists.intro i (Exists.intro hi heq) =>
                            have hi2 : i < rightArgs.length := by
                              rw [<- freshVarList_length sys.sym (base + leftArgs.length) rightArgs]; exact hi
                            have hpr := encFlatRawTerm_subst_props sys
                              (hsubIn _ (List.mem_append_right _ (List.getElem_mem hi2))).2.1
                              (hsubIn _ (List.mem_append_right _ (List.getElem_mem hi2))).2.2.2
                            rw [<- heq, hsigR i hi hi2, hslotOrd (base + leftArgs.length) rightArgs i hi hi2]
                            exact hpr
                  have hterm' : (encFlatCfg sys c).2.term = rl'.lhs.toTerm.subst sigma' := by
                    dsimp only [encFlatCfg, encFlatTree]
                    have hc2t : c.2.term = Term.app a ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map
                        (Term.subst sigma)) := by
                      rw [hterm, hl, RuleLHS.toTerm, Term.subst_app]
                    rw [hc2t]
                    have hlenSub : ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map
                        (Term.subst sigma)).length = sys.sym.rank a := by
                      rw [list_map_length]; exact ha
                    have hlenLkSub : (lookArgs.map (Term.subst sigma)).length = sys.sym.rank lookRoot := by
                      rw [list_map_length]; exact hlook
                    simp only [encFlatRawTerm]; rw [dite_eq_left hlenSub]
                    dsimp only [rl', RuleLHS.toTerm]; rw [Term.subst_app]
                    refine congr (congrArg Term.app (by
                      refine FlatSym.ext rfl ?_
                      dsimp only [encFlatRootSym, newRoot]
                      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, pL, pK, pR]
                      rfl)) ?_
                    simp only [List.map_append, List.map_cons, List.map_nil, Term.subst_app]
                    have hL : List.map (encFlatRawTerm sys) (leftArgs.map (Term.subst sigma)) =
                        (xsL.map Term.var).map (Term.subst sigma') := by
                      rw [List.map_map]
                      exact (subst_map_var_eq_slots sys base leftArgs sigma sigma' hsigL).symm
                    have hR : List.map (encFlatRawTerm sys) (rightArgs.map (Term.subst sigma)) =
                        (xsR.map Term.var).map (Term.subst sigma') := by
                      rw [List.map_map]
                      exact (subst_map_var_eq_slots sys (base + leftArgs.length) rightArgs sigma sigma' hsigR).symm
                    have hmidEq : encFlatRawTerm sys
                        (Term.app lookRoot (lookArgs.map (Term.subst sigma))) =
                        Term.app newLook (List.map (Term.subst sigma') (List.map Term.var ysK)) := by
                      simp only [encFlatRawTerm]; rw [dite_eq_left hlenLkSub, List.map_map]
                      exact congr (congrArg Term.app (FlatSym.ext rfl List.map_map))
                        (subst_map_var_eq_slots sys (base + leftArgs.length + rightArgs.length)
                          lookArgs sigma sigma' hsigLk).symm
                    rw [hL, hR, hmidEq]
                  have huEq : (encFlatRhs sys env henv rl.rhs).subst sigma' = (encFlatTree sys u).term := by
                    dsimp only [encFlatTree]; rw [huTerm]
                    refine encFlatRhs_subst_eq_encFlatRawTerm sys env henv sigma sigma' rl.rhs hwf.2.1
                      ?_ (hgs.mono (fun x hx => hwf.2.2.2.1 x hx)) ?_
                    . intro x hx
                      match deep_rhs_var_slot sys hwf hl hx with
                      | Exists.intro i (Exists.intro hi (Exists.intro hfi (And.intro heq hfx))) =>
                          have hlenZip : (xsL ++ xsR ++ ysK).length = (pL ++ pR ++ pLk).length := by
                            simp only [List.length_append, list_map_length, xsL, xsR, ysK, pL, pR, pLk,
                              freshVarList_length]
                          have hpi : i < (pL ++ pR ++ pLk).length := by rw [<- hlenZip]; exact hfi
                          rw [mpEnvLookup_zip_of_nodup (xsL ++ xsR ++ ysK) (pL ++ pR ++ pLk) x hndAll hlenZip
                            i hfi hpi hfx]
                          have hpEq : (pL ++ pR ++ pLk)[i]'hpi =
                              ((leftArgs ++ rightArgs ++ lookArgs).map
                                (fun w => encChildSetTerm sys (w.subst sigma)))[i]'(by
                                  rw [list_map_length]; exact hi) := by
                            simp only [List.map_append]; rfl
                          rw [hpEq, List.getElem_map, heq, Term.subst_var]
                    . intro x hx
                      match deep_rhs_var_slot sys hwf hl hx with
                      | Exists.intro i (Exists.intro hi (Exists.intro hfi (And.intro heq hfx))) =>
                          have hsig := hsigAt i hfi hi
                          rw [hfx] at hsig; rw [hsig, heq, Term.subst_var]
                  refine Exists.intro rl' (And.intro hrl'Mem (And.intro hsrc
                    (Exists.intro sigma' (And.intro hgs' (And.intro hterm'
                      (Exists.intro (encFlatTree sys u) (And.intro huEq.symm ?_)))))))
                  rw [hU, List.map_map]; rfl

/-- Helper: match a pattern list `us` against ground child trees `ts` using `matchPattern`
    when every `u in us` belongs to `encChildSetTerm sys t.term`. -/
private theorem combine_substs_from_encChildSets {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) :
    forall (us : List (Term Sigma OVar)) (ts : List (GTree sys.sym)),
      PairwiseDisjointVars us ->
      (forall u, Membership.mem us u -> u.WellArity sys.sym.rank /\ IsLinearTerm u) ->
      ListRel (fun u (t : GTree sys.sym) => Membership.mem (encChildSetTerm sys t.term) u) us ts ->
      Exists (fun sigma : Subst Sigma OVar =>
        GroundSubstOn sys.sym (fun x => Exists (fun u => Membership.mem us u /\ u.hasVar x)) sigma /\
        ts.map GTree.term = us.map (Term.subst sigma))
  | [], [], _, _, .nil =>
      Exists.intro Term.var (And.intro
        (fun _ h => match h with | Exists.intro _ hm => False.elim (List.not_mem_nil hm.1)) rfl)
  | u :: us, t :: ts, hpd, hwf, .cons hhd htl => by
      have hm := (List.mem_filter.mp hhd).2
      cases hpat : matchPattern sys.sym u t.term with
      | none => rw [hpat] at hm; cases hm
      | some env =>
          have huwf := hwf u (List.mem_cons_self ..)
          have hmSound := matchPattern_sound sys.sym u t.term env huwf.1 huwf.2 t.wellArity t.ground hpat
          have hgOn := (matchPattern_groundSubstOn sys.sym huwf.1 huwf.2 t.wellArity t.ground hpat).1
          match combine_substs_from_encChildSets sys us ts hpd.2
              (fun w hw => hwf w (List.mem_cons_of_mem u hw)) htl with
          | Exists.intro sigma2 (And.intro hg2 hmap2) =>
              let sigma : Subst Sigma OVar := fun x =>
                if u.varList.contains x then envToSubst env x else sigma2 x
              have huAgree : forall x, u.hasVar x -> sigma x = envToSubst env x := fun x hx => by
                dsimp only [sigma]; rw [List.contains_iff_mem.mpr hx]; rfl
              have husAgree : forall w, Membership.mem us w -> forall x, w.hasVar x ->
                  sigma x = sigma2 x := fun w hw x hxw => by
                have hnot : Not (u.hasVar x) := fun hxu =>
                  hpd.1 x hxu (Exists.intro w (And.intro hw hxw))
                cases hc : u.varList.contains x with
                | false => dsimp only [sigma]; rw [hc]; rfl
                | true => exact False.elim (hnot (List.contains_iff_mem.mp hc))
              refine Exists.intro sigma (And.intro ?_ ?_)
              . intro x hx
                match hx with
                | Exists.intro w (And.intro hw hxw) =>
                    cases List.mem_cons.mp hw with
                    | inl heq =>
                        subst heq; rw [huAgree x hxw]; exact hgOn x hxw
                    | inr htail =>
                        rw [husAgree w htail x hxw]
                        exact hg2 x (Exists.intro w (And.intro htail hxw))
              . rw [List.map_cons, List.map_cons]
                refine congr (congrArg List.cons ?_) ?_
                . rw [hmSound.2.2]
                  exact term_subst_eq_of_agree u (fun x hx => (huAgree x hx).symm)
                . rw [hmap2]
                  exact List.map_congr_left (fun w hw =>
                    term_subst_eq_of_agree w (fun x hx => (husAgree w hw x hx).symm))

/-- Helper: extract list of `GTree`s from `Term.app a cs` in a `GTree`. -/
private theorem gtree_app_children {Sigma : Type} {sym : OrdSym Sigma}
    {t : GTree sym} {a : Sigma} {cs : List (Term Sigma OVar)} (ht : t.term = .app a cs) :
    Exists (fun gs : List (GTree sym) => gs.length = sym.rank a /\ gs.map GTree.term = cs) := by
  have hwa := t.wellArity; rw [ht] at hwa
  cases hwa with
  | app hlen hsub =>
      have hg : forall u, Membership.mem cs u -> Exists (fun g : GTree sym => g.term = u) := by
        intro u hu
        have hgu : u.Ground := by
          have hg0 := t.ground; unfold Term.Ground at hg0
          rw [ht, Term.varList_app, List.flatMap_eq_nil_iff] at hg0; exact hg0 u hu
        exact Exists.intro { term := u, wellArity := hsub u hu, ground := hgu } rfl
      match exists_witnessList hg with
      | Exists.intro gs hgs =>
          have hmap := map_term_of_listRel hgs
          exact Exists.intro gs (And.intro (by rw [<- list_map_length GTree.term gs, hmap, hlen]) hmap)

/-- Helper: list element equality from `ListRel Membership.mem` when `Xs` is a `map` of `encChildSetTerm`. -/
private theorem listRel_flatCands_mem_encChildSet {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) :
    forall (us : List (Term Sigma OVar)) (ts : List (GTree sys.sym)),
      ListRel Membership.mem (us.map (flatCandsFor sys)) (ts.map (fun g => encChildSetTerm sys g.term)) ->
      ListRel (fun u (t : GTree sys.sym) => Membership.mem (encChildSetTerm sys t.term) u) us ts
  | [], [], _ => ListRel.nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | u :: us, t :: ts, hrel => by
      cases hrel with
      | cons hu hrest =>
          exact ListRel.cons ((mem_flatCandsFor_iff sys u _).mp hu).2
            (listRel_flatCands_mem_encChildSet sys us ts hrest)

/-- Helper: extracting `sigma' (freshVarList ...)[i] = encFlatRawTerm sys ts[i].term` from `Term.app` match. -/
private theorem match_freshVarList_subst {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) (off : Nat) (us : List (Term Sigma OVar))
    (sigma' : Subst (FlatSym Sigma P sys) OVar) (ts : List (GTree sys.sym))
    (heq : ts.map (fun g => encFlatRawTerm sys g.term) =
      ((freshVarList sys.sym off us).map (Term.var (F := FlatSym Sigma P sys))).map (Term.subst sigma')) :
    forall (i : Nat) (hf : i < (freshVarList sys.sym off us).length) (ht : i < ts.length),
      sigma' ((freshVarList sys.sym off us)[i]'hf) = encFlatRawTerm sys ((ts[i]'ht).term) := by
  intro i hf ht
  have hget := congrArg (fun l => l[i]?) heq
  have h1 : i < (ts.map (fun g => encFlatRawTerm sys g.term)).length := by
    rw [list_map_length]; exact ht
  have h2 : i < (((freshVarList sys.sym off us).map
      (Term.var (F := FlatSym Sigma P sys))).map (Term.subst sigma')).length := by
    rw [list_map_length, list_map_length]; exact hf
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_map, List.getElem_map,
    List.getElem_map, Term.subst_var] at hget
  exact (Option.some.inj hget).symm

/-- Backward one-step simulation (`Theorem 16`): every step of `flatSys sys` from
    `encFlatCfg sys c` to `U'` comes from a real step `StepCfg sys c U` with
    `U' = U.map (encFlatCfg sys)`. -/
theorem thm16_step_bwd {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {c : AOTPSConfig sys.sym P} {U' : List (AOTPSConfig (flatOrdSym sys) P)}
    (hstep : StepCfg (flatSys sys) (encFlatCfg sys c) U') :
    Exists (fun U : List (AOTPSConfig sys.sym P) =>
      StepCfg sys c U /\ U' = U.map (encFlatCfg sys)) := by
  match hstep with
  | Exists.intro rl' (And.intro hrl' (And.intro hsrc
      (Exists.intro sigma' (And.intro hgs' (And.intro hterm'
        (Exists.intro u' (And.intro hu'Term hU'))))))) =>
      match List.mem_flatMap.mp hrl' with
      | Exists.intro pr (And.intro _ hmemRl) =>
          let rl := pr.1
          have hrl : Membership.mem sys.rules rl := pr.2
          have hwf := sys.rules_wf rl hrl
          let base := freshVarBase rl
          dsimp only [flatRulesForRule] at hmemRl
          split at hmemRl
          . next a args hl =>
              match List.mem_map.mp hmemRl with
              | Exists.intro prX (And.intro hprX hrlEq) =>
                  subst hrlEq
                  dsimp only [encFlatCfg, encFlatTree, RuleLHS.toTerm] at hterm'
                  match GTree.cases_app c.2 with
                  | Exists.intro a0 (Exists.intro ts0 (Exists.intro hlen0 ht0Eq)) =>
                      have hc2t : c.2.term = .app a0 (ts0.map GTree.term) := by rw [ht0Eq]; rfl
                      rw [hc2t] at hterm'
                      have hlenSub0 : (ts0.map GTree.term).length = sys.sym.rank a0 := by
                        rw [list_map_length]; exact hlen0
                      simp only [encFlatRawTerm] at hterm'
                      rw [dite_eq_left hlenSub0, Term.subst_app] at hterm'
                      injection hterm' with hsymEq hargsEq
                      rw [List.map_map (g := encFlatRawTerm sys) (f := GTree.term)] at hargsEq
                      have haEq : a0 = a := congrArg FlatSym.root hsymEq
                      subst a0
                      have hcpEq : prX.1 = ts0.map (fun g => encChildSetTerm sys g.term) := by
                        have h1 := (congrArg FlatSym.childPats hsymEq).symm
                        dsimp only [encFlatRootSym] at h1
                        rw [List.map_map] at h1; exact h1
                      have hrelC : ListRel Membership.mem (args.map (flatCandsFor sys))
                          (ts0.map (fun g => encChildSetTerm sys g.term)) := by
                        rw [<- hcpEq]; exact (mem_listProd_iff _ _).mp prX.2
                      have hrelSub := listRel_flatCands_mem_encChildSet sys args ts0 hrelC
                      have hpd : PairwiseDisjointVars args := by
                        have hlin := hwf.2.2.1; unfold IsLinearTerm at hlin
                        rw [hl, RuleLHS.toTerm, Term.varList_app] at hlin
                        exact nodup_flatMap_varList_pairwiseDisjointVars args hlin
                      have hargsWf : forall w, Membership.mem args w ->
                          w.WellArity sys.sym.rank /\ IsLinearTerm w := by
                        intro w hw
                        have hwa := hwf.1; rw [hl, RuleLHS.toTerm] at hwa
                        cases hwa with | app _ hsubA =>
                        exact And.intro (hsubA w hw) (isLinearTerm_of_subterm hwf.2.2.1 (by
                          rw [hl, RuleLHS.toTerm]
                          exact (strictSubterm_app_iff.mpr (Exists.intro w (And.intro hw (Subterm.refl w)))).toSubterm))
                      match combine_substs_from_encChildSets sys args ts0 hpd hargsWf hrelSub with
                      | Exists.intro sigma (And.intro hgs0 hmap0) =>
                          have hgs : GroundSubstOn sys.sym rl.lhs.toTerm.hasVar sigma :=
                            hgs0.mono (fun x hx => by
                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
                              exact hx)
                          have htermOrig : c.2.term = rl.lhs.toTerm.subst sigma := by
                            rw [hc2t, hl, RuleLHS.toTerm, Term.subst_app, hmap0]
                          have huWa := Term.subst_wellArity hwf.2.1 (fun x hx => (hgs x (hwf.2.2.2.1 x hx)).1)
                          have huG := Term.ground_subst (fun x hx => (hgs x (hwf.2.2.2.1 x hx)).2.2)
                          let u : GTree sys.sym :=
                            { term := rl.rhs.subst sigma, wellArity := huWa, ground := huG }
                          let xs := freshVarList sys.sym base args
                          have hndXs : xs.Nodup := by
                            refine nodup_freshVarList sys.sym base args ?_ (fun v hv =>
                              var_name_lt_freshVarBase rl v (Or.inl (by
                                rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]; exact hv)))
                            have hl0 := hwf.2.2.1; unfold IsLinearTerm at hl0
                            rw [hl, RuleLHS.toTerm, Term.varList_app] at hl0; exact hl0
                          have hxsLen : xs.length = args.length := freshVarList_length sys.sym base args
                          have hsigSlot := match_freshVarList_subst sys base args sigma' ts0 hargsEq
                          have htsEqArgs : forall (i : Nat) (h1 : i < ts0.length) (h2 : i < args.length),
                              (ts0[i]'h1).term = (args[i]'h2).subst sigma := fun i h1 h2 => by
                            have h1' : i < (ts0.map GTree.term).length := by rw [list_map_length]; exact h1
                            have h2' : i < (args.map (Term.subst sigma)).length := by rw [list_map_length]; exact h2
                            have hget := congrArg (fun l => l[i]?) hmap0
                            rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2',
                              List.getElem_map, List.getElem_map] at hget
                            exact Option.some.inj hget
                          have hu'Eq : u' = encFlatTree sys u := by
                            apply GTree.ext; rw [hu'Term]
                            dsimp only [encFlatTree, u]
                            refine encFlatRhs_subst_eq_encFlatRawTerm sys _ _ sigma sigma' rl.rhs hwf.2.1
                              ?_ (hgs.mono (fun x hx => hwf.2.2.2.1 x hx)) ?_
                            . intro x hx
                              have hxl : rl.lhs.toTerm.hasVar x := hwf.2.2.2.1 x hx
                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxl
                              have harg := hwf.2.2.2.2.2; rw [hl] at harg
                              match exists_var_slot_of_hasVar rl.rhs args x harg hx hxl with
                              | Exists.intro i (Exists.intro hi heq) =>
                                  have hfi : i < xs.length := by rw [hxsLen]; exact hi
                                  have hXi : i < prX.1.length := by
                                    rw [hcpEq, list_map_length, <- hrelSub.length_eq]; exact hi
                                  have hfx := freshVarList_getElem_of_var sys.sym base args i hi hfi x heq
                                  have hlenZip : xs.length = prX.1.length := by
                                    rw [hxsLen, hcpEq, list_map_length]
                                    exact hrelSub.length_eq
                                  rw [mpEnvLookup_zip_of_nodup xs prX.1 x hndXs hlenZip i hfi hXi hfx]
                                  have hti : i < ts0.length := by rw [<- hrelSub.length_eq]; exact hi
                                  have hcpAt : prX.1[i]'hXi = encChildSetTerm sys (ts0[i]'hti).term := by
                                    have hget := congrArg (fun l => l[i]?) hcpEq
                                    have hm1 : i < (ts0.map (fun g => encChildSetTerm sys g.term)).length := by
                                      rw [list_map_length]; exact hti
                                    rw [List.getElem?_eq_getElem hXi, List.getElem?_eq_getElem hm1,
                                      List.getElem_map] at hget
                                    exact Option.some.inj hget
                                  rw [hcpAt, htsEqArgs i hti hi, heq, Term.subst_var]
                            . intro x hx
                              have hxl : rl.lhs.toTerm.hasVar x := hwf.2.2.2.1 x hx
                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxl
                              have harg := hwf.2.2.2.2.2; rw [hl] at harg
                              match exists_var_slot_of_hasVar rl.rhs args x harg hx hxl with
                              | Exists.intro i (Exists.intro hi heq) =>
                                  have hfi : i < xs.length := by rw [hxsLen]; exact hi
                                  have hti : i < ts0.length := by rw [<- hrelSub.length_eq]; exact hi
                                  have hfx := freshVarList_getElem_of_var sys.sym base args i hi hfi x heq
                                  have h1 := hsigSlot i hfi hti
                                  rw [hfx] at h1; rw [h1, htsEqArgs i hti hi, heq, Term.subst_var]
                          refine Exists.intro (rl.dst.map (fun q => (q, u))) (And.intro ?_ ?_)
                          . exact Exists.intro rl (And.intro hrl (And.intro hsrc
                              (Exists.intro sigma (And.intro hgs (And.intro htermOrig
                                (Exists.intro u (And.intro rfl rfl)))))))
                          . rw [hU', hu'Eq, List.map_map]; rfl
          . next a leftArgs lookRoot lookArgs rightArgs hl =>
              match List.mem_flatMap.mp hmemRl with
              | Exists.intro pL (And.intro _ h1) =>
                  match List.mem_flatMap.mp h1 with
                  | Exists.intro pR (And.intro _ h2) =>
                      match List.mem_flatMap.mp h2 with
                      | Exists.intro pK (And.intro _ h3) =>
                          match List.mem_map.mp h3 with
                          | Exists.intro pLk (And.intro _ hrlEq) =>
                              subst hrlEq
                              dsimp only [encFlatCfg, encFlatTree, RuleLHS.toTerm] at hterm'
                              match GTree.cases_app c.2 with
                              | Exists.intro a0 (Exists.intro ts0 (Exists.intro hlen0 ht0Eq)) =>
                                  have hc2t : c.2.term = .app a0 (ts0.map GTree.term) := by rw [ht0Eq]; rfl
                                  rw [hc2t] at hterm'
                                  have hlenSub0 : (ts0.map GTree.term).length = sys.sym.rank a0 := by
                                    rw [list_map_length]; exact hlen0
                                  simp only [encFlatRawTerm] at hterm'
                                  rw [dite_eq_left hlenSub0, Term.subst_app] at hterm'
                                  injection hterm' with hsymEq hargsEq
                                  rw [List.map_map (g := encFlatRawTerm sys) (f := GTree.term)] at hargsEq
                                  have haEq : a0 = a := congrArg FlatSym.root hsymEq
                                  subst a0
                                  have hcpEq : pL.1 ++ [pK.1] ++ pR.1 =
                                      ts0.map (fun g => encChildSetTerm sys g.term) := by
                                    have h1' := (congrArg FlatSym.childPats hsymEq).symm
                                    dsimp only [encFlatRootSym] at h1'
                                    rw [List.map_map] at h1'; exact h1'
                                  have hrelL0 := (mem_listProd_iff _ _).mp pL.2
                                  have hrelR0 := (mem_listProd_iff _ _).mp pR.2
                                  have hlenPL : pL.1.length = leftArgs.length :=
                                    (ListRel.length_eq hrelL0).symm.trans (list_map_length _ leftArgs)
                                  have hlenPR : pR.1.length = rightArgs.length :=
                                    (ListRel.length_eq hrelR0).symm.trans (list_map_length _ rightArgs)
                                  have hlenTs0 : ts0.length = leftArgs.length + 1 + rightArgs.length := by
                                    have hlcp := congrArg List.length hcpEq
                                    simp only [List.length_append, List.length_singleton, list_map_length] at hlcp
                                    rw [<- hlenPL, <- hlenPR, hlcp]
                                  have hmidIdx : leftArgs.length < ts0.length := by
                                    rw [hlenTs0, Nat.add_assoc]
                                    exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.zero_lt_succ 0) _)
                                  let tsL := ts0.take leftArgs.length
                                  let tMid := ts0[leftArgs.length]'hmidIdx
                                  let tsR := ts0.drop (leftArgs.length + 1)
                                  have hts0Split : ts0 = tsL ++ [tMid] ++ tsR := by
                                    have h1' := (List.take_append_drop leftArgs.length ts0).symm
                                    have h2' := List.drop_eq_getElem_cons hmidIdx
                                    calc ts0 = ts0.take leftArgs.length ++ ts0.drop leftArgs.length := h1'
                                      _ = ts0.take leftArgs.length ++
                                            (ts0[leftArgs.length]'hmidIdx :: ts0.drop (leftArgs.length + 1)) := by
                                          rw [h2']
                                      _ = tsL ++ [tMid] ++ tsR := by
                                          dsimp only [tsL, tMid, tsR]
                                          simp only [List.singleton_append, List.append_assoc]
                                  have hlenTsL : tsL.length = leftArgs.length := by
                                    dsimp only [tsL]; rw [List.length_take]
                                    exact Nat.min_eq_left (Nat.le_of_lt hmidIdx)
                                  have hlenTsR : tsR.length = rightArgs.length := by
                                    dsimp only [tsR]; rw [List.length_drop, hlenTs0]
                                    exact Nat.add_sub_cancel_left _ _
                                  have hcpL : pL.1 = tsL.map (fun g => encChildSetTerm sys g.term) := by
                                    have h1' := congrArg (List.take leftArgs.length) hcpEq
                                    rw [List.append_assoc, List.take_left' hlenPL] at h1'
                                    rw [hts0Split, List.append_assoc, List.map_append,
                                      List.take_left' (by rw [list_map_length]; exact hlenTsL)] at h1'
                                    exact h1'
                                  have hcpR : pR.1 = tsR.map (fun g => encChildSetTerm sys g.term) := by
                                    have h1' := congrArg (List.drop (leftArgs.length + 1)) hcpEq
                                    rw [List.drop_left' (by
                                      simp only [List.length_append, List.length_singleton, hlenPL])] at h1'
                                    rw [hts0Split, List.map_append, List.map_append, List.map_cons, List.map_nil,
                                      List.drop_left' (by
                                        simp only [List.length_append, List.length_singleton, list_map_length,
                                          hlenTsL])] at h1'
                                    exact h1'
                                  simp only [List.map_append, List.map_cons, List.map_nil, Term.subst_app] at hargsEq
                                  have hsplitEq : ts0.map (Function.comp (encFlatRawTerm sys) GTree.term) =
                                      tsL.map (Function.comp (encFlatRawTerm sys) GTree.term) ++
                                        (encFlatRawTerm sys tMid.term ::
                                          tsR.map (Function.comp (encFlatRawTerm sys) GTree.term)) := by
                                    refine Eq.trans
                                      (congrArg (List.map (Function.comp (encFlatRawTerm sys) GTree.term))
                                        hts0Split) ?_
                                    simp only [List.map_append, List.map_cons,
                                      List.append_assoc, List.singleton_append]
                                    rfl
                                  rw [hsplitEq] at hargsEq
                                  have hargsL : tsL.map (Function.comp (encFlatRawTerm sys) GTree.term) =
                                      ((freshVarList sys.sym base leftArgs).map
                                        (Term.var (F := FlatSym Sigma P sys))).map (Term.subst sigma') := by
                                    have h1' := congrArg (List.take leftArgs.length) hargsEq
                                    rw [List.append_assoc, List.take_left' (by rw [list_map_length]; exact hlenTsL),
                                      List.take_left' (by
                                        rw [list_map_length, list_map_length, freshVarList_length])] at h1'
                                    exact h1'
                                  have hdrop := congrArg (List.drop leftArgs.length) hargsEq
                                  rw [List.append_assoc, List.singleton_append,
                                    List.drop_left' (by rw [list_map_length]; exact hlenTsL),
                                    List.drop_left' (by
                                      rw [list_map_length, list_map_length, freshVarList_length])] at hdrop
                                  injection hdrop with hmidTermEq hargsR
                                  match GTree.cases_app tMid with
                                  | Exists.intro b0 (Exists.intro tsLk (Exists.intro hlenLk0 htMidEq)) =>
                                      have htMidTerm : tMid.term = .app b0 (tsLk.map GTree.term) := by
                                        rw [htMidEq]; rfl
                                      rw [htMidTerm] at hmidTermEq
                                      have hlenSubLk : (tsLk.map GTree.term).length = sys.sym.rank b0 := by
                                        rw [list_map_length]; exact hlenLk0
                                      simp only [encFlatRawTerm] at hmidTermEq
                                      rw [dite_eq_left hlenSubLk] at hmidTermEq
                                      injection hmidTermEq with hsymLkEq hargsLk
                                      rw [List.map_map (g := encFlatRawTerm sys) (f := GTree.term)] at hargsLk
                                      have hbEq : b0 = lookRoot := congrArg FlatSym.root hsymLkEq
                                      subst b0
                                      have hcpLkEq : pLk.1 = tsLk.map (fun g => encChildSetTerm sys g.term) := by
                                        have h1' := (congrArg FlatSym.childPats hsymLkEq).symm
                                        dsimp only [encFlatRootSym] at h1'
                                        rw [List.map_map] at h1'; exact h1'
                                      have hrelL := listRel_flatCands_mem_encChildSet sys leftArgs tsL
                                        (by rw [<- hcpL]; exact hrelL0)
                                      have hrelR := listRel_flatCands_mem_encChildSet sys rightArgs tsR
                                        (by rw [<- hcpR]; exact hrelR0)
                                      have hrelLk := listRel_flatCands_mem_encChildSet sys lookArgs tsLk
                                        (by rw [<- hcpLkEq]; exact (mem_listProd_iff _ _).mp pLk.2)
                                      have hwa0 := hwf.1; rw [hl, RuleLHS.toTerm] at hwa0
                                      cases hwa0 with | app _ hsubA =>
                                      cases hsubA (.app lookRoot lookArgs)
                                        (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))) with
                                      | app _ hsubLk =>
                                      have hlin0 : (leftArgs.flatMap Term.varList ++ lookArgs.flatMap Term.varList ++
                                          rightArgs.flatMap Term.varList).Nodup := by
                                        have hl0 := hwf.2.2.1; unfold IsLinearTerm at hl0
                                        rw [hl, RuleLHS.toTerm, Term.varList_app] at hl0
                                        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                                          List.append_nil, Term.varList_app] at hl0
                                        exact hl0
                                      have hsp1 := nodup_append_left_right hlin0
                                      have hsp2 := nodup_append_left_right hsp1.1
                                      have hdisj1 := List.nodup_append.mp hlin0
                                      have hdisj2 := List.nodup_append.mp hsp1.1
                                      have hpdAll : PairwiseDisjointVars (leftArgs ++ rightArgs ++ lookArgs) := by
                                        refine nodup_flatMap_varList_pairwiseDisjointVars _ ?_
                                        simp only [List.flatMap_append]
                                        refine List.nodup_append.mpr (And.intro (List.nodup_append.mpr
                                          (And.intro hsp2.1 (And.intro hsp1.2 (fun a ha b hb heq => by
                                            subst heq; exact hdisj1.2.2 a (List.mem_append_left _ ha) a hb rfl))))
                                          (And.intro hsp2.2 (fun a ha b hb heq => by
                                            subst heq; cases List.mem_append.mp ha with
                                            | inl haL => exact hdisj2.2.2 a haL a hb rfl
                                            | inr haR => exact hdisj1.2.2 a (List.mem_append_right _ hb) a haR rfl)))
                                      have hwfAll : forall w, Membership.mem (leftArgs ++ rightArgs ++ lookArgs) w ->
                                          w.WellArity sys.sym.rank /\ IsLinearTerm w := fun w hw => by
                                        cases List.mem_append.mp hw with
                                        | inl hLR =>
                                            have hm : Membership.mem (leftArgs ++ [.app lookRoot lookArgs] ++ rightArgs)
                                                w :=
                                              match List.mem_append.mp hLR with
                                              | Or.inl hL => List.mem_append_left _ (List.mem_append_left _ hL)
                                              | Or.inr hR => List.mem_append_right _ hR
                                            exact And.intro (hsubA w hm) (isLinearTerm_of_subterm hwf.2.2.1 (by
                                              rw [hl, RuleLHS.toTerm]
                                              exact (strictSubterm_app_iff.mpr
                                                (Exists.intro w (And.intro hm (Subterm.refl w)))).toSubterm))
                                        | inr hLk =>
                                            have hmid : StrictSubterm
                                                (.app a (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs))
                                                (Term.app lookRoot lookArgs) :=
                                              strictSubterm_app_iff.mpr (Exists.intro (Term.app lookRoot lookArgs)
                                                (And.intro (List.mem_append_left _
                                                  (List.mem_append_right _ (List.mem_cons_self ..)))
                                                  (Subterm.refl _)))
                                            have hsubV : Subterm
                                                (.app a (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs)) w :=
                                              Subterm.trans hmid.toSubterm
                                                (strictSubterm_app_iff.mpr (Exists.intro w
                                                  (And.intro hLk (Subterm.refl w)))).toSubterm
                                            exact And.intro (hsubLk w hLk)
                                              (isLinearTerm_of_subterm hwf.2.2.1
                                                (by rw [hl, RuleLHS.toTerm]; exact hsubV))
                                      have hrelAll := (hrelL.append hrelR).append hrelLk
                                      match combine_substs_from_encChildSets sys (leftArgs ++ rightArgs ++ lookArgs)
                                          (tsL ++ tsR ++ tsLk) hpdAll hwfAll hrelAll with
                                      | Exists.intro sigma (And.intro hgs0 hmap0) =>
                                          have hgs : GroundSubstOn sys.sym rl.lhs.toTerm.hasVar sigma :=
                                            hgs0.mono (fun x hx => by
                                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
                                              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                                                List.append_nil, Term.varList_app, List.mem_append] at hx
                                              cases hx with
                                              | inl h12 =>
                                                  cases h12 with
                                                  | inl hL =>
                                                      match List.mem_flatMap.mp hL with
                                                      | Exists.intro u0 (And.intro hu0 hxu) =>
                                                          exact Exists.intro u0 (And.intro
                                                            (List.mem_append_left _ (List.mem_append_left _ hu0)) hxu)
                                                  | inr hLk =>
                                                      match List.mem_flatMap.mp hLk with
                                                      | Exists.intro u0 (And.intro hu0 hxu) =>
                                                          exact Exists.intro u0
                                                            (And.intro (List.mem_append_right _ hu0) hxu)
                                              | inr hR =>
                                                  match List.mem_flatMap.mp hR with
                                                  | Exists.intro u0 (And.intro hu0 hxu) =>
                                                      exact Exists.intro u0 (And.intro
                                                        (List.mem_append_left _ (List.mem_append_right _ hu0)) hxu))
                                          have hmapSplit : tsL.map GTree.term = leftArgs.map (Term.subst sigma) /\
                                              tsR.map GTree.term = rightArgs.map (Term.subst sigma) /\
                                              tsLk.map GTree.term = lookArgs.map (Term.subst sigma) := by
                                            simp only [List.map_append] at hmap0
                                            have h1' : (tsL ++ tsR).map GTree.term =
                                                (leftArgs ++ rightArgs).map (Term.subst sigma) := by
                                              have ha1 := congrArg
                                                (List.take (leftArgs.length + rightArgs.length)) hmap0
                                              rw [List.take_left' (by
                                                rw [List.length_append, list_map_length, list_map_length,
                                                  hlenTsL, hlenTsR]),
                                                List.take_left' (by
                                                  rw [List.length_append, list_map_length, list_map_length])] at ha1
                                              rw [<- List.map_append, <- List.map_append] at ha1
                                              exact ha1
                                            have hLk' : tsLk.map GTree.term = lookArgs.map (Term.subst sigma) := by
                                              have ha1 := congrArg
                                                (List.drop (leftArgs.length + rightArgs.length)) hmap0
                                              rw [List.drop_left' (by
                                                rw [List.length_append, list_map_length, list_map_length,
                                                  hlenTsL, hlenTsR]),
                                                List.drop_left' (by
                                                  rw [List.length_append, list_map_length, list_map_length])] at ha1
                                              exact ha1
                                            have hL' : tsL.map GTree.term = leftArgs.map (Term.subst sigma) := by
                                              have ha1 := congrArg (List.take leftArgs.length) h1'
                                              rw [List.map_append, List.take_left' (by rw [list_map_length, hlenTsL]),
                                                List.map_append, List.take_left' (by rw [list_map_length])] at ha1
                                              exact ha1
                                            have hR' : tsR.map GTree.term = rightArgs.map (Term.subst sigma) := by
                                              have ha1 := congrArg (List.drop leftArgs.length) h1'
                                              rw [List.map_append, List.drop_left' (by rw [list_map_length, hlenTsL]),
                                                List.map_append, List.drop_left' (by rw [list_map_length])] at ha1
                                              exact ha1
                                            exact And.intro hL' (And.intro hR' hLk')
                                          have htermOrig : c.2.term = rl.lhs.toTerm.subst sigma := by
                                            rw [hc2t, hts0Split, hl, RuleLHS.toTerm, Term.subst_app]
                                            simp only [List.map_append, List.map_cons, List.map_nil, Term.subst_app]
                                            rw [hmapSplit.1, hmapSplit.2.1, htMidTerm, hmapSplit.2.2]
                                          have huWa := Term.subst_wellArity hwf.2.1
                                            (fun x hx => (hgs x (hwf.2.2.2.1 x hx)).1)
                                          have huG := Term.ground_subst
                                            (fun x hx => (hgs x (hwf.2.2.2.1 x hx)).2.2)
                                          let u : GTree sys.sym :=
                                            { term := rl.rhs.subst sigma, wellArity := huWa, ground := huG }
                                          let xsL := freshVarList sys.sym base leftArgs
                                          let xsR := freshVarList sys.sym (base + leftArgs.length) rightArgs
                                          let ysK := freshVarList sys.sym
                                            (base + leftArgs.length + rightArgs.length) lookArgs
                                          have hndAll : (xsL ++ xsR ++ ysK).Nodup := by
                                            have hltL : forall v, Membership.mem (leftArgs.flatMap Term.varList) v ->
                                                v.name < base := fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                                              match List.mem_flatMap.mp hv with
                                              | Exists.intro u0 (And.intro hu0 hvu) =>
                                                  exact Exists.intro u0 (And.intro
                                                    (List.mem_append_left _ (List.mem_append_left _ hu0)) hvu)))
                                            have hltLk : forall v, Membership.mem (lookArgs.flatMap Term.varList) v ->
                                                v.name < base := fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                                              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                                                List.append_nil, Term.varList_app]
                                              exact List.mem_append_left _ (List.mem_append_right _ hv)))
                                            have hltR : forall v, Membership.mem (rightArgs.flatMap Term.varList) v ->
                                                v.name < base := fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                                              match List.mem_flatMap.mp hv with
                                              | Exists.intro u0 (And.intro hu0 hvu) =>
                                                  exact Exists.intro u0 (And.intro (List.mem_append_right _ hu0) hvu)))
                                            have hndL := nodup_freshVarList sys.sym base leftArgs hsp2.1 hltL
                                            have hndR := nodup_freshVarList sys.sym (base + leftArgs.length) rightArgs
                                              hsp1.2 (fun v hv => Nat.lt_of_lt_of_le (hltR v hv) (Nat.le_add_right _ _))
                                            have hndLk := nodup_freshVarList sys.sym
                                              (base + leftArgs.length + rightArgs.length) lookArgs hsp2.2
                                              (fun v hv => Nat.lt_of_lt_of_le (hltLk v hv)
                                                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                                            have hdLLk := disjoint_freshVarList sys.sym
                                              (off1 := base) (off2 := base + leftArgs.length + rightArgs.length)
                                              (hoff := Nat.le_add_right _ _) hltL hltLk
                                              (fun v hv hr => hdisj2.2.2 v hv v hr rfl)
                                            have hdLR := disjoint_freshVarList sys.sym (hoff := Nat.le_refl _)
                                              hltL hltR (fun v hv hr =>
                                                hdisj1.2.2 v (List.mem_append_left _ hv) v hr rfl)
                                            have hdRLk : forall x, Membership.mem xsR x -> Not (Membership.mem ysK x) :=
                                              disjoint_freshVarList sys.sym (hoff := Nat.le_refl _)
                                                (fun v hv => Nat.lt_of_lt_of_le (hltR v hv) (Nat.le_add_right _ _))
                                                (fun v hv => Nat.lt_of_lt_of_le (hltLk v hv) (Nat.le_add_right _ _))
                                                (fun v hv hr => hdisj1.2.2 v (List.mem_append_right _ hr) v hv rfl)
                                            refine List.nodup_append.mpr (And.intro (List.nodup_append.mpr
                                              (And.intro hndL (And.intro hndR (fun a ha b hb heq => by
                                                subst heq; exact hdLR a ha hb))))
                                              (And.intro hndLk (fun a ha b hb heq => by
                                                subst heq; cases List.mem_append.mp ha with
                                                | inl haL => exact hdLLk a haL hb
                                                | inr haR => exact hdRLk a haR hb)))
                                          have hsigSlotL := match_freshVarList_subst sys base leftArgs sigma' tsL hargsL
                                          have hsigSlotR := match_freshVarList_subst sys
                                            (base + leftArgs.length) rightArgs sigma' tsR hargsR
                                          have hsigSlotLk := match_freshVarList_subst sys
                                            (base + leftArgs.length + rightArgs.length) lookArgs sigma' tsLk hargsLk
                                          have htsEqAll : forall (i : Nat) (h1 : i < (tsL ++ tsR ++ tsLk).length)
                                              (h2 : i < (leftArgs ++ rightArgs ++ lookArgs).length),
                                              ((tsL ++ tsR ++ tsLk)[i]'h1).term =
                                                ((leftArgs ++ rightArgs ++ lookArgs)[i]'h2).subst sigma := by
                                            intro i h1 h2
                                            have h1' : i < ((tsL ++ tsR ++ tsLk).map GTree.term).length := by
                                              rw [list_map_length]; exact h1
                                            have h2' : i < ((leftArgs ++ rightArgs ++ lookArgs).map
                                                (Term.subst sigma)).length := by
                                              rw [list_map_length]; exact h2
                                            have hget := congrArg (fun l => l[i]?) hmap0
                                            rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2',
                                              List.getElem_map, List.getElem_map] at hget
                                            exact Option.some.inj hget
                                          have hsigAll : forall (i : Nat) (h1 : i < (xsL ++ xsR ++ ysK).length)
                                              (h2 : i < (tsL ++ tsR ++ tsLk).length),
                                              sigma' ((xsL ++ xsR ++ ysK)[i]'h1) =
                                                encFlatRawTerm sys ((tsL ++ tsR ++ tsLk)[i]'h2).term := by
                                            intro i h1 h2
                                            cases Nat.lt_or_ge i (leftArgs ++ rightArgs).length with
                                            | inl hLR =>
                                                have h1' : i < (xsL ++ xsR).length := by
                                                  rw [List.length_append, freshVarList_length, freshVarList_length,
                                                    <- List.length_append]
                                                  exact hLR
                                                have h2' : i < (tsL ++ tsR).length := by
                                                  rw [List.length_append, hlenTsL, hlenTsR, <- List.length_append]
                                                  exact hLR
                                                rw [List.getElem_append_left h1', List.getElem_append_left h2']
                                                cases Nat.lt_or_ge i leftArgs.length with
                                                | inl hL =>
                                                    have hfL : i < xsL.length := by
                                                      rw [freshVarList_length]; exact hL
                                                    have htL : i < tsL.length := by rw [hlenTsL]; exact hL
                                                    rw [List.getElem_append_left hfL, List.getElem_append_left htL]
                                                    exact hsigSlotL i hfL htL
                                                | inr hgeL =>
                                                    have hR : i - leftArgs.length < rightArgs.length := by
                                                      have hLR' := hLR; rw [List.length_append] at hLR'
                                                      exact Nat.sub_lt_left_of_lt_add hgeL hLR'
                                                    have hfR : i - xsL.length < xsR.length := by
                                                      dsimp only [xsL]
                                                      rw [freshVarList_length, freshVarList_length]; exact hR
                                                    have htR : i - tsL.length < tsR.length := by
                                                      rw [hlenTsL, hlenTsR]; exact hR
                                                    rw [List.getElem_append_right (by
                                                      dsimp only [xsL]; rw [freshVarList_length]; exact hgeL),
                                                      List.getElem_append_right (by rw [hlenTsL]; exact hgeL)]
                                                    have hsubF : i - xsL.length = i - leftArgs.length := by
                                                      dsimp only [xsL]; rw [freshVarList_length]
                                                    have hsubT : i - tsL.length = i - leftArgs.length := by
                                                      rw [hlenTsL]
                                                    have hs := hsigSlotR (i - leftArgs.length)
                                                      (by rw [freshVarList_length]; exact hR)
                                                      (by rw [hlenTsR]; exact hR)
                                                    have h1e : xsR[i - xsL.length]'hfR =
                                                        xsR[i - leftArgs.length]'(by
                                                          rw [freshVarList_length]; exact hR) := by
                                                      congr 1
                                                    have h2e : tsR[i - tsL.length]'htR =
                                                        tsR[i - leftArgs.length]'(by rw [hlenTsR]; exact hR) := by
                                                      congr 1
                                                    rw [h1e, h2e]; exact hs
                                            | inr hgeLR =>
                                                have hgeLR' : leftArgs.length + rightArgs.length <= i := by
                                                  rw [<- List.length_append]; exact hgeLR
                                                have h2' := h2
                                                rw [List.length_append, List.length_append, hlenTsL, hlenTsR] at h2'
                                                have hLk : i - (leftArgs ++ rightArgs).length < lookArgs.length := by
                                                  rw [<- hrelLk.length_eq] at h2'
                                                  rw [List.length_append]
                                                  exact Nat.sub_lt_left_of_lt_add hgeLR' h2'
                                                have hfLk : i - (xsL ++ xsR).length < ysK.length := by
                                                  simp only [List.length_append, xsL, xsR, ysK, freshVarList_length]
                                                  rw [<- List.length_append]; exact hLk
                                                have htLk : i - (tsL ++ tsR).length < tsLk.length := by
                                                  rw [List.length_append, hlenTsL, hlenTsR, <- hrelLk.length_eq,
                                                    <- List.length_append]
                                                  exact hLk
                                                rw [List.getElem_append_right (by
                                                  simp only [List.length_append, xsL, xsR, freshVarList_length]
                                                  exact hgeLR'),
                                                  List.getElem_append_right (by
                                                    rw [List.length_append, hlenTsL, hlenTsR]; exact hgeLR')]
                                                have hs := hsigSlotLk (i - (leftArgs ++ rightArgs).length)
                                                  (by rw [freshVarList_length]; exact hLk)
                                                  (by rw [<- hrelLk.length_eq]; exact hLk)
                                                have hsubF : i - (xsL ++ xsR).length =
                                                    i - (leftArgs ++ rightArgs).length := by
                                                  simp only [List.length_append, xsL, xsR, freshVarList_length]
                                                have hsubT : i - (tsL ++ tsR).length =
                                                    i - (leftArgs ++ rightArgs).length := by
                                                  rw [List.length_append, List.length_append, hlenTsL, hlenTsR]
                                                have h1e : ysK[i - (xsL ++ xsR).length]'hfLk =
                                                    ysK[i - (leftArgs ++ rightArgs).length]'(by
                                                      rw [freshVarList_length]; exact hLk) := by
                                                  congr 1
                                                have h2e : tsLk[i - (tsL ++ tsR).length]'htLk =
                                                    tsLk[i - (leftArgs ++ rightArgs).length]'(by
                                                      rw [<- hrelLk.length_eq]; exact hLk) := by
                                                  congr 1
                                                rw [h1e, h2e]; exact hs
                                          have hu'Eq : u' = encFlatTree sys u := by
                                            apply GTree.ext; rw [hu'Term]
                                            dsimp only [encFlatTree, u]
                                            refine encFlatRhs_subst_eq_encFlatRawTerm sys _ _ sigma sigma' rl.rhs
                                              hwf.2.1 ?_ (hgs.mono (fun x hx => hwf.2.2.2.1 x hx)) ?_
                                            . intro x hx
                                              match deep_rhs_var_slot sys hwf hl hx with
                                              | Exists.intro i (Exists.intro hi
                                                  (Exists.intro hfi (And.intro heq hfx))) =>
                                                  have hlenZip : (xsL ++ xsR ++ ysK).length =
                                                      (pL.1 ++ pR.1 ++ pLk.1).length := by
                                                    simp only [List.length_append, xsL, xsR, ysK,
                                                      freshVarList_length, hlenPL, hlenPR,
                                                      (ListRel.length_eq ((mem_listProd_iff _ _).mp pLk.2)).symm.trans
                                                        (list_map_length _ lookArgs)]
                                                  have hpi : i < (pL.1 ++ pR.1 ++ pLk.1).length := by
                                                    rw [<- hlenZip]; exact hfi
                                                  rw [mpEnvLookup_zip_of_nodup (xsL ++ xsR ++ ysK)
                                                    (pL.1 ++ pR.1 ++ pLk.1) x hndAll hlenZip i hfi hpi hfx]
                                                  have hti : i < (tsL ++ tsR ++ tsLk).length := by
                                                    simp only [List.length_append, hlenTsL, hlenTsR,
                                                      (ListRel.length_eq hrelLk).symm]
                                                    simp only [List.length_append] at hi; exact hi
                                                  have hcpAll : pL.1 ++ pR.1 ++ pLk.1 =
                                                      (tsL ++ tsR ++ tsLk).map
                                                        (fun g => encChildSetTerm sys g.term) := by
                                                    simp only [List.map_append]; rw [hcpL, hcpR, hcpLkEq]
                                                  have hcpAt : (pL.1 ++ pR.1 ++ pLk.1)[i]'hpi =
                                                      encChildSetTerm sys ((tsL ++ tsR ++ tsLk)[i]'hti).term := by
                                                    have hget := congrArg (fun l => l[i]?) hcpAll
                                                    have hm1 : i < ((tsL ++ tsR ++ tsLk).map
                                                        (fun g => encChildSetTerm sys g.term)).length := by
                                                      rw [list_map_length]; exact hti
                                                    rw [List.getElem?_eq_getElem hpi, List.getElem?_eq_getElem hm1,
                                                      List.getElem_map] at hget
                                                    exact Option.some.inj hget
                                                  rw [hcpAt, htsEqAll i hti hi, heq, Term.subst_var]
                                            . intro x hx
                                              match deep_rhs_var_slot sys hwf hl hx with
                                              | Exists.intro i (Exists.intro hi
                                                  (Exists.intro hfi (And.intro heq hfx))) =>
                                                  have hti : i < (tsL ++ tsR ++ tsLk).length := by
                                                    simp only [List.length_append, hlenTsL, hlenTsR,
                                                      (ListRel.length_eq hrelLk).symm]
                                                    simp only [List.length_append] at hi; exact hi
                                                  have hs := hsigAll i hfi hti
                                                  rw [hfx] at hs
                                                  rw [hs, htsEqAll i hti hi, heq, Term.subst_var]
                                          refine Exists.intro (rl.dst.map (fun q => (q, u))) (And.intro ?_ ?_)
                                          . exact Exists.intro rl (And.intro hrl (And.intro hsrc
                                              (Exists.intro sigma (And.intro hgs (And.intro htermOrig
                                                (Exists.intro u (And.intro rfl rfl)))))))
                                          . rw [hU', hu'Eq, List.map_map]; rfl

/-- Helper: inductive backward transfer along `IndPreStar (flatSys sys)`. -/
private theorem thm16_indPreStar_bwd {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (target : AOTPSConfig sys.sym P -> Prop) :
    forall {c' : AOTPSConfig (flatSys sys).sym P},
      IndPreStar (flatSys sys) (fun c' => Exists (fun c => c' = encFlatCfg sys c /\ target c)) c' ->
      forall c : AOTPSConfig sys.sym P, c' = encFlatCfg sys c -> IndPreStar sys target c := by
  intro c' hc'; induction hc' with
  | @base c0 hc0 =>
      intro c hce
      match hc0 with
      | Exists.intro c1 (And.intro h1 ht1) =>
          have heq : c1 = c := by
            have hcEq := h1.symm.trans hce
            have hfst : c1.1 = c.1 := congrArg (fun p : AOTPSConfig (flatSys sys).sym P => p.1) hcEq
            have hsnd := encFlatTree_inj sys
              (congrArg (fun p : AOTPSConfig (flatSys sys).sym P => p.2) hcEq)
            exact Prod.ext hfst hsnd
          subst heq; exact IndPreStar.base ht1
  | @step c0 U' hstep _ ih =>
      intro c hce; subst hce
      match thm16_step_bwd sys hstep with
      | Exists.intro U (And.intro hstep0 hUeq) =>
          refine IndPreStar.step hstep0 (fun u hu => ?_)
          exact ih (encFlatCfg sys u) (by rw [hUeq]; exact List.mem_map_of_mem hu) u rfl

/-- Helper: inductive forward transfer along `IndPreStar sys`. -/
private theorem thm16_indPreStar_fwd {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (target : AOTPSConfig sys.sym P -> Prop) :
    forall {c : AOTPSConfig sys.sym P},
      IndPreStar sys target c ->
      IndPreStar (flatSys sys) (fun c' => Exists (fun c => c' = encFlatCfg sys c /\ target c))
        (encFlatCfg sys c) := by
  intro c hc; induction hc with
  | @base c0 hc0 =>
      exact IndPreStar.base (Exists.intro c0 (And.intro rfl hc0))
  | @step c0 U0 hstep _ ih =>
      refine IndPreStar.step (thm16_step_fwd sys hstep) (fun u' hu' => ?_)
      match List.mem_map.mp hu' with
      | Exists.intro u (And.intro hu heq) => subst heq; exact ih u hu

/-- Exact `PreStar` reachability equivalence between `sys` and `flatSys sys` (`Theorem 16`). -/
theorem thm16_flat_preStar_iff {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym) :
    PreStar (flatSys sys)
      (fun c' => Exists (fun c => c' = encFlatCfg sys c /\ target c))
      (encFlatCfg sys (p, t)) <->
    PreStar sys target (p, t) :=
  Iff.intro
    (fun hpre => preStar_iff_indPreStar.mpr
      (thm16_indPreStar_bwd sys target (preStar_iff_indPreStar.mp hpre) (p, t) rfl))
    (fun hpre => preStar_iff_indPreStar.mpr
      (thm16_indPreStar_fwd sys target (preStar_iff_indPreStar.mp hpre)))

/-- Master Theorem 16 (`Appendix E Step 1`): every AOTPS `sys` compiles into an equivalent
    flat AOTPS `flatSys sys` of exponential size preserving order bound, non-determinism,
    tree order, and `PreStar` backward reachability. -/
theorem thm16_flattening {Sigma P : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (sys : AOTPS Sigma P) :
    let _ := instFinAlphaFlatSym sys
    (flatSys sys).orderBound = sys.orderBound /\
    IsFlat (flatSys sys) /\
    (IsNonDet sys -> IsNonDet (flatSys sys)) /\
    (FinAlpha.univ : List (FlatSym Sigma P sys)).length <=
      (FinAlpha.univ : List Sigma).length *
        (2 ^ (properLhsSubterms sys).length) ^ maxSymbolRank sys /\
    (flatSys sys).rules.length <=
      sys.rules.length * (2 ^ (properLhsSubterms sys).length) ^ (2 * maxSymbolRank sys + 1) /\
    (forall t : GTree sys.sym, (encFlatTree sys t).order = t.order) /\
    (forall (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
      PreStar (flatSys sys)
        (fun c' => Exists (fun c => c' = encFlatCfg sys c /\ target c))
        (encFlatCfg sys (p, t)) <->
      PreStar sys target (p, t)) :=
  And.intro rfl (And.intro (flatSys_isFlat sys) (And.intro (flatSys_isNonDet sys)
    (And.intro (flatSym_card_bound sys) (And.intro (flatSys_rules_bound sys)
      (And.intro (encFlatTree_order sys) (thm16_flat_preStar_iff sys))))))

end PNP.ClementePSW15
