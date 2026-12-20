/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15ComplexityCore

/-!
# AOTPS Linear, Shallow, and Unary Complexity Upper Bounds (Clemente et al. 2015, Theorems 5, 6, 7)

Self-contained zero-Mathlib formalization of the subclass saturation complexity upper bounds from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Section 3.2, Theorems 5, 6, and 7.

## Contents

1. **Linear Non-Deterministic AOTPS Complexity (`Theorem 5`, `2`-EXPTIME Upper Bound):**
   - Preservation of non-determinism through `satAutB` under `IsNonDet`, `IsNonDetAut`,
     and `IsLinearRhs`, confinement of all active saturation states to the singleton-pool
     universe `linRawUniv`, and explicit doubly-exponential state/transition bounds.
2. **Shallow, Unary, and Polynomial Non-Deterministic Bounds (`Theorems 6 and 7`):**
   - Linear state bounds and `1`-EXPTIME transition bounds for shallow and unary AOTPSs,
     automatic RHS linearity of unary systems (`unary_implies_linearRhs`), unconditional
     polynomial bounds for unary non-deterministic systems, guarded polynomial bounds for
     shallow linear non-deterministic systems of fixed rank, and a concrete non-linear
     shallow negative control witnessing width-2 alternation in `satAutB`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Linear Non-Deterministic AOTPS Complexity (`Theorem 5`) -/

/-- A system `sys` is non-deterministic when every rule targets a singleton control-state set. -/
def IsNonDet {Sigma P : Type} (sys : AOTPS Sigma P) : Prop :=
  forall rl : AOTPSRule sys.sym P, Membership.mem sys.rules rl -> rl.dst.length = 1

/-- An alternating tree automaton `A` is non-deterministic when every child state set has size `<= 1`. -/
def IsNonDetAut {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) : Prop :=
  forall tr : ATATrans Sigma Q, Membership.mem A.trans tr ->
    forall cs : List Q, Membership.mem tr.children cs -> cs.length <= 1

/-- A system `sys` has linear right-hand sides when every variable occurs at most once in `rl.rhs`. -/
def IsLinearRhs {Sigma P : Type} (sys : AOTPS Sigma P) : Prop :=
  forall rl : AOTPSRule sys.sym P, Membership.mem sys.rules rl -> IsLinearTerm rl.rhs

/-- In a non-deterministic automaton, `SetStep` from a singleton-or-empty root produces
    singleton-or-empty child roots (after canonicalization). -/
private theorem nonDet_chosen_child_length_le {Sigma Q : Type} [FinAlpha Q] [DecidableEq Q]
    {sym : OrdSym Sigma} {cur : AltTreeAutomaton sym Q} (hnd : IsNonDetAut cur)
    {S : List Q} (hS : S.length <= 1) {a : Sigma} {chosen : List (ATATrans Sigma Q)}
    (hrel : ListRel (fun p tr => Membership.mem cur.trans tr /\ tr.state = p /\ tr.sym = a) S chosen)
    (j : Nat) :
    (canonSet (chosen.flatMap (fun tr => tr.children.getD j []))).length <= 1 := by
  have hchLen : chosen.length <= 1 := by rw [<- ListRel.length_eq hrel]; exact hS
  cases chosen with
  | nil => simp only [List.flatMap_nil, canonSet_nil, List.length_nil]; exact Nat.zero_le 1
  | cons tr rest =>
      cases rest with
      | cons _ _ => cases hchLen with | step h => cases h
      | nil =>
          cases hrel with
          | cons htr _ =>
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              have hget : (tr.children.getD j []).length <= 1 := by
                rw [List.getD_eq_getElem?_getD]
                cases hg : tr.children[j]? with
                | none => exact Nat.zero_le 1
                | some cs => exact hnd tr htr.1 cs (List.mem_of_getElem? hg)
              cases hcs : tr.children.getD j [] with
              | nil => rw [canonSet_nil]; exact Nat.zero_le 1
              | cons q qs =>
                  cases qs with
                  | cons _ _ => rw [hcs] at hget; cases hget with | step h => cases h
                  | nil => rw [canonSet_singleton]; exact Nat.le_refl 1

/-- Every enumerated run tree of a non-deterministic automaton from a root of size `<= 1`
    collects at most `1` state per variable in any linear term. -/
theorem nonDet_enumRunTrees_collect_length_le {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} {cur : AltTreeAutomaton sym Q} (hnd : IsNonDetAut cur) :
    forall (r : Term Sigma OVar) (P : List Q) (rt : RunTree Q),
      IsLinearTerm r -> P.length <= 1 -> Membership.mem (enumRunTrees cur P r) rt ->
      forall x : OVar, (collectVarStates x r rt).length <= 1 := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro P rt _ hP hrt x
      dsimp only [enumRunTrees] at hrt
      split at hrt
      . rw [List.mem_singleton.mp hrt]
        dsimp only [collectVarStates]
        cases (y == x) with
        | true => exact hP
        | false => exact Nat.zero_le 1
      . cases hrt
  | happ a rs ih =>
      intro P rt hlin hP hrt x
      dsimp only [enumRunTrees] at hrt
      split at hrt
      . rw [List.mem_flatMap] at hrt
        match hrt with
        | Exists.intro chosen (And.intro hch hmap) =>
            rw [List.mem_map] at hmap
            match hmap with
            | Exists.intro ts (And.intro hts hrtEq) =>
                subst hrtEq
                have hrelChosen : ListRel (fun p tr =>
                    Membership.mem cur.trans tr /\ tr.state = p /\ tr.sym = a) P chosen := by
                  have hgen : forall (ps : List Q) (chs : List (ATATrans Sigma Q)),
                      ListRel Membership.mem
                        (ps.map (fun p => cur.trans.filter (fun tr => (tr.state == p) && (tr.sym == a)))) chs ->
                      ListRel (fun p tr => Membership.mem cur.trans tr /\ tr.state = p /\ tr.sym = a) ps chs := by
                    intro ps; induction ps with
                    | nil => intro chs h; cases chs with | nil => exact ListRel.nil | cons _ _ => cases h
                    | cons p ps ihp =>
                        intro chs h; cases chs with
                        | nil => cases h
                        | cons tr trs =>
                            cases h with
                            | cons h1 h2 =>
                                rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
                                exact ListRel.cons (And.intro h1.1 h1.2) (ihp trs h2)
                  exact hgen P chosen ((mem_listProd_iff _ _).mp hch)
                have hlinRs : (rs.flatMap Term.varList).Nodup := by
                  unfold IsLinearTerm at hlin; rw [Term.varList_app] at hlin; exact hlin
                have htsRel := (mem_listProd_iff _ _).mp hts
                let childRoots := (List.range rs.length).map (fun j =>
                  canonSet (chosen.flatMap (fun tr => tr.children.getD j [])))
                have hrootsLe : forall cs, Membership.mem childRoots cs -> cs.length <= 1 := by
                  intro cs hcs
                  match List.mem_map.mp hcs with
                  | Exists.intro j (And.intro _ heq) =>
                      rw [<- heq]; exact nonDet_chosen_child_length_le hnd hP hrelChosen j
                have hrec : forall (csL : List (List Q)) (rsL : List (Term Sigma OVar)) (tsL : List (RunTree Q)),
                    (forall cs, Membership.mem csL cs -> cs.length <= 1) ->
                    (forall u, Membership.mem rsL u -> forall P' rt',
                      IsLinearTerm u -> P'.length <= 1 -> Membership.mem (enumRunTrees cur P' u) rt' ->
                      (collectVarStates x u rt').length <= 1) ->
                    (rsL.flatMap Term.varList).Nodup ->
                    csL.length = rsL.length ->
                    ListRel Membership.mem (enumRunTrees.enumList cur csL rsL) tsL ->
                    (collectVarStates.collectList x rsL tsL).length <= 1 := by
                  intro csL rsL tsL hcsLe ihL hndL hclen hrelL
                  induction csL generalizing rsL tsL with
                  | nil =>
                      cases rsL with
                      | nil => cases tsL with | nil => exact Nat.zero_le 1 | cons _ _ => cases hrelL
                      | cons _ _ => cases hclen
                  | cons c1 cs1 ihc =>
                      cases rsL with
                      | nil => cases hclen
                      | cons r1 rs1 =>
                          cases tsL with
                          | nil => cases hrelL
                          | cons t1 ts1 =>
                              cases hrelL with
                              | cons ht1 hrest =>
                                  simp only [List.flatMap_cons] at hndL
                                  have hsp := nodup_append_left_right hndL
                                  have hdisj := List.nodup_append.mp hndL
                                  dsimp only [collectVarStates.collectList]
                                  rw [List.length_append]
                                  cases hx1 : r1.varList.contains x with
                                  | true =>
                                      have hx1m : r1.hasVar x := List.contains_iff_mem.mp hx1
                                      have htailNil : collectVarStates.collectList x rs1 ts1 = [] := by
                                        have hnotRs : forall u, Membership.mem rs1 u -> Not (u.hasVar x) := by
                                          intro u hu hxu
                                          exact hdisj.2.2 x hx1m x
                                            (List.mem_flatMap.mpr (Exists.intro u (And.intro hu hxu))) rfl
                                        have hgenNil : forall (rs2 : List (Term Sigma OVar)) (ts2 : List (RunTree Q)),
                                            (forall u, Membership.mem rs2 u -> Not (u.hasVar x)) ->
                                            collectVarStates.collectList x rs2 ts2 = [] := by
                                          intro rs2 ts2 hno
                                          induction rs2 generalizing ts2 with
                                          | nil => cases ts2 <;> rfl
                                          | cons r2 rs2' ihr2 =>
                                              cases ts2 with
                                              | nil => rfl
                                              | cons t2 ts2' =>
                                                  dsimp only [collectVarStates.collectList]
                                                  rw [collectVarStates_eq_nil_of_not_hasVar x r2 t2
                                                    (hno r2 (List.mem_cons_self ..)), List.nil_append]
                                                  exact ihr2 ts2' (fun u hu => hno u (List.mem_cons_of_mem r2 hu))
                                        exact hgenNil rs1 ts1 hnotRs
                                      rw [htailNil, List.length_nil, Nat.add_zero]
                                      exact ihL r1 (List.mem_cons_self ..) c1 t1 hsp.1
                                        (hcsLe c1 (List.mem_cons_self ..)) ht1
                                  | false =>
                                      have hnot1 : Not (r1.hasVar x) := fun hm => by
                                        have hc := List.contains_iff_mem.mpr hm; rw [hc] at hx1; cases hx1
                                      rw [collectVarStates_eq_nil_of_not_hasVar x r1 t1 hnot1,
                                        List.length_nil, Nat.zero_add]
                                      exact ihc rs1 ts1 (fun c hc => hcsLe c (List.mem_cons_of_mem c1 hc))
                                        (fun u hu => ihL u (List.mem_cons_of_mem r1 hu))
                                        hsp.2 (Nat.succ.inj hclen) hrest
                exact hrec childRoots rs ts hrootsLe (fun u hu P' rt' hl hp hr => ih u hu P' rt' hl hp hr x)
                  hlinRs (by dsimp only [childRoots]; rw [list_map_length, List.length_range]) htsRel
      . cases hrt

/-- Under `IsNonDet sys`, `IsLinearRhs sys`, and `IsNonDetAut A`, every transition of `satAutB`
    is non-deterministic (`cs.length <= 1`). -/
theorem linear_nondet_preserves_nondet {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hndSys : IsNonDet sys) (hlinRhs : IsLinearRhs sys) (hndA : IsNonDetAut A) :
    IsNonDetAut (satAutB sys A embed hordMatch) := by
  have hind : forall tr, SatIndTrans sys A embed tr ->
      forall cs, Membership.mem tr.children cs -> cs.length <= 1 := by
    intro tr htr; induction htr with
    | @base tr0 h0 =>
        intro cs hcs
        dsimp only [satAut0] at h0
        simp only [List.mem_append] at h0
        cases h0 with
        | inl h12 =>
            cases h12 with
            | inl hOrig =>
                match List.mem_map.mp hOrig with
                | Exists.intro trA (And.intro htrA heq) =>
                    subst heq; dsimp only at hcs
                    match List.mem_map.mp hcs with
                    | Exists.intro csA (And.intro hcsA hcsEq) =>
                        subst hcsEq; rw [list_map_length]; exact hndA trA htrA csA hcsA
            | inr hUniv =>
                match List.mem_flatMap.mp hUniv with
                | Exists.intro m (And.intro _ hm) =>
                    split at hm
                    . match List.mem_map.mp hm with
                      | Exists.intro b (And.intro _ heq) =>
                          subst heq; dsimp only at hcs
                          rw [(List.mem_replicate.mp hcs).2]; exact Nat.zero_le 1
                    . cases hm
        | inr hPat =>
            match List.mem_filterMap.mp hPat with
            | Exists.intro v (And.intro _ hv) =>
                cases v with
                | var _ => cases hv
                | app c subts =>
                    dsimp only at hv; split at hv
                    . injection hv with heq; subst heq; dsimp only at hcs
                      match List.mem_map.mp hcs with
                      | Exists.intro w (And.intro _ hcsEq) =>
                          subst hcsEq; cases w with
                          | var _ =>
                              dsimp only [patChildSet]
                              split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
                          | app _ _ =>
                              dsimp only [patChildSet]
                              split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
                    . cases hv
    | @step cur _ _ tr' hstep ih =>
        intro cs hcs
        have hndCur : IsNonDetAut cur := fun t ht => ih t ht
        unfold satStepTrans at hstep
        match List.mem_flatMap.mp hstep with
        | Exists.intro pair (And.intro hpair h2) =>
            cases pair with | mk idx rl =>
            have hmemRl : Membership.mem sys.rules rl := by
              match (mem_indexedRules_iff sys idx rl).mp hpair with
              | Exists.intro hi hrl => rw [<- hrl]; exact List.getElem_mem hi
            match List.mem_flatMap.mp h2 with
            | Exists.intro rt (And.intro hrt hrule) =>
                have hP : (rl.dst.map (fun q => origSat sys A (embed q))).length <= 1 := by
                  rw [list_map_length, hndSys rl hmemRl]; exact Nat.le_refl 1
                have hargLe : forall u : Term Sigma OVar, (satArgStateSet sys A rl.rhs rt u).length <= 1 := by
                  intro u; cases u with
                  | app _ _ => dsimp only [satArgStateSet]; split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
                  | var x =>
                      dsimp only [satArgStateSet, satVarStateSet]
                      have hcol := nonDet_enumRunTrees_collect_length_le hndCur rl.rhs _ rt
                        (hlinRhs rl hmemRl) hP hrt x
                      cases hcl : collectVarStates x rl.rhs rt with
                      | nil =>
                          rw [canonSet_nil, List.isEmpty_nil]; simp only [ite_true]
                          split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
                      | cons s ss =>
                          cases ss with
                          | cons _ _ => rw [hcl] at hcol; cases hcol with | step h => cases h
                          | nil => rw [canonSet_singleton]; simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
                                   exact Nat.le_refl 1
                cases hlhs : rl.lhs with
                | shallow a args =>
                    unfold satRuleTrans at hrule; rw [hlhs] at hrule
                    rw [List.mem_singleton.mp hrule] at hcs; dsimp only at hcs
                    match List.mem_map.mp hcs with
                    | Exists.intro u (And.intro _ heq) => subst heq; exact hargLe u
                | deep a leftArgs lookRoot lookArgs rightArgs =>
                    unfold satRuleTrans at hrule; rw [hlhs] at hrule; dsimp only at hrule
                    split at hrule
                    . cases hrule
                    . next deepQ _ =>
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
                        cases hrule with
                        | inl h1 =>
                            subst h1; dsimp only at hcs
                            simp only [List.mem_append, List.mem_map, List.mem_singleton] at hcs
                            cases hcs with
                            | inl h12 =>
                                cases h12 with
                                | inl hL =>
                                    match hL with | Exists.intro u (And.intro _ heq) => subst heq; exact hargLe u
                                | inr hD => subst hD; exact Nat.le_refl 1
                            | inr hR =>
                                match hR with | Exists.intro u (And.intro _ heq) => subst heq; exact hargLe u
                        | inr h2 =>
                            subst h2; dsimp only at hcs
                            match List.mem_map.mp hcs with
                            | Exists.intro u (And.intro _ heq) => subst heq; exact hargLe u
  intro tr htr
  exact hind tr ((mem_satAutB_iff_satTrans sys A embed hordMatch tr).mp htr)

/-- Singleton-candidate outer-argument pool for linear non-deterministic deep states. -/
def linOuterArgCands {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) (rl : AOTPSRule sys.sym P) :
    List (List (List (RawSatState Sigma P Q))) :=
  rl.lhs.outerArgs.map (fun u =>
    if relGroundB u rl.rhs then [relGroundStateSet u]
    else match u with
      | .var x => [] :: (prev.filter (fun s => rawSatOrd sys A s == x.order)).map (fun s => [s])
      | .app a ts => [relGroundStateSet (.app a ts)])

/-- Stratified linear non-deterministic saturation layer (singleton outer argument sets). -/
def linRawLayer {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) : List (RawSatState Sigma P Q) :=
  let ord := satMaxOrd sys A - gap
  let origs := (FinAlpha.univ : List Q).filterMap (fun q =>
    if A.stateOrd q == ord then some (RawSatState.orig (Sigma := Sigma) (P := P) q) else none)
  let univs := if ord <= sys.orderBound then [.univOrd ord] else []
  let pats := (lhsPatSubterms sys).filterMap (fun v =>
    if termOrder sys.sym v == ord then some (RawSatState.pat (Sigma := Sigma) (P := P) (Q := Q) v) else none)
  let deeps := (indexedRules sys).flatMap (fun pair =>
    match pair.2.lhs with
    | .shallow _ _ => []
    | .deep _ _ lookRoot _ _ =>
        if sys.sym.ord lookRoot == ord then
          (listProd (linOuterArgCands sys A prev pair.2)).map (fun args => RawSatState.deep pair.1 args)
        else [])
  listDedup (origs ++ univs ++ pats ++ deeps)

/-- Monotone stratified prefix of linear non-deterministic saturation states. -/
def linRawPrefix {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Nat -> List (RawSatState Sigma P Q)
  | 0 => linRawLayer sys A 0 []
  | gap + 1 =>
      let prev := linRawPrefix sys A gap
      prev ++ linRawLayer sys A (gap + 1) prev

/-- Full linear non-deterministic state universe covering orders `0 .. satMaxOrd sys A`. -/
def linRawUniv {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (RawSatState Sigma P Q) :=
  linRawPrefix sys A (satMaxOrd sys A)

/-- Monotonicity of `linRawPrefix` in `gap`. -/
theorem linRawPrefix_mono {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall {g1 g2 : Nat}, g1 <= g2 -> SetSub (linRawPrefix sys A g1) (linRawPrefix sys A g2)
  | _, 0, hle, s, hs => by rw [Nat.eq_zero_of_le_zero hle] at hs; exact hs
  | g1, g2 + 1, hle, s, hs => by
      cases Nat.eq_or_lt_of_le hle with
      | inl heq => rw [<- heq]; exact hs
      | inr hlt => exact List.mem_append_left _ (linRawPrefix_mono sys A (Nat.le_of_lt_succ hlt) s hs)

/-- Every state in `linRawLayer sys A gap prev` has exact order `satMaxOrd sys A - gap`. -/
theorem linRawLayer_ord {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) :
    forall s : RawSatState Sigma P Q, Membership.mem (linRawLayer sys A gap prev) s ->
      rawSatOrd sys A s = satMaxOrd sys A - gap := by
  intro s hs; unfold linRawLayer at hs; rw [mem_listDedup_iff] at hs
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hs
  cases hs with
  | inl h1 =>
      cases h1 with
      | inl h2 =>
          cases h2 with
          | inl hOrig => match hOrig with
            | Exists.intro q (And.intro _ hq) =>
                cases heq : (A.stateOrd q == satMaxOrd sys A - gap) with
                | false => rw [heq] at hq; simp at hq
                | true =>
                    rw [heq] at hq; simp only [ite_true, Option.some.injEq] at hq; subst hq
                    exact beq_iff_eq.mp heq
          | inr hUniv =>
              split at hUniv <;> first | (simp only [List.mem_singleton] at hUniv; subst hUniv; rfl) | cases hUniv
      | inr hPat => match hPat with
        | Exists.intro v (And.intro _ hv) =>
            cases heq : (termOrder sys.sym v == satMaxOrd sys A - gap) with
            | false => rw [heq] at hv; simp at hv
            | true => rw [heq] at hv; simp only [ite_true, Option.some.injEq] at hv; subst hv; exact beq_iff_eq.mp heq
  | inr hDeep =>
      match hDeep with
      | Exists.intro pair (And.intro hmem hrest) =>
          cases pair with | mk idx rl =>
          match (mem_indexedRules_iff sys idx rl).mp hmem with
          | Exists.intro hi hrlEq =>
              cases hlhs : rl.lhs with
              | shallow _ _ => rw [hlhs] at hrest; simp at hrest
              | deep a la b lka ra =>
                  rw [hlhs] at hrest; dsimp only at hrest
                  split at hrest
                  next hord =>
                      match List.mem_map.mp hrest with
                      | Exists.intro args (And.intro _ hsEq) =>
                          subst hsEq; simp only [rawSatOrd]
                          have hsome : sys.rules[idx]? = some rl :=
                            (List.getElem?_eq_getElem hi).trans (congrArg some hrlEq)
                          rw [hsome]; dsimp only; rw [hlhs]; simp only [lhsLookOrder]; exact beq_iff_eq.mp hord
                  next => cases hrest

/-- Every element in `linRawLayer sys A gap prev` enters `linRawPrefix sys A gap`. -/
private theorem mem_linRawPrefix_of_layer {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (gap : Nat) (s : RawSatState Sigma P Q),
      Membership.mem (linRawLayer sys A gap (match gap with | 0 => [] | g + 1 => linRawPrefix sys A g)) s ->
      Membership.mem (linRawPrefix sys A gap) s
  | 0, _, h => h
  | _ + 1, _, h => List.mem_append_right _ h

/-- Every original, universal, or pattern raw state appearing in `satAut0` lies in `linRawUniv`. -/
theorem satAut0_states_mem_linRawUniv {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (forall q : Q, Membership.mem (linRawUniv sys A) (.orig q)) /\
    (forall m : Nat, m <= sys.orderBound -> Membership.mem (linRawUniv sys A) (.univOrd m)) /\
    (forall v : Term Sigma OVar, Membership.mem (lhsPatSubterms sys) v ->
      Membership.mem (linRawUniv sys A) (.pat v)) := by
  refine And.intro (fun q => ?_) (And.intro (fun m hm => ?_) (fun v hv => ?_))
  . have hle := stateOrd_le_satMaxOrd sys A q
    have hgap : satMaxOrd sys A - A.stateOrd q <= satMaxOrd sys A := Nat.sub_le _ _
    refine linRawPrefix_mono sys A hgap (.orig q)
      (mem_linRawPrefix_of_layer sys A (satMaxOrd sys A - A.stateOrd q) _ ?_)
    unfold linRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [List.mem_filterMap]
    exact Exists.intro q (And.intro (FinAlpha.mem_univ q) (by simp only [beq_self_eq_true, ite_true]))
  . have hle : m <= satMaxOrd sys A := Nat.le_trans hm (Nat.le_max_left _ _)
    have hgap : satMaxOrd sys A - m <= satMaxOrd sys A := Nat.sub_le _ _
    refine linRawPrefix_mono sys A hgap (.univOrd m) (mem_linRawPrefix_of_layer sys A (satMaxOrd sys A - m) _ ?_)
    unfold linRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp [hm]
  . have hle : termOrder sys.sym v <= satMaxOrd sys A :=
      Nat.le_trans (lhsPatSubterms_wf sys hv).2.2.2 (Nat.le_max_left _ _)
    have hgap : satMaxOrd sys A - termOrder sys.sym v <= satMaxOrd sys A := Nat.sub_le _ _
    refine linRawPrefix_mono sys A hgap (.pat v)
      (mem_linRawPrefix_of_layer sys A (satMaxOrd sys A - termOrder sys.sym v) _ ?_)
    unfold linRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [List.mem_filterMap]
    exact Exists.intro v (And.intro hv (by simp only [beq_self_eq_true, ite_true]))

/-- Confinement of a state `s` in `linRawUniv` of order `ord >= satMaxOrd - g` to `linRawPrefix g`. -/
private theorem mem_linRawPrefix_of_ord_ge {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (g k : Nat) (s : RawSatState Sigma P Q),
      g <= k -> k <= satMaxOrd sys A -> satMaxOrd sys A - g <= rawSatOrd sys A s ->
      Membership.mem (linRawPrefix sys A k) s -> Membership.mem (linRawPrefix sys A g) s
  | g, 0, s, hgk, _, _, hs => by rw [Nat.eq_zero_of_le_zero hgk]; exact hs
  | g, k + 1, s, hgk, hkm, hord, hs => by
      cases Nat.eq_or_lt_of_le hgk with
      | inl heq => rw [heq]; exact hs
      | inr hlt =>
          have hgk' : g <= k := Nat.le_of_lt_succ hlt
          cases List.mem_append.mp hs with
          | inl hp => exact mem_linRawPrefix_of_ord_ge sys A g k s hgk' (Nat.le_of_succ_le hkm) hord hp
          | inr hl =>
              have hlay := linRawLayer_ord sys A (k + 1) _ s hl
              have h1 : satMaxOrd sys A - (k + 1) < satMaxOrd sys A - k := by
                rw [<- Nat.sub_sub]; exact Nat.sub_lt (Nat.sub_pos_of_lt hkm) Nat.zero_lt_one
              have h2 : satMaxOrd sys A - k <= rawSatOrd sys A s :=
                Nat.le_trans (Nat.sub_le_sub_left hgk' _) hord
              rw [hlay] at h2
              exact False.elim (Nat.not_lt_of_le h2 h1)

/-- Helper: every state collected from an enumerated run tree stays inside a transition-closed pool `Ppool`. -/
theorem enumRunTrees_collect_in_pool {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} {cur : AltTreeAutomaton sym Q} (Ppool : Q -> Prop)
    (hcur : forall t, Membership.mem cur.trans t ->
      forall cs, Membership.mem t.children cs -> forall s, Membership.mem cs s -> Ppool s) :
    forall (r : Term Sigma OVar) (P0 : List Q) (rt : RunTree Q),
      (forall s, Membership.mem P0 s -> Ppool s) ->
      Membership.mem (enumRunTrees cur P0 r) rt ->
      forall x s, Membership.mem (collectVarStates x r rt) s -> Ppool s := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro P0 rt hP0 hrt x s hs
      dsimp only [enumRunTrees] at hrt; split at hrt
      . rw [List.mem_singleton.mp hrt] at hs; dsimp only [collectVarStates] at hs
        cases hxy : (y == x) with
        | true => rw [hxy] at hs; simp only [ite_true] at hs; exact hP0 s hs
        | false => rw [hxy] at hs; simp only [Bool.false_eq_true, ite_false] at hs; cases hs
      . cases hrt
  | happ a rs ihr =>
      intro P0 rt hP0 hrt x s hs
      dsimp only [enumRunTrees] at hrt; split at hrt
      . match List.mem_flatMap.mp hrt with
        | Exists.intro chosen (And.intro hch hmap) =>
            match List.mem_map.mp hmap with
            | Exists.intro ts (And.intro hts hrtEq) =>
                subst hrtEq
                have hchIn : forall t, Membership.mem chosen t -> Membership.mem cur.trans t := by
                  have hprod := (mem_listProd_iff _ _).mp hch
                  clear ihr hts hmap hch hs
                  intro t ht
                  match listRel_mem_right hprod ht with
                  | Exists.intro flt (And.intro hflt hft) =>
                      match List.mem_map.mp hflt with
                      | Exists.intro _ (And.intro _ hfltEq) =>
                          rw [<- hfltEq] at hft; exact (List.mem_filter.mp hft).1
                let childRoots := (List.range rs.length).map (fun j =>
                  canonSet (chosen.flatMap (fun t => t.children.getD j [])))
                have hcrPool : forall cs, Membership.mem childRoots cs ->
                    forall s', Membership.mem cs s' -> Ppool s' := by
                  intro cs hcs s' hs'
                  match List.mem_map.mp hcs with
                  | Exists.intro j (And.intro _ heq) =>
                      rw [<- heq, mem_canonSet_iff, List.mem_flatMap] at hs'
                      match hs' with
                      | Exists.intro t (And.intro htCh hsT) =>
                          rw [List.getD_eq_getElem?_getD] at hsT
                          cases hg : t.children[j]? with
                          | none => rw [hg] at hsT; cases hsT
                          | some ds =>
                              rw [hg] at hsT
                              exact hcur t (hchIn t htCh) ds (List.mem_of_getElem? hg) s' hsT
                have hrec : forall (csL : List (List Q)) (rsL : List (Term Sigma OVar)) (tsL : List (RunTree Q)),
                    (forall cs, Membership.mem csL cs -> forall s', Membership.mem cs s' -> Ppool s') ->
                    (forall u, Membership.mem rsL u -> forall P' rt',
                      (forall s', Membership.mem P' s' -> Ppool s') ->
                      Membership.mem (enumRunTrees cur P' u) rt' ->
                      Membership.mem (collectVarStates x u rt') s -> Ppool s) ->
                    ListRel Membership.mem (enumRunTrees.enumList cur csL rsL) tsL ->
                    Membership.mem (collectVarStates.collectList x rsL tsL) s -> Ppool s := by
                  intro csL rsL tsL hcsL ihL hrelL hmemS
                  induction csL generalizing rsL tsL with
                  | nil =>
                      cases rsL with
                      | nil => cases tsL <;> cases hmemS
                      | cons _ _ => cases tsL with | nil => cases hmemS | cons _ _ => cases hrelL
                  | cons c1 cs1 ihc =>
                      cases rsL with
                      | nil => cases tsL <;> cases hmemS
                      | cons r1 rs1 =>
                          cases tsL with
                          | nil => cases hrelL
                          | cons t1 ts1 =>
                              cases hrelL with
                              | cons ht1 hrest =>
                                  dsimp only [collectVarStates.collectList] at hmemS
                                  cases List.mem_append.mp hmemS with
                                  | inl h1 =>
                                      exact ihL r1 (List.mem_cons_self ..) c1 t1
                                        (hcsL c1 (List.mem_cons_self ..)) ht1 h1
                                  | inr h2 =>
                                      exact ihc rs1 ts1
                                        (fun c hc => hcsL c (List.mem_cons_of_mem c1 hc))
                                        (fun u hu => ihL u (List.mem_cons_of_mem r1 hu))
                                        hrest h2
                exact hrec childRoots rs ts hcrPool
                  (fun u hu P' rt' hP' hr' => ihr u hu P' rt' hP' hr' x s)
                  ((mem_listProd_iff _ _).mp hts) hs
      . cases hrt

/-- Linear non-deterministic confinement: every transition in `satAutB` uses ONLY states
    lying inside `linRawUniv sys A` (and every child state set has size `<= 1`). -/
theorem linear_nondet_confined_to_linRawUniv {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hndSys : IsNonDet sys) (hlinRhs : IsLinearRhs sys) (hndA : IsNonDetAut A) :
    forall tr : ATATrans Sigma (SatState sys A),
      Membership.mem (satAutB sys A embed hordMatch).trans tr ->
      Membership.mem (linRawUniv sys A) tr.state.1 /\
      (forall cs : List (SatState sys A), Membership.mem tr.children cs ->
        cs.length <= 1 /\ forall s : SatState sys A, Membership.mem cs s -> Membership.mem (linRawUniv sys A) s.1) := by
  have hbase := satAut0_states_mem_linRawUniv sys A
  have hind : forall tr, SatIndTrans sys A embed tr ->
      Membership.mem (linRawUniv sys A) tr.state.1 /\
      (forall cs, Membership.mem tr.children cs ->
        cs.length <= 1 /\ forall s, Membership.mem cs s -> Membership.mem (linRawUniv sys A) s.1) := by
    intro tr htr; induction htr with
    | @base tr0 h0 =>
        dsimp only [satAut0] at h0
        simp only [List.mem_append] at h0
        cases h0 with
        | inl h12 =>
            cases h12 with
            | inl hOrig =>
                match List.mem_map.mp hOrig with
                | Exists.intro trA (And.intro htrA heq) =>
                    subst heq; refine And.intro (hbase.1 trA.state) (fun cs hcs => ?_)
                    match List.mem_map.mp hcs with
                    | Exists.intro csA (And.intro hcsA hcsEq) =>
                        subst hcsEq; refine And.intro (by rw [list_map_length]; exact hndA trA htrA csA hcsA) ?_
                        intro s hs; match List.mem_map.mp hs with
                        | Exists.intro q (And.intro _ hqEq) => subst hqEq; exact hbase.1 q
            | inr hUniv =>
                match List.mem_flatMap.mp hUniv with
                | Exists.intro m (And.intro _ hm) =>
                    split at hm
                    . next hmb =>
                        match List.mem_map.mp hm with
                        | Exists.intro b (And.intro _ heq) =>
                            subst heq; refine And.intro (hbase.2.1 m hmb) (fun cs hcs => ?_)
                            rw [(List.mem_replicate.mp hcs).2]
                            exact And.intro (Nat.zero_le 1) (fun _ h => False.elim (List.not_mem_nil h))
                    . cases hm
        | inr hPat =>
            match List.mem_filterMap.mp hPat with
            | Exists.intro v (And.intro _ hvOpt) =>
                cases v with
                | var _ => cases hvOpt
                | app c subts =>
                    dsimp only at hvOpt; split at hvOpt
                    . next hct =>
                        injection hvOpt with heq; subst heq
                        refine And.intro (hbase.2.2 _ (List.contains_iff_mem.mp hct)) (fun cs hcs => ?_)
                        match List.mem_map.mp hcs with
                        | Exists.intro w (And.intro _ hcsEq) =>
                            subst hcsEq; cases w with
                            | var x =>
                                dsimp only [patChildSet]; split
                                . next hxb =>
                                    refine And.intro (Nat.le_refl 1) (fun s hs => ?_)
                                    rw [List.mem_singleton.mp hs]; exact hbase.2.1 x.order hxb
                                . exact And.intro (Nat.zero_le 1) (fun _ h => False.elim (List.not_mem_nil h))
                            | app c' cs' =>
                                dsimp only [patChildSet]; split
                                . next hct' =>
                                    refine And.intro (Nat.le_refl 1) (fun s hs => ?_)
                                    rw [List.mem_singleton.mp hs]
                                    exact hbase.2.2 _ (List.contains_iff_mem.mp hct')
                                . exact And.intro (Nat.zero_le 1) (fun _ h => False.elim (List.not_mem_nil h))
                    . cases hvOpt
    | @step cur hcurOrd _ tr' hstep ih =>
        have hndCur : IsNonDetAut cur := fun t ht cs hcs => ((ih t ht).2 cs hcs).1
        have hrtLin := enumRunTrees_collect_in_pool (cur := cur)
          (fun s : SatState sys A => Membership.mem (linRawUniv sys A) s.1)
          (fun t ht cs hcs s hs => ((ih t ht).2 cs hcs).2 s hs)
        unfold satStepTrans at hstep
        match List.mem_flatMap.mp hstep with
        | Exists.intro pair (And.intro hpair h2) =>
            cases pair with | mk idx rl =>
            match (mem_indexedRules_iff sys idx rl).mp hpair with
            | Exists.intro hi hrlIdx =>
                have hmemRl : Membership.mem sys.rules rl := by rw [<- hrlIdx]; exact List.getElem_mem hi
                have hwf := sys.rules_wf rl hmemRl
                match List.mem_flatMap.mp h2 with
                | Exists.intro rt (And.intro hrt hrule) =>
                    have hP0Lin : forall s, Membership.mem (rl.dst.map (fun q => origSat sys A (embed q))) s ->
                        Membership.mem (linRawUniv sys A) s.1 := by
                      intro s hs; match List.mem_map.mp hs with
                      | Exists.intro q (And.intro _ heq) => subst heq; exact hbase.1 (embed q)
                    have hP0Len : (rl.dst.map (fun q => origSat sys A (embed q))).length <= 1 := by
                      rw [list_map_length, hndSys rl hmemRl]; exact Nat.le_refl 1
                    have hargInfo : forall u : Term Sigma OVar,
                        (satArgStateSet sys A rl.rhs rt u).length <= 1 /\
                        forall s, Membership.mem (satArgStateSet sys A rl.rhs rt u) s ->
                          Membership.mem (linRawUniv sys A) s.1 := by
                      intro u; cases u with
                      | app c cs =>
                          dsimp only [satArgStateSet]; split
                          . next hct =>
                              refine And.intro (Nat.le_refl 1) (fun s hs => ?_)
                              rw [List.mem_singleton.mp hs]; exact hbase.2.2 _ (List.contains_iff_mem.mp hct)
                          . exact And.intro (Nat.zero_le 1) (fun _ h => False.elim (List.not_mem_nil h))
                      | var x =>
                          dsimp only [satArgStateSet, satVarStateSet]
                          have hcol := nonDet_enumRunTrees_collect_length_le hndCur rl.rhs _ rt
                            (hlinRhs rl hmemRl) hP0Len hrt x
                          cases hcl : collectVarStates x rl.rhs rt with
                          | nil =>
                              rw [canonSet_nil, List.isEmpty_nil]; simp only [ite_true]
                              split
                              . next hxb =>
                                  refine And.intro (Nat.le_refl 1) (fun s hs => ?_)
                                  rw [List.mem_singleton.mp hs]; exact hbase.2.1 x.order hxb
                              . exact And.intro (Nat.zero_le 1) (fun _ h => False.elim (List.not_mem_nil h))
                          | cons s0 ss =>
                              cases ss with
                              | cons _ _ => rw [hcl] at hcol; cases hcol with | step h => cases h
                              | nil =>
                                  rw [canonSet_singleton]
                                  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
                                  refine And.intro (Nat.le_refl 1) (fun s hs => ?_)
                                  rw [List.mem_singleton.mp hs]
                                  exact hrtLin rl.rhs _ rt hP0Lin hrt x s0 (by rw [hcl]; exact List.mem_cons_self ..)
                    cases hlhs : rl.lhs with
                    | shallow a args =>
                        unfold satRuleTrans at hrule; rw [hlhs] at hrule
                        rw [List.mem_singleton.mp hrule]
                        refine And.intro (hbase.1 (embed rl.src)) (fun cs hcs => ?_)
                        match List.mem_map.mp hcs with
                        | Exists.intro u (And.intro _ heq) => subst heq; exact hargInfo u
                    | deep a leftArgs lookRoot lookArgs rightArgs =>
                        unfold satRuleTrans at hrule; rw [hlhs] at hrule; dsimp only at hrule
                        have hrtVal := (enumRunTrees_sound cur rl.rhs _ rt hrt).2
                        have hdeepLin : Membership.mem (linRawUniv sys A)
                            (RawSatState.deep idx (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                              (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val))) := by
                          have hordLe : sys.sym.ord lookRoot <= satMaxOrd sys A :=
                            Nat.le_trans (sys.sym_order_le lookRoot) (Nat.le_max_left _ _)
                          let ord := sys.sym.ord lookRoot
                          let gap := satMaxOrd sys A - ord
                          refine linRawPrefix_mono sys A (Nat.sub_le _ _) _
                            (mem_linRawPrefix_of_layer sys A gap _ ?_)
                          unfold linRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hordLe]
                          refine List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro (idx, rl)
                            (And.intro ((mem_indexedRules_iff sys idx rl).mpr (Exists.intro hi hrlIdx)) ?_)))
                          dsimp only; rw [hlhs]; simp only [beq_self_eq_true, ite_true, List.mem_map]
                          refine Exists.intro ((leftArgs ++ rightArgs).map
                              (fun u => (satArgStateSet sys A rl.rhs rt u).map Subtype.val)) (And.intro ?_ ?_)
                          . rw [mem_listProd_iff]; unfold linOuterArgCands; rw [hlhs, RuleLHS.outerArgs]
                            refine listRel_map_map Membership.mem _ _ (leftArgs ++ rightArgs) (fun u hu => ?_)
                            have hwfBnd := hwf.2.2.2.2.1
                            unfold AOTPSRule.WellFormed at hwf; rw [hlhs] at hwf
                            have huIs := hwf.2.2.2.2.2.1 u hu
                            have huOrd := hwf.2.2.2.2.2.2.2 u hu
                            have hx_lhs : forall x : OVar, Membership.mem (leftArgs ++ rightArgs) (.var x) ->
                                rl.lhs.toTerm.hasVar x := by
                              intro x hmx; rw [hlhs]
                              simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                              cases List.mem_append.mp hmx with
                              | inl hL =>
                                  exact Exists.intro (Term.var x)
                                    (And.intro (List.mem_append_left _ (List.mem_append_left _ hL)) (by simp))
                              | inr hR =>
                                  exact Exists.intro (Term.var x) (And.intro (List.mem_append_right _ hR) (by simp))
                            cases hrgB : relGroundB u rl.rhs with
                            | true =>
                                simp only [ite_true, List.mem_singleton]
                                rw [satArgStateSet_eq_patChildSet_of_relGround sys A rl.rhs rt u
                                  ((relGroundB_eq_true_iff u rl.rhs).mp hrgB)]
                                cases u with
                                | var x =>
                                    have hxb := hwfBnd x (hx_lhs x hu)
                                    dsimp only [patChildSet]; rw [dite_eq_left hxb]; rfl
                                | app c cs =>
                                    have hsub : Subterm rl.lhs.toTerm (.app c cs) := by
                                      rw [hlhs]; dsimp only [RuleLHS.toTerm]
                                      refine (strictSubterm_app_iff.mpr (Exists.intro (.app c cs)
                                        (And.intro ?_ (Subterm.refl _)))).toSubterm
                                      cases List.mem_append.mp hu with
                                      | inl hL => exact List.mem_append_left _ (List.mem_append_left _ hL)
                                      | inr hR => exact List.mem_append_right _ hR
                                    have hct : (lhsPatSubterms sys).contains (.app c cs) = true :=
                                      List.contains_iff_mem.mpr (mem_lhsPatSubterms_of_subterm sys hmemRl hsub rfl)
                                    dsimp only [patChildSet]; rw [dite_eq_left hct]; rfl
                            | false =>
                                simp only [Bool.false_eq_true, ite_false]
                                have hnrg : Not (RelGround u rl.rhs) := fun h => by
                                  have ht := (relGroundB_eq_true_iff u rl.rhs).mpr h; rw [hrgB] at ht; cases ht
                                cases u with
                                | app c cs =>
                                    cases huIs with
                                    | inl hv => match hv with | Exists.intro _ h => cases h
                                    | inr hrg => exact False.elim (hnrg hrg)
                                | var x =>
                                    have hgt : ord < x.order := Nat.lt_of_not_le (fun hle => hnrg (huOrd hle))
                                    have hgap_pos : 0 < gap := Nat.sub_pos_of_lt
                                      (Nat.lt_of_lt_of_le hgt (Nat.le_trans (hwfBnd x (hx_lhs x hu))
                                        (Nat.le_max_left _ _)))
                                    have hargLen := (hargInfo (.var x)).1
                                    have hargLin := (hargInfo (.var x)).2
                                    cases hset : satArgStateSet sys A rl.rhs rt (.var x) with
                                    | nil => exact List.mem_cons_self ..
                                    | cons s0 ss =>
                                        cases ss with
                                        | cons _ _ => rw [hset] at hargLen; cases hargLen with | step h => cases h
                                        | nil =>
                                            refine List.mem_cons_of_mem [] (List.mem_map.mpr (Exists.intro s0.1
                                              (And.intro ?_ rfl)))
                                            rw [List.mem_filter]
                                            have hs0Mem : Membership.mem (satVarStateSet sys A rl.rhs rt x) s0 := by
                                              have hset' : satVarStateSet sys A rl.rhs rt x = [s0] := hset
                                              rw [hset']; exact List.mem_cons_self ..
                                            have hs0Ord : rawSatOrd sys A s0.1 = x.order :=
                                              satVarStateSet_ord sys A hcurOrd hrtVal x s0 hs0Mem
                                            have hordGe : satMaxOrd sys A - (gap - 1) <= rawSatOrd sys A s0.1 := by
                                              rw [hs0Ord]
                                              have h1 : (ord + 1) + (gap - 1) = satMaxOrd sys A :=
                                                (Nat.add_assoc ord 1 (gap - 1)).trans
                                                  ((congrArg (fun y => ord + y)
                                                    ((Nat.add_comm 1 (gap - 1)).trans
                                                      (Nat.sub_add_cancel hgap_pos))).trans
                                                    ((Nat.add_comm ord gap).trans
                                                      (Nat.sub_add_cancel hordLe)))
                                              rw [Nat.sub_eq_of_eq_add h1.symm]; exact hgt
                                            have hs0Prev : Membership.mem (match gap with
                                                | 0 => [] | g + 1 => linRawPrefix sys A g) s0.1 := by
                                              have hsucc : gap = (gap - 1) + 1 := (Nat.sub_add_cancel hgap_pos).symm
                                              have hm := mem_linRawPrefix_of_ord_ge sys A (gap - 1) (satMaxOrd sys A)
                                                s0.1 (Nat.le_trans (Nat.sub_le gap 1) (Nat.sub_le _ _))
                                                (Nat.le_refl _) hordGe
                                                (hargLin s0 (by rw [hset]; exact List.mem_cons_self ..))
                                              conv => arg 1; rw [hsucc]
                                              exact hm
                                            exact And.intro hs0Prev (beq_iff_eq.mpr hs0Ord)
                          . have hfuse : forall (f : Term Sigma OVar -> List (SatState sys A))
                                (g : List (SatState sys A) -> List (RawSatState Sigma P Q))
                                (xs : List (Term Sigma OVar)),
                                (xs.map f).map g = xs.map (fun x => g (f x)) := by
                              intro f g xs; induction xs with
                              | nil => rfl
                              | cons _ _ ihx => exact congrArg (List.cons _) ihx
                            refine congrArg (RawSatState.deep idx) ?_
                            exact (hfuse (satArgStateSet sys A rl.rhs rt) (List.map Subtype.val)
                              (leftArgs ++ rightArgs)).symm.trans
                              (congrArg (List.map (List.map Subtype.val)) (List.map_append ..))
                        cases hopt : mkSatStateOpt sys A (RawSatState.deep idx
                            (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                              (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val))) with
                        | none => rw [hopt] at hrule; cases hrule
                        | some deepQ =>
                            rw [hopt] at hrule
                            have hdeepQVal : deepQ.1 = RawSatState.deep idx
                                (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                                  (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val)) := by
                              dsimp only [mkSatStateOpt] at hopt; split at hopt
                              . injection hopt with heq; subst heq; rfl
                              . cases hopt
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
                            cases hrule with
                            | inl h1 =>
                                subst h1; refine And.intro (hbase.1 (embed rl.src)) (fun cs hcs => ?_)
                                simp only [List.mem_append, List.mem_map, List.mem_singleton] at hcs
                                cases hcs with
                                | inl h12 =>
                                    cases h12 with
                                    | inl hL =>
                                        match hL with | Exists.intro u (And.intro _ heq) => subst heq; exact hargInfo u
                                    | inr hD =>
                                        subst hD; refine And.intro (Nat.le_refl 1) (fun s hs => ?_)
                                        rw [List.mem_singleton.mp hs, hdeepQVal]; exact hdeepLin
                                | inr hR =>
                                    match hR with | Exists.intro u (And.intro _ heq) => subst heq; exact hargInfo u
                            | inr h2 =>
                                subst h2
                                refine And.intro (by rw [hdeepQVal]; exact hdeepLin) (fun cs hcs => ?_)
                                match List.mem_map.mp hcs with
                                | Exists.intro u (And.intro _ heq) => subst heq; exact hargInfo u
  intro tr htr
  exact hind tr ((mem_satAutB_iff_satTrans sys A embed hordMatch tr).mp htr)

/-- Per-layer cardinality bound on `linRawLayer sys A gap prev`: polynomial in `prev.length`. -/
theorem linRawLayer_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) :
    (linRawLayer sys A gap prev).length <=
      layerBaseCount sys A + sys.rules.length * (prev.length + 1) ^ (maxSymbolRank sys - 1) := by
  unfold linRawLayer
  refine Nat.le_trans (listDedup_length_le _) ?_
  rw [List.length_append, List.length_append, List.length_append]
  have h1 : ((FinAlpha.univ : List Q).filterMap (fun q =>
      if A.stateOrd q == satMaxOrd sys A - gap then some (RawSatState.orig (Sigma := Sigma) (P := P) q)
      else none)).length <=
      (FinAlpha.univ : List Q).length := filterMap_length_le _ _
  have h2 : (if satMaxOrd sys A - gap <= sys.orderBound then
      [RawSatState.univOrd (Sigma := Sigma) (P := P) (Q := Q) (satMaxOrd sys A - gap)] else []).length <= 1 := by
    split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  have h3 : ((lhsPatSubterms sys).filterMap (fun v =>
      if termOrder sys.sym v == satMaxOrd sys A - gap then
        some (RawSatState.pat (Sigma := Sigma) (P := P) (Q := Q) v)
      else none)).length <=
      (lhsPatSubterms sys).length := filterMap_length_le _ _
  have h4 : ((indexedRules sys).flatMap (fun pair =>
      match pair.2.lhs with
      | .shallow _ _ => []
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == satMaxOrd sys A - gap then
            (listProd (linOuterArgCands sys A prev pair.2)).map (fun args => RawSatState.deep pair.1 args)
          else [])).length <=
      sys.rules.length * (prev.length + 1) ^ (maxSymbolRank sys - 1) := by
    rw [flatMap_length, <- indexedRules_length sys]
    refine sum_map_le_mul _ _ (indexedRules sys) (fun pair hpair => ?_)
    cases pair with | mk idx rl =>
    have hmemRl : Membership.mem sys.rules rl := by
      match (mem_indexedRules_iff sys idx rl).mp hpair with
      | Exists.intro hi hrl => rw [<- hrl]; exact List.getElem_mem hi
    cases hlhs : rl.lhs with
    | shallow _ _ => exact Nat.zero_le _
    | deep a leftArgs lookRoot lookArgs rightArgs =>
        dsimp only; split
        . rw [list_map_length]
          have hfac : forall xs : List (List (RawSatState Sigma P Q)),
              Membership.mem (linOuterArgCands sys A prev rl) xs -> xs.length <= prev.length + 1 := by
            intro xs hxs; unfold linOuterArgCands at hxs
            match List.mem_map.mp hxs with
            | Exists.intro u (And.intro _ heq) =>
                rw [<- heq]; cases relGroundB u rl.rhs with
                | true => simp only [ite_true]; exact Nat.succ_le_succ (Nat.zero_le _)
                | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    cases u with
                    | app _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
                    | var x =>
                        rw [List.length_cons, list_map_length]
                        exact Nat.succ_le_succ (List.length_filter_le _ _)
          have hlp := listProd_length_le (c := prev.length + 1) (linOuterArgCands sys A prev rl) hfac
          have hlen : (linOuterArgCands sys A prev rl).length = rl.lhs.outerArgs.length :=
            list_map_length _ rl.lhs.outerArgs
          rw [hlen] at hlp
          exact Nat.le_trans hlp (Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le _))
            (deep_outerArgs_length_le sys hmemRl hlhs))
        . exact Nat.zero_le _
  unfold layerBaseCount
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

/-- Theorem 5 (linear non-deterministic `2`-EXPTIME state upper bound): the confined
    linear non-deterministic state universe `linRawUniv sys A` has cardinality bounded
    doubly-exponentially in `satMaxOrd sys A`. -/
theorem thm5_linear_nondet_state_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (linRawUniv sys A).length <=
      (layerBaseCount sys A + sys.rules.length + 1 + sys.rules.length + 2) ^
        ((maxSymbolRank sys - 1 + 2) ^ satMaxOrd sys A) := by
  let f : Nat -> Nat := fun g => (linRawPrefix sys A g).length + 1
  let B := layerBaseCount sys A + sys.rules.length + 1
  let R := sys.rules.length
  let d := maxSymbolRank sys - 1
  have h0 : f 0 <= B := by
    dsimp only [f, B, linRawPrefix]
    have h := linRawLayer_length_le sys A 0 []
    simp only [List.length_nil, Nat.zero_add, Nat.one_pow, Nat.mul_one] at h
    exact Nat.add_le_add_right h 1
  have hstep : forall g : Nat, f (g + 1) <= f g + B + R * (f g) ^ d := by
    intro g; dsimp only [f, linRawPrefix]
    rw [List.length_append]
    have hl := linRawLayer_length_le sys A (g + 1) (linRawPrefix sys A g)
    have hre : (linRawPrefix sys A g).length +
        (linRawLayer sys A (g + 1) (linRawPrefix sys A g)).length + 1 =
        ((linRawPrefix sys A g).length + 1) + (linRawLayer sys A (g + 1) (linRawPrefix sys A g)).length := by
      rw [Nat.add_right_comm]
    rw [hre]
    have hle1 : ((linRawPrefix sys A g).length + 1) +
        (linRawLayer sys A (g + 1) (linRawPrefix sys A g)).length <=
        ((linRawPrefix sys A g).length + 1) +
          (layerBaseCount sys A + R * ((linRawPrefix sys A g).length + 1) ^ d) :=
      Nat.add_le_add_left hl _
    rw [<- Nat.add_assoc] at hle1
    exact Nat.le_trans hle1 (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right _ R) (Nat.le_add_right _ 1)) _) _)
  have hb := poly_recurrence_bound f B R d h0 hstep (satMaxOrd sys A)
  exact Nat.le_trans (Nat.le_succ _) hb

/-- Finite universe of all non-deterministic transitions (`cs.length <= 1`) over a given state list. -/
def nonDetTransUniverse {Sigma alpha : Type} [FinAlpha Sigma] (sym : OrdSym Sigma)
    (states : List alpha) : List (ATATrans Sigma alpha) :=
  let singleOrEmpty : List (List alpha) := [] :: states.map (fun s => [s])
  states.flatMap (fun st =>
    (FinAlpha.univ : List Sigma).flatMap (fun a =>
      (listProd (List.replicate (sym.rank a) singleOrEmpty)).map
        (fun ch => { state := st, sym := a, children := ch })))

/-- Exact cardinality bound on `nonDetTransUniverse`: polynomial in `|states|` for fixed max rank `m`. -/
theorem nonDetTransUniverse_length_le {Sigma alpha : Type} [FinAlpha Sigma]
    (sym : OrdSym Sigma) (states : List alpha) (maxR : Nat)
    (hmax : forall a : Sigma, sym.rank a <= maxR) :
    (nonDetTransUniverse sym states).length <=
      states.length * (FinAlpha.univ : List Sigma).length * (states.length + 1) ^ maxR := by
  unfold nonDetTransUniverse
  rw [flatMap_length, Nat.mul_assoc]
  refine sum_map_le_mul _ _ states (fun st _ => ?_)
  rw [flatMap_length]
  refine sum_map_le_mul _ _ FinAlpha.univ (fun a _ => ?_)
  rw [list_map_length, listProd_replicate_length, List.length_cons, list_map_length]
  exact Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le _)) (hmax a)

/-- Every non-deterministic transition over `states` belongs to `nonDetTransUniverse sym states`. -/
theorem nonDet_trans_mem_universe {Sigma Q : Type} [FinAlpha Sigma]
    {sym : OrdSym Sigma} (states : List Q) (tr : ATATrans Sigma Q)
    (hst : Membership.mem states tr.state)
    (har : tr.children.length = sym.rank tr.sym)
    (hnd : forall cs, Membership.mem tr.children cs ->
      cs.length <= 1 /\ forall s, Membership.mem cs s -> Membership.mem states s) :
    Membership.mem (nonDetTransUniverse sym states) tr := by
  unfold nonDetTransUniverse
  rw [List.mem_flatMap]
  refine Exists.intro tr.state (And.intro hst ?_)
  rw [List.mem_flatMap]
  refine Exists.intro tr.sym (And.intro (FinAlpha.mem_univ tr.sym) ?_)
  rw [List.mem_map]
  refine Exists.intro tr.children (And.intro ?_ (by cases tr; rfl))
  refine (mem_listProd_replicate_iff _ (sym.rank tr.sym) tr.children).mpr (And.intro har (fun cs hcs => ?_))
  have hinfo := hnd cs hcs
  cases cs with
  | nil => exact List.mem_cons_self ..
  | cons s ss =>
      cases ss with
      | cons _ _ => have h := hinfo.1; cases h with | step h' => cases h'
      | nil =>
          exact List.mem_cons_of_mem [] (List.mem_map.mpr
            (Exists.intro s (And.intro (hinfo.2 s (List.mem_cons_self ..)) rfl)))

/-- Theorem 5 (transition cardinality bound): every distinct transition in `satAutB` for a
    linear non-deterministic AOTPS embeds into `nonDetTransUniverse sys.sym (linRawUniv sys A)`,
    yielding a doubly-exponential transition bound. -/
theorem thm5_linear_nondet_trans_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hndSys : IsNonDet sys) (hlinRhs : IsLinearRhs sys) (hndA : IsNonDetAut A) :
    (listDedup (satAutB sys A embed hordMatch).trans).length <=
      (linRawUniv sys A).length * (FinAlpha.univ : List Sigma).length *
        ((linRawUniv sys A).length + 1) ^ maxSymbolRank sys := by
  let proj : ATATrans Sigma (SatState sys A) -> ATATrans Sigma (RawSatState Sigma P Q) :=
    fun tr => { state := tr.state.1, sym := tr.sym, children := tr.children.map (List.map Subtype.val) }
  have hinj : forall t1 t2 : ATATrans Sigma (SatState sys A), proj t1 = proj t2 -> t1 = t2 := by
    intro t1 t2 heq
    cases t1 with | mk s1 a1 c1 =>
    cases t2 with | mk s2 a2 c2 =>
    dsimp only [proj] at heq
    injection heq with hs ha hc
    have hsEq : s1 = s2 := Subtype.ext hs
    have hcEq : c1 = c2 := by
      have hmapInj : forall (xs ys : List (List (SatState sys A))),
          xs.map (List.map Subtype.val) = ys.map (List.map Subtype.val) -> xs = ys := by
        intro xs; induction xs with
        | nil => intro ys h; cases ys <;> first | rfl | cases h
        | cons x xs ih =>
            intro ys h; cases ys with
            | nil => cases h
            | cons y ys =>
                change x.map Subtype.val :: xs.map (List.map Subtype.val) =
                    y.map Subtype.val :: ys.map (List.map Subtype.val) at h
                injection h with h1 h2
                have hxy : x = y := by
                  have hsub : forall (u v : List (SatState sys A)),
                      u.map Subtype.val = v.map Subtype.val -> u = v := by
                    intro u; induction u with
                    | nil => intro v hv; cases v <;> first | rfl | cases hv
                    | cons u1 us ihu =>
                        intro v hv; cases v with
                        | nil => cases hv
                        | cons v1 vs =>
                            change u1.val :: us.map Subtype.val = v1.val :: vs.map Subtype.val at hv
                            injection hv with hv1 hv2
                            rw [Subtype.ext hv1, ihu vs hv2]
                  exact hsub x y h1
                rw [hxy, ih ys h2]
      exact hmapInj c1 c2 hc
    rw [hsEq, ha, hcEq]
  have hndMap : ((listDedup (satAutB sys A embed hordMatch).trans).map proj).Nodup := by
    have hgen : forall xs : List (ATATrans Sigma (SatState sys A)), xs.Nodup -> (xs.map proj).Nodup := by
      intro xs hnd; induction xs with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
          have hc := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hc.2))
          match List.mem_map.mp hm with
          | Exists.intro y (And.intro hy hyEq) =>
              have hxy := hinj y x hyEq; subst hxy; exact hc.1 hy
    exact hgen _ (nodup_listDedup _)
  have hsub : SetSub ((listDedup (satAutB sys A embed hordMatch).trans).map proj)
      (nonDetTransUniverse sys.sym (linRawUniv sys A)) := by
    intro ptr hptr
    match List.mem_map.mp hptr with
    | Exists.intro tr (And.intro htr heq) =>
        subst heq
        have htrB : Membership.mem (satAutB sys A embed hordMatch).trans tr := (mem_listDedup_iff _ _).mp htr
        have hconf := linear_nondet_confined_to_linRawUniv sys A embed hordMatch hndSys hlinRhs hndA tr htrB
        refine nonDet_trans_mem_universe (linRawUniv sys A) (proj tr) hconf.1
          ((list_map_length (fun l : List (SatState sys A) => l.map Subtype.val) tr.children).trans
            ((satAutB sys A embed hordMatch).trans_arity tr htrB))
          (fun cs hcs => ?_)
        match List.mem_map.mp hcs with
        | Exists.intro cs0 (And.intro hcs0 hcsEq) =>
            subst hcsEq
            refine And.intro (Nat.le_trans (Nat.le_of_eq
              (list_map_length (alpha := SatState sys A) Subtype.val cs0)) (hconf.2 cs0 hcs0).1) (fun r hr => ?_)
            match List.mem_map.mp hr with
            | Exists.intro s (And.intro hs hseq) => subst hseq; exact (hconf.2 cs0 hcs0).2 s hs
  have hle := (nodup_sub_length_le _ _ hndMap hsub).1
  rw [list_map_length] at hle
  exact Nat.le_trans hle (nonDetTransUniverse_length_le sys.sym (linRawUniv sys A)
    (maxSymbolRank sys) (sym_rank_le_maxSymbolRank sys))

/-! ## Section 2: Shallow, Unary, and Polynomial Non-Deterministic Bounds (`Theorems 6 and 7`) -/

/-- A system `sys` is shallow when it contains no deep rules. -/
def IsShallow {Sigma P : Type} (sys : AOTPS Sigma P) : Prop :=
  forall rl : AOTPSRule sys.sym P, Membership.mem sys.rules rl -> rl.lhs.isDeep = false

/-- A system `sys` is unary when every alphabet symbol has rank at most `1`. -/
def IsUnary {Sigma P : Type} (sys : AOTPS Sigma P) : Prop :=
  forall a : Sigma, sys.sym.rank a <= 1

/-- Every shallow AOTPS produces zero deep states in `satRawLayer`, yielding a linear state
    universe bound with zero exponential blowup. -/
theorem thm6_shallow_state_bound {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (hsh : IsShallow sys) :
    (satStateAllList sys A).length <=
      (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length := by
  rw [satStateAllList_length_eq]
  let pool : List (RawSatState Sigma P Q) :=
    (FinAlpha.univ : List Q).map .orig ++
    (List.range (sys.orderBound + 1)).map .univOrd ++
    (lhsPatSubterms sys).map .pat
  have hsub : SetSub (satRawUniv sys A) pool := by
    have hlayer : forall g prev s, Membership.mem (satRawLayer sys A g prev) s -> Membership.mem pool s := by
      intro g prev s hs
      unfold satRawLayer at hs; rw [mem_listDedup_iff] at hs
      simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hs
      cases hs with
      | inl h1 =>
          cases h1 with
          | inl h2 =>
              cases h2 with
              | inl hOrig =>
                  match hOrig with
                  | Exists.intro q (And.intro _ hq) =>
                      split at hq
                      . injection hq with hsq; subst hsq
                        refine List.mem_append_left _ (List.mem_append_left _ ?_)
                        exact List.mem_map.mpr (Exists.intro q (And.intro (FinAlpha.mem_univ q) rfl))
                      . cases hq
              | inr hUniv =>
                  split at hUniv
                  . next hle =>
                      rw [List.mem_singleton.mp hUniv]
                      refine List.mem_append_left _ (List.mem_append_right _ ?_)
                      exact List.mem_map.mpr (Exists.intro (satMaxOrd sys A - g)
                        (And.intro (List.mem_range.mpr (Nat.lt_succ_of_le hle)) rfl))
                  . cases hUniv
          | inr hPat =>
              match hPat with
              | Exists.intro v (And.intro hv hvo) =>
                  split at hvo
                  . injection hvo with hsv; subst hsv
                    exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro v (And.intro hv rfl)))
                  . cases hvo
      | inr hDeep =>
          match hDeep with
          | Exists.intro pair (And.intro hpair hrest) =>
              cases pair with | mk idx rl =>
              have hmemRl : Membership.mem sys.rules rl := by
                match (mem_indexedRules_iff sys idx rl).mp hpair with
                | Exists.intro hi hrl => rw [<- hrl]; exact List.getElem_mem hi
              cases hlhs : rl.lhs with
              | shallow _ _ => rw [hlhs] at hrest; cases hrest
              | deep _ _ _ _ _ =>
                  have hd := hsh rl hmemRl; rw [hlhs] at hd; cases hd
    have hpref : forall g, SetSub (satRawPrefix sys A g) pool := by
      intro g; induction g with
      | zero => exact hlayer 0 []
      | succ g ih =>
          intro s hs; cases List.mem_append.mp hs with
          | inl hp => exact ih s hp
          | inr hl => exact hlayer (g + 1) _ s hl
    exact hpref (satMaxOrd sys A)
  have hle := (nodup_sub_length_le (satRawUniv sys A) pool
    (nodup_satRawPrefix sys A (satMaxOrd sys A) (Nat.le_refl _)) hsub).1
  have hplen : pool.length =
      (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length := by
    dsimp only [pool]
    rw [List.length_append, List.length_append, list_map_length, list_map_length, list_map_length,
      List.length_range]
  rw [hplen] at hle; exact hle

/-- Theorem 6 (shallow `EXPTIME` transition upper bound): `satAutB` on any shallow AOTPS has
    singly-exponential transition count bounded directly by `2 ^ (maxRank * S)`. -/
theorem thm6_shallow_trans_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hsh : IsShallow sys) :
    let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length
    (satAutB sys A embed hordMatch).trans.length <=
      (satAut0 sys A).trans.length + S * (FinAlpha.univ : List Sigma).length * (2 ^ S) ^ maxSymbolRank sys := by
  intro S
  refine Nat.le_trans (satAutB_trans_length_le sys A embed hordMatch) (Nat.add_le_add_left ?_ _)
  have hS := thm6_shallow_state_bound sys A hsh
  refine Nat.le_trans (satFuelBound_le_pow sys A) ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hS)
    (nat_pow_le_pow_left (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hS) (maxSymbolRank sys))

/-- Every unary AOTPS has `outerArgs = []` on every deep rule, yielding a linear state
    universe bound `|Q| + (n + 1) + |lhsPatSubterms| + |R|`. -/
theorem thm6_unary_state_bound {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (hun : IsUnary sys) :
    (satStateAllList sys A).length <=
      (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length +
        sys.rules.length := by
  rw [satStateAllList_length_eq]
  let pool : List (RawSatState Sigma P Q) :=
    (FinAlpha.univ : List Q).map .orig ++
    (List.range (sys.orderBound + 1)).map .univOrd ++
    (lhsPatSubterms sys).map .pat ++
    (List.range sys.rules.length).map (fun idx => RawSatState.deep idx [])
  have hsub : SetSub (satRawUniv sys A) pool := by
    have hlayer : forall g prev s, Membership.mem (satRawLayer sys A g prev) s -> Membership.mem pool s := by
      intro g prev s hs
      unfold satRawLayer at hs; rw [mem_listDedup_iff] at hs
      simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hs
      cases hs with
      | inl h1 =>
          cases h1 with
          | inl h2 =>
              cases h2 with
              | inl hOrig =>
                  match hOrig with
                  | Exists.intro q (And.intro _ hq) =>
                      split at hq
                      . injection hq with hsq; subst hsq
                        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
                        exact List.mem_map.mpr (Exists.intro q (And.intro (FinAlpha.mem_univ q) rfl))
                      . cases hq
              | inr hUniv =>
                  split at hUniv
                  . next hle =>
                      rw [List.mem_singleton.mp hUniv]
                      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
                      exact List.mem_map.mpr (Exists.intro (satMaxOrd sys A - g)
                        (And.intro (List.mem_range.mpr (Nat.lt_succ_of_le hle)) rfl))
                  . cases hUniv
          | inr hPat =>
              match hPat with
              | Exists.intro v (And.intro hv hvo) =>
                  split at hvo
                  . injection hvo with hsv; subst hsv
                    exact List.mem_append_left _ (List.mem_append_right _
                      (List.mem_map.mpr (Exists.intro v (And.intro hv rfl))))
                  . cases hvo
      | inr hDeep =>
          match hDeep with
          | Exists.intro pair (And.intro hpair hrest) =>
              cases pair with | mk idx rl =>
              match (mem_indexedRules_iff sys idx rl).mp hpair with
              | Exists.intro hi hrl =>
                  have hmemRl : Membership.mem sys.rules rl := by rw [<- hrl]; exact List.getElem_mem hi
                  cases hlhs : rl.lhs with
                  | shallow _ _ => rw [hlhs] at hrest; cases hrest
                  | deep a leftArgs lookRoot lookArgs rightArgs =>
                      rw [hlhs] at hrest; dsimp only at hrest
                      split at hrest
                      . have hwf := (sys.rules_wf rl hmemRl).1
                        rw [hlhs, RuleLHS.toTerm] at hwf
                        cases hwf with
                        | app hlen _ =>
                            have hle1 : (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).length <= 1 := by
                              rw [hlen]; exact hun a
                            simp only [List.length_append, List.length_singleton] at hle1
                            have hzero : leftArgs.length + rightArgs.length = 0 := by
                              rw [Nat.add_right_comm] at hle1
                              exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle1)
                            have hlz : leftArgs = [] := List.eq_nil_of_length_eq_zero
                              (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hzero)))
                            have hrz : rightArgs = [] := List.eq_nil_of_length_eq_zero
                              (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hzero)))
                            have hcands : deepOuterArgCands sys A prev rl = [] := by
                              unfold deepOuterArgCands; rw [hlhs, RuleLHS.outerArgs, hlz, hrz]; rfl
                            rw [hcands] at hrest
                            simp only [listProd, List.map_cons, List.map_nil, List.mem_singleton] at hrest
                            subst hrest
                            exact List.mem_append_right _ (List.mem_map.mpr
                              (Exists.intro idx (And.intro (List.mem_range.mpr hi) rfl)))
                      . cases hrest
    have hpref : forall g, SetSub (satRawPrefix sys A g) pool := by
      intro g; induction g with
      | zero => exact hlayer 0 []
      | succ g ih =>
          intro s hs; cases List.mem_append.mp hs with
          | inl hp => exact ih s hp
          | inr hl => exact hlayer (g + 1) _ s hl
    exact hpref (satMaxOrd sys A)
  have hle := (nodup_sub_length_le (satRawUniv sys A) pool
    (nodup_satRawPrefix sys A (satMaxOrd sys A) (Nat.le_refl _)) hsub).1
  have hplen : pool.length =
      (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length +
        sys.rules.length := by
    dsimp only [pool]
    rw [List.length_append, List.length_append, List.length_append,
      list_map_length, list_map_length, list_map_length, list_map_length,
      List.length_range, List.length_range]
  rw [hplen] at hle; exact hle

/-- Theorem 6 (unary `EXPTIME` transition upper bound): `satAutB` on any unary AOTPS has
    singly-exponential transition count bounded directly by `S * |Sigma| * 2 ^ S`. -/
theorem thm6_unary_trans_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hun : IsUnary sys) :
    let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) +
      (lhsPatSubterms sys).length + sys.rules.length
    (satAutB sys A embed hordMatch).trans.length <=
      (satAut0 sys A).trans.length + S * (FinAlpha.univ : List Sigma).length * 2 ^ S := by
  intro S
  refine Nat.le_trans (satAutB_trans_length_le sys A embed hordMatch) (Nat.add_le_add_left ?_ _)
  have hS := thm6_unary_state_bound sys A hun
  have hmax1 : maxSymbolRank sys <= 1 := by
    have hgen : forall xs : List Nat, (forall n, Membership.mem xs n -> n <= 1) -> listMax xs <= 1 := by
      intro xs hxs; induction xs with
      | nil => exact Nat.zero_le 1
      | cons n ns ih =>
          dsimp only [listMax]
          exact Nat.max_le.mpr (And.intro (hxs n (List.mem_cons_self ..))
            (ih (fun m hm => hxs m (List.mem_cons_of_mem n hm))))
    refine hgen _ (fun n hn => ?_)
    match List.mem_map.mp hn with
    | Exists.intro a (And.intro _ heq) => rw [<- heq]; exact hun a
  refine Nat.le_trans (satFuelBound_le_pow sys A) ?_
  have hpow : (2 ^ (satStateAllList sys A).length) ^ maxSymbolRank sys <= 2 ^ S := by
    have hposPow : 0 < 2 ^ (satStateAllList sys A).length := Nat.pow_pos (Nat.zero_lt_succ 1)
    have h1 : (2 ^ (satStateAllList sys A).length) ^ maxSymbolRank sys <=
        (2 ^ (satStateAllList sys A).length) ^ 1 := Nat.pow_le_pow_right hposPow hmax1
    rw [Nat.pow_one] at h1
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hS)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hS) hpow

/-- Every well-arity term over a unary signature (`rank <= 1`) has at most one variable
    occurrence, hence is automatically linear. -/
theorem unary_term_varList_length_le_one {Sigma : Type} {sym : OrdSym Sigma}
    (hun : forall a : Sigma, sym.rank a <= 1) :
    forall t : Term Sigma OVar, t.WellArity sym.rank -> t.varList.length <= 1 := by
  intro t; induction t using Term.ind with
  | hvar x => intro _; rw [Term.varList_var]; exact Nat.le_refl 1
  | happ a ts ih =>
      intro hwa; cases hwa with
      | app hlen hsub =>
          rw [Term.varList_app]
          have hle1 : ts.length <= 1 := by rw [hlen]; exact hun a
          cases ts with
          | nil => exact Nat.zero_le 1
          | cons u us =>
              cases us with
              | cons _ _ => cases hle1 with | step h => cases h
              | nil =>
                  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  exact ih u (List.mem_cons_self ..) (hsub u (List.mem_cons_self ..))

/-- Every unary AOTPS automatically satisfies `IsLinearRhs` (no separate linearity assumption needed). -/
theorem unary_implies_linearRhs {Sigma P : Type} (sys : AOTPS Sigma P) (hun : IsUnary sys) :
    IsLinearRhs sys := by
  intro rl hrl
  have hlen := unary_term_varList_length_le_one hun rl.rhs (sys.rules_wf rl hrl).2.1
  unfold IsLinearTerm
  cases hvl : rl.rhs.varList with
  | nil => exact List.nodup_nil
  | cons x xs =>
      cases xs with
      | nil => exact List.nodup_cons.mpr (And.intro (fun h => False.elim (List.not_mem_nil h)) List.nodup_nil)
      | cons _ _ => rw [hvl] at hlen; cases hlen with | step h => cases h

/-- Theorem 7 (unary non-deterministic `PTIME` bound, unconditional): for any unary
    non-deterministic AOTPS and non-deterministic `A`, `satAutB` is non-deterministic with
    linear state count `S` and quadratic transition count `<= S * |Sigma| * (S + 1)`. -/
theorem thm7_unary_nondet_poly {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hun : IsUnary sys) (hndSys : IsNonDet sys) (hndA : IsNonDetAut A) :
    let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) +
      (lhsPatSubterms sys).length + sys.rules.length
    IsNonDetAut (satAutB sys A embed hordMatch) /\
    (satStateAllList sys A).length <= S /\
    (listDedup (satAutB sys A embed hordMatch).trans).length <=
      S * (FinAlpha.univ : List Sigma).length * (S + 1) := by
  intro S
  have hlin := unary_implies_linearRhs sys hun
  have hndB := linear_nondet_preserves_nondet sys A embed hordMatch hndSys hlin hndA
  have hS := thm6_unary_state_bound sys A hun
  refine And.intro hndB (And.intro hS ?_)
  have hsub : SetSub (listDedup (satAutB sys A embed hordMatch).trans)
      (nonDetTransUniverse sys.sym (satStateAllList sys A)) := by
    intro tr htr
    have htrB := (mem_listDedup_iff _ _).mp htr
    exact nonDet_trans_mem_universe (satStateAllList sys A) tr (mem_satStateAllList sys A tr.state)
      ((satAutB sys A embed hordMatch).trans_arity tr htrB)
      (fun cs hcs => And.intro (hndB tr htrB cs hcs) (fun s _ => mem_satStateAllList sys A s))
  have hle := (nodup_sub_length_le _ _ (nodup_listDedup _) hsub).1
  have hu := nonDetTransUniverse_length_le sys.sym (satStateAllList sys A) 1 hun
  rw [Nat.pow_one] at hu
  exact Nat.le_trans hle (Nat.le_trans hu
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hS) (Nat.add_le_add_right hS 1)))

/-- Theorem 7 (shallow linear non-deterministic fixed-rank `PTIME` bound): for any shallow,
    linear, non-deterministic AOTPS of rank at most `m` and non-deterministic `A`, `satAutB`
    is non-deterministic with linear state count `S` and polynomial transition count
    `<= S * |Sigma| * (S + 1) ^ m`. -/
theorem thm7_shallow_linear_nondet_poly {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (hsh : IsShallow sys) (hlin : IsLinearRhs sys) (hndSys : IsNonDet sys) (hndA : IsNonDetAut A)
    (m : Nat) (hm : forall a : Sigma, sys.sym.rank a <= m) :
    let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length
    IsNonDetAut (satAutB sys A embed hordMatch) /\
    (satStateAllList sys A).length <= S /\
    (listDedup (satAutB sys A embed hordMatch).trans).length <=
      S * (FinAlpha.univ : List Sigma).length * (S + 1) ^ m := by
  intro S
  have hndB := linear_nondet_preserves_nondet sys A embed hordMatch hndSys hlin hndA
  have hS := thm6_shallow_state_bound sys A hsh
  refine And.intro hndB (And.intro hS ?_)
  have hsub : SetSub (listDedup (satAutB sys A embed hordMatch).trans)
      (nonDetTransUniverse sys.sym (satStateAllList sys A)) := by
    intro tr htr
    have htrB := (mem_listDedup_iff _ _).mp htr
    exact nonDet_trans_mem_universe (satStateAllList sys A) tr (mem_satStateAllList sys A tr.state)
      ((satAutB sys A embed hordMatch).trans_arity tr htrB)
      (fun cs hcs => And.intro (hndB tr htrB cs hcs) (fun s _ => mem_satStateAllList sys A s))
  have hle := (nodup_sub_length_le _ _ (nodup_listDedup _) hsub).1
  have hu := nonDetTransUniverse_length_le sys.sym (satStateAllList sys A) m hm
  exact Nat.le_trans hle (Nat.le_trans hu
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hS) (nat_pow_le_pow_left (Nat.add_le_add_right hS 1) m)))

/-! ### Concrete Negative Control: Non-Linear Shallow Non-Deterministic Rules Introduce Alternation -/

/-- Three-symbol alphabet `{wrap, pair, leaf}` witnessing alternation in non-linear shallow
    non-deterministic saturation (`wrap(x) -> pair(x, x)`). -/
inductive NcSym : Type where
  -- Unary wrapper symbol of rank 1, order 0.
  | wrap : NcSym
  -- Binary pairing symbol of rank 2, order 0.
  | pair : NcSym
  -- Constant leaf symbol of rank 0, order 0.
  | leaf : NcSym
  deriving DecidableEq

/- Finite alphabet instance for `NcSym`. -/
local instance instFinAlphaNcSym : FinAlpha NcSym where
  univ := [NcSym.wrap, NcSym.pair, NcSym.leaf]
  mem_univ := fun s => by cases s <;> decide
  nodup_univ := by decide

/-- Four automaton states `{p, q, s1, s2}` for the shallow non-linear alternation witness. -/
inductive NcState : Type where
  -- Source control location `p`.
  | p : NcState
  -- Target control location `q`.
  | q : NcState
  -- First distinct leaf-checking state `s1`.
  | s1 : NcState
  -- Second distinct leaf-checking state `s2`.
  | s2 : NcState
  deriving DecidableEq

/- Finite alphabet instance for `NcState`. -/
local instance instFinAlphaNcState : FinAlpha NcState where
  univ := [NcState.p, NcState.q, NcState.s1, NcState.s2]
  mem_univ := fun s => by cases s <;> decide
  nodup_univ := by decide

/-- Ordered signature for the shallow non-linear witness (`rank wrap = 1`, `rank pair = 2`). -/
def ncOrdSym : OrdSym NcSym where
  rank := fun s => match s with | .wrap => 1 | .pair => 2 | .leaf => 0
  ord := fun _ => 0

/-- Shallow, non-deterministic, non-linear AOTPS with single rule `p, wrap(x) -> {q}, pair(x, x)`. -/
def ncShallowNonLinSys : AOTPS NcSym NcState where
  orderBound := 0
  sym := ncOrdSym
  sym_order_le := fun _ => Nat.le_refl 0
  rules := [{ src := NcState.p
              lhs := RuleLHS.shallow NcSym.wrap [Term.var (OVar.mk 0 0)]
              dst := [NcState.q]
              rhs := Term.app NcSym.pair [Term.var (OVar.mk 0 0), Term.var (OVar.mk 0 0)] }]
  rules_wf := fun rl hrl => by
    rw [List.mem_singleton.mp hrl]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
    . exact Term.WellArity.app rfl (fun u hu => by rw [List.mem_singleton.mp hu]; exact Term.WellArity.var _)
    . exact Term.WellArity.app rfl (fun u hu => by
        cases List.mem_cons.mp hu with
        | inl h => subst h; exact Term.WellArity.var _
        | inr h => rw [List.mem_singleton.mp h]; exact Term.WellArity.var _)
    . dsimp only [IsLinearTerm, RuleLHS.toTerm]
      rw [Term.varList_app, List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_var]
      decide
    . intro x hx
      simp only [Term.hasVar, Term.varList_app, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Term.varList_var, List.mem_append, List.mem_singleton] at hx
      have hxEq : x = OVar.mk 0 0 := by cases hx with | inl h => exact h | inr h => exact h
      subst hxEq
      simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Term.varList_var, List.mem_singleton]
    . intro x hx
      simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Term.varList_var, List.mem_singleton] at hx
      subst hx; exact Nat.le_refl 0
    . intro u hu; rw [List.mem_singleton.mp hu]; exact Or.inl (Exists.intro (OVar.mk 0 0) rfl)

/-- Non-deterministic target automaton `q --pair--> {s1}, {s2}` with `s1 --leaf-->`, `s2 --leaf-->`. -/
def ncNonDetAut : AltTreeAutomaton ncOrdSym NcState where
  stateOrd := fun _ => 0
  trans :=
    [ { state := NcState.q, sym := NcSym.pair, children := [[NcState.s1], [NcState.s2]] },
      { state := NcState.s1, sym := NcSym.leaf, children := [] },
      { state := NcState.s2, sym := NcSym.leaf, children := [] } ]
  trans_arity := fun tr htr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
    cases htr with
    | inl h => rw [h]; rfl
    | inr h => cases h with | inl h1 => rw [h1]; rfl | inr h2 => rw [h2]; rfl
  trans_ordered := fun _ _ => rfl

/- Local `DecidableEq` specialization for `SatState ncShallowNonLinSys ncNonDetAut`. -/
local instance instDecidableEqNcSatState : DecidableEq (SatState ncShallowNonLinSys ncNonDetAut) :=
  instDecidableEqSatState ncShallowNonLinSys ncNonDetAut

/- Local `FinAlpha` specialization for `SatState ncShallowNonLinSys ncNonDetAut`. -/
local instance instFinAlphaNcSatState : FinAlpha (SatState ncShallowNonLinSys ncNonDetAut) :=
  instFinAlphaSatState ncShallowNonLinSys ncNonDetAut

/-- Order matching for the shallow non-linear negative control. -/
theorem nc_ordMatch : forall rl : AOTPSRule ncOrdSym NcState,
    Membership.mem ncShallowNonLinSys.rules rl ->
    ncNonDetAut.stateOrd rl.src = rl.lhs.rootOrder ncOrdSym := fun _ _ => rfl

/-- Negative control witness for Theorem 7: `ncShallowNonLinSys` is shallow and non-deterministic
    and `ncNonDetAut` is non-deterministic, yet omitting `IsLinearRhs` causes `satAutB` to emit
    the alternating width-2 transition `p --wrap--> {s1, s2}`, breaking `IsNonDetAut`. -/
theorem thm7_shallow_nonlinear_alternates_nc :
    IsShallow ncShallowNonLinSys /\
    IsNonDet ncShallowNonLinSys /\
    IsNonDetAut ncNonDetAut /\
    Not (IsNonDetAut (satAutB ncShallowNonLinSys ncNonDetAut (fun s => s) nc_ordMatch)) := by
  refine And.intro (fun rl hrl => by rw [List.mem_singleton.mp hrl]; rfl)
    (And.intro (fun rl hrl => by rw [List.mem_singleton.mp hrl]; rfl) (And.intro ?_ ?_))
  . intro tr htr cs hcs
    simp only [ncNonDetAut, List.mem_cons, List.not_mem_nil, or_false] at htr
    cases htr with
    | inl h =>
        rw [h] at hcs; dsimp only at hcs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
        cases hcs with | inl h1 => rw [h1]; exact Nat.le_refl 1 | inr h2 => rw [h2]; exact Nat.le_refl 1
    | inr h => cases h with | inl h1 => rw [h1] at hcs; cases hcs | inr h2 => rw [h2] at hcs; cases hcs
  . intro hndB
    let B := satAutB ncShallowNonLinSys ncNonDetAut (fun s => s) nc_ordMatch
    let s1 := origSat ncShallowNonLinSys ncNonDetAut NcState.s1
    let s2 := origSat ncShallowNonLinSys ncNonDetAut NcState.s2
    let sq := origSat ncShallowNonLinSys ncNonDetAut NcState.q
    let trPair : ATATrans NcSym (SatState ncShallowNonLinSys ncNonDetAut) :=
      { state := sq, sym := NcSym.pair, children := [[s1], [s2]] }
    have htrPairInB : Membership.mem B.trans trPair := by
      refine satAut0_sub_satAutB ncShallowNonLinSys ncNonDetAut (fun s => s) nc_ordMatch trPair ?_
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      exact List.mem_map.mpr (Exists.intro
        { state := NcState.q, sym := NcSym.pair, children := [[NcState.s1], [NcState.s2]] }
        (And.intro (List.mem_cons_self ..) rfl))
    let rt : RunTree (SatState ncShallowNonLinSys ncNonDetAut) :=
      RunTree.node [sq] [RunTree.leaf [s1], RunTree.leaf [s2]]
    have hrtEnum : Membership.mem (enumRunTrees B [sq]
        (Term.app NcSym.pair [Term.var (OVar.mk 0 0), Term.var (OVar.mk 0 0)])) rt := by
      have hite : enumRunTrees B [sq]
          (Term.app NcSym.pair [Term.var (OVar.mk 0 0), Term.var (OVar.mk 0 0)]) =
          (listProd ([sq].map (fun p => B.trans.filter (fun tr => (tr.state == p) && (tr.sym == NcSym.pair))))).flatMap
            (fun chosen =>
              let childRoots := (List.range 2).map (fun j =>
                canonSet (chosen.flatMap (fun tr => tr.children.getD j [])))
              (listProd (enumRunTrees.enumList B childRoots
                [Term.var (OVar.mk 0 0), Term.var (OVar.mk 0 0)])).map (fun ts => RunTree.node [sq] ts)) := rfl
      rw [hite, List.mem_flatMap]
      refine Exists.intro [trPair] (And.intro ?_ ?_)
      . rw [mem_listProd_iff]; refine ListRel.cons ?_ ListRel.nil
        rw [List.mem_filter]; exact And.intro htrPairInB (by simp [trPair])
      . rw [List.mem_map]
        refine Exists.intro [RunTree.leaf [s1], RunTree.leaf [s2]] (And.intro ?_ rfl)
        rw [mem_listProd_iff]
        have hch0 : canonSet ([trPair].flatMap (fun t => t.children.getD 0 [])) = [s1] := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trPair, List.getD_cons_zero]
          exact canonSet_singleton s1
        have hch1 : canonSet ([trPair].flatMap (fun t => t.children.getD 1 [])) = [s2] := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trPair, List.getD_cons_succ,
            List.getD_cons_zero]
          exact canonSet_singleton s2
        have hrange : List.range 2 = [0, 1] := rfl
        simp only [hrange, List.map_cons, List.map_nil, hch0, hch1, enumRunTrees.enumList]
        refine ListRel.cons ?_ (ListRel.cons ?_ ListRel.nil)
        . dsimp only [enumRunTrees]; exact List.mem_cons_self ..
        . dsimp only [enumRunTrees]; exact List.mem_cons_self ..
    let rl0 : AOTPSRule ncOrdSym NcState :=
      { src := NcState.p
        lhs := RuleLHS.shallow NcSym.wrap [Term.var (OVar.mk 0 0)]
        dst := [NcState.q]
        rhs := Term.app NcSym.pair [Term.var (OVar.mk 0 0), Term.var (OVar.mk 0 0)] }
    let trWrap : ATATrans NcSym (SatState ncShallowNonLinSys ncNonDetAut) :=
      { state := origSat ncShallowNonLinSys ncNonDetAut NcState.p
        sym := NcSym.wrap
        children := [satArgStateSet ncShallowNonLinSys ncNonDetAut rl0.rhs rt (Term.var (OVar.mk 0 0))] }
    have htrWrapInB : Membership.mem B.trans trWrap := by
      refine satAutB_closed ncShallowNonLinSys ncNonDetAut (fun s => s) nc_ordMatch trWrap ?_
      unfold satStepTrans; rw [List.mem_flatMap]
      refine Exists.intro (0, rl0) (And.intro (List.mem_cons_self ..) ?_)
      rw [List.mem_flatMap]
      refine Exists.intro rt (And.intro hrtEnum ?_)
      exact List.mem_cons_self ..
    have hcsLe := hndB trWrap htrWrapInB
      (satArgStateSet ncShallowNonLinSys ncNonDetAut rl0.rhs rt (Term.var (OVar.mk 0 0)))
      (List.mem_cons_self ..)
    have hcolEq : collectVarStates (OVar.mk 0 0) rl0.rhs rt = [s1, s2] := by
      dsimp only [rl0, rt, collectVarStates, collectVarStates.collectList]; rfl
    have hargEq : satArgStateSet ncShallowNonLinSys ncNonDetAut rl0.rhs rt (Term.var (OVar.mk 0 0)) =
        canonSet [s1, s2] := by
      dsimp only [satArgStateSet, satVarStateSet]
      rw [hcolEq]
      have hne : (canonSet [s1, s2]).isEmpty = false := by
        cases hc : canonSet [s1, s2] with
        | nil =>
            have hm : Membership.mem (canonSet [s1, s2]) s1 :=
              (mem_canonSet_iff [s1, s2] s1).mpr (List.mem_cons_self ..)
            rw [hc] at hm; cases hm
        | cons _ _ => rfl
      rw [hne]; rfl
    rw [hargEq] at hcsLe
    have hs1m : Membership.mem (canonSet [s1, s2]) s1 :=
      (mem_canonSet_iff [s1, s2] s1).mpr (List.mem_cons_self ..)
    have hs2m : Membership.mem (canonSet [s1, s2]) s2 :=
      (mem_canonSet_iff [s1, s2] s2).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hne12 : Not (s1 = s2) := fun heq => by
      have hv := congrArg Subtype.val heq; cases hv
    cases hc : canonSet [s1, s2] with
    | nil => rw [hc] at hs1m; cases hs1m
    | cons a as =>
        cases as with
        | cons _ _ => rw [hc] at hcsLe; cases hcsLe with | step h => cases h
        | nil =>
            rw [hc] at hs1m hs2m
            have h1 := List.mem_singleton.mp hs1m
            have h2 := List.mem_singleton.mp hs2m
            exact hne12 (h1.trans h2.symm)

end PNP.ClementePSW15
