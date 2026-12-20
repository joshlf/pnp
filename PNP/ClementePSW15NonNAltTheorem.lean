/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15NonNAltCore

/-!
# Clemente-Parys-Salvati-Walukiewicz (2015) Non-`n`-Alternating Complexity Theorems (`Thms 4 & 15`)

Proves the tightened `(n - 2)`-EXPTIME state bound and `(n - 1)`-EXPTIME transition bound for
flat non-deterministic AOTPS saturation over non-`n`-alternating target automata (`Theorem 15`,
`Appendix B`), derives `(n - 1)`-EXPTIME control-state reachability (`Theorem 4`) via
positive-order control-location splitting, and establishes the universal semantics of the
distinguished order-`n` state `p^n` (`NonNAltWithPN`).
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Confinement of Saturation to `q2CanonUniv` (`Theorem 15`) -/

/-- Theorem 15 (confinement to `Q''_1`): for any flat non-deterministic AOTPS `sys` with
    `satMaxOrd sys A <= sys.orderBound` and `NonNAltBase A (satMaxOrd sys A) isPlus` with
    `embed p in Q_+`, every non-pattern transition of `satAutB` uses only states in
    `q2CanonUniv sys A`. -/
theorem thm15_q2_confinement {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl ->
      A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (isPlus : Q -> Bool)
    (hflat : IsFlat sys) (hndSys : IsNonDet sys)
    (hnn : NonNAltBase A (satMaxOrd sys A) isPlus)
    (hordLe : satMaxOrd sys A <= sys.orderBound)
    (hembedPlus : forall p : P, isPlus (embed p) = true) :
    forall tr : ATATrans Sigma (SatState sys A),
      Membership.mem (satAutB sys A embed hordMatch).trans tr ->
      isNonPatHead tr.state.1 = true ->
      Membership.mem (q2CanonUniv sys A) tr.state.1 /\
      (forall cs : List (SatState sys A), Membership.mem tr.children cs ->
        forall s : SatState sys A, Membership.mem cs s ->
          Membership.mem (q2CanonUniv sys A) s.1) := by
  have hbase := satAut0_nonpat_mem_q2CanonUniv sys A
  have hnnB := nonNAlt_satAutB_preserved sys A embed hordMatch (satMaxOrd sys A) isPlus
    hflat hndSys hnn hembedPlus
  have hind : forall tr, SatIndTrans sys A embed tr ->
      isNonPatHead tr.state.1 = true ->
      Membership.mem (q2CanonUniv sys A) tr.state.1 /\
      (forall cs, Membership.mem tr.children cs ->
        forall s, Membership.mem cs s -> Membership.mem (q2CanonUniv sys A) s.1) := by
    intro tr htr; induction htr with
    | @base tr0 h0 =>
        intro hnp
        dsimp only [satAut0] at h0; simp only [List.mem_append] at h0
        cases h0 with
        | inl h12 =>
            cases h12 with
            | inl hOrig =>
                match List.mem_map.mp hOrig with
                | Exists.intro trA (And.intro _ heq) =>
                    subst heq; refine And.intro (hbase.1 trA.state) (fun cs hcs s hs => ?_)
                    match List.mem_map.mp hcs with
                    | Exists.intro csA (And.intro _ hcsEq) =>
                        subst hcsEq; match List.mem_map.mp hs with
                        | Exists.intro q (And.intro _ hqEq) => subst hqEq; exact hbase.1 q
            | inr hUniv =>
                match List.mem_flatMap.mp hUniv with
                | Exists.intro m (And.intro _ hm) =>
                    split at hm
                    . next hmb =>
                        match List.mem_map.mp hm with
                        | Exists.intro b (And.intro _ heq) =>
                            subst heq; refine And.intro (hbase.2 m hmb) (fun cs hcs s hs => ?_)
                            rw [(List.mem_replicate.mp hcs).2] at hs; cases hs
                    . cases hm
        | inr hPat =>
            match List.mem_filterMap.mp hPat with
            | Exists.intro v (And.intro _ hv) =>
                cases v with
                | var _ => cases hv
                | app _ _ =>
                    dsimp only at hv; split at hv
                    . injection hv with heq; subst heq; cases hnp
                    . cases hv
    | @step cur hcurOrd hcurInd tr' hstep ih =>
        intro _
        have hcurSubB : SetSub cur.trans (satAutB sys A embed hordMatch).trans :=
          fun t ht => (mem_satAutB_iff_satTrans sys A embed hordMatch t).mpr (hcurInd t ht)
        have hcurNN : NonNAltSatTrans isPlus cur := fun t ht => hnnB t (hcurSubB t ht)
        have hcurQ2 : forall t, Membership.mem cur.trans t -> isNonPatHead t.state.1 = true ->
            forall cs, Membership.mem t.children cs -> forall s, Membership.mem cs s ->
              Membership.mem (q2CanonUniv sys A) s.1 := fun t ht hnp => (ih t ht hnp).2
        have hrtQ2 : forall (r : Term Sigma OVar) (P0 : List (SatState sys A))
            (rt : RunTree (SatState sys A)),
            (forall s, Membership.mem P0 s ->
              isNonPatHead s.1 = true /\ Membership.mem (q2CanonUniv sys A) s.1) ->
            Membership.mem (enumRunTrees cur P0 r) rt ->
            forall x s, Membership.mem (collectVarStates x r rt) s ->
              isNonPatHead s.1 = true /\ Membership.mem (q2CanonUniv sys A) s.1 := by
          intro r P0 rt hP0 hrt x s hs
          have hpool : forall t, Membership.mem cur.trans t ->
              forall cs, Membership.mem t.children cs -> forall s', Membership.mem cs s' ->
                (isNonPatHead t.state.1 = true ->
                  isNonPatHead s'.1 = true /\ Membership.mem (q2CanonUniv sys A) s'.1) :=
            fun t ht cs hcs s' hs' htnp =>
              And.intro ((hcurNN t ht htnp).1 cs hcs s' hs') (hcurQ2 t ht htnp cs hcs s' hs')
          have hgen : forall (r' : Term Sigma OVar) (P' : List (SatState sys A))
              (rt' : RunTree (SatState sys A)),
              (forall u, Membership.mem P' u ->
                isNonPatHead u.1 = true /\ Membership.mem (q2CanonUniv sys A) u.1) ->
              Membership.mem (enumRunTrees cur P' r') rt' ->
              forall u, Membership.mem (collectVarStates x r' rt') u ->
                isNonPatHead u.1 = true /\ Membership.mem (q2CanonUniv sys A) u.1 := by
            intro r'; induction r' using Term.ind with
            | hvar y =>
                intro P' rt' hP' hrt' u hu
                dsimp only [enumRunTrees] at hrt'; split at hrt'
                . rw [List.mem_singleton.mp hrt'] at hu; dsimp only [collectVarStates] at hu
                  cases hxy : (y == x) with
                  | true => rw [hxy] at hu; simp only [ite_true] at hu; exact hP' u hu
                  | false =>
                      rw [hxy] at hu; simp only [Bool.false_eq_true, ite_false] at hu; cases hu
                . cases hrt'
            | happ a rs ihr =>
                intro P' rt' hP' hrt' u hu
                dsimp only [enumRunTrees] at hrt'; split at hrt'
                . match List.mem_flatMap.mp hrt' with
                  | Exists.intro chosen (And.intro hch hmap) =>
                      match List.mem_map.mp hmap with
                      | Exists.intro ts (And.intro hts hrtEq) =>
                          subst hrtEq
                          have hchOk : forall t, Membership.mem chosen t ->
                              Membership.mem cur.trans t /\ isNonPatHead t.state.1 = true := by
                            have hprod := (mem_listProd_iff _ _).mp hch
                            clear ihr hts hmap hch hu
                            intro t ht
                            match listRel_mem_right hprod ht with
                            | Exists.intro flt (And.intro hflt hft) =>
                                match List.mem_map.mp hflt with
                                | Exists.intro p (And.intro hp hfltEq) =>
                                    rw [<- hfltEq, List.mem_filter, Bool.and_eq_true,
                                      beq_iff_eq] at hft
                                    exact And.intro hft.1 (by rw [hft.2.1]; exact (hP' p hp).1)
                          let childRoots := (List.range rs.length).map (fun j =>
                            canonSet (chosen.flatMap (fun t => t.children.getD j [])))
                          have hcrOk : forall cs, Membership.mem childRoots cs ->
                              forall s', Membership.mem cs s' ->
                                isNonPatHead s'.1 = true /\
                                Membership.mem (q2CanonUniv sys A) s'.1 := by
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
                                        have hok := hchOk t htCh
                                        exact hpool t hok.1 ds (List.mem_of_getElem? hg) s' hsT hok.2
                          have hrec : forall (csL : List (List (SatState sys A)))
                              (rsL : List (Term Sigma OVar)) (tsL : List (RunTree (SatState sys A))),
                              (forall cs, Membership.mem csL cs -> forall s', Membership.mem cs s' ->
                                isNonPatHead s'.1 = true /\
                                Membership.mem (q2CanonUniv sys A) s'.1) ->
                              (forall w, Membership.mem rsL w -> forall P'' rt'',
                                (forall s', Membership.mem P'' s' ->
                                  isNonPatHead s'.1 = true /\
                                  Membership.mem (q2CanonUniv sys A) s'.1) ->
                                Membership.mem (enumRunTrees cur P'' w) rt'' ->
                                Membership.mem (collectVarStates x w rt'') u ->
                                isNonPatHead u.1 = true /\
                                Membership.mem (q2CanonUniv sys A) u.1) ->
                              ListRel Membership.mem (enumRunTrees.enumList cur csL rsL) tsL ->
                              Membership.mem (collectVarStates.collectList x rsL tsL) u ->
                              isNonPatHead u.1 = true /\
                              Membership.mem (q2CanonUniv sys A) u.1 := by
                            intro csL rsL tsL hcsL ihL hrelL hmemU
                            induction csL generalizing rsL tsL with
                            | nil =>
                                cases rsL with
                                | nil => cases tsL <;> cases hmemU
                                | cons _ _ =>
                                    cases tsL with
                                    | nil => cases hmemU
                                    | cons _ _ => cases hrelL
                            | cons c1 cs1 ihc =>
                                cases rsL with
                                | nil => cases tsL <;> cases hmemU
                                | cons r1 rs1 =>
                                    cases tsL with
                                    | nil => cases hrelL
                                    | cons t1 ts1 =>
                                        cases hrelL with
                                        | cons ht1 hrest =>
                                            dsimp only [collectVarStates.collectList] at hmemU
                                            cases List.mem_append.mp hmemU with
                                            | inl h1 =>
                                                exact ihL r1 (List.mem_cons_self ..) c1 t1
                                                  (hcsL c1 (List.mem_cons_self ..)) ht1 h1
                                            | inr h2 =>
                                                exact ihc rs1 ts1
                                                  (fun c hc => hcsL c (List.mem_cons_of_mem c1 hc))
                                                  (fun w hw => ihL w (List.mem_cons_of_mem r1 hw))
                                                  hrest h2
                          exact hrec childRoots rs ts hcrOk
                            (fun w hw P'' rt'' hP'' hr'' => ihr w hw P'' rt'' hP'' hr'' u)
                            ((mem_listProd_iff _ _).mp hts) hu
                . cases hrt'
          exact hgen r P0 rt hP0 hrt s hs
        unfold satStepTrans at hstep
        match List.mem_flatMap.mp hstep with
        | Exists.intro pair (And.intro hpair h2) =>
            cases pair with | mk idx rl =>
            match (mem_indexedRules_iff sys idx rl).mp hpair with
            | Exists.intro hi hrlIdx =>
                have hmemRl : Membership.mem sys.rules rl := by
                  rw [<- hrlIdx]; exact List.getElem_mem hi
                have hwf := sys.rules_wf rl hmemRl
                have hflRl := hflat rl hmemRl
                match List.mem_flatMap.mp h2 with
                | Exists.intro rt (And.intro hrt hrule) =>
                    have hP0Ok : forall s,
                        Membership.mem (rl.dst.map (fun q => origSat sys A (embed q))) s ->
                        isNonPatHead s.1 = true /\ Membership.mem (q2CanonUniv sys A) s.1 := by
                      intro s hs; match List.mem_map.mp hs with
                      | Exists.intro q (And.intro _ heq) =>
                          subst heq; exact And.intro rfl (hbase.1 (embed q))
                    have hargQ2 : forall u : Term Sigma OVar, u.isVar = true ->
                        forall s, Membership.mem (satArgStateSet sys A rl.rhs rt u) s ->
                          isNonPatHead s.1 = true /\ Membership.mem (q2CanonUniv sys A) s.1 := by
                      intro u hu s hs; cases u with
                      | app _ _ => simp [Term.isVar] at hu
                      | var x =>
                          dsimp only [satArgStateSet, satVarStateSet] at hs
                          cases he : (canonSet (collectVarStates x rl.rhs rt)).isEmpty with
                          | true =>
                              rw [he] at hs; simp only [ite_true] at hs; split at hs
                              . next hxb =>
                                  rw [List.mem_singleton.mp hs]
                                  exact And.intro rfl (hbase.2 x.order hxb)
                              . cases hs
                          | false =>
                              rw [he] at hs
                              simp only [Bool.false_eq_true, ite_false, mem_canonSet_iff] at hs
                              exact hrtQ2 rl.rhs _ rt hP0Ok hrt x s hs
                    cases hlhs : rl.lhs with
                    | shallow a args =>
                        unfold satRuleTrans at hrule; rw [hlhs] at hrule
                        rw [List.mem_singleton.mp hrule]
                        have hargsVar : args.all Term.isVar = true := by
                          dsimp only [RuleLHS.isFlat] at hflRl; rw [hlhs] at hflRl; exact hflRl
                        refine And.intro (hbase.1 (embed rl.src)) (fun cs hcs s hs => ?_)
                        match List.mem_map.mp hcs with
                        | Exists.intro u (And.intro hu hcsEq) =>
                            subst hcsEq
                            exact (hargQ2 u (List.all_eq_true.mp hargsVar u hu) s hs).2
                    | deep a leftArgs lookRoot lookArgs rightArgs =>
                        unfold satRuleTrans at hrule; rw [hlhs] at hrule; dsimp only at hrule
                        have hfl3 : leftArgs.all Term.isVar = true /\
                            lookArgs.all Term.isVar = true /\
                            rightArgs.all Term.isVar = true := by
                          dsimp only [RuleLHS.isFlat] at hflRl; rw [hlhs] at hflRl
                          rw [Bool.and_eq_true, Bool.and_eq_true] at hflRl
                          exact And.intro hflRl.1.1 (And.intro hflRl.1.2 hflRl.2)
                        have hrtVal := (enumRunTrees_sound cur rl.rhs _ rt hrt).2
                        have hdeepQ2 : Membership.mem (q2CanonUniv sys A)
                            (RawSatState.deep idx (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                              (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map
                                (List.map Subtype.val))) := by
                          have hordMax : sys.sym.ord lookRoot <= satMaxOrd sys A :=
                            Nat.le_trans (sys.sym_order_le lookRoot) (Nat.le_max_left _ _)
                          let ord := sys.sym.ord lookRoot
                          let gap := satMaxOrd sys A - ord
                          refine q2CanonPrefix_mono sys A (Nat.sub_le _ _) _
                            (mem_q2CanonPrefix_of_layer sys A gap _ ?_)
                          unfold q2CanonLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hordMax]
                          refine List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro (idx, rl)
                            (And.intro ((mem_indexedRules_iff sys idx rl).mpr
                              (Exists.intro hi hrlIdx)) ?_)))
                          dsimp only; rw [hlhs]; simp only [beq_self_eq_true, ite_true]
                          have houterVar : (leftArgs ++ rightArgs).all Term.isVar = true := by
                            rw [List.all_append, Bool.and_eq_true]; exact And.intro hfl3.1 hfl3.2.2
                          have hwfBnd := hwf.2.2.2.2.1
                          have hx_lhs : forall x : OVar,
                              Membership.mem (leftArgs ++ rightArgs) (.var x) ->
                              rl.lhs.toTerm.hasVar x := by
                            intro x hmx; rw [hlhs]
                            simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                            cases List.mem_append.mp hmx with
                            | inl hL =>
                                exact Exists.intro (Term.var x)
                                  (And.intro (List.mem_append_left _ (List.mem_append_left _ hL))
                                    (by simp))
                            | inr hR =>
                                exact Exists.intro (Term.var x)
                                  (And.intro (List.mem_append_right _ hR) (by simp))
                          have hfuse : forall (f : Term Sigma OVar -> List (SatState sys A))
                              (g : List (SatState sys A) -> List (RawSatState Sigma P Q))
                              (xs : List (Term Sigma OVar)),
                              (xs.map f).map g = xs.map (fun x => g (f x)) := by
                            intro f g xs; induction xs with
                            | nil => rfl
                            | cons _ _ ihx => exact congrArg (List.cons _) ihx
                          have hvecEq : (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                              (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map
                                (List.map Subtype.val)) =
                              (leftArgs ++ rightArgs).map
                                (fun u => (satArgStateSet sys A rl.rhs rt u).map Subtype.val) := by
                            rw [<- List.map_append]; exact hfuse _ _ _
                          cases hgapEq : gap with
                          | succ g' =>
                              cases g' with
                              | zero =>
                                  -- Case `gap = 1` (`ord = satMaxOrd - 1`): polynomial `q2NMinus1Vecs`.
                                  change Membership.mem
                                    ((q2NMinus1Vecs sys A (q2CanonPrefix sys A 0) rl).map
                                      (fun args => RawSatState.deep idx args)) _
                                  rw [List.mem_map]
                                  refine Exists.intro ((leftArgs ++ rightArgs).map
                                    (fun u => (satArgStateSet sys A rl.rhs rt u).map Subtype.val))
                                    (And.intro ?_ (congrArg (RawSatState.deep idx) hvecEq.symm))
                                  have hlinOuter : ((leftArgs ++ rightArgs).flatMap Term.varList).Nodup := by
                                    have hl := hwf.2.2.1; unfold IsLinearTerm at hl
                                    rw [hlhs, RuleLHS.toTerm, Term.varList_app] at hl
                                    simp only [List.flatMap_append, List.flatMap_cons,
                                      List.flatMap_nil, List.append_nil] at hl
                                    have hsp1 := nodup_append_left_right hl
                                    have hsp2 := nodup_append_left_right hsp1.1
                                    have hdisj := List.nodup_append.mp hl
                                    rw [List.flatMap_append]
                                    refine List.nodup_append.mpr
                                      (And.intro hsp2.1 (And.intro hsp1.2 (fun a ha b hb => ?_)))
                                    exact hdisj.2.2 a (List.mem_append_left _ ha) b hb
                                  have hP0len : ((rl.dst.map (fun q => origSat sys A (embed q))).filter
                                      (satIsPlus isPlus)).length <= 1 :=
                                    Nat.le_trans (List.length_filter_le _ _)
                                      (by rw [list_map_length, hndSys rl hmemRl]; exact Nat.le_refl 1)
                                  have hleafLe1 :=
                                    (nonNAlt_enumRunTrees_leafPlus_bound isPlus hcurNN rl.rhs _ rt
                                      (fun s hs => (hP0Ok s hs).1) hrt).2.2 hP0len
                                  have hsumOuter : ((leftArgs ++ rightArgs).map (fun u =>
                                      ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                        (satIsPlus isPlus)).length)).sum <= 1 :=
                                    Nat.le_trans (sum_satArg_plus_le_leafPlusCount isPlus rl.rhs rt
                                      (leftArgs ++ rightArgs) houterVar hlinOuter) hleafLe1
                                  have hordN : satMaxOrd sys A = ord + 1 := by
                                    have h1 : 1 = satMaxOrd sys A - ord := hgapEq.symm
                                    have h2 := Nat.sub_add_cancel hordMax
                                    rw [<- h1, Nat.add_comm] at h2; exact h2.symm
                                  have huAll : forall u : Term Sigma OVar,
                                      Membership.mem (leftArgs ++ rightArgs) u ->
                                      (satArgStateSet sys A rl.rhs rt u) =
                                        canonSet (satArgStateSet sys A rl.rhs rt u) /\
                                      (satArgStateSet sys A rl.rhs rt u).isEmpty = false /\
                                      (forall s, Membership.mem (satArgStateSet sys A rl.rhs rt u) s ->
                                        isNonPatHead s.1 = true /\
                                        satStateOrd sys A s = termOrder sys.sym u /\
                                        Membership.mem (q2CanonUniv sys A) s.1) := by
                                    intro u hu
                                    have huv := List.all_eq_true.mp houterVar u hu
                                    cases u with
                                    | app _ _ => simp [Term.isVar] at huv
                                    | var x =>
                                        have hxb := hwfBnd x (hx_lhs x hu)
                                        refine And.intro
                                          (satVarStateSet_canonSet sys A rl.rhs rt x).symm
                                          (And.intro ?_ (fun s hs => ?_))
                                        . dsimp only [satArgStateSet, satVarStateSet]
                                          cases he : (canonSet (collectVarStates x rl.rhs rt)).isEmpty
                                          with
                                          | true => simp only [ite_true]; rw [dite_eq_left hxb]; rfl
                                          | false =>
                                              simp only [Bool.false_eq_true, ite_false]; exact he
                                        . have hq := hargQ2 (.var x) rfl s hs
                                          exact And.intro hq.1 (And.intro
                                            (satVarStateSet_ord sys A hcurOrd hrtVal x s hs) hq.2)
                                  have huZeroEq : forall u : Term Sigma OVar,
                                      Membership.mem (leftArgs ++ rightArgs) u ->
                                      ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                        (satIsPlus isPlus)).length = 0 ->
                                      (satArgStateSet sys A rl.rhs rt u).map Subtype.val =
                                        [RawSatState.univOrd (termOrder sys.sym u)] := by
                                    intro u hu hz
                                    have hinfo := huAll u hu
                                    have hmAll : forall s,
                                        Membership.mem (satArgStateSet sys A rl.rhs rt u) s ->
                                        satIsPlus isPlus s = false := by
                                      intro s hs
                                      exact (filter_length_eq_zero_iff (satIsPlus isPlus) _).mp hz s
                                        ((mem_canonSet_iff _ s).mpr hs)
                                    cases hrgB : relGroundB u rl.rhs with
                                    | true =>
                                        rw [satArgStateSet_eq_patChildSet_of_relGround sys A rl.rhs rt u
                                          ((relGroundB_eq_true_iff u rl.rhs).mp hrgB)]
                                        have huv := List.all_eq_true.mp houterVar u hu
                                        cases u with
                                        | app _ _ => simp [Term.isVar] at huv
                                        | var x =>
                                            have hxb := hwfBnd x (hx_lhs x hu)
                                            dsimp only [patChildSet]; rw [dite_eq_left hxb]; rfl
                                    | false =>
                                        have hnrg : Not (RelGround u rl.rhs) := fun h => by
                                          have ht := (relGroundB_eq_true_iff u rl.rhs).mpr h
                                          rw [hrgB] at ht; cases ht
                                        have huOrd := (by
                                          unfold AOTPSRule.WellFormed at hwf; rw [hlhs] at hwf
                                          exact hwf.2.2.2.2.2.2.2 u hu)
                                        have hgt : ord < termOrder sys.sym u :=
                                          Nat.lt_of_not_le (fun hle => hnrg (huOrd hle))
                                        have huv := List.all_eq_true.mp houterVar u hu
                                        have hleN : termOrder sys.sym u <= satMaxOrd sys A := by
                                          cases u with
                                          | app _ _ => simp [Term.isVar] at huv
                                          | var x =>
                                              exact Nat.le_trans (hwfBnd x (hx_lhs x hu))
                                                (Nat.le_max_left _ _)
                                        have heqN : termOrder sys.sym u = satMaxOrd sys A :=
                                          Nat.le_antisymm hleN (by rw [hordN]; exact hgt)
                                        rw [heqN]
                                        exact canonSet_orderN_allMinus_eq_univOrd sys A isPlus hnn
                                          hordLe (satArgStateSet sys A rl.rhs rt u) hinfo.1 hinfo.2.1
                                          (fun s hs => (hinfo.2.2 s hs).1)
                                          (fun s hs => (hinfo.2.2 s hs).2.1.trans heqN) hmAll
                                  let baseVec : List (List (RawSatState Sigma P Q)) :=
                                    rl.lhs.outerArgs.map
                                      (fun u => [RawSatState.univOrd (termOrder sys.sym u)])
                                  unfold q2NMinus1Vecs
                                  cases hsumVal : ((leftArgs ++ rightArgs).map (fun u =>
                                      ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                        (satIsPlus isPlus)).length)).sum with
                                  | zero =>
                                      have hvecBase : (leftArgs ++ rightArgs).map
                                          (fun u => (satArgStateSet sys A rl.rhs rt u).map Subtype.val) =
                                          baseVec := by
                                        dsimp only [baseVec]; rw [hlhs, RuleLHS.outerArgs]
                                        refine List.map_congr_left (fun u hu => ?_)
                                        exact huZeroEq u hu ((sum_eq_zero_iff _).mp hsumVal _
                                          (List.mem_map.mpr (Exists.intro u (And.intro hu rfl))))
                                      rw [hvecBase]; exact List.mem_cons_self ..
                                  | succ k =>
                                      have hk0 : k = 0 := Nat.eq_zero_of_le_zero
                                        (Nat.le_of_succ_le_succ
                                          (by change k + 1 <= 1; rw [<- hsumVal]; exact hsumOuter))
                                      subst hk0
                                      have hfind : forall (us : List (Term Sigma OVar))
                                          (f : Term Sigma OVar -> Nat),
                                          (us.map f).sum = 1 ->
                                          Exists (fun pos : Nat => Exists (fun hpos : pos < us.length =>
                                            f (us[pos]'hpos) = 1 /\
                                            forall i (hi : i < us.length),
                                              Not (i = pos) -> f (us[i]'hi) = 0)) := by
                                        intro us f; induction us with
                                        | nil => intro h; cases h
                                        | cons u0 us' ihu =>
                                            intro h; simp only [List.map_cons, List.sum_cons] at h
                                            cases hf0 : f u0 with
                                            | zero =>
                                                rw [hf0, Nat.zero_add] at h
                                                match ihu h with
                                                | Exists.intro p (Exists.intro hp
                                                    (And.intro hp1 hrest)) =>
                                                    refine Exists.intro (p + 1)
                                                      (Exists.intro (Nat.succ_lt_succ hp)
                                                        (And.intro hp1 (fun i hi hne => ?_)))
                                                    cases i with
                                                    | zero => exact hf0
                                                    | succ i' =>
                                                        exact hrest i' (Nat.lt_of_succ_lt_succ hi)
                                                          (fun heq => hne (congrArg Nat.succ heq))
                                            | succ m =>
                                                rw [hf0] at h
                                                have hm0 : m = 0 := Nat.eq_zero_of_le_zero
                                                  (Nat.le_of_succ_le_succ
                                                    (Nat.le_trans (Nat.le_add_right _ _)
                                                      (Nat.le_of_eq h)))
                                                subst hm0
                                                have htail0 : (us'.map f).sum = 0 := by
                                                  rw [Nat.add_comm] at h; exact Nat.succ.inj h
                                                refine Exists.intro 0
                                                  (Exists.intro (Nat.zero_lt_succ us'.length)
                                                    (And.intro hf0 (fun i hi hne => ?_)))
                                                cases i with
                                                | zero => exact False.elim (hne rfl)
                                                | succ i' =>
                                                    exact (sum_eq_zero_iff _).mp htail0 _
                                                      (List.mem_map.mpr
                                                        (Exists.intro
                                                          (us'[i']'(Nat.lt_of_succ_lt_succ hi))
                                                          (And.intro (List.getElem_mem _) rfl)))
                                      match hfind (leftArgs ++ rightArgs) (fun u =>
                                          ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                            (satIsPlus isPlus)).length) hsumVal with
                                      | Exists.intro pos (Exists.intro hpos
                                          (And.intro hpos1 hother0)) =>
                                          let uPos := (leftArgs ++ rightArgs)[pos]'hpos
                                          have huPosMem : Membership.mem (leftArgs ++ rightArgs) uPos :=
                                            List.getElem_mem hpos
                                          have hinfoPos := huAll uPos huPosMem
                                          have hflPos : ((satArgStateSet sys A rl.rhs rt uPos).filter
                                              (satIsPlus isPlus)).length = 1 := by
                                            rw [hinfoPos.1]; exact hpos1
                                          cases hflList :
                                              (satArgStateSet sys A rl.rhs rt uPos).filter
                                                (satIsPlus isPlus) with
                                          | nil => rw [hflList] at hflPos; cases hflPos
                                          | cons qStar rest =>
                                              cases rest with
                                              | cons _ _ => rw [hflList] at hflPos; cases hflPos
                                              | nil =>
                                                  have hqStarMem :
                                                      Membership.mem (satArgStateSet sys A rl.rhs rt uPos)
                                                        qStar /\ satIsPlus isPlus qStar = true :=
                                                    List.mem_filter.mp
                                                      (by rw [hflList]; exact List.mem_cons_self ..)
                                                  have hnrgPos : Not (RelGround uPos rl.rhs) := by
                                                    intro hrg
                                                    have hpatEq :=
                                                      satArgStateSet_eq_patChildSet_of_relGround
                                                        sys A rl.rhs rt uPos hrg
                                                    have hm := hqStarMem.1; rw [hpatEq] at hm
                                                    have huv :=
                                                      List.all_eq_true.mp houterVar uPos huPosMem
                                                    cases huE : uPos with
                                                    | app _ _ =>
                                                        rw [huE] at huv; simp [Term.isVar] at huv
                                                    | var x =>
                                                        rw [huE] at hm; dsimp only [patChildSet] at hm
                                                        split at hm
                                                        . rw [List.mem_singleton.mp hm] at hqStarMem
                                                          cases hqStarMem.2
                                                        . cases hm
                                                  have huOrd := (by
                                                    unfold AOTPSRule.WellFormed at hwf
                                                    rw [hlhs] at hwf
                                                    exact hwf.2.2.2.2.2.2.2 uPos huPosMem)
                                                  have hgtPos : ord < termOrder sys.sym uPos :=
                                                    Nat.lt_of_not_le (fun hle => hnrgPos (huOrd hle))
                                                  have huvPos :=
                                                    List.all_eq_true.mp houterVar uPos huPosMem
                                                  have hleNPos : termOrder sys.sym uPos <= satMaxOrd sys A := by
                                                    cases huE : uPos with
                                                    | app _ _ =>
                                                        rw [huE] at huvPos; simp [Term.isVar] at huvPos
                                                    | var x =>
                                                        exact Nat.le_trans
                                                          (hwfBnd x
                                                            (hx_lhs x (by rw [<- huE]; exact huPosMem)))
                                                          (Nat.le_max_left _ _)
                                                  have heqNPos : termOrder sys.sym uPos = satMaxOrd sys A :=
                                                    Nat.le_antisymm hleNPos (by rw [hordN]; exact hgtPos)
                                                  have hqStarOrd : rawSatOrd sys A qStar.1 = satMaxOrd sys A :=
                                                    (hinfoPos.2.2 qStar hqStarMem.1).2.1.trans heqNPos
                                                  have hqStarPrev :
                                                      Membership.mem (q2CanonPrefix sys A 0) qStar.1 :=
                                                    mem_q2CanonPrefix_of_ord_ge sys A 0 (satMaxOrd sys A)
                                                      qStar.1 (Nat.zero_le _) (Nat.le_refl _)
                                                      (by rw [Nat.sub_zero, hqStarOrd]; exact Nat.le_refl _)
                                                      (hinfoPos.2.2 qStar hqStarMem.1).2.2
                                                  have hcasePos :=
                                                    canonSet_orderN_onePlus_eq sys A isPlus hnn hordLe
                                                      (satArgStateSet sys A rl.rhs rt uPos) hinfoPos.1
                                                      qStar hflList
                                                      (fun s hs => (hinfoPos.2.2 s hs).1)
                                                      (fun s hs => (hinfoPos.2.2 s hs).2.1.trans heqNPos)
                                                  refine List.mem_cons_of_mem _
                                                    (List.mem_flatMap.mpr (Exists.intro pos
                                                      (And.intro
                                                        (List.mem_range.mpr
                                                          (by rw [hlhs, RuleLHS.outerArgs]; exact hpos))
                                                        (List.mem_flatMap.mpr (Exists.intro qStar.1
                                                          (And.intro hqStarPrev ?_))))))
                                                  have hsetEq : forall v : List (RawSatState Sigma P Q),
                                                      (satArgStateSet sys A rl.rhs rt uPos).map Subtype.val =
                                                        v ->
                                                      (leftArgs ++ rightArgs).map
                                                        (fun u =>
                                                          (satArgStateSet sys A rl.rhs rt u).map Subtype.val) =
                                                        baseVec.set pos v := by
                                                    intro v hv
                                                    refine list_eq_set_of_pointwise baseVec _ pos v
                                                      (by
                                                        dsimp only [baseVec]
                                                        rw [hlhs, RuleLHS.outerArgs,
                                                          list_map_length, list_map_length])
                                                      (by
                                                        dsimp only [baseVec]
                                                        rw [hlhs, RuleLHS.outerArgs, list_map_length]
                                                        exact hpos)
                                                      (fun i hix hiy hne => ?_) (fun hip => ?_)
                                                    . have hi' : i < (leftArgs ++ rightArgs).length := by
                                                        rw [list_map_length] at hiy; exact hiy
                                                      rw [List.getElem_map]
                                                      have hbi : baseVec[i]'hix =
                                                          [RawSatState.univOrd
                                                            (termOrder sys.sym
                                                              ((leftArgs ++ rightArgs)[i]'hi'))] := by
                                                        dsimp only [baseVec]
                                                        simp only [hlhs, RuleLHS.outerArgs,
                                                          List.getElem_map]
                                                      rw [hbi]
                                                      exact huZeroEq _ (List.getElem_mem hi')
                                                        (hother0 i hi' hne)
                                                    . rw [List.getElem_map]; exact hv
                                                  cases hcasePos with
                                                  | inl h1 =>
                                                      rw [hsetEq [qStar.1] h1]
                                                      exact List.mem_cons_self ..
                                                  | inr h2 =>
                                                      rw [hsetEq _ h2]
                                                      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                              | succ g'' =>
                                  -- Case `gap = g'' + 2 >= 2`: powerset over `q2CanonPrefix (g'' + 1)`.
                                  change Membership.mem
                                    ((listProd (q2OuterArgCands sys A
                                      (q2CanonPrefix sys A (g'' + 1)) rl)).map
                                      (fun args => RawSatState.deep idx args)) _
                                  rw [List.mem_map]
                                  refine Exists.intro ((leftArgs ++ rightArgs).map
                                    (fun u => (satArgStateSet sys A rl.rhs rt u).map Subtype.val))
                                    (And.intro ?_ (congrArg (RawSatState.deep idx) hvecEq.symm))
                                  rw [mem_listProd_iff]; unfold q2OuterArgCands
                                  rw [hlhs, RuleLHS.outerArgs]
                                  refine listRel_map_map Membership.mem _ _ (leftArgs ++ rightArgs)
                                    (fun u hu => ?_)
                                  have huOrd := (by
                                    unfold AOTPSRule.WellFormed at hwf; rw [hlhs] at hwf
                                    exact hwf.2.2.2.2.2.2.2 u hu)
                                  cases hrgB : relGroundB u rl.rhs with
                                  | true =>
                                      simp only [ite_true, List.mem_singleton]
                                      rw [satArgStateSet_eq_patChildSet_of_relGround sys A rl.rhs rt u
                                        ((relGroundB_eq_true_iff u rl.rhs).mp hrgB)]
                                      have huv := List.all_eq_true.mp houterVar u hu
                                      cases u with
                                      | app _ _ => simp [Term.isVar] at huv
                                      | var x =>
                                          have hxb := hwfBnd x (hx_lhs x hu)
                                          dsimp only [patChildSet]; rw [dite_eq_left hxb]; rfl
                                  | false =>
                                      simp only [Bool.false_eq_true, ite_false]
                                      have hnrg : Not (RelGround u rl.rhs) := fun h => by
                                        have ht := (relGroundB_eq_true_iff u rl.rhs).mpr h
                                        rw [hrgB] at ht; cases ht
                                      have huv := List.all_eq_true.mp houterVar u hu
                                      cases u with
                                      | app _ _ => simp [Term.isVar] at huv
                                      | var x =>
                                          have hgt : ord < x.order :=
                                            Nat.lt_of_not_le (fun hle => hnrg (huOrd hle))
                                          have hordGe : satMaxOrd sys A - (g'' + 1) <= x.order := by
                                            have h1 : (ord + 1) + (g'' + 1) = satMaxOrd sys A := by
                                              have hsub1 : ord + (g'' + 2) = satMaxOrd sys A := by
                                                rw [<- hgapEq, Nat.add_comm]
                                                exact Nat.sub_add_cancel hordMax
                                              rw [Nat.add_assoc ord 1 (g'' + 1),
                                                Nat.add_comm 1 (g'' + 1)]
                                              exact hsub1
                                            rw [Nat.sub_eq_of_eq_add h1.symm]; exact hgt
                                          have hgap1Le : g'' + 1 <= satMaxOrd sys A :=
                                            Nat.le_trans (Nat.le_succ (g'' + 1))
                                              (by
                                                change g'' + 1 + 1 <= satMaxOrd sys A
                                                rw [<- hgapEq]; exact Nat.sub_le _ _)
                                          have hcanon : satArgStateSet sys A rl.rhs rt (.var x) =
                                              canonSet (satArgStateSet sys A rl.rhs rt (.var x)) :=
                                            (satVarStateSet_canonSet sys A rl.rhs rt x).symm
                                          rw [hcanon]
                                          refine canonSet_map_val_mem_q2Subsets sys A
                                            (q2CanonPrefix sys A (g'' + 1)) x.order _
                                            (fun s hs => ?_)
                                            (satVarStateSet_ord sys A hcurOrd hrtVal x)
                                          have hsOrd : rawSatOrd sys A s.1 = x.order :=
                                            satVarStateSet_ord sys A hcurOrd hrtVal x s hs
                                          exact mem_q2CanonPrefix_of_ord_ge sys A (g'' + 1)
                                            (satMaxOrd sys A) s.1 hgap1Le (Nat.le_refl _)
                                            (by rw [hsOrd]; exact hordGe)
                                            (hargQ2 (.var x) rfl s hs).2
                          | zero =>
                              -- Case `gap = 0` (`ord = satMaxOrd`): every outer arg is `r`-ground.
                              change Membership.mem
                                ((listProd (q2OuterArgCands sys A [] rl)).map
                                  (fun args => RawSatState.deep idx args)) _
                              rw [List.mem_map]
                              refine Exists.intro ((leftArgs ++ rightArgs).map
                                (fun u => (satArgStateSet sys A rl.rhs rt u).map Subtype.val))
                                (And.intro ?_ (congrArg (RawSatState.deep idx) hvecEq.symm))
                              rw [mem_listProd_iff]; unfold q2OuterArgCands
                              rw [hlhs, RuleLHS.outerArgs]
                              refine listRel_map_map Membership.mem _ _ (leftArgs ++ rightArgs)
                                (fun u hu => ?_)
                              have huv := List.all_eq_true.mp houterVar u hu
                              cases u with
                              | app _ _ => simp [Term.isVar] at huv
                              | var x =>
                                  have hxb := hwfBnd x (hx_lhs x hu)
                                  have hleOrd : termOrder sys.sym (.var x) <= ord := by
                                    have hordEq : ord = satMaxOrd sys A :=
                                      Nat.le_antisymm hordMax (Nat.le_of_sub_eq_zero hgapEq)
                                    rw [hordEq]; exact Nat.le_trans hxb (Nat.le_max_left _ _)
                                  have huOrd := (by
                                    unfold AOTPSRule.WellFormed at hwf; rw [hlhs] at hwf
                                    exact hwf.2.2.2.2.2.2.2 (.var x) hu)
                                  have hrg : RelGround (.var x) rl.rhs := huOrd hleOrd
                                  have hrgB : relGroundB (.var x) rl.rhs = true :=
                                    (relGroundB_eq_true_iff _ _).mpr hrg
                                  simp only [hrgB, ite_true, List.mem_singleton]
                                  rw [satArgStateSet_eq_patChildSet_of_relGround
                                    sys A rl.rhs rt (.var x) hrg]
                                  dsimp only [patChildSet]; rw [dite_eq_left hxb]; rfl
                        cases hopt : mkSatStateOpt sys A (RawSatState.deep idx
                            (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                              (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map
                                (List.map Subtype.val))) with
                        | none => rw [hopt] at hrule; cases hrule
                        | some deepQ =>
                            rw [hopt] at hrule
                            have hdeepQVal : deepQ.1 = RawSatState.deep idx
                                (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                                  (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map
                                    (List.map Subtype.val)) := by
                              dsimp only [mkSatStateOpt] at hopt; split at hopt
                              . injection hopt with heq; subst heq; rfl
                              . cases hopt
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
                            cases hrule with
                            | inl h1 =>
                                subst h1
                                refine And.intro (hbase.1 (embed rl.src)) (fun cs hcs s hs => ?_)
                                simp only [List.mem_append, List.mem_map, List.mem_singleton] at hcs
                                cases hcs with
                                | inl h12 =>
                                    cases h12 with
                                    | inl hL => match hL with
                                      | Exists.intro u (And.intro hu hcsEq) =>
                                          subst hcsEq
                                          exact (hargQ2 u (List.all_eq_true.mp hfl3.1 u hu) s hs).2
                                    | inr hD =>
                                        subst hD; rw [List.mem_singleton.mp hs, hdeepQVal]
                                        exact hdeepQ2
                                | inr hR => match hR with
                                  | Exists.intro u (And.intro hu hcsEq) =>
                                      subst hcsEq
                                      exact (hargQ2 u (List.all_eq_true.mp hfl3.2.2 u hu) s hs).2
                            | inr h2 =>
                                subst h2
                                refine And.intro (by rw [hdeepQVal]; exact hdeepQ2)
                                  (fun cs hcs s hs => ?_)
                                match List.mem_map.mp hcs with
                                | Exists.intro u (And.intro hu hcsEq) =>
                                    subst hcsEq
                                    exact (hargQ2 u (List.all_eq_true.mp hfl3.2.1 u hu) s hs).2
  intro tr htr hnp
  exact hind tr ((mem_satAutB_iff_satTrans sys A embed hordMatch tr).mp htr) hnp

/-! ## Section 2: Cardinality Recurrences and Tower Bounds (`Theorem 15`) -/

/-- Base size of `Q''_n` (`gap = 0`): `|q2CanonPrefix sys A 0| <= |Q| + 1 + |R|`. -/
theorem q2CanonPrefix_zero_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (q2CanonPrefix sys A 0).length <= (FinAlpha.univ : List Q).length + 1 + sys.rules.length := by
  dsimp only [q2CanonPrefix, q2CanonLayer]
  refine Nat.le_trans (listDedup_length_le _) ?_
  rw [List.length_append, List.length_append]
  have h1 : ((FinAlpha.univ : List Q).filterMap (fun q =>
      if A.stateOrd q == satMaxOrd sys A - 0 then
        some (RawSatState.orig (Sigma := Sigma) (P := P) q)
      else none)).length <= (FinAlpha.univ : List Q).length := filterMap_length_le _ _
  have h2 : (if satMaxOrd sys A - 0 <= sys.orderBound then
      [RawSatState.univOrd (Sigma := Sigma) (P := P) (Q := Q) (satMaxOrd sys A - 0)]
      else []).length <= 1 := by
    split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  have h3 : ((indexedRules sys).flatMap (fun pair =>
      match pair.2.lhs with
      | .shallow _ _ => []
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == satMaxOrd sys A - 0 then
            (listProd (q2OuterArgCands sys A [] pair.2)).map
              (fun args => RawSatState.deep pair.1 args)
          else [])).length <= sys.rules.length := by
    rw [flatMap_length, <- indexedRules_length sys]
    have hm := sum_map_le_mul (fun pair : Prod Nat (AOTPSRule sys.sym P) =>
      (match pair.2.lhs with
      | .shallow _ _ => ([] : List (RawSatState Sigma P Q))
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == satMaxOrd sys A - 0 then
            (listProd (q2OuterArgCands sys A [] pair.2)).map
              (fun args => RawSatState.deep pair.1 args)
          else []).length) 1 (indexedRules sys) (fun pair _ => by
        cases pair.2.lhs with
        | shallow _ _ => exact Nat.zero_le 1
        | deep _ _ lookRoot _ _ =>
            dsimp only; split
            . rw [list_map_length]
              have hfac : forall xs, Membership.mem (q2OuterArgCands sys A [] pair.2) xs ->
                  xs.length <= 1 := by
                intro xs hxs; unfold q2OuterArgCands at hxs
                match List.mem_map.mp hxs with
                | Exists.intro u (And.intro _ heq) =>
                    rw [<- heq]; cases relGroundB u pair.2.rhs with
                    | true => simp only [ite_true]; exact Nat.le_refl 1
                    | false =>
                        simp only [Bool.false_eq_true, ite_false]
                        cases u with
                        | app _ _ => exact Nat.le_refl 1
                        | var x =>
                            rw [satAllSubsets_length]
                            have hle0 := filter_satRawUniv_contains_length_le sys A [] x.order
                            rw [Nat.eq_zero_of_le_zero hle0]; exact Nat.le_refl 1
              exact Nat.le_trans (listProd_length_le (c := 1) _ hfac)
                (by rw [Nat.one_pow]; exact Nat.le_refl 1)
            . exact Nat.zero_le 1)
    rw [Nat.mul_one] at hm; exact hm
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- Polynomial level-`(n - 1)` bound (`gap = 1`, saving one full exponential):
    `|Q''_{n-1}| <= |Q''_n| + |Q| + 1 + |R| * (1 + 2 * (m - 1) * |Q''_n|)`. -/
theorem q2CanonPrefix_one_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    let qn := (q2CanonPrefix sys A 0).length
    (q2CanonPrefix sys A 1).length <=
      qn + (FinAlpha.univ : List Q).length + 1 +
        sys.rules.length * (1 + 2 * (maxSymbolRank sys - 1) * qn) := by
  intro qn
  dsimp only [q2CanonPrefix]
  rw [List.length_append]
  have hlay : (q2CanonLayer sys A 1 (q2CanonPrefix sys A 0)).length <=
      (FinAlpha.univ : List Q).length + 1 +
        sys.rules.length * (1 + 2 * (maxSymbolRank sys - 1) * qn) := by
    unfold q2CanonLayer
    refine Nat.le_trans (listDedup_length_le _) ?_
    rw [List.length_append, List.length_append]
    have h1 : ((FinAlpha.univ : List Q).filterMap (fun q =>
        if A.stateOrd q == satMaxOrd sys A - 1 then
          some (RawSatState.orig (Sigma := Sigma) (P := P) q)
        else none)).length <= (FinAlpha.univ : List Q).length := filterMap_length_le _ _
    have h2 : (if satMaxOrd sys A - 1 <= sys.orderBound then
        [RawSatState.univOrd (Sigma := Sigma) (P := P) (Q := Q) (satMaxOrd sys A - 1)]
        else []).length <= 1 := by
      split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
    have h3 : ((indexedRules sys).flatMap (fun pair =>
        match pair.2.lhs with
        | .shallow _ _ => []
        | .deep _ _ lookRoot _ _ =>
            if sys.sym.ord lookRoot == satMaxOrd sys A - 1 then
              (q2NMinus1Vecs sys A (q2CanonPrefix sys A 0) pair.2).map
                (fun args => RawSatState.deep pair.1 args)
            else [])).length <=
        sys.rules.length * (1 + 2 * (maxSymbolRank sys - 1) * qn) := by
      rw [flatMap_length, <- indexedRules_length sys]
      refine sum_map_le_mul _ _ (indexedRules sys) (fun pair hpair => ?_)
      cases pair with | mk idx rl =>
      have hmemRl : Membership.mem sys.rules rl := by
        match (mem_indexedRules_iff sys idx rl).mp hpair with
        | Exists.intro hi hrl => rw [<- hrl]; exact List.getElem_mem hi
      cases hlhs : rl.lhs with
      | shallow _ _ => exact Nat.zero_le _
      | deep a la b lka ra =>
          dsimp only; split
          . rw [list_map_length]
            exact q2NMinus1Vecs_length_le sys A (q2CanonPrefix sys A 0) hmemRl hlhs
          . exact Nat.zero_le _
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hre : qn + ((FinAlpha.univ : List Q).length + 1 +
      sys.rules.length * (1 + 2 * (maxSymbolRank sys - 1) * qn)) =
      qn + (FinAlpha.univ : List Q).length + 1 +
      sys.rules.length * (1 + 2 * (maxSymbolRank sys - 1) * qn) := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  rw [<- hre]; exact Nat.add_le_add_left hlay qn

/-- Inductive recurrence for `q2CanonPrefix sys A (g + 2)` (`ord <= n - 2`). -/
theorem q2CanonPrefix_succ2_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (g : Nat) :
    (q2CanonPrefix sys A (g + 2)).length <=
      (q2CanonPrefix sys A (g + 1)).length + ((FinAlpha.univ : List Q).length + 1) +
        sys.rules.length * (2 ^ (q2CanonPrefix sys A (g + 1)).length) ^ (maxSymbolRank sys - 1) := by
  change (q2CanonPrefix sys A (g + 1) ++
      q2CanonLayer sys A (g + 2) (q2CanonPrefix sys A (g + 1))).length <= _
  rw [List.length_append, Nat.add_assoc]
  have hlay : (q2CanonLayer sys A (g + 2) (q2CanonPrefix sys A (g + 1))).length <=
      ((FinAlpha.univ : List Q).length + 1) +
        sys.rules.length * (2 ^ (q2CanonPrefix sys A (g + 1)).length) ^ (maxSymbolRank sys - 1) := by
    unfold q2CanonLayer
    refine Nat.le_trans (listDedup_length_le _) ?_
    rw [List.length_append, List.length_append]
    have h1 : ((FinAlpha.univ : List Q).filterMap (fun q =>
        if A.stateOrd q == satMaxOrd sys A - (g + 2) then
          some (RawSatState.orig (Sigma := Sigma) (P := P) q)
        else none)).length <= (FinAlpha.univ : List Q).length := filterMap_length_le _ _
    have h2 : (if satMaxOrd sys A - (g + 2) <= sys.orderBound then
        [RawSatState.univOrd (Sigma := Sigma) (P := P) (Q := Q) (satMaxOrd sys A - (g + 2))]
        else []).length <= 1 := by
      split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
    have h3 : ((indexedRules sys).flatMap (fun pair =>
        match pair.2.lhs with
        | .shallow _ _ => []
        | .deep _ _ lookRoot _ _ =>
            if sys.sym.ord lookRoot == satMaxOrd sys A - (g + 2) then
              (listProd (q2OuterArgCands sys A (q2CanonPrefix sys A (g + 1)) pair.2)).map
                (fun args => RawSatState.deep pair.1 args)
            else [])).length <=
        sys.rules.length *
          (2 ^ (q2CanonPrefix sys A (g + 1)).length) ^ (maxSymbolRank sys - 1) := by
      rw [flatMap_length, <- indexedRules_length sys]
      refine sum_map_le_mul _ _ (indexedRules sys) (fun pair hpair => ?_)
      cases pair with | mk idx rl =>
      have hmemRl : Membership.mem sys.rules rl := by
        match (mem_indexedRules_iff sys idx rl).mp hpair with
        | Exists.intro hi hrl => rw [<- hrl]; exact List.getElem_mem hi
      cases hlhs : rl.lhs with
      | shallow _ _ => exact Nat.zero_le _
      | deep a la b lka ra =>
          dsimp only; split
          . rw [list_map_length]
            have hfac : forall xs,
                Membership.mem (q2OuterArgCands sys A (q2CanonPrefix sys A (g + 1)) rl) xs ->
                xs.length <= 2 ^ (q2CanonPrefix sys A (g + 1)).length := by
              intro xs hxs; unfold q2OuterArgCands at hxs
              match List.mem_map.mp hxs with
              | Exists.intro u (And.intro _ heq) =>
                  rw [<- heq]; cases relGroundB u rl.rhs with
                  | true => simp only [ite_true]; exact Nat.pow_pos (Nat.zero_lt_succ 1)
                  | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      cases u with
                      | app _ _ => exact Nat.pow_pos (Nat.zero_lt_succ 1)
                      | var x =>
                          rw [satAllSubsets_length]
                          exact Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
                            (filter_satRawUniv_contains_length_le sys A _ x.order)
            have hlp := listProd_length_le (c := 2 ^ (q2CanonPrefix sys A (g + 1)).length) _ hfac
            have hlen : (q2OuterArgCands sys A (q2CanonPrefix sys A (g + 1)) rl).length =
                rl.lhs.outerArgs.length := list_map_length _ rl.lhs.outerArgs
            rw [hlen] at hlp
            exact Nat.le_trans hlp (Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1))
              (deep_outerArgs_length_le sys hmemRl hlhs))
          . exact Nat.zero_le _
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
  exact Nat.add_le_add_left hlay _

/-- Under `OrderPositive sys A`, the order-`0` layer of `q2CanonLayer` adds at most `1` state
    (`univOrd 0`). -/
theorem q2CanonLayer_zero_ord_length_le {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (hpos : OrderPositive sys A) (prev : List (RawSatState Sigma P Q)) :
    (q2CanonLayer sys A (satMaxOrd sys A) prev).length <= 1 := by
  unfold q2CanonLayer
  refine Nat.le_trans (listDedup_length_le _) ?_
  rw [Nat.sub_self, List.length_append, List.length_append]
  have h1 : ((FinAlpha.univ : List Q).filterMap (fun q =>
      if A.stateOrd q == 0 then some (RawSatState.orig (Sigma := Sigma) (P := P) q)
      else none)).length = 0 := by
    have hgen : forall xs : List Q,
        xs.filterMap (fun q =>
          if A.stateOrd q == 0 then some (RawSatState.orig (Sigma := Sigma) (P := P) q)
          else none) = [] := by
      intro xs; induction xs with
      | nil => rfl
      | cons q qs ih =>
          have hne : (A.stateOrd q == 0) = false :=
            beq_false_of_ne (fun h => by
              have h1 := hpos.2 q; rw [h] at h1; exact Nat.not_lt_zero 0 h1)
          simp only [List.filterMap_cons, hne, Bool.false_eq_true, ite_false]; exact ih
    rw [hgen FinAlpha.univ]; rfl
  have h2 : (if 0 <= sys.orderBound then
      [RawSatState.univOrd (Sigma := Sigma) (P := P) (Q := Q) 0] else []).length <= 1 := by
    split <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  have h3 : ((indexedRules sys).flatMap (fun pair =>
      match pair.2.lhs with
      | .shallow _ _ => ([] : List (RawSatState Sigma P Q))
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == 0 then
            match satMaxOrd sys A with
            | 1 => (q2NMinus1Vecs sys A prev pair.2).map (fun args => RawSatState.deep pair.1 args)
            | _ => (listProd (q2OuterArgCands sys A prev pair.2)).map
                (fun args => RawSatState.deep pair.1 args)
          else [])).length <= 0 := by
    rw [flatMap_length]
    have hsum := sum_map_le_mul (fun pair : Prod Nat (AOTPSRule sys.sym P) =>
      (match pair.2.lhs with
      | .shallow _ _ => ([] : List (RawSatState Sigma P Q))
      | .deep _ _ lookRoot _ _ =>
          if sys.sym.ord lookRoot == 0 then
            match satMaxOrd sys A with
            | 1 => (q2NMinus1Vecs sys A prev pair.2).map (fun args => RawSatState.deep pair.1 args)
            | _ => (listProd (q2OuterArgCands sys A prev pair.2)).map
                (fun args => RawSatState.deep pair.1 args)
          else []).length) 0 (indexedRules sys) (fun pr _ => by
        cases pr.2.lhs with
        | shallow _ _ => exact Nat.le_refl 0
        | deep _ _ lookRoot _ _ =>
            have hne : (sys.sym.ord lookRoot == 0) = false :=
              beq_false_of_ne (fun h => by
                have h1 := hpos.1 lookRoot; rw [h] at h1; exact Nat.not_lt_zero 0 h1)
            simp only [hne, Bool.false_eq_true, ite_false, List.length_nil]; exact Nat.le_refl 0)
    rw [Nat.mul_zero] at hsum; exact hsum
  rw [h1, Nat.zero_add]
  exact Nat.le_trans (Nat.add_le_add h2 h3) (Nat.le_refl 1)

/-- Polynomial base seed `thm15Seed sys A` for Theorem 15's `(n - 2)`-fold / `(n - 1)`-fold
    exponential upper bounds (`n >= 2`). -/
def thm15Seed {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    (sys : AOTPS Sigma P) (_A : AltTreeAutomaton sys.sym Q) : Nat :=
  let Q0 := (FinAlpha.univ : List Q).length + 1 + sys.rules.length
  let d := maxSymbolRank sys - 1
  let B1 := Q0 + (FinAlpha.univ : List Q).length + 1 + sys.rules.length * (1 + 2 * d * Q0)
  (d + 2) * B1 + ((d + 2) * (1 + B1 + sys.rules.length) + 2)

/-- Theorem 15 (tightened `(n - 2)`-EXPTIME state upper bound): for `n = satMaxOrd sys A >= 2`
    and `OrderPositive sys A`, `|q2CanonUniv sys A| <= nexp (n - 2) (thm15Seed sys A) + 1`. -/
theorem thm15_q2_state_tower_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (hpos : OrderPositive sys A) (hn2 : 2 <= satMaxOrd sys A) :
    (q2CanonUniv sys A).length <= nexp (satMaxOrd sys A - 2) (thm15Seed sys A) + 1 := by
  unfold q2CanonUniv
  have hn1 : 1 <= satMaxOrd sys A := Nat.le_trans (by decide : 1 <= 2) hn2
  have hnSucc : satMaxOrd sys A = (satMaxOrd sys A - 1) + 1 := (Nat.sub_add_cancel hn1).symm
  have hsplit : (q2CanonPrefix sys A (satMaxOrd sys A)).length <=
      (q2CanonPrefix sys A (satMaxOrd sys A - 1)).length + 1 := by
    conv => lhs; rw [hnSucc]
    dsimp only [q2CanonPrefix]; rw [List.length_append, <- hnSucc]
    exact Nat.add_le_add_left (q2CanonLayer_zero_ord_length_le sys A hpos _) _
  let Q0 := (FinAlpha.univ : List Q).length + 1 + sys.rules.length
  let d := maxSymbolRank sys - 1
  let B1 := Q0 + (FinAlpha.univ : List Q).length + 1 + sys.rules.length * (1 + 2 * d * Q0)
  have h0 : (q2CanonPrefix sys A 1).length <= B1 := by
    have hq0 := q2CanonPrefix_zero_length_le sys A
    have hq1 := q2CanonPrefix_one_length_le sys A
    refine Nat.le_trans hq1
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hq0 _) 1) ?_)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hq0) 1)
  have hrec := tower_recurrence_bound (fun k => (q2CanonPrefix sys A (k + 1)).length)
    B1 sys.rules.length d h0
    (fun k => Nat.le_trans (q2CanonPrefix_succ2_length_le sys A k)
      (Nat.add_le_add_right (Nat.add_le_add_left (by
        dsimp only [B1, Q0]
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) _) _))
    (satMaxOrd sys A - 2)
  have hidx : (satMaxOrd sys A - 2) + 1 = satMaxOrd sys A - 1 := by
    have h2 : ((satMaxOrd sys A - 2) + 1) + 1 = satMaxOrd sys A := by
      rw [Nat.add_assoc]; exact Nat.sub_add_cancel hn2
    conv => rhs; rw [<- h2]; rw [Nat.add_sub_cancel]
  rw [hidx] at hrec
  have hle : (q2CanonPrefix sys A (satMaxOrd sys A - 1)).length <=
      nexp (satMaxOrd sys A - 2) (thm15Seed sys A) := by
    have hmul : 1 * (q2CanonPrefix sys A (satMaxOrd sys A - 1)).length <=
        (d + 2) * (q2CanonPrefix sys A (satMaxOrd sys A - 1)).length :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
    rw [Nat.one_mul] at hmul
    exact Nat.le_trans (Nat.le_trans hmul (Nat.le_add_right _ _)) hrec
  exact Nat.le_trans hsplit (Nat.add_le_add_right hle 1)

/-- Finite universe of all canonical transitions supported over a raw state list `states`. -/
def rawTransUniverse {Sigma alpha : Type} [FinAlpha Sigma] (sym : OrdSym Sigma)
    (states : List alpha) : List (ATATrans Sigma alpha) :=
  let allSub := satAllSubsets states
  states.flatMap (fun st =>
    (FinAlpha.univ : List Sigma).flatMap (fun a =>
      (listProd (List.replicate (sym.rank a) allSub)).map
        (fun ch => { state := st, sym := a, children := ch })))

/-- Cardinality upper bound on `rawTransUniverse sym states`. -/
theorem rawTransUniverse_length_le {Sigma alpha : Type} [FinAlpha Sigma]
    (sym : OrdSym Sigma) (states : List alpha) (maxR : Nat)
    (hmax : forall a : Sigma, sym.rank a <= maxR) :
    (rawTransUniverse sym states).length <=
      states.length * (FinAlpha.univ : List Sigma).length * (2 ^ states.length) ^ maxR := by
  unfold rawTransUniverse
  rw [flatMap_length, Nat.mul_assoc]
  refine sum_map_le_mul _ _ states (fun _ _ => ?_)
  rw [flatMap_length]
  refine sum_map_le_mul _ _ FinAlpha.univ (fun a _ => ?_)
  rw [list_map_length, listProd_replicate_length, satAllSubsets_length]
  exact Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1)) (hmax a)

/-- Theorem 15 (tightened `(n - 1)`-EXPTIME transition bound): for any flat non-deterministic
    AOTPS `sys` with `n = satMaxOrd sys A >= 2`, `OrderPositive sys A`, `satMaxOrd <= orderBound`,
    and `NonNAltBase A n isPlus` with `embed p in Q_+`, the distinct non-pattern transitions of
    `satAutB` (with canonical child sets) are bounded by an `(n - 1)`-fold exponential. -/
theorem thm15_q2_trans_tower_bound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl ->
      A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (isPlus : Q -> Bool)
    (hpos : OrderPositive sys A) (hn2 : 2 <= satMaxOrd sys A)
    (hordLe : satMaxOrd sys A <= sys.orderBound)
    (hflat : IsFlat sys) (hndSys : IsNonDet sys)
    (hnn : NonNAltBase A (satMaxOrd sys A) isPlus)
    (hembedPlus : forall p : P, isPlus (embed p) = true) :
    let activeTrans := listDedup (((satAutB sys A embed hordMatch).trans.filter
      (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
        ({ state := tr.state.1
           sym := tr.sym
           children := tr.children.map (fun cs => (q2CanonUniv sys A).filter
             (fun r => (cs.map Subtype.val).contains r)) } :
          ATATrans Sigma (RawSatState Sigma P Q))))
    activeTrans.length <=
      nexp (satMaxOrd sys A - 1)
        (thm15Seed sys A + (FinAlpha.univ : List Sigma).length + maxSymbolRank sys + 4) := by
  intro activeTrans
  have hsub : SetSub activeTrans (rawTransUniverse sys.sym (q2CanonUniv sys A)) := by
    intro tr htr
    dsimp only [activeTrans] at htr; rw [mem_listDedup_iff, List.mem_map] at htr
    match htr with
    | Exists.intro tr0 (And.intro htr0 heq) =>
        subst heq; rw [List.mem_filter] at htr0
        have hconf := thm15_q2_confinement sys A embed hordMatch isPlus hflat hndSys hnn
          hordLe hembedPlus tr0 htr0.1 htr0.2
        unfold rawTransUniverse; rw [List.mem_flatMap]
        refine Exists.intro tr0.state.1 (And.intro hconf.1 ?_)
        rw [List.mem_flatMap]
        refine Exists.intro tr0.sym (And.intro (FinAlpha.mem_univ tr0.sym) ?_)
        rw [List.mem_map]
        refine Exists.intro _ (And.intro ?_ rfl)
        refine (mem_listProd_replicate_iff _ (sys.sym.rank tr0.sym) _).mpr
          (And.intro (by
            rw [list_map_length]; exact (satAutB sys A embed hordMatch).trans_arity tr0 htr0.1)
            (fun cs hcs => ?_))
        match List.mem_map.mp hcs with
        | Exists.intro cs0 (And.intro _ hcsEq) =>
            subst hcsEq; exact filter_mem_satAllSubsets _ _
  have hlen1 : activeTrans.length <=
      (q2CanonUniv sys A).length * (FinAlpha.univ : List Sigma).length *
        (2 ^ (q2CanonUniv sys A).length) ^ maxSymbolRank sys :=
    Nat.le_trans (nodup_sub_length_le _ _ (nodup_listDedup _) hsub).1
      (rawTransUniverse_length_le sys.sym (q2CanonUniv sys A) (maxSymbolRank sys)
        (sym_rank_le_maxSymbolRank sys))
  let S := (q2CanonUniv sys A).length
  let Sig := (FinAlpha.univ : List Sigma).length
  let m := maxSymbolRank sys
  let d := m - 1
  let Q0 := (FinAlpha.univ : List Q).length + 1 + sys.rules.length
  let B1 := Q0 + (FinAlpha.univ : List Q).length + 1 + sys.rules.length * (1 + 2 * d * Q0)
  let T := nexp (satMaxOrd sys A - 2) (thm15Seed sys A)
  have hstepExp : activeTrans.length <= 2 ^ (S + Sig + m * S) := by
    have hpow : (2 ^ S) ^ m = 2 ^ (m * S) := by rw [<- Nat.pow_mul, Nat.mul_comm]
    rw [hpow] at hlen1
    have h1 : S * Sig * 2 ^ (m * S) <= 2 ^ S * 2 ^ Sig * 2 ^ (m * S) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_two_pow S) (le_two_pow Sig))
    rw [<- Nat.pow_add, <- Nat.pow_add] at h1
    exact Nat.le_trans hlen1 h1
  have hSsplit : S <= (q2CanonPrefix sys A (satMaxOrd sys A - 1)).length + 1 := by
    dsimp only [S, q2CanonUniv]
    have hn1 : 1 <= satMaxOrd sys A := Nat.le_trans (by decide : 1 <= 2) hn2
    have hnSucc : satMaxOrd sys A = (satMaxOrd sys A - 1) + 1 := (Nat.sub_add_cancel hn1).symm
    conv => lhs; rw [hnSucc]
    dsimp only [q2CanonPrefix]; rw [List.length_append, <- hnSucc]
    exact Nat.add_le_add_left (q2CanonLayer_zero_ord_length_le sys A hpos _) _
  have h0 : (q2CanonPrefix sys A 1).length <= B1 := by
    have hq0 := q2CanonPrefix_zero_length_le sys A
    have hq1 := q2CanonPrefix_one_length_le sys A
    refine Nat.le_trans hq1
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hq0 _) 1) ?_)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hq0) 1)
  have hbaseRec := tower_recurrence_bound (fun k => (q2CanonPrefix sys A (k + 1)).length)
    B1 sys.rules.length d h0
    (fun k => Nat.le_trans (q2CanonPrefix_succ2_length_le sys A k)
      (Nat.add_le_add_right (Nat.add_le_add_left (by
        dsimp only [B1, Q0]
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) _) _))
    (satMaxOrd sys A - 2)
  have hidx : (satMaxOrd sys A - 2) + 1 = satMaxOrd sys A - 1 := by
    have h2 : ((satMaxOrd sys A - 2) + 1) + 1 = satMaxOrd sys A := by
      rw [Nat.add_assoc]; exact Nat.sub_add_cancel hn2
    conv => rhs; rw [<- h2]; rw [Nat.add_sub_cancel]
  rw [hidx] at hbaseRec
  have hm_le : m + 1 <= d + 2 := by
    dsimp only [d]; cases m with | zero => decide | succ k => exact Nat.le_refl (k + 2)
  have hExpBound : S + Sig + m * S <=
      nexp (satMaxOrd sys A - 2) (thm15Seed sys A + Sig + m + 4) := by
    have h1 : S + m * S = (m + 1) * S := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h2 : S + Sig + m * S = (m + 1) * S + Sig := by
      rw [Nat.add_right_comm S Sig (m * S), h1]
    rw [h2]
    have h3 : (m + 1) * S <=
        (d + 2) * (q2CanonPrefix sys A (satMaxOrd sys A - 1)).length + (m + 1) := by
      have ha := Nat.mul_le_mul_left (m + 1) hSsplit
      rw [Nat.mul_add, Nat.mul_one] at ha
      exact Nat.le_trans ha (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_le) _)
    have h4 : (d + 2) * (q2CanonPrefix sys A (satMaxOrd sys A - 1)).length <= T :=
      Nat.le_trans (Nat.le_add_right _ _) hbaseRec
    have hrearr : T + (m + 1) + Sig = T + (Sig + m + 1) := by
      rw [Nat.add_right_comm T (m + 1) Sig, Nat.add_assoc T Sig (m + 1), <- Nat.add_assoc Sig m 1]
    have h5 : T + (m + 1) + Sig <=
        nexp (satMaxOrd sys A - 2) (thm15Seed sys A + Sig + m + 4) := by
      rw [hrearr]
      refine Nat.le_trans (nexp_add_le (satMaxOrd sys A - 2) (thm15Seed sys A) (Sig + m + 1))
        (nexp_mono_right (satMaxOrd sys A - 2) ?_)
      rw [<- Nat.add_assoc, <- Nat.add_assoc]
      exact Nat.add_le_add_left (by decide : 1 <= 4) _
    exact Nat.le_trans
      (Nat.add_le_add_right (Nat.le_trans h3 (Nat.add_le_add_right h4 (m + 1))) Sig) h5
  conv => rhs; rw [<- hidx]; dsimp only [nexp]
  exact Nat.le_trans hstepExp (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hExpBound)

/-! ## Section 3: Control-State Reachability (`Theorem 4`) and Explicit-`p^n` Automaton Form -/

/-- Arithmetic helper: if `1 <= a <= n`, then `a - 1 < n`. -/
theorem sub_one_lt_of_pos_le {a n : Nat} (h1 : 1 <= a) (h2 : a <= n) : a - 1 < n :=
  Nat.sub_lt_left_of_lt_add h1 (by rw [Nat.add_comm]; exact Nat.lt_succ_of_le h2)

/-- Positive-order-split control locations `(p, k)` with `k : Fin n` representing order `k.1 + 1`. -/
abbrev SplitPosP (P : Type) (n : Nat) : Type := Prod P (Fin n)

/-- Canonical `Fin n` enumeration `[0, ..., n - 1]`. -/
def finPosList : forall n : Nat, List (Fin n)
  | 0 => []
  | n + 1 => Fin.mk 0 (Nat.zero_lt_succ n) :: (finPosList n).map Fin.succ

/-- Every `k : Fin n` appears in `finPosList n`. -/
theorem mem_finPosList : forall {n : Nat} (k : Fin n), Membership.mem (finPosList n) k
  | 0, k => False.elim (Nat.not_lt_zero k.1 k.2)
  | _n + 1, Fin.mk 0 _ => List.mem_cons_self ..
  | _n + 1, Fin.mk (j + 1) hj =>
      List.mem_cons_of_mem _
        (List.mem_map.mpr (Exists.intro (Fin.mk j (Nat.lt_of_succ_lt_succ hj))
          (And.intro (mem_finPosList _) rfl)))

/-- `finPosList n` is duplicate-free. -/
theorem nodup_finPosList : forall n : Nat, (finPosList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => List.nodup_cons.mpr (And.intro (fun hm => by
      match List.mem_map.mp hm with
      | Exists.intro _ (And.intro _ heq) => cases heq)
      (by
        have hgen : forall xs : List (Fin n), xs.Nodup -> (xs.map Fin.succ).Nodup := by
          intro xs hnd; induction xs with
          | nil => exact List.nodup_nil
          | cons x xs' ih =>
              have hc := List.nodup_cons.mp hnd
              refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hc.2))
              match List.mem_map.mp hm with
              | Exists.intro y (And.intro hy hyEq) =>
                  have heq : y = x := Fin.ext (Nat.succ.inj (congrArg Fin.val hyEq))
                  subst heq; exact hc.1 hy
        exact hgen _ (nodup_finPosList n)))

/-- `FinAlpha` instance for `SplitPosP P n`. -/
instance instFinAlphaSplitPosP {P : Type} [FinAlpha P] (n : Nat) : FinAlpha (SplitPosP P n) where
  univ := (FinAlpha.univ : List P).flatMap (fun p => (finPosList n).map (fun k => (p, k)))
  mem_univ := fun pr => List.mem_flatMap.mpr (Exists.intro pr.1 (And.intro (FinAlpha.mem_univ pr.1)
    (List.mem_map.mpr (Exists.intro pr.2 (And.intro (mem_finPosList pr.2) rfl)))))
  nodup_univ := by
    have hgen : forall ps : List P, ps.Nodup ->
        (ps.flatMap (fun p => (finPosList n).map (fun k => (p, k)))).Nodup := by
      intro ps hnd; induction ps with
      | nil => exact List.nodup_nil
      | cons p ps' ih =>
          have hc := List.nodup_cons.mp hnd
          rw [List.flatMap_cons]
          refine List.nodup_append.mpr
            (And.intro ?_ (And.intro (ih hc.2) (fun a ha b hb heq => ?_)))
          . have hmap : forall ks : List (Fin n), ks.Nodup -> (ks.map (fun k => (p, k))).Nodup := by
              intro ks hk; induction ks with
              | nil => exact List.nodup_nil
              | cons k ks' ihk =>
                  have hkc := List.nodup_cons.mp hk
                  refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ihk hkc.2))
                  match List.mem_map.mp hm with
                  | Exists.intro k' (And.intro hk' heq) =>
                      injection heq with _ hkeq; subst hkeq; exact hkc.1 hk'
            exact hmap _ (nodup_finPosList n)
          . subst heq
            match List.mem_map.mp ha, List.mem_flatMap.mp hb with
            | Exists.intro _ (And.intro _ haEq), Exists.intro p' (And.intro hp' hb2) =>
                match List.mem_map.mp hb2 with
                | Exists.intro _ (And.intro _ hbEq) =>
                    have hpEq : p = p' := congrArg Prod.fst (haEq.trans hbEq.symm)
                    subst hpEq; exact hc.1 hp'
    exact hgen FinAlpha.univ FinAlpha.nodup_univ

/-- Positive-order-split rule lifting `rl` to `SplitPosP P sys.orderBound`. -/
def splitPosRule {Sigma P : Type} (sys : AOTPS Sigma P)
    (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
    (hvarPos : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order)
    (rl : AOTPSRule sys.sym P) (hrl : Membership.mem sys.rules rl) :
    AOTPSRule sys.sym (SplitPosP P sys.orderBound) :=
  have hlPos : 1 <= rl.lhs.rootOrder sys.sym := hpos rl.lhs.rootSym
  have hlLe : rl.lhs.rootOrder sys.sym <= sys.orderBound := sys.sym_order_le rl.lhs.rootSym
  have hrPos : 1 <= termOrder sys.sym rl.rhs := by
    cases h : rl.rhs with
    | app c _ => exact hpos c
    | var x =>
        exact hvarPos rl hrl x ((sys.rules_wf rl hrl).2.2.2.1 x (by rw [h]; simp [Term.hasVar]))
  have hrLe : termOrder sys.sym rl.rhs <= sys.orderBound := by
    cases h : rl.rhs with
    | app c _ => exact sys.sym_order_le c
    | var x =>
        exact (sys.rules_wf rl hrl).2.2.2.2.1 x
          ((sys.rules_wf rl hrl).2.2.2.1 x (by rw [h]; simp [Term.hasVar]))
  { src := (rl.src, Fin.mk (rl.lhs.rootOrder sys.sym - 1) (sub_one_lt_of_pos_le hlPos hlLe))
    lhs := rl.lhs
    dst := rl.dst.map (fun q =>
      (q, Fin.mk (termOrder sys.sym rl.rhs - 1) (sub_one_lt_of_pos_le hrPos hrLe)))
    rhs := rl.rhs }

/-- Positive-order-split AOTPS preserving flatness and non-determinism. -/
def splitPosSys {Sigma P : Type} (sys : AOTPS Sigma P)
    (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
    (hvarPos : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order) :
    AOTPS Sigma (SplitPosP P sys.orderBound) where
  orderBound := sys.orderBound
  sym := sys.sym
  sym_order_le := sys.sym_order_le
  rules := sys.rules.attach.map (fun pr => splitPosRule sys hpos hvarPos pr.1 pr.2)
  rules_wf := fun rl' hrl' => by
    match List.mem_map.mp hrl' with
    | Exists.intro pr (And.intro _ heq) => subst heq; exact sys.rules_wf pr.1 pr.2

/-- Control-state target automaton recognizing `T x Trees(Sigma)` with every state in `Q_+`. -/
def ctrlAut {Sigma P : Type} [FinAlpha Sigma] [DecidableEq P]
    (sys : AOTPS Sigma P) (hpos : forall a : Sigma, 1 <= sys.sym.ord a) (T : List P) :
    AltTreeAutomaton sys.sym (SplitPosP P sys.orderBound) where
  stateOrd := fun pr => pr.2.1 + 1
  trans := T.flatMap (fun p =>
    (FinAlpha.univ : List Sigma).map (fun a =>
      { state := (p, Fin.mk (sys.sym.ord a - 1)
          (sub_one_lt_of_pos_le (hpos a) (sys.sym_order_le a)))
        sym := a
        children := List.replicate (sys.sym.rank a) [] }))
  trans_arity := fun tr htr => by
    match List.mem_flatMap.mp htr with
    | Exists.intro p (And.intro _ hm) =>
        match List.mem_map.mp hm with
        | Exists.intro a (And.intro _ heq) => subst heq; exact List.length_replicate
  trans_ordered := fun tr htr => by
    match List.mem_flatMap.mp htr with
    | Exists.intro p (And.intro _ hm) =>
        match List.mem_map.mp hm with
        | Exists.intro a (And.intro _ heq) => subst heq; exact Nat.sub_add_cancel (hpos a)

/-- `ctrlAut` recognizes exactly `T x Trees(Sigma)` at the matching tree-order coordinate. -/
theorem ctrlAut_lang_iff {Sigma P : Type} [FinAlpha Sigma] [DecidableEq P]
    (sys : AOTPS Sigma P) (hpos : forall a : Sigma, 1 <= sys.sym.ord a) (T : List P)
    (p : P) (k : Fin sys.orderBound) (t : GTree sys.sym) :
    LangState (ctrlAut sys hpos T) [(p, k)] t <->
    Membership.mem T p /\ t.order = k.1 + 1 := by
  constructor
  . intro hlang
    have hord : t.order = k.1 + 1 :=
      (hasRun_root_ord hlang (p, k) (List.mem_cons_self ..)).symm
    match hlang with
    | Exists.intro rt (And.intro hroot hval) =>
        match GTree.cases_app t with
        | Exists.intro a (Exists.intro ts (Exists.intro _ htEq)) =>
            cases rt with
            | leaf _ => rw [htEq] at hval; cases hval
            | node S rs =>
                rw [htEq] at hval
                match (validRunTree_app_iff _ S rs _ _).mp hval with
                | And.intro _ (And.intro _ (And.intro
                    (And.intro _ (Exists.intro chosen (And.intro hrel _))) _)) =>
                    have hpS : Membership.mem S (p, k) := by
                      dsimp only [RunTree.root] at hroot; rw [hroot]; exact List.mem_cons_self ..
                    match listRel_mem_left hrel hpS with
                    | Exists.intro tr (And.intro _ (And.intro htrA (And.intro htrSt _))) =>
                        match List.mem_flatMap.mp htrA with
                        | Exists.intro p' (And.intro hp' hm) =>
                            match List.mem_map.mp hm with
                            | Exists.intro a' (And.intro _ htrEq) =>
                                subst htrEq
                                have hpEq : p' = p := congrArg Prod.fst htrSt
                                subst hpEq; exact And.intro hp' hord
  . intro h
    match GTree.cases_app t with
    | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
        have haOrd : sys.sym.ord a = k.1 + 1 := by
          rw [<- GTree.order_mkApp sys.sym a ts hlen, <- htEq]; exact h.2
        have hkEq : Fin.mk (sys.sym.ord a - 1)
            (sub_one_lt_of_pos_le (hpos a) (sys.sym_order_le a)) = k :=
          Fin.ext (by dsimp only; rw [haOrd, Nat.add_sub_cancel])
        let tr : ATATrans Sigma (SplitPosP P sys.orderBound) :=
          { state := (p, k), sym := a, children := List.replicate (sys.sym.rank a) [] }
        have htrIn : Membership.mem (ctrlAut sys hpos T).trans tr := by
          dsimp only [ctrlAut]; rw [List.mem_flatMap]
          refine Exists.intro p
            (And.intro h.1 (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) ?_))))
          dsimp only [tr]; rw [hkEq]
        have hchRuns : forall pr, Membership.mem (tr.children.zip (ts.map GTree.term)) pr ->
            HasRun (ctrlAut sys hpos T) pr.1 pr.2 := by
          intro pr hpr
          have hmem := List.of_mem_zip hpr
          have hnil : pr.1 = [] := (List.mem_replicate.mp hmem.1).2
          match List.mem_map.mp hmem.2 with
          | Exists.intro ti (And.intro _ htiEq) =>
              rw [hnil, <- htiEq]; exact hasRun_empty (ctrlAut sys hpos T) ti.wellArity
        have hclen : tr.children.length = (ts.map GTree.term).length := by
          dsimp only [tr]; rw [List.length_replicate, list_map_length, hlen]
        match build_child_runTrees (ctrlAut sys hpos T) tr.children (ts.map GTree.term)
            hclen hchRuns with
        | Exists.intro rs (And.intro hrsMap hrsVal) =>
            dsimp only [LangState]; rw [htEq]; dsimp only [GTree.mkApp]
            refine Exists.intro (.node [(p, k)] rs) (And.intro rfl ?_)
            rw [validRunTree_app_iff]
            have hrl : rs.length = (ts.map GTree.term).length := by
              rw [<- list_map_length RunTree.root rs, hrsMap]; exact hclen
            refine And.intro (by rw [list_map_length]; exact hlen)
              (And.intro hrl (And.intro ?_ hrsVal))
            rw [hrsMap]; exact setStep_singleton (ctrlAut sys hpos T) htrIn

/-- Theorem 4 (`(n - 1)`-EXPTIME control-state reachability for flat non-deterministic AOTPSs,
    `n >= 2`): exact backward-reachability recognition via `satAutB` together with `(n - 2)`-fold
    exponential active state universe and `(n - 1)`-fold exponential active transition count. -/
theorem thm4_control_state_reachability_n_minus_1_exp {Sigma P : Type}
    [FinAlpha Sigma] [FinAlpha P] [DecidableEq Sigma] [DecidableEq P]
    (sys : AOTPS Sigma P) (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
    (hvarPos : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order)
    (hn2 : 2 <= sys.orderBound) (hflat : IsFlat sys) (hndSys : IsNonDet sys) (T : List P) :
    let sSys := splitPosSys sys hpos hvarPos
    let cAut := ctrlAut sys hpos T
    let hordM : forall rl, Membership.mem sSys.rules rl ->
        cAut.stateOrd rl.src = rl.lhs.rootOrder sSys.sym := by
      intro rl hrl; match List.mem_map.mp hrl with
      | Exists.intro pr (And.intro _ heq) =>
          subst heq; dsimp only [splitPosRule, ctrlAut]; exact Nat.sub_add_cancel (hpos pr.1.lhs.rootSym)
    let activeTrans := listDedup (((satAutB sSys cAut (fun x => x) hordM).trans.filter
      (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
        ({ state := tr.state.1
           sym := tr.sym
           children := tr.children.map (fun cs => (q2CanonUniv sSys cAut).filter
             (fun r => (cs.map Subtype.val).contains r)) } :
          ATATrans Sigma (RawSatState Sigma (SplitPosP P sys.orderBound)
            (SplitPosP P sys.orderBound)))))
    (forall (p : P) (t : GTree sys.sym),
      have htPos : 1 <= t.order := by
        match GTree.cases_app t with
        | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
            rw [htEq, GTree.order_mkApp]; exact hpos a
      have htLe : t.order <= sys.orderBound := gtree_order_le sys t
      LangState (satAutB sSys cAut (fun x => x) hordM)
        [origSat sSys cAut (p, Fin.mk (t.order - 1) (sub_one_lt_of_pos_le htPos htLe))] t <->
      PreStar sys (fun c => Membership.mem T c.1) (p, t)) /\
    (q2CanonUniv sSys cAut).length <= nexp (sys.orderBound - 2) (thm15Seed sSys cAut) + 1 /\
    activeTrans.length <=
      nexp (sys.orderBound - 1)
        (thm15Seed sSys cAut + (FinAlpha.univ : List Sigma).length + maxSymbolRank sSys + 4) := by
  intro sSys cAut hordM activeTrans
  let cPs := (FinAlpha.univ : List (SplitPosP P sys.orderBound)).filter (fun pr => T.contains pr.1)
  have hmaxEq : satMaxOrd sSys cAut = sys.orderBound := by
    unfold satMaxOrd
    have hle : ((FinAlpha.univ : List (SplitPosP P sys.orderBound)).foldl
        (fun acc q => Nat.max acc (cAut.stateOrd q)) 0) <= sys.orderBound := by
      have hgen : forall (xs : List (SplitPosP P sys.orderBound)) (acc : Nat),
          acc <= sys.orderBound ->
          xs.foldl (fun a q => Nat.max a (cAut.stateOrd q)) acc <= sys.orderBound := by
        intro xs; induction xs with
        | nil => intro acc h; exact h
        | cons x xs' ih => intro acc h; exact ih _ (Nat.max_le.mpr (And.intro h x.2.2))
      exact hgen _ 0 (Nat.zero_le _)
    exact Nat.max_eq_left hle
  have hordPos : OrderPositive sSys cAut :=
    And.intro hpos (fun _ => Nat.succ_le_succ (Nat.zero_le _))
  have hflatS : IsFlat sSys := by
    intro rl hrl; match List.mem_map.mp hrl with
    | Exists.intro pr (And.intro _ heq) => subst heq; exact hflat pr.1 pr.2
  have hndS : IsNonDet sSys := by
    intro rl hrl; match List.mem_map.mp hrl with
    | Exists.intro pr (And.intro _ heq) =>
        subst heq; dsimp only [splitPosRule]; rw [list_map_length]; exact hndSys pr.1 pr.2
  have hnnC : NonNAltBase cAut (satMaxOrd sSys cAut) (fun _ => true) :=
    { minus_ord_lt := fun _ h => by cases h
      minus_closed := fun _ _ h => by cases h
      plus_at_most_one := fun tr htr _ => by
        match List.mem_flatMap.mp htr with
        | Exists.intro _ (And.intro _ hm) =>
            match List.mem_map.mp hm with
            | Exists.intro a (And.intro _ heq) =>
                subst heq; dsimp only
                have h0 : ((List.replicate (sys.sym.rank a)
                    ([] : List (SplitPosP P sys.orderBound))).map
                    (fun cs => ((canonSet cs).filter (fun _ => true)).length)).sum = 0 := by
                  refine (sum_eq_zero_iff _).mpr (fun n hn => ?_)
                  match List.mem_map.mp hn with
                  | Exists.intro cs (And.intro hcs hneq) =>
                      rw [<- hneq, (List.mem_replicate.mp hcs).2, canonSet_nil]; rfl
                rw [h0]; exact Nat.zero_le 1 }
  have hready : SaturationReady sSys cAut (fun x => x) cPs :=
    { embed_inj := fun h => h
      no_incoming_to_P := fun tr htr cs hcs _ hmem => by
        match List.mem_flatMap.mp htr with
        | Exists.intro _ (And.intro _ hm) =>
            match List.mem_map.mp hm with
            | Exists.intro _ (And.intro _ heq) =>
                subst heq; rw [(List.mem_replicate.mp hcs).2] at hmem; cases hmem
      out_only_in_Ps := fun tr htr pr hst => by
        match List.mem_flatMap.mp htr with
        | Exists.intro p' (And.intro hp' hm) =>
            match List.mem_map.mp hm with
            | Exists.intro _ (And.intro _ heq) =>
                subst heq; have hpEq : p' = pr.1 := congrArg Prod.fst hst
                subst hpEq
                exact List.mem_filter.mpr
                  (And.intro (FinAlpha.mem_univ pr) (List.contains_iff_mem.mpr hp'))
      rule_ord_match := hordM }
  have hpreEq : forall (p : P) (t : GTree sys.sym),
      have htPos : 1 <= t.order := by
        match GTree.cases_app t with
        | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
            rw [htEq, GTree.order_mkApp]; exact hpos a
      have htLe : t.order <= sys.orderBound := gtree_order_le sys t
      PreStar sSys (LangConfig cAut (fun x => x) cPs)
        ((p, Fin.mk (t.order - 1) (sub_one_lt_of_pos_le htPos htLe)), t) <->
      PreStar sys (fun c => Membership.mem T c.1) (p, t) := by
    intro p t htPos htLe
    let kOf : GTree sys.sym -> Fin sys.orderBound := fun g =>
      have hgPos : 1 <= g.order := by
        match GTree.cases_app g with
        | Exists.intro a (Exists.intro ts (Exists.intro hlen hgEq)) =>
            rw [hgEq, GTree.order_mkApp]; exact hpos a
      Fin.mk (g.order - 1) (sub_one_lt_of_pos_le hgPos (gtree_order_le sys g))
    constructor
    . intro hpre
      have hind := preStar_iff_indPreStar.mp hpre
      have hgen : forall c : AOTPSConfig sSys.sym (SplitPosP P sys.orderBound),
          IndPreStar sSys (LangConfig cAut (fun x => x) cPs) c ->
          IndPreStar sys (fun c' => Membership.mem T c'.1) (c.1.1, c.2) := by
        intro c hc; induction hc with
        | @base c0 hc0 =>
            exact IndPreStar.base ((ctrlAut_lang_iff sys hpos T c0.1.1 c0.1.2 c0.2).mp hc0.2).1
        | @step c0 U0 hstep _ ih =>
            match hstep with
            | Exists.intro rl' (And.intro hrl' (And.intro hsrc
                (Exists.intro sigma (And.intro hgs (And.intro hterm
                  (Exists.intro u (And.intro huTerm hU))))))) =>
                match List.mem_map.mp hrl' with
                | Exists.intro pr (And.intro _ hrlEq) =>
                    subst hrlEq
                    have hsrc0 : pr.1.src = c0.1.1 := congrArg Prod.fst hsrc
                    have hstep0 : StepCfg sys (c0.1.1, c0.2) (pr.1.dst.map (fun q => (q, u))) :=
                      Exists.intro pr.1 (And.intro pr.2 (And.intro hsrc0 (Exists.intro sigma
                        (And.intro hgs (And.intro hterm
                          (Exists.intro u (And.intro huTerm rfl)))))))
                    refine IndPreStar.step hstep0 (fun cfg0 hcfg0 => ?_)
                    cases List.mem_map.mp hcfg0 with
                    | intro q hqPair =>
                        rw [<- hqPair.2]
                        have hmemU : Exists (fun k' => Membership.mem U0 ((q, k'), u)) := by
                          rw [hU]; dsimp only [splitPosRule]
                          exact Exists.intro _ (List.mem_map.mpr (Exists.intro _
                            (And.intro (List.mem_map.mpr (Exists.intro q (And.intro hqPair.1 rfl)))
                              rfl)))
                        cases hmemU with | intro k' hk' => exact ih ((q, k'), u) hk'
      exact preStar_iff_indPreStar.mpr (hgen _ hind)
    . intro hpre
      have hind := preStar_iff_indPreStar.mp hpre
      have hgen : forall c : AOTPSConfig sys.sym P,
          IndPreStar sys (fun c' => Membership.mem T c'.1) c ->
          IndPreStar sSys (LangConfig cAut (fun x => x) cPs) ((c.1, kOf c.2), c.2) := by
        intro c hc; induction hc with
        | @base c0 hc0 =>
            refine IndPreStar.base (And.intro
              (List.mem_filter.mpr (And.intro (FinAlpha.mem_univ _) (List.contains_iff_mem.mpr hc0)))
              ((ctrlAut_lang_iff sys hpos T c0.1 (kOf c0.2) c0.2).mpr (And.intro hc0 ?_)))
            dsimp only [kOf]
            have hgPos : 1 <= c0.2.order := by
              match GTree.cases_app c0.2 with
              | Exists.intro a (Exists.intro ts (Exists.intro hlen hgEq)) =>
                  rw [hgEq, GTree.order_mkApp]; exact hpos a
            exact (Nat.sub_add_cancel hgPos).symm
        | @step c0 U0 hstep _ ih =>
            match hstep with
            | Exists.intro rl (And.intro hrl (And.intro hsrc
                (Exists.intro sigma (And.intro hgs (And.intro hterm
                  (Exists.intro u (And.intro huTerm hU))))))) =>
                let rl' := splitPosRule sys hpos hvarPos rl hrl
                have hrl' : Membership.mem sSys.rules rl' :=
                  List.mem_map.mpr (Exists.intro (Subtype.mk rl hrl)
                    (And.intro (List.mem_attach _ _) rfl))
                have hkSrc : rl'.src = (c0.1, kOf c0.2) := by
                  apply Prod.ext hsrc; apply Fin.ext
                  dsimp only [rl', splitPosRule, kOf, GTree.order]; rw [hterm]
                  rw [termOrder_subst_on sys.sym hgs rl.lhs.toTerm (fun _ hx => hx)]
                  cases rl.lhs <;> rfl
                have hkU : kOf u = Fin.mk (termOrder sys.sym rl.rhs - 1) (by
                    have hrPos : 1 <= termOrder sys.sym rl.rhs := by
                      cases h : rl.rhs with
                      | app c _ => exact hpos c
                      | var x =>
                          exact hvarPos rl hrl x
                            ((sys.rules_wf rl hrl).2.2.2.1 x (by rw [h]; simp [Term.hasVar]))
                    have hrLe : termOrder sys.sym rl.rhs <= sys.orderBound := by
                      cases h : rl.rhs with
                      | app c _ => exact sys.sym_order_le c
                      | var x =>
                          exact (sys.rules_wf rl hrl).2.2.2.2.1 x
                            ((sys.rules_wf rl hrl).2.2.2.1 x (by rw [h]; simp [Term.hasVar]))
                    exact sub_one_lt_of_pos_le hrPos hrLe) := by
                  apply Fin.ext; dsimp only [kOf, GTree.order]; rw [huTerm]
                  rw [termOrder_subst_on sys.sym hgs rl.rhs
                    (fun x hx => (sys.rules_wf rl hrl).2.2.2.1 x hx)]
                have hstep' : StepCfg sSys ((c0.1, kOf c0.2), c0.2)
                    (rl'.dst.map (fun pk => (pk, u))) :=
                  Exists.intro rl' (And.intro hrl' (And.intro hkSrc (Exists.intro sigma
                    (And.intro hgs (And.intro hterm (Exists.intro u (And.intro huTerm rfl)))))))
                refine IndPreStar.step hstep' (fun cfg' hcfg' => ?_)
                match List.mem_map.mp hcfg' with
                | Exists.intro pk (And.intro hpk heq) =>
                    subst heq; dsimp only [rl', splitPosRule] at hpk
                    match List.mem_map.mp hpk with
                    | Exists.intro q (And.intro hq hpkEq) =>
                        rw [<- hpkEq, <- hkU]
                        exact ih (q, u)
                          (by rw [hU, List.mem_map]; exact Exists.intro q (And.intro hq rfl))
      exact preStar_iff_indPreStar.mpr (hgen (p, t) hind)
  refine And.intro (fun p t => ?_) (And.intro ?_ ?_)
  . exact (lem2_saturation_correct hready _ t).trans (hpreEq p t)
  . have h1 := thm15_q2_state_tower_bound sSys cAut hordPos (by rw [hmaxEq]; exact hn2)
    rw [hmaxEq] at h1; exact h1
  . have h2 := thm15_q2_trans_tower_bound sSys cAut (fun x => x) hordM (fun _ => true)
      hordPos (by rw [hmaxEq]; exact hn2) (by rw [hmaxEq]; exact Nat.le_refl _)
      hflatS hndS hnnC (fun _ => rfl)
    rw [hmaxEq] at h2; exact h2

/-- Full paper definition of a non-`n`-alternating ATA carrying an explicit distinguished order-`n`
    universal state `pN in Q_-` (`Appendix B`). -/
structure NonNAltWithPN {Sigma Q : Type} [FinAlpha Q] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (n : Nat) (isPlus : Q -> Bool) (pN : Q) :
    Prop where
  -- `pN` belongs to `Q_-` and has order `n`.
  pN_minus : isPlus pN = false /\ A.stateOrd pN = n
  -- `pN` is the unique order-`n` state in `Q_-` (all other `Q_-` states have order `< n`).
  minus_ord_lt_or_pN : forall q : Q, isPlus q = false -> A.stateOrd q <= n ->
    (A.stateOrd q < n \/ q = pN)
  -- `pN` transitions read every order-`n` symbol with all-empty child sets.
  pN_trans_sound : forall tr : ATATrans Sigma Q, Membership.mem A.trans tr -> tr.state = pN ->
    tr.children = List.replicate (sym.rank tr.sym) []
  -- `pN` accepts every order-`n` symbol.
  pN_trans_complete : forall a : Sigma, sym.ord a = n ->
    Membership.mem A.trans { state := pN, sym := a, children := List.replicate (sym.rank a) [] }
  -- `Q_-` is closed under transitions.
  minus_closed : forall tr : ATATrans Sigma Q, Membership.mem A.trans tr -> isPlus tr.state = false ->
    forall cs, Membership.mem tr.children cs -> forall q, Membership.mem cs q -> isPlus q = false
  -- `Q_+` transitions have at most one distinct `Q_+` state across all children.
  plus_at_most_one : forall tr : ATATrans Sigma Q, Membership.mem A.trans tr ->
    isPlus tr.state = true ->
    (tr.children.map (fun cs => ((canonSet cs).filter isPlus).length)).sum <= 1

/-- In a `NonNAltWithPN` automaton, the distinguished state `pN` accepts a ground tree `t` iff
    `t.order = n` (identical semantics to `univOrd n`, justifying Appendix B's gluing of `p^x`
    and `p^n`). -/
theorem nonNAltWithPN_pN_lang_iff {Sigma Q : Type} [FinAlpha Q] [DecidableEq Q]
    {sym : OrdSym Sigma} {A : AltTreeAutomaton sym Q} {n : Nat} {isPlus : Q -> Bool} {pN : Q}
    (hnn : NonNAltWithPN A n isPlus pN) (t : GTree sym) :
    LangState A [pN] t <-> t.order = n := by
  constructor
  . intro hlang
    exact (hasRun_root_ord hlang pN (List.mem_cons_self ..)).symm.trans hnn.pN_minus.2
  . intro hord
    match GTree.cases_app t with
    | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
        have haOrd : sym.ord a = n := by
          rw [<- GTree.order_mkApp sym a ts hlen, <- htEq]; exact hord
        let tr : ATATrans Sigma Q :=
          { state := pN, sym := a, children := List.replicate (sym.rank a) [] }
        have htrIn : Membership.mem A.trans tr := hnn.pN_trans_complete a haOrd
        have hclen : tr.children.length = (ts.map GTree.term).length := by
          dsimp only [tr]; rw [List.length_replicate, list_map_length, hlen]
        have hzip : forall pr, Membership.mem (tr.children.zip (ts.map GTree.term)) pr ->
            HasRun A pr.1 pr.2 := by
          intro pr hpr; have hm := List.of_mem_zip hpr
          have hnil : pr.1 = [] := (List.mem_replicate.mp hm.1).2
          match List.mem_map.mp hm.2 with
          | Exists.intro ti (And.intro _ htiEq) =>
              rw [hnil, <- htiEq]; exact hasRun_empty A ti.wellArity
        match build_child_runTrees A tr.children (ts.map GTree.term) hclen hzip with
        | Exists.intro rs (And.intro hrsMap hrsVal) =>
            dsimp only [LangState]; rw [htEq]; dsimp only [GTree.mkApp]
            refine Exists.intro (.node [pN] rs) (And.intro rfl ?_)
            rw [validRunTree_app_iff]
            have hrl : rs.length = (ts.map GTree.term).length := by
              rw [<- list_map_length RunTree.root rs, hrsMap]; exact hclen
            refine And.intro (by rw [list_map_length]; exact hlen)
              (And.intro hrl (And.intro ?_ hrsVal))
            rw [hrsMap]; exact setStep_singleton A htrIn

end PNP.ClementePSW15
