/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KikuchiAoto21LPOSufficientCompletenessCore
import PNP.KikuchiAoto21GlobalAndLocalDerivation
import PNP.KikuchiAoto21ManySortedLocalCompleteness

/-!
# Kikuchi and Aoto (2021): Sufficient Completeness of Non-Terminating TRSs Master Atlas

Zero-Mathlib top-level certification atlas packaging the complete formalization of Kentaro Kikuchi
and Takahito Aoto, *"Simple Derivation Systems for Proving Sufficient Completeness of
Non-Terminating Term Rewriting Systems"*, *41st FSTTCS 2021*, LIPIcs Vol. 213, Article 49,
pp. 49:1-49:15 (`doi:10.4230/LIPIcs.FSTTCS.2021.49`), including Appendix A.

## Packaged Suites
1. **`LPOAndTRSFoundationsSuite`:** Context characterization of rewriting, **Proposition 2**
   (terminating SC iff quasi-reducible), **Proposition 4** (LPO simplification order and variable
   inclusion with explicit well-founded precedence), and **Lemma 5** (`D > C` non-constructor
   domination over constructor terms).
2. **`GlobalAndSignatureLocalSuite`:** Section 3 global sufficient completeness (**Lemmas 9, 11**
   and **Theorem 12**) and Section 4 signature-restricted local sufficient completeness under the
   repaired three-inequality precedence `LocalPrec` (**Lemmas 18, 19, 21, 23** and **Theorem 24**).
3. **`ManySortedLocalSuite`:** Section 5 sort-partitioned local sufficient completeness under
   conditions S1-S4 (**Lemmas 29, 31, 33** and **Theorem 34**, citing Lemma 29).
4. **`ExamplesAndRepairsSuite`:** All six concrete non-terminating paper examples (**Examples 13,
   14, 15, 25, 28 & 35, and Appendix A Example 36**) plus all four kernel-checked necessity
   counterexamples (non-WF infinite precedence, empty `F' \ C` refuting Lemma 18, guard-variable
   collision refuting Lemma 11, and dropping S4 refuting both Lemma 31 and Theorem 34).
-/

set_option autoImplicit false

namespace PNP.NonTerminatingTRSSuffCompKikuchiAoto21Atlas

open PNP.Huet80AbstractRewritingCore
open PNP.KikuchiAoto21

/-! ## Section 1: Packaged Verification Suites -/

/-- Suite 1: Many-sorted term rewriting foundations, Proposition 2, Proposition 4, and Lemma 5. -/
structure LPOAndTRSFoundationsSuite : Prop where
  -- Context-based equivalence `s ->R t <-> exists C l r sigma, s = C[l sigma] /\ t = C[r sigma]`.
  step_iff_ctx :
    forall {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym},
      Step Sig R s t <->
        Exists fun c : Context Sig.SortTy Sig.Sym =>
        Exists fun rl : Rule Sig =>
        Exists fun sigma : Subst Sig.SortTy Sig.Sym =>
          List.Mem rl R /\ WellSortedSubst Sig sigma /\
          s = c.fill (subst sigma rl.lhs) /\ t = c.fill (subst sigma rl.rhs)
  -- Proposition 2: a terminating TRS is globally sufficiently complete iff it is quasi-reducible.
  proposition2 :
    forall {Sig : Signature} {R : TRS Sig},
      Terminating Sig R -> (GlobalSC Sig R <-> QuasiReducible Sig R)
  -- Proposition 4: for any well-founded strict partial order `prec`, `lpoGt prec` is a
  -- simplification order satisfying `V(t) <= V(s)`.
  proposition4 :
    forall {S F : Type} (prec : F -> F -> Prop),
      (forall f, Not (prec f f)) ->
      (forall f g h, prec f g -> prec g h -> prec f h) ->
      WellFounded (fun g f => prec f g) ->
      SimplificationOrder (S := S) (lpoGt prec) /\
      (forall s t : Term S F, lpoGt prec s t ->
        forall v : Var S, List.Mem v (termVars t) -> List.Mem v (termVars s))
  -- Lemma 5: under `D > C`, every ground non-constructor term LPO-dominates every ground
  -- constructor term.
  lemma5 :
    forall {Sig : Signature} {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop},
      GlobalPrec Sig R prec ->
      forall {sg tg : Term Sig.SortTy Sig.Sym},
        IsGround sg -> Not (IsCtorTerm (IsCtor Sig R) sg) ->
        IsGround tg -> IsCtorTerm (IsCtor Sig R) tg -> lpoGt prec sg tg

/-- Certificate for `LPOAndTRSFoundationsSuite`. -/
theorem lpoAndTRSFoundationsSuite_cert : LPOAndTRSFoundationsSuite where
  step_iff_ctx := step_iff_context
  proposition2 := proposition2_terminating_sc_iff_quasiReducible
  proposition4 := proposition4_lpo_simplification_order
  lemma5 := fun hp _ _ h1 h2 h3 h4 => lemma5_lpoGt_nonCtor_ctor hp h1 h2 h3 h4

/-- Suite 2: Global sufficient completeness (Section 3) and signature-restricted local sufficient
completeness (Section 4). -/
structure GlobalAndSignatureLocalSuite : Prop where
  -- Lemma 9: `Gamma ~~> Gamma'` preserves `VP`.
  lemma9 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig}
      {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma Gamma' : GuardedSet Sig},
      VP Sig Gamma -> DerivStep Sig R prec Gamma Gamma' -> VP Sig Gamma'
  -- Lemma 11: backward preservation of `WIS` under `DerivStep` and `GlobalPrec`.
  lemma11 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig}
      {prec : Sig.Sym -> Sig.Sym -> Prop}, GlobalPrec Sig R prec ->
      forall {Gamma Gamma' : GuardedSet Sig},
        WellSortedGamma Sig Gamma -> VP Sig Gamma ->
        DerivStep Sig R prec Gamma Gamma' -> WIS Sig R prec Gamma' -> WIS Sig R prec Gamma
  -- Theorem 12: empty-set derivations for every `h in F` certify global sufficient completeness.
  theorem12 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig}
      {prec : Sig.Sym -> Sig.Sym -> Prop}, GlobalPrec Sig R prec ->
      (forall h : Sig.Sym, Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStep Sig R prec) [initGuarded Sig h xs] []) -> GlobalSC Sig R
  -- Lemma 18: under repaired `LocalPrec`, `lpoGt` preserves membership in `T(F' U C, V)`.
  lemma18 :
    forall {Sig : Signature} {R : TRS Sig} {F' : Sig.Sym -> Prop}
      {prec : Sig.Sym -> Sig.Sym -> Prop}, LocalPrec Sig R F' prec ->
      forall {s t : Term Sig.SortTy Sig.Sym},
        OnlySyms (InF'OrCtor Sig R F') s -> lpoGt prec s t -> OnlySyms (InF'OrCtor Sig R F') t
  -- Lemma 19: `Gamma ~~>_l Gamma'` preserves `VP`.
  lemma19 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig}
      {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma Gamma' : GuardedSet Sig},
      VP Sig Gamma -> DerivStepL Sig R prec Gamma Gamma' -> VP Sig Gamma'
  -- Lemma 21: `Gamma ~~>_l Gamma'` preserves `SigP`.
  lemma21 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {F' : Sig.Sym -> Prop}
      {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma Gamma' : GuardedSet Sig},
      SigP Sig R F' Gamma -> DerivStepL Sig R prec Gamma Gamma' -> SigP Sig R F' Gamma'
  -- Lemma 23: backward preservation of `WIS_l` under `DerivStepL` and repaired `LocalPrec`.
  lemma23 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {F' : Sig.Sym -> Prop}
      {prec : Sig.Sym -> Sig.Sym -> Prop}, LocalPrec Sig R F' prec ->
      forall {Gamma Gamma' : GuardedSet Sig},
        WellSortedGamma Sig Gamma -> VP Sig Gamma -> SigP Sig R F' Gamma ->
        DerivStepL Sig R prec Gamma Gamma' -> WISL Sig R F' prec Gamma' -> WISL Sig R F' prec Gamma
  -- Theorem 24: empty-set `~~>_l*` derivations for every `h in F'` certify local SC on `T(F' U C)`
  -- and hence on `T(F')`.
  theorem24 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {F' : Sig.Sym -> Prop}
      {prec : Sig.Sym -> Sig.Sym -> Prop}, LocalPrec Sig R F' prec ->
      (forall h : Sig.Sym, F' h -> Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStepL Sig R prec) [initGuarded Sig h xs] []) ->
      LocalSC Sig R (InF'OrCtor Sig R F') /\ LocalSC Sig R F'

/-- Certificate for `GlobalAndSignatureLocalSuite`. -/
theorem globalAndSignatureLocalSuite_cert : GlobalAndSignatureLocalSuite where
  lemma9 := lemma9_vp_preserved
  lemma11 := fun hp _ _ hws hvp hst hw => lemma11_wis_backward hp hws hvp hst hw
  theorem12 := theorem12_global_sufficient_completeness
  lemma18 := fun hp _ _ hs hlt => lemma18_lpoGt_preserves_subsig hp hs hlt
  lemma19 := lemma19_vp_preserved
  lemma21 := lemma21_sigP_preserved
  lemma23 := fun hp _ _ hws hvp hsig hst hw => lemma23_wisL_backward hp hws hvp hsig hst hw
  theorem24 := theorem24_local_sufficient_completeness_sig

/-- Suite 3: Sort-partitioned local sufficient completeness (Section 5: Lemmas 29, 31, 33 and
Theorem 34). -/
structure ManySortedLocalSuite : Prop where
  -- Lemma 29: `Gamma ~~>_S Gamma'` preserves `VP`.
  lemma29 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {sp : SortPartition Sig R}
      {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma Gamma' : GuardedSet Sig},
      VP Sig Gamma -> DerivStepS Sig R sp prec Gamma Gamma' -> VP Sig Gamma'
  -- Lemma 31: `Gamma ~~>_S Gamma'` preserves `SrtP` under condition S4.
  lemma31 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {sp : SortPartition Sig R}
      {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma Gamma' : GuardedSet Sig},
      WellSortedGamma Sig Gamma -> SrtP Sig sp Gamma ->
      DerivStepS Sig R sp prec Gamma Gamma' -> SrtP Sig sp Gamma'
  -- Lemma 33: backward preservation of `WIS_S` under `DerivStepS` and `GlobalPrec`.
  lemma33 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {sp : SortPartition Sig R}
      {prec : Sig.Sym -> Sig.Sym -> Prop}, GlobalPrec Sig R prec ->
      forall {Gamma Gamma' : GuardedSet Sig},
        WellSortedGamma Sig Gamma -> VP Sig Gamma -> SrtP Sig sp Gamma ->
        DerivStepS Sig R sp prec Gamma Gamma' -> WISS Sig R sp prec Gamma' -> WISS Sig R sp prec Gamma
  -- Theorem 34 (citing Lemma 29): empty-set `~~>_S*` derivations for every `h in F_0` certify
  -- local sufficient completeness on `T_0`.
  theorem34 :
    forall {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {sp : SortPartition Sig R}
      {prec : Sig.Sym -> Sig.Sym -> Prop}, GlobalPrec Sig R prec ->
      (forall h : Sig.Sym, InF0 sp h -> Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStepS Sig R sp prec) [initGuarded Sig h xs] []) -> LocalSCSort Sig R sp

/-- Certificate for `ManySortedLocalSuite`. -/
theorem manySortedLocalSuite_cert : ManySortedLocalSuite where
  lemma29 := lemma29_vp_preserved
  lemma31 := lemma31_srtP_preserved
  lemma33 := fun hp _ _ hws hvp hsrt hst hw => lemma33_wisS_backward hp hws hvp hsrt hst hw
  theorem34 := theorem34_local_sufficient_completeness_sort

/-- Suite 4: All six concrete non-terminating paper examples and all four adversarial necessity
counterexamples. -/
structure ExamplesAndRepairsSuite : Prop where
  -- Example 13 (`R1`): non-terminating Boolean TRS certified globally sufficiently complete.
  example13_R1 : Not (Terminating b1Sig ex13TRS) /\ GlobalSC b1Sig ex13TRS
  -- Example 14 (`R2 = R1 \ {(1)}`): non-terminating Boolean TRS certified globally SC (Figure 3).
  example14_R2 : Not (Terminating b1Sig ex14TRS) /\ GlobalSC b1Sig ex14TRS
  -- Example 15 (`R3`): non-terminating double/if/sub TRS certified globally SC (Figure 4).
  example15_R3 : Not (Terminating n3Sig ex15TRS) /\ GlobalSC n3Sig ex15TRS
  -- Example 25 (`R4 = R3 \ {(4)}`): non-terminating, not globally SC, yet locally SC on `{d, s, 0}`.
  example25_R4 :
    Not (Terminating n3Sig ex25TRS) /\ Not (GlobalSC n3Sig ex25TRS) /\ LocalSC n3Sig ex25TRS ex25F'
  -- Examples 28 and 35 (`R5`): non-terminating stream TRS, not globally SC, locally SC on `T_0`.
  examples28_35_R5 :
    Not (Terminating r5Sig ex28TRS) /\ Not (GlobalSC r5Sig ex28TRS) /\
    LocalSCSort r5Sig ex28TRS r5SortPartition
  -- Example 36 (`R6`, Appendix A): non-terminating `a/b/f/c` TRS certified globally SC.
  example36_R6 : Not (Terminating r6Sig ex36TRS) /\ GlobalSC r6Sig ex36TRS
  -- Necessity of explicit well-foundedness of `prec` in Proposition 4 on infinite signatures.
  nonwf_prec_breaks_lpo_wf :
    let prec : Nat -> Nat -> Prop := fun m n => m < n
    (forall f, Not (prec f f)) /\
    (forall f g h, prec f g -> prec g h -> prec f h) /\
    Not (WellFounded (LpoLt (S := Unit) prec))
  -- Counterexample E1: empty `F' \ C` satisfies literal ternary Definition 17 vacuously yet
  -- refutes Lemma 18; repaired `LocalPrec` rejects `e1Prec`.
  repair_E1_empty_diff :
    let F' : E1Sym -> Prop := fun f => f = .c0
    (forall f, Not (e1Prec f f)) /\
    (forall f g h, e1Prec f g -> e1Prec g h -> e1Prec f h) /\
    WellFounded (fun g f => e1Prec f g) /\
    (forall f f' g, IsDefined e1Sig e1TRS f -> Not (F' f) ->
      F' f' -> IsDefined e1Sig e1TRS f' -> IsCtor e1Sig e1TRS g -> e1Prec f f' /\ e1Prec f' g) /\
    OnlySyms (InF'OrCtor e1Sig e1TRS F') (.app .c0 [] : Term Unit E1Sym) /\
    lpoGt e1Prec (.app .c0 [] : Term Unit E1Sym) (.app .da []) /\
    Not (OnlySyms (InF'OrCtor e1Sig e1TRS F') (.app .da [] : Term Unit E1Sym)) /\
    Not (LocalPrec e1Sig e1TRS F' e1Prec)
  -- Counterexample E2: guard-variable collision in `Expand` refutes Lemma 11 even with `VP = True`.
  repair_E2_guard_collision :
    let x := uvar 0
    let y := uvar 1
    let gt0 : GuardedTerm e2Sig :=
      { term := e2App1 .f (.var x), guard := [e2App1 .h (.var x), e2App1 .k (.var y)] }
    let Gamma : GuardedSet e2Sig := [gt0]
    let Gamma' : GuardedSet e2Sig :=
      [ applySubstGuarded (singleSubst x e2Zero) gt0,
        applySubstGuarded (singleSubst x (e2App1 .s (.var y))) gt0 ]
    GlobalPrec e2Sig e2TRS e2Prec /\ WellSortedGamma e2Sig Gamma /\ VP e2Sig Gamma /\
    Not (List.Mem y (termVars gt0.term)) /\
    Not (ExpandBranchValid e2Sig (IsCtor e2Sig e2TRS) gt0 x .s [y]) /\
    WIS e2Sig e2TRS e2Prec Gamma' /\ Not (WIS e2Sig e2TRS e2Prec Gamma)
  -- Counterexample E3: dropping condition S4 refutes both Lemma 31 and Theorem 34.
  repair_E3_drop_S4 :
    let y : Var E3Sort := Var.mk 0 .sL
    let G0 : GuardedSet e3Sig := [initGuarded e3Sig .box [y]]
    let G1 : GuardedSet e3Sig := [{ term := .var y, guard := [.app .box [.var y]] }]
    let bad : Term E3Sort E3Sym := .app .box [.app .fromS [.app .z0 []]]
    GlobalPrec e3Sig e3TRS e3Prec /\
    Not (Exists fun sp : SortPartition e3Sig e3TRS => sp.isS0 = e3IsS0) /\
    WellSortedGamma e3Sig G0 /\ e3SrtP G0 /\ e3DerivStep G0 G1 /\ Not (e3SrtP G1) /\
    (forall h : E3Sym, e3IsS0 (e3Sig.resSort h) = true ->
      Exists fun xs : List (Var E3Sort) => NoDupList xs /\ xs.map Var.sort = e3Sig.argSorts h /\
        RedStar e3DerivStep [initGuarded e3Sig h xs] []) /\
    e3InT0 bad /\ Not (SC e3Sig e3TRS bad) /\ Not (forall tg, e3InT0 tg -> SC e3Sig e3TRS tg)

/-- Certificate for `ExamplesAndRepairsSuite`. -/
theorem examplesAndRepairsSuite_cert : ExamplesAndRepairsSuite where
  example13_R1 := example13_R1_nonterminating_and_globalSC
  example14_R2 := example14_R2_nonterminating_and_globalSC
  example15_R3 := example15_R3_nonterminating_and_globalSC
  example25_R4 := example25_R4_localSC_not_globalSC
  examples28_35_R5 := examples28_35_R5_sortLocalSC_not_globalSC
  example36_R6 := example36_R6_nonterminating_and_globalSC
  nonwf_prec_breaks_lpo_wf := counterexample_nonwf_prec_breaks_lpo_wf
  repair_E1_empty_diff := counterexample_KA21_E1_empty_diff_refutes_lemma18
  repair_E2_guard_collision := counterexample_KA21_E2_guard_var_collision_refutes_lemma11
  repair_E3_drop_S4 := counterexample_KA21_E3_drop_S4_refutes_lemma31_and_theorem34

/-! ## Section 2: Master Atlas Certificate and Direct Headline Exports -/

/-- Master bundled certificate combining all four verification suites for Kikuchi and Aoto (2021). -/
structure KikuchiAoto21SuffCompMaster : Prop where
  -- Many-sorted TRS foundations, Proposition 2, Proposition 4, and Lemma 5.
  foundations : LPOAndTRSFoundationsSuite
  -- Global SC (Section 3) and signature-restricted local SC (Section 4).
  globalAndSigLocal : GlobalAndSignatureLocalSuite
  -- Sort-partitioned local SC (Section 5).
  manySortedLocal : ManySortedLocalSuite
  -- All six concrete non-terminating paper examples and all four necessity counterexamples.
  examplesAndRepairs : ExamplesAndRepairsSuite

/-- **Master Atlas Certificate (`kikuchiAoto21_suff_comp_atlas`):** certifies the complete
zero-Mathlib formalization of Kikuchi and Aoto (FSTTCS 2021), including Appendix A and all
soundness repairs. -/
theorem kikuchiAoto21_suff_comp_atlas : KikuchiAoto21SuffCompMaster where
  foundations := lpoAndTRSFoundationsSuite_cert
  globalAndSigLocal := globalAndSignatureLocalSuite_cert
  manySortedLocal := manySortedLocalSuite_cert
  examplesAndRepairs := examplesAndRepairsSuite_cert

/-- Direct headline export of **Proposition 2** (terminating SC iff quasi-reducible). -/
theorem proposition2_export {Sig : Signature} {R : TRS Sig} (hterm : Terminating Sig R) :
    GlobalSC Sig R <-> QuasiReducible Sig R :=
  proposition2_terminating_sc_iff_quasiReducible hterm

/-- Direct headline export of **Proposition 4** (LPO simplification order under WF precedence). -/
theorem proposition4_export {S F : Type} (prec : F -> F -> Prop)
    (hIrr : forall f, Not (prec f f))
    (hTrans : forall f g h, prec f g -> prec g h -> prec f h)
    (hWf : WellFounded (fun g f => prec f g)) :
    SimplificationOrder (S := S) (lpoGt prec) /\
    (forall s t : Term S F, lpoGt prec s t ->
      forall v : Var S, List.Mem v (termVars t) -> List.Mem v (termVars s)) :=
  proposition4_lpo_simplification_order prec hIrr hTrans hWf

/-- Direct headline export of **Theorem 12** (global sufficient completeness). -/
theorem theorem12_export {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : GlobalPrec Sig R prec)
    (hderiv : forall h : Sig.Sym, Exists fun xs : List (Var Sig.SortTy) =>
      NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
      RedStar (DerivStep Sig R prec) [initGuarded Sig h xs] []) : GlobalSC Sig R :=
  theorem12_global_sufficient_completeness hp hderiv

/-- Direct headline export of **Theorem 24** (signature-restricted local SC under `LocalPrec`). -/
theorem theorem24_export {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {F' : Sig.Sym -> Prop} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : LocalPrec Sig R F' prec)
    (hderiv : forall h : Sig.Sym, F' h -> Exists fun xs : List (Var Sig.SortTy) =>
      NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
      RedStar (DerivStepL Sig R prec) [initGuarded Sig h xs] []) :
    LocalSC Sig R (InF'OrCtor Sig R F') /\ LocalSC Sig R F' :=
  theorem24_local_sufficient_completeness_sig hp hderiv

/-- Direct headline export of **Theorem 34** (sort-partitioned local SC on `T_0`). -/
theorem theorem34_export {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {sp : SortPartition Sig R} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : GlobalPrec Sig R prec)
    (hderiv : forall h : Sig.Sym, InF0 sp h -> Exists fun xs : List (Var Sig.SortTy) =>
      NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
      RedStar (DerivStepS Sig R sp prec) [initGuarded Sig h xs] []) : LocalSCSort Sig R sp :=
  theorem34_local_sufficient_completeness_sort hp hderiv

/-- Direct headline export certifying all six concrete non-terminating paper examples (`R1`..`R6`). -/
theorem six_nonterminating_examples_certified :
    (Not (Terminating b1Sig ex13TRS) /\ GlobalSC b1Sig ex13TRS) /\
    (Not (Terminating b1Sig ex14TRS) /\ GlobalSC b1Sig ex14TRS) /\
    (Not (Terminating n3Sig ex15TRS) /\ GlobalSC n3Sig ex15TRS) /\
    (Not (Terminating n3Sig ex25TRS) /\ Not (GlobalSC n3Sig ex25TRS) /\ LocalSC n3Sig ex25TRS ex25F') /\
    (Not (Terminating r5Sig ex28TRS) /\ Not (GlobalSC r5Sig ex28TRS) /\
      LocalSCSort r5Sig ex28TRS r5SortPartition) /\
    (Not (Terminating r6Sig ex36TRS) /\ GlobalSC r6Sig ex36TRS) :=
  And.intro example13_R1_nonterminating_and_globalSC
    (And.intro example14_R2_nonterminating_and_globalSC
      (And.intro example15_R3_nonterminating_and_globalSC
        (And.intro example25_R4_localSC_not_globalSC
          (And.intro examples28_35_R5_sortLocalSC_not_globalSC
            example36_R6_nonterminating_and_globalSC))))

end PNP.NonTerminatingTRSSuffCompKikuchiAoto21Atlas
