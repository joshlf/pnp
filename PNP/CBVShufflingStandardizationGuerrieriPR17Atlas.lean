/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GuerrieriPR17StandardizationConservativityTheorem

/-!
# Call-by-Value Shuffling Calculus Standardization and Conservativity Atlas (Guerrieri et al. 2017)

Pure Core Lean 4 (`0` external libraries, `Classical.choice`-free, zero external black-box
dependencies) master atlas unifying the four-module formalization of Giulio Guerrieri, Luca
Paolini, and Simona Ronchi Della Rocca, *"Standardization and Conservativity of a Refined
Call-by-Value Lambda-Calculus"* (*Logical Methods in Computer Science*, Vol. 13(4:29),
pp. 1-27, 2017, `doi:10.23638/LMCS-13(4:29)2017`; `arXiv:1611.07255`; extending *TLCA 2015*,
`doi:10.4230/LIPIcs.TLCA.2015.211`):

1. **Module 1 (`PNP.GuerrieriPR17ShufflingConfluenceCore`):**
   - De Bruijn `shift1` shuffling rules `Sigma1Step`, `Sigma3Step`, `SigmaStep`, and `VStep`
     (`Defs 2.4-2.6`), evaluation-frame equivalence (`Remark 2.5`), and value closure/anti-closure
     and substitution stability (`Remark 2.7`).
   - Self-contained strong normalization of `SigmaStep` via the pure-`Nat` potential
     `phiSigma t = lamCount t * appCount t - appDepthSum 0 t` (`sigma_noetherian`), local
     confluence (`sigma_wcr`), `sigma_confluent` via Newman's Lemma, and **Proposition 2.8**
     (`vStep_confluent`, `vStep_churchRosser`, `vStep_unique_nf`) via `parBetaV_sigma_commute` and
     Hindley-Rosen.
   - `Example 2.9` (`ex29_witness`), refutation of Huet's asymmetric strong confluence for
     `SigmaStep` (`not_strongConf_sigmaStep`), and unrestricted `sigma_3` non-local-confluence
     (`unrestricted_sigma3_not_wcr`).
2. **Module 2 (`PNP.GuerrieriPR17ParallelSequentializationCore`):**
   - Spine decomposition `decomposeSpine` (`Remark 2.2`), head `beta_v`-reduction (`Def 3.1`,
     `headBetaVStep_iff_evalVStep`), head `sigma`-reduction (`Def 3.2`, `headSigmaStep_noetherian`),
     and inductive non-head `v`-reduction `IntVStep` (`Def 3.3`, repairing the set-difference defect
     where `VStep \ HeadVStep` fails `Lem 3.9(5)` on `(lam x. (lam y. y) x) z`).
   - Parallel reductions `ParV`, `IntParV`, and `StrongParV` (`Defs 3.5-3.6`), auxiliary lemmas
     (`Lems 3.7-3.17`, `Cor 3.18`), **Theorem 3.4 Sequentialization** (`thm34_sequentialization`,
     `thm34_sequentialization_evalV`), and counterexamples (`def33_setdiff_breaks_lem39_5`,
     `fig1_head_sigma_non_confluent`, `headSigma1_headSigma3_incomparable`,
     `lem39_3_val_guard_essential`, `parV_not_diamond`).
3. **Module 3 (`PNP.GuerrieriPR17StandardizationConservativityTheorem`):**
   - Standard head, standard, and standard inner sequences (`Defs 4.1-4.2`), step-chain extraction
     (`Rem 4.3`), and inclusions (`Lem 4.5`).
   - **Theorem 4.6(1)-(3) Weak Standardization** (`thm46_weak_standardization`) and sharpness
     witnesses (`ex44_witness`, `p20_plotkin_vs_gpr17_witness`, `ex47_nonunique_std`,
     `ex48_nonunique_head_std`).
   - **Conservativity over Plotkin's `lambda_v`:** **Corollary 5.1**, **Remark 5.2**,
     **Theorem 5.4 Adequacy** (`thm54_adequacy`), **Corollary 5.5 Soundness** (`cor55_soundness`)
     with strictness and non-completeness witness (`cor55_strict_and_incomplete_witness`),
     **Theorem 5.8 Potential Valuability and Solvability Conservativity** (`thm58_conservativity`),
     and **Definition 5.10 / p. 24** strict-standardization refutation (`strictStandard_fails_thm46`).
4. **Module 4 (`PNP.CBVShufflingStandardizationGuerrieriPR17Atlas`):**
   - Bundled section certificates, computable and constructive paper sanity checks (`p20L` halting
     and strict standard reduction, `omegaApp` divergence and unsolvability, open-term
     potential valuability and solvability), and the unified `GuerrieriPR17Atlas` /
     `guerrieriPR17_master_atlas` theorem.

## Scope Note

This formalization covers all original definitions, theorems, corollaries, examples, and
counterexamples of Guerrieri, Paolini, and Ronchi Della Rocca (*LMCS* 13(4:29), 2017) in pure
Core Lean 4 over `PNP.Plotkin75CBVLambdaCore` and `PNP.Huet80AbstractRewritingCore`. External
survey propositions cited from prior literature (`Props 5.7, 5.9, 5.11`) are outside scope and not
assumed in any proof.
-/

set_option autoImplicit false

namespace PNP.GuerrieriPR17

open PNP.Plotkin75CBVLambdaCore
open PNP.GuerrieriPR17ShufflingConfluenceCore
open PNP.GuerrieriPR17ParallelSequentializationCore
open PNP.GuerrieriPR17StandardizationConservativityTheorem

/-! ## Section 1: Shuffling Calculus Confluence and Stability (`M1`) -/

/-- Bundles the shuffling calculus foundations (`Defs 2.4-2.6`, `Rem 2.5`, `Rem 2.7`),
strong normalization and confluence of `SigmaStep`, **Proposition 2.8** (`vStep_confluent`,
`vStep_churchRosser`, `vStep_unique_nf`), and embedding of Plotkin's `beta_v`-reduction. -/
theorem shuffling_confluence_and_stability :
    (forall A B : Term, SigmaRoot A B <->
      exists (E : EvalFrame) (M N : Term),
        A = E.plug (.app (.lam M) N) /\ B = .app (.lam (E.shift.plug M)) N) /\
    (forall M N : Term, SigmaStep M N <-> Sigma1Step M N \/ Sigma3Step M N) /\
    (forall M N : Term, VStep M N <-> BetaVStep M N \/ SigmaStep M N) /\
    (forall {M N : Term}, VStep M N -> IsVal M -> IsVal N) /\
    (forall {M V : Term}, SigmaStep M V -> IsVal V -> IsVal M) /\
    (forall {M N : Term} {sig : Nat -> Term}, IsValSubst sig -> VStep M N ->
      VStep (subst sig M) (subst sig N)) /\
    Huet80AbstractRewritingCore.Noetherian SigmaStep /\
    Huet80AbstractRewritingCore.WCR SigmaStep /\
    Huet80AbstractRewritingCore.Confluent SigmaStep /\
    (forall {M N1 N2 : Term}, ParBetaV M N1 -> SigmaStep M N2 ->
      exists P, SigmaStar N1 P /\ ParBetaV N2 P) /\
    Huet80AbstractRewritingCore.Confluent VStep /\
    Huet80AbstractRewritingCore.CR VStep /\
    Confluent VStep /\
    (forall {M N : Term}, VConv M N ->
      Huet80AbstractRewritingCore.IsNormalForm VStep M ->
      Huet80AbstractRewritingCore.IsNormalForm VStep N -> M = N) /\
    (forall {M N : Term}, BetaVConv M N -> VConv M N) :=
  And.intro sigmaRoot_iff_evalFrame
    (And.intro (fun _ _ => sigmaStep_iff_union)
      (And.intro (fun _ _ => vStep_iff_union)
        (And.intro (fun h hM => h.preserves_isVal hM)
          (And.intro (fun h hV => sigmaStep_anti_isVal h hV)
            (And.intro (fun hsig h => h.subst hsig)
              (And.intro sigma_noetherian
                (And.intro sigma_wcr
                  (And.intro sigma_confluent
                    (And.intro (fun hb hs => parBetaV_sigma_commute hb hs)
                      (And.intro vStep_confluent
                        (And.intro vStep_churchRosser
                          (And.intro vStep_confluent_plotkin
                            (And.intro (fun hc hm hn => vStep_unique_nf hc hm hn)
                              (fun h => BetaVConv.toVConv h))))))))))))))

/-! ## Section 2: Head/Internal Splitting, Parallel Reduction, and Sequentialization (`M2`) -/

/-- Bundles spine decomposition (`Rem 2.2`), head/internal reduction characterizations
(`Defs 3.1-3.3`, `headBetaVStep_iff_evalVStep`, `headSigmaStep_noetherian`,
`vStep_eq_head_or_int`), parallel and strong parallel equivalences (`Defs 3.5-3.6`, `ParV`,
`IntParV`, `StrongParV`, `Cor 3.18`), and **Theorem 3.4 Sequentialization** in both
`HeadBetaVStar` and `EvalVStar` forms. -/
theorem head_internal_and_parallel_sequentialization :
    (forall t : Term, apps (decomposeSpine t).1 (decomposeSpine t).2 = t /\
      IsVal (decomposeSpine t).1) /\
    (forall M N : Term, HeadBetaVStep M N <-> EvalVStep M N) /\
    (forall M N : Term, HeadSigmaStep M N <-> HeadSigmaEval M N) /\
    Huet80AbstractRewritingCore.Noetherian HeadSigmaStep /\
    (forall {V N : Term}, IsVal V -> HeadVStep V N -> False) /\
    (forall {M N : Term}, IntVStep M N -> (IsVal M <-> IsVal N)) /\
    (forall {M N : Term}, VStep M N -> HeadVStep M N \/ IntVStep M N) /\
    (forall M N : Term, ParV M N <-> ParVSpine M N) /\
    (forall M N : Term, IntParV M N <-> IntParVSpine M N) /\
    (forall M N : Term, VStar M N <-> ParVStar M N) /\
    (forall M N : Term, IntVStar M N <-> IntParVStar M N) /\
    Huet80AbstractRewritingCore.Confluent ParV /\
    (forall {M M' : Term}, ParV M M' -> StrongParV M M') /\
    (forall {M L N : Term}, IntParV M L -> HeadBetaVStep L N ->
      exists L' L'', HeadBetaVPlus M L' /\ HeadSigmaStar L' L'' /\ IntParV L'' N) /\
    (forall {M L N : Term}, IntParV M L -> HeadSigmaStep L N ->
      exists L' L'', HeadBetaVStar M L' /\ HeadSigmaStar L' L'' /\ IntParV L'' N) /\
    (forall {M M' : Term}, VStar M M' ->
      exists L N, HeadBetaVStar M L /\ HeadSigmaStar L N /\ IntVStar N M') /\
    (forall {M M' : Term}, VStar M M' ->
      exists L N, EvalVStar M L /\ HeadSigmaStar L N /\ IntVStar N M') :=
  And.intro (fun t => And.intro (apps_decomposeSpine t) (decomposeSpine_isVal t))
    (And.intro headBetaVStep_iff_evalVStep
      (And.intro headSigmaStep_iff_headSigmaEval
        (And.intro headSigmaStep_noetherian
          (And.intro (fun hV h => h.not_of_isVal hV)
            (And.intro (fun h => h.isVal_iff)
              (And.intro (fun h => vStep_eq_head_or_int h)
                (And.intro parV_iff_parVSpine
                  (And.intro intParV_iff_intParVSpine
                    (And.intro vStar_iff_parVStar
                      (And.intro intVStar_iff_intParVStar
                        (And.intro parV_confluent
                          (And.intro (fun h => parV_to_strongParV h)
                            (And.intro (fun hi hb => cor318_postpone_betaV hi hb)
                              (And.intro (fun hi hs => cor318_postpone_sigma hi hs)
                                (And.intro (fun h => thm34_sequentialization h)
                                  (fun h => thm34_sequentialization_evalV h))))))))))))))))

/-! ## Section 3: Weak Standardization and Conservativity (`M3`) -/

/-- Bundles standard sequence inclusions (`Rem 4.3`, `Lem 4.5`), **Theorem 4.6(1)-(3) Weak
Standardization** (`thm46_weak_standardization`), **Corollary 5.1**, **Remark 5.2**,
**Theorem 5.4 Adequacy**, **Corollary 5.5 Soundness**, and **Theorem 5.8 Potential Valuability
and Solvability Conservativity**. -/
theorem standardization_and_conservativity :
    ((forall s, StandardSeq s -> StepChain VStep s) /\
      (forall s, StandardInnerSeq s -> StepChain IntVStep s)) /\
    (forall {s : List Term}, StandardInnerSeq s -> StandardSeq s) /\
    (forall {s : List Term}, StandardHeadSeq s -> StandardSeq s) /\
    (forall {s : List Term}, (forall v, List.Mem v s -> IsVal v) ->
      (StandardSeq s <-> StandardInnerSeq s)) /\
    (forall M M' : Term,
      (HeadVStar M M' -> StdHead M M') /\
      (IntVStar M M' -> StdInner M M') /\
      (VStar M M' -> StdSeq M M')) /\
    (forall {M V : Term}, VStar M V -> IsVal V ->
      exists V', IsVal V' /\ HeadBetaVStar M V' /\ IntVStar V' V) /\
    (forall {M V : Term}, VStar M V -> IsVal V ->
      exists V', EvalV M V' /\ IntVStar V' V) /\
    (forall {M V : Term}, IsVal V -> (HeadBetaVStar M V <-> HeadVStar M V)) /\
    (forall {M V N : Term}, HeadVStar M V -> IsVal V -> HeadVStar M N ->
      Huet80AbstractRewritingCore.IsNormalForm HeadVStep N ->
      N = V /\ IsVal N /\ HeadBetaVStar M N) /\
    (forall {M M' : Term}, VStar M M' -> (Halts M <-> Halts M')) /\
    (forall {M M' : Term}, VConv M M' -> (Halts M <-> Halts M')) /\
    (forall {M N : Term}, VConv M N -> ObsEquiv M N) /\
    (forall {M N : Term}, VConv M N -> ClosedObsEquiv M N) /\
    (forall k : Nat, forall M : Term,
      (PotentiallyValuableV k M <-> PotentiallyValuableBetaV k M) /\
      (SolvableV k M <-> SolvableBetaV k M)) :=
  And.intro standardSeq_and_inner_to_stepChain
    (And.intro (fun h => lem45_inner_to_std h)
      (And.intro (fun h => lem45_head_to_std h)
        (And.intro (fun hv => lem45_std_iff_inner_of_vals hv)
          (And.intro thm46_weak_standardization
            (And.intro (fun h hV => cor51_val_of_vStar h hV)
              (And.intro (fun h hV => cor51_evalV_of_vStar h hV)
                (And.intro (fun hV => cor51_headBetaVStar_iff_headVStar_of_isVal hV)
                  (And.intro (fun h1 hV h2 hnf => rem52_unique_head_nf_of_isVal h1 hV h2 hnf)
                    (And.intro (fun h => thm54_adequacy h)
                      (And.intro (fun h => thm54_adequacy_vConv h)
                        (And.intro (fun h => cor55_soundness h)
                          (And.intro (fun h => cor55_soundness_closed h)
                            thm58_conservativity))))))))))))

/-! ## Section 4: Concrete Paper Examples and Counterexamples (`M1..M3`) -/

/-- Bundles all 14 concrete paper witnesses, sharpness examples, and published-proof
counterexamples across Sections 2-5:
1. `Example 2.9` (`ex29_witness`: premature `beta_v`-normal forms)
2. `Prop 2.8` strong-confluence refutation (`not_strongConf_sigmaStep`)
3. Unrestricted `sigma_3` non-local-confluence (`unrestricted_sigma3_not_wcr`)
4. `Def 3.3` set-difference defect vs. inductive `IntVStep` (`def33_setdiff_breaks_lem39_5`)
5. `Figure 1` head `sigma`/`v` non-confluence (`fig1_head_sigma_non_confluent`)
6. `Section 3` incomparability of head `sigma_1` and `sigma_3` (`headSigma1_headSigma3_incomparable`)
7. `Lemma 3.9(3)` value-guard necessity (`lem39_3_val_guard_essential`)
8. `Section 6` failure of the diamond property for `ParV` (`parV_not_diamond`)
9. `Example 4.4` non-standard vs. standard sequences (`ex44_witness`)
10. `p. 20` Plotkin/Crary vs. Guerrieri-Paolini-Ronchi standardization (`p20_plotkin_vs_gpr17_witness`)
11. `Example 4.7` non-unique standard sequences via overlapping `sigma` (`ex47_nonunique_std`)
12. `Example 4.8` non-unique standard head sequences (`ex48_nonunique_head_std`)
13. `Corollary 5.5` strictness over `lambda_v` and non-completeness (`cor55_strict_and_incomplete_witness`)
14. `Definition 5.10 / p. 24` strict-standardization failure (`strictStandard_fails_thm46`) -/
theorem paper_examples_and_counterexamples :
    (Not (ex29M = ex29N) /\ Not (BetaVConv ex29M ex29N) /\ VConv ex29M ex29N /\
      Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29M nf) /\
      Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29N nf)) /\
    Not (Huet80AbstractRewritingCore.StrongConf SigmaStep) /\
    (Not (Huet80AbstractRewritingCore.WCR UnrestrictedSigmaStep) /\
      Not (Huet80AbstractRewritingCore.Confluent UnrestrictedSigmaStep)) /\
    (IntParV def33CeM def33CeIz /\ IntVStep def33CeM def33CeIz /\
      Not (Huet80AbstractRewritingCore.RedStar IntVStepDef33 def33CeM def33CeIz)) /\
    (HeadSigmaStar fig1N fig1N0' /\ HeadSigmaStar fig1N fig1N1' /\ Not (fig1N0' = fig1N1') /\
      Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N0' /\
      Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N1' /\
      IntVStep fig1N1' fig1N0') /\
    ((HeadSigma3Step sec3M1 sec3Mid1 /\ HeadSigma1Step sec3Mid1 sec3N1 /\
        Not (exists L, HeadSigma1Star sec3M1 L /\ HeadSigma3Star L sec3N1)) /\
      (HeadSigma1Step sec3M2 sec3Mid2 /\ HeadSigma3Step sec3Mid2 sec3N2 /\
        Not (exists L, HeadSigma3Star sec3M2 L /\ HeadSigma1Star L sec3N2))) /\
    (IntParV (.var 0) (.var 0) /\ ParV (.app idTerm omegaTerm) omegaTerm /\
      Not (IntParV (.app (.var 0) (.app idTerm omegaTerm)) (.app (.var 0) omegaTerm))) /\
    Not (Huet80AbstractRewritingCore.Diamond ParV) /\
    ((StepChain VStep [ex44L, ex44Bad1Mid, ex44Bad1End] /\
        Not (StandardSeq [ex44L, ex44Bad1Mid, ex44Bad1End])) /\
      (StepChain VStep [ex44L, ex44Bad2Mid, ex44Bad2End] /\
        Not (StandardSeq [ex44L, ex44Bad2Mid, ex44Bad2End])) /\
      StandardSeq [ex44L, ex44Bad1Mid] /\
      StandardSeq [ex44L, ex44Good1, ex44Good2, ex44Good3, ex44Good4, ex44Good5]) /\
    (StepChain VStep [p20L, p20PlotkinMid, p20Target] /\
      Not (StandardSeq [p20L, p20PlotkinMid, p20Target]) /\
      StandardSeq [p20L, p20StdMid, p20Target]) /\
    (StandardSeq [ex47Start, ex47A1, ex47End] /\
      StandardSeq [ex47Start, ex47B1, ex47B2, ex47End] /\
      Not ([ex47Start, ex47A1, ex47End] = [ex47Start, ex47B1, ex47B2, ex47End])) /\
    (StandardHeadSeq [ex48Start, ex48Start, ex48End] /\ StandardHeadSeq [ex48Start, ex48End] /\
      StandardSeq [ex48Start, ex48Start, ex48End] /\ StandardSeq [ex48Start, ex48End] /\
      Not ([ex48Start, ex48Start, ex48End] = [ex48Start, ex48End])) /\
    ((ObsEquiv ex29M ex29N /\ Not (BetaVConv ex29M ex29N)) /\
      (ObsEquiv omegaApp (omega3Chain 0) /\ Not (VConv omegaApp (omega3Chain 0)))) /\
    ((VStar strictCe1Start strictCe1End /\ StdSeq strictCe1Start strictCe1End /\
        Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe1Start strictCe1End)) /\
      (VStar strictCe2Start strictCe2End /\ StdSeq strictCe2Start strictCe2End /\
        Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe2Start strictCe2End))) :=
  And.intro ex29_witness
    (And.intro not_strongConf_sigmaStep
      (And.intro unrestricted_sigma3_not_wcr
        (And.intro def33_setdiff_breaks_lem39_5
          (And.intro fig1_head_sigma_non_confluent
            (And.intro headSigma1_headSigma3_incomparable
              (And.intro lem39_3_val_guard_essential
                (And.intro parV_not_diamond
                  (And.intro ex44_witness
                    (And.intro p20_plotkin_vs_gpr17_witness
                      (And.intro ex47_nonunique_std
                        (And.intro ex48_nonunique_head_std
                          (And.intro cor55_strict_and_incomplete_witness
                            strictStandard_fails_thm46))))))))))))

/-! ## Section 5: Concrete Paper Sanity Checks -/

private theorem evalVStep_apps_omegaApp (args : List Term) :
    EvalVStep (apps omegaApp args) (apps omegaApp args) := by
  have helper : forall A B xs, EvalVStep A B -> EvalVStep (apps A xs) (apps B xs) := by
    intro A B xs hAB
    induction xs generalizing A B with
    | nil => exact hAB
    | cons x rest ih => exact ih (.app A x) (.app B x) (.appL hAB)
  exact helper omegaApp omegaApp args evalVStep_omegaApp

private theorem evalVStar_apps_omegaApp_eq {args : List Term} {V : Term}
    (h : EvalVStar (apps omegaApp args) V) : V = apps omegaApp args := by
  have hAux : forall X Y, EvalVStar X Y -> X = apps omegaApp args -> Y = apps omegaApp args := by
    intro X Y hxy
    induction hxy with
    | refl _ => exact fun hEq => hEq
    | head hstep _ ih =>
      intro hEq
      subst hEq
      exact ih (hstep.det (evalVStep_apps_omegaApp args))
  exact hAux (apps omegaApp args) V h rfl

/-- Computable spine decomposition, `phiSigma` strict decrease, and weak CBV evaluation sanity
checks on concrete terms from the paper (`ex29M`, `ex29P`, `p20L`, `omegaApp`), together with
positive `Halts` and `StrictStandardSeq` certification for `p20L ->_v* idTerm`. -/
theorem sanity_concrete_eval_and_strict_std :
    decomposeSpine ex29M = (.lam omegaTerm, [.app (.var 0) idTerm, omegaTerm]) /\
    phiSigma ex29P < phiSigma ex29M /\
    evalVFuel 4 p20L = idTerm /\
    evalVFuel 4 omegaApp = omegaApp /\
    EvalV p20L idTerm /\
    Halts p20L /\
    StrictStandardHeadSeq [p20L, p20StdMid, .app idTerm idTerm, idTerm] /\
    StrictStandardSeq [p20L, p20StdMid, .app idTerm idTerm, idTerm] := by
  have hs1 : EvalVStep p20L p20StdMid :=
    .appR (isVal_lam _) (.betaV (.var 0) idTerm (isVal_lam _))
  have hSub : subst0 idTerm (.app idTerm idTerm) = .app idTerm idTerm := by decide
  have hs2 : EvalVStep p20StdMid (.app idTerm idTerm) := by
    change EvalVStep (.app (.lam (.app idTerm idTerm)) idTerm) (.app idTerm idTerm)
    rw [<- hSub]
    exact .betaV (.app idTerm idTerm) idTerm (isVal_lam _)
  have hs3 : EvalVStep (.app idTerm idTerm) idTerm :=
    .betaV (.var 0) idTerm (isVal_lam _)
  have hEval : EvalV p20L idTerm :=
    And.intro (.head hs1 (.head hs2 (.single hs3))) (isVal_lam _)
  have hIdNf : Huet80AbstractRewritingCore.IsNormalForm HeadVStep idTerm := fun _ h =>
    Or.elim h (fun hb => hb.not_of_isVal (isVal_lam _)) (fun hs => hs.not_of_isVal (isVal_lam _))
  have hIdBnf : Huet80AbstractRewritingCore.IsNormalForm HeadBetaVStep idTerm := fun _ hb =>
    hb.not_of_isVal (isVal_lam _)
  have hStrict0 : StrictStandardHeadSeq [idTerm] :=
    .sigma rfl hIdBnf (fun L hL => by
      injection hL with hEq
      subst hEq
      exact hIdNf) (.single idTerm)
  have hStrict : StrictStandardHeadSeq [p20L, p20StdMid, .app idTerm idTerm, idTerm] :=
    .consBeta (EvalVStep.toHeadBetaVStep hs1)
      (.consBeta (EvalVStep.toHeadBetaVStep hs2)
        (.consBeta (EvalVStep.toHeadBetaVStep hs3) hStrict0))
  have hStrictSeq : StrictStandardSeq [p20L, p20StdMid, .app idTerm idTerm, idTerm] :=
    .headInner [p20L, p20StdMid, .app idTerm idTerm] idTerm [] hStrict (.single idTerm)
  exact And.intro rfl (And.intro (by decide) (And.intro rfl (And.intro rfl
    (And.intro hEval (And.intro (Exists.intro idTerm hEval)
      (And.intro hStrict hStrictSeq))))))

/-- Negative sanity check on `omegaApp`: `omegaApp` does not halt, is neither `v`- nor
`beta_v`-potentially valuable at scope `0`, and is neither `v`- nor `beta_v`-solvable at `0`. -/
theorem sanity_omega_non_halting_and_unsolvable :
    Not (Halts omegaApp) /\
    Not (PotentiallyValuableV 0 omegaApp) /\
    Not (PotentiallyValuableBetaV 0 omegaApp) /\
    Not (SolvableV 0 omegaApp) /\
    Not (SolvableBetaV 0 omegaApp) := by
  have hNotHalt : Not (Halts omegaApp) := by
    intro h
    cases h with
    | intro V hV =>
      have hEq := omegaApp_vStar_eq (BetaVStar.toVStar hV.1.toBetaVStar)
      have hVal := hV.2
      rw [hEq] at hVal
      exact hVal
  have hNotPotV : Not (PotentiallyValuableV 0 omegaApp) := by
    intro h
    cases h with
    | intro _ hex =>
      cases hex with
      | intro sig hsig =>
        cases hsig.2 with
        | intro V hV =>
          rw [subst_of_closed closed_omegaApp sig] at hV
          have hEq := omegaApp_vStar_eq hV.2
          have hVal := hV.1
          rw [hEq] at hVal
          exact hVal
  have hNotPotB : Not (PotentiallyValuableBetaV 0 omegaApp) := fun hb =>
    hNotPotV ((thm58_potVal_conservativity 0 omegaApp).mpr hb)
  have hNotSolvV : Not (SolvableV 0 omegaApp) := by
    intro h
    cases h with
    | intro _ hex =>
      cases hex with
      | intro args hstar =>
        cases cor51_val_of_vStar hstar (isVal_lam _) with
        | intro V' hV' =>
          have heval : EvalVStar (apps omegaApp args) V' :=
            (headBetaVStar_iff_evalVStar (apps omegaApp args) V').mp hV'.2.1
          have hEq := evalVStar_apps_omegaApp_eq heval
          have hVal := hV'.1
          rw [hEq] at hVal
          exact apps_not_isVal_of_not_isVal (not_isVal_app omegaTerm omegaTerm) args hVal
  have hNotSolvB : Not (SolvableBetaV 0 omegaApp) := fun hb =>
    hNotSolvV ((thm58_solvability_conservativity 0 omegaApp).mpr hb)
  exact And.intro hNotHalt
    (And.intro hNotPotV (And.intro hNotPotB (And.intro hNotSolvV hNotSolvB)))

/-- Positive open-term sanity check (`Def 5.6`, `Thm 5.8`): the open term `(.var 0) idTerm`
(`ClosedAt 1`) is both `v`- and `beta_v`-potentially valuable and solvable. -/
theorem sanity_open_term_potVal_and_solvable :
    ClosedAt 1 (.app (.var 0) idTerm) /\
    PotentiallyValuableBetaV 1 (.app (.var 0) idTerm) /\
    PotentiallyValuableV 1 (.app (.var 0) idTerm) /\
    SolvableBetaV 1 (.app (.var 0) idTerm) /\
    SolvableV 1 (.app (.var 0) idTerm) := by
  have hc : ClosedAt 1 (.app (.var 0) idTerm) :=
    And.intro (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1)
  have hPotB : PotentiallyValuableBetaV 1 (.app (.var 0) idTerm) := by
    refine And.intro hc (Exists.intro (fun _ => idTerm)
      (And.intro (fun _ _ => isVal_lam _) (Exists.intro idTerm (And.intro (isVal_lam _) ?_))))
    exact .single (.betaV (.var 0) idTerm (isVal_lam _))
  have hPotV : PotentiallyValuableV 1 (.app (.var 0) idTerm) :=
    (thm58_potVal_conservativity 1 (.app (.var 0) idTerm)).mpr hPotB
  have hSolvB : SolvableBetaV 1 (.app (.var 0) idTerm) := by
    refine And.intro hc (Exists.intro [idTerm] ?_)
    have h1 : BetaVStep (.app (.lam (.app (.var 0) idTerm)) idTerm) (.app idTerm idTerm) :=
      .betaV (.app (.var 0) idTerm) idTerm (isVal_lam _)
    have h2 : BetaVStep (.app idTerm idTerm) idTerm :=
      .betaV (.var 0) idTerm (isVal_lam _)
    exact .head h1 (.single h2)
  have hSolvV : SolvableV 1 (.app (.var 0) idTerm) :=
    (thm58_solvability_conservativity 1 (.app (.var 0) idTerm)).mpr hSolvB
  exact And.intro hc (And.intro hPotB (And.intro hPotV (And.intro hSolvB hSolvV)))

/-! ## Section 6: Master Atlas Record and Top-Level Certificate -/

/-- Master certification record unifying the complete formalization of Guerrieri, Paolini, and
Ronchi Della Rocca (*LMCS* 13(4:29), 2017):
- Shuffling calculus strong normalization and confluence (`Prop 2.8`) (`M1`)
- Head/internal splitting, parallel reduction, and sequentialization (`Thm 3.4`, `Cor 3.18`) (`M2`)
- Weak standardization (`Thm 4.6(1)-(3)`) and standard-sequence lemmas (`Rem 4.3`, `Lem 4.5`) (`M3`)
- Conservativity over Plotkin's `lambda_v` (`Cor 5.1`, `Rem 5.2`, `Thm 5.4`, `Cor 5.5`,
  `Thm 5.8`) (`M3`)
- All 14 paper examples, sharpness witnesses, and counterexamples (`M1..M3`)
- Concrete computable and constructive paper sanity checks (`M4`) -/
structure GuerrieriPR17Atlas : Prop where
  -- Confluence and Church-Rosser of `VStep` (`Prop 2.8`), `SigmaStep` SN and confluence,
  -- evaluation-frame characterization (`Rem 2.5`), and Plotkin `beta_v` embedding.
  confluence_and_stability :
    (forall A B : Term, SigmaRoot A B <->
      exists (E : EvalFrame) (M N : Term),
        A = E.plug (.app (.lam M) N) /\ B = .app (.lam (E.shift.plug M)) N) /\
    Huet80AbstractRewritingCore.Noetherian SigmaStep /\
    Huet80AbstractRewritingCore.Confluent SigmaStep /\
    Huet80AbstractRewritingCore.Confluent VStep /\
    Huet80AbstractRewritingCore.CR VStep /\
    (forall {M N : Term}, BetaVConv M N -> VConv M N)
  -- Head/internal splitting, parallel reduction equivalences, postponement (`Cor 3.18`),
  -- and Sequentialization Theorem (`Thm 3.4`) in `HeadBetaVStar` and `EvalVStar` forms.
  parallel_and_sequentialization :
    (forall M N : Term, HeadBetaVStep M N <-> EvalVStep M N) /\
    Huet80AbstractRewritingCore.Noetherian HeadSigmaStep /\
    (forall {M N : Term}, VStep M N -> HeadVStep M N \/ IntVStep M N) /\
    (forall M N : Term, VStar M N <-> ParVStar M N) /\
    (forall M N : Term, IntVStar M N <-> IntParVStar M N) /\
    Huet80AbstractRewritingCore.Confluent ParV /\
    (forall {M M' : Term}, VStar M M' ->
      exists L N, HeadBetaVStar M L /\ HeadSigmaStar L N /\ IntVStar N M') /\
    (forall {M M' : Term}, VStar M M' ->
      exists L N, EvalVStar M L /\ HeadSigmaStar L N /\ IntVStar N M')
  -- Standard sequence inclusions (`Rem 4.3`, `Lem 4.5`) and Weak Standardization (`Thm 4.6`).
  weak_standardization :
    ((forall s, StandardSeq s -> StepChain VStep s) /\
      (forall s, StandardInnerSeq s -> StepChain IntVStep s)) /\
    (forall {s : List Term}, StandardInnerSeq s -> StandardSeq s) /\
    (forall {s : List Term}, StandardHeadSeq s -> StandardSeq s) /\
    (forall M M' : Term,
      (HeadVStar M M' -> StdHead M M') /\
      (IntVStar M M' -> StdInner M M') /\
      (VStar M M' -> StdSeq M M'))
  -- Operational conservativity over Plotkin's `lambda_v` (`Cor 5.1`, `Rem 5.2`, `Thm 5.4`,
  -- `Cor 5.5`, `Thm 5.8`).
  conservativity_and_adequacy :
    (forall {M V : Term}, VStar M V -> IsVal V ->
      exists V', EvalV M V' /\ IntVStar V' V) /\
    (forall {M V : Term}, IsVal V -> (HeadBetaVStar M V <-> HeadVStar M V)) /\
    (forall {M V N : Term}, HeadVStar M V -> IsVal V -> HeadVStar M N ->
      Huet80AbstractRewritingCore.IsNormalForm HeadVStep N ->
      N = V /\ IsVal N /\ HeadBetaVStar M N) /\
    (forall {M M' : Term}, VConv M M' -> (Halts M <-> Halts M')) /\
    (forall {M N : Term}, VConv M N -> ObsEquiv M N) /\
    (forall k : Nat, forall M : Term,
      (PotentiallyValuableV k M <-> PotentiallyValuableBetaV k M) /\
      (SolvableV k M <-> SolvableBetaV k M))
  -- All 14 certified paper witnesses and counterexamples (`Ex 2.9`, `Prop 2.8` strong-confluence
  -- refutation, unrestricted `sigma_3`, `Def 3.3` set-diff defect, `Fig 1`, `Sec 3`,
  -- `Lem 3.9(3)`, `ParV` non-diamond, `Ex 4.4`, `p. 20`, `Ex 4.7`, `Ex 4.8`, `Cor 5.5`
  -- strictness/incompleteness, and `Def 5.10` / `p. 24` strict-standardization failure).
  examples_and_counterexamples :
    (Not (ex29M = ex29N) /\ Not (BetaVConv ex29M ex29N) /\ VConv ex29M ex29N /\
      Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29M nf) /\
      Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29N nf)) /\
    Not (Huet80AbstractRewritingCore.StrongConf SigmaStep) /\
    (Not (Huet80AbstractRewritingCore.WCR UnrestrictedSigmaStep) /\
      Not (Huet80AbstractRewritingCore.Confluent UnrestrictedSigmaStep)) /\
    (IntParV def33CeM def33CeIz /\ IntVStep def33CeM def33CeIz /\
      Not (Huet80AbstractRewritingCore.RedStar IntVStepDef33 def33CeM def33CeIz)) /\
    (HeadSigmaStar fig1N fig1N0' /\ HeadSigmaStar fig1N fig1N1' /\ Not (fig1N0' = fig1N1') /\
      Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N0' /\
      Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N1' /\
      IntVStep fig1N1' fig1N0') /\
    ((HeadSigma3Step sec3M1 sec3Mid1 /\ HeadSigma1Step sec3Mid1 sec3N1 /\
        Not (exists L, HeadSigma1Star sec3M1 L /\ HeadSigma3Star L sec3N1)) /\
      (HeadSigma1Step sec3M2 sec3Mid2 /\ HeadSigma3Step sec3Mid2 sec3N2 /\
        Not (exists L, HeadSigma3Star sec3M2 L /\ HeadSigma1Star L sec3N2))) /\
    (IntParV (.var 0) (.var 0) /\ ParV (.app idTerm omegaTerm) omegaTerm /\
      Not (IntParV (.app (.var 0) (.app idTerm omegaTerm)) (.app (.var 0) omegaTerm))) /\
    Not (Huet80AbstractRewritingCore.Diamond ParV) /\
    ((StepChain VStep [ex44L, ex44Bad1Mid, ex44Bad1End] /\
        Not (StandardSeq [ex44L, ex44Bad1Mid, ex44Bad1End])) /\
      (StepChain VStep [ex44L, ex44Bad2Mid, ex44Bad2End] /\
        Not (StandardSeq [ex44L, ex44Bad2Mid, ex44Bad2End])) /\
      StandardSeq [ex44L, ex44Bad1Mid] /\
      StandardSeq [ex44L, ex44Good1, ex44Good2, ex44Good3, ex44Good4, ex44Good5]) /\
    (StepChain VStep [p20L, p20PlotkinMid, p20Target] /\
      Not (StandardSeq [p20L, p20PlotkinMid, p20Target]) /\
      StandardSeq [p20L, p20StdMid, p20Target]) /\
    (StandardSeq [ex47Start, ex47A1, ex47End] /\
      StandardSeq [ex47Start, ex47B1, ex47B2, ex47End] /\
      Not ([ex47Start, ex47A1, ex47End] = [ex47Start, ex47B1, ex47B2, ex47End])) /\
    (StandardHeadSeq [ex48Start, ex48Start, ex48End] /\ StandardHeadSeq [ex48Start, ex48End] /\
      StandardSeq [ex48Start, ex48Start, ex48End] /\ StandardSeq [ex48Start, ex48End] /\
      Not ([ex48Start, ex48Start, ex48End] = [ex48Start, ex48End])) /\
    ((ObsEquiv ex29M ex29N /\ Not (BetaVConv ex29M ex29N)) /\
      (ObsEquiv omegaApp (omega3Chain 0) /\ Not (VConv omegaApp (omega3Chain 0)))) /\
    ((VStar strictCe1Start strictCe1End /\ StdSeq strictCe1Start strictCe1End /\
        Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe1Start strictCe1End)) /\
      (VStar strictCe2Start strictCe2End /\ StdSeq strictCe2Start strictCe2End /\
        Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe2Start strictCe2End)))
  -- Concrete computable and constructive paper sanity checks on `ex29M`, `p20L`, `omegaApp`, and
  -- open term `(.var 0) idTerm`.
  concrete_sanity_checks :
    (decomposeSpine ex29M = (.lam omegaTerm, [.app (.var 0) idTerm, omegaTerm]) /\
      phiSigma ex29P < phiSigma ex29M /\
      evalVFuel 4 p20L = idTerm /\
      evalVFuel 4 omegaApp = omegaApp /\
      EvalV p20L idTerm /\
      Halts p20L /\
      StrictStandardHeadSeq [p20L, p20StdMid, .app idTerm idTerm, idTerm] /\
      StrictStandardSeq [p20L, p20StdMid, .app idTerm idTerm, idTerm]) /\
    (Not (Halts omegaApp) /\ Not (PotentiallyValuableV 0 omegaApp) /\
      Not (PotentiallyValuableBetaV 0 omegaApp) /\
      Not (SolvableV 0 omegaApp) /\ Not (SolvableBetaV 0 omegaApp)) /\
    (ClosedAt 1 (.app (.var 0) idTerm) /\
      PotentiallyValuableBetaV 1 (.app (.var 0) idTerm) /\
      PotentiallyValuableV 1 (.app (.var 0) idTerm) /\
      SolvableBetaV 1 (.app (.var 0) idTerm) /\
      SolvableV 1 (.app (.var 0) idTerm))

/-- **Master Atlas Certificate (`guerrieriPR17_master_atlas`):** certifies all four modules of
Guerrieri, Paolini, and Ronchi Della Rocca (*LMCS* 13(4:29), 2017): shuffling confluence
(`Prop 2.8`), parallel sequentialization (`Thm 3.4`), weak standardization (`Thm 4.6`),
operational adequacy, soundness, potential valuability, and solvability conservativity over
Plotkin's `lambda_v` (`Cor 5.1`, `Rem 5.2`, `Thm 5.4`, `Cor 5.5`, `Thm 5.8`), all 14 paper
witnesses and counterexamples, and concrete sanity checks. -/
theorem guerrieriPR17_master_atlas : GuerrieriPR17Atlas where
  confluence_and_stability :=
    let hc := shuffling_confluence_and_stability
    And.intro hc.1
      (And.intro hc.2.2.2.2.2.2.1
        (And.intro hc.2.2.2.2.2.2.2.2.1
          (And.intro hc.2.2.2.2.2.2.2.2.2.2.1
            (And.intro hc.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))
  parallel_and_sequentialization :=
    let hp := head_internal_and_parallel_sequentialization
    And.intro hp.2.1
      (And.intro hp.2.2.2.1
        (And.intro hp.2.2.2.2.2.2.1
          (And.intro hp.2.2.2.2.2.2.2.2.2.1
            (And.intro hp.2.2.2.2.2.2.2.2.2.2.1
              (And.intro hp.2.2.2.2.2.2.2.2.2.2.2.1
                (And.intro hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))))
  weak_standardization :=
    let hs := standardization_and_conservativity
    And.intro hs.1
      (And.intro hs.2.1
        (And.intro hs.2.2.1 hs.2.2.2.2.1))
  conservativity_and_adequacy :=
    let hs := standardization_and_conservativity
    And.intro hs.2.2.2.2.2.2.1
      (And.intro hs.2.2.2.2.2.2.2.1
        (And.intro hs.2.2.2.2.2.2.2.2.1
          (And.intro hs.2.2.2.2.2.2.2.2.2.2.1
            (And.intro hs.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2))))
  examples_and_counterexamples := paper_examples_and_counterexamples
  concrete_sanity_checks :=
    And.intro sanity_concrete_eval_and_strict_std
      (And.intro sanity_omega_non_halting_and_unsolvable
        sanity_open_term_potVal_and_solvable)

end PNP.GuerrieriPR17
