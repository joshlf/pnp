/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlerTubellaG17TameSplitCore

/-!
# Aler Tubella & Guglielmi (2018) -- Full `SAKS` Tame Cut Elimination (`Prop. 4.16` & `Ex. 4.17`)

This module completes non-atomic tame cut elimination (`Proposition 4.16`) and full tame `SAKS`
cut elimination including atomic cuts (`Example 4.17`, `[ATG17-E4]`) for:

  Andrea Aler Tubella & Alessio Guglielmi, *"Subatomic Proof Systems: Splittable Systems"*,
  *ACM Transactions on Computational Logic* 19(1):Article 5 (2018), `arXiv:1703.10258v2`,

directly over `PNP.AlerTubellaG17TameSplitCore` with zero external imports and zero
`Classical.choice`.

## Main Results

1. **Minimal Up-Rule & General Non-Atomic Tame Cut Elimination (`Prop. 4.16`):**
   - `plusUpCutAdmissibilityTameSeq` and `seqTame_plusUpCutAdmissibilityTameSeq` eliminate
     `up S.times S.plus` while preserving `SeqTame`.
   - `elimNonAtomCutsTameSeq` eliminates every non-atomic cut `up S.times beta` (`beta = S.plus`
     and `beta != S.plus`) while preserving `SeqTame`, accompanied by atomic-scope negative
     control `prop4_16_atomScope_nc`.
2. **`Example 4.17` Full Tame `SAKS` Cut Elimination Including Atomic Cuts (`[ATG17-E4]`):**
   - `saks_atomCut_tame_elim` eliminates atomic cuts `up .and (.atom a)` in `SAKS` by replacing
     non-equality joins on `1`-constant branches with equality-only derivations via
     `saksJoinTimesPlusEqT` and `saks_seqEq_of_constEval`.
   - `saks_elimAllCuts_tame` eliminates all cuts from any tame `cutSASystem SAKSConn.splittable`
     proof, witnessed by `ex4_17_saks_atomCut_tame_witness` and negative control
     `ex4_17_naive_joinTimesPlus_nontame_nc`.
-/

set_option autoImplicit false

namespace PNP.AlerTubellaG17

/-! ## Section 1: Minimal Up-Rule & Non-Atomic Tame Cut Elimination (`Prop. 4.16`) -/

private theorem seqTame_snoc_inv_ce {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {isInterp : SAForm U R -> Bool} {isAtom : R -> Bool}
    {A B C D : SAForm U R} {init : SeqDeriv sys zero A B} {ctx : SACtx U R}
    {r : SARule U R} {hr : sys.allows r = true} {hn : r.isPlusRule sys.plus zero = false}
    {hp : B = ctx.fill (r.prem sys.pol)} {hc : C = ctx.fill (r.concl sys.pol)}
    {heq : SAPlusDeriv sys.eqSpec sys.plus zero C D}
    (ht : SeqTame sys zero isInterp isAtom (.snoc init ctx r hr hn hp hc heq)) :
    SeqTame sys zero isInterp isAtom init /\ isInterp C = true /\ isInterp D = true /\
      (ctx.hasScopePred isAtom = true -> r.isEq = true) := by
  cases ht with
  | snoc hinit hC hD hscope => exact And.intro hinit (And.intro hC (And.intro hD hscope))

private theorem seqTame_base_cutToSASystem {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {Ps : PreservableSystem S} {A B : SAForm U R}
    {heq : SAPlusDeriv (cutSASystem S).eqSpec (cutSASystem S).plus S.unit0 A B}
    (ht : SeqTame (cutSASystem S) S.unit0 Ps.isInterp Ps.isAtom (.base heq)) :
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (.base (sys := S.toSASystem) heq) := by
  cases ht with
  | base _ hA hB => exact SeqTame.base (sys := S.toSASystem) heq hA hB

private theorem isEqOnly_allowsEqStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    (allowsEqStepT S step h).isEqOnly = true := by
  dsimp only [allowsEqStepT]
  exact SeqDeriv.isEqOnly_ofEqStep step (allowsEqT S h) (step.isPlusStep S.toSASystem.plus S.unit0) rfl

/-- Minimal-connective tame up-rule admissibility (`up S.times S.plus`, for `S.plus` non-atomic):
eliminates `((A + B) * (C * D)) -> ((A * C) + (B * D))` while preserving `SeqTame`. -/
def plusUpCutAdmissibilityTameSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) (htp : Ne S.times S.plus)
    (K : SACtx U R) (A B C D : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.times (.bin S.plus A B) (.bin S.times C D))))
    (ht : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.plus (.bin S.times A C) (.bin S.times B D))) :=
  let cutPrem := SAForm.bin S.times (.bin S.plus A B) (.bin S.times C D)
  let cutConcl := SAForm.bin S.plus (.bin S.times A C) (.bin S.times B D)
  let cred := thm3_10_tameContextReductionSeq S Ps K cutPrem phi ht
  let sZ := thm3_7_tameShallowSplittingSeq S Ps htp cred.zeta cred.htameZeta
  let s2 := thm3_7_tameShallowSplittingSeq S Ps htp sZ.phi2 sZ.tame_phi2
  let phi1Assoc := appendPlusT sZ.phi1 (SAPlusDeriv.assoc S.plus_assoc A B sZ.Q1)
  let sJoin1 := joinTimesPlusT S phi1Assoc s2.phi1
  let dRearr1 : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.bin S.times A C) (.bin S.plus (.bin S.plus B sZ.Q1) s2.Q1))
      (.bin S.plus B (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1))) :=
    .trans (.binCong S.plus (.refl _)
        (SAPlusDeriv.assoc (zero := S.unit0) S.plus_assoc B sZ.Q1 s2.Q1))
      (.trans (.symm (SAPlusDeriv.assoc (zero := S.unit0) S.plus_assoc (.bin S.times A C) B
          (.bin S.plus sZ.Q1 s2.Q1)))
        (.trans (.binCong S.plus (SAPlusDeriv.comm S.plus_comm (.bin S.times A C) B) (.refl _))
          (SAPlusDeriv.assoc (zero := S.unit0) S.plus_assoc B (.bin S.times A C)
            (.bin S.plus sZ.Q1 s2.Q1))))
  let sLeftReady := appendPlusT sJoin1 dRearr1
  let tailBox := SAForm.bin S.plus B
    (SAForm.bin S.plus (SAForm.bin S.times A C) (SAForm.bin S.plus sZ.Q1 s2.Q1))
  let sIntro2 := allowsEqStepT S (.unitIntroR S.times S.unit1 tailBox)
    (beq_iff_eq.mpr S.unit1_of_times)
  let sFeed2 := s2.phi2.inCtx (.binR S.times tailBox .hole)
  let sDown2 := (SeqDeriv.singleRule
    (.down S.times S.plus B (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1)) D s2.Q2)
    (S.allows_down _ _ _ _ _) rfl).cast rfl
    (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [S.weakOf_times])
  let sStep2 := ((sLeftReady.append sIntro2).append sFeed2).append sDown2
  let dRearr2 : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.bin S.times B D)
        (.bin S.plus (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1)) s2.Q2))
      (.bin S.plus cutConcl (.bin S.plus sZ.Q1 (.bin S.plus s2.Q1 s2.Q2))) :=
    .trans (.binCong S.plus (.refl _)
        (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1) s2.Q2)
          (.binCong S.plus (.refl _) (SAPlusDeriv.assoc S.plus_assoc sZ.Q1 s2.Q1 s2.Q2))))
      (.trans (.symm (SAPlusDeriv.assoc S.plus_assoc (.bin S.times B D) (.bin S.times A C)
          (.bin S.plus sZ.Q1 (.bin S.plus s2.Q1 s2.Q2))))
        (.binCong S.plus (SAPlusDeriv.comm S.plus_comm (.bin S.times B D) (.bin S.times A C))
          (.refl _)))
  let sPsi2 := (s2.psi.cast (by rw [S.times_dual]) rfl).inCtx (.binR S.plus sZ.Q1 .hole)
  let sPsiZ := sZ.psi.cast (by rw [S.times_dual]) rfl
  let sInner : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus cutConcl cred.Q) :=
    (appendPlusT sStep2 dRearr2).append ((sPsi2.append sPsiZ).inCtx (.binR S.plus cutConcl .hole))
  (cred.proofH.append (sInner.inCtx cred.H)).append (cred.chi cutConcl)

/-- `plusUpCutAdmissibilityTameSeq` preserves `SeqTame` whenever `K` places `.hole` outside atomic
scopes. -/
theorem seqTame_plusUpCutAdmissibilityTameSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) (htp : Ne S.times S.plus)
    (K : SACtx U R) (hK : K.hasScopePred Ps.isAtom = false) (A B C D : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.times (.bin S.plus A B) (.bin S.times C D))))
    (ht : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi) :
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom
      (plusUpCutAdmissibilityTameSeq S Ps htp K A B C D phi ht) := by
  dsimp only [plusUpCutAdmissibilityTameSeq]
  let cutPrem := SAForm.bin S.times (.bin S.plus A B) (.bin S.times C D)
  let cutConcl := SAForm.bin S.plus (.bin S.times A C) (.bin S.times B D)
  let cred := thm3_10_tameContextReductionSeq S Ps K cutPrem phi ht
  let sZ := thm3_7_tameShallowSplittingSeq S Ps htp cred.zeta cred.htameZeta
  let s2 := thm3_7_tameShallowSplittingSeq S Ps htp sZ.phi2 sZ.tame_phi2
  let phi1Assoc := appendPlusT sZ.phi1 (SAPlusDeriv.assoc S.plus_assoc A B sZ.Q1)
  have htPhi1Assoc := seqTame_appendPlus Ps sZ.tame_phi1 (SAPlusDeriv.assoc S.plus_assoc A B sZ.Q1)
  have hsJoin1T := seqTame_joinTimesPlusT Ps htPhi1Assoc s2.tame_phi1
  let dRearr1 : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.bin S.times A C) (.bin S.plus (.bin S.plus B sZ.Q1) s2.Q1))
      (.bin S.plus B (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1))) :=
    .trans (.binCong S.plus (.refl _)
        (SAPlusDeriv.assoc (zero := S.unit0) S.plus_assoc B sZ.Q1 s2.Q1))
      (.trans (.symm (SAPlusDeriv.assoc (zero := S.unit0) S.plus_assoc (.bin S.times A C) B
          (.bin S.plus sZ.Q1 s2.Q1)))
        (.trans (.binCong S.plus (SAPlusDeriv.comm S.plus_comm (.bin S.times A C) B) (.refl _))
          (SAPlusDeriv.assoc (zero := S.unit0) S.plus_assoc B (.bin S.times A C)
            (.bin S.plus sZ.Q1 s2.Q1))))
  have hsLeftReadyT := seqTame_appendPlus Ps hsJoin1T dRearr1
  have hLeftReadyEnd := seqTame_end_interp hsLeftReadyT
  have hLeftE := Ps.bin_interp_elim S.plus _ _ hLeftReadyEnd
  have hB := hLeftE.1
  have hRightBox := Ps.bin_interp_elim S.plus _ _ hLeftE.2
  have hAC := hRightBox.1
  have hZQ21 := Ps.bin_interp_elim S.plus sZ.Q1 s2.Q1 hRightBox.2
  let tailBox := SAForm.bin S.plus B
    (SAForm.bin S.plus (SAForm.bin S.times A C) (SAForm.bin S.plus sZ.Q1 s2.Q1))
  have hsIntro2T := seqTame_allowsEqStepT Ps (.unitIntroR S.times S.unit1 tailBox)
    (beq_iff_eq.mpr S.unit1_of_times) hLeftReadyEnd
    (Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom hLeftReadyEnd Ps.interp_unit1)
  have hsFeed2T := seqTame_inCtx_nonAtom Ps (.binR S.times tailBox .hole)
    (by simp [SACtx.hasScopePred, Ps.times_not_atom]) s2.tame_phi2
    (Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom hLeftReadyEnd Ps.interp_unit1)
  have h2E := Ps.bin_interp_elim S.plus D s2.Q2 (seqTame_end_interp s2.tame_phi2)
  have hBD := Ps.interp_nonAtom_bin S.times B D Ps.times_not_atom hB h2E.1
  have hTailW : Ps.isInterp (.bin (S.pol.weakOf S.times)
      (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1)) s2.Q2) = true := by
    rw [S.weakOf_times]
    exact Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hLeftE.2 h2E.2
  have hsDown2T := seqTame_cast rfl
    (congrArg (fun r => SAForm.bin S.plus (.bin S.times B D)
      (.bin r (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1)) s2.Q2)) S.weakOf_times)
    (seqTame_singleRule Ps
      (.down S.times S.plus B (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1)) D s2.Q2)
      (S.allows_down _ _ _ _ _) rfl (seqTame_end_interp hsFeed2T)
      (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hBD hTailW))
  have hsStep2T := seqTame_append Ps
    (seqTame_append Ps (seqTame_append Ps hsLeftReadyT hsIntro2T) hsFeed2T) hsDown2T
  let dRearr2 : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.bin S.times B D)
        (.bin S.plus (.bin S.plus (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1)) s2.Q2))
      (.bin S.plus cutConcl (.bin S.plus sZ.Q1 (.bin S.plus s2.Q1 s2.Q2))) :=
    .trans (.binCong S.plus (.refl _)
        (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin S.times A C) (.bin S.plus sZ.Q1 s2.Q1) s2.Q2)
          (.binCong S.plus (.refl _) (SAPlusDeriv.assoc S.plus_assoc sZ.Q1 s2.Q1 s2.Q2))))
      (.trans (.symm (SAPlusDeriv.assoc S.plus_assoc (.bin S.times B D) (.bin S.times A C)
          (.bin S.plus sZ.Q1 (.bin S.plus s2.Q1 s2.Q2))))
        (.binCong S.plus (SAPlusDeriv.comm S.plus_comm (.bin S.times B D) (.bin S.times A C))
          (.refl _)))
  have hsStep2Plus := seqTame_appendPlus Ps hsStep2T dRearr2
  have hsPsi2Cast := seqTame_cast
    (congrArg (fun x => SAForm.bin x s2.Q1 s2.Q2) S.times_dual) rfl s2.tame_psi
  have hsPsi2T := seqTame_inCtx_nonAtom Ps (.binR S.plus sZ.Q1 .hole)
    (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) hsPsi2Cast
    (Ps.interp_nonAtom_bin S.plus sZ.Q1 _ Ps.plus_not_atom hZQ21.1
      (seqTame_start_interp hsPsi2Cast))
  have hsPsiZT := seqTame_cast
    (congrArg (fun x => SAForm.bin x sZ.Q1 sZ.Q2) S.times_dual) rfl sZ.tame_psi
  have hCutConcl : Ps.isInterp cutConcl = true :=
    Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hAC hBD
  have hsTailCombT := seqTame_inCtx_nonAtom Ps (.binR S.plus cutConcl .hole)
    (by simp [SACtx.hasScopePred, Ps.plus_not_atom])
    (seqTame_append Ps hsPsi2T hsPsiZT)
    (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hCutConcl
      (Ps.interp_nonAtom_bin S.plus sZ.Q1 _ Ps.plus_not_atom hZQ21.1
        (seqTame_start_interp hsPsi2Cast)))
  have hsInnerT := seqTame_append Ps hsStep2Plus hsTailCombT
  have hProofHT := cred.htameH hK
  have hsInnerCtxT := seqTame_inCtx_nonAtom Ps cred.H (cred.hNonAtomH hK) hsInnerT
    (seqTame_end_interp hProofHT)
  exact seqTame_append Ps (seqTame_append Ps hProofHT hsInnerCtxT)
    (cred.htameChi hK cutConcl hCutConcl)

private def ruleIsNonAtomCut {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) :
    SARule U R -> Bool
  | .up _ beta _ _ _ _ => !(Ps.isAtom beta)
  | _ => true

/-- Predicate asserting that every cut step `up alpha beta` in a sequential derivation cuts on a
non-atomic connective (`Ps.isAtom beta = false`). -/
def seqNoAtomCuts {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) {sys : SASystem U R} :
    {A B : SAForm U R} -> SeqDeriv sys S.unit0 A B -> Bool
  | _, _, .base _ => true
  | _, _, .snoc init _ rule _ _ _ _ _ => seqNoAtomCuts Ps init && ruleIsNonAtomCut Ps rule

private def elimNonAtomSingleCutTame {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) (htp : Ne S.times S.plus)
    (ctx : SACtx U R) (hctx : ctx.hasScopePred Ps.isAtom = false)
    {B0 C0 : SAForm U R} (alpha beta : R) (A B C D : SAForm U R)
    (ha : alpha = S.times) (hba : Ps.isAtom beta = false)
    (hp : B0 = ctx.fill (SARule.prem (cutSASystem S).pol (SARule.up alpha beta A B C D)))
    (hc : C0 = ctx.fill (SARule.concl (cutSASystem S).pol (SARule.up alpha beta A B C D)))
    (init' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0)
    (htInit : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom init') :
    PSigma (fun pi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) C0 =>
      SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom pi) := by
  subst ha
  have hp' : B0 = ctx.fill (.bin S.times (.bin beta A B) (.bin (S.pol.strongOf beta) C D)) := hp
  have hc' : C0 = ctx.fill (.bin beta (.bin S.times A C) (.bin S.times B D)) := hc
  let init'' := init'.cast rfl hp'
  have htInit'' := seqTame_cast rfl hp' htInit
  cases hbd : decEq beta S.plus with
  | isTrue hbp =>
      subst hbp
      have hsm : S.pol.strongOf S.plus = S.times := by
        rw [<- S.times_dual, S.pol.strongOf_negR, (S.pol.strong_eval S.times_strong).1]
      let initPlus : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
          (ctx.fill (.bin S.times (.bin S.plus A B) (.bin S.times C D))) :=
        init''.cast rfl (by rw [hsm])
      have htInitPlus := seqTame_cast rfl
        (congrArg (fun x => ctx.fill (.bin S.times (.bin S.plus A B) (.bin x C D))) hsm)
        htInit''
      let pi := (plusUpCutAdmissibilityTameSeq S Ps htp ctx A B C D initPlus htInitPlus).cast
        rfl hc'.symm
      have htPi := seqTame_cast rfl hc'.symm
        (seqTame_plusUpCutAdmissibilityTameSeq Ps htp ctx hctx A B C D initPlus htInitPlus)
      exact PSigma.mk pi htPi
  | isFalse hbn =>
      let pi := (cor3_12_tameCutAdmissibilitySeq S Ps htp ctx hbn A B C D init'' htInit'').cast
        rfl hc'.symm
      have htPi := seqTame_cast rfl hc'.symm
        (seqTame_cor3_12_tameCutAdmissibilitySeq Ps htp ctx hctx hbn hba A B C D init'' htInit'')
      exact PSigma.mk pi htPi

private theorem seqNoAtomCuts_snoc_inv {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) {sys : SASystem U R}
    {A B C D : SAForm U R} {init : SeqDeriv sys S.unit0 A B} {ctx : SACtx U R}
    {rule : SARule U R} {hr : sys.allows rule = true}
    {hn : rule.isPlusRule sys.plus S.unit0 = false}
    {hp : B = ctx.fill (rule.prem sys.pol)} {hc : C = ctx.fill (rule.concl sys.pol)}
    {heq : SAPlusDeriv sys.eqSpec sys.plus S.unit0 C D}
    (h : seqNoAtomCuts Ps (.snoc init ctx rule hr hn hp hc heq) = true) :
    seqNoAtomCuts Ps init = true /\ ruleIsNonAtomCut Ps rule = true := by
  simpa only [seqNoAtomCuts, Bool.and_eq_true] using h

/-- **Proposition 4.16 (Non-Atomic Tame Cut Elimination, Sequential Form):**
Every tame proof in `cutSASystem S` containing only non-atomic cuts (`seqNoAtomCuts Ps phi = true`)
eliminates constructively into a tame cut-free proof in `S.toSASystem`. -/
def elimNonAtomCutsTameSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) (htp : Ne S.times S.plus) :
    {G : SAForm U R} ->
    (phi : SeqDeriv (cutSASystem S) S.unit0 (.const S.unit1) G) ->
    SeqTame (cutSASystem S) S.unit0 Ps.isInterp Ps.isAtom phi ->
    seqNoAtomCuts Ps phi = true ->
    PSigma (fun pi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) G =>
      SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom pi)
  | _, .base heq, ht, _ =>
      PSigma.mk (.base heq) (seqTame_base_cutToSASystem ht)
  | _, .snoc init ctx rule hr hn hp hc heq, ht, hno => by
      have hinv := seqTame_snoc_inv_ce ht
      have hinit := hinv.1
      have hC0 := hinv.2.1
      have hD0 := hinv.2.2.1
      have hscope := hinv.2.2.2
      have hnoSplit := seqNoAtomCuts_snoc_inv Ps hno
      have hnoRule : ruleIsNonAtomCut Ps rule = true := hnoSplit.2
      let ih := elimNonAtomCutsTameSeq S Ps htp init hinit hnoSplit.1
      clear ht hno hinv
      cases rule with
      | down alpha beta P Q R0 T =>
          have hr' : S.toSASystem.allows (.down alpha beta P Q R0 T) = true := hr
          exact PSigma.mk (.snoc ih.1 ctx (.down alpha beta P Q R0 T) hr' hn hp hc heq)
            (.snoc ih.2 hC0 hD0 hscope)
      | eq step =>
          have hr' : S.toSASystem.allows (.eq step) = true := hr
          exact PSigma.mk (.snoc ih.1 ctx (.eq step) hr' hn hp hc heq)
            (.snoc ih.2 hC0 hD0 hscope)
      | up alpha beta A B C D =>
          have ha : alpha = S.times := by
            dsimp only [cutSASystem, SASystem.allows] at hr
            exact decide_eq_true_iff.mp hr
          have hba : Ps.isAtom beta = false := by
            dsimp only [ruleIsNonAtomCut] at hnoRule
            cases hb : Ps.isAtom beta
            . rfl
            . rw [hb] at hnoRule; cases hnoRule
          have hctx : ctx.hasScopePred Ps.isAtom = false := by
            cases hsc : ctx.hasScopePred Ps.isAtom
            . rfl
            . have hbad : (SARule.up alpha beta A B C D).isEq = true := hscope hsc
              cases hbad
          let stepRes := elimNonAtomSingleCutTame S Ps htp ctx hctx alpha beta A B C D
            ha hba hp hc ih.1 ih.2
          exact PSigma.mk (appendPlusT stepRes.1 heq) (seqTame_appendPlus Ps stepRes.2 heq)

/-- **Negative Control (`Proposition 4.15` / `Proposition 4.16` Atomic-Scope Barrier):**
Placing a non-equality rule (`down .and .or`) under an atomic context `.binL (.atom 0) .hole _`
fails `SeqTame`, witnessing why `Proposition 4.15` requires `K.hasScopePred isAtom = false` for
tame context derivations `chi`. -/
theorem prop4_16_atomScope_nc :
    let K : SACtx Bool SAKSConn := .binL (.atom 0) (.binL .and .hole (.const true)) (.const true)
    let r : SARule Bool SAKSConn :=
      .down .and .or (.const false) (.const false) (.const false) (.const true)
    let prem := K.fill (r.prem SAKSConn.polarity)
    let concl := K.fill (r.concl SAKSConn.polarity)
    let d : SeqDeriv SAKSConn.splittable.toSASystem false prem concl :=
      .snoc (.base (.refl prem)) K r rfl rfl rfl rfl (.refl concl)
    K.hasScopePred saksIsAtom = true /\
    (SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom d ->
      False) := by
  refine And.intro rfl ?_
  intro ht
  cases ht with
  | snoc _ _ _ hscope =>
      have hbad := hscope rfl
      cases hbad

/-! ## Section 2: `Example 4.17` Full Tame `SAKS` Cut Elimination Including Atomic Cuts -/

private theorem saks_interp_atom_iff_ce (a : Nat) (A B : SAForm Bool SAKSConn) :
    saksNaturalInterp.isInterp (.bin (.atom a) A B) = true <->
    (saksConstEval A).isSome = true /\ (saksConstEval B).isSome = true := by
  dsimp only [NaturalInterp.isInterp, saksNaturalInterp, saksInterp]
  rcases saksConstEval A with _ | va <;> rcases saksConstEval B with _ | vb <;>
    (try cases va) <;> (try cases vb) <;> simp

private theorem seqDeriv_isEqOnly_snoc_inv {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    {A B C D : SAForm U R} {init : SeqDeriv sys zero A B} {ctx : SACtx U R}
    {r : SARule U R} {hr : sys.allows r = true} {hn : r.isPlusRule sys.plus zero = false}
    {hp : B = ctx.fill (r.prem sys.pol)} {hc : C = ctx.fill (r.concl sys.pol)}
    {heq : SAPlusDeriv sys.eqSpec sys.plus zero C D}
    (h : SeqDeriv.isEqOnly (.snoc init ctx r hr hn hp hc heq) = true) :
    init.isEqOnly = true /\ r.isEq = true := by
  simpa only [SeqDeriv.isEqOnly, Bool.and_eq_true] using h

private theorem saks_saeq_of_eqRule {ctx : SACtx Bool SAKSConn} {r : SARule Bool SAKSConn}
    (hr : SAKSConn.splittable.toSASystem.allows r = true) (heq : r.isEq = true) :
    SAEq SAKSConn.eqSpec not SAKSConn.negR
      (ctx.fill (r.prem SAKSConn.polarity)) (ctx.fill (r.concl SAKSConn.polarity)) := by
  cases r with
  | down _ _ _ _ _ _ | up _ _ _ _ _ _ => cases heq
  | eq step => exact SAEq.inCtx ctx (step.toSAEq hr)

private theorem saks_seqTame_inCtx_atomL_of_const (a : Nat) {b bY : Bool}
    (Y : SAForm Bool SAKSConn) (hY : saksConstEval Y = some bY) :
    {A B : SAForm Bool SAKSConn} ->
    (s : SeqDeriv SAKSConn.splittable.toSASystem false A B) ->
    saksConstEval A = some b -> s.isEqOnly = true ->
    SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom s ->
    SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom
      (s.inCtx (.binL (.atom a) .hole Y))
  | A, B, .base d, hA, _, _ => by
      have hB : saksConstEval B = some b :=
        (PreservableSystem.saks_constEval_eq_of_saeq d.toSAEq).symm.trans hA
      have hiA : saksNaturalInterp.isInterp (.bin (.atom a) A Y) = true :=
        (saks_interp_atom_iff_ce a A Y).mpr (And.intro (by rw [hA]; rfl) (by rw [hY]; rfl))
      have hiB : saksNaturalInterp.isInterp (.bin (.atom a) B Y) = true :=
        (saks_interp_atom_iff_ce a B Y).mpr (And.intro (by rw [hB]; rfl) (by rw [hY]; rfl))
      unfold SeqDeriv.inCtx
      exact SeqTame.base (isAtom := saksIsAtom) (d.inCtx (.binL (.atom a) .hole Y)) hiA hiB
  | _, D, .snoc (B := B) (C := C) init ctx r hr hn hp hc tail, hA, heq, ht => by
      have hinv := seqTame_snoc_inv_ce ht
      have heqSplit := seqDeriv_isEqOnly_snoc_inv heq
      have ih := saks_seqTame_inCtx_atomL_of_const a Y hY init hA heqSplit.1 hinv.1
      have hp' : B = ctx.fill (r.prem SAKSConn.polarity) := hp
      have hc' : C = ctx.fill (r.concl SAKSConn.polarity) := hc
      have hB0 : saksConstEval (ctx.fill (r.prem SAKSConn.polarity)) = some b := by
        rw [<- hp']
        exact (PreservableSystem.saks_constEval_eq_of_saeq
          (seqDeriv_isEqOnly_toSAEq SAKSConn.splittable init heqSplit.1)).symm.trans hA
      have hC0 : saksConstEval C = some b := by
        rw [hc']
        exact (PreservableSystem.saks_constEval_eq_of_saeq
          (saks_saeq_of_eqRule hr heqSplit.2)).symm.trans hB0
      have hD0 : saksConstEval D = some b :=
        (PreservableSystem.saks_constEval_eq_of_saeq tail.toSAEq).symm.trans hC0
      have hiC : saksNaturalInterp.isInterp (.bin (.atom a) C Y) = true :=
        (saks_interp_atom_iff_ce a C Y).mpr (And.intro (by rw [hC0]; rfl) (by rw [hY]; rfl))
      have hiD : saksNaturalInterp.isInterp (.bin (.atom a) D Y) = true :=
        (saks_interp_atom_iff_ce a D Y).mpr (And.intro (by rw [hD0]; rfl) (by rw [hY]; rfl))
      unfold SeqDeriv.inCtx
      exact .snoc ih hiC hiD (fun _ => heqSplit.2)

private theorem saks_seqTame_inCtx_atomR_of_const (a : Nat) {b bX : Bool}
    (X : SAForm Bool SAKSConn) (hX : saksConstEval X = some bX) :
    {A B : SAForm Bool SAKSConn} ->
    (s : SeqDeriv SAKSConn.splittable.toSASystem false A B) ->
    saksConstEval A = some b -> s.isEqOnly = true ->
    SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom s ->
    SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom
      (s.inCtx (.binR (.atom a) X .hole))
  | A, B, .base d, hA, _, _ => by
      have hB : saksConstEval B = some b :=
        (PreservableSystem.saks_constEval_eq_of_saeq d.toSAEq).symm.trans hA
      have hiA : saksNaturalInterp.isInterp (.bin (.atom a) X A) = true :=
        (saks_interp_atom_iff_ce a X A).mpr (And.intro (by rw [hX]; rfl) (by rw [hA]; rfl))
      have hiB : saksNaturalInterp.isInterp (.bin (.atom a) X B) = true :=
        (saks_interp_atom_iff_ce a X B).mpr (And.intro (by rw [hX]; rfl) (by rw [hB]; rfl))
      unfold SeqDeriv.inCtx
      exact SeqTame.base (isAtom := saksIsAtom) (d.inCtx (.binR (.atom a) X .hole)) hiA hiB
  | _, D, .snoc (B := B) (C := C) init ctx r hr hn hp hc tail, hA, heq, ht => by
      have hinv := seqTame_snoc_inv_ce ht
      have heqSplit := seqDeriv_isEqOnly_snoc_inv heq
      have ih := saks_seqTame_inCtx_atomR_of_const a X hX init hA heqSplit.1 hinv.1
      have hp' : B = ctx.fill (r.prem SAKSConn.polarity) := hp
      have hc' : C = ctx.fill (r.concl SAKSConn.polarity) := hc
      have hB0 : saksConstEval (ctx.fill (r.prem SAKSConn.polarity)) = some b := by
        rw [<- hp']
        exact (PreservableSystem.saks_constEval_eq_of_saeq
          (seqDeriv_isEqOnly_toSAEq SAKSConn.splittable init heqSplit.1)).symm.trans hA
      have hC0 : saksConstEval C = some b := by
        rw [hc']
        exact (PreservableSystem.saks_constEval_eq_of_saeq
          (saks_saeq_of_eqRule hr heqSplit.2)).symm.trans hB0
      have hD0 : saksConstEval D = some b :=
        (PreservableSystem.saks_constEval_eq_of_saeq tail.toSAEq).symm.trans hC0
      have hiC : saksNaturalInterp.isInterp (.bin (.atom a) X C) = true :=
        (saks_interp_atom_iff_ce a X C).mpr (And.intro (by rw [hX]; rfl) (by rw [hC0]; rfl))
      have hiD : saksNaturalInterp.isInterp (.bin (.atom a) X D) = true :=
        (saks_interp_atom_iff_ce a X D).mpr (And.intro (by rw [hX]; rfl) (by rw [hD0]; rfl))
      unfold SeqDeriv.inCtx
      exact .snoc ih hiC hiD (fun _ => heqSplit.2)

private theorem saks_seqTame_hcomp_atom_of_const (a : Nat) {b1 b2 : Bool}
    {A1 B1 A2 B2 : SAForm Bool SAKSConn}
    {s1 : SeqDeriv SAKSConn.splittable.toSASystem false A1 B1}
    {s2 : SeqDeriv SAKSConn.splittable.toSASystem false A2 B2}
    (hA1 : saksConstEval A1 = some b1) (hB1 : saksConstEval B1 = some b1)
    (hA2 : saksConstEval A2 = some b2)
    (heq1 : s1.isEqOnly = true) (heq2 : s2.isEqOnly = true)
    (ht1 : SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom s1)
    (ht2 : SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom s2) :
    SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom
      (SeqDeriv.hcomp (.atom a) s1 s2) :=
  seqTame_append saksPreservable
    (saks_seqTame_inCtx_atomL_of_const a A2 hA2 s1 hA1 heq1 ht1)
    (saks_seqTame_inCtx_atomR_of_const a B1 hB1 s2 hA2 heq2 ht2)

private structure SaksEqConstDeriv (b : Bool) (X : SAForm Bool SAKSConn) : Type where
  deriv : SeqDeriv SAKSConn.splittable.toSASystem SAKSConn.splittable.unit0 (.const b) X
  eqOnly : deriv.isEqOnly = true
  tame : SeqTame SAKSConn.splittable.toSASystem SAKSConn.splittable.unit0
    saksPreservable.isInterp saksPreservable.isAtom deriv

private def saks_constStep_and (b1 b2 : Bool) :
    SaksEqConstDeriv (b1 && b2) (.bin .and (.const b1) (.const b2)) :=
  match b1, b2 with
  | true, true =>
      { deriv := allowsEqStepT SAKSConn.splittable (.unitIntroR .and true (.const true)) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.unitIntroR .and true (.const true))
          rfl rfl rfl }
  | true, false =>
      { deriv := allowsEqStepT SAKSConn.splittable (.constAssignBwd true .and false false) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.constAssignBwd true .and false false)
          rfl rfl rfl }
  | false, true =>
      { deriv := allowsEqStepT SAKSConn.splittable (.constAssignBwd false .and true false) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.constAssignBwd false .and true false)
          rfl rfl rfl }
  | false, false =>
      { deriv := allowsEqStepT SAKSConn.splittable (.constAssignBwd false .and false false) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.constAssignBwd false .and false false)
          rfl rfl rfl }

private def saks_constStep_or (b1 b2 : Bool) :
    SaksEqConstDeriv (b1 || b2) (.bin .or (.const b1) (.const b2)) :=
  match b1, b2 with
  | false, false =>
      { deriv := allowsEqStepT SAKSConn.splittable (.unitIntroR .or false (.const false)) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.unitIntroR .or false (.const false))
          rfl rfl rfl }
  | false, true =>
      { deriv := allowsEqStepT SAKSConn.splittable (.constAssignBwd false .or true true) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.constAssignBwd false .or true true)
          rfl rfl rfl }
  | true, false =>
      { deriv := allowsEqStepT SAKSConn.splittable (.constAssignBwd true .or false true) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.constAssignBwd true .or false true)
          rfl rfl rfl }
  | true, true =>
      { deriv := allowsEqStepT SAKSConn.splittable (.constAssignBwd true .or true true) rfl
        eqOnly := isEqOnly_allowsEqStepT SAKSConn.splittable _ rfl
        tame := seqTame_allowsEqStepT saksPreservable (.constAssignBwd true .or true true)
          rfl rfl rfl }

private theorem isEqOnly_cast_ce {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A1 A2 B1 B2 : SAForm U R}
    (h1 : A1 = A2) (h2 : B1 = B2) (s : SeqDeriv sys zero A1 B1) :
    (s.cast h1 h2).isEqOnly = s.isEqOnly := by
  subst h1; subst h2; rfl

private theorem saks_atom_constAssign_valid_ff (a : Nat) :
    (SAEqStep.constAssignBwd false (SAKSConn.atom a) false false).isValid
      SAKSConn.splittable.eqSpec = true := rfl

private theorem saks_atom_constAssign_valid_tt (a : Nat) :
    (SAEqStep.constAssignBwd true (SAKSConn.atom a) true true).isValid
      SAKSConn.splittable.eqSpec = true := rfl

private def saks_seqEq_of_constEval :
    (X : SAForm Bool SAKSConn) -> (b : Bool) -> saksConstEval X = some b ->
    SaksEqConstDeriv b X
  | .const c, b, h => by
      have hc : c = b := by dsimp only [saksConstEval] at h; injection h
      subst hc
      let d : SeqDeriv SAKSConn.splittable.toSASystem SAKSConn.splittable.unit0
          (.const c) (.const c) := SeqDeriv.base (.refl (.const c))
      exact { deriv := d
              eqOnly := rfl
              tame := SeqTame.base (sys := SAKSConn.splittable.toSASystem)
                (zero := SAKSConn.splittable.unit0) (isInterp := saksPreservable.isInterp)
                (isAtom := saksPreservable.isAtom) (.refl (.const c)) rfl rfl }
  | .bin .and X1 X2, b, h =>
      match h1 : saksConstEval X1, h2 : saksConstEval X2 with
      | none, _ => False.elim (by dsimp only [saksConstEval] at h; rw [h1] at h; cases h)
      | some _, none => False.elim (by dsimp only [saksConstEval] at h; rw [h1, h2] at h; cases h)
      | some b1, some b2 =>
          let hb : (b1 && b2) = b := by
            dsimp only [saksConstEval] at h; rw [h1, h2] at h; injection h
          let ih1 := saks_seqEq_of_constEval X1 b1 h1
          let ih2 := saks_seqEq_of_constEval X2 b2 h2
          let st := saks_constStep_and b1 b2
          let d := (st.deriv.cast (congrArg SAForm.const hb) rfl).append
            (SeqDeriv.hcomp .and ih1.deriv ih2.deriv)
          { deriv := d
            eqOnly := by
              dsimp only [d]
              rw [SeqDeriv.isEqOnly_append, isEqOnly_cast_ce, st.eqOnly,
                SeqDeriv.isEqOnly_hcomp, ih1.eqOnly, ih2.eqOnly]
              rfl
            tame := by
              dsimp only [d]
              exact seqTame_append saksPreservable
                (seqTame_cast (congrArg SAForm.const hb) rfl st.tame)
                (seqTame_hcomp_nonAtom saksPreservable .and rfl ih1.tame ih2.tame) }
  | .bin .or X1 X2, b, h =>
      match h1 : saksConstEval X1, h2 : saksConstEval X2 with
      | none, _ => False.elim (by dsimp only [saksConstEval] at h; rw [h1] at h; cases h)
      | some _, none => False.elim (by dsimp only [saksConstEval] at h; rw [h1, h2] at h; cases h)
      | some b1, some b2 =>
          let hb : (b1 || b2) = b := by
            dsimp only [saksConstEval] at h; rw [h1, h2] at h; injection h
          let ih1 := saks_seqEq_of_constEval X1 b1 h1
          let ih2 := saks_seqEq_of_constEval X2 b2 h2
          let st := saks_constStep_or b1 b2
          let d := (st.deriv.cast (congrArg SAForm.const hb) rfl).append
            (SeqDeriv.hcomp .or ih1.deriv ih2.deriv)
          { deriv := d
            eqOnly := by
              dsimp only [d]
              rw [SeqDeriv.isEqOnly_append, isEqOnly_cast_ce, st.eqOnly,
                SeqDeriv.isEqOnly_hcomp, ih1.eqOnly, ih2.eqOnly]
              rfl
            tame := by
              dsimp only [d]
              exact seqTame_append saksPreservable
                (seqTame_cast (congrArg SAForm.const hb) rfl st.tame)
                (seqTame_hcomp_nonAtom saksPreservable .or rfl ih1.tame ih2.tame) }
  | .bin (.atom a) X1 X2, b, h =>
      match h1 : saksConstEval X1, h2 : saksConstEval X2 with
      | none, _ => False.elim (by dsimp only [saksConstEval] at h; rw [h1] at h; cases h)
      | some false, none => False.elim (by dsimp only [saksConstEval] at h; rw [h1, h2] at h; cases h)
      | some true, none => False.elim (by dsimp only [saksConstEval] at h; rw [h1, h2] at h; cases h)
      | some false, some true =>
          False.elim (by dsimp only [saksConstEval] at h; rw [h1, h2] at h; cases h)
      | some true, some false =>
          False.elim (by dsimp only [saksConstEval] at h; rw [h1, h2] at h; cases h)
      | some false, some false =>
          let hb : false = b := by
            dsimp only [saksConstEval] at h; rw [h1, h2] at h; injection h
          let ih1 := saks_seqEq_of_constEval X1 false h1
          let ih2 := saks_seqEq_of_constEval X2 false h2
          let st := allowsEqStepT SAKSConn.splittable
            (.constAssignBwd false (SAKSConn.atom a) false false)
            (saks_atom_constAssign_valid_ff a)
          let d := (st.cast (congrArg SAForm.const hb) rfl).append
            (SeqDeriv.hcomp (.atom a) ih1.deriv ih2.deriv)
          { deriv := d
            eqOnly := by
              dsimp only [d, st]
              rw [SeqDeriv.isEqOnly_append, isEqOnly_cast_ce, isEqOnly_allowsEqStepT,
                SeqDeriv.isEqOnly_hcomp, ih1.eqOnly, ih2.eqOnly]
              rfl
            tame := by
              dsimp only [d, st]
              have hstT := seqTame_cast (congrArg SAForm.const hb) rfl
                (seqTame_allowsEqStepT saksPreservable
                  (.constAssignBwd false (SAKSConn.atom a) false false)
                  (saks_atom_constAssign_valid_ff a) rfl rfl)
              have hhcT := saks_seqTame_hcomp_atom_of_const a rfl h1 rfl
                ih1.eqOnly ih2.eqOnly ih1.tame ih2.tame
              exact seqTame_append saksPreservable hstT hhcT }
      | some true, some true =>
          let hb : true = b := by
            dsimp only [saksConstEval] at h; rw [h1, h2] at h; injection h
          let ih1 := saks_seqEq_of_constEval X1 true h1
          let ih2 := saks_seqEq_of_constEval X2 true h2
          let st := allowsEqStepT SAKSConn.splittable
            (.constAssignBwd true (SAKSConn.atom a) true true)
            (saks_atom_constAssign_valid_tt a)
          let d := (st.cast (congrArg SAForm.const hb) rfl).append
            (SeqDeriv.hcomp (.atom a) ih1.deriv ih2.deriv)
          { deriv := d
            eqOnly := by
              dsimp only [d, st]
              rw [SeqDeriv.isEqOnly_append, isEqOnly_cast_ce, isEqOnly_allowsEqStepT,
                SeqDeriv.isEqOnly_hcomp, ih1.eqOnly, ih2.eqOnly]
              rfl
            tame := by
              dsimp only [d, st]
              have hstT := seqTame_cast (congrArg SAForm.const hb) rfl
                (seqTame_allowsEqStepT saksPreservable
                  (.constAssignBwd true (SAKSConn.atom a) true true)
                  (saks_atom_constAssign_valid_tt a) rfl rfl)
              have hhcT := saks_seqTame_hcomp_atom_of_const a rfl h1 rfl
                ih1.eqOnly ih2.eqOnly ih1.tame ih2.tame
              exact seqTame_append saksPreservable hstT hhcT }

private def saks_constEval_or_true_elim {X Q : SAForm Bool SAKSConn}
    (d : SeqDeriv SAKSConn.splittable.toSASystem false (.const true) (.bin .or X Q))
    (hd : d.isEqOnly = true) :
    PSigma (fun bX : Bool => PSigma (fun bQ : Bool =>
      saksConstEval X = some bX /\ saksConstEval Q = some bQ /\ (bX || bQ) = true)) := by
  have heq := (PreservableSystem.saks_constEval_eq_of_saeq
    (seqDeriv_isEqOnly_toSAEq SAKSConn.splittable d hd)).symm
  dsimp only [saksConstEval] at heq
  cases hX : saksConstEval X with
  | none => rw [hX] at heq; cases heq
  | some bX =>
      cases hQ : saksConstEval Q with
      | none => rw [hX, hQ] at heq; cases heq
      | some bQ =>
          rw [hX, hQ] at heq
          have hb : (bX || bQ) = true := by injection heq
          exact PSigma.mk bX (PSigma.mk bQ (And.intro rfl (And.intro rfl hb)))

private theorem saks_constEval_and_eq (b1 b2 : Bool) :
    saksConstEval (.bin .and (.const b1) (.const b2)) = some (b1 && b2) := by
  have hsaeq : SAEq SAKSConn.eqSpec not SAKSConn.negR
      (.bin .and (.const b1) (.const b2)) (.const (b1 && b2)) := by
    cases b1 <;> cases b2
    . exact .constAssign false SAKSConn.and false false rfl
    . exact .constAssign false SAKSConn.and true false rfl
    . exact .constAssign true SAKSConn.and false false rfl
    . exact .unitR SAKSConn.and true rfl (.const true)
  exact PreservableSystem.saks_constEval_eq_of_saeq hsaeq

private theorem saks_constEval_or_eq (b1 b2 : Bool) :
    saksConstEval (.bin .or (.const b1) (.const b2)) = some (b1 || b2) := by
  have hsaeq : SAEq SAKSConn.eqSpec not SAKSConn.negR
      (.bin .or (.const b1) (.const b2)) (.const (b1 || b2)) := by
    cases b1 <;> cases b2
    . exact .unitR SAKSConn.or false rfl (.const false)
    . exact .constAssign false SAKSConn.or true true rfl
    . exact .constAssign true SAKSConn.or false true rfl
    . exact .constAssign true SAKSConn.or true true rfl
  exact PreservableSystem.saks_constEval_eq_of_saeq hsaeq

private theorem saks_constEval_bin_and {X1 X2 : SAForm Bool SAKSConn} {b1 b2 : Bool}
    (h1 : saksConstEval X1 = some b1) (h2 : saksConstEval X2 = some b2) :
    saksConstEval (.bin .and X1 X2) = some (b1 && b2) := by
  dsimp only [saksConstEval]
  rw [h1, h2]
  exact saks_constEval_and_eq b1 b2

private theorem saks_constEval_bin_or {X1 X2 : SAForm Bool SAKSConn} {b1 b2 : Bool}
    (h1 : saksConstEval X1 = some b1) (h2 : saksConstEval X2 = some b2) :
    saksConstEval (.bin .or X1 X2) = some (b1 || b2) := by
  dsimp only [saksConstEval]
  rw [h1, h2]
  exact saks_constEval_or_eq b1 b2

private def saksJoinTimesPlusEqT {X1 Q1 X2 Q2 : SAForm Bool SAKSConn}
    (d1 : SeqDeriv SAKSConn.splittable.toSASystem false (.const true) (.bin .or X1 Q1))
    (d2 : SeqDeriv SAKSConn.splittable.toSASystem false (.const true) (.bin .or X2 Q2))
    (hd1 : d1.isEqOnly = true) (hd2 : d2.isEqOnly = true) :
    SaksEqConstDeriv true (.bin .or (.bin .and X1 X2) (.bin .or Q1 Q2)) :=
  let hEval : saksConstEval (.bin .or (.bin .and X1 X2) (.bin .or Q1 Q2)) = some true := by
    cases saks_constEval_or_true_elim d1 hd1 with
    | mk bX1 c1 =>
      cases c1 with
      | mk bQ1 h1 =>
        cases saks_constEval_or_true_elim d2 hd2 with
        | mk bX2 c2 =>
          cases c2 with
          | mk bQ2 h2 =>
            have hX12 := saks_constEval_bin_and h1.1 h2.1
            have hQ12 := saks_constEval_bin_or h1.2.1 h2.2.1
            have hAll := saks_constEval_bin_or hX12 hQ12
            have hb1 := h1.2.2
            have hb2 := h2.2.2
            have hb : ((bX1 && bX2) || (bQ1 || bQ2)) = true := by
              cases bX1 <;> cases bQ1 <;> cases bX2 <;> cases bQ2 <;> simp_all
            rw [hb] at hAll
            exact hAll
  saks_seqEq_of_constEval (.bin .or (.bin .and X1 X2) (.bin .or Q1 Q2)) true hEval

/-- **`Example 4.17` (`[ATG17-E4]`):** Constructive tame atomic-cut elimination in `SAKS` for
`up .and (.atom a)`. Uses `saksJoinTimesPlusEqT` (pure equalities via `saks_seqEq_of_constEval`)
in place of `joinTimesPlus` so that atomic compositions stay inside the equality fragment and
preserve `SeqTame`. -/
def saks_atomCut_tame_elim (K : SACtx Bool SAKSConn) (hK : K.hasScopePred saksIsAtom = false)
    (a : Nat) (A B C D : SAForm Bool SAKSConn)
    (phi : SeqDeriv SAKSConn.splittable.toSASystem false (.const true)
      (K.fill (.bin .and (.bin (.atom a) A B) (.bin (.atom a) C D))))
    (ht : SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom phi) :
    PSigma (fun pi : SeqDeriv SAKSConn.splittable.toSASystem false (.const true)
        (K.fill (.bin (.atom a) (.bin .and A C) (.bin .and B D))) =>
      SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom pi) := by
  let cutPrem := SAForm.bin .and (.bin (.atom a) A B) (.bin (.atom a) C D)
  let cutConcl := SAForm.bin (.atom a) (.bin .and A C) (.bin .and B D)
  have htp : Ne SAKSConn.splittable.times SAKSConn.splittable.plus := fun h => by cases h
  have hra : Ne (SAKSConn.atom a) SAKSConn.splittable.plus := fun h => by cases h
  let cred := thm3_10_tameContextReductionSeq SAKSConn.splittable saksPreservable K cutPrem phi ht
  let sZ := thm3_7_tameShallowSplittingSeq SAKSConn.splittable saksPreservable htp
    cred.zeta cred.htameZeta
  let s1 := thm3_7_tameShallowSplittingSeq SAKSConn.splittable saksPreservable hra
    sZ.phi1 sZ.tame_phi1
  let s2 := thm3_7_tameShallowSplittingSeq SAKSConn.splittable saksPreservable hra
    sZ.phi2 sZ.tame_phi2
  have hs1Eq := s1.atom_eq rfl
  have hs2Eq := s2.atom_eq rfl
  let sL := saksJoinTimesPlusEqT s1.phi1 s2.phi1 hs1Eq.1 hs2Eq.1
  let sR := saksJoinTimesPlusEqT s1.phi2 s2.phi2 hs1Eq.2 hs2Eq.2
  let sIntro := allowsEqStepT SAKSConn.splittable (.constAssignBwd true (.atom a) true true) rfl
  let sH := SeqDeriv.hcomp (.atom a) sL.deriv sR.deriv
  let sDown := SeqDeriv.singleRule (sys := SAKSConn.splittable.toSASystem) (zero := false)
    (.down (.atom a) .or (.bin .and A C) (.bin .or s1.Q1 s2.Q1)
      (.bin .and B D) (.bin .or s1.Q2 s2.Q2)) rfl rfl
  let sTop := (sIntro.append sH).append sDown
  let sNegDown := (SeqDeriv.singleRule (sys := SAKSConn.splittable.toSASystem) (zero := false)
    (.down (.atom a) .or s1.Q1 s2.Q1 s1.Q2 s2.Q2) rfl rfl).inCtx (.binR .or cutConcl .hole)
  let sCombine := (SeqDeriv.hcomp .or s1.psi s2.psi).append sZ.psi
  let sInner : SeqDeriv SAKSConn.splittable.toSASystem false (.const true)
      (.bin .or cutConcl cred.Q) :=
    (sTop.append sNegDown).append (sCombine.inCtx (.binR .or cutConcl .hole))
  let pi := (cred.proofH.append (sInner.inCtx cred.H)).append (cred.chi cutConcl)
  have hcL1 := saks_constEval_or_true_elim s1.phi1 hs1Eq.1
  have hcL2 := saks_constEval_or_true_elim s2.phi1 hs2Eq.1
  have hcR1 := saks_constEval_or_true_elim s1.phi2 hs1Eq.2
  have hcR2 := saks_constEval_or_true_elim s2.phi2 hs2Eq.2
  have hL : saksConstEval (.bin .or (.bin .and A C) (.bin .or s1.Q1 s2.Q1)) = some true :=
    (PreservableSystem.saks_constEval_eq_of_saeq
      (seqDeriv_isEqOnly_toSAEq SAKSConn.splittable sL.deriv sL.eqOnly)).symm
  have hR : saksConstEval (.bin .or (.bin .and B D) (.bin .or s1.Q2 s2.Q2)) = some true :=
    (PreservableSystem.saks_constEval_eq_of_saeq
      (seqDeriv_isEqOnly_toSAEq SAKSConn.splittable sR.deriv sR.eqOnly)).symm
  have hsIntroT := seqTame_allowsEqStepT saksPreservable
    (.constAssignBwd true (.atom a) true true) rfl rfl rfl
  have hsHT := saks_seqTame_hcomp_atom_of_const a rfl hL rfl sL.eqOnly sR.eqOnly sL.tame sR.tame
  have hAC : (saksConstEval (.bin .and A C)).isSome = true := by
    dsimp only [saksConstEval]; rw [hcL1.2.2.1, hcL2.2.2.1]; rfl
  have hBD : (saksConstEval (.bin .and B D)).isSome = true := by
    dsimp only [saksConstEval]; rw [hcR1.2.2.1, hcR2.2.2.1]; rfl
  have hQ12L : (saksConstEval (.bin .or s1.Q1 s2.Q1)).isSome = true := by
    dsimp only [saksConstEval]; rw [hcL1.2.2.2.1, hcL2.2.2.2.1]; rfl
  have hQ12R : (saksConstEval (.bin .or s1.Q2 s2.Q2)).isSome = true := by
    dsimp only [saksConstEval]; rw [hcR1.2.2.2.1, hcR2.2.2.2.1]; rfl
  have hCutConcl : saksNaturalInterp.isInterp cutConcl = true :=
    (saks_interp_atom_iff_ce a (.bin .and A C) (.bin .and B D)).mpr (And.intro hAC hBD)
  have hQAtom : saksNaturalInterp.isInterp
      (.bin (.atom a) (.bin .or s1.Q1 s2.Q1) (.bin .or s1.Q2 s2.Q2)) = true :=
    (saks_interp_atom_iff_ce a _ _).mpr (And.intro hQ12L hQ12R)
  have hsDownT := seqTame_singleRule saksPreservable
    (.down (.atom a) .or (.bin .and A C) (.bin .or s1.Q1 s2.Q1)
      (.bin .and B D) (.bin .or s1.Q2 s2.Q2))
    rfl rfl (seqTame_end_interp hsHT)
    (saksPreservable.interp_nonAtom_bin .or _ _ rfl hCutConcl hQAtom)
  have hsTopT := seqTame_append saksPreservable (seqTame_append saksPreservable hsIntroT hsHT)
    hsDownT
  have hNegDownConcl : saksNaturalInterp.isInterp (.bin .or
      (.bin (.atom a) s1.Q1 s1.Q2) (.bin (.atom a) s2.Q1 s2.Q2)) = true :=
    saksPreservable.interp_nonAtom_bin .or _ _ rfl
      (seqTame_start_interp s1.tame_psi) (seqTame_start_interp s2.tame_psi)
  have hsNegDownT := seqTame_inCtx_nonAtom saksPreservable (.binR .or cutConcl .hole) rfl
    (seqTame_singleRule saksPreservable (.down (.atom a) .or s1.Q1 s2.Q1 s1.Q2 s2.Q2)
      rfl rfl hQAtom hNegDownConcl)
    (seqTame_end_interp hsTopT)
  have hsCombT := seqTame_inCtx_nonAtom saksPreservable (.binR .or cutConcl .hole) rfl
    (seqTame_append saksPreservable
      (seqTame_hcomp_nonAtom saksPreservable .or rfl s1.tame_psi s2.tame_psi) sZ.tame_psi)
    (seqTame_end_interp hsNegDownT)
  have hsInnerT := seqTame_append saksPreservable
    (seqTame_append saksPreservable hsTopT hsNegDownT) hsCombT
  have hProofHT := cred.htameH hK
  have hsInnerCtxT := seqTame_inCtx_nonAtom saksPreservable cred.H (cred.hNonAtomH hK) hsInnerT
    (seqTame_end_interp hProofHT)
  exact PSigma.mk pi
    (seqTame_append saksPreservable (seqTame_append saksPreservable hProofHT hsInnerCtxT)
      (cred.htameChi hK cutConcl hCutConcl))

private def saksElimSingleCutTame (ctx : SACtx Bool SAKSConn)
    (hctx : ctx.hasScopePred saksIsAtom = false)
    {B0 C0 : SAForm Bool SAKSConn} (alpha beta : SAKSConn) (A B C D : SAForm Bool SAKSConn)
    (ha : alpha = .and)
    (hp : B0 = ctx.fill (SARule.prem (cutSASystem SAKSConn.splittable).pol
      (SARule.up alpha beta A B C D)))
    (hc : C0 = ctx.fill (SARule.concl (cutSASystem SAKSConn.splittable).pol
      (SARule.up alpha beta A B C D)))
    (init' : SeqDeriv SAKSConn.splittable.toSASystem false (.const true) B0)
    (htInit : SeqTame SAKSConn.splittable.toSASystem false
      saksNaturalInterp.isInterp saksIsAtom init') :
    PSigma (fun pi : SeqDeriv SAKSConn.splittable.toSASystem false (.const true) C0 =>
      SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom pi) := by
  subst ha
  have htp : Ne SAKSConn.splittable.times SAKSConn.splittable.plus := fun h => by cases h
  cases beta with
  | or =>
      have hp' : B0 = ctx.fill (.bin .and (.bin .or A B) (.bin .and C D)) := hp
      have hc' : C0 = ctx.fill (.bin .or (.bin .and A C) (.bin .and B D)) := hc
      let init'' := init'.cast rfl hp'
      have htInit'' := seqTame_cast rfl hp' htInit
      let pi := (plusUpCutAdmissibilityTameSeq SAKSConn.splittable saksPreservable htp
        ctx A B C D init'' htInit'').cast rfl hc'.symm
      have htPi := seqTame_cast rfl hc'.symm
        (seqTame_plusUpCutAdmissibilityTameSeq saksPreservable htp ctx hctx A B C D init'' htInit'')
      exact PSigma.mk pi htPi
  | and =>
      have hp' : B0 = ctx.fill (.bin .and (.bin .and A B) (.bin .and C D)) := hp
      have hc' : C0 = ctx.fill (.bin .and (.bin .and A C) (.bin .and B D)) := hc
      let init'' := init'.cast rfl hp'
      have htInit'' := seqTame_cast rfl hp' htInit
      let pi := (cor3_12_tameCutAdmissibilitySeq SAKSConn.splittable saksPreservable htp
        ctx (fun h => by cases h) A B C D init'' htInit'').cast rfl hc'.symm
      have htPi := seqTame_cast rfl hc'.symm
        (seqTame_cor3_12_tameCutAdmissibilitySeq saksPreservable htp ctx hctx
          (fun h => by cases h) rfl A B C D init'' htInit'')
      exact PSigma.mk pi htPi
  | atom a =>
      have hp' : B0 = ctx.fill (.bin .and (.bin (.atom a) A B) (.bin (.atom a) C D)) := hp
      have hc' : C0 = ctx.fill (.bin (.atom a) (.bin .and A C) (.bin .and B D)) := hc
      let init'' := init'.cast rfl hp'
      have htInit'' := seqTame_cast rfl hp' htInit
      let res := saks_atomCut_tame_elim ctx hctx a A B C D init'' htInit''
      exact PSigma.mk (res.1.cast rfl hc'.symm) (seqTame_cast rfl hc'.symm res.2)

/-- **`Example 4.17` (Full Constructive Tame Cut Elimination for `SAKS`):**
Eliminates **all** cuts (`up .and .and`, `up .and .or`, and atomic `up .and (.atom a)`) from any
tame proof in `cutSASystem SAKSConn.splittable`, producing a tame cut-free `SAKS^\downarrow`
proof. -/
def saks_elimAllCuts_tame : {G : SAForm Bool SAKSConn} ->
    (phi : SeqDeriv (cutSASystem SAKSConn.splittable) false (.const true) G) ->
    SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp saksIsAtom phi ->
    PSigma (fun pi : SeqDeriv SAKSConn.splittable.toSASystem false (.const true) G =>
      SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom pi)
  | _, .base heq, ht =>
      PSigma.mk (.base heq)
        (seqTame_base_cutToSASystem (S := SAKSConn.splittable) (Ps := saksPreservable) ht)
  | _, .snoc init ctx rule hr hn hp hc heq, ht => by
      have hinv := seqTame_snoc_inv_ce ht
      have hinit := hinv.1
      have hC0 := hinv.2.1
      have hD0 := hinv.2.2.1
      have hscope := hinv.2.2.2
      let ih := saks_elimAllCuts_tame init hinit
      clear ht hinv
      cases rule with
      | down alpha beta P Q R0 T =>
          have hr' : SAKSConn.splittable.toSASystem.allows (.down alpha beta P Q R0 T) = true := hr
          exact PSigma.mk (.snoc ih.1 ctx (.down alpha beta P Q R0 T) hr' hn hp hc heq)
            (.snoc ih.2 hC0 hD0 hscope)
      | eq step =>
          have hr' : SAKSConn.splittable.toSASystem.allows (.eq step) = true := hr
          exact PSigma.mk (.snoc ih.1 ctx (.eq step) hr' hn hp hc heq)
            (.snoc ih.2 hC0 hD0 hscope)
      | up alpha beta A B C D =>
          have ha : alpha = .and := by
            dsimp only [cutSASystem, SASystem.allows] at hr
            exact decide_eq_true_iff.mp hr
          have hctx : ctx.hasScopePred saksIsAtom = false := by
            cases hsc : ctx.hasScopePred saksIsAtom
            . rfl
            . have hbad := hscope hsc; cases hbad
          let res := saksElimSingleCutTame ctx hctx alpha beta A B C D ha hp hc ih.1 ih.2
          exact PSigma.mk (appendPlusT res.1 heq) (seqTame_appendPlus saksPreservable res.2 heq)

private def saksAtom0Ce : SAForm Bool SAKSConn := .bin (.atom 0) (.const false) (.const true)

private def saksDualAtom0Ce : SAForm Bool SAKSConn := .bin (.atom 0) (.const true) (.const false)

private def saksId0CutCe :
    SeqDeriv (cutSASystem SAKSConn.splittable) false
      (.const true) (.bin .or saksAtom0Ce saksDualAtom0Ce) :=
  let sTop : SeqDeriv (cutSASystem SAKSConn.splittable) false
      (.const true) (.bin (.atom 0) (.const true) (.const true)) :=
    SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
      (.constAssignBwd true (.atom 0) true true) rfl false rfl
  let sPre : SAPlusDeriv SAKSConn.eqSpec .or false
      (.bin (.atom 0) (.const true) (.const true))
      (.bin (.atom 0) (.bin .or (.const false) (.const true))
        (.bin .or (.const true) (.const false))) :=
    .binCong (.atom 0)
      (.symm (.constAssign (sp := SAKSConn.eqSpec) (plus := .or) (zero := false)
        false true true rfl))
      (.symm (.constAssign (sp := SAKSConn.eqSpec) (plus := .or) (zero := false)
        true false true rfl))
  let sDown := SeqDeriv.singleRule (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.down (.atom 0) .or (.const false) (.const true) (.const true) (.const false))
    (cutSASystem_allows_down SAKSConn.splittable (.atom 0) _ _ _ _) rfl
  (sTop.appendPlus sPre).append sDown

/-- Concrete `Example 4.17` `SAKS` proof using an explicit atomic cut `up .and (.atom 0)` that
eliminates cleanly into a tame proof in `SAKS^\downarrow`. -/
def ex4_17_saks_atom_cut_witness :
    SeqDeriv (cutSASystem SAKSConn.splittable) false
      (.const true) (.bin .or saksAtom0Ce saksDualAtom0Ce) :=
  let ctxL : SACtx Bool SAKSConn := .binL .or .hole saksDualAtom0Ce
  let sUnitL := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitIntroL .and true saksAtom0Ce) rfl false rfl).inCtx ctxL
  let sTAtom := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.constAssignBwd true (.atom 0) true true) rfl false rfl).inCtx
    (ctxL.comp (.binL .and .hole saksAtom0Ce))
  let sCut := (SeqDeriv.singleRule (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.up .and (.atom 0) (.const true) (.const true) (.const false) (.const true))
    (cutSASystem_allows_cut SAKSConn.splittable (.atom 0) _ _ _ _) rfl).inCtx ctxL
  let sAndF := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitElimL .and true (.const false)) rfl false rfl).inCtx
    (ctxL.comp (.binL (.atom 0) .hole (.bin .and (.const true) (.const true))))
  let sAndT := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitElimR .and true (.const true)) rfl false rfl).inCtx
    (ctxL.comp (.binR (.atom 0) (.const false) .hole))
  (((saksId0CutCe.append sUnitL).append sTAtom).append sCut).append (sAndF.append sAndT)

private theorem saks_interp_or_true_false :
    saksNaturalInterp.isInterp (.bin (.atom 0)
      (.bin .or (.const false) (.const true))
      (.bin .or (.const true) (.const false))) = true :=
  (saks_interp_atom_iff_ce 0 _ _).mpr
    (And.intro (by rw [saks_constEval_or_eq]; rfl) (by rw [saks_constEval_or_eq]; rfl))

private theorem saks_interp_and_tt_tf :
    saksNaturalInterp.isInterp (.bin (.atom 0)
      (.bin .and (.const true) (.const false))
      (.bin .and (.const true) (.const true))) = true :=
  (saks_interp_atom_iff_ce 0 _ _).mpr
    (And.intro (by rw [saks_constEval_and_eq]; rfl) (by rw [saks_constEval_and_eq]; rfl))

private theorem saks_interp_and_f_tt :
    saksNaturalInterp.isInterp (.bin (.atom 0)
      (.const false)
      (.bin .and (.const true) (.const true))) = true :=
  (saks_interp_atom_iff_ce 0 _ _).mpr
    (And.intro rfl (by rw [saks_constEval_and_eq]; rfl))

private theorem saks_interp_bin_nonAtom {c : SAKSConn} (hc : saksIsAtom c = false)
    {A B : SAForm Bool SAKSConn}
    (hA : saksNaturalInterp.isInterp A = true)
    (hB : saksNaturalInterp.isInterp B = true) :
    saksNaturalInterp.isInterp (.bin c A B) = true :=
  saksPreservable.interp_nonAtom_bin c A B hc hA hB

private theorem seqTame_cut_append {A B C : SAForm Bool SAKSConn}
    {s1 : SeqDeriv (cutSASystem SAKSConn.splittable) false A B}
    {s2 : SeqDeriv (cutSASystem SAKSConn.splittable) false B C}
    (ht1 : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp saksIsAtom s1)
    (ht2 : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp saksIsAtom s2) :
    SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp saksIsAtom
      (s1.append s2) :=
  match s2, ht2 with
  | .base heq, .base _ _ hEnd =>
      match s1, ht1 with
      | .base _, .base heq1 hA1 _ => .base (.trans heq1 heq) hA1 hEnd
      | .snoc _ _ _ _ _ _ _ _, .snoc hinit hC _ hs => .snoc hinit hC hEnd hs
  | .snoc _ _ _ _ _ _ _ _, .snoc hinit2 hC2 hD2 hs2 =>
      .snoc (seqTame_cut_append ht1 hinit2) hC2 hD2 hs2

/-- Certification that `ex4_17_saks_atom_cut_witness` (which uses an explicit atomic cut
`up .and (.atom 0)`) is tame in `cutSASystem SAKSConn.splittable`. -/
theorem ex4_17_atomCut_witness_isTame :
    SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp saksIsAtom
      ex4_17_saks_atom_cut_witness := by
  let ctxL : SACtx Bool SAKSConn := .binL .or .hole saksDualAtom0Ce
  have hs0 : saksNaturalInterp.isInterp saksAtom0Ce = true := rfl
  have hsd : saksNaturalInterp.isInterp saksDualAtom0Ce = true := rfl
  have hEndId : saksNaturalInterp.isInterp (.bin .or saksAtom0Ce saksDualAtom0Ce) = true :=
    saks_interp_bin_nonAtom rfl hs0 hsd
  have hUnitEnd : saksNaturalInterp.isInterp
      (.bin .or (.bin .and (.const true) saksAtom0Ce) saksDualAtom0Ce) = true :=
    saks_interp_bin_nonAtom rfl (saks_interp_bin_nonAtom rfl rfl hs0) hsd
  have hTAtomEnd : saksNaturalInterp.isInterp
      (.bin .or (.bin .and (.bin (.atom 0) (.const true) (.const true)) saksAtom0Ce)
        saksDualAtom0Ce) = true :=
    saks_interp_bin_nonAtom rfl (saks_interp_bin_nonAtom rfl rfl hs0) hsd
  have hCutEnd : saksNaturalInterp.isInterp
      (.bin .or (.bin (.atom 0) (.bin .and (.const true) (.const false))
        (.bin .and (.const true) (.const true))) saksDualAtom0Ce) = true :=
    saks_interp_bin_nonAtom rfl saks_interp_and_tt_tf hsd
  have hAndFEnd : saksNaturalInterp.isInterp
      (.bin .or (.bin (.atom 0) (.const false) (.bin .and (.const true) (.const true)))
        saksDualAtom0Ce) = true :=
    saks_interp_bin_nonAtom rfl saks_interp_and_f_tt hsd
  have hid : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp saksIsAtom
      saksId0CutCe := by
    let sTop : SeqDeriv (cutSASystem SAKSConn.splittable) false
        (.const true) (.bin (.atom 0) (.const true) (.const true)) :=
      SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
        (.constAssignBwd true (.atom 0) true true) rfl false rfl
    let sPre : SAPlusDeriv SAKSConn.eqSpec .or false
        (.bin (.atom 0) (.const true) (.const true))
        (.bin (.atom 0) (.bin .or (.const false) (.const true))
          (.bin .or (.const true) (.const false))) :=
      .binCong (.atom 0)
        (.symm (.constAssign (sp := SAKSConn.eqSpec) (plus := .or) (zero := false)
          false true true rfl))
        (.symm (.constAssign (sp := SAKSConn.eqSpec) (plus := .or) (zero := false)
          true false true rfl))
    have hTopPre : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp
        saksIsAtom (sTop.appendPlus sPre) := by
      dsimp only [sTop, SeqDeriv.ofEqStep, SeqDeriv.singleRule, SeqDeriv.appendPlus]
      exact .snoc (.base (.refl _) rfl rfl) rfl saks_interp_or_true_false (fun _ => rfl)
    have hDown : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp
        saksIsAtom (SeqDeriv.singleRule (sys := cutSASystem SAKSConn.splittable) (zero := false)
          (.down (.atom 0) .or (.const false) (.const true) (.const true) (.const false))
          (cutSASystem_allows_down SAKSConn.splittable (.atom 0) _ _ _ _) rfl) := by
      unfold SeqDeriv.singleRule
      exact .snoc (.base (.refl _) saks_interp_or_true_false saks_interp_or_true_false)
        hEndId hEndId (fun h => by cases h)
    exact seqTame_cut_append hTopPre hDown
  have hUnitL : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp
      saksIsAtom ((SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
        (.unitIntroL .and true saksAtom0Ce) rfl false rfl).inCtx ctxL) := by
    unfold SeqDeriv.inCtx SeqDeriv.ofEqStep SeqDeriv.singleRule
    apply SeqTame.snoc
    . unfold SeqDeriv.inCtx; apply SeqTame.base; exact hEndId; exact hEndId
    . exact hUnitEnd
    . exact hUnitEnd
    . intro _; rfl
  have hTAtom : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp
      saksIsAtom ((SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
        (.constAssignBwd true (.atom 0) true true) rfl false rfl).inCtx
        (ctxL.comp (.binL .and .hole saksAtom0Ce))) := by
    unfold SeqDeriv.inCtx SeqDeriv.ofEqStep SeqDeriv.singleRule
    apply SeqTame.snoc
    . unfold SeqDeriv.inCtx; apply SeqTame.base; exact hUnitEnd; exact hUnitEnd
    . exact hTAtomEnd
    . exact hTAtomEnd
    . intro _; rfl
  have hCut : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp
      saksIsAtom ((SeqDeriv.singleRule (sys := cutSASystem SAKSConn.splittable) (zero := false)
        (.up .and (.atom 0) (.const true) (.const true) (.const false) (.const true))
        (cutSASystem_allows_cut SAKSConn.splittable (.atom 0) _ _ _ _) rfl).inCtx ctxL) := by
    unfold SeqDeriv.inCtx SeqDeriv.singleRule
    apply SeqTame.snoc
    . unfold SeqDeriv.inCtx; apply SeqTame.base; exact hTAtomEnd; exact hTAtomEnd
    . exact hCutEnd
    . exact hCutEnd
    . intro h; cases h
  have hAndF : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp
      saksIsAtom ((SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
        (.unitElimL .and true (.const false)) rfl false rfl).inCtx
        (ctxL.comp (.binL (.atom 0) .hole (.bin .and (.const true) (.const true))))) := by
    unfold SeqDeriv.inCtx SeqDeriv.ofEqStep SeqDeriv.singleRule
    apply SeqTame.snoc
    . unfold SeqDeriv.inCtx; apply SeqTame.base; exact hCutEnd; exact hCutEnd
    . exact hAndFEnd
    . exact hAndFEnd
    . intro _; rfl
  have hAndT : SeqTame (cutSASystem SAKSConn.splittable) false saksNaturalInterp.isInterp
      saksIsAtom ((SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
        (.unitElimR .and true (.const true)) rfl false rfl).inCtx
        (ctxL.comp (.binR (.atom 0) (.const false) .hole))) := by
    unfold SeqDeriv.inCtx SeqDeriv.ofEqStep SeqDeriv.singleRule
    apply SeqTame.snoc
    . unfold SeqDeriv.inCtx; apply SeqTame.base; exact hAndFEnd; exact hAndFEnd
    . exact hEndId
    . exact hEndId
    . intro _; rfl
  exact seqTame_cut_append
    (seqTame_cut_append (seqTame_cut_append (seqTame_cut_append hid hUnitL) hTAtom) hCut)
    (seqTame_cut_append hAndF hAndT)

/-- **`Example 4.17` Concrete Tame Atomic-Cut Eliminated Witness:** eliminating the atomic cut
`up .and (.atom 0)` from `ex4_17_saks_atom_cut_witness` produces a verified tame cut-free proof
of `a_0 \/ \bar a_0` in `SAKS^\downarrow`. -/
def ex4_17_saks_atomCut_tame_witness :
    PSigma (fun pi : SeqDeriv SAKSConn.splittable.toSASystem false (.const true)
        (.bin .or (.bin (.atom 0) (.const false) (.const true))
          (.bin (.atom 0) (.const true) (.const false))) =>
      SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom pi) :=
  saks_elimAllCuts_tame ex4_17_saks_atom_cut_witness ex4_17_atomCut_witness_isTame

/-- **`Example 4.17` Negative Control (`[ATG17-E4]`):** applying a non-equality `down .and .or`
join (as used by untamed `joinTimesPlus`) inside an atomic context `.binL (.atom 0) .hole _`
destroys tameness (`SeqTame ... -> False`), proving that atomic-cut elimination requires replacing
`down /\` on `1`-constant branches by pure equalities as in `saksJoinTimesPlusEqT`. -/
theorem ex4_17_naive_joinTimesPlus_nontame_nc :
    let r : SARule Bool SAKSConn :=
      .down .and .or (.const true) (.const false) (.const true) (.const false)
    let ctx : SACtx Bool SAKSConn := .binL (.atom 0) .hole (.const true)
    let d : SeqDeriv SAKSConn.splittable.toSASystem false
        (ctx.fill (r.prem SAKSConn.polarity)) (ctx.fill (r.concl SAKSConn.polarity)) :=
      .snoc (.base (.refl _)) ctx r rfl rfl rfl rfl (.refl _)
    SeqInterp SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp d /\
    (SeqTame SAKSConn.splittable.toSASystem false saksNaturalInterp.isInterp saksIsAtom d ->
      False) := by
  refine And.intro (.snoc (.base (.refl _) (by decide) (by decide)) (by decide) (by decide)) ?_
  intro ht
  cases ht with
  | snoc _ _ _ hscope =>
      have hbad := hscope rfl
      cases hbad

end PNP.AlerTubellaG17
