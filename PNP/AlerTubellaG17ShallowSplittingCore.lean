/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlerTubellaG17SubatomicSyntaxCore

/-!
# Subatomic Proof Systems: Lemma 3.4 and Shallow Splitting (`Thm. 3.7`)

This module formalizes Section 3.1 (Lemma 3.4 and Theorem 3.7: Shallow Splitting) of
Andrea Aler Tubella and Alessio Guglielmi, *"Subatomic Proof Systems: Splittable Systems"*,
*ACM Transactions on Computational Logic* 19(1), Article 4 (2018), `doi:10.1145/3173544`
(`arXiv:1703.10258v2`), directly over `PNP.AlerTubellaG17SubatomicSyntaxCore` with zero
external imports and zero `Classical.choice`.

## Main Components

1. **Plus-Sum Decomposition and Lower Bounds:**
   - `saPlusDerivSplitPlusTwo` locates a non-`plus` compound summand `(A alpha B)` inside a
     binary `+`-sum `X1 + X2 =_+ (A alpha B) + C`.
   - `proofNonPlusPlusLenPos` proves `1 <= |phi|_+'` for every sequential proof of `(A alpha B) + C`
     when `alpha != plus` (`[ATG17-E2]`).
2. **Lemma 3.4 (`dualUnitSeqDeriv`, `dualUnitDeriv`):**
   - Converts any proof of `u + C` into a derivation from `negU u` to `C`.
3. **Weak-Aware Down-Rule Helpers (`[ATG17-E1]`):**
   - `downStrongOrWeakJoin`, `downRightMatchJoin`, and `unit1StrongDownJoin` handle both strong
     and non-self-dual weak connectives by commuting `+` summands prior to applying `down`.
4. **Shallow Splitting (`thm3_7_shallowSplittingSeq`, `thm3_7_shallowSplitting`):**
   - Constructive proof of Theorem 3.7 covering all cases `(1)-(15)`, including `[ATG17-E1]`
     (non-self-dual weak connectives in Cases `(7)-(11)`) and `[ATG17-E2]` (`|phi|_+ >= 1`
     and `u_alpha` in Cases `(13)-(15)`), plus explicit `SAKS` and `SABVU` witnesses and
     negative controls.
-/

set_option autoImplicit false

namespace PNP.AlerTubellaG17

/-! ## Section 1: Plus-Sum Splitting and Non-`plus` Lower Bound -/

/-- Convenience wrapper casting both endpoints of a `SeqDeriv`. -/
def SeqDeriv.cast {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A1 A2 B1 B2 : SAForm U R}
    (h1 : A1 = A2) (h2 : B1 = B2) (s : SeqDeriv sys zero A1 B1) :
    SeqDeriv sys zero A2 B2 := by
  subst h1; subst h2; exact s

/-- Casting a `SeqDeriv` preserves `plusLen` identically. -/
@[simp] theorem SeqDeriv.plusLen_cast {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A1 A2 B1 B2 : SAForm U R}
    (h1 : A1 = A2) (h2 : B1 = B2) (s : SeqDeriv sys zero A1 B1) :
    (s.cast h1 h2).plusLen = s.plusLen := by
  subst h1; subst h2; rfl

private def nonPlusRelRefl {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U}
    (e : NonPlusElem U R plus) : NonPlusRel sp plus zero e e :=
  match he : e.1 with
  | .const u => absurd he (e.2.1 u)
  | .bin r A B =>
      SameNonPlusRoot.mk r A B A B
        (fun hr => e.2.2 A B (he.trans (congrArg (fun k => SAForm.bin k A B) hr)))
        he he (.refl A) (.refl B)

private def saPlusDerivToPerm {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U} {A B : SAForm U R}
    (d : SAPlusDeriv sp plus zero A B) :
    ListPermData (NonPlusRel sp plus zero) (nonPlusElems plus A) (nonPlusElems plus B) :=
  match d with
  | .refl A => ListPermData.reflOf nonPlusRelRefl (nonPlusElems plus A)
  | .symm d1 => listPermData_symm (fun h => h.symm) (saPlusDerivToPerm d1)
  | .trans d1 d2 => .trans (saPlusDerivToPerm d1) (saPlusDerivToPerm d2)
  | .binCong r (A1 := A1) (A2 := A2) (B1 := B1) (B2 := B2) d1 d2 =>
      if h : r = plus then
        let p1 := saPlusDerivToPerm d1
        let p2 := saPlusDerivToPerm d2
        by
          dsimp only [nonPlusElems]
          simp only [h, dite_true]
          exact listPermData_append_of_refl nonPlusRelRefl p1 p2
      else
        let hNe : Ne r plus := h
        by
          dsimp only [nonPlusElems]
          simp only [hNe, dite_false]
          exact .skip (SameNonPlusRoot.mk r A1 B1 A2 B2 hNe rfl rfl d1 d2) .nil
  | .assoc _ A B C => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.append_assoc]
      exact ListPermData.reflOf nonPlusRelRefl _
  | .comm _ A B => by
      dsimp only [nonPlusElems]
      simp only [dite_true]
      exact listPermData_append_comm nonPlusRelRefl _ _
  | .unitR _ A => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.append_nil]
      exact ListPermData.reflOf nonPlusRelRefl _
  | .unitL _ A => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.nil_append]
      exact ListPermData.reflOf nonPlusRelRefl _
  | .constAssign _ _ _ _ => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.nil_append]
      exact .nil

/-- Witness showing which half of `L1 ++ L2 = pre ++ m :: post` contains `m`. -/
inductive ListSplitElem {T : Type} (L1 L2 pre post : List T) (m : T) : Type where
  | inLeft (pre1 post1 : List T)
      (hL1 : L1 = pre1 ++ m :: post1)
      (hpre : pre = pre1)
      (hpost : post = post1 ++ L2)
  | inRight (pre2 post2 : List T)
      (hL2 : L2 = pre2 ++ m :: post2)
      (hpre : pre = L1 ++ pre2)
      (hpost : post = post2)

/-- Locate `m` inside `L1 ++ L2` given `L1 ++ L2 = pre ++ m :: post`. -/
def listSplitElem {T : Type} :
    (L1 L2 pre post : List T) -> (m : T) ->
    L1 ++ L2 = pre ++ m :: post -> ListSplitElem L1 L2 pre post m
  | [], L2, pre, post, m, hEq => .inRight pre post hEq rfl rfl
  | x :: L1', L2, [], post, m, hEq => by
      dsimp only [List.cons_append, List.nil_append] at hEq
      injection hEq with hx htl
      subst hx
      exact .inLeft [] L1' rfl rfl htl.symm
  | x :: L1', L2, y :: pre', post, m, hEq => by
      dsimp only [List.cons_append] at hEq
      injection hEq with hxy htl
      subst hxy
      cases listSplitElem L1' L2 pre' post m htl with
      | inLeft pre1 post1 hL1 hpre hpost =>
          exact .inLeft (x :: pre1) post1 (by rw [hL1]; rfl) (by rw [hpre]) hpost
      | inRight pre2 post2 hL2 hpre hpost =>
          exact .inRight pre2 post2 hL2 (by rw [hpre]; rfl) hpost

/-- Return type of `saPlusDerivSplitPlusTwo`. -/
inductive SplitPlusTwoResult {U R : Type} (sp : EqSpec U R) (plus : R) (zero : U)
    (X1 X2 : SAForm U R) (alpha : R) (A B C : SAForm U R) : Type where
  | inLeft (X1' : SAForm U R)
      (dX : SAPlusDeriv sp plus zero X1 (.bin plus (.bin alpha A B) X1'))
      (dC : SAPlusDeriv sp plus zero (.bin plus X1' X2) C)
  | inRight (X2' : SAForm U R)
      (dX : SAPlusDeriv sp plus zero X2 (.bin plus (.bin alpha A B) X2'))
      (dC : SAPlusDeriv sp plus zero (.bin plus X1 X2') C)

private def finishSplitHalf {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    (hass : sp.isAssoc plus = true) (hcom : sp.isComm plus = true)
    (hu : sp.unitOf plus = some zero)
    {X : SAForm U R} {alpha : R} {hne : Ne alpha plus} {A B : SAForm U R}
    {matched : NonPlusElem U R plus}
    (hrel : NonPlusRel sp plus zero (mkNonPlusElem plus alpha A B hne) matched)
    {preX postX : List (NonPlusElem U R plus)}
    (hLX : nonPlusElems plus X = preX ++ matched :: postX) :
    SAPlusDeriv sp plus zero X
      (.bin plus (.bin alpha A B)
        (.bin plus (sumPlus plus zero ((preX ++ postX).map Subtype.val))
          (plusConstPart plus zero X))) :=
  let restX := preX ++ postX
  let dXPerm : ListPermData (NonPlusRel sp plus zero) (nonPlusElems plus X) (matched :: restX) := by
    rw [hLX]
    exact listPermData_symm (fun h => h.symm)
      (listPermData_cons_append nonPlusRelRefl matched preX postX)
  let dXSum : SAPlusDeriv sp plus zero
      (sumPlus plus zero (nonPlusSummands plus X))
      (.bin plus matched.1 (sumPlus plus zero (restX.map Subtype.val))) := by
    rw [<- map_val_nonPlusElems plus X]
    exact sumPlus_of_nonPlusPerm hass hcom dXPerm
  .trans (saPlusDeriv_reassemble hass hcom hu X)
    (.trans (.binCong plus (.trans dXSum (.binCong plus hrel.symm.toPlusDeriv (.refl _))) (.refl _))
      (.assoc hass (.bin alpha A B) _ _))

/-- Split a `+`-sum `(X1 + X2) =_+ (A alpha B) + C` (`alpha != plus`) constructively into
whichever summand (`X1` or `X2`) matches `(A alpha B)`. -/
def saPlusDerivSplitPlusTwo {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    (hass : sp.isAssoc plus = true) (hcom : sp.isComm plus = true)
    (hu : sp.unitOf plus = some zero)
    {X1 X2 : SAForm U R} {alpha : R} (ha : Ne alpha plus) {A B C : SAForm U R}
    (d : SAPlusDeriv sp plus zero (.bin plus X1 X2) (.bin plus (.bin alpha A B) C)) :
    SplitPlusTwoResult sp plus zero X1 X2 alpha A B C := by
  have pc0 := saPlusDeriv_to_constPart d
  have pc : SAPlusDeriv sp plus zero
      (.bin plus (plusConstPart plus zero X1) (plusConstPart plus zero X2))
      (plusConstPart plus zero C) := by
    dsimp only [plusConstPart] at pc0
    simp only [ite_true, ha, ite_false] at pc0
    exact .trans pc0 (.unitL hu _)
  let p0 := saPlusDerivToPerm d.symm
  let eA := mkNonPlusElem plus alpha A B ha
  let p : ListPermData (NonPlusRel sp plus zero)
      (eA :: nonPlusElems plus C) (nonPlusElems plus X1 ++ nonPlusElems plus X2) := by
    dsimp only [nonPlusElems] at p0
    simp only [dite_true, ha, dite_false] at p0
    exact p0
  cases listPermData_extractAt nonPlusRelRefl (fun h1 h2 => h1.trans h2)
      p [] eA (nonPlusElems plus C) rfl with
  | mk pre matched post hEq hrel hperm =>
      cases listSplitElem (nonPlusElems plus X1) (nonPlusElems plus X2) pre post matched hEq with
      | inLeft pre1 post1 hL1 hpre hpost =>
          let rest1 := pre1 ++ post1
          let X1' : SAForm U R := .bin plus
            (sumPlus plus zero (rest1.map Subtype.val)) (plusConstPart plus zero X1)
          have dX := finishSplitHalf hass hcom hu hrel hL1
          have dCPerm : ListPermData (NonPlusRel sp plus zero)
              (rest1 ++ nonPlusElems plus X2) (nonPlusElems plus C) := by
            have hpp : pre ++ post = rest1 ++ nonPlusElems plus X2 := by
              rw [hpre, hpost, List.append_assoc]
            rw [<- hpp]
            exact listPermData_symm (fun h => h.symm) hperm
          have dCSum : SAPlusDeriv sp plus zero
              (sumPlus plus zero (rest1.map Subtype.val ++ nonPlusSummands plus X2))
              (sumPlus plus zero (nonPlusSummands plus C)) := by
            rw [<- map_val_nonPlusElems plus X2, <- map_val_nonPlusElems plus C,
              <- List.map_append]
            exact sumPlus_of_nonPlusPerm hass hcom dCPerm
          have dSumJoin : SAPlusDeriv sp plus zero
              (.bin plus (sumPlus plus zero (rest1.map Subtype.val))
                (sumPlus plus zero (nonPlusSummands plus X2)))
              (sumPlus plus zero (nonPlusSummands plus C)) :=
            .trans (.symm (sumPlus_append hass hu _ _)) dCSum
          have dC : SAPlusDeriv sp plus zero (.bin plus X1' X2) C :=
            .trans (.binCong plus (.refl X1') (saPlusDeriv_reassemble hass hcom hu X2))
              (.trans (SAPlusDeriv.fourSwap hass hcom _ _ _ _)
                (.trans (.binCong plus dSumJoin pc) (.symm (saPlusDeriv_reassemble hass hcom hu C))))
          exact .inLeft X1' dX dC
      | inRight pre2 post2 hL2 hpre hpost =>
          let rest2 := pre2 ++ post2
          let X2' : SAForm U R := .bin plus
            (sumPlus plus zero (rest2.map Subtype.val)) (plusConstPart plus zero X2)
          have dX := finishSplitHalf hass hcom hu hrel hL2
          have dCPerm : ListPermData (NonPlusRel sp plus zero)
              (nonPlusElems plus X1 ++ rest2) (nonPlusElems plus C) := by
            have hpp : pre ++ post = nonPlusElems plus X1 ++ rest2 := by
              rw [hpre, hpost, List.append_assoc]
            rw [<- hpp]
            exact listPermData_symm (fun h => h.symm) hperm
          have dCSum : SAPlusDeriv sp plus zero
              (sumPlus plus zero (nonPlusSummands plus X1 ++ rest2.map Subtype.val))
              (sumPlus plus zero (nonPlusSummands plus C)) := by
            rw [<- map_val_nonPlusElems plus X1, <- map_val_nonPlusElems plus C,
              <- List.map_append]
            exact sumPlus_of_nonPlusPerm hass hcom dCPerm
          have dSumJoin : SAPlusDeriv sp plus zero
              (.bin plus (sumPlus plus zero (nonPlusSummands plus X1))
                (sumPlus plus zero (rest2.map Subtype.val)))
              (sumPlus plus zero (nonPlusSummands plus C)) :=
            .trans (.symm (sumPlus_append hass hu _ _)) dCSum
          have dC : SAPlusDeriv sp plus zero (.bin plus X1 X2') C :=
            .trans (.binCong plus (saPlusDeriv_reassemble hass hcom hu X1) (.refl X2'))
              (.trans (SAPlusDeriv.fourSwap hass hcom _ _ _ _)
                (.trans (.binCong plus dSumJoin pc) (.symm (saPlusDeriv_reassemble hass hcom hu C))))
          exact .inRight X2' dX dC

/-- Cancel a leading constant `const z` from `(const z + Cout) =_+ (A alpha B) + C` (`alpha !=
plus`), extracting `(A alpha B)` inside `Cout`. -/
def saPlusDerivConstPlusCancel {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    (hass : sp.isAssoc plus = true) (hcom : sp.isComm plus = true)
    (hu : sp.unitOf plus = some zero)
    (z : U) {Cout : SAForm U R} {alpha : R} (ha : Ne alpha plus) {A B C : SAForm U R}
    (d : SAPlusDeriv sp plus zero (.bin plus (.const z) Cout) (.bin plus (.bin alpha A B) C)) :
    PSigma (fun Cout' =>
      Prod (SAPlusDeriv sp plus zero Cout (.bin plus (.bin alpha A B) Cout'))
           (SAPlusDeriv sp plus zero (.bin plus (.const z) Cout') C)) :=
  match saPlusDerivSplitPlusTwo hass hcom hu ha d with
  | .inLeft _ dZ _ => False.elim (saPlusDeriv_const_ne_bin_sum z ha A B _ dZ)
  | .inRight Cout' dCout dC => PSigma.mk Cout' (Prod.mk dCout dC)

/-- `[ATG17-E2]` Lower bound: every sequential proof of `(A alpha B) + C` with `alpha != plus`
contains at least one non-`=+` rule step (`1 <= phi.plusLen`). -/
theorem proofNonPlusPlusLenPos {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {alpha : R} (hne : Ne alpha S.plus) (A B C : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C)) :
    1 <= phi.plusLen := by
  cases phi with
  | base heq => exact False.elim (saPlusDeriv_const_ne_bin_sum S.unit1 hne A B C heq)
  | snoc init _ _ _ _ _ _ _ =>
      dsimp only [SeqDeriv.plusLen]
      exact Nat.succ_le_succ (Nat.zero_le init.plusLen)

/-! ## Section 2: Lemma 3.4 and Weak-Aware Commutation Helpers (`[ATG17-E1]`) -/

private theorem allowsEq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {step : SAEqStep U R} (h : step.isValid S.eqSpec = true) :
    S.toSASystem.allows (.eq step) = true := h

private def allowsEqStep {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    SeqDeriv S.toSASystem S.unit0 step.prem step.concl :=
  SeqDeriv.ofEqStep step (allowsEq S h) (step.isPlusStep S.toSASystem.plus S.unit0) rfl

private theorem plusLen_allowsEqStep_le {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    (allowsEqStep S step h).plusLen <= 1 := by
  dsimp only [allowsEqStep]
  rw [SeqDeriv.plusLen_ofEqStep]
  cases step.isPlusStep S.toSASystem.plus S.unit0
  . exact Nat.le_refl 1
  . exact Nat.zero_le 1

private theorem plusLen_allowsEqStep_of_nonPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true)
    (hp : step.isPlusStep S.toSASystem.plus S.unit0 = false) :
    (allowsEqStep S step h).plusLen = 1 := by
  dsimp only [allowsEqStep]
  rw [SeqDeriv.plusLen_ofEqStep, hp]
  rfl

private def appendPlusS {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    SeqDeriv S.toSASystem S.unit0 A C :=
  s.appendPlus h

@[simp] private theorem plusLen_appendPlusS {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    (appendPlusS s h).plusLen = s.plusLen := by
  dsimp only [appendPlusS]
  exact SeqDeriv.plusLen_appendPlus s h

private def prependPlusS {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B)
    (s : SeqDeriv S.toSASystem S.unit0 B C) :
    SeqDeriv S.toSASystem S.unit0 A C :=
  SeqDeriv.prependPlus h s

@[simp] private theorem plusLen_prependPlusS {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B)
    (s : SeqDeriv S.toSASystem S.unit0 B C) :
    (prependPlusS h s).plusLen = s.plusLen := by
  dsimp only [prependPlusS]
  exact SeqDeriv.plusLen_prependPlus h s

private def baseS {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {A B : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B) :
    SeqDeriv S.toSASystem S.unit0 A B :=
  SeqDeriv.base h

@[simp] private theorem plusLen_baseS {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {A B : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B) :
    (baseS S h).plusLen = 0 := rfl

/-- **Lemma 3.4 (Dual Unit Rule, Sequential):** From any proof `phi : |- u + C`, constructively
build a derivation `negU u -> C`. -/
def dualUnitSeqDeriv {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (u : U) (C : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.const u) C)) :
    SeqDeriv S.toSASystem S.unit0 (.const (S.negU u)) C :=
  let zero := S.unit0
  let pU : SAForm U R := .bin S.plus (.const (S.negU u)) (.const zero)
  let s0 : SAPlusDeriv S.eqSpec S.plus zero (.const (S.negU u)) pU :=
    .symm (.unitR S.unit0_of_plus (.const (S.negU u)))
  let s1 : SeqDeriv S.toSASystem zero pU (.bin S.times pU (.const S.unit1)) :=
    allowsEqStep S (.unitIntroR S.times S.unit1 pU) (beq_iff_eq.mpr S.unit1_of_times)
  let s2 : SeqDeriv S.toSASystem zero
      (.bin S.times pU (.const S.unit1)) (.bin S.times pU (.bin S.plus (.const u) C)) :=
    phi.inCtx (.binR S.times pU .hole)
  let s3 : SeqDeriv S.toSASystem zero
      (.bin S.times pU (.bin S.plus (.const u) C))
      (.bin S.plus (.bin S.times (.const (S.negU u)) (.const u))
        (.bin S.plus (.const zero) C)) :=
    (SeqDeriv.singleRule (.down S.times S.plus (.const (S.negU u)) (.const zero) (.const u) C)
      (S.allows_down _ _ _ _ _) rfl).cast rfl
      (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [S.weakOf_times])
  let s4 : SeqDeriv S.toSASystem zero
      (.bin S.plus (.bin S.times (.const (S.negU u)) (.const u)) (.bin S.plus (.const zero) C))
      (.bin S.plus (.const zero) (.bin S.plus (.const zero) C)) :=
    (allowsEqStep S (.constAssignFwd (S.negU u) S.times u zero)
      (S.const_comp_times u)).inCtx (.binL S.plus .hole (.bin S.plus (.const zero) C))
  let s5 : SAPlusDeriv S.eqSpec S.plus zero
      (.bin S.plus (.const zero) (.bin S.plus (.const zero) C)) C :=
    .trans (.unitL S.unit0_of_plus (.bin S.plus (.const zero) C)) (.unitL S.unit0_of_plus C)
  appendPlusS (((prependPlusS s0 s1).append s2).append (s3.append s4)) s5

/-- Upper bound on the `+`-length of `dualUnitSeqDeriv`. -/
theorem plusLen_dualUnitSeqDeriv_le {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (u : U) (C : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.const u) C)) :
    (dualUnitSeqDeriv S u C phi).plusLen <= phi.plusLen + 3 := by
  dsimp only [dualUnitSeqDeriv]
  rw [plusLen_appendPlusS, SeqDeriv.plusLen_append, SeqDeriv.plusLen_append,
    plusLen_prependPlusS, SeqDeriv.plusLen_inCtx, SeqDeriv.plusLen_append,
    SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule, SeqDeriv.plusLen_inCtx]
  have hle1 := plusLen_allowsEqStep_le S
    (.unitIntroR S.times S.unit1 (.bin S.plus (.const (S.negU u)) (.const S.unit0)))
    (beq_iff_eq.mpr S.unit1_of_times)
  have hle2 := plusLen_allowsEqStep_le S
    (.constAssignFwd (S.negU u) S.times u S.unit0) (S.const_comp_times u)
  have h1 := Nat.add_le_add_right hle1 phi.plusLen
  have h2 := Nat.add_le_add h1 (Nat.add_le_add_left hle2 1)
  have heq : 1 + phi.plusLen + (1 + 1) = phi.plusLen + 3 := by
    rw [Nat.add_comm 1 phi.plusLen, Nat.add_assoc]
  rw [heq] at h2
  exact h2

/-- **Lemma 3.4 (Dual Unit Rule, Open Deduction):** From any open-deduction proof `phi : |- u + C`,
constructively build an open-deduction derivation `negU u -> C`. -/
def dualUnitDeriv {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (u : U) (C : SAForm U R)
    (phi : SAProof S.toSASystem (.bin S.plus (.const u) C)) :
    SADeriv S.toSASystem (.const (S.negU u)) C :=
  (dualUnitSeqDeriv S u C phi.toSeq).toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus

/-- Unconditionally, `Ne alpha S.plus` implies `Ne (S.pol.strongOf alpha) S.plus`. -/
theorem strongOf_ne_plus_of_ne_plus {U R : Type} (S : SplittableSystem U R)
    {alpha : R} (hne : Ne alpha S.plus) : Ne (S.pol.strongOf alpha) S.plus := by
  intro heq
  cases hs : S.pol.isStrong alpha with
  | true =>
      rw [(S.pol.strong_eval hs).1] at heq
      exact hne heq
  | false =>
      have hw := S.pol.isWeak_of_not_isStrong hs
      rw [hw.2.1] at heq
      have ha : alpha = S.times := by
        have h1 := congrArg S.pol.negR heq
        rw [S.pol.negR_invol, S.negR_plus] at h1
        exact h1
      rw [ha] at hs
      rw [S.times_strong] at hs
      cases hs

/-- If `weakOf gamma = alpha` and `alpha != plus`, then `gamma != plus` and `negR alpha != plus`. -/
theorem weakEqNegOfNe {U R : Type} (S : SplittableSystem U R)
    {gamma alpha : R} (hwa : S.pol.weakOf gamma = alpha) (ha : Ne alpha S.plus) :
    Ne gamma S.plus /\ Ne (S.pol.negR alpha) S.plus := by
  have hg : Ne gamma S.plus := by
    intro eqg
    rw [eqg, (S.pol.weak_eval S.plus_weak).1] at hwa
    exact ha hwa.symm
  have hna : Ne (S.pol.negR alpha) S.plus := by
    intro eqna
    have hw : S.pol.isWeak alpha = true := by
      rw [<- hwa]
      exact S.pol.isWeak_weakOf gamma
    have ha_eq : alpha = S.times := by
      have h1 := congrArg S.pol.negR eqna
      rw [S.pol.negR_invol, S.negR_plus] at h1
      exact h1
    rw [ha_eq] at hw
    have htp := S.pol.selfDual_of_both S.times S.times_strong hw
    rw [S.times_dual] at htp
    exact ha (ha_eq.trans htp.symm)
  exact And.intro hg hna

/-- If `gamma != plus` and `weakOf gamma = plus`, then `gamma = times`. -/
theorem strongOfTimesOfWeakPlus {U R : Type} (S : SplittableSystem U R)
    {gamma : R} (hgn : Ne gamma S.plus) (hwp : S.pol.weakOf gamma = S.plus) :
    gamma = S.times := by
  cases hw : S.pol.isWeak gamma with
  | true =>
      rw [(S.pol.weak_eval hw).1] at hwp
      exact False.elim (hgn hwp)
  | false =>
      have hs := S.pol.isStrong_of_not_isWeak hw
      rw [hs.2.1] at hwp
      have h1 := congrArg S.pol.negR hwp
      rw [S.pol.negR_invol, S.negR_plus] at h1
      exact h1

/-- `[ATG17-E1]` Weak-aware down-rule helper for Cases `(7)` and `(9)`:
builds `(Q + Q1') (negR gamma) (T + Q2') -> (Q (weakOf gamma) T) + (Q1' (negR gamma) Q2')`
of exact `+`-length `1` for both strong and non-self-dual weak connectives `gamma`. -/
private def downStrongOrWeakJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (gamma : R) (Q Q1' T Q2' : SAForm U R) :
    (b : Bool) -> S.pol.isStrong gamma = b ->
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.negR gamma) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
      (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) (.bin (S.pol.negR gamma) Q1' Q2'))
  | true, hgs =>
      let hw1 : S.pol.weakOf gamma = S.pol.negR gamma := (S.pol.strong_eval hgs).2
      let hwn : S.pol.weakOf (S.pol.negR gamma) = S.pol.negR gamma :=
        (S.pol.weak_eval (by rw [S.pol.isWeak_negR]; exact hgs)).1
      (SeqDeriv.singleRule (.down (S.pol.negR gamma) S.plus Q Q1' T Q2')
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hw1, hwn])
  | false, hgs =>
      let hgw := S.pol.isWeak_of_not_isStrong hgs
      let hwn : S.pol.weakOf (S.pol.negR gamma) = gamma := by
        have hsng : S.pol.isStrong (S.pol.negR gamma) = true := by
          rw [S.pol.isStrong_negR]; exact hgw.1
        rw [(S.pol.strong_eval hsng).2, S.pol.negR_invol]
      let sPre : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin (S.pol.negR gamma) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
          (.bin (S.pol.negR gamma) (.bin S.plus Q1' Q) (.bin S.plus Q2' T)) :=
        .binCong (S.pol.negR gamma) (SAPlusDeriv.comm S.plus_comm Q Q1')
          (SAPlusDeriv.comm S.plus_comm T Q2')
      let sStep := (SeqDeriv.singleRule (.down (S.pol.negR gamma) S.plus Q1' Q Q2' T)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwn])
      let sPost : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin (S.pol.negR gamma) Q1' Q2') (.bin gamma Q T))
          (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) (.bin (S.pol.negR gamma) Q1' Q2')) :=
        .trans (SAPlusDeriv.comm S.plus_comm _ _)
          (.binCong S.plus (by rw [hgw.2.2]; exact SAPlusDeriv.refl _) (.refl _))
      appendPlusS (prependPlusS sPre sStep) sPost

/-- `[ATG17-E1]` Weak-aware down-rule helper for Cases `(7)` and `(9)`:
builds `(Q + Q1') (negR gamma) (T + Q2') -> (Q (weakOf gamma) T) + (Q1' (negR gamma) Q2')`
of exact `+`-length `1` for both strong and non-self-dual weak connectives `gamma`. -/
def downStrongOrWeakJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (gamma : R) (Q Q1' T Q2' : SAForm U R) :
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.negR gamma) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
      (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) (.bin (S.pol.negR gamma) Q1' Q2')) :=
  downStrongOrWeakJoinAux S gamma Q Q1' T Q2' (S.pol.isStrong gamma) rfl

private theorem plusLen_downStrongOrWeakJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (gamma : R) (Q Q1' T Q2' : SAForm U R) :
    (b : Bool) -> (hb : S.pol.isStrong gamma = b) ->
    (downStrongOrWeakJoinAux S gamma Q Q1' T Q2' b hb).plusLen = 1
  | true, _ => by
      simp only [downStrongOrWeakJoinAux, SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]
  | false, _ => by
      simp only [downStrongOrWeakJoinAux, plusLen_appendPlusS, plusLen_prependPlusS,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]

/-- `downStrongOrWeakJoin` always has exact `+`-length `1`. -/
@[simp] theorem plusLen_downStrongOrWeakJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (gamma : R) (Q Q1' T Q2' : SAForm U R) :
    (downStrongOrWeakJoin S gamma Q Q1' T Q2').plusLen = 1 :=
  plusLen_downStrongOrWeakJoinAux S gamma Q Q1' T Q2' (S.pol.isStrong gamma) rfl

private def downRightMatchJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {gamma alpha : R} (hwa : S.pol.weakOf gamma = alpha)
    (P Q1' R0 Q2' : SAForm U R) :
    (b : Bool) -> S.pol.isStrong gamma = b ->
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.negR alpha) (.bin S.plus P Q1') (.bin S.plus R0 Q2'))
      (.bin S.plus (.bin gamma P R0) (.bin (S.pol.negR gamma) Q1' Q2'))
  | true, hgs =>
      let hna : S.pol.negR alpha = gamma := by
        rw [<- hwa, (S.pol.strong_eval hgs).2, S.pol.negR_invol]
      let hwng : S.pol.weakOf gamma = S.pol.negR gamma := (S.pol.strong_eval hgs).2
      (SeqDeriv.singleRule (.down gamma S.plus P Q1' R0 Q2')
        (S.allows_down _ _ _ _ _) rfl).cast
        (by dsimp only [SplittableSystem.toSASystem, SARule.prem]; rw [hna])
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwng])
  | false, hgs =>
      let hgw := S.pol.isWeak_of_not_isStrong hgs
      let hga : gamma = alpha := by rw [<- hwa, hgw.2.2]
      let hwna : S.pol.weakOf (S.pol.negR alpha) = alpha := by
        have hsna : S.pol.isStrong (S.pol.negR alpha) = true := by
          rw [S.pol.isStrong_negR, <- hga]; exact hgw.1
        rw [(S.pol.strong_eval hsna).2, S.pol.negR_invol]
      let sPre : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin (S.pol.negR alpha) (.bin S.plus P Q1') (.bin S.plus R0 Q2'))
          (.bin (S.pol.negR alpha) (.bin S.plus Q1' P) (.bin S.plus Q2' R0)) :=
        .binCong (S.pol.negR alpha) (SAPlusDeriv.comm S.plus_comm P Q1')
          (SAPlusDeriv.comm S.plus_comm R0 Q2')
      let sStep := (SeqDeriv.singleRule (.down (S.pol.negR alpha) S.plus Q1' P Q2' R0)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwna])
      let sPost : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin (S.pol.negR alpha) Q1' Q2') (.bin alpha P R0))
          (.bin S.plus (.bin gamma P R0) (.bin (S.pol.negR gamma) Q1' Q2')) :=
        .trans (SAPlusDeriv.comm S.plus_comm _ _)
          (by rw [hga]; exact .refl _)
      appendPlusS (prependPlusS sPre sStep) sPost

/-- `[ATG17-E1]` Weak-aware down-rule helper for Case `(8)`:
given `weakOf gamma = alpha`, builds
`(P + Q1') (negR alpha) (R0 + Q2') -> (P gamma R0) + (Q1' (negR gamma) Q2')`
of exact `+`-length `1`. -/
def downRightMatchJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {gamma alpha : R} (hwa : S.pol.weakOf gamma = alpha)
    (P Q1' R0 Q2' : SAForm U R) :
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.negR alpha) (.bin S.plus P Q1') (.bin S.plus R0 Q2'))
      (.bin S.plus (.bin gamma P R0) (.bin (S.pol.negR gamma) Q1' Q2')) :=
  downRightMatchJoinAux S hwa P Q1' R0 Q2' (S.pol.isStrong gamma) rfl

private theorem plusLen_downRightMatchJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {gamma alpha : R} (hwa : S.pol.weakOf gamma = alpha)
    (P Q1' R0 Q2' : SAForm U R) :
    (b : Bool) -> (hb : S.pol.isStrong gamma = b) ->
    (downRightMatchJoinAux S hwa P Q1' R0 Q2' b hb).plusLen = 1
  | true, _ => by
      simp only [downRightMatchJoinAux, SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]
  | false, _ => by
      simp only [downRightMatchJoinAux, plusLen_appendPlusS, plusLen_prependPlusS,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]

/-- `downRightMatchJoin` always has exact `+`-length `1`. -/
@[simp] theorem plusLen_downRightMatchJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {gamma alpha : R} (hwa : S.pol.weakOf gamma = alpha)
    (P Q1' R0 Q2' : SAForm U R) :
    (downRightMatchJoin S hwa P Q1' R0 Q2').plusLen = 1 :=
  plusLen_downRightMatchJoinAux S hwa P Q1' R0 Q2' (S.pol.isStrong gamma) rfl

private theorem beq_false_of_ne_val {R : Type} [DecidableEq R] {a b : R} (h : Ne a b) :
    (a == b) = false := by
  cases hq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (beq_iff_eq.mp hq))

private def unit1StrongIntroStepAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (b : Bool) -> S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b ->
    SeqDeriv S.toSASystem S.unit0
      (.const S.unit1) (.bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1))
  | true, hca => allowsEqStep S (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca
  | false, hca =>
      let hu : S.eqSpec.unitOf (S.pol.strongOf r) = some S.unit1 := by
        rcases S.unit1_strong_self r with h1 | h2
        . rw [h1] at hca; cases hca
        . exact h2
      allowsEqStep S (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1)) (beq_iff_eq.mpr hu)

private def unit1StrongIntroStep {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    SeqDeriv S.toSASystem S.unit0
      (.const S.unit1) (.bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1)) :=
  unit1StrongIntroStepAux S r
    (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

private theorem plusLen_unit1StrongIntroStepAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {r : R} (hne : Ne (S.pol.strongOf r) S.plus) :
    (b : Bool) -> (hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b) ->
    (unit1StrongIntroStepAux S r b hca).plusLen = 1
  | true, hca => by
      dsimp only [unit1StrongIntroStepAux]
      exact plusLen_allowsEqStep_of_nonPlus S
        (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca (by
          dsimp only [SAEqStep.isPlusStep, SplittableSystem.toSASystem]
          exact beq_false_of_ne_val hne)
  | false, _ => by
      dsimp only [unit1StrongIntroStepAux]
      exact plusLen_allowsEqStep_of_nonPlus S _ _ (by
        dsimp only [SAEqStep.isPlusStep, SplittableSystem.toSASystem]
        rw [beq_false_of_ne_val hne]
        rfl)

@[simp] private theorem plusLen_unit1StrongIntroStep {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {r : R} (hne : Ne (S.pol.strongOf r) S.plus) :
    (unit1StrongIntroStep S r).plusLen = 1 :=
  plusLen_unit1StrongIntroStepAux S hne
    (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

private def unit1StrongDownJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {alpha : R}
    (Y M2 Z K2 : SAForm U R)
    (phiY : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Y M2))
    (phiZ : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Z K2)) :
    (b : Bool) -> S.pol.isStrong alpha = b ->
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (.bin S.plus (.bin alpha Y Z) (.bin (S.pol.negR alpha) M2 K2))
  | true, has =>
      let s1 : SeqDeriv S.toSASystem S.unit0
          (.const S.unit1) (.bin (S.pol.strongOf alpha) (.const S.unit1) (.const S.unit1)) :=
        unit1StrongIntroStep S alpha
      let hsa : S.pol.strongOf alpha = alpha := (S.pol.strong_eval has).1
      let hwa : S.pol.weakOf alpha = S.pol.negR alpha := (S.pol.strong_eval has).2
      let s2 := SeqDeriv.hcomp alpha phiY phiZ
      let s3 := (SeqDeriv.singleRule (.down alpha S.plus Y M2 Z K2)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwa])
      ((s1.cast rfl (by rw [hsa])).append s2).append s3
  | false, has =>
      let s1 : SeqDeriv S.toSASystem S.unit0
          (.const S.unit1) (.bin (S.pol.strongOf alpha) (.const S.unit1) (.const S.unit1)) :=
        unit1StrongIntroStep S alpha
      let haw := S.pol.isWeak_of_not_isStrong has
      let hsa : S.pol.strongOf alpha = S.pol.negR alpha := haw.2.1
      let hwna : S.pol.weakOf (S.pol.negR alpha) = alpha := by
        have hsna : S.pol.isStrong (S.pol.negR alpha) = true := by
          rw [S.pol.isStrong_negR]; exact haw.1
        rw [(S.pol.strong_eval hsna).2, S.pol.negR_invol]
      let phiY' := appendPlusS phiY (SAPlusDeriv.comm S.plus_comm Y M2)
      let phiZ' := appendPlusS phiZ (SAPlusDeriv.comm S.plus_comm Z K2)
      let s2 := SeqDeriv.hcomp (S.pol.negR alpha) phiY' phiZ'
      let s3 := (SeqDeriv.singleRule (.down (S.pol.negR alpha) S.plus M2 Y K2 Z)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwna])
      let sPost : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin (S.pol.negR alpha) M2 K2) (.bin alpha Y Z))
          (.bin S.plus (.bin alpha Y Z) (.bin (S.pol.negR alpha) M2 K2)) :=
        SAPlusDeriv.comm S.plus_comm _ _
      ((s1.cast rfl (by rw [hsa])).append s2).append (appendPlusS s3 sPost)

/-- `[ATG17-E1]` Combine two split branches `phiY : |- Y + M2` and `phiZ : |- Z + K2` via
`1 -> 1 (strongOf alpha) 1 -> (Y alpha Z) + (M2 (negR alpha) K2)` of exact `+`-length
`phiY.plusLen + phiZ.plusLen + 2` (for Cases `(10)` and `(11)`). -/
def unit1StrongDownJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {alpha : R} (_hne : Ne alpha S.plus)
    (Y M2 Z K2 : SAForm U R)
    (phiY : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Y M2))
    (phiZ : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Z K2)) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (.bin S.plus (.bin alpha Y Z) (.bin (S.pol.negR alpha) M2 K2)) :=
  unit1StrongDownJoinAux S Y M2 Z K2 phiY phiZ (S.pol.isStrong alpha) rfl

private theorem plusLen_unit1StrongDownJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {alpha : R} (hne : Ne alpha S.plus)
    (Y M2 Z K2 : SAForm U R)
    (phiY : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Y M2))
    (phiZ : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Z K2)) :
    (b : Bool) -> (hb : S.pol.isStrong alpha = b) ->
    (unit1StrongDownJoinAux S Y M2 Z K2 phiY phiZ b hb).plusLen =
      phiY.plusLen + phiZ.plusLen + 2
  | true, _ => by
      have hsnp : Ne (S.pol.strongOf alpha) S.plus := strongOf_ne_plus_of_ne_plus S hne
      simp only [unit1StrongDownJoinAux, SeqDeriv.plusLen_append,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_hcomp, SeqDeriv.plusLen_singleRule,
        plusLen_unit1StrongIntroStep S hsnp]
      rw [Nat.add_comm 1 (phiY.plusLen + phiZ.plusLen)]
  | false, _ => by
      have hsnp : Ne (S.pol.strongOf alpha) S.plus := strongOf_ne_plus_of_ne_plus S hne
      simp only [unit1StrongDownJoinAux, SeqDeriv.plusLen_append, plusLen_appendPlusS,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_hcomp, SeqDeriv.plusLen_singleRule,
        plusLen_unit1StrongIntroStep S hsnp]
      rw [Nat.add_comm 1 (phiY.plusLen + phiZ.plusLen)]

/-- `unit1StrongDownJoin` has exact `+`-length `phiY.plusLen + phiZ.plusLen + 2`. -/
@[simp] theorem plusLen_unit1StrongDownJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {alpha : R} (hne : Ne alpha S.plus)
    (Y M2 Z K2 : SAForm U R)
    (phiY : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Y M2))
    (phiZ : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Z K2)) :
    (unit1StrongDownJoin S hne Y M2 Z K2 phiY phiZ).plusLen =
      phiY.plusLen + phiZ.plusLen + 2 :=
  plusLen_unit1StrongDownJoinAux S hne Y M2 Z K2 phiY phiZ (S.pol.isStrong alpha) rfl

/-! ## Section 3: Theorem 3.7 (Shallow Splitting, Cases `(1)-(15)`) -/

/-- Constructive witness produced by Shallow Splitting (`Theorem 3.7`). -/
structure ShallowSplitResult {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (A B : SAForm U R) (alpha : R) (C : SAForm U R)
    (n : Nat) : Type where
  -- Left splitting context formula `Q1`.
  Q1 : SAForm U R
  -- Right splitting context formula `Q2`.
  Q2 : SAForm U R
  -- Residual context derivation `Q1 alpha^- Q2 -> C`.
  psi : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR alpha) Q1 Q2) C
  -- Left branch proof `1 -> A + Q1`.
  phi1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A Q1)
  -- Right branch proof `1 -> B + Q2`.
  phi2 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B Q2)
  -- Strong `+`-length bound `|phi1|_+ + |phi2|_+ + 1 <= n` (`<= n - 1`, encoding `[ATG17-E2]`).
  hlen : phi1.plusLen + phi2.plusLen + 1 <= n

private def ShallowSplitResult.castLen {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R} {alpha : R} {m n : Nat}
    (h : m = n) (res : ShallowSplitResult S A B alpha C m) :
    ShallowSplitResult S A B alpha C n where
  Q1 := res.Q1
  Q2 := res.Q2
  psi := res.psi
  phi1 := res.phi1
  phi2 := res.phi2
  hlen := by rw [<- h]; exact res.hlen

/-- Callback type matching the recursive splitting hypothesis at bound `n'`. -/
abbrev SplitRec {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (n' : Nat) : Type :=
  forall {A B C : SAForm U R} {alpha : R},
    Ne alpha S.plus ->
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C)) ->
    phi.plusLen <= n' ->
    ShallowSplitResult S A B alpha C phi.plusLen

private theorem nat_assoc_len_bound {x y p1 p2 n : Nat}
    (h1 : x + y + 1 <= p1) (h2 : p1 + p2 + 1 <= n) :
    x + (y + p2 + 2) + 1 <= n + 1 := by
  have h1p : x + y + 1 + p2 + 1 <= p1 + p2 + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right h1 p2) 1
  have h3 : x + y + 1 + p2 + 1 + 1 <= n + 1 :=
    Nat.add_le_add_right (Nat.le_trans h1p h2) 1
  have heq : x + (y + p2 + 2) + 1 = x + y + 1 + p2 + 1 + 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl]
    simp only [Nat.add_assoc]
    rw [Nat.add_left_comm y p2 (1 + (1 + 1)), Nat.add_left_comm (1 : Nat) p2 (1 + 1),
      Nat.add_left_comm p2 y (1 + (1 + 1))]
  rw [heq]
  exact h3

private theorem nat_assocR_len_bound {x y p1 p2 n : Nat}
    (h2 : p1 + x + 1 <= p2) (h1 : y + p2 + 1 <= n) :
    y + p1 + 2 + x + 1 <= n + 1 := by
  have h1p : y + (p1 + x + 1) <= y + p2 := Nat.add_le_add_left h2 y
  have h3 : y + (p1 + x + 1) + 1 + 1 <= n + 1 :=
    Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right h1p 1) h1) 1
  have heq : y + p1 + 2 + x + 1 = y + (p1 + x + 1) + 1 + 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl]
    simp only [Nat.add_assoc]
    rw [Nat.add_comm (1 : Nat) (x + 1), Nat.add_assoc x 1 1, Nat.add_comm (1 : Nat) (x + (1 + 1))]
  rw [heq]
  exact h3

private theorem nat_fst_le_of_sum_succ {a b n : Nat} (h : a + b + 1 <= n) : a <= n :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_succ _) h)

private theorem nat_snd_le_of_sum_succ {a b n : Nat} (h : a + b + 1 <= n) : b <= n :=
  Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_succ _) h)

private theorem nat_le_succ_of_le {a b : Nat} (h : a <= b) : a <= b + 1 :=
  Nat.le_trans h (Nat.le_succ b)

private def mkSplitLeafResult {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {A B C : SAForm U R} {alpha : R} {n' : Nat}
    (Q1 Q2 : SAForm U R)
    (psi : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR alpha) Q1 Q2) C)
    (phi1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A Q1))
    (phi2 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B Q2))
    (h10 : phi1.plusLen + phi2.plusLen <= n') :
    ShallowSplitResult S A B alpha C (n' + 1) :=
  ShallowSplitResult.mk Q1 Q2 psi phi1 phi2 (Nat.succ_le_succ h10)

private theorem unit_step_ne_plus {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {r0 : R} {u : U}
    (hv : S.eqSpec.unitOf r0 = some u)
    (hnp : ((r0 == S.plus) && (u == S.unit0)) = false) :
    Ne r0 S.plus := by
  intro heq
  subst heq
  have hu : u = S.unit0 := by
    have h0 := S.unit0_of_plus
    rw [h0] at hv
    injection hv with hu0
    exact hu0.symm
  subst hu
  simp only [beq_self_eq_true, Bool.and_self] at hnp
  cases hnp

private def splitResidualStep {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {n' : Nat} (recSplit : SplitRec S n')
    {B0 Cout A B C Crem : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0) (hlen : init.plusLen <= n')
    (r : SARule U R) (hr : S.toSASystem.allows r = true)
    (hn : r.isPlusRule S.plus S.unit0 = false)
    (inner : SACtx U R)
    (dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0 B0 (.bin S.plus (inner.fill (r.prem S.pol)) Cout))
    (dCout : SAPlusDeriv S.eqSpec S.plus S.unit0 Cout (.bin S.plus (.bin alpha A B) Crem))
    (dC : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (inner.fill (r.concl S.pol)) Crem) C) :
    ShallowSplitResult S A B alpha C (init.plusLen + 1) :=
  let P := inner.fill (r.prem S.pol)
  let dMove : SAPlusDeriv S.eqSpec S.plus S.unit0
      B0 (.bin S.plus (.bin alpha A B) (.bin S.plus P Crem)) :=
    .trans dPrem
      (.trans (.binCong S.plus (.refl P) dCout)
        (.trans (.symm (SAPlusDeriv.assoc S.plus_assoc P (.bin alpha A B) Crem))
          (.trans (.binCong S.plus (SAPlusDeriv.comm S.plus_comm P (.bin alpha A B)) (.refl Crem))
            (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) P Crem))))
  let res := recSplit hne (appendPlusS init dMove) (by rw [plusLen_appendPlusS]; exact hlen)
  have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen := by
    simpa only [plusLen_appendPlusS] using res.hlen
  let psi' : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR alpha) res.Q1 res.Q2) C :=
    .snoc res.psi (.binL S.plus inner Crem) r hr hn rfl rfl dC
  ShallowSplitResult.mk res.Q1 res.Q2 psi' res.phi1 res.phi2 (nat_le_succ_of_le hres)

private def shallowSplitOuterNonPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {n' : Nat} (recSplit : SplitRec S n')
    {A B C B0 C0 : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0) (hlen : init.plusLen <= n')
    (ctx : SACtx U R) (r : SARule U R) (hr : S.toSASystem.allows r = true)
    (hn : r.isPlusRule S.plus S.unit0 = false)
    (hp : B0 = ctx.fill (r.prem S.pol)) (hc : C0 = ctx.fill (r.concl S.pol))
    (heq : SAPlusDeriv S.eqSpec S.plus S.unit0 C0 (.bin S.plus (.bin alpha A B) C))
    (decomp : OuterNonPlusDecomp S.plus ctx) :
    ShallowSplitResult S A B alpha C (init.plusLen + 1) :=
  match decomp with
  | .left outer r0 hne0 side inner hcomp hpure =>
      let hpure0 : outer.isPurePlus S.plus = true := hpure
      let Cout := outer.fill (.const S.unit0)
      let dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin r0 (inner.fill (r.concl S.pol)) side) Cout)
          (.bin S.plus (.bin alpha A B) C) :=
        .trans (.symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
          outer hpure0 (.bin r0 (inner.fill (r.concl S.pol)) side)))
          (.trans (by
            change SAPlusDeriv S.eqSpec S.plus S.unit0
              (outer.fill ((SACtx.binL r0 inner side).fill (r.concl S.pol))) C0
            rw [<- SACtx.fill_comp, <- hcomp, <- hc]
            exact .refl _) heq)
      let dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0
          B0 (.bin S.plus (.bin r0 (inner.fill (r.prem S.pol)) side) Cout) :=
        .trans (by
          change SAPlusDeriv S.eqSpec S.plus S.unit0
            B0 (outer.fill ((SACtx.binL r0 inner side).fill (r.prem S.pol)))
          rw [hp, hcomp, SACtx.fill_comp]
          exact .refl _)
          (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
            outer hpure0 (.bin r0 (inner.fill (r.prem S.pol)) side))
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hne0 hne (inner.fill (r.concl S.pol)) side Cout A B C dConcl with
      | .matched hr0 dL dR dRest =>
          let init' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
              (.bin S.plus (.bin alpha (inner.fill (r.prem S.pol)) side) C) :=
            appendPlusS init (.trans dPrem (.binCong S.plus (by rw [hr0]; exact .refl _) dRest))
          let res := recSplit hne init' (by rw [plusLen_appendPlusS]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let phi1' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A res.Q1) :=
            .snoc res.phi1 (.binL S.plus inner res.Q1) r hr hn rfl rfl
              (.binCong S.plus dL (.refl res.Q1))
          let d2 := SAPlusDeriv.binCong S.plus dR (SAPlusDeriv.refl res.Q2)
          let phi2' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B res.Q2) :=
            appendPlusS res.phi2 d2
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2', SeqDeriv.plusLen]
            rw [plusLen_appendPlusS res.phi2 d2, Nat.add_right_comm res.phi1.plusLen 1 res.phi2.plusLen]
            exact Nat.add_le_add_right hres 1
          ShallowSplitResult.mk res.Q1 res.Q2 res.psi phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen r hr hn (.binL r0 inner side)
            dPrem dCout dC.symm
  | .right outer r0 hne0 side inner hcomp hpure =>
      let hpure0 : outer.isPurePlus S.plus = true := hpure
      let Cout := outer.fill (.const S.unit0)
      let dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin r0 side (inner.fill (r.concl S.pol))) Cout)
          (.bin S.plus (.bin alpha A B) C) :=
        .trans (.symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
          outer hpure0 (.bin r0 side (inner.fill (r.concl S.pol)))))
          (.trans (by
            change SAPlusDeriv S.eqSpec S.plus S.unit0
              (outer.fill ((SACtx.binR r0 side inner).fill (r.concl S.pol))) C0
            rw [<- SACtx.fill_comp, <- hcomp, <- hc]
            exact .refl _) heq)
      let dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0
          B0 (.bin S.plus (.bin r0 side (inner.fill (r.prem S.pol))) Cout) :=
        .trans (by
          change SAPlusDeriv S.eqSpec S.plus S.unit0
            B0 (outer.fill ((SACtx.binR r0 side inner).fill (r.prem S.pol)))
          rw [hp, hcomp, SACtx.fill_comp]
          exact .refl _)
          (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
            outer hpure0 (.bin r0 side (inner.fill (r.prem S.pol))))
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hne0 hne side (inner.fill (r.concl S.pol)) Cout A B C dConcl with
      | .matched hr0 dL dR dRest =>
          let init' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
              (.bin S.plus (.bin alpha side (inner.fill (r.prem S.pol))) C) :=
            appendPlusS init (.trans dPrem (.binCong S.plus (by rw [hr0]; exact .refl _) dRest))
          let res := recSplit hne init' (by rw [plusLen_appendPlusS]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let d1 := SAPlusDeriv.binCong S.plus dL (SAPlusDeriv.refl res.Q1)
          let phi1' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A res.Q1) :=
            appendPlusS res.phi1 d1
          let phi2' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B res.Q2) :=
            .snoc res.phi2 (.binL S.plus inner res.Q2) r hr hn rfl rfl
              (.binCong S.plus dR (.refl res.Q2))
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2', SeqDeriv.plusLen]
            rw [plusLen_appendPlusS res.phi1 d1, <- Nat.add_assoc res.phi1.plusLen res.phi2.plusLen 1]
            exact Nat.add_le_add_right hres 1
          ShallowSplitResult.mk res.Q1 res.Q2 res.psi phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen r hr hn (.binR r0 side inner)
            dPrem dCout dC.symm

private def shallowSplitDown {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {n' : Nat} (recSplit : SplitRec S n')
    {A B C B0 Cout : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0) (hlen : init.plusLen <= n')
    (gamma beta : R) (P Q R0 T : SAForm U R)
    (hr : S.toSASystem.allows (.down gamma beta P Q R0 T) = true)
    (dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0 B0
      (.bin S.plus ((SARule.down gamma beta P Q R0 T).prem S.pol) Cout))
    (dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus ((SARule.down gamma beta P Q R0 T).concl S.pol) Cout)
      (.bin S.plus (.bin alpha A B) C)) :
    ShallowSplitResult S A B alpha C (init.plusLen + 1) := by
  have hb : beta = S.plus := by
    dsimp only [SplittableSystem.toSASystem, SASystem.allows] at hr
    exact decide_eq_true_iff.mp hr
  subst hb
  cases decEq gamma S.plus with
  | isTrue hg =>
      let hwk : S.pol.weakOf S.plus = S.plus := (S.pol.weak_eval S.plus_weak).1
      let dPremConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
          ((SARule.down S.plus S.plus P Q R0 T).prem S.pol)
          ((SARule.down S.plus S.plus P Q R0 T).concl S.pol) := by
        dsimp only [SARule.prem, SARule.concl]
        rw [hwk]
        exact SAPlusDeriv.fourSwap S.plus_assoc S.plus_comm P Q R0 T
      let dInit : SAPlusDeriv S.eqSpec S.plus S.unit0 B0 (.bin S.plus (.bin alpha A B) C) := by
        subst hg
        exact .trans dPrem (.trans (.binCong S.plus dPremConcl (.refl Cout)) dConcl)
      let res := recSplit hne (appendPlusS init dInit) (by rw [plusLen_appendPlusS]; exact hlen)
      have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
        Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
      exact ShallowSplitResult.mk res.Q1 res.Q2 res.psi res.phi1 res.phi2
        (nat_le_succ_of_le hres)
  | isFalse hgn =>
      let dAssoc : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin gamma P R0) (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) Cout))
          (.bin S.plus (.bin alpha A B) C) :=
        .trans (.symm (SAPlusDeriv.assoc S.plus_assoc (.bin gamma P R0)
          (.bin (S.pol.weakOf gamma) Q T) Cout)) dConcl
      cases saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hgn hne P R0 (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) Cout) A B C dAssoc with
      | matched hga dP dR dRest =>
          let init' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
              (.bin S.plus (.bin alpha (.bin S.plus P Q) (.bin S.plus R0 T)) Cout) :=
            appendPlusS init (.trans dPrem (by rw [<- hga]; exact .refl _))
          let res := recSplit hne init' (by rw [plusLen_appendPlusS]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let Q1 := SAForm.bin S.plus Q res.Q1
          let Q2 := SAForm.bin S.plus T res.Q2
          let d1 : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin S.plus P Q) res.Q1) (.bin S.plus A Q1) :=
            .trans (SAPlusDeriv.assoc S.plus_assoc P Q res.Q1)
              (.binCong S.plus dP (.refl Q1))
          let d2 : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin S.plus R0 T) res.Q2) (.bin S.plus B Q2) :=
            .trans (SAPlusDeriv.assoc S.plus_assoc R0 T res.Q2)
              (.binCong S.plus dR (.refl Q2))
          let sJoin := downStrongOrWeakJoin S alpha Q res.Q1 T res.Q2
          let dRestAlpha : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin (S.pol.weakOf alpha) Q T) Cout) C := by
            rw [hga] at dRest; exact dRest
          let psi' : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR alpha) Q1 Q2) C :=
            appendPlusS (sJoin.append (res.psi.inCtx
              (.binR S.plus (.bin (S.pol.weakOf alpha) Q T) .hole))) dRestAlpha
          exact ShallowSplitResult.mk Q1 Q2 psi' (appendPlusS res.phi1 d1) (appendPlusS res.phi2 d2)
            (nat_le_succ_of_le (by
              rw [plusLen_appendPlusS res.phi1 d1, plusLen_appendPlusS res.phi2 d2]; exact hres))
      | inResidual Crem1 dC1 dRest1 =>
          cases decEq (S.pol.weakOf gamma) S.plus with
          | isTrue hwp =>
              have hgt : gamma = S.times := strongOfTimesOfWeakPlus S hgn hwp
              let dRestSum : SAPlusDeriv S.eqSpec S.plus S.unit0
                  (.bin S.plus (.bin S.plus Q T) Cout) (.bin S.plus (.bin alpha A B) Crem1) :=
                by rw [hwp] at dRest1; exact dRest1
              cases saPlusDerivSplitPlusTwo S.plus_assoc S.plus_comm S.unit0_of_plus
                  hne dRestSum with
              | inRight Cout' dCout' dCrem =>
                  exact splitResidualStep S recSplit hne init hlen
                    (.down gamma S.plus P Q R0 T) hr rfl .hole dPrem dCout'
                    (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin gamma P R0)
                        (.bin (S.pol.weakOf gamma) Q T) Cout')
                      (.trans (.binCong S.plus (.refl _)
                        (.trans (by rw [hwp]; exact .refl _) dCrem)) dC1.symm))
              | inLeft QT' dQT dCrem =>
                  cases saPlusDerivSplitPlusTwo S.plus_assoc S.plus_comm S.unit0_of_plus
                      hne dQT with
                  | inLeft Q' dQ dQT1 =>
                      let initG : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
                          (.bin S.plus (.bin gamma (.bin S.plus P Q) (.bin S.plus R0 T)) Cout) :=
                        appendPlusS init dPrem
                      let resG := recSplit hgn initG (by rw [plusLen_appendPlusS]; exact hlen)
                      have hG : resG.phi1.plusLen + resG.phi2.plusLen + 1 <= init.plusLen :=
                        Nat.le_trans resG.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
                      let dPhi1 : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus P Q) resG.Q1)
                          (.bin S.plus (.bin alpha A B) (.bin S.plus (.bin S.plus P resG.Q1) Q')) :=
                        .trans (.binCong S.plus (.binCong S.plus (.refl P) dQ) (.refl resG.Q1))
                          (.trans (.binCong S.plus (.symm (SAPlusDeriv.assoc S.plus_assoc P (.bin alpha A B) Q'))
                              (.refl resG.Q1))
                            (.trans (.binCong S.plus (.binCong S.plus (SAPlusDeriv.comm S.plus_comm P (.bin alpha A B))
                                (.refl Q')) (.refl resG.Q1))
                              (.trans (.binCong S.plus (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) P Q')
                                  (.refl resG.Q1))
                                (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) (.bin S.plus P Q') resG.Q1)
                                  (.binCong S.plus (.refl (.bin alpha A B))
                                    (.trans (SAPlusDeriv.assoc S.plus_assoc P Q' resG.Q1)
                                      (.trans (.binCong S.plus (.refl P) (SAPlusDeriv.comm S.plus_comm Q' resG.Q1))
                                        (.symm (SAPlusDeriv.assoc S.plus_assoc P resG.Q1 Q')))))))))
                      let resA := recSplit hne (appendPlusS resG.phi1 dPhi1)
                        (by rw [plusLen_appendPlusS]; exact Nat.le_trans (nat_fst_le_of_sum_succ hG) hlen)
                      have hA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resG.phi1.plusLen :=
                        Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusS resG.phi1 _))
                      let sIntro := allowsEqStep S
                        (.unitIntroR S.times S.unit1 (.bin S.plus (.bin S.plus P resG.Q1) Q'))
                        (beq_iff_eq.mpr S.unit1_of_times)
                      let dPhi2G : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus R0 T) resG.Q2)
                          (.bin S.plus (.bin S.plus R0 resG.Q2) T) :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc R0 T resG.Q2)
                          (.trans (.binCong S.plus (.refl R0) (SAPlusDeriv.comm S.plus_comm T resG.Q2))
                            (.symm (SAPlusDeriv.assoc S.plus_assoc R0 resG.Q2 T)))
                      let sFeedFixed : SeqDeriv S.toSASystem S.unit0
                          (.bin S.times (.bin S.plus (.bin S.plus P resG.Q1) Q') (.const S.unit1))
                          (.bin S.times (.bin S.plus (.bin S.plus P resG.Q1) Q')
                            (.bin S.plus (.bin S.plus R0 resG.Q2) T)) :=
                        (appendPlusS resG.phi2 dPhi2G).inCtx
                          (.binR S.times (.bin S.plus (.bin S.plus P resG.Q1) Q') .hole)
                      let sDown1 := (SeqDeriv.singleRule (zero := S.unit0)
                        (.down S.times S.plus (.bin S.plus P resG.Q1) Q' (.bin S.plus R0 resG.Q2) T)
                        (S.allows_down _ _ _ _ _) rfl).cast rfl
                        (congrArg (fun r => SAForm.bin S.plus
                          (.bin S.times (.bin S.plus P resG.Q1) (.bin S.plus R0 resG.Q2))
                          (.bin r Q' T)) S.weakOf_times)
                      let sDown2 := ((SeqDeriv.singleRule (zero := S.unit0)
                        (.down S.times S.plus P resG.Q1 R0 resG.Q2)
                        (S.allows_down _ _ _ _ _) rfl).cast rfl
                        (congrArg (fun r => SAForm.bin S.plus
                          (.bin S.times P R0) (.bin r resG.Q1 resG.Q2)) S.weakOf_times)).inCtx
                        (.binL S.plus .hole (.bin S.plus Q' T))
                      let sPsiG := (resG.psi.cast (congrArg (fun r => SAForm.bin r resG.Q1 resG.Q2)
                          (by rw [hgt, S.times_dual])) rfl).inCtx
                        (.binL S.plus (.binR S.plus (.bin S.times P R0) .hole) (.bin S.plus Q' T))
                      let dTail : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus (.bin S.times P R0) Cout) (.bin S.plus Q' T))
                          C :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc (.bin S.times P R0) Cout
                            (.bin S.plus Q' T))
                          (.trans (.binCong S.plus (.refl (.bin S.times P R0))
                            (.trans (SAPlusDeriv.comm S.plus_comm Cout (.bin S.plus Q' T))
                              (.trans (.binCong S.plus dQT1 (.refl Cout)) dCrem)))
                            (.trans (by rw [hgt]; exact .refl _) dC1.symm))
                      let psi' := appendPlusS
                        ((((resA.psi.append sIntro).append sFeedFixed).append sDown1).append
                          (sDown2.append sPsiG)) dTail
                      exact ShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
                        (nat_le_succ_of_le (Nat.le_trans hA
                          (nat_fst_le_of_sum_succ hG)))
                  | inRight T' dT dQT1 =>
                      let initG : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
                          (.bin S.plus (.bin gamma (.bin S.plus P Q) (.bin S.plus R0 T)) Cout) :=
                        appendPlusS init dPrem
                      let resG := recSplit hgn initG (by rw [plusLen_appendPlusS]; exact hlen)
                      have hG : resG.phi1.plusLen + resG.phi2.plusLen + 1 <= init.plusLen :=
                        Nat.le_trans resG.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
                      let dPhi2 : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus R0 T) resG.Q2)
                          (.bin S.plus (.bin alpha A B) (.bin S.plus (.bin S.plus R0 resG.Q2) T')) :=
                        .trans (.binCong S.plus (.binCong S.plus (.refl R0) dT) (.refl resG.Q2))
                          (.trans (.binCong S.plus (.symm (SAPlusDeriv.assoc S.plus_assoc R0 (.bin alpha A B) T'))
                              (.refl resG.Q2))
                            (.trans (.binCong S.plus (.binCong S.plus (SAPlusDeriv.comm S.plus_comm R0 (.bin alpha A B))
                                (.refl T')) (.refl resG.Q2))
                              (.trans (.binCong S.plus (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) R0 T')
                                  (.refl resG.Q2))
                                (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) (.bin S.plus R0 T') resG.Q2)
                                  (.binCong S.plus (.refl (.bin alpha A B))
                                    (.trans (SAPlusDeriv.assoc S.plus_assoc R0 T' resG.Q2)
                                      (.trans (.binCong S.plus (.refl R0) (SAPlusDeriv.comm S.plus_comm T' resG.Q2))
                                        (.symm (SAPlusDeriv.assoc S.plus_assoc R0 resG.Q2 T')))))))))
                      let resA := recSplit hne (appendPlusS resG.phi2 dPhi2)
                        (by rw [plusLen_appendPlusS]; exact Nat.le_trans (nat_snd_le_of_sum_succ hG) hlen)
                      have hA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resG.phi2.plusLen :=
                        Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusS resG.phi2 _))
                      let sIntro := allowsEqStep S
                        (.unitIntroL S.times S.unit1 (.bin S.plus (.bin S.plus R0 resG.Q2) T'))
                        (beq_iff_eq.mpr S.unit1_of_times)
                      let dPhi1G : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus P Q) resG.Q1)
                          (.bin S.plus (.bin S.plus P resG.Q1) Q) :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc P Q resG.Q1)
                          (.trans (.binCong S.plus (.refl P) (SAPlusDeriv.comm S.plus_comm Q resG.Q1))
                            (.symm (SAPlusDeriv.assoc S.plus_assoc P resG.Q1 Q)))
                      let sFeed := (appendPlusS resG.phi1 dPhi1G).inCtx
                        (.binL S.times .hole (.bin S.plus (.bin S.plus R0 resG.Q2) T'))
                      let sDown1 := (SeqDeriv.singleRule (zero := S.unit0)
                        (.down S.times S.plus (.bin S.plus P resG.Q1) Q (.bin S.plus R0 resG.Q2) T')
                        (S.allows_down _ _ _ _ _) rfl).cast rfl
                        (congrArg (fun r => SAForm.bin S.plus
                          (.bin S.times (.bin S.plus P resG.Q1) (.bin S.plus R0 resG.Q2))
                          (.bin r Q T')) S.weakOf_times)
                      let sDown2 := ((SeqDeriv.singleRule (zero := S.unit0)
                        (.down S.times S.plus P resG.Q1 R0 resG.Q2)
                        (S.allows_down _ _ _ _ _) rfl).cast rfl
                        (congrArg (fun r => SAForm.bin S.plus
                          (.bin S.times P R0) (.bin r resG.Q1 resG.Q2)) S.weakOf_times)).inCtx
                        (.binL S.plus .hole (.bin S.plus Q T'))
                      let sPsiG := (resG.psi.cast (congrArg (fun r => SAForm.bin r resG.Q1 resG.Q2)
                          (by rw [hgt, S.times_dual])) rfl).inCtx
                        (.binL S.plus (.binR S.plus (.bin S.times P R0) .hole) (.bin S.plus Q T'))
                      let dTail : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus (.bin S.times P R0) Cout) (.bin S.plus Q T'))
                          C :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc (.bin S.times P R0) Cout (.bin S.plus Q T'))
                          (.trans (.binCong S.plus (.refl (.bin S.times P R0))
                            (.trans (SAPlusDeriv.comm S.plus_comm Cout (.bin S.plus Q T'))
                              (.trans (.binCong S.plus dQT1 (.refl Cout)) dCrem)))
                            (.trans (by rw [hgt]; exact .refl _) dC1.symm))
                      let psi' := appendPlusS
                        ((((resA.psi.append sIntro).append sFeed).append sDown1).append
                          (sDown2.append sPsiG)) dTail
                      exact ShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
                        (nat_le_succ_of_le (Nat.le_trans hA
                          (nat_snd_le_of_sum_succ hG)))
          | isFalse hwne =>
              cases saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
                  hwne hne Q T Cout A B Crem1 dRest1 with
              | matched hwa dQ dT dRest2 =>
                  let init' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
                      (.bin S.plus (.bin gamma (.bin S.plus P Q) (.bin S.plus R0 T)) Cout) :=
                    appendPlusS init dPrem
                  let res := recSplit hgn init' (by rw [plusLen_appendPlusS]; exact hlen)
                  have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
                    Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
                  let Q1 := SAForm.bin S.plus P res.Q1
                  let Q2 := SAForm.bin S.plus R0 res.Q2
                  let d1 : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus (.bin S.plus P Q) res.Q1) (.bin S.plus A Q1) :=
                    .trans (SAPlusDeriv.assoc S.plus_assoc P Q res.Q1)
                      (.trans (.binCong S.plus (.refl P) (SAPlusDeriv.comm S.plus_comm Q res.Q1))
                        (.trans (.symm (SAPlusDeriv.assoc S.plus_assoc P res.Q1 Q))
                          (.trans (SAPlusDeriv.comm S.plus_comm Q1 Q)
                            (.binCong S.plus dQ (.refl Q1)))))
                  let d2 : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus (.bin S.plus R0 T) res.Q2) (.bin S.plus B Q2) :=
                    .trans (SAPlusDeriv.assoc S.plus_assoc R0 T res.Q2)
                      (.trans (.binCong S.plus (.refl R0) (SAPlusDeriv.comm S.plus_comm T res.Q2))
                        (.trans (.symm (SAPlusDeriv.assoc S.plus_assoc R0 res.Q2 T))
                          (.trans (SAPlusDeriv.comm S.plus_comm Q2 T)
                            (.binCong S.plus dT (.refl Q2)))))
                  let sJoin := downRightMatchJoin S hwa P res.Q1 R0 res.Q2
                  let psi' : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR alpha) Q1 Q2) C :=
                    appendPlusS (appendPlusS
                      (sJoin.append (res.psi.inCtx (.binR S.plus (.bin gamma P R0) .hole)))
                      (.binCong S.plus (.refl (.bin gamma P R0)) dRest2)) dC1.symm
                  exact ShallowSplitResult.mk Q1 Q2 psi' (appendPlusS res.phi1 d1)
                    (appendPlusS res.phi2 d2)
                    (nat_le_succ_of_le (by
                      rw [plusLen_appendPlusS res.phi1 d1, plusLen_appendPlusS res.phi2 d2]
                      exact hres))
              | inResidual Crem2 dC2 dCout2 =>
                  exact splitResidualStep S recSplit hne init hlen
                    (.down gamma S.plus P Q R0 T) hr rfl .hole dPrem dCout2
                    (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin gamma P R0)
                        (.bin (S.pol.weakOf gamma) Q T) Crem2)
                      (.trans (.binCong S.plus (.refl _) dC2.symm) dC1.symm))

private def shallowSplitConstConcl {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {n' : Nat} (recSplit : SplitRec S n')
    {A B C B0 Cout : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0) (hlen : init.plusLen <= n')
    (r : SARule U R) (hr : S.toSASystem.allows r = true)
    (hn : r.isPlusRule S.plus S.unit0 = false)
    (z : U) (hconcl : r.concl S.pol = .const z)
    (dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0 B0 (.bin S.plus (r.prem S.pol) Cout))
    (dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (r.concl S.pol) Cout) (.bin S.plus (.bin alpha A B) C)) :
    ShallowSplitResult S A B alpha C (init.plusLen + 1) :=
  let dConclZ : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.const z) Cout) (.bin S.plus (.bin alpha A B) C) :=
    .trans (by rw [<- hconcl]; exact .refl _) dConcl
  let res := saPlusDerivConstPlusCancel S.plus_assoc S.plus_comm S.unit0_of_plus z hne dConclZ
  splitResidualStep S recSplit hne init hlen r hr hn .hole dPrem res.2.1
    (.trans (by rw [hconcl]; exact .refl _) res.2.2)

private def shallowSplitEq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {n' : Nat} (recSplit : SplitRec S n')
    {A B C B0 Cout : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0) (hlen : init.plusLen <= n') :
    (step : SAEqStep U R) ->
    S.toSASystem.allows (.eq step) = true ->
    (SARule.eq step).isPlusRule S.plus S.unit0 = false ->
    SAPlusDeriv S.eqSpec S.plus S.unit0 B0 (.bin S.plus step.prem Cout) ->
    SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus step.concl Cout) (.bin S.plus (.bin alpha A B) C) ->
    ShallowSplitResult S A B alpha C (init.plusLen + 1)
  | .assocL r0 X Y Z => fun hr hn dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne X (.bin r0 Y Z) Cout A B C dConcl with
      | .matched ha0 dX dYZ dRest =>
          let init1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
              (.bin S.plus (.bin alpha (.bin alpha X Y) Z) C) :=
            appendPlusS init (.trans dPrem (.binCong S.plus (by rw [ha0]; exact .refl _) dRest))
          let res1 := recSplit hne init1 (by rw [plusLen_appendPlusS]; exact hlen)
          have hres1 : res1.phi1.plusLen + res1.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res1.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let res2 := recSplit hne res1.phi1
            (Nat.le_trans (nat_fst_le_of_sum_succ hres1) hlen)
          let Q1 := res2.Q1
          let Q2 := SAForm.bin (S.pol.negR alpha) res2.Q2 res1.Q2
          let sAssoc := allowsEqStep S (.assocR (S.pol.negR alpha) res2.Q1 res2.Q2 res1.Q2)
            (S.dualClosed.assoc_dual alpha (by rw [<- ha0]; exact hr))
          let psi' := (sAssoc.append
            (res2.psi.inCtx (.binL (S.pol.negR alpha) .hole res1.Q2))).append res1.psi
          let dY : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin alpha Y Z) Q2) (.bin S.plus B Q2) :=
            .binCong S.plus (by rw [<- ha0]; exact dYZ) (.refl Q2)
          let sJoin := unit1StrongDownJoin S hne Y res2.Q2 Z res1.Q2 res2.phi2 res1.phi2
          let phi1' := appendPlusS res2.phi1 (.binCong S.plus dX (.refl Q1))
          let phi2' := appendPlusS sJoin dY
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_appendPlusS res2.phi1 _, plusLen_appendPlusS sJoin dY,
              plusLen_unit1StrongDownJoin]
            exact nat_assoc_len_bound res2.hlen hres1
          ShallowSplitResult.mk Q1 Q2 psi' phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen (.eq (.assocL r0 X Y Z)) hr hn .hole
            dPrem dCout dC.symm
  | .assocR r0 X Y Z => fun hr hn dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne (.bin r0 X Y) Z Cout A B C dConcl with
      | .matched ha0 dXY dZ dRest =>
          let init1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
              (.bin S.plus (.bin alpha X (.bin alpha Y Z)) C) :=
            appendPlusS init (.trans dPrem (.binCong S.plus (by rw [ha0]; exact .refl _) dRest))
          let res1 := recSplit hne init1 (by rw [plusLen_appendPlusS]; exact hlen)
          have hres1 : res1.phi1.plusLen + res1.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res1.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let res2 := recSplit hne res1.phi2
            (Nat.le_trans (nat_snd_le_of_sum_succ hres1) hlen)
          let Q1 := SAForm.bin (S.pol.negR alpha) res1.Q1 res2.Q1
          let Q2 := res2.Q2
          let sAssoc := allowsEqStep S (.assocL (S.pol.negR alpha) res1.Q1 res2.Q1 res2.Q2)
            (S.dualClosed.assoc_dual alpha (by rw [<- ha0]; exact hr))
          let psi' := (sAssoc.append
            (res2.psi.inCtx (.binR (S.pol.negR alpha) res1.Q1 .hole))).append res1.psi
          let dX : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin alpha X Y) Q1) (.bin S.plus A Q1) :=
            .binCong S.plus (by rw [<- ha0]; exact dXY) (.refl Q1)
          let sJoin := unit1StrongDownJoin S hne X res1.Q1 Y res2.Q1 res1.phi1 res2.phi1
          let phi1' := appendPlusS sJoin dX
          let phi2' := appendPlusS res2.phi2 (.binCong S.plus dZ (.refl Q2))
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_appendPlusS sJoin dX, plusLen_appendPlusS res2.phi2 _,
              plusLen_unit1StrongDownJoin]
            exact nat_assocR_len_bound res2.hlen hres1
          ShallowSplitResult.mk Q1 Q2 psi' phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen (.eq (.assocR r0 X Y Z)) hr hn .hole
            dPrem dCout dC.symm
  | .comm r0 X Y => fun hr hn dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne Y X Cout A B C dConcl with
      | .matched ha0 dY dX dRest =>
          let init1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
              (.bin S.plus (.bin alpha X Y) C) :=
            appendPlusS init (.trans dPrem (.binCong S.plus (by rw [ha0]; exact .refl _) dRest))
          let res := recSplit hne init1 (by rw [plusLen_appendPlusS]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let sComm := allowsEqStep S (.comm (S.pol.negR alpha) res.Q2 res.Q1)
            (S.dualClosed.comm_dual alpha (by rw [<- ha0]; exact hr))
          let psi' := sComm.append res.psi
          let phi1' := appendPlusS res.phi2 (.binCong S.plus dY (.refl res.Q2))
          let phi2' := appendPlusS res.phi1 (.binCong S.plus dX (.refl res.Q1))
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_appendPlusS res.phi2 _, plusLen_appendPlusS res.phi1 _,
              Nat.add_comm res.phi2.plusLen res.phi1.plusLen]
            exact nat_le_succ_of_le hres
          ShallowSplitResult.mk res.Q2 res.Q1 psi' phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen (.eq (.comm r0 X Y)) hr hn .hole
            dPrem dCout dC.symm
  | .unitIntroR r0 u X => fun hr hn dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_step_ne_plus S hv hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne X (.const u) Cout A B C dConcl with
      | .matched ha0 dX dU dRest =>
          let Q1 := Cout
          let Q2 := SAForm.const (S.negU u)
          let sElim := allowsEqStep S (.unitElimR (S.pol.negR alpha) (S.negU u) Cout)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual alpha u (by rw [<- ha0]; exact hv)))
          let phi1' := appendPlusS init (.trans dPrem (.binCong S.plus dX (.refl Cout)))
          let dComp : SAPlusDeriv S.eqSpec S.plus S.unit0 (.const S.unit1) (.bin S.plus B Q2) :=
            .trans (.symm (.constAssign u (S.negU u) S.unit1 (S.const_comp u)))
              (.binCong S.plus dU (.refl Q2))
          let phi2' := baseS S dComp
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_appendPlusS, plusLen_baseS, Nat.add_zero]
            exact Nat.le_refl _
          ShallowSplitResult.mk Q1 Q2 (appendPlusS sElim dRest) phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen (.eq (.unitIntroR r0 u X)) hr hn .hole
            dPrem dCout dC.symm
  | .unitIntroL r0 u X => fun hr hn dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_step_ne_plus S hv hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne (.const u) X Cout A B C dConcl with
      | .matched ha0 dU dX dRest =>
          let Q1 := SAForm.const (S.negU u)
          let Q2 := Cout
          let sElim := allowsEqStep S (.unitElimL (S.pol.negR alpha) (S.negU u) Cout)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual alpha u (by rw [<- ha0]; exact hv)))
          let dComp : SAPlusDeriv S.eqSpec S.plus S.unit0 (.const S.unit1) (.bin S.plus A Q1) :=
            .trans (.symm (.constAssign u (S.negU u) S.unit1 (S.const_comp u)))
              (.binCong S.plus dU (.refl Q1))
          let phi1' := baseS S dComp
          let phi2' := appendPlusS init (.trans dPrem (.binCong S.plus dX (.refl Cout)))
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_baseS, plusLen_appendPlusS, Nat.zero_add]
            exact Nat.le_refl _
          ShallowSplitResult.mk Q1 Q2 (appendPlusS sElim dRest) phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen (.eq (.unitIntroL r0 u X)) hr hn .hole
            dPrem dCout dC.symm
  | .unitElimR r0 u X => fun hr hn dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_step_ne_plus S hv hn
      match saPlusDerivSplitPlusTwo S.plus_assoc S.plus_comm S.unit0_of_plus hne dConcl with
      | .inRight Cout' dCout' dC =>
          splitResidualStep S recSplit hne init hlen (.eq (.unitElimR r0 u X)) hr hn .hole
            dPrem dCout' dC
      | .inLeft X' dX dC =>
          let initR := appendPlusS init dPrem
          let resR := recSplit hr0 initR (by rw [plusLen_appendPlusS]; exact hlen)
          have hresR : resR.phi1.plusLen + resR.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans resR.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let dPhi1R : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus X resR.Q1) (.bin S.plus (.bin alpha A B) (.bin S.plus X' resR.Q1)) :=
            .trans (.binCong S.plus dX (.refl resR.Q1))
              (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) X' resR.Q1)
          let resA := recSplit hne (appendPlusS resR.phi1 dPhi1R)
            (by rw [plusLen_appendPlusS]; exact Nat.le_trans (nat_fst_le_of_sum_succ hresR) hlen)
          have hresA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resR.phi1.plusLen :=
            Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusS resR.phi1 _))
          let sIntro := (allowsEqStep S (.unitIntroR (S.pol.negR r0) (S.negU u) resR.Q1)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual r0 u hv))).inCtx (.binR S.plus X' .hole)
          let sDual := (dualUnitSeqDeriv S u resR.Q2 resR.phi2).inCtx
            (.binR S.plus X' (.binR (S.pol.negR r0) resR.Q1 .hole))
          let sPsiR := resR.psi.inCtx (.binR S.plus X' .hole)
          let psi' := appendPlusS (((resA.psi.append sIntro).append sDual).append sPsiR) dC
          ShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
            (nat_le_succ_of_le (Nat.le_trans hresA (nat_fst_le_of_sum_succ hresR)))
  | .unitElimL r0 u X => fun hr hn dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_step_ne_plus S hv hn
      match saPlusDerivSplitPlusTwo S.plus_assoc S.plus_comm S.unit0_of_plus hne dConcl with
      | .inRight Cout' dCout' dC =>
          splitResidualStep S recSplit hne init hlen (.eq (.unitElimL r0 u X)) hr hn .hole
            dPrem dCout' dC
      | .inLeft X' dX dC =>
          let initR := appendPlusS init dPrem
          let resR := recSplit hr0 initR (by rw [plusLen_appendPlusS]; exact hlen)
          have hresR : resR.phi1.plusLen + resR.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans resR.hlen (Nat.le_of_eq (plusLen_appendPlusS init _))
          let dPhi2R : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus X resR.Q2) (.bin S.plus (.bin alpha A B) (.bin S.plus X' resR.Q2)) :=
            .trans (.binCong S.plus dX (.refl resR.Q2))
              (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) X' resR.Q2)
          let resA := recSplit hne (appendPlusS resR.phi2 dPhi2R)
            (by rw [plusLen_appendPlusS]; exact Nat.le_trans (nat_snd_le_of_sum_succ hresR) hlen)
          have hresA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resR.phi2.plusLen :=
            Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusS resR.phi2 _))
          let sIntro := (allowsEqStep S (.unitIntroL (S.pol.negR r0) (S.negU u) resR.Q2)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual r0 u hv))).inCtx (.binR S.plus X' .hole)
          let sDual := (dualUnitSeqDeriv S u resR.Q1 resR.phi1).inCtx
            (.binR S.plus X' (.binL (S.pol.negR r0) .hole resR.Q2))
          let sPsiR := resR.psi.inCtx (.binR S.plus X' .hole)
          let psi' := appendPlusS (((resA.psi.append sIntro).append sDual).append sPsiR) dC
          ShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
            (nat_le_succ_of_le (Nat.le_trans hresA (nat_snd_le_of_sum_succ hresR)))
  | .constAssignBwd v r0 w u => fun hr hn dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne (.const v) (.const w) Cout A B C dConcl with
      | .matched ha0 dV dW dRest =>
          let Q1 := SAForm.const (S.negU v)
          let Q2 := SAForm.const (S.negU w)
          let phi1' := baseS S (.trans (.symm (.constAssign v (S.negU v) S.unit1 (S.const_comp v)))
            (.binCong S.plus dV (.refl Q1)))
          let phi2' := baseS S (.trans (.symm (.constAssign w (S.negU w) S.unit1 (S.const_comp w)))
            (.binCong S.plus dW (.refl Q2)))
          let sFwd := allowsEqStep S
            (.constAssignFwd (S.negU v) (S.pol.negR alpha) (S.negU w) (S.negU u))
            (S.dualClosed.constAssign_dual v alpha w u (by rw [<- ha0]; exact hr))
          let sDual := dualUnitSeqDeriv S u Cout (appendPlusS init dPrem)
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_baseS, plusLen_baseS]
            exact Nat.succ_le_succ (Nat.zero_le init.plusLen)
          ShallowSplitResult.mk Q1 Q2 (appendPlusS (sFwd.append sDual) dRest) phi1' phi2' hbound
      | .inResidual Crem dC dCout =>
          splitResidualStep S recSplit hne init hlen (.eq (.constAssignBwd v r0 w u)) hr hn .hole
            dPrem dCout dC.symm
  | .constAssignFwd v r0 w u => fun hr hn dPrem dConcl =>
      shallowSplitConstConcl S recSplit hne init hlen (.eq (.constAssignFwd v r0 w u))
        hr hn u rfl dPrem dConcl
  | .constIdFwd u v => fun hr hn dPrem dConcl =>
      shallowSplitConstConcl S recSplit hne init hlen (.eq (.constIdFwd u v))
        hr hn v rfl dPrem dConcl
  | .constIdBwd u v => fun hr hn dPrem dConcl =>
      shallowSplitConstConcl S recSplit hne init hlen (.eq (.constIdBwd u v))
        hr hn u rfl dPrem dConcl

/-- Inductive auxiliary driver for `Theorem 3.7` indexed by `n >= phi.plusLen`. -/
def shallowSplitSeqAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) :
    (n : Nat) -> {A B C : SAForm U R} -> {alpha : R} ->
    Ne alpha S.plus ->
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C)) ->
    phi.plusLen <= n -> ShallowSplitResult S A B alpha C phi.plusLen
  | 0, A, B, C, alpha, hne, phi, hle =>
      False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (proofNonPlusPlusLenPos S hne A B C phi) hle))
  | n' + 1, A, B, C, alpha, hne, phi, hle =>
      match hphi : phi with
      | .base heq => False.elim (saPlusDeriv_const_ne_bin_sum S.unit1 hne A B C heq)
      | .snoc init ctx r hr hn hp hc heq =>
          have hinit : init.plusLen <= n' :=
            Nat.le_of_succ_le_succ (by simpa only [hphi, SeqDeriv.plusLen] using hle)
          let recFn : SplitRec S n' :=
            fun hne' phi' hle' => shallowSplitSeqAux S n' hne' phi' hle'
          have hp0 : _ = ctx.fill (r.prem S.pol) := hp
          have hc0 : _ = ctx.fill (r.concl S.pol) := hc
          have heq0 : SAPlusDeriv S.eqSpec S.plus S.unit0 _ (.bin S.plus (.bin alpha A B) C) := heq
          have hn0 : r.isPlusRule S.plus S.unit0 = false := hn
          match splitCtxNonPlus S.plus ctx with
          | .inr decomp =>
              shallowSplitOuterNonPlus S recFn hne init hinit ctx r hr hn0 hp0 hc0 heq0 decomp
          | .inl hpure =>
              let Cout := ctx.fill (.const S.unit0)
              match r, hr, hn0, hp0, hc0 with
              | .up _ _ _ _ _ _, hr, _, _, _ =>
                  False.elim (by rw [S.allows_up_false] at hr; cases hr)
              | .down gamma beta P Q R0 T, hr, _, hp0, hc0 =>
                  let dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0
                      _ (.bin S.plus ((SARule.down gamma beta P Q R0 T).prem S.pol) Cout) :=
                    SAPlusDeriv.cast hp0.symm rfl
                      (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                        ctx hpure ((SARule.down gamma beta P Q R0 T).prem S.pol))
                  let dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus ((SARule.down gamma beta P Q R0 T).concl S.pol) Cout)
                      (.bin S.plus (.bin alpha A B) C) :=
                    (SAPlusDeriv.cast rfl hc0.symm
                      (.symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                        ctx hpure ((SARule.down gamma beta P Q R0 T).concl S.pol)))).trans heq0
                  shallowSplitDown S recFn hne init hinit gamma beta P Q R0 T hr dPrem dConcl
              | .eq step, hr, hn0, hp0, hc0 =>
                  let dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0
                      _ (.bin S.plus step.prem Cout) :=
                    SAPlusDeriv.cast hp0.symm rfl
                      (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                        ctx hpure step.prem)
                  let dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus step.concl Cout) (.bin S.plus (.bin alpha A B) C) :=
                    (SAPlusDeriv.cast rfl hc0.symm
                      (.symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                        ctx hpure step.concl))).trans heq0
                  shallowSplitEq S recFn hne init hinit step hr hn0 dPrem dConcl

/-- **Theorem 3.7 (Shallow Splitting, Sequential Form):** For any connective `alpha != plus`
and any sequential proof `phi : |- (A alpha B) + C`, constructs `Q1, Q2`, `psi : Q1 alpha^- Q2 ->
C`, `phi1 : |- A + Q1`, and `phi2 : |- B + Q2` with `|phi1|_+ + |phi2|_+ + 1 <= |phi|_+`. -/
def thm3_7_shallowSplittingSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {A B C : SAForm U R} {alpha : R}
    (hne : Ne alpha S.plus)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C)) :
    ShallowSplitResult S A B alpha C phi.plusLen :=
  shallowSplitSeqAux S phi.plusLen hne phi (Nat.le_refl phi.plusLen)

/-- Open-deduction witness produced by **Theorem 3.7 (Shallow Splitting)**. -/
structure ShallowSplitDerivResult {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (A B : SAForm U R) (alpha : R) (C : SAForm U R)
    (n : Nat) : Type where
  -- Left splitting context `Q1`.
  Q1 : SAForm U R
  -- Right splitting context `Q2`.
  Q2 : SAForm U R
  -- Open-deduction derivation `Q1 alpha^- Q2 -> C`.
  psi : SADeriv S.toSASystem (.bin (S.pol.negR alpha) Q1 Q2) C
  -- Open-deduction proof `1 -> A + Q1`.
  phi1 : SAProof S.toSASystem (.bin S.plus A Q1)
  -- Open-deduction proof `1 -> B + Q2`.
  phi2 : SAProof S.toSASystem (.bin S.plus B Q2)
  -- Strong `+`-length bound `|phi1|_+ + |phi2|_+ + 1 <= n` (`<= n - 1`).
  hlen : phi1.plusLen S.unit0 + phi2.plusLen S.unit0 + 1 <= n

private theorem sad_plusLen_cast {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} (zero : U) {A1 A2 B1 B2 : SAForm U R}
    (h1 : A1 = A2) (h2 : B1 = B2) (d : SADeriv sys A1 B1) :
    (d.cast h1 h2).plusLen zero = d.plusLen zero := by
  subst h1; subst h2; rfl

private theorem sad_comp_form {U R : Type} [DecidableEq U] {sys : SASystem U R}
    {A B : SAForm U R} (d : SADeriv sys A B) :
    d.comp (.form B) = d := by
  cases d <;> simp only [SADeriv.comp]

private theorem sad_comp_infer {U R : Type} [DecidableEq U] {sys : SASystem U R}
    {A B C : SAForm U R} (r : SARule U R) (hr : sys.allows r = true)
    (p1 : SADeriv sys A (r.prem sys.pol)) (p2 : SADeriv sys (r.concl sys.pol) B)
    (d2 : SADeriv sys B C) :
    (SADeriv.infer r hr p1 p2).comp d2 = .infer r hr p1 (p2.comp d2) := by
  cases d2 with
  | form => rw [sad_comp_form, sad_comp_form]
  | infer _ _ _ _ => simp only [SADeriv.comp]
  | hcomp _ _ _ => simp only [SADeriv.comp]

private theorem sad_plusLen_comp {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} (zero : U) :
    {A B C : SAForm U R} -> (d1 : SADeriv sys A B) -> (d2 : SADeriv sys B C) ->
    (d1.comp d2).plusLen zero = d1.plusLen zero + d2.plusLen zero
  | _, _, _, .form _, d2 => by simp only [SADeriv.comp, SADeriv.plusLen, Nat.zero_add]
  | _, _, _, .infer r hr p1 p2, d2 => by
      have ih := sad_plusLen_comp zero p2 d2
      rw [sad_comp_infer]
      simp only [SADeriv.plusLen, ih]
      rw [<- Nat.add_assoc (p1.plusLen zero) (p2.plusLen zero) (d2.plusLen zero)]
      exact Nat.add_right_comm _ _ _
  | _, _, _, .hcomp _ _ _, .form _ => by
      simp only [SADeriv.comp, SADeriv.plusLen, Nat.add_zero]
  | _, _, _, .hcomp r1 a1 a2, .infer r hr p1 p2 => by
      have ih := sad_plusLen_comp zero (.hcomp r1 a1 a2) p1
      simp only [SADeriv.comp, SADeriv.plusLen] at ih |-
      rw [ih, Nat.add_assoc (a1.plusLen zero + a2.plusLen zero) (p1.plusLen zero) (p2.plusLen zero),
        Nat.add_assoc]
  | _, _, _, .hcomp r a1 a2, .hcomp _ b1 b2 => by
      have ih1 := sad_plusLen_comp zero a1 b1
      have ih2 := sad_plusLen_comp zero a2 b2
      simp only [SADeriv.comp, SADeriv.plusLen]
      rw [ih1, ih2]
      rw [Nat.add_assoc, Nat.add_left_comm (b1.plusLen zero) (a2.plusLen zero), <- Nat.add_assoc]

private theorem sad_plusLen_inCtx {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} (zero : U) (K : SACtx U R) {A B : SAForm U R} (d : SADeriv sys A B) :
    (SADeriv.inCtx K d).plusLen zero = d.plusLen zero := by
  induction K with
  | hole => rfl
  | binL r K R0 ih =>
      dsimp only [SADeriv.inCtx, SADeriv.plusLen]
      rw [ih, Nat.add_zero]
  | binR r L0 K ih =>
      dsimp only [SADeriv.inCtx, SADeriv.plusLen]
      rw [ih, Nat.zero_add]

private theorem plusLen_plusDerivToSADerivBoth {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    (hass : sys.eqSpec.isAssoc sys.plus = true)
    (hcom : sys.eqSpec.isComm sys.plus = true)
    (hu : sys.eqSpec.unitOf sys.plus = some zero) :
    {A B : SAForm U R} -> (d : SAPlusDeriv sys.eqSpec sys.plus zero A B) ->
    (SeqDeriv.plusDerivToSADerivBoth hass hcom hu d).1.plusLen zero = 0 /\
    (SeqDeriv.plusDerivToSADerivBoth hass hcom hu d).2.plusLen zero = 0
  | _, _, .refl _ => And.intro rfl rfl
  | _, _, .symm d =>
      let ih := plusLen_plusDerivToSADerivBoth hass hcom hu d
      And.intro ih.2 ih.1
  | _, _, .trans d1 d2 =>
      let ih1 := plusLen_plusDerivToSADerivBoth hass hcom hu d1
      let ih2 := plusLen_plusDerivToSADerivBoth hass hcom hu d2
      And.intro (by
        dsimp only [SeqDeriv.plusDerivToSADerivBoth]
        rw [sad_plusLen_comp, ih1.1, ih2.1])
        (by
        dsimp only [SeqDeriv.plusDerivToSADerivBoth]
        rw [sad_plusLen_comp, ih2.2, ih1.2])
  | _, _, .binCong _ d1 d2 =>
      let ih1 := plusLen_plusDerivToSADerivBoth hass hcom hu d1
      let ih2 := plusLen_plusDerivToSADerivBoth hass hcom hu d2
      And.intro (by dsimp only [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen]; rw [ih1.1, ih2.1])
        (by dsimp only [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen]; rw [ih1.2, ih2.2])
  | _, _, .assoc _ _ _ _ =>
      And.intro (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
        (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
  | _, _, .comm _ _ _ =>
      And.intro (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
        (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
  | _, _, .unitR _ _ =>
      And.intro (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
        (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
  | _, _, .unitL _ _ =>
      And.intro (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
        (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
  | _, _, .constAssign _ _ _ _ =>
      And.intro (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])
        (by simp [SeqDeriv.plusDerivToSADerivBoth, SADeriv.plusLen, SARule.isPlusRule,
        SAEqStep.isPlusStep])

/-- Converting a sequential `SeqDeriv` back to open-deduction `SADeriv` preserves `|phi|_+`
identically. -/
theorem plusLen_toSADeriv {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    (hass : sys.eqSpec.isAssoc sys.plus = true)
    (hcom : sys.eqSpec.isComm sys.plus = true)
    (hu : sys.eqSpec.unitOf sys.plus = some zero) :
    {A B : SAForm U R} -> (s : SeqDeriv sys zero A B) ->
    (s.toSADeriv hass hcom hu).plusLen zero = s.plusLen
  | _, _, .base heq => by
      simp only [SeqDeriv.toSADeriv, SeqDeriv.plusLen]
      exact (plusLen_plusDerivToSADerivBoth hass hcom hu heq).1
  | _, _, .snoc init ctx r _ hn _ _ heq => by
      have ih := plusLen_toSADeriv hass hcom hu init
      have ht := (plusLen_plusDerivToSADerivBoth hass hcom hu heq).1
      simp only [SeqDeriv.toSADeriv, SeqDeriv.plusLen, sad_plusLen_comp, sad_plusLen_cast,
        sad_plusLen_inCtx, ih, ht, SADeriv.plusLen, hn]
      simp

/-- **Theorem 3.7 (Shallow Splitting, Open Deduction):** Lifts `thm3_7_shallowSplittingSeq` to
arbitrary open-deduction proofs `SADeriv`, preserving `|phi1|_+ + |phi2|_+ + 1 <= |phi|_+`. -/
def thm3_7_shallowSplitting {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {A B C : SAForm U R} {alpha : R}
    (hne : Ne alpha S.plus)
    (phi : SAProof S.toSASystem (.bin S.plus (.bin alpha A B) C)) :
    ShallowSplitDerivResult S A B alpha C (phi.plusLen S.unit0) :=
  let seqPhi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C) :=
    phi.toSeq
  let res := thm3_7_shallowSplittingSeq S hne seqPhi
  let phi1' := res.phi1.toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus
  let phi2' := res.phi2.toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus
  let psi' := res.psi.toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus
  have hp1 : phi1'.plusLen S.unit0 = res.phi1.plusLen :=
    plusLen_toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus res.phi1
  have hp2 : phi2'.plusLen S.unit0 = res.phi2.plusLen :=
    plusLen_toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus res.phi2
  have hbound : phi1'.plusLen S.unit0 + phi2'.plusLen S.unit0 + 1 <= phi.plusLen S.unit0 := by
    rw [hp1, hp2, <- SADeriv.plusLen_toSeq S.unit0 phi]
    exact res.hlen
  ShallowSplitDerivResult.mk res.Q1 res.Q2 psi' phi1' phi2' hbound

/-! ## Section 4: Concrete Witnesses and `[ATG17-E1..E2]` Negative Controls -/

/-- **`[ATG17-E1]` Concrete Non-Self-Dual Weak Witness (`SAKS`):** Applying `downStrongOrWeakJoin`
on the non-self-dual weak connective `.or` (`negR .or = .and != .or`) produces a valid `SeqDeriv`
from `(Q .or Q1') .and (T .or Q2')` to `(Q .or T) .or (Q1' .and Q2')` of `+`-length `1`. -/
def erratum_e1_saks_weak_join_witness (Q Q1' T Q2' : SAForm Bool SAKSConn) :
    SeqDeriv SAKSConn.splittable.toSASystem false
      (.bin .and (.bin .or Q Q1') (.bin .or T Q2'))
      (.bin .or (.bin .or Q T) (.bin .and Q1' Q2')) :=
  downStrongOrWeakJoin SAKSConn.splittable .or Q Q1' T Q2'

/-- **`[ATG17-E1]` Negative Control (`SAKS`):** Without `+`-commutation, applying `down .and .or`
directly to `(Q .or Q1') .and (T .or Q2')` yields `(Q .and T) .or (Q1' .or Q2')`, which evaluates
to `false` at `(Q = true, Q1' = false, T = false, Q2' = false)` whereas the required conclusion
`(Q .or T) .or (Q1' .and Q2')` evaluates to `true`. -/
theorem erratum_e1_uncommuted_unsound_nc :
    SAKSConn.evalBool (fun _ => false)
      ((SARule.down .and .or (.const true) (.const false) (.const false) (.const false)).concl
        SAKSConn.polarity) = false /\
    SAKSConn.evalBool (fun _ => false)
      (.bin .or (.bin .or (.const true) (.const false)) (.bin .and (.const false) (.const false)))
      = true :=
  And.intro rfl rfl

private theorem saks_unitIntro_and_valid :
    (SAEqStep.unitIntroR .and true (.const true)).isValid SAKSConn.splittable.eqSpec = true :=
  rfl

private theorem saks_unitIntro_and_nonPlus :
    (SAEqStep.unitIntroR .and true (.const true)).isPlusStep
      SAKSConn.splittable.toSASystem.plus false = false :=
  rfl

private def saks_phi1Step :
    SeqDeriv SAKSConn.splittable.toSASystem false
      (.const true) (.bin .or (.bin .and (.const true) (.const true)) (.const false)) :=
  appendPlusS
    (allowsEqStep SAKSConn.splittable (.unitIntroR .and true (.const true))
      saks_unitIntro_and_valid)
    (.symm (.unitR SAKSConn.splittable.unit0_of_plus _))

private theorem plusLen_saks_phi1Step : saks_phi1Step.plusLen = 1 :=
  (plusLen_appendPlusS _ _).trans
    (plusLen_allowsEqStep_of_nonPlus SAKSConn.splittable _
      saks_unitIntro_and_valid saks_unitIntro_and_nonPlus)

/-- **`[ATG17-E2]` Concrete Length-1 Unit Witness (`SAKS`):** A minimal `|phi|_+ = 1` proof of
`((true .and true) .or false)` from `true` splits via `thm3_7_shallowSplittingSeq` with
`phi1.plusLen = 0`, `phi2.plusLen = 0`, and `phi1.plusLen + phi2.plusLen + 1 <= 1`. -/
def erratum_e2_len1_saks_unit_witness :
    ShallowSplitResult SAKSConn.splittable (.const true) (.const true) .and (.const false) 1 :=
  ShallowSplitResult.castLen plusLen_saks_phi1Step
    (thm3_7_shallowSplittingSeq SAKSConn.splittable (alpha := .and)
      (fun h => by cases h) saks_phi1Step)

/-- Verification that the minimal `|phi|_+ = 1` splitting produces `0`-length branch proofs. -/
theorem erratum_e2_len1_witness_lengths :
    erratum_e2_len1_saks_unit_witness.phi1.plusLen = 0 /\
    erratum_e2_len1_saks_unit_witness.phi2.plusLen = 0 := by
  have hb : erratum_e2_len1_saks_unit_witness.phi1.plusLen +
      erratum_e2_len1_saks_unit_witness.phi2.plusLen + 1 <= 1 :=
    erratum_e2_len1_saks_unit_witness.hlen
  have hz : erratum_e2_len1_saks_unit_witness.phi1.plusLen +
      erratum_e2_len1_saks_unit_witness.phi2.plusLen = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hb)
  exact Nat.add_eq_zero_iff.mp hz

/-- **`[ATG17-E2]` Negative Controls (`SAKS` & `SABVU`):**
1. No `SeqDeriv` with `plusLen = 0` (`=+`-only) can derive `(A .and B) .or C` from `true` in `SAKS`.
2. In `SABVU` (Cases `(13)-(14)`), the unit of `alpha = .seq` is `.circ`, which is distinct from
   `unitOf .par = .bot` (`unitOf .seq != unitOf .par`). -/
theorem erratum_e2_zero_len_impossible_and_sabvu_unit_nc (A B C : SAForm Bool SAKSConn)
    (phi : SeqDeriv SAKSConn.splittable.toSASystem false
      (.const true) (.bin .or (.bin .and A B) C)) :
    1 <= phi.plusLen /\ Ne (BVConn.sabvuSplittable.eqSpec.unitOf .seq)
      (BVConn.sabvuSplittable.eqSpec.unitOf .par) :=
  And.intro (proofNonPlusPlusLenPos SAKSConn.splittable (fun h => by cases h) A B C phi)
    (fun h => by cases h)

end PNP.AlerTubellaG17
