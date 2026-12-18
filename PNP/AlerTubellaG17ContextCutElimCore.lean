/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlerTubellaG17ShallowSplittingCore

/-!
# Subatomic Proof Systems: Context Reduction and Cut Admissibility (`Thm. 3.10`, `Cor. 3.12`)

This module formalizes Section 3.2 (`Theorem 3.10`, `Definition 3.11`, `Corollary 3.12`, and
`Example 3.13`) of Andrea Aler Tubella and Alessio Guglielmi, *"Subatomic Proof Systems:
Splittable Systems"*, *ACM Transactions on Computational Logic* 19(1), Article 4 (2018),
`doi:10.1145/3173544` (`arXiv:1703.10258v2`), directly over `PNP.AlerTubellaG17ShallowSplittingCore`
with zero external imports and zero `Classical.choice`.

## Main Components

1. **Weak-Aware Context Join and Equality-Only Soundness:**
   - `downStrongCtxJoin` repairs the `[ATG17-E1]` weak non-self-dual commutation omission inside
     the inductive step of `Theorem 3.10` and `Corollary 3.12`.
   - `seqDeriv_isEqOnly_toSAEq` converts any equality-only sequential derivation into `SAEq`,
     certifying `IsProvableCtx S H` (`H{1} = 1`).
2. **Context Reduction (`thm3_10_contextReductionSeq`, `thm3_10_contextReduction`):**
   - For any `K : SACtx U R`, formula `A`, and proof `|- K.fill A`, constructively builds `Q`,
     provable context `H`, `zeta : |- A + Q`, and uniform derivation `chi Z : H{Z + Q} -> K{Z}`.
3. **Cut Rule (`cutSASystem`, `Def. 3.11`) and Cut Elimination (`Cor. 3.12`):**
   - `cor3_12_cutAdmissibilitySeq` eliminates any single cut `up S.times r` (`r != plus`) in any
     deep context `K`; `plusUpCutAdmissibilitySeq` eliminates `up S.times S.plus`; `elimCutsSeq`
     and `elimCuts` eliminate all Definition 3.11 cuts from any `cutSASystem` proof.
4. **Concrete Systems (`Ex. 3.13`) and Negative Controls:**
   - Certifies cut elimination for `SAKS`, `SAMLLS`, `SABVU`, and `SABV`, plus `[ATG17-E1]`
     weak-context commutation and semantic unprovability negative controls.
-/

set_option autoImplicit false

namespace PNP.AlerTubellaG17

/-! ## Section 1: Weak-Aware Context Join and Equality-Only Helpers -/

private theorem allowsEqC {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {step : SAEqStep U R} (h : step.isValid S.eqSpec = true) :
    S.toSASystem.allows (.eq step) = true := h

private def allowsEqStepC {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    SeqDeriv S.toSASystem S.unit0 step.prem step.concl :=
  SeqDeriv.ofEqStep step (allowsEqC S h) (step.isPlusStep S.toSASystem.plus S.unit0) rfl

private theorem plusLen_allowsEqStepC_le {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    (allowsEqStepC S step h).plusLen <= 1 := by
  dsimp only [allowsEqStepC]
  rw [SeqDeriv.plusLen_ofEqStep]
  cases step.isPlusStep S.toSASystem.plus S.unit0
  . exact Nat.le_refl 1
  . exact Nat.zero_le 1

private theorem isEqOnly_allowsEqStepC {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    (allowsEqStepC S step h).isEqOnly = true := by
  dsimp only [allowsEqStepC]
  exact SeqDeriv.isEqOnly_ofEqStep step (allowsEqC S h) _ rfl

private def appendPlusSC {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    SeqDeriv S.toSASystem S.unit0 A C :=
  s.appendPlus h

@[simp] private theorem plusLen_appendPlusSC {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    (appendPlusSC s h).plusLen = s.plusLen :=
  SeqDeriv.plusLen_appendPlus s h

@[simp] private theorem isEqOnly_appendPlusSC {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    (appendPlusSC s h).isEqOnly = s.isEqOnly :=
  SeqDeriv.isEqOnly_appendPlus s h

private def prependPlusSC {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B)
    (s : SeqDeriv S.toSASystem S.unit0 B C) :
    SeqDeriv S.toSASystem S.unit0 A C :=
  SeqDeriv.prependPlus h s

@[simp] private theorem plusLen_prependPlusSC {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B)
    (s : SeqDeriv S.toSASystem S.unit0 B C) :
    (prependPlusSC h s).plusLen = s.plusLen := by
  dsimp only [prependPlusSC]
  exact SeqDeriv.plusLen_prependPlus h s

private def unit1StrongIntroStepCAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (b : Bool) -> S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b ->
    SeqDeriv S.toSASystem S.unit0
      (.const S.unit1) (.bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1))
  | true, hca => allowsEqStepC S (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca
  | false, hca =>
      let hu : S.eqSpec.unitOf (S.pol.strongOf r) = some S.unit1 := by
        rcases S.unit1_strong_self r with h1 | h2
        . rw [h1] at hca; cases hca
        . exact h2
      allowsEqStepC S (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1)) (beq_iff_eq.mpr hu)

/-- Constructive equality-only derivation `1 -> 1 (strongOf r) 1` in `S.toSASystem`. -/
def unit1StrongIntroSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    SeqDeriv S.toSASystem S.unit0
      (.const S.unit1) (.bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1)) :=
  unit1StrongIntroStepCAux S r
    (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

private theorem isEqOnly_unit1StrongIntroStepCAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (b : Bool) -> (hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b) ->
    (unit1StrongIntroStepCAux S r b hca).isEqOnly = true
  | true, hca =>
      isEqOnly_allowsEqStepC S (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca
  | false, hca =>
      isEqOnly_allowsEqStepC S (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1))
        (beq_iff_eq.mpr (by
          rcases S.unit1_strong_self r with h1 | h2
          . rw [h1] at hca; cases hca
          . exact h2))

/-- `unit1StrongIntroSeq` uses exclusively equality steps (`isEqOnly = true`). -/
@[simp] theorem isEqOnly_unit1StrongIntroSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (unit1StrongIntroSeq S r).isEqOnly = true :=
  isEqOnly_unit1StrongIntroStepCAux S r
    (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

private theorem plusLen_unit1StrongIntroStepCAux_le {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (b : Bool) -> (hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b) ->
    (unit1StrongIntroStepCAux S r b hca).plusLen <= 1
  | true, hca =>
      plusLen_allowsEqStepC_le S (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca
  | false, hca =>
      plusLen_allowsEqStepC_le S (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1))
        (beq_iff_eq.mpr (by
          rcases S.unit1_strong_self r with h1 | h2
          . rw [h1] at hca; cases hca
          . exact h2))

/-- `unit1StrongIntroSeq` has `+`-length at most `1`. -/
theorem plusLen_unit1StrongIntroSeq_le {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (unit1StrongIntroSeq S r).plusLen <= 1 :=
  plusLen_unit1StrongIntroStepCAux_le S r
    (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

private def downStrongCtxJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) (Q Q1' T Q2' : SAForm U R) :
    (b : Bool) -> S.pol.isStrong r = b ->
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.strongOf r) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
      (.bin S.plus (.bin r Q T) (.bin (S.pol.negR r) Q1' Q2'))
  | true, hrs =>
      let hsr : S.pol.strongOf r = r := (S.pol.strong_eval hrs).1
      let hwr : S.pol.weakOf r = S.pol.negR r := (S.pol.strong_eval hrs).2
      (SeqDeriv.singleRule (.down r S.plus Q Q1' T Q2')
        (S.allows_down _ _ _ _ _) rfl).cast
        (by dsimp only [SplittableSystem.toSASystem, SARule.prem]; rw [hsr])
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwr])
  | false, hrs =>
      let hrw := S.pol.isWeak_of_not_isStrong hrs
      let hwnr : S.pol.weakOf (S.pol.negR r) = r := by
        have hsn : S.pol.isStrong (S.pol.negR r) = true := by
          rw [S.pol.isStrong_negR]; exact hrw.1
        rw [(S.pol.strong_eval hsn).2, S.pol.negR_invol]
      let sPre : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin (S.pol.strongOf r) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
          (.bin (S.pol.negR r) (.bin S.plus Q1' Q) (.bin S.plus Q2' T)) :=
        SAPlusDeriv.cast (by rw [hrw.2.1]) rfl
          (.binCong (S.pol.negR r) (SAPlusDeriv.comm S.plus_comm Q Q1')
            (SAPlusDeriv.comm S.plus_comm T Q2'))
      let sStep := (SeqDeriv.singleRule (.down (S.pol.negR r) S.plus Q1' Q Q2' T)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwnr])
      let sPost : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin (S.pol.negR r) Q1' Q2') (.bin r Q T))
          (.bin S.plus (.bin r Q T) (.bin (S.pol.negR r) Q1' Q2')) :=
        SAPlusDeriv.comm S.plus_comm _ _
      appendPlusSC (prependPlusSC sPre sStep) sPost

/-- `[ATG17-E1]` Weak-aware down-join helper for `Theorem 3.10` and `Corollary 3.12`:
builds `(Q + Q1') (strongOf r) (T + Q2') -> (Q r T) + (Q1' (negR r) Q2')` of exact `+`-length
`1` for any connective `r` (strong, self-dual, or weak non-self-dual). -/
def downStrongCtxJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) (Q Q1' T Q2' : SAForm U R) :
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.strongOf r) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
      (.bin S.plus (.bin r Q T) (.bin (S.pol.negR r) Q1' Q2')) :=
  downStrongCtxJoinAux S r Q Q1' T Q2' (S.pol.isStrong r) rfl

private theorem plusLen_downStrongCtxJoinAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) (Q Q1' T Q2' : SAForm U R) :
    (b : Bool) -> (hb : S.pol.isStrong r = b) ->
    (downStrongCtxJoinAux S r Q Q1' T Q2' b hb).plusLen = 1
  | true, _ => by
      simp only [downStrongCtxJoinAux, SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]
  | false, _ => by
      simp only [downStrongCtxJoinAux, plusLen_appendPlusSC, plusLen_prependPlusSC,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]

/-- `downStrongCtxJoin` always has exact `+`-length `1`. -/
@[simp] theorem plusLen_downStrongCtxJoin {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) (Q Q1' T Q2' : SAForm U R) :
    (downStrongCtxJoin S r Q Q1' T Q2').plusLen = 1 :=
  plusLen_downStrongCtxJoinAux S r Q Q1' T Q2' (S.pol.isStrong r) rfl

/-- Any equality-only `SeqDeriv` induces a propositional `SAEq` proof between its endpoints. -/
theorem seqDeriv_isEqOnly_toSAEq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) :
    {A B : SAForm U R} -> (s : SeqDeriv S.toSASystem S.unit0 A B) ->
    s.isEqOnly = true -> SAEq S.eqSpec S.negU S.pol.negR A B
  | _, _, .base h, _ => h.toSAEq
  | _, _, .snoc init ctx rule hr _ hp hc htail, heq => by
      simp only [SeqDeriv.isEqOnly, Bool.and_eq_true] at heq
      have hinit := seqDeriv_isEqOnly_toSAEq S init heq.1
      have hstep : SAEq S.eqSpec S.negU S.pol.negR
          (ctx.fill (rule.prem S.pol)) (ctx.fill (rule.concl S.pol)) := by
        cases rule with
        | down _ _ _ _ _ _ | up _ _ _ _ _ _ => cases heq.2
        | eq step => exact SAEq.inCtx ctx (step.toSAEq hr)
      subst hp
      subst hc
      exact .trans hinit (.trans hstep htail.toSAEq)

/-- Distinct units `unit1 != unit0` automatically imply `times != plus`. -/
theorem ne_times_plus_of_ne_units {U R : Type} (S : SplittableSystem U R)
    (hu : Ne S.unit1 S.unit0) : Ne S.times S.plus := by
  intro heq
  have h1 : S.eqSpec.unitOf S.times = some S.unit1 := S.unit1_of_times
  have h0 : S.eqSpec.unitOf S.plus = some S.unit0 := S.unit0_of_plus
  rw [heq, h0] at h1
  injection h1 with hEqU
  exact hu hEqU.symm

/-! ## Section 2: Provable Contexts and Context Reduction (`Thm. 3.10`) -/

/-- A context `H` is *provable* if `H{1} = 1` in `S`'s equational theory (Section 3.2). -/
def IsProvableCtx {U R : Type} (S : SplittableSystem U R) (H : SACtx U R) : Prop :=
  SAEq S.eqSpec S.negU S.pol.negR (H.fill (.const S.unit1)) (.const S.unit1)

/-- Constructive witness produced by **Theorem 3.10 (Context Reduction, Sequential Form)**. -/
structure ContextRedResult {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (K : SACtx U R) (A : SAForm U R) (n : Nat) : Type where
  -- Context-reduced dual residual formula `Q` (`K` in the paper).
  Q : SAForm U R
  -- Provable outer context `H` (`H{1} = 1`).
  H : SACtx U R
  -- Constructive equality-only proof `|- H{1}`.
  proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (H.fill (.const S.unit1))
  -- Witness that `proofH` uses only equality rules.
  heqH : proofH.isEqOnly = true
  -- Equational certification `H{1} = 1`.
  hprov : IsProvableCtx S H
  -- Sequential proof `|- A + Q`.
  zeta : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A Q)
  -- Uniform context derivation `H{Z + Q} -> K{Z}` for any formula `Z`.
  chi : (Z : SAForm U R) -> SeqDeriv S.toSASystem S.unit0 (H.fill (.bin S.plus Z Q)) (K.fill Z)
  -- `+`-length bound `|zeta|_+ <= n`.
  hzetaLen : zeta.plusLen <= n

private theorem nonPlusScope_comp {U R : Type} [DecidableEq R] (plus : R)
    (K1 K2 : SACtx U R) :
    (K1.comp K2).nonPlusScope plus = K1.nonPlusScope plus + K2.nonPlusScope plus := by
  induction K1 with
  | hole =>
      dsimp only [SACtx.comp, SACtx.nonPlusScope]
      rw [Nat.zero_add]
  | binL r K1 B ih =>
      dsimp only [SACtx.comp, SACtx.nonPlusScope]
      rw [ih, Nat.add_right_comm]
  | binR r A K1 ih =>
      dsimp only [SACtx.comp, SACtx.nonPlusScope]
      rw [ih, Nat.add_right_comm]

private theorem nonPlusScope_lt_left {U R : Type} [DecidableEq R] (plus : R)
    {K outer inner : SACtx U R} {r : R} (hne : Ne r plus) {side : SAForm U R}
    (hc : K = outer.comp (.binL r inner side)) (hpure : outer.isPurePlus plus = true)
    (Q1 : SAForm U R) :
    (SACtx.binL plus inner Q1).nonPlusScope plus < K.nonPlusScope plus := by
  have ho : outer.nonPlusScope plus = 0 := (SACtx.nonPlusScope_eq_zero_iff plus outer).mpr hpure
  rw [hc, nonPlusScope_comp, ho, Nat.zero_add]
  dsimp only [SACtx.nonPlusScope]
  simp only [hne, ite_true, ite_false, Nat.add_zero]
  exact Nat.lt_succ_self _

private theorem nonPlusScope_lt_right {U R : Type} [DecidableEq R] (plus : R)
    {K outer inner : SACtx U R} {r : R} (hne : Ne r plus) {side : SAForm U R}
    (hc : K = outer.comp (.binR r side inner)) (hpure : outer.isPurePlus plus = true)
    (Q2 : SAForm U R) :
    (SACtx.binL plus inner Q2).nonPlusScope plus < K.nonPlusScope plus := by
  have ho : outer.nonPlusScope plus = 0 := (SACtx.nonPlusScope_eq_zero_iff plus outer).mpr hpure
  rw [hc, nonPlusScope_comp, ho, Nat.zero_add]
  dsimp only [SACtx.nonPlusScope]
  simp only [hne, ite_true, ite_false, Nat.add_zero]
  exact Nat.lt_succ_self _

private def contextRedSeqAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) :
    (m : Nat) -> (K : SACtx U R) -> K.nonPlusScope S.plus <= m ->
    {A : SAForm U R} ->
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (K.fill A)) ->
    ContextRedResult S K A phi.plusLen
  | m, K, hm, A, phi =>
      match splitCtxNonPlus S.plus K with
      | .inl hpure =>
          let Q := K.fill (.const S.unit0)
          let dPureA := saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
            K hpure A
          let proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.const S.unit1) :=
            .base (.refl (.const S.unit1))
          ContextRedResult.mk Q .hole proofH rfl (.refl (.const S.unit1))
            (appendPlusSC phi dPureA)
            (fun Z => .base (.symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm
              S.unit0_of_plus K hpure Z)))
            (Nat.le_of_eq (plusLen_appendPlusSC phi dPureA))
      | .inr (.left outer r hne side inner hc hpure) =>
          match m with
          | 0 =>
              False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le
                (nonPlusScope_lt_left S.plus hne hc hpure (.const S.unit0)) hm))
          | m' + 1 =>
              let Cout := outer.fill (.const S.unit0)
              let dOuterA : SAPlusDeriv S.eqSpec S.plus S.unit0
                  (K.fill A) (.bin S.plus (.bin r (inner.fill A) side) Cout) := by
                rw [hc, SACtx.fill_comp]
                exact saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                  outer hpure (.bin r (inner.fill A) side)
              let res := thm3_7_shallowSplittingSeq S hne (appendPlusSC phi dOuterA)
              have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= phi.plusLen :=
                Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusSC phi dOuterA))
              let K' := SACtx.binL S.plus inner res.Q1
              have hm' : K'.nonPlusScope S.plus <= m' :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                  (nonPlusScope_lt_left S.plus hne hc hpure res.Q1) hm)
              let ih := contextRedSeqAux S m' K' hm' res.phi1
              let H := SACtx.binL (S.pol.strongOf r) ih.H (.const S.unit1)
              let proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (H.fill (.const S.unit1)) :=
                (unit1StrongIntroSeq S r).append
                  (ih.proofH.inCtx (.binL (S.pol.strongOf r) .hole (.const S.unit1)))
              have heqH : proofH.isEqOnly = true := by
                dsimp only [proofH]
                rw [SeqDeriv.isEqOnly_append, isEqOnly_unit1StrongIntroSeq,
                  SeqDeriv.isEqOnly_inCtx, ih.heqH]
                rfl
              have hprov : IsProvableCtx S H := (seqDeriv_isEqOnly_toSAEq S proofH heqH).symm
              let chi : (Z : SAForm U R) ->
                  SeqDeriv S.toSASystem S.unit0 (H.fill (.bin S.plus Z ih.Q)) (K.fill Z) :=
                fun Z =>
                  let s1 := (ih.chi Z).inCtx (.binL (S.pol.strongOf r) .hole (.const S.unit1))
                  let s2 := res.phi2.inCtx
                    (.binR (S.pol.strongOf r) (.bin S.plus (inner.fill Z) res.Q1) .hole)
                  let s3 := downStrongCtxJoin S r (inner.fill Z) res.Q1 side res.Q2
                  let s4 := res.psi.inCtx (.binR S.plus (.bin r (inner.fill Z) side) .hole)
                  let dOuterZ : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus (.bin r (inner.fill Z) side) Cout) (K.fill Z) := by
                    rw [hc, SACtx.fill_comp]
                    exact .symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm
                      S.unit0_of_plus outer hpure (.bin r (inner.fill Z) side))
                  appendPlusSC (((s1.append s2).append s3).append s4) dOuterZ
              ContextRedResult.mk ih.Q H proofH heqH hprov ih.zeta chi
                (Nat.le_trans ih.hzetaLen (Nat.le_trans
                  (Nat.le_trans (Nat.le_add_right _ res.phi2.plusLen) (Nat.le_succ _)) hres))
      | .inr (.right outer r hne side inner hc hpure) =>
          match m with
          | 0 =>
              False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le
                (nonPlusScope_lt_right S.plus hne hc hpure (.const S.unit0)) hm))
          | m' + 1 =>
              let Cout := outer.fill (.const S.unit0)
              let dOuterA : SAPlusDeriv S.eqSpec S.plus S.unit0
                  (K.fill A) (.bin S.plus (.bin r side (inner.fill A)) Cout) := by
                rw [hc, SACtx.fill_comp]
                exact saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                  outer hpure (.bin r side (inner.fill A))
              let res := thm3_7_shallowSplittingSeq S hne (appendPlusSC phi dOuterA)
              have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= phi.plusLen :=
                Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusSC phi dOuterA))
              let K' := SACtx.binL S.plus inner res.Q2
              have hm' : K'.nonPlusScope S.plus <= m' :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                  (nonPlusScope_lt_right S.plus hne hc hpure res.Q2) hm)
              let ih := contextRedSeqAux S m' K' hm' res.phi2
              let H := SACtx.binR (S.pol.strongOf r) (.const S.unit1) ih.H
              let proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (H.fill (.const S.unit1)) :=
                (unit1StrongIntroSeq S r).append
                  (ih.proofH.inCtx (.binR (S.pol.strongOf r) (.const S.unit1) .hole))
              have heqH : proofH.isEqOnly = true := by
                dsimp only [proofH]
                rw [SeqDeriv.isEqOnly_append, isEqOnly_unit1StrongIntroSeq,
                  SeqDeriv.isEqOnly_inCtx, ih.heqH]
                rfl
              have hprov : IsProvableCtx S H := (seqDeriv_isEqOnly_toSAEq S proofH heqH).symm
              let chi : (Z : SAForm U R) ->
                  SeqDeriv S.toSASystem S.unit0 (H.fill (.bin S.plus Z ih.Q)) (K.fill Z) :=
                fun Z =>
                  let s1 := res.phi1.inCtx (.binL (S.pol.strongOf r) .hole (ih.H.fill (.bin S.plus Z ih.Q)))
                  let s2 := (ih.chi Z).inCtx (.binR (S.pol.strongOf r) (.bin S.plus side res.Q1) .hole)
                  let s3 := downStrongCtxJoin S r side res.Q1 (inner.fill Z) res.Q2
                  let s4 := res.psi.inCtx (.binR S.plus (.bin r side (inner.fill Z)) .hole)
                  let dOuterZ : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus (.bin r side (inner.fill Z)) Cout) (K.fill Z) := by
                    rw [hc, SACtx.fill_comp]
                    exact .symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm
                      S.unit0_of_plus outer hpure (.bin r side (inner.fill Z)))
                  appendPlusSC (((s1.append s2).append s3).append s4) dOuterZ
              ContextRedResult.mk ih.Q H proofH heqH hprov ih.zeta chi
                (Nat.le_trans ih.hzetaLen (Nat.le_trans
                  (Nat.le_trans (Nat.le_add_left _ res.phi1.plusLen) (Nat.le_succ _)) hres))

/-- **Theorem 3.10 (Context Reduction, Sequential Form):**
For any splittable system `S`, context `K`, formula `A`, and sequential proof `phi : |- K{A}`,
constructively produces `Q`, a provable context `H` (`H{1} = 1`), `zeta : |- A + Q` with
`|zeta|_+ <= |phi|_+`, and a uniform derivation `chi Z : H{Z + Q} -> K{Z}`. -/
def thm3_10_contextReductionSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (K : SACtx U R) (A : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (K.fill A)) :
    ContextRedResult S K A phi.plusLen :=
  contextRedSeqAux S (K.nonPlusScope S.plus) K (Nat.le_refl _) phi

/-- Open-deduction witness produced by **Theorem 3.10 (Context Reduction)**. -/
structure ContextRedDerivResult {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (K : SACtx U R) (A : SAForm U R) (n : Nat) : Type where
  -- Context-reduced dual residual formula `Q`.
  Q : SAForm U R
  -- Provable outer context `H` (`H{1} = 1`).
  H : SACtx U R
  -- Equality-only open-deduction proof `|- H{1}`.
  proofH : SAProof S.toSASystem (H.fill (.const S.unit1))
  -- Equational certification `H{1} = 1`.
  hprov : IsProvableCtx S H
  -- Open-deduction proof `|- A + Q`.
  zeta : SAProof S.toSASystem (.bin S.plus A Q)
  -- Uniform open-deduction derivation `H{Z + Q} -> K{Z}` for any formula `Z`.
  chi : (Z : SAForm U R) -> SADeriv S.toSASystem (H.fill (.bin S.plus Z Q)) (K.fill Z)
  -- `+`-length bound `|zeta|_+ <= n`.
  hzetaLen : zeta.plusLen S.unit0 <= n

/-- **Theorem 3.10 (Context Reduction, Open Deduction):** Lifts `thm3_10_contextReductionSeq` to
arbitrary open-deduction proofs `SAProof S.toSASystem (K.fill A)`. -/
def thm3_10_contextReduction {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (K : SACtx U R) (A : SAForm U R)
    (phi : SAProof S.toSASystem (K.fill A)) :
    ContextRedDerivResult S K A (phi.plusLen S.unit0) :=
  let seqPhi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (K.fill A) := phi.toSeq
  let res := thm3_10_contextReductionSeq S K A seqPhi
  let proofH' := res.proofH.toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus
  let zeta' := res.zeta.toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus
  have hz : zeta'.plusLen S.unit0 <= phi.plusLen S.unit0 := by
    dsimp only [zeta']
    rw [plusLen_toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus res.zeta,
      <- SADeriv.plusLen_toSeq S.unit0 phi]
    exact res.hzetaLen
  ContextRedDerivResult.mk res.Q res.H proofH' res.hprov zeta'
    (fun Z => (res.chi Z).toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus) hz

/-! ## Section 3: Cut Rules (`Def. 3.11`), Cut Admissibility (`Cor. 3.12`), and Cut Elimination -/

/-- Whether an inference rule `r` is a cut rule in `S` (Definition 3.11):
`up S.times beta A B C D : ((A beta B) times (C beta^M D)) -> ((A times C) beta (B times D))`. -/
def isCutRule {U R : Type} [DecidableEq R] (S : SplittableSystem U R) : SARule U R -> Bool
  | .up alpha _ _ _ _ _ => decide (alpha = S.times)
  | _ => false

/-- Strict cut predicate matching `Corollary 3.12` (`alpha = S.times` and `beta != S.plus`). -/
def isStrictCutRule {U R : Type} [DecidableEq R] (S : SplittableSystem U R) : SARule U R -> Bool
  | .up alpha beta _ _ _ _ => decide (alpha = S.times) && decide (beta != S.plus)
  | _ => false

/-- Extension of `S.toSASystem` adding all Definition 3.11 cut rules `up S.times beta`. -/
def cutSASystem {U R : Type} [DecidableEq R] (S : SplittableSystem U R) : SASystem U R where
  negU := S.negU
  pol := S.pol
  eqSpec := S.eqSpec
  unit1 := S.unit1
  plus := S.plus
  allowDown := fun _ beta => decide (beta = S.plus)
  allowUp := fun alpha _ => decide (alpha = S.times)

/-- Every down-rule `down alpha S.plus` is allowed in `cutSASystem S`. -/
@[simp] theorem cutSASystem_allows_down {U R : Type} [DecidableEq R] [DecidableEq U]
    (S : SplittableSystem U R) (alpha : R) (A B C D : SAForm U R) :
    (cutSASystem S).allows (.down alpha S.plus A B C D) = true := by
  simp [cutSASystem, SASystem.allows]

/-- Every cut rule `up S.times beta` is allowed in `cutSASystem S`. -/
@[simp] theorem cutSASystem_allows_cut {U R : Type} [DecidableEq R] [DecidableEq U]
    (S : SplittableSystem U R) (beta : R) (A B C D : SAForm U R) :
    (cutSASystem S).allows (.up S.times beta A B C D) = true := by
  simp [cutSASystem, SASystem.allows]

/-- Lift any cut-free derivation in `S.toSASystem` into `cutSASystem S`. -/
def liftToCutSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) :
    {A B : SAForm U R} -> SeqDeriv S.toSASystem S.unit0 A B ->
    SeqDeriv (cutSASystem S) S.unit0 A B
  | _, _, .base heq => .base heq
  | _, _, .snoc init ctx rule hr hn hp hc heq =>
      have hr' : (cutSASystem S).allows rule = true := by
        cases rule with
        | down alpha beta _ _ _ _ => exact hr
        | up alpha beta _ _ _ _ =>
            rw [S.allows_up_false] at hr; cases hr
        | eq step => exact hr
      .snoc (liftToCutSeq S init) ctx rule hr' hn hp hc heq

private def joinTimesPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {X1 Q1 X2 Q2 : SAForm U R}
    (d1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus X1 Q1))
    (d2 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus X2 Q2)) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (.bin S.plus (.bin S.times X1 X2) (.bin S.plus Q1 Q2)) :=
  let sIntro := allowsEqStepC S (.unitIntroR S.times S.unit1 (.const S.unit1))
    (beq_iff_eq.mpr S.unit1_of_times)
  let sH := SeqDeriv.hcomp S.times d1 d2
  let sDown := (SeqDeriv.singleRule (.down S.times S.plus X1 Q1 X2 Q2)
    (S.allows_down _ _ _ _ _) rfl).cast rfl
    (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [S.weakOf_times])
  (sIntro.append sH).append sDown

/-- **Corollary 3.12 (Admissibility of Cuts, Sequential Form, `[ATG17-E1]`-repaired):**
For any connective `r != S.plus`, context `K`, and formulae `A, B, C, D`, given a cut-free proof
`phi : |- K{ (A r B) * (C r^M D) }`, constructively produces a cut-free proof
`|- K{ (A * C) r (B * D) }` in `S.toSASystem`. -/
def cor3_12_cutAdmissibilitySeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (htp : Ne S.times S.plus)
    (K : SACtx U R) {r : R} (hr : Ne r S.plus) (A B C D : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D)))) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin r (.bin S.times A C) (.bin S.times B D))) :=
  let cutPrem := SAForm.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D)
  let cutConcl := SAForm.bin r (.bin S.times A C) (.bin S.times B D)
  let cred := thm3_10_contextReductionSeq S K cutPrem phi
  let sZ := thm3_7_shallowSplittingSeq S htp cred.zeta
  let s1 := thm3_7_shallowSplittingSeq S hr sZ.phi1
  let hrm : Ne (S.pol.strongOf r) S.plus := strongOf_ne_plus_of_ne_plus S hr
  let s2 := thm3_7_shallowSplittingSeq S hrm sZ.phi2
  let sL := joinTimesPlus S s1.phi1 s2.phi1
  let sR := joinTimesPlus S s1.phi2 s2.phi2
  let sTop := ((unit1StrongIntroSeq S r).append (SeqDeriv.hcomp (S.pol.strongOf r) sL sR)).append
    (downStrongCtxJoin S r (.bin S.times A C) (.bin S.plus s1.Q1 s2.Q1)
      (.bin S.times B D) (.bin S.plus s1.Q2 s2.Q2))
  let sNegDown := ((SeqDeriv.singleRule
    (.down (S.pol.negR r) S.plus s1.Q1 s2.Q1 s1.Q2 s2.Q2)
    (S.allows_down _ _ _ _ _) rfl).cast rfl (by
      dsimp only [SplittableSystem.toSASystem, SARule.concl]
      rw [S.pol.weakOf_negR])).inCtx (.binR S.plus cutConcl .hole)
  let sPsi2 : SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.weakOf r) s2.Q1 s2.Q2) sZ.Q2 :=
    s2.psi.cast (by rw [S.pol.negR_strongOf]) rfl
  let sCombine := (SeqDeriv.hcomp S.plus s1.psi sPsi2).append
    (sZ.psi.cast (by rw [S.times_dual]) rfl)
  let sInner : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus cutConcl cred.Q) :=
    (sTop.append sNegDown).append (sCombine.inCtx (.binR S.plus cutConcl .hole))
  (cred.proofH.append (sInner.inCtx cred.H)).append (cred.chi cutConcl)

/-- **Corollary 3.12 (Admissibility of Cuts, Open Deduction):** Lifts `cor3_12_cutAdmissibilitySeq`
to open-deduction proofs `SAProof S.toSASystem`. -/
def cor3_12_cutAdmissibility {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (htp : Ne S.times S.plus)
    (K : SACtx U R) {r : R} (hr : Ne r S.plus) (A B C D : SAForm U R)
    (phi : SAProof S.toSASystem
      (K.fill (.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D)))) :
    SAProof S.toSASystem (K.fill (.bin r (.bin S.times A C) (.bin S.times B D))) :=
  (cor3_12_cutAdmissibilitySeq S htp K hr A B C D phi.toSeq).toSADeriv
    S.plus_assoc S.plus_comm S.unit0_of_plus

/-- **Minimal-Connective Up-Rule Admissibility (`plus up`):**
For any splittable system with `times != plus`, the minimal up-rule
`((A + B) * (C * D)) -> ((A * C) + (B * D))` (as in `Example 3.13` `SAMLLS`, `SABV`, `SAKS`)
is also constructively admissible in `S.toSASystem`. -/
def plusUpCutAdmissibilitySeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (htp : Ne S.times S.plus)
    (K : SACtx U R) (A B C D : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.times (.bin S.plus A B) (.bin S.times C D)))) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.plus (.bin S.times A C) (.bin S.times B D))) :=
  let cutPrem := SAForm.bin S.times (.bin S.plus A B) (.bin S.times C D)
  let cutConcl := SAForm.bin S.plus (.bin S.times A C) (.bin S.times B D)
  let cred := thm3_10_contextReductionSeq S K cutPrem phi
  let sZ := thm3_7_shallowSplittingSeq S htp cred.zeta
  let s2 := thm3_7_shallowSplittingSeq S htp sZ.phi2
  let phi1Assoc := appendPlusSC sZ.phi1 (SAPlusDeriv.assoc S.plus_assoc A B sZ.Q1)
  let sJoin1 := joinTimesPlus S phi1Assoc s2.phi1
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
  let sLeftReady := appendPlusSC sJoin1 dRearr1
  let sIntro2 := (allowsEqStepC S (.unitIntroR S.times S.unit1 _)
    (beq_iff_eq.mpr S.unit1_of_times))
  let sFeed2 := s2.phi2.inCtx (.binR S.times _ .hole)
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
    (appendPlusSC sStep2 dRearr2).append ((sPsi2.append sPsiZ).inCtx (.binR S.plus cutConcl .hole))
  (cred.proofH.append (sInner.inCtx cred.H)).append (cred.chi cutConcl)

private def elimSingleCutStep {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (htp : Ne S.times S.plus) (ctx : SACtx U R)
    {B0 C0 : SAForm U R} (alpha beta : R) (A B C D : SAForm U R)
    (ha : alpha = S.times)
    (hp : B0 = ctx.fill (SARule.prem (cutSASystem S).pol (SARule.up alpha beta A B C D)))
    (hc : C0 = ctx.fill (SARule.concl (cutSASystem S).pol (SARule.up alpha beta A B C D)))
    (init' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1) C0 := by
  subst ha
  have hp' : B0 = ctx.fill (.bin S.times (.bin beta A B) (.bin (S.pol.strongOf beta) C D)) := hp
  have hc' : C0 = ctx.fill (.bin beta (.bin S.times A C) (.bin S.times B D)) := hc
  let init'' := init'.cast rfl hp'
  cases hbd : decEq beta S.plus with
  | isTrue hbp =>
      subst hbp
      have hsm : S.pol.strongOf S.plus = S.times := by
        rw [<- S.times_dual, S.pol.strongOf_negR, (S.pol.strong_eval S.times_strong).1]
      let initPlus : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
          (ctx.fill (.bin S.times (.bin S.plus A B) (.bin S.times C D))) :=
        init''.cast rfl (by rw [hsm])
      exact (plusUpCutAdmissibilitySeq S htp ctx A B C D initPlus).cast rfl hc'.symm
  | isFalse hbn =>
      exact (cor3_12_cutAdmissibilitySeq S htp ctx hbn A B C D init'').cast rfl hc'.symm

/-- **Full Cut Elimination (`cutSASystem S` -> `S.toSASystem`, Sequential Form):**
Eliminates all Definition 3.11 cuts `up S.times beta` (for every `beta : R`, including both
`beta != S.plus` via `cor3_12_cutAdmissibilitySeq` and `beta = S.plus` via
`plusUpCutAdmissibilitySeq`) from any sequential proof in `cutSASystem S`. -/
def elimCutsSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (htp : Ne S.times S.plus) :
    {G : SAForm U R} ->
    SeqDeriv (cutSASystem S) S.unit0 (.const S.unit1) G ->
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1) G
  | _, .base heq => .base heq
  | _, .snoc init ctx rule hr hn hp hc heq =>
      let init' := elimCutsSeq S htp init
      match rule, hr, hn, hp, hc with
      | .down alpha beta P Q R0 T, hr, hn, hp, hc =>
          have hr' : S.toSASystem.allows (.down alpha beta P Q R0 T) = true := hr
          .snoc init' ctx (.down alpha beta P Q R0 T) hr' hn hp hc heq
      | .eq step, hr, hn, hp, hc =>
          have hr' : S.toSASystem.allows (.eq step) = true := hr
          .snoc init' ctx (.eq step) hr' hn hp hc heq
      | .up alpha beta A B C D, hr, _, hp, hc =>
          have ha : alpha = S.times := by
            dsimp only [cutSASystem, SASystem.allows] at hr
            exact decide_eq_true_iff.mp hr
          appendPlusSC (elimSingleCutStep S htp ctx alpha beta A B C D ha hp hc init') heq

/-- **Full Cut Elimination (`cutSASystem S` -> `S.toSASystem`, Open Deduction):**
Eliminates all Definition 3.11 cuts from any open-deduction proof in `cutSASystem S`. -/
def elimCuts {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (htp : Ne S.times S.plus) {G : SAForm U R}
    (phi : SAProof (cutSASystem S) G) : SAProof S.toSASystem G :=
  (elimCutsSeq S htp phi.toSeq).toSADeriv S.plus_assoc S.plus_comm S.unit0_of_plus

/-! ## Section 4: Concrete Witnesses (`Ex. 3.13`) and Negative Controls -/

/-- Each of the four paper systems (`SAKS`, `SAMLLS`, `SABVU`, `SABV`) has `times != plus`. -/
theorem paper_systems_ne_times_plus :
    Ne SAKSConn.splittable.times SAKSConn.splittable.plus /\
    Ne MLLConn.splittable.times MLLConn.splittable.plus /\
    Ne BVConn.sabvuSplittable.times BVConn.sabvuSplittable.plus /\
    Ne BVConn.sabvSplittable.times BVConn.sabvSplittable.plus :=
  And.intro (fun h => by cases h)
    (And.intro (fun h => by cases h)
      (And.intro (fun h => by cases h) (fun h => by cases h)))

private theorem saks_down_and_bool (a b c d : Bool) :
    ((a || b) && (c || d)) = true -> ((a && c) || (b || d)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem saks_down_or_bool (a b c d : Bool) :
    ((a || b) || (c || d)) = true -> ((a || c) || (b || d)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem saks_up_and_bool (a b c d : Bool) :
    ((a && b) && (c && d)) = true -> ((a && c) && (b && d)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem saks_up_or_bool (a b c d : Bool) :
    ((a || b) && (c && d)) = true -> ((a && c) || (b && d)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Soundness of `cutSASystem SAKSConn.splittable` under Boolean evaluation `SAKSConn.evalBool`. -/
theorem saks_cut_sound_evalBool (val : Nat -> Bool) :
    {A B : SAForm Bool SAKSConn} ->
    SeqDeriv (cutSASystem SAKSConn.splittable) false A B ->
    SAKSConn.evalBool val A = true -> SAKSConn.evalBool val B = true := by
  have hevalStep : forall (ctx : SACtx Bool SAKSConn) (rule : SARule Bool SAKSConn),
      (cutSASystem SAKSConn.splittable).allows rule = true ->
      (SAKSConn.evalBool val (rule.prem SAKSConn.polarity) = true ->
       SAKSConn.evalBool val (rule.concl SAKSConn.polarity) = true) ->
      SAKSConn.evalBool val (ctx.fill (rule.prem SAKSConn.polarity)) = true ->
      SAKSConn.evalBool val (ctx.fill (rule.concl SAKSConn.polarity)) = true := by
    intro ctx rule _ hlocal hprem
    induction ctx with
    | hole => exact hlocal hprem
    | binL r K R0 ih =>
        cases r with
        | and =>
            dsimp only [SACtx.fill, SAKSConn.evalBool] at hprem |-
            simp only [Bool.and_eq_true] at hprem |-
            exact And.intro (ih hprem.1) hprem.2
        | or =>
            dsimp only [SACtx.fill, SAKSConn.evalBool] at hprem |-
            simp only [Bool.or_eq_true] at hprem |-
            rcases hprem with h1 | h2
            . exact Or.inl (ih h1)
            . exact Or.inr h2
        | atom a =>
            dsimp only [SACtx.fill, SAKSConn.evalBool] at hprem |-
            cases hv : val a
            . simp only [hv, Bool.false_eq_true, ite_false] at hprem |-; exact ih hprem
            . simp only [hv, ite_true] at hprem |-; exact hprem
    | binR r L0 K ih =>
        cases r with
        | and =>
            dsimp only [SACtx.fill, SAKSConn.evalBool] at hprem |-
            simp only [Bool.and_eq_true] at hprem |-
            exact And.intro hprem.1 (ih hprem.2)
        | or =>
            dsimp only [SACtx.fill, SAKSConn.evalBool] at hprem |-
            simp only [Bool.or_eq_true] at hprem |-
            rcases hprem with h1 | h2
            . exact Or.inl h1
            . exact Or.inr (ih h2)
        | atom a =>
            dsimp only [SACtx.fill, SAKSConn.evalBool] at hprem |-
            cases hv : val a
            . simp only [hv, Bool.false_eq_true, ite_false] at hprem |-; exact hprem
            . simp only [hv, ite_true] at hprem |-; exact ih hprem
  have hruleSound : forall (rule : SARule Bool SAKSConn),
      (cutSASystem SAKSConn.splittable).allows rule = true ->
      SAKSConn.evalBool val (rule.prem SAKSConn.polarity) = true ->
      SAKSConn.evalBool val (rule.concl SAKSConn.polarity) = true := by
    intro rule hr hp
    cases rule with
    | down alpha beta A B C D =>
        have hb : beta = .or := decide_eq_true_iff.mp hr
        subst hb
        cases alpha with
        | and =>
            dsimp only [SARule.prem, SARule.concl, SAKSConn.evalBool, SAPolarity.weakOf,
              SAKSConn.polarity] at hp |-
            exact saks_down_and_bool _ _ _ _ hp
        | or =>
            dsimp only [SARule.prem, SARule.concl, SAKSConn.evalBool, SAPolarity.weakOf,
              SAKSConn.polarity] at hp |-
            exact saks_down_or_bool _ _ _ _ hp
        | atom a =>
            have hwa : SAKSConn.polarity.weakOf (.atom a) = .atom a := rfl
            dsimp only [SARule.prem, SARule.concl] at hp |-
            rw [hwa]
            dsimp only [SAKSConn.evalBool] at hp |-
            cases hv : val a
            . simp only [hv, Bool.false_eq_true, ite_false] at hp |-; exact hp
            . simp only [hv, ite_true] at hp |-; exact hp
    | up alpha beta A B C D =>
        have ha : alpha = .and := decide_eq_true_iff.mp hr
        subst ha
        cases beta with
        | and =>
            dsimp only [SARule.prem, SARule.concl, SAKSConn.evalBool, SAPolarity.strongOf,
              SAKSConn.polarity] at hp |-
            exact saks_up_and_bool _ _ _ _ hp
        | or =>
            dsimp only [SARule.prem, SARule.concl, SAKSConn.evalBool, SAPolarity.strongOf,
              SAKSConn.polarity] at hp |-
            exact saks_up_or_bool _ _ _ _ hp
        | atom a =>
            have hsa : SAKSConn.polarity.strongOf (.atom a) = .atom a := rfl
            dsimp only [SARule.prem, SARule.concl] at hp |-
            rw [hsa] at hp
            dsimp only [SAKSConn.evalBool] at hp |-
            cases hv : val a
            . simp only [hv, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hp |-; exact hp
            . simp only [hv, ite_true, Bool.and_eq_true] at hp |-; exact hp
    | eq step =>
        rw [<- SAKSConn.saeq_sound_evalBool (step.toSAEq hr) val]
        exact hp
  intro A B s hA
  induction s with
  | base heq =>
      rw [<- SAKSConn.saeq_sound_evalBool heq.toSAEq val]
      exact hA
  | snoc init ctx rule hr _ hp hc htail ih =>
      have hp' : _ = ctx.fill (rule.prem SAKSConn.polarity) := hp
      have hc' : _ = ctx.fill (rule.concl SAKSConn.polarity) := hc
      have hB : SAKSConn.evalBool val (ctx.fill (rule.prem SAKSConn.polarity)) = true := by
        rw [<- hp']; exact ih
      have hC : SAKSConn.evalBool val (ctx.fill (rule.concl SAKSConn.polarity)) = true :=
        hevalStep ctx rule hr (hruleSound rule hr) hB
      rw [<- hc'] at hC
      rw [<- SAKSConn.saeq_sound_evalBool htail.toSAEq val]
      exact hC

/-- **Example 3.13 (`SAMLLS`, `SABVU`, `SABV`, `SAKS`) Unified Cut-Elimination Package:**
Eliminates all Definition 3.11 cuts (including `a up`, `par/or up`, `tensor/and up`, `seq up`)
from any proof in `cutSASystem` across all four concrete paper systems. -/
def ex3_13_all_paper_systems_cut_elim :
    Prod
      (forall {G : SAForm Bool SAKSConn},
        SeqDeriv (cutSASystem SAKSConn.splittable) false (.const true) G ->
        SeqDeriv SAKSConn.splittable.toSASystem false (.const true) G)
      (Prod
        (forall {G : SAForm Bool MLLConn},
          SeqDeriv (cutSASystem MLLConn.splittable) false (.const true) G ->
          SeqDeriv MLLConn.splittable.toSASystem false (.const true) G)
        (Prod
          (forall {G : SAForm BVUnit BVConn},
            SeqDeriv (cutSASystem BVConn.sabvuSplittable) .bot (.const .one) G ->
            SeqDeriv BVConn.sabvuSplittable.toSASystem .bot (.const .one) G)
          (forall {G : SAForm BVUnit BVConn},
            SeqDeriv (cutSASystem BVConn.sabvSplittable) .bot (.const .one) G ->
            SeqDeriv BVConn.sabvSplittable.toSASystem .bot (.const .one) G))) :=
  Prod.mk (elimCutsSeq SAKSConn.splittable (fun h => by cases h))
    (Prod.mk (elimCutsSeq MLLConn.splittable (fun h => by cases h))
      (Prod.mk (elimCutsSeq BVConn.sabvuSplittable (fun h => by cases h))
        (elimCutsSeq BVConn.sabvSplittable (fun h => by cases h))))

private def saksAtom0 : SAForm Bool SAKSConn := .bin (.atom 0) (.const false) (.const true)

private def saksDualAtom0 : SAForm Bool SAKSConn := .bin (.atom 0) (.const true) (.const false)

private def saksId0Cut :
    SeqDeriv (cutSASystem SAKSConn.splittable) false
      (.const true) (.bin .or saksAtom0 saksDualAtom0) :=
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

/-- Concrete `Example 3.13` `SAKS` proof using an explicit atomic cut `up .and (.atom 0)` that
eliminates cleanly into `SAKS^\downarrow`. -/
def ex3_13_saks_atom_cut_witness :
    SeqDeriv (cutSASystem SAKSConn.splittable) false
      (.const true) (.bin .or saksAtom0 saksDualAtom0) :=
  let ctxL : SACtx Bool SAKSConn := .binL .or .hole saksDualAtom0
  let sUnitL := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitIntroL .and true saksAtom0) rfl false rfl).inCtx ctxL
  let sTAtom := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.constAssignBwd true (.atom 0) true true) rfl false rfl).inCtx
    (ctxL.comp (.binL .and .hole saksAtom0))
  let sCut := (SeqDeriv.singleRule (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.up .and (.atom 0) (.const true) (.const true) (.const false) (.const true))
    (cutSASystem_allows_cut SAKSConn.splittable (.atom 0) _ _ _ _) rfl).inCtx ctxL
  let sAndF := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitElimL .and true (.const false)) rfl false rfl).inCtx
    (ctxL.comp (.binL (.atom 0) .hole (.bin .and (.const true) (.const true))))
  let sAndT := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitElimR .and true (.const true)) rfl false rfl).inCtx
    (ctxL.comp (.binR (.atom 0) (.const false) .hole))
  (((saksId0Cut.append sUnitL).append sTAtom).append sCut).append (sAndF.append sAndT)

/-- Cut-free `SAKS^\downarrow` proof obtained by eliminating `ex3_13_saks_atom_cut_witness` via
`elimCutsSeq`. -/
def ex3_13_saks_atom_eliminated :
    SeqDeriv SAKSConn.splittable.toSASystem false
      (.const true) (.bin .or saksAtom0 saksDualAtom0) :=
  elimCutsSeq SAKSConn.splittable (fun h => by cases h) ex3_13_saks_atom_cut_witness

/-- Concrete `Example 3.13` `SAKS` proof using an explicit `up .and .or` cut that eliminates
cleanly into `SAKS^\downarrow`. -/
def ex3_13_saks_cut_tautology :
    SeqDeriv (cutSASystem SAKSConn.splittable) false
      (.const true) (.bin .or saksAtom0 saksDualAtom0) :=
  let sIntro := SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitIntroR .and true (.bin .or saksAtom0 saksDualAtom0)) rfl false rfl
  let sRight := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitIntroR .and true (.const true)) rfl false rfl).inCtx
    (.binR .and (.bin .or saksAtom0 saksDualAtom0) .hole)
  let sCut := (SeqDeriv.singleRule (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.up .and .or saksAtom0 saksDualAtom0 (.const true) (.const true))
    (cutSASystem_allows_cut SAKSConn.splittable .or _ _ _ _) rfl).cast rfl rfl
  let sU1 := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitElimR .and true saksAtom0) rfl false rfl).inCtx
    (.binL .or .hole (.bin .and saksDualAtom0 (.const true)))
  let sU2 := (SeqDeriv.ofEqStep (sys := cutSASystem SAKSConn.splittable) (zero := false)
    (.unitElimR .and true saksDualAtom0) rfl false rfl).inCtx
    (.binR .or saksAtom0 .hole)
  (((saksId0Cut.append sIntro).append sRight).append sCut).append (sU1.append sU2)

/-- Cut-free `SAKS^\downarrow` proof obtained by eliminating the `up .and .or` cut in
`ex3_13_saks_cut_tautology` via `elimCutsSeq`. -/
def ex3_13_saks_eliminated :
    SeqDeriv SAKSConn.splittable.toSASystem false
      (.const true) (.bin .or saksAtom0 saksDualAtom0) :=
  elimCutsSeq SAKSConn.splittable (fun h => by cases h) ex3_13_saks_cut_tautology

/-- **`[ATG17-E1]` Weak-Context Negative Control (`Theorem 3.10` / `Corollary 3.12`):**
In `SAKS`, applying uncommuted `down .and .or` when `r = .or` is weak non-self-dual yields
`((true /\ false) \/ (false \/ false))` (evaluates to `false`), whereas `downStrongCtxJoin` yields
`((true \/ false) \/ (false /\ false))` (evaluates to `true`). -/
theorem erratum_e1_thm3_10_weak_ctx_nc :
    SAKSConn.evalBool (fun _ => false)
      ((SARule.down .and .or (.const true) (.const false) (.const false) (.const false)).concl
        SAKSConn.polarity) = false /\
    SAKSConn.evalBool (fun _ => false)
      (.bin .or (.bin .or (.const true) (.const false))
        (.bin .and (.const false) (.const false))) = true :=
  And.intro rfl rfl

/-- **Negative Control (`Example 3.13` Semantic Unprovability):**
Neither `SAKS^\downarrow` nor `cutSASystem SAKSConn.splittable` can prove the contradictory cut
premise `a_0 /\ \bar a_0` (nor `.const false`). -/
theorem ex3_13_contradiction_unprovable_nc :
    (SeqDeriv (cutSASystem SAKSConn.splittable) false
      (.const true) (.bin .and saksAtom0 saksDualAtom0) -> False) /\
    (SeqDeriv SAKSConn.splittable.toSASystem false (.const true) (.const false) -> False) := by
  refine And.intro ?_ ?_
  . intro phi
    have h := saks_cut_sound_evalBool (fun _ => false) phi rfl
    cases h
  . intro phi
    have h := saks_cut_sound_evalBool (fun _ => false)
      (liftToCutSeq SAKSConn.splittable phi) rfl
    cases h

end PNP.AlerTubellaG17
