/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlerTubellaG17TamenessCore

/-!
# Subatomic Proof Systems: Tameness Preservation under Splitting and Cut Elimination

This module delivers inline zero-external-blackbox (`[ATG17-E4]`) proofs of tameness preservation
for Section 4 (`Propositions 4.14, 4.15, 4.16` and `Example 4.17`) of Andrea Aler Tubella and
Alessio Guglielmi, *"Subatomic Proof Systems: Splittable Systems"*, *ACM Transactions on
Computational Logic* 19(1), Article 4 (2018), `doi:10.1145/3173544` (`arXiv:1703.10258v2`), over
`PNP.AlerTubellaG17TamenessCore` with zero `Classical.choice` and zero external imports.

## Main Components

1. **Tame Shallow Splitting (`thm3_7_tameShallowSplittingSeq`, `prop4_14_tameShallowSplitting`):**
   - Full 15-case inductive proof of `Proposition 4.14` showing that splitting any tame proof in a
     preservable system produces tame `psi`, `phi1`, `phi2`, with `phi1`, `phi2` equality-only
     when splitting on an atom (`Condition (3)` and `(5)`).
2. **Tame Context Reduction (`thm3_10_tameContextReductionSeq`, `prop4_15_tameContextReduction`):**
   - Proves `zeta` is always tame and `chi Z` is tame whenever the context hole lies outside any
     atom scope (`Proposition 4.15`).
3. **Tame Cut Admissibility (`cor3_12_tameCutAdmissibilitySeq`, `Ex. 4.17`):**
   - Proves `Proposition 4.16` for non-atomic cuts with hole outside atom scope (including
     `prop4_16_tame_of_cutProof` deriving non-atomic scope from pre-elimination tameness),
     constructs `saks_atomCut_tame_elim` and `saks_elimAllCuts_tame` via equality replacement
     (`Example 4.17`), and verifies `prop4_16_atomScope_nc`.
-/

set_option autoImplicit false

namespace PNP.AlerTubellaG17

/-! ## Section 1: Inline `0-BB` Proof of `[ATG17-E4]` `Proposition 4.14` (Tame Shallow Splitting) -/

/-- Witness produced by Tame Shallow Splitting (`Proposition 4.14`): extends `ShallowSplitResult`
with `SeqTame` proofs for `psi`, `phi1`, `phi2`, plus the atomic equality invariant (`isEqOnly`).
-/
structure TameShallowSplitResult {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (P : PreservableSystem S)
    (A B : SAForm U R) (alpha : R) (C : SAForm U R) (n : Nat) : Type where
  -- Left splitting context `Q1`.
  Q1 : SAForm U R
  -- Right splitting context `Q2`.
  Q2 : SAForm U R
  -- Residual context derivation `Q1 alpha^- Q2 -> C`.
  psi : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR alpha) Q1 Q2) C
  -- Left branch proof `1 -> A + Q1`.
  phi1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A Q1)
  -- Right branch proof `1 -> B + Q2`.
  phi2 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B Q2)
  -- Strong `+`-length bound `|phi1|_+ + |phi2|_+ + 1 <= n`.
  hlen : phi1.plusLen + phi2.plusLen + 1 <= n
  -- Tameness of `psi`.
  tame_psi : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom psi
  -- Tameness of `phi1`.
  tame_phi1 : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phi1
  -- Tameness of `phi2`.
  tame_phi2 : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phi2
  -- Second clause of `Prop. 4.14`: when `alpha` is an atom, `phi1` and `phi2` are equality-only.
  atom_eq : P.isAtom alpha = true -> phi1.isEqOnly = true /\ phi2.isEqOnly = true

/-- Forget tameness certificates to recover a plain `ShallowSplitResult`. -/
def TameShallowSplitResult.toShallowSplitResult {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {P : PreservableSystem S}
    {A B C : SAForm U R} {alpha : R} {n : Nat}
    (res : TameShallowSplitResult S P A B alpha C n) :
    ShallowSplitResult S A B alpha C n where
  Q1 := res.Q1
  Q2 := res.Q2
  psi := res.psi
  phi1 := res.phi1
  phi2 := res.phi2
  hlen := res.hlen

/-- Recursive callback type for tame shallow splitting up to bound `n'`. -/
abbrev TameSplitRec {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (P : PreservableSystem S) (n' : Nat) : Type :=
  forall {A B C : SAForm U R} {alpha : R},
    Ne alpha S.plus ->
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C)) ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phi ->
    phi.plusLen <= n' ->
    TameShallowSplitResult S P A B alpha C phi.plusLen

private theorem tame_nat_assoc_len {x y p1 p2 n : Nat}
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

private theorem tame_nat_assocR_len {x y p1 p2 n : Nat}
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

private theorem tame_nat_fst_le {a b n : Nat} (h : a + b + 1 <= n) : a <= n :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_succ _) h)

private theorem tame_nat_snd_le {a b n : Nat} (h : a + b + 1 <= n) : b <= n :=
  Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_succ _) h)

private theorem tame_nat_le_succ {a b : Nat} (h : a <= b) : a <= b + 1 :=
  Nat.le_trans h (Nat.le_succ b)

private theorem unit_ne_plus_tame {U R : Type} [DecidableEq U] [DecidableEq R]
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

private theorem saeq_unit1_of_plus3_left {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {X Y Z : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin S.plus X Y) Z))
    (heq : s.isEqOnly = true) :
    SAEq S.eqSpec S.negU S.pol.negR (.bin S.plus X (.bin S.plus Y Z)) (.const S.unit1) :=
  .symm (.trans (seqDeriv_isEqOnly_toSAEq S s heq) (.assoc S.plus S.plus_assoc X Y Z))

private theorem saeq_unit1_of_plus3_comm_left {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {X Y Z : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin S.plus X Y) Z))
    (heq : s.isEqOnly = true) :
    SAEq S.eqSpec S.negU S.pol.negR (.bin S.plus Y (.bin S.plus X Z)) (.const S.unit1) :=
  .symm (.trans (seqDeriv_isEqOnly_toSAEq S s heq)
    (.trans (.binCong S.plus (.comm S.plus S.plus_comm X Y) (.refl Z))
      (.assoc S.plus S.plus_assoc Y X Z)))

private theorem tame_outer_ctx_scope {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S)
    {outer inner2 ctx : SACtx U R} {r : SARule U R}
    (hpure : outer.isPurePlus S.plus = true)
    (hcomp : ctx = outer.comp inner2)
    (hscope : ctx.hasScopePred P.isAtom = true -> r.isEq = true) :
    forall X : SAForm U R, (SACtx.binL S.plus inner2 X).hasScopePred P.isAtom = true ->
      r.isEq = true := by
  intro X hsc
  simp only [SACtx.hasScopePred, P.plus_not_atom, Bool.false_or] at hsc
  have hctx : ctx.hasScopePred P.isAtom = true := by
    rw [hcomp, SACtx.hasScopePred_comp, ctx_hasScopePred_purePlus P outer hpure, Bool.false_or]
    exact hsc
  exact hscope hctx

private def tameSplitResidualStep {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (P : PreservableSystem S) {n' : Nat}
    (recSplit : TameSplitRec S P n')
    {B0 Cout A B C Crem : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0)
    (htInit : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom init)
    (hlen : init.plusLen <= n')
    (r : SARule U R) (hr : S.toSASystem.allows r = true)
    (hn : r.isPlusRule S.plus S.unit0 = false)
    (inner : SACtx U R)
    (hInnerScope : forall X : SAForm U R,
      (SACtx.binL S.plus inner X).hasScopePred P.isAtom = true -> r.isEq = true)
    (hC : P.isInterp C = true)
    (dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0 B0 (.bin S.plus (inner.fill (r.prem S.pol)) Cout))
    (dCout : SAPlusDeriv S.eqSpec S.plus S.unit0 Cout (.bin S.plus (.bin alpha A B) Crem))
    (dC : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (inner.fill (r.concl S.pol)) Crem) C) :
    TameShallowSplitResult S P A B alpha C (init.plusLen + 1) :=
  let P0 := inner.fill (r.prem S.pol)
  let dMove : SAPlusDeriv S.eqSpec S.plus S.unit0
      B0 (.bin S.plus (.bin alpha A B) (.bin S.plus P0 Crem)) :=
    .trans dPrem
      (.trans (.binCong S.plus (.refl P0) dCout)
        (.trans (.symm (SAPlusDeriv.assoc S.plus_assoc P0 (.bin alpha A B) Crem))
          (.trans (.binCong S.plus (SAPlusDeriv.comm S.plus_comm P0 (.bin alpha A B)) (.refl Crem))
            (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) P0 Crem))))
  let init' := appendPlusT init dMove
  let htInit' := seqTame_appendPlus P htInit dMove
  let res := recSplit hne init' htInit' (by rw [plusLen_appendPlusT]; exact hlen)
  have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
    Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT init dMove))
  let psi' : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR alpha) res.Q1 res.Q2) C :=
    .snoc res.psi (.binL S.plus inner Crem) r hr hn rfl rfl dC
  have hMid : P.isInterp (.bin S.plus (inner.fill (r.concl S.pol)) Crem) = true :=
    P.plus_preserves_interp _ _ (.symm dC) hC
  let htPsi' : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom psi' :=
    .snoc res.tame_psi hMid hC (hInnerScope Crem)
  TameShallowSplitResult.mk res.Q1 res.Q2 psi' res.phi1 res.phi2
    (tame_nat_le_succ hres) htPsi' res.tame_phi1 res.tame_phi2 res.atom_eq

private def tameShallowSplitOuterNonPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (P : PreservableSystem S) {n' : Nat}
    (recSplit : TameSplitRec S P n')
    {A B C B0 C0 : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0)
    (htInit : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom init)
    (hlen : init.plusLen <= n')
    (ctx : SACtx U R) (r : SARule U R) (hr : S.toSASystem.allows r = true)
    (hn : r.isPlusRule S.plus S.unit0 = false)
    (hp : B0 = ctx.fill (r.prem S.pol)) (hc : C0 = ctx.fill (r.concl S.pol))
    (heq : SAPlusDeriv S.eqSpec S.plus S.unit0 C0 (.bin S.plus (.bin alpha A B) C))
    (hscope : ctx.hasScopePred P.isAtom = true -> r.isEq = true)
    (hABC : P.isInterp (.bin S.plus (.bin alpha A B) C) = true)
    (decomp : OuterNonPlusDecomp S.plus ctx) :
    TameShallowSplitResult S P A B alpha C (init.plusLen + 1) :=
  have hAB : P.isInterp (.bin alpha A B) = true := (P.bin_interp_elim S.plus _ _ hABC).1
  have hC : P.isInterp C = true := (P.bin_interp_elim S.plus _ _ hABC).2
  have hA : P.isInterp A = true := (P.bin_interp_elim alpha A B hAB).1
  have hB : P.isInterp B = true := (P.bin_interp_elim alpha A B hAB).2
  match decomp with
  | .left outer r0 hne0 side inner hcomp hpure =>
      let hpure0 : outer.isPurePlus S.plus = true := hpure
      let hscopes := seqTame_outer_scope P hpure0 (Or.inl hcomp) hscope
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
          let dMove := SAPlusDeriv.trans dPrem
            (.binCong S.plus (by rw [hr0]; exact .refl _) dRest)
          let init' := appendPlusT init dMove
          let htInit' := seqTame_appendPlus P htInit dMove
          let res := recSplit hne init' htInit' (by rw [plusLen_appendPlusT]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT init dMove))
          let phi1' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A res.Q1) :=
            .snoc res.phi1 (.binL S.plus inner res.Q1) r hr hn rfl rfl
              (.binCong S.plus dL (.refl res.Q1))
          let d2 := SAPlusDeriv.binCong S.plus dR (SAPlusDeriv.refl res.Q2)
          let phi2' := appendPlusT res.phi2 d2
          have hQ1 : P.isInterp res.Q1 = true :=
            (P.bin_interp_elim S.plus _ res.Q1 (seqTame_end_interp res.tame_phi1)).2
          have hL : P.isInterp (inner.fill (r.concl S.pol)) = true :=
            P.plus_preserves_interp _ _ (.symm dL) hA
          have hMid : P.isInterp (.bin S.plus (inner.fill (r.concl S.pol)) res.Q1) = true :=
            P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hL hQ1
          have hEnd1 : P.isInterp (.bin S.plus A res.Q1) = true :=
            P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hA hQ1
          let htPhi1' : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phi1' :=
            .snoc res.tame_phi1 hMid hEnd1 (hscopes.1 res.Q1)
          let htPhi2' := seqTame_appendPlus P res.tame_phi2 d2
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2', SeqDeriv.plusLen]
            rw [plusLen_appendPlusT res.phi2 d2,
              Nat.add_right_comm res.phi1.plusLen 1 res.phi2.plusLen]
            exact Nat.add_le_add_right hres 1
          have hatom : P.isAtom alpha = true -> phi1'.isEqOnly = true /\ phi2'.isEqOnly = true := by
            intro ha
            have hrs := res.atom_eq ha
            have ha0 : P.isAtom r0 = true := by rw [hr0]; exact ha
            dsimp only [phi1', phi2', SeqDeriv.isEqOnly]
            rw [isEqOnly_appendPlusT, hrs.1, hrs.2, hscopes.2 ha0]
            exact And.intro rfl rfl
          TameShallowSplitResult.mk res.Q1 res.Q2 res.psi phi1' phi2' hbound
            res.tame_psi htPhi1' htPhi2' hatom
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S P recSplit hne init htInit hlen r hr hn
            (.binL r0 inner side) (tame_outer_ctx_scope P hpure0 hcomp hscope)
            hC dPrem dCout dC.symm
  | .right outer r0 hne0 side inner hcomp hpure =>
      let hpure0 : outer.isPurePlus S.plus = true := hpure
      let hscopes := seqTame_outer_scope P hpure0 (Or.inr hcomp) hscope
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
          let dMove := SAPlusDeriv.trans dPrem
            (.binCong S.plus (by rw [hr0]; exact .refl _) dRest)
          let init' := appendPlusT init dMove
          let htInit' := seqTame_appendPlus P htInit dMove
          let res := recSplit hne init' htInit' (by rw [plusLen_appendPlusT]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT init dMove))
          let d1 := SAPlusDeriv.binCong S.plus dL (SAPlusDeriv.refl res.Q1)
          let phi1' := appendPlusT res.phi1 d1
          let phi2' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B res.Q2) :=
            .snoc res.phi2 (.binL S.plus inner res.Q2) r hr hn rfl rfl
              (.binCong S.plus dR (.refl res.Q2))
          have hQ2 : P.isInterp res.Q2 = true :=
            (P.bin_interp_elim S.plus _ res.Q2 (seqTame_end_interp res.tame_phi2)).2
          have hR : P.isInterp (inner.fill (r.concl S.pol)) = true :=
            P.plus_preserves_interp _ _ (.symm dR) hB
          have hMid : P.isInterp (.bin S.plus (inner.fill (r.concl S.pol)) res.Q2) = true :=
            P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hR hQ2
          have hEnd2 : P.isInterp (.bin S.plus B res.Q2) = true :=
            P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hB hQ2
          let htPhi1' := seqTame_appendPlus P res.tame_phi1 d1
          let htPhi2' : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phi2' :=
            .snoc res.tame_phi2 hMid hEnd2 (hscopes.1 res.Q2)
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2', SeqDeriv.plusLen]
            rw [plusLen_appendPlusT res.phi1 d1,
              <- Nat.add_assoc res.phi1.plusLen res.phi2.plusLen 1]
            exact Nat.add_le_add_right hres 1
          have hatom : P.isAtom alpha = true -> phi1'.isEqOnly = true /\ phi2'.isEqOnly = true := by
            intro ha
            have hrs := res.atom_eq ha
            have ha0 : P.isAtom r0 = true := by rw [hr0]; exact ha
            dsimp only [phi1', phi2', SeqDeriv.isEqOnly]
            rw [isEqOnly_appendPlusT, hrs.1, hrs.2, hscopes.2 ha0]
            exact And.intro rfl rfl
          TameShallowSplitResult.mk res.Q1 res.Q2 res.psi phi1' phi2' hbound
            res.tame_psi htPhi1' htPhi2' hatom
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S P recSplit hne init htInit hlen r hr hn
            (.binR r0 side inner) (tame_outer_ctx_scope P hpure0 hcomp hscope)
            hC dPrem dCout dC.symm

private def tameCase9Tail {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R)
    {gamma : R} {P QSide R0 TSide GQ1 GQ2 Cout C : SAForm U R} (hgt : gamma = S.times)
    (psiG : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR gamma) GQ1 GQ2) Cout)
    (dTail : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.bin S.plus (.bin S.times P R0) Cout) (.bin S.plus QSide TSide)) C) :
    SeqDeriv S.toSASystem S.unit0
      (.bin S.times (.bin S.plus (.bin S.plus P GQ1) QSide)
        (.bin S.plus (.bin S.plus R0 GQ2) TSide)) C :=
  let sDown1 := (SeqDeriv.singleRule
    (.down S.times S.plus (.bin S.plus P GQ1) QSide (.bin S.plus R0 GQ2) TSide)
    (S.allows_down _ _ _ _ _) rfl).cast rfl
    (congrArg (fun r => SAForm.bin S.plus
      (.bin S.times (.bin S.plus P GQ1) (.bin S.plus R0 GQ2))
      (.bin r QSide TSide)) S.weakOf_times)
  let sDown2 := ((SeqDeriv.singleRule
    (.down S.times S.plus P GQ1 R0 GQ2) (S.allows_down _ _ _ _ _) rfl).cast rfl
    (congrArg (fun r => SAForm.bin S.plus
      (.bin S.times P R0) (.bin r GQ1 GQ2)) S.weakOf_times)).inCtx
    (.binL S.plus .hole (.bin S.plus QSide TSide))
  let sPsiG := (psiG.cast
    (congrArg (fun r => SAForm.bin r GQ1 GQ2) (by rw [hgt, S.times_dual])) rfl).inCtx
    (.binL S.plus (.binR S.plus (.bin S.times P R0) .hole) (.bin S.plus QSide TSide))
  appendPlusT (sDown1.append (sDown2.append sPsiG)) dTail

private theorem seqTame_tameCase9Tail {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S)
    {gamma : R} {P QSide R0 TSide GQ1 GQ2 Cout C : SAForm U R} (hgt : gamma = S.times)
    (psiG : SeqDeriv S.toSASystem S.unit0 (.bin (S.pol.negR gamma) GQ1 GQ2) Cout)
    (htPsiG : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom psiG)
    (hPR0 : Ps.isInterp (.bin gamma P R0) = true)
    (hQSide : Ps.isInterp QSide = true) (hTSide : Ps.isInterp TSide = true)
    (hP1 : Ps.isInterp (.bin S.plus P GQ1) = true)
    (hR2 : Ps.isInterp (.bin S.plus R0 GQ2) = true)
    (dTail : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.bin S.plus (.bin S.times P R0) Cout) (.bin S.plus QSide TSide)) C) :
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom
      (tameCase9Tail S hgt psiG dTail) := by
  dsimp only [tameCase9Tail]
  have hGQ12 : Ps.isInterp (.bin (S.pol.negR gamma) GQ1 GQ2) = true :=
    seqTame_start_interp htPsiG
  have hneg : S.pol.negR gamma = S.plus := by rw [hgt, S.times_dual]
  have hQ12P : Ps.isInterp (.bin S.plus GQ1 GQ2) = true := by
    rw [hneg] at hGQ12; exact hGQ12
  have hQ12W : Ps.isInterp (.bin (S.pol.weakOf S.times) GQ1 GQ2) = true := by
    rw [S.weakOf_times]; exact hQ12P
  have hP1Q := Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hP1 hQSide
  have hR2T := Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hR2 hTSide
  have hPrem1 : Ps.isInterp (.bin S.times (.bin S.plus (.bin S.plus P GQ1) QSide)
      (.bin S.plus (.bin S.plus R0 GQ2) TSide)) = true :=
    Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom hP1Q hR2T
  have hLeftMid : Ps.isInterp (.bin S.times (.bin S.plus P GQ1) (.bin S.plus R0 GQ2)) =
      true :=
    Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom hP1 hR2
  have hQT : Ps.isInterp (.bin S.plus QSide TSide) = true :=
    Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hQSide hTSide
  have hQTw : Ps.isInterp (.bin (S.pol.weakOf S.times) QSide TSide) = true := by
    rw [S.weakOf_times]; exact hQT
  have hsDown1 := seqTame_cast rfl
    (congrArg (fun r => SAForm.bin S.plus
      (.bin S.times (.bin S.plus P GQ1) (.bin S.plus R0 GQ2))
      (.bin r QSide TSide)) S.weakOf_times)
    (seqTame_singleRule Ps
      (.down S.times S.plus (.bin S.plus P GQ1) QSide (.bin S.plus R0 GQ2) TSide)
      (S.allows_down _ _ _ _ _) rfl hPrem1
      (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hLeftMid hQTw))
  have hPR0t : Ps.isInterp (.bin S.times P R0) = true := by rw [<- hgt]; exact hPR0
  have hsDown2Inner := seqTame_cast rfl
    (congrArg (fun r => SAForm.bin S.plus (.bin S.times P R0) (.bin r GQ1 GQ2))
      S.weakOf_times)
    (seqTame_singleRule Ps (.down S.times S.plus P GQ1 R0 GQ2)
      (S.allows_down _ _ _ _ _) rfl hLeftMid
      (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hPR0t hQ12W))
  have hsDown2 := seqTame_inCtx_nonAtom Ps (.binL S.plus .hole (.bin S.plus QSide TSide))
    (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) hsDown2Inner
    (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hLeftMid hQT)
  have hsPsiG := seqTame_inCtx_nonAtom Ps
    (.binL S.plus (.binR S.plus (.bin S.times P R0) .hole) (.bin S.plus QSide TSide))
    (by simp [SACtx.hasScopePred, Ps.plus_not_atom])
    (seqTame_cast
      (congrArg (fun r => SAForm.bin r GQ1 GQ2) (by rw [hgt, S.times_dual])) rfl
      htPsiG)
    (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom
      (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hPR0t hQ12P) hQT)
  exact seqTame_appendPlus Ps (seqTame_append Ps hsDown1 (seqTame_append Ps hsDown2 hsPsiG)) dTail

private def tameShallowSplitDown {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) {n' : Nat}
    (recSplit : TameSplitRec S Ps n')
    {A B C B0 Cout : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0)
    (htInit : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom init)
    (hlen : init.plusLen <= n')
    (gamma beta : R) (P Q R0 T : SAForm U R)
    (hr : S.toSASystem.allows (.down gamma beta P Q R0 T) = true)
    (hConclInterp : Ps.isInterp
      (.bin S.plus (.bin gamma P R0) (.bin (S.pol.weakOf gamma) Q T)) = true)
    (hC : Ps.isInterp C = true)
    (dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0 B0
      (.bin S.plus ((SARule.down gamma beta P Q R0 T).prem S.pol) Cout))
    (dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus ((SARule.down gamma beta P Q R0 T).concl S.pol) Cout)
      (.bin S.plus (.bin alpha A B) C)) :
    TameShallowSplitResult S Ps A B alpha C (init.plusLen + 1) := by
  have hb : beta = S.plus := by
    dsimp only [SplittableSystem.toSASystem, SASystem.allows] at hr
    exact decide_eq_true_iff.mp hr
  subst hb
  have hConclSub := Ps.bin_interp_elim S.plus _ _ hConclInterp
  have hPR0 : Ps.isInterp (.bin gamma P R0) = true := hConclSub.1
  have hQT : Ps.isInterp (.bin (S.pol.weakOf gamma) Q T) = true := hConclSub.2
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
      let init' := appendPlusT init dInit
      let htInit' := seqTame_appendPlus Ps htInit dInit
      let res := recSplit hne init' htInit' (by rw [plusLen_appendPlusT]; exact hlen)
      have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
        Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT init dInit))
      exact TameShallowSplitResult.mk res.Q1 res.Q2 res.psi res.phi1 res.phi2
        (tame_nat_le_succ hres) res.tame_psi res.tame_phi1 res.tame_phi2 res.atom_eq
  | isFalse hgn =>
      let dAssoc : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin gamma P R0) (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) Cout))
          (.bin S.plus (.bin alpha A B) C) :=
        .trans (.symm (SAPlusDeriv.assoc S.plus_assoc (.bin gamma P R0)
          (.bin (S.pol.weakOf gamma) Q T) Cout)) dConcl
      cases saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hgn hne P R0 (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) Cout) A B C dAssoc with
      | matched hga dP dR dRest =>
          let dStep : SAPlusDeriv S.eqSpec S.plus S.unit0
              B0 (.bin S.plus (.bin alpha (.bin S.plus P Q) (.bin S.plus R0 T)) Cout) :=
            .trans dPrem (by rw [<- hga]; exact .refl _)
          let init' := appendPlusT init dStep
          let htInit' := seqTame_appendPlus Ps htInit dStep
          let res := recSplit hne init' htInit' (by rw [plusLen_appendPlusT]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT init dStep))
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
          let phi1' := appendPlusT res.phi1 d1
          let phi2' := appendPlusT res.phi2 d2
          have hatom : Ps.isAtom alpha = true ->
              phi1'.isEqOnly = true /\ phi2'.isEqOnly = true := by
            intro ha
            have hrs := res.atom_eq ha
            dsimp only [phi1', phi2']
            rw [isEqOnly_appendPlusT, isEqOnly_appendPlusT]
            exact hrs
          have hPremJoin : Ps.isInterp
              (.bin (S.pol.negR alpha) (.bin S.plus Q res.Q1) (.bin S.plus T res.Q2)) = true := by
            cases ha : Ps.isAtom alpha
            . have hPQ := Ps.bin_interp_elim S.plus _ _ (seqTame_end_interp res.tame_phi1)
              have hRT := Ps.bin_interp_elim S.plus _ _ (seqTame_end_interp res.tame_phi2)
              have hQ := (Ps.bin_interp_elim S.plus P Q hPQ.1).2
              have hT := (Ps.bin_interp_elim S.plus R0 T hRT.1).2
              have hQ1 := Ps.interp_nonAtom_bin S.plus Q res.Q1 Ps.plus_not_atom hQ hPQ.2
              have hQ2 := Ps.interp_nonAtom_bin S.plus T res.Q2 Ps.plus_not_atom hT hRT.2
              exact Ps.interp_nonAtom_bin (S.pol.negR alpha) Q1 Q2
                (by rw [Ps.nonAtom_negR]; exact ha) hQ1 hQ2
            . have hrs := res.atom_eq ha
              have hPRa : Ps.isInterp (.bin alpha P R0) = true := by rw [<- hga]; exact hPR0
              have h1 := saeq_unit1_of_plus3_left S res.phi1 hrs.1
              have h2 := saeq_unit1_of_plus3_left S res.phi2 hrs.2
              have hj := Ps.atom_comp_interp alpha P R0 Q1 Q2 ha hPRa h1 h2
              rw [Ps.atom_selfDual alpha ha]
              exact hj
          let sJoin := downStrongOrWeakJoinT S alpha Q res.Q1 T res.Q2 (S.pol.isStrong alpha) rfl
          have hQTa : Ps.isInterp (.bin (S.pol.weakOf alpha) Q T) = true := by
            rw [<- hga]; exact hQT
          have hsJoinT := seqTame_downStrongOrWeakJoinT Ps alpha Q res.Q1 T res.Q2
            hPremJoin hQTa (seqTame_start_interp res.tame_psi) (S.pol.isStrong alpha) rfl
          have hsCtxPsi := seqTame_inCtx_nonAtom Ps (.binR S.plus (.bin (S.pol.weakOf alpha) Q T) .hole)
            (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) res.tame_psi
            (by
              rw [SACtx.fill]
              exact Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hQTa
                (seqTame_start_interp res.tame_psi))
          let dRestAlpha : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin (S.pol.weakOf alpha) Q T) Cout) C := by
            rw [hga] at dRest; exact dRest
          let psi' := appendPlusT (sJoin.append (res.psi.inCtx
            (.binR S.plus (.bin (S.pol.weakOf alpha) Q T) .hole))) dRestAlpha
          let htPsi' := seqTame_appendPlus Ps (seqTame_append Ps hsJoinT hsCtxPsi) dRestAlpha
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2', SeqDeriv.plusLen]
            rw [plusLen_appendPlusT res.phi1 d1, plusLen_appendPlusT res.phi2 d2]
            exact tame_nat_le_succ hres
          exact TameShallowSplitResult.mk Q1 Q2 psi' phi1' phi2' hbound
            htPsi' (seqTame_appendPlus Ps res.tame_phi1 d1)
            (seqTame_appendPlus Ps res.tame_phi2 d2) hatom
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
                  exact tameSplitResidualStep S Ps recSplit hne init htInit hlen
                    (.down gamma S.plus P Q R0 T) hr rfl .hole
                    (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
                    dPrem dCout'
                    (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin gamma P R0)
                        (.bin (S.pol.weakOf gamma) Q T) Cout')
                      (.trans (.binCong S.plus (.refl _)
                        (.trans (by rw [hwp]; exact .refl _) dCrem)) dC1.symm))
              | inLeft QT' dQT dCrem =>
                  have hQTplus : Ps.isInterp (.bin S.plus Q T) = true := by
                    rw [<- hwp]; exact hQT
                  have hQ := (Ps.bin_interp_elim S.plus Q T hQTplus).1
                  have hT := (Ps.bin_interp_elim S.plus Q T hQTplus).2
                  cases saPlusDerivSplitPlusTwo S.plus_assoc S.plus_comm S.unit0_of_plus
                      hne dQT with
                  | inLeft Q' dQ dQT1 =>
                      let initG := appendPlusT init dPrem
                      let htInitG := seqTame_appendPlus Ps htInit dPrem
                      let resG := recSplit hgn initG htInitG (by rw [plusLen_appendPlusT]; exact hlen)
                      have hG : resG.phi1.plusLen + resG.phi2.plusLen + 1 <= init.plusLen :=
                        Nat.le_trans resG.hlen (Nat.le_of_eq (plusLen_appendPlusT init dPrem))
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
                      let phi1A := appendPlusT resG.phi1 dPhi1
                      let htPhi1A := seqTame_appendPlus Ps resG.tame_phi1 dPhi1
                      let resA := recSplit hne phi1A htPhi1A
                        (by rw [plusLen_appendPlusT]; exact Nat.le_trans (tame_nat_fst_le hG) hlen)
                      have hA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resG.phi1.plusLen :=
                        Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusT resG.phi1 dPhi1))
                      have hEndPhi1A := Ps.bin_interp_elim S.plus (.bin alpha A B)
                        (.bin S.plus (.bin S.plus P resG.Q1) Q') (seqTame_end_interp htPhi1A)
                      have hEndSub := Ps.bin_interp_elim S.plus (.bin S.plus P resG.Q1) Q' hEndPhi1A.2
                      have hP1 := hEndSub.1
                      have hQ' := hEndSub.2
                      have hR2All := Ps.bin_interp_elim S.plus _ resG.Q2 (seqTame_end_interp resG.tame_phi2)
                      have hR0 := (Ps.bin_interp_elim S.plus R0 T hR2All.1).1
                      have hR2 := Ps.interp_nonAtom_bin S.plus R0 resG.Q2 Ps.plus_not_atom hR0 hR2All.2
                      let sIntro := allowsEqStepT S
                        (.unitIntroR S.times S.unit1 (.bin S.plus (.bin S.plus P resG.Q1) Q'))
                        (beq_iff_eq.mpr S.unit1_of_times)
                      have hsIntroT := seqTame_allowsEqStepT Ps
                        (.unitIntroR S.times S.unit1 (.bin S.plus (.bin S.plus P resG.Q1) Q'))
                        (beq_iff_eq.mpr S.unit1_of_times) hEndPhi1A.2
                        (Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom hEndPhi1A.2 Ps.interp_unit1)
                      let dPhi2G : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus R0 T) resG.Q2)
                          (.bin S.plus (.bin S.plus R0 resG.Q2) T) :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc R0 T resG.Q2)
                          (.trans (.binCong S.plus (.refl R0) (SAPlusDeriv.comm S.plus_comm T resG.Q2))
                            (.symm (SAPlusDeriv.assoc S.plus_assoc R0 resG.Q2 T)))
                      let phi2G := appendPlusT resG.phi2 dPhi2G
                      let htPhi2G := seqTame_appendPlus Ps resG.tame_phi2 dPhi2G
                      let sFeed := phi2G.inCtx
                        (.binR S.times (.bin S.plus (.bin S.plus P resG.Q1) Q') .hole)
                      have hsFeedT := seqTame_inCtx_nonAtom Ps
                        (.binR S.times (.bin S.plus (.bin S.plus P resG.Q1) Q') .hole)
                        (by simp [SACtx.hasScopePred, Ps.times_not_atom]) htPhi2G
                        (Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom hEndPhi1A.2 Ps.interp_unit1)
                      let dTail : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus (.bin S.times P R0) Cout) (.bin S.plus Q' T))
                          C :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc (.bin S.times P R0) Cout (.bin S.plus Q' T))
                          (.trans (.binCong S.plus (.refl (.bin S.times P R0))
                            (.trans (SAPlusDeriv.comm S.plus_comm Cout (.bin S.plus Q' T))
                              (.trans (.binCong S.plus dQT1 (.refl Cout)) dCrem)))
                            (.trans (by rw [hgt]; exact .refl _) dC1.symm))
                      let sTail := tameCase9Tail S hgt resG.psi dTail
                      have hsTailT := seqTame_tameCase9Tail S Ps hgt resG.psi resG.tame_psi
                        hPR0 hQ' hT hP1 hR2 dTail
                      let psi' := ((resA.psi.append sIntro).append sFeed).append sTail
                      let htPsi' := seqTame_append Ps
                        (seqTame_append Ps (seqTame_append Ps resA.tame_psi hsIntroT) hsFeedT) hsTailT
                      exact TameShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
                        (tame_nat_le_succ (Nat.le_trans hA (tame_nat_fst_le hG)))
                        htPsi' resA.tame_phi1 resA.tame_phi2 resA.atom_eq
                  | inRight T' dT dQT1 =>
                      let initG := appendPlusT init dPrem
                      let htInitG := seqTame_appendPlus Ps htInit dPrem
                      let resG := recSplit hgn initG htInitG (by rw [plusLen_appendPlusT]; exact hlen)
                      have hG : resG.phi1.plusLen + resG.phi2.plusLen + 1 <= init.plusLen :=
                        Nat.le_trans resG.hlen (Nat.le_of_eq (plusLen_appendPlusT init dPrem))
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
                      let phi2A := appendPlusT resG.phi2 dPhi2
                      let htPhi2A := seqTame_appendPlus Ps resG.tame_phi2 dPhi2
                      let resA := recSplit hne phi2A htPhi2A
                        (by rw [plusLen_appendPlusT]; exact Nat.le_trans (tame_nat_snd_le hG) hlen)
                      have hA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resG.phi2.plusLen :=
                        Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusT resG.phi2 dPhi2))
                      have hEndPhi2A := Ps.bin_interp_elim S.plus (.bin alpha A B)
                        (.bin S.plus (.bin S.plus R0 resG.Q2) T') (seqTame_end_interp htPhi2A)
                      have hEndSub := Ps.bin_interp_elim S.plus (.bin S.plus R0 resG.Q2) T' hEndPhi2A.2
                      have hR2 := hEndSub.1
                      have hT' := hEndSub.2
                      have hP1All := Ps.bin_interp_elim S.plus _ resG.Q1 (seqTame_end_interp resG.tame_phi1)
                      have hP := (Ps.bin_interp_elim S.plus P Q hP1All.1).1
                      have hP1 := Ps.interp_nonAtom_bin S.plus P resG.Q1 Ps.plus_not_atom hP hP1All.2
                      let sIntro := allowsEqStepT S
                        (.unitIntroL S.times S.unit1 (.bin S.plus (.bin S.plus R0 resG.Q2) T'))
                        (beq_iff_eq.mpr S.unit1_of_times)
                      have hsIntroT := seqTame_allowsEqStepT Ps
                        (.unitIntroL S.times S.unit1 (.bin S.plus (.bin S.plus R0 resG.Q2) T'))
                        (beq_iff_eq.mpr S.unit1_of_times) hEndPhi2A.2
                        (Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom Ps.interp_unit1 hEndPhi2A.2)
                      let dPhi1G : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus P Q) resG.Q1)
                          (.bin S.plus (.bin S.plus P resG.Q1) Q) :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc P Q resG.Q1)
                          (.trans (.binCong S.plus (.refl P) (SAPlusDeriv.comm S.plus_comm Q resG.Q1))
                            (.symm (SAPlusDeriv.assoc S.plus_assoc P resG.Q1 Q)))
                      let phi1G := appendPlusT resG.phi1 dPhi1G
                      let htPhi1G := seqTame_appendPlus Ps resG.tame_phi1 dPhi1G
                      let sFeed := phi1G.inCtx
                        (.binL S.times .hole (.bin S.plus (.bin S.plus R0 resG.Q2) T'))
                      have hsFeedT := seqTame_inCtx_nonAtom Ps
                        (.binL S.times .hole (.bin S.plus (.bin S.plus R0 resG.Q2) T'))
                        (by simp [SACtx.hasScopePred, Ps.times_not_atom]) htPhi1G
                        (Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom Ps.interp_unit1 hEndPhi2A.2)
                      let dTail : SAPlusDeriv S.eqSpec S.plus S.unit0
                          (.bin S.plus (.bin S.plus (.bin S.times P R0) Cout) (.bin S.plus Q T'))
                          C :=
                        .trans (SAPlusDeriv.assoc S.plus_assoc (.bin S.times P R0) Cout (.bin S.plus Q T'))
                          (.trans (.binCong S.plus (.refl (.bin S.times P R0))
                            (.trans (SAPlusDeriv.comm S.plus_comm Cout (.bin S.plus Q T'))
                              (.trans (.binCong S.plus dQT1 (.refl Cout)) dCrem)))
                            (.trans (by rw [hgt]; exact .refl _) dC1.symm))
                      let sTail := tameCase9Tail S hgt resG.psi dTail
                      have hsTailT := seqTame_tameCase9Tail S Ps hgt resG.psi resG.tame_psi
                        hPR0 hQ hT' hP1 hR2 dTail
                      let psi' := ((resA.psi.append sIntro).append sFeed).append sTail
                      let htPsi' := seqTame_append Ps
                        (seqTame_append Ps (seqTame_append Ps resA.tame_psi hsIntroT) hsFeedT) hsTailT
                      exact TameShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
                        (tame_nat_le_succ (Nat.le_trans hA (tame_nat_snd_le hG)))
                        htPsi' resA.tame_phi1 resA.tame_phi2 resA.atom_eq
          | isFalse hwne =>
              cases saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
                  hwne hne Q T Cout A B Crem1 dRest1 with
              | matched hwa dQ dT dRest2 =>
                  let init' := appendPlusT init dPrem
                  let htInit' := seqTame_appendPlus Ps htInit dPrem
                  let res := recSplit hgn init' htInit' (by rw [plusLen_appendPlusT]; exact hlen)
                  have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
                    Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT init dPrem))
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
                  let phi1' := appendPlusT res.phi1 d1
                  let phi2' := appendPlusT res.phi2 d2
                  have hatom : Ps.isAtom alpha = true ->
                      phi1'.isEqOnly = true /\ phi2'.isEqOnly = true := by
                    intro ha
                    have hg : Ps.isAtom gamma = true := by
                      rw [<- Ps.isAtom_weakOf gamma, hwa]; exact ha
                    have hrs := res.atom_eq hg
                    dsimp only [phi1', phi2']
                    rw [isEqOnly_appendPlusT, isEqOnly_appendPlusT]
                    exact hrs
                  have hPremJoin : Ps.isInterp
                      (.bin (S.pol.negR alpha) Q1 Q2) = true := by
                    cases ha : Ps.isAtom alpha
                    . have hPQ := Ps.bin_interp_elim S.plus _ _ (seqTame_end_interp res.tame_phi1)
                      have hRT := Ps.bin_interp_elim S.plus _ _ (seqTame_end_interp res.tame_phi2)
                      have hP := (Ps.bin_interp_elim S.plus P Q hPQ.1).1
                      have hR := (Ps.bin_interp_elim S.plus R0 T hRT.1).1
                      have hQ1 := Ps.interp_nonAtom_bin S.plus P res.Q1 Ps.plus_not_atom hP hPQ.2
                      have hQ2 := Ps.interp_nonAtom_bin S.plus R0 res.Q2 Ps.plus_not_atom hR hRT.2
                      exact Ps.interp_nonAtom_bin (S.pol.negR alpha) Q1 Q2
                        (by rw [Ps.nonAtom_negR]; exact ha) hQ1 hQ2
                    . have hg : Ps.isAtom gamma = true := by
                        rw [<- Ps.isAtom_weakOf gamma, hwa]; exact ha
                      have hrs := res.atom_eq hg
                      have hQTa : Ps.isInterp (.bin alpha Q T) = true := by
                        rw [<- hwa]; exact hQT
                      have h1 := saeq_unit1_of_plus3_comm_left S res.phi1 hrs.1
                      have h2 := saeq_unit1_of_plus3_comm_left S res.phi2 hrs.2
                      have hj := Ps.atom_comp_interp alpha Q T Q1 Q2 ha hQTa h1 h2
                      rw [Ps.atom_selfDual alpha ha]
                      exact hj
                  let sJoin := downRightMatchJoinT S hwa P res.Q1 R0 res.Q2 (S.pol.isStrong gamma) rfl
                  have hsJoinT := seqTame_downRightMatchJoinT Ps hwa P res.Q1 R0 res.Q2
                    hPremJoin hPR0 (seqTame_start_interp res.tame_psi) (S.pol.isStrong gamma) rfl
                  have hsPsiCtx := seqTame_inCtx_nonAtom Ps (.binR S.plus (.bin gamma P R0) .hole)
                    (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) res.tame_psi
                    (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hPR0
                      (seqTame_start_interp res.tame_psi))
                  let dTail2 := SAPlusDeriv.binCong S.plus (.refl (.bin gamma P R0)) dRest2
                  let psi' := appendPlusT (appendPlusT
                    (sJoin.append (res.psi.inCtx (.binR S.plus (.bin gamma P R0) .hole)))
                    dTail2) dC1.symm
                  let htPsi' := seqTame_appendPlus Ps (seqTame_appendPlus Ps
                    (seqTame_append Ps hsJoinT hsPsiCtx) dTail2) dC1.symm
                  have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
                    dsimp only [phi1', phi2', SeqDeriv.plusLen]
                    rw [plusLen_appendPlusT res.phi1 d1, plusLen_appendPlusT res.phi2 d2]
                    exact tame_nat_le_succ hres
                  exact TameShallowSplitResult.mk Q1 Q2 psi' phi1' phi2' hbound
                    htPsi' (seqTame_appendPlus Ps res.tame_phi1 d1)
                    (seqTame_appendPlus Ps res.tame_phi2 d2) hatom
              | inResidual Crem2 dC2 dCout2 =>
                  exact tameSplitResidualStep S Ps recSplit hne init htInit hlen
                    (.down gamma S.plus P Q R0 T) hr rfl .hole
                    (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
                    dPrem dCout2
                    (.trans (SAPlusDeriv.assoc S.plus_assoc (.bin gamma P R0)
                        (.bin (S.pol.weakOf gamma) Q T) Crem2)
                      (.trans (.binCong S.plus (.refl _) dC2.symm) dC1.symm))

private def tameShallowSplitConstConcl {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) {n' : Nat}
    (recSplit : TameSplitRec S Ps n')
    {A B C B0 Cout : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0)
    (htInit : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom init)
    (hlen : init.plusLen <= n')
    (r : SARule U R) (hr : S.toSASystem.allows r = true)
    (hn : r.isPlusRule S.plus S.unit0 = false)
    (z : U) (hconcl : r.concl S.pol = .const z)
    (hC : Ps.isInterp C = true)
    (dPrem : SAPlusDeriv S.eqSpec S.plus S.unit0 B0 (.bin S.plus (r.prem S.pol) Cout))
    (dConcl : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (r.concl S.pol) Cout) (.bin S.plus (.bin alpha A B) C)) :
    TameShallowSplitResult S Ps A B alpha C (init.plusLen + 1) :=
  let dConclZ : SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus (.const z) Cout) (.bin S.plus (.bin alpha A B) C) :=
    .trans (by rw [<- hconcl]; exact .refl _) dConcl
  let res := saPlusDerivConstPlusCancel S.plus_assoc S.plus_comm S.unit0_of_plus z hne dConclZ
  tameSplitResidualStep S Ps recSplit hne init htInit hlen r hr hn .hole
    (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
    dPrem res.2.1 (.trans (by rw [hconcl]; exact .refl _) res.2.2)

private def tameShallowSplitEq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) {n' : Nat}
    (recSplit : TameSplitRec S Ps n')
    {A B C B0 Cout : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (init : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) B0)
    (htInit : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom init)
    (hlen : init.plusLen <= n') :
    (step : SAEqStep U R) ->
    S.toSASystem.allows (.eq step) = true ->
    (SARule.eq step).isPlusRule S.plus S.unit0 = false ->
    Ps.isInterp step.concl = true ->
    Ps.isInterp C = true ->
    SAPlusDeriv S.eqSpec S.plus S.unit0 B0 (.bin S.plus step.prem Cout) ->
    SAPlusDeriv S.eqSpec S.plus S.unit0
      (.bin S.plus step.concl Cout) (.bin S.plus (.bin alpha A B) C) ->
    TameShallowSplitResult S Ps A B alpha C (init.plusLen + 1)
  | .assocL r0 X Y Z => fun hr hn hStep hC dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne X (.bin r0 Y Z) Cout A B C dConcl with
      | .matched ha0 dX dYZ dRest =>
          have hra : Ps.isAtom alpha = false := by
            cases ha : Ps.isAtom alpha
            . rfl
            . have hr0a : Ps.isAtom r0 = true := by rw [ha0]; exact ha
              have hbad := Ps.atom_nonAssoc r0 hr0a
              dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
              rw [hr] at hbad; cases hbad
          have hna : Ps.isAtom (S.pol.negR alpha) = false := by
            rw [Ps.nonAtom_negR]; exact hra
          let dStep := SAPlusDeriv.trans dPrem
            (.binCong S.plus (by rw [ha0]; exact .refl _) dRest)
          let init1 := appendPlusT init dStep
          let htInit1 := seqTame_appendPlus Ps htInit dStep
          let res1 := recSplit hne init1 htInit1 (by rw [plusLen_appendPlusT]; exact hlen)
          have hres1 : res1.phi1.plusLen + res1.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res1.hlen (Nat.le_of_eq (plusLen_appendPlusT init dStep))
          let res2 := recSplit hne res1.phi1 res1.tame_phi1
            (Nat.le_trans (tame_nat_fst_le hres1) hlen)
          let Q1 := res2.Q1
          let Q2 := SAForm.bin (S.pol.negR alpha) res2.Q2 res1.Q2
          let sAssoc := allowsEqStepT S (.assocR (S.pol.negR alpha) res2.Q1 res2.Q2 res1.Q2)
            (S.dualClosed.assoc_dual alpha (by rw [<- ha0]; exact hr))
          have hQ12 : Ps.isInterp (.bin (S.pol.negR alpha) res2.Q1 res2.Q2) = true :=
            seqTame_start_interp res2.tame_psi
          have hQ12E := Ps.bin_interp_elim (S.pol.negR alpha) res2.Q1 res2.Q2 hQ12
          have hR1E := Ps.bin_interp_elim (S.pol.negR alpha) res1.Q1 res1.Q2
            (seqTame_start_interp res1.tame_psi)
          have hsAssocT := seqTame_allowsEqStepT Ps
            (.assocR (S.pol.negR alpha) res2.Q1 res2.Q2 res1.Q2)
            (S.dualClosed.assoc_dual alpha (by rw [<- ha0]; exact hr))
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hQ12E.1
              (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hQ12E.2 hR1E.2))
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hQ12 hR1E.2)
          have hsCtxPsi2 := seqTame_inCtx_nonAtom Ps
            (.binL (S.pol.negR alpha) .hole res1.Q2)
            (by simp [SACtx.hasScopePred, hna]) res2.tame_psi
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hQ12 hR1E.2)
          let psi' := (sAssoc.append (res2.psi.inCtx (.binL (S.pol.negR alpha) .hole res1.Q2))).append
            res1.psi
          let htPsi' := seqTame_append Ps (seqTame_append Ps hsAssocT hsCtxPsi2) res1.tame_psi
          let dX' := SAPlusDeriv.binCong S.plus dX (SAPlusDeriv.refl Q1)
          let dY : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin alpha Y Z) Q2) (.bin S.plus B Q2) :=
            .binCong S.plus (by rw [<- ha0]; exact dYZ) (.refl Q2)
          let sJoin := unit1StrongDownJoinT S Y res2.Q2 Z res1.Q2 res2.phi2 res1.phi2
            (S.pol.isStrong alpha) rfl
          let htJoin := seqTame_unit1StrongDownJoinT Ps hra Y res2.Q2 Z res1.Q2
            res2.tame_phi2 res1.tame_phi2 (S.pol.isStrong alpha) rfl
          let phi1' := appendPlusT res2.phi1 dX'
          let phi2' := appendPlusT sJoin dY
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_appendPlusT res2.phi1 dX', plusLen_appendPlusT sJoin dY,
              plusLen_unit1StrongDownJoinT S hne]
            exact tame_nat_assoc_len res2.hlen hres1
          TameShallowSplitResult.mk Q1 Q2 psi' phi1' phi2' hbound
            htPsi' (seqTame_appendPlus Ps res2.tame_phi1 dX')
            (seqTame_appendPlus Ps htJoin dY) (fun ha => by rw [hra] at ha; cases ha)
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen (.eq (.assocL r0 X Y Z))
            hr hn .hole (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout dC.symm
  | .assocR r0 X Y Z => fun hr hn hStep hC dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne (.bin r0 X Y) Z Cout A B C dConcl with
      | .matched ha0 dXY dZ dRest =>
          have hra : Ps.isAtom alpha = false := by
            cases ha : Ps.isAtom alpha
            . rfl
            . have hr0a : Ps.isAtom r0 = true := by rw [ha0]; exact ha
              have hbad := Ps.atom_nonAssoc r0 hr0a
              dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
              rw [hr] at hbad; cases hbad
          have hna : Ps.isAtom (S.pol.negR alpha) = false := by
            rw [Ps.nonAtom_negR]; exact hra
          let dStep := SAPlusDeriv.trans dPrem
            (.binCong S.plus (by rw [ha0]; exact .refl _) dRest)
          let init1 := appendPlusT init dStep
          let htInit1 := seqTame_appendPlus Ps htInit dStep
          let res1 := recSplit hne init1 htInit1 (by rw [plusLen_appendPlusT]; exact hlen)
          have hres1 : res1.phi1.plusLen + res1.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res1.hlen (Nat.le_of_eq (plusLen_appendPlusT init dStep))
          let res2 := recSplit hne res1.phi2 res1.tame_phi2
            (Nat.le_trans (tame_nat_snd_le hres1) hlen)
          let Q1 := SAForm.bin (S.pol.negR alpha) res1.Q1 res2.Q1
          let Q2 := res2.Q2
          let sAssoc := allowsEqStepT S (.assocL (S.pol.negR alpha) res1.Q1 res2.Q1 res2.Q2)
            (S.dualClosed.assoc_dual alpha (by rw [<- ha0]; exact hr))
          have hQ12 : Ps.isInterp (.bin (S.pol.negR alpha) res2.Q1 res2.Q2) = true :=
            seqTame_start_interp res2.tame_psi
          have hQ12E := Ps.bin_interp_elim (S.pol.negR alpha) res2.Q1 res2.Q2 hQ12
          have hR1E := Ps.bin_interp_elim (S.pol.negR alpha) res1.Q1 res1.Q2
            (seqTame_start_interp res1.tame_psi)
          have hsAssocT := seqTame_allowsEqStepT Ps
            (.assocL (S.pol.negR alpha) res1.Q1 res2.Q1 res2.Q2)
            (S.dualClosed.assoc_dual alpha (by rw [<- ha0]; exact hr))
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna
              (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hR1E.1 hQ12E.1) hQ12E.2)
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hR1E.1 hQ12)
          have hsCtxPsi2 := seqTame_inCtx_nonAtom Ps
            (.binR (S.pol.negR alpha) res1.Q1 .hole)
            (by simp [SACtx.hasScopePred, hna]) res2.tame_psi
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hR1E.1 hQ12)
          let psi' := (sAssoc.append (res2.psi.inCtx (.binR (S.pol.negR alpha) res1.Q1 .hole))).append
            res1.psi
          let htPsi' := seqTame_append Ps (seqTame_append Ps hsAssocT hsCtxPsi2) res1.tame_psi
          let dX : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus (.bin alpha X Y) Q1) (.bin S.plus A Q1) :=
            .binCong S.plus (by rw [<- ha0]; exact dXY) (.refl Q1)
          let dZ' := SAPlusDeriv.binCong S.plus dZ (SAPlusDeriv.refl Q2)
          let sJoin := unit1StrongDownJoinT S X res1.Q1 Y res2.Q1 res1.phi1 res2.phi1
            (S.pol.isStrong alpha) rfl
          let htJoin := seqTame_unit1StrongDownJoinT Ps hra X res1.Q1 Y res2.Q1
            res1.tame_phi1 res2.tame_phi1 (S.pol.isStrong alpha) rfl
          let phi1' := appendPlusT sJoin dX
          let phi2' := appendPlusT res2.phi2 dZ'
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_appendPlusT sJoin dX, plusLen_appendPlusT res2.phi2 dZ',
              plusLen_unit1StrongDownJoinT S hne]
            exact tame_nat_assocR_len res2.hlen hres1
          TameShallowSplitResult.mk Q1 Q2 psi' phi1' phi2' hbound
            htPsi' (seqTame_appendPlus Ps htJoin dX)
            (seqTame_appendPlus Ps res2.tame_phi2 dZ') (fun ha => by rw [hra] at ha; cases ha)
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen (.eq (.assocR r0 X Y Z))
            hr hn .hole (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout dC.symm
  | .comm r0 X Y => fun hr hn hStep hC dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne Y X Cout A B C dConcl with
      | .matched ha0 dY dX dRest =>
          have hra : Ps.isAtom alpha = false := by
            cases ha : Ps.isAtom alpha
            . rfl
            . have hr0a : Ps.isAtom r0 = true := by rw [ha0]; exact ha
              have hbad := Ps.atom_nonComm r0 hr0a
              dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
              rw [hr] at hbad; cases hbad
          have hna : Ps.isAtom (S.pol.negR alpha) = false := by
            rw [Ps.nonAtom_negR]; exact hra
          let dStep := SAPlusDeriv.trans dPrem
            (.binCong S.plus (by rw [ha0]; exact .refl _) dRest)
          let init1 := appendPlusT init dStep
          let htInit1 := seqTame_appendPlus Ps htInit dStep
          let res := recSplit hne init1 htInit1 (by rw [plusLen_appendPlusT]; exact hlen)
          have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT init dStep))
          let sComm := allowsEqStepT S (.comm (S.pol.negR alpha) res.Q2 res.Q1)
            (S.dualClosed.comm_dual alpha (by rw [<- ha0]; exact hr))
          have hQ12E := Ps.bin_interp_elim (S.pol.negR alpha) res.Q1 res.Q2
            (seqTame_start_interp res.tame_psi)
          have hsCommT := seqTame_allowsEqStepT Ps
            (.comm (S.pol.negR alpha) res.Q2 res.Q1)
            (S.dualClosed.comm_dual alpha (by rw [<- ha0]; exact hr))
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hQ12E.2 hQ12E.1)
            (seqTame_start_interp res.tame_psi)
          let psi' := sComm.append res.psi
          let dY' := SAPlusDeriv.binCong S.plus dY (SAPlusDeriv.refl res.Q2)
          let dX' := SAPlusDeriv.binCong S.plus dX (SAPlusDeriv.refl res.Q1)
          let phi1' := appendPlusT res.phi2 dY'
          let phi2' := appendPlusT res.phi1 dX'
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2']
            rw [plusLen_appendPlusT res.phi2 dY', plusLen_appendPlusT res.phi1 dX',
              Nat.add_comm res.phi2.plusLen res.phi1.plusLen]
            exact tame_nat_le_succ hres
          TameShallowSplitResult.mk res.Q2 res.Q1 psi' phi1' phi2' hbound
            (seqTame_append Ps hsCommT res.tame_psi)
            (seqTame_appendPlus Ps res.tame_phi2 dY')
            (seqTame_appendPlus Ps res.tame_phi1 dX') (fun ha => by rw [hra] at ha; cases ha)
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen (.eq (.comm r0 X Y))
            hr hn .hole (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout dC.symm
  | .unitIntroR r0 u X => fun hr hn hStep hC dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_ne_plus_tame S hv hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne X (.const u) Cout A B C dConcl with
      | .matched ha0 dX dU dRest =>
          have hra : Ps.isAtom alpha = false := by
            cases ha : Ps.isAtom alpha
            . rfl
            . have hr0a : Ps.isAtom r0 = true := by rw [ha0]; exact ha
              have hbad := Ps.atom_noUnit r0 hr0a
              rw [hv] at hbad; cases hbad
          have hna : Ps.isAtom (S.pol.negR alpha) = false := by
            rw [Ps.nonAtom_negR]; exact hra
          let Q1 := Cout
          let Q2 := SAForm.const (S.negU u)
          let sElim := allowsEqStepT S (.unitElimR (S.pol.negR alpha) (S.negU u) Cout)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual alpha u (by rw [<- ha0]; exact hv)))
          have hStepE := Ps.bin_interp_elim r0 X (.const u) hStep
          have hnu : Ps.isInterp (.const (S.negU u)) = true :=
            Ps.dual_preserves_interp (.const u) hStepE.2
          have hPremSub := Ps.bin_interp_elim S.plus _ Cout
            (Ps.plus_preserves_interp _ _ dPrem (seqTame_end_interp htInit))
          have hCout : Ps.isInterp Cout = true := hPremSub.2
          have hsElimT := seqTame_allowsEqStepT Ps
            (.unitElimR (S.pol.negR alpha) (S.negU u) Cout)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual alpha u (by rw [<- ha0]; exact hv)))
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hCout hnu) hCout
          let d1 := SAPlusDeriv.trans dPrem (.binCong S.plus dX (.refl Cout))
          let phi1' := appendPlusT init d1
          let dComp : SAPlusDeriv S.eqSpec S.plus S.unit0 (.const S.unit1) (.bin S.plus B Q2) :=
            .trans (.symm (.constAssign u (S.negU u) S.unit1 (S.const_comp u)))
              (.binCong S.plus dU (.refl Q2))
          let phi2' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B Q2) :=
            .base dComp
          have hB' : Ps.isInterp B = true :=
            Ps.plus_preserves_interp _ _ dU hStepE.2
          have htPhi2' : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi2' :=
            SeqTame.base (sys := S.toSASystem) (zero := S.unit0) dComp Ps.interp_unit1
              (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hB' hnu)
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2', SeqDeriv.plusLen]
            rw [plusLen_appendPlusT init d1, Nat.add_zero]
            exact Nat.le_refl _
          TameShallowSplitResult.mk Q1 Q2 (appendPlusT sElim dRest) phi1' phi2' hbound
            (seqTame_appendPlus Ps hsElimT dRest)
            (seqTame_appendPlus Ps htInit d1) htPhi2' (fun ha => by rw [hra] at ha; cases ha)
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen (.eq (.unitIntroR r0 u X))
            hr hn .hole (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout dC.symm
  | .unitIntroL r0 u X => fun hr hn hStep hC dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_ne_plus_tame S hv hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne (.const u) X Cout A B C dConcl with
      | .matched ha0 dU dX dRest =>
          have hra : Ps.isAtom alpha = false := by
            cases ha : Ps.isAtom alpha
            . rfl
            . have hr0a : Ps.isAtom r0 = true := by rw [ha0]; exact ha
              have hbad := Ps.atom_noUnit r0 hr0a
              rw [hv] at hbad; cases hbad
          have hna : Ps.isAtom (S.pol.negR alpha) = false := by
            rw [Ps.nonAtom_negR]; exact hra
          let Q1 := SAForm.const (S.negU u)
          let Q2 := Cout
          let sElim := allowsEqStepT S (.unitElimL (S.pol.negR alpha) (S.negU u) Cout)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual alpha u (by rw [<- ha0]; exact hv)))
          have hStepE := Ps.bin_interp_elim r0 (.const u) X hStep
          have hnu : Ps.isInterp (.const (S.negU u)) = true :=
            Ps.dual_preserves_interp (.const u) hStepE.1
          have hPremSub := Ps.bin_interp_elim S.plus _ Cout
            (Ps.plus_preserves_interp _ _ dPrem (seqTame_end_interp htInit))
          have hCout : Ps.isInterp Cout = true := hPremSub.2
          have hsElimT := seqTame_allowsEqStepT Ps
            (.unitElimL (S.pol.negR alpha) (S.negU u) Cout)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual alpha u (by rw [<- ha0]; exact hv)))
            (Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hnu hCout) hCout
          let dComp : SAPlusDeriv S.eqSpec S.plus S.unit0 (.const S.unit1) (.bin S.plus A Q1) :=
            .trans (.symm (.constAssign u (S.negU u) S.unit1 (S.const_comp u)))
              (.binCong S.plus dU (.refl Q1))
          let phi1' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A Q1) :=
            .base dComp
          let d2 := SAPlusDeriv.trans dPrem (.binCong S.plus dX (.refl Cout))
          let phi2' := appendPlusT init d2
          have hA' : Ps.isInterp A = true :=
            Ps.plus_preserves_interp _ _ dU hStepE.1
          have htPhi1' : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi1' :=
            SeqTame.base (sys := S.toSASystem) (zero := S.unit0) dComp Ps.interp_unit1
              (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hA' hnu)
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 := by
            dsimp only [phi1', phi2', SeqDeriv.plusLen]
            rw [plusLen_appendPlusT init d2, Nat.zero_add]
            exact Nat.le_refl _
          TameShallowSplitResult.mk Q1 Q2 (appendPlusT sElim dRest) phi1' phi2' hbound
            (seqTame_appendPlus Ps hsElimT dRest) htPhi1'
            (seqTame_appendPlus Ps htInit d2) (fun ha => by rw [hra] at ha; cases ha)
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen (.eq (.unitIntroL r0 u X))
            hr hn .hole (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout dC.symm
  | .unitElimR r0 u X => fun hr hn hStep hC dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_ne_plus_tame S hv hn
      have hrr0 : Ps.isAtom r0 = false := by
        cases hq : Ps.isAtom r0
        . rfl
        . have hbad := Ps.atom_noUnit r0 hq; rw [hv] at hbad; cases hbad
      have hnr0 : Ps.isAtom (S.pol.negR r0) = false := by rw [Ps.nonAtom_negR]; exact hrr0
      match saPlusDerivSplitPlusTwo S.plus_assoc S.plus_comm S.unit0_of_plus hne dConcl with
      | .inRight Cout' dCout' dC =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen (.eq (.unitElimR r0 u X))
            hr hn .hole (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout' dC
      | .inLeft X' dX dC =>
          let initR := appendPlusT init dPrem
          let htInitR := seqTame_appendPlus Ps htInit dPrem
          let resR := recSplit hr0 initR htInitR (by rw [plusLen_appendPlusT]; exact hlen)
          have hresR : resR.phi1.plusLen + resR.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans resR.hlen (Nat.le_of_eq (plusLen_appendPlusT init dPrem))
          let dPhi1R : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus X resR.Q1) (.bin S.plus (.bin alpha A B) (.bin S.plus X' resR.Q1)) :=
            .trans (.binCong S.plus dX (.refl resR.Q1))
              (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) X' resR.Q1)
          let phi1A := appendPlusT resR.phi1 dPhi1R
          let htPhi1A := seqTame_appendPlus Ps resR.tame_phi1 dPhi1R
          let resA := recSplit hne phi1A htPhi1A
            (by rw [plusLen_appendPlusT]; exact Nat.le_trans (tame_nat_fst_le hresR) hlen)
          have hresA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resR.phi1.plusLen :=
            Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusT resR.phi1 dPhi1R))
          have hX' : Ps.isInterp X' = true :=
            (Ps.bin_interp_elim S.plus _ X' (Ps.plus_preserves_interp _ _ dX hStep)).2
          have hR1E := Ps.bin_interp_elim (S.pol.negR r0) resR.Q1 resR.Q2
            (seqTame_start_interp resR.tame_psi)
          have hR2E := Ps.bin_interp_elim S.plus (.const u) resR.Q2
            (seqTame_end_interp resR.tame_phi2)
          have hnu : Ps.isInterp (.const (S.negU u)) = true :=
            Ps.dual_preserves_interp (.const u) hR2E.1
          let sIntro := (allowsEqStepT S (.unitIntroR (S.pol.negR r0) (S.negU u) resR.Q1)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual r0 u hv))).inCtx (.binR S.plus X' .hole)
          have hsIntroT := seqTame_inCtx_nonAtom Ps (.binR S.plus X' .hole)
            (by simp [SACtx.hasScopePred, Ps.plus_not_atom])
            (seqTame_allowsEqStepT Ps
              (.unitIntroR (S.pol.negR r0) (S.negU u) resR.Q1)
              (beq_iff_eq.mpr (S.dualClosed.unit_dual r0 u hv)) hR1E.1
              (Ps.interp_nonAtom_bin (S.pol.negR r0) resR.Q1 (.const (S.negU u))
                hnr0 hR1E.1 hnu))
            (Ps.interp_nonAtom_bin S.plus X' resR.Q1 Ps.plus_not_atom hX' hR1E.1)
          let sDual := (dualUnitTameSeq S u resR.Q2 resR.phi2).inCtx
            (.binR S.plus X' (.binR (S.pol.negR r0) resR.Q1 .hole))
          have hsDualT := seqTame_inCtx_nonAtom Ps
            (.binR S.plus X' (.binR (S.pol.negR r0) resR.Q1 .hole))
            (by simp [SACtx.hasScopePred, Ps.plus_not_atom, hnr0])
            (seqTame_dualUnitTameSeq Ps u resR.Q2 resR.tame_phi2)
            (Ps.interp_nonAtom_bin S.plus X' _ Ps.plus_not_atom hX'
              (Ps.interp_nonAtom_bin (S.pol.negR r0) resR.Q1 (.const (S.negU u))
                hnr0 hR1E.1 hnu))
          let sPsiR := resR.psi.inCtx (.binR S.plus X' .hole)
          have hsPsiRT := seqTame_inCtx_nonAtom Ps (.binR S.plus X' .hole)
            (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) resR.tame_psi
            (Ps.interp_nonAtom_bin S.plus X' _ Ps.plus_not_atom hX'
              (seqTame_start_interp resR.tame_psi))
          let psi' := appendPlusT (((resA.psi.append sIntro).append sDual).append sPsiR) dC
          let htPsi' := seqTame_appendPlus Ps
            (seqTame_append Ps (seqTame_append Ps (seqTame_append Ps resA.tame_psi hsIntroT)
              hsDualT) hsPsiRT) dC
          TameShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
            (tame_nat_le_succ (Nat.le_trans hresA (tame_nat_fst_le hresR)))
            htPsi' resA.tame_phi1 resA.tame_phi2 resA.atom_eq
  | .unitElimL r0 u X => fun hr hn hStep hC dPrem dConcl =>
      have hv : S.eqSpec.unitOf r0 = some u := by
        dsimp only [SplittableSystem.toSASystem, SASystem.allows, SAEqStep.isValid] at hr
        exact beq_iff_eq.mp hr
      have hr0 : Ne r0 S.plus := unit_ne_plus_tame S hv hn
      have hrr0 : Ps.isAtom r0 = false := by
        cases hq : Ps.isAtom r0
        . rfl
        . have hbad := Ps.atom_noUnit r0 hq; rw [hv] at hbad; cases hbad
      have hnr0 : Ps.isAtom (S.pol.negR r0) = false := by rw [Ps.nonAtom_negR]; exact hrr0
      match saPlusDerivSplitPlusTwo S.plus_assoc S.plus_comm S.unit0_of_plus hne dConcl with
      | .inRight Cout' dCout' dC =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen (.eq (.unitElimL r0 u X))
            hr hn .hole (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout' dC
      | .inLeft X' dX dC =>
          let initR := appendPlusT init dPrem
          let htInitR := seqTame_appendPlus Ps htInit dPrem
          let resR := recSplit hr0 initR htInitR (by rw [plusLen_appendPlusT]; exact hlen)
          have hresR : resR.phi1.plusLen + resR.phi2.plusLen + 1 <= init.plusLen :=
            Nat.le_trans resR.hlen (Nat.le_of_eq (plusLen_appendPlusT init dPrem))
          let dPhi2R : SAPlusDeriv S.eqSpec S.plus S.unit0
              (.bin S.plus X resR.Q2) (.bin S.plus (.bin alpha A B) (.bin S.plus X' resR.Q2)) :=
            .trans (.binCong S.plus dX (.refl resR.Q2))
              (SAPlusDeriv.assoc S.plus_assoc (.bin alpha A B) X' resR.Q2)
          let phi2A := appendPlusT resR.phi2 dPhi2R
          let htPhi2A := seqTame_appendPlus Ps resR.tame_phi2 dPhi2R
          let resA := recSplit hne phi2A htPhi2A
            (by rw [plusLen_appendPlusT]; exact Nat.le_trans (tame_nat_snd_le hresR) hlen)
          have hresA : resA.phi1.plusLen + resA.phi2.plusLen + 1 <= resR.phi2.plusLen :=
            Nat.le_trans resA.hlen (Nat.le_of_eq (plusLen_appendPlusT resR.phi2 dPhi2R))
          have hX' : Ps.isInterp X' = true :=
            (Ps.bin_interp_elim S.plus _ X' (Ps.plus_preserves_interp _ _ dX hStep)).2
          have hR1E := Ps.bin_interp_elim (S.pol.negR r0) resR.Q1 resR.Q2
            (seqTame_start_interp resR.tame_psi)
          have hR1U := Ps.bin_interp_elim S.plus (.const u) resR.Q1
            (seqTame_end_interp resR.tame_phi1)
          have hnu : Ps.isInterp (.const (S.negU u)) = true :=
            Ps.dual_preserves_interp (.const u) hR1U.1
          let sIntro := (allowsEqStepT S (.unitIntroL (S.pol.negR r0) (S.negU u) resR.Q2)
            (beq_iff_eq.mpr (S.dualClosed.unit_dual r0 u hv))).inCtx (.binR S.plus X' .hole)
          have hsIntroT := seqTame_inCtx_nonAtom Ps (.binR S.plus X' .hole)
            (by simp [SACtx.hasScopePred, Ps.plus_not_atom])
            (seqTame_allowsEqStepT Ps
              (.unitIntroL (S.pol.negR r0) (S.negU u) resR.Q2)
              (beq_iff_eq.mpr (S.dualClosed.unit_dual r0 u hv)) hR1E.2
              (Ps.interp_nonAtom_bin (S.pol.negR r0) (.const (S.negU u)) resR.Q2
                hnr0 hnu hR1E.2))
            (Ps.interp_nonAtom_bin S.plus X' resR.Q2 Ps.plus_not_atom hX' hR1E.2)
          let sDual := (dualUnitTameSeq S u resR.Q1 resR.phi1).inCtx
            (.binR S.plus X' (.binL (S.pol.negR r0) .hole resR.Q2))
          have hsDualT := seqTame_inCtx_nonAtom Ps
            (.binR S.plus X' (.binL (S.pol.negR r0) .hole resR.Q2))
            (by simp [SACtx.hasScopePred, Ps.plus_not_atom, hnr0])
            (seqTame_dualUnitTameSeq Ps u resR.Q1 resR.tame_phi1)
            (Ps.interp_nonAtom_bin S.plus X' _ Ps.plus_not_atom hX'
              (Ps.interp_nonAtom_bin (S.pol.negR r0) (.const (S.negU u)) resR.Q2
                hnr0 hnu hR1E.2))
          let sPsiR := resR.psi.inCtx (.binR S.plus X' .hole)
          have hsPsiRT := seqTame_inCtx_nonAtom Ps (.binR S.plus X' .hole)
            (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) resR.tame_psi
            (Ps.interp_nonAtom_bin S.plus X' _ Ps.plus_not_atom hX'
              (seqTame_start_interp resR.tame_psi))
          let psi' := appendPlusT (((resA.psi.append sIntro).append sDual).append sPsiR) dC
          let htPsi' := seqTame_appendPlus Ps
            (seqTame_append Ps (seqTame_append Ps (seqTame_append Ps resA.tame_psi hsIntroT)
              hsDualT) hsPsiRT) dC
          TameShallowSplitResult.mk resA.Q1 resA.Q2 psi' resA.phi1 resA.phi2
            (tame_nat_le_succ (Nat.le_trans hresA (tame_nat_snd_le hresR)))
            htPsi' resA.tame_phi1 resA.tame_phi2 resA.atom_eq
  | .constAssignBwd v r0 w u => fun hr hn hStep hC dPrem dConcl =>
      have hr0 : Ne r0 S.plus := by
        intro eq0; subst eq0
        simp [SARule.isPlusRule, SAEqStep.isPlusStep] at hn
      match saPlusDeriv_summand_cancel S.plus_assoc S.plus_comm S.unit0_of_plus
          hr0 hne (.const v) (.const w) Cout A B C dConcl with
      | .matched ha0 dV dW dRest =>
          let Q1 := SAForm.const (S.negU v)
          let Q2 := SAForm.const (S.negU w)
          let d1 := SAPlusDeriv.trans (.symm (.constAssign v (S.negU v) S.unit1 (S.const_comp v)))
            (.binCong S.plus dV (.refl Q1))
          let d2 := SAPlusDeriv.trans (.symm (.constAssign w (S.negU w) S.unit1 (S.const_comp w)))
            (.binCong S.plus dW (.refl Q2))
          let phi1' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A Q1) :=
            .base d1
          let phi2' : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus B Q2) :=
            .base d2
          have hvwE := Ps.bin_interp_elim r0 (.const v) (.const w) hStep
          have hnv : Ps.isInterp (.const (S.negU v)) = true :=
            Ps.dual_preserves_interp (.const v) hvwE.1
          have hnw : Ps.isInterp (.const (S.negU w)) = true :=
            Ps.dual_preserves_interp (.const w) hvwE.2
          have hDualStep : Ps.isInterp
              (.bin (S.pol.negR alpha) (.const (S.negU v)) (.const (S.negU w))) = true := by
            have hd := Ps.dual_preserves_interp (.bin alpha (.const v) (.const w))
              (by rw [<- ha0]; exact hStep)
            exact hd
          let init' := appendPlusT init dPrem
          let htInit' := seqTame_appendPlus Ps htInit dPrem
          have hInitSub := Ps.bin_interp_elim S.plus (.const u) Cout (seqTame_end_interp htInit')
          have hnu : Ps.isInterp (.const (S.negU u)) = true :=
            Ps.dual_preserves_interp (.const u) hInitSub.1
          let sFwd := allowsEqStepT S
            (.constAssignFwd (S.negU v) (S.pol.negR alpha) (S.negU w) (S.negU u))
            (S.dualClosed.constAssign_dual v alpha w u (by rw [<- ha0]; exact hr))
          have hsFwdT := seqTame_allowsEqStepT Ps
            (.constAssignFwd (S.negU v) (S.pol.negR alpha) (S.negU w) (S.negU u))
            (S.dualClosed.constAssign_dual v alpha w u (by rw [<- ha0]; exact hr)) hDualStep hnu
          let sDual := dualUnitTameSeq S u Cout init'
          have hsDualT := seqTame_dualUnitTameSeq Ps u Cout htInit'
          have htPhi1' : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi1' :=
            SeqTame.base (sys := S.toSASystem) (zero := S.unit0) d1 Ps.interp_unit1
              (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom
                (Ps.plus_preserves_interp _ _ dV hvwE.1) hnv)
          have htPhi2' : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi2' :=
            SeqTame.base (sys := S.toSASystem) (zero := S.unit0) d2 Ps.interp_unit1
              (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom
                (Ps.plus_preserves_interp _ _ dW hvwE.2) hnw)
          have hbound : phi1'.plusLen + phi2'.plusLen + 1 <= init.plusLen + 1 :=
            Nat.succ_le_succ (Nat.zero_le init.plusLen)
          TameShallowSplitResult.mk Q1 Q2 (appendPlusT (sFwd.append sDual) dRest) phi1' phi2'
            hbound (seqTame_appendPlus Ps (seqTame_append Ps hsFwdT hsDualT) dRest)
            htPhi1' htPhi2' (fun _ => And.intro rfl rfl)
      | .inResidual Crem dC dCout =>
          tameSplitResidualStep S Ps recSplit hne init htInit hlen
            (.eq (.constAssignBwd v r0 w u)) hr hn .hole
            (fun _ h => by simp [SACtx.hasScopePred, Ps.plus_not_atom] at h) hC
            dPrem dCout dC.symm
  | .constAssignFwd v r0 w u => fun hr hn _ hC dPrem dConcl =>
      tameShallowSplitConstConcl S Ps recSplit hne init htInit hlen (.eq (.constAssignFwd v r0 w u))
        hr hn u rfl hC dPrem dConcl
  | .constIdFwd u v => fun hr hn _ hC dPrem dConcl =>
      tameShallowSplitConstConcl S Ps recSplit hne init htInit hlen (.eq (.constIdFwd u v))
        hr hn v rfl hC dPrem dConcl
  | .constIdBwd u v => fun hr hn _ hC dPrem dConcl =>
      tameShallowSplitConstConcl S Ps recSplit hne init htInit hlen (.eq (.constIdBwd u v))
        hr hn u rfl hC dPrem dConcl

private theorem seqTame_snoc_inv {U R : Type} [DecidableEq U] [DecidableEq R]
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

/-- Inductive auxiliary driver for `[ATG17-E4]` `Proposition 4.14` (`thm3_7_tameShallowSplittingSeq`).
-/
def tameShallowSplitSeqAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) :
    (n : Nat) -> {A B C : SAForm U R} -> {alpha : R} ->
    Ne alpha S.plus ->
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C)) ->
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi ->
    phi.plusLen <= n ->
    TameShallowSplitResult S Ps A B alpha C phi.plusLen
  | 0, A, B, C, alpha, hne, phi => fun _ hle =>
      False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (proofNonPlusPlusLenPos S hne A B C phi) hle))
  | n' + 1, A, B, C, alpha, hne, phi =>
      match phi with
      | .base heq => fun _ _ => False.elim (saPlusDeriv_const_ne_bin_sum S.unit1 hne A B C heq)
      | .snoc init ctx r hr hn hp hc heq => fun ht hle =>
          have hinv := seqTame_snoc_inv ht
          have hinit := hinv.1
          have hC0 := hinv.2.1
          have hABC := hinv.2.2.1
          have hscope := hinv.2.2.2
          have hinitLen : init.plusLen <= n' :=
            Nat.le_of_succ_le_succ hle
          let recFn : TameSplitRec S Ps n' :=
            fun hne' phi' ht' hle' => tameShallowSplitSeqAux S Ps n' hne' phi' ht' hle'
          have hp0 : _ = ctx.fill (r.prem S.pol) := hp
          have hc0 : _ = ctx.fill (r.concl S.pol) := hc
          have heq0 : SAPlusDeriv S.eqSpec S.plus S.unit0 _ (.bin S.plus (.bin alpha A B) C) := heq
          have hn0 : r.isPlusRule S.plus S.unit0 = false := hn
          match splitCtxNonPlus S.plus ctx with
          | .inr decomp =>
              tameShallowSplitOuterNonPlus S Ps recFn hne init hinit hinitLen
                ctx r hr hn0 hp0 hc0 heq0 hscope hABC decomp
          | .inl hpure =>
              let Cout := ctx.fill (.const S.unit0)
              have hConcl0 : Ps.isInterp (r.concl S.pol) = true :=
                ctx_fill_isInterp_of_nonAtom Ps ctx (ctx_hasScopePred_purePlus Ps ctx hpure)
                  (by rw [<- hc0]; exact hC0)
              have hC : Ps.isInterp C = true := (Ps.bin_interp_elim S.plus _ C hABC).2
              match r, hr, hn0, hp0, hc0, hConcl0 with
              | .up _ _ _ _ _ _, hr, _, _, _, _ =>
                  False.elim (by rw [S.allows_up_false] at hr; cases hr)
              | .down gamma beta P Q R0 T, hr, _, hp0, hc0, hConcl0 =>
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
                  tameShallowSplitDown S Ps recFn hne init hinit hinitLen
                    gamma beta P Q R0 T hr
                    (by
                      have hb : beta = S.plus := by
                        dsimp only [SplittableSystem.toSASystem, SASystem.allows] at hr
                        exact decide_eq_true_iff.mp hr
                      dsimp only [SARule.concl] at hConcl0
                      rw [hb] at hConcl0
                      exact hConcl0)
                    hC dPrem dConcl
              | .eq step, hr, hn0, hp0, hc0, hConcl0 =>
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
                  tameShallowSplitEq S Ps recFn hne init hinit hinitLen
                    step hr hn0 hConcl0 hC dPrem dConcl

/-- **Proposition 4.14 (Tame Shallow Splitting, Sequential Form):**
For any `PreservableSystem S` and any tame sequential proof `phi : |- (A alpha B) + C` with
`alpha != plus`, constructs tame `psi : Q1 alpha^- Q2 -> C`, tame `phi1 : |- A + Q1`, and tame
`phi2 : |- B + Q2` with `|phi1|_+ + |phi2|_+ + 1 <= |phi|_+`, and guarantees `phi1`, `phi2` are
equality-only when `alpha` is an atom. -/
def thm3_7_tameShallowSplittingSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S)
    {A B C : SAForm U R} {alpha : R} (hne : Ne alpha S.plus)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.bin alpha A B) C))
    (ht : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi) :
    TameShallowSplitResult S Ps A B alpha C phi.plusLen :=
  tameShallowSplitSeqAux S Ps phi.plusLen hne phi ht (Nat.le_refl _)

/-- **Proposition 4.14 (Alias over `thm3_7_tameShallowSplittingSeq`).** -/
abbrev prop4_14_tameShallowSplitting := @thm3_7_tameShallowSplittingSeq

/-! ## Section 2: Tame Context Reduction (`Proposition 4.15` / `Theorem 3.10`) -/

private def unit1StrongIntroStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (b : Bool) -> S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b ->
    SeqDeriv S.toSASystem S.unit0
      (.const S.unit1) (.bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1))
  | true, hca => allowsEqStepT S (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca
  | false, hca =>
      let hu : S.eqSpec.unitOf (S.pol.strongOf r) = some S.unit1 := by
        rcases S.unit1_strong_self r with h1 | h2
        . rw [h1] at hca; cases hca
        . exact h2
      allowsEqStepT S (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1))
        (beq_iff_eq.mpr hu)

/-- Constructive equality-only derivation `1 -> 1 (strongOf r) 1` in `S.toSASystem`. -/
def unit1StrongIntroT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    SeqDeriv S.toSASystem S.unit0
      (.const S.unit1) (.bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1)) :=
  unit1StrongIntroStepT S r (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

private theorem isEqOnly_allowsEqStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    (allowsEqStepT S step h).isEqOnly = true := by
  dsimp only [allowsEqStepT]
  exact SeqDeriv.isEqOnly_ofEqStep step (allowsEqT S h) (step.isPlusStep S.toSASystem.plus S.unit0) rfl

private theorem isEqOnly_unit1StrongIntroStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (b : Bool) -> (hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b) ->
    (unit1StrongIntroStepT S r b hca).isEqOnly = true
  | true, hca =>
      isEqOnly_allowsEqStepT S (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca
  | false, hca =>
      isEqOnly_allowsEqStepT S (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1))
        (beq_iff_eq.mpr (by
          rcases S.unit1_strong_self r with h1 | h2
          . rw [h1] at hca; cases hca
          . exact h2))

/-- `unit1StrongIntroT` uses only equality rules (`isEqOnly = true`). -/
theorem isEqOnly_unit1StrongIntroT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (unit1StrongIntroT S r).isEqOnly = true :=
  isEqOnly_unit1StrongIntroStepT S r
    (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

private theorem seqTame_unit1StrongIntroStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) {r : R} (hra : Ps.isAtom r = false) :
    (b : Bool) -> (hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b) ->
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (unit1StrongIntroStepT S r b hca)
  | true, hca => by
      dsimp only [unit1StrongIntroStepT]
      exact seqTame_allowsEqStepT Ps (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1)
        hca Ps.interp_unit1
        (Ps.interp_nonAtom_bin (S.pol.strongOf r) _ _
          (by rw [Ps.isAtom_strongOf]; exact hra) Ps.interp_unit1 Ps.interp_unit1)
  | false, hca => by
      dsimp only [unit1StrongIntroStepT]
      exact seqTame_allowsEqStepT Ps (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1))
        (beq_iff_eq.mpr (by
          rcases S.unit1_strong_self r with h1 | h2
          . rw [h1] at hca; cases hca
          . exact h2))
        Ps.interp_unit1
        (Ps.interp_nonAtom_bin (S.pol.strongOf r) _ _
          (by rw [Ps.isAtom_strongOf]; exact hra) Ps.interp_unit1 Ps.interp_unit1)

/-- `unit1StrongIntroT` is `SeqTame` for every non-atomic connective `r`. -/
theorem seqTame_unit1StrongIntroT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) {r : R} (hra : Ps.isAtom r = false) :
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (unit1StrongIntroT S r) :=
  seqTame_unit1StrongIntroStepT Ps hra
    (S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) rfl

/-- `[ATG17-E1]` Tame-indexed weak-aware context-reduction join helper: builds
`(Q + Q1') (strongOf r) (T + Q2') -> (Q r T) + (Q1' (negR r) Q2')` of exact `+`-length `1`. -/
def downStrongCtxJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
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
      appendPlusT (prependPlusT sPre sStep) sPost

/-- `downStrongCtxJoinT` preserves `SeqTame` whenever `r` is non-atomic and endpoints are
interpretable. -/
theorem seqTame_downStrongCtxJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) {r : R} (hra : Ps.isAtom r = false)
    (Q Q1' T Q2' : SAForm U R)
    (hPrem : Ps.isInterp (.bin (S.pol.strongOf r) (.bin S.plus Q Q1') (.bin S.plus T Q2')) = true)
    (hQT : Ps.isInterp (.bin r Q T) = true)
    (hQ12 : Ps.isInterp (.bin (S.pol.negR r) Q1' Q2') = true) :
    (b : Bool) -> (hb : S.pol.isStrong r = b) ->
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom
      (downStrongCtxJoinT S r Q Q1' T Q2' b hb)
  | true, hrs => by
      dsimp only [downStrongCtxJoinT]
      have hsr : S.pol.strongOf r = r := (S.pol.strong_eval hrs).1
      have hwr : S.pol.weakOf r = S.pol.negR r := (S.pol.strong_eval hrs).2
      have hPrem' : Ps.isInterp (.bin r (.bin S.plus Q Q1') (.bin S.plus T Q2')) = true := by
        rw [<- hsr]; exact hPrem
      have hQ12' : Ps.isInterp (.bin (S.pol.weakOf r) Q1' Q2') = true := by
        rw [hwr]; exact hQ12
      exact seqTame_cast _ _ (seqTame_singleRule Ps (.down r S.plus Q Q1' T Q2')
        (S.allows_down _ _ _ _ _) rfl hPrem'
        (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hQT hQ12'))
  | false, hrs => by
      dsimp only [downStrongCtxJoinT]
      have hrw := S.pol.isWeak_of_not_isStrong hrs
      have hna : Ps.isAtom (S.pol.negR r) = false := by rw [Ps.nonAtom_negR]; exact hra
      have hPrem1 : Ps.isInterp (.bin (S.pol.negR r) (.bin S.plus Q Q1') (.bin S.plus T Q2')) =
          true := by
        rw [<- hrw.2.1]; exact hPrem
      have hSub := Ps.bin_interp_elim (S.pol.negR r) _ _ hPrem1
      have hPremSw := Ps.interp_nonAtom_bin (S.pol.negR r) _ _ hna
        (Ps.plus_preserves_interp _ _ (SAPlusDeriv.comm S.plus_comm Q Q1') hSub.1)
        (Ps.plus_preserves_interp _ _ (SAPlusDeriv.comm S.plus_comm T Q2') hSub.2)
      have hwnr : S.pol.weakOf (S.pol.negR r) = r := by
        have hsn : S.pol.isStrong (S.pol.negR r) = true := by
          rw [S.pol.isStrong_negR]; exact hrw.1
        rw [(S.pol.strong_eval hsn).2, S.pol.negR_invol]
      have hQTw : Ps.isInterp (.bin (S.pol.weakOf (S.pol.negR r)) Q T) = true := by
        rw [hwnr]; exact hQT
      have hConcl := Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hQ12 hQTw
      exact seqTame_appendPlus Ps (seqTame_prependPlus Ps _
        (seqTame_cast rfl _ (seqTame_singleRule Ps (.down (S.pol.negR r) S.plus Q1' Q Q2' T)
          (S.allows_down _ _ _ _ _) rfl hPremSw hConcl))) _

/-- Constructive witness produced by **Proposition 4.15 (Tame Context Reduction, Sequential Form)**:
`zeta` is unconditionally tame for every context `K`, and whenever `{}` is not in the scope of
an atom in `K` (`K.hasScopePred Ps.isAtom = false`), `H` is also atom-free above the hole, `proofH`
is tame, and `chi Z` is tame for every interpretable `Z`. -/
structure TameContextRedResult {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S)
    (K : SACtx U R) (A : SAForm U R) (n : Nat) : Type where
  -- Context-reduced dual residual formula `Q`.
  Q : SAForm U R
  -- Provable outer context `H` (`H{1} = 1`).
  H : SACtx U R
  -- Constructive equality-only proof `|- H{1}`.
  proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (H.fill (.const S.unit1))
  -- Witness that `proofH` uses only equality rules.
  heqH : proofH.isEqOnly = true
  -- Equational certification `H{1} = 1`.
  hprov : IsProvableCtx S H
  -- Tame sequential proof `|- A + Q`.
  zeta : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus A Q)
  -- Unconditional tameness of `zeta`.
  htameZeta : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom zeta
  -- Uniform context derivation `H{Z + Q} -> K{Z}`.
  chi : (Z : SAForm U R) -> SeqDeriv S.toSASystem S.unit0 (H.fill (.bin S.plus Z Q)) (K.fill Z)
  -- `+`-length bound `|zeta|_+ <= n`.
  hzetaLen : zeta.plusLen <= n
  -- Conditional non-atomicity of `H` when `K` has no atom above the hole.
  hNonAtomH : K.hasScopePred Ps.isAtom = false -> H.hasScopePred Ps.isAtom = false
  -- Conditional tameness of `proofH` when `K` has no atom above the hole.
  htameH : K.hasScopePred Ps.isAtom = false ->
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom proofH
  -- Conditional tameness of `chi Z` (`Prop. 4.15` part 2) for interpretable `Z`.
  htameChi : K.hasScopePred Ps.isAtom = false ->
    forall (Z : SAForm U R), Ps.isInterp Z = true ->
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (chi Z)

/-- Forget tameness fields of a `TameContextRedResult` to obtain a plain `ContextRedResult`. -/
def TameContextRedResult.toContextRedResult {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {Ps : PreservableSystem S}
    {K : SACtx U R} {A : SAForm U R} {n : Nat}
    (res : TameContextRedResult S Ps K A n) : ContextRedResult S K A n where
  Q := res.Q
  H := res.H
  proofH := res.proofH
  heqH := res.heqH
  hprov := res.hprov
  zeta := res.zeta
  chi := res.chi
  hzetaLen := res.hzetaLen

private theorem nonPlusScope_compT {U R : Type} [DecidableEq R] (plus : R) (K1 K2 : SACtx U R) :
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

private theorem nonPlusScope_lt_leftT {U R : Type} [DecidableEq R] (plus : R)
    {K outer inner : SACtx U R} {r : R} (hne : Ne r plus) {side : SAForm U R}
    (hc : K = outer.comp (.binL r inner side)) (hpure : outer.isPurePlus plus = true)
    (Q1 : SAForm U R) :
    (SACtx.binL plus inner Q1).nonPlusScope plus < K.nonPlusScope plus := by
  have ho : outer.nonPlusScope plus = 0 := (SACtx.nonPlusScope_eq_zero_iff plus outer).mpr hpure
  rw [hc, nonPlusScope_compT, ho, Nat.zero_add]
  dsimp only [SACtx.nonPlusScope]
  simp only [hne, ite_true, ite_false, Nat.add_zero]
  exact Nat.lt_succ_self _

private theorem nonPlusScope_lt_rightT {U R : Type} [DecidableEq R] (plus : R)
    {K outer inner : SACtx U R} {r : R} (hne : Ne r plus) {side : SAForm U R}
    (hc : K = outer.comp (.binR r side inner)) (hpure : outer.isPurePlus plus = true)
    (Q2 : SAForm U R) :
    (SACtx.binL plus inner Q2).nonPlusScope plus < K.nonPlusScope plus := by
  have ho : outer.nonPlusScope plus = 0 := (SACtx.nonPlusScope_eq_zero_iff plus outer).mpr hpure
  rw [hc, nonPlusScope_compT, ho, Nat.zero_add]
  dsimp only [SACtx.nonPlusScope]
  simp only [hne, ite_true, ite_false, Nat.add_zero]
  exact Nat.lt_succ_self _

private def tameContextRedSeqAux {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) :
    (m : Nat) -> (K : SACtx U R) -> K.nonPlusScope S.plus <= m ->
    {A : SAForm U R} ->
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (K.fill A)) ->
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi ->
    TameContextRedResult S Ps K A phi.plusLen
  | m, K, hm, A, phi, ht =>
      match splitCtxNonPlus S.plus K with
      | .inl hpure =>
          let Q := K.fill (.const S.unit0)
          let dPureA := saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
            K hpure A
          let proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.const S.unit1) :=
            .base (.refl (.const S.unit1))
          let htProofH : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom proofH :=
            .base (.refl (.const S.unit1)) Ps.interp_unit1 Ps.interp_unit1
          let hQ : Ps.isInterp Q = true :=
            (Ps.bin_interp_elim S.plus A Q
              ((Ps.plus_interp_iff dPureA).mp (seqTame_end_interp ht))).2
          let zeta := appendPlusT phi dPureA
          let htZeta := seqTame_appendPlus Ps ht dPureA
          let chi : (Z : SAForm U R) ->
              SeqDeriv S.toSASystem S.unit0 (.bin S.plus Z Q) (K.fill Z) :=
            fun Z => .base (.symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm
              S.unit0_of_plus K hpure Z))
          let htChi : forall Z : SAForm U R, Ps.isInterp Z = true ->
              SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (chi Z) :=
            fun Z hZ =>
              let dZ := saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                K hpure Z
              let hZQ : Ps.isInterp (.bin S.plus Z Q) = true :=
                Ps.interp_nonAtom_bin S.plus Z Q Ps.plus_not_atom hZ hQ
              SeqTame.base (sys := S.toSASystem) (zero := S.unit0) (.symm dZ) hZQ
                ((Ps.plus_interp_iff dZ).mpr hZQ)
          TameContextRedResult.mk Q .hole proofH rfl (.refl (.const S.unit1)) zeta htZeta
            chi (Nat.le_of_eq (plusLen_appendPlusT phi dPureA))
            (fun _ => rfl) (fun _ => htProofH) (fun _ Z hZ => htChi Z hZ)
      | .inr (.left outer r hne side inner hc hpure) =>
          match m with
          | 0 =>
              False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le
                (nonPlusScope_lt_leftT S.plus hne hc hpure (.const S.unit0)) hm))
          | m' + 1 =>
              let Cout := outer.fill (.const S.unit0)
              let dOuterA : SAPlusDeriv S.eqSpec S.plus S.unit0
                  (K.fill A) (.bin S.plus (.bin r (inner.fill A) side) Cout) := by
                rw [hc, SACtx.fill_comp]
                exact saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                  outer hpure (.bin r (inner.fill A) side)
              let phiOuter := appendPlusT phi dOuterA
              let htOuter := seqTame_appendPlus Ps ht dOuterA
              let res := thm3_7_tameShallowSplittingSeq S Ps hne phiOuter htOuter
              have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= phi.plusLen :=
                Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT phi dOuterA))
              let K' := SACtx.binL S.plus inner res.Q1
              have hm' : K'.nonPlusScope S.plus <= m' :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                  (nonPlusScope_lt_leftT S.plus hne hc hpure res.Q1) hm)
              let ih := tameContextRedSeqAux S Ps m' K' hm' res.phi1 res.tame_phi1
              let H := SACtx.binL (S.pol.strongOf r) ih.H (.const S.unit1)
              let proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (H.fill (.const S.unit1)) :=
                (unit1StrongIntroT S r).append
                  (ih.proofH.inCtx (.binL (S.pol.strongOf r) .hole (.const S.unit1)))
              have heqH : proofH.isEqOnly = true := by
                dsimp only [proofH]
                rw [SeqDeriv.isEqOnly_append, isEqOnly_unit1StrongIntroT,
                  SeqDeriv.isEqOnly_inCtx, ih.heqH]
                rfl
              have hprov : IsProvableCtx S H := (seqDeriv_isEqOnly_toSAEq S proofH heqH).symm
              let chi : (Z : SAForm U R) ->
                  SeqDeriv S.toSASystem S.unit0 (H.fill (.bin S.plus Z ih.Q)) (K.fill Z) :=
                fun Z =>
                  let s1 := (ih.chi Z).inCtx (.binL (S.pol.strongOf r) .hole (.const S.unit1))
                  let s2 := res.phi2.inCtx
                    (.binR (S.pol.strongOf r) (.bin S.plus (inner.fill Z) res.Q1) .hole)
                  let s3 := downStrongCtxJoinT S r (inner.fill Z) res.Q1 side res.Q2
                    (S.pol.isStrong r) rfl
                  let s4 := res.psi.inCtx (.binR S.plus (.bin r (inner.fill Z) side) .hole)
                  let dOuterZ : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus (.bin r (inner.fill Z) side) Cout) (K.fill Z) := by
                    rw [hc, SACtx.fill_comp]
                    exact .symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm
                      S.unit0_of_plus outer hpure (.bin r (inner.fill Z) side))
                  appendPlusT (((s1.append s2).append s3).append s4) dOuterZ
              have hDecomp : K.hasScopePred Ps.isAtom = false ->
                  Ps.isAtom r = false /\ inner.hasScopePred Ps.isAtom = false := fun hK => by
                rw [hc, SACtx.hasScopePred_comp, ctx_hasScopePred_purePlus Ps outer hpure,
                  Bool.false_or] at hK
                dsimp only [SACtx.hasScopePred] at hK
                exact Bool.or_eq_false_iff.mp hK
              have hNonAtomH : K.hasScopePred Ps.isAtom = false ->
                  H.hasScopePred Ps.isAtom = false := fun hK => by
                have hd := hDecomp hK
                have hK' : K'.hasScopePred Ps.isAtom = false := by
                  simp [K', SACtx.hasScopePred, Ps.plus_not_atom, hd.2]
                dsimp only [H, SACtx.hasScopePred]
                rw [Ps.isAtom_strongOf, hd.1, ih.hNonAtomH hK']
                rfl
              have htameH : K.hasScopePred Ps.isAtom = false ->
                  SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom proofH := fun hK => by
                have hd := hDecomp hK
                have hK' : K'.hasScopePred Ps.isAtom = false := by
                  simp [K', SACtx.hasScopePred, Ps.plus_not_atom, hd.2]
                have hsra : Ps.isAtom (S.pol.strongOf r) = false := by
                  rw [Ps.isAtom_strongOf]; exact hd.1
                have hsIntro := seqTame_unit1StrongIntroT Ps hd.1
                have hsIh := seqTame_inCtx_nonAtom Ps
                  (.binL (S.pol.strongOf r) .hole (.const S.unit1))
                  (by simp [SACtx.hasScopePred, hsra]) (ih.htameH hK')
                  (seqTame_end_interp hsIntro)
                exact seqTame_append Ps hsIntro hsIh
              have htameChi : K.hasScopePred Ps.isAtom = false ->
                  forall (Z : SAForm U R), Ps.isInterp Z = true ->
                  SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (chi Z) := fun hK Z hZ => by
                have hd := hDecomp hK
                have hK' : K'.hasScopePred Ps.isAtom = false := by
                  simp [K', SACtx.hasScopePred, Ps.plus_not_atom, hd.2]
                have hsra : Ps.isAtom (S.pol.strongOf r) = false := by
                  rw [Ps.isAtom_strongOf]; exact hd.1
                have hSide : Ps.isInterp side = true := by
                  have hO := (Ps.bin_interp_elim S.plus (.bin r (inner.fill A) side) Cout
                    (seqTame_end_interp htOuter)).1
                  exact (Ps.bin_interp_elim r (inner.fill A) side hO).2
                have hIhChi := ih.htameChi hK' Z hZ
                have hs1 := seqTame_inCtx_nonAtom Ps
                  (.binL (S.pol.strongOf r) .hole (.const S.unit1))
                  (by simp [SACtx.hasScopePred, hsra]) hIhChi
                  (Ps.interp_nonAtom_bin (S.pol.strongOf r) _ _ hsra
                    (seqTame_start_interp hIhChi) Ps.interp_unit1)
                have hLeftZ := (Ps.bin_interp_elim (S.pol.strongOf r)
                  (.bin S.plus (inner.fill Z) res.Q1) (.const S.unit1) (seqTame_end_interp hs1)).1
                have hInnerZ := (Ps.bin_interp_elim S.plus (inner.fill Z) res.Q1 hLeftZ).1
                have hs2 := seqTame_inCtx_nonAtom Ps
                  (.binR (S.pol.strongOf r) (.bin S.plus (inner.fill Z) res.Q1) .hole)
                  (by simp [SACtx.hasScopePred, hsra]) res.tame_phi2
                  (Ps.interp_nonAtom_bin (S.pol.strongOf r) _ _ hsra hLeftZ Ps.interp_unit1)
                have hrZSide : Ps.isInterp (.bin r (inner.fill Z) side) = true :=
                  Ps.interp_nonAtom_bin r (inner.fill Z) side hd.1 hInnerZ hSide
                have hQ12 : Ps.isInterp (.bin (S.pol.negR r) res.Q1 res.Q2) = true :=
                  seqTame_start_interp res.tame_psi
                have hs3 := seqTame_downStrongCtxJoinT Ps hd.1 (inner.fill Z) res.Q1 side res.Q2
                  (seqTame_end_interp hs2) hrZSide hQ12 (S.pol.isStrong r) rfl
                have hs4 := seqTame_inCtx_nonAtom Ps
                  (.binR S.plus (.bin r (inner.fill Z) side) .hole)
                  (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) res.tame_psi
                  (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hrZSide hQ12)
                exact seqTame_appendPlus Ps (seqTame_append Ps
                  (seqTame_append Ps (seqTame_append Ps hs1 hs2) hs3) hs4) _
              TameContextRedResult.mk ih.Q H proofH heqH hprov ih.zeta ih.htameZeta chi
                (Nat.le_trans ih.hzetaLen (Nat.le_trans
                  (Nat.le_trans (Nat.le_add_right _ res.phi2.plusLen) (Nat.le_succ _)) hres))
                hNonAtomH htameH htameChi
      | .inr (.right outer r hne side inner hc hpure) =>
          match m with
          | 0 =>
              False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le
                (nonPlusScope_lt_rightT S.plus hne hc hpure (.const S.unit0)) hm))
          | m' + 1 =>
              let Cout := outer.fill (.const S.unit0)
              let dOuterA : SAPlusDeriv S.eqSpec S.plus S.unit0
                  (K.fill A) (.bin S.plus (.bin r side (inner.fill A)) Cout) := by
                rw [hc, SACtx.fill_comp]
                exact saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm S.unit0_of_plus
                  outer hpure (.bin r side (inner.fill A))
              let phiOuter := appendPlusT phi dOuterA
              let htOuter := seqTame_appendPlus Ps ht dOuterA
              let res := thm3_7_tameShallowSplittingSeq S Ps hne phiOuter htOuter
              have hres : res.phi1.plusLen + res.phi2.plusLen + 1 <= phi.plusLen :=
                Nat.le_trans res.hlen (Nat.le_of_eq (plusLen_appendPlusT phi dOuterA))
              let K' := SACtx.binL S.plus inner res.Q2
              have hm' : K'.nonPlusScope S.plus <= m' :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                  (nonPlusScope_lt_rightT S.plus hne hc hpure res.Q2) hm)
              let ih := tameContextRedSeqAux S Ps m' K' hm' res.phi2 res.tame_phi2
              let H := SACtx.binR (S.pol.strongOf r) (.const S.unit1) ih.H
              let proofH : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (H.fill (.const S.unit1)) :=
                (unit1StrongIntroT S r).append
                  (ih.proofH.inCtx (.binR (S.pol.strongOf r) (.const S.unit1) .hole))
              have heqH : proofH.isEqOnly = true := by
                dsimp only [proofH]
                rw [SeqDeriv.isEqOnly_append, isEqOnly_unit1StrongIntroT,
                  SeqDeriv.isEqOnly_inCtx, ih.heqH]
                rfl
              have hprov : IsProvableCtx S H := (seqDeriv_isEqOnly_toSAEq S proofH heqH).symm
              let chi : (Z : SAForm U R) ->
                  SeqDeriv S.toSASystem S.unit0 (H.fill (.bin S.plus Z ih.Q)) (K.fill Z) :=
                fun Z =>
                  let s1 := res.phi1.inCtx (.binL (S.pol.strongOf r) .hole (ih.H.fill (.bin S.plus Z ih.Q)))
                  let s2 := (ih.chi Z).inCtx (.binR (S.pol.strongOf r) (.bin S.plus side res.Q1) .hole)
                  let s3 := downStrongCtxJoinT S r side res.Q1 (inner.fill Z) res.Q2
                    (S.pol.isStrong r) rfl
                  let s4 := res.psi.inCtx (.binR S.plus (.bin r side (inner.fill Z)) .hole)
                  let dOuterZ : SAPlusDeriv S.eqSpec S.plus S.unit0
                      (.bin S.plus (.bin r side (inner.fill Z)) Cout) (K.fill Z) := by
                    rw [hc, SACtx.fill_comp]
                    exact .symm (saPlusDeriv_of_purePlusCtx S.plus_assoc S.plus_comm
                      S.unit0_of_plus outer hpure (.bin r side (inner.fill Z)))
                  appendPlusT (((s1.append s2).append s3).append s4) dOuterZ
              have hDecomp : K.hasScopePred Ps.isAtom = false ->
                  Ps.isAtom r = false /\ inner.hasScopePred Ps.isAtom = false := fun hK => by
                rw [hc, SACtx.hasScopePred_comp, ctx_hasScopePred_purePlus Ps outer hpure,
                  Bool.false_or] at hK
                dsimp only [SACtx.hasScopePred] at hK
                exact Bool.or_eq_false_iff.mp hK
              have hNonAtomH : K.hasScopePred Ps.isAtom = false ->
                  H.hasScopePred Ps.isAtom = false := fun hK => by
                have hd := hDecomp hK
                have hK' : K'.hasScopePred Ps.isAtom = false := by
                  simp [K', SACtx.hasScopePred, Ps.plus_not_atom, hd.2]
                dsimp only [H, SACtx.hasScopePred]
                rw [Ps.isAtom_strongOf, hd.1, ih.hNonAtomH hK']
                rfl
              have htameH : K.hasScopePred Ps.isAtom = false ->
                  SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom proofH := fun hK => by
                have hd := hDecomp hK
                have hK' : K'.hasScopePred Ps.isAtom = false := by
                  simp [K', SACtx.hasScopePred, Ps.plus_not_atom, hd.2]
                have hsra : Ps.isAtom (S.pol.strongOf r) = false := by
                  rw [Ps.isAtom_strongOf]; exact hd.1
                have hsIntro := seqTame_unit1StrongIntroT Ps hd.1
                have hsIh := seqTame_inCtx_nonAtom Ps
                  (.binR (S.pol.strongOf r) (.const S.unit1) .hole)
                  (by simp [SACtx.hasScopePred, hsra]) (ih.htameH hK')
                  (seqTame_end_interp hsIntro)
                exact seqTame_append Ps hsIntro hsIh
              have htameChi : K.hasScopePred Ps.isAtom = false ->
                  forall (Z : SAForm U R), Ps.isInterp Z = true ->
                  SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (chi Z) := fun hK Z hZ => by
                have hd := hDecomp hK
                have hK' : K'.hasScopePred Ps.isAtom = false := by
                  simp [K', SACtx.hasScopePred, Ps.plus_not_atom, hd.2]
                have hsra : Ps.isAtom (S.pol.strongOf r) = false := by
                  rw [Ps.isAtom_strongOf]; exact hd.1
                have hSide : Ps.isInterp side = true := by
                  have hO := (Ps.bin_interp_elim S.plus (.bin r side (inner.fill A)) Cout
                    (seqTame_end_interp htOuter)).1
                  exact (Ps.bin_interp_elim r side (inner.fill A) hO).1
                have hIhChi := ih.htameChi hK' Z hZ
                have hIhStart := seqTame_start_interp hIhChi
                have hs1 := seqTame_inCtx_nonAtom Ps
                  (.binL (S.pol.strongOf r) .hole (ih.H.fill (.bin S.plus Z ih.Q)))
                  (by simp [SACtx.hasScopePred, hsra]) res.tame_phi1
                  (Ps.interp_nonAtom_bin (S.pol.strongOf r) _ _ hsra Ps.interp_unit1 hIhStart)
                have hLeft1 := (Ps.bin_interp_elim (S.pol.strongOf r)
                  (.bin S.plus side res.Q1) (ih.H.fill (.bin S.plus Z ih.Q))
                  (seqTame_end_interp hs1)).1
                have hs2 := seqTame_inCtx_nonAtom Ps
                  (.binR (S.pol.strongOf r) (.bin S.plus side res.Q1) .hole)
                  (by simp [SACtx.hasScopePred, hsra]) hIhChi
                  (Ps.interp_nonAtom_bin (S.pol.strongOf r) _ _ hsra hLeft1 hIhStart)
                have hRightZ := (Ps.bin_interp_elim (S.pol.strongOf r)
                  (.bin S.plus side res.Q1) (.bin S.plus (inner.fill Z) res.Q2)
                  (seqTame_end_interp hs2)).2
                have hInnerZ := (Ps.bin_interp_elim S.plus (inner.fill Z) res.Q2 hRightZ).1
                have hrSideZ : Ps.isInterp (.bin r side (inner.fill Z)) = true :=
                  Ps.interp_nonAtom_bin r side (inner.fill Z) hd.1 hSide hInnerZ
                have hQ12 : Ps.isInterp (.bin (S.pol.negR r) res.Q1 res.Q2) = true :=
                  seqTame_start_interp res.tame_psi
                have hs3 := seqTame_downStrongCtxJoinT Ps hd.1 side res.Q1 (inner.fill Z) res.Q2
                  (seqTame_end_interp hs2) hrSideZ hQ12 (S.pol.isStrong r) rfl
                have hs4 := seqTame_inCtx_nonAtom Ps
                  (.binR S.plus (.bin r side (inner.fill Z)) .hole)
                  (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) res.tame_psi
                  (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hrSideZ hQ12)
                exact seqTame_appendPlus Ps (seqTame_append Ps
                  (seqTame_append Ps (seqTame_append Ps hs1 hs2) hs3) hs4) _
              TameContextRedResult.mk ih.Q H proofH heqH hprov ih.zeta ih.htameZeta chi
                (Nat.le_trans ih.hzetaLen (Nat.le_trans
                  (Nat.le_trans (Nat.le_add_left _ res.phi1.plusLen) (Nat.le_succ _)) hres))
                hNonAtomH htameH htameChi

/-- **Proposition 4.15 (Tame Context Reduction, Sequential Form):**
For any `PreservableSystem S`, context `K`, formula `A`, and tame proof `phi : |- K{A}`, builds
tame `zeta : |- A + Q` (`|zeta|_+ <= |phi|_+`), and when `K` puts `.hole` outside atomic scopes
(`K.hasScopePred Ps.isAtom = false`), certifies `H` atom-free, `proofH` tame, and `chi Z` tame for
all interpretable `Z`. -/
def thm3_10_tameContextReductionSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S)
    (K : SACtx U R) (A : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (K.fill A))
    (ht : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi) :
    TameContextRedResult S Ps K A phi.plusLen :=
  tameContextRedSeqAux S Ps (K.nonPlusScope S.plus) K (Nat.le_refl _) phi ht

/-- **Proposition 4.15 (Alias over `thm3_10_tameContextReductionSeq`).** -/
abbrev prop4_15_tameContextReduction := @thm3_10_tameContextReductionSeq

/-! ## Section 3: Tame Cut Elimination (`Proposition 4.16` & Non-Atomic Cut Elimination) -/

/-- Tame join combinator `(X1 * X2) + (Q1 + Q2)` from `|- X1 + Q1` and `|- X2 + Q2`. -/
def joinTimesPlusT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {X1 Q1 X2 Q2 : SAForm U R}
    (d1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus X1 Q1))
    (d2 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus X2 Q2)) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (.bin S.plus (.bin S.times X1 X2) (.bin S.plus Q1 Q2)) :=
  let sIntro := allowsEqStepT S (.unitIntroR S.times S.unit1 (.const S.unit1))
    (beq_iff_eq.mpr S.unit1_of_times)
  let sH := SeqDeriv.hcomp S.times d1 d2
  let sDown := (SeqDeriv.singleRule (.down S.times S.plus X1 Q1 X2 Q2)
    (S.allows_down _ _ _ _ _) rfl).cast rfl
    (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [S.weakOf_times])
  (sIntro.append sH).append sDown

/-- `joinTimesPlusT` preserves `SeqTame` because `S.times` and `S.plus` are non-atomic. -/
theorem seqTame_joinTimesPlusT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) {X1 Q1 X2 Q2 : SAForm U R}
    {d1 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus X1 Q1)}
    {d2 : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus X2 Q2)}
    (ht1 : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom d1)
    (ht2 : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom d2) :
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom (joinTimesPlusT S d1 d2) := by
  dsimp only [joinTimesPlusT]
  have hsIntro := seqTame_allowsEqStepT Ps (.unitIntroR S.times S.unit1 (.const S.unit1))
    (beq_iff_eq.mpr S.unit1_of_times) Ps.interp_unit1
    (Ps.interp_nonAtom_bin S.times _ _ Ps.times_not_atom Ps.interp_unit1 Ps.interp_unit1)
  have hsH := seqTame_hcomp_nonAtom Ps S.times Ps.times_not_atom ht1 ht2
  have hE1 := Ps.bin_interp_elim S.plus X1 Q1 (seqTame_end_interp ht1)
  have hE2 := Ps.bin_interp_elim S.plus X2 Q2 (seqTame_end_interp ht2)
  have h12 := Ps.interp_nonAtom_bin S.times X1 X2 Ps.times_not_atom hE1.1 hE2.1
  have hQ12w : Ps.isInterp (.bin (S.pol.weakOf S.times) Q1 Q2) = true := by
    rw [S.weakOf_times]
    exact Ps.interp_nonAtom_bin S.plus Q1 Q2 Ps.plus_not_atom hE1.2 hE2.2
  have hsDown := seqTame_cast rfl
    (congrArg (fun r => SAForm.bin S.plus (.bin S.times X1 X2) (.bin r Q1 Q2)) S.weakOf_times)
    (seqTame_singleRule Ps (.down S.times S.plus X1 Q1 X2 Q2) (S.allows_down _ _ _ _ _) rfl
      (seqTame_end_interp hsH)
      (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom h12 hQ12w))
  exact seqTame_append Ps (seqTame_append Ps hsIntro hsH) hsDown

/-- **Proposition 4.16 / Corollary 3.12 (Tame Cut Admissibility for Non-Atomic Connectives):**
Given non-atomic connective `r != S.plus`, non-atomic context `K`, and tame cut-free proof
`phi : |- K{ (A r B) * (C r^M D) }`, constructs a cut-free proof `|- K{ (A * C) r (B * D) }`
in `S.toSASystem`. -/
def cor3_12_tameCutAdmissibilitySeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) (htp : Ne S.times S.plus)
    (K : SACtx U R) {r : R} (hr : Ne r S.plus) (A B C D : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D))))
    (ht : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi) :
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin r (.bin S.times A C) (.bin S.times B D))) :=
  let cutPrem := SAForm.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D)
  let cutConcl := SAForm.bin r (.bin S.times A C) (.bin S.times B D)
  let cred := thm3_10_tameContextReductionSeq S Ps K cutPrem phi ht
  let sZ := thm3_7_tameShallowSplittingSeq S Ps htp cred.zeta cred.htameZeta
  let s1 := thm3_7_tameShallowSplittingSeq S Ps hr sZ.phi1 sZ.tame_phi1
  let hrm : Ne (S.pol.strongOf r) S.plus := strongOf_ne_plus_of_ne_plus S hr
  let s2 := thm3_7_tameShallowSplittingSeq S Ps hrm sZ.phi2 sZ.tame_phi2
  let sL := joinTimesPlusT S s1.phi1 s2.phi1
  let sR := joinTimesPlusT S s1.phi2 s2.phi2
  let sTop := ((unit1StrongIntroT S r).append (SeqDeriv.hcomp (S.pol.strongOf r) sL sR)).append
    (downStrongCtxJoinT S r (.bin S.times A C) (.bin S.plus s1.Q1 s2.Q1)
      (.bin S.times B D) (.bin S.plus s1.Q2 s2.Q2) (S.pol.isStrong r) rfl)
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

/-- **Proposition 4.16:** When `r` is non-atomic (`Ps.isAtom r = false`) and `K` places `.hole`
outside atomic scopes (`K.hasScopePred Ps.isAtom = false`), `cor3_12_tameCutAdmissibilitySeq`
preserves `SeqTame`. -/
theorem seqTame_cor3_12_tameCutAdmissibilitySeq {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) (htp : Ne S.times S.plus)
    (K : SACtx U R) (hK : K.hasScopePred Ps.isAtom = false)
    {r : R} (hr : Ne r S.plus) (hra : Ps.isAtom r = false) (A B C D : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D))))
    (ht : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi) :
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom
      (cor3_12_tameCutAdmissibilitySeq S Ps htp K hr A B C D phi ht) := by
  dsimp only [cor3_12_tameCutAdmissibilitySeq]
  let cutPrem := SAForm.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D)
  let cutConcl := SAForm.bin r (.bin S.times A C) (.bin S.times B D)
  let cred := thm3_10_tameContextReductionSeq S Ps K cutPrem phi ht
  let sZ := thm3_7_tameShallowSplittingSeq S Ps htp cred.zeta cred.htameZeta
  let s1 := thm3_7_tameShallowSplittingSeq S Ps hr sZ.phi1 sZ.tame_phi1
  let hrm : Ne (S.pol.strongOf r) S.plus := strongOf_ne_plus_of_ne_plus S hr
  let s2 := thm3_7_tameShallowSplittingSeq S Ps hrm sZ.phi2 sZ.tame_phi2
  have hsLT := seqTame_joinTimesPlusT Ps s1.tame_phi1 s2.tame_phi1
  have hsRT := seqTame_joinTimesPlusT Ps s1.tame_phi2 s2.tame_phi2
  have hsra : Ps.isAtom (S.pol.strongOf r) = false := by rw [Ps.isAtom_strongOf]; exact hra
  have hnra : Ps.isAtom (S.pol.negR r) = false := by rw [Ps.nonAtom_negR]; exact hra
  have hwa : Ps.isAtom (S.pol.weakOf r) = false := by rw [Ps.isAtom_weakOf]; exact hra
  have hsIntroT := seqTame_unit1StrongIntroT Ps hra
  have hsHCompT := seqTame_hcomp_nonAtom Ps (S.pol.strongOf r) hsra hsLT hsRT
  have hE1 := Ps.bin_interp_elim S.plus _ _ (seqTame_end_interp hsLT)
  have hE2 := Ps.bin_interp_elim S.plus _ _ (seqTame_end_interp hsRT)
  have hCutConcl : Ps.isInterp cutConcl = true :=
    Ps.interp_nonAtom_bin r _ _ hra hE1.1 hE2.1
  have hQ12 : Ps.isInterp (.bin (S.pol.negR r) (.bin S.plus s1.Q1 s2.Q1)
      (.bin S.plus s1.Q2 s2.Q2)) = true :=
    Ps.interp_nonAtom_bin (S.pol.negR r) _ _ hnra hE1.2 hE2.2
  have hsDownCtxT := seqTame_downStrongCtxJoinT Ps hra
    (.bin S.times A C) (.bin S.plus s1.Q1 s2.Q1)
    (.bin S.times B D) (.bin S.plus s1.Q2 s2.Q2)
    (seqTame_end_interp hsHCompT) hCutConcl hQ12 (S.pol.isStrong r) rfl
  have hsTopT := seqTame_append Ps (seqTame_append Ps hsIntroT hsHCompT) hsDownCtxT
  have hsPsi2T := seqTame_cast (congrArg (fun x => SAForm.bin x s2.Q1 s2.Q2)
    (S.pol.negR_strongOf r)) rfl s2.tame_psi
  have hNegDownConcl : Ps.isInterp (.bin S.plus
      (.bin (S.pol.negR r) s1.Q1 s1.Q2) (.bin (S.pol.weakOf (S.pol.negR r)) s2.Q1 s2.Q2)) = true := by
    rw [S.pol.weakOf_negR]
    exact Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom
      (seqTame_start_interp s1.tame_psi) (seqTame_start_interp hsPsi2T)
  have hsNegDownInner := seqTame_cast rfl
    (congrArg (fun x => SAForm.bin S.plus (.bin (S.pol.negR r) s1.Q1 s1.Q2)
      (.bin x s2.Q1 s2.Q2)) (S.pol.weakOf_negR r))
    (seqTame_singleRule Ps (.down (S.pol.negR r) S.plus s1.Q1 s2.Q1 s1.Q2 s2.Q2)
      (S.allows_down _ _ _ _ _) rfl hQ12 hNegDownConcl)
  have hsNegDownT := seqTame_inCtx_nonAtom Ps (.binR S.plus cutConcl .hole)
    (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) hsNegDownInner
    (seqTame_end_interp hsTopT)
  have hsZT := seqTame_cast (congrArg (fun x => SAForm.bin x sZ.Q1 sZ.Q2) S.times_dual)
    rfl sZ.tame_psi
  have hsCombT := seqTame_append Ps
    (seqTame_hcomp_nonAtom Ps S.plus Ps.plus_not_atom s1.tame_psi hsPsi2T) hsZT
  have hsCombCtxT := seqTame_inCtx_nonAtom Ps (.binR S.plus cutConcl .hole)
    (by simp [SACtx.hasScopePred, Ps.plus_not_atom]) hsCombT (seqTame_end_interp hsNegDownT)
  have hsInnerT := seqTame_append Ps (seqTame_append Ps hsTopT hsNegDownT) hsCombCtxT
  have hProofHT := cred.htameH hK
  have hsInnerCtxT := seqTame_inCtx_nonAtom Ps cred.H (cred.hNonAtomH hK) hsInnerT
    (seqTame_end_interp hProofHT)
  exact seqTame_append Ps (seqTame_append Ps hProofHT hsInnerCtxT)
    (cred.htameChi hK cutConcl hCutConcl)

/-- Bundled **Proposition 4.16** entry point returning both the cut-eliminated derivation and its
`SeqTame` certificate. -/
def prop4_16_tame_of_cutProof {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (Ps : PreservableSystem S) (htp : Ne S.times S.plus)
    (K : SACtx U R) (hK : K.hasScopePred Ps.isAtom = false)
    {r : R} (hr : Ne r S.plus) (hra : Ps.isAtom r = false) (A B C D : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (K.fill (.bin S.times (.bin r A B) (.bin (S.pol.strongOf r) C D))))
    (ht : SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom phi) :
    PSigma (fun pi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
        (K.fill (.bin r (.bin S.times A C) (.bin S.times B D))) =>
      SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom pi) :=
  PSigma.mk (cor3_12_tameCutAdmissibilitySeq S Ps htp K hr A B C D phi ht)
    (seqTame_cor3_12_tameCutAdmissibilitySeq Ps htp K hK hr hra A B C D phi ht)

end PNP.AlerTubellaG17