/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Czajka19SystemFomegaBetaSNCore
import PNP.Czajka19ExtendedIRewritingCore

/-!
# Czajka & Kop (2019) Module 3: Girard Candidates, Strong Normalization, Confluence, and Normal Forms

This module formalizes the Tait-Girard candidates termination proof, confluence, unique normal
forms, ground numeral characterization, worked reduction example, and non-safe monotonicity
counterexample of Lukasz Czajka and Cynthia Kop, *"Polymorphic Higher-Order Termination"*
(*FSCD 2019*, LIPIcs Vol. 131, Art. 12, pp. 12:1-12:18, `doi:10.4230/LIPIcs.FSCD.2019.12`;
extended version `arXiv:1904.09859`, Section 4.1 Theorem 4.4, Lemmas 4.5-4.6, Example 4.7,
Section 5 Example 5.9, and Appendix A.1 Lemmas A.1-A.16), built strictly over
`PNP.Huet80AbstractRewritingCore`, `PNP.Czajka19SystemFomegaBetaSNCore`, and
`PNP.Czajka19ExtendedIRewritingCore` with zero Mathlib imports.

## Contents

1. **Step Inversions, Lemmas A.1-A.2, and Neutral Terms (Definition A.3):**
   - Exact one-step inversion lemmas for `IStep` on `natLit`, `lam`, `tlam`, beta-redexes,
     `binOp`, `lift`, and `flatten`.
   - **Lemma A.1** (`lemmaA_1_lam_redStar`, `lemmaA_1_tlam_redStar`, `lemmaA_1_lam_sn`,
     `lemmaA_1_tlam_sn`) and **Lemma A.2** (`lemmaA_2_binOpNat_sn`).
   - Root redexes `IsRootRedexP` / `IsRedex`, spine application `applySpine`, and neutrality
     `Neutral` (Definition A.3), proving that variables, numerals, beta-redexes, `binOp`,
     `lift`, `flatten`, and neutral applications are all neutral.
2. **Kind-Indexed Impredicative Girard Candidates (Definition A.3, Lemma A.4):**
   - Strictly `Type 0` kind-indexed carrier `CandCarrier : Kind -> Type`, structurally recursive
     zero-cast transport `castCand`, extensional candidate equivalence `CandEquiv`, and `IsCand`
     (Definition A.3) for closed interpretation terms.
   - **Lemma A.4** (`lemmaA_4_isCand_tyConv`): invariance of `IsCand` under `TyConv`.
3. **Candidate Interpretation `interpTy` and Lemmas A.6-A.16 (Appendix A.1):**
   - Total kind inference `inferKindTotal`, environment constructor `consCand`, and candidate
     interpretation `interpTy` (Definition A.5).
   - **Lemma A.6** (`lemmaA_6_natCand`), **Lemma A.7** (`lemmaA_7_chi_isCand`, `chiCand_isCand`),
     **Lemma A.8** (`lemmaA_8_lam_iff`, `lemmaA_8_tlam_iff`), **Lemma A.9**
     (`lemmaA_9_interpTy_isCand`), **Lemmas A.10-A.12** (`lemmaA_10_binOp`, `lemmaA_11_lift`,
     `lemmaA_12_flatten`), **Lemma A.13** (`lemmaA_13_interpTy_tySubst`,
     `lemmaA_13_interpTy_tySubst1`), **Lemma A.14** (`lemmaA_14_tapp`), **Lemma A.15**
     (`lemmaA_15_interpTy_tyConv`), and **Lemma A.16** (`lemmaA_16_fundamental`).
4. **Main Theorem 4.4, Lemmas 4.5-4.6, Example 4.7, and Negative Control Example 5.9:**
   - **Theorem 4.4** (`theorem4_4_sn`, `theorem4_4_isn`, `theorem4_4_typedIStep_noetherian`):
     every well-typed interpretation term is strongly normalizing (`Noetherian TypedIStep`).
   - **Lemma 4.5** (`lemma4_5_typedIStep_convergent`, `lemma4_5_unique_normalForm`,
     `lemma4_5_closed_normalForm`): confluence, convergence, and unique normal forms via
     `PNP.Huet80AbstractRewritingCore.huet80_newman_lemma` and `convergent_normalForm_unique`.
   - **Lemma 4.6** (`lemma4_6_final_nat_is_numeral`): every closed `IStep`-normal form of type
     `nat` is a natural number literal `ITerm.natLit n`.
   - **Example 4.7** (`example4_7_reduction`, `example4_7_normalForm`) and **Negative Control
     Example 5.9** (`example5_9_nonSafe_foldl_nonmonotonic`): concrete Church-encoded `foldl`
     showing that dropping safety breaks strict monotonicity.
-/

set_option autoImplicit false

namespace PNP.Czajka19GirardCandidatesSNTheorem

open PNP.Huet80AbstractRewritingCore
open PNP.Czajka19SystemFomegaBetaSNCore
open PNP.Czajka19ExtendedIRewritingCore

/-! ## Section 1: Step Inversions, Lemmas A.1-A.2, and Neutral Terms -/

/-- Convenience shorthand for closed typing `[]; [] |- x : tau` on quotient interpretation terms. -/
abbrev IsClosedITerm (x : ITerm) (tau : ITy) : Prop :=
  FTerm.HasType interpSig interpTermSig [] [] x tau

/-- Quotient typing introduction for `FTerm.app`. -/
theorem fterm_hasType_app {Delta : List Kind} {Gamma : List ITy} {x y : ITerm} {a b : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x (.tarr a b))
    (hy : FTerm.HasType interpSig interpTermSig Delta Gamma y a) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (FTerm.app x y) b := by
  cases hx with | intro s hs => cases hy with | intro t ht =>
    refine Exists.intro (.app s t) (And.intro ?_ (HasType.app hs.2 ht.2))
    rw [hs.1, ht.1]; rfl

/-- Quotient typing introduction for `FTerm.tapp`. -/
theorem fterm_hasType_tapp {Delta : List Kind} {Gamma : List ITy} {x : ITerm} {k : Kind}
    {rho ty : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x (.tforall k rho))
    (hty : HasKind interpSig Delta ty k) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (FTerm.tapp x ty) (tySubst1 rho ty) := by
  cases hx with | intro s hs =>
    refine Exists.intro (.tapp s ty) (And.intro ?_ (HasType.tapp hs.2 hty))
    rw [hs.1]; rfl

/-- Quotient typing conversion rule. -/
theorem fterm_hasType_conv {Delta : List Kind} {Gamma : List ITy} {x : ITerm} {a b : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x a)
    (hc : TyConv interpSig a b) (hkb : HasKind interpSig Delta b .star) :
    FTerm.HasType interpSig interpTermSig Delta Gamma x b := by
  cases hx with | intro s hs => exact Exists.intro s (And.intro hs.1 (HasType.conv hs.2 hc hkb))

/-- Quotient typing for `ITerm.natLit n`. -/
theorem isClosedITerm_natLit (n : Nat) : IsClosedITerm (ITerm.natLit n) ITy.nat :=
  Exists.intro (mkNat n) (And.intro rfl (HasType.const (F := interpTermSig) (InterpSym.natLit n)))

/-- Quotient typing for `ITerm.binOp`. -/
theorem isClosedITerm_binOp {op : BinOp} {ty : ITy} {x y : ITerm}
    (hty : HasKind interpSig [] ty .star)
    (hx : IsClosedITerm x ty) (hy : IsClosedITerm y ty) :
    IsClosedITerm (ITerm.binOp op ty x y) ty := by
  cases hx with | intro s hs => cases hy with | intro t ht =>
    refine Exists.intro (mkBinOp op ty s t) (And.intro ?_ (hasType_mkBinOp hty hs.2 ht.2))
    rw [hs.1, ht.1]; rfl

/-- Quotient typing for `ITerm.lift`. -/
theorem isClosedITerm_lift {ty : ITy} {x : ITerm}
    (hty : HasKind interpSig [] ty .star) (hx : IsClosedITerm x ITy.nat) :
    IsClosedITerm (ITerm.lift ty x) ty := by
  cases hx with | intro s hs =>
    refine Exists.intro (mkLift ty s) (And.intro ?_ (hasType_mkLift hty hs.2))
    rw [hs.1]; rfl

/-- Quotient typing for `ITerm.flatten`. -/
theorem isClosedITerm_flatten {ty : ITy} {x : ITerm}
    (hty : HasKind interpSig [] ty .star) (hx : IsClosedITerm x ty) :
    IsClosedITerm (ITerm.flatten ty x) ITy.nat := by
  cases hx with | intro s hs =>
    refine Exists.intro (mkFlatten ty s) (And.intro ?_ (hasType_mkFlatten hty hs.2))
    rw [hs.1]; rfl

/-- Quotient invariance of `ITerm.binOp` under `TyConv` on its type argument. -/
theorem iterm_binOp_tyConv (op : BinOp) {t1 t2 : ITy} (hc : TyConv interpSig t1 t2) (x y : ITerm) :
    ITerm.binOp op t1 x y = ITerm.binOp op t2 x y :=
  congrArg (fun z => FTerm.app (FTerm.app z x) y)
    (fterm_tapp_tyConv (FTerm.const (F := interpTermSig) op.toSym) hc)

/-- Quotient invariance of `ITerm.lift` under `TyConv` on its type argument. -/
theorem iterm_lift_tyConv {t1 t2 : ITy} (hc : TyConv interpSig t1 t2) (x : ITerm) :
    ITerm.lift t1 x = ITerm.lift t2 x :=
  congrArg (fun z => FTerm.app z x)
    (fterm_tapp_tyConv (FTerm.const (F := interpTermSig) InterpSym.lift) hc)

/-- Quotient invariance of `ITerm.flatten` under `TyConv` on its type argument. -/
theorem iterm_flatten_tyConv {t1 t2 : ITy} (hc : TyConv interpSig t1 t2) (x : ITerm) :
    ITerm.flatten t1 x = ITerm.flatten t2 x :=
  congrArg (fun z => FTerm.app z x)
    (fterm_tapp_tyConv (FTerm.const (F := interpTermSig) InterpSym.flatten) hc)

/-- Single-step reduction is preserved by single-variable term substitution in the body. -/
theorem istep_tmSubst1_body {x x' y : ITerm} (h : IStep x x') :
    IStep (FTerm.tmSubst1 x y) (FTerm.tmSubst1 x' y) := by
  induction y using Quotient.ind with | _ u =>
    cases h with | intro s hs => cases hs with | intro s' hs' =>
      rw [hs'.1, hs'.2.1]; exact istep_of_pstep (pstep_tmSubst1 hs'.2.2)

/-- Single-step reduction in the substituted argument induces a multi-step `IStepStar` reduction. -/
theorem istepStar_tmSubst1_arg (x : ITerm) {y y' : ITerm} (h : IStep y y') :
    IStepStar (FTerm.tmSubst1 x y) (FTerm.tmSubst1 x y') := by
  induction x using Quotient.ind with | _ s =>
    cases h with | intro u hu => cases hu with | intro u' hu' =>
      rw [hu'.1, hu'.2.1]; exact istepStar_of_pstepStar (pstepStar_tmSubst1_arg hu'.2.2)

/-- Single-step reduction is preserved by single-variable type substitution in the body. -/
theorem istep_tmTySubst1_body {x x' : ITerm} (ty : ITy) (h : IStep x x') :
    IStep (FTerm.tmTySubst1 x ty) (FTerm.tmTySubst1 x' ty) := by
  cases h with | intro s hs => cases hs with | intro s' hs' =>
    rw [hs'.1, hs'.2.1]; exact istep_of_pstep (pstep_tmTySubst1 hs'.2.2)

/-- Quotient `tmSubst1` cancels `tmShift`. -/
theorem fterm_tmSubst1_tmShift (x y : ITerm) : FTerm.tmSubst1 (FTerm.tmShift x) y = x := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ u =>
      show FTerm.mk (tmSubst1 (tmShift s) u) = FTerm.mk s
      rw [tmSubst1_tmShift]

/-- Quotient `tmTySubst1` cancels `tmTyShift`. -/
theorem fterm_tmTySubst1_tmTyShift (x : ITerm) (ty : ITy) :
    FTerm.tmTySubst1 (FTerm.tmTyShift x) ty = x := by
  induction x using Quotient.ind with | _ s =>
    show FTerm.mk (tmTySubst1 (tmTyShift s) ty) = FTerm.mk s
    rw [tmTySubst1_tmTyShift]

/-- Quotient `tmSubst1` distributes over `FTerm.app`. -/
theorem fterm_tmSubst1_app (x y z : ITerm) :
    FTerm.tmSubst1 (FTerm.app x y) z = FTerm.app (FTerm.tmSubst1 x z) (FTerm.tmSubst1 y z) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
      induction z using Quotient.ind with | _ u => rfl

/-- Quotient `tmSubst1` commutes with `ITerm.binOp`. -/
theorem fterm_tmSubst1_binOp (op : BinOp) (ty : ITy) (x y z : ITerm) :
    FTerm.tmSubst1 (ITerm.binOp op ty x y) z =
    ITerm.binOp op ty (FTerm.tmSubst1 x z) (FTerm.tmSubst1 y z) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
      induction z using Quotient.ind with | _ u => rfl

/-- Quotient `tmSubst1` commutes with `ITerm.lift`. -/
theorem fterm_tmSubst1_lift (ty : ITy) (x z : ITerm) :
    FTerm.tmSubst1 (ITerm.lift ty x) z = ITerm.lift ty (FTerm.tmSubst1 x z) := by
  induction x using Quotient.ind with | _ s =>
    induction z using Quotient.ind with | _ u => rfl

/-- Quotient `tmSubst1` leaves `ITerm.natLit n` fixed. -/
theorem fterm_tmSubst1_natLit (n : Nat) (z : ITerm) :
    FTerm.tmSubst1 (ITerm.natLit n) z = ITerm.natLit n := by
  induction z using Quotient.ind with | _ u => rfl

/-- Quotient `tmSubst1` replaces `FTerm.var 0` by `z`. -/
theorem fterm_tmSubst1_var0 (z : ITerm) : FTerm.tmSubst1 (FTerm.var 0) z = z := by
  induction z using Quotient.ind with | _ u => rfl

/-- Quotient `tmTySubst1` commutes with `ITerm.binOp`. -/
theorem fterm_tmTySubst1_binOp (op : BinOp) (ty phi : ITy) (x y : ITerm) :
    FTerm.tmTySubst1 (ITerm.binOp op ty x y) phi =
    ITerm.binOp op (tySubst1 ty phi) (FTerm.tmTySubst1 x phi) (FTerm.tmTySubst1 y phi) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t => rfl

/-- Quotient `tmTySubst1` commutes with `FTerm.tapp`. -/
theorem fterm_tmTySubst1_tapp (x : ITerm) (ty phi : ITy) :
    FTerm.tmTySubst1 (FTerm.tapp x ty) phi =
    FTerm.tapp (FTerm.tmTySubst1 x phi) (tySubst1 ty phi) := by
  induction x using Quotient.ind with | _ s => rfl

/-- Quotient `tmTySubst1` commutes with `ITerm.lift`. -/
theorem fterm_tmTySubst1_lift (ty phi : ITy) (x : ITerm) :
    FTerm.tmTySubst1 (ITerm.lift ty x) phi =
    ITerm.lift (tySubst1 ty phi) (FTerm.tmTySubst1 x phi) := by
  induction x using Quotient.ind with | _ s => rfl

/-- `ISN` reflects back through `FTerm.app` on the left. -/
theorem isn_of_appL {x y : ITerm} (hsn : ISN (FTerm.app x y)) : ISN x := by
  have hgen : forall w, ISN w -> forall a, w = FTerm.app a y -> ISN a := by
    intro w hw; induction hw with | intro u _ ih =>
      intro a ha; subst ha
      exact Acc.intro a (fun a' ha' => ih (FTerm.app a' y) (istep_appL y ha') a' rfl)
  exact hgen (FTerm.app x y) hsn x rfl

/-- `ISN` reflects back through `FTerm.tapp` on the left. -/
theorem isn_of_tappL {x : ITerm} {ty : ITy} (hsn : ISN (FTerm.tapp x ty)) : ISN x := by
  have hgen : forall w, ISN w -> forall a, w = FTerm.tapp a ty -> ISN a := by
    intro w hw; induction hw with | intro u _ ih =>
      intro a ha; subst ha
      exact Acc.intro a (fun a' ha' => ih (FTerm.tapp a' ty) (istep_tappL ty ha') a' rfl)
  exact hgen (FTerm.tapp x ty) hsn x rfl

/-- `ISN` reflects back through `FTerm.tmSubst1` in the body. -/
theorem isn_of_tmSubst1_body {x y : ITerm} (hsn : ISN (FTerm.tmSubst1 x y)) : ISN x := by
  have hgen : forall w, ISN w -> forall a, w = FTerm.tmSubst1 a y -> ISN a := by
    intro w hw; induction hw with | intro u _ ih =>
      intro a ha; subst ha
      exact Acc.intro a (fun a' ha' => ih (FTerm.tmSubst1 a' y) (istep_tmSubst1_body ha') a' rfl)
  exact hgen (FTerm.tmSubst1 x y) hsn x rfl

/-- `ISN` reflects back through `FTerm.tmTySubst1` in the body. -/
theorem isn_of_tmTySubst1_body {x : ITerm} {ty : ITy} (hsn : ISN (FTerm.tmTySubst1 x ty)) : ISN x := by
  have hgen : forall w, ISN w -> forall a, w = FTerm.tmTySubst1 a ty -> ISN a := by
    intro w hw; induction hw with | intro u _ ih =>
      intro a ha; subst ha
      exact Acc.intro a (fun a' ha' => ih (FTerm.tmTySubst1 a' ty) (istep_tmTySubst1_body ty ha') a' rfl)
  exact hgen (FTerm.tmTySubst1 x ty) hsn x rfl

/-- `PSN` reflects back through parallel term substitution. -/
theorem psn_of_tmSubst (gamma : Nat -> IPreterm) {s : IPreterm} (hsn : PSN (tmSubst gamma s)) :
    PSN s := by
  have hgen : forall w, PSN w -> forall a, w = tmSubst gamma a -> PSN a := by
    intro w hw; induction hw with | intro u _ ih =>
      intro a ha; subst ha
      exact Acc.intro a (fun a' ha' => ih (tmSubst gamma a') (pstep_tmSubst gamma ha') a' rfl)
  exact hgen (tmSubst gamma s) hsn s rfl

/-- `PSN` reflects back through parallel type substitution. -/
theorem psn_of_tmTySubst (omega : Nat -> ITy) {s : IPreterm} (hsn : PSN (tmTySubst omega s)) :
    PSN s := by
  have hgen : forall w, PSN w -> forall a, w = tmTySubst omega a -> PSN a := by
    intro w hw; induction hw with | intro u _ ih =>
      intro a ha; subst ha
      exact Acc.intro a (fun a' ha' => ih (tmTySubst omega a') (pstep_tmTySubst omega ha') a' rfl)
  exact hgen (tmTySubst omega s) hsn s rfl

/-- No natural number literal admits an `IStep` reduction. -/
theorem istep_natLit_false {n : Nat} {w : ITerm} (h : IStep (ITerm.natLit n) w) : False := by
  cases istep_mk_iff.mp h with | intro _ hs => exact pstep_const_false hs.1

/-- Every natural number literal is strongly normalizing. -/
theorem isn_natLit (n : Nat) : ISN (ITerm.natLit n) :=
  Acc.intro _ (fun _ h => False.elim (istep_natLit_false h))

/-- Helper: no `PStep` leaves `.tapp (.const f) ty`. -/
theorem pstep_tapp_const_false {f : InterpSym} {ty : ITy} {u : IPreterm}
    (h : PStep (.tapp (.const f) ty) u) : False := by
  cases h with | tappL hs => exact pstep_const_false hs

/-- One-step `IStep` inversion for term abstractions `FTerm.lam`. -/
theorem istep_lam_inv {ty : ITy} {x w : ITerm} (h : IStep (FTerm.lam ty x) w) :
    exists x', IStep x x' /\ w = FTerm.lam ty x' := by
  induction x using Quotient.ind with | _ s =>
    cases istep_mk_iff.mp h with | intro _ hs =>
      cases hs.1 with | lam hb => exact Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hb) hs.2)

/-- One-step `IStep` inversion for type abstractions `FTerm.tlam`. -/
theorem istep_tlam_inv {k : Kind} {x w : ITerm} (h : IStep (FTerm.tlam k x) w) :
    exists x', IStep x x' /\ w = FTerm.tlam k x' := by
  induction x using Quotient.ind with | _ s =>
    cases istep_mk_iff.mp h with | intro _ hs =>
      cases hs.1 with | tlam hb => exact Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hb) hs.2)

/-- **Lemma A.1 (Term Abstraction, Multi-Step, Czajka & Kop 2019, Appendix A.1):** Every
multi-step reduct of `lam ty. x` has the form `lam ty. x'` with `x ~>* x'`. -/
theorem lemmaA_1_lam_redStar {ty : ITy} {x w : ITerm} (h : IStepStar (FTerm.lam ty x) w) :
    exists x', IStepStar x x' /\ w = FTerm.lam ty x' := by
  induction h with
  | refl => exact Exists.intro x (And.intro (RedStar.refl x) rfl)
  | tail _ hstep ih =>
      cases ih with | intro x1 hx1 =>
        rw [hx1.2] at hstep
        cases istep_lam_inv hstep with | intro x2 hx2 =>
          exact Exists.intro x2 (And.intro (RedStar.tail hx1.1 hx2.1) hx2.2)

/-- **Lemma A.1 (Type Abstraction, Multi-Step):** Every multi-step reduct of `Lambda k. x` has
the form `Lambda k. x'` with `x ~>* x'`. -/
theorem lemmaA_1_tlam_redStar {k : Kind} {x w : ITerm} (h : IStepStar (FTerm.tlam k x) w) :
    exists x', IStepStar x x' /\ w = FTerm.tlam k x' := by
  induction h with
  | refl => exact Exists.intro x (And.intro (RedStar.refl x) rfl)
  | tail _ hstep ih =>
      cases ih with | intro x1 hx1 =>
        rw [hx1.2] at hstep
        cases istep_tlam_inv hstep with | intro x2 hx2 =>
          exact Exists.intro x2 (And.intro (RedStar.tail hx1.1 hx2.1) hx2.2)

/-- **Lemma A.1 (Term Abstraction SN):** If `x` is strongly normalizing, then so is `lam ty. x`. -/
theorem lemmaA_1_lam_sn (ty : ITy) {x : ITerm} (hsn : ISN x) : ISN (FTerm.lam ty x) := by
  induction hsn with | intro a _ ih =>
    apply Acc.intro; intro w hw
    cases istep_lam_inv hw with | intro a' ha' => rw [ha'.2]; exact ih a' ha'.1

/-- **Lemma A.1 (Type Abstraction SN):** If `x` is strongly normalizing, then so is
`Lambda k. x`. -/
theorem lemmaA_1_tlam_sn (k : Kind) {x : ITerm} (hsn : ISN x) : ISN (FTerm.tlam k x) := by
  induction hsn with | intro a _ ih =>
    apply Acc.intro; intro w hw
    cases istep_tlam_inv hw with | intro a' ha' => rw [ha'.2]; exact ih a' ha'.1

/-- One-step `IStep` inversion for a term beta-redex `(lam ty. x) y`. -/
theorem istep_app_lam_inv {ty : ITy} {x y w : ITerm}
    (h : IStep (FTerm.app (FTerm.lam ty x) y) w) :
    w = FTerm.tmSubst1 x y \/
    (exists x', IStep x x' /\ w = FTerm.app (FTerm.lam ty x') y) \/
    (exists y', IStep y y' /\ w = FTerm.app (FTerm.lam ty x) y') := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
      cases istep_mk_iff.mp h with | intro _ hu =>
        cases hu.1 with
        | betaTm _ _ _ => exact Or.inl hu.2
        | appL hl =>
            cases hl with | lam hs =>
              exact Or.inr (Or.inl (Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hs) hu.2)))
        | appR hr =>
            exact Or.inr (Or.inr (Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hr) hu.2)))

/-- One-step `IStep` inversion for a type beta-redex `(Lambda k. x) * phi`. -/
theorem istep_tapp_tlam_inv {k : Kind} {x : ITerm} {phi : ITy} {w : ITerm}
    (h : IStep (FTerm.tapp (FTerm.tlam k x) phi) w) :
    w = FTerm.tmTySubst1 x phi \/
    (exists x', IStep x x' /\ w = FTerm.tapp (FTerm.tlam k x') phi) := by
  induction x using Quotient.ind with | _ s =>
    cases istep_mk_iff.mp h with | intro _ hu =>
      cases hu.1 with
      | betaTy _ _ _ => exact Or.inl hu.2
      | tappL hl =>
          cases hl with | tlam hs =>
            exact Or.inr (Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hs) hu.2))

/-- Helper: preterm `PStep` inversion for `mkBinOp op ty s t`. -/
theorem pstep_mkBinOp_inv {op : BinOp} {ty : ITy} {s t u : IPreterm}
    (h : PStep (mkBinOp op ty s t) u) :
    (exists s', PStep s s' /\ u = mkBinOp op ty s' t) \/
    (exists t', PStep t t' /\ u = mkBinOp op ty s t') \/
    (exists n m, TyBetaStar interpSig ty ITy.nat /\
      s = mkNat n /\ t = mkNat m /\ u = mkNat (op.evalNat n m)) \/
    (exists a b, TyBetaStar interpSig ty (.tarr a b) /\
      u = .lam a (mkBinOp op b (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0)))) \/
    (exists k a, TyBetaStar interpSig ty (.tforall k a) /\
      u = .tlam k (mkBinOp op a (.tapp (tmTyShift s) (.tvar 0))
        (.tapp (tmTyShift t) (.tvar 0)))) := by
  generalize heq : mkBinOp op ty s t = r at h
  cases h with
  | appR hr =>
      cases heq; exact Or.inr (Or.inl (Exists.intro _ (And.intro hr rfl)))
  | appL hl =>
      cases heq
      cases op with
      | plus =>
          cases hl with
          | appR hs => exact Or.inl (Exists.intro _ (And.intro hs rfl))
          | appL hll => exact False.elim (pstep_tapp_const_false hll)
      | mult =>
          cases hl with
          | appR hs => exact Or.inl (Exists.intro _ (And.intro hs rfl))
          | appL hll => exact False.elim (pstep_tapp_const_false hll)
  | binOpNat op' n m hty =>
      have hm := mkBinOp_inj heq.symm
      cases hm.1; cases hm.2.1; cases hm.2.2.1; cases hm.2.2.2
      exact Or.inr (Or.inr (Or.inl (Exists.intro n (Exists.intro m
        (And.intro hty (And.intro rfl (And.intro rfl rfl)))))))
  | binOpArr op' _ _ hty =>
      have hm := mkBinOp_inj heq.symm
      cases hm.1; cases hm.2.1; cases hm.2.2.1; cases hm.2.2.2
      exact Or.inr (Or.inr (Or.inr (Or.inl (Exists.intro _ (Exists.intro _ (And.intro hty rfl))))))
  | binOpForall op' _ _ hty =>
      have hm := mkBinOp_inj heq.symm
      cases hm.1; cases hm.2.1; cases hm.2.2.1; cases hm.2.2.2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Exists.intro _ (Exists.intro _ (And.intro hty rfl))))))
  | lam _ | tlam _ | tappL _ | betaTm _ _ _ | betaTy _ _ _ => cases heq
  | flattenNat _ _ | flattenArr _ _ | flattenForall _ _ => cases heq
  | liftNat _ _ | liftArr _ _ | liftForall _ _ => cases heq

/-- One-step `IStep` inversion for `ITerm.binOp op ty x y`. -/
theorem istep_binOp_inv {op : BinOp} {ty : ITy} {x y w : ITerm}
    (h : IStep (ITerm.binOp op ty x y) w) :
    (exists x', IStep x x' /\ w = ITerm.binOp op ty x' y) \/
    (exists y', IStep y y' /\ w = ITerm.binOp op ty x y') \/
    (exists n m, TyConv interpSig ty ITy.nat /\
      x = ITerm.natLit n /\ y = ITerm.natLit m /\ w = ITerm.natLit (op.evalNat n m)) \/
    (exists a b, TyConv interpSig ty (.tarr a b) /\
      w = FTerm.lam a (ITerm.binOp op b
        (FTerm.app (FTerm.tmShift x) (FTerm.var 0))
        (FTerm.app (FTerm.tmShift y) (FTerm.var 0)))) \/
    (exists k a, TyConv interpSig ty (.tforall k a) /\
      w = FTerm.tlam k (ITerm.binOp op a
        (FTerm.tapp (FTerm.tmTyShift x) (.tvar 0))
        (FTerm.tapp (FTerm.tmTyShift y) (.tvar 0)))) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
      cases istep_mk_iff.mp h with | intro u hu =>
        cases pstep_mkBinOp_inv hu.1 with
        | inl hs =>
            cases hs with | intro s' hs' =>
              exact Or.inl (Exists.intro (FTerm.mk s')
                (And.intro (istep_of_pstep hs'.1) (hu.2.trans (congrArg FTerm.mk hs'.2))))
        | inr hr =>
            cases hr with
            | inl ht =>
                cases ht with | intro t' ht' =>
                  exact Or.inr (Or.inl (Exists.intro (FTerm.mk t')
                    (And.intro (istep_of_pstep ht'.1) (hu.2.trans (congrArg FTerm.mk ht'.2)))))
            | inr hroot =>
                cases hroot with
                | inl hnat =>
                    cases hnat with | intro n hn => cases hn with | intro m hm =>
                      exact Or.inr (Or.inr (Or.inl (Exists.intro n (Exists.intro m
                        (And.intro (Conv.of_redStar hm.1)
                          (And.intro (congrArg FTerm.mk hm.2.1)
                            (And.intro (congrArg FTerm.mk hm.2.2.1)
                              (hu.2.trans (congrArg FTerm.mk hm.2.2.2)))))))))
                | inr hother =>
                    cases hother with
                    | inl harr =>
                        cases harr with | intro a ha => cases ha with | intro b hb =>
                          exact Or.inr (Or.inr (Or.inr (Or.inl (Exists.intro a (Exists.intro b
                            (And.intro (Conv.of_redStar hb.1)
                              (hu.2.trans (congrArg FTerm.mk hb.2))))))))
                    | inr hfa =>
                        cases hfa with | intro k hk => cases hk with | intro a ha =>
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Exists.intro k (Exists.intro a
                            (And.intro (Conv.of_redStar ha.1)
                              (hu.2.trans (congrArg FTerm.mk ha.2))))))))

/-- One-step `IStep` inversion for `ITerm.lift ty x`. -/
theorem istep_lift_inv {ty : ITy} {x w : ITerm} (h : IStep (ITerm.lift ty x) w) :
    (exists x', IStep x x' /\ w = ITerm.lift ty x') \/
    (TyConv interpSig ty ITy.nat /\ w = x) \/
    (exists a b, TyConv interpSig ty (.tarr a b) /\
      w = FTerm.lam a (ITerm.lift b (FTerm.tmShift x))) \/
    (exists k a, TyConv interpSig ty (.tforall k a) /\
      w = FTerm.tlam k (ITerm.lift a (FTerm.tmTyShift x))) := by
  induction x using Quotient.ind with | _ s =>
    cases istep_mk_iff.mp h with | intro _ hu =>
      cases hu.1 with
      | appR hr => exact Or.inl (Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hr) hu.2))
      | appL hl => exact False.elim (pstep_tapp_const_false hl)
      | liftNat _ hty => exact Or.inr (Or.inl (And.intro (Conv.of_redStar hty) hu.2))
      | liftArr _ hty =>
          exact Or.inr (Or.inr (Or.inl (Exists.intro _ (Exists.intro _
            (And.intro (Conv.of_redStar hty) hu.2)))))
      | liftForall _ hty =>
          exact Or.inr (Or.inr (Or.inr (Exists.intro _ (Exists.intro _
            (And.intro (Conv.of_redStar hty) hu.2)))))

/-- One-step `IStep` inversion for `ITerm.flatten ty x`. -/
theorem istep_flatten_inv {ty : ITy} {x w : ITerm} (h : IStep (ITerm.flatten ty x) w) :
    (exists x', IStep x x' /\ w = ITerm.flatten ty x') \/
    (TyConv interpSig ty ITy.nat /\ w = x) \/
    (exists a b, TyConv interpSig ty (.tarr a b) /\
      w = ITerm.flatten b (FTerm.app x (ITerm.lift a (ITerm.natLit 0)))) \/
    (exists k a, TyConv interpSig ty (.tforall k a) /\
      w = ITerm.flatten (tySubst1 a (chi interpSig k)) (FTerm.tapp x (chi interpSig k))) := by
  induction x using Quotient.ind with | _ s =>
    cases istep_mk_iff.mp h with | intro _ hu =>
      cases hu.1 with
      | appR hr => exact Or.inl (Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hr) hu.2))
      | appL hl => exact False.elim (pstep_tapp_const_false hl)
      | flattenNat _ hty => exact Or.inr (Or.inl (And.intro (Conv.of_redStar hty) hu.2))
      | flattenArr _ hty =>
          exact Or.inr (Or.inr (Or.inl (Exists.intro _ (Exists.intro _
            (And.intro (Conv.of_redStar hty) hu.2)))))
      | flattenForall _ hty =>
          exact Or.inr (Or.inr (Or.inr (Exists.intro _ (Exists.intro _
            (And.intro (Conv.of_redStar hty) hu.2)))))

/-- **Lemma A.2 (Czajka & Kop 2019, Appendix A.1):** If `t1` and `t2` are strongly normalizing,
then `op_nat t1 t2` is strongly normalizing for `op in {plus, mult}`. -/
theorem lemmaA_2_binOpNat_sn (op : BinOp) {t1 t2 : ITerm} (h1 : ISN t1) (h2 : ISN t2) :
    ISN (ITerm.binOp op ITy.nat t1 t2) := by
  induction h1 generalizing t2 with | intro a _ ih1 =>
    induction h2 with | intro b hacc2 ih2 =>
      apply Acc.intro; intro w hw
      cases istep_binOp_inv hw with
      | inl ha =>
          cases ha with | intro a' ha' =>
            rw [ha'.2]; exact ih1 a' ha'.1 (Acc.intro b hacc2)
      | inr hr =>
          cases hr with
          | inl hb => cases hb with | intro b' hb' => rw [hb'.2]; exact ih2 b' hb'.1
          | inr hroot =>
              cases hroot with
              | inl hnat =>
                  cases hnat with | intro n hn => cases hn with | intro m hm =>
                    rw [hm.2.2.2]; exact isn_natLit _
              | inr hother =>
                  cases hother with
                  | inl harr =>
                      cases harr with | intro _ hs => cases hs with | intro _ ht =>
                        exact False.elim (tyConv_tconst_tarr_false ht.1)
                  | inr hfa =>
                      cases hfa with | intro _ hk => cases hk with | intro _ hs =>
                        exact False.elim (tyConv_tconst_tforall_false hs.1)

/-- Root-redex predicate on preterms corresponding to Rules 4-13 of Definition 4.2. -/
inductive IsRootRedexP : IPreterm -> Prop where
  -- Rule 4a: term beta-redex.
  | betaTm (ty : ITy) (s t : IPreterm) : IsRootRedexP (.app (.lam ty s) t)
  -- Rule 4b: type beta-redex.
  | betaTy (k : Kind) (s : IPreterm) (ty : ITy) : IsRootRedexP (.tapp (.tlam k s) ty)
  -- Rule 5: numeric binary operator redex.
  | binOpNat (op : BinOp) {ty : ITy} (n m : Nat) :
      TyBetaStar interpSig ty ITy.nat -> IsRootRedexP (mkBinOp op ty (mkNat n) (mkNat m))
  -- Rule 6: arrow binary operator redex.
  | binOpArr (op : BinOp) {ty sigma tau : ITy} (s t : IPreterm) :
      TyBetaStar interpSig ty (.tarr sigma tau) -> IsRootRedexP (mkBinOp op ty s t)
  -- Rule 7: universal binary operator redex.
  | binOpForall (op : BinOp) {ty sigma : ITy} {k : Kind} (s t : IPreterm) :
      TyBetaStar interpSig ty (.tforall k sigma) -> IsRootRedexP (mkBinOp op ty s t)
  -- Rule 8: base flatten redex.
  | flattenNat {ty : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty ITy.nat -> IsRootRedexP (mkFlatten ty s)
  -- Rule 9: arrow flatten redex.
  | flattenArr {ty sigma tau : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty (.tarr sigma tau) -> IsRootRedexP (mkFlatten ty s)
  -- Rule 10: universal flatten redex.
  | flattenForall {ty sigma : ITy} {k : Kind} (s : IPreterm) :
      TyBetaStar interpSig ty (.tforall k sigma) -> IsRootRedexP (mkFlatten ty s)
  -- Rule 11: base lift redex.
  | liftNat {ty : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty ITy.nat -> IsRootRedexP (mkLift ty s)
  -- Rule 12: arrow lift redex.
  | liftArr {ty sigma tau : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty (.tarr sigma tau) -> IsRootRedexP (mkLift ty s)
  -- Rule 13: universal lift redex.
  | liftForall {ty sigma : ITy} {k : Kind} (s : IPreterm) :
      TyBetaStar interpSig ty (.tforall k sigma) -> IsRootRedexP (mkLift ty s)

/-- `IsRootRedexP` is invariant under `PretermEquiv`. -/
theorem isRootRedexP_equiv_compat {s1 s2 : IPreterm}
    (heq : PretermEquiv interpSig interpTermSig s1 s2) (hr : IsRootRedexP s1) :
    IsRootRedexP s2 := by
  cases hr with
  | betaTm _ _ _ => cases heq with | app hlam _ => cases hlam with | lam _ _ => exact .betaTm _ _ _
  | betaTy _ _ _ => cases heq with | tapp htlam _ => cases htlam with | tlam _ => exact .betaTy _ _ _
  | binOpNat op n m hty =>
      cases heq with | app h1 hm => cases h1 with | app h2 hn => cases h2 with | tapp hc htyc =>
        cases hc; cases hn; cases hm
        exact .binOpNat op n m (tyBetaStar_nat_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)))
  | binOpArr op _ _ hty =>
      cases heq with | app h1 _ => cases h1 with | app h2 _ => cases h2 with | tapp hc htyc =>
        cases hc
        cases tyBetaStar_tarr_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)) with
        | intro _ hs => cases hs with | intro _ ht => exact .binOpArr op _ _ ht.1
  | binOpForall op _ _ hty =>
      cases heq with | app h1 _ => cases h1 with | app h2 _ => cases h2 with | tapp hc htyc =>
        cases hc
        cases tyBetaStar_tforall_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)) with
        | intro _ hs => exact .binOpForall op _ _ hs.1
  | flattenNat _ hty =>
      cases heq with | app h1 _ => cases h1 with | tapp hc htyc =>
        cases hc
        exact .flattenNat _ (tyBetaStar_nat_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)))
  | flattenArr _ hty =>
      cases heq with | app h1 _ => cases h1 with | tapp hc htyc =>
        cases hc
        cases tyBetaStar_tarr_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)) with
        | intro _ hs => cases hs with | intro _ ht => exact .flattenArr _ ht.1
  | flattenForall _ hty =>
      cases heq with | app h1 _ => cases h1 with | tapp hc htyc =>
        cases hc
        cases tyBetaStar_tforall_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)) with
        | intro _ hs => exact .flattenForall _ hs.1
  | liftNat _ hty =>
      cases heq with | app h1 _ => cases h1 with | tapp hc htyc =>
        cases hc
        exact .liftNat _ (tyBetaStar_nat_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)))
  | liftArr _ hty =>
      cases heq with | app h1 _ => cases h1 with | tapp hc htyc =>
        cases hc
        cases tyBetaStar_tarr_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)) with
        | intro _ hs => cases hs with | intro _ ht => exact .liftArr _ ht.1
  | liftForall _ hty =>
      cases heq with | app h1 _ => cases h1 with | tapp hc htyc =>
        cases hc
        cases tyBetaStar_tforall_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty)) with
        | intro _ hs => exact .liftForall _ hs.1

/-- Redex predicate lifted to quotient interpretation terms `ITerm` (Definition 4.2). -/
def IsRedex (x : ITerm) : Prop :=
  exists s : IPreterm, x = FTerm.mk s /\ IsRootRedexP s

/-- Characterization of `IsRedex` on a quotient class `FTerm.mk s`. -/
theorem isRedex_mk_iff {s : IPreterm} : IsRedex (FTerm.mk s) <-> IsRootRedexP s :=
  Iff.intro
    (fun h => by cases h with | intro _ hs => exact isRootRedexP_equiv_compat (fterm_mk_eq_iff.mp hs.1.symm) hs.2)
    (fun hr => Exists.intro s (And.intro rfl hr))

/-- Spine application argument: either a term argument (`inl`) or a type argument (`inr`). -/
abbrev ApplyArg : Type := Sum ITerm ITy

/-- Apply a list of term/type arguments to an interpretation term from left to right. -/
def applySpine : ITerm -> List ApplyArg -> ITerm
  | t, [] => t
  | t, .inl u :: rest => applySpine (FTerm.app t u) rest
  | t, .inr ty :: rest => applySpine (FTerm.tapp t ty) rest

/-- Neutral interpretation terms (Definition A.3, arXiv p. 19): no nonempty spine of term/type
arguments turns `t` into a redex. -/
def Neutral (t : ITerm) : Prop :=
  forall (a : ApplyArg) (rest : List ApplyArg), Not (IsRedex (applySpine t (a :: rest)))

/-- Neutrality is preserved under term application. -/
theorem neutral_app {t : ITerm} (ht : Neutral t) (u : ITerm) : Neutral (FTerm.app t u) :=
  fun a rest => ht (.inl u) (a :: rest)

/-- Neutrality is preserved under type application. -/
theorem neutral_tapp {t : ITerm} (ht : Neutral t) (ty : ITy) : Neutral (FTerm.tapp t ty) :=
  fun a rest => ht (.inr ty) (a :: rest)

/-- Applying a neutral term to a term never forms a root redex. -/
theorem not_isRedex_app_of_neutral {t : ITerm} (ht : Neutral t) (u : ITerm) :
    Not (IsRedex (FTerm.app t u)) :=
  ht (.inl u) []

/-- Applying a neutral term to a type never forms a root redex. -/
theorem not_isRedex_tapp_of_neutral {t : ITerm} (ht : Neutral t) (ty : ITy) :
    Not (IsRedex (FTerm.tapp t ty)) :=
  ht (.inr ty) []

/-- Preterm spine head (stripping all outer `.app` and `.tapp`). -/
def spineHead : IPreterm -> IPreterm
  | .app u _ => spineHead u
  | .tapp u _ => spineHead u
  | t => t

/-- Preterm spine length (number of outer `.app` and `.tapp` frames). -/
def spineLen : IPreterm -> Nat
  | .app u _ => spineLen u + 1
  | .tapp u _ => spineLen u + 1
  | _ => 0

/-- Every `applySpine (FTerm.mk s) args` lifts to a representative sharing `spineHead s` and
having `spineLen = spineLen s + args.length`. -/
theorem applySpine_mk_rep :
    forall (args : List ApplyArg) (s : IPreterm),
      exists w : IPreterm,
        applySpine (FTerm.mk s) args = FTerm.mk w /\
        spineHead w = spineHead s /\
        spineLen w = spineLen s + args.length
  | [], s => Exists.intro s (And.intro rfl (And.intro rfl rfl))
  | .inl u :: rest, s => by
      induction u using Quotient.ind with | _ u0 =>
        cases applySpine_mk_rep rest (.app s u0) with | intro w hw =>
          refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
          rw [hw.2.2]; simp only [spineLen, List.length]; omega
  | .inr ty :: rest, s => by
      cases applySpine_mk_rep rest (.tapp s ty) with | intro w hw =>
        refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
        rw [hw.2.2]; simp only [spineLen, List.length]; omega

/-- Exact spine head and length invariant of every `IsRootRedexP` preterm. -/
theorem isRootRedexP_head_len {w : IPreterm} (hr : IsRootRedexP w) :
    match spineHead w with
    | .lam _ _ => spineLen w = 1
    | .tlam _ _ => spineLen w = 1
    | .const .plus => spineLen w = 3
    | .const .mult => spineLen w = 3
    | .const .flatten => spineLen w = 2
    | .const .lift => spineLen w = 2
    | _ => False := by
  cases hr with
  | betaTm _ _ _ => rfl
  | betaTy _ _ _ => rfl
  | binOpNat op _ _ _ => cases op <;> rfl
  | binOpArr op _ _ _ => cases op <;> rfl
  | binOpForall op _ _ _ => cases op <;> rfl
  | flattenNat _ _ => rfl
  | flattenArr _ _ => rfl
  | flattenForall _ _ => rfl
  | liftNat _ _ => rfl
  | liftArr _ _ => rfl
  | liftForall _ _ => rfl

/-- Sufficient spine criterion for `Neutral (FTerm.mk s)`. -/
theorem neutral_of_spine_bound {s : IPreterm}
    (hspec : forall w : IPreterm,
      spineHead w = spineHead s -> spineLen s + 1 <= spineLen w -> Not (IsRootRedexP w)) :
    Neutral (FTerm.mk s) := by
  intro a rest hred
  cases applySpine_mk_rep (a :: rest) s with | intro w hw =>
    rw [hw.1] at hred
    have hlen : spineLen s + 1 <= spineLen w := by rw [hw.2.2]; simp only [List.length]; omega
    exact hspec w hw.2.1 hlen (isRedex_mk_iff.mp hred)

/-- Every term variable is neutral. -/
theorem neutral_var (i : Nat) : Neutral (FTerm.var i) := by
  apply neutral_of_spine_bound; intro w hh _ hr
  have h := isRootRedexP_head_len hr; rw [hh] at h; exact h

/-- Every natural number literal is neutral. -/
theorem neutral_natLit (n : Nat) : Neutral (ITerm.natLit n) := by
  apply neutral_of_spine_bound; intro w hh _ hr
  have h := isRootRedexP_head_len hr; rw [hh] at h; exact h

/-- Every term beta-redex `(lam ty. x) y` is neutral. -/
theorem neutral_app_lam (ty : ITy) (x y : ITerm) : Neutral (FTerm.app (FTerm.lam ty x) y) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
      apply neutral_of_spine_bound; intro w hh hl hr
      have h := isRootRedexP_head_len hr; rw [hh] at h
      simp only [spineHead, spineLen] at h hl; omega

/-- Every type beta-redex `(Lambda k. x) * phi` is neutral. -/
theorem neutral_tapp_tlam (k : Kind) (x : ITerm) (phi : ITy) :
    Neutral (FTerm.tapp (FTerm.tlam k x) phi) := by
  induction x using Quotient.ind with | _ s =>
    apply neutral_of_spine_bound; intro w hh hl hr
    have h := isRootRedexP_head_len hr; rw [hh] at h
    simp only [spineHead, spineLen] at h hl; omega

/-- Every saturated binary operator application `op_ty x y` is neutral. -/
theorem neutral_binOp (op : BinOp) (ty : ITy) (x y : ITerm) : Neutral (ITerm.binOp op ty x y) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
      apply neutral_of_spine_bound; intro w hh hl hr
      have h := isRootRedexP_head_len hr; rw [hh] at h
      cases op <;> simp only [BinOp.toSym, spineHead, spineLen] at h hl <;> omega

/-- Every saturated `lift_ty x` application is neutral. -/
theorem neutral_lift (ty : ITy) (x : ITerm) : Neutral (ITerm.lift ty x) := by
  induction x using Quotient.ind with | _ s =>
    apply neutral_of_spine_bound; intro w hh hl hr
    have h := isRootRedexP_head_len hr; rw [hh] at h
    simp only [spineHead, spineLen] at h hl; omega

/-- Every saturated `flatten_ty x` application is neutral. -/
theorem neutral_flatten (ty : ITy) (x : ITerm) : Neutral (ITerm.flatten ty x) := by
  induction x using Quotient.ind with | _ s =>
    apply neutral_of_spine_bound; intro w hh hl hr
    have h := isRootRedexP_head_len hr; rw [hh] at h
    simp only [spineHead, spineLen] at h hl; omega

/-- When `t` is neutral, any `IStep` out of `FTerm.app t u` reduces either `t` or `u`. -/
theorem istep_app_of_neutral {t u w : ITerm} (ht : Neutral t) (h : IStep (FTerm.app t u) w) :
    (exists t', IStep t t' /\ w = FTerm.app t' u) \/
    (exists u', IStep u u' /\ w = FTerm.app t u') := by
  induction t using Quotient.ind with | _ s =>
    induction u using Quotient.ind with | _ v =>
      have hnr : Not (IsRootRedexP (.app s v)) :=
        fun hr => not_isRedex_app_of_neutral ht (FTerm.mk v) (isRedex_mk_iff.mpr hr)
      cases istep_mk_iff.mp h with | intro _ hw0 =>
        cases hw0.1 with
        | appL hl => exact Or.inl (Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hl) hw0.2))
        | appR hr => exact Or.inr (Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hr) hw0.2))
        | betaTm _ _ _ => exact False.elim (hnr (.betaTm _ _ _))
        | binOpNat op n m hty => exact False.elim (hnr (.binOpNat op n m hty))
        | binOpArr op _ _ hty => exact False.elim (hnr (.binOpArr op _ _ hty))
        | binOpForall op _ _ hty => exact False.elim (hnr (.binOpForall op _ _ hty))
        | flattenNat _ hty => exact False.elim (hnr (.flattenNat _ hty))
        | flattenArr _ hty => exact False.elim (hnr (.flattenArr _ hty))
        | flattenForall _ hty => exact False.elim (hnr (.flattenForall _ hty))
        | liftNat _ hty => exact False.elim (hnr (.liftNat _ hty))
        | liftArr _ hty => exact False.elim (hnr (.liftArr _ hty))
        | liftForall _ hty => exact False.elim (hnr (.liftForall _ hty))

/-- When `t` is neutral, any `IStep` out of `FTerm.tapp t phi` reduces `t`. -/
theorem istep_tapp_of_neutral {t : ITerm} {phi : ITy} {w : ITerm}
    (ht : Neutral t) (h : IStep (FTerm.tapp t phi) w) :
    exists t', IStep t t' /\ w = FTerm.tapp t' phi := by
  induction t using Quotient.ind with | _ s =>
    have hnr : Not (IsRootRedexP (.tapp s phi)) :=
      fun hr => not_isRedex_tapp_of_neutral ht phi (isRedex_mk_iff.mpr hr)
    cases istep_mk_iff.mp h with | intro _ hw0 =>
      cases hw0.1 with
      | tappL hl => exact Exists.intro (FTerm.mk _) (And.intro (istep_of_pstep hl) hw0.2)
      | betaTy _ _ _ => exact False.elim (hnr (.betaTy _ _ _))

/-! ## Section 2: Kind-Indexed Impredicative Girard Candidates (Definition A.3, Lemma A.4) -/

/-- Kind-indexed Girard candidate carrier strictly in `Type 0` (Definition A.3). -/
def CandCarrier : Kind -> Type
  | .star => ITerm -> Prop
  | .arrow k1 k2 => ITy -> CandCarrier k1 -> CandCarrier k2

/-- Canonical fallback element of `CandCarrier k` used by `castCandPair`. -/
def defaultCand : (k : Kind) -> CandCarrier k
  | .star => fun _ => False
  | .arrow _ k2 => fun _ _ => defaultCand k2

/-- Structurally recursive bidirectional zero-cast transport pair between `CandCarrier k1` and
`CandCarrier k2`, reducing definitionally to `(id, id)` at `(.star, .star)`. -/
def castCandPair : (k1 k2 : Kind) ->
    Prod (CandCarrier k1 -> CandCarrier k2) (CandCarrier k2 -> CandCarrier k1)
  | .star, .star => (id, id)
  | .arrow a1 b1, .arrow a2 b2 =>
      let pa := castCandPair a1 a2
      let pb := castCandPair b1 b2
      (fun f phi x => pb.1 (f phi (pa.2 x)), fun g phi y => pb.2 (g phi (pa.1 y)))
  | k1, k2 => (fun _ => defaultCand k2, fun _ => defaultCand k1)

/-- Zero-cast transport from `CandCarrier k1` to `CandCarrier k2`. -/
def castCand (k1 k2 : Kind) (x : CandCarrier k1) : CandCarrier k2 :=
  (castCandPair k1 k2).1 x

/-- Both components of `castCandPair k k` are the identity function. -/
theorem castCandPair_self :
    forall (k : Kind), (castCandPair k k).1 = id /\ (castCandPair k k).2 = id
  | .star => And.intro rfl rfl
  | .arrow k1 k2 => by
      have ih1 := castCandPair_self k1
      have ih2 := castCandPair_self k2
      constructor
      . funext f phi x; simp only [castCandPair, ih1.2, ih2.1, id]
      . funext g phi y; simp only [castCandPair, ih1.1, ih2.2, id]

/-- `castCand k k` is the identity function for every kind `k`. -/
theorem castCand_self (k : Kind) (x : CandCarrier k) : castCand k k x = x := by
  unfold castCand
  rw [(castCandPair_self k).1]
  rfl

/-- Mutual definition of kind-indexed Girard candidates `IsCand` (Definition A.3) and extensional
candidate equivalence `CandEquiv` respecting `TyConv`. -/
def IsCandAndEquiv :
    (k : Kind) -> Prod (ITy -> CandCarrier k -> Prop) (CandCarrier k -> CandCarrier k -> Prop)
  | .star =>
      (fun tau X =>
        (forall t, X t -> IsClosedITerm t tau) /\
        (forall t, X t -> ISN t) /\
        (forall t t', X t -> IStep t t' -> X t') /\
        (forall t, IsClosedITerm t tau -> Neutral t -> (forall t', IStep t t' -> X t') -> X t) /\
        (forall op t1 t2, X t1 -> X t2 -> X (ITerm.binOp op tau t1 t2)) /\
        (forall t, IsClosedITerm t ITy.nat -> ISN t -> X (ITerm.lift tau t)) /\
        (forall t, X t -> ISN (ITerm.flatten tau t)),
       fun X Y => forall t, X t <-> Y t)
  | .arrow k1 k2 =>
      let p1 := IsCandAndEquiv k1
      let p2 := IsCandAndEquiv k2
      let eqArrow : CandCarrier (.arrow k1 k2) -> CandCarrier (.arrow k1 k2) -> Prop :=
        fun f g =>
          forall (s1 s2 : ITy) (X1 X2 : CandCarrier k1),
            HasKind interpSig [] s1 k1 -> HasKind interpSig [] s2 k1 ->
            TyConv interpSig s1 s2 ->
            p1.1 s1 X1 -> p1.1 s2 X2 -> p1.2 X1 X2 ->
            p2.2 (f s1 X1) (g s2 X2)
      (fun tau f =>
        (forall (sigma : ITy) (X : CandCarrier k1),
          HasKind interpSig [] sigma k1 -> p1.1 sigma X -> p2.1 (.tapp tau sigma) (f sigma X)) /\
        eqArrow f f,
       eqArrow)

/-- Kind-indexed Girard candidate predicate `X in C_tau` (Definition A.3, arXiv p. 19). -/
abbrev IsCand (k : Kind) (tau : ITy) (X : CandCarrier k) : Prop :=
  (IsCandAndEquiv k).1 tau X

/-- Extensional equivalence of candidates at kind `k` modulo `TyConv`. -/
abbrev CandEquiv (k : Kind) (X Y : CandCarrier k) : Prop :=
  (IsCandAndEquiv k).2 X Y

/-- Reflexivity of `CandEquiv` on valid candidates. -/
theorem candEquiv_refl_of_isCand :
    forall {k : Kind} {tau : ITy} {X : CandCarrier k}, IsCand k tau X -> CandEquiv k X X
  | .star, _, _, _ => fun _ => Iff.rfl
  | .arrow _ _, _, _, h => h.2

/-- Symmetry of `CandEquiv`. -/
theorem candEquiv_symm :
    forall {k : Kind} {X Y : CandCarrier k}, CandEquiv k X Y -> CandEquiv k Y X
  | .star, _, _, h => fun t => (h t).symm
  | .arrow _ _, _, _, h =>
      fun s1 s2 X1 X2 hk1 hk2 hc hX1 hX2 hXeq =>
        candEquiv_symm (h s2 s1 X2 X1 hk2 hk1 hc.symm hX2 hX1 (candEquiv_symm hXeq))

/-- Transitivity of `CandEquiv`. -/
theorem candEquiv_trans :
    forall {k : Kind} {X Y Z : CandCarrier k},
      CandEquiv k X Y -> CandEquiv k Y Z -> CandEquiv k X Z
  | .star, _, _, _, h1, h2 => fun t => (h1 t).trans (h2 t)
  | .arrow _ _, _, _, _, h1, h2 =>
      fun s1 s2 X1 X2 hk1 hk2 hc hX1 hX2 hXeq =>
        candEquiv_trans
          (h1 s1 s1 X1 X1 hk1 hk1 (Conv.refl s1) hX1 hX1 (candEquiv_refl_of_isCand hX1))
          (h2 s1 s2 X1 X2 hk1 hk2 hc hX1 hX2 hXeq)

/-- Multi-step reduction preserves membership in any star-kinded candidate. -/
theorem isCand_star_redStar {tau : ITy} {X : ITerm -> Prop} (hX : IsCand .star tau X)
    {t t' : ITerm} (ht : X t) (hred : IStepStar t t') : X t' := by
  induction hred with
  | refl => exact ht
  | tail _ hstep ih => exact hX.2.2.1 _ _ ih hstep

/-- Every star-kinded candidate is inhabited by `ITerm.lift tau (ITerm.natLit 0)`. -/
theorem isCand_star_lift0 {tau : ITy} {X : ITerm -> Prop} (hX : IsCand .star tau X) :
    X (ITerm.lift tau (ITerm.natLit 0)) :=
  hX.2.2.2.2.2.1 (ITerm.natLit 0) (isClosedITerm_natLit 0) (isn_natLit 0)

/-- **Lemma A.4 (Czajka & Kop 2019, Appendix A.1):** Beta-convertible well-kinded type
constructors have identical candidate classes (`C_sigma = C_{sigma'}`). -/
theorem lemmaA_4_isCand_tyConv :
    forall (k : Kind) {sigma sigma' : ITy} {X : CandCarrier k},
      TyConv interpSig sigma sigma' ->
      HasKind interpSig [] sigma k ->
      HasKind interpSig [] sigma' k ->
      (IsCand k sigma X <-> IsCand k sigma' X)
  | .star, sigma, sigma', X, hc, hks, hks' => by
      have hfwd : forall (s1 s2 : ITy),
          TyConv interpSig s1 s2 -> HasKind interpSig [] s1 .star -> HasKind interpSig [] s2 .star ->
          IsCand .star s1 X -> IsCand .star s2 X := by
        intro s1 s2 h12 hk1 hk2 hX
        refine And.intro (fun t ht => fterm_hasType_conv (hX.1 t ht) h12 hk2)
          (And.intro hX.2.1 (And.intro hX.2.2.1
          (And.intro (fun t hty hneu hall =>
            hX.2.2.2.1 t (fterm_hasType_conv hty h12.symm hk1) hneu hall)
          (And.intro (fun op t1 t2 h1 h2 => by
              rw [<- iterm_binOp_tyConv op h12 t1 t2]; exact hX.2.2.2.2.1 op t1 t2 h1 h2)
          (And.intro (fun t hty hsn => by
              rw [<- iterm_lift_tyConv h12 t]; exact hX.2.2.2.2.2.1 t hty hsn)
            (fun t ht => by
              rw [<- iterm_flatten_tyConv h12 t]; exact hX.2.2.2.2.2.2 t ht))))))
      exact Iff.intro (hfwd sigma sigma' hc hks hks') (hfwd sigma' sigma hc.symm hks' hks)
  | .arrow k1 k2, sigma, sigma', f, hc, hks, hks' => by
      constructor
      . intro hf; refine And.intro ?_ hf.2; intro tau Y hkt hY
        exact (lemmaA_4_isCand_tyConv k2 (tyConv_tapp hc (Conv.refl tau))
          (HasKind.tapp hks hkt) (HasKind.tapp hks' hkt)).mp (hf.1 tau Y hkt hY)
      . intro hf; refine And.intro ?_ hf.2; intro tau Y hkt hY
        exact (lemmaA_4_isCand_tyConv k2 (tyConv_tapp hc (Conv.refl tau))
          (HasKind.tapp hks hkt) (HasKind.tapp hks' hkt)).mpr (hf.1 tau Y hkt hY)

/-! ## Section 3: Candidate Interpretation `interpTy` and Lemmas A.6-A.16 -/

/-- Total kind inference for interpretation type constructors, agreeing with `HasKind`. -/
def inferKindTotal (Delta : List Kind) : ITy -> Kind
  | .tvar i => listGetKind Delta i
  | .tconst _ => .star
  | .tarr _ _ => .star
  | .tforall _ _ => .star
  | .tapp f _ =>
      match inferKindTotal Delta f with
      | .arrow _ k2 => k2
      | .star => .star
  | .tlam k body => .arrow k (inferKindTotal (k :: Delta) body)

/-- `inferKindTotal` recovers the exact kind of any well-kinded interpretation type constructor. -/
theorem inferKindTotal_eq_of_hasKind {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) : inferKindTotal Delta sigma = k := by
  induction hk with
  | tvar hg => exact listGetKind_eq_of_ctxGet _ _ _ hg
  | tconst c => cases c; rfl
  | tarr _ _ _ _ => rfl
  | tforall _ _ => rfl
  | tapp _ _ ihf _ => simp only [inferKindTotal, ihf]
  | tlam _ ih => simp only [inferKindTotal, ih]

/-- Prepend a candidate `X : CandCarrier k` at de Bruijn index `0` in front of an environment
`xi` with zero casts. -/
def consCand (k : Kind) (Delta : List Kind) (X : CandCarrier k)
    (xi : (i : Nat) -> CandCarrier (listGetKind Delta i)) :
    (i : Nat) -> CandCarrier (listGetKind (k :: Delta) i)
  | 0 => X
  | i + 1 => xi i

/-- Base candidate `[[nat]] = { t in ISN | t : nat }` (Definition A.5). -/
def natCand : ITerm -> Prop :=
  fun t => IsClosedITerm t ITy.nat /\ ISN t

/-- Arrow candidate `[[sigma -> tau]]` (Definition A.5). -/
def arrCand (tau1 : ITy) (X : ITerm -> Prop) (tau2 : ITy) (Y : ITerm -> Prop) : ITerm -> Prop :=
  fun t => IsClosedITerm t (.tarr tau1 tau2) /\ forall s, X s -> Y (FTerm.app t s)

/-- Universal candidate `[[forall (a : k). sigma]]` (Definition A.5). -/
def forallCand (k : Kind) (bodyTy : ITy)
    (F : ITy -> CandCarrier k -> ITerm -> Prop) : ITerm -> Prop :=
  fun t => IsClosedITerm t (.tforall k bodyTy) /\
    forall (phi : ITy) (X : CandCarrier k),
      HasKind interpSig [] phi k -> IsCand k phi X -> F phi X (FTerm.tapp t phi)

/-- Candidate interpretation `[[sigma]]^omega_xi` indexed by kind `k` (Definition A.5). -/
def interpTy (Delta : List Kind) :
    (sigma : ITy) -> (k : Kind) -> (Nat -> ITy) ->
    ((i : Nat) -> CandCarrier (listGetKind Delta i)) -> CandCarrier k
  | .tvar i, k, _, xi => castCand (listGetKind Delta i) k (xi i)
  | .tconst _, k, _, _ => castCand .star k natCand
  | .tarr a b, k, omega, xi =>
      castCand .star k (arrCand (tySubst omega a) (interpTy Delta a .star omega xi)
        (tySubst omega b) (interpTy Delta b .star omega xi))
  | .tforall k0 body, k, omega, xi =>
      castCand .star k (forallCand k0 (tySubst (upTySubst omega) body)
        (fun phi X => interpTy (k0 :: Delta) body .star (consTy phi omega) (consCand k0 Delta X xi)))
  | .tapp f a, k, omega, xi =>
      match inferKindTotal Delta f with
      | .arrow k1 k2 =>
          castCand k2 k ((interpTy Delta f (.arrow k1 k2) omega xi)
            (tySubst omega a) (interpTy Delta a k1 omega xi))
      | .star => defaultCand k
  | .tlam k1 body, .arrow k1' k2, omega, xi =>
      fun phi X =>
        interpTy (k1 :: Delta) body k2 (consTy phi omega)
          (consCand k1 Delta (castCand k1' k1 X) xi)
  | .tlam _ _, .star, _, _ => defaultCand .star

/-- Predicate stating that `omega` maps every type variable in `Delta` to a closed type
constructor of the matching kind (Definition A.5). -/
def ClosedTyEnv (Delta : List Kind) (omega : Nat -> ITy) : Prop :=
  forall i k, ctxGet Delta i = some k -> HasKind interpSig [] (omega i) k

/-- Predicate stating that `xi` is an `omega`-valuation assigning to each variable in `Delta` a
candidate of `omega i` (Definition A.5). -/
def IsCandEnv (Delta : List Kind) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CandCarrier (listGetKind Delta i)) : Prop :=
  forall i k, ctxGet Delta i = some k ->
    IsCand (listGetKind Delta i) (omega i) (xi i)

/-- Prepending a closed well-kinded type constructor preserves `ClosedTyEnv`. -/
theorem closedTyEnv_cons {Delta : List Kind} {omega : Nat -> ITy} {k : Kind} {phi : ITy}
    (homega : ClosedTyEnv Delta omega) (hphi : HasKind interpSig [] phi k) :
    ClosedTyEnv (k :: Delta) (consTy phi omega) := by
  intro i k' hg
  cases i with
  | zero => cases Option.some.inj hg; exact hphi
  | succ j => exact homega j k' hg

/-- Prepending a valid candidate preserves `IsCandEnv`. -/
theorem isCandEnv_cons {Delta : List Kind} {omega : Nat -> ITy}
    {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)} {k : Kind} {phi : ITy}
    {X : CandCarrier k}
    (hxi : IsCandEnv Delta omega xi) (hX : IsCand k phi X) :
    IsCandEnv (k :: Delta) (consTy phi omega) (consCand k Delta X xi) := by
  intro i k' hg
  cases i with
  | zero => exact hX
  | succ j => exact hxi j k' hg

/-- **Lemma A.6 (Czajka & Kop 2019, Appendix A.1):** `natCand` is a candidate of type `nat`. -/
theorem lemmaA_6_natCand : IsCand .star ITy.nat natCand := by
  refine And.intro (fun _ ht => ht.1)
    (And.intro (fun _ ht => ht.2)
    (And.intro (fun _ _ ht hst =>
      And.intro (lemma4_3_istep_subject_reduction ht.1 hst (ctxWF_nil [])) (Acc.inv ht.2 hst))
    (And.intro (fun t hty _ hall =>
      And.intro hty (Acc.intro t (fun t' hst => (hall t' hst).2)))
    (And.intro (fun op t1 t2 h1 h2 =>
      And.intro (isClosedITerm_binOp (HasKind.tconst (S := interpSig) InterpTySym.nat) h1.1 h2.1)
        (lemmaA_2_binOpNat_sn op h1.2 h2.2))
    (And.intro ?_ ?_)))))
  . intro t hty hsn
    refine And.intro (isClosedITerm_lift (HasKind.tconst (S := interpSig) InterpTySym.nat) hty) ?_
    induction hsn with | intro a hacc ih =>
      apply Acc.intro; intro w hw
      cases istep_lift_inv hw with
      | inl ha =>
          cases ha with | intro a' ha' =>
            rw [ha'.2]; exact ih a' ha'.1 (lemma4_3_istep_subject_reduction hty ha'.1 (ctxWF_nil []))
      | inr hr =>
          cases hr with
          | inl hnat => rw [hnat.2]; exact Acc.intro a hacc
          | inr hother =>
              cases hother with
              | inl harr =>
                  cases harr with | intro _ hs => cases hs with | intro _ hu =>
                    exact False.elim (tyConv_tconst_tarr_false hu.1)
              | inr hfa =>
                  cases hfa with | intro _ hk => cases hk with | intro _ hs =>
                    exact False.elim (tyConv_tconst_tforall_false hs.1)
  . intro t ht
    have hsn : ISN t := ht.2
    clear ht
    induction hsn with | intro a hacc ih =>
      apply Acc.intro; intro w hw
      cases istep_flatten_inv hw with
      | inl ha => cases ha with | intro a' ha' => rw [ha'.2]; exact ih a' ha'.1
      | inr hr =>
          cases hr with
          | inl hnat => rw [hnat.2]; exact Acc.intro a hacc
          | inr hother =>
              cases hother with
              | inl harr =>
                  cases harr with | intro _ hs => cases hs with | intro _ hu =>
                    exact False.elim (tyConv_tconst_tarr_false hu.1)
              | inr hfa =>
                  cases hfa with | intro _ hk => cases hk with | intro _ hs =>
                    exact False.elim (tyConv_tconst_tforall_false hs.1)

/-- Canonical kind-indexed candidate `chiCand k = [[chi_k]]` (Lemma A.7). -/
def chiCand : (k : Kind) -> CandCarrier k
  | .star => natCand
  | .arrow _ k2 => fun _ _ => chiCand k2

/-- **Lemma A.7 (Direct Candidate Witness for `chi_k`, Czajka & Kop 2019, Appendix A.1):** For
every kind `k`, `chiCand k` is a valid candidate of `chi interpSig k`. -/
theorem chiCand_isCand : forall (k : Kind), IsCand k (chi interpSig k) (chiCand k)
  | .star => lemmaA_6_natCand
  | .arrow k1 k2 => by
      have ih := chiCand_isCand k2
      refine And.intro ?_ (fun _ _ _ _ _ _ _ _ _ _ => candEquiv_refl_of_isCand ih)
      intro sigma X hks _
      have hbeta : TyConv interpSig (.tapp (chi interpSig (.arrow k1 k2)) sigma)
          (chi interpSig k2) :=
        Conv.of_redStar (RedStar.single (tyBeta_chi_app k1 k2 sigma))
      exact (lemmaA_4_isCand_tyConv k2 hbeta
        (HasKind.tapp (hasKind_chi (.arrow k1 k2) []) hks) (hasKind_chi k2 [])).mpr ih

/-- `interpTy Delta (chi interpSig k) k omega xi` agrees with `chiCand k` for all `Delta, omega, xi`. -/
theorem interpTy_chi_eq :
    forall (k : Kind) (Delta : List Kind) (omega : Nat -> ITy)
      (xi : (i : Nat) -> CandCarrier (listGetKind Delta i)),
      interpTy Delta (chi interpSig k) k omega xi = chiCand k
  | .star, _, _, _ => rfl
  | .arrow k1 k2, Delta, omega, xi => by
      funext phi X
      exact interpTy_chi_eq k2 (k1 :: Delta) (consTy phi omega)
        (consCand k1 Delta (castCand k1 k1 X) xi)

/-- **Lemma A.7 (`[[chi_k]] in C_{chi_k}`, Czajka & Kop 2019, Appendix A.1):** Explicit candidate
membership for the interpreted canonical kind inhabitant `chi interpSig k`. -/
theorem lemmaA_7_chi_isCand (k : Kind) (Delta : List Kind) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CandCarrier (listGetKind Delta i)) :
    IsCand k (chi interpSig k) (interpTy Delta (chi interpSig k) k omega xi) := by
  rw [interpTy_chi_eq]; exact chiCand_isCand k

/-- **Lemma A.8(1) (Term Abstraction Characterization, Czajka & Kop 2019, Appendix A.1):**
`lam a. s in arrCand a X b Y` iff `lam a. s : a -> b` and `s[0 := u] in Y` for all `u in X`. -/
theorem lemmaA_8_lam_iff {a b : ITy} {X Y : ITerm -> Prop} {s : ITerm}
    (hX : IsCand .star a X) (hY : IsCand .star b Y) :
    arrCand a X b Y (FTerm.lam a s) <->
    (IsClosedITerm (FTerm.lam a s) (.tarr a b) /\ forall u, X u -> Y (FTerm.tmSubst1 s u)) := by
  constructor
  . intro h; exact And.intro h.1 (fun u hu => hY.2.2.1 _ _ (h.2 u hu) (istep_betaTm a s u))
  . intro h; refine And.intro h.1 ?_
    have hs_sn : ISN s := isn_of_tmSubst1_body (hY.2.1 _ (h.2 _ (isCand_star_lift0 hX)))
    have haux : forall s', ISN s' -> forall u', ISN u' ->
        IsClosedITerm (FTerm.lam a s') (.tarr a b) -> IsClosedITerm u' a ->
        Y (FTerm.tmSubst1 s' u') -> Y (FTerm.app (FTerm.lam a s') u') := by
      intro s' hs'; induction hs' with | intro s0 _ ihs =>
        intro u' hu'; induction hu' with | intro u0 hacc_u ihu =>
          intro hlam_ty hu_ty hsub
          apply hY.2.2.2.1 _ (fterm_hasType_app hlam_ty hu_ty) (neutral_app_lam a s0 u0)
          intro w hw
          cases istep_app_lam_inv hw with
          | inl hbeta => rw [hbeta]; exact hsub
          | inr hrest =>
              cases hrest with
              | inl hs_step =>
                  cases hs_step with | intro s1 hs1 =>
                    rw [hs1.2]
                    exact ihs s1 hs1.1 u0 (Acc.intro u0 hacc_u)
                      (lemma4_3_istep_subject_reduction hlam_ty (istep_lam a hs1.1) (ctxWF_nil []))
                      hu_ty (hY.2.2.1 _ _ hsub (istep_tmSubst1_body hs1.1))
              | inr hu_step =>
                  cases hu_step with | intro u1 hu1 =>
                    rw [hu1.2]
                    exact ihu u1 hu1.1 hlam_ty
                      (lemma4_3_istep_subject_reduction hu_ty hu1.1 (ctxWF_nil []))
                      (isCand_star_redStar hY hsub (istepStar_tmSubst1_arg s0 hu1.1))
    intro u hu; exact haux s hs_sn u (hX.2.1 u hu) h.1 (hX.1 u hu) (h.2 u hu)

/-- **Lemma A.8(2) (Type Abstraction Characterization, Czajka & Kop 2019, Appendix A.1):**
`Lambda k. s in forallCand k bodyTy F` iff `Lambda k. s : forall k. bodyTy` and
`s[0 := phi] in F phi X` for all closed `phi : k` and `X in C_phi`. -/
theorem lemmaA_8_tlam_iff {k : Kind} {bodyTy : ITy}
    {F : ITy -> CandCarrier k -> ITerm -> Prop} {s : ITerm}
    (hF : forall phi X, HasKind interpSig [] phi k -> IsCand k phi X ->
      IsCand .star (tySubst1 bodyTy phi) (F phi X)) :
    forallCand k bodyTy F (FTerm.tlam k s) <->
    (IsClosedITerm (FTerm.tlam k s) (.tforall k bodyTy) /\
      forall phi X, HasKind interpSig [] phi k -> IsCand k phi X ->
        F phi X (FTerm.tmTySubst1 s phi)) := by
  constructor
  . intro h
    exact And.intro h.1 (fun phi X hk hX =>
      (hF phi X hk hX).2.2.1 _ _ (h.2 phi X hk hX) (istep_betaTy k s phi))
  . intro h; refine And.intro h.1 ?_
    have hs_sn : ISN s := by
      have hchi := h.2 (chi interpSig k) (chiCand k) (hasKind_chi k []) (chiCand_isCand k)
      exact isn_of_tmTySubst1_body ((hF _ _ (hasKind_chi k []) (chiCand_isCand k)).2.1 _ hchi)
    intro phi X hk hX
    have hFp := hF phi X hk hX
    have haux : forall s', ISN s' ->
        IsClosedITerm (FTerm.tlam k s') (.tforall k bodyTy) ->
        F phi X (FTerm.tmTySubst1 s' phi) -> F phi X (FTerm.tapp (FTerm.tlam k s') phi) := by
      intro s' hs'; induction hs' with | intro s0 _ ihs =>
        intro htlam_ty hsub
        apply hFp.2.2.2.1 _ (fterm_hasType_tapp htlam_ty hk) (neutral_tapp_tlam k s0 phi)
        intro w hw
        cases istep_tapp_tlam_inv hw with
        | inl hbeta => rw [hbeta]; exact hsub
        | inr hs_step =>
            cases hs_step with | intro s1 hs1 =>
              rw [hs1.2]
              exact ihs s1 hs1.1
                (lemma4_3_istep_subject_reduction htlam_ty (istep_tlam k hs1.1) (ctxWF_nil []))
                (hFp.2.2.1 _ _ hsub (istep_tmTySubst1_body phi hs1.1))
    exact haux s hs_sn h.1 (h.2 phi X hk hX)

/-- Key de Bruijn identity: `tySubst1 (tySubst (upTySubst omega) body) phi = tySubst (consTy phi omega) body`. -/
theorem tySubst1_upTySubst (omega : Nat -> ITy) (body phi : ITy) :
    tySubst1 (tySubst (upTySubst omega) body) phi = tySubst (consTy phi omega) body := by
  unfold tySubst1; rw [tySubst_comp]
  have hfun : (fun i => tySubst (consTy phi TyCon.tvar) (upTySubst omega i)) = consTy phi omega := by
    funext i; cases i with | zero => rfl | succ j => exact tySubst1_tyShift (omega j) phi
  rw [hfun]

/-- Helper: `tySubst` respects pointwise `TyConv` on variables bound in `Delta`. -/
theorem tyConv_tySubst_agree_ctx {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) {s1 s2 : Nat -> ITy}
    (hconv : forall i ki, ctxGet Delta i = some ki -> TyConv interpSig (s1 i) (s2 i)) :
    TyConv interpSig (tySubst s1 sigma) (tySubst s2 sigma) := by
  induction hk generalizing s1 s2 with
  | tvar hg => exact hconv _ _ hg
  | tconst _ => exact Conv.refl _
  | tarr _ _ iha ihb => exact tyConv_tarr (iha hconv) (ihb hconv)
  | tforall _ ih =>
      apply tyConv_tforall; apply ih; intro i ki hg
      cases i with
      | zero => exact Conv.refl _
      | succ j => exact tyConv_tyRename (fun x => x + 1) (hconv j ki hg)
  | tapp _ _ ihf iha => exact tyConv_tapp (ihf hconv) (iha hconv)
  | tlam _ ih =>
      apply tyConv_tlam; apply ih; intro i ki hg
      cases i with
      | zero => exact Conv.refl _
      | succ j => exact tyConv_tyRename (fun x => x + 1) (hconv j ki hg)

/-- Arrow-case core of Lemma A.9: `arrCand a X b Y` is a candidate of `a -> b`. -/
theorem isCand_arrCand {a b : ITy} {X Y : ITerm -> Prop}
    (hka : HasKind interpSig [] a .star) (hkb : HasKind interpSig [] b .star)
    (hX : IsCand .star a X) (hY : IsCand .star b Y) :
    IsCand .star (.tarr a b) (arrCand a X b Y) := by
  have hprop1 : forall t, arrCand a X b Y t -> ISN t :=
    fun t ht => isn_of_appL (hY.2.1 _ (ht.2 _ (isCand_star_lift0 hX)))
  have hprop2 : forall t t', arrCand a X b Y t -> IStep t t' -> arrCand a X b Y t' :=
    fun _ _ ht hst => And.intro (lemma4_3_istep_subject_reduction ht.1 hst (ctxWF_nil []))
      (fun u hu => hY.2.2.1 _ _ (ht.2 u hu) (istep_appL u hst))
  have hprop3 : forall t, IsClosedITerm t (.tarr a b) -> Neutral t ->
      (forall t', IStep t t' -> arrCand a X b Y t') -> arrCand a X b Y t := by
    intro t hty hneu hall; refine And.intro hty ?_; intro u hu
    have hu_sn : ISN u := hX.2.1 u hu
    induction hu_sn with | intro u0 _ ihu =>
      apply hY.2.2.2.1 _ (fterm_hasType_app hty (hX.1 u0 hu)) (neutral_app hneu u0)
      intro w hw
      cases istep_app_of_neutral hneu hw with
      | inl ht' => cases ht' with | intro t1 ht1 => rw [ht1.2]; exact (hall t1 ht1.1).2 u0 hu
      | inr hu' => cases hu' with | intro u1 hu1 => rw [hu1.2]; exact ihu u1 hu1.1 (hX.2.2.1 u0 u1 hu hu1.1)
  have hprop4 : forall op t1 t2, arrCand a X b Y t1 -> arrCand a X b Y t2 ->
      arrCand a X b Y (ITerm.binOp op (.tarr a b) t1 t2) := by
    intro op t1 t2 h1 h2
    have haux : forall s1, ISN s1 -> forall s2, ISN s2 ->
        arrCand a X b Y s1 -> arrCand a X b Y s2 ->
        arrCand a X b Y (ITerm.binOp op (.tarr a b) s1 s2) := by
      intro s1 hs1; induction hs1 with | intro s1 _ ih1 =>
        intro s2 hs2; induction hs2 with | intro s2 hacc2 ih2 =>
          intro h1' h2'
          apply hprop3 _ (isClosedITerm_binOp (HasKind.tarr hka hkb) h1'.1 h2'.1)
            (neutral_binOp op (.tarr a b) s1 s2)
          intro w hw
          cases istep_binOp_inv hw with
          | inl hs => cases hs with | intro s1' hs' =>
              rw [hs'.2]; exact ih1 s1' hs'.1 s2 (Acc.intro s2 hacc2) (hprop2 s1 s1' h1' hs'.1) h2'
          | inr hr =>
              cases hr with
              | inl hs => cases hs with | intro s2' hs' =>
                  rw [hs'.2]; exact ih2 s2' hs'.1 h1' (hprop2 s2 s2' h2' hs'.1)
              | inr hroot =>
                  cases hroot with
                  | inl hnat => cases hnat with | intro _ h1 => cases h1 with | intro _ h2 =>
                      exact False.elim (tyConv_tconst_tarr_false h2.1.symm)
                  | inr hother =>
                      cases hother with
                      | inl harr =>
                          cases harr with | intro a1 ha1 => cases ha1 with | intro b1 hb1 =>
                            have hinj := tyConv_tarr_inj hb1.1
                            have hweq : w = FTerm.lam a (ITerm.binOp op b
                                (FTerm.app (FTerm.tmShift s1) (FTerm.var 0))
                                (FTerm.app (FTerm.tmShift s2) (FTerm.var 0))) := by
                              rw [hb1.2, fterm_lam_tyConv hinj.1.symm, iterm_binOp_tyConv op hinj.2.symm]
                            rw [hweq]; apply (lemmaA_8_lam_iff hX hY).mpr; refine And.intro ?_ ?_
                            . have hst0 := hw; rw [hweq] at hst0
                              exact lemma4_3_istep_subject_reduction
                                (isClosedITerm_binOp (HasKind.tarr hka hkb) h1'.1 h2'.1) hst0 (ctxWF_nil [])
                            . intro u hu
                              rw [fterm_tmSubst1_binOp, fterm_tmSubst1_app, fterm_tmSubst1_app,
                                fterm_tmSubst1_tmShift, fterm_tmSubst1_tmShift, fterm_tmSubst1_var0]
                              exact hY.2.2.2.2.1 op _ _ (h1'.2 u hu) (h2'.2 u hu)
                      | inr hfa => cases hfa with | intro _ hk => cases hk with | intro _ hs =>
                          exact False.elim (tyConv_tarr_tforall_false hs.1)
    exact haux t1 (hprop1 t1 h1) t2 (hprop1 t2 h2) h1 h2
  have hprop5 : forall t, IsClosedITerm t ITy.nat -> ISN t ->
      arrCand a X b Y (ITerm.lift (.tarr a b) t) := by
    intro t hty hsn
    induction hsn with | intro s hacc ih =>
      apply hprop3 _ (isClosedITerm_lift (HasKind.tarr hka hkb) hty) (neutral_lift (.tarr a b) s)
      intro w hw
      cases istep_lift_inv hw with
      | inl hs => cases hs with | intro s' hs' =>
          rw [hs'.2]; exact ih s' hs'.1 (lemma4_3_istep_subject_reduction hty hs'.1 (ctxWF_nil []))
      | inr hr =>
          cases hr with
          | inl hnat => exact False.elim (tyConv_tconst_tarr_false hnat.1.symm)
          | inr hother =>
              cases hother with
              | inl harr =>
                  cases harr with | intro a1 ha1 => cases ha1 with | intro b1 hb1 =>
                    have hinj := tyConv_tarr_inj hb1.1
                    have hweq : w = FTerm.lam a (ITerm.lift b (FTerm.tmShift s)) := by
                      rw [hb1.2, fterm_lam_tyConv hinj.1.symm, iterm_lift_tyConv hinj.2.symm]
                    rw [hweq]; apply (lemmaA_8_lam_iff hX hY).mpr; refine And.intro ?_ ?_
                    . have hst0 := hw; rw [hweq] at hst0
                      exact lemma4_3_istep_subject_reduction
                        (isClosedITerm_lift (HasKind.tarr hka hkb) hty) hst0 (ctxWF_nil [])
                    . intro u _
                      rw [fterm_tmSubst1_lift, fterm_tmSubst1_tmShift]
                      exact hY.2.2.2.2.2.1 s hty (Acc.intro s hacc)
              | inr hfa => cases hfa with | intro _ hk => cases hk with | intro _ hs =>
                  exact False.elim (tyConv_tarr_tforall_false hs.1)
  have hprop6 : forall t, arrCand a X b Y t -> ISN (ITerm.flatten (.tarr a b) t) := by
    intro t ht; have hsn := hprop1 t ht
    induction hsn with | intro s _ ih =>
      apply Acc.intro; intro w hw
      cases istep_flatten_inv hw with
      | inl hs => cases hs with | intro s' hs' => rw [hs'.2]; exact ih s' hs'.1 (hprop2 s s' ht hs'.1)
      | inr hr =>
          cases hr with
          | inl hnat => exact False.elim (tyConv_tconst_tarr_false hnat.1.symm)
          | inr hother =>
              cases hother with
              | inl harr =>
                  cases harr with | intro a1 ha1 => cases ha1 with | intro b1 hb1 =>
                    have hinj := tyConv_tarr_inj hb1.1
                    have hweq : w = ITerm.flatten b (FTerm.app s (ITerm.lift a (ITerm.natLit 0))) := by
                      rw [hb1.2, iterm_flatten_tyConv hinj.2.symm, iterm_lift_tyConv hinj.1.symm]
                    rw [hweq]; exact hY.2.2.2.2.2.2 _ (ht.2 _ (isCand_star_lift0 hX))
              | inr hfa => cases hfa with | intro _ hk => cases hk with | intro _ hs =>
                  exact False.elim (tyConv_tarr_tforall_false hs.1)
  exact And.intro (fun _ ht => ht.1)
    (And.intro hprop1 (And.intro hprop2 (And.intro hprop3
      (And.intro hprop4 (And.intro hprop5 hprop6)))))

/-- Universal-case core of Lemma A.9: `forallCand k bodyTy F` is a candidate of
`forall k. bodyTy`. -/
theorem isCand_forallCand {k : Kind} {bodyTy : ITy}
    {F : ITy -> CandCarrier k -> ITerm -> Prop}
    (hkbody : HasKind interpSig [k] bodyTy .star)
    (hF : forall phi X, HasKind interpSig [] phi k -> IsCand k phi X ->
      IsCand .star (tySubst1 bodyTy phi) (F phi X)) :
    IsCand .star (.tforall k bodyTy) (forallCand k bodyTy F) := by
  have hkfa : HasKind interpSig [] (.tforall k bodyTy) .star := HasKind.tforall hkbody
  have hprop1 : forall t, forallCand k bodyTy F t -> ISN t := fun t ht =>
    isn_of_tappL ((hF _ _ (hasKind_chi k []) (chiCand_isCand k)).2.1 _
      (ht.2 (chi interpSig k) (chiCand k) (hasKind_chi k []) (chiCand_isCand k)))
  have hprop2 : forall t t', forallCand k bodyTy F t -> IStep t t' ->
      forallCand k bodyTy F t' := fun _ _ ht hst =>
    And.intro (lemma4_3_istep_subject_reduction ht.1 hst (ctxWF_nil []))
      (fun phi X hk hX => (hF phi X hk hX).2.2.1 _ _ (ht.2 phi X hk hX) (istep_tappL phi hst))
  have hprop3 : forall t, IsClosedITerm t (.tforall k bodyTy) -> Neutral t ->
      (forall t', IStep t t' -> forallCand k bodyTy F t') -> forallCand k bodyTy F t := by
    intro t hty hneu hall; refine And.intro hty ?_; intro phi X hk hX
    apply (hF phi X hk hX).2.2.2.1 _ (fterm_hasType_tapp hty hk) (neutral_tapp hneu phi)
    intro w hw; cases istep_tapp_of_neutral hneu hw with | intro t1 ht1 =>
      rw [ht1.2]; exact (hall t1 ht1.1).2 phi X hk hX
  have hprop4 : forall op t1 t2, forallCand k bodyTy F t1 -> forallCand k bodyTy F t2 ->
      forallCand k bodyTy F (ITerm.binOp op (.tforall k bodyTy) t1 t2) := by
    intro op t1 t2 h1 h2
    have haux : forall s1, ISN s1 -> forall s2, ISN s2 ->
        forallCand k bodyTy F s1 -> forallCand k bodyTy F s2 ->
        forallCand k bodyTy F (ITerm.binOp op (.tforall k bodyTy) s1 s2) := by
      intro s1 hs1; induction hs1 with | intro s1 _ ih1 =>
        intro s2 hs2; induction hs2 with | intro s2 hacc2 ih2 =>
          intro h1' h2'
          apply hprop3 _ (isClosedITerm_binOp hkfa h1'.1 h2'.1)
            (neutral_binOp op (.tforall k bodyTy) s1 s2)
          intro w hw
          cases istep_binOp_inv hw with
          | inl hs => cases hs with | intro s1' hs' =>
              rw [hs'.2]; exact ih1 s1' hs'.1 s2 (Acc.intro s2 hacc2) (hprop2 s1 s1' h1' hs'.1) h2'
          | inr hr =>
              cases hr with
              | inl hs => cases hs with | intro s2' hs' =>
                  rw [hs'.2]; exact ih2 s2' hs'.1 h1' (hprop2 s2 s2' h2' hs'.1)
              | inr hroot =>
                  cases hroot with
                  | inl hnat => cases hnat with | intro _ h1 => cases h1 with | intro _ h2 =>
                      exact False.elim (tyConv_tconst_tforall_false h2.1.symm)
                  | inr hother =>
                      cases hother with
                      | inl harr => cases harr with | intro _ ha => cases ha with | intro _ hb =>
                          exact False.elim (tyConv_tarr_tforall_false hb.1.symm)
                      | inr hfa =>
                          cases hfa with | intro k1 hk1 => cases hk1 with | intro b1 hb1 =>
                            have hinj := tyConv_tforall_inj hb1.1; cases hinj.1
                            have hweq : w = FTerm.tlam k (ITerm.binOp op bodyTy
                                (FTerm.tapp (FTerm.tmTyShift s1) (.tvar 0))
                                (FTerm.tapp (FTerm.tmTyShift s2) (.tvar 0))) := by
                              rw [hb1.2]; exact congrArg (FTerm.tlam k) (iterm_binOp_tyConv op hinj.2.symm _ _)
                            rw [hweq]; apply (lemmaA_8_tlam_iff hF).mpr; refine And.intro ?_ ?_
                            . have hst0 := hw; rw [hweq] at hst0
                              exact lemma4_3_istep_subject_reduction
                                (isClosedITerm_binOp hkfa h1'.1 h2'.1) hst0 (ctxWF_nil [])
                            . intro phi X hkp hX
                              rw [fterm_tmTySubst1_binOp, fterm_tmTySubst1_tapp, fterm_tmTySubst1_tapp,
                                fterm_tmTySubst1_tmTyShift, fterm_tmTySubst1_tmTyShift]
                              exact (hF phi X hkp hX).2.2.2.2.1 op _ _
                                (h1'.2 phi X hkp hX) (h2'.2 phi X hkp hX)
    exact haux t1 (hprop1 t1 h1) t2 (hprop1 t2 h2) h1 h2
  have hprop5 : forall t, IsClosedITerm t ITy.nat -> ISN t ->
      forallCand k bodyTy F (ITerm.lift (.tforall k bodyTy) t) := by
    intro t hty hsn
    induction hsn with | intro s hacc ih =>
      apply hprop3 _ (isClosedITerm_lift hkfa hty) (neutral_lift (.tforall k bodyTy) s)
      intro w hw
      cases istep_lift_inv hw with
      | inl hs => cases hs with | intro s' hs' =>
          rw [hs'.2]; exact ih s' hs'.1 (lemma4_3_istep_subject_reduction hty hs'.1 (ctxWF_nil []))
      | inr hr =>
          cases hr with
          | inl hnat => exact False.elim (tyConv_tconst_tforall_false hnat.1.symm)
          | inr hother =>
              cases hother with
              | inl harr => cases harr with | intro _ ha => cases ha with | intro _ hb =>
                  exact False.elim (tyConv_tarr_tforall_false hb.1.symm)
              | inr hfa =>
                  cases hfa with | intro k1 hk1 => cases hk1 with | intro b1 hb1 =>
                    have hinj := tyConv_tforall_inj hb1.1; cases hinj.1
                    have hweq : w = FTerm.tlam k (ITerm.lift bodyTy (FTerm.tmTyShift s)) := by
                      rw [hb1.2]; exact congrArg (FTerm.tlam k) (iterm_lift_tyConv hinj.2.symm _)
                    rw [hweq]; apply (lemmaA_8_tlam_iff hF).mpr; refine And.intro ?_ ?_
                    . have hst0 := hw; rw [hweq] at hst0
                      exact lemma4_3_istep_subject_reduction
                        (isClosedITerm_lift hkfa hty) hst0 (ctxWF_nil [])
                    . intro phi X hkp hX
                      rw [fterm_tmTySubst1_lift, fterm_tmTySubst1_tmTyShift]
                      exact (hF phi X hkp hX).2.2.2.2.2.1 s hty (Acc.intro s hacc)
  have hprop6 : forall t, forallCand k bodyTy F t ->
      ISN (ITerm.flatten (.tforall k bodyTy) t) := by
    intro t ht; have hsn := hprop1 t ht
    induction hsn with | intro s _ ih =>
      apply Acc.intro; intro w hw
      cases istep_flatten_inv hw with
      | inl hs => cases hs with | intro s' hs' => rw [hs'.2]; exact ih s' hs'.1 (hprop2 s s' ht hs'.1)
      | inr hr =>
          cases hr with
          | inl hnat => exact False.elim (tyConv_tconst_tforall_false hnat.1.symm)
          | inr hother =>
              cases hother with
              | inl harr => cases harr with | intro _ ha => cases ha with | intro _ hb =>
                  exact False.elim (tyConv_tarr_tforall_false hb.1.symm)
              | inr hfa =>
                  cases hfa with | intro k1 hk1 => cases hk1 with | intro b1 hb1 =>
                    have hinj := tyConv_tforall_inj hb1.1; cases hinj.1
                    have hweq : w = ITerm.flatten (tySubst1 bodyTy (chi interpSig k))
                        (FTerm.tapp s (chi interpSig k)) := by
                      rw [hb1.2, iterm_flatten_tyConv (tyConv_tySubst1 hinj.2.symm (Conv.refl _))]
                    rw [hweq]
                    exact (hF _ _ (hasKind_chi k []) (chiCand_isCand k)).2.2.2.2.2.2 _
                      (ht.2 (chi interpSig k) (chiCand k) (hasKind_chi k []) (chiCand_isCand k))
  exact And.intro (fun _ ht => ht.1)
    (And.intro hprop1 (And.intro hprop2 (And.intro hprop3
      (And.intro hprop4 (And.intro hprop5 hprop6)))))

/-- Simultaneous proof of **Lemma A.9** (`interpTy` produces a valid candidate) and extensional
congruence of `interpTy` under `TyConv` on `omega` and `CandEquiv` on `xi`. -/
theorem lemmaA_9_and_ext {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) :
    (forall (omega : Nat -> ITy) (xi : (i : Nat) -> CandCarrier (listGetKind Delta i)),
      ClosedTyEnv Delta omega -> IsCandEnv Delta omega xi ->
      IsCand k (tySubst omega sigma) (interpTy Delta sigma k omega xi)) /\
    (forall (omega1 omega2 : Nat -> ITy)
      (xi1 xi2 : (i : Nat) -> CandCarrier (listGetKind Delta i)),
      ClosedTyEnv Delta omega1 -> ClosedTyEnv Delta omega2 ->
      IsCandEnv Delta omega1 xi1 -> IsCandEnv Delta omega2 xi2 ->
      (forall i ki, ctxGet Delta i = some ki -> TyConv interpSig (omega1 i) (omega2 i)) ->
      (forall i ki, ctxGet Delta i = some ki ->
        CandEquiv (listGetKind Delta i) (xi1 i) (xi2 i)) ->
      CandEquiv k (interpTy Delta sigma k omega1 xi1) (interpTy Delta sigma k omega2 xi2)) := by
  induction hk with
  | @tvar D i k' hg =>
      have hlk : listGetKind D i = k' := listGetKind_eq_of_ctxGet D i k' hg
      constructor
      . intro omega xi _ hxi
        have hcand := hxi i k' hg
        simp only [tySubst, interpTy]; cases hlk; rw [castCand_self]; exact hcand
      . intro _ _ xi1 xi2 _ _ _ _ _ hxi_eq
        have heq := hxi_eq i k' hg
        simp only [interpTy]; cases hlk; rw [castCand_self, castCand_self]; exact heq
  | tconst c =>
      cases c; exact And.intro (fun _ _ _ _ => lemmaA_6_natCand) (fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl)
  | @tarr D a b ha hb iha ihb =>
      constructor
      . intro omega xi ho hx
        exact isCand_arrCand (hasKind_tySubst ha ho) (hasKind_tySubst hb ho)
          (iha.1 omega xi ho hx) (ihb.1 omega xi ho hx)
      . intro o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe
        have hca := tyConv_tySubst_agree_ctx ha hoc
        have hcb := tyConv_tySubst_agree_ctx hb hoc
        have hk1 := HasKind.tarr (hasKind_tySubst ha ho1) (hasKind_tySubst hb ho1)
        have hk2 := HasKind.tarr (hasKind_tySubst ha ho2) (hasKind_tySubst hb ho2)
        have hea := iha.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe
        have heb := ihb.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe
        intro t
        exact Iff.intro
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr hca hcb) hk2)
            (fun s hs => (heb _).mp (ht.2 s ((hea s).mpr hs))))
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr hca.symm hcb.symm) hk1)
            (fun s hs => (heb _).mpr (ht.2 s ((hea s).mp hs))))
  | @tforall D k0 body hbody ihbody =>
      constructor
      . intro omega xi ho hx
        have hkbody : HasKind interpSig [k0] (tySubst (upTySubst omega) body) .star :=
          hasKind_tySubst hbody (fun i ki hg => by
            cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (ho j ki hg))
        apply isCand_forallCand hkbody
        intro phi X hkp hX; rw [tySubst1_upTySubst]
        exact ihbody.1 (consTy phi omega) (consCand k0 D X xi)
          (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX)
      . intro o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe
        have hcb : TyConv interpSig (tySubst (upTySubst o1) body) (tySubst (upTySubst o2) body) :=
          tyConv_tySubst_agree_ctx hbody (fun i ki hg => by
            cases i with | zero => exact Conv.refl _ | succ j => exact tyConv_tyRename (fun x => x + 1) (hoc j ki hg))
        have hk1 : HasKind interpSig [] (.tforall k0 (tySubst (upTySubst o1) body)) .star :=
          HasKind.tforall (hasKind_tySubst hbody (fun i ki hg => by
            cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (ho1 j ki hg)))
        have hk2 : HasKind interpSig [] (.tforall k0 (tySubst (upTySubst o2) body)) .star :=
          HasKind.tforall (hasKind_tySubst hbody (fun i ki hg => by
            cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (ho2 j ki hg)))
        have hsub : forall phi X (hkp : HasKind interpSig [] phi k0) (hX : IsCand k0 phi X),
            CandEquiv .star
              (interpTy (k0 :: D) body .star (consTy phi o1) (consCand k0 D X x1))
              (interpTy (k0 :: D) body .star (consTy phi o2) (consCand k0 D X x2)) :=
          fun phi X hkp hX => ihbody.2 (consTy phi o1) (consTy phi o2)
            (consCand k0 D X x1) (consCand k0 D X x2)
            (closedTyEnv_cons ho1 hkp) (closedTyEnv_cons ho2 hkp)
            (isCandEnv_cons hx1 hX) (isCandEnv_cons hx2 hX)
            (fun i ki hg => by cases i with | zero => exact Conv.refl _ | succ j => exact hoc j ki hg)
            (fun i ki hg => by cases i with | zero => exact candEquiv_refl_of_isCand hX | succ j => exact hxe j ki hg)
        intro t
        exact Iff.intro
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tforall hcb) hk2)
            (fun phi X hkp hX => (hsub phi X hkp hX _).mp (ht.2 phi X hkp hX)))
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tforall hcb.symm) hk1)
            (fun phi X hkp hX => (hsub phi X hkp hX _).mpr (ht.2 phi X hkp hX)))
  | @tapp D f a k1 k2 hf ha ihf iha =>
      have hkf : inferKindTotal D f = .arrow k1 k2 := inferKindTotal_eq_of_hasKind hf
      constructor
      . intro omega xi ho hx
        simp only [tySubst, interpTy, hkf, castCand_self]
        exact (ihf.1 omega xi ho hx).1 (tySubst omega a) (interpTy D a k1 omega xi)
          (hasKind_tySubst ha ho) (iha.1 omega xi ho hx)
      . intro o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe
        simp only [interpTy, hkf, castCand_self]
        exact (ihf.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe)
          (tySubst o1 a) (tySubst o2 a) (interpTy D a k1 o1 x1) (interpTy D a k1 o2 x2)
          (hasKind_tySubst ha ho1) (hasKind_tySubst ha ho2) (tyConv_tySubst_agree_ctx ha hoc)
          (iha.1 o1 x1 ho1 hx1) (iha.1 o2 x2 ho2 hx2) (iha.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe)
  | @tlam D k1 k2 body hbody ihbody =>
      constructor
      . intro omega xi ho hx
        refine And.intro ?_ ?_
        . intro psi X hkpsi hX
          simp only [interpTy, castCand_self]
          have hcand := ihbody.1 (consTy psi omega) (consCand k1 D X xi)
            (closedTyEnv_cons ho hkpsi) (isCandEnv_cons hx hX)
          have hbeta : TyConv interpSig
              (.tapp (.tlam k1 (tySubst (upTySubst omega) body)) psi)
              (tySubst (consTy psi omega) body) := by
            rw [<- tySubst1_upTySubst omega body psi]
            exact Conv.of_redStar (RedStar.single (TyBeta.beta _ _ _))
          exact (lemmaA_4_isCand_tyConv k2 hbeta
            (HasKind.tapp (hasKind_tySubst (HasKind.tlam hbody) ho) hkpsi)
            (hasKind_tySubst hbody (closedTyEnv_cons ho hkpsi))).mpr hcand
        . intro s1 s2 X1 X2 hks1 hks2 hc hX1 hX2 hXeq
          simp only [interpTy, castCand_self]
          exact ihbody.2 (consTy s1 omega) (consTy s2 omega)
            (consCand k1 D X1 xi) (consCand k1 D X2 xi)
            (closedTyEnv_cons ho hks1) (closedTyEnv_cons ho hks2)
            (isCandEnv_cons hx hX1) (isCandEnv_cons hx hX2)
            (fun i _ _ => by cases i with | zero => exact hc | succ _ => exact Conv.refl _)
            (fun i ki hg => by
              cases i with
              | zero => exact hXeq
              | succ j => exact candEquiv_refl_of_isCand (hx j ki hg))
      . intro o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxe s1 s2 X1 X2 hks1 hks2 hc hX1 hX2 hXeq
        simp only [interpTy, castCand_self]
        exact ihbody.2 (consTy s1 o1) (consTy s2 o2)
          (consCand k1 D X1 x1) (consCand k1 D X2 x2)
          (closedTyEnv_cons ho1 hks1) (closedTyEnv_cons ho2 hks2)
          (isCandEnv_cons hx1 hX1) (isCandEnv_cons hx2 hX2)
          (fun i ki hg => by cases i with | zero => exact hc | succ j => exact hoc j ki hg)
          (fun i ki hg => by cases i with | zero => exact hXeq | succ j => exact hxe j ki hg)

/-- **Lemma A.9 (Czajka & Kop 2019, Appendix A.1):** For every well-kinded type constructor
`Delta |- sigma : k`, closed `omega` for `Delta`, and `omega`-valuation `xi`,
`interpTy Delta sigma k omega xi` is a candidate of `tySubst omega sigma`. -/
theorem lemmaA_9_interpTy_isCand {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (homega : ClosedTyEnv Delta omega) (hxi : IsCandEnv Delta omega xi) :
    IsCand k (tySubst omega sigma) (interpTy Delta sigma k omega xi) :=
  (lemmaA_9_and_ext hk).1 omega xi homega hxi

/-- Extensional congruence of `interpTy` under `TyConv` on `omega` and `CandEquiv` on `xi`. -/
theorem interpTy_ext {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k)
    {omega1 omega2 : Nat -> ITy}
    {xi1 xi2 : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho1 : ClosedTyEnv Delta omega1) (ho2 : ClosedTyEnv Delta omega2)
    (hx1 : IsCandEnv Delta omega1 xi1) (hx2 : IsCandEnv Delta omega2 xi2)
    (hoconv : forall i ki, ctxGet Delta i = some ki -> TyConv interpSig (omega1 i) (omega2 i))
    (hxieq : forall i ki, ctxGet Delta i = some ki ->
      CandEquiv (listGetKind Delta i) (xi1 i) (xi2 i)) :
    CandEquiv k (interpTy Delta sigma k omega1 xi1) (interpTy Delta sigma k omega2 xi2) :=
  (lemmaA_9_and_ext hk).2 omega1 omega2 xi1 xi2 ho1 ho2 hx1 hx2 hoconv hxieq

/-- **Lemma A.10 (Czajka & Kop 2019, Appendix A.1):** The binary operator constants `plus` and
`mult` belong to `[[forall alpha. alpha -> alpha -> alpha]]`. -/
theorem lemmaA_10_binOp (op : BinOp) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CandCarrier (listGetKind [] i)) :
    interpTy [] (interpSymType op.toSym) .star omega xi (FTerm.const op.toSym) := by
  have hc : IsClosedITerm (FTerm.const op.toSym)
      (.tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0)))) := by
    cases op with
    | plus => exact Exists.intro (.const .plus) (And.intro rfl (HasType.const (F := interpTermSig) .plus))
    | mult => exact Exists.intro (.const .mult) (And.intro rfl (HasType.const (F := interpTermSig) .mult))
  have hsym : interpSymType op.toSym =
      .tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0))) := by cases op <;> rfl
  rw [hsym]
  refine And.intro hc ?_; intro phi X hkp hX
  have htapp := fterm_hasType_tapp hc hkp
  refine And.intro htapp ?_; intro t1 ht1
  refine And.intro (fterm_hasType_app htapp (hX.1 t1 ht1)) ?_; intro t2 ht2
  exact hX.2.2.2.2.1 op t1 t2 ht1 ht2

/-- **Lemma A.11 (Czajka & Kop 2019, Appendix A.1):** `lift` belongs to
`[[forall alpha. nat -> alpha]]`. -/
theorem lemmaA_11_lift (omega : Nat -> ITy)
    (xi : (i : Nat) -> CandCarrier (listGetKind [] i)) :
    interpTy [] (interpSymType .lift) .star omega xi (FTerm.const .lift) := by
  have hc : IsClosedITerm (FTerm.const InterpSym.lift)
      (.tforall .star (.tarr ITy.nat (.tvar 0))) :=
    Exists.intro (.const .lift) (And.intro rfl (HasType.const (F := interpTermSig) .lift))
  refine And.intro hc ?_; intro phi X hkp hX
  exact And.intro (fterm_hasType_tapp hc hkp) (fun t ht => hX.2.2.2.2.2.1 t ht.1 ht.2)

/-- **Lemma A.12 (Czajka & Kop 2019, Appendix A.1):** `flatten` belongs to
`[[forall alpha. alpha -> nat]]`. -/
theorem lemmaA_12_flatten (omega : Nat -> ITy)
    (xi : (i : Nat) -> CandCarrier (listGetKind [] i)) :
    interpTy [] (interpSymType .flatten) .star omega xi (FTerm.const .flatten) := by
  have hc : IsClosedITerm (FTerm.const InterpSym.flatten)
      (.tforall .star (.tarr (.tvar 0) ITy.nat)) :=
    Exists.intro (.const .flatten) (And.intro rfl (HasType.const (F := interpTermSig) .flatten))
  refine And.intro hc ?_; intro phi X hkp hX
  exact And.intro (fterm_hasType_tapp hc hkp)
    (fun t ht => And.intro (isClosedITerm_flatten hkp (hX.1 t ht)) (hX.2.2.2.2.2.2 t ht))

/-- Transporting a valid candidate across equal kinds via `castCand` preserves `IsCand`. -/
theorem isCand_castCand {k1 k2 : Kind} (hk : k1 = k2) {tau : ITy} {X : CandCarrier k1}
    (hX : IsCand k1 tau X) : IsCand k2 tau (castCand k1 k2 X) := by
  subst hk; rw [castCand_self]; exact hX

/-- Double `castCand` transport across equal kinds is `CandEquiv` to direct transport. -/
theorem candEquiv_castCand_both {k1 k2 k3 : Kind} (h1 : k1 = k3) (h2 : k2 = k3)
    {tau : ITy} {X : CandCarrier k1} (hX : IsCand k1 tau X) :
    CandEquiv k3 (castCand k1 k3 X) (castCand k2 k3 (castCand k1 k2 X)) := by
  subst h1; subst h2; rw [castCand_self, castCand_self]
  exact candEquiv_refl_of_isCand hX

/-- Renaming/weakening commutation for `interpTy`, preparing Lemmas A.13 and A.16. -/
theorem interpTy_tyRename {Delta Delta' : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) {rho : Nat -> Nat}
    (hrho : forall i ki, ctxGet Delta i = some ki -> ctxGet Delta' (rho i) = some ki)
    {omega' : Nat -> ITy} {xi' : (i : Nat) -> CandCarrier (listGetKind Delta' i)}
    (ho' : ClosedTyEnv Delta' omega') (hx' : IsCandEnv Delta' omega' xi') :
    CandEquiv k
      (interpTy Delta' (tyRename rho sigma) k omega' xi')
      (interpTy Delta sigma k (fun i => omega' (rho i))
        (fun i => castCand (listGetKind Delta' (rho i)) (listGetKind Delta i) (xi' (rho i)))) := by
  have ho_sub : ClosedTyEnv Delta (fun i => omega' (rho i)) :=
    fun i ki hg => ho' (rho i) ki (hrho i ki hg)
  have hx_sub : IsCandEnv Delta (fun i => omega' (rho i))
      (fun i => castCand (listGetKind Delta' (rho i)) (listGetKind Delta i) (xi' (rho i))) :=
    fun i ki hg => isCand_castCand
      ((listGetKind_eq_of_ctxGet Delta' (rho i) ki (hrho i ki hg)).trans
        (listGetKind_eq_of_ctxGet Delta i ki hg).symm)
      (hx' (rho i) ki (hrho i ki hg))
  induction hk generalizing Delta' rho omega' xi' with
  | @tvar D i ki hg =>
      exact candEquiv_castCand_both
        (listGetKind_eq_of_ctxGet Delta' (rho i) ki (hrho i ki hg))
        (listGetKind_eq_of_ctxGet D i ki hg)
        (hx' (rho i) ki (hrho i ki hg))
  | tconst c => cases c; exact fun _ => Iff.rfl
  | @tarr D a b ha hb iha ihb =>
      have hea := iha hrho ho' hx' ho_sub hx_sub
      have heb := ihb hrho ho' hx' ho_sub hx_sub
      have hsuba := tySubst_tyRename omega' rho a
      have hsubb := tySubst_tyRename omega' rho b
      intro t
      show arrCand (tySubst omega' (tyRename rho a)) _ (tySubst omega' (tyRename rho b)) _ t <->
        arrCand (tySubst (fun i => omega' (rho i)) a) _ (tySubst (fun i => omega' (rho i)) b) _ t
      rw [hsuba, hsubb]
      exact Iff.intro
        (fun ht => And.intro ht.1 (fun s hs => (heb _).mp (ht.2 s ((hea s).mpr hs))))
        (fun ht => And.intro ht.1 (fun s hs => (heb _).mpr (ht.2 s ((hea s).mp hs))))
  | @tforall D k0 body hbody ihbody =>
      have hsub : tySubst (upTySubst omega') (tyRename (upRen rho) body) =
          tySubst (upTySubst (fun i => omega' (rho i))) body := by
        rw [tySubst_tyRename]; congr 1; funext i; cases i <;> rfl
      have haux : forall phi X (hkp : HasKind interpSig [] phi k0) (hX : IsCand k0 phi X),
          CandEquiv .star
            (interpTy (k0 :: Delta') (tyRename (upRen rho) body) .star
              (consTy phi omega') (consCand k0 Delta' X xi'))
            (interpTy (k0 :: D) body .star (consTy phi (fun i => omega' (rho i)))
              (consCand k0 D X
                (fun i => castCand (listGetKind Delta' (rho i)) (listGetKind D i) (xi' (rho i))))) := by
        intro phi X hkp hX
        have ho_u : ClosedTyEnv (k0 :: D) (fun i => consTy phi omega' (upRen rho i)) := fun i ki hg => by
          cases i with | zero => cases Option.some.inj hg; exact hkp | succ j => exact ho' (rho j) ki (hrho j ki hg)
        have hx_u : IsCandEnv (k0 :: D) (fun i => consTy phi omega' (upRen rho i))
            (fun i => castCand (listGetKind (k0 :: Delta') (upRen rho i)) (listGetKind (k0 :: D) i)
              (consCand k0 Delta' X xi' (upRen rho i))) := fun i ki hg => by
          cases i with
          | zero => simp only [upRen, listGetKind, consTy, consCand, castCand_self]; exact hX
          | succ j => exact hx_sub j ki hg
        have hstep := ihbody (Delta' := k0 :: Delta') (rho := upRen rho)
          (fun i ki hg => by cases i with | zero => exact hg | succ j => exact hrho j ki hg)
          (closedTyEnv_cons ho' hkp) (isCandEnv_cons hx' hX) ho_u hx_u
        have hce := interpTy_ext hbody ho_u (closedTyEnv_cons ho_sub hkp) hx_u
          (isCandEnv_cons hx_sub hX)
          (fun i _ _ => by cases i <;> exact Conv.refl _)
          (fun i ki hg => by
            cases i with
            | zero => simp only [upRen, listGetKind, consCand, castCand_self]; exact candEquiv_refl_of_isCand hX
            | succ j => exact candEquiv_refl_of_isCand (hx_sub j ki hg))
        exact candEquiv_trans hstep hce
      intro t
      show forallCand k0 (tySubst (upTySubst omega') (tyRename (upRen rho) body)) _ t <->
        forallCand k0 (tySubst (upTySubst (fun i => omega' (rho i))) body) _ t
      rw [hsub]
      exact Iff.intro
        (fun ht => And.intro ht.1 (fun phi X hkp hX => (haux phi X hkp hX _).mp (ht.2 phi X hkp hX)))
        (fun ht => And.intro ht.1 (fun phi X hkp hX => (haux phi X hkp hX _).mpr (ht.2 phi X hkp hX)))
  | @tapp D f a k1 k2 hf ha ihf iha =>
      have hkf := inferKindTotal_eq_of_hasKind hf
      have hkf' := inferKindTotal_eq_of_hasKind (hasKind_tyRename hf hrho)
      have hsuba := tySubst_tyRename omega' rho a
      simp only [tyRename, interpTy, hkf, hkf', castCand_self, hsuba]
      exact (ihf hrho ho' hx' ho_sub hx_sub) _ _ _ _
        (hasKind_tySubst ha ho_sub) (hasKind_tySubst ha ho_sub) (Conv.refl _)
        (by rw [<- hsuba]; exact lemmaA_9_interpTy_isCand (hasKind_tyRename ha hrho) ho' hx')
        (lemmaA_9_interpTy_isCand ha ho_sub hx_sub) (iha hrho ho' hx' ho_sub hx_sub)
  | @tlam D k1 k2 body hbody ihbody =>
      intro s1 s2 X1 X2 hks1 hks2 hc hX1 hX2 hXeq
      simp only [tyRename, interpTy, castCand_self]
      have ho_u : ClosedTyEnv (k1 :: D) (fun i => consTy s1 omega' (upRen rho i)) := fun i ki hg => by
        cases i with | zero => cases Option.some.inj hg; exact hks1 | succ j => exact ho' (rho j) ki (hrho j ki hg)
      have hx_u : IsCandEnv (k1 :: D) (fun i => consTy s1 omega' (upRen rho i))
          (fun i => castCand (listGetKind (k1 :: Delta') (upRen rho i)) (listGetKind (k1 :: D) i)
            (consCand k1 Delta' X1 xi' (upRen rho i))) := fun i ki hg => by
        cases i with
        | zero => simp only [upRen, listGetKind, consTy, consCand, castCand_self]; exact hX1
        | succ j => exact hx_sub j ki hg
      have hstep := ihbody (Delta' := k1 :: Delta') (rho := upRen rho)
        (fun i ki hg => by cases i with | zero => exact hg | succ j => exact hrho j ki hg)
        (closedTyEnv_cons ho' hks1) (isCandEnv_cons hx' hX1) ho_u hx_u
      have hce := interpTy_ext hbody ho_u (closedTyEnv_cons ho_sub hks2) hx_u
        (isCandEnv_cons hx_sub hX2)
        (fun i _ _ => by cases i with | zero => exact hc | succ _ => exact Conv.refl _)
        (fun i ki hg => by
          cases i with
          | zero => simp only [upRen, listGetKind, consCand, castCand_self]; exact hXeq
          | succ j => exact candEquiv_refl_of_isCand (hx_sub j ki hg))
      exact candEquiv_trans hstep hce

/-- Weakening corollary of `interpTy_tyRename`: `tyShift` ignores the newly pushed binder. -/
theorem interpTy_tyShift {Delta : List Kind} {sigma : ITy} {k k0 : Kind}
    (hk : HasKind interpSig Delta sigma k)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCandEnv Delta omega xi)
    {phi : ITy} {X : CandCarrier k0} (hkp : HasKind interpSig [] phi k0) (hX : IsCand k0 phi X) :
    CandEquiv k
      (interpTy (k0 :: Delta) (tyShift sigma) k (consTy phi omega) (consCand k0 Delta X xi))
      (interpTy Delta sigma k omega xi) := by
  have hren := interpTy_tyRename hk (Delta' := k0 :: Delta) (rho := fun i => i + 1)
    (fun _ _ hg => hg) (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX)
  have hfun : (fun i => castCand (listGetKind (k0 :: Delta) (i + 1)) (listGetKind Delta i)
      (consCand k0 Delta X xi (i + 1))) = xi := by
    funext i; exact castCand_self (listGetKind Delta i) (xi i)
  rw [hfun] at hren; exact hren

/-- Closed-type corollary of `interpTy_tyRename`: closed types are independent of `Delta, omega, xi`. -/
theorem interpTy_closed {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig [] sigma k)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCandEnv Delta omega xi)
    (omega0 : Nat -> ITy) (xi0 : (i : Nat) -> CandCarrier (listGetKind [] i)) :
    CandEquiv k (interpTy Delta sigma k omega xi) (interpTy [] sigma k omega0 xi0) := by
  have hren := interpTy_tyRename hk (Delta' := Delta) (rho := id) (fun _ _ hg => by cases hg) ho hx
  rw [tyRename_id] at hren
  exact candEquiv_trans hren (interpTy_ext hk (fun _ _ hg => by cases hg) (fun _ _ hg => by cases hg)
    (fun _ _ hg => by cases hg) (fun _ _ hg => by cases hg)
    (fun _ _ hg => by cases hg) (fun _ _ hg => by cases hg))

/-- Helper: `tySubst (consTy phi omega) (tyShift t) = tySubst omega t`. -/
theorem tySubst_consTy_tyShift (phi : ITy) (omega : Nat -> ITy) (t : ITy) :
    tySubst (consTy phi omega) (tyShift t) = tySubst omega t := by
  unfold tyShift; rw [tySubst_tyRename]; rfl

/-- Helper: constructing `IsCandEnv` for interpreted type substitutions without dependent rewrites. -/
theorem isCandEnv_tySubst {Delta Delta' : List Kind} {theta : Nat -> ITy}
    (htheta : forall i ki, ctxGet Delta i = some ki -> HasKind interpSig Delta' (theta i) ki)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta' i)}
    (ho : ClosedTyEnv Delta' omega) (hx : IsCandEnv Delta' omega xi) :
    IsCandEnv Delta (fun i => tySubst omega (theta i))
      (fun i => interpTy Delta' (theta i) (listGetKind Delta i) omega xi) := by
  intro i ki hg
  have hkl : HasKind interpSig Delta' (theta i) (listGetKind Delta i) := by
    rw [listGetKind_eq_of_ctxGet Delta i ki hg]; exact htheta i ki hg
  exact lemmaA_9_interpTy_isCand hkl ho hx

/-- **Lemma A.13 (Parallel Type Substitution, Czajka & Kop 2019, Appendix A.1):** Interpreting
`tySubst theta sigma` under `(omega, xi)` is equivalent to interpreting `sigma` under
`(tySubst omega o theta, interpTy o theta)`. -/
theorem lemmaA_13_interpTy_tySubst {Delta Delta' : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) {theta : Nat -> ITy}
    (htheta : forall i ki, ctxGet Delta i = some ki -> HasKind interpSig Delta' (theta i) ki)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta' i)}
    (ho : ClosedTyEnv Delta' omega) (hx : IsCandEnv Delta' omega xi) :
    CandEquiv k
      (interpTy Delta' (tySubst theta sigma) k omega xi)
      (interpTy Delta sigma k (fun i => tySubst omega (theta i))
        (fun i => interpTy Delta' (theta i) (listGetKind Delta i) omega xi)) := by
  have ho' : ClosedTyEnv Delta (fun i => tySubst omega (theta i)) :=
    fun i ki hg => hasKind_tySubst (htheta i ki hg) ho
  have hx' := isCandEnv_tySubst htheta ho hx
  induction hk generalizing Delta' theta omega xi with
  | @tvar D i ki hg =>
      have hl := listGetKind_eq_of_ctxGet D i ki hg
      simp only [tySubst, interpTy]; cases hl; rw [castCand_self]
      exact candEquiv_refl_of_isCand (lemmaA_9_interpTy_isCand (htheta i _ hg) ho hx)
  | tconst c => cases c; exact fun _ => Iff.rfl
  | @tarr D a b ha hb iha ihb =>
      have hea := iha htheta ho hx ho' hx'
      have heb := ihb htheta ho hx ho' hx'
      have hsuba := tySubst_comp omega theta a
      have hsubb := tySubst_comp omega theta b
      intro t
      show arrCand (tySubst omega (tySubst theta a)) _ (tySubst omega (tySubst theta b)) _ t <->
        arrCand (tySubst (fun i => tySubst omega (theta i)) a) _
          (tySubst (fun i => tySubst omega (theta i)) b) _ t
      rw [hsuba, hsubb]
      exact Iff.intro
        (fun ht => And.intro ht.1 (fun s hs => (heb _).mp (ht.2 s ((hea s).mpr hs))))
        (fun ht => And.intro ht.1 (fun s hs => (heb _).mpr (ht.2 s ((hea s).mp hs))))
  | @tforall D k0 body hbody ihbody =>
      have hsub : tySubst (upTySubst omega) (tySubst (upTySubst theta) body) =
          tySubst (upTySubst (fun i => tySubst omega (theta i))) body := by
        rw [tySubst_comp]; congr 1; funext i
        cases i with
        | zero => rfl
        | succ j => simp only [upTySubst, tyShift, tySubst_tyRename, tyRename_tySubst]
      have htheta_up : forall i ki, ctxGet (k0 :: D) i = some ki ->
          HasKind interpSig (k0 :: Delta') (upTySubst theta i) ki := fun i ki hg => by
        cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (htheta j ki hg)
      have haux : forall phi X (hkp : HasKind interpSig [] phi k0) (hX : IsCand k0 phi X),
          CandEquiv .star
            (interpTy (k0 :: Delta') (tySubst (upTySubst theta) body) .star
              (consTy phi omega) (consCand k0 Delta' X xi))
            (interpTy (k0 :: D) body .star
              (consTy phi (fun i => tySubst omega (theta i)))
              (consCand k0 D X (fun i => interpTy Delta' (theta i) (listGetKind D i) omega xi))) := by
        intro phi X hkp hX
        have ho_u : ClosedTyEnv (k0 :: D) (fun i => tySubst (consTy phi omega) (upTySubst theta i)) :=
          fun i ki hg => hasKind_tySubst (htheta_up i ki hg) (closedTyEnv_cons ho hkp)
        have hx_u := isCandEnv_tySubst htheta_up (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX)
        have hih := ihbody (Delta' := k0 :: Delta') (theta := upTySubst theta) htheta_up
          (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX) ho_u hx_u
        have hext := interpTy_ext hbody ho_u (closedTyEnv_cons ho' hkp) hx_u (isCandEnv_cons hx' hX)
          (fun i _ _ => by
            cases i with
            | zero => exact Conv.refl _
            | succ j => simp only [upTySubst, consTy, tySubst_consTy_tyShift]; exact Conv.refl _)
          (fun i ki hg => by
            cases i with
            | zero => simp only [upTySubst, listGetKind, interpTy, consCand, castCand_self]
                      exact candEquiv_refl_of_isCand hX
            | succ j =>
                have hkl : HasKind interpSig Delta' (theta j) (listGetKind D j) := by
                  rw [listGetKind_eq_of_ctxGet D j ki hg]; exact htheta j ki hg
                exact interpTy_tyShift hkl ho hx hkp hX)
        exact candEquiv_trans hih hext
      intro t
      show forallCand k0 (tySubst (upTySubst omega) (tySubst (upTySubst theta) body)) _ t <->
        forallCand k0 (tySubst (upTySubst (fun i => tySubst omega (theta i))) body) _ t
      rw [hsub]
      exact Iff.intro
        (fun ht => And.intro ht.1 (fun phi X hkp hX => (haux phi X hkp hX _).mp (ht.2 phi X hkp hX)))
        (fun ht => And.intro ht.1 (fun phi X hkp hX => (haux phi X hkp hX _).mpr (ht.2 phi X hkp hX)))
  | @tapp D f a k1 k2 hf ha ihf iha =>
      have hkf := inferKindTotal_eq_of_hasKind hf
      have hkf' := inferKindTotal_eq_of_hasKind (hasKind_tySubst hf htheta)
      have hsuba := tySubst_comp omega theta a
      simp only [tySubst, interpTy, hkf, hkf', castCand_self, hsuba]
      exact (ihf htheta ho hx ho' hx') _ _ _ _
        (hasKind_tySubst ha ho') (hasKind_tySubst ha ho') (Conv.refl _)
        (by rw [<- hsuba]; exact lemmaA_9_interpTy_isCand (hasKind_tySubst ha htheta) ho hx)
        (lemmaA_9_interpTy_isCand ha ho' hx') (iha htheta ho hx ho' hx')
  | @tlam D k1 k2 body hbody ihbody =>
      have htheta_up : forall i ki, ctxGet (k1 :: D) i = some ki ->
          HasKind interpSig (k1 :: Delta') (upTySubst theta i) ki := fun i ki hg => by
        cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (htheta j ki hg)
      intro s1 s2 X1 X2 hks1 hks2 hc hX1 hX2 hXeq
      simp only [tySubst, interpTy, castCand_self]
      have ho_u : ClosedTyEnv (k1 :: D) (fun i => tySubst (consTy s1 omega) (upTySubst theta i)) :=
        fun i ki hg => hasKind_tySubst (htheta_up i ki hg) (closedTyEnv_cons ho hks1)
      have hx_u := isCandEnv_tySubst htheta_up (closedTyEnv_cons ho hks1) (isCandEnv_cons hx hX1)
      have hih := ihbody (Delta' := k1 :: Delta') (theta := upTySubst theta) htheta_up
        (closedTyEnv_cons ho hks1) (isCandEnv_cons hx hX1) ho_u hx_u
      have hext := interpTy_ext hbody ho_u (closedTyEnv_cons ho' hks2) hx_u (isCandEnv_cons hx' hX2)
        (fun i _ _ => by
          cases i with
          | zero => exact hc
          | succ j => simp only [upTySubst, consTy, tySubst_consTy_tyShift]; exact Conv.refl _)
        (fun i ki hg => by
          cases i with
          | zero => simp only [upTySubst, listGetKind, interpTy, consCand, castCand_self]; exact hXeq
          | succ j =>
              have hkl : HasKind interpSig Delta' (theta j) (listGetKind D j) := by
                rw [listGetKind_eq_of_ctxGet D j ki hg]; exact htheta j ki hg
              exact interpTy_tyShift hkl ho hx hks1 hX1)
      exact candEquiv_trans hih hext

/-- **Lemma A.13 (Single-Variable Specialization):** `[[sigma[0 := tau]]]^omega_xi` is equivalent
to `[[sigma]]^{omega[0 := omega(tau)]}_{xi[0 := [[tau]]^omega_xi]}`. -/
theorem lemmaA_13_interpTy_tySubst1 {Delta : List Kind} {sigma tau : ITy} {k1 k2 : Kind}
    (hsig : HasKind interpSig (k1 :: Delta) sigma k2)
    (htau : HasKind interpSig Delta tau k1)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCandEnv Delta omega xi) :
    CandEquiv k2
      (interpTy Delta (tySubst1 sigma tau) k2 omega xi)
      (interpTy (k1 :: Delta) sigma k2
        (consTy (tySubst omega tau) omega)
        (consCand k1 Delta (interpTy Delta tau k1 omega xi) xi)) := by
  have htheta : forall i ki, ctxGet (k1 :: Delta) i = some ki ->
      HasKind interpSig Delta (consTy tau TyCon.tvar i) ki := fun i ki hg => by
    cases i with | zero => cases Option.some.inj hg; exact htau | succ j => exact HasKind.tvar hg
  have hpar := lemmaA_13_interpTy_tySubst hsig htheta ho hx
  have hext := interpTy_ext hsig (fun i ki hg => hasKind_tySubst (htheta i ki hg) ho)
    (closedTyEnv_cons ho (hasKind_tySubst htau ho)) (isCandEnv_tySubst htheta ho hx)
    (isCandEnv_cons hx (lemmaA_9_interpTy_isCand htau ho hx))
    (fun i _ _ => by cases i <;> exact Conv.refl _)
    (fun i ki hg => by
      cases i with
      | zero => exact candEquiv_refl_of_isCand (lemmaA_9_interpTy_isCand htau ho hx)
      | succ j =>
          simp only [consTy, listGetKind, interpTy, consCand, castCand_self]
          exact candEquiv_refl_of_isCand (hx j ki hg))
  exact candEquiv_trans hpar hext

/-- **Lemma A.14 (Czajka & Kop 2019, Appendix A.1):** If `t in [[forall (a : k). sigma]]^omega_xi`
and `Delta |- tau : k`, then `t * (tySubst omega tau) in [[sigma[0 := tau]]]^omega_xi`. -/
theorem lemmaA_14_tapp {Delta : List Kind} {sigma tau : ITy} {k : Kind} {t : ITerm}
    (hsig : HasKind interpSig (k :: Delta) sigma .star)
    (htau : HasKind interpSig Delta tau k)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCandEnv Delta omega xi)
    (ht : interpTy Delta (.tforall k sigma) .star omega xi t) :
    interpTy Delta (tySubst1 sigma tau) .star omega xi (FTerm.tapp t (tySubst omega tau)) :=
  (lemmaA_13_interpTy_tySubst1 hsig htau ho hx _).mpr
    (ht.2 (tySubst omega tau) (interpTy Delta tau k omega xi)
      (hasKind_tySubst htau ho) (lemmaA_9_interpTy_isCand htau ho hx))

/-- One-step type beta-invariance of `interpTy` (core step of Lemma A.15). -/
theorem lemmaA_15_interpTy_tyBeta {Delta : List Kind} {s s' : ITy} {k : Kind}
    (hk : HasKind interpSig Delta s k) (hstep : TyBeta interpSig s s')
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCandEnv Delta omega xi) :
    CandEquiv k (interpTy Delta s k omega xi) (interpTy Delta s' k omega xi) := by
  induction hstep generalizing Delta k omega xi with
  | beta k1 body a =>
      cases hk with | tapp hf ha => cases hf with | tlam hbody =>
        have hkf : inferKindTotal Delta (.tlam k1 body) = .arrow k1 k := by
          simp only [inferKindTotal, inferKindTotal_eq_of_hasKind hbody]
        simp only [interpTy, hkf, castCand_self]
        exact candEquiv_symm (lemmaA_13_interpTy_tySubst1 hbody ha ho hx)
  | tarrL ha ih =>
      cases hk with | tarr hka hkb =>
        have hca := Conv.of_redStar (RedStar.single (tyBeta_tySubst omega ha))
        have h1 := HasKind.tarr (hasKind_tySubst hka ho) (hasKind_tySubst hkb ho)
        have h2 := HasKind.tarr (hasKind_tySubst (tyBeta_subject_reduction hka ha) ho) (hasKind_tySubst hkb ho)
        have hea := ih hka ho hx
        intro t
        exact Iff.intro
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr hca (Conv.refl _)) h2)
            (fun u hu => ht.2 u ((hea u).mpr hu)))
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr hca.symm (Conv.refl _)) h1)
            (fun u hu => ht.2 u ((hea u).mp hu)))
  | tarrR hb ih =>
      cases hk with | tarr hka hkb =>
        have hcb := Conv.of_redStar (RedStar.single (tyBeta_tySubst omega hb))
        have h1 := HasKind.tarr (hasKind_tySubst hka ho) (hasKind_tySubst hkb ho)
        have h2 := HasKind.tarr (hasKind_tySubst hka ho) (hasKind_tySubst (tyBeta_subject_reduction hkb hb) ho)
        have heb := ih hkb ho hx
        intro t
        exact Iff.intro
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr (Conv.refl _) hcb) h2)
            (fun u hu => (heb _).mp (ht.2 u hu)))
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr (Conv.refl _) hcb.symm) h1)
            (fun u hu => (heb _).mpr (ht.2 u hu)))
  | @tforall k0 b b' hb ih =>
      cases hk with | tforall hkb =>
        have hcb := Conv.of_redStar (RedStar.single (tyBeta_tySubst (upTySubst omega) hb))
        have hk1 : HasKind interpSig [] (.tforall k0 (tySubst (upTySubst omega) b)) .star :=
          HasKind.tforall (hasKind_tySubst hkb (fun i ki hg => by
            cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (ho j ki hg)))
        have hk2 : HasKind interpSig [] (.tforall k0 (tySubst (upTySubst omega) b')) .star :=
          HasKind.tforall (hasKind_tySubst (tyBeta_subject_reduction hkb hb) (fun i ki hg => by
            cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (ho j ki hg)))
        intro t
        exact Iff.intro
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tforall hcb) hk2)
            (fun phi X hkp hX => (ih hkb (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX) _).mp (ht.2 phi X hkp hX)))
          (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tforall hcb.symm) hk1)
            (fun phi X hkp hX => (ih hkb (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX) _).mpr (ht.2 phi X hkp hX)))
  | tappL hf ih =>
      cases hk with | tapp hkf hka =>
        have h1 := inferKindTotal_eq_of_hasKind hkf
        have h2 := inferKindTotal_eq_of_hasKind (tyBeta_subject_reduction hkf hf)
        simp only [interpTy, h1, h2, castCand_self]
        have hca := lemmaA_9_interpTy_isCand hka ho hx
        exact (ih hkf ho hx) _ _ _ _ (hasKind_tySubst hka ho) (hasKind_tySubst hka ho)
          (Conv.refl _) hca hca (candEquiv_refl_of_isCand hca)
  | tappR ha ih =>
      cases hk with | tapp hkf hka =>
        have hka' := tyBeta_subject_reduction hka ha
        have h1 := inferKindTotal_eq_of_hasKind hkf
        simp only [interpTy, h1, castCand_self]
        exact (lemmaA_9_interpTy_isCand hkf ho hx).2 _ _ _ _
          (hasKind_tySubst hka ho) (hasKind_tySubst hka' ho)
          (Conv.of_redStar (RedStar.single (tyBeta_tySubst omega ha)))
          (lemmaA_9_interpTy_isCand hka ho hx) (lemmaA_9_interpTy_isCand hka' ho hx) (ih hka ho hx)
  | tlam hb ih =>
      cases hk with | tlam hkb =>
        intro s1 s2 X1 X2 hks1 hks2 hc hX1 hX2 hXeq
        simp only [interpTy, castCand_self]
        have hstep1 := ih hkb (closedTyEnv_cons ho hks1) (isCandEnv_cons hx hX1)
        have hext := interpTy_ext (tyBeta_subject_reduction hkb hb)
          (closedTyEnv_cons ho hks1) (closedTyEnv_cons ho hks2)
          (isCandEnv_cons hx hX1) (isCandEnv_cons hx hX2)
          (fun i _ _ => by cases i with | zero => exact hc | succ _ => exact Conv.refl _)
          (fun i ki hg => by
            cases i with | zero => exact hXeq | succ j => exact candEquiv_refl_of_isCand (hx j ki hg))
        exact candEquiv_trans hstep1 hext

/-- Multi-step type beta-invariance of `interpTy`. -/
theorem lemmaA_15_interpTy_tyBetaStar {Delta : List Kind} {s s' : ITy} {k : Kind}
    (hk : HasKind interpSig Delta s k) (hred : TyBetaStar interpSig s s')
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCandEnv Delta omega xi) :
    CandEquiv k (interpTy Delta s k omega xi) (interpTy Delta s' k omega xi) := by
  induction hred with
  | refl => exact candEquiv_refl_of_isCand (lemmaA_9_interpTy_isCand hk ho hx)
  | tail hprev hstep ih =>
      exact candEquiv_trans ih (lemmaA_15_interpTy_tyBeta (tyBetaStar_subject_reduction hk hprev) hstep ho hx)

/-- **Lemma A.15 (Czajka & Kop 2019, Appendix A.1):** Beta-convertible well-kinded type
constructors have extensionally equal candidate interpretations. -/
theorem lemmaA_15_interpTy_tyConv {Delta : List Kind} {s s' : ITy} {k : Kind}
    (hk1 : HasKind interpSig Delta s k) (hk2 : HasKind interpSig Delta s' k)
    (hconv : TyConv interpSig s s')
    {omega : Nat -> ITy} {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCandEnv Delta omega xi) :
    CandEquiv k (interpTy Delta s k omega xi) (interpTy Delta s' k omega xi) := by
  cases tyBeta_cr s s' hconv with | intro _ hw =>
    exact candEquiv_trans (lemmaA_15_interpTy_tyBetaStar hk1 hw.1 ho hx)
      (candEquiv_symm (lemmaA_15_interpTy_tyBetaStar hk2 hw.2 ho hx))

/-- Helper: `tmSubst1 (tmSubst (upTmSubst gamma) s) u = tmSubst (consTm u gamma) s`. -/
theorem tmSubst1_upTmSubst (gamma : Nat -> IPreterm) (s u : IPreterm) :
    tmSubst1 (tmSubst (upTmSubst gamma) s) u = tmSubst (consTm u gamma) s := by
  unfold tmSubst1; rw [tmSubst_comp]
  have hfun : (fun i => tmSubst (consTm u Preterm.var) (upTmSubst gamma i)) = consTm u gamma := by
    funext i; cases i with | zero => rfl | succ j => exact tmSubst1_tmShift (gamma j) u
  rw [hfun]

/-- Helper: `tmTySubst1 (tmSubst (fun i => tmTyShift (gamma i)) (tmTySubst (upTySubst omega) s)) phi =
tmSubst gamma (tmTySubst (consTy phi omega) s)`. -/
theorem tmTySubst1_tmSubst_tmTyShift (gamma : Nat -> IPreterm) (omega : Nat -> ITy)
    (s : IPreterm) (phi : ITy) :
    tmTySubst1 (tmSubst (fun i => tmTyShift (gamma i)) (tmTySubst (upTySubst omega) s)) phi =
    tmSubst gamma (tmTySubst (consTy phi omega) s) := by
  unfold tmTySubst1; rw [tmTySubst_tmSubst, tmTySubst_comp]
  have hfun1 : (fun i => tmTySubst (consTy phi TyCon.tvar) (tmTyShift (gamma i))) = gamma := by
    funext i; exact tmTySubst1_tmTyShift (gamma i) phi
  have hfun2 : (fun i => tySubst (consTy phi TyCon.tvar) (upTySubst omega i)) = consTy phi omega := by
    funext i; cases i with | zero => rfl | succ j => exact tySubst1_tyShift (omega j) phi
  rw [hfun1, hfun2]

/-- **Lemma A.16 (Fundamental Theorem of Girard Candidates, Czajka & Kop 2019, Appendix A.1):**
For every well-typed interpretation preterm `Delta; Gamma |- t : sigma`, closed `omega` for
`Delta`, `omega`-valuation `xi`, and substitution `gamma` realizing `Gamma` in `interpTy`,
the closed instance `tmSubst gamma (tmTySubst omega t)` belongs to `interpTy Delta sigma * omega xi`. -/
theorem lemmaA_16_fundamental {Delta : List Kind} {Gamma : List ITy}
    {t : IPreterm} {sigma : ITy}
    (ht : HasType interpSig interpTermSig Delta Gamma t sigma)
    (hwf : CtxWF interpSig Delta Gamma)
    {omega : Nat -> ITy} (ho : ClosedTyEnv Delta omega)
    {xi : (i : Nat) -> CandCarrier (listGetKind Delta i)} (hx : IsCandEnv Delta omega xi)
    {gamma : Nat -> IPreterm}
    (hgamma_ty : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig [] [] (gamma i) (tySubst omega ty))
    (hgamma : forall i ty, ctxGet Gamma i = some ty ->
      interpTy Delta ty .star omega xi (FTerm.mk (gamma i))) :
    interpTy Delta sigma .star omega xi (FTerm.mk (tmSubst gamma (tmTySubst omega t))) := by
  induction ht generalizing omega gamma with
  | var hg _ => exact hgamma _ _ hg
  | @const D G f =>
      have hcl_eq := interpTy_closed (interpSymType_kind f) ho hx omega (fun _ => natCand)
      apply (hcl_eq _).mpr
      cases f with
      | natLit n => exact And.intro (isClosedITerm_natLit n) (isn_natLit n)
      | plus => exact lemmaA_10_binOp .plus omega (fun _ => natCand)
      | mult => exact lemmaA_10_binOp .mult omega (fun _ => natCand)
      | lift => exact lemmaA_11_lift omega (fun _ => natCand)
      | flatten => exact lemmaA_12_flatten omega (fun _ => natCand)
  | @lam D G ty ret body hty hbody ih =>
      have hX := lemmaA_9_interpTy_isCand hty ho hx
      have hY := lemmaA_9_interpTy_isCand (hasType_type_kind hbody) ho hx
      change arrCand (tySubst omega ty) (interpTy D ty .star omega xi)
        (tySubst omega ret) (interpTy D ret .star omega xi)
        (FTerm.lam (tySubst omega ty) (FTerm.mk (tmSubst (upTmSubst gamma) (tmTySubst omega body))))
      apply (lemmaA_8_lam_iff hX hY).mpr
      refine And.intro ?_ ?_
      . refine Exists.intro (tmSubst gamma (tmTySubst omega (.lam ty body))) (And.intro rfl ?_)
        apply lemma2_6_tmSubst (lemma2_6_tmTySubst (HasType.lam hty hbody) ho)
        intro i ty' hg; rw [ctxGet_map] at hg
        cases h0 : ctxGet G i with
        | none => rw [h0] at hg; cases hg
        | some ty0 => rw [h0] at hg; cases Option.some.inj hg; exact hgamma_ty i ty0 h0
      . intro u hu
        cases hX.1 u hu with | intro u0 hu0 =>
          rw [hu0.1]
          show interpTy D ret .star omega xi
            (FTerm.mk (tmSubst1 (tmSubst (upTmSubst gamma) (tmTySubst omega body)) u0))
          rw [tmSubst1_upTmSubst]
          exact ih (ctxWF_cons hwf hty) ho hx
            (fun i ty' hg => by
              cases i with
              | zero => cases Option.some.inj hg; exact hu0.2
              | succ j => exact hgamma_ty j ty' hg)
            (fun i ty' hg => by
              cases i with
              | zero =>
                  cases Option.some.inj hg
                  show interpTy D ty .star omega xi (FTerm.mk u0)
                  rw [<- hu0.1]; exact hu
              | succ j => exact hgamma j ty' hg)
  | @tlam D G k ret body hbody ih =>
      have hret := hasType_type_kind hbody
      have hF : forall phi X, HasKind interpSig [] phi k -> IsCand k phi X ->
          IsCand .star (tySubst1 (tySubst (upTySubst omega) ret) phi)
            (interpTy (k :: D) ret .star (consTy phi omega) (consCand k D X xi)) := by
        intro phi X hkp hX; rw [tySubst1_upTySubst]
        exact lemmaA_9_interpTy_isCand hret (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX)
      change forallCand k (tySubst (upTySubst omega) ret)
        (fun phi X => interpTy (k :: D) ret .star (consTy phi omega) (consCand k D X xi))
        (FTerm.tlam k (FTerm.mk (tmSubst (fun i => tmTyShift (gamma i)) (tmTySubst (upTySubst omega) body))))
      apply (lemmaA_8_tlam_iff hF).mpr
      refine And.intro ?_ ?_
      . refine Exists.intro (tmSubst gamma (tmTySubst omega (.tlam k body))) (And.intro rfl ?_)
        apply lemma2_6_tmSubst (lemma2_6_tmTySubst (HasType.tlam hbody) ho)
        intro i ty' hg; rw [ctxGet_map] at hg
        cases h0 : ctxGet G i with
        | none => rw [h0] at hg; cases hg
        | some ty0 => rw [h0] at hg; cases Option.some.inj hg; exact hgamma_ty i ty0 h0
      . intro phi X hkp hX
        show interpTy (k :: D) ret .star (consTy phi omega) (consCand k D X xi)
          (FTerm.mk (tmTySubst1 (tmSubst (fun i => tmTyShift (gamma i))
            (tmTySubst (upTySubst omega) body)) phi))
        rw [tmTySubst1_tmSubst_tmTyShift]
        apply ih (ctxWF_tyShift hwf) (closedTyEnv_cons ho hkp) (isCandEnv_cons hx hX)
        . intro i ty' hg; rw [ctxGet_map] at hg
          cases h0 : ctxGet G i with
          | none => rw [h0] at hg; cases hg
          | some ty0 => rw [h0] at hg; cases Option.some.inj hg; rw [tySubst_consTy_tyShift]; exact hgamma_ty i ty0 h0
        . intro i ty' hg; rw [ctxGet_map] at hg
          cases h0 : ctxGet G i with
          | none => rw [h0] at hg; cases hg
          | some ty0 =>
              rw [h0] at hg; cases Option.some.inj hg
              exact (interpTy_tyShift (hwf i ty0 h0) ho hx hkp hX _).mpr (hgamma i ty0 h0)
  | app _ _ ih1 ih2 => exact (ih1 hwf ho hx hgamma_ty hgamma).2 _ (ih2 hwf ho hx hgamma_ty hgamma)
  | @tapp D G u k rho ty h1 hty ih =>
      have hkrho : HasKind interpSig (k :: D) rho .star := by
        cases hasType_type_kind h1 with | tforall hr => exact hr
      exact lemmaA_14_tapp hkrho hty ho hx (ih hwf ho hx hgamma_ty hgamma)
  | conv h1 hc hkb ih =>
      exact (lemmaA_15_interpTy_tyConv (hasType_type_kind h1) hkb hc ho hx _).mp
        (ih hwf ho hx hgamma_ty hgamma)

/-! ## Section 4: Theorem 4.4 (SN), Lemmas 4.5-4.6, Example 4.7, and Example 5.9 -/

/-- **Theorem 4.4 (Preterm Strong Normalization, Czajka & Kop 2019, Section 4.1):** Every
well-typed interpretation preterm `Delta; Gamma |- t : sigma` (under well-formed `Gamma`) is
strongly normalizing under `PStep`. -/
theorem theorem4_4_sn {Delta : List Kind} {Gamma : List ITy} {t : IPreterm} {sigma : ITy}
    (ht : HasType interpSig interpTermSig Delta Gamma t sigma)
    (hwf : CtxWF interpSig Delta Gamma) : PSN t := by
  let omega : Nat -> ITy := fun i => chi interpSig (listGetKind Delta i)
  let xi : (i : Nat) -> CandCarrier (listGetKind Delta i) :=
    fun i => chiCand (listGetKind Delta i)
  let gamma : Nat -> IPreterm := fun j =>
    match ctxGet Gamma j with
    | some ty => mkLift (tySubst omega ty) (mkNat 0)
    | none => mkNat 0
  have ho : ClosedTyEnv Delta omega := fun i k hg => by
    show HasKind interpSig [] (chi interpSig (listGetKind Delta i)) k
    rw [listGetKind_eq_of_ctxGet Delta i k hg]; exact hasKind_chi k []
  have hx : IsCandEnv Delta omega xi := fun i _ _ => chiCand_isCand (listGetKind Delta i)
  have hgamma_ty : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig [] [] (gamma i) (tySubst omega ty) := fun i ty hg => by
    show HasType interpSig interpTermSig [] [] (match ctxGet Gamma i with
      | some ty0 => mkLift (tySubst omega ty0) (mkNat 0)
      | none => mkNat 0) (tySubst omega ty)
    rw [hg]
    exact hasType_mkLift (hasKind_tySubst (hwf i ty hg) ho)
      (HasType.const (F := interpTermSig) (InterpSym.natLit 0))
  have hgamma : forall i ty, ctxGet Gamma i = some ty ->
      interpTy Delta ty .star omega xi (FTerm.mk (gamma i)) := fun i ty hg => by
    show interpTy Delta ty .star omega xi (FTerm.mk (match ctxGet Gamma i with
      | some ty0 => mkLift (tySubst omega ty0) (mkNat 0)
      | none => mkNat 0))
    rw [hg]; exact isCand_star_lift0 (lemmaA_9_interpTy_isCand (hwf i ty hg) ho hx)
  have hmem := lemmaA_16_fundamental ht hwf ho hx hgamma_ty hgamma
  have hisn : ISN (FTerm.mk (tmSubst gamma (tmTySubst omega t))) :=
    (lemmaA_9_interpTy_isCand (hasType_type_kind ht) ho hx).2.1 _ hmem
  exact psn_of_tmTySubst omega (psn_of_tmSubst gamma (psn_iff_isn.mpr hisn))

/-- **Theorem 4.4 (Quotient Strong Normalization):** Every well-typed interpretation term `x`
is strongly normalizing under `IStep`. -/
theorem theorem4_4_isn {Delta : List Kind} {Gamma : List ITy} {x : ITerm} {sigma : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x sigma)
    (hwf : CtxWF interpSig Delta Gamma) : ISN x := by
  cases hx with | intro t ht => rw [ht.1]; exact psn_iff_isn.mp (theorem4_4_sn ht.2 hwf)

/-- **Theorem 4.4 (`Noetherian TypedIStep`, Czajka & Kop 2019, Section 4.1):** The reduction
relation `TypedIStep` on all well-typed interpretation terms is strongly normalizing (`Noetherian`). -/
theorem theorem4_4_typedIStep_noetherian : Noetherian TypedIStep := by
  have hlift : forall y : ITerm, ISN y ->
      forall x : TypedITerm, x.val = y -> Acc (fun b a => TypedIStep a b) x := by
    intro y hy; induction hy with | intro a _ ih =>
      intro x hx; apply Acc.intro; intro z hz
      have hstep : IStep a z.val := by rw [<- hx]; exact hz
      exact ih z.val hstep z rfl
  apply WellFounded.intro; intro x
  cases x.typed with | intro _ hD => cases hD with | intro _ hG => cases hG with | intro _ hT =>
    exact hlift x.val (theorem4_4_isn hT.2 hT.1) x rfl

/-- **Lemma 4.5 (Convergence via Newman's Lemma, Czajka & Kop 2019, Section 4.1):** `TypedIStep`
is convergent (terminating and confluent) by Theorem 4.4 and `Huet80.huet80_newman_lemma`. -/
theorem lemma4_5_typedIStep_convergent : Convergent TypedIStep :=
  typedIStep_convergent_of_noetherian theorem4_4_typedIStep_noetherian

/-- **Lemma 4.5 (Confluence):** `TypedIStep` is confluent. -/
theorem lemma4_5_typedIStep_confluent : Confluent TypedIStep :=
  lemma4_5_typedIStep_convergent.2

/-- **Lemma 4.5 (Unique Normal Forms on `TypedITerm`):** Every well-typed interpretation term
has a unique normal form under `TypedIStep`. -/
theorem lemma4_5_unique_normalForm (x : TypedITerm) :
    exists y : TypedITerm,
      HasNormalForm TypedIStep x y /\
      forall z : TypedITerm, HasNormalForm TypedIStep x z -> z = y :=
  typedIStep_unique_normalForm_of_noetherian theorem4_4_typedIStep_noetherian x

/-- **Lemma 4.5 (Unique Normal Forms and Type Preservation on `ITerm`):** Every closed
interpretation term has a unique `IStep`-normal form of the same type, which is also closed. -/
theorem lemma4_5_closed_normalForm {x : ITerm} {tau : ITy} (hx : IsClosedITerm x tau) :
    exists y : ITerm,
      HasNormalForm IStep x y /\
      IsClosedITerm y tau /\
      forall z : ITerm, HasNormalForm IStep x z -> z = y := by
  cases istep_unique_normalForm_at_sn (theorem4_4_isn hx (ctxWF_nil [])) with | intro y hy =>
    exact Exists.intro y (And.intro hy.1 (And.intro (istepStar_preserves_closed hx hy.1.1) hy.2))

/-- A final interpretation term of type `tau` is a closed `IStep`-normal form of type `tau`
(Definition 4.2, arXiv p. 7). -/
def IsFinalITerm (x : ITerm) (tau : ITy) : Prop :=
  IsClosedITerm x tau /\ IsNormalForm IStep x

/-- Preterm spine argument (term argument `inl` or type argument `inr`). -/
abbrev PArg : Type := Sum IPreterm ITy

/-- Apply a spine of preterm/type arguments from left to right. -/
def pSpine : IPreterm -> List PArg -> IPreterm
  | h, [] => h
  | h, .inl v :: rest => pSpine (.app h v) rest
  | h, .inr ty :: rest => pSpine (.tapp h ty) rest

/-- Structural size of an interpretation preterm for well-founded induction in Lemma 4.6. -/
def pretermSize : IPreterm -> Nat
  | .var _ => 1
  | .const _ => 1
  | .lam _ body => pretermSize body + 1
  | .tlam _ body => pretermSize body + 1
  | .app t1 t2 => pretermSize t1 + pretermSize t2 + 1
  | .tapp t _ => pretermSize t + 1

/-- Lifting a `PStep` through a preterm spine `pSpine`. -/
theorem pstep_pSpine :
    forall (args : List PArg) {s s' : IPreterm},
      PStep s s' -> PStep (pSpine s args) (pSpine s' args)
  | [], _, _, h => h
  | .inl _ :: rest, _, _, h => pstep_pSpine rest (PStep.appL h)
  | .inr _ :: rest, _, _, h => pstep_pSpine rest (PStep.tappL h)

/-- Every preterm decomposes as `pSpine h args` where `h` is neither `.app` nor `.tapp`. -/
theorem preterm_spine_decomp (t : IPreterm) :
    exists h args,
      t = pSpine h args /\
      (match h with | .app _ _ => False | .tapp _ _ => False | _ => True) := by
  have haux : forall (u : IPreterm) (acc : List PArg),
      exists h args,
        pSpine u acc = pSpine h args /\
        (match h with | .app _ _ => False | .tapp _ _ => False | _ => True) := by
    intro u; induction u with
    | app u1 u2 ih1 _ => intro acc; exact ih1 (.inl u2 :: acc)
    | tapp u1 ty ih1 => intro acc; exact ih1 (.inr ty :: acc)
    | var i => intro acc; exact Exists.intro (.var i) (Exists.intro acc (And.intro rfl trivial))
    | const f => intro acc; exact Exists.intro (.const f) (Exists.intro acc (And.intro rfl trivial))
    | lam ty b => intro acc; exact Exists.intro (.lam ty b) (Exists.intro acc (And.intro rfl trivial))
    | tlam k b => intro acc; exact Exists.intro (.tlam k b) (Exists.intro acc (And.intro rfl trivial))
  exact haux t []

/-- If `pSpine h args` is closed well-typed, then `h` is closed well-typed at some type. -/
theorem hasType_pSpine_head :
    forall (args : List PArg) {h : IPreterm} {tau : ITy},
      HasType interpSig interpTermSig [] [] (pSpine h args) tau ->
      exists sig, HasType interpSig interpTermSig [] [] h sig
  | [], _, tau, ht => Exists.intro tau ht
  | .inl _ :: rest, _, _, ht => by
      cases hasType_pSpine_head rest ht with | intro _ hsig =>
        cases hasType_app_inv hsig with | intro a ha => cases ha with | intro b hb =>
          exact Exists.intro (.tarr a b) hb.1
  | .inr _ :: rest, _, _, ht => by
      cases hasType_pSpine_head rest ht with | intro _ hsig =>
        cases hasType_tapp_inv hsig with | intro k hk => cases hk with | intro rho hrho =>
          exact Exists.intro (.tforall k rho) hrho.1

/-- `pretermSize` of any head `h` is at most `pretermSize (pSpine h args)`. -/
theorem pretermSize_le_pSpine :
    forall (args : List PArg) (h : IPreterm), pretermSize h <= pretermSize (pSpine h args)
  | [], _ => Nat.le_refl _
  | .inl v :: rest, h =>
      Nat.le_trans (by simp only [pretermSize]; omega) (pretermSize_le_pSpine rest (.app h v))
  | .inr ty :: rest, h =>
      Nat.le_trans (by simp only [pretermSize]; omega) (pretermSize_le_pSpine rest (.tapp h ty))

/-- Helper: a polymorphic constant `f : forall *:*. body` applied to `args` cannot be a closed
term of type `nat` unless `args` starts with `.inr ty :: .inl s :: ...`. -/
theorem pSpine_polyConst_head_inv {f : InterpSym} {body : ITy}
    (hf : interpSymType f = .tforall .star body)
    (hbody_arr : forall ty, exists a b, tySubst1 body ty = .tarr a b)
    {args : List PArg}
    (ht : HasType interpSig interpTermSig [] [] (pSpine (.const f) args) ITy.nat) :
    exists ty s rest, args = .inr ty :: .inl s :: rest := by
  cases args with
  | nil =>
      have hc := hasType_const_inv ht; rw [show interpTermSig.typeOf f = _ from hf] at hc
      exact False.elim (tyConv_tconst_tforall_false hc.symm)
  | cons a1 rest1 =>
      cases a1 with
      | inl _ =>
          cases hasType_pSpine_head rest1 ht with | intro _ hs =>
            cases hasType_app_inv hs with | intro _ h1 => cases h1 with | intro _ h2 =>
              have hc := hasType_const_inv h2.1; rw [show interpTermSig.typeOf f = _ from hf] at hc
              exact False.elim (tyConv_tarr_tforall_false hc.symm)
      | inr ty =>
          cases hbody_arr ty with | intro a ha => cases ha with | intro b hab =>
            cases rest1 with
            | nil =>
                cases hasType_tapp_inv ht with | intro _ hk => cases hk with | intro _ hr =>
                  have hc := hasType_const_inv hr.1; rw [show interpTermSig.typeOf f = _ from hf] at hc
                  have hfa := tyConv_tforall_inj hc; cases hfa.1
                  have hsub := Conv.trans (tyConv_tySubst1 hfa.2 (Conv.refl ty)) hr.2.2
                  rw [hab] at hsub; exact False.elim (tyConv_tconst_tarr_false hsub.symm)
            | cons a2 rest2 =>
                cases a2 with
                | inl s => exact Exists.intro ty (Exists.intro s (Exists.intro rest2 rfl))
                | inr _ =>
                    cases hasType_pSpine_head rest2 ht with | intro _ hs =>
                      cases hasType_tapp_inv hs with | intro _ hk2 => cases hk2 with | intro _ hr2 =>
                        cases hasType_tapp_inv hr2.1 with | intro _ hk1 => cases hk1 with | intro _ hr1 =>
                          have hc := hasType_const_inv hr1.1; rw [show interpTermSig.typeOf f = _ from hf] at hc
                          have hfa := tyConv_tforall_inj hc; cases hfa.1
                          have hsub := Conv.trans (tyConv_tySubst1 hfa.2 (Conv.refl ty)) hr1.2.2
                          rw [hab] at hsub; exact False.elim (tyConv_tarr_tforall_false hsub)

/-- Helper: in Lemma 4.6, a binary operator `op` (`plus` or `mult`) at head cannot yield a closed
`PStep`-normal form of type `nat`. -/
theorem lemma4_6_binOp_absurd (op : BinOp) {n : Nat} {args : List PArg}
    (ih : forall u : IPreterm, pretermSize u <= n ->
      HasType interpSig interpTermSig [] [] u ITy.nat -> IsNormalForm PStep u ->
      exists m : Nat, u = mkNat m)
    (hsz : pretermSize (pSpine (.const op.toSym) args) <= n + 1)
    (ht : HasType interpSig interpTermSig [] [] (pSpine (.const op.toSym) args) ITy.nat)
    (hnf : IsNormalForm PStep (pSpine (.const op.toSym) args)) : False := by
  have hsym : interpSymType op.toSym = .tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0))) := by
    cases op <;> rfl
  cases pSpine_polyConst_head_inv hsym (fun ty => Exists.intro ty (Exists.intro (.tarr ty ty) rfl)) ht with
  | intro ty h1 => cases h1 with | intro s1 h2 => cases h2 with | intro rest2 hargs =>
    subst hargs
    cases rest2 with
    | nil =>
        cases hasType_app_inv ht with | intro _ hx => cases hx with | intro _ hy =>
          cases hasType_tapp_inv hy.1 with | intro _ hk => cases hk with | intro _ hr =>
            have hc := hasType_const_inv hr.1; rw [show interpTermSig.typeOf op.toSym = _ from hsym] at hc
            have hfa := tyConv_tforall_inj hc; cases hfa.1
            have hinj := tyConv_tarr_inj (Conv.trans (tyConv_tySubst1 hfa.2 (Conv.refl ty)) hr.2.2)
            exact tyConv_tconst_tarr_false (Conv.trans hinj.2 hy.2.2).symm
    | cons a3 rest3 =>
        cases a3 with
        | inr _ =>
            cases hasType_pSpine_head rest3 ht with | intro _ hs =>
              cases hasType_tapp_inv hs with | intro _ hk2 => cases hk2 with | intro _ hr2 =>
                cases hasType_app_inv hr2.1 with | intro _ hx => cases hx with | intro _ hy =>
                  cases hasType_tapp_inv hy.1 with | intro _ hk1 => cases hk1 with | intro _ hr1 =>
                    have hc := hasType_const_inv hr1.1; rw [show interpTermSig.typeOf op.toSym = _ from hsym] at hc
                    have hfa := tyConv_tforall_inj hc; cases hfa.1
                    have hinj := tyConv_tarr_inj (Conv.trans (tyConv_tySubst1 hfa.2 (Conv.refl ty)) hr1.2.2)
                    exact tyConv_tarr_tforall_false (Conv.trans hinj.2 hy.2.2)
        | inl s2 =>
            have hsz_sp : pretermSize (pSpine (mkBinOp op ty s1 s2) rest3) <= n + 1 := hsz
            have hsz_p := Nat.le_trans (pretermSize_le_pSpine rest3 (mkBinOp op ty s1 s2)) hsz_sp
            cases hasType_pSpine_head rest3 ht with | intro _ hsig =>
              have hinv := hasType_mkBinOp_inv (op := op) hsig
              cases lemma4_11_closed_nf_interpType (nfBeta_hasKind ty hinv.1) (nfBeta_isNormalForm ty hinv.1) with
              | inl hnat =>
                  have hred : TyBetaStar interpSig ty ITy.nat := by rw [<- hnat]; exact nfBeta_redStar ty hinv.1
                  have hkc := HasKind.tconst (S := interpSig) (Delta := []) InterpTySym.nat
                  have hs1_ty := HasType.conv hinv.2.1 (Conv.of_redStar hred) hkc
                  have hs2_ty := HasType.conv hinv.2.2.1 (Conv.of_redStar hred) hkc
                  have hsz1 : pretermSize s1 <= n := by simp only [mkBinOp, pretermSize] at hsz_p; omega
                  have hsz2 : pretermSize s2 <= n := by simp only [mkBinOp, pretermSize] at hsz_p; omega
                  have hnf1 : IsNormalForm PStep s1 := fun _ hv => hnf _ (pstep_pSpine rest3 (.appL (.appR hv)))
                  have hnf2 : IsNormalForm PStep s2 := fun _ hv => hnf _ (pstep_pSpine rest3 (.appR hv))
                  cases ih s1 hsz1 hs1_ty hnf1 with | intro m1 hm1 =>
                    cases ih s2 hsz2 hs2_ty hnf2 with | intro m2 hm2 =>
                      rw [hm1, hm2] at hnf
                      exact hnf _ (pstep_pSpine rest3 (PStep.binOpNat op m1 m2 hred))
              | inr hrest =>
                  cases hrest with
                  | inl harr =>
                      cases harr with | intro a0 ha0 => cases ha0 with | intro b0 hb0 =>
                        have hred : TyBetaStar interpSig ty (.tarr a0 b0) := by
                          rw [<- hb0]; exact nfBeta_redStar ty hinv.1
                        exact hnf _ (pstep_pSpine rest3 (PStep.binOpArr op s1 s2 hred))
                  | inr hfa =>
                      cases hfa with | intro k0 hk0 => cases hk0 with | intro b0 hb0 =>
                        have hred : TyBetaStar interpSig ty (.tforall k0 b0) := by
                          rw [<- hb0]; exact nfBeta_redStar ty hinv.1
                        exact hnf _ (pstep_pSpine rest3 (PStep.binOpForall op s1 s2 hred))

/-- Preterm core of Lemma 4.6 proved by strong induction on `pretermSize`. -/
theorem lemma4_6_preterm_aux :
    forall (n : Nat) (t : IPreterm),
      pretermSize t <= n ->
      HasType interpSig interpTermSig [] [] t ITy.nat ->
      IsNormalForm PStep t ->
      exists m : Nat, t = mkNat m := by
  intro n; induction n with
  | zero => intro t hsz _ _; cases t <;> simp only [pretermSize] at hsz <;> omega
  | succ n ih =>
      intro t hsz ht hnf
      cases preterm_spine_decomp t with | intro h hrest => cases hrest with | intro args hargs =>
        have hteq := hargs.1; have hhead := hargs.2; subst hteq
        cases h with
        | app _ _ => exact False.elim hhead
        | tapp _ _ => exact False.elim hhead
        | var i =>
            cases hasType_pSpine_head args ht with | intro _ hsig =>
              cases hasType_var_inv hsig with | intro _ hget => cases hget.1
        | lam ty body =>
            cases args with
            | nil =>
                cases hasType_lam_inv ht with | intro _ hl =>
                  exact False.elim (tyConv_tconst_tarr_false hl.2.2.symm)
            | cons a rest =>
                cases a with
                | inl v => exact False.elim (hnf _ (pstep_pSpine rest (PStep.betaTm ty body v)))
                | inr _ =>
                    cases hasType_pSpine_head rest ht with | intro _ hs =>
                      cases hasType_tapp_inv hs with | intro _ hk => cases hk with | intro _ hr =>
                        cases hasType_lam_inv hr.1 with | intro _ hl =>
                          exact False.elim (tyConv_tarr_tforall_false hl.2.2)
        | tlam k body =>
            cases args with
            | nil =>
                cases hasType_tlam_inv ht with | intro _ hl =>
                  exact False.elim (tyConv_tconst_tforall_false hl.2.symm)
            | cons a rest =>
                cases a with
                | inl _ =>
                    cases hasType_pSpine_head rest ht with | intro _ hs =>
                      cases hasType_app_inv hs with | intro _ hx => cases hx with | intro _ hy =>
                        cases hasType_tlam_inv hy.1 with | intro _ hl =>
                          exact False.elim (tyConv_tarr_tforall_false hl.2.symm)
                | inr phi => exact False.elim (hnf _ (pstep_pSpine rest (PStep.betaTy k body phi)))
        | const f =>
            cases f with
            | natLit m =>
                cases args with
                | nil => exact Exists.intro m rfl
                | cons a rest =>
                    cases a with
                    | inl _ =>
                        cases hasType_pSpine_head rest ht with | intro _ hs =>
                          cases hasType_app_inv hs with | intro _ hx => cases hx with | intro _ hy =>
                            exact False.elim (tyConv_tconst_tarr_false (hasType_const_inv hy.1))
                    | inr _ =>
                        cases hasType_pSpine_head rest ht with | intro _ hs =>
                          cases hasType_tapp_inv hs with | intro _ hk => cases hk with | intro _ hr =>
                            exact False.elim (tyConv_tconst_tforall_false (hasType_const_inv hr.1))
            | plus => exact False.elim (lemma4_6_binOp_absurd .plus ih hsz ht hnf)
            | mult => exact False.elim (lemma4_6_binOp_absurd .mult ih hsz ht hnf)
            | flatten =>
                cases pSpine_polyConst_head_inv (f := .flatten) rfl
                    (fun ty => Exists.intro ty (Exists.intro ITy.nat rfl)) ht with
                | intro ty h1 => cases h1 with | intro s1 h2 => cases h2 with | intro rest2 hargs =>
                  subst hargs
                  cases hasType_pSpine_head rest2 ht with | intro _ hsig =>
                    have hinv := hasType_mkFlatten_inv hsig
                    cases lemma4_11_closed_nf_interpType (nfBeta_hasKind ty hinv.1) (nfBeta_isNormalForm ty hinv.1) with
                    | inl hnat =>
                        have hred : TyBetaStar interpSig ty ITy.nat := by rw [<- hnat]; exact nfBeta_redStar ty hinv.1
                        exact False.elim (hnf _ (pstep_pSpine rest2 (PStep.flattenNat s1 hred)))
                    | inr hrest =>
                        cases hrest with
                        | inl harr =>
                            cases harr with | intro a0 ha0 => cases ha0 with | intro b0 hb0 =>
                              have hred : TyBetaStar interpSig ty (.tarr a0 b0) := by
                                rw [<- hb0]; exact nfBeta_redStar ty hinv.1
                              exact False.elim (hnf _ (pstep_pSpine rest2 (PStep.flattenArr s1 hred)))
                        | inr hfa =>
                            cases hfa with | intro k0 hk0 => cases hk0 with | intro b0 hb0 =>
                              have hred : TyBetaStar interpSig ty (.tforall k0 b0) := by
                                rw [<- hb0]; exact nfBeta_redStar ty hinv.1
                              exact False.elim (hnf _ (pstep_pSpine rest2 (PStep.flattenForall s1 hred)))
            | lift =>
                cases pSpine_polyConst_head_inv (f := .lift) rfl
                    (fun ty => Exists.intro ITy.nat (Exists.intro ty rfl)) ht with
                | intro ty h1 => cases h1 with | intro s1 h2 => cases h2 with | intro rest2 hargs =>
                  subst hargs
                  cases hasType_pSpine_head rest2 ht with | intro _ hsig =>
                    have hinv := hasType_mkLift_inv hsig
                    cases lemma4_11_closed_nf_interpType (nfBeta_hasKind ty hinv.1) (nfBeta_isNormalForm ty hinv.1) with
                    | inl hnat =>
                        have hred : TyBetaStar interpSig ty ITy.nat := by rw [<- hnat]; exact nfBeta_redStar ty hinv.1
                        exact False.elim (hnf _ (pstep_pSpine rest2 (PStep.liftNat s1 hred)))
                    | inr hrest =>
                        cases hrest with
                        | inl harr =>
                            cases harr with | intro a0 ha0 => cases ha0 with | intro b0 hb0 =>
                              have hred : TyBetaStar interpSig ty (.tarr a0 b0) := by
                                rw [<- hb0]; exact nfBeta_redStar ty hinv.1
                              exact False.elim (hnf _ (pstep_pSpine rest2 (PStep.liftArr s1 hred)))
                        | inr hfa =>
                            cases hfa with | intro k0 hk0 => cases hk0 with | intro b0 hb0 =>
                              have hred : TyBetaStar interpSig ty (.tforall k0 b0) := by
                                rw [<- hb0]; exact nfBeta_redStar ty hinv.1
                              exact False.elim (hnf _ (pstep_pSpine rest2 (PStep.liftForall s1 hred)))

/-- **Lemma 4.6 (Czajka & Kop 2019, Section 4.1 & Appendix A.1):** Every final interpretation term
of type `nat` is a natural number literal `ITerm.natLit n`. -/
theorem lemma4_6_final_nat_is_numeral {x : ITerm} (hf : IsFinalITerm x ITy.nat) :
    exists n : Nat, x = ITerm.natLit n := by
  cases hf.1 with | intro t ht =>
    have hnf : IsNormalForm PStep t := fun t' hstep =>
      hf.2 (FTerm.mk t') (by rw [ht.1]; exact istep_of_pstep hstep)
    cases lemma4_6_preterm_aux (pretermSize t) t (Nat.le_refl _) ht.2 hnf with | intro m hm =>
      exact Exists.intro m (ht.1.trans (congrArg FTerm.mk hm))

/-- **Example 4.7 (Multi-Step Reduction, Czajka & Kop 2019, Section 4.1, arXiv p. 8):**
`(s + lift_{nat->nat}(1)) * t ~>* (s * t) + 1` in 5 concrete `IStep` steps. -/
theorem example4_7_reduction (s t : ITerm) :
    IStepStar
      (FTerm.app (ITerm.binOp .plus (.tarr ITy.nat ITy.nat) s
        (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1))) t)
      (ITerm.binOp .plus ITy.nat (FTerm.app s t) (ITerm.natLit 1)) := by
  have h1 : IStep
      (FTerm.app (ITerm.binOp .plus (.tarr ITy.nat ITy.nat) s
        (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1))) t)
      (FTerm.app (FTerm.lam ITy.nat (ITerm.binOp .plus ITy.nat
        (FTerm.app (FTerm.tmShift s) (FTerm.var 0))
        (FTerm.app (FTerm.tmShift (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1)))
          (FTerm.var 0)))) t) :=
    istep_appL t (istep_binOpArr .plus s (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1))
      (Conv.refl _))
  have h2 : IStep
      (FTerm.app (FTerm.lam ITy.nat (ITerm.binOp .plus ITy.nat
        (FTerm.app (FTerm.tmShift s) (FTerm.var 0))
        (FTerm.app (FTerm.tmShift (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1)))
          (FTerm.var 0)))) t)
      (ITerm.binOp .plus ITy.nat (FTerm.app s t)
        (FTerm.app (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1)) t)) := by
    have hb := istep_betaTm ITy.nat (ITerm.binOp .plus ITy.nat
      (FTerm.app (FTerm.tmShift s) (FTerm.var 0))
      (FTerm.app (FTerm.tmShift (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1)))
        (FTerm.var 0))) t
    rw [fterm_tmSubst1_binOp, fterm_tmSubst1_app, fterm_tmSubst1_app,
      fterm_tmSubst1_tmShift, fterm_tmSubst1_tmShift, fterm_tmSubst1_var0] at hb
    exact hb
  have h3 : IStep
      (ITerm.binOp .plus ITy.nat (FTerm.app s t)
        (FTerm.app (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1)) t))
      (ITerm.binOp .plus ITy.nat (FTerm.app s t)
        (FTerm.app (FTerm.lam ITy.nat (ITerm.lift ITy.nat (ITerm.natLit 1))) t)) :=
    istep_appR _ (istep_appL t (istep_liftArr (ITerm.natLit 1) (Conv.refl _)))
  have h4 : IStep
      (ITerm.binOp .plus ITy.nat (FTerm.app s t)
        (FTerm.app (FTerm.lam ITy.nat (ITerm.lift ITy.nat (ITerm.natLit 1))) t))
      (ITerm.binOp .plus ITy.nat (FTerm.app s t) (ITerm.lift ITy.nat (ITerm.natLit 1))) := by
    have hb := istep_betaTm ITy.nat (ITerm.lift ITy.nat (ITerm.natLit 1)) t
    rw [fterm_tmSubst1_lift, fterm_tmSubst1_natLit] at hb
    exact istep_appR _ hb
  have h5 : IStep
      (ITerm.binOp .plus ITy.nat (FTerm.app s t) (ITerm.lift ITy.nat (ITerm.natLit 1)))
      (ITerm.binOp .plus ITy.nat (FTerm.app s t) (ITerm.natLit 1)) :=
    istep_appR _ (istep_liftNat (ITerm.natLit 1) (Conv.refl _))
  exact RedStar.head h1 (RedStar.head h2 (RedStar.head h3 (RedStar.head h4 (RedStar.single h5))))

/-- **Example 4.7 (Normal Form for Variable Arguments):** When `s` and `t` are variables,
`(s * t) + 1` is an `IStep`-normal form. -/
theorem example4_7_normalForm (i j : Nat) :
    IsNormalForm IStep
      (ITerm.binOp .plus ITy.nat (FTerm.app (FTerm.var i) (FTerm.var j)) (ITerm.natLit 1)) := by
  intro w hw
  cases istep_binOp_inv hw with
  | inl hl =>
      cases hl with | intro _ hx =>
        cases istep_app_of_neutral (neutral_var i) hx.1 with
        | inl hv => cases hv with | intro _ hv' => cases istep_mk_iff.mp hv'.1 with | intro _ hs => cases hs.1
        | inr hv => cases hv with | intro _ hv' => cases istep_mk_iff.mp hv'.1 with | intro _ hs => cases hs.1
  | inr hr =>
      cases hr with
      | inl h1 => cases h1 with | intro _ hy => exact istep_natLit_false hy.1
      | inr hroot =>
          cases hroot with
          | inl hnat => cases hnat with | intro _ hn => cases hn with | intro _ hm =>
              cases fterm_mk_eq_iff.mp hm.2.1
          | inr hother =>
              cases hother with
              | inl harr => cases harr with | intro _ ha => cases ha with | intro _ hb =>
                  exact tyConv_tconst_tarr_false hb.1
              | inr hfa => cases hfa with | intro _ hk => cases hk with | intro _ hb =>
                  exact tyConv_tconst_tforall_false hb.1

/-- Step-function type `forall alpha:*. beta -> alpha -> beta` in Church-encoded `List`
(Example 5.9, arXiv p. 12), under `Delta = [*]` where `tvar 0 = beta`. -/
def ex59_stepTy : ITy :=
  .tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))

/-- Church-encoded list type `TM(List) = forall beta:*. (forall alpha:*. beta -> alpha -> beta) ->
beta -> beta` (Example 5.9, arXiv p. 12). -/
def ex59_listTy : ITy :=
  .tforall .star (.tarr ex59_stepTy (.tarr (.tvar 0) (.tvar 0)))

/-- Well-kindedness of `ex59_stepTy` under `[*]`. -/
theorem ex59_stepTy_kind : HasKind interpSig [.star] ex59_stepTy .star :=
  HasKind.tforall (HasKind.tarr (HasKind.tvar rfl) (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))

/-- Closed well-kindedness of `ex59_listTy`. -/
theorem ex59_listTy_kind : HasKind interpSig [] ex59_listTy .star :=
  HasKind.tforall (HasKind.tarr ex59_stepTy_kind (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))

/-- Interpretation `J(nil) = Lambda beta. lam f. lam x. x` (Example 5.9, arXiv p. 12). -/
def ex59_nilP : IPreterm :=
  .tlam .star (.lam ex59_stepTy (.lam (.tvar 0) (.var 0)))

/-- Quotient interpretation `J(nil)` in `ITerm`. -/
def ex59_nil : ITerm := FTerm.mk ex59_nilP

/-- Closed typing of `ex59_nilP : ex59_listTy`. -/
theorem ex59_nilP_hasType : HasType interpSig interpTermSig [] [] ex59_nilP ex59_listTy :=
  HasType.tlam (HasType.lam ex59_stepTy_kind (HasType.lam (HasKind.tvar rfl)
    (HasType.var rfl (HasKind.tvar rfl))))

/-- Non-safe interpretation `J(foldl) = Lambda beta. lam f. lam x. lam l. l * beta f x + lift_beta 1`
(Example 5.9, arXiv p. 12). -/
def ex59_foldlP : IPreterm :=
  .tlam .star (.lam ex59_stepTy (.lam (.tvar 0) (.lam ex59_listTy
    (mkBinOp .plus (.tvar 0)
      (.app (.app (.tapp (.var 0) (.tvar 0)) (.var 2)) (.var 1))
      (mkLift (.tvar 0) (mkNat 1))))))

/-- Quotient non-safe interpretation `J(foldl)` in `ITerm`. -/
def ex59_foldl : ITerm := FTerm.mk ex59_foldlP

/-- Type of `ex59_foldlP`: `forall beta:*. stepTy -> beta -> List -> beta`. -/
def ex59_foldlTy : ITy :=
  .tforall .star (.tarr ex59_stepTy (.tarr (.tvar 0) (.tarr ex59_listTy (.tvar 0))))

/-- Closed typing of `ex59_foldlP : ex59_foldlTy`. -/
theorem ex59_foldlP_hasType : HasType interpSig interpTermSig [] [] ex59_foldlP ex59_foldlTy := by
  apply HasType.tlam; apply HasType.lam ex59_stepTy_kind; apply HasType.lam (HasKind.tvar rfl)
  have hlist1 := hasKind_of_nil (Delta := [.star]) ex59_listTy_kind
  apply HasType.lam hlist1
  have hl : HasType interpSig interpTermSig [.star] [ex59_listTy, .tvar 0, ex59_stepTy]
      (.var 0) ex59_listTy := HasType.var rfl hlist1
  have hx : HasType interpSig interpTermSig [.star] [ex59_listTy, .tvar 0, ex59_stepTy]
      (.var 1) (.tvar 0) := HasType.var rfl (HasKind.tvar rfl)
  have hf : HasType interpSig interpTermSig [.star] [ex59_listTy, .tvar 0, ex59_stepTy]
      (.var 2) ex59_stepTy := HasType.var rfl ex59_stepTy_kind
  exact hasType_mkBinOp (HasKind.tvar rfl)
    (HasType.app (HasType.app (HasType.tapp hl (HasKind.tvar rfl)) hf) hx)
    (hasType_mkLift (HasKind.tvar rfl) (HasType.const (F := interpTermSig) (InterpSym.natLit 1)))

/-- Constant polymorphic step function `Lambda alpha:*. lam x:nat. lam y:alpha. c` returning `c`. -/
def ex59_constStepP (c : Nat) : IPreterm :=
  .tlam .star (.lam ITy.nat (.lam (.tvar 0) (mkNat c)))

/-- Quotient constant step function in `ITerm`. -/
def ex59_constStep (c : Nat) : ITerm := FTerm.mk (ex59_constStepP c)

/-- Closed typing of `ex59_constStepP c : tySubst1 ex59_stepTy ITy.nat`. -/
theorem ex59_constStepP_hasType (c : Nat) :
    HasType interpSig interpTermSig [] [] (ex59_constStepP c) (tySubst1 ex59_stepTy ITy.nat) :=
  HasType.tlam (HasType.lam (HasKind.tconst (S := interpSig) InterpTySym.nat)
    (HasType.lam (HasKind.tvar rfl) (HasType.const (F := interpTermSig) (InterpSym.natLit c))))

/-- Evaluating `ex59_constStep c` on any type `a` and arguments `x, y` reduces to `ITerm.natLit c`. -/
theorem ex59_constStep_reduces (c : Nat) (a : ITy) (x y : ITerm) :
    IStepStar (FTerm.app (FTerm.app (FTerm.tapp (ex59_constStep c) a) x) y) (ITerm.natLit c) := by
  induction x using Quotient.ind with | _ x0 =>
    induction y using Quotient.ind with | _ y0 =>
      have h1 : PStep (.app (.app (.tapp (ex59_constStepP c) a) x0) y0)
          (.app (.app (.lam ITy.nat (.lam a (mkNat c))) x0) y0) :=
        PStep.appL (PStep.appL (PStep.betaTy .star _ a))
      have h2 : PStep (.app (.app (.lam ITy.nat (.lam a (mkNat c))) x0) y0)
          (.app (.lam a (mkNat c)) y0) :=
        PStep.appL (PStep.betaTm ITy.nat (.lam a (mkNat c)) x0)
      have h3 : PStep (.app (.lam a (mkNat c)) y0) (mkNat c) :=
        PStep.betaTm a (mkNat c) y0
      exact istepStar_of_pstepStar (RedStar.head h1 (RedStar.head h2 (RedStar.single h3)))

/-- Helper: `tmSubst (upTmSubst gamma) (tmShift u) = tmShift (tmSubst gamma u)`. -/
theorem tmSubst_upTmSubst_tmShift (gamma : Nat -> IPreterm) (u : IPreterm) :
    tmSubst (upTmSubst gamma) (tmShift u) = tmShift (tmSubst gamma u) := by
  simp only [tmShift, tmSubst_tmRename, tmRename_tmSubst]; rfl

/-- In Example 5.9, `J(foldl) * nat f t J(nil)` reduces to `t + 1` for ANY step function `f`,
completely discarding `f`. -/
theorem ex59_foldl_nil_reduces (f t : ITerm) :
    IStepStar
      (FTerm.app (FTerm.app (FTerm.app (FTerm.tapp ex59_foldl ITy.nat) f) t) ex59_nil)
      (ITerm.binOp .plus ITy.nat t (ITerm.natLit 1)) := by
  induction f using Quotient.ind with | _ f0 =>
    induction t using Quotient.ind with | _ t0 =>
      have h1 : PStep (.app (.app (.app (.tapp ex59_foldlP ITy.nat) f0) t0) ex59_nilP)
          (.app (.app (.app (.lam (tySubst1 ex59_stepTy ITy.nat) (.lam ITy.nat (.lam ex59_listTy
            (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (.var 2)) (.var 1))
              (mkLift ITy.nat (mkNat 1)))))) f0) t0) ex59_nilP) :=
        PStep.appL (PStep.appL (PStep.appL (PStep.betaTy .star _ ITy.nat)))
      have h2 : PStep
          (.app (.app (.app (.lam (tySubst1 ex59_stepTy ITy.nat) (.lam ITy.nat (.lam ex59_listTy
            (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (.var 2)) (.var 1))
              (mkLift ITy.nat (mkNat 1)))))) f0) t0) ex59_nilP)
          (.app (.app (.lam ITy.nat (.lam ex59_listTy
            (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift (tmShift f0))) (.var 1))
              (mkLift ITy.nat (mkNat 1))))) t0) ex59_nilP) :=
        PStep.appL (PStep.appL (PStep.betaTm _ _ f0))
      have h3 : PStep
          (.app (.app (.lam ITy.nat (.lam ex59_listTy
            (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift (tmShift f0))) (.var 1))
              (mkLift ITy.nat (mkNat 1))))) t0) ex59_nilP)
          (.app (.lam ex59_listTy
            (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift f0)) (tmShift t0))
              (mkLift ITy.nat (mkNat 1)))) ex59_nilP) := by
        have hb := PStep.betaTm ITy.nat (.lam ex59_listTy
          (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift (tmShift f0))) (.var 1))
            (mkLift ITy.nat (mkNat 1)))) t0
        have heq : tmSubst1 (.lam ex59_listTy
            (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift (tmShift f0))) (.var 1))
              (mkLift ITy.nat (mkNat 1)))) t0 =
            .lam ex59_listTy
              (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift f0)) (tmShift t0))
                (mkLift ITy.nat (mkNat 1))) := by
          unfold tmSubst1
          simp only [tmSubst, mkBinOp, mkLift, mkNat, upTmSubst, consTm]
          rw [tmSubst_upTmSubst_tmShift]
          change Preterm.lam ex59_listTy
            (Preterm.app (Preterm.app (Preterm.tapp (Preterm.const BinOp.plus.toSym) ITy.nat)
              (Preterm.app (Preterm.app (Preterm.tapp (Preterm.var 0) ITy.nat)
                (tmShift (tmSubst1 (tmShift f0) t0))) (tmShift t0)))
              (Preterm.app (Preterm.tapp (Preterm.const InterpSym.lift) ITy.nat)
                (Preterm.const (InterpSym.natLit 1)))) = _
          rw [tmSubst1_tmShift]
        rw [heq] at hb
        exact PStep.appL hb
      have h4 : PStep
          (.app (.lam ex59_listTy
            (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift f0)) (tmShift t0))
              (mkLift ITy.nat (mkNat 1)))) ex59_nilP)
          (mkBinOp .plus ITy.nat (.app (.app (.tapp ex59_nilP ITy.nat) f0) t0)
            (mkLift ITy.nat (mkNat 1))) := by
        have hb := PStep.betaTm ex59_listTy
          (mkBinOp .plus ITy.nat (.app (.app (.tapp (.var 0) ITy.nat) (tmShift f0)) (tmShift t0))
            (mkLift ITy.nat (mkNat 1))) ex59_nilP
        have heq : tmSubst1 (mkBinOp .plus ITy.nat
            (.app (.app (.tapp (.var 0) ITy.nat) (tmShift f0)) (tmShift t0))
            (mkLift ITy.nat (mkNat 1))) ex59_nilP =
            mkBinOp .plus ITy.nat (.app (.app (.tapp ex59_nilP ITy.nat) f0) t0)
              (mkLift ITy.nat (mkNat 1)) := by
          change mkBinOp .plus ITy.nat
            (.app (.app (.tapp ex59_nilP ITy.nat) (tmSubst1 (tmShift f0) ex59_nilP))
              (tmSubst1 (tmShift t0) ex59_nilP)) (mkLift ITy.nat (mkNat 1)) = _
          rw [tmSubst1_tmShift, tmSubst1_tmShift]
        rw [heq] at hb; exact hb
      have h5 : PStep
          (mkBinOp .plus ITy.nat (.app (.app (.tapp ex59_nilP ITy.nat) f0) t0) (mkLift ITy.nat (mkNat 1)))
          (mkBinOp .plus ITy.nat
            (.app (.app (.lam (tySubst1 ex59_stepTy ITy.nat) (.lam ITy.nat (.var 0))) f0) t0)
            (mkLift ITy.nat (mkNat 1))) :=
        PStep.appL (PStep.appR (PStep.appL (PStep.appL (PStep.betaTy .star _ ITy.nat))))
      have h6 : PStep
          (mkBinOp .plus ITy.nat
            (.app (.app (.lam (tySubst1 ex59_stepTy ITy.nat) (.lam ITy.nat (.var 0))) f0) t0)
            (mkLift ITy.nat (mkNat 1)))
          (mkBinOp .plus ITy.nat (.app (.lam ITy.nat (.var 0)) t0) (mkLift ITy.nat (mkNat 1))) :=
        PStep.appL (PStep.appR (PStep.appL (PStep.betaTm _ _ f0)))
      have h7 : PStep
          (mkBinOp .plus ITy.nat (.app (.lam ITy.nat (.var 0)) t0) (mkLift ITy.nat (mkNat 1)))
          (mkBinOp .plus ITy.nat t0 (mkLift ITy.nat (mkNat 1))) :=
        PStep.appL (PStep.appR (PStep.betaTm _ _ t0))
      have h8 : PStep
          (mkBinOp .plus ITy.nat t0 (mkLift ITy.nat (mkNat 1)))
          (mkBinOp .plus ITy.nat t0 (mkNat 1)) :=
        PStep.appR (PStep.liftNat (mkNat 1) (RedStar.refl _))
      exact istepStar_of_pstepStar
        (RedStar.head h1 (RedStar.head h2 (RedStar.head h3 (RedStar.head h4
          (RedStar.head h5 (RedStar.head h6 (RedStar.head h7 (RedStar.single h8))))))))

/-- **Negative Control - Example 5.9 (Non-Safe `foldl` Breaks Strict Monotonicity, Czajka & Kop
2019, Section 5, arXiv p. 12):** Taking the two closed step functions `ex59_constStep 1` and
`ex59_constStep 0` (which evaluate to `1 > 0` on every argument), the non-safe interpretation
`ex59_foldl` collapses `foldl_nat(constStep 1, m, nil)` and `foldl_nat(constStep 0, m, nil)` to
the exact same unique normal form `ITerm.natLit (m + 1)` for every `m : Nat`, proving that
dropping safety (Definition 5.10) breaks strict monotonicity. -/
theorem example5_9_nonSafe_foldl_nonmonotonic (m : Nat) :
    (forall a x y,
      HasNormalForm IStep (FTerm.app (FTerm.app (FTerm.tapp (ex59_constStep 1) a) x) y)
        (ITerm.natLit 1) /\
      HasNormalForm IStep (FTerm.app (FTerm.app (FTerm.tapp (ex59_constStep 0) a) x) y)
        (ITerm.natLit 0)) /\
    HasNormalForm IStep
      (FTerm.app (FTerm.app (FTerm.app (FTerm.tapp ex59_foldl ITy.nat) (ex59_constStep 1))
        (ITerm.natLit m)) ex59_nil)
      (ITerm.natLit (m + 1)) /\
    HasNormalForm IStep
      (FTerm.app (FTerm.app (FTerm.app (FTerm.tapp ex59_foldl ITy.nat) (ex59_constStep 0))
        (ITerm.natLit m)) ex59_nil)
      (ITerm.natLit (m + 1)) := by
  have hnf_nat : forall k : Nat, IsNormalForm IStep (ITerm.natLit k) :=
    fun _ _ h => istep_natLit_false h
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro a x y
    exact And.intro (And.intro (ex59_constStep_reduces 1 a x y) (hnf_nat 1))
      (And.intro (ex59_constStep_reduces 0 a x y) (hnf_nat 0))
  . refine And.intro ?_ (hnf_nat (m + 1))
    exact RedStar.tail (ex59_foldl_nil_reduces (ex59_constStep 1) (ITerm.natLit m))
      (istep_binOpNat .plus m 1 (Conv.refl _))
  . refine And.intro ?_ (hnf_nat (m + 1))
    exact RedStar.tail (ex59_foldl_nil_reduces (ex59_constStep 0) (ITerm.natLit m))
      (istep_binOpNat .plus m 1 (Conv.refl _))

end PNP.Czajka19GirardCandidatesSNTheorem
