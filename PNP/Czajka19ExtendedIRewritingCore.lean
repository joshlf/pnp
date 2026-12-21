/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Czajka19SystemFomegaBetaSNCore

/-!
# Czajka & Kop (2019) Module 2: Extended Interpretation Terms Modulo Beta-Conversion and Rewriting

This module formalizes the term equivalence, substitution, generation, interpretation-term
rewriting, subject reduction, and local confluence foundations of Lukasz Czajka and Cynthia Kop,
*"Polymorphic Higher-Order Termination"* (*FSCD 2019*, LIPIcs Vol. 131, Art. 12, pp. 12:1-12:18,
`doi:10.4230/LIPIcs.FSCD.2019.12`; extended version `arXiv:1904.09859`, Section 2 Lemmas 2.4-2.7
and Section 4.1 Definitions 4.1-4.2, Lemma 4.3, Lemma 4.11, and local confluence for Lemma 4.5),
built strictly over `PNP.Huet80AbstractRewritingCore` and `PNP.Czajka19SystemFomegaBetaSNCore` with
zero Mathlib imports.

## Contents

1. **Equivalence Modulo Type Beta-Conversion (`PretermEquiv`), `FTerm`, and Lemma 2.4:**
   - Structural equivalence `PretermEquiv S F` identifying preterms modulo `TyConv S` on embedded
     type annotations, quotient type `FTerm S F := Quotient (pretermSetoid S F)` (Definition 2.5),
     kind consistency under conversion `hasKind_of_tyConv`, context conversion `CtxEquiv`, and
     **Lemma 2.4** (`lemma2_4_hasType_pretermEquiv`).
2. **Lemma 2.6 (Substitution), Type Uniqueness, and Lemma 2.7 (Generation):**
   - Context renaming and weakening for `HasType`, **Lemma 2.6(1)** (`lemma2_6_tmSubst`,
     `lemma2_6_tmSubst1`), **Lemma 2.6(2)** (`lemma2_6_tmTySubst`, `lemma2_6_tmTySubst1`),
     syntax-directed inversion lemmas, type uniqueness modulo `TyConv S`, and **Lemma 2.7**
     (`lemma2_7_generation`) with `chi_kappa` elimination of unused free type variables.
3. **Extended Interpretation Terms `I` (Definition 4.1) and Reduction `~>` (Definition 4.2):**
   - Interpretation type signature `interpSig` (`nat : *`), **Lemma 4.11**
     (`lemma4_11_closed_nf_interpType`), interpretation function symbols `interpTermSig`
     (`natLit n`, `plus`, `mult`, `flatten`, `lift`), one-step preterm reduction `PStep` (Rules
     1-13), stability under all renaming and substitution operations, exact bisimulation
     `pstep_equiv_compat` with `PretermEquiv`, lifted `IStep : ARS ITerm`, and exact `Acc`
     strong-normalization transfer `psn_iff_isn`.
4. **Lemma 4.3 (Subject Reduction), Local Confluence (`WCR`), and Huet80 Newman Integration:**
   - **Lemma 4.3** for both `PStep` and `IStep` (plus closedness preservation), full local
     confluence `pstep_wcr_mod_equiv` and `istep_wcr : WCR IStep`, well-typed restriction
     `TypedITerm` / `TypedIStep`, and direct integration with `PNP.Huet80AbstractRewritingCore`
     (`huet80_newman_lemma`, `Confluent`, `Convergent`, `convergent_normalForm_unique`).
-/

set_option autoImplicit false

namespace PNP.Czajka19ExtendedIRewritingCore

open PNP.Huet80AbstractRewritingCore
open PNP.Czajka19SystemFomegaBetaSNCore

/-! ## Section 1: Equivalence Modulo Type Beta-Conversion, `FTerm`, and Lemma 2.4 -/

/-- Structural equivalence `s equiv t` on System F_omega preterms identifying terms modulo
type-level beta-conversion `TyConv S` (Definition 2.3). -/
inductive PretermEquiv (S : TySig) (F : TermSig S) : Preterm S F -> Preterm S F -> Prop where
  -- Identical de Bruijn term variables.
  | var (i : Nat) : PretermEquiv S F (.var i) (.var i)
  -- Identical function symbol constants.
  | const (f : F.Sym) : PretermEquiv S F (.const f) (.const f)
  -- Term abstractions with beta-convertible binder types and equivalent bodies.
  | lam {ty1 ty2 : TyCon S} {b1 b2 : Preterm S F} :
      TyConv S ty1 ty2 -> PretermEquiv S F b1 b2 ->
      PretermEquiv S F (.lam ty1 b1) (.lam ty2 b2)
  -- Type abstractions with matching kinds and equivalent bodies.
  | tlam {k : Kind} {b1 b2 : Preterm S F} :
      PretermEquiv S F b1 b2 -> PretermEquiv S F (.tlam k b1) (.tlam k b2)
  -- Term applications with equivalent functions and arguments.
  | app {u1 u2 v1 v2 : Preterm S F} :
      PretermEquiv S F u1 u2 -> PretermEquiv S F v1 v2 ->
      PretermEquiv S F (.app u1 v1) (.app u2 v2)
  -- Type applications with equivalent terms and beta-convertible type arguments.
  | tapp {u1 u2 : Preterm S F} {ty1 ty2 : TyCon S} :
      PretermEquiv S F u1 u2 -> TyConv S ty1 ty2 ->
      PretermEquiv S F (.tapp u1 ty1) (.tapp u2 ty2)

/-- Reflexivity of `PretermEquiv`. -/
theorem pretermEquiv_refl {S : TySig} {F : TermSig S} :
    forall (t : Preterm S F), PretermEquiv S F t t
  | .var i => PretermEquiv.var i
  | .const f => PretermEquiv.const f
  | .lam _ body => PretermEquiv.lam (Conv.refl _) (pretermEquiv_refl body)
  | .tlam _ body => PretermEquiv.tlam (pretermEquiv_refl body)
  | .app u v => PretermEquiv.app (pretermEquiv_refl u) (pretermEquiv_refl v)
  | .tapp u _ => PretermEquiv.tapp (pretermEquiv_refl u) (Conv.refl _)

/-- Symmetry of `PretermEquiv`. -/
theorem pretermEquiv_symm {S : TySig} {F : TermSig S} {s t : Preterm S F}
    (h : PretermEquiv S F s t) : PretermEquiv S F t s := by
  induction h with
  | var i => exact PretermEquiv.var i
  | const f => exact PretermEquiv.const f
  | lam hty _ ih => exact PretermEquiv.lam hty.symm ih
  | tlam _ ih => exact PretermEquiv.tlam ih
  | app _ _ ih1 ih2 => exact PretermEquiv.app ih1 ih2
  | tapp _ hty ih => exact PretermEquiv.tapp ih hty.symm

/-- Transitivity of `PretermEquiv`. -/
theorem pretermEquiv_trans {S : TySig} {F : TermSig S} {r s t : Preterm S F}
    (h1 : PretermEquiv S F r s) (h2 : PretermEquiv S F s t) : PretermEquiv S F r t := by
  induction h1 generalizing t with
  | var _ => exact h2
  | const _ => exact h2
  | lam hty1 _ ih =>
      cases h2 with
      | lam hty2 hb2 => exact PretermEquiv.lam (Conv.trans hty1 hty2) (ih hb2)
  | tlam _ ih =>
      cases h2 with
      | tlam hb2 => exact PretermEquiv.tlam (ih hb2)
  | app _ _ ih1 ih2 =>
      cases h2 with
      | app hu2 hv2 => exact PretermEquiv.app (ih1 hu2) (ih2 hv2)
  | tapp _ hty1 ih =>
      cases h2 with
      | tapp hu2 hty2 => exact PretermEquiv.tapp (ih hu2) (Conv.trans hty1 hty2)

/-- `PretermEquiv S F` is an equivalence relation. -/
theorem pretermEquiv_equivalence (S : TySig) (F : TermSig S) :
    Equivalence (PretermEquiv S F) where
  refl := pretermEquiv_refl
  symm := pretermEquiv_symm
  trans := pretermEquiv_trans

/-- Setoid of preterms modulo `PretermEquiv S F`. -/
def pretermSetoid (S : TySig) (F : TermSig S) : Setoid (Preterm S F) where
  r := PretermEquiv S F
  iseqv := pretermEquiv_equivalence S F

/-- Terms modulo type beta-conversion (`Preterm S F / equiv`, Definition 2.5). -/
abbrev FTerm (S : TySig) (F : TermSig S) : Type :=
  Quotient (pretermSetoid S F)

/-- Canonical quotient injection from `Preterm S F` to `FTerm S F`. -/
def FTerm.mk {S : TySig} {F : TermSig S} (t : Preterm S F) : FTerm S F :=
  Quotient.mk (pretermSetoid S F) t

/-- Two quotient terms are equal iff their representatives are `PretermEquiv`. -/
theorem fterm_mk_eq_iff {S : TySig} {F : TermSig S} {s t : Preterm S F} :
    FTerm.mk s = FTerm.mk t <-> PretermEquiv S F s t :=
  Iff.intro (fun h => Quotient.exact h) (fun h => Quotient.sound h)

/-- `PretermEquiv` is preserved by term-variable renaming. -/
theorem pretermEquiv_tmRename {S : TySig} {F : TermSig S} (rho : Nat -> Nat)
    {s t : Preterm S F} (h : PretermEquiv S F s t) :
    PretermEquiv S F (tmRename rho s) (tmRename rho t) := by
  induction h generalizing rho with
  | var i => exact PretermEquiv.var (rho i)
  | const f => exact PretermEquiv.const f
  | lam hty _ ih => exact PretermEquiv.lam hty (ih (upRen rho))
  | tlam _ ih => exact PretermEquiv.tlam (ih rho)
  | app _ _ ih1 ih2 => exact PretermEquiv.app (ih1 rho) (ih2 rho)
  | tapp _ hty ih => exact PretermEquiv.tapp (ih rho) hty

/-- `PretermEquiv` is preserved by type-variable renaming. -/
theorem pretermEquiv_tmTyRename {S : TySig} {F : TermSig S} (rho : Nat -> Nat)
    {s t : Preterm S F} (h : PretermEquiv S F s t) :
    PretermEquiv S F (tmTyRename rho s) (tmTyRename rho t) := by
  induction h generalizing rho with
  | var i => exact PretermEquiv.var i
  | const f => exact PretermEquiv.const f
  | lam hty _ ih => exact PretermEquiv.lam (tyConv_tyRename rho hty) (ih rho)
  | tlam _ ih => exact PretermEquiv.tlam (ih (upRen rho))
  | app _ _ ih1 ih2 => exact PretermEquiv.app (ih1 rho) (ih2 rho)
  | tapp _ hty ih => exact PretermEquiv.tapp (ih rho) (tyConv_tyRename rho hty)

/-- `PretermEquiv` is preserved by parallel term substitution. -/
theorem pretermEquiv_tmSubst {S : TySig} {F : TermSig S} {s t : Preterm S F}
    {g1 g2 : Nat -> Preterm S F}
    (hst : PretermEquiv S F s t)
    (hg : forall i, PretermEquiv S F (g1 i) (g2 i)) :
    PretermEquiv S F (tmSubst g1 s) (tmSubst g2 t) := by
  induction hst generalizing g1 g2 with
  | var i => exact hg i
  | const f => exact PretermEquiv.const f
  | lam hty _ ih =>
      apply PretermEquiv.lam hty
      apply ih
      intro i
      cases i with
      | zero => exact PretermEquiv.var 0
      | succ j => exact pretermEquiv_tmRename (fun x => x + 1) (hg j)
  | tlam _ ih =>
      apply PretermEquiv.tlam
      apply ih
      intro i
      exact pretermEquiv_tmTyRename (fun x => x + 1) (hg i)
  | app _ _ ih1 ih2 => exact PretermEquiv.app (ih1 hg) (ih2 hg)
  | tapp _ hty ih => exact PretermEquiv.tapp (ih hg) hty

/-- `PretermEquiv` is preserved by single-variable term substitution. -/
theorem pretermEquiv_tmSubst1 {S : TySig} {F : TermSig S} {b1 b2 u1 u2 : Preterm S F}
    (hb : PretermEquiv S F b1 b2) (hu : PretermEquiv S F u1 u2) :
    PretermEquiv S F (tmSubst1 b1 u1) (tmSubst1 b2 u2) := by
  apply pretermEquiv_tmSubst hb
  intro i
  cases i with
  | zero => exact hu
  | succ j => exact PretermEquiv.var j

/-- `PretermEquiv` is preserved by parallel type substitution. -/
theorem pretermEquiv_tmTySubst {S : TySig} {F : TermSig S} {s t : Preterm S F}
    {sig1 sig2 : Nat -> TyCon S}
    (hst : PretermEquiv S F s t)
    (hsig : forall i, TyConv S (sig1 i) (sig2 i)) :
    PretermEquiv S F (tmTySubst sig1 s) (tmTySubst sig2 t) := by
  induction hst generalizing sig1 sig2 with
  | var i => exact PretermEquiv.var i
  | const f => exact PretermEquiv.const f
  | lam hty _ ih =>
      have hconv : TyConv S (tySubst sig1 _) (tySubst sig2 _) :=
        Conv.trans (tyConv_tySubst sig1 hty) (tyConv_tySubst_map _ sig1 sig2 hsig)
      exact PretermEquiv.lam hconv (ih hsig)
  | tlam _ ih =>
      apply PretermEquiv.tlam
      apply ih
      intro i
      cases i with
      | zero => exact Conv.refl _
      | succ j => exact tyConv_tyRename (fun x => x + 1) (hsig j)
  | app _ _ ih1 ih2 => exact PretermEquiv.app (ih1 hsig) (ih2 hsig)
  | tapp _ hty ih =>
      have hconv : TyConv S (tySubst sig1 _) (tySubst sig2 _) :=
        Conv.trans (tyConv_tySubst sig1 hty) (tyConv_tySubst_map _ sig1 sig2 hsig)
      exact PretermEquiv.tapp (ih hsig) hconv

/-- `PretermEquiv` is preserved by single-variable type substitution. -/
theorem pretermEquiv_tmTySubst1 {S : TySig} {F : TermSig S} {b1 b2 : Preterm S F}
    {ty1 ty2 : TyCon S}
    (hb : PretermEquiv S F b1 b2) (hty : TyConv S ty1 ty2) :
    PretermEquiv S F (tmTySubst1 b1 ty1) (tmTySubst1 b2 ty2) := by
  apply pretermEquiv_tmTySubst hb
  intro i
  cases i with
  | zero => exact hty
  | succ _ => exact Conv.refl _

/-- Quotient-lifted variable term constructor. -/
def FTerm.var {S : TySig} {F : TermSig S} (i : Nat) : FTerm S F :=
  FTerm.mk (.var i)

/-- Quotient-lifted function symbol constant constructor. -/
def FTerm.const {S : TySig} {F : TermSig S} (f : F.Sym) : FTerm S F :=
  FTerm.mk (.const f)

/-- Quotient-lifted term abstraction constructor. -/
def FTerm.lam {S : TySig} {F : TermSig S} (ty : TyCon S) : FTerm S F -> FTerm S F :=
  Quotient.lift (fun b => FTerm.mk (.lam ty b))
    (fun _ _ h => Quotient.sound (PretermEquiv.lam (Conv.refl ty) h))

/-- Quotient-lifted type abstraction constructor. -/
def FTerm.tlam {S : TySig} {F : TermSig S} (k : Kind) : FTerm S F -> FTerm S F :=
  Quotient.lift (fun b => FTerm.mk (.tlam k b))
    (fun _ _ h => Quotient.sound (PretermEquiv.tlam h))

/-- Quotient-lifted term application constructor. -/
def FTerm.app {S : TySig} {F : TermSig S} (x y : FTerm S F) : FTerm S F :=
  Quotient.lift
    (fun u => Quotient.lift (fun v => FTerm.mk (.app u v))
      (fun _ _ hv => Quotient.sound (PretermEquiv.app (pretermEquiv_refl u) hv)) y)
    (fun u1 u2 hu => by
      induction y using Quotient.ind with
      | _ v => exact Quotient.sound (PretermEquiv.app hu (pretermEquiv_refl v))) x

/-- Quotient-lifted type application constructor. -/
def FTerm.tapp {S : TySig} {F : TermSig S} (x : FTerm S F) (ty : TyCon S) : FTerm S F :=
  Quotient.lift (fun u => FTerm.mk (.tapp u ty))
    (fun _ _ hu => Quotient.sound (PretermEquiv.tapp hu (Conv.refl ty))) x

/-- Quotient-lifted single-variable term substitution. -/
def FTerm.tmSubst1 {S : TySig} {F : TermSig S} (x y : FTerm S F) : FTerm S F :=
  Quotient.lift
    (fun b => Quotient.lift (fun u => FTerm.mk (Czajka19SystemFomegaBetaSNCore.tmSubst1 b u))
      (fun _ _ hu => Quotient.sound (pretermEquiv_tmSubst1 (pretermEquiv_refl b) hu)) y)
    (fun b1 b2 hb => by
      induction y using Quotient.ind with
      | _ u => exact Quotient.sound (pretermEquiv_tmSubst1 hb (pretermEquiv_refl u))) x

/-- Quotient-lifted single-variable type substitution. -/
def FTerm.tmTySubst1 {S : TySig} {F : TermSig S} (x : FTerm S F) (ty : TyCon S) : FTerm S F :=
  Quotient.lift (fun b => FTerm.mk (Czajka19SystemFomegaBetaSNCore.tmTySubst1 b ty))
    (fun _ _ hb => Quotient.sound (pretermEquiv_tmTySubst1 hb (Conv.refl ty))) x

/-- Quotient-lifted term variable shift. -/
def FTerm.tmShift {S : TySig} {F : TermSig S} : FTerm S F -> FTerm S F :=
  Quotient.lift (fun u => FTerm.mk (Czajka19SystemFomegaBetaSNCore.tmShift u))
    (fun _ _ hu => Quotient.sound (pretermEquiv_tmRename (fun i => i + 1) hu))

/-- Quotient-lifted type variable shift. -/
def FTerm.tmTyShift {S : TySig} {F : TermSig S} : FTerm S F -> FTerm S F :=
  Quotient.lift (fun u => FTerm.mk (Czajka19SystemFomegaBetaSNCore.tmTyShift u))
    (fun _ _ hu => Quotient.sound (pretermEquiv_tmTyRename (fun i => i + 1) hu))

/-- Quotient `lam` respects beta-conversion of the binder type annotation. -/
theorem fterm_lam_tyConv {S : TySig} {F : TermSig S} {ty1 ty2 : TyCon S}
    (hty : TyConv S ty1 ty2) (x : FTerm S F) :
    FTerm.lam ty1 x = FTerm.lam ty2 x := by
  induction x using Quotient.ind with
  | _ b => exact Quotient.sound (PretermEquiv.lam hty (pretermEquiv_refl b))

/-- Quotient `tapp` respects beta-conversion of the type argument. -/
theorem fterm_tapp_tyConv {S : TySig} {F : TermSig S} (x : FTerm S F) {ty1 ty2 : TyCon S}
    (hty : TyConv S ty1 ty2) :
    FTerm.tapp x ty1 = FTerm.tapp x ty2 := by
  induction x using Quotient.ind with
  | _ u => exact Quotient.sound (PretermEquiv.tapp (pretermEquiv_refl u) hty)

/-- Well-kinded beta-convertible type constructors must have identical kinds. -/
theorem hasKind_of_tyConv {S : TySig} {Delta : List Kind} {t1 t2 : TyCon S} {k1 k2 : Kind}
    (h1 : HasKind S Delta t1 k1) (h2 : HasKind S Delta t2 k2) (hc : TyConv S t1 t2) :
    k1 = k2 := by
  cases tyBeta_cr _ _ hc with
  | intro w hw =>
      have hw1 := tyBetaStar_subject_reduction h1 hw.1
      have hw2 := tyBetaStar_subject_reduction h2 hw.2
      exact hasKind_unique hw1 hw2

/-- Predicate stating that all embedded type annotations inside preterm `t` are well-kinded
under kind context `Delta`. -/
def WellKindedPreterm (S : TySig) (F : TermSig S) : List Kind -> Preterm S F -> Prop
  | _, .var _ => True
  | _, .const _ => True
  | Delta, .lam ty body => HasKind S Delta ty .star /\ WellKindedPreterm S F Delta body
  | Delta, .tlam k body => WellKindedPreterm S F (k :: Delta) body
  | Delta, .app t1 t2 => WellKindedPreterm S F Delta t1 /\ WellKindedPreterm S F Delta t2
  | Delta, .tapp t ty => WellKindedPreterm S F Delta t /\ exists k, HasKind S Delta ty k

/-- Every well-typed preterm has well-kinded embedded type annotations. -/
theorem hasType_wellKindedPreterm {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F Delta Gamma t tau) : WellKindedPreterm S F Delta t := by
  induction ht with
  | var _ _ => trivial
  | const _ => trivial
  | lam hty _ ih => exact And.intro hty ih
  | tlam _ ih => exact ih
  | app _ _ ih1 ih2 => exact And.intro ih1 ih2
  | tapp _ hty ih => exact And.intro ih (Exists.intro _ hty)
  | conv _ _ _ ih => exact ih

/-- Pointwise beta-conversion equivalence of term typing contexts `Gamma1` and `Gamma2`. -/
inductive CtxEquiv (S : TySig) : List (TyCon S) -> List (TyCon S) -> Prop where
  -- Empty contexts are equivalent.
  | nil : CtxEquiv S [] []
  -- Cons of beta-convertible types onto equivalent tail contexts.
  | cons {a b : TyCon S} {g1 g2 : List (TyCon S)} :
      TyConv S a b -> CtxEquiv S g1 g2 -> CtxEquiv S (a :: g1) (b :: g2)

/-- Reflexivity of `CtxEquiv`. -/
theorem ctxEquiv_refl {S : TySig} : forall (Gamma : List (TyCon S)), CtxEquiv S Gamma Gamma
  | [] => CtxEquiv.nil
  | _ :: xs => CtxEquiv.cons (Conv.refl _) (ctxEquiv_refl xs)

/-- Lookup in beta-convertible contexts yields beta-convertible types. -/
theorem ctxEquiv_get {S : TySig} {g1 g2 : List (TyCon S)} (heq : CtxEquiv S g1 g2) :
    forall (i : Nat) (t1 : TyCon S),
      ctxGet g1 i = some t1 -> exists t2, ctxGet g2 i = some t2 /\ TyConv S t1 t2 := by
  induction heq with
  | nil =>
      intro i t1 hg
      cases hg
  | cons hty _ ih =>
      intro i t1 hg
      cases i with
      | zero =>
          cases Option.some.inj hg
          exact Exists.intro _ (And.intro rfl hty)
      | succ j => exact ih j t1 hg

/-- Shifting all types in beta-convertible contexts preserves `CtxEquiv`. -/
theorem ctxEquiv_tyShift {S : TySig} {g1 g2 : List (TyCon S)} (heq : CtxEquiv S g1 g2) :
    CtxEquiv S (g1.map tyShift) (g2.map tyShift) := by
  induction heq with
  | nil => exact CtxEquiv.nil
  | cons hty _ ih => exact CtxEquiv.cons (tyConv_tyRename (fun x => x + 1) hty) ih

/-- Typing is invariant under replacing `Gamma` with a beta-convertible well-formed context. -/
theorem hasType_ctxEquiv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {g1 g2 : List (TyCon S)} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F Delta g1 t tau)
    (heq : CtxEquiv S g1 g2)
    (hwf : CtxWF S Delta g2) :
    HasType S F Delta g2 t tau := by
  induction ht generalizing g2 with
  | var hg hk =>
      cases ctxEquiv_get heq _ _ hg with
      | intro t2 ht2 =>
          exact HasType.conv (HasType.var ht2.1 (hwf _ _ ht2.1)) ht2.2.symm hk
  | const f => exact HasType.const f
  | lam hty _ ih =>
      exact HasType.lam hty (ih (CtxEquiv.cons (Conv.refl _) heq) (ctxWF_cons hwf hty))
  | tlam _ ih =>
      exact HasType.tlam (ih (ctxEquiv_tyShift heq) (ctxWF_tyShift hwf))
  | app _ _ ih1 ih2 => exact HasType.app (ih1 heq hwf) (ih2 heq hwf)
  | tapp _ hty ih => exact HasType.tapp (ih heq hwf) hty
  | conv _ hc hk ih => exact HasType.conv (ih heq hwf) hc hk

/-- **Lemma 2.4 (Czajka & Kop 2019, Section 2):** Typing is invariant under `PretermEquiv`
(`s equiv t`) for any well-kinded preterm `t` in a well-formed context. -/
theorem lemma2_4_hasType_pretermEquiv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {s t : Preterm S F} {tau : TyCon S}
    (hs : HasType S F Delta Gamma s tau)
    (heq : PretermEquiv S F s t)
    (hwk : WellKindedPreterm S F Delta t)
    (hwf : CtxWF S Delta Gamma) :
    HasType S F Delta Gamma t tau := by
  induction hs generalizing t with
  | var hg hk =>
      cases heq
      exact HasType.var hg hk
  | const f =>
      cases heq
      exact HasType.const f
  | @lam Delta' Gamma' ty1 ret body hty1 hbody ih =>
      cases heq with
      | @lam _ ty2 _ b2 htyc hbeq =>
          have hty2 : HasKind S Delta' ty2 .star := hwk.1
          have hb1 : HasType S F Delta' (ty2 :: Gamma') b2 ret :=
            hasType_ctxEquiv (ih hbeq hwk.2 (ctxWF_cons hwf hty1))
              (CtxEquiv.cons htyc (ctxEquiv_refl Gamma')) (ctxWF_cons hwf hty2)
          have hret : HasKind S Delta' ret .star := hasType_type_kind hbody
          exact HasType.conv (HasType.lam hty2 hb1)
            (tyConv_tarr htyc.symm (Conv.refl ret)) (HasKind.tarr hty1 hret)
  | tlam _ ih =>
      cases heq with
      | tlam hbeq =>
          exact HasType.tlam (ih hbeq hwk (ctxWF_tyShift hwf))
  | app _ _ ih1 ih2 =>
      cases heq with
      | app hu hv => exact HasType.app (ih1 hu hwk.1 hwf) (ih2 hv hwk.2 hwf)
  | @tapp Delta' Gamma' u1 k rho ty1 _ hty1 ih =>
      cases heq with
      | @tapp _ u2 _ ty2 hu htyc =>
          cases hwk.2 with
          | intro k2 hty2 =>
              have hkeq : k = k2 := hasKind_of_tyConv hty1 hty2 htyc
              subst hkeq
              have hu2 : HasType S F Delta' Gamma' u2 (.tforall k rho) := ih hu hwk.1 hwf
              have hbody_k : HasKind S (k :: Delta') rho .star := by
                cases hasType_type_kind hu2 with
                | tforall hb => exact hb
              exact HasType.conv (HasType.tapp hu2 hty2)
                (tyConv_tySubst1 (Conv.refl rho) htyc.symm)
                (hasKind_tySubst1 hbody_k hty1)
  | conv _ hc hk ih => exact HasType.conv (ih heq hwk hwf) hc hk

/-- Typing judgment lifted to quotient terms `FTerm S F` (Definition 2.5). -/
def FTerm.HasType (S : TySig) (F : TermSig S) (Delta : List Kind) (Gamma : List (TyCon S))
    (x : FTerm S F) (tau : TyCon S) : Prop :=
  exists t : Preterm S F, x = FTerm.mk t /\ Czajka19SystemFomegaBetaSNCore.HasType S F Delta Gamma t tau

/-- Quotient typing on a well-kinded preterm representative coincides with `HasType`. -/
theorem fterm_hasType_mk_iff {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {tau : TyCon S}
    (hwk : WellKindedPreterm S F Delta t) (hwf : CtxWF S Delta Gamma) :
    FTerm.HasType S F Delta Gamma (FTerm.mk t) tau <->
    Czajka19SystemFomegaBetaSNCore.HasType S F Delta Gamma t tau := by
  constructor
  . intro h
    cases h with
    | intro s hs =>
        have heq : PretermEquiv S F s t := fterm_mk_eq_iff.mp hs.1.symm
        exact lemma2_4_hasType_pretermEquiv hs.2 heq hwk hwf
  . intro h
    exact Exists.intro t (And.intro rfl h)

/-! ## Section 2: Lemma 2.6 (Substitution), Type Uniqueness, and Lemma 2.7 (Generation) -/

/-- Typing is preserved under any context-respecting term-variable renaming. -/
theorem hasType_tmRename {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma Gamma' : List (TyCon S)} {rho : Nat -> Nat} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F Delta Gamma t tau)
    (hrho : forall i ty, ctxGet Gamma i = some ty -> ctxGet Gamma' (rho i) = some ty) :
    HasType S F Delta Gamma' (tmRename rho t) tau := by
  induction ht generalizing Gamma' rho with
  | var hg hk => exact HasType.var (hrho _ _ hg) hk
  | const f => exact HasType.const f
  | lam hty _ ih =>
      apply HasType.lam hty
      apply ih
      intro i ty hg
      cases i with
      | zero => exact hg
      | succ j => exact hrho j ty hg
  | tlam _ ih =>
      apply HasType.tlam
      apply ih
      intro i ty hg
      rw [ctxGet_map] at hg
      cases h0 : ctxGet _ i with
      | none => rw [h0] at hg; cases hg
      | some ty0 =>
          rw [h0] at hg
          cases Option.some.inj hg
          rw [ctxGet_map, hrho i ty0 h0]
          rfl
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hrho) (ih2 hrho)
  | tapp _ hty ih => exact HasType.tapp (ih hrho) hty
  | conv _ hc hk ih => exact HasType.conv (ih hrho) hc hk

/-- Weakening of typing by prepending a term variable binder to `Gamma`. -/
theorem hasType_tmShift {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {tau sigma : TyCon S}
    (ht : HasType S F Delta Gamma t tau) :
    HasType S F Delta (sigma :: Gamma) (tmShift t) tau :=
  hasType_tmRename ht (fun _ _ hg => hg)

/-- Helper: `tyShift` commutes with `tyRename` across a mapped list of types. -/
theorem list_map_tyShift_tyRename {S : TySig} (rho : Nat -> Nat) :
    forall (Gamma0 : List (TyCon S)),
      (Gamma0.map (tyRename rho)).map tyShift = (Gamma0.map tyShift).map (tyRename (upRen rho))
  | [] => rfl
  | x :: xs => by
      simp only [List.map, tyShift, tyRename_comp]
      rw [list_map_tyShift_tyRename rho xs]
      rfl

/-- Helper: `tyShift` commutes with `tySubst` across a mapped list of types. -/
theorem list_map_tyShift_tySubst {S : TySig} (sigma : Nat -> TyCon S) :
    forall (Gamma0 : List (TyCon S)),
      (Gamma0.map (tySubst sigma)).map tyShift =
      (Gamma0.map tyShift).map (tySubst (upTySubst sigma))
  | [] => rfl
  | x :: xs => by
      simp only [List.map, tyShift, tyRename_tySubst, tySubst_tyRename]
      rw [list_map_tyShift_tySubst sigma xs]
      rfl

/-- Typing is preserved under any context-respecting type-variable renaming. -/
theorem hasType_tmTyRename {S : TySig} {F : TermSig S} {Delta Delta' : List Kind}
    {Gamma : List (TyCon S)} {rho : Nat -> Nat} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F Delta Gamma t tau)
    (hrho : forall i k, ctxGet Delta i = some k -> ctxGet Delta' (rho i) = some k) :
    HasType S F Delta' (Gamma.map (tyRename rho)) (tmTyRename rho t) (tyRename rho tau) := by
  induction ht generalizing Delta' rho with
  | var hg hk =>
      apply HasType.var
      . rw [ctxGet_map, hg]; rfl
      . exact hasKind_tyRename hk hrho
  | const f =>
      have hcl : IsClosedTy (F.typeOf f) := hasKind_nil_isClosedTy (F.typeOf_kind f)
      rw [tyRename_closed hcl rho]
      exact HasType.const f
  | lam hty _ ih =>
      exact HasType.lam (hasKind_tyRename hty hrho) (ih hrho)
  | @tlam _ Gamma0 k _ _ _ ih =>
      apply HasType.tlam
      rw [list_map_tyShift_tyRename rho Gamma0]
      apply ih
      intro i k' hg
      cases i with
      | zero => exact hg
      | succ j => exact hrho j k' hg
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hrho) (ih2 hrho)
  | tapp _ hty ih =>
      rw [tyRename_tySubst1]
      exact HasType.tapp (ih hrho) (hasKind_tyRename hty hrho)
  | conv _ hc hk ih =>
      exact HasType.conv (ih hrho) (tyConv_tyRename rho hc) (hasKind_tyRename hk hrho)

/-- Weakening of typing by prepending a kind binder to `Delta`. -/
theorem hasType_tmTyShift {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {tau : TyCon S} {k : Kind}
    (ht : HasType S F Delta Gamma t tau) :
    HasType S F (k :: Delta) (Gamma.map tyShift) (tmTyShift t) (tyShift tau) :=
  hasType_tmTyRename ht (fun _ _ hg => hg)

/-- **Lemma 2.6(1) (Parallel Term Substitution, Czajka & Kop 2019, Section 2):** Parallel term
substitution preserves typing. -/
theorem lemma2_6_tmSubst {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma Gamma' : List (TyCon S)} {gamma : Nat -> Preterm S F} {t : Preterm S F}
    {tau : TyCon S}
    (ht : HasType S F Delta Gamma t tau)
    (hg : forall i ty, ctxGet Gamma i = some ty -> HasType S F Delta Gamma' (gamma i) ty) :
    HasType S F Delta Gamma' (tmSubst gamma t) tau := by
  induction ht generalizing Gamma' gamma with
  | var hget _ => exact hg _ _ hget
  | const f => exact HasType.const f
  | lam hty _ ih =>
      apply HasType.lam hty
      apply ih
      intro i ty hget
      cases i with
      | zero =>
          cases Option.some.inj hget
          exact HasType.var rfl hty
      | succ j => exact hasType_tmShift (hg j ty hget)
  | tlam _ ih =>
      apply HasType.tlam
      apply ih
      intro i ty hget
      rw [ctxGet_map] at hget
      cases h0 : ctxGet _ i with
      | none => rw [h0] at hget; cases hget
      | some ty0 =>
          rw [h0] at hget
          cases Option.some.inj hget
          exact hasType_tmTyShift (hg i ty0 h0)
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hg) (ih2 hg)
  | tapp _ hty ih => exact HasType.tapp (ih hg) hty
  | conv _ hc hk ih => exact HasType.conv (ih hg) hc hk

/-- **Lemma 2.6(1) (Single-Variable Term Substitution):** If `Delta; sigma :: Gamma |- t : tau`
and `Delta; Gamma |- u : sigma`, then `Delta; Gamma |- t[0 := u] : tau`. -/
theorem lemma2_6_tmSubst1 {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t u : Preterm S F} {sigma tau : TyCon S}
    (ht : HasType S F Delta (sigma :: Gamma) t tau)
    (hu : HasType S F Delta Gamma u sigma)
    (hwf : CtxWF S Delta Gamma) :
    HasType S F Delta Gamma (tmSubst1 t u) tau := by
  apply lemma2_6_tmSubst ht
  intro i ty hget
  cases i with
  | zero =>
      cases Option.some.inj hget
      exact hu
  | succ j => exact HasType.var hget (hwf j ty hget)

/-- **Lemma 2.6(2) (Parallel Type Substitution, Czajka & Kop 2019, Section 2):** Parallel type
substitution preserves typing. -/
theorem lemma2_6_tmTySubst {S : TySig} {F : TermSig S} {Delta Delta' : List Kind}
    {Gamma : List (TyCon S)} {sigma : Nat -> TyCon S} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F Delta Gamma t tau)
    (hsig : forall i k, ctxGet Delta i = some k -> HasKind S Delta' (sigma i) k) :
    HasType S F Delta' (Gamma.map (tySubst sigma)) (tmTySubst sigma t) (tySubst sigma tau) := by
  induction ht generalizing Delta' sigma with
  | var hg hk =>
      apply HasType.var
      . rw [ctxGet_map, hg]; rfl
      . exact hasKind_tySubst hk hsig
  | const f =>
      have hcl : IsClosedTy (F.typeOf f) := hasKind_nil_isClosedTy (F.typeOf_kind f)
      rw [tySubst_closed hcl sigma]
      exact HasType.const f
  | lam hty _ ih =>
      exact HasType.lam (hasKind_tySubst hty hsig) (ih hsig)
  | @tlam _ Gamma0 k _ _ _ ih =>
      apply HasType.tlam
      rw [list_map_tyShift_tySubst sigma Gamma0]
      apply ih
      intro i k' hg
      cases i with
      | zero => exact HasKind.tvar hg
      | succ j => exact hasKind_tyShift (hsig j k' hg)
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hsig) (ih2 hsig)
  | tapp _ hty ih =>
      rw [tySubst_tySubst1]
      exact HasType.tapp (ih hsig) (hasKind_tySubst hty hsig)
  | conv _ hc hk ih =>
      exact HasType.conv (ih hsig) (tyConv_tySubst sigma hc) (hasKind_tySubst hk hsig)

/-- **Lemma 2.6(2) (Single-Variable Type Substitution):** Substituting a type `u : k` for
index `0` preserves typing. -/
theorem lemma2_6_tmTySubst1 {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {tau u : TyCon S} {k : Kind}
    (ht : HasType S F (k :: Delta) (Gamma.map tyShift) t tau)
    (hu : HasKind S Delta u k) :
    HasType S F Delta Gamma (tmTySubst1 t u) (tySubst1 tau u) := by
  have hsub := lemma2_6_tmTySubst ht (sigma := consTy u TyCon.tvar) (fun i k' hg => by
    cases i with
    | zero =>
        cases Option.some.inj hg
        exact hu
    | succ j => exact HasKind.tvar hg)
  have hmap : forall (xs : List (TyCon S)),
      (xs.map tyShift).map (tySubst (consTy u TyCon.tvar)) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map]
        change tySubst1 (tyShift x) u :: _ = _
        rw [tySubst1_tyShift x u, ih]
  rw [hmap Gamma] at hsub
  exact hsub

/-- Structural inversion for term variables. -/
theorem hasType_var_inv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {i : Nat} {sigma : TyCon S}
    (ht : HasType S F Delta Gamma (.var i) sigma) :
    exists ty, ctxGet Gamma i = some ty /\ HasKind S Delta ty .star /\ TyConv S ty sigma := by
  generalize heq : Preterm.var i = t at ht
  induction ht with
  | var hg hk =>
      cases heq
      exact Exists.intro _ (And.intro hg (And.intro hk (Conv.refl _)))
  | conv _ hc _ ih =>
      cases ih heq with
      | intro ty hty =>
          exact Exists.intro ty (And.intro hty.1 (And.intro hty.2.1 (Conv.trans hty.2.2 hc)))
  | const _ | lam _ _ | tlam _ | app _ _ | tapp _ _ => cases heq

/-- Structural inversion for function symbol constants. -/
theorem hasType_const_inv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {f : F.Sym} {sigma : TyCon S}
    (ht : HasType S F Delta Gamma (.const f) sigma) :
    TyConv S (F.typeOf f) sigma := by
  generalize heq : Preterm.const f = t at ht
  induction ht with
  | const _ =>
      cases heq
      exact Conv.refl _
  | conv _ hc _ ih => exact Conv.trans (ih heq) hc
  | var _ _ | lam _ _ | tlam _ | app _ _ | tapp _ _ => cases heq

/-- Structural inversion for term abstractions. -/
theorem hasType_lam_inv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {ty : TyCon S} {body : Preterm S F} {sigma : TyCon S}
    (ht : HasType S F Delta Gamma (.lam ty body) sigma) :
    exists ret, HasKind S Delta ty .star /\
      HasType S F Delta (ty :: Gamma) body ret /\
      TyConv S (.tarr ty ret) sigma := by
  generalize heq : Preterm.lam ty body = t at ht
  induction ht with
  | lam hty hbody =>
      cases heq
      exact Exists.intro _ (And.intro hty (And.intro hbody (Conv.refl _)))
  | conv _ hc _ ih =>
      cases ih heq with
      | intro ret hret =>
          exact Exists.intro ret (And.intro hret.1 (And.intro hret.2.1 (Conv.trans hret.2.2 hc)))
  | var _ _ | const _ | tlam _ | app _ _ | tapp _ _ => cases heq

/-- Structural inversion for type abstractions. -/
theorem hasType_tlam_inv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {k : Kind} {body : Preterm S F} {sigma : TyCon S}
    (ht : HasType S F Delta Gamma (.tlam k body) sigma) :
    exists ret, HasType S F (k :: Delta) (Gamma.map tyShift) body ret /\
      TyConv S (.tforall k ret) sigma := by
  generalize heq : Preterm.tlam k body = t at ht
  induction ht with
  | tlam hbody =>
      cases heq
      exact Exists.intro _ (And.intro hbody (Conv.refl _))
  | conv _ hc _ ih =>
      cases ih heq with
      | intro ret hret =>
          exact Exists.intro ret (And.intro hret.1 (Conv.trans hret.2 hc))
  | var _ _ | const _ | lam _ _ | app _ _ | tapp _ _ => cases heq

/-- Structural inversion for term applications. -/
theorem hasType_app_inv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t1 t2 : Preterm S F} {sigma : TyCon S}
    (ht : HasType S F Delta Gamma (.app t1 t2) sigma) :
    exists tau sigma', HasType S F Delta Gamma t1 (.tarr tau sigma') /\
      HasType S F Delta Gamma t2 tau /\ TyConv S sigma' sigma := by
  generalize heq : Preterm.app t1 t2 = t at ht
  induction ht with
  | app h1 h2 =>
      cases heq
      exact Exists.intro _ (Exists.intro _ (And.intro h1 (And.intro h2 (Conv.refl _))))
  | conv _ hc _ ih =>
      cases ih heq with
      | intro tau htau =>
          cases htau with
          | intro sigma' hs =>
              exact Exists.intro tau (Exists.intro sigma'
                (And.intro hs.1 (And.intro hs.2.1 (Conv.trans hs.2.2 hc))))
  | var _ _ | const _ | lam _ _ | tlam _ | tapp _ _ => cases heq

/-- Structural inversion for type applications. -/
theorem hasType_tapp_inv {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {ty sigma : TyCon S}
    (ht : HasType S F Delta Gamma (.tapp t ty) sigma) :
    exists k rho, HasType S F Delta Gamma t (.tforall k rho) /\
      HasKind S Delta ty k /\ TyConv S (tySubst1 rho ty) sigma := by
  generalize heq : Preterm.tapp t ty = u at ht
  induction ht with
  | tapp h1 hty =>
      cases heq
      exact Exists.intro _ (Exists.intro _ (And.intro h1 (And.intro hty (Conv.refl _))))
  | conv _ hc _ ih =>
      cases ih heq with
      | intro k hk =>
          cases hk with
          | intro rho hrho =>
              exact Exists.intro k (Exists.intro rho
                (And.intro hrho.1 (And.intro hrho.2.1 (Conv.trans hrho.2.2 hc))))
  | var _ _ | const _ | lam _ _ | tlam _ | app _ _ => cases heq

/-- Uniqueness of types modulo type beta-conversion for Church-style System F_omega preterms. -/
theorem hasType_unique_mod_conv {S : TySig} {F : TermSig S} :
    forall {Delta : List Kind} {Gamma : List (TyCon S)} {t : Preterm S F}
      {sigma1 sigma2 : TyCon S},
      HasType S F Delta Gamma t sigma1 ->
      HasType S F Delta Gamma t sigma2 ->
      TyConv S sigma1 sigma2 := by
  intro Delta Gamma t
  induction t generalizing Delta Gamma with
  | var i =>
      intro s1 s2 h1 h2
      cases hasType_var_inv h1 with
      | intro ty1 ht1 =>
          cases hasType_var_inv h2 with
          | intro ty2 ht2 =>
              rw [ht1.1] at ht2
              cases Option.some.inj ht2.1
              exact Conv.trans ht1.2.2.symm ht2.2.2
  | const f =>
      intro s1 s2 h1 h2
      exact Conv.trans (hasType_const_inv h1).symm (hasType_const_inv h2)
  | lam ty body ih =>
      intro s1 s2 h1 h2
      cases hasType_lam_inv h1 with
      | intro r1 hr1 =>
          cases hasType_lam_inv h2 with
          | intro r2 hr2 =>
              have hreq := ih hr1.2.1 hr2.2.1
              exact Conv.trans hr1.2.2.symm (Conv.trans (tyConv_tarr (Conv.refl ty) hreq) hr2.2.2)
  | tlam k body ih =>
      intro s1 s2 h1 h2
      cases hasType_tlam_inv h1 with
      | intro r1 hr1 =>
          cases hasType_tlam_inv h2 with
          | intro r2 hr2 =>
              have hreq := ih hr1.1 hr2.1
              exact Conv.trans hr1.2.symm (Conv.trans (tyConv_tforall hreq) hr2.2)
  | app t1 t2 ih1 _ =>
      intro s1 s2 h1 h2
      cases hasType_app_inv h1 with
      | intro a1 ha1 =>
          cases ha1 with
          | intro b1 hb1 =>
              cases hasType_app_inv h2 with
              | intro a2 ha2 =>
                  cases ha2 with
                  | intro b2 hb2 =>
                      have harr := ih1 hb1.1 hb2.1
                      have hbinj := (tyConv_tarr_inj harr).2
                      exact Conv.trans hb1.2.2.symm (Conv.trans hbinj hb2.2.2)
  | tapp t ty iht =>
      intro s1 s2 h1 h2
      cases hasType_tapp_inv h1 with
      | intro k1 hk1 =>
          cases hk1 with
          | intro r1 hr1 =>
              cases hasType_tapp_inv h2 with
              | intro k2 hk2 =>
                  cases hk2 with
                  | intro r2 hr2 =>
                      have hfa := iht hr1.1 hr2.1
                      have hrinj := (tyConv_tforall_inj hfa).2
                      have hsub := tyConv_tySubst1 hrinj (Conv.refl ty)
                      exact Conv.trans hr1.2.2.symm (Conv.trans hsub hr2.2.2)

/-- Free type variable test on preterms (`FTV(t)`). -/
def hasFreeTyVarTm {S : TySig} {F : TermSig S} : Nat -> Preterm S F -> Bool
  | _, .var _ => false
  | _, .const _ => false
  | i, .lam ty body => hasFreeTyVar i ty || hasFreeTyVarTm i body
  | i, .tlam _ body => hasFreeTyVarTm (i + 1) body
  | i, .app t1 t2 => hasFreeTyVarTm i t1 || hasFreeTyVarTm i t2
  | i, .tapp t ty => hasFreeTyVarTm i t || hasFreeTyVar i ty

/-- Free type variable test on a term typing context `Gamma`. -/
def hasFreeTyVarCtx {S : TySig} : Nat -> List (TyCon S) -> Bool
  | _, [] => false
  | i, ty :: xs => hasFreeTyVar i ty || hasFreeTyVarCtx i xs

/-- Total kind lookup in `Delta`, defaulting to `*` outside the context length. -/
def listGetKind : List Kind -> Nat -> Kind
  | [], _ => .star
  | k :: _, 0 => k
  | _ :: ks, i + 1 => listGetKind ks i

/-- `listGetKind` agrees with `ctxGet` whenever `ctxGet Delta i = some k`. -/
theorem listGetKind_eq_of_ctxGet :
    forall (Delta : List Kind) (i : Nat) (k : Kind),
      ctxGet Delta i = some k -> listGetKind Delta i = k
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => Option.some.inj h
  | _ :: ks, i + 1, k, h => listGetKind_eq_of_ctxGet ks i k h

/-- Extensionality of `tmTySubst` on free type variables of a preterm. -/
theorem tmTySubst_agree {S : TySig} {F : TermSig S} :
    forall (t : Preterm S F) (s1 s2 : Nat -> TyCon S),
      (forall i, hasFreeTyVarTm i t = true -> s1 i = s2 i) ->
      tmTySubst s1 t = tmTySubst s2 t
  | .var _, _, _, _ => rfl
  | .const _, _, _, _ => rfl
  | .lam ty body, s1, s2, hag => by
      simp only [tmTySubst]
      congr 1
      . exact tySubst_agree ty s1 s2 (fun i hi => hag i (by simp [hasFreeTyVarTm, hi]))
      . exact tmTySubst_agree body s1 s2 (fun i hi => hag i (by simp [hasFreeTyVarTm, hi]))
  | .tlam _ body, s1, s2, hag => by
      simp only [tmTySubst]
      congr 1
      apply tmTySubst_agree body (upTySubst s1) (upTySubst s2)
      intro i hi
      cases i with
      | zero => rfl
      | succ j =>
          simp only [upTySubst]
          exact congrArg tyShift (hag j hi)
  | .app t1 t2, s1, s2, hag => by
      simp only [tmTySubst]
      congr 1
      . exact tmTySubst_agree t1 s1 s2 (fun i hi => hag i (by simp [hasFreeTyVarTm, hi]))
      . exact tmTySubst_agree t2 s1 s2 (fun i hi => hag i (by simp [hasFreeTyVarTm, hi]))
  | .tapp t ty, s1, s2, hag => by
      simp only [tmTySubst]
      congr 1
      . exact tmTySubst_agree t s1 s2 (fun i hi => hag i (by simp [hasFreeTyVarTm, hi]))
      . exact tySubst_agree ty s1 s2 (fun i hi => hag i (by simp [hasFreeTyVarTm, hi]))

/-- Substitution eliminating every type variable not free in `t` or `Gamma` by replacing it with
the canonical closed inhabitant `chi S k` (proof technique of Lemma 2.7, Section 2). -/
def elimUnusedSub {S : TySig} {F : TermSig S} (Delta : List Kind) (Gamma : List (TyCon S))
    (t : Preterm S F) (i : Nat) : TyCon S :=
  match hasFreeTyVarTm i t || hasFreeTyVarCtx i Gamma with
  | true => .tvar i
  | false => chi S (listGetKind Delta i)

/-- `elimUnusedSub` preserves kinding in `Delta`. -/
theorem elimUnusedSub_hasKind {S : TySig} {F : TermSig S} (Delta : List Kind)
    (Gamma : List (TyCon S)) (t : Preterm S F) :
    forall i k, ctxGet Delta i = some k ->
      HasKind S Delta (elimUnusedSub Delta Gamma t i) k := by
  intro i k hg
  unfold elimUnusedSub
  cases hasFreeTyVarTm i t || hasFreeTyVarCtx i Gamma with
  | true => exact HasKind.tvar hg
  | false =>
      rw [listGetKind_eq_of_ctxGet Delta i k hg]
      exact hasKind_chi k Delta

/-- `elimUnusedSub` leaves `t` fixed. -/
theorem tmTySubst_elimUnusedSub {S : TySig} {F : TermSig S} (Delta : List Kind)
    (Gamma : List (TyCon S)) (t : Preterm S F) :
    tmTySubst (elimUnusedSub Delta Gamma t) t = t := by
  have h1 : tmTySubst (elimUnusedSub Delta Gamma t) t = tmTySubst TyCon.tvar t := by
    apply tmTySubst_agree t (elimUnusedSub Delta Gamma t) TyCon.tvar
    intro i hi
    unfold elimUnusedSub
    simp only [hi, Bool.true_or]
  exact h1.trans (tmTySubst_var t)

/-- `elimUnusedSub` leaves every type in `Gamma` fixed. -/
theorem map_tySubst_elimUnusedSub {S : TySig} {F : TermSig S} (Delta : List Kind)
    (Gamma : List (TyCon S)) (t : Preterm S F) :
    Gamma.map (tySubst (elimUnusedSub Delta Gamma t)) = Gamma := by
  have hgen : forall (xs : List (TyCon S)),
      (forall i, hasFreeTyVarCtx i xs = true -> hasFreeTyVarCtx i Gamma = true) ->
      xs.map (tySubst (elimUnusedSub Delta Gamma t)) = xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
        simp only [List.map]
        have hy : tySubst (elimUnusedSub Delta Gamma t) y = y := by
          have h1 : tySubst (elimUnusedSub Delta Gamma t) y = tySubst TyCon.tvar y := by
            apply tySubst_agree y (elimUnusedSub Delta Gamma t) TyCon.tvar
            intro i hi
            have hctx : hasFreeTyVarCtx i Gamma = true :=
              hxs i (by simp [hasFreeTyVarCtx, hi])
            unfold elimUnusedSub
            simp only [hctx, Bool.or_true]
          exact h1.trans (tySubst_var y)
        have hys : ys.map (tySubst (elimUnusedSub Delta Gamma t)) = ys :=
          ih (fun i hi => hxs i (by simp [hasFreeTyVarCtx, hi]))
        rw [hy, hys]
  exact hgen Gamma (fun _ h => h)

/-- Any type produced by `tySubst (elimUnusedSub Delta Gamma t)` has free type variables
contained in `FTV(t) U FTV(Gamma)`. -/
theorem hasFreeTyVar_elimUnusedSub_imp {S : TySig} {F : TermSig S} (Delta : List Kind)
    (Gamma : List (TyCon S)) (t : Preterm S F) (tau : TyCon S) (i : Nat)
    (h : hasFreeTyVar i (tySubst (elimUnusedSub Delta Gamma t) tau) = true) :
    hasFreeTyVarTm i t = true \/ hasFreeTyVarCtx i Gamma = true := by
  cases hasFreeTyVar_tySubst_imp tau (elimUnusedSub Delta Gamma t) i h with
  | intro j hj =>
      have hsi := hj.2
      unfold elimUnusedSub at hsi
      cases hkeep : hasFreeTyVarTm j t || hasFreeTyVarCtx j Gamma with
      | false =>
          rw [hkeep] at hsi
          rw [hasFreeTyVar_chi] at hsi
          cases hsi
      | true =>
          rw [hkeep] at hsi
          simp only [hasFreeTyVar, decide_eq_true_eq] at hsi
          subst hsi
          exact Bool.or_eq_true _ _ |>.mp hkeep

/-- **Lemma 2.7 (Generation Lemma, Czajka & Kop 2019, Section 2):** For any typed term
`Delta; Gamma |- t : sigma`, there exists a beta-convertible type `sigma'` whose free type
variables lie in `FTV(t) U FTV(Gamma)` (eliminated via `chi_kappa`), together with the exact
case-by-case structural decomposition of `t` (including `FTV(tau) <= FTV(t) U FTV(Gamma)` in
the application case). -/
theorem lemma2_7_generation {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {sigma : TyCon S}
    (ht : HasType S F Delta Gamma t sigma) :
    exists sigma',
      TyConv S sigma' sigma /\
      (forall i, hasFreeTyVar i sigma' = true ->
        hasFreeTyVarTm i t = true \/ hasFreeTyVarCtx i Gamma = true) /\
      (match t with
       | .var i => ctxGet Gamma i = some sigma' /\ HasKind S Delta sigma' .star
       | .const f => sigma' = F.typeOf f
       | .lam ty body =>
           exists ret, sigma' = .tarr ty ret /\ HasKind S Delta ty .star /\
             HasType S F Delta (ty :: Gamma) body ret
       | .tlam k body =>
           exists ret, sigma' = .tforall k ret /\
             HasType S F (k :: Delta) (Gamma.map tyShift) body ret
       | .app t1 t2 =>
           exists tau,
             HasType S F Delta Gamma t1 (.tarr tau sigma') /\
             HasType S F Delta Gamma t2 tau /\
             (forall i, hasFreeTyVar i tau = true ->
               hasFreeTyVarTm i (.app t1 t2) = true \/ hasFreeTyVarCtx i Gamma = true)
       | .tapp u ty =>
           exists k rho, sigma' = tySubst1 rho ty /\
             HasType S F Delta Gamma u (.tforall k rho) /\
             HasKind S Delta ty k) := by
  let sub := elimUnusedSub Delta Gamma t
  have hsub_k := elimUnusedSub_hasKind Delta Gamma t
  have ht_sub : HasType S F Delta Gamma t (tySubst sub sigma) := by
    have h0 := lemma2_6_tmTySubst ht hsub_k
    rw [map_tySubst_elimUnusedSub, tmTySubst_elimUnusedSub] at h0
    exact h0
  cases t with
  | var i =>
      cases hasType_var_inv ht with
      | intro ty hty =>
          refine Exists.intro ty (And.intro hty.2.2 (And.intro ?_ (And.intro hty.1 hty.2.1)))
          intro j hj
          have hctx : forall (xs : List (TyCon S)) (idx : Nat),
              ctxGet xs idx = some ty -> hasFreeTyVarCtx j xs = true := by
            intro xs
            induction xs with
            | nil => intro _ h; cases h
            | cons x xs ih =>
                intro idx h
                cases idx with
                | zero =>
                    cases Option.some.inj h
                    simp [hasFreeTyVarCtx, hj]
                | succ idx' =>
                    simp [hasFreeTyVarCtx, ih idx' h]
          exact Or.inr (hctx Gamma i hty.1)
  | const f =>
      have hconv := hasType_const_inv ht
      refine Exists.intro (F.typeOf f) (And.intro hconv (And.intro ?_ rfl))
      intro j hj
      have hcl := hasKind_nil_isClosedTy (F.typeOf_kind f) j
      rw [hcl] at hj
      cases hj
  | lam ty body =>
      cases hasType_lam_inv ht_sub with
      | intro ret hret =>
          have hty_sub : tySubst sub ty = ty := by
            have h1 : tySubst sub ty = tySubst TyCon.tvar ty := by
              apply tySubst_agree ty sub TyCon.tvar
              intro j hj
              show elimUnusedSub Delta Gamma (.lam ty body) j = .tvar j
              unfold elimUnusedSub
              simp [hasFreeTyVarTm, hj]
            exact h1.trans (tySubst_var ty)
          let ret' := tySubst sub ret
          have hbody' : HasType S F Delta (ty :: Gamma) body ret' := by
            have h0 := lemma2_6_tmTySubst hret.2.1 hsub_k
            have hctx_eq : (ty :: Gamma).map (tySubst sub) = ty :: Gamma := by
              simp only [List.map]
              rw [hty_sub, map_tySubst_elimUnusedSub Delta Gamma (.lam ty body)]
            have htm_eq : tmTySubst sub body = body := by
              have h1 : tmTySubst sub body = tmTySubst TyCon.tvar body := by
                apply tmTySubst_agree body sub TyCon.tvar
                intro j hj
                show elimUnusedSub Delta Gamma (.lam ty body) j = .tvar j
                unfold elimUnusedSub
                simp [hasFreeTyVarTm, hj]
              exact h1.trans (tmTySubst_var body)
            rw [hctx_eq, htm_eq] at h0
            exact h0
          have hlam' : HasType S F Delta Gamma (.lam ty body) (.tarr ty ret') :=
            HasType.lam hret.1 hbody'
          have hconv : TyConv S (.tarr ty ret') sigma := hasType_unique_mod_conv hlam' ht
          refine Exists.intro (.tarr ty ret') (And.intro hconv (And.intro ?_
            (Exists.intro ret' (And.intro rfl (And.intro hret.1 hbody')))))
          intro j hj
          simp only [hasFreeTyVar, Bool.or_eq_true] at hj
          cases hj with
          | inl hjl => exact Or.inl (by simp [hasFreeTyVarTm, hjl])
          | inr hjr => exact hasFreeTyVar_elimUnusedSub_imp Delta Gamma (.lam ty body) ret j hjr
  | tlam k body =>
      cases hasType_tlam_inv ht_sub with
      | intro ret hret =>
          let ret' := tySubst (upTySubst sub) ret
          have hbody' : HasType S F (k :: Delta) (Gamma.map tyShift) body ret' := by
            have h0 := lemma2_6_tmTySubst hret.1 (sigma := upTySubst sub) (fun i k' hg => by
              cases i with
              | zero => exact HasKind.tvar hg
              | succ j => exact hasKind_tyShift (hsub_k j k' hg))
            have hctx_eq : (Gamma.map tyShift).map (tySubst (upTySubst sub)) = Gamma.map tyShift := by
              rw [<- list_map_tyShift_tySubst sub Gamma, map_tySubst_elimUnusedSub Delta Gamma (.tlam k body)]
            have htm_eq : tmTySubst (upTySubst sub) body = body := by
              have h1 : tmTySubst (upTySubst sub) body = tmTySubst TyCon.tvar body := by
                apply tmTySubst_agree body (upTySubst sub) TyCon.tvar
                intro j hj
                cases j with
                | zero => rfl
                | succ j' =>
                    simp only [upTySubst]
                    have hsub_j : sub j' = .tvar j' := by
                      show elimUnusedSub Delta Gamma (.tlam k body) j' = .tvar j'
                      unfold elimUnusedSub
                      simp [hasFreeTyVarTm, hj]
                    rw [hsub_j]
                    rfl
              exact h1.trans (tmTySubst_var body)
            rw [hctx_eq, htm_eq] at h0
            exact h0
          have htlam' : HasType S F Delta Gamma (.tlam k body) (.tforall k ret') :=
            HasType.tlam hbody'
          have hconv : TyConv S (.tforall k ret') sigma := hasType_unique_mod_conv htlam' ht
          refine Exists.intro (.tforall k ret') (And.intro hconv (And.intro ?_
            (Exists.intro ret' (And.intro rfl hbody'))))
          intro j hj
          have hj' : hasFreeTyVar j (tySubst sub (.tforall k ret)) = true := hj
          exact hasFreeTyVar_elimUnusedSub_imp Delta Gamma (.tlam k body) (.tforall k ret) j hj'
  | app t1 t2 =>
      cases hasType_app_inv ht with
      | intro tau0 htau0 =>
          cases htau0 with
          | intro s0 hs0 =>
              have h1_sub := lemma2_6_tmTySubst hs0.1 hsub_k
              have h2_sub := lemma2_6_tmTySubst hs0.2.1 hsub_k
              have hctx_eq := map_tySubst_elimUnusedSub Delta Gamma (.app t1 t2)
              have ht1_eq : tmTySubst sub t1 = t1 := by
                have h1 : tmTySubst sub t1 = tmTySubst TyCon.tvar t1 := by
                  apply tmTySubst_agree t1 sub TyCon.tvar
                  intro j hj
                  show elimUnusedSub Delta Gamma (.app t1 t2) j = .tvar j
                  unfold elimUnusedSub
                  simp [hasFreeTyVarTm, hj]
                exact h1.trans (tmTySubst_var t1)
              have ht2_eq : tmTySubst sub t2 = t2 := by
                have h1 : tmTySubst sub t2 = tmTySubst TyCon.tvar t2 := by
                  apply tmTySubst_agree t2 sub TyCon.tvar
                  intro j hj
                  show elimUnusedSub Delta Gamma (.app t1 t2) j = .tvar j
                  unfold elimUnusedSub
                  simp [hasFreeTyVarTm, hj]
                exact h1.trans (tmTySubst_var t2)
              rw [hctx_eq, ht1_eq] at h1_sub
              rw [hctx_eq, ht2_eq] at h2_sub
              have happ' : HasType S F Delta Gamma (.app t1 t2) (tySubst sub s0) :=
                HasType.app h1_sub h2_sub
              have hconv : TyConv S (tySubst sub s0) sigma := hasType_unique_mod_conv happ' ht
              refine Exists.intro (tySubst sub s0) (And.intro hconv (And.intro ?_
                (Exists.intro (tySubst sub tau0) (And.intro h1_sub (And.intro h2_sub ?_)))))
              . intro j hj
                exact hasFreeTyVar_elimUnusedSub_imp Delta Gamma (.app t1 t2) s0 j hj
              . intro j hj
                exact hasFreeTyVar_elimUnusedSub_imp Delta Gamma (.app t1 t2) tau0 j hj
  | tapp u ty =>
      cases hasType_tapp_inv ht with
      | intro k hk =>
          cases hk with
          | intro rho hrho =>
              have hu_sub := lemma2_6_tmTySubst hrho.1 hsub_k
              have hctx_eq := map_tySubst_elimUnusedSub Delta Gamma (.tapp u ty)
              have hu_eq : tmTySubst sub u = u := by
                have h1 : tmTySubst sub u = tmTySubst TyCon.tvar u := by
                  apply tmTySubst_agree u sub TyCon.tvar
                  intro j hj
                  show elimUnusedSub Delta Gamma (.tapp u ty) j = .tvar j
                  unfold elimUnusedSub
                  simp [hasFreeTyVarTm, hj]
                exact h1.trans (tmTySubst_var u)
              have hty_eq : tySubst sub ty = ty := by
                have h1 : tySubst sub ty = tySubst TyCon.tvar ty := by
                  apply tySubst_agree ty sub TyCon.tvar
                  intro j hj
                  show elimUnusedSub Delta Gamma (.tapp u ty) j = .tvar j
                  unfold elimUnusedSub
                  simp [hasFreeTyVarTm, hj]
                exact h1.trans (tySubst_var ty)
              rw [hctx_eq, hu_eq] at hu_sub
              let rho' := tySubst (upTySubst sub) rho
              have htapp' : HasType S F Delta Gamma (.tapp u ty) (tySubst1 rho' ty) :=
                HasType.tapp hu_sub hrho.2.1
              have hconv : TyConv S (tySubst1 rho' ty) sigma := hasType_unique_mod_conv htapp' ht
              have hftv_eq : tySubst1 rho' ty = tySubst sub (tySubst1 rho ty) := by
                rw [tySubst_tySubst1, hty_eq]
              refine Exists.intro (tySubst1 rho' ty) (And.intro hconv (And.intro ?_
                (Exists.intro k (Exists.intro rho' (And.intro rfl (And.intro hu_sub hrho.2.1))))))
              intro j hj
              rw [hftv_eq] at hj
              exact hasFreeTyVar_elimUnusedSub_imp Delta Gamma (.tapp u ty) (tySubst1 rho ty) j hj

/-! ## Section 3: Interpretation Types `Y`, Extended Terms `I`, and Rewriting `~>` -/

/-- Type constructor symbol of interpretation types `Y` (Definition 4.1): single base type `nat`. -/
inductive InterpTySym : Type where
  -- Base type `nat : *`.
  | nat : InterpTySym
  deriving DecidableEq, Repr

/-- Type constructor signature `Sigma^T = {nat : *}` for interpretation types `Y` (Definition 4.1). -/
def interpSig : TySig where
  Sym := InterpTySym
  kindOf := fun _ => .star
  baseSym := .nat
  baseSym_kind := rfl

/-- Interpretation type constructors over `interpSig` (Definition 4.1). -/
abbrev ITy : Type := TyCon interpSig

/-- Base interpretation type `nat : *` (`chi_* = nat`, Definition 4.1). -/
def ITy.nat : ITy := .tconst .nat

/-- **Lemma 4.11 (Czajka & Kop 2019, Section 4.2):** Every closed beta-normal interpretation
type `tau : *` is `nat`, an arrow type `tau1 -> tau2`, or a universal type `forall k. sigma`. -/
theorem lemma4_11_closed_nf_interpType {tau : ITy}
    (hk : HasKind interpSig [] tau .star) (hnf : IsNormalForm (TyBeta interpSig) tau) :
    tau = ITy.nat \/
    (exists a b, tau = .tarr a b) \/
    (exists k b, tau = .tforall k b) := by
  cases closed_nf_star_cases (fun _ => rfl) hk hnf with
  | inl hc =>
      cases hc with
      | intro c hce =>
          cases c
          exact Or.inl hce
  | inr hrest => exact Or.inr hrest

/-- Function symbols of the interpretation term calculus `I` (Definition 4.1): all natural number
literals plus polymorphic `plus`, `mult`, `flatten`, and `lift`. -/
inductive InterpSym : Type where
  -- Natural number constant `n : nat`.
  | natLit (n : Nat) : InterpSym
  -- Polymorphic addition symbol `plus : forall alpha. alpha -> alpha -> alpha`.
  | plus : InterpSym
  -- Polymorphic multiplication symbol `mult : forall alpha. alpha -> alpha -> alpha`.
  | mult : InterpSym
  -- Polymorphic flattening symbol `flatten : forall alpha. alpha -> nat`.
  | flatten : InterpSym
  -- Polymorphic lifting symbol `lift : forall alpha. nat -> alpha`.
  | lift : InterpSym
  deriving DecidableEq, Repr

/-- Type assigned to each interpretation function symbol (Definition 4.1). -/
def interpSymType : InterpSym -> ITy
  | .natLit _ => ITy.nat
  | .plus => .tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0)))
  | .mult => .tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0)))
  | .flatten => .tforall .star (.tarr (.tvar 0) ITy.nat)
  | .lift => .tforall .star (.tarr ITy.nat (.tvar 0))

/-- Closed well-kindedness of every interpretation function symbol type. -/
theorem interpSymType_kind : forall f : InterpSym, HasKind interpSig [] (interpSymType f) .star
  | .natLit _ => HasKind.tconst (S := interpSig) InterpTySym.nat
  | .plus => HasKind.tforall (HasKind.tarr (HasKind.tvar rfl)
      (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))
  | .mult => HasKind.tforall (HasKind.tarr (HasKind.tvar rfl)
      (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))
  | .flatten => HasKind.tforall (HasKind.tarr (HasKind.tvar rfl)
      (HasKind.tconst (S := interpSig) InterpTySym.nat))
  | .lift => HasKind.tforall (HasKind.tarr (HasKind.tconst (S := interpSig) InterpTySym.nat)
      (HasKind.tvar rfl))

/-- Function symbol signature `Sigma` for interpretation terms `I` (Definition 4.1). -/
def interpTermSig : TermSig interpSig where
  Sym := InterpSym
  typeOf := interpSymType
  typeOf_kind := interpSymType_kind

/-- Interpretation preterms over `interpSig` and `interpTermSig`. -/
abbrev IPreterm : Type := Preterm interpSig interpTermSig

/-- Interpretation terms `I` modulo type beta-conversion (Definition 4.1). -/
abbrev ITerm : Type := FTerm interpSig interpTermSig

/-- Binary arithmetic operator tag (`plus` or `mult`) shared by Rules 5-7 of Definition 4.2. -/
inductive BinOp : Type where
  -- Addition operator `oplus`.
  | plus : BinOp
  -- Multiplication operator `otimes`.
  | mult : BinOp
  deriving DecidableEq, Repr

/-- Map a `BinOp` tag to its `InterpSym` symbol. -/
def BinOp.toSym : BinOp -> InterpSym
  | .plus => .plus
  | .mult => .mult

/-- Evaluate a `BinOp` on natural numbers. -/
def BinOp.evalNat : BinOp -> Nat -> Nat -> Nat
  | .plus, n, m => n + m
  | .mult, n, m => n * m

/-- Natural number literal preterm `n : nat`. -/
def mkNat (n : Nat) : IPreterm := .const (.natLit n)

/-- Binary operator application `op_ty s t` on interpretation preterms. -/
def mkBinOp (op : BinOp) (ty : ITy) (s t : IPreterm) : IPreterm :=
  .app (.app (.tapp (.const op.toSym) ty) s) t

/-- Flattening application `flatten_ty s` on interpretation preterms. -/
def mkFlatten (ty : ITy) (s : IPreterm) : IPreterm :=
  .app (.tapp (.const .flatten) ty) s

/-- Lifting application `lift_ty s` on interpretation preterms. -/
def mkLift (ty : ITy) (s : IPreterm) : IPreterm :=
  .app (.tapp (.const .lift) ty) s

/-- Quotient-lifted natural number literal `n : nat`. -/
def ITerm.natLit (n : Nat) : ITerm := FTerm.mk (mkNat n)

/-- Quotient-lifted binary operator application `op_ty x y`. -/
def ITerm.binOp (op : BinOp) (ty : ITy) (x y : ITerm) : ITerm :=
  FTerm.app (FTerm.app (FTerm.tapp (FTerm.const op.toSym) ty) x) y

/-- Quotient-lifted flattening application `flatten_ty x`. -/
def ITerm.flatten (ty : ITy) (x : ITerm) : ITerm :=
  FTerm.app (FTerm.tapp (FTerm.const .flatten) ty) x

/-- Quotient-lifted lifting application `lift_ty x`. -/
def ITerm.lift (ty : ITy) (x : ITerm) : ITerm :=
  FTerm.app (FTerm.tapp (FTerm.const .lift) ty) x

/-- Typing rule for `mkBinOp op ty s t`. -/
theorem hasType_mkBinOp {Delta : List Kind} {Gamma : List ITy} {op : BinOp} {ty : ITy}
    {s t : IPreterm}
    (hty : HasKind interpSig Delta ty .star)
    (hs : HasType interpSig interpTermSig Delta Gamma s ty)
    (ht : HasType interpSig interpTermSig Delta Gamma t ty) :
    HasType interpSig interpTermSig Delta Gamma (mkBinOp op ty s t) ty := by
  have hc : HasType interpSig interpTermSig Delta Gamma (.const op.toSym)
      (.tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0)))) := by
    cases op with
    | plus => exact HasType.const (F := interpTermSig) InterpSym.plus
    | mult => exact HasType.const (F := interpTermSig) InterpSym.mult
  have h1 : HasType interpSig interpTermSig Delta Gamma (.tapp (.const op.toSym) ty)
      (.tarr ty (.tarr ty ty)) := HasType.tapp hc hty
  exact HasType.app (HasType.app h1 hs) ht

/-- Typing rule for `mkFlatten ty s`. -/
theorem hasType_mkFlatten {Delta : List Kind} {Gamma : List ITy} {ty : ITy} {s : IPreterm}
    (hty : HasKind interpSig Delta ty .star)
    (hs : HasType interpSig interpTermSig Delta Gamma s ty) :
    HasType interpSig interpTermSig Delta Gamma (mkFlatten ty s) ITy.nat := by
  have h1 : HasType interpSig interpTermSig Delta Gamma (.tapp (.const InterpSym.flatten) ty)
      (.tarr ty ITy.nat) :=
    HasType.tapp (HasType.const (F := interpTermSig) InterpSym.flatten) hty
  exact HasType.app h1 hs

/-- Typing rule for `mkLift ty s`. -/
theorem hasType_mkLift {Delta : List Kind} {Gamma : List ITy} {ty : ITy} {s : IPreterm}
    (hty : HasKind interpSig Delta ty .star)
    (hs : HasType interpSig interpTermSig Delta Gamma s ITy.nat) :
    HasType interpSig interpTermSig Delta Gamma (mkLift ty s) ty := by
  have h1 : HasType interpSig interpTermSig Delta Gamma (.tapp (.const InterpSym.lift) ty)
      (.tarr ITy.nat ty) :=
    HasType.tapp (HasType.const (F := interpTermSig) InterpSym.lift) hty
  exact HasType.app h1 hs

/-- Inversion lemma for typing of `mkBinOp op ty s t`. -/
theorem hasType_mkBinOp_inv {Delta : List Kind} {Gamma : List ITy} {op : BinOp} {ty rho : ITy}
    {s t : IPreterm}
    (h : HasType interpSig interpTermSig Delta Gamma (mkBinOp op ty s t) rho) :
    HasKind interpSig Delta ty .star /\
    HasType interpSig interpTermSig Delta Gamma s ty /\
    HasType interpSig interpTermSig Delta Gamma t ty /\
    TyConv interpSig ty rho := by
  cases hasType_app_inv h with
  | intro tau2 h2 =>
      cases h2 with
      | intro sig2 h2' =>
          cases hasType_app_inv h2'.1 with
          | intro tau1 h1 =>
              cases h1 with
              | intro sig1 h1' =>
                  cases hasType_tapp_inv h1'.1 with
                  | intro k hk =>
                      cases hk with
                      | intro body hbody =>
                          have hfc := hasType_const_inv hbody.1
                          have hfc' : TyConv interpSig
                              (.tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0))))
                              (.tforall k body) := by
                            cases op with
                            | plus => exact hfc
                            | mult => exact hfc
                          have hfa := tyConv_tforall_inj hfc'
                          cases hfa.1
                          have hsub := tyConv_tySubst1 hfa.2 (Conv.refl ty)
                          have hhead : TyConv interpSig (.tarr ty (.tarr ty ty))
                              (.tarr tau1 sig1) :=
                            Conv.trans hsub hbody.2.2
                          have hinj1 := tyConv_tarr_inj hhead
                          have hmid : TyConv interpSig (.tarr ty ty) (.tarr tau2 sig2) :=
                            Conv.trans hinj1.2 h1'.2.2
                          have hinj2 := tyConv_tarr_inj hmid
                          have hs : HasType interpSig interpTermSig Delta Gamma s ty :=
                            HasType.conv h1'.2.1 hinj1.1.symm hbody.2.1
                          have ht : HasType interpSig interpTermSig Delta Gamma t ty :=
                            HasType.conv h2'.2.1 hinj2.1.symm hbody.2.1
                          exact And.intro hbody.2.1 (And.intro hs (And.intro ht
                            (Conv.trans hinj2.2 h2'.2.2)))

/-- Inversion lemma for typing of `mkFlatten ty s`. -/
theorem hasType_mkFlatten_inv {Delta : List Kind} {Gamma : List ITy} {ty rho : ITy}
    {s : IPreterm}
    (h : HasType interpSig interpTermSig Delta Gamma (mkFlatten ty s) rho) :
    HasKind interpSig Delta ty .star /\
    HasType interpSig interpTermSig Delta Gamma s ty /\
    TyConv interpSig ITy.nat rho := by
  cases hasType_app_inv h with
  | intro tau1 h1 =>
      cases h1 with
      | intro sig1 h1' =>
          cases hasType_tapp_inv h1'.1 with
          | intro k hk =>
              cases hk with
              | intro body hbody =>
                  have hfa := tyConv_tforall_inj (hasType_const_inv hbody.1)
                  cases hfa.1
                  have hsub := tyConv_tySubst1 hfa.2 (Conv.refl ty)
                  have hinj := tyConv_tarr_inj (Conv.trans hsub hbody.2.2)
                  have hs : HasType interpSig interpTermSig Delta Gamma s ty :=
                    HasType.conv h1'.2.1 hinj.1.symm hbody.2.1
                  exact And.intro hbody.2.1 (And.intro hs (Conv.trans hinj.2 h1'.2.2))

/-- Inversion lemma for typing of `mkLift ty s`. -/
theorem hasType_mkLift_inv {Delta : List Kind} {Gamma : List ITy} {ty rho : ITy}
    {s : IPreterm}
    (h : HasType interpSig interpTermSig Delta Gamma (mkLift ty s) rho) :
    HasKind interpSig Delta ty .star /\
    HasType interpSig interpTermSig Delta Gamma s ITy.nat /\
    TyConv interpSig ty rho := by
  cases hasType_app_inv h with
  | intro tau1 h1 =>
      cases h1 with
      | intro sig1 h1' =>
          cases hasType_tapp_inv h1'.1 with
          | intro k hk =>
              cases hk with
              | intro body hbody =>
                  have hfa := tyConv_tforall_inj (hasType_const_inv hbody.1)
                  cases hfa.1
                  have hsub := tyConv_tySubst1 hfa.2 (Conv.refl ty)
                  have hinj := tyConv_tarr_inj (Conv.trans hsub hbody.2.2)
                  have hs : HasType interpSig interpTermSig Delta Gamma s ITy.nat :=
                    HasType.conv h1'.2.1 hinj.1.symm (HasKind.tconst (S := interpSig) InterpTySym.nat)
                  exact And.intro hbody.2.1 (And.intro hs (Conv.trans hinj.2 h1'.2.2))

/-- Key de Bruijn identity for Rule 7: substituting `tvar 0` into a type shifted under one
binder recovers the original type. -/
theorem tySubst1_tyRename_upShift {S : TySig} (sigma : TyCon S) :
    tySubst1 (tyRename (upRen (fun i => i + 1)) sigma) (.tvar 0) = sigma := by
  unfold tySubst1
  rw [tySubst_tyRename]
  have hfun : (fun i => consTy (.tvar 0) (TyCon.tvar (S := S)) (upRen (fun x => x + 1) i)) =
      TyCon.tvar := by
    funext i
    cases i with
    | zero => rfl
    | succ j => rfl
  rw [hfun]
  exact tySubst_var sigma

/-- One-step reduction `PStep` (`~>`) on interpretation preterms (Definition 4.2, Rules 1-13).
Rules 5-13 require `TyBetaStar` witnesses so reducts preserve kinding and free-variable bounds
while inducing the exact `TyConv`-invariant quotient relation `IStep` on `ITerm`. -/
inductive PStep : ARS IPreterm where
  -- Rule 1a: reduction under term abstraction.
  | lam {ty : ITy} {s t : IPreterm} : PStep s t -> PStep (.lam ty s) (.lam ty t)
  -- Rule 1b: reduction under type abstraction.
  | tlam {k : Kind} {s t : IPreterm} : PStep s t -> PStep (.tlam k s) (.tlam k t)
  -- Rule 2: reduction in the argument of term application.
  | appR {u s t : IPreterm} : PStep s t -> PStep (.app u s) (.app u t)
  -- Rule 3a: reduction in the function of term application.
  | appL {s t u : IPreterm} : PStep s t -> PStep (.app s u) (.app t u)
  -- Rule 3b: reduction in the term of type application.
  | tappL {s t : IPreterm} {ty : ITy} : PStep s t -> PStep (.tapp s ty) (.tapp t ty)
  -- Rule 4a: term beta-reduction `(lam ty. s) t ~> s[0 := t]`.
  | betaTm (ty : ITy) (s t : IPreterm) : PStep (.app (.lam ty s) t) (tmSubst1 s t)
  -- Rule 4b: type beta-reduction `(Lambda k. s) * ty ~> s[0 := ty]`.
  | betaTy (k : Kind) (s : IPreterm) (ty : ITy) : PStep (.tapp (.tlam k s) ty) (tmTySubst1 s ty)
  -- Rule 5: arithmetic evaluation `op_nat n m ~> n op m`.
  | binOpNat (op : BinOp) {ty : ITy} (n m : Nat) :
      TyBetaStar interpSig ty ITy.nat ->
      PStep (mkBinOp op ty (mkNat n) (mkNat m)) (mkNat (op.evalNat n m))
  -- Rule 6: arrow expansion `op_{sigma->tau} s t ~> lam sigma. op_tau (s x) (t x)`.
  | binOpArr (op : BinOp) {ty sigma tau : ITy} (s t : IPreterm) :
      TyBetaStar interpSig ty (.tarr sigma tau) ->
      PStep (mkBinOp op ty s t)
        (.lam sigma (mkBinOp op tau (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0))))
  -- Rule 7: universal expansion `op_{forall k. sigma} s t ~> Lambda k. op_sigma (s * a) (t * a)`.
  | binOpForall (op : BinOp) {ty sigma : ITy} {k : Kind} (s t : IPreterm) :
      TyBetaStar interpSig ty (.tforall k sigma) ->
      PStep (mkBinOp op ty s t)
        (.tlam k (mkBinOp op sigma (.tapp (tmTyShift s) (.tvar 0))
          (.tapp (tmTyShift t) (.tvar 0))))
  -- Rule 8: base flattening `flatten_nat s ~> s`.
  | flattenNat {ty : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty ITy.nat ->
      PStep (mkFlatten ty s) s
  -- Rule 9: arrow flattening `flatten_{sigma->tau} s ~> flatten_tau (s (lift_sigma 0))`.
  | flattenArr {ty sigma tau : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty (.tarr sigma tau) ->
      PStep (mkFlatten ty s) (mkFlatten tau (.app s (mkLift sigma (mkNat 0))))
  -- Rule 10: universal flattening `flatten_{forall k. sigma} s ~> flatten_{sigma[chi_k]} (s * chi_k)`.
  | flattenForall {ty sigma : ITy} {k : Kind} (s : IPreterm) :
      TyBetaStar interpSig ty (.tforall k sigma) ->
      PStep (mkFlatten ty s)
        (mkFlatten (tySubst1 sigma (chi interpSig k)) (.tapp s (chi interpSig k)))
  -- Rule 11: base lifting `lift_nat s ~> s`.
  | liftNat {ty : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty ITy.nat ->
      PStep (mkLift ty s) s
  -- Rule 12: arrow lifting `lift_{sigma->tau} s ~> lam sigma. lift_tau s`.
  | liftArr {ty sigma tau : ITy} (s : IPreterm) :
      TyBetaStar interpSig ty (.tarr sigma tau) ->
      PStep (mkLift ty s) (.lam sigma (mkLift tau (tmShift s)))
  -- Rule 13: universal lifting `lift_{forall k. sigma} s ~> Lambda k. lift_sigma s`.
  | liftForall {ty sigma : ITy} {k : Kind} (s : IPreterm) :
      TyBetaStar interpSig ty (.tforall k sigma) ->
      PStep (mkLift ty s) (.tlam k (mkLift sigma (tmTyShift s)))

/-- Stability of `PStep` under term-variable renaming. -/
theorem pstep_tmRename (rho : Nat -> Nat) {s t : IPreterm} (h : PStep s t) :
    PStep (tmRename rho s) (tmRename rho t) := by
  induction h generalizing rho with
  | lam _ ih => exact PStep.lam (ih (upRen rho))
  | tlam _ ih => exact PStep.tlam (ih rho)
  | appR _ ih => exact PStep.appR (ih rho)
  | appL _ ih => exact PStep.appL (ih rho)
  | tappL _ ih => exact PStep.tappL (ih rho)
  | betaTm ty s u =>
      have hcomm : tmRename rho (tmSubst1 s u) = tmSubst1 (tmRename (upRen rho) s) (tmRename rho u) := by
        unfold tmSubst1
        rw [tmRename_tmSubst, tmSubst_tmRename]
        have hfun : (fun i => tmRename rho (consTm u Preterm.var i)) =
            (fun i => consTm (tmRename rho u) Preterm.var (upRen rho i)) := by
          funext i
          cases i with
          | zero => rfl
          | succ j => rfl
        rw [hfun]
      rw [hcomm]
      exact PStep.betaTm ty (tmRename (upRen rho) s) (tmRename rho u)
  | betaTy k s ty =>
      unfold tmTySubst1
      rw [<- tmTySubst_tmRename]
      exact PStep.betaTy k (tmRename rho s) ty
  | binOpNat op n m hty => exact PStep.binOpNat op n m hty
  | binOpArr op s u hty =>
      have hs : tmRename (upRen rho) (tmShift s) = tmShift (tmRename rho s) := by
        simp only [tmShift, tmRename_comp]; rfl
      have hu : tmRename (upRen rho) (tmShift u) = tmShift (tmRename rho u) := by
        simp only [tmShift, tmRename_comp]; rfl
      simp only [tmRename, mkBinOp, hs, hu, upRen]
      exact PStep.binOpArr op (tmRename rho s) (tmRename rho u) hty
  | binOpForall op s u hty =>
      have hs : tmRename rho (tmTyShift s) = tmTyShift (tmRename rho s) :=
        (tmTyRename_tmRename (fun x => x + 1) rho s).symm
      have hu : tmRename rho (tmTyShift u) = tmTyShift (tmRename rho u) :=
        (tmTyRename_tmRename (fun x => x + 1) rho u).symm
      simp only [tmRename, mkBinOp, hs, hu]
      exact PStep.binOpForall op (tmRename rho s) (tmRename rho u) hty
  | flattenNat s hty => exact PStep.flattenNat (tmRename rho s) hty
  | flattenArr s hty => exact PStep.flattenArr (tmRename rho s) hty
  | flattenForall s hty => exact PStep.flattenForall (tmRename rho s) hty
  | liftNat s hty => exact PStep.liftNat (tmRename rho s) hty
  | liftArr s hty =>
      have hs : tmRename (upRen rho) (tmShift s) = tmShift (tmRename rho s) := by
        simp only [tmShift, tmRename_comp]; rfl
      simp only [tmRename, mkLift, hs]
      exact PStep.liftArr (tmRename rho s) hty
  | liftForall s hty =>
      have hs : tmRename rho (tmTyShift s) = tmTyShift (tmRename rho s) :=
        (tmTyRename_tmRename (fun x => x + 1) rho s).symm
      simp only [tmRename, mkLift, hs]
      exact PStep.liftForall (tmRename rho s) hty

/-- Stability of `PStep` under parallel term substitution. -/
theorem pstep_tmSubst (gamma : Nat -> IPreterm) {s t : IPreterm} (h : PStep s t) :
    PStep (tmSubst gamma s) (tmSubst gamma t) := by
  induction h generalizing gamma with
  | lam _ ih => exact PStep.lam (ih (upTmSubst gamma))
  | tlam _ ih => exact PStep.tlam (ih (fun i => tmTyShift (gamma i)))
  | appR _ ih => exact PStep.appR (ih gamma)
  | appL _ ih => exact PStep.appL (ih gamma)
  | tappL _ ih => exact PStep.tappL (ih gamma)
  | betaTm ty s u =>
      rw [tmSubst_tmSubst1]
      exact PStep.betaTm ty (tmSubst (upTmSubst gamma) s) (tmSubst gamma u)
  | betaTy k s ty =>
      rw [tmSubst_tmTySubst1]
      exact PStep.betaTy k (tmSubst (fun i => tmTyShift (gamma i)) s) ty
  | binOpNat op n m hty => exact PStep.binOpNat op n m hty
  | binOpArr op s u hty =>
      have hs : tmSubst (upTmSubst gamma) (tmShift s) = tmShift (tmSubst gamma s) := by
        simp only [tmShift, tmSubst_tmRename, tmRename_tmSubst]; rfl
      have hu : tmSubst (upTmSubst gamma) (tmShift u) = tmShift (tmSubst gamma u) := by
        simp only [tmShift, tmSubst_tmRename, tmRename_tmSubst]; rfl
      simp only [tmSubst, mkBinOp, hs, hu, upTmSubst]
      exact PStep.binOpArr op (tmSubst gamma s) (tmSubst gamma u) hty
  | binOpForall op s u hty =>
      have hs : tmSubst (fun i => tmTyShift (gamma i)) (tmTyShift s) =
          tmTyShift (tmSubst gamma s) :=
        (tmTyRename_tmSubst (fun x => x + 1) gamma s).symm
      have hu : tmSubst (fun i => tmTyShift (gamma i)) (tmTyShift u) =
          tmTyShift (tmSubst gamma u) :=
        (tmTyRename_tmSubst (fun x => x + 1) gamma u).symm
      simp only [tmSubst, mkBinOp, hs, hu]
      exact PStep.binOpForall op (tmSubst gamma s) (tmSubst gamma u) hty
  | flattenNat s hty => exact PStep.flattenNat (tmSubst gamma s) hty
  | flattenArr s hty => exact PStep.flattenArr (tmSubst gamma s) hty
  | flattenForall s hty => exact PStep.flattenForall (tmSubst gamma s) hty
  | liftNat s hty => exact PStep.liftNat (tmSubst gamma s) hty
  | liftArr s hty =>
      have hs : tmSubst (upTmSubst gamma) (tmShift s) = tmShift (tmSubst gamma s) := by
        simp only [tmShift, tmSubst_tmRename, tmRename_tmSubst]; rfl
      simp only [tmSubst, mkLift, hs]
      exact PStep.liftArr (tmSubst gamma s) hty
  | liftForall s hty =>
      have hs : tmSubst (fun i => tmTyShift (gamma i)) (tmTyShift s) =
          tmTyShift (tmSubst gamma s) :=
        (tmTyRename_tmSubst (fun x => x + 1) gamma s).symm
      simp only [tmSubst, mkLift, hs]
      exact PStep.liftForall (tmSubst gamma s) hty

/-- Stability of `PStep` under parallel type substitution. -/
theorem pstep_tmTySubst (sigma : Nat -> ITy) {s t : IPreterm} (h : PStep s t) :
    PStep (tmTySubst sigma s) (tmTySubst sigma t) := by
  induction h generalizing sigma with
  | lam _ ih => exact PStep.lam (ih sigma)
  | tlam _ ih => exact PStep.tlam (ih (upTySubst sigma))
  | appR _ ih => exact PStep.appR (ih sigma)
  | appL _ ih => exact PStep.appL (ih sigma)
  | tappL _ ih => exact PStep.tappL (ih sigma)
  | betaTm ty s u =>
      rw [tmTySubst_tmSubst1]
      exact PStep.betaTm (tySubst sigma ty) (tmTySubst sigma s) (tmTySubst sigma u)
  | betaTy k s ty =>
      rw [tmTySubst_tmTySubst1]
      exact PStep.betaTy k (tmTySubst (upTySubst sigma) s) (tySubst sigma ty)
  | binOpNat op n m hty =>
      exact PStep.binOpNat op n m (tyBetaStar_tySubst sigma hty)
  | binOpArr op s u hty =>
      have hs : tmTySubst sigma (tmShift s) = tmShift (tmTySubst sigma s) :=
        tmTySubst_tmRename sigma (fun x => x + 1) s
      have hu : tmTySubst sigma (tmShift u) = tmShift (tmTySubst sigma u) :=
        tmTySubst_tmRename sigma (fun x => x + 1) u
      simp only [tmTySubst, mkBinOp, hs, hu]
      exact PStep.binOpArr op (tmTySubst sigma s) (tmTySubst sigma u)
        (tyBetaStar_tySubst sigma hty)
  | binOpForall op s u hty =>
      have hs : tmTySubst (upTySubst sigma) (tmTyShift s) = tmTyShift (tmTySubst sigma s) := by
        simp only [tmTyShift, tmTySubst_tmTyRename, tmTyRename_tmTySubst]; rfl
      have hu : tmTySubst (upTySubst sigma) (tmTyShift u) = tmTyShift (tmTySubst sigma u) := by
        simp only [tmTyShift, tmTySubst_tmTyRename, tmTyRename_tmTySubst]; rfl
      simp only [tmTySubst, mkBinOp, hs, hu]
      exact PStep.binOpForall op (tmTySubst sigma s) (tmTySubst sigma u)
        (tyBetaStar_tySubst sigma hty)
  | flattenNat s hty =>
      exact PStep.flattenNat (tmTySubst sigma s) (tyBetaStar_tySubst sigma hty)
  | flattenArr s hty =>
      exact PStep.flattenArr (tmTySubst sigma s) (tyBetaStar_tySubst sigma hty)
  | @flattenForall ty tau k s hty =>
      have hchi : tySubst sigma (chi interpSig k) = chi interpSig k :=
        tySubst_closed (isClosedTy_chi k) sigma
      have hsub : tySubst sigma (tySubst1 tau (chi interpSig k)) =
          tySubst1 (tySubst (upTySubst sigma) tau) (chi interpSig k) := by
        rw [tySubst_tySubst1, hchi]
      simp only [tmTySubst, mkFlatten, hsub, hchi]
      exact PStep.flattenForall (tmTySubst sigma s) (tyBetaStar_tySubst sigma hty)
  | liftNat s hty =>
      exact PStep.liftNat (tmTySubst sigma s) (tyBetaStar_tySubst sigma hty)
  | liftArr s hty =>
      have hs : tmTySubst sigma (tmShift s) = tmShift (tmTySubst sigma s) :=
        tmTySubst_tmRename sigma (fun x => x + 1) s
      simp only [tmTySubst, mkLift, hs]
      exact PStep.liftArr (tmTySubst sigma s) (tyBetaStar_tySubst sigma hty)
  | liftForall s hty =>
      have hs : tmTySubst (upTySubst sigma) (tmTyShift s) = tmTyShift (tmTySubst sigma s) := by
        simp only [tmTyShift, tmTySubst_tmTyRename, tmTyRename_tmTySubst]; rfl
      simp only [tmTySubst, mkLift, hs]
      exact PStep.liftForall (tmTySubst sigma s) (tyBetaStar_tySubst sigma hty)

/-- Stability of `PStep` under type-variable renaming. -/
theorem pstep_tmTyRename (rho : Nat -> Nat) {s t : IPreterm} (h : PStep s t) :
    PStep (tmTyRename rho s) (tmTyRename rho t) := by
  rw [tmTyRename_eq_tmTySubst, tmTyRename_eq_tmTySubst]
  exact pstep_tmTySubst (fun i => .tvar (rho i)) h

/-- Stability of `PStep` under single-variable term substitution in the body. -/
theorem pstep_tmSubst1 {s s' u : IPreterm} (h : PStep s s') :
    PStep (tmSubst1 s u) (tmSubst1 s' u) :=
  pstep_tmSubst (consTm u Preterm.var) h

/-- Stability of `PStep` under single-variable type substitution in the body. -/
theorem pstep_tmTySubst1 {s s' : IPreterm} {ty : ITy} (h : PStep s s') :
    PStep (tmTySubst1 s ty) (tmTySubst1 s' ty) :=
  pstep_tmTySubst (consTy ty TyCon.tvar) h

/-- Helper: if `TyConv ty2 ITy.nat`, then `TyBetaStar ty2 ITy.nat`. -/
theorem tyBetaStar_nat_of_tyConv {ty : ITy} (hc : TyConv interpSig ty ITy.nat) :
    TyBetaStar interpSig ty ITy.nat := by
  cases tyBeta_cr _ _ hc with
  | intro w hw =>
      have ew := tyBetaStar_tconst_inv hw.2
      rw [ew] at hw
      exact hw.1

/-- Helper: if `TyConv ty2 (.tarr s1 t1)`, then `ty2` beta-reduces to some `.tarr s2 t2` with
convertible components. -/
theorem tyBetaStar_tarr_of_tyConv {ty s1 t1 : ITy}
    (hc : TyConv interpSig ty (.tarr s1 t1)) :
    exists s2 t2, TyBetaStar interpSig ty (.tarr s2 t2) /\
      TyConv interpSig s1 s2 /\ TyConv interpSig t1 t2 := by
  cases tyBeta_cr _ _ hc with
  | intro w hw =>
      cases tyBetaStar_tarr_inv hw.2 with
      | intro s2 hs2 =>
          cases hs2 with
          | intro t2 ht2 =>
              have hred : TyBetaStar interpSig ty (.tarr s2 t2) := by
                rw [<- ht2.1]; exact hw.1
              exact Exists.intro s2 (Exists.intro t2 (And.intro hred
                (And.intro (Conv.of_redStar ht2.2.1) (Conv.of_redStar ht2.2.2))))

/-- Helper: if `TyConv ty2 (.tforall k s1)`, then `ty2` beta-reduces to some `.tforall k s2` with
convertible body. -/
theorem tyBetaStar_tforall_of_tyConv {ty s1 : ITy} {k : Kind}
    (hc : TyConv interpSig ty (.tforall k s1)) :
    exists s2, TyBetaStar interpSig ty (.tforall k s2) /\ TyConv interpSig s1 s2 := by
  cases tyBeta_cr _ _ hc with
  | intro w hw =>
      cases tyBetaStar_tforall_inv hw.2 with
      | intro s2 hs2 =>
          have hred : TyBetaStar interpSig ty (.tforall k s2) := by
            rw [<- hs2.1]; exact hw.1
          exact Exists.intro s2 (And.intro hred (Conv.of_redStar hs2.2))

/-- **Exact Bisimulation Between `PStep` and `PretermEquiv`:** Equivalent preterms simulate
each other's one-step reductions up to `PretermEquiv`. -/
theorem pstep_equiv_compat {s1 s2 s1' : IPreterm}
    (heq : PretermEquiv interpSig interpTermSig s1 s2) (hstep : PStep s1 s1') :
    exists s2', PStep s2 s2' /\ PretermEquiv interpSig interpTermSig s1' s2' := by
  induction hstep generalizing s2 with
  | lam _ ih =>
      cases heq with
      | lam hty hb =>
          cases ih hb with
          | intro b2' hb2 =>
              exact Exists.intro (.lam _ b2') (And.intro (PStep.lam hb2.1) (PretermEquiv.lam hty hb2.2))
  | tlam _ ih =>
      cases heq with
      | tlam hb =>
          cases ih hb with
          | intro b2' hb2 =>
              exact Exists.intro (.tlam _ b2') (And.intro (PStep.tlam hb2.1) (PretermEquiv.tlam hb2.2))
  | appR _ ih =>
      cases heq with
      | app hu hv =>
          cases ih hv with
          | intro v2' hv2 =>
              exact Exists.intro (.app _ v2') (And.intro (PStep.appR hv2.1) (PretermEquiv.app hu hv2.2))
  | appL _ ih =>
      cases heq with
      | app hu hv =>
          cases ih hu with
          | intro u2' hu2 =>
              exact Exists.intro (.app u2' _) (And.intro (PStep.appL hu2.1) (PretermEquiv.app hu2.2 hv))
  | tappL _ ih =>
      cases heq with
      | tapp hu hty =>
          cases ih hu with
          | intro u2' hu2 =>
              exact Exists.intro (.tapp u2' _) (And.intro (PStep.tappL hu2.1) (PretermEquiv.tapp hu2.2 hty))
  | betaTm _ _ _ =>
      cases heq with
      | app hlam hu =>
          cases hlam with
          | lam _ hb =>
              exact Exists.intro (tmSubst1 _ _)
                (And.intro (PStep.betaTm _ _ _) (pretermEquiv_tmSubst1 hb hu))
  | betaTy _ _ _ =>
      cases heq with
      | tapp htlam hty =>
          cases htlam with
          | tlam hb =>
              exact Exists.intro (tmTySubst1 _ _)
                (And.intro (PStep.betaTy _ _ _) (pretermEquiv_tmTySubst1 hb hty))
  | binOpNat op n m hty =>
      cases heq with
      | app h1 hm =>
          cases h1 with
          | app h2 hn =>
              cases h2 with
              | tapp hc htyc =>
                  cases hc
                  cases hn
                  cases hm
                  have hnat2 : TyBetaStar interpSig _ ITy.nat :=
                    tyBetaStar_nat_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty))
                  exact Exists.intro (mkNat (op.evalNat n m))
                    (And.intro (PStep.binOpNat op n m hnat2) (pretermEquiv_refl _))
  | binOpArr op s t hty =>
      cases heq with
      | app h1 ht =>
          cases h1 with
          | app h2 hs =>
              cases h2 with
              | tapp hc htyc =>
                  cases hc
                  have hconv2 := Conv.trans htyc.symm (Conv.of_redStar hty)
                  cases tyBetaStar_tarr_of_tyConv hconv2 with
                  | intro sig2 hsig2 =>
                      cases hsig2 with
                      | intro tau2 htau2 =>
                          refine Exists.intro (.lam sig2 (mkBinOp op tau2
                            (.app (tmShift _) (.var 0)) (.app (tmShift _) (.var 0))))
                            (And.intro (PStep.binOpArr op _ _ htau2.1) ?_)
                          exact PretermEquiv.lam htau2.2.1 (PretermEquiv.app
                            (PretermEquiv.app
                              (PretermEquiv.tapp
                                (@PretermEquiv.const interpSig interpTermSig op.toSym) htau2.2.2)
                              (PretermEquiv.app (pretermEquiv_tmRename (fun x => x + 1) hs)
                                (PretermEquiv.var 0)))
                            (PretermEquiv.app (pretermEquiv_tmRename (fun x => x + 1) ht)
                              (PretermEquiv.var 0)))
  | binOpForall op s t hty =>
      cases heq with
      | app h1 ht =>
          cases h1 with
          | app h2 hs =>
              cases h2 with
              | tapp hc htyc =>
                  cases hc
                  have hconv2 := Conv.trans htyc.symm (Conv.of_redStar hty)
                  cases tyBetaStar_tforall_of_tyConv hconv2 with
                  | intro sig2 hsig2 =>
                      refine Exists.intro (.tlam _ (mkBinOp op sig2
                        (.tapp (tmTyShift _) (.tvar 0)) (.tapp (tmTyShift _) (.tvar 0))))
                        (And.intro (PStep.binOpForall op _ _ hsig2.1) ?_)
                      exact PretermEquiv.tlam (PretermEquiv.app
                        (PretermEquiv.app
                          (PretermEquiv.tapp
                            (@PretermEquiv.const interpSig interpTermSig op.toSym) hsig2.2)
                          (PretermEquiv.tapp (pretermEquiv_tmTyRename (fun x => x + 1) hs)
                            (Conv.refl _)))
                        (PretermEquiv.tapp (pretermEquiv_tmTyRename (fun x => x + 1) ht)
                          (Conv.refl _)))
  | flattenNat s hty =>
      cases heq with
      | app h1 hs =>
          cases h1 with
          | tapp hc htyc =>
              cases hc
              have hnat2 := tyBetaStar_nat_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty))
              exact Exists.intro _ (And.intro (PStep.flattenNat _ hnat2) hs)
  | flattenArr s hty =>
      cases heq with
      | app h1 hs =>
          cases h1 with
          | tapp hc htyc =>
              cases hc
              have hconv2 := Conv.trans htyc.symm (Conv.of_redStar hty)
              cases tyBetaStar_tarr_of_tyConv hconv2 with
              | intro sig2 hsig2 =>
                  cases hsig2 with
                  | intro tau2 htau2 =>
                      refine Exists.intro (mkFlatten tau2 (.app _ (mkLift sig2 (mkNat 0))))
                        (And.intro (PStep.flattenArr _ htau2.1) ?_)
                      exact PretermEquiv.app
                        (PretermEquiv.tapp
                          (@PretermEquiv.const interpSig interpTermSig InterpSym.flatten) htau2.2.2)
                        (PretermEquiv.app hs
                          (PretermEquiv.app
                            (PretermEquiv.tapp
                              (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) htau2.2.1)
                            (@PretermEquiv.const interpSig interpTermSig (InterpSym.natLit 0))))
  | @flattenForall ty sig1 k s hty =>
      cases heq with
      | app h1 hs =>
          cases h1 with
          | tapp hc htyc =>
              cases hc
              have hconv2 := Conv.trans htyc.symm (Conv.of_redStar hty)
              cases tyBetaStar_tforall_of_tyConv hconv2 with
              | intro sig2 hsig2 =>
                  refine Exists.intro (mkFlatten (tySubst1 sig2 (chi interpSig k))
                    (.tapp _ (chi interpSig k)))
                    (And.intro (PStep.flattenForall _ hsig2.1) ?_)
                  exact PretermEquiv.app
                    (PretermEquiv.tapp
                      (@PretermEquiv.const interpSig interpTermSig InterpSym.flatten)
                      (tyConv_tySubst1 hsig2.2 (Conv.refl _)))
                    (PretermEquiv.tapp hs (Conv.refl _))
  | liftNat s hty =>
      cases heq with
      | app h1 hs =>
          cases h1 with
          | tapp hc htyc =>
              cases hc
              have hnat2 := tyBetaStar_nat_of_tyConv (Conv.trans htyc.symm (Conv.of_redStar hty))
              exact Exists.intro _ (And.intro (PStep.liftNat _ hnat2) hs)
  | liftArr s hty =>
      cases heq with
      | app h1 hs =>
          cases h1 with
          | tapp hc htyc =>
              cases hc
              have hconv2 := Conv.trans htyc.symm (Conv.of_redStar hty)
              cases tyBetaStar_tarr_of_tyConv hconv2 with
              | intro sig2 hsig2 =>
                  cases hsig2 with
                  | intro tau2 htau2 =>
                      refine Exists.intro (.lam sig2 (mkLift tau2 (tmShift _)))
                        (And.intro (PStep.liftArr _ htau2.1) ?_)
                      exact PretermEquiv.lam htau2.2.1
                        (PretermEquiv.app
                          (PretermEquiv.tapp
                            (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) htau2.2.2)
                          (pretermEquiv_tmRename (fun x => x + 1) hs))
  | liftForall s hty =>
      cases heq with
      | app h1 hs =>
          cases h1 with
          | tapp hc htyc =>
              cases hc
              have hconv2 := Conv.trans htyc.symm (Conv.of_redStar hty)
              cases tyBetaStar_tforall_of_tyConv hconv2 with
              | intro sig2 hsig2 =>
                  refine Exists.intro (.tlam _ (mkLift sig2 (tmTyShift _)))
                    (And.intro (PStep.liftForall _ hsig2.1) ?_)
                  exact PretermEquiv.tlam
                    (PretermEquiv.app
                      (PretermEquiv.tapp
                        (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) hsig2.2)
                      (pretermEquiv_tmTyRename (fun x => x + 1) hs))

/-- One-step reduction `IStep` (`~>`) on quotient interpretation terms `ITerm` (Definition 4.2). -/
def IStep : ARS ITerm :=
  fun x y => exists s t : IPreterm, x = FTerm.mk s /\ y = FTerm.mk t /\ PStep s t

/-- Multi-step reduction `~>*` on quotient interpretation terms `ITerm`. -/
abbrev IStepStar : ARS ITerm := RedStar IStep

/-- Strong normalization (`Acc`) of a preterm under `PStep`. -/
abbrev PSN (t : IPreterm) : Prop := Acc (fun b a => PStep a b) t

/-- Strong normalization (`Acc`) of an interpretation term under `IStep`. -/
abbrev ISN (x : ITerm) : Prop := Acc (fun b a => IStep a b) x

/-- Characterization of `IStep` out of a quotient class `FTerm.mk s` via bisimulation. -/
theorem istep_mk_iff {s : IPreterm} {y : ITerm} :
    IStep (FTerm.mk s) y <-> exists s', PStep s s' /\ y = FTerm.mk s' := by
  constructor
  . intro h
    cases h with
    | intro a ha =>
        cases ha with
        | intro b hb =>
            have heq : PretermEquiv interpSig interpTermSig a s := fterm_mk_eq_iff.mp hb.1.symm
            cases pstep_equiv_compat heq hb.2.2 with
            | intro s' hs' =>
                refine Exists.intro s' (And.intro hs'.1 ?_)
                rw [hb.2.1]
                exact fterm_mk_eq_iff.mpr hs'.2
  . intro h
    cases h with
    | intro s' hs' =>
        exact Exists.intro s (Exists.intro s' (And.intro rfl (And.intro hs'.2 hs'.1)))

/-- Embedding of `PStep` into `IStep`. -/
theorem istep_of_pstep {s t : IPreterm} (h : PStep s t) : IStep (FTerm.mk s) (FTerm.mk t) :=
  Exists.intro s (Exists.intro t (And.intro rfl (And.intro rfl h)))

/-- Embedding of multi-step `RedStar PStep` into `IStepStar`. -/
theorem istepStar_of_pstepStar {s t : IPreterm} (h : RedStar PStep s t) :
    IStepStar (FTerm.mk s) (FTerm.mk t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (istep_of_pstep hstep)

/-- Exact equivalence between preterm strong normalization `PSN` and quotient strong
normalization `ISN`. -/
theorem psn_iff_isn {t : IPreterm} : PSN t <-> ISN (FTerm.mk t) := by
  constructor
  . intro hsn
    induction hsn with
    | intro a _ ih =>
        apply Acc.intro
        intro y hy
        cases istep_mk_iff.mp hy with
        | intro a' ha' =>
            rw [ha'.2]
            exact ih a' ha'.1
  . intro hsn
    have hgen : forall x : ITerm, ISN x -> forall s : IPreterm, x = FTerm.mk s -> PSN s := by
      intro x hx
      induction hx with
      | intro u _ ih =>
          intro s hs
          subst hs
          apply Acc.intro
          intro s' hs'
          exact ih (FTerm.mk s') (istep_of_pstep hs') s' rfl
    exact hgen (FTerm.mk t) hsn t rfl

/-- Quotient Rule 1a: reduction under term abstraction. -/
theorem istep_lam (ty : ITy) {x y : ITerm} (h : IStep x y) :
    IStep (FTerm.lam ty x) (FTerm.lam ty y) := by
  cases h with
  | intro s hs =>
      cases hs with
      | intro t ht =>
          rw [ht.1, ht.2.1]
          exact istep_of_pstep (PStep.lam ht.2.2)

/-- Quotient Rule 1b: reduction under type abstraction. -/
theorem istep_tlam (k : Kind) {x y : ITerm} (h : IStep x y) :
    IStep (FTerm.tlam k x) (FTerm.tlam k y) := by
  cases h with
  | intro s hs =>
      cases hs with
      | intro t ht =>
          rw [ht.1, ht.2.1]
          exact istep_of_pstep (PStep.tlam ht.2.2)

/-- Quotient Rule 2: reduction in the argument of application. -/
theorem istep_appR (u : ITerm) {x y : ITerm} (h : IStep x y) :
    IStep (FTerm.app u x) (FTerm.app u y) := by
  induction u using Quotient.ind with
  | _ u0 =>
      cases h with
      | intro s hs =>
          cases hs with
          | intro t ht =>
              rw [ht.1, ht.2.1]
              exact istep_of_pstep (PStep.appR ht.2.2)

/-- Quotient Rule 3a: reduction in the function of application. -/
theorem istep_appL {x y : ITerm} (u : ITerm) (h : IStep x y) :
    IStep (FTerm.app x u) (FTerm.app y u) := by
  induction u using Quotient.ind with
  | _ u0 =>
      cases h with
      | intro s hs =>
          cases hs with
          | intro t ht =>
              rw [ht.1, ht.2.1]
              exact istep_of_pstep (PStep.appL ht.2.2)

/-- Quotient Rule 3b: reduction in the term of type application. -/
theorem istep_tappL {x y : ITerm} (ty : ITy) (h : IStep x y) :
    IStep (FTerm.tapp x ty) (FTerm.tapp y ty) := by
  cases h with
  | intro s hs =>
      cases hs with
      | intro t ht =>
          rw [ht.1, ht.2.1]
          exact istep_of_pstep (PStep.tappL ht.2.2)

/-- Quotient Rule 4a: term beta-reduction. -/
theorem istep_betaTm (ty : ITy) (x y : ITerm) :
    IStep (FTerm.app (FTerm.lam ty x) y) (FTerm.tmSubst1 x y) := by
  induction x using Quotient.ind with
  | _ s =>
      induction y using Quotient.ind with
      | _ t => exact istep_of_pstep (PStep.betaTm ty s t)

/-- Quotient Rule 4b: type beta-reduction. -/
theorem istep_betaTy (k : Kind) (x : ITerm) (ty : ITy) :
    IStep (FTerm.tapp (FTerm.tlam k x) ty) (FTerm.tmTySubst1 x ty) := by
  induction x using Quotient.ind with
  | _ s => exact istep_of_pstep (PStep.betaTy k s ty)

/-- Quotient Rule 5 (modulo `TyConv`): `op_ty n m ~> evalNat op n m` whenever `ty =_beta nat`. -/
theorem istep_binOpNat (op : BinOp) {ty : ITy} (n m : Nat) (h : TyConv interpSig ty ITy.nat) :
    IStep (ITerm.binOp op ty (ITerm.natLit n) (ITerm.natLit m)) (ITerm.natLit (op.evalNat n m)) :=
  istep_of_pstep (PStep.binOpNat op n m (tyBetaStar_nat_of_tyConv h))

/-- Quotient Rule 6 (modulo `TyConv`): arrow expansion for `op`. -/
theorem istep_binOpArr (op : BinOp) {ty sigma tau : ITy} (x y : ITerm)
    (h : TyConv interpSig ty (.tarr sigma tau)) :
    IStep (ITerm.binOp op ty x y)
      (FTerm.lam sigma (ITerm.binOp op tau
        (FTerm.app (FTerm.tmShift x) (FTerm.var 0))
        (FTerm.app (FTerm.tmShift y) (FTerm.var 0)))) := by
  induction x using Quotient.ind with
  | _ s =>
      induction y using Quotient.ind with
      | _ t =>
          cases tyBetaStar_tarr_of_tyConv h with
          | intro sig2 hsig2 =>
              cases hsig2 with
              | intro tau2 htau2 =>
                  have hstep : IStep (FTerm.mk (mkBinOp op ty s t))
                      (FTerm.mk (.lam sig2 (mkBinOp op tau2
                        (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0))))) :=
                    istep_of_pstep (PStep.binOpArr op s t htau2.1)
                  have heq :
                      FTerm.mk (.lam sig2 (mkBinOp op tau2
                        (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0)))) =
                      FTerm.mk (.lam sigma (mkBinOp op tau
                        (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0)))) := by
                    apply Quotient.sound
                    exact PretermEquiv.lam htau2.2.1.symm
                      (PretermEquiv.app
                        (PretermEquiv.app
                          (PretermEquiv.tapp
                            (@PretermEquiv.const interpSig interpTermSig op.toSym) htau2.2.2.symm)
                          (pretermEquiv_refl _))
                        (pretermEquiv_refl _))
                  rw [heq] at hstep
                  exact hstep

/-- Quotient Rule 7 (modulo `TyConv`): universal expansion for `op`. -/
theorem istep_binOpForall (op : BinOp) {ty sigma : ITy} {k : Kind} (x y : ITerm)
    (h : TyConv interpSig ty (.tforall k sigma)) :
    IStep (ITerm.binOp op ty x y)
      (FTerm.tlam k (ITerm.binOp op sigma
        (FTerm.tapp (FTerm.tmTyShift x) (.tvar 0))
        (FTerm.tapp (FTerm.tmTyShift y) (.tvar 0)))) := by
  induction x using Quotient.ind with
  | _ s =>
      induction y using Quotient.ind with
      | _ t =>
          cases tyBetaStar_tforall_of_tyConv h with
          | intro sig2 hsig2 =>
              have hstep : IStep (FTerm.mk (mkBinOp op ty s t))
                  (FTerm.mk (.tlam k (mkBinOp op sig2
                    (.tapp (tmTyShift s) (.tvar 0)) (.tapp (tmTyShift t) (.tvar 0))))) :=
                istep_of_pstep (PStep.binOpForall op s t hsig2.1)
              have heq :
                  FTerm.mk (.tlam k (mkBinOp op sig2
                    (.tapp (tmTyShift s) (.tvar 0)) (.tapp (tmTyShift t) (.tvar 0)))) =
                  FTerm.mk (.tlam k (mkBinOp op sigma
                    (.tapp (tmTyShift s) (.tvar 0)) (.tapp (tmTyShift t) (.tvar 0)))) := by
                apply Quotient.sound
                exact PretermEquiv.tlam
                  (PretermEquiv.app
                    (PretermEquiv.app
                      (PretermEquiv.tapp
                        (@PretermEquiv.const interpSig interpTermSig op.toSym) hsig2.2.symm)
                      (pretermEquiv_refl _))
                    (pretermEquiv_refl _))
              rw [heq] at hstep
              exact hstep

/-- Quotient Rule 8 (modulo `TyConv`): `flatten_ty x ~> x` whenever `ty =_beta nat`. -/
theorem istep_flattenNat {ty : ITy} (x : ITerm) (h : TyConv interpSig ty ITy.nat) :
    IStep (ITerm.flatten ty x) x := by
  induction x using Quotient.ind with
  | _ s => exact istep_of_pstep (PStep.flattenNat s (tyBetaStar_nat_of_tyConv h))

/-- Quotient Rule 9 (modulo `TyConv`): arrow flattening. -/
theorem istep_flattenArr {ty sigma tau : ITy} (x : ITerm)
    (h : TyConv interpSig ty (.tarr sigma tau)) :
    IStep (ITerm.flatten ty x)
      (ITerm.flatten tau (FTerm.app x (ITerm.lift sigma (ITerm.natLit 0)))) := by
  induction x using Quotient.ind with
  | _ s =>
      cases tyBetaStar_tarr_of_tyConv h with
      | intro sig2 hsig2 =>
          cases hsig2 with
          | intro tau2 htau2 =>
              have hstep : IStep (FTerm.mk (mkFlatten ty s))
                  (FTerm.mk (mkFlatten tau2 (.app s (mkLift sig2 (mkNat 0))))) :=
                istep_of_pstep (PStep.flattenArr s htau2.1)
              have heq :
                  FTerm.mk (mkFlatten tau2 (.app s (mkLift sig2 (mkNat 0)))) =
                  FTerm.mk (mkFlatten tau (.app s (mkLift sigma (mkNat 0)))) := by
                apply Quotient.sound
                exact PretermEquiv.app
                  (PretermEquiv.tapp
                    (@PretermEquiv.const interpSig interpTermSig InterpSym.flatten) htau2.2.2.symm)
                  (PretermEquiv.app (pretermEquiv_refl s)
                    (PretermEquiv.app
                      (PretermEquiv.tapp
                        (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) htau2.2.1.symm)
                      (@PretermEquiv.const interpSig interpTermSig (InterpSym.natLit 0))))
              rw [heq] at hstep
              exact hstep

/-- Quotient Rule 10 (modulo `TyConv`): universal flattening. -/
theorem istep_flattenForall {ty sigma : ITy} {k : Kind} (x : ITerm)
    (h : TyConv interpSig ty (.tforall k sigma)) :
    IStep (ITerm.flatten ty x)
      (ITerm.flatten (tySubst1 sigma (chi interpSig k)) (FTerm.tapp x (chi interpSig k))) := by
  induction x using Quotient.ind with
  | _ s =>
      cases tyBetaStar_tforall_of_tyConv h with
      | intro sig2 hsig2 =>
          have hstep : IStep (FTerm.mk (mkFlatten ty s))
              (FTerm.mk (mkFlatten (tySubst1 sig2 (chi interpSig k))
                (.tapp s (chi interpSig k)))) :=
            istep_of_pstep (PStep.flattenForall s hsig2.1)
          have heq :
              FTerm.mk (mkFlatten (tySubst1 sig2 (chi interpSig k))
                (.tapp s (chi interpSig k))) =
              FTerm.mk (mkFlatten (tySubst1 sigma (chi interpSig k))
                (.tapp s (chi interpSig k))) := by
            apply Quotient.sound
            exact PretermEquiv.app
              (PretermEquiv.tapp
                (@PretermEquiv.const interpSig interpTermSig InterpSym.flatten)
                (tyConv_tySubst1 hsig2.2.symm (Conv.refl _)))
              (pretermEquiv_refl _)
          rw [heq] at hstep
          exact hstep

/-- Quotient Rule 11 (modulo `TyConv`): `lift_ty x ~> x` whenever `ty =_beta nat`. -/
theorem istep_liftNat {ty : ITy} (x : ITerm) (h : TyConv interpSig ty ITy.nat) :
    IStep (ITerm.lift ty x) x := by
  induction x using Quotient.ind with
  | _ s => exact istep_of_pstep (PStep.liftNat s (tyBetaStar_nat_of_tyConv h))

/-- Quotient Rule 12 (modulo `TyConv`): arrow lifting. -/
theorem istep_liftArr {ty sigma tau : ITy} (x : ITerm)
    (h : TyConv interpSig ty (.tarr sigma tau)) :
    IStep (ITerm.lift ty x) (FTerm.lam sigma (ITerm.lift tau (FTerm.tmShift x))) := by
  induction x using Quotient.ind with
  | _ s =>
      cases tyBetaStar_tarr_of_tyConv h with
      | intro sig2 hsig2 =>
          cases hsig2 with
          | intro tau2 htau2 =>
              have hstep : IStep (FTerm.mk (mkLift ty s))
                  (FTerm.mk (.lam sig2 (mkLift tau2 (tmShift s)))) :=
                istep_of_pstep (PStep.liftArr s htau2.1)
              have heq :
                  FTerm.mk (.lam sig2 (mkLift tau2 (tmShift s))) =
                  FTerm.mk (.lam sigma (mkLift tau (tmShift s))) := by
                apply Quotient.sound
                exact PretermEquiv.lam htau2.2.1.symm
                  (PretermEquiv.app
                    (PretermEquiv.tapp
                      (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) htau2.2.2.symm)
                    (pretermEquiv_refl _))
              rw [heq] at hstep
              exact hstep

/-- Quotient Rule 13 (modulo `TyConv`): universal lifting. -/
theorem istep_liftForall {ty sigma : ITy} {k : Kind} (x : ITerm)
    (h : TyConv interpSig ty (.tforall k sigma)) :
    IStep (ITerm.lift ty x) (FTerm.tlam k (ITerm.lift sigma (FTerm.tmTyShift x))) := by
  induction x using Quotient.ind with
  | _ s =>
      cases tyBetaStar_tforall_of_tyConv h with
      | intro sig2 hsig2 =>
          have hstep : IStep (FTerm.mk (mkLift ty s))
              (FTerm.mk (.tlam k (mkLift sig2 (tmTyShift s)))) :=
            istep_of_pstep (PStep.liftForall s hsig2.1)
          have heq :
              FTerm.mk (.tlam k (mkLift sig2 (tmTyShift s))) =
              FTerm.mk (.tlam k (mkLift sigma (tmTyShift s))) := by
            apply Quotient.sound
            exact PretermEquiv.tlam
              (PretermEquiv.app
                (PretermEquiv.tapp
                  (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) hsig2.2.symm)
                (pretermEquiv_refl _))
          rw [heq] at hstep
          exact hstep

/-! ## Section 4: Lemma 4.3 (Subject Reduction), Local Confluence (`WCR`), and Huet80 Integration -/

/-- **Lemma 4.3 (Subject Reduction for `PStep`, Czajka & Kop 2019, Section 4.1):** If
`Delta; Gamma |- t : tau` (with well-formed `Gamma`) and `PStep t t'`, then
`Delta; Gamma |- t' : tau`. -/
theorem lemma4_3_pstep_subject_reduction {Delta : List Kind} {Gamma : List ITy}
    {t t' : IPreterm} {tau : ITy}
    (ht : HasType interpSig interpTermSig Delta Gamma t tau)
    (hstep : PStep t t')
    (hwf : CtxWF interpSig Delta Gamma) :
    HasType interpSig interpTermSig Delta Gamma t' tau := by
  induction hstep generalizing Delta Gamma tau with
  | lam _ ih =>
      cases hasType_lam_inv ht with
      | intro ret hret =>
          have hbody' := ih hret.2.1 (ctxWF_cons hwf hret.1)
          exact HasType.conv (HasType.lam hret.1 hbody') hret.2.2 (hasType_type_kind ht)
  | tlam _ ih =>
      cases hasType_tlam_inv ht with
      | intro ret hret =>
          have hbody' := ih hret.1 (ctxWF_tyShift hwf)
          exact HasType.conv (HasType.tlam hbody') hret.2 (hasType_type_kind ht)
  | appR _ ih =>
      cases hasType_app_inv ht with
      | intro a ha =>
          cases ha with
          | intro b hb =>
              exact HasType.conv (HasType.app hb.1 (ih hb.2.1 hwf)) hb.2.2 (hasType_type_kind ht)
  | appL _ ih =>
      cases hasType_app_inv ht with
      | intro a ha =>
          cases ha with
          | intro b hb =>
              exact HasType.conv (HasType.app (ih hb.1 hwf) hb.2.1) hb.2.2 (hasType_type_kind ht)
  | tappL _ ih =>
      cases hasType_tapp_inv ht with
      | intro k hk =>
          cases hk with
          | intro rho hrho =>
              exact HasType.conv (HasType.tapp (ih hrho.1 hwf) hrho.2.1) hrho.2.2
                (hasType_type_kind ht)
  | betaTm ty s u =>
      cases hasType_app_inv ht with
      | intro a ha =>
          cases ha with
          | intro b hb =>
              cases hasType_lam_inv hb.1 with
              | intro ret hret =>
                  have hinj := tyConv_tarr_inj hret.2.2
                  have hu : HasType interpSig interpTermSig Delta Gamma u ty :=
                    HasType.conv hb.2.1 hinj.1.symm hret.1
                  have hsub := lemma2_6_tmSubst1 hret.2.1 hu hwf
                  exact HasType.conv hsub (Conv.trans hinj.2 hb.2.2) (hasType_type_kind ht)
  | betaTy k s ty =>
      cases hasType_tapp_inv ht with
      | intro k0 hk0 =>
          cases hk0 with
          | intro rho hrho =>
              cases hasType_tlam_inv hrho.1 with
              | intro ret hret =>
                  have hinj := tyConv_tforall_inj hret.2
                  cases hinj.1
                  have hsub := lemma2_6_tmTySubst1 hret.1 hrho.2.1
                  have hconv := Conv.trans (tyConv_tySubst1 hinj.2 (Conv.refl ty)) hrho.2.2
                  exact HasType.conv hsub hconv (hasType_type_kind ht)
  | binOpNat op n m hty =>
      have hinv := hasType_mkBinOp_inv ht
      have hconv := Conv.trans (Conv.of_redStar_symm hty) hinv.2.2.2
      exact HasType.conv (HasType.const (F := interpTermSig) (InterpSym.natLit (op.evalNat n m)))
        hconv (hasType_type_kind ht)
  | @binOpArr op ty sigma tau1 s u hty =>
      have hinv := hasType_mkBinOp_inv ht
      have hk_arr : HasKind interpSig Delta (.tarr sigma tau1) .star :=
        tyBetaStar_subject_reduction hinv.1 hty
      cases hk_arr with
      | tarr hks hkt =>
          have hs_arr : HasType interpSig interpTermSig Delta Gamma s (.tarr sigma tau1) :=
            HasType.conv hinv.2.1 (Conv.of_redStar hty) (HasKind.tarr hks hkt)
          have hu_arr : HasType interpSig interpTermSig Delta Gamma u (.tarr sigma tau1) :=
            HasType.conv hinv.2.2.1 (Conv.of_redStar hty) (HasKind.tarr hks hkt)
          have hvar : HasType interpSig interpTermSig Delta (sigma :: Gamma) (.var 0) sigma :=
            HasType.var rfl hks
          have hsapp := HasType.app (hasType_tmShift hs_arr) hvar
          have huapp := HasType.app (hasType_tmShift hu_arr) hvar
          have hop := hasType_mkBinOp (op := op) hkt hsapp huapp
          have hlam := HasType.lam hks hop
          have hconv := Conv.trans (Conv.of_redStar_symm hty) hinv.2.2.2
          exact HasType.conv hlam hconv (hasType_type_kind ht)
  | @binOpForall op ty sigma k s u hty =>
      have hinv := hasType_mkBinOp_inv ht
      have hk_fa : HasKind interpSig Delta (.tforall k sigma) .star :=
        tyBetaStar_subject_reduction hinv.1 hty
      cases hk_fa with
      | tforall hks =>
          have hs_fa : HasType interpSig interpTermSig Delta Gamma s (.tforall k sigma) :=
            HasType.conv hinv.2.1 (Conv.of_redStar hty) (HasKind.tforall hks)
          have hu_fa : HasType interpSig interpTermSig Delta Gamma u (.tforall k sigma) :=
            HasType.conv hinv.2.2.1 (Conv.of_redStar hty) (HasKind.tforall hks)
          have hst := HasType.tapp (hasType_tmTyShift (k := k) hs_fa) (HasKind.tvar (i := 0) rfl)
          have hut := HasType.tapp (hasType_tmTyShift (k := k) hu_fa) (HasKind.tvar (i := 0) rfl)
          rw [tySubst1_tyRename_upShift sigma] at hst
          rw [tySubst1_tyRename_upShift sigma] at hut
          have hop := hasType_mkBinOp (op := op) hks hst hut
          have htlam := HasType.tlam hop
          have hconv := Conv.trans (Conv.of_redStar_symm hty) hinv.2.2.2
          exact HasType.conv htlam hconv (hasType_type_kind ht)
  | flattenNat s hty =>
      have hinv := hasType_mkFlatten_inv ht
      have hconv := Conv.trans (Conv.of_redStar hty) hinv.2.2
      exact HasType.conv hinv.2.1 hconv (hasType_type_kind ht)
  | @flattenArr ty sigma tau1 s hty =>
      have hinv := hasType_mkFlatten_inv ht
      have hk_arr : HasKind interpSig Delta (.tarr sigma tau1) .star :=
        tyBetaStar_subject_reduction hinv.1 hty
      cases hk_arr with
      | tarr hks hkt =>
          have hs_arr : HasType interpSig interpTermSig Delta Gamma s (.tarr sigma tau1) :=
            HasType.conv hinv.2.1 (Conv.of_redStar hty) (HasKind.tarr hks hkt)
          have hlift0 : HasType interpSig interpTermSig Delta Gamma (mkLift sigma (mkNat 0)) sigma :=
            hasType_mkLift hks (HasType.const (F := interpTermSig) (InterpSym.natLit 0))
          have hfl := hasType_mkFlatten hkt (HasType.app hs_arr hlift0)
          exact HasType.conv hfl hinv.2.2 (hasType_type_kind ht)
  | @flattenForall ty sigma k s hty =>
      have hinv := hasType_mkFlatten_inv ht
      have hk_fa : HasKind interpSig Delta (.tforall k sigma) .star :=
        tyBetaStar_subject_reduction hinv.1 hty
      cases hk_fa with
      | tforall hks =>
          have hs_fa : HasType interpSig interpTermSig Delta Gamma s (.tforall k sigma) :=
            HasType.conv hinv.2.1 (Conv.of_redStar hty) (HasKind.tforall hks)
          have hchi : HasKind interpSig Delta (chi interpSig k) k := hasKind_chi k Delta
          have hsub_k : HasKind interpSig Delta (tySubst1 sigma (chi interpSig k)) .star :=
            hasKind_tySubst1 hks hchi
          have hfl := hasType_mkFlatten hsub_k (HasType.tapp hs_fa hchi)
          exact HasType.conv hfl hinv.2.2 (hasType_type_kind ht)
  | liftNat s hty =>
      have hinv := hasType_mkLift_inv ht
      have hconv := Conv.trans (Conv.of_redStar_symm hty) hinv.2.2
      exact HasType.conv hinv.2.1 hconv (hasType_type_kind ht)
  | @liftArr ty sigma tau1 s hty =>
      have hinv := hasType_mkLift_inv ht
      have hk_arr : HasKind interpSig Delta (.tarr sigma tau1) .star :=
        tyBetaStar_subject_reduction hinv.1 hty
      cases hk_arr with
      | tarr hks hkt =>
          have hlift := hasType_mkLift hkt (hasType_tmShift (sigma := sigma) hinv.2.1)
          have hlam := HasType.lam hks hlift
          have hconv := Conv.trans (Conv.of_redStar_symm hty) hinv.2.2
          exact HasType.conv hlam hconv (hasType_type_kind ht)
  | @liftForall ty sigma k s hty =>
      have hinv := hasType_mkLift_inv ht
      have hk_fa : HasKind interpSig Delta (.tforall k sigma) .star :=
        tyBetaStar_subject_reduction hinv.1 hty
      cases hk_fa with
      | tforall hks =>
          have hs_sh : HasType interpSig interpTermSig (k :: Delta) (Gamma.map tyShift)
              (tmTyShift s) ITy.nat := hasType_tmTyShift hinv.2.1
          have hlift := hasType_mkLift hks hs_sh
          have htlam := HasType.tlam hlift
          have hconv := Conv.trans (Conv.of_redStar_symm hty) hinv.2.2
          exact HasType.conv htlam hconv (hasType_type_kind ht)

/-- **Lemma 4.3 (Subject Reduction for `IStep`):** Quotient reduction `IStep` preserves typing. -/
theorem lemma4_3_istep_subject_reduction {Delta : List Kind} {Gamma : List ITy}
    {x y : ITerm} {tau : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x tau)
    (hstep : IStep x y)
    (hwf : CtxWF interpSig Delta Gamma) :
    FTerm.HasType interpSig interpTermSig Delta Gamma y tau := by
  cases hx with
  | intro s hs =>
      rw [hs.1] at hstep
      cases istep_mk_iff.mp hstep with
      | intro s' hs' =>
          exact Exists.intro s' (And.intro hs'.2
            (lemma4_3_pstep_subject_reduction hs.2 hs'.1 hwf))

/-- Multi-step subject reduction for `IStepStar`. -/
theorem istepStar_subject_reduction {Delta : List Kind} {Gamma : List ITy}
    {x y : ITerm} {tau : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x tau)
    (hred : IStepStar x y)
    (hwf : CtxWF interpSig Delta Gamma) :
    FTerm.HasType interpSig interpTermSig Delta Gamma y tau := by
  induction hred with
  | refl => exact hx
  | tail _ hstep ih => exact lemma4_3_istep_subject_reduction ih hstep hwf

/-- Corollary of Lemma 4.3: closed interpretation terms remain closed under `IStepStar`. -/
theorem istepStar_preserves_closed {x y : ITerm} {tau : ITy}
    (hx : FTerm.HasType interpSig interpTermSig [] [] x tau) (hred : IStepStar x y) :
    FTerm.HasType interpSig interpTermSig [] [] y tau :=
  istepStar_subject_reduction hx hred (ctxWF_nil [])

/-- Congruence of `RedStar PStep` under `lam`. -/
theorem pstepStar_lam {ty : ITy} {s t : IPreterm} (h : RedStar PStep s t) :
    RedStar PStep (.lam ty s) (.lam ty t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (PStep.lam hstep)

/-- Congruence of `RedStar PStep` under `tlam`. -/
theorem pstepStar_tlam {k : Kind} {s t : IPreterm} (h : RedStar PStep s t) :
    RedStar PStep (.tlam k s) (.tlam k t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (PStep.tlam hstep)

/-- Congruence of `RedStar PStep` in the function position of `app`. -/
theorem pstepStar_appL {s t u : IPreterm} (h : RedStar PStep s t) :
    RedStar PStep (.app s u) (.app t u) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (PStep.appL hstep)

/-- Congruence of `RedStar PStep` in the argument position of `app`. -/
theorem pstepStar_appR {u s t : IPreterm} (h : RedStar PStep s t) :
    RedStar PStep (.app u s) (.app u t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (PStep.appR hstep)

/-- Congruence of `RedStar PStep` in both sides of `app`. -/
theorem pstepStar_app {s s' t t' : IPreterm}
    (hs : RedStar PStep s s') (ht : RedStar PStep t t') :
    RedStar PStep (.app s t) (.app s' t') :=
  RedStar.trans (pstepStar_appL hs) (pstepStar_appR ht)

/-- Congruence of `RedStar PStep` in the term position of `tapp`. -/
theorem pstepStar_tappL {s t : IPreterm} {ty : ITy} (h : RedStar PStep s t) :
    RedStar PStep (.tapp s ty) (.tapp t ty) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (PStep.tappL hstep)

/-- Congruence of `RedStar PStep` under `tmRename`. -/
theorem pstepStar_tmRename (rho : Nat -> Nat) {s t : IPreterm} (h : RedStar PStep s t) :
    RedStar PStep (tmRename rho s) (tmRename rho t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (pstep_tmRename rho hstep)

/-- Congruence of `RedStar PStep` under `tmTyRename`. -/
theorem pstepStar_tmTyRename (rho : Nat -> Nat) {s t : IPreterm} (h : RedStar PStep s t) :
    RedStar PStep (tmTyRename rho s) (tmTyRename rho t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (pstep_tmTyRename rho hstep)

/-- Congruence of `RedStar PStep` under pointwise reduction of a parallel term substitution. -/
theorem pstepStar_tmSubst_map :
    forall (s : IPreterm) (g1 g2 : Nat -> IPreterm),
      (forall i, RedStar PStep (g1 i) (g2 i)) ->
      RedStar PStep (tmSubst g1 s) (tmSubst g2 s)
  | .var i, _, _, h => h i
  | .const _, _, _, _ => RedStar.refl _
  | .lam _ body, g1, g2, h => by
      apply pstepStar_lam
      apply pstepStar_tmSubst_map body (upTmSubst g1) (upTmSubst g2)
      intro i
      cases i with
      | zero => exact RedStar.refl _
      | succ j => exact pstepStar_tmRename (fun x => x + 1) (h j)
  | .tlam _ body, g1, g2, h => by
      apply pstepStar_tlam
      apply pstepStar_tmSubst_map body (fun i => tmTyShift (g1 i)) (fun i => tmTyShift (g2 i))
      intro i
      exact pstepStar_tmTyRename (fun x => x + 1) (h i)
  | .app t1 t2, g1, g2, h =>
      pstepStar_app (pstepStar_tmSubst_map t1 g1 g2 h) (pstepStar_tmSubst_map t2 g1 g2 h)
  | .tapp t _, g1, g2, h =>
      pstepStar_tappL (pstepStar_tmSubst_map t g1 g2 h)

/-- Congruence of `RedStar PStep` in the argument of `tmSubst1`. -/
theorem pstepStar_tmSubst1_arg {s u u' : IPreterm} (h : PStep u u') :
    RedStar PStep (tmSubst1 s u) (tmSubst1 s u') := by
  apply pstepStar_tmSubst_map s (consTm u Preterm.var) (consTm u' Preterm.var)
  intro i
  cases i with
  | zero => exact RedStar.single h
  | succ _ => exact RedStar.refl _

/-- No function symbol constant admits a `PStep` reduction. -/
theorem pstep_const_false {f : InterpSym} {u : IPreterm} (h : PStep (.const f) u) : False := by
  cases h

/-- No type application of a function symbol constant admits a `PStep` reduction. -/
theorem pstep_tapp_const_false {f : InterpSym} {ty : ITy} {u : IPreterm}
    (h : PStep (.tapp (.const f) ty) u) : False := by
  cases h with
  | tappL hs => cases hs

/-- A partial binary operator application `(op * ty) s` can only reduce inside `s`. -/
theorem pstep_app_binOp_inv {op : BinOp} {ty : ITy} {s u : IPreterm}
    (h : PStep (.app (.tapp (.const op.toSym) ty) s) u) :
    exists s', PStep s s' /\ u = .app (.tapp (.const op.toSym) ty) s' := by
  cases op with
  | plus =>
      cases h with
      | appR hs => exact Exists.intro _ (And.intro hs rfl)
      | appL hf => exact False.elim (pstep_tapp_const_false hf)
  | mult =>
      cases h with
      | appR hs => exact Exists.intro _ (And.intro hs rfl)
      | appL hf => exact False.elim (pstep_tapp_const_false hf)

/-- Joinability modulo `PretermEquiv` for `PStep`: helper target of local confluence. -/
def JoinModEquiv (u1 u2 : IPreterm) : Prop :=
  exists w1 w2, RedStar PStep u1 w1 /\ RedStar PStep u2 w2 /\
    PretermEquiv interpSig interpTermSig w1 w2

/-- Symmetry of `JoinModEquiv`. -/
theorem joinModEquiv_symm {u1 u2 : IPreterm} (h : JoinModEquiv u1 u2) : JoinModEquiv u2 u1 := by
  cases h with
  | intro w1 hw1 =>
      cases hw1 with
      | intro w2 hw2 =>
          exact Exists.intro w2 (Exists.intro w1
            (And.intro hw2.2.1 (And.intro hw2.1 (pretermEquiv_symm hw2.2.2))))

/-- Reflexivity up to `PretermEquiv` of `JoinModEquiv`. -/
theorem joinModEquiv_of_equiv {u1 u2 : IPreterm}
    (h : PretermEquiv interpSig interpTermSig u1 u2) : JoinModEquiv u1 u2 :=
  Exists.intro u1 (Exists.intro u2 (And.intro (RedStar.refl u1) (And.intro (RedStar.refl u2) h)))

/-- Lifting `JoinModEquiv` through `lam`. -/
theorem joinModEquiv_lam {ty : ITy} {u1 u2 : IPreterm} (h : JoinModEquiv u1 u2) :
    JoinModEquiv (.lam ty u1) (.lam ty u2) := by
  cases h with
  | intro w1 hw1 =>
      cases hw1 with
      | intro w2 hw2 =>
          exact Exists.intro (.lam ty w1) (Exists.intro (.lam ty w2)
            (And.intro (pstepStar_lam hw2.1) (And.intro (pstepStar_lam hw2.2.1)
              (PretermEquiv.lam (Conv.refl ty) hw2.2.2))))

/-- Lifting `JoinModEquiv` through `tlam`. -/
theorem joinModEquiv_tlam {k : Kind} {u1 u2 : IPreterm} (h : JoinModEquiv u1 u2) :
    JoinModEquiv (.tlam k u1) (.tlam k u2) := by
  cases h with
  | intro w1 hw1 =>
      cases hw1 with
      | intro w2 hw2 =>
          exact Exists.intro (.tlam k w1) (Exists.intro (.tlam k w2)
            (And.intro (pstepStar_tlam hw2.1) (And.intro (pstepStar_tlam hw2.2.1)
              (PretermEquiv.tlam hw2.2.2))))

/-- Lifting `JoinModEquiv` through `app` on the right. -/
theorem joinModEquiv_appR {u v1 v2 : IPreterm} (h : JoinModEquiv v1 v2) :
    JoinModEquiv (.app u v1) (.app u v2) := by
  cases h with
  | intro w1 hw1 =>
      cases hw1 with
      | intro w2 hw2 =>
          exact Exists.intro (.app u w1) (Exists.intro (.app u w2)
            (And.intro (pstepStar_appR hw2.1) (And.intro (pstepStar_appR hw2.2.1)
              (PretermEquiv.app (pretermEquiv_refl u) hw2.2.2))))

/-- Lifting `JoinModEquiv` through `app` on the left. -/
theorem joinModEquiv_appL {u1 u2 v : IPreterm} (h : JoinModEquiv u1 u2) :
    JoinModEquiv (.app u1 v) (.app u2 v) := by
  cases h with
  | intro w1 hw1 =>
      cases hw1 with
      | intro w2 hw2 =>
          exact Exists.intro (.app w1 v) (Exists.intro (.app w2 v)
            (And.intro (pstepStar_appL hw2.1) (And.intro (pstepStar_appL hw2.2.1)
              (PretermEquiv.app hw2.2.2 (pretermEquiv_refl v)))))

/-- Lifting `JoinModEquiv` through `tapp`. -/
theorem joinModEquiv_tappL {u1 u2 : IPreterm} {ty : ITy} (h : JoinModEquiv u1 u2) :
    JoinModEquiv (.tapp u1 ty) (.tapp u2 ty) := by
  cases h with
  | intro w1 hw1 =>
      cases hw1 with
      | intro w2 hw2 =>
          exact Exists.intro (.tapp w1 ty) (Exists.intro (.tapp w2 ty)
            (And.intro (pstepStar_tappL hw2.1) (And.intro (pstepStar_tappL hw2.2.1)
              (PretermEquiv.tapp hw2.2.2 (Conv.refl ty)))))

/-- Injectivity of `BinOp.toSym`. -/
theorem binOp_toSym_inj {o1 o2 : BinOp} (h : o1.toSym = o2.toSym) : o1 = o2 := by
  cases o1 <;> cases o2
  . rfl
  . cases h
  . cases h
  . rfl

/-- Injectivity of `mkBinOp` in all four arguments. -/
theorem mkBinOp_inj {o1 o2 : BinOp} {ty1 ty2 : ITy} {s1 s2 t1 t2 : IPreterm}
    (h : mkBinOp o1 ty1 s1 t1 = mkBinOp o2 ty2 s2 t2) :
    o1 = o2 /\ ty1 = ty2 /\ s1 = s2 /\ t1 = t2 := by
  unfold mkBinOp at h
  cases o1 <;> cases o2 <;> cases h
  . exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  . exact And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Helper: local confluence peak with `binOpNat` on the left. -/
theorem pstep_wcr_binOpNat {op : BinOp} {ty : ITy} {n m : Nat} {u2 : IPreterm}
    (hty : TyBetaStar interpSig ty ITy.nat)
    (h2 : PStep (mkBinOp op ty (mkNat n) (mkNat m)) u2) :
    JoinModEquiv (mkNat (op.evalNat n m)) u2 := by
  generalize heq : mkBinOp op ty (mkNat n) (mkNat m) = lhs at h2
  cases h2 with
  | appR hr =>
      cases heq
      exact False.elim (pstep_const_false hr)
  | appL hl =>
      cases heq
      cases pstep_app_binOp_inv hl with
      | intro _ hs => exact False.elim (pstep_const_false hs.1)
  | binOpNat op2 n2 m2 _ =>
      have hinj := mkBinOp_inj heq
      cases hinj.1
      cases hinj.2.1
      have hn : n = n2 := by
        have h := hinj.2.2.1
        cases h
        rfl
      have hm : m = m2 := by
        have h := hinj.2.2.2
        cases h
        rfl
      subst hn
      subst hm
      exact joinModEquiv_of_equiv (pretermEquiv_refl _)
  | binOpArr op2 _ _ hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.2.1
      exact False.elim (tyConv_tconst_tarr_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))
  | binOpForall op2 _ _ hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.2.1
      exact False.elim (tyConv_tconst_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))
  | lam _ | tlam _ | tappL _ | betaTm _ _ _ | betaTy _ _ _ => cases heq
  | flattenNat _ _ | flattenArr _ _ | flattenForall _ _
  | liftNat _ _ | liftArr _ _ | liftForall _ _ => cases heq

/-- Helper: local confluence peak with `binOpArr` on the left. -/
theorem pstep_wcr_binOpArr {op : BinOp} {ty sigma tau : ITy} {s t u2 : IPreterm}
    (hty : TyBetaStar interpSig ty (.tarr sigma tau))
    (h2 : PStep (mkBinOp op ty s t) u2) :
    JoinModEquiv
      (.lam sigma (mkBinOp op tau (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0))))
      u2 := by
  generalize heq : mkBinOp op ty s t = lhs at h2
  cases h2 with
  | appR ht' =>
      cases heq
      rename_i t'
      let w := Preterm.lam sigma
        (mkBinOp op tau (.app (tmShift s) (.var 0)) (.app (tmShift t') (.var 0)))
      have hl : PStep
          (.lam sigma (mkBinOp op tau (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0)))) w :=
        PStep.lam (PStep.appR (PStep.appL (pstep_tmRename (fun x => x + 1) ht')))
      have hr : PStep (mkBinOp op ty s t') w := PStep.binOpArr op s t' hty
      exact Exists.intro w (Exists.intro w
        (And.intro (RedStar.single hl) (And.intro (RedStar.single hr) (pretermEquiv_refl w))))
  | appL hl0 =>
      cases heq
      cases pstep_app_binOp_inv hl0 with
      | intro s' hs' =>
          rw [hs'.2]
          let w := Preterm.lam sigma
            (mkBinOp op tau (.app (tmShift s') (.var 0)) (.app (tmShift t) (.var 0)))
          have hl : PStep
              (.lam sigma (mkBinOp op tau (.app (tmShift s) (.var 0)) (.app (tmShift t) (.var 0))))
              w :=
            PStep.lam (PStep.appL (PStep.appR (PStep.appL (pstep_tmRename (fun x => x + 1) hs'.1))))
          have hr : PStep (mkBinOp op ty s' t) w := PStep.binOpArr op s' t hty
          exact Exists.intro w (Exists.intro w
            (And.intro (RedStar.single hl) (And.intro (RedStar.single hr) (pretermEquiv_refl w))))
  | binOpNat op2 _ _ hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.2.1
      exact False.elim (tyConv_tconst_tarr_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | binOpArr op2 s2 t2 hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.1
      cases hinj.2.1
      cases hinj.2.2.1
      cases hinj.2.2.2
      have hti := tyConv_tarr_inj (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2))
      apply joinModEquiv_of_equiv
      exact PretermEquiv.lam hti.1
        (PretermEquiv.app
          (PretermEquiv.app
            (PretermEquiv.tapp
              (@PretermEquiv.const interpSig interpTermSig op.toSym) hti.2)
            (pretermEquiv_refl _))
          (pretermEquiv_refl _))
  | binOpForall op2 _ _ hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.2.1
      exact False.elim (tyConv_tarr_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))
  | lam _ | tlam _ | tappL _ | betaTm _ _ _ | betaTy _ _ _ => cases heq
  | flattenNat _ _ | flattenArr _ _ | flattenForall _ _
  | liftNat _ _ | liftArr _ _ | liftForall _ _ => cases heq

/-- Helper: local confluence peak with `binOpForall` on the left. -/
theorem pstep_wcr_binOpForall {op : BinOp} {ty sigma : ITy} {k : Kind} {s t u2 : IPreterm}
    (hty : TyBetaStar interpSig ty (.tforall k sigma))
    (h2 : PStep (mkBinOp op ty s t) u2) :
    JoinModEquiv
      (.tlam k (mkBinOp op sigma (.tapp (tmTyShift s) (.tvar 0)) (.tapp (tmTyShift t) (.tvar 0))))
      u2 := by
  generalize heq : mkBinOp op ty s t = lhs at h2
  cases h2 with
  | appR ht' =>
      cases heq
      rename_i t'
      let w := Preterm.tlam k
        (mkBinOp op sigma (.tapp (tmTyShift s) (.tvar 0)) (.tapp (tmTyShift t') (.tvar 0)))
      have hl : PStep
          (.tlam k (mkBinOp op sigma (.tapp (tmTyShift s) (.tvar 0)) (.tapp (tmTyShift t) (.tvar 0))))
          w :=
        PStep.tlam (PStep.appR (PStep.tappL (pstep_tmTyRename (fun x => x + 1) ht')))
      have hr : PStep (mkBinOp op ty s t') w := PStep.binOpForall op s t' hty
      exact Exists.intro w (Exists.intro w
        (And.intro (RedStar.single hl) (And.intro (RedStar.single hr) (pretermEquiv_refl w))))
  | appL hl0 =>
      cases heq
      cases pstep_app_binOp_inv hl0 with
      | intro s' hs' =>
          rw [hs'.2]
          let w := Preterm.tlam k
            (mkBinOp op sigma (.tapp (tmTyShift s') (.tvar 0)) (.tapp (tmTyShift t) (.tvar 0)))
          have hl : PStep
              (.tlam k (mkBinOp op sigma (.tapp (tmTyShift s) (.tvar 0))
                (.tapp (tmTyShift t) (.tvar 0)))) w :=
            PStep.tlam (PStep.appL (PStep.appR
              (PStep.tappL (pstep_tmTyRename (fun x => x + 1) hs'.1))))
          have hr : PStep (mkBinOp op ty s' t) w := PStep.binOpForall op s' t hty
          exact Exists.intro w (Exists.intro w
            (And.intro (RedStar.single hl) (And.intro (RedStar.single hr) (pretermEquiv_refl w))))
  | binOpNat op2 _ _ hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.2.1
      exact False.elim (tyConv_tconst_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | binOpArr op2 _ _ hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.2.1
      exact False.elim (tyConv_tarr_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | binOpForall op2 s2 t2 hty2 =>
      have hinj := mkBinOp_inj heq
      cases hinj.1
      cases hinj.2.1
      cases hinj.2.2.1
      cases hinj.2.2.2
      have hti := tyConv_tforall_inj (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2))
      cases hti.1
      apply joinModEquiv_of_equiv
      exact PretermEquiv.tlam
        (PretermEquiv.app
          (PretermEquiv.app
            (PretermEquiv.tapp
              (@PretermEquiv.const interpSig interpTermSig op.toSym) hti.2)
            (pretermEquiv_refl _))
          (pretermEquiv_refl _))
  | lam _ | tlam _ | tappL _ | betaTm _ _ _ | betaTy _ _ _ => cases heq
  | flattenNat _ _ | flattenArr _ _ | flattenForall _ _
  | liftNat _ _ | liftArr _ _ | liftForall _ _ => cases heq

/-- Helper: local confluence peak with `flattenNat` on the left. -/
theorem pstep_wcr_flattenNat {ty : ITy} {s u2 : IPreterm}
    (hty : TyBetaStar interpSig ty ITy.nat) (h2 : PStep (mkFlatten ty s) u2) :
    JoinModEquiv s u2 := by
  cases h2 with
  | appL hl => exact False.elim (pstep_tapp_const_false hl)
  | appR hs' =>
      rename_i s'
      exact Exists.intro s' (Exists.intro s'
        (And.intro (RedStar.single hs')
          (And.intro (RedStar.single (PStep.flattenNat s' hty)) (pretermEquiv_refl s'))))
  | flattenNat _ _ => exact joinModEquiv_of_equiv (pretermEquiv_refl s)
  | flattenArr _ hty2 =>
      exact False.elim (tyConv_tconst_tarr_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))
  | flattenForall _ hty2 =>
      exact False.elim (tyConv_tconst_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))

/-- Helper: local confluence peak with `flattenArr` on the left. -/
theorem pstep_wcr_flattenArr {ty sigma tau : ITy} {s u2 : IPreterm}
    (hty : TyBetaStar interpSig ty (.tarr sigma tau)) (h2 : PStep (mkFlatten ty s) u2) :
    JoinModEquiv (mkFlatten tau (.app s (mkLift sigma (mkNat 0)))) u2 := by
  cases h2 with
  | appL hl => exact False.elim (pstep_tapp_const_false hl)
  | appR hs' =>
      rename_i s'
      let w := mkFlatten tau (.app s' (mkLift sigma (mkNat 0)))
      exact Exists.intro w (Exists.intro w
        (And.intro (RedStar.single (PStep.appR (PStep.appL hs')))
          (And.intro (RedStar.single (PStep.flattenArr s' hty)) (pretermEquiv_refl w))))
  | flattenNat _ hty2 =>
      exact False.elim (tyConv_tconst_tarr_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | flattenArr _ hty2 =>
      have hinj := tyConv_tarr_inj (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2))
      apply joinModEquiv_of_equiv
      exact PretermEquiv.app
        (PretermEquiv.tapp
          (@PretermEquiv.const interpSig interpTermSig InterpSym.flatten) hinj.2)
        (PretermEquiv.app (pretermEquiv_refl s)
          (PretermEquiv.app
            (PretermEquiv.tapp
              (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) hinj.1)
            (@PretermEquiv.const interpSig interpTermSig (InterpSym.natLit 0))))
  | flattenForall _ hty2 =>
      exact False.elim (tyConv_tarr_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))

/-- Helper: local confluence peak with `flattenForall` on the left. -/
theorem pstep_wcr_flattenForall {ty sigma : ITy} {k : Kind} {s u2 : IPreterm}
    (hty : TyBetaStar interpSig ty (.tforall k sigma)) (h2 : PStep (mkFlatten ty s) u2) :
    JoinModEquiv (mkFlatten (tySubst1 sigma (chi interpSig k)) (.tapp s (chi interpSig k))) u2 := by
  cases h2 with
  | appL hl => exact False.elim (pstep_tapp_const_false hl)
  | appR hs' =>
      rename_i s'
      let w := mkFlatten (tySubst1 sigma (chi interpSig k)) (.tapp s' (chi interpSig k))
      exact Exists.intro w (Exists.intro w
        (And.intro (RedStar.single (PStep.appR (PStep.tappL hs')))
          (And.intro (RedStar.single (PStep.flattenForall s' hty)) (pretermEquiv_refl w))))
  | flattenNat _ hty2 =>
      exact False.elim (tyConv_tconst_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | flattenArr _ hty2 =>
      exact False.elim (tyConv_tarr_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | flattenForall _ hty2 =>
      have hinj := tyConv_tforall_inj (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2))
      cases hinj.1
      apply joinModEquiv_of_equiv
      exact PretermEquiv.app
        (PretermEquiv.tapp
          (@PretermEquiv.const interpSig interpTermSig InterpSym.flatten)
          (tyConv_tySubst1 hinj.2 (Conv.refl _)))
        (pretermEquiv_refl _)

/-- Helper: local confluence peak with `liftNat` on the left. -/
theorem pstep_wcr_liftNat {ty : ITy} {s u2 : IPreterm}
    (hty : TyBetaStar interpSig ty ITy.nat) (h2 : PStep (mkLift ty s) u2) :
    JoinModEquiv s u2 := by
  cases h2 with
  | appL hl => exact False.elim (pstep_tapp_const_false hl)
  | appR hs' =>
      rename_i s'
      exact Exists.intro s' (Exists.intro s'
        (And.intro (RedStar.single hs')
          (And.intro (RedStar.single (PStep.liftNat s' hty)) (pretermEquiv_refl s'))))
  | liftNat _ _ => exact joinModEquiv_of_equiv (pretermEquiv_refl s)
  | liftArr _ hty2 =>
      exact False.elim (tyConv_tconst_tarr_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))
  | liftForall _ hty2 =>
      exact False.elim (tyConv_tconst_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))

/-- Helper: local confluence peak with `liftArr` on the left. -/
theorem pstep_wcr_liftArr {ty sigma tau : ITy} {s u2 : IPreterm}
    (hty : TyBetaStar interpSig ty (.tarr sigma tau)) (h2 : PStep (mkLift ty s) u2) :
    JoinModEquiv (.lam sigma (mkLift tau (tmShift s))) u2 := by
  cases h2 with
  | appL hl => exact False.elim (pstep_tapp_const_false hl)
  | appR hs' =>
      rename_i s'
      let w := Preterm.lam sigma (mkLift tau (tmShift s'))
      exact Exists.intro w (Exists.intro w
        (And.intro (RedStar.single (PStep.lam (PStep.appR (pstep_tmRename (fun x => x + 1) hs'))))
          (And.intro (RedStar.single (PStep.liftArr s' hty)) (pretermEquiv_refl w))))
  | liftNat _ hty2 =>
      exact False.elim (tyConv_tconst_tarr_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | liftArr _ hty2 =>
      have hinj := tyConv_tarr_inj (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2))
      apply joinModEquiv_of_equiv
      exact PretermEquiv.lam hinj.1
        (PretermEquiv.app
          (PretermEquiv.tapp
            (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) hinj.2)
          (pretermEquiv_refl _))
  | liftForall _ hty2 =>
      exact False.elim (tyConv_tarr_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2)))

/-- Helper: local confluence peak with `liftForall` on the left. -/
theorem pstep_wcr_liftForall {ty sigma : ITy} {k : Kind} {s u2 : IPreterm}
    (hty : TyBetaStar interpSig ty (.tforall k sigma)) (h2 : PStep (mkLift ty s) u2) :
    JoinModEquiv (.tlam k (mkLift sigma (tmTyShift s))) u2 := by
  cases h2 with
  | appL hl => exact False.elim (pstep_tapp_const_false hl)
  | appR hs' =>
      rename_i s'
      let w := Preterm.tlam k (mkLift sigma (tmTyShift s'))
      exact Exists.intro w (Exists.intro w
        (And.intro (RedStar.single (PStep.tlam (PStep.appR (pstep_tmTyRename (fun x => x + 1) hs'))))
          (And.intro (RedStar.single (PStep.liftForall s' hty)) (pretermEquiv_refl w))))
  | liftNat _ hty2 =>
      exact False.elim (tyConv_tconst_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | liftArr _ hty2 =>
      exact False.elim (tyConv_tarr_tforall_false
        (Conv.trans (Conv.of_redStar_symm hty2) (Conv.of_redStar hty)))
  | liftForall _ hty2 =>
      have hinj := tyConv_tforall_inj (Conv.trans (Conv.of_redStar_symm hty) (Conv.of_redStar hty2))
      cases hinj.1
      apply joinModEquiv_of_equiv
      exact PretermEquiv.tlam
        (PretermEquiv.app
          (PretermEquiv.tapp
            (@PretermEquiv.const interpSig interpTermSig InterpSym.lift) hinj.2)
          (pretermEquiv_refl _))

/-- Local confluence modulo `PretermEquiv` for `PStep` (all critical pairs of Rules 1-13). -/
theorem pstep_wcr_mod_equiv {t u1 u2 : IPreterm} (h1 : PStep t u1) (h2 : PStep t u2) :
    JoinModEquiv u1 u2 := by
  induction h1 generalizing u2 with
  | lam _ ih =>
      cases h2 with
      | lam hb2 => exact joinModEquiv_lam (ih hb2)
  | tlam _ ih =>
      cases h2 with
      | tlam hb2 => exact joinModEquiv_tlam (ih hb2)
  | appR hs1 ih =>
      cases h2 with
      | appR hs2 => exact joinModEquiv_appR (ih hs2)
      | appL hl2 =>
          exact Exists.intro (.app _ _) (Exists.intro (.app _ _)
            (And.intro (RedStar.single (PStep.appL hl2))
              (And.intro (RedStar.single (PStep.appR hs1)) (pretermEquiv_refl _))))
      | betaTm ty s _ =>
          exact Exists.intro (tmSubst1 s _) (Exists.intro (tmSubst1 s _)
            (And.intro (RedStar.single (PStep.betaTm ty s _))
              (And.intro (pstepStar_tmSubst1_arg hs1) (pretermEquiv_refl _))))
      | binOpNat op n m hty =>
          exact joinModEquiv_symm (pstep_wcr_binOpNat hty (PStep.appR hs1))
      | binOpArr op s v hty =>
          exact joinModEquiv_symm (pstep_wcr_binOpArr hty (PStep.appR hs1))
      | binOpForall op s v hty =>
          exact joinModEquiv_symm (pstep_wcr_binOpForall hty (PStep.appR hs1))
      | flattenNat s hty =>
          exact joinModEquiv_symm (pstep_wcr_flattenNat hty (PStep.appR hs1))
      | flattenArr s hty =>
          exact joinModEquiv_symm (pstep_wcr_flattenArr hty (PStep.appR hs1))
      | flattenForall s hty =>
          exact joinModEquiv_symm (pstep_wcr_flattenForall hty (PStep.appR hs1))
      | liftNat s hty =>
          exact joinModEquiv_symm (pstep_wcr_liftNat hty (PStep.appR hs1))
      | liftArr s hty =>
          exact joinModEquiv_symm (pstep_wcr_liftArr hty (PStep.appR hs1))
      | liftForall s hty =>
          exact joinModEquiv_symm (pstep_wcr_liftForall hty (PStep.appR hs1))
  | @appL s0 t0 u0 hl1 ih =>
      cases h2 with
      | appR hr2 =>
          exact Exists.intro (.app _ _) (Exists.intro (.app _ _)
            (And.intro (RedStar.single (PStep.appR hr2))
              (And.intro (RedStar.single (PStep.appL hl1)) (pretermEquiv_refl _))))
      | appL hl2 => exact joinModEquiv_appL (ih hl2)
      | betaTm ty s =>
          cases hl1 with
          | lam hs' =>
              exact Exists.intro (tmSubst1 _ u0) (Exists.intro (tmSubst1 _ u0)
                (And.intro (RedStar.single (PStep.betaTm ty _ u0))
                  (And.intro (RedStar.single (pstep_tmSubst1 hs')) (pretermEquiv_refl _))))
      | binOpNat op n m hty =>
          exact joinModEquiv_symm (pstep_wcr_binOpNat hty (PStep.appL hl1))
      | binOpArr op s v hty =>
          exact joinModEquiv_symm (pstep_wcr_binOpArr hty (PStep.appL hl1))
      | binOpForall op s v hty =>
          exact joinModEquiv_symm (pstep_wcr_binOpForall hty (PStep.appL hl1))
      | flattenNat s hty =>
          exact joinModEquiv_symm (pstep_wcr_flattenNat hty (PStep.appL hl1))
      | flattenArr s hty =>
          exact joinModEquiv_symm (pstep_wcr_flattenArr hty (PStep.appL hl1))
      | flattenForall s hty =>
          exact joinModEquiv_symm (pstep_wcr_flattenForall hty (PStep.appL hl1))
      | liftNat s hty =>
          exact joinModEquiv_symm (pstep_wcr_liftNat hty (PStep.appL hl1))
      | liftArr s hty =>
          exact joinModEquiv_symm (pstep_wcr_liftArr hty (PStep.appL hl1))
      | liftForall s hty =>
          exact joinModEquiv_symm (pstep_wcr_liftForall hty (PStep.appL hl1))
  | @tappL s0 t0 ty0 hl1 ih =>
      cases h2 with
      | tappL hl2 => exact joinModEquiv_tappL (ih hl2)
      | betaTy k s =>
          cases hl1 with
          | tlam hs' =>
              exact Exists.intro (tmTySubst1 _ ty0) (Exists.intro (tmTySubst1 _ ty0)
                (And.intro (RedStar.single (PStep.betaTy k _ ty0))
                  (And.intro (RedStar.single (pstep_tmTySubst1 hs')) (pretermEquiv_refl _))))
  | betaTm ty s v =>
      cases h2 with
      | betaTm _ _ _ => exact joinModEquiv_of_equiv (pretermEquiv_refl _)
      | appL hl2 =>
          cases hl2 with
          | lam hs' =>
              exact Exists.intro (tmSubst1 _ v) (Exists.intro (tmSubst1 _ v)
                (And.intro (RedStar.single (pstep_tmSubst1 hs'))
                  (And.intro (RedStar.single (PStep.betaTm ty _ v)) (pretermEquiv_refl _))))
      | appR hr2 =>
          exact Exists.intro (tmSubst1 s _) (Exists.intro (tmSubst1 s _)
            (And.intro (pstepStar_tmSubst1_arg hr2)
              (And.intro (RedStar.single (PStep.betaTm ty s _)) (pretermEquiv_refl _))))
  | betaTy k s ty =>
      cases h2 with
      | betaTy _ _ _ => exact joinModEquiv_of_equiv (pretermEquiv_refl _)
      | tappL hl2 =>
          cases hl2 with
          | tlam hs' =>
              exact Exists.intro (tmTySubst1 _ ty) (Exists.intro (tmTySubst1 _ ty)
                (And.intro (RedStar.single (pstep_tmTySubst1 hs'))
                  (And.intro (RedStar.single (PStep.betaTy k _ ty)) (pretermEquiv_refl _))))
  | binOpNat _ _ _ hty => exact pstep_wcr_binOpNat hty h2
  | binOpArr _ _ _ hty => exact pstep_wcr_binOpArr hty h2
  | binOpForall _ _ _ hty => exact pstep_wcr_binOpForall hty h2
  | flattenNat _ hty => exact pstep_wcr_flattenNat hty h2
  | flattenArr _ hty => exact pstep_wcr_flattenArr hty h2
  | flattenForall _ hty => exact pstep_wcr_flattenForall hty h2
  | liftNat _ hty => exact pstep_wcr_liftNat hty h2
  | liftArr _ hty => exact pstep_wcr_liftArr hty h2
  | liftForall _ hty => exact pstep_wcr_liftForall hty h2

/-- **Local Confluence (`WCR`) of `IStep` (Czajka & Kop 2019, Section 4.1, Lemma 4.5 proof):**
The interpretation reduction relation `~>` on `ITerm` is locally confluent (`Huet80.WCR`). -/
theorem istep_wcr : WCR IStep := by
  intro x
  induction x using Quotient.ind with
  | _ s =>
      intro y z hy hz
      cases istep_mk_iff.mp hy with
      | intro s1 hs1 =>
          cases istep_mk_iff.mp hz with
          | intro s2 hs2 =>
              cases pstep_wcr_mod_equiv hs1.1 hs2.1 with
              | intro w1 hw1 =>
                  cases hw1 with
                  | intro w2 hw2 =>
                      have hweq : FTerm.mk w1 = FTerm.mk w2 := fterm_mk_eq_iff.mpr hw2.2.2
                      refine Exists.intro (FTerm.mk w1) (And.intro ?_ ?_)
                      . rw [hs1.2]
                        exact istepStar_of_pstepStar hw2.1
                      . rw [hs2.2, hweq]
                        exact istepStar_of_pstepStar hw2.2.1

/-- **Newman's Lemma Integration (Huet 1980, Lemma 2.4 -> Czajka & Kop 2019, Lemma 4.5):**
Localized Newman induction on `ISN x`: any strongly normalizing interpretation term `x` has
confluent reduction out of `x`. -/
theorem istep_confluent_at_sn {x : ITerm} (hsn : ISN x) :
    forall y z, IStepStar x y -> IStepStar x z -> Joinable IStep y z := by
  induction hsn with
  | intro a _ ih =>
      intro y z hay haz
      cases hay.cases_head with
      | inl heq =>
          subst heq
          exact Exists.intro z (And.intro haz (RedStar.refl z))
      | inr hex1 =>
          cases hex1 with
          | intro y1 hy1 =>
              cases haz.cases_head with
              | inl heq =>
                  subst heq
                  exact Exists.intro y (And.intro (RedStar.refl y) (RedStar.head hy1.1 hy1.2))
              | inr hex2 =>
                  cases hex2 with
                  | intro z1 hz1 =>
                      cases istep_wcr a y1 z1 hy1.1 hz1.1 with
                      | intro u hu =>
                          cases ih y1 hy1.1 y u hy1.2 hu.1 with
                          | intro v hv =>
                              have hz1v : IStepStar z1 v := RedStar.trans hu.2 hv.2
                              cases ih z1 hz1.1 v z hz1v hz1.2 with
                              | intro w hw =>
                                  exact Exists.intro w (And.intro (RedStar.trans hv.1 hw.1) hw.2)

/-- Carrier of well-typed interpretation terms `I` (terms typed in some context `(Delta, Gamma)`
with well-formed `Gamma`). -/
structure TypedITerm : Type where
  -- Underlying interpretation term in `ITerm`.
  val : ITerm
  -- Witness that `val` is well-typed in some well-formed context.
  typed : exists Delta Gamma tau,
    CtxWF interpSig Delta Gamma /\ FTerm.HasType interpSig interpTermSig Delta Gamma val tau

/-- Restriction of `IStep` to well-typed interpretation terms `TypedITerm`. -/
def TypedIStep : ARS TypedITerm :=
  fun x y => IStep x.val y.val

/-- Multi-step `IStepStar` lifts onto `TypedITerm` via Subject Reduction (Lemma 4.3). -/
theorem typedIStep_redStar_of_val {x : TypedITerm} {u : ITerm} (h : IStepStar x.val u) :
    exists y : TypedITerm, y.val = u /\ RedStar TypedIStep x y := by
  induction h with
  | refl => exact Exists.intro x (And.intro rfl (RedStar.refl x))
  | @tail _ z_val _ hstep ih =>
      cases ih with
      | intro y hy =>
          cases y.typed with
          | intro Delta hD =>
              cases hD with
              | intro Gamma hG =>
                  cases hG with
                  | intro tau hT =>
                      have hstep_y : IStep y.val z_val := by rw [hy.1]; exact hstep
                      have htyp_z := lemma4_3_istep_subject_reduction hT.2 hstep_y hT.1
                      let z : TypedITerm := TypedITerm.mk z_val
                        (Exists.intro Delta (Exists.intro Gamma (Exists.intro tau
                          (And.intro hT.1 htyp_z))))
                      exact Exists.intro z (And.intro rfl (RedStar.tail hy.2 hstep_y))

/-- Multi-step `RedStar TypedIStep` projects down to `IStepStar`. -/
theorem typedIStep_redStar_to_val {x y : TypedITerm} (h : RedStar TypedIStep x y) :
    IStepStar x.val y.val := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih hstep

/-- Local confluence (`WCR`) of `TypedIStep`, lifted from `istep_wcr` using Lemma 4.3. -/
theorem typedIStep_wcr : WCR TypedIStep := by
  intro x y z hxy hxz
  cases istep_wcr x.val y.val z.val hxy hxz with
  | intro w hw =>
      cases typedIStep_redStar_of_val (x := y) hw.1 with
      | intro wy hwy =>
          cases typedIStep_redStar_of_val (x := z) hw.2 with
          | intro wz hwz =>
              have heq : wy = wz := by
                cases wy
                cases wz
                have h1 := hwy.1
                have h2 := hwz.1
                simp only at h1 h2
                subst h1
                subst h2
                rfl
              subst heq
              exact Exists.intro wy (And.intro hwy.2 hwz.2)

/-- **Huet80 Newman's Lemma Connector for `TypedIStep`:** Given strong normalization (`Noetherian`)
of well-typed interpretation terms (discharged by Theorem 4.4 in Module 3), `TypedIStep` is
confluent (`Confluent`), convergent (`Convergent`), and admits unique normal forms via
`huet80_newman_lemma` and `convergent_normalForm_unique`. -/
theorem typedIStep_convergent_of_noetherian (hNoeth : Noetherian TypedIStep) :
    Convergent TypedIStep :=
  And.intro hNoeth (huet80_newman_lemma hNoeth typedIStep_wcr)

/-- Unique normal form existence on `TypedITerm` directly via `Huet80.convergent_normalForm_unique`. -/
theorem typedIStep_unique_normalForm_of_noetherian (hNoeth : Noetherian TypedIStep)
    (x : TypedITerm) :
    exists y : TypedITerm,
      HasNormalForm TypedIStep x y /\
      forall z : TypedITerm, HasNormalForm TypedIStep x z -> z = y :=
  convergent_normalForm_unique (typedIStep_convergent_of_noetherian hNoeth) x

/-- Existence and uniqueness of normal form `x_nf` for any strongly normalizing `x : ITerm`. -/
theorem istep_unique_normalForm_at_sn {x : ITerm} (hsn : ISN x) :
    exists y : ITerm, HasNormalForm IStep x y /\ forall z : ITerm, HasNormalForm IStep x z -> z = y := by
  have hex : exists y : ITerm, HasNormalForm IStep x y := by
    induction hsn with
    | intro a _ ih =>
        by_cases hred : exists b, IStep a b
        . cases hred with
          | intro b hab =>
              cases ih b hab with
              | intro y hy =>
                  exact Exists.intro y (And.intro (RedStar.head hab hy.1) hy.2)
        . refine Exists.intro a (And.intro (RedStar.refl a) ?_)
          intro b hab
          exact hred (Exists.intro b hab)
  cases hex with
  | intro y hy =>
      refine Exists.intro y (And.intro hy ?_)
      intro z hz
      have hj : Joinable IStep z y := istep_confluent_at_sn hsn z y hz.1 hy.1
      exact (IsNormalForm.joinable_iff_eq hz.2 hy.2).mp hj

end PNP.Czajka19ExtendedIRewritingCore
