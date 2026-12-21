/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Czajka19SystemFomegaBetaSNCore
import PNP.Czajka19ExtendedIRewritingCore
import PNP.Czajka19GirardCandidatesSNTheorem

/-!
# Polymorphic Higher-Order Termination - System F_omega and Interpretation SN Atlas (Czajka & Kop 2019)

Unified zero-Mathlib public atlas packaging the System F_omega, extended interpretation-term
rewriting, and Tait-Girard strong normalization formalization of Lukasz Czajka and Cynthia Kop,
*"Polymorphic Higher-Order Termination"* (*FSCD 2019*, LIPIcs Vol. 131, Art. 12, pp. 12:1-12:18,
`doi:10.4230/LIPIcs.FSCD.2019.12`; extended version `arXiv:1904.09859`, Section 2, Section 4.1,
Example 5.9, and Appendix A.1), built strictly over `PNP.Huet80AbstractRewritingCore` and the
three companion modules:

1. **`PNP.Czajka19SystemFomegaBetaSNCore` (Module 1):**
   - Kinds `Kind`, type constructor signatures `TySig`, de Bruijn type constructors `TyCon S`,
     canonical kind inhabitants `chi S k`, kinding `HasKind`, Takahashi parallel-reduction
     confluence `tyBeta_confluent`, Tait-style strong normalization `tyBeta_sn`, convergent
     well-kinded type reduction `wkTyBeta_convergent`, canonical normalizer `nfBeta`, and
     System F_omega preterms `Preterm S F` with typing `HasType`.
2. **`PNP.Czajka19ExtendedIRewritingCore` (Module 2):**
   - Term equivalence modulo type beta-conversion `PretermEquiv`, quotient terms `FTerm`,
     **Lemma 2.4** (`lemma2_4_hasType_pretermEquiv`), **Lemma 2.6** (`lemma2_6_tmSubst`,
     `lemma2_6_tmTySubst`), **Lemma 2.7** (`lemma2_7_generation`), interpretation terms `ITerm`
     (Definition 4.1), **Lemma 4.11** (`lemma4_11_closed_nf_interpType`), reduction `IStep`
     (Definition 4.2), **Lemma 4.3** (`lemma4_3_istep_subject_reduction`), local confluence
     `istep_wcr` / `typedIStep_wcr`, and `Huet80` Newman connectors.
3. **`PNP.Czajka19GirardCandidatesSNTheorem` (Module 3):**
   - Kind-indexed impredicative `Type 0 -> Prop` Girard candidates `CandCarrier` / `IsCand` /
     `interpTy`, **Appendix A.1** (`Lemmas A.1-A.16`, including explicit **Lemma A.7**
     `lemmaA_7_chi_isCand`), **Theorem 4.4** (`theorem4_4_sn`, `theorem4_4_isn`,
     `theorem4_4_typedIStep_noetherian`), **Lemma 4.5** (`lemma4_5_typedIStep_convergent`,
     `lemma4_5_unique_normalForm`, `lemma4_5_closed_normalForm`), **Lemma 4.6**
     (`lemma4_6_final_nat_is_numeral`), **Example 4.7** (`example4_7_reduction`,
     `example4_7_normalForm`), and **Negative Control Example 5.9**
     (`example5_9_nonSafe_foldl_nonmonotonic`).

## Contents

1. **Section 1 (System F_omega Type Metatheory Bridge):** `czajka19_tyBeta_summary` and
   `czajka19_closed_interpType_reduces_canonical`.
2. **Section 2 (Quotient Terms, Subject Reduction, and Local Confluence Bridge):**
   `czajka19_rewriting_metatheory`.
3. **Section 3 (Girard Candidates, Ground Numeral Evaluation, and Controls):**
   `iterm_natLit_inj`, `czajka19_closed_nat_evaluates_to_unique_numeral`, and
   `czajka19_example5_9_collapse_control`.
4. **Section 4 (Unified Master Atlas):** `Czajka19BatchAAtlas` and zero-assumption master
   theorem `czajka19_batchA_atlas`.
-/

set_option autoImplicit false

namespace PNP.PolymorphicHOTermSNCzajka19Atlas

open PNP.Huet80AbstractRewritingCore
open PNP.Czajka19SystemFomegaBetaSNCore
open PNP.Czajka19ExtendedIRewritingCore
open PNP.Czajka19GirardCandidatesSNTheorem

/-! ## Section 1: System F_omega Type Metatheory Bridge (Module 1) -/

/-- Summary of System F_omega type-level metatheory for any signature `S`: confluence,
Church-Rosser, strong normalization of well-kinded type constructors, convergence of
`WKTiBeta S`, and closed normal-form inhabitation of every kind by `chi S k`. -/
theorem czajka19_tyBeta_summary (S : TySig) :
    Confluent (TyBeta S) /\
    CR (TyBeta S) /\
    Convergent (WKTiBeta S) /\
    (forall (Delta : List Kind) (t : TyCon S) (k : Kind), HasKind S Delta t k -> TySN t) /\
    (forall (k : Kind),
      HasKind S [] (chi S k) k /\ IsClosedTy (chi S k) /\ IsNormalForm (TyBeta S) (chi S k)) :=
  And.intro tyBeta_confluent
    (And.intro tyBeta_cr
    (And.intro (wkTyBeta_convergent S)
    (And.intro (fun _ _ _ hk => tyBeta_sn hk)
      (fun k => And.intro (hasKind_chi k [])
        (And.intro (isClosedTy_chi k) (chi_isNormalForm k))))))

/-- Every closed interpretation type `tau : *` beta-reduces to a beta-normal form that is
either `nat`, an arrow type `a -> b`, or a universal type `forall k. b` (combining `nfBeta`
and Lemma 4.11). -/
theorem czajka19_closed_interpType_reduces_canonical {tau : ITy}
    (hk : HasKind interpSig [] tau .star) :
    exists tau',
      TyBetaStar interpSig tau tau' /\
      IsNormalForm (TyBeta interpSig) tau' /\
      HasKind interpSig [] tau' .star /\
      (tau' = ITy.nat \/ (exists a b, tau' = .tarr a b) \/ (exists k b, tau' = .tforall k b)) :=
  Exists.intro (nfBeta tau hk)
    (And.intro (nfBeta_redStar tau hk)
    (And.intro (nfBeta_isNormalForm tau hk)
    (And.intro (nfBeta_hasKind tau hk)
      (lemma4_11_closed_nf_interpType (nfBeta_hasKind tau hk) (nfBeta_isNormalForm tau hk)))))

/-! ## Section 2: Extended Interpretation Terms, Subject Reduction, and WCR Bridge (Module 2) -/

/-- Bundled rewriting metatheory of interpretation terms `I`: subject reduction for both `PStep`
and `IStep`, preservation of closedness, local confluence (`WCR`) on `ITerm` and `TypedITerm`,
and exact `PSN <-> ISN` strong-normalization equivalence. -/
theorem czajka19_rewriting_metatheory :
    (forall (Delta : List Kind) (Gamma : List ITy) (t t' : IPreterm) (tau : ITy),
      HasType interpSig interpTermSig Delta Gamma t tau ->
      PStep t t' -> CtxWF interpSig Delta Gamma ->
      HasType interpSig interpTermSig Delta Gamma t' tau) /\
    (forall (Delta : List Kind) (Gamma : List ITy) (x y : ITerm) (tau : ITy),
      FTerm.HasType interpSig interpTermSig Delta Gamma x tau ->
      IStep x y -> CtxWF interpSig Delta Gamma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma y tau) /\
    WCR IStep /\
    WCR TypedIStep /\
    (forall t : IPreterm, PSN t <-> ISN (FTerm.mk t)) :=
  And.intro (fun _ _ _ _ _ ht hs hwf => lemma4_3_pstep_subject_reduction ht hs hwf)
    (And.intro (fun _ _ _ _ _ hx hs hwf => lemma4_3_istep_subject_reduction hx hs hwf)
    (And.intro istep_wcr
    (And.intro typedIStep_wcr
      (fun _ => psn_iff_isn))))

/-! ## Section 3: Ground Numeral Evaluation, Worked Examples, and Negative Control (Module 3) -/

/-- Injectivity of quotient numeral literals `ITerm.natLit` on `Nat`. -/
theorem iterm_natLit_inj {m n : Nat} (h : ITerm.natLit m = ITerm.natLit n) : m = n := by
  have heq : PretermEquiv interpSig interpTermSig (mkNat m) (mkNat n) := fterm_mk_eq_iff.mp h
  cases heq
  rfl

/-- **Ground Numeral Evaluation Theorem (Theorems 4.4 + Lemmas 4.5-4.6):** Every closed
interpretation term `x` of type `nat` reduces under `IStepStar` to a unique natural number
literal `ITerm.natLit n`, and any `IStep`-normal form of `x` equals `ITerm.natLit n`. -/
theorem czajka19_closed_nat_evaluates_to_unique_numeral {x : ITerm}
    (hx : IsClosedITerm x ITy.nat) :
    exists n : Nat,
      HasNormalForm IStep x (ITerm.natLit n) /\
      (forall z : ITerm, HasNormalForm IStep x z -> z = ITerm.natLit n) /\
      (forall m : Nat, IStepStar x (ITerm.natLit m) -> m = n) := by
  cases lemma4_5_closed_normalForm hx with
  | intro y hy =>
      cases lemma4_6_final_nat_is_numeral (And.intro hy.2.1 hy.1.2) with
      | intro n hn =>
          subst hn
          refine Exists.intro n (And.intro hy.1 (And.intro hy.2.2 ?_))
          intro m hm
          have hnf_m : HasNormalForm IStep x (ITerm.natLit m) :=
            And.intro hm (fun _ hstep => istep_natLit_false hstep)
          exact iterm_natLit_inj (hy.2.2 (ITerm.natLit m) hnf_m)

/-- **Non-Safe `foldl` Collapse Control (Example 5.9):** While `ex59_constStep 1` and
`ex59_constStep 0` are closed well-typed polymorphic step functions whose unique normal forms
on every input satisfy `1 > 0`, applying the non-safe `ex59_foldl` to `nil` yields the exact
same unique numeral normal form `ITerm.natLit (m + 1)` for both functions. -/
theorem czajka19_example5_9_collapse_control (m : Nat) :
    IsClosedITerm ex59_nil ex59_listTy /\
    IsClosedITerm ex59_foldl ex59_foldlTy /\
    IsClosedITerm (ex59_constStep 1) (tySubst1 ex59_stepTy ITy.nat) /\
    IsClosedITerm (ex59_constStep 0) (tySubst1 ex59_stepTy ITy.nat) /\
    (forall a x y,
      HasNormalForm IStep (FTerm.app (FTerm.app (FTerm.tapp (ex59_constStep 1) a) x) y)
        (ITerm.natLit 1) /\
      HasNormalForm IStep (FTerm.app (FTerm.app (FTerm.tapp (ex59_constStep 0) a) x) y)
        (ITerm.natLit 0)) /\
    (forall z1 z2 : ITerm,
      HasNormalForm IStep
        (FTerm.app (FTerm.app (FTerm.app (FTerm.tapp ex59_foldl ITy.nat) (ex59_constStep 1))
          (ITerm.natLit m)) ex59_nil) z1 ->
      HasNormalForm IStep
        (FTerm.app (FTerm.app (FTerm.app (FTerm.tapp ex59_foldl ITy.nat) (ex59_constStep 0))
          (ITerm.natLit m)) ex59_nil) z2 ->
      z1 = ITerm.natLit (m + 1) /\ z2 = ITerm.natLit (m + 1) /\ z1 = z2) := by
  have hex := example5_9_nonSafe_foldl_nonmonotonic m
  have hcl_app : forall c : Nat,
      IsClosedITerm
        (FTerm.app (FTerm.app (FTerm.app (FTerm.tapp ex59_foldl ITy.nat) (ex59_constStep c))
          (ITerm.natLit m)) ex59_nil) ITy.nat := by
    intro c
    have hk_nat : HasKind interpSig [] ITy.nat .star :=
      HasKind.tconst (S := interpSig) InterpTySym.nat
    have hf1 : IsClosedITerm (FTerm.tapp ex59_foldl ITy.nat)
        (.tarr (tySubst1 ex59_stepTy ITy.nat) (.tarr ITy.nat (.tarr ex59_listTy ITy.nat))) :=
      fterm_hasType_tapp (Exists.intro ex59_foldlP (And.intro rfl ex59_foldlP_hasType)) hk_nat
    have hf2 := fterm_hasType_app hf1
      (Exists.intro (ex59_constStepP c) (And.intro rfl (ex59_constStepP_hasType c)))
    have hf3 := fterm_hasType_app hf2 (isClosedITerm_natLit m)
    exact fterm_hasType_app hf3 (Exists.intro ex59_nilP (And.intro rfl ex59_nilP_hasType))
  refine And.intro (Exists.intro ex59_nilP (And.intro rfl ex59_nilP_hasType))
    (And.intro (Exists.intro ex59_foldlP (And.intro rfl ex59_foldlP_hasType))
    (And.intro (Exists.intro (ex59_constStepP 1) (And.intro rfl (ex59_constStepP_hasType 1)))
    (And.intro (Exists.intro (ex59_constStepP 0) (And.intro rfl (ex59_constStepP_hasType 0)))
    (And.intro hex.1 ?_))))
  intro z1 z2 hz1 hz2
  have h1 : z1 = ITerm.natLit (m + 1) := by
    cases lemma4_5_closed_normalForm (hcl_app 1) with
    | intro y hy =>
        have hy1 : y = ITerm.natLit (m + 1) := (hy.2.2 _ hex.2.1).symm
        rw [hy.2.2 z1 hz1, hy1]
  have h2 : z2 = ITerm.natLit (m + 1) := by
    cases lemma4_5_closed_normalForm (hcl_app 0) with
    | intro y hy =>
        have hy2 : y = ITerm.natLit (m + 1) := (hy.2.2 _ hex.2.2).symm
        rw [hy.2.2 z2 hz2, hy2]
  exact And.intro h1 (And.intro h2 (h1.trans h2.symm))

/-! ## Section 4: Unified Batch A Public Atlas -/

/-- Unified public atlas bundling all flagship theorems of Czajka & Kop (2019) Batch A:
System F_omega type confluence and beta-SN (M1), extended interpretation-term rewriting,
Lemmas 2.4-2.7, Lemma 4.3, Lemma 4.11, and local confluence (M2), and Tait-Girard candidates
Appendix A.1, Theorem 4.4, Lemmas 4.5-4.6, Example 4.7, and Example 5.9 (M3). -/
structure Czajka19BatchAAtlas : Prop where
  -- Module 1: type beta-reduction is confluent on every signature `S`.
  tyBeta_confluent_all : forall S : TySig, Confluent (TyBeta S)
  -- Module 1: every well-kinded type constructor is strongly normalizing under `TyBeta`.
  tyBeta_sn_all :
    forall (S : TySig) (Delta : List Kind) (t : TyCon S) (k : Kind),
      HasKind S Delta t k -> TySN t
  -- Module 1: well-kinded type beta-reduction is convergent on every signature `S`.
  wkTyBeta_convergent_all : forall S : TySig, Convergent (WKTiBeta S)
  -- Module 2 (Lemma 2.4): typing is invariant under preterm equivalence modulo type beta-conversion.
  lemma2_4_equiv :
    forall (S : TySig) (F : TermSig S) (Delta : List Kind) (Gamma : List (TyCon S))
      (s t : Preterm S F) (tau : TyCon S),
      HasType S F Delta Gamma s tau -> PretermEquiv S F s t ->
      WellKindedPreterm S F Delta t -> CtxWF S Delta Gamma ->
      HasType S F Delta Gamma t tau
  -- Module 2 (Lemma 2.6): parallel term and type substitution preserve typing.
  lemma2_6_subst :
    (forall (S : TySig) (F : TermSig S) (Delta : List Kind) (Gamma Gamma' : List (TyCon S))
      (gamma : Nat -> Preterm S F) (t : Preterm S F) (tau : TyCon S),
      HasType S F Delta Gamma t tau ->
      (forall i ty, ctxGet Gamma i = some ty -> HasType S F Delta Gamma' (gamma i) ty) ->
      HasType S F Delta Gamma' (tmSubst gamma t) tau) /\
    (forall (S : TySig) (F : TermSig S) (Delta Delta' : List Kind) (Gamma : List (TyCon S))
      (sigma : Nat -> TyCon S) (t : Preterm S F) (tau : TyCon S),
      HasType S F Delta Gamma t tau ->
      (forall i k, ctxGet Delta i = some k -> HasKind S Delta' (sigma i) k) ->
      HasType S F Delta' (Gamma.map (tySubst sigma)) (tmTySubst sigma t) (tySubst sigma tau))
  -- Module 2 (Lemma 2.7): generation lemma eliminating unused free type variables via `chi_kappa`.
  lemma2_7_gen :
    forall (S : TySig) (F : TermSig S) (Delta : List Kind) (Gamma : List (TyCon S))
      (t : Preterm S F) (sigma : TyCon S),
      HasType S F Delta Gamma t sigma ->
      exists sigma', TyConv S sigma' sigma /\
        (forall i, hasFreeTyVar i sigma' = true ->
          hasFreeTyVarTm i t = true \/ hasFreeTyVarCtx i Gamma = true)
  -- Module 2 (Lemma 4.11): closed beta-normal interpretation types are `nat`, arrow, or universal.
  lemma4_11_closed_nf :
    forall tau : ITy, HasKind interpSig [] tau .star -> IsNormalForm (TyBeta interpSig) tau ->
      tau = ITy.nat \/ (exists a b, tau = .tarr a b) \/ (exists k b, tau = .tforall k b)
  -- Module 2 (Lemma 4.3): subject reduction holds for quotient reduction `IStep`.
  lemma4_3_sr :
    forall (Delta : List Kind) (Gamma : List ITy) (x y : ITerm) (tau : ITy),
      FTerm.HasType interpSig interpTermSig Delta Gamma x tau ->
      IStep x y -> CtxWF interpSig Delta Gamma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma y tau
  -- Module 2: local confluence (`WCR`) holds for `IStep` and `TypedIStep`.
  wcr_both : WCR IStep /\ WCR TypedIStep
  -- Module 3 (Lemma A.7): interpreted canonical inhabitants `chi_kappa` lie in `C_{chi_kappa}`.
  lemmaA_7_chi :
    forall (k : Kind) (Delta : List Kind) (omega : Nat -> ITy)
      (xi : (i : Nat) -> CandCarrier (listGetKind Delta i)),
      IsCand k (chi interpSig k) (interpTy Delta (chi interpSig k) k omega xi)
  -- Module 3 (Lemma A.9): every well-kinded type constructor interprets to a valid Girard candidate.
  lemmaA_9_cand :
    forall (Delta : List Kind) (sigma : ITy) (k : Kind)
      (omega : Nat -> ITy) (xi : (i : Nat) -> CandCarrier (listGetKind Delta i)),
      HasKind interpSig Delta sigma k -> ClosedTyEnv Delta omega -> IsCandEnv Delta omega xi ->
      IsCand k (tySubst omega sigma) (interpTy Delta sigma k omega xi)
  -- Module 3 (Lemma A.16): fundamental theorem of Girard candidates for all well-typed preterms.
  lemmaA_16_fund :
    forall (Delta : List Kind) (Gamma : List ITy) (t : IPreterm) (sigma : ITy)
      (omega : Nat -> ITy) (xi : (i : Nat) -> CandCarrier (listGetKind Delta i))
      (gamma : Nat -> IPreterm),
      HasType interpSig interpTermSig Delta Gamma t sigma ->
      CtxWF interpSig Delta Gamma ->
      ClosedTyEnv Delta omega -> IsCandEnv Delta omega xi ->
      (forall i ty, ctxGet Gamma i = some ty ->
        HasType interpSig interpTermSig [] [] (gamma i) (tySubst omega ty)) ->
      (forall i ty, ctxGet Gamma i = some ty ->
        interpTy Delta ty .star omega xi (FTerm.mk (gamma i))) ->
      interpTy Delta sigma .star omega xi (FTerm.mk (tmSubst gamma (tmTySubst omega t)))
  -- Module 3 (Theorem 4.4): well-typed interpretation term reduction `TypedIStep` is Noetherian.
  theorem4_4_noetherian : Noetherian TypedIStep
  -- Module 3 (Theorem 4.4, term form): every well-typed `ITerm` is strongly normalizing.
  theorem4_4_all_isn :
    forall (Delta : List Kind) (Gamma : List ITy) (x : ITerm) (sigma : ITy),
      FTerm.HasType interpSig interpTermSig Delta Gamma x sigma ->
      CtxWF interpSig Delta Gamma -> ISN x
  -- Module 3 (Lemma 4.5): `TypedIStep` is convergent with unique normal forms via Newman's lemma.
  lemma4_5_convergent_un :
    Convergent TypedIStep /\
    (forall x : TypedITerm,
      exists y : TypedITerm,
        HasNormalForm TypedIStep x y /\
        forall z : TypedITerm, HasNormalForm TypedIStep x z -> z = y)
  -- Module 3 (Lemma 4.6): every closed `nat` term evaluates to a unique natural number literal.
  lemma4_6_ground_numerals :
    (forall x : ITerm, IsFinalITerm x ITy.nat -> exists n : Nat, x = ITerm.natLit n) /\
    (forall x : ITerm, IsClosedITerm x ITy.nat ->
      exists n : Nat,
        HasNormalForm IStep x (ITerm.natLit n) /\
        (forall z : ITerm, HasNormalForm IStep x z -> z = ITerm.natLit n) /\
        (forall m : Nat, IStepStar x (ITerm.natLit m) -> m = n))
  -- Module 3 (Example 4.7): worked 5-step arrow reduction and variable normal form.
  example4_7_witness :
    (forall s t : ITerm,
      IStepStar
        (FTerm.app (ITerm.binOp .plus (.tarr ITy.nat ITy.nat) s
          (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1))) t)
        (ITerm.binOp .plus ITy.nat (FTerm.app s t) (ITerm.natLit 1))) /\
    (forall i j : Nat,
      IsNormalForm IStep
        (ITerm.binOp .plus ITy.nat (FTerm.app (FTerm.var i) (FTerm.var j)) (ITerm.natLit 1)))
  -- Module 3 (Example 5.9 negative control): non-safe `foldl` breaks strict monotonicity.
  example5_9_negative_control :
    forall m : Nat,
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
        (ITerm.natLit (m + 1))

/-- **Master Theorem (`Czajka & Kop 2019` Batch A Atlas):** Zero-assumption proof assembling all
System F_omega, extended interpretation rewriting, Tait-Girard strong normalization, Newman
convergence, ground numeral, worked example, and negative-control results across Modules 1-3. -/
theorem czajka19_batchA_atlas : Czajka19BatchAAtlas where
  tyBeta_confluent_all := fun _ => tyBeta_confluent
  tyBeta_sn_all := fun _ _ _ _ hk => tyBeta_sn hk
  wkTyBeta_convergent_all := wkTyBeta_convergent
  lemma2_4_equiv := fun _ _ _ _ _ _ _ hs heq hwk hwf =>
    lemma2_4_hasType_pretermEquiv hs heq hwk hwf
  lemma2_6_subst :=
    And.intro (fun _ _ _ _ _ _ _ _ ht hg => lemma2_6_tmSubst ht hg)
      (fun _ _ _ _ _ _ _ _ ht hs => lemma2_6_tmTySubst ht hs)
  lemma2_7_gen := fun _ _ _ _ _ _ ht => by
    cases lemma2_7_generation ht with
    | intro sigma' hs => exact Exists.intro sigma' (And.intro hs.1 hs.2.1)
  lemma4_11_closed_nf := fun _ hk hnf => lemma4_11_closed_nf_interpType hk hnf
  lemma4_3_sr := fun _ _ _ _ _ hx hstep hwf => lemma4_3_istep_subject_reduction hx hstep hwf
  wcr_both := And.intro istep_wcr typedIStep_wcr
  lemmaA_7_chi := lemmaA_7_chi_isCand
  lemmaA_9_cand := fun _ _ _ _ _ hk ho hx => lemmaA_9_interpTy_isCand hk ho hx
  lemmaA_16_fund := fun _ _ _ _ _ _ _ ht hwf ho hx hgt hg =>
    lemmaA_16_fundamental ht hwf ho hx hgt hg
  theorem4_4_noetherian := theorem4_4_typedIStep_noetherian
  theorem4_4_all_isn := fun _ _ _ _ hx hwf => theorem4_4_isn hx hwf
  lemma4_5_convergent_un :=
    And.intro lemma4_5_typedIStep_convergent lemma4_5_unique_normalForm
  lemma4_6_ground_numerals :=
    And.intro (fun _ hf => lemma4_6_final_nat_is_numeral hf)
      (fun _ hx => czajka19_closed_nat_evaluates_to_unique_numeral hx)
  example4_7_witness := And.intro example4_7_reduction example4_7_normalForm
  example5_9_negative_control := example5_9_nonSafe_foldl_nonmonotonic

end PNP.PolymorphicHOTermSNCzajka19Atlas
