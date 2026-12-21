/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Czajka19SystemFomegaBetaSNCore
import PNP.Czajka19ExtendedIRewritingCore
import PNP.Czajka19GirardCandidatesSNTheorem
import PNP.PolymorphicHOTermSNCzajka19Atlas

/-!
# Czajka & Kop (2019) Comparison Candidates and Ordering Pair Core

This module formalizes the coinductive and ground-observation ordering pair `(>=, >, approx)` on
extended System F_omega interpretation terms `I`, its ordering-pair and monotonicity properties,
and the complete higher-kinded comparison-candidates weak-monotonicity proof of Lukasz Czajka and
Cynthia Kop, *"Polymorphic Higher-Order Termination"* (*FSCD 2019*, LIPIcs Vol. 131, Art. 12,
pp. 12:1-12:18, `doi:10.4230/LIPIcs.FSCD.2019.12`; extended version `arXiv:1904.09859`, Section 4.2,
Section 4.3, and Appendix A.2), built strictly over `PNP.Huet80AbstractRewritingCore` and the
System F_omega / Girard-candidates foundation with zero Mathlib imports.

## Contents

1. **Section 1 (Coinductive Ordering Pair, Ground-Observation Spines, and Closures):**
   - Quotient parallel substitution lifts `FTerm.tySubst` and `FTerm.substP`, closed ground numeral
     comparison `natRel`, exact coinductive greatest fixed point `ClosedCoind` (Definition 4.8),
     beta-conversion-invariant `ClosedOrd` / `ClosedIGe` / `ClosedIGt` / `ClosedIEq`, elimination
     spines `FinalElim` / `ClosedElim`, **Lemma 4.10** (`lemma4_10_closed_finalElim_iff`,
     `lemma4_10_closed_closedElim_iff`, `lemma4_10_closed_ground_obs_iff`,
     `lemma4_10_open_ground_obs_iff`), closures `IClosure` with canonical witness `defaultClosure`,
     and open ordering pair `IGe` / `IGt` / `IEq` (Definition 4.9).
2. **Section 2 (Ordering Pair Metatheory and Term-Operation Monotonicity, Lemmas 4.12-4.25):**
   - Connective-count measure `connSize` and canonical `chi`-substitution normalizer `substChi`
     proving `connSize (nfBeta (tySubst1 rho (chi interpSig k))) <= connSize rho`.
   - **Lemma 4.12** (`lemma4_12_closedIGt_wf`, `lemma4_12_igt_wellFounded`) using `lift 0` normal
     forms to witness nonemptiness of `I^f_{sigma1}` in the arrow case.
   - **Lemmas 4.13-4.18**, **Corollary 4.19**, **Example 4.20**, spine reduction laws
     `istepStar_applyIArgs_lift` / `istepStar_applyIArgs_binOp`, and **Lemmas 4.21-4.25**.
3. **Section 3 (Higher-Kinded Comparison Candidates and Weak Monotonicity, Appendix A.2):**
   - Kind-indexed strictly `Type 0` comparison candidate carriers `CCandCarrier`, zero-cast
     transport `castCCand`, candidate predicates `IsCCand` and extensional equivalence
     `CCandEquiv` (Definition A.17), **Lemma A.18**, candidate interpretation `cInterpTy`
     (Definition A.19), explicit `[[chi_k]] in C_{chi_k}` witness (`chiCCand_isCCand`,
     `lemmaA_20_chi_isCCand`), **Lemmas A.20-A.29**, **Corollary A.30**, **Lemma 4.26**
     (`lemma4_26_weak_monotonicity`), and **Corollary 4.27**.
-/

set_option autoImplicit false

namespace PNP.Czajka19ComparisonCandidatesCore

open PNP.Huet80AbstractRewritingCore
open PNP.Czajka19SystemFomegaBetaSNCore
open PNP.Czajka19ExtendedIRewritingCore
open PNP.Czajka19GirardCandidatesSNTheorem
open PNP.PolymorphicHOTermSNCzajka19Atlas

/-! ## Section 1: Coinductive Ordering Pair, Ground-Observation Spines, and Closures -/

/-- Choice-free quotient lift of parallel type substitution `tmTySubst` onto `FTerm S F`. -/
def FTerm.tySubst {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S) :
    FTerm S F -> FTerm S F :=
  Quotient.lift (fun t => FTerm.mk (tmTySubst sigma t))
    (fun _ _ h => Quotient.sound (pretermEquiv_tmTySubst h (fun _ => Conv.refl _)))

/-- Choice-free quotient lift of parallel term substitution `tmSubst` onto `FTerm S F`. -/
def FTerm.substP {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F) :
    FTerm S F -> FTerm S F :=
  Quotient.lift (fun t => FTerm.mk (tmSubst gamma t))
    (fun _ _ h => Quotient.sound (pretermEquiv_tmSubst h (fun _ => pretermEquiv_refl _)))

/-- Generic congruence lifting of a one-step relation homomorphism to `RedStar`. -/
theorem redStar_map {alpha : Type} {R : alpha -> alpha -> Prop} {f : alpha -> alpha}
    (hf : forall {x y}, R x y -> R (f x) (f y)) {x y : alpha} (h : RedStar R x y) :
    RedStar R (f x) (f y) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (hf hs)

/-- Multi-step reduction `IStepStar` commutes with `FTerm.lam`. -/
theorem istepStar_lam (ty : ITy) {x y : ITerm} (h : IStepStar x y) :
    IStepStar (FTerm.lam ty x) (FTerm.lam ty y) :=
  redStar_map (istep_lam ty) h

/-- Multi-step reduction `IStepStar` commutes with `FTerm.tlam`. -/
theorem istepStar_tlam (k : Kind) {x y : ITerm} (h : IStepStar x y) :
    IStepStar (FTerm.tlam k x) (FTerm.tlam k y) :=
  redStar_map (istep_tlam k) h

/-- Multi-step reduction `IStepStar` commutes with `FTerm.app` on the left. -/
theorem istepStar_appL {x y : ITerm} (u : ITerm) (h : IStepStar x y) :
    IStepStar (FTerm.app x u) (FTerm.app y u) :=
  redStar_map (istep_appL u) h

/-- Multi-step reduction `IStepStar` commutes with `FTerm.app` on the right. -/
theorem istepStar_appR (u : ITerm) {x y : ITerm} (h : IStepStar x y) :
    IStepStar (FTerm.app u x) (FTerm.app u y) :=
  redStar_map (istep_appR u) h

/-- Multi-step reduction `IStepStar` commutes with `FTerm.app` in both positions. -/
theorem istepStar_app {x x' y y' : ITerm} (hx : IStepStar x x') (hy : IStepStar y y') :
    IStepStar (FTerm.app x y) (FTerm.app x' y') :=
  RedStar.trans (istepStar_appL y hx) (istepStar_appR x' hy)

/-- Multi-step reduction `IStepStar` commutes with `FTerm.tapp` on the left. -/
theorem istepStar_tappL {x y : ITerm} (ty : ITy) (h : IStepStar x y) :
    IStepStar (FTerm.tapp x ty) (FTerm.tapp y ty) :=
  redStar_map (istep_tappL ty) h

/-- Multi-step reduction `IStepStar` commutes with `ITerm.binOp` in both term arguments. -/
theorem istepStar_binOp (op : BinOp) (ty : ITy) {x x' y y' : ITerm}
    (hx : IStepStar x x') (hy : IStepStar y y') :
    IStepStar (ITerm.binOp op ty x y) (ITerm.binOp op ty x' y') :=
  istepStar_app (istepStar_appR _ hx) hy

/-- Multi-step reduction `IStepStar` commutes with `ITerm.lift`. -/
theorem istepStar_lift (ty : ITy) {x x' : ITerm} (hx : IStepStar x x') :
    IStepStar (ITerm.lift ty x) (ITerm.lift ty x') :=
  istepStar_appR _ hx

/-- Multi-step reduction `IStepStar` commutes with `ITerm.flatten`. -/
theorem istepStar_flatten (ty : ITy) {x x' : ITerm} (hx : IStepStar x x') :
    IStepStar (ITerm.flatten ty x) (ITerm.flatten ty x') :=
  istepStar_appR _ hx

/-- Quotient typing introduction for `FTerm.lam`. -/
theorem fterm_hasType_lam {Delta : List Kind} {Gamma : List ITy} {ty ret : ITy} {body : ITerm}
    (hty : HasKind interpSig Delta ty .star)
    (hbody : FTerm.HasType interpSig interpTermSig Delta (ty :: Gamma) body ret) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (FTerm.lam ty body) (.tarr ty ret) := by
  cases hbody with | intro b hb =>
    exact Exists.intro (.lam ty b) (And.intro (by rw [hb.1]; rfl) (HasType.lam hty hb.2))

/-- Quotient typing introduction for `FTerm.tlam`. -/
theorem fterm_hasType_tlam {Delta : List Kind} {Gamma : List ITy} {k : Kind} {ret : ITy}
    {body : ITerm}
    (hbody : FTerm.HasType interpSig interpTermSig (k :: Delta) (Gamma.map tyShift) body ret) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (FTerm.tlam k body) (.tforall k ret) := by
  cases hbody with | intro b hb =>
    exact Exists.intro (.tlam k b) (And.intro (by rw [hb.1]; rfl) (HasType.tlam hb.2))

/-- Quotient typing introduction for `ITerm.binOp` in arbitrary contexts. -/
theorem fterm_hasType_binOp {Delta : List Kind} {Gamma : List ITy} {op : BinOp} {ty : ITy}
    {x y : ITerm} (hty : HasKind interpSig Delta ty .star)
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x ty)
    (hy : FTerm.HasType interpSig interpTermSig Delta Gamma y ty) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (ITerm.binOp op ty x y) ty := by
  cases hx with | intro s hs => cases hy with | intro t ht =>
    exact Exists.intro (mkBinOp op ty s t) (And.intro (by rw [hs.1, ht.1]; rfl) (hasType_mkBinOp hty hs.2 ht.2))

/-- Quotient typing introduction for `ITerm.lift` in arbitrary contexts. -/
theorem fterm_hasType_lift {Delta : List Kind} {Gamma : List ITy} {ty : ITy} {x : ITerm}
    (hty : HasKind interpSig Delta ty .star)
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x ITy.nat) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (ITerm.lift ty x) ty := by
  cases hx with | intro s hs =>
    exact Exists.intro (mkLift ty s) (And.intro (by rw [hs.1]; rfl) (hasType_mkLift hty hs.2))

/-- Quotient typing introduction for `ITerm.flatten` in arbitrary contexts. -/
theorem fterm_hasType_flatten {Delta : List Kind} {Gamma : List ITy} {ty : ITy} {x : ITerm}
    (hty : HasKind interpSig Delta ty .star)
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x ty) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (ITerm.flatten ty x) ITy.nat := by
  cases hx with | intro s hs =>
    exact Exists.intro (mkFlatten ty s) (And.intro (by rw [hs.1]; rfl) (hasType_mkFlatten hty hs.2))

/-- Any well-typed quotient term's assigned type has kind `*`. -/
theorem fterm_hasType_kind {Delta : List Kind} {Gamma : List ITy} {x : ITerm} {tau : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x tau) :
    HasKind interpSig Delta tau .star := by
  cases hx with | intro _ hs => exact hasType_type_kind hs.2

/-- Structural typing inversion for quotient term applications `FTerm.app`. -/
theorem fterm_hasType_app_inv {Delta : List Kind} {Gamma : List ITy} {x y : ITerm} {sig : ITy}
    (h : FTerm.HasType interpSig interpTermSig Delta Gamma (FTerm.app x y) sig) :
    exists a b,
      FTerm.HasType interpSig interpTermSig Delta Gamma x (.tarr a b) /\
      FTerm.HasType interpSig interpTermSig Delta Gamma y a /\ TyConv interpSig b sig := by
  induction x using Quotient.ind with | _ x0 => induction y using Quotient.ind with | _ y0 =>
    cases h with | intro p hp =>
      cases fterm_mk_eq_iff.mp hp.1.symm with | app h1 h2 =>
        rename_i p1 p2
        cases hasType_app_inv hp.2 with | intro a ha => cases ha with | intro b hb =>
          exact Exists.intro a (Exists.intro b
            (And.intro (Exists.intro p1 (And.intro (Quotient.sound h1).symm hb.1))
              (And.intro (Exists.intro p2 (And.intro (Quotient.sound h2).symm hb.2.1)) hb.2.2)))

/-- Structural typing inversion for quotient type applications `FTerm.tapp`. -/
theorem fterm_hasType_tapp_inv {Delta : List Kind} {Gamma : List ITy} {x : ITerm} {phi sig : ITy}
    (h : FTerm.HasType interpSig interpTermSig Delta Gamma (FTerm.tapp x phi) sig) :
    exists k rho phi',
      FTerm.HasType interpSig interpTermSig Delta Gamma x (.tforall k rho) /\
      HasKind interpSig Delta phi' k /\ TyConv interpSig phi' phi /\
      TyConv interpSig (tySubst1 rho phi') sig := by
  induction x using Quotient.ind with | _ x0 =>
    cases h with | intro p hp =>
      cases fterm_mk_eq_iff.mp hp.1.symm with | tapp h1 hty =>
        rename_i p1 phi1
        cases hasType_tapp_inv hp.2 with | intro k hk => cases hk with | intro rho hrho =>
          exact Exists.intro k (Exists.intro rho (Exists.intro phi1
            (And.intro (Exists.intro p1 (And.intro (Quotient.sound h1).symm hrho.1))
              (And.intro hrho.2.1 (And.intro hty hrho.2.2)))))

/-- Uniqueness of types modulo type beta-conversion for quotient interpretation terms. -/
theorem fterm_hasType_unique_mod_conv {Delta : List Kind} {Gamma : List ITy} {x : ITerm}
    {s1 s2 : ITy} (hwf : CtxWF interpSig Delta Gamma)
    (h1 : FTerm.HasType interpSig interpTermSig Delta Gamma x s1)
    (h2 : FTerm.HasType interpSig interpTermSig Delta Gamma x s2) : TyConv interpSig s1 s2 := by
  cases h1 with | intro p1 hp1 => cases h2 with | intro p2 hp2 =>
    have heq := fterm_mk_eq_iff.mp (hp1.1.symm.trans hp2.1)
    exact hasType_unique_mod_conv
      (lemma2_4_hasType_pretermEquiv hp1.2 heq (hasType_wellKindedPreterm hp2.2) hwf) hp2.2

/-- Helper: any index strictly below `xs.length` succeeds under `ctxGet xs`. -/
theorem ctxGet_of_lt_length {alpha : Type} :
    forall (xs : List alpha) (i : Nat), i < xs.length -> exists a, ctxGet xs i = some a
  | [], _, hlt => by cases hlt
  | a :: _, 0, _ => Exists.intro a rfl
  | _ :: xs, i + 1, hlt => ctxGet_of_lt_length xs i (Nat.lt_of_succ_lt_succ hlt)

/-- Helper: if `HasKind S Delta ty k` and `hasFreeTyVar i ty = true`, then `Delta` binds `i`. -/
theorem hasKind_freeTyVar_in_ctx {S : TySig} {Delta : List Kind} {ty : TyCon S} {k : Kind}
    (hk : HasKind S Delta ty k) {i : Nat} (hi : hasFreeTyVar i ty = true) :
    exists ki, ctxGet Delta i = some ki := by
  cases Nat.lt_or_ge i Delta.length with
  | inl hlt => exact ctxGet_of_lt_length Delta i hlt
  | inr hge =>
      have hf := hasKind_tyBound hk i hge
      rw [hf] at hi; cases hi

/-- Every well-typed closed preterm has no free type variables or free term variables, so
parallel type and term substitutions leave it syntactically unchanged. -/
theorem tmSubst_tmTySubst_of_closed {S : TySig} {F : TermSig S} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F [] [] t tau) (omega : Nat -> TyCon S) (gamma : Nat -> Preterm S F) :
    tmSubst gamma (tmTySubst omega t) = t := by
  have hty_cl : forall {D G u sig}, HasType S F D G u sig -> forall (o1 o2 : Nat -> TyCon S),
      (forall i k, ctxGet D i = some k -> o1 i = o2 i) -> tmTySubst o1 u = tmTySubst o2 u := by
    intro D G u sig hu
    induction hu with
    | var _ _ => intro _ _ _; rfl
    | const _ => intro _ _ _; rfl
    | lam hty _ ih =>
        intro o1 o2 hag; simp only [tmTySubst]; congr 1
        . exact tySubst_agree _ o1 o2 (fun i hi => by
            cases hasKind_freeTyVar_in_ctx hty hi with | intro k hk => exact hag i k hk)
        . exact ih o1 o2 hag
    | tlam _ ih =>
        intro o1 o2 hag; simp only [tmTySubst]; congr 1
        exact ih (upTySubst o1) (upTySubst o2) (fun i k hg => by
          cases i with | zero => rfl | succ j => exact congrArg tyShift (hag j k hg))
    | app _ _ ih1 ih2 => intro o1 o2 hag; simp only [tmTySubst, ih1 o1 o2 hag, ih2 o1 o2 hag]
    | tapp _ hty ih =>
        intro o1 o2 hag; simp only [tmTySubst]; congr 1
        . exact ih o1 o2 hag
        . exact tySubst_agree _ o1 o2 (fun i hi => by
            cases hasKind_freeTyVar_in_ctx hty hi with | intro k hk => exact hag i k hk)
    | conv _ _ _ ih => exact ih
  have htm_cl : forall {D G u sig}, HasType S F D G u sig -> forall (g1 g2 : Nat -> Preterm S F),
      (forall i ty, ctxGet G i = some ty -> g1 i = g2 i) -> tmSubst g1 u = tmSubst g2 u := by
    intro D G u sig hu
    induction hu with
    | var hg _ => intro g1 g2 hag; exact hag _ _ hg
    | const _ => intro _ _ _; rfl
    | lam _ _ ih =>
        intro g1 g2 hag; simp only [tmSubst]; congr 1
        exact ih (upTmSubst g1) (upTmSubst g2) (fun i ty hg => by
          cases i with | zero => rfl | succ j => exact congrArg tmShift (hag j ty hg))
    | tlam _ ih =>
        intro g1 g2 hag; simp only [tmSubst]; congr 1
        exact ih (fun i => tmTyShift (g1 i)) (fun i => tmTyShift (g2 i)) (fun i ty hg => by
          rw [ctxGet_map] at hg
          cases h0 : ctxGet _ i with
          | none => rw [h0] at hg; cases hg
          | some t0 => exact congrArg tmTyShift (hag i t0 h0))
    | app _ _ ih1 ih2 => intro g1 g2 hag; simp only [tmSubst, ih1 g1 g2 hag, ih2 g1 g2 hag]
    | tapp _ _ ih => intro g1 g2 hag; simp only [tmSubst, ih g1 g2 hag]
    | conv _ _ _ ih => exact ih
  rw [(hty_cl ht omega TyCon.tvar (fun _ _ h => by cases h)).trans (tmTySubst_var t)]
  exact (htm_cl ht gamma Preterm.var (fun _ _ h => by cases h)).trans (tmSubst_var t)

/-- Quotient form of `tmSubst_tmTySubst_of_closed`: closed `ITerm`s are fixed by any substitution. -/
theorem fterm_substP_tySubst_of_closed {x : ITerm} {tau : ITy} (hx : IsClosedITerm x tau)
    (omega : Nat -> ITy) (gamma : Nat -> IPreterm) :
    FTerm.substP gamma (FTerm.tySubst omega x) = x := by
  cases hx with | intro t ht =>
    rw [ht.1]; exact congrArg FTerm.mk (tmSubst_tmTySubst_of_closed ht.2 omega gamma)

/-- Choice-free ground numeral comparison: `s` and `t` evaluate under `IStep` to natural number
literals `n` and `m` satisfying `R n m` (base case of Definition 4.8). -/
def natRel (R : Nat -> Nat -> Prop) (s t : ITerm) : Prop :=
  exists n m : Nat,
    HasNormalForm IStep s (ITerm.natLit n) /\
    HasNormalForm IStep t (ITerm.natLit m) /\
    R n m

/-- If `s ~>^* s'` and `s` is a closed `nat` term, then `s` and `s'` have identical numeral normal
forms. -/
theorem hasNormalForm_natLit_of_redStar_left {s s' : ITerm} {n : Nat}
    (hs : IsClosedITerm s ITy.nat) (hred : IStepStar s s')
    (hnf : HasNormalForm IStep s (ITerm.natLit n)) :
    HasNormalForm IStep s' (ITerm.natLit n) := by
  have hs' : IsClosedITerm s' ITy.nat := istepStar_preserves_closed hs hred
  cases czajka19_closed_nat_evaluates_to_unique_numeral hs' with
  | intro m hm =>
      have hmn : m = n := by
        cases czajka19_closed_nat_evaluates_to_unique_numeral hs with
        | intro k hk =>
            have hk1 : ITerm.natLit n = ITerm.natLit k := hk.2.1 _ hnf
            have hk2 : ITerm.natLit m = ITerm.natLit k :=
              hk.2.1 _ (And.intro (RedStar.trans hred hm.1.1) hm.1.2)
            exact iterm_natLit_inj (hk2.trans hk1.symm)
      rw [<- hmn]; exact hm.1

/-- Conversely, prepending `IStepStar s s'` preserves `HasNormalForm IStep _ (ITerm.natLit n)`. -/
theorem hasNormalForm_natLit_of_redStar_right {s s' : ITerm} {n : Nat}
    (hred : IStepStar s s') (hnf : HasNormalForm IStep s' (ITerm.natLit n)) :
    HasNormalForm IStep s (ITerm.natLit n) :=
  And.intro (RedStar.trans hred hnf.1) hnf.2

/-- Ground numeral comparison `natRel R` is invariant under multi-step reduction in either argument. -/
theorem natRel_of_redStar {R : Nat -> Nat -> Prop} {s s' t t' : ITerm}
    (hs : IsClosedITerm s ITy.nat) (ht : IsClosedITerm t ITy.nat)
    (hrs : IStepStar s s') (hrt : IStepStar t t') :
    natRel R s t <-> natRel R s' t' := by
  constructor
  . intro h
    cases h with | intro n hn => cases hn with | intro m hm =>
      exact Exists.intro n (Exists.intro m
        (And.intro (hasNormalForm_natLit_of_redStar_left hs hrs hm.1)
          (And.intro (hasNormalForm_natLit_of_redStar_left ht hrt hm.2.1) hm.2.2)))
  . intro h
    cases h with | intro n hn => cases hn with | intro m hm =>
      exact Exists.intro n (Exists.intro m
        (And.intro (hasNormalForm_natLit_of_redStar_right hrs hm.1)
          (And.intro (hasNormalForm_natLit_of_redStar_right hrt hm.2.1) hm.2.2)))

/-- Uniqueness of normal-form numerals on `nat`: two `HasNormalForm` derivations for the same
closed `nat` term produce equal `Nat` values. -/
theorem hasNormalForm_natLit_unique {s : ITerm} {n m : Nat}
    (hs : IsClosedITerm s ITy.nat)
    (h1 : HasNormalForm IStep s (ITerm.natLit n))
    (h2 : HasNormalForm IStep s (ITerm.natLit m)) : n = m := by
  cases czajka19_closed_nat_evaluates_to_unique_numeral hs with
  | intro k hk =>
      exact iterm_natLit_inj ((hk.2.1 _ h1).trans (hk.2.1 _ h2).symm)

/-- Normal-form evaluation of `ITerm.binOp op ITy.nat x y` on closed `nat` terms yields
`op.evalNat n m`. -/
theorem hasNormalForm_binOp_nat (op : BinOp) {x y : ITerm} {n m : Nat}
    (hx : HasNormalForm IStep x (ITerm.natLit n))
    (hy : HasNormalForm IStep y (ITerm.natLit m)) :
    HasNormalForm IStep (ITerm.binOp op ITy.nat x y) (ITerm.natLit (op.evalNat n m)) := by
  refine And.intro ?_ (fun _ hstep => istep_natLit_false hstep)
  exact RedStar.tail (istepStar_binOp op ITy.nat hx.1 hy.1)
    (istep_binOpNat op n m (Conv.refl ITy.nat))

/-- One-step coinductive clause body for Definition 4.8 parameterized by a relation `P`. -/
def ClosedPostFixedBody (R : Nat -> Nat -> Prop) (P : ITy -> ITerm -> ITerm -> Prop)
    (tau : ITy) (s t : ITerm) : Prop :=
  (tau = ITy.nat /\ natRel R s t) \/
  (exists a b : ITy, tau = .tarr a b /\
    forall q : ITerm, IsFinalITerm q a -> P b (FTerm.app s q) (FTerm.app t q)) \/
  (exists (k : Kind) (rho : ITy), tau = .tforall k rho /\
    forall (phi : ITy) (hphi : HasKind interpSig [] phi k) (hbody : HasKind interpSig [k] rho .star),
      P (nfBeta (tySubst1 rho phi) (hasKind_tySubst1 hbody hphi)) (FTerm.tapp s phi) (FTerm.tapp t phi))

/-- Monotonicity of `ClosedPostFixedBody` in the recursive relation `P`. -/
theorem closedPostFixedBody_mono {R : Nat -> Nat -> Prop} {P Q : ITy -> ITerm -> ITerm -> Prop}
    (hPQ : forall sig u v, P sig u v -> Q sig u v) {tau : ITy} {s t : ITerm}
    (h : ClosedPostFixedBody R P tau s t) : ClosedPostFixedBody R Q tau s t := by
  cases h with
  | inl hn => exact Or.inl hn
  | inr hr =>
      cases hr with
      | inl ha => cases ha with | intro a ha => cases ha with | intro b hb =>
          exact Or.inr (Or.inl (Exists.intro a (Exists.intro b (And.intro hb.1 (fun q hq => hPQ _ _ _ (hb.2 q hq))))))
      | inr hf => cases hf with | intro k hk => cases hk with | intro rho hrho =>
          exact Or.inr (Or.inr (Exists.intro k (Exists.intro rho (And.intro hrho.1
            (fun phi hphi hkr => hPQ _ _ _ (hrho.2 phi hphi hkr))))))

/-- Post-fixed-point condition defining the coinductive ordering functor of Definition 4.8 for a
ground relation `R : Nat -> Nat -> Prop` on closed terms and closed beta-normal types. -/
def ClosedPostFixed (R : Nat -> Nat -> Prop) (P : ITy -> ITerm -> ITerm -> Prop) : Prop :=
  forall (tau : ITy) (s t : ITerm), P tau s t ->
    IsClosedITerm s tau /\ IsClosedITerm t tau /\
    HasKind interpSig [] tau .star /\ IsNormalForm (TyBeta interpSig) tau /\
    ClosedPostFixedBody R P tau s t

/-- **Definition 4.8 (Coinductive Closed Ordering, Czajka & Kop 2019, Section 4.2):** Greatest
fixed point of `ClosedPostFixed R` on closed interpretation terms and closed beta-normal types. -/
def ClosedCoind (R : Nat -> Nat -> Prop) (tau : ITy) (s t : ITerm) : Prop :=
  exists P : ITy -> ITerm -> ITerm -> Prop, ClosedPostFixed R P /\ P tau s t

/-- Coinduction principle for `ClosedCoind R`. -/
theorem closedCoind_coind {R : Nat -> Nat -> Prop} {P : ITy -> ITerm -> ITerm -> Prop}
    (hpf : ClosedPostFixed R P) {tau : ITy} {s t : ITerm} (hp : P tau s t) :
    ClosedCoind R tau s t :=
  Exists.intro P (And.intro hpf hp)

/-- Unfolding `ClosedCoind R` as a post-fixed point of `ClosedPostFixed R`. -/
theorem closedCoind_unfold {R : Nat -> Nat -> Prop} : ClosedPostFixed R (ClosedCoind R) := by
  intro tau s t h
  cases h with | intro P hP =>
    have hstep := hP.1 tau s t hP.2
    exact And.intro hstep.1 (And.intro hstep.2.1 (And.intro hstep.2.2.1 (And.intro hstep.2.2.2.1
      (closedPostFixedBody_mono (fun _ _ _ hp => Exists.intro P (And.intro hP.1 hp)) hstep.2.2.2.2))))

/-- Monotonicity of `ClosedCoind` in the ground natural-number relation `R`. -/
theorem closedCoind_mono {R1 R2 : Nat -> Nat -> Prop} (hsub : forall n m, R1 n m -> R2 n m)
    {tau : ITy} {s t : ITerm} (h : ClosedCoind R1 tau s t) : ClosedCoind R2 tau s t := by
  refine closedCoind_coind (P := ClosedCoind R1) (fun sig u v huv => ?_) h
  have hu := closedCoind_unfold sig u v huv
  refine And.intro hu.1 (And.intro hu.2.1 (And.intro hu.2.2.1 (And.intro hu.2.2.2.1 ?_)))
  cases hu.2.2.2.2 with
  | inl hnat => cases hnat.2 with | intro n hn => cases hn with | intro m hm =>
      exact Or.inl (And.intro hnat.1
        (Exists.intro n (Exists.intro m (And.intro hm.1 (And.intro hm.2.1 (hsub n m hm.2.2))))))
  | inr hrest => exact Or.inr hrest

/-- Lift a single-step `ClosedPostFixedBody R` witness on `(tau, s, t)` into `ClosedCoind R`. -/
theorem closedCoind_of_step {R : Nat -> Nat -> Prop} {tau : ITy} {s t : ITerm}
    (hs : IsClosedITerm s tau) (ht : IsClosedITerm t tau)
    (hkt : HasKind interpSig [] tau .star) (hnft : IsNormalForm (TyBeta interpSig) tau)
    (hbody : ClosedPostFixedBody R (ClosedCoind R) tau s t) : ClosedCoind R tau s t := by
  let P : ITy -> ITerm -> ITerm -> Prop := fun sig u v =>
    ClosedCoind R sig u v \/ (sig = tau /\ u = s /\ v = t)
  refine closedCoind_coind (P := P) (fun sig u v hp => ?_) (Or.inr (And.intro rfl (And.intro rfl rfl)))
  cases hp with
  | inl hc =>
      have hu := closedCoind_unfold sig u v hc
      exact And.intro hu.1 (And.intro hu.2.1 (And.intro hu.2.2.1 (And.intro hu.2.2.2.1
        (closedPostFixedBody_mono (fun _ _ _ => Or.inl) hu.2.2.2.2))))
  | inr heq =>
      have h1 := heq.1; have h2 := heq.2.1; have h3 := heq.2.2; subst h1; subst h2; subst h3
      exact And.intro hs (And.intro ht (And.intro hkt (And.intro hnft
        (closedPostFixedBody_mono (fun _ _ _ => Or.inl) hbody))))

/-- Exact characterization of `ClosedCoind R` at base type `nat`. -/
theorem closedCoind_nat_iff {R : Nat -> Nat -> Prop} {s t : ITerm} :
    ClosedCoind R ITy.nat s t <-> IsClosedITerm s ITy.nat /\ IsClosedITerm t ITy.nat /\ natRel R s t := by
  constructor
  . intro h; have hu := closedCoind_unfold ITy.nat s t h
    refine And.intro hu.1 (And.intro hu.2.1 ?_)
    cases hu.2.2.2.2 with
    | inl hnat => exact hnat.2
    | inr hrest => cases hrest with
      | inl ha => cases ha with | intro _ ha => cases ha with | intro _ hb => cases hb.1
      | inr hf => cases hf with | intro _ hk => cases hk with | intro _ hr => cases hr.1
  . intro h; exact closedCoind_of_step h.1 h.2.1 (HasKind.tconst (S := interpSig) InterpTySym.nat)
      (fun _ hs => by cases hs) (Or.inl (And.intro rfl h.2.2))

/-- Exact characterization of `ClosedCoind R` at a closed beta-normal arrow type `a -> b`. -/
theorem closedCoind_tarr_iff {R : Nat -> Nat -> Prop} {a b : ITy} {s t : ITerm}
    (hka : HasKind interpSig [] a .star) (hkb : HasKind interpSig [] b .star)
    (hnfa : IsNormalForm (TyBeta interpSig) a) (hnfb : IsNormalForm (TyBeta interpSig) b) :
    ClosedCoind R (.tarr a b) s t <->
    IsClosedITerm s (.tarr a b) /\ IsClosedITerm t (.tarr a b) /\
    (forall q : ITerm, IsFinalITerm q a -> ClosedCoind R b (FTerm.app s q) (FTerm.app t q)) := by
  constructor
  . intro h; have hu := closedCoind_unfold (.tarr a b) s t h
    refine And.intro hu.1 (And.intro hu.2.1 ?_)
    cases hu.2.2.2.2 with
    | inl hnat => cases hnat.1
    | inr hrest => cases hrest with
      | inl ha => cases ha with | intro _ ha => cases ha with | intro _ hb => cases hb.1; exact hb.2
      | inr hf => cases hf with | intro _ hk => cases hk with | intro _ hr => cases hr.1
  . intro h
    refine closedCoind_of_step h.1 h.2.1 (HasKind.tarr hka hkb) (fun _ hw => ?_)
      (Or.inr (Or.inl (Exists.intro a (Exists.intro b (And.intro rfl h.2.2)))))
    cases hw with | tarrL ha' => exact hnfa _ ha' | tarrR hb' => exact hnfb _ hb'

/-- Exact characterization of `ClosedCoind R` at a closed beta-normal universal type `forall k. rho`. -/
theorem closedCoind_tforall_iff {R : Nat -> Nat -> Prop} {k : Kind} {rho : ITy} {s t : ITerm}
    (hkr : HasKind interpSig [k] rho .star) (hnfr : IsNormalForm (TyBeta interpSig) rho) :
    ClosedCoind R (.tforall k rho) s t <->
    IsClosedITerm s (.tforall k rho) /\ IsClosedITerm t (.tforall k rho) /\
    (forall (phi : ITy) (hphi : HasKind interpSig [] phi k),
      ClosedCoind R (nfBeta (tySubst1 rho phi) (hasKind_tySubst1 hkr hphi))
        (FTerm.tapp s phi) (FTerm.tapp t phi)) := by
  constructor
  . intro h; have hu := closedCoind_unfold (.tforall k rho) s t h
    refine And.intro hu.1 (And.intro hu.2.1 ?_)
    cases hu.2.2.2.2 with
    | inl hnat => cases hnat.1
    | inr hrest => cases hrest with
      | inl ha => cases ha with | intro _ ha => cases ha with | intro _ hb => cases hb.1
      | inr hf => cases hf with | intro _ hk => cases hk with | intro _ hrho =>
          cases hrho.1; exact fun phi hphi => hrho.2 phi hphi hkr
  . intro h
    refine closedCoind_of_step h.1 h.2.1 (HasKind.tforall hkr)
      (fun _ hw => by cases hw with | tforall hr' => exact hnfr _ hr')
      (Or.inr (Or.inr (Exists.intro k (Exists.intro rho (And.intro rfl (fun phi hphi hbody => ?_))))))
    rw [(tyConv_iff_nfBeta_eq (hasKind_tySubst1 hbody hphi) (hasKind_tySubst1 hkr hphi)).mp (Conv.refl _)]
    exact h.2.2 phi hphi

/-- Elimination spine argument: either a term argument (`Sum.inl q`) or a type argument
(`Sum.inr phi`). -/
abbrev IArg : Type := Sum ITerm ITy

/-- Apply a list of term/type elimination arguments `args` left-to-right to an `ITerm`. -/
def applyIArgs : ITerm -> List IArg -> ITerm
  | x, [] => x
  | x, .inl q :: rest => applyIArgs (FTerm.app x q) rest
  | x, .inr phi :: rest => applyIArgs (FTerm.tapp x phi) rest

/-- Appending two elimination spines composes `applyIArgs`. -/
theorem applyIArgs_append (x : ITerm) (a1 a2 : List IArg) :
    applyIArgs x (a1 ++ a2) = applyIArgs (applyIArgs x a1) a2 := by
  induction a1 generalizing x with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | inl q => exact ih (FTerm.app x q)
      | inr phi => exact ih (FTerm.tapp x phi)

/-- Multi-step reduction `IStepStar` commutes with applying any elimination spine `args`. -/
theorem istepStar_applyIArgs {x y : ITerm} (h : IStepStar x y) (args : List IArg) :
    IStepStar (applyIArgs x args) (applyIArgs y args) := by
  induction args generalizing x y with
  | nil => exact h
  | cons a rest ih =>
      cases a with
      | inl q => exact ih (istepStar_appL q h)
      | inr phi => exact ih (istepStar_tappL phi h)

/-- Typed final-term elimination spine witnessing that applying `args` to a closed term of closed
beta-normal type `tau` yields a closed term of type `nat` (exact match to Definition 4.8). -/
inductive FinalElim : ITy -> List IArg -> Prop where
  -- Empty spine at ground type `nat`.
  | nat : FinalElim ITy.nat []
  -- Application to a final term `q : a` at arrow type `a -> b`.
  | app {a b : ITy} {q : ITerm} {rest : List IArg} :
      IsFinalITerm q a -> FinalElim b rest -> FinalElim (.tarr a b) (.inl q :: rest)
  -- Type application to a closed constructor `phi : k` at universal type `forall k. rho`.
  | tapp {k : Kind} {rho phi : ITy} {rest : List IArg}
      (hbody : HasKind interpSig [k] rho .star) (hphi : HasKind interpSig [] phi k) :
      FinalElim (nfBeta (tySubst1 rho phi) (hasKind_tySubst1 hbody hphi)) rest ->
      FinalElim (.tforall k rho) (.inr phi :: rest)

/-- Typed closed-term elimination spine allowing arbitrary closed term arguments `q : a`
(exact match to Lemma 4.10). -/
inductive ClosedElim : ITy -> List IArg -> Prop where
  -- Empty spine at ground type `nat`.
  | nat : ClosedElim ITy.nat []
  -- Application to any closed term `q : a` at arrow type `a -> b`.
  | app {a b : ITy} {q : ITerm} {rest : List IArg} :
      IsClosedITerm q a -> ClosedElim b rest -> ClosedElim (.tarr a b) (.inl q :: rest)
  -- Type application to a closed constructor `phi : k` at universal type `forall k. rho`.
  | tapp {k : Kind} {rho phi : ITy} {rest : List IArg}
      (hbody : HasKind interpSig [k] rho .star) (hphi : HasKind interpSig [] phi k) :
      ClosedElim (nfBeta (tySubst1 rho phi) (hasKind_tySubst1 hbody hphi)) rest ->
      ClosedElim (.tforall k rho) (.inr phi :: rest)

/-- Every `FinalElim` spine is a `ClosedElim` spine. -/
theorem finalElim_to_closedElim {tau : ITy} {args : List IArg} (h : FinalElim tau args) :
    ClosedElim tau args := by
  induction h with
  | nat => exact ClosedElim.nat
  | app hq _ ih => exact ClosedElim.app hq.1 ih
  | tapp hbody hphi _ ih => exact ClosedElim.tapp hbody hphi ih

/-- Applying a `ClosedElim tau args` spine to a closed term `s : tau` yields a closed term of
type `nat`. -/
theorem closedElim_apply_isClosed {tau : ITy} {args : List IArg}
    (he : ClosedElim tau args) {s : ITerm} (hs : IsClosedITerm s tau) :
    IsClosedITerm (applyIArgs s args) ITy.nat := by
  induction he generalizing s with
  | nat => exact hs
  | app hq _ ih => exact ih (fterm_hasType_app hs hq)
  | tapp hbody hphi _ ih =>
      have htapp := fterm_hasType_tapp hs hphi
      have hconv := Conv.of_redStar (nfBeta_redStar (tySubst1 _ _) (hasKind_tySubst1 hbody hphi))
      have hknf := nfBeta_hasKind (tySubst1 _ _) (hasKind_tySubst1 hbody hphi)
      exact ih (fterm_hasType_conv htapp hconv hknf)

/-- Applying a `FinalElim tau args` spine to a closed term `s : tau` yields a closed term of
type `nat`. -/
theorem finalElim_apply_isClosed {tau : ITy} {args : List IArg}
    (he : FinalElim tau args) {s : ITerm} (hs : IsClosedITerm s tau) :
    IsClosedITerm (applyIArgs s args) ITy.nat :=
  closedElim_apply_isClosed (finalElim_to_closedElim he) hs

/-- **Lemma 4.10 (Part 1, `FinalElim` Equivalence):** On closed terms and closed beta-normal types,
coinductive `ClosedCoind R` is equivalent to ground observation over all `FinalElim` spines. -/
theorem lemma4_10_closed_finalElim_iff {R : Nat -> Nat -> Prop} {tau : ITy} {s t : ITerm}
    (hkt : HasKind interpSig [] tau .star) (hnft : IsNormalForm (TyBeta interpSig) tau) :
    ClosedCoind R tau s t <->
    IsClosedITerm s tau /\ IsClosedITerm t tau /\
    (forall args : List IArg, FinalElim tau args -> natRel R (applyIArgs s args) (applyIArgs t args)) := by
  constructor
  . intro h
    have hu := closedCoind_unfold tau s t h
    refine And.intro hu.1 (And.intro hu.2.1 ?_)
    clear hu; intro args he; revert s t h hkt hnft
    induction he with
    | nat => intro _ _ _ _ h; exact (closedCoind_nat_iff.mp h).2.2
    | @app a b q rest hq _ ih =>
        intro _ _ hkt hnft h; cases hkt with | tarr hka hkb =>
          exact ih hkb (fun w hw => hnft (.tarr a w) (TyBeta.tarrR hw))
            (((closedCoind_tarr_iff hka hkb (fun w hw => hnft (.tarr w b) (TyBeta.tarrL hw))
              (fun w hw => hnft (.tarr a w) (TyBeta.tarrR hw))).mp h).2.2 q hq)
    | @tapp k rho phi rest hbody hphi _ ih =>
        intro _ _ _ hnft h
        exact ih (nfBeta_hasKind _ _) (nfBeta_isNormalForm _ _)
          (((closedCoind_tforall_iff hbody (fun w hw => hnft (.tforall k w) (TyBeta.tforall hw))).mp h).2.2 phi hphi)
  . intro h
    let P : ITy -> ITerm -> ITerm -> Prop := fun sig u v =>
      IsClosedITerm u sig /\ IsClosedITerm v sig /\
      HasKind interpSig [] sig .star /\ IsNormalForm (TyBeta interpSig) sig /\
      forall args, FinalElim sig args -> natRel R (applyIArgs u args) (applyIArgs v args)
    refine closedCoind_coind (P := P) (fun sig u v hp => ?_)
      (And.intro h.1 (And.intro h.2.1 (And.intro hkt (And.intro hnft h.2.2))))
    refine And.intro hp.1 (And.intro hp.2.1 (And.intro hp.2.2.1 (And.intro hp.2.2.2.1 ?_)))
    cases lemma4_11_closed_nf_interpType hp.2.2.1 hp.2.2.2.1 with
    | inl hnat => subst hnat; exact Or.inl (And.intro rfl (hp.2.2.2.2 [] FinalElim.nat))
    | inr hrest => cases hrest with
      | inl harr => cases harr with | intro a ha => cases ha with | intro b hb =>
          subst hb; cases hp.2.2.1 with | tarr _ hkb =>
            exact Or.inr (Or.inl (Exists.intro a (Exists.intro b (And.intro rfl (fun q hq =>
              And.intro (fterm_hasType_app hp.1 hq.1) (And.intro (fterm_hasType_app hp.2.1 hq.1)
                (And.intro hkb (And.intro (fun w hw => hp.2.2.2.1 (.tarr a w) (TyBeta.tarrR hw))
                  (fun rest hr => hp.2.2.2.2 (.inl q :: rest) (FinalElim.app hq hr))))))))))
      | inr hfa => cases hfa with | intro k hk => cases hk with | intro rho hrho =>
          subst hrho
          refine Or.inr (Or.inr (Exists.intro k (Exists.intro rho (And.intro rfl (fun phi hphi hbody => ?_)))))
          have hsubk := hasKind_tySubst1 hbody hphi
          have hconv := Conv.of_redStar (nfBeta_redStar (tySubst1 rho phi) hsubk)
          have hknf := nfBeta_hasKind (tySubst1 rho phi) hsubk
          exact And.intro (fterm_hasType_conv (fterm_hasType_tapp hp.1 hphi) hconv hknf)
            (And.intro (fterm_hasType_conv (fterm_hasType_tapp hp.2.1 hphi) hconv hknf)
              (And.intro hknf (And.intro (nfBeta_isNormalForm _ hsubk)
                (fun rest hr => hp.2.2.2.2 (.inr phi :: rest) (FinalElim.tapp hbody hphi hr)))))

/-- Multi-step reduction on either side preserves `ClosedCoind R`. -/
theorem closedCoind_of_redStar {R : Nat -> Nat -> Prop} {tau : ITy} {s s' t t' : ITerm}
    (hkt : HasKind interpSig [] tau .star) (hnft : IsNormalForm (TyBeta interpSig) tau)
    (hs : IsClosedITerm s tau) (ht : IsClosedITerm t tau) (hrs : IStepStar s s') (hrt : IStepStar t t') :
    ClosedCoind R tau s t <-> ClosedCoind R tau s' t' := by
  rw [lemma4_10_closed_finalElim_iff hkt hnft, lemma4_10_closed_finalElim_iff hkt hnft]
  exact Iff.intro
    (fun h => And.intro (istepStar_preserves_closed hs hrs) (And.intro (istepStar_preserves_closed ht hrt)
      (fun args ha => (natRel_of_redStar (finalElim_apply_isClosed ha hs) (finalElim_apply_isClosed ha ht)
        (istepStar_applyIArgs hrs args) (istepStar_applyIArgs hrt args)).mp (h.2.2 args ha))))
    (fun h => And.intro hs (And.intro ht
      (fun args ha => (natRel_of_redStar (finalElim_apply_isClosed ha hs) (finalElim_apply_isClosed ha ht)
        (istepStar_applyIArgs hrs args) (istepStar_applyIArgs hrt args)).mpr (h.2.2 args ha))))

/-- **Lemma 4.10 (Part 2, `ClosedElim` Equivalence):** Replacing final term arguments with
arbitrary closed term arguments yields the exact same relation on closed well-typed terms. -/
theorem lemma4_10_closed_closedElim_iff {R : Nat -> Nat -> Prop} {tau : ITy} {s t : ITerm}
    (hkt : HasKind interpSig [] tau .star) (hnft : IsNormalForm (TyBeta interpSig) tau) :
    ClosedCoind R tau s t <->
    IsClosedITerm s tau /\ IsClosedITerm t tau /\
    (forall args : List IArg, ClosedElim tau args -> natRel R (applyIArgs s args) (applyIArgs t args)) := by
  constructor
  . intro h
    have hu := closedCoind_unfold tau s t h
    refine And.intro hu.1 (And.intro hu.2.1 ?_)
    clear hu; intro args he; revert s t h hkt hnft
    induction he with
    | nat => intro _ _ _ _ h; exact (closedCoind_nat_iff.mp h).2.2
    | @app a b q rest hq _ ih =>
        intro s t hkt hnft h
        have hu0 := closedCoind_unfold (.tarr a b) s t h
        cases hkt with | tarr hka hkb =>
          have hnfa : IsNormalForm (TyBeta interpSig) a := fun w hw => hnft (.tarr w b) (TyBeta.tarrL hw)
          have hnfb : IsNormalForm (TyBeta interpSig) b := fun w hw => hnft (.tarr a w) (TyBeta.tarrR hw)
          cases lemma4_5_closed_normalForm hq with | intro qf hqf =>
            exact ih hkb hnfb ((closedCoind_of_redStar hkb hnfb (fterm_hasType_app hu0.1 hq)
              (fterm_hasType_app hu0.2.1 hq) (istepStar_appR s hqf.1.1) (istepStar_appR t hqf.1.1)).mpr
              (((closedCoind_tarr_iff hka hkb hnfa hnfb).mp h).2.2 qf (And.intro hqf.2.1 hqf.1.2)))
    | @tapp k rho phi rest hbody hphi _ ih =>
        intro _ _ _ hnft h
        exact ih (nfBeta_hasKind _ _) (nfBeta_isNormalForm _ _)
          (((closedCoind_tforall_iff hbody (fun w hw => hnft (.tforall k w) (TyBeta.tforall hw))).mp h).2.2 phi hphi)
  . intro h
    rw [lemma4_10_closed_finalElim_iff hkt hnft]
    exact And.intro h.1 (And.intro h.2.1 (fun args ha => h.2.2 args (finalElim_to_closedElim ha)))

/-- Predicate stating that every term argument in an elimination spine is closed (in some type)
and every type argument is closed (in some kind). -/
def IsClosedIArgs : List IArg -> Prop
  | [] => True
  | .inl q :: rest => (exists a, IsClosedITerm q a) /\ IsClosedIArgs rest
  | .inr phi :: rest => (exists k, HasKind interpSig [] phi k) /\ IsClosedIArgs rest

/-- Every `ClosedElim tau args` spine satisfies `IsClosedIArgs args`. -/
theorem closedElim_isClosedIArgs {tau : ITy} {args : List IArg} (h : ClosedElim tau args) :
    IsClosedIArgs args := by
  induction h with
  | nat => trivial
  | app hq _ ih => exact And.intro (Exists.intro _ hq) ih
  | tapp _ hphi _ ih => exact And.intro (Exists.intro _ hphi) ih

/-- Inversion helper: if `applyIArgs s args` is closed of some type, then `s` is closed of some
type. -/
theorem isClosedITerm_applyIArgs_head :
    forall (args : List IArg) {s : ITerm} {rho : ITy},
      IsClosedITerm (applyIArgs s args) rho -> exists tau, IsClosedITerm s tau
  | [], _, rho, h => Exists.intro rho h
  | .inl _ :: rest, _, _, h => by
      cases isClosedITerm_applyIArgs_head rest h with
      | intro sig hsig =>
          cases fterm_hasType_app_inv hsig with
          | intro a ha => cases ha with | intro b hb => exact Exists.intro (.tarr a b) hb.1
  | .inr _ :: rest, _, _, h => by
      cases isClosedITerm_applyIArgs_head rest h with
      | intro sig hsig =>
          cases fterm_hasType_tapp_inv hsig with
          | intro k hk => cases hk with | intro rho hrho => cases hrho with | intro _ hp =>
            exact Exists.intro (.tforall k rho) hp.1

/-- Normal-form structural lemma for arrow types: `nfBeta (a -> b) = nfBeta a -> nfBeta b`. -/
theorem nfBeta_tarr {Delta : List Kind} {a b : ITy}
    (hka : HasKind interpSig Delta a .star) (hkb : HasKind interpSig Delta b .star)
    (hk : HasKind interpSig Delta (.tarr a b) .star) :
    nfBeta (.tarr a b) hk = .tarr (nfBeta a hka) (nfBeta b hkb) :=
  confluent_implies_un tyBeta_confluent _ _ (nfBeta_isNormalForm _ hk)
    (fun _ hw => by cases hw with
      | tarrL h => exact nfBeta_isNormalForm a hka _ h | tarrR h => exact nfBeta_isNormalForm b hkb _ h)
    (Conv.trans (Conv.of_redStar_symm (nfBeta_redStar _ hk))
      (tyConv_tarr (Conv.of_redStar (nfBeta_redStar a hka)) (Conv.of_redStar (nfBeta_redStar b hkb))))

/-- Normal-form structural lemma for universal types: `nfBeta (forall k. r) = forall k. nfBeta r`. -/
theorem nfBeta_tforall {Delta : List Kind} {k : Kind} {rho : ITy}
    (hkr : HasKind interpSig (k :: Delta) rho .star)
    (hk : HasKind interpSig Delta (.tforall k rho) .star) :
    nfBeta (.tforall k rho) hk = .tforall k (nfBeta rho hkr) :=
  confluent_implies_un tyBeta_confluent _ _ (nfBeta_isNormalForm _ hk)
    (fun _ hw => by cases hw with | tforall h => exact nfBeta_isNormalForm rho hkr _ h)
    (Conv.trans (Conv.of_redStar_symm (nfBeta_redStar _ hk))
      (tyConv_tforall (Conv.of_redStar (nfBeta_redStar rho hkr))))

/-- Any spine `args` of closed arguments mapping a closed term `s : tau` to a closed `nat` term
induces a canonical `ClosedElim (nfBeta tau hk) args` derivation. -/
theorem closedElim_of_applyIArgs_nat :
    forall (args : List IArg) {s : ITerm} {tau : ITy} (hkt : HasKind interpSig [] tau .star),
      IsClosedITerm s tau -> IsClosedIArgs args -> IsClosedITerm (applyIArgs s args) ITy.nat ->
      ClosedElim (nfBeta tau hkt) args
  | [], _, tau, hkt, hs, _, hnat => by
      have hknat : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) InterpTySym.nat
      have heq : nfBeta tau hkt = ITy.nat :=
        ((tyConv_iff_nfBeta_eq hkt hknat).mp (fterm_hasType_unique_mod_conv (ctxWF_nil []) hs hnat)).trans
          (nfBeta_unique hknat (And.intro (RedStar.refl ITy.nat) (fun _ h => by cases h))).symm
      rw [heq]; exact ClosedElim.nat
  | .inl q :: rest, s, tau, hkt, hs, hcl, hnat => by
      cases isClosedITerm_applyIArgs_head rest hnat with | intro _ hsig =>
        cases fterm_hasType_app_inv hsig with | intro a ha => cases ha with | intro b hb =>
          have hka := fterm_hasType_kind hb.2.1
          have hkb : HasKind interpSig [] b .star := by cases fterm_hasType_kind hb.1 with | tarr _ hk => exact hk
          have hconv := fterm_hasType_unique_mod_conv (ctxWF_nil []) hs hb.1
          have heq : nfBeta tau hkt = .tarr (nfBeta a hka) (nfBeta b hkb) :=
            ((tyConv_iff_nfBeta_eq hkt (HasKind.tarr hka hkb)).mp hconv).trans (nfBeta_tarr hka hkb _)
          rw [heq]
          exact ClosedElim.app
            (fterm_hasType_conv hb.2.1 (Conv.of_redStar (nfBeta_redStar a hka)) (nfBeta_hasKind a hka))
            (closedElim_of_applyIArgs_nat rest hkb
              (fterm_hasType_app (fterm_hasType_conv hs hconv (HasKind.tarr hka hkb)) hb.2.1) hcl.2 hnat)
  | .inr phi :: rest, s, tau, hkt, hs, hcl, hnat => by
      cases isClosedITerm_applyIArgs_head rest hnat with | intro _ hsig =>
        cases fterm_hasType_tapp_inv hsig with | intro k hk => cases hk with | intro rho hrho =>
          cases hrho with | intro phi' hp =>
            have hkr : HasKind interpSig [k] rho .star := by
              cases fterm_hasType_kind hp.1 with | tforall hr => exact hr
            cases hcl.1 with | intro kphi hkphi =>
              cases hasKind_of_tyConv hkphi hp.2.1 hp.2.2.1.symm
              have hconv := fterm_hasType_unique_mod_conv (ctxWF_nil []) hs hp.1
              have heq : nfBeta tau hkt = .tforall k (nfBeta rho hkr) :=
                ((tyConv_iff_nfBeta_eq hkt (HasKind.tforall hkr)).mp hconv).trans (nfBeta_tforall hkr _)
              rw [heq]
              have hsub_k1 := hasKind_tySubst1 (nfBeta_hasKind rho hkr) hkphi
              have hsub_k2 := hasKind_tySubst1 hkr hkphi
              have hnf_sub := (tyConv_iff_nfBeta_eq hsub_k1 hsub_k2).mp
                (tyConv_tySubst1 (Conv.of_redStar_symm (nfBeta_redStar rho hkr)) (Conv.refl phi))
              have hrest := closedElim_of_applyIArgs_nat rest hsub_k2
                (fterm_hasType_tapp (fterm_hasType_conv hs hconv (HasKind.tforall hkr)) hkphi) hcl.2 hnat
              rw [<- hnf_sub] at hrest
              exact ClosedElim.tapp (nfBeta_hasKind rho hkr) hkphi hrest

/-- Closed ordering relation `ClosedOrd R tau s t` extended to arbitrary closed well-kinded types
`tau : *` via canonical beta-normalization `nfBeta tau hk`. -/
def ClosedOrd (R : Nat -> Nat -> Prop) (tau : ITy) (s t : ITerm) : Prop :=
  IsClosedITerm s tau /\ IsClosedITerm t tau /\
  exists hk : HasKind interpSig [] tau .star,
    ClosedCoind R (nfBeta tau hk) s t

/-- Closed weak ordering `>=^0_tau` on closed interpretation terms (Definition 4.8). -/
abbrev ClosedIGe (tau : ITy) (s t : ITerm) : Prop :=
  ClosedOrd (fun n m => m <= n) tau s t

/-- Closed strict ordering `>^0_tau` on closed interpretation terms (Definition 4.8). -/
abbrev ClosedIGt (tau : ITy) (s t : ITerm) : Prop :=
  ClosedOrd (fun n m => m < n) tau s t

/-- Closed observational equivalence `approx^0_tau` on closed interpretation terms (Definition 4.8). -/
def ClosedIEq (tau : ITy) (s t : ITerm) : Prop :=
  ClosedIGe tau s t /\ ClosedIGe tau t s

/-- `ClosedOrd R tau s t` coincides with `ClosedCoind R tau s t` whenever `tau` is beta-normal. -/
theorem closedOrd_iff_closedCoind_of_nf {R : Nat -> Nat -> Prop} {tau : ITy} {s t : ITerm}
    (hnf : IsNormalForm (TyBeta interpSig) tau) :
    ClosedOrd R tau s t <-> ClosedCoind R tau s t := by
  constructor
  . intro h
    cases h.2.2 with
    | intro hk hc =>
        have heq : nfBeta tau hk = tau :=
          (nfBeta_unique hk (And.intro (RedStar.refl tau) hnf)).symm
        rw [heq] at hc; exact hc
  . intro h
    have hu := closedCoind_unfold tau s t h
    refine And.intro hu.1 (And.intro hu.2.1 (Exists.intro hu.2.2.1 ?_))
    have heq : nfBeta tau hu.2.2.1 = tau :=
      (nfBeta_unique hu.2.2.1 (And.intro (RedStar.refl tau) hnf)).symm
    rw [heq]; exact h

/-- `ClosedOrd R` is invariant under beta-conversion of the closed type index `tau`. -/
theorem closedOrd_tyConv {R : Nat -> Nat -> Prop} {tau1 tau2 : ITy} {s t : ITerm}
    (hc : TyConv interpSig tau1 tau2)
    (hk1 : HasKind interpSig [] tau1 .star) (hk2 : HasKind interpSig [] tau2 .star) :
    ClosedOrd R tau1 s t <-> ClosedOrd R tau2 s t := by
  have hfwd : forall {a b : ITy}, TyConv interpSig a b ->
      HasKind interpSig [] b .star -> ClosedOrd R a s t -> ClosedOrd R b s t := fun h12 hkb h =>
    And.intro (fterm_hasType_conv h.1 h12 hkb) (And.intro (fterm_hasType_conv h.2.1 h12 hkb)
      (Exists.intro hkb (by cases h.2.2 with | intro hka hco =>
        rw [<- (tyConv_iff_nfBeta_eq hka hkb).mp h12]; exact hco)))
  exact Iff.intro (hfwd hc hk2) (hfwd hc.symm hk1)

/-- Extracting `ClosedCoind R (nfBeta tau hk) s t` from `ClosedOrd R tau s t` for any proof `hk`. -/
theorem closedOrd_to_closedCoind {R : Nat -> Nat -> Prop} {tau : ITy} {s t : ITerm}
    (h : ClosedOrd R tau s t) (hk : HasKind interpSig [] tau .star) :
    ClosedCoind R (nfBeta tau hk) s t := by
  cases h.2.2 with | intro hk' hc => rw [<- (tyConv_iff_nfBeta_eq hk' hk).mp (Conv.refl _)]; exact hc

/-- Exact characterization of `ClosedOrd R` at type `nat`. -/
theorem closedOrd_nat_iff {R : Nat -> Nat -> Prop} {s t : ITerm} :
    ClosedOrd R ITy.nat s t <-> IsClosedITerm s ITy.nat /\ IsClosedITerm t ITy.nat /\ natRel R s t :=
  (closedOrd_iff_closedCoind_of_nf (fun _ hs => by cases hs)).trans closedCoind_nat_iff

/-- **Lemma 4.10 (Part 3, Closed Ground-Observation Characterization):** On closed terms `s, t : tau`,
`ClosedOrd R tau s t` holds iff for every spine `args` of closed terms and closed type constructors
with `applyIArgs s args : nat`, we have `natRel R (applyIArgs s args) (applyIArgs t args)`. -/
theorem lemma4_10_closed_ground_obs_iff {R : Nat -> Nat -> Prop} {tau : ITy} {s t : ITerm}
    (hs : IsClosedITerm s tau) (ht : IsClosedITerm t tau) :
    ClosedOrd R tau s t <->
    forall args : List IArg, IsClosedIArgs args -> IsClosedITerm (applyIArgs s args) ITy.nat ->
      natRel R (applyIArgs s args) (applyIArgs t args) := by
  have hk := fterm_hasType_kind hs
  constructor
  . intro h args hcl hnat
    exact ((lemma4_10_closed_closedElim_iff (nfBeta_hasKind tau hk) (nfBeta_isNormalForm tau hk)).mp
      (closedOrd_to_closedCoind h hk)).2.2 args (closedElim_of_applyIArgs_nat args hk hs hcl hnat)
  . intro h
    refine And.intro hs (And.intro ht (Exists.intro hk ?_))
    rw [lemma4_10_closed_closedElim_iff (nfBeta_hasKind tau hk) (nfBeta_isNormalForm tau hk)]
    have hconv := Conv.of_redStar (nfBeta_redStar tau hk); have hknf := nfBeta_hasKind tau hk
    have hs' := fterm_hasType_conv hs hconv hknf
    exact And.intro hs' (And.intro (fterm_hasType_conv ht hconv hknf)
      (fun args he => h args (closedElim_isClosedIArgs he) (closedElim_apply_isClosed he hs')))

/-- Multi-step reduction on either side preserves `ClosedOrd R`. -/
theorem closedOrd_of_redStar {R : Nat -> Nat -> Prop} {tau : ITy} {s s' t t' : ITerm}
    (hs : IsClosedITerm s tau) (ht : IsClosedITerm t tau) (hrs : IStepStar s s') (hrt : IStepStar t t') :
    ClosedOrd R tau s t <-> ClosedOrd R tau s' t' := by
  have hk := fterm_hasType_kind hs; have hconv := Conv.of_redStar (nfBeta_redStar tau hk)
  have hknf := nfBeta_hasKind tau hk
  have hiff := closedCoind_of_redStar (R := R) hknf (nfBeta_isNormalForm tau hk)
    (fterm_hasType_conv hs hconv hknf) (fterm_hasType_conv ht hconv hknf) hrs hrt
  exact Iff.intro
    (fun h => And.intro (istepStar_preserves_closed hs hrs) (And.intro (istepStar_preserves_closed ht hrt)
      (Exists.intro hk (hiff.mp (closedOrd_to_closedCoind h hk)))))
    (fun h => And.intro hs (And.intro ht (Exists.intro hk (hiff.mpr (closedOrd_to_closedCoind h hk)))))

/-- **Definition 4.9 (Closure `C = gamma o omega`, Czajka & Kop 2019, Section 4.2):** A closing
replacement for contexts `(Delta, Gamma)` assigning a closed type constructor `omega i : k` to
each type variable in `Delta` and a closed preterm `gamma i : omega(ty)` to each term variable in
`Gamma`. -/
structure IClosure (Delta : List Kind) (Gamma : List ITy) : Type where
  -- Closed type constructor substitution for type variables in `Delta`.
  omega : Nat -> ITy
  -- Proof that `omega` maps each type variable in `Delta` to a closed type constructor of matching kind.
  omega_closed : ClosedTyEnv Delta omega
  -- Closed preterm substitution for term variables in `Gamma`.
  gamma : Nat -> IPreterm
  -- Proof that `gamma` maps each term variable `i : ty` in `Gamma` to a closed term of type `tySubst omega ty`.
  gamma_typed : forall i ty, ctxGet Gamma i = some ty ->
    HasType interpSig interpTermSig [] [] (gamma i) (tySubst omega ty)

/-- Apply a closure `C = (omega, gamma)` to a quotient interpretation term `x`. -/
def IClosure.apply {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    (x : ITerm) : ITerm :=
  FTerm.substP C.gamma (FTerm.tySubst C.omega x)

/-- Applying a closure `C : IClosure Delta Gamma` to a well-typed term `Delta; Gamma |- x : sigma`
produces a closed interpretation term of type `tySubst C.omega sigma`. -/
theorem IClosure.apply_isClosed {Delta : List Kind} {Gamma : List ITy}
    (C : IClosure Delta Gamma) {x : ITerm} {sigma : ITy}
    (hx : FTerm.HasType interpSig interpTermSig Delta Gamma x sigma) :
    IsClosedITerm (C.apply x) (tySubst C.omega sigma) := by
  cases hx with
  | intro t ht =>
      rw [ht.1]
      refine Exists.intro (tmSubst C.gamma (tmTySubst C.omega t)) (And.intro rfl ?_)
      have h1 := lemma2_6_tmTySubst ht.2 C.omega_closed
      refine lemma2_6_tmSubst h1 (fun i ty hg => ?_)
      rw [ctxGet_map] at hg
      cases h0 : ctxGet Gamma i with
      | none => rw [h0] at hg; cases hg
      | some ty0 =>
          rw [h0] at hg
          cases Option.some.inj hg
          exact C.gamma_typed i ty0 h0

/-- Canonical computable closure for any well-formed context `(Delta, Gamma)`, mapping each type
variable to `chi interpSig k` and each term variable to `lift (tySubst omega ty) 0`. -/
def defaultClosure (Delta : List Kind) (Gamma : List ITy) (hwf : CtxWF interpSig Delta Gamma) :
    IClosure Delta Gamma where
  omega := fun i => chi interpSig (listGetKind Delta i)
  omega_closed := fun i k hg => by
    dsimp only
    rw [listGetKind_eq_of_ctxGet Delta i k hg]
    exact hasKind_chi k []
  gamma := fun i =>
    match ctxGet Gamma i with
    | some ty => mkLift (tySubst (fun j => chi interpSig (listGetKind Delta j)) ty) (mkNat 0)
    | none => mkNat 0
  gamma_typed := fun i ty hg => by
    simp only [hg]
    have hkt : HasKind interpSig [] (tySubst (fun j => chi interpSig (listGetKind Delta j)) ty) .star :=
      hasKind_tySubst (hwf i ty hg) (fun j k hgj => by
        rw [listGetKind_eq_of_ctxGet Delta j k hgj]; exact hasKind_chi k [])
    exact hasType_mkLift hkt (HasType.const (F := interpTermSig) (InterpSym.natLit 0))

/-- **Definition 4.9 (Open Ordering Relation, Czajka & Kop 2019, Section 4.2):** Two open terms
`s, t` of type `sigma` in context `(Delta, Gamma)` satisfy `OpenOrd R` iff for every closure
`C : IClosure Delta Gamma`, `ClosedOrd R (tySubst C.omega sigma) (C.apply s) (C.apply t)`. -/
def OpenOrd (R : Nat -> Nat -> Prop) (Delta : List Kind) (Gamma : List ITy) (sigma : ITy)
    (s t : ITerm) : Prop :=
  FTerm.HasType interpSig interpTermSig Delta Gamma s sigma /\
  FTerm.HasType interpSig interpTermSig Delta Gamma t sigma /\
  forall C : IClosure Delta Gamma, ClosedOrd R (tySubst C.omega sigma) (C.apply s) (C.apply t)

/-- Open weak ordering `s >=_sigma t` in context `(Delta, Gamma)` (Definition 4.9). -/
abbrev IGe (Delta : List Kind) (Gamma : List ITy) (sigma : ITy) (s t : ITerm) : Prop :=
  OpenOrd (fun n m => m <= n) Delta Gamma sigma s t

/-- Open strict ordering `s >_sigma t` in context `(Delta, Gamma)` (Definition 4.9). -/
abbrev IGt (Delta : List Kind) (Gamma : List ITy) (sigma : ITy) (s t : ITerm) : Prop :=
  OpenOrd (fun n m => m < n) Delta Gamma sigma s t

/-- Open observational equivalence `s approx_sigma t` in context `(Delta, Gamma)` (Definition 4.9). -/
def IEq (Delta : List Kind) (Gamma : List ITy) (sigma : ITy) (s t : ITerm) : Prop :=
  IGe Delta Gamma sigma s t /\ IGe Delta Gamma sigma t s

/-- `OpenOrd R` is invariant under beta-conversion of the type index `sigma`. -/
theorem openOrd_tyConv {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {s1 s2 : ITy} {u v : ITerm} (hc : TyConv interpSig s1 s2)
    (hk1 : HasKind interpSig Delta s1 .star) (hk2 : HasKind interpSig Delta s2 .star) :
    OpenOrd R Delta Gamma s1 u v <-> OpenOrd R Delta Gamma s2 u v := by
  constructor
  . intro h
    refine And.intro (fterm_hasType_conv h.1 hc hk2)
      (And.intro (fterm_hasType_conv h.2.1 hc hk2) (fun C => ?_))
    exact (closedOrd_tyConv (tyConv_tySubst C.omega hc)
      (hasKind_tySubst hk1 C.omega_closed) (hasKind_tySubst hk2 C.omega_closed)).mp (h.2.2 C)
  . intro h
    refine And.intro (fterm_hasType_conv h.1 hc.symm hk1)
      (And.intro (fterm_hasType_conv h.2.1 hc.symm hk1) (fun C => ?_))
    exact (closedOrd_tyConv (tyConv_tySubst C.omega hc)
      (hasKind_tySubst hk1 C.omega_closed) (hasKind_tySubst hk2 C.omega_closed)).mpr (h.2.2 C)

/-- Remark after Definition 4.9: on closed terms and closed types (`Delta = []`, `Gamma = []`),
open ordering `OpenOrd R [] [] sigma s t` coincides with `ClosedOrd R sigma s t`. -/
theorem openOrd_nil_iff_closedOrd {R : Nat -> Nat -> Prop} {sigma : ITy} {s t : ITerm} :
    OpenOrd R [] [] sigma s t <-> ClosedOrd R sigma s t := by
  constructor
  . intro h
    let C0 := defaultClosure [] [] (ctxWF_nil [])
    have hc := h.2.2 C0
    have hks := fterm_hasType_kind h.1
    rw [tySubst_closed (hasKind_nil_isClosedTy hks) C0.omega] at hc
    unfold IClosure.apply at hc
    rw [fterm_substP_tySubst_of_closed h.1 C0.omega C0.gamma] at hc
    rw [fterm_substP_tySubst_of_closed h.2.1 C0.omega C0.gamma] at hc
    exact hc
  . intro h
    refine And.intro h.1 (And.intro h.2.1 (fun C => ?_))
    have hks := fterm_hasType_kind h.1
    rw [tySubst_closed (hasKind_nil_isClosedTy hks) C.omega]
    unfold IClosure.apply
    rw [fterm_substP_tySubst_of_closed h.1 C.omega C.gamma]
    rw [fterm_substP_tySubst_of_closed h.2.1 C.omega C.gamma]
    exact h

/-- **Lemma 4.10 (Full Open Ground-Observation Characterization, Czajka & Kop 2019, Section 4.2):**
For open well-typed terms `s, t : sigma` in `(Delta, Gamma)`, `OpenOrd R Delta Gamma sigma s t`
holds iff for every closure `C` and every spine `args` of closed terms and closed type constructors
with `applyIArgs (C.apply s) args : nat`, we have
`natRel R (applyIArgs (C.apply s) args) (applyIArgs (C.apply t) args)`. -/
theorem lemma4_10_open_ground_obs_iff {R : Nat -> Nat -> Prop} {Delta : List Kind}
    {Gamma : List ITy} {sigma : ITy} {s t : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma) :
    OpenOrd R Delta Gamma sigma s t <->
    forall (C : IClosure Delta Gamma) (args : List IArg),
      IsClosedIArgs args -> IsClosedITerm (applyIArgs (C.apply s) args) ITy.nat ->
      natRel R (applyIArgs (C.apply s) args) (applyIArgs (C.apply t) args) := by
  constructor
  . intro h C args hcl hnat
    exact (lemma4_10_closed_ground_obs_iff (C.apply_isClosed hs) (C.apply_isClosed ht)).mp
      (h.2.2 C) args hcl hnat
  . intro h
    refine And.intro hs (And.intro ht (fun C => ?_))
    exact (lemma4_10_closed_ground_obs_iff (C.apply_isClosed hs) (C.apply_isClosed ht)).mpr (h C)

/-! ## Section 2: Ordering Pair Metatheory and Term-Operation Monotonicity (Lemmas 4.12-4.25) -/

/-- Connective-count size measure on type constructors: number of occurrences of `->` and `forall`
(Lemma 4.12 proof measure, Czajka & Kop 2019, Section 4.2). -/
def connSize {S : TySig} : TyCon S -> Nat
  | .tvar _ => 0
  | .tconst _ => 0
  | .tarr a b => 1 + connSize a + connSize b
  | .tforall _ b => 1 + connSize b
  | .tapp f a => connSize f + connSize a
  | .tlam _ b => connSize b

/-- Every canonical inhabitant `chi S k` has connective size `0`. -/
theorem connSize_chi {S : TySig} : forall k : Kind, connSize (chi S k) = 0
  | .star => rfl
  | .arrow _ k2 => connSize_chi k2

/-- Recognize whether a type constructor is syntactically `chi S k`, returning `some k`. -/
def isChi? {S : TySig} [DecidableEq S.Sym] : TyCon S -> Option Kind
  | .tconst c => if c = S.baseSym then some .star else none
  | .tlam k1 body =>
      match isChi? body with
      | some k2 => some (.arrow k1 k2)
      | none => none
  | _ => none

/-- Soundness of `isChi?`: returning `some k` implies `t = chi S k`. -/
theorem isChi?_eq_some {S : TySig} [DecidableEq S.Sym] :
    forall {t : TyCon S} {k : Kind}, isChi? t = some k -> t = chi S k
  | .tvar _, _, h => by cases h
  | .tconst c, _, h => by
      unfold isChi? at h
      cases hdec : decide (c = S.baseSym) with
      | true => have hc := of_decide_eq_true hdec; subst hc; simp only [ite_true] at h; cases Option.some.inj h; rfl
      | false => have hc := of_decide_eq_false hdec; simp only [hc, ite_false] at h; cases h
  | .tarr _ _, _, h => by cases h
  | .tforall _ _, _, h => by cases h
  | .tapp _ _, _, h => by cases h
  | .tlam k1 body, _, h => by
      simp only [isChi?] at h
      cases hb : isChi? body with
      | none => rw [hb] at h; cases h
      | some k2 => rw [hb] at h; cases Option.some.inj h; exact congrArg (TyCon.tlam k1) (isChi?_eq_some hb)

/-- Completeness of `isChi?`: `isChi? (chi S k) = some k`. -/
theorem isChi?_chi {S : TySig} [DecidableEq S.Sym] :
    forall k : Kind, isChi? (chi S k) = some k
  | .star => by simp [chi, isChi?]
  | .arrow k1 k2 => by simp [chi, isChi?, isChi?_chi k2]

/-- Environment entry for canonical `chi`-substitution: either a renamed variable or a `chi S k`. -/
abbrev ChiEnv : Type := Nat -> Sum Nat Kind

/-- Lift a `ChiEnv` under one type binder. -/
def upChiEnv (env : ChiEnv) : ChiEnv
  | 0 => .inl 0
  | i + 1 =>
      match env i with
      | .inl j => .inl (j + 1)
      | .inr k => .inr k

/-- Convert a `ChiEnv` to an ordinary type substitution `Nat -> TyCon S`. -/
def chiEnvToSub (S : TySig) (env : ChiEnv) (i : Nat) : TyCon S :=
  match env i with
  | .inl j => .tvar j
  | .inr k => chi S k

/-- `upChiEnv` matches `upTySubst` under `chiEnvToSub`. -/
theorem chiEnvToSub_upChiEnv (S : TySig) (env : ChiEnv) :
    chiEnvToSub S (upChiEnv env) = upTySubst (chiEnvToSub S env) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
      simp only [chiEnvToSub, upChiEnv, upTySubst]
      cases env j with
      | inl m => rfl
      | inr k =>
          exact (tyRename_closed (isClosedTy_chi k) (fun x => x + 1)).symm

/-- Direct beta-normalizing `chi`-substitution on beta-normal type constructors: substitutes
`chi S k` and immediately reduces every created redex `chi S (k1 => k2) a ~> chi S k2`. -/
def substChi {S : TySig} [DecidableEq S.Sym] (env : ChiEnv) : TyCon S -> TyCon S
  | .tvar i => chiEnvToSub S env i
  | .tconst c => .tconst c
  | .tarr a b => .tarr (substChi env a) (substChi env b)
  | .tforall k b => .tforall k (substChi (upChiEnv env) b)
  | .tlam k b => .tlam k (substChi (upChiEnv env) b)
  | .tapp f a =>
      let f' := substChi env f
      let a' := substChi env a
      match isChi? f' with
      | some (.arrow _ k2) => chi S k2
      | _ => .tapp f' a'

/-- Congruence of `TyBetaStar` in `.tarr` left position. -/
theorem tyBetaStar_tarrL {S : TySig} {a a' b : TyCon S} (h : TyBetaStar S a a') :
    TyBetaStar S (.tarr a b) (.tarr a' b) := redStar_map TyBeta.tarrL h

/-- Congruence of `TyBetaStar` in `.tarr` right position. -/
theorem tyBetaStar_tarrR {S : TySig} {a b b' : TyCon S} (h : TyBetaStar S b b') :
    TyBetaStar S (.tarr a b) (.tarr a b') := redStar_map TyBeta.tarrR h

/-- Congruence of `TyBetaStar` under `.tforall`. -/
theorem tyBetaStar_tforall {S : TySig} {k : Kind} {b b' : TyCon S} (h : TyBetaStar S b b') :
    TyBetaStar S (.tforall k b) (.tforall k b') := redStar_map TyBeta.tforall h

/-- Congruence of `TyBetaStar` under `.tlam`. -/
theorem tyBetaStar_tlam {S : TySig} {k : Kind} {b b' : TyCon S} (h : TyBetaStar S b b') :
    TyBetaStar S (.tlam k b) (.tlam k b') := redStar_map TyBeta.tlam h

/-- Congruence of `TyBetaStar` in `.tapp` left position. -/
theorem tyBetaStar_tappL {S : TySig} {f f' a : TyCon S} (h : TyBetaStar S f f') :
    TyBetaStar S (.tapp f a) (.tapp f' a) := redStar_map TyBeta.tappL h

/-- Congruence of `TyBetaStar` in `.tapp` right position. -/
theorem tyBetaStar_tappR {S : TySig} {f a a' : TyCon S} (h : TyBetaStar S a a') :
    TyBetaStar S (.tapp f a) (.tapp f a') := redStar_map TyBeta.tappR h

/-- `tySubst (chiEnvToSub S env) t` beta-reduces to `substChi env t`. -/
theorem substChi_tyBetaStar {S : TySig} [DecidableEq S.Sym] :
    forall (t : TyCon S) (env : ChiEnv),
      TyBetaStar S (tySubst (chiEnvToSub S env) t) (substChi env t)
  | .tvar _, _ => RedStar.refl _
  | .tconst _, _ => RedStar.refl _
  | .tarr a b, env =>
      RedStar.trans (tyBetaStar_tarrL (substChi_tyBetaStar a env))
        (tyBetaStar_tarrR (substChi_tyBetaStar b env))
  | .tforall _ b, env => by
      simp only [tySubst, substChi]; rw [<- chiEnvToSub_upChiEnv S env]
      exact tyBetaStar_tforall (substChi_tyBetaStar b (upChiEnv env))
  | .tlam _ b, env => by
      simp only [tySubst, substChi]; rw [<- chiEnvToSub_upChiEnv S env]
      exact tyBetaStar_tlam (substChi_tyBetaStar b (upChiEnv env))
  | .tapp f a, env => by
      simp only [tySubst, substChi]
      have h1 := RedStar.trans (tyBetaStar_tappL (substChi_tyBetaStar f env))
        (tyBetaStar_tappR (substChi_tyBetaStar a env))
      cases hchi : isChi? (substChi env f) with
      | none => exact h1
      | some k => cases k with
        | star => exact h1
        | arrow k1 k2 =>
            rw [isChi?_eq_some hchi] at h1
            exact RedStar.tail h1 (tyBeta_chi_app k1 k2 (substChi env a))

/-- `substChi` preserves beta-normal form and never introduces a non-`chi` lambda head from a
non-lambda beta-normal constructor. -/
theorem substChi_nf_and_shape {S : TySig} [DecidableEq S.Sym] :
    forall (t : TyCon S) (env : ChiEnv),
      IsNormalForm (TyBeta S) t ->
      IsNormalForm (TyBeta S) (substChi env t) /\
      ((forall k b, Ne t (.tlam k b)) ->
        (exists k, substChi env t = chi S k) \/ (forall k b, Ne (substChi env t) (.tlam k b)))
  | .tvar i, env, _ => by
      simp only [substChi, chiEnvToSub]
      cases env i with
      | inl _ => exact And.intro (fun _ hs => by cases hs) (fun _ => Or.inr (fun _ _ h => by cases h))
      | inr k => exact And.intro (chi_isNormalForm k) (fun _ => Or.inl (Exists.intro k rfl))
  | .tconst _, _, _ => And.intro (fun _ hs => by cases hs) (fun _ => Or.inr (fun _ _ h => by cases h))
  | .tarr a b, env, hnf => by
      have ha := substChi_nf_and_shape a env (fun w hw => hnf (.tarr w b) (TyBeta.tarrL hw))
      have hb := substChi_nf_and_shape b env (fun w hw => hnf (.tarr a w) (TyBeta.tarrR hw))
      exact And.intro (fun _ hw => by cases hw with | tarrL hs => exact ha.1 _ hs | tarrR hs => exact hb.1 _ hs)
        (fun _ => Or.inr (fun _ _ h => by cases h))
  | .tforall k b, env, hnf => by
      have hb := substChi_nf_and_shape b (upChiEnv env) (fun w hw => hnf (.tforall k w) (TyBeta.tforall hw))
      exact And.intro (fun _ hw => by cases hw with | tforall hs => exact hb.1 _ hs)
        (fun _ => Or.inr (fun _ _ h => by cases h))
  | .tlam k b, env, hnf => by
      have hb := substChi_nf_and_shape b (upChiEnv env) (fun w hw => hnf (.tlam k w) (TyBeta.tlam hw))
      exact And.intro (fun _ hw => by cases hw with | tlam hs => exact hb.1 _ hs)
        (fun hnolam => False.elim (hnolam k b rfl))
  | .tapp f a, env, hnf => by
      have hnolam_f : forall k b, Ne f (.tlam k b) := fun k b h => by
        subst h; exact hnf (tySubst1 b a) (TyBeta.beta k b a)
      have hf := substChi_nf_and_shape f env (fun w hw => hnf (.tapp w a) (TyBeta.tappL hw))
      have ha := substChi_nf_and_shape a env (fun w hw => hnf (.tapp f w) (TyBeta.tappR hw))
      simp only [substChi]
      cases hf.2 hnolam_f with
      | inl hchi => cases hchi with | intro k hk =>
          rw [hk, isChi?_chi k]
          cases k with
          | star =>
              exact And.intro
                (fun _ hw => by
                  cases hw with
                  | tappL hs => exact chi_isNormalForm .star _ hs
                  | tappR hs => exact ha.1 _ hs)
                (fun _ => Or.inr (fun _ _ h => by cases h))
          | arrow _ k2 => exact And.intro (chi_isNormalForm k2) (fun _ => Or.inl (Exists.intro k2 rfl))
      | inr hnl =>
          have hnf_app : IsNormalForm (TyBeta S) (.tapp (substChi env f) (substChi env a)) := by
            intro w hw; generalize hu : substChi env f = u at hw
            cases hw with
            | beta k0 b0 _ => exact hnl k0 b0 hu
            | tappL hs => rw [<- hu] at hs; exact hf.1 _ hs
            | tappR hs => exact ha.1 _ hs
          cases isChi? (substChi env f) with
          | none => exact And.intro hnf_app (fun _ => Or.inr (fun _ _ h => by cases h))
          | some k => cases k with
            | star => exact And.intro hnf_app (fun _ => Or.inr (fun _ _ h => by cases h))
            | arrow _ k2 => exact And.intro (chi_isNormalForm k2) (fun _ => Or.inl (Exists.intro k2 rfl))

/-- `substChi` never increases `connSize`. -/
theorem connSize_substChi_le {S : TySig} [DecidableEq S.Sym] :
    forall (t : TyCon S) (env : ChiEnv), connSize (substChi env t) <= connSize t
  | .tvar i, env => by
      simp only [substChi, chiEnvToSub, connSize]
      cases env i with | inl _ => exact Nat.le_refl 0 | inr k => rw [connSize_chi]; exact Nat.le_refl 0
  | .tconst _, _ => Nat.le_refl 0
  | .tarr a b, env => by
      simp only [substChi, connSize]
      have ha := connSize_substChi_le a env; have hb := connSize_substChi_le b env; omega
  | .tforall _ b, env => by
      simp only [substChi, connSize]; have hb := connSize_substChi_le b (upChiEnv env); omega
  | .tlam _ b, env => connSize_substChi_le b (upChiEnv env)
  | .tapp f a, env => by
      simp only [substChi]
      have hf := connSize_substChi_le f env; have ha := connSize_substChi_le a env
      cases isChi? (substChi env f) with
      | none => simp only [connSize]; omega
      | some k =>
          cases k with
          | star => simp only [connSize]; omega
          | arrow _ k2 => rw [connSize_chi k2]; exact Nat.zero_le _

/-- Key size inequality for Lemma 4.12 and Lemma 4.23: substituting `chi interpSig k` into a
beta-normal type `rho` and beta-normalizing never increases `connSize`. -/
theorem connSize_nfBeta_tySubst1_chi_le {rho : ITy} {k : Kind}
    (hkr : HasKind interpSig [k] rho .star) (hnfr : IsNormalForm (TyBeta interpSig) rho) :
    connSize (nfBeta (tySubst1 rho (chi interpSig k)) (hasKind_tySubst1 hkr (hasKind_chi k []))) <=
    connSize rho := by
  letI : DecidableEq interpSig.Sym := inferInstanceAs (DecidableEq InterpTySym)
  let env0 : ChiEnv := fun i => match i with | 0 => .inr k | j + 1 => .inl j
  have hsub : chiEnvToSub interpSig env0 = consTy (chi interpSig k) TyCon.tvar := by funext i; cases i <;> rfl
  have hred : TyBetaStar interpSig (tySubst1 rho (chi interpSig k)) (substChi env0 rho) := by
    unfold tySubst1; rw [<- hsub]; exact substChi_tyBetaStar rho env0
  rw [(nfBeta_unique (hasKind_tySubst1 hkr (hasKind_chi k []))
    (And.intro hred (substChi_nf_and_shape rho env0 hnfr).1)).symm]
  exact connSize_substChi_le rho env0

/-- Every closed well-kinded type `sigma : *` has an inhabited set `I^f_sigma` of final
interpretation terms, witnessed by the unique normal form of `ITerm.lift sigma (ITerm.natLit 0)`. -/
theorem exists_finalITerm_of_hasKind {sigma : ITy} (hk : HasKind interpSig [] sigma .star) :
    exists q : ITerm, IsFinalITerm q sigma := by
  cases lemma4_5_closed_normalForm (isClosedITerm_lift hk (isClosedITerm_natLit 0)) with
  | intro q hq => exact Exists.intro q (And.intro hq.2.1 hq.1.2)

/-- Well-foundedness pullback along a monotone map `f : alpha -> beta`. -/
theorem wf_pullback {alpha beta : Type} {R1 : alpha -> alpha -> Prop} {R2 : beta -> beta -> Prop}
    (f : alpha -> beta) (hwf : WellFounded R2) (hmono : forall x y, R1 x y -> R2 (f x) (f y)) :
    WellFounded R1 := by
  have hgen : forall y, Acc R2 y -> forall x, f x = y -> Acc R1 x := by
    intro y hy
    induction hy with | intro _ _ ih =>
      intro x hx; subst hx
      exact Acc.intro x (fun x' hx' => ih (f x') (hmono x' x hx') x' rfl)
  exact WellFounded.intro (fun x => hgen (f x) (hwf.apply (f x)) x rfl)

/-- Well-foundedness of `ClosedCoind (fun n m => m < n) tau` for every closed beta-normal `tau`,
proved by strong induction on `connSize tau` (core of Lemma 4.12). -/
theorem closedCoind_gt_wf_aux :
    forall (bound : Nat) (tau : ITy),
      HasKind interpSig [] tau .star -> IsNormalForm (TyBeta interpSig) tau -> connSize tau <= bound ->
      WellFounded (fun b a => ClosedCoind (fun n m => m < n) tau a b) := by
  intro bound
  refine Nat.strongRecOn (motive := fun b => forall tau,
    HasKind interpSig [] tau .star -> IsNormalForm (TyBeta interpSig) tau -> connSize tau <= b ->
    WellFounded (fun x y => ClosedCoind (fun n m => m < n) tau y x)) bound (fun n ih tau hkt hnft hle => ?_)
  cases lemma4_11_closed_nf_interpType hkt hnft with
  | inl hnat =>
      subst hnat
      have hacc : forall (k : Nat) (u : ITerm),
          (forall m, HasNormalForm IStep u (ITerm.natLit m) -> m <= k) ->
          Acc (fun b a => ClosedCoind (fun x y => y < x) ITy.nat a b) u := by
        intro k
        induction k with
        | zero =>
            intro u hu; refine Acc.intro u (fun v hv => ?_)
            cases (closedCoind_nat_iff.mp hv).2.2 with | intro a ha => cases ha with | intro b hb =>
              have := hu a hb.1; omega
        | succ k ihk =>
            intro u hu; refine Acc.intro u (fun v hv => ?_)
            have hvn := closedCoind_nat_iff.mp hv
            cases hvn.2.2 with | intro a ha => cases ha with | intro b hb =>
              have := hu a hb.1
              exact ihk v (fun m hm => by have := hasNormalForm_natLit_unique hvn.2.1 hm hb.2.1; omega)
      refine WellFounded.intro (fun s => Acc.intro s (fun v hv => ?_))
      have hvn := closedCoind_nat_iff.mp hv
      cases czajka19_closed_nat_evaluates_to_unique_numeral hvn.2.1 with | intro k hk =>
        exact hacc k v (fun m hm => by have := hasNormalForm_natLit_unique hvn.2.1 hm hk.1; omega)
  | inr hrest =>
      cases hrest with
      | inl harr => cases harr with | intro a ha => cases ha with | intro b hb =>
          subst hb; cases hkt with | tarr hka hkb =>
            have hnfa : IsNormalForm (TyBeta interpSig) a := fun w hw => hnft (.tarr w b) (TyBeta.tarrL hw)
            have hnfb : IsNormalForm (TyBeta interpSig) b := fun w hw => hnft (.tarr a w) (TyBeta.tarrR hw)
            have hlt : connSize b < n := by simp only [connSize] at hle; omega
            cases exists_finalITerm_of_hasKind hka with | intro q hq =>
              exact wf_pullback (fun x => FTerm.app x q) (ih (connSize b) hlt b hkb hnfb (Nat.le_refl _))
                (fun _ _ h => ((closedCoind_tarr_iff hka hkb hnfa hnfb).mp h).2.2 q hq)
      | inr hfa => cases hfa with | intro k hk => cases hk with | intro rho hrho =>
          subst hrho; cases hkt with | tforall hkr =>
            have hnfr : IsNormalForm (TyBeta interpSig) rho := fun w hw => hnft (.tforall k w) (TyBeta.tforall hw)
            have hphi := hasKind_chi (S := interpSig) k []
            let tau' := nfBeta (tySubst1 rho (chi interpSig k)) (hasKind_tySubst1 hkr hphi)
            have hlt : connSize tau' < n := by
              have h1 := connSize_nfBeta_tySubst1_chi_le hkr hnfr
              simp only [connSize] at hle; dsimp only [tau']; omega
            exact wf_pullback (fun x => FTerm.tapp x (chi interpSig k))
              (ih (connSize tau') hlt tau' (nfBeta_hasKind _ _) (nfBeta_isNormalForm _ _) (Nat.le_refl _))
              (fun _ _ h => ((closedCoind_tforall_iff hkr hnfr).mp h).2.2 (chi interpSig k) hphi)

/-- **Lemma 4.12 (Closed Form, Czajka & Kop 2019, Section 4.2):** For every closed type `tau : *`,
the strict closed ordering `ClosedIGt tau` is well-founded (`b < a` iff `ClosedIGt tau a b`). -/
theorem lemma4_12_closedIGt_wf {tau : ITy} (hk : HasKind interpSig [] tau .star) :
    WellFounded (fun b a => ClosedIGt tau a b) :=
  wf_pullback id
    (closedCoind_gt_wf_aux (connSize (nfBeta tau hk)) (nfBeta tau hk)
      (nfBeta_hasKind tau hk) (nfBeta_isNormalForm tau hk) (Nat.le_refl _))
    (fun _ _ h => closedOrd_to_closedCoind h hk)

/-- **Lemma 4.12 (Open Form, Czajka & Kop 2019, Section 4.2):** For every well-formed context
`(Delta, Gamma)` and type `sigma : *`, the strict ordering `IGt Delta Gamma sigma` is well-founded. -/
theorem lemma4_12_igt_wellFounded {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    (hwf : CtxWF interpSig Delta Gamma) (hks : HasKind interpSig Delta sigma .star) :
    WellFounded (fun b a => IGt Delta Gamma sigma a b) :=
  let C0 := defaultClosure Delta Gamma hwf
  wf_pullback C0.apply (lemma4_12_closedIGt_wf (hasKind_tySubst hks C0.omega_closed)) (fun _ _ h => h.2.2 C0)

/-- Generic composition principle for `ClosedOrd` along any compatible ground relations
`R1, R2, R3` on `Nat` (unifies Lemmas 4.13 and 4.15). -/
theorem closedOrd_comp {R1 R2 R3 : Nat -> Nat -> Prop}
    (hcomp : forall a b c, R1 a b -> R2 b c -> R3 a c)
    {tau : ITy} {s1 s2 s3 : ITerm}
    (h12 : ClosedOrd R1 tau s1 s2) (h23 : ClosedOrd R2 tau s2 s3) :
    ClosedOrd R3 tau s1 s3 := by
  rw [lemma4_10_closed_ground_obs_iff h12.1 h23.2.1]
  intro args hcl hnat1
  have hk := fterm_hasType_kind h12.1
  have he := closedElim_of_applyIArgs_nat args hk h12.1 hcl hnat1
  have hnat2 := closedElim_apply_isClosed he
    (fterm_hasType_conv h12.2.1 (Conv.of_redStar (nfBeta_redStar tau hk)) (nfBeta_hasKind tau hk))
  have hr1 := (lemma4_10_closed_ground_obs_iff h12.1 h12.2.1).mp h12 args hcl hnat1
  have hr2 := (lemma4_10_closed_ground_obs_iff h23.1 h23.2.1).mp h23 args hcl hnat2
  cases hr1 with | intro n1 hn1 => cases hn1 with | intro n2 hn2 =>
    cases hr2 with | intro n2' hn2' => cases hn2' with | intro n3 hn3 =>
      have heq : n2 = n2' := hasNormalForm_natLit_unique hnat2 hn2.2.1 hn3.1
      subst heq
      exact Exists.intro n1 (Exists.intro n3
        (And.intro hn2.1 (And.intro hn3.2.1 (hcomp n1 n2 n3 hn2.2.2 hn3.2.2))))

/-- Generic composition principle for `OpenOrd` along compatible ground relations on `Nat`. -/
theorem openOrd_comp {R1 R2 R3 : Nat -> Nat -> Prop}
    (hcomp : forall a b c, R1 a b -> R2 b c -> R3 a c)
    {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s1 s2 s3 : ITerm}
    (h12 : OpenOrd R1 Delta Gamma sigma s1 s2) (h23 : OpenOrd R2 Delta Gamma sigma s2 s3) :
    OpenOrd R3 Delta Gamma sigma s1 s3 :=
  And.intro h12.1 (And.intro h23.2.1 (fun C => closedOrd_comp hcomp (h12.2.2 C) (h23.2.2 C)))

/-- **Lemma 4.13 (Transitivity of `>=`, Czajka & Kop 2019, Section 4.2):** `IGe` is transitive. -/
theorem lemma4_13_ige_trans {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s1 s2 s3 : ITerm}
    (h12 : IGe Delta Gamma sigma s1 s2) (h23 : IGe Delta Gamma sigma s2 s3) :
    IGe Delta Gamma sigma s1 s3 :=
  openOrd_comp (R1 := fun n m => m <= n) (R2 := fun n m => m <= n) (R3 := fun n m => m <= n)
    (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) h12 h23

/-- **Lemma 4.13 (Transitivity of `>`, Czajka & Kop 2019, Section 4.2):** `IGt` is transitive. -/
theorem lemma4_13_igt_trans {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s1 s2 s3 : ITerm}
    (h12 : IGt Delta Gamma sigma s1 s2) (h23 : IGt Delta Gamma sigma s2 s3) :
    IGt Delta Gamma sigma s1 s3 :=
  openOrd_comp (R1 := fun n m => m < n) (R2 := fun n m => m < n) (R3 := fun n m => m < n)
    (fun _ _ _ h1 h2 => Nat.lt_trans h2 h1) h12 h23

/-- **Lemma 4.14 (Closed Reflexivity of `>=`):** Every closed term satisfies `ClosedIGe tau s s`. -/
theorem closedIGe_refl {tau : ITy} {s : ITerm} (hs : IsClosedITerm s tau) :
    ClosedIGe tau s s := by
  unfold ClosedIGe
  rw [lemma4_10_closed_ground_obs_iff hs hs]
  intro args _ hnat
  cases czajka19_closed_nat_evaluates_to_unique_numeral hnat with
  | intro n hn => exact Exists.intro n (Exists.intro n (And.intro hn.1 (And.intro hn.1 (Nat.le_refl n))))

/-- **Lemma 4.14 (Reflexivity of `>=`, Czajka & Kop 2019, Section 4.2):** Every well-typed term
satisfies `IGe Delta Gamma sigma s s`. -/
theorem lemma4_14_ige_refl {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma) :
    IGe Delta Gamma sigma s s :=
  And.intro hs (And.intro hs (fun C => closedIGe_refl (C.apply_isClosed hs)))

/-- Reflexivity of observational equivalence `IEq`. -/
theorem ieq_refl {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma) :
    IEq Delta Gamma sigma s s :=
  And.intro (lemma4_14_ige_refl hs) (lemma4_14_ige_refl hs)

/-- Symmetry of observational equivalence `IEq`. -/
theorem ieq_symm {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s t : ITerm}
    (h : IEq Delta Gamma sigma s t) : IEq Delta Gamma sigma t s :=
  And.intro h.2 h.1

/-- Transitivity of observational equivalence `IEq`. -/
theorem ieq_trans {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s1 s2 s3 : ITerm}
    (h12 : IEq Delta Gamma sigma s1 s2) (h23 : IEq Delta Gamma sigma s2 s3) :
    IEq Delta Gamma sigma s1 s3 :=
  And.intro (lemma4_13_ige_trans h12.1 h23.1) (lemma4_13_ige_trans h23.2 h12.2)

/-- **Lemma 4.15 (Compatibility `> . >= <= >`, Czajka & Kop 2019, Section 4.2).** -/
theorem lemma4_15_compat_gt_ge {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s1 s2 s3 : ITerm}
    (h12 : IGt Delta Gamma sigma s1 s2) (h23 : IGe Delta Gamma sigma s2 s3) :
    IGt Delta Gamma sigma s1 s3 :=
  openOrd_comp (R1 := fun n m => m < n) (R2 := fun n m => m <= n) (R3 := fun n m => m < n)
    (fun _ _ _ h1 h2 => Nat.lt_of_le_of_lt h2 h1) h12 h23

/-- **Lemma 4.15 (Compatibility `>= . > <= >`, Czajka & Kop 2019, Section 4.2).** -/
theorem lemma4_15_compat_ge_gt {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s1 s2 s3 : ITerm}
    (h12 : IGe Delta Gamma sigma s1 s2) (h23 : IGt Delta Gamma sigma s2 s3) :
    IGt Delta Gamma sigma s1 s3 :=
  openOrd_comp (R1 := fun n m => m <= n) (R2 := fun n m => m < n) (R3 := fun n m => m < n)
    (fun _ _ _ h1 h2 => Nat.lt_of_lt_of_le h2 h1) h12 h23

/-- **Lemma 4.16 (Closed Form):** Strict ordering implies weak ordering (`>^0 <= >=^0`). -/
theorem closedIGt_implies_closedIGe {tau : ITy} {s t : ITerm} (h : ClosedIGt tau s t) :
    ClosedIGe tau s t :=
  And.intro h.1 (And.intro h.2.1 (by
    cases h.2.2 with
    | intro hk hc => exact Exists.intro hk (closedCoind_mono (fun _ _ hlt => Nat.le_of_lt hlt) hc)))

/-- **Lemma 4.16 (Czajka & Kop 2019, Section 4.2):** Strict ordering implies weak ordering
(`> <= >=`). -/
theorem lemma4_16_igt_implies_ige {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t : ITerm} (h : IGt Delta Gamma sigma s t) : IGe Delta Gamma sigma s t :=
  And.intro h.1 (And.intro h.2.1 (fun C => closedIGt_implies_closedIGe (h.2.2 C)))

/-- Applying a closure `C` preserves one-step reduction `IStep`. -/
theorem istep_closure_apply {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    {s t : ITerm} (h : IStep s t) : IStep (C.apply s) (C.apply t) := by
  cases h with
  | intro s0 hs0 =>
      cases hs0 with
      | intro t0 ht0 =>
          rw [ht0.1, ht0.2.1]
          exact istep_of_pstep (pstep_tmSubst C.gamma (pstep_tmTySubst C.omega ht0.2.2))

/-- Applying a closure `C` preserves multi-step reduction `IStepStar`. -/
theorem istepStar_closure_apply {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    {s t : ITerm} (h : IStepStar s t) : IStepStar (C.apply s) (C.apply t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (istep_closure_apply C hstep)

/-- Multi-step reduction on closed terms implies closed observational equivalence `ClosedIEq`. -/
theorem istepStar_implies_closedIEq {tau : ITy} {s t : ITerm}
    (hs : IsClosedITerm s tau) (hred : IStepStar s t) : ClosedIEq tau s t := by
  have ht := istepStar_preserves_closed hs hred
  have h1 : ClosedIGe tau s t :=
    (closedOrd_of_redStar hs ht hred (RedStar.refl t)).mpr (closedIGe_refl ht)
  have h2 : ClosedIGe tau t s :=
    (closedOrd_of_redStar ht hs (RedStar.refl t) hred).mpr (closedIGe_refl ht)
  exact And.intro h1 h2

/-- **Lemma 4.17 (One-Step Form, Czajka & Kop 2019, Section 4.2):** If `t ~> s` then `t approx s`. -/
theorem lemma4_17_istep_implies_ieq {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t : ITerm} (hwf : CtxWF interpSig Delta Gamma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma) (hstep : IStep t s) :
    IEq Delta Gamma sigma t s := by
  have hs := lemma4_3_istep_subject_reduction ht hstep hwf
  refine And.intro (And.intro ht (And.intro hs (fun C => ?_)))
    (And.intro hs (And.intro ht (fun C => ?_)))
  . exact (istepStar_implies_closedIEq (C.apply_isClosed ht)
      (RedStar.single (istep_closure_apply C hstep))).1
  . exact (istepStar_implies_closedIEq (C.apply_isClosed ht)
      (RedStar.single (istep_closure_apply C hstep))).2

/-- **Lemma 4.17 (Multi-Step Form):** If `t ~>^* s` then `t approx s`. -/
theorem lemma4_17_istepStar_implies_ieq {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t : ITerm} (hwf : CtxWF interpSig Delta Gamma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma) (hred : IStepStar t s) :
    IEq Delta Gamma sigma t s := by
  have hs := istepStar_subject_reduction ht hred hwf
  refine And.intro (And.intro ht (And.intro hs (fun C => ?_)))
    (And.intro hs (And.intro ht (fun C => ?_)))
  . exact (istepStar_implies_closedIEq (C.apply_isClosed ht) (istepStar_closure_apply C hred)).1
  . exact (istepStar_implies_closedIEq (C.apply_isClosed ht) (istepStar_closure_apply C hred)).2

/-- **Lemma 4.18 (Step Compatibility, Czajka & Kop 2019, Section 4.2):** Both `IGe` and `IGt` are
preserved by forward or backward `IStepStar` reduction on either side. -/
theorem lemma4_18_step_compat {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    (hwf : CtxWF interpSig Delta Gamma) :
    (forall {t t' s : ITerm}, IGe Delta Gamma sigma t s ->
      (IStepStar t t' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma t' sigma /\ IStepStar t' t)) ->
      IGe Delta Gamma sigma t' s) /\
    (forall {t s s' : ITerm}, IGe Delta Gamma sigma t s ->
      (IStepStar s s' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma s' sigma /\ IStepStar s' s)) ->
      IGe Delta Gamma sigma t s') /\
    (forall {t t' s : ITerm}, IGt Delta Gamma sigma t s ->
      (IStepStar t t' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma t' sigma /\ IStepStar t' t)) ->
      IGt Delta Gamma sigma t' s) /\
    (forall {t s s' : ITerm}, IGt Delta Gamma sigma t s ->
      (IStepStar s s' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma s' sigma /\ IStepStar s' s)) ->
      IGt Delta Gamma sigma t s') :=
  And.intro (fun h hred => hred.elim
      (fun hf => lemma4_13_ige_trans (lemma4_17_istepStar_implies_ieq hwf h.1 hf).2 h)
      (fun hb => lemma4_13_ige_trans (lemma4_17_istepStar_implies_ieq hwf hb.1 hb.2).1 h))
    (And.intro (fun h hred => hred.elim
      (fun hf => lemma4_13_ige_trans h (lemma4_17_istepStar_implies_ieq hwf h.2.1 hf).1)
      (fun hb => lemma4_13_ige_trans h (lemma4_17_istepStar_implies_ieq hwf hb.1 hb.2).2))
    (And.intro (fun h hred => hred.elim
      (fun hf => lemma4_15_compat_ge_gt (lemma4_17_istepStar_implies_ieq hwf h.1 hf).2 h)
      (fun hb => lemma4_15_compat_ge_gt (lemma4_17_istepStar_implies_ieq hwf hb.1 hb.2).1 h))
      (fun h hred => hred.elim
      (fun hf => lemma4_15_compat_gt_ge h (lemma4_17_istepStar_implies_ieq hwf h.2.1 hf).1)
      (fun hb => lemma4_15_compat_gt_ge h (lemma4_17_istepStar_implies_ieq hwf hb.1 hb.2).2))))

/-- **Corollary 4.19 (Normal-Form Invariance, Czajka & Kop 2019, Section 4.2):** For `R` in
`{>=, >, approx}`, `s R t` iff `s_nf R t_nf` for the normal forms `s_nf, t_nf` of `s, t`. -/
theorem corollary4_19_nf_iff {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t s_nf t_nf : ITerm} (hwf : CtxWF interpSig Delta Gamma)
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma)
    (hsnf : HasNormalForm IStep s s_nf) (htnf : HasNormalForm IStep t t_nf) :
    (IGe Delta Gamma sigma s t <-> IGe Delta Gamma sigma s_nf t_nf) /\
    (IGt Delta Gamma sigma s t <-> IGt Delta Gamma sigma s_nf t_nf) /\
    (IEq Delta Gamma sigma s t <-> IEq Delta Gamma sigma s_nf t_nf) := by
  have hs' := lemma4_17_istepStar_implies_ieq hwf hs hsnf.1
  have ht' := lemma4_17_istepStar_implies_ieq hwf ht htnf.1
  have hge := Iff.intro (fun h => lemma4_13_ige_trans hs'.2 (lemma4_13_ige_trans h ht'.1))
    (fun h => lemma4_13_ige_trans hs'.1 (lemma4_13_ige_trans h ht'.2))
  have hgt := Iff.intro (fun h => lemma4_15_compat_ge_gt hs'.2 (lemma4_15_compat_gt_ge h ht'.1))
    (fun h => lemma4_15_compat_ge_gt hs'.1 (lemma4_15_compat_gt_ge h ht'.2))
  have hrev := Iff.intro (fun h => lemma4_13_ige_trans ht'.2 (lemma4_13_ige_trans h hs'.1))
    (fun h => lemma4_13_ige_trans ht'.1 (lemma4_13_ige_trans h hs'.2))
  exact And.intro hge (And.intro hgt
    (Iff.intro (fun h => And.intro (hge.mp h.1) (hrev.mp h.2)) (fun h => And.intro (hge.mpr h.1) (hrev.mpr h.2))))

/-- Two-step arrow reduction for `binOp`: `(op_{a -> b} t1 t2) . s ~>* op_b (t1 . s) (t2 . s)`. -/
theorem istepStar_binOp_app (op : BinOp) (a b : ITy) (t1 t2 s : ITerm) :
    IStepStar (FTerm.app (ITerm.binOp op (.tarr a b) t1 t2) s)
      (ITerm.binOp op b (FTerm.app t1 s) (FTerm.app t2 s)) := by
  have h1 := istep_appL s (istep_binOpArr op t1 t2 (Conv.refl (TyCon.tarr a b)))
  have hsub : FTerm.tmSubst1 (ITerm.binOp op b (FTerm.app (FTerm.tmShift t1) (FTerm.var 0))
      (FTerm.app (FTerm.tmShift t2) (FTerm.var 0))) s =
      ITerm.binOp op b (FTerm.app t1 s) (FTerm.app t2 s) := by
    rw [fterm_tmSubst1_binOp, fterm_tmSubst1_app, fterm_tmSubst1_app,
      fterm_tmSubst1_tmShift, fterm_tmSubst1_tmShift, fterm_tmSubst1_var0]
  exact RedStar.tail (RedStar.single h1) (by rw [<- hsub]; exact istep_betaTm a _ s)

/-- Two-step universal reduction for `binOp`:
`(op_{forall k. r} t1 t2) * phi ~>* op_{r[0:=phi]} (t1 * phi) (t2 * phi)`. -/
theorem istepStar_binOp_tapp (op : BinOp) (k : Kind) (rho phi : ITy) (t1 t2 : ITerm) :
    IStepStar (FTerm.tapp (ITerm.binOp op (.tforall k rho) t1 t2) phi)
      (ITerm.binOp op (tySubst1 rho phi) (FTerm.tapp t1 phi) (FTerm.tapp t2 phi)) := by
  have h1 := istep_tappL phi (istep_binOpForall op t1 t2 (Conv.refl (TyCon.tforall k rho)))
  have hsub : FTerm.tmTySubst1 (ITerm.binOp op rho (FTerm.tapp (FTerm.tmTyShift t1) (.tvar 0))
      (FTerm.tapp (FTerm.tmTyShift t2) (.tvar 0))) phi =
      ITerm.binOp op (tySubst1 rho phi) (FTerm.tapp t1 phi) (FTerm.tapp t2 phi) := by
    rw [fterm_tmTySubst1_binOp, fterm_tmTySubst1_tapp, fterm_tmTySubst1_tapp,
      fterm_tmTySubst1_tmTyShift, fterm_tmTySubst1_tmTyShift]; rfl
  exact RedStar.tail (RedStar.single h1) (by rw [<- hsub]; exact istep_betaTy k _ phi)

/-- Two-step arrow reduction for `lift`: `(lift_{a -> b} t) . s ~>* lift_b t`. -/
theorem istepStar_lift_app (a b : ITy) (t s : ITerm) :
    IStepStar (FTerm.app (ITerm.lift (.tarr a b) t) s) (ITerm.lift b t) := by
  have h1 := istep_appL s (istep_liftArr t (Conv.refl (TyCon.tarr a b)))
  have hsub : FTerm.tmSubst1 (ITerm.lift b (FTerm.tmShift t)) s = ITerm.lift b t := by
    rw [fterm_tmSubst1_lift, fterm_tmSubst1_tmShift]
  exact RedStar.tail (RedStar.single h1) (by rw [<- hsub]; exact istep_betaTm a _ s)

/-- Two-step universal reduction for `lift`: `(lift_{forall k. r} t) * phi ~>* lift_{r[0:=phi]} t`. -/
theorem istepStar_lift_tapp (k : Kind) (rho phi : ITy) (t : ITerm) :
    IStepStar (FTerm.tapp (ITerm.lift (.tforall k rho) t) phi) (ITerm.lift (tySubst1 rho phi) t) := by
  have h1 := istep_tappL phi (istep_liftForall t (Conv.refl (TyCon.tforall k rho)))
  have hsub : FTerm.tmTySubst1 (ITerm.lift rho (FTerm.tmTyShift t)) phi = ITerm.lift (tySubst1 rho phi) t := by
    rw [fterm_tmTySubst1_lift, fterm_tmTySubst1_tmTyShift]
  exact RedStar.tail (RedStar.single h1) (by rw [<- hsub]; exact istep_betaTy k _ phi)

/-- Key spine reduction law for `lift`: applying any `ClosedElim tau args` spine to
`ITerm.lift tau n` reduces under `IStepStar` directly to `n`. -/
theorem istepStar_applyIArgs_lift :
    forall {tau : ITy} {args : List IArg}, ClosedElim tau args -> forall (n : ITerm),
      IStepStar (applyIArgs (ITerm.lift tau n) args) n
  | _, _, .nat, n => RedStar.single (istep_liftNat n (Conv.refl ITy.nat))
  | _, _, .app (a := a) (b := b) (q := q) _ hrest, n =>
      RedStar.trans (istepStar_applyIArgs (istepStar_lift_app a b n q) _) (istepStar_applyIArgs_lift hrest n)
  | _, _, .tapp (k := k) (rho := rho) (phi := phi) hbody hphi hrest, n => by
      have hconv := iterm_lift_tyConv (Conv.of_redStar (nfBeta_redStar _ (hasKind_tySubst1 hbody hphi))) n
      have hstep := istepStar_lift_tapp k rho phi n
      rw [hconv] at hstep
      exact RedStar.trans (istepStar_applyIArgs hstep _) (istepStar_applyIArgs_lift hrest n)

/-- Key spine reduction law for `binOp`: applying any `ClosedElim tau args` spine to
`ITerm.binOp op tau s t` reduces under `IStepStar` to
`ITerm.binOp op ITy.nat (applyIArgs s args) (applyIArgs t args)`. -/
theorem istepStar_applyIArgs_binOp (op : BinOp) :
    forall {tau : ITy} {args : List IArg}, ClosedElim tau args -> forall (s t : ITerm),
      IStepStar (applyIArgs (ITerm.binOp op tau s t) args)
        (ITerm.binOp op ITy.nat (applyIArgs s args) (applyIArgs t args))
  | _, _, .nat, _, _ => RedStar.refl _
  | _, _, .app (a := a) (b := b) (q := q) _ hrest, s, t =>
      RedStar.trans (istepStar_applyIArgs (istepStar_binOp_app op a b s t q) _)
        (istepStar_applyIArgs_binOp op hrest (FTerm.app s q) (FTerm.app t q))
  | _, _, .tapp (k := k) (rho := rho) (phi := phi) hbody hphi hrest, s, t => by
      have hconv := iterm_binOp_tyConv op (Conv.of_redStar (nfBeta_redStar _ (hasKind_tySubst1 hbody hphi)))
        (FTerm.tapp s phi) (FTerm.tapp t phi)
      have hstep := istepStar_binOp_tapp op k rho phi s t
      rw [hconv] at hstep
      exact RedStar.trans (istepStar_applyIArgs hstep _)
        (istepStar_applyIArgs_binOp op hrest (FTerm.tapp s phi) (FTerm.tapp t phi))

/-- **Example 4.20 (Czajka & Kop 2019, Section 4.2):** For variable `x : nat -> nat`,
`x + lift_{nat -> nat}(1) >_{nat -> nat} x`. -/
theorem example4_20_x_plus_lift1_gt_x :
    IGt [] [.tarr ITy.nat ITy.nat] (.tarr ITy.nat ITy.nat)
      (ITerm.binOp .plus (.tarr ITy.nat ITy.nat) (FTerm.var 0)
        (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1))) (FTerm.var 0) := by
  have hk_arr : HasKind interpSig [] (.tarr ITy.nat ITy.nat) .star :=
    HasKind.tarr (HasKind.tconst (S := interpSig) InterpTySym.nat)
      (HasKind.tconst (S := interpSig) InterpTySym.nat)
  have hx : FTerm.HasType interpSig interpTermSig [] [.tarr ITy.nat ITy.nat] (FTerm.var 0) (.tarr ITy.nat ITy.nat) :=
    Exists.intro (.var 0) (And.intro rfl (HasType.var rfl hk_arr))
  have h1 : FTerm.HasType interpSig interpTermSig [] [.tarr ITy.nat ITy.nat] (ITerm.natLit 1) ITy.nat :=
    Exists.intro (mkNat 1) (And.intro rfl (HasType.const (F := interpTermSig) (.natLit 1)))
  have hlhs := fterm_hasType_binOp (op := .plus) hk_arr hx (fterm_hasType_lift hk_arr h1)
  refine And.intro hlhs (And.intro hx (fun C => ?_))
  have hcs := C.apply_isClosed hx; have hcl := C.apply_isClosed hlhs
  rw [lemma4_10_closed_ground_obs_iff hcl hcs]
  intro args hcl_args hnat_lhs
  have he := closedElim_of_applyIArgs_nat args (fterm_hasType_kind hcl) hcl hcl_args hnat_lhs
  have hnf_arr : nfBeta (tySubst C.omega (.tarr ITy.nat ITy.nat)) (fterm_hasType_kind hcl) = .tarr ITy.nat ITy.nat :=
    (nfBeta_unique (fterm_hasType_kind hcl) (And.intro (RedStar.refl _) (fun _ hs => by
      cases hs with | tarrL h => cases h | tarrR h => cases h))).symm
  rw [hnf_arr] at he
  have hred := RedStar.trans
    (istepStar_applyIArgs_binOp .plus he (C.apply (FTerm.var 0)) (ITerm.lift (.tarr ITy.nat ITy.nat) (ITerm.natLit 1)))
    (istepStar_appR _ (istepStar_applyIArgs_lift he (ITerm.natLit 1)))
  cases czajka19_closed_nat_evaluates_to_unique_numeral (closedElim_apply_isClosed he hcs) with | intro n hn =>
    have hplus_nf := hasNormalForm_binOp_nat .plus hn.1
      (And.intro (RedStar.refl (ITerm.natLit 1)) (fun _ h => istep_natLit_false h))
    exact Exists.intro (n + 1) (Exists.intro n
      (And.intro (hasNormalForm_natLit_of_redStar_right hred hplus_nf) (And.intro hn.1 (Nat.lt_succ_self n))))

/-- **Lemma 4.21 (Closed Term Application on the Left):** If `ClosedOrd R (.tarr a b) t s` and
`IsClosedITerm u a`, then `ClosedOrd R b (FTerm.app t u) (FTerm.app s u)`. -/
theorem closedOrd_app_left {R : Nat -> Nat -> Prop} {a b : ITy} {t s u : ITerm}
    (hts : ClosedOrd R (.tarr a b) t s) (hu : IsClosedITerm u a) :
    ClosedOrd R b (FTerm.app t u) (FTerm.app s u) := by
  have htu := fterm_hasType_app hts.1 hu
  have hsu := fterm_hasType_app hts.2.1 hu
  rw [lemma4_10_closed_ground_obs_iff htu hsu]
  intro args hcl hnat
  exact (lemma4_10_closed_ground_obs_iff hts.1 hts.2.1).mp hts (.inl u :: args)
    (And.intro (Exists.intro a hu) hcl) hnat

/-- **Lemma 4.21 (Closed Type Application on the Left):** If `ClosedOrd R (.tforall k rho) t s`
and `HasKind interpSig [] phi k`, then `ClosedOrd R (tySubst1 rho phi) (FTerm.tapp t phi) (FTerm.tapp s phi)`. -/
theorem closedOrd_tapp_left {R : Nat -> Nat -> Prop} {k : Kind} {rho phi : ITy} {t s : ITerm}
    (hts : ClosedOrd R (.tforall k rho) t s) (hphi : HasKind interpSig [] phi k) :
    ClosedOrd R (tySubst1 rho phi) (FTerm.tapp t phi) (FTerm.tapp s phi) := by
  have htp := fterm_hasType_tapp hts.1 hphi
  have hsp := fterm_hasType_tapp hts.2.1 hphi
  rw [lemma4_10_closed_ground_obs_iff htp hsp]
  intro args hcl hnat
  exact (lemma4_10_closed_ground_obs_iff hts.1 hts.2.1).mp hts (.inr phi :: args)
    (And.intro (Exists.intro k hphi) hcl) hnat

/-- Helper: closure application distributes over `FTerm.app`. -/
theorem IClosure.apply_app {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    (x y : ITerm) : C.apply (FTerm.app x y) = FTerm.app (C.apply x) (C.apply y) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t => rfl

/-- Helper: closure application distributes over `FTerm.tapp`. -/
theorem IClosure.apply_tapp {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    (x : ITerm) (phi : ITy) :
    C.apply (FTerm.tapp x phi) = FTerm.tapp (C.apply x) (tySubst C.omega phi) := by
  induction x using Quotient.ind with | _ s => rfl

/-- Helper: closure application distributes over `ITerm.lift`. -/
theorem IClosure.apply_lift {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    (ty : ITy) (x : ITerm) :
    C.apply (ITerm.lift ty x) = ITerm.lift (tySubst C.omega ty) (C.apply x) := by
  induction x using Quotient.ind with | _ s => rfl

/-- Helper: closure application distributes over `ITerm.flatten`. -/
theorem IClosure.apply_flatten {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    (ty : ITy) (x : ITerm) :
    C.apply (ITerm.flatten ty x) = ITerm.flatten (tySubst C.omega ty) (C.apply x) := by
  induction x using Quotient.ind with | _ s => rfl

/-- Helper: closure application distributes over `ITerm.binOp`. -/
theorem IClosure.apply_binOp {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    (op : BinOp) (ty : ITy) (x y : ITerm) :
    C.apply (ITerm.binOp op ty x y) = ITerm.binOp op (tySubst C.omega ty) (C.apply x) (C.apply y) := by
  induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
      cases op <;> rfl

/-- **Lemma 4.21 (Term Application on the Left, Czajka & Kop 2019, Section 4.3):** For any `R`,
if `OpenOrd R Delta Gamma (.tarr a b) t s` and `u : a`, then `OpenOrd R Delta Gamma b (t . u) (s . u)`. -/
theorem lemma4_21_app_left {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {a b : ITy} {t s u : ITerm}
    (hts : OpenOrd R Delta Gamma (.tarr a b) t s)
    (hu : FTerm.HasType interpSig interpTermSig Delta Gamma u a) :
    OpenOrd R Delta Gamma b (FTerm.app t u) (FTerm.app s u) := by
  refine And.intro (fterm_hasType_app hts.1 hu) (And.intro (fterm_hasType_app hts.2.1 hu) (fun C => ?_))
  rw [C.apply_app, C.apply_app]
  exact closedOrd_app_left (hts.2.2 C) (C.apply_isClosed hu)

/-- **Lemma 4.21 (Type Application on the Left, Czajka & Kop 2019, Section 4.3):** For any `R`,
if `OpenOrd R Delta Gamma (.tforall k rho) t s` and `Delta |- phi : k`, then
`OpenOrd R Delta Gamma (tySubst1 rho phi) (t * phi) (s * phi)`. -/
theorem lemma4_21_tapp_left {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {k : Kind} {rho phi : ITy} {t s : ITerm}
    (hts : OpenOrd R Delta Gamma (.tforall k rho) t s)
    (hphi : HasKind interpSig Delta phi k) :
    OpenOrd R Delta Gamma (tySubst1 rho phi) (FTerm.tapp t phi) (FTerm.tapp s phi) := by
  refine And.intro (fterm_hasType_tapp hts.1 hphi) (And.intro (fterm_hasType_tapp hts.2.1 hphi) (fun C => ?_))
  rw [C.apply_tapp, C.apply_tapp, tySubst_tySubst1]
  exact closedOrd_tapp_left (hts.2.2 C) (hasKind_tySubst hphi C.omega_closed)

/-- **Lemma 4.22 (Closed Form):** If `ClosedOrd R ITy.nat n m` and `sigma : *` is closed, then
`ClosedOrd R sigma (ITerm.lift sigma n) (ITerm.lift sigma m)`. -/
theorem closedOrd_lift_mono {R : Nat -> Nat -> Prop} {sigma : ITy} {n m : ITerm}
    (hks : HasKind interpSig [] sigma .star) (hnm : ClosedOrd R ITy.nat n m) :
    ClosedOrd R sigma (ITerm.lift sigma n) (ITerm.lift sigma m) := by
  have hln := isClosedITerm_lift hks hnm.1
  have hlm := isClosedITerm_lift hks hnm.2.1
  rw [lemma4_10_closed_ground_obs_iff hln hlm]
  intro args hcl hnat
  have he := closedElim_of_applyIArgs_nat args hks hln hcl hnat
  have hconv := iterm_lift_tyConv (Conv.of_redStar (nfBeta_redStar sigma hks))
  have hred_n : IStepStar (applyIArgs (ITerm.lift sigma n) args) n := by
    rw [hconv n]; exact istepStar_applyIArgs_lift he n
  have hred_m : IStepStar (applyIArgs (ITerm.lift sigma m) args) m := by
    rw [hconv m]; exact istepStar_applyIArgs_lift he m
  have hnat_m : IsClosedITerm (applyIArgs (ITerm.lift sigma m) args) ITy.nat := by
    have hlm' := fterm_hasType_conv hlm (Conv.of_redStar (nfBeta_redStar sigma hks)) (nfBeta_hasKind sigma hks)
    exact closedElim_apply_isClosed he hlm'
  exact (natRel_of_redStar hnat hnat_m hred_n hred_m).mpr (closedOrd_nat_iff.mp hnm).2.2

/-- **Lemma 4.22 (Czajka & Kop 2019, Section 4.3):** For any `R` (in particular `>=` and `>`),
`lift_sigma` is monotonic: `OpenOrd R Delta Gamma nat n m -> OpenOrd R Delta Gamma sigma (lift n) (lift m)`. -/
theorem lemma4_22_lift_mono {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {sigma : ITy} {n m : ITerm}
    (hks : HasKind interpSig Delta sigma .star) (hnm : OpenOrd R Delta Gamma ITy.nat n m) :
    OpenOrd R Delta Gamma sigma (ITerm.lift sigma n) (ITerm.lift sigma m) := by
  refine And.intro (fterm_hasType_lift hks hnm.1) (And.intro (fterm_hasType_lift hks hnm.2.1) (fun C => ?_))
  rw [C.apply_lift, C.apply_lift]
  exact closedOrd_lift_mono (hasKind_tySubst hks C.omega_closed) (hnm.2.2 C)

/-- Auxiliary induction on `connSize` proving `ClosedOrd R` monotonicity of `flatten_sigma` for
closed beta-normal `sigma` (core of Lemma 4.23). -/
theorem closedOrd_flatten_mono_aux {R : Nat -> Nat -> Prop} :
    forall (bound : Nat) {sigma : ITy} {t s : ITerm},
      HasKind interpSig [] sigma .star -> IsNormalForm (TyBeta interpSig) sigma ->
      connSize sigma <= bound -> ClosedOrd R sigma t s ->
      ClosedOrd R ITy.nat (ITerm.flatten sigma t) (ITerm.flatten sigma s) := by
  intro bound
  refine Nat.strongRecOn (motive := fun b => forall {sigma t s},
    HasKind interpSig [] sigma .star -> IsNormalForm (TyBeta interpSig) sigma ->
    connSize sigma <= b -> ClosedOrd R sigma t s ->
    ClosedOrd R ITy.nat (ITerm.flatten sigma t) (ITerm.flatten sigma s)) bound
    (fun n ih sigma t s hks hnfs hle hts => ?_)
  cases lemma4_11_closed_nf_interpType hks hnfs with
  | inl hnat =>
      subst hnat
      exact (closedOrd_of_redStar (isClosedITerm_flatten hks hts.1) (isClosedITerm_flatten hks hts.2.1)
        (RedStar.single (istep_flattenNat t (Conv.refl ITy.nat)))
        (RedStar.single (istep_flattenNat s (Conv.refl ITy.nat)))).mpr hts
  | inr hrest =>
      cases hrest with
      | inl harr => cases harr with | intro a ha => cases ha with | intro b hb =>
          subst hb; cases hks with | tarr hka hkb =>
            have hnfb : IsNormalForm (TyBeta interpSig) b := fun w hw => hnfs (.tarr a w) (TyBeta.tarrR hw)
            have hlt : connSize b < n := by simp only [connSize] at hle; omega
            have hstep := ih (connSize b) hlt hkb hnfb (Nat.le_refl _)
              (closedOrd_app_left hts (isClosedITerm_lift hka (isClosedITerm_natLit 0)))
            exact (closedOrd_of_redStar (isClosedITerm_flatten (HasKind.tarr hka hkb) hts.1)
              (isClosedITerm_flatten (HasKind.tarr hka hkb) hts.2.1)
              (RedStar.single (istep_flattenArr t (Conv.refl (TyCon.tarr a b))))
              (RedStar.single (istep_flattenArr s (Conv.refl (TyCon.tarr a b))))).mpr hstep
      | inr hfa => cases hfa with | intro k hk => cases hk with | intro rho hrho =>
          subst hrho; cases hks with | tforall hkr =>
            have hnfr : IsNormalForm (TyBeta interpSig) rho := fun w hw => hnfs (.tforall k w) (TyBeta.tforall hw)
            have hphi := hasKind_chi (S := interpSig) k []
            have hsubk := hasKind_tySubst1 hkr hphi
            let tau' := nfBeta (tySubst1 rho (chi interpSig k)) hsubk
            have hlt : connSize tau' < n := by
              have h1 := connSize_nfBeta_tySubst1_chi_le hkr hnfr
              simp only [connSize] at hle; dsimp only [tau']; omega
            have hstep := ih (connSize tau') hlt (nfBeta_hasKind _ hsubk) (nfBeta_isNormalForm _ hsubk) (Nat.le_refl _)
              ((closedOrd_tyConv (Conv.of_redStar (nfBeta_redStar _ hsubk)) hsubk (nfBeta_hasKind _ hsubk)).mp
                (closedOrd_tapp_left hts hphi))
            have hconv_f := iterm_flatten_tyConv (Conv.of_redStar (nfBeta_redStar _ hsubk))
            rw [<- hconv_f (FTerm.tapp t (chi interpSig k)), <- hconv_f (FTerm.tapp s (chi interpSig k))] at hstep
            exact (closedOrd_of_redStar (isClosedITerm_flatten (HasKind.tforall hkr) hts.1)
              (isClosedITerm_flatten (HasKind.tforall hkr) hts.2.1)
              (RedStar.single (istep_flattenForall t (Conv.refl (TyCon.tforall k rho))))
              (RedStar.single (istep_flattenForall s (Conv.refl (TyCon.tforall k rho))))).mpr hstep

/-- **Lemma 4.23 (Closed Form):** For any closed `sigma : *`, `ClosedOrd R sigma t s` implies
`ClosedOrd R ITy.nat (ITerm.flatten sigma t) (ITerm.flatten sigma s)`. -/
theorem closedOrd_flatten_mono {R : Nat -> Nat -> Prop} {sigma : ITy} {t s : ITerm}
    (hts : ClosedOrd R sigma t s) :
    ClosedOrd R ITy.nat (ITerm.flatten sigma t) (ITerm.flatten sigma s) := by
  have hks := fterm_hasType_kind hts.1
  have hconv := Conv.of_redStar (nfBeta_redStar sigma hks)
  have hts' := (closedOrd_tyConv hconv hks (nfBeta_hasKind sigma hks)).mp hts
  have hres := closedOrd_flatten_mono_aux (connSize (nfBeta sigma hks))
    (nfBeta_hasKind sigma hks) (nfBeta_isNormalForm sigma hks) (Nat.le_refl _) hts'
  rw [iterm_flatten_tyConv hconv t, iterm_flatten_tyConv hconv s]
  exact hres

/-- **Lemma 4.23 (Czajka & Kop 2019, Section 4.3):** For any `R` (in particular `>=` and `>`),
`flatten_sigma` is monotonic: `OpenOrd R Delta Gamma sigma t s -> OpenOrd R Delta Gamma nat (flatten t) (flatten s)`. -/
theorem lemma4_23_flatten_mono {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {sigma : ITy} {t s : ITerm} (hts : OpenOrd R Delta Gamma sigma t s) :
    OpenOrd R Delta Gamma ITy.nat (ITerm.flatten sigma t) (ITerm.flatten sigma s) := by
  have hks := fterm_hasType_kind hts.1
  refine And.intro (fterm_hasType_flatten hks hts.1)
    (And.intro (fterm_hasType_flatten hks hts.2.1) (fun C => ?_))
  rw [C.apply_flatten, C.apply_flatten]
  exact closedOrd_flatten_mono (hts.2.2 C)

/-- Extend a closure `C : IClosure Delta Gamma` with a closed term `u : tySubst C.omega a` at
term variable index `0`. -/
def IClosure.consTerm {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    {a : ITy} (u : IPreterm) (hu : HasType interpSig interpTermSig [] [] u (tySubst C.omega a)) :
    IClosure Delta (a :: Gamma) where
  omega := C.omega
  omega_closed := C.omega_closed
  gamma := consTm u C.gamma
  gamma_typed := fun i ty hg => by
    cases i with
    | zero => cases Option.some.inj hg; exact hu
    | succ j => exact C.gamma_typed j ty hg

/-- Extend a closure `C : IClosure Delta Gamma` with a closed type constructor `phi : k` at
type variable index `0`. -/
def IClosure.consType {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma)
    {k : Kind} (phi : ITy) (hphi : HasKind interpSig [] phi k) :
    IClosure (k :: Delta) (Gamma.map tyShift) where
  omega := consTy phi C.omega
  omega_closed := closedTyEnv_cons C.omega_closed hphi
  gamma := C.gamma
  gamma_typed := fun i ty hg => by
    rw [ctxGet_map] at hg
    cases h0 : ctxGet Gamma i with
    | none => rw [h0] at hg; cases hg
    | some ty0 =>
        rw [h0] at hg
        cases Option.some.inj hg
        rw [tySubst_consTy_tyShift]
        exact C.gamma_typed i ty0 h0

/-- **Lemma 4.24 (Term Abstraction Monotonicity, Czajka & Kop 2019, Section 4.3):** For any `R`,
if `OpenOrd R Delta (a :: Gamma) b t s`, then `OpenOrd R Delta Gamma (.tarr a b) (lam a. t) (lam a. s)`. -/
theorem lemma4_24_lam_mono {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {a b : ITy} {t s : ITerm} (hka : HasKind interpSig Delta a .star)
    (hts : OpenOrd R Delta (a :: Gamma) b t s) :
    OpenOrd R Delta Gamma (.tarr a b) (FTerm.lam a t) (FTerm.lam a s) := by
  have hlt := fterm_hasType_lam hka hts.1; have hls := fterm_hasType_lam hka hts.2.1
  refine And.intro hlt (And.intro hls (fun C => ?_))
  have hcl_t := C.apply_isClosed hlt; have hcl_s := C.apply_isClosed hls
  rw [lemma4_10_closed_ground_obs_iff hcl_t hcl_s]
  intro args hcl_args hnat
  have hk_arr : HasKind interpSig [] (.tarr (tySubst C.omega a) (tySubst C.omega b)) .star :=
    fterm_hasType_kind hcl_t
  have hka' := hasKind_tySubst hka C.omega_closed
  have hkb' : HasKind interpSig [] (tySubst C.omega b) .star := by cases hk_arr with | tarr _ hb => exact hb
  have he := closedElim_of_applyIArgs_nat args hk_arr hcl_t hcl_args hnat
  rw [nfBeta_tarr hka' hkb' hk_arr] at he
  cases he with | @app _ _ q rest hq _ =>
    cases fterm_hasType_conv hq (Conv.of_redStar_symm (nfBeta_redStar _ hka')) hka' with | intro u hu =>
      let C' := C.consTerm u hu.2
      have hsub : forall x, IStep (FTerm.app (C.apply (FTerm.lam a x)) q) (C'.apply x) := fun x => by
        induction x using Quotient.ind with | _ x0 =>
          rw [hu.1]
          show IStep (FTerm.app (FTerm.lam (tySubst C.omega a)
              (FTerm.mk (tmSubst (upTmSubst C.gamma) (tmTySubst C.omega x0)))) (FTerm.mk u))
            (FTerm.mk (tmSubst (consTm u C.gamma) (tmTySubst C.omega x0)))
          rw [<- tmSubst1_upTmSubst C.gamma (tmTySubst C.omega x0) u]
          exact istep_betaTm (tySubst C.omega a) _ (FTerm.mk u)
      have hct := fterm_hasType_app hcl_t (Exists.intro u hu)
      have hcs := fterm_hasType_app hcl_s (Exists.intro u hu)
      have hred := (closedOrd_of_redStar hct hcs (RedStar.single (hsub t)) (RedStar.single (hsub s))).mpr (hts.2.2 C')
      exact (lemma4_10_closed_ground_obs_iff hct hcs).mp hred rest hcl_args.2 hnat

/-- **Lemma 4.24 (Type Abstraction Monotonicity, Czajka & Kop 2019, Section 4.3):** For any `R`,
if `OpenOrd R (k :: Delta) (Gamma.map tyShift) rho t s`, then
`OpenOrd R Delta Gamma (.tforall k rho) (tlam k. t) (tlam k. s)`. -/
theorem lemma4_24_tlam_mono {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {k : Kind} {rho : ITy} {t s : ITerm}
    (hts : OpenOrd R (k :: Delta) (Gamma.map tyShift) rho t s) :
    OpenOrd R Delta Gamma (.tforall k rho) (FTerm.tlam k t) (FTerm.tlam k s) := by
  have hlt := fterm_hasType_tlam hts.1; have hls := fterm_hasType_tlam hts.2.1
  refine And.intro hlt (And.intro hls (fun C => ?_))
  have hcl_t := C.apply_isClosed hlt; have hcl_s := C.apply_isClosed hls
  rw [lemma4_10_closed_ground_obs_iff hcl_t hcl_s]
  intro args hcl_args hnat
  have hk_fa : HasKind interpSig [] (.tforall k (tySubst (upTySubst C.omega) rho)) .star :=
    fterm_hasType_kind hcl_t
  have hkr' : HasKind interpSig [k] (tySubst (upTySubst C.omega) rho) .star := by
    cases hk_fa with | tforall hr => exact hr
  have he := closedElim_of_applyIArgs_nat args hk_fa hcl_t hcl_args hnat
  rw [nfBeta_tforall hkr' hk_fa] at he
  cases he with | @tapp _ _ phi rest _ hphi _ =>
    let C' := C.consType phi hphi
    have hsub : forall x, IStep (FTerm.tapp (C.apply (FTerm.tlam k x)) phi) (C'.apply x) := fun x => by
      induction x using Quotient.ind with | _ x0 =>
        show IStep (FTerm.tapp (FTerm.tlam k
            (FTerm.mk (tmSubst (fun i => tmTyShift (C.gamma i)) (tmTySubst (upTySubst C.omega) x0)))) phi)
          (FTerm.mk (tmSubst C.gamma (tmTySubst (consTy phi C.omega) x0)))
        rw [<- tmTySubst1_tmSubst_tmTyShift C.gamma C.omega x0 phi]
        exact istep_betaTy k _ phi
    have hstep_b : ClosedOrd R (tySubst1 (tySubst (upTySubst C.omega) rho) phi) (C'.apply t) (C'.apply s) := by
      rw [tySubst1_upTySubst C.omega rho phi]; exact hts.2.2 C'
    have hct := fterm_hasType_tapp hcl_t hphi; have hcs := fterm_hasType_tapp hcl_s hphi
    have hred := (closedOrd_of_redStar hct hcs (RedStar.single (hsub t)) (RedStar.single (hsub s))).mpr hstep_b
    exact (lemma4_10_closed_ground_obs_iff hct hcs).mp hred rest hcl_args.2 hnat

/-- Generic closed monotonicity helper for `ITerm.binOp op tau` from a ground natural-number
monotone implication. -/
theorem closedOrd_binOp_generic (op : BinOp) {R1 R2 R3 : Nat -> Nat -> Prop}
    (hmono : forall a1 a2 b1 b2, R1 a1 a2 -> R2 b1 b2 -> R3 (op.evalNat a1 b1) (op.evalNat a2 b2))
    {sigma : ITy} {s1 s2 t1 t2 : ITerm}
    (hs : ClosedOrd R1 sigma s1 s2) (ht : ClosedOrd R2 sigma t1 t2) :
    ClosedOrd R3 sigma (ITerm.binOp op sigma s1 t1) (ITerm.binOp op sigma s2 t2) := by
  have hks := fterm_hasType_kind hs.1
  have hb1 := isClosedITerm_binOp (op := op) hks hs.1 ht.1
  have hb2 := isClosedITerm_binOp (op := op) hks hs.2.1 ht.2.1
  rw [lemma4_10_closed_ground_obs_iff hb1 hb2]
  intro args hcl hnat
  have he := closedElim_of_applyIArgs_nat args hks hb1 hcl hnat
  have hconv := iterm_binOp_tyConv op (Conv.of_redStar (nfBeta_redStar sigma hks))
  have hred1 : IStepStar (applyIArgs (ITerm.binOp op sigma s1 t1) args)
      (ITerm.binOp op ITy.nat (applyIArgs s1 args) (applyIArgs t1 args)) := by
    rw [hconv s1 t1]; exact istepStar_applyIArgs_binOp op he s1 t1
  have hred2 : IStepStar (applyIArgs (ITerm.binOp op sigma s2 t2) args)
      (ITerm.binOp op ITy.nat (applyIArgs s2 args) (applyIArgs t2 args)) := by
    rw [hconv s2 t2]; exact istepStar_applyIArgs_binOp op he s2 t2
  have hconv_ty := Conv.of_redStar (nfBeta_redStar sigma hks)
  have hknf := nfBeta_hasKind sigma hks
  have hs1_nat := closedElim_apply_isClosed he (fterm_hasType_conv hs.1 hconv_ty hknf)
  have ht1_nat := closedElim_apply_isClosed he (fterm_hasType_conv ht.1 hconv_ty hknf)
  have hb2_nat := closedElim_apply_isClosed he (fterm_hasType_conv hb2 hconv_ty hknf)
  have hrs := (lemma4_10_closed_ground_obs_iff hs.1 hs.2.1).mp hs args hcl hs1_nat
  have hrt := (lemma4_10_closed_ground_obs_iff ht.1 ht.2.1).mp ht args hcl ht1_nat
  cases hrs with | intro a1 ha1 => cases ha1 with | intro a2 ha2 =>
    cases hrt with | intro b1 hb1' => cases hb1' with | intro b2 hb2' =>
      refine (natRel_of_redStar hnat hb2_nat hred1 hred2).mpr ?_
      exact Exists.intro (op.evalNat a1 b1) (Exists.intro (op.evalNat a2 b2)
        (And.intro (hasNormalForm_binOp_nat op ha2.1 hb2'.1)
          (And.intro (hasNormalForm_binOp_nat op ha2.2.1 hb2'.2.1)
            (hmono a1 a2 b1 b2 ha2.2.2 hb2'.2.2))))

/-- Closed weak monotonicity of `ITerm.binOp op sigma` in both arguments (used in Appendix A.2). -/
theorem closedIGe_binOp_both (op : BinOp) {sigma : ITy} {s1 s2 t1 t2 : ITerm}
    (hs : ClosedIGe sigma s1 s2) (ht : ClosedIGe sigma t1 t2) :
    ClosedIGe sigma (ITerm.binOp op sigma s1 t1) (ITerm.binOp op sigma s2 t2) :=
  closedOrd_binOp_generic op (fun _ _ _ _ h1 h2 => by
    cases op with
    | plus => exact Nat.add_le_add h1 h2
    | mult => exact Nat.mul_le_mul h1 h2) hs ht

/-- **Lemma 4.25(1) (Czajka & Kop 2019, Section 4.3):** Weak monotonicity of `oplus` and `otimes`
in both arguments. -/
theorem lemma4_25_binOp_ge (op : BinOp) {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t u : ITerm} (hst : IGe Delta Gamma sigma s t)
    (hu : FTerm.HasType interpSig interpTermSig Delta Gamma u sigma) :
    IGe Delta Gamma sigma (ITerm.binOp op sigma s u) (ITerm.binOp op sigma t u) /\
    IGe Delta Gamma sigma (ITerm.binOp op sigma u s) (ITerm.binOp op sigma u t) := by
  have hks := fterm_hasType_kind hst.1
  refine And.intro
    (And.intro (fterm_hasType_binOp hks hst.1 hu)
      (And.intro (fterm_hasType_binOp hks hst.2.1 hu) (fun C => ?_)))
    (And.intro (fterm_hasType_binOp hks hu hst.1)
      (And.intro (fterm_hasType_binOp hks hu hst.2.1) (fun C => ?_)))
  . rw [C.apply_binOp, C.apply_binOp]
    exact closedIGe_binOp_both op (hst.2.2 C) (closedIGe_refl (C.apply_isClosed hu))
  . rw [C.apply_binOp, C.apply_binOp]
    exact closedIGe_binOp_both op (closedIGe_refl (C.apply_isClosed hu)) (hst.2.2 C)

/-- **Lemma 4.25(2a) (Czajka & Kop 2019, Section 4.3):** Strict monotonicity of `oplus` in either
argument. -/
theorem lemma4_25_plus_gt {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t u : ITerm} (hst : IGt Delta Gamma sigma s t)
    (hu : FTerm.HasType interpSig interpTermSig Delta Gamma u sigma) :
    IGt Delta Gamma sigma (ITerm.binOp .plus sigma s u) (ITerm.binOp .plus sigma t u) /\
    IGt Delta Gamma sigma (ITerm.binOp .plus sigma u s) (ITerm.binOp .plus sigma u t) := by
  have hks := fterm_hasType_kind hst.1
  refine And.intro
    (And.intro (fterm_hasType_binOp hks hst.1 hu)
      (And.intro (fterm_hasType_binOp hks hst.2.1 hu) (fun C => ?_)))
    (And.intro (fterm_hasType_binOp hks hu hst.1)
      (And.intro (fterm_hasType_binOp hks hu hst.2.1) (fun C => ?_)))
  . rw [C.apply_binOp, C.apply_binOp]
    exact closedOrd_binOp_generic .plus (fun _ _ _ _ h1 h2 => by simp [BinOp.evalNat]; omega)
      (hst.2.2 C) (closedIGe_refl (C.apply_isClosed hu))
  . rw [C.apply_binOp, C.apply_binOp]
    exact closedOrd_binOp_generic .plus (fun _ _ _ _ h1 h2 => by simp [BinOp.evalNat]; omega)
      (closedIGe_refl (C.apply_isClosed hu)) (hst.2.2 C)

/-- Helper: if `ClosedIGe sigma u (ITerm.lift sigma (ITerm.natLit 1))`, then every ground
observation of `u` evaluates to a natural number `>= 1`. -/
theorem closedIGe_lift1_obs_pos {sigma : ITy} {u : ITerm}
    (hu : ClosedIGe sigma u (ITerm.lift sigma (ITerm.natLit 1)))
    {args : List IArg} (hcl : IsClosedIArgs args)
    (hnat : IsClosedITerm (applyIArgs u args) ITy.nat) :
    exists k : Nat, HasNormalForm IStep (applyIArgs u args) (ITerm.natLit k) /\ 1 <= k := by
  have hks := fterm_hasType_kind hu.1
  have he := closedElim_of_applyIArgs_nat args hks hu.1 hcl hnat
  have hobs := (lemma4_10_closed_ground_obs_iff hu.1 hu.2.1).mp hu args hcl hnat
  have hconv := iterm_lift_tyConv (Conv.of_redStar (nfBeta_redStar sigma hks)) (ITerm.natLit 1)
  have hred : IStepStar (applyIArgs (ITerm.lift sigma (ITerm.natLit 1)) args) (ITerm.natLit 1) := by
    rw [hconv]; exact istepStar_applyIArgs_lift he (ITerm.natLit 1)
  have hnf1 : HasNormalForm IStep (applyIArgs (ITerm.lift sigma (ITerm.natLit 1)) args) (ITerm.natLit 1) :=
    And.intro hred (fun _ hs => istep_natLit_false hs)
  have hl_nat : IsClosedITerm (applyIArgs (ITerm.lift sigma (ITerm.natLit 1)) args) ITy.nat :=
    closedElim_apply_isClosed he
      (fterm_hasType_conv hu.2.1 (Conv.of_redStar (nfBeta_redStar sigma hks)) (nfBeta_hasKind sigma hks))
  cases hobs with | intro k hk => cases hk with | intro m hm =>
    have hm1 : m = 1 := hasNormalForm_natLit_unique hl_nat hm.2.1 hnf1
    subst hm1
    exact Exists.intro k (And.intro hm.1 hm.2.2)

/-- **Lemma 4.25(2b) (Czajka & Kop 2019, Section 4.3):** Strict monotonicity of `otimes` when
the companion factor satisfies `u >= lift_sigma(1)`. -/
theorem lemma4_25_mult_gt {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t u : ITerm} (hst : IGt Delta Gamma sigma s t)
    (hu : IGe Delta Gamma sigma u (ITerm.lift sigma (ITerm.natLit 1))) :
    IGt Delta Gamma sigma (ITerm.binOp .mult sigma s u) (ITerm.binOp .mult sigma t u) /\
    IGt Delta Gamma sigma (ITerm.binOp .mult sigma u s) (ITerm.binOp .mult sigma u t) := by
  have hks := fterm_hasType_kind hst.1
  have hpos_self : forall {tau : ITy} {z : ITerm}, ClosedIGe tau z (ITerm.lift tau (ITerm.natLit 1)) ->
      ClosedOrd (fun a b => a = b /\ 1 <= a) tau z z := fun hz => by
    rw [lemma4_10_closed_ground_obs_iff hz.1 hz.1]
    intro args hcl hnat
    cases closedIGe_lift1_obs_pos hz hcl hnat with | intro c hc =>
      exact Exists.intro c (Exists.intro c (And.intro hc.1 (And.intro hc.1 (And.intro rfl hc.2))))
  refine And.intro
    (And.intro (fterm_hasType_binOp hks hst.1 hu.1) (And.intro (fterm_hasType_binOp hks hst.2.1 hu.1) (fun C => ?_)))
    (And.intro (fterm_hasType_binOp hks hu.1 hst.1) (And.intro (fterm_hasType_binOp hks hu.1 hst.2.1) (fun C => ?_)))
  . rw [C.apply_binOp, C.apply_binOp]
    have hcu := hu.2.2 C; rw [C.apply_lift] at hcu
    exact closedOrd_binOp_generic .mult
      (fun _ _ _ _ h1 h2 => by
        simp only [BinOp.evalNat]; rw [<- h2.1]
        exact Nat.mul_lt_mul_of_pos_right h1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h2.2))
      (hst.2.2 C) (hpos_self hcu)
  . rw [C.apply_binOp, C.apply_binOp]
    have hcu := hu.2.2 C; rw [C.apply_lift] at hcu
    exact closedOrd_binOp_generic .mult
      (fun _ _ _ _ h1 h2 => by
        simp only [BinOp.evalNat]; rw [<- h1.1]
        exact Nat.mul_lt_mul_of_pos_left h2 (Nat.lt_of_lt_of_le Nat.zero_lt_one h1.2))
      (hpos_self hcu) (hst.2.2 C)

/-! ## Section 3: Higher-Kinded Comparison Candidates and Weak Monotonicity (Appendix A.2) -/

/-- Base-kind (`*`) comparison candidate axioms for `(X, R)` at closed type `tau`
(Definition A.17, Czajka & Kop 2019, Appendix A.2). -/
structure StarCCand (tau : ITy) (X : ITerm -> Prop) (R : ITerm -> ITerm -> Prop) : Prop where
  -- Every member of `X` is a closed interpretation term of type `tau`.
  mem_closed : forall {t}, X t -> IsClosedITerm t tau
  -- Candidate set property 1: backward closure under one-step reduction `t' ~> t`.
  mem_bstep : forall {t t'}, X t -> IsClosedITerm t' tau -> IStep t' t -> X t'
  -- Candidate set property 2: closure under `oplus` and `otimes`.
  mem_binOp : forall (op : BinOp) {t1 t2}, X t1 -> X t2 -> X (ITerm.binOp op tau t1 t2)
  -- Candidate set property 3: closure under `lift_tau`.
  mem_lift : forall {t}, IsClosedITerm t ITy.nat -> X (ITerm.lift tau t)
  -- Every pair related by `R` lies in `X x X`.
  rel_mem : forall {t1 t2}, R t1 t2 -> X t1 /\ X t2
  -- Comparison candidate property 1: `>=_tau` restricted to `X x X` is contained in `R`.
  rel_of_ge : forall {t1 t2}, X t1 -> X t2 -> ClosedIGe tau t1 t2 -> R t1 t2
  -- Comparison candidate property 2a: backward closure under `t1' ~> t1` on the left.
  rel_bstepL : forall {t1 t2 t1'}, R t1 t2 -> IsClosedITerm t1' tau -> IStep t1' t1 -> R t1' t2
  -- Comparison candidate property 2b: backward closure under `t2' ~> t2` on the right.
  rel_bstepR : forall {t1 t2 t2'}, R t1 t2 -> IsClosedITerm t2' tau -> IStep t2' t2 -> R t1 t2'
  -- Comparison candidate property 3: compatibility with `oplus` and `otimes`.
  rel_binOp : forall (op : BinOp) {t1 t1' t2 t2'}, R t1 t1' -> R t2 t2' ->
    R (ITerm.binOp op tau t1 t2) (ITerm.binOp op tau t1' t2')
  -- Comparison candidate property 4: monotonicity of `lift_tau` from `>=_nat`.
  rel_lift : forall {t1 t2}, ClosedIGe ITy.nat t1 t2 -> R (ITerm.lift tau t1) (ITerm.lift tau t2)
  -- Comparison candidate property 5: monotonicity of `flatten_tau` into `>=_nat`.
  rel_flatten : forall {t1 t2}, R t1 t2 ->
    ClosedIGe ITy.nat (ITerm.flatten tau t1) (ITerm.flatten tau t2)
  -- Comparison candidate property 6a: reflexivity of `R` on `X`.
  rel_refl : forall {t}, X t -> R t t
  -- Comparison candidate property 6b: transitivity of `R`.
  rel_trans : forall {t1 t2 t3}, R t1 t2 -> R t2 t3 -> R t1 t3

/-- Multi-step backward closure of a candidate set `X` under `IStepStar`. -/
theorem StarCCand.mem_bstepStar {tau : ITy} {X : ITerm -> Prop} {R : ITerm -> ITerm -> Prop}
    (hC : StarCCand tau X R) {t' t : ITerm} (hred : IStepStar t' t)
    (ht' : IsClosedITerm t' tau) (ht : X t) : X t' := by
  refine RedStar.induction_head (P := fun a b => IsClosedITerm a tau -> X b -> X a)
    (fun _ _ h => h)
    (fun hstep _ ih ha hb => hC.mem_bstep (ih (lemma4_3_istep_subject_reduction ha hstep (ctxWF_nil [])) hb) ha hstep)
    hred ht' ht

/-- Multi-step backward closure on the left of a comparison candidate `R` under `IStepStar`. -/
theorem StarCCand.rel_bstepStarL {tau : ITy} {X : ITerm -> Prop} {R : ITerm -> ITerm -> Prop}
    (hC : StarCCand tau X R) {t1' t1 t2 : ITerm} (hred : IStepStar t1' t1)
    (ht1' : IsClosedITerm t1' tau) (h12 : R t1 t2) : R t1' t2 := by
  refine RedStar.induction_head (P := fun a b => IsClosedITerm a tau -> R b t2 -> R a t2)
    (fun _ _ h => h)
    (fun hstep _ ih ha hb => hC.rel_bstepL (ih (lemma4_3_istep_subject_reduction ha hstep (ctxWF_nil [])) hb) ha hstep)
    hred ht1' h12

/-- Multi-step backward closure on the right of a comparison candidate `R` under `IStepStar`. -/
theorem StarCCand.rel_bstepStarR {tau : ITy} {X : ITerm -> Prop} {R : ITerm -> ITerm -> Prop}
    (hC : StarCCand tau X R) {t1 t2' t2 : ITerm} (hred : IStepStar t2' t2)
    (ht2' : IsClosedITerm t2' tau) (h12 : R t1 t2) : R t1 t2' := by
  refine RedStar.induction_head (P := fun a b => IsClosedITerm a tau -> R t1 b -> R t1 a)
    (fun _ _ h => h)
    (fun hstep _ ih ha hb => hC.rel_bstepR (ih (lemma4_3_istep_subject_reduction ha hstep (ctxWF_nil [])) hb) ha hstep)
    hred ht2' h12

/-- Kind-indexed comparison candidate carrier strictly in `Type 0` (Definition A.17). -/
def CCandCarrier : Kind -> Type
  | .star => Prod (ITerm -> Prop) (ITerm -> ITerm -> Prop)
  | .arrow k1 k2 => ITy -> CCandCarrier k1 -> CCandCarrier k2

/-- Canonical fallback element of `CCandCarrier k` for zero-cast transport. -/
def defaultCCand : (k : Kind) -> CCandCarrier k
  | .star => (fun _ => False, fun _ _ => False)
  | .arrow _ k2 => fun _ _ => defaultCCand k2

/-- Structurally recursive bidirectional zero-cast transport pair on `CCandCarrier`. -/
def castCCandPair : (k1 k2 : Kind) ->
    Prod (CCandCarrier k1 -> CCandCarrier k2) (CCandCarrier k2 -> CCandCarrier k1)
  | .star, .star => (id, id)
  | .arrow a1 b1, .arrow a2 b2 =>
      let pa := castCCandPair a1 a2
      let pb := castCCandPair b1 b2
      (fun f phi x => pb.1 (f phi (pa.2 x)), fun g phi y => pb.2 (g phi (pa.1 y)))
  | _, k2 => (fun _ => defaultCCand k2, fun _ => defaultCCand _)

/-- Zero-cast transport from `CCandCarrier k1` to `CCandCarrier k2`. -/
def castCCand (k1 k2 : Kind) (x : CCandCarrier k1) : CCandCarrier k2 :=
  (castCCandPair k1 k2).1 x

/-- Both components of `castCCandPair k k` are the identity function. -/
theorem castCCandPair_self :
    forall (k : Kind), (castCCandPair k k).1 = id /\ (castCCandPair k k).2 = id
  | .star => And.intro rfl rfl
  | .arrow k1 k2 => by
      have ih1 := castCCandPair_self k1
      have ih2 := castCCandPair_self k2
      constructor
      . funext f phi x; simp only [castCCandPair, ih1.2, ih2.1, id]
      . funext g phi y; simp only [castCCandPair, ih1.1, ih2.2, id]

/-- `castCCand k k` is the identity function for every kind `k`. -/
theorem castCCand_self (k : Kind) (x : CCandCarrier k) : castCCand k k x = x := by
  unfold castCCand; rw [(castCCandPair_self k).1]; rfl

/-- Mutual definition of kind-indexed comparison candidates `IsCCand` (Definition A.17) and
extensional candidate equivalence `CCandEquiv` modulo `TyConv`. -/
def IsCCandAndEquiv :
    (k : Kind) -> Prod (ITy -> CCandCarrier k -> Prop) (CCandCarrier k -> CCandCarrier k -> Prop)
  | .star =>
      (fun tau C => StarCCand tau C.1 C.2,
       fun C1 C2 => (forall t, C1.1 t <-> C2.1 t) /\ (forall t1 t2, C1.2 t1 t2 <-> C2.2 t1 t2))
  | .arrow k1 k2 =>
      let p1 := IsCCandAndEquiv k1
      let p2 := IsCCandAndEquiv k2
      let eqArrow : CCandCarrier (.arrow k1 k2) -> CCandCarrier (.arrow k1 k2) -> Prop :=
        fun f g =>
          forall (s1 s2 : ITy) (C1 C2 : CCandCarrier k1),
            HasKind interpSig [] s1 k1 -> HasKind interpSig [] s2 k1 ->
            TyConv interpSig s1 s2 ->
            p1.1 s1 C1 -> p1.1 s2 C2 -> p1.2 C1 C2 ->
            p2.2 (f s1 C1) (g s2 C2)
      (fun tau f =>
        (forall (sigma : ITy) (C : CCandCarrier k1),
          HasKind interpSig [] sigma k1 -> p1.1 sigma C -> p2.1 (.tapp tau sigma) (f sigma C)) /\
        eqArrow f f,
       eqArrow)

/-- Kind-indexed comparison candidate predicate `C in C_tau` (Definition A.17, Appendix A.2). -/
abbrev IsCCand (k : Kind) (tau : ITy) (C : CCandCarrier k) : Prop :=
  (IsCCandAndEquiv k).1 tau C

/-- Extensional equivalence of comparison candidates at kind `k` modulo `TyConv`. -/
abbrev CCandEquiv (k : Kind) (C1 C2 : CCandCarrier k) : Prop :=
  (IsCCandAndEquiv k).2 C1 C2

/-- Reflexivity of `CCandEquiv` on valid comparison candidates. -/
theorem ccandEquiv_refl_of_isCCand :
    forall {k : Kind} {tau : ITy} {C : CCandCarrier k}, IsCCand k tau C -> CCandEquiv k C C
  | .star, _, _, _ => And.intro (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  | .arrow _ _, _, _, h => h.2

/-- Symmetry of `CCandEquiv`. -/
theorem ccandEquiv_symm :
    forall {k : Kind} {C1 C2 : CCandCarrier k}, CCandEquiv k C1 C2 -> CCandEquiv k C2 C1
  | .star, _, _, h => And.intro (fun t => (h.1 t).symm) (fun t1 t2 => (h.2 t1 t2).symm)
  | .arrow _ _, _, _, h =>
      fun s1 s2 C1 C2 hk1 hk2 hc hC1 hC2 hCeq =>
        ccandEquiv_symm (h s2 s1 C2 C1 hk2 hk1 hc.symm hC2 hC1 (ccandEquiv_symm hCeq))

/-- Transitivity of `CCandEquiv`. -/
theorem ccandEquiv_trans :
    forall {k : Kind} {C1 C2 C3 : CCandCarrier k},
      CCandEquiv k C1 C2 -> CCandEquiv k C2 C3 -> CCandEquiv k C1 C3
  | .star, _, _, _, h1, h2 =>
      And.intro (fun t => (h1.1 t).trans (h2.1 t)) (fun t1 t2 => (h1.2 t1 t2).trans (h2.2 t1 t2))
  | .arrow _ _, _, _, _, h1, h2 =>
      fun s1 s2 C1 C2 hk1 hk2 hc hC1 hC2 hCeq =>
        ccandEquiv_trans
          (h1 s1 s1 C1 C1 hk1 hk1 (Conv.refl s1) hC1 hC1 (ccandEquiv_refl_of_isCCand hC1))
          (h2 s1 s2 C1 C2 hk1 hk2 hc hC1 hC2 hCeq)

/-- **Lemma A.18 (Czajka & Kop 2019, Appendix A.2):** Beta-convertible well-kinded type
constructors have identical comparison candidate classes (`C_sigma = C_{sigma'}`). -/
theorem lemmaA_18_isCCand_tyConv :
    forall (k : Kind) {sigma sigma' : ITy} {C : CCandCarrier k},
      TyConv interpSig sigma sigma' ->
      HasKind interpSig [] sigma k -> HasKind interpSig [] sigma' k ->
      (IsCCand k sigma C <-> IsCCand k sigma' C)
  | .star, sigma, sigma', C, hc, hks, hks' => by
      have hfwd : forall (s1 s2 : ITy), TyConv interpSig s1 s2 ->
          HasKind interpSig [] s1 .star -> HasKind interpSig [] s2 .star ->
          StarCCand s1 C.1 C.2 -> StarCCand s2 C.1 C.2 := fun s1 s2 h12 hk1 hk2 hC =>
        { mem_closed := fun {_} ht => fterm_hasType_conv (hC.mem_closed ht) h12 hk2
          mem_bstep := fun {_ _} ht ht' hs => hC.mem_bstep ht (fterm_hasType_conv ht' h12.symm hk1) hs
          mem_binOp := fun op {_ _} h1 h2 => by
            rw [<- iterm_binOp_tyConv op h12]; exact hC.mem_binOp op h1 h2
          mem_lift := fun {_} ht => by
            rw [<- iterm_lift_tyConv h12]; exact hC.mem_lift ht
          rel_mem := fun {_ _} h => hC.rel_mem h
          rel_of_ge := fun {_ _} h1 h2 hge =>
            hC.rel_of_ge h1 h2 ((closedOrd_tyConv h12 hk1 hk2).mpr hge)
          rel_bstepL := fun {_ _ _} h12' ht1' hs =>
            hC.rel_bstepL h12' (fterm_hasType_conv ht1' h12.symm hk1) hs
          rel_bstepR := fun {_ _ _} h12' ht2' hs =>
            hC.rel_bstepR h12' (fterm_hasType_conv ht2' h12.symm hk1) hs
          rel_binOp := fun op {_ _ _ _} h1 h2 => by
            rw [<- iterm_binOp_tyConv op h12, <- iterm_binOp_tyConv op h12]
            exact hC.rel_binOp op h1 h2
          rel_lift := fun {_ _} h12' => by
            rw [<- iterm_lift_tyConv h12, <- iterm_lift_tyConv h12]
            exact hC.rel_lift h12'
          rel_flatten := fun {_ _} h12' => by
            rw [<- iterm_flatten_tyConv h12, <- iterm_flatten_tyConv h12]
            exact hC.rel_flatten h12'
          rel_refl := fun {_} h => hC.rel_refl h
          rel_trans := fun {_ _ _} h1 h2 => hC.rel_trans h1 h2 }
      exact Iff.intro (hfwd sigma sigma' hc hks hks') (hfwd sigma' sigma hc.symm hks' hks)
  | .arrow k1 k2, sigma, sigma', f, hc, hks, hks' => by
      constructor
      . intro hf; refine And.intro ?_ hf.2; intro tau Y hkt hY
        exact (lemmaA_18_isCCand_tyConv k2 (tyConv_tapp hc (Conv.refl tau))
          (HasKind.tapp hks hkt) (HasKind.tapp hks' hkt)).mp (hf.1 tau Y hkt hY)
      . intro hf; refine And.intro ?_ hf.2; intro tau Y hkt hY
        exact (lemmaA_18_isCCand_tyConv k2 (tyConv_tapp hc (Conv.refl tau))
          (HasKind.tapp hks hkt) (HasKind.tapp hks' hkt)).mpr (hf.1 tau Y hkt hY)

/-- Prepend a comparison candidate `C : CCandCarrier k` at de Bruijn index `0`. -/
def consCCand (k : Kind) (Delta : List Kind) (C : CCandCarrier k)
    (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)) :
    (i : Nat) -> CCandCarrier (listGetKind (k :: Delta) i)
  | 0 => C
  | i + 1 => xi i

/-- Base comparison candidate `[[nat]] = ({t | t : nat}, >=_nat)` (Definition A.19). -/
def natCCand : CCandCarrier .star :=
  (fun t => IsClosedITerm t ITy.nat, ClosedIGe ITy.nat)

/-- Arrow comparison candidate `[[sigma -> tau]]` (Definition A.19). -/
def arrCCand (a : ITy) (C1 : CCandCarrier .star) (b : ITy) (C2 : CCandCarrier .star) :
    CCandCarrier .star :=
  let X : ITerm -> Prop := fun t =>
    IsClosedITerm t (.tarr a b) /\
    (forall s, C1.1 s -> C2.1 (FTerm.app t s)) /\
    (forall s1 s2, C1.2 s1 s2 -> C2.2 (FTerm.app t s1) (FTerm.app t s2))
  (X, fun t1 t2 => X t1 /\ X t2 /\ forall s, C1.1 s -> C2.2 (FTerm.app t1 s) (FTerm.app t2 s))

/-- Universal comparison candidate `[[forall (a : k). body]]` (Definition A.19). -/
def forallCCand (k : Kind) (bodyTy : ITy)
    (F : ITy -> CCandCarrier k -> CCandCarrier .star) : CCandCarrier .star :=
  let X : ITerm -> Prop := fun t =>
    IsClosedITerm t (.tforall k bodyTy) /\
    forall (phi : ITy) (C : CCandCarrier k),
      HasKind interpSig [] phi k -> IsCCand k phi C -> (F phi C).1 (FTerm.tapp t phi)
  (X, fun t1 t2 =>
    X t1 /\ X t2 /\
    forall (phi : ITy) (C : CCandCarrier k),
      HasKind interpSig [] phi k -> IsCCand k phi C ->
      (F phi C).2 (FTerm.tapp t1 phi) (FTerm.tapp t2 phi))

/-- Comparison candidate interpretation `[[sigma]]^omega_xi` indexed by kind `k`
(Definition A.19, Czajka & Kop 2019, Appendix A.2). -/
def cInterpTy (Delta : List Kind) :
    (sigma : ITy) -> (k : Kind) -> (Nat -> ITy) ->
    ((i : Nat) -> CCandCarrier (listGetKind Delta i)) -> CCandCarrier k
  | .tvar i, k, _, xi => castCCand (listGetKind Delta i) k (xi i)
  | .tconst _, k, _, _ => castCCand .star k natCCand
  | .tarr a b, k, omega, xi =>
      castCCand .star k (arrCCand (tySubst omega a) (cInterpTy Delta a .star omega xi)
        (tySubst omega b) (cInterpTy Delta b .star omega xi))
  | .tforall k0 body, k, omega, xi =>
      castCCand .star k (forallCCand k0 (tySubst (upTySubst omega) body)
        (fun phi C => cInterpTy (k0 :: Delta) body .star (consTy phi omega) (consCCand k0 Delta C xi)))
  | .tapp f a, k, omega, xi =>
      match inferKindTotal Delta f with
      | .arrow k1 k2 =>
          castCCand k2 k ((cInterpTy Delta f (.arrow k1 k2) omega xi)
            (tySubst omega a) (cInterpTy Delta a k1 omega xi))
      | .star => defaultCCand k
  | .tlam k1 body, .arrow k1' k2, omega, xi =>
      fun phi C =>
        cInterpTy (k1 :: Delta) body k2 (consTy phi omega)
          (consCCand k1 Delta (castCCand k1' k1 C) xi)
  | .tlam _ _, .star, _, _ => defaultCCand .star

/-- Predicate stating that `xi` is an `omega`-valuation assigning to each variable in `Delta` a
comparison candidate of `omega i` (Definition A.19). -/
def IsCCandEnv (Delta : List Kind) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)) : Prop :=
  forall i k, ctxGet Delta i = some k ->
    IsCCand (listGetKind Delta i) (omega i) (xi i)

/-- Prepending a valid comparison candidate preserves `IsCCandEnv`. -/
theorem isCCandEnv_cons {Delta : List Kind} {omega : Nat -> ITy}
    {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)} {k : Kind} {phi : ITy}
    {C : CCandCarrier k} (hxi : IsCCandEnv Delta omega xi) (hC : IsCCand k phi C) :
    IsCCandEnv (k :: Delta) (consTy phi omega) (consCCand k Delta C xi) := by
  intro i k' hg
  cases i with
  | zero => exact hC
  | succ j => exact hxi j k' hg

/-- Base case of Lemma A.20: `natCCand` is a valid comparison candidate of type `nat`. -/
theorem natCCand_isCCand : IsCCand .star ITy.nat natCCand where
  mem_closed := fun {_} ht => ht
  mem_bstep := fun {_ _} _ ht' _ => ht'
  mem_binOp := fun op {_ _} h1 h2 => isClosedITerm_binOp (op := op)
    (HasKind.tconst (S := interpSig) InterpTySym.nat) h1 h2
  mem_lift := fun {_} ht => isClosedITerm_lift (HasKind.tconst (S := interpSig) InterpTySym.nat) ht
  rel_mem := fun {_ _} h => And.intro h.1 h.2.1
  rel_of_ge := fun {_ _} _ _ hge => hge
  rel_bstepL := fun {_ _ _} h12 ht1' hs =>
    (closedOrd_of_redStar ht1' h12.2.1 (RedStar.single hs) (RedStar.refl _)).mpr h12
  rel_bstepR := fun {_ _ _} h12 ht2' hs =>
    (closedOrd_of_redStar h12.1 ht2' (RedStar.refl _) (RedStar.single hs)).mpr h12
  rel_binOp := fun op {_ _ _ _} h1 h2 => closedIGe_binOp_both op h1 h2
  rel_lift := fun {_ _} h12 => closedOrd_lift_mono (HasKind.tconst (S := interpSig) InterpTySym.nat) h12
  rel_flatten := fun {_ _} h12 => closedOrd_flatten_mono h12
  rel_refl := fun {_} ht => closedIGe_refl ht
  rel_trans := fun {_ _ _} h12 h23 =>
    closedOrd_comp (R1 := fun n m => m <= n) (R2 := fun n m => m <= n) (R3 := fun n m => m <= n)
      (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) h12 h23

/-- Canonical kind-indexed comparison candidate `chiCCand k = [[chi_k]]`. -/
def chiCCand : (k : Kind) -> CCandCarrier k
  | .star => natCCand
  | .arrow _ k2 => fun _ _ => chiCCand k2

/-- Direct comparison-candidate membership for `chi_k`: `chiCCand k in C_{chi_k}` for every
kind `k` (required in the universal `flatten` case of Lemma A.20). -/
theorem chiCCand_isCCand : forall (k : Kind), IsCCand k (chi interpSig k) (chiCCand k)
  | .star => natCCand_isCCand
  | .arrow k1 k2 => by
      have ih := chiCCand_isCCand k2
      refine And.intro ?_ (fun _ _ _ _ _ _ _ _ _ _ => ccandEquiv_refl_of_isCCand ih)
      intro sigma C hks _
      have hbeta : TyConv interpSig (.tapp (chi interpSig (.arrow k1 k2)) sigma) (chi interpSig k2) :=
        Conv.of_redStar (RedStar.single (tyBeta_chi_app k1 k2 sigma))
      exact (lemmaA_18_isCCand_tyConv k2 hbeta
        (HasKind.tapp (hasKind_chi (.arrow k1 k2) []) hks) (hasKind_chi k2 [])).mpr ih

/-- `cInterpTy Delta (chi interpSig k) k omega xi` agrees with `chiCCand k` for all `Delta, omega, xi`. -/
theorem cInterpTy_chi_eq :
    forall (k : Kind) (Delta : List Kind) (omega : Nat -> ITy)
      (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)),
      cInterpTy Delta (chi interpSig k) k omega xi = chiCCand k
  | .star, _, _, _ => rfl
  | .arrow k1 k2, Delta, omega, xi => by
      funext phi C
      exact cInterpTy_chi_eq k2 (k1 :: Delta) (consTy phi omega)
        (consCCand k1 Delta (castCCand k1 k1 C) xi)

/-- Explicit `[[chi_k]] in C_{chi_k}` bridge for comparison candidates (mirroring Lemma A.7). -/
theorem lemmaA_20_chi_isCCand (k : Kind) (Delta : List Kind) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)) :
    IsCCand k (chi interpSig k) (cInterpTy Delta (chi interpSig k) k omega xi) := by
  rw [cInterpTy_chi_eq]; exact chiCCand_isCCand k

/-- Arrow closure of comparison candidates (arrow case of Lemma A.20). -/
theorem isCCand_arrCCand {a b : ITy} {C1 C2 : CCandCarrier .star}
    (hka : HasKind interpSig [] a .star) (hkb : HasKind interpSig [] b .star)
    (hC1 : StarCCand a C1.1 C1.2) (hC2 : StarCCand b C2.1 C2.2) :
    StarCCand (.tarr a b) (arrCCand a C1 b C2).1 (arrCCand a C1 b C2).2 := by
  have hk_arr := HasKind.tarr hka hkb
  have hmem_bstep : forall {t t'}, (arrCCand a C1 b C2).1 t -> IsClosedITerm t' (.tarr a b) ->
      IStep t' t -> (arrCCand a C1 b C2).1 t' := fun ht ht' hs =>
    And.intro ht' (And.intro
      (fun s h1 => hC2.mem_bstep (ht.2.1 s h1) (fterm_hasType_app ht' (hC1.mem_closed h1)) (istep_appL s hs))
      (fun s1 s2 h12 =>
        hC2.rel_bstepL
          (hC2.rel_bstepR (ht.2.2 s1 s2 h12)
            (fterm_hasType_app ht' (hC1.mem_closed (hC1.rel_mem h12).2)) (istep_appL s2 hs))
          (fterm_hasType_app ht' (hC1.mem_closed (hC1.rel_mem h12).1)) (istep_appL s1 hs)))
  have hmem_binOp : forall (op : BinOp) {t1 t2}, (arrCCand a C1 b C2).1 t1 ->
      (arrCCand a C1 b C2).1 t2 -> (arrCCand a C1 b C2).1 (ITerm.binOp op (.tarr a b) t1 t2) := by
    intro op t1 t2 h1 h2
    have hty := isClosedITerm_binOp (op := op) hk_arr h1.1 h2.1
    refine And.intro hty (And.intro (fun s hs => ?_) (fun s1 s2 h12 => ?_))
    . exact hC2.mem_bstepStar (istepStar_binOp_app op a b t1 t2 s)
        (fterm_hasType_app hty (hC1.mem_closed hs)) (hC2.mem_binOp op (h1.2.1 s hs) (h2.2.1 s hs))
    . exact hC2.rel_bstepStarL (istepStar_binOp_app op a b t1 t2 s1)
        (fterm_hasType_app hty (hC1.mem_closed (hC1.rel_mem h12).1))
        (hC2.rel_bstepStarR (istepStar_binOp_app op a b t1 t2 s2)
          (fterm_hasType_app hty (hC1.mem_closed (hC1.rel_mem h12).2))
          (hC2.rel_binOp op (h1.2.2 s1 s2 h12) (h2.2.2 s1 s2 h12)))
  have hmem_lift : forall {t}, IsClosedITerm t ITy.nat ->
      (arrCCand a C1 b C2).1 (ITerm.lift (.tarr a b) t) := by
    intro t ht
    have hty := isClosedITerm_lift hk_arr ht
    refine And.intro hty (And.intro (fun s hs => ?_) (fun s1 s2 h12 => ?_))
    . exact hC2.mem_bstepStar (istepStar_lift_app a b t s)
        (fterm_hasType_app hty (hC1.mem_closed hs)) (hC2.mem_lift ht)
    . exact hC2.rel_bstepStarL (istepStar_lift_app a b t s1)
        (fterm_hasType_app hty (hC1.mem_closed (hC1.rel_mem h12).1))
        (hC2.rel_bstepStarR (istepStar_lift_app a b t s2)
          (fterm_hasType_app hty (hC1.mem_closed (hC1.rel_mem h12).2))
          (hC2.rel_refl (hC2.mem_lift ht)))
  have hrel_of_ge : forall {t1 t2}, (arrCCand a C1 b C2).1 t1 -> (arrCCand a C1 b C2).1 t2 ->
      ClosedIGe (.tarr a b) t1 t2 -> (arrCCand a C1 b C2).2 t1 t2 := fun h1 h2 hge =>
    And.intro h1 (And.intro h2 (fun s hs =>
      hC2.rel_of_ge (h1.2.1 s hs) (h2.2.1 s hs) (closedOrd_app_left hge (hC1.mem_closed hs))))
  exact
    { mem_closed := fun {_} ht => ht.1
      mem_bstep := hmem_bstep
      mem_binOp := hmem_binOp
      mem_lift := hmem_lift
      rel_mem := fun {_ _} h => And.intro h.1 h.2.1
      rel_of_ge := hrel_of_ge
      rel_bstepL := fun {_ _ _} h12 ht1' hs =>
        And.intro (hmem_bstep h12.1 ht1' hs) (And.intro h12.2.1 (fun s hs1 =>
          hC2.rel_bstepL (h12.2.2 s hs1) (fterm_hasType_app ht1' (hC1.mem_closed hs1)) (istep_appL s hs)))
      rel_bstepR := fun {_ _ _} h12 ht2' hs =>
        And.intro h12.1 (And.intro (hmem_bstep h12.2.1 ht2' hs) (fun s hs1 =>
          hC2.rel_bstepR (h12.2.2 s hs1) (fterm_hasType_app ht2' (hC1.mem_closed hs1)) (istep_appL s hs)))
      rel_binOp := fun op {_ _ _ _} h1 h2 =>
        And.intro (hmem_binOp op h1.1 h2.1) (And.intro (hmem_binOp op h1.2.1 h2.2.1) (fun s hs =>
          hC2.rel_bstepStarL (istepStar_binOp_app op a b _ _ s)
            (fterm_hasType_app (isClosedITerm_binOp (op := op) hk_arr h1.1.1 h2.1.1) (hC1.mem_closed hs))
            (hC2.rel_bstepStarR (istepStar_binOp_app op a b _ _ s)
              (fterm_hasType_app (isClosedITerm_binOp (op := op) hk_arr h1.2.1.1 h2.2.1.1) (hC1.mem_closed hs))
              (hC2.rel_binOp op (h1.2.2 s hs) (h2.2.2 s hs)))))
      rel_lift := fun {_ _} h12 =>
        hrel_of_ge (hmem_lift h12.1) (hmem_lift h12.2.1) (closedOrd_lift_mono hk_arr h12)
      rel_flatten := fun {_ _} h12 => by
        have h0 : C1.1 (ITerm.lift a (ITerm.natLit 0)) := hC1.mem_lift (isClosedITerm_natLit 0)
        have hflat := hC2.rel_flatten (h12.2.2 _ h0)
        exact (closedOrd_of_redStar (isClosedITerm_flatten hk_arr h12.1.1)
          (isClosedITerm_flatten hk_arr h12.2.1.1)
          (RedStar.single (istep_flattenArr _ (Conv.refl (TyCon.tarr a b))))
          (RedStar.single (istep_flattenArr _ (Conv.refl (TyCon.tarr a b))))).mpr hflat
      rel_refl := fun {_} ht => And.intro ht (And.intro ht (fun s hs => hC2.rel_refl (ht.2.1 s hs)))
      rel_trans := fun {_ _ _} h12 h23 =>
        And.intro h12.1 (And.intro h23.2.1 (fun s hs => hC2.rel_trans (h12.2.2 s hs) (h23.2.2 s hs))) }

/-- Universal closure of comparison candidates (universal case of Lemma A.20, using `chiCCand k`
explicitly in `rel_flatten`). -/
theorem isCCand_forallCCand {k : Kind} {bodyTy : ITy}
    {F : ITy -> CCandCarrier k -> CCandCarrier .star}
    (hkb : HasKind interpSig [k] bodyTy .star)
    (hF : forall (phi : ITy) (C : CCandCarrier k),
      HasKind interpSig [] phi k -> IsCCand k phi C ->
      StarCCand (tySubst1 bodyTy phi) (F phi C).1 (F phi C).2) :
    StarCCand (.tforall k bodyTy) (forallCCand k bodyTy F).1 (forallCCand k bodyTy F).2 := by
  have hk_fa := HasKind.tforall hkb
  have hmem_bstep : forall {t t'}, (forallCCand k bodyTy F).1 t ->
      IsClosedITerm t' (.tforall k bodyTy) -> IStep t' t -> (forallCCand k bodyTy F).1 t' :=
    fun ht ht' hs => And.intro ht' (fun phi C hphi hC =>
      (hF phi C hphi hC).mem_bstep (ht.2 phi C hphi hC) (fterm_hasType_tapp ht' hphi) (istep_tappL phi hs))
  have hmem_binOp : forall (op : BinOp) {t1 t2}, (forallCCand k bodyTy F).1 t1 ->
      (forallCCand k bodyTy F).1 t2 ->
      (forallCCand k bodyTy F).1 (ITerm.binOp op (.tforall k bodyTy) t1 t2) := fun op t1 t2 h1 h2 =>
    And.intro (isClosedITerm_binOp (op := op) hk_fa h1.1 h2.1) (fun phi C hphi hC =>
      (hF phi C hphi hC).mem_bstepStar (istepStar_binOp_tapp op k bodyTy phi t1 t2)
        (fterm_hasType_tapp (isClosedITerm_binOp (op := op) hk_fa h1.1 h2.1) hphi)
        ((hF phi C hphi hC).mem_binOp op (h1.2 phi C hphi hC) (h2.2 phi C hphi hC)))
  have hmem_lift : forall {t}, IsClosedITerm t ITy.nat ->
      (forallCCand k bodyTy F).1 (ITerm.lift (.tforall k bodyTy) t) := fun {t} ht =>
    And.intro (isClosedITerm_lift hk_fa ht) (fun phi C hphi hC =>
      (hF phi C hphi hC).mem_bstepStar (istepStar_lift_tapp k bodyTy phi t)
        (fterm_hasType_tapp (isClosedITerm_lift hk_fa ht) hphi) ((hF phi C hphi hC).mem_lift ht))
  have hrel_of_ge : forall {t1 t2}, (forallCCand k bodyTy F).1 t1 ->
      (forallCCand k bodyTy F).1 t2 -> ClosedIGe (.tforall k bodyTy) t1 t2 ->
      (forallCCand k bodyTy F).2 t1 t2 := fun h1 h2 hge =>
    And.intro h1 (And.intro h2 (fun phi C hphi hC =>
      (hF phi C hphi hC).rel_of_ge (h1.2 phi C hphi hC) (h2.2 phi C hphi hC)
        (closedOrd_tapp_left hge hphi)))
  exact
    { mem_closed := fun {_} ht => ht.1
      mem_bstep := hmem_bstep
      mem_binOp := hmem_binOp
      mem_lift := hmem_lift
      rel_mem := fun {_ _} h => And.intro h.1 h.2.1
      rel_of_ge := hrel_of_ge
      rel_bstepL := fun {_ _ _} h12 ht1' hs =>
        And.intro (hmem_bstep h12.1 ht1' hs) (And.intro h12.2.1 (fun phi C hphi hC =>
          (hF phi C hphi hC).rel_bstepL (h12.2.2 phi C hphi hC)
            (fterm_hasType_tapp ht1' hphi) (istep_tappL phi hs)))
      rel_bstepR := fun {_ _ _} h12 ht2' hs =>
        And.intro h12.1 (And.intro (hmem_bstep h12.2.1 ht2' hs) (fun phi C hphi hC =>
          (hF phi C hphi hC).rel_bstepR (h12.2.2 phi C hphi hC)
            (fterm_hasType_tapp ht2' hphi) (istep_tappL phi hs)))
      rel_binOp := fun op {_ _ _ _} h1 h2 =>
        And.intro (hmem_binOp op h1.1 h2.1) (And.intro (hmem_binOp op h1.2.1 h2.2.1)
          (fun phi C hphi hC =>
            (hF phi C hphi hC).rel_bstepStarL (istepStar_binOp_tapp op k bodyTy phi _ _)
              (fterm_hasType_tapp (isClosedITerm_binOp (op := op) hk_fa h1.1.1 h2.1.1) hphi)
              ((hF phi C hphi hC).rel_bstepStarR (istepStar_binOp_tapp op k bodyTy phi _ _)
                (fterm_hasType_tapp (isClosedITerm_binOp (op := op) hk_fa h1.2.1.1 h2.2.1.1) hphi)
                ((hF phi C hphi hC).rel_binOp op (h1.2.2 phi C hphi hC) (h2.2.2 phi C hphi hC)))))
      rel_lift := fun {_ _} h12 =>
        hrel_of_ge (hmem_lift h12.1) (hmem_lift h12.2.1) (closedOrd_lift_mono hk_fa h12)
      rel_flatten := fun {_ _} h12 => by
        have hphi : HasKind interpSig [] (chi interpSig k) k := hasKind_chi k []
        have hchi : IsCCand k (chi interpSig k) (chiCCand k) := chiCCand_isCCand k
        have hflat := (hF (chi interpSig k) (chiCCand k) hphi hchi).rel_flatten
          (h12.2.2 (chi interpSig k) (chiCCand k) hphi hchi)
        exact (closedOrd_of_redStar (isClosedITerm_flatten hk_fa h12.1.1)
          (isClosedITerm_flatten hk_fa h12.2.1.1)
          (RedStar.single (istep_flattenForall _ (Conv.refl (TyCon.tforall k bodyTy))))
          (RedStar.single (istep_flattenForall _ (Conv.refl (TyCon.tforall k bodyTy))))).mpr hflat
      rel_refl := fun {_} ht =>
        And.intro ht (And.intro ht (fun phi C hphi hC =>
          (hF phi C hphi hC).rel_refl (ht.2 phi C hphi hC)))
      rel_trans := fun {_ _ _} h12 h23 =>
        And.intro h12.1 (And.intro h23.2.1 (fun phi C hphi hC =>
          (hF phi C hphi hC).rel_trans (h12.2.2 phi C hphi hC) (h23.2.2 phi C hphi hC))) }

/-- Congruence of `arrCCand` under beta-convertible types and equivalent comparison candidates. -/
theorem arrCCand_equiv {a1 a2 b1 b2 : ITy} {A1 A2 B1 B2 : CCandCarrier .star}
    (hca : TyConv interpSig a1 a2) (hcb : TyConv interpSig b1 b2)
    (hka1 : HasKind interpSig [] a1 .star) (hka2 : HasKind interpSig [] a2 .star)
    (hkb1 : HasKind interpSig [] b1 .star) (hkb2 : HasKind interpSig [] b2 .star)
    (heA : CCandEquiv .star A1 A2) (heB : CCandEquiv .star B1 B2) :
    CCandEquiv .star (arrCCand a1 A1 b1 B1) (arrCCand a2 A2 b2 B2) := by
  have hx : forall t, (arrCCand a1 A1 b1 B1).1 t <-> (arrCCand a2 A2 b2 B2).1 t := fun t =>
    Iff.intro
      (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr hca hcb) (HasKind.tarr hka2 hkb2))
        (And.intro (fun s hs => (heB.1 _).mp (ht.2.1 s ((heA.1 s).mpr hs)))
          (fun s1 s2 h12 => (heB.2 _ _).mp (ht.2.2 s1 s2 ((heA.2 s1 s2).mpr h12)))))
      (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tarr hca.symm hcb.symm) (HasKind.tarr hka1 hkb1))
        (And.intro (fun s hs => (heB.1 _).mpr (ht.2.1 s ((heA.1 s).mp hs)))
          (fun s1 s2 h12 => (heB.2 _ _).mpr (ht.2.2 s1 s2 ((heA.2 s1 s2).mp h12)))))
  exact And.intro hx (fun t1 t2 => Iff.intro
    (fun h => And.intro ((hx t1).mp h.1) (And.intro ((hx t2).mp h.2.1)
      (fun s hs => (heB.2 _ _).mp (h.2.2 s ((heA.1 s).mpr hs)))))
    (fun h => And.intro ((hx t1).mpr h.1) (And.intro ((hx t2).mpr h.2.1)
      (fun s hs => (heB.2 _ _).mpr (h.2.2 s ((heA.1 s).mp hs))))))

/-- Congruence of `forallCCand` under beta-convertible body types and pointwise equivalent families. -/
theorem forallCCand_equiv {k : Kind} {b1 b2 : ITy}
    {F1 F2 : ITy -> CCandCarrier k -> CCandCarrier .star}
    (hcb : TyConv interpSig b1 b2)
    (hk1 : HasKind interpSig [] (.tforall k b1) .star) (hk2 : HasKind interpSig [] (.tforall k b2) .star)
    (hF : forall phi C, HasKind interpSig [] phi k -> IsCCand k phi C -> CCandEquiv .star (F1 phi C) (F2 phi C)) :
    CCandEquiv .star (forallCCand k b1 F1) (forallCCand k b2 F2) := by
  have hx : forall t, (forallCCand k b1 F1).1 t <-> (forallCCand k b2 F2).1 t := fun t =>
    Iff.intro
      (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tforall hcb) hk2)
        (fun phi C hphi hC => ((hF phi C hphi hC).1 _).mp (ht.2 phi C hphi hC)))
      (fun ht => And.intro (fterm_hasType_conv ht.1 (tyConv_tforall hcb.symm) hk1)
        (fun phi C hphi hC => ((hF phi C hphi hC).1 _).mpr (ht.2 phi C hphi hC)))
  exact And.intro hx (fun t1 t2 => Iff.intro
    (fun h => And.intro ((hx t1).mp h.1) (And.intro ((hx t2).mp h.2.1)
      (fun phi C hphi hC => ((hF phi C hphi hC).2 _ _).mp (h.2.2 phi C hphi hC))))
    (fun h => And.intro ((hx t1).mpr h.1) (And.intro ((hx t2).mpr h.2.1)
      (fun phi C hphi hC => ((hF phi C hphi hC).2 _ _).mpr (h.2.2 phi C hphi hC)))))

/-- Lifting a closed type environment under one binder preserves well-kindedness of `tySubst`. -/
theorem hasKind_tySubst_upTySubst {Delta : List Kind} {k0 : Kind} {body : ITy}
    (hbody : HasKind interpSig (k0 :: Delta) body .star) {omega : Nat -> ITy}
    (ho : ClosedTyEnv Delta omega) :
    HasKind interpSig [k0] (tySubst (upTySubst omega) body) .star :=
  hasKind_tySubst hbody (fun i ki hg => by
    cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (ho j ki hg))

/-- Simultaneous proof of **Lemma A.20** (`cInterpTy` yields a valid comparison candidate) and
extensionality `CCandEquiv` with respect to beta-convertible `omega` and equivalent `xi`. -/
theorem lemmaA_20_and_ext {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) :
    (forall (omega : Nat -> ITy) (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)),
      ClosedTyEnv Delta omega -> IsCCandEnv Delta omega xi ->
      IsCCand k (tySubst omega sigma) (cInterpTy Delta sigma k omega xi)) /\
    (forall (o1 o2 : Nat -> ITy) (x1 x2 : (i : Nat) -> CCandCarrier (listGetKind Delta i)),
      ClosedTyEnv Delta o1 -> ClosedTyEnv Delta o2 ->
      IsCCandEnv Delta o1 x1 -> IsCCandEnv Delta o2 x2 ->
      (forall i ki, ctxGet Delta i = some ki -> TyConv interpSig (o1 i) (o2 i)) ->
      (forall i ki, ctxGet Delta i = some ki -> CCandEquiv (listGetKind Delta i) (x1 i) (x2 i)) ->
      CCandEquiv k (cInterpTy Delta sigma k o1 x1) (cInterpTy Delta sigma k o2 x2)) := by
  induction hk with
  | @tvar D i ki hg =>
      have hl := listGetKind_eq_of_ctxGet D i ki hg
      exact And.intro
        (fun _ _ _ hxi => by simp only [tySubst, cInterpTy]; cases hl; rw [castCCand_self]; exact hxi i _ hg)
        (fun _ _ _ _ _ _ _ _ _ hxeq => by
          simp only [cInterpTy]; cases hl; rw [castCCand_self, castCCand_self]; exact hxeq i _ hg)
  | tconst c =>
      cases c; exact And.intro (fun _ _ _ _ => natCCand_isCCand)
        (fun _ _ _ _ _ _ _ _ _ _ => And.intro (fun _ => Iff.rfl) (fun _ _ => Iff.rfl))
  | @tarr D a b ha hb iha ihb =>
      refine And.intro (fun omega xi ho hx =>
        isCCand_arrCCand (hasKind_tySubst ha ho) (hasKind_tySubst hb ho)
          (iha.1 omega xi ho hx) (ihb.1 omega xi ho hx))
        (fun o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc =>
          arrCCand_equiv (tyConv_tySubst_agree_ctx ha hoc) (tyConv_tySubst_agree_ctx hb hoc)
            (hasKind_tySubst ha ho1) (hasKind_tySubst ha ho2) (hasKind_tySubst hb ho1) (hasKind_tySubst hb ho2)
            (iha.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc) (ihb.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc))
  | @tforall D k0 body hbody ihbody =>
      constructor
      . intro omega xi ho hx
        refine isCCand_forallCCand (hasKind_tySubst_upTySubst hbody ho) (fun phi C hphi hC => ?_)
        rw [tySubst1_upTySubst omega body phi]
        exact ihbody.1 (consTy phi omega) (consCCand k0 D C xi)
          (closedTyEnv_cons ho hphi) (isCCandEnv_cons hx hC)
      . intro o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc
        have hup : forall i ki, ctxGet (k0 :: D) i = some ki ->
            TyConv interpSig (upTySubst o1 i) (upTySubst o2 i) := fun i ki hg => by
          cases i with | zero => exact Conv.refl _ | succ j => exact tyConv_tyRename _ (hoc j ki hg)
        exact forallCCand_equiv (tyConv_tySubst_agree_ctx hbody hup)
          (HasKind.tforall (hasKind_tySubst_upTySubst hbody ho1))
          (HasKind.tforall (hasKind_tySubst_upTySubst hbody ho2)) (fun phi C hphi hC =>
            ihbody.2 _ _ _ _ (closedTyEnv_cons ho1 hphi) (closedTyEnv_cons ho2 hphi)
              (isCCandEnv_cons hx1 hC) (isCCandEnv_cons hx2 hC)
              (fun i ki hg => by cases i with | zero => exact Conv.refl phi | succ j => exact hoc j ki hg)
              (fun i ki hg => by
                cases i with | zero => exact ccandEquiv_refl_of_isCCand hC | succ j => exact hxc j ki hg))
  | @tapp D f a k1 k2 hf ha ihf iha =>
      have hkf := inferKindTotal_eq_of_hasKind hf
      constructor
      . intro omega xi ho hx; simp only [tySubst, cInterpTy, hkf, castCCand_self]
        exact (ihf.1 omega xi ho hx).1 (tySubst omega a) (cInterpTy D a k1 omega xi)
          (hasKind_tySubst ha ho) (iha.1 omega xi ho hx)
      . intro o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc; simp only [cInterpTy, hkf, castCCand_self]
        exact (ihf.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc) _ _ _ _
          (hasKind_tySubst ha ho1) (hasKind_tySubst ha ho2) (tyConv_tySubst_agree_ctx ha hoc)
          (iha.1 o1 x1 ho1 hx1) (iha.1 o2 x2 ho2 hx2) (iha.2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc)
  | @tlam D k1 k2 body hbody ihbody =>
      constructor
      . intro omega xi ho hx
        refine And.intro (fun sig C hks hC => ?_) (fun s1 s2 C1 C2 hks1 hks2 hc hC1 hC2 hCeq => ?_)
        . simp only [tySubst, cInterpTy, castCCand_self]
          have hsub : TyConv interpSig (.tapp (.tlam k1 (tySubst (upTySubst omega) body)) sig)
              (tySubst (consTy sig omega) body) := by
            rw [<- tySubst1_upTySubst omega body sig]; exact Conv.of_redStar (RedStar.single (TyBeta.beta k1 _ sig))
          exact (lemmaA_18_isCCand_tyConv k2 hsub (HasKind.tapp (hasKind_tySubst (HasKind.tlam hbody) ho) hks)
            (hasKind_tySubst hbody (closedTyEnv_cons ho hks))).mpr
            (ihbody.1 (consTy sig omega) (consCCand k1 D C xi) (closedTyEnv_cons ho hks) (isCCandEnv_cons hx hC))
        . simp only [cInterpTy, castCCand_self]
          exact ihbody.2 _ _ _ _ (closedTyEnv_cons ho hks1) (closedTyEnv_cons ho hks2)
            (isCCandEnv_cons hx hC1) (isCCandEnv_cons hx hC2)
            (fun i _ _ => by cases i with | zero => exact hc | succ _ => exact Conv.refl _)
            (fun i ki hg => by
              cases i with | zero => exact hCeq | succ j => exact ccandEquiv_refl_of_isCCand (hx j ki hg))
      . intro o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc s1 s2 C1 C2 hks1 hks2 hc hC1 hC2 hCeq
        simp only [cInterpTy, castCCand_self]
        exact ihbody.2 _ _ _ _ (closedTyEnv_cons ho1 hks1) (closedTyEnv_cons ho2 hks2)
          (isCCandEnv_cons hx1 hC1) (isCCandEnv_cons hx2 hC2)
          (fun i ki hg => by cases i with | zero => exact hc | succ j => exact hoc j ki hg)
          (fun i ki hg => by cases i with | zero => exact hCeq | succ j => exact hxc j ki hg)

/-- **Lemma A.20 (Czajka & Kop 2019, Appendix A.2):** Every well-kinded type constructor
interprets to a valid comparison candidate. -/
theorem lemmaA_20_cInterpTy_isCCand {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) {omega : Nat -> ITy}
    {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCCandEnv Delta omega xi) :
    IsCCand k (tySubst omega sigma) (cInterpTy Delta sigma k omega xi) :=
  (lemmaA_20_and_ext hk).1 omega xi ho hx

/-- Extensionality projection of `lemmaA_20_and_ext`. -/
theorem cInterpTy_ext {Delta : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) {o1 o2 : Nat -> ITy}
    {x1 x2 : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho1 : ClosedTyEnv Delta o1) (ho2 : ClosedTyEnv Delta o2)
    (hx1 : IsCCandEnv Delta o1 x1) (hx2 : IsCCandEnv Delta o2 x2)
    (hoc : forall i ki, ctxGet Delta i = some ki -> TyConv interpSig (o1 i) (o2 i))
    (hxc : forall i ki, ctxGet Delta i = some ki -> CCandEquiv (listGetKind Delta i) (x1 i) (x2 i)) :
    CCandEquiv k (cInterpTy Delta sigma k o1 x1) (cInterpTy Delta sigma k o2 x2) :=
  (lemmaA_20_and_ext hk).2 o1 o2 x1 x2 ho1 ho2 hx1 hx2 hoc hxc

/-- **Lemma A.21 (Czajka & Kop 2019, Appendix A.2):** `plus, mult in [[forall a. a -> a -> a]]`. -/
theorem lemmaA_21_binOp (op : BinOp) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CCandCarrier (listGetKind [] i)) :
    (cInterpTy [] (.tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0)))) .star omega xi).1
      (FTerm.const op.toSym) := by
  have hc : IsClosedITerm (FTerm.const op.toSym)
      (.tforall .star (.tarr (.tvar 0) (.tarr (.tvar 0) (.tvar 0)))) := by
    cases op <;> exact Exists.intro (.const _) (And.intro rfl (HasType.const (F := interpTermSig) _))
  refine And.intro hc (fun tau C hkt hC => ?_)
  have ht1 : IsClosedITerm (FTerm.tapp (FTerm.const op.toSym) tau) (.tarr tau (.tarr tau tau)) :=
    fterm_hasType_tapp hc hkt
  refine And.intro ht1 (And.intro (fun t1 h1 => ?_) (fun t1 t1' h11' => ?_))
  . refine And.intro (fterm_hasType_app ht1 (hC.mem_closed h1))
      (And.intro (fun t2 h2 => hC.mem_binOp op h1 h2)
        (fun t2 t2' h22' => hC.rel_binOp op (hC.rel_refl h1) h22'))
  . have ht1_mem : (arrCCand tau C tau C).1 (FTerm.app (FTerm.tapp (FTerm.const op.toSym) tau) t1) :=
      And.intro (fterm_hasType_app ht1 (hC.mem_closed (hC.rel_mem h11').1))
        (And.intro (fun t2 h2 => hC.mem_binOp op (hC.rel_mem h11').1 h2)
          (fun t2 t2' h22' => hC.rel_binOp op (hC.rel_refl (hC.rel_mem h11').1) h22'))
    have ht1'_mem : (arrCCand tau C tau C).1 (FTerm.app (FTerm.tapp (FTerm.const op.toSym) tau) t1') :=
      And.intro (fterm_hasType_app ht1 (hC.mem_closed (hC.rel_mem h11').2))
        (And.intro (fun t2 h2 => hC.mem_binOp op (hC.rel_mem h11').2 h2)
          (fun t2 t2' h22' => hC.rel_binOp op (hC.rel_refl (hC.rel_mem h11').2) h22'))
    exact And.intro ht1_mem (And.intro ht1'_mem (fun u hu => hC.rel_binOp op h11' (hC.rel_refl hu)))

/-- **Lemma A.22 (Czajka & Kop 2019, Appendix A.2):** `lift in [[forall a. nat -> a]]`. -/
theorem lemmaA_22_lift (omega : Nat -> ITy) (xi : (i : Nat) -> CCandCarrier (listGetKind [] i)) :
    (cInterpTy [] (.tforall .star (.tarr ITy.nat (.tvar 0))) .star omega xi).1
      (FTerm.const InterpSym.lift) := by
  have hc : IsClosedITerm (FTerm.const InterpSym.lift) (.tforall .star (.tarr ITy.nat (.tvar 0))) :=
    Exists.intro (.const .lift) (And.intro rfl (HasType.const (F := interpTermSig) .lift))
  exact And.intro hc (fun tau C hkt hC =>
    And.intro (fterm_hasType_tapp hc hkt)
      (And.intro (fun s hs => hC.mem_lift hs) (fun _ _ h12 => hC.rel_lift h12)))

/-- **Lemma A.23 (Czajka & Kop 2019, Appendix A.2):** `flatten in [[forall a. a -> nat]]`. -/
theorem lemmaA_23_flatten (omega : Nat -> ITy) (xi : (i : Nat) -> CCandCarrier (listGetKind [] i)) :
    (cInterpTy [] (.tforall .star (.tarr (.tvar 0) ITy.nat)) .star omega xi).1
      (FTerm.const InterpSym.flatten) := by
  have hc : IsClosedITerm (FTerm.const InterpSym.flatten) (.tforall .star (.tarr (.tvar 0) ITy.nat)) :=
    Exists.intro (.const .flatten) (And.intro rfl (HasType.const (F := interpTermSig) .flatten))
  exact And.intro hc (fun tau C hkt hC =>
    And.intro (fterm_hasType_tapp hc hkt)
      (And.intro (fun s hs => isClosedITerm_flatten hkt (hC.mem_closed hs))
        (fun _ _ h12 => hC.rel_flatten h12)))

/-- Helper: transport of `IsCCand` along equal kinds via `castCCand`. -/
theorem isCCand_castCCand {k1 k2 : Kind} (hk : k1 = k2) {tau : ITy} {C : CCandCarrier k1}
    (hC : IsCCand k1 tau C) : IsCCand k2 tau (castCCand k1 k2 C) := by
  cases hk; rw [castCCand_self]; exact hC

/-- Helper: reflexivity of `CCandEquiv` after transporting one candidate across equal kinds. -/
theorem ccandEquiv_castCCand_both {k1 k2 k3 : Kind} (h1 : k1 = k3) (h2 : k2 = k3)
    {tau : ITy} {C : CCandCarrier k1} (hC : IsCCand k1 tau C) :
    CCandEquiv k3 (castCCand k1 k3 C) (castCCand k2 k3 (castCCand k1 k2 C)) := by
  cases h1; cases h2; rw [castCCand_self, castCCand_self]; exact ccandEquiv_refl_of_isCCand hC

/-- Renaming invariance of `cInterpTy` (preliminary to Lemma A.24). -/
theorem cInterpTy_tyRename {Delta Delta' : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) {rho : Nat -> Nat}
    (hrho : forall i ki, ctxGet Delta i = some ki -> ctxGet Delta' (rho i) = some ki)
    {omega' : Nat -> ITy} {xi' : (i : Nat) -> CCandCarrier (listGetKind Delta' i)}
    (ho' : ClosedTyEnv Delta' omega') (hx' : IsCCandEnv Delta' omega' xi') :
    CCandEquiv k
      (cInterpTy Delta' (tyRename rho sigma) k omega' xi')
      (cInterpTy Delta sigma k (fun i => omega' (rho i))
        (fun i => castCCand (listGetKind Delta' (rho i)) (listGetKind Delta i) (xi' (rho i)))) := by
  have ho_sub : ClosedTyEnv Delta (fun i => omega' (rho i)) := fun i ki hg => ho' (rho i) ki (hrho i ki hg)
  have hx_sub : IsCCandEnv Delta (fun i => omega' (rho i))
      (fun i => castCCand (listGetKind Delta' (rho i)) (listGetKind Delta i) (xi' (rho i))) :=
    fun i ki hg => isCCand_castCCand
      ((listGetKind_eq_of_ctxGet Delta' (rho i) ki (hrho i ki hg)).trans
        (listGetKind_eq_of_ctxGet Delta i ki hg).symm)
      (hx' (rho i) ki (hrho i ki hg))
  induction hk generalizing Delta' rho omega' xi' with
  | @tvar D i ki hg =>
      exact ccandEquiv_castCCand_both
        (listGetKind_eq_of_ctxGet Delta' (rho i) ki (hrho i ki hg))
        (listGetKind_eq_of_ctxGet D i ki hg) (hx' (rho i) ki (hrho i ki hg))
  | tconst c => cases c; exact And.intro (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  | @tarr D a b ha hb iha ihb =>
      have hsuba := tySubst_tyRename omega' rho a
      have hsubb := tySubst_tyRename omega' rho b
      exact arrCCand_equiv (by rw [hsuba]; exact Conv.refl _) (by rw [hsubb]; exact Conv.refl _)
        (by rw [hsuba]; exact hasKind_tySubst ha ho_sub) (hasKind_tySubst ha ho_sub)
        (by rw [hsubb]; exact hasKind_tySubst hb ho_sub) (hasKind_tySubst hb ho_sub)
        (iha hrho ho' hx' ho_sub hx_sub) (ihb hrho ho' hx' ho_sub hx_sub)
  | @tforall D k0 body hbody ihbody =>
      have hsub : tySubst (upTySubst omega') (tyRename (upRen rho) body) =
          tySubst (upTySubst (fun i => omega' (rho i))) body := by
        rw [tySubst_tyRename]; congr 1; funext i; cases i <;> rfl
      have hkf := HasKind.tforall (hasKind_tySubst_upTySubst hbody ho_sub)
      refine forallCCand_equiv (by rw [hsub]; exact Conv.refl _) (by rw [hsub]; exact hkf) hkf
        (fun phi C hkp hC => ?_)
      have ho_u : ClosedTyEnv (k0 :: D) (fun i => consTy phi omega' (upRen rho i)) := fun i ki hg => by
        cases i with | zero => cases Option.some.inj hg; exact hkp | succ j => exact ho' (rho j) ki (hrho j ki hg)
      have hx_u : IsCCandEnv (k0 :: D) (fun i => consTy phi omega' (upRen rho i))
          (fun i => castCCand (listGetKind (k0 :: Delta') (upRen rho i)) (listGetKind (k0 :: D) i)
            (consCCand k0 Delta' C xi' (upRen rho i))) := fun i ki hg => by
        cases i with
        | zero => simp only [upRen, listGetKind, consTy, consCCand, castCCand_self]; exact hC
        | succ j => exact hx_sub j ki hg
      have hstep := ihbody (Delta' := k0 :: Delta') (rho := upRen rho)
        (fun i ki hg => by cases i with | zero => exact hg | succ j => exact hrho j ki hg)
        (closedTyEnv_cons ho' hkp) (isCCandEnv_cons hx' hC) ho_u hx_u
      exact ccandEquiv_trans hstep (cInterpTy_ext hbody ho_u (closedTyEnv_cons ho_sub hkp) hx_u
        (isCCandEnv_cons hx_sub hC) (fun i _ _ => by cases i <;> exact Conv.refl _)
        (fun i ki hg => by
          cases i with
          | zero => simp only [upRen, listGetKind, consCCand, castCCand_self]; exact ccandEquiv_refl_of_isCCand hC
          | succ j => exact ccandEquiv_refl_of_isCCand (hx_sub j ki hg)))
  | @tapp D f a k1 k2 hf ha ihf iha =>
      have hkf := inferKindTotal_eq_of_hasKind hf
      have hkf' := inferKindTotal_eq_of_hasKind (hasKind_tyRename hf hrho)
      have hsuba := tySubst_tyRename omega' rho a
      simp only [tyRename, cInterpTy, hkf, hkf', castCCand_self, hsuba]
      exact (ihf hrho ho' hx' ho_sub hx_sub) _ _ _ _
        (hasKind_tySubst ha ho_sub) (hasKind_tySubst ha ho_sub) (Conv.refl _)
        (by rw [<- hsuba]; exact lemmaA_20_cInterpTy_isCCand (hasKind_tyRename ha hrho) ho' hx')
        (lemmaA_20_cInterpTy_isCCand ha ho_sub hx_sub) (iha hrho ho' hx' ho_sub hx_sub)
  | @tlam D k1 k2 body hbody ihbody =>
      intro s1 s2 C1 C2 hks1 hks2 hc hC1 hC2 hCeq
      simp only [tyRename, cInterpTy, castCCand_self]
      have ho_u : ClosedTyEnv (k1 :: D) (fun i => consTy s1 omega' (upRen rho i)) := fun i ki hg => by
        cases i with | zero => cases Option.some.inj hg; exact hks1 | succ j => exact ho' (rho j) ki (hrho j ki hg)
      have hx_u : IsCCandEnv (k1 :: D) (fun i => consTy s1 omega' (upRen rho i))
          (fun i => castCCand (listGetKind (k1 :: Delta') (upRen rho i)) (listGetKind (k1 :: D) i)
            (consCCand k1 Delta' C1 xi' (upRen rho i))) := fun i ki hg => by
        cases i with
        | zero => simp only [upRen, listGetKind, consTy, consCCand, castCCand_self]; exact hC1
        | succ j => exact hx_sub j ki hg
      have hstep := ihbody (Delta' := k1 :: Delta') (rho := upRen rho)
        (fun i ki hg => by cases i with | zero => exact hg | succ j => exact hrho j ki hg)
        (closedTyEnv_cons ho' hks1) (isCCandEnv_cons hx' hC1) ho_u hx_u
      exact ccandEquiv_trans hstep (cInterpTy_ext hbody ho_u (closedTyEnv_cons ho_sub hks2) hx_u
        (isCCandEnv_cons hx_sub hC2) (fun i _ _ => by cases i with | zero => exact hc | succ _ => exact Conv.refl _)
        (fun i ki hg => by
          cases i with
          | zero => simp only [upRen, listGetKind, consCCand, castCCand_self]; exact hCeq
          | succ j => exact ccandEquiv_refl_of_isCCand (hx_sub j ki hg)))

/-- Weakening corollary of `cInterpTy_tyRename`: `tyShift` ignores the newly pushed binder. -/
theorem cInterpTy_tyShift {Delta : List Kind} {sigma : ITy} {k k0 : Kind}
    (hk : HasKind interpSig Delta sigma k) {omega : Nat -> ITy}
    {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCCandEnv Delta omega xi)
    {phi : ITy} {C : CCandCarrier k0} (hkp : HasKind interpSig [] phi k0) (hC : IsCCand k0 phi C) :
    CCandEquiv k
      (cInterpTy (k0 :: Delta) (tyShift sigma) k (consTy phi omega) (consCCand k0 Delta C xi))
      (cInterpTy Delta sigma k omega xi) := by
  have hren := cInterpTy_tyRename hk (Delta' := k0 :: Delta) (rho := fun i => i + 1)
    (fun _ _ hg => hg) (closedTyEnv_cons ho hkp) (isCCandEnv_cons hx hC)
  have hfun : (fun i => castCCand (listGetKind (k0 :: Delta) (i + 1)) (listGetKind Delta i)
      (consCCand k0 Delta C xi (i + 1))) = xi := by
    funext i; exact castCCand_self (listGetKind Delta i) (xi i)
  rw [hfun] at hren; exact hren

/-- Helper: `IsCCandEnv` for interpreted type substitutions. -/
theorem isCCandEnv_tySubst {Delta Delta' : List Kind} {theta : Nat -> ITy}
    (htheta : forall i ki, ctxGet Delta i = some ki -> HasKind interpSig Delta' (theta i) ki)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CCandCarrier (listGetKind Delta' i)}
    (ho : ClosedTyEnv Delta' omega) (hx : IsCCandEnv Delta' omega xi) :
    IsCCandEnv Delta (fun i => tySubst omega (theta i))
      (fun i => cInterpTy Delta' (theta i) (listGetKind Delta i) omega xi) := by
  intro i ki hg
  have hkl : HasKind interpSig Delta' (theta i) (listGetKind Delta i) := by
    rw [listGetKind_eq_of_ctxGet Delta i ki hg]; exact htheta i ki hg
  exact lemmaA_20_cInterpTy_isCCand hkl ho hx

/-- **Lemma A.24 (Parallel Type Substitution, Czajka & Kop 2019, Appendix A.2):** Interpreting
`tySubst theta sigma` under `(omega, xi)` equals interpreting `sigma` under
`(tySubst omega o theta, cInterpTy o theta)`. -/
theorem lemmaA_24_cInterpTy_tySubst {Delta Delta' : List Kind} {sigma : ITy} {k : Kind}
    (hk : HasKind interpSig Delta sigma k) {theta : Nat -> ITy}
    (htheta : forall i ki, ctxGet Delta i = some ki -> HasKind interpSig Delta' (theta i) ki)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CCandCarrier (listGetKind Delta' i)}
    (ho : ClosedTyEnv Delta' omega) (hx : IsCCandEnv Delta' omega xi) :
    CCandEquiv k
      (cInterpTy Delta' (tySubst theta sigma) k omega xi)
      (cInterpTy Delta sigma k (fun i => tySubst omega (theta i))
        (fun i => cInterpTy Delta' (theta i) (listGetKind Delta i) omega xi)) := by
  have ho' : ClosedTyEnv Delta (fun i => tySubst omega (theta i)) :=
    fun i ki hg => hasKind_tySubst (htheta i ki hg) ho
  have hx' := isCCandEnv_tySubst htheta ho hx
  induction hk generalizing Delta' theta omega xi with
  | @tvar D i ki hg =>
      have hl := listGetKind_eq_of_ctxGet D i ki hg
      simp only [tySubst, cInterpTy]; cases hl; rw [castCCand_self]
      exact ccandEquiv_refl_of_isCCand (lemmaA_20_cInterpTy_isCCand (htheta i _ hg) ho hx)
  | tconst c => cases c; exact And.intro (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  | @tarr D a b ha hb iha ihb =>
      have hsuba := tySubst_comp omega theta a
      have hsubb := tySubst_comp omega theta b
      exact arrCCand_equiv (by rw [hsuba]; exact Conv.refl _) (by rw [hsubb]; exact Conv.refl _)
        (by rw [hsuba]; exact hasKind_tySubst ha ho') (hasKind_tySubst ha ho')
        (by rw [hsubb]; exact hasKind_tySubst hb ho') (hasKind_tySubst hb ho')
        (iha htheta ho hx ho' hx') (ihb htheta ho hx ho' hx')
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
      have hkf := HasKind.tforall (hasKind_tySubst_upTySubst hbody ho')
      refine forallCCand_equiv (by rw [hsub]; exact Conv.refl _) (by rw [hsub]; exact hkf) hkf
        (fun phi C hkp hC => ?_)
      have ho_u : ClosedTyEnv (k0 :: D) (fun i => tySubst (consTy phi omega) (upTySubst theta i)) :=
        fun i ki hg => hasKind_tySubst (htheta_up i ki hg) (closedTyEnv_cons ho hkp)
      have hx_u := isCCandEnv_tySubst htheta_up (closedTyEnv_cons ho hkp) (isCCandEnv_cons hx hC)
      have hih := ihbody (Delta' := k0 :: Delta') (theta := upTySubst theta) htheta_up
        (closedTyEnv_cons ho hkp) (isCCandEnv_cons hx hC) ho_u hx_u
      exact ccandEquiv_trans hih (cInterpTy_ext hbody ho_u (closedTyEnv_cons ho' hkp) hx_u
        (isCCandEnv_cons hx' hC)
        (fun i _ _ => by
          cases i with
          | zero => exact Conv.refl _
          | succ j => simp only [upTySubst, consTy, tySubst_consTy_tyShift]; exact Conv.refl _)
        (fun i ki hg => by
          cases i with
          | zero => simp only [upTySubst, listGetKind, cInterpTy, consCCand, castCCand_self]
                    exact ccandEquiv_refl_of_isCCand hC
          | succ j =>
              have hkl : HasKind interpSig Delta' (theta j) (listGetKind D j) := by
                rw [listGetKind_eq_of_ctxGet D j ki hg]; exact htheta j ki hg
              exact cInterpTy_tyShift hkl ho hx hkp hC))
  | @tapp D f a k1 k2 hf ha ihf iha =>
      have hkf := inferKindTotal_eq_of_hasKind hf
      have hkf' := inferKindTotal_eq_of_hasKind (hasKind_tySubst hf htheta)
      have hsuba := tySubst_comp omega theta a
      simp only [tySubst, cInterpTy, hkf, hkf', castCCand_self, hsuba]
      exact (ihf htheta ho hx ho' hx') _ _ _ _ (hasKind_tySubst ha ho') (hasKind_tySubst ha ho')
        (Conv.refl _) (by rw [<- hsuba]; exact lemmaA_20_cInterpTy_isCCand (hasKind_tySubst ha htheta) ho hx)
        (lemmaA_20_cInterpTy_isCCand ha ho' hx') (iha htheta ho hx ho' hx')
  | @tlam D k1 k2 body hbody ihbody =>
      have htheta_up : forall i ki, ctxGet (k1 :: D) i = some ki ->
          HasKind interpSig (k1 :: Delta') (upTySubst theta i) ki := fun i ki hg => by
        cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (htheta j ki hg)
      intro s1 s2 C1 C2 hks1 hks2 hc hC1 hC2 hCeq
      simp only [tySubst, cInterpTy, castCCand_self]
      have ho_u : ClosedTyEnv (k1 :: D) (fun i => tySubst (consTy s1 omega) (upTySubst theta i)) :=
        fun i ki hg => hasKind_tySubst (htheta_up i ki hg) (closedTyEnv_cons ho hks1)
      have hx_u := isCCandEnv_tySubst htheta_up (closedTyEnv_cons ho hks1) (isCCandEnv_cons hx hC1)
      have hih := ihbody (Delta' := k1 :: Delta') (theta := upTySubst theta) htheta_up
        (closedTyEnv_cons ho hks1) (isCCandEnv_cons hx hC1) ho_u hx_u
      exact ccandEquiv_trans hih (cInterpTy_ext hbody ho_u (closedTyEnv_cons ho' hks2) hx_u
        (isCCandEnv_cons hx' hC2)
        (fun i _ _ => by
          cases i with
          | zero => exact hc
          | succ j => simp only [upTySubst, consTy, tySubst_consTy_tyShift]; exact Conv.refl _)
        (fun i ki hg => by
          cases i with
          | zero => simp only [upTySubst, listGetKind, cInterpTy, consCCand, castCCand_self]; exact hCeq
          | succ j =>
              have hkl : HasKind interpSig Delta' (theta j) (listGetKind D j) := by
                rw [listGetKind_eq_of_ctxGet D j ki hg]; exact htheta j ki hg
              exact cInterpTy_tyShift hkl ho hx hks1 hC1))

/-- **Lemma A.24 (Single-Variable Specialization, Czajka & Kop 2019, Appendix A.2).** -/
theorem lemmaA_24_cInterpTy_tySubst1 {Delta : List Kind} {sigma tau : ITy} {k1 k2 : Kind}
    (hsig : HasKind interpSig (k1 :: Delta) sigma k2) (htau : HasKind interpSig Delta tau k1)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCCandEnv Delta omega xi) :
    CCandEquiv k2
      (cInterpTy Delta (tySubst1 sigma tau) k2 omega xi)
      (cInterpTy (k1 :: Delta) sigma k2 (consTy (tySubst omega tau) omega)
        (consCCand k1 Delta (cInterpTy Delta tau k1 omega xi) xi)) := by
  have htheta : forall i ki, ctxGet (k1 :: Delta) i = some ki ->
      HasKind interpSig Delta (consTy tau TyCon.tvar i) ki := fun i ki hg => by
    cases i with | zero => cases Option.some.inj hg; exact htau | succ j => exact HasKind.tvar hg
  exact ccandEquiv_trans (lemmaA_24_cInterpTy_tySubst hsig htheta ho hx)
    (cInterpTy_ext hsig (fun i ki hg => hasKind_tySubst (htheta i ki hg) ho)
      (closedTyEnv_cons ho (hasKind_tySubst htau ho)) (isCCandEnv_tySubst htheta ho hx)
      (isCCandEnv_cons hx (lemmaA_20_cInterpTy_isCCand htau ho hx))
      (fun i _ _ => by cases i <;> exact Conv.refl _)
      (fun i ki hg => by
        cases i with
        | zero => exact ccandEquiv_refl_of_isCCand (lemmaA_20_cInterpTy_isCCand htau ho hx)
        | succ j =>
            simp only [consTy, listGetKind, cInterpTy, consCCand, castCCand_self]
            exact ccandEquiv_refl_of_isCCand (hx j ki hg)))

/-- **Lemma A.25 (Czajka & Kop 2019, Appendix A.2):** Type application preserves both comparison
candidate membership and comparison order. -/
theorem lemmaA_25_tapp {Delta : List Kind} {sigma tau : ITy} {k : Kind}
    (hsig : HasKind interpSig (k :: Delta) sigma .star) (htau : HasKind interpSig Delta tau k)
    {omega : Nat -> ITy} {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCCandEnv Delta omega xi) :
    (forall t, (cInterpTy Delta (.tforall k sigma) .star omega xi).1 t ->
      (cInterpTy Delta (tySubst1 sigma tau) .star omega xi).1 (FTerm.tapp t (tySubst omega tau))) /\
    (forall t1 t2, (cInterpTy Delta (.tforall k sigma) .star omega xi).2 t1 t2 ->
      (cInterpTy Delta (tySubst1 sigma tau) .star omega xi).2
        (FTerm.tapp t1 (tySubst omega tau)) (FTerm.tapp t2 (tySubst omega tau))) := by
  have heq := lemmaA_24_cInterpTy_tySubst1 hsig htau ho hx
  have hkt := hasKind_tySubst htau ho
  have hCt := lemmaA_20_cInterpTy_isCCand htau ho hx
  exact And.intro
    (fun t ht => (heq.1 _).mpr (ht.2 (tySubst omega tau) (cInterpTy Delta tau k omega xi) hkt hCt))
    (fun t1 t2 h12 => (heq.2 _ _).mpr (h12.2.2 (tySubst omega tau) (cInterpTy Delta tau k omega xi) hkt hCt))

/-- One-step type beta-invariance of `cInterpTy` (core step of Lemma A.26). -/
theorem lemmaA_26_cInterpTy_tyBeta {Delta : List Kind} {s s' : ITy} {k : Kind}
    (hk : HasKind interpSig Delta s k) (hstep : TyBeta interpSig s s')
    {omega : Nat -> ITy} {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCCandEnv Delta omega xi) :
    CCandEquiv k (cInterpTy Delta s k omega xi) (cInterpTy Delta s' k omega xi) := by
  induction hstep generalizing Delta k omega xi with
  | beta k1 body a =>
      cases hk with | tapp hf ha => cases hf with | tlam hbody =>
        have hkf : inferKindTotal Delta (.tlam k1 body) = .arrow k1 k := by
          simp only [inferKindTotal, inferKindTotal_eq_of_hasKind hbody]
        simp only [cInterpTy, hkf, castCCand_self]
        exact ccandEquiv_symm (lemmaA_24_cInterpTy_tySubst1 hbody ha ho hx)
  | tarrL ha ih =>
      cases hk with | tarr hka hkb =>
        exact arrCCand_equiv (Conv.of_redStar (RedStar.single (tyBeta_tySubst omega ha))) (Conv.refl _)
          (hasKind_tySubst hka ho) (hasKind_tySubst (tyBeta_subject_reduction hka ha) ho)
          (hasKind_tySubst hkb ho) (hasKind_tySubst hkb ho)
          (ih hka ho hx) (ccandEquiv_refl_of_isCCand (lemmaA_20_cInterpTy_isCCand hkb ho hx))
  | tarrR hb ih =>
      cases hk with | tarr hka hkb =>
        exact arrCCand_equiv (Conv.refl _) (Conv.of_redStar (RedStar.single (tyBeta_tySubst omega hb)))
          (hasKind_tySubst hka ho) (hasKind_tySubst hka ho)
          (hasKind_tySubst hkb ho) (hasKind_tySubst (tyBeta_subject_reduction hkb hb) ho)
          (ccandEquiv_refl_of_isCCand (lemmaA_20_cInterpTy_isCCand hka ho hx)) (ih hkb ho hx)
  | @tforall k0 b b' hb ih =>
      cases hk with | tforall hkb =>
        exact forallCCand_equiv (Conv.of_redStar (RedStar.single (tyBeta_tySubst (upTySubst omega) hb)))
          (HasKind.tforall (hasKind_tySubst_upTySubst hkb ho))
          (HasKind.tforall (hasKind_tySubst_upTySubst (tyBeta_subject_reduction hkb hb) ho))
          (fun phi C hkp hC => ih hkb (closedTyEnv_cons ho hkp) (isCCandEnv_cons hx hC))
  | tappL hf ih =>
      cases hk with | tapp hkf hka =>
        have h1 := inferKindTotal_eq_of_hasKind hkf
        have h2 := inferKindTotal_eq_of_hasKind (tyBeta_subject_reduction hkf hf)
        simp only [cInterpTy, h1, h2, castCCand_self]
        have hca := lemmaA_20_cInterpTy_isCCand hka ho hx
        exact (ih hkf ho hx) _ _ _ _ (hasKind_tySubst hka ho) (hasKind_tySubst hka ho)
          (Conv.refl _) hca hca (ccandEquiv_refl_of_isCCand hca)
  | tappR ha ih =>
      cases hk with | tapp hkf hka =>
        have hka' := tyBeta_subject_reduction hka ha
        have h1 := inferKindTotal_eq_of_hasKind hkf
        simp only [cInterpTy, h1, castCCand_self]
        exact (lemmaA_20_cInterpTy_isCCand hkf ho hx).2 _ _ _ _
          (hasKind_tySubst hka ho) (hasKind_tySubst hka' ho)
          (Conv.of_redStar (RedStar.single (tyBeta_tySubst omega ha)))
          (lemmaA_20_cInterpTy_isCCand hka ho hx) (lemmaA_20_cInterpTy_isCCand hka' ho hx) (ih hka ho hx)
  | tlam hb ih =>
      cases hk with | tlam hkb =>
        intro s1 s2 C1 C2 hks1 hks2 hc hC1 hC2 hCeq
        simp only [cInterpTy, castCCand_self]
        exact ccandEquiv_trans (ih hkb (closedTyEnv_cons ho hks1) (isCCandEnv_cons hx hC1))
          (cInterpTy_ext (tyBeta_subject_reduction hkb hb)
            (closedTyEnv_cons ho hks1) (closedTyEnv_cons ho hks2)
            (isCCandEnv_cons hx hC1) (isCCandEnv_cons hx hC2)
            (fun i _ _ => by cases i with | zero => exact hc | succ _ => exact Conv.refl _)
            (fun i ki hg => by
              cases i with | zero => exact hCeq | succ j => exact ccandEquiv_refl_of_isCCand (hx j ki hg)))

/-- Multi-step type beta-invariance of `cInterpTy`. -/
theorem lemmaA_26_cInterpTy_tyBetaStar {Delta : List Kind} {s s' : ITy} {k : Kind}
    (hk : HasKind interpSig Delta s k) (hred : TyBetaStar interpSig s s')
    {omega : Nat -> ITy} {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCCandEnv Delta omega xi) :
    CCandEquiv k (cInterpTy Delta s k omega xi) (cInterpTy Delta s' k omega xi) := by
  induction hred with
  | refl => exact ccandEquiv_refl_of_isCCand (lemmaA_20_cInterpTy_isCCand hk ho hx)
  | tail hprev hstep ih =>
      exact ccandEquiv_trans ih (lemmaA_26_cInterpTy_tyBeta (tyBetaStar_subject_reduction hk hprev) hstep ho hx)

/-- **Lemma A.26 (Czajka & Kop 2019, Appendix A.2):** Beta-convertible well-kinded type
constructors have extensionally equal comparison candidate sets and relations. -/
theorem lemmaA_26_cInterpTy_tyConv {Delta : List Kind} {s s' : ITy} {k : Kind}
    (hk1 : HasKind interpSig Delta s k) (hk2 : HasKind interpSig Delta s' k)
    (hconv : TyConv interpSig s s') {omega : Nat -> ITy}
    {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)}
    (ho : ClosedTyEnv Delta omega) (hx : IsCCandEnv Delta omega xi) :
    CCandEquiv k (cInterpTy Delta s k omega xi) (cInterpTy Delta s' k omega xi) := by
  cases tyBeta_cr s s' hconv with | intro _ hw =>
    exact ccandEquiv_trans (lemmaA_26_cInterpTy_tyBetaStar hk1 hw.1 ho hx)
      (ccandEquiv_symm (lemmaA_26_cInterpTy_tyBetaStar hk2 hw.2 ho hx))

/-- Helper: closing a typed preterm via `(omega, g)` produces a closed interpretation term. -/
theorem isClosedITerm_tmSubst_tmTySubst {Delta : List Kind} {Gamma : List ITy} {t : IPreterm}
    {sigma : ITy} (ht : HasType interpSig interpTermSig Delta Gamma t sigma)
    {omega : Nat -> ITy} (ho : ClosedTyEnv Delta omega) {g : Nat -> IPreterm}
    (hg : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig [] [] (g i) (tySubst omega ty)) :
    IsClosedITerm (FTerm.mk (tmSubst g (tmTySubst omega t))) (tySubst omega sigma) := by
  refine Exists.intro _ (And.intro rfl (lemma2_6_tmSubst (lemma2_6_tmTySubst ht ho) (fun i ty hget => ?_)))
  rw [ctxGet_map] at hget
  cases h0 : ctxGet Gamma i with
  | none => rw [h0] at hget; cases hget
  | some t1 => rw [h0] at hget; cases Option.some.inj hget; exact hg i t1 h0

/-- Helper: extending a typed term substitution `g` by `u : tySubst omega ty` at index `0`. -/
theorem hasType_consTm_env {Gamma : List ITy} {ty : ITy} {omega : Nat -> ITy}
    {g : Nat -> IPreterm} {u : IPreterm}
    (hu : HasType interpSig interpTermSig [] [] u (tySubst omega ty))
    (hg : forall i t0, ctxGet Gamma i = some t0 ->
      HasType interpSig interpTermSig [] [] (g i) (tySubst omega t0)) :
    forall i t0, ctxGet (ty :: Gamma) i = some t0 ->
      HasType interpSig interpTermSig [] [] (consTm u g i) (tySubst omega t0) := fun i t0 hget => by
  cases i with | zero => cases Option.some.inj hget; exact hu | succ j => exact hg j t0 hget

/-- **Lemma A.27 (Fundamental Theorem of Comparison Candidates, Czajka & Kop 2019, Appendix A.2):**
For any well-typed preterm `Delta; Gamma |- t : sigma`, closed `omega`, `omega`-valuation `xi`,
and pointwise comparison-related substitutions `g1 >= g2`, the instances satisfy
`d1(t) >=^{xi,omega}_sigma d2(t)` (which also implies `d1(t), d2(t) in [[sigma]]^omega_xi`). -/
theorem lemmaA_27_fundamental {Delta : List Kind} {Gamma : List ITy} {t : IPreterm} {sigma : ITy}
    (ht : HasType interpSig interpTermSig Delta Gamma t sigma) (hwf : CtxWF interpSig Delta Gamma)
    {omega : Nat -> ITy} (ho : ClosedTyEnv Delta omega)
    {xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)} (hx : IsCCandEnv Delta omega xi)
    {g1 g2 : Nat -> IPreterm}
    (hg1_ty : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig [] [] (g1 i) (tySubst omega ty))
    (hg2_ty : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig [] [] (g2 i) (tySubst omega ty))
    (hg : forall i ty, ctxGet Gamma i = some ty ->
      (cInterpTy Delta ty .star omega xi).2 (FTerm.mk (g1 i)) (FTerm.mk (g2 i))) :
    (cInterpTy Delta sigma .star omega xi).2
      (FTerm.mk (tmSubst g1 (tmTySubst omega t)))
      (FTerm.mk (tmSubst g2 (tmTySubst omega t))) := by
  induction ht generalizing omega g1 g2 with
  | var hget _ => exact hg _ _ hget
  | const f =>
      have hcf := lemmaA_20_cInterpTy_isCCand (hasKind_of_nil (interpTermSig.typeOf_kind f)) ho hx
      have hmem : (cInterpTy _ (interpSymType f) .star omega xi).1 (FTerm.const f) := by
        cases f with
        | natLit n => exact isClosedITerm_natLit n
        | plus => exact lemmaA_21_binOp .plus omega (fun _ => defaultCCand _)
        | mult => exact lemmaA_21_binOp .mult omega (fun _ => defaultCCand _)
        | lift => exact lemmaA_22_lift omega (fun _ => defaultCCand _)
        | flatten => exact lemmaA_23_flatten omega (fun _ => defaultCCand _)
      exact hcf.rel_refl hmem
  | @lam D G ty ret body hty hbody ih =>
      have hCty := lemmaA_20_cInterpTy_isCCand hty ho hx
      have hCret := lemmaA_20_cInterpTy_isCCand (hasType_type_kind hbody) ho hx
      have hwf' := ctxWF_cons hwf hty
      have hbeta : forall (g : Nat -> IPreterm) (u : IPreterm),
          IStep (FTerm.app (FTerm.mk (tmSubst g (tmTySubst omega (.lam ty body)))) (FTerm.mk u))
            (FTerm.mk (tmSubst (consTm u g) (tmTySubst omega body))) := fun g u => by
        show IStep (FTerm.app (FTerm.lam (tySubst omega ty)
            (FTerm.mk (tmSubst (upTmSubst g) (tmTySubst omega body)))) (FTerm.mk u)) _
        rw [<- tmSubst1_upTmSubst g (tmTySubst omega body) u]
        exact istep_betaTm (tySubst omega ty) _ (FTerm.mk u)
      have happ_rel : forall (ga gb : Nat -> IPreterm)
          (hga : forall i t0, ctxGet G i = some t0 -> HasType interpSig interpTermSig [] [] (ga i) (tySubst omega t0))
          (hgb : forall i t0, ctxGet G i = some t0 -> HasType interpSig interpTermSig [] [] (gb i) (tySubst omega t0))
          (hgab : forall i t0, ctxGet G i = some t0 ->
            (cInterpTy D t0 .star omega xi).2 (FTerm.mk (ga i)) (FTerm.mk (gb i)))
          {s1 s2 : ITerm}, (cInterpTy D ty .star omega xi).2 s1 s2 ->
          (cInterpTy D ret .star omega xi).2
            (FTerm.app (FTerm.mk (tmSubst ga (tmTySubst omega (.lam ty body)))) s1)
            (FTerm.app (FTerm.mk (tmSubst gb (tmTySubst omega (.lam ty body)))) s2) :=
        fun ga gb hga hgb hgab {_ _} h12 => by
        cases hCty.mem_closed (hCty.rel_mem h12).1 with | intro u1 hu1 =>
          cases hCty.mem_closed (hCty.rel_mem h12).2 with | intro u2 hu2 =>
            have hstep := ih hwf' ho hx (hasType_consTm_env hu1.2 hga) (hasType_consTm_env hu2.2 hgb)
              (fun i t0 hget => by
                cases i with
                | zero => cases Option.some.inj hget; dsimp only [consTm]; rw [<- hu1.1, <- hu2.1]; exact h12
                | succ j => exact hgab j t0 hget)
            rw [hu1.1, hu2.1]
            exact hCret.rel_bstepL
              (hCret.rel_bstepR hstep
                (fterm_hasType_app (isClosedITerm_tmSubst_tmTySubst (HasType.lam hty hbody) ho hgb)
                  (Exists.intro u2 (And.intro rfl hu2.2))) (hbeta gb u2))
              (fterm_hasType_app (isClosedITerm_tmSubst_tmTySubst (HasType.lam hty hbody) ho hga)
                (Exists.intro u1 (And.intro rfl hu1.2))) (hbeta ga u1)
      have hside : forall (g : Nat -> IPreterm)
          (hgt : forall i t0, ctxGet G i = some t0 -> HasType interpSig interpTermSig [] [] (g i) (tySubst omega t0))
          (hgg : forall i t0, ctxGet G i = some t0 ->
            (cInterpTy D t0 .star omega xi).2 (FTerm.mk (g i)) (FTerm.mk (g i))),
          (arrCCand (tySubst omega ty) (cInterpTy D ty .star omega xi)
            (tySubst omega ret) (cInterpTy D ret .star omega xi)).1
            (FTerm.mk (tmSubst g (tmTySubst omega (.lam ty body)))) := fun g hgt hgg =>
        And.intro (isClosedITerm_tmSubst_tmTySubst (HasType.lam hty hbody) ho hgt)
          (And.intro (fun _ hs => (hCret.rel_mem (happ_rel g g hgt hgt hgg (hCty.rel_refl hs))).1)
            (fun _ _ h12 => happ_rel g g hgt hgt hgg h12))
      have hgg1 : forall i t0, ctxGet G i = some t0 ->
          (cInterpTy D t0 .star omega xi).2 (FTerm.mk (g1 i)) (FTerm.mk (g1 i)) := fun i t0 hget =>
        (lemmaA_20_cInterpTy_isCCand (hwf i t0 hget) ho hx).rel_refl
          ((lemmaA_20_cInterpTy_isCCand (hwf i t0 hget) ho hx).rel_mem (hg i t0 hget)).1
      have hgg2 : forall i t0, ctxGet G i = some t0 ->
          (cInterpTy D t0 .star omega xi).2 (FTerm.mk (g2 i)) (FTerm.mk (g2 i)) := fun i t0 hget =>
        (lemmaA_20_cInterpTy_isCCand (hwf i t0 hget) ho hx).rel_refl
          ((lemmaA_20_cInterpTy_isCCand (hwf i t0 hget) ho hx).rel_mem (hg i t0 hget)).2
      exact And.intro (hside g1 hg1_ty hgg1) (And.intro (hside g2 hg2_ty hgg2)
        (fun _ hs => happ_rel g1 g2 hg1_ty hg2_ty hg (hCty.rel_refl hs)))
  | @tlam D G k0 ret body hbody ih =>
      have hwf' := ctxWF_tyShift (k := k0) hwf
      have hlt1 := isClosedITerm_tmSubst_tmTySubst (HasType.tlam hbody) ho hg1_ty
      have hlt2 := isClosedITerm_tmSubst_tmTySubst (HasType.tlam hbody) ho hg2_ty
      have hbeta : forall (g : Nat -> IPreterm) (phi : ITy),
          IStep (FTerm.tapp (FTerm.mk (tmSubst g (tmTySubst omega (.tlam k0 body)))) phi)
            (FTerm.mk (tmSubst g (tmTySubst (consTy phi omega) body))) := fun g phi => by
        show IStep (FTerm.tapp (FTerm.tlam k0
            (FTerm.mk (tmSubst (fun i => tmTyShift (g i)) (tmTySubst (upTySubst omega) body)))) phi) _
        rw [<- tmTySubst1_tmSubst_tmTyShift g omega body phi]; exact istep_betaTy k0 _ phi
      have hshift_ty : forall (g : Nat -> IPreterm) (phi : ITy),
          (forall i t0, ctxGet G i = some t0 -> HasType interpSig interpTermSig [] [] (g i) (tySubst omega t0)) ->
          forall i t0, ctxGet (G.map tyShift) i = some t0 ->
            HasType interpSig interpTermSig [] [] (g i) (tySubst (consTy phi omega) t0) := fun g phi hgt i t0 hget => by
        rw [ctxGet_map] at hget
        cases h0 : ctxGet G i with
        | none => rw [h0] at hget; cases hget
        | some t1 => rw [h0] at hget; cases Option.some.inj hget; rw [tySubst_consTy_tyShift]; exact hgt i t1 h0
      have hstep_all : forall (phi : ITy) (C : CCandCarrier k0)
          (hphi : HasKind interpSig [] phi k0) (hC : IsCCand k0 phi C),
          (cInterpTy (k0 :: D) ret .star (consTy phi omega) (consCCand k0 D C xi)).2
            (FTerm.tapp (FTerm.mk (tmSubst g1 (tmTySubst omega (.tlam k0 body)))) phi)
            (FTerm.tapp (FTerm.mk (tmSubst g2 (tmTySubst omega (.tlam k0 body)))) phi) := fun phi C hphi hC => by
        have hCr := lemmaA_20_cInterpTy_isCCand (hasType_type_kind hbody)
          (closedTyEnv_cons ho hphi) (isCCandEnv_cons hx hC)
        have hih := ih hwf' (closedTyEnv_cons ho hphi) (isCCandEnv_cons hx hC)
          (hshift_ty g1 phi hg1_ty) (hshift_ty g2 phi hg2_ty) (fun i t0 hget => by
            rw [ctxGet_map] at hget
            cases h0 : ctxGet G i with
            | none => rw [h0] at hget; cases hget
            | some t1 =>
                rw [h0] at hget; cases Option.some.inj hget
                exact ((cInterpTy_tyShift (hwf i t1 h0) ho hx hphi hC).2 _ _).mpr (hg i t1 h0))
        have ht1' : IsClosedITerm (FTerm.tapp (FTerm.mk (tmSubst g1 (tmTySubst omega (.tlam k0 body)))) phi)
            (tySubst (consTy phi omega) ret) := by
          rw [<- tySubst1_upTySubst omega ret phi]; exact fterm_hasType_tapp hlt1 hphi
        have ht2' : IsClosedITerm (FTerm.tapp (FTerm.mk (tmSubst g2 (tmTySubst omega (.tlam k0 body)))) phi)
            (tySubst (consTy phi omega) ret) := by
          rw [<- tySubst1_upTySubst omega ret phi]; exact fterm_hasType_tapp hlt2 hphi
        exact hCr.rel_bstepL (hCr.rel_bstepR hih ht2' (hbeta g2 phi)) ht1' (hbeta g1 phi)
      exact And.intro
        (And.intro hlt1 (fun phi C hphi hC =>
          ((lemmaA_20_cInterpTy_isCCand (hasType_type_kind hbody) (closedTyEnv_cons ho hphi)
            (isCCandEnv_cons hx hC)).rel_mem (hstep_all phi C hphi hC)).1))
        (And.intro
          (And.intro hlt2 (fun phi C hphi hC =>
            ((lemmaA_20_cInterpTy_isCCand (hasType_type_kind hbody) (closedTyEnv_cons ho hphi)
              (isCCandEnv_cons hx hC)).rel_mem (hstep_all phi C hphi hC)).2))
          hstep_all)
  | @app D G t1 t2 tau sig ht1 ht2 ih1 ih2 =>
      have h1 := ih1 hwf ho hx hg1_ty hg2_ty hg; have h2 := ih2 hwf ho hx hg1_ty hg2_ty hg
      have hCtau := lemmaA_20_cInterpTy_isCCand (hasType_type_kind ht2) ho hx
      have hCsig := lemmaA_20_cInterpTy_isCCand (hasType_type_kind (HasType.app ht1 ht2)) ho hx
      exact hCsig.rel_trans (h1.1.2.2 _ _ h2) (h1.2.2 _ (hCtau.rel_mem h2).2)
  | @tapp D G u k0 body ty hu hty ih =>
      have hkb : HasKind interpSig (k0 :: D) body .star := by cases hasType_type_kind hu with | tforall hk => exact hk
      exact (lemmaA_25_tapp hkb hty ho hx).2 _ _ (ih hwf ho hx hg1_ty hg2_ty hg)
  | @conv D G u tau tau' hu hconv hkt ih =>
      exact ((lemmaA_26_cInterpTy_tyConv (hasType_type_kind hu) hkt hconv ho hx).2 _ _).mp
        (ih hwf ho hx hg1_ty hg2_ty hg)

/-- **Corollary A.28 (Czajka & Kop 2019, Appendix A.2):** Every closed well-typed term `t : sigma`
belongs to `[[sigma]]`. -/
theorem corollaryA_28_closed_mem {t : ITerm} {sigma : ITy} (ht : IsClosedITerm t sigma)
    (omega : Nat -> ITy) (xi : (i : Nat) -> CCandCarrier (listGetKind [] i)) :
    (cInterpTy [] sigma .star omega xi).1 t := by
  cases ht with
  | intro p hp =>
      have hC := lemmaA_20_cInterpTy_isCCand (hasType_type_kind hp.2) (omega := omega) (xi := xi)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      have hfund := lemmaA_27_fundamental hp.2 (ctxWF_nil [])
        (omega := omega) (fun _ _ h => by cases h)
        (xi := xi) (fun _ _ h => by cases h)
        (g1 := Preterm.var) (g2 := Preterm.var)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      rw [tmSubst_tmTySubst_of_closed hp.2 omega Preterm.var] at hfund
      rw [hp.1]
      exact (hC.rel_mem hfund).1

/-- **Lemma A.29 (Czajka & Kop 2019, Appendix A.2):** For any closed type `sigma : *`, the
comparison candidate relation `>=_sigma` is contained in `ClosedIGe sigma`. -/
theorem lemmaA_29_rel_implies_closedIGe {sigma : ITy} {t1 t2 : ITerm}
    (hks : HasKind interpSig [] sigma .star) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CCandCarrier (listGetKind [] i))
    (h12 : (cInterpTy [] sigma .star omega xi).2 t1 t2) : ClosedIGe sigma t1 t2 := by
  have ho0 : ClosedTyEnv [] omega := fun _ _ h => by cases h
  have hx0 : IsCCandEnv [] omega xi := fun _ _ h => by cases h
  have hC := lemmaA_20_cInterpTy_isCCand hks ho0 hx0
  rw [tySubst_closed (hasKind_nil_isClosedTy hks) omega] at hC
  refine And.intro (hC.mem_closed (hC.rel_mem h12).1)
    (And.intro (hC.mem_closed (hC.rel_mem h12).2) (Exists.intro hks ?_))
  let P : ITy -> ITerm -> ITerm -> Prop := fun tau u1 u2 =>
    HasKind interpSig [] tau .star /\ IsNormalForm (TyBeta interpSig) tau /\
    (cInterpTy [] tau .star omega xi).2 u1 u2
  refine closedCoind_coind (P := P) (fun tau u1 u2 hp => ?_)
    (And.intro (nfBeta_hasKind sigma hks) (And.intro (nfBeta_isNormalForm sigma hks)
      (((lemmaA_26_cInterpTy_tyBetaStar hks (nfBeta_redStar sigma hks) ho0 hx0).2 t1 t2).mp h12)))
  have hCt := lemmaA_20_cInterpTy_isCCand hp.1 ho0 hx0
  rw [tySubst_closed (hasKind_nil_isClosedTy hp.1) omega] at hCt
  refine And.intro (hCt.mem_closed (hCt.rel_mem hp.2.2).1)
    (And.intro (hCt.mem_closed (hCt.rel_mem hp.2.2).2) (And.intro hp.1 (And.intro hp.2.1 ?_)))
  cases lemma4_11_closed_nf_interpType hp.1 hp.2.1 with
  | inl hnat => subst hnat; exact Or.inl (And.intro rfl (closedOrd_nat_iff.mp hp.2.2).2.2)
  | inr hrest => cases hrest with
    | inl harr => cases harr with | intro a ha => cases ha with | intro b hb =>
        subst hb; cases hp.1 with | tarr _ hkb =>
          exact Or.inr (Or.inl (Exists.intro a (Exists.intro b (And.intro rfl (fun q hq =>
            And.intro hkb (And.intro (fun w hw => hp.2.1 (.tarr a w) (TyBeta.tarrR hw))
              (hp.2.2.2.2 q (corollaryA_28_closed_mem hq.1 omega xi))))))))
    | inr hfa => cases hfa with | intro k hk => cases hk with | intro rho hrho =>
        subst hrho
        refine Or.inr (Or.inr (Exists.intro k (Exists.intro rho (And.intro rfl (fun phi hphi hbody => ?_)))))
        have hsub_rel : (cInterpTy [] (tySubst1 rho phi) .star omega xi).2 (FTerm.tapp u1 phi) (FTerm.tapp u2 phi) := by
          have h0 := (lemmaA_25_tapp hbody hphi ho0 hx0).2 u1 u2 hp.2.2
          rwa [tySubst_closed (hasKind_nil_isClosedTy hphi) omega] at h0
        have hsubk := hasKind_tySubst1 hbody hphi
        exact And.intro (nfBeta_hasKind _ hsubk) (And.intro (nfBeta_isNormalForm _ hsubk)
          (((lemmaA_26_cInterpTy_tyBetaStar hsubk (nfBeta_redStar _ hsubk) ho0 hx0).2 _ _).mp hsub_rel))

/-- **Corollary A.30 (Czajka & Kop 2019, Appendix A.2):** For every closed type `sigma : *`,
the comparison candidate relation `>=_sigma` coincides exactly with `ClosedIGe sigma`. -/
theorem corollaryA_30_rel_iff_closedIGe {sigma : ITy} {t1 t2 : ITerm}
    (hks : HasKind interpSig [] sigma .star) (omega : Nat -> ITy)
    (xi : (i : Nat) -> CCandCarrier (listGetKind [] i)) :
    (cInterpTy [] sigma .star omega xi).2 t1 t2 <-> ClosedIGe sigma t1 t2 := by
  refine Iff.intro (lemmaA_29_rel_implies_closedIGe hks omega xi) (fun hge => ?_)
  have hC := lemmaA_20_cInterpTy_isCCand hks (omega := omega) (xi := xi)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  rw [tySubst_closed (hasKind_nil_isClosedTy hks) omega] at hC
  exact hC.rel_of_ge (corollaryA_28_closed_mem hge.1 omega xi) (corollaryA_28_closed_mem hge.2.1 omega xi) hge

/-- **Lemma 4.26 (Parallel Substitution Form, Czajka & Kop 2019, Section 4.3):** Weak monotonicity
of parallel term substitution: if `g1 i >= g2 i` pointwise on `Gamma`, then
`FTerm.substP g1 t >= FTerm.substP g2 t`. -/
theorem lemma4_26_tmSubst_mono {Delta : List Kind} {Gamma Gamma' : List ITy} {t : ITerm} {tau : ITy}
    (hwf : CtxWF interpSig Delta Gamma) (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t tau)
    {g1 g2 : Nat -> IPreterm}
    (hg1_ty : forall i ty, ctxGet Gamma i = some ty -> HasType interpSig interpTermSig Delta Gamma' (g1 i) ty)
    (hg2_ty : forall i ty, ctxGet Gamma i = some ty -> HasType interpSig interpTermSig Delta Gamma' (g2 i) ty)
    (hg : forall i ty, ctxGet Gamma i = some ty -> IGe Delta Gamma' ty (FTerm.mk (g1 i)) (FTerm.mk (g2 i))) :
    IGe Delta Gamma' tau (FTerm.substP g1 t) (FTerm.substP g2 t) := by
  cases ht with | intro p hp =>
    rw [hp.1]
    refine And.intro (Exists.intro (tmSubst g1 p) (And.intro rfl (lemma2_6_tmSubst hp.2 hg1_ty)))
      (And.intro (Exists.intro (tmSubst g2 p) (And.intro rfl (lemma2_6_tmSubst hp.2 hg2_ty))) (fun C => ?_))
    let xi0 : (i : Nat) -> CCandCarrier (listGetKind [] i) := fun _ => natCCand
    let xiC : (i : Nat) -> CCandCarrier (listGetKind Delta i) :=
      fun i => cInterpTy [] (C.omega i) (listGetKind Delta i) C.omega xi0
    have hxiC : IsCCandEnv Delta C.omega xiC := fun i ki hget => by
      have hk0 : HasKind interpSig [] (C.omega i) (listGetKind Delta i) := by
        rw [listGetKind_eq_of_ctxGet Delta i ki hget]; exact C.omega_closed i ki hget
      have hres := lemmaA_20_cInterpTy_isCCand hk0 (omega := C.omega) (xi := xi0)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      rwa [tySubst_closed (hasKind_nil_isClosedTy hk0) C.omega] at hres
    let cg1 : Nat -> IPreterm := fun i => tmSubst C.gamma (tmTySubst C.omega (g1 i))
    let cg2 : Nat -> IPreterm := fun i => tmSubst C.gamma (tmTySubst C.omega (g2 i))
    have hcg_ty : forall (g : Nat -> IPreterm),
        (forall i ty, ctxGet Gamma i = some ty -> HasType interpSig interpTermSig Delta Gamma' (g i) ty) ->
        forall i ty, ctxGet Gamma i = some ty ->
          HasType interpSig interpTermSig [] [] (tmSubst C.gamma (tmTySubst C.omega (g i))) (tySubst C.omega ty) :=
      fun g hgt i ty hget => by
        refine lemma2_6_tmSubst (lemma2_6_tmTySubst (hgt i ty hget) C.omega_closed) (fun j _ hgj => ?_)
        rw [ctxGet_map] at hgj
        cases h0 : ctxGet Gamma' j with
        | none => rw [h0] at hgj; cases hgj
        | some t1 => rw [h0] at hgj; cases Option.some.inj hgj; exact C.gamma_typed j t1 h0
    have hceq : forall ty (hkt : HasKind interpSig Delta ty .star),
        CCandEquiv .star (cInterpTy [] (tySubst C.omega ty) .star C.omega xi0)
          (cInterpTy Delta ty .star C.omega xiC) := fun ty hkt =>
      ccandEquiv_trans (lemmaA_24_cInterpTy_tySubst hkt (Delta' := []) (theta := C.omega) C.omega_closed
        (omega := C.omega) (xi := xi0) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        (cInterpTy_ext hkt
          (fun i ki hget => hasKind_tySubst (C.omega_closed i ki hget) (fun _ _ h => by cases h)) C.omega_closed
          (isCCandEnv_tySubst C.omega_closed (fun _ _ h => by cases h) (fun _ _ h => by cases h)) hxiC
          (fun i ki hget => by
            rw [tySubst_closed (hasKind_nil_isClosedTy (C.omega_closed i ki hget)) C.omega]; exact Conv.refl _)
          (fun i ki hget => ccandEquiv_refl_of_isCCand (hxiC i ki hget)))
    have hfund := lemmaA_27_fundamental hp.2 hwf C.omega_closed hxiC (g1 := cg1) (g2 := cg2)
      (hcg_ty g1 hg1_ty) (hcg_ty g2 hg2_ty) (fun i ty hget =>
        ((hceq ty (hwf i ty hget)).2 _ _).mp
          ((corollaryA_30_rel_iff_closedIGe (hasKind_tySubst (hwf i ty hget) C.omega_closed) C.omega xi0).mpr
            ((hg i ty hget).2.2 C)))
    have hge := (corollaryA_30_rel_iff_closedIGe
      (hasKind_tySubst (hasType_type_kind hp.2) C.omega_closed) C.omega xi0).mp
      (((hceq tau (hasType_type_kind hp.2)).2 _ _).mpr hfund)
    have hcomp : forall g, C.apply (FTerm.substP g (FTerm.mk p)) =
        FTerm.mk (tmSubst (fun i => tmSubst C.gamma (tmTySubst C.omega (g i))) (tmTySubst C.omega p)) := fun g => by
      show FTerm.mk (tmSubst C.gamma (tmTySubst C.omega (tmSubst g p))) = _
      rw [tmTySubst_tmSubst, tmSubst_comp]
    rw [hcomp g1, hcomp g2]; exact hge

/-- **Lemma 4.26 (Weak Monotonicity, Czajka & Kop 2019, Section 4.3):** If `s >=_sigma s'` and
`Delta; sigma :: Gamma |- t : tau`, then `t[0 := s] >=_tau t[0 := s']`. -/
theorem lemma4_26_weak_monotonicity {Delta : List Kind} {Gamma : List ITy} {sigma tau : ITy}
    {t s s' : ITerm} (hwf : CtxWF interpSig Delta Gamma)
    (ht : FTerm.HasType interpSig interpTermSig Delta (sigma :: Gamma) t tau)
    (hss' : IGe Delta Gamma sigma s s') :
    IGe Delta Gamma tau (FTerm.tmSubst1 t s) (FTerm.tmSubst1 t s') := by
  cases hss'.1 with | intro u1 hu1 => cases hss'.2.1 with | intro u2 hu2 =>
    have hcons : forall (u : IPreterm), HasType interpSig interpTermSig Delta Gamma u sigma ->
        forall i ty, ctxGet (sigma :: Gamma) i = some ty ->
          HasType interpSig interpTermSig Delta Gamma (consTm u Preterm.var i) ty := fun u hu i ty hget => by
      cases i with | zero => cases Option.some.inj hget; exact hu | succ j => exact HasType.var hget (hwf j ty hget)
    have hres := lemma4_26_tmSubst_mono (ctxWF_cons hwf (fterm_hasType_kind hss'.1)) ht
      (g1 := consTm u1 Preterm.var) (g2 := consTm u2 Preterm.var) (hcons u1 hu1.2) (hcons u2 hu2.2) (fun i ty hget => by
        cases i with
        | zero => cases Option.some.inj hget; dsimp only [consTm]; rw [<- hu1.1, <- hu2.1]; exact hss'
        | succ j => exact lemma4_14_ige_refl (Exists.intro (.var j) (And.intro rfl (HasType.var hget (hwf j ty hget)))))
    cases ht with | intro p hp => rw [hp.1] at hres; rw [hp.1, hu1.1, hu2.1]; exact hres

/-- **Corollary 4.27 (Czajka & Kop 2019, Section 4.3):** Right-argument weak monotonicity of
application: if `s >=_sigma s'` and `t : sigma -> tau`, then `t . s >=_tau t . s'`. -/
theorem corollary4_27_app_right {Delta : List Kind} {Gamma : List ITy} {sigma tau : ITy}
    {t s s' : ITerm} (hwf : CtxWF interpSig Delta Gamma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t (.tarr sigma tau))
    (hss' : IGe Delta Gamma sigma s s') :
    IGe Delta Gamma tau (FTerm.app t s) (FTerm.app t s') := by
  have hks := fterm_hasType_kind hss'.1
  have ht_shift : FTerm.HasType interpSig interpTermSig Delta (sigma :: Gamma)
      (FTerm.tmShift t) (.tarr sigma tau) := by
    cases ht with | intro p hp =>
      exact Exists.intro (tmShift p) (And.intro (by rw [hp.1]; rfl) (hasType_tmShift hp.2))
  have hvar0 : FTerm.HasType interpSig interpTermSig Delta (sigma :: Gamma) (FTerm.var 0) sigma :=
    Exists.intro (.var 0) (And.intro rfl (HasType.var rfl hks))
  have hmono := lemma4_26_weak_monotonicity hwf (fterm_hasType_app ht_shift hvar0) hss'
  rw [fterm_tmSubst1_app, fterm_tmSubst1_tmShift, fterm_tmSubst1_var0] at hmono
  rw [fterm_tmSubst1_app, fterm_tmSubst1_tmShift, fterm_tmSubst1_var0] at hmono
  exact hmono

end PNP.Czajka19ComparisonCandidatesCore
