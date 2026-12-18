/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GuerrieriPR17ShufflingConfluenceCore

/-!
# Parallel Reduction and Sequentialization for `lambda_v^sigma` (`Thm 3.4`)

This module formalizes Section 3 and Subsection 3.1 of Giulio Guerrieri, Luca Paolini, and Simona
Ronchi Della Rocca, *"Standardization and Conservativity of a Refined Call-by-Value
Lambda-Calculus"* (*LMCS* 13(4:29), 2017, `doi:10.23638/LMCS-13(4:29)2017`; `arXiv:1611.07255`):

1. **Spine Decomposition and Head/Internal Reductions (`Section 1`, `Rem 2.2`, `Defs 3.1-3.3`):**
   - Left-nested application `apps` and unique spine decomposition `decomposeSpine` (`Remark 2.2`).
   - Head `beta_v`-reduction `HeadBetaVStep` (`Def 3.1`) and exact equivalence with
     `Plotkin75CBVLambdaCore.EvalVStep`.
   - Head `sigma`-reduction `HeadSigmaStep` (`Def 3.2`), equivalent evaluation-frame presentation
     `HeadSigmaEval`, and strong normalization `headSigmaStep_noetherian`.
   - Head `v`-reduction `HeadVStep` and inductive non-head `v`-reduction `IntVStep` (`Def 3.3`),
     repairing the set-difference defect on `(lam x. (lam y. y) x) z` where set-difference
     `VStep \ HeadVStep` fails `Lem 3.9(5)` (`def33_setdiff_breaks_lem39_5`).
2. **Parallel, Internal Parallel, and Strong Parallel Reductions (`Section 2`, `Defs 3.5-3.6`):**
   - Structural parallel reduction `ParV` and spine-form `ParVSpine` (`parV_iff_parVSpine`).
   - Structural internal parallel reduction `IntParV` and spine-form `IntParVSpine`
     (`intParV_iff_intParVSpine`), together with strong parallel reduction `StrongParV`.
3. **Takahashi-Crary Auxiliary Lemmas and Sequentialization (`Section 3`, `Lems 3.7-3.17`,
   `Cor 3.18`, `Thm 3.4`):**
   - Reflexivity (`Lem 3.7`), value/anti-value properties (`Lem 3.8`), inclusion/confluence/anti-
     reduction/substitution laws (`Lem 3.9`), parallel substitution (`Lem 3.10`), head commutation
     (`Lem 3.11`), applicative closure (`Lems 3.12-3.13`), internal/strong parallel substitution
     (`Lems 3.14-3.15`), key sequentialization of `ParV` into `StrongParV` (`Lem 3.16`),
     postponement (`Lem 3.17`, `Cor 3.18`), and the Sequentialization Theorem (`Thm 3.4`).
4. **Counterexamples (`Section 4`):**
   - `Def 3.3` set-difference witness (`def33_setdiff_breaks_lem39_5`), `Figure 1` non-confluence
     of head `sigma`/`v` (`fig1_head_sigma_non_confluent`), `Section 3` incomparability of head
     `sigma_1` and head `sigma_3` (`headSigma1_headSigma3_incomparable`), `Lem 3.9(3)` non-value
     guard necessity (`lem39_3_val_guard_essential`), and `Section 6` failure of the diamond
     property for `ParV` (`parV_not_diamond`).
-/

set_option autoImplicit false

namespace PNP.GuerrieriPR17ParallelSequentializationCore

open PNP.Plotkin75CBVLambdaCore
open PNP.GuerrieriPR17ShufflingConfluenceCore

/-! ## Section 1: Spine Decomposition, Head Reductions, and Inductive `IntVStep` -/

/-- Pairwise relation over two lists of terms of equal length. -/
inductive ListRel (R : Term -> Term -> Prop) : List Term -> List Term -> Prop where
  | nil : ListRel R [] []
  | cons {a a' : Term} {xs xs' : List Term} :
      R a a' -> ListRel R xs xs' -> ListRel R (a :: xs) (a' :: xs')

/-- Reflexivity of `ListRel R` when `R` is reflexive. -/
theorem ListRel.refl {R : Term -> Term -> Prop} (hrefl : forall t, R t t) :
    forall xs, ListRel R xs xs
  | [] => .nil
  | x :: xs => .cons (hrefl x) (ListRel.refl hrefl xs)

/-- Monotonicity of `ListRel` under relation inclusion. -/
theorem ListRel.mono {R S : Term -> Term -> Prop} (hsub : forall a b, R a b -> S a b)
    {xs ys : List Term} (h : ListRel R xs ys) : ListRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hsub _ _ hab) ih

/-- Append a single related pair at the end of a `ListRel`. -/
theorem ListRel.append_singleton {R : Term -> Term -> Prop} {xs ys : List Term}
    (h : ListRel R xs ys) {a b : Term} (hab : R a b) :
    ListRel R (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons hxy _ ih => exact .cons hxy ih

/-- Left-nested application `apps f [a1, ..., an] = (...((f a1) a2) ... an)`. -/
def apps (f : Term) : List Term -> Term
  | [] => f
  | a :: rest => apps (.app f a) rest

/-- Appending argument lists splits `apps`. -/
theorem apps_append (f : Term) (xs ys : List Term) :
    apps f (xs ++ ys) = apps (apps f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- Appending a single trailing argument produces `.app`. -/
theorem apps_snoc (f : Term) (xs : List Term) (x : Term) :
    apps f (xs ++ [x]) = .app (apps f xs) x := by
  rw [apps_append]
  rfl

/-- Applying `ren rho` distributes over `apps`. -/
theorem ren_apps (rho : Nat -> Nat) (f : Term) (args : List Term) :
    ren rho (apps f args) = apps (ren rho f) (args.map (ren rho)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

/-- Applying `subst sig` distributes over `apps`. -/
theorem subst_apps (sig : Nat -> Term) (f : Term) (args : List Term) :
    subst sig (apps f args) = apps (subst sig f) (args.map (subst sig)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

/-- Accumulator-based spine decomposition into `(head, args)`. -/
def decomposeSpineAcc : Term -> List Term -> Prod Term (List Term)
  | .app f a, acc => decomposeSpineAcc f (a :: acc)
  | t, acc => (t, acc)

/-- **Remark 2.2:** Unique spine decomposition `decomposeSpine t = (V, args)` with `IsVal V`
and `apps V args = t`. -/
def decomposeSpine (t : Term) : Prod Term (List Term) :=
  decomposeSpineAcc t []

/-- The head produced by `decomposeSpineAcc` is always a value. -/
theorem decomposeSpineAcc_isVal (t : Term) (acc : List Term) :
    IsVal (decomposeSpineAcc t acc).1 := by
  induction t generalizing acc with
  | var _ => trivial
  | lam _ => trivial
  | app f a ihf _ => exact ihf (a :: acc)

/-- The head produced by `decomposeSpine` is always a value. -/
theorem decomposeSpine_isVal (t : Term) : IsVal (decomposeSpine t).1 :=
  decomposeSpineAcc_isVal t []

/-- Reconstructing from `decomposeSpineAcc` recovers `apps t acc`. -/
theorem apps_decomposeSpineAcc (t : Term) (acc : List Term) :
    apps (decomposeSpineAcc t acc).1 (decomposeSpineAcc t acc).2 = apps t acc := by
  induction t generalizing acc with
  | var _ => rfl
  | lam _ => rfl
  | app f a ihf _ => exact ihf (a :: acc)

/-- **Remark 2.2 (Existence):** Every term equals `apps V args` for `V = (decomposeSpine t).1`
(`IsVal V`) and `args = (decomposeSpine t).2`. -/
theorem apps_decomposeSpine (t : Term) :
    apps (decomposeSpine t).1 (decomposeSpine t).2 = t :=
  apps_decomposeSpineAcc t []

/-- `decomposeSpineAcc` on `apps f args` unwinds `args` onto `acc`. -/
theorem decomposeSpineAcc_apps (f : Term) (args acc : List Term) :
    decomposeSpineAcc (apps f args) acc = decomposeSpineAcc f (args ++ acc) := by
  induction args generalizing f acc with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a) acc

/-- On a value `V`, `decomposeSpineAcc V acc = (V, acc)`. -/
theorem decomposeSpineAcc_of_isVal {V : Term} (hV : IsVal V) (acc : List Term) :
    decomposeSpineAcc V acc = (V, acc) := by
  cases V with
  | var _ => rfl
  | lam _ => rfl
  | app _ _ => exact False.elim hV

/-- `decomposeSpine (apps V args) = (V, args)` whenever `IsVal V`. -/
theorem decomposeSpine_apps_of_isVal {V : Term} (hV : IsVal V) (args : List Term) :
    decomposeSpine (apps V args) = (V, args) := by
  unfold decomposeSpine
  rw [decomposeSpineAcc_apps, List.append_nil, decomposeSpineAcc_of_isVal hV]

/-- **Remark 2.2 (Uniqueness):** Spine decomposition with a value head is unique. -/
theorem apps_inj_of_isVal {V V' : Term} (hV : IsVal V) (hV' : IsVal V')
    {args args' : List Term} (h : apps V args = apps V' args') :
    V = V' /\ args = args' := by
  have h1 := congrArg decomposeSpine h
  rw [decomposeSpine_apps_of_isVal hV, decomposeSpine_apps_of_isVal hV'] at h1
  exact Prod.ext_iff.mp h1

/-- An application spine with at least one argument is never a value. -/
theorem apps_not_isVal_of_cons (f a : Term) (args : List Term) :
    Not (IsVal (apps f (a :: args))) := by
  induction args generalizing f a with
  | nil => exact not_isVal_app f a
  | cons b rest ih => exact ih (.app f a) b

/-- An application spine starting from a non-value is never a value. -/
theorem apps_not_isVal_of_not_isVal {M : Term} (hM : Not (IsVal M)) (args : List Term) :
    Not (IsVal (apps M args)) := by
  induction args generalizing M with
  | nil => exact hM
  | cons a rest ih => exact ih (not_isVal_app M a)

/-- **Definition 3.1 (Head `beta_v`-reduction):** Leftmost-outermost `beta_v` reduction not
under abstractions, defined inductively on term spines. -/
inductive HeadBetaVStep : Term -> Term -> Prop where
  | betaV (M V : Term) (hV : IsVal V) (args : List Term) :
      HeadBetaVStep (apps (.app (.lam M) V) args) (apps (subst0 V M) args)
  | right {V N N' : Term} (hV : IsVal V) (args : List Term) :
      HeadBetaVStep N N' ->
      HeadBetaVStep (apps (.app V N) args) (apps (.app V N') args)

/-- Multi-step head `beta_v`-reduction. -/
abbrev HeadBetaVStar : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar HeadBetaVStep

/-- Transitive closure of `HeadBetaVStep`. -/
abbrev HeadBetaVPlus : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedPlus HeadBetaVStep

/-- **Lemma 3.9(2) (`HeadBetaVStep`):** Head `beta_v`-reduction is closed under right application. -/
theorem HeadBetaVStep.appL {M M' : Term} (N : Term) (h : HeadBetaVStep M M') :
    HeadBetaVStep (.app M N) (.app M' N) := by
  induction h with
  | betaV M0 V hV args =>
    rw [<- apps_snoc (.app (.lam M0) V) args N, <- apps_snoc (subst0 V M0) args N]
    exact .betaV M0 V hV (args ++ [N])
  | right hV args hN _ =>
    rw [<- apps_snoc (.app _ _) args N, <- apps_snoc (.app _ _) args N]
    exact .right hV (args ++ [N]) hN

/-- `HeadBetaVStar` is closed under right application. -/
theorem HeadBetaVStar.appL {M M' : Term} (N : Term) (h : HeadBetaVStar M M') :
    HeadBetaVStar (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.appL N)

/-- `HeadBetaVStar` is closed under left application by a value. -/
theorem HeadBetaVStar.appR {V N N' : Term} (hV : IsVal V) (h : HeadBetaVStar N N') :
    HeadBetaVStar (.app V N) (.app V N') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.right hV [] hstep)

/-- `HeadBetaVStep` embeds into Plotkin's deterministic `EvalVStep`. -/
theorem HeadBetaVStep.toEvalVStep {M N : Term} (h : HeadBetaVStep M N) : EvalVStep M N := by
  have helper : forall A B args, EvalVStep A B -> EvalVStep (apps A args) (apps B args) := by
    intro A B args hAB
    induction args generalizing A B with
    | nil => exact hAB
    | cons x rest ih => exact ih (.app A x) (.app B x) (.appL hAB)
  induction h with
  | betaV M V hV args => exact helper _ _ args (.betaV M V hV)
  | right hV args _ ih => exact helper _ _ args (.appR hV ih)

/-- Plotkin's `EvalVStep` embeds into `HeadBetaVStep`. -/
theorem EvalVStep.toHeadBetaVStep {M N : Term} (h : EvalVStep M N) : HeadBetaVStep M N := by
  induction h with
  | betaV M V hV => exact .betaV M V hV []
  | appL _ ih => exact ih.appL _
  | appR hV _ ih => exact .right hV [] ih

/-- Exact equivalence between `HeadBetaVStep` (`Def 3.1`) and `EvalVStep` (Plotkin 1975). -/
theorem headBetaVStep_iff_evalVStep (M N : Term) : HeadBetaVStep M N <-> EvalVStep M N :=
  Iff.intro HeadBetaVStep.toEvalVStep EvalVStep.toHeadBetaVStep

/-- Multi-step equivalence between `HeadBetaVStar` and `EvalVStar`. -/
theorem headBetaVStar_iff_evalVStar (M N : Term) : HeadBetaVStar M N <-> EvalVStar M N := by
  constructor
  { intro h
    exact (hRedStar_to_reflTrans h).mono (fun _ _ hs => hs.toEvalVStep) }
  { intro h
    exact reflTrans_to_hRedStar (h.mono (fun _ _ hs => EvalVStep.toHeadBetaVStep hs)) }

/-- Determinism of `HeadBetaVStep`. -/
theorem HeadBetaVStep.det {M N1 N2 : Term} (h1 : HeadBetaVStep M N1) (h2 : HeadBetaVStep M N2) :
    N1 = N2 :=
  h1.toEvalVStep.det h2.toEvalVStep

/-- **Lemma 3.8(1):** Head `beta_v`-reduction never reduces a value. -/
theorem HeadBetaVStep.not_of_isVal {V N : Term} (hV : IsVal V) (h : HeadBetaVStep V N) : False :=
  h.toEvalVStep.not_of_isVal hV

/-- Every `HeadBetaVStep` is a `BetaVStep`. -/
theorem HeadBetaVStep.toBetaVStep {M N : Term} (h : HeadBetaVStep M N) : BetaVStep M N :=
  h.toEvalVStep.toBetaVStep

/-- Every `HeadBetaVStep` is a `VStep`. -/
theorem HeadBetaVStep.toVStep {M N : Term} (h : HeadBetaVStep M N) : VStep M N :=
  BetaVStep.toVStep h.toBetaVStep

/-- Multi-step `HeadBetaVStar` embeds into `BetaVStar`. -/
theorem HeadBetaVStar.toBetaVStar {M N : Term} (h : HeadBetaVStar M N) : BetaVStar M N :=
  (hRedStar_to_reflTrans h).mono (fun _ _ hs => hs.toBetaVStep)

/-- Multi-step `HeadBetaVStar` embeds into `VStar`. -/
theorem HeadBetaVStar.toVStar {M N : Term} (h : HeadBetaVStar M N) : VStar M N :=
  Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hs => hs.toVStep) h

/-- **Lemma 3.9(8) (`HeadBetaVStep`):** Head `beta_v`-reduction is stable under value substitution. -/
theorem HeadBetaVStep.subst {M N : Term} (h : HeadBetaVStep M N) {sig : Nat -> Term}
    (hsig : IsValSubst sig) :
    HeadBetaVStep (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  induction h with
  | betaV M0 V hV args =>
    simp only [subst_apps, Plotkin75CBVLambdaCore.subst, subst_subst0]
    exact .betaV _ _ (hV.subst hsig) (args.map (Plotkin75CBVLambdaCore.subst sig))
  | right hV args _ ih =>
    simp only [subst_apps, Plotkin75CBVLambdaCore.subst]
    exact .right (hV.subst hsig) (args.map (Plotkin75CBVLambdaCore.subst sig)) ih

/-- Multi-step `HeadBetaVStar` is stable under value substitution. -/
theorem HeadBetaVStar.subst {M N : Term} (h : HeadBetaVStar M N) {sig : Nat -> Term}
    (hsig : IsValSubst sig) :
    HeadBetaVStar (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.subst hsig)

/-- **Definition 3.2 (Head `sigma`-reduction):** Leftmost-outermost `sigma`-reduction not under
abstractions, defined inductively on term spines. -/
inductive HeadSigmaStep : Term -> Term -> Prop where
  | sigma1 (M N L : Term) (args : List Term) :
      HeadSigmaStep (apps (.app (.app (.lam M) N) L) args)
        (apps (.app (.lam (.app M (shift1 L))) N) args)
  | sigma3 (V L N : Term) (hV : IsVal V) (args : List Term) :
      HeadSigmaStep (apps (.app V (.app (.lam L) N)) args)
        (apps (.app (.lam (.app (shift1 V) L)) N) args)
  | right {V N N' : Term} (hV : IsVal V) (args : List Term) :
      HeadSigmaStep N N' ->
      HeadSigmaStep (apps (.app V N) args) (apps (.app V N') args)

/-- Structural evaluation-context presentation of `HeadSigmaStep` (`appL`/`appR` closure). -/
inductive HeadSigmaEval : Term -> Term -> Prop where
  | sigma1 (M N L : Term) :
      HeadSigmaEval (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)
  | sigma3 (V L N : Term) (hV : IsVal V) :
      HeadSigmaEval (.app V (.app (.lam L) N)) (.app (.lam (.app (shift1 V) L)) N)
  | appL {M M' N : Term} :
      HeadSigmaEval M M' -> HeadSigmaEval (.app M N) (.app M' N)
  | appR {V N N' : Term} (hV : IsVal V) :
      HeadSigmaEval N N' -> HeadSigmaEval (.app V N) (.app V N')

/-- Multi-step head `sigma`-reduction. -/
abbrev HeadSigmaStar : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar HeadSigmaStep

/-- Head `sigma_1`-reduction `to_sigma1 intersect to_sigma^h` (`Def 3.2`). -/
def HeadSigma1Step (M N : Term) : Prop :=
  Sigma1Step M N /\ HeadSigmaStep M N

/-- Head `sigma_3`-reduction `to_sigma3 intersect to_sigma^h` (`Def 3.2`). -/
def HeadSigma3Step (M N : Term) : Prop :=
  Sigma3Step M N /\ HeadSigmaStep M N

/-- Multi-step head `sigma_1`-reduction. -/
abbrev HeadSigma1Star : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar HeadSigma1Step

/-- Multi-step head `sigma_3`-reduction. -/
abbrev HeadSigma3Star : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar HeadSigma3Step

/-- **Lemma 3.9(2) (`HeadSigmaStep`):** Head `sigma`-reduction is closed under right application. -/
theorem HeadSigmaStep.appL {M M' : Term} (N : Term) (h : HeadSigmaStep M M') :
    HeadSigmaStep (.app M N) (.app M' N) := by
  induction h with
  | sigma1 M0 N0 L0 args =>
    rw [<- apps_snoc (.app (.app (.lam M0) N0) L0) args N,
        <- apps_snoc (.app (.lam (.app M0 (shift1 L0))) N0) args N]
    exact .sigma1 M0 N0 L0 (args ++ [N])
  | sigma3 V L0 N0 hV args =>
    rw [<- apps_snoc (.app V (.app (.lam L0) N0)) args N,
        <- apps_snoc (.app (.lam (.app (shift1 V) L0)) N0) args N]
    exact .sigma3 V L0 N0 hV (args ++ [N])
  | right hV args hN _ =>
    rw [<- apps_snoc (.app _ _) args N, <- apps_snoc (.app _ _) args N]
    exact .right hV (args ++ [N]) hN

/-- `HeadSigmaStep` embeds into `HeadSigmaEval`. -/
theorem HeadSigmaStep.toHeadSigmaEval {M N : Term} (h : HeadSigmaStep M N) :
    HeadSigmaEval M N := by
  have helper : forall A B args, HeadSigmaEval A B -> HeadSigmaEval (apps A args) (apps B args) := by
    intro A B args hAB
    induction args generalizing A B with
    | nil => exact hAB
    | cons x rest ih => exact ih (.app A x) (.app B x) (.appL hAB)
  induction h with
  | sigma1 M N L args => exact helper _ _ args (.sigma1 M N L)
  | sigma3 V L N hV args => exact helper _ _ args (.sigma3 V L N hV)
  | right hV args _ ih => exact helper _ _ args (.appR hV ih)

/-- `HeadSigmaEval` embeds into `HeadSigmaStep`. -/
theorem HeadSigmaEval.toHeadSigmaStep {M N : Term} (h : HeadSigmaEval M N) :
    HeadSigmaStep M N := by
  induction h with
  | sigma1 M N L => exact .sigma1 M N L []
  | sigma3 V L N hV => exact .sigma3 V L N hV []
  | appL _ ih => exact ih.appL _
  | appR hV _ ih => exact .right hV [] ih

/-- Exact equivalence between `HeadSigmaStep` (`Def 3.2`) and `HeadSigmaEval`. -/
theorem headSigmaStep_iff_headSigmaEval (M N : Term) : HeadSigmaStep M N <-> HeadSigmaEval M N :=
  Iff.intro HeadSigmaStep.toHeadSigmaEval HeadSigmaEval.toHeadSigmaStep

/-- `HeadSigmaStar` is closed under right application. -/
theorem HeadSigmaStar.appL {M M' : Term} (N : Term) (h : HeadSigmaStar M M') :
    HeadSigmaStar (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.appL N)

/-- `HeadSigmaStar` is closed under left application by a value. -/
theorem HeadSigmaStar.appR {V N N' : Term} (hV : IsVal V) (h : HeadSigmaStar N N') :
    HeadSigmaStar (.app V N) (.app V N') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.right hV [] hstep)

/-- **Lemma 3.8(2) (Domain):** Head `sigma`-reduction never reduces a value. -/
theorem HeadSigmaStep.not_of_isVal {V N : Term} (hV : IsVal V) (h : HeadSigmaStep V N) : False := by
  have he := h.toHeadSigmaEval
  cases he <;> exact hV

/-- **Lemma 3.8(2) (Codomain):** Head `sigma`-reduction never reduces to a value. -/
theorem HeadSigmaStep.not_to_isVal {M V : Term} (hV : IsVal V) (h : HeadSigmaStep M V) : False := by
  have he := h.toHeadSigmaEval
  cases he <;> exact hV

/-- `HeadSigmaEval` never reduces to a value. -/
theorem HeadSigmaEval.not_to_isVal {M V : Term} (hV : IsVal V) (h : HeadSigmaEval M V) : False :=
  HeadSigmaStep.not_to_isVal hV h.toHeadSigmaStep

/-- Every `HeadSigmaStep` is a `SigmaStep`. -/
theorem HeadSigmaStep.toSigmaStep {M N : Term} (h : HeadSigmaStep M N) : SigmaStep M N := by
  have he := h.toHeadSigmaEval
  clear h
  induction he with
  | sigma1 M N L => exact .sigma1 M N L
  | sigma3 V L N hV => exact .sigma3 V L N hV
  | appL _ ih => exact .appL ih
  | appR _ _ ih => exact .appR ih

/-- Every `HeadSigmaStep` is a `VStep`. -/
theorem HeadSigmaStep.toVStep {M N : Term} (h : HeadSigmaStep M N) : VStep M N :=
  h.toSigmaStep.toVStep

/-- Multi-step `HeadSigmaStar` embeds into `SigmaStar`. -/
theorem HeadSigmaStar.toSigmaStar {M N : Term} (h : HeadSigmaStar M N) : SigmaStar M N :=
  Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hs => hs.toSigmaStep) h

/-- Multi-step `HeadSigmaStar` embeds into `VStar`. -/
theorem HeadSigmaStar.toVStar {M N : Term} (h : HeadSigmaStar M N) : VStar M N :=
  h.toSigmaStar.toVStar

/-- Head `sigma`-reduction is strongly normalizing (`Noetherian HeadSigmaStep`). -/
theorem headSigmaStep_noetherian : Huet80AbstractRewritingCore.Noetherian HeadSigmaStep :=
  Subrelation.wf (r := fun y x => SigmaStep x y)
    (fun {_ _} h => HeadSigmaStep.toSigmaStep h) sigma_noetherian

/-- **Lemma 3.9(8) (`HeadSigmaStep`):** Head `sigma`-reduction is stable under value substitution. -/
theorem HeadSigmaStep.subst {M N : Term} (h : HeadSigmaStep M N) {sig : Nat -> Term}
    (hsig : IsValSubst sig) :
    HeadSigmaStep (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  have he := h.toHeadSigmaEval
  clear h
  induction he generalizing sig with
  | sigma1 M0 N0 L0 =>
    simp only [Plotkin75CBVLambdaCore.subst]
    rw [subst_liftSubst_shift1 sig L0]
    exact (HeadSigmaEval.sigma1 _ _ _).toHeadSigmaStep
  | sigma3 V L0 N0 hV =>
    simp only [Plotkin75CBVLambdaCore.subst]
    rw [subst_liftSubst_shift1 sig V]
    exact (HeadSigmaEval.sigma3 _ _ _ (hV.subst hsig)).toHeadSigmaStep
  | appL _ ih => exact (ih hsig).appL _
  | appR hV _ ih => exact .right (hV.subst hsig) [] (ih hsig)

/-- Multi-step `HeadSigmaStar` is stable under value substitution. -/
theorem HeadSigmaStar.subst {M N : Term} (h : HeadSigmaStar M N) {sig : Nat -> Term}
    (hsig : IsValSubst sig) :
    HeadSigmaStar (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.subst hsig)

/-- **Definition 3.3 (Head `v`-reduction):** Union of head `beta_v`- and head `sigma`-reduction. -/
def HeadVStep (M N : Term) : Prop :=
  HeadBetaVStep M N \/ HeadSigmaStep M N

/-- Multi-step head `v`-reduction. -/
abbrev HeadVStar : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar HeadVStep

/-- **Lemma 3.9(2) (`HeadVStep`):** Head `v`-reduction is closed under right application. -/
theorem HeadVStep.appL {M M' : Term} (N : Term) (h : HeadVStep M M') :
    HeadVStep (.app M N) (.app M' N) := by
  rcases h with hb | hs
  { exact Or.inl (hb.appL N) }
  { exact Or.inr (hs.appL N) }

/-- **Lemma 3.8(1)-(2):** Head `v`-reduction never reduces a value. -/
theorem HeadVStep.not_of_isVal {V N : Term} (hV : IsVal V) (h : HeadVStep V N) : False := by
  rcases h with hb | hs
  { exact hb.not_of_isVal hV }
  { exact hs.not_of_isVal hV }

/-- Every `HeadVStep` is a `VStep`. -/
theorem HeadVStep.toVStep {M N : Term} (h : HeadVStep M N) : VStep M N := by
  rcases h with hb | hs
  { exact hb.toVStep }
  { exact hs.toVStep }

/-- Multi-step `HeadVStar` embeds into `VStar`. -/
theorem HeadVStar.toVStar {M N : Term} (h : HeadVStar M N) : VStar M N :=
  Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hv => hv.toVStep) h

/-- **Lemma 3.9(8) (`HeadVStep`):** Head `v`-reduction is stable under value substitution. -/
theorem HeadVStep.subst {M N : Term} (h : HeadVStep M N) {sig : Nat -> Term}
    (hsig : IsValSubst sig) :
    HeadVStep (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  rcases h with hb | hs
  { exact Or.inl (hb.subst hsig) }
  { exact Or.inr (hs.subst hsig) }

/-- **Repaired Definition 3.3 (Inductive Non-Head `v`-Reduction):** Contracts a single non-head
`v`-redex (either under `lam`, inside the function value of `V N`, non-head inside `N` of `V N`,
inside a non-value function `M` of `M N`, or anywhere inside the argument `N` when `M` is not a
value). Unlike set-difference `VStep \ HeadVStep`, this satisfies `Lem 3.9(5)` and `Rem 4.3` even
when an inner and head redex yield the same term. -/
inductive IntVStep : Term -> Term -> Prop where
  | lam {M M' : Term} : VStep M M' -> IntVStep (.lam M) (.lam M')
  | appValL {V V' N : Term} (hV : IsVal V) :
      IntVStep V V' -> IntVStep (.app V N) (.app V' N)
  | appValR {V N N' : Term} (hV : IsVal V) :
      IntVStep N N' -> IntVStep (.app V N) (.app V N')
  | appNonValL {M M' N : Term} (hM : Not (IsVal M)) :
      IntVStep M M' -> IntVStep (.app M N) (.app M' N)
  | appNonValR {M N N' : Term} (hM : Not (IsVal M)) :
      VStep N N' -> IntVStep (.app M N) (.app M N')

/-- Multi-step internal `v`-reduction. -/
abbrev IntVStar : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar IntVStep

/-- Every `IntVStep` is a `VStep`. -/
theorem IntVStep.toVStep {M N : Term} (h : IntVStep M N) : VStep M N := by
  induction h with
  | lam hM => exact .lam hM
  | appValL _ _ ih => exact .appL ih
  | appValR _ _ ih => exact .appR ih
  | appNonValL _ _ ih => exact .appL ih
  | appNonValR _ hN => exact .appR hN

/-- Every `IntVStar` embeds into `VStar`. -/
theorem IntVStar.toVStar {M N : Term} (h : IntVStar M N) : VStar M N :=
  Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hi => hi.toVStep) h

/-- `IntVStep` preserves `IsVal` in both directions (values map to values; applications map to
applications). -/
theorem IntVStep.isVal_iff {M N : Term} (h : IntVStep M N) : IsVal M <-> IsVal N := by
  cases h with
  | lam _ => exact Iff.intro (fun _ => trivial) (fun _ => trivial)
  | appValL _ _ => exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)
  | appValR _ _ => exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)
  | appNonValL _ _ => exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)
  | appNonValR _ _ => exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)

/-- `IntVStar` preserves `IsVal` and `Not (IsVal)` in both directions. -/
theorem IntVStar.isVal_iff {M N : Term} (h : IntVStar M N) : IsVal M <-> IsVal N := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans hstep.isVal_iff

/-- Every `VStep` is either a `HeadVStep` or an `IntVStep`. -/
theorem vStep_eq_head_or_int {M N : Term} (h : VStep M N) : HeadVStep M N \/ IntVStep M N := by
  induction h with
  | betaV M V hV => exact Or.inl (Or.inl (.betaV M V hV []))
  | sigma1 M N L => exact Or.inl (Or.inr (.sigma1 M N L []))
  | sigma3 V L N hV => exact Or.inl (Or.inr (.sigma3 V L N hV []))
  | lam hM => exact Or.inr (.lam hM)
  | @appL M M' N hM ih =>
    cases M with
    | var _ => cases hM
    | lam A => exact Or.inr (.appValL (isVal_lam A) (by
        cases hM with
        | lam hA => exact .lam hA))
    | app A B =>
      rcases ih with hhead | hint
      { exact Or.inl (hhead.appL N) }
      { exact Or.inr (.appNonValL (not_isVal_app A B) hint) }
  | @appR M N N' hN ih =>
    cases M with
    | var k =>
      rcases ih with hhead | hint
      { rcases hhead with hb | hs
        { exact Or.inl (Or.inl (.right (isVal_var k) [] hb)) }
        { exact Or.inl (Or.inr (.right (isVal_var k) [] hs)) } }
      { exact Or.inr (.appValR (isVal_var k) hint) }
    | lam A =>
      rcases ih with hhead | hint
      { rcases hhead with hb | hs
        { exact Or.inl (Or.inl (.right (isVal_lam A) [] hb)) }
        { exact Or.inl (Or.inr (.right (isVal_lam A) [] hs)) } }
      { exact Or.inr (.appValR (isVal_lam A) hint) }
    | app A B => exact Or.inr (.appNonValR (not_isVal_app A B) hN)

/-- Every non-head `VStep` is an `IntVStep`. -/
theorem vStep_not_head_to_int {M N : Term} (h : VStep M N) (hnh : Not (HeadVStep M N)) :
    IntVStep M N := by
  rcases vStep_eq_head_or_int h with hh | hi
  { exact False.elim (hnh hh) }
  { exact hi }

/-- Congruence of `IntVStar` under `lam`. -/
theorem IntVStar.lam {M M' : Term} (h : VStar M M') : IntVStar (.lam M) (.lam M') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.lam hstep)

/-- Congruence of `IntVStar` in the left value of an application. -/
theorem IntVStar.appValL {V V' N : Term} (hV : IsVal V) (h : IntVStar V V') :
    IntVStar (.app V N) (.app V' N) := by
  induction h with
  | refl => exact .refl _
  | tail hab hstep ih => exact .tail ih (.appValL ((IntVStar.isVal_iff hab).mp hV) hstep)

/-- Congruence of `IntVStar` in the right argument of a value application. -/
theorem IntVStar.appValR {V N N' : Term} (hV : IsVal V) (h : IntVStar N N') :
    IntVStar (.app V N) (.app V N') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.appValR hV hstep)

/-- Congruence of `IntVStar` in the left argument of a non-value application. -/
theorem IntVStar.appNonValL {M M' N : Term} (hM : Not (IsVal M)) (h : IntVStar M M') :
    IntVStar (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl _
  | tail hab hstep ih =>
    exact .tail ih (.appNonValL (fun hm => hM ((IntVStar.isVal_iff hab).mpr hm)) hstep)

/-- Congruence of `IntVStar` in the right argument of a non-value application. -/
theorem IntVStar.appNonValR {M N N' : Term} (hM : Not (IsVal M)) (h : VStar N N') :
    IntVStar (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.appNonValR hM hstep)

/-- **Lemma 3.9(7) (Variable Expansion):** If `IntVStar M (.var n)`, then `M = .var n`. -/
theorem IntVStar.anti_var {M : Term} {n : Nat} (h : IntVStar M (.var n)) : M = .var n := by
  have hM : IsVal M := (IntVStar.isVal_iff h).mpr (isVal_var n)
  cases M with
  | var k =>
    cases h with
    | refl => rfl
    | tail _ hstep => cases hstep
  | lam A =>
    have hV : IsVal (.lam A) := isVal_lam A
    have hNotLam : forall B, IntVStar (.lam B) (.var n) -> False := by
      intro B hb
      have heq : forall X Y, IntVStar X Y -> (exists C, X = .lam C) -> exists D, Y = .lam D := by
        intro X Y hxy hX
        induction hxy with
        | refl => exact hX
        | tail _ hstep ih =>
          cases ih with
          | intro C hC =>
            subst hC
            cases hstep with
            | lam _ => exact Exists.intro _ rfl
      cases heq (.lam A) (.var n) h (Exists.intro A rfl) with
      | intro D hD => cases hD
    exact False.elim (hNotLam A h)
  | app _ _ => exact False.elim hM

/-- **Lemma 3.9(7) (Abstraction Expansion):** If `IntVStar M (.lam B)`, then `M = .lam A`
for some `A` with `VStar A B`. -/
theorem IntVStar.anti_lam {M B : Term} (h : IntVStar M (.lam B)) :
    exists A, M = .lam A /\ VStar A B := by
  have haux : forall X Y, IntVStar X Y -> forall B0, Y = .lam B0 ->
      exists A0, X = .lam A0 /\ VStar A0 B0 := by
    intro X Y hxy
    induction hxy with
    | refl =>
      intro B0 hEq
      exact Exists.intro B0 (And.intro hEq (.refl B0))
    | tail _ hstep ih =>
      intro B0 hEq
      subst hEq
      cases hstep with
      | lam hM' =>
        cases ih _ rfl with
        | intro A0 hA0 =>
          exact Exists.intro A0 (And.intro hA0.1 (.tail hA0.2 hM'))
  exact haux M (.lam B) h B rfl

/-! ## Section 2: Parallel, Internal Parallel, and Strong Parallel Reductions (`Defs 3.5-3.6`) -/

/-- **Definition 3.5 (Structural Parallel Reduction):** Simultaneously contracts any subset of
`beta_v`, `sigma_1`, and `sigma_3` redexes in a term. Proven equivalent to `ParVSpine`. -/
inductive ParV : Term -> Term -> Prop where
  | var (n : Nat) : ParV (.var n) (.var n)
  | lam {M M' : Term} : ParV M M' -> ParV (.lam M) (.lam M')
  | app {M M' N N' : Term} : ParV M M' -> ParV N N' -> ParV (.app M N) (.app M' N')
  | betaV {M M' V V' : Term} (hV : IsVal V) :
      ParV M M' -> ParV V V' -> ParV (.app (.lam M) V) (subst0 V' M')
  | sigma1 {M M' N N' L L' : Term} :
      ParV M M' -> ParV N N' -> ParV L L' ->
      ParV (.app (.app (.lam M) N) L) (.app (.lam (.app M' (shift1 L'))) N')
  | sigma3 {V V' L L' N N' : Term} (hV : IsVal V) :
      ParV V V' -> ParV L L' -> ParV N N' ->
      ParV (.app V (.app (.lam L) N)) (.app (.lam (.app (shift1 V') L')) N')

/-- Multi-step parallel reduction. -/
abbrev ParVStar : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar ParV

/-- **Definition 3.5 (Spine Presentation):** Verbatim spine-rule presentation of parallel
reduction over `apps` and `ListRel`. -/
inductive ParVSpine : Term -> Term -> Prop where
  | betaV {M0 M0' V V' : Term} (hV : IsVal V) (args args' : List Term) :
      ParVSpine M0 M0' -> ParVSpine V V' -> ListRel ParVSpine args args' ->
      ParVSpine (apps (.app (.lam M0) V) args) (apps (subst0 V' M0') args')
  | sigma1 {M0 M0' N N' L L' : Term} (args args' : List Term) :
      ParVSpine M0 M0' -> ParVSpine N N' -> ParVSpine L L' -> ListRel ParVSpine args args' ->
      ParVSpine (apps (.app (.app (.lam M0) N) L) args)
        (apps (.app (.lam (.app M0' (shift1 L'))) N') args')
  | sigma3 {V V' L L' N N' : Term} (hV : IsVal V) (args args' : List Term) :
      ParVSpine V V' -> ParVSpine L L' -> ParVSpine N N' -> ListRel ParVSpine args args' ->
      ParVSpine (apps (.app V (.app (.lam L) N)) args)
        (apps (.app (.lam (.app (shift1 V') L')) N') args')
  | lam {M0 M0' : Term} (args args' : List Term) :
      ParVSpine M0 M0' -> ListRel ParVSpine args args' ->
      ParVSpine (apps (.lam M0) args) (apps (.lam M0') args')
  | var (x : Nat) (args args' : List Term) :
      ListRel ParVSpine args args' ->
      ParVSpine (apps (.var x) args) (apps (.var x) args')

/-- **Lemma 3.7 (`ParV`):** Parallel reduction is reflexive. -/
theorem parV_refl (M : Term) : ParV M M := by
  induction M with
  | var n => exact .var n
  | lam M ih => exact .lam ih
  | app M N ihM ihN => exact .app ihM ihN

/-- `ParV` preserves `IsVal`. -/
theorem ParV.preserves_isVal {M N : Term} (h : ParV M N) (hM : IsVal M) : IsVal N := by
  cases h with
  | var _ => trivial
  | lam _ => trivial
  | app _ _ => exact False.elim hM
  | betaV _ _ _ => exact False.elim hM
  | sigma1 _ _ _ => exact False.elim hM
  | sigma3 _ _ _ _ => exact False.elim hM

/-- Helper lifting `ParVSpine` across `apps` via `ListRel ParVSpine`. -/
theorem ParVSpine.apps {M M' : Term} (hM : ParVSpine M M') {args args' : List Term}
    (hargs : ListRel ParVSpine args args') : ParVSpine (apps M args) (apps M' args') := by
  induction hargs generalizing M M' hM with
  | nil => exact hM
  | cons ha _ ih =>
    apply ih
    cases hM with
    | betaV hV as0 as0' hm0 hv0 has0 =>
      rw [<- apps_snoc _ as0 _, <- apps_snoc _ as0' _]
      exact .betaV hV _ _ hm0 hv0 (has0.append_singleton ha)
    | sigma1 as0 as0' hm0 hn hl has0 =>
      rw [<- apps_snoc _ as0 _, <- apps_snoc _ as0' _]
      exact .sigma1 _ _ hm0 hn hl (has0.append_singleton ha)
    | sigma3 hV as0 as0' hv0 hl hn has0 =>
      rw [<- apps_snoc _ as0 _, <- apps_snoc _ as0' _]
      exact .sigma3 hV _ _ hv0 hl hn (has0.append_singleton ha)
    | lam as0 as0' hm0 has0 =>
      rw [<- apps_snoc _ as0 _, <- apps_snoc _ as0' _]
      exact .lam _ _ hm0 (has0.append_singleton ha)
    | var x as0 as0' has0 =>
      rw [<- apps_snoc _ as0 _, <- apps_snoc _ as0' _]
      exact .var x _ _ (has0.append_singleton ha)

/-- Lower bound on `sizeOf (apps f args)` in terms of `sizeOf f`. -/
theorem sizeOf_le_apps (f : Term) (args : List Term) : sizeOf f <= sizeOf (apps f args) := by
  induction args generalizing f with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have h1 : sizeOf f <= sizeOf (Term.app f a) := by
      change sizeOf f <= 1 + sizeOf f + sizeOf a
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    exact Nat.le_trans h1 (ih (.app f a))

/-- Strict upper bound `sizeOf a < sizeOf (apps f args)` for every member `a` of `args`. -/
theorem sizeOf_mem_apps {f : Term} {args : List Term} {a : Term} (ha : List.Mem a args) :
    sizeOf a < sizeOf (apps f args) := by
  induction args generalizing f with
  | nil => cases ha
  | cons b rest ih =>
    cases ha with
    | head _ =>
      have h1 : sizeOf a < sizeOf (Term.app f a) := by
        change sizeOf a < 1 + sizeOf f + sizeOf a
        exact Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (Nat.add_comm _ 1))
          (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
      exact Nat.lt_of_lt_of_le h1 (sizeOf_le_apps (.app f a) rest)
    | tail _ hmem => exact ih hmem

/-- Convert `ParVSpine` to `ParV` by structural bound on `sizeOf M`. -/
theorem parVSpine_to_parV_aux : forall n M N, sizeOf M < n -> ParVSpine M N -> ParV M N := by
  intro n
  induction n with
  | zero => intro M _ hlt _; exact False.elim (Nat.not_lt_zero _ hlt)
  | succ k ih =>
    intro M N hlt h
    have hltLam : forall (A : Term), sizeOf A < sizeOf (Term.lam A) := fun A => by
      change sizeOf A < 1 + sizeOf A
      exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (Nat.add_comm _ 1)
    have hltL : forall (A B : Term), sizeOf A < sizeOf (Term.app A B) := fun A B => by
      change sizeOf A < 1 + sizeOf A + sizeOf B
      exact Nat.lt_of_lt_of_le (hltLam A) (Nat.le_add_right _ _)
    have hltR : forall (A B : Term), sizeOf B < sizeOf (Term.app A B) := fun A B => by
      change sizeOf B < 1 + sizeOf A + sizeOf B
      exact Nat.lt_of_lt_of_le (hltLam B) (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    have happs : forall A A' args args', ParV A A' -> ListRel ParV args args' ->
        ParV (apps A args) (apps A' args') := by
      intro A A' args args' hA hargs
      induction hargs generalizing A A' hA with
      | nil => exact hA
      | cons ha _ iha => exact iha _ _ (ParV.app hA ha)
    have hlist : forall xs xs', (forall a, List.Mem a xs -> sizeOf a < k) ->
        ListRel ParVSpine xs xs' -> ListRel ParV xs xs' := by
      intro xs xs' hsz hrel
      induction hrel with
      | nil => exact .nil
      | cons ha _ ihl =>
        exact .cons (ih _ _ (hsz _ (.head _)) ha) (ihl (fun b hb => hsz b (.tail _ hb)))
    have hArgsBound : forall {f args}, sizeOf (apps f args) <= k ->
        forall a, List.Mem a args -> sizeOf a < k := fun hsub a ha =>
      Nat.lt_of_lt_of_le (sizeOf_mem_apps ha) hsub
    have hle : sizeOf M <= k := Nat.le_of_lt_succ hlt
    cases h with
    | @betaV M0 M0' V V' hV args args' hM0 hVV' hArgs =>
      have hsub := Nat.le_trans (sizeOf_le_apps _ args) hle
      exact happs _ _ args args'
        (.betaV hV (ih _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans (hltLam M0) (hltL (.lam M0) V)) hsub) hM0)
          (ih _ _ (Nat.lt_of_lt_of_le (hltR (.lam M0) V) hsub) hVV'))
        (hlist args args' (hArgsBound hle) hArgs)
    | @sigma1 M0 M0' N0 N0' L0 L0' args args' hM0 hN0 hL0 hArgs =>
      have hsub := Nat.le_trans (sizeOf_le_apps _ args) hle
      exact happs _ _ args args'
        (.sigma1
          (ih _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans (hltLam M0)
            (Nat.lt_trans (hltL (.lam M0) N0) (hltL (.app (.lam M0) N0) L0))) hsub) hM0)
          (ih _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans (hltR (.lam M0) N0)
            (hltL (.app (.lam M0) N0) L0)) hsub) hN0)
          (ih _ _ (Nat.lt_of_lt_of_le (hltR (.app (.lam M0) N0) L0) hsub) hL0))
        (hlist args args' (hArgsBound hle) hArgs)
    | @sigma3 V V' L0 L0' N0 N0' hV args args' hVV' hL0 hN0 hArgs =>
      have hsub := Nat.le_trans (sizeOf_le_apps _ args) hle
      exact happs _ _ args args'
        (.sigma3 hV (ih _ _ (Nat.lt_of_lt_of_le (hltL V (.app (.lam L0) N0)) hsub) hVV')
          (ih _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans (hltLam L0)
            (Nat.lt_trans (hltL (.lam L0) N0) (hltR V (.app (.lam L0) N0)))) hsub) hL0)
          (ih _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans (hltR (.lam L0) N0)
            (hltR V (.app (.lam L0) N0))) hsub) hN0))
        (hlist args args' (hArgsBound hle) hArgs)
    | @lam M0 M0' args args' hM0 hArgs =>
      have hsub := Nat.le_trans (sizeOf_le_apps _ args) hle
      exact happs _ _ args args'
        (.lam (ih _ _ (Nat.lt_of_lt_of_le (hltLam M0) hsub) hM0))
        (hlist args args' (hArgsBound hle) hArgs)
    | @var x args args' hArgs =>
      exact happs _ _ args args' (.var x) (hlist args args' (hArgsBound hle) hArgs)

/-- Exact equivalence between `ParV` and `ParVSpine` (`Def 3.5`). -/
theorem parV_iff_parVSpine (M N : Term) : ParV M N <-> ParVSpine M N := by
  constructor
  { intro h
    induction h with
    | var n => exact .var n [] [] .nil
    | lam _ ih => exact .lam [] [] ih .nil
    | app _ _ ihM ihN => exact ihM.apps (.cons ihN .nil)
    | betaV hV _ _ ihM ihV => exact .betaV hV [] [] ihM ihV .nil
    | sigma1 _ _ _ ihM ihN ihL => exact .sigma1 [] [] ihM ihN ihL .nil
    | sigma3 hV _ _ _ ihV ihL ihN => exact .sigma3 hV [] [] ihV ihL ihN .nil }
  { intro h
    exact parVSpine_to_parV_aux (sizeOf M + 1) M N (Nat.lt_succ_self _) h }

/-- **Definition 3.6 (Structural Internal Parallel Reduction):** Parallel reduction restricted to
non-head positions. Proven equivalent to `IntParVSpine`. -/
inductive IntParV : Term -> Term -> Prop where
  | var (n : Nat) : IntParV (.var n) (.var n)
  | lam {N N' : Term} : ParV N N' -> IntParV (.lam N) (.lam N')
  | appVal {V V' N N' : Term} (hV : IsVal V) :
      ParV V V' -> IntParV N N' -> IntParV (.app V N) (.app V' N')
  | appNonVal {M M' N N' : Term} (hM : Not (IsVal M)) :
      IntParV M M' -> ParV N N' -> IntParV (.app M N) (.app M' N')

/-- Multi-step internal parallel reduction. -/
abbrev IntParVStar : Term -> Term -> Prop :=
  Huet80AbstractRewritingCore.RedStar IntParV

/-- **Definition 3.6 (Spine Presentation):** Verbatim spine-rule presentation of `IntParV`. -/
inductive IntParVSpine : Term -> Term -> Prop where
  | lam {N N' : Term} : ParV N N' -> IntParVSpine (.lam N) (.lam N')
  | var (x : Nat) : IntParVSpine (.var x) (.var x)
  | right {V V' N N' : Term} (hV : IsVal V) (args args' : List Term) :
      ParV V V' -> IntParVSpine N N' -> ListRel ParV args args' ->
      IntParVSpine (apps (.app V N) args) (apps (.app V' N') args')

/-- **Lemma 3.7 (`IntParV`):** Internal parallel reduction is reflexive. -/
theorem intParV_refl (M : Term) : IntParV M M := by
  induction M with
  | var n => exact .var n
  | lam N _ => exact .lam (parV_refl N)
  | app M N ihM ihN =>
    cases M with
    | var k => exact .appVal (isVal_var k) (.var k) ihN
    | lam A => exact .appVal (isVal_lam A) (parV_refl (.lam A)) ihN
    | app A B => exact .appNonVal (not_isVal_app A B) ihM (parV_refl N)

/-- Every `IntParV` step is a `ParV` step. -/
theorem IntParV.toParV {M N : Term} (h : IntParV M N) : ParV M N := by
  induction h with
  | var n => exact .var n
  | lam hN => exact .lam hN
  | appVal _ hV _ ih => exact .app hV ih
  | appNonVal _ _ hN ih => exact .app ih hN

/-- `IntParV` preserves `IsVal` in both directions. -/
theorem IntParV.isVal_iff {M N : Term} (h : IntParV M N) : IsVal M <-> IsVal N := by
  cases h with
  | var _ => exact Iff.rfl
  | lam _ => exact Iff.intro (fun _ => trivial) (fun _ => trivial)
  | appVal _ _ _ => exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)
  | appNonVal _ _ _ => exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)

/-- Exact equivalence between `IntParV` and `IntParVSpine` (`Def 3.6`). -/
theorem intParV_iff_intParVSpine (M N : Term) : IntParV M N <-> IntParVSpine M N := by
  constructor
  { intro h
    induction h with
    | var n => exact .var n
    | lam hN => exact .lam hN
    | appVal hV hV' _ ih => exact .right hV [] [] hV' ih .nil
    | appNonVal hM _ hN ih =>
      cases ih with
      | lam _ => exact False.elim (hM (isVal_lam _))
      | var _ => exact False.elim (hM (isVal_var _))
      | right hV args args' hV' ihN ihArgs =>
        rw [<- apps_snoc _ args _, <- apps_snoc _ args' _]
        exact .right hV _ _ hV' ihN (ihArgs.append_singleton hN) }
  { intro h
    have happs : forall A A' args args',
        Not (IsVal A) -> IntParV A A' -> ListRel ParV args args' ->
        IntParV (apps A args) (apps A' args') := by
      intro A A' args args' hA hAA' hargs
      induction hargs generalizing A A' hA hAA' with
      | nil => exact hAA'
      | cons ha _ ih => exact ih _ _ (not_isVal_app _ _) (.appNonVal hA hAA' ha)
    induction h with
    | lam hN => exact .lam hN
    | var x => exact .var x
    | right hV args args' hV' _ hargs ihN =>
      exact happs _ _ args args' (not_isVal_app _ _) (.appVal hV hV' ihN) hargs }

/-- **Definition 3.6 (Strong Parallel Reduction):** `ParV M N` factored into `HeadBetaVStar`,
followed by `HeadSigmaStar`, followed by `IntParV`. -/
def StrongParV (M M' : Term) : Prop :=
  ParV M M' /\ exists L N, HeadBetaVStar M L /\ HeadSigmaStar L N /\ IntParV N M'

/-- Eliminator for `StrongParV` avoiding non-ASCII pattern destructuring. -/
theorem StrongParV.elim {M M' : Term} {P : Prop} (h : StrongParV M M')
    (k : forall L N, ParV M M' -> HeadBetaVStar M L -> HeadSigmaStar L N -> IntParV N M' -> P) :
    P := by
  cases h.2 with
  | intro L hL =>
    cases hL with
    | intro N hN => exact k L N h.1 hN.1 hN.2.1 hN.2.2
/-- **Lemma 3.7 (`StrongParV`):** Strong parallel reduction is reflexive. -/
theorem strongParV_refl (M : Term) : StrongParV M M :=
  And.intro (parV_refl M) (Exists.intro M (Exists.intro M (And.intro (.refl M)
    (And.intro (.refl M) (intParV_refl M)))))

/-- Every `IntParV` step is a `StrongParV` step. -/
theorem IntParV.toStrongParV {M N : Term} (h : IntParV M N) : StrongParV M N :=
  And.intro h.toParV (Exists.intro M (Exists.intro M (And.intro (.refl M)
    (And.intro (.refl M) h))))

/-! ## Section 3: Auxiliary Lemmas (`Lems 3.8-3.17`), `Cor 3.18`, and Sequentialization (`Thm 3.4`) -/

/-- Inversion of `ParV (.var n) N`: `N = .var n`. -/
theorem ParV.var_inv {n : Nat} {N : Term} (h : ParV (.var n) N) : N = .var n := by
  cases h
  rfl

/-- Inversion of `ParV (.lam M) N`: `N = .lam M'` with `ParV M M'`. -/
theorem ParV.lam_inv {M N : Term} (h : ParV (.lam M) N) :
    exists M', N = .lam M' /\ ParV M M' := by
  cases h with
  | lam hM => exact Exists.intro _ (And.intro rfl hM)

/-- **Lemma 3.8(3) (`var`):** If `IntParV M (.var x)`, then `M = .var x`. -/
theorem IntParV.anti_var {M : Term} {x : Nat} (h : IntParV M (.var x)) : M = .var x := by
  cases h
  rfl

/-- **Lemma 3.8(3) (`lam`):** If `IntParV M (.lam N')`, then `M = .lam N` with `ParV N N'`. -/
theorem IntParV.anti_lam {M N' : Term} (h : IntParV M (.lam N')) :
    exists N, M = .lam N /\ ParV N N' := by
  cases h with
  | lam hN => exact Exists.intro _ (And.intro rfl hN)

/-- **Lemma 3.8(4):** If `ParV M M'`, then `ParV (.lam M) (.lam M')`, `IntParV (.lam M) (.lam M')`,
and `StrongParV (.lam M) (.lam M')`. -/
theorem lam_congr_parallel {M M' : Term} (h : ParV M M') :
    ParV (.lam M) (.lam M') /\ IntParV (.lam M) (.lam M') /\ StrongParV (.lam M) (.lam M') :=
  And.intro (.lam h) (And.intro (.lam h) (IntParV.lam h).toStrongParV)

/-- **Lemma 3.8(5) (`IntParV` <-> `ParV` on values):** On values `V, V'`, `IntParV V V' <-> ParV V V'`. -/
theorem intParV_iff_parV_of_isVal {V V' : Term} (hV : IsVal V) :
    IntParV V V' <-> ParV V V' := by
  constructor
  { exact IntParV.toParV }
  { intro h
    cases V with
    | var n =>
      rw [h.var_inv]
      exact .var n
    | lam A =>
      cases h.lam_inv with
      | intro A' hA' =>
        rw [hA'.1]
        exact .lam hA'.2
    | app _ _ => exact False.elim hV }

/-- **Lemma 3.8(5) (`StrongParV` <-> `ParV` on values):** On values `V, V'`,
`StrongParV V V' <-> ParV V V'`. -/
theorem strongParV_iff_parV_of_isVal {V V' : Term} (hV : IsVal V) :
    StrongParV V V' <-> ParV V V' := by
  constructor
  { intro h; exact h.1 }
  { intro h; exact ((intParV_iff_parV_of_isVal hV).mpr h).toStrongParV }

/-- **Lemma 3.9(3):** If `IntParV M M'`, `ParV N N'`, and `Not (IsVal M')`, then
`IntParV (.app M N) (.app M' N')`. -/
theorem IntParV.app_of_not_isVal {M M' N N' : Term} (hM : IntParV M M') (hN : ParV N N')
    (hnot : Not (IsVal M')) : IntParV (.app M N) (.app M' N') :=
  .appNonVal (fun hm => hnot (hM.isVal_iff.mp hm)) hM hN

/-- **Lemma 3.9(4a):** Every `VStep` embeds into `ParV`. -/
theorem VStep.toParV {M N : Term} (h : VStep M N) : ParV M N := by
  induction h with
  | betaV M V hV => exact .betaV hV (parV_refl M) (parV_refl V)
  | sigma1 M N L => exact .sigma1 (parV_refl M) (parV_refl N) (parV_refl L)
  | sigma3 V L N hV => exact .sigma3 hV (parV_refl V) (parV_refl L) (parV_refl N)
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .app ih (parV_refl _)
  | appR _ ih => exact .app (parV_refl _) ih

/-- **Lemma 3.9(4b):** Every `ParV` step embeds into `VStar`. -/
theorem ParV.toVStar {M N : Term} (h : ParV M N) : VStar M N := by
  induction h with
  | var n => exact .refl _
  | lam _ ih => exact ih.lam
  | app _ _ ihM ihN => exact ihM.app ihN
  | betaV hV _ hVV' ihM ihV =>
    have hV' : IsVal _ := hVV'.preserves_isVal hV
    exact (ihM.lam.app ihV).trans (.single (.betaV _ _ hV'))
  | sigma1 _ _ _ ihM ihN ihL =>
    exact ((ihM.lam.app ihN).app ihL).trans (.single (.sigma1 _ _ _))
  | sigma3 hV _ _ _ ihV ihL ihN =>
    have hV' : IsVal _ := (by assumption : ParV _ _).preserves_isVal hV
    exact (ihV.app (ihL.lam.app ihN)).trans (.single (.sigma3 _ _ _ hV'))

/-- **Lemma 3.9(4):** `VStar` and `ParVStar` coincide. -/
theorem vStar_iff_parVStar (M N : Term) : VStar M N <-> ParVStar M N := by
  constructor
  { intro h
    exact Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hv => VStep.toParV hv) h }
  { intro h
    exact (Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hp => hp.toVStar) h).flatten }

/-- **Lemma 3.9(5a):** Every `IntVStep` embeds into `IntParV`. -/
theorem IntVStep.toIntParV {M N : Term} (h : IntVStep M N) : IntParV M N := by
  induction h with
  | lam hM => exact .lam (VStep.toParV hM)
  | appValL hV _ ih => exact .appVal hV ih.toParV (intParV_refl _)
  | appValR hV _ ih => exact .appVal hV (parV_refl _) ih
  | appNonValL hM _ ih => exact .appNonVal hM ih (parV_refl _)
  | appNonValR hM hN => exact .appNonVal hM (intParV_refl _) (VStep.toParV hN)

/-- Every `VStar` step under `lam` embeds into `IntVStar (.lam M) (.lam M')`. -/
theorem intVStar_of_vStar_lam {M M' : Term} (h : VStar M M') : IntVStar (.lam M) (.lam M') :=
  IntVStar.lam h

/-- **Lemma 3.9(5b):** Every `IntParV` step embeds into `IntVStar`. -/
theorem IntParV.toIntVStar {M N : Term} (h : IntParV M N) : IntVStar M N := by
  induction h with
  | var n => exact .refl _
  | lam hN => exact IntVStar.lam hN.toVStar
  | @appVal V V' N N' hV hVV' _ ihN =>
    have hVV : IntVStar V V' := by
      cases V with
      | var k =>
        rw [hVV'.var_inv]
        exact .refl _
      | lam A =>
        cases hVV'.lam_inv with
        | intro A' hA' =>
          rw [hA'.1]
          exact IntVStar.lam hA'.2.toVStar
      | app _ _ => exact False.elim hV
    have hV' : IsVal V' := hVV'.preserves_isVal hV
    exact (IntVStar.appValL hV hVV).trans (IntVStar.appValR hV' ihN)
  | @appNonVal M M' N N' hM hMM' hNN' ihM =>
    have hM' : Not (IsVal M') := fun hm' => hM (hMM'.isVal_iff.mpr hm')
    exact (IntVStar.appNonValL hM ihM).trans (IntVStar.appNonValR hM' hNN'.toVStar)

/-- **Lemma 3.9(5):** `IntVStar` and `IntParVStar` coincide. -/
theorem intVStar_iff_intParVStar (M N : Term) : IntVStar M N <-> IntParVStar M N := by
  constructor
  { intro h
    exact Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hi => hi.toIntParV) h }
  { intro h
    exact (Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hip => hip.toIntVStar) h).flatten }

/-- **Lemma 3.9(6):** Parallel reduction `ParV` is confluent. -/
theorem parV_confluent : Huet80AbstractRewritingCore.Confluent ParV := by
  intro a b c hab hac
  have h1 : VStar a b := (vStar_iff_parVStar a b).mpr hab
  have h2 : VStar a c := (vStar_iff_parVStar a c).mpr hac
  cases vStep_confluent a b c h1 h2 with
  | intro d hd =>
    exact Exists.intro d
      (And.intro ((vStar_iff_parVStar b d).mp hd.1) ((vStar_iff_parVStar c d).mp hd.2))

/-- `ParV` is stable under variable renaming `ren`. -/
theorem parV_ren {M N : Term} (h : ParV M N) (rho : Nat -> Nat) :
    ParV (ren rho M) (ren rho N) := by
  induction h generalizing rho with
  | var n => exact .var (rho n)
  | lam _ ih => exact .lam (ih (liftRen rho))
  | app _ _ ihM ihN => exact .app (ihM rho) (ihN rho)
  | betaV hV _ _ ihM ihV =>
    simp only [ren, ren_subst0]
    exact .betaV (hV.ren rho) (ihM (liftRen rho)) (ihV rho)
  | sigma1 _ _ _ ihM ihN ihL =>
    simp only [ren]
    rw [ren_liftRen_shift1 rho _]
    exact .sigma1 (ihM (liftRen rho)) (ihN rho) (ihL rho)
  | sigma3 hV _ _ _ ihV ihL ihN =>
    simp only [ren]
    rw [ren_liftRen_shift1 rho _]
    exact .sigma3 (hV.ren rho) (ihV rho) (ihL (liftRen rho)) (ihN rho)

/-- Simultaneous value-substitution lemma for `ParV`. -/
theorem parV_subst {M M' : Term} (hM : ParV M M') {sig sig' : Nat -> Term}
    (hsigVal : IsValSubst sig) (hsig : forall n, ParV (sig n) (sig' n)) :
    ParV (subst sig M) (subst sig' M') := by
  induction hM generalizing sig sig' with
  | var n => exact hsig n
  | lam _ ih =>
    apply ParV.lam
    apply ih hsigVal.lift
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parV_ren (hsig k) Nat.succ
  | app _ _ ihM ihN => exact .app (ihM hsigVal hsig) (ihN hsigVal hsig)
  | betaV hV _ _ ihM ihV =>
    simp only [subst, subst_subst0]
    refine .betaV (hV.subst hsigVal) ?_ (ihV hsigVal hsig)
    apply ihM hsigVal.lift
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parV_ren (hsig k) Nat.succ
  | sigma1 _ _ _ ihM ihN ihL =>
    simp only [subst]
    rw [subst_liftSubst_shift1 sig' _]
    refine .sigma1 ?_ (ihN hsigVal hsig) (ihL hsigVal hsig)
    apply ihM hsigVal.lift
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parV_ren (hsig k) Nat.succ
  | sigma3 hV _ _ _ ihV ihL ihN =>
    simp only [subst]
    rw [subst_liftSubst_shift1 sig' _]
    refine .sigma3 (hV.subst hsigVal) (ihV hsigVal hsig) ?_ (ihN hsigVal hsig)
    apply ihL hsigVal.lift
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parV_ren (hsig k) Nat.succ

/-- **Lemma 3.10 (Substitution vs. `ParV`):** If `IsVal V`, `ParV M M'`, and `ParV V V'`, then
`ParV (subst0 V M) (subst0 V' M')`. -/
theorem parV_subst0 {M M' V V' : Term} (hV : IsVal V) (hM : ParV M M') (hVV' : ParV V V') :
    ParV (subst0 V M) (subst0 V' M') := by
  apply parV_subst hM (isValSubst_cons hV)
  intro n
  cases n with
  | zero => exact hVV'
  | succ k => exact .var k

/-- **Lemma 3.11(1):** One step of `HeadSigmaStep` followed by `HeadBetaVStep` commutes to
one step of `HeadBetaVStep` followed by at most one step of `HeadSigmaStep`. -/
theorem headSigma_headBetaV_commute_step {M L N : Term}
    (hs : HeadSigmaStep M L) (hb : HeadBetaVStep L N) :
    exists L', HeadBetaVStep M L' /\ Huet80AbstractRewritingCore.RedRefl HeadSigmaStep L' N := by
  have h1 : HeadSigmaEval M L := hs.toHeadSigmaEval
  have h2 : EvalVStep L N := hb.toEvalVStep
  clear hs hb
  have hres : exists L', EvalVStep M L' /\ Huet80AbstractRewritingCore.RedRefl HeadSigmaEval L' N := by
    induction h1 generalizing N with
    | sigma1 M0 N0 L0 =>
      cases h2 with
      | betaV _ _ hN0 =>
        have hEq : subst0 N0 (.app M0 (shift1 L0)) = .app (subst0 N0 M0) L0 := by
          have hs0 := subst0_shift1 N0 L0
          simp only [subst0] at hs0
          simp only [subst0, subst]
          rw [hs0]
        rw [hEq]
        exact Exists.intro (.app (subst0 N0 M0) L0)
          (And.intro (.appL (.betaV M0 N0 hN0)) (Or.inl rfl))
      | appL hlam => exact False.elim (hlam.not_of_isVal (isVal_lam _))
      | appR _ hN0 =>
        exact Exists.intro (.app (.app (.lam M0) _) L0)
          (And.intro (.appL (.appR (isVal_lam M0) hN0)) (Or.inr (.sigma1 M0 _ L0)))
    | sigma3 V L0 N0 hV =>
      cases h2 with
      | betaV _ _ hN0 =>
        have hEq : subst0 N0 (.app (shift1 V) L0) = .app V (subst0 N0 L0) := by
          have hs0 := subst0_shift1 N0 V
          simp only [subst0] at hs0
          simp only [subst0, subst]
          rw [hs0]
        rw [hEq]
        exact Exists.intro (.app V (subst0 N0 L0))
          (And.intro (.appR hV (.betaV L0 N0 hN0)) (Or.inl rfl))
      | appL hlam => exact False.elim (hlam.not_of_isVal (isVal_lam _))
      | appR _ hN0 =>
        exact Exists.intro (.app V (.app (.lam L0) _))
          (And.intro (.appR hV (.appR (isVal_lam L0) hN0)) (Or.inr (.sigma3 V L0 _ hV)))
    | @appL A A' B hsA ih =>
      have hNotV : Not (IsVal A') := fun hv => hsA.not_to_isVal hv
      cases h2 with
      | betaV _ _ _ => exact False.elim (hNotV (isVal_lam _))
      | appL hA' =>
        cases ih hA' with
        | intro A1 hA1 =>
          refine Exists.intro (.app A1 B) (And.intro (.appL hA1.1) ?_)
          rcases hA1.2 with rfl | hsig
          { exact Or.inl rfl }
          { exact Or.inr (.appL hsig) }
      | appR hVA' _ => exact False.elim (hNotV hVA')
    | @appR V A A' hV hsA ih =>
      have hNotV : Not (IsVal A') := fun hv => hsA.not_to_isVal hv
      cases h2 with
      | betaV _ _ hVA' => exact False.elim (hNotV hVA')
      | appL hVstep => exact False.elim (hVstep.not_of_isVal hV)
      | appR _ hA' =>
        cases ih hA' with
        | intro A1 hA1 =>
          refine Exists.intro (.app V A1) (And.intro (.appR hV hA1.1) ?_)
          rcases hA1.2 with rfl | hsig
          { exact Or.inl rfl }
          { exact Or.inr (.appR hV hsig) }
  cases hres with
  | intro L' hL' =>
    refine Exists.intro L' (And.intro (EvalVStep.toHeadBetaVStep hL'.1) ?_)
    rcases hL'.2 with rfl | hsig
    { exact Or.inl rfl }
    { exact Or.inr hsig.toHeadSigmaStep }

/-- **Lemma 3.11(2):** `HeadSigmaStar` can be postponed after `HeadBetaVStar`. -/
theorem headSigmaStar_headBetaVStar_commute {M L N : Term}
    (hs : HeadSigmaStar M L) (hb : HeadBetaVStar L N) :
    exists L', HeadBetaVStar M L' /\ HeadSigmaStar L' N := by
  have hOne : forall A B C, HeadSigmaStep A B -> HeadBetaVStar B C ->
      exists L', HeadBetaVStar A L' /\ Huet80AbstractRewritingCore.RedRefl HeadSigmaStep L' C := by
    intro A B C hAB hBC
    refine Huet80AbstractRewritingCore.RedStar.induction_head
      (P := fun X Y => forall Z, HeadSigmaStep Z X ->
        exists L', HeadBetaVStar Z L' /\ Huet80AbstractRewritingCore.RedRefl HeadSigmaStep L' Y)
      (fun X Z hZX => Exists.intro Z (And.intro (.refl Z) (Or.inr hZX)))
      (fun hstep _ ih Z hZX => by
        cases headSigma_headBetaV_commute_step hZX hstep with
        | intro Z1 hZ1 =>
          rcases hZ1.2 with rfl | hsig
          { exact Exists.intro _ (And.intro (.head hZ1.1 (by assumption)) (Or.inl rfl)) }
          { cases ih Z1 hsig with
            | intro L' hL' =>
              exact Exists.intro L' (And.intro (.head hZ1.1 hL'.1) hL'.2) })
      hBC A hAB
  induction hs generalizing N with
  | refl => exact Exists.intro N (And.intro hb (.refl N))
  | tail _ hstep ih =>
    cases hOne _ _ N hstep hb with
    | intro B hB =>
      cases ih hB.1 with
      | intro L' hL' =>
        exact Exists.intro L'
          (And.intro hL'.1 (hL'.2.trans (Huet80AbstractRewritingCore.RedStar.of_redRefl hB.2)))

/-- **Lemma 3.11(3):** Any `HeadVStar` sequence factors into `HeadBetaVStar` followed by `HeadSigmaStar`. -/
theorem headVStar_split {M M' : Term} (h : HeadVStar M M') :
    exists N, HeadBetaVStar M N /\ HeadSigmaStar N M' := by
  induction h with
  | refl => exact Exists.intro M (And.intro (.refl M) (.refl M))
  | tail _ hstep ih =>
    cases ih with
    | intro N hN =>
      rcases hstep with hb | hs
      { cases headSigmaStar_headBetaVStar_commute hN.2 (.single hb) with
        | intro N' hN' =>
          exact Exists.intro N' (And.intro (hN.1.trans hN'.1) hN'.2) }
      { exact Exists.intro N (And.intro hN.1 (.tail hN.2 hs)) }

/-- **Lemma 3.12:** If `StrongParV M M'`, `ParV N N'`, and `Not (IsVal M')`, then
`StrongParV (.app M N) (.app M' N')`. -/
theorem strongParV_app_of_not_isVal {M M' N N' : Term}
    (hM : StrongParV M M') (hN : ParV N N') (hNot : Not (IsVal M')) :
    StrongParV (.app M N) (.app M' N') :=
  hM.elim fun L L' hMP hb hs hi =>
    And.intro (.app hMP hN)
      (Exists.intro (.app L N) (Exists.intro (.app L' N)
        (And.intro (hb.appL N) (And.intro (hs.appL N) (hi.app_of_not_isVal hN hNot)))))

/-- **Lemma 3.13 (Applicative Closure of `StrongParV`):** If `StrongParV M M'` and
`StrongParV N N'`, then `StrongParV (.app M N) (.app M' N')`. -/
theorem strongParV_app {M M' N N' : Term}
    (hM : StrongParV M M') (hN : StrongParV N N') :
    StrongParV (.app M N) (.app M' N') := by
  have hValOr : IsVal M' \/ Not (IsVal M') := by
    cases M' with
    | var k => exact Or.inl (isVal_var k)
    | lam A => exact Or.inl (isVal_lam A)
    | app A B => exact Or.inr (not_isVal_app A B)
  rcases hValOr with hVal | hVal
  { exact hM.elim fun M0 M0' hMP hMb hMs hMi =>
      hN.elim fun N0 N0' hNP hNb hNs hNi => by
        have hM0'Val : IsVal M0' := hMi.isVal_iff.mpr hVal
        have hM0Eq : M0 = M0' := by
          cases hMs with
          | refl => rfl
          | tail _ hstep => exact False.elim (hstep.not_to_isVal hM0'Val)
        subst hM0Eq
        exact And.intro (.app hMP hNP)
          (Exists.intro (.app M0 N0) (Exists.intro (.app M0 N0')
            (And.intro ((hMb.appL N).trans (hNb.appR hM0'Val))
              (And.intro (hNs.appR hM0'Val) (.appVal hM0'Val hMi.toParV hNi))))) }
  { exact strongParV_app_of_not_isVal hM hN.1 hVal }

/-- **Lemma 3.14 (Substitution vs. `IntParV`):** If `IsVal V`, `IntParV M M'`, and
`IntParV V V'`, then `IntParV (subst0 V M) (subst0 V' M')`. -/
theorem intParV_subst0 {M M' V V' : Term} (hV : IsVal V)
    (hM : IntParV M M') (hVV' : IntParV V V') :
    IntParV (subst0 V M) (subst0 V' M') := by
  have hVP : ParV V V' := hVV'.toParV
  induction hM with
  | var n =>
    cases n with
    | zero => exact hVV'
    | succ k => exact .var k
  | lam hN =>
    simp only [subst0, subst]
    apply IntParV.lam
    apply parV_subst hN (isValSubst_cons hV).lift
    intro n
    cases n with
    | zero => exact .var 0
    | succ k =>
      cases k with
      | zero => exact parV_ren hVP Nat.succ
      | succ j => exact .var (j + 1)
  | @appVal U U' N0 N0' hU hUU' _ ihN =>
    simp only [subst0, subst]
    exact .appVal (hU.subst0 hV) (parV_subst0 hV hUU' hVP) ihN
  | @appNonVal A A' B B' hA _ hBB' ihA =>
    simp only [subst0, subst]
    have hSubA : Not (IsVal (subst (consSubst V) A)) := by
      cases A with
      | var _ => exact False.elim (hA (isVal_var _))
      | lam _ => exact False.elim (hA (isVal_lam _))
      | app _ _ => exact not_isVal_app _ _
    exact .appNonVal hSubA ihA (parV_subst0 hV hBB' hVP)

/-- **Lemma 3.15 (Substitution vs. `StrongParV`):** If `IsVal V`, `StrongParV M M'`, and
`StrongParV V V'`, then `StrongParV (subst0 V M) (subst0 V' M')`. -/
theorem strongParV_subst0 {M M' V V' : Term} (hV : IsVal V)
    (hM : StrongParV M M') (hVV' : StrongParV V V') :
    StrongParV (subst0 V M) (subst0 V' M') :=
  hM.elim fun L N hMP hb hs hi =>
    let hVP : ParV V V' := hVV'.1
    let hVi : IntParV V V' := (intParV_iff_parV_of_isVal hV).mpr hVP
    let hsig : IsValSubst (consSubst V) := isValSubst_cons hV
    And.intro (parV_subst0 hV hMP hVP)
      (Exists.intro (subst0 V L) (Exists.intro (subst0 V N)
        (And.intro (hb.subst hsig) (And.intro (hs.subst hsig) (intParV_subst0 hV hi hVi)))))

/-- **Lemma 3.16 (Key Lemma):** Every parallel reduction `ParV M M'` is a strong parallel
reduction `StrongParV M M'`. -/
theorem parV_to_strongParV {M M' : Term} (h : ParV M M') : StrongParV M M' := by
  induction h with
  | var n => exact strongParV_refl (.var n)
  | lam hM _ => exact (lam_congr_parallel hM).2.2
  | app _ _ ihM ihN => exact strongParV_app ihM ihN
  | betaV hV hM0 hV0 ihM ihV =>
    exact (strongParV_subst0 hV ihM ihV).elim fun L N _ hb hsig hi =>
      And.intro (.betaV hV hM0 hV0)
        (Exists.intro L (Exists.intro N (And.intro (.head (.betaV _ _ hV []) hb)
          (And.intro hsig hi))))
  | @sigma1 M0 M0' N0 N0' L0 L0' hM0 hN0 hL0 _ ihN _ =>
    have hML : ParV (.app M0 (shift1 L0)) (.app M0' (shift1 L0')) :=
      .app hM0 (parV_ren hL0 Nat.succ)
    have hLamS : StrongParV (.lam (.app M0 (shift1 L0))) (.lam (.app M0' (shift1 L0'))) :=
      (lam_congr_parallel hML).2.2
    exact (strongParV_app hLamS ihN).elim fun L N _ hb hsig hi => by
      have h1 : HeadSigmaStar (.app (.app (.lam M0) N0) L0) (.app (.lam (.app M0 (shift1 L0))) N0) :=
        .single (.sigma1 M0 N0 L0 [])
      cases headSigmaStar_headBetaVStar_commute h1 hb with
      | intro L' hL' =>
        exact And.intro (.sigma1 hM0 hN0 hL0)
          (Exists.intro L' (Exists.intro N (And.intro hL'.1 (And.intro (hL'.2.trans hsig) hi))))
  | @sigma3 V0 V0' L0 L0' N0 N0' hV0 hV0' hL0 hN0 _ _ ihN =>
    have hVL : ParV (.app (shift1 V0) L0) (.app (shift1 V0') L0') :=
      .app (parV_ren hV0' Nat.succ) hL0
    have hLamS : StrongParV (.lam (.app (shift1 V0) L0)) (.lam (.app (shift1 V0') L0')) :=
      (lam_congr_parallel hVL).2.2
    exact (strongParV_app hLamS ihN).elim fun L N _ hb hsig hi => by
      have h1 : HeadSigmaStar (.app V0 (.app (.lam L0) N0)) (.app (.lam (.app (shift1 V0) L0)) N0) :=
        .single (.sigma3 V0 L0 N0 hV0 [])
      cases headSigmaStar_headBetaVStar_commute h1 hb with
      | intro L' hL' =>
        exact And.intro (.sigma3 hV0 hV0' hL0 hN0)
          (Exists.intro L' (Exists.intro N (And.intro hL'.1 (And.intro (hL'.2.trans hsig) hi))))

/-- **Lemma 3.17 (Postponement, version 1):** An internal parallel step followed by a head
`beta_v` or head `sigma` step commutes to a head step followed by `ParV`. -/
theorem intParV_postpone_betaV {M L N : Term} (hi : IntParV M L) (hb : HeadBetaVStep L N) :
    exists L', HeadBetaVStep M L' /\ ParV L' N := by
  have he : EvalVStep L N := hb.toEvalVStep
  clear hb
  have hres : exists L', EvalVStep M L' /\ ParV L' N := by
    induction hi generalizing N with
    | var _ => cases he
    | lam _ => exact False.elim (he.not_of_isVal (isVal_lam _))
    | @appVal V V' M0 L0 hV hV' hM0 ih =>
      have hV'Val : IsVal V' := hV'.preserves_isVal hV
      cases he with
      | betaV body _ hL0Val =>
        cases V with
        | var _ => cases hV'
        | app _ _ => exact False.elim hV
        | lam body0 =>
          cases hV'.lam_inv with
          | intro body' hbody' =>
            injection hbody'.1 with hEq
            subst hEq
            have hM0Val : IsVal M0 := hM0.isVal_iff.mpr hL0Val
            exact Exists.intro (subst0 M0 body0)
              (And.intro (.betaV body0 M0 hM0Val) (parV_subst0 hM0Val hbody'.2 hM0.toParV))
      | appL hVstep => exact False.elim (hVstep.not_of_isVal hV'Val)
      | appR _ hL0step =>
        cases ih hL0step with
        | intro L0' hL0' =>
          exact Exists.intro (.app V L0') (And.intro (.appR hV hL0'.1) (.app hV' hL0'.2))
    | @appNonVal A A' B B' hA hAA' hBB' ihA =>
      have hNotA' : Not (IsVal A') := fun ha' => hA (hAA'.isVal_iff.mpr ha')
      cases he with
      | betaV _ _ _ => exact False.elim (hNotA' (isVal_lam _))
      | appL hA'step =>
        cases ihA hA'step with
        | intro A1 hA1 =>
          exact Exists.intro (.app A1 B) (And.intro (.appL hA1.1) (.app hA1.2 hBB'))
      | appR hA'Val _ => exact False.elim (hNotA' hA'Val)
  cases hres with
  | intro L' hL' =>
    exact Exists.intro L' (And.intro (EvalVStep.toHeadBetaVStep hL'.1) hL'.2)

/-- **Lemma 3.17 (Postponement, version 1 for `HeadSigmaStep`):** An internal parallel step
followed by a head `sigma` step commutes to a head `sigma` step followed by `ParV`. -/
theorem intParV_postpone_sigma {M L N : Term} (hi : IntParV M L) (hs : HeadSigmaStep L N) :
    exists L', HeadSigmaStep M L' /\ ParV L' N := by
  have he : HeadSigmaEval L N := hs.toHeadSigmaEval
  clear hs
  have hres : exists L', HeadSigmaEval M L' /\ ParV L' N := by
    induction hi generalizing N with
    | var _ => cases he
    | lam _ => cases he
    | @appVal V V' M0 L0 hV hV' hM0 ih =>
      have hV'Val : IsVal V' := hV'.preserves_isVal hV
      cases he with
      | sigma1 _ _ _ => exact False.elim hV'Val
      | sigma3 _ L1 N1 _ =>
        cases hM0 with
        | @appVal U0 U0' M02 L02 hU0 hU0' hM02 =>
          cases U0 with
          | var _ => cases hU0'
          | app _ _ => exact False.elim hU0
          | lam A0 =>
            cases hU0'.lam_inv with
            | intro A0' hA0' =>
              have hEq : A0' = L1 := by
                injection hA0'.1 with h1
                exact h1.symm
              subst hEq
              exact Exists.intro (.app (.lam (.app (shift1 V) A0)) M02)
                (And.intro (.sigma3 V A0 M02 hV)
                  (.app (.lam (.app (parV_ren hV' Nat.succ) hA0'.2)) hM02.toParV))
        | appNonVal hA hAA' _ => exact False.elim (hA (hAA'.isVal_iff.mpr (isVal_lam _)))
      | appL hVstep => exact False.elim (HeadSigmaStep.not_of_isVal hV'Val hVstep.toHeadSigmaStep)
      | appR _ hL0step =>
        cases ih hL0step with
        | intro L0' hL0' =>
          exact Exists.intro (.app V L0') (And.intro (.appR hV hL0'.1) (.app hV' hL0'.2))
    | @appNonVal A A' B B' hA hAA' hBB' ihA =>
      have hNotA' : Not (IsVal A') := fun ha' => hA (hAA'.isVal_iff.mpr ha')
      cases he with
      | sigma1 M1 N1 _ =>
        cases hAA' with
        | @appVal U0 U0' M02 _ hU0 hU0' hM02 =>
          cases U0 with
          | var _ => cases hU0'
          | app _ _ => exact False.elim hU0
          | lam A0 =>
            cases hU0'.lam_inv with
            | intro A0' hA0' =>
              have hEq : A0' = M1 := by
                injection hA0'.1 with h1
                exact h1.symm
              subst hEq
              exact Exists.intro (.app (.lam (.app A0 (shift1 B))) M02)
                (And.intro (.sigma1 A0 M02 B)
                  (.app (.lam (.app hA0'.2 (parV_ren hBB' Nat.succ))) hM02.toParV))
        | appNonVal hU hUU' _ => exact False.elim (hU (hUU'.isVal_iff.mpr (isVal_lam _)))
      | sigma3 _ _ _ hVA' => exact False.elim (hNotA' hVA')
      | appL hA'step =>
        cases ihA hA'step with
        | intro A1 hA1 =>
          exact Exists.intro (.app A1 B) (And.intro (.appL hA1.1) (.app hA1.2 hBB'))
      | appR hVA' _ => exact False.elim (hNotA' hVA')
  cases hres with
  | intro L' hL' =>
    exact Exists.intro L' (And.intro hL'.1.toHeadSigmaStep hL'.2)

/-- **Corollary 3.18 (`HeadBetaVStep`):** `IntParV M L` and `HeadBetaVStep L N` imply
`exists L' L'', HeadBetaVPlus M L' /\ HeadSigmaStar L' L'' /\ IntParV L'' N`. -/
theorem cor318_postpone_betaV {M L N : Term} (hi : IntParV M L) (hb : HeadBetaVStep L N) :
    exists L' L'', HeadBetaVPlus M L' /\ HeadSigmaStar L' L'' /\ IntParV L'' N := by
  cases intParV_postpone_betaV hi hb with
  | intro K hK =>
    exact (parV_to_strongParV hK.2).elim fun L1 L2 _ h1 h2 h3 =>
      Exists.intro L1 (Exists.intro L2
        (And.intro (Huet80AbstractRewritingCore.RedPlus.of_redPlus_trans_redStar (.single hK.1) h1)
          (And.intro h2 h3)))

/-- **Corollary 3.18 (`HeadSigmaStep`):** `IntParV M L` and `HeadSigmaStep L N` imply
`exists L' L'', HeadBetaVStar M L' /\ HeadSigmaStar L' L'' /\ IntParV L'' N`. -/
theorem cor318_postpone_sigma {M L N : Term} (hi : IntParV M L) (hs : HeadSigmaStep L N) :
    exists L' L'', HeadBetaVStar M L' /\ HeadSigmaStar L' L'' /\ IntParV L'' N := by
  cases intParV_postpone_sigma hi hs with
  | intro K hK =>
    exact (parV_to_strongParV hK.2).elim fun L1 L2 _ h1 h2 h3 => by
      cases headSigmaStar_headBetaVStar_commute (.single hK.1) h1 with
      | intro L' hL' =>
        exact Exists.intro L' (Exists.intro L2 (And.intro hL'.1 (And.intro (hL'.2.trans h2) h3)))

/-- Multi-step postponement of `IntParV` past `HeadVStar`. -/
theorem intParV_headVStar_postpone {M L N : Term} (hi : IntParV M L) (hh : HeadVStar L N) :
    exists L', HeadVStar M L' /\ IntParV L' N := by
  refine Huet80AbstractRewritingCore.RedStar.induction_head (R := HeadVStep)
    (P := fun X Y => forall A, IntParV A X -> exists L', HeadVStar A L' /\ IntParV L' Y)
    (fun X A hAX => Exists.intro A (And.intro (.refl A) hAX))
    (fun hstep _ ih A hAX => by
      rcases hstep with hb | hs
      { cases cor318_postpone_betaV hAX hb with
        | intro L1 h1 =>
          cases h1 with
          | intro L2 h2 =>
            have hHV1 : HeadVStar A L1 :=
              Huet80AbstractRewritingCore.RedStar.mono (fun _ _ x => Or.inl x) h2.1.toRedStar
            have hHV2 : HeadVStar L1 L2 :=
              Huet80AbstractRewritingCore.RedStar.mono (fun _ _ x => Or.inr x) h2.2.1
            cases ih L2 h2.2.2 with
            | intro L' hL' =>
              exact Exists.intro L' (And.intro ((hHV1.trans hHV2).trans hL'.1) hL'.2) }
      { cases cor318_postpone_sigma hAX hs with
        | intro L1 h1 =>
          cases h1 with
          | intro L2 h2 =>
            have hHV1 : HeadVStar A L1 :=
              Huet80AbstractRewritingCore.RedStar.mono (fun _ _ x => Or.inl x) h2.1
            have hHV2 : HeadVStar L1 L2 :=
              Huet80AbstractRewritingCore.RedStar.mono (fun _ _ x => Or.inr x) h2.2.1
            cases ih L2 h2.2.2 with
            | intro L' hL' =>
              exact Exists.intro L' (And.intro ((hHV1.trans hHV2).trans hL'.1) hL'.2) })
    hh M hi

/-- Sequentialization at the level of `ParVStar` and `IntParVStar`. -/
theorem parVStar_sequentialize {M M' : Term} (h : ParVStar M M') :
    exists L N, HeadBetaVStar M L /\ HeadSigmaStar L N /\ IntParVStar N M' := by
  have hHV : exists K, HeadVStar M K /\ IntParVStar K M' := by
    refine Huet80AbstractRewritingCore.RedStar.induction_head (R := ParV)
      (P := fun A B => exists K, HeadVStar A K /\ IntParVStar K B)
      (fun A => Exists.intro A (And.intro (.refl A) (.refl A)))
      (fun hstep _ ih => by
        exact (parV_to_strongParV hstep).elim fun L0 N0 _ h0 h1 h2 => by
          cases ih with
          | intro K1 hK1 =>
            cases intParV_headVStar_postpone h2 hK1.1 with
            | intro K2 hK2 =>
              have hA0 : HeadVStar _ L0 :=
                Huet80AbstractRewritingCore.RedStar.mono (fun _ _ x => Or.inl x) h0
              have h01 : HeadVStar L0 N0 :=
                Huet80AbstractRewritingCore.RedStar.mono (fun _ _ x => Or.inr x) h1
              exact Exists.intro K2
                (And.intro ((hA0.trans h01).trans hK2.1) (.head hK2.2 hK1.2)))
      h
  cases hHV with
  | intro K hK =>
    cases headVStar_split hK.1 with
    | intro L hL =>
      exact Exists.intro L (Exists.intro K (And.intro hL.1 (And.intro hL.2 hK.2)))

/-- **Theorem 3.4 (Sequentialization):** Every `v`-reduction sequence `VStar M M'` factors into
head `beta_v`-steps, followed by head `sigma`-steps, followed by internal `v`-steps. -/
theorem thm34_sequentialization {M M' : Term} (h : VStar M M') :
    exists L N, HeadBetaVStar M L /\ HeadSigmaStar L N /\ IntVStar N M' := by
  cases parVStar_sequentialize ((vStar_iff_parVStar M M').mp h) with
  | intro L hL =>
    cases hL with
    | intro N hN =>
      exact Exists.intro L (Exists.intro N
        (And.intro hN.1 (And.intro hN.2.1 ((intVStar_iff_intParVStar N M').mpr hN.2.2))))

/-- **Theorem 3.4 (Evaluator Form):** Sequentialization expressed with `Plotkin75CBVLambdaCore.EvalVStar`. -/
theorem thm34_sequentialization_evalV {M M' : Term} (h : VStar M M') :
    exists L N, EvalVStar M L /\ HeadSigmaStar L N /\ IntVStar N M' := by
  cases thm34_sequentialization h with
  | intro L hL =>
    cases hL with
    | intro N hN =>
      exact Exists.intro L (Exists.intro N
        (And.intro ((headBetaVStar_iff_evalVStar M L).mp hN.1) (And.intro hN.2.1 hN.2.2)))

/-! ## Section 4: Counterexamples (`Def 3.3`, `Fig 1`, `Sec 3`, `Lem 3.9(3)`, `Sec 6`) -/

/-- Set-difference internal reduction literally from published `Def 3.3`: `VStep \ HeadVStep`. -/
def IntVStepDef33 (M N : Term) : Prop :=
  VStep M N /\ Not (HeadVStep M N)

/-- 5-node witness `M = (lam x. (lam y. y) x) z` where head and internal `beta_v`-steps produce
the same target `I z`. -/
def def33CeM : Term :=
  .app (.lam (.app (.lam (.var 0)) (.var 0))) (.var 1)

/-- Target `I z = (lam y. y) z` of both the head and internal `beta_v`-redexes in `def33CeM`. -/
def def33CeIz : Term :=
  .app (.lam (.var 0)) (.var 1)

/-- Every `VStep` from `def33CeM` equals `def33CeIz`. -/
theorem def33CeM_vStep_eq {X : Term} (h : VStep def33CeM X) : X = def33CeIz := by
  cases h with
  | betaV => rfl
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | betaV => rfl
      | appL h3 =>
        cases h3 with
        | lam h4 => cases h4
      | appR h3 => cases h3
  | appR h1 => cases h1

/-- `def33CeM` steps to `def33CeIz` under `HeadBetaVStep` (hence `HeadVStep`). -/
theorem def33CeM_headV_def33CeIz : HeadVStep def33CeM def33CeIz :=
  Or.inl (.betaV (.app (.lam (.var 0)) (.var 0)) (.var 1) (isVal_var 1) [])

/-- `def33CeM` reduces to `def33CeIz` under `IntParV` and repaired `IntVStep`. -/
theorem def33CeM_int_repairs : IntParV def33CeM def33CeIz /\ IntVStep def33CeM def33CeIz :=
  And.intro
    (.appVal (isVal_lam _) (.lam (.betaV (isVal_var 0) (.var 0) (.var 0))) (.var 1))
    (.appValL (isVal_lam _) (.lam (.betaV (.var 0) (.var 0) (isVal_var 0))))

/-- **Erratum Witness (`Def 3.3` Set-Difference Defect):** `IntParV def33CeM def33CeIz` holds, yet
`RedStar IntVStepDef33 def33CeM def33CeIz` is false, refuting `Lem 3.9(5)` for set-difference
internal reduction while our inductive `IntVStep` repairs it. -/
theorem def33_setdiff_breaks_lem39_5 :
    IntParV def33CeM def33CeIz /\
    IntVStep def33CeM def33CeIz /\
    Not (Huet80AbstractRewritingCore.RedStar IntVStepDef33 def33CeM def33CeIz) := by
  refine And.intro def33CeM_int_repairs.1 (And.intro def33CeM_int_repairs.2 ?_)
  intro hstar
  have hno : forall X, Not (IntVStepDef33 def33CeM X) := by
    intro X hX
    have hEq := def33CeM_vStep_eq hX.1
    subst hEq
    exact hX.2 def33CeM_headV_def33CeIz
  cases Huet80AbstractRewritingCore.RedStar.cases_head hstar with
  | inl hEq => exact absurd hEq (by decide)
  | inr hstep =>
    cases hstep with
    | intro y hy => exact hno y hy.1

/-- `Figure 1` starting term `N = (lam y. y') (Delta (x I)) I`. -/
def fig1N : Term :=
  .app (.app (.lam (.var 1)) (.app omegaTerm (.app (.var 0) idTerm))) idTerm

/-- `Figure 1` left branch `N0 = (lam y. y' I) (Delta (x I))`. -/
def fig1N0 : Term :=
  .app (.lam (.app (.var 1) idTerm)) (.app omegaTerm (.app (.var 0) idTerm))

/-- `Figure 1` left normal form `N0' = (lam z. (lam y. y' I) (z z)) (x I)`. -/
def fig1N0' : Term :=
  .app (.lam (.app (.lam (.app (.var 2) idTerm)) (.app (.var 0) (.var 0)))) (.app (.var 0) idTerm)

/-- `Figure 1` right branch `N1 = (lam z. (lam y. y') (z z)) (x I) I`. -/
def fig1N1 : Term :=
  .app (.app (.lam (.app (.lam (.var 2)) (.app (.var 0) (.var 0)))) (.app (.var 0) idTerm)) idTerm

/-- `Figure 1` right normal form `N1' = (lam z. (lam y. y') (z z) I) (x I)`. -/
def fig1N1' : Term :=
  .app (.lam (.app (.app (.lam (.var 2)) (.app (.var 0) (.var 0))) idTerm)) (.app (.var 0) idTerm)

/-- `fig1N0'` is a `HeadVStep`-normal form. -/
theorem fig1N0'_head_nf : Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N0' := by
  intro X h
  rcases h with hb | hs
  { have he := hb.toEvalVStep
    cases he with
    | betaV _ _ hV => exact hV
    | appL h1 => exact h1.not_of_isVal (isVal_lam _)
    | appR _ h1 =>
      cases h1 with
      | appL h2 => cases h2
      | appR _ h2 => exact h2.not_of_isVal (isVal_lam _) }
  { have he := hs.toHeadSigmaEval
    cases he with
    | appL h1 => cases h1
    | appR _ h1 =>
      cases h1 with
      | appL h2 => cases h2
      | appR _ h2 => cases h2 }

/-- `fig1N1'` is a `HeadVStep`-normal form. -/
theorem fig1N1'_head_nf : Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N1' := by
  intro X h
  rcases h with hb | hs
  { have he := hb.toEvalVStep
    cases he with
    | betaV _ _ hV => exact hV
    | appL h1 => exact h1.not_of_isVal (isVal_lam _)
    | appR _ h1 =>
      cases h1 with
      | appL h2 => cases h2
      | appR _ h2 => exact h2.not_of_isVal (isVal_lam _) }
  { have he := hs.toHeadSigmaEval
    cases he with
    | appL h1 => cases h1
    | appR _ h1 =>
      cases h1 with
      | appL h2 => cases h2
      | appR _ h2 => cases h2 }

/-- **Figure 1 Witness:** `HeadSigmaStep` and `HeadVStep` are not confluent (`fig1N` reduces via
head `sigma`-steps to two distinct head normal forms `fig1N0'` and `fig1N1'`, joined only by
an internal `IntVStep`). -/
theorem fig1_head_sigma_non_confluent :
    HeadSigmaStar fig1N fig1N0' /\
    HeadSigmaStar fig1N fig1N1' /\
    Not (fig1N0' = fig1N1') /\
    Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N0' /\
    Huet80AbstractRewritingCore.IsNormalForm HeadVStep fig1N1' /\
    IntVStep fig1N1' fig1N0' := by
  have hN_N0 : HeadSigmaStep fig1N fig1N0 := by
    have hs : shift1 idTerm = idTerm := by decide
    change HeadSigmaStep (.app (.app (.lam (.var 1)) (.app omegaTerm (.app (.var 0) idTerm))) idTerm)
      (.app (.lam (.app (.var 1) idTerm)) (.app omegaTerm (.app (.var 0) idTerm)))
    rw [<- hs]
    exact .sigma1 (.var 1) (.app omegaTerm (.app (.var 0) idTerm)) idTerm []
  have hN0_N0' : HeadSigmaStep fig1N0 fig1N0' := by
    have hs : shift1 (.lam (.app (.var 1) idTerm)) = .lam (.app (.var 2) idTerm) := by decide
    change HeadSigmaStep
      (.app (.lam (.app (.var 1) idTerm)) (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) idTerm)))
      (.app (.lam (.app (.lam (.app (.var 2) idTerm)) (.app (.var 0) (.var 0)))) (.app (.var 0) idTerm))
    rw [<- hs]
    exact .sigma3 (.lam (.app (.var 1) idTerm)) (.app (.var 0) (.var 0)) (.app (.var 0) idTerm) (isVal_lam _) []
  have hN_N1 : HeadSigmaStep fig1N fig1N1 := by
    have hs : shift1 (.lam (.var 1)) = .lam (.var 2) := by decide
    have hsub : HeadSigmaStep (.app (.lam (.var 1)) (.app omegaTerm (.app (.var 0) idTerm)))
        (.app (.lam (.app (.lam (.var 2)) (.app (.var 0) (.var 0)))) (.app (.var 0) idTerm)) := by
      change HeadSigmaStep
        (.app (.lam (.var 1)) (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) idTerm)))
        (.app (.lam (.app (.lam (.var 2)) (.app (.var 0) (.var 0)))) (.app (.var 0) idTerm))
      rw [<- hs]
      exact .sigma3 (.lam (.var 1)) (.app (.var 0) (.var 0)) (.app (.var 0) idTerm) (isVal_lam _) []
    exact hsub.appL idTerm
  have hN1_N1' : HeadSigmaStep fig1N1 fig1N1' := by
    have hs : shift1 idTerm = idTerm := by decide
    change HeadSigmaStep
      (.app (.app (.lam (.app (.lam (.var 2)) (.app (.var 0) (.var 0)))) (.app (.var 0) idTerm)) idTerm)
      (.app (.lam (.app (.app (.lam (.var 2)) (.app (.var 0) (.var 0))) idTerm)) (.app (.var 0) idTerm))
    rw [<- hs]
    exact .sigma1 (.app (.lam (.var 2)) (.app (.var 0) (.var 0))) (.app (.var 0) idTerm) idTerm []
  have hInt : IntVStep fig1N1' fig1N0' := by
    have hs : shift1 idTerm = idTerm := by decide
    refine .appValL (isVal_lam _) (.lam ?_)
    change VStep (.app (.app (.lam (.var 2)) (.app (.var 0) (.var 0))) idTerm)
      (.app (.lam (.app (.var 2) idTerm)) (.app (.var 0) (.var 0)))
    rw [<- hs]
    exact VStep.sigma1 (.var 2) (.app (.var 0) (.var 0)) idTerm
  exact And.intro (.head hN_N0 (.single hN0_N0'))
    (And.intro (.head hN_N1 (.single hN1_N1'))
      (And.intro (by decide)
        (And.intro fig1N0'_head_nf (And.intro fig1N1'_head_nf hInt))))

/-- First Section 3 head-`sigma` order counterexample: `M = x ((lam y. z') (z I)) Delta`. -/
def sec3M1 : Term :=
  .app (.app (.var 0) (.app (.lam (.var 3)) (.app (.var 1) idTerm))) omegaTerm

/-- Midpoint of `sec3M1` after `HeadSigma3Step`. -/
def sec3Mid1 : Term :=
  .app (.app (.lam (.app (.var 1) (.var 3))) (.app (.var 1) idTerm)) omegaTerm

/-- Target of `sec3M1` (`HeadSigma3Step` followed by `HeadSigma1Step`). -/
def sec3N1 : Term :=
  .app (.lam (.app (.app (.var 1) (.var 3)) omegaTerm)) (.app (.var 1) idTerm)

/-- Second Section 3 head-`sigma` order counterexample: `M = x ((lam y. z') (z I) Delta)`. -/
def sec3M2 : Term :=
  .app (.var 0) (.app (.app (.lam (.var 3)) (.app (.var 1) idTerm)) omegaTerm)

/-- Midpoint of `sec3M2` after `HeadSigma1Step`. -/
def sec3Mid2 : Term :=
  .app (.var 0) (.app (.lam (.app (.var 3) omegaTerm)) (.app (.var 1) idTerm))

/-- Target of `sec3M2` (`HeadSigma1Step` followed by `HeadSigma3Step`). -/
def sec3N2 : Term :=
  .app (.lam (.app (.var 1) (.app (.var 3) omegaTerm))) (.app (.var 1) idTerm)

/-- **Section 3 Incomparability Counterexamples:** Neither head `sigma_1` nor head `sigma_3` can
always precede the other in sequentialization (`HeadSigma3Step` creates a new `HeadSigma1Step` in
`sec3M1`, and `HeadSigma1Step` creates a new `HeadSigma3Step` in `sec3M2`). -/
theorem headSigma1_headSigma3_incomparable :
    (HeadSigma3Step sec3M1 sec3Mid1 /\ HeadSigma1Step sec3Mid1 sec3N1 /\
      Not (exists L, HeadSigma1Star sec3M1 L /\ HeadSigma3Star L sec3N1)) /\
    (HeadSigma1Step sec3M2 sec3Mid2 /\ HeadSigma3Step sec3Mid2 sec3N2 /\
      Not (exists L, HeadSigma3Star sec3M2 L /\ HeadSigma1Star L sec3N2)) := by
  have h1a : HeadSigma3Step sec3M1 sec3Mid1 := by
    have hs : shift1 (.var 0) = .var 1 := by decide
    refine And.intro ?_ ?_
    { change Sigma3Step (.app (.app (.var 0) (.app (.lam (.var 3)) (.app (.var 1) idTerm))) omegaTerm)
        (.app (.app (.lam (.app (.var 1) (.var 3))) (.app (.var 1) idTerm)) omegaTerm)
      rw [<- hs]
      exact .appL (.sigma3 (.var 0) (.var 3) (.app (.var 1) idTerm) (isVal_var 0)) }
    { change HeadSigmaStep (.app (.app (.var 0) (.app (.lam (.var 3)) (.app (.var 1) idTerm))) omegaTerm)
        (.app (.app (.lam (.app (.var 1) (.var 3))) (.app (.var 1) idTerm)) omegaTerm)
      rw [<- hs]
      exact .sigma3 (.var 0) (.var 3) (.app (.var 1) idTerm) (isVal_var 0) [omegaTerm] }
  have h1b : HeadSigma1Step sec3Mid1 sec3N1 := by
    have hs : shift1 omegaTerm = omegaTerm := by decide
    refine And.intro ?_ ?_
    { change Sigma1Step (.app (.app (.lam (.app (.var 1) (.var 3))) (.app (.var 1) idTerm)) omegaTerm)
        (.app (.lam (.app (.app (.var 1) (.var 3)) omegaTerm)) (.app (.var 1) idTerm))
      rw [<- hs]
      exact .sigma1 (.app (.var 1) (.var 3)) (.app (.var 1) idTerm) omegaTerm }
    { change HeadSigmaStep (.app (.app (.lam (.app (.var 1) (.var 3))) (.app (.var 1) idTerm)) omegaTerm)
        (.app (.lam (.app (.app (.var 1) (.var 3)) omegaTerm)) (.app (.var 1) idTerm))
      rw [<- hs]
      exact .sigma1 (.app (.var 1) (.var 3)) (.app (.var 1) idTerm) omegaTerm [] }
  have hno1 : Not (exists L, HeadSigma1Star sec3M1 L /\ HeadSigma3Star L sec3N1) := by
    intro hex
    cases hex with
    | intro L hL =>
      have hM1No : Not (exists X, HeadSigma1Step sec3M1 X) := by
        intro hx
        cases hx with
        | intro X hX =>
          cases hX.1 with
          | appL h1 =>
            cases h1 with
            | appL h2 => cases h2
            | appR h2 =>
              cases h2 with
              | appL h3 => cases h3 with | lam h4 => cases h4
              | appR h2' =>
                cases h2' with
                | appL h3 => cases h3
                | appR h3 => cases h3 with | lam h4 => cases h4
          | appR h1 =>
            cases h1 with
            | lam h2 =>
              cases h2 with
              | appL h3 => cases h3
              | appR h3 => cases h3
      have hEqL : sec3M1 = L := by
        cases Huet80AbstractRewritingCore.RedStar.cases_head hL.1 with
        | inl h => exact h
        | inr h =>
          cases h with
          | intro Y hY => exact False.elim (hM1No (Exists.intro Y hY.1))
      subst hEqL
      have hN1Step : forall X, HeadSigma3Step sec3M1 X -> X = sec3Mid1 := by
        intro X hX
        cases hX.1 with
        | appL h1 =>
          cases h1 with
          | sigma3 => rfl
          | appL h2 => cases h2
          | appR h2 =>
            cases h2 with
            | appL h3 => cases h3 with | lam h4 => cases h4
            | appR h2' =>
              cases h2' with
              | appL h3 => cases h3
              | appR h3 => cases h3 with | lam h4 => cases h4
        | appR h1 =>
          cases h1 with
          | lam h2 =>
            cases h2 with
            | appL h3 => cases h3
            | appR h3 => cases h3
      have hMid1No : Not (exists X, HeadSigma3Step sec3Mid1 X) := by
        intro hx
        cases hx with
        | intro X hX =>
          cases hX.1 with
          | appL h1 =>
            cases h1 with
            | appL h2 =>
              cases h2 with
              | lam h3 =>
                cases h3 with
                | appL h4 => cases h4
                | appR h4 => cases h4
            | appR h2 =>
              cases h2 with
              | appL h3 => cases h3
              | appR h3 => cases h3 with | lam h4 => cases h4
          | appR h1 =>
            cases h1 with
            | lam h2 =>
              cases h2 with
              | appL h3 => cases h3
              | appR h3 => cases h3
      have hCases : sec3N1 = sec3M1 \/ sec3N1 = sec3Mid1 := by
        cases Huet80AbstractRewritingCore.RedStar.cases_head hL.2 with
        | inl h => exact Or.inl h.symm
        | inr h =>
          cases h with
          | intro Y hY =>
            have hYeq := hN1Step Y hY.1
            subst hYeq
            cases Huet80AbstractRewritingCore.RedStar.cases_head hY.2 with
            | inl h2 => exact Or.inr h2.symm
            | inr h2 =>
              cases h2 with
              | intro Z hZ => exact False.elim (hMid1No (Exists.intro Z hZ.1))
      rcases hCases with h | h <;> exact absurd h (by decide)
  have h2a : HeadSigma1Step sec3M2 sec3Mid2 := by
    have hs : shift1 omegaTerm = omegaTerm := by decide
    refine And.intro ?_ ?_
    { change Sigma1Step (.app (.var 0) (.app (.app (.lam (.var 3)) (.app (.var 1) idTerm)) omegaTerm))
        (.app (.var 0) (.app (.lam (.app (.var 3) omegaTerm)) (.app (.var 1) idTerm)))
      rw [<- hs]
      exact .appR (.sigma1 (.var 3) (.app (.var 1) idTerm) omegaTerm) }
    { change HeadSigmaStep (.app (.var 0) (.app (.app (.lam (.var 3)) (.app (.var 1) idTerm)) omegaTerm))
        (.app (.var 0) (.app (.lam (.app (.var 3) omegaTerm)) (.app (.var 1) idTerm)))
      rw [<- hs]
      exact .right (isVal_var 0) [] (.sigma1 (.var 3) (.app (.var 1) idTerm) omegaTerm []) }
  have h2b : HeadSigma3Step sec3Mid2 sec3N2 := by
    have hs : shift1 (.var 0) = .var 1 := by decide
    refine And.intro ?_ ?_
    { change Sigma3Step (.app (.var 0) (.app (.lam (.app (.var 3) omegaTerm)) (.app (.var 1) idTerm)))
        (.app (.lam (.app (.var 1) (.app (.var 3) omegaTerm))) (.app (.var 1) idTerm))
      rw [<- hs]
      exact .sigma3 (.var 0) (.app (.var 3) omegaTerm) (.app (.var 1) idTerm) (isVal_var 0) }
    { change HeadSigmaStep (.app (.var 0) (.app (.lam (.app (.var 3) omegaTerm)) (.app (.var 1) idTerm)))
        (.app (.lam (.app (.var 1) (.app (.var 3) omegaTerm))) (.app (.var 1) idTerm))
      rw [<- hs]
      exact .sigma3 (.var 0) (.app (.var 3) omegaTerm) (.app (.var 1) idTerm) (isVal_var 0) [] }
  have hno2 : Not (exists L, HeadSigma3Star sec3M2 L /\ HeadSigma1Star L sec3N2) := by
    intro hex
    cases hex with
    | intro L hL =>
      have hM2No : Not (exists X, HeadSigma3Step sec3M2 X) := by
        intro hx
        cases hx with
        | intro X hX =>
          cases hX.1 with
          | appL h1 => cases h1
          | appR h1 =>
            cases h1 with
            | appL h2 =>
              cases h2 with
              | appL h3 => cases h3 with | lam h4 => cases h4
              | appR h3 =>
                cases h3 with
                | appL h4 => cases h4
                | appR h4 => cases h4 with | lam h5 => cases h5
            | appR h2 =>
              cases h2 with
              | lam h3 =>
                cases h3 with
                | appL h4 => cases h4
                | appR h4 => cases h4
      have hEqL : sec3M2 = L := by
        cases Huet80AbstractRewritingCore.RedStar.cases_head hL.1 with
        | inl h => exact h
        | inr h =>
          cases h with
          | intro Y hY => exact False.elim (hM2No (Exists.intro Y hY.1))
      subst hEqL
      have hM2Step1 : forall X, HeadSigma1Step sec3M2 X -> X = sec3Mid2 := by
        intro X hX
        cases hX.1 with
        | appL h1 => cases h1
        | appR h1 =>
          cases h1 with
          | sigma1 => rfl
          | appL h2 =>
            cases h2 with
            | appL h3 => cases h3 with | lam h4 => cases h4
            | appR h3 =>
              cases h3 with
              | appL h4 => cases h4
              | appR h4 => cases h4 with | lam h5 => cases h5
          | appR h2 =>
            cases h2 with
            | lam h3 =>
              cases h3 with
              | appL h4 => cases h4
              | appR h4 => cases h4
      have hMid2No : Not (exists X, HeadSigma1Step sec3Mid2 X) := by
        intro hx
        cases hx with
        | intro X hX =>
          cases hX.1 with
          | appL h1 => cases h1
          | appR h1 =>
            cases h1 with
            | appL h2 =>
              cases h2 with
              | lam h3 =>
                cases h3 with
                | appL h4 => cases h4
                | appR h4 =>
                  cases h4 with
                  | lam h5 =>
                    cases h5 with
                    | appL h6 => cases h6
                    | appR h6 => cases h6
            | appR h2 =>
              cases h2 with
              | appL h3 => cases h3
              | appR h3 => cases h3 with | lam h4 => cases h4
      have hCases : sec3N2 = sec3M2 \/ sec3N2 = sec3Mid2 := by
        cases Huet80AbstractRewritingCore.RedStar.cases_head hL.2 with
        | inl h => exact Or.inl h.symm
        | inr h =>
          cases h with
          | intro Y hY =>
            have hYeq := hM2Step1 Y hY.1
            subst hYeq
            cases Huet80AbstractRewritingCore.RedStar.cases_head hY.2 with
            | inl h2 => exact Or.inr h2.symm
            | inr h2 =>
              cases h2 with
              | intro Z hZ => exact False.elim (hMid2No (Exists.intro Z hZ.1))
      rcases hCases with h | h <;> exact absurd h (by decide)
  exact And.intro (And.intro h1a (And.intro h1b hno1)) (And.intro h2a (And.intro h2b hno2))

/-- **Lemma 3.9(3) Guard Necessity:** `IntParV (.var 0) (.var 0)` and
`ParV (.app idTerm omegaTerm) omegaTerm` hold, yet `Not (IntParV (.app (.var 0) (.app idTerm omegaTerm))
(.app (.var 0) omegaTerm))` because `.var 0` is a value. -/
theorem lem39_3_val_guard_essential :
    IntParV (.var 0) (.var 0) /\
    ParV (.app idTerm omegaTerm) omegaTerm /\
    Not (IntParV (.app (.var 0) (.app idTerm omegaTerm)) (.app (.var 0) omegaTerm)) := by
  refine And.intro (.var 0) (And.intro ?_ ?_)
  { have hEq : subst0 omegaTerm (.var 0) = omegaTerm := rfl
    rw [<- hEq]
    exact .betaV (isVal_lam _) (.var 0) (parV_refl omegaTerm) }
  { intro h
    cases h with
    | appVal _ _ hR => cases hR
    | appNonVal hL _ _ => exact hL (isVal_var 0) }

/-- Section 6 non-diamond witness for `ParV`: `((lam 1) ((lam (2 2)) (3 3))) 4`. -/
def parVDiamondM : Term :=
  .app (.app (.lam (.var 1)) (.app (.lam (.app (.var 2) (.var 2))) (.app (.var 3) (.var 3))))
    (.var 4)

/-- Left `sigma_1`-reduct of `parVDiamondM`. -/
def parVDiamondM1 : Term :=
  .app (.lam (.app (.var 1) (.var 5)))
    (.app (.lam (.app (.var 2) (.var 2))) (.app (.var 3) (.var 3)))

/-- Right `sigma_3`-reduct of `parVDiamondM`. -/
def parVDiamondM2 : Term :=
  .app (.app (.lam (.app (.lam (.var 2)) (.app (.var 2) (.var 2)))) (.app (.var 3) (.var 3)))
    (.var 4)

/-- Unique proper `ParV`-reduct of `parVDiamondM1`. -/
def parVDiamondQ : Term :=
  .app (.lam (.app (.lam (.app (.var 2) (.var 6))) (.app (.var 2) (.var 2))))
    (.app (.var 3) (.var 3))

/-- Unique proper `ParV`-reduct of `parVDiamondM2`. -/
def parVDiamondP : Term :=
  .app (.lam (.app (.app (.lam (.var 2)) (.app (.var 2) (.var 2))) (.var 5)))
    (.app (.var 3) (.var 3))

/-- **Section 6 Counterexample (Failure of Diamond for `ParV`):** `ParV` does not enjoy the
one-step diamond property. -/
theorem parV_not_diamond : Not (Huet80AbstractRewritingCore.Diamond ParV) := by
  intro hdiam
  have h1 : ParV parVDiamondM parVDiamondM1 := by
    have hs : shift1 (.var 4) = .var 5 := by decide
    change ParV (.app (.app (.lam (.var 1))
        (.app (.lam (.app (.var 2) (.var 2))) (.app (.var 3) (.var 3)))) (.var 4))
      (.app (.lam (.app (.var 1) (.var 5)))
        (.app (.lam (.app (.var 2) (.var 2))) (.app (.var 3) (.var 3))))
    rw [<- hs]
    exact .sigma1 (.var 1)
      (.app (.lam (.app (.var 2) (.var 2))) (.app (.var 3) (.var 3))) (.var 4)
  have h2 : ParV parVDiamondM parVDiamondM2 := by
    have hs : shift1 (.lam (.var 1)) = .lam (.var 2) := by decide
    have hs3 : ParV (.app (.lam (.var 1))
        (.app (.lam (.app (.var 2) (.var 2))) (.app (.var 3) (.var 3))))
        (.app (.lam (.app (.lam (.var 2)) (.app (.var 2) (.var 2)))) (.app (.var 3) (.var 3))) := by
      change ParV (.app (.lam (.var 1)) (.app (.lam (.app (.var 2) (.var 2))) (.app (.var 3) (.var 3))))
        (.app (.lam (.app (.lam (.var 2)) (.app (.var 2) (.var 2)))) (.app (.var 3) (.var 3)))
      rw [<- hs]
      exact .sigma3 (isVal_lam _) (parV_refl _) (parV_refl _) (parV_refl _)
    exact .app hs3 (.var 4)
  cases hdiam parVDiamondM parVDiamondM1 parVDiamondM2 h1 h2 with
  | intro W hW =>
    have hM1 : forall X, ParV parVDiamondM1 X -> X = parVDiamondM1 \/ X = parVDiamondQ := by
      intro X hX
      cases hX with
      | betaV hV _ _ => exact False.elim hV
      | app hL hR =>
        cases hL with
        | lam hL0 =>
          cases hL0 with
          | app hL1 hL2 =>
            cases hL1; cases hL2
            cases hR with
            | betaV hV _ _ => exact False.elim hV
            | app hRL hRR =>
              cases hRL with
              | lam hRL0 =>
                cases hRL0 with
                | app h1 h2 =>
                  cases h1; cases h2
                  cases hRR with
                  | app h3 h4 => cases h3; cases h4; exact Or.inl rfl
      | sigma3 hV hL hM0 hN0 =>
        cases hL with
        | lam hL0 =>
          cases hL0 with
          | app h1 h2 =>
            cases h1; cases h2
            cases hM0 with
            | app h3 h4 =>
              cases h3; cases h4
              cases hN0 with
              | app h5 h6 => cases h5; cases h6; exact Or.inr rfl
    have hM2 : forall X, ParV parVDiamondM2 X -> X = parVDiamondM2 \/ X = parVDiamondP := by
      intro X hX
      cases hX with
      | app hL hR =>
        cases hR
        cases hL with
        | betaV hV _ _ => exact False.elim hV
        | app hLL hLR =>
          cases hLL with
          | lam hLL0 =>
            cases hLL0 with
            | betaV hV _ _ => exact False.elim hV
            | app h1 h2 =>
              cases h1 with
              | lam h1' =>
                cases h1'
                cases h2 with
                | app h3 h4 =>
                  cases h3; cases h4
                  cases hLR with
                  | app h5 h6 => cases h5; cases h6; exact Or.inl rfl
      | sigma1 hA hB hC =>
        cases hA with
        | betaV hV _ _ => exact False.elim hV
        | app h1 h2 =>
          cases h1 with
          | lam h1' =>
            cases h1'
            cases h2 with
            | app h3 h4 =>
              cases h3; cases h4
              cases hB with
              | app h5 h6 => cases h5; cases h6; cases hC; exact Or.inr (by decide)
    rcases hM1 W hW.1 with hW1 | hW1 <;> rcases hM2 W hW.2 with hW2 | hW2 <;>
      exact absurd (hW1.symm.trans hW2) (by decide)

end PNP.GuerrieriPR17ParallelSequentializationCore
