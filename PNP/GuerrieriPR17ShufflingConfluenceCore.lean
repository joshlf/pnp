/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Plotkin75CBVLambdaCore
import PNP.Huet80AbstractRewritingCore

/-!
# Shuffling Calculus `lambda_v^sigma`: Syntax, Termination, and Confluence (`Prop 2.8`)

This module formalizes Section 2 of Giulio Guerrieri, Luca Paolini, and Simona Ronchi Della Rocca,
*"Standardization and Conservativity of a Refined Call-by-Value Lambda-Calculus"* (*LMCS* 13(4:29),
2017, `doi:10.23638/LMCS-13(4:29)2017`; `arXiv:1611.07255`):

1. **Abstract Rewriting Bridges & Hindley-Rosen Lemma (`Section 1`):**
   - Exact equivalence between `Plotkin75CBVLambdaCore.ReflTrans` / `EquivClos` and
     `Huet80AbstractRewritingCore.RedStar` / `Conv`.
   - Self-contained abstract Hindley-Rosen theorem (`hindley_rosen_confluent`): if `R1` and `R2` are
     confluent and `RedStar R1` commutes with `RedStar R2`, then `fun x y => R1 x y \/ R2 x y` is
     confluent.
2. **Shuffling Reduction Rules `sigma_1`, `sigma_3`, `sigma`, and `v` (`Section 2`, `Defs 2.4-2.6`):**
   - De Bruijn `shift1` root rules `Sigma1Root`, `Sigma3Root`, `SigmaRoot`, and `VRoot`, together
     with contextual closures `Sigma1Step`, `Sigma3Step`, `SigmaStep`, and `VStep`.
   - Equivalence of `SigmaRoot` with the single evaluation-frame rule (`Remark 2.5`), value
     closure/anti-closure (`Remark 2.7`), and renaming/value-substitution stability.
3. **Self-Contained Confluence Proofs (`Section 3`, `Proposition 2.8`):**
   - Strong normalization of `SigmaStep` via the pure-`Nat` potential
     `phiSigma t = lamCount t * appCount t - appDepthSum 0 t` (`sigma_noetherian`).
   - Exhaustive local confluence `sigma_wcr` plus Newman's Lemma (`huet80_newman_lemma`) yielding
     `sigma_confluent`.
   - One-step commutation `parBetaV_sigma_commute` plus Hindley-Rosen yielding `vStep_confluent`,
     `vStep_churchRosser`, and unique normal forms (`vStep_unique_nf`).
4. **Example and Counterexamples (`Section 4`, `Example 2.9` and Errata Witnesses):**
   - Premature `beta_v`-normal forms `M_ex29`, `N_ex29` (`Example 2.9`) that are non-`beta_v`-convertible
     yet `v`-convertible and non-`v`-normalizable.
   - Refutation of Huet's asymmetric strong confluence for `SigmaStep` (`not_strongConf_sigmaStep`)
     and non-local-confluence of unrestricted `sigma_3` (`unrestricted_sigma3_not_wcr`).
-/

set_option autoImplicit false

namespace PNP.GuerrieriPR17ShufflingConfluenceCore

open PNP.Plotkin75CBVLambdaCore

/-! ## Section 1: Abstract Rewriting Bridges and Hindley-Rosen Lemma -/

/-- A `Plotkin75CBVLambdaCore.ReflTrans R` chain converts to `Huet80AbstractRewritingCore.RedStar R`. -/
theorem reflTrans_to_hRedStar {A : Type} {R : A -> A -> Prop} {x y : A}
    (h : ReflTrans R x y) : Huet80AbstractRewritingCore.RedStar R x y := by
  induction h with
  | refl => exact .refl _
  | head hxy _ ih => exact Huet80AbstractRewritingCore.RedStar.head hxy ih

/-- A `Huet80AbstractRewritingCore.RedStar R` chain converts to `Plotkin75CBVLambdaCore.ReflTrans R`. -/
theorem hRedStar_to_reflTrans {A : Type} {R : A -> A -> Prop} {x y : A}
    (h : Huet80AbstractRewritingCore.RedStar R x y) : ReflTrans R x y := by
  induction h with
  | refl => exact .refl _
  | tail _ hyz ih => exact ih.tail hyz

/-- `ReflTrans R x y` holds if and only if `Huet80AbstractRewritingCore.RedStar R x y`. -/
theorem reflTrans_iff_hRedStar {A : Type} {R : A -> A -> Prop} {x y : A} :
    ReflTrans R x y <-> Huet80AbstractRewritingCore.RedStar R x y :=
  Iff.intro reflTrans_to_hRedStar hRedStar_to_reflTrans

/-- `Plotkin75CBVLambdaCore.EquivClos R` embeds into `Huet80AbstractRewritingCore.Conv R`. -/
theorem equivClos_to_hConv {A : Type} {R : A -> A -> Prop} {x y : A}
    (h : EquivClos R x y) : Huet80AbstractRewritingCore.Conv R x y := by
  induction h with
  | step hxy => exact Huet80AbstractRewritingCore.Conv.of_red hxy
  | refl => exact Huet80AbstractRewritingCore.Conv.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `Huet80AbstractRewritingCore.Conv R` embeds into `Plotkin75CBVLambdaCore.EquivClos R`. -/
theorem hConv_to_equivClos {A : Type} {R : A -> A -> Prop} {x y : A}
    (h : Huet80AbstractRewritingCore.Conv R x y) : EquivClos R x y := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    rcases hstep with hfwd | hbwd
    { exact .trans ih (.step hfwd) }
    { exact .trans ih (.symm (.step hbwd)) }

/-- `EquivClos R x y` holds if and only if `Huet80AbstractRewritingCore.Conv R x y`. -/
theorem equivClos_iff_hConv {A : Type} {R : A -> A -> Prop} {x y : A} :
    EquivClos R x y <-> Huet80AbstractRewritingCore.Conv R x y :=
  Iff.intro equivClos_to_hConv hConv_to_equivClos

/-- Transfer `Plotkin75CBVLambdaCore.Diamond R` to `Huet80AbstractRewritingCore.Confluent R`. -/
theorem hConfluent_of_plotkin_diamond {A : Type} {R : A -> A -> Prop}
    (hd : Diamond R) : Huet80AbstractRewritingCore.Confluent R :=
  Huet80AbstractRewritingCore.diamond_implies_confluent hd

/-- Transfer `Huet80AbstractRewritingCore.Confluent R` to `Plotkin75CBVLambdaCore.Confluent R`. -/
theorem plotkin_confluent_of_hConfluent {A : Type} {R : A -> A -> Prop}
    (hc : Huet80AbstractRewritingCore.Confluent R) : Confluent R := by
  intro a b c hab hac
  cases hc a b c (reflTrans_to_hRedStar hab) (reflTrans_to_hRedStar hac) with
  | intro d hd =>
    cases hd with
    | intro hbd hcd =>
      exact Exists.intro d (And.intro (hRedStar_to_reflTrans hbd) (hRedStar_to_reflTrans hcd))

/-- Abstract Hindley-Rosen Lemma: if `R1` and `R2` are confluent and their multi-step closures
commute (`RedStar R1 x y -> RedStar R2 x z -> exists w, RedStar R2 y w /\ RedStar R1 z w`), then
the union `fun x y => R1 x y \/ R2 x y` is confluent. -/
theorem hindley_rosen_confluent {A : Type} (R1 R2 : Huet80AbstractRewritingCore.ARS A)
    (h1 : Huet80AbstractRewritingCore.Confluent R1)
    (h2 : Huet80AbstractRewritingCore.Confluent R2)
    (hcomm : forall x y z,
      Huet80AbstractRewritingCore.RedStar R1 x y ->
      Huet80AbstractRewritingCore.RedStar R2 x z ->
      exists w,
        Huet80AbstractRewritingCore.RedStar R2 y w /\
        Huet80AbstractRewritingCore.RedStar R1 z w) :
    Huet80AbstractRewritingCore.Confluent (fun x y => R1 x y \/ R2 x y) := by
  let S : Huet80AbstractRewritingCore.ARS A := fun x z =>
    exists y,
      Huet80AbstractRewritingCore.RedStar R1 x y /\
      Huet80AbstractRewritingCore.RedStar R2 y z
  have hUnion : forall x y, (R1 x y \/ R2 x y) -> S x y := by
    intro x y hxy
    rcases hxy with hxy1 | hxy2
    { exact Exists.intro y (And.intro (.single hxy1) (.refl y)) }
    { exact Exists.intro x (And.intro (.refl x) (.single hxy2)) }
  have hSand : forall x y,
      S x y -> Huet80AbstractRewritingCore.RedStar (fun a b => R1 a b \/ R2 a b) x y := by
    intro x y hxy
    cases hxy with
    | intro z hz =>
      cases hz with
      | intro hxz1 hzy2 =>
        have h1u : Huet80AbstractRewritingCore.RedStar (fun a b => R1 a b \/ R2 a b) x z :=
          Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hr => Or.inl hr) hxz1
        have h2u : Huet80AbstractRewritingCore.RedStar (fun a b => R1 a b \/ R2 a b) z y :=
          Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hr => Or.inr hr) hzy2
        exact h1u.trans h2u
  have hDiamS : Huet80AbstractRewritingCore.Diamond S := by
    intro x z1 z2 hz1 hz2
    cases hz1 with
    | intro y1 hy1 =>
      cases hy1 with
      | intro hxy1 hy1z1 =>
        cases hz2 with
        | intro y2 hy2 =>
          cases hy2 with
          | intro hxy2 hy2z2 =>
            cases h1 x y1 y2 hxy1 hxy2 with
            | intro w hw =>
              cases hw with
              | intro hy1w hy2w =>
                cases hcomm y1 w z1 hy1w hy1z1 with
                | intro u1 hu1 =>
                  cases hu1 with
                  | intro hwu1 hz1u1 =>
                    cases hcomm y2 w z2 hy2w hy2z2 with
                    | intro u2 hu2 =>
                      cases hu2 with
                      | intro hwu2 hz2u2 =>
                        cases h2 w u1 u2 hwu1 hwu2 with
                        | intro v hv =>
                          cases hv with
                          | intro hu1v hu2v =>
                            exact Exists.intro v
                              (And.intro
                                (Exists.intro u1 (And.intro hz1u1 hu1v))
                                (Exists.intro u2 (And.intro hz2u2 hu2v)))
  exact Huet80AbstractRewritingCore.diamond_of_sandwich hUnion hSand hDiamS

/-- Lift a one-step commutation `R1 x y -> R2 x z -> exists w, RedStar R2 y w /\ R1 z w` to
multi-step commutation between `RedStar R1` and `RedStar R2`. -/
theorem multi_commute_of_step {A : Type} (R1 R2 : Huet80AbstractRewritingCore.ARS A)
    (hstep : forall x y z,
      R1 x y -> R2 x z ->
      exists w, Huet80AbstractRewritingCore.RedStar R2 y w /\ R1 z w) :
    forall x y z,
      Huet80AbstractRewritingCore.RedStar R1 x y ->
      Huet80AbstractRewritingCore.RedStar R2 x z ->
      exists w,
        Huet80AbstractRewritingCore.RedStar R2 y w /\
        Huet80AbstractRewritingCore.RedStar R1 z w := by
  have hstrip : forall x y z,
      R1 x y ->
      Huet80AbstractRewritingCore.RedStar R2 x z ->
      exists w, Huet80AbstractRewritingCore.RedStar R2 y w /\ R1 z w := by
    intro x y z hxy hxz
    induction hxz generalizing y with
    | refl => exact Exists.intro y (And.intro (.refl y) hxy)
    | tail _ hstep2 ih =>
      cases ih _ hxy with
      | intro u hu =>
        cases hu with
        | intro hyu hau =>
          cases hstep _ u _ hau hstep2 with
          | intro w hw =>
            cases hw with
            | intro huw hzw =>
              exact Exists.intro w (And.intro (hyu.trans huw) hzw)
  intro x y z hxy hxz
  induction hxy generalizing z with
  | refl => exact Exists.intro z (And.intro hxz (.refl z))
  | tail _ hstep1 ih =>
    cases ih _ hxz with
    | intro u hu =>
      cases hu with
      | intro hbu hzu =>
        cases hstrip _ _ u hstep1 hbu with
        | intro w hw =>
          cases hw with
          | intro hyw huw =>
            exact Exists.intro w (And.intro hyw (.tail hzu huw))

/-! ## Section 2: Substitution Helpers and Shuffling Reduction Rules (`Defs 2.4-2.6`) -/

/-- Renaming with `liftRen rho` distributes over `shift1`. -/
theorem ren_liftRen_shift1 (rho : Nat -> Nat) (t : Term) :
    ren (liftRen rho) (shift1 t) = shift1 (ren rho t) := by
  simp only [shift1, ren_comp]
  apply ren_ext
  intro n
  rfl

/-- Substitution with `liftSubst sig` distributes over `shift1`. -/
theorem subst_liftSubst_shift1 (sig : Nat -> Term) (t : Term) :
    subst (liftSubst sig) (shift1 t) = shift1 (subst sig t) := by
  simp only [shift1, subst_ren, ren_subst]
  apply subst_ext
  intro n
  rfl

/-- Root `sigma_1`-contraction (`Def 2.4`): `(lam M) N L ->_sigma1 (lam (M (shift1 L))) N`.
Because `shift1 L = ren Nat.succ L`, the bound variable at index 0 inside `lam` does not occur
free in `shift1 L`, eliminating alpha-renaming side conditions. -/
inductive Sigma1Root : Term -> Term -> Prop where
  | mk (M N L : Term) :
      Sigma1Root (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)

/-- Root `sigma_3`-contraction (`Def 2.4`): `V ((lam L) N) ->_sigma3 (lam ((shift1 V) L)) N`
whenever `IsVal V`. -/
inductive Sigma3Root : Term -> Term -> Prop where
  | mk (V L N : Term) (hV : IsVal V) :
      Sigma3Root (.app V (.app (.lam L) N)) (.app (.lam (.app (shift1 V) L)) N)

/-- Combined root `sigma`-contraction `SigmaRoot := Sigma1Root \/ Sigma3Root`. -/
def SigmaRoot (M N : Term) : Prop :=
  Sigma1Root M N \/ Sigma3Root M N

/-- Root `v`-contraction `VRoot := BetaVRoot \/ SigmaRoot` (`Def 2.4`). -/
inductive VRoot : Term -> Term -> Prop where
  | betaV (M V : Term) (hV : IsVal V) : VRoot (.app (.lam M) V) (subst0 V M)
  | sigma1 (M N L : Term) :
      VRoot (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)
  | sigma3 (V L N : Term) (hV : IsVal V) :
      VRoot (.app V (.app (.lam L) N)) (.app (.lam (.app (shift1 V) L)) N)

/-- Single-level evaluation-frame context `EvalFrame` used in `Remark 2.5`: either `_ L` or `V _`
with `IsVal V`. -/
inductive EvalFrame : Type where
  | appL (L : Term) : EvalFrame
  | appR (V : Term) (hV : IsVal V) : EvalFrame

/-- Plug a term into a single `EvalFrame`. -/
def EvalFrame.plug : EvalFrame -> Term -> Term
  | .appL L, t => .app t L
  | .appR V _, t => .app V t

/-- Shift free variables of a single `EvalFrame` by `+1`. -/
def EvalFrame.shift : EvalFrame -> EvalFrame
  | .appL L => .appL (Plotkin75CBVLambdaCore.shift1 L)
  | .appR V hV => .appR (Plotkin75CBVLambdaCore.shift1 V) (hV.ren Nat.succ)

/-- **Remark 2.5:** `SigmaRoot` is equivalent to `E[(lam M) N] -> (lam E'[M]) N` for an
`EvalFrame` `E` (`E'` being `E` shifted under the binder). -/
theorem sigmaRoot_iff_evalFrame (A B : Term) :
    SigmaRoot A B <->
      exists (E : EvalFrame) (M N : Term),
        A = E.plug (.app (.lam M) N) /\ B = .app (.lam (E.shift.plug M)) N := by
  constructor
  { intro h
    rcases h with h1 | h3
    { cases h1 with
      | mk M N L =>
        exact Exists.intro (.appL L) (Exists.intro M (Exists.intro N (And.intro rfl rfl))) }
    { cases h3 with
      | mk V L N hV =>
        exact Exists.intro (.appR V hV) (Exists.intro L (Exists.intro N (And.intro rfl rfl))) } }
  { intro h
    cases h with
    | intro E h1 =>
      cases h1 with
      | intro M h2 =>
        cases h2 with
        | intro N h3 =>
          cases h3 with
          | intro hA hB =>
            subst hA
            subst hB
            cases E with
            | appL L => exact Or.inl (Sigma1Root.mk M N L)
            | appR V hV => exact Or.inr (Sigma3Root.mk V M N hV) }

/-- Contextual closure of `Sigma1Root`: one-step `sigma_1`-reduction `M ->_sigma1 N`. -/
inductive Sigma1Step : Term -> Term -> Prop where
  | sigma1 (M N L : Term) :
      Sigma1Step (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)
  | lam {M M' : Term} : Sigma1Step M M' -> Sigma1Step (.lam M) (.lam M')
  | appL {M M' N : Term} : Sigma1Step M M' -> Sigma1Step (.app M N) (.app M' N)
  | appR {M N N' : Term} : Sigma1Step N N' -> Sigma1Step (.app M N) (.app M N')

/-- Contextual closure of `Sigma3Root`: one-step `sigma_3`-reduction `M ->_sigma3 N`. -/
inductive Sigma3Step : Term -> Term -> Prop where
  | sigma3 (V L N : Term) (hV : IsVal V) :
      Sigma3Step (.app V (.app (.lam L) N)) (.app (.lam (.app (shift1 V) L)) N)
  | lam {M M' : Term} : Sigma3Step M M' -> Sigma3Step (.lam M) (.lam M')
  | appL {M M' N : Term} : Sigma3Step M M' -> Sigma3Step (.app M N) (.app M' N)
  | appR {M N N' : Term} : Sigma3Step N N' -> Sigma3Step (.app M N) (.app M N')

/-- Contextual closure of `SigmaRoot`: one-step `sigma`-reduction `M ->_sigma N` (`Def 2.6`). -/
inductive SigmaStep : Term -> Term -> Prop where
  | sigma1 (M N L : Term) :
      SigmaStep (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)
  | sigma3 (V L N : Term) (hV : IsVal V) :
      SigmaStep (.app V (.app (.lam L) N)) (.app (.lam (.app (shift1 V) L)) N)
  | lam {M M' : Term} : SigmaStep M M' -> SigmaStep (.lam M) (.lam M')
  | appL {M M' N : Term} : SigmaStep M M' -> SigmaStep (.app M N) (.app M' N)
  | appR {M N N' : Term} : SigmaStep N N' -> SigmaStep (.app M N) (.app M N')

/-- Contextual closure of `VRoot`: one-step `v`-reduction `M ->_v N` (`Def 2.6`). -/
inductive VStep : Term -> Term -> Prop where
  | betaV (M V : Term) (hV : IsVal V) : VStep (.app (.lam M) V) (subst0 V M)
  | sigma1 (M N L : Term) :
      VStep (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)
  | sigma3 (V L N : Term) (hV : IsVal V) :
      VStep (.app V (.app (.lam L) N)) (.app (.lam (.app (shift1 V) L)) N)
  | lam {M M' : Term} : VStep M M' -> VStep (.lam M) (.lam M')
  | appL {M M' N : Term} : VStep M M' -> VStep (.app M N) (.app M' N)
  | appR {M N N' : Term} : VStep N N' -> VStep (.app M N) (.app M N')

/-- Multi-step `sigma`-reduction `->_sigma*`. -/
abbrev SigmaStar : Term -> Term -> Prop := Huet80AbstractRewritingCore.RedStar SigmaStep

/-- Multi-step `v`-reduction `->_v*`. -/
abbrev VStar : Term -> Term -> Prop := Huet80AbstractRewritingCore.RedStar VStep

/-- Conversion `=_v` generated by `VStep`. -/
abbrev VConv : Term -> Term -> Prop := Huet80AbstractRewritingCore.Conv VStep

/-- `Sigma1Step` embeds into `SigmaStep`. -/
theorem Sigma1Step.toSigmaStep {M N : Term} (h : Sigma1Step M N) : SigmaStep M N := by
  induction h with
  | sigma1 M N L => exact .sigma1 M N L
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

/-- `Sigma3Step` embeds into `SigmaStep`. -/
theorem Sigma3Step.toSigmaStep {M N : Term} (h : Sigma3Step M N) : SigmaStep M N := by
  induction h with
  | sigma3 V L N hV => exact .sigma3 V L N hV
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

/-- `SigmaStep` is equivalent to `Sigma1Step \/ Sigma3Step` (`Def 2.6`). -/
theorem sigmaStep_iff_union {M N : Term} :
    SigmaStep M N <-> Sigma1Step M N \/ Sigma3Step M N := by
  constructor
  { intro h
    induction h with
    | sigma1 M N L => exact Or.inl (.sigma1 M N L)
    | sigma3 V L N hV => exact Or.inr (.sigma3 V L N hV)
    | lam _ ih =>
      rcases ih with h1 | h3
      { exact Or.inl (.lam h1) }
      { exact Or.inr (.lam h3) }
    | appL _ ih =>
      rcases ih with h1 | h3
      { exact Or.inl (.appL h1) }
      { exact Or.inr (.appL h3) }
    | appR _ ih =>
      rcases ih with h1 | h3
      { exact Or.inl (.appR h1) }
      { exact Or.inr (.appR h3) } }
  { intro h
    rcases h with h1 | h3
    { exact h1.toSigmaStep }
    { exact h3.toSigmaStep } }

/-- Every `BetaVStep` is a `VStep`. -/
theorem BetaVStep.toVStep {M N : Term} (h : BetaVStep M N) : VStep M N := by
  induction h with
  | betaV M V hV => exact .betaV M V hV
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

/-- Every `BetaVStar` embeds into `VStar`. -/
theorem BetaVStar.toVStar {M N : Term} (h : BetaVStar M N) : VStar M N :=
  reflTrans_to_hRedStar (h.mono (fun _ _ => BetaVStep.toVStep))

/-- Every `SigmaStep` is a `VStep`. -/
theorem SigmaStep.toVStep {M N : Term} (h : SigmaStep M N) : VStep M N := by
  induction h with
  | sigma1 M N L => exact .sigma1 M N L
  | sigma3 V L N hV => exact .sigma3 V L N hV
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

/-- Every `SigmaStar` embeds into `VStar`. -/
theorem SigmaStar.toVStar {M N : Term} (h : SigmaStar M N) : VStar M N :=
  Huet80AbstractRewritingCore.RedStar.mono (fun _ _ => SigmaStep.toVStep) h

/-- `VStep` is equivalent to `BetaVStep \/ SigmaStep` (`Def 2.6`). -/
theorem vStep_iff_union {M N : Term} :
    VStep M N <-> BetaVStep M N \/ SigmaStep M N := by
  constructor
  { intro h
    induction h with
    | betaV M V hV => exact Or.inl (.betaV M V hV)
    | sigma1 M N L => exact Or.inr (.sigma1 M N L)
    | sigma3 V L N hV => exact Or.inr (.sigma3 V L N hV)
    | lam _ ih =>
      rcases ih with hb | hs
      { exact Or.inl (.lam hb) }
      { exact Or.inr (.lam hs) }
    | appL _ ih =>
      rcases ih with hb | hs
      { exact Or.inl (.appL hb) }
      { exact Or.inr (.appL hs) }
    | appR _ ih =>
      rcases ih with hb | hs
      { exact Or.inl (.appR hb) }
      { exact Or.inr (.appR hs) } }
  { intro h
    rcases h with hb | hs
    { exact BetaVStep.toVStep hb }
    { exact hs.toVStep } }

/-- Congruence of `SigmaStar` under `lam`. -/
theorem SigmaStar.lam {M M' : Term} (h : SigmaStar M M') : SigmaStar (.lam M) (.lam M') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.lam hstep)

/-- Congruence of `SigmaStar` in the left argument of `app`. -/
theorem SigmaStar.appL {M M' N : Term} (h : SigmaStar M M') : SigmaStar (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.appL hstep)

/-- Congruence of `SigmaStar` in the right argument of `app`. -/
theorem SigmaStar.appR {M N N' : Term} (h : SigmaStar N N') : SigmaStar (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.appR hstep)

/-- Congruence of `SigmaStar` in both arguments of `app`. -/
theorem SigmaStar.app {M M' N N' : Term} (hM : SigmaStar M M') (hN : SigmaStar N N') :
    SigmaStar (.app M N) (.app M' N') :=
  hM.appL.trans hN.appR

/-- Congruence of `VStar` under `lam`. -/
theorem VStar.lam {M M' : Term} (h : VStar M M') : VStar (.lam M) (.lam M') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.lam hstep)

/-- Congruence of `VStar` in the left argument of `app`. -/
theorem VStar.appL {M M' N : Term} (h : VStar M M') : VStar (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.appL hstep)

/-- Congruence of `VStar` in the right argument of `app`. -/
theorem VStar.appR {M N N' : Term} (h : VStar N N') : VStar (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (.appR hstep)

/-- Congruence of `VStar` in both arguments of `app`. -/
theorem VStar.app {M M' N N' : Term} (hM : VStar M M') (hN : VStar N N') :
    VStar (.app M N) (.app M' N') :=
  hM.appL.trans hN.appR

/-- **Remark 2.7 (Value Preservation):** `VStep` preserves `IsVal`. -/
theorem VStep.preserves_isVal {M N : Term} (h : VStep M N) (hM : IsVal M) : IsVal N := by
  cases h with
  | betaV _ _ _ => exact False.elim hM
  | sigma1 _ _ _ => exact False.elim hM
  | sigma3 _ _ _ _ => exact False.elim hM
  | lam _ => trivial
  | appL _ => exact False.elim hM
  | appR _ => exact False.elim hM

/-- Multi-step `VStar` preserves `IsVal`. -/
theorem VStar.preserves_isVal {M N : Term} (h : VStar M N) (hM : IsVal M) : IsVal N := by
  induction h with
  | refl => exact hM
  | tail _ hstep ih => exact hstep.preserves_isVal ih

/-- **Remark 2.7:** `SigmaStep` preserves `IsVal`. -/
theorem SigmaStep.preserves_isVal {M N : Term} (h : SigmaStep M N) (hM : IsVal M) : IsVal N :=
  h.toVStep.preserves_isVal hM

/-- Inversion of `SigmaStep M (.lam B)`: `M = .lam A` with `SigmaStep A B`. -/
theorem SigmaStep.lam_target_inv {M B : Term} (h : SigmaStep M (.lam B)) :
    exists A, M = .lam A /\ SigmaStep A B := by
  cases h with
  | lam hA => exact Exists.intro _ (And.intro rfl hA)

/-- Inversion of `SigmaStep M (.var n)`: impossible. -/
theorem SigmaStep.not_var_target {M : Term} {n : Nat} (h : SigmaStep M (.var n)) : False := by
  cases h

/-- **Remark 2.7 (Value Expansion):** If `SigmaStep M V` and `IsVal V`, then `IsVal M`. -/
theorem sigmaStep_anti_isVal {M V : Term} (h : SigmaStep M V) (hV : IsVal V) : IsVal M := by
  cases V with
  | var n => exact False.elim (SigmaStep.not_var_target h)
  | lam B =>
    cases SigmaStep.lam_target_inv h with
    | intro A hA =>
      rw [hA.1]
      trivial
  | app _ _ => exact False.elim hV

/-- Multi-step `SigmaStar` reflects `IsVal`. -/
theorem sigmaStar_anti_isVal {M V : Term} (h : SigmaStar M V) (hV : IsVal V) : IsVal M := by
  induction h with
  | refl => exact hV
  | tail _ hstep ih => exact ih (sigmaStep_anti_isVal hstep hV)

/-- `SigmaStep` is stable under variable renaming `ren`. -/
theorem SigmaStep.ren {M N : Term} (h : SigmaStep M N) (rho : Nat -> Nat) :
    SigmaStep (Plotkin75CBVLambdaCore.ren rho M) (Plotkin75CBVLambdaCore.ren rho N) := by
  induction h generalizing rho with
  | sigma1 M N L =>
    simp only [Plotkin75CBVLambdaCore.ren]
    rw [ren_liftRen_shift1 rho L]
    exact .sigma1 _ _ _
  | sigma3 V L N hV =>
    simp only [Plotkin75CBVLambdaCore.ren]
    rw [ren_liftRen_shift1 rho V]
    exact .sigma3 _ _ _ (hV.ren rho)
  | lam _ ih => exact .lam (ih (liftRen rho))
  | appL _ ih => exact .appL (ih rho)
  | appR _ ih => exact .appR (ih rho)

/-- `SigmaStar` is stable under variable renaming `ren`. -/
theorem SigmaStar.ren {M N : Term} (h : SigmaStar M N) (rho : Nat -> Nat) :
    SigmaStar (Plotkin75CBVLambdaCore.ren rho M) (Plotkin75CBVLambdaCore.ren rho N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.ren rho)

/-- `VStep` is stable under variable renaming `ren`. -/
theorem VStep.ren {M N : Term} (h : VStep M N) (rho : Nat -> Nat) :
    VStep (Plotkin75CBVLambdaCore.ren rho M) (Plotkin75CBVLambdaCore.ren rho N) := by
  rcases vStep_iff_union.mp h with hb | hs
  { exact BetaVStep.toVStep (hb.ren rho) }
  { exact (hs.ren rho).toVStep }

/-- `VStar` is stable under variable renaming `ren`. -/
theorem VStar.ren {M N : Term} (h : VStar M N) (rho : Nat -> Nat) :
    VStar (Plotkin75CBVLambdaCore.ren rho M) (Plotkin75CBVLambdaCore.ren rho N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.ren rho)

/-- `SigmaStep` is stable under value-substitution (`IsValSubst sig`). -/
theorem SigmaStep.subst {M N : Term} (h : SigmaStep M N) {sig : Nat -> Term}
    (hsig : IsValSubst sig) :
    SigmaStep (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  induction h generalizing sig with
  | sigma1 M N L =>
    simp only [Plotkin75CBVLambdaCore.subst]
    rw [subst_liftSubst_shift1 sig L]
    exact .sigma1 _ _ _
  | sigma3 V L N hV =>
    simp only [Plotkin75CBVLambdaCore.subst]
    rw [subst_liftSubst_shift1 sig V]
    exact .sigma3 _ _ _ (hV.subst hsig)
  | lam _ ih => exact .lam (ih hsig.lift)
  | appL _ ih => exact .appL (ih hsig)
  | appR _ ih => exact .appR (ih hsig)

/-- `SigmaStar` is stable under value-substitution (`IsValSubst sig`). -/
theorem SigmaStar.subst {M N : Term} (h : SigmaStar M N) {sig : Nat -> Term}
    (hsig : IsValSubst sig) :
    SigmaStar (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.subst hsig)

/-- `SigmaStar` is congruent in the substituted values of `subst`. -/
theorem SigmaStar.subst_pointwise {sig1 sig2 : Nat -> Term}
    (hsig : forall n, SigmaStar (sig1 n) (sig2 n)) (M : Term) :
    SigmaStar (Plotkin75CBVLambdaCore.subst sig1 M) (Plotkin75CBVLambdaCore.subst sig2 M) := by
  induction M generalizing sig1 sig2 with
  | var n => exact hsig n
  | lam M ih =>
    apply SigmaStar.lam
    apply ih
    intro n
    cases n with
    | zero => exact .refl _
    | succ k => exact (hsig k).ren Nat.succ
  | app M N ihM ihN => exact (ihM hsig).app (ihN hsig)

/-- `SigmaStar` is congruent in the substituted argument of `subst0`. -/
theorem SigmaStar.subst0_arg {s s' : Term} (hs : SigmaStar s s') (M : Term) :
    SigmaStar (subst0 s M) (subst0 s' M) := by
  apply SigmaStar.subst_pointwise
  intro n
  cases n with
  | zero => exact hs
  | succ _ => exact .refl _

/-- `VStep` is stable under value-substitution (`IsValSubst sig`). -/
theorem VStep.subst {M N : Term} (h : VStep M N) {sig : Nat -> Term} (hsig : IsValSubst sig) :
    VStep (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  rcases vStep_iff_union.mp h with hb | hs
  { exact BetaVStep.toVStep (hb.subst hsig) }
  { exact (hs.subst hsig).toVStep }

/-- `VStar` is stable under value-substitution (`IsValSubst sig`). -/
theorem VStar.subst {M N : Term} (h : VStar M N) {sig : Nat -> Term} (hsig : IsValSubst sig) :
    VStar (Plotkin75CBVLambdaCore.subst sig M) (Plotkin75CBVLambdaCore.subst sig N) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (hstep.subst hsig)

/-- `VStar` is congruent in the substituted terms of `subst`. -/
theorem VStar.subst_pointwise {sig1 sig2 : Nat -> Term}
    (hsig : forall n, VStar (sig1 n) (sig2 n)) (M : Term) :
    VStar (Plotkin75CBVLambdaCore.subst sig1 M) (Plotkin75CBVLambdaCore.subst sig2 M) := by
  induction M generalizing sig1 sig2 with
  | var n => exact hsig n
  | lam M ih =>
    apply VStar.lam
    apply ih
    intro n
    cases n with
    | zero => exact .refl _
    | succ k => exact (hsig k).ren Nat.succ
  | app M N ihM ihN => exact (ihM hsig).app (ihN hsig)

/-- `SigmaStep` preserves `ClosedAt k`. -/
theorem SigmaStep.closedAt {k : Nat} {M N : Term} (h : SigmaStep M N) (hc : ClosedAt k M) :
    ClosedAt k N := by
  induction h generalizing k with
  | sigma1 M N L =>
    have hM : ClosedAt (k + 1) M := hc.1.1
    have hN : ClosedAt k N := hc.1.2
    have hL : ClosedAt (k + 1) (shift1 L) := hc.2.ren (fun _ hj => Nat.succ_lt_succ hj)
    exact And.intro (And.intro hM hL) hN
  | sigma3 V L N _ =>
    have hV : ClosedAt (k + 1) (shift1 V) := hc.1.ren (fun _ hj => Nat.succ_lt_succ hj)
    have hL : ClosedAt (k + 1) L := hc.2.1
    have hN : ClosedAt k N := hc.2.2
    exact And.intro (And.intro hV hL) hN
  | lam _ ih => exact ih hc
  | appL _ ih => exact And.intro (ih hc.1) hc.2
  | appR _ ih => exact And.intro hc.1 (ih hc.2)

/-- `VStep` preserves `ClosedAt k`. -/
theorem VStep.closedAt {k : Nat} {M N : Term} (h : VStep M N) (hc : ClosedAt k M) :
    ClosedAt k N := by
  rcases vStep_iff_union.mp h with hb | hs
  { exact hb.closedAt hc }
  { exact hs.closedAt hc }

/-- `VStar` preserves `ClosedAt k`. -/
theorem VStar.closedAt {k : Nat} {M N : Term} (h : VStar M N) (hc : ClosedAt k M) :
    ClosedAt k N := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih => exact hstep.closedAt ih

/-! ## Section 3: Strong Normalization and Confluence (`Prop 2.8`) -/

/-- Number of `lam` constructors in a term. -/
def lamCount : Term -> Nat
  | .var _ => 0
  | .lam M => 1 + lamCount M
  | .app M N => lamCount M + lamCount N

/-- Number of `app` constructors in a term. -/
def appCount : Term -> Nat
  | .var _ => 0
  | .lam M => appCount M
  | .app M N => 1 + appCount M + appCount N

/-- Sum of `lam`-nesting depths (offset by `d`) across all `app` nodes in a term. -/
def appDepthSum (d : Nat) : Term -> Nat
  | .var _ => 0
  | .lam M => appDepthSum (d + 1) M
  | .app M N => d + appDepthSum d M + appDepthSum d N

/-- Pure-`Nat` potential function certifying strong normalization of `SigmaStep`. -/
def phiSigma (t : Term) : Nat :=
  lamCount t * appCount t - appDepthSum 0 t

/-- `lamCount` is invariant under renaming. -/
theorem lamCount_ren (rho : Nat -> Nat) (t : Term) : lamCount (ren rho t) = lamCount t := by
  induction t generalizing rho with
  | var _ => rfl
  | lam M ih => simp [lamCount, ren, ih]
  | app M N ihM ihN => simp [lamCount, ren, ihM, ihN]

/-- `appCount` is invariant under renaming. -/
theorem appCount_ren (rho : Nat -> Nat) (t : Term) : appCount (ren rho t) = appCount t := by
  induction t generalizing rho with
  | var _ => rfl
  | lam M ih => simp [appCount, ren, ih]
  | app M N ihM ihN => simp [appCount, ren, ihM, ihN]

/-- `appDepthSum` is invariant under renaming. -/
theorem appDepthSum_ren (d : Nat) (rho : Nat -> Nat) (t : Term) :
    appDepthSum d (ren rho t) = appDepthSum d t := by
  induction t generalizing d rho with
  | var _ => rfl
  | lam M ih => simp [appDepthSum, ren, ih]
  | app M N ihM ihN => simp [appDepthSum, ren, ihM, ihN]

/-- Shifting base depth by `k` increases `appDepthSum` by `k * appCount t`. -/
theorem appDepthSum_add (d k : Nat) (t : Term) :
    appDepthSum (d + k) t = k * appCount t + appDepthSum d t := by
  induction t generalizing d with
  | var _ => simp [appDepthSum, appCount]
  | lam M ih =>
    simp only [appDepthSum, appCount]
    have h1 : d + k + 1 = (d + 1) + k := Nat.add_right_comm d k 1
    rw [h1, ih (d + 1)]
  | app M N ihM ihN =>
    simp only [appDepthSum, appCount, ihM d, ihN d, Nat.mul_add, Nat.mul_one]
    ac_rfl

/-- Depth sum bound: `appDepthSum d t <= (d + lamCount t) * appCount t`. -/
theorem appDepthSum_le (d : Nat) (t : Term) :
    appDepthSum d t <= (d + lamCount t) * appCount t := by
  induction t generalizing d with
  | var _ => simp [appDepthSum, appCount]
  | lam M ih =>
    simp only [appDepthSum, lamCount, appCount]
    have h1 : d + (1 + lamCount M) = (d + 1) + lamCount M := by
      rw [<- Nat.add_assoc]
    rw [h1]
    exact ih (d + 1)
  | app M N ihM ihN =>
    simp only [appDepthSum, lamCount, appCount]
    have hM0 : appDepthSum d M <= (d + lamCount M) * appCount M := ihM d
    have hN0 : appDepthSum d N <= (d + lamCount N) * appCount N := ihN d
    have hM : appDepthSum d M <= (d + (lamCount M + lamCount N)) * appCount M :=
      Nat.le_trans hM0 (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_add_right _ _) _))
    have hN : appDepthSum d N <= (d + (lamCount M + lamCount N)) * appCount N :=
      Nat.le_trans hN0 (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_add_left _ _) _))
    have hd : d <= d + (lamCount M + lamCount N) := Nat.le_add_right _ _
    have hsum : d + appDepthSum d M + appDepthSum d N <=
        (d + (lamCount M + lamCount N)) +
        (d + (lamCount M + lamCount N)) * appCount M +
        (d + (lamCount M + lamCount N)) * appCount N :=
      Nat.add_le_add (Nat.add_le_add hd hM) hN
    have hfac :
        (d + (lamCount M + lamCount N)) * (1 + appCount M + appCount N) =
        (d + (lamCount M + lamCount N)) +
        (d + (lamCount M + lamCount N)) * appCount M +
        (d + (lamCount M + lamCount N)) * appCount N := by
      simp only [Nat.mul_add, Nat.mul_one]
    rw [hfac]
    exact hsum

/-- Every `SigmaStep` preserves `lamCount`, preserves `appCount`, and strictly increases
`appDepthSum d` at any ambient binder depth `d`. -/
theorem sigmaStep_counts_and_depth {M N : Term} (h : SigmaStep M N) :
    forall d : Nat,
      lamCount N = lamCount M /\
      appCount N = appCount M /\
      appDepthSum d M < appDepthSum d N := by
  induction h with
  | sigma1 A B C =>
    intro d
    refine And.intro ?_ (And.intro ?_ ?_)
    { simp only [lamCount, lamCount_ren]; ac_rfl }
    { simp only [appCount, appCount_ren]; ac_rfl }
    { simp only [appDepthSum, appDepthSum_ren]
      rw [appDepthSum_add d 1 C]
      have hpos : 0 < 1 + appCount C := Nat.add_pos_left Nat.zero_lt_one _
      have h0 : d + (d + appDepthSum (d + 1) A + appDepthSum d B) + appDepthSum d C =
          d + (d + appDepthSum (d + 1) A + appDepthSum d C) + appDepthSum d B := by ac_rfl
      have h1 : d + (d + appDepthSum (d + 1) A + appDepthSum d C) + appDepthSum d B <
          d + (d + appDepthSum (d + 1) A + (1 + appCount C + appDepthSum d C)) + appDepthSum d B :=
        Nat.add_lt_add_right
          (Nat.add_lt_add_left
            (Nat.add_lt_add_left (Nat.lt_add_of_pos_left hpos) _)
            d)
          (appDepthSum d B)
      have hRHS : d + (d + 1 + appDepthSum (d + 1) A + (1 * appCount C + appDepthSum d C)) + appDepthSum d B =
          d + (d + appDepthSum (d + 1) A + (1 + appCount C + appDepthSum d C)) + appDepthSum d B := by
        simp only [Nat.one_mul]; ac_rfl
      rw [hRHS, h0]
      exact h1 }
  | sigma3 V L B _ =>
    intro d
    refine And.intro ?_ (And.intro ?_ ?_)
    { simp only [lamCount, lamCount_ren]; ac_rfl }
    { simp only [appCount, appCount_ren]; ac_rfl }
    { simp only [appDepthSum, appDepthSum_ren]
      rw [appDepthSum_add d 1 V]
      have hpos : 0 < 1 + appCount V := Nat.add_pos_left Nat.zero_lt_one _
      have h0 : d + appDepthSum d V + (d + appDepthSum (d + 1) L + appDepthSum d B) =
          d + (d + appDepthSum d V + appDepthSum (d + 1) L) + appDepthSum d B := by ac_rfl
      have h1 : d + (d + appDepthSum d V + appDepthSum (d + 1) L) + appDepthSum d B <
          d + (d + (1 + appCount V + appDepthSum d V) + appDepthSum (d + 1) L) + appDepthSum d B :=
        Nat.add_lt_add_right
          (Nat.add_lt_add_left
            (Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.lt_add_of_pos_left hpos) d) _)
            d)
          _
      have hRHS : d + (d + 1 + (1 * appCount V + appDepthSum d V) + appDepthSum (d + 1) L) + appDepthSum d B =
          d + (d + (1 + appCount V + appDepthSum d V) + appDepthSum (d + 1) L) + appDepthSum d B := by
        simp only [Nat.one_mul]; ac_rfl
      rw [hRHS, h0]
      exact h1 }
  | lam _ ih =>
    intro d
    have h := ih (d + 1)
    exact And.intro (by simp [lamCount, h.1]) (And.intro h.2.1 h.2.2)
  | appL _ ih =>
    intro d
    have h := ih d
    refine And.intro (by simp [lamCount, h.1]) (And.intro (by simp [appCount, h.2.1]) ?_)
    simp only [appDepthSum]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left h.2.2 d) _
  | appR _ ih =>
    intro d
    have h := ih d
    refine And.intro (by simp [lamCount, h.1]) (And.intro (by simp [appCount, h.2.1]) ?_)
    simp only [appDepthSum]
    exact Nat.add_lt_add_left h.2.2 _

/-- Every `SigmaStep` strictly decreases `phiSigma`. -/
theorem phiSigma_lt_of_sigmaStep {M N : Term} (h : SigmaStep M N) :
    phiSigma N < phiSigma M := by
  have hcd := sigmaStep_counts_and_depth h 0
  have hl := hcd.1
  have ha := hcd.2.1
  have hd := hcd.2.2
  unfold phiSigma
  rw [hl, ha]
  have hle : appDepthSum 0 N <= lamCount M * appCount M := by
    have h0 := appDepthSum_le 0 N
    simp only [Nat.zero_add] at h0
    rw [hl, ha] at h0
    exact h0
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hd hle) hd

/-- **Proposition 2.8 (Strong Normalization of `sigma`):** `SigmaStep` is Noetherian. -/
theorem sigma_noetherian : Huet80AbstractRewritingCore.Noetherian SigmaStep :=
  Huet80AbstractRewritingCore.noetherian_of_measure phiSigma
    (fun _ _ h => phiSigma_lt_of_sigmaStep h)

/-- Helper closing the critical pair where a root `sigma_1` overlaps a child `sigma_3` inside
`((lam M0) ((lam L0) N0)) L`. -/
theorem sigma_cp_13 (M0 L0 N0 L : Term) :
    Huet80AbstractRewritingCore.Joinable SigmaStep
      (.app (.lam (.app M0 (shift1 L))) (.app (.lam L0) N0))
      (.app (.app (.lam (.app (shift1 (.lam M0)) L0)) N0) L) := by
  let Q := Term.app (.lam (.app (shift1 (.lam (.app M0 (shift1 L)))) L0)) N0
  have hLeft : SigmaStep
      (.app (.lam (.app M0 (shift1 L))) (.app (.lam L0) N0)) Q :=
    .sigma3 (.lam (.app M0 (shift1 L))) L0 N0 (isVal_lam _)
  have hP1 : SigmaStep
      (.app (.app (.lam (.app (shift1 (.lam M0)) L0)) N0) L)
      (.app (.lam (.app (.app (shift1 (.lam M0)) L0) (shift1 L))) N0) :=
    .sigma1 _ N0 L
  have hP2 : SigmaStep
      (.app (.lam (.app (.app (shift1 (.lam M0)) L0) (shift1 L))) N0) Q := by
    have hInner : SigmaStep
        (.app (.app (.lam (ren (liftRen Nat.succ) M0)) L0) (shift1 L))
        (.app (.lam (.app (ren (liftRen Nat.succ) M0) (shift1 (shift1 L)))) L0) :=
      .sigma1 _ L0 (shift1 L)
    have hEq : Q =
        .app (.lam (.app (.lam (.app (ren (liftRen Nat.succ) M0) (shift1 (shift1 L)))) L0)) N0 := by
      dsimp [Q, shift1]
      simp only [ren, ren_comp]
      have hL : ren (Function.comp (liftRen Nat.succ) Nat.succ) L =
          ren (Function.comp Nat.succ Nat.succ) L := by
        apply ren_ext
        intro n
        rfl
      rw [hL]
    rw [hEq]
    exact .appL (.lam hInner)
  exact Exists.intro Q (And.intro (Huet80AbstractRewritingCore.RedStar.single hLeft)
    ((Huet80AbstractRewritingCore.RedStar.single hP1).tail hP2))

/-- Helper closing the critical pair where a root `sigma_3` overlaps a child `sigma_3` inside
`V ((lam L) ((lam L0) N0))`. -/
theorem sigma_cp_33 (V L L0 N0 : Term) (hV : IsVal V) :
    Huet80AbstractRewritingCore.Joinable SigmaStep
      (.app (.lam (.app (shift1 V) L)) (.app (.lam L0) N0))
      (.app V (.app (.lam (.app (shift1 (.lam L)) L0)) N0)) := by
  let Q := Term.app (.lam (.app (shift1 (.lam (.app (shift1 V) L))) L0)) N0
  have hLeft : SigmaStep
      (.app (.lam (.app (shift1 V) L)) (.app (.lam L0) N0)) Q :=
    .sigma3 (.lam (.app (shift1 V) L)) L0 N0 (isVal_lam _)
  have hP1 : SigmaStep
      (.app V (.app (.lam (.app (shift1 (.lam L)) L0)) N0))
      (.app (.lam (.app (shift1 V) (.app (shift1 (.lam L)) L0))) N0) :=
    .sigma3 V _ N0 hV
  have hP2 : SigmaStep
      (.app (.lam (.app (shift1 V) (.app (shift1 (.lam L)) L0))) N0) Q := by
    have hInner : SigmaStep
        (.app (shift1 V) (.app (.lam (ren (liftRen Nat.succ) L)) L0))
        (.app (.lam (.app (shift1 (shift1 V)) (ren (liftRen Nat.succ) L))) L0) :=
      .sigma3 (shift1 V) (ren (liftRen Nat.succ) L) L0 (hV.ren Nat.succ)
    have hEq : Q =
        .app (.lam (.app (.lam (.app (shift1 (shift1 V)) (ren (liftRen Nat.succ) L))) L0)) N0 := by
      dsimp [Q, shift1]
      simp only [ren, ren_comp]
      have hVeq : ren (Function.comp (liftRen Nat.succ) Nat.succ) V =
          ren (Function.comp Nat.succ Nat.succ) V := by
        apply ren_ext
        intro n
        rfl
      rw [hVeq]
    rw [hEq]
    exact .appL (.lam hInner)
  exact Exists.intro Q (And.intro (Huet80AbstractRewritingCore.RedStar.single hLeft)
    ((Huet80AbstractRewritingCore.RedStar.single hP1).tail hP2))

/-- Local confluence (`WCR`) of `SigmaStep`: every one-step `sigma`-peak closes in `<= 2` steps. -/
theorem sigma_wcr : Huet80AbstractRewritingCore.WCR SigmaStep := by
  intro x y z hxy hxz
  induction hxy generalizing z with
  | sigma1 M N L =>
    cases hxz with
    | sigma1 => exact Huet80AbstractRewritingCore.Joinable.refl _
    | sigma3 _ _ _ hV0 => exact False.elim hV0
    | appL hleft =>
      cases hleft with
      | sigma3 V0 L0 N0 hV0 =>
        cases hV0
        exact sigma_cp_13 M L0 N0 L
      | appL hlam =>
        cases hlam with
        | lam hM =>
          exact Exists.intro (.app (.lam (.app _ (shift1 L))) N)
            (And.intro (.single (.appL (.lam (.appL hM)))) (.single (.sigma1 _ N L)))
      | appR hN =>
        exact Exists.intro (.app (.lam (.app M (shift1 L))) _)
          (And.intro (.single (.appR hN)) (.single (.sigma1 M _ L)))
    | appR hL =>
      exact Exists.intro (.app (.lam (.app M (shift1 _))) N)
        (And.intro (.single (.appL (.lam (.appR (hL.ren Nat.succ))))) (.single (.sigma1 M N _)))
  | sigma3 V L N hV =>
    cases hxz with
    | sigma1 => exact False.elim hV
    | sigma3 => exact Huet80AbstractRewritingCore.Joinable.refl _
    | appL hVstep =>
      have hV' : IsVal _ := hVstep.preserves_isVal hV
      exact Exists.intro (.app (.lam (.app (shift1 _) L)) N)
        (And.intro (.single (.appL (.lam (.appL (hVstep.ren Nat.succ)))))
          (.single (.sigma3 _ L N hV')))
    | appR hright =>
      cases hright with
      | sigma3 V0 L0 N0 hV0 =>
        cases hV0
        exact sigma_cp_33 V L L0 N0 hV
      | appL hlam =>
        cases hlam with
        | lam hL =>
          exact Exists.intro (.app (.lam (.app (shift1 V) _)) N)
            (And.intro (.single (.appL (.lam (.appR hL)))) (.single (.sigma3 V _ N hV)))
      | appR hN =>
        exact Exists.intro (.app (.lam (.app (shift1 V) L)) _)
          (And.intro (.single (.appR hN)) (.single (.sigma3 V L _ hV)))
  | lam hM ih =>
    cases hxz with
    | lam hM' =>
      cases ih _ hM' with
      | intro w hw =>
        exact Exists.intro (.lam w) (And.intro (SigmaStar.lam hw.1) (SigmaStar.lam hw.2))
  | @appL M M1 N hM ih =>
    cases hxz with
    | sigma1 M0 N0 L0 =>
      cases hM with
      | sigma3 V0 L1 N1 hV0 =>
        cases hV0
        exact (sigma_cp_13 M0 L1 N1 N).symm
      | appL hlam =>
        cases hlam with
        | lam hM0 =>
          exact Exists.intro (.app (.lam (.app _ (shift1 N))) _)
            (And.intro (.single (.sigma1 _ _ N)) (.single (.appL (.lam (.appL hM0)))))
      | appR hN0 =>
        exact Exists.intro (.app (.lam (.app _ (shift1 N))) _)
          (And.intro (.single (.sigma1 _ _ N)) (.single (.appR hN0)))
    | sigma3 V0 L0 N0 hV0 =>
      have hV1 : IsVal M1 := hM.preserves_isVal hV0
      exact Exists.intro (.app (.lam (.app (shift1 M1) L0)) N0)
        (And.intro (.single (.sigma3 M1 L0 N0 hV1)) (.single (.appL (.lam (.appL (hM.ren Nat.succ))))))
    | appL hM2 =>
      cases ih _ hM2 with
      | intro w hw =>
        exact Exists.intro (.app w N) (And.intro (SigmaStar.appL hw.1) (SigmaStar.appL hw.2))
    | appR hN2 =>
      exact Exists.intro (.app M1 _) (And.intro (.single (.appR hN2)) (.single (.appL hM)))
  | @appR M N N1 hN ih =>
    cases hxz with
    | sigma1 M0 N0 L0 =>
      exact Exists.intro (.app (.lam (.app M0 (shift1 N1))) N0)
        (And.intro (.single (.sigma1 M0 N0 N1)) (.single (.appL (.lam (.appR (hN.ren Nat.succ))))))
    | sigma3 V0 L0 N0 hV0 =>
      cases hN with
      | sigma3 V1 L1 N1' hV1 =>
        cases hV1
        exact (sigma_cp_33 M L0 L1 N1' hV0).symm
      | appL hlam =>
        cases hlam with
        | lam hL0 =>
          exact Exists.intro (.app (.lam (.app (shift1 M) _)) N0)
            (And.intro (.single (.sigma3 M _ N0 hV0)) (.single (.appL (.lam (.appR hL0)))))
      | appR hN0 =>
        exact Exists.intro (.app (.lam (.app (shift1 M) L0)) _)
          (And.intro (.single (.sigma3 M L0 _ hV0)) (.single (.appR hN0)))
    | appL hM2 =>
      exact Exists.intro (.app _ N1) (And.intro (.single (.appL hM2)) (.single (.appR hN)))
    | appR hN2 =>
      cases ih _ hN2 with
      | intro w hw =>
        exact Exists.intro (.app M w) (And.intro (SigmaStar.appR hw.1) (SigmaStar.appR hw.2))

/-- **Proposition 2.8 (Confluence of `sigma`):** `SigmaStep` is confluent via Newman's Lemma. -/
theorem sigma_confluent : Huet80AbstractRewritingCore.Confluent SigmaStep :=
  Huet80AbstractRewritingCore.huet80_newman_lemma sigma_noetherian sigma_wcr

/-- One-step commutation between `ParBetaV` and `SigmaStep`:
`ParBetaV M N1 -> SigmaStep M N2 -> exists P, SigmaStar N1 P /\ ParBetaV N2 P`. -/
theorem parBetaV_sigma_commute {M N1 N2 : Term}
    (hb : ParBetaV M N1) (hs : SigmaStep M N2) :
    exists P, SigmaStar N1 P /\ ParBetaV N2 P := by
  induction hb generalizing N2 with
  | var n => cases hs
  | lam _ ih =>
    cases hs with
    | lam hsM =>
      cases ih hsM with
      | intro P hP =>
        exact Exists.intro (.lam P) (And.intro (SigmaStar.lam hP.1) (.lam hP.2))
  | @betaV M0 M0' V0 V0' hV0 hbM0 hbV0 ihM ihV =>
    cases hs with
    | sigma3 => exact False.elim hV0
    | appL hsLam =>
      cases hsLam with
      | lam hsM0 =>
        cases ihM hsM0 with
        | intro P0 hP0 =>
          have hV0' : IsVal V0' := hbV0.preserves_isVal hV0
          exact Exists.intro (subst0 V0' P0)
            (And.intro (hP0.1.subst (isValSubst_cons hV0')) (.betaV hV0 hP0.2 hbV0))
    | appR hsV0 =>
      cases ihV hsV0 with
      | intro W hW =>
        have hV2 : IsVal _ := hsV0.preserves_isVal hV0
        exact Exists.intro (subst0 W M0')
          (And.intro (SigmaStar.subst0_arg hW.1 M0') (.betaV hV2 hbM0 hW.2))
  | @app A A' B B' hbA hbB ihA ihB =>
    cases hs with
    | sigma1 M0 N0 L0 =>
      cases hbA with
      | app hbLam hbN0 =>
        cases hbLam with
        | lam hbM0 =>
          exact Exists.intro (.app (.lam (.app _ (shift1 B'))) _)
            (And.intro (.single (.sigma1 _ _ B'))
              (.app (.lam (.app hbM0 (parBetaV_ren hbB Nat.succ))) hbN0))
      | @betaV _ M' _ V' hN0Val hbM0 hbN0 =>
        refine Exists.intro (.app (subst0 V' M') B') (And.intro (.refl _) ?_)
        have hSub : subst0 V' (.app M' (shift1 B')) = .app (subst0 V' M') B' := by
          have hs0 : subst (consSubst V') (shift1 B') = B' := subst0_shift1 V' B'
          simp only [subst0, subst]
          rw [hs0]
        rw [<- hSub]
        exact .betaV hN0Val (.app hbM0 (parBetaV_ren hbB Nat.succ)) hbN0
    | sigma3 V0 L0 N0 hV0 =>
      cases hbB with
      | app hbLam hbN0 =>
        cases hbLam with
        | lam hbL0 =>
          have hA' : IsVal A' := hbA.preserves_isVal hV0
          exact Exists.intro (.app (.lam (.app (shift1 A') _)) _)
            (And.intro (.single (.sigma3 A' _ _ hA'))
              (.app (.lam (.app (parBetaV_ren hbA Nat.succ) hbL0)) hbN0))
      | @betaV _ L' _ V' hN0Val hbL0 hbN0 =>
        refine Exists.intro (.app A' (subst0 V' L')) (And.intro (.refl _) ?_)
        have hSub : subst0 V' (.app (shift1 A') L') = .app A' (subst0 V' L') := by
          have hs0 : subst (consSubst V') (shift1 A') = A' := subst0_shift1 V' A'
          simp only [subst0, subst]
          rw [hs0]
        rw [<- hSub]
        exact .betaV hN0Val (.app (parBetaV_ren hbA Nat.succ) hbL0) hbN0
    | appL hsA =>
      cases ihA hsA with
      | intro P hP =>
        exact Exists.intro (.app P B') (And.intro hP.1.appL (.app hP.2 hbB))
    | appR hsB =>
      cases ihB hsB with
      | intro P hP =>
        exact Exists.intro (.app A' P) (And.intro hP.1.appR (.app hbA hP.2))

/-- **Proposition 2.8 (Confluence of `v`-reduction):** `VStep` is confluent via Hindley-Rosen
over `ParBetaV` and `SigmaStep`. -/
theorem vStep_confluent : Huet80AbstractRewritingCore.Confluent VStep := by
  have hParConf : Huet80AbstractRewritingCore.Confluent ParBetaV :=
    hConfluent_of_plotkin_diamond parBetaV_diamond
  have hComm : forall x y z,
      Huet80AbstractRewritingCore.RedStar ParBetaV x y ->
      Huet80AbstractRewritingCore.RedStar SigmaStep x z ->
      exists w,
        Huet80AbstractRewritingCore.RedStar SigmaStep y w /\
        Huet80AbstractRewritingCore.RedStar ParBetaV z w :=
    multi_commute_of_step ParBetaV SigmaStep (fun _ _ _ hb hs => parBetaV_sigma_commute hb hs)
  have hUnionConf :
      Huet80AbstractRewritingCore.Confluent (fun x y => ParBetaV x y \/ SigmaStep x y) :=
    hindley_rosen_confluent ParBetaV SigmaStep hParConf sigma_confluent hComm
  have hVtoU : forall x y, VStep x y -> ParBetaV x y \/ SigmaStep x y := by
    intro x y hxy
    rcases vStep_iff_union.mp hxy with hb | hs
    { exact Or.inl hb.toParBetaV }
    { exact Or.inr hs }
  have hUtoV : forall x y, (ParBetaV x y \/ SigmaStep x y) -> VStar x y := by
    intro x y hxy
    rcases hxy with hb | hs
    { exact BetaVStar.toVStar (ParBetaV.toBetaVStar hb) }
    { exact .single hs.toVStep }
  exact Huet80AbstractRewritingCore.confluent_of_sandwich hVtoU hUtoV hUnionConf

/-- **Proposition 2.8 (Church-Rosser Property of `v`-reduction):** Every `VConv` is `VStep`-joinable. -/
theorem vStep_churchRosser : Huet80AbstractRewritingCore.CR VStep :=
  Huet80AbstractRewritingCore.cr_iff_confluent.mpr vStep_confluent

/-- Plotkin-style confluence alias for `VStep`. -/
theorem vStep_confluent_plotkin : Confluent VStep :=
  plotkin_confluent_of_hConfluent vStep_confluent

/-- Unique normal forms for `VStep`: convertible `VStep`-normal forms are identical. -/
theorem vStep_unique_nf {M N : Term} (hconv : VConv M N)
    (hM : Huet80AbstractRewritingCore.IsNormalForm VStep M)
    (hN : Huet80AbstractRewritingCore.IsNormalForm VStep N) : M = N :=
  Huet80AbstractRewritingCore.confluent_implies_un vStep_confluent M N hM hN hconv

/-! ## Section 4: `Example 2.9` and Errata / Negative-Control Witnesses -/

/-- The canonical self-application combinator `Delta = lam (0 0)`. -/
def omegaTerm : Term := .lam (.app (.var 0) (.var 0))

/-- First premature `beta_v`-normal form in `Example 2.9`: `((lam Delta) (0 I)) Delta`. -/
def ex29M : Term := .app (.app (.lam omegaTerm) (.app (.var 0) idTerm)) omegaTerm

/-- Second premature `beta_v`-normal form in `Example 2.9`: `Delta ((lam Delta) (0 I))`. -/
def ex29N : Term := .app omegaTerm (.app (.lam omegaTerm) (.app (.var 0) idTerm))

/-- Common divergent `sigma`-reduct of `ex29M` and `ex29N`: `(lam (Delta Delta)) (0 I)`. -/
def ex29P : Term := .app (.lam (.app omegaTerm omegaTerm)) (.app (.var 0) idTerm)

/-- `ex29M` is a `BetaVStep`-normal form. -/
theorem ex29M_betaV_nf : IsNormalForm BetaVStep ex29M := by
  intro t h
  cases h with
  | appL h1 =>
    cases h1 with
    | betaV _ _ hV => exact hV
    | appL h2 =>
      cases h2 with
      | lam h3 =>
        cases h3 with
        | lam h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 => cases h5
    | appR h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 =>
        cases h3 with
        | lam h4 => cases h4
  | appR h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 => cases h3

/-- `ex29N` is a `BetaVStep`-normal form. -/
theorem ex29N_betaV_nf : IsNormalForm BetaVStep ex29N := by
  intro t h
  cases h with
  | betaV _ _ hV => exact hV
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 => cases h3
  | appR h1 =>
    cases h1 with
    | betaV _ _ hV => exact hV
    | appL h2 =>
      cases h2 with
      | lam h3 =>
        cases h3 with
        | lam h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 => cases h5
    | appR h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 =>
        cases h3 with
        | lam h4 => cases h4

/-- `ex29M` reduces in one `sigma_1`-step to `ex29P`. -/
theorem ex29M_sigma1_ex29P : Sigma1Step ex29M ex29P := by
  have hEq : shift1 omegaTerm = omegaTerm := by decide
  change Sigma1Step (.app (.app (.lam omegaTerm) (.app (.var 0) idTerm)) omegaTerm)
    (.app (.lam (.app omegaTerm omegaTerm)) (.app (.var 0) idTerm))
  rw [<- hEq]
  exact Sigma1Step.sigma1 omegaTerm (.app (.var 0) idTerm) omegaTerm

/-- `ex29N` reduces in one `sigma_3`-step to `ex29P`. -/
theorem ex29N_sigma3_ex29P : Sigma3Step ex29N ex29P := by
  have hEq : shift1 omegaTerm = omegaTerm := by decide
  change Sigma3Step (.app omegaTerm (.app (.lam omegaTerm) (.app (.var 0) idTerm)))
    (.app (.lam (.app omegaTerm omegaTerm)) (.app (.var 0) idTerm))
  rw [<- hEq]
  exact Sigma3Step.sigma3 omegaTerm omegaTerm (.app (.var 0) idTerm) (isVal_lam _)

/-- Every `VStep` out of `ex29P` returns `ex29P` itself. -/
theorem ex29P_vStep_eq {Q : Term} (h : VStep ex29P Q) : Q = ex29P := by
  cases h with
  | betaV _ _ hV => exact False.elim hV
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | betaV => rfl
      | appL h3 =>
        cases h3 with
        | lam h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 => cases h5
      | appR h3 =>
        cases h3 with
        | lam h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 => cases h5
  | appR h1 =>
    cases h1 with
    | appL h2 => cases h2
    | appR h2 =>
      cases h2 with
      | lam h3 => cases h3

/-- `ex29P` steps to itself via `VStep`, so `ex29P` is not a `VStep`-normal form. -/
theorem ex29P_vStep_self : VStep ex29P ex29P :=
  .appL (.lam (.betaV (.app (.var 0) (.var 0)) omegaTerm (isVal_lam _)))

/-- Every `VStar`-reduct of `ex29P` equals `ex29P`. -/
theorem ex29P_vStar_eq {Q : Term} (h : VStar ex29P Q) : Q = ex29P := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact ex29P_vStep_eq hstep

/-- `ex29M` has no `VStep`-normal form. -/
theorem ex29M_not_v_normalizable :
    Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29M nf) := by
  intro hex
  cases hex with
  | intro nf hnfPair =>
    have hMP : VStar ex29M ex29P := .single ex29M_sigma1_ex29P.toSigmaStep.toVStep
    cases vStep_confluent ex29M ex29P nf hMP hnfPair.1 with
    | intro Q hQ =>
      have hQ1 : Q = ex29P := ex29P_vStar_eq hQ.1
      have hQ2 : nf = Q := Huet80AbstractRewritingCore.IsNormalForm.redStar_eq hnfPair.2 hQ.2
      have hnf := hnfPair.2
      rw [hQ2, hQ1] at hnf
      exact hnf ex29P ex29P_vStep_self

/-- `ex29N` has no `VStep`-normal form. -/
theorem ex29N_not_v_normalizable :
    Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29N nf) := by
  intro hex
  cases hex with
  | intro nf hnfPair =>
    have hNP : VStar ex29N ex29P := .single ex29N_sigma3_ex29P.toSigmaStep.toVStep
    cases vStep_confluent ex29N ex29P nf hNP hnfPair.1 with
    | intro Q hQ =>
      have hQ1 : Q = ex29P := ex29P_vStar_eq hQ.1
      have hQ2 : nf = Q := Huet80AbstractRewritingCore.IsNormalForm.redStar_eq hnfPair.2 hQ.2
      have hnf := hnfPair.2
      rw [hQ2, hQ1] at hnf
      exact hnf ex29P ex29P_vStep_self

/-- **Example 2.9 Bundle:** `ex29M` and `ex29N` are distinct `beta_v`-normal forms (hence not
`beta_v`-convertible), yet they are `v`-convertible and neither is `v`-normalizable. -/
theorem ex29_witness :
    Not (ex29M = ex29N) /\
    Not (BetaVConv ex29M ex29N) /\
    VConv ex29M ex29N /\
    Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29M nf) /\
    Not (exists nf, Huet80AbstractRewritingCore.HasNormalForm VStep ex29N nf) := by
  refine And.intro (by decide) (And.intro ?_ (And.intro ?_
    (And.intro ex29M_not_v_normalizable ex29N_not_v_normalizable)))
  { intro hconv
    have heq := plotkin75_lambda_v_unique_nf hconv ex29M_betaV_nf ex29N_betaV_nf
    cases heq }
  { exact Huet80AbstractRewritingCore.Conv.trans
      (Huet80AbstractRewritingCore.Conv.of_red ex29M_sigma1_ex29P.toSigmaStep.toVStep)
      (Huet80AbstractRewritingCore.Conv.of_red_symm ex29N_sigma3_ex29P.toSigmaStep.toVStep) }

/-- Counterexample term `T = ((lam 0) ((lam 0) (2 2))) 3` witnessing that `SigmaStep` does not
satisfy Huet's asymmetric strong confluence (`StrongConf`). -/
def strongConfCeT : Term :=
  .app (.app (.lam (.var 0)) (.app (.lam (.var 0)) (.app (.var 2) (.var 2)))) (.var 3)

/-- `sigma_1`-reduct of `strongConfCeT`. -/
def strongConfCeM1 : Term :=
  .app (.lam (.app (.var 0) (.var 4))) (.app (.lam (.var 0)) (.app (.var 2) (.var 2)))

/-- `sigma_3`-reduct of `strongConfCeT`. -/
def strongConfCeM2 : Term :=
  .app (.app (.lam (.app (.lam (.var 0)) (.var 0))) (.app (.var 2) (.var 2))) (.var 3)

/-- Intermediate `sigma_1`-reduct of `strongConfCeM2`. -/
def strongConfCeP1 : Term :=
  .app (.lam (.app (.app (.lam (.var 0)) (.var 0)) (.var 4))) (.app (.var 2) (.var 2))

/-- Common `sigma`-normal form of `strongConfCeM1` (1 step) and `strongConfCeM2` (2 steps). -/
def strongConfCeQ : Term :=
  .app (.lam (.app (.lam (.app (.var 0) (.var 5))) (.var 0))) (.app (.var 2) (.var 2))

/-- Every `SigmaStep` from `strongConfCeM1` produces `strongConfCeQ`. -/
theorem strongConfCeM1_step_eq {X : Term} (h : SigmaStep strongConfCeM1 X) :
    X = strongConfCeQ := by
  cases h with
  | sigma3 => rfl
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 => cases h3
  | appR h1 =>
    cases h1 with
    | appL h2 =>
      cases h2 with
      | lam h3 => cases h3
    | appR h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 => cases h3

/-- `strongConfCeQ` is a `SigmaStep`-normal form. -/
theorem strongConfCeQ_nf : Huet80AbstractRewritingCore.IsNormalForm SigmaStep strongConfCeQ := by
  intro X h
  cases h with
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 =>
        cases h3 with
        | lam h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 => cases h5
      | appR h3 => cases h3
  | appR h1 =>
    cases h1 with
    | appL h2 => cases h2
    | appR h2 => cases h2

/-- Any `SigmaStar`-reduct of `strongConfCeM1` is `strongConfCeM1` or `strongConfCeQ`. -/
theorem strongConfCeM1_star_cases {w : Term} (h : SigmaStar strongConfCeM1 w) :
    w = strongConfCeM1 \/ w = strongConfCeQ := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | rfl
    { exact Or.inr (strongConfCeM1_step_eq hstep) }
    { exact False.elim (strongConfCeQ_nf _ hstep) }

/-- Every `SigmaStep` from `strongConfCeM2` produces `strongConfCeP1`. -/
theorem strongConfCeM2_step_eq {X : Term} (h : SigmaStep strongConfCeM2 X) :
    X = strongConfCeP1 := by
  cases h with
  | sigma1 => rfl
  | appL h1 =>
    cases h1 with
    | appL h2 =>
      cases h2 with
      | lam h3 =>
        cases h3 with
        | appL h4 =>
          cases h4 with
          | lam h5 => cases h5
        | appR h4 => cases h4
    | appR h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 => cases h3
  | appR h1 => cases h1

/-- **Erratum Witness (`Prop 2.8` Strong Confluence Claim):** `SigmaStep` does not satisfy
Huet's asymmetric strong confluence `StrongConf`. -/
theorem not_strongConf_sigmaStep :
    Not (Huet80AbstractRewritingCore.StrongConf SigmaStep) := by
  intro hsc
  have hT1 : SigmaStep strongConfCeT strongConfCeM1 :=
    .sigma1 (.var 0) (.app (.lam (.var 0)) (.app (.var 2) (.var 2))) (.var 3)
  have hT2 : SigmaStep strongConfCeT strongConfCeM2 := by
    have hs : SigmaStep (.app (.lam (.var 0)) (.app (.lam (.var 0)) (.app (.var 2) (.var 2))))
        (.app (.lam (.app (.lam (.var 0)) (.var 0))) (.app (.var 2) (.var 2))) :=
      .sigma3 (.lam (.var 0)) (.var 0) (.app (.var 2) (.var 2)) (isVal_lam _)
    exact .appL hs
  cases hsc strongConfCeT strongConfCeM1 strongConfCeM2 hT1 hT2 with
  | intro w hw =>
    rcases strongConfCeM1_star_cases hw.1 with rfl | rfl
    { rcases hw.2 with hEq | hStep
      { exact absurd hEq (by decide) }
      { have := strongConfCeM2_step_eq hStep
        exact absurd this (by decide) } }
    { rcases hw.2 with hEq | hStep
      { exact absurd hEq (by decide) }
      { have := strongConfCeM2_step_eq hStep
        exact absurd this (by decide) } }

/-- Unrestricted `sigma`-reduction where `sigma_3` drops the `IsVal` requirement on the left
function term. -/
inductive UnrestrictedSigmaStep : Term -> Term -> Prop where
  | sigma1 (M N L : Term) :
      UnrestrictedSigmaStep (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)
  | sigma3Unres (A L N : Term) :
      UnrestrictedSigmaStep (.app A (.app (.lam L) N)) (.app (.lam (.app (shift1 A) L)) N)
  | lam {M M' : Term} : UnrestrictedSigmaStep M M' -> UnrestrictedSigmaStep (.lam M) (.lam M')
  | appL {M M' N : Term} : UnrestrictedSigmaStep M M' -> UnrestrictedSigmaStep (.app M N) (.app M' N)
  | appR {M N N' : Term} : UnrestrictedSigmaStep N N' -> UnrestrictedSigmaStep (.app M N) (.app M N')

/-- Section 2 counterexample term `((lam x. x') (x I)) ((lam y. y') (y I))`. -/
def unresSigmaTerm : Term :=
  .app
    (.app (.lam (.var 1)) (.app (.var 2) idTerm))
    (.app (.lam (.var 4)) (.app (.var 3) idTerm))

/-- First immediate reduct (`sigma_1` at root). -/
def unresSigmaP1 : Term :=
  .app
    (.lam (.app (.var 1) (.app (.lam (.var 5)) (.app (.var 4) idTerm))))
    (.app (.var 2) idTerm)

/-- Second immediate reduct (unrestricted `sigma_3` at root). -/
def unresSigmaP2 : Term :=
  .app
    (.lam (.app (.app (.lam (.var 2)) (.app (.var 3) idTerm)) (.var 4)))
    (.app (.var 3) idTerm)

/-- Normal form reachable from `unresSigmaP1`. -/
def unresSigmaU1 : Term :=
  .app
    (.lam (.app (.lam (.app (.var 2) (.var 5))) (.app (.var 4) idTerm)))
    (.app (.var 2) idTerm)

/-- Normal form reachable from `unresSigmaP2`. -/
def unresSigmaU2 : Term :=
  .app
    (.lam (.app (.lam (.app (.var 2) (.var 5))) (.app (.var 3) idTerm)))
    (.app (.var 3) idTerm)

/-- Every `UnrestrictedSigmaStep` from `unresSigmaP1` yields `unresSigmaU1`. -/
theorem unresSigmaP1_step_eq {X : Term} (h : UnrestrictedSigmaStep unresSigmaP1 X) :
    X = unresSigmaU1 := by
  cases h with
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | sigma3Unres => rfl
      | appL h3 => cases h3
      | appR h3 =>
        cases h3 with
        | appL h4 =>
          cases h4 with
          | lam h5 => cases h5
        | appR h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 =>
            cases h5 with
            | lam h6 => cases h6
  | appR h1 =>
    cases h1 with
    | appL h2 => cases h2
    | appR h2 =>
      cases h2 with
      | lam h3 => cases h3

/-- Every `UnrestrictedSigmaStep` from `unresSigmaP2` yields `unresSigmaU2`. -/
theorem unresSigmaP2_step_eq {X : Term} (h : UnrestrictedSigmaStep unresSigmaP2 X) :
    X = unresSigmaU2 := by
  cases h with
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | sigma1 => rfl
      | appL h3 =>
        cases h3 with
        | appL h4 =>
          cases h4 with
          | lam h5 => cases h5
        | appR h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 =>
            cases h5 with
            | lam h6 => cases h6
      | appR h3 => cases h3
  | appR h1 =>
    cases h1 with
    | appL h2 => cases h2
    | appR h2 =>
      cases h2 with
      | lam h3 => cases h3

/-- `unresSigmaU1` is a normal form for `UnrestrictedSigmaStep`. -/
theorem unresSigmaU1_nf : Huet80AbstractRewritingCore.IsNormalForm UnrestrictedSigmaStep unresSigmaU1 := by
  intro X h
  cases h with
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 =>
        cases h3 with
        | lam h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 => cases h5
      | appR h3 =>
        cases h3 with
        | appL h4 => cases h4
        | appR h4 =>
          cases h4 with
          | lam h5 => cases h5
  | appR h1 =>
    cases h1 with
    | appL h2 => cases h2
    | appR h2 =>
      cases h2 with
      | lam h3 => cases h3

/-- `unresSigmaU2` is a normal form for `UnrestrictedSigmaStep`. -/
theorem unresSigmaU2_nf : Huet80AbstractRewritingCore.IsNormalForm UnrestrictedSigmaStep unresSigmaU2 := by
  intro X h
  cases h with
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 =>
        cases h3 with
        | lam h4 =>
          cases h4 with
          | appL h5 => cases h5
          | appR h5 => cases h5
      | appR h3 =>
        cases h3 with
        | appL h4 => cases h4
        | appR h4 =>
          cases h4 with
          | lam h5 => cases h5
  | appR h1 =>
    cases h1 with
    | appL h2 => cases h2
    | appR h2 =>
      cases h2 with
      | lam h3 => cases h3

/-- Any `RedStar UnrestrictedSigmaStep`-reduct of `unresSigmaP1` is `unresSigmaP1` or `unresSigmaU1`. -/
theorem unresSigmaP1_star_cases {w : Term}
    (h : Huet80AbstractRewritingCore.RedStar UnrestrictedSigmaStep unresSigmaP1 w) :
    w = unresSigmaP1 \/ w = unresSigmaU1 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | rfl
    { exact Or.inr (unresSigmaP1_step_eq hstep) }
    { exact False.elim (unresSigmaU1_nf _ hstep) }

/-- Any `RedStar UnrestrictedSigmaStep`-reduct of `unresSigmaP2` is `unresSigmaP2` or `unresSigmaU2`. -/
theorem unresSigmaP2_star_cases {w : Term}
    (h : Huet80AbstractRewritingCore.RedStar UnrestrictedSigmaStep unresSigmaP2 w) :
    w = unresSigmaP2 \/ w = unresSigmaU2 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | rfl
    { exact Or.inr (unresSigmaP2_step_eq hstep) }
    { exact False.elim (unresSigmaU2_nf _ hstep) }

/-- **Section 2 Counterexample (Unrestricted `sigma_3`):** Dropping the value condition `IsVal V`
in `sigma_3` breaks local confluence (and hence confluence). -/
theorem unrestricted_sigma3_not_wcr :
    Not (Huet80AbstractRewritingCore.WCR UnrestrictedSigmaStep) /\
    Not (Huet80AbstractRewritingCore.Confluent UnrestrictedSigmaStep) := by
  have hnot : Not (Huet80AbstractRewritingCore.WCR UnrestrictedSigmaStep) := by
    intro hwcr
    have hs1 : UnrestrictedSigmaStep unresSigmaTerm unresSigmaP1 :=
      .sigma1 (.var 1) (.app (.var 2) idTerm) (.app (.lam (.var 4)) (.app (.var 3) idTerm))
    have hs2 : UnrestrictedSigmaStep unresSigmaTerm unresSigmaP2 :=
      .sigma3Unres (.app (.lam (.var 1)) (.app (.var 2) idTerm)) (.var 4) (.app (.var 3) idTerm)
    cases hwcr unresSigmaTerm unresSigmaP1 unresSigmaP2 hs1 hs2 with
    | intro w hw =>
      rcases unresSigmaP1_star_cases hw.1 with rfl | rfl <;>
      rcases unresSigmaP2_star_cases hw.2 with h2 | h2
      { exact absurd h2 (by decide) }
      { exact absurd h2 (by decide) }
      { exact absurd h2 (by decide) }
      { exact absurd h2 (by decide) }
  exact And.intro hnot (fun hconf => hnot (Huet80AbstractRewritingCore.confluent_implies_wcr hconf))

end PNP.GuerrieriPR17ShufflingConfluenceCore
