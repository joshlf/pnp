/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GuerrieriPR17ParallelSequentializationCore

/-!
# Standardization and Conservativity for `lambda_v^sigma` (`Thm 4.6`, `Thm 5.4`, `Cor 5.5`, `Thm 5.8`)

This module formalizes Sections 4 and 5 of Giulio Guerrieri, Luca Paolini, and Simona Ronchi Della
Rocca, *"Standardization and Conservativity of a Refined Call-by-Value Lambda-Calculus"* (*LMCS*
13(4:29), 2017, `doi:10.23638/LMCS-13(4:29)2017`; `arXiv:1611.07255`):

1. **Standard Head, Standard, and Standard Inner Sequences (`Defs 4.1-4.2`, `Rem 4.3`, `Lem 4.5`):**
   - `StepChain` for nonempty reduction sequences `[M_0, ..., M_n]` with endpoint predicate `SeqEnds`.
   - Standard head sequences `StandardHeadSeq` (`Def 4.1`): head `beta_v`-steps preceding head
     `sigma`-steps.
   - Mutually inductive standard sequences `StandardSeq` and standard inner sequences
     `StandardInnerSeq` (`Def 4.2`), reduction extraction (`Rem 4.3`), and inclusions (`Lem 4.5`).
2. **Weak Standardization Theorem and Examples (`Thm 4.6`, `Exs 4.4, 4.7, 4.8`, `p. 20`):**
   - **Theorem 4.6(1)-(3) (`thm46_weak_standardization`):** Every `HeadVStar`, `IntVStar`, and
     `VStar` derivation admits a `StandardHeadSeq`, `StandardInnerSeq`, and `StandardSeq` with the
     same start and end terms.
   - **Concrete Examples and Sharpness Witnesses:** `Example 4.4` (non-standard vs. standard
     sequences), `p. 20` Plotkin (1975) / Crary (2009) standardization contrast on `(lam z. I I)(I I)`,
     `Example 4.7` (incomparable head `sigma`-steps yielding distinct standard sequences), and
     `Example 4.8` (head `beta_v`/`sigma` phase ambiguity).
3. **Conservativity over Plotkin's `lambda_v` (`Cor 5.1`, `Rem 5.2`, `Defs 5.3, 5.6, 5.10`, `Thms 5.4, 5.8`,
   `Cor 5.5`):**
   - **Corollary 5.1 (`cor51_val_of_vStar`, `cor51_headBetaVStar_iff_headVStar_of_isVal`):**
     Reduction to a value eliminates `sigma`-steps from evaluation.
   - **Remark 5.2 (`rem52_unique_head_nf_of_isVal`):** Uniqueness of head `v`-normal forms that
     are values despite general head `v` non-confluence.
   - **Definition 5.3, Theorem 5.4, and Corollary 5.5 (`Ctx`, `Halts`, `ObsEquiv`, `thm54_adequacy`,
     `cor55_soundness`):** Operational adequacy of `v`-reduction and soundness of `VConv` with
     respect to Plotkin's call-by-value observational equivalence, plus strictness (`ex29M`/`ex29N`)
     and non-completeness (`omegaApp` vs. `omega3App` via `RelOmega`).
   - **Definition 5.6 and Theorem 5.8 (`PotentiallyValuableV`, `SolvableV`, `thm58_conservativity`):**
     Coincidence of `v`- and `beta_v`-potential valuability and solvability for `ClosedAt k M`.
   - **Definition 5.10 and `p. 24` Counterexample (`StrictStandardSeq`, `strictStandard_fails_thm46`):**
     Refutation of Theorem 4.6 for strict standard sequences on `I Delta I` and `(Delta Delta)(I I)`.
-/

set_option autoImplicit false

namespace PNP.GuerrieriPR17StandardizationConservativityTheorem

open PNP.Plotkin75CBVLambdaCore
open PNP.GuerrieriPR17ShufflingConfluenceCore
open PNP.GuerrieriPR17ParallelSequentializationCore

/-! ## Section 1: Standard Sequences (`Defs 4.1-4.2`, `Rem 4.3`, `Lem 4.5`) -/

/-- Nonempty finite reduction chain `[M_0, ..., M_n]` where each adjacent pair satisfies `R`. -/
inductive StepChain (R : Term -> Term -> Prop) : List Term -> Prop where
  | single (M : Term) : StepChain R [M]
  | cons {M N : Term} {rest : List Term} :
      R M N -> StepChain R (N :: rest) -> StepChain R (M :: N :: rest)

/-- Endpoints predicate: `s` begins at `M` and ends at `M'`. -/
def SeqEnds (s : List Term) (M M' : Term) : Prop :=
  s.head? = some M /\ s.getLast? = some M'

/-- Every `StepChain` is nonempty. -/
theorem StepChain.ne_nil {R : Term -> Term -> Prop} {s : List Term} (h : StepChain R s) :
    Not (s = []) := by
  cases h <;> intro hc <;> cases hc

/-- `SeqEnds s M M'` implies `s` is nonempty. -/
theorem SeqEnds.ne_nil {s : List Term} {M M' : Term} (h : SeqEnds s M M') : Not (s = []) := by
  intro hc
  rw [hc] at h
  cases h.1

/-- Left `head?` across list append when the left list is nonempty. -/
theorem head?_append_of_ne_nil {xs ys : List Term} (hne : Not (xs = [])) :
    (xs ++ ys).head? = xs.head? := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

/-- Right `getLast?` across list append when the right list is nonempty. -/
theorem getLast?_append_of_ne_nil {xs ys : List Term} (hne : Not (ys = [])) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact False.elim (hne rfl)
      | cons b bs => rfl
    | cons b bs =>
      change (a :: (b :: bs ++ ys)).getLast? = ys.getLast?
      have h1 : (a :: (b :: bs ++ ys)).getLast? = (b :: bs ++ ys).getLast? := rfl
      rw [h1]
      exact ih

/-- Any nonempty list has a `some` last element. -/
theorem exists_getLast?_of_ne_nil {s : List Term} (hne : Not (s = [])) :
    exists x, s.getLast? = some x := by
  induction s with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact Exists.intro a rfl
    | cons b bs =>
      have hne' : Not (b :: bs = []) := by intro h; cases h
      exact ih hne'

/-- Any nonempty list decomposes as `init ++ [last]`. -/
theorem exists_init_snoc_of_ne_nil {s : List Term} (hne : Not (s = [])) :
    exists init last, s = init ++ [last] := by
  induction s with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact Exists.intro [] (Exists.intro a rfl)
    | cons b bs =>
      cases ih (by intro h; cases h) with
      | intro init h1 =>
        cases h1 with
        | intro last h2 =>
          exact Exists.intro (a :: init) (Exists.intro last (by rw [h2]; rfl))

/-- `head?` of a singleton-snoc list `[M]` or `xs ++ [M]`. -/
theorem head?_cons_append (a : Term) (xs ys : List Term) :
    (a :: xs ++ ys).head? = some a := rfl

/-- `getLast?` of `xs ++ [M]` equals `some M`. -/
theorem getLast?_append_singleton (xs : List Term) (M : Term) :
    (xs ++ [M]).getLast? = some M := by
  have hne : Not ([M] = []) := by intro h; cases h
  rw [getLast?_append_of_ne_nil hne]
  rfl

/-- `head?` commutes with `List.map`. -/
theorem head?_map (f : Term -> Term) (s : List Term) :
    (s.map f).head? = s.head?.map f := by
  cases s <;> rfl

/-- `getLast?` commutes with `List.map`. -/
theorem getLast?_map (f : Term -> Term) (s : List Term) :
    (s.map f).getLast? = s.getLast?.map f := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      change (f a :: (b :: bs).map f).getLast? = (a :: b :: bs).getLast?.map f
      have hm : Not ((b :: bs).map f = []) := by intro h; cases h
      have h1 : (f a :: (b :: bs).map f).getLast? = ((b :: bs).map f).getLast? := by
        cases h : (b :: bs).map f with
        | nil => exact False.elim (hm h)
        | cons _ _ => rfl
      have h2 : (a :: b :: bs).getLast? = (b :: bs).getLast? := rfl
      rw [h1, h2]
      exact ih

/-- Decompose a list with `head? = some x` as `x :: tail`. -/
theorem list_eq_cons_of_head? {s : List Term} {x : Term} (h : s.head? = some x) :
    exists tail, s = x :: tail := by
  cases s with
  | nil => cases h
  | cons a rest =>
    injection h with hEq
    subst hEq
    exact Exists.intro rest rfl

/-- Decompose a list with `getLast? = some x` as `init ++ [x]`. -/
theorem list_eq_init_snoc_of_getLast? {s : List Term} {x : Term} (h : s.getLast? = some x) :
    exists init, s = init ++ [x] := by
  induction s generalizing x with
  | nil => cases h
  | cons a rest ih =>
    cases rest with
    | nil =>
      injection h with hEq
      subst hEq
      exact Exists.intro [] rfl
    | cons b bs =>
      have h1 : (a :: b :: bs).getLast? = (b :: bs).getLast? := rfl
      rw [h1] at h
      cases ih h with
      | intro init hinit =>
        exact Exists.intro (a :: init) (by rw [hinit]; rfl)

/-- Monotonicity of `StepChain` under relation inclusion. -/
theorem StepChain.mono {R S : Term -> Term -> Prop} (hsub : forall x y, R x y -> S x y)
    {s : List Term} (h : StepChain R s) : StepChain S s := by
  induction h with
  | single M => exact .single M
  | cons hxy _ ih => exact .cons (hsub _ _ hxy) ih

/-- Splicing two `StepChain R` lists at a shared junction term `mid`. -/
theorem StepChain.append {R : Term -> Term -> Prop} {p : List Term} {mid : Term} {q : List Term}
    (hp : StepChain R (p ++ [mid])) (hq : StepChain R (mid :: q)) :
    StepChain R (p ++ mid :: q) := by
  induction p generalizing mid with
  | nil => exact hq
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases hp with
      | cons ham _ => exact .cons ham hq
    | cons b bs =>
      cases hp with
      | cons hab hrest => exact .cons hab (ih hrest hq)

/-- Appending one `R`-step at the end of a `StepChain R`. -/
theorem StepChain.snoc {R : Term -> Term -> Prop} {s : List Term} {b c : Term}
    (hs : StepChain R s) (hlast : s.getLast? = some b) (hbc : R b c) :
    StepChain R (s ++ [c]) := by
  cases list_eq_init_snoc_of_getLast? hlast with
  | intro init hinit =>
    rw [hinit]
    rw [hinit] at hs
    rw [List.append_assoc]
    exact StepChain.append hs (.cons hbc (.single c))

/-- Mapping a function `f` preserving `R`-steps into `S`-steps across a `StepChain` under a
list-membership invariant `P`. -/
theorem StepChain.map_of_mem {R S : Term -> Term -> Prop} {P : Term -> Prop} (f : Term -> Term)
    (hf : forall x y, P x -> R x y -> S (f x) (f y)) {s : List Term} (h : StepChain R s)
    (hP : forall x, List.Mem x s -> P x) : StepChain S (s.map f) := by
  induction h with
  | single M => exact .single (f M)
  | cons hxy _ ih =>
    exact .cons (hf _ _ (hP _ (.head _)) hxy) (ih (fun t ht => hP t (.tail _ ht)))

/-- Mapping a function `f` preserving `R`-steps into `S`-steps across a `StepChain`. -/
theorem StepChain.map {R S : Term -> Term -> Prop} (f : Term -> Term)
    (hf : forall x y, R x y -> S (f x) (f y)) {s : List Term} (h : StepChain R s) :
    StepChain S (s.map f) :=
  h.map_of_mem (P := fun _ => True) f (fun x y _ hxy => hf x y hxy) (fun _ _ => trivial)

/-- Extracting a `RedStar R` derivation from `StepChain R` and `SeqEnds`. -/
theorem StepChain.toRedStar {R : Term -> Term -> Prop} {s : List Term} {M M' : Term}
    (h : StepChain R s) (he : SeqEnds s M M') :
    Huet80AbstractRewritingCore.RedStar R M M' := by
  induction h generalizing M M' with
  | single A =>
    cases he.1
    cases he.2
    exact .refl A
  | @cons A B rest hab _ ih =>
    have hA : A = M := by
      cases he.1
      rfl
    subst hA
    have hlast : (B :: rest).getLast? = some M' := by
      have h2 := he.2
      cases rest with
      | nil => exact h2
      | cons _ _ => exact h2
    exact Huet80AbstractRewritingCore.RedStar.head hab (ih (And.intro rfl hlast))

/-- Building a `StepChain R` witnessing a `RedStar R M M'` derivation. -/
theorem redStar_to_stepChain {R : Term -> Term -> Prop} {M M' : Term}
    (h : Huet80AbstractRewritingCore.RedStar R M M') :
    exists s, StepChain R s /\ SeqEnds s M M' := by
  induction h with
  | refl => exact Exists.intro [M] (And.intro (.single M) (And.intro rfl rfl))
  | @tail B C hAB hBC ih =>
    cases ih with
    | intro s hs =>
      refine Exists.intro (s ++ [C]) (And.intro (hs.1.snoc hs.2.2 hBC) ?_)
      exact And.intro (by rw [head?_append_of_ne_nil hs.1.ne_nil]; exact hs.2.1)
        (getLast?_append_singleton s C)

/-- Propagating an invariant `P` along a `StepChain R` from its head element. -/
theorem StepChain.forall_mem_of_head {R : Term -> Term -> Prop} {P : Term -> Prop}
    (hstep : forall x y, R x y -> P x -> P y) {s : List Term} (hs : StepChain R s)
    {M : Term} (hhead : s.head? = some M) (hPM : P M) :
    forall t, List.Mem t s -> P t := by
  induction hs generalizing M with
  | single A =>
    injection hhead with hEq
    subst hEq
    intro t ht
    cases ht with
    | head _ => exact hPM
    | tail _ hnil => cases hnil
  | @cons A B rest hAB _ ih =>
    injection hhead with hEq
    subst hEq
    intro t ht
    cases ht with
    | head _ => exact hPM
    | tail _ hmem => exact ih rfl (hstep A B hAB hPM) t hmem

/-- **Definition 4.1 (Standard Head Sequence):** A nonempty sequence `[M_0, ..., M_k, ..., M_m]`
where `HeadBetaVStep` transitions precede all `HeadSigmaStep` transitions. -/
inductive StandardHeadSeq : List Term -> Prop where
  | sigma {s : List Term} : StepChain HeadSigmaStep s -> StandardHeadSeq s
  | consBeta {M N : Term} {rest : List Term} :
      HeadBetaVStep M N -> StandardHeadSeq (N :: rest) -> StandardHeadSeq (M :: N :: rest)

/-- A single term forms a trivial `StandardHeadSeq`. -/
theorem StandardHeadSeq.single (M : Term) : StandardHeadSeq [M] :=
  .sigma (.single M)

/-- Every `StandardHeadSeq` is nonempty. -/
theorem StandardHeadSeq.ne_nil {s : List Term} (h : StandardHeadSeq s) : Not (s = []) := by
  cases h with
  | sigma hc => exact hc.ne_nil
  | consBeta _ _ => intro hc; cases hc

/-- Combine a `StepChain HeadBetaVStep (p ++ [mid])` and `StepChain HeadSigmaStep (mid :: q)`
into a `StandardHeadSeq (p ++ mid :: q)`. -/
theorem StandardHeadSeq.of_beta_sigma {p : List Term} {mid : Term} {q : List Term}
    (hb : StepChain HeadBetaVStep (p ++ [mid])) (hs : StepChain HeadSigmaStep (mid :: q)) :
    StandardHeadSeq (p ++ mid :: q) := by
  induction p generalizing mid with
  | nil => exact .sigma hs
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases hb with
      | cons ham _ => exact .consBeta ham (.sigma hs)
    | cons b bs =>
      cases hb with
      | cons hab hrest => exact .consBeta hab (ih hrest hs)

/-- Every `StandardHeadSeq` is a `StepChain HeadVStep`. -/
theorem StandardHeadSeq.toStepChain {s : List Term} (h : StandardHeadSeq s) :
    StepChain HeadVStep s := by
  induction h with
  | sigma hc => exact hc.mono (fun _ _ hs => Or.inr hs)
  | consBeta hb _ ih => exact .cons (Or.inl hb) ih

/-- Split any `StandardHeadSeq` into `HeadBetaVStar` followed by `HeadSigmaStar`. -/
theorem StandardHeadSeq.split {s : List Term} {M M' : Term}
    (h : StandardHeadSeq s) (he : SeqEnds s M M') :
    exists K, HeadBetaVStar M K /\ HeadSigmaStar K M' := by
  induction h generalizing M with
  | sigma hc =>
    exact Exists.intro M (And.intro (.refl M) (hc.toRedStar he))
  | @consBeta A B rest hb _ ih =>
    have hA : A = M := by
      cases he.1
      rfl
    subst hA
    have hlast : (B :: rest).getLast? = some M' := by
      have h2 := he.2
      cases rest with
      | nil => exact h2
      | cons _ _ => exact h2
    cases ih (And.intro rfl hlast) with
    | intro K hK =>
      exact Exists.intro K (And.intro (.head hb hK.1) hK.2)

mutual
  /-- **Definition 4.2(1) (Standard Sequence):** A `StandardHeadSeq` concatenated at its final
  term with a `StandardInnerSeq`. -/
  inductive StandardSeq : List Term -> Prop where
    | headInner (hPrefix : List Term) (mid : Term) (iTail : List Term) :
        StandardHeadSeq (hPrefix ++ [mid]) ->
        StandardInnerSeq (mid :: iTail) ->
        StandardSeq (hPrefix ++ mid :: iTail)

  /-- **Definition 4.2(2)-(5) (Standard Inner Sequence):** Non-head `v`-reduction sequences
  ordered left-to-right on term structure. -/
  inductive StandardInnerSeq : List Term -> Prop where
    | single (M : Term) : StandardInnerSeq [M]
    | lam (s : List Term) : StandardSeq s -> StandardInnerSeq (s.map Term.lam)
    | appVal (vsInit : List Term) (Vh M0 : Term) (msTail : List Term) :
        (forall v, List.Mem v (vsInit ++ [Vh]) -> IsVal v) ->
        StandardSeq (vsInit ++ [Vh]) ->
        StandardInnerSeq (M0 :: msTail) ->
        StandardInnerSeq
          (vsInit.map (fun v => .app v M0) ++ (M0 :: msTail).map (fun m => .app Vh m))
    | appNonVal (msInit : List Term) (Mm L0 : Term) (lsTail : List Term) :
        (forall M0, (msInit ++ [Mm]).head? = some M0 -> Not (IsVal M0)) ->
        StandardInnerSeq (msInit ++ [Mm]) ->
        StandardSeq (L0 :: lsTail) ->
        StandardInnerSeq
          (msInit.map (fun m => .app m L0) ++ (L0 :: lsTail).map (fun l => .app Mm l))
end

/-- Existence of a `StandardHeadSeq` from `M` to `M'`. -/
def StdHead (M M' : Term) : Prop :=
  exists s, StandardHeadSeq s /\ SeqEnds s M M'

/-- Existence of a `StandardSeq` from `M` to `M'`. -/
def StdSeq (M M' : Term) : Prop :=
  exists s, StandardSeq s /\ SeqEnds s M M'

/-- Existence of a `StandardInnerSeq` from `M` to `M'`. -/
def StdInner (M M' : Term) : Prop :=
  exists s, StandardInnerSeq s /\ SeqEnds s M M'

/-- Last element of `xs ++ [x]` is a member of `xs ++ [x]`. -/
theorem mem_append_singleton (xs : List Term) (x : Term) : List.Mem x (xs ++ [x]) := by
  induction xs with
  | nil => exact .head _
  | cons _ _ ih => exact .tail _ ih

/-- Every `VStep` out of a value is an `IntVStep`. -/
theorem vStep_to_intVStep_of_isVal {V V' : Term} (hV : IsVal V) (h : VStep V V') :
    IntVStep V V' :=
  vStep_not_head_to_int h (fun hh => hh.not_of_isVal hV)

/-- **Remark 4.3 (Mutual Step-Chain Extraction):** Every adjacent step of a `StandardSeq` is a
`VStep`, and every adjacent step of a `StandardInnerSeq` is an `IntVStep`. -/
theorem standardSeq_and_inner_to_stepChain :
    (forall s, StandardSeq s -> StepChain VStep s) /\
    (forall s, StandardInnerSeq s -> StepChain IntVStep s) := by
  refine And.intro
    (fun s h => StandardSeq.rec (motive_1 := fun s _ => StepChain VStep s)
      (motive_2 := fun s _ => StepChain IntVStep s) ?_ ?_ ?_ ?_ ?_ h)
    (fun s h => StandardInnerSeq.rec (motive_1 := fun s _ => StepChain VStep s)
      (motive_2 := fun s _ => StepChain IntVStep s) ?_ ?_ ?_ ?_ ?_ h)
  all_goals
    first
    | exact fun hPrefix mid iTail hh _ ih =>
        StepChain.append (hh.toStepChain.mono (fun _ _ hx => hx.toVStep))
          (ih.mono (fun _ _ hx => hx.toVStep))
    | exact fun M => .single M
    | exact fun s _ ih => ih.map Term.lam (fun _ _ hx => .lam hx)
    | exact fun vsInit Vh M0 msTail hVals _ _ ihVs ihMs => by
        have hm : StepChain IntVStep (vsInit ++ [Vh]) := by
          have hAux : forall xs, StepChain VStep xs -> (forall v, List.Mem v xs -> IsVal v) ->
              StepChain IntVStep xs := by
            intro xs hxs hmem
            induction hxs with
            | single A => exact .single A
            | cons hAB _ ih =>
              exact .cons (vStep_to_intVStep_of_isVal (hmem _ (.head _)) hAB)
                (ih (fun x hx => hmem x (.tail _ hx)))
          exact hAux (vsInit ++ [Vh]) ihVs hVals
        have hL : StepChain IntVStep (vsInit.map (fun v => .app v M0) ++ [.app Vh M0]) := by
          have hMap := hm.map_of_mem (P := IsVal) (S := IntVStep) (fun v => Term.app v M0)
            (fun _ _ ha hab => IntVStep.appValL ha hab) hVals
          simpa [List.map_append] using hMap
        have hVh : IsVal Vh := hVals Vh (mem_append_singleton vsInit Vh)
        have hR : StepChain IntVStep (.app Vh M0 :: msTail.map (fun m => .app Vh m)) :=
          ihMs.map (fun m => Term.app Vh m) (fun _ _ hm => .appValR hVh hm)
        exact StepChain.append hL hR
    | exact fun msInit Mm L0 lsTail hNonVal _ _ ihMs ihLs => by
        have hMemNotVal : forall m, List.Mem m (msInit ++ [Mm]) -> Not (IsVal m) := by
          cases hHead : (msInit ++ [Mm]).head? with
          | none =>
            have hne : Not (msInit ++ [Mm] = []) := ihMs.ne_nil
            cases msInit <;> cases hHead
          | some M0 =>
            exact ihMs.forall_mem_of_head (fun _ _ hstep hnot hn => hnot (hstep.isVal_iff.mpr hn))
              hHead (hNonVal M0 hHead)
        have hL : StepChain IntVStep (msInit.map (fun m => .app m L0) ++ [.app Mm L0]) := by
          have hMap := ihMs.map_of_mem (P := fun m => Not (IsVal m)) (S := IntVStep)
            (fun m => Term.app m L0) (fun _ _ hm hstep => IntVStep.appNonValL hm hstep)
            hMemNotVal
          simpa [List.map_append] using hMap
        have hMm : Not (IsVal Mm) := hMemNotVal Mm (mem_append_singleton msInit Mm)
        have hR : StepChain IntVStep (.app Mm L0 :: lsTail.map (fun l => .app Mm l)) :=
          ihLs.map (fun l => Term.app Mm l) (fun _ _ hl => .appNonValR hMm hl)
        exact StepChain.append hL hR

/-- **Remark 4.3 (`StandardSeq` -> `VStar`):** Every `StandardSeq` witnesses a `VStar` reduction. -/
theorem StandardSeq.toVStar {s : List Term} {M M' : Term}
    (h : StandardSeq s) (he : SeqEnds s M M') : VStar M M' :=
  (standardSeq_and_inner_to_stepChain.1 s h).toRedStar he

/-- **Remark 4.3 (`StandardInnerSeq` -> `IntVStar`):** Every `StandardInnerSeq` witnesses an
`IntVStar` reduction. -/
theorem StandardInnerSeq.toIntVStar {s : List Term} {M M' : Term}
    (h : StandardInnerSeq s) (he : SeqEnds s M M') : IntVStar M M' :=
  (standardSeq_and_inner_to_stepChain.2 s h).toRedStar he

/-- Every `StandardSeq` is nonempty. -/
theorem StandardSeq.ne_nil {s : List Term} (h : StandardSeq s) : Not (s = []) :=
  (standardSeq_and_inner_to_stepChain.1 s h).ne_nil

/-- Every `StandardInnerSeq` is nonempty. -/
theorem StandardInnerSeq.ne_nil {s : List Term} (h : StandardInnerSeq s) : Not (s = []) :=
  (standardSeq_and_inner_to_stepChain.2 s h).ne_nil

/-- **Lemma 4.5(1):** Every `StandardInnerSeq` is a `StandardSeq`. -/
theorem lem45_inner_to_std {s : List Term} (h : StandardInnerSeq s) : StandardSeq s := by
  cases hs : s with
  | nil => exact False.elim (h.ne_nil hs)
  | cons mid iTail =>
    rw [hs] at h
    exact .headInner [] mid iTail (.single mid) h

/-- **Lemma 4.5(2):** Every `StandardHeadSeq` is a `StandardSeq`. -/
theorem lem45_head_to_std {s : List Term} (h : StandardHeadSeq s) : StandardSeq s := by
  cases exists_init_snoc_of_ne_nil h.ne_nil with
  | intro init h1 =>
    cases h1 with
    | intro last h2 =>
      rw [h2]
      rw [h2] at h
      exact .headInner init last [] h (.single last)

/-- **Lemma 4.5(3):** Every singleton list `[N]` is a `StandardSeq`. -/
theorem lem45_singleton (N : Term) : StandardSeq [N] :=
  lem45_inner_to_std (.single N)

/-- **Lemma 4.5 (Value Equivalence):** Any sequence consisting solely of values is a `StandardSeq`
if and only if it is a `StandardInnerSeq`. -/
theorem lem45_std_iff_inner_of_vals {s : List Term}
    (hVals : forall v, List.Mem v s -> IsVal v) :
    StandardSeq s <-> StandardInnerSeq s := by
  have hNoHead : forall xs, StandardHeadSeq xs ->
      forall a rest, Not (rest = []) -> xs = a :: rest -> IsVal a -> False := by
    intro xs hxs
    cases hxs with
    | sigma hc =>
      cases hc with
      | single _ =>
        intro a rest hne heq _
        injection heq with _ hrest
        exact hne hrest.symm
      | cons hsig _ =>
        intro a rest _ heq ha
        injection heq with hEq
        subst hEq
        exact hsig.not_of_isVal ha
    | consBeta hbeta _ =>
      intro a rest _ heq ha
      injection heq with hEq
      subst hEq
      exact hbeta.not_of_isVal ha
  constructor
  { intro h
    cases h with
    | headInner hPrefix mid iTail hh hi =>
      cases hPrefix with
      | nil => exact hi
      | cons a rest =>
        exact False.elim (hNoHead _ hh a (rest ++ [mid])
          (by cases rest <;> intro hc <;> cases hc) rfl (hVals a (.head _))) }
  { exact lem45_inner_to_std }

/-- Build a `StdHead` sequence from `HeadBetaVStar` followed by `HeadSigmaStar`. -/
theorem StdHead.of_beta_sigma {M K N : Term} (hb : HeadBetaVStar M K) (hs : HeadSigmaStar K N) :
    StdHead M N := by
  cases redStar_to_stepChain hb with
  | intro sb hsb =>
    cases redStar_to_stepChain hs with
    | intro ss hss =>
      cases list_eq_init_snoc_of_getLast? hsb.2.2 with
      | intro p hp =>
        cases list_eq_cons_of_head? hss.2.1 with
        | intro q hq =>
          have hb' : StepChain HeadBetaVStep (p ++ [K]) := by rw [<- hp]; exact hsb.1
          have hs' : StepChain HeadSigmaStep (K :: q) := by rw [<- hq]; exact hss.1
          refine Exists.intro (p ++ K :: q) (And.intro (.of_beta_sigma hb' hs') ?_)
          have hneL : Not (p ++ [K] = []) := by rw [<- hp]; exact hsb.1.ne_nil
          have hneR : Not (K :: q = []) := by intro hc; cases hc
          refine And.intro ?_ ?_
          { have heq : (p ++ K :: q).head? = (p ++ [K]).head? := by
              cases p <;> rfl
            rw [heq, <- hp]
            exact hsb.2.1 }
          { rw [getLast?_append_of_ne_nil hneR, <- hq]
            exact hss.2.2 }

/-- Splice `StdHead M mid` and `StdInner mid M'` into `StdSeq M M'`. -/
theorem StdSeq.of_head_inner {M mid M' : Term} (hh : StdHead M mid) (hi : StdInner mid M') :
    StdSeq M M' := by
  cases hh with
  | intro s1 hs1 =>
    cases hi with
    | intro s2 hs2 =>
      cases list_eq_init_snoc_of_getLast? hs1.2.2 with
      | intro p hp =>
        cases list_eq_cons_of_head? hs2.2.1 with
        | intro q hq =>
          have h1 : StandardHeadSeq (p ++ [mid]) := by rw [<- hp]; exact hs1.1
          have h2 : StandardInnerSeq (mid :: q) := by rw [<- hq]; exact hs2.1
          refine Exists.intro (p ++ mid :: q) (And.intro (.headInner p mid q h1 h2) ?_)
          have hneR : Not (mid :: q = []) := by intro hc; cases hc
          refine And.intro ?_ ?_
          { have heq : (p ++ mid :: q).head? = (p ++ [mid]).head? := by
              cases p <;> rfl
            rw [heq, <- hp]
            exact hs1.2.1 }
          { rw [getLast?_append_of_ne_nil hneR, <- hq]
            exact hs2.2.2 }

/-- Reflexivity of `StdInner`. -/
theorem StdInner.refl (M : Term) : StdInner M M :=
  Exists.intro [M] (And.intro (.single M) (And.intro rfl rfl))

/-- Lift `StdInner` to `StdSeq` (`Lemma 4.5`). -/
theorem StdInner.toStdSeq {M M' : Term} (h : StdInner M M') : StdSeq M M' := by
  cases h with
  | intro s hs => exact Exists.intro s (And.intro (lem45_inner_to_std hs.1) hs.2)

/-- Lift `StdHead` to `StdSeq` (`Lemma 4.5`). -/
theorem StdHead.toStdSeq {M M' : Term} (h : StdHead M M') : StdSeq M M' := by
  cases h with
  | intro s hs => exact Exists.intro s (And.intro (lem45_head_to_std hs.1) hs.2)

/-- Congruence of `StdInner` under `lam` from `StdSeq`. -/
theorem StdInner.lam {M M' : Term} (h : StdSeq M M') : StdInner (.lam M) (.lam M') := by
  cases h with
  | intro s hs =>
    refine Exists.intro (s.map Term.lam) (And.intro (.lam s hs.1) ?_)
    refine And.intro ?_ ?_
    { rw [head?_map, hs.2.1]; rfl }
    { rw [getLast?_map, hs.2.2]; rfl }

/-- Congruence of `StdInner` in applications with value function (`Def 4.2(4)`). -/
theorem StdInner.appVal {V V' M M' : Term} (hV : IsVal V)
    (hVs : StdSeq V V') (hMs : StdInner M M') : StdInner (.app V M) (.app V' M') := by
  cases hVs with
  | intro vs hvs =>
    cases hMs with
    | intro ms hms =>
      have hMemVals : forall v, List.Mem v vs -> IsVal v :=
        (standardSeq_and_inner_to_stepChain.1 vs hvs.1).forall_mem_of_head
          (fun _ _ hstep hv => hstep.preserves_isVal hv) hvs.2.1 hV
      cases list_eq_init_snoc_of_getLast? hvs.2.2 with
      | intro vsInit hvsInit =>
        cases list_eq_cons_of_head? hms.2.1 with
        | intro msTail hmsTail =>
          have hVals' : forall v, List.Mem v (vsInit ++ [V']) -> IsVal v := by
            rw [<- hvsInit]; exact hMemVals
          have hvs' : StandardSeq (vsInit ++ [V']) := by rw [<- hvsInit]; exact hvs.1
          have hms' : StandardInnerSeq (M :: msTail) := by rw [<- hmsTail]; exact hms.1
          refine Exists.intro
            (vsInit.map (fun v => .app v M) ++ (M :: msTail).map (fun m => .app V' m))
            (And.intro (.appVal vsInit V' M msTail hVals' hvs' hms') ?_)
          have hneR : Not ((M :: msTail).map (fun m => Term.app V' m) = []) := by
            intro hc; cases hc
          refine And.intro ?_ ?_
          { cases vsInit with
            | nil =>
              have hEq : [V'] = vs := hvsInit.symm
              have hVeq : V' = V := by
                have h1 := hvs.2.1
                rw [<- hEq] at h1
                injection h1
              rw [hVeq]
              rfl
            | cons v0 rest =>
              have hEq : v0 :: (rest ++ [V']) = vs := hvsInit.symm
              have hVeq : v0 = V := by
                have h1 := hvs.2.1
                rw [<- hEq] at h1
                injection h1
              rw [hVeq]
              rfl }
          { rw [getLast?_append_of_ne_nil hneR, getLast?_map]
            have hLast : (M :: msTail).getLast? = some M' := by rw [<- hmsTail]; exact hms.2.2
            rw [hLast]
            rfl }

/-- Congruence of `StdInner` in applications with non-value function (`Def 4.2(5)`). -/
theorem StdInner.appNonVal {M M' L L' : Term} (hM : Not (IsVal M))
    (hMs : StdInner M M') (hLs : StdSeq L L') : StdInner (.app M L) (.app M' L') := by
  cases hMs with
  | intro ms hms =>
    cases hLs with
    | intro ls hls =>
      cases list_eq_init_snoc_of_getLast? hms.2.2 with
      | intro msInit hmsInit =>
        cases list_eq_cons_of_head? hls.2.1 with
        | intro lsTail hlsTail =>
          have hNonVal : forall M0, (msInit ++ [M']).head? = some M0 -> Not (IsVal M0) := by
            intro M0 hhead
            rw [<- hmsInit, hms.2.1] at hhead
            injection hhead with hEq
            subst hEq
            exact hM
          have hms' : StandardInnerSeq (msInit ++ [M']) := by rw [<- hmsInit]; exact hms.1
          have hls' : StandardSeq (L :: lsTail) := by rw [<- hlsTail]; exact hls.1
          refine Exists.intro
            (msInit.map (fun m => .app m L) ++ (L :: lsTail).map (fun l => .app M' l))
            (And.intro (.appNonVal msInit M' L lsTail hNonVal hms' hls') ?_)
          have hneR : Not ((L :: lsTail).map (fun l => Term.app M' l) = []) := by
            intro hc; cases hc
          refine And.intro ?_ ?_
          { cases msInit with
            | nil =>
              have hEq : [M'] = ms := hmsInit.symm
              have hMeq : M' = M := by
                have h1 := hms.2.1
                rw [<- hEq] at h1
                injection h1
              rw [hMeq]
              rfl
            | cons m0 rest =>
              have hEq : m0 :: (rest ++ [M']) = ms := hmsInit.symm
              have hMeq : m0 = M := by
                have h1 := hms.2.1
                rw [<- hEq] at h1
                injection h1
              rw [hMeq]
              rfl }
          { rw [getLast?_append_of_ne_nil hneR, getLast?_map]
            have hLast : (L :: lsTail).getLast? = some L' := by rw [<- hlsTail]; exact hls.2.2
            rw [hLast]
            rfl }

/-! ## Section 2: Weak Standardization (`Thm 4.6`) and Concrete Witnesses (`Exs 4.4, 4.7, 4.8`) -/

/-- Decompose `IntVStar (.app A B) (.app A' B')` when `IsVal A` into `IntVStar A A'` and
`IntVStar B B'`. -/
theorem IntVStar.split_app_of_isVal {A B A' B' : Term} (hA : IsVal A)
    (h : IntVStar (.app A B) (.app A' B')) :
    IntVStar A A' /\ IntVStar B B' := by
  have hAux : forall X Y, IntVStar X Y -> forall A0 B0 A1 B1,
      X = .app A0 B0 -> Y = .app A1 B1 -> IsVal A0 ->
      IntVStar A0 A1 /\ IntVStar B0 B1 := by
    intro X Y hxy
    induction hxy with
    | refl =>
      intro A0 B0 A1 B1 hX hY _
      rw [hX] at hY
      injection hY with h1 h2
      subst h1
      subst h2
      exact And.intro (.refl _) (.refl _)
    | @tail Y Z hXY hYZ ih =>
      intro A0 B0 A1 B1 hX hY hA0
      subst hX
      subst hY
      have hNotY : Not (IsVal Y) := fun hy => not_isVal_app A1 B1 (hYZ.isVal_iff.mp hy)
      cases Y with
      | var _ => exact False.elim (hNotY (isVal_var _))
      | lam _ => exact False.elim (hNotY (isVal_lam _))
      | app Y1 Y2 =>
        have hSplit := ih A0 B0 Y1 Y2 rfl rfl hA0
        have hY1 : IsVal Y1 := (IntVStar.isVal_iff hSplit.1).mp hA0
        cases hYZ with
        | appValL _ hstep => exact And.intro (.tail hSplit.1 hstep) hSplit.2
        | appValR _ hstep => exact And.intro hSplit.1 (.tail hSplit.2 hstep)
        | appNonValL hNot _ => exact False.elim (hNot hY1)
        | appNonValR hNot _ => exact False.elim (hNot hY1)
  exact hAux (.app A B) (.app A' B') h A B A' B' rfl rfl hA

/-- Decompose `IntVStar (.app A B) (.app A' B')` when `Not (IsVal A)` into `IntVStar A A'` and
`VStar B B'`. -/
theorem IntVStar.split_app_of_not_isVal {A B A' B' : Term} (hA : Not (IsVal A))
    (h : IntVStar (.app A B) (.app A' B')) :
    IntVStar A A' /\ VStar B B' := by
  have hAux : forall X Y, IntVStar X Y -> forall A0 B0 A1 B1,
      X = .app A0 B0 -> Y = .app A1 B1 -> Not (IsVal A0) ->
      IntVStar A0 A1 /\ VStar B0 B1 := by
    intro X Y hxy
    induction hxy with
    | refl =>
      intro A0 B0 A1 B1 hX hY _
      rw [hX] at hY
      injection hY with h1 h2
      subst h1
      subst h2
      exact And.intro (.refl _) (.refl _)
    | @tail Y Z hXY hYZ ih =>
      intro A0 B0 A1 B1 hX hY hA0
      subst hX
      subst hY
      have hNotY : Not (IsVal Y) := fun hy => not_isVal_app A1 B1 (hYZ.isVal_iff.mp hy)
      cases Y with
      | var _ => exact False.elim (hNotY (isVal_var _))
      | lam _ => exact False.elim (hNotY (isVal_lam _))
      | app Y1 Y2 =>
        have hSplit := ih A0 B0 Y1 Y2 rfl rfl hA0
        have hNotY1 : Not (IsVal Y1) := fun hy1 => hA0 ((IntVStar.isVal_iff hSplit.1).mpr hy1)
        cases hYZ with
        | appValL hVal _ => exact False.elim (hNotY1 hVal)
        | appValR hVal _ => exact False.elim (hNotY1 hVal)
        | appNonValL _ hstep => exact And.intro (.tail hSplit.1 hstep) hSplit.2
        | appNonValR _ hstep => exact And.intro hSplit.1 (.tail hSplit.2 hstep)
  exact hAux (.app A B) (.app A' B') h A B A' B' rfl rfl hA

/-- **Theorem 4.6(1) (Head Standardization):** Every `HeadVStar M M'` admits a
`StandardHeadSeq` from `M` to `M'`. -/
theorem thm46_head {M M' : Term} (h : HeadVStar M M') : StdHead M M' := by
  cases headVStar_split h with
  | intro K hK => exact StdHead.of_beta_sigma hK.1 hK.2

/-- **Theorem 4.6(2) (Inner Standardization):** Every `IntVStar M M'` admits a
`StandardInnerSeq` from `M` to `M'`. -/
theorem thm46_inner {M M' : Term} (h : IntVStar M M') : StdInner M M' := by
  induction M' generalizing M with
  | var z =>
    rw [IntVStar.anti_var h]
    exact StdInner.refl (.var z)
  | lam L' ih =>
    cases IntVStar.anti_lam h with
    | intro L hL =>
      rw [hL.1]
      cases thm34_sequentialization hL.2 with
      | intro K hK =>
        cases hK with
        | intro N hN =>
          exact StdInner.lam
            (StdSeq.of_head_inner (StdHead.of_beta_sigma hN.1 hN.2.1) (ih hN.2.2))
  | app N' L' ihN ihL =>
    have hNotM : Not (IsVal M) := fun hm =>
      not_isVal_app N' L' ((IntVStar.isVal_iff h).mp hm)
    cases M with
    | var _ => exact False.elim (hNotM (isVal_var _))
    | lam _ => exact False.elim (hNotM (isVal_lam _))
    | app N L =>
      cases hNv : isValBool N with
      | true =>
        have hNVal : IsVal N := (isValBool_eq_true_iff N).mp hNv
        have hSplit := IntVStar.split_app_of_isVal hNVal h
        exact StdInner.appVal hNVal (ihN hSplit.1).toStdSeq (ihL hSplit.2)
      | false =>
        have hNNotVal : Not (IsVal N) := fun hn =>
          Bool.false_ne_true (hNv.symm.trans ((isValBool_eq_true_iff N).mpr hn))
        have hSplit := IntVStar.split_app_of_not_isVal hNNotVal h
        cases thm34_sequentialization hSplit.2 with
        | intro K hK =>
          cases hK with
          | intro L'' hL'' =>
            have hStdL : StdSeq L L' :=
              StdSeq.of_head_inner (StdHead.of_beta_sigma hL''.1 hL''.2.1) (ihL hL''.2.2)
            exact StdInner.appNonVal hNNotVal (ihN hSplit.1) hStdL

/-- **Theorem 4.6(3) (Weak Standardization):** Every `VStar M M'` admits a `StandardSeq` from
`M` to `M'`. -/
theorem thm46_std {M M' : Term} (h : VStar M M') : StdSeq M M' := by
  cases thm34_sequentialization h with
  | intro L hL =>
    cases hL with
    | intro N hN =>
      exact StdSeq.of_head_inner (StdHead.of_beta_sigma hN.1 hN.2.1) (thm46_inner hN.2.2)

/-- **Theorem 4.6(1)-(3) (Bundled Weak Standardization):** Head, internal, and full
`v`-reduction sequences all admit corresponding standard sequences. -/
theorem thm46_weak_standardization (M M' : Term) :
    (HeadVStar M M' -> StdHead M M') /\
    (IntVStar M M' -> StdInner M M') /\
    (VStar M M' -> StdSeq M M') :=
  And.intro thm46_head (And.intro thm46_inner thm46_std)


/-- A 2-element `StandardHeadSeq [a, b]` witnesses a `HeadVStep a b`. -/
theorem standardHeadSeq_len2 {a b : Term} (h : StandardHeadSeq [a, b]) : HeadVStep a b := by
  have hAux : forall s, StandardHeadSeq s -> s = [a, b] -> HeadVStep a b := by
    intro s hs heq
    cases hs with
    | sigma hc =>
      rw [heq] at hc
      cases hc with
      | cons hsig hrest =>
        cases hrest with
        | single _ => exact Or.inr hsig
    | consBeta hb _ =>
      injection heq with h1 h2
      injection h2 with h3
      subst h1
      subst h3
      exact Or.inl hb
  exact hAux [a, b] h rfl

/-- A 3-element `StandardHeadSeq [a, b, c]` either has two `HeadSigmaStep`s or starts with a
`HeadBetaVStep a b` followed by `HeadVStep b c`. -/
theorem standardHeadSeq_len3 {a b c : Term} (h : StandardHeadSeq [a, b, c]) :
    (HeadSigmaStep a b /\ HeadSigmaStep b c) \/ (HeadBetaVStep a b /\ HeadVStep b c) := by
  have hAux : forall s, StandardHeadSeq s -> s = [a, b, c] ->
      (HeadSigmaStep a b /\ HeadSigmaStep b c) \/ (HeadBetaVStep a b /\ HeadVStep b c) := by
    intro s hs heq
    cases hs with
    | sigma hc =>
      rw [heq] at hc
      cases hc with
      | cons h1 hrest =>
        cases hrest with
        | cons h2 htail =>
          cases htail with
          | single _ => exact Or.inl (And.intro h1 h2)
    | consBeta hb hrest =>
      injection heq with h1 h2
      injection h2 with h2a h2b
      subst h1
      subst h2a
      rw [h2b] at hrest
      exact Or.inr (And.intro hb (standardHeadSeq_len2 hrest))
  exact hAux [a, b, c] h rfl

/-- A 2-element `StandardInnerSeq [a, b]` witnesses an `IntVStep a b`. -/
theorem standardInnerSeq_len2 {a b : Term} (h : StandardInnerSeq [a, b]) : IntVStep a b := by
  have hchain := standardSeq_and_inner_to_stepChain.2 [a, b] h
  cases hchain with
  | cons hab hrest =>
    cases hrest with
    | single _ => exact hab

/-- Case split on any 3-element `StandardSeq [a, b, c]`. -/
theorem standardSeq_len3_cases {a b c : Term} (h : StandardSeq [a, b, c]) :
    StandardInnerSeq [a, b, c] \/
    (HeadVStep a b /\ IntVStep b c) \/
    ((HeadSigmaStep a b /\ HeadSigmaStep b c) \/ (HeadBetaVStep a b /\ HeadVStep b c)) := by
  have hAux : forall s, StandardSeq s -> s = [a, b, c] ->
      StandardInnerSeq [a, b, c] \/
      (HeadVStep a b /\ IntVStep b c) \/
      ((HeadSigmaStep a b /\ HeadSigmaStep b c) \/ (HeadBetaVStep a b /\ HeadVStep b c)) := by
    intro s hs heq
    cases hs with
    | headInner hPrefix mid iTail hh hi =>
      cases hPrefix with
      | nil =>
        simp only [List.nil_append] at heq
        rw [heq] at hi
        exact Or.inl hi
      | cons x xs =>
        cases xs with
        | nil =>
          injection heq with h1 h2
          injection h2 with h3 h4
          subst h1; subst h3; subst h4
          exact Or.inr (Or.inl (And.intro (standardHeadSeq_len2 hh) (standardInnerSeq_len2 hi)))
        | cons y ys =>
          cases ys with
          | nil =>
            cases iTail with
            | nil =>
              injection heq with h1 h2
              injection h2 with h3 h4
              injection h4 with h5
              subst h1; subst h3; subst h5
              exact Or.inr (Or.inr (standardHeadSeq_len3 hh))
            | cons _ _ => exact absurd (congrArg List.length heq) (by simp)
          | cons _ _ => exact absurd (congrArg List.length heq) (by simp)
  exact hAux [a, b, c] h rfl

/-- Inversion of `StandardInnerSeq [.app M0 L0, .app M1 L1, .app M2 L2]` when `Not (IsVal M0)`:
either the first step keeps `L1 = L0` or the second step keeps `M2 = M0`. -/
theorem standardInnerSeq_appNonVal_len3 {M0 L0 M1 L1 M2 L2 : Term} (hM0 : Not (IsVal M0))
    (h : StandardInnerSeq [.app M0 L0, .app M1 L1, .app M2 L2]) :
    L1 = L0 \/ M2 = M0 := by
  have hAux : forall s, StandardInnerSeq s -> s = [.app M0 L0, .app M1 L1, .app M2 L2] ->
      L1 = L0 \/ M2 = M0 := by
    intro s hs heq
    cases hs with
    | single _ => cases heq
    | lam s0 _ => cases s0 <;> cases heq
    | appVal vsInit Vh X0 msTail hVals _ _ =>
      cases vsInit with
      | nil =>
        have hV0 : IsVal Vh := hVals Vh (.head _)
        injection heq with h0; injection h0 with h0L _; subst h0L; exact False.elim (hM0 hV0)
      | cons v0 _ =>
        have hv0 : IsVal v0 := hVals v0 (.head _)
        injection heq with h0; injection h0 with h0L _; subst h0L; exact False.elim (hM0 hv0)
    | appNonVal msInit Mm X0 lsTail _ _ _ =>
      cases msInit with
      | nil =>
        change (Term.app Mm X0 :: lsTail.map (fun l => Term.app Mm l)) =
          [Term.app M0 L0, Term.app M1 L1, Term.app M2 L2] at heq
        injection heq with h0 hrest; injection h0 with h0L _
        cases lsTail with
        | nil => cases hrest
        | cons _ lrest =>
          cases lrest with
          | nil => cases hrest
          | cons _ lrest2 =>
            cases lrest2 with
            | nil =>
              injection hrest with _ hrest2; injection hrest2 with h2 _; injection h2 with h2L _
              exact Or.inr (h2L.symm.trans h0L)
            | cons _ _ => cases hrest
      | cons m0 msRest =>
        cases msRest with
        | nil =>
          change [Term.app m0 X0, Term.app Mm X0] ++ lsTail.map (fun l => Term.app Mm l) =
            [Term.app M0 L0, Term.app M1 L1, Term.app M2 L2] at heq
          injection heq with h0 hrest; injection h0 with _ h0R
          injection hrest with h1 _; injection h1 with _ h1R
          exact Or.inl (h1R.symm.trans h0R)
        | cons m1 _ =>
          change Term.app m0 X0 :: Term.app m1 X0 :: _ =
            [Term.app M0 L0, Term.app M1 L1, Term.app M2 L2] at heq
          injection heq with h0 hrest; injection h0 with _ h0R
          injection hrest with h1 _; injection h1 with _ h1R
          exact Or.inl (h1R.symm.trans h0R)
  exact hAux [.app M0 L0, .app M1 L1, .app M2 L2] h rfl

/-- Helper: `HeadBetaVStep` out of `(.app (.app (.lam M) N) L)` when `N` is not a value reduces
inside `N`. -/
theorem headBetaVStep_appL_lam_inv {M N L X : Term} (hN : Not (IsVal N))
    (h : HeadBetaVStep (.app (.app (.lam M) N) L) X) :
    exists N', HeadBetaVStep N N' /\ X = .app (.app (.lam M) N') L := by
  have he := h.toEvalVStep
  cases he with
  | appL h1 =>
    cases h1 with
    | betaV _ _ hVN => exact False.elim (hN hVN)
    | appL hlam => exact False.elim (hlam.not_of_isVal (isVal_lam _))
    | appR _ hNstep => exact Exists.intro _ (And.intro (EvalVStep.toHeadBetaVStep hNstep) rfl)
  | appR hV _ => exact False.elim hV

/-- Helper: `HeadVStep` out of `ex44L` cannot reduce the trailing `I I` argument. -/
theorem not_headVStep_ex44_bad1 :
    Not (HeadVStep
      (.app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app omegaTerm idTerm)))
        (.app idTerm idTerm))
      (.app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app omegaTerm idTerm))) idTerm)) := by
  intro h
  rcases h with hb | hs
  { cases headBetaVStep_appL_lam_inv (not_isVal_app _ _) hb with
    | intro N' hN' => cases hN'.2 }
  { have he := hs.toHeadSigmaEval
    dsimp [idTerm, omegaTerm] at he
    cases he with
    | appR hV _ => exact False.elim hV }

/-- **Example 4.4** starting term `L = (lam y. I x) (z (Delta I)) (I I)` with `x = var 0`,
`z = var 1`. -/
def ex44L : Term :=
  .app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app omegaTerm idTerm)))
    (.app idTerm idTerm)

/-- **Example 4.4** non-standard sequence 1, intermediate term `L ->_int (lam y. I x)(z (Delta I)) I`. -/
def ex44Bad1Mid : Term :=
  .app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app omegaTerm idTerm))) idTerm

/-- **Example 4.4** non-standard sequence 1, target term `(lam y. x)(z (Delta I)) I`. -/
def ex44Bad1End : Term :=
  .app (.app (.lam (.var 1)) (.app (.var 1) (.app omegaTerm idTerm))) idTerm

/-- **Example 4.4** non-standard sequence 2, intermediate term after head `sigma_1`. -/
def ex44Bad2Mid : Term :=
  .app (.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm)))
    (.app (.var 1) (.app omegaTerm idTerm))

/-- **Example 4.4** non-standard sequence 2, target term after head `beta_v`. -/
def ex44Bad2End : Term :=
  .app (.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm)))
    (.app (.var 1) (.app idTerm idTerm))

/-- **Example 4.4** long standard sequence step 1: `Delta I ->_bh I I`. -/
def ex44Good1 : Term :=
  .app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app idTerm idTerm)))
    (.app idTerm idTerm)

/-- **Example 4.4** long standard sequence step 2: `I I ->_bh I`. -/
def ex44Good2 : Term :=
  .app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) idTerm)) (.app idTerm idTerm)

/-- **Example 4.4** long standard sequence step 3: root `sigma_1`. -/
def ex44Good3 : Term :=
  .app (.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm))) (.app (.var 1) idTerm)

/-- **Example 4.4** long standard sequence step 4: `I x -> x` under `lam`. -/
def ex44Good4 : Term :=
  .app (.lam (.app (.var 1) (.app idTerm idTerm))) (.app (.var 1) idTerm)

/-- **Example 4.4** long standard sequence step 5: `I I -> I` under `lam`. -/
def ex44Good5 : Term :=
  .app (.lam (.app (.var 1) idTerm)) (.app (.var 1) idTerm)

/-- **Example 4.4 Witness:** Exhibits two non-standard `VStep`-sequences from `ex44L` together
with two valid `StandardSeq`s from `ex44L`. -/
theorem ex44_witness :
    (StepChain VStep [ex44L, ex44Bad1Mid, ex44Bad1End] /\
      Not (StandardSeq [ex44L, ex44Bad1Mid, ex44Bad1End])) /\
    (StepChain VStep [ex44L, ex44Bad2Mid, ex44Bad2End] /\
      Not (StandardSeq [ex44L, ex44Bad2Mid, ex44Bad2End])) /\
    StandardSeq [ex44L, ex44Bad1Mid] /\
    StandardSeq [ex44L, ex44Good1, ex44Good2, ex44Good3, ex44Good4, ex44Good5] := by
  have hb1a : IntVStep ex44L ex44Bad1Mid :=
    .appNonValR (not_isVal_app _ _) (.betaV (.var 0) idTerm (isVal_lam _))
  have hb1b : IntVStep ex44Bad1Mid ex44Bad1End :=
    .appNonValL (not_isVal_app _ _) (.appValL (isVal_lam _) (.lam (.betaV (.var 0) (.var 1) (isVal_var 1))))
  have hNoBad1 : Not (StandardSeq [ex44L, ex44Bad1Mid, ex44Bad1End]) := by
    intro hstd
    rcases standardSeq_len3_cases hstd with hi | hhi | hhh
    { rcases standardInnerSeq_appNonVal_len3 (not_isVal_app _ _) hi with hR | hL
      { exact absurd hR (by decide) }
      { exact absurd hL (by decide) } }
    { exact not_headVStep_ex44_bad1 hhi.1 }
    { rcases hhh with hss | hbs
      { exact not_headVStep_ex44_bad1 (Or.inr hss.1) }
      { exact not_headVStep_ex44_bad1 (Or.inl hbs.1) } }
  have hs2a : HeadSigmaStep ex44L ex44Bad2Mid := by
    have hsh : shift1 (.app idTerm idTerm) = .app idTerm idTerm := by decide
    change HeadSigmaStep (.app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app omegaTerm idTerm)))
        (.app idTerm idTerm))
      (.app (.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm))) (.app (.var 1) (.app omegaTerm idTerm)))
    rw [<- hsh]
    exact .sigma1 (.app idTerm (.var 1)) (.app (.var 1) (.app omegaTerm idTerm)) (.app idTerm idTerm) []
  have hs2b : HeadBetaVStep ex44Bad2Mid ex44Bad2End :=
    .right (isVal_lam _) [] (.right (isVal_var 1) [] (.betaV (.app (.var 0) (.var 0)) idTerm (isVal_lam _) []))
  have hNoBad2 : Not (StandardSeq [ex44L, ex44Bad2Mid, ex44Bad2End]) := by
    intro hstd
    rcases standardSeq_len3_cases hstd with hi | hhi | hhh
    { have h01 : IntVStep ex44L ex44Bad2Mid := by
        cases standardSeq_and_inner_to_stepChain.2 [ex44L, ex44Bad2Mid, ex44Bad2End] hi with
        | cons h1 _ => exact h1
      dsimp [ex44L, ex44Bad2Mid, idTerm, omegaTerm] at h01
      cases h01 }
    { have h12 := hhi.2
      dsimp [ex44Bad2Mid, ex44Bad2End, idTerm, omegaTerm] at h12
      cases h12 with
      | appNonValR hnv _ => exact absurd (isVal_lam _) hnv
      | appValR _ h1 =>
        cases h1 with
        | appNonValR hnv _ => exact absurd (isVal_var 1) hnv
        | appValR _ h2 =>
          cases h2 with
          | appNonValL hnv _ => exact absurd (isVal_lam _) hnv
          | appValL _ h3 => cases h3 with | lam h4 => cases h4 }
    { rcases hhh with hss | hbs
      { have hs2 := hss.2.toHeadSigmaEval
        dsimp [ex44Bad2Mid, ex44Bad2End, idTerm, omegaTerm] at hs2
        cases hs2 with
        | appR _ h1 =>
          cases h1 with
          | appR _ h2 => cases h2 with | appL h3 => cases h3 }
      { have hEq : ex44Bad2Mid = ex44Good1 :=
          hbs.1.det (.appL (.app idTerm idTerm) (.right (isVal_lam _) [] (.right (isVal_var 1) []
            (.betaV (.app (.var 0) (.var 0)) idTerm (isVal_lam _) []))))
        exact absurd hEq (by decide) } }
  have hGoodShort : StandardSeq [ex44L, ex44Bad1Mid] :=
    lem45_inner_to_std (by
      change StandardInnerSeq
        (([].map (fun m => Term.app m (.app idTerm idTerm))) ++
          ([.app idTerm idTerm, idTerm].map (fun l =>
            Term.app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app omegaTerm idTerm))) l)))
      exact .appNonVal [] (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) (.app omegaTerm idTerm)))
        (.app idTerm idTerm) [idTerm]
        (fun M0 hhead => by injection hhead with hEq; rw [<- hEq]; exact not_isVal_app _ _)
        (.single _)
        (lem45_head_to_std (.consBeta (.betaV (.var 0) idTerm (isVal_lam _) []) (.single _))))
  have hGoodLong : StandardSeq [ex44L, ex44Good1, ex44Good2, ex44Good3, ex44Good4, ex44Good5] := by
    have hb01 : HeadBetaVStep ex44L ex44Good1 :=
      .appL _ (.right (isVal_lam _) [] (.right (isVal_var 1) []
        (.betaV (.app (.var 0) (.var 0)) idTerm (isVal_lam _) [])))
    have hb12 : HeadBetaVStep ex44Good1 ex44Good2 :=
      .appL _ (.right (isVal_lam _) [] (.right (isVal_var 1) [] (.betaV (.var 0) idTerm (isVal_lam _) [])))
    have hs23 : HeadSigmaStep ex44Good2 ex44Good3 := by
      have hsh : shift1 (.app idTerm idTerm) = .app idTerm idTerm := by decide
      change HeadSigmaStep (.app (.app (.lam (.app idTerm (.var 1))) (.app (.var 1) idTerm)) (.app idTerm idTerm))
        (.app (.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm))) (.app (.var 1) idTerm))
      rw [<- hsh]
      exact .sigma1 (.app idTerm (.var 1)) (.app (.var 1) idTerm) (.app idTerm idTerm) []
    have hHead : StandardHeadSeq [ex44L, ex44Good1, ex44Good2, ex44Good3] :=
      .consBeta hb01 (.consBeta hb12 (.sigma (.cons hs23 (.single _))))
    have hBodyHead : StandardHeadSeq
        [.app (.app idTerm (.var 1)) (.app idTerm idTerm),
         .app (.var 1) (.app idTerm idTerm), .app (.var 1) idTerm] :=
      .consBeta (.appL _ (.betaV (.var 0) (.var 1) (isVal_var 1) []))
        (.consBeta (.right (isVal_var 1) [] (.betaV (.var 0) idTerm (isVal_lam _) [])) (.single _))
    have hLam : StandardInnerSeq
        [.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm)),
         .lam (.app (.var 1) (.app idTerm idTerm)), .lam (.app (.var 1) idTerm)] :=
      .lam _ (lem45_head_to_std hBodyHead)
    have hInner : StandardInnerSeq [ex44Good3, ex44Good4, ex44Good5] := by
      change StandardInnerSeq
        (([.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm)),
           .lam (.app (.var 1) (.app idTerm idTerm))].map (fun v => Term.app v (.app (.var 1) idTerm))) ++
          ([.app (.var 1) idTerm].map (fun m => Term.app (.lam (.app (.var 1) idTerm)) m)))
      exact .appVal
        [.lam (.app (.app idTerm (.var 1)) (.app idTerm idTerm)), .lam (.app (.var 1) (.app idTerm idTerm))]
        (.lam (.app (.var 1) idTerm)) (.app (.var 1) idTerm) []
        (fun v hv => by
          cases hv with | head => exact isVal_lam _ | tail _ hv1 =>
            cases hv1 with | head => exact isVal_lam _ | tail _ hv2 =>
              cases hv2 with | head => exact isVal_lam _ | tail _ hv3 => cases hv3)
        (lem45_inner_to_std hLam) (.single _)
    exact .headInner [ex44L, ex44Good1, ex44Good2] ex44Good3 [ex44Good4, ex44Good5] hHead hInner
  exact And.intro (And.intro (.cons hb1a.toVStep (.cons hb1b.toVStep (.single _))) hNoBad1)
    (And.intro (And.intro (.cons hs2a.toVStep (.cons hs2b.toVStep (.single _))) hNoBad2)
      (And.intro hGoodShort hGoodLong))

/-- `p. 20` Plotkin (1975) / Crary (2009) contrast term `(lam z. I I)(I I)`. -/
def p20L : Term := .app (.lam (.app idTerm idTerm)) (.app idTerm idTerm)

/-- `p. 20` intermediate term under Plotkin/Crary internal-first order: `(lam z. I)(I I)`. -/
def p20PlotkinMid : Term := .app (.lam idTerm) (.app idTerm idTerm)

/-- `p. 20` intermediate term under Guerrieri-Paolini-Ronchi head-first order: `(lam z. I I) I`. -/
def p20StdMid : Term := .app (.lam (.app idTerm idTerm)) idTerm

/-- `p. 20` shared target term `(lam z. I) I`. -/
def p20Target : Term := .app (.lam idTerm) idTerm

/-- **p. 20 Contrast Witness:** `[p20L, p20PlotkinMid, p20Target]` is a valid `VStep`-chain
(standard in Plotkin 1975 and Crary 2009) yet is NOT a `StandardSeq`, whereas
`[p20L, p20StdMid, p20Target]` IS a `StandardSeq`. -/
theorem p20_plotkin_vs_gpr17_witness :
    StepChain VStep [p20L, p20PlotkinMid, p20Target] /\
    Not (StandardSeq [p20L, p20PlotkinMid, p20Target]) /\
    StandardSeq [p20L, p20StdMid, p20Target] := by
  have h1 : IntVStep p20L p20PlotkinMid :=
    .appValL (isVal_lam _) (.lam (.betaV (.var 0) idTerm (isVal_lam _)))
  have h2 : HeadBetaVStep p20PlotkinMid p20Target :=
    .right (isVal_lam _) [] (.betaV (.var 0) idTerm (isVal_lam _) [])
  have hNo : Not (StandardSeq [p20L, p20PlotkinMid, p20Target]) := by
    intro hstd
    have hNotHead : Not (HeadVStep p20L p20PlotkinMid) := by
      intro hh
      rcases hh with hb | hs
      { exact absurd (hb.det (.right (isVal_lam _) [] (.betaV (.var 0) idTerm (isVal_lam _) [])))
          (by decide) }
      { have he := hs.toHeadSigmaEval
        dsimp [p20L, p20PlotkinMid, idTerm] at he
        cases he with
        | appL hA => cases hA }
    rcases standardSeq_len3_cases hstd with hi | hhi | hhh
    { cases standardSeq_and_inner_to_stepChain.2 [p20L, p20PlotkinMid, p20Target] hi with
      | cons _ hrest =>
        cases hrest with
        | cons h23 _ =>
          dsimp [p20PlotkinMid, p20Target, idTerm] at h23
          cases h23 with
          | appNonValR hnv _ => exact absurd (isVal_lam _) hnv
          | appValR _ hbad => cases hbad }
    { exact hNotHead hhi.1 }
    { rcases hhh with hss | hbs
      { exact hNotHead (Or.inr hss.1) }
      { exact hNotHead (Or.inl hbs.1) } }
  have hYes : StandardSeq [p20L, p20StdMid, p20Target] := by
    have ha : HeadBetaVStep p20L p20StdMid :=
      .right (isVal_lam _) [] (.betaV (.var 0) idTerm (isVal_lam _) [])
    have hb : StandardInnerSeq [p20StdMid, p20Target] := by
      have hLam : StandardInnerSeq [.lam (.app idTerm idTerm), .lam idTerm] :=
        .lam [.app idTerm idTerm, idTerm]
          (lem45_head_to_std (.consBeta (.betaV (.var 0) idTerm (isVal_lam _) []) (.single _)))
      change StandardInnerSeq
        (([.lam (.app idTerm idTerm)].map (fun v => Term.app v idTerm)) ++
          ([idTerm].map (fun m => Term.app (.lam idTerm) m)))
      exact .appVal [.lam (.app idTerm idTerm)] (.lam idTerm) idTerm []
        (fun v hv => by
          cases hv with | head => exact isVal_lam _ | tail _ hv1 =>
            cases hv1 with | head => exact isVal_lam _ | tail _ hv2 => cases hv2)
        (lem45_inner_to_std hLam) (.single _)
    exact .headInner [p20L] p20StdMid [p20Target] (.consBeta ha (.single _)) hb
  exact And.intro (.cons h1.toVStep (.cons h2.toVStep (.single _))) (And.intro hNo hYes)

/-- **Example 4.7** starting term `I (Delta I) I`. -/
def ex47Start : Term := .app (.app idTerm (.app omegaTerm idTerm)) idTerm

/-- **Example 4.7** first-sequence midpoint `(lam x. x I) (Delta I)`. -/
def ex47A1 : Term := .app (.lam (.app (.var 0) idTerm)) (.app omegaTerm idTerm)

/-- **Example 4.7** second-sequence step 1 `(lam z. I (z z)) I I`. -/
def ex47B1 : Term := .app (.app (.lam (.app idTerm (.app (.var 0) (.var 0)))) idTerm) idTerm

/-- **Example 4.7** second-sequence step 2 `(lam z. I (z z) I) I`. -/
def ex47B2 : Term := .app (.lam (.app (.app idTerm (.app (.var 0) (.var 0))) idTerm)) idTerm

/-- **Example 4.7** shared target `(lam z. (lam x. x I)(z z)) I`. -/
def ex47End : Term :=
  .app (.lam (.app (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0)))) idTerm

/-- **Example 4.7 (Weak Standardization Non-Uniqueness - Overlapping `sigma`):** Two distinct
`StandardSeq` derivations from `ex47Start` to `ex47End`. -/
theorem ex47_nonunique_std :
    StandardSeq [ex47Start, ex47A1, ex47End] /\
    StandardSeq [ex47Start, ex47B1, ex47B2, ex47End] /\
    Not ([ex47Start, ex47A1, ex47End] = [ex47Start, ex47B1, ex47B2, ex47End]) := by
  have h1a : HeadSigmaStep ex47Start ex47A1 := by
    have hsh : shift1 idTerm = idTerm := by decide
    change HeadSigmaStep (.app (.app (.lam (.var 0)) (.app omegaTerm idTerm)) idTerm)
      (.app (.lam (.app (.var 0) idTerm)) (.app omegaTerm idTerm))
    rw [<- hsh]
    exact .sigma1 (.var 0) (.app omegaTerm idTerm) idTerm []
  have h1b : HeadSigmaStep ex47A1 ex47End := by
    have hsh : shift1 (.lam (.app (.var 0) idTerm)) = .lam (.app (.var 0) idTerm) := by decide
    change HeadSigmaStep
      (.app (.lam (.app (.var 0) idTerm)) (.app (.lam (.app (.var 0) (.var 0))) idTerm))
      (.app (.lam (.app (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0)))) idTerm)
    rw [<- hsh]
    exact .sigma3 (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0)) idTerm (isVal_lam _) []
  have h2a : HeadSigmaStep ex47Start ex47B1 := by
    have hsh : shift1 idTerm = idTerm := by decide
    have hsub : HeadSigmaStep (.app idTerm (.app omegaTerm idTerm))
        (.app (.lam (.app idTerm (.app (.var 0) (.var 0)))) idTerm) := by
      change HeadSigmaStep (.app idTerm (.app (.lam (.app (.var 0) (.var 0))) idTerm))
        (.app (.lam (.app idTerm (.app (.var 0) (.var 0)))) idTerm)
      rw [<- hsh]
      exact .sigma3 idTerm (.app (.var 0) (.var 0)) idTerm (isVal_lam _) []
    exact hsub.appL idTerm
  have h2b : HeadSigmaStep ex47B1 ex47B2 := by
    have hsh : shift1 idTerm = idTerm := by decide
    change HeadSigmaStep (.app (.app (.lam (.app idTerm (.app (.var 0) (.var 0)))) idTerm) idTerm)
      (.app (.lam (.app (.app idTerm (.app (.var 0) (.var 0))) idTerm)) idTerm)
    rw [<- hsh]
    exact .sigma1 (.app idTerm (.app (.var 0) (.var 0))) idTerm idTerm []
  have h2cInner : HeadSigmaStep (.app (.app idTerm (.app (.var 0) (.var 0))) idTerm)
      (.app (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0))) := by
    have hsh : shift1 idTerm = idTerm := by decide
    change HeadSigmaStep (.app (.app (.lam (.var 0)) (.app (.var 0) (.var 0))) idTerm)
      (.app (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0)))
    rw [<- hsh]
    exact .sigma1 (.var 0) (.app (.var 0) (.var 0)) idTerm []
  have h2Lam : StandardInnerSeq
      [.lam (.app (.app idTerm (.app (.var 0) (.var 0))) idTerm),
       .lam (.app (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0)))] :=
    .lam _ (lem45_head_to_std (.sigma (.cons h2cInner (.single _))))
  have h2Inner : StandardInnerSeq [ex47B2, ex47End] := by
    change StandardInnerSeq
      (([.lam (.app (.app idTerm (.app (.var 0) (.var 0))) idTerm)].map (fun v => .app v idTerm)) ++
        ([idTerm].map (fun m =>
          .app (.lam (.app (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0)))) m)))
    exact .appVal [.lam (.app (.app idTerm (.app (.var 0) (.var 0))) idTerm)]
      (.lam (.app (.lam (.app (.var 0) idTerm)) (.app (.var 0) (.var 0)))) idTerm []
      (fun v hv => by
        cases hv with
        | head => exact isVal_lam _
        | tail _ hv1 =>
          cases hv1 with
          | head => exact isVal_lam _
          | tail _ hv2 => cases hv2)
      (lem45_inner_to_std h2Lam) (.single _)
  refine And.intro
    (lem45_head_to_std (.sigma (.cons h1a (.cons h1b (.single _)))))
    (And.intro (.headInner [ex47Start, ex47B1] ex47B2 [ex47End]
      (.sigma (.cons h2a (.cons h2b (.single _)))) h2Inner)
      (by decide))

/-- **Example 4.8** starting term `I (Delta Delta) I`. -/
def ex48Start : Term := .app (.app idTerm (.app omegaTerm omegaTerm)) idTerm

/-- **Example 4.8** target term `(lam x. x I)(Delta Delta)`. -/
def ex48End : Term := .app (.lam (.app (.var 0) idTerm)) (.app omegaTerm omegaTerm)

/-- **Example 4.8 (Weak Standardization Non-Uniqueness - Head Phase Boundary):** Both
`[ex48Start, ex48Start, ex48End]` and `[ex48Start, ex48End]` are distinct `StandardHeadSeq`s
(and `StandardSeq`s) from `ex48Start` to `ex48End`. -/
theorem ex48_nonunique_head_std :
    StandardHeadSeq [ex48Start, ex48Start, ex48End] /\
    StandardHeadSeq [ex48Start, ex48End] /\
    StandardSeq [ex48Start, ex48Start, ex48End] /\
    StandardSeq [ex48Start, ex48End] /\
    Not ([ex48Start, ex48Start, ex48End] = [ex48Start, ex48End]) := by
  have hb : HeadBetaVStep ex48Start ex48Start := by
    have h1 : HeadBetaVStep (.app omegaTerm omegaTerm) (.app omegaTerm omegaTerm) := by
      change HeadBetaVStep (.app (.lam (.app (.var 0) (.var 0))) omegaTerm)
        (subst0 omegaTerm (.app (.var 0) (.var 0)))
      exact .betaV (.app (.var 0) (.var 0)) omegaTerm (isVal_lam _) []
    exact (HeadBetaVStep.right (isVal_lam _) [] h1).appL idTerm
  have hs : HeadSigmaStep ex48Start ex48End := by
    have hsh : shift1 idTerm = idTerm := by decide
    change HeadSigmaStep (.app (.app (.lam (.var 0)) (.app omegaTerm omegaTerm)) idTerm)
      (.app (.lam (.app (.var 0) idTerm)) (.app omegaTerm omegaTerm))
    rw [<- hsh]
    exact .sigma1 (.var 0) (.app omegaTerm omegaTerm) idTerm []
  have h1 : StandardHeadSeq [ex48Start, ex48Start, ex48End] :=
    .consBeta hb (.sigma (.cons hs (.single _)))
  have h2 : StandardHeadSeq [ex48Start, ex48End] :=
    .sigma (.cons hs (.single _))
  exact And.intro h1 (And.intro h2
    (And.intro (lem45_head_to_std h1) (And.intro (lem45_head_to_std h2) (by decide))))


/-! ## Section 3: Conservativity (`Cor 5.1`, `Rem 5.2`, `Def 5.3`, `Thms 5.4, 5.8`, `Cor 5.5`) -/

/-- Values cannot end a `HeadSigmaStar` chain from a distinct term (`L = V`). -/
theorem headSigmaStar_eq_of_isVal {L V : Term} (hs : HeadSigmaStar L V) (hV : IsVal V) :
    L = V := by
  cases hs with
  | refl => rfl
  | tail _ hstep => exact False.elim (hstep.not_to_isVal hV)

/-- **Corollary 5.1(1) (Reduction to a Value):** If `VStar M V` with `IsVal V`, then there exists
a value `V'` such that `HeadBetaVStar M V'` and `IntVStar V' V`. -/
theorem cor51_val_of_vStar {M V : Term} (h : VStar M V) (hV : IsVal V) :
    exists V', IsVal V' /\ HeadBetaVStar M V' /\ IntVStar V' V := by
  cases thm34_sequentialization h with
  | intro L hL =>
    cases hL with
    | intro N hN =>
      have hNV : IsVal N := (IntVStar.isVal_iff hN.2.2).mpr hV
      have hEq : L = N := headSigmaStar_eq_of_isVal hN.2.1 hNV
      subst hEq
      exact Exists.intro L (And.intro hNV (And.intro hN.1 hN.2.2))

/-- **Corollary 5.1(1) (Evaluator Form):** If `VStar M V` with `IsVal V`, then there exists
`V'` such that `EvalV M V'` and `IntVStar V' V`. -/
theorem cor51_evalV_of_vStar {M V : Term} (h : VStar M V) (hV : IsVal V) :
    exists V', EvalV M V' /\ IntVStar V' V := by
  cases cor51_val_of_vStar h hV with
  | intro V' hV' =>
    exact Exists.intro V'
      (And.intro (And.intro ((headBetaVStar_iff_evalVStar M V').mp hV'.2.1) hV'.1) hV'.2.2)

/-- **Corollary 5.1(2):** For any value `V`, `HeadBetaVStar M V` iff `HeadVStar M V`. -/
theorem cor51_headBetaVStar_iff_headVStar_of_isVal {M V : Term} (hV : IsVal V) :
    HeadBetaVStar M V <-> HeadVStar M V := by
  constructor
  { intro h
    exact Huet80AbstractRewritingCore.RedStar.mono (fun _ _ hb => Or.inl hb) h }
  { intro h
    cases headVStar_split h with
    | intro N hN =>
      have hEq : N = V := headSigmaStar_eq_of_isVal hN.2 hV
      subst hEq
      exact hN.1 }

/-- A `HeadVStep`-normal form cannot take any `HeadBetaVStep` or `HeadSigmaStep` steps. -/
theorem headBetaVStar_and_headSigmaStar_eq_of_nf {N A : Term}
    (hnf : Huet80AbstractRewritingCore.IsNormalForm HeadVStep N) :
    (HeadBetaVStar N A -> N = A) /\ (HeadSigmaStar N A -> N = A) := by
  refine And.intro ?_ ?_
  { intro hb
    cases Huet80AbstractRewritingCore.RedStar.cases_head hb with
    | inl hEq => exact hEq
    | inr hstep =>
      cases hstep with
      | intro y hy => exact False.elim (hnf y (Or.inl hy.1)) }
  { intro hs
    cases Huet80AbstractRewritingCore.RedStar.cases_head hs with
    | inl hEq => exact hEq
    | inr hstep =>
      cases hstep with
      | intro y hy => exact False.elim (hnf y (Or.inr hy.1)) }

/-- **Remark 5.2 (Uniqueness of Head `v`-Normal Forms that are Values):** If `HeadVStar M V` with
`IsVal V`, then any head `v`-normal form `N` reachable from `M` via `HeadVStar` satisfies
`N = V` (and `IsVal N` and `HeadBetaVStar M N`). -/
theorem rem52_unique_head_nf_of_isVal {M V N : Term}
    (hMV : HeadVStar M V) (hV : IsVal V) (hMN : HeadVStar M N)
    (hnf : Huet80AbstractRewritingCore.IsNormalForm HeadVStep N) :
    N = V /\ IsVal N /\ HeadBetaVStar M N := by
  cases vStep_confluent M V N hMV.toVStar hMN.toVStar with
  | intro L hL =>
    have hLVal : IsVal L := VStar.preserves_isVal hL.1 hV
    cases thm34_sequentialization hL.2 with
    | intro A hA => cases hA with
      | intro B hB =>
        have hEqA : N = A := (headBetaVStar_and_headSigmaStar_eq_of_nf hnf).1 hB.1
        subst hEqA
        have hEqB : N = B := (headBetaVStar_and_headSigmaStar_eq_of_nf hnf).2 hB.2.1
        subst hEqB
        have hNVal : IsVal N := (IntVStar.isVal_iff hB.2.2).mpr hLVal
        have hBV := (cor51_headBetaVStar_iff_headVStar_of_isVal hV).mpr hMV
        have hBN := (cor51_headBetaVStar_iff_headVStar_of_isVal hNVal).mpr hMN
        have hEV : EvalV M V := And.intro ((headBetaVStar_iff_evalVStar M V).mp hBV) hV
        have hEN : EvalV M N := And.intro ((headBetaVStar_iff_evalVStar M N).mp hBN) hNVal
        exact And.intro (EvalV.det hEN hEV) (And.intro hNVal hBN)

/-- **Definition 5.3 / Definition 2.3 (One-Hole Term Context):** Context with a single variable-
capturing hole `[.]`. -/
inductive Ctx : Type where
  | hole : Ctx
  | lam (C : Ctx) : Ctx
  | appL (C : Ctx) (N : Term) : Ctx
  | appR (M : Term) (C : Ctx) : Ctx

/-- Plugging a term `M` into a one-hole context `C`. -/
def Ctx.plug : Ctx -> Term -> Term
  | .hole, M => M
  | .lam C, M => .lam (C.plug M)
  | .appL C N, M => .app (C.plug M) N
  | .appR N C, M => .app N (C.plug M)

/-- `VStep` is congruent under arbitrary one-hole contexts `Ctx`. -/
theorem VStep.ctx (C : Ctx) {M M' : Term} (h : VStep M M') :
    VStep (C.plug M) (C.plug M') := by
  induction C with
  | hole => exact h
  | lam _ ih => exact .lam ih
  | appL _ _ ih => exact .appL ih
  | appR _ _ ih => exact .appR ih

/-- `VStar` is congruent under arbitrary one-hole contexts `Ctx`. -/
theorem VStar.ctx (C : Ctx) {M M' : Term} (h : VStar M M') :
    VStar (C.plug M) (C.plug M') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (VStep.ctx C hstep)

/-- **Definition 5.3 (Halting):** `M` halts under Plotkin's CBV evaluation when `EvalV M V` for
some value `V`. -/
def Halts (M : Term) : Prop :=
  exists V : Term, EvalV M V

/-- Equivalent characterization of `Halts M` via `HeadBetaVStar` to a value. -/
theorem halts_iff_headBetaVStar (M : Term) :
    Halts M <-> exists V : Term, HeadBetaVStar M V /\ IsVal V :=
  Iff.intro
    (fun h => Exists.elim h (fun V hV =>
      Exists.intro V (And.intro ((headBetaVStar_iff_evalVStar M V).mpr hV.1) hV.2)))
    (fun h => Exists.elim h (fun V hV =>
      Exists.intro V (And.intro ((headBetaVStar_iff_evalVStar M V).mp hV.1) hV.2)))

/-- Equivalent characterization of `Halts M` via `HeadVStar` to a value (`Cor 5.1(2)`). -/
theorem halts_iff_headVStar (M : Term) :
    Halts M <-> exists V : Term, HeadVStar M V /\ IsVal V := by
  rw [halts_iff_headBetaVStar]
  exact Iff.intro
    (fun h => Exists.elim h (fun V hV =>
      Exists.intro V (And.intro ((cor51_headBetaVStar_iff_headVStar_of_isVal hV.2).mp hV.1) hV.2)))
    (fun h => Exists.elim h (fun V hV =>
      Exists.intro V (And.intro ((cor51_headBetaVStar_iff_headVStar_of_isVal hV.2).mpr hV.1) hV.2)))

/-- **Definition 5.3 (Call-by-Value Observational Equivalence):** Two terms `M` and `N` are
observationally equivalent when `C[M]` halts iff `C[N]` halts for every context `C`. -/
def ObsEquiv (M N : Term) : Prop :=
  forall C : Ctx, Halts (C.plug M) <-> Halts (C.plug N)

/-- Closed-program variant of observational equivalence from Plotkin (1975 p. 144). -/
def ClosedObsEquiv (M N : Term) : Prop :=
  forall C : Ctx, Closed (C.plug M) -> Closed (C.plug N) -> (Halts (C.plug M) <-> Halts (C.plug N))

/-- `ObsEquiv` is reflexive. -/
theorem obsEquiv_refl (M : Term) : ObsEquiv M M :=
  fun _ => Iff.rfl

/-- `ObsEquiv` is symmetric. -/
theorem obsEquiv_symm {M N : Term} (h : ObsEquiv M N) : ObsEquiv N M :=
  fun C => (h C).symm

/-- `ObsEquiv` is transitive. -/
theorem obsEquiv_trans {M N L : Term} (h1 : ObsEquiv M N) (h2 : ObsEquiv N L) : ObsEquiv M L :=
  fun C => (h1 C).trans (h2 C)

/-- `ObsEquiv` implies `ClosedObsEquiv`. -/
theorem ObsEquiv.toClosedObsEquiv {M N : Term} (h : ObsEquiv M N) : ClosedObsEquiv M N :=
  fun C _ _ => h C

/-- **Theorem 5.4 (Adequacy of `v`-Reduction):** If `VStar M M'`, then `Halts M <-> Halts M'`. -/
theorem thm54_adequacy {M M' : Term} (h : VStar M M') : Halts M <-> Halts M' := by
  constructor
  { intro hm
    cases (halts_iff_headBetaVStar M).mp hm with | intro V hVp =>
    cases vStep_confluent M M' V h hVp.1.toVStar with | intro V' hV' =>
    have hV'Val : IsVal V' := VStar.preserves_isVal hV'.2 hVp.2
    cases cor51_val_of_vStar hV'.1 hV'Val with | intro V'' hV'' =>
    exact (halts_iff_headBetaVStar M').mpr (Exists.intro V'' (And.intro hV''.2.1 hV''.1)) }
  { intro hm'
    cases (halts_iff_headBetaVStar M').mp hm' with | intro V hVp =>
    cases cor51_val_of_vStar (h.trans hVp.1.toVStar) hVp.2 with | intro V' hV' =>
    exact (halts_iff_headBetaVStar M).mpr (Exists.intro V' (And.intro hV'.2.1 hV'.1)) }

/-- **Theorem 5.4 (Conversion Form):** If `VConv M M'`, then `Halts M <-> Halts M'`. -/
theorem thm54_adequacy_vConv {M M' : Term} (h : VConv M M') : Halts M <-> Halts M' := by
  cases vStep_churchRosser M M' h with
  | intro L hL => exact (thm54_adequacy hL.1).trans (thm54_adequacy hL.2).symm

/-- Every `BetaVConv` conversion embeds into `VConv`. -/
theorem BetaVConv.toVConv {M N : Term} (h : BetaVConv M N) : VConv M N :=
  equivClos_to_hConv (h.mono (fun _ _ hs => BetaVStep.toVStep hs))

/-- **Corollary 5.5 (Soundness with respect to `lambda_v`):** `VConv M N` implies `ObsEquiv M N`. -/
theorem cor55_soundness {M N : Term} (h : VConv M N) : ObsEquiv M N := fun C =>
  Exists.elim (vStep_churchRosser M N h) (fun _ hL =>
    (thm54_adequacy (VStar.ctx C hL.1)).trans (thm54_adequacy (VStar.ctx C hL.2)).symm)

/-- **Corollary 5.5 (Closed-Program Form):** `VConv M N` implies `ClosedObsEquiv M N`. -/
theorem cor55_soundness_closed {M N : Term} (h : VConv M N) : ClosedObsEquiv M N :=
  (cor55_soundness h).toClosedObsEquiv

/-- Canonical self-application loop `Omega = Delta Delta`. -/
def omegaApp : Term := .app omegaTerm omegaTerm

/-- Triple self-application combinator `W = lam (0 0 0)`. -/
def omega3Term : Term := .lam (.app (.app (.var 0) (.var 0)) (.var 0))

/-- Left-nested `W`-application chain starting from `W W` (`k = 0`). -/
def omega3Chain : Nat -> Term
  | 0 => .app omega3Term omega3Term
  | k + 1 => .app (omega3Chain k) omega3Term

/-- `omegaApp` is closed. -/
theorem closed_omegaApp : Closed omegaApp :=
  let h : Closed omegaTerm := And.intro (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
  And.intro h h

/-- `omega3Term` is closed. -/
theorem closed_omega3Term : Closed omega3Term :=
  And.intro (And.intro (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)) (Nat.zero_lt_succ 0)

/-- Every `omega3Chain k` is closed. -/
theorem closed_omega3Chain (k : Nat) : Closed (omega3Chain k) := by
  induction k with
  | zero => exact And.intro closed_omega3Term closed_omega3Term
  | succ _ ih => exact And.intro ih closed_omega3Term

/-- `omegaApp` takes an `EvalVStep` back to itself. -/
theorem evalVStep_omegaApp : EvalVStep omegaApp omegaApp :=
  .betaV (.app (.var 0) (.var 0)) omegaTerm (isVal_lam _)

/-- `omega3Chain k` takes an `EvalVStep` to `omega3Chain (k + 1)`. -/
theorem evalVStep_omega3Chain (k : Nat) :
    EvalVStep (omega3Chain k) (omega3Chain (k + 1)) := by
  induction k with
  | zero => exact .betaV (.app (.app (.var 0) (.var 0)) (.var 0)) omega3Term (isVal_lam _)
  | succ _ ih => exact .appL ih

/-- Contextual bisimulation relating `omegaApp` with arbitrary `omega3Chain k` subterms. -/
inductive RelOmega : Term -> Term -> Prop where
  | var (n : Nat) : RelOmega (.var n) (.var n)
  | lam {A B : Term} : RelOmega A B -> RelOmega (.lam A) (.lam B)
  | app {A1 B1 A2 B2 : Term} :
      RelOmega A1 B1 -> RelOmega A2 B2 -> RelOmega (.app A1 A2) (.app B1 B2)
  | omega (k : Nat) : RelOmega omegaApp (omega3Chain k)

/-- `RelOmega` is reflexive. -/
theorem RelOmega.refl (M : Term) : RelOmega M M := by
  induction M with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2

/-- `RelOmega` is closed under one-hole contexts `Ctx`. -/
theorem RelOmega.ctx (C : Ctx) {M N : Term} (h : RelOmega M N) :
    RelOmega (C.plug M) (C.plug N) := by
  induction C with
  | hole => exact h
  | lam _ ih => exact .lam ih
  | appL _ N0 ih => exact .app ih (RelOmega.refl N0)
  | appR M0 _ ih => exact .app (RelOmega.refl M0) ih

/-- `RelOmega` preserves `IsVal` in both directions. -/
theorem RelOmega.isVal_iff {M N : Term} (h : RelOmega M N) : IsVal M <-> IsVal N := by
  cases h with
  | var _ => exact Iff.rfl
  | lam _ => exact Iff.intro (fun _ => trivial) (fun _ => trivial)
  | app _ _ => exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)
  | omega k =>
    cases k <;> exact Iff.intro (fun hm => False.elim hm) (fun hn => False.elim hn)

/-- `RelOmega` is stable under variable renaming `ren`. -/
theorem RelOmega.ren {M N : Term} (h : RelOmega M N) (rho : Nat -> Nat) :
    RelOmega (Plotkin75CBVLambdaCore.ren rho M) (Plotkin75CBVLambdaCore.ren rho N) := by
  induction h generalizing rho with
  | var n => exact .var (rho n)
  | lam _ ih => exact .lam (ih (liftRen rho))
  | app _ _ ih1 ih2 => exact .app (ih1 rho) (ih2 rho)
  | omega k =>
    rw [ren_of_closed closed_omegaApp rho, ren_of_closed (closed_omega3Chain k) rho]
    exact .omega k

/-- `RelOmega` is stable under simultaneous substitution. -/
theorem RelOmega.subst {M N : Term} (h : RelOmega M N) {s1 s2 : Nat -> Term}
    (hs : forall n, RelOmega (s1 n) (s2 n)) :
    RelOmega (Plotkin75CBVLambdaCore.subst s1 M) (Plotkin75CBVLambdaCore.subst s2 N) := by
  induction h generalizing s1 s2 with
  | var n => exact hs n
  | lam _ ih =>
    apply RelOmega.lam
    apply ih
    intro n
    cases n with
    | zero => exact .var 0
    | succ j => exact (hs j).ren Nat.succ
  | app _ _ ih1 ih2 => exact .app (ih1 hs) (ih2 hs)
  | omega k =>
    rw [subst_of_closed closed_omegaApp s1, subst_of_closed (closed_omega3Chain k) s2]
    exact .omega k

/-- `RelOmega` is stable under single substitution `subst0`. -/
theorem RelOmega.subst0 {M N A B : Term} (hM : RelOmega M N) (hAB : RelOmega A B) :
    RelOmega (Plotkin75CBVLambdaCore.subst0 A M) (Plotkin75CBVLambdaCore.subst0 B N) :=
  hM.subst (fun | 0 => hAB | k + 1 => .var k)

/-- Inversion of `RelOmega` when the left term is a lambda abstraction. -/
theorem RelOmega.lam_left_inv {body N : Term} (h : RelOmega (.lam body) N) :
    exists body', N = .lam body' /\ RelOmega body body' := by
  generalize hT : Term.lam body = T at h
  cases h with
  | var _ => cases hT
  | lam hbody =>
    injection hT with hEq
    cases hEq
    exact Exists.intro _ (And.intro rfl hbody)
  | app _ _ => cases hT
  | omega _ => cases hT

/-- Inversion of `RelOmega` when the right term is a lambda abstraction. -/
theorem RelOmega.lam_right_inv {M body' : Term} (h : RelOmega M (.lam body')) :
    exists body, M = .lam body /\ RelOmega body body' := by
  generalize hT : Term.lam body' = T at h
  cases h with
  | var _ => cases hT
  | lam hbody =>
    injection hT with hEq
    cases hEq
    exact Exists.intro _ (And.intro rfl hbody)
  | app _ _ => cases hT
  | omega k => cases k <;> cases hT

/-- Forward `EvalVStep` simulation along `RelOmega`. -/
theorem RelOmega.evalVStep_fwd {M N M' : Term} (h : RelOmega M N) (he : EvalVStep M M') :
    exists N', EvalVStep N N' /\ RelOmega M' N' := by
  induction h generalizing M' with
  | var _ => cases he
  | lam _ => cases he
  | omega k =>
    have hEq := he.det evalVStep_omegaApp
    subst hEq
    exact Exists.intro (omega3Chain (k + 1)) (And.intro (evalVStep_omega3Chain k) (.omega (k + 1)))
  | @app A1 B1 A2 B2 h1 h2 ih1 ih2 =>
    cases he with
    | betaV body _ hVal =>
      cases h1.lam_left_inv with | intro body' hbody' =>
      rw [hbody'.1]
      exact Exists.intro (Plotkin75CBVLambdaCore.subst0 B2 body')
        (And.intro (.betaV body' B2 (h2.isVal_iff.mp hVal)) (hbody'.2.subst0 h2))
    | appL he1 =>
      cases ih1 he1 with | intro B1' hB1' =>
      exact Exists.intro (.app B1' B2) (And.intro (.appL hB1'.1) (.app hB1'.2 h2))
    | appR hVal he2 =>
      cases ih2 he2 with | intro B2' hB2' =>
      exact Exists.intro (.app B1 B2')
        (And.intro (.appR (h1.isVal_iff.mp hVal) hB2'.1) (.app h1 hB2'.2))

/-- Backward `EvalVStep` simulation along `RelOmega`. -/
theorem RelOmega.evalVStep_bwd {M N N' : Term} (h : RelOmega M N) (he : EvalVStep N N') :
    exists M', EvalVStep M M' /\ RelOmega M' N' := by
  induction h generalizing N' with
  | var _ => cases he
  | lam _ => cases he
  | omega k =>
    have hEq := he.det (evalVStep_omega3Chain k)
    subst hEq
    exact Exists.intro omegaApp (And.intro evalVStep_omegaApp (.omega (k + 1)))
  | @app A1 B1 A2 B2 h1 h2 ih1 ih2 =>
    cases he with
    | betaV body _ hVal =>
      cases h1.lam_right_inv with | intro body0 hbody0 =>
      rw [hbody0.1]
      exact Exists.intro (Plotkin75CBVLambdaCore.subst0 A2 body0)
        (And.intro (.betaV body0 A2 (h2.isVal_iff.mpr hVal)) (hbody0.2.subst0 h2))
    | appL he1 =>
      cases ih1 he1 with | intro A1' hA1' =>
      exact Exists.intro (.app A1' A2) (And.intro (.appL hA1'.1) (.app hA1'.2 h2))
    | appR hVal he2 =>
      cases ih2 he2 with | intro A2' hA2' =>
      exact Exists.intro (.app A1 A2')
        (And.intro (.appR (h1.isVal_iff.mpr hVal) hA2'.1) (.app h1 hA2'.2))

/-- Observational equivalence of `omegaApp` and `omega3Chain 0` across all contexts `Ctx`. -/
theorem obsEquiv_omegaApp_omega3 : ObsEquiv omegaApp (omega3Chain 0) := by
  have hFwd : forall A V, EvalVStar A V -> IsVal V -> forall B, RelOmega A B -> Halts B := by
    intro A V hAV hV; induction hAV with
    | refl X => exact fun B hRel => Exists.intro B (And.intro (.refl B) (hRel.isVal_iff.mp hV))
    | head hstep _ ih =>
      intro B hRel; cases hRel.evalVStep_fwd hstep with | intro B' hB' =>
      cases ih hV B' hB'.2 with | intro W hW =>
      exact Exists.intro W (And.intro (.head hB'.1 hW.1) hW.2)
  have hBwd : forall B W, EvalVStar B W -> IsVal W -> forall A, RelOmega A B -> Halts A := by
    intro B W hBW hW; induction hBW with
    | refl Y => exact fun A hRel => Exists.intro A (And.intro (.refl A) (hRel.isVal_iff.mpr hW))
    | head hstep _ ih =>
      intro A hRel; cases hRel.evalVStep_bwd hstep with | intro A' hA' =>
      cases ih hW A' hA'.2 with | intro V hV =>
      exact Exists.intro V (And.intro (.head hA'.1 hV.1) hV.2)
  intro C
  have hRel := (RelOmega.omega 0).ctx C
  exact Iff.intro
    (fun h => Exists.elim h (fun V hV => hFwd _ V hV.1 hV.2 _ hRel))
    (fun h => Exists.elim h (fun W hW => hBwd _ W hW.1 hW.2 _ hRel))

/-- Syntactic invariant: every `lam` body inside `t` contains at least `2` `app` nodes. -/
def AllLamsGe2Apps : Term -> Prop
  | .var _ => True
  | .lam M => 2 <= appCount M /\ AllLamsGe2Apps M
  | .app M N => AllLamsGe2Apps M /\ AllLamsGe2Apps N

/-- Simultaneous substitution never decreases `appCount`. -/
theorem appCount_le_subst (sig : Nat -> Term) (t : Term) :
    appCount t <= appCount (Plotkin75CBVLambdaCore.subst sig t) := by
  induction t generalizing sig with
  | var n => exact Nat.zero_le _
  | lam M ih => exact ih (liftSubst sig)
  | app M N ihM ihN =>
    simp only [appCount, Plotkin75CBVLambdaCore.subst]
    exact Nat.add_le_add (Nat.add_le_add_left (ihM sig) 1) (ihN sig)

/-- `AllLamsGe2Apps` is preserved under renaming `ren`. -/
theorem AllLamsGe2Apps.ren {t : Term} (h : AllLamsGe2Apps t) (rho : Nat -> Nat) :
    AllLamsGe2Apps (Plotkin75CBVLambdaCore.ren rho t) := by
  induction t generalizing rho with
  | var _ => trivial
  | lam M ih =>
    simp only [AllLamsGe2Apps, Plotkin75CBVLambdaCore.ren, appCount_ren]
    exact And.intro h.1 (ih h.2 (liftRen rho))
  | app M N ihM ihN => exact And.intro (ihM h.1 rho) (ihN h.2 rho)

/-- `AllLamsGe2Apps` is preserved under simultaneous substitution. -/
theorem AllLamsGe2Apps.subst {t : Term} (h : AllLamsGe2Apps t) {sig : Nat -> Term}
    (hsig : forall n, AllLamsGe2Apps (sig n)) :
    AllLamsGe2Apps (Plotkin75CBVLambdaCore.subst sig t) := by
  induction t generalizing sig with
  | var n => exact hsig n
  | lam M ih =>
    refine And.intro (Nat.le_trans h.1 (appCount_le_subst (liftSubst sig) M)) ?_
    apply ih h.2
    intro n
    cases n with
    | zero => trivial
    | succ k => exact (hsig k).ren Nat.succ
  | app M N ihM ihN => exact And.intro (ihM h.1 hsig) (ihN h.2 hsig)

/-- `SigmaStep` preserves `AllLamsGe2Apps`. -/
theorem SigmaStep.allLamsGe2Apps {M N : Term} (h : SigmaStep M N) (hm : AllLamsGe2Apps M) :
    AllLamsGe2Apps N := by
  induction h with
  | sigma1 A B C =>
    refine And.intro (And.intro ?_ (And.intro hm.1.1.2 (hm.2.ren Nat.succ))) hm.1.2
    have hge : 2 <= appCount A := hm.1.1.1
    change 2 <= 1 + appCount A + appCount (shift1 C)
    exact Nat.le_trans hge (Nat.le_trans (Nat.le_add_left _ 1) (Nat.le_add_right _ _))
  | sigma3 V L B _ =>
    refine And.intro (And.intro ?_ (And.intro (hm.1.ren Nat.succ) hm.2.1.2)) hm.2.2
    have hge : 2 <= appCount L := hm.2.1.1
    change 2 <= 1 + appCount (shift1 V) + appCount L
    exact Nat.le_trans hge (Nat.le_add_left _ _)
  | lam hM ih =>
    have hcnt := (sigmaStep_counts_and_depth hM 0).2.1
    exact And.intro (by rw [hcnt]; exact hm.1) (ih hm.2)
  | appL _ ih => exact And.intro (ih hm.1) hm.2
  | appR _ ih => exact And.intro hm.1 (ih hm.2)

/-- `BetaVStep` preserves `AllLamsGe2Apps` and always produces `2 <= appCount N` from an
`AllLamsGe2Apps` source. -/
theorem BetaVStep.allLamsGe2Apps_and_appCount {M N : Term} (h : BetaVStep M N)
    (hm : AllLamsGe2Apps M) : AllLamsGe2Apps N /\ 2 <= appCount N := by
  induction h with
  | betaV A V _ =>
    have hSub : AllLamsGe2Apps (subst0 V A) := by
      apply hm.1.2.subst
      intro n
      cases n with
      | zero => exact hm.2
      | succ _ => trivial
    exact And.intro hSub (Nat.le_trans hm.1.1 (appCount_le_subst (consSubst V) A))
  | lam _ ih =>
    have hres := ih hm.2
    exact And.intro (And.intro hres.2 hres.1) hres.2
  | appL _ ih =>
    have hres := ih hm.1
    refine And.intro (And.intro hres.1 hm.2) ?_
    change 2 <= 1 + appCount _ + appCount _
    exact Nat.le_trans hres.2 (Nat.le_trans (Nat.le_add_left _ 1) (Nat.le_add_right _ _))
  | appR _ ih =>
    have hres := ih hm.2
    refine And.intro (And.intro hm.1 hres.1) ?_
    change 2 <= 1 + appCount _ + appCount _
    exact Nat.le_trans hres.2 (Nat.le_add_left _ _)

/-- `VStar` preserves `AllLamsGe2Apps`. -/
theorem VStar.allLamsGe2Apps {M N : Term} (h : VStar M N) (hm : AllLamsGe2Apps M) :
    AllLamsGe2Apps N := by
  induction h with
  | refl => exact hm
  | tail _ hstep ih =>
    rcases vStep_iff_union.mp hstep with hb | hs
    { exact (BetaVStep.allLamsGe2Apps_and_appCount hb ih).1 }
    { exact SigmaStep.allLamsGe2Apps hs ih }

/-- Every `VStep` reduct of `omegaApp` equals `omegaApp`. -/
theorem omegaApp_vStep_eq {X : Term} (h : VStep omegaApp X) : X = omegaApp := by
  cases h with
  | betaV => rfl
  | appL h1 => cases h1 with | lam h2 => cases h2 with | appL h3 => cases h3 | appR h3 => cases h3
  | appR h1 => cases h1 with | lam h2 => cases h2 with | appL h3 => cases h3 | appR h3 => cases h3

/-- Every `VStar` reduct of `omegaApp` equals `omegaApp`. -/
theorem omegaApp_vStar_eq {X : Term} (h : VStar omegaApp X) : X = omegaApp := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact omegaApp_vStep_eq hstep

/-- **Corollary 5.5 Strictness & Incompleteness Witness:**
1. `ex29M` and `ex29N` are observationally equivalent (`ObsEquiv`) via `cor55_soundness` even
   though they are not `beta_v`-convertible (`=_{beta_v}` is strictly finer than `=_v`).
2. `omegaApp` and `omega3Chain 0` are observationally equivalent (`ObsEquiv`) yet not
   `v`-convertible (converse of `Corollary 5.5` fails). -/
theorem cor55_strict_and_incomplete_witness :
    (ObsEquiv ex29M ex29N /\ Not (BetaVConv ex29M ex29N)) /\
    (ObsEquiv omegaApp (omega3Chain 0) /\ Not (VConv omegaApp (omega3Chain 0))) := by
  have h1 : ObsEquiv ex29M ex29N := cor55_soundness ex29_witness.2.2.1
  have hnotV : Not (VConv omegaApp (omega3Chain 0)) := by
    intro hconv
    cases vStep_churchRosser omegaApp (omega3Chain 0) hconv with
    | intro C hC =>
      have hEq : C = omegaApp := omegaApp_vStar_eq hC.1
      rw [hEq] at hC
      have hAll3 : AllLamsGe2Apps (omega3Chain 0) :=
        let hW : AllLamsGe2Apps omega3Term := And.intro
          (by decide : 2 <= appCount (.app (.app (.var 0) (.var 0)) (.var 0)))
          (And.intro (And.intro trivial trivial) trivial)
        And.intro hW hW
      have hAllOm := VStar.allLamsGe2Apps hC.2 hAll3
      have hBad : 2 <= appCount (.app (.var 0) (.var 0)) := hAllOm.1.1
      exact absurd hBad (by decide)
  exact And.intro (And.intro h1 ex29_witness.2.1)
    (And.intro obsEquiv_omegaApp_omega3 hnotV)

/-- Iterated lambda abstraction `lamN k M` binding `k` innermost variables. -/
def lamN : Nat -> Term -> Term
  | 0, M => M
  | k + 1, M => .lam (lamN k M)

/-- `lamN k` lifts `ClosedAt (m + k) M` to `ClosedAt m (lamN k M)`. -/
theorem ClosedAt.lamN_add (k m : Nat) {M : Term} (hc : ClosedAt (m + k) M) :
    ClosedAt m (lamN k M) := by
  induction k generalizing m with
  | zero => exact hc
  | succ k ih =>
    apply ih (m + 1)
    have heq : (m + 1) + k = m + (k + 1) := Nat.add_right_comm m 1 k
    rw [heq]
    exact hc

/-- `lamN k M` is closed whenever `ClosedAt k M`. -/
theorem closed_lamN {k : Nat} {M : Term} (hc : ClosedAt k M) : Closed (lamN k M) := by
  apply ClosedAt.lamN_add k 0
  simp only [Nat.zero_add]
  exact hc

/-- **Definition 5.6 (`v`-Potential Valuability):** `M` (scoped at `k`) is `v`-potentially
valuable if some value substitution on variables `< k` makes `M` `v`-reduce to a value. -/
def PotentiallyValuableV (k : Nat) (M : Term) : Prop :=
  ClosedAt k M /\
  exists sig : Nat -> Term,
    (forall n, n < k -> IsVal (sig n)) /\
    exists V : Term, IsVal V /\ VStar (Plotkin75CBVLambdaCore.subst sig M) V

/-- **Definition 5.6 (`beta_v`-Potential Valuability):** `M` (scoped at `k`) is
`beta_v`-potentially valuable if some value substitution on `< k` `beta_v`-reduces `M` to a value. -/
def PotentiallyValuableBetaV (k : Nat) (M : Term) : Prop :=
  ClosedAt k M /\
  exists sig : Nat -> Term,
    (forall n, n < k -> IsVal (sig n)) /\
    exists V : Term, IsVal V /\ BetaVStar (Plotkin75CBVLambdaCore.subst sig M) V

/-- **Definition 5.6 (`v`-Solvability):** `M` (scoped at `k`) is `v`-solvable if applying
`lamN k M` to some terms `args` `v`-reduces to `idTerm`. -/
def SolvableV (k : Nat) (M : Term) : Prop :=
  ClosedAt k M /\ exists args : List Term, VStar (apps (lamN k M) args) idTerm

/-- **Definition 5.6 (`beta_v`-Solvability):** `M` (scoped at `k`) is `beta_v`-solvable if
applying `lamN k M` to some terms `args` `beta_v`-reduces to `idTerm`. -/
def SolvableBetaV (k : Nat) (M : Term) : Prop :=
  ClosedAt k M /\ exists args : List Term, BetaVStar (apps (lamN k M) args) idTerm

/-- **Theorem 5.8(1) (Potential Valuability Conservativity):** `M` is `v`-potentially valuable
if and only if `M` is `beta_v`-potentially valuable. -/
theorem thm58_potVal_conservativity (k : Nat) (M : Term) :
    PotentiallyValuableV k M <-> PotentiallyValuableBetaV k M := by
  constructor
  { intro h
    cases h with | intro hc hr => cases hr with | intro sig hsig =>
    cases hsig.2 with | intro V hV => cases cor51_val_of_vStar hV.2 hV.1 with | intro V' hV' =>
    exact And.intro hc (Exists.intro sig (And.intro hsig.1
      (Exists.intro V' (And.intro hV'.1 hV'.2.1.toBetaVStar)))) }
  { intro h
    cases h with | intro hc hr => cases hr with | intro sig hsig =>
    cases hsig.2 with | intro V hV =>
    exact And.intro hc (Exists.intro sig (And.intro hsig.1
      (Exists.intro V (And.intro hV.1 (BetaVStar.toVStar hV.2))))) }

/-- **Theorem 5.8(2) (Solvability Conservativity):** `M` is `v`-solvable if and only if `M` is
`beta_v`-solvable. -/
theorem thm58_solvability_conservativity (k : Nat) (M : Term) :
    SolvableV k M <-> SolvableBetaV k M := by
  constructor
  { intro h
    cases h with | intro hc hargs => cases hargs with | intro args hred =>
    cases cor51_val_of_vStar hred (isVal_lam _) with | intro V hV =>
    cases IntVStar.anti_lam hV.2.2 with | intro N hN =>
    cases cor51_val_of_vStar hN.2 (isVal_var 0) with | intro V' hV' =>
    have hEqV' := IntVStar.anti_var hV'.2.2
    subst hEqV'
    have h2 : BetaVStar V idTerm := by rw [hN.1]; exact BetaVStar.lam hV'.2.1.toBetaVStar
    exact And.intro hc (Exists.intro args (hV.2.1.toBetaVStar.trans h2)) }
  { intro h
    cases h with | intro hc hargs => cases hargs with | intro args hred =>
    exact And.intro hc (Exists.intro args (BetaVStar.toVStar hred)) }

/-- **Theorem 5.8 (Combined Potential Valuability and Solvability Conservativity):** -/
theorem thm58_conservativity (k : Nat) (M : Term) :
    (PotentiallyValuableV k M <-> PotentiallyValuableBetaV k M) /\
    (SolvableV k M <-> SolvableBetaV k M) :=
  And.intro (thm58_potVal_conservativity k M) (thm58_solvability_conservativity k M)

/-- **Definition 5.10 (Strict Standard Head Sequence):** A `StandardHeadSeq` where the phase
pivot `M_k` is head `beta_v`-normal and the final term `M_m` is head `v`-normal. -/
inductive StrictStandardHeadSeq : List Term -> Prop where
  | sigma {s : List Term} {M : Term} :
      s.head? = some M ->
      Huet80AbstractRewritingCore.IsNormalForm HeadBetaVStep M ->
      (forall L, s.getLast? = some L -> Huet80AbstractRewritingCore.IsNormalForm HeadVStep L) ->
      StepChain HeadSigmaStep s ->
      StrictStandardHeadSeq s
  | consBeta {M N : Term} {rest : List Term} :
      HeadBetaVStep M N ->
      StrictStandardHeadSeq (N :: rest) ->
      StrictStandardHeadSeq (M :: N :: rest)

/-- Every `StrictStandardHeadSeq` is a `StandardHeadSeq`. -/
theorem StrictStandardHeadSeq.toStandardHeadSeq {s : List Term} (h : StrictStandardHeadSeq s) :
    StandardHeadSeq s := by
  induction h with
  | sigma _ _ _ hc => exact .sigma hc
  | consBeta hb _ ih => exact .consBeta hb ih

mutual
  /-- **Definition 5.10 (Strict Standard Sequence):** Same structure as `StandardSeq` with
  `StrictStandardHeadSeq` in place of `StandardHeadSeq`. -/
  inductive StrictStandardSeq : List Term -> Prop where
    | headInner (hPrefix : List Term) (mid : Term) (iTail : List Term) :
        StrictStandardHeadSeq (hPrefix ++ [mid]) ->
        StrictStandardInnerSeq (mid :: iTail) ->
        StrictStandardSeq (hPrefix ++ mid :: iTail)

  /-- **Definition 5.10 (Strict Standard Inner Sequence):** Same structure as `StandardInnerSeq`
  using `StrictStandardSeq`. -/
  inductive StrictStandardInnerSeq : List Term -> Prop where
    | single (M : Term) : StrictStandardInnerSeq [M]
    | lam (s : List Term) : StrictStandardSeq s -> StrictStandardInnerSeq (s.map Term.lam)
    | appVal (vsInit : List Term) (Vh M0 : Term) (msTail : List Term) :
        (forall v, List.Mem v (vsInit ++ [Vh]) -> IsVal v) ->
        StrictStandardSeq (vsInit ++ [Vh]) ->
        StrictStandardInnerSeq (M0 :: msTail) ->
        StrictStandardInnerSeq
          (vsInit.map (fun v => .app v M0) ++ (M0 :: msTail).map (fun m => .app Vh m))
    | appNonVal (msInit : List Term) (Mm L0 : Term) (lsTail : List Term) :
        (forall M0, (msInit ++ [Mm]).head? = some M0 -> Not (IsVal M0)) ->
        StrictStandardInnerSeq (msInit ++ [Mm]) ->
        StrictStandardSeq (L0 :: lsTail) ->
        StrictStandardInnerSeq
          (msInit.map (fun m => .app m L0) ++ (L0 :: lsTail).map (fun l => .app Mm l))
end

/-- Every `StrictStandardSeq` embeds into `StandardSeq` (and `StrictStandardInnerSeq` into
`StandardInnerSeq`). -/
theorem strictStandardSeq_to_standardSeq :
    (forall s, StrictStandardSeq s -> StandardSeq s) /\
    (forall s, StrictStandardInnerSeq s -> StandardInnerSeq s) := by
  refine And.intro
    (fun s h => StrictStandardSeq.rec (motive_1 := fun s _ => StandardSeq s)
      (motive_2 := fun s _ => StandardInnerSeq s) ?_ ?_ ?_ ?_ ?_ h)
    (fun s h => StrictStandardInnerSeq.rec (motive_1 := fun s _ => StandardSeq s)
      (motive_2 := fun s _ => StandardInnerSeq s) ?_ ?_ ?_ ?_ ?_ h)
  all_goals
    first
    | exact fun hPrefix mid iTail hh _ ih => .headInner hPrefix mid iTail hh.toStandardHeadSeq ih
    | exact fun M => .single M
    | exact fun s _ ih => .lam s ih
    | exact fun vsInit Vh M0 msTail hVals _ _ ihVs ihMs =>
        .appVal vsInit Vh M0 msTail hVals ihVs ihMs
    | exact fun msInit Mm L0 lsTail hNonVal _ _ ihMs ihLs =>
        .appNonVal msInit Mm L0 lsTail hNonVal ihMs ihLs

/-- `p. 24` first strict-standardization counterexample start term `I Delta I`. -/
def strictCe1Start : Term := .app (.app idTerm omegaTerm) idTerm

/-- `p. 24` first strict-standardization counterexample target `(lam x. x I) Delta`. -/
def strictCe1End : Term := .app (.lam (.app (.var 0) idTerm)) omegaTerm

/-- `p. 24` second strict-standardization counterexample start term `(Delta Delta)(I I)`. -/
def strictCe2Start : Term := .app (.app omegaTerm omegaTerm) (.app idTerm idTerm)

/-- `p. 24` second strict-standardization counterexample target `(Delta Delta) I`. -/
def strictCe2End : Term := .app (.app omegaTerm omegaTerm) idTerm

/-- **p. 24 Strict Standardization Counterexample:** `Theorem 4.6` fails if `StandardSeq` is
strengthened to `StrictStandardSeq`: both `I Delta I ->_v* (lam x. x I) Delta` and
`(Delta Delta)(I I) ->_v* (Delta Delta) I` admit `StandardSeq`s yet no `StrictStandardSeq`. -/
theorem strictStandard_fails_thm46 :
    (VStar strictCe1Start strictCe1End /\ StdSeq strictCe1Start strictCe1End /\
      Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe1Start strictCe1End)) /\
    (VStar strictCe2Start strictCe2End /\ StdSeq strictCe2Start strictCe2End /\
      Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe2Start strictCe2End)) := by
  have hs1 : HeadSigmaStep strictCe1Start strictCe1End := by
    have hsh : shift1 idTerm = idTerm := by decide
    change HeadSigmaStep (.app (.app (.lam (.var 0)) omegaTerm) idTerm)
      (.app (.lam (.app (.var 0) idTerm)) omegaTerm)
    rw [<- hsh]
    exact .sigma1 (.var 0) omegaTerm idTerm []
  have hStd1 : StdSeq strictCe1Start strictCe1End :=
    Exists.intro [strictCe1Start, strictCe1End]
      (And.intro (lem45_head_to_std (.sigma (.cons hs1 (.single _)))) (And.intro rfl rfl))
  have hbA : HeadBetaVStep strictCe1Start (.app omegaTerm idTerm) :=
    .appL idTerm (.betaV (.var 0) omegaTerm (isVal_lam _) [])
  have hbB : HeadBetaVStep (.app omegaTerm idTerm) (.app idTerm idTerm) :=
    .betaV (.app (.var 0) (.var 0)) idTerm (isVal_lam _) []
  have hbC : HeadBetaVStep (.app idTerm idTerm) idTerm := .betaV (.var 0) idTerm (isVal_lam _) []
  have hIdNf : Huet80AbstractRewritingCore.IsNormalForm HeadVStep idTerm := fun _ h =>
    Or.elim h (fun hb => hb.not_of_isVal (isVal_lam _)) (fun hs => hs.not_of_isVal (isVal_lam _))
  have hNoStrict1 : Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe1Start strictCe1End) := by
    have hIdTail : forall ys, StrictStandardHeadSeq ys -> ys.head? = some idTerm ->
        ys.getLast? = some idTerm := by
      intro ys hys hyhead
      cases hys with
      | sigma _ _ _ hc =>
        cases hc with
        | single _ => exact hyhead
        | @cons _ B _ hsig _ =>
          injection hyhead with hEq; subst hEq; exact False.elim (hIdNf B (Or.inr hsig))
      | consBeta hb _ =>
        injection hyhead with hEq; subst hEq; exact False.elim (hIdNf _ (Or.inl hb))
    have hStepTail : forall {A B : Term}, HeadBetaVStep A B -> forall ys,
        StrictStandardHeadSeq ys -> ys.head? = some A ->
        exists rest, ys = A :: B :: rest /\ StrictStandardHeadSeq (B :: rest) := by
      intro A B hAB ys hys hyhead
      cases hys with
      | @sigma _ _ h0 hnf _ _ =>
        rw [h0] at hyhead; injection hyhead with hEq; subst hEq; exact False.elim (hnf B hAB)
      | @consBeta _ B0 rest hb hrest =>
        injection hyhead with hEq; subst hEq; have hEqB := hb.det hAB; subst hEqB
        exact Exists.intro rest (And.intro rfl hrest)
    intro hex
    cases hex with | intro s hs => cases hs.1 with
    | headInner hPrefix mid iTail hh hi =>
      have hHead : (hPrefix ++ [mid]).head? = some strictCe1Start := by
        cases hPrefix <;> exact hs.2.1
      have hLast : (mid :: iTail).getLast? = some strictCe1End := by
        rw [<- getLast?_append_of_ne_nil (by intro hc; cases hc)]; exact hs.2.2
      cases hStepTail hbA (hPrefix ++ [mid]) hh hHead with | intro r1 hr1 =>
      cases hStepTail hbB _ hr1.2 rfl with | intro r2 hr2 =>
      cases hStepTail hbC _ hr2.2 rfl with | intro r3 hr3 =>
      have hEqStr : hPrefix ++ [mid] =
          [strictCe1Start, .app omegaTerm idTerm, .app idTerm idTerm] ++ (idTerm :: r3) := by
        rw [hr1.1, hr2.1, hr3.1]; rfl
      have hMidEq : mid = idTerm := by
        have hgl := congrArg List.getLast? hEqStr
        rw [getLast?_append_singleton, getLast?_append_of_ne_nil (by intro hc; cases hc),
          hIdTail _ hr3.2 rfl] at hgl
        injection hgl
      subst hMidEq
      have hV : VStar idTerm strictCe1End := IntVStar.toVStar
        ((strictStandardSeq_to_standardSeq.2 _ hi).toIntVStar (And.intro rfl hLast))
      have hIdVnf : Huet80AbstractRewritingCore.IsNormalForm VStep idTerm :=
        fun _ h => by cases h with | lam h1 => cases h1
      exact absurd (Huet80AbstractRewritingCore.IsNormalForm.redStar_eq hIdVnf hV) (by decide)
  have hInt2 : IntVStep strictCe2Start strictCe2End :=
    .appNonValR (not_isVal_app _ _) (.betaV (.var 0) idTerm (isVal_lam _))
  have hStd2 : StdSeq strictCe2Start strictCe2End := by
    have hsi : StandardInnerSeq [strictCe2Start, strictCe2End] :=
      .appNonVal [] (.app omegaTerm omegaTerm) (.app idTerm idTerm) [idTerm]
        (fun _ hhead => by injection hhead with hEq; rw [<- hEq]; exact not_isVal_app _ _)
        (.single _)
        (lem45_head_to_std (.consBeta (.betaV (.var 0) idTerm (isVal_lam _) []) (.single _)))
    exact Exists.intro [strictCe2Start, strictCe2End]
      (And.intro (lem45_inner_to_std hsi) (And.intro rfl rfl))
  have hb2 : HeadBetaVStep strictCe2Start strictCe2Start :=
    .appL (.app idTerm idTerm) (.betaV (.app (.var 0) (.var 0)) omegaTerm (isVal_lam _) [])
  have hNoStrict2 : Not (exists s, StrictStandardSeq s /\ SeqEnds s strictCe2Start strictCe2End) := by
    intro hex
    cases hex with | intro s hs => cases hs.1 with
    | headInner hPrefix mid iTail hh _ =>
      have hHead : (hPrefix ++ [mid]).head? = some strictCe2Start := by
        cases hPrefix <;> exact hs.2.1
      have hNoLoop : forall xs, StrictStandardHeadSeq xs ->
          xs.head? = some strictCe2Start -> False := by
        intro xs hxs
        induction hxs with
        | @sigma _ _ h0 hnf _ _ =>
          intro hh0; rw [h0] at hh0; injection hh0 with hEq; subst hEq
          exact hnf strictCe2Start hb2
        | @consBeta _ B _ hb _ ih =>
          intro hh0; injection hh0 with hEq; subst hEq
          have hEqB := hb.det hb2; subst hEqB; exact ih rfl
      exact hNoLoop (hPrefix ++ [mid]) hh hHead
  exact And.intro
    (And.intro (.single hs1.toVStep) (And.intro hStd1 hNoStrict1))
    (And.intro (.single hInt2.toVStep) (And.intro hStd2 hNoStrict2))

end PNP.GuerrieriPR17StandardizationConservativityTheorem
