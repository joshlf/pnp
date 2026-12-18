/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Geuvers25PHMLUEliminationCore

/-!
# Branching Apartness Theorem, Unconditional Thm. 2.28, and Witness Synthesis (Geuvers & Golov 2025)

Pure Core Lean 4 formalization (`0` external libraries) of Subsections 2.2-2.4 and Appendix B of
Herman Geuvers and Komi Golov, *"Positive Hennessy-Milner Logic for Branching Bisimulation"*
(*Logical Methods in Computer Science*, Vol. 21, Issue 4, pp. 14:1-14:24, 2025,
`doi:10.46298/lmcs-21(4:14)2025`, `arXiv:2210.07380v6`), anchored on
`PNP.Geuvers25PHMLUEliminationCore`.

## Main Components

1. **Branching Bisimulation, Directed Branching Bisimulation, and Apartness (`Section 1`):**
   - `IsBranchingBisim` / `BranchingBisim` (Def. 2.5) with equivalence and composition
     (`branchingBisim_refl`, `branchingBisim_symm`, `branchingBisim_trans`),
     `IsDirBranchingBisim` / `DirBranchingBisim` (Def. 2.18), `IsDirBranchingApart` /
     `DirBranchingApart` (Def. 2.21), `lem2_22_dirBranchingApart_iff_imp`,
     `lem2_22_dirBranchingApart_iff_not_bisim` (Lem. 2.22), `lem2_23_apart_stuttering`
     (Lem. 2.23), `lem2_19_bisim_stuttering` (Lem. 2.19), and `thm2_20_branchingBisim_iff_dir`
     (Thm. 2.20).
2. **Branching Hennessy-Milner Theorems (`Section 2`):**
   - `thm2_24_dirBranchingApart_iff_phmlu` and `thm2_24_dirBranchingBisim_iff_thP_subset`
     (Thm. 2.24), `thm2_26_dirBranchingBisim_iff_tau_equiv` (Thm. 2.26),
     `cor2_27_thP_subset_iff_tau_thP_eq` (Cor. 2.27), and
     `thm2_6_dnv95_branchingBisim_iff_th_eq` (Thm. 2.6 with explicit `LTSTau.ImageFinite`
     hypothesis).
3. **Unconditional Theorem 2.28 and Section 2.4 Process-Sum Witnesses (`Section 3`):**
   - Direct coinductive repair of Theorem 2.28 (`thm2_28_branchingBisim_iff_dsb`) holding
     unconditionally on arbitrary `LTSTau`s via `lem_r1_dirBranching_tau_implies_bisim` (`R1`),
     `lem_r2_dirBranching_comp_bisim` (`R2`), and the symmetric relation `S(x, y)`.
   - Concrete Section 2.4 process-sum construction `sumLTSTau`: certifies that the original
     printed example (`u = a.0`, `v = tau.(a.0 + b.0)`) satisfies `u + v <->_b v`, and
     formalizes the repaired witness `u' = a.0`, `v' = b.0 + tau.a.0` satisfying `u' ->_db v'`
     and `~ (u' + v' ->_db v')` separated by `(<b> top) <a> top`.
4. **Appendix B Constructive Witness Synthesizer and Examples 2.25 / B.1 (`Section 4`):**
   - Mutual inductive finite-branching derivation trees `ApartDeriv` / `ApartBranches`,
     computable synthesizer `apartnessToPHMLU` with soundness (`apartnessToPHMLU_sound`),
     computable `decideSatWitness` and `phmluToApartness` over any `EventualOracle`, plus
     explicit machine-checked witnesses for Example 2.25 and Example B.1.
-/

set_option autoImplicit false

namespace PNP.Geuvers25

open PNP.Huet80AbstractRewritingCore
open PNP.Kildall73SemilatticeCFGCore

universe u v w

/-! ## Section 1: Branching Bisimulation, Directed Bisimulation, and Apartness -/

/-- **Definition 2.5 (Branching Bisimulation):**
A symmetric relation `R` such that whenever `R s t` and `s ->_alpha s'`, there exists an
eventual `alpha`-step `t ->>_tau t' ->_(alpha) t''` with `R s t'` and `R s' t''`. -/
def IsBranchingBisim {X : Type u} {A : Type v} (L : LTSTau X A) (R : X -> X -> Prop) : Prop :=
  (forall s t, R s t -> R t s) /\
  forall s t s' alpha, R s t -> L.actStep alpha s s' ->
    exists t' t'', L.eventualStep alpha t t' t'' /\ R s t' /\ R s' t''

/-- Branching bisimilarity `s <->_b t` (Definition 2.5). -/
def BranchingBisim {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X) : Prop :=
  exists R : X -> X -> Prop, IsBranchingBisim L R /\ R s t

/-- Branching bisimilarity is reflexive. -/
theorem branchingBisim_refl {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    BranchingBisim L s s := by
  refine Exists.intro Eq (And.intro (And.intro (fun _ _ h => h.symm) ?_) rfl)
  intro x y x' alpha hxy hx
  subst hxy
  exact Exists.intro x (Exists.intro x'
    (And.intro (And.intro (RedStar.refl x) (L.actStep_to_optStep alpha hx)) (And.intro rfl rfl)))

/-- Branching bisimilarity is symmetric. -/
theorem branchingBisim_symm {X : Type u} {A : Type v} {L : LTSTau X A} {s t : X}
    (h : BranchingBisim L s t) : BranchingBisim L t s := by
  cases h with | intro R hR =>
    exact Exists.intro R (And.intro hR.1 (hR.1.1 s t hR.2))

/-- Lifting a branching bisimulation across a multi-step silent transition `s ->>_tau s'`. -/
theorem isBranchingBisim_tauStar {X : Type u} {A : Type v} {L : LTSTau X A}
    {R : X -> X -> Prop} (hR : IsBranchingBisim L R) {s t s' : X}
    (hst : R s t) (hstar : L.tauStar s s') :
    exists t', L.tauStar t t' /\ R s' t' := by
  refine RedStar.induction_head (R := L.tau)
    (P := fun a b => forall y, R a y -> exists y', L.tauStar y y' /\ R b y')
    (fun a y hay => Exists.intro y (And.intro (RedStar.refl y) hay))
    (fun {a b c} hab _ ih y hay => by
      cases hR.2 a y b none hay hab with | intro y1 hy1 =>
        cases hy1 with | intro y2 hy2 =>
          cases ih y2 hy2.2.2 with | intro y' hy' =>
            have hy1y2 : L.tauStar y1 y2 := RedStar.of_redRefl hy2.1.2
            exact Exists.intro y' (And.intro (RedStar.trans (RedStar.trans hy2.1.1 hy1y2) hy'.1) hy'.2))
    hstar t hst

/-- Every branching bisimulation transfers arbitrary eventual `alpha`-steps. -/
theorem isBranchingBisim_eventualStep {X : Type u} {A : Type v} {L : LTSTau X A}
    {R : X -> X -> Prop} (hR : IsBranchingBisim L R) {s t s' s'' : X} {alpha : Option A}
    (hst : R s t) (hev : L.eventualStep alpha s s' s'') :
    exists t' t'', L.eventualStep alpha t t' t'' /\ R s' t' /\ R s'' t'' := by
  cases isBranchingBisim_tauStar hR hst hev.1 with | intro t1 ht1 =>
    cases alpha with
    | none =>
      cases hev.2 with
      | inl hsame =>
        subst hsame
        exact Exists.intro t1 (Exists.intro t1
          (And.intro (And.intro ht1.1 (Or.inl rfl)) (And.intro ht1.2 ht1.2)))
      | inr htau =>
        cases hR.2 s' t1 s'' none ht1.2 htau with | intro t' ht' =>
          cases ht' with | intro t'' ht'' =>
            exact Exists.intro t' (Exists.intro t''
              (And.intro (And.intro (RedStar.trans ht1.1 ht''.1.1) ht''.1.2) ht''.2))
    | some a =>
      cases hR.2 s' t1 s'' (some a) ht1.2 hev.2 with | intro t' ht' =>
        cases ht' with | intro t'' ht'' =>
          exact Exists.intro t' (Exists.intro t''
            (And.intro (And.intro (RedStar.trans ht1.1 ht''.1.1) ht''.1.2) ht''.2))

/-- Branching bisimilarity is transitive (composition of two semi-branching bisimulations is a
semi-branching bisimulation). -/
theorem branchingBisim_trans {X : Type u} {A : Type v} {L : LTSTau X A} {s t u : X}
    (h1 : BranchingBisim L s t) (h2 : BranchingBisim L t u) : BranchingBisim L s u := by
  cases h1 with | intro R1 hR1 =>
    cases h2 with | intro R2 hR2 =>
      refine Exists.intro (fun x z => exists y, (R1 x y /\ R2 y z) \/ (R2 x y /\ R1 y z))
        (And.intro (And.intro ?_ ?_) (Exists.intro t (Or.inl (And.intro hR1.2 hR2.2))))
      . intro x z (Exists.intro y h)
        cases h with
        | inl hxy => exact Exists.intro y (Or.inr (And.intro (hR2.1.1 y z hxy.2) (hR1.1.1 x y hxy.1)))
        | inr hxy => exact Exists.intro y (Or.inl (And.intro (hR1.1.1 y z hxy.2) (hR2.1.1 x y hxy.1)))
      . intro x z x' alpha (Exists.intro y h) hx
        cases h with
        | inl hxy =>
          cases hR1.1.2 x y x' alpha hxy.1 hx with | intro y' hy' =>
            cases hy' with | intro y'' hy'' =>
              cases isBranchingBisim_eventualStep hR2.1 hxy.2 hy''.1 with | intro z' hz' =>
                cases hz' with | intro z'' hz'' =>
                  exact Exists.intro z' (Exists.intro z'' (And.intro hz''.1
                    (And.intro (Exists.intro y' (Or.inl (And.intro hy''.2.1 hz''.2.1)))
                      (Exists.intro y'' (Or.inl (And.intro hy''.2.2 hz''.2.2))))))
        | inr hxy =>
          cases hR2.1.2 x y x' alpha hxy.1 hx with | intro y' hy' =>
            cases hy' with | intro y'' hy'' =>
              cases isBranchingBisim_eventualStep hR1.1 hxy.2 hy''.1 with | intro z' hz' =>
                cases hz' with | intro z'' hz'' =>
                  exact Exists.intro z' (Exists.intro z'' (And.intro hz''.1
                    (And.intro (Exists.intro y' (Or.inr (And.intro hy''.2.1 hz''.2.1)))
                      (Exists.intro y'' (Or.inr (And.intro hy''.2.2 hz''.2.2))))))

/-- Every strong bisimulation on `L.asStrongLTS` is a branching bisimulation on `L`. -/
theorem strongBisim_implies_branchingBisim {X : Type u} {A : Type v} {L : LTSTau X A}
    {s t : X} (h : StrongBisim L.asStrongLTS s t) : BranchingBisim L s t := by
  cases h with | intro R hR =>
    refine Exists.intro R (And.intro (And.intro hR.1.1 ?_) hR.2)
    intro x y x' alpha hxy hx
    cases hR.1.2 x y x' alpha hxy hx with | intro y' hy' =>
      exact Exists.intro y (Exists.intro y'
        (And.intro (And.intro (RedStar.refl y) (L.actStep_to_optStep alpha hy'.1))
          (And.intro hxy hy'.2)))

/-- **Definition 2.18 (Directed Branching Bisimulation):**
A relation `R` such that whenever `R s t` and `s ->>_tau s' ->_(alpha) s''`, there exist
`t', t''` with `t ->>_tau t' ->_(alpha) t''`, `R s' t'`, `R s'' t''`, and `R t'' s''`. -/
def IsDirBranchingBisim {X : Type u} {A : Type v} (L : LTSTau X A) (R : X -> X -> Prop) : Prop :=
  forall s t s' s'' alpha, R s t -> L.eventualStep alpha s s' s'' ->
    exists t' t'', L.eventualStep alpha t t' t'' /\ R s' t' /\ R s'' t'' /\ R t'' s''

/-- Directed branching bisimilarity `s ->_db t` (Definition 2.18). -/
def DirBranchingBisim {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X) : Prop :=
  exists R : X -> X -> Prop, IsDirBranchingBisim L R /\ R s t

/-- Symmetric directed branching bisimilarity `s <->_db t := s ->_db t /\ t ->_db s`. -/
def DirBranchingBisimEquiv {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X) : Prop :=
  DirBranchingBisim L s t /\ DirBranchingBisim L t s

/-- Every branching bisimulation is a directed branching bisimulation. -/
theorem isDirBranchingBisim_of_isBranchingBisim {X : Type u} {A : Type v} {L : LTSTau X A}
    {R : X -> X -> Prop} (hR : IsBranchingBisim L R) : IsDirBranchingBisim L R := by
  intro s t s' s'' alpha hst hev
  cases isBranchingBisim_eventualStep hR hst hev with | intro t' ht' =>
    cases ht' with | intro t'' ht'' =>
      exact Exists.intro t' (Exists.intro t''
        (And.intro ht''.1 (And.intro ht''.2.1 (And.intro ht''.2.2 (hR.1 _ _ ht''.2.2)))))

/-- **Definition 2.21 (Directed Branching Apartness Relation):**
A relation `Q` closed under the directed branching apartness derivation rule `IN_db`. -/
def IsDirBranchingApart {X : Type u} {A : Type v} (L : LTSTau X A) (Q : X -> X -> Prop) : Prop :=
  forall s t s' s'' alpha, L.eventualStep alpha s s' s'' ->
    (forall t' t'', L.eventualStep alpha t t' t'' -> Q s' t' \/ Q s'' t'' \/ Q t'' s'') ->
    Q s t

/-- Impredicative directed branching apartness (Definition 2.21). -/
def DirBranchingApartImp {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X) : Prop :=
  forall Q : X -> X -> Prop, IsDirBranchingApart L Q -> Q s t

mutual
  /-- Inductive directed branching apartness `s #>_db t` generated by rule `IN_db` (Lemma 2.22). -/
  inductive DirBranchingApart {X : Type u} {A : Type v} (L : LTSTau X A) : X -> X -> Prop where
    -- Rule `IN_db`: an eventual `alpha`-step from `s` unmatched by any eventual step from `t`.
    | stepRaw {s t s' s'' : X} {alpha : Option A} :
        L.eventualStep alpha s s' s'' ->
        (forall t' t'', L.eventualStep alpha t t' t'' ->
          BranchingApartTriple L s' t' s'' t'') ->
        DirBranchingApart L s t

  /-- Three-way disjunction `s' #>_db t' \/ s'' #>_db t'' \/ t'' #>_db s''` for rule `IN_db`. -/
  inductive BranchingApartTriple {X : Type u} {A : Type v} (L : LTSTau X A) :
      X -> X -> X -> X -> Prop where
    -- Branch (1): `s' #>_db t'`.
    | left {s' t' s'' t'' : X} :
        DirBranchingApart L s' t' -> BranchingApartTriple L s' t' s'' t''
    -- Branch (2): `s'' #>_db t''`.
    | mid {s' t' s'' t'' : X} :
        DirBranchingApart L s'' t'' -> BranchingApartTriple L s' t' s'' t''
    -- Branch (3): `t'' #>_db s''`.
    | right {s' t' s'' t'' : X} :
        DirBranchingApart L t'' s'' -> BranchingApartTriple L s' t' s'' t''
end

/-- Disjunction constructor for `DirBranchingApart` matching rule `IN_db` directly. -/
theorem DirBranchingApart.step {X : Type u} {A : Type v} {L : LTSTau X A}
    {s t s' s'' : X} {alpha : Option A} (hs : L.eventualStep alpha s s' s'')
    (hbr : forall t' t'', L.eventualStep alpha t t' t'' ->
      DirBranchingApart L s' t' \/ DirBranchingApart L s'' t'' \/ DirBranchingApart L t'' s'') :
    DirBranchingApart L s t :=
  DirBranchingApart.stepRaw hs (fun t' t'' ht => match hbr t' t'' ht with
    | Or.inl h => BranchingApartTriple.left h
    | Or.inr (Or.inl h) => BranchingApartTriple.mid h
    | Or.inr (Or.inr h) => BranchingApartTriple.right h)

/-- Mutual induction principle for `DirBranchingApart` with `Or` branch hypotheses. -/
theorem DirBranchingApart.recOr {X : Type u} {A : Type v} {L : LTSTau X A}
    {motive : X -> X -> Prop}
    (hstep : forall {s t s' s'' : X} {alpha : Option A}, L.eventualStep alpha s s' s'' ->
      (forall t' t'', L.eventualStep alpha t t' t'' ->
        (DirBranchingApart L s' t' /\ motive s' t') \/
        (DirBranchingApart L s'' t'' /\ motive s'' t'') \/
        (DirBranchingApart L t'' s'' /\ motive t'' s'')) ->
      motive s t)
    {s t : X} (h : DirBranchingApart L s t) : motive s t := by
  induction h using DirBranchingApart.rec (motive_2 := fun a b c d _ =>
    (DirBranchingApart L a b /\ motive a b) \/
    (DirBranchingApart L c d /\ motive c d) \/
    (DirBranchingApart L d c /\ motive d c)) with
  | stepRaw hs _ ih => exact hstep hs ih
  | left ha iha => exact Or.inl (And.intro ha iha)
  | mid hc ihc => exact Or.inr (Or.inl (And.intro hc ihc))
  | right hd ihd => exact Or.inr (Or.inr (And.intro hd ihd))

/-- **Lemma 2.22 (Part 1):**
Inductive `DirBranchingApart L s t` coincides with impredicative `DirBranchingApartImp L s t`. -/
theorem lem2_22_dirBranchingApart_iff_imp {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X) :
    DirBranchingApart L s t <-> DirBranchingApartImp L s t := by
  constructor
  . intro h Q hQ
    refine DirBranchingApart.recOr (motive := Q) (fun hs ih => ?_) h
    exact hQ _ _ _ _ _ hs (fun t' t'' ht => match ih t' t'' ht with
      | Or.inl h1 => Or.inl h1.2
      | Or.inr (Or.inl h2) => Or.inr (Or.inl h2.2)
      | Or.inr (Or.inr h3) => Or.inr (Or.inr h3.2))
  . intro himp
    exact himp (DirBranchingApart L) (fun _ _ _ _ _ hs hbr => DirBranchingApart.step hs hbr)

/-- **Lemma 2.22 (Part 2):**
Directed branching apartness is the exact complement of directed branching bisimilarity. -/
theorem lem2_22_dirBranchingApart_iff_not_bisim {X : Type u} {A : Type v} (L : LTSTau X A)
    (s t : X) :
    DirBranchingApart L s t <-> Not (DirBranchingBisim L s t) := by
  constructor
  . intro hap (Exists.intro R (And.intro hR hst))
    refine DirBranchingApart.recOr (motive := fun x y => Not (R x y)) (fun hs ih hxy => ?_) hap hst
    cases hR _ _ _ _ _ hxy hs with | intro t' ht' =>
      cases ht' with | intro t'' ht'' =>
        cases ih t' t'' ht''.1 with
        | inl h1 => exact h1.2 ht''.2.1
        | inr h23 =>
          cases h23 with
          | inl h2 => exact h2.2 ht''.2.2.1
          | inr h3 => exact h3.2 ht''.2.2.2
  . intro hnb
    rcases Classical.em (DirBranchingApart L s t) with hap | hnap
    . exact hap
    . refine False.elim (hnb (Exists.intro (fun x y => Not (DirBranchingApart L x y))
        (And.intro ?_ hnap)))
      intro x y x' x'' alpha hxy hx
      rcases Classical.em (exists t' t'', L.eventualStep alpha y t' t'' /\
          Not (DirBranchingApart L x' t') /\ Not (DirBranchingApart L x'' t'') /\
          Not (DirBranchingApart L t'' x'')) with hex | hno
      . exact hex
      . refine False.elim (hxy (DirBranchingApart.step hx (fun t' t'' ht => ?_)))
        rcases Classical.em (DirBranchingApart L x' t') with h1 | h1
        . exact Or.inl h1
        . rcases Classical.em (DirBranchingApart L x'' t'') with h2 | h2
          . exact Or.inr (Or.inl h2)
          . rcases Classical.em (DirBranchingApart L t'' x'') with h3 | h3
            . exact Or.inr (Or.inr h3)
            . exact False.elim (hno (Exists.intro t' (Exists.intro t''
                (And.intro ht (And.intro h1 (And.intro h2 h3))))))

/-- **Lemma 2.23 (Stuttering Lemma for Directed Branching Apartness):**
If `s #>_db t`, then `r ->>_tau s -> r #>_db t` and `t ->>_tau q -> s #>_db q`. -/
theorem lem2_23_apart_stuttering {X : Type u} {A : Type v} (L : LTSTau X A) {s t : X}
    (hap : DirBranchingApart L s t) :
    (forall r, L.tauStar r s -> DirBranchingApart L r t) /\
    (forall q, L.tauStar t q -> DirBranchingApart L s q) := by
  cases hap with | stepRaw hs hbr =>
    refine And.intro ?_ ?_
    . intro r hrs
      refine DirBranchingApart.stepRaw (And.intro (RedStar.trans hrs hs.1) hs.2) hbr
    . intro q htq
      refine DirBranchingApart.stepRaw hs (fun q' q'' hq => ?_)
      exact hbr q' q'' (And.intro (RedStar.trans htq hq.1) hq.2)

/-- **Lemma 2.19 (Stuttering Lemma for Directed Branching Bisimulation):**
Derived directly by contraposition from Lemmas 2.22 and 2.23. -/
theorem lem2_19_bisim_stuttering {X : Type u} {A : Type v} (L : LTSTau X A) {s t : X}
    (hdb : DirBranchingBisim L s t) :
    (forall q, L.tauStar s q -> DirBranchingBisim L q t) /\
    (forall r, L.tauStar r t -> DirBranchingBisim L s r) := by
  have hnap : Not (DirBranchingApart L s t) :=
    fun hap => (lem2_22_dirBranchingApart_iff_not_bisim L s t).mp hap hdb
  refine And.intro ?_ ?_
  . intro q hsq
    rcases Classical.em (DirBranchingBisim L q t) with h | hn
    . exact h
    . exact False.elim (hnap ((lem2_23_apart_stuttering L
        ((lem2_22_dirBranchingApart_iff_not_bisim L q t).mpr hn)).1 s hsq))
  . intro r hrt
    rcases Classical.em (DirBranchingBisim L s r) with h | hn
    . exact h
    . exact False.elim (hnap ((lem2_23_apart_stuttering L
        ((lem2_22_dirBranchingApart_iff_not_bisim L s r).mpr hn)).2 t hrt))

/-- **Theorem 2.20:**
Two states are branching bisimilar iff they are directed branching bisimilar in both
directions (`s <->_b t <-> s ->_db t /\ t ->_db s`). -/
theorem thm2_20_branchingBisim_iff_dir {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X) :
    BranchingBisim L s t <-> DirBranchingBisim L s t /\ DirBranchingBisim L t s := by
  constructor
  . intro (Exists.intro R (And.intro hR hst))
    have hdir := isDirBranchingBisim_of_isBranchingBisim hR
    exact And.intro (Exists.intro R (And.intro hdir hst))
      (Exists.intro R (And.intro hdir (hR.1 s t hst)))
  . intro (And.intro hst hts)
    refine Exists.intro (DirBranchingBisimEquiv L) (And.intro (And.intro ?_ ?_) (And.intro hst hts))
    . exact fun _ _ h => And.intro h.2 h.1
    . intro x y x' alpha (And.intro (Exists.intro R (And.intro hR hxy)) hyx) hx
      have hev : L.eventualStep alpha x x x' :=
        And.intro (RedStar.refl x) (L.actStep_to_optStep alpha hx)
      cases hR x y x x' alpha hxy hev with | intro y' hy' =>
        cases hy' with | intro y'' hy'' =>
          have hxy' : DirBranchingBisim L x y' := Exists.intro R (And.intro hR hy''.2.1)
          have hy'x : DirBranchingBisim L y' x := (lem2_19_bisim_stuttering L hyx).1 y' hy''.1.1
          have hx'y'' : DirBranchingBisim L x' y'' := Exists.intro R (And.intro hR hy''.2.2.1)
          have hy''x' : DirBranchingBisim L y'' x' := Exists.intro R (And.intro hR hy''.2.2.2)
          exact Exists.intro y' (Exists.intro y''
            (And.intro hy''.1 (And.intro (And.intro hxy' hy'x) (And.intro hx'y'' hy''x'))))

/-! ## Section 2: Branching Hennessy-Milner Theorems (`Thms. 2.24, 2.26, 2.6`) -/

private theorem phmlu_collect_branches {X : Type u} {A : Type v} (L : LTSTau X A)
    (s' s'' : X) (alpha : Option A) (t : X) :
    forall ps : List (Prod X X),
      (forall p, Membership.mem ps p -> L.eventualStep alpha t p.1 p.2 ->
        (exists d, PHMLU.sat L s' d /\ Not (PHMLU.sat L p.1 d)) \/
        (exists p1, PHMLU.sat L s'' p1 /\ Not (PHMLU.sat L p.2 p1)) \/
        (exists p2, PHMLU.sat L p.2 p2 /\ Not (PHMLU.sat L s'' p2))) ->
      exists delta psi1 psi2 : PHMLU A,
        PHMLU.sat L s' delta /\ PHMLU.sat L s'' psi1 /\ Not (PHMLU.sat L s'' psi2) /\
        forall p, Membership.mem ps p -> L.eventualStep alpha t p.1 p.2 ->
          Not (PHMLU.sat L p.1 delta) \/ Not (PHMLU.sat L p.2 psi1) \/ PHMLU.sat L p.2 psi2
  | [], _ => Exists.intro .top (Exists.intro .top (Exists.intro .bot
      (And.intro trivial (And.intro trivial (And.intro (fun h => (PHMLU.sat_bot L s'').mp h)
        (fun _ h => False.elim (List.not_mem_nil h)))))))
  | u :: rest, h => by
    cases phmlu_collect_branches L s' s'' alpha t rest
        (fun p hp => h p (List.mem_cons_of_mem _ hp)) with | intro dR hdR =>
      cases hdR with | intro p1R hp1R =>
        cases hp1R with | intro p2R hp2R =>
          rcases Classical.em (L.eventualStep alpha t u.1 u.2) with hev | hnev
          . cases h u List.mem_cons_self hev with
            | inl hd =>
              cases hd with | intro d hsd =>
                refine Exists.intro (.conj d dR) (Exists.intro p1R (Exists.intro p2R
                  (And.intro (And.intro hsd.1 hp2R.1) (And.intro hp2R.2.1 (And.intro hp2R.2.2.1 ?_)))))
                intro p hp hpev
                rcases List.mem_cons.mp hp with rfl | hprest
                . exact Or.inl (fun hcon => hsd.2 hcon.1)
                . cases hp2R.2.2.2 p hprest hpev with
                  | inl h1 => exact Or.inl (fun hcon => h1 hcon.2)
                  | inr h23 => exact Or.inr h23
            | inr h23 =>
              cases h23 with
              | inl hp1 =>
                cases hp1 with | intro q1 hsq1 =>
                  refine Exists.intro dR (Exists.intro (.conj q1 p1R) (Exists.intro p2R
                    (And.intro hp2R.1 (And.intro (And.intro hsq1.1 hp2R.2.1)
                      (And.intro hp2R.2.2.1 ?_)))))
                  intro p hp hpev
                  rcases List.mem_cons.mp hp with rfl | hprest
                  . exact Or.inr (Or.inl (fun hcon => hsq1.2 hcon.1))
                  . cases hp2R.2.2.2 p hprest hpev with
                    | inl h1 => exact Or.inl h1
                    | inr h23' =>
                      cases h23' with
                      | inl h2 => exact Or.inr (Or.inl (fun hcon => h2 hcon.2))
                      | inr h3 => exact Or.inr (Or.inr h3)
              | inr hp2 =>
                cases hp2 with | intro q2 hsq2 =>
                  refine Exists.intro dR (Exists.intro p1R (Exists.intro (.disj q2 p2R)
                    (And.intro hp2R.1 (And.intro hp2R.2.1 (And.intro (fun hdisj => ?_) ?_)))))
                  . cases (PHMLU.sat_disj L s'' q2 p2R).mp hdisj with
                    | inl h1 => exact hsq2.2 h1
                    | inr h2 => exact hp2R.2.2.1 h2
                  . intro p hp hpev
                    rcases List.mem_cons.mp hp with rfl | hprest
                    . exact Or.inr (Or.inr ((PHMLU.sat_disj L p.2 q2 p2R).mpr (Or.inl hsq2.1)))
                    . cases hp2R.2.2.2 p hprest hpev with
                      | inl h1 => exact Or.inl h1
                      | inr h23' =>
                        cases h23' with
                        | inl h2 => exact Or.inr (Or.inl h2)
                        | inr h3 => exact Or.inr (Or.inr ((PHMLU.sat_disj L p.2 q2 p2R).mpr (Or.inr h3)))
          . refine Exists.intro dR (Exists.intro p1R (Exists.intro p2R
              (And.intro hp2R.1 (And.intro hp2R.2.1 (And.intro hp2R.2.2.1 ?_)))))
            intro p hp hpev
            rcases List.mem_cons.mp hp with rfl | hprest
            . exact False.elim (hnev hpev)
            . exact hp2R.2.2.2 p hprest hpev

/-- **Theorem 2.24 (Part 1 - Directed Branching Apartness via `PHMLU`):**
In an image-finite `LTS_tau`, `s #>_db t` iff there exists a positive distinguishing `PHMLU`
formula `phi in ThP(s) - ThP(t)`. -/
theorem thm2_24_dirBranchingApart_iff_phmlu {X : Type u} {A : Type v}
    (L : LTSTau X A) (hfin : L.ImageFinite) (s t : X) :
    DirBranchingApart L s t <->
      exists phi : PHMLU A, PHMLU.sat L s phi /\ Not (PHMLU.sat L t phi) := by
  constructor
  . intro hap
    refine DirBranchingApart.recOr (motive := fun s t =>
      exists phi : PHMLU A, PHMLU.sat L s phi /\ Not (PHMLU.sat L t phi)) ?_ hap
    intro s t s' s'' alpha hs ih
    cases hfin.eventualStep_predFinite t alpha with | intro ps hps =>
      have hbr : forall p, Membership.mem ps p -> L.eventualStep alpha t p.1 p.2 ->
          (exists d, PHMLU.sat L s' d /\ Not (PHMLU.sat L p.1 d)) \/
          (exists p1, PHMLU.sat L s'' p1 /\ Not (PHMLU.sat L p.2 p1)) \/
          (exists p2, PHMLU.sat L p.2 p2 /\ Not (PHMLU.sat L s'' p2)) := by
        intro p _ hp
        cases ih p.1 p.2 hp with
        | inl h1 => exact Or.inl h1.2
        | inr h23 =>
          cases h23 with
          | inl h2 => exact Or.inr (Or.inl h2.2)
          | inr h3 => exact Or.inr (Or.inr h3.2)
      cases phmlu_collect_branches L s' s'' alpha t ps hbr with | intro delta hd =>
        cases hd with | intro psi1 hp1 =>
          cases hp1 with | intro psi2 hp2 =>
            refine Exists.intro (.untilDiff delta alpha psi1 psi2) (And.intro ?_ ?_)
            . exact (PHMLU.sat_untilDiff_iff L s delta alpha psi1 psi2).mpr
                (Exists.intro s' (Exists.intro s''
                  (And.intro hs (And.intro hp2.1 (And.intro hp2.2.1 hp2.2.2.1)))))
            . intro htsat
              rw [PHMLU.sat_untilDiff_iff] at htsat
              cases htsat with | intro t' ht' =>
                cases ht' with | intro t'' ht'' =>
                  cases hp2.2.2.2 (Prod.mk t' t'') (hps (Prod.mk t' t'') ht''.1) ht''.1 with
                  | inl hbad => exact hbad ht''.2.1
                  | inr h23 =>
                    cases h23 with
                    | inl hbad => exact hbad ht''.2.2.1
                    | inr hbad => exact ht''.2.2.2 hbad
  . intro (Exists.intro phi (And.intro hs hnt))
    induction phi generalizing s t with
    | top => exact False.elim (hnt trivial)
    | bot => exact False.elim ((PHMLU.sat_bot L s).mp hs)
    | conj p1 p2 ih1 ih2 =>
      rcases Classical.em (PHMLU.sat L t p1) with ht1 | hnt1
      . exact ih2 s t hs.2 (fun ht2 => hnt (And.intro ht1 ht2))
      . exact ih1 s t hs.1 hnt1
    | disj p1 p2 ih1 ih2 =>
      cases (PHMLU.sat_disj L s p1 p2).mp hs with
      | inl hs1 => exact ih1 s t hs1 (fun ht1 => hnt ((PHMLU.sat_disj L t p1 p2).mpr (Or.inl ht1)))
      | inr hs2 => exact ih2 s t hs2 (fun ht2 => hnt ((PHMLU.sat_disj L t p1 p2).mpr (Or.inr ht2)))
    | untilDiff delta alpha psi1 psi2 ihd ih1 ih2 =>
      rw [PHMLU.sat_untilDiff_iff] at hs
      cases hs with | intro s' hs' =>
        cases hs' with | intro s'' hs'' =>
          refine DirBranchingApart.step hs''.1 (fun t' t'' ht => ?_)
          rcases Classical.em (PHMLU.sat L t' delta) with htd | hntd
          . rcases Classical.em (PHMLU.sat L t'' psi1) with htp1 | hntp1
            . have htp2 : PHMLU.sat L t'' psi2 := by
                rcases Classical.em (PHMLU.sat L t'' psi2) with h2 | hn2
                . exact h2
                . refine False.elim (hnt ((PHMLU.sat_untilDiff_iff L t delta alpha psi1 psi2).mpr ?_))
                  exact Exists.intro t' (Exists.intro t''
                    (And.intro ht (And.intro htd (And.intro htp1 hn2))))
              exact Or.inr (Or.inr (ih2 t'' s'' htp2 hs''.2.2.2))
            . exact Or.inr (Or.inl (ih1 s'' t'' hs''.2.2.1 hntp1))
          . exact Or.inl (ihd s' t' hs''.2.1 hntd)

/-- **Theorem 2.24 (Part 2 - Directed Branching Hennessy-Milner Theorem):**
In an image-finite `LTS_tau`, `s ->_db t` iff `ThP(s) <= ThP(t)`. -/
theorem thm2_24_dirBranchingBisim_iff_thP_subset {X : Type u} {A : Type v}
    (L : LTSTau X A) (hfin : L.ImageFinite) (s t : X) :
    DirBranchingBisim L s t <-> forall phi : PHMLU A, PHMLU.sat L s phi -> PHMLU.sat L t phi := by
  constructor
  . intro hdb phi hs
    rcases Classical.em (PHMLU.sat L t phi) with ht | hnt
    . exact ht
    . have hap : DirBranchingApart L s t :=
        (thm2_24_dirBranchingApart_iff_phmlu L hfin s t).mpr
          (Exists.intro phi (And.intro hs hnt))
      exact False.elim ((lem2_22_dirBranchingApart_iff_not_bisim L s t).mp hap hdb)
  . intro hsub
    rcases Classical.em (DirBranchingBisim L s t) with hdb | hndb
    . exact hdb
    . have hap : DirBranchingApart L s t :=
        (lem2_22_dirBranchingApart_iff_not_bisim L s t).mpr hndb
      cases (thm2_24_dirBranchingApart_iff_phmlu L hfin s t).mp hap with
      | intro phi hphi => exact False.elim (hphi.2 (hsub phi hphi.1))

/-- **Theorem 2.26:**
In any `LTS_tau` (unconditional), `s ->_db t` iff there exists `r` with `t ->>_tau r` and
`s <->_db r`. -/
theorem thm2_26_dirBranchingBisim_iff_tau_equiv {X : Type u} {A : Type v}
    (L : LTSTau X A) (s t : X) :
    DirBranchingBisim L s t <-> exists r, L.tauStar t r /\ DirBranchingBisimEquiv L s r := by
  constructor
  . intro (Exists.intro R (And.intro hR hst))
    have hev : L.eventualStep none s s s := And.intro (RedStar.refl s) (Or.inl rfl)
    cases hR s t s s none hst hev with | intro t' ht' =>
      cases ht' with | intro t'' ht'' =>
        have htr : L.tauStar t t'' := RedStar.trans ht''.1.1 (RedStar.of_redRefl ht''.1.2)
        exact Exists.intro t'' (And.intro htr
          (And.intro (Exists.intro R (And.intro hR ht''.2.2.1))
            (Exists.intro R (And.intro hR ht''.2.2.2))))
  . intro (Exists.intro r (And.intro htr hsr))
    exact (lem2_19_bisim_stuttering L hsr.1).2 t htr

/-- **Corollary 2.27:**
In an image-finite `LTS_tau`, `ThP(s) <= ThP(t)` iff there exists `t'` with `t ->>_tau t'`
and `ThP(s) = ThP(t')`. -/
theorem cor2_27_thP_subset_iff_tau_thP_eq {X : Type u} {A : Type v}
    (L : LTSTau X A) (hfin : L.ImageFinite) (s t : X) :
    (forall phi : PHMLU A, PHMLU.sat L s phi -> PHMLU.sat L t phi) <->
      exists t', L.tauStar t t' /\
        (forall phi : PHMLU A, PHMLU.sat L s phi <-> PHMLU.sat L t' phi) := by
  rw [<- thm2_24_dirBranchingBisim_iff_thP_subset L hfin s t, thm2_26_dirBranchingBisim_iff_tau_equiv]
  constructor
  . intro (Exists.intro r (And.intro htr hsr))
    refine Exists.intro r (And.intro htr (fun phi => Iff.intro ?_ ?_))
    . exact (thm2_24_dirBranchingBisim_iff_thP_subset L hfin s r).mp hsr.1 phi
    . exact (thm2_24_dirBranchingBisim_iff_thP_subset L hfin r s).mp hsr.2 phi
  . intro (Exists.intro t' (And.intro htr heq))
    refine Exists.intro t' (And.intro htr (And.intro ?_ ?_))
    . exact (thm2_24_dirBranchingBisim_iff_thP_subset L hfin s t').mpr (fun phi h => (heq phi).mp h)
    . exact (thm2_24_dirBranchingBisim_iff_thP_subset L hfin t' s).mpr (fun phi h => (heq phi).mpr h)

/-- **Theorem 2.6 (De Nicola & Vaandrager 1995, with explicit `ImageFinite` hypothesis):**
In an image-finite `LTS_tau`, two states are branching bisimilar iff they satisfy the same
`HMLU` formulas (`s <->_b t <-> Th(s) = Th(t)`). -/
theorem thm2_6_dnv95_branchingBisim_iff_th_eq {X : Type u} {A : Type v}
    (L : LTSTau X A) (hfin : L.ImageFinite) (s t : X) :
    BranchingBisim L s t <-> forall phi : HMLU A, HMLU.sat L s phi <-> HMLU.sat L t phi := by
  rw [thm2_20_branchingBisim_iff_dir L s t, <- cor2_17_thP_eq_iff_th_eq L s t]
  rw [thm2_24_dirBranchingBisim_iff_thP_subset L hfin s t,
      thm2_24_dirBranchingBisim_iff_thP_subset L hfin t s]
  constructor
  . intro (And.intro h1 h2) p; exact Iff.intro (h1 p) (h2 p)
  . intro h; exact And.intro (fun p hp => (h p).mp hp) (fun p hp => (h p).mpr hp)

/-! ## Section 3: Unconditional Theorem 2.28 & Section 2.4 Process-Sum Witnesses -/

/-- Combined directed strong-or-branching relation `->_{dsb} := ->_{ds} \/ ->_{db}` (Sec. 2.4). -/
def DirStrongOrBranchingBisim {X : Type u} {A : Type v} (L : LTSTau X A) (p q : X) : Prop :=
  DirStrongBisim L.asStrongLTS p q \/ DirBranchingBisim L p q

/-- **Coinductive Lemma `R1` (Unconditional):**
If `u ->_db v` and `u ->>_tau v`, then `u <->_b v`, proved directly via the symmetric
branching bisimulation `T(x, y) := (x <->_b y) \/ (x ->_db y /\ x ->>_tau y) \/ (y ->_db x /\ y ->>_tau x)`. -/
theorem lem_r1_dirBranching_tau_implies_bisim {X : Type u} {A : Type v} (L : LTSTau X A)
    {u v : X} (hdb : DirBranchingBisim L u v) (htau : L.tauStar u v) :
    BranchingBisim L u v := by
  let T : X -> X -> Prop := fun x y =>
    BranchingBisim L x y \/
    (DirBranchingBisim L x y /\ L.tauStar x y) \/
    (DirBranchingBisim L y x /\ L.tauStar y x)
  refine Exists.intro T (And.intro (And.intro ?_ ?_) (Or.inr (Or.inl (And.intro hdb htau))))
  . intro x y hxy
    cases hxy with
    | inl hb => exact Or.inl (branchingBisim_symm hb)
    | inr hlr =>
      cases hlr with
      | inl h => exact Or.inr (Or.inr h)
      | inr h => exact Or.inr (Or.inl h)
  . intro x y x' alpha hxy hx
    cases hxy with
    | inl hb =>
      cases hb with | intro B hB =>
        cases hB.1.2 x y x' alpha hB.2 hx with | intro y' hy' =>
          cases hy' with | intro y'' hy'' =>
            exact Exists.intro y' (Exists.intro y''
              (And.intro hy''.1 (And.intro (Or.inl (Exists.intro B (And.intro hB.1 hy''.2.1)))
                (Or.inl (Exists.intro B (And.intro hB.1 hy''.2.2))))))
    | inr hlr =>
      cases hlr with
      | inl hfwd =>
        cases hfwd.1 with | intro R hR =>
          have hev : L.eventualStep alpha x x x' :=
            And.intro (RedStar.refl x) (L.actStep_to_optStep alpha hx)
          cases hR.1 x y x x' alpha hR.2 hev with | intro y' hy' =>
            cases hy' with | intro y'' hy'' =>
              have hxy' : DirBranchingBisim L x y' := Exists.intro R (And.intro hR.1 hy''.2.1)
              have htxy' : L.tauStar x y' := RedStar.trans hfwd.2 hy''.1.1
              have hx'y'' : BranchingBisim L x' y'' := (thm2_20_branchingBisim_iff_dir L x' y'').mpr
                (And.intro (Exists.intro R (And.intro hR.1 hy''.2.2.1))
                  (Exists.intro R (And.intro hR.1 hy''.2.2.2)))
              exact Exists.intro y' (Exists.intro y''
                (And.intro hy''.1 (And.intro (Or.inr (Or.inl (And.intro hxy' htxy')))
                  (Or.inl hx'y''))))
      | inr hbwd =>
        exact Exists.intro x (Exists.intro x'
          (And.intro (And.intro hbwd.2 (L.actStep_to_optStep alpha hx))
            (And.intro (Or.inl (branchingBisim_refl L x)) (Or.inl (branchingBisim_refl L x')))))

/-- **Coinductive Lemma `R2` (Unconditional):**
If `a ->_db b` and `b <->_b c`, then `a ->_db c`, proved directly via the relational composition
`U(x, z) := exists y, x ->_db y /\ y <->_b z`. -/
theorem lem_r2_dirBranching_comp_bisim {X : Type u} {A : Type v} (L : LTSTau X A)
    {a b c : X} (hab : DirBranchingBisim L a b) (hbc : BranchingBisim L b c) :
    DirBranchingBisim L a c := by
  let U : X -> X -> Prop := fun x z => exists y, DirBranchingBisim L x y /\ BranchingBisim L y z
  refine Exists.intro U (And.intro ?_ (Exists.intro b (And.intro hab hbc)))
  intro x z x' x'' alpha (Exists.intro y (And.intro (Exists.intro R (And.intro hR hRxy))
      (Exists.intro B (And.intro hB hByz)))) hev
  cases hR x y x' x'' alpha hRxy hev with | intro y' hy' =>
    cases hy' with | intro y'' hy'' =>
      cases isBranchingBisim_eventualStep hB hByz hy''.1 with | intro z' hz' =>
        cases hz' with | intro z'' hz'' =>
          have hx'y' : DirBranchingBisim L x' y' := Exists.intro R (And.intro hR hy''.2.1)
          have hx''y'' : DirBranchingBisim L x'' y'' := Exists.intro R (And.intro hR hy''.2.2.1)
          have hy''x'' : DirBranchingBisim L y'' x'' := Exists.intro R (And.intro hR hy''.2.2.2)
          have hx''b_y'' : BranchingBisim L x'' y'' :=
            (thm2_20_branchingBisim_iff_dir L x'' y'').mpr (And.intro hx''y'' hy''x'')
          have hy'z' : BranchingBisim L y' z' := Exists.intro B (And.intro hB hz''.2.1)
          have hy''z'' : BranchingBisim L y'' z'' := Exists.intro B (And.intro hB hz''.2.2)
          have hz''x''_b : BranchingBisim L z'' x'' :=
            branchingBisim_trans (branchingBisim_symm hy''z'') (branchingBisim_symm hx''b_y'')
          have hz''_dir_x'' : DirBranchingBisim L z'' x'' :=
            ((thm2_20_branchingBisim_iff_dir L z'' x'').mp hz''x''_b).1
          exact Exists.intro z' (Exists.intro z'' (And.intro hz''.1
            (And.intro (Exists.intro y' (And.intro hx'y' hy'z'))
              (And.intro (Exists.intro y'' (And.intro hx''y'' hy''z''))
                (Exists.intro x'' (And.intro hz''_dir_x'' (branchingBisim_refl L x'')))))))

private theorem dirStrongBisim_tauPlus {X : Type u} {A : Type v} (L : LTSTau X A) :
    forall {y y' : X}, L.tauPlus y y' ->
      forall {x : X}, DirStrongBisim L.asStrongLTS y x ->
      exists x', L.tauPlus x x' /\ StrongBisim L.asStrongLTS y' x' := by
  intro y y' hplus
  induction hplus with
  | single hstep =>
    intro x hyx
    cases hyx with | intro R hR =>
      cases hR.1 _ x _ none hR.2 hstep with | intro x1 hx1 =>
        have hbis : StrongBisim L.asStrongLTS _ x1 :=
          (thm1_13_strongBisim_iff_dir L.asStrongLTS _ x1).mpr
            (And.intro (Exists.intro R (And.intro hR.1 hx1.2.1))
              (Exists.intro R (And.intro hR.1 hx1.2.2)))
        exact Exists.intro x1 (And.intro (RedPlus.single hx1.1) hbis)
  | tail _ hstep ih =>
    intro x hyx
    cases ih hyx with | intro x0 hx0 =>
      cases hx0.2 with | intro R hR =>
        cases hR.1.2 _ x0 _ none hR.2 hstep with | intro x1 hx1 =>
          exact Exists.intro x1 (And.intro (RedPlus.tail hx0.1 hx1.1)
            (Exists.intro R (And.intro hR.1 hx1.2)))

private theorem branchingBisim_of_dirStrong_and_dirBranching {X : Type u} {A : Type v}
    (L : LTSTau X A) {p q : X} (hps : DirStrongBisim L.asStrongLTS p q)
    (hqb : DirBranchingBisim L q p) : BranchingBisim L p q := by
  let S : X -> X -> Prop := fun x y =>
    BranchingBisim L x y \/
    (DirStrongBisim L.asStrongLTS x y /\ DirBranchingBisim L y x) \/
    (DirStrongBisim L.asStrongLTS y x /\ DirBranchingBisim L x y)
  refine Exists.intro S (And.intro (And.intro ?_ ?_) (Or.inr (Or.inl (And.intro hps hqb))))
  . intro x y hxy
    cases hxy with
    | inl hb => exact Or.inl (branchingBisim_symm hb)
    | inr hlr =>
      cases hlr with
      | inl h => exact Or.inr (Or.inr h)
      | inr h => exact Or.inr (Or.inl h)
  . intro x y x' alpha hxy hx
    cases hxy with
    | inl hb =>
      cases hb with | intro B hB =>
        cases hB.1.2 x y x' alpha hB.2 hx with | intro y' hy' =>
          cases hy' with | intro y'' hy'' =>
            exact Exists.intro y' (Exists.intro y''
              (And.intro hy''.1 (And.intro (Or.inl (Exists.intro B (And.intro hB.1 hy''.2.1)))
                (Or.inl (Exists.intro B (And.intro hB.1 hy''.2.2))))))
    | inr hlr =>
      cases hlr with
      | inl hfg =>
        cases hfg.1 with | intro R hR =>
          cases hR.1 x y x' alpha hR.2 hx with | intro y' hy' =>
            have hs' : StrongBisim L.asStrongLTS x' y' :=
              (thm1_13_strongBisim_iff_dir L.asStrongLTS x' y').mpr
                (And.intro (Exists.intro R (And.intro hR.1 hy'.2.1))
                  (Exists.intro R (And.intro hR.1 hy'.2.2)))
            exact Exists.intro y (Exists.intro y'
              (And.intro (And.intro (RedStar.refl y) (L.actStep_to_optStep alpha hy'.1))
                (And.intro (Or.inr (Or.inl hfg)) (Or.inl (strongBisim_implies_branchingBisim hs')))))
      | inr hgf =>
        cases hgf.2 with | intro R hR =>
          have hev : L.eventualStep alpha x x x' :=
            And.intro (RedStar.refl x) (L.actStep_to_optStep alpha hx)
          cases hR.1 x y x x' alpha hR.2 hev with | intro y' hy' =>
            cases hy' with | intro y'' hy'' =>
              have hx'y'' : BranchingBisim L x' y'' :=
                (thm2_20_branchingBisim_iff_dir L x' y'').mpr
                  (And.intro (Exists.intro R (And.intro hR.1 hy''.2.2.1))
                    (Exists.intro R (And.intro hR.1 hy''.2.2.2)))
              have hSxy' : S x y' := by
                rcases (redStar_iff_eq_or_redPlus (R := L.tau) (x := y) (y := y')).mp hy''.1.1 with
                  rfl | hplus
                . exact Or.inr (Or.inr hgf)
                . cases dirStrongBisim_tauPlus L hplus hgf.1 with | intro x1 hx1 =>
                    have hx_db_y' : DirBranchingBisim L x y' :=
                      Exists.intro R (And.intro hR.1 hy''.2.1)
                    have hy'_b_x1 : BranchingBisim L y' x1 :=
                      strongBisim_implies_branchingBisim hx1.2
                    have hx_db_x1 : DirBranchingBisim L x x1 :=
                      lem_r2_dirBranching_comp_bisim L hx_db_y' hy'_b_x1
                    have hx_b_x1 : BranchingBisim L x x1 :=
                      lem_r1_dirBranching_tau_implies_bisim L hx_db_x1 hx1.1.toRedStar
                    exact Or.inl (branchingBisim_trans hx_b_x1 (branchingBisim_symm hy'_b_x1))
              exact Exists.intro y' (Exists.intro y''
                (And.intro hy''.1 (And.intro hSxy' (Or.inl hx'y''))))

/-- **Theorem 2.28 (Unconditional Coinductive Repair):**
In ANY `LTS_tau` (without requiring `ImageFinite`), `p <->_b q` iff `p ->_{dsb} q /\ q ->_{dsb} p`.
Proved unconditionally via coinductive Lemmas `R1`, `R2`, and symmetric relation `S(x, y)`,
bypassing the paper's non-image-finite `ThP(p) <= ThP(q)` proof step. -/
theorem thm2_28_branchingBisim_iff_dsb {X : Type u} {A : Type v} (L : LTSTau X A) (p q : X) :
    BranchingBisim L p q <-> DirStrongOrBranchingBisim L p q /\ DirStrongOrBranchingBisim L q p := by
  constructor
  . intro h
    have hdir := (thm2_20_branchingBisim_iff_dir L p q).mp h
    exact And.intro (Or.inr hdir.1) (Or.inr hdir.2)
  . intro (And.intro hpq hqp)
    cases hpq with
    | inl hps =>
      cases hqp with
      | inl hqs =>
        exact strongBisim_implies_branchingBisim
          ((thm1_13_strongBisim_iff_dir L.asStrongLTS p q).mpr (And.intro hps hqs))
      | inr hqb => exact branchingBisim_of_dirStrong_and_dirBranching L hps hqb
    | inr hpb =>
      cases hqp with
      | inl hqs => exact branchingBisim_symm (branchingBisim_of_dirStrong_and_dirBranching L hqs hpb)
      | inr hqb => exact (thm2_20_branchingBisim_iff_dir L p q).mpr (And.intro hpb hqb)

/-! ### Section 2.4 Process-Algebra Sum Construction & Repaired Witness -/

/-- Disjoint sum state space with a fresh sum root `root` for `s + t` (Section 2.4). -/
inductive SumState (X1 : Type u) (X2 : Type w) : Type (max u w) where
  -- Fresh initial state `s + t`.
  | root : SumState X1 X2
  -- Left summand state.
  | inl : X1 -> SumState X1 X2
  -- Right summand state.
  | inr : X2 -> SumState X1 X2
  deriving DecidableEq

/-- Process-algebra sum `s1 + s2` (`sumLTSTau L1 s1 L2 s2`) whose root `.root` performs any step
available from `s1` in `L1` or from `s2` in `L2` (Section 2.4). -/
def sumLTSTau {X1 : Type u} {X2 : Type w} {A : Type v}
    (L1 : LTSTau X1 A) (s1 : X1) (L2 : LTSTau X2 A) (s2 : X2) :
    LTSTau (SumState X1 X2) A where
  base := { step := fun a x y =>
    match x, y with
    | .root, .inl x' => L1.base.step a s1 x'
    | .root, .inr y' => L2.base.step a s2 y'
    | .inl x1, .inl x2 => L1.base.step a x1 x2
    | .inr y1, .inr y2 => L2.base.step a y1 y2
    | _, _ => False }
  tau x y :=
    match x, y with
    | .root, .inl x' => L1.tau s1 x'
    | .root, .inr y' => L2.tau s2 y'
    | .inl x1, .inl x2 => L1.tau x1 x2
    | .inr y1, .inr y2 => L2.tau y1 y2
    | _, _ => False

/-- Two visible action labels `{a, b}` for the Section 2.4 process-sum systems. -/
inductive Sec24Act : Type where
  -- Action `a`.
  | a : Sec24Act
  -- Action `b`.
  | b : Sec24Act
  deriving DecidableEq

/-- State space `{u0, uDead}` for `u = a.0` (`u' = a.0`). -/
inductive U24State : Type where
  -- Initial state `a.0`.
  | u0 : U24State
  -- Deadlock state `0`.
  | uDead : U24State
  deriving DecidableEq

/-- LTS for `u = a.0`. -/
def u24LTS : LTSTau U24State Sec24Act where
  base := { step := fun act x y => act = .a /\ x = .u0 /\ y = .uDead }
  tau _ _ := False

/-- State space `{v0, v1, vDead}` for both `v_orig = tau.(a.0 + b.0)` and
`v_rep = b.0 + tau.a.0`. -/
inductive V24State : Type where
  -- Initial state.
  | v0 : V24State
  -- Intermediate state after silent step `v0 ->_tau v1`.
  | v1 : V24State
  -- Deadlock state `0`.
  | vDead : V24State
  deriving DecidableEq

/-- Printed Section 2.4 process `v_orig = tau.(a.0 + b.0)` (`v0 ->_tau v1`, `v1 ->_a vDead`,
`v1 ->_b vDead`). -/
def v24OrigLTS : LTSTau V24State Sec24Act where
  base := { step := fun act x y =>
    (act = .a /\ x = .v1 /\ y = .vDead) \/ (act = .b /\ x = .v1 /\ y = .vDead) }
  tau x y := x = .v0 /\ y = .v1

/-- Equivalence-class index for the printed Section 2.4 branching bisimulation
`u + v <->_b v`. -/
private def sec24OrigCls : SumState U24State V24State -> Nat
  | .root => 1
  | .inr .v0 => 1
  | .inr .v1 => 1
  | .inl .uDead => 0
  | .inr .vDead => 0
  | .inl .u0 => 2

private theorem sec24_orig_to_v1 {y : SumState U24State V24State} (hy : sec24OrigCls y = 1) :
    (sumLTSTau u24LTS .u0 v24OrigLTS .v0).tauStar y (.inr .v1) := by
  cases y with
  | root => exact RedStar.single (And.intro rfl rfl)
  | inl u => cases u <;> cases hy
  | inr v =>
    cases v with
    | v0 => exact RedStar.single (And.intro rfl rfl)
    | v1 => exact RedStar.refl _
    | vDead => cases hy

/-- **Control Check (`[Geuvers25-P2-2]`):**
For the printed Section 2.4 diagram `u = a.0`, `v = tau.(a.0 + b.0)`, `u + v` is in fact
branching bisimilar to `v` (`u + v <->_b v`, hence `u + v ->_db v`). -/
theorem sec24_printed_diagram_sum_bisim :
    let sumL := sumLTSTau u24LTS .u0 v24OrigLTS .v0
    BranchingBisim sumL .root (.inr .v0) /\ DirBranchingBisim sumL .root (.inr .v0) := by
  let sumL := sumLTSTau u24LTS .u0 v24OrigLTS .v0
  let R : SumState U24State V24State -> SumState U24State V24State -> Prop :=
    fun x y => sec24OrigCls x = sec24OrigCls y
  have hB : IsBranchingBisim sumL R := by
    refine And.intro (fun _ _ h => h.symm) ?_
    intro x y x' alpha hxy hx
    cases x with
    | root =>
      have hy1 : sec24OrigCls y = 1 := hxy.symm
      cases alpha with
      | none =>
        cases x' with
        | root => cases hx
        | inl _ => cases hx
        | inr w =>
          cases hx.1; cases hx.2
          exact Exists.intro (.inr .v1) (Exists.intro (.inr .v1)
            (And.intro (And.intro (sec24_orig_to_v1 hy1) (Or.inl rfl)) (And.intro rfl rfl)))
      | some act =>
        cases act with
        | a =>
          cases x' with
          | root => cases hx
          | inl u' =>
            cases hx.2.1; cases hx.2.2
            cases y with
            | root =>
              exact Exists.intro (SumState.root : SumState U24State V24State)
                (Exists.intro (.inl .uDead) (And.intro
                  (And.intro (RedStar.refl _) (And.intro rfl (And.intro rfl rfl))) (And.intro rfl rfl)))
            | inl u => cases u <;> cases hy1
            | inr v =>
              cases v with
              | v0 =>
                exact Exists.intro (.inr .v1) (Exists.intro (.inr .vDead) (And.intro
                  (And.intro (RedStar.single (And.intro rfl rfl)) (Or.inl (And.intro rfl (And.intro rfl rfl))))
                  (And.intro rfl rfl)))
              | v1 =>
                exact Exists.intro (.inr .v1) (Exists.intro (.inr .vDead) (And.intro
                  (And.intro (RedStar.refl _) (Or.inl (And.intro rfl (And.intro rfl rfl))))
                  (And.intro rfl rfl)))
              | vDead => cases hy1
          | inr _ => rcases hx with h | h <;> cases h.2.1
        | b => cases x' <;> simp [sumL, sumLTSTau, u24LTS, v24OrigLTS, LTSTau.actStep] at hx
    | inl u =>
      cases u with
      | u0 =>
        have hy2 : y = .inl .u0 := by
          cases y with
          | root => cases hxy
          | inl w => cases w <;> first | rfl | cases hxy
          | inr w => cases w <;> cases hxy
        subst hy2
        exact Exists.intro (.inl .u0) (Exists.intro x'
          (And.intro (And.intro (RedStar.refl _) (sumL.actStep_to_optStep alpha hx)) (And.intro rfl rfl)))
      | uDead => cases alpha <;> cases x' <;> simp [sumL, sumLTSTau, u24LTS, v24OrigLTS, LTSTau.actStep] at hx
    | inr v =>
      cases v with
      | v0 =>
        cases alpha with
        | none =>
          cases x' with
          | root => cases hx
          | inl _ => cases hx
          | inr _ =>
            cases hx.1; cases hx.2
            exact Exists.intro y (Exists.intro y
              (And.intro (And.intro (RedStar.refl y) (Or.inl rfl)) (And.intro hxy hxy)))
        | some _ => cases x' <;> simp [sumL, sumLTSTau, u24LTS, v24OrigLTS, LTSTau.actStep] at hx
      | v1 =>
        have hy1 : sec24OrigCls y = 1 := hxy.symm
        cases alpha with
        | none => cases x' <;> simp [sumL, sumLTSTau, u24LTS, v24OrigLTS, LTSTau.actStep] at hx
        | some act =>
          cases x' with
          | root => cases hx
          | inl _ => cases hx
          | inr _ =>
            rcases hx with h | h <;> (cases h.1; cases h.2.2)
            . exact Exists.intro (.inr .v1) (Exists.intro (.inr .vDead) (And.intro
                (And.intro (sec24_orig_to_v1 hy1) (Or.inl (And.intro rfl (And.intro rfl rfl))))
                (And.intro rfl rfl)))
            . exact Exists.intro (.inr .v1) (Exists.intro (.inr .vDead) (And.intro
                (And.intro (sec24_orig_to_v1 hy1) (Or.inr (And.intro rfl (And.intro rfl rfl))))
                (And.intro rfl rfl)))
      | vDead => cases alpha <;> cases x' <;> simp [sumL, sumLTSTau, u24LTS, v24OrigLTS, LTSTau.actStep] at hx
  have hBis : BranchingBisim sumL .root (.inr .v0) :=
    Exists.intro R (And.intro hB rfl)
  exact And.intro hBis ((thm2_20_branchingBisim_iff_dir sumL .root (.inr .v0)).mp hBis).1

/-- Repaired Section 2.4 process `v' = b.0 + tau.a.0` (`v0 ->_b vDead`, `v0 ->_tau v1`,
`v1 ->_a vDead`). -/
def v24RepairedLTS : LTSTau V24State Sec24Act where
  base := { step := fun act x y =>
    (act = .b /\ x = .v0 /\ y = .vDead) \/ (act = .a /\ x = .v1 /\ y = .vDead) }
  tau x y := x = .v0 /\ y = .v1

private inductive Sec24RepRel : SumState U24State V24State -> SumState U24State V24State -> Prop where
  | eq (x : SumState U24State V24State) : Sec24RepRel x x
  | u0_v0 : Sec24RepRel (.inl .u0) (.inr .v0)
  | u0_v1 : Sec24RepRel (.inl .u0) (.inr .v1)
  | v1_u0 : Sec24RepRel (.inr .v1) (.inl .u0)
  | uD_vD : Sec24RepRel (.inl .uDead) (.inr .vDead)
  | vD_uD : Sec24RepRel (.inr .vDead) (.inl .uDead)

private theorem sum24Rep_tau_inl {u : U24State} {z : SumState U24State V24State}
    (hz : (sumLTSTau u24LTS .u0 v24RepairedLTS .v0).tauStar (.inl u) z) : z = .inl u := by
  rcases RedStar.cases_head hz with rfl | h
  . rfl
  . cases h with | intro w hw => cases w <;> cases hw.1

private theorem sum24Rep_tau_v1 {z : SumState U24State V24State}
    (hz : (sumLTSTau u24LTS .u0 v24RepairedLTS .v0).tauStar (.inr .v1) z) : z = .inr .v1 := by
  rcases RedStar.cases_head hz with rfl | h
  . rfl
  . cases h with | intro w hw => cases w <;> cases hw.1; cases hw.1.1

private theorem sum24Rep_tau_vD {z : SumState U24State V24State}
    (hz : (sumLTSTau u24LTS .u0 v24RepairedLTS .v0).tauStar (.inr .vDead) z) : z = .inr .vDead := by
  rcases RedStar.cases_head hz with rfl | h
  . rfl
  . cases h with | intro w hw => cases w <;> cases hw.1; cases hw.1.1

private theorem sum24Rep_tau_v0 {z : SumState U24State V24State}
    (hz : (sumLTSTau u24LTS .u0 v24RepairedLTS .v0).tauStar (.inr .v0) z) :
    z = .inr .v0 \/ z = .inr .v1 := by
  rcases RedStar.cases_head hz with rfl | h
  . exact Or.inl rfl
  . cases h with | intro w hw =>
      cases w with
      | root => cases hw.1
      | inl _ => cases hw.1
      | inr v =>
        cases hw.1.1; cases hw.1.2
        exact Or.inr (sum24Rep_tau_v1 hw.2)

/-- **Repaired Section 2.4 Witness (`[Geuvers25-P2-2]`):**
For `u' = a.0` and `v' = b.0 + tau.a.0`:
1. `u' ->_db v'` holds (`sumL.root` excluded; between `.inl .u0` and `.inr .v0`).
2. `phi_sep := (<b> top) <a> top` separates `u' + v'` from `v'` (`u' + v' |= phi_sep` and
   `v' |/= phi_sep`).
3. Therefore `u' + v' #>_db v'` and `~ (u' + v' ->_db v')`. -/
theorem sec24_repaired_sum_counterexample :
    let sumL := sumLTSTau u24LTS .u0 v24RepairedLTS .v0
    let sep : PHMLU Sec24Act := .untilDiff (PHMLU.dia (some .b) .top) (some .a) .top .bot
    DirBranchingBisim sumL (.inl .u0) (.inr .v0) /\
    PHMLU.sat sumL .root sep /\
    Not (PHMLU.sat sumL (.inr .v0) sep) /\
    DirBranchingApart sumL .root (.inr .v0) /\
    Not (DirBranchingBisim sumL .root (.inr .v0)) := by
  let sumL := sumLTSTau u24LTS .u0 v24RepairedLTS .v0
  let sep : PHMLU Sec24Act := .untilDiff (PHMLU.dia (some .b) .top) (some .a) .top .bot
  have hdir : DirBranchingBisim sumL (.inl .u0) (.inr .v0) := by
    refine Exists.intro Sec24RepRel (And.intro ?_ Sec24RepRel.u0_v0)
    intro x y x' x'' alpha hxy hev
    cases hxy with
    | eq x =>
      exact Exists.intro x' (Exists.intro x''
        (And.intro hev (And.intro (.eq x') (And.intro (.eq x'') (.eq x'')))))
    | u0_v0 =>
      have hx' := sum24Rep_tau_inl hev.1; subst hx'
      cases alpha with
      | none =>
        rcases hev.2 with rfl | htau
        . exact Exists.intro (.inr .v1) (Exists.intro (.inr .v1)
            (And.intro (And.intro (RedStar.single (And.intro rfl rfl)) (Or.inl rfl))
              (And.intro .u0_v1 (And.intro .u0_v1 .v1_u0))))
        . cases x'' <;> cases htau
      | some _ =>
        cases x'' with
        | inl _ =>
          cases hev.2.1; cases hev.2.2.2
          exact Exists.intro (.inr .v1) (Exists.intro (.inr .vDead)
            (And.intro (And.intro (RedStar.single (And.intro rfl rfl))
                (Or.inr (And.intro rfl (And.intro rfl rfl))))
              (And.intro .u0_v1 (And.intro .uD_vD .vD_uD))))
        | _ => cases hev.2
    | u0_v1 =>
      have hx' := sum24Rep_tau_inl hev.1; subst hx'
      cases alpha with
      | none =>
        rcases hev.2 with rfl | htau
        . exact Exists.intro (.inr .v1) (Exists.intro (.inr .v1)
            (And.intro (And.intro (RedStar.refl _) (Or.inl rfl))
              (And.intro .u0_v1 (And.intro .u0_v1 .v1_u0))))
        . cases x'' <;> cases htau
      | some _ =>
        cases x'' with
        | inl _ =>
          cases hev.2.1; cases hev.2.2.2
          exact Exists.intro (.inr .v1) (Exists.intro (.inr .vDead)
            (And.intro (And.intro (RedStar.refl _) (Or.inr (And.intro rfl (And.intro rfl rfl))))
              (And.intro .u0_v1 (And.intro .uD_vD .vD_uD))))
        | _ => cases hev.2
    | v1_u0 =>
      have hx' := sum24Rep_tau_v1 hev.1; subst hx'
      cases alpha with
      | none =>
        rcases hev.2 with rfl | htau
        . exact Exists.intro (.inl .u0) (Exists.intro (.inl .u0)
            (And.intro (And.intro (RedStar.refl _) (Or.inl rfl))
              (And.intro .v1_u0 (And.intro .v1_u0 .u0_v1))))
        . cases x'' <;> simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS] at htau
      | some _ =>
        cases x'' with
        | inr _ =>
          rcases hev.2 with h | h
          . cases h.2.1
          . cases h.1; cases h.2.2
            exact Exists.intro (.inl .u0) (Exists.intro (.inl .uDead)
              (And.intro (And.intro (RedStar.refl _) (And.intro rfl (And.intro rfl rfl)))
                (And.intro .v1_u0 (And.intro .vD_uD .uD_vD))))
        | _ => cases hev.2
    | uD_vD =>
      have hx' := sum24Rep_tau_inl hev.1; subst hx'
      cases alpha with
      | none =>
        rcases hev.2 with rfl | htau
        . exact Exists.intro (.inr .vDead) (Exists.intro (.inr .vDead)
            (And.intro (And.intro (RedStar.refl _) (Or.inl rfl))
              (And.intro .uD_vD (And.intro .uD_vD .vD_uD))))
        . cases x'' <;> cases htau
      | some _ =>
        cases x'' <;>
          simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS, LTSTau.eventualStep, LTSTau.optStep] at hev
    | vD_uD =>
      have hx' := sum24Rep_tau_vD hev.1; subst hx'
      cases alpha with
      | none =>
        rcases hev.2 with rfl | htau
        . exact Exists.intro (.inl .uDead) (Exists.intro (.inl .uDead)
            (And.intro (And.intro (RedStar.refl _) (Or.inl rfl))
              (And.intro .vD_uD (And.intro .vD_uD .uD_vD))))
        . cases x'' <;> simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS] at htau
      | some _ =>
        cases x'' <;>
          simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS, LTSTau.eventualStep, LTSTau.optStep] at hev
  have hroot_sat : PHMLU.sat sumL .root sep := by
    rw [PHMLU.sat_untilDiff_iff]
    refine Exists.intro .root (Exists.intro (.inl .uDead)
      (And.intro (And.intro (RedStar.refl _) (And.intro rfl (And.intro rfl rfl)))
        (And.intro ?_ (And.intro trivial (fun h => (PHMLU.sat_bot sumL _).mp h)))))
    rw [PHMLU.dia, PHMLU.sat_untilDiff_iff]
    exact Exists.intro .root (Exists.intro (.inr .vDead)
      (And.intro (And.intro (RedStar.refl _) (Or.inl (And.intro rfl (And.intro rfl rfl))))
        (And.intro trivial (And.intro trivial (fun h => (PHMLU.sat_bot sumL _).mp h)))))
  have hv0_not : Not (PHMLU.sat sumL (.inr .v0) sep) := by
    intro hsat
    rw [PHMLU.sat_untilDiff_iff] at hsat
    cases hsat with | intro s' hs' =>
      cases hs' with | intro s'' hs'' =>
        rcases sum24Rep_tau_v0 hs''.1.1 with rfl | rfl
        . cases s'' <;>
            simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS, LTSTau.eventualStep, LTSTau.optStep] at hs''
        . have hb := hs''.2.1
          rw [PHMLU.dia, PHMLU.sat_untilDiff_iff] at hb
          cases hb with | intro b' hb' =>
            cases hb' with | intro b'' hb'' =>
              have hbeq := sum24Rep_tau_v1 hb''.1.1; subst hbeq
              cases b'' <;>
                simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS, LTSTau.eventualStep, LTSTau.optStep] at hb''
  have hap : DirBranchingApart sumL .root (.inr .v0) := by
    refine DirBranchingApart.step (s' := .root) (s'' := .inl .uDead) (alpha := some .a)
      (And.intro (RedStar.refl _) (And.intro rfl (And.intro rfl rfl))) (fun t' t'' ht => ?_)
    rcases sum24Rep_tau_v0 ht.1 with rfl | rfl
    . cases t'' <;>
        simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS, LTSTau.eventualStep, LTSTau.optStep] at ht
    . refine Or.inl (DirBranchingApart.step (s' := .root) (s'' := .inr .vDead) (alpha := some .b)
        (And.intro (RedStar.refl _) (Or.inl (And.intro rfl (And.intro rfl rfl))))
        (fun b' b'' hb => ?_))
      have hbeq := sum24Rep_tau_v1 hb.1; subst hbeq
      cases b'' <;>
        simp [sumL, sumLTSTau, u24LTS, v24RepairedLTS, LTSTau.eventualStep, LTSTau.optStep] at hb
  exact And.intro hdir (And.intro hroot_sat (And.intro hv0_not (And.intro hap
    ((lem2_22_dirBranchingApart_iff_not_bisim sumL .root (.inr .v0)).mp hap))))

/-! ## Section 4: Appendix B Constructive Witness Synthesizer & Examples 2.25 / B.1 -/

mutual
  /-- Constructive finite-branching apartness derivation tree `ApartDeriv L s t` in `Type`
  (Appendix B), enabling computable extraction of distinguishing `PHMLU` formulas. -/
  inductive ApartDeriv {X : Type u} {A : Type v} (L : LTSTau X A) :
      X -> X -> Type (max u v) where
    -- Node witnessing `s ->>_tau s' ->_(alpha) s''` and covering all eventual steps from `t`.
    | mk {s t s' s'' : X} {alpha : Option A} {ps : List (Prod X X)}
        (hs : L.eventualStep alpha s s' s'')
        (br : ApartBranches L s' s'' ps)
        (hcover : forall t' t'', L.eventualStep alpha t t' t'' ->
          Membership.mem ps (Prod.mk t' t'')) :
        ApartDeriv L s t

  /-- Constructive list of sub-derivations covering all pairs `(t', t'')` in `ps` (App. B). -/
  inductive ApartBranches {X : Type u} {A : Type v} (L : LTSTau X A) :
      X -> X -> List (Prod X X) -> Type (max u v) where
    -- Empty branch list covering `[]`.
    | nil {s' s'' : X} : ApartBranches L s' s'' []
    -- Branch (1): `s' #>_db t'` covering `(t', t'')`.
    | consLeft {s' s'' t' t'' : X} {ps : List (Prod X X)} :
        ApartDeriv L s' t' -> ApartBranches L s' s'' ps ->
        ApartBranches L s' s'' (Prod.mk t' t'' :: ps)
    -- Branch (2): `s'' #>_db t''` covering `(t', t'')`.
    | consMid {s' s'' t' t'' : X} {ps : List (Prod X X)} :
        ApartDeriv L s'' t'' -> ApartBranches L s' s'' ps ->
        ApartBranches L s' s'' (Prod.mk t' t'' :: ps)
    -- Branch (3): `t'' #>_db s''` covering `(t', t'')`.
    | consRight {s' s'' t' t'' : X} {ps : List (Prod X X)} :
        ApartDeriv L t'' s'' -> ApartBranches L s' s'' ps ->
        ApartBranches L s' s'' (Prod.mk t' t'' :: ps)
end

/-- Smart conjunction on `PHMLU` eliminating redundant `top` units. -/
def smartConjPHMLU {A : Type v} : PHMLU A -> PHMLU A -> PHMLU A
  | .top, q => q
  | p, .top => p
  | p, q => .conj p q

/-- Smart disjunction on `PHMLU` eliminating redundant `bot` units. -/
def smartDisjPHMLU {A : Type v} : PHMLU A -> PHMLU A -> PHMLU A
  | .bot, q => q
  | p, .bot => p
  | p, q => .disj p q

/-- Satisfaction of `smartConjPHMLU` agrees with `PHMLU.conj`. -/
@[simp] theorem sat_smartConjPHMLU {X : Type u} {A : Type v} (L : LTSTau X A) (s : X)
    (p q : PHMLU A) :
    PHMLU.sat L s (smartConjPHMLU p q) <-> PHMLU.sat L s p /\ PHMLU.sat L s q := by
  cases p <;> cases q <;> simp [smartConjPHMLU]

/-- Satisfaction of `smartDisjPHMLU` agrees with `PHMLU.disj`. -/
@[simp] theorem sat_smartDisjPHMLU {X : Type u} {A : Type v} (L : LTSTau X A) (s : X)
    (p q : PHMLU A) :
    PHMLU.sat L s (smartDisjPHMLU p q) <-> PHMLU.sat L s p \/ PHMLU.sat L s q := by
  cases p <;> cases q <;> simp [smartDisjPHMLU]

mutual
  /-- **Appendix B Algorithm 1 (`ApartDeriv -> PHMLU`):**
  Computes a distinguishing `PHMLU` formula from a constructive apartness derivation. -/
  def apartnessToPHMLU {X : Type u} {A : Type v} {L : LTSTau X A} :
      {s t : X} -> ApartDeriv L s t -> PHMLU A
    | _, _, .mk (alpha := alpha) _ br _ =>
      let tr := apartBranchesToTriples br
      .untilDiff tr.1 alpha tr.2.1 tr.2.2

  /-- Accumulates `(delta, psi+, psi-)` triples across `ApartBranches`. -/
  def apartBranchesToTriples {X : Type u} {A : Type v} {L : LTSTau X A} {s' s'' : X} :
      {ps : List (Prod X X)} -> ApartBranches L s' s'' ps ->
      Prod (PHMLU A) (Prod (PHMLU A) (PHMLU A))
    | _, .nil => Prod.mk .top (Prod.mk .top .bot)
    | _, .consLeft d rest =>
      let tr := apartBranchesToTriples rest
      Prod.mk (smartConjPHMLU (apartnessToPHMLU d) tr.1) tr.2
    | _, .consMid d rest =>
      let tr := apartBranchesToTriples rest
      Prod.mk tr.1 (Prod.mk (smartConjPHMLU (apartnessToPHMLU d) tr.2.1) tr.2.2)
    | _, .consRight d rest =>
      let tr := apartBranchesToTriples rest
      Prod.mk tr.1 (Prod.mk tr.2.1 (smartDisjPHMLU (apartnessToPHMLU d) tr.2.2))
end

mutual
  /-- Every constructive `ApartDeriv L s t` embeds into `DirBranchingApart L s t`. -/
  theorem apartDeriv_to_prop {X : Type u} {A : Type v} {L : LTSTau X A} :
      {s t : X} -> ApartDeriv L s t -> DirBranchingApart L s t
    | _, _, .mk hs br hcover =>
      DirBranchingApart.step hs (fun t' t'' ht =>
        apartBranches_to_prop br t' t'' (hcover t' t'' ht))

  /-- Helper lifting `ApartBranches` coverage to the three-way `DirBranchingApart` disjunction. -/
  theorem apartBranches_to_prop {X : Type u} {A : Type v} {L : LTSTau X A} {s' s'' : X} :
      forall {ps : List (Prod X X)}, ApartBranches L s' s'' ps ->
      forall t' t'', Membership.mem ps (Prod.mk t' t'') ->
        DirBranchingApart L s' t' \/ DirBranchingApart L s'' t'' \/ DirBranchingApart L t'' s''
    | _, .nil, _, _, hc => False.elim (List.not_mem_nil hc)
    | _, .consLeft (t' := a) (t'' := b) d rest, x, y, hc => by
      cases List.mem_cons.mp hc with
      | inl heq => cases heq; exact Or.inl (apartDeriv_to_prop d)
      | inr hrest => exact apartBranches_to_prop rest x y hrest
    | _, .consMid (t' := a) (t'' := b) d rest, x, y, hc => by
      cases List.mem_cons.mp hc with
      | inl heq => cases heq; exact Or.inr (Or.inl (apartDeriv_to_prop d))
      | inr hrest => exact apartBranches_to_prop rest x y hrest
    | _, .consRight (t' := a) (t'' := b) d rest, x, y, hc => by
      cases List.mem_cons.mp hc with
      | inl heq => cases heq; exact Or.inr (Or.inr (apartDeriv_to_prop d))
      | inr hrest => exact apartBranches_to_prop rest x y hrest
end

mutual
  /-- **Soundness of Appendix B Algorithm 1 (`apartnessToPHMLU`):**
  The synthesized formula holds in `s` and fails in `t`. -/
  theorem apartnessToPHMLU_sound {X : Type u} {A : Type v} {L : LTSTau X A} :
      forall {s t : X} (d : ApartDeriv L s t),
        PHMLU.sat L s (apartnessToPHMLU d) /\ Not (PHMLU.sat L t (apartnessToPHMLU d))
    | s, t, .mk (s' := s') (s'' := s'') (alpha := alpha) hs br hcover => by
      have hbr := apartBranchesToTriples_sound br
      let tr := apartBranchesToTriples br
      refine And.intro ?_ ?_
      . refine (PHMLU.sat_untilDiff_iff L s tr.1 alpha tr.2.1 tr.2.2).mpr ?_
        exact Exists.intro s' (Exists.intro s''
          (And.intro hs (And.intro hbr.1 (And.intro hbr.2.1 hbr.2.2.1))))
      . intro htsat
        dsimp only [apartnessToPHMLU] at htsat
        rw [PHMLU.sat_untilDiff_iff] at htsat
        cases htsat with | intro t' ht' =>
          cases ht' with | intro t'' ht'' =>
            cases hbr.2.2.2 t' t'' (hcover t' t'' ht''.1) with
            | inl hbad => exact hbad ht''.2.1
            | inr h23 =>
              cases h23 with
              | inl hbad => exact hbad ht''.2.2.1
              | inr hbad => exact ht''.2.2.2 hbad

  /-- Soundness invariant for `apartBranchesToTriples`. -/
  theorem apartBranchesToTriples_sound {X : Type u} {A : Type v} {L : LTSTau X A} {s' s'' : X} :
      forall {ps : List (Prod X X)} (br : ApartBranches L s' s'' ps),
        let tr := apartBranchesToTriples br
        PHMLU.sat L s' tr.1 /\ PHMLU.sat L s'' tr.2.1 /\ Not (PHMLU.sat L s'' tr.2.2) /\
        forall t' t'', Membership.mem ps (Prod.mk t' t'') ->
          Not (PHMLU.sat L t' tr.1) \/ Not (PHMLU.sat L t'' tr.2.1) \/ PHMLU.sat L t'' tr.2.2
    | _, .nil => And.intro trivial (And.intro trivial
        (And.intro (fun h => (PHMLU.sat_bot L s'').mp h)
          (fun _ _ hc => False.elim (List.not_mem_nil hc))))
    | _, .consLeft (t' := a) (t'' := b) d rest => by
      have ihd := apartnessToPHMLU_sound d
      have ihr := apartBranchesToTriples_sound rest
      refine And.intro ((sat_smartConjPHMLU L s' _ _).mpr (And.intro ihd.1 ihr.1))
        (And.intro ihr.2.1 (And.intro ihr.2.2.1 ?_))
      intro x y hcov
      cases List.mem_cons.mp hcov with
      | inl heq =>
        cases heq
        exact Or.inl (fun h => ihd.2 ((sat_smartConjPHMLU L a _ _).mp h).1)
      | inr hrest =>
        cases ihr.2.2.2 x y hrest with
        | inl h1 => exact Or.inl (fun h => h1 ((sat_smartConjPHMLU L x _ _).mp h).2)
        | inr h23 => exact Or.inr h23
    | _, .consMid (t' := a) (t'' := b) d rest => by
      have ihd := apartnessToPHMLU_sound d
      have ihr := apartBranchesToTriples_sound rest
      refine And.intro ihr.1
        (And.intro ((sat_smartConjPHMLU L s'' _ _).mpr (And.intro ihd.1 ihr.2.1))
          (And.intro ihr.2.2.1 ?_))
      intro x y hcov
      cases List.mem_cons.mp hcov with
      | inl heq =>
        cases heq
        exact Or.inr (Or.inl (fun h => ihd.2 ((sat_smartConjPHMLU L b _ _).mp h).1))
      | inr hrest =>
        cases ihr.2.2.2 x y hrest with
        | inl h1 => exact Or.inl h1
        | inr h23 =>
          cases h23 with
          | inl h2 => exact Or.inr (Or.inl (fun h => h2 ((sat_smartConjPHMLU L y _ _).mp h).2))
          | inr h3 => exact Or.inr (Or.inr h3)
    | _, .consRight (t' := a) (t'' := b) d rest => by
      have ihd := apartnessToPHMLU_sound d
      have ihr := apartBranchesToTriples_sound rest
      refine And.intro ihr.1 (And.intro ihr.2.1 (And.intro (fun h => ?_) ?_))
      . cases (sat_smartDisjPHMLU L s'' _ _).mp h with
        | inl h1 => exact ihd.2 h1
        | inr h2 => exact ihr.2.2.1 h2
      . intro x y hcov
        cases List.mem_cons.mp hcov with
        | inl heq =>
          cases heq
          exact Or.inr (Or.inr ((sat_smartDisjPHMLU L b _ _).mpr (Or.inl ihd.1)))
        | inr hrest =>
          cases ihr.2.2.2 x y hrest with
          | inl h1 => exact Or.inl h1
          | inr h23 =>
            cases h23 with
            | inl h2 => exact Or.inr (Or.inl h2)
            | inr h3 => exact Or.inr (Or.inr ((sat_smartDisjPHMLU L y _ _).mpr (Or.inr h3)))
end

/-- Computable eventual-step oracle for finite or decidable `LTS_tau` systems (Appendix B). -/
structure EventualOracle {X : Type u} {A : Type v} (L : LTSTau X A) where
  -- Enumerates all pairs `(s', s'')` with `s ->>_tau s' ->_(alpha) s''`.
  enumEventual : Option A -> X -> List (Prod X X)
  -- Soundness of enumeration.
  enum_sound : forall alpha s p, Membership.mem (enumEventual alpha s) p ->
    L.eventualStep alpha s p.1 p.2
  -- Completeness of enumeration.
  enum_complete : forall alpha s s' s'', L.eventualStep alpha s s' s'' ->
    Membership.mem (enumEventual alpha s) (Prod.mk s' s'')

/-- Constructive satisfaction proof witness `SatWitness L s phi` in `Type` (Appendix B: the
explicit reason why `s |= phi` holds, used to compute a derivation of `s #>_db t`). -/
inductive SatWitness {X : Type u} {A : Type v} (L : LTSTau X A) :
    X -> PHMLU A -> Type (max u v) where
  -- Witness for `top`.
  | top (s : X) : SatWitness L s .top
  -- Witness for `phi1 /\ phi2`.
  | conj {s : X} {p1 p2 : PHMLU A} :
      SatWitness L s p1 -> SatWitness L s p2 -> SatWitness L s (.conj p1 p2)
  -- Left witness for `phi1 \/ phi2`.
  | disjLeft {s : X} {p1 p2 : PHMLU A} :
      SatWitness L s p1 -> SatWitness L s (.disj p1 p2)
  -- Right witness for `phi1 \/ phi2`.
  | disjRight {s : X} {p1 p2 : PHMLU A} :
      SatWitness L s p2 -> SatWitness L s (.disj p1 p2)
  -- Witness for `delta <alpha> (psi1 /\ ~ psi2)`.
  | untilDiff {s s' s'' : X} {delta psi1 psi2 : PHMLU A} {alpha : Option A} :
      L.eventualStep alpha s s' s'' ->
      SatWitness L s' delta ->
      SatWitness L s'' psi1 ->
      Not (PHMLU.sat L s'' psi2) ->
      SatWitness L s (.untilDiff delta alpha psi1 psi2)

/-- Every `SatWitness` establishes `PHMLU.sat`. -/
theorem SatWitness.to_sat {X : Type u} {A : Type v} {L : LTSTau X A} :
    {s : X} -> {p : PHMLU A} -> SatWitness L s p -> PHMLU.sat L s p
  | _, _, .top _ => trivial
  | _, _, .conj w1 w2 => And.intro w1.to_sat w2.to_sat
  | _, _, .disjLeft w1 => (PHMLU.sat_disj L _ _ _).mpr (Or.inl w1.to_sat)
  | _, _, .disjRight w2 => (PHMLU.sat_disj L _ _ _).mpr (Or.inr w2.to_sat)
  | s, _, .untilDiff (delta := delta) (alpha := alpha) (psi1 := psi1) (psi2 := psi2) hs wd w1 hn2 =>
    (PHMLU.sat_untilDiff_iff L s delta alpha psi1 psi2).mpr
      (Exists.intro _ (Exists.intro _ (And.intro hs (And.intro wd.to_sat (And.intro w1.to_sat hn2)))))

/-- Boolean tag test for `PSum` values. -/
def psumIsLeft {alpha : Sort u} {beta : Sort v} : PSum alpha beta -> Bool
  | .inl _ => true
  | .inr _ => false

private def searchUntilWitness {X : Type u} {A : Type v} {L : LTSTau X A}
    {delta psi1 psi2 : PHMLU A} {alpha : Option A} (s : X)
    (dDec : forall x, PSum (SatWitness L x delta) (Not (PHMLU.sat L x delta)))
    (p1Dec : forall x, PSum (SatWitness L x psi1) (Not (PHMLU.sat L x psi1)))
    (p2Dec : forall x, PSum (SatWitness L x psi2) (Not (PHMLU.sat L x psi2))) :
    forall ps : List (Prod X X),
      (forall p, Membership.mem ps p -> L.eventualStep alpha s p.1 p.2) ->
      PSum (SatWitness L s (.untilDiff delta alpha psi1 psi2))
           (forall p, Membership.mem ps p ->
             Not (PHMLU.sat L p.1 delta /\ PHMLU.sat L p.2 psi1 /\ Not (PHMLU.sat L p.2 psi2)))
  | [], _ => PSum.inr (fun _ h => False.elim (List.not_mem_nil h))
  | p :: rest, hsound =>
    let failTail
        (hcur : Not (PHMLU.sat L p.1 delta /\ PHMLU.sat L p.2 psi1 /\ Not (PHMLU.sat L p.2 psi2))) :
        PSum (SatWitness L s (.untilDiff delta alpha psi1 psi2))
             (forall q, Membership.mem (p :: rest) q ->
               Not (PHMLU.sat L q.1 delta /\ PHMLU.sat L q.2 psi1 /\ Not (PHMLU.sat L q.2 psi2))) :=
      match searchUntilWitness s dDec p1Dec p2Dec rest
          (fun q hq => hsound q (List.mem_cons_of_mem _ hq)) with
      | PSum.inl w => PSum.inl w
      | PSum.inr hrest =>
        PSum.inr (fun q hq hbad => by
          cases List.mem_cons.mp hq with
          | inl hqp => subst hqp; exact hcur hbad
          | inr hqrest => exact hrest q hqrest hbad)
    match dDec p.1 with
    | PSum.inr hnd => failTail (fun h => hnd h.1)
    | PSum.inl wd =>
      match p1Dec p.2 with
      | PSum.inr hn1 => failTail (fun h => hn1 h.2.1)
      | PSum.inl w1 =>
        match p2Dec p.2 with
        | PSum.inl w2 => failTail (fun h => h.2.2 w2.to_sat)
        | PSum.inr hn2 => PSum.inl (SatWitness.untilDiff (hsound p List.mem_cons_self) wd w1 hn2)

/-- Computable decision procedure producing either a constructive `SatWitness L s p` or a proof
of `Not (PHMLU.sat L s p)` over any `EventualOracle L`. -/
def decideSatWitness {X : Type u} {A : Type v} {L : LTSTau X A} (oracle : EventualOracle L) :
    forall (p : PHMLU A) (s : X), PSum (SatWitness L s p) (Not (PHMLU.sat L s p))
  | .top, s => PSum.inl (SatWitness.top s)
  | .bot, s => PSum.inr (fun h => (PHMLU.sat_bot L s).mp h)
  | .conj p1 p2, s =>
    match decideSatWitness oracle p1 s, decideSatWitness oracle p2 s with
    | PSum.inl w1, PSum.inl w2 => PSum.inl (SatWitness.conj w1 w2)
    | PSum.inr hn1, _ => PSum.inr (fun h => hn1 h.1)
    | _, PSum.inr hn2 => PSum.inr (fun h => hn2 h.2)
  | .disj p1 p2, s =>
    match decideSatWitness oracle p1 s, decideSatWitness oracle p2 s with
    | PSum.inl w1, _ => PSum.inl (SatWitness.disjLeft w1)
    | _, PSum.inl w2 => PSum.inl (SatWitness.disjRight w2)
    | PSum.inr hn1, PSum.inr hn2 =>
      PSum.inr (fun h => by
        cases (PHMLU.sat_disj L s p1 p2).mp h with
        | inl h1 => exact hn1 h1
        | inr h2 => exact hn2 h2)
  | .untilDiff delta alpha psi1 psi2, s =>
    match searchUntilWitness s
        (decideSatWitness oracle delta)
        (decideSatWitness oracle psi1)
        (decideSatWitness oracle psi2)
        (oracle.enumEventual alpha s)
        (fun p hp => oracle.enum_sound alpha s p hp) with
    | PSum.inl w => PSum.inl w
    | PSum.inr hnone =>
      PSum.inr (fun hsat => by
        rw [PHMLU.sat_untilDiff_iff] at hsat
        cases hsat with | intro s' hs' =>
          cases hs' with | intro s'' hs'' =>
            exact hnone (Prod.mk s' s'') (oracle.enum_complete alpha s s' s'' hs''.1) hs''.2)

private def collectApartBranchesFromList {X : Type u} {A : Type v} {L : LTSTau X A}
    (oracle : EventualOracle L) {s' s'' t : X} {delta psi1 psi2 : PHMLU A} {alpha : Option A}
    (wd : SatWitness L s' delta) (w1 : SatWitness L s'' psi1) (hn2 : Not (PHMLU.sat L s'' psi2))
    (recDelta : forall t', Not (PHMLU.sat L t' delta) -> ApartDeriv L s' t')
    (recPsi1 : forall t'', Not (PHMLU.sat L t'' psi1) -> ApartDeriv L s'' t'')
    (recPsi2 : forall t'', SatWitness L t'' psi2 -> ApartDeriv L t'' s'') :
    forall ps : List (Prod X X),
      (forall p, Membership.mem ps p -> L.eventualStep alpha t p.1 p.2) ->
      (forall p, Membership.mem ps p ->
        Not (PHMLU.sat L p.1 delta) \/ Not (PHMLU.sat L p.2 psi1) \/ PHMLU.sat L p.2 psi2) ->
      ApartBranches L s' s'' ps
  | [], _, _ => ApartBranches.nil
  | p :: rest, hsound, hfail =>
    let tailRes := collectApartBranchesFromList oracle wd w1 hn2 recDelta recPsi1 recPsi2 rest
      (fun q hq => hsound q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfail q (List.mem_cons_of_mem _ hq))
    match decideSatWitness oracle delta p.1 with
    | PSum.inr hnd =>
      ApartBranches.consLeft (t' := p.1) (t'' := p.2) (recDelta p.1 hnd) tailRes
    | PSum.inl wd_t =>
      match decideSatWitness oracle psi1 p.2 with
      | PSum.inr hnp1 =>
        ApartBranches.consMid (t' := p.1) (t'' := p.2) (recPsi1 p.2 hnp1) tailRes
      | PSum.inl w1_t =>
        let wp2 : SatWitness L p.2 psi2 :=
          match decideSatWitness oracle psi2 p.2 with
          | PSum.inl w2 => w2
          | PSum.inr hn2_t => False.elim (by
              cases hfail p List.mem_cons_self with
              | inl hbad => exact hbad wd_t.to_sat
              | inr h23 =>
                cases h23 with
                | inl hbad => exact hbad w1_t.to_sat
                | inr hbad => exact hn2_t hbad)
        ApartBranches.consRight (t' := p.1) (t'' := p.2) (recPsi2 p.2 wp2) tailRes

/-- **Appendix B Algorithm 2 (`SatWitness -> ApartDeriv`):**
Given an `EventualOracle`, a constructive satisfaction witness `w : SatWitness L s phi`, and a
refutation `Not (PHMLU.sat L t phi)`, synthesizes a finite-branching `ApartDeriv L s t`. -/
def phmluToApartness {X : Type u} {A : Type v} {L : LTSTau X A} (oracle : EventualOracle L) :
    {s : X} -> {phi : PHMLU A} -> SatWitness L s phi ->
    forall t : X, Not (PHMLU.sat L t phi) -> ApartDeriv L s t
  | s, .top, .top _, _, hnt => False.elim (hnt trivial)
  | s, .conj p1 p2, .conj w1 w2, t, hnt =>
    match decideSatWitness oracle p1 t with
    | PSum.inr hn1 => phmluToApartness oracle w1 t hn1
    | PSum.inl wt1 =>
      phmluToApartness oracle w2 t (fun ht2 => hnt (And.intro wt1.to_sat ht2))
  | _, .disj p1 p2, .disjLeft w1, t, hnt =>
    phmluToApartness oracle w1 t (fun ht1 => hnt ((PHMLU.sat_disj L t p1 p2).mpr (Or.inl ht1)))
  | _, .disj p1 p2, .disjRight w2, t, hnt =>
    phmluToApartness oracle w2 t (fun ht2 => hnt ((PHMLU.sat_disj L t p1 p2).mpr (Or.inr ht2)))
  | s, .untilDiff delta alpha psi1 psi2, .untilDiff hs wd w1 hn2, t, hnt =>
    let br := collectApartBranchesFromList oracle wd w1 hn2
      (fun t' hnd => phmluToApartness oracle wd t' hnd)
      (fun t'' hnp1 => phmluToApartness oracle w1 t'' hnp1)
      (fun t'' wp2 => phmluToApartness oracle wp2 _ hn2)
      (oracle.enumEventual alpha t)
      (fun p hp => oracle.enum_sound alpha t p hp)
      (fun p hp => by
        have hev := oracle.enum_sound alpha t p hp
        rcases Classical.em (PHMLU.sat L p.1 delta) with hd | hnd
        . rcases Classical.em (PHMLU.sat L p.2 psi1) with h1 | hn1
          . rcases Classical.em (PHMLU.sat L p.2 psi2) with h2 | hn2_t
            . exact Or.inr (Or.inr h2)
            . exact False.elim (hnt ((PHMLU.sat_untilDiff_iff L t delta alpha psi1 psi2).mpr
                (Exists.intro p.1 (Exists.intro p.2
                  (And.intro hev (And.intro hd (And.intro h1 hn2_t)))))))
          . exact Or.inr (Or.inl hn1)
        . exact Or.inl hnd)
    ApartDeriv.mk hs br (fun t' t'' ht => oracle.enum_complete alpha t t' t'' ht)

/-! ### Example 2.25 & Example B.1 Constructive Verification -/

/-- State space `{s, s1, s2, s3, s4, r, r1, r2, r3}` for Example 2.25. -/
inductive Ex225State : Type where
  -- Left start state `s`.
  | s : Ex225State
  -- Silent successor `s1` of `s`.
  | s1 : Ex225State
  -- `c`-successor `s2` of `s`.
  | s2 : Ex225State
  -- `d`-successor `s3` of `s`.
  | s3 : Ex225State
  -- `c`-successor `s4` of `s1`.
  | s4 : Ex225State
  -- Right start state `r`.
  | r : Ex225State
  -- Silent successor `r1` of `r`.
  | r1 : Ex225State
  -- `d`-successor `r2` of `r`.
  | r2 : Ex225State
  -- `c`-successor `r3` of `r1`.
  | r3 : Ex225State
  deriving DecidableEq

/-- Visible actions `{c, d}` for Example 2.25. -/
inductive Ex225Act : Type where
  -- Action `c`.
  | c : Ex225Act
  -- Action `d`.
  | d : Ex225Act
  deriving DecidableEq

/-- Silent-step LTS of Example 2.25 (`s ->_c s2`, `s ->_d s3`, `s ->_tau s1 ->_c s4`;
`r ->_tau r1 ->_c r3`, `r ->_d r2`). -/
def ex225LTS : LTSTau Ex225State Ex225Act where
  base := { step := fun act x y =>
    (act = .c /\ ((x = .s /\ y = .s2) \/ (x = .s1 /\ y = .s4) \/ (x = .r1 /\ y = .r3))) \/
    (act = .d /\ ((x = .s /\ y = .s3) \/ (x = .r /\ y = .r2))) }
  tau x y := (x = .s /\ y = .s1) \/ (x = .r /\ y = .r1)

/-- Constructive `ApartDeriv` witnessing `s #>_db r` in Example 2.25 (page 14:15), whose
extracted `PHMLU` formula is literally `(<d> top) <c> top`. -/
def ex225_deriv : ApartDeriv ex225LTS .s .r :=
  let d_sr1 : ApartDeriv ex225LTS .s .r1 :=
    ApartDeriv.mk (s' := .s) (s'' := .s3) (alpha := some .d)
      (And.intro (RedStar.refl _) (Or.inr (And.intro rfl (Or.inl (And.intro rfl rfl)))))
      ApartBranches.nil
      (fun t' t'' ht => by
        have ht' : t' = .r1 := by
          rcases RedStar.cases_head ht.1 with rfl | htail
          . rfl
          . cases htail with | intro _ hw => rcases hw.1 with h | h <;> cases h.1
        subst ht'
        simp [ex225LTS, LTSTau.eventualStep, LTSTau.optStep] at ht)
  ApartDeriv.mk (s' := .s) (s'' := .s2) (alpha := some .c)
    (And.intro (RedStar.refl _) (Or.inl (And.intro rfl (Or.inl (And.intro rfl rfl)))))
    (ApartBranches.consLeft (t' := .r1) (t'' := .r3) d_sr1 ApartBranches.nil)
    (fun t' t'' ht => by
      rcases RedStar.cases_head ht.1 with rfl | htail
      . simp [ex225LTS, LTSTau.eventualStep, LTSTau.optStep] at ht
      . cases htail with | intro _ hw =>
          rcases hw.1 with h | h
          . cases h.1
          . cases h.1; cases h.2
            have ht' : t' = .r1 := by
              rcases RedStar.cases_head hw.2 with rfl | htail2
              . rfl
              . cases htail2 with | intro _ hw2 => rcases hw2.1 with h2 | h2 <;> cases h2.1
            subst ht'
            rcases ht.2 with h | h
            . rcases h.2 with h1 | h1 | h1 <;> (try cases h1.1)
              cases h1.2; exact List.mem_cons_self
            . cases h.1)

/-- Verification of Example 2.25: `apartnessToPHMLU ex225_deriv` computes by `rfl` to
`(<d> top) <c> top`, separates `s` from `r`, and yields `DirBranchingApart ex225LTS .s .r`. -/
theorem ex225_witness_verification :
    apartnessToPHMLU ex225_deriv =
      PHMLU.untilDiff (PHMLU.dia (some Ex225Act.d) .top) (some Ex225Act.c) .top .bot /\
    PHMLU.sat ex225LTS .s (apartnessToPHMLU ex225_deriv) /\
    Not (PHMLU.sat ex225LTS .r (apartnessToPHMLU ex225_deriv)) /\
    DirBranchingApart ex225LTS .s .r :=
  And.intro rfl (And.intro (apartnessToPHMLU_sound ex225_deriv).1
    (And.intro (apartnessToPHMLU_sound ex225_deriv).2 (apartDeriv_to_prop ex225_deriv)))

/-- State space `{t0, t1, t2, t3, t4, s0, s1, s2, s3}` for Example B.1. -/
inductive ExB1State : Type where
  -- Left start state `t0`.
  | t0 : ExB1State
  -- State `t1`.
  | t1 : ExB1State
  -- State `t2`.
  | t2 : ExB1State
  -- State `t3`.
  | t3 : ExB1State
  -- State `t4`.
  | t4 : ExB1State
  -- Right start state `s0`.
  | s0 : ExB1State
  -- State `s1`.
  | s1 : ExB1State
  -- State `s2`.
  | s2 : ExB1State
  -- State `s3`.
  | s3 : ExB1State
  deriving DecidableEq

/-- Visible actions `{c, d, e}` for Example B.1. -/
inductive ExB1Act : Type where
  -- Action `c`.
  | c : ExB1Act
  -- Action `d`.
  | d : ExB1Act
  -- Action `e`.
  | e : ExB1Act
  deriving DecidableEq

/-- Silent-step LTS of Example B.1 (page 14:23). -/
def exB1LTS : LTSTau ExB1State ExB1Act where
  base := { step := fun act x y =>
    (act = .d /\ ((x = .t0 /\ y = .t1) \/ (x = .t0 /\ y = .t2) \/ (x = .t3 /\ y = .t4) \/
                  (x = .s0 /\ y = .s1) \/ (x = .s2 /\ y = .s3))) \/
    (act = .c /\ ((x = .t1 /\ y = .t0) \/ (x = .t2 /\ y = .t3) \/ (x = .t4 /\ y = .t3) \/
                  (x = .s1 /\ y = .s0) \/ (x = .s3 /\ y = .s2))) \/
    (act = .e /\ ((x = .t1 /\ y = .t0) \/ (x = .s1 /\ y = .s0))) }
  tau x y := x = .s0 /\ y = .s2

/-- Computable `EventualOracle` for Example B.1. -/
def exB1Oracle : EventualOracle exB1LTS where
  enumEventual alpha x :=
    match alpha, x with
    | none, .s0 => [(.s0, .s0), (.s0, .s2), (.s2, .s2)]
    | none, y => [(y, y)]
    | some .d, .t0 => [(.t0, .t1), (.t0, .t2)]
    | some .d, .t3 => [(.t3, .t4)]
    | some .d, .s0 => [(.s0, .s1), (.s2, .s3)]
    | some .d, .s2 => [(.s2, .s3)]
    | some .c, .t1 => [(.t1, .t0)]
    | some .c, .t2 => [(.t2, .t3)]
    | some .c, .t4 => [(.t4, .t3)]
    | some .c, .s1 => [(.s1, .s0)]
    | some .c, .s3 => [(.s3, .s2)]
    | some .e, .t1 => [(.t1, .t0)]
    | some .e, .s1 => [(.s1, .s0)]
    | some _, _ => []
  enum_sound alpha s p hp := by
    cases alpha with
    | none =>
      cases s <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      all_goals
        try (rw [hp]; exact And.intro (RedStar.refl _) (Or.inl rfl))
      rcases hp with rfl | rfl | rfl
      . exact And.intro (RedStar.refl _) (Or.inl rfl)
      . exact And.intro (RedStar.refl _) (Or.inr (And.intro rfl rfl))
      . exact And.intro (RedStar.single (And.intro rfl rfl)) (Or.inl rfl)
    | some act =>
      cases act <;> cases s <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        try (rcases hp with rfl | rfl)
      all_goals
        first
        | (try rw [hp]
           exact And.intro (RedStar.refl _) (by simp [exB1LTS, LTSTau.optStep]))
        | exact And.intro (RedStar.single (And.intro rfl rfl)) (by simp [exB1LTS, LTSTau.optStep])
  enum_complete alpha s s' s'' hev := by
    have htau_cases : s' = s \/ (s = .s0 /\ s' = .s2) := by
      rcases RedStar.cases_head hev.1 with rfl | htail
      . exact Or.inl rfl
      . cases htail with | intro w hw =>
          cases hw.1.1; cases hw.1.2
          rcases RedStar.cases_head hw.2 with rfl | htail2
          . exact Or.inr (And.intro rfl rfl)
          . cases htail2 with | intro w2 hw2 => cases hw2.1.1
    cases alpha with
    | none =>
      rcases htau_cases with rfl | h02
      . rcases hev.2 with rfl | htau
        . cases s' <;> simp
        . cases htau.1; cases htau.2; simp
      . cases h02.1; cases h02.2
        rcases hev.2 with rfl | htau
        . simp
        . cases htau.1
    | some act =>
      rcases htau_cases with rfl | h02
      . cases act <;> cases s' <;>
          (rcases hev.2 with h | h | h <;> cases h.1)
        all_goals
          first
          | (rcases h.2 with h1 | h1 | h1 | h1 | h1 <;> cases h1.1 <;> cases h1.2 <;> simp)
          | (rcases h.2 with h1 | h1 <;> cases h1.1 <;> cases h1.2 <;> simp)
      . cases h02.1; cases h02.2
        cases act <;> (rcases hev.2 with h | h | h <;> cases h.1)
        all_goals
          first
          | (rcases h.2 with h1 | h1 | h1 | h1 | h1 <;> cases h1.1 <;> cases h1.2 <;> simp)
          | (rcases h.2 with h1 | h1 <;> cases h1.1 <;> cases h1.2 <;> simp)

/-- Distinguishing `PHMLU` formula `phi := (<d> <e> top) <d> (~ <e> top)` for Example B.1. -/
def exB1_phi : PHMLU ExB1Act :=
  .untilDiff (.dia (some .d) (.dia (some .e) .top)) (some .d) .top (.dia (some .e) .top)

/-- Constructive synthesis of the Example B.1 apartness derivation `t0 #>_db s0` from
`exB1_phi` via `decideSatWitness` + `phmluToApartness` (Appendix B). -/
theorem exB1_synthesized_witness :
    PHMLU.sat exB1LTS .t0 exB1_phi /\
    Not (PHMLU.sat exB1LTS .s0 exB1_phi) /\
    exists _ : ApartDeriv exB1LTS .t0 .s0, DirBranchingApart exB1LTS .t0 .s0 := by
  have ht0 : psumIsLeft (decideSatWitness exB1Oracle exB1_phi .t0) = true := rfl
  have hs0 : psumIsLeft (decideSatWitness exB1Oracle exB1_phi .s0) = false := rfl
  cases hwt0 : decideSatWitness exB1Oracle exB1_phi .t0 with
  | inr hbad => rw [hwt0] at ht0; cases ht0
  | inl wt0 =>
    cases hns0 : decideSatWitness exB1Oracle exB1_phi .s0 with
    | inl hbad => rw [hns0] at hs0; cases hs0
    | inr hnot_s0 =>
      let d := phmluToApartness exB1Oracle wt0 .s0 hnot_s0
      exact And.intro wt0.to_sat (And.intro hnot_s0 (Exists.intro d (apartDeriv_to_prop d)))

end PNP.Geuvers25
