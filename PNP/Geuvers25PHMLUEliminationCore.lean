/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Geuvers25StrongPHMLCore

/-!
# Positive Hennessy-Milner Logic with Until (`PHMLU`) Elimination (Geuvers & Golov 2025, Sec. 2.1 & App. A)

Pure Core Lean 4 formalization (`0` external libraries) of Section 2 (through Subsection 2.1) and
Appendix A of Herman Geuvers and Komi Golov, *"Positive Hennessy-Milner Logic for Branching
Bisimulation"* (*Logical Methods in Computer Science*, Vol. 21, Issue 4, pp. 14:1-14:24, 2025,
`doi:10.46298/lmcs-21(4:14)2025`, `arXiv:2210.07380v6`), anchored on `PNP.Geuvers25StrongPHMLCore`,
`PNP.Huet80AbstractRewritingCore`, and `PNP.Kildall73SemilatticeCFGCore`.

## Main Components

1. **Silent-Step Transition Systems (`LTSTau`) and Image-Finiteness (`Section 1`):**
   - `LTSTau` extending `LTS` with a silent step relation `tau : ARS X`, observable/optional step
     `LTSTau.optStep` via `RedRefl`, silent reachability `LTSTau.tauStar` via `RedStar`,
     transitive closure `LTSTau.tauPlus` via `RedPlus`, `LTSTau.eventualStep`, and
     `LTSTau.ImageFinite` (Def. 2.2) implying finiteness of eventual steps for all actions.
2. **Hennessy-Milner Logic with Until (`HMLU`), Positivity, and Left-Positivity (`Section 2`):**
   - Guarded silent paths `GuardedTauPath` via `RedStar`, `HMLU` syntax and semantics
     (Defs. 2.3-2.4), `isPos` / `isNeg` (Def. 2.8), `lem2_9_tau_transfer` (Lem. 2.9),
     `ex27_witness` (Example 2.7), `isLeftPos` (Def. 2.10), and `lem2_11_leftPos_sat_iff`
     (Lem. 2.11: coincidence of until and just-before modalities on left-positive formulas).
3. **`PHMLU` and Signed Conjunctions (`Section 3`):**
   - `PHMLU` (Def. 2.12) embedded into positive left-positive `HMLU` formulas, signed formulas
     `SignedPHMLU` and conjunctions `PMConjU` (Notation 2.13) with `posPart` / `negPart`
     decomposition and distributive normal-form combinators `distConjU` / `conjDisjU`.
4. **Non-Repeating Sequence Compression and `HMLU`-to-`PHMLU` Elimination (`Section 4`):**
   - Non-empty sequences `NEList`, `gammaHMLU` and `gammaP` (App. A), `lemA2_gammaHMLU_mono`
     (Lem. A.2), `lemA3_until_split` (Lem. A.3), `lemA4_gammaP_equiv_gammaHMLU` (Lem. A.4),
     `lemA5_gammaP_compress` (Lem. A.5), computable non-repeating enumerator `nonEmptySubPerms`
     (`NRS(I)`), `lemA6_disj_until_elim` (Lem. A.6 via `exists_min_nat`), computable compiler
     `hmluToDNF` with `thm2_14_hmlu_to_dnf` (Thm. 2.14 / A.7), `posHMLUToPHMLU`
     (Cor. 2.15), `cor2_16_hmlu_equiv_leftPos` (Cor. 2.16), and `cor2_17_thP_eq_iff_th_eq`
     (Cor. 2.17).
-/

set_option autoImplicit false

namespace PNP.Geuvers25

open PNP.Huet80AbstractRewritingCore
open PNP.Kildall73SemilatticeCFGCore

universe u v w

/-! ## Section 1: Silent-Step Transition Systems (`LTS_tau`) and Image-Finiteness -/

/-- **Definition 2.1 (Labelled Transition System with Silent Steps, `LTS_tau`):**
Extends an underlying `LTS X A` on visible actions `A` with a silent step relation `tau : ARS X`. -/
structure LTSTau (X : Type u) (A : Type v) where
  -- Underlying LTS for visible actions `a : A`.
  base : LTS X A
  -- Silent transition relation `s ->_tau t`.
  tau : ARS X

namespace LTSTau

/-- View an `LTSTau` as an ordinary strong LTS over `Option A`, treating `none` as `tau` and
`some a` as visible action `a`. -/
def asStrongLTS {X : Type u} {A : Type v} (L : LTSTau X A) : LTS X (Option A) where
  step
    | none => L.tau
    | some a => L.base.step a

/-- Single transition `s ->_alpha t` for `alpha : Option A` (`none = tau`, `some a = a`). -/
def actStep {X : Type u} {A : Type v} (L : LTSTau X A) : Option A -> ARS X
  | none => L.tau
  | some a => L.base.step a

/-- Optional-silent transition `s ->_(alpha) t`: equals `RedRefl L.tau` when `alpha = none`,
and `L.base.step a` when `alpha = some a`. -/
def optStep {X : Type u} {A : Type v} (L : LTSTau X A) : Option A -> ARS X
  | none => RedRefl L.tau
  | some a => L.base.step a

/-- Reflexive-transitive closure `s ->>_tau t` of silent steps via `Huet80.RedStar`. -/
def tauStar {X : Type u} {A : Type v} (L : LTSTau X A) : ARS X :=
  RedStar L.tau

/-- Non-empty transitive closure `s ->^+_tau t` of silent steps via `Huet80.RedPlus`. -/
def tauPlus {X : Type u} {A : Type v} (L : LTSTau X A) : ARS X :=
  RedPlus L.tau

/-- Every single `actStep` embeds into `optStep`. -/
theorem actStep_to_optStep {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) {s t : X} (h : L.actStep alpha s t) : L.optStep alpha s t := by
  cases alpha with
  | none => exact Or.inr h
  | some _ => exact h

/-- An **eventual `alpha`-step** `s ->>_tau s' ->_(alpha) s''` (Section 2). -/
def eventualStep {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (s s' s'' : X) : Prop :=
  L.tauStar s s' /\ L.optStep alpha s' s''

/-- **Definition 2.2 (Image-Finite `LTS_tau`):**
The underlying visible LTS is image-finite and for every state `s`, the image of the transitive
closure of `tau` (`{t | s ->^+_tau t}`) is finite. -/
def ImageFinite {X : Type u} {A : Type v} (L : LTSTau X A) : Prop :=
  L.base.ImageFinite /\ forall s : X, PredFinite (L.tauPlus s)

/-- In an image-finite `LTSTau`, the reflexive-transitive silent reachability set
`{t | s ->>_tau t}` is also finite. -/
theorem ImageFinite.tauStar_predFinite {X : Type u} {A : Type v} {L : LTSTau X A}
    (hfin : L.ImageFinite) (s : X) : PredFinite (L.tauStar s) := by
  cases hfin.2 s with | intro lp hlp =>
    refine Exists.intro (s :: lp) (fun t ht => ?_)
    rcases (redStar_iff_eq_or_redPlus (R := L.tau) (x := s) (y := t)).mp ht with rfl | hplus
    . exact List.mem_cons_self
    . exact List.mem_cons_of_mem s (hlp t hplus)

/-- In an image-finite `LTSTau`, for every state `s` and action `alpha : Option A`, the set of
all eventual `alpha`-step targets `(s', s'')` from `s` is finite. -/
theorem ImageFinite.eventualStep_predFinite {X : Type u} {A : Type v} {L : LTSTau X A}
    (hfin : L.ImageFinite) (s : X) (alpha : Option A) :
    PredFinite (fun p : Prod X X => L.eventualStep alpha s p.1 p.2) := by
  cases hfin.tauStar_predFinite s with | intro lstar hlstar =>
    cases alpha with
    | none =>
      cases hfin.2 s with | intro lplus hlplus =>
        refine Exists.intro
          (lstar.flatMap (fun s' => Prod.mk s' s' :: lplus.map (fun s'' => Prod.mk s' s'')))
          (fun p hp => ?_)
        rw [List.mem_flatMap]
        refine Exists.intro p.1 (And.intro (hlstar p.1 hp.1) ?_)
        cases hp.2 with
        | inl hsame => cases p; cases hsame; exact List.mem_cons_self
        | inr hstep =>
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ?_)
          have hpplus : L.tauPlus s p.2 := RedPlus.of_redStar_trans_redPlus hp.1 (RedPlus.single hstep)
          exact Exists.intro p.2 (And.intro (hlplus p.2 hpplus) (Prod.ext rfl rfl))
    | some a =>
      have hpair := PredFinite.pair_of_list lstar (fun s' s'' => L.base.step a s' s'')
        (fun s' _ => hfin.1 s' a)
      exact PredFinite.subset (fun p hp => And.intro (hlstar p.1 hp.1) hp.2) hpair

end LTSTau

/-! ## Section 2: `HMLU`, Guarded Silent Paths, Positivity, and Left-Positivity -/

/-- Guarded silent path `s ->>^P_tau s'`: every state along the `tau`-sequence from `s` to `s'`
satisfies predicate `P`. Built directly over `Huet80.RedStar`. -/
def GuardedTauPath {X : Type u} {A : Type v} (L : LTSTau X A)
    (P : X -> Prop) (s s' : X) : Prop :=
  P s /\ RedStar (fun x y => L.tau x y /\ P x /\ P y) s s'

namespace GuardedTauPath

/-- Every guarded silent path embeds into an unguarded `tauStar` path. -/
theorem to_tauStar {X : Type u} {A : Type v} {L : LTSTau X A} {P : X -> Prop} {s s' : X}
    (h : GuardedTauPath L P s s') : L.tauStar s s' :=
  RedStar.mono (fun _ _ hr => hr.1) h.2

/-- Both endpoints of a guarded silent path satisfy the guard predicate. -/
theorem endpoints {X : Type u} {A : Type v} {L : LTSTau X A} {P : X -> Prop} {s s' : X}
    (h : GuardedTauPath L P s s') : P s /\ P s' := by
  refine And.intro h.1 ?_
  induction h.2 with
  | refl => exact h.1
  | tail _ hstep _ => exact hstep.2.2

/-- Reflexive zero-step guarded path at any state satisfying `P`. -/
theorem refl {X : Type u} {A : Type v} {L : LTSTau X A} {P : X -> Prop} {s : X} (hs : P s) :
    GuardedTauPath L P s s :=
  And.intro hs (RedStar.refl s)

/-- Prepending a single `tau`-step to a guarded silent path. -/
theorem head {X : Type u} {A : Type v} {L : LTSTau X A} {P : X -> Prop} {s t s' : X}
    (hstep : L.tau s t) (hs : P s) (hrest : GuardedTauPath L P t s') :
    GuardedTauPath L P s s' :=
  And.intro hs (RedStar.head (And.intro hstep (And.intro hs hrest.1)) hrest.2)

/-- Transitivity of guarded silent paths. -/
theorem trans {X : Type u} {A : Type v} {L : LTSTau X A} {P : X -> Prop} {s t u : X}
    (h1 : GuardedTauPath L P s t) (h2 : GuardedTauPath L P t u) :
    GuardedTauPath L P s u :=
  And.intro h1.1 (RedStar.trans h1.2 h2.2)

/-- Monotonicity of guarded silent paths under predicate implication. -/
theorem mono {X : Type u} {A : Type v} {L : LTSTau X A} {P Q : X -> Prop}
    (himp : forall x, P x -> Q x) {s s' : X} (h : GuardedTauPath L P s s') :
    GuardedTauPath L Q s s' :=
  And.intro (himp s h.1)
    (RedStar.mono (fun _ _ hr => And.intro hr.1 (And.intro (himp _ hr.2.1) (himp _ hr.2.2))) h.2)

/-- Strengthening a guarded path by a forward `tau`-invariant predicate `Q`. -/
theorem and_forward_invariant {X : Type u} {A : Type v} {L : LTSTau X A}
    {P Q : X -> Prop} (hinv : forall x y, L.tau x y -> Q x -> Q y) {s s' : X}
    (hgp : GuardedTauPath L P s s') (hQs : Q s) :
    GuardedTauPath L (fun x => P x /\ Q x) s s' := by
  refine RedStar.induction_head (R := fun x y => L.tau x y /\ P x /\ P y)
    (P := fun a b => P a -> Q a -> GuardedTauPath L (fun x => P x /\ Q x) a b)
    (fun a hPa hQa => refl (And.intro hPa hQa))
    (fun {x y z} hxy _ ih hPx hQx => ?_)
    hgp.2 hgp.1 hQs
  have hQy := hinv x y hxy.1 hQx
  exact head hxy.1 (And.intro hPx hQx) (ih hxy.2.2 hQy)

/-- Every `tauStar` path is a `True`-guarded path and vice versa. -/
theorem true_iff_tauStar {X : Type u} {A : Type v} {L : LTSTau X A} {s s' : X} :
    GuardedTauPath L (fun _ => True) s s' <-> L.tauStar s s' := by
  constructor
  . exact fun h => h.to_tauStar
  . intro h
    exact And.intro trivial (RedStar.mono (fun _ _ ht => And.intro ht (And.intro trivial trivial)) h)

/-- Lifting backward-closed (`pos`-like) predicates from the target of a `tauStar` path to a
guarded path. -/
theorem of_tauStar_backward {X : Type u} {A : Type v} {L : LTSTau X A} {P : X -> Prop}
    (hback : forall x y, L.tau x y -> P y -> P x) {s s' : X}
    (hstar : L.tauStar s s') (hs' : P s') : GuardedTauPath L P s s' := by
  refine RedStar.induction_head (R := L.tau)
    (P := fun a b => P b -> GuardedTauPath L P a b)
    (fun _ hb => refl hb)
    (fun {x y z} hxy _ ih hz => ?_)
    hstar hs'
  have hrec := ih hz
  exact head hxy (hback x y hxy hrec.1) hrec

end GuardedTauPath

/-- **Definition 2.3 (Hennessy-Milner Logic with Until, `HMLU`):**
Modal formulas with `untilMod delta alpha psi` (`delta <alpha> psi`), where `alpha : Option A`
(`none = tau`, `some a = a`). -/
inductive HMLU (A : Type v) : Type v where
  -- Verum (`top`).
  | top : HMLU A
  -- Boolean negation (`~ phi`).
  | neg : HMLU A -> HMLU A
  -- Conjunction (`phi1 /\ phi2`).
  | conj : HMLU A -> HMLU A -> HMLU A
  -- Until modality (`delta <alpha> psi`).
  | untilMod : HMLU A -> Option A -> HMLU A -> HMLU A
  deriving DecidableEq

namespace HMLU

/-- Falsum shorthand `bot := ~ top`. -/
def bot {A : Type v} : HMLU A :=
  .neg .top

/-- Disjunction shorthand `phi1 \/ phi2 := ~ (~ phi1 /\ ~ phi2)`. -/
def disj {A : Type v} (phi1 phi2 : HMLU A) : HMLU A :=
  .neg (.conj (.neg phi1) (.neg phi2))

/-- Standard diamond shorthand `<alpha> phi := top <alpha> phi`. -/
def dia {A : Type v} (alpha : Option A) (phi : HMLU A) : HMLU A :=
  .untilMod .top alpha phi

/-- **Definition 2.4 (`HMLU` Satisfaction Relation `s |= phi`):**
Interprets `delta <alpha> psi` via guarded silent paths `s ->>^delta_tau s' ->_(alpha) s''`. -/
def sat {X : Type u} {A : Type v} (L : LTSTau X A) : X -> HMLU A -> Prop
  | _, .top => True
  | s, .neg phi => Not (sat L s phi)
  | s, .conj phi1 phi2 => sat L s phi1 /\ sat L s phi2
  | s, .untilMod delta alpha psi =>
    exists s' s'', GuardedTauPath L (fun x => sat L x delta) s s' /\
      L.optStep alpha s' s'' /\ sat L s'' psi

/-- Simplification of falsum satisfaction in `HMLU`. -/
@[simp] theorem sat_bot {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    sat L s HMLU.bot <-> False := by
  simp [HMLU.bot, sat]

/-- Simplification of disjunction satisfaction in `HMLU`. -/
@[simp] theorem sat_disj {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) (phi1 phi2 : HMLU A) :
    sat L s (HMLU.disj phi1 phi2) <-> sat L s phi1 \/ sat L s phi2 := by
  simp only [HMLU.disj, sat]
  rcases Classical.em (sat L s phi1) with h1 | h1 <;>
    rcases Classical.em (sat L s phi2) with h2 | h2
  . exact Iff.intro (fun _ => Or.inl h1) (fun _ h => h.1 h1)
  . exact Iff.intro (fun _ => Or.inl h1) (fun _ h => h.1 h1)
  . exact Iff.intro (fun _ => Or.inr h2) (fun _ h => h.2 h2)
  . constructor
    . intro h; exact False.elim (h (And.intro h1 h2))
    . intro hp
      cases hp with
      | inl hp1 => exact False.elim (h1 hp1)
      | inr hp2 => exact False.elim (h2 hp2)

/-- Simplification of `<alpha> phi` diamond satisfaction in `HMLU`. -/
@[simp] theorem sat_dia {X : Type u} {A : Type v} (L : LTSTau X A) (s : X)
    (alpha : Option A) (phi : HMLU A) :
    sat L s (HMLU.dia alpha phi) <->
      exists s' s'', L.eventualStep alpha s s' s'' /\ sat L s'' phi := by
  simp only [HMLU.dia, sat, LTSTau.eventualStep]
  constructor
  . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
    exact Exists.intro s' (Exists.intro s'' (And.intro (And.intro hgp.to_tauStar hstep) hs''))
  . intro (Exists.intro s' (Exists.intro s'' (And.intro (And.intro hstar hstep) hs'')))
    refine Exists.intro s' (Exists.intro s'' (And.intro ?_ (And.intro hstep hs'')))
    exact GuardedTauPath.true_iff_tauStar.mpr hstar

/-- Finite conjunction of `HMLU` formulas. -/
def bigConj {A : Type v} : List (HMLU A) -> HMLU A
  | [] => .top
  | p :: ps => .conj p (bigConj ps)

/-- Finite disjunction of `HMLU` formulas. -/
def bigDisj {A : Type v} : List (HMLU A) -> HMLU A
  | [] => HMLU.bot
  | p :: ps => HMLU.disj p (bigDisj ps)

/-- Satisfaction of `HMLU.bigConj` holds iff every element holds. -/
theorem sat_bigConj_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    forall ps : List (HMLU A), sat L s (bigConj ps) <-> forall p, Membership.mem ps p -> sat L s p
  | [] => by simp [bigConj, sat]
  | p :: ps => by
    simp only [bigConj, sat, List.mem_cons]
    constructor
    . intro h q hq
      cases hq with
      | inl hqp => exact Eq.subst hqp.symm h.1
      | inr hqps => exact (sat_bigConj_iff L s ps).mp h.2 q hqps
    . intro h
      exact And.intro (h p (Or.inl rfl))
        ((sat_bigConj_iff L s ps).mpr (fun q hq => h q (Or.inr hq)))

/-- Satisfaction of `HMLU.bigDisj` holds iff some element holds. -/
theorem sat_bigDisj_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    forall ps : List (HMLU A), sat L s (bigDisj ps) <-> exists p, Membership.mem ps p /\ sat L s p
  | [] => by simp [bigDisj, sat_bot]
  | p :: ps => by
    simp only [bigDisj, sat_disj, List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl hp => exact Exists.intro p (And.intro (Or.inl rfl) hp)
      | inr hps =>
        cases (sat_bigDisj_iff L s ps).mp hps with | intro q hq =>
          exact Exists.intro q (And.intro (Or.inr hq.1) hq.2)
    . intro h
      cases h with | intro q hq =>
        cases hq.1 with
        | inl hqp => exact Or.inl (Eq.subst hqp hq.2)
        | inr hqps => exact Or.inr ((sat_bigDisj_iff L s ps).mpr (Exists.intro q (And.intro hqps hq.2)))

/-- Entailment between `HMLU` formulas across all `LTSTau`s and states (Definition A.1). -/
def Entails {A : Type v} (phi psi : HMLU A) : Prop :=
  forall {X : Type u} (L : LTSTau X A) (s : X), sat L s phi -> sat L s psi

/-- Semantic equivalence of `HMLU` formulas across all `LTSTau`s and states (Definition A.1). -/
def Equiv {A : Type v} (phi psi : HMLU A) : Prop :=
  forall {X : Type u} (L : LTSTau X A) (s : X), sat L s phi <-> sat L s psi

mutual
  /-- **Definition 2.8 (Positive `HMLU` Formula):**
  Every until modality has a positive formula on its left and no unguarded modalities sit under
  odd negations. -/
  def isPos {A : Type v} : HMLU A -> Bool
    | .top => true
    | .neg phi => isNeg phi
    | .conj phi1 phi2 => isPos phi1 && isPos phi2
    | .untilMod delta _ _ => isPos delta

  /-- **Definition 2.8 (Negative `HMLU` Formula):**
  Boolean combinations of `top` and negated positive formulas, excluding outer modalities. -/
  def isNeg {A : Type v} : HMLU A -> Bool
    | .top => true
    | .neg phi => isPos phi
    | .conj phi1 phi2 => isNeg phi1 && isNeg phi2
    | .untilMod _ _ _ => false
end

/-- Negation of a positive formula is negative. -/
theorem isNeg_neg_of_isPos {A : Type v} {phi : HMLU A} (h : phi.isPos = true) :
    (HMLU.neg phi).isNeg = true := h

/-- Disjunction of two positive formulas is positive. -/
theorem isPos_disj {A : Type v} {phi1 phi2 : HMLU A}
    (h1 : phi1.isPos = true) (h2 : phi2.isPos = true) :
    (HMLU.disj phi1 phi2).isPos = true := by
  simp [HMLU.disj, isPos, isNeg, h1, h2]

/-- **Lemma 2.9 (Silent-Step Transfer of Positive and Negative Formulas):**
If `s ->_tau t`, positive formulas reflect backward (`t |= phi -> s |= phi`) and negative
formulas preserve forward (`s |= phi -> t |= phi`). -/
theorem lem2_9_tau_transfer {X : Type u} {A : Type v} (L : LTSTau X A) :
    forall phi : HMLU A,
      (phi.isPos = true -> forall s t, L.tau s t -> sat L t phi -> sat L s phi) /\
      (phi.isNeg = true -> forall s t, L.tau s t -> sat L s phi -> sat L t phi)
  | .top => And.intro (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
  | .neg phi => by
    have ih := lem2_9_tau_transfer L phi
    exact And.intro
      (fun hpos s t htau ht hs => ht (ih.2 hpos s t htau hs))
      (fun hneg s t htau hs ht => hs (ih.1 hneg s t htau ht))
  | .conj phi1 phi2 => by
    have ih1 := lem2_9_tau_transfer L phi1
    have ih2 := lem2_9_tau_transfer L phi2
    refine And.intro ?_ ?_
    . intro hpos s t htau ht
      simp only [isPos, Bool.and_eq_true] at hpos
      exact And.intro (ih1.1 hpos.1 s t htau ht.1) (ih2.1 hpos.2 s t htau ht.2)
    . intro hneg s t htau hs
      simp only [isNeg, Bool.and_eq_true] at hneg
      exact And.intro (ih1.2 hneg.1 s t htau hs.1) (ih2.2 hneg.2 s t htau hs.2)
  | .untilMod delta alpha psi => by
    have ihd := lem2_9_tau_transfer L delta
    refine And.intro ?_ (fun hneg => Bool.noConfusion hneg)
    intro hpos s t htau (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
    have hsdelta : sat L s delta := ihd.1 hpos s t htau hgp.1
    exact Exists.intro s' (Exists.intro s''
      (And.intro (GuardedTauPath.head htau hsdelta hgp) (And.intro hstep hs'')))

/-- Multi-step silent transfer for positive formulas along `s ->>_tau t`. -/
theorem tauStar_pos_transfer {X : Type u} {A : Type v} (L : LTSTau X A)
    {phi : HMLU A} (hpos : phi.isPos = true) {s t : X}
    (hstar : L.tauStar s t) (ht : sat L t phi) : sat L s phi := by
  refine RedStar.induction_head (R := L.tau)
    (P := fun a b => sat L b phi -> sat L a phi)
    (fun _ h => h)
    (fun hxy _ ih hb => (lem2_9_tau_transfer L phi).1 hpos _ _ hxy (ih hb))
    hstar ht

/-- Multi-step silent preservation for negative formulas along `s ->>_tau t`. -/
theorem tauStar_neg_preserve {X : Type u} {A : Type v} (L : LTSTau X A)
    {phi : HMLU A} (hneg : phi.isNeg = true) {s t : X}
    (hstar : L.tauStar s t) (hs : sat L s phi) : sat L t phi := by
  induction hstar with
  | refl => exact hs
  | tail _ hstep ih => exact (lem2_9_tau_transfer L phi).2 hneg _ _ hstep ih

/-- **Definition 2.10 (Left-Positive `HMLU` Formula):**
Every subformula of the form `delta <alpha> psi` has `delta` positive. -/
def isLeftPos {A : Type v} : HMLU A -> Bool
  | .top => true
  | .neg phi => isLeftPos phi
  | .conj phi1 phi2 => isLeftPos phi1 && isLeftPos phi2
  | .untilMod delta _ psi => delta.isPos && isLeftPos delta && isLeftPos psi

/-- Disjunction preserves left-positivity. -/
theorem isLeftPos_disj {A : Type v} {phi1 phi2 : HMLU A}
    (h1 : phi1.isLeftPos = true) (h2 : phi2.isLeftPos = true) :
    (HMLU.disj phi1 phi2).isLeftPos = true := by
  simp [HMLU.disj, isLeftPos, h1, h2]

/-- Just-before semantics for `HMLU` formulas (Lemma 2.11): checks `delta` solely at the state
`s'` immediately before the visible/optional step `s' ->_(alpha) s''`. -/
def satJustBefore {X : Type u} {A : Type v} (L : LTSTau X A) : X -> HMLU A -> Prop
  | _, .top => True
  | s, .neg phi => Not (satJustBefore L s phi)
  | s, .conj phi1 phi2 => satJustBefore L s phi1 /\ satJustBefore L s phi2
  | s, .untilMod delta alpha psi =>
    exists s' s'', L.tauStar s s' /\ L.optStep alpha s' s'' /\
      satJustBefore L s' delta /\ satJustBefore L s'' psi

/-- **Lemma 2.11 (Coincidence of Until and Just-Before on Left-Positive Formulas):**
For every left-positive `HMLU` formula `phi`, `s |= phi` under the until semantics holds iff `phi`
holds under the just-before semantics `satJustBefore`. -/
theorem lem2_11_leftPos_sat_iff {X : Type u} {A : Type v} (L : LTSTau X A) :
    forall phi : HMLU A, phi.isLeftPos = true ->
      forall s : X, sat L s phi <-> satJustBefore L s phi
  | .top, _, _ => Iff.rfl
  | .neg phi, hlp, s => by
    simp only [sat, satJustBefore]
    exact not_congr (lem2_11_leftPos_sat_iff L phi hlp s)
  | .conj phi1 phi2, hlp, s => by
    simp only [isLeftPos, Bool.and_eq_true] at hlp
    simp only [sat, satJustBefore]
    exact and_congr (lem2_11_leftPos_sat_iff L phi1 hlp.1 s)
      (lem2_11_leftPos_sat_iff L phi2 hlp.2 s)
  | .untilMod delta alpha psi, hlp, s => by
    simp only [isLeftPos, Bool.and_eq_true] at hlp
    have hdpos : delta.isPos = true := hlp.1.1
    have hdlp : delta.isLeftPos = true := hlp.1.2
    have hplp : psi.isLeftPos = true := hlp.2
    simp only [sat, satJustBefore]
    constructor
    . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
      refine Exists.intro s' (Exists.intro s''
        (And.intro hgp.to_tauStar (And.intro hstep (And.intro ?_ ?_))))
      . exact (lem2_11_leftPos_sat_iff L delta hdlp s').mp hgp.endpoints.2
      . exact (lem2_11_leftPos_sat_iff L psi hplp s'').mp hs''
    . intro (Exists.intro s' (Exists.intro s''
        (And.intro hstar (And.intro hstep (And.intro hs' hs'')))))
      have hs'sat : sat L s' delta := (lem2_11_leftPos_sat_iff L delta hdlp s').mpr hs'
      have hgp : GuardedTauPath L (fun x => sat L x delta) s s' :=
        GuardedTauPath.of_tauStar_backward (fun x y hxy hy => (lem2_9_tau_transfer L delta).1 hdpos x y hxy hy)
          hstar hs'sat
      exact Exists.intro s' (Exists.intro s''
        (And.intro hgp (And.intro hstep ((lem2_11_leftPos_sat_iff L psi hplp s'').mpr hs''))))

end HMLU

/-! ### Example 2.7: Necessity of Left Positivity for Silent-Step Transfer -/

/-- State space `{s, t, q, p}` and actions `{a, b}` for Example 2.7. -/
inductive Ex27State : Type where
  -- Source state `s` with `s ->_tau t` and `s ->_a q`.
  | s : Ex27State
  -- Target state `t` with `t ->_b p`.
  | t : Ex27State
  -- `a`-successor `q`.
  | q : Ex27State
  -- `b`-successor `p`.
  | p : Ex27State
  deriving DecidableEq

/-- Visible action labels `{a, b}` for Example 2.7. -/
inductive Ex27Act : Type where
  -- Action `a`.
  | a : Ex27Act
  -- Action `b`.
  | b : Ex27Act
  deriving DecidableEq

/-- Silent-step LTS of Example 2.7 (`s ->_tau t`, `s ->_a q`, `t ->_b p`). -/
def ex27LTS : LTSTau Ex27State Ex27Act where
  base := { step := fun act x y =>
    (act = .a /\ x = .s /\ y = .q) \/ (act = .b /\ x = .t /\ y = .p) }
  tau x y := x = .s /\ y = .t

/-- Verification of Example 2.7: `phi = (~ <a> top) <b> top` has negations strictly under a
modality (on the left), holds at `t`, yet fails at `s` despite `s ->_tau t`. -/
theorem ex27_non_positive_left_counterexample :
    let phi : HMLU Ex27Act :=
      .untilMod (.neg (HMLU.dia (some .a) .top)) (some .b) .top
    ex27LTS.tau .s .t /\
    phi.isPos = false /\
    HMLU.sat ex27LTS .t phi /\
    Not (HMLU.sat ex27LTS .s phi) := by
  refine And.intro (And.intro rfl rfl) (And.intro rfl (And.intro ?_ ?_))
  . refine Exists.intro Ex27State.t (Exists.intro Ex27State.p
      (And.intro ?_ (And.intro (Or.inr (And.intro rfl (And.intro rfl rfl))) trivial)))
    refine GuardedTauPath.refl (fun h => ?_)
    cases h with | intro s' hs' =>
      cases hs' with | intro s'' hs'' =>
        rcases RedStar.cases_head hs''.1.2 with heq | htail
        . subst heq
          cases hs''.2.1 with
          | inl h1 => cases h1.2.1
          | inr h2 => cases h2.1
        . cases htail with | intro y hy => cases hy.1.1.1
  . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp _)))
    have hns : HMLU.sat ex27LTS .s (.neg (HMLU.dia (some .a) .top)) := hgp.1
    apply hns
    refine (HMLU.sat_dia ex27LTS .s (some .a) .top).mpr ?_
    exact Exists.intro Ex27State.s (Exists.intro Ex27State.q
      (And.intro (And.intro (RedStar.refl _) (Or.inl (And.intro rfl (And.intro rfl rfl)))) trivial))

/-! ## Section 3: `PHMLU` and Signed Conjunctions (`Def. 2.12`, `Notation 2.13`) -/

/-- **Definition 2.12 (Positive Hennessy-Milner Logic with Until, `PHMLU`):**
Constructed so every formula is simultaneously positive and left-positive:
`phi := top | bot | phi1 /\ phi2 | phi1 \/ phi2 | delta <alpha> (phi1 /\ ~ phi2)`. -/
inductive PHMLU (A : Type v) : Type v where
  -- Verum (`top`).
  | top : PHMLU A
  -- Falsum (`bot`).
  | bot : PHMLU A
  -- Positive conjunction (`phi1 /\ phi2`).
  | conj : PHMLU A -> PHMLU A -> PHMLU A
  -- Positive disjunction (`phi1 \/ phi2`).
  | disj : PHMLU A -> PHMLU A -> PHMLU A
  -- Until modality with positive/negative postcondition (`delta <alpha> (psi1 /\ ~ psi2)`).
  | untilDiff : PHMLU A -> Option A -> PHMLU A -> PHMLU A -> PHMLU A
  deriving DecidableEq

namespace PHMLU

/-- Embedding of `PHMLU` into `HMLU` (Definition 2.12). -/
def toHMLU {A : Type v} : PHMLU A -> HMLU A
  | .top => .top
  | .bot => HMLU.bot
  | .conj p1 p2 => .conj p1.toHMLU p2.toHMLU
  | .disj p1 p2 => HMLU.disj p1.toHMLU p2.toHMLU
  | .untilDiff delta alpha psi1 psi2 =>
    .untilMod delta.toHMLU alpha (.conj psi1.toHMLU (.neg psi2.toHMLU))

/-- Positive diamond shorthand `<alpha> phi := top <alpha> (phi /\ ~ bot)`. -/
def dia {A : Type v} (alpha : Option A) (phi : PHMLU A) : PHMLU A :=
  .untilDiff .top alpha phi .bot

/-- Until shorthand `delta <alpha> phi := delta <alpha> (phi /\ ~ bot)`. -/
def untilPos {A : Type v} (delta : PHMLU A) (alpha : Option A) (phi : PHMLU A) : PHMLU A :=
  .untilDiff delta alpha phi .bot

/-- Every `PHMLU` formula embeds to a positive `HMLU` formula. -/
theorem toHMLU_isPos {A : Type v} : forall p : PHMLU A, p.toHMLU.isPos = true
  | .top => rfl
  | .bot => rfl
  | .conj p1 p2 => by simp [toHMLU, HMLU.isPos, toHMLU_isPos p1, toHMLU_isPos p2]
  | .disj p1 p2 => HMLU.isPos_disj (toHMLU_isPos p1) (toHMLU_isPos p2)
  | .untilDiff delta _ _ _ => by simp [toHMLU, HMLU.isPos, toHMLU_isPos delta]

/-- Every `PHMLU` formula embeds to a left-positive `HMLU` formula. -/
theorem toHMLU_isLeftPos {A : Type v} : forall p : PHMLU A, p.toHMLU.isLeftPos = true
  | .top => rfl
  | .bot => rfl
  | .conj p1 p2 => by simp [toHMLU, HMLU.isLeftPos, toHMLU_isLeftPos p1, toHMLU_isLeftPos p2]
  | .disj p1 p2 => HMLU.isLeftPos_disj (toHMLU_isLeftPos p1) (toHMLU_isLeftPos p2)
  | .untilDiff delta _ psi1 psi2 => by
    simp [toHMLU, HMLU.isLeftPos, toHMLU_isPos delta, toHMLU_isLeftPos delta,
      toHMLU_isLeftPos psi1, toHMLU_isLeftPos psi2]

/-- Satisfaction of a `PHMLU` formula via its embedding into `HMLU`. -/
def sat {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) (p : PHMLU A) : Prop :=
  HMLU.sat L s p.toHMLU

/-- `PHMLU` theory `ThP(s)` (Definition 2.12). -/
def ThP {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) : PHMLU A -> Prop :=
  fun p => sat L s p

/-- Simplification of `top` in `PHMLU`. -/
@[simp] theorem sat_top {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    sat L s .top <-> True := Iff.rfl

/-- Simplification of `bot` in `PHMLU`. -/
@[simp] theorem sat_bot {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    sat L s .bot <-> False := HMLU.sat_bot L s

/-- Simplification of `conj` in `PHMLU`. -/
@[simp] theorem sat_conj {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) (p1 p2 : PHMLU A) :
    sat L s (.conj p1 p2) <-> sat L s p1 /\ sat L s p2 := Iff.rfl

/-- Simplification of `disj` in `PHMLU`. -/
@[simp] theorem sat_disj {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) (p1 p2 : PHMLU A) :
    sat L s (.disj p1 p2) <-> sat L s p1 \/ sat L s p2 :=
  HMLU.sat_disj L s p1.toHMLU p2.toHMLU

/-- Just-before characterization of `PHMLU.untilDiff` (via Lemmas 2.9 and 2.11). -/
theorem sat_untilDiff_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X)
    (delta : PHMLU A) (alpha : Option A) (psi1 psi2 : PHMLU A) :
    sat L s (.untilDiff delta alpha psi1 psi2) <->
      exists s' s'', L.eventualStep alpha s s' s'' /\
        sat L s' delta /\ sat L s'' psi1 /\ Not (sat L s'' psi2) := by
  simp only [sat, toHMLU, HMLU.sat, LTSTau.eventualStep]
  constructor
  . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
    exact Exists.intro s' (Exists.intro s''
      (And.intro (And.intro hgp.to_tauStar hstep) (And.intro hgp.endpoints.2 hs'')))
  . intro (Exists.intro s' (Exists.intro s'' (And.intro (And.intro hstar hstep)
      (And.intro hs' (And.intro hs1 hs2)))))
    refine Exists.intro s' (Exists.intro s'' (And.intro ?_ (And.intro hstep (And.intro hs1 hs2))))
    exact GuardedTauPath.of_tauStar_backward
      (fun x y hxy hy => (HMLU.lem2_9_tau_transfer L delta.toHMLU).1 (toHMLU_isPos delta) x y hxy hy)
      hstar hs'

/-- Silent-step backward transfer for `PHMLU` formulas (from Lemma 2.9). -/
theorem sat_of_tauStar {X : Type u} {A : Type v} (L : LTSTau X A) {p : PHMLU A}
    {s t : X} (hstar : L.tauStar s t) (ht : sat L t p) : sat L s p :=
  HMLU.tauStar_pos_transfer L (toHMLU_isPos p) hstar ht

/-- Finite conjunction of `PHMLU` formulas. -/
def bigConj {A : Type v} : List (PHMLU A) -> PHMLU A
  | [] => .top
  | p :: ps => .conj p (bigConj ps)

/-- Finite disjunction of `PHMLU` formulas. -/
def bigDisj {A : Type v} : List (PHMLU A) -> PHMLU A
  | [] => .bot
  | p :: ps => .disj p (bigDisj ps)

/-- Satisfaction of `PHMLU.bigConj` holds iff every member holds. -/
theorem sat_bigConj_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    forall ps : List (PHMLU A), sat L s (bigConj ps) <-> forall p, Membership.mem ps p -> sat L s p
  | [] => by simp [bigConj]
  | p :: ps => by
    simp only [bigConj, sat_conj, List.mem_cons]
    constructor
    . intro h q hq
      cases hq with
      | inl hqp => exact Eq.subst hqp.symm h.1
      | inr hqps => exact (sat_bigConj_iff L s ps).mp h.2 q hqps
    . intro h
      exact And.intro (h p (Or.inl rfl))
        ((sat_bigConj_iff L s ps).mpr (fun q hq => h q (Or.inr hq)))

/-- Satisfaction of `PHMLU.bigDisj` holds iff some member holds. -/
theorem sat_bigDisj_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    forall ps : List (PHMLU A), sat L s (bigDisj ps) <-> exists p, Membership.mem ps p /\ sat L s p
  | [] => by simp [bigDisj]
  | p :: ps => by
    simp only [bigDisj, sat_disj, List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl hp => exact Exists.intro p (And.intro (Or.inl rfl) hp)
      | inr hps =>
        cases (sat_bigDisj_iff L s ps).mp hps with | intro q hq =>
          exact Exists.intro q (And.intro (Or.inr hq.1) hq.2)
    . intro h
      cases h with | intro q hq =>
        cases hq.1 with
        | inl hqp => exact Or.inl (Eq.subst hqp hq.2)
        | inr hqps => exact Or.inr ((sat_bigDisj_iff L s ps).mpr (Exists.intro q (And.intro hqps hq.2)))

end PHMLU

/-- **Notation 2.13 (`+-PHMLU`):**
A `PHMLU` formula or its negation. -/
inductive SignedPHMLU (A : Type v) : Type v where
  -- Positive `PHMLU` occurrence.
  | pos : PHMLU A -> SignedPHMLU A
  -- Negated `PHMLU` occurrence.
  | neg : PHMLU A -> SignedPHMLU A
  deriving DecidableEq

namespace SignedPHMLU

/-- Embedding of `SignedPHMLU` into `HMLU`. -/
def toHMLU {A : Type v} : SignedPHMLU A -> HMLU A
  | .pos p => p.toHMLU
  | .neg p => .neg p.toHMLU

/-- Every signed `PHMLU` formula embeds into a left-positive `HMLU` formula. -/
theorem toHMLU_isLeftPos {A : Type v} : forall x : SignedPHMLU A, x.toHMLU.isLeftPos = true
  | .pos p => p.toHMLU_isLeftPos
  | .neg p => p.toHMLU_isLeftPos

end SignedPHMLU

/-- **Notation 2.13 (`/\ +-PHMLU`):**
A finite conjunction of `+-PHMLU` formulas. -/
abbrev PMConjU (A : Type v) : Type v := List (SignedPHMLU A)

namespace PMConjU

/-- Positive segment `phi+` of a `PMConjU` (conjunction of positive conjuncts). -/
def posPart {A : Type v} : PMConjU A -> PHMLU A
  | [] => .top
  | .pos p :: xs => .conj p (posPart xs)
  | .neg _ :: xs => posPart xs

/-- Negative segment `phi-` of a `PMConjU` (disjunction of negated conjuncts). -/
def negPart {A : Type v} : PMConjU A -> PHMLU A
  | [] => .bot
  | .pos _ :: xs => negPart xs
  | .neg p :: xs => .disj p (negPart xs)

/-- `HMLU` conjunction corresponding to a `PMConjU`. -/
def toHMLU {A : Type v} (xs : PMConjU A) : HMLU A :=
  HMLU.bigConj (xs.map SignedPHMLU.toHMLU)

/-- Disjunction of a list of `PMConjU` formulas in `HMLU`. -/
def bigDisjHMLU {A : Type v} (ds : List (PMConjU A)) : HMLU A :=
  HMLU.bigDisj (ds.map PMConjU.toHMLU)

/-- Every `PMConjU` is left-positive. -/
theorem toHMLU_isLeftPos {A : Type v} : forall xs : PMConjU A, xs.toHMLU.isLeftPos = true
  | [] => rfl
  | x :: xs => by
    unfold toHMLU
    simp only [List.map_cons, HMLU.bigConj, HMLU.isLeftPos, Bool.and_eq_true]
    exact And.intro x.toHMLU_isLeftPos (toHMLU_isLeftPos xs)

/-- Every disjunction of `PMConjU` formulas is left-positive. -/
theorem bigDisjHMLU_isLeftPos {A : Type v} :
    forall ds : List (PMConjU A), (bigDisjHMLU ds).isLeftPos = true
  | [] => rfl
  | d :: ds => HMLU.isLeftPos_disj (toHMLU_isLeftPos d) (bigDisjHMLU_isLeftPos ds)

/-- **Notation 2.13 Decomposition:**
Every `PMConjU` `phi` is equivalent to `phi+ /\ ~ phi-`. -/
theorem sat_iff_pos_neg {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    forall xs : PMConjU A,
      HMLU.sat L s xs.toHMLU <-> PHMLU.sat L s xs.posPart /\ Not (PHMLU.sat L s xs.negPart)
  | [] => by simp [toHMLU, posPart, negPart, HMLU.bigConj, HMLU.sat]
  | .pos p :: xs => by
    have ih := sat_iff_pos_neg L s xs
    simp only [toHMLU, List.map_cons, HMLU.bigConj, HMLU.sat, SignedPHMLU.toHMLU,
      posPart, negPart, PHMLU.sat_conj]
    constructor
    . intro h
      have hpn := ih.mp h.2
      exact And.intro (And.intro h.1 hpn.1) hpn.2
    . intro h
      exact And.intro h.1.1 (ih.mpr (And.intro h.1.2 h.2))
  | .neg p :: xs => by
    have ih := sat_iff_pos_neg L s xs
    simp only [toHMLU, List.map_cons, HMLU.bigConj, HMLU.sat, SignedPHMLU.toHMLU,
      posPart, negPart, PHMLU.sat_disj]
    constructor
    . intro h
      have hpn := ih.mp h.2
      refine And.intro hpn.1 ?_
      intro hdisj
      cases hdisj with
      | inl hp => exact h.1 hp
      | inr hrest => exact hpn.2 hrest
    . intro h
      exact And.intro (fun hp => h.2 (Or.inl hp))
        (ih.mpr (And.intro h.1 (fun hrest => h.2 (Or.inr hrest))))

/-- Appending two `PMConjU` lists corresponds to conjunction in `HMLU`. -/
theorem sat_append_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X)
    (c1 c2 : PMConjU A) :
    HMLU.sat L s (c1 ++ c2).toHMLU <-> HMLU.sat L s c1.toHMLU /\ HMLU.sat L s c2.toHMLU := by
  simp only [toHMLU, List.map_append, HMLU.sat_bigConj_iff, List.mem_append]
  constructor
  . intro h
    exact And.intro (fun q hq => h q (Or.inl hq)) (fun q hq => h q (Or.inr hq))
  . intro h q hq
    cases hq with
    | inl hq1 => exact h.1 q hq1
    | inr hq2 => exact h.2 q hq2

/-- Satisfaction of `bigDisjHMLU` holds iff some disjunct holds. -/
theorem sat_bigDisjHMLU_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X)
    (ds : List (PMConjU A)) :
    HMLU.sat L s (bigDisjHMLU ds) <-> exists c, Membership.mem ds c /\ HMLU.sat L s c.toHMLU := by
  simp only [bigDisjHMLU, HMLU.sat_bigDisj_iff, List.mem_map]
  constructor
  . intro h
    cases h with | intro x hx =>
      cases hx.1 with | intro c hc =>
        exact Exists.intro c (And.intro hc.1 (Eq.subst hc.2.symm hx.2))
  . intro h
    cases h with | intro c hc =>
      exact Exists.intro c.toHMLU (And.intro (Exists.intro c (And.intro hc.1 rfl)) hc.2)

/-- Distributing binary conjunction over two `PMConjU` disjunctions. -/
def distConjU {A : Type v} (ds1 ds2 : List (PMConjU A)) : List (PMConjU A) :=
  ds1.flatMap (fun c1 => ds2.map (fun c2 => c1 ++ c2))

/-- Correctness of `distConjU`. -/
theorem sat_distConjU_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X)
    (ds1 ds2 : List (PMConjU A)) :
    HMLU.sat L s (bigDisjHMLU (distConjU ds1 ds2)) <->
      HMLU.sat L s (bigDisjHMLU ds1) /\ HMLU.sat L s (bigDisjHMLU ds2) := by
  simp only [sat_bigDisjHMLU_iff, distConjU, List.mem_flatMap, List.mem_map]
  constructor
  . intro h
    cases h with | intro c hc =>
      cases hc.1 with | intro c1 hc1 =>
        cases hc1.2 with | intro c2 hc2 =>
          have h12 : HMLU.sat L s c1.toHMLU /\ HMLU.sat L s c2.toHMLU := by
            have hc' := hc.2
            rw [<- hc2.2] at hc'
            exact (sat_append_iff L s c1 c2).mp hc'
          exact And.intro (Exists.intro c1 (And.intro hc1.1 h12.1))
            (Exists.intro c2 (And.intro hc2.1 h12.2))
  . intro h
    cases h.1 with | intro c1 hc1 =>
      cases h.2 with | intro c2 hc2 =>
        exact Exists.intro (c1 ++ c2)
          (And.intro (Exists.intro c1 (And.intro hc1.1 (Exists.intro c2 (And.intro hc2.1 rfl))))
            ((sat_append_iff L s c1 c2).mpr (And.intro hc1.2 hc2.2)))

/-- Distributing conjunction over a list of `PMConjU` disjunctions. -/
def conjDisjU {A : Type v} : List (List (PMConjU A)) -> List (PMConjU A)
  | [] => [[]]
  | d :: ds => distConjU d (conjDisjU ds)

/-- Correctness of `conjDisjU`. -/
theorem sat_conjDisjU_iff {X : Type u} {A : Type v} (L : LTSTau X A) (s : X) :
    forall dss : List (List (PMConjU A)),
      HMLU.sat L s (bigDisjHMLU (conjDisjU dss)) <->
        forall ds, Membership.mem dss ds -> HMLU.sat L s (bigDisjHMLU ds)
  | [] => by
    simp only [conjDisjU, sat_bigDisjHMLU_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    . intro _ ds hds; nomatch hds
    . intro _
      refine Exists.intro [] (And.intro rfl ?_)
      simp [toHMLU, HMLU.bigConj, HMLU.sat]
  | d :: ds => by
    simp only [conjDisjU, sat_distConjU_iff, sat_conjDisjU_iff L s ds, List.mem_cons]
    constructor
    . intro h q hq
      cases hq with
      | inl hqd => exact by subst hqd; exact h.1
      | inr hqds => exact h.2 q hqds
    . intro h
      exact And.intro (h d (Or.inl rfl)) (fun q hq => h q (Or.inr hq))

end PMConjU

/-! ## Section 4: Non-Repeating Sequence Compression `NRS(I)` and Elimination (`Thm. 2.14 / A.7`) -/

/-- Non-empty finite sequence `(head, tail)` representing `X^+` (Appendix A). -/
structure NEList (T : Type w) : Type w where
  -- Head element of the non-empty sequence.
  head : T
  -- Tail elements of the non-empty sequence.
  tail : List T
  deriving DecidableEq

namespace NEList

/-- Convert a non-empty sequence to a `List`. -/
def toList {T : Type w} (s : NEList T) : List T :=
  s.head :: s.tail

/-- Length of a non-empty sequence (at least `1`). -/
def length {T : Type w} (s : NEList T) : Nat :=
  1 + s.tail.length

/-- Pointwise map on non-empty sequences. -/
def map {T : Type w} {T' : Type u} (f : T -> T') (s : NEList T) : NEList T' where
  head := f s.head
  tail := s.tail.map f

end NEList

/-- Recursive `Gamma_alpha : HMLU^+ x HMLU -> HMLU` operator (Appendix A). -/
def gammaHMLU {A : Type v} (alpha : Option A) : NEList (HMLU A) -> HMLU A -> HMLU A
  | NEList.mk d [], psi => .untilMod d alpha psi
  | NEList.mk d1 (d2 :: ds), psi => .untilMod d1 none (gammaHMLU alpha (NEList.mk d2 ds) psi)

/-- Recursive `Gamma_P^alpha : (/\+-PHMLU)^+ x (/\+-PHMLU) -> /\+-PHMLU` operator (Appendix A). -/
def gammaP {A : Type v} (alpha : Option A) : NEList (PMConjU A) -> PMConjU A -> PMConjU A
  | NEList.mk d [], psi =>
    [SignedPHMLU.neg d.negPart,
     SignedPHMLU.pos (.untilDiff d.posPart alpha psi.posPart psi.negPart)]
  | NEList.mk d1 (d2 :: ds), psi =>
    let rest := gammaP alpha (NEList.mk d2 ds) psi
    [SignedPHMLU.neg d1.negPart,
     SignedPHMLU.pos (.untilDiff d1.posPart none rest.posPart rest.negPart)]

/-- Pointwise entailment relation on two equal-length non-empty lists of `HMLU` formulas. -/
inductive NEEntails {X : Type u} {A : Type v} (L : LTSTau X A) :
    NEList (HMLU A) -> NEList (HMLU A) -> Prop where
  -- Base case for singletons `delta` and `theta`.
  | single {d th : HMLU A} :
      (forall s, HMLU.sat L s d -> HMLU.sat L s th) ->
      NEEntails L (NEList.mk d []) (NEList.mk th [])
  -- Inductive step pairing heads and tails.
  | cons {d th : HMLU A} {ds ths : NEList (HMLU A)} :
      (forall s, HMLU.sat L s d -> HMLU.sat L s th) ->
      NEEntails L ds ths ->
      NEEntails L (NEList.mk d ds.toList) (NEList.mk th ths.toList)

/-- **Lemma A.2 (Monotonicity of `Gamma_alpha`):**
Pointwise entailment of equal-length non-empty prefix sequences lifts to `Gamma_alpha`. -/
theorem lemA2_gammaHMLU_mono {X : Type u} {A : Type v} (L : LTSTau X A) (alpha : Option A)
    {ds ths : NEList (HMLU A)} {psi : HMLU A} (hent : NEEntails L ds ths) :
    forall s : X, HMLU.sat L s (gammaHMLU alpha ds psi) ->
      HMLU.sat L s (gammaHMLU alpha ths psi) := by
  induction hent with
  | single hdt =>
    intro s hs
    simp only [gammaHMLU, HMLU.sat] at hs |-
    cases hs with | intro s' hs' =>
      cases hs' with | intro s'' hs'' =>
        exact Exists.intro s' (Exists.intro s''
          (And.intro (GuardedTauPath.mono hdt hs''.1) hs''.2))
  | @cons d th ds' ths' hdt _ ih =>
    intro s
    cases ds' with | mk d2 dl =>
      cases ths' with | mk th2 thl =>
        simp only [NEList.toList, gammaHMLU, HMLU.sat] at ih |-
        intro hs
        cases hs with | intro s' hs' =>
          cases hs' with | intro s'' hs'' =>
            exact Exists.intro s' (Exists.intro s''
              (And.intro (GuardedTauPath.mono hdt hs''.1) (And.intro hs''.2.1 (ih s'' hs''.2.2))))

/-- **Lemma A.3 (Splitting `delta <alpha> psi` into `~ delta- /\ delta+ <alpha> psi`):**
For any `delta : PMConjU A` and arbitrary `psi : HMLU A`, `delta <alpha> psi` is equivalent
to `~ delta- /\ delta+ <alpha> psi`. -/
theorem lemA3_until_split {X : Type u} {A : Type v} (L : LTSTau X A)
    (delta : PMConjU A) (alpha : Option A) (psi : HMLU A) (s : X) :
    HMLU.sat L s (.untilMod delta.toHMLU alpha psi) <->
      Not (PHMLU.sat L s delta.negPart) /\
        HMLU.sat L s (.untilMod delta.posPart.toHMLU alpha psi) := by
  constructor
  . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
    have hsdelta := (PMConjU.sat_iff_pos_neg L s delta).mp hgp.1
    refine And.intro hsdelta.2 (Exists.intro s' (Exists.intro s'' (And.intro ?_ (And.intro hstep hs''))))
    exact GuardedTauPath.mono (fun x hx => ((PMConjU.sat_iff_pos_neg L x delta).mp hx).1) hgp
  . intro (And.intro hnd (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs'')))))
    have hinv : forall x y, L.tau x y -> Not (PHMLU.sat L x delta.negPart) ->
        Not (PHMLU.sat L y delta.negPart) := fun x y hxy hnx =>
      (HMLU.lem2_9_tau_transfer L (.neg delta.negPart.toHMLU)).2
        (delta.negPart.toHMLU_isPos) x y hxy hnx
    have hboth := GuardedTauPath.and_forward_invariant hinv hgp hnd
    refine Exists.intro s' (Exists.intro s'' (And.intro ?_ (And.intro hstep hs'')))
    exact GuardedTauPath.mono (fun x hx => (PMConjU.sat_iff_pos_neg L x delta).mpr hx) hboth

/-- **Lemma A.4 (`Gamma_P^alpha` Equivalence with `Gamma_alpha`):**
For every `ds : NEList (PMConjU A)` and `psi : PMConjU A`, `Gamma_P^alpha(ds; psi)` is
semantically equivalent to `Gamma_alpha(ds; psi)`. -/
theorem lemA4_gammaP_equiv_gammaHMLU {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (psi : PMConjU A) :
    forall (d : PMConjU A) (ds : List (PMConjU A)) (s : X),
      HMLU.sat L s (gammaP alpha (NEList.mk d ds) psi).toHMLU <->
        HMLU.sat L s (gammaHMLU alpha (NEList.map PMConjU.toHMLU (NEList.mk d ds)) psi.toHMLU)
  | d, [], s => by
    have hsplit := lemA3_until_split L d alpha psi.toHMLU s
    simp only [gammaHMLU, NEList.map, List.map_nil]
    rw [hsplit]
    simp only [gammaP, PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
      SignedPHMLU.toHMLU, PHMLU.toHMLU, and_true]
    constructor
    . intro h
      cases h.2 with | intro s' hs' =>
        cases hs' with | intro s'' hs'' =>
          refine And.intro h.1 (Exists.intro s' (Exists.intro s''
            (And.intro hs''.1 (And.intro hs''.2.1 ?_))))
          exact (PMConjU.sat_iff_pos_neg L s'' psi).mpr hs''.2.2
    . intro h
      cases h.2 with | intro s' hs' =>
        cases hs' with | intro s'' hs'' =>
          refine And.intro h.1 (Exists.intro s' (Exists.intro s''
            (And.intro hs''.1 (And.intro hs''.2.1 ?_))))
          exact (PMConjU.sat_iff_pos_neg L s'' psi).mp hs''.2.2
  | d1, d2 :: ds, s => by
    have ih := fun t => lemA4_gammaP_equiv_gammaHMLU L alpha psi d2 ds t
    have hsplit := lemA3_until_split L d1 none
      (gammaHMLU alpha (NEList.map PMConjU.toHMLU (NEList.mk d2 ds)) psi.toHMLU) s
    simp only [gammaHMLU, NEList.map, List.map_cons] at hsplit |-
    rw [hsplit]
    simp only [gammaP, PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
      SignedPHMLU.toHMLU, PHMLU.toHMLU, and_true]
    constructor
    . intro h
      cases h.2 with | intro s' hs' =>
        cases hs' with | intro s'' hs'' =>
          refine And.intro h.1 (Exists.intro s' (Exists.intro s''
            (And.intro hs''.1 (And.intro hs''.2.1 ?_))))
          exact (ih s'').mp
            ((PMConjU.sat_iff_pos_neg L s'' (gammaP alpha (NEList.mk d2 ds) psi)).mpr hs''.2.2)
    . intro h
      cases h.2 with | intro s' hs' =>
        cases hs' with | intro s'' hs'' =>
          refine And.intro h.1 (Exists.intro s' (Exists.intro s''
            (And.intro hs''.1 (And.intro hs''.2.1 ?_))))
          exact (PMConjU.sat_iff_pos_neg L s'' (gammaP alpha (NEList.mk d2 ds) psi)).mp
            ((ih s'').mpr hs''.2.2)

private theorem gammaP_step_iff {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (psi : PMConjU A) (d : PMConjU A) (ds : List (PMConjU A)) (s : X) :
    HMLU.sat L s (gammaP alpha (NEList.mk d ds) psi).toHMLU <->
      Not (PHMLU.sat L s d.negPart) /\
        match ds with
        | [] => exists r t, L.eventualStep alpha s r t /\
            PHMLU.sat L r d.posPart /\ HMLU.sat L t psi.toHMLU
        | d2 :: rest => exists r t, L.eventualStep none s r t /\
            PHMLU.sat L r d.posPart /\
            HMLU.sat L t (gammaP alpha (NEList.mk d2 rest) psi).toHMLU := by
  cases ds with
  | nil =>
    simp only [gammaP, PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
      SignedPHMLU.toHMLU, and_true]
    change Not (PHMLU.sat L s d.negPart) /\
        PHMLU.sat L s (.untilDiff d.posPart alpha psi.posPart psi.negPart) <-> _
    rw [PHMLU.sat_untilDiff_iff]
    constructor
    . intro (And.intro hn (Exists.intro r (Exists.intro t (And.intro hev (And.intro hr hpn)))))
      exact And.intro hn (Exists.intro r (Exists.intro t
        (And.intro hev (And.intro hr ((PMConjU.sat_iff_pos_neg L t psi).mpr hpn)))))
    . intro (And.intro hn (Exists.intro r (Exists.intro t (And.intro hev (And.intro hr ht)))))
      exact And.intro hn (Exists.intro r (Exists.intro t
        (And.intro hev (And.intro hr ((PMConjU.sat_iff_pos_neg L t psi).mp ht)))))
  | cons d2 rest =>
    simp only [gammaP, PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
      SignedPHMLU.toHMLU, and_true]
    let g := gammaP alpha (NEList.mk d2 rest) psi
    change Not (PHMLU.sat L s d.negPart) /\
        PHMLU.sat L s (.untilDiff d.posPart none g.posPart g.negPart) <-> _
    rw [PHMLU.sat_untilDiff_iff]
    constructor
    . intro (And.intro hn (Exists.intro r (Exists.intro t (And.intro hev (And.intro hr hpn)))))
      exact And.intro hn (Exists.intro r (Exists.intro t
        (And.intro hev (And.intro hr ((PMConjU.sat_iff_pos_neg L t g).mpr hpn)))))
    . intro (And.intro hn (Exists.intro r (Exists.intro t (And.intro hev (And.intro hr ht)))))
      exact And.intro hn (Exists.intro r (Exists.intro t
        (And.intro hev (And.intro hr ((PMConjU.sat_iff_pos_neg L t g).mp ht)))))

private theorem gammaP_absorb_prefix {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (psi : PMConjU A) (d : PMConjU A) (ds : List (PMConjU A))
    {s u : X} (hsu : L.tauStar s u) (hnd : Not (PHMLU.sat L s d.negPart))
    (hu : HMLU.sat L u (gammaP alpha (NEList.mk d ds) psi).toHMLU) :
    HMLU.sat L s (gammaP alpha (NEList.mk d ds) psi).toHMLU := by
  rw [gammaP_step_iff] at hu |-
  refine And.intro hnd ?_
  cases ds with
  | nil =>
    cases hu.2 with | intro r hr =>
      cases hr with | intro t ht =>
        exact Exists.intro r (Exists.intro t
          (And.intro (And.intro (RedStar.trans hsu ht.1.1) ht.1.2) ht.2))
  | cons d2 rest =>
    cases hu.2 with | intro r hr =>
      cases hr with | intro t ht =>
        exact Exists.intro r (Exists.intro t
          (And.intro (And.intro (RedStar.trans hsu ht.1.1) ht.1.2) ht.2))

private theorem gammaP_walk_split {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (psi : PMConjU A) (d : PMConjU A) (l2 : List (PMConjU A)) :
    forall (l1 : List (PMConjU A)) (hd : PMConjU A) (s : X),
      HMLU.sat L s (gammaP alpha (NEList.mk hd (l1 ++ d :: l2)) psi).toHMLU ->
      exists u, L.tauStar s u /\ HMLU.sat L u (gammaP alpha (NEList.mk d l2) psi).toHMLU
  | [], hd, s, hs => by
    rw [List.nil_append, gammaP_step_iff] at hs
    cases hs.2 with | intro r hr =>
      cases hr with | intro t ht =>
        exact Exists.intro t (And.intro (RedStar.trans ht.1.1 (RedStar.of_redRefl ht.1.2)) ht.2.2)
  | a :: as, hd, s, hs => by
    rw [List.cons_append, gammaP_step_iff] at hs
    cases hs.2 with | intro r hr =>
      cases hr with | intro t ht =>
        cases gammaP_walk_split L alpha psi d l2 as a t ht.2.2 with | intro u hu =>
          exact Exists.intro u (And.intro
            (RedStar.trans (RedStar.trans ht.1.1 (RedStar.of_redRefl ht.1.2)) hu.1) hu.2)

private theorem gammaP_drop_middle {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (psi : PMConjU A) (d : PMConjU A)
    (l1 l2 : List (PMConjU A)) (s : X)
    (hs : HMLU.sat L s (gammaP alpha (NEList.mk d (l1 ++ d :: l2)) psi).toHMLU) :
    HMLU.sat L s (gammaP alpha (NEList.mk d l2) psi).toHMLU := by
  have hneg : Not (PHMLU.sat L s d.negPart) := ((gammaP_step_iff L alpha psi d _ s).mp hs).1
  cases gammaP_walk_split L alpha psi d l2 l1 d s hs with | intro u hu =>
    exact gammaP_absorb_prefix L alpha psi d l2 hu.1 hneg hu.2

/-- **Lemma A.5 (Duplicate Compression for `Gamma_P^alpha`):**
Whenever an element `d` appears twice in a `Gamma_P^alpha` prefix sequence, the segment strictly
after the first `d` up to and including the second `d` can be removed while preserving
satisfaction. -/
theorem lemA5_gammaP_compress {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (psi : PMConjU A) (d : PMConjU A) (mid suf : List (PMConjU A)) :
    forall (pre : List (PMConjU A)) (s : X),
      HMLU.sat L s (match pre with
        | [] => gammaP alpha (NEList.mk d (mid ++ d :: suf)) psi
        | a :: rest => gammaP alpha (NEList.mk a (rest ++ d :: mid ++ d :: suf)) psi).toHMLU ->
      HMLU.sat L s (match pre with
        | [] => gammaP alpha (NEList.mk d suf) psi
        | a :: rest => gammaP alpha (NEList.mk a (rest ++ d :: suf)) psi).toHMLU
  | [], s, hs => gammaP_drop_middle L alpha psi d mid suf s hs
  | a :: rest, s, hs => by
    cases rest with
    | nil =>
      simp only [List.nil_append] at hs |-
      rw [gammaP_step_iff] at hs |-
      cases hs.2 with | intro r hr =>
        cases hr with | intro t ht =>
          exact And.intro hs.1 (Exists.intro r (Exists.intro t
            (And.intro ht.1 (And.intro ht.2.1 (gammaP_drop_middle L alpha psi d mid suf t ht.2.2)))))
    | cons b bs =>
      have ih := lemA5_gammaP_compress L alpha psi d mid suf (b :: bs)
      simp only [List.cons_append] at ih hs |-
      rw [gammaP_step_iff] at hs |-
      cases hs.2 with | intro r hr =>
        cases hr with | intro t ht =>
          exact And.intro hs.1 (Exists.intro r (Exists.intro t
            (And.intro ht.1 (And.intro ht.2.1 (ih t ht.2.2)))))

private theorem list_split_of_mem {T : Type w} [DecidableEq T] {x : T} :
    forall l : List T, Membership.mem l x ->
      exists l1 l2 : List T, l = l1 ++ x :: l2 /\ l2.length < l.length
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h => by
    by_cases hyx : y = x
    . subst hyx
      exact Exists.intro [] (Exists.intro ys (And.intro rfl (Nat.lt_succ_self ys.length)))
    . have hys : Membership.mem ys x := by
        cases List.mem_cons.mp h with
        | inl hxy => exact False.elim (hyx hxy.symm)
        | inr hmem => exact hmem
      cases list_split_of_mem ys hys with | intro l1 hl1 =>
        cases hl1 with | intro l2 hl2 =>
          refine Exists.intro (y :: l1) (Exists.intro l2 (And.intro ?_ ?_))
          . rw [hl2.1]; rfl
          . exact Nat.lt_succ_of_lt hl2.2

private theorem exists_shorter_gammaP_of_not_nodup {X : Type u} {A : Type v} (L : LTSTau X A)
    (alpha : Option A) (deltas : List (PMConjU A)) (psi : PMConjU A)
    (getD : Fin deltas.length -> PMConjU A) :
    forall (tl : List (Fin deltas.length)) (hd : Fin deltas.length) (s : X),
      Not (hd :: tl).Nodup ->
      HMLU.sat L s (gammaP alpha (NEList.mk (getD hd) (tl.map getD)) psi).toHMLU ->
      exists seq' : NEList (Fin deltas.length),
        seq'.tail.length < tl.length /\
        HMLU.sat L s (gammaP alpha (seq'.map getD) psi).toHMLU
  | [], hd, _, hnd, _ => by
    exact False.elim (hnd (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)))
  | b :: bs, hd, s, hnd, hs => by
    by_cases hmem : Membership.mem (b :: bs) hd
    . cases list_split_of_mem (b :: bs) hmem with | intro l1 hl1 =>
        cases hl1 with | intro l2 hl2 =>
          have hseq : HMLU.sat L s
              (gammaP alpha (NEList.mk (getD hd) (l1.map getD ++ getD hd :: l2.map getD)) psi).toHMLU := by
            have hmap : (b :: bs).map getD = l1.map getD ++ getD hd :: l2.map getD := by
              rw [hl2.1, List.map_append, List.map_cons]
            rw [<- hmap]
            exact hs
          have hcomp := gammaP_drop_middle L alpha psi (getD hd) (l1.map getD) (l2.map getD) s hseq
          refine Exists.intro (NEList.mk hd l2) (And.intro hl2.2 hcomp)
    . have hnd_tl : Not (b :: bs).Nodup := by
        intro hnod
        exact hnd (List.nodup_cons.mpr (And.intro hmem hnod))
      have hs' := (gammaP_step_iff L alpha psi (getD hd) ((b :: bs).map getD) s).mp hs
      simp only [List.map_cons] at hs'
      cases hs'.2 with | intro r hr =>
        cases hr with | intro t ht =>
          cases exists_shorter_gammaP_of_not_nodup L alpha deltas psi getD bs b t hnd_tl ht.2.2 with
          | intro seq' hseq' =>
            refine Exists.intro (NEList.mk hd seq'.toList) (And.intro ?_ ?_)
            . simp only [NEList.toList, List.length_cons]
              exact Nat.succ_lt_succ hseq'.1
            . simp only [NEList.map, NEList.toList, List.map_cons]
              rw [gammaP_step_iff]
              exact And.intro hs'.1 (Exists.intro r (Exists.intro t
                (And.intro ht.1 (And.intro ht.2.1 hseq'.2))))

/-- Computable enumerator of all non-empty non-repeating sequences (`NRS(pool)`) of length at
most `k` over a list `pool` with decidable equality (Appendix A). -/
def nonEmptySubPerms {T : Type w} [DecidableEq T] : Nat -> List T -> List (NEList T)
  | 0, _ => []
  | k + 1, pool =>
    pool.flatMap (fun x =>
      NEList.mk x [] ::
        (nonEmptySubPerms k (pool.filter (fun y => decide (Ne y x)))).map
          (fun rest => NEList.mk x (rest.head :: rest.tail)))

private theorem length_filter_ne_lt_of_mem {T : Type w} [DecidableEq T] {x : T} :
    forall l : List T, Membership.mem l x ->
      (l.filter (fun y => decide (Ne y x))).length < l.length
  | [], h => False.elim (List.not_mem_nil h)
  | a :: as, h => by
    by_cases hax : a = x
    . subst hax
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    . have has : Membership.mem as x := by
        cases List.mem_cons.mp h with
        | inl hxa => exact False.elim (hax hxa.symm)
        | inr hmem => exact hmem
      have hd : decide (Ne a x) = true := decide_eq_true hax
      simp only [List.filter_cons, hd, ite_true, List.length_cons]
      exact Nat.succ_lt_succ (length_filter_ne_lt_of_mem as has)

private theorem nodup_length_le_of_subset {T : Type w} [DecidableEq T] :
    forall (xs pool : List T), xs.Nodup ->
      (forall z, Membership.mem xs z -> Membership.mem pool z) ->
      xs.length <= pool.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, pool, hnd, hsub => by
    have hx : Membership.mem pool x := hsub x List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : forall z, Membership.mem xs z ->
        Membership.mem (pool.filter (fun y => decide (Ne y x))) z := by
      intro z hz
      refine List.mem_filter.mpr (And.intro (hsub z (List.mem_cons_of_mem x hz)) ?_)
      refine decide_eq_true (fun hzx => ?_)
      rw [hzx] at hz
      exact hnd'.1 hz
    have ih := nodup_length_le_of_subset xs (pool.filter (fun y => decide (Ne y x))) hnd'.2 hsub'
    have hflt := length_filter_ne_lt_of_mem pool hx
    simp only [List.length_cons]
    omega

/-- Completeness of `nonEmptySubPerms`: every non-empty `Nodup` sequence of elements in `pool`
with length `<= k` is produced by `nonEmptySubPerms k pool`. -/
theorem mem_nonEmptySubPerms_of_nodup {T : Type w} [DecidableEq T] :
    forall (k : Nat) (pool : List T) (s : NEList T),
      s.toList.Nodup -> s.length <= k ->
      (forall z, Membership.mem s.toList z -> Membership.mem pool z) ->
      Membership.mem (nonEmptySubPerms k pool) s
  | 0, _, s, _, hlen, _ => by
    simp only [NEList.length] at hlen
    omega
  | k + 1, pool, NEList.mk x [], _, _, hsub => by
    simp only [nonEmptySubPerms, List.mem_flatMap, List.mem_cons]
    exact Exists.intro x (And.intro (hsub x List.mem_cons_self) (Or.inl rfl))
  | k + 1, pool, NEList.mk x (y :: ys), hnd, hlen, hsub => by
    simp only [nonEmptySubPerms, List.mem_flatMap, List.mem_cons, List.mem_map]
    have hx : Membership.mem pool x := hsub x List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hlen' : (NEList.mk y ys).length <= k := by
      simp only [NEList.length, List.length_cons] at hlen |-
      omega
    have hsub' : forall z, Membership.mem (NEList.mk y ys).toList z ->
        Membership.mem (pool.filter (fun w => decide (Ne w x))) z := by
      intro z hz
      refine List.mem_filter.mpr (And.intro (hsub z (List.mem_cons_of_mem x hz)) ?_)
      refine decide_eq_true (fun hzx => ?_)
      rw [hzx] at hz
      exact hnd'.1 hz
    have ih := mem_nonEmptySubPerms_of_nodup k (pool.filter (fun w => decide (Ne w x)))
      (NEList.mk y ys) hnd'.2 hlen' hsub'
    exact Exists.intro x (And.intro hx
      (Or.inr (Exists.intro (NEList.mk y ys) (And.intro ih rfl))))

/-- Soundness of `nonEmptySubPerms`: every emitted sequence is non-empty, `Nodup`, and contained
in `pool`. -/
theorem nodup_of_mem_nonEmptySubPerms {T : Type w} [DecidableEq T] :
    forall (k : Nat) (pool : List T) (s : NEList T),
      Membership.mem (nonEmptySubPerms k pool) s ->
      s.toList.Nodup /\ forall z, Membership.mem s.toList z -> Membership.mem pool z
  | 0, _, _, h => False.elim (List.not_mem_nil h)
  | k + 1, pool, s, h => by
    simp only [nonEmptySubPerms, List.mem_flatMap, List.mem_cons, List.mem_map] at h
    cases h with | intro x hx =>
      cases hx.2 with
      | inl hs =>
        subst hs
        refine And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
          (fun z hz => ?_)
        cases List.mem_cons.mp hz with
        | inl hzx => exact Eq.subst hzx.symm hx.1
        | inr hnil => exact False.elim (List.not_mem_nil hnil)
      | inr hrest =>
        cases hrest with | intro rest hrm =>
          have ih := nodup_of_mem_nonEmptySubPerms k (pool.filter (fun y => decide (Ne y x)))
            rest hrm.1
          have hreq := hrm.2
          subst hreq
          refine And.intro (List.nodup_cons.mpr (And.intro ?_ ih.1)) (fun z hz => ?_)
          . intro hxrest
            have hflt := List.mem_filter.mp (ih.2 x hxrest)
            exact of_decide_eq_true hflt.2 rfl
          . cases List.mem_cons.mp hz with
            | inl hzx => exact Eq.subst hzx.symm hx.1
            | inr hzrest => exact (List.mem_filter.mp (ih.2 z hzrest)).1

/-- Non-repeating sequence list `nrsIndices n` enumerating `NRS(Fin n)`. -/
def nrsIndices (n : Nat) : List (NEList (Fin n)) :=
  nonEmptySubPerms n (List.finRange n)

/-- Every `Nodup` non-empty sequence of `Fin n` appears in `nrsIndices n`. -/
theorem mem_nrsIndices_of_nodup {n : Nat} (s : NEList (Fin n)) (hnd : s.toList.Nodup) :
    Membership.mem (nrsIndices n) s := by
  have hsub : forall z, Membership.mem s.toList z -> Membership.mem (List.finRange n) z :=
    fun z _ => List.mem_finRange z
  have hlen : s.length <= n := by
    have hle := nodup_length_le_of_subset s.toList (List.finRange n) hnd hsub
    simp only [NEList.toList, List.length_cons, List.length_finRange] at hle
    simp only [NEList.length]
    omega
  exact mem_nonEmptySubPerms_of_nodup n (List.finRange n) s hnd hlen hsub

/-- **Lemma A.6 (`NRS(I)` Disjunction Until Elimination):**
For a finite family `deltas : List (PMConjU A)` and `psi : PMConjU A`,
`(bigDisjHMLU deltas) <alpha> psi` is equivalent to the finite disjunction over `i in NRS(I)`
of `Gamma_P^alpha(delta_{i_1}, ..., delta_{i_n}; psi)`. -/
def gammaPDisj {A : Type v} (deltas : List (PMConjU A)) (alpha : Option A)
    (psi : PMConjU A) : List (PMConjU A) :=
  (nrsIndices deltas.length).map (fun seq => gammaP alpha (seq.map deltas.get) psi)

/-- Correctness of **Lemma A.6** (`gammaPDisj`). -/
theorem lemA6_disj_until_elim {X : Type u} {A : Type v} (L : LTSTau X A)
    (deltas : List (PMConjU A)) (alpha : Option A) (psi : PMConjU A) (s : X) :
    HMLU.sat L s (.untilMod (PMConjU.bigDisjHMLU deltas) alpha psi.toHMLU) <->
      HMLU.sat L s (PMConjU.bigDisjHMLU (gammaPDisj deltas alpha psi)) := by
  rw [PMConjU.sat_bigDisjHMLU_iff]
  simp only [gammaPDisj, List.mem_map]
  constructor
  . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
    have hex_seq : exists seq : NEList (Fin deltas.length),
        HMLU.sat L s (gammaP alpha (seq.map deltas.get) psi).toHMLU := by
      have hsub : GuardedTauPath L
          (fun x => exists idx : Fin deltas.length, HMLU.sat L x (deltas.get idx).toHMLU) s s' := by
        refine GuardedTauPath.mono (fun x hx => ?_) hgp
        rw [PMConjU.sat_bigDisjHMLU_iff] at hx
        cases hx with | intro c hc =>
          cases List.mem_iff_get.mp hc.1 with | intro idx hidx =>
            exact Exists.intro idx (by rw [hidx]; exact hc.2)
      clear hgp
      refine RedStar.induction_head
        (R := fun x y => L.tau x y /\
          (exists idx : Fin deltas.length, HMLU.sat L x (deltas.get idx).toHMLU) /\
          (exists idx : Fin deltas.length, HMLU.sat L y (deltas.get idx).toHMLU))
        (P := fun a b =>
          (exists idx : Fin deltas.length, HMLU.sat L a (deltas.get idx).toHMLU) ->
          b = s' ->
          exists seq : NEList (Fin deltas.length),
            HMLU.sat L a (gammaP alpha (seq.map deltas.get) psi).toHMLU)
        (fun a ha hbas => by
          cases ha with | intro idx hidx =>
            refine Exists.intro (NEList.mk idx []) ?_
            rw [NEList.map, gammaP_step_iff]
            have hpn := (PMConjU.sat_iff_pos_neg L a (deltas.get idx)).mp hidx
            exact And.intro hpn.2 (Exists.intro a (Exists.intro s''
              (And.intro (And.intro (RedStar.refl a) (by rw [hbas]; exact hstep))
                (And.intro hpn.1 hs'')))))
        (fun {x y z} hxy _ ih hx hzs => by
          cases hx with | intro idx hidx =>
            cases ih hxy.2.2 hzs with | intro seq hseq =>
              refine Exists.intro (NEList.mk idx seq.toList) ?_
              simp only [NEList.map, NEList.toList, List.map_cons]
              rw [gammaP_step_iff]
              have hpn := (PMConjU.sat_iff_pos_neg L x (deltas.get idx)).mp hidx
              exact And.intro hpn.2 (Exists.intro x (Exists.intro y
                (And.intro (And.intro (RedStar.refl x) (Or.inr hxy.1)) (And.intro hpn.1 hseq)))))
        hsub.2 hsub.1 rfl
    let P : Nat -> Prop := fun k => exists seq : NEList (Fin deltas.length),
      seq.tail.length = k /\ HMLU.sat L s (gammaP alpha (seq.map deltas.get) psi).toHMLU
    cases hex_seq with | intro seq0 hseq0 =>
      cases exists_min_nat (P := P) (Exists.intro seq0.tail.length (Exists.intro seq0 (And.intro rfl hseq0))) with
      | intro m hm =>
        cases hm.1 with | intro seqMin hseqMin =>
          have hnod : seqMin.toList.Nodup := by
            by_cases hnd : seqMin.toList.Nodup
            . exact hnd
            . cases exists_shorter_gammaP_of_not_nodup L alpha deltas psi deltas.get
                  seqMin.tail seqMin.head s hnd hseqMin.2 with | intro seqShort hshort =>
                have hlt : seqShort.tail.length < m := by rw [<- hseqMin.1]; exact hshort.1
                exact False.elim (hm.2 seqShort.tail.length hlt
                  (Exists.intro seqShort (And.intro rfl hshort.2)))
          exact Exists.intro (gammaP alpha (seqMin.map deltas.get) psi)
            (And.intro (Exists.intro seqMin (And.intro (mem_nrsIndices_of_nodup seqMin hnod) rfl))
              hseqMin.2)
  . intro hret
    cases hret with | intro _ hx =>
      cases hx.1 with | intro seq hseq =>
        have hsat : HMLU.sat L s (gammaP alpha (seq.map deltas.get) psi).toHMLU := by
          rw [hseq.2]; exact hx.2
        have hgamma := (lemA4_gammaP_equiv_gammaHMLU L alpha psi (seq.map deltas.get).head
          (seq.map deltas.get).tail s).mp hsat
        let ths : NEList (HMLU A) := NEList.mk (PMConjU.bigDisjHMLU deltas)
          (List.replicate (seq.map deltas.get).tail.length (PMConjU.bigDisjHMLU deltas))
        have hent : NEEntails L (NEList.map PMConjU.toHMLU (seq.map deltas.get)) ths := by
          clear hsat hgamma hx hseq
          cases seq with | mk hd tl =>
            simp only [NEList.map, ths]
            have hmem_ent : forall idx : Fin deltas.length,
                forall x, HMLU.sat L x (deltas.get idx).toHMLU ->
                  HMLU.sat L x (PMConjU.bigDisjHMLU deltas) := fun idx x hx =>
              (PMConjU.sat_bigDisjHMLU_iff L x deltas).mpr
                (Exists.intro (deltas.get idx) (And.intro (List.get_mem _ _) hx))
            induction tl generalizing hd with
            | nil => exact NEEntails.single (hmem_ent hd)
            | cons b bs ih =>
              simp only [List.map_cons, List.length_cons, List.replicate_succ]
              exact NEEntails.cons (hmem_ent hd) (ih b)
        have hmono := lemA2_gammaHMLU_mono L alpha hent s hgamma
        clear hent hsat hgamma hseq
        have hcollapse : forall k x,
            HMLU.sat L x (gammaHMLU alpha (NEList.mk (PMConjU.bigDisjHMLU deltas)
              (List.replicate k (PMConjU.bigDisjHMLU deltas))) psi.toHMLU) ->
            HMLU.sat L x (.untilMod (PMConjU.bigDisjHMLU deltas) alpha psi.toHMLU) := by
          intro k
          induction k with
          | zero => exact fun _ h => by simpa [gammaHMLU] using h
          | succ k ihk =>
            intro x hx
            simp only [List.replicate_succ, gammaHMLU, HMLU.sat] at hx
            cases hx with | intro x' hx' =>
              cases hx' with | intro x'' hx'' =>
                have hx''_until := ihk x'' hx''.2.2
                cases hx''_until with | intro y' hy' =>
                  cases hy' with | intro y'' hy'' =>
                    have hx'x'' : GuardedTauPath L (fun z => HMLU.sat L z (PMConjU.bigDisjHMLU deltas))
                        x' x'' := by
                      cases hx''.2.1 with
                      | inl heq => rw [<- heq]; exact GuardedTauPath.refl hx''.1.endpoints.2
                      | inr htau =>
                        exact GuardedTauPath.head htau hx''.1.endpoints.2 (GuardedTauPath.refl hy''.1.1)
                    exact Exists.intro y' (Exists.intro y''
                      (And.intro (GuardedTauPath.trans (GuardedTauPath.trans hx''.1 hx'x'') hy''.1) hy''.2))
        exact hcollapse (seq.map deltas.get).tail.length s hmono

/-- Computable `HMLU`-to-`DNF(/\+-PHMLU)` normal-form compiler (Theorem 2.14 / A.7). -/
def hmluToDNF {A : Type v} : HMLU A -> List (PMConjU A)
  | .top => [[]]
  | .neg psi =>
    PMConjU.conjDisjU
      ((hmluToDNF psi).map (fun c => [[SignedPHMLU.neg c.posPart], [SignedPHMLU.pos c.negPart]]))
  | .conj phi1 phi2 => PMConjU.distConjU (hmluToDNF phi1) (hmluToDNF phi2)
  | .untilMod delta alpha psi =>
    (hmluToDNF psi).flatMap (fun c => gammaPDisj (hmluToDNF delta) alpha c)

/-- **Theorem 2.14 / Theorem A.7 (`HMLU` Normal-Form Elimination):**
Every `HMLU` formula `phi` is semantically equivalent to the finite disjunction of `/\+-PHMLU`
conjunctions computed by `hmluToDNF phi`. -/
theorem thm2_14_hmlu_to_dnf {X : Type u} {A : Type v} (L : LTSTau X A) :
    forall (phi : HMLU A) (s : X),
      HMLU.sat L s phi <-> HMLU.sat L s (PMConjU.bigDisjHMLU (hmluToDNF phi))
  | .top, s => by
    simp only [hmluToDNF, PMConjU.sat_bigDisjHMLU_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    . intro _; refine Exists.intro [] (And.intro rfl ?_)
      simp [PMConjU.toHMLU, HMLU.bigConj, HMLU.sat]
    . intro _; trivial
  | .neg psi, s => by
    have ih := thm2_14_hmlu_to_dnf L psi s
    simp only [HMLU.sat, hmluToDNF, PMConjU.sat_conjDisjU_iff, List.mem_map]
    rw [ih, PMConjU.sat_bigDisjHMLU_iff]
    constructor
    . intro hnot ds hds
      cases hds with | intro c hc =>
        rw [<- hc.2, PMConjU.sat_bigDisjHMLU_iff]
        have hnc : Not (HMLU.sat L s c.toHMLU) := fun hcs => hnot (Exists.intro c (And.intro hc.1 hcs))
        rw [PMConjU.sat_iff_pos_neg] at hnc
        rcases Classical.em (PHMLU.sat L s c.posPart) with hpos | hnpos
        . refine Exists.intro [SignedPHMLU.pos c.negPart]
            (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) ?_)
          have hneg : PHMLU.sat L s c.negPart := by
            rcases Classical.em (PHMLU.sat L s c.negPart) with hn | hnn
            . exact hn
            . exact False.elim (hnc (And.intro hpos hnn))
          simp only [PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
            SignedPHMLU.toHMLU, and_true]
          exact hneg
        . refine Exists.intro [SignedPHMLU.neg c.posPart] (And.intro List.mem_cons_self ?_)
          simp only [PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
            SignedPHMLU.toHMLU, and_true]
          exact hnpos
    . intro h hc_ex
      cases hc_ex with | intro c hc =>
        have hpair := h [[SignedPHMLU.neg c.posPart], [SignedPHMLU.pos c.negPart]]
          (Exists.intro c (And.intro hc.1 rfl))
        rw [PMConjU.sat_bigDisjHMLU_iff] at hpair
        cases hpair with | intro branch hbr =>
          have hcsat := (PMConjU.sat_iff_pos_neg L s c).mp hc.2
          rcases List.mem_cons.mp hbr.1 with rfl | hbmem2
          . simp only [PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
              SignedPHMLU.toHMLU, and_true] at hbr
            exact hbr.2 hcsat.1
          . rcases List.mem_cons.mp hbmem2 with rfl | hbnil
            . simp only [PMConjU.toHMLU, List.map_cons, List.map_nil, HMLU.bigConj, HMLU.sat,
                SignedPHMLU.toHMLU, and_true] at hbr
              exact hcsat.2 hbr.2
            . exact False.elim (List.not_mem_nil hbnil)
  | .conj phi1 phi2, s => by
    have ih1 := thm2_14_hmlu_to_dnf L phi1 s
    have ih2 := thm2_14_hmlu_to_dnf L phi2 s
    simp only [HMLU.sat, hmluToDNF, PMConjU.sat_distConjU_iff]
    exact and_congr ih1 ih2
  | .untilMod delta alpha psi, s => by
    have hleft : HMLU.sat L s (.untilMod delta alpha psi) <->
        HMLU.sat L s (.untilMod (PMConjU.bigDisjHMLU (hmluToDNF delta)) alpha
          (PMConjU.bigDisjHMLU (hmluToDNF psi))) := by
      constructor
      . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
        exact Exists.intro s' (Exists.intro s''
          (And.intro (GuardedTauPath.mono (fun x hx => (thm2_14_hmlu_to_dnf L delta x).mp hx) hgp)
            (And.intro hstep ((thm2_14_hmlu_to_dnf L psi s'').mp hs''))))
      . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
        exact Exists.intro s' (Exists.intro s''
          (And.intro (GuardedTauPath.mono (fun x hx => (thm2_14_hmlu_to_dnf L delta x).mpr hx) hgp)
            (And.intro hstep ((thm2_14_hmlu_to_dnf L psi s'').mpr hs''))))
    rw [hleft]
    simp only [hmluToDNF, PMConjU.sat_bigDisjHMLU_iff, List.mem_flatMap]
    constructor
    . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
      rw [PMConjU.sat_bigDisjHMLU_iff] at hs''
      cases hs'' with | intro c hc =>
        have hc' : HMLU.sat L s (.untilMod (PMConjU.bigDisjHMLU (hmluToDNF delta)) alpha c.toHMLU) :=
          Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hc.2)))
        have helim := (lemA6_disj_until_elim L (hmluToDNF delta) alpha c s).mp hc'
        rw [PMConjU.sat_bigDisjHMLU_iff] at helim
        cases helim with | intro g hg =>
          exact Exists.intro g (And.intro (Exists.intro c (And.intro hc.1 hg.1)) hg.2)
    . intro (Exists.intro g (And.intro (Exists.intro c (And.intro hc hgc)) hgsat))
      have helim : HMLU.sat L s (PMConjU.bigDisjHMLU (gammaPDisj (hmluToDNF delta) alpha c)) :=
        (PMConjU.sat_bigDisjHMLU_iff L s _).mpr (Exists.intro g (And.intro hgc hgsat))
      have hc' := (lemA6_disj_until_elim L (hmluToDNF delta) alpha c s).mpr helim
      cases hc' with | intro s' hs' =>
        cases hs' with | intro s'' hs'' =>
          refine Exists.intro s' (Exists.intro s''
            (And.intro hs''.1 (And.intro hs''.2.1 ?_)))
          exact (PMConjU.sat_bigDisjHMLU_iff L s'' _).mpr (Exists.intro c (And.intro hc hs''.2.2))

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

mutual
  /-- Computable compiler translating any positive `HMLU` formula directly into an equivalent
  `PHMLU` formula (Theorem 2.14 Part 2 / Corollary 2.15). -/
  def posHMLUToPHMLU {A : Type v} : (phi : HMLU A) -> phi.isPos = true -> PHMLU A
    | .top, _ => .top
    | .neg psi, h => negHMLUToPHMLU psi h
    | .conj phi1 phi2, h =>
      .conj
        (posHMLUToPHMLU phi1 (bool_and_left h))
        (posHMLUToPHMLU phi2 (bool_and_right h))
    | .untilMod delta alpha psi, h =>
      let dP := posHMLUToPHMLU delta h
      PHMLU.bigDisj ((hmluToDNF psi).map (fun c => PHMLU.untilDiff dP alpha c.posPart c.negPart))

  /-- Dual compiler for negated negative `HMLU` formulas (`~ psi` when `psi.isNeg`). -/
  def negHMLUToPHMLU {A : Type v} : (psi : HMLU A) -> psi.isNeg = true -> PHMLU A
    | .top, _ => .bot
    | .neg chi, h => posHMLUToPHMLU chi h
    | .conj psi1 psi2, h =>
      .disj
        (negHMLUToPHMLU psi1 (bool_and_left h))
        (negHMLUToPHMLU psi2 (bool_and_right h))
    | .untilMod _ _ _, h => Bool.noConfusion h
end

private theorem pos_neg_HMLUToPHMLU_sound_aux {X : Type u} {A : Type v} (L : LTSTau X A) :
    forall phi : HMLU A,
      (forall (hpos : phi.isPos = true) (s : X),
        HMLU.sat L s phi <-> PHMLU.sat L s (posHMLUToPHMLU phi hpos)) /\
      (forall (hneg : phi.isNeg = true) (s : X),
        Not (HMLU.sat L s phi) <-> PHMLU.sat L s (negHMLUToPHMLU phi hneg))
  | .top => And.intro (fun _ _ => Iff.rfl) (fun _ _ => by simp [HMLU.sat, negHMLUToPHMLU])
  | .neg psi => by
    have ih := pos_neg_HMLUToPHMLU_sound_aux L psi
    refine And.intro ?_ ?_
    . intro hpos s
      exact ih.2 hpos s
    . intro hneg s
      have h1 := ih.1 hneg s
      simp only [HMLU.sat, negHMLUToPHMLU]
      rcases Classical.em (HMLU.sat L s psi) with hp | hnp
      . exact Iff.intro (fun _ => h1.mp hp) (fun _ hn => hn hp)
      . exact Iff.intro (fun hnn => False.elim (hnn hnp))
          (fun hph => False.elim (hnp (h1.mpr hph)))
  | .conj phi1 phi2 => by
    have ih1 := pos_neg_HMLUToPHMLU_sound_aux L phi1
    have ih2 := pos_neg_HMLUToPHMLU_sound_aux L phi2
    refine And.intro ?_ ?_
    . intro hpos s
      simp only [HMLU.sat, posHMLUToPHMLU, PHMLU.sat_conj]
      exact and_congr (ih1.1 (bool_and_left hpos) s) (ih2.1 (bool_and_right hpos) s)
    . intro hneg s
      simp only [HMLU.sat, negHMLUToPHMLU, PHMLU.sat_disj]
      have ha := ih1.2 (bool_and_left hneg) s
      have hb := ih2.2 (bool_and_right hneg) s
      constructor
      . intro hnot
        rcases Classical.em (HMLU.sat L s phi1) with hp1 | hn1
        . exact Or.inr (hb.mp (fun hp2 => hnot (And.intro hp1 hp2)))
        . exact Or.inl (ha.mp hn1)
      . intro hdisj hconj
        cases hdisj with
        | inl hl => exact ha.mpr hl hconj.1
        | inr hr => exact hb.mpr hr hconj.2
  | .untilMod delta alpha psi => by
    have ihd := pos_neg_HMLUToPHMLU_sound_aux L delta
    refine And.intro ?_ (fun hneg => Bool.noConfusion hneg)
    intro hpos s
    simp only [posHMLUToPHMLU, PHMLU.sat_bigDisj_iff, List.mem_map]
    constructor
    . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
      have hdnf := (thm2_14_hmlu_to_dnf L psi s'').mp hs''
      rw [PMConjU.sat_bigDisjHMLU_iff] at hdnf
      cases hdnf with | intro c hc =>
        have hc' := (PMConjU.sat_iff_pos_neg L s'' c).mp hc.2
        refine Exists.intro (PHMLU.untilDiff (posHMLUToPHMLU delta hpos) alpha c.posPart c.negPart)
          (And.intro (Exists.intro c (And.intro hc.1 rfl)) ?_)
        rw [PHMLU.sat_untilDiff_iff]
        exact Exists.intro s' (Exists.intro s'' (And.intro (And.intro hgp.to_tauStar hstep)
          (And.intro ((ihd.1 hpos s').mp hgp.endpoints.2) hc')))
    . intro (Exists.intro _ (And.intro (Exists.intro c (And.intro hc rfl)) hsat))
      rw [PHMLU.sat_untilDiff_iff] at hsat
      cases hsat with | intro s' hs' =>
        cases hs' with | intro s'' hs'' =>
          have hgp : GuardedTauPath L (fun x => HMLU.sat L x delta) s s' :=
            GuardedTauPath.of_tauStar_backward
              (fun x y hxy hy => (HMLU.lem2_9_tau_transfer L delta).1 hpos x y hxy hy)
              hs''.1.1 ((ihd.1 hpos s').mpr hs''.2.1)
          refine Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hs''.1.2 ?_)))
          refine (thm2_14_hmlu_to_dnf L psi s'').mpr ?_
          rw [PMConjU.sat_bigDisjHMLU_iff]
          exact Exists.intro c (And.intro hc ((PMConjU.sat_iff_pos_neg L s'' c).mpr hs''.2.2))

/-- **Theorem 2.14 (Part 2) / Corollary 2.15:**
Every positive `HMLU` formula is semantically equivalent across all `LTSTau`s and states to
the single `PHMLU` formula `posHMLUToPHMLU phi hpos`. -/
theorem cor2_15_pos_hmlu_equiv_phmlu {X : Type u} {A : Type v} (L : LTSTau X A)
    (phi : HMLU A) (hpos : phi.isPos = true) (s : X) :
    HMLU.sat L s phi <-> PHMLU.sat L s (posHMLUToPHMLU phi hpos) :=
  (pos_neg_HMLUToPHMLU_sound_aux L phi).1 hpos s

/-- **Corollary 2.16:**
Every `HMLU` formula `phi` is equivalent to a left-positive `HMLU` formula (namely
`PMConjU.bigDisjHMLU (hmluToDNF phi)`). -/
theorem cor2_16_hmlu_equiv_leftPos {X : Type u} {A : Type v} (L : LTSTau X A)
    (phi : HMLU A) :
    let lp := PMConjU.bigDisjHMLU (hmluToDNF phi)
    lp.isLeftPos = true /\ forall s : X, HMLU.sat L s phi <-> HMLU.sat L s lp :=
  And.intro (PMConjU.bigDisjHMLU_isLeftPos (hmluToDNF phi)) (thm2_14_hmlu_to_dnf L phi)

/-- **Corollary 2.17:**
For any states `s` and `t` in an arbitrary `LTSTau`, `ThP(s) = ThP(t)` iff `Th(s) = Th(t)`. -/
theorem cor2_17_thP_eq_iff_th_eq {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X) :
    (forall p : PHMLU A, PHMLU.sat L s p <-> PHMLU.sat L t p) <->
      (forall phi : HMLU A, HMLU.sat L s phi <-> HMLU.sat L t phi) := by
  constructor
  . intro hp phi
    have hs := thm2_14_hmlu_to_dnf L phi s
    have ht := thm2_14_hmlu_to_dnf L phi t
    rw [hs, ht, PMConjU.sat_bigDisjHMLU_iff, PMConjU.sat_bigDisjHMLU_iff]
    constructor
    . intro h
      cases h with | intro c hc =>
        refine Exists.intro c (And.intro hc.1 ?_)
        have hcsat := (PMConjU.sat_iff_pos_neg L s c).mp hc.2
        rw [PMConjU.sat_iff_pos_neg]
        exact And.intro ((hp c.posPart).mp hcsat.1) (fun htneg => hcsat.2 ((hp c.negPart).mpr htneg))
    . intro h
      cases h with | intro c hc =>
        refine Exists.intro c (And.intro hc.1 ?_)
        have hcsat := (PMConjU.sat_iff_pos_neg L t c).mp hc.2
        rw [PMConjU.sat_iff_pos_neg]
        exact And.intro ((hp c.posPart).mpr hcsat.1) (fun hsneg => hcsat.2 ((hp c.negPart).mp hsneg))
  . intro h p
    exact h p.toHMLU

end PNP.Geuvers25
