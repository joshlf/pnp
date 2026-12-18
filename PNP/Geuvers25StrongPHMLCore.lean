/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Huet80AbstractRewritingCore
import PNP.Kildall73SemilatticeCFGCore

/-!
# Strong Hennessy-Milner Logic, Positive HML, and Directed Apartness (Geuvers & Golov 2025, Sec. 1)

Pure Core Lean 4 formalization (`0` external libraries) of Section 1 of Herman Geuvers and Komi
Golov, *"Positive Hennessy-Milner Logic for Branching Bisimulation"* (*Logical Methods in Computer
Science*, Vol. 21, Issue 4, pp. 14:1-14:24, 2025, `doi:10.46298/lmcs-21(4:14)2025`,
`arXiv:2210.07380v6`), anchored on `PNP.Huet80AbstractRewritingCore` and
`PNP.Kildall73SemilatticeCFGCore`.

## Main Components

1. **Labelled Transition Systems, Image-Finiteness, and HML (`Section 1`):**
   - `PredFinite` (list-covered predicate finiteness), `LTS`, `LTS.ImageFinite` (Def. 1.1),
     Hennessy-Milner Logic `HML` (Def. 1.2) and satisfaction `HML.sat` (Def. 1.3), and
     `prop1_6_hml_th_subset_eq` (Prop. 1.6: theory inclusion collapses to equality under negation).
2. **Positive HML, Signed Conjunctive Normal Form, and Example 1.9 (`Section 2`):**
   - `PHML` (Def. 1.7), embedding `PHML.toHML`, signed formulas `SignedPHML` and conjunctions
     `PMConj` (Notation 1.8) with positive/negative decomposition `PMConj.posPart` /
     `PMConj.negPart`, computable normal-form compiler `hmlToDNF` with `thm1_10_hml_to_dnf`
     (Thm. 1.10), `cor1_11_thP_eq_iff_th_eq` (Cor. 1.11), and concrete 3-state `ex19LTS`
     (Example 1.9) witnessing strict `ThP` inclusions.
3. **Strong Bisimulation, Directed Strong Bisimulation, and Apartness (`Section 3`):**
   - `IsStrongBisim` / `StrongBisim` (Def. 1.4), `IsDirStrongBisim` / `DirStrongBisim` (Def. 1.12),
     `thm1_13_strongBisim_iff_dir` (Thm. 1.13), `IsDirStrongApart` (Def. 1.15), inductive
     `DirStrongApart`, and `lem1_16_dirStrongApart_iff_imp` / `lem1_16_dirStrongApart_iff_not_bisim`
     (Lem. 1.16).
4. **Directed Strong Hennessy-Milner Theorems (`Section 4`):**
   - `thm1_17_dirStrongApart_iff_phml_distinguishing` (Thm. 1.17),
     `thm1_14_dirStrongBisim_iff_thP_subset` (Thm. 1.14), `thm1_5_hm85_strongBisim_iff_th_eq`
     (Thm. 1.5), and minimal-depth distinguishing formula existence via `exists_min_nat`.
-/

set_option autoImplicit false

namespace PNP.Geuvers25

open PNP.Huet80AbstractRewritingCore
open PNP.Kildall73SemilatticeCFGCore

universe u v

/-! ## Section 1: Labelled Transition Systems, Finiteness, and HML -/

/-- A predicate `P : alpha -> Prop` is finite if all satisfying elements appear in some finite
list `l : List alpha`. -/
def PredFinite {alpha : Type u} (P : alpha -> Prop) : Prop :=
  exists l : List alpha, forall x : alpha, P x -> Membership.mem l x

/-- The empty predicate is finite. -/
theorem PredFinite.false {alpha : Type u} : PredFinite (fun _ : alpha => False) :=
  Exists.intro [] (fun _ h => False.elim h)

/-- Any singleton predicate is finite. -/
theorem PredFinite.singleton {alpha : Type u} (a : alpha) :
    PredFinite (fun x : alpha => x = a) :=
  Exists.intro [a] (fun _ h => by subst h; exact List.mem_cons_self)

/-- Downward closure of predicate finiteness under implication. -/
theorem PredFinite.subset {alpha : Type u} {P Q : alpha -> Prop}
    (hsub : forall x, Q x -> P x) (hP : PredFinite P) : PredFinite Q := by
  cases hP with | intro l hl =>
    exact Exists.intro l (fun x hx => hl x (hsub x hx))

/-- Union of two finite predicates is finite. -/
theorem PredFinite.or {alpha : Type u} {P Q : alpha -> Prop}
    (hP : PredFinite P) (hQ : PredFinite Q) : PredFinite (fun x => P x \/ Q x) := by
  cases hP with | intro lp hlp =>
    cases hQ with | intro lq hlq =>
      refine Exists.intro (lp ++ lq) (fun x hx => List.mem_append.mpr ?_)
      cases hx with
      | inl hp => exact Or.inl (hlp x hp)
      | inr hq => exact Or.inr (hlq x hq)

/-- List-indexed union of finite predicates is finite. -/
theorem PredFinite.exists_mem_list {alpha : Type u} {beta : Type v}
    (ks : List alpha) (R : alpha -> beta -> Prop)
    (hR : forall a, Membership.mem ks a -> PredFinite (R a)) :
    PredFinite (fun b => exists a, Membership.mem ks a /\ R a b) := by
  induction ks with
  | nil =>
    refine Exists.intro [] (fun b hb => ?_)
    cases hb with | intro a ha => exact False.elim (List.not_mem_nil ha.1)
  | cons a rest ih =>
    have haFin : PredFinite (R a) := hR a List.mem_cons_self
    have hrestFin : PredFinite (fun b => exists x, Membership.mem rest x /\ R x b) :=
      ih (fun x hx => hR x (List.mem_cons_of_mem a hx))
    cases haFin with | intro la hla =>
      cases hrestFin with | intro lr hlr =>
        refine Exists.intro (la ++ lr) (fun b hb => List.mem_append.mpr ?_)
        cases hb with | intro x hx =>
          rcases List.mem_cons.mp hx.1 with rfl | hxrest
          . exact Or.inl (hla b hx.2)
          . exact Or.inr (hlr b (Exists.intro x (And.intro hxrest hx.2)))

/-- Pair-indexed finiteness over a finite list of first components. -/
theorem PredFinite.pair_of_list {alpha : Type u} {beta : Type v}
    (ks : List alpha) (R : alpha -> beta -> Prop)
    (hR : forall a, Membership.mem ks a -> PredFinite (R a)) :
    PredFinite (fun p : Prod alpha beta => Membership.mem ks p.1 /\ R p.1 p.2) := by
  induction ks with
  | nil =>
    refine Exists.intro [] (fun p hp => ?_)
    exact False.elim (List.not_mem_nil hp.1)
  | cons a rest ih =>
    have haFin : PredFinite (R a) := hR a List.mem_cons_self
    have hrestFin := ih (fun x hx => hR x (List.mem_cons_of_mem a hx))
    cases haFin with | intro la hla =>
      cases hrestFin with | intro lr hlr =>
        refine Exists.intro (la.map (fun b => Prod.mk a b) ++ lr) (fun p hp => List.mem_append.mpr ?_)
        rcases List.mem_cons.mp hp.1 with hpa | hprest
        . refine Or.inl (List.mem_map.mpr (Exists.intro p.2 (And.intro (hla p.2 ?_) ?_)))
          . rw [<- hpa]; exact hp.2
          . cases p; exact Prod.ext hpa.symm rfl
        . exact Or.inr (hlr p (And.intro hprest hp.2))

/-- **Definition 1.1 (Labelled Transition System):**
An LTS `(X, A, ->)` consists of a state space `X`, an action alphabet `A`, and for each action
`a : A` a binary step relation `step a : ARS X`. -/
structure LTS (X : Type u) (A : Type v) where
  -- One-step transition relation `s ->_a t` for each action `a : A`.
  step : A -> ARS X

namespace LTS

/-- **Definition 1.1 (Image-Finite LTS):**
An LTS is image-finite if for every state `s` and action `a`, `{t | s ->_a t}` is finite. -/
def ImageFinite {X : Type u} {A : Type v} (L : LTS X A) : Prop :=
  forall (s : X) (a : A), PredFinite (L.step a s)

end LTS

/-- **Definition 1.2 (Hennessy-Milner Logic, HML):**
Formulas built inductively from `top`, negation `neg`, conjunction `conj`, and diamond
modality `dia a phi`. -/
inductive HML (A : Type v) : Type v where
  -- Verum (`top`).
  | top : HML A
  -- Boolean negation (`~ phi`).
  | neg : HML A -> HML A
  -- Conjunction (`phi1 /\ phi2`).
  | conj : HML A -> HML A -> HML A
  -- Diamond modality (`<a> phi`).
  | dia : A -> HML A -> HML A
  deriving DecidableEq

namespace HML

/-- Falsum shorthand `bot := ~ top`. -/
def bot {A : Type v} : HML A :=
  HML.neg HML.top

/-- Disjunction shorthand `phi1 \/ phi2 := ~ (~ phi1 /\ ~ phi2)`. -/
def disj {A : Type v} (phi1 phi2 : HML A) : HML A :=
  HML.neg (HML.conj (HML.neg phi1) (HML.neg phi2))

/-- Syntactic modal depth of an `HML` formula. -/
def depth {A : Type v} : HML A -> Nat
  | .top => 0
  | .neg phi => phi.depth
  | .conj phi1 phi2 => max phi1.depth phi2.depth
  | .dia _ phi => phi.depth + 1

/-- **Definition 1.3 (`HML` Satisfaction Relation `s |= phi`):**
Evaluates an `HML` formula at state `s` of an LTS `L`. -/
def sat {X : Type u} {A : Type v} (L : LTS X A) : X -> HML A -> Prop
  | _, .top => True
  | s, .neg phi => Not (sat L s phi)
  | s, .conj phi1 phi2 => sat L s phi1 /\ sat L s phi2
  | s, .dia a phi => exists s', L.step a s s' /\ sat L s' phi

/-- Simplification of falsum satisfaction. -/
@[simp] theorem sat_bot {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    sat L s HML.bot <-> False := by
  simp [HML.bot, sat]

/-- Simplification of disjunction satisfaction. -/
@[simp] theorem sat_disj {X : Type u} {A : Type v} (L : LTS X A) (s : X) (phi1 phi2 : HML A) :
    sat L s (HML.disj phi1 phi2) <-> sat L s phi1 \/ sat L s phi2 := by
  simp only [HML.disj, sat]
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

/-- Finite conjunction of a list of `HML` formulas. -/
def bigConj {A : Type v} : List (HML A) -> HML A
  | [] => .top
  | p :: ps => .conj p (bigConj ps)

/-- Finite disjunction of a list of `HML` formulas. -/
def bigDisj {A : Type v} : List (HML A) -> HML A
  | [] => HML.bot
  | p :: ps => HML.disj p (bigDisj ps)

/-- Satisfaction of `bigConj` holds iff every member of the list is satisfied. -/
theorem sat_bigConj_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    forall ps : List (HML A), sat L s (bigConj ps) <-> forall p, Membership.mem ps p -> sat L s p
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

/-- Satisfaction of `bigDisj` holds iff some member of the list is satisfied. -/
theorem sat_bigDisj_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    forall ps : List (HML A), sat L s (bigDisj ps) <-> exists p, Membership.mem ps p /\ sat L s p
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

/-- **Definition 1.3 (`HML` Theory `Th(s)`):**
The predicate of all `HML` formulas satisfied by state `s`. -/
def Th {X : Type u} {A : Type v} (L : LTS X A) (s : X) : HML A -> Prop :=
  fun phi => sat L s phi

/-- Semantic equivalence of two `HML` formulas across all LTSs and states. -/
def Equiv {A : Type v} (phi psi : HML A) : Prop :=
  forall {X : Type u} (L : LTS X A) (s : X), sat L s phi <-> sat L s psi

end HML

/-- **Proposition 1.6:**
For full `HML`, theory inclusion `Th(s) <= Th(t)` collapses to theory equality `Th(s) = Th(t)`
because of unrestricted negation. -/
theorem prop1_6_hml_th_subset_eq {X : Type u} {A : Type v} (L : LTS X A) {s t : X}
    (hsub : forall phi : HML A, L.step = L.step -> HML.sat L s phi -> HML.sat L t phi) :
    forall phi : HML A, HML.sat L s phi <-> HML.sat L t phi := by
  intro phi
  constructor
  . exact fun hs => hsub phi rfl hs
  . intro ht
    rcases Classical.em (HML.sat L s phi) with hs | hns
    . exact hs
    . have hnt : HML.sat L t (.neg phi) := hsub (.neg phi) rfl hns
      exact False.elim (hnt ht)

/-- Direct form of **Proposition 1.6** in terms of `HML.Th`. -/
theorem prop1_6_th_inclusion_eq {X : Type u} {A : Type v} (L : LTS X A) {s t : X}
    (hsub : forall phi : HML A, HML.Th L s phi -> HML.Th L t phi) :
    forall phi : HML A, HML.Th L s phi <-> HML.Th L t phi :=
  fun phi => prop1_6_hml_th_subset_eq L (fun p _ hp => hsub p hp) phi

/-! ## Section 2: Positive HML (`PHML`), Normal Form (Thm. 1.10), and Example 1.9 -/

/-- **Definition 1.7 (Positive Hennessy-Milner Logic, PHML):**
Negation is permitted strictly under a diamond modality in the form `<a>(phi1 /\ ~ phi2)`. -/
inductive PHML (A : Type v) : Type v where
  -- Verum (`top`).
  | top : PHML A
  -- Falsum (`bot`).
  | bot : PHML A
  -- Positive conjunction (`phi1 /\ phi2`).
  | conj : PHML A -> PHML A -> PHML A
  -- Positive disjunction (`phi1 \/ phi2`).
  | disj : PHML A -> PHML A -> PHML A
  -- Modality with positive and negative targets (`<a>(phi1 /\ ~ phi2)`).
  | diaDiff : A -> PHML A -> PHML A -> PHML A
  deriving DecidableEq

namespace PHML

/-- Embedding of `PHML` formulas into `HML` (Definition 1.7). -/
def toHML {A : Type v} : PHML A -> HML A
  | .top => .top
  | .bot => HML.bot
  | .conj p1 p2 => .conj p1.toHML p2.toHML
  | .disj p1 p2 => HML.disj p1.toHML p2.toHML
  | .diaDiff a p1 p2 => .dia a (.conj p1.toHML (.neg p2.toHML))

/-- Syntactic modal depth of a `PHML` formula. -/
def depth {A : Type v} : PHML A -> Nat
  | .top => 0
  | .bot => 0
  | .conj p1 p2 => max p1.depth p2.depth
  | .disj p1 p2 => max p1.depth p2.depth
  | .diaDiff _ p1 p2 => max p1.depth p2.depth + 1

/-- Satisfaction of a `PHML` formula via its embedding into `HML`. -/
def sat {X : Type u} {A : Type v} (L : LTS X A) (s : X) (p : PHML A) : Prop :=
  HML.sat L s p.toHML

/-- `PHML` theory `ThP(s)` (Definition 1.7). -/
def ThP {X : Type u} {A : Type v} (L : LTS X A) (s : X) : PHML A -> Prop :=
  fun p => sat L s p

/-- Shorthand `<a> p := <a>(p /\ ~ bot)` inside `PHML`. -/
def dia {A : Type v} (a : A) (p : PHML A) : PHML A :=
  .diaDiff a p .bot

/-- Simplification of `top` in `PHML`. -/
@[simp] theorem sat_top {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    sat L s .top <-> True := Iff.rfl

/-- Simplification of `bot` in `PHML`. -/
@[simp] theorem sat_bot {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    sat L s .bot <-> False := HML.sat_bot L s

/-- Simplification of `conj` in `PHML`. -/
@[simp] theorem sat_conj {X : Type u} {A : Type v} (L : LTS X A) (s : X) (p1 p2 : PHML A) :
    sat L s (.conj p1 p2) <-> sat L s p1 /\ sat L s p2 := Iff.rfl

/-- Simplification of `disj` in `PHML`. -/
@[simp] theorem sat_disj {X : Type u} {A : Type v} (L : LTS X A) (s : X) (p1 p2 : PHML A) :
    sat L s (.disj p1 p2) <-> sat L s p1 \/ sat L s p2 :=
  HML.sat_disj L s p1.toHML p2.toHML

/-- Simplification of `diaDiff` in `PHML`. -/
@[simp] theorem sat_diaDiff {X : Type u} {A : Type v} (L : LTS X A) (s : X)
    (a : A) (p1 p2 : PHML A) :
    sat L s (.diaDiff a p1 p2) <->
      exists s', L.step a s s' /\ sat L s' p1 /\ Not (sat L s' p2) := Iff.rfl

/-- Simplification of positive diamond shorthand `dia a p`. -/
@[simp] theorem sat_dia {X : Type u} {A : Type v} (L : LTS X A) (s : X) (a : A) (p : PHML A) :
    sat L s (PHML.dia a p) <-> exists s', L.step a s s' /\ sat L s' p := by
  simp [PHML.dia]

/-- Finite conjunction of a list of `PHML` formulas. -/
def bigConj {A : Type v} : List (PHML A) -> PHML A
  | [] => .top
  | p :: ps => .conj p (bigConj ps)

/-- Finite disjunction of a list of `PHML` formulas. -/
def bigDisj {A : Type v} : List (PHML A) -> PHML A
  | [] => .bot
  | p :: ps => .disj p (bigDisj ps)

/-- Satisfaction of `PHML.bigConj` holds iff every member is satisfied. -/
theorem sat_bigConj_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    forall ps : List (PHML A), sat L s (bigConj ps) <-> forall p, Membership.mem ps p -> sat L s p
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

/-- Satisfaction of `PHML.bigDisj` holds iff some member is satisfied. -/
theorem sat_bigDisj_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    forall ps : List (PHML A), sat L s (bigDisj ps) <-> exists p, Membership.mem ps p /\ sat L s p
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

end PHML

/-- **Notation 1.8 (`+-PHML`):**
A `PHML` formula or its negation. -/
inductive SignedPHML (A : Type v) : Type v where
  -- Positive occurrence of a `PHML` formula.
  | pos : PHML A -> SignedPHML A
  -- Negated occurrence of a `PHML` formula.
  | neg : PHML A -> SignedPHML A
  deriving DecidableEq

namespace SignedPHML

/-- Translation of a signed `PHML` formula into `HML`. -/
def toHML {A : Type v} : SignedPHML A -> HML A
  | .pos p => p.toHML
  | .neg p => .neg p.toHML

end SignedPHML

/-- **Notation 1.8 (`/\ +-PHML`):**
A finite conjunction of `+-PHML` formulas, represented as a `List (SignedPHML A)`. -/
abbrev PMConj (A : Type v) : Type v := List (SignedPHML A)

namespace PMConj

/-- Positive segment `phi+` of a `PMConj` (conjunction of positive conjuncts). -/
def posPart {A : Type v} : PMConj A -> PHML A
  | [] => .top
  | .pos p :: xs => .conj p (posPart xs)
  | .neg _ :: xs => posPart xs

/-- Negative segment `phi-` of a `PMConj` (disjunction of negated conjuncts). -/
def negPart {A : Type v} : PMConj A -> PHML A
  | [] => .bot
  | .pos _ :: xs => negPart xs
  | .neg p :: xs => .disj p (negPart xs)

/-- `HML` formula corresponding to a `PMConj` (conjunction of its signed conjuncts). -/
def toHML {A : Type v} (xs : PMConj A) : HML A :=
  HML.bigConj (xs.map SignedPHML.toHML)

/-- Disjunction of a list of `PMConj` formulas in `HML`. -/
def bigDisjHML {A : Type v} (ds : List (PMConj A)) : HML A :=
  HML.bigDisj (ds.map PMConj.toHML)

/-- **Notation 1.8 Decomposition:**
Every `PMConj` `phi` is equivalent to `phi+ /\ ~ phi-`. -/
theorem sat_iff_pos_neg {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    forall xs : PMConj A,
      HML.sat L s xs.toHML <-> PHML.sat L s xs.posPart /\ Not (PHML.sat L s xs.negPart)
  | [] => by simp [toHML, posPart, negPart, HML.bigConj, HML.sat]
  | .pos p :: xs => by
    have ih := sat_iff_pos_neg L s xs
    simp only [toHML, List.map_cons, HML.bigConj, HML.sat, SignedPHML.toHML,
      posPart, negPart, PHML.sat_conj]
    constructor
    . intro h
      have hpn := ih.mp h.2
      exact And.intro (And.intro h.1 hpn.1) hpn.2
    . intro h
      exact And.intro h.1.1 (ih.mpr (And.intro h.1.2 h.2))
  | .neg p :: xs => by
    have ih := sat_iff_pos_neg L s xs
    simp only [toHML, List.map_cons, HML.bigConj, HML.sat, SignedPHML.toHML,
      posPart, negPart, PHML.sat_disj]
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

/-- Appending two `PMConj` lists corresponds to conjunction in `HML`. -/
theorem sat_append_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X)
    (c1 c2 : PMConj A) :
    HML.sat L s (c1 ++ c2).toHML <-> HML.sat L s c1.toHML /\ HML.sat L s c2.toHML := by
  simp only [toHML, List.map_append, HML.sat_bigConj_iff, List.mem_append]
  constructor
  . intro h
    exact And.intro (fun q hq => h q (Or.inl hq)) (fun q hq => h q (Or.inr hq))
  . intro h q hq
    cases hq with
    | inl hq1 => exact h.1 q hq1
    | inr hq2 => exact h.2 q hq2

/-- Satisfaction of a `PMConj` disjunction holds iff some disjunct is satisfied. -/
theorem sat_bigDisjHML_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X)
    (ds : List (PMConj A)) :
    HML.sat L s (bigDisjHML ds) <-> exists c, Membership.mem ds c /\ HML.sat L s c.toHML := by
  simp only [bigDisjHML, HML.sat_bigDisj_iff, List.mem_map]
  constructor
  . intro h
    cases h with | intro x hx =>
      cases hx.1 with | intro c hc =>
        exact Exists.intro c (And.intro hc.1 (Eq.subst hc.2.symm hx.2))
  . intro h
    cases h with | intro c hc =>
      exact Exists.intro c.toHML (And.intro (Exists.intro c (And.intro hc.1 rfl)) hc.2)

/-- Distributing binary conjunction over two `PMConj` disjunctions. -/
def distConj {A : Type v} (ds1 ds2 : List (PMConj A)) : List (PMConj A) :=
  ds1.flatMap (fun c1 => ds2.map (fun c2 => c1 ++ c2))

/-- Correctness of `distConj`: corresponds to conjunction of the two disjunctions. -/
theorem sat_distConj_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X)
    (ds1 ds2 : List (PMConj A)) :
    HML.sat L s (bigDisjHML (distConj ds1 ds2)) <->
      HML.sat L s (bigDisjHML ds1) /\ HML.sat L s (bigDisjHML ds2) := by
  simp only [sat_bigDisjHML_iff, distConj, List.mem_flatMap, List.mem_map]
  constructor
  . intro h
    cases h with | intro c hc =>
      cases hc.1 with | intro c1 hc1 =>
        cases hc1.2 with | intro c2 hc2 =>
          have h12 : HML.sat L s c1.toHML /\ HML.sat L s c2.toHML := by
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

/-- Distributing conjunction across a list of `PMConj` disjunctions. -/
def conjDisj {A : Type v} : List (List (PMConj A)) -> List (PMConj A)
  | [] => [[]]
  | d :: ds => distConj d (conjDisj ds)

/-- Correctness of `conjDisj`: satisfied iff every component disjunction is satisfied. -/
theorem sat_conjDisj_iff {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    forall dss : List (List (PMConj A)),
      HML.sat L s (bigDisjHML (conjDisj dss)) <->
        forall ds, Membership.mem dss ds -> HML.sat L s (bigDisjHML ds)
  | [] => by
    simp only [conjDisj, sat_bigDisjHML_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    . intro _ ds hds; nomatch hds
    . intro _
      refine Exists.intro [] (And.intro rfl ?_)
      simp [toHML, HML.bigConj, HML.sat]
  | d :: ds => by
    simp only [conjDisj, sat_distConj_iff, sat_conjDisj_iff L s ds, List.mem_cons]
    constructor
    . intro h q hq
      cases hq with
      | inl hqd => exact by subst hqd; exact h.1
      | inr hqds => exact h.2 q hqds
    . intro h
      exact And.intro (h d (Or.inl rfl)) (fun q hq => h q (Or.inr hq))

end PMConj

/-- Computable normal-form compiler translating any `HML` formula into a finite disjunction of
`PMConj` (`/\ +-PHML`) formulas (Theorem 1.10). -/
def hmlToDNF {A : Type v} : HML A -> List (PMConj A)
  | .top => [[]]
  | .neg psi =>
    PMConj.conjDisj
      ((hmlToDNF psi).map (fun c => [[SignedPHML.neg c.posPart], [SignedPHML.pos c.negPart]]))
  | .conj phi1 phi2 => PMConj.distConj (hmlToDNF phi1) (hmlToDNF phi2)
  | .dia a psi => (hmlToDNF psi).map (fun c => [SignedPHML.pos (.diaDiff a c.posPart c.negPart)])

/-- **Theorem 1.10:**
Every `HML` formula `phi` is semantically equivalent across all LTSs and states to the
disjunction of `/\ +-PHML` formulas computed by `hmlToDNF phi`. -/
theorem thm1_10_hml_to_dnf {X : Type u} {A : Type v} (L : LTS X A) :
    forall (phi : HML A) (s : X),
      HML.sat L s phi <-> HML.sat L s (PMConj.bigDisjHML (hmlToDNF phi))
  | .top, s => by
    simp only [hmlToDNF, PMConj.sat_bigDisjHML_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    . intro _; refine Exists.intro [] (And.intro rfl ?_); simp [PMConj.toHML, HML.bigConj, HML.sat]
    . intro _; trivial
  | .neg psi, s => by
    have ih := thm1_10_hml_to_dnf L psi s
    simp only [HML.sat, hmlToDNF, PMConj.sat_conjDisj_iff, List.mem_map]
    rw [ih, PMConj.sat_bigDisjHML_iff]
    constructor
    . intro hnot ds hds
      cases hds with | intro c hc =>
        rw [<- hc.2, PMConj.sat_bigDisjHML_iff]
        have hnc : Not (HML.sat L s c.toHML) := fun hcs => hnot (Exists.intro c (And.intro hc.1 hcs))
        rw [PMConj.sat_iff_pos_neg] at hnc
        rcases Classical.em (PHML.sat L s c.posPart) with hpos | hnpos
        . refine Exists.intro [SignedPHML.pos c.negPart]
            (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) ?_)
          have hneg : PHML.sat L s c.negPart := by
            rcases Classical.em (PHML.sat L s c.negPart) with hn | hnn
            . exact hn
            . exact False.elim (hnc (And.intro hpos hnn))
          simp only [PMConj.toHML, List.map_cons, List.map_nil, HML.bigConj, HML.sat,
            SignedPHML.toHML, and_true]
          exact hneg
        . refine Exists.intro [SignedPHML.neg c.posPart] (And.intro List.mem_cons_self ?_)
          simp only [PMConj.toHML, List.map_cons, List.map_nil, HML.bigConj, HML.sat,
            SignedPHML.toHML, and_true]
          exact hnpos
    . intro h hc_ex
      cases hc_ex with | intro c hc =>
        have hpair := h [[SignedPHML.neg c.posPart], [SignedPHML.pos c.negPart]]
          (Exists.intro c (And.intro hc.1 rfl))
        rw [PMConj.sat_bigDisjHML_iff] at hpair
        cases hpair with | intro branch hbr =>
          have hcsat := (PMConj.sat_iff_pos_neg L s c).mp hc.2
          rcases List.mem_cons.mp hbr.1 with rfl | hbmem2
          . simp only [PMConj.toHML, List.map_cons, List.map_nil, HML.bigConj, HML.sat,
              SignedPHML.toHML, and_true] at hbr
            exact hbr.2 hcsat.1
          . rcases List.mem_cons.mp hbmem2 with rfl | hbnil
            . simp only [PMConj.toHML, List.map_cons, List.map_nil, HML.bigConj, HML.sat,
                SignedPHML.toHML, and_true] at hbr
              exact hcsat.2 hbr.2
            . exact False.elim (List.not_mem_nil hbnil)
  | .conj phi1 phi2, s => by
    have ih1 := thm1_10_hml_to_dnf L phi1 s
    have ih2 := thm1_10_hml_to_dnf L phi2 s
    simp only [HML.sat, hmlToDNF, PMConj.sat_distConj_iff]
    exact and_congr ih1 ih2
  | .dia a psi, s => by
    simp only [HML.sat, hmlToDNF, PMConj.sat_bigDisjHML_iff, List.mem_map]
    constructor
    . intro hs
      cases hs with | intro s' hs' =>
        have ih := (thm1_10_hml_to_dnf L psi s').mp hs'.2
        rw [PMConj.sat_bigDisjHML_iff] at ih
        cases ih with | intro c hc =>
          have hcsat := (PMConj.sat_iff_pos_neg L s' c).mp hc.2
          refine Exists.intro [SignedPHML.pos (.diaDiff a c.posPart c.negPart)]
            (And.intro (Exists.intro c (And.intro hc.1 rfl)) ?_)
          simp only [PMConj.toHML, List.map_cons, List.map_nil, HML.bigConj, HML.sat,
            SignedPHML.toHML, PHML.toHML, and_true]
          exact Exists.intro s' (And.intro hs'.1 hcsat)
    . intro h
      cases h with | intro x hx =>
        cases hx.1 with | intro c hc =>
          have hsat := hx.2
          rw [<- hc.2] at hsat
          simp only [PMConj.toHML, List.map_cons, List.map_nil, HML.bigConj, HML.sat,
            SignedPHML.toHML, PHML.toHML, and_true] at hsat
          cases hsat with | intro s' hs' =>
            refine Exists.intro s' (And.intro hs'.1 ((thm1_10_hml_to_dnf L psi s').mpr ?_))
            rw [PMConj.sat_bigDisjHML_iff]
            exact Exists.intro c (And.intro hc.1 ((PMConj.sat_iff_pos_neg L s' c).mpr hs'.2))

/-- **Corollary 1.11:**
Two states satisfy the same `HML` formulas iff they satisfy the same `PHML` formulas. -/
theorem cor1_11_thP_eq_iff_th_eq {X : Type u} {A : Type v} (L : LTS X A) (s t : X) :
    (forall phi : HML A, HML.sat L s phi <-> HML.sat L t phi) <->
      (forall p : PHML A, PHML.sat L s p <-> PHML.sat L t p) := by
  constructor
  . intro h p
    exact h p.toHML
  . intro hp phi
    have hs := thm1_10_hml_to_dnf L phi s
    have ht := thm1_10_hml_to_dnf L phi t
    rw [hs, ht, PMConj.sat_bigDisjHML_iff, PMConj.sat_bigDisjHML_iff]
    constructor
    . intro h
      cases h with | intro c hc =>
        refine Exists.intro c (And.intro hc.1 ?_)
        have hcsat := (PMConj.sat_iff_pos_neg L s c).mp hc.2
        rw [PMConj.sat_iff_pos_neg]
        exact And.intro ((hp c.posPart).mp hcsat.1) (fun htneg => hcsat.2 ((hp c.negPart).mpr htneg))
    . intro h
      cases h with | intro c hc =>
        refine Exists.intro c (And.intro hc.1 ?_)
        have hcsat := (PMConj.sat_iff_pos_neg L t c).mp hc.2
        rw [PMConj.sat_iff_pos_neg]
        exact And.intro ((hp c.posPart).mpr hcsat.1) (fun hsneg => hcsat.2 ((hp c.negPart).mp hsneg))

/-! ### Example 1.9: Strict Positive Theory Inclusion -/

/-- Three-state carrier `{s, t, r}` for Example 1.9. -/
inductive Ex19State : Type where
  -- Top state `s`.
  | s : Ex19State
  -- Middle state `t`.
  | t : Ex19State
  -- Dead-end target state `r`.
  | r : Ex19State
  deriving DecidableEq

/-- Transition system of Example 1.9 (`s ->_a t`, `t ->_a r`, `s ->_a r`). -/
def ex19LTS : LTS Ex19State Unit where
  step _ x y :=
    (x = .s /\ y = .t) \/ (x = .t /\ y = .r) \/ (x = .s /\ y = .r)

/-- Verification of Example 1.9 distinguishing formulas (`<a><a>top`, `<a>~<a>top`, `<a>top`,
`<a>bot`) and strict theory inclusions `ThP(r) < ThP(t) < ThP(s)`. -/
theorem ex19_witness_separations :
    PHML.sat ex19LTS .s (PHML.dia () (PHML.dia () .top)) /\
    Not (PHML.sat ex19LTS .t (PHML.dia () (PHML.dia () .top))) /\
    Not (PHML.sat ex19LTS .r (PHML.dia () (PHML.dia () .top))) /\
    PHML.sat ex19LTS .s (.diaDiff () .top (PHML.dia () .top)) /\
    PHML.sat ex19LTS .t (.diaDiff () .top (PHML.dia () .top)) /\
    Not (PHML.sat ex19LTS .r (.diaDiff () .top (PHML.dia () .top))) /\
    PHML.sat ex19LTS .s (PHML.dia () .top) /\
    PHML.sat ex19LTS .t (PHML.dia () .top) /\
    Not (PHML.sat ex19LTS .r (PHML.dia () .top)) /\
    (forall x : Ex19State, Not (PHML.sat ex19LTS x (PHML.dia () .bot))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  . exact Exists.intro Ex19State.t (And.intro (Or.inl (And.intro rfl rfl))
      (And.intro (Exists.intro Ex19State.r (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
        (And.intro trivial (fun h => (PHML.sat_bot _ _).mp h))))
        (fun h => (PHML.sat_bot _ _).mp h)))
  . intro (Exists.intro x (And.intro hx (And.intro (Exists.intro y (And.intro hy _)) _)))
    cases hx with
    | inl h => cases h.1
    | inr hx2 =>
      cases hx2 with
      | inl h =>
        cases h.2
        cases hy with
        | inl h1 => cases h1.1
        | inr hy2 => cases hy2 with | inl h2 => cases h2.1 | inr h3 => cases h3.1
      | inr h => cases h.1
  . intro (Exists.intro x (And.intro hx _))
    cases hx with
    | inl h => cases h.1
    | inr hx2 => cases hx2 with | inl h => cases h.1 | inr h => cases h.1
  . refine Exists.intro Ex19State.r (And.intro (Or.inr (Or.inr (And.intro rfl rfl)))
      (And.intro trivial ?_))
    intro (Exists.intro y (And.intro hy _))
    cases hy with
    | inl h => cases h.1
    | inr hy2 => cases hy2 with | inl h => cases h.1 | inr h => cases h.1
  . refine Exists.intro Ex19State.r (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
      (And.intro trivial ?_))
    intro (Exists.intro y (And.intro hy _))
    cases hy with
    | inl h => cases h.1
    | inr hy2 => cases hy2 with | inl h => cases h.1 | inr h => cases h.1
  . intro (Exists.intro x (And.intro hx _))
    cases hx with
    | inl h => cases h.1
    | inr hx2 => cases hx2 with | inl h => cases h.1 | inr h => cases h.1
  . exact Exists.intro Ex19State.t (And.intro (Or.inl (And.intro rfl rfl))
      (And.intro trivial (fun h => (PHML.sat_bot _ _).mp h)))
  . exact Exists.intro Ex19State.r (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
      (And.intro trivial (fun h => (PHML.sat_bot _ _).mp h)))
  . intro (Exists.intro x (And.intro hx _))
    cases hx with
    | inl h => cases h.1
    | inr hx2 => cases hx2 with | inl h => cases h.1 | inr h => cases h.1
  . intro x (Exists.intro y (And.intro _ (And.intro hbot _)))
    exact (PHML.sat_bot _ _).mp hbot

/-! ## Section 3: Strong Bisimulation, Directed Bisimulation, and Apartness -/

/-- **Definition 1.4 (Strong Bisimulation):**
A symmetric relation `R` such that whenever `R s t` and `s ->_a s'`, there exists `t'` with
`t ->_a t'` and `R s' t'`. -/
def IsStrongBisim {X : Type u} {A : Type v} (L : LTS X A) (R : X -> X -> Prop) : Prop :=
  (forall s t, R s t -> R t s) /\
  forall s t s' a, R s t -> L.step a s s' -> exists t', L.step a t t' /\ R s' t'

/-- Strong bisimilarity `s <->_s t`: existence of a strong bisimulation relating `s` and `t`. -/
def StrongBisim {X : Type u} {A : Type v} (L : LTS X A) (s t : X) : Prop :=
  exists R : X -> X -> Prop, IsStrongBisim L R /\ R s t

/-- Strong bisimilarity is reflexive. -/
theorem strongBisim_refl {X : Type u} {A : Type v} (L : LTS X A) (s : X) :
    StrongBisim L s s :=
  Exists.intro Eq (And.intro (And.intro (fun _ _ h => h.symm)
    (fun _ _ s' _ h hs => by subst h; exact Exists.intro s' (And.intro hs rfl))) rfl)

/-- Strong bisimilarity is symmetric. -/
theorem strongBisim_symm {X : Type u} {A : Type v} {L : LTS X A} {s t : X}
    (h : StrongBisim L s t) : StrongBisim L t s := by
  cases h with | intro R hR =>
    exact Exists.intro R (And.intro hR.1 (hR.1.1 s t hR.2))

/-- Strong bisimilarity is transitive. -/
theorem strongBisim_trans {X : Type u} {A : Type v} {L : LTS X A} {s t u : X}
    (h1 : StrongBisim L s t) (h2 : StrongBisim L t u) : StrongBisim L s u := by
  cases h1 with | intro R1 hR1 =>
    cases h2 with | intro R2 hR2 =>
      refine Exists.intro (fun x z => exists y, (R1 x y /\ R2 y z) \/ (R2 x y /\ R1 y z))
        (And.intro (And.intro ?_ ?_) (Exists.intro t (Or.inl (And.intro hR1.2 hR2.2))))
      . intro x z (Exists.intro y h)
        cases h with
        | inl hxy => exact Exists.intro y (Or.inr (And.intro (hR2.1.1 y z hxy.2) (hR1.1.1 x y hxy.1)))
        | inr hxy => exact Exists.intro y (Or.inl (And.intro (hR1.1.1 y z hxy.2) (hR2.1.1 x y hxy.1)))
      . intro x z x' a (Exists.intro y h) hstep
        cases h with
        | inl hxy =>
          cases hR1.1.2 x y x' a hxy.1 hstep with | intro y' hy' =>
            cases hR2.1.2 y z y' a hxy.2 hy'.1 with | intro z' hz' =>
              exact Exists.intro z' (And.intro hz'.1
                (Exists.intro y' (Or.inl (And.intro hy'.2 hz'.2))))
        | inr hxy =>
          cases hR2.1.2 x y x' a hxy.1 hstep with | intro y' hy' =>
            cases hR1.1.2 y z y' a hxy.2 hy'.1 with | intro z' hz' =>
              exact Exists.intro z' (And.intro hz'.1
                (Exists.intro y' (Or.inr (And.intro hy'.2 hz'.2))))

/-- **Definition 1.12 (Directed Strong Bisimulation):**
A relation `R` such that whenever `R s t` and `s ->_a s'`, there exists `t'` with `t ->_a t'`,
`R s' t'`, and `R t' s'`. -/
def IsDirStrongBisim {X : Type u} {A : Type v} (L : LTS X A) (R : X -> X -> Prop) : Prop :=
  forall s t s' a, R s t -> L.step a s s' -> exists t', L.step a t t' /\ R s' t' /\ R t' s'

/-- Directed strong bisimilarity `s ->_ds t` (Definition 1.12). -/
def DirStrongBisim {X : Type u} {A : Type v} (L : LTS X A) (s t : X) : Prop :=
  exists R : X -> X -> Prop, IsDirStrongBisim L R /\ R s t

/-- **Theorem 1.13:**
Two states are strongly bisimilar iff they are directed strongly bisimilar in both directions. -/
theorem thm1_13_strongBisim_iff_dir {X : Type u} {A : Type v} (L : LTS X A) (s t : X) :
    StrongBisim L s t <-> DirStrongBisim L s t /\ DirStrongBisim L t s := by
  constructor
  . intro (Exists.intro R (And.intro (And.intro hsym hstep) hst))
    have hdir : IsDirStrongBisim L R := by
      intro x y x' a hxy hx
      cases hstep x y x' a hxy hx with | intro y' hy' =>
        exact Exists.intro y' (And.intro hy'.1 (And.intro hy'.2 (hsym _ _ hy'.2)))
    exact And.intro (Exists.intro R (And.intro hdir hst))
      (Exists.intro R (And.intro hdir (hsym _ _ hst)))
  . intro (And.intro hst hts)
    refine Exists.intro (fun x y => DirStrongBisim L x y /\ DirStrongBisim L y x)
      (And.intro (And.intro ?_ ?_) (And.intro hst hts))
    . exact fun _ _ (And.intro h1 h2) => And.intro h2 h1
    . intro x y x' a (And.intro (Exists.intro R (And.intro hR hxy)) _) hx
      cases hR x y x' a hxy hx with | intro y' hy' =>
        exact Exists.intro y' (And.intro hy'.1
          (And.intro (Exists.intro R (And.intro hR hy'.2.1))
            (Exists.intro R (And.intro hR hy'.2.2))))

/-- **Definition 1.15 (Directed Strong Apartness Relation):**
A relation `Q` closed under the directed strong apartness derivation rule `IN_ds`. -/
def IsDirStrongApart {X : Type u} {A : Type v} (L : LTS X A) (Q : X -> X -> Prop) : Prop :=
  forall s t s' a, L.step a s s' -> (forall t', L.step a t t' -> Q s' t' \/ Q t' s') -> Q s t

/-- Impredicative directed strong apartness `Q s t` for all directed strong apartness
relations `Q` (Definition 1.15). -/
def DirStrongApartImp {X : Type u} {A : Type v} (L : LTS X A) (s t : X) : Prop :=
  forall Q : X -> X -> Prop, IsDirStrongApart L Q -> Q s t

mutual
  /-- Inductive directed strong apartness `s #>_ds t` generated by rule `IN_ds` (Lemma 1.16). -/
  inductive DirStrongApart {X : Type u} {A : Type v} (L : LTS X A) : X -> X -> Prop where
    -- Rule `IN_ds`: a step `s ->_a s'` unmatched by any `a`-step from `t`.
    | stepRaw {s t s' : X} {a : A} :
        L.step a s s' ->
        (forall t', L.step a t t' -> SymStrongApartPair L s' t') ->
        DirStrongApart L s t

  /-- Symmetric pair disjunction `x #>_ds y \/ y #>_ds x` for `DirStrongApart`. -/
  inductive SymStrongApartPair {X : Type u} {A : Type v} (L : LTS X A) : X -> X -> Prop where
    -- Forward apartness `x #>_ds y`.
    | inl {x y : X} : DirStrongApart L x y -> SymStrongApartPair L x y
    -- Backward apartness `y #>_ds x`.
    | inr {x y : X} : DirStrongApart L y x -> SymStrongApartPair L x y
end

/-- Disjunction constructor for `DirStrongApart` matching rule `IN_ds` directly. -/
theorem DirStrongApart.step {X : Type u} {A : Type v} {L : LTS X A}
    {s t s' : X} {a : A} (hs : L.step a s s')
    (hbr : forall t', L.step a t t' -> DirStrongApart L s' t' \/ DirStrongApart L t' s') :
    DirStrongApart L s t :=
  DirStrongApart.stepRaw hs (fun t' ht' => match hbr t' ht' with
    | Or.inl h => SymStrongApartPair.inl h
    | Or.inr h => SymStrongApartPair.inr h)

/-- Equivalence between `SymStrongApartPair L x y` and `DirStrongApart L x y \/ DirStrongApart L y x`. -/
theorem symStrongApartPair_iff_or {X : Type u} {A : Type v} {L : LTS X A} {x y : X} :
    SymStrongApartPair L x y <-> DirStrongApart L x y \/ DirStrongApart L y x := by
  constructor
  . intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr h2
  . intro h
    cases h with
    | inl h1 => exact SymStrongApartPair.inl h1
    | inr h2 => exact SymStrongApartPair.inr h2

/-- Mutual induction principle for `DirStrongApart` using `Or` hypotheses. -/
theorem DirStrongApart.recOr {X : Type u} {A : Type v} {L : LTS X A}
    {motive : X -> X -> Prop}
    (hstep : forall {s t s' : X} {a : A}, L.step a s s' ->
      (forall t', L.step a t t' ->
        (DirStrongApart L s' t' /\ motive s' t') \/
        (DirStrongApart L t' s' /\ motive t' s')) ->
      motive s t)
    {s t : X} (h : DirStrongApart L s t) : motive s t := by
  have hmut :
      (forall x y, DirStrongApart L x y -> motive x y) /\
      (forall x y, SymStrongApartPair L x y ->
        (DirStrongApart L x y /\ motive x y) \/ (DirStrongApart L y x /\ motive y x)) := by
    refine And.intro ?_ ?_
    . intro x y hx
      induction hx using DirStrongApart.rec (motive_2 := fun a b _ =>
        (DirStrongApart L a b /\ motive a b) \/ (DirStrongApart L b a /\ motive b a)) with
      | stepRaw hs _ ih => exact hstep hs ih
      | inl ha iha => exact Or.inl (And.intro ha iha)
      | inr hb ihb => exact Or.inr (And.intro hb ihb)
    . intro x y hxy
      cases hxy with
      | inl ha =>
        refine Or.inl (And.intro ha ?_)
        induction ha using DirStrongApart.rec (motive_2 := fun a b _ =>
          (DirStrongApart L a b /\ motive a b) \/ (DirStrongApart L b a /\ motive b a)) with
        | stepRaw hs _ ih => exact hstep hs ih
        | inl h1 ih1 => exact Or.inl (And.intro h1 ih1)
        | inr h2 ih2 => exact Or.inr (And.intro h2 ih2)
      | inr hb =>
        refine Or.inr (And.intro hb ?_)
        induction hb using DirStrongApart.rec (motive_2 := fun a b _ =>
          (DirStrongApart L a b /\ motive a b) \/ (DirStrongApart L b a /\ motive b a)) with
        | stepRaw hs _ ih => exact hstep hs ih
        | inl h1 ih1 => exact Or.inl (And.intro h1 ih1)
        | inr h2 ih2 => exact Or.inr (And.intro h2 ih2)
  exact hmut.1 s t h

/-- **Lemma 1.16 (Part 1):**
Inductive `DirStrongApart L s t` coincides with impredicative `DirStrongApartImp L s t`. -/
theorem lem1_16_dirStrongApart_iff_imp {X : Type u} {A : Type v} (L : LTS X A) (s t : X) :
    DirStrongApart L s t <-> DirStrongApartImp L s t := by
  constructor
  . intro h Q hQ
    refine DirStrongApart.recOr (motive := Q) (fun hs ih => ?_) h
    exact hQ _ _ _ _ hs (fun t' ht' => match ih t' ht' with
      | Or.inl h1 => Or.inl h1.2
      | Or.inr h2 => Or.inr h2.2)
  . intro himp
    exact himp (DirStrongApart L) (fun _ _ _ _ hs hbr => DirStrongApart.step hs hbr)

/-- **Lemma 1.16 (Part 2):**
Directed strong apartness is the exact complement of directed strong bisimilarity. -/
theorem lem1_16_dirStrongApart_iff_not_bisim {X : Type u} {A : Type v} (L : LTS X A) (s t : X) :
    DirStrongApart L s t <-> Not (DirStrongBisim L s t) := by
  constructor
  . intro hap (Exists.intro R (And.intro hR hst))
    refine DirStrongApart.recOr (motive := fun x y => Not (R x y)) (fun hs ih hxy => ?_) hap hst
    cases hR _ _ _ _ hxy hs with | intro t' ht' =>
      cases ih t' ht'.1 with
      | inl h1 => exact h1.2 ht'.2.1
      | inr h2 => exact h2.2 ht'.2.2
  . intro hnb
    rcases Classical.em (DirStrongApart L s t) with hap | hnap
    . exact hap
    . refine False.elim (hnb (Exists.intro (fun x y => Not (DirStrongApart L x y))
        (And.intro ?_ hnap)))
      intro x y x' a hxy hx
      rcases Classical.em (exists t', L.step a y t' /\
          Not (DirStrongApart L x' t') /\ Not (DirStrongApart L t' x')) with
        hex | hno
      . exact hex
      . refine False.elim (hxy (DirStrongApart.step hx (fun t' ht' => ?_)))
        rcases Classical.em (DirStrongApart L x' t') with h1 | h1
        . exact Or.inl h1
        . rcases Classical.em (DirStrongApart L t' x') with h2 | h2
          . exact Or.inr h2
          . exact False.elim (hno (Exists.intro t' (And.intro ht' (And.intro h1 h2))))

/-- Example 1.9 states also satisfy the exact directed strong bisimilarity chain
`r ->_ds t ->_ds s`, while `s #>_ds t` and `t #>_ds r`. -/
theorem ex19_dirStrong_relations :
    DirStrongBisim ex19LTS .r .t /\
    DirStrongBisim ex19LTS .t .s /\
    DirStrongApart ex19LTS .s .t /\
    DirStrongApart ex19LTS .t .r := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . refine Exists.intro (fun x y => (x = .r /\ y = .t) \/ (x = .r /\ y = .r) \/ (x = .t /\ y = .t))
      (And.intro ?_ (Or.inl (And.intro rfl rfl)))
    intro x y x' _ hxy hx
    cases hxy with
    | inl hxy1 =>
      cases hxy1.1; cases hxy1.2
      cases hx with
      | inl h => cases h.1
      | inr hx2 => cases hx2 with | inl h => cases h.1 | inr h => cases h.1
    | inr hxy2 =>
      cases hxy2 with
      | inl h1 =>
        cases h1.1; cases h1.2
        cases hx with
        | inl h => cases h.1
        | inr hx2 => cases hx2 with | inl h => cases h.1 | inr h => cases h.1
      | inr h2 =>
        cases h2.1; cases h2.2
        cases hx with
        | inl h => cases h.1
        | inr hx2 =>
          cases hx2 with
          | inl h =>
            cases h.2
            exact Exists.intro .r (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
              (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
                (Or.inr (Or.inl (And.intro rfl rfl)))))
          | inr h => cases h.1
  . refine Exists.intro (fun x y => (x = .t /\ y = .s) \/ (x = .r /\ y = .r) \/ (x = .t /\ y = .t))
      (And.intro ?_ (Or.inl (And.intro rfl rfl)))
    intro x y x' _ hxy hx
    cases hxy with
    | inl hxy1 =>
      cases hxy1.1; cases hxy1.2
      cases hx with
      | inl h => cases h.1
      | inr hx2 =>
        cases hx2 with
        | inl h =>
          cases h.2
          exact Exists.intro .r (And.intro (Or.inr (Or.inr (And.intro rfl rfl)))
            (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
              (Or.inr (Or.inl (And.intro rfl rfl)))))
        | inr h => cases h.1
    | inr hxy2 =>
      cases hxy2 with
      | inl h1 =>
        cases h1.1; cases h1.2
        cases hx with
        | inl h => cases h.1
        | inr hx2 => cases hx2 with | inl h => cases h.1 | inr h => cases h.1
      | inr h2 =>
        cases h2.1; cases h2.2
        cases hx with
        | inl h => cases h.1
        | inr hx2 =>
          cases hx2 with
          | inl h =>
            cases h.2
            exact Exists.intro .r (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
              (And.intro (Or.inr (Or.inl (And.intro rfl rfl)))
                (Or.inr (Or.inl (And.intro rfl rfl)))))
          | inr h => cases h.1
  . refine DirStrongApart.step (s' := Ex19State.t) (a := ()) (Or.inl (And.intro rfl rfl))
      (fun t' ht' => ?_)
    cases ht' with
    | inl h => cases h.1
    | inr ht2 =>
      cases ht2 with
      | inl h =>
        cases h.2
        refine Or.inl (DirStrongApart.step (s' := Ex19State.r) (a := ())
          (Or.inr (Or.inl (And.intro rfl rfl))) (fun u hu => ?_))
        cases hu with
        | inl h1 => cases h1.1
        | inr hu2 => cases hu2 with | inl h2 => cases h2.1 | inr h3 => cases h3.1
      | inr h => cases h.1
  . refine DirStrongApart.step (s' := Ex19State.r) (a := ())
      (Or.inr (Or.inl (And.intro rfl rfl))) (fun u hu => ?_)
    cases hu with
    | inl h => cases h.1
    | inr hu2 => cases hu2 with | inl h => cases h.1 | inr h => cases h.1

/-! ## Section 4: Directed Strong Hennessy-Milner Theorems (Thms. 1.14, 1.17, 1.5) -/

private theorem phml_collect_strong_branches {X : Type u} {A : Type v} (L : LTS X A)
    (s' : X) (a : A) (t : X) :
    forall ts : List X,
      (forall t', Membership.mem ts t' -> L.step a t t' ->
        (exists p, PHML.sat L s' p /\ Not (PHML.sat L t' p)) \/
        (exists q, PHML.sat L t' q /\ Not (PHML.sat L s' q))) ->
      exists phiPos phiNeg : PHML A,
        PHML.sat L s' phiPos /\ Not (PHML.sat L s' phiNeg) /\
        forall t', Membership.mem ts t' -> L.step a t t' ->
          Not (PHML.sat L t' phiPos) \/ PHML.sat L t' phiNeg
  | [], _ => Exists.intro .top (Exists.intro .bot (And.intro trivial
      (And.intro (fun h => (PHML.sat_bot L s').mp h) (fun _ h => False.elim (List.not_mem_nil h)))))
  | u :: rest, h => by
    cases phml_collect_strong_branches L s' a t rest
        (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) with | intro pR hpR =>
      cases hpR with | intro nR hnR =>
        rcases Classical.em (L.step a t u) with hstep | hnstep
        . cases h u List.mem_cons_self hstep with
          | inl hp =>
            cases hp with | intro p hsp =>
              refine Exists.intro (.conj p pR) (Exists.intro nR
                (And.intro (And.intro hsp.1 hnR.1) (And.intro hnR.2.1 ?_)))
              intro t' ht' hst'
              rcases List.mem_cons.mp ht' with rfl | ht'rest
              . exact Or.inl (fun hcon => hsp.2 hcon.1)
              . cases hnR.2.2 t' ht'rest hst' with
                | inl hp' => exact Or.inl (fun hcon => hp' hcon.2)
                | inr hn' => exact Or.inr hn'
          | inr hq =>
            cases hq with | intro q hqu =>
              refine Exists.intro pR (Exists.intro (.disj q nR)
                (And.intro hnR.1 (And.intro (fun hdisj => ?_) ?_)))
              . cases (PHML.sat_disj L s' q nR).mp hdisj with
                | inl hsq' => exact hqu.2 hsq'
                | inr hsn' => exact hnR.2.1 hsn'
              . intro t' ht' hst'
                rcases List.mem_cons.mp ht' with rfl | ht'rest
                . exact Or.inr ((PHML.sat_disj L t' q nR).mpr (Or.inl hqu.1))
                . cases hnR.2.2 t' ht'rest hst' with
                  | inl hp' => exact Or.inl hp'
                  | inr hn' => exact Or.inr ((PHML.sat_disj L t' q nR).mpr (Or.inr hn'))
        . refine Exists.intro pR (Exists.intro nR (And.intro hnR.1 (And.intro hnR.2.1 ?_)))
          intro t' ht' hst'
          rcases List.mem_cons.mp ht' with rfl | ht'rest
          . exact False.elim (hnstep hst')
          . exact hnR.2.2 t' ht'rest hst'

/-- **Theorem 1.17:**
In an image-finite LTS, `s #>_ds t` iff there exists a positive distinguishing `PHML` formula
`phi in ThP(s) - ThP(t)`. -/
theorem thm1_17_dirStrongApart_iff_phml_distinguishing {X : Type u} {A : Type v}
    (L : LTS X A) (hfin : L.ImageFinite) (s t : X) :
    DirStrongApart L s t <-> exists phi : PHML A, PHML.sat L s phi /\ Not (PHML.sat L t phi) := by
  constructor
  . intro hap
    refine DirStrongApart.recOr (motive := fun s t =>
      exists phi : PHML A, PHML.sat L s phi /\ Not (PHML.sat L t phi)) ?_ hap
    intro s t s' a hs ih
    cases hfin t a with | intro ts hts =>
      cases phml_collect_strong_branches L s' a t ts (fun t' _ ht' => (ih t' ht').elim
          (fun h => Or.inl h.2) (fun h => Or.inr h.2)) with | intro phiPos hrest1 =>
        cases hrest1 with | intro phiNeg hrest2 =>
          refine Exists.intro (.diaDiff a phiPos phiNeg)
            (And.intro (Exists.intro s' (And.intro hs (And.intro hrest2.1 hrest2.2.1))) ?_)
          intro (Exists.intro t' (And.intro ht' (And.intro htp htn)))
          cases hrest2.2.2 t' (hts t' ht') ht' with
          | inl hbad => exact hbad htp
          | inr hbad => exact htn hbad
  . intro (Exists.intro phi (And.intro hs hnt))
    induction phi generalizing s t with
    | top => exact False.elim (hnt trivial)
    | bot => exact False.elim ((PHML.sat_bot L s).mp hs)
    | conj p1 p2 ih1 ih2 =>
      rcases Classical.em (PHML.sat L t p1) with ht1 | hnt1
      . exact ih2 s t hs.2 (fun ht2 => hnt (And.intro ht1 ht2))
      . exact ih1 s t hs.1 hnt1
    | disj p1 p2 ih1 ih2 =>
      cases (PHML.sat_disj L s p1 p2).mp hs with
      | inl hs1 => exact ih1 s t hs1 (fun ht1 => hnt ((PHML.sat_disj L t p1 p2).mpr (Or.inl ht1)))
      | inr hs2 => exact ih2 s t hs2 (fun ht2 => hnt ((PHML.sat_disj L t p1 p2).mpr (Or.inr ht2)))
    | diaDiff a p1 p2 ih1 ih2 =>
      cases hs with | intro s' hs' =>
        refine DirStrongApart.step hs'.1 (fun t' ht' => ?_)
        rcases Classical.em (PHML.sat L t' p1) with ht'1 | hnt'1
        . have ht'2 : PHML.sat L t' p2 := by
            rcases Classical.em (PHML.sat L t' p2) with h2 | hn2
            . exact h2
            . exact False.elim (hnt (Exists.intro t' (And.intro ht' (And.intro ht'1 hn2))))
          exact Or.inr (ih2 t' s' ht'2 hs'.2.2)
        . exact Or.inl (ih1 s' t' hs'.2.1 hnt'1)

/-- **Theorem 1.14 (Directed Strong Hennessy-Milner Theorem):**
In an image-finite LTS, `s ->_ds t` iff `ThP(s) <= ThP(t)`. -/
theorem thm1_14_dirStrongBisim_iff_thP_subset {X : Type u} {A : Type v}
    (L : LTS X A) (hfin : L.ImageFinite) (s t : X) :
    DirStrongBisim L s t <-> forall phi : PHML A, PHML.sat L s phi -> PHML.sat L t phi := by
  constructor
  . intro hdir phi hs
    rcases Classical.em (PHML.sat L t phi) with ht | hnt
    . exact ht
    . have hap : DirStrongApart L s t :=
        (thm1_17_dirStrongApart_iff_phml_distinguishing L hfin s t).mpr
          (Exists.intro phi (And.intro hs hnt))
      exact False.elim ((lem1_16_dirStrongApart_iff_not_bisim L s t).mp hap hdir)
  . intro hsub
    rcases Classical.em (DirStrongBisim L s t) with hdir | hndir
    . exact hdir
    . have hap : DirStrongApart L s t :=
        (lem1_16_dirStrongApart_iff_not_bisim L s t).mpr hndir
      cases (thm1_17_dirStrongApart_iff_phml_distinguishing L hfin s t).mp hap with
      | intro phi hphi => exact False.elim (hphi.2 (hsub phi hphi.1))

/-- **Theorem 1.5 (Hennessy-Milner Theorem via Directed Strong Bisimulation):**
In an image-finite LTS, two states are strongly bisimilar iff they satisfy the same `HML`
formulas, proved directly from Theorems 1.13, 1.14, and Corollary 1.11. -/
theorem thm1_5_hm85_strongBisim_iff_th_eq {X : Type u} {A : Type v}
    (L : LTS X A) (hfin : L.ImageFinite) (s t : X) :
    StrongBisim L s t <-> forall phi : HML A, HML.sat L s phi <-> HML.sat L t phi := by
  rw [thm1_13_strongBisim_iff_dir L s t, cor1_11_thP_eq_iff_th_eq L s t]
  rw [thm1_14_dirStrongBisim_iff_thP_subset L hfin s t,
      thm1_14_dirStrongBisim_iff_thP_subset L hfin t s]
  constructor
  . intro (And.intro h1 h2) p; exact Iff.intro (h1 p) (h2 p)
  . intro h; exact And.intro (fun p hp => (h p).mp hp) (fun p hp => (h p).mpr hp)

/-- Minimal-depth distinguishing `PHML` formula existence (via `exists_min_nat`): whenever
`s #>_ds t` in an image-finite LTS, there is a `PHML` distinguishing formula of strictly minimal
modal depth. -/
theorem exists_min_depth_phml_distinguishing {X : Type u} {A : Type v}
    (L : LTS X A) (hfin : L.ImageFinite) {s t : X} (hap : DirStrongApart L s t) :
    exists d : Nat,
      (exists phi : PHML A, phi.depth = d /\ PHML.sat L s phi /\ Not (PHML.sat L t phi)) /\
      (forall d' : Nat, d' < d -> forall psi : PHML A, psi.depth = d' ->
        Not (PHML.sat L s psi /\ Not (PHML.sat L t psi))) := by
  cases (thm1_17_dirStrongApart_iff_phml_distinguishing L hfin s t).mp hap with
  | intro phi0 hphi0 =>
    let P : Nat -> Prop := fun d =>
      exists phi : PHML A, phi.depth = d /\ PHML.sat L s phi /\ Not (PHML.sat L t phi)
    cases exists_min_nat (P := P) (Exists.intro phi0.depth (Exists.intro phi0
        (And.intro rfl (And.intro hphi0.1 hphi0.2)))) with | intro m hm =>
      refine Exists.intro m (And.intro hm.1 ?_)
      intro d' hd' psi hdep hsat
      exact hm.2 d' hd' (Exists.intro psi (And.intro hdep (And.intro hsat.1 hsat.2)))

end PNP.Geuvers25
