/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Gmeiner17DCTRSAndUnravelingCore

/-!
# Hirokawa, Middeldorp, and Moser (2015) Module 1: Position Orders, TRSs, and Quasi-Commutation

This module builds the foundational zero-Mathlib infrastructure for Nao Hirokawa, Aart Middeldorp,
and Georg Moser, *"Leftmost Outermost Revisited"*, *RTA 2015*, LIPIcs Vol. 36, pp. 209-222
(`doi:10.4230/LIPIcs.RTA.2015.209`), anchored onto `PNP.Huet80AbstractRewritingCore` and
`PNP.Gmeiner17DCTRSAndUnravelingCore`.

## Main Components

1. **1-Indexed / 0-Indexed Position Bijection and Orders `<l`, `<lo` (Definition 1):**
   - Exact bijection between 1-indexed paper coordinates (`Pos1`) and 0-indexed `Gmeiner17.Pos`,
     inductive definitions of `<l` and `<lo` on both representations, decidable Boolean checkers,
     and strict total order proofs for `<lo` (`irrefl`, `trans`, `trichotomy`).
2. **Valid Positions, Below Relation (`Def 17`), Left-Normality (`Def 3`), and Lemma 18:**
   - Finite position enumeration `Term.positions`, variable and function position predicates,
     `Pos.Below` (Definition 17), `IsLeftNormal` (Definition 3), and `lemma18_below_of_ltLO`.
3. **TRSs, Parallel Rewriting (`Def 4`), Overlaps (`Def 9`), and Weak Orthogonality:**
   - Rules and well-formed TRSs, one-step `StepAt`/`Step`, parallel rewriting `ParStepAt`/`ParStep`
     with splitting, substitution, and redex lemmas, `Overlaps` (Definition 9), and
     `IsWeaklyOrthogonal` (plus MGU critical-pair equivalence).
4. **Abstract Quasi-Commutation Framework (Lemmas 5-7 and Theorem 8):**
   - Relation composition, union, relative rewriting `RelStep`, quasi-commutation,
     element-wise termination `TerminatingAt`, deterministic normalizing strategies (`Lemma 7`),
     and hyper-normalization via quasi-commutation (`Lemmas 5-6` and `Theorem 8`).
-/

set_option autoImplicit false

namespace PNP.HirokawaMiddeldorp15

open PNP.Huet80AbstractRewritingCore
open PNP.Gmeiner17

/-! ## Section 1: 1-Indexed / 0-Indexed Position Bijection and Orders `<l`, `<lo` -/

/-- A positive (`>= 1`) 1-indexed child coordinate as used in paper Definition 1. -/
abbrev Pos1Elem : Type := { k : Nat // 1 <= k }

/-- A 1-indexed term position as used in paper Definition 1. -/
abbrev Pos1 : Type := List Pos1Elem

/-- Converts a 0-indexed `Gmeiner17.Pos` into a 1-indexed `Pos1` by adding `1` to each coordinate. -/
def pos0ToPos1 (p : Pos) : Pos1 :=
  p.map (fun k => Subtype.mk (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))

/-- Converts a 1-indexed `Pos1` into a 0-indexed `Gmeiner17.Pos` by subtracting `1` from each coordinate. -/
def pos1ToPos0 (p : Pos1) : Pos :=
  p.map (fun k => k.1 - 1)

/-- Round-tripping `pos0ToPos1` then `pos1ToPos0` recovers the original 0-indexed position. -/
theorem pos1ToPos0_pos0ToPos1 (p : Pos) : pos1ToPos0 (pos0ToPos1 p) = p := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [pos0ToPos1, pos1ToPos0, List.map_cons, Nat.add_sub_cancel]
    exact congrArg (a :: .) ih

/-- Round-tripping `pos1ToPos0` then `pos0ToPos1` recovers the original 1-indexed position. -/
theorem pos0ToPos1_pos1ToPos0 (p : Pos1) : pos0ToPos1 (pos1ToPos0 p) = p := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [pos1ToPos0, pos0ToPos1, List.map_cons]
    have ha : Subtype.mk ((a.1 - 1) + 1) (Nat.succ_le_succ (Nat.zero_le (a.1 - 1))) = a := by
      apply Subtype.ext
      exact Nat.sub_add_cancel a.2
    rw [ha]
    exact congrArg (a :: .) ih

/-- `pos0ToPos1` is injective. -/
theorem pos0ToPos1_inj {p q : Pos} (h : pos0ToPos1 p = pos0ToPos1 q) : p = q := by
  rw [<- pos1ToPos0_pos0ToPos1 p, <- pos1ToPos0_pos0ToPos1 q, h]

/-- `pos1ToPos0` is injective. -/
theorem pos1ToPos0_inj {p q : Pos1} (h : pos1ToPos0 p = pos1ToPos0 q) : p = q := by
  rw [<- pos0ToPos1_pos1ToPos0 p, <- pos0ToPos1_pos1ToPos0 q, h]

/-- `pos0ToPos1` commutes with list concatenation. -/
theorem pos0ToPos1_append (p q : Pos) : pos0ToPos1 (p ++ q) = pos0ToPos1 p ++ pos0ToPos1 q :=
  List.map_append

/-- `pos1ToPos0` commutes with list concatenation. -/
theorem pos1ToPos0_append (p q : Pos1) : pos1ToPos0 (p ++ q) = pos1ToPos0 p ++ pos1ToPos0 q :=
  List.map_append

/-- Left-of relation `<l` on 1-indexed positions (Definition 1). -/
inductive Pos1.LtLeft : Pos1 -> Pos1 -> Prop where
  | head_lt {i j : Pos1Elem} (p q : Pos1) : i.1 < j.1 -> Pos1.LtLeft (i :: p) (j :: q)
  | cons_eq (i : Pos1Elem) {p q : Pos1} : Pos1.LtLeft p q -> Pos1.LtLeft (i :: p) (i :: q)

/-- Leftmost-outermost order `<lo` on 1-indexed positions (Definition 1). -/
inductive Pos1.LtLO : Pos1 -> Pos1 -> Prop where
  | nil_lt {p : Pos1} : Ne p [] -> Pos1.LtLO [] p
  | head_lt {i j : Pos1Elem} (p q : Pos1) : i.1 < j.1 -> Pos1.LtLO (i :: p) (j :: q)
  | cons_eq (i : Pos1Elem) {p q : Pos1} : Pos1.LtLO p q -> Pos1.LtLO (i :: p) (i :: q)

/-- Left-of relation `<l` on 0-indexed `Gmeiner17.Pos`. -/
inductive Pos.LtLeft : Pos -> Pos -> Prop where
  | head_lt {i j : Nat} (p q : Pos) : i < j -> Pos.LtLeft (i :: p) (j :: q)
  | cons_eq (i : Nat) {p q : Pos} : Pos.LtLeft p q -> Pos.LtLeft (i :: p) (i :: q)

/-- Leftmost-outermost order `<lo` on 0-indexed `Gmeiner17.Pos`. -/
inductive Pos.LtLO : Pos -> Pos -> Prop where
  | nil_lt {p : Pos} : Ne p [] -> Pos.LtLO [] p
  | head_lt {i j : Nat} (p q : Pos) : i < j -> Pos.LtLO (i :: p) (j :: q)
  | cons_eq (i : Nat) {p q : Pos} : Pos.LtLO p q -> Pos.LtLO (i :: p) (i :: q)

/-- `<l` on 0-indexed positions matches `Pos1.LtLeft` across `pos0ToPos1`. -/
theorem pos1_ltLeft_iff {p q : Pos} : Pos1.LtLeft (pos0ToPos1 p) (pos0ToPos1 q) <-> Pos.LtLeft p q := by
  constructor
  . intro h
    induction p generalizing q with
    | nil => cases q with | nil => cases h | cons _ _ => cases h
    | cons a ps ih =>
      cases q with
      | nil => cases h
      | cons b qs =>
        cases h with
        | head_lt _ _ hij => exact Pos.LtLeft.head_lt ps qs (Nat.lt_of_succ_lt_succ hij)
        | cons_eq _ htail => exact Pos.LtLeft.cons_eq a (ih htail)
  . intro h
    induction h with
    | head_lt p q hij => exact Pos1.LtLeft.head_lt (pos0ToPos1 p) (pos0ToPos1 q) (Nat.succ_lt_succ hij)
    | cons_eq i _ ih => exact Pos1.LtLeft.cons_eq _ ih

/-- `<lo` on 0-indexed positions matches `Pos1.LtLO` across `pos0ToPos1`. -/
theorem pos1_ltLO_iff {p q : Pos} : Pos1.LtLO (pos0ToPos1 p) (pos0ToPos1 q) <-> Pos.LtLO p q := by
  constructor
  . intro h
    induction p generalizing q with
    | nil =>
      cases q with
      | nil => cases h with | nil_lt hne => exact False.elim (hne rfl)
      | cons b qs => exact Pos.LtLO.nil_lt (fun e => by cases e)
    | cons a ps ih =>
      cases q with
      | nil => cases h
      | cons b qs =>
        cases h with
        | head_lt _ _ hij => exact Pos.LtLO.head_lt ps qs (Nat.lt_of_succ_lt_succ hij)
        | cons_eq _ htail => exact Pos.LtLO.cons_eq a (ih htail)
  . intro h
    induction h with
    | nil_lt hne =>
      exact Pos1.LtLO.nil_lt (fun e => hne (pos0ToPos1_inj e))
    | head_lt p q hij => exact Pos1.LtLO.head_lt (pos0ToPos1 p) (pos0ToPos1 q) (Nat.succ_lt_succ hij)
    | cons_eq i _ ih => exact Pos1.LtLO.cons_eq _ ih

/-- Computable Boolean decision function for `Pos.LtLeft`. -/
def Pos.ltLeftB : Pos -> Pos -> Bool
  | [], _ => false
  | _ :: _, [] => false
  | i :: p, j :: q => if i < j then true else if i = j then Pos.ltLeftB p q else false

/-- Equivalence between `Pos.LtLeft` and `Pos.ltLeftB = true`. -/
theorem Pos.ltLeft_iff_ltLeftB : forall p q : Pos, Pos.LtLeft p q <-> Pos.ltLeftB p q = true
  | [], [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | [], _ :: _ => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | _ :: _, [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | i :: p, j :: q => by
    simp only [Pos.ltLeftB]
    by_cases hlt : i < j
    . rw [ite_of_true hlt]
      exact Iff.intro (fun _ => rfl) (fun _ => Pos.LtLeft.head_lt p q hlt)
    . rw [ite_of_false hlt]
      by_cases heq : i = j
      . subst heq; rw [ite_of_true rfl]
        constructor
        . intro h; cases h with
          | head_lt _ _ hbad => exact False.elim (hlt hbad)
          | cons_eq _ htail => exact (Pos.ltLeft_iff_ltLeftB p q).mp htail
        . intro h; exact Pos.LtLeft.cons_eq i ((Pos.ltLeft_iff_ltLeftB p q).mpr h)
      . rw [ite_of_false heq]
        constructor
        . intro h; cases h with
          | head_lt _ _ hbad => exact False.elim (hlt hbad)
          | cons_eq _ _ => exact False.elim (heq rfl)
        . intro h; cases h

/-- Decidability instance for `Pos.LtLeft`. -/
instance (p q : Pos) : Decidable (Pos.LtLeft p q) :=
  if h : Pos.ltLeftB p q = true then isTrue ((Pos.ltLeft_iff_ltLeftB p q).mpr h)
  else isFalse (fun hl => h ((Pos.ltLeft_iff_ltLeftB p q).mp hl))

/-- Computable Boolean decision function for `Pos.LtLO`. -/
def Pos.ltLOB : Pos -> Pos -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: p, j :: q => if i < j then true else if i = j then Pos.ltLOB p q else false

/-- Equivalence between `Pos.LtLO` and `Pos.ltLOB = true`. -/
theorem Pos.ltLO_iff_ltLOB : forall p q : Pos, Pos.LtLO p q <-> Pos.ltLOB p q = true
  | [], [] => Iff.intro
      (fun h => by cases h with | nil_lt hne => exact False.elim (hne rfl))
      (fun h => by cases h)
  | [], _ :: _ => Iff.intro (fun _ => rfl) (fun _ => Pos.LtLO.nil_lt (fun e => by cases e))
  | _ :: _, [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | i :: p, j :: q => by
    simp only [Pos.ltLOB]
    by_cases hlt : i < j
    . rw [ite_of_true hlt]
      exact Iff.intro (fun _ => rfl) (fun _ => Pos.LtLO.head_lt p q hlt)
    . rw [ite_of_false hlt]
      by_cases heq : i = j
      . subst heq; rw [ite_of_true rfl]
        constructor
        . intro h; cases h with
          | head_lt _ _ hbad => exact False.elim (hlt hbad)
          | cons_eq _ htail => exact (Pos.ltLO_iff_ltLOB p q).mp htail
        . intro h; exact Pos.LtLO.cons_eq i ((Pos.ltLO_iff_ltLOB p q).mpr h)
      . rw [ite_of_false heq]
        constructor
        . intro h; cases h with
          | head_lt _ _ hbad => exact False.elim (hlt hbad)
          | cons_eq _ _ => exact False.elim (heq rfl)
        . intro h; cases h

/-- Decidability instance for `Pos.LtLO`. -/
instance (p q : Pos) : Decidable (Pos.LtLO p q) :=
  if h : Pos.ltLOB p q = true then isTrue ((Pos.ltLO_iff_ltLOB p q).mpr h)
  else isFalse (fun hl => h ((Pos.ltLO_iff_ltLOB p q).mp hl))

/-- `Pos.LtLeft` is irreflexive. -/
theorem Pos.ltLeft_irrefl : forall p : Pos, Not (Pos.LtLeft p p)
  | [], h => by cases h
  | _ :: p, h => by
    cases h with
    | head_lt _ _ hlt => exact Nat.lt_irrefl _ hlt
    | cons_eq _ htail => exact Pos.ltLeft_irrefl p htail

/-- `Pos.LtLeft` is transitive. -/
theorem Pos.ltLeft_trans : forall {p q r : Pos}, Pos.LtLeft p q -> Pos.LtLeft q r -> Pos.LtLeft p r
  | _ :: _, _ :: _, _ :: _, Pos.LtLeft.head_lt _ _ h1, Pos.LtLeft.head_lt _ _ h2 =>
    Pos.LtLeft.head_lt _ _ (Nat.lt_trans h1 h2)
  | _ :: _, _ :: _, _ :: _, Pos.LtLeft.head_lt _ _ h1, Pos.LtLeft.cons_eq _ _ =>
    Pos.LtLeft.head_lt _ _ h1
  | _ :: _, _ :: _, _ :: _, Pos.LtLeft.cons_eq _ _, Pos.LtLeft.head_lt _ _ h2 =>
    Pos.LtLeft.head_lt _ _ h2
  | _ :: _, _ :: _, _ :: _, Pos.LtLeft.cons_eq i h1, Pos.LtLeft.cons_eq _ h2 =>
    Pos.LtLeft.cons_eq i (Pos.ltLeft_trans h1 h2)

/-- `Pos.LtLeft` is asymmetric. -/
theorem Pos.ltLeft_asymm {p q : Pos} (h1 : Pos.LtLeft p q) (h2 : Pos.LtLeft q p) : False :=
  Pos.ltLeft_irrefl p (Pos.ltLeft_trans h1 h2)

/-- `Pos.Parallel p q` holds if and only if `p <l q` or `q <l p` (Definition 1). -/
theorem Pos.ltLeft_iff_parallel_or : forall p q : Pos, Pos.Parallel p q <-> Pos.LtLeft p q \/ Pos.LtLeft q p
  | [], q => by
    constructor
    . intro h; exact False.elim (h.1 (Exists.intro q rfl))
    . intro h; rcases h with h | h <;> cases h
  | _ :: _, [] => by
    constructor
    . intro h; exact False.elim (h.2 (Exists.intro _ rfl))
    . intro h; rcases h with h | h <;> cases h
  | i :: p, j :: q => by
    by_cases hij : i = j
    . subst hij
      have ih := Pos.ltLeft_iff_parallel_or p q
      constructor
      . intro hpar
        have hpq : Pos.Parallel p q := And.intro
          (fun h => by cases h with | intro r hr => exact hpar.1 (Exists.intro r (by simp [hr])))
          (fun h => by cases h with | intro r hr => exact hpar.2 (Exists.intro r (by simp [hr])))
        exact (ih.mp hpq).elim (fun h => Or.inl (Pos.LtLeft.cons_eq i h)) (fun h => Or.inr (Pos.LtLeft.cons_eq i h))
      . intro hor
        have hpar : Pos.Parallel p q := ih.mpr (hor.elim
          (fun h => match h with | .head_lt _ _ hl => absurd hl (Nat.lt_irrefl _) | .cons_eq _ ht => Or.inl ht)
          (fun h => match h with | .head_lt _ _ hl => absurd hl (Nat.lt_irrefl _) | .cons_eq _ ht => Or.inr ht))
        refine And.intro ?_ ?_
        . intro h; cases h with | intro r hr =>
            simp only [List.cons_append, List.cons.injEq] at hr
            exact hpar.1 (Exists.intro r hr.2)
        . intro h; cases h with | intro r hr =>
            simp only [List.cons_append, List.cons.injEq] at hr
            exact hpar.2 (Exists.intro r hr.2)
    . constructor
      . intro _
        rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
        . exact Or.inl (Pos.LtLeft.head_lt p q hlt)
        . exact Or.inr (Pos.LtLeft.head_lt q p hgt)
      . intro _
        refine And.intro ?_ ?_
        . intro h; cases h with | intro r hr =>
            simp only [List.cons_append, List.cons.injEq] at hr; exact hij hr.1.symm
        . intro h; cases h with | intro r hr =>
            simp only [List.cons_append, List.cons.injEq] at hr; exact hij hr.1

/-- Characterization of `<lo` as the union of `<l` and strict prefix `<` (Definition 1). -/
theorem Pos.ltLO_iff_ltLeft_or_strictPrefix :
    forall p q : Pos, Pos.LtLO p q <-> Pos.LtLeft p q \/ Pos.StrictPrefix p q
  | [], [] => Iff.intro
      (fun h => by cases h with | nil_lt hne => exact False.elim (hne rfl))
      (fun h => h.elim (fun h1 => by cases h1)
        (fun h2 => match h2 with | Exists.intro _ (Exists.intro _ he) => by cases he))
  | [], j :: q => Iff.intro
      (fun _ => Or.inr (Exists.intro j (Exists.intro q rfl)))
      (fun _ => Pos.LtLO.nil_lt (fun e => by cases e))
  | _ :: _, [] => Iff.intro
      (fun h => by cases h)
      (fun h => h.elim (fun h1 => by cases h1)
        (fun h2 => match h2 with | Exists.intro _ (Exists.intro _ he) => by cases he))
  | i :: p, j :: q => by
    by_cases hij : i = j
    . subst hij
      have ih := Pos.ltLO_iff_ltLeft_or_strictPrefix p q
      constructor
      . intro h; cases h with
        | head_lt _ _ hlt => exact False.elim (Nat.lt_irrefl _ hlt)
        | cons_eq _ ht =>
          rcases ih.mp ht with hl | hsp
          . exact Or.inl (Pos.LtLeft.cons_eq i hl)
          . cases hsp with | intro k hk =>
            cases hk with | intro r hkr =>
            exact Or.inr (Exists.intro k (Exists.intro r (by simp [hkr])))
      . intro h
        rcases h with hl | hsp
        . cases hl with
          | head_lt _ _ hlt => exact False.elim (Nat.lt_irrefl _ hlt)
          | cons_eq _ ht => exact Pos.LtLO.cons_eq i (ih.mpr (Or.inl ht))
        . cases hsp with | intro k hk =>
          cases hk with | intro r hkr =>
          simp only [List.cons_append, List.cons.injEq] at hkr
          exact Pos.LtLO.cons_eq i (ih.mpr (Or.inr (Exists.intro k (Exists.intro r hkr.2))))
    . constructor
      . intro h; cases h with
        | head_lt _ _ hlt => exact Or.inl (Pos.LtLeft.head_lt p q hlt)
        | cons_eq _ _ => exact False.elim (hij rfl)
      . intro h
        rcases h with hl | hsp
        . cases hl with
          | head_lt _ _ hlt => exact Pos.LtLO.head_lt p q hlt
          | cons_eq _ _ => exact False.elim (hij rfl)
        . cases hsp with | intro k hk =>
          cases hk with | intro r hkr =>
          simp only [List.cons_append, List.cons.injEq] at hkr
          exact False.elim (hij hkr.1.symm)

/-- `Pos.LtLO` is irreflexive. -/
theorem Pos.ltLO_irrefl : forall p : Pos, Not (Pos.LtLO p p)
  | [], h => by cases h with | nil_lt hne => exact hne rfl
  | _ :: p, h => by
    cases h with
    | head_lt _ _ hlt => exact Nat.lt_irrefl _ hlt
    | cons_eq _ htail => exact Pos.ltLO_irrefl p htail

/-- `Pos.LtLO` is transitive. -/
theorem Pos.ltLO_trans : forall {p q r : Pos}, Pos.LtLO p q -> Pos.LtLO q r -> Pos.LtLO p r
  | [], _, _ :: _, _, _ => Pos.LtLO.nil_lt (fun e => by cases e)
  | [], _ :: _, [], _, h2 => by cases h2
  | [], [], [], h1, _ => by cases h1 with | nil_lt hne => exact False.elim (hne rfl)
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | _ :: _, _ :: _, _ :: _, Pos.LtLO.head_lt _ _ h1, Pos.LtLO.head_lt _ _ h2 =>
    Pos.LtLO.head_lt _ _ (Nat.lt_trans h1 h2)
  | _ :: _, _ :: _, _ :: _, Pos.LtLO.head_lt _ _ h1, Pos.LtLO.cons_eq _ _ =>
    Pos.LtLO.head_lt _ _ h1
  | _ :: _, _ :: _, _ :: _, Pos.LtLO.cons_eq _ _, Pos.LtLO.head_lt _ _ h2 =>
    Pos.LtLO.head_lt _ _ h2
  | _ :: _, _ :: _, _ :: _, Pos.LtLO.cons_eq i h1, Pos.LtLO.cons_eq _ h2 =>
    Pos.LtLO.cons_eq i (Pos.ltLO_trans h1 h2)

/-- `Pos.LtLO` is asymmetric. -/
theorem Pos.ltLO_asymm {p q : Pos} (h1 : Pos.LtLO p q) (h2 : Pos.LtLO q p) : False :=
  Pos.ltLO_irrefl p (Pos.ltLO_trans h1 h2)

/-- `Pos.LtLO` is a total strict order on positions (Definition 1). -/
theorem Pos.ltLO_trichotomy : forall p q : Pos, Pos.LtLO p q \/ p = q \/ Pos.LtLO q p
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl (Pos.LtLO.nil_lt (fun e => by cases e))
  | _ :: _, [] => Or.inr (Or.inr (Pos.LtLO.nil_lt (fun e => by cases e)))
  | i :: p, j :: q => by
    by_cases hlt : i < j
    . exact Or.inl (Pos.LtLO.head_lt p q hlt)
    . by_cases heq : i = j
      . subst heq
        rcases Pos.ltLO_trichotomy p q with h1 | rfl | h2
        . exact Or.inl (Pos.LtLO.cons_eq i h1)
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Pos.LtLO.cons_eq i h2))
      . have hgt : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        exact Or.inr (Or.inr (Pos.LtLO.head_lt q p hgt))

/-- Non-strict leftmost-outermost order `<=lo`: `p = q` or `p <lo q`. -/
def Pos.LeLO (p q : Pos) : Prop := p = q \/ Pos.LtLO p q

/-- `Pos.LeLO` is reflexive. -/
theorem Pos.leLO_refl (p : Pos) : Pos.LeLO p p := Or.inl rfl

/-- `Pos.LeLO` is transitive. -/
theorem Pos.leLO_trans {p q r : Pos} (h1 : Pos.LeLO p q) (h2 : Pos.LeLO q r) : Pos.LeLO p r := by
  rcases h1 with rfl | h1'
  . exact h2
  . rcases h2 with rfl | h2'
    . exact Or.inr h1'
    . exact Or.inr (Pos.ltLO_trans h1' h2')

/-- `Pos.LeLO` is antisymmetric. -/
theorem Pos.leLO_antisymm {p q : Pos} (h1 : Pos.LeLO p q) (h2 : Pos.LeLO q p) : p = q := by
  rcases h1 with rfl | h1'
  . rfl
  . rcases h2 with rfl | h2'
    . rfl
    . exact False.elim (Pos.ltLO_asymm h1' h2')

/-- `Pos.LeLO` is total. -/
theorem Pos.leLO_total (p q : Pos) : Pos.LeLO p q \/ Pos.LeLO q p := by
  rcases Pos.ltLO_trichotomy p q with h1 | rfl | h2
  . exact Or.inl (Or.inr h1)
  . exact Or.inl (Or.inl rfl)
  . exact Or.inr (Or.inr h2)

/-- Mixing `Pos.LeLO` and `Pos.LtLO` yields `Pos.LtLO`. -/
theorem Pos.ltLO_of_leLO_of_ltLO {p q r : Pos} (h1 : Pos.LeLO p q) (h2 : Pos.LtLO q r) : Pos.LtLO p r := by
  rcases h1 with rfl | h1'
  . exact h2
  . exact Pos.ltLO_trans h1' h2

/-- Mixing `Pos.LtLO` and `Pos.LeLO` yields `Pos.LtLO`. -/
theorem Pos.ltLO_of_ltLO_of_leLO {p q r : Pos} (h1 : Pos.LtLO p q) (h2 : Pos.LeLO q r) : Pos.LtLO p r := by
  rcases h2 with rfl | h2'
  . exact h1
  . exact Pos.ltLO_trans h1 h2'

/-- Prepending a common coordinate preserves `<l`. -/
theorem Pos.ltLeft_cons_iff (i : Nat) (p q : Pos) : Pos.LtLeft (i :: p) (i :: q) <-> Pos.LtLeft p q := by
  constructor
  . intro h; cases h with
    | head_lt _ _ hlt => exact False.elim (Nat.lt_irrefl i hlt)
    | cons_eq _ htail => exact htail
  . exact Pos.LtLeft.cons_eq i

/-- Prepending a common coordinate preserves `<lo`. -/
theorem Pos.ltLO_cons_iff (i : Nat) (p q : Pos) : Pos.LtLO (i :: p) (i :: q) <-> Pos.LtLO p q := by
  constructor
  . intro h; cases h with
    | head_lt _ _ hlt => exact False.elim (Nat.lt_irrefl i hlt)
    | cons_eq _ htail => exact htail
  . exact Pos.LtLO.cons_eq i

/-- If `p <l q`, then any extensions `p ++ r1` and `q ++ r2` satisfy `(p ++ r1) <l (q ++ r2)`. -/
theorem Pos.ltLeft_append {p q : Pos} (r1 r2 : Pos) (h : Pos.LtLeft p q) :
    Pos.LtLeft (p ++ r1) (q ++ r2) := by
  induction h with
  | head_lt p' q' hij => exact Pos.LtLeft.head_lt (p' ++ r1) (q' ++ r2) hij
  | cons_eq i _ ih => exact Pos.LtLeft.cons_eq i ih

/-- If `p <lo q` and `q <= q'`, then `p <lo q'`. -/
theorem Pos.ltLO_of_prefix_right {p q q' : Pos} (hlo : Pos.LtLO p q) (hpre : Pos.Prefix q q') :
    Pos.LtLO p q' := by
  rcases (Pos.ltLO_iff_ltLeft_or_strictPrefix p q).mp hlo with hl | hsp
  . cases hpre with | intro r hr =>
    subst hr
    exact (Pos.ltLO_iff_ltLeft_or_strictPrefix p (q ++ r)).mpr (Or.inl (by
      have h1 := Pos.ltLeft_append [] r hl
      simp only [List.append_nil] at h1
      exact h1))
  . cases hsp with | intro a ha =>
    cases ha with | intro r0 hr0 =>
    subst hr0
    cases hpre with | intro r1 hr1 =>
    subst hr1
    have hsp' : Pos.StrictPrefix p ((p ++ (a :: r0)) ++ r1) :=
      Exists.intro a (Exists.intro (r0 ++ r1) (by rw [List.append_assoc, List.cons_append]))
    exact (Pos.ltLO_iff_ltLeft_or_strictPrefix p _).mpr (Or.inr hsp')

/-- `Pos1.LtLeft` is irreflexive. -/
theorem Pos1.ltLeft_irrefl (p : Pos1) : Not (Pos1.LtLeft p p) := by
  rw [<- pos0ToPos1_pos1ToPos0 p, pos1_ltLeft_iff]
  exact Pos.ltLeft_irrefl (pos1ToPos0 p)

/-- `Pos1.LtLeft` is transitive. -/
theorem Pos1.ltLeft_trans {p q r : Pos1} (h1 : Pos1.LtLeft p q) (h2 : Pos1.LtLeft q r) : Pos1.LtLeft p r := by
  rw [<- pos0ToPos1_pos1ToPos0 p, <- pos0ToPos1_pos1ToPos0 q, pos1_ltLeft_iff] at h1
  rw [<- pos0ToPos1_pos1ToPos0 q, <- pos0ToPos1_pos1ToPos0 r, pos1_ltLeft_iff] at h2
  rw [<- pos0ToPos1_pos1ToPos0 p, <- pos0ToPos1_pos1ToPos0 r, pos1_ltLeft_iff]
  exact Pos.ltLeft_trans h1 h2

/-- `Pos1.LtLO` is irreflexive. -/
theorem Pos1.ltLO_irrefl (p : Pos1) : Not (Pos1.LtLO p p) := by
  rw [<- pos0ToPos1_pos1ToPos0 p, pos1_ltLO_iff]
  exact Pos.ltLO_irrefl (pos1ToPos0 p)

/-- `Pos1.LtLO` is transitive. -/
theorem Pos1.ltLO_trans {p q r : Pos1} (h1 : Pos1.LtLO p q) (h2 : Pos1.LtLO q r) : Pos1.LtLO p r := by
  rw [<- pos0ToPos1_pos1ToPos0 p, <- pos0ToPos1_pos1ToPos0 q, pos1_ltLO_iff] at h1
  rw [<- pos0ToPos1_pos1ToPos0 q, <- pos0ToPos1_pos1ToPos0 r, pos1_ltLO_iff] at h2
  rw [<- pos0ToPos1_pos1ToPos0 p, <- pos0ToPos1_pos1ToPos0 r, pos1_ltLO_iff]
  exact Pos.ltLO_trans h1 h2

/-- `Pos1.LtLO` is a strict total order on 1-indexed positions (Definition 1). -/
theorem Pos1.ltLO_trichotomy (p q : Pos1) : Pos1.LtLO p q \/ p = q \/ Pos1.LtLO q p := by
  rcases Pos.ltLO_trichotomy (pos1ToPos0 p) (pos1ToPos0 q) with h1 | h2 | h3
  . exact Or.inl (by rw [<- pos0ToPos1_pos1ToPos0 p, <- pos0ToPos1_pos1ToPos0 q, pos1_ltLO_iff]; exact h1)
  . exact Or.inr (Or.inl (pos1ToPos0_inj h2))
  . exact Or.inr (Or.inr (by rw [<- pos0ToPos1_pos1ToPos0 q, <- pos0ToPos1_pos1ToPos0 p, pos1_ltLO_iff]; exact h3))

/-- Every non-empty predicate over a finite list of positions admits a `<lo`-minimum element. -/
theorem exists_min_ltLO_of_list {P : Pos -> Prop} :
    forall (ps : List Pos), (exists p, Membership.mem ps p /\ P p) ->
      exists m, Membership.mem ps m /\ P m /\ forall q, Membership.mem ps q -> P q -> Pos.LeLO m q
  | [], h => by
    cases h with | intro w hw =>
    exact False.elim (List.not_mem_nil hw.1)
  | x :: xs, hex => by
    by_cases hxs : exists q, Membership.mem xs q /\ P q
    . cases exists_min_ltLO_of_list xs hxs with | intro m hm_all =>
      cases hm_all with | intro hm hm_rest =>
      cases hm_rest with | intro hpm hmin =>
      by_cases hpx : P x
      . rcases Pos.ltLO_trichotomy x m with hxm | hxm_eq | hmx
        . refine Exists.intro x (And.intro (List.mem_cons_self ..) (And.intro hpx ?_))
          intro q hq hpq
          rcases List.mem_cons.mp hq with hqx | hqxs
          . rw [hqx]; exact Pos.leLO_refl x
          . exact Or.inr (Pos.ltLO_of_ltLO_of_leLO hxm (hmin q hqxs hpq))
        . refine Exists.intro m (And.intro (List.mem_cons_of_mem _ hm) (And.intro hpm ?_))
          intro q hq hpq
          rcases List.mem_cons.mp hq with hqm | hqxs
          . rw [hqm, hxm_eq]; exact Pos.leLO_refl m
          . exact hmin q hqxs hpq
        . refine Exists.intro m (And.intro (List.mem_cons_of_mem _ hm) (And.intro hpm ?_))
          intro q hq hpq
          rcases List.mem_cons.mp hq with hqm | hqxs
          . rw [hqm]; exact Or.inr hmx
          . exact hmin q hqxs hpq
      . refine Exists.intro m (And.intro (List.mem_cons_of_mem _ hm) (And.intro hpm ?_))
        intro q hq hpq
        rcases List.mem_cons.mp hq with hqx | hqxs
        . rw [hqx] at hpq; exact False.elim (hpx hpq)
        . exact hmin q hqxs hpq
    . cases hex with | intro p hp_all =>
      cases hp_all with | intro hp hpp =>
      rcases List.mem_cons.mp hp with hpx | hpxs
      . rw [hpx] at hpp
        refine Exists.intro x (And.intro (List.mem_cons_self ..) (And.intro hpp ?_))
        intro q hq hpq
        rcases List.mem_cons.mp hq with hqx | hqxs
        . rw [hqx]; exact Pos.leLO_refl x
        . exact False.elim (hxs (Exists.intro q (And.intro hqxs hpq)))
      . exact False.elim (hxs (Exists.intro p (And.intro hpxs hpp)))

/-! ## Section 2: Term Positions, `Pos.Below` (Def 17), `IsLeftNormal` (Def 3), and Lemma 18 -/

mutual
  /-- Computable equality decision procedure on first-order terms. -/
  def decEqTerm {F : Type} [DecidableEq F] : (s t : Term F) -> Decidable (s = t)
    | .var x, .var y =>
      if h : x = y then isTrue (by subst h; rfl) else isFalse (fun e => h (Term.var.inj e))
    | .var _, .app _ _ => isFalse (fun e => by cases e)
    | .app _ _, .var _ => isFalse (fun e => by cases e)
    | .app f ss, .app g ts =>
      if hf : f = g then match decEqTermList ss ts with
        | isTrue hts => isTrue (by subst hf; subst hts; rfl)
        | isFalse hts => isFalse (fun heq => hts (Term.app.inj heq).2)
      else isFalse (fun heq => hf (Term.app.inj heq).1)

  /-- Computable equality decision procedure on lists of first-order terms. -/
  def decEqTermList {F : Type} [DecidableEq F] : (ss ts : List (Term F)) -> Decidable (ss = ts)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun e => by cases e)
    | _ :: _, [] => isFalse (fun e => by cases e)
    | s :: ss, t :: ts => match decEqTerm s t, decEqTermList ss ts with
      | isTrue hs, isTrue hts => isTrue (by subst hs; subst hts; rfl)
      | isFalse hs, _ => isFalse (fun heq => hs (List.cons.inj heq).1)
      | _, isFalse hts => isFalse (fun heq => hts (List.cons.inj heq).2)
end

/-- `DecidableEq` instance for `Term F` when `F` has decidable equality. -/
instance {F : Type} [DecidableEq F] : DecidableEq (Term F) := decEqTerm

mutual
  /-- Enumerates all valid positions of a term `t` as a finite `List Pos`. -/
  def termPositions {F : Type} : Term F -> List Pos
    | .var _ => [[]]
    | .app _ args => [] :: termPositionsArgs 0 args

  /-- Helper enumerating valid child-prefixed positions across an argument list starting at `idx`. -/
  def termPositionsArgs {F : Type} (idx : Nat) : List (Term F) -> List Pos
    | [] => []
    | a :: as => (termPositions a).map (idx :: .) ++ termPositionsArgs (idx + 1) as
end

private theorem mem_termPositionsArgs_iff {F : Type} :
    forall (idx : Nat) (args : List (Term F)) (i : Nat) (p : Pos),
      Membership.mem (termPositionsArgs idx args) (i :: p) <->
        idx <= i /\ exists a, args[i - idx]? = some a /\ Membership.mem (termPositions a) p
  | _, [], _, _ => Iff.intro (fun h => by cases h) (fun h => by
      cases h with | intro _ hex =>
      cases hex with | intro _ hand =>
      simp at hand)
  | idx, a :: as, i, p => by
    simp only [termPositionsArgs, List.mem_append, List.mem_map]
    have ih := mem_termPositionsArgs_iff (idx + 1) as i p
    constructor
    . intro h
      rcases h with hex | htail
      . cases hex with | intro q hq =>
        cases hq with | intro hqm heq =>
        cases List.cons.inj heq with | intro hi hqp =>
        subst hi; subst hqp
        refine And.intro (Nat.le_refl idx) (Exists.intro a (And.intro ?_ hqm))
        simp
      . cases ih.mp htail with | intro hle hex =>
        cases hex with | intro b hand =>
        refine And.intro (Nat.le_trans (Nat.le_succ idx) hle) (Exists.intro b (And.intro ?_ hand.2))
        have hpos : i - idx = (i - (idx + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ]
        exact hand.1
    . intro h
      cases h with | intro hle hex =>
      cases hex with | intro b hand =>
      by_cases heq : i = idx
      . subst heq
        have hget := hand.1
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact Or.inl (Exists.intro p (And.intro hand.2 rfl))
      . have hgt : idx + 1 <= i := by omega
        have hget := hand.1
        rw [show i - idx = (i - (idx + 1)) + 1 by omega, List.getElem?_cons_succ] at hget
        exact Or.inr (ih.mpr (And.intro hgt (Exists.intro b (And.intro hget hand.2))))

private theorem mem_termPositionsArgs_nil {F : Type} :
    forall (idx : Nat) (args : List (Term F)), Not (Membership.mem (termPositionsArgs idx args) [])
  | _, [] => fun h => by cases h
  | idx, a :: as => by
    simp only [termPositionsArgs, List.mem_append, List.mem_map]
    intro h
    rcases h with hex | htail
    . cases hex with | intro _ hand => cases hand.2
    . exact mem_termPositionsArgs_nil (idx + 1) as htail

/-- `termPositions` contains exactly the positions `p` where `t.subterm? p` succeeds. -/
theorem mem_termPositions_iff {F : Type} :
    forall (t : Term F) (p : Pos), Membership.mem (termPositions t) p <-> (t.subterm? p).isSome
  | .var _, [] => Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self ..)
  | .var _, _ :: _ => Iff.intro
      (fun h => by simp [termPositions] at h)
      (fun h => by simp [Term.subterm?] at h)
  | .app _ _, [] => Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self ..)
  | .app f args, i :: p => by
    simp only [termPositions, List.mem_cons, Term.subterm?]
    have hmem := mem_termPositionsArgs_iff 0 args i p
    constructor
    . intro h
      rcases h with he | hargs
      . cases he
      . cases hmem.mp hargs with | intro _ hex =>
        cases hex with | intro a hand =>
        have hget := hand.1
        simp only [Nat.sub_zero] at hget
        rw [hget]
        exact (mem_termPositions_iff a p).mp hand.2
    . intro h
      cases hget : args[i]? with
      | none => rw [hget] at h; simp at h
      | some a =>
        rw [hget] at h
        have ha := (mem_termPositions_iff a p).mpr h
        exact Or.inr (hmem.mpr (And.intro (Nat.zero_le i) (Exists.intro a (And.intro (by simpa using hget) ha))))

/-- `Pos.Valid t p` asserts that `p` is a valid position in term `t` (`p in Pos(t)`). -/
def Pos.Valid {F : Type} (t : Term F) (p : Pos) : Prop := (t.subterm? p).isSome = true

/-- `Pos.IsVarAt t p` asserts that `t|_p` is a variable (`p in Pos_V(t)`). -/
def Pos.IsVarAt {F : Type} (t : Term F) (p : Pos) : Prop := exists x, t.subterm? p = some (.var x)

/-- `Pos.IsFunAt t p` asserts that `t|_p` is a non-variable term (`p in Pos_F(t)`). -/
def Pos.IsFunAt {F : Type} (t : Term F) (p : Pos) : Prop := exists f args, t.subterm? p = some (.app f args)

/-- Every valid position in `t` is either a variable position or a function-symbol position. -/
theorem Pos.valid_iff_isVarAt_or_isFunAt {F : Type} {t : Term F} {p : Pos} :
    Pos.Valid t p <-> Pos.IsVarAt t p \/ Pos.IsFunAt t p := by
  simp only [Pos.Valid, Pos.IsVarAt, Pos.IsFunAt]
  cases h : t.subterm? p with
  | none =>
    constructor
    . intro hs; cases hs
    . intro hor
      rcases hor with hv | hf
      . cases hv with | intro _ he => cases he
      . cases hf with | intro _ hf1 => cases hf1 with | intro _ he => cases he
  | some u =>
    cases u with
    | var x =>
      exact Iff.intro (fun _ => Or.inl (Exists.intro x rfl)) (fun _ => rfl)
    | app f args =>
      exact Iff.intro (fun _ => Or.inr (Exists.intro f (Exists.intro args rfl))) (fun _ => rfl)

/-- `Pos.IsVarAt` and `Pos.IsFunAt` are mutually exclusive. -/
theorem Pos.not_isFunAt_of_isVarAt {F : Type} {t : Term F} {p : Pos}
    (hv : Pos.IsVarAt t p) (hf : Pos.IsFunAt t p) : False := by
  cases hv with | intro _ hv' =>
  cases hf with | intro _ hf1 =>
  cases hf1 with | intro _ hf' =>
  rw [hv'] at hf'; cases hf'

/-- `Pos.Below t p` holds when `p >= q` for some variable position `q in Pos_V(t)` (Definition 17). -/
def Pos.Below {F : Type} (t : Term F) (p : Pos) : Prop :=
  exists q, Pos.IsVarAt t q /\ Pos.Prefix q p

/-- A term `t` is left-normal if `p <lo q` with `p in Pos_V(t)` and `q in Pos(t)` implies
`q in Pos_V(t)` (Definition 3). -/
def IsLeftNormal {F : Type} (t : Term F) : Prop :=
  forall p q, Pos.IsVarAt t p -> Pos.Valid t q -> Pos.LtLO p q -> Pos.IsVarAt t q

/-- Any valid position of `t.subst sigma` is either a function position of `t` or below `t`. -/
theorem Pos.valid_subst_iff {F : Type} {t : Term F} {sigma : Nat -> Term F} {p : Pos}
    (h : Pos.Valid (t.subst sigma) p) : Pos.IsFunAt t p \/ Pos.Below t p := by
  cases hsub : (t.subst sigma).subterm? p with
  | none => simp [Pos.Valid, hsub] at h
  | some u =>
    rcases Term.subterm?_subst_decompose sigma t hsub with hfun | hbel
    . cases hfun with | intro s hs =>
      cases s with
      | var _ => simp [Term.isVar] at hs
      | app f args => exact Or.inl (Exists.intro f (Exists.intro args hs.1))
    . cases hbel with | intro p1 hp1 =>
      cases hp1 with | intro p2 hp2 =>
      cases hp2 with | intro x hx =>
      exact Or.inr (Exists.intro p1 (And.intro (Exists.intro x hx.2.1) (Exists.intro p2 hx.1)))

/-- If `Pos.Prefix p q` and `Pos.IsVarAt t p`, then `p = q` whenever `Pos.Valid t q`. -/
theorem Pos.eq_of_isVarAt_prefix_valid {F : Type} {t : Term F} {p q : Pos}
    (hv : Pos.IsVarAt t p) (hpre : Pos.Prefix p q) (hq : Pos.Valid t q) : p = q := by
  cases hv with | intro x hx =>
  cases hpre with | intro r hr =>
  subst hr
  cases r with
  | nil => simp
  | cons i r' =>
    have hq' := hq
    simp only [Pos.Valid, Term.subterm?_append, hx, Option.bind_some, Term.subterm?] at hq'
    cases hq'

/-- **Lemma 18 (Hirokawa, Middeldorp, and Moser 2015, p. 214):**
If `t` is left-normal, `p, q in Pos(t sigma)` with `p` below `t` and `p <lo q`, then `q` is below `t`. -/
theorem lemma18_below_of_ltLO {F : Type} {t : Term F} (hln : IsLeftNormal t)
    (sigma : Nat -> Term F) {p q : Pos}
    (_hp : Pos.Valid (t.subst sigma) p) (hq : Pos.Valid (t.subst sigma) q)
    (hbelow : Pos.Below t p) (hlo : Pos.LtLO p q) : Pos.Below t q := by
  cases hbelow with | intro q0 hq0all =>
  have hq0 := hq0all.1
  have hq0p := hq0all.2
  rcases Pos.trichotomy q0 q with hq0q | hqq0 | hpar
  . exact Exists.intro q0 (And.intro hq0 hq0q)
  . exfalso
    have hqsp : Pos.LtLO q p :=
      Pos.ltLO_of_ltLO_of_leLO
        ((Pos.ltLO_iff_ltLeft_or_strictPrefix q q0).mpr (Or.inr hqq0))
        (match hq0p with
        | Exists.intro [] hr => Or.inl (by simp [hr])
        | Exists.intro (a :: r) hr =>
          Or.inr ((Pos.ltLO_iff_ltLeft_or_strictPrefix q0 p).mpr (Or.inr (Exists.intro a (Exists.intro r hr)))))
    exact Pos.ltLO_asymm hlo hqsp
  . have hq0q_lt : Pos.LtLO q0 q := by
      rcases (Pos.ltLeft_iff_parallel_or q0 q).mp hpar with hl | hl
      . exact (Pos.ltLO_iff_ltLeft_or_strictPrefix q0 q).mpr (Or.inl hl)
      . exfalso
        cases hq0p with | intro r hr =>
        subst hr
        have hqp : Pos.LtLeft q (q0 ++ r) := by
          have h1 := Pos.ltLeft_append [] r hl
          simp only [List.append_nil] at h1
          exact h1
        have hqlo : Pos.LtLO q (q0 ++ r) :=
          (Pos.ltLO_iff_ltLeft_or_strictPrefix q (q0 ++ r)).mpr (Or.inl hqp)
        exact Pos.ltLO_asymm hlo hqlo
    rcases Pos.valid_subst_iff hq with hfun | hbel
    . have hq_valid : Pos.Valid t q :=
        Pos.valid_iff_isVarAt_or_isFunAt.mpr (Or.inr hfun)
      have hq_var : Pos.IsVarAt t q := hln q0 q hq0 hq_valid hq0q_lt
      exact Exists.intro q (And.intro hq_var (Pos.prefix_refl q))
    . exact hbel

/-! ## Section 3: Term Rewrite Systems, Parallel Rewriting (Def 4), Overlaps (Def 9), Weak Orthogonality -/

/-- An unconditional term rewrite rule `lhs -> rhs`. -/
structure Rule (F : Type) : Type where
  -- Left-hand side of the rule.
  lhs : Term F
  -- Right-hand side of the rule.
  rhs : Term F
  deriving Repr

/-- A Term Rewrite System (TRS) represented as a finite list of rewrite rules. -/
abbrev TRS (F : Type) : Type := List (Rule F)

/-- Standard well-formedness of a TRS rule: `lhs` is not a variable and `Var(rhs) <= Var(lhs)`. -/
def Rule.WellFormed {F : Type} (rl : Rule F) : Prop :=
  rl.lhs.isVar = false /\ forall x, Membership.mem rl.rhs.vars x -> Membership.mem rl.lhs.vars x

/-- A TRS is well-formed if every rule satisfies `Rule.WellFormed`. -/
def IsTRS {F : Type} (R : TRS F) : Prop :=
  forall rl, Membership.mem R rl -> rl.WellFormed

/-- A TRS is left-normal if the left-hand side of every rule is left-normal (Definition 3). -/
def IsLeftNormalTRS {F : Type} (R : TRS F) : Prop :=
  forall rl, Membership.mem R rl -> IsLeftNormal rl.lhs

/-- A TRS is left-linear if the left-hand side of every rule is linear. -/
def IsLeftLinear {F : Type} (R : TRS F) : Prop :=
  forall rl, Membership.mem R rl -> rl.lhs.isLinear

/-- `IsRedexAt R t p` asserts that `t|_p` is an instance of some rule's left-hand side in `R`. -/
def IsRedexAt {F : Type} (R : TRS F) (t : Term F) (p : Pos) : Prop :=
  exists rl, Membership.mem R rl /\ exists sigma, t.subterm? p = some (rl.lhs.subst sigma)

/-- Position-indexed one-step reduction `s ->_p t` (Definition 2). -/
def StepAt {F : Type} (R : TRS F) (s : Term F) (p : Pos) (t : Term F) : Prop :=
  exists rl, Membership.mem R rl /\ exists sigma,
    s.subterm? p = some (rl.lhs.subst sigma) /\ t = s.replace p (rl.rhs.subst sigma)

/-- One-step reduction ARS `->` induced by a TRS `R`. -/
def Step {F : Type} (R : TRS F) : ARS (Term F) :=
  fun s t => exists p, StepAt R s p t

/-- Every `StepAt R s p t` witnesses `IsRedexAt R s p`. -/
theorem StepAt.isRedexAt {F : Type} {R : TRS F} {s t : Term F} {p : Pos}
    (h : StepAt R s p t) : IsRedexAt R s p := by
  cases h with | intro rl hrl =>
  cases hrl.2 with | intro sigma hsig =>
  exact Exists.intro rl (And.intro hrl.1 (Exists.intro sigma hsig.1))

/-- Every `IsRedexAt R s p` induces a valid `StepAt R s p t` for some `t`. -/
theorem IsRedexAt.exists_stepAt {F : Type} {R : TRS F} {s : Term F} {p : Pos}
    (h : IsRedexAt R s p) : exists t, StepAt R s p t := by
  cases h with | intro rl hrl =>
  cases hrl.2 with | intro sigma hsig =>
  exact Exists.intro (s.replace p (rl.rhs.subst sigma))
    (Exists.intro rl (And.intro hrl.1 (Exists.intro sigma (And.intro hsig rfl))))

/-- Context closure of `StepAt` under subterm replacement. -/
theorem stepAt_replace_ctx {F : Type} {R : TRS F} {u s t : Term F} {p q : Pos}
    (hp : u.subterm? p = some s) (hstep : StepAt R s q t) : StepAt R u (p ++ q) (u.replace p t) := by
  cases hstep with | intro rl hrl =>
  cases hrl.2 with | intro sigma hsig =>
  refine Exists.intro rl (And.intro hrl.1 (Exists.intro sigma (And.intro ?_ ?_)))
  . rw [Term.subterm?_append, hp]; exact hsig.1
  . have hrep := Term.replace_replace_below (t := u) (p := p) (r := q) s (rl.rhs.subst sigma) hp
    rw [Term.replace_self hp] at hrep
    rw [hsig.2]
    exact hrep.symm

/-- Context closure of `Step` under subterm replacement. -/
theorem step_replace_ctx {F : Type} {R : TRS F} {u s t : Term F} {p : Pos}
    (hp : u.subterm? p = some s) (hstep : Step R s t) : Step R u (u.replace p t) := by
  cases hstep with | intro q hq =>
  exact Exists.intro (p ++ q) (stepAt_replace_ctx hp hq)

/-- Context closure of `RedStar (Step R)` under subterm replacement. -/
theorem redStar_step_replace_ctx {F : Type} {R : TRS F} {u s t : Term F} {p : Pos}
    (hp : u.subterm? p = some s) (hred : RedStar (Step R) s t) : RedStar (Step R) u (u.replace p t) := by
  induction hred with
  | refl => rw [Term.replace_self hp]; exact RedStar.refl u
  | @tail y z _ hyz ih =>
    have hstep := step_replace_ctx (Term.subterm?_replace_same y hp) hyz
    rw [Term.replace_replace_same y z hp] at hstep
    exact RedStar.tail ih hstep

/-- Context closure of `RedStar (Step R)` across an argument list of `Term.app f`. -/
theorem redStar_step_app_args {F : Type} {R : TRS F} (f : F) :
    forall {xs ys : List (Term F)}, xs.length = ys.length ->
      (forall i (h1 : i < xs.length) (h2 : i < ys.length), RedStar (Step R) xs[i] ys[i]) ->
      RedStar (Step R) (.app f xs) (.app f ys) := by
  intro xs ys hlen hpw
  suffices forall (pre xs' ys' : List (Term F)), xs'.length = ys'.length ->
      (forall i (h1 : i < xs'.length) (h2 : i < ys'.length), RedStar (Step R) xs'[i] ys'[i]) ->
      RedStar (Step R) (.app f (pre ++ xs')) (.app f (pre ++ ys')) from this [] xs ys hlen hpw
  intro pre xs'; induction xs' generalizing pre with
  | nil =>
    intro ys' hlen' _
    cases ys' with | nil => exact RedStar.refl _ | cons _ _ => simp at hlen'
  | cons a as ih =>
    intro ys' hlen' hpw'
    cases ys' with
    | nil => simp at hlen'
    | cons b bs =>
      have hpos : (Term.app f (pre ++ a :: as)).subterm? [pre.length] = some a := by simp [Term.subterm?]
      have h1 : RedStar (Step R) (.app f (pre ++ a :: as))
          ((Term.app f (pre ++ a :: as)).replace [pre.length] b) :=
        redStar_step_replace_ctx hpos (hpw' 0 (by simp) (by simp))
      have hrep : (Term.app f (pre ++ a :: as)).replace [pre.length] b = .app f ((pre ++ [b]) ++ as) := by
        simp only [Term.replace, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        congr 1; exact List.ext_getElem (by simp) fun j _ _ => by
          by_cases hjp : j < pre.length
          . rw [List.getElem_set_ne (by omega), List.getElem_append_left hjp,
                List.getElem_append_left (by simp; omega), List.getElem_append_left hjp]
          . by_cases hje : j = pre.length
            . subst hje; rw [List.getElem_set_self, List.getElem_append_left (by simp),
                List.getElem_append_right (Nat.le_refl _)]; simp
            . rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega),
                  List.getElem_append_right (by simp; omega)]
              simp [show j - pre.length = (j - (pre.length + 1)) + 1 by omega]
      rw [hrep] at h1
      have h2 := ih (pre ++ [b]) bs (by simp at hlen'; exact hlen')
        (fun i _ _ => hpw' (i + 1) (by simp; omega) (by simp; omega))
      exact RedStar.trans h1 (by simpa [List.append_assoc] using h2)

/-- Flattens a list of per-argument position lists into child-prefixed positions `{ i :: p }`. -/
def flattenPosArgs (idx : Nat) : List (List Pos) -> List Pos
  | [] => []
  | ps :: rest => ps.map (idx :: .) ++ flattenPosArgs (idx + 1) rest

/-- Membership characterization for `flattenPosArgs`. -/
theorem mem_flattenPosArgs_iff :
    forall (idx : Nat) (pss : List (List Pos)) (q : Pos),
      Membership.mem (flattenPosArgs idx pss) q <->
        exists i p, idx <= i /\ pss[i - idx]? = some p /\
          exists q', Membership.mem p q' /\ q = i :: q'
  | _, [], _ => Iff.intro (fun h => by cases h) (fun h => by
      cases h with | intro _ h1 =>
      cases h1 with | intro _ h2 =>
      simp at h2)
  | idx, ps :: rest, q => by
    simp only [flattenPosArgs, List.mem_append, List.mem_map]
    have ih := mem_flattenPosArgs_iff (idx + 1) rest q
    constructor
    . intro h
      rcases h with hex | htail
      . cases hex with | intro q' hq' =>
        refine Exists.intro idx (Exists.intro ps (And.intro (Nat.le_refl idx) (And.intro ?_ ?_)))
        . simp
        . exact Exists.intro q' (And.intro hq'.1 hq'.2.symm)
      . cases ih.mp htail with | intro i hi =>
        cases hi with | intro p hp =>
        have hle := hp.1
        refine Exists.intro i (Exists.intro p (And.intro (Nat.le_trans (Nat.le_succ idx) hle) (And.intro ?_ hp.2.2)))
        have hgt : i - idx = (i - (idx + 1)) + 1 := by omega
        rw [hgt, List.getElem?_cons_succ]
        exact hp.2.1
    . intro h
      cases h with | intro i hi =>
      cases hi with | intro p hp =>
      have hle := hp.1
      have hget := hp.2.1
      by_cases heq : i = idx
      . subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        cases hp.2.2 with | intro q' hq' =>
        exact Or.inl (Exists.intro q' (And.intro hq'.1 hq'.2.symm))
      . have hgt : idx + 1 <= i := by omega
        rw [show i - idx = (i - (idx + 1)) + 1 by omega, List.getElem?_cons_succ] at hget
        exact Or.inr (ih.mpr (Exists.intro i (Exists.intro p (And.intro hgt (And.intro hget hp.2.2)))))

/-- Parallel rewriting `s -||->_P t` (Definition 4). -/
inductive ParStepAt {F : Type} (R : TRS F) : Term F -> List Pos -> Term F -> Prop where
  | refl (t : Term F) : ParStepAt R t [] t
  | rule {rl : Rule F} (hR : Membership.mem R rl) (sigma : Nat -> Term F) :
      ParStepAt R (rl.lhs.subst sigma) [[]] (rl.rhs.subst sigma)
  | app (f : F) {ss ts : List (Term F)} {Ps : List (List Pos)}
      (hlen1 : ss.length = ts.length) (hlen2 : ss.length = Ps.length)
      (hargs : forall i (hi1 : i < ss.length) (hi2 : i < ts.length) (hi3 : i < Ps.length),
        ParStepAt R ss[i] Ps[i] ts[i]) :
      ParStepAt R (.app f ss) (flattenPosArgs 0 Ps) (.app f ts)

/-- Parallel rewrite ARS `s -||-> t` (`exists P, s -||->_P t`). -/
def ParStep {F : Type} (R : TRS F) : ARS (Term F) :=
  fun s t => exists P, ParStepAt R s P t

/-- Reflexivity of `ParStep R`. -/
theorem parStep_refl {F : Type} {R : TRS F} (t : Term F) : ParStep R t t :=
  Exists.intro [] (ParStepAt.refl t)

/-- Every `StepAt R s p t` lifts to `ParStepAt R s [p] t`. -/
theorem parStepAt_of_stepAt {F : Type} {R : TRS F} :
    forall {s t : Term F} {p : Pos}, StepAt R s p t -> ParStepAt R s [p] t
  | _, _, [], h => by
    cases h with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    have hs : _ = rl.lhs.subst sigma := Option.some.inj hsig.1
    rw [hs, hsig.2, Term.replace]
    exact ParStepAt.rule hrl.1 sigma
  | .var _, _, _ :: _, h => by
    cases h with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    simp [Term.subterm?] at hsig
  | .app f args, _, i :: p, h => by
    cases h with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    have hsub := hsig.1
    simp only [Term.subterm?] at hsub
    cases hi : args[i]? with
    | none => rw [hi] at hsub; cases hsub
    | some a =>
      rw [hi] at hsub
      have hstep_a : StepAt R a p (a.replace p (rl.rhs.subst sigma)) :=
        Exists.intro rl (And.intro hrl.1 (Exists.intro sigma (And.intro hsub rfl)))
      have hpar_a := parStepAt_of_stepAt hstep_a
      have hlt : i < args.length := lt_of_getElem?_eq_some hi
      have hget : args[i] = a :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hi)
      let ts := args.set i (a.replace p (rl.rhs.subst sigma))
      let Ps : List (List Pos) := (List.replicate args.length []).set i [p]
      have hflat : flattenPosArgs 0 Ps = [i :: p] := by
        have hgen : forall (idx n k : Nat), k < n ->
            flattenPosArgs idx ((List.replicate n []).set k [p]) = [(idx + k) :: p] := by
          intro idx n k hk
          induction n generalizing idx k with
          | zero => omega
          | succ n ih =>
            cases k with
            | zero =>
              simp only [List.replicate_succ, List.set_cons_zero, flattenPosArgs, List.map_cons, List.map_nil]
              have hnil : forall (idx' m : Nat), flattenPosArgs idx' (List.replicate m []) = [] := by
                intro idx' m; induction m generalizing idx' with
                | zero => rfl
                | succ m ihm => simp [List.replicate_succ, flattenPosArgs, ihm]
              rw [hnil (idx + 1) n, List.append_nil, Nat.add_zero]
            | succ k' =>
              simp only [List.replicate_succ, List.set_cons_succ, flattenPosArgs, List.map_nil, List.nil_append]
              rw [ih (idx + 1) k' (Nat.lt_of_succ_lt_succ hk), show (idx + 1) + k' = idx + (k' + 1) by omega]
        simpa using hgen 0 args.length i hlt
      rw [hsig.2, Term.replace, hi, <- hflat]
      refine ParStepAt.app f (ts := ts) (Ps := Ps) (by simp [ts]) (by simp [Ps]) ?_
      intro j hj1 hj2 hj3
      by_cases hji : j = i
      . subst hji
        simp only [ts, Ps, List.getElem_set_self, hget]
        exact hpar_a
      . have hj_ts : ts[j] = args[j] := by simp [ts, List.getElem_set_ne (Ne.symm hji)]
        have hj_ps : Ps[j] = [] := by
          simp only [Ps, List.getElem_set_ne (Ne.symm hji), List.getElem_replicate]
        rw [hj_ts, hj_ps]
        exact ParStepAt.refl args[j]

/-- Every single step embeds into `ParStep`. -/
theorem parStep_of_step {F : Type} {R : TRS F} {s t : Term F} (h : Step R s t) : ParStep R s t := by
  cases h with | intro p hp =>
  exact Exists.intro [p] (parStepAt_of_stepAt hp)

/-- Helper showing `flattenPosArgs idx Ps = []` implies every element of `Ps` is `[]`. -/
private theorem flattenPosArgs_eq_nil :
    forall (idx : Nat) (Ps : List (List Pos)),
      flattenPosArgs idx Ps = [] -> forall p, Membership.mem Ps p -> p = []
  | _, [], _, _, hp => False.elim (List.not_mem_nil hp)
  | idx, ps :: rest, hflat, p, hp => by
    simp only [flattenPosArgs, List.append_eq_nil_iff, List.map_eq_nil_iff] at hflat
    rcases List.mem_cons.mp hp with hpeq | hprest
    . rw [hpeq]; exact hflat.1
    . exact flattenPosArgs_eq_nil (idx + 1) rest hflat.2 p hprest

/-- Parallel reduction at `P = []` leaves the term unchanged. -/
theorem parStepAt_empty_eq {F : Type} {R : TRS F} :
    forall {s t : Term F} {P : List Pos}, ParStepAt R s P t -> P = [] -> s = t := by
  intro s t P h hP
  induction h with
  | refl _ => rfl
  | rule _ _ => cases hP
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    congr 1
    refine List.ext_getElem hlen1 fun i h1 h2 => ?_
    have hi3 : i < Ps.length := by omega
    exact ih i h1 h2 hi3 (flattenPosArgs_eq_nil 0 Ps hP _ (List.getElem_mem hi3))

/-- Every position in `P` of `ParStepAt R s P t` is a redex position in `s`. -/
theorem parStepAt_isRedexAt {F : Type} {R : TRS F} :
    forall {s t : Term F} {P : List Pos}, ParStepAt R s P t ->
      forall p, Membership.mem P p -> IsRedexAt R s p := by
  intro s t P h
  induction h with
  | refl _ => intro _ hp; exact False.elim (List.not_mem_nil hp)
  | rule hR sigma =>
    intro p hp
    rcases List.mem_cons.mp hp with hpeq | hnil
    . rw [hpeq]; exact Exists.intro _ (And.intro hR (Exists.intro sigma rfl))
    . exact False.elim (List.not_mem_nil hnil)
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    intro p hp
    cases (mem_flattenPosArgs_iff 0 Ps p).mp hp with | intro i hi =>
    cases hi with | intro pi hpi =>
    have hget := hpi.2.1
    simp only [Nat.sub_zero] at hget
    cases hpi.2.2 with | intro q hq =>
    have hi3 : i < Ps.length := lt_of_getElem?_eq_some hget
    have hi1 : i < ss.length := by omega
    have hi2 : i < ts.length := by omega
    have hpieq : Ps[i] = pi := Option.some.inj ((List.getElem?_eq_getElem hi3).symm.trans hget)
    have hred_i := ih i hi1 hi2 hi3 q (by rw [hpieq]; exact hq.1)
    cases hred_i with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    refine Exists.intro rl (And.intro hrl.1 (Exists.intro sigma ?_))
    rw [hq.2, Term.subterm?, List.getElem?_eq_getElem hi1]
    exact hsig

/-- Distinct positions in `P` of `ParStepAt R s P t` are pairwise parallel. -/
theorem parStepAt_pairwise_parallel {F : Type} {R : TRS F} :
    forall {s t : Term F} {P : List Pos}, ParStepAt R s P t ->
      forall p q, Membership.mem P p -> Membership.mem P q -> Ne p q -> Pos.Parallel p q := by
  intro s t P h
  induction h with
  | refl _ => intro _ _ hp; exact False.elim (List.not_mem_nil hp)
  | rule _ _ =>
    intro p q hp hq hne
    rcases List.mem_cons.mp hp with hp0 | hpnil
    . rcases List.mem_cons.mp hq with hq0 | hqnil
      . exact False.elim (hne (hp0.trans hq0.symm))
      . exact False.elim (List.not_mem_nil hqnil)
    . exact False.elim (List.not_mem_nil hpnil)
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    intro p q hp hq hne
    cases (mem_flattenPosArgs_iff 0 Ps p).mp hp with | intro i hi =>
    cases hi with | intro pi hpi =>
    cases hpi.2.2 with | intro p' hp' =>
    cases (mem_flattenPosArgs_iff 0 Ps q).mp hq with | intro j hj =>
    cases hj with | intro pj hpj =>
    cases hpj.2.2 with | intro q' hq' =>
    have hgi := hpi.2.1; simp only [Nat.sub_zero] at hgi
    have hgj := hpj.2.1; simp only [Nat.sub_zero] at hgj
    have hi3 : i < Ps.length := lt_of_getElem?_eq_some hgi
    have hj3 : j < Ps.length := lt_of_getElem?_eq_some hgj
    by_cases hij : i = j
    . subst hij
      have hpeq : pi = pj := Option.some.inj (hgi.symm.trans hgj)
      subst hpeq
      have hpieq : Ps[i] = pi := Option.some.inj ((List.getElem?_eq_getElem hi3).symm.trans hgi)
      have hne' : Ne p' q' := fun e => hne (by rw [hp'.2, hq'.2, e])
      have hpar' := ih i (by omega) (by omega) hi3 p' q'
        (by rw [hpieq]; exact hp'.1) (by rw [hpieq]; exact hq'.1) hne'
      rw [hp'.2, hq'.2]
      exact (Pos.ltLeft_iff_parallel_or (i :: p') (i :: q')).mpr
        (((Pos.ltLeft_iff_parallel_or p' q').mp hpar').elim
          (fun hl => Or.inl (Pos.LtLeft.cons_eq i hl))
          (fun hl => Or.inr (Pos.LtLeft.cons_eq i hl)))
    . rw [hp'.2, hq'.2]
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      . exact (Pos.ltLeft_iff_parallel_or (i :: p') (j :: q')).mpr (Or.inl (Pos.LtLeft.head_lt p' q' hlt))
      . exact (Pos.ltLeft_iff_parallel_or (i :: p') (j :: q')).mpr (Or.inr (Pos.LtLeft.head_lt q' p' hgt))

/-- Parallel rewriting preserves validity of every contracted position `p in P` in `t`. -/
theorem parStepAt_preserves_valid {F : Type} {R : TRS F} :
    forall {s t : Term F} {P : List Pos}, ParStepAt R s P t ->
      forall p, Membership.mem P p -> Pos.Valid t p := by
  intro s t P h
  induction h with
  | refl _ => intro _ hp; exact False.elim (List.not_mem_nil hp)
  | rule _ _ =>
    intro p hp
    rcases List.mem_cons.mp hp with hpeq | hnil
    . rw [hpeq]; rfl
    . exact False.elim (List.not_mem_nil hnil)
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    intro p hp
    cases (mem_flattenPosArgs_iff 0 Ps p).mp hp with | intro i hi =>
    cases hi with | intro pi hpi =>
    have hget := hpi.2.1; simp only [Nat.sub_zero] at hget
    cases hpi.2.2 with | intro q hq =>
    have hi3 : i < Ps.length := lt_of_getElem?_eq_some hget
    have hi1 : i < ss.length := by omega
    have hi2 : i < ts.length := by omega
    have hpieq : Ps[i] = pi := Option.some.inj ((List.getElem?_eq_getElem hi3).symm.trans hget)
    have hval_i := ih i hi1 hi2 hi3 q (by rw [hpieq]; exact hq.1)
    rw [hq.2, Pos.Valid, Term.subterm?, List.getElem?_eq_getElem hi2]
    exact hval_i

/-- Every position `q in P` of `ParStepAt R s P u` corresponds to a single `StepAt` producing
`u|_q` inside `s`. -/
theorem parStepAt_subterm_step {F : Type} {R : TRS F} :
    forall {s u : Term F} {P : List Pos}, ParStepAt R s P u ->
      forall q, Membership.mem P q -> exists w, u.subterm? q = some w /\ StepAt R s q (s.replace q w) := by
  intro s u P h
  induction h with
  | refl _ => intro _ hq; exact False.elim (List.not_mem_nil hq)
  | rule hR sigma =>
    intro q hq
    rcases List.mem_cons.mp hq with hq0 | hnil
    . rw [hq0]
      exact Exists.intro _ (And.intro rfl (Exists.intro _ (And.intro hR (Exists.intro sigma (And.intro rfl rfl)))))
    . exact False.elim (List.not_mem_nil hnil)
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    intro q hq
    cases (mem_flattenPosArgs_iff 0 Ps q).mp hq with | intro i hi =>
    cases hi with | intro pi hpi =>
    have hget := hpi.2.1; simp only [Nat.sub_zero] at hget
    cases hpi.2.2 with | intro q' hq' =>
    have hi3 : i < Ps.length := lt_of_getElem?_eq_some hget
    have hi1 : i < ss.length := by omega
    have hi2 : i < ts.length := by omega
    have hpieq : Ps[i] = pi := Option.some.inj ((List.getElem?_eq_getElem hi3).symm.trans hget)
    cases ih i hi1 hi2 hi3 q' (by rw [hpieq]; exact hq'.1) with | intro w hw =>
    refine Exists.intro w (And.intro ?_ ?_)
    . rw [hq'.2, Term.subterm?, List.getElem?_eq_getElem hi2]; exact hw.1
    . have hsub_i : (Term.app f ss).subterm? [i] = some ss[i] := by
        simp [Term.subterm?, List.getElem?_eq_getElem hi1]
      have hctx := stepAt_replace_ctx hsub_i hw.2
      rw [hq'.2]
      have hrep_eq : (Term.app f ss).replace [i] (ss[i].replace q' w) = (Term.app f ss).replace (i :: q') w := by
        have hrep := Term.replace_replace_below (t := Term.app f ss) (p := [i]) (r := q') ss[i] w hsub_i
        rw [Term.replace_self hsub_i] at hrep
        exact hrep.symm
      rw [hrep_eq] at hctx
      exact hctx

/-- If `ParStepAt R s P u` leaves every subterm at `q in P` unchanged, then `s = u`. -/
theorem parStepAt_eq_of_subterms {F : Type} {R : TRS F} :
    forall {s u : Term F} {P : List Pos}, ParStepAt R s P u ->
      (forall q, Membership.mem P q -> u.subterm? q = s.subterm? q) -> s = u := by
  intro s u P h hsub
  induction h with
  | refl _ => rfl
  | rule hR sigma =>
    have h0 := hsub [] (List.mem_cons_self ..)
    simp only [Term.subterm?, Option.some.injEq] at h0
    exact h0.symm
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    congr 1
    refine List.ext_getElem hlen1 fun i h1 h2 => ?_
    have hi3 : i < Ps.length := by omega
    refine ih i h1 h2 hi3 fun q hq => ?_
    have hmem : Membership.mem (flattenPosArgs 0 Ps) (i :: q) :=
      (mem_flattenPosArgs_iff 0 Ps (i :: q)).mpr
        (Exists.intro i (Exists.intro Ps[i] (And.intro (Nat.zero_le i)
          (And.intro (by simp [List.getElem?_eq_getElem hi3]) (Exists.intro q (And.intro hq rfl))))))
    have h0 := hsub (i :: q) hmem
    simp only [Term.subterm?, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h0
    exact h0

private def filterPosArgs (b : Pos -> Bool) (idx : Nat) : List (List Pos) -> List (List Pos)
  | [] => []
  | ps :: rest => ps.filter (fun q => b (idx :: q)) :: filterPosArgs b (idx + 1) rest

private theorem filterPosArgs_length (b : Pos -> Bool) :
    forall (idx : Nat) (Ps : List (List Pos)), (filterPosArgs b idx Ps).length = Ps.length
  | _, [] => rfl
  | idx, _ :: rest => congrArg Nat.succ (filterPosArgs_length b (idx + 1) rest)

private theorem filterPosArgs_getElem (b : Pos -> Bool) :
    forall (idx : Nat) (Ps : List (List Pos)) (i : Nat) (h1 : i < (filterPosArgs b idx Ps).length)
      (h2 : i < Ps.length),
      (filterPosArgs b idx Ps)[i] = Ps[i].filter (fun q => b ((idx + i) :: q))
  | _, [], _, h1, _ => by simp [filterPosArgs] at h1
  | idx, ps :: rest, 0, _, _ => by simp [filterPosArgs]
  | idx, _ :: rest, i + 1, h1, h2 => by
    simp only [filterPosArgs, List.getElem_cons_succ]
    rw [filterPosArgs_getElem b (idx + 1) rest i (by simp [filterPosArgs] at h1; exact h1) (by simp at h2; exact h2)]
    rw [show (idx + 1) + i = idx + (i + 1) by omega]

private theorem filter_flattenPosArgs (b : Pos -> Bool) :
    forall (idx : Nat) (Ps : List (List Pos)),
      (flattenPosArgs idx Ps).filter b = flattenPosArgs idx (filterPosArgs b idx Ps)
  | _, [] => rfl
  | idx, ps :: rest => by
    simp only [flattenPosArgs, filterPosArgs, List.filter_append, filter_flattenPosArgs b (idx + 1) rest]
    congr 1
    induction ps with
    | nil => rfl
    | cons q qs ihq =>
      simp only [List.map_cons, List.filter_cons]
      cases b (idx :: q) <;> simp [ihq]

private theorem list_parStepAt_split {F : Type} {R : TRS F} (b : Pos -> Bool) :
    forall (idx : Nat) (ss ts : List (Term F)) (Ps : List (List Pos)),
      ss.length = ts.length -> ss.length = Ps.length ->
      (forall i (h1 : i < ss.length) (h2 : i < ts.length) (h3 : i < Ps.length),
        exists u, ParStepAt R ss[i] (Ps[i].filter (fun q => b ((idx + i) :: q))) u /\
          ParStepAt R u (Ps[i].filter (fun q => !(b ((idx + i) :: q)))) ts[i]) ->
      exists us : List (Term F), ss.length = us.length /\ us.length = ts.length /\
        (forall i (h1 : i < ss.length) (h2 : i < us.length) (h3 : i < (filterPosArgs b idx Ps).length),
          ParStepAt R ss[i] (filterPosArgs b idx Ps)[i] us[i]) /\
        (forall i (h1 : i < us.length) (h2 : i < ts.length)
          (h3 : i < (filterPosArgs (fun p => !(b p)) idx Ps).length),
          ParStepAt R us[i] (filterPosArgs (fun p => !(b p)) idx Ps)[i] ts[i])
  | _, [], [], [], _, _, _ =>
    Exists.intro [] (And.intro rfl (And.intro rfl (And.intro
      (fun _ h1 => False.elim (Nat.not_lt_zero _ h1))
      (fun _ h1 => False.elim (Nat.not_lt_zero _ h1)))))
  | _, [], _ :: _, _, h1, _, _ => by simp at h1
  | _, _ :: _, [], _, h1, _, _ => by simp at h1
  | _, _ :: _, _, [], _, h2, _ => by simp at h2
  | idx, s :: ss, t :: ts, p :: Ps, h1, h2, hall => by
    have hs0 := hall 0 (by simp) (by simp) (by simp)
    cases hs0 with | intro u0 hu0 =>
    have hrest := list_parStepAt_split b (idx + 1) ss ts Ps (by simp at h1; exact h1) (by simp at h2; exact h2)
      (fun i hi1 hi2 hi3 => by
        have h := hall (i + 1) (by simp; omega) (by simp; omega) (by simp; omega)
        simp only [List.getElem_cons_succ, show idx + (i + 1) = (idx + 1) + i by omega] at h
        exact h)
    cases hrest with | intro us hus =>
    refine Exists.intro (u0 :: us) (And.intro (by simp [hus.1]) (And.intro (by simp [hus.2.1]) (And.intro ?_ ?_)))
    . intro i hi1 hi2 hi3
      cases i with
      | zero =>
        simp only [filterPosArgs, List.getElem_cons_zero]
        simpa [Nat.add_zero] using hu0.1
      | succ j =>
        simp only [filterPosArgs, List.getElem_cons_succ]
        exact hus.2.2.1 j (by simp at hi1; exact hi1) (by simp at hi2; exact hi2)
          (by simp [filterPosArgs] at hi3; exact hi3)
    . intro i hi1 hi2 hi3
      cases i with
      | zero =>
        simp only [filterPosArgs, List.getElem_cons_zero]
        simpa [Nat.add_zero] using hu0.2
      | succ j =>
        simp only [filterPosArgs, List.getElem_cons_succ]
        exact hus.2.2.2 j (by simp at hi1; exact hi1) (by simp at hi2; exact hi2)
          (by simp [filterPosArgs] at hi3; exact hi3)

/-- Splitting a parallel step `s -||->_P t` along any Boolean position filter `b : Pos -> Bool`. -/
theorem parStepAt_split {F : Type} {R : TRS F} :
    forall {s t : Term F} {P : List Pos}, ParStepAt R s P t ->
      forall (b : Pos -> Bool), exists u,
        ParStepAt R s (P.filter b) u /\ ParStepAt R u (P.filter (fun p => !(b p))) t := by
  intro s t P h
  induction h with
  | refl s => intro _; exact Exists.intro s (And.intro (ParStepAt.refl s) (ParStepAt.refl s))
  | @rule rl hR sigma =>
    intro b
    cases hb : b []
    . refine Exists.intro (rl.lhs.subst sigma) (And.intro ?_ ?_)
      . simp only [List.filter_cons, hb, List.filter_nil]
        exact ParStepAt.refl _
      . simp only [List.filter_cons, hb, Bool.not_false, List.filter_nil]
        exact ParStepAt.rule hR sigma
    . refine Exists.intro (rl.rhs.subst sigma) (And.intro ?_ ?_)
      . simp only [List.filter_cons, hb, List.filter_nil]
        exact ParStepAt.rule hR sigma
      . simp only [List.filter_cons, hb, Bool.not_true, List.filter_nil]
        exact ParStepAt.refl _
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    intro b
    have hsplit := list_parStepAt_split b 0 ss ts Ps hlen1 hlen2
      (fun i hi1 hi2 hi3 => by
        simpa [Nat.zero_add] using ih i hi1 hi2 hi3 (fun q => b (i :: q)))
    cases hsplit with | intro us hus =>
    refine Exists.intro (.app f us) (And.intro ?_ ?_)
    . rw [filter_flattenPosArgs]
      exact ParStepAt.app f hus.1 (by rw [filterPosArgs_length]; exact hlen2) hus.2.2.1
    . rw [filter_flattenPosArgs]
      exact ParStepAt.app f hus.2.1 (by rw [filterPosArgs_length, <- hus.1]; exact hlen2) hus.2.2.2

/-- Every parallel rewrite step serializes into a `RedStar (Step R)` derivation. -/
theorem parStepAt_to_redStar_step {F : Type} {R : TRS F} :
    forall {s t : Term F} {P : List Pos}, ParStepAt R s P t -> RedStar (Step R) s t := by
  intro s t P h
  induction h with
  | refl _ => exact RedStar.refl _
  | rule hR sigma =>
    exact RedStar.single (Exists.intro [] (Exists.intro _ (And.intro hR (Exists.intro sigma (And.intro rfl rfl)))))
  | @app f _ _ _ hlen1 hlen2 _ ih =>
    exact redStar_step_app_args f hlen1 (fun i h1 h2 => ih i h1 h2 (by omega))

/-- Every `ParStep R s t` embeds into `RedStar (Step R) s t`. -/
theorem parStep_to_redStar_step {F : Type} {R : TRS F} {s t : Term F}
    (h : ParStep R s t) : RedStar (Step R) s t := by
  cases h with | intro _ hp => exact parStepAt_to_redStar_step hp

/-- Parallel rewriting is closed under pointwise parallel substitutions. -/
theorem parStep_subst {F : Type} {R : TRS F} {sigma tau : Nat -> Term F} (t : Term F) :
    (forall x, Membership.mem t.vars x -> ParStep R (sigma x) (tau x)) ->
      ParStep R (t.subst sigma) (t.subst tau) := by
  refine Term.ind (P := fun t => (forall x, Membership.mem t.vars x -> ParStep R (sigma x) (tau x)) ->
      ParStep R (t.subst sigma) (t.subst tau))
    (fun x h => h x (List.mem_cons_self ..))
    (fun f args ih h => ?_) t
  rw [Term.subst_app, Term.subst_app]
  have hlist : forall (xs : List (Term F)),
      (forall a, Membership.mem xs a -> ParStep R (a.subst sigma) (a.subst tau)) ->
      exists Ps : List (List Pos), xs.length = Ps.length /\
        forall i (h1 : i < (xs.map (Term.subst sigma)).length)
          (h2 : i < (xs.map (Term.subst tau)).length) (h3 : i < Ps.length),
          ParStepAt R (xs.map (Term.subst sigma))[i] Ps[i] (xs.map (Term.subst tau))[i] := by
    intro xs hxs
    induction xs with
    | nil => exact Exists.intro [] (And.intro rfl (fun _ h1 => False.elim (Nat.not_lt_zero _ h1)))
    | cons a as ihas =>
      have ha := hxs a (List.mem_cons_self ..)
      cases ha with | intro Pa hPa =>
      cases ihas (fun b hb => hxs b (List.mem_cons_of_mem _ hb)) with | intro Pas hPas =>
      refine Exists.intro (Pa :: Pas) (And.intro (by simp [hPas.1]) ?_)
      intro i h1 h2 h3
      cases i with
      | zero => simpa using hPa
      | succ j => exact hPas.2 j (by simp at h1 |-; exact h1) (by simp at h2 |-; exact h2) (by simp at h3; exact h3)
  have hargs_par : forall a, Membership.mem args a -> ParStep R (a.subst sigma) (a.subst tau) := fun a ha =>
    ih a ha fun x hx => h x (Term.mem_vars_app.mpr (Exists.intro a (And.intro ha hx)))
  cases hlist args hargs_par with | intro Ps hPs =>
  exact Exists.intro (flattenPosArgs 0 Ps)
    (ParStepAt.app f (by simp) (by simp [hPs.1]) hPs.2)

/-- `Overlaps R t p q` holds when `p` overlaps with `q` from above in `t` (Definition 9):
there exist a rule `rl in R` and a non-variable position `p0 in Pos_F(rl.lhs)` such that
`t|_p` is an instance of `rl.lhs` and `q = p ++ p0`. -/
def Overlaps {F : Type} (R : TRS F) (t : Term F) (p q : Pos) : Prop :=
  exists rl, Membership.mem R rl /\ exists p0 sigma,
    Pos.IsFunAt rl.lhs p0 /\ t.subterm? p = some (rl.lhs.subst sigma) /\ q = p ++ p0

/-- Triviality of all overlaps in `R`: for any two rules `rl1, rl2 in R`, any `p0 in Pos_F(rl2.lhs)`,
and any unifier `(sigma1, sigma2)` making `rl1.lhs` and `(rl2.lhs)|_p0` equal, the overlap
`(rl2.lhs sigma2)[rl1.rhs sigma1]_p0` equals `rl2.rhs sigma2`. -/
def HasTrivialOverlaps {F : Type} (R : TRS F) : Prop :=
  forall rl1 rl2, Membership.mem R rl1 -> Membership.mem R rl2 ->
    forall p0 s2, rl2.lhs.subterm? p0 = some s2 -> s2.isVar = false ->
      forall sigma1 sigma2 : Nat -> Term F,
        rl1.lhs.subst sigma1 = s2.subst sigma2 ->
        (rl2.lhs.subst sigma2).replace p0 (rl1.rhs.subst sigma1) = rl2.rhs.subst sigma2

/-- A TRS is weakly orthogonal if it is a well-formed, left-linear TRS whose overlaps are all
trivial (Preliminaries, p. 211). -/
def IsWeaklyOrthogonal {F : Type} (R : TRS F) : Prop :=
  IsTRS R /\ IsLeftLinear R /\ HasTrivialOverlaps R

/-- A TRS is orthogonal if it is well-formed, left-linear, and admits no non-trivial overlaps
(either `p0 != []` or `rl1 != rl2`). -/
def IsOrthogonal {F : Type} (R : TRS F) : Prop :=
  IsTRS R /\ IsLeftLinear R /\
    forall rl1 rl2, Membership.mem R rl1 -> Membership.mem R rl2 ->
      forall p0 s2, rl2.lhs.subterm? p0 = some s2 -> s2.isVar = false ->
        forall sigma1 sigma2 : Nat -> Term F,
          rl1.lhs.subst sigma1 = s2.subst sigma2 -> p0 = [] /\ rl1 = rl2

/-- Every orthogonal TRS is weakly orthogonal. -/
theorem isWeaklyOrthogonal_of_isOrthogonal {F : Type} {R : TRS F} (h : IsOrthogonal R) :
    IsWeaklyOrthogonal R := by
  refine And.intro h.1 (And.intro h.2.1 ?_)
  intro rl1 rl2 h1 h2 p0 s2 hs2 hnv sigma1 sigma2 heq
  cases h.2.2 rl1 rl2 h1 h2 p0 s2 hs2 hnv sigma1 sigma2 heq with | intro hp0 hrl =>
  subst hp0; subst hrl
  simp only [Term.subterm?, Option.some.injEq] at hs2
  subst hs2
  simp only [Term.replace]
  have hagree : forall x, Membership.mem rl1.lhs.vars x -> sigma1 x = sigma2 x :=
    Term.ind (P := fun t => forall s1 s2 : Nat -> Term F, t.subst s1 = t.subst s2 ->
        forall x, Membership.mem t.vars x -> s1 x = s2 x)
      (fun x s1 s2 heq' y hy => by
        simp only [Term.vars, List.mem_singleton] at hy; rw [hy]; exact heq')
      (fun _ args ih s1 s2 heq' x hx => by
        rw [Term.subst_app, Term.subst_app] at heq'
        cases Term.mem_vars_app.mp hx with | intro a ha =>
        cases List.getElem_of_mem ha.1 with | intro i hi =>
        have harg := congrArg (fun xs => xs[i]?) (Term.app.inj heq').2
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi.1, Option.map_some, Option.some.injEq] at harg
        rw [hi.2] at harg
        exact ih a ha.1 s1 s2 harg x ha.2)
      rl1.lhs sigma1 sigma2 heq
  exact Term.subst_eq_of_agree (fun x hx => hagree x ((h.1 rl1 h1).2 x hx))

/-- Standard unifier predicate: `mu` unifies `s` and `t` when `s.subst mu = t.subst mu`. -/
def IsUnifier {F : Type} (s t : Term F) (mu : Nat -> Term F) : Prop :=
  s.subst mu = t.subst mu

/-- Most general unifier predicate: `mu` is a unifier of `s` and `t` such that every other
unifier `tau` factors as `tau x = (mu x).subst delta` on all variables. -/
def IsMGU {F : Type} (s t : Term F) (mu : Nat -> Term F) : Prop :=
  IsUnifier s t mu /\ forall tau : Nat -> Term F, IsUnifier s t tau ->
    exists delta : Nat -> Term F, forall x, tau x = (mu x).subst delta

mutual
  /-- Variable-shifting helper producing disjoint variants of rules for MGU critical pairs. -/
  def shiftTermVars {F : Type} (offset : Nat) : Term F -> Term F
    | .var x => .var (x + offset)
    | .app f args => .app f (shiftTermVarsList offset args)

  /-- Pointwise variable-shifting helper across argument lists. -/
  def shiftTermVarsList {F : Type} (offset : Nat) : List (Term F) -> List (Term F)
    | [] => []
    | a :: as => shiftTermVars offset a :: shiftTermVarsList offset as
end

private theorem shiftTermVarsList_eq_map {F : Type} (offset : Nat) :
    forall xs : List (Term F), shiftTermVarsList offset xs = xs.map (shiftTermVars offset)
  | [] => rfl
  | _ :: xs => by simp [shiftTermVarsList, shiftTermVarsList_eq_map offset xs]

private theorem shiftTermVars_app {F : Type} (offset : Nat) (f : F) (args : List (Term F)) :
    shiftTermVars offset (.app f args) = .app f (args.map (shiftTermVars offset)) := by
  simp [shiftTermVars, shiftTermVarsList_eq_map]

/-- MGU critical pair triviality in the literal syntax of the paper (Preliminaries, p. 211). -/
def HasTrivialMGUOverlaps {F : Type} (R : TRS F) : Prop :=
  forall rl1 rl2, Membership.mem R rl1 -> Membership.mem R rl2 ->
    forall offset p0 s2 mu,
      let rl2' : Rule F := { lhs := shiftTermVars offset rl2.lhs, rhs := shiftTermVars offset rl2.rhs }
      rl2'.lhs.subterm? p0 = some s2 -> s2.isVar = false ->
      IsMGU rl1.lhs s2 mu ->
      (p0 = [] -> Ne rl1 rl2) ->
      (rl2'.lhs.subst mu).replace p0 (rl1.rhs.subst mu) = rl2'.rhs.subst mu

/-- `HasTrivialOverlaps R` immediately implies literal MGU critical-pair triviality. -/
theorem hasTrivialMGUOverlaps_of_hasTrivialOverlaps {F : Type} {R : TRS F}
    (h : HasTrivialOverlaps R) : HasTrivialMGUOverlaps R := by
  intro rl1 rl2 h1 h2 offset p0 s2 mu rl2' hs2 hnv hmgu _
  have hsub : forall (t : Term F) (p : Pos) (s : Term F),
      (shiftTermVars offset t).subterm? p = some s ->
      exists t0, t.subterm? p = some t0 /\ s = shiftTermVars offset t0 := by
    intro t
    refine Term.ind (P := fun t => forall p s, (shiftTermVars offset t).subterm? p = some s ->
        exists t0, t.subterm? p = some t0 /\ s = shiftTermVars offset t0)
      (fun x p s hp => by
        cases p with
        | nil =>
          rw [shiftTermVars, Term.subterm?] at hp
          exact Exists.intro (.var x) (And.intro rfl (Option.some.inj hp).symm)
        | cons _ _ =>
          rw [shiftTermVars, Term.subterm?] at hp; cases hp)
      (fun f args ih p s hp => by
        cases p with
        | nil =>
          rw [Term.subterm?] at hp
          exact Exists.intro (.app f args) (And.intro rfl (Option.some.inj hp).symm)
        | cons i q =>
          rw [shiftTermVars_app] at hp
          simp only [Term.subterm?, List.getElem?_map] at hp
          cases hi : args[i]? with
          | none => rw [hi] at hp; simp at hp
          | some a =>
            rw [hi] at hp; simp only [Option.map_some] at hp
            cases ih a (List.mem_of_getElem? hi) q s hp with | intro t0 ht0 =>
            exact Exists.intro t0 (And.intro (by simp [Term.subterm?, hi, ht0.1]) ht0.2))
      t
  have hsubst_shift : forall (t : Term F) (tau : Nat -> Term F),
      (shiftTermVars offset t).subst tau = t.subst (fun x => tau (x + offset)) := by
    intro t tau
    refine Term.ind (P := fun t => (shiftTermVars offset t).subst tau = t.subst (fun x => tau (x + offset)))
      (fun _ => rfl)
      (fun f args ih => by
        rw [shiftTermVars_app, Term.subst_app, Term.subst_app, List.map_map]
        congr 1; exact List.map_congr_left ih) t
  cases hsub rl2.lhs p0 s2 hs2 with | intro t0 ht0 =>
  have hnv0 : t0.isVar = false := by
    cases t0 with
    | var _ => rw [ht0.2, shiftTermVars] at hnv; cases hnv
    | app _ _ => rfl
  have heq_unif : rl1.lhs.subst mu = t0.subst (fun x => mu (x + offset)) := by
    have hu := hmgu.1
    rw [IsUnifier, ht0.2, hsubst_shift] at hu
    exact hu
  have htriv := h rl1 rl2 h1 h2 p0 t0 ht0.1 hnv0 mu (fun x => mu (x + offset)) heq_unif
  rw [hsubst_shift, hsubst_shift]
  exact htriv

/-! ## Section 4: Abstract Quasi-Commutation Framework (Lemmas 5-7 and Theorem 8) -/

/-- Relational composition `R1 . R2`. -/
def CompRel {alpha : Type} (R1 R2 : ARS alpha) : ARS alpha :=
  fun a c => exists b, R1 a b /\ R2 b c

/-- Relational union `R1 U R2`. -/
def UnionRel {alpha : Type} (R1 R2 : ARS alpha) : ARS alpha :=
  fun a b => R1 a b \/ R2 a b

/-- Relative rewrite relation `alpha/beta = ->*_beta . ->_alpha . ->*_beta` (Section 2, p. 212). -/
def RelStep {alpha : Type} (Ralpha Rbeta : ARS alpha) : ARS alpha :=
  fun a c => exists x y, RedStar Rbeta a x /\ Ralpha x y /\ RedStar Rbeta y c

/-- `Ralpha` quasi-commutes over `Rbeta` if `->_beta . ->_alpha <= ->_alpha . ->*`
where `-> = ->_alpha U ->_beta` (Section 2, p. 212). -/
def QuasiCommutes {alpha : Type} (Ralpha Rbeta : ARS alpha) : Prop :=
  forall a c, CompRel Rbeta Ralpha a c -> CompRel Ralpha (RedStar (UnionRel Ralpha Rbeta)) a c

/-- Element `a` is `R`-terminating (`SN` at `a`), formulated via accessibility of `R^-1`. -/
def TerminatingAt {alpha : Type} (R : ARS alpha) (a : alpha) : Prop :=
  Acc (fun y x => R x y) a

/-- `Noetherian R` holds iff every element is `TerminatingAt R`. -/
theorem noetherian_iff_forall_terminatingAt {alpha : Type} {R : ARS alpha} :
    Noetherian R <-> forall a, TerminatingAt R a :=
  Iff.intro (fun h a => h.apply a) (fun h => WellFounded.intro h)

/-- `S` is a rewrite strategy for ARS `A` if `->S <= ->+_A` and `NF(->S) = NF(A)` (p. 212). -/
def IsStrategy {alpha : Type} (A S : ARS alpha) : Prop :=
  (forall a b, S a b -> RedPlus A a b) /\ (forall a, IsNormalForm S a <-> IsNormalForm A a)

/-- `S` is a one-step strategy for ARS `A` if `->S <= ->A` and `NF(->S) = NF(A)` (p. 212). -/
def IsOneStepStrategy {alpha : Type} (A S : ARS alpha) : Prop :=
  (forall a b, S a b -> A a b) /\ (forall a, IsNormalForm S a <-> IsNormalForm A a)

/-- Every one-step strategy is a rewrite strategy. -/
theorem isStrategy_of_isOneStepStrategy {alpha : Type} {A S : ARS alpha}
    (h : IsOneStepStrategy A S) : IsStrategy A S :=
  And.intro (fun a b hs => RedPlus.single (h.1 a b hs)) h.2

/-- A strategy `S` is deterministic if `a S<- . ->S b` implies `a = b` (p. 212). -/
def IsDeterministic {alpha : Type} (S : ARS alpha) : Prop :=
  forall a b c, S a b -> S a c -> b = c

/-- Element `a` is `A`-normalizing if `a ->*_A b` for some `b in NF(A)` (p. 212). -/
def NormalizingAt {alpha : Type} (A : ARS alpha) (a : alpha) : Prop :=
  exists b, HasNormalForm A a b

/-- Strategy `S` is normalizing for `A` if every `A`-normalizing element is `S`-terminating (p. 212). -/
def IsNormalizing {alpha : Type} (A S : ARS alpha) : Prop :=
  forall a, NormalizingAt A a -> TerminatingAt S a

/-- Strategy `S` is hyper-normalizing for `A` if every `A`-normalizing element is
`S/A`-terminating (p. 212). -/
def IsHyperNormalizing {alpha : Type} (A S : ARS alpha) : Prop :=
  forall a, NormalizingAt A a -> TerminatingAt (RelStep S A) a

private theorem commute_beta_alphaStar {alpha : Type} {Ra Rb : ARS alpha}
    (h : forall a c, CompRel Rb Ra a c -> CompRel (RedStar Ra) (RedRefl Rb) a c) :
    forall {a b c : alpha}, Rb a b -> RedStar Ra b c -> CompRel (RedStar Ra) (RedRefl Rb) a c := by
  intro a b c hab hbc
  induction hbc with
  | refl => exact Exists.intro a (And.intro (RedStar.refl a) (Or.inr hab))
  | @tail y z _ hyz ih =>
    cases ih with | intro d hd =>
    rcases hd.2 with rfl | hdy
    . exact Exists.intro z (And.intro (RedStar.tail hd.1 hyz) (Or.inl rfl))
    . cases h d z (Exists.intro y (And.intro hdy hyz)) with | intro e he =>
      exact Exists.intro e (And.intro (RedStar.trans hd.1 he.1) he.2)

/-- **Lemma 5 (Hindley 1964; Hirokawa, Middeldorp, and Moser 2015, p. 212):**
If `->_beta . ->_alpha <= ->*_alpha . ->^=_beta`, then `(alpha U beta)* <= ->*_alpha . ->*_beta`. -/
theorem lemma5_commute_star {alpha : Type} {Ra Rb : ARS alpha}
    (h : forall a c, CompRel Rb Ra a c -> CompRel (RedStar Ra) (RedRefl Rb) a c) :
    forall {a c : alpha}, RedStar (UnionRel Ra Rb) a c -> CompRel (RedStar Ra) (RedStar Rb) a c := by
  intro a c hac
  refine RedStar.induction_head (P := fun x z => CompRel (RedStar Ra) (RedStar Rb) x z)
    (fun x => Exists.intro x (And.intro (RedStar.refl x) (RedStar.refl x)))
    (fun hxy _ ih => ?_) hac
  cases ih with | intro d hd =>
  rcases hxy with hxa | hxb
  . exact Exists.intro d (And.intro (RedStar.head hxa hd.1) hd.2)
  . cases commute_beta_alphaStar h hxb hd.1 with | intro e he =>
    exact Exists.intro e (And.intro he.1 (RedStar.trans (RedStar.of_redRefl he.2) hd.2))

private theorem quasiCommutes_star_beta {alpha : Type} {Ra Rb : ARS alpha}
    (hqc : QuasiCommutes Ra Rb) :
    forall {a b c : alpha}, RedStar Rb a b -> Ra b c ->
      CompRel Ra (RedStar (UnionRel Ra Rb)) a c := by
  intro a b c hab hbc
  refine RedStar.induction_head (P := fun x y => Ra y c -> CompRel Ra (RedStar (UnionRel Ra Rb)) x c)
    (fun _ hr => Exists.intro c (And.intro hr (RedStar.refl c)))
    (fun hstep _ ih hrc => by
      cases ih hrc with | intro d hd =>
      cases hqc _ d (Exists.intro _ (And.intro hstep hd.1)) with | intro e he =>
      exact Exists.intro e (And.intro he.1 (RedStar.trans he.2 hd.2)))
    hab hbc

private theorem terminatingAt_relStep_step {alpha : Type} {Ra Rb : ARS alpha} :
    forall {a b : alpha}, TerminatingAt (RelStep Ra Rb) a -> UnionRel Ra Rb a b ->
      TerminatingAt (RelStep Ra Rb) b := by
  intro a b ha hab
  rcases hab with hra | hrb
  . exact ha.inv (Exists.intro a (Exists.intro b (And.intro (RedStar.refl a) (And.intro hra (RedStar.refl b)))))
  . refine Acc.intro b fun c hbc => ?_
    cases hbc with | intro x hx =>
    cases hx with | intro y hy =>
    exact ha.inv (Exists.intro x (Exists.intro y (And.intro (RedStar.head hrb hy.1) hy.2)))

private theorem terminatingAt_relStep_star {alpha : Type} {Ra Rb : ARS alpha}
    {a b : alpha} (ha : TerminatingAt (RelStep Ra Rb) a) (hab : RedStar (UnionRel Ra Rb) a b) :
    TerminatingAt (RelStep Ra Rb) b := by
  induction hab with
  | refl => exact ha
  | tail _ hstep ih => exact terminatingAt_relStep_step ih hstep

/-- **Lemma 6 (Bachmair and Dershowitz 1986; Hirokawa, Middeldorp, and Moser 2015, p. 212):**
If `alpha` quasi-commutes over `beta`, then every `alpha`-terminating element is `alpha/beta`-terminating. -/
theorem lemma6_quasiCommute_terminating {alpha : Type} {Ra Rb : ARS alpha}
    (hqc : QuasiCommutes Ra Rb) :
    forall {a : alpha}, TerminatingAt Ra a -> TerminatingAt (RelStep Ra Rb) a := by
  intro a ha
  induction ha with
  | intro x _ ih =>
    refine Acc.intro x fun b hxb => ?_
    cases hxb with | intro u hu =>
    cases hu with | intro v hv =>
    cases quasiCommutes_star_beta hqc hv.1 hv.2.1 with | intro a0 ha0 =>
    have ha0_term := ih a0 ha0.1
    have hrest : RedStar (UnionRel Ra Rb) a0 b :=
      RedStar.trans ha0.2 (RedStar.mono (fun _ _ hr => Or.inr hr) hv.2.2)
    exact terminatingAt_relStep_star ha0_term hrest

private theorem terminatingAt_of_deterministic_hasNF {alpha : Type} {S : ARS alpha}
    (hdet : IsDeterministic S) {a b : alpha} (hab : RedStar S a b) (hnf : IsNormalForm S b) :
    TerminatingAt S a := by
  refine RedStar.induction_head (P := fun x z => IsNormalForm S z -> TerminatingAt S x)
    (fun y hny => Acc.intro y fun z hyz => False.elim (hny z hyz))
    (fun hxy _ ih hnz => Acc.intro _ fun z hxz => by
      have heq : z = _ := hdet _ _ _ hxz hxy
      rw [heq]; exact ih hnz)
    hab hnf

/-- **Lemma 7 (Hirokawa, Middeldorp, and Moser 2015, p. 212):**
A deterministic rewrite strategy `S` for `A` is normalizing if there is an ARS `B` with
`->*_A <= ->*_S . ->*_B` and `NF(A) <= NF(B^-1)`. -/
theorem lemma7_normalizing_of_factorization {alpha : Type} {A S B : ARS alpha}
    (hstrat : IsStrategy A S) (hdet : IsDeterministic S)
    (hsub : forall a c, RedStar A a c -> CompRel (RedStar S) (RedStar B) a c)
    (hnf : forall b, IsNormalForm A b -> IsNormalForm (fun x y => B y x) b) :
    IsNormalizing A S := by
  intro a hnorm
  cases hnorm with | intro b hb =>
  cases hsub a b hb.1 with | intro c hc =>
  have hcb : c = b := by
    cases hc.2 with
    | refl => rfl
    | @tail y _ _ hyb => exact False.elim (hnf b hb.2 y hyb)
  subst hcb
  exact terminatingAt_of_deterministic_hasNF hdet hc.1 ((hstrat.2 c).mpr hb.2)

/-- **Theorem 8 (Hirokawa, Middeldorp, and Moser 2015, p. 212):**
A normalizing rewrite strategy `S` for `A` is hyper-normalizing if `S` quasi-commutes over `A`. -/
theorem theorem8_hyperNormalizing_of_quasiCommute {alpha : Type} {A S : ARS alpha}
    (_hstrat : IsStrategy A S) (hnorm : IsNormalizing A S) (hqc : QuasiCommutes S A) :
    IsHyperNormalizing A S :=
  fun a ha => lemma6_quasiCommute_terminating hqc (hnorm a ha)

end PNP.HirokawaMiddeldorp15
