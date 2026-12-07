/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Order.FixedPoints

/-!
# Normal Logic Programs, Unfounded Sets, and the Well-Founded Operator `W_P` (VGRS 1991)

This module formalizes the foundational syntax, three-valued partial interpretations, unfounded
sets, greatest unfounded set `GUS(P, I)`, well-founded operator `W_P`, and well-founded model
`WFS(P)` of Allen Van Gelder, Kenneth A. Ross, and John S. Schlipf, *"The well-founded semantics
for general logic programs"*, *Journal of the ACM* **38**(3):619–649 (July 1991),
`doi:10.1145/116825.116838` (preliminary version in PODS 1988).

## Contents

1. **Ground Normal Logic Programs (`NormalRule A`, `NormalProg A`):**
   - Ground rules `head ← pos₁, ..., pos_m, ¬neg₁, ..., ¬neg_k` over a finite Herbrand base `A`
     (`[Fintype A] [DecidableEq A]`).
2. **Three-Valued Partial Interpretations (`RawInterp A`, `PartialInterp A`):**
   - `RawInterp A` packages a pair `(t, f)` of finite sets of atoms under the information
     (knowledge) ordering `I₁ ≤ I₂ ↔ I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f`, with bottom element `⊥ = (∅, ∅)`.
   - `PartialInterp A` enforces consistency (`Disjoint t f`), with `IsTotal`, `ofTotal`, and the
     strict cardinality measure `infoCard I := |I.t| + |I.f| ≤ |A|`.
3. **Immediate Consequence `T_P(I)` and Greatest Unfounded Set `GUS(P, I)`:**
   - `TP P I` collects heads of rules whose bodies are satisfied under `I`.
   - `IsUnfounded P I U` formalizes VGRS 1991 Definition 3.1; finite-union closure
     (`isUnfounded_union`, `isUnfounded_biUnion`) constructs `GUS P I` as the union of all
     unfounded sets (`isUnfounded_GUS`, `subset_GUS_of_isUnfounded`, `GUS_mono`).
   - A fast monotone closure `foundedClosure P I := (foundedStep P I)^[|A|] ∅` computes the exact
     complement (`GUS_eq_sdiff_foundedClosure`), giving polynomial-time `GUS` evaluation.
4. **The Well-Founded Operator `W_P` and Well-Founded Model `WFS(P)`:**
   - `WPRaw P I := (TPRaw P I, GUSRaw P I)` is unconditionally monotone in the information order
     (`WPRaw_mono`).
   - Exact consistency boundary: an arbitrary consistent interpretation containing self-supported
     atoms can fail consistency under one step of `WPRaw` (`WPRaw_not_consistent_on_self_loop`,
     matching VGRS 1991's foundedness condition), while every iterate `(WPRaw P)^[k] ⊥` along
     the Kleene chain from `⊥` is consistent (`wpRawIter_isConsistent`, VGRS 1991 Lemma 3.2) and
     every interpretation `I` with `Disjoint I.t (GUS P I)` or `I ≤ WFS P` preserves consistency
     (`disjoint_TP_GUS_of_founded`, `disjoint_TP_GUS_of_le_WFS`).
   - Finite convergence within `|A|` iterations yields the unique least fixed point
     `WFS P : PartialInterp A` (`WFS_isFixedPt`, `WFS_le_of_prefix`, `WFS_unique_lfp`), together
     with supportedness, unfounded completeness, and three-valued model soundness.

## Prior Art Credit

- A. Van Gelder, K. A. Ross, and J. S. Schlipf, *"Unfounded sets and well-founded semantics for
  general logic programs"*, PODS 1988, and *J. ACM* **38**(3):619–649 (1991),
  `doi:10.1145/116825.116838`.
- M. Fitting, *"A Kripke–Kleene semantics for logic programs"*, *J. Logic Programming*
  **2**(4):295–312 (1985); T. C. Przymusinski, *"The well-founded semantics coincides with the
  three-valued stable semantics"*, *Fundamenta Informaticae* **13**(4):445–463 (1990).
- Prior mechanizations of logic-programming, Datalog, and answer-set semantics exist in Coq,
  Isabelle/HOL, and Lean. This module provides a self-contained, executable finite-Herbrand
  development in Lean 4.
-/

namespace PNP.VGRS91NormalLogicProgCore

/-! ## Section 1: Ground Normal Logic Programs -/

/-- A ground normal logic-programming rule `head ← pos₁, ..., pos_m, ¬neg₁, ..., ¬neg_k`. -/
structure NormalRule (A : Type) where
  -- Head atom derived when the body is satisfied.
  head : A
  -- Positive body atoms required to be true.
  pos : List A
  -- Negative body atoms required to be false.
  neg : List A
  deriving DecidableEq, Repr

/-- A finite ground normal logic program over Herbrand base `A`. -/
abbrev NormalProg (A : Type) := List (NormalRule A)

/-- Convenience constructor for a positive fact `a ←`. -/
def NormalRule.fact {A : Type} (a : A) : NormalRule A :=
  ⟨a, [], []⟩

/-- Convenience constructor for a normal rule `a ← pos, ¬neg`. -/
def NormalRule.mkRule {A : Type} (a : A) (pos neg : List A) : NormalRule A :=
  ⟨a, pos, neg⟩

/-! ## Section 2: Raw and Consistent Three-Valued Partial Interpretations -/

/-- An unrestricted pair `(t, f)` of finite atom sets representing candidate true and false
truth assignments under the information (knowledge) ordering `t₁ ⊆ t₂ ∧ f₁ ⊆ f₂`. -/
@[ext]
structure RawInterp (A : Type) [DecidableEq A] where
  -- Atoms assigned `true`.
  t : Finset A
  -- Atoms assigned `false`.
  f : Finset A

namespace RawInterp

variable {A : Type} [DecidableEq A]

/-- Information (knowledge) partial order on `RawInterp A`:
`I₁ ≤ I₂ ↔ I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f`. -/
instance : PartialOrder (RawInterp A) where
  le I₁ I₂ := I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ :=
    RawInterp.ext (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₁.2 h₂.2)

/-- Characterization of the information ordering on `RawInterp A`. -/
theorem le_iff (I₁ I₂ : RawInterp A) :
    I₁ ≤ I₂ ↔ I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f := Iff.rfl

/-- Decidable equality on `RawInterp A`. -/
instance : DecidableEq (RawInterp A) := fun I₁ I₂ =>
  if ht : I₁.t = I₂.t then
    if hf : I₁.f = I₂.f then
      isTrue (RawInterp.ext ht hf)
    else
      isFalse (fun h => hf (congrArg RawInterp.f h))
  else
    isFalse (fun h => ht (congrArg RawInterp.t h))

/-- Decidable information ordering on `RawInterp A`. -/
instance : DecidableRel ((· ≤ ·) : RawInterp A → RawInterp A → Prop) :=
  fun I₁ I₂ => inferInstanceAs (Decidable (I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f))

/-- The least-informative (all-unknown) interpretation `(∅, ∅)`. -/
def bot : RawInterp A := ⟨∅, ∅⟩

/-- `bot` is below every `RawInterp A` in the information ordering. -/
theorem bot_le (I : RawInterp A) : bot ≤ I :=
  ⟨Finset.empty_subset _, Finset.empty_subset _⟩

/-- Consistency predicate: no atom is simultaneously true and false. -/
def IsConsistent (I : RawInterp A) : Prop := Disjoint I.t I.f

/-- Consistency is decidable. -/
instance (I : RawInterp A) : Decidable I.IsConsistent :=
  inferInstanceAs (Decidable (Disjoint I.t I.f))

/-- Consistency is downward-closed in the information ordering. -/
theorem isConsistent_of_le {I₁ I₂ : RawInterp A} (hle : I₁ ≤ I₂) (hc : I₂.IsConsistent) :
    I₁.IsConsistent :=
  Disjoint.mono hle.1 hle.2 hc

/-- `bot` is consistent. -/
theorem bot_isConsistent : (bot : RawInterp A).IsConsistent :=
  Finset.disjoint_empty_left ∅

/-- Total number of truth assignments `|t| + |f|`. -/
def infoCard (I : RawInterp A) : ℕ := I.t.card + I.f.card

/-- `infoCard` is monotone in the information ordering. -/
theorem infoCard_mono {I₁ I₂ : RawInterp A} (h : I₁ ≤ I₂) :
    I₁.infoCard ≤ I₂.infoCard :=
  Nat.add_le_add (Finset.card_le_card h.1) (Finset.card_le_card h.2)

/-- Strict increase in the information ordering strictly increases `infoCard`. -/
theorem infoCard_lt_of_lt {I₁ I₂ : RawInterp A} (h : I₁ < I₂) :
    I₁.infoCard < I₂.infoCard := by
  have hle : I₁ ≤ I₂ := le_of_lt h
  have hne : I₁ ≠ I₂ := ne_of_lt h
  by_cases ht : I₁.t = I₂.t
  · have hf_ne : I₁.f ≠ I₂.f := fun hf => hne (RawInterp.ext ht hf)
    have hf_ss : I₁.f ⊂ I₂.f := Finset.ssubset_iff_subset_ne.mpr ⟨hle.2, hf_ne⟩
    unfold infoCard
    rw [ht]
    exact Nat.add_lt_add_left (Finset.card_lt_card hf_ss) _
  · have ht_ss : I₁.t ⊂ I₂.t := Finset.ssubset_iff_subset_ne.mpr ⟨hle.1, ht⟩
    unfold infoCard
    exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card ht_ss) (Finset.card_le_card hle.2)

/-- Any consistent `RawInterp A` decides at most `|A|` atoms. -/
theorem infoCard_le_card_of_consistent [Fintype A] {I : RawInterp A} (hc : I.IsConsistent) :
    I.infoCard ≤ Fintype.card A := by
  unfold infoCard
  rw [← Finset.card_union_of_disjoint hc]
  exact Finset.card_le_univ (I.t ∪ I.f)

end RawInterp

/-- A consistent three-valued partial interpretation `I = (t, f)` over Herbrand base `A`,
with `Disjoint t f`. Atoms outside `t ∪ f` are unknown (undefined). -/
@[ext]
structure PartialInterp (A : Type) [DecidableEq A] where
  -- Atoms assigned truth value `true`.
  t : Finset A
  -- Atoms assigned truth value `false`.
  f : Finset A
  -- Consistency invariant: `t ∩ f = ∅`.
  disjoint : Disjoint t f

namespace PartialInterp

variable {A : Type} [DecidableEq A]

/-- Forget the consistency proof to obtain the underlying `RawInterp A`. -/
def toRaw (I : PartialInterp A) : RawInterp A := ⟨I.t, I.f⟩

/-- Promote a consistent `RawInterp A` to a `PartialInterp A`. -/
def ofRaw (I : RawInterp A) (h : I.IsConsistent) : PartialInterp A :=
  ⟨I.t, I.f, h⟩

/-- `toRaw (ofRaw I h) = I`. -/
@[simp] theorem toRaw_ofRaw (I : RawInterp A) (h : I.IsConsistent) :
    (ofRaw I h).toRaw = I := rfl

/-- `toRaw` is injective. -/
theorem toRaw_injective : Function.Injective (toRaw : PartialInterp A → RawInterp A) := by
  intro I₁ I₂ h
  exact PartialInterp.ext (congrArg RawInterp.t h) (congrArg RawInterp.f h)

/-- Information (knowledge) ordering on `PartialInterp A`:
`I₁ ≤ I₂ ↔ I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f`. -/
instance : PartialOrder (PartialInterp A) where
  le I₁ I₂ := I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ :=
    PartialInterp.ext (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₁.2 h₂.2)

/-- Characterization of the information ordering on `PartialInterp A`. -/
theorem le_iff (I₁ I₂ : PartialInterp A) :
    I₁ ≤ I₂ ↔ I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f := Iff.rfl

/-- `toRaw` reflects and preserves the information ordering. -/
theorem toRaw_le_iff (I₁ I₂ : PartialInterp A) :
    I₁.toRaw ≤ I₂.toRaw ↔ I₁ ≤ I₂ := Iff.rfl

/-- Decidable equality on `PartialInterp A`. -/
instance : DecidableEq (PartialInterp A) := fun I₁ I₂ =>
  if ht : I₁.t = I₂.t then
    if hf : I₁.f = I₂.f then
      isTrue (PartialInterp.ext ht hf)
    else
      isFalse (fun h => hf (congrArg PartialInterp.f h))
  else
    isFalse (fun h => ht (congrArg PartialInterp.t h))

/-- Decidable information order on `PartialInterp A`. -/
instance : DecidableRel ((· ≤ ·) : PartialInterp A → PartialInterp A → Prop) :=
  fun I₁ I₂ => inferInstanceAs (Decidable (I₁.t ⊆ I₂.t ∧ I₁.f ⊆ I₂.f))

/-- The least-informative (all-unknown) partial interpretation `(∅, ∅)`. -/
def bot : PartialInterp A where
  t := ∅
  f := ∅
  disjoint := Finset.disjoint_empty_left ∅

/-- `bot` is the bottom element in the information ordering. -/
theorem bot_le (I : PartialInterp A) : bot ≤ I :=
  ⟨Finset.empty_subset _, Finset.empty_subset _⟩

/-- Information cardinality `|I.t| + |I.f|`. -/
def infoCard (I : PartialInterp A) : ℕ := I.t.card + I.f.card

/-- Every partial interpretation decides at most `|A|` atoms. -/
theorem infoCard_le_card [Fintype A] (I : PartialInterp A) :
    I.infoCard ≤ Fintype.card A :=
  RawInterp.infoCard_le_card_of_consistent (I := I.toRaw) I.disjoint

/-- Set of unknown (undefined) atoms in `I`: `univ \ (I.t ∪ I.f)`. -/
def unknown [Fintype A] (I : PartialInterp A) : Finset A :=
  Finset.univ \ (I.t ∪ I.f)

/-- Membership characterization of `I.unknown`. -/
theorem mem_unknown_iff [Fintype A] (I : PartialInterp A) (a : A) :
    a ∈ I.unknown ↔ a ∉ I.t ∧ a ∉ I.f := by
  simp [unknown]

/-- A partial interpretation `I` is two-valued total iff `I.t ∪ I.f = Finset.univ`. -/
def IsTotal [Fintype A] (I : PartialInterp A) : Prop :=
  I.t ∪ I.f = Finset.univ

/-- Decidability of `IsTotal`. -/
instance [Fintype A] (I : PartialInterp A) : Decidable I.IsTotal :=
  inferInstanceAs (Decidable (I.t ∪ I.f = Finset.univ))

/-- `I.IsTotal` iff `I.unknown = ∅`. -/
theorem isTotal_iff_unknown_eq_empty [Fintype A] (I : PartialInterp A) :
    I.IsTotal ↔ I.unknown = ∅ := by
  unfold IsTotal unknown
  constructor
  · intro h
    rw [h, Finset.sdiff_self]
  · intro h
    ext a
    simp only [Finset.mem_univ, iff_true]
    by_contra hna
    have : a ∈ Finset.univ \ (I.t ∪ I.f) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hna⟩
    rw [h] at this
    exact Finset.notMem_empty a this

/-- Total two-valued interpretation `(M, univ \ M)` determined by truth set `M`. -/
def ofTotal [Fintype A] (M : Finset A) : PartialInterp A where
  t := M
  f := Finset.univ \ M
  disjoint := Finset.disjoint_sdiff

/-- `ofTotal M` is always two-valued total. -/
theorem ofTotal_isTotal [Fintype A] (M : Finset A) : (ofTotal M).IsTotal := by
  unfold IsTotal ofTotal
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
  exact em (a ∈ M)

/-- Every two-valued total interpretation `I` equals `ofTotal I.t`. -/
theorem eq_ofTotal_of_isTotal [Fintype A] {I : PartialInterp A} (h : I.IsTotal) :
    I = ofTotal I.t := by
  ext a
  · rfl
  · simp only [ofTotal, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hf ht
      exact Finset.disjoint_left.mp I.disjoint ht hf
    · intro hnt
      have hun : a ∈ I.t ∪ I.f := by rw [h]; exact Finset.mem_univ a
      rcases Finset.mem_union.mp hun with ht | hf
      · exact (hnt ht).elim
      · exact hf

/-- `I ≤ ofTotal M` iff `I.t ⊆ M` and `Disjoint M I.f`. -/
theorem le_ofTotal_iff [Fintype A] (I : PartialInterp A) (M : Finset A) :
    I ≤ ofTotal M ↔ I.t ⊆ M ∧ Disjoint M I.f := by
  simp only [le_iff, ofTotal]
  constructor
  · rintro ⟨ht, hf⟩
    refine ⟨ht, Finset.disjoint_left.mpr fun a haM haF => ?_⟩
    exact (Finset.mem_sdiff.mp (hf haF)).2 haM
  · rintro ⟨ht, hdisj⟩
    refine ⟨ht, fun a haF => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩⟩
    intro haM
    exact Finset.disjoint_left.mp hdisj haM haF

/-- Two-valued total interpretations are maximal in the information ordering. -/
theorem eq_of_isTotal_le [Fintype A] {I J : PartialInterp A} (htot : I.IsTotal) (hle : I ≤ J) :
    I = J := by
  apply le_antisymm hle
  constructor
  · intro a haJt
    have hun : a ∈ I.t ∪ I.f := by rw [htot]; exact Finset.mem_univ a
    rcases Finset.mem_union.mp hun with haIt | haIf
    · exact haIt
    · exact (Finset.disjoint_left.mp J.disjoint haJt (hle.2 haIf)).elim
  · intro a haJf
    have hun : a ∈ I.t ∪ I.f := by rw [htot]; exact Finset.mem_univ a
    rcases Finset.mem_union.mp hun with haIt | haIf
    · exact (Finset.disjoint_left.mp J.disjoint (hle.1 haIt) haJf).elim
    · exact haIf

end PartialInterp

/-! ## Section 3: Rule Firing, Body Falsification, and Immediate Consequence `T_P` -/

section Operators

variable {A : Type} [DecidableEq A]

/-- A rule's body is satisfied under `I : RawInterp A` iff all positive body atoms lie in `I.t`
and all negative body atoms lie in `I.f`. -/
def RuleBodyTrueRaw (I : RawInterp A) (r : NormalRule A) : Prop :=
  (∀ b ∈ r.pos, b ∈ I.t) ∧ (∀ c ∈ r.neg, c ∈ I.f)

/-- Decidability of `RuleBodyTrueRaw`. -/
instance (I : RawInterp A) (r : NormalRule A) : Decidable (RuleBodyTrueRaw I r) :=
  inferInstanceAs (Decidable ((∀ b ∈ r.pos, b ∈ I.t) ∧ (∀ c ∈ r.neg, c ∈ I.f)))

/-- A rule's body is falsified under `I : RawInterp A` iff some positive body atom lies in `I.f`
or some negative body atom lies in `I.t`. -/
def RuleBodyFalseRaw (I : RawInterp A) (r : NormalRule A) : Prop :=
  (∃ b ∈ r.pos, b ∈ I.f) ∨ (∃ c ∈ r.neg, c ∈ I.t)

/-- Decidability of `RuleBodyFalseRaw`. -/
instance (I : RawInterp A) (r : NormalRule A) : Decidable (RuleBodyFalseRaw I r) :=
  inferInstanceAs (Decidable ((∃ b ∈ r.pos, b ∈ I.f) ∨ (∃ c ∈ r.neg, c ∈ I.t)))

/-- A rule's body is satisfied under `I : PartialInterp A`. -/
def RuleBodyTrue (I : PartialInterp A) (r : NormalRule A) : Prop :=
  RuleBodyTrueRaw I.toRaw r

/-- Decidability of `RuleBodyTrue`. -/
instance (I : PartialInterp A) (r : NormalRule A) : Decidable (RuleBodyTrue I r) :=
  inferInstanceAs (Decidable (RuleBodyTrueRaw I.toRaw r))

/-- A rule's body is falsified under `I : PartialInterp A`. -/
def RuleBodyFalse (I : PartialInterp A) (r : NormalRule A) : Prop :=
  RuleBodyFalseRaw I.toRaw r

/-- Decidability of `RuleBodyFalse`. -/
instance (I : PartialInterp A) (r : NormalRule A) : Decidable (RuleBodyFalse I r) :=
  inferInstanceAs (Decidable (RuleBodyFalseRaw I.toRaw r))

/-- Under any consistent `RawInterp A`, no rule body is simultaneously true and false. -/
theorem not_ruleBodyTrueRaw_and_false {I : RawInterp A} (hc : I.IsConsistent)
    {r : NormalRule A} (ht : RuleBodyTrueRaw I r) (hf : RuleBodyFalseRaw I r) : False := by
  rcases hf with ⟨b, hb, hbf⟩ | ⟨c, hc', hct⟩
  · exact Finset.disjoint_left.mp hc (ht.1 b hb) hbf
  · exact Finset.disjoint_left.mp hc hct (ht.2 c hc')

/-- Under any `PartialInterp A`, no rule body is simultaneously true and false. -/
theorem not_ruleBodyTrue_and_false {I : PartialInterp A} {r : NormalRule A}
    (ht : RuleBodyTrue I r) (hf : RuleBodyFalse I r) : False :=
  not_ruleBodyTrueRaw_and_false (I := I.toRaw) I.disjoint ht hf

/-- `RuleBodyTrueRaw` is monotone in the information ordering. -/
theorem ruleBodyTrueRaw_mono {I₁ I₂ : RawInterp A} (h : I₁ ≤ I₂) {r : NormalRule A}
    (ht : RuleBodyTrueRaw I₁ r) : RuleBodyTrueRaw I₂ r :=
  ⟨fun b hb => h.1 (ht.1 b hb), fun c hc => h.2 (ht.2 c hc)⟩

/-- `RuleBodyFalseRaw` is monotone in the information ordering. -/
theorem ruleBodyFalseRaw_mono {I₁ I₂ : RawInterp A} (h : I₁ ≤ I₂) {r : NormalRule A}
    (hf : RuleBodyFalseRaw I₁ r) : RuleBodyFalseRaw I₂ r := by
  rcases hf with ⟨b, hb, hbf⟩ | ⟨c, hc, hct⟩
  · exact Or.inl ⟨b, hb, h.2 hbf⟩
  · exact Or.inr ⟨c, hc, h.1 hct⟩

/-- Immediate consequence operator `TPRaw P I` on `RawInterp A`. -/
def TPRaw (P : NormalProg A) (I : RawInterp A) : Finset A :=
  (P.filter (fun r => decide (RuleBodyTrueRaw I r))).map NormalRule.head |>.toFinset

/-- Immediate consequence operator `TP P I` on `PartialInterp A`. -/
def TP (P : NormalProg A) (I : PartialInterp A) : Finset A :=
  TPRaw P I.toRaw

/-- Membership characterization for `TPRaw P I`. -/
theorem mem_TPRaw_iff (P : NormalProg A) (I : RawInterp A) (a : A) :
    a ∈ TPRaw P I ↔ ∃ r ∈ P, r.head = a ∧ RuleBodyTrueRaw I r := by
  simp only [TPRaw, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hrP, hrt⟩, rfl⟩
    exact ⟨r, hrP, rfl, hrt⟩
  · rintro ⟨r, hrP, rfl, hrt⟩
    exact ⟨r, ⟨hrP, hrt⟩, rfl⟩

/-- Membership characterization for `TP P I`. -/
theorem mem_TP_iff (P : NormalProg A) (I : PartialInterp A) (a : A) :
    a ∈ TP P I ↔ ∃ r ∈ P, r.head = a ∧ RuleBodyTrue I r :=
  mem_TPRaw_iff P I.toRaw a

/-- `TPRaw` is monotone in the information ordering. -/
theorem TPRaw_mono (P : NormalProg A) {I₁ I₂ : RawInterp A} (h : I₁ ≤ I₂) :
    TPRaw P I₁ ⊆ TPRaw P I₂ := by
  intro a ha
  rw [mem_TPRaw_iff] at ha ⊢
  rcases ha with ⟨r, hrP, rfl, hrt⟩
  exact ⟨r, hrP, rfl, ruleBodyTrueRaw_mono h hrt⟩

/-- `TP` is monotone in the information ordering. -/
theorem TP_mono (P : NormalProg A) {I₁ I₂ : PartialInterp A} (h : I₁ ≤ I₂) :
    TP P I₁ ⊆ TP P I₂ :=
  TPRaw_mono P h

/-! ## Section 4: Unfounded Sets and the Greatest Unfounded Set `GUS(P, I)` -/

/-- Van Gelder–Ross–Schlipf (1991, Definition 3.1) on `RawInterp A`:
`U` is an **unfounded set** of `P` with respect to `I` iff every rule `r ∈ P` deriving an atom
`a ∈ U` is either falsified by `I` or has a positive subgoal in `U`. -/
def IsUnfoundedRaw (P : NormalProg A) (I : RawInterp A) (U : Finset A) : Prop :=
  ∀ a ∈ U, ∀ r ∈ P, r.head = a → RuleBodyFalseRaw I r ∨ ∃ b ∈ r.pos, b ∈ U

/-- Decidability of `IsUnfoundedRaw`. -/
instance (P : NormalProg A) (I : RawInterp A) (U : Finset A) :
    Decidable (IsUnfoundedRaw P I U) :=
  inferInstanceAs
    (Decidable (∀ a ∈ U, ∀ r ∈ P, r.head = a → RuleBodyFalseRaw I r ∨ ∃ b ∈ r.pos, b ∈ U))

/-- Unfounded set predicate on consistent partial interpretations `PartialInterp A`. -/
def IsUnfounded (P : NormalProg A) (I : PartialInterp A) (U : Finset A) : Prop :=
  IsUnfoundedRaw P I.toRaw U

/-- Decidability of `IsUnfounded`. -/
instance (P : NormalProg A) (I : PartialInterp A) (U : Finset A) :
    Decidable (IsUnfounded P I U) :=
  inferInstanceAs (Decidable (IsUnfoundedRaw P I.toRaw U))

/-- The empty set is unfounded with respect to any `P` and `I`. -/
theorem isUnfoundedRaw_empty (P : NormalProg A) (I : RawInterp A) :
    IsUnfoundedRaw P I ∅ := by
  intro a ha
  exact (Finset.notMem_empty a ha).elim

/-- The empty set is unfounded with respect to any consistent `I`. -/
theorem isUnfounded_empty (P : NormalProg A) (I : PartialInterp A) :
    IsUnfounded P I ∅ :=
  isUnfoundedRaw_empty P I.toRaw

/-- Closure of unfounded sets under binary union (VGRS 1991, Lemma 3.1). -/
theorem isUnfoundedRaw_union {P : NormalProg A} {I : RawInterp A} {U₁ U₂ : Finset A}
    (h₁ : IsUnfoundedRaw P I U₁) (h₂ : IsUnfoundedRaw P I U₂) :
    IsUnfoundedRaw P I (U₁ ∪ U₂) := by
  intro a ha r hrP hhead
  rcases Finset.mem_union.mp ha with ha₁ | ha₂
  · rcases h₁ a ha₁ r hrP hhead with hfalse | ⟨b, hb, hbU⟩
    · exact Or.inl hfalse
    · exact Or.inr ⟨b, hb, Finset.mem_union_left U₂ hbU⟩
  · rcases h₂ a ha₂ r hrP hhead with hfalse | ⟨b, hb, hbU⟩
    · exact Or.inl hfalse
    · exact Or.inr ⟨b, hb, Finset.mem_union_right U₁ hbU⟩

/-- Closure of unfounded sets under binary union on `PartialInterp A`. -/
theorem isUnfounded_union {P : NormalProg A} {I : PartialInterp A} {U₁ U₂ : Finset A}
    (h₁ : IsUnfounded P I U₁) (h₂ : IsUnfounded P I U₂) :
    IsUnfounded P I (U₁ ∪ U₂) :=
  isUnfoundedRaw_union h₁ h₂

/-- Closure of unfounded sets under arbitrary finite indexed unions. -/
theorem isUnfoundedRaw_biUnion {ι : Type} [DecidableEq ι] {P : NormalProg A} {I : RawInterp A}
    (S : Finset ι) (f : ι → Finset A) (hf : ∀ i ∈ S, IsUnfoundedRaw P I (f i)) :
    IsUnfoundedRaw P I (S.biUnion f) := by
  intro a ha r hrP hhead
  rcases Finset.mem_biUnion.mp ha with ⟨i, hiS, hai⟩
  rcases hf i hiS a hai r hrP hhead with hfalse | ⟨b, hb, hbi⟩
  · exact Or.inl hfalse
  · exact Or.inr ⟨b, hb, Finset.mem_biUnion.mpr ⟨i, hiS, hbi⟩⟩

/-- Closure of unfounded sets under finite indexed unions on `PartialInterp A`. -/
theorem isUnfounded_biUnion {ι : Type} [DecidableEq ι] {P : NormalProg A} {I : PartialInterp A}
    (S : Finset ι) (f : ι → Finset A) (hf : ∀ i ∈ S, IsUnfounded P I (f i)) :
    IsUnfounded P I (S.biUnion f) :=
  isUnfoundedRaw_biUnion S f hf

/-- Unfoundedness is monotone in the interpretation under the information ordering. -/
theorem isUnfoundedRaw_mono_interp {P : NormalProg A} {I₁ I₂ : RawInterp A} (h : I₁ ≤ I₂)
    {U : Finset A} (hU : IsUnfoundedRaw P I₁ U) : IsUnfoundedRaw P I₂ U := by
  intro a ha r hrP hhead
  rcases hU a ha r hrP hhead with hfalse | hpos
  · exact Or.inl (ruleBodyFalseRaw_mono h hfalse)
  · exact Or.inr hpos

/-- Unfoundedness is monotone on `PartialInterp A`. -/
theorem isUnfounded_mono_interp {P : NormalProg A} {I₁ I₂ : PartialInterp A} (h : I₁ ≤ I₂)
    {U : Finset A} (hU : IsUnfounded P I₁ U) : IsUnfounded P I₂ U :=
  isUnfoundedRaw_mono_interp h hU

/-- If `I` is consistent and `Disjoint I.t U` for an unfounded set `U`, then `Disjoint (TP P I) U`. -/
theorem disjoint_TP_of_isUnfounded {P : NormalProg A} {I : PartialInterp A} {U : Finset A}
    (hU : IsUnfounded P I U) (hIt : Disjoint I.t U) :
    Disjoint (TP P I) U := by
  refine Finset.disjoint_left.mpr fun a haT haU => ?_
  rw [mem_TP_iff] at haT
  rcases haT with ⟨r, hrP, hhead, htrue⟩
  rcases hU a haU r hrP hhead with hfalse | ⟨b, hb, hbU⟩
  · exact not_ruleBodyTrue_and_false htrue hfalse
  · exact Finset.disjoint_left.mp hIt (htrue.1 b hb) hbU

/-- One positive-derivation step using rules not falsified by `I : RawInterp A`. -/
def foundedStepRaw (P : NormalProg A) (I : RawInterp A) (S : Finset A) : Finset A :=
  (P.filter (fun r => !decide (RuleBodyFalseRaw I r) && r.pos.all (fun b => decide (b ∈ S)))).map
    NormalRule.head |>.toFinset

/-- Membership characterization for `foundedStepRaw`. -/
theorem mem_foundedStepRaw_iff (P : NormalProg A) (I : RawInterp A) (S : Finset A) (a : A) :
    a ∈ foundedStepRaw P I S ↔
      ∃ r ∈ P, r.head = a ∧ ¬ RuleBodyFalseRaw I r ∧ ∀ b ∈ r.pos, b ∈ S := by
  simp only [foundedStepRaw, List.mem_toFinset, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hrP, hnf, hpos⟩, rfl⟩
    exact ⟨r, hrP, rfl, hnf, hpos⟩
  · rintro ⟨r, hrP, rfl, hnf, hpos⟩
    exact ⟨r, ⟨hrP, hnf, hpos⟩, rfl⟩

/-- `foundedStepRaw P I` is monotone in `S`. -/
theorem foundedStepRaw_mono (P : NormalProg A) (I : RawInterp A) {S₁ S₂ : Finset A}
    (h : S₁ ⊆ S₂) : foundedStepRaw P I S₁ ⊆ foundedStepRaw P I S₂ := by
  intro a ha
  rw [mem_foundedStepRaw_iff] at ha ⊢
  rcases ha with ⟨r, hrP, rfl, hnf, hpos⟩
  exact ⟨r, hrP, rfl, hnf, fun b hb => h (hpos b hb)⟩

/-! ## Section 5: Constructive Greatest Unfounded Set and Polynomial-Time Closure -/

section FiniteBase

variable [Fintype A]

/-- The **Greatest Unfounded Set** `GUSRaw P I` defined directly via VGRS 1991 Lemma 3.1 as
the union of all unfounded subsets of `A`. -/
def GUSRaw (P : NormalProg A) (I : RawInterp A) : Finset A :=
  ((Finset.univ : Finset A).powerset.filter (fun U => decide (IsUnfoundedRaw P I U))).biUnion id

/-- The **Greatest Unfounded Set** `GUS P I` on `PartialInterp A`. -/
def GUS (P : NormalProg A) (I : PartialInterp A) : Finset A :=
  GUSRaw P I.toRaw

/-- `GUSRaw P I` is itself an unfounded set with respect to `I`. -/
theorem isUnfoundedRaw_GUSRaw (P : NormalProg A) (I : RawInterp A) :
    IsUnfoundedRaw P I (GUSRaw P I) := by
  unfold GUSRaw
  refine isUnfoundedRaw_biUnion _ id ?_
  intro U hU
  simp only [Finset.mem_filter, decide_eq_true_eq] at hU
  exact hU.2

/-- `GUS P I` is an unfounded set with respect to `I`. -/
theorem isUnfounded_GUS (P : NormalProg A) (I : PartialInterp A) :
    IsUnfounded P I (GUS P I) :=
  isUnfoundedRaw_GUSRaw P I.toRaw

/-- Every unfounded set `U` is a subset of `GUSRaw P I`. -/
theorem subset_GUSRaw_of_isUnfoundedRaw {P : NormalProg A} {I : RawInterp A} {U : Finset A}
    (hU : IsUnfoundedRaw P I U) : U ⊆ GUSRaw P I := by
  intro a ha
  unfold GUSRaw
  refine Finset.mem_biUnion.mpr ⟨U, ?_, ha⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, decide_eq_true_eq]
  exact ⟨Finset.subset_univ U, hU⟩

/-- Maximality of `GUS P I`: every unfounded set `U` is contained in `GUS P I`. -/
theorem subset_GUS_of_isUnfounded {P : NormalProg A} {I : PartialInterp A} {U : Finset A}
    (hU : IsUnfounded P I U) : U ⊆ GUS P I :=
  subset_GUSRaw_of_isUnfoundedRaw hU

/-- Membership in `GUS P I` holds iff an atom belongs to some unfounded set wrt `I`. -/
theorem mem_GUS_iff (P : NormalProg A) (I : PartialInterp A) (a : A) :
    a ∈ GUS P I ↔ ∃ U : Finset A, IsUnfounded P I U ∧ a ∈ U :=
  ⟨fun ha => ⟨GUS P I, isUnfounded_GUS P I, ha⟩,
   fun ⟨_, hU, ha⟩ => subset_GUS_of_isUnfounded hU ha⟩

/-- `GUSRaw` is monotone in the information ordering. -/
theorem GUSRaw_mono (P : NormalProg A) {I₁ I₂ : RawInterp A} (h : I₁ ≤ I₂) :
    GUSRaw P I₁ ⊆ GUSRaw P I₂ :=
  subset_GUSRaw_of_isUnfoundedRaw (isUnfoundedRaw_mono_interp h (isUnfoundedRaw_GUSRaw P I₁))

/-- `GUS` is monotone in the information ordering. -/
theorem GUS_mono (P : NormalProg A) {I₁ I₂ : PartialInterp A} (h : I₁ ≤ I₂) :
    GUS P I₁ ⊆ GUS P I₂ :=
  GUSRaw_mono P h

/-! ### Finite Least-Fixpoint Helpers on `Finset A` -/

/-- Any monotone `F : Finset A → Finset A` generates an ascending chain from `∅`. -/
theorem finset_iterate_empty_mono {α : Type} {F : Finset α → Finset α}
    (hmono : ∀ ⦃S₁ S₂ : Finset α⦄, S₁ ⊆ S₂ → F S₁ ⊆ F S₂) (n : ℕ) :
    F^[n] ∅ ⊆ F^[n + 1] ∅ := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hmono ih

/-- General stabilization lemma: once `F^[k + 1] x = F^[k] x`, all later iterates equal `F^[k] x`. -/
theorem iterate_fixed_of_eq {α : Type} {F : α → α} {x : α} {k : ℕ}
    (h : F^[k + 1] x = F^[k] x) : ∀ m ≥ k, F^[m] x = F^[k] x := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right k d)]
    rw [← Function.iterate_succ_apply' F k x]
    exact h

/-- Any monotone `F : Finset A → Finset A` reaches a fixed point from `∅` within `|A|` steps. -/
theorem finset_iterate_empty_isFixedPt {α : Type} [Fintype α] {F : Finset α → Finset α}
    (hmono : ∀ ⦃S₁ S₂ : Finset α⦄, S₁ ⊆ S₂ → F S₁ ⊆ F S₂) :
    F (F^[Fintype.card α] ∅) = F^[Fintype.card α] ∅ := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card α, F^[k] ∅ ⊂ F^[k + 1] ∅ := by
    intro k hk
    refine Finset.ssubset_iff_subset_ne.mpr ⟨finset_iterate_empty_mono hmono k, ?_⟩
    intro heq
    have hfix := iterate_fixed_of_eq heq.symm (Fintype.card α) hk
    have hfix1 := iterate_fixed_of_eq heq.symm (Fintype.card α + 1) (Nat.le_succ_of_le hk)
    rw [Function.iterate_succ_apply'] at hfix1
    exact hne (hfix1.trans hfix.symm)
  have hcard : ∀ k ≤ Fintype.card α + 1, k ≤ (F^[k] ∅).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k ≤ Fintype.card α := Nat.le_of_succ_le_succ hk
      have h1 : k ≤ (F^[k] ∅).card := ih (Nat.le_succ_of_le hk')
      have h2 : (F^[k] ∅).card < (F^[k + 1] ∅).card := Finset.card_lt_card (hstrict k hk')
      omega
  have hbig : Fintype.card α + 1 ≤ (F^[Fintype.card α + 1] ∅).card := hcard _ le_rfl
  have hbound : (F^[Fintype.card α + 1] ∅).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

/-- `F^[Fintype.card A] ∅` is below every pre-fixed point `F S ⊆ S`. -/
theorem finset_iterate_empty_le_of_prefix {α : Type} [Fintype α] {F : Finset α → Finset α}
    (hmono : ∀ ⦃S₁ S₂ : Finset α⦄, S₁ ⊆ S₂ → F S₁ ⊆ F S₂) {S : Finset α} (hS : F S ⊆ S) :
    F^[Fintype.card α] ∅ ⊆ S := by
  have hstep : ∀ n, F^[n] ∅ ⊆ S := by
    intro n
    induction n with
    | zero => exact Finset.empty_subset S
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono ih).trans hS
  exact hstep (Fintype.card α)

/-- Monotonicity of finite iteration `F^[n] ∅` in the step index `n`. -/
theorem finset_iterate_empty_mono_steps {α : Type} {F : Finset α → Finset α}
    (hmono : ∀ ⦃S₁ S₂ : Finset α⦄, S₁ ⊆ S₂ → F S₁ ⊆ F S₂) {m n : ℕ} (h : m ≤ n) :
    F^[m] ∅ ⊆ F^[n] ∅ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (Nat.le_add_right m d)).trans (finset_iterate_empty_mono hmono (m + d))

/-! ### Polynomial-Time Founded Closure Characterization of `GUS` -/

/-- Least fixed point of `foundedStepRaw P I`: all atoms constructively derivable from rules
not falsified by `I` (computable in `O(|A| · |P|)` rule evaluations). -/
def foundedClosureRaw (P : NormalProg A) (I : RawInterp A) : Finset A :=
  (foundedStepRaw P I)^[Fintype.card A] ∅

/-- `foundedClosureRaw P I` is a fixed point of `foundedStepRaw P I`. -/
theorem foundedClosureRaw_fixed (P : NormalProg A) (I : RawInterp A) :
    foundedStepRaw P I (foundedClosureRaw P I) = foundedClosureRaw P I :=
  finset_iterate_empty_isFixedPt (fun _ _ h => foundedStepRaw_mono P I h)

/-- `foundedClosureRaw P I` is disjoint from every unfounded set with respect to `I`. -/
theorem disjoint_foundedClosureRaw_of_isUnfoundedRaw {P : NormalProg A} {I : RawInterp A}
    {U : Finset A} (hU : IsUnfoundedRaw P I U) :
    Disjoint (foundedClosureRaw P I) U := by
  have hpre : foundedStepRaw P I (Finset.univ \ U) ⊆ Finset.univ \ U := by
    intro a ha
    rw [mem_foundedStepRaw_iff] at ha
    rcases ha with ⟨r, hrP, hhead, hnf, hpos⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩
    intro haU
    rcases hU a haU r hrP hhead with hfalse | ⟨b, hb, hbU⟩
    · exact hnf hfalse
    · exact (Finset.mem_sdiff.mp (hpos b hb)).2 hbU
  have hsub : foundedClosureRaw P I ⊆ Finset.univ \ U :=
    finset_iterate_empty_le_of_prefix (fun _ _ h => foundedStepRaw_mono P I h) hpre
  exact Finset.disjoint_left.mpr fun a haF haU => (Finset.mem_sdiff.mp (hsub haF)).2 haU

/-- `Finset.univ \ foundedClosureRaw P I` is an unfounded set with respect to `I`. -/
theorem isUnfoundedRaw_sdiff_foundedClosureRaw (P : NormalProg A) (I : RawInterp A) :
    IsUnfoundedRaw P I (Finset.univ \ foundedClosureRaw P I) := by
  intro a ha r hrP hhead
  have hna : a ∉ foundedClosureRaw P I := (Finset.mem_sdiff.mp ha).2
  by_cases hfalse : RuleBodyFalseRaw I r
  · exact Or.inl hfalse
  · right
    by_contra hall
    have hpos : ∀ b ∈ r.pos, b ∈ foundedClosureRaw P I := by
      intro b hb
      by_contra hnb
      exact hall ⟨b, hb, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnb⟩⟩
    have hstep : a ∈ foundedStepRaw P I (foundedClosureRaw P I) :=
      (mem_foundedStepRaw_iff P I _ a).mpr ⟨r, hrP, hhead, hfalse, hpos⟩
    rw [foundedClosureRaw_fixed P I] at hstep
    exact hna hstep

/-- **Exact Polynomial-Time Characterization of `GUSRaw`:**
`GUSRaw P I = Finset.univ \ foundedClosureRaw P I`. -/
theorem GUSRaw_eq_sdiff_foundedClosureRaw (P : NormalProg A) (I : RawInterp A) :
    GUSRaw P I = Finset.univ \ foundedClosureRaw P I := by
  apply Finset.Subset.antisymm
  · intro a ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩
    intro haF
    exact Finset.disjoint_left.mp
      (disjoint_foundedClosureRaw_of_isUnfoundedRaw (isUnfoundedRaw_GUSRaw P I)) haF ha
  · exact subset_GUSRaw_of_isUnfoundedRaw (isUnfoundedRaw_sdiff_foundedClosureRaw P I)

/-- Polynomial-time founded closure on `PartialInterp A`. -/
def foundedClosure (P : NormalProg A) (I : PartialInterp A) : Finset A :=
  foundedClosureRaw P I.toRaw

/-- **Exact Polynomial-Time Characterization of `GUS`:**
`GUS P I = Finset.univ \ foundedClosure P I`. -/
theorem GUS_eq_sdiff_foundedClosure (P : NormalProg A) (I : PartialInterp A) :
    GUS P I = Finset.univ \ foundedClosure P I :=
  GUSRaw_eq_sdiff_foundedClosureRaw P I.toRaw

/-! ## Section 6: The Well-Founded Operator `W_P` and Well-Founded Model `WFS(P)` -/

/-- The Well-Founded Operator `W_P(I) := (T_P(I), GUS(P, I))` on `RawInterp A`. -/
def WPRaw (P : NormalProg A) (I : RawInterp A) : RawInterp A :=
  ⟨TPRaw P I, GUSRaw P I⟩

/-- Fast executable version of `W_P` using `foundedClosureRaw` instead of enumerating `2^|A|`. -/
def WPRawFast (P : NormalProg A) (I : RawInterp A) : RawInterp A :=
  ⟨TPRaw P I, Finset.univ \ foundedClosureRaw P I⟩

/-- `WPRawFast` computes the exact same operator as `WPRaw`. -/
theorem WPRawFast_eq_WPRaw (P : NormalProg A) (I : RawInterp A) :
    WPRawFast P I = WPRaw P I :=
  RawInterp.ext rfl (GUSRaw_eq_sdiff_foundedClosureRaw P I).symm

/-- **`W_P` is monotone in the information ordering** (`I₁ ≤ I₂ → W_P(I₁) ≤ W_P(I₂)`). -/
theorem WPRaw_mono (P : NormalProg A) {I₁ I₂ : RawInterp A} (h : I₁ ≤ I₂) :
    WPRaw P I₁ ≤ WPRaw P I₂ :=
  ⟨TPRaw_mono P h, GUSRaw_mono P h⟩

/-- The `k`-th Kleene iterate `(WPRaw P)^[k] ⊥` starting from `(∅, ∅)`. -/
def wpRawIter (P : NormalProg A) (k : ℕ) : RawInterp A :=
  (WPRaw P)^[k] RawInterp.bot

/-- Recursive step equation for `wpRawIter`. -/
theorem wpRawIter_succ (P : NormalProg A) (k : ℕ) :
    wpRawIter P (k + 1) = WPRaw P (wpRawIter P k) :=
  Function.iterate_succ_apply' (WPRaw P) k RawInterp.bot

/-- One-step ascent of the Kleene chain: `wpRawIter P k ≤ wpRawIter P (k + 1)`. -/
theorem wpRawIter_step_mono (P : NormalProg A) (k : ℕ) :
    wpRawIter P k ≤ wpRawIter P (k + 1) := by
  induction k with
  | zero => exact RawInterp.bot_le _
  | succ k ih =>
    rw [wpRawIter_succ, wpRawIter_succ]
    exact WPRaw_mono P ih

/-- Multi-step monotonicity of `wpRawIter`: `m ≤ n → wpRawIter P m ≤ wpRawIter P n`. -/
theorem wpRawIter_mono (P : NormalProg A) {m n : ℕ} (h : m ≤ n) :
    wpRawIter P m ≤ wpRawIter P n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact le_trans (ih (Nat.le_add_right m d)) (wpRawIter_step_mono P (m + d))

/-- **Consistency of Every Well-Founded Approximation (VGRS 1991, Lemma 3.2):**
For every `k : ℕ`, `(WPRaw P)^[k] ⊥` is consistent (`Disjoint t f`). -/
theorem wpRawIter_isConsistent (P : NormalProg A) :
    ∀ k : ℕ, (wpRawIter P k).IsConsistent := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => exact RawInterp.bot_isConsistent
    | succ n =>
      let U : Finset A := (wpRawIter P (n + 1)).f
      have hU : IsUnfoundedRaw P (wpRawIter P n) U := by
        have hUeq : U = GUSRaw P (wpRawIter P n) := by
          dsimp only [U]
          rw [wpRawIter_succ]
          rfl
        rw [hUeq]
        exact isUnfoundedRaw_GUSRaw P (wpRawIter P n)
      refine Finset.disjoint_left.mpr fun a₀ ha₀t ha₀U => ?_
      have hex : ∃ j : ℕ, ∃ a : A, a ∈ (wpRawIter P j).t ∧ a ∈ U := ⟨n + 1, a₀, ha₀t, ha₀U⟩
      classical
      let j := Nat.find hex
      have hj : ∃ a : A, a ∈ (wpRawIter P j).t ∧ a ∈ U := Nat.find_spec hex
      have hj_le : j ≤ n + 1 := Nat.find_min' hex ⟨a₀, ha₀t, ha₀U⟩
      rcases hj with ⟨a, hat, haU⟩
      cases hj_eq : j with
      | zero =>
        rw [hj_eq] at hat
        exact Finset.notMem_empty a hat
      | succ m =>
        have hm_le : m ≤ n := by omega
        have hmin : ∀ b : A, b ∈ (wpRawIter P m).t → b ∉ U := by
          intro b hbt hbU
          have hlt : m < j := by omega
          exact Nat.find_min hex hlt ⟨b, hbt, hbU⟩
        rw [hj_eq, wpRawIter_succ] at hat
        have hat' : a ∈ TPRaw P (wpRawIter P m) := hat
        rw [mem_TPRaw_iff] at hat'
        rcases hat' with ⟨r, hrP, hhead, htrue⟩
        have hm_le_n : wpRawIter P m ≤ wpRawIter P n := wpRawIter_mono P hm_le
        have htrue_n : RuleBodyTrueRaw (wpRawIter P n) r := ruleBodyTrueRaw_mono hm_le_n htrue
        have hcons_n : (wpRawIter P n).IsConsistent := ih n (Nat.lt_succ_self n)
        rcases hU a haU r hrP hhead with hfalse_n | ⟨b, hbpos, hbU⟩
        · exact not_ruleBodyTrueRaw_and_false hcons_n htrue_n hfalse_n
        · exact hmin b (htrue.1 b hbpos) hbU

/-- The `k`-th Kleene iterate of `W_P` as a consistent `PartialInterp A`. -/
def wpIter (P : NormalProg A) (k : ℕ) : PartialInterp A :=
  PartialInterp.ofRaw (wpRawIter P k) (wpRawIter_isConsistent P k)

/-- `wpIter P 0 = ⊥`. -/
theorem wpIter_zero (P : NormalProg A) : wpIter P 0 = PartialInterp.bot := rfl

/-- Step equation for `wpIter`: true atoms at stage `k + 1` equal `TP P (wpIter P k)`. -/
theorem wpIter_succ_t (P : NormalProg A) (k : ℕ) :
    (wpIter P (k + 1)).t = TP P (wpIter P k) := by
  change (wpRawIter P (k + 1)).t = TPRaw P (wpRawIter P k)
  rw [wpRawIter_succ]
  rfl

/-- Step equation for `wpIter`: false atoms at stage `k + 1` equal `GUS P (wpIter P k)`. -/
theorem wpIter_succ_f (P : NormalProg A) (k : ℕ) :
    (wpIter P (k + 1)).f = GUS P (wpIter P k) := by
  change (wpRawIter P (k + 1)).f = GUSRaw P (wpRawIter P k)
  rw [wpRawIter_succ]
  rfl

/-- Monotonicity of `wpIter` in the iteration count. -/
theorem wpIter_mono (P : NormalProg A) {m n : ℕ} (h : m ≤ n) :
    wpIter P m ≤ wpIter P n :=
  wpRawIter_mono P h

/-- **Finite Convergence of `W_P`:** `wpRawIter P` reaches a fixed point within at most
`Fintype.card A` iterations (tighter than `2 * |A|` because every iterate is consistent, so
`infoCard ≤ |A|`). -/
theorem wpRawIter_isFixedPt (P : NormalProg A) :
    WPRaw P (wpRawIter P (Fintype.card A)) = wpRawIter P (Fintype.card A) := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card A, wpRawIter P k < wpRawIter P (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (wpRawIter_step_mono P k) ?_
    intro heq
    have hfix := iterate_fixed_of_eq (F := WPRaw P) (x := RawInterp.bot) heq.symm
      (Fintype.card A) hk
    have hfix1 := iterate_fixed_of_eq (F := WPRaw P) (x := RawInterp.bot) heq.symm
      (Fintype.card A + 1) (Nat.le_succ_of_le hk)
    rw [Function.iterate_succ_apply'] at hfix1
    exact hne (hfix1.trans hfix.symm)
  have hcard : ∀ k ≤ Fintype.card A + 1, k ≤ (wpRawIter P k).infoCard := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k ≤ Fintype.card A := Nat.le_of_succ_le_succ hk
      have h1 : k ≤ (wpRawIter P k).infoCard := ih (Nat.le_succ_of_le hk')
      have h2 : (wpRawIter P k).infoCard < (wpRawIter P (k + 1)).infoCard :=
        RawInterp.infoCard_lt_of_lt (hstrict k hk')
      omega
  have hbig : Fintype.card A + 1 ≤ (wpRawIter P (Fintype.card A + 1)).infoCard := hcard _ le_rfl
  have hbound : (wpRawIter P (Fintype.card A + 1)).infoCard ≤ Fintype.card A :=
    RawInterp.infoCard_le_card_of_consistent (wpRawIter_isConsistent P (Fintype.card A + 1))
  omega

/-- The **Well-Founded Model `WFS(P)`** of a finite ground normal logic program `P`
(Van Gelder–Ross–Schlipf 1991, Definition 3.4). -/
def WFS (P : NormalProg A) : PartialInterp A :=
  wpIter P (Fintype.card A)

/-- `WFS P` is a fixed point of `WPRaw P`. -/
theorem WFS_isFixedPt (P : NormalProg A) :
    WPRaw P (WFS P).toRaw = (WFS P).toRaw :=
  wpRawIter_isFixedPt P

/-- True-component fixed-point equation: `(WFS P).t = TP P (WFS P)`. -/
theorem WFS_t_eq_TP (P : NormalProg A) :
    (WFS P).t = TP P (WFS P) :=
  (congrArg RawInterp.t (WFS_isFixedPt P)).symm

/-- False-component fixed-point equation: `(WFS P).f = GUS P (WFS P)`. -/
theorem WFS_f_eq_GUS (P : NormalProg A) :
    (WFS P).f = GUS P (WFS P) :=
  (congrArg RawInterp.f (WFS_isFixedPt P)).symm

/-- Every Kleene iterate `wpIter P k` is below `WFS P` (and stabilizes at `WFS P` for `k ≥ |A|`). -/
theorem wpIter_le_WFS (P : NormalProg A) (k : ℕ) :
    wpIter P k ≤ WFS P := by
  by_cases hk : k ≤ Fintype.card A
  · exact wpIter_mono P hk
  · have hge : Fintype.card A ≤ k := Nat.le_of_not_ge hk
    have hfix : (WPRaw P)^[Fintype.card A + 1] RawInterp.bot =
        (WPRaw P)^[Fintype.card A] RawInterp.bot := by
      rw [Function.iterate_succ_apply']
      exact wpRawIter_isFixedPt P
    have heq : wpRawIter P k = wpRawIter P (Fintype.card A) :=
      iterate_fixed_of_eq hfix k hge
    show wpRawIter P k ≤ wpRawIter P (Fintype.card A)
    rw [heq]

/-- **Least Pre-Fixed Point Property on `RawInterp A`:**
For every `I : RawInterp A` with `WPRaw P I ≤ I`, `(WFS P).toRaw ≤ I`. -/
theorem WFS_toRaw_le_of_prefix (P : NormalProg A) {I : RawInterp A} (hpre : WPRaw P I ≤ I) :
    (WFS P).toRaw ≤ I := by
  have hstep : ∀ k, wpRawIter P k ≤ I := by
    intro k
    induction k with
    | zero => exact RawInterp.bot_le I
    | succ k ih =>
      rw [wpRawIter_succ]
      exact le_trans (WPRaw_mono P ih) hpre
  exact hstep (Fintype.card A)

/-- **Least Pre-Fixed Point Property on `PartialInterp A`:**
For every consistent `I : PartialInterp A` with `TP P I ⊆ I.t` and `GUS P I ⊆ I.f`, `WFS P ≤ I`. -/
theorem WFS_le_of_prefix (P : NormalProg A) {I : PartialInterp A}
    (ht : TP P I ⊆ I.t) (hf : GUS P I ⊆ I.f) : WFS P ≤ I :=
  WFS_toRaw_le_of_prefix P (I := I.toRaw) ⟨ht, hf⟩

/-- **Uniqueness of the Least Fixed Point `WFS(P)`:**
Any `I : PartialInterp A` that is a fixed point of `W_P` and below every fixed point of `W_P`
equals `WFS P`. -/
theorem WFS_unique_lfp (P : NormalProg A) (I : PartialInterp A)
    (hfix : TP P I = I.t ∧ GUS P I = I.f)
    (hleast : ∀ J : PartialInterp A, TP P J = J.t ∧ GUS P J = J.f → I ≤ J) :
    I = WFS P := by
  apply le_antisymm
  · exact hleast (WFS P) ⟨(WFS_t_eq_TP P).symm, (WFS_f_eq_GUS P).symm⟩
  · exact WFS_le_of_prefix P (le_of_eq hfix.1) (le_of_eq hfix.2)

/-! ### Consistency Preservation on Founded and Sound Partial Interpretations -/

/-- Whenever `I` is founded (`Disjoint I.t (GUS P I)`), `W_P(I) = (T_P(I), GUS(P, I))` is
consistent. -/
theorem disjoint_TP_GUS_of_founded {P : NormalProg A} {I : PartialInterp A}
    (h : Disjoint I.t (GUS P I)) : Disjoint (TP P I) (GUS P I) :=
  disjoint_TP_of_isUnfounded (isUnfounded_GUS P I) h

/-- Whenever `I ≤ WFS P` (a sound partial approximation), `W_P(I) ≤ WFS P` and `W_P(I)` is
guaranteed consistent! -/
theorem WPRaw_le_WFS_of_le {P : NormalProg A} {I : PartialInterp A} (h : I ≤ WFS P) :
    WPRaw P I.toRaw ≤ (WFS P).toRaw := by
  calc WPRaw P I.toRaw ≤ WPRaw P (WFS P).toRaw := WPRaw_mono P h
    _ = (WFS P).toRaw := WFS_isFixedPt P

/-- Consistency preservation on all sound partial approximations `I ≤ WFS P`. -/
theorem disjoint_TP_GUS_of_le_WFS {P : NormalProg A} {I : PartialInterp A} (h : I ≤ WFS P) :
    Disjoint (TP P I) (GUS P I) :=
  RawInterp.isConsistent_of_le (WPRaw_le_WFS_of_le h) (WFS P).disjoint

/-- The bundled consistent operator `WP P I h := (TP P I, GUS P I)` on `PartialInterp A`
whenever `TP P I` and `GUS P I` are disjoint. -/
def WP (P : NormalProg A) (I : PartialInterp A) (h : Disjoint (TP P I) (GUS P I)) :
    PartialInterp A :=
  ⟨TP P I, GUS P I, h⟩

/-- The well-founded operator restricted to the subtype of sound approximations
`{ I : PartialInterp A // I ≤ WFS P }`, preserving consistency unconditionally. -/
def WPSound (P : NormalProg A) (I : { J : PartialInterp A // J ≤ WFS P }) :
    { J : PartialInterp A // J ≤ WFS P } :=
  ⟨WP P I.1 (disjoint_TP_GUS_of_le_WFS I.2), WPRaw_le_WFS_of_le I.2⟩

/-- `WPSound P` is monotone on `{ J : PartialInterp A // J ≤ WFS P }`. -/
theorem WPSound_mono (P : NormalProg A) {I₁ I₂ : { J : PartialInterp A // J ≤ WFS P }}
    (h : I₁.1 ≤ I₂.1) : (WPSound P I₁).1 ≤ (WPSound P I₂).1 :=
  ⟨TP_mono P h, GUS_mono P h⟩

/-- **Honest Consistency-Boundary Witness (Self-Loop `p ← p`):**
On the single-atom program `p ← p` and consistent interpretation `I = ({()}, ∅)`, `I` is
consistent yet `(WPRaw P I.toRaw)` assigns `()` to BOTH `t` and `f` — demonstrating why
VGRS (1991, Lemma 3.2) proves consistency along founded / iterative approximations rather
than arbitrary consistent interpretations. -/
theorem WPRaw_not_consistent_on_self_loop :
    let P : NormalProg Unit := [⟨(), [()], []⟩]
    let I : PartialInterp Unit := ⟨{()}, ∅, Finset.disjoint_empty_right _⟩
    ¬ (WPRaw P I.toRaw).IsConsistent := by
  intro P I hcons
  have ht : () ∈ (WPRaw P I.toRaw).t := by
    rw [WPRaw, mem_TPRaw_iff]
    refine ⟨⟨(), [()], []⟩, by simp [P], rfl, ?_, ?_⟩
    · intro b _; cases b; simp [I, PartialInterp.toRaw]
    · intro c hc; simp at hc
  have hf : () ∈ (WPRaw P I.toRaw).f := by
    rw [WPRaw]
    refine subset_GUSRaw_of_isUnfoundedRaw (U := {()}) ?_ (Finset.mem_singleton_self ())
    intro a ha r hrP hhead
    simp only [P, List.mem_singleton] at hrP
    subst hrP
    exact Or.inr ⟨(), by simp, Finset.mem_singleton_self ()⟩
  exact Finset.disjoint_left.mp hcons ht hf

/-! ### Structural Model Properties of `WFS(P)` -/

/-- **Supportedness of `WFS(P)`:** Every true atom in `WFS P` is supported by a firing rule,
and conversely every firing rule derives a true atom. -/
theorem mem_WFS_t_iff (P : NormalProg A) (a : A) :
    a ∈ (WFS P).t ↔ ∃ r ∈ P, r.head = a ∧ RuleBodyTrue (WFS P) r := by
  conv_lhs => rw [WFS_t_eq_TP P]
  exact mem_TP_iff P (WFS P) a

/-- **Unfounded Completeness of `WFS(P)`:** Every unfounded set with respect to `WFS P` is
contained in `(WFS P).f`. -/
theorem isUnfounded_subset_WFS_f {P : NormalProg A} {U : Finset A}
    (hU : IsUnfounded P (WFS P) U) : U ⊆ (WFS P).f := by
  rw [WFS_f_eq_GUS P]
  exact subset_GUS_of_isUnfounded hU

/-- **Three-Valued Model Soundness:** If every rule with head `a` is falsified by `WFS P`,
then `a ∈ (WFS P).f`. -/
theorem mem_WFS_f_of_all_rules_false {P : NormalProg A} {a : A}
    (hall : ∀ r ∈ P, r.head = a → RuleBodyFalse (WFS P) r) : a ∈ (WFS P).f := by
  have hunf : IsUnfounded P (WFS P) {a} := by
    intro x hx r hrP hhead
    rw [Finset.mem_singleton.mp hx] at hhead
    exact Or.inl (hall r hrP hhead)
  exact isUnfounded_subset_WFS_f hunf (Finset.mem_singleton_self a)

/-- **Positive-Fact Soundness:** Any fact `a ←` in `P` is true in `WFS P`. -/
theorem mem_WFS_t_of_fact {P : NormalProg A} {a : A} (h : NormalRule.fact a ∈ P) :
    a ∈ (WFS P).t := by
  rw [mem_WFS_t_iff]
  exact ⟨NormalRule.fact a, h, rfl, by simp [RuleBodyTrue, RuleBodyTrueRaw, NormalRule.fact]⟩

/-- **Unreferenced-Atom Falsity:** Any atom appearing as the head of no rule in `P` is false in
`WFS P`. -/
theorem mem_WFS_f_of_no_rule {P : NormalProg A} {a : A} (h : ∀ r ∈ P, r.head ≠ a) :
    a ∈ (WFS P).f :=
  mem_WFS_f_of_all_rules_false (fun r hrP hhead => (h r hrP hhead).elim)

end FiniteBase

end Operators

end PNP.VGRS91NormalLogicProgCore
