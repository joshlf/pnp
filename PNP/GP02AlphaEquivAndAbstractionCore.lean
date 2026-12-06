/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GP02NominalSetAndSupportCore

/-!
# Atom Abstraction `[a]x` and Nominal `λ`-Calculus α-Equivalence (Gabbay & Pitts 2002)

This module formalizes Sections 5–6 of Murdoch J. Gabbay and Andrew M. Pitts's landmark paper
*"A New Approach to Abstract Syntax with Variable Binding"*, *Formal Aspects of Computing*
**13**(3–5):341–363 (July 2002), `doi:10.1007/s001650200016`, constructing the general
atom-abstraction quotient `[a]x` (`AtomAbs X`) and the concrete nominal `λ`-calculus (`NomLam`).

## Contents

1. **Swap–Freshness Rewriting Lemma (`swap_swap_eq_of_fresh_or_eq`):**
   - Uniform four-case identity `(d c) •ₐ ((c a) •ₐ x) = (d a) •ₐ x` whenever `c, d` are each
     equal to `a` or fresh for `x`, powering all binder-renaming proofs across `AtomAbs` and
     `NomLam`.
2. **Concrete Atom-Abstraction Quotient (`AtomAbs X`, `mkAbs`, `concr`):**
   - Quotient of `Atom × X` under nominal α-equivalence
     `AbsRel (a, x) (b, y) ↔ ∃ c, c #ₐ ((a, x), (b, y)) ∧ (c a) •ₐ x = (c b) •ₐ y`, proved
     equivalent to `(a = b ∧ x = y) ∨ (a #ₐ y ∧ x = (a b) •ₐ y)` (`absRel_iff_eq_or_fresh`).
   - Proves `AbsRel` is an equivariant equivalence relation, equips `AtomAbs X` with `PermSet`
     and `NominalSet`, characterizes freshness `b #ₐ ⟪a⟫ x ↔ b = a ∨ b #ₐ x` (in particular
     `a #ₐ ⟪a⟫ x`) and smallest support `supp (⟪a⟫ x) = (supp x).erase a`.
   - Defines canonical concretion `concr z b hb : X` (`concr_mkAbs`, `mkAbs_concr`, `concr_act`)
     and proves the **Universal Property of Atom Abstraction** in both finitely-supported
     (`atomAbs_universal_supported`) and equivariant (`atomAbs_universal_equivariant`) forms,
     plus Some–Any equivalence for the Freshness Condition for Binders (`fcb_some_iff_any`).
3. **Concrete Nominal `λ`-Calculus (`RawLam`, `AlphaEq`, `alphaEqBool`, `NomLam`):**
   - Raw syntax `RawLam` with computable permutation action, structural size `rawSize`, free
     variables `freeVars`, and inductive nominal α-equivalence `AlphaEq`.
   - Proves `AlphaEq` is equivariant, preserves `rawSize` and `freeVars`, satisfies fresh-swap
     invariance (`alphaEq_swap_fresh`), is an equivalence relation (`alphaSetoid`), satisfies the
     Some–Any universal binder characterization (`alphaEq_lam_iff_forall`), and coincides with a
     kernel-computable decision procedure `alphaEqBool` (`DecidableRel AlphaEq`).
   - Constructs the nominal quotient `NomLam := Quotient alphaSetoid`, proves `NomLam` is a
     `NominalSet` whose smallest support equals free variables (`NomLam.supp_eq_fv`), and
     establishes the exact bridge `NomLam.lam a t = NomLam.lam b u ↔ ⟪a⟫ t = ⟪b⟫ u` connecting
     λ-abstraction directly to `AtomAbs NomLam`.

## Prior Art

Atom-abstraction quotients `[a]x`, concretion, the Freshness Condition for Binders (FCB), and
nominal λ-calculus α-equivalence were introduced by M. J. Gabbay and A. M. Pitts (LICS 1999;
FAC 2002) and systematized in A. M. Pitts (*Nominal Sets*, CUP 2013) and C. Urban & C. Tasson
(*Nominal Isabelle*, CADE 2005), alongside prior mechanizations in Isabelle/HOL, Coq, Agda, and
Lean.
-/

namespace PNP.GP02AlphaEquivAndAbstractionCore

open PNP.GP02NominalSetAndSupportCore
open PNP.GP02NominalSetAndSupportCore.AtomPerm

/-! ## 1. Swap–Freshness Rewriting Identities -/

/-- For pairwise distinct atoms `a, c, d`, `(d c) * (c a) = (d a) * (d c)`. -/
theorem swap_mul_swap_comm_fresh {a c d : Atom} (hca : c ≠ a) (hda : d ≠ a) (hdc : d ≠ c) :
    swap d c * swap c a = swap d a * swap d c := by
  ext x
  simp only [mul_apply, swap, swapFun]
  split_ifs <;> simp_all

/-- **Core Binder-Renaming Identity:** Whenever `c` and `d` are each either equal to `a` or fresh
for `x`, re-swapping `(d c)` on top of `(c a) •ₐ x` collapses directly to `(d a) •ₐ x`. -/
theorem swap_swap_eq_of_fresh_or_eq {X : Type*} [PermSet X] {a c d : Atom} {x : X}
    (hc : c = a ∨ c #ₐ x) (hd : d = a ∨ d #ₐ x) :
    swap d c •ₐ (swap c a •ₐ x) = swap d a •ₐ x := by
  by_cases hca : c = a
  · rw [hca]; simp
  · by_cases hda : d = a
    · rw [hda, swap_comm a c, swap_act_swap_act, swap_self_act]
    · by_cases hdc : d = c
      · rw [hdc]; simp
      · have hcf : c #ₐ x := hc.resolve_left hca
        have hdf : d #ₐ x := hd.resolve_left hda
        rw [← mul_act, swap_mul_swap_comm_fresh hca hda hdc, mul_act,
          swap_act_eq_of_fresh hdf hcf]

/-- Erasing `c` after swapping `c` and `a` on a finite set `S` recovers `S.erase a` whenever
`c ∉ S.erase a` (i.e. `c = a ∨ c ∉ S`). -/
theorem erase_swap_act_of_not_mem_erase {S : Finset Atom} {a c : Atom}
    (hc : c ∉ S.erase a) : (swap c a •ₐ S).erase c = S.erase a := by
  ext x
  simp only [Finset.mem_erase, mem_act_finsetAtom, swap_inv]
  by_cases hca : c = a
  · rw [hca]; simp
  · have hcS : c ∉ S := fun h => hc (Finset.mem_erase.mpr ⟨hca, h⟩)
    by_cases hxc : x = c
    · rw [hxc]; simp [hcS]
    · by_cases hxa : x = a
      · rw [hxa]; simp [hcS]
      · simp [hxc, hxa]

/-! ## 2. Atom-Abstraction Quotient `[a]x` (`AtomAbs X`) -/

/-- Nominal α-equivalence relation on atom–element pairs `Atom × X`:
`(a, x) ∼ (b, y)` iff for some fresh atom `c #ₐ ((a, x), (b, y))`, `(c a) •ₐ x = (c b) •ₐ y`. -/
def AbsRel {X : Type*} [PermSet X] (p q : Atom × X) : Prop :=
  ∃ c : Atom, c #ₐ (p, q) ∧ swap c p.1 •ₐ p.2 = swap c q.1 •ₐ q.2

/-- Equivariance of `AbsRel`: permutation action preserves nominal pair α-equivalence. -/
theorem absRel_act {X : Type*} [PermSet X] {p q : Atom × X} (π : AtomPerm)
    (h : AbsRel p q) : AbsRel (π •ₐ p) (π •ₐ q) := by
  rcases h with ⟨c, hc, heq⟩
  refine ⟨π c, ?_, ?_⟩
  · have := hc.act π
    simpa using this
  · show swap (π c) (π p.1) •ₐ (π •ₐ p.2) = swap (π c) (π q.1) •ₐ (π •ₐ q.2)
    rw [← act_swap_act, ← act_swap_act, heq]

/-- **Universal ("Any Fresh") Characterization of `AbsRel`:**
`(a, x) ∼ (b, y)` implies `(d a) •ₐ x = (d b) •ₐ y` for *every* atom `d` satisfying
`(d = a ∨ d #ₐ x)` and `(d = b ∨ d #ₐ y)`. -/
theorem absRel_swap_eq_of_fresh_or_eq {X : Type*} [PermSet X] {a b d : Atom} {x y : X}
    (h : AbsRel (a, x) (b, y)) (hda : d = a ∨ d #ₐ x) (hdb : d = b ∨ d #ₐ y) :
    swap d a •ₐ x = swap d b •ₐ y := by
  rcases h with ⟨c, hc, heq⟩
  have hc1 : c #ₐ (a, x) := ((fresh_prod_iff c (a, x) (b, y)).mp hc).1
  have hc2 : c #ₐ (b, y) := ((fresh_prod_iff c (a, x) (b, y)).mp hc).2
  have hcx : c #ₐ x := ((fresh_prod_iff c a x).mp hc1).2
  have hcy : c #ₐ y := ((fresh_prod_iff c b y).mp hc2).2
  calc
    swap d a •ₐ x = swap d c •ₐ (swap c a •ₐ x) :=
      (swap_swap_eq_of_fresh_or_eq (Or.inr hcx) hda).symm
    _ = swap d c •ₐ (swap c b •ₐ y) := by rw [heq]
    _ = swap d b •ₐ y := swap_swap_eq_of_fresh_or_eq (Or.inr hcy) hdb

/-- **Concretion / Gabbay–Pitts Characterization of `AbsRel`:**
In any nominal set `X`, `(a, x) ∼ (b, y)` iff either `(a = b ∧ x = y)` or
`(a #ₐ y ∧ x = (a b) •ₐ y)`. -/
theorem absRel_iff_eq_or_fresh {X : Type*} [NominalSet X] (a b : Atom) (x y : X) :
    AbsRel (a, x) (b, y) ↔ (a = b ∧ x = y) ∨ (a #ₐ y ∧ x = swap a b •ₐ y) := by
  constructor
  · intro h
    by_cases hab : a = b
    · rw [hab] at h ⊢
      refine Or.inl ⟨rfl, ?_⟩
      have := absRel_swap_eq_of_fresh_or_eq h (Or.inl rfl) (Or.inl rfl)
      simpa using this
    · rcases h with ⟨c, hc, heq⟩
      have hc1 : c #ₐ (a, x) := ((fresh_prod_iff c (a, x) (b, y)).mp hc).1
      have hca : c ≠ a := (fresh_atom_iff c a).mp ((fresh_prod_iff c a x).mp hc1).1
      have hcx : c #ₐ x := ((fresh_prod_iff c a x).mp hc1).2
      have ha_fresh_y : a #ₐ y := by
        have ha_rhs : a #ₐ (swap c b •ₐ y) := by
          have := hcx.act (swap c a)
          rw [swap_apply_left, heq] at this
          exact this
        have ha_y := ha_rhs.act (swap c b)
        rw [swap_act_swap_act, swap_apply_of_ne (Ne.symm hca) hab] at ha_y
        exact ha_y
      refine Or.inr ⟨ha_fresh_y, ?_⟩
      have hstep := absRel_swap_eq_of_fresh_or_eq ⟨c, hc, heq⟩ (Or.inl rfl) (Or.inr ha_fresh_y)
      simpa using hstep
  · rintro (⟨rfl, rfl⟩ | ⟨hay, rfl⟩)
    · rcases exists_fresh ((a, x), (a, x)) with ⟨c, hc⟩
      exact ⟨c, hc, rfl⟩
    · rcases exists_fresh ((a, swap a b •ₐ y), (b, y)) with ⟨c, hc⟩
      refine ⟨c, hc, ?_⟩
      have hc2 : c #ₐ (b, y) := ((fresh_prod_iff c _ _).mp hc).2
      have hcy : c #ₐ y := ((fresh_prod_iff c b y).mp hc2).2
      exact swap_swap_eq_of_fresh_or_eq (Or.inr hay) (Or.inr hcy)

/-- `AbsRel` is an equivalence relation on `Atom × X` for any nominal set `X`. -/
theorem absRel_equivalence (X : Type*) [NominalSet X] : Equivalence (AbsRel (X := X)) where
  refl p := by
    rcases exists_fresh (p, p) with ⟨c, hc⟩
    exact ⟨c, hc, rfl⟩
  symm h := by
    rcases h with ⟨c, hc, heq⟩
    have hc1 := ((fresh_prod_iff c _ _).mp hc).1
    have hc2 := ((fresh_prod_iff c _ _).mp hc).2
    exact ⟨c, (fresh_prod_iff c _ _).mpr ⟨hc2, hc1⟩, heq.symm⟩
  trans {p q r} hpq hqr := by
    rcases p with ⟨a, x⟩
    rcases q with ⟨b, y⟩
    rcases r with ⟨d, z⟩
    rcases exists_fresh (((a, x), (b, y)), (d, z)) with ⟨c, hc⟩
    have hc12 : c #ₐ ((a, x), (b, y)) := ((fresh_prod_iff c _ _).mp hc).1
    have hc3 : c #ₐ (d, z) := ((fresh_prod_iff c _ _).mp hc).2
    have hc1 : c #ₐ (a, x) := ((fresh_prod_iff c _ _).mp hc12).1
    have hc2 : c #ₐ (b, y) := ((fresh_prod_iff c _ _).mp hc12).2
    have hcx : c #ₐ x := ((fresh_prod_iff c a x).mp hc1).2
    have hcy : c #ₐ y := ((fresh_prod_iff c b y).mp hc2).2
    have hcz : c #ₐ z := ((fresh_prod_iff c d z).mp hc3).2
    refine ⟨c, (fresh_prod_iff c (a, x) (d, z)).mpr ⟨hc1, hc3⟩, ?_⟩
    exact (absRel_swap_eq_of_fresh_or_eq hpq (Or.inr hcx) (Or.inr hcy)).trans
      (absRel_swap_eq_of_fresh_or_eq hqr (Or.inr hcy) (Or.inr hcz))

/-- Setoid on `Atom × X` generated by nominal α-equivalence `AbsRel`. -/
def absSetoid (X : Type*) [NominalSet X] : Setoid (Atom × X) where
  r := AbsRel
  iseqv := absRel_equivalence X

/-- **Atom-Abstraction Quotient `[𝔸]X` (Gabbay & Pitts 2002, §5):**
Quotient of `Atom × X` by nominal α-equivalence. -/
def AtomAbs (X : Type*) [NominalSet X] : Type _ :=
  Quotient (absSetoid X)

/-- Constructor for an atom abstraction `[a]x` in `AtomAbs X`. -/
def mkAbs {X : Type*} [NominalSet X] (a : Atom) (x : X) : AtomAbs X :=
  Quotient.mk (absSetoid X) (a, x)

-- Scoped notation `⟪a⟫ x` for atom abstraction `mkAbs a x`.
scoped notation:75 "⟪" a "⟫ " x:75 => mkAbs a x

/-- Induction principle for `AtomAbs X` presenting elements directly as `⟪a⟫ x`. -/
@[elab_as_elim]
theorem AtomAbs.ind {X : Type*} [NominalSet X] {P : AtomAbs X → Prop}
    (h : ∀ (a : Atom) (x : X), P (⟪a⟫ x)) (z : AtomAbs X) : P z :=
  Quotient.inductionOn z fun ⟨a, x⟩ => h a x

/-- Equality of atom abstractions via the Gabbay–Pitts freshness/swap criterion. -/
theorem mkAbs_eq_iff {X : Type*} [NominalSet X] (a b : Atom) (x y : X) :
    (⟪a⟫ x) = (⟪b⟫ y) ↔ (a = b ∧ x = y) ∨ (a #ₐ y ∧ x = swap a b •ₐ y) := by
  change Quotient.mk (absSetoid X) (a, x) = Quotient.mk (absSetoid X) (b, y) ↔ _
  rw [Quotient.eq (r := absSetoid X)]
  exact absRel_iff_eq_or_fresh a b x y

/-- Equality of atom abstractions via existence of a fresh renaming atom. -/
theorem mkAbs_eq_iff_exists_fresh {X : Type*} [NominalSet X] (a b : Atom) (x y : X) :
    (⟪a⟫ x) = (⟪b⟫ y) ↔ ∃ c : Atom, c #ₐ ((a, x), (b, y)) ∧ swap c a •ₐ x = swap c b •ₐ y := by
  change Quotient.mk (absSetoid X) (a, x) = Quotient.mk (absSetoid X) (b, y) ↔ _
  exact Quotient.eq (r := absSetoid X)

/-- Renaming a bound atom to a fresh atom preserves the abstraction: `b #ₐ x → ⟪a⟫ x = ⟪b⟫ ((b a) •ₐ x)`. -/
theorem mkAbs_swap_fresh {X : Type*} [NominalSet X] {a b : Atom} {x : X} (hb : b #ₐ x) :
    (⟪a⟫ x) = (⟪b⟫ (swap b a •ₐ x)) := by
  rw [mkAbs_eq_iff]
  by_cases hab : a = b
  · rw [hab]; exact Or.inl ⟨rfl, by simp⟩
  · refine Or.inr ⟨?_, ?_⟩
    · have := hb.act (swap b a)
      simpa using this
    · rw [swap_comm a b, swap_act_swap_act]

/-- Permutation action on `AtomAbs X`: `π •ₐ (⟪a⟫ x) = ⟪π a⟫ (π •ₐ x)`. -/
def actAtomAbs {X : Type*} [NominalSet X] (π : AtomPerm) : AtomAbs X → AtomAbs X :=
  Quotient.lift (fun p => ⟪π p.1⟫ (π •ₐ p.2))
    (fun _ _ (h : AbsRel _ _) => Quotient.sound (absRel_act π h))

/-- `AtomAbs X` is a `PermSet`. -/
instance instPermSetAtomAbs {X : Type*} [NominalSet X] : PermSet (AtomAbs X) where
  act := actAtomAbs
  one_act z := by
    induction z using AtomAbs.ind with
    | _ a x =>
      change (⟪(1 : AtomPerm) a⟫ ((1 : AtomPerm) •ₐ x)) = ⟪a⟫ x
      simp
  mul_act π₁ π₂ z := by
    induction z using AtomAbs.ind with
    | _ a x =>
      change (⟪(π₁ * π₂) a⟫ ((π₁ * π₂) •ₐ x)) = ⟪π₁ (π₂ a)⟫ (π₁ •ₐ (π₂ •ₐ x))
      simp [mul_act]

/-- Reduction rule for the permutation action on atom abstractions. -/
@[simp] theorem mkAbs_act {X : Type*} [NominalSet X] (π : AtomPerm) (a : Atom) (x : X) :
    π •ₐ (⟪a⟫ x) = ⟪π a⟫ (π •ₐ x) := rfl

/-- `(supp x).erase a` supports the atom abstraction `⟪a⟫ x`. -/
theorem supports_erase_mkAbs {X : Type*} [NominalSet X] (a : Atom) (x : X) :
    Supports ((supp x).erase a) (⟪a⟫ x) := by
  rw [supports_iff_swap]
  intro c d hc hd
  rw [mkAbs_act, mkAbs_eq_iff]
  by_cases hcd : c = d
  · rw [hcd]; exact Or.inl ⟨by simp, by simp⟩
  · by_cases hca : c = a
    · rw [hca] at hc hcd ⊢
      have hdx : d #ₐ x :=
        (fresh_iff_not_mem_supp d x).mpr (fun h => hd (Finset.mem_erase.mpr ⟨Ne.symm hcd, h⟩))
      rw [swap_apply_left]
      exact Or.inr ⟨hdx, by rw [swap_comm]⟩
    · by_cases hda : d = a
      · rw [hda] at hd hcd ⊢
        have hcx : c #ₐ x :=
          (fresh_iff_not_mem_supp c x).mpr (fun h => hc (Finset.mem_erase.mpr ⟨hca, h⟩))
        rw [swap_apply_right]
        exact Or.inr ⟨hcx, rfl⟩
      · have hcx : c #ₐ x :=
          (fresh_iff_not_mem_supp c x).mpr (fun h => hc (Finset.mem_erase.mpr ⟨hca, h⟩))
        have hdx : d #ₐ x :=
          (fresh_iff_not_mem_supp d x).mpr (fun h => hd (Finset.mem_erase.mpr ⟨hda, h⟩))
        rw [swap_apply_of_ne (Ne.symm hca) (Ne.symm hda), swap_act_eq_of_fresh hcx hdx]
        exact Or.inl ⟨rfl, rfl⟩

/-- `AtomAbs X` is a nominal set. -/
instance instNominalSetAtomAbs {X : Type*} [NominalSet X] : NominalSet (AtomAbs X) where
  fin_supp z := by
    induction z using AtomAbs.ind with
    | _ a x => exact ⟨(supp x).erase a, supports_erase_mkAbs a x⟩

/-- **Freshness for Atom Abstractions (Gabbay & Pitts 2002, Lemma 5.1):**
`b #ₐ ⟪a⟫ x ↔ b = a ∨ b #ₐ x`. -/
theorem fresh_mkAbs_iff {X : Type*} [NominalSet X] (b a : Atom) (x : X) :
    b #ₐ (⟪a⟫ x) ↔ b = a ∨ b #ₐ x := by
  constructor
  · intro hb
    by_cases hba : b = a
    · exact Or.inl hba
    · right
      rw [fresh_iff_cofinite_swap]
      rcases (fresh_iff_cofinite_swap b (⟪a⟫ x)).mp hb with ⟨T, hT⟩
      refine ⟨T ∪ {a}, fun c hc => ?_⟩
      have hcT : c ∉ T := fun h => hc (Finset.mem_union_left _ h)
      have hca : c ≠ a := fun h => hc (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have heq : swap b c •ₐ (⟪a⟫ x) = ⟪a⟫ x := hT c hcT
      rw [mkAbs_act, swap_apply_of_ne (Ne.symm hba) (Ne.symm hca), mkAbs_eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · simpa using h
  · rintro (hba | hbx)
    · rw [hba]
      exact ⟨(supp x).erase a, supports_erase_mkAbs a x, Finset.notMem_erase a (supp x)⟩
    · refine ⟨(supp x).erase a, supports_erase_mkAbs a x, ?_⟩
      intro hmem
      exact (fresh_iff_not_mem_supp b x).mp hbx (Finset.mem_of_mem_erase hmem)

/-- A bound atom is always fresh for its own abstraction: `a #ₐ ⟪a⟫ x`. -/
theorem fresh_mkAbs_self {X : Type*} [NominalSet X] (a : Atom) (x : X) :
    a #ₐ (⟪a⟫ x) :=
  (fresh_mkAbs_iff a a x).mpr (Or.inl rfl)

/-- Smallest finite support of an atom abstraction: `supp (⟪a⟫ x) = (supp x).erase a`. -/
@[simp] theorem supp_mkAbs {X : Type*} [NominalSet X] (a : Atom) (x : X) :
    supp (⟪a⟫ x) = (supp x).erase a := by
  ext b
  rw [mem_supp_iff, fresh_mkAbs_iff, Finset.mem_erase, mem_supp_iff]
  tauto

/-- **Concretion (`concr`) of an Atom Abstraction (Pitts 2013, §4.3):**
Given `z : AtomAbs X` and a fresh atom `b #ₐ z`, `concr z b hb` extracts the unique `y : X`
such that `z = ⟪b⟫ y`. -/
def concr {X : Type*} [NominalSet X] (z : AtomAbs X) (b : Atom) (hb : b #ₐ z) : X :=
  Quotient.hrecOn (motive := fun z : AtomAbs X => b #ₐ z → X) z
    (fun p _ => swap b p.1 •ₐ p.2)
    (fun p₁ p₂ (hrel : AbsRel p₁ p₂) => by
      rcases p₁ with ⟨a₁, x₁⟩
      rcases p₂ with ⟨a₂, x₂⟩
      refine Function.hfunext ?_ ?_
      · exact congrArg (Fresh b) (Quotient.sound hrel)
      · intro h₁ h₂ _
        exact heq_of_eq (absRel_swap_eq_of_fresh_or_eq hrel
          ((fresh_mkAbs_iff b a₁ x₁).mp h₁) ((fresh_mkAbs_iff b a₂ x₂).mp h₂)))
    hb

/-- Reduction rule for concretion on `⟪a⟫ x`: `concr (⟪a⟫ x) b hb = (b a) •ₐ x`. -/
@[simp] theorem concr_mkAbs {X : Type*} [NominalSet X] (a : Atom) (x : X) (b : Atom)
    (hb : b #ₐ (⟪a⟫ x)) : concr (⟪a⟫ x) b hb = swap b a •ₐ x := rfl

/-- Concretion at the bound atom itself recovers the body `x`. -/
@[simp] theorem concr_mkAbs_self {X : Type*} [NominalSet X] (a : Atom) (x : X) :
    concr (⟪a⟫ x) a (fresh_mkAbs_self a x) = x := by
  simp

/-- Re-abstracting a concretion recovers the original abstraction: `⟪b⟫ (concr z b hb) = z`. -/
theorem mkAbs_concr {X : Type*} [NominalSet X] (z : AtomAbs X) (b : Atom) (hb : b #ₐ z) :
    (⟪b⟫ (concr z b hb)) = z := by
  induction z using AtomAbs.ind with
  | _ a x =>
    change (⟪b⟫ (swap b a •ₐ x)) = ⟪a⟫ x
    rcases (fresh_mkAbs_iff b a x).mp hb with hba | hbx
    · rw [hba]; simp
    · exact (mkAbs_swap_fresh hbx).symm

/-- Concretion is equivariant. -/
theorem concr_act {X : Type*} [NominalSet X] (π : AtomPerm) (z : AtomAbs X) (b : Atom)
    (hb : b #ₐ z) : concr (π •ₐ z) (π b) (hb.act π) = π •ₐ concr z b hb := by
  induction z using AtomAbs.ind with
  | _ a x =>
    change swap (π b) (π a) •ₐ (π •ₐ x) = π •ₐ (swap b a •ₐ x)
    exact (act_swap_act π b a x).symm

/-- **Some–Any Equivalence for the Freshness Condition for Binders (FCB):**
For an `S`-supported binary map `f : Atom → X → Y`, `a #ₐ f a x` holds for *some* `a ∉ S`
(uniformly in `x`) iff it holds for *every* `a ∉ S` (uniformly in `x`). -/
theorem fcb_some_iff_any {X Y : Type*} [PermSet X] [PermSet Y]
    {S : Finset Atom} {f : Atom → X → Y} (hf : Supports S f) :
    (∃ a : Atom, a ∉ S ∧ ∀ x : X, a #ₐ f a x) ↔ (∀ a : Atom, a ∉ S → ∀ x : X, a #ₐ f a x) := by
  constructor
  · rintro ⟨a, haS, hfa⟩ b hbS x
    have hfix : swap a b •ₐ f = f := (supports_iff_swap.mp hf) a b haS hbS
    have happ : swap a b •ₐ f a (swap a b •ₐ x) = f b x := by
      have h1 := congrFun (congrFun hfix b) x
      simpa [fun_act_apply] using h1
    have hfresh := (hfa (swap a b •ₐ x)).act (swap a b)
    rw [swap_apply_left, happ] at hfresh
    exact hfresh
  · intro hall
    exact ⟨freshAtom S, freshAtom_not_mem S, hall _ (freshAtom_not_mem S)⟩

/-- Helper evaluating a lifted binder function `f` at a fresh atom avoiding `S` and `z`. -/
private theorem liftAbs_indep {X Y : Type*} [NominalSet X] [NominalSet Y]
    {S : Finset Atom} {f : Atom → X → Y} (hf : Supports S f)
    (hfcb : ∀ a : Atom, a ∉ S → ∀ x : X, a #ₐ f a x)
    {a₁ a₂ c₁ c₂ : Atom} {x₁ x₂ : X}
    (hrel : AbsRel (a₁, x₁) (a₂, x₂))
    (hc₁S : c₁ ∉ S) (hc₁ : c₁ = a₁ ∨ c₁ #ₐ x₁)
    (hc₂S : c₂ ∉ S) (hc₂ : c₂ = a₂ ∨ c₂ #ₐ x₂) :
    f c₁ (swap c₁ a₁ •ₐ x₁) = f c₂ (swap c₂ a₂ •ₐ x₂) := by
  let y₁ : Y := f c₁ (swap c₁ a₁ •ₐ x₁)
  let y₂ : Y := f c₂ (swap c₂ a₂ •ₐ x₂)
  let d : Atom := freshAtom (S ∪ supp x₁ ∪ supp x₂ ∪ supp y₁ ∪ supp y₂ ∪ {a₁, a₂, c₁, c₂})
  have hd_not : d ∉ S ∪ supp x₁ ∪ supp x₂ ∪ supp y₁ ∪ supp y₂ ∪ {a₁, a₂, c₁, c₂} :=
    freshAtom_not_mem _
  have hdS : d ∉ S := fun h => hd_not (by simp [h])
  have hdx₁ : d #ₐ x₁ := (fresh_iff_not_mem_supp d x₁).mpr (fun h => hd_not (by simp [h]))
  have hdx₂ : d #ₐ x₂ := (fresh_iff_not_mem_supp d x₂).mpr (fun h => hd_not (by simp [h]))
  have hdy₁ : d #ₐ y₁ := (fresh_iff_not_mem_supp d y₁).mpr (fun h => hd_not (by simp [h]))
  have hdy₂ : d #ₐ y₂ := (fresh_iff_not_mem_supp d y₂).mpr (fun h => hd_not (by simp [h]))
  have hstep1 : y₁ = f d (swap d a₁ •ₐ x₁) := by
    have hfc₁ : c₁ #ₐ y₁ := hfcb c₁ hc₁S (swap c₁ a₁ •ₐ x₁)
    have hfix_y₁ : swap d c₁ •ₐ y₁ = y₁ := swap_act_eq_of_fresh hdy₁ hfc₁
    have hfix_f : swap d c₁ •ₐ f = f := (supports_iff_swap.mp hf) d c₁ hdS hc₁S
    have hcomm : swap d c₁ •ₐ f c₁ (swap c₁ a₁ •ₐ x₁) =
        f d (swap d c₁ •ₐ (swap c₁ a₁ •ₐ x₁)) := by
      have h1 := congrFun (congrFun hfix_f d) (swap d c₁ •ₐ (swap c₁ a₁ •ₐ x₁))
      simpa [fun_act_apply] using h1
    rw [← hfix_y₁]
    change swap d c₁ •ₐ f c₁ (swap c₁ a₁ •ₐ x₁) = _
    rw [hcomm, swap_swap_eq_of_fresh_or_eq hc₁ (Or.inr hdx₁)]
  have hstep2 : y₂ = f d (swap d a₂ •ₐ x₂) := by
    have hfc₂ : c₂ #ₐ y₂ := hfcb c₂ hc₂S (swap c₂ a₂ •ₐ x₂)
    have hfix_y₂ : swap d c₂ •ₐ y₂ = y₂ := swap_act_eq_of_fresh hdy₂ hfc₂
    have hfix_f : swap d c₂ •ₐ f = f := (supports_iff_swap.mp hf) d c₂ hdS hc₂S
    have hcomm : swap d c₂ •ₐ f c₂ (swap c₂ a₂ •ₐ x₂) =
        f d (swap d c₂ •ₐ (swap c₂ a₂ •ₐ x₂)) := by
      have h1 := congrFun (congrFun hfix_f d) (swap d c₂ •ₐ (swap c₂ a₂ •ₐ x₂))
      simpa [fun_act_apply] using h1
    rw [← hfix_y₂]
    change swap d c₂ •ₐ f c₂ (swap c₂ a₂ •ₐ x₂) = _
    rw [hcomm, swap_swap_eq_of_fresh_or_eq hc₂ (Or.inr hdx₂)]
  have hmid : swap d a₁ •ₐ x₁ = swap d a₂ •ₐ x₂ :=
    absRel_swap_eq_of_fresh_or_eq hrel (Or.inr hdx₁) (Or.inr hdx₂)
  exact hstep1.trans (by rw [hmid, ← hstep2])

/-- **Universal Property of Atom Abstraction (Finitely Supported Form — Gabbay & Pitts 2002,
Lemma 5.1 / Pitts 2013 Thm. 4.10):** Given an `S`-supported function `f : Atom → X → Y` satisfying
the Freshness Condition for Binders `∀ a ∉ S, ∀ x, a #ₐ f a x`, there exists a unique `S`-supported
map `g : AtomAbs X → Y` satisfying `g (⟪a⟫ x) = f a x` for all `a ∉ S` and `x : X`. -/
theorem atomAbs_universal_supported {X Y : Type*} [NominalSet X] [NominalSet Y]
    {S : Finset Atom} (f : Atom → X → Y) (hf : Supports S f)
    (hfcb : ∀ a : Atom, a ∉ S → ∀ x : X, a #ₐ f a x) :
    ∃! g : AtomAbs X → Y,
      Supports S g ∧ ∀ a : Atom, a ∉ S → ∀ x : X, g (⟪a⟫ x) = f a x := by
  let g : AtomAbs X → Y :=
    Quotient.lift
      (fun p : Atom × X =>
        let c := freshAtom (S ∪ supp p.2)
        f c (swap c p.1 •ₐ p.2))
      (fun p₁ p₂ (hrel : AbsRel p₁ p₂) => by
        rcases p₁ with ⟨a₁, x₁⟩
        rcases p₂ with ⟨a₂, x₂⟩
        dsimp
        have hc₁S : freshAtom (S ∪ supp x₁) ∉ S :=
          fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
        have hc₁x : freshAtom (S ∪ supp x₁) #ₐ x₁ :=
          (fresh_iff_not_mem_supp _ x₁).mpr
            (fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h))
        have hc₂S : freshAtom (S ∪ supp x₂) ∉ S :=
          fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
        have hc₂x : freshAtom (S ∪ supp x₂) #ₐ x₂ :=
          (fresh_iff_not_mem_supp _ x₂).mpr
            (fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h))
        exact liftAbs_indep hf hfcb hrel hc₁S (Or.inr hc₁x) hc₂S (Or.inr hc₂x))
  have hg_eval : ∀ a : Atom, a ∉ S → ∀ x : X, g (⟪a⟫ x) = f a x := by
    intro a haS x
    change f (freshAtom (S ∪ supp x)) (swap (freshAtom (S ∪ supp x)) a •ₐ x) = f a x
    have hcS : freshAtom (S ∪ supp x) ∉ S :=
      fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
    have hcx : freshAtom (S ∪ supp x) #ₐ x :=
      (fresh_iff_not_mem_supp _ x).mpr
        (fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h))
    have heq := liftAbs_indep hf hfcb ((absRel_equivalence X).refl (a, x))
      hcS (Or.inr hcx) haS (Or.inl rfl)
    simpa using heq
  have hg_supp : Supports S g := by
    intro π hπ
    funext z
    induction z using AtomAbs.ind with
    | _ a x =>
      let c : Atom := freshAtom (S ∪ supp x ∪ supp (π⁻¹ •ₐ x))
      have hcS : c ∉ S := fun h =>
        freshAtom_not_mem (S ∪ supp x ∪ supp (π⁻¹ •ₐ x))
          (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hcx : c #ₐ x :=
        (fresh_iff_not_mem_supp c x).mpr (fun h =>
          freshAtom_not_mem (S ∪ supp x ∪ supp (π⁻¹ •ₐ x))
            (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hπinv_cS : π⁻¹ c ∉ S := fun h => by
        have hfix : π (π⁻¹ c) = π⁻¹ c := hπ (π⁻¹ c) h
        rw [apply_inv_self] at hfix
        exact hcS (hfix ▸ h)
      have hmk1 : (⟪a⟫ x) = (⟪c⟫ (swap c a •ₐ x)) := mkAbs_swap_fresh hcx
      have hmk2 : π⁻¹ •ₐ (⟪a⟫ x) = (⟪π⁻¹ c⟫ (swap (π⁻¹ c) (π⁻¹ a) •ₐ (π⁻¹ •ₐ x))) := by
        rw [hmk1, mkAbs_act, act_swap_act]
      change π •ₐ g (π⁻¹ •ₐ (⟪a⟫ x)) = g (⟪a⟫ x)
      rw [hmk2, hg_eval (π⁻¹ c) hπinv_cS, hmk1, hg_eval c hcS]
      have hfix_f : π •ₐ f = f := hf π hπ
      have hcomm := congrFun (congrFun hfix_f c) (swap c a •ₐ x)
      simp only [fun_act_apply, atom_act_def] at hcomm
      rw [← hcomm, act_swap_act]
  refine ⟨g, ⟨hg_supp, hg_eval⟩, ?_⟩
  rintro g' ⟨_, hg'_eval⟩
  funext z
  induction z using AtomAbs.ind with
  | _ a x =>
    let c : Atom := freshAtom (S ∪ supp x)
    have hcS : c ∉ S := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
    have hcx : c #ₐ x :=
      (fresh_iff_not_mem_supp c x).mpr (fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h))
    have hmk : (⟪a⟫ x) = (⟪c⟫ (swap c a •ₐ x)) := mkAbs_swap_fresh hcx
    change g' (⟪a⟫ x) = g (⟪a⟫ x)
    rw [hmk, hg'_eval c hcS, hg_eval c hcS]

/-- **Universal Property of Atom Abstraction (Equivariant Form):**
Given an equivariant binary function `f : Atom → X → Y` satisfying `∀ a x, a #ₐ f a x`, there
exists a unique equivariant map `g : AtomAbs X → Y` such that `∀ a x, g (⟪a⟫ x) = f a x`. -/
theorem atomAbs_universal_equivariant {X Y : Type*} [NominalSet X] [NominalSet Y]
    (f : Atom → X → Y) (hf : EquivariantFun₂ f) (hfcb : ∀ a : Atom, ∀ x : X, a #ₐ f a x) :
    ∃! g : AtomAbs X → Y, EquivariantFun g ∧ ∀ a : Atom, ∀ x : X, g (⟪a⟫ x) = f a x := by
  have hS : Supports ∅ f := by
    intro π _
    funext a x
    change π •ₐ f (π⁻¹ a) (π⁻¹ •ₐ x) = f a x
    rw [← hf π (π⁻¹ a) (π⁻¹ •ₐ x), atom_act_def, apply_inv_self, act_inv_act]
  rcases atomAbs_universal_supported f hS (fun a _ x => hfcb a x) with ⟨g, ⟨hgS, hgeval⟩, huniq⟩
  refine ⟨g, ⟨(equivariantFun_iff_supports_empty g).mpr hgS, fun a x => hgeval a (by simp) x⟩, ?_⟩
  rintro g' ⟨hg'eq, hg'eval⟩
  exact huniq g' ⟨(equivariantFun_iff_supports_empty g').mp hg'eq, fun a _ x => hg'eval a x⟩

/-! ## 3. Concrete Nominal `λ`-Calculus (`RawLam`, `AlphaEq`, `NomLam`) -/

/-- Raw (unquotiented) λ-calculus syntax with named atoms `Atom := ℕ`. -/
inductive RawLam : Type
  -- Variable occurrence `a`.
  | var (a : Atom)
  -- Function application `t u`.
  | app (t u : RawLam)
  -- Variable-binding λ-abstraction `λa. body`.
  | lam (a : Atom) (body : RawLam)
  deriving DecidableEq, Repr

/-- Structural size of a raw λ-term (invariant under atom permutations). -/
def rawSize : RawLam → ℕ
  | .var _ => 1
  | .app t u => rawSize t + rawSize u + 1
  | .lam _ t => rawSize t + 1

/-- Computable atom permutation action on raw λ-terms (acting on both free and bound atoms). -/
def actRaw (π : AtomPerm) : RawLam → RawLam
  | .var a => .var (π a)
  | .app t u => .app (actRaw π t) (actRaw π u)
  | .lam a t => .lam (π a) (actRaw π t)

/-- `RawLam` forms a permutation set under `actRaw`. -/
instance instPermSetRawLam : PermSet RawLam where
  act := actRaw
  one_act t := by
    induction t with
    | var a => rfl
    | app t u iht ihu => exact congrArg₂ RawLam.app iht ihu
    | lam a t iht => exact congrArg (RawLam.lam a) iht
  mul_act π₁ π₂ t := by
    induction t with
    | var a => rfl
    | app t u iht ihu => exact congrArg₂ RawLam.app iht ihu
    | lam a t iht => exact congrArg (RawLam.lam (π₁ (π₂ a))) iht

/-- Reduction rules for `AtomPerm` acting on raw λ-terms. -/
@[simp] theorem actRaw_var (π : AtomPerm) (a : Atom) : π •ₐ RawLam.var a = .var (π a) := rfl

/-- Action distributes over raw application. -/
@[simp] theorem actRaw_app (π : AtomPerm) (t u : RawLam) :
    π •ₐ RawLam.app t u = .app (π •ₐ t) (π •ₐ u) := rfl

/-- Action acts on both binder and body of raw λ-abstraction. -/
@[simp] theorem actRaw_lam (π : AtomPerm) (a : Atom) (t : RawLam) :
    π •ₐ RawLam.lam a t = .lam (π a) (π •ₐ t) := rfl

/-- Structural size is strictly invariant under atom permutations. -/
@[simp] theorem rawSize_act (π : AtomPerm) (t : RawLam) : rawSize (π •ₐ t) = rawSize t := by
  induction t with
  | var _ => rfl
  | app t u iht ihu => simp [rawSize, iht, ihu]
  | lam _ t iht => simp [rawSize, iht]

/-- Finite set of all atoms (free or bound) occurring in a raw λ-term. -/
def rawAtoms : RawLam → Finset Atom
  | .var a => {a}
  | .app t u => rawAtoms t ∪ rawAtoms u
  | .lam a t => insert a (rawAtoms t)

/-- `rawAtoms t` supports the raw term `t`. -/
theorem supports_rawAtoms (t : RawLam) : Supports (rawAtoms t) t := by
  induction t with
  | var a =>
    intro π hπ
    exact congrArg RawLam.var (hπ a (Finset.mem_singleton_self a))
  | app t u iht ihu =>
    intro π hπ
    exact congrArg₂ RawLam.app
      (iht π (fun a ha => hπ a (Finset.mem_union_left _ ha)))
      (ihu π (fun a ha => hπ a (Finset.mem_union_right _ ha)))
  | lam a t iht =>
    intro π hπ
    exact congrArg₂ RawLam.lam
      (hπ a (Finset.mem_insert_self a _))
      (iht π (fun b hb => hπ b (Finset.mem_insert_of_mem hb)))

/-- `RawLam` is a nominal set. -/
instance instNominalSetRawLam : NominalSet RawLam where
  fin_supp t := ⟨rawAtoms t, supports_rawAtoms t⟩

/-- Computable finite set of free variables of a raw λ-term. -/
def freeVars : RawLam → Finset Atom
  | .var a => {a}
  | .app t u => freeVars t ∪ freeVars u
  | .lam a t => (freeVars t).erase a

/-- Free variables of a variable term. -/
@[simp] theorem freeVars_var (a : Atom) : freeVars (.var a) = {a} := rfl

/-- Free variables of an application term. -/
@[simp] theorem freeVars_app (t u : RawLam) : freeVars (.app t u) = freeVars t ∪ freeVars u := rfl

/-- Free variables of a λ-abstraction term. -/
@[simp] theorem freeVars_lam (a : Atom) (t : RawLam) :
    freeVars (.lam a t) = (freeVars t).erase a := rfl

/-- Equivariance of `freeVars`: `freeVars (π •ₐ t) = π •ₐ freeVars t`. -/
@[simp] theorem freeVars_act (π : AtomPerm) (t : RawLam) :
    freeVars (π •ₐ t) = π •ₐ freeVars t := by
  induction t with
  | var a =>
    ext b
    simp only [actRaw_var, freeVars_var, mem_act_finsetAtom, Finset.mem_singleton]
    exact eq_comm.trans ((apply_eq_iff_eq_inv_apply π a b).trans eq_comm)
  | app t u iht ihu =>
    ext b
    simp only [actRaw_app, freeVars_app, iht, ihu, Finset.mem_union, mem_act_finsetAtom]
  | lam a t iht =>
    ext b
    simp only [actRaw_lam, freeVars_lam, iht, Finset.mem_erase, mem_act_finsetAtom]
    constructor
    · rintro ⟨hba, hb⟩
      refine ⟨?_, hb⟩
      intro hinv
      exact hba (by rw [← hinv, apply_inv_self])
    · rintro ⟨hinv, hb⟩
      refine ⟨?_, hb⟩
      intro hba
      rw [hba] at hinv
      exact hinv (by simp)

/-- **Nominal α-Equivalence on Raw `λ`-Terms (Gabbay & Pitts 2002, §6):**
Inductive α-equivalence using fresh-atom swapping in the binder rule. -/
inductive AlphaEq : RawLam → RawLam → Prop
  -- Identical variable atoms are α-equivalent.
  | var (a : Atom) : AlphaEq (.var a) (.var a)
  -- Application preserves α-equivalence congruently.
  | app {t₁ t₂ u₁ u₂ : RawLam} :
      AlphaEq t₁ t₂ → AlphaEq u₁ u₂ → AlphaEq (.app t₁ u₁) (.app t₂ u₂)
  -- Two abstractions are α-equivalent when swapping both binders to a common fresh atom `c`
  -- yields α-equivalent bodies.
  | lam {a b : Atom} {t u : RawLam} (c : Atom) :
      c ∉ freeVars (.lam a t) →
      c ∉ freeVars (.lam b u) →
      AlphaEq (swap c a •ₐ t) (swap c b •ₐ u) →
      AlphaEq (.lam a t) (.lam b u)

/-- `AlphaEq` is preserved by all atom permutations. -/
theorem alphaEq_act {t u : RawLam} (π : AtomPerm) (h : AlphaEq t u) :
    AlphaEq (π •ₐ t) (π •ₐ u) := by
  induction h with
  | var a => exact AlphaEq.var (π a)
  | app _ _ iht ihu => exact AlphaEq.app iht ihu
  | @lam a b t u c hct hcu _ ih =>
    rw [actRaw_lam, actRaw_lam]
    refine AlphaEq.lam (π c) ?_ ?_ ?_
    · rw [← actRaw_lam, freeVars_act, act_mem_act_finsetAtom]; exact hct
    · rw [← actRaw_lam, freeVars_act, act_mem_act_finsetAtom]; exact hcu
    · rw [← act_swap_act, ← act_swap_act]; exact ih

/-- `AlphaEq` is an equivariant relation on `RawLam`. -/
theorem alphaEq_equivariant : EquivariantRel AlphaEq :=
  equivariantRel_iff_imp.mpr (fun π _ _ h => alphaEq_act π h)

/-- α-equivalent raw λ-terms have identical structural sizes. -/
theorem alphaEq_rawSize {t u : RawLam} (h : AlphaEq t u) : rawSize t = rawSize u := by
  induction h with
  | var _ => rfl
  | app _ _ iht ihu => simp [rawSize, iht, ihu]
  | lam _ _ _ _ ih => simp [rawSize] at ih ⊢; exact ih

/-- α-equivalent raw λ-terms have identical free-variable sets. -/
theorem alphaEq_freeVars {t u : RawLam} (h : AlphaEq t u) : freeVars t = freeVars u := by
  induction h with
  | var _ => rfl
  | app _ _ iht ihu => simp [iht, ihu]
  | @lam a b t u c hct hcu _ ih =>
    simp only [freeVars_lam] at hct hcu ⊢
    rw [← erase_swap_act_of_not_mem_erase hct, ← erase_swap_act_of_not_mem_erase hcu,
      ← freeVars_act, ← freeVars_act, ih]

/-- Reflexivity of `AlphaEq`. -/
theorem alphaEq_refl (t : RawLam) : AlphaEq t t := by
  induction t with
  | var a => exact AlphaEq.var a
  | app t u iht ihu => exact AlphaEq.app iht ihu
  | lam a t iht =>
    refine AlphaEq.lam a (Finset.notMem_erase a _) (Finset.notMem_erase a _) ?_
    simpa using iht

/-- Symmetry of `AlphaEq`. -/
theorem alphaEq_symm {t u : RawLam} (h : AlphaEq t u) : AlphaEq u t := by
  induction h with
  | var a => exact AlphaEq.var a
  | app _ _ iht ihu => exact AlphaEq.app iht ihu
  | lam c hct hcu _ ih => exact AlphaEq.lam c hcu hct ih

/-- Auxiliary size-indexed proof of fresh-swap invariance for `AlphaEq`. -/
private theorem alphaEq_swap_fresh_aux :
    ∀ n : ℕ, ∀ t : RawLam, rawSize t ≤ n →
      ∀ a b : Atom, a ∉ freeVars t → b ∉ freeVars t → AlphaEq (swap a b •ₐ t) t := by
  intro n
  induction n with
  | zero =>
    intro t hsz
    cases t <;> simp [rawSize] at hsz
  | succ n ih =>
    intro t hsz a b ha hb
    cases t with
    | var x =>
      have hxa : x ≠ a := fun h => ha (by simp [h])
      have hxb : x ≠ b := fun h => hb (by simp [h])
      rw [actRaw_var, swap_apply_of_ne hxa hxb]
      exact AlphaEq.var x
    | app t₁ t₂ =>
      simp only [rawSize, freeVars_app, Finset.mem_union, not_or] at hsz ha hb
      exact AlphaEq.app
        (ih t₁ (by omega) a b ha.1 hb.1)
        (ih t₂ (by omega) a b ha.2 hb.2)
    | lam x body =>
      simp only [rawSize] at hsz
      let c : Atom := freshAtom (freeVars body ∪ {a, b, x})
      have hc_not : c ∉ freeVars body ∪ {a, b, x} := freshAtom_not_mem _
      have hc_body : c ∉ freeVars body := fun h => hc_not (Finset.mem_union_left _ h)
      have hca : c ≠ a := fun h => hc_not (Finset.mem_union_right _ (by simp [h]))
      have hcb : c ≠ b := fun h => hc_not (Finset.mem_union_right _ (by simp [h]))
      have hfv_eq : freeVars (swap a b •ₐ RawLam.lam x body) = freeVars (.lam x body) := by
        rw [freeVars_act]
        exact (supports_iff_swap.mp (supports_finsetAtom_self (freeVars (.lam x body)))) a b ha hb
      rw [actRaw_lam]
      refine AlphaEq.lam c ?_ ?_ ?_
      · rw [← actRaw_lam, hfv_eq, freeVars_lam]
        exact fun h => hc_body (Finset.mem_of_mem_erase h)
      · rw [freeVars_lam]
        exact fun h => hc_body (Finset.mem_of_mem_erase h)
      · have hcomm : swap c (swap a b x) •ₐ (swap a b •ₐ body) =
            swap a b •ₐ (swap c x •ₐ body) := by
          symm
          rw [act_swap_act, swap_apply_of_ne hca hcb]
        rw [hcomm]
        have ha' : a ∉ freeVars (swap c x •ₐ body) := by
          rw [freeVars_act, mem_act_finsetAtom, swap_inv]
          by_cases hax : a = x
          · rw [hax, swap_apply_right]; exact hc_body
          · rw [swap_apply_of_ne (Ne.symm hca) hax]
            exact fun h => ha (Finset.mem_erase.mpr ⟨hax, h⟩)
        have hb' : b ∉ freeVars (swap c x •ₐ body) := by
          rw [freeVars_act, mem_act_finsetAtom, swap_inv]
          by_cases hbx : b = x
          · rw [hbx, swap_apply_right]; exact hc_body
          · rw [swap_apply_of_ne (Ne.symm hcb) hbx]
            exact fun h => hb (Finset.mem_erase.mpr ⟨hbx, h⟩)
        exact ih (swap c x •ₐ body) (by rw [rawSize_act]; omega) a b ha' hb'

/-- **Fresh-Swap Invariance for Nominal α-Equivalence:**
Swapping any two atoms not free in `t` yields an α-equivalent term. -/
theorem alphaEq_swap_fresh {t : RawLam} {a b : Atom}
    (ha : a ∉ freeVars t) (hb : b ∉ freeVars t) : AlphaEq (swap a b •ₐ t) t :=
  alphaEq_swap_fresh_aux (rawSize t) t (le_refl _) a b ha hb

/-- Re-swapping identity modulo `AlphaEq` for any fresh-or-bound atoms `c, d`. -/
theorem alphaEq_swap_swap {a c d : Atom} {body : RawLam}
    (hc : c ∉ freeVars (.lam a body)) (hd : d ∉ freeVars (.lam a body)) :
    AlphaEq (swap d c •ₐ (swap c a •ₐ body)) (swap d a •ₐ body) := by
  by_cases hc_eq : c = a
  · rw [hc_eq]; simpa using alphaEq_refl (swap d a •ₐ body)
  · by_cases hd_eq : d = a
    · rw [hd_eq, swap_comm a c, swap_act_swap_act, swap_self_act]
      exact alphaEq_refl body
    · by_cases hdc : d = c
      · rw [hdc]; simpa using alphaEq_refl (swap c a •ₐ body)
      · have hc_not : c ∉ freeVars body := fun h => hc (Finset.mem_erase.mpr ⟨hc_eq, h⟩)
        have hd_not : d ∉ freeVars body := fun h => hd (Finset.mem_erase.mpr ⟨hd_eq, h⟩)
        rw [← mul_act, swap_mul_swap_comm_fresh hc_eq hd_eq hdc, mul_act]
        exact alphaEq_act (swap d a) (alphaEq_swap_fresh hd_not hc_not)

/-- Auxiliary size-indexed proof of transitivity for `AlphaEq`. -/
private theorem alphaEq_trans_aux :
    ∀ n : ℕ, ∀ t₁ t₂ t₃ : RawLam, rawSize t₁ ≤ n →
      AlphaEq t₁ t₂ → AlphaEq t₂ t₃ → AlphaEq t₁ t₃ := by
  intro n
  induction n with
  | zero =>
    intro t₁ _ _ hsz
    cases t₁ <;> simp [rawSize] at hsz
  | succ n ih =>
    intro t₁ t₂ t₃ hsz h₁₂ h₂₃
    cases h₁₂ with
    | var a => exact h₂₃
    | app ht₁ hu₁ =>
      cases h₂₃ with
      | app ht₂ hu₂ =>
        simp only [rawSize] at hsz
        exact AlphaEq.app (ih _ _ _ (by omega) ht₁ ht₂) (ih _ _ _ (by omega) hu₁ hu₂)
    | @lam a₁ a₂ b₁ b₂ c₁ hc₁₁ hc₁₂ hbody₁ =>
      cases h₂₃ with
      | @lam _ a₃ _ b₃ c₂ hc₂₂ hc₂₃ hbody₂ =>
        simp only [rawSize] at hsz
        let d : Atom := freshAtom (freeVars b₁ ∪ freeVars b₂ ∪ freeVars b₃ ∪ {a₁, a₂, a₃})
        have hd_not : d ∉ freeVars b₁ ∪ freeVars b₂ ∪ freeVars b₃ ∪ {a₁, a₂, a₃} :=
          freshAtom_not_mem _
        have hd₁ : d ∉ freeVars (.lam a₁ b₁) := fun h =>
          hd_not (by simp [Finset.mem_of_mem_erase h])
        have hd₂ : d ∉ freeVars (.lam a₂ b₂) := fun h =>
          hd_not (by simp [Finset.mem_of_mem_erase h])
        have hd₃ : d ∉ freeVars (.lam a₃ b₃) := fun h =>
          hd_not (by simp [Finset.mem_of_mem_erase h])
        have hsz₂ : rawSize b₂ ≤ n := by
          have := alphaEq_rawSize hbody₁
          simp only [rawSize_act] at this
          omega
        have hstep1 : AlphaEq (swap d a₁ •ₐ b₁) (swap d a₂ •ₐ b₂) := by
          have hp1 : AlphaEq (swap d a₁ •ₐ b₁) (swap d c₁ •ₐ (swap c₁ a₁ •ₐ b₁)) :=
            alphaEq_symm (alphaEq_swap_swap hc₁₁ hd₁)
          have hp2 : AlphaEq (swap d c₁ •ₐ (swap c₁ a₁ •ₐ b₁))
              (swap d c₁ •ₐ (swap c₁ a₂ •ₐ b₂)) :=
            alphaEq_act (swap d c₁) hbody₁
          have hp3 : AlphaEq (swap d c₁ •ₐ (swap c₁ a₂ •ₐ b₂)) (swap d a₂ •ₐ b₂) :=
            alphaEq_swap_swap hc₁₂ hd₂
          exact ih _ _ _ (by rw [rawSize_act]; omega)
            (ih _ _ _ (by rw [rawSize_act]; omega) hp1 hp2) hp3
        have hstep2 : AlphaEq (swap d a₂ •ₐ b₂) (swap d a₃ •ₐ b₃) := by
          have hp1 : AlphaEq (swap d a₂ •ₐ b₂) (swap d c₂ •ₐ (swap c₂ a₂ •ₐ b₂)) :=
            alphaEq_symm (alphaEq_swap_swap hc₂₂ hd₂)
          have hp2 : AlphaEq (swap d c₂ •ₐ (swap c₂ a₂ •ₐ b₂))
              (swap d c₂ •ₐ (swap c₂ a₃ •ₐ b₃)) :=
            alphaEq_act (swap d c₂) hbody₂
          have hp3 : AlphaEq (swap d c₂ •ₐ (swap c₂ a₃ •ₐ b₃)) (swap d a₃ •ₐ b₃) :=
            alphaEq_swap_swap hc₂₃ hd₃
          exact ih _ _ _ (by rw [rawSize_act]; exact hsz₂)
            (ih _ _ _ (by rw [rawSize_act]; exact hsz₂) hp1 hp2) hp3
        exact AlphaEq.lam d hd₁ hd₃ (ih _ _ _ (by rw [rawSize_act]; omega) hstep1 hstep2)

/-- Transitivity of `AlphaEq`. -/
theorem alphaEq_trans {t₁ t₂ t₃ : RawLam} (h₁₂ : AlphaEq t₁ t₂) (h₂₃ : AlphaEq t₂ t₃) :
    AlphaEq t₁ t₃ :=
  alphaEq_trans_aux (rawSize t₁) t₁ t₂ t₃ (le_refl _) h₁₂ h₂₃

/-- `AlphaEq` is an equivalence relation on `RawLam`. -/
theorem alphaEq_equivalence : Equivalence AlphaEq where
  refl := alphaEq_refl
  symm := alphaEq_symm
  trans := alphaEq_trans

/-- **Some–Any Binder Inversion for `AlphaEq`:**
`AlphaEq (.lam a t) (.lam b u)` holds iff `(d a) •ₐ t` and `(d b) •ₐ u` are α-equivalent for
*every* atom `d` not free in either abstraction. -/
theorem alphaEq_lam_iff_forall (a b : Atom) (t u : RawLam) :
    AlphaEq (.lam a t) (.lam b u) ↔
      ∀ d : Atom, d ∉ freeVars (.lam a t) → d ∉ freeVars (.lam b u) →
        AlphaEq (swap d a •ₐ t) (swap d b •ₐ u) := by
  constructor
  · intro h d hdt hdu
    cases h with
    | lam c hct hcu hbody =>
      have hp1 := alphaEq_symm (alphaEq_swap_swap hct hdt)
      have hp2 := alphaEq_act (swap d c) hbody
      have hp3 := alphaEq_swap_swap hcu hdu
      exact alphaEq_trans (alphaEq_trans hp1 hp2) hp3
  · intro hall
    let d : Atom := freshAtom (freeVars (.lam a t) ∪ freeVars (.lam b u))
    have hdt : d ∉ freeVars (.lam a t) := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
    have hdu : d ∉ freeVars (.lam b u) := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
    exact AlphaEq.lam d hdt hdu (hall d hdt hdu)

/-- Kernel-computable boolean decision procedure for nominal α-equivalence on `RawLam`. -/
def alphaEqBool : RawLam → RawLam → Bool
  | .var a, .var b => decide (a = b)
  | .app t₁ u₁, .app t₂ u₂ => alphaEqBool t₁ t₂ && alphaEqBool u₁ u₂
  | .lam a t, .lam b u =>
    let c := freshAtom (freeVars (.lam a t) ∪ freeVars (.lam b u))
    alphaEqBool (swap c a •ₐ t) (swap c b •ₐ u)
  | _, _ => false
termination_by t _ => rawSize t
decreasing_by
  · simp [rawSize]; omega
  · simp [rawSize]; omega
  · simp [rawSize]

/-- Auxiliary size-indexed soundness & completeness of `alphaEqBool`. -/
private theorem alphaEqBool_eq_true_iff_aux :
    ∀ n : ℕ, ∀ t u : RawLam, rawSize t ≤ n → (alphaEqBool t u = true ↔ AlphaEq t u) := by
  intro n
  induction n with
  | zero =>
    intro t _ hsz
    cases t <;> simp [rawSize] at hsz
  | succ n ih =>
    intro t u hsz
    cases t with
    | var a =>
      cases u with
      | var b =>
        simp only [alphaEqBool, decide_eq_true_eq]
        exact ⟨fun h => h ▸ AlphaEq.var a, fun h => by cases h; rfl⟩
      | app _ _ => simp [alphaEqBool]; intro h; cases h
      | lam _ _ => simp [alphaEqBool]; intro h; cases h
    | app t₁ t₂ =>
      cases u with
      | var _ => simp [alphaEqBool]; intro h; cases h
      | app u₁ u₂ =>
        simp only [rawSize] at hsz
        simp only [alphaEqBool, Bool.and_eq_true, ih t₁ u₁ (by omega), ih t₂ u₂ (by omega)]
        exact ⟨fun ⟨h1, h2⟩ => AlphaEq.app h1 h2, fun h => by cases h with | app h1 h2 => exact ⟨h1, h2⟩⟩
      | lam _ _ => simp [alphaEqBool]; intro h; cases h
    | lam a t =>
      cases u with
      | var _ => simp [alphaEqBool]; intro h; cases h
      | app _ _ => simp [alphaEqBool]; intro h; cases h
      | lam b u =>
        simp only [rawSize] at hsz
        rw [alphaEqBool]
        let c := freshAtom (freeVars (.lam a t) ∪ freeVars (.lam b u))
        have hct : c ∉ freeVars (.lam a t) := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
        have hcu : c ∉ freeVars (.lam b u) := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
        rw [ih (swap c a •ₐ t) (swap c b •ₐ u) (by rw [rawSize_act]; omega)]
        constructor
        · intro h; exact AlphaEq.lam c hct hcu h
        · intro h; exact (alphaEq_lam_iff_forall a b t u).mp h c hct hcu

/-- `alphaEqBool` is sound and complete for `AlphaEq`. -/
theorem alphaEqBool_eq_true_iff (t u : RawLam) : alphaEqBool t u = true ↔ AlphaEq t u :=
  alphaEqBool_eq_true_iff_aux (rawSize t) t u (le_refl _)

/-- Nominal α-equivalence `AlphaEq` is decidable via `alphaEqBool`. -/
instance instDecidableRelAlphaEq : DecidableRel AlphaEq := fun t u =>
  decidable_of_iff (alphaEqBool t u = true) (alphaEqBool_eq_true_iff t u)

/-- Setoid of raw λ-terms modulo nominal α-equivalence. -/
def alphaSetoid : Setoid RawLam where
  r := AlphaEq
  iseqv := alphaEq_equivalence

/-- **Nominal `λ`-Calculus (`NomLam`):** Quotient of raw λ-terms modulo nominal α-equivalence. -/
def NomLam : Type := Quotient alphaSetoid

namespace NomLam

/-- Canonical quotient map from raw λ-terms to α-equivalence classes. -/
def mk (t : RawLam) : NomLam := Quotient.mk alphaSetoid t

/-- Unary induction principle presenting `NomLam` elements directly as `mk r`. -/
@[elab_as_elim]
theorem ind {P : NomLam → Prop} (h : ∀ r : RawLam, P (mk r)) (t : NomLam) : P t :=
  Quotient.inductionOn t h

/-- Binary induction principle presenting pairs of `NomLam` elements directly as `mk r, mk s`. -/
@[elab_as_elim]
theorem ind₂ {P : NomLam → NomLam → Prop} (h : ∀ r s : RawLam, P (mk r) (mk s))
    (t u : NomLam) : P t u :=
  Quotient.inductionOn₂ t u h

/-- Equality in `NomLam` is equivalent to `AlphaEq` on raw representatives. -/
theorem mk_eq_iff (t u : RawLam) : mk t = mk u ↔ AlphaEq t u :=
  Quotient.eq (r := alphaSetoid)

/-- Variable constructor on `NomLam`. -/
def var (a : Atom) : NomLam := mk (.var a)

/-- Application constructor on `NomLam`. -/
def app : NomLam → NomLam → NomLam :=
  Quotient.lift₂ (fun t u => mk (.app t u))
    (fun _ _ _ _ (ht : AlphaEq _ _) (hu : AlphaEq _ _) => Quotient.sound (AlphaEq.app ht hu))

/-- Abstraction constructor on `NomLam`. -/
def lam (a : Atom) : NomLam → NomLam :=
  Quotient.lift (fun t => mk (.lam a t))
    (fun _ _ (h : AlphaEq _ _) => Quotient.sound (AlphaEq.lam a (Finset.notMem_erase a _)
      (Finset.notMem_erase a _) (by simpa using h)))

/-- Computation rule for `NomLam.app` on quotient representatives. -/
@[simp] theorem app_mk (t u : RawLam) : app (mk t) (mk u) = mk (.app t u) := rfl

/-- Computation rule for `NomLam.lam` on quotient representatives. -/
@[simp] theorem lam_mk (a : Atom) (t : RawLam) : lam a (mk t) = mk (.lam a t) := rfl

/-- Permutation action lifted to `NomLam`. -/
def actNom (π : AtomPerm) : NomLam → NomLam :=
  Quotient.lift (fun t => mk (π •ₐ t))
    (fun _ _ (h : AlphaEq _ _) => Quotient.sound (alphaEq_act π h))

/-- `NomLam` is a `PermSet`. -/
instance instPermSetNomLam : PermSet NomLam where
  act := actNom
  one_act t := by
    induction t using ind with
    | _ r => exact congrArg mk (one_act r)
  mul_act π₁ π₂ t := by
    induction t using ind with
    | _ r => exact congrArg mk (mul_act π₁ π₂ r)

/-- Action commutes with the quotient map `mk`. -/
@[simp] theorem act_mk (π : AtomPerm) (t : RawLam) : π •ₐ mk t = mk (π •ₐ t) := rfl

/-- Action on a nominal variable. -/
@[simp] theorem act_var (π : AtomPerm) (a : Atom) : π •ₐ var a = var (π a) := rfl

/-- Action distributes over nominal application. -/
@[simp] theorem act_app (π : AtomPerm) (t u : NomLam) :
    π •ₐ app t u = app (π •ₐ t) (π •ₐ u) := by
  induction t, u using ind₂ with
  | _ _ _ => rfl

/-- Action distributes over nominal λ-abstraction. -/
@[simp] theorem act_lam (π : AtomPerm) (a : Atom) (t : NomLam) :
    π •ₐ lam a t = lam (π a) (π •ₐ t) := by
  induction t using ind with
  | _ _ => rfl

/-- Free-variable set lifted to `NomLam` (well-defined by `alphaEq_freeVars`). -/
def fv : NomLam → Finset Atom :=
  Quotient.lift freeVars (fun _ _ (h : AlphaEq _ _) => alphaEq_freeVars h)

/-- Free variables of a quotient representative. -/
@[simp] theorem fv_mk (t : RawLam) : fv (mk t) = freeVars t := rfl

/-- Free variables of a nominal variable. -/
@[simp] theorem fv_var (a : Atom) : fv (var a) = {a} := rfl

/-- Free variables of a nominal application. -/
@[simp] theorem fv_app (t u : NomLam) : fv (app t u) = fv t ∪ fv u := by
  induction t, u using ind₂ with
  | _ _ _ => rfl

/-- Free variables of a nominal λ-abstraction. -/
@[simp] theorem fv_lam (a : Atom) (t : NomLam) : fv (lam a t) = (fv t).erase a := by
  induction t using ind with
  | _ _ => rfl

/-- Equivariance of `NomLam.fv`. -/
@[simp] theorem fv_act (π : AtomPerm) (t : NomLam) : fv (π •ₐ t) = π •ₐ fv t := by
  induction t using ind with
  | _ r => exact freeVars_act π r

/-- Every `NomLam` term is supported by its finite set of free variables `fv t`. -/
theorem supports_fv (t : NomLam) : Supports (fv t) t := by
  induction t using ind with
  | _ r =>
    rw [supports_iff_swap]
    intro a b ha hb
    rw [act_mk, mk_eq_iff]
    exact alphaEq_swap_fresh ha hb

/-- **`NomLam` is a Nominal Set (Gabbay & Pitts 2002, §6).** -/
instance instNominalSetNomLam : NominalSet NomLam where
  fin_supp t := ⟨fv t, supports_fv t⟩

/-- **Smallest Finite Support of `NomLam` Equals Free Variables:**
For every α-equivalence class `t : NomLam`, `supp t = t.fv`. -/
@[simp] theorem supp_eq_fv (t : NomLam) : supp t = fv t := by
  symm
  refine eq_supp_of_supports_of_subset (supports_fv t) ?_
  intro S hS a ha
  by_contra haS
  let b : Atom := freshAtom (S ∪ fv t)
  have hbS : b ∉ S := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
  have hbfv : b ∉ fv t := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
  have hfix : swap a b •ₐ t = t := (supports_iff_swap.mp hS) a b haS hbS
  have hfv_fix : swap a b •ₐ fv t = fv t := by rw [← fv_act, hfix]
  have hb_in : b ∈ swap a b •ₐ fv t := by
    rw [mem_act_finsetAtom, swap_inv, swap_apply_right]
    exact ha
  rw [hfv_fix] at hb_in
  exact hbfv hb_in

/-- Freshness in `NomLam` is exactly non-membership in free variables: `a #ₐ t ↔ a ∉ t.fv`. -/
theorem fresh_iff_not_mem_fv (a : Atom) (t : NomLam) : a #ₐ t ↔ a ∉ fv t := by
  rw [fresh_iff_not_mem_supp, supp_eq_fv]

/-- Freshness for a nominal variable: `a #ₐ var b ↔ a ≠ b`. -/
theorem fresh_var_iff (a b : Atom) : a #ₐ var b ↔ a ≠ b := by
  simp [fresh_iff_not_mem_fv]

/-- Freshness for a nominal application: `a #ₐ app t u ↔ a #ₐ t ∧ a #ₐ u`. -/
theorem fresh_app_iff (a : Atom) (t u : NomLam) : a #ₐ app t u ↔ a #ₐ t ∧ a #ₐ u := by
  simp [fresh_iff_not_mem_fv]

/-- Freshness for a nominal λ-abstraction: `a #ₐ lam b t ↔ a = b ∨ a #ₐ t`. -/
theorem fresh_lam_iff (a b : Atom) (t : NomLam) : a #ₐ lam b t ↔ a = b ∨ a #ₐ t := by
  simp only [fresh_iff_not_mem_fv, fv_lam, Finset.mem_erase, not_and]
  tauto

/-- A bound variable is always fresh for its λ-abstraction: `a #ₐ lam a t`. -/
theorem fresh_lam_self (a : Atom) (t : NomLam) : a #ₐ lam a t :=
  (fresh_lam_iff a a t).mpr (Or.inl rfl)

/-- Renaming a λ-binder to a fresh atom preserves the `NomLam` term. -/
theorem lam_swap_fresh {a b : Atom} {t : NomLam} (hb : b #ₐ t) :
    lam a t = lam b (swap b a •ₐ t) := by
  induction t using ind with
  | _ r =>
    have hbr : b ∉ freeVars r := (fresh_iff_not_mem_fv b (mk r)).mp hb
    rw [lam_mk, act_mk, lam_mk, mk_eq_iff]
    refine AlphaEq.lam b ?_ (Finset.notMem_erase b _) ?_
    · rw [freeVars_lam]; exact fun h => hbr (Finset.mem_of_mem_erase h)
    · simp [alphaEq_refl]

/-- **Exact Bridge Between `NomLam.lam` and `AtomAbs NomLam`:**
Two nominal λ-abstractions are equal iff the corresponding atom abstractions in `AtomAbs NomLam`
are equal. -/
theorem lam_eq_iff_mkAbs_eq (a b : Atom) (t u : NomLam) :
    lam a t = lam b u ↔ (⟪a⟫ t) = (⟪b⟫ u) := by
  induction t, u using ind₂ with
  | _ r s =>
    rw [lam_mk, lam_mk, mk_eq_iff, mkAbs_eq_iff_exists_fresh]
    constructor
    · intro h
      cases h with
      | lam c hcr hcs hbody =>
        let d : Atom := freshAtom (freeVars r ∪ freeVars s ∪ {a, b})
        have hd_not : d ∉ freeVars r ∪ freeVars s ∪ {a, b} := freshAtom_not_mem _
        have hda : d ≠ a := fun h => hd_not (by simp [h])
        have hdb : d ≠ b := fun h => hd_not (by simp [h])
        have hdr : d ∉ freeVars r := fun h => hd_not (by simp [h])
        have hds : d ∉ freeVars s := fun h => hd_not (by simp [h])
        have hbody' : AlphaEq (swap d a •ₐ r) (swap d b •ₐ s) :=
          (alphaEq_lam_iff_forall a b r s).mp (AlphaEq.lam c hcr hcs hbody) d
            (fun h => hdr (Finset.mem_of_mem_erase h))
            (fun h => hds (Finset.mem_of_mem_erase h))
        refine ⟨d, ?_, (mk_eq_iff _ _).mpr hbody'⟩
        rw [fresh_prod_iff, fresh_prod_iff, fresh_prod_iff,
          fresh_atom_iff, fresh_atom_iff, fresh_iff_not_mem_fv, fresh_iff_not_mem_fv]
        exact ⟨⟨hda, hdr⟩, ⟨hdb, hds⟩⟩
    · rintro ⟨c, hc, heq⟩
      have hc1 := ((fresh_prod_iff c _ _).mp hc).1
      have hc2 := ((fresh_prod_iff c _ _).mp hc).2
      have hcr : c ∉ freeVars r :=
        (fresh_iff_not_mem_fv c (mk r)).mp ((fresh_prod_iff c _ _).mp hc1).2
      have hcs : c ∉ freeVars s :=
        (fresh_iff_not_mem_fv c (mk s)).mp ((fresh_prod_iff c _ _).mp hc2).2
      refine AlphaEq.lam c
        (fun h => hcr (Finset.mem_of_mem_erase h))
        (fun h => hcs (Finset.mem_of_mem_erase h)) ?_
      exact (mk_eq_iff _ _).mp heq

/-- Injectivity of `NomLam.var`. -/
theorem var_injective {a b : Atom} (h : var a = var b) : a = b := by
  have hα := (mk_eq_iff (.var a) (.var b)).mp h
  cases hα
  rfl

/-- Injectivity of `NomLam.app`. -/
theorem app_injective {t₁ t₂ u₁ u₂ : NomLam} (h : app t₁ u₁ = app t₂ u₂) :
    t₁ = t₂ ∧ u₁ = u₂ := by
  induction t₁, t₂ using ind₂ with
  | _ r₁ r₂ =>
    induction u₁, u₂ using ind₂ with
    | _ s₁ s₂ =>
      have hα := (mk_eq_iff (.app r₁ s₁) (.app r₂ s₂)).mp h
      cases hα with
      | app hr hs => exact ⟨(mk_eq_iff _ _).mpr hr, (mk_eq_iff _ _).mpr hs⟩

/-- Constructor disjointness: a variable is never equal to an application. -/
theorem var_ne_app (a : Atom) (t u : NomLam) : var a ≠ app t u := by
  induction t, u using ind₂ with
  | _ r s =>
    intro h
    have hα := (mk_eq_iff (.var a) (.app r s)).mp h
    cases hα

/-- Constructor disjointness: a variable is never equal to an abstraction. -/
theorem var_ne_lam (a b : Atom) (t : NomLam) : var a ≠ lam b t := by
  induction t using ind with
  | _ r =>
    intro h
    have hα := (mk_eq_iff (.var a) (.lam b r)).mp h
    cases hα

/-- Constructor disjointness: an application is never equal to an abstraction. -/
theorem app_ne_lam (t u : NomLam) (a : Atom) (body : NomLam) : app t u ≠ lam a body := by
  induction t, u using ind₂ with
  | _ r s =>
    induction body using ind with
    | _ b =>
      intro h
      have hα := (mk_eq_iff (.app r s) (.lam a b)).mp h
      cases hα

end NomLam

end PNP.GP02AlphaEquivAndAbstractionCore
