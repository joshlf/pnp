/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import PNP.Brzoz64ExtendedRegexDerivCore

/-!
# Brzozowski's Theorem 5.2 (ACI Derivative Finiteness) and Direct Symbolic DFA Compilation

This module formalizes Sections 4–5 of Janusz A. Brzozowski, *Derivatives of Regular Expressions*,
*Journal of the ACM* **11**(4):481–494 (October 1964), `doi:10.1145/321239.321249`:

1. **Constructive Derivative Bounding Superset (`derivBoundSet`) and Theorem 5.2
   (`brzoz64_aci_derivatives_finite`):** By structural induction on `ExtRegex α` (including full
   Boolean `inter` and `compl`), we construct an explicit finite superset `derivBoundSet r` closed
   under `derivACI a` and containing `normACI r`, with exact constructive cardinality bounds:
   - `|D(r + s)| ≤ |D(r)| · |D(s)|` (`card_derivBoundSet_add`),
   - `|D(r ∩ s)| ≤ |D(r)| · |D(s)|` (`card_derivBoundSet_inter`),
   - `|D(¬r)| ≤ |D(r)|` (`card_derivBoundSet_compl`),
   - `|D(r · s)| ≤ |D(r)| · 2^{|D(s)|}` (`card_derivBoundSet_mul`),
   - `|D(r*)| ≤ 2^{|D(r)|}` (`card_derivBoundSet_star`).
   Note that Theorem 5.2 holds over any linearly ordered alphabet `α` (even infinite).
2. **Exact Reachable Derivative Closure and Direct Symbolic DFA (`brzozowskiDFA`):** Over any
   finite linearly ordered alphabet `[Fintype α] [LinearOrder α]`, bounded early-stopping fixpoint
   closure (`reachFixpoint`) inside `derivBoundSet r` computes the exact finite set
   `reachableDerivs r` of reachable ACI-normalized derivatives, yielding a finite-state DFA
   `brzozowskiDFA r` with `(brzozowskiDFA r).accepts = r.lang` (`brzozowskiDFA_accepts_eq`).
3. **Computable Emptiness, Inclusion, and Equivalence Deciders (`decideExtRegexEmpty`,
   `decideExtRegexSubset`, `decideExtRegexEquiv`):** Using the Boolean connectives `inter` and
   `compl` directly (`symmDiff r₁ r₂`), we obtain computable, kernel-verified decision procedures
   for emptiness, language inclusion, and language equivalence of arbitrary extended regular
   expressions.
-/

set_option autoImplicit false

namespace PNP.Brzoz64ACIFinitenessAndDFACore

open PNP.Brzoz64ExtendedRegexDerivCore

/-! ## Section 1: Constructive Finite Bounding Superset and Theorem 5.2 -/

/-- Canonical term `(d · normACI s) + ∑ T` appearing in ACI-normalized derivatives of `r · s`. -/
def mulTerm {α : Type} [LinearOrder α]
    (s d : ExtRegex α) (T : Finset (ExtRegex α)) : ExtRegex α :=
  mkAdd (mkMul d (normACI s)) (aciSum T)

/-- Canonical sum `∑_{d ∈ S} (d · (normACI r)*)` appearing in ACI-normalized derivatives of
`r*`. -/
def starSum {α : Type} [LinearOrder α]
    (r : ExtRegex α) (S : Finset (ExtRegex α)) : ExtRegex α :=
  aciSum (S.image (fun d => mkMul d (.star (normACI r))))

/-- Constructive finite superset bounding all ACI-normalized word derivatives of `r`. -/
def derivBoundSet {α : Type} [LinearOrder α] : ExtRegex α → Finset (ExtRegex α)
  | .zero => {.zero}
  | .one => {.one, .zero}
  | .char a => {.char a, .one, .zero}
  | .add r s => (derivBoundSet r ×ˢ derivBoundSet s).image (fun p => mkAdd p.1 p.2)
  | .inter r s => (derivBoundSet r ×ˢ derivBoundSet s).image (fun p => .inter p.1 p.2)
  | .compl r => (derivBoundSet r).image .compl
  | .mul r s =>
    (derivBoundSet r ×ˢ (derivBoundSet s).powerset).image (fun p => mulTerm s p.1 p.2)
  | .star r =>
    insert (.star (normACI r))
      (((derivBoundSet r).powerset.filter Finset.Nonempty).image (starSum r))

/-- Cardinality of `derivBoundSet zero` is `1`. -/
theorem card_derivBoundSet_zero {α : Type} [LinearOrder α] :
    (derivBoundSet (.zero : ExtRegex α)).card = 1 := rfl

/-- Cardinality of `derivBoundSet one` is `2`. -/
theorem card_derivBoundSet_one {α : Type} [LinearOrder α] :
    (derivBoundSet (.one : ExtRegex α)).card = 2 := by
  simp [derivBoundSet]

/-- Cardinality of `derivBoundSet (char a)` is `3`. -/
theorem card_derivBoundSet_char {α : Type} [LinearOrder α] (a : α) :
    (derivBoundSet (ExtRegex.char a)).card = 3 := by
  simp [derivBoundSet]

/-- Brzozowski bound for union: `|D(r + s)| ≤ |D(r)| · |D(s)|`. -/
theorem card_derivBoundSet_add {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    (derivBoundSet (r.add s)).card ≤ (derivBoundSet r).card * (derivBoundSet s).card := by
  simpa [derivBoundSet, Finset.card_product] using
    (Finset.card_image_le (s := derivBoundSet r ×ˢ derivBoundSet s) (f := fun p => mkAdd p.1 p.2))

/-- Brzozowski bound for intersection: `|D(r ∩ s)| ≤ |D(r)| · |D(s)|`. -/
theorem card_derivBoundSet_inter {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    (derivBoundSet (r.inter s)).card ≤ (derivBoundSet r).card * (derivBoundSet s).card := by
  simpa [derivBoundSet, Finset.card_product] using
    (Finset.card_image_le (s := derivBoundSet r ×ˢ derivBoundSet s) (f := fun p => ExtRegex.inter p.1 p.2))

/-- Brzozowski bound for complement: `|D(¬r)| ≤ |D(r)|`. -/
theorem card_derivBoundSet_compl {α : Type} [LinearOrder α] (r : ExtRegex α) :
    (derivBoundSet r.compl).card ≤ (derivBoundSet r).card := by
  simpa [derivBoundSet] using Finset.card_image_le

/-- Brzozowski bound for concatenation: `|D(r · s)| ≤ |D(r)| · 2^{|D(s)|}`. -/
theorem card_derivBoundSet_mul {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    (derivBoundSet (r.mul s)).card ≤ (derivBoundSet r).card * 2 ^ (derivBoundSet s).card := by
  simpa [derivBoundSet, Finset.card_product, Finset.card_powerset] using
    (Finset.card_image_le (s := derivBoundSet r ×ˢ (derivBoundSet s).powerset)
      (f := fun p => mulTerm s p.1 p.2))

/-- Brzozowski bound for Kleene star: `|D(r*)| ≤ 2^{|D(r)|}`. -/
theorem card_derivBoundSet_star {α : Type} [LinearOrder α] (r : ExtRegex α) :
    (derivBoundSet r.star).card ≤ 2 ^ (derivBoundSet r).card := by
  simp only [derivBoundSet]
  have hfilt : ((derivBoundSet r).powerset.filter Finset.Nonempty) =
      (derivBoundSet r).powerset.erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  have hmem : (∅ : Finset (ExtRegex α)) ∈ (derivBoundSet r).powerset :=
    Finset.empty_mem_powerset _
  have hcard_erase : ((derivBoundSet r).powerset.erase ∅).card =
      2 ^ (derivBoundSet r).card - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_powerset]
  have hpos : 1 ≤ 2 ^ (derivBoundSet r).card := Nat.one_le_two_pow
  calc (insert (ExtRegex.star (normACI r))
        (((derivBoundSet r).powerset.filter Finset.Nonempty).image (starSum r))).card
      ≤ (((derivBoundSet r).powerset.filter Finset.Nonempty).image (starSum r)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ ((derivBoundSet r).powerset.filter Finset.Nonempty).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = 2 ^ (derivBoundSet r).card - 1 + 1 := by rw [hfilt, hcard_erase]
    _ = 2 ^ (derivBoundSet r).card := Nat.sub_add_cancel hpos

/-- Explicit numeric upper bound on the number of ACI-normalized derivatives of `r`
(Brzozowski 1964, Theorem 5.2), computed in arithmetic without materializing `derivBoundSet r`. -/
def derivBoundCard {α : Type} : ExtRegex α → Nat
  | .zero => 1
  | .one => 2
  | .char _ => 3
  | .add r s => derivBoundCard r * derivBoundCard s
  | .inter r s => derivBoundCard r * derivBoundCard s
  | .compl r => derivBoundCard r
  | .mul r s => derivBoundCard r * 2 ^ derivBoundCard s
  | .star r => 2 ^ derivBoundCard r

/-- `(derivBoundSet r).card ≤ derivBoundCard r` for every extended regular expression `r`. -/
theorem card_derivBoundSet_le_derivBoundCard {α : Type} [LinearOrder α] (r : ExtRegex α) :
    (derivBoundSet r).card ≤ derivBoundCard r := by
  induction r with
  | zero => simp [derivBoundCard, card_derivBoundSet_zero]
  | one => simp [derivBoundCard, card_derivBoundSet_one]
  | char a => simp [derivBoundCard, card_derivBoundSet_char]
  | add r s ihr ihs =>
    exact (card_derivBoundSet_add r s).trans (Nat.mul_le_mul ihr ihs)
  | inter r s ihr ihs =>
    exact (card_derivBoundSet_inter r s).trans (Nat.mul_le_mul ihr ihs)
  | compl r ihr =>
    exact (card_derivBoundSet_compl r).trans ihr
  | mul r s ihr ihs =>
    exact (card_derivBoundSet_mul r s).trans
      (Nat.mul_le_mul ihr (Nat.pow_le_pow_right (by omega) ihs))
  | star r ihr =>
    exact (card_derivBoundSet_star r).trans (Nat.pow_le_pow_right (by omega) ihr)

/-- Brzozowski bound for Kleene star: `|D(r*)| ≤ 2^{|D(r)|}`. -/
theorem card_derivBoundSet_star_self {α : Type} [LinearOrder α] (r : ExtRegex α) :
    (derivBoundSet r.star).card ≤ 2 ^ derivBoundCard r :=
  (card_derivBoundSet_star r).trans
    (Nat.pow_le_pow_right (by omega) (card_derivBoundSet_le_derivBoundCard r))

/-- Helper: `mkAdd (mkAdd x y) (aciSum U) = mkAdd x (aciSum (insert y U))` for normalized terms. -/
private theorem mkAdd_mkAdd_aciSum {α : Type} [LinearOrder α]
    (x y : ExtRegex α) (U : Finset (ExtRegex α)) :
    mkAdd (mkAdd x y) (aciSum U) = mkAdd x (aciSum (insert y U)) := by
  simp only [mkAdd, flattenAdd_aciSum]
  have hAtom : ∀ z ∈ flattenAdd x ∪ flattenAdd y, IsAddAtom z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact flattenAdd_isAddAtom x z h
    · exact flattenAdd_isAddAtom y z h
  rw [flattenAdd_rebuildAdd _ hAtom, Finset.biUnion_insert, Finset.union_assoc]

/-- Helper: `aciSum {x} = x` for an ACI-normalized expression `x`. -/
private theorem aciSum_singleton_of_norm {α : Type} [LinearOrder α] {x : ExtRegex α}
    (hx : normACI x = x) : aciSum {x} = x := by
  rw [aciSum, Finset.singleton_biUnion, ← hx, rebuildAdd_flattenAdd_normACI, hx]

/-- Helper: `mkAdd x zero = x` for an ACI-normalized expression `x`. -/
private theorem mkAdd_zero_of_norm {α : Type} [LinearOrder α] {x : ExtRegex α}
    (hx : normACI x = x) : mkAdd x .zero = x := by
  rw [mkAdd, flattenAdd, Finset.union_empty, ← hx, rebuildAdd_flattenAdd_normACI, hx]

/-- Helper: single-step derivative of `mulTerm s d T` stays of the form `mulTerm s d' T'`. -/
private theorem derivACI_mulTerm {α : Type} [LinearOrder α] (a : α) (s d : ExtRegex α)
    (hd : normACI d = d) (T : Finset (ExtRegex α)) :
    derivACI a (mulTerm s d T) =
      if nullable d then
        mulTerm s (derivACI a d) (insert (derivACI a s) (T.image (derivACI a)))
      else
        mulTerm s (derivACI a d) (T.image (derivACI a)) := by
  rw [mulTerm, derivACI_mkAdd, derivACI_aciSum]
  have hmk : mkMul d (normACI s) = normACI (.mul d (normACI s)) := by
    simp [normACI, hd, normACI_idem]
  rw [hmk, derivACI_normACI]
  by_cases hnull : nullable d = true
  · simp only [hnull, ↓reduceIte, mulTerm]
    have hstep : derivACI a (.mul d (normACI s)) =
        mkAdd (mkMul (derivACI a d) (normACI s)) (derivACI a s) := by
      simp only [derivACI, deriv, hnull, ↓reduceIte, normACI, normACI_idem]
      have hs : normACI (deriv a (normACI s)) = derivACI a s := derivACI_normACI a s
      rw [hs]
      rfl
    rw [hstep, mkAdd_mkAdd_aciSum]
  · simp only [hnull, Bool.false_eq_true, ↓reduceIte, mulTerm]
    have hstep : derivACI a (.mul d (normACI s)) = mkMul (derivACI a d) (normACI s) := by
      simp only [derivACI, deriv, hnull, Bool.false_eq_true, ↓reduceIte, normACI, normACI_idem]
    rw [hstep]

/-- Helper: single-step derivative of `starSum r S` stays of the form `starSum r S'`. -/
private theorem derivACI_starSum {α : Type} [LinearOrder α] (a : α) (r : ExtRegex α)
    (S : Finset (ExtRegex α)) (hS : ∀ d ∈ S, normACI d = d) :
    derivACI a (starSum r S) =
      starSum r
        (S.image (derivACI a) ∪
          if ∃ d ∈ S, nullable d = true then {derivACI a r} else ∅) := by
  let S' := S.image (derivACI a) ∪
    if ∃ d ∈ S, nullable d = true then {derivACI a r} else ∅
  change derivACI a (starSum r S) = starSum r S'
  rw [starSum, derivACI_aciSum, starSum, aciSum, aciSum]
  congr 1
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨p, ⟨d, hdS, rfl⟩, rfl⟩, hz⟩
    have hdn : normACI d = d := hS d hdS
    have hmk : mkMul d (.star (normACI r)) = normACI (.mul d (.star (normACI r))) := by
      simp [normACI, hdn, normACI_idem]
    rw [hmk, derivACI_normACI] at hz
    by_cases hnull : nullable d = true
    · have hstep : derivACI a (.mul d (.star (normACI r))) =
          mkAdd (mkMul (derivACI a d) (.star (normACI r)))
            (mkMul (derivACI a r) (.star (normACI r))) := by
        simp only [derivACI, deriv, hnull, ↓reduceIte, normACI, normACI_idem]
        have hr : normACI (deriv a (normACI r)) = derivACI a r := derivACI_normACI a r
        rw [hr]
        rfl
      rw [hstep] at hz
      have hflat : flattenAdd (mkAdd (mkMul (derivACI a d) (.star (normACI r)))
            (mkMul (derivACI a r) (.star (normACI r)))) =
          flattenAdd (mkMul (derivACI a d) (.star (normACI r))) ∪
            flattenAdd (mkMul (derivACI a r) (.star (normACI r))) := by
        apply flattenAdd_rebuildAdd
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact flattenAdd_isAddAtom _ x h
        · exact flattenAdd_isAddAtom _ x h
      rw [hflat, Finset.mem_union] at hz
      rcases hz with hz1 | hz2
      · refine ⟨mkMul (derivACI a d) (.star (normACI r)),
          ⟨derivACI a d, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hdS), rfl⟩, hz1⟩
      · have hex : ∃ d ∈ S, nullable d = true := ⟨d, hdS, hnull⟩
        refine ⟨mkMul (derivACI a r) (.star (normACI r)),
          ⟨derivACI a r, ?_, rfl⟩, hz2⟩
        exact Finset.mem_union_right _ (by simp [hex])
    · have hstep : derivACI a (.mul d (.star (normACI r))) =
          mkMul (derivACI a d) (.star (normACI r)) := by
        simp only [derivACI, deriv, hnull, Bool.false_eq_true, ↓reduceIte, normACI, normACI_idem]
      rw [hstep] at hz
      refine ⟨mkMul (derivACI a d) (.star (normACI r)),
        ⟨derivACI a d, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hdS), rfl⟩, hz⟩
  · rintro ⟨q, ⟨d', hd'S', rfl⟩, hz⟩
    rcases Finset.mem_union.mp hd'S' with h1 | h2
    · obtain ⟨d, hdS, rfl⟩ := Finset.mem_image.mp h1
      have hdn : normACI d = d := hS d hdS
      have hmk : mkMul d (.star (normACI r)) = normACI (.mul d (.star (normACI r))) := by
        simp [normACI, hdn, normACI_idem]
      refine ⟨derivACI a (mkMul d (.star (normACI r))),
        ⟨mkMul d (.star (normACI r)), ⟨d, hdS, rfl⟩, rfl⟩, ?_⟩
      rw [hmk, derivACI_normACI]
      by_cases hnull : nullable d = true
      · have hstep : derivACI a (.mul d (.star (normACI r))) =
            mkAdd (mkMul (derivACI a d) (.star (normACI r)))
              (mkMul (derivACI a r) (.star (normACI r))) := by
          simp only [derivACI, deriv, hnull, ↓reduceIte, normACI, normACI_idem]
          have hr : normACI (deriv a (normACI r)) = derivACI a r := derivACI_normACI a r
          rw [hr]; rfl
        rw [hstep, mkAdd, flattenAdd_rebuildAdd]
        · exact Finset.mem_union_left _ hz
        · intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact flattenAdd_isAddAtom _ x h
          · exact flattenAdd_isAddAtom _ x h
      · have hstep : derivACI a (.mul d (.star (normACI r))) =
            mkMul (derivACI a d) (.star (normACI r)) := by
          simp only [derivACI, deriv, hnull, Bool.false_eq_true, ↓reduceIte, normACI, normACI_idem]
        rw [hstep]; exact hz
    · split_ifs at h2 with hex
      · rw [Finset.mem_singleton] at h2
        subst h2
        obtain ⟨d, hdS, hnull⟩ := hex
        have hdn : normACI d = d := hS d hdS
        have hmk : mkMul d (.star (normACI r)) = normACI (.mul d (.star (normACI r))) := by
          simp [normACI, hdn, normACI_idem]
        refine ⟨derivACI a (mkMul d (.star (normACI r))),
          ⟨mkMul d (.star (normACI r)), ⟨d, hdS, rfl⟩, rfl⟩, ?_⟩
        rw [hmk, derivACI_normACI]
        have hstep : derivACI a (.mul d (.star (normACI r))) =
            mkAdd (mkMul (derivACI a d) (.star (normACI r)))
              (mkMul (derivACI a r) (.star (normACI r))) := by
          simp only [derivACI, deriv, hnull, ↓reduceIte, normACI, normACI_idem]
          have hr : normACI (deriv a (normACI r)) = derivACI a r := derivACI_normACI a r
          rw [hr]; rfl
        rw [hstep, mkAdd, flattenAdd_rebuildAdd]
        · exact Finset.mem_union_right _ hz
        · intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact flattenAdd_isAddAtom _ x h
          · exact flattenAdd_isAddAtom _ x h
      · simp at h2

/-- Core structural invariant for `derivBoundSet r`: it contains `normACI r`, every element is
already ACI-normalized, and it is closed under every single-symbol ACI derivative `derivACI a`. -/
theorem derivBoundSet_invariant {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI r ∈ derivBoundSet r ∧
      (∀ q ∈ derivBoundSet r, normACI q = q) ∧
      (∀ q ∈ derivBoundSet r, ∀ a : α, derivACI a q ∈ derivBoundSet r) := by
  induction r with
  | zero =>
    refine ⟨by simp [derivBoundSet, normACI], ?_, ?_⟩
    · intro q hq; simp only [derivBoundSet, Finset.mem_singleton] at hq; subst hq; rfl
    · intro q hq a; simp only [derivBoundSet, Finset.mem_singleton] at hq; subst hq
      simp [derivBoundSet, derivACI, deriv, normACI]
  | one =>
    refine ⟨by simp [derivBoundSet, normACI], ?_, ?_⟩
    · intro q hq
      simp only [derivBoundSet, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> rfl
    · intro q hq a
      simp only [derivBoundSet, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp [derivBoundSet, derivACI, deriv, normACI]
  | char c =>
    refine ⟨by simp [derivBoundSet, normACI], ?_, ?_⟩
    · intro q hq
      simp only [derivBoundSet, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    · intro q hq a
      simp only [derivBoundSet, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · by_cases hac : a = c <;> simp [derivBoundSet, derivACI, deriv, normACI, hac]
      · simp [derivBoundSet, derivACI, deriv, normACI]
      · simp [derivBoundSet, derivACI, deriv, normACI]
  | add r s ihr ihs =>
    obtain ⟨hr0, hrN, hrD⟩ := ihr
    obtain ⟨hs0, hsN, hsD⟩ := ihs
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(normACI r, normACI s), Finset.mem_product.mpr ⟨hr0, hs0⟩, rfl⟩
    · intro q hq
      obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      exact normACI_mkAdd_of_norm (hrN p₁ hp₁) (hsN p₂ hp₂)
    · intro q hq a
      obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      rw [derivACI_mkAdd]
      exact Finset.mem_image.mpr
        ⟨(derivACI a p₁, derivACI a p₂), Finset.mem_product.mpr ⟨hrD p₁ hp₁ a, hsD p₂ hp₂ a⟩, rfl⟩
  | inter r s ihr ihs =>
    obtain ⟨hr0, hrN, hrD⟩ := ihr
    obtain ⟨hs0, hsN, hsD⟩ := ihs
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(normACI r, normACI s), Finset.mem_product.mpr ⟨hr0, hs0⟩, rfl⟩
    · intro q hq
      obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      simp [normACI, hrN p₁ hp₁, hsN p₂ hp₂]
    · intro q hq a
      obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      exact Finset.mem_image.mpr
        ⟨(derivACI a p₁, derivACI a p₂), Finset.mem_product.mpr ⟨hrD p₁ hp₁ a, hsD p₂ hp₂ a⟩, rfl⟩
  | compl r ihr =>
    obtain ⟨hr0, hrN, hrD⟩ := ihr
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨normACI r, hr0, rfl⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp [normACI, hrN p hp]
    · intro q hq a
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨derivACI a p, hrD p hp a, rfl⟩
  | mul r s ihr ihs =>
    obtain ⟨hr0, hrN, hrD⟩ := ihr
    obtain ⟨hs0, hsN, hsD⟩ := ihs
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.mem_image.mpr
        ⟨(normACI r, ∅), Finset.mem_product.mpr ⟨hr0, Finset.empty_mem_powerset _⟩, ?_⟩
      simp only [mulTerm, aciSum, Finset.biUnion_empty, rebuildAdd_empty]
      exact mkAdd_zero_of_norm (normACI_mkMul_of_norm (normACI_idem r) (normACI_idem s))
    · intro q hq
      obtain ⟨⟨d, T⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hd, hT⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_powerset] at hT
      exact normACI_mkAdd_of_norm
        (normACI_mkMul_of_norm (hrN d hd) (normACI_idem s))
        (normACI_aciSum_of_norm fun t ht => hsN t (hT ht))
    · intro q hq a
      obtain ⟨⟨d, T⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hd, hT⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_powerset] at hT
      rw [derivACI_mulTerm a s d (hrN d hd) T]
      have hTim : T.image (derivACI a) ⊆ derivBoundSet s := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact hsD t (hT ht) a
      have hds : derivACI a s ∈ derivBoundSet s := by
        rw [← derivACI_normACI a s]
        exact hsD (normACI s) hs0 a
      split_ifs
      · refine Finset.mem_image.mpr ⟨(derivACI a d, insert (derivACI a s) (T.image (derivACI a))),
          Finset.mem_product.mpr ⟨hrD d hd a, Finset.mem_powerset.mpr ?_⟩, rfl⟩
        exact Finset.insert_subset hds hTim
      · exact Finset.mem_image.mpr ⟨(derivACI a d, T.image (derivACI a)),
          Finset.mem_product.mpr ⟨hrD d hd a, Finset.mem_powerset.mpr hTim⟩, rfl⟩
  | star r ihr =>
    obtain ⟨hr0, hrN, hrD⟩ := ihr
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_insert_self _ _
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · simp [normACI, normACI_idem]
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq'
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        apply normACI_aciSum_of_norm
        intro x hx
        obtain ⟨d, hdS, rfl⟩ := Finset.mem_image.mp hx
        exact normACI_mkMul_of_norm (hrN d (hS.1 hdS)) (by simp [normACI, normACI_idem])
    · intro q hq a
      have hdr : derivACI a r ∈ derivBoundSet r := by
        rw [← derivACI_normACI a r]
        exact hrD (normACI r) hr0 a
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨{derivACI a r}, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.singleton_subset_iff.mpr hdr, Finset.singleton_nonempty _⟩
        · rw [starSum, Finset.image_singleton,
            aciSum_singleton_of_norm
              (normACI_mkMul_of_norm (normACI_derivACI a r) (by simp [normACI, normACI_idem]))]
          simp only [derivACI, deriv, normACI, normACI_idem]
          have h1 : normACI (deriv a (normACI r)) = derivACI a r := derivACI_normACI a r
          rw [h1]
          rfl
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq'
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [derivACI_starSum a r S (fun d hd => hrN d (hS.1 hd))]
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr
          ⟨S.image (derivACI a) ∪ if ∃ d ∈ S, nullable d = true then {derivACI a r} else ∅,
            ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · obtain ⟨d, hdS, rfl⟩ := Finset.mem_image.mp h1
            exact hrD d (hS.1 hdS) a
          · split_ifs at h2
            · rw [Finset.mem_singleton] at h2; subst h2; exact hdr
            · simp at h2
        · obtain ⟨d₀, hd₀⟩ := hS.2
          exact ⟨derivACI a d₀, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd₀)⟩

/-- Every ACI-normalized word derivative of `r` belongs to `derivBoundSet r`. -/
theorem derivWordACI_mem_derivBoundSet {α : Type} [LinearOrder α] (w : List α) (r : ExtRegex α) :
    derivWordACI w r ∈ derivBoundSet r := by
  obtain ⟨h0, _, hstep⟩ := derivBoundSet_invariant r
  suffices ∀ (u : List α) (q : ExtRegex α), q ∈ derivBoundSet r →
      derivWordACI u q ∈ derivBoundSet r by
    rw [show derivWordACI w r = derivWordACI w (normACI r) by
      rw [derivWordACI_eq_normACI_derivWord, derivWordACI_eq_normACI_derivWord]
      have h := derivWordACI_append [] w r
      simp only [List.nil_append, derivWordACI] at h
      rw [← derivWordACI_eq_normACI_derivWord, ← derivWordACI_eq_normACI_derivWord, h]]
    exact this w (normACI r) h0
  intro u
  induction u with
  | nil =>
    intro q hq
    simp only [derivWordACI]
    rw [(derivBoundSet_invariant r).2.1 q hq]
    exact hq
  | cons a u ih =>
    intro q hq
    exact ih (derivACI a q) (hstep q hq a)

/-- **Brzozowski's Theorem 5.2 (1964, J. ACM 11(4):489):**
For every extended regular expression `r` (with arbitrary nested `∩` and `¬`), the set of
ACI-normalized word derivatives `{ derivWordACI w r | w : List α }` is **finite**. -/
theorem brzoz64_aci_derivatives_finite {α : Type} [LinearOrder α] (r : ExtRegex α) :
    (Set.range (fun w : List α => derivWordACI w r)).Finite := by
  apply (derivBoundSet r).finite_toSet.subset
  rintro q ⟨w, rfl⟩
  exact derivWordACI_mem_derivBoundSet w r

/-! ## Section 2: Generic Bounded Early-Stopping Fixpoint Closure -/

/-- Computes the least fixpoint of a monotone closure operator `step` within `fuel` iterations,
stopping early as soon as `step S = S`. -/
def reachFixpoint {β : Type} [DecidableEq β] (step : Finset β → Finset β) :
    Nat → Finset β → Finset β
  | 0, S => S
  | n + 1, S =>
    let S' := step S
    if S' = S then S else reachFixpoint step n S'

/-- `reachFixpoint step n S` equals the `n`-fold iterate `step^[n] S`. -/
theorem reachFixpoint_eq_iterate {β : Type} [DecidableEq β] (step : Finset β → Finset β) :
    ∀ (n : Nat) (S : Finset β), reachFixpoint step n S = step^[n] S
  | 0, _ => rfl
  | n + 1, S => by
    simp only [reachFixpoint, Function.iterate_succ_apply]
    split_ifs with h
    · have hiter : ∀ k, step^[k] S = S := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply, h, ih]
      rw [h, hiter n]
    · exact reachFixpoint_eq_iterate step n (step S)

/-- Inside a finite closed bounding set `B`, iterating an inflationary operator `B.card` times from
a nonempty `S₀ ⊆ B` reaches an exact fixpoint inside `B`. -/
theorem iterate_fixpoint_of_bound {β : Type} [DecidableEq β]
    (step : Finset β → Finset β) (B S₀ : Finset β)
    (hInfl : ∀ T, T ⊆ step T)
    (hClosed : ∀ T, T ⊆ B → step T ⊆ B)
    (hS₀ : S₀ ⊆ B) (hNe : S₀.Nonempty) :
    step^[B.card] S₀ ⊆ B ∧ step (step^[B.card] S₀) = step^[B.card] S₀ := by
  have hSub : ∀ k, step^[k] S₀ ⊆ B := by
    intro k
    induction k with
    | zero => exact hS₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hClosed _ ih
  refine ⟨hSub B.card, ?_⟩
  by_contra hNeq
  have hStrict : ∀ k ≤ B.card, step^[k] S₀ ≠ step^[k + 1] S₀ := by
    intro k hk heq
    have hfix : ∀ m, step^[k + m] S₀ = step^[k] S₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply', ih,
          ← Function.iterate_succ_apply' step k S₀, ← heq]
    have h1 : step^[B.card] S₀ = step^[k] S₀ := by
      have := hfix (B.card - k)
      rwa [Nat.add_sub_cancel' hk] at this
    have h2 : step (step^[B.card] S₀) = step^[B.card] S₀ := by
      rw [h1, ← Function.iterate_succ_apply' step k S₀, ← heq]
    exact hNeq h2
  have hCard : ∀ k ≤ B.card, k + 1 ≤ (step^[k] S₀).card := by
    intro k hk
    induction k with
    | zero => simpa using Finset.card_pos.mpr hNe
    | succ k ih =>
      have hk' : k ≤ B.card := Nat.le_of_succ_le hk
      have hlt : step^[k] S₀ ⊂ step^[k + 1] S₀ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, hStrict k hk'⟩
        rw [Function.iterate_succ_apply']
        exact hInfl _
      have hclt := Finset.card_lt_card hlt
      have := ih hk'
      omega
  have hbig := hCard B.card le_rfl
  have hle := Finset.card_le_card (hSub B.card)
  omega

/-- Corollary for `reachFixpoint`: for any `fuel ≥ B.card`, `reachFixpoint step fuel S₀` is
contained in `B` and is an exact fixpoint of `step`. -/
theorem reachFixpoint_spec_ge {β : Type} [DecidableEq β]
    (step : Finset β → Finset β) (B S₀ : Finset β) {fuel : Nat}
    (hfuel : B.card ≤ fuel)
    (hInfl : ∀ T, T ⊆ step T)
    (hClosed : ∀ T, T ⊆ B → step T ⊆ B)
    (hS₀ : S₀ ⊆ B) (hNe : S₀.Nonempty) :
    reachFixpoint step fuel S₀ ⊆ B ∧
      step (reachFixpoint step fuel S₀) = reachFixpoint step fuel S₀ := by
  rw [reachFixpoint_eq_iterate]
  obtain ⟨hsub, hfix⟩ := iterate_fixpoint_of_bound step B S₀ hInfl hClosed hS₀ hNe
  have hstay : ∀ m, step^[B.card + m] S₀ = step^[B.card] S₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show B.card + (m + 1) = (B.card + m) + 1 by omega, Function.iterate_succ_apply', ih, hfix]
  have heq : step^[fuel] S₀ = step^[B.card] S₀ := by
    have := hstay (fuel - B.card)
    rwa [Nat.add_sub_cancel' hfuel] at this
  rw [heq]
  exact ⟨hsub, hfix⟩

/-- Corollary for `reachFixpoint`: after `B.card` steps from a nonempty `S₀ ⊆ B`, `reachFixpoint`
is contained in `B` and is an exact fixpoint of `step`. -/
theorem reachFixpoint_spec {β : Type} [DecidableEq β]
    (step : Finset β → Finset β) (B S₀ : Finset β)
    (hInfl : ∀ T, T ⊆ step T)
    (hClosed : ∀ T, T ⊆ B → step T ⊆ B)
    (hS₀ : S₀ ⊆ B) (hNe : S₀.Nonempty) :
    reachFixpoint step B.card S₀ ⊆ B ∧
      step (reachFixpoint step B.card S₀) = reachFixpoint step B.card S₀ :=
  reachFixpoint_spec_ge step B S₀ le_rfl hInfl hClosed hS₀ hNe

/-- Every element of `S₀` remains in `reachFixpoint step n S₀` for an inflationary `step`. -/
theorem subset_reachFixpoint {β : Type} [DecidableEq β]
    (step : Finset β → Finset β) (hInfl : ∀ T, T ⊆ step T) (n : Nat) (S₀ : Finset β) :
    S₀ ⊆ reachFixpoint step n S₀ := by
  rw [reachFixpoint_eq_iterate]
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (hInfl _)

/-! ## Section 3: Direct Symbolic Extended-Regex-to-DFA Compiler (`brzozowskiDFA`) -/

/-- One step of symbolic derivative reachability closure over a finite alphabet `α`. -/
def derivClosureStep {α : Type} [Fintype α] [LinearOrder α]
    (S : Finset (ExtRegex α)) : Finset (ExtRegex α) :=
  S ∪ S.biUnion (fun q => Finset.univ.image (fun a => derivACI a q))

/-- Exact finite set of reachable ACI-normalized word derivatives of `r`. -/
def reachableDerivs {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) : Finset (ExtRegex α) :=
  reachFixpoint derivClosureStep (derivBoundCard r) {normACI r}

/-- `derivClosureStep` is inflationary. -/
theorem subset_derivClosureStep {α : Type} [Fintype α] [LinearOrder α]
    (S : Finset (ExtRegex α)) : S ⊆ derivClosureStep S :=
  Finset.subset_union_left

/-- `derivClosureStep` preserves subsets of `derivBoundSet r`. -/
theorem derivClosureStep_subset_bound {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) {T : Finset (ExtRegex α)} (hT : T ⊆ derivBoundSet r) :
    derivClosureStep T ⊆ derivBoundSet r := by
  intro q hq
  rcases Finset.mem_union.mp hq with h1 | h2
  · exact hT h1
  · obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hqp
    exact (derivBoundSet_invariant r).2.2 p (hT hp) a

/-- `reachableDerivs r ⊆ derivBoundSet r`. -/
theorem reachableDerivs_subset_derivBoundSet {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) : reachableDerivs r ⊆ derivBoundSet r :=
  (reachFixpoint_spec_ge derivClosureStep (derivBoundSet r) {normACI r}
    (card_derivBoundSet_le_derivBoundCard r)
    subset_derivClosureStep (fun _ hT => derivClosureStep_subset_bound r hT)
    (Finset.singleton_subset_iff.mpr (derivBoundSet_invariant r).1)
    (Finset.singleton_nonempty _)).1

/-- `normACI r ∈ reachableDerivs r`. -/
theorem normACI_mem_reachableDerivs {α : Type} [Fintype α] [LinearOrder α] (r : ExtRegex α) :
    normACI r ∈ reachableDerivs r :=
  subset_reachFixpoint derivClosureStep subset_derivClosureStep _ _ (Finset.mem_singleton_self _)

/-- `reachableDerivs r` is closed under single-symbol ACI derivatives `derivACI a`. -/
theorem derivACI_mem_reachableDerivs {α : Type} [Fintype α] [LinearOrder α]
    {r q : ExtRegex α} (hq : q ∈ reachableDerivs r) (a : α) :
    derivACI a q ∈ reachableDerivs r := by
  have hfix : derivClosureStep (reachableDerivs r) = reachableDerivs r :=
    (reachFixpoint_spec_ge derivClosureStep (derivBoundSet r) {normACI r}
      (card_derivBoundSet_le_derivBoundCard r)
      subset_derivClosureStep (fun _ hT => derivClosureStep_subset_bound r hT)
      (Finset.singleton_subset_iff.mpr (derivBoundSet_invariant r).1)
      (Finset.singleton_nonempty _)).2
  rw [← hfix]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨q, hq, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)

/-- Every element of `reachableDerivs r` is ACI-normalized. -/
theorem normACI_eq_of_mem_reachableDerivs {α : Type} [Fintype α] [LinearOrder α]
    {r q : ExtRegex α} (hq : q ∈ reachableDerivs r) : normACI q = q :=
  (derivBoundSet_invariant r).2.1 q (reachableDerivs_subset_derivBoundSet r hq)

/-- Exact characterization: `q ∈ reachableDerivs r` iff `q = derivWordACI w r` for some word
`w : List α`. -/
theorem mem_reachableDerivs_iff {α : Type} [Fintype α] [LinearOrder α]
    (r q : ExtRegex α) :
    q ∈ reachableDerivs r ↔ ∃ w : List α, derivWordACI w r = q := by
  constructor
  · intro hq
    rw [reachableDerivs, reachFixpoint_eq_iterate] at hq
    suffices ∀ k, ∀ p ∈ derivClosureStep^[k] {normACI r}, ∃ w : List α, derivWordACI w r = p from
      this _ q hq
    intro k
    induction k with
    | zero =>
      intro p hp
      rw [Function.iterate_zero_apply, Finset.mem_singleton] at hp
      exact ⟨[], hp.symm⟩
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact ih p h1
      · obtain ⟨p₀, hp₀, hp'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp'
        obtain ⟨w, rfl⟩ := ih p₀ hp₀
        refine ⟨w ++ [a], ?_⟩
        rw [derivWordACI_append]
        simp only [derivWordACI]
        exact normACI_derivACI a _
  · rintro ⟨w, rfl⟩
    suffices ∀ (u : List α) (p : ExtRegex α), p ∈ reachableDerivs r →
        derivWordACI u p ∈ reachableDerivs r by
      have h := this w (normACI r) (normACI_mem_reachableDerivs r)
      have heq : derivWordACI w (normACI r) = derivWordACI w r := by
        have h0 := derivWordACI_append [] w r
        simpa [derivWordACI] using h0.symm
      rwa [heq] at h
    intro u
    induction u with
    | nil =>
      intro p hp
      simp only [derivWordACI]
      rw [normACI_eq_of_mem_reachableDerivs hp]
      exact hp
    | cons a u ih =>
      intro p hp
      exact ih (derivACI a p) (derivACI_mem_reachableDerivs hp a)

/-- **Direct Symbolic Extended-Regex-to-DFA Compiler (Brzozowski 1964, Section 4):**
Constructs the finite-state DFA whose states are the exact reachable ACI-normalized derivatives of
`r`, with initial state `normACI r`, transitions `(q, a) ↦ derivACI a q`, and accepting states
`{ q | nullable q = true }`. -/
def brzozowskiDFA {α : Type} [Fintype α] [LinearOrder α] (r : ExtRegex α) :
    DFA α { q : ExtRegex α // q ∈ reachableDerivs r } where
  step q a := ⟨derivACI a q.1, derivACI_mem_reachableDerivs q.2 a⟩
  start := ⟨normACI r, normACI_mem_reachableDerivs r⟩
  accept := { q | nullable q.1 = true }

/-- Multi-step evaluation of `brzozowskiDFA r` from any reachable state tracks `derivWordACI`. -/
theorem brzozowskiDFA_evalFrom {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) (q : { q : ExtRegex α // q ∈ reachableDerivs r }) (w : List α) :
    ((brzozowskiDFA r).evalFrom q w).1 = derivWordACI w q.1 := by
  induction w generalizing q with
  | nil =>
    simp only [DFA.evalFrom_nil, derivWordACI]
    exact (normACI_eq_of_mem_reachableDerivs q.2).symm
  | cons a w ih =>
    simp only [DFA.evalFrom_cons, derivWordACI]
    exact ih ((brzozowskiDFA r).step q a)

/-- Evaluation of `brzozowskiDFA r` from the start state computes `derivWordACI w r`. -/
theorem brzozowskiDFA_eval {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) (w : List α) :
    ((brzozowskiDFA r).eval w).1 = derivWordACI w r := by
  change ((brzozowskiDFA r).evalFrom (brzozowskiDFA r).start w).1 = _
  rw [brzozowskiDFA_evalFrom]
  have h := derivWordACI_append [] w r
  simpa [brzozowskiDFA, derivWordACI] using h.symm

/-- **Correctness of Direct Symbolic Compilation:**
`w ∈ (brzozowskiDFA r).accepts ↔ w ∈ r.lang`. -/
theorem brzozowskiDFA_accepts {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) (w : List α) :
    w ∈ (brzozowskiDFA r).accepts ↔ w ∈ r.lang := by
  rw [DFA.mem_accepts]
  change nullable ((brzozowskiDFA r).eval w).1 = true ↔ w ∈ r.lang
  rw [brzozowskiDFA_eval, nullable_derivWordACI_iff]

/-- Set-equality form of `brzozowskiDFA_accepts`. -/
theorem brzozowskiDFA_accepts_eq {α : Type} [Fintype α] [LinearOrder α] (r : ExtRegex α) :
    (brzozowskiDFA r).accepts = r.lang := by
  ext w
  exact brzozowskiDFA_accepts r w

/-- Every state of `brzozowskiDFA r` is reachable from the initial state. -/
theorem brzozowskiDFA_reachable {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) (q : { q : ExtRegex α // q ∈ reachableDerivs r }) :
    ∃ w : List α, (brzozowskiDFA r).eval w = q := by
  obtain ⟨w, hw⟩ := (mem_reachableDerivs_iff r q.1).mp q.2
  refine ⟨w, Subtype.ext ?_⟩
  rw [brzozowskiDFA_eval, hw]

/-- State-count upper bound: `brzozowskiDFA r` has at most `(derivBoundSet r).card` states. -/
theorem brzozowskiDFA_card_le {α : Type} [Fintype α] [LinearOrder α] (r : ExtRegex α) :
    Fintype.card { q : ExtRegex α // q ∈ reachableDerivs r } ≤ (derivBoundSet r).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (reachableDerivs_subset_derivBoundSet r)

/-! ## Section 4: Computable Emptiness, Inclusion, and Equivalence Deciders -/

/-- Computable emptiness decider for extended regular expressions via `reachableDerivs r`. -/
def decideExtRegexEmpty {α : Type} [Fintype α] [LinearOrder α] (r : ExtRegex α) : Bool :=
  ((reachableDerivs r).filter (fun q => nullable q = true)).card == 0

/-- Soundness and completeness of `decideExtRegexEmpty`:
`decideExtRegexEmpty r = true ↔ r.lang = ∅`. -/
theorem decideExtRegexEmpty_iff {α : Type} [Fintype α] [LinearOrder α] (r : ExtRegex α) :
    decideExtRegexEmpty r = true ↔ r.lang = ∅ := by
  simp only [decideExtRegexEmpty, beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hall
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have hmem : derivWordACI w r ∈ reachableDerivs r :=
      (mem_reachableDerivs_iff r _).mpr ⟨w, rfl⟩
    exact hall hmem ((nullable_derivWordACI_iff r w).mpr hw)
  · intro hemp q hq hn
    obtain ⟨w, rfl⟩ := (mem_reachableDerivs_iff r q).mp hq
    have hw : w ∈ r.lang := (nullable_derivWordACI_iff r w).mp hn
    rw [hemp] at hw
    exact hw

/-- Symmetric difference `(r₁ ∩ ¬r₂) + (¬r₁ ∩ r₂)` of two extended regular expressions. -/
def symmDiff {α : Type} (r₁ r₂ : ExtRegex α) : ExtRegex α :=
  (r₁.inter r₂.compl).add (r₁.compl.inter r₂)

/-- `symmDiff r₁ r₂` denotes the empty language iff `r₁` and `r₂` denote the same language. -/
theorem symmDiff_lang_empty_iff {α : Type} (r₁ r₂ : ExtRegex α) :
    (symmDiff r₁ r₂).lang = ∅ ↔ r₁.lang = r₂.lang := by
  constructor
  · intro hemp
    ext w
    have hw : w ∉ (symmDiff r₁ r₂).lang := by rw [hemp]; exact Set.notMem_empty w
    simp only [symmDiff, ExtRegex.lang_add, ExtRegex.lang_inter, ExtRegex.lang_compl,
      Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, not_or, not_and_or, not_not] at hw
    tauto
  · intro heq
    ext w
    simp [symmDiff, heq]

/-- Computable language-equivalence decider for extended regular expressions using `∩` and `¬`
directly via `symmDiff`. -/
def decideExtRegexEquiv {α : Type} [Fintype α] [LinearOrder α]
    (r₁ r₂ : ExtRegex α) : Bool :=
  decideExtRegexEmpty (symmDiff r₁ r₂)

/-- Soundness and completeness of `decideExtRegexEquiv`:
`decideExtRegexEquiv r₁ r₂ = true ↔ r₁.lang = r₂.lang`. -/
theorem decideExtRegexEquiv_iff {α : Type} [Fintype α] [LinearOrder α]
    (r₁ r₂ : ExtRegex α) :
    decideExtRegexEquiv r₁ r₂ = true ↔ r₁.lang = r₂.lang :=
  (decideExtRegexEmpty_iff (symmDiff r₁ r₂)).trans (symmDiff_lang_empty_iff r₁ r₂)

/-- Computable language-inclusion decider `r₁.lang ⊆ r₂.lang` via `r₁ ∩ ¬r₂ = ∅`. -/
def decideExtRegexSubset {α : Type} [Fintype α] [LinearOrder α]
    (r₁ r₂ : ExtRegex α) : Bool :=
  decideExtRegexEmpty (r₁.inter r₂.compl)

/-- Soundness and completeness of `decideExtRegexSubset`:
`decideExtRegexSubset r₁ r₂ = true ↔ r₁.lang ⊆ r₂.lang`. -/
theorem decideExtRegexSubset_iff {α : Type} [Fintype α] [LinearOrder α]
    (r₁ r₂ : ExtRegex α) :
    decideExtRegexSubset r₁ r₂ = true ↔ r₁.lang ⊆ r₂.lang := by
  rw [decideExtRegexSubset, decideExtRegexEmpty_iff]
  constructor
  · intro hemp w hw
    by_contra hnot
    have : w ∈ (r₁.inter r₂.compl).lang := ⟨hw, hnot⟩
    rw [hemp] at this
    exact this
  · intro hsub
    ext w
    simp only [ExtRegex.lang_inter, ExtRegex.lang_compl, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hw => hsub hw

end PNP.Brzoz64ACIFinitenessAndDFACore
