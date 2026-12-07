/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Sort
import Mathlib.Order.Basic

/-!
# Extended Regular Expressions, Brzozowski Derivatives, and ACI Normalization

This module formalizes the syntactic and semantic core of Janusz A. Brzozowski,
*Derivatives of Regular Expressions*, *Journal of the ACM* **11**(4):481–494 (October 1964),
`doi:10.1145/321239.321249`:

1. **Extended regular expressions (`ExtRegex α`):** Syntax closed under the classical Kleene
   operations (`zero`, `one`, `char`, `add`, `mul`, `star`) **and** full Boolean operations
   (`inter` `∩` and `compl` `¬`), together with denotational language semantics
   `ExtRegex.lang : ExtRegex α → Set (List α)` (identifying `Language α = Set (List α)`).
2. **Nullability and symbolic derivatives (`nullable`, `deriv`, `derivWord`):** Computable empty-word
   membership (`nullable_iff`) and Brzozowski's symbolic derivative (`brzoz64_deriv_sound`,
   `brzoz64_derivWord_sound`), yielding a direct zero-automaton extended-regex membership decider
   `matchesRegex r w := nullable (derivWord w r)` (`matchesRegex_iff`).
3. **Canonical ACI normalization (`normACI`, `derivACI`, `derivWordACI`):** Computable canonical
   form modulo Associativity, Commutativity, and Idempotence of `+` together with `0`/`1` identities
   (`normACI_add_comm`, `normACI_add_assoc`, `normACI_add_idem`, `normACI_add_zero`,
   `normACI_zero_add`, `normACI_mul_zero`, `normACI_zero_mul`, `normACI_mul_one`,
   `normACI_one_mul`). We prove semantic preservation (`lang_normACI`), idempotence
   (`normACI_idem`), and exact commutation with symbolic differentiation
   (`derivACI_normACI`, `derivWordACI_eq_normACI_derivWord`).

## Prior Art & Scope Notes

Mathlib's `Mathlib.Computability.RegularExpressions` formalizes classical regular expressions
(without `∩` or `¬`) and basic derivatives, and Isabelle/HOL (`Regular-Sets`) and Coq (`reglang`)
mechanize regular expression derivatives and equivalence. This module extends the syntax with full
Boolean operators `inter` and `compl` and provides the canonical ACI normalizer needed for
Brzozowski's finiteness theorem (Theorem 5.2) in `PNP.Brzoz64ACIFinitenessAndDFACore`.
-/

set_option autoImplicit false

open scoped Computability

namespace PNP.Brzoz64ExtendedRegexDerivCore

/-! ## Section 1: Extended Regular Expressions and Denotational Semantics -/

/-- Extended regular expressions over an alphabet `α`, including full Boolean intersection
(`inter`) and complementation (`compl`) alongside the Kleene operations. -/
inductive ExtRegex (α : Type) : Type
  -- Empty language `∅`.
  | zero : ExtRegex α
  -- Singleton empty-word language `{[]}`.
  | one : ExtRegex α
  -- Singleton single-letter language `{[a]}`.
  | char : α → ExtRegex α
  -- Language union `r + s`.
  | add : ExtRegex α → ExtRegex α → ExtRegex α
  -- Language concatenation `r · s`.
  | mul : ExtRegex α → ExtRegex α → ExtRegex α
  -- Kleene star `r*`.
  | star : ExtRegex α → ExtRegex α
  -- Language intersection `r ∩ s`.
  | inter : ExtRegex α → ExtRegex α → ExtRegex α
  -- Language complement `¬r` relative to `List α`.
  | compl : ExtRegex α → ExtRegex α
  deriving DecidableEq, Repr

namespace ExtRegex

/-- Structural AST node count of an extended regular expression. -/
def astSize {α : Type} : ExtRegex α → Nat
  | .zero => 1
  | .one => 1
  | .char _ => 1
  | .add r s => 1 + r.astSize + s.astSize
  | .mul r s => 1 + r.astSize + s.astSize
  | .star r => 1 + r.astSize
  | .inter r s => 1 + r.astSize + s.astSize
  | .compl r => 1 + r.astSize

/-- Every extended regular expression has strictly positive AST size. -/
theorem astSize_pos {α : Type} (r : ExtRegex α) : 0 < r.astSize := by
  cases r <;> simp [astSize] <;> omega

/-- Denotational language semantics `ExtRegex.lang : ExtRegex α → Set (List α)`. -/
def lang {α : Type} : ExtRegex α → Set (List α)
  | .zero => ∅
  | .one => {[]}
  | .char a => {[a]}
  | .add r s => r.lang ∪ s.lang
  | .mul r s => { w | ∃ u ∈ r.lang, ∃ v ∈ s.lang, u ++ v = w }
  | .star r => { w | ∃ L : List (List α), w = L.flatten ∧ ∀ u ∈ L, u ∈ r.lang }
  | .inter r s => r.lang ∩ s.lang
  | .compl r => (r.lang)ᶜ

/-- `zero` denotes the empty language. -/
@[simp] theorem lang_zero {α : Type} : (.zero : ExtRegex α).lang = ∅ := rfl

/-- `one` denotes `{[]}`. -/
@[simp] theorem lang_one {α : Type} : (.one : ExtRegex α).lang = {[]} := rfl

/-- `char a` denotes `{[a]}`. -/
@[simp] theorem lang_char {α : Type} (a : α) : (ExtRegex.char a).lang = {[a]} := rfl

/-- `add r s` denotes `r.lang ∪ s.lang`. -/
@[simp] theorem lang_add {α : Type} (r s : ExtRegex α) :
    (r.add s).lang = r.lang ∪ s.lang := rfl

/-- `mul r s` denotes language concatenation of `r.lang` and `s.lang`. -/
@[simp] theorem lang_mul {α : Type} (r s : ExtRegex α) :
    (r.mul s).lang = { w | ∃ u ∈ r.lang, ∃ v ∈ s.lang, u ++ v = w } := rfl

/-- `star r` denotes Kleene closure of `r.lang`. -/
@[simp] theorem lang_star {α : Type} (r : ExtRegex α) :
    r.star.lang = { w | ∃ L : List (List α), w = L.flatten ∧ ∀ u ∈ L, u ∈ r.lang } := rfl

/-- `inter r s` denotes `r.lang ∩ s.lang`. -/
@[simp] theorem lang_inter {α : Type} (r s : ExtRegex α) :
    (r.inter s).lang = r.lang ∩ s.lang := rfl

/-- `compl r` denotes `(r.lang)ᶜ`. -/
@[simp] theorem lang_compl {α : Type} (r : ExtRegex α) :
    r.compl.lang = (r.lang)ᶜ := rfl

/-- Membership characterization for `mul`. -/
theorem mem_lang_mul {α : Type} {r s : ExtRegex α} {w : List α} :
    w ∈ (r.mul s).lang ↔ ∃ u ∈ r.lang, ∃ v ∈ s.lang, u ++ v = w := Iff.rfl

/-- Membership characterization for `star`. -/
theorem mem_lang_star {α : Type} {r : ExtRegex α} {w : List α} :
    w ∈ r.star.lang ↔ ∃ L : List (List α), w = L.flatten ∧ ∀ u ∈ L, u ∈ r.lang := Iff.rfl

/-- Views `r.lang` as a Mathlib `Language α`. -/
def language {α : Type} (r : ExtRegex α) : Language α := r.lang

/-- Compatibility with Mathlib's `Language` multiplication. -/
theorem language_mul {α : Type} (r s : ExtRegex α) :
    (r.mul s).language = r.language * s.language := by
  ext w
  exact Language.mem_mul.symm

/-- Compatibility with Mathlib's `Language` Kleene star. -/
theorem language_star {α : Type} (r : ExtRegex α) :
    r.star.language = r.language∗ := by
  ext w
  exact Language.mem_kstar.symm

end ExtRegex

/-! ## Section 2: Nullability and Brzozowski Symbolic Derivatives -/

/-- Computable nullability predicate: returns `true` iff the empty word `[]` is matched. -/
def nullable {α : Type} : ExtRegex α → Bool
  | .zero => false
  | .one => true
  | .char _ => false
  | .add r s => nullable r || nullable s
  | .mul r s => nullable r && nullable s
  | .star _ => true
  | .inter r s => nullable r && nullable s
  | .compl r => !nullable r

/-- Nullability is sound and complete: `nullable r = true ↔ [] ∈ r.lang`. -/
theorem nullable_iff {α : Type} (r : ExtRegex α) : nullable r = true ↔ [] ∈ r.lang := by
  induction r with
  | zero => simp [nullable]
  | one => simp [nullable]
  | char a => simp [nullable]
  | add r s ihr ihs => simp [nullable, ihr, ihs]
  | mul r s ihr ihs =>
    simp only [nullable, Bool.and_eq_true, ihr, ihs, ExtRegex.mem_lang_mul]
    constructor
    · rintro ⟨hr, hs⟩
      exact ⟨[], hr, [], hs, rfl⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
      exact ⟨hu, hv⟩
  | star r _ =>
    simp only [nullable, true_iff, ExtRegex.mem_lang_star]
    exact ⟨[], rfl, fun _ h => by cases h⟩
  | inter r s ihr ihs => simp [nullable, ihr, ihs]
  | compl r ihr =>
    simp only [nullable, Bool.not_eq_true', ExtRegex.lang_compl, Set.mem_compl_iff]
    rw [← ihr]
    cases nullable r <;> simp

/-- Brzozowski's symbolic derivative with respect to a single alphabet symbol `a`. -/
def deriv {α : Type} [DecidableEq α] (a : α) : ExtRegex α → ExtRegex α
  | .zero => .zero
  | .one => .zero
  | .char c => if a = c then .one else .zero
  | .add r s => .add (deriv a r) (deriv a s)
  | .mul r s =>
    if nullable r then .add (.mul (deriv a r) s) (deriv a s) else .mul (deriv a r) s
  | .star r => .mul (deriv a r) (.star r)
  | .inter r s => .inter (deriv a r) (deriv a s)
  | .compl r => .compl (deriv a r)

/-- Iterated Brzozowski symbolic derivative with respect to a word `u : List α`. -/
def derivWord {α : Type} [DecidableEq α] : List α → ExtRegex α → ExtRegex α
  | [], r => r
  | a :: u, r => derivWord u (deriv a r)

/-- `derivWord` over a concatenated word composes sequentially. -/
theorem derivWord_append {α : Type} [DecidableEq α] (u v : List α) (r : ExtRegex α) :
    derivWord (u ++ v) r = derivWord v (derivWord u r) := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih => exact ih (deriv a r)

/-- Helper decomposition for a nonempty word in a Kleene star language. -/
private theorem cons_mem_star_iff {α : Type} {L : Set (List α)} {a : α} {w : List α} :
    (∃ S : List (List α), a :: w = S.flatten ∧ ∀ y ∈ S, y ∈ L) ↔
      ∃ u v, (a :: u) ∈ L ∧ (∃ S : List (List α), v = S.flatten ∧ ∀ y ∈ S, y ∈ L) ∧ u ++ v = w := by
  constructor
  · rintro ⟨S, hS, hmem⟩
    induction S generalizing w with
    | nil => simp at hS
    | cons x xs ih =>
      cases x with
      | nil =>
        simp only [List.flatten_cons, List.nil_append] at hS
        exact ih hS (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      | cons b u =>
        simp only [List.flatten_cons, List.cons_append] at hS
        injection hS with hba hwu
        subst hba
        refine ⟨u, xs.flatten, hmem (a :: u) List.mem_cons_self,
          ⟨xs, rfl, fun y hy => hmem y (List.mem_cons_of_mem _ hy)⟩, hwu.symm⟩
  · rintro ⟨u, v, hu, ⟨S, rfl, hS⟩, rfl⟩
    refine ⟨(a :: u) :: S, rfl, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hu
    · exact hS y hy

/-- **Fundamental Brzozowski Derivative Identity (1964, Section 3):**
`w ∈ (deriv a r).lang ↔ (a :: w) ∈ r.lang` for every extended regular expression `r`. -/
theorem brzoz64_deriv_sound {α : Type} [DecidableEq α] (a : α) (r : ExtRegex α) (w : List α) :
    w ∈ (deriv a r).lang ↔ (a :: w) ∈ r.lang := by
  induction r generalizing w with
  | zero => simp [deriv]
  | one => simp [deriv]
  | char c =>
    by_cases hac : a = c
    · subst hac; simp [deriv]
    · simp [deriv, hac]
  | add r s ihr ihs => simp [deriv, ihr, ihs]
  | mul r s ihr ihs =>
    by_cases hnull : nullable r = true
    · have hr0 : [] ∈ r.lang := (nullable_iff r).mp hnull
      simp only [deriv, hnull, ↓reduceIte, ExtRegex.lang_add, Set.mem_union,
        ExtRegex.mem_lang_mul, ihr, ihs]
      constructor
      · rintro (⟨u, hu, v, hv, rfl⟩ | hs)
        · exact ⟨a :: u, hu, v, hv, rfl⟩
        · exact ⟨[], hr0, a :: w, hs, rfl⟩
      · rintro ⟨u, hu, v, hv, huv⟩
        cases u with
        | nil =>
          simp only [List.nil_append] at huv
          subst huv
          exact Or.inr hv
        | cons b u' =>
          simp only [List.cons_append] at huv
          injection huv with hba hwu
          subst hba
          exact Or.inl ⟨u', hu, v, hv, hwu⟩
    · have hr0 : [] ∉ r.lang := fun h => hnull ((nullable_iff r).mpr h)
      simp only [deriv, hnull, Bool.false_eq_true, ↓reduceIte, ExtRegex.mem_lang_mul, ihr]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨a :: u, hu, v, hv, rfl⟩
      · rintro ⟨u, hu, v, hv, huv⟩
        cases u with
        | nil => exact absurd hu hr0
        | cons b u' =>
          simp only [List.cons_append] at huv
          injection huv with hba hwu
          subst hba
          exact ⟨u', hu, v, hv, hwu⟩
  | star r ihr =>
    simp only [deriv, ExtRegex.mem_lang_mul, ExtRegex.mem_lang_star]
    rw [cons_mem_star_iff]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      exact ⟨u, v, (ihr u).mp hu, hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      exact ⟨u, (ihr u).mpr hu, v, hv, huv⟩
  | inter r s ihr ihs => simp [deriv, ihr, ihs]
  | compl r ihr => simp [deriv, ihr]

/-- **Iterated Word Derivative Identity:**
`w ∈ (derivWord u r).lang ↔ (u ++ w) ∈ r.lang`. -/
theorem brzoz64_derivWord_sound {α : Type} [DecidableEq α]
    (u : List α) (r : ExtRegex α) (w : List α) :
    w ∈ (derivWord u r).lang ↔ (u ++ w) ∈ r.lang := by
  induction u generalizing r with
  | nil => simp [derivWord]
  | cons a u ih =>
    simp only [derivWord, List.cons_append]
    rw [ih (deriv a r), brzoz64_deriv_sound]

/-- Direct zero-automaton computable extended-regex membership matcher. -/
def matchesRegex {α : Type} [DecidableEq α] (r : ExtRegex α) (w : List α) : Bool :=
  nullable (derivWord w r)

/-- Soundness and completeness of the zero-automaton symbolic derivative matcher. -/
theorem matchesRegex_iff {α : Type} [DecidableEq α] (r : ExtRegex α) (w : List α) :
    matchesRegex r w = true ↔ w ∈ r.lang := by
  rw [matchesRegex, nullable_iff, brzoz64_derivWord_sound, List.append_nil]

/-! ## Section 3: Computable Structural Linear Order on `ExtRegex α` -/

/-- Constructor discriminant tag used for canonical total ordering on `ExtRegex α`. -/
def ctorTag {α : Type} : ExtRegex α → Nat
  | .zero => 0
  | .one => 1
  | .char _ => 2
  | .add _ _ => 3
  | .mul _ _ => 4
  | .star _ => 5
  | .inter _ _ => 6
  | .compl _ => 7

/-- Structural lexicographic comparison on `ExtRegex α` induced by a linear order on `α`. -/
def regexCmp {α : Type} [LinearOrder α] : ExtRegex α → ExtRegex α → Ordering
  | .zero, .zero => .eq
  | .one, .one => .eq
  | .char a, .char b => compare a b
  | .add r₁ s₁, .add r₂ s₂ => (regexCmp r₁ r₂).then (regexCmp s₁ s₂)
  | .mul r₁ s₁, .mul r₂ s₂ => (regexCmp r₁ r₂).then (regexCmp s₁ s₂)
  | .star r₁, .star r₂ => regexCmp r₁ r₂
  | .inter r₁ s₁, .inter r₂ s₂ => (regexCmp r₁ r₂).then (regexCmp s₁ s₂)
  | .compl r₁, .compl r₂ => regexCmp r₁ r₂
  | r, s => compare (ctorTag r) (ctorTag s)

private theorem ordering_then_eq_eq {o₁ o₂ : Ordering} :
    o₁.then o₂ = .eq ↔ o₁ = .eq ∧ o₂ = .eq := by
  cases o₁ <;> cases o₂ <;> decide

private theorem ordering_then_eq_lt {o₁ o₂ : Ordering} :
    o₁.then o₂ = .lt ↔ o₁ = .lt ∨ (o₁ = .eq ∧ o₂ = .lt) := by
  cases o₁ <;> cases o₂ <;> decide

private theorem ordering_then_swap (o₁ o₂ : Ordering) :
    (o₁.then o₂).swap = o₁.swap.then o₂.swap := by
  cases o₁ <;> cases o₂ <;> rfl

/-- Reflexivity of `regexCmp`. -/
theorem regexCmp_refl {α : Type} [LinearOrder α] (r : ExtRegex α) :
    regexCmp r r = .eq := by
  induction r with
  | zero => rfl
  | one => rfl
  | char a => simp [regexCmp]
  | add r s ihr ihs => simp [regexCmp, ihr, ihs]
  | mul r s ihr ihs => simp [regexCmp, ihr, ihs]
  | star r ihr => exact ihr
  | inter r s ihr ihs => simp [regexCmp, ihr, ihs]
  | compl r ihr => exact ihr

private theorem compare_swap_linear {α : Type} [LinearOrder α] (a b : α) :
    (compare a b).swap = compare b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · have h1 : compare a b = .lt := compare_lt_iff_lt.mpr h
    have h2 : compare b a = .gt := compare_gt_iff_gt.mpr h
    rw [h1, h2]; rfl
  · simp
  · have h1 : compare a b = .gt := compare_gt_iff_gt.mpr h
    have h2 : compare b a = .lt := compare_lt_iff_lt.mpr h
    rw [h1, h2]; rfl

/-- Antisymmetry (`swap`) of `regexCmp`. -/
theorem regexCmp_swap {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    (regexCmp r s).swap = regexCmp s r := by
  induction r generalizing s with
  | zero => cases s <;> rfl
  | one => cases s <;> rfl
  | char a =>
    cases s with
    | char b => exact compare_swap_linear a b
    | _ => rfl
  | add r₁ s₁ ihr ihs =>
    cases s with
    | add r₂ s₂ => simp [regexCmp, ordering_then_swap, ihr, ihs]
    | _ => rfl
  | mul r₁ s₁ ihr ihs =>
    cases s with
    | mul r₂ s₂ => simp [regexCmp, ordering_then_swap, ihr, ihs]
    | _ => rfl
  | star r₁ ihr =>
    cases s with
    | star r₂ => exact ihr r₂
    | _ => rfl
  | inter r₁ s₁ ihr ihs =>
    cases s with
    | inter r₂ s₂ => simp [regexCmp, ordering_then_swap, ihr, ihs]
    | _ => rfl
  | compl r₁ ihr =>
    cases s with
    | compl r₂ => exact ihr r₂
    | _ => rfl

/-- Equality characterization of `regexCmp`. -/
theorem regexCmp_eq_iff {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    regexCmp r s = .eq ↔ r = s := by
  induction r generalizing s with
  | zero => cases s <;> simp [regexCmp, ctorTag]
  | one => cases s <;> simp [regexCmp, ctorTag]
  | char a =>
    cases s with
    | char b => simp [regexCmp]
    | _ => simp [regexCmp, ctorTag]
  | add r₁ s₁ ihr ihs =>
    cases s with
    | add r₂ s₂ => simp [regexCmp, ihr, ihs]
    | _ => simp [regexCmp, ctorTag]
  | mul r₁ s₁ ihr ihs =>
    cases s with
    | mul r₂ s₂ => simp [regexCmp, ihr, ihs]
    | _ => simp [regexCmp, ctorTag]
  | star r₁ ihr =>
    cases s with
    | star r₂ => simp [regexCmp, ihr]
    | _ => simp [regexCmp, ctorTag]
  | inter r₁ s₁ ihr ihs =>
    cases s with
    | inter r₂ s₂ => simp [regexCmp, ihr, ihs]
    | _ => simp [regexCmp, ctorTag]
  | compl r₁ ihr =>
    cases s with
    | compl r₂ => simp [regexCmp, ihr]
    | _ => simp [regexCmp, ctorTag]

private theorem regexCmp_lt_of_tag_lt {α : Type} [LinearOrder α] {r s : ExtRegex α}
    (h : ctorTag r < ctorTag s) : regexCmp r s = .lt := by
  cases r <;> cases s <;> simp [ctorTag] at h <;> simp [regexCmp, ctorTag, compare_lt_iff_lt]

private theorem tag_le_of_regexCmp_lt {α : Type} [LinearOrder α] {r s : ExtRegex α}
    (h : regexCmp r s = .lt) : ctorTag r ≤ ctorTag s := by
  cases r <;> cases s <;> simp [regexCmp, ctorTag, compare_lt_iff_lt] at h ⊢

/-- Transitivity of `regexCmp` on `.lt`. -/
theorem regexCmp_lt_trans {α : Type} [LinearOrder α] {x y z : ExtRegex α}
    (hxy : regexCmp x y = .lt) (hyz : regexCmp y z = .lt) : regexCmp x z = .lt := by
  induction x generalizing y z with
  | zero =>
    have h2 := tag_le_of_regexCmp_lt hyz
    have hlt : ctorTag (.zero : ExtRegex α) < ctorTag y := by
      cases y <;> simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢
    exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le hlt h2)
  | one =>
    have h2 := tag_le_of_regexCmp_lt hyz
    have hlt : ctorTag (.one : ExtRegex α) < ctorTag y := by
      cases y <;> simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢
    exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le hlt h2)
  | char a =>
    cases y with
    | char b =>
      cases z with
      | char c =>
        simp only [regexCmp, compare_lt_iff_lt] at hxy hyz ⊢
        exact lt_trans hxy hyz
      | _ =>
        exact regexCmp_lt_of_tag_lt (by simp [regexCmp, ctorTag, compare_lt_iff_lt] at hyz ⊢)
    | _ =>
      have h2 := tag_le_of_regexCmp_lt hyz
      exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le (by
        simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢) h2)
  | add r₁ s₁ ihr ihs =>
    cases y with
    | add r₂ s₂ =>
      cases z with
      | add r₃ s₃ =>
        simp only [regexCmp, ordering_then_eq_lt] at hxy hyz ⊢
        rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩
        · exact Or.inl (ihr h1 h3)
        · rw [(regexCmp_eq_iff _ _).mp h3] at h1; exact Or.inl h1
        · rw [(regexCmp_eq_iff _ _).mp h1]; exact Or.inl h3
        · rw [(regexCmp_eq_iff _ _).mp h1, (regexCmp_eq_iff _ _).mp h3]
          exact Or.inr ⟨regexCmp_refl _, ihs h2 h4⟩
      | _ =>
        exact regexCmp_lt_of_tag_lt (by simp [regexCmp, ctorTag, compare_lt_iff_lt] at hyz ⊢)
    | _ =>
      have h2 := tag_le_of_regexCmp_lt hyz
      exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le (by
        simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢) h2)
  | mul r₁ s₁ ihr ihs =>
    cases y with
    | mul r₂ s₂ =>
      cases z with
      | mul r₃ s₃ =>
        simp only [regexCmp, ordering_then_eq_lt] at hxy hyz ⊢
        rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩
        · exact Or.inl (ihr h1 h3)
        · rw [(regexCmp_eq_iff _ _).mp h3] at h1; exact Or.inl h1
        · rw [(regexCmp_eq_iff _ _).mp h1]; exact Or.inl h3
        · rw [(regexCmp_eq_iff _ _).mp h1, (regexCmp_eq_iff _ _).mp h3]
          exact Or.inr ⟨regexCmp_refl _, ihs h2 h4⟩
      | _ =>
        exact regexCmp_lt_of_tag_lt (by simp [regexCmp, ctorTag, compare_lt_iff_lt] at hyz ⊢)
    | _ =>
      have h2 := tag_le_of_regexCmp_lt hyz
      exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le (by
        simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢) h2)
  | star r₁ ihr =>
    cases y with
    | star r₂ =>
      cases z with
      | star r₃ => exact ihr hxy hyz
      | _ =>
        exact regexCmp_lt_of_tag_lt (by simp [regexCmp, ctorTag, compare_lt_iff_lt] at hyz ⊢)
    | _ =>
      have h2 := tag_le_of_regexCmp_lt hyz
      exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le (by
        simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢) h2)
  | inter r₁ s₁ ihr ihs =>
    cases y with
    | inter r₂ s₂ =>
      cases z with
      | inter r₃ s₃ =>
        simp only [regexCmp, ordering_then_eq_lt] at hxy hyz ⊢
        rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩
        · exact Or.inl (ihr h1 h3)
        · rw [(regexCmp_eq_iff _ _).mp h3] at h1; exact Or.inl h1
        · rw [(regexCmp_eq_iff _ _).mp h1]; exact Or.inl h3
        · rw [(regexCmp_eq_iff _ _).mp h1, (regexCmp_eq_iff _ _).mp h3]
          exact Or.inr ⟨regexCmp_refl _, ihs h2 h4⟩
      | _ =>
        exact regexCmp_lt_of_tag_lt (by simp [regexCmp, ctorTag, compare_lt_iff_lt] at hyz ⊢)
    | _ =>
      have h2 := tag_le_of_regexCmp_lt hyz
      exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le (by
        simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢) h2)
  | compl r₁ ihr =>
    cases y with
    | compl r₂ =>
      cases z with
      | compl r₃ => exact ihr hxy hyz
      | _ =>
        exact regexCmp_lt_of_tag_lt (by simp [regexCmp, ctorTag, compare_lt_iff_lt] at hyz ⊢)
    | _ =>
      have h2 := tag_le_of_regexCmp_lt hyz
      exact regexCmp_lt_of_tag_lt (lt_of_lt_of_le (by
        simp [regexCmp, ctorTag, compare_lt_iff_lt] at hxy ⊢) h2)

/-- Computable `LinearOrder` instance on `ExtRegex α` derived from `regexCmp`. -/
instance instLinearOrderExtRegex {α : Type} [LinearOrder α] : LinearOrder (ExtRegex α) where
  le r s := regexCmp r s ≠ .gt
  lt r s := regexCmp r s = .lt
  le_refl r := by simp [regexCmp_refl]
  le_trans a b c hab hbc := by
    cases hc1 : regexCmp a b with
    | gt => exact absurd hc1 hab
    | eq =>
      rw [(regexCmp_eq_iff a b).mp hc1]; exact hbc
    | lt =>
      cases hc2 : regexCmp b c with
      | gt => exact absurd hc2 hbc
      | eq =>
        rw [← (regexCmp_eq_iff b c).mp hc2, hc1]; decide
      | lt =>
        rw [regexCmp_lt_trans hc1 hc2]; decide
  lt_iff_le_not_ge a b := by
    have hsw := regexCmp_swap a b
    cases h : regexCmp a b <;> rw [h] at hsw <;> simp [← hsw]
  le_antisymm a b hab hba := by
    have hsw := regexCmp_swap a b
    cases h : regexCmp a b with
    | eq => exact (regexCmp_eq_iff a b).mp h
    | gt => exact absurd h hab
    | lt =>
      rw [h] at hsw
      exact absurd hsw.symm hba
  le_total a b := by
    have hsw := regexCmp_swap a b
    cases h : regexCmp a b <;> rw [h] at hsw <;> simp [← hsw]
  toDecidableLE a b := inferInstanceAs (Decidable (regexCmp a b ≠ .gt))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (regexCmp a b = .lt))

/-! ## Section 4: Canonical ACI Normalization and ACI-Normalized Derivatives -/

/-- Predicate asserting that an expression is atomic with respect to `+` (neither `zero` nor an
`add` node). -/
def IsAddAtom {α : Type} (r : ExtRegex α) : Prop :=
  r ≠ .zero ∧ ∀ u v, r ≠ .add u v

/-- Flattens all top-level `add` nodes into a finite set of non-`zero` summands. -/
def flattenAdd {α : Type} [DecidableEq α] : ExtRegex α → Finset (ExtRegex α)
  | .zero => ∅
  | .add r s => flattenAdd r ∪ flattenAdd s
  | r => {r}

/-- Every element produced by `flattenAdd r` is an `IsAddAtom`. -/
theorem flattenAdd_isAddAtom {α : Type} [DecidableEq α] (r : ExtRegex α) :
    ∀ x ∈ flattenAdd r, IsAddAtom x := by
  induction r with
  | zero => simp [flattenAdd]
  | add r s ihr ihs =>
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact ihr x h
    · exact ihs x h
  | one =>
    intro x hx; simp only [flattenAdd, Finset.mem_singleton] at hx; subst hx
    exact ⟨(fun h => nomatch h), (fun _ _ h => nomatch h)⟩
  | char a =>
    intro x hx; simp only [flattenAdd, Finset.mem_singleton] at hx; subst hx
    exact ⟨(fun h => nomatch h), (fun _ _ h => nomatch h)⟩
  | mul r s _ _ =>
    intro x hx; simp only [flattenAdd, Finset.mem_singleton] at hx; subst hx
    exact ⟨(fun h => nomatch h), (fun _ _ h => nomatch h)⟩
  | star r _ =>
    intro x hx; simp only [flattenAdd, Finset.mem_singleton] at hx; subst hx
    exact ⟨(fun h => nomatch h), (fun _ _ h => nomatch h)⟩
  | inter r s _ _ =>
    intro x hx; simp only [flattenAdd, Finset.mem_singleton] at hx; subst hx
    exact ⟨(fun h => nomatch h), (fun _ _ h => nomatch h)⟩
  | compl r _ =>
    intro x hx; simp only [flattenAdd, Finset.mem_singleton] at hx; subst hx
    exact ⟨(fun h => nomatch h), (fun _ _ h => nomatch h)⟩

/-- Rebuilds a right-associated sum from a list of expressions (`[] ↦ zero`, `[x] ↦ x`). -/
def rebuildList {α : Type} : List (ExtRegex α) → ExtRegex α
  | [] => .zero
  | [x] => x
  | x :: y :: rest => .add x (rebuildList (y :: rest))

/-- Rebuilds a canonical right-associated, sorted, duplicate-free sum from a `Finset`. -/
def rebuildAdd {α : Type} [LinearOrder α] (S : Finset (ExtRegex α)) : ExtRegex α :=
  rebuildList (S.sort (· ≤ ·))

/-- Flattening a single `IsAddAtom` gives the singleton set `{x}`. -/
theorem flattenAdd_of_isAddAtom {α : Type} [DecidableEq α] {x : ExtRegex α} (hx : IsAddAtom x) :
    flattenAdd x = {x} := by
  cases x with
  | zero => exact absurd rfl hx.1
  | add u v => exact absurd rfl (hx.2 u v)
  | _ => rfl

/-- Flattening `rebuildList L` recovers `L.toFinset` when every element of `L` is an `IsAddAtom`. -/
theorem flattenAdd_rebuildList {α : Type} [DecidableEq α] (L : List (ExtRegex α))
    (hL : ∀ x ∈ L, IsAddAtom x) :
    flattenAdd (rebuildList L) = L.toFinset := by
  induction L with
  | nil => simp [rebuildList, flattenAdd]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [rebuildList, flattenAdd_of_isAddAtom (hL x List.mem_cons_self)]
      ext z; simp
    | cons y rest =>
      simp only [rebuildList, flattenAdd, List.toFinset_cons]
      rw [flattenAdd_of_isAddAtom (hL x List.mem_cons_self),
        ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))]
      ext z; simp; tauto

/-- Flattening `rebuildAdd S` recovers `S` whenever every element of `S` is an `IsAddAtom`. -/
theorem flattenAdd_rebuildAdd {α : Type} [LinearOrder α] (S : Finset (ExtRegex α))
    (hS : ∀ x ∈ S, IsAddAtom x) :
    flattenAdd (rebuildAdd S) = S := by
  rw [rebuildAdd, flattenAdd_rebuildList]
  · ext x
    simp
  · intro x hx
    exact hS x ((Finset.mem_sort (· ≤ ·)).mp hx)

/-- `rebuildAdd ∅ = zero`. -/
@[simp] theorem rebuildAdd_empty {α : Type} [LinearOrder α] :
    rebuildAdd (∅ : Finset (ExtRegex α)) = .zero := by
  simp [rebuildAdd, rebuildList]

/-- `rebuildAdd {x} = x`. -/
@[simp] theorem rebuildAdd_singleton {α : Type} [LinearOrder α] (x : ExtRegex α) :
    rebuildAdd ({x} : Finset (ExtRegex α)) = x := by
  simp [rebuildAdd, rebuildList]

/-- Language of `rebuildList L` is the union of languages of elements of `L`. -/
theorem mem_lang_rebuildList {α : Type} (L : List (ExtRegex α)) (w : List α) :
    w ∈ (rebuildList L).lang ↔ ∃ x ∈ L, w ∈ x.lang := by
  induction L with
  | nil => simp [rebuildList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [rebuildList]
    | cons y rest =>
      simp only [rebuildList, ExtRegex.lang_add, Set.mem_union, ih, List.mem_cons,
        exists_eq_or_imp]

/-- Language of `rebuildAdd S` is the union of languages of elements of `S`. -/
theorem mem_lang_rebuildAdd {α : Type} [LinearOrder α] (S : Finset (ExtRegex α)) (w : List α) :
    w ∈ (rebuildAdd S).lang ↔ ∃ x ∈ S, w ∈ x.lang := by
  rw [rebuildAdd, mem_lang_rebuildList]
  simp [Finset.mem_sort]

/-- Language of `r` is the union of languages of its flattened summands `flattenAdd r`. -/
theorem mem_lang_flattenAdd {α : Type} [DecidableEq α] (r : ExtRegex α) (w : List α) :
    w ∈ r.lang ↔ ∃ x ∈ flattenAdd r, w ∈ x.lang := by
  induction r with
  | zero => simp [flattenAdd]
  | add r s ihr ihs =>
    simp only [ExtRegex.lang_add, Set.mem_union, flattenAdd, Finset.mem_union, ihr, ihs]
    constructor
    · rintro (⟨x, hx, hw⟩ | ⟨x, hx, hw⟩)
      · exact ⟨x, Or.inl hx, hw⟩
      · exact ⟨x, Or.inr hx, hw⟩
    · rintro ⟨x, hx | hx, hw⟩
      · exact Or.inl ⟨x, hx, hw⟩
      · exact Or.inr ⟨x, hx, hw⟩
  | _ => simp [flattenAdd]

/-- Smart ACI sum constructor combining flattened summands into canonical sorted form. -/
def mkAdd {α : Type} [LinearOrder α] (r s : ExtRegex α) : ExtRegex α :=
  rebuildAdd (flattenAdd r ∪ flattenAdd s)

/-- Smart multiplication constructor simplifying `0` and `1` identities. -/
def mkMul {α : Type} : ExtRegex α → ExtRegex α → ExtRegex α
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, s => s
  | r, .one => r
  | r, s => .mul r s

/-- Canonical ACI sum of a finite set of expressions (flattening nested `add`s and dropping
`zero`). -/
def aciSum {α : Type} [LinearOrder α] (S : Finset (ExtRegex α)) : ExtRegex α :=
  rebuildAdd (S.biUnion flattenAdd)

/-- Computable canonical ACI normalizer modulo Associativity, Commutativity, Idempotence of `+`
and `0`/`1` identities. -/
def normACI {α : Type} [LinearOrder α] : ExtRegex α → ExtRegex α
  | .zero => .zero
  | .one => .one
  | .char a => .char a
  | .add r s => mkAdd (normACI r) (normACI s)
  | .mul r s => mkMul (normACI r) (normACI s)
  | .star r => .star (normACI r)
  | .inter r s => .inter (normACI r) (normACI s)
  | .compl r => .compl (normACI r)

/-- Semantic preservation of `mkAdd`. -/
theorem lang_mkAdd {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    (mkAdd r s).lang = r.lang ∪ s.lang := by
  ext w
  rw [mkAdd, mem_lang_rebuildAdd, Set.mem_union, mem_lang_flattenAdd r w, mem_lang_flattenAdd s w]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, hw⟩
    · exact Or.inl ⟨x, hx, hw⟩
    · exact Or.inr ⟨x, hx, hw⟩
  · rintro (⟨x, hx, hw⟩ | ⟨x, hx, hw⟩)
    · exact ⟨x, Or.inl hx, hw⟩
    · exact ⟨x, Or.inr hx, hw⟩

/-- Semantic preservation of `mkMul`. -/
theorem lang_mkMul {α : Type} (r s : ExtRegex α) :
    (mkMul r s).lang = (r.mul s).lang := by
  cases r with
  | zero => ext w; simp [mkMul]
  | one =>
    cases s with
    | zero => ext w; simp [mkMul]
    | _ =>
      ext w
      simp only [mkMul, ExtRegex.mem_lang_mul, ExtRegex.lang_one, Set.mem_singleton_iff]
      exact ⟨fun hw => ⟨[], rfl, w, hw, rfl⟩, by rintro ⟨_, rfl, v, hv, rfl⟩; exact hv⟩
  | _ =>
    cases s with
    | zero => ext w; simp [mkMul]
    | one =>
      ext w
      simp only [mkMul, ExtRegex.mem_lang_mul, ExtRegex.lang_one, Set.mem_singleton_iff]
      exact ⟨fun hw => ⟨w, hw, [], rfl, List.append_nil w⟩,
        by rintro ⟨u, hu, _, rfl, rfl⟩; simpa using hu⟩
    | _ => rfl

/-- Semantic preservation of `aciSum`. -/
theorem mem_lang_aciSum {α : Type} [LinearOrder α] (S : Finset (ExtRegex α)) (w : List α) :
    w ∈ (aciSum S).lang ↔ ∃ r ∈ S, w ∈ r.lang := by
  rw [aciSum, mem_lang_rebuildAdd]
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨x, ⟨r, hr, hx⟩, hw⟩
    exact ⟨r, hr, (mem_lang_flattenAdd r w).mpr ⟨x, hx, hw⟩⟩
  · rintro ⟨r, hr, hw⟩
    obtain ⟨x, hx, hxw⟩ := (mem_lang_flattenAdd r w).mp hw
    exact ⟨x, ⟨r, hr, hx⟩, hxw⟩

/-- **Semantic Preservation of `normACI`:** `(normACI r).lang = r.lang`. -/
theorem lang_normACI {α : Type} [LinearOrder α] (r : ExtRegex α) :
    (normACI r).lang = r.lang := by
  induction r with
  | zero => rfl
  | one => rfl
  | char a => rfl
  | add r s ihr ihs => simp [normACI, lang_mkAdd, ihr, ihs]
  | mul r s ihr ihs => simp [normACI, lang_mkMul, ihr, ihs]
  | star r ihr => simp [normACI, ihr]
  | inter r s ihr ihs => simp [normACI, ihr, ihs]
  | compl r ihr => simp [normACI, ihr]

/-- `normACI` preserves nullability. -/
theorem nullable_normACI {α : Type} [LinearOrder α] (r : ExtRegex α) :
    nullable (normACI r) = nullable r := by
  apply Bool.eq_iff_iff.mpr
  rw [nullable_iff, nullable_iff, lang_normACI]

private theorem mkMul_zero_left {α : Type} (s : ExtRegex α) : mkMul .zero s = .zero := rfl

private theorem mkMul_zero_right {α : Type} (r : ExtRegex α) : mkMul r .zero = .zero := by
  cases r <;> rfl

private theorem mkMul_one_left {α : Type} (s : ExtRegex α) : mkMul .one s = s := by
  cases s <;> rfl

private theorem mkMul_one_right {α : Type} (r : ExtRegex α) : mkMul r .one = r := by
  cases r <;> rfl

private theorem mkMul_eq_mul {α : Type} {r s : ExtRegex α}
    (hr0 : r ≠ .zero) (hr1 : r ≠ .one) (hs0 : s ≠ .zero) (hs1 : s ≠ .one) :
    mkMul r s = .mul r s := by
  cases r with
  | zero => exact absurd rfl hr0
  | one => exact absurd rfl hr1
  | _ =>
    cases s with
    | zero => exact absurd rfl hs0
    | one => exact absurd rfl hs1
    | _ => rfl

private theorem normACI_invariant_mul {α : Type} [LinearOrder α] {r' s' : ExtRegex α}
    (hr : normACI r' = r' ∧ rebuildAdd (flattenAdd r') = r' ∧
      ∀ x ∈ flattenAdd r', normACI x = x)
    (hs : normACI s' = s' ∧ rebuildAdd (flattenAdd s') = s' ∧
      ∀ x ∈ flattenAdd s', normACI x = x) :
    normACI (mkMul r' s') = mkMul r' s' ∧
      rebuildAdd (flattenAdd (mkMul r' s')) = mkMul r' s' ∧
      ∀ x ∈ flattenAdd (mkMul r' s'), normACI x = x := by
  by_cases hr0 : r' = .zero
  · subst hr0; simp [mkMul_zero_left, normACI, flattenAdd]
  · by_cases hs0 : s' = .zero
    · subst hs0; simp [mkMul_zero_right, normACI, flattenAdd]
    · by_cases hr1 : r' = .one
      · subst hr1; simpa [mkMul_one_left] using hs
      · by_cases hs1 : s' = .one
        · subst hs1; simpa [mkMul_one_right] using hr
        · rw [mkMul_eq_mul hr0 hr1 hs0 hs1]
          refine ⟨by simp [normACI, hr.1, hs.1, mkMul_eq_mul hr0 hr1 hs0 hs1],
            by simp [flattenAdd], ?_⟩
          intro x hx
          simp only [flattenAdd, Finset.mem_singleton] at hx
          subst hx
          simp [normACI, hr.1, hs.1, mkMul_eq_mul hr0 hr1 hs0 hs1]

/-- Structural invariant characterizing canonical ACI-normalized expressions. -/
private theorem normACI_invariant {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (normACI r) = normACI r ∧
      rebuildAdd (flattenAdd (normACI r)) = normACI r ∧
      (∀ x ∈ flattenAdd (normACI r), normACI x = x) := by
  induction r with
  | zero => simp [normACI, flattenAdd]
  | one => simp [normACI, flattenAdd]
  | char a => simp [normACI, flattenAdd]
  | star r ihr =>
    obtain ⟨h1, _, _⟩ := ihr
    refine ⟨by simp [normACI, h1], by simp [normACI, flattenAdd], ?_⟩
    intro x hx
    simp only [normACI, flattenAdd, Finset.mem_singleton] at hx
    subst hx
    simp [normACI, h1]
  | inter r s ihr ihs =>
    obtain ⟨h1r, _, _⟩ := ihr
    obtain ⟨h1s, _, _⟩ := ihs
    refine ⟨by simp [normACI, h1r, h1s], by simp [normACI, flattenAdd], ?_⟩
    intro x hx
    simp only [normACI, flattenAdd, Finset.mem_singleton] at hx
    subst hx
    simp [normACI, h1r, h1s]
  | compl r ihr =>
    obtain ⟨h1, _, _⟩ := ihr
    refine ⟨by simp [normACI, h1], by simp [normACI, flattenAdd], ?_⟩
    intro x hx
    simp only [normACI, flattenAdd, Finset.mem_singleton] at hx
    subst hx
    simp [normACI, h1]
  | mul r s ihr ihs =>
    exact normACI_invariant_mul ihr ihs
  | add r s ihr ihs =>
    obtain ⟨_, _, h3r⟩ := ihr
    obtain ⟨_, _, h3s⟩ := ihs
    have hAtom : ∀ x ∈ flattenAdd (normACI r) ∪ flattenAdd (normACI s), IsAddAtom x := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact flattenAdd_isAddAtom _ x h
      · exact flattenAdd_isAddAtom _ x h
    have hNorm : ∀ x ∈ flattenAdd (normACI r) ∪ flattenAdd (normACI s), normACI x = x := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact h3r x h
      · exact h3s x h
    have hFlat : flattenAdd (rebuildAdd (flattenAdd (normACI r) ∪ flattenAdd (normACI s))) =
        flattenAdd (normACI r) ∪ flattenAdd (normACI s) :=
      flattenAdd_rebuildAdd _ hAtom
    have hRebNorm : ∀ L : List (ExtRegex α),
        (∀ x ∈ L, IsAddAtom x ∧ normACI x = x) →
        normACI (rebuildList L) = rebuildAdd L.toFinset := by
      intro L
      induction L with
      | nil => intro _; simp [rebuildList, normACI]
      | cons x xs ihL =>
        intro hL
        cases xs with
        | nil =>
          have hset : ([x] : List (ExtRegex α)).toFinset = {x} := by ext z; simp
          rw [rebuildList, hset, rebuildAdd_singleton]
          exact (hL x List.mem_cons_self).2
        | cons y rest =>
          simp only [rebuildList, normACI, mkAdd]
          rw [(hL x List.mem_cons_self).2,
            ihL (fun z hz => hL z (List.mem_cons_of_mem _ hz))]
          rw [flattenAdd_of_isAddAtom (hL x List.mem_cons_self).1]
          rw [flattenAdd_rebuildAdd]
          · congr 1
            ext z
            simp; tauto
          · intro z hz
            exact (hL z (List.mem_cons_of_mem _ (List.mem_toFinset.mp hz))).1
    have hIdem : normACI (rebuildAdd (flattenAdd (normACI r) ∪ flattenAdd (normACI s))) =
        rebuildAdd (flattenAdd (normACI r) ∪ flattenAdd (normACI s)) := by
      rw [rebuildAdd, hRebNorm]
      · congr 1
        ext z
        simp
      · intro z hz
        have hz' := (Finset.mem_sort (· ≤ ·)).mp hz
        exact ⟨hAtom z hz', hNorm z hz'⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [normACI, mkAdd] using hIdem
    · simp only [normACI, mkAdd, hFlat]
    · intro x hx
      simp only [normACI, mkAdd, hFlat] at hx
      exact hNorm x hx

/-- Idempotence of `normACI`: `normACI (normACI r) = normACI r`. -/
@[simp] theorem normACI_idem {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (normACI r) = normACI r :=
  (normACI_invariant r).1

/-- Rebuilding the flattened summands of `normACI r` recovers `normACI r`. -/
theorem rebuildAdd_flattenAdd_normACI {α : Type} [LinearOrder α] (r : ExtRegex α) :
    rebuildAdd (flattenAdd (normACI r)) = normACI r :=
  (normACI_invariant r).2.1

/-- Every flattened summand of `normACI r` is fixed by `normACI`. -/
theorem normACI_mem_flattenAdd {α : Type} [LinearOrder α] {r x : ExtRegex α}
    (hx : x ∈ flattenAdd (normACI r)) : normACI x = x :=
  (normACI_invariant r).2.2 x hx

/-- Flattening `normACI (add r s)` equals the union of flattened summands of `normACI r` and
`normACI s`. -/
theorem flattenAdd_normACI_add {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    flattenAdd (normACI (.add r s)) = flattenAdd (normACI r) ∪ flattenAdd (normACI s) := by
  simp only [normACI, mkAdd]
  apply flattenAdd_rebuildAdd
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact flattenAdd_isAddAtom _ x h
  · exact flattenAdd_isAddAtom _ x h

/-- Commutativity of `+` under `normACI`. -/
theorem normACI_add_comm {α : Type} [LinearOrder α] (r s : ExtRegex α) :
    normACI (.add r s) = normACI (.add s r) := by
  simp [normACI, mkAdd, Finset.union_comm]

/-- Associativity of `+` under `normACI`. -/
theorem normACI_add_assoc {α : Type} [LinearOrder α] (r s t : ExtRegex α) :
    normACI (.add (.add r s) t) = normACI (.add r (.add s t)) := by
  change mkAdd (normACI (.add r s)) (normACI t) = mkAdd (normACI r) (normACI (.add s t))
  rw [mkAdd, mkAdd, flattenAdd_normACI_add, flattenAdd_normACI_add, Finset.union_assoc]

/-- Idempotence of `+` under `normACI`. -/
theorem normACI_add_idem {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (.add r r) = normACI r := by
  simp [normACI, mkAdd, rebuildAdd_flattenAdd_normACI]

/-- Right additive identity `r + 0 = r` under `normACI`. -/
theorem normACI_add_zero {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (.add r .zero) = normACI r := by
  simp [normACI, mkAdd, flattenAdd, rebuildAdd_flattenAdd_normACI]

/-- Left additive identity `0 + r = r` under `normACI`. -/
theorem normACI_zero_add {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (.add .zero r) = normACI r := by
  simp [normACI, mkAdd, flattenAdd, rebuildAdd_flattenAdd_normACI]

/-- Right multiplicative annihilator `r · 0 = 0` under `normACI`. -/
theorem normACI_mul_zero {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (.mul r .zero) = .zero := by
  simp only [normACI]
  cases normACI r <;> rfl

/-- Left multiplicative annihilator `0 · r = 0` under `normACI`. -/
theorem normACI_zero_mul {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (.mul .zero r) = .zero := rfl

/-- Right multiplicative identity `r · 1 = r` under `normACI`. -/
theorem normACI_mul_one {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (.mul r .one) = normACI r := by
  simp only [normACI]
  cases normACI r <;> rfl

/-- Left multiplicative identity `1 · r = r` under `normACI`. -/
theorem normACI_one_mul {α : Type} [LinearOrder α] (r : ExtRegex α) :
    normACI (.mul .one r) = normACI r := by
  simp only [normACI]
  cases normACI r <;> rfl

/-- `normACI (mkAdd r s) = normACI (add r s)`. -/
theorem normACI_mkAdd_of_norm {α : Type} [LinearOrder α] {r s : ExtRegex α}
    (hr : normACI r = r) (hs : normACI s = s) :
    normACI (mkAdd r s) = mkAdd r s := by
  have h : mkAdd r s = normACI (.add r s) := by simp [normACI, hr, hs]
  rw [h, normACI_idem]

/-- `normACI (mkMul r s) = mkMul r s` when `r` and `s` are already normalized. -/
theorem normACI_mkMul_of_norm {α : Type} [LinearOrder α] {r s : ExtRegex α}
    (hr : normACI r = r) (hs : normACI s = s) :
    normACI (mkMul r s) = mkMul r s := by
  have h : mkMul r s = normACI (.mul r s) := by simp [normACI, hr, hs]
  rw [h, normACI_idem]

/-- `normACI (aciSum S) = aciSum S` when every element of `S` is already normalized. -/
theorem normACI_aciSum_of_norm {α : Type} [LinearOrder α] {S : Finset (ExtRegex α)}
    (hS : ∀ r ∈ S, normACI r = r) :
    normACI (aciSum S) = aciSum S := by
  have hReb : ∀ L : List (ExtRegex α),
      (∀ x ∈ L, IsAddAtom x ∧ normACI x = x) →
      normACI (rebuildList L) = rebuildAdd L.toFinset := by
    intro L
    induction L with
    | nil => intro _; simp [rebuildList, normACI]
    | cons x xs ihL =>
      intro hL
      cases xs with
      | nil =>
        have hset : ([x] : List (ExtRegex α)).toFinset = {x} := by ext z; simp
        rw [rebuildList, hset, rebuildAdd_singleton]
        exact (hL x List.mem_cons_self).2
      | cons y rest =>
        simp only [rebuildList, normACI, mkAdd]
        rw [(hL x List.mem_cons_self).2,
          ihL (fun z hz => hL z (List.mem_cons_of_mem _ hz))]
        rw [flattenAdd_of_isAddAtom (hL x List.mem_cons_self).1]
        rw [flattenAdd_rebuildAdd]
        · congr 1; ext z; simp; tauto
        · intro z hz
          exact (hL z (List.mem_cons_of_mem _ (List.mem_toFinset.mp hz))).1
  rw [aciSum, rebuildAdd, hReb]
  · congr 1
    ext z
    simp
  · intro z hz
    have hz' := (Finset.mem_sort (· ≤ ·)).mp hz
    obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz'
    have hzr' : z ∈ flattenAdd (normACI r) := by rwa [hS r hr]
    exact ⟨flattenAdd_isAddAtom _ z hzr', normACI_mem_flattenAdd hzr'⟩

/-- `flattenAdd (aciSum S) = S.biUnion flattenAdd`. -/
theorem flattenAdd_aciSum {α : Type} [LinearOrder α] (S : Finset (ExtRegex α)) :
    flattenAdd (aciSum S) = S.biUnion flattenAdd := by
  rw [aciSum]
  apply flattenAdd_rebuildAdd
  intro x hx
  obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
  exact flattenAdd_isAddAtom r x hxr

/-- ACI-normalized single-symbol derivative: `derivACI a r := normACI (deriv a r)`. -/
def derivACI {α : Type} [LinearOrder α] (a : α) (r : ExtRegex α) : ExtRegex α :=
  normACI (deriv a r)

/-- ACI-normalized word derivative starting from `normACI r`. -/
def derivWordACI {α : Type} [LinearOrder α] : List α → ExtRegex α → ExtRegex α
  | [], r => normACI r
  | a :: w, r => derivWordACI w (derivACI a r)

/-- `derivACI` always outputs an ACI-normalized expression. -/
@[simp] theorem normACI_derivACI {α : Type} [LinearOrder α] (a : α) (r : ExtRegex α) :
    normACI (derivACI a r) = derivACI a r :=
  normACI_idem _

/-- Distributivity of `flattenAdd ∘ derivACI a` across `rebuildList`. -/
private theorem flattenAdd_derivACI_rebuildList {α : Type} [LinearOrder α]
    (a : α) (L : List (ExtRegex α)) :
    flattenAdd (derivACI a (rebuildList L)) =
      L.toFinset.biUnion (fun x => flattenAdd (derivACI a x)) := by
  induction L with
  | nil => simp [rebuildList, derivACI, deriv, normACI, flattenAdd]
  | cons x xs ih =>
    cases xs with
    | nil => simp [rebuildList]
    | cons y rest =>
      simp only [rebuildList, derivACI, deriv, flattenAdd_normACI_add]
      rw [show normACI (deriv a (rebuildList (y :: rest))) =
        derivACI a (rebuildList (y :: rest)) from rfl, ih]
      ext z
      simp [derivACI]

/-- Distributivity of `flattenAdd ∘ derivACI a` across `rebuildAdd`. -/
theorem flattenAdd_derivACI_rebuildAdd {α : Type} [LinearOrder α]
    (a : α) (S : Finset (ExtRegex α)) :
    flattenAdd (derivACI a (rebuildAdd S)) =
      S.biUnion (fun x => flattenAdd (derivACI a x)) := by
  rw [rebuildAdd, flattenAdd_derivACI_rebuildList]
  congr 1
  ext x
  simp

private theorem mkAdd_zero_left {α : Type} [LinearOrder α] (r : ExtRegex α) :
    mkAdd .zero (normACI r) = normACI r := by
  simp [mkAdd, flattenAdd, rebuildAdd_flattenAdd_normACI]

private theorem mkAdd_zero_right {α : Type} [LinearOrder α] (r : ExtRegex α) :
    mkAdd (normACI r) .zero = normACI r := by
  simp [mkAdd, flattenAdd, rebuildAdd_flattenAdd_normACI]

/-- **Key Commutation Theorem:** `derivACI a (normACI r) = derivACI a r`.
Taking an ACI-normalized derivative commutes with prior ACI normalization. -/
theorem derivACI_normACI {α : Type} [LinearOrder α] (a : α) (r : ExtRegex α) :
    derivACI a (normACI r) = derivACI a r := by
  induction r with
  | zero => rfl
  | one => rfl
  | char c => rfl
  | compl r ihr =>
    simp only [derivACI, normACI, deriv] at ihr ⊢
    rw [ihr]
  | inter r s ihr ihs =>
    simp only [derivACI, normACI, deriv] at ihr ihs ⊢
    rw [ihr, ihs]
  | star r ihr =>
    simp only [derivACI, normACI, deriv] at ihr ⊢
    rw [ihr, normACI_idem]
  | mul r s ihr ihs =>
    have hnull : nullable (normACI r) = nullable r := nullable_normACI r
    by_cases hr0 : normACI r = .zero
    · have hn : nullable r = false := by rw [← hnull, hr0]; rfl
      have hd : derivACI a r = .zero := by rw [← ihr, hr0]; rfl
      simp only [derivACI, normACI, hr0, mkMul_zero_left, deriv, hn, Bool.false_eq_true,
        ↓reduceIte]
      change .zero = mkMul (derivACI a r) (normACI s)
      rw [hd, mkMul_zero_left]
    · by_cases hs0 : normACI s = .zero
      · have hds : derivACI a s = .zero := by rw [← ihs, hs0]; rfl
        simp only [derivACI, normACI, hs0, mkMul_zero_right, deriv]
        split
        · change .zero = mkAdd (mkMul (derivACI a r) (normACI s)) (derivACI a s)
          rw [hs0, hds, mkMul_zero_right]
          simp [mkAdd, flattenAdd]
        · change .zero = mkMul (derivACI a r) (normACI s)
          rw [hs0, mkMul_zero_right]
      · by_cases hr1 : normACI r = .one
        · have hn : nullable r = true := by rw [← hnull, hr1]; rfl
          have hd : derivACI a r = .zero := by rw [← ihr, hr1]; rfl
          simp only [derivACI, normACI, hr1, mkMul_one_left, deriv, hn, ↓reduceIte]
          change derivACI a (normACI s) =
            mkAdd (mkMul (derivACI a r) (normACI s)) (derivACI a s)
          rw [ihs, hd, mkMul_zero_left]
          exact (mkAdd_zero_left (deriv a s)).symm
        · by_cases hs1 : normACI s = .one
          · have hds : derivACI a s = .zero := by rw [← ihs, hs1]; rfl
            simp only [derivACI, normACI, hs1, mkMul_one_right, deriv]
            split
            · change derivACI a (normACI r) =
                mkAdd (mkMul (derivACI a r) (normACI s)) (derivACI a s)
              rw [ihr, hs1, hds, mkMul_one_right]
              exact (mkAdd_zero_right (deriv a r)).symm
            · change derivACI a (normACI r) = mkMul (derivACI a r) (normACI s)
              rw [ihr, hs1, mkMul_one_right]
          · simp only [derivACI, normACI, mkMul_eq_mul hr0 hr1 hs0 hs1, deriv, hnull]
            split
            · simp only [normACI, normACI_idem]
              change mkAdd (mkMul (derivACI a (normACI r)) (normACI s)) (derivACI a (normACI s)) =
                mkAdd (mkMul (derivACI a r) (normACI s)) (derivACI a s)
              rw [ihr, ihs]
            · simp only [normACI, normACI_idem]
              change mkMul (derivACI a (normACI r)) (normACI s) =
                mkMul (derivACI a r) (normACI s)
              rw [ihr]
  | add r s ihr ihs =>
    unfold derivACI
    rw [← rebuildAdd_flattenAdd_normACI (deriv a (normACI (.add r s))),
      ← rebuildAdd_flattenAdd_normACI (deriv a (.add r s))]
    congr 1
    change flattenAdd (derivACI a (normACI (.add r s))) = flattenAdd (derivACI a (.add r s))
    rw [normACI, mkAdd, flattenAdd_derivACI_rebuildAdd, Finset.union_biUnion]
    rw [← flattenAdd_derivACI_rebuildAdd, ← flattenAdd_derivACI_rebuildAdd]
    rw [rebuildAdd_flattenAdd_normACI, rebuildAdd_flattenAdd_normACI]
    rw [ihr, ihs]
    simp only [derivACI, deriv, flattenAdd_normACI_add]

/-- Congruence of `normACI ∘ derivWord u` with respect to `normACI`. -/
private theorem normACI_derivWord_congr {α : Type} [LinearOrder α]
    (u : List α) {x y : ExtRegex α} (hxy : normACI x = normACI y) :
    normACI (derivWord u x) = normACI (derivWord u y) := by
  induction u generalizing x y with
  | nil => exact hxy
  | cons c u ih =>
    apply ih
    change derivACI c x = derivACI c y
    rw [← derivACI_normACI c x, ← derivACI_normACI c y, hxy]

/-- `derivWordACI w r` equals `normACI (derivWord w r)` for every word `w`. -/
theorem derivWordACI_eq_normACI_derivWord {α : Type} [LinearOrder α]
    (w : List α) (r : ExtRegex α) :
    derivWordACI w r = normACI (derivWord w r) := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    simp only [derivWordACI, derivWord]
    rw [ih (derivACI a r)]
    exact normACI_derivWord_congr w (normACI_idem _)

/-- `derivWordACI` outputs an ACI-normalized expression. -/
theorem normACI_derivWordACI {α : Type} [LinearOrder α] (w : List α) (r : ExtRegex α) :
    normACI (derivWordACI w r) = derivWordACI w r := by
  rw [derivWordACI_eq_normACI_derivWord, normACI_idem]

/-- `derivWordACI` composes cleanly across word concatenation. -/
theorem derivWordACI_append {α : Type} [LinearOrder α] (u v : List α) (r : ExtRegex α) :
    derivWordACI (u ++ v) r = derivWordACI v (derivWordACI u r) := by
  rw [derivWordACI_eq_normACI_derivWord, derivWordACI_eq_normACI_derivWord,
    derivWordACI_eq_normACI_derivWord, derivWord_append]
  exact (normACI_derivWord_congr v (normACI_idem _)).symm

/-- Single-symbol ACI derivative preserves exact derivative semantics. -/
theorem derivACI_lang {α : Type} [LinearOrder α] (a : α) (r : ExtRegex α) (w : List α) :
    w ∈ (derivACI a r).lang ↔ (a :: w) ∈ r.lang := by
  rw [derivACI, lang_normACI, brzoz64_deriv_sound]

/-- Word ACI derivative preserves exact word-derivative semantics. -/
theorem derivWordACI_lang {α : Type} [LinearOrder α] (u : List α) (r : ExtRegex α) (w : List α) :
    w ∈ (derivWordACI u r).lang ↔ (u ++ w) ∈ r.lang := by
  rw [derivWordACI_eq_normACI_derivWord, lang_normACI, brzoz64_derivWord_sound]

/-- Matching via ACI-normalized word derivatives agrees with `matchesRegex`. -/
theorem nullable_derivWordACI_iff {α : Type} [LinearOrder α] (r : ExtRegex α) (w : List α) :
    nullable (derivWordACI w r) = true ↔ w ∈ r.lang := by
  rw [nullable_iff, derivWordACI_lang, List.append_nil]

/-- Helper: flattening `derivACI a t` equals unioning `flattenAdd (derivACI a x)` over
`x ∈ flattenAdd t`. -/
private theorem biUnion_flattenAdd_derivACI {α : Type} [LinearOrder α] (a : α) (t : ExtRegex α) :
    (flattenAdd t).biUnion (fun x => flattenAdd (derivACI a x)) = flattenAdd (derivACI a t) := by
  induction t with
  | zero => simp [flattenAdd, derivACI, deriv, normACI]
  | add u v ihu ihv =>
    rw [flattenAdd, Finset.union_biUnion, ihu, ihv]
    simp only [derivACI, deriv, flattenAdd_normACI_add]
  | _ => simp [flattenAdd]

/-- `derivACI a` distributes over `mkAdd`. -/
theorem derivACI_mkAdd {α : Type} [LinearOrder α] (a : α) (r s : ExtRegex α) :
    derivACI a (mkAdd r s) = mkAdd (derivACI a r) (derivACI a s) := by
  unfold derivACI
  rw [← rebuildAdd_flattenAdd_normACI (deriv a (mkAdd r s))]
  change rebuildAdd (flattenAdd (derivACI a (mkAdd r s))) = _
  rw [mkAdd, flattenAdd_derivACI_rebuildAdd, Finset.union_biUnion,
    biUnion_flattenAdd_derivACI, biUnion_flattenAdd_derivACI]
  rfl

/-- `derivACI a` distributes over `aciSum S`. -/
theorem derivACI_aciSum {α : Type} [LinearOrder α] (a : α) (S : Finset (ExtRegex α)) :
    derivACI a (aciSum S) = aciSum (S.image (derivACI a)) := by
  unfold derivACI
  rw [← rebuildAdd_flattenAdd_normACI (deriv a (aciSum S))]
  change rebuildAdd (flattenAdd (derivACI a (aciSum S))) =
    rebuildAdd ((S.image (derivACI a)).biUnion flattenAdd)
  congr 1
  rw [aciSum, flattenAdd_derivACI_rebuildAdd, Finset.biUnion_biUnion]
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, hz⟩
    have hz' : z ∈ flattenAdd (derivACI a r) := by
      rw [← biUnion_flattenAdd_derivACI a r]
      exact Finset.mem_biUnion.mpr hz
    exact ⟨derivACI a r, ⟨r, hr, rfl⟩, hz'⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, hz⟩
    rw [← biUnion_flattenAdd_derivACI a r] at hz
    exact ⟨r, hr, Finset.mem_biUnion.mp hz⟩

end PNP.Brzoz64ExtendedRegexDerivCore
