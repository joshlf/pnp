/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen94MatrixKleeneCore
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Kozen (1994) Completeness Theorem for Kleene Algebras

This module formalizes Dexter Kozen's Completeness Theorem for Kleene algebras and the algebra
of regular events from *"A Completeness Theorem for Kleene Algebras and the Algebra of Regular
Events"*, *Information and Computation* 110(2):366–390 (May 1994),
`doi:10.1006/inco.1994.1037`.

## Architecture of the Proof

1. **Syntax, Deductive System & Free Kleene Algebra:**
   - Regular expressions `KARegExp α`, universal evaluation `evalKA`, language semantics `lang`,
     and Kozen's finite quasi-equational deductive system `KADeriv e₁ e₂`.
   - Soundness `kaDeriv_sound`, Lindenbaum–Tarski quotient `KAQuot α` carrying a `KleeneAlg`
     instance, and universal validity equivalence `kaDeriv_iff_forall_kleeneAlg`.
2. **Automata-as-Matrices in `KA`:**
   - `EpsNFASystem α`, `NFASystem α`, and `DFASystem α Q` with algebraic matrix-star values
     `uᵀ · M⋆ · v` over any Kleene algebra `K`.
   - Language semantics agreement `valDFA_langKA : (D.val LangKA.singleton).carrier = D.lang`.
3. **Kozen's Four-Step Completeness Proof:**
   - **Step 1 (`kozen94_expr_to_automaton_equiv`):** Structural block-matrix compilation of every
     `e : KARegExp α` to an `EpsNFASystem α` satisfying `sys.val σ = e.evalKA σ`.
   - **Step 2 (`kozen94_eps_elimination_equiv`):** Algebraic `ε`-elimination via matrix denesting
     and Boolean star homomorphic lifting `(E + A)⋆ = E⋆ (A E⋆)⋆`.
   - **Step 3 (`kozen94_determinization_bisim_equiv`):** Powerset determinization justified inside
     `KA` by the subset-membership bisimulation matrix `X_{S,q} = 1 ↔ q ∈ S` (`M_D X = X M`).
   - **Step 4 (`kozen94_minimization_bisim_equiv`):** Reachability restriction and Myhill–Nerode
     quotient homomorphism matrices `H₁, H₂` mapping two language-equivalent DFAs onto their
     common minimal DFA `D_min`, yielding `D₁.val σ = D_min.val σ = D₂.val σ`.
4. **Flagship Theorems, Computable Decider & Sharpness:**
   - `kozen94_completeness_theorem`: `KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang` for arbitrary (possibly
     infinite) alphabets `α`.
   - `decideKAEquiv` & `decideKAEquiv_iff`: computable BFS bisimulation decider over bitmask
     powerset states verified equivalent to `KADeriv`.
   - `FourChainConway`: 4-element countermodel satisfying all standard equational star identities
     (unfold, idempotence, denesting, sliding, monotonicity) while refuting Kozen's quasi-equational
     induction axioms `star_ind_left` and `star_ind_right` (Redko 1964 / Conway 1971 sharpness).
   - Kernel-verified concrete `KADeriv` and `decideKAEquiv` witnesses.
-/

namespace PNP.Kozen94CompletenessTheorem

open PNP.Kozen94KleeneAlgebraCore
open PNP.Kozen94MatrixKleeneCore

universe u v

/-! ## Section 1: Regular Expressions, Deductive System `KADeriv`, and Free Kleene Algebra -/

/-- Free Kleene algebra regular expression syntax over an alphabet `α`. -/
inductive KARegExp (α : Type u) : Type u where
  -- Empty language / additive zero `0`.
  | zero : KARegExp α
  -- Empty word / multiplicative unit `1`.
  | one : KARegExp α
  -- Atomic symbol `a ∈ α`.
  | sym : α → KARegExp α
  -- Union / additive sum `e₁ + e₂`.
  | add : KARegExp α → KARegExp α → KARegExp α
  -- Concatenation / product `e₁ · e₂`.
  | mul : KARegExp α → KARegExp α → KARegExp α
  -- Kleene star `e⋆`.
  | star : KARegExp α → KARegExp α
  deriving DecidableEq, Repr

namespace KARegExp

/-- Universal interpretation of a regular expression in any Kleene algebra `K`. -/
def evalKA {α : Type u} {K : Type v} [Semiring K] [KleeneAlg K] (σ : α → K) :
    KARegExp α → K
  | zero => 0
  | one => 1
  | sym a => σ a
  | add e₁ e₂ => evalKA σ e₁ + evalKA σ e₂
  | mul e₁ e₂ => evalKA σ e₁ * evalKA σ e₂
  | star e => (evalKA σ e)⋆

/-- Standard formal language semantics `L(e) ⊆ List α` of a regular expression `e`. -/
def lang {α : Type u} (e : KARegExp α) : Set (List α) :=
  (e.evalKA LangKA.singleton).carrier

/-- Simplification of `lang` on `zero`. -/
@[simp] theorem lang_zero {α : Type u} : (KARegExp.zero : KARegExp α).lang = ∅ := rfl

/-- Simplification of `lang` on `one`. -/
@[simp] theorem lang_one {α : Type u} : (KARegExp.one : KARegExp α).lang = {[]} := rfl

/-- Simplification of `lang` on `sym a`. -/
@[simp] theorem lang_sym {α : Type u} (a : α) : (KARegExp.sym a).lang = {[a]} := rfl

/-- Simplification of `lang` on `add`. -/
@[simp] theorem lang_add {α : Type u} (e₁ e₂ : KARegExp α) :
    (KARegExp.add e₁ e₂).lang = e₁.lang ∪ e₂.lang := rfl

/-- Simplification of `lang` on `mul`. -/
@[simp] theorem lang_mul {α : Type u} (e₁ e₂ : KARegExp α) :
    (KARegExp.mul e₁ e₂).lang = LangKA.mulCarrier e₁.lang e₂.lang := rfl

/-- Simplification of `lang` on `star`. -/
@[simp] theorem lang_star {α : Type u} (e : KARegExp α) :
    (KARegExp.star e).lang = LangKA.starCarrier e.lang := rfl

/-- Functorial renaming of symbols in a regular expression. -/
def map {α : Type u} {β : Type v} (f : α → β) : KARegExp α → KARegExp β
  | zero => zero
  | one => one
  | sym a => sym (f a)
  | add e₁ e₂ => add (e₁.map f) (e₂.map f)
  | mul e₁ e₂ => mul (e₁.map f) (e₂.map f)
  | star e => star (e.map f)

/-- Evaluating a mapped expression composes the assignment with `f`. -/
theorem evalKA_map {α : Type u} {β : Type v} {K : Type*} [Semiring K] [KleeneAlg K]
    (f : α → β) (σ : β → K) (e : KARegExp α) :
    (e.map f).evalKA σ = e.evalKA (σ ∘ f) := by
  induction e with
  | zero => rfl
  | one => rfl
  | sym a => rfl
  | add e₁ e₂ ih₁ ih₂ => simp only [map, evalKA, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp only [map, evalKA, ih₁, ih₂]
  | star e ih => simp only [map, evalKA, ih]

/-- Language of a mapped expression is the pointwise image under `List.map f`. -/
theorem lang_map {α : Type u} {β : Type v} (f : α → β) (e : KARegExp α) :
    (e.map f).lang = List.map f '' e.lang := by
  induction e with
  | zero => simp [map]
  | one => simp [map]
  | sym a => ext w; simp [map]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [map, lang_add, ih₁, ih₂, Set.image_union]
  | mul e₁ e₂ ih₁ ih₂ =>
    ext w
    simp only [map, lang_mul, LangKA.mulCarrier, Set.mem_ofPred_eq, Set.mem_image, ih₁, ih₂]
    constructor
    · rintro ⟨u, ⟨u', hu', rfl⟩, v, ⟨v', hv', rfl⟩, rfl⟩
      exact ⟨u' ++ v', ⟨u', hu', v', hv', rfl⟩, List.map_append⟩
    · rintro ⟨w', ⟨u', hu', v', hv', rfl⟩, rfl⟩
      exact ⟨u'.map f, ⟨u', hu', rfl⟩, v'.map f, ⟨v', hv', rfl⟩, List.map_append⟩
  | star e ih =>
    ext w
    simp only [map, lang_star, LangKA.starCarrier, Set.mem_ofPred_eq, Set.mem_image, ih]
    constructor
    · rintro ⟨ws, hws, rfl⟩
      have hLift : ∃ ws' : List (List α), (∀ u' ∈ ws', u' ∈ e.lang) ∧
          ws = ws'.map (List.map f) := by
        induction ws with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons u us ihws =>
          rcases hws u (by simp) with ⟨u', hu', rfl⟩
          rcases ihws (fun z hz => hws z (by simp [hz])) with ⟨us', hus', rfl⟩
          refine ⟨u' :: us', ?_, rfl⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hu'
          · exact hus' z hz'
      rcases hLift with ⟨ws', hws', rfl⟩
      refine ⟨ws'.flatten, ⟨ws', hws', rfl⟩, ?_⟩
      simp [List.map_flatten]
    · rintro ⟨w', ⟨ws', hws', rfl⟩, rfl⟩
      refine ⟨ws'.map (List.map f), ?_, ?_⟩
      · intro u hu
        rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
        exact ⟨u', hws' u' hu', rfl⟩
      · simp [List.map_flatten]

/-- List of all alphabet symbols syntactically occurring in `e`. -/
def symList {α : Type u} : KARegExp α → List α
  | zero => []
  | one => []
  | sym a => [a]
  | add e₁ e₂ => e₁.symList ++ e₂.symList
  | mul e₁ e₂ => e₁.symList ++ e₂.symList
  | star e => e.symList

/-- Every symbol appearing in a word of `e.lang` occurs in `e.symList`. -/
theorem mem_symList_of_mem_lang {α : Type u} {e : KARegExp α} {w : List α}
    (hw : w ∈ e.lang) : ∀ a ∈ w, a ∈ e.symList := by
  induction e generalizing w with
  | zero => cases hw
  | one =>
    rcases Set.mem_singleton_iff.mp hw with rfl
    intro a ha; cases ha
  | sym b =>
    rcases Set.mem_singleton_iff.mp hw with rfl
    intro a ha
    simpa [symList] using ha
  | add e₁ e₂ ih₁ ih₂ =>
    rcases hw with hw₁ | hw₂
    · intro a ha; exact List.mem_append_left _ (ih₁ hw₁ a ha)
    · intro a ha; exact List.mem_append_right _ (ih₂ hw₂ a ha)
  | mul e₁ e₂ ih₁ ih₂ =>
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    intro a ha
    rcases List.mem_append.mp ha with hau | hav
    · exact List.mem_append_left _ (ih₁ hu a hau)
    · exact List.mem_append_right _ (ih₂ hv a hav)
  | star e ih =>
    rcases hw with ⟨ws, hws, rfl⟩
    intro a ha
    rcases List.mem_flatten.mp ha with ⟨u, hu, hau⟩
    exact ih (hws u hu) a hau

/-- Restrict a regular expression `e` to a subtype alphabet `{a // a ∈ S}` covering `e.symList`. -/
def restrictTo {α : Type u} (S : List α) :
    (e : KARegExp α) → (∀ a ∈ e.symList, a ∈ S) → KARegExp {a : α // a ∈ S}
  | zero, _ => zero
  | one, _ => one
  | sym a, h => sym ⟨a, h a (by simp [symList])⟩
  | add e₁ e₂, h =>
    add (restrictTo S e₁ (fun a ha => h a (List.mem_append_left _ ha)))
      (restrictTo S e₂ (fun a ha => h a (List.mem_append_right _ ha)))
  | mul e₁ e₂, h =>
    mul (restrictTo S e₁ (fun a ha => h a (List.mem_append_left _ ha)))
      (restrictTo S e₂ (fun a ha => h a (List.mem_append_right _ ha)))
  | star e, h => star (restrictTo S e h)

/-- Mapping `restrictTo S e h` back along `Subtype.val` recovers `e` identically. -/
theorem map_val_restrictTo {α : Type u} (S : List α) (e : KARegExp α)
    (h : ∀ a ∈ e.symList, a ∈ S) :
    (e.restrictTo S h).map Subtype.val = e := by
  induction e with
  | zero => rfl
  | one => rfl
  | sym a => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [restrictTo, map]
    rw [ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [restrictTo, map]
    rw [ih₁, ih₂]
  | star e ih =>
    simp only [restrictTo, map]
    rw [ih h]

end KARegExp

/-- Kozen's (1994) finite quasi-equational deductive system `KA ⊢ e₁ = e₂` over `KARegExp α`. -/
inductive KADeriv {α : Type u} : KARegExp α → KARegExp α → Prop where
  -- Reflexivity.
  | refl (e : KARegExp α) : KADeriv e e
  -- Symmetry.
  | symm {e₁ e₂ : KARegExp α} : KADeriv e₁ e₂ → KADeriv e₂ e₁
  -- Transitivity.
  | trans {e₁ e₂ e₃ : KARegExp α} : KADeriv e₁ e₂ → KADeriv e₂ e₃ → KADeriv e₁ e₃
  -- Congruence for addition.
  | add_congr {a₁ a₂ b₁ b₂ : KARegExp α} :
      KADeriv a₁ a₂ → KADeriv b₁ b₂ → KADeriv (.add a₁ b₁) (.add a₂ b₂)
  -- Congruence for multiplication.
  | mul_congr {a₁ a₂ b₁ b₂ : KARegExp α} :
      KADeriv a₁ a₂ → KADeriv b₁ b₂ → KADeriv (.mul a₁ b₁) (.mul a₂ b₂)
  -- Congruence for Kleene star.
  | star_congr {a₁ a₂ : KARegExp α} :
      KADeriv a₁ a₂ → KADeriv (.star a₁) (.star a₂)
  -- Additive associativity.
  | add_assoc (a b c : KARegExp α) : KADeriv (.add (.add a b) c) (.add a (.add b c))
  -- Additive commutativity.
  | add_comm (a b : KARegExp α) : KADeriv (.add a b) (.add b a)
  -- Additive right identity.
  | add_zero (a : KARegExp α) : KADeriv (.add a .zero) a
  -- Additive idempotence.
  | add_idem (a : KARegExp α) : KADeriv (.add a a) a
  -- Multiplicative associativity.
  | mul_assoc (a b c : KARegExp α) : KADeriv (.mul (.mul a b) c) (.mul a (.mul b c))
  -- Multiplicative left identity.
  | one_mul (a : KARegExp α) : KADeriv (.mul .one a) a
  -- Multiplicative right identity.
  | mul_one (a : KARegExp α) : KADeriv (.mul a .one) a
  -- Left additive-zero annihilation.
  | zero_mul (a : KARegExp α) : KADeriv (.mul .zero a) .zero
  -- Right additive-zero annihilation.
  | mul_zero (a : KARegExp α) : KADeriv (.mul a .zero) .zero
  -- Left distributivity.
  | left_distrib (a b c : KARegExp α) :
      KADeriv (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  -- Right distributivity.
  | right_distrib (a b c : KARegExp α) :
      KADeriv (.mul (.add a b) c) (.add (.mul a c) (.mul b c))
  -- Kozen's left star unfold axiom `1 + a · a⋆ ≤ a⋆`.
  | star_unfold_left (a : KARegExp α) :
      KADeriv (.add (.add .one (.mul a (.star a))) (.star a)) (.star a)
  -- Kozen's right star unfold axiom `1 + a⋆ · a ≤ a⋆`.
  | star_unfold_right (a : KARegExp α) :
      KADeriv (.add (.add .one (.mul (.star a) a)) (.star a)) (.star a)
  -- Kozen's left star induction quasi-equation `b + a · x ≤ x → a⋆ · b ≤ x`.
  | star_ind_left {a b x : KARegExp α} :
      KADeriv (.add (.add b (.mul a x)) x) x →
      KADeriv (.add (.mul (.star a) b) x) x
  -- Kozen's right star induction quasi-equation `b + x · a ≤ x → b · a⋆ ≤ x`.
  | star_ind_right {a b x : KARegExp α} :
      KADeriv (.add (.add b (.mul x a)) x) x →
      KADeriv (.add (.mul b (.star a)) x) x

/-- Soundness of `KADeriv`: every provable equation holds in every Kleene algebra `K`. -/
theorem kaDeriv_sound {α : Type u} {e₁ e₂ : KARegExp α} (h : KADeriv e₁ e₂) :
    ∀ (K : Type v) [Semiring K] [KleeneAlg K] (σ : α → K),
      e₁.evalKA σ = e₂.evalKA σ := by
  intro K _ _ σ
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => simp only [KARegExp.evalKA, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => simp only [KARegExp.evalKA, ih₁, ih₂]
  | star_congr _ ih => simp only [KARegExp.evalKA, ih]
  | add_assoc a b c => exact add_assoc _ _ _
  | add_comm a b => exact add_comm _ _
  | add_zero a => exact add_zero _
  | add_idem a => exact KleeneAlg.add_idem _
  | mul_assoc a b c => exact mul_assoc _ _ _
  | one_mul a => exact one_mul _
  | mul_one a => exact mul_one _
  | zero_mul a => exact zero_mul _
  | mul_zero a => exact mul_zero _
  | left_distrib a b c => exact mul_add _ _ _
  | right_distrib a b c => exact add_mul _ _ _
  | star_unfold_left a => exact KleeneAlg.star_unfold_left _
  | star_unfold_right a => exact KleeneAlg.star_unfold_right _
  | star_ind_left _ ih => exact KleeneAlg.star_ind_left _ _ _ ih
  | star_ind_right _ ih => exact KleeneAlg.star_ind_right _ _ _ ih

/-- Functoriality of `KADeriv` under symbol renaming `KARegExp.map f`. -/
theorem kaDeriv_map {α : Type u} {β : Type v} (f : α → β) {e₁ e₂ : KARegExp α}
    (h : KADeriv e₁ e₂) : KADeriv (e₁.map f) (e₂.map f) := by
  induction h with
  | refl e => exact KADeriv.refl _
  | symm _ ih => exact KADeriv.symm ih
  | trans _ _ ih₁ ih₂ => exact KADeriv.trans ih₁ ih₂
  | add_congr _ _ ih₁ ih₂ => exact KADeriv.add_congr ih₁ ih₂
  | mul_congr _ _ ih₁ ih₂ => exact KADeriv.mul_congr ih₁ ih₂
  | star_congr _ ih => exact KADeriv.star_congr ih
  | add_assoc _ _ _ => exact KADeriv.add_assoc _ _ _
  | add_comm _ _ => exact KADeriv.add_comm _ _
  | add_zero _ => exact KADeriv.add_zero _
  | add_idem _ => exact KADeriv.add_idem _
  | mul_assoc _ _ _ => exact KADeriv.mul_assoc _ _ _
  | one_mul _ => exact KADeriv.one_mul _
  | mul_one _ => exact KADeriv.mul_one _
  | zero_mul _ => exact KADeriv.zero_mul _
  | mul_zero _ => exact KADeriv.mul_zero _
  | left_distrib _ _ _ => exact KADeriv.left_distrib _ _ _
  | right_distrib _ _ _ => exact KADeriv.right_distrib _ _ _
  | star_unfold_left _ => exact KADeriv.star_unfold_left _
  | star_unfold_right _ => exact KADeriv.star_unfold_right _
  | star_ind_left _ ih => exact KADeriv.star_ind_left ih
  | star_ind_right _ ih => exact KADeriv.star_ind_right ih

/-- Setoid induced by Kozen's provable equivalence `KADeriv`. -/
def kaSetoid (α : Type u) : Setoid (KARegExp α) where
  r := KADeriv
  iseqv := ⟨KADeriv.refl, KADeriv.symm, KADeriv.trans⟩

/-- The Lindenbaum–Tarski free Kleene algebra over `α`: `KARegExp α / KADeriv`. -/
def KAQuot (α : Type u) : Type u :=
  Quotient (kaSetoid α)

namespace KAQuot

variable {α : Type u}

/-- Canonical quotient map `KARegExp α → KAQuot α`. -/
def mk (e : KARegExp α) : KAQuot α :=
  Quotient.mk (kaSetoid α) e

/-- Quotient equality coincides with `KADeriv`. -/
theorem mk_eq_iff {e₁ e₂ : KARegExp α} : mk e₁ = mk e₂ ↔ KADeriv e₁ e₂ :=
  Quotient.eq (r := kaSetoid α)

instance : Zero (KAQuot α) := ⟨mk .zero⟩
instance : One (KAQuot α) := ⟨mk .one⟩
instance : Add (KAQuot α) :=
  ⟨Quotient.lift₂ (fun a b => mk (.add a b)) fun _ _ _ _ h₁ h₂ =>
    mk_eq_iff.mpr (KADeriv.add_congr h₁ h₂)⟩
instance : Mul (KAQuot α) :=
  ⟨Quotient.lift₂ (fun a b => mk (.mul a b)) fun _ _ _ _ h₁ h₂ =>
    mk_eq_iff.mpr (KADeriv.mul_congr h₁ h₂)⟩

/-- Quotient Kleene star operation. -/
def qstar : KAQuot α → KAQuot α :=
  Quotient.lift (fun a => mk (.star a)) fun _ _ h => mk_eq_iff.mpr (KADeriv.star_congr h)

instance : Semiring (KAQuot α) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    mk_eq_iff.mpr (KADeriv.add_assoc x y z)
  zero_add a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.trans (KADeriv.add_comm .zero x) (KADeriv.add_zero x))
  add_zero a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.add_zero x)
  nsmul := nsmulRec
  add_comm a b := Quotient.inductionOn₂ a b fun x y =>
    mk_eq_iff.mpr (KADeriv.add_comm x y)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    mk_eq_iff.mpr (KADeriv.mul_assoc x y z)
  zero_mul a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.zero_mul x)
  mul_zero a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.mul_zero x)
  one_mul a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.one_mul x)
  mul_one a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.mul_one x)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    mk_eq_iff.mpr (KADeriv.left_distrib x y z)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    mk_eq_iff.mpr (KADeriv.right_distrib x y z)

instance : KleeneAlg (KAQuot α) where
  add_idem a := Quotient.inductionOn a fun x => mk_eq_iff.mpr (KADeriv.add_idem x)
  kstar := qstar
  star_unfold_left a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.star_unfold_left x)
  star_unfold_right a := Quotient.inductionOn a fun x =>
    mk_eq_iff.mpr (KADeriv.star_unfold_right x)
  star_ind_left a b x := Quotient.inductionOn₃ a b x fun _ _ _ h =>
    mk_eq_iff.mpr (KADeriv.star_ind_left (mk_eq_iff.mp h))
  star_ind_right a b x := Quotient.inductionOn₃ a b x fun _ _ _ h =>
    mk_eq_iff.mpr (KADeriv.star_ind_right (mk_eq_iff.mp h))

/-- Evaluating `e` in `KAQuot α` under `a ↦ mk (.sym a)` yields `mk e`. -/
theorem evalKA_mk (e : KARegExp α) :
    e.evalKA (fun a => mk (.sym a)) = mk e := by
  induction e with
  | zero => rfl
  | one => rfl
  | sym a => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    change e₁.evalKA _ + e₂.evalKA _ = mk (.add e₁ e₂)
    rw [ih₁, ih₂]; rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    change e₁.evalKA _ * e₂.evalKA _ = mk (.mul e₁ e₂)
    rw [ih₁, ih₂]; rfl
  | star e ih =>
    change (e.evalKA _)⋆ = mk (.star e)
    rw [ih]; rfl

end KAQuot

/-- Syntactic provability `KADeriv e₁ e₂` is equivalent to universal validity across all
Kleene algebras in the same universe. -/
theorem kaDeriv_iff_forall_kleeneAlg {α : Type u} (e₁ e₂ : KARegExp α) :
    KADeriv e₁ e₂ ↔
      ∀ (K : Type u) [Semiring K] [KleeneAlg K] (σ : α → K), e₁.evalKA σ = e₂.evalKA σ := by
  constructor
  · exact fun h K _ _ σ => kaDeriv_sound h K σ
  · intro h
    have hq := h (KAQuot α) (fun a => KAQuot.mk (.sym a))
    rw [KAQuot.evalKA_mk, KAQuot.evalKA_mk] at hq
    exact KAQuot.mk_eq_iff.mp hq

/-! ## Section 2: Automata-as-Matrices in `KA` -/

/-- Lift a Boolean vector `u : Q → Bool` into a vector `Q → K` via `false ↦ 0`, `true ↦ 1`. -/
def boolVec {Q : Type*} {K : Type u} [Semiring K] (u : Q → Bool) : Q → K :=
  fun i => boolToKA (u i)

/-- Lift a Boolean matrix `B : Q₁ → Q₂ → Bool` into `Matrix Q₁ Q₂ K`. -/
def boolMat {Q₁ Q₂ : Type*} {K : Type u} [Semiring K] (B : Q₁ → Q₂ → Bool) : Matrix Q₁ Q₂ K :=
  fun i j => boolToKA (B i j)

/-- Construct the Kleene-algebra transition matrix `∑ a, boolToKA (A a i j) * σ a`
from symbol-indexed Boolean adjacency matrices `A : α → Q → Q → Bool`. -/
def symMat {α Q : Type*} [Fintype α] {K : Type u} [Semiring K]
    (σ : α → K) (A : α → Q → Q → Bool) : Matrix Q Q K :=
  fun i j => ∑ a : α, boolToKA (A a i j) * σ a

/-- Finite automaton with `ε`-transitions represented as Boolean matrices `(u, E, A, v)`. -/
structure EpsNFASystem (α : Type u) where
  -- Number of states.
  n : ℕ
  -- Initial-state indicator vector.
  u : Fin n → Bool
  -- `ε`-transition adjacency matrix.
  E : Fin n → Fin n → Bool
  -- Symbol-transition adjacency matrices.
  A : α → Fin n → Fin n → Bool
  -- Accepting-state indicator vector.
  v : Fin n → Bool

/-- Combined transition matrix `boolMat E + symMat σ A` of an `EpsNFASystem`. -/
def EpsNFASystem.transMat {α : Type u} [Fintype α] {K : Type v} [Semiring K]
    (σ : α → K) (sys : EpsNFASystem α) : MatKA sys.n K :=
  boolMat sys.E + symMat σ sys.A

/-- Algebraic value `uᵀ · (E + A)⋆ · v` of an `EpsNFASystem` in any Kleene algebra `K`. -/
def EpsNFASystem.val {α : Type u} [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (sys : EpsNFASystem α) : K :=
  dotProduct (boolVec sys.u) (Matrix.mulVec (sys.transMat σ)⋆ (boolVec sys.v))

/-- Finite `ε`-free NFA represented as Boolean matrices `(u, A, v)`. -/
structure NFASystem (α : Type u) where
  -- Number of states.
  n : ℕ
  -- Initial-state indicator vector.
  u : Fin n → Bool
  -- Symbol-transition adjacency matrices.
  A : α → Fin n → Fin n → Bool
  -- Accepting-state indicator vector.
  v : Fin n → Bool

/-- Transition matrix `symMat σ A` of an `ε`-free `NFASystem`. -/
def NFASystem.transMat {α : Type u} [Fintype α] {K : Type v} [Semiring K]
    (σ : α → K) (nfa : NFASystem α) : MatKA nfa.n K :=
  symMat σ nfa.A

/-- Algebraic value `uᵀ · A⋆ · v` of an `NFASystem` in any Kleene algebra `K`. -/
def NFASystem.val {α : Type u} [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (nfa : NFASystem α) : K :=
  dotProduct (boolVec nfa.u) (Matrix.mulVec (nfa.transMat σ)⋆ (boolVec nfa.v))

/-- Deterministic finite automaton over alphabet `α` and state space `Q`. -/
structure DFASystem (α : Type u) (Q : Type v) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Accepting-state predicate.
  accept : Q → Bool

namespace DFASystem

/-- Iterate the DFA transition function along a word `w` starting from state `q`. -/
def evalFrom {α : Type u} {Q : Type v} (D : DFASystem α Q) : Q → List α → Q
  | q, [] => q
  | q, a :: ws => D.evalFrom (D.step q a) ws

/-- `evalFrom` distributes over list concatenation. -/
theorem evalFrom_append {α : Type u} {Q : Type v} (D : DFASystem α Q) (q : Q) (u v : List α) :
    D.evalFrom q (u ++ v) = D.evalFrom (D.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a us ih => exact ih (D.step q a)

/-- Boolean acceptance from a state `q` on word `w`. -/
def acceptsFrom {α : Type u} {Q : Type v} (D : DFASystem α Q) (q : Q) (w : List α) : Bool :=
  D.accept (D.evalFrom q w)

/-- Formal language accepted by `D`. -/
def lang {α : Type u} {Q : Type v} (D : DFASystem α Q) : Set (List α) :=
  {w | D.acceptsFrom D.start w = true}

/-- Initial indicator vector of `D`. -/
def initVec {α : Type u} {Q : Type v} [DecidableEq Q] (D : DFASystem α Q) : Q → Bool :=
  fun q => decide (q = D.start)

/-- Symbol-indexed Boolean adjacency matrix of `D`. -/
def stepAdj {α : Type u} {Q : Type v} [DecidableEq Q] (D : DFASystem α Q) : α → Q → Q → Bool :=
  fun a p q => decide (D.step p a = q)

/-- Transition matrix of `D` in any semiring `K`. -/
def transMat {α : Type u} {Q : Type v} [Fintype α] [DecidableEq Q]
    {K : Type*} [Semiring K] (σ : α → K) (D : DFASystem α Q) : Matrix Q Q K :=
  symMat σ D.stepAdj

/-- Algebraic matrix-star value `u_Dᵀ · M_D⋆ · v_D` of `D` in any Kleene algebra `K`. -/
noncomputable def val {α : Type u} {Q : Type v} [Fintype α] [Fintype Q] [DecidableEq Q]
    {K : Type*} [Semiring K] [KleeneAlg K] (σ : α → K) (D : DFASystem α Q) : K :=
  let _ : KleeneAlg (Matrix Q Q K) := matrixKleeneAlg Q
  dotProduct (boolVec D.initVec) (Matrix.mulVec (D.transMat σ)⋆ (boolVec D.accept))

/-- Entrywise language characterization of `(D.transMat LangKA.singleton)⋆`:
a word `w` lies in entry `(p, q)` iff `D.evalFrom p w = q`. -/
theorem transMat_star_langKA {α : Type u} {Q : Type v} [Fintype α] [Fintype Q] [DecidableEq Q]
    (D : DFASystem α Q) (p q : Q) (w : List α) :
    let _ : KleeneAlg (Matrix Q Q (LangKA α)) := matrixKleeneAlg Q
    w ∈ ((D.transMat LangKA.singleton)⋆ p q).carrier ↔ D.evalFrom p w = q := by
  classical
  let _ : KleeneAlg (Matrix Q Q (LangKA α)) := matrixKleeneAlg Q
  let M : Matrix Q Q (LangKA α) := D.transMat LangKA.singleton
  constructor
  · intro hw
    let T : Matrix Q Q (LangKA α) := fun r s => ⟨{u | D.evalFrom r u = s}⟩
    have hT : (1 : Matrix Q Q (LangKA α)) + M * T ≤ₖ T := by
      rw [mat_kleeneLE_iff]
      intro r s
      rw [Matrix.add_apply, LangKA.kleeneLE_iff_subset]
      rintro u (hu | hu)
      · by_cases hrs : r = s
        · subst hrs
          simp only [Matrix.one_apply_eq, LangKA.one_carrier, Set.mem_singleton_iff] at hu
          subst hu; rfl
        · simp only [Matrix.one_apply_ne hrs, LangKA.zero_carrier, Set.mem_empty_iff_false] at hu
      · rw [Matrix.mul_apply, LangKA.mem_finset_sum] at hu
        rcases hu with ⟨t, _, u₁, hu₁, u₂, hu₂, rfl⟩
        change u₁ ∈ (∑ a : α, boolToKA (decide (D.step r a = t)) * LangKA.singleton a).carrier at hu₁
        rw [LangKA.mem_finset_sum] at hu₁
        rcases hu₁ with ⟨a, _, x₁, hx₁, x₂, hx₂, rfl⟩
        rw [LangKA.mem_boolToKA] at hx₁
        rcases hx₁ with ⟨hstep, rfl⟩
        have hstep' : D.step r a = t := of_decide_eq_true hstep
        have hx₂' : x₂ = [a] := Set.mem_singleton_iff.mp hx₂
        subst hx₂'
        change D.evalFrom r (a :: u₂) = s
        simp only [evalFrom, hstep']
        exact hu₂
    have hstar : M⋆ ≤ₖ T := by
      simpa only [mul_one] using KleeneAlg.star_ind_left M 1 T hT
    have hle := LangKA.kleeneLE_iff_subset.mp (mat_kleeneLE_iff.mp hstar p q)
    exact hle hw
  · intro hev
    induction w generalizing p with
    | nil =>
      change p = q at hev
      subst hev
      have h1 : (1 : Matrix Q Q (LangKA α)) ≤ₖ M⋆ := one_kleeneLE_star M
      have hle := LangKA.kleeneLE_iff_subset.mp (mat_kleeneLE_iff.mp h1 p p)
      exact hle (by simp)
    | cons a ws ih =>
      have hws : ws ∈ (M⋆ (D.step p a) q).carrier := ih (D.step p a) hev
      have ha : [a] ∈ (M p (D.step p a)).carrier := by
        change [a] ∈ (∑ b : α, boolToKA (decide (D.step p b = D.step p a)) *
          LangKA.singleton b).carrier
        rw [LangKA.mem_finset_sum]
        refine ⟨a, Finset.mem_univ a, [], ?_, [a], rfl, rfl⟩
        simp
      have hmul : (M * M⋆) ≤ₖ M⋆ := mul_star_kleeneLE_star M
      have hle := LangKA.kleeneLE_iff_subset.mp (mat_kleeneLE_iff.mp hmul p q)
      apply hle
      rw [Matrix.mul_apply, LangKA.mem_finset_sum]
      exact ⟨D.step p a, Finset.mem_univ _, [a], ha, ws, hws, rfl⟩

/-- The algebraic matrix-star value of `D` in `LangKA α` coincides with `D.lang`. -/
theorem val_langKA {α : Type u} {Q : Type v} [Fintype α] [Fintype Q] [DecidableEq Q]
    (D : DFASystem α Q) :
    (D.val LangKA.singleton).carrier = D.lang := by
  let _ : KleeneAlg (Matrix Q Q (LangKA α)) := matrixKleeneAlg Q
  ext w
  change w ∈ (∑ p : Q, boolToKA (decide (p = D.start)) *
      (∑ q : Q, (D.transMat LangKA.singleton)⋆ p q * boolToKA (D.accept q))).carrier ↔
    D.accept (D.evalFrom D.start w) = true
  rw [LangKA.mem_finset_sum]
  constructor
  · rintro ⟨p, _, u₁, hu₁, u₂, hu₂, rfl⟩
    rw [LangKA.mem_boolToKA] at hu₁
    rcases hu₁ with ⟨hp, rfl⟩
    have hp' : p = D.start := of_decide_eq_true hp
    subst hp'
    rw [LangKA.mem_finset_sum] at hu₂
    rcases hu₂ with ⟨q, _, v₁, hv₁, v₂, hv₂, rfl⟩
    rw [LangKA.mem_boolToKA] at hv₂
    rcases hv₂ with ⟨hacc, rfl⟩
    have hev : D.evalFrom D.start v₁ = q := (D.transMat_star_langKA D.start q v₁).mp hv₁
    simpa [hev] using hacc
  · intro hacc
    refine ⟨D.start, Finset.mem_univ _, [], by simp, w, ?_, rfl⟩
    rw [LangKA.mem_finset_sum]
    refine ⟨D.evalFrom D.start w, Finset.mem_univ _, w,
      (D.transMat_star_langKA D.start _ w).mpr rfl, [], ?_, (List.append_nil w).symm⟩
    simp [hacc]

end DFASystem

/-! ## Section 3: Step 1 — Expression Compilation to `EpsNFASystem` inside `KA` -/

section Step1Compile

variable {α : Type u}

/-- Split `Fin (m + k)` into `Fin m ⊕ Fin k`. -/
def finAddEquiv (m k : ℕ) : Fin (m + k) ≃ Fin m ⊕ Fin k :=
  finSumFinEquiv.symm

/-- `EpsNFASystem` for `KARegExp.zero` (`0` states). -/
def compileZero : EpsNFASystem α where
  n := 0
  u := Fin.elim0
  E := fun i => Fin.elim0 i
  A := fun _ i => Fin.elim0 i
  v := Fin.elim0

/-- `EpsNFASystem` for `KARegExp.one` (`1` state, both start and accepting). -/
def compileOne : EpsNFASystem α where
  n := 1
  u := fun _ => true
  E := fun _ _ => false
  A := fun _ _ _ => false
  v := fun _ => true

/-- `EpsNFASystem` for `KARegExp.sym a` (`2` states: `0 --a--> 1`). -/
def compileSym [DecidableEq α] (a : α) : EpsNFASystem α where
  n := 2
  u := fun i => decide (i = 0)
  E := fun _ _ => false
  A := fun b i j => decide (b = a ∧ i = 0 ∧ j = 1)
  v := fun i => decide (i = 1)

/-- Block-diagonal union of two `EpsNFASystem`s for `KARegExp.add`. -/
def compileAdd (s₁ s₂ : EpsNFASystem α) : EpsNFASystem α where
  n := s₁.n + s₂.n
  u := fun i =>
    match finAddEquiv s₁.n s₂.n i with
    | Sum.inl i₁ => s₁.u i₁
    | Sum.inr i₂ => s₂.u i₂
  E := fun i j =>
    match finAddEquiv s₁.n s₂.n i, finAddEquiv s₁.n s₂.n j with
    | Sum.inl i₁, Sum.inl j₁ => s₁.E i₁ j₁
    | Sum.inr i₂, Sum.inr j₂ => s₂.E i₂ j₂
    | _, _ => false
  A := fun a i j =>
    match finAddEquiv s₁.n s₂.n i, finAddEquiv s₁.n s₂.n j with
    | Sum.inl i₁, Sum.inl j₁ => s₁.A a i₁ j₁
    | Sum.inr i₂, Sum.inr j₂ => s₂.A a i₂ j₂
    | _, _ => false
  v := fun i =>
    match finAddEquiv s₁.n s₂.n i with
    | Sum.inl i₁ => s₁.v i₁
    | Sum.inr i₂ => s₂.v i₂

/-- Upper-triangular sequential composition of two `EpsNFASystem`s for `KARegExp.mul`. -/
def compileMul (s₁ s₂ : EpsNFASystem α) : EpsNFASystem α where
  n := s₁.n + s₂.n
  u := fun i =>
    match finAddEquiv s₁.n s₂.n i with
    | Sum.inl i₁ => s₁.u i₁
    | Sum.inr _ => false
  E := fun i j =>
    match finAddEquiv s₁.n s₂.n i, finAddEquiv s₁.n s₂.n j with
    | Sum.inl i₁, Sum.inl j₁ => s₁.E i₁ j₁
    | Sum.inl i₁, Sum.inr j₂ => s₁.v i₁ && s₂.u j₂
    | Sum.inr i₂, Sum.inr j₂ => s₂.E i₂ j₂
    | Sum.inr _, Sum.inl _ => false
  A := fun a i j =>
    match finAddEquiv s₁.n s₂.n i, finAddEquiv s₁.n s₂.n j with
    | Sum.inl i₁, Sum.inl j₁ => s₁.A a i₁ j₁
    | Sum.inr i₂, Sum.inr j₂ => s₂.A a i₂ j₂
    | _, _ => false
  v := fun i =>
    match finAddEquiv s₁.n s₂.n i with
    | Sum.inl _ => false
    | Sum.inr i₂ => s₂.v i₂

/-- One-extra-state Kleene star construction for `KARegExp.star`. -/
def compileStar (s : EpsNFASystem α) : EpsNFASystem α where
  n := 1 + s.n
  u := fun i =>
    match finAddEquiv 1 s.n i with
    | Sum.inl _ => true
    | Sum.inr _ => false
  E := fun i j =>
    match finAddEquiv 1 s.n i, finAddEquiv 1 s.n j with
    | Sum.inl _, Sum.inl _ => false
    | Sum.inl _, Sum.inr j₂ => s.u j₂
    | Sum.inr i₂, Sum.inl _ => s.v i₂
    | Sum.inr i₂, Sum.inr j₂ => s.E i₂ j₂
  A := fun a i j =>
    match finAddEquiv 1 s.n i, finAddEquiv 1 s.n j with
    | Sum.inr i₂, Sum.inr j₂ => s.A a i₂ j₂
    | _, _ => false
  v := fun i =>
    match finAddEquiv 1 s.n i with
    | Sum.inl _ => true
    | Sum.inr _ => false

/-- Compile any regular expression `e : KARegExp α` into an `EpsNFASystem α`. -/
def compileExpr [DecidableEq α] : KARegExp α → EpsNFASystem α
  | .zero => compileZero
  | .one => compileOne
  | .sym a => compileSym a
  | .add e₁ e₂ => compileAdd (compileExpr e₁) (compileExpr e₂)
  | .mul e₁ e₂ => compileMul (compileExpr e₁) (compileExpr e₂)
  | .star e => compileStar (compileExpr e)

private theorem dotProduct_mulVec_reindex {Q₁ Q₂ : Type*} {K : Type v}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Semiring K]
    (e : Q₁ ≃ Q₂) (u v : Q₁ → K) (M : Matrix Q₁ Q₁ K) :
    dotProduct u (Matrix.mulVec M v) =
      dotProduct (u ∘ e.symm) (Matrix.mulVec (Matrix.reindex e e M) (v ∘ e.symm)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (Equiv.sum_comp e.symm fun j => M (e.symm i) j * v j).symm

private theorem compileZero_val [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K] (σ : α → K) :
    (compileZero (α := α)).val σ = 0 := by
  change dotProduct (boolVec (K := K) (compileZero (α := α)).u)
      (Matrix.mulVec ((compileZero (α := α)).transMat σ)⋆ (boolVec (compileZero (α := α)).v)) = 0
  change (∑ i : Fin 0, _) = 0
  simp

private theorem compileOne_val [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K] (σ : α → K) :
    (compileOne (α := α)).val σ = 1 := by
  have hM : (compileOne (α := α)).transMat σ = (0 : MatKA 1 K) := by
    ext i j
    change boolToKA false + (∑ _ : α, boolToKA false * σ _) = 0
    simp
  unfold EpsNFASystem.val
  rw [hM]
  change (∑ i : Fin 1, boolToKA true * ∑ j : Fin 1, ((0 : MatKA 1 K)⋆) i j * boolToKA true) = 1
  simp only [boolToKA_true, one_mul, mul_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  rw [matKA1_kstar_apply]
  exact star_zero

private theorem compileSym_val [Fintype α] [DecidableEq α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (a : α) :
    (compileSym a).val σ = σ a := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := finAddEquiv 1 1
  let _ : KleeneAlg (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) := block2x2_kleeneAlg
  let B : MatKA 1 K := Matrix.of fun _ _ => σ a
  have hre : Matrix.reindex e e ((compileSym a).transMat σ) =
      Matrix.fromBlocks (0 : MatKA 1 K) B 0 0 := by
    ext i j
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        have hi : i₁ = 0 := Subsingleton.elim _ _; subst hi
        have hj : j₁ = 0 := Subsingleton.elim _ _; subst hj
        change boolToKA false + (∑ b : α, boolToKA (decide (b = a ∧ (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1)) * σ b) = 0
        simp
      | inr j₂ =>
        have hi : i₁ = 0 := Subsingleton.elim _ _; subst hi
        have hj : j₂ = 0 := Subsingleton.elim _ _; subst hj
        change boolToKA false + (∑ b : α, boolToKA (decide (b = a ∧ (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1)) * σ b) = σ a
        simp only [boolToKA_false, zero_add, and_true]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ a) h
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        have hi : i₂ = 0 := Subsingleton.elim _ _; subst hi
        have hj : j₁ = 0 := Subsingleton.elim _ _; subst hj
        change boolToKA false + (∑ b : α, boolToKA (decide (b = a ∧ (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1)) * σ b) = 0
        simp
      | inr j₂ =>
        have hi : i₂ = 0 := Subsingleton.elim _ _; subst hi
        have hj : j₂ = 0 := Subsingleton.elim _ _; subst hj
        change boolToKA false + (∑ b : α, boolToKA (decide (b = a ∧ (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1)) * σ b) = 0
        simp
  let M : MatKA 2 K := (compileSym a).transMat σ
  have hre' : Matrix.reindex e e M =
      Matrix.fromBlocks (0 : MatKA 1 K) B 0 0 := hre
  change dotProduct (boolVec (K := K) (compileSym a).u : Fin 2 → K)
    (Matrix.mulVec (M⋆) (boolVec (compileSym a).v : Fin 2 → K)) = σ a
  rw [dotProduct_mulVec_reindex e, reindex_kstar, hre']
  have hstar : (Matrix.fromBlocks (0 : MatKA 1 K) B 0 0)⋆ =
      Matrix.fromBlocks (1 : MatKA 1 K) B 0 (1 : MatKA 1 K) := by
    change blockStar _ = _
    rw [blockStar_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [star_zero (K := MatKA 1 K)]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [hstar]
  have hu : (boolVec (K := K) (compileSym a).u : Fin 2 → K) ∘ e.symm =
      Sum.elim (fun _ => 1) (fun _ => 0) := by
    funext x; cases x with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim _ _; subst hi
      rfl
    | inr i =>
      have hi : i = 0 := Subsingleton.elim _ _; subst hi
      rfl
  have hv : (boolVec (K := K) (compileSym a).v : Fin 2 → K) ∘ e.symm =
      Sum.elim (fun _ => 0) (fun _ => 1) := by
    funext x; cases x with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim _ _; subst hi
      rfl
    | inr i =>
      have hi : i = 0 := Subsingleton.elim _ _; subst hi
      rfl
  rw [hu, hv]
  simp [B, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

private theorem compileAdd_val [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (s₁ s₂ : EpsNFASystem α) :
    (compileAdd s₁ s₂).val σ = s₁.val σ + s₂.val σ := by
  let e : Fin (s₁.n + s₂.n) ≃ Fin s₁.n ⊕ Fin s₂.n := finAddEquiv s₁.n s₂.n
  let _ : KleeneAlg (Matrix (Fin s₁.n ⊕ Fin s₂.n) (Fin s₁.n ⊕ Fin s₂.n) K) := block2x2_kleeneAlg
  have hre : Matrix.reindex e e ((compileAdd s₁ s₂).transMat σ) =
      Matrix.fromBlocks (s₁.transMat σ) 0 0 (s₂.transMat σ) := by
    ext i j
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        change boolToKA ((compileAdd s₁ s₂).E (e.symm (Sum.inl i₁)) (e.symm (Sum.inl j₁))) +
          symMat σ (compileAdd s₁ s₂).A (e.symm (Sum.inl i₁)) (e.symm (Sum.inl j₁)) =
          (s₁.transMat σ) i₁ j₁
        simp [EpsNFASystem.transMat, compileAdd, boolMat, symMat, e]
      | inr j₂ =>
        change boolToKA ((compileAdd s₁ s₂).E (e.symm (Sum.inl i₁)) (e.symm (Sum.inr j₂))) +
          symMat σ (compileAdd s₁ s₂).A (e.symm (Sum.inl i₁)) (e.symm (Sum.inr j₂)) = 0
        simp [compileAdd, symMat, e]
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        change boolToKA ((compileAdd s₁ s₂).E (e.symm (Sum.inr i₂)) (e.symm (Sum.inl j₁))) +
          symMat σ (compileAdd s₁ s₂).A (e.symm (Sum.inr i₂)) (e.symm (Sum.inl j₁)) = 0
        simp [compileAdd, symMat, e]
      | inr j₂ =>
        change boolToKA ((compileAdd s₁ s₂).E (e.symm (Sum.inr i₂)) (e.symm (Sum.inr j₂))) +
          symMat σ (compileAdd s₁ s₂).A (e.symm (Sum.inr i₂)) (e.symm (Sum.inr j₂)) =
          (s₂.transMat σ) i₂ j₂
        simp [EpsNFASystem.transMat, compileAdd, boolMat, symMat, e]
  let M : MatKA (s₁.n + s₂.n) K := (compileAdd s₁ s₂).transMat σ
  have hre' : Matrix.reindex e e M =
      Matrix.fromBlocks (s₁.transMat σ) 0 0 (s₂.transMat σ) := hre
  change dotProduct (boolVec (K := K) (compileAdd s₁ s₂).u : Fin (s₁.n + s₂.n) → K)
    (Matrix.mulVec (M⋆) (boolVec (compileAdd s₁ s₂).v : Fin (s₁.n + s₂.n) → K)) = _
  rw [dotProduct_mulVec_reindex e, reindex_kstar, hre']
  have hstar : (Matrix.fromBlocks (s₁.transMat σ) 0 0 (s₂.transMat σ))⋆ =
      Matrix.fromBlocks ((s₁.transMat σ)⋆) 0 0 ((s₂.transMat σ)⋆) := by
    change blockStar _ = _
    rw [blockStar_fromBlocks]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [hstar]
  have hu : (boolVec (K := K) (compileAdd s₁ s₂).u : Fin (s₁.n + s₂.n) → K) ∘ e.symm =
      Sum.elim (boolVec s₁.u) (boolVec s₂.u) := by
    funext x; cases x <;> simp [e, compileAdd, boolVec]
  have hv : (boolVec (K := K) (compileAdd s₁ s₂).v : Fin (s₁.n + s₂.n) → K) ∘ e.symm =
      Sum.elim (boolVec s₁.v) (boolVec s₂.v) := by
    funext x; cases x <;> simp [e, compileAdd, boolVec]
  rw [hu, hv]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, EpsNFASystem.val]

private theorem compileMul_val [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (s₁ s₂ : EpsNFASystem α) :
    (compileMul s₁ s₂).val σ = s₁.val σ * s₂.val σ := by
  let e : Fin (s₁.n + s₂.n) ≃ Fin s₁.n ⊕ Fin s₂.n := finAddEquiv s₁.n s₂.n
  let _ : KleeneAlg (Matrix (Fin s₁.n ⊕ Fin s₂.n) (Fin s₁.n ⊕ Fin s₂.n) K) := block2x2_kleeneAlg
  let B : Matrix (Fin s₁.n) (Fin s₂.n) K := fun i j => boolToKA (s₁.v i) * boolToKA (s₂.u j)
  have hre : Matrix.reindex e e ((compileMul s₁ s₂).transMat σ) =
      Matrix.fromBlocks (s₁.transMat σ) B 0 (s₂.transMat σ) := by
    ext i j
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        change boolToKA ((compileMul s₁ s₂).E (e.symm (Sum.inl i₁)) (e.symm (Sum.inl j₁))) +
          symMat σ (compileMul s₁ s₂).A (e.symm (Sum.inl i₁)) (e.symm (Sum.inl j₁)) =
          (s₁.transMat σ) i₁ j₁
        simp [EpsNFASystem.transMat, compileMul, boolMat, symMat, e]
      | inr j₂ =>
        change boolToKA ((compileMul s₁ s₂).E (e.symm (Sum.inl i₁)) (e.symm (Sum.inr j₂))) +
          symMat σ (compileMul s₁ s₂).A (e.symm (Sum.inl i₁)) (e.symm (Sum.inr j₂)) = B i₁ j₂
        simp [B, compileMul, symMat, e, boolToKA_and]
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        change boolToKA ((compileMul s₁ s₂).E (e.symm (Sum.inr i₂)) (e.symm (Sum.inl j₁))) +
          symMat σ (compileMul s₁ s₂).A (e.symm (Sum.inr i₂)) (e.symm (Sum.inl j₁)) = 0
        simp [compileMul, symMat, e]
      | inr j₂ =>
        change boolToKA ((compileMul s₁ s₂).E (e.symm (Sum.inr i₂)) (e.symm (Sum.inr j₂))) +
          symMat σ (compileMul s₁ s₂).A (e.symm (Sum.inr i₂)) (e.symm (Sum.inr j₂)) =
          (s₂.transMat σ) i₂ j₂
        simp [EpsNFASystem.transMat, compileMul, boolMat, symMat, e]
  let M : MatKA (s₁.n + s₂.n) K := (compileMul s₁ s₂).transMat σ
  have hre' : Matrix.reindex e e M =
      Matrix.fromBlocks (s₁.transMat σ) B 0 (s₂.transMat σ) := hre
  change dotProduct (boolVec (K := K) (compileMul s₁ s₂).u : Fin (s₁.n + s₂.n) → K)
    (Matrix.mulVec (M⋆) (boolVec (compileMul s₁ s₂).v : Fin (s₁.n + s₂.n) → K)) = _
  rw [dotProduct_mulVec_reindex e, reindex_kstar, hre']
  have hstar : (Matrix.fromBlocks (s₁.transMat σ) B 0 (s₂.transMat σ))⋆ =
      Matrix.fromBlocks ((s₁.transMat σ)⋆) ((s₁.transMat σ)⋆ * B * (s₂.transMat σ)⋆)
        0 ((s₂.transMat σ)⋆) := by
    change blockStar _ = _
    rw [blockStar_fromBlocks]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [hstar]
  have hu : (boolVec (K := K) (compileMul s₁ s₂).u : Fin (s₁.n + s₂.n) → K) ∘ e.symm =
      Sum.elim (boolVec s₁.u) (0 : Fin s₂.n → K) := by
    funext x; cases x <;> simp [e, compileMul, boolVec]
  have hv : (boolVec (K := K) (compileMul s₁ s₂).v : Fin (s₁.n + s₂.n) → K) ∘ e.symm =
      Sum.elim (0 : Fin s₁.n → K) (boolVec s₂.v) := by
    funext x; cases x <;> simp [e, compileMul, boolVec]
  rw [hu, hv]
  have hstep : dotProduct (Sum.elim (boolVec (K := K) s₁.u) (0 : Fin s₂.n → K))
      (Matrix.mulVec
        (Matrix.fromBlocks ((s₁.transMat σ)⋆) ((s₁.transMat σ)⋆ * B * (s₂.transMat σ)⋆)
          0 ((s₂.transMat σ)⋆))
        (Sum.elim (0 : Fin s₁.n → K) (boolVec (K := K) s₂.v))) =
      dotProduct (boolVec s₁.u)
        (Matrix.mulVec ((s₁.transMat σ)⋆ * B * (s₂.transMat σ)⋆) (boolVec s₂.v)) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rw [hstep, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hB : Matrix.mulVec B (Matrix.mulVec (s₂.transMat σ)⋆ (boolVec s₂.v)) =
      fun k₁ => boolToKA (s₁.v k₁) * s₂.val σ := by
    funext k₁
    simp only [Matrix.mulVec, dotProduct, B, EpsNFASystem.val, boolVec, Finset.mul_sum, mul_assoc]
  rw [hB]
  have hM1 : Matrix.mulVec (s₁.transMat σ)⋆ (fun k₁ => boolToKA (s₁.v k₁) * s₂.val σ) =
      fun i => Matrix.mulVec (s₁.transMat σ)⋆ (boolVec s₁.v) i * s₂.val σ := by
    funext i
    simp only [Matrix.mulVec, dotProduct, boolVec, Finset.sum_mul, mul_assoc]
  rw [hM1]
  simp only [dotProduct, EpsNFASystem.val, Finset.sum_mul, mul_assoc]

private theorem compileStar_val [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (s : EpsNFASystem α) :
    (compileStar s).val σ = (s.val σ)⋆ := by
  let e : Fin (1 + s.n) ≃ Fin 1 ⊕ Fin s.n := finAddEquiv 1 s.n
  let _ : KleeneAlg (Matrix (Fin 1 ⊕ Fin s.n) (Fin 1 ⊕ Fin s.n) K) := block2x2_kleeneAlg
  let B : Matrix (Fin 1) (Fin s.n) K := fun _ j => boolToKA (s.u j)
  let C : Matrix (Fin s.n) (Fin 1) K := fun i _ => boolToKA (s.v i)
  have hre : Matrix.reindex e e ((compileStar s).transMat σ) =
      Matrix.fromBlocks (0 : MatKA 1 K) B C (s.transMat σ) := by
    ext i j
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        change boolToKA ((compileStar s).E (e.symm (Sum.inl i₁)) (e.symm (Sum.inl j₁))) +
          symMat σ (compileStar s).A (e.symm (Sum.inl i₁)) (e.symm (Sum.inl j₁)) = 0
        simp [compileStar, symMat, e]
      | inr j₂ =>
        change boolToKA ((compileStar s).E (e.symm (Sum.inl i₁)) (e.symm (Sum.inr j₂))) +
          symMat σ (compileStar s).A (e.symm (Sum.inl i₁)) (e.symm (Sum.inr j₂)) = B i₁ j₂
        simp [B, compileStar, symMat, e]
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        change boolToKA ((compileStar s).E (e.symm (Sum.inr i₂)) (e.symm (Sum.inl j₁))) +
          symMat σ (compileStar s).A (e.symm (Sum.inr i₂)) (e.symm (Sum.inl j₁)) = C i₂ j₁
        simp [C, compileStar, symMat, e]
      | inr j₂ =>
        change boolToKA ((compileStar s).E (e.symm (Sum.inr i₂)) (e.symm (Sum.inr j₂))) +
          symMat σ (compileStar s).A (e.symm (Sum.inr i₂)) (e.symm (Sum.inr j₂)) =
          (s.transMat σ) i₂ j₂
        simp [EpsNFASystem.transMat, compileStar, boolMat, symMat, e]
  let M : MatKA (1 + s.n) K := (compileStar s).transMat σ
  have hre' : Matrix.reindex e e M =
      Matrix.fromBlocks (0 : MatKA 1 K) B C (s.transMat σ) := hre
  change dotProduct (boolVec (K := K) (compileStar s).u : Fin (1 + s.n) → K)
    (Matrix.mulVec (M⋆) (boolVec (compileStar s).v : Fin (1 + s.n) → K)) = _
  rw [dotProduct_mulVec_reindex e, reindex_kstar, hre']
  have hhu : (boolVec (K := K) (compileStar s).u : Fin (1 + s.n) → K) ∘ e.symm =
      Sum.elim (fun _ => 1) (0 : Fin s.n → K) := by
    funext x; cases x <;> simp [e, compileStar, boolVec]
  have hhv : (boolVec (K := K) (compileStar s).v : Fin (1 + s.n) → K) ∘ e.symm =
      Sum.elim (fun _ => 1) (0 : Fin s.n → K) := by
    funext x; cases x <;> simp [e, compileStar, boolVec]
  rw [hhu, hhv]
  change dotProduct (Sum.elim (fun _ => 1) 0)
    (Matrix.mulVec (blockStar (Matrix.fromBlocks (0 : MatKA 1 K) B C (s.transMat σ)))
      (Sum.elim (fun _ => 1) 0)) = _
  rw [blockStar_fromBlocks]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.fromBlocks_apply₁₁, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    one_mul, mul_one, zero_add]
  rw [matKA1_kstar_apply]
  congr 1
  change (B * (s.transMat σ)⋆ * C) 0 0 = s.val σ
  rw [Matrix.mul_apply]
  simp only [EpsNFASystem.val, dotProduct, Matrix.mulVec, boolVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [B, C, mul_assoc]

/-- **Kozen (1994) Step 1 (`kozen94_expr_to_automaton_equiv`):** Every regular expression
`e : KARegExp α` compiles constructively into an `EpsNFASystem α` whose algebraic matrix-star
value equals `e.evalKA σ` in every Kleene algebra `K`. -/
theorem kozen94_expr_to_automaton_equiv [Fintype α] [DecidableEq α]
    {K : Type v} [Semiring K] [KleeneAlg K] (σ : α → K) (e : KARegExp α) :
    (compileExpr e).val σ = e.evalKA σ := by
  induction e with
  | zero => exact compileZero_val σ
  | one => exact compileOne_val σ
  | sym a => exact compileSym_val σ a
  | add e₁ e₂ ih₁ ih₂ =>
    rw [compileExpr, compileAdd_val, ih₁, ih₂]; rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [compileExpr, compileMul_val, ih₁, ih₂]; rfl
  | star e ih =>
    rw [compileExpr, compileStar_val, ih]; rfl

end Step1Compile

/-! ## Section 4: Step 2 — Algebraic `ε`-Elimination inside `KA` -/

section Step2EpsElim

variable {α : Type u}

/-- One step of Boolean reflexive-transitive closure `R ↦ I ∨ E ∨ (E ∘ R)` over `Fin n`. -/
def epsStepBool {n : ℕ} (E R : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => decide (i = j) || E i j || decide (∃ k : Fin n, E i k = true ∧ R k j = true)

/-- Kernel-computable Boolean reflexive-transitive closure `E⋆` over `Fin n` computed by `n`
iterations of `epsStepBool` (zero `Finset` / `Quotient` reduction overhead). -/
def epsStarBool {n : ℕ} (E : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  Nat.iterate (epsStepBool E) n (fun i j => decide (i = j))

private theorem epsStepBool_iter_sound {n : ℕ} (E : Fin n → Fin n → Bool) :
    ∀ (t : ℕ) (i j : Fin n),
      Nat.iterate (epsStepBool E) t (fun a b => decide (a = b)) i j = true →
      Relation.ReflTransGen (fun a b => E a b = true) i j
  | 0, i, j, h => by
    have hij : i = j := of_decide_eq_true h
    subst hij; exact Relation.ReflTransGen.refl
  | t + 1, i, j, h => by
    rw [Function.iterate_succ_apply'] at h
    unfold epsStepBool at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | hij) | ⟨k, hik, hkj⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hij
    · exact Relation.ReflTransGen.head hik (epsStepBool_iter_sound E t k j hkj)

private theorem epsStepBool_iter_mono {n : ℕ} (E : Fin n → Fin n → Bool) :
    ∀ (t : ℕ) (i j : Fin n),
      Nat.iterate (epsStepBool E) t (fun a b => decide (a = b)) i j = true →
      Nat.iterate (epsStepBool E) (t + 1) (fun a b => decide (a = b)) i j = true
  | 0, i, j, h => by
    rw [Function.iterate_one]
    unfold epsStepBool
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (of_decide_eq_true h))
  | t + 1, i, j, h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    unfold epsStepBool at h ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with (h1 | h2) | ⟨k, hik, hkj⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨k, hik, epsStepBool_iter_mono E t k j hkj⟩

private theorem epsStepBool_iter_of_path {n : ℕ} (E : Fin n → Fin n → Bool) :
    ∀ (p : List (Fin n)) (i j : Fin n),
      (∀ (idx : ℕ) (hidx : idx + 1 < (i :: p).length),
        E ((i :: p)[idx]) ((i :: p)[idx + 1]) = true) →
      (i :: p).getLast (List.cons_ne_nil i p) = j →
      Nat.iterate (epsStepBool E) p.length (fun a b => decide (a = b)) i j = true
  | [], i, j, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    simp
  | k :: ps, i, j, hedge, hlast => by
    simp only [List.length_cons]
    rw [Function.iterate_succ_apply']
    unfold epsStepBool
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    right
    refine ⟨k, hedge 0 (by simp), ?_⟩
    apply epsStepBool_iter_of_path E ps k j
    · intro idx hidx
      exact hedge (idx + 1) (by simpa using hidx)
    · simpa using hlast

private theorem exists_short_path_of_reflTransGen {n : ℕ} (E : Fin n → Fin n → Bool)
    {i j : Fin n} (h : Relation.ReflTransGen (fun a b => E a b = true) i j) :
    ∃ p : List (Fin n),
      p.length ≤ n ∧
      (∀ (idx : ℕ) (hidx : idx + 1 < (i :: p).length),
        E ((i :: p)[idx]) ((i :: p)[idx + 1]) = true) ∧
      (i :: p).getLast (List.cons_ne_nil i p) = j := by
  have hEx : ∃ k : ℕ, ∃ p : List (Fin n), p.length = k ∧
      (∀ (idx : ℕ) (hidx : idx + 1 < (i :: p).length),
        E ((i :: p)[idx]) ((i :: p)[idx + 1]) = true) ∧
      (i :: p).getLast (List.cons_ne_nil i p) = j := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨0, [], rfl, fun idx hidx => by simp at hidx, rfl⟩
    | @head a b hab _ ih =>
      rcases ih with ⟨k, p, hlen, hedge, hlast⟩
      refine ⟨k + 1, b :: p, by simp [hlen], ?_, by simpa using hlast⟩
      intro idx hidx
      cases idx with
      | zero => exact hab
      | succ m => exact hedge m (by simpa using hidx)
  classical
  let kmin := Nat.find hEx
  rcases Nat.find_spec hEx with ⟨p, hlen, hedge, hlast⟩
  refine ⟨p, ?_, hedge, hlast⟩
  by_contra hgt
  have hgt' : n < p.length := by omega
  have hnot_nodup : ¬ (i :: p).Nodup := by
    intro hnd
    have hcard := hnd.length_le_card
    simp only [List.length_cons, Fintype.card_fin] at hcard
    omega
  rw [List.nodup_iff_injective_get] at hnot_nodup
  unfold Function.Injective at hnot_nodup
  push Not at hnot_nodup
  rcases hnot_nodup with ⟨a, b, hab_eq, hab_ne⟩
  have hlt_or : a.val < b.val ∨ b.val < a.val := by
    have : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
    omega
  -- Symmetric swap so `u < v`
  have hdup : ∃ u v : Fin (i :: p).length, u.val < v.val ∧ (i :: p)[u.val] = (i :: p)[v.val] := by
    rcases hlt_or with hlt | hlt
    · exact ⟨a, b, hlt, by simpa using hab_eq⟩
    · exact ⟨b, a, hlt, by simpa using hab_eq.symm⟩
  rcases hdup with ⟨u, v, huv, heq⟩
  let qFull : List (Fin n) := (i :: p).take u.val ++ (i :: p).drop v.val
  have hqFull_ne : qFull ≠ [] := by
    intro hnil
    have hlen0 : qFull.length = 0 := by simp [hnil]
    simp only [qFull, List.length_append, List.length_take, List.length_drop] at hlen0
    have hv := v.isLt
    omega
  have hqFull_head : qFull.head hqFull_ne = i := by
    cases hu : u.val with
    | zero =>
      simp only [qFull, hu, List.take_zero, List.nil_append]
      have h0 : (i :: p)[0] = (i :: p)[v.val] := by simpa [hu] using heq
      rw [List.head_eq_getElem_zero]
      simpa using h0.symm
    | succ m =>
      simp only [qFull, hu, List.take_succ_cons, List.cons_append, List.head_cons]
  let p' : List (Fin n) := qFull.tail
  have hcons : i :: p' = qFull := by
    rw [← hqFull_head]
    exact List.cons_head_tail hqFull_ne
  have hp'_len : p'.length < kmin := by
    have h1 : (i :: p').length = qFull.length := congrArg List.length hcons
    simp only [List.length_cons, qFull, List.length_append, List.length_take,
      List.length_drop] at h1
    have hu := u.isLt
    have hv := v.isLt
    simp only [List.length_cons] at hu hv
    omega
  have hp'_last : (i :: p').getLast (List.cons_ne_nil i p') = j := by
    have hdrop_ne : (i :: p).drop v.val ≠ [] := by
      intro hd
      have hlen0 : ((i :: p).drop v.val).length = 0 := by simp [hd]
      rw [List.length_drop] at hlen0
      have hv := v.isLt
      omega
    have hl1 : qFull.getLast hqFull_ne = ((i :: p).drop v.val).getLast hdrop_ne :=
      List.getLast_append_of_ne_nil _ hdrop_ne
    have hl2 : ((i :: p).drop v.val).getLast hdrop_ne = (i :: p).getLast (List.cons_ne_nil i p) :=
      List.getLast_drop hdrop_ne
    calc
      (i :: p').getLast (List.cons_ne_nil i p') = qFull.getLast hqFull_ne := by
        simp only [hcons]
      _ = (i :: p).getLast (List.cons_ne_nil i p) := hl1.trans hl2
      _ = j := hlast
  have hp'_edge : ∀ (idx : ℕ) (hidx : idx + 1 < (i :: p').length),
      E ((i :: p')[idx]) ((i :: p')[idx + 1]) = true := by
    intro idx hidx
    have hidx' : idx + 1 < qFull.length := by rwa [← hcons]
    have htake_len : ((i :: p).take u.val).length = u.val := by
      rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt u.isLt)
    have hget : ∀ (m : ℕ) (hm : m < qFull.length),
        (i :: p')[m]'(by rwa [hcons]) = qFull[m]'hm := by
      intro m hm
      simp only [hcons]
    rw [hget idx (Nat.lt_of_succ_lt hidx'), hget (idx + 1) hidx']
    by_cases h1 : idx + 1 < u.val
    · have h0 : idx < u.val := Nat.lt_of_succ_lt h1
      simp only [qFull, List.getElem_append_left (by omega : idx < ((i :: p).take u.val).length),
        List.getElem_append_left (by omega : idx + 1 < ((i :: p).take u.val).length),
        List.getElem_take]
      exact hedge idx (Nat.lt_trans h1 u.isLt)
    · by_cases h2 : idx < u.val
      · have heq_idx : idx + 1 = u.val := by omega
        simp only [qFull, List.getElem_append_left (by omega : idx < ((i :: p).take u.val).length),
          List.getElem_append_right (by omega : ((i :: p).take u.val).length ≤ idx + 1),
          List.getElem_take, List.getElem_drop, htake_len]
        have hsub : idx + 1 - u.val = 0 := by omega
        have hdrop0 : (i :: p)[v.val + (idx + 1 - u.val)] = (i :: p)[u.val] := by
          simp [hsub, heq]
        rw [hdrop0]
        have heq' : (i :: p)[u.val] = (i :: p)[idx + 1] := by congr 1; omega
        rw [heq']
        exact hedge idx (by omega)
      · simp only [qFull,
          List.getElem_append_right (by omega : ((i :: p).take u.val).length ≤ idx),
          List.getElem_append_right (by omega : ((i :: p).take u.val).length ≤ idx + 1),
          List.getElem_drop, htake_len]
        have hadd : v.val + (idx + 1 - u.val) = (v.val + (idx - u.val)) + 1 := by omega
        have hlt_v : (v.val + (idx - u.val)) + 1 < (i :: p).length := by
          simp only [qFull, List.length_append, htake_len, List.length_drop] at hidx'
          omega
        simpa [hadd] using hedge (v.val + (idx - u.val)) hlt_v
  exact Nat.find_min hEx hp'_len ⟨p', rfl, hp'_edge, hp'_last⟩

private theorem epsStarBool_iff_reflTransGen {n : ℕ} (E : Fin n → Fin n → Bool) (i j : Fin n) :
    epsStarBool E i j = true ↔ Relation.ReflTransGen (fun a b => E a b = true) i j := by
  constructor
  · exact epsStepBool_iter_sound E n i j
  · intro h
    rcases exists_short_path_of_reflTransGen E h with ⟨p, hlen, hedge, hlast⟩
    have hiter := epsStepBool_iter_of_path E p i j hedge hlast
    have hmono : ∀ (a b : ℕ), a ≤ b →
        Nat.iterate (epsStepBool E) a (fun x y => decide (x = y)) i j = true →
        Nat.iterate (epsStepBool E) b (fun x y => decide (x = y)) i j = true := by
      intro a b hab
      induction hab with
      | refl => exact id
      | @step m _ ih => exact fun hx => epsStepBool_iter_mono E m i j (ih hx)
    exact hmono p.length n hlen hiter

private theorem boolMat_epsStarBool_eq_star {n : ℕ} (E : Fin n → Fin n → Bool) :
    (Matrix.of fun i j => (⟨epsStarBool E i j⟩ : BoolKA)) =
      (Matrix.of fun i j => (⟨E i j⟩ : BoolKA))⋆ := by
  let M : MatKA n BoolKA := Matrix.of fun i j => ⟨E i j⟩
  let S : MatKA n BoolKA := Matrix.of fun i j => ⟨epsStarBool E i j⟩
  refine @star_unique (MatKA n BoolKA) _ (instKleeneAlgMatKA n) M S ?_ ?_
  · rw [mat_kleeneLE_iff]
    intro i j
    apply BoolKA.ext
    change ((((1 : MatKA n BoolKA) + M * S) i j).val || epsStarBool E i j) = epsStarBool E i j
    cases hS : epsStarBool E i j
    · simp only [Bool.or_false]
      by_contra hne
      have htrue : (((1 : MatKA n BoolKA) + M * S) i j).val = true := by
        cases hv : (((1 : MatKA n BoolKA) + M * S) i j).val <;> simp_all
      rw [Matrix.add_apply] at htrue
      change (((1 : MatKA n BoolKA) i j).val || ((M * S) i j).val) = true at htrue
      rcases Bool.or_eq_true_iff.mp htrue with h1 | hmul
      · by_cases hij : i = j
        · subst hij
          have := (epsStarBool_iff_reflTransGen E i i).mpr Relation.ReflTransGen.refl
          simp [hS] at this
        · simp [Matrix.one_apply_ne hij] at h1
      · rw [Matrix.mul_apply] at hmul
        have hsum : (∑ k : Fin n, M i k * S k j).val = true := hmul
        have hex : ∃ k : Fin n, (M i k * S k j).val = true := by
          by_contra hall
          push Not at hall
          have h0 : ∑ k : Fin n, M i k * S k j = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            ext
            cases hv : (M i k * S k j).val
            · rfl
            · exact absurd hv (hall k)
          rw [h0] at hsum; cases hsum
        rcases hex with ⟨k, hk⟩
        change (E i k && epsStarBool E k j) = true at hk
        rcases Bool.and_eq_true_iff.mp hk with ⟨hik, hkj⟩
        have hrt : Relation.ReflTransGen (fun a b => E a b = true) i j :=
          Relation.ReflTransGen.head hik ((epsStarBool_iff_reflTransGen E k j).mp hkj)
        have := (epsStarBool_iff_reflTransGen E i j).mpr hrt
        simp [hS] at this
    · simp
  · intro X hX
    rw [mat_kleeneLE_iff] at hX ⊢
    intro i j
    apply BoolKA.ext
    change (epsStarBool E i j || (X i j).val) = (X i j).val
    cases hS : epsStarBool E i j
    · rfl
    · simp only [Bool.true_or]
      symm
      have hrt := (epsStarBool_iff_reflTransGen E i j).mp hS
      clear hS
      induction hrt using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hjj := hX j j
        have h1 : (1 : MatKA n BoolKA) j j ≤ₖ X j j :=
          kleeneLE_trans (kleeneLE_add_left _ _) hjj
        have hval := congrArg BoolKA.val h1
        rw [Matrix.one_apply_eq] at hval
        change (true || (X j j).val) = (X j j).val at hval
        simpa using hval.symm
      | @head a b hab _ ih =>
        have haj := hX a j
        have hmul : (M * X) a j ≤ₖ X a j :=
          kleeneLE_trans (kleeneLE_add_right _ _) haj
        have hterm : M a b * X b j ≤ₖ (M * X) a j := by
          rw [Matrix.mul_apply]
          exact single_kleeneLE_finset_sum (Finset.mem_univ b) _
        have hle := kleeneLE_trans hterm hmul
        have hval := congrArg BoolKA.val hle
        change ((E a b && (X b j).val) || (X a j).val) = (X a j).val at hval
        rw [hab, ih] at hval
        simpa using hval.symm

/-- Eliminate all `ε`-transitions from `sys : EpsNFASystem α` using `E⋆`, producing an
`ε`-free `NFASystem α` with the same state count `sys.n`. -/
def elimEps (sys : EpsNFASystem α) : NFASystem α :=
  let E' := epsStarBool sys.E
  { n := sys.n
    u := fun j => decide (∃ i : Fin sys.n, sys.u i = true ∧ E' i j = true)
    A := fun a i j => decide (∃ k : Fin sys.n, sys.A a i k = true ∧ E' k j = true)
    v := sys.v }

/-- **Kozen (1994) Step 2 (`kozen94_eps_elimination_equiv`):** Eliminating `ε`-transitions via
`E⋆` preserves algebraic value `uᵀ (E + A)⋆ v = (uᵀ E⋆) (A E⋆)⋆ v` in every Kleene algebra `K`. -/
theorem kozen94_eps_elimination_equiv [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (sys : EpsNFASystem α) :
    (elimEps sys).val σ = sys.val σ := by
  let Ebool : MatKA sys.n BoolKA := Matrix.of fun i j => ⟨sys.E i j⟩
  have hEstar : boolMat (K := K) (epsStarBool sys.E) = (boolMat (K := K) sys.E)⋆ := by
    have h := matStar_map_hom_fin (boolKAHom K) sys.n Ebool
    rw [← boolMat_epsStarBool_eq_star sys.E] at h
    exact h
  let u' : Fin sys.n → Bool := fun j => decide (∃ i : Fin sys.n, sys.u i = true ∧
    epsStarBool sys.E i j = true)
  let A' : α → Fin sys.n → Fin sys.n → Bool := fun a i j =>
    decide (∃ k : Fin sys.n, sys.A a i k = true ∧ epsStarBool sys.E k j = true)
  have hu' : boolVec (K := K) u' =
      Matrix.vecMul (boolVec sys.u) (boolMat (epsStarBool sys.E)) := by
    funext j
    simp only [u', boolVec, Matrix.vecMul, dotProduct, boolMat]
    have hsum : (∑ i : Fin sys.n, boolToKA (K := K) (sys.u i) *
        boolToKA (epsStarBool sys.E i j)) =
        ∑ i : Fin sys.n, boolToKA (K := K) (sys.u i && epsStarBool sys.E i j) := by
      refine Finset.sum_congr rfl fun i _ => (boolToKA_and _ _).symm
    rw [hsum, sum_boolToKA_eq_exists]
    congr 1
    simp [Bool.and_eq_true]
  have hA' : symMat σ A' = symMat σ sys.A * boolMat (epsStarBool sys.E) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [A', symMat, boolMat]
    calc
      ∑ a : α, boolToKA (decide (∃ k : Fin sys.n, sys.A a i k = true ∧
          epsStarBool sys.E k j = true)) * σ a
        = ∑ a : α, (∑ k : Fin sys.n, boolToKA (sys.A a i k && epsStarBool sys.E k j)) * σ a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sum_boolToKA_eq_exists]
          simp [Bool.and_eq_true]
      _ = ∑ a : α, ∑ k : Fin sys.n,
            (boolToKA (sys.A a i k) * σ a) * boolToKA (epsStarBool sys.E k j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [boolToKA_and, mul_assoc, boolToKA_comm (epsStarBool sys.E k j) (σ a), ← mul_assoc]
      _ = ∑ k : Fin sys.n, (∑ a : α, boolToKA (sys.A a i k) * σ a) *
            boolToKA (epsStarBool sys.E k j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  change dotProduct (boolVec u') (Matrix.mulVec (symMat σ A')⋆ (boolVec sys.v)) =
    dotProduct (boolVec sys.u) (Matrix.mulVec (boolMat sys.E + symMat σ sys.A)⋆ (boolVec sys.v))
  rw [hu', hA', hEstar, star_denest (boolMat sys.E) (symMat σ sys.A),
    ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]

end Step2EpsElim

/-! ## Section 5: Step 3 — Determinization via Subset-Matrix Bisimulation inside `KA` -/

section Step3Determinize

variable {α : Type u}

/-- Powerset determinization of an `ε`-free `NFASystem α` into a `DFASystem α (Finset (Fin n))`. -/
def determinizeNFA (nfa : NFASystem α) : DFASystem α (Finset (Fin nfa.n)) where
  start := Finset.univ.filter fun q => nfa.u q = true
  step S a := Finset.univ.filter fun q' => ∃ q ∈ S, nfa.A a q q' = true
  accept S := decide (∃ q ∈ S, nfa.v q = true)

/-- **Kozen (1994) Step 3 (`kozen94_determinization_bisim_equiv`):** The subset-membership matrix
`X_{S, q} = 1 ↔ q ∈ S` satisfies `M_D · X = X · M`, `u_Dᵀ · X = uᵀ`, and `X · v = v_D`, so by
Kozen's Matrix Bisimulation Theorem `val(determinizeNFA nfa) = val(nfa)` in every Kleene algebra. -/
theorem kozen94_determinization_bisim_equiv [Fintype α] {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : α → K) (nfa : NFASystem α) :
    (determinizeNFA nfa).val σ = nfa.val σ := by
  let D := determinizeNFA nfa
  let _ : KleeneAlg (Matrix (Finset (Fin nfa.n)) (Finset (Fin nfa.n)) K) :=
    matrixKleeneAlg (Finset (Fin nfa.n))
  let X : Matrix (Finset (Fin nfa.n)) (Fin nfa.n) K :=
    fun S q => boolToKA (decide (q ∈ S))
  have hu : Matrix.vecMul (boolVec (K := K) D.initVec) X = boolVec nfa.u := by
    funext q
    simp only [Matrix.vecMul, dotProduct, boolVec, D, DFASystem.initVec, X, determinizeNFA]
    rw [Finset.sum_eq_single (Finset.univ.filter fun q₀ => nfa.u q₀ = true)]
    · simp
    · intro S _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv : Matrix.mulVec X (boolVec (K := K) nfa.v) = boolVec D.accept := by
    funext S
    simp only [Matrix.mulVec, dotProduct, boolVec, D, X, determinizeNFA]
    have hsum : (∑ q : Fin nfa.n, boolToKA (K := K) (decide (q ∈ S)) * boolToKA (nfa.v q)) =
        ∑ q : Fin nfa.n, boolToKA (K := K) (decide (q ∈ S) && nfa.v q) := by
      refine Finset.sum_congr rfl fun q _ => (boolToKA_and _ _).symm
    rw [hsum, sum_boolToKA_eq_exists]
    congr 1
    simp [Bool.and_eq_true]
  have hM : D.transMat σ * X = X * nfa.transMat σ := by
    ext S q'
    simp only [DFASystem.transMat, NFASystem.transMat, X]
    calc
      ∑ T : Finset (Fin nfa.n), (∑ a : α, boolToKA (decide (D.step S a = T)) * σ a) *
          boolToKA (decide (q' ∈ T))
        = ∑ a : α, (∑ T : Finset (Fin nfa.n),
            boolToKA (decide (D.step S a = T)) * boolToKA (decide (q' ∈ T))) * σ a := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [mul_assoc, ← boolToKA_comm (decide (q' ∈ T)) (σ a), ← mul_assoc]
      _ = ∑ a : α, boolToKA (decide (q' ∈ D.step S a)) * σ a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          rw [Finset.sum_eq_single (D.step S a)]
          · simp
          · intro T _ hne
            have hne' : D.step S a ≠ T := hne.symm
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ a : α, (∑ q : Fin nfa.n,
            boolToKA (decide (q ∈ S)) * boolToKA (nfa.A a q q')) * σ a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          have hsum : (∑ q : Fin nfa.n,
              boolToKA (K := K) (decide (q ∈ S)) * boolToKA (nfa.A a q q')) =
              ∑ q : Fin nfa.n, boolToKA (K := K) (decide (q ∈ S) && nfa.A a q q') := by
            refine Finset.sum_congr rfl fun q _ => (boolToKA_and _ _).symm
          rw [hsum, sum_boolToKA_eq_exists]
          congr 1
          simp [D, determinizeNFA, Bool.and_eq_true]
      _ = ∑ q : Fin nfa.n, boolToKA (decide (q ∈ S)) * ∑ a : α, boolToKA (nfa.A a q q') * σ a := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_assoc]
  have hbisim : (D.transMat σ)⋆ * X = X * (nfa.transMat σ)⋆ :=
    kozen94_matrix_bisimulation hM
  unfold DFASystem.val NFASystem.val
  change dotProduct (boolVec D.initVec) (Matrix.mulVec (D.transMat σ)⋆ (boolVec D.accept)) = _
  rw [← hv, Matrix.mulVec_mulVec, hbisim, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hu]

end Step3Determinize

/-! ## Section 6: Step 4 — DFA Homomorphism & Myhill–Nerode Minimization Bisimulation -/

section Step4Minimize

variable {α : Type u}

/-- Homomorphism `f : D₁ → D₂` of deterministic finite automata preserving start state,
transitions, and acceptance. -/
structure DFAHom {Q₁ Q₂ : Type*} (D₁ : DFASystem α Q₁) (D₂ : DFASystem α Q₂) where
  -- Underlying state map.
  toFun : Q₁ → Q₂
  -- Preservation of the initial state.
  map_start : toFun D₁.start = D₂.start
  -- Equivariance with respect to transitions.
  map_step : ∀ q a, toFun (D₁.step q a) = D₂.step (toFun q) a
  -- Preservation of accepting states.
  map_accept : ∀ q, D₂.accept (toFun q) = D₁.accept q

/-- Every DFA homomorphism `f : D₁ → D₂` preserves algebraic matrix-star values in every
Kleene algebra `K` via its indicator matrix `H_{q₁, q₂} = 1 ↔ f q₁ = q₂`. -/
theorem dfa_hom_val_eq [Fintype α] {Q₁ Q₂ : Type*}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    {K : Type*} [Semiring K] [KleeneAlg K]
    (σ : α → K) {D₁ : DFASystem α Q₁} {D₂ : DFASystem α Q₂} (f : DFAHom D₁ D₂) :
    D₁.val σ = D₂.val σ := by
  let _ : KleeneAlg (Matrix Q₁ Q₁ K) := matrixKleeneAlg Q₁
  let _ : KleeneAlg (Matrix Q₂ Q₂ K) := matrixKleeneAlg Q₂
  let H : Matrix Q₁ Q₂ K := fun q₁ q₂ => boolToKA (decide (f.toFun q₁ = q₂))
  have hu : Matrix.vecMul (boolVec (K := K) D₁.initVec) H = boolVec D₂.initVec := by
    funext q₂
    simp only [Matrix.vecMul, dotProduct, boolVec, DFASystem.initVec, H]
    rw [Finset.sum_eq_single D₁.start]
    · simp [f.map_start, eq_comm]
    · intro q₁ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv : Matrix.mulVec H (boolVec (K := K) D₂.accept) = boolVec D₁.accept := by
    funext q₁
    simp only [Matrix.mulVec, dotProduct, boolVec, H]
    rw [Finset.sum_eq_single (f.toFun q₁)]
    · simp [f.map_accept]
    · intro q₂ _ hne
      have hne' : f.toFun q₁ ≠ q₂ := hne.symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM : D₁.transMat σ * H = H * D₂.transMat σ := by
    ext q₁ q₂'
    simp only [DFASystem.transMat, H]
    calc
      ∑ p₁ : Q₁, (∑ a : α, boolToKA (decide (D₁.step q₁ a = p₁)) * σ a) *
          boolToKA (decide (f.toFun p₁ = q₂'))
        = ∑ a : α, (∑ p₁ : Q₁,
            boolToKA (decide (D₁.step q₁ a = p₁)) * boolToKA (decide (f.toFun p₁ = q₂'))) * σ a := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [mul_assoc, ← boolToKA_comm (decide (f.toFun p₁ = q₂')) (σ a), ← mul_assoc]
      _ = ∑ a : α, boolToKA (decide (f.toFun (D₁.step q₁ a) = q₂')) * σ a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          rw [Finset.sum_eq_single (D₁.step q₁ a)]
          · simp
          · intro p₁ _ hne
            have hne' : D₁.step q₁ a ≠ p₁ := hne.symm
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ a : α, boolToKA (decide (D₂.step (f.toFun q₁) a = q₂')) * σ a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [f.map_step]
      _ = ∑ p₂ : Q₂, boolToKA (decide (f.toFun q₁ = p₂)) *
            ∑ a : α, boolToKA (decide (D₂.step p₂ a = q₂')) * σ a := by
          rw [Finset.sum_eq_single (f.toFun q₁)]
          · simp
          · intro p₂ _ hne
            have hne' : f.toFun q₁ ≠ p₂ := hne.symm
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
  have hbisim : (D₁.transMat σ)⋆ * H = H * (D₂.transMat σ)⋆ :=
    kozen94_matrix_bisimulation hM
  unfold DFASystem.val
  change dotProduct (boolVec D₁.initVec) (Matrix.mulVec (D₁.transMat σ)⋆ (boolVec D₁.accept)) = _
  rw [← hv, Matrix.mulVec_mulVec, hbisim, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hu]

/-- Reachable state subtype `{q : Q // ∃ w, D.evalFrom D.start w = q}` of a DFA `D`. -/
abbrev ReachableState {Q : Type*} (D : DFASystem α Q) : Type _ :=
  {q : Q // ∃ w : List α, D.evalFrom D.start w = q}

/-- Restriction of `D` to its reachable states. -/
def reachableSubDFA {Q : Type*} (D : DFASystem α Q) : DFASystem α (ReachableState D) where
  start := ⟨D.start, [], rfl⟩
  step r a := ⟨D.step r.val a, by
    rcases r.property with ⟨w, hw⟩
    exact ⟨w ++ [a], by rw [D.evalFrom_append, hw]; rfl⟩⟩
  accept r := D.accept r.val

/-- Canonical inclusion homomorphism `reachableSubDFA D → D`. -/
def reachableInclHom {Q : Type*} (D : DFASystem α Q) : DFAHom (reachableSubDFA D) D where
  toFun := Subtype.val
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := rfl

/-- Myhill–Nerode state equivalence on reachable states of `D`: two states are equivalent iff
they accept the exact same future words. -/
def myhillNerodeSetoid {Q : Type*} (D : DFASystem α Q) : Setoid (ReachableState D) where
  r r₁ r₂ := ∀ w : List α, D.acceptsFrom r₁.val w = D.acceptsFrom r₂.val w
  iseqv :=
    ⟨fun _ _ => rfl,
     fun h w => (h w).symm,
     fun h₁ h₂ w => (h₁ w).trans (h₂ w)⟩

/-- Minimal Myhill–Nerode quotient state space `ReachableState D / ~`. -/
abbrev MinState {Q : Type*} (D : DFASystem α Q) : Type _ :=
  Quotient (myhillNerodeSetoid D)

/-- Minimal Myhill–Nerode quotient DFA `D_min` associated to `D`. -/
def minDFA {Q : Type*} (D : DFASystem α Q) : DFASystem α (MinState D) where
  start := Quotient.mk (myhillNerodeSetoid D) (reachableSubDFA D).start
  step := Quotient.lift
    (fun r a => Quotient.mk (myhillNerodeSetoid D) ((reachableSubDFA D).step r a))
    (fun r₁ r₂ h => by
      funext a
      apply Quotient.sound
      intro w
      exact h (a :: w))
  accept := Quotient.lift (fun r => D.accept r.val) (fun r₁ r₂ h => h [])

/-- Canonical surjective quotient homomorphism `reachableSubDFA D → minDFA D`. -/
def minQuotHom {Q : Type*} (D : DFASystem α Q) : DFAHom (reachableSubDFA D) (minDFA D) where
  toFun := Quotient.mk (myhillNerodeSetoid D)
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := rfl

/-- When `D₁.lang = D₂.lang`, construct the surjective DFA homomorphism
`H₂ : reachableSubDFA D₂ → minDFA D₁` sending `evalFrom start₂ w ↦ [evalFrom start₁ w]`. -/
noncomputable def equivMinHom {Q₁ Q₂ : Type*} {D₁ : DFASystem α Q₁} {D₂ : DFASystem α Q₂}
    (hlang : D₁.lang = D₂.lang) : DFAHom (reachableSubDFA D₂) (minDFA D₁) :=
  have hacc : ∀ w : List α, D₁.acceptsFrom D₁.start w = D₂.acceptsFrom D₂.start w := by
    intro w
    have hmem : w ∈ D₁.lang ↔ w ∈ D₂.lang := by rw [hlang]
    change (D₁.acceptsFrom D₁.start w = true) ↔ (D₂.acceptsFrom D₂.start w = true) at hmem
    cases h1 : D₁.acceptsFrom D₁.start w <;> cases h2 : D₂.acceptsFrom D₂.start w <;> simp_all
  { toFun := fun r₂ =>
      let w := Classical.choose r₂.property
      Quotient.mk (myhillNerodeSetoid D₁) ⟨D₁.evalFrom D₁.start w, w, rfl⟩
    map_start := by
      apply Quotient.sound
      intro u
      let w₀ := Classical.choose (reachableSubDFA D₂).start.property
      have hw : D₂.evalFrom D₂.start w₀ = D₂.start :=
        Classical.choose_spec (reachableSubDFA D₂).start.property
      change D₁.acceptsFrom (D₁.evalFrom D₁.start w₀) u = D₁.acceptsFrom D₁.start u
      calc
        D₁.acceptsFrom (D₁.evalFrom D₁.start w₀) u
          = D₁.acceptsFrom D₁.start (w₀ ++ u) := by
            simp only [DFASystem.acceptsFrom, DFASystem.evalFrom_append]
        _ = D₂.acceptsFrom D₂.start (w₀ ++ u) := hacc (w₀ ++ u)
        _ = D₂.acceptsFrom (D₂.evalFrom D₂.start w₀) u := by
            simp only [DFASystem.acceptsFrom, DFASystem.evalFrom_append]
        _ = D₂.acceptsFrom D₂.start u := by rw [hw]
        _ = D₁.acceptsFrom D₁.start u := (hacc u).symm
    map_step := fun r₂ a => by
      apply Quotient.sound
      intro u
      let w₁ := Classical.choose ((reachableSubDFA D₂).step r₂ a).property
      let w₂ := Classical.choose r₂.property
      have hw₁ : D₂.evalFrom D₂.start w₁ = D₂.step r₂.val a :=
        Classical.choose_spec ((reachableSubDFA D₂).step r₂ a).property
      have hw₂ : D₂.evalFrom D₂.start w₂ = r₂.val :=
        Classical.choose_spec r₂.property
      change D₁.acceptsFrom (D₁.evalFrom D₁.start w₁) u =
        D₁.acceptsFrom (D₁.step (D₁.evalFrom D₁.start w₂) a) u
      calc
        D₁.acceptsFrom (D₁.evalFrom D₁.start w₁) u
          = D₁.acceptsFrom D₁.start (w₁ ++ u) := by
            simp only [DFASystem.acceptsFrom, DFASystem.evalFrom_append]
        _ = D₂.acceptsFrom D₂.start (w₁ ++ u) := hacc (w₁ ++ u)
        _ = D₂.acceptsFrom (D₂.evalFrom D₂.start w₁) u := by
            simp only [DFASystem.acceptsFrom, DFASystem.evalFrom_append]
        _ = D₂.acceptsFrom (D₂.step r₂.val a) u := by rw [hw₁]
        _ = D₂.acceptsFrom (D₂.evalFrom D₂.start w₂) (a :: u) := by
            rw [hw₂]; rfl
        _ = D₂.acceptsFrom D₂.start (w₂ ++ (a :: u)) := by
            simp only [DFASystem.acceptsFrom, DFASystem.evalFrom_append]
        _ = D₁.acceptsFrom D₁.start (w₂ ++ (a :: u)) := (hacc (w₂ ++ (a :: u))).symm
        _ = D₁.acceptsFrom (D₁.step (D₁.evalFrom D₁.start w₂) a) u := by
            simp only [DFASystem.acceptsFrom, DFASystem.evalFrom_append]; rfl
    map_accept := fun r₂ => by
      let w := Classical.choose r₂.property
      have hw : D₂.evalFrom D₂.start w = r₂.val := Classical.choose_spec r₂.property
      calc
        D₁.accept (D₁.evalFrom D₁.start w)
          = D₁.acceptsFrom D₁.start w := rfl
        _ = D₂.acceptsFrom D₂.start w := hacc w
        _ = D₂.accept r₂.val := by simp only [DFASystem.acceptsFrom, hw] }

/-- **Kozen (1994) Step 4 (`kozen94_minimization_bisim_equiv`):** Any two finite DFAs
recognizing the same language have equal algebraic matrix-star values in every Kleene algebra `K`,
proved by factoring both through their common minimal Myhill–Nerode DFA `minDFA D₁`. -/
theorem kozen94_minimization_bisim_equiv [Fintype α] {Q₁ Q₂ : Type*}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    {K : Type*} [Semiring K] [KleeneAlg K]
    (σ : α → K) (D₁ : DFASystem α Q₁) (D₂ : DFASystem α Q₂)
    (hlang : D₁.lang = D₂.lang) :
    D₁.val σ = D₂.val σ := by
  classical
  have h1 : (reachableSubDFA D₁).val σ = D₁.val σ :=
    dfa_hom_val_eq σ (reachableInclHom D₁)
  have h2 : (reachableSubDFA D₁).val σ = (minDFA D₁).val σ :=
    dfa_hom_val_eq σ (minQuotHom D₁)
  have h3 : (reachableSubDFA D₂).val σ = (minDFA D₁).val σ :=
    dfa_hom_val_eq σ (equivMinHom hlang)
  have h4 : (reachableSubDFA D₂).val σ = D₂.val σ :=
    dfa_hom_val_eq σ (reachableInclHom D₂)
  calc
    D₁.val σ = (reachableSubDFA D₁).val σ := h1.symm
    _ = (minDFA D₁).val σ := h2
    _ = (reachableSubDFA D₂).val σ := h3.symm
    _ = D₂.val σ := h4

end Step4Minimize

/-! ## Section 7: Flagship Theorem 1 — Kozen's (1994) Completeness Theorem -/

private theorem evalKA_eq_determinize_val {α : Type u} [Fintype α] [DecidableEq α]
    {K : Type v} [Semiring K] [KleeneAlg K] (τ : α → K) (e : KARegExp α) :
    e.evalKA τ = (determinizeNFA (elimEps (compileExpr e))).val τ := by
  rw [kozen94_determinization_bisim_equiv, kozen94_eps_elimination_equiv,
    kozen94_expr_to_automaton_equiv]

/-- Completeness over any finite alphabet `[Fintype α] [DecidableEq α]`: language-equivalent
regular expressions evaluate identically in every Kleene algebra `K`. -/
theorem kozen94_completeness_fin_eval {α : Type u} [Fintype α] [DecidableEq α]
    {e₁ e₂ : KARegExp α} (hlang : e₁.lang = e₂.lang)
    (K : Type v) [Semiring K] [KleeneAlg K] (σ : α → K) :
    e₁.evalKA σ = e₂.evalKA σ := by
  let D₁ := determinizeNFA (elimEps (compileExpr e₁))
  let D₂ := determinizeNFA (elimEps (compileExpr e₂))
  have hDlang : D₁.lang = D₂.lang := by
    rw [← D₁.val_langKA, ← D₂.val_langKA]
    have h1 := evalKA_eq_determinize_val LangKA.singleton e₁
    have h2 := evalKA_eq_determinize_val LangKA.singleton e₂
    change (D₁.val LangKA.singleton).carrier = (D₂.val LangKA.singleton).carrier
    rw [← h1, ← h2]
    exact hlang
  rw [evalKA_eq_determinize_val σ e₁, evalKA_eq_determinize_val σ e₂]
  exact kozen94_minimization_bisim_equiv σ D₁ D₂ hDlang

/-- **Flagship Theorem 1 (`kozen94_completeness_theorem`):** Dexter Kozen's (1994) Completeness
Theorem for Kleene Algebras. For an arbitrary (possibly infinite) alphabet `α` and any two
regular expressions `e₁, e₂ : KARegExp α`:
1. `KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang`, and
2. `KADeriv e₁ e₂ ↔ ∀ K [Semiring K] [KleeneAlg K] σ, e₁.evalKA σ = e₂.evalKA σ`. -/
theorem kozen94_completeness_theorem {α : Type u} (e₁ e₂ : KARegExp α) :
    (KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang) ∧
    (KADeriv e₁ e₂ ↔
      ∀ (K : Type u) [Semiring K] [KleeneAlg K] (σ : α → K), e₁.evalKA σ = e₂.evalKA σ) := by
  have h1 : KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang := by
    constructor
    · intro h
      have hs := kaDeriv_sound h (LangKA α) LangKA.singleton
      exact congrArg LangKA.carrier hs
    · intro hlang
      classical
      let S : List α := e₁.symList ++ e₂.symList
      let e₁' : KARegExp {a : α // a ∈ S} :=
        e₁.restrictTo S (fun a ha => List.mem_append_left _ ha)
      let e₂' : KARegExp {a : α // a ∈ S} :=
        e₂.restrictTo S (fun a ha => List.mem_append_right _ ha)
      have hmap₁ : e₁'.map Subtype.val = e₁ := KARegExp.map_val_restrictTo S e₁ _
      have hmap₂ : e₂'.map Subtype.val = e₂ := KARegExp.map_val_restrictTo S e₂ _
      have hlang' : e₁'.lang = e₂'.lang := by
        ext w'
        have hinj : Function.Injective (List.map (Subtype.val : {a : α // a ∈ S} → α)) :=
          List.map_injective_iff.mpr Subtype.val_injective
        have hm1 : w' ∈ e₁'.lang ↔ w'.map Subtype.val ∈ e₁.lang := by
          rw [← hmap₁, KARegExp.lang_map]
          constructor
          · intro hw; exact ⟨w', hw, rfl⟩
          · rintro ⟨u', hu', heq⟩; rwa [← hinj heq]
        have hm2 : w' ∈ e₂'.lang ↔ w'.map Subtype.val ∈ e₂.lang := by
          rw [← hmap₂, KARegExp.lang_map]
          constructor
          · intro hw; exact ⟨w', hw, rfl⟩
          · rintro ⟨u', hu', heq⟩; rwa [← hinj heq]
        rw [hm1, hm2, hlang]
      have hq : e₁'.evalKA (fun a => KAQuot.mk (.sym a)) =
          e₂'.evalKA (fun a => KAQuot.mk (.sym a)) :=
        kozen94_completeness_fin_eval hlang' (KAQuot {a : α // a ∈ S}) (fun a => KAQuot.mk (.sym a))
      rw [KAQuot.evalKA_mk, KAQuot.evalKA_mk] at hq
      have hderiv' : KADeriv e₁' e₂' := KAQuot.mk_eq_iff.mp hq
      have hderiv := kaDeriv_map Subtype.val hderiv'
      rwa [hmap₁, hmap₂] at hderiv
  exact ⟨h1, kaDeriv_iff_forall_kleeneAlg e₁ e₂⟩

/-! ## Section 8: Computable Verified `KA` Equivalence Decider (Pure Kernel Reduction) -/

section ComputableDecider

/-- Encode a Boolean vector `Fin n → Bool` as a bitmask in `Fin (2 ^ n)`. -/
def maskOfFun : {n : ℕ} → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, f =>
    let lo := maskOfFun (fun i : Fin n => f i.castSucc)
    ⟨lo.val + if f (Fin.last n) then 2 ^ n else 0, by
      have hlo := lo.isLt
      cases f (Fin.last n) <;> simp [Nat.pow_succ] <;> omega⟩

/-- Decode bit `i` of a bitmask `m : Fin (2 ^ n)`. -/
def bitOfMask : {n : ℕ} → Fin (2 ^ n) → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n + 1, m, i =>
    if h : i.val < n then
      bitOfMask ⟨m.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ ⟨i.val, h⟩
    else
      decide (2 ^ n ≤ m.val)

/-- `bitOfMask (maskOfFun f) i = f i` for every `n, f, i`. -/
theorem bitOfMask_maskOfFun : ∀ {n : ℕ} (f : Fin n → Bool) (i : Fin n),
    bitOfMask (maskOfFun f) i = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    unfold bitOfMask maskOfFun
    by_cases h : i.val < n
    · simp only [h, dite_true]
      let lo := maskOfFun (fun j : Fin n => f j.castSucc)
      have hlo := lo.isLt
      have hmod : (lo.val + if f (Fin.last n) then 2 ^ n else 0) % 2 ^ n = lo.val := by
        cases f (Fin.last n)
        · simp [Nat.mod_eq_of_lt hlo]
        · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlo]
      have hfin : (⟨(lo.val + if f (Fin.last n) then 2 ^ n else 0) % 2 ^ n,
          Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = lo := Fin.ext hmod
      rw [hfin, bitOfMask_maskOfFun]
      congr 1
    · simp only [h, dite_false]
      have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst hi
      have hlo := (maskOfFun (fun j : Fin n => f j.castSucc)).isLt
      by_cases hf : f (Fin.last n) = true
      · simp only [hf, ↓reduceIte, decide_eq_true_eq]
        omega
      · have hff : f (Fin.last n) = false := Bool.eq_false_iff.mpr hf
        simp only [hff, Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not, not_le]
        exact hlo

/-- `maskOfFun (bitOfMask m) = m` for every `n, m`. -/
theorem maskOfFun_bitOfMask : ∀ {n : ℕ} (m : Fin (2 ^ n)),
    maskOfFun (bitOfMask m) = m
  | 0, m => Fin.ext (by have := m.isLt; omega)
  | n + 1, m => by
    apply Fin.ext
    have hfun : (fun i : Fin n => bitOfMask m i.castSucc) =
        bitOfMask ⟨m.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
      funext i
      simp [bitOfMask, i.isLt]
    have hlast : bitOfMask m (Fin.last n) = decide (2 ^ n ≤ m.val) := by
      simp [bitOfMask]
    have hlo : (maskOfFun (fun i : Fin n => bitOfMask m i.castSucc)).val = m.val % 2 ^ n := by
      rw [hfun, maskOfFun_bitOfMask]
    change (maskOfFun (fun i : Fin n => bitOfMask m i.castSucc)).val +
      (if bitOfMask m (Fin.last n) then 2 ^ n else 0) = m.val
    rw [hlo, hlast]
    have hm : m.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using m.isLt
    by_cases hle : 2 ^ n ≤ m.val
    · simp only [hle, decide_true, ite_true]
      have hsub : m.val % 2 ^ n = m.val - 2 ^ n := by
        have hlt : m.val - 2 ^ n < 2 ^ n := by omega
        have h1 : m.val = (m.val - 2 ^ n) + 2 ^ n := by omega
        conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact Nat.mod_eq_of_lt (by omega)

/-- Bitmask representation of the powerset DFA of an `NFASystem α`. -/
def maskStart {α : Type u} (nfa : NFASystem α) : Fin (2 ^ nfa.n) :=
  maskOfFun nfa.u

/-- Bitmask transition step of the powerset DFA of an `NFASystem α`. -/
def maskStep {α : Type u} (nfa : NFASystem α) (m : Fin (2 ^ nfa.n)) (a : α) : Fin (2 ^ nfa.n) :=
  maskOfFun fun q' => decide (∃ q : Fin nfa.n, bitOfMask m q = true ∧ nfa.A a q q' = true)

/-- Bitmask acceptance check of the powerset DFA of an `NFASystem α`. -/
def maskAccept {α : Type u} (nfa : NFASystem α) (m : Fin (2 ^ nfa.n)) : Bool :=
  decide (∃ q : Fin nfa.n, bitOfMask m q = true ∧ nfa.v q = true)

/-- Iterated bitmask powerset evaluation on a word `w`. -/
def maskEvalFrom {α : Type u} (nfa : NFASystem α) : Fin (2 ^ nfa.n) → List α → Fin (2 ^ nfa.n)
  | m, [] => m
  | m, a :: ws => maskEvalFrom nfa (maskStep nfa m a) ws

/-- Correspondence between bitmask states and `Finset (Fin nfa.n)` powerset states. -/
def maskToFinset {n : ℕ} (m : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter fun q => bitOfMask m q = true

/-- `maskToFinset` intertwines `maskStart` with `(determinizeNFA nfa).start`. -/
theorem maskToFinset_start {α : Type u} (nfa : NFASystem α) :
    maskToFinset (maskStart nfa) = (determinizeNFA nfa).start := by
  ext q
  simp [maskToFinset, maskStart, determinizeNFA, bitOfMask_maskOfFun]

/-- `maskToFinset` intertwines `maskStep` with `(determinizeNFA nfa).step`. -/
theorem maskToFinset_step {α : Type u} (nfa : NFASystem α) (m : Fin (2 ^ nfa.n)) (a : α) :
    maskToFinset (maskStep nfa m a) = (determinizeNFA nfa).step (maskToFinset m) a := by
  ext q'
  simp [maskToFinset, maskStep, determinizeNFA, bitOfMask_maskOfFun]

/-- `maskAccept` agrees with `(determinizeNFA nfa).accept ∘ maskToFinset`. -/
theorem maskAccept_eq {α : Type u} (nfa : NFASystem α) (m : Fin (2 ^ nfa.n)) :
    maskAccept nfa m = (determinizeNFA nfa).accept (maskToFinset m) := by
  simp [maskAccept, determinizeNFA, maskToFinset]

/-- `maskToFinset` intertwines `maskEvalFrom` with `(determinizeNFA nfa).evalFrom`. -/
theorem maskToFinset_evalFrom {α : Type u} (nfa : NFASystem α) (m : Fin (2 ^ nfa.n))
    (w : List α) :
    maskToFinset (maskEvalFrom nfa m w) =
      (determinizeNFA nfa).evalFrom (maskToFinset m) w := by
  induction w generalizing m with
  | nil => rfl
  | cons a ws ih =>
    simp only [maskEvalFrom, DFASystem.evalFrom, ih, maskToFinset_step]

/-- Pull back an `EpsNFASystem α` along an alphabet map `f : β → α`. -/
def EpsNFASystem.pullback {α β : Type*} (f : β → α) (sys : EpsNFASystem α) : EpsNFASystem β where
  n := sys.n
  u := sys.u
  E := sys.E
  A := fun b => sys.A (f b)
  v := sys.v

private theorem epsNFA_eq_of_fields {α : Type*} {n : ℕ}
    {u₁ u₂ : Fin n → Bool} {E₁ E₂ : Fin n → Fin n → Bool}
    {A₁ A₂ : α → Fin n → Fin n → Bool} {v₁ v₂ : Fin n → Bool}
    (hu : u₁ = u₂) (hE : E₁ = E₂) (hA : A₁ = A₂) (hv : v₁ = v₂) :
    EpsNFASystem.mk n u₁ E₁ A₁ v₁ = EpsNFASystem.mk n u₂ E₂ A₂ v₂ := by
  subst hu; subst hE; subst hA; subst hv; rfl

private theorem pullback_compileAdd {α β : Type*} (f : β → α) (s₁ s₂ : EpsNFASystem α) :
    (compileAdd s₁ s₂).pullback f = compileAdd (s₁.pullback f) (s₂.pullback f) := by
  cases s₁; cases s₂
  exact epsNFA_eq_of_fields
    (by
      funext i; dsimp only [EpsNFASystem.pullback, compileAdd]
      cases finAddEquiv _ _ i <;> rfl)
    (by
      funext i j; dsimp only [EpsNFASystem.pullback, compileAdd]
      cases finAddEquiv _ _ i <;> cases finAddEquiv _ _ j <;> rfl)
    (by
      funext b i j; dsimp only [EpsNFASystem.pullback, compileAdd]
      cases finAddEquiv _ _ i <;> cases finAddEquiv _ _ j <;> rfl)
    (by
      funext i; dsimp only [EpsNFASystem.pullback, compileAdd]
      cases finAddEquiv _ _ i <;> rfl)

private theorem pullback_compileMul {α β : Type*} (f : β → α) (s₁ s₂ : EpsNFASystem α) :
    (compileMul s₁ s₂).pullback f = compileMul (s₁.pullback f) (s₂.pullback f) := by
  cases s₁; cases s₂
  exact epsNFA_eq_of_fields
    (by
      funext i; dsimp only [EpsNFASystem.pullback, compileMul]
      cases finAddEquiv _ _ i <;> rfl)
    (by
      funext i j; dsimp only [EpsNFASystem.pullback, compileMul]
      cases finAddEquiv _ _ i <;> cases finAddEquiv _ _ j <;> rfl)
    (by
      funext b i j; dsimp only [EpsNFASystem.pullback, compileMul]
      cases finAddEquiv _ _ i <;> cases finAddEquiv _ _ j <;> rfl)
    (by
      funext i; dsimp only [EpsNFASystem.pullback, compileMul]
      cases finAddEquiv _ _ i <;> rfl)

private theorem pullback_compileStar {α β : Type*} (f : β → α) (s : EpsNFASystem α) :
    (compileStar s).pullback f = compileStar (s.pullback f) := by
  cases s
  exact epsNFA_eq_of_fields
    (by
      funext i; dsimp only [EpsNFASystem.pullback, compileStar]
      cases finAddEquiv _ _ i <;> rfl)
    (by
      funext i j; dsimp only [EpsNFASystem.pullback, compileStar]
      cases finAddEquiv _ _ i <;> cases finAddEquiv _ _ j <;> rfl)
    (by
      funext b i j; dsimp only [EpsNFASystem.pullback, compileStar]
      cases finAddEquiv _ _ i <;> cases finAddEquiv _ _ j <;> rfl)
    (by
      funext i; dsimp only [EpsNFASystem.pullback, compileStar]
      cases finAddEquiv _ _ i <;> rfl)

private theorem compileExpr_pullback {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : β → α) (hf : Function.Injective f) (r : KARegExp β) :
    (compileExpr (r.map f)).pullback f = compileExpr r := by
  induction r with
  | zero => rfl
  | one => rfl
  | sym a =>
    dsimp [KARegExp.map, compileExpr, compileSym, EpsNFASystem.pullback]
    congr 1
    funext b i j
    simp [hf.eq_iff]
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [KARegExp.map, compileExpr]
    rw [pullback_compileAdd, ih₁, ih₂]
  | mul r₁ r₂ ih₁ ih₂ =>
    simp only [KARegExp.map, compileExpr]
    rw [pullback_compileMul, ih₁, ih₂]
  | star r ih =>
    simp only [KARegExp.map, compileExpr]
    rw [pullback_compileStar, ih]

/-- `maskAccept nfa (maskEvalFrom nfa (maskStart nfa) w)` decides membership in `e.lang`
whenever `nfa = elimEps (compileExpr e)`. -/
theorem maskAccept_compile_iff {α : Type u} [DecidableEq α] (e : KARegExp α) (w : List α) :
    maskAccept (elimEps (compileExpr e))
      (maskEvalFrom (elimEps (compileExpr e)) (maskStart (elimEps (compileExpr e))) w) = true ↔
    w ∈ e.lang := by
  let nfa := elimEps (compileExpr e)
  let S : List α := e.symList ++ w
  let e' : KARegExp {a : α // a ∈ S} := e.restrictTo S (fun a ha => List.mem_append_left _ ha)
  have hmap : e'.map Subtype.val = e := KARegExp.map_val_restrictTo S e _
  let w' : List {a : α // a ∈ S} := w.attach.map fun ⟨a, ha⟩ => ⟨a, List.mem_append_right _ ha⟩
  have hw'_map : w'.map Subtype.val = w := by
    simp [w', List.map_map, Function.comp_def]
  let nfa' : NFASystem {a : α // a ∈ S} :=
    { n := nfa.n
      u := nfa.u
      A := fun a => nfa.A a.val
      v := nfa.v }
  have hnfa_eq : nfa' = elimEps (compileExpr e') := by
    have hpb := compileExpr_pullback (Subtype.val : {a : α // a ∈ S} → α) Subtype.val_injective e'
    rw [hmap] at hpb
    rw [← hpb]
    rfl
  have heval_eq : ∀ (m : Fin (2 ^ nfa.n)) (u : List {a : α // a ∈ S}),
      maskEvalFrom nfa' m u = maskEvalFrom nfa m (u.map Subtype.val) := by
    intro m u
    induction u generalizing m with
    | nil => rfl
    | cons a us ih => exact ih _
  have hmem' : maskAccept nfa' (maskEvalFrom nfa' (maskStart nfa') w') = true ↔ w' ∈ e'.lang := by
    rw [maskAccept_eq, maskToFinset_evalFrom, maskToFinset_start]
    change w' ∈ (determinizeNFA nfa').lang ↔ w' ∈ e'.lang
    rw [hnfa_eq, ← (determinizeNFA (elimEps (compileExpr e'))).val_langKA,
      kozen94_determinization_bisim_equiv, kozen94_eps_elimination_equiv,
      kozen94_expr_to_automaton_equiv]
    rfl
  rw [heval_eq, hw'_map] at hmem'
  have hinj : Function.Injective (List.map (Subtype.val : {a : α // a ∈ S} → α)) :=
    List.map_injective_iff.mpr Subtype.val_injective
  have hlang_iff : w' ∈ e'.lang ↔ w ∈ e.lang := by
    rw [← hmap, KARegExp.lang_map]
    constructor
    · intro hw; exact ⟨w', hw, hw'_map⟩
    · rintro ⟨u', hu', heq⟩
      have : u' = w' := hinj (heq.trans hw'_map.symm)
      rwa [← this]
  exact hmem'.trans hlang_iff

/-- Add newly discovered states from `succs` into `frontier` while preserving disjointness
from `visited` and deduplication. -/
def enqueueFresh {S : Type*} [DecidableEq S] (visited : List S) :
    List S → List S → List S
  | frontier, [] => frontier
  | frontier, t :: ts =>
    let frontier' := if t ∈ visited ∨ t ∈ frontier then frontier else t :: frontier
    enqueueFresh visited frontier' ts

private theorem mem_enqueueFresh_iff {S : Type*} [DecidableEq S]
    (visited frontier succs : List S) (x : S) :
    x ∈ enqueueFresh visited frontier succs ↔
      x ∈ frontier ∨ (x ∈ succs ∧ x ∉ visited) := by
  induction succs generalizing frontier with
  | nil => simp [enqueueFresh]
  | cons t ts ih =>
    simp only [enqueueFresh, ih]
    by_cases ht : t ∈ visited ∨ t ∈ frontier
    · simp only [ht, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (hx | ⟨hx, hnv⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hnv⟩
      · rintro (hx | ⟨rfl | hx, hnv⟩)
        · exact Or.inl hx
        · rcases ht with hv | hf
          · exact absurd hv hnv
          · exact Or.inl hf
        · exact Or.inr ⟨hx, hnv⟩
    · simp only [ht, ↓reduceIte, List.mem_cons]
      push Not at ht
      constructor
      · rintro ((rfl | hx) | ⟨hx, hnv⟩)
        · exact Or.inr ⟨Or.inl rfl, ht.1⟩
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hnv⟩
      · rintro (hx | ⟨rfl | hx, hnv⟩)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hx, hnv⟩

private theorem enqueueFresh_nodup {S : Type*} [DecidableEq S]
    (visited frontier succs : List S) (hnd : frontier.Nodup) :
    (enqueueFresh visited frontier succs).Nodup := by
  induction succs generalizing frontier with
  | nil => exact hnd
  | cons t ts ih =>
    simp only [enqueueFresh]
    by_cases ht : t ∈ visited ∨ t ∈ frontier
    · simp only [ht, ↓reduceIte]
      exact ih frontier hnd
    · simp only [ht, ↓reduceIte]
      push Not at ht
      exact ih (t :: frontier) (List.nodup_cons.mpr ⟨ht.2, hnd⟩)

private theorem enqueueFresh_disjoint {S : Type*} [DecidableEq S]
    (visited frontier succs : List S) (hdisj : ∀ x ∈ frontier, x ∉ visited) :
    ∀ x ∈ enqueueFresh visited frontier succs, x ∉ visited := by
  intro x hx
  rcases (mem_enqueueFresh_iff visited frontier succs x).mp hx with hf | ⟨_, hnv⟩
  · exact hdisj x hf
  · exact hnv

/-- Fuel-bounded structurally recursive BFS product-automaton equivalence checker over bitmask
powerset states. Matches on `frontier = []` first for immediate kernel termination once all
reachable product states are closed. -/
def bfsProduct {α : Type u} (alph : List α) (nfa₁ nfa₂ : NFASystem α) :
    ℕ → List (Fin (2 ^ nfa₁.n) × Fin (2 ^ nfa₂.n)) →
      List (Fin (2 ^ nfa₁.n) × Fin (2 ^ nfa₂.n)) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, visited, s :: rest =>
    if maskAccept nfa₁ s.1 != maskAccept nfa₂ s.2 then
      false
    else
      let visited' := s :: visited
      let succs := alph.map fun a => (maskStep nfa₁ s.1 a, maskStep nfa₂ s.2 a)
      let frontier' := enqueueFresh visited' rest succs
      bfsProduct alph nfa₁ nfa₂ fuel visited' frontier'

/-- Computable, verified Kozen `KA` equational equivalence decider for arbitrary `[DecidableEq α]`.
Compiles both regular expressions into `ε`-free NFAs and runs a closed-set BFS over reachable
bitmask powerset product states. -/
def decideKAEquiv {α : Type u} [DecidableEq α] (e₁ e₂ : KARegExp α) : Bool :=
  let alph := (e₁.symList ++ e₂.symList).eraseDups
  let nfa₁ := elimEps (compileExpr e₁)
  let nfa₂ := elimEps (compileExpr e₂)
  let start := (maskStart nfa₁, maskStart nfa₂)
  let maxStates := 2 ^ nfa₁.n * 2 ^ nfa₂.n
  bfsProduct alph nfa₁ nfa₂ (maxStates + 1) [] [start]

private theorem bfsProduct_true_invariant {α : Type u} (alph : List α)
    (nfa₁ nfa₂ : NFASystem α) (fuel : ℕ)
    (visited frontier : List (Fin (2 ^ nfa₁.n) × Fin (2 ^ nfa₂.n)))
    (hvis_acc : ∀ s ∈ visited, maskAccept nfa₁ s.1 = maskAccept nfa₂ s.2)
    (hvis_closed : ∀ s ∈ visited, ∀ a ∈ alph,
      (maskStep nfa₁ s.1 a, maskStep nfa₂ s.2 a) ∈ visited ∨
      (maskStep nfa₁ s.1 a, maskStep nfa₂ s.2 a) ∈ frontier)
    (htrue : bfsProduct alph nfa₁ nfa₂ fuel visited frontier = true) :
    ∃ closed : List (Fin (2 ^ nfa₁.n) × Fin (2 ^ nfa₂.n)),
      (∀ s ∈ visited, s ∈ closed) ∧
      (∀ s ∈ frontier, s ∈ closed) ∧
      (∀ s ∈ closed, maskAccept nfa₁ s.1 = maskAccept nfa₂ s.2) ∧
      (∀ s ∈ closed, ∀ a ∈ alph, (maskStep nfa₁ s.1 a, maskStep nfa₂ s.2 a) ∈ closed) := by
  induction fuel generalizing visited frontier with
  | zero =>
    cases frontier with
    | nil =>
      refine ⟨visited, fun _ h => h, fun _ h => (by cases h), hvis_acc, ?_⟩
      intro s hs a ha
      rcases hvis_closed s hs a ha with h | h
      · exact h
      · cases h
    | cons s rest =>
      cases htrue
  | succ fuel ih =>
    cases frontier with
    | nil =>
      refine ⟨visited, fun _ h => h, fun _ h => (by cases h), hvis_acc, ?_⟩
      intro s hs a ha
      rcases hvis_closed s hs a ha with h | h
      · exact h
      · cases h
    | cons s rest =>
      unfold bfsProduct at htrue
      by_cases hacc : maskAccept nfa₁ s.1 != maskAccept nfa₂ s.2
      · simp [hacc] at htrue
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at htrue
        have hacc_eq : maskAccept nfa₁ s.1 = maskAccept nfa₂ s.2 := by
          simpa using hacc
        let visited' := s :: visited
        let succs := alph.map fun a => (maskStep nfa₁ s.1 a, maskStep nfa₂ s.2 a)
        let frontier' := enqueueFresh visited' rest succs
        have hvis'_acc : ∀ t ∈ visited', maskAccept nfa₁ t.1 = maskAccept nfa₂ t.2 := by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hacc_eq
          · exact hvis_acc t ht'
        have hvis'_closed : ∀ t ∈ visited', ∀ a ∈ alph,
            (maskStep nfa₁ t.1 a, maskStep nfa₂ t.2 a) ∈ visited' ∨
            (maskStep nfa₁ t.1 a, maskStep nfa₂ t.2 a) ∈ frontier' := by
          intro t ht a ha
          rcases List.mem_cons.mp ht with rfl | ht'
          · by_cases hmem : (maskStep nfa₁ t.1 a, maskStep nfa₂ t.2 a) ∈ visited'
            · exact Or.inl hmem
            · right
              rw [mem_enqueueFresh_iff]
              exact Or.inr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, hmem⟩
          · rcases hvis_closed t ht' a ha with hv | hf
            · exact Or.inl (List.mem_cons_of_mem s hv)
            · rcases List.mem_cons.mp hf with heq | hr
              · exact Or.inl (heq ▸ List.mem_cons_self)
              · exact Or.inr ((mem_enqueueFresh_iff visited' rest succs _).mpr (Or.inl hr))
        rcases ih visited' frontier' hvis'_acc hvis'_closed htrue with
          ⟨closed, hc_v, hc_f, hc_acc, hc_cl⟩
        refine ⟨closed, ?_, ?_, hc_acc, hc_cl⟩
        · intro t ht; exact hc_v t (List.mem_cons_of_mem s ht)
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | hr
          · exact hc_v t List.mem_cons_self
          · exact hc_f t ((mem_enqueueFresh_iff visited' rest succs t).mpr (Or.inl hr))

private theorem bfsProduct_false_counterexample {α : Type u} (alph : List α)
    (nfa₁ nfa₂ : NFASystem α) (fuel : ℕ)
    (visited frontier : List (Fin (2 ^ nfa₁.n) × Fin (2 ^ nfa₂.n)))
    (hnd_v : visited.Nodup)
    (hnd_f : frontier.Nodup)
    (hdisj : ∀ s ∈ frontier, s ∉ visited)
    (hfuel : 2 ^ nfa₁.n * 2 ^ nfa₂.n < visited.length + fuel)
    (hreach : ∀ s ∈ frontier, ∃ w : List α,
      s = (maskEvalFrom nfa₁ (maskStart nfa₁) w, maskEvalFrom nfa₂ (maskStart nfa₂) w))
    (hfalse : bfsProduct alph nfa₁ nfa₂ fuel visited frontier = false) :
    ∃ w : List α,
      maskAccept nfa₁ (maskEvalFrom nfa₁ (maskStart nfa₁) w) ≠
        maskAccept nfa₂ (maskEvalFrom nfa₂ (maskStart nfa₂) w) := by
  induction fuel generalizing visited frontier with
  | zero =>
    cases frontier with
    | nil => cases hfalse
    | cons s rest =>
      have hnd_v' : (s :: visited).Nodup :=
        List.nodup_cons.mpr ⟨hdisj s List.mem_cons_self, hnd_v⟩
      have hcard : (s :: visited).length ≤ 2 ^ nfa₁.n * 2 ^ nfa₂.n := by
        have hle := hnd_v'.length_le_card
        simpa [Fintype.card_prod, Fintype.card_fin] using hle
      simp only [List.length_cons] at hcard
      omega
  | succ fuel ih =>
    cases frontier with
    | nil => cases hfalse
    | cons s rest =>
      unfold bfsProduct at hfalse
      by_cases hacc : maskAccept nfa₁ s.1 != maskAccept nfa₂ s.2
      · rcases hreach s List.mem_cons_self with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [hw] at hacc
        simpa using hacc
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hfalse
        have hnd_v' : (s :: visited).Nodup :=
          List.nodup_cons.mpr ⟨hdisj s List.mem_cons_self, hnd_v⟩
        let visited' := s :: visited
        let succs := alph.map fun a => (maskStep nfa₁ s.1 a, maskStep nfa₂ s.2 a)
        let frontier' := enqueueFresh visited' rest succs
        have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_f).2
        have hs_not_rest : s ∉ rest := (List.nodup_cons.mp hnd_f).1
        have hdisj_rest : ∀ x ∈ rest, x ∉ visited' := by
          intro x hx hmem
          rcases List.mem_cons.mp hmem with rfl | hv
          · exact hs_not_rest hx
          · exact hdisj x (List.mem_cons_of_mem s hx) hv
        have hreach' : ∀ t ∈ frontier', ∃ w : List α,
            t = (maskEvalFrom nfa₁ (maskStart nfa₁) w, maskEvalFrom nfa₂ (maskStart nfa₂) w) := by
          intro t ht
          rcases (mem_enqueueFresh_iff visited' rest succs t).mp ht with hr | ⟨hsuc, _⟩
          · exact hreach t (List.mem_cons_of_mem s hr)
          · rcases List.mem_map.mp hsuc with ⟨a, _, rfl⟩
            rcases hreach s List.mem_cons_self with ⟨w, hw⟩
            refine ⟨w ++ [a], ?_⟩
            have heval_app : ∀ {nfa : NFASystem α} (m : Fin (2 ^ nfa.n)) (u : List α) (b : α),
                maskEvalFrom nfa m (u ++ [b]) = maskStep nfa (maskEvalFrom nfa m u) b := by
              intro nfa m u b
              induction u generalizing m with
              | nil => rfl
              | cons c cs ihu => exact ihu _
            rw [heval_app, heval_app]
            have h1 : s.1 = maskEvalFrom nfa₁ (maskStart nfa₁) w := congrArg Prod.fst hw
            have h2 : s.2 = maskEvalFrom nfa₂ (maskStart nfa₂) w := congrArg Prod.snd hw
            rw [h1, h2]
        exact ih visited' frontier'
          hnd_v' (enqueueFresh_nodup visited' rest succs hnd_rest)
          (enqueueFresh_disjoint visited' rest succs hdisj_rest)
          (by simp only [visited', List.length_cons]; omega)
          hreach' hfalse

/-- **Soundness & Completeness of `decideKAEquiv` (`decideKAEquiv_iff`):**
`decideKAEquiv e₁ e₂ = true ↔ KADeriv e₁ e₂` for every `[DecidableEq α]`. -/
theorem decideKAEquiv_iff {α : Type u} [DecidableEq α] (e₁ e₂ : KARegExp α) :
    decideKAEquiv e₁ e₂ = true ↔ KADeriv e₁ e₂ := by
  rw [(kozen94_completeness_theorem e₁ e₂).1]
  unfold decideKAEquiv
  let alph := (e₁.symList ++ e₂.symList).eraseDups
  let nfa₁ := elimEps (compileExpr e₁)
  let nfa₂ := elimEps (compileExpr e₂)
  let start := (maskStart nfa₁, maskStart nfa₂)
  let maxStates := 2 ^ nfa₁.n * 2 ^ nfa₂.n
  constructor
  · intro htrue
    rcases bfsProduct_true_invariant alph nfa₁ nfa₂ (maxStates + 1) [] [start]
        (fun _ h => by cases h) (fun _ h => by cases h) htrue with
      ⟨closed, _, hstart, hacc, hcl⟩
    ext w
    by_cases hsub : ∀ a ∈ w, a ∈ alph
    · have hreach : ∀ (u : List α), (∀ a ∈ u, a ∈ alph) →
          (maskEvalFrom nfa₁ (maskStart nfa₁) u, maskEvalFrom nfa₂ (maskStart nfa₂) u) ∈ closed := by
        intro u hu
        induction u using List.reverseRecOn with
        | nil => exact hstart start List.mem_cons_self
        | append_singleton u a ih =>
          have hu' : ∀ b ∈ u, b ∈ alph := fun b hb => hu b (List.mem_append_left _ hb)
          have ha : a ∈ alph := hu a (List.mem_append_right _ List.mem_cons_self)
          have hstep := hcl _ (ih hu') a ha
          have heval_app : ∀ {nfa : NFASystem α} (m : Fin (2 ^ nfa.n)) (u : List α) (b : α),
              maskEvalFrom nfa m (u ++ [b]) = maskStep nfa (maskEvalFrom nfa m u) b := by
            intro nfa m u b
            induction u generalizing m with
            | nil => rfl
            | cons c cs ihu => exact ihu _
          simpa only [heval_app] using hstep
      have hacc_w := hacc _ (hreach w hsub)
      rw [← maskAccept_compile_iff e₁ w, ← maskAccept_compile_iff e₂ w, hacc_w]
    · push Not at hsub
      rcases hsub with ⟨a, haw, hna⟩
      have hna₁ : a ∉ e₁.symList := by
        intro h
        exact hna (List.mem_eraseDups.mpr (List.mem_append_left _ h))
      have hna₂ : a ∉ e₂.symList := by
        intro h
        exact hna (List.mem_eraseDups.mpr (List.mem_append_right _ h))
      constructor
      · intro hw; exact absurd (KARegExp.mem_symList_of_mem_lang hw a haw) hna₁
      · intro hw; exact absurd (KARegExp.mem_symList_of_mem_lang hw a haw) hna₂
  · intro hlang
    cases hres : bfsProduct alph nfa₁ nfa₂ (maxStates + 1) [] [start]
    · exfalso
      rcases bfsProduct_false_counterexample alph nfa₁ nfa₂ (maxStates + 1) [] [start]
          List.nodup_nil (List.nodup_singleton start) (fun _ _ h => by cases h)
          (by simp [maxStates])
          (fun s hs => ⟨[], by rw [List.mem_singleton.mp hs]; rfl⟩)
          hres with ⟨w, hwne⟩
      have h1 : maskAccept nfa₁ (maskEvalFrom nfa₁ (maskStart nfa₁) w) = true ↔ w ∈ e₁.lang :=
        maskAccept_compile_iff e₁ w
      have h2 : maskAccept nfa₂ (maskEvalFrom nfa₂ (maskStart nfa₂) w) = true ↔ w ∈ e₂.lang :=
        maskAccept_compile_iff e₂ w
      have hb : maskAccept nfa₁ (maskEvalFrom nfa₁ (maskStart nfa₁) w) =
          maskAccept nfa₂ (maskEvalFrom nfa₂ (maskStart nfa₂) w) := by
        cases h1v : maskAccept nfa₁ (maskEvalFrom nfa₁ (maskStart nfa₁) w) <;>
          cases h2v : maskAccept nfa₂ (maskEvalFrom nfa₂ (maskStart nfa₂) w) <;>
          simp_all
      exact hwne hb
    · rfl

end ComputableDecider

/-! ## Section 9: Sharpness Witness (Redko 1964 / Conway 1971) & Concrete Witnesses -/

section SharpnessAndWitnesses

/-- A 4-element chain Conway semiring `{zero < one < mid < top}` with `badStar` sending
`zero, one ↦ one` and `mid, top ↦ top`. It satisfies all standard equational Kleene star
identities (unfold, idempotence, denesting, sliding, monotonicity) while refuting Kozen's
quasi-equational induction axioms `star_ind_left` and `star_ind_right` at `a = mid, b = one,
x = mid`. -/
inductive FourChainConway : Type where
  -- Additive zero `0`.
  | zero : FourChainConway
  -- Multiplicative identity `1`.
  | one : FourChainConway
  -- Idempotent intermediate element `e` with `1 < e < ∞` and `e * e = e`.
  | mid : FourChainConway
  -- Top absorbing element `∞`.
  | top : FourChainConway
  deriving DecidableEq, Repr

namespace FourChainConway

instance : Fintype FourChainConway where
  elems := {zero, one, mid, top}
  complete x := by cases x <;> simp

/-- Join addition `max` on the chain `zero < one < mid < top`. -/
def fadd : FourChainConway → FourChainConway → FourChainConway
  | zero, y => y
  | x, zero => x
  | one, y => y
  | x, one => x
  | mid, mid => mid
  | _, top => top
  | top, _ => top

/-- Multiplication on `FourChainConway`: `zero` annihilates, `one` is unit, `mid * mid = mid`,
and `top` absorbs all nonzero elements. -/
def fmul : FourChainConway → FourChainConway → FourChainConway
  | zero, _ => zero
  | _, zero => zero
  | one, y => y
  | x, one => x
  | mid, mid => mid
  | _, top => top
  | top, _ => top

/-- Non-least Conway star sending `zero, one ↦ one` and `mid, top ↦ top`. -/
def badStar : FourChainConway → FourChainConway
  | zero => one
  | one => one
  | mid => top
  | top => top

instance : Zero FourChainConway := ⟨zero⟩
instance : One FourChainConway := ⟨one⟩
instance : Add FourChainConway := ⟨fadd⟩
instance : Mul FourChainConway := ⟨fmul⟩

instance : Semiring FourChainConway where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  add_comm := by decide
  mul_assoc := by decide
  zero_mul := by decide
  mul_zero := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- `FourChainConway` is an idempotent semiring satisfying left/right unfold equations,
`0⋆ = 1`, `1⋆ = 1`, `a⋆⋆ = a⋆`, `a⋆ * a⋆ = a⋆`, denesting, sliding, and monotonicity. -/
theorem satisfies_conway_equational_identities :
    (∀ a : FourChainConway, a + a = a) ∧
    (∀ a : FourChainConway, 1 + a * badStar a = badStar a) ∧
    (∀ a : FourChainConway, 1 + badStar a * a = badStar a) ∧
    (badStar 0 = 1) ∧
    (badStar 1 = 1) ∧
    (∀ a : FourChainConway, badStar (badStar a) = badStar a) ∧
    (∀ a : FourChainConway, badStar a * badStar a = badStar a) ∧
    (∀ a b : FourChainConway, badStar (a + b) = badStar a * badStar (b * badStar a)) ∧
    (∀ a b : FourChainConway, a * badStar (b * a) = badStar (a * b) * a) ∧
    (∀ a b : FourChainConway, a + b = b → badStar a + badStar b = badStar b) := by
  decide

/-- `FourChainConway` refutes BOTH Kozen quasi-equational induction axioms `star_ind_left` and
`star_ind_right` at `a = mid, b = one, x = mid`. -/
theorem refutes_kozen_star_induction :
    (¬ ∀ a b x : FourChainConway,
      (b + a * x) + x = x → (badStar a * b) + x = x) ∧
    (¬ ∀ a b x : FourChainConway,
      (b + x * a) + x = x → (b * badStar a) + x = x) := by
  constructor
  · intro h
    have hfail := h mid one mid rfl
    cases hfail
  · intro h
    have hfail := h mid one mid rfl
    cases hfail

end FourChainConway

/-- Concrete `KADeriv` witness: Denesting `(a + b)⋆ = a⋆ · (b · a⋆)⋆`. -/
theorem kaDeriv_denest_witness {α : Type u} (a b : α) :
    KADeriv (.star (.add (.sym a) (.sym b)))
      (.mul (.star (.sym a)) (.star (.mul (.sym b) (.star (.sym a))))) := by
  rw [kaDeriv_iff_forall_kleeneAlg]
  intro K _ _ σ
  exact star_denest (σ a) (σ b)

/-- Concrete `KADeriv` witness: Sliding `a · (b · a)⋆ = (a · b)⋆ · a`. -/
theorem kaDeriv_slide_witness {α : Type u} (a b : α) :
    KADeriv (.mul (.sym a) (.star (.mul (.sym b) (.sym a))))
      (.mul (.star (.mul (.sym a) (.sym b))) (.sym a)) := by
  rw [kaDeriv_iff_forall_kleeneAlg]
  intro K _ _ σ
  exact star_slide (σ a) (σ b)

/-- Concrete `KADeriv` witness: Product-of-stars `(a⋆ · b⋆)⋆ = (a + b)⋆`. -/
theorem kaDeriv_star_mul_star_witness {α : Type u} (a b : α) :
    KADeriv (.star (.mul (.star (.sym a)) (.star (.sym b))))
      (.star (.add (.sym a) (.sym b))) := by
  rw [kaDeriv_iff_forall_kleeneAlg]
  intro K _ _ σ
  exact star_mul_star_star (σ a) (σ b)

/-- **Flagship Theorem 2 (`kozen94_decidability_and_sharpness_witnesses`):**
Bundles:
1. Decidability of `KADeriv` via `decideKAEquiv`,
2. Separation of Kozen's quasi-equational induction axioms from equational star axioms via
   `FourChainConway` (Redko 1964 / Conway 1971),
3. Universal `KleeneAlg` validity of `1 + a * x ≤ₖ x → a⋆ ≤ₖ x`, and
4. Kernel-verified `decideKAEquiv` positive and negative evaluations (pure kernel reduction). -/
theorem kozen94_decidability_and_sharpness_witnesses :
    (∀ (e₁ e₂ : KARegExp Bool), decideKAEquiv e₁ e₂ = true ↔ KADeriv e₁ e₂) ∧
    (∀ (K : Type) [Semiring K] [KleeneAlg K] (a x : K), 1 + a * x ≤ₖ x → a⋆ ≤ₖ x) ∧
    (¬ ∀ a b x : FourChainConway,
      (b + a * x) + x = x → (FourChainConway.badStar a * b) + x = x) ∧
    (decideKAEquiv
      (.star (.add (.sym false) (.sym true)))
      (.mul (.star (.sym false)) (.star (.mul (.sym true) (.star (.sym false))))) = true) ∧
    (decideKAEquiv
      (.mul (.sym false) (.star (.mul (.sym true) (.sym false))))
      (.mul (.star (.mul (.sym false) (.sym true))) (.sym false)) = true) ∧
    (decideKAEquiv
      (.star (.mul (.star (.sym false)) (.star (.sym true))))
      (.star (.add (.sym false) (.sym true))) = true) ∧
    (decideKAEquiv (.sym false) (.sym true) = false) := by
  refine ⟨fun e₁ e₂ => decideKAEquiv_iff e₁ e₂,
    fun K _ _ a x h => by simpa only [mul_one] using KleeneAlg.star_ind_left a 1 x h,
    FourChainConway.refutes_kozen_star_induction.1,
    ?_, ?_, ?_, ?_⟩
  · exact (decideKAEquiv_iff _ _).mpr (kaDeriv_denest_witness false true)
  · exact (decideKAEquiv_iff _ _).mpr (kaDeriv_slide_witness false true)
  · exact (decideKAEquiv_iff _ _).mpr (kaDeriv_star_mul_star_witness false true)
  · cases h : decideKAEquiv (.sym false) (.sym true)
    · rfl
    · exfalso
      have hl : (KARegExp.sym false).lang = (KARegExp.sym true).lang :=
        (kozen94_completeness_theorem _ _).1.mp ((decideKAEquiv_iff _ _).mp h)
      have hmem : [false] ∈ (KARegExp.sym true).lang := hl ▸ Set.mem_singleton [false]
      simp at hmem

/-- Pure kernel-reduction evaluation witness: `decideKAEquiv (.sym false) (.sym false) = true`
and `decideKAEquiv (.sym false) (.sym true) = false` proved directly by `rfl`. -/
theorem decideKAEquiv_kernel_eval_witness :
    decideKAEquiv (.sym false) (.sym false) = true ∧
    decideKAEquiv (.sym false) (.sym true) = false := by
  exact ⟨rfl, rfl⟩

end SharpnessAndWitnesses

end PNP.Kozen94CompletenessTheorem
