import Foundation.FirstOrder.Tarski.Elementary
import Foundation.FirstOrder.LJ.Basic
import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness
import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Standard-Natural-Number Root Semantics and Heyting Arithmetic (`PNP.StandardRoot`)

This module defines the repository's explicit object-language presentation of
first-order Heyting Arithmetic (`Heyting : Theoryᵢ ℒₒᵣ`) and proves soundness
with respect to a two-level Kripke-style ("star") model whose root is the
standard natural numbers `Nat` placed below an arbitrary family of classical
first-order Peano Arithmetic (`Peano`) leaves:

1. **Classical leaf semantics (`Truth`, `truth_sound`):** Every intuitionistic
   formula `Semiformulaᵢ L ξ n` has a faithful classical reading
   (`classicalReading`, keeping `→` classical rather than double-negating it),
   and every sequent derivation in Foundation's intuitionistic calculus `LJ`
   is sound in any classical `Tarski.Structure`.
2. **Standard-root forcing (`Forces`, `sound`, `theory_sound`):** At the root,
   existential witnesses are standard natural numbers `k : Nat`, while
   implications and universal quantifiers require both root preservation and
   classical truth across all future leaves (including nonstandard elements in
   each leaf model `M i`). This directly yields `doubleNegation_of_all_leaves`
   and `no_exists_of_counterleaves` without appealing to cut-elimination.
3. **Explicit Heyting Arithmetic (`Heyting`, `heyting_sound`):** `Heyting`
   consists of the faithful intuitionistic readings of `PeanoMinus` together
   with full universally closed induction (`∀¹* boundedSuccInd A`) for every
   intuitionistic arithmetic formula with arbitrary parameters. Every axiom of
   `Heyting` is forced at the standard root below any family of `Peano` models,
   giving `heyting_sound`.

**Scope boundary.** Formulas and terms are genuine Foundation syntax (including
function symbols); this module neither postulates soundness of `HA` nor
conflates object-level `Heyting` provability with Lean `Prop` truth.
-/

namespace PNP.StandardRoot

open FFL FFL.FirstOrder
open scoped FFL.FirstOrder

variable {L : Language} {ξ : Type*} {n : Nat}

/-! ## Classical Reading and Terminal-Leaf Soundness -/

/-- Interpret an intuitionistic first-order formula `Semiformulaᵢ` as a
classical `Semiformula`, preserving implication directly rather than applying a
double-negation translation. -/
def classicalReading {n : Nat} : Semiformulaᵢ L ξ n → Semiformula L ξ n
  | .falsum => ⊥
  | .rel r ts => .rel r ts
  | .and A B => classicalReading A ⋏ classicalReading B
  | .or A B => classicalReading A ⋎ classicalReading B
  | .imp A B => classicalReading A 🡒 classicalReading B
  | .all A => ∀¹ classicalReading A
  | .exs A => ∃¹ classicalReading A

/-- `classicalReading` commutes with every first-order term/variable rewrite `ω`. -/
theorem classicalReading_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformulaᵢ L ξ₁ n₁) :
    classicalReading (ω ▹ A) = ω ▹ classicalReading A := by
  induction A using Semiformulaᵢ.rec' generalizing n₂ <;>
    simp [classicalReading, Semiformulaᵢ.rew_rel, Function.comp_def, *]

section ClassicalLeaves

variable {V : Type*} [Tarski.Structure L V]

/-- Classical Tarski truth of an intuitionistic formula `A` in structure `V`
under bound-variable valuation `bv` and free-variable valuation `fv`. -/
def Truth (bv : Fin n → V) (fv : ξ → V) (A : Semiformulaᵢ L ξ n) : Prop :=
  (classicalReading A).Eval bv fv

/-- Classical leaf truth of `⊥` is `False`. -/
@[simp] theorem truth_falsum (bv : Fin n → V) (fv : ξ → V) :
    Truth bv fv (⊥ : Semiformulaᵢ L ξ n) ↔ False := Iff.rfl

/-- Classical leaf truth distributes over conjunction `⋏`. -/
@[simp] theorem truth_and (bv : Fin n → V) (fv : ξ → V)
    (A B : Semiformulaᵢ L ξ n) :
    Truth bv fv (A ⋏ B) ↔ Truth bv fv A ∧ Truth bv fv B := Iff.rfl

/-- Classical leaf truth distributes over disjunction `⋎`. -/
@[simp] theorem truth_or (bv : Fin n → V) (fv : ξ → V)
    (A B : Semiformulaᵢ L ξ n) :
    Truth bv fv (A ⋎ B) ↔ Truth bv fv A ∨ Truth bv fv B := Iff.rfl

/-- Classical leaf truth evaluates intuitionistic implication `🡒` as classical
implication. -/
@[simp] theorem truth_imp (bv : Fin n → V) (fv : ξ → V)
    (A B : Semiformulaᵢ L ξ n) :
    Truth bv fv (A 🡒 B) ↔ (Truth bv fv A → Truth bv fv B) := by
  simp [Truth, classicalReading]

/-- Classical leaf truth evaluates `∀¹ A` over all elements `x : V`. -/
@[simp] theorem truth_all (bv : Fin n → V) (fv : ξ → V)
    (A : Semiformulaᵢ L ξ (n + 1)) :
    Truth bv fv (∀¹ A) ↔ ∀ x, Truth (x :> bv) fv A := Iff.rfl

/-- Classical leaf truth evaluates `∃¹ A` over elements `x : V`. -/
@[simp] theorem truth_exs (bv : Fin n → V) (fv : ξ → V)
    (A : Semiformulaᵢ L ξ (n + 1)) :
    Truth bv fv (∃¹ A) ↔ ∃ x, Truth (x :> bv) fv A := Iff.rfl

/-- Substitution/rewriting lemma for classical leaf `Truth`. -/
theorem truth_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformulaᵢ L ξ₁ n₁)
    (bv : Fin n₂ → V) (fv : ξ₂ → V) :
    Truth bv fv (ω ▹ A) ↔
      Truth (fun x => (ω #x).val bv fv) (fun x => (ω &x).val bv fv) A := by
  simp only [Truth, classicalReading_rew, Semiformula.eval_rew]
  rfl

/-- Shifting free variables in `A` cancels prepending an unused value `x` to `fv`. -/
@[simp] theorem truth_shift (A : Semipropositionᵢ L n)
    (bv : Fin n → V) (fv : Nat → V) (x : V) :
    Truth bv (x :>ₙ fv) (Rewriting.shift A) ↔ Truth bv fv A := by
  simp [Rewriting.shift, truth_rew]

/-- Replacing the last bound variable with free variable `0` evaluates using `x`
when `fv` is extended to `x :>ₙ fv`. -/
@[simp] theorem truth_free (A : Semipropositionᵢ L (n + 1))
    (bv : Fin n → V) (fv : Nat → V) (x : V) :
    Truth bv (x :>ₙ fv) (Rewriting.free A) ↔ Truth (bv <: x) fv A := by
  have hb : (fun j => (Rew.free #j : Semiterm L Nat n).val bv (x :>ₙ fv)) =
      (bv <: x) := by
    funext j
    cases j using Fin.lastCases <;> simp
  simp [Rewriting.free, truth_rew, hb]

/-- Single-term substitution lemma for `Truth`. -/
@[simp] theorem truth_subst (A : Semiformulaᵢ L ξ 1)
    (bv : Fin n → V) (fv : ξ → V) (t : Semiterm L ξ n) :
    Truth bv fv (A/[t]) ↔ Truth ![t.val bv fv] fv A := by
  simp [Rewriting.subst, truth_rew, Matrix.constant_eq_singleton]

/-- Classical truth of an `LJ.Head` succedent (`none` = empty succedent `False`,
`some A` = `Truth ![] fv A`). -/
def TruthHead (fv : Nat → V) : LJ.Head L → Prop
  | none => False
  | some A => Truth ![] fv A

/-- Soundness of Foundation's intuitionistic sequent calculus `LJ` in any
classical `Tarski.Structure`, including quantifier rules with arbitrary
first-order terms. -/
theorem truth_sound {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    (d : Γ ⊢ᴸᴶ¹ Ξ) → (fv : Nat → V) →
      (∀ A ∈ Γ, Truth ![] fv A) → TruthHead fv Ξ
  | .identity _ _, _, hΓ => hΓ _ (by simp)
  | .cut dA d, fv, hΓ => by
      obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
      exact truth_sound d fv <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa [TruthHead] using truth_sound dA fv hΓ⟩
  | .contraction d, fv, hΓ =>
      truth_sound d fv (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, and_self] using hΓ)
  | .weakening d, fv, hΓ =>
      truth_sound d fv fun A hA => hΓ A (Multiset.mem_add.mpr (Or.inl hA))
  | .weakeningRight d, fv, hΓ => (truth_sound d fv hΓ).elim
  | .verum, _, _ => by simp [TruthHead, Semiformulaᵢ.verum_def]
  | .falsum, fv, hΓ => (truth_falsum ![] fv).mp (hΓ ⊥ (by simp))
  | .positiveImply d, fv, hΓ => by
      apply (truth_imp _ _ _ _).mpr
      intro hA
      exact truth_sound d fv (Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hA⟩)
  | .negativeImply dA dB, fv, hΓ => by
      obtain ⟨⟨hΓ, hΔ⟩, hi⟩ :=
        (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom] using hΓ)
      exact truth_sound dB fv <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using (truth_imp _ _ _ _).mp hi (truth_sound dA fv hΓ)⟩
  | .positiveAnd dA dB, fv, hΓ => ⟨truth_sound dA fv hΓ, truth_sound dB fv hΓ⟩
  | .negativeAnd d, fv, hΓ =>
      truth_sound d fv (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, truth_and] using hΓ)
  | .positiveOrLeft d, fv, hΓ => Or.inl (truth_sound d fv hΓ)
  | .positiveOrRight d, fv, hΓ => Or.inr (truth_sound d fv hΓ)
  | .negativeOr dA dB, fv, hΓ => by
      obtain ⟨hΓ, hA | hB⟩ :=
        (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, truth_or] using hΓ)
      · exact truth_sound dA fv (Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hA⟩)
      · exact truth_sound dB fv (Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hB⟩)
  | .positiveForall d, fv, hΓ => by
      apply (truth_all _ _ _).mpr
      intro x
      have hd := truth_sound d (x :>ₙ fv) (fun A hA => by
        obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hA
        simpa using hΓ B hB)
      simpa [TruthHead] using hd
  | .negativeForall (φ := A) (t := t) d, fv, hΓ => by
      have hA := (truth_all _ _ _).mp (hΓ (∀¹ A) (by simp)) (t.val ![] fv)
      exact truth_sound d fv (by
        simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, truth_subst] using
          And.intro (fun B hB => hΓ B (by simp [hB])) hA)
  | .positiveExists (φ := A) (t := t) d, fv, hΓ => by
      exact (truth_exs _ _ _).mpr ⟨t.val ![] fv,
        (truth_subst A ![] fv t).mp (truth_sound d fv hΓ)⟩
  | .negativeExists (φ := A) (Ξ := Ξ) d, fv, hΓ => by
      obtain ⟨x, hx⟩ := (truth_exs _ _ _).mp (hΓ (∃¹ A) (by simp))
      have hd := truth_sound d (x :>ₙ fv) (fun B hB => by
        obtain hB | hB := Multiset.mem_add.mp hB
        · obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
          simpa using hΓ C (by simp [hC])
        · have : B = Rewriting.free A := by simpa using hB
          simpa [this] using hx)
      cases Ξ with
      | none => exact hd
      | some B => simpa [TruthHead, LJ.Head.shift] using hd

end ClassicalLeaves

/-! ## Star-Model Standard-Root Forcing and `LJ` Soundness -/

section Star

variable [Tarski.Structure L Nat]
variable {I : Type*} (M : I → Tarski.Struc L)
variable (embed : ∀ i, Nat →ₛ[L] M i)

/-- Structure homomorphisms `embed i : Nat →ₛ[L] M i` preserve the values of
all first-order terms, including nested function-symbol applications. -/
theorem term_transport (i : I) (bv : Fin n → Nat) (fv : ξ → Nat)
    (t : Semiterm L ξ n) :
    embed i (t.val bv fv) = t.val (embed i ∘ bv) (embed i ∘ fv) :=
  Tarski.Structure.HomClass.val_term (embed i) bv fv t

/-- Classical truth of `A` at terminal leaf `M i` under the embedded standard
valuations `embed i ∘ bv` and `embed i ∘ fv`. -/
def leaf (i : I) (bv : Fin n → Nat) (fv : ξ → Nat)
    (A : Semiformulaᵢ L ξ n) : Prop :=
  (classicalReading A).Eval (embed i ∘ bv) (embed i ∘ fv)

/-- Leaf truth interprets implication classically. -/
theorem leaf_imp (i : I) (bv : Fin n → Nat) (fv : ξ → Nat)
    (A B : Semiformulaᵢ L ξ n) :
    leaf M embed i bv fv (A 🡒 B) ↔
      (leaf M embed i bv fv A → leaf M embed i bv fv B) := by
  simp [leaf, classicalReading]

/-- Rewriting lemma for `leaf`, transporting term evaluations from `Nat` into
leaf `M i` via `term_transport`. -/
theorem leaf_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat}
    (i : I) (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformulaᵢ L ξ₁ n₁)
    (bv : Fin n₂ → Nat) (fv : ξ₂ → Nat) :
    leaf M embed i bv fv (ω ▹ A) ↔
      leaf M embed i (fun x => (ω #x).val bv fv)
        (fun x => (ω &x).val bv fv) A := by
  have hb : Semiterm.val (embed i ∘ bv) (embed i ∘ fv) ∘ ω ∘ Semiterm.bvar =
      embed i ∘ (fun x => (ω #x).val bv fv) :=
    funext (fun x => (term_transport M embed i bv fv (ω #x)).symm)
  have hf : Semiterm.val (embed i ∘ bv) (embed i ∘ fv) ∘ ω ∘ Semiterm.fvar =
      embed i ∘ (fun x => (ω &x).val bv fv) :=
    funext (fun x => (term_transport M embed i bv fv (ω &x)).symm)
  simp only [leaf, classicalReading_rew, Semiformula.eval_rew, hb, hf]

/-- Standard-root forcing over a star Kripke frame whose root domain is `Nat`
and whose terminal leaves are `M i`. Existential witnesses at the root must be
standard natural numbers, whereas implications and universal quantifiers also
check classical truth at every leaf (quantifying over all elements of `M i`,
including nonstandard ones). -/
def Forces {n : Nat} (bv : Fin n → Nat) (fv : ξ → Nat) : Semiformulaᵢ L ξ n → Prop
  | .falsum => False
  | .rel r ts => Tarski.Structure.rel r (fun j => (ts j).val bv fv)
  | .and A B => Forces bv fv A ∧ Forces bv fv B
  | .or A B => Forces bv fv A ∨ Forces bv fv B
  | .imp A B => (Forces bv fv A → Forces bv fv B) ∧
      ∀ i, leaf M embed i bv fv (.imp A B)
  | .all A => (∀ k : Nat, Forces (k :> bv) fv A) ∧
      ∀ i, leaf M embed i bv fv (.all A)
  | .exs A => ∃ k : Nat, Forces (k :> bv) fv A

/-- General rewriting/substitution lemma for standard-root `Forces`. -/
theorem forces_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformulaᵢ L ξ₁ n₁)
    (bv : Fin n₂ → Nat) (fv : ξ₂ → Nat) :
    Forces M embed bv fv (ω ▹ A) ↔
      Forces M embed (fun x => (ω #x).val bv fv)
        (fun x => (ω &x).val bv fv) A := by
  induction A using Semiformulaᵢ.rec' generalizing n₂ with
  | hRel r ts =>
      simp only [Semiformulaᵢ.rew_rel, Forces, Semiterm.val_rew]
      rfl
  | hFalsum => rfl
  | hAnd A B ihA ihB => simp [Forces, ihA, ihB]
  | hOr A B ihA ihB => simp [Forces, ihA, ihB]
  | hImp A B ihA ihB =>
      change ((Forces M embed bv fv (ω ▹ A) → Forces M embed bv fv (ω ▹ B)) ∧
        ∀ i, leaf M embed i bv fv (ω ▹ (A 🡒 B))) ↔ _
      rw [ihA, ihB]
      simp only [leaf_rew, Forces]
      rfl
  | hAll A ih =>
      have hb (x : Nat) :
          (fun j => (ω.q #j).val (x :> bv) fv) =
            (x :> fun j => (ω #j).val bv fv) := by
        funext j
        cases j using Fin.cases <;> simp
      have hf (x : Nat) :
          (fun j => (ω.q &j).val (x :> bv) fv) =
            (fun j => (ω &j).val bv fv) := by simp
      change ((∀ x : Nat, Forces M embed (x :> bv) fv (ω.q ▹ A)) ∧
        ∀ i, leaf M embed i bv fv (ω ▹ (∀¹ A))) ↔ _
      simp only [Forces, ih, hb, hf, leaf_rew]
      rfl
  | hExs A ih =>
      have hb (x : Nat) :
          (fun j => (ω.q #j).val (x :> bv) fv) =
            (x :> fun j => (ω #j).val bv fv) := by
        funext j
        cases j using Fin.cases <;> simp
      have hf (x : Nat) :
          (fun j => (ω.q &j).val (x :> bv) fv) =
            (fun j => (ω &j).val bv fv) := by simp
      change (∃ x : Nat, Forces M embed (x :> bv) fv (ω.q ▹ A)) ↔ _
      simp only [Forces, ih, hb, hf]

/-- Shifting free variables in `A` cancels prepending an unused `x` to `fv` under
root forcing. -/
@[simp] theorem forces_shift (A : Semipropositionᵢ L n)
    (bv : Fin n → Nat) (fv : Nat → Nat) (x : Nat) :
    Forces M embed bv (x :>ₙ fv) (Rewriting.shift A) ↔ Forces M embed bv fv A := by
  simp [Rewriting.shift, forces_rew]

/-- Replacing the last bound variable with free variable `0` evaluates at `x`
under root forcing when `fv` is extended to `x :>ₙ fv`. -/
@[simp] theorem forces_free (A : Semipropositionᵢ L (n + 1))
    (bv : Fin n → Nat) (fv : Nat → Nat) (x : Nat) :
    Forces M embed bv (x :>ₙ fv) (Rewriting.free A) ↔ Forces M embed (bv <: x) fv A := by
  have hb : (fun j => (Rew.free #j : Semiterm L Nat n).val bv (x :>ₙ fv)) =
      (bv <: x) := by
    funext j
    cases j using Fin.lastCases <;> simp
  simp [Rewriting.free, forces_rew, hb]

/-- Single-term substitution lemma for standard-root `Forces`. -/
@[simp] theorem forces_subst (A : Semiformulaᵢ L ξ 1)
    (bv : Fin n → Nat) (fv : ξ → Nat) (t : Semiterm L ξ n) :
    Forces M embed bv fv (A/[t]) ↔ Forces M embed ![t.val bv fv] fv A := by
  simp [Rewriting.subst, forces_rew, Matrix.constant_eq_singleton]

/-- Embedding a sentence with no free variables into free-variable context `Nat`
preserves root forcing. -/
@[simp] theorem forces_emb (A : Semisentenceᵢ L n)
    (bv : Fin n → Nat) (fv : Nat → Nat) :
    Forces M embed bv fv (Rewriting.emb A) ↔ Forces M embed bv Empty.elim A := by
  simp [Rewriting.emb, forces_rew, Empty.eq_elim]

/-- Kripke monotonicity: every formula forced at the standard root holds
classically at every terminal leaf `M i`. -/
theorem persistence (A : Semiformulaᵢ L ξ n) (bv : Fin n → Nat)
    (fv : ξ → Nat) : Forces M embed bv fv A → ∀ i, leaf M embed i bv fv A := by
  induction A using Semiformulaᵢ.rec' with
  | hRel r ts =>
      intro h i
      have hr := Tarski.Structure.HomClass.rel (embed i) r
        (fun j => (ts j).val bv fv) h
      have hv : (fun j => (ts j).val (embed i ∘ bv) (embed i ∘ fv)) =
          embed i ∘ (fun j => (ts j).val bv fv) :=
        funext (fun j => (term_transport M embed i bv fv (ts j)).symm)
      change Tarski.Structure.rel r (fun j =>
        (ts j).val (embed i ∘ bv) (embed i ∘ fv))
      rw [hv]
      exact hr
  | hFalsum => exact False.elim
  | hAnd A B ihA ihB =>
      rintro ⟨hA, hB⟩ i
      exact ⟨ihA bv hA i, ihB bv hB i⟩
  | hOr A B ihA ihB =>
      rintro (hA | hB) i
      · exact Or.inl (ihA bv hA i)
      · exact Or.inr (ihB bv hB i)
  | hImp A B ihA ihB => exact fun h i => h.2 i
  | hAll A ih => exact fun h i => h.2 i
  | hExs A ih =>
      rintro ⟨k, hk⟩ i
      have hv : (embed i ∘ (k :> bv)) = (embed i k :> embed i ∘ bv) := by
        funext j
        cases j using Fin.cases <;> rfl
      simp only [leaf, classicalReading, Semiformula.eval_ex]
      exact ⟨embed i k, by simpa only [leaf, hv] using ih (k :> bv) hk i⟩

/-- If `A` holds at every leaf in a nonempty family `I`, then its double
negation `∼∼A` is forced at the root. Nonemptiness of `I` is essential: a single
leaf prevents `∼A` from being forced at the root even when `A` is not forced. -/
theorem doubleNegation_of_all_leaves [Nonempty I]
    (A : Semiformulaᵢ L ξ n) (bv : Fin n → Nat) (fv : ξ → Nat)
    (h : ∀ i, leaf M embed i bv fv A) : Forces M embed bv fv (∼∼A) := by
  constructor
  · intro hn
    obtain ⟨i⟩ := ‹Nonempty I›
    have hi := persistence M embed (∼A) bv fv hn i
    have hi' : ¬leaf M embed i bv fv A := by
      simpa [leaf, classicalReading, Semiformulaᵢ.neg_def] using hi
    exact hi' (h i)
  · intro i
    simpa [leaf, classicalReading, Semiformulaᵢ.neg_def] using h i

/-- Witness-obstruction lemma: if every standard numeral `k : Nat` has a leaf
`counterleaf k` falsifying `A(k)`, then `∃¹ A` is not forced at the root. -/
theorem no_exists_of_counterleaves (A : Semiformulaᵢ L ξ 1)
    (fv : ξ → Nat) (counterleaf : Nat → I)
    (h : ∀ k, ¬leaf M embed (counterleaf k) ![k] fv A) :
    ¬Forces M embed ![] fv (∃¹ A) := by
  rintro ⟨k, hk⟩
  exact h k (persistence M embed A ![k] fv hk (counterleaf k))

/-- Standard-root forcing of an `LJ.Head` succedent. -/
def ForcesHead (fv : Nat → Nat) : LJ.Head L → Prop
  | none => False
  | some A => Forces M embed ![] fv A

/-- Soundness of Foundation's `LJ` calculus at the standard root, proved by
structural induction on derivations. The leaf obligations for `positiveImply`
and `positiveForall` are discharged via `truth_sound` and `persistence`. -/
theorem sound {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    (d : Γ ⊢ᴸᴶ¹ Ξ) → (fv : Nat → Nat) →
      (∀ A ∈ Γ, Forces M embed ![] fv A) → ForcesHead M embed fv Ξ
  | .identity _ _, _, hΓ => hΓ _ (by simp)
  | .cut dA d, fv, hΓ => by
      obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
      exact sound d fv <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa [ForcesHead] using sound dA fv hΓ⟩
  | .contraction d, fv, hΓ =>
      sound d fv (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, and_self] using hΓ)
  | .weakening d, fv, hΓ =>
      sound d fv fun A hA => hΓ A (Multiset.mem_add.mpr (Or.inl hA))
  | .weakeningRight d, fv, hΓ => (sound d fv hΓ).elim
  | .verum, _, _ => by
      simp [ForcesHead, Forces, leaf, classicalReading]
  | .falsum, _, hΓ => hΓ ⊥ (by simp)
  | .positiveImply d, fv, hΓ => by
      constructor
      · intro hA
        exact sound d fv (Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hA⟩)
      · intro i
        have hd := truth_sound (V := M i) (.positiveImply d) (embed i ∘ fv) (fun A hA => by
          simpa [Truth, leaf, Matrix.empty_eq] using persistence M embed A ![] fv (hΓ A hA) i)
        simpa [TruthHead, Truth, leaf, classicalReading, Matrix.empty_eq] using hd
  | .negativeImply dA dB, fv, hΓ => by
      obtain ⟨⟨hΓ, hΔ⟩, hi⟩ :=
        (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom] using hΓ)
      exact sound dB fv <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using hi.1 (sound dA fv hΓ)⟩
  | .positiveAnd dA dB, fv, hΓ => ⟨sound dA fv hΓ, sound dB fv hΓ⟩
  | .negativeAnd d, fv, hΓ =>
      sound d fv (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, Forces] using hΓ)
  | .positiveOrLeft d, fv, hΓ => Or.inl (sound d fv hΓ)
  | .positiveOrRight d, fv, hΓ => Or.inr (sound d fv hΓ)
  | .negativeOr dA dB, fv, hΓ => by
      obtain ⟨hΓ, hA | hB⟩ :=
        (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, Forces] using hΓ)
      · exact sound dA fv (Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hA⟩)
      · exact sound dB fv (Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hB⟩)
  | .positiveForall d, fv, hΓ => by
      constructor
      · intro x
        have hd := sound d (x :>ₙ fv) (fun A hA => by
          obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hA
          simpa using hΓ B hB)
        simpa [ForcesHead] using hd
      · intro i
        have hd := truth_sound (V := M i) (.positiveForall d) (embed i ∘ fv) (fun A hA => by
          simpa [Truth, leaf, Matrix.empty_eq] using persistence M embed A ![] fv (hΓ A hA) i)
        simpa [TruthHead, Truth, leaf, classicalReading, Matrix.empty_eq] using hd
  | .negativeForall (φ := A) (t := t) d, fv, hΓ => by
      have hA := (hΓ (∀¹ A) (by simp)).1 (t.val ![] fv)
      exact sound d fv (by
        simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, forces_subst] using
          And.intro (fun B hB => hΓ B (by simp [hB])) hA)
  | .positiveExists (φ := A) (t := t) d, fv, hΓ =>
      ⟨t.val ![] fv, (forces_subst M embed A ![] fv t).mp (sound d fv hΓ)⟩
  | .negativeExists (φ := A) (Ξ := Ξ) d, fv, hΓ => by
      obtain ⟨x, hx⟩ := hΓ (∃¹ A) (by simp)
      have hd := sound d (x :>ₙ fv) (fun B hB => by
        obtain hB | hB := Multiset.mem_add.mp hB
        · obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
          simpa using hΓ C (by simp [hC])
        · have : B = Rewriting.free A := by simpa using hB
          simpa [this] using hx)
      cases Ξ with
      | none => exact hd
      | some B => simpa [ForcesHead, LJ.Head.shift] using hd

/-- Soundness for any intuitionistic theory `T`: if every sentence in `T` is
forced at the standard root, then every `T.Proof A` forces `A` at the root. -/
theorem theory_sound {T : Theoryᵢ L} {A : Sentenceᵢ L}
    (hT : ∀ B ∈ T, Forces M embed ![] Empty.elim B) (d : T.Proof A) :
    Forces M embed ![] Empty.elim A := by
  have hd := sound M embed d.derivation (fun _ => 0) (fun B hB => by
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
    simpa using hT C (d.axioms_mem C hC))
  simpa [ForcesHead] using hd

end Star

/-! ## Open-Parameter Arithmetic Induction at the Standard Root -/

section ArithmeticInduction

open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Curried successor induction formula `A(0) → (∀ x, A(x) → A(x + 1)) → ∀ x, A(x)`
in intuitionistic arithmetic syntax, allowing free parameters in `A`. -/
def succInd (A : Semipropositionᵢ ℒₒᵣ 1) : Propositionᵢ ℒₒᵣ :=
  A/[‘0’] 🡒 ((∀¹ (A 🡒 A/[‘#0 + 1’])) 🡒 ∀¹ A)

/-- Classical `Peano` models validate successor induction for the classical
reading of every intuitionistic arithmetic formula `A` with parameters `fv`. -/
theorem classical_induction {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* Peano] (A : Semipropositionᵢ ℒₒᵣ 1) (fv : Nat → V) :
    Truth ![0] fv A →
      (∀ x : V, Truth ![x] fv A → Truth ![x + 1] fv A) →
      ∀ x : V, Truth ![x] fv A := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  intro hzero hstep x
  exact InductionScheme.succ_induction
    (C := Set.univ) (P := fun x : V => Truth ![x] fv A)
    ⟨fv, classicalReading A, by trivial, fun _ => Iff.rfl⟩ hzero hstep x

/-- Every `Peano` model satisfies `succInd A` classically. -/
theorem truth_succInd {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* Peano] (A : Semipropositionᵢ ℒₒᵣ 1) (fv : Nat → V) :
    Truth ![] fv (succInd A) := by
  simpa [succInd, truth_imp, truth_all, truth_subst] using classical_induction A fv

variable {I : Type*} (V : I → Type*) [∀ i, ORingStructure (V i)]
variable [∀ i, (V i)↓[ℒₒᵣ] ⊧* Peano]

/-- View an indexed family of `Peano` models `V i` as classical `ℒₒᵣ` leaves. -/
abbrev arithmeticLeaves : I → Tarski.Struc ℒₒᵣ := fun i => (V i)↓[ℒₒᵣ]

/-- Canonical initial homomorphisms embedding `Nat` into each `Peano` leaf via
`natCastEmbedding`. -/
def arithmeticEmbeddings : ∀ i, Nat →ₛ[ℒₒᵣ] arithmeticLeaves V i :=
  fun i => (natCastEmbedding (V i)).toHom

/-- The standard root forces every open-parameter induction instance `succInd A`:
standard numbers are handled by Lean's `Nat` induction, while future (possibly
nonstandard) elements are handled by classical `Peano` induction in each leaf. -/
theorem forces_succInd (A : Semipropositionᵢ ℒₒᵣ 1) (fv : Nat → Nat) :
    Forces (arithmeticLeaves V) (arithmeticEmbeddings V) ![] fv (succInd A) := by
  let M := arithmeticLeaves V
  let e := arithmeticEmbeddings V
  have hleaf : ∀ i, leaf M e i ![] fv (succInd A) := by
    intro i
    simpa [leaf, Truth, Matrix.empty_eq] using
      truth_succInd (V := V i) A (e i ∘ fv)
  constructor
  · intro hzero
    have hleafStep : ∀ i, leaf M e i ![] fv ((∀¹ (A 🡒 A/[‘#0 + 1’])) 🡒 ∀¹ A) := by
      intro i
      have hz := persistence M e (A/[‘0’]) ![] fv hzero i
      have hi := hleaf i
      exact (leaf_imp M e i ![] fv (A/[‘0’])
        ((∀¹ (A 🡒 A/[‘#0 + 1’])) 🡒 ∀¹ A)).mp hi hz
    constructor
    · intro hstep
      constructor
      · intro n
        induction n with
        | zero => simpa using hzero
        | succ n ih =>
            have hs := (hstep.1 n).1 ih
            simpa using hs
      · intro i
        have hs := persistence M e (∀¹ (A 🡒 A/[‘#0 + 1’])) ![] fv hstep i
        have hi := hleafStep i
        exact (leaf_imp M e i ![] fv (∀¹ (A 🡒 A/[‘#0 + 1’])) (∀¹ A)).mp hi hs
    · exact hleafStep
  · exact hleaf

end ArithmeticInduction

/-! ## Faithful Intuitionistic Reading of Classical Base Axioms -/

section BaseAxioms

/-- Faithful intuitionistic translation of Foundation's negation-normal-form
classical syntax (`Semiformula`), mapping negated relation atoms `.nrel r ts`
to intuitionistic negations `∼(.rel r ts)`. -/
def intuitionisticReading {n : Nat} : Semiformula L ξ n → Semiformulaᵢ L ξ n
  | .rel r ts => .rel r ts
  | .nrel r ts => ∼(.rel r ts)
  | .verum => ⊤
  | .falsum => ⊥
  | .and A B => intuitionisticReading A ⋏ intuitionisticReading B
  | .or A B => intuitionisticReading A ⋎ intuitionisticReading B
  | .all A => ∀¹ intuitionisticReading A
  | .exs A => ∃¹ intuitionisticReading A

/-- Classical leaf truth of `intuitionisticReading A` agrees identically with
ordinary Tarski evaluation of `A`. -/
theorem reading_truth {V : Type*} [Tarski.Structure L V]
    (A : Semiformula L ξ n) (bv : Fin n → V) (fv : ξ → V) :
    Truth bv fv (intuitionisticReading A) ↔ A.Eval bv fv := by
  induction A using Semiformula.rec' with
  | hrel => rfl
  | hnrel => simp [Truth, intuitionisticReading, classicalReading, Semiformulaᵢ.neg_def]
  | hverum => simp [Truth, intuitionisticReading, classicalReading, Semiformulaᵢ.verum_def]
  | hfalsum => rfl
  | hand A B ihA ihB => simpa [intuitionisticReading] using and_congr (ihA bv) (ihB bv)
  | hor A B ihA ihB => simpa [intuitionisticReading] using or_congr (ihA bv) (ihB bv)
  | hall A ih =>
      simp only [intuitionisticReading, truth_all, Semiformula.eval_all]
      constructor
      · intro h x
        exact (ih (x :> bv)).mp (h x)
      · intro h x
        exact (ih (x :> bv)).mpr (h x)
  | hexs A ih => simpa [intuitionisticReading] using exists_congr (fun x => ih (x :> bv))

/-- Decidable syntactic predicate recognizing classical formulas containing no
universal quantifiers (`∀`). -/
def existentialMatrix {n : Nat} : Semiformula L ξ n → Bool
  | .and A B => existentialMatrix A && existentialMatrix B
  | .or A B => existentialMatrix A && existentialMatrix B
  | .all _ => false
  | .exs A => existentialMatrix A
  | _ => true

/-- Decidable syntactic predicate recognizing `∀*`-prefixed existential-matrix
formulas (`∀¹ ... ∀¹ M` where `existentialMatrix M = true`). -/
def universalExistential {n : Nat} : Semiformula L ξ n → Bool
  | .all A => universalExistential A
  | A => existentialMatrix A

variable [Tarski.Structure L Nat]
variable {I : Type*} (M : I → Tarski.Struc L)
variable (emb : ∀ i, Nat ↪ₛ[L] M i)

/-- Under a structure embedding `emb i`, quantifier-free (`A.Open`) formulas
have the same truth value in `Nat` and at leaf `M i`. -/
theorem leaf_reading_open (i : I) (A : Semiformula L ξ n) (hA : A.Open)
    (bv : Fin n → Nat) (fv : ξ → Nat) :
    leaf M (fun i => (emb i).toHom) i bv fv (intuitionisticReading A) ↔ A.Eval bv fv := by
  have hr := reading_truth A (emb i ∘ bv) (emb i ∘ fv)
  have ha := Semiformula.eval_hom_iff_of_open (emb i) hA (e₁ := bv) (ε₁ := fv)
  exact hr.trans ha.symm

/-- Every `existentialMatrix` formula true in `Nat` is forced at the standard
root. Structure embeddings (`↪ₛ[L]`, not merely homomorphisms) are essential
here so negated atomic relations `.nrel` are preserved upward to every leaf. -/
theorem force_existential_matrix (A : Semiformula L ξ n)
    (bv : Fin n → Nat) (fv : ξ → Nat) (hA : existentialMatrix A = true)
    (ht : A.Eval bv fv) :
    Forces M (fun i => (emb i).toHom) bv fv (intuitionisticReading A) := by
  induction A using Semiformula.rec' with
  | hrel => exact ht
  | hnrel r ts =>
      constructor
      · exact ht
      · intro i
        exact (leaf_reading_open M emb i (.nrel r ts) (by simp) bv fv).mpr ht
  | hverum =>
      constructor
      · exact False.elim
      · intro i
        exact (leaf_reading_open M emb i ⊤ (by simp) bv fv).mpr ht
  | hfalsum => exact ht.elim
  | hand A B ihA ihB =>
      have ⟨ha, hb⟩ : existentialMatrix A = true ∧ existentialMatrix B = true := by
        simpa [existentialMatrix] using hA
      exact ⟨ihA bv ha ht.1, ihB bv hb ht.2⟩
  | hor A B ihA ihB =>
      have ⟨ha, hb⟩ : existentialMatrix A = true ∧ existentialMatrix B = true := by
        simpa [existentialMatrix] using hA
      obtain ht | ht := ht
      · exact Or.inl (ihA bv ha ht)
      · exact Or.inr (ihB bv hb ht)
  | hall => simp [existentialMatrix] at hA
  | hexs A ih =>
      obtain ⟨k, hk⟩ := (Semiformula.eval_ex).mp ht
      exact ⟨k, ih (k :> bv) hA hk⟩

/-- Every `universalExistential` formula true both in `Nat` and classically at
every leaf `M i` is forced at the standard root. -/
theorem force_universal_existential (A : Semiformula L ξ n)
    (bv : Fin n → Nat) (fv : ξ → Nat) (hA : universalExistential A = true)
    (ht : A.Eval bv fv)
    (hleaf : ∀ i, A.Eval (emb i ∘ bv) (emb i ∘ fv)) :
    Forces M (fun i => (emb i).toHom) bv fv (intuitionisticReading A) := by
  induction A using Semiformula.rec' with
  | hall A ih =>
      constructor
      · intro k
        apply ih (k :> bv) hA ((Semiformula.eval_all).mp ht k)
        intro i
        have hv : emb i ∘ (k :> bv) = (emb i k :> emb i ∘ bv) := by
          funext j
          cases j using Fin.cases <;> rfl
        simpa only [hv] using (Semiformula.eval_all).mp (hleaf i) (emb i k)
      · intro i
        exact (reading_truth (∀¹ A) (emb i ∘ bv) (emb i ∘ fv)).mpr (hleaf i)
  | hrel | hnrel | hverum | hfalsum | hand | hor | hexs =>
      exact force_existential_matrix M emb _ bv fv hA ht

end BaseAxioms

section ArithmeticBase

open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Every axiom in Foundation's `PeanoMinus` (including equality reflexivity,
symmetry, transitivity, and function/relation congruence) satisfies
`universalExistential`. -/
theorem peanoMinus_universalExistential {A : ArithmeticSentence}
    (hA : A ∈ PeanoMinus) : universalExistential A = true := by
  cases hA with
  | equal A h =>
      cases h with
      | refl => decide
      | symm => decide
      | trans => decide
      | funcExt f => cases f <;> decide
      | relExt r => cases r <;> decide
  | addZero | addAssoc | addComm | addEqOfLt | zeroLe | zeroLtOne | oneLeOfZeroLt |
      addLtAdd | mulZero | mulOne | mulAssoc | mulComm | mulLtMul | distr |
      ltIrrefl | ltTrans | ltTri => decide

variable {I : Type*} (V : I → Type*) [∀ i, ORingStructure (V i)]
variable [∀ i, (V i)↓[ℒₒᵣ] ⊧* Peano]

/-- Every faithful intuitionistic reading of a `PeanoMinus` axiom is forced at
the standard root below any family of `Peano` leaves. -/
theorem forces_peanoMinus {A : ArithmeticSentence} (hA : A ∈ PeanoMinus) :
    Forces (arithmeticLeaves V) (arithmeticEmbeddings V) ![] Empty.elim
      (intuitionisticReading A) := by
  apply force_universal_existential (arithmeticLeaves V)
    (fun i => natCastEmbedding (V i)) A ![] Empty.elim
    (peanoMinus_universalExistential hA)
  · have h := Theory.models (T := PeanoMinus) Nat hA
    simpa [models_iff] using h
  · intro i
    have h := Theory.models (T := PeanoMinus) (V i) hA
    simpa [models_iff, Matrix.empty_eq, Empty.eq_elim] using h

end ArithmeticBase

/-! ## Closed-Parameter Induction and Explicit Heyting Arithmetic -/

section ClosedInduction

open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Rewrite converting the `n` trailing bound parameter variables of an
`(n + 1)`-ary semisentence into free variables `&0, ..., &(n - 1)` while
keeping `#0` as the induction variable. -/
def parametersFree (n : Nat) : Rew ℒₒᵣ Empty (n + 1) Nat 1 :=
  Rew.bind (#0 :> fun i : Fin n => &(i.val)) Empty.elim

/-- Extend a finite parameter tuple `bv : Fin n → V` to a total `Nat → V`
free-variable assignment, padding out-of-range indices with `0`. -/
def parameterValues {V : Type*} [Zero V] (bv : Fin n → V) : Nat → V :=
  fun k => if h : k < n then bv ⟨k, h⟩ else 0

/-- Evaluating `parametersFree n ▹ classicalReading A` at `![x]` and
`parameterValues bv` agrees with `Truth (x :> bv) Empty.elim A`. -/
theorem parametersFree_eval {V : Type*} [ORingStructure V]
    (A : Semisentenceᵢ ℒₒᵣ (n + 1)) (bv : Fin n → V) (x : V) :
    (parametersFree n ▹ classicalReading A).Eval ![x] (parameterValues bv) ↔
      Truth (x :> bv) Empty.elim A := by
  have hb : Semiterm.val ![x] (parameterValues bv) ∘ parametersFree n ∘ Semiterm.bvar =
      (x :> bv) := by
    funext j
    cases j using Fin.cases <;> simp [parametersFree, parameterValues, Function.comp_def]
  have hf : Semiterm.val ![x] (parameterValues bv) ∘ parametersFree n ∘ Semiterm.fvar =
      (Empty.elim : Empty → V) := by
    funext j
    exact Empty.elim j
  simp only [Semiformula.eval_rew, hb, hf, Truth]

/-- Classical `Peano` induction for a semisentence `A` whose `n` parameters are
held as bound variables `bv` rather than free variables. -/
theorem classical_induction_bounded {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* Peano] (A : Semisentenceᵢ ℒₒᵣ (n + 1)) (bv : Fin n → V) :
    Truth (0 :> bv) Empty.elim A →
      (∀ x : V, Truth (x :> bv) Empty.elim A → Truth ((x + 1) :> bv) Empty.elim A) →
      ∀ x : V, Truth (x :> bv) Empty.elim A := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  intro hzero hstep x
  exact InductionScheme.succ_induction (C := Set.univ)
    (P := fun x : V => Truth (x :> bv) Empty.elim A)
    ⟨parameterValues bv, parametersFree n ▹ classicalReading A, by trivial,
      fun y => (parametersFree_eval A bv y).symm⟩ hzero hstep x

/-- Substitution vector instantiating `#0 ↦ 0` while preserving `n` bound
parameter variables `#0..#(n - 1)` in place. -/
def atZero (n : Nat) : Fin (n + 1) → ClosedSemiterm ℒₒᵣ n :=
  ‘0’ :> Semiterm.bvar

/-- Substitution vector instantiating `#0 ↦ #0 + 1` while shifting the `n`
bound parameter variables past the quantifier `#0`. -/
def atSuccessor (n : Nat) : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (n + 1) :=
  ‘#0 + 1’ :> fun i => #i.succ

/-- Induction formula for an `(n + 1)`-ary semisentence `A`, leaving its `n`
parameters as bound variables ready to be universally closed by `∀¹*`. -/
def boundedSuccInd (A : Semisentenceᵢ ℒₒᵣ (n + 1)) : Semisentenceᵢ ℒₒᵣ n :=
  (A ⇜ atZero n) 🡒 ((∀¹ (A 🡒 (A ⇜ atSuccessor n))) 🡒 ∀¹ A)

/-- Evaluation of the substitution vector `atZero n` under valuation `bv`. -/
theorem atZero_val {V : Type*} [ORingStructure V] (bv : Fin n → V) :
    (fun j => (atZero n j).val bv Empty.elim) = (0 :> bv) := by
  funext j
  cases j using Fin.cases <;> simp [atZero]

/-- Evaluation of the substitution vector `atSuccessor n` under `x :> bv`. -/
theorem atSuccessor_val {V : Type*} [ORingStructure V] (bv : Fin n → V) (x : V) :
    (fun j => (atSuccessor n j).val (x :> bv) Empty.elim) = ((x + 1) :> bv) := by
  funext j
  cases j using Fin.cases <;> simp [atSuccessor]

/-- Simultaneous substitution lemma (`A ⇜ ts`) for classical leaf `Truth`. -/
theorem truth_substs {V : Type*} [Tarski.Structure L V] {k : Nat}
    (A : Semiformulaᵢ L ξ k) (bv : Fin n → V) (fv : ξ → V)
    (ts : Fin k → Semiterm L ξ n) :
    Truth bv fv (A ⇜ ts) ↔ Truth (fun j => (ts j).val bv fv) fv A := by
  simp [Rewriting.subst, truth_rew]

/-- Simultaneous substitution lemma (`A ⇜ ts`) for standard-root `Forces`. -/
theorem forces_substs [Tarski.Structure L Nat] {I : Type*}
    (M : I → Tarski.Struc L) (embed : ∀ i, Nat →ₛ[L] M i) {k : Nat}
    (A : Semiformulaᵢ L ξ k) (bv : Fin n → Nat) (fv : ξ → Nat)
    (ts : Fin k → Semiterm L ξ n) :
    Forces M embed bv fv (A ⇜ ts) ↔
      Forces M embed (fun j => (ts j).val bv fv) fv A := by
  simp [Rewriting.subst, forces_rew]

/-- Every `Peano` model satisfies `boundedSuccInd A` classically for every
parameter valuation `bv : Fin n → V`. -/
theorem truth_boundedSuccInd {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* Peano] (A : Semisentenceᵢ ℒₒᵣ (n + 1)) (bv : Fin n → V) :
    Truth bv Empty.elim (boundedSuccInd A) := by
  simpa [boundedSuccInd, truth_substs, atZero_val, atSuccessor_val] using
    classical_induction_bounded A bv

variable {I : Type*} (V : I → Type*) [∀ i, ORingStructure (V i)]
variable [∀ i, (V i)↓[ℒₒᵣ] ⊧* Peano]

/-- The standard root forces `boundedSuccInd A` for every standard parameter
tuple `bv : Fin n → Nat` below any family of `Peano` leaves. -/
theorem forces_boundedSuccInd (A : Semisentenceᵢ ℒₒᵣ (n + 1)) (bv : Fin n → Nat) :
    Forces (arithmeticLeaves V) (arithmeticEmbeddings V) bv Empty.elim (boundedSuccInd A) := by
  let M := arithmeticLeaves V
  let e := arithmeticEmbeddings V
  have hleaf : ∀ i, leaf M e i bv Empty.elim (boundedSuccInd A) := by
    intro i
    simpa [leaf, Truth, Empty.eq_elim] using
      truth_boundedSuccInd (V := V i) A (e i ∘ bv)
  constructor
  · intro hzero
    have hleafStep : ∀ i, leaf M e i bv Empty.elim
        ((∀¹ (A 🡒 (A ⇜ atSuccessor n))) 🡒 ∀¹ A) := by
      intro i
      exact (leaf_imp M e i bv Empty.elim _ _).mp (hleaf i)
        (persistence M e (A ⇜ atZero n) bv Empty.elim hzero i)
    constructor
    · intro hstep
      constructor
      · intro k
        induction k with
        | zero => simpa [forces_substs, atZero_val] using hzero
        | succ k ih =>
            have hs := (hstep.1 k).1 ih
            simpa [forces_substs, atSuccessor_val] using hs
      · intro i
        exact (leaf_imp M e i bv Empty.elim _ _).mp (hleafStep i)
          (persistence M e (∀¹ (A 🡒 (A ⇜ atSuccessor n))) bv Empty.elim hstep i)
    · exact hleafStep
  · exact hleaf

end ClosedInduction

/-- `classicalReading` commutes with universal closure `∀¹*`. -/
@[simp] theorem classicalReading_allClosure (A : Semiformulaᵢ L ξ n) :
    classicalReading (∀¹* A) = ∀¹* classicalReading A := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [allClosure_succ, classicalReading] using ih (∀¹ A)

/-- Introduction rule for forcing a universal closure `∀¹* A` at the root:
requires forcing `A` for all standard tuples `bv : Fin n → Nat` AND classical
truth of `A` for all (including nonstandard) tuples `bv : Fin n → M i` in every
leaf `M i`. -/
theorem forces_allClosure [Tarski.Structure L Nat] {I : Type*}
    (M : I → Tarski.Struc L) (embed : ∀ i, Nat →ₛ[L] M i)
    (A : Semiformulaᵢ L ξ n) (fv : ξ → Nat)
    (hroot : ∀ bv, Forces M embed bv fv A)
    (hleaf : ∀ i (bv : Fin n → M i), Truth bv (embed i ∘ fv) A) :
    Forces M embed ![] fv (∀¹* A) := by
  induction n with
  | zero => simpa using hroot ![]
  | succ n ih =>
      rw [allClosure_succ]
      apply ih (∀¹ A)
      · intro bv
        constructor
        · intro x
          exact hroot (x :> bv)
        · intro i
          change ∀ x : M i, Truth (x :> (embed i ∘ bv)) (embed i ∘ fv) A
          exact fun x => hleaf i _
      · intro i bv
        change ∀ x : M i, Truth (x :> bv) (embed i ∘ fv) A
        exact fun x => hleaf i _

section HeytingArithmetic

open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Explicit first-order Heyting Arithmetic (`HA`) as an object-language set of
sentences: the faithful intuitionistic readings of Foundation's `PeanoMinus`
base axioms together with full universally closed induction (`∀¹* boundedSuccInd A`)
for every intuitionistic arithmetic formula `A` with arbitrary parameters. -/
def Heyting : Theoryᵢ ℒₒᵣ :=
  (intuitionisticReading '' PeanoMinus) ∪
    {ψ | ∃ n : Nat, ∃ A : Semisentenceᵢ ℒₒᵣ (n + 1), ψ = ∀¹* boundedSuccInd A}

variable {I : Type*} (V : I → Type*) [∀ i, ORingStructure (V i)]
variable [∀ i, (V i)↓[ℒₒᵣ] ⊧* Peano]

/-- Every universally closed induction axiom `∀¹* boundedSuccInd A` is forced
at the standard root below any family of `Peano` leaves. -/
theorem forces_closed_induction (A : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    Forces (arithmeticLeaves V) (arithmeticEmbeddings V) ![] Empty.elim
      (∀¹* boundedSuccInd A) := by
  apply forces_allClosure
  · exact forces_boundedSuccInd V A
  · intro i bv
    simpa [Empty.eq_elim] using truth_boundedSuccInd (V := V i) A bv

/-- Every axiom of `Heyting` is forced at the standard natural-number root
below an arbitrary family of classical `Peano` models. -/
theorem forces_heyting {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ Heyting) :
    Forces (arithmeticLeaves V) (arithmeticEmbeddings V) ![] Empty.elim A := by
  rcases hA with ⟨B, hB, rfl⟩ | ⟨n, B, rfl⟩
  · exact forces_peanoMinus V hB
  · exact forces_closed_induction V B

/-- Soundness of explicit `Heyting` arithmetic in the star model: every
sentence provable in `Heyting` is forced at the standard natural-number root
below any family of `Peano` models `V`. -/
theorem heyting_sound {A : Sentenceᵢ ℒₒᵣ} (d : Heyting.Proof A) :
    Forces (arithmeticLeaves V) (arithmeticEmbeddings V) ![] Empty.elim A :=
  theory_sound _ _ (fun _ hA => forces_heyting V hA) d

end HeytingArithmetic

end PNP.StandardRoot
