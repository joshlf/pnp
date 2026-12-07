import PNP.WordNormalization

/-!
# Normalized-Input Versus Word-Guarded Certificates (`PNP.WordCertificates`)

This module establishes exact internal `Peano` equivalences between two ways of
specifying solver correctness over arbitrary arithmetic-model inputs:

1. **All-input certificates on a normalized evaluation relation:**
   `certificate (normalizedRelation R) A`, where `normalizedRelation R` feeds
   `norm x` (from `PNP.WordNormalization`) to the evaluator graph `R`.
2. **Word-guarded certificates on the raw relation:**
   `guardedCertificate R A` (and `guardedFamilyCertificate R G`), which quantify
   only over valid binary HFS words satisfying `wordDef x`.

Main results:
- `pa_guarded_certificate`: for any language `A` provably invariant under
  normalization (`Peano ⊢ normalizationInvariant A`), `Peano` proves
  `certificate (normalizedRelation R) A w ↔ guardedCertificate R A w` for all `w`.
- `pa_guarded_family_certificate`, `pa_guarded_switched_certificate`,
  `pa_guarded_boundedSwitched_certificate`: discharges `normalizationInvariant`
  for raw pattern families (`family B`) as well as their `switched` and
  `boundedSwitched` variants.
- `pa_family_word`, `pa_family_empty`: internal `Peano` facts that pattern-
  family elements are always valid binary words and never the empty word `0`.

**Scope boundary:** These theorems are purely logical equivalences between
certificate predicates; they do not erase or absorb any computational cost of
normalizing an input inside a machine.
-/
set_option linter.unusedSimpArgs false
namespace PNP.WordCertificates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.WordNormalization PNP.LanguageTransport PNP.PatternLanguage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Composes a ternary evaluator graph `R(w, x, b)` with total input
normalization `normDef y x`, retaining argument order `(w, x, b)`. -/
def normalizedRelation (R : ArithmeticSemisentence 3) : ArithmeticSemisentence 3 :=
  “w x b. ∃ y, !normDef.val y x ∧ !R w y b”

/-- Word-guarded correctness certificate: `w` decides `A` under `R` on every
valid binary HFS word `x` (`wordDef x`). -/
def guardedCertificate (R : ArithmeticSemisentence 3) (A : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 1 :=
  “w. ∀ x, !wordDef.val x → ((!A x → !R w x 1) ∧ (¬!A x → !R w x 0))”

/-- Parameterized word-guarded certificate: `w` decides the `p`-th language
`G p` under `R` on every valid binary HFS word `x`. -/
def guardedFamilyCertificate (R : ArithmeticSemisentence 3) (G : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 2 :=
  “p w. ∀ x, !wordDef.val x → ((!G p x → !R w x 1) ∧ (¬!G p x → !R w x 0))”

/-- Sentence asserting that predicate `A` is invariant under total word
normalization (`normDef y x → (A y ↔ A x)`). -/
def normalizationInvariant (A : ArithmeticSemisentence 1) : ArithmeticSentence :=
  “∀ x y, !normDef.val y x → (!A y ↔ !A x)”

/-- Semantic evaluation of `normalizedRelation R` in any model `V ⊧* 𝗜𝚺₁`. -/
@[simp] theorem normalizedRelation_eval (R : ArithmeticSemisentence 3) (w x b : V) :
    (normalizedRelation R).Evalb ![w,x,b] ↔ R.Evalb ![w,norm x,b] := by
  simp [normalizedRelation, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- Semantic evaluation of an unguarded `certificate R A` in any `ORingStructure V`. -/
@[simp] theorem certificate_eval (R : ArithmeticSemisentence 3)
    (A : ArithmeticSemisentence 1) (w : V) :
    (certificate R A).Evalb ![w] ↔ ∀ x : V,
      (A.Evalb ![x] → R.Evalb ![w,x,1]) ∧ (¬A.Evalb ![x] → R.Evalb ![w,x,0]) := by
  simp [certificate, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three,
    Matrix.constant_eq_singleton]

/-- Semantic evaluation of `guardedCertificate R A` in any model `V ⊧* 𝗜𝚺₁`. -/
@[simp] theorem guardedCertificate_eval (R : ArithmeticSemisentence 3)
    (A : ArithmeticSemisentence 1) (w : V) :
    (guardedCertificate R A).Evalb ![w] ↔ ∀ x : V, Word x →
      (A.Evalb ![x] → R.Evalb ![w,x,1]) ∧ (¬A.Evalb ![x] → R.Evalb ![w,x,0]) := by
  simp [guardedCertificate, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three,
    Matrix.constant_eq_singleton]

private theorem guard_equivalence (P : V → Prop) (R : V → V → Prop)
    (hn : ∀ x, P (norm x) ↔ P x) :
    (∀ x, (P x → R (norm x) 1) ∧ (¬P x → R (norm x) 0)) ↔
      ∀ x, Word x → (P x → R x 1) ∧ (¬P x → R x 0) := by
  constructor
  · intro h x hx
    simpa only [norm_of_word hx] using h x
  · intro h x
    have hh := h (norm x) (word_norm x)
    simpa only [hn] using hh

/-- Whenever `Peano` proves `normalizationInvariant A`, `Peano` proves that
all-input certification for `normalizedRelation R` is equivalent to
word-guarded certification for `R`. -/
theorem pa_guarded_certificate (R : ArithmeticSemisentence 3)
    (A : ArithmeticSemisentence 1) (hA : Peano ⊢ normalizationInvariant A) :
    Peano ⊢ (“∀ w, (!(certificate (normalizedRelation R) A) w ↔
      !(guardedCertificate R A) w)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  have ha := Theory.Proof.sound hA (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have hn : ∀ x : M, A.Evalb ![norm x] ↔ A.Evalb ![x] := by
    simpa [models_iff, normalizationInvariant, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
      Matrix.constant_eq_singleton] using ha
  suffices h : ∀ w : M, (certificate (normalizedRelation R) A).Evalb ![w] ↔
      (guardedCertificate R A).Evalb ![w] by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.constant_eq_singleton] using h
  intro w
  simpa using guard_equivalence (fun x => A.Evalb ![x])
    (fun x b => R.Evalb ![w,x,b]) hn

/-- Family-level equivalence in `Peano`: for any pattern family `family B`,
all-input certification under `normalizedRelation R` is equivalent to
word-guarded certification under `R`, with no extra `Word` guard in `family B`. -/
theorem pa_guarded_family_certificate (R : ArithmeticSemisentence 3)
    (B : ArithmeticSemisentence 2) : Peano ⊢ (“∀ p w,
      (!(familyCertificate (normalizedRelation R) (family B)) p w ↔
       !(guardedFamilyCertificate R (family B)) p w)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p w : M,
      (∀ x, ((family B).Evalb ![p,x] → R.Evalb ![w,norm x,1]) ∧
        (¬(family B).Evalb ![p,x] → R.Evalb ![w,norm x,0])) ↔
      ∀ x, Word x → ((family B).Evalb ![p,x] → R.Evalb ![w,x,1]) ∧
        (¬(family B).Evalb ![p,x] → R.Evalb ![w,x,0]) by
    simpa [models_iff, familyCertificate, guardedFamilyCertificate,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three] using h
  intro p w
  exact guard_equivalence (fun x => (family B).Evalb ![p,x])
    (fun x b => R.Evalb ![w,x,b]) (family_norm B p)

/-- Model-level normalization invariance for `switched (family B)`. -/
@[simp] theorem switched_family_norm (B : ArithmeticSemisentence 2) (x : V) :
    (switched (family B)).Evalb ![norm x] ↔ (switched (family B)).Evalb ![x] := by
  simp [switched, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_two,
    Matrix.constant_eq_singleton, family_norm, -family_eval]
  change (∃ p, (PNP.FiniteObstruction.leastProof.sigma.val).Evalb ![p] ∧
    (family B).Evalb ![p,norm x]) ↔
    ∃ p, (PNP.FiniteObstruction.leastProof.sigma.val).Evalb ![p] ∧ (family B).Evalb ![p,x]
  exact exists_congr fun p => and_congr_right fun _ => family_norm B p x

/-- Model-level normalization invariance for `boundedSwitched (family B)`:
malformed codes fail membership and normalize to `0`, which also fails
membership by `family_empty`. -/
@[simp] theorem boundedSwitched_family_norm (B : ArithmeticSemisentence 2) (x : V) :
    (boundedSwitched (family B)).Evalb ![norm x] ↔
      (boundedSwitched (family B)).Evalb ![x] := by
  classical
  by_cases hx : Word x
  · rw [norm_of_word hx]
  · have hempty := family_empty (V := V) B
    have hbad : ∀ p : V, ¬(family B).Evalb ![p,x] := fun _ h => hx (family_word B h)
    simp [boundedSwitched, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_two,
      Matrix.constant_eq_singleton, norm_of_not_word hx, hempty, hbad, -family_eval]
    change (∃ p ≤ lh (0 : V), (PNP.FiniteObstruction.leastProof.sigma.val).Evalb ![p] ∧
      (family B).Evalb ![p,0]) ↔
      ∃ p ≤ lh x, (PNP.FiniteObstruction.leastProof.sigma.val).Evalb ![p] ∧ (family B).Evalb ![p,x]
    simp only [hempty, hbad, and_false, exists_false]

/-- `Peano` proves `normalizationInvariant (switched (family B))`. -/
theorem pa_switched_normalization (B : ArithmeticSemisentence 2) :
    Peano ⊢ normalizationInvariant (switched (family B)) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, normalizationInvariant, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.constant_eq_singleton]

/-- `Peano` proves `normalizationInvariant (boundedSwitched (family B))`. -/
theorem pa_boundedSwitched_normalization (B : ArithmeticSemisentence 2) :
    Peano ⊢ normalizationInvariant (boundedSwitched (family B)) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, normalizationInvariant, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.constant_eq_singleton]

/-- `Peano` equivalence between normalized all-input certification and
word-guarded certification for `switched (family B)`. -/
theorem pa_guarded_switched_certificate (R : ArithmeticSemisentence 3)
    (B : ArithmeticSemisentence 2) : Peano ⊢ (“∀ w,
      (!(certificate (normalizedRelation R) (switched (family B))) w ↔
       !(guardedCertificate R (switched (family B))) w)” : ArithmeticSentence) :=
  pa_guarded_certificate R _ (pa_switched_normalization B)

/-- `Peano` equivalence between normalized all-input certification and
word-guarded certification for `boundedSwitched (family B)`. -/
theorem pa_guarded_boundedSwitched_certificate (R : ArithmeticSemisentence 3)
    (B : ArithmeticSemisentence 2) : Peano ⊢ (“∀ w,
      (!(certificate (normalizedRelation R) (boundedSwitched (family B))) w ↔
       !(guardedCertificate R (boundedSwitched (family B))) w)” : ArithmeticSentence) :=
  pa_guarded_certificate R _ (pa_boundedSwitched_normalization B)

/-- `Peano` proves that every member of `family B` satisfies `wordDef`. -/
theorem pa_family_word (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p x, !(family B) p x → !wordDef.val x” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p x : M, (family B).Evalb ![p,x] → Word x by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def, Matrix.fun_eq_vec_two, -family_eval] using h
  exact fun _ _ h => family_word B h

/-- `Peano` proves that the empty word `0` never belongs to `family B`. -/
theorem pa_family_empty (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p, ¬!(family B) p 0” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
    Function.comp_def, Matrix.fun_eq_vec_two, -family_eval] using (family_empty (V := M) B)

end PNP.WordCertificates
