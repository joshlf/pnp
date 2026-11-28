import PNP.WordNormalization

/-! Exact logical bridges between execution on normalized HFS words and
word-guarded correctness. No cost of normalization is erased by these theorems. -/
set_option linter.unusedSimpArgs false
namespace PNP.WordCertificates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.WordNormalization PNP.LanguageTransport PNP.PatternLanguage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Run the supplied graph R on the normalized word; (w,x,b) order is retained. -/
def normalizedRelation (R : ArithmeticSemisentence 3) : ArithmeticSemisentence 3 :=
  “w x b. ∃ y, !normDef.val y x ∧ !R w y b”

def guardedCertificate (R : ArithmeticSemisentence 3) (A : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 1 :=
  “w. ∀ x, !wordDef.val x → ((!A x → !R w x 1) ∧ (¬!A x → !R w x 0))”

def guardedFamilyCertificate (R : ArithmeticSemisentence 3) (G : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 2 :=
  “p w. ∀ x, !wordDef.val x → ((!G p x → !R w x 1) ∧ (¬!G p x → !R w x 0))”

def normalizationInvariant (A : ArithmeticSemisentence 1) : ArithmeticSentence :=
  “∀ x y, !normDef.val y x → (!A y ↔ !A x)”

@[simp] theorem normalizedRelation_eval (R : ArithmeticSemisentence 3) (w x b : V) :
    (normalizedRelation R).Evalb ![w,x,b] ↔ R.Evalb ![w,norm x,b] := by
  simp [normalizedRelation, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp] theorem certificate_eval (R : ArithmeticSemisentence 3)
    (A : ArithmeticSemisentence 1) (w : V) :
    (certificate R A).Evalb ![w] ↔ ∀ x : V,
      (A.Evalb ![x] → R.Evalb ![w,x,1]) ∧ (¬A.Evalb ![x] → R.Evalb ![w,x,0]) := by
  simp [certificate, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three,
    Matrix.constant_eq_singleton]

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

/-- A PA proof of normalization invariance gives an exact PA equivalence of
all-input correctness for R after normalization and Word-guarded correctness
for R. The premise here is discharged below for the constructed languages. -/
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

/-- The raw family needs no Word guard in its language definition. -/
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

@[simp] theorem switched_family_norm (B : ArithmeticSemisentence 2) (x : V) :
    (switched (family B)).Evalb ![norm x] ↔ (switched (family B)).Evalb ![x] := by
  simp [switched, Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_two,
    Matrix.constant_eq_singleton, family_norm, -family_eval]
  change (∃ p, (PNP.FiniteObstruction.leastProof.sigma.val).Evalb ![p] ∧
    (family B).Evalb ![p,norm x]) ↔
    ∃ p, (PNP.FiniteObstruction.leastProof.sigma.val).Evalb ![p] ∧ (family B).Evalb ![p,x]
  exact exists_congr fun p => and_congr_right fun _ => family_norm B p x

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

theorem pa_switched_normalization (B : ArithmeticSemisentence 2) :
    Peano ⊢ normalizationInvariant (switched (family B)) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, normalizationInvariant, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.constant_eq_singleton]

theorem pa_boundedSwitched_normalization (B : ArithmeticSemisentence 2) :
    Peano ⊢ normalizationInvariant (boundedSwitched (family B)) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, normalizationInvariant, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.constant_eq_singleton]

theorem pa_guarded_switched_certificate (R : ArithmeticSemisentence 3)
    (B : ArithmeticSemisentence 2) : Peano ⊢ (“∀ w,
      (!(certificate (normalizedRelation R) (switched (family B))) w ↔
       !(guardedCertificate R (switched (family B))) w)” : ArithmeticSentence) :=
  pa_guarded_certificate R _ (pa_switched_normalization B)

theorem pa_guarded_boundedSwitched_certificate (R : ArithmeticSemisentence 3)
    (B : ArithmeticSemisentence 2) : Peano ⊢ (“∀ w,
      (!(certificate (normalizedRelation R) (boundedSwitched (family B))) w ↔
       !(guardedCertificate R (boundedSwitched (family B))) w)” : ArithmeticSentence) :=
  pa_guarded_certificate R _ (pa_boundedSwitched_normalization B)

/-- Raw pattern membership always denotes a valid, nonempty word. -/
theorem pa_family_word (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p x, !(family B) p x → !wordDef.val x” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p x : M, (family B).Evalb ![p,x] → Word x by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def, Matrix.fun_eq_vec_two, -family_eval] using h
  exact fun _ _ h => family_word B h

theorem pa_family_empty (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p, ¬!(family B) p 0” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
    Function.comp_def, Matrix.fun_eq_vec_two, -family_eval] using (family_empty (V := M) B)

end PNP.WordCertificates
