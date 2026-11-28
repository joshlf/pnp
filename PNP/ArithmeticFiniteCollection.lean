import PNP.FiniteComprehension

/-! Full PA collection and finite choice for each fixed arithmetic formula.
The induction variable counts channels while all formula parameters stay fixed.
These existence theorems assert no effective selection of witnesses. -/
namespace PNP.ArithmeticFiniteCollection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization
variable {V : Type*} [ORingStructure V]

/-- Full induction for a literal formula with one fixed parameter. -/
theorem fixed_parameter_induction [V↓[ℒₒᵣ] ⊧* Peano]
    (F : ArithmeticSemisentence 2) (p : V)
    (hz : F.Evalb ![0,p])
    (hs : ∀ j : V, F.Evalb ![j,p] → F.Evalb ![j+1,p]) :
    ∀ j : V, F.Evalb ![j,p] := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0,&0] Empty.elim ▹ F
  apply InductionScheme.succ_induction (C := Set.univ)
    (P := fun j : V => F.Evalb ![j,p]) _ hz hs
  refine ⟨fun _ => p, φ, by trivial, ?_⟩
  intro j
  simp [φ,Semiformula.eval_rew,Matrix.fun_eq_vec_two,Empty.eq_elim]

/-- R has arguments (fixed parameter, channel, witness). -/
def Bounds (R : ArithmeticSemisentence 3) (p j H : V) : Prop :=
  p≤H ∧ ∀ e<j, (∃ n, R.Evalb ![p,e,n]) → ∃ n≤H, R.Evalb ![p,e,n]

def boundsDef (R : ArithmeticSemisentence 3) : ArithmeticSemisentence 3 :=
  “p j H. p≤H ∧ ∀ e<j, (∃ n, !R p e n) → ∃ n≤H, !R p e n”

@[simp] theorem boundsDef_eval [V↓[ℒₒᵣ] ⊧* Peano]
    (R : ArithmeticSemisentence 3) (p j H : V) :
    (boundsDef R).Evalb ![p,j,H] ↔ Bounds R p j H := by
  simp [boundsDef,Bounds,Semiformula.eval_substs,Matrix.fun_eq_vec_three]

private def boundExistence (R : ArithmeticSemisentence 3) : ArithmeticSemisentence 2 :=
  “j p. ∃ H, !(boundsDef R) p j H”
private theorem boundExistence_eval [V↓[ℒₒᵣ] ⊧* Peano]
    (R : ArithmeticSemisentence 3) (j p : V) :
    (boundExistence R).Evalb ![j,p] ↔ ∃ H, Bounds R p j H := by
  simp [boundExistence,Semiformula.eval_substs,Matrix.fun_eq_vec_three]

/-- A bound for every inhabited channel, including nonstandardly many channels.
The channel-count j is fresh; the lower bound/parameter p never varies. -/
theorem finite_collection [V↓[ℒₒᵣ] ⊧* Peano]
    (R : ArithmeticSemisentence 3) (p j : V) : ∃ H, Bounds R p j H := by
  apply (boundExistence_eval R j p).mp
  apply fixed_parameter_induction (boundExistence R) p _ _ j
  · apply (boundExistence_eval R 0 p).mpr
    exact ⟨p,le_refl p,fun e he => False.elim ((not_lt_of_ge (Arithmetic.zero_le e)) he)⟩
  · intro j hj
    obtain ⟨H,hp,hH⟩ := (boundExistence_eval R j p).mp hj
    apply (boundExistence_eval R (j+1) p).mpr
    classical
    by_cases hex : ∃ n, R.Evalb ![p,j,n]
    · obtain ⟨n,hn⟩ := hex
      refine ⟨H+n,le_trans hp (by simp),?_⟩
      intro e he heR
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp he) with he | rfl
      · obtain ⟨m,hm,hmR⟩ := hH e he heR
        exact ⟨m,le_trans hm (by simp),hmR⟩
      · exact ⟨n,by simp,hn⟩
    · refine ⟨H,hp,?_⟩
      intro e he heR
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp he) with he | rfl
      · exact hH e he heR
      · exact False.elim (hex heR)

theorem pa_finite_collection (R : ArithmeticSemisentence 3) :
    Peano ⊢ (“∀ p j, ∃ H, !(boundsDef R) p j H” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three] using
    (finite_collection (V := M) R)

theorem pa_diagonal_collection (R : ArithmeticSemisentence 3) :
    Peano ⊢ (“∀ p, ∃ H, !(boundsDef R) p p H” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  have h : ∀ p : M, ∃ H, Bounds R p p H := fun p => finite_collection R p p
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three] using h

/-- The two witnesses in each channel are stored in independent internal HFS
sequences; this directly supports an activity vector and a length vector. -/
def Selects [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (R : ArithmeticSemisentence 4)
    (p j a n : V) : Prop :=
  Seq a ∧ lh a=j ∧ Seq n ∧ lh n=j ∧
    ∀ i<j, R.Evalb ![p,i,znth a i,znth n i]

def selectsDef (R : ArithmeticSemisentence 4) : ArithmeticSemisentence 4 :=
  “p j a n. :Seq a ∧ !lhDef j a ∧ :Seq n ∧ !lhDef j n ∧
    ∀ i<j, ∃ b m, !znthDef b a i ∧ !znthDef m n i ∧ !R p i b m”
@[simp] theorem selectsDef_eval [V↓[ℒₒᵣ] ⊧* Peano]
    (R : ArithmeticSemisentence 4) (p j a n : V) :
    (selectsDef R).Evalb ![p,j,a,n] ↔ Selects R p j a n := by
  simp [selectsDef,Selects,Semiformula.eval_substs,Matrix.fun_eq_vec_four,eq_comm]

private def choiceExistence (R : ArithmeticSemisentence 4) : ArithmeticSemisentence 2 :=
  “j p. (∀ i<j, ∃ a n, !R p i a n) → ∃ a n, !(selectsDef R) p j a n”
private theorem choiceExistence_eval [V↓[ℒₒᵣ] ⊧* Peano]
    (R : ArithmeticSemisentence 4) (j p : V) :
    (choiceExistence R).Evalb ![j,p] ↔
      (∀ i<j, ∃ a n, R.Evalb ![p,i,a,n]) → ∃ a n, Selects R p j a n := by
  simp [choiceExistence,Semiformula.eval_substs,Matrix.fun_eq_vec_four]

/-- Formula-specific finite choice. No truth predicate and no uniform
computable choice operator are introduced. -/
theorem finite_choice_two [V↓[ℒₒᵣ] ⊧* Peano]
    (R : ArithmeticSemisentence 4) (p j : V)
    (ht : ∀ i<j, ∃ a n, R.Evalb ![p,i,a,n]) : ∃ a n, Selects R p j a n := by
  suffices (choiceExistence R).Evalb ![j,p] from (choiceExistence_eval R j p).mp this ht
  apply fixed_parameter_induction (choiceExistence R) p _ _ j
  · apply (choiceExistence_eval R 0 p).mpr
    intro _
    have hz : lh (0 : V)=0 := by simpa [emptyset_def] using (lh_empty (V := V))
    exact ⟨0,0,sequence_zero,hz,sequence_zero,hz,
      fun i hi => False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)⟩
  · intro j hj
    apply (choiceExistence_eval R (j+1) p).mpr
    intro htotal
    obtain ⟨a,n,ha,hla,hn,hln,hR⟩ := (choiceExistence_eval R j p).mp hj
      (fun i hi => htotal i (lt_trans hi (by simp)))
    obtain ⟨b,m,hbm⟩ := htotal j (by simp)
    refine ⟨a ⁀' b,n ⁀' m,ha.seqCons b,?_,hn.seqCons m,?_,?_⟩
    · simpa [hla] using ha.lh_seqCons b
    · simpa [hln] using hn.lh_seqCons m
    · intro i hi
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hi | he
      · rw [znth_append_old ha (hla ▸ hi),znth_append_old hn (hln ▸ hi)]
        exact hR i hi
      · subst i
        have hab : znth (a ⁀' b) j=b := hla ▸ znth_append_last ha b
        have hnm : znth (n ⁀' m) j=m := hln ▸ znth_append_last hn m
        simpa only [hab,hnm] using hbm

theorem pa_finite_choice_two (R : ArithmeticSemisentence 4) :
    Peano ⊢ (“∀ p j, (∀ i<j, ∃ a n, !R p i a n) →
      ∃ a n, !(selectsDef R) p j a n” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_four] using
    (finite_choice_two (V := M) R)

end PNP.ArithmeticFiniteCollection
