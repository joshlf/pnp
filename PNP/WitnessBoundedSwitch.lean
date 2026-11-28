import PNP.WitnessBoundedTrigger

/-! A new switched language using the least witness-bounded hit stage.
This module never changes or identifies the old least-proof-code language. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WitnessBoundedSwitch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.WitnessBoundedTrigger PNP.ArithmeticEvaluator
open PNP.LanguageTransport PNP.DiagonalReduction

noncomputable def leastHitDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “s. !hitDef.val s ∧ ∀ r < s, ¬!hitDef.val r”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] theorem leastHitDef_eval (s : V) : leastHitDef.val.Evalb ![s] ↔
    hitDef.val.Evalb ![s] ∧ ∀ r : V, r < s → ¬hitDef.val.Evalb ![r] := by
  simp [leastHitDef, -hitDef_eval, Semiformula.eval_substs,
    Rew.q_subst, Function.comp_def, Matrix.constant_eq_singleton]

theorem leastHit_unique {r s : V} (hr : leastHitDef.val.Evalb ![r])
    (hs : leastHitDef.val.Evalb ![s]) : r=s := by
  obtain ⟨hr,hrmin⟩ := (leastHitDef_eval r).mp hr
  obtain ⟨hs,hsmin⟩ := (leastHitDef_eval s).mp hs
  rcases lt_trichotomy r s with h | h | h
  · exact False.elim (hsmin r h hr)
  · exact h
  · exact False.elim (hrmin s h hs)

theorem exists_leastHit (h : ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    ∃ r : V, leastHitDef.val.Evalb ![r] := by
  obtain ⟨s,hs⟩ := (exists_hit_iff_proof (V := V)).mpr h
  have hd : 𝚺ᴬ₁-Predicate[V] (fun r => hitDef.val.Evalb ![r]) :=
    Bounding.definablePred_of_hierarchy (hitDef.sigma_prop.mono (by omega)) Empty.elim
  obtain ⟨r,hr,hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hd hs
  exact ⟨r,(leastHitDef_eval r).mpr ⟨hr,hmin⟩⟩

/-- Membership uses the same family and the raw input's existing arithmetic
length, but the first hit stage is a new trigger coordinate. -/
noncomputable def language : ArithmeticSemisentence 1 :=
  “x. ∃ n, !lhDef.val n x ∧ ∃ r <⁺ n,
    !leastHitDef.val r ∧ !(diagonalFamily relation) r x”

noncomputable def matrix : ArithmeticSemisentence 1 := certificate relation language

@[simp] theorem language_eval (x : V) : language.Evalb ![x] ↔
    ∃ r : V, r ≤ lh x ∧ leastHitDef.val.Evalb ![r] ∧
      (diagonalFamily relation).Evalb ![r,x] := by
  simp [language, -leastHitDef_eval, Semiformula.eval_substs,
    Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton]

theorem family_prefix (r x : V)
    (hx : (diagonalFamily relation).Evalb ![r,x]) : r ≤ lh x := by
  simp [diagonalFamily, PNP.PatternLanguage.family, Semiformula.eval_substs,
    Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three] at hx
  obtain ⟨i,_,rfl,_⟩ := hx
  simpa [PNP.ArithmeticCoding.testWord_length, add_assoc] using
    (show r ≤ i+r+1 from le_add_self.trans le_self_add)

theorem language_at_least {r : V} (hr : leastHitDef.val.Evalb ![r]) (x : V) :
    language.Evalb ![x] ↔ (diagonalFamily relation).Evalb ![r,x] := by
  rw [language_eval]
  constructor
  · rintro ⟨s,_,hs,hx⟩
    simpa [leastHit_unique hs hr] using hx
  · intro hx
    exact ⟨r,family_prefix r x hx,hr,hx⟩

theorem language_without_hit
    (h : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) (x : V) :
    ¬language.Evalb ![x] := by
  rintro hx
  obtain ⟨r,_,hr,_⟩ := (language_eval x).mp hx
  exact h ((exists_hit_iff_proof (V := V)).mp ⟨r,((leastHitDef_eval r).mp hr).1⟩)

theorem matrix_at_least {r : V} (hr : leastHitDef.val.Evalb ![r]) (w : V) :
    matrix.Evalb ![w] ↔
      (familyCertificate relation (diagonalFamily relation)).Evalb ![r,w] := by
  simp [matrix, certificate, familyCertificate, Semiformula.eval_substs,
    Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.constant_eq_singleton,
    -language_eval, language_at_least hr]

theorem matrix_without_hit
    (h : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) (w : V) :
    matrix.Evalb ![w] ↔ (certificate relation emptyLanguage).Evalb ![w] := by
  simp [matrix, certificate, emptyLanguage, Semiformula.eval_substs,
    Matrix.fun_eq_vec_three, -language_eval, language_without_hit h]

/-- The existing, implemented square table compiler solves every family
member; this theorem carries no machine-interface assumption. -/
theorem pa_family_solvable : Peano ⊢ PNP.ConsistencySwitch.familySolvable
    (familyCertificate relation (diagonalFamily relation)) :=
  PNP.ComprehensionReduction.family_from_tables relation (diagonalBit relation)
    PNP.ArithmeticSquareExecution.pa_uniformTables

theorem pa_baseline_solvable : Peano ⊢ ∃¹ certificate relation emptyLanguage :=
  baseline_from_family relation (diagonalBit relation) pa_family_solvable

/-- Solver existence for the distinct witness-stage language. -/
theorem pa_solver_exists : Peano ⊢ ∃¹ matrix := by
  apply complete.{0} Peano _
  intro M _ _
  have hb := Theory.Proof.sound pa_baseline_solvable
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have hf := Theory.Proof.sound pa_family_solvable
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, PNP.ConsistencySwitch.familySolvable, Semiformula.eval_substs,
    Matrix.fun_eq_vec_two] at hb hf ⊢
  by_cases h : ∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)
  · obtain ⟨r,hr⟩ := exists_leastHit h
    obtain ⟨w,hw⟩ := hf r
    exact ⟨w,(matrix_at_least hr w).mpr hw⟩
  · obtain ⟨w,hw⟩ := hb
    exact ⟨w,(matrix_without_hit h w).mpr hw⟩

/-- A named certificate bounds a first hit stage and hence an actual proof
code by the same candidate numeral. The stage is not identified with the code. -/
theorem named_certificate_forces_cutoff (w : Nat) : Peano ⊢
    matrix/[(↑w : ClosedTerm ℒₒᵣ)] 🡒
      (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE w) := by
  apply complete.{0} Peano _
  intro M _ _
  have hd := Theory.Proof.sound pa_family_defeat
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, PNP.ConsistencySwitch.familyDefeat, Semiformula.eval_substs,
    Matrix.fun_eq_vec_two] at hd
  simp [models_iff, PNP.FiniteObstruction.someProof_eval,
    PNP.FiniteObstruction.boundedProofLE_eval, Semiformula.eval_substs,
    Matrix.constant_eq_singleton]
  intro hw p hp
  obtain ⟨r,hr⟩ := exists_leastHit ⟨p,hp⟩
  have hbound : r ≤ ORingStructure.numeral w := by
    by_contra hn
    exact hd r (ORingStructure.numeral w) (lt_of_not_ge hn)
      ((matrix_at_least hr _).mp hw)
  obtain ⟨p,hp,hproof⟩ := hit_implies_proof r ((leastHitDef_eval r).mp hr).1
  exact ⟨p,hp.trans hbound,hproof⟩

theorem no_named_certificate [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ matrix/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ w
    (named_certificate_forces_cutoff w)

/-- A complete separate switch instance for the first bounded-witness stage. -/
theorem ordinary_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
      ∀ w : Nat, Peano ⊬ matrix/[(↑w : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_solver_exists,no_named_certificate⟩

/-- Explicit Boolean minimality test using only the bounded stage trigger. -/
noncomputable def leastHit (s : Nat) : Bool :=
  hit s && !(List.range s).any hit

@[simp] theorem leastHit_iff (s : Nat) :
    leastHit s = true ↔ leastHitDef.val.Evalb ![s] := by
  simp [leastHit, leastHitDef_eval, -hitDef_eval, hit_iff,
    Bool.not_eq_true, Bool.eq_false_iff]

theorem leastHit_primrec : Primrec leastHit := by
  classical
  have h := delta0_primrec (Empty.elim : Empty → Nat) leastHitDef.sigma_prop
  have hv : Primrec (fun s : Nat => s ::ᵥ List.Vector.nil) :=
    Primrec.vector_cons.comp Primrec.id (Primrec.const List.Vector.nil)
  exact (h.comp hv).decide.of_eq (fun s => by
    apply Bool.eq_iff_iff.mpr
    simp [leastHit_iff, Semiformula.Evalb, List.Vector.cons_get])

/-- Explicit membership in the new language on ordinary Boolean words. -/
noncomputable def membership (xs : List Bool) : Bool :=
  (List.range (xs.length+1)).any fun r =>
    leastHit r && PNP.ClockedDiagonal.language PNP.CodedClockedFamily.run r xs

theorem membership_primrec : Primrec membership := by
  classical
  have hr : PrimrecRel (fun (xs : List Bool) (r : Nat) =>
      leastHit r = true ∧
        PNP.ClockedDiagonal.language PNP.CodedClockedFamily.run r xs = true) :=
    (Primrec.eq.comp (leastHit_primrec.comp Primrec.snd) (Primrec.const true)).and
      (Primrec.eq.comp
        (PNP.CodedClockedFamily.membership_primitive_recursive.comp Primrec.snd Primrec.fst)
        (Primrec.const true))
  have hh := PrimrecPred.exists_lt'
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1)) hr
  exact hh.decide.of_eq (fun xs => by
    apply Bool.eq_iff_iff.mpr
    simp [membership])

/-- Exact standard-model correspondence on the existing HFS word encoding.
The independent PA switch above quantifies over all arithmetic-model inputs. -/
theorem membership_correspondence (xs : List Bool) :
    membership xs = true ↔
      language.Evalb ![PNP.ArithmeticCoding.encodeWord (V := Nat) xs] := by
  rw [language_eval]
  simp [membership, PNP.ArithmeticCoding.encodeWord_length,
    -leastHitDef_eval, -hitDef_eval, ←leastHit_iff,
    PNP.ArithmeticApplication.family_external, Nat.lt_succ_iff,
    Arithmetic.le_def, Nat.le_iff_lt_or_eq, or_comm]

end PNP.WitnessBoundedSwitch
