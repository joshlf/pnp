import PNP.LJPropositional

/-!
# Open-Parameter Induction in Intuitionistic Arithmetic

The fixed Heyting arithmetic axiom set `Heyting` contains only closed
universally quantified induction sentences (`∀¹* boundedSuccInd B`), whereas
derivations in `OpenTheory` routinely apply induction to formulas `A` with
arbitrary free-variable parameters (`Semipropositionᵢ ℒₒᵣ 1`).

This module bridges that gap without extending the axiom set:
1. It computes an upper bound `parameterBound A` on free variables occurring in
   `A` by reading `fvSup` of `classicalReading A` purely syntactically.
2. It binds all free parameters below `parameterBound A` into de Bruijn indices
   (`closeRew`, `closeBody`) and proves that substituting those free variables
   back recovers `A` identically (`recover`).
3. It instantiates the corresponding closed axiom `inductionAxiom A ∈ Heyting`
   to derive `H ⊢ succIndI A` (`open_induction`).
-/
namespace PNP.OpenInduction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional

variable {L : Language} {ξ ζ : Type*} [DecidableEq ξ]

/-- Two syntactic rewritings `ω₁` and `ω₂` produce identical intuitionistic
formulas on `A` whenever they agree on all bound variables and on every free
variable occurring in `classicalReading A`.

`classicalReading A` is used strictly to compute the syntactic free-variable
support; no classical logical equivalence is invoked. -/
theorem rew_eq_on_support {n m : Nat} (A : Semiformulaᵢ L ξ n)
    (ω₁ ω₂ : Rew L ξ n ζ m)
    (hb : ∀ i, ω₁ #i = ω₂ #i)
    (hf : Function.funEqOn (classicalReading A).FVar?
      (ω₁ ∘ Semiterm.fvar) (ω₂ ∘ Semiterm.fvar)) : ω₁ ▹ A = ω₂ ▹ A := by
  induction A using Semiformulaᵢ.rec' generalizing m with
  | hFalsum => simp
  | hRel r v =>
      simp only [Semiformulaᵢ.rew_rel, Semiformulaᵢ.rel.injEq, heq_eq_eq, true_and]
      funext i
      exact Semiterm.rew_eq_of_funEqOn _ _ _ hb
        (hf.of_subset (fun x hx => by simpa [classicalReading] using (show ∃ j, (v j).FVar? x from ⟨i,hx⟩)))
  | hAnd A B ihA ihB =>
      simp only [LogicalConnective.HomClass.map_and, Semiformulaᵢ.and_inj]
      exact ⟨ihA _ _ hb (hf.of_subset (fun x hx => by simp [classicalReading, hx])),
        ihB _ _ hb (hf.of_subset (fun x hx => by simp [classicalReading, hx]))⟩
  | hOr A B ihA ihB =>
      simp only [LogicalConnective.HomClass.map_or, Semiformulaᵢ.or_inj]
      exact ⟨ihA _ _ hb (hf.of_subset (fun x hx => by simp [classicalReading, hx])),
        ihB _ _ hb (hf.of_subset (fun x hx => by simp [classicalReading, hx]))⟩
  | hImp A B ihA ihB =>
      simp only [LogicalConnective.HomClass.map_imply, Semiformulaᵢ.imp_inj]
      exact ⟨ihA _ _ hb (hf.of_subset (fun x hx => by simp [classicalReading, Semiformula.FVar?, hx] at *)),
        ihB _ _ hb (hf.of_subset (fun x hx => by simp [classicalReading, Semiformula.FVar?, hx] at *))⟩
  | hAll A ih =>
      simp only [Rewriting.app_all, Semiformulaᵢ.all_inj]
      exact ih _ _ (fun i => by cases i using Fin.cases <;> simp [hb])
        (fun x hx => by simpa using congrArg Rew.bShift (hf x hx))
  | hExs A ih =>
      simp only [Rewriting.app_exs, Semiformulaᵢ.exs_inj]
      exact ih _ _ (fun i => by cases i using Fin.cases <;> simp [hb])
        (fun x hx => by simpa using congrArg Rew.bShift (hf x hx))

/-- Strict upper bound on all free-variable indices occurring in `A`, computed
via the free-variable supremum of `classicalReading A`. -/
def parameterBound (A : Semipropositionᵢ ℒₒᵣ 1) : Nat := (classicalReading A).fvSup

/-- Rewriting that keeps the induction variable at `#0` and maps each free
parameter `i < parameterBound A` to bound variable `#(i + 1)` (sending unused
indices above the bound to `0`). -/
def closeRew (A : Semipropositionᵢ ℒₒᵣ 1) :
    Rew ℒₒᵣ Nat 1 Empty (parameterBound A + 1) :=
  Rew.bind (fun _ => #0)
    (fun i => if h : i < parameterBound A then #⟨i+1, by omega⟩ else ‘0’)

/-- Parameter-closed induction matrix obtained by applying `closeRew A` to `A`. -/
def closeBody (A : Semipropositionᵢ ℒₒᵣ 1) :
    Semisentenceᵢ ℒₒᵣ (parameterBound A + 1) := closeRew A ▹ A

/-- Substituting the free parameter variables `openTerms (parameterBound A)` back
into `closeBody A` recovers the exact intuitionistic syntax of `A`. -/
theorem recover (A : Semipropositionᵢ ℒₒᵣ 1) :
    (Rewriting.emb (closeBody A) : Semipropositionᵢ ℒₒᵣ (parameterBound A + 1)) ⇜
      PNP.CloseParameters.openTerms (parameterBound A) = A := by
  unfold closeBody Rewriting.emb Rewriting.subst
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  conv_rhs => rw [← ReflectiveRewriting.id_app (φ := A)]
  apply rew_eq_on_support
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [closeRew, PNP.CloseParameters.openTerms, Rew.comp_app]
  · intro i hi
    have hlt : i < parameterBound A := Semiformula.lt_fvSup_of_fvar? hi
    simp [closeRew, PNP.CloseParameters.openTerms, Rew.comp_app, hlt]

/-- Closed universally quantified Heyting induction sentence corresponding to
`A` with all free parameters bound. -/
def inductionAxiom (A : Semipropositionᵢ ℒₒᵣ 1) : Sentenceᵢ ℒₒᵣ :=
  ∀¹* boundedSuccInd (closeBody A)

/-- The fixed Heyting arithmetic theory viewed as an `OpenTheory`. -/
abbrev H : OpenTheory ℒₒᵣ := ⟨Heyting⟩

/-- Every intuitionistic induction instance `succIndI A`, for an arbitrary
parameterized matrix `A`, is derivable in `H` by specializing the closed axiom
`inductionAxiom A ∈ Heyting`. -/
theorem open_induction (A : Semipropositionᵢ ℒₒᵣ 1) : H ⊢ PNP.ArithmeticTranslation.succIndI A := by
  have hax : inductionAxiom A ∈ Heyting := Or.inr ⟨parameterBound A, closeBody A, rfl⟩
  have ha : H ⊢ ∀¹* (Rewriting.emb (boundedSuccInd (closeBody A)) :
      Semipropositionᵢ ℒₒᵣ (parameterBound A)) := by
    simpa [inductionAxiom] using (OpenTheory.byAxiom (T := H) hax)
  have h := OpenTheory.specializeClosure ha
    (fun i : Fin (parameterBound A) => (&i.val : SyntacticTerm ℒₒᵣ))
  have hbody : (Rewriting.emb (closeBody A) : Semipropositionᵢ ℒₒᵣ (parameterBound A + 1)) ⇜
      (#0 :> Rew.bShift ∘ (fun i : Fin (parameterBound A) => (&i.val : SyntacticTerm ℒₒᵣ))) = A := by
    simpa [PNP.CloseParameters.openTerms, Function.comp_def] using recover A
  have hind := PNP.HANegativeTranslation.instantiateInduction (closeBody A)
    (fun i : Fin (parameterBound A) => (&i.val : SyntacticTerm ℒₒᵣ))
  rw [hbody] at hind
  simpa only [hind] using h

end PNP.OpenInduction
