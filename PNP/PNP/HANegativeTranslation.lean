import PNP.ArithmeticTranslation
import PNP.StandardRoot
import PNP.ReadingTranslation
import PNP.CloseParameters

/-! Syntactic PA-to-HA negative translation for the explicit full HA theory. -/

namespace PNP.HANegativeTranslation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.LJ LJ.Derivation
open Rewriting LawfulSyntacticRewriting
open PNP.StandardRoot PNP.ArithmeticTranslation

variable {L : Language} [L.DecidableEq]

/-- Universally closes `k` free variables of an `LJ` derivation `Γ ⊢ᴸᴶ¹ A` when `Γ` is invariant under context shift. -/
def closeDerivation {Γ : LJ.Sequent L} (hΓ : Γ⁺ = Γ)
    {A : Propositionᵢ L} (d : Γ ⊢ᴸᴶ¹ A) :
    (k : Nat) → Γ ⊢ᴸᴶ¹ ∀¹* (Rew.fixitr 0 k ▹ A)
  | 0 => d.cast (by simp) (by simp)
  | k + 1 => by
      rw [allClosure_fixitr]
      apply positiveForall
      exact (closeDerivation hΓ d k).cast (by rw [hΓ]) (by simp)

/-- Instantiates an `n`-fold universal closure `Γ ⊢ᴸᴶ¹ ∀¹* A` with a tuple of syntactic terms `ts`. -/
def specializeClosure {Γ : LJ.Sequent L} :
    {n : Nat} → {A : Semipropositionᵢ L n} →
      (Γ ⊢ᴸᴶ¹ ∀¹* A) → (ts : Fin n → SyntacticTerm L) → Γ ⊢ᴸᴶ¹ A ⇜ ts
  | 0, A, d, ts => d.cast (by rfl) (by simp [Rewriting.subst])
  | n + 1, A, d, ts => by
      have da := specializeClosure (A := ∀¹ A) (d.cast (heq := by rw [allClosure_succ]))
        (fun i => ts i.succ)
      have ds := specialize (φ := (Rew.subst (fun i => ts i.succ)).q ▹ A)
        (da.cast (heq := by simp [Rewriting.subst])) (ts 0)
      apply ds.cast (heq := ?_)
      apply congrArg some
      change (Rew.subst ![ts 0] ▹ ((Rew.subst (fun i => ts i.succ)).q ▹ A)) = _
      rw [← TransitiveRewriting.comp_app]
      apply Rewriting.smul_ext'
      ext j
      · cases j using Fin.cases <;> simp [Rew.comp_app]
      · simp [Rew.comp_app]

/-- Substituting parameter terms `ts` into the bounded induction schema `boundedSuccInd B` yields the single-variable intuitionistic induction formula `succIndI`. -/
theorem instantiateInduction {n : Nat} (B : Semisentenceᵢ ℒₒᵣ (n + 1))
    (ts : Fin n → SyntacticTerm ℒₒᵣ) :
    (Rewriting.emb (boundedSuccInd B) : Semipropositionᵢ ℒₒᵣ n) ⇜ ts =
      succIndI ((Rewriting.emb B : Semipropositionᵢ ℒₒᵣ (n + 1)) ⇜
        (#0 :> (Rew.bShift ∘ ts))) := by
  simp only [boundedSuccInd, succIndI, LogicalConnective.HomClass.map_imply, Rewriting.app_all,
    Rew.q_emb, emb_subst_eq_subst_emb]
  simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
  congr 2
  · congr 1
    ext j
    · cases j using Fin.cases <;> simp [Rew.comp_app, atZero]
    · exact Empty.elim j
  · rw [Rew.q_subst]
    congr 2
    apply Rewriting.smul_ext'
    ext j
    · cases j using Fin.cases
      · simp [Rew.comp_app, atSuccessor]
      · simp [Rew.comp_app, atSuccessor]
        apply Eq.symm
        have hrew : (Rew.subst ![‘#0 + 1’]).comp
            (Rew.bShift : Rew ℒₒᵣ Nat 0 Nat 1) = Rew.bShift := by
          ext j
          · exact Fin.elim0 j
          · simp [Rew.comp_app]
        exact congrArg (fun r : Rew ℒₒᵣ Nat 0 Nat 1 => r _) hrew
    · exact Empty.elim j

omit [L.DecidableEq] in
/-- The Gödel–Gentzen double-negation translation commutes with `n`-fold universal closure `∀¹*`. -/
@[simp] theorem doubleNegation_allClosure {ξ : Type*} {n : Nat}
    (A : Semiformula L ξ n) : (∀¹* A)ᴺ = ∀¹* Aᴺ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [allClosure_succ, Semiformula.doubleNegation_all] using ih (∀¹ A)

/-- Close all free parameters of a translated open derivation while keeping
the same closed arithmetic axiom. -/
def closeNegative {Γ : Multiset (Sentenceᵢ L)} {A : Proposition L}
    (d : Γ.map Rewriting.emb ⊢ᴸᴶ¹ Aᴺ) :
    Γ.map Rewriting.emb ⊢ᴸᴶ¹
      (Rewriting.emb ((A.univCl)ᴺ : Sentenceᵢ L) : Propositionᵢ L) := by
  have dc := closeDerivation (by simp) d A.fvSup
  apply dc.cast (heq := ?_)
  apply congrArg some
  simp [Semiformula.univCl',
    Semiformula.rew_doubleNegation]

/-- Translates every base axiom of `PeanoMinus` into a `Heyting` derivation of its negative translation `Aᴺ`. -/
def baseTranslation {A : ArithmeticSentence} (hA : A ∈ PeanoMinus) :
    Heyting.Proof Aᴺ := by
  refine ⟨⦃intuitionisticReading A⦄, ?_, ?_⟩
  · intro B hB
    have heq : B = intuitionisticReading A := by simpa using hB
    subst B
    exact Or.inl ⟨A, hA, rfl⟩
  · simpa [← PNP.ReadingTranslation.reading_rew,
      Semiformula.emb_doubleNegation] using
      PNP.ReadingTranslation.readingToNegative (Rewriting.emb A)

/-- The universal closure of the `Heyting` induction axiom for the negatively translated closed body of `A`. -/
def inductionAxiom (A : ArithmeticSemiproposition 1) : Sentenceᵢ ℒₒᵣ :=
  ∀¹* boundedSuccInd (PNP.CloseParameters.closeBody A)ᴺ

/-- `inductionAxiom A` is an axiom of `Heyting` arithmetic. -/
theorem inductionAxiom_mem (A : ArithmeticSemiproposition 1) :
    inductionAxiom A ∈ Heyting :=
  Or.inr ⟨A.fvSup, (PNP.CloseParameters.closeBody A)ᴺ, rfl⟩

/-- The finitely many free parameters in PA's induction matrix are closed into
one actual HA induction axiom, then instantiated back by LJ universal rules. -/
def openInductionTranslation (A : ArithmeticSemiproposition 1) :
    ⦃(inductionAxiom A : Propositionᵢ ℒₒᵣ)⦄ ⊢ᴸᴶ¹ (Arithmetic.succInd A)ᴺ := by
  let B := (PNP.CloseParameters.closeBody A)ᴺ
  let ts : Fin A.fvSup → SyntacticTerm ℒₒᵣ := fun i => &(i.val)
  have db : ⦃(inductionAxiom A : Propositionᵢ ℒₒᵣ)⦄ ⊢ᴸᴶ¹
      (Rewriting.emb (boundedSuccInd B) : Semipropositionᵢ ℒₒᵣ A.fvSup) ⇜ ts := by
    apply specializeClosure
    exact (eta (inductionAxiom A : Propositionᵢ ℒₒᵣ)).cast
      (heq := by simp [inductionAxiom, B])
  have hbody : (Rewriting.emb B : Semipropositionᵢ ℒₒᵣ (A.fvSup + 1)) ⇜
      (#0 :> Rew.bShift ∘ ts) = Aᴺ := by
    simpa [B, ts, PNP.CloseParameters.openTerms, Semiformula.subst_doubleNegation,
      Semiformula.emb_doubleNegation, Function.comp_def] using
      congrArg Semiformula.doubleNegation (PNP.CloseParameters.recover A)
  have di : ⦃(inductionAxiom A : Propositionᵢ ℒₒᵣ)⦄ ⊢ᴸᴶ¹ succIndI Aᴺ :=
    db.cast (heq := by rw [instantiateInduction, hbody])
  exact cutOne di (inductionTranslation A).2

/-- Constructs a `Heyting` derivation of the negative translation of the `Peano` successor-induction axiom for `A`. -/
def inductionTranslationProof (A : ArithmeticSemiproposition 1) :
    Heyting.Proof (Arithmetic.succInd A).univClᴺ := by
  refine ⟨⦃inductionAxiom A⦄, ?_, ?_⟩
  · intro B hB
    have heq : B = inductionAxiom A := by simpa using hB
    subst B
    exact inductionAxiom_mem A
  · exact closeNegative (A := Arithmetic.succInd A) (Γ := ⦃inductionAxiom A⦄)
      ((openInductionTranslation A).cast (by simp))

/-- Translates every axiom of `Peano` (base or induction) into a `Heyting` derivation of `Aᴺ`. -/
noncomputable def paAxiomTranslation {A : ArithmeticSentence} (hA : A ∈ Peano) :
    Heyting.Proof Aᴺ := Classical.choice <| by
  rcases hA with hA | ⟨B, _, rfl⟩
  · exact ⟨baseTranslation hA⟩
  · exact ⟨inductionTranslationProof B⟩

/-- Actual proof objects are translated into the explicit HA presentation.
Every PA base and full induction axiom has been discharged by a constructed
HA proof; no arithmetic axiom-translation obligation remains as a hypothesis. -/
noncomputable def paToHeyting {A : ArithmeticSentence} (d : Peano.Proof A) :
    Heyting.Proof Aᴺ :=
  PNP.ReadingTranslation.replaceTheory
    (fun _ h => Classical.choice <| by
      obtain ⟨B, hB, rfl⟩ := h
      exact ⟨paAxiomTranslation hB⟩)
    (PNP.NegativeTranslation.translateTheory d)

/-- Gödel–Gentzen negative translation theorem: every `Peano`-provable sentence `A` has its negative translation `Aᴺ` provable in `Heyting`. -/
theorem pa_to_heyting {A : ArithmeticSentence} (h : Peano ⊢ A) :
    Heyting ⊢ Aᴺ :=
  Nonempty.map paToHeyting h

end PNP.HANegativeTranslation
