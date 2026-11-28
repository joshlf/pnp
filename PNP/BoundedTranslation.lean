import PNP.BoundedDecidability

/-! Explicit bounded NNF syntax and negative-translation erasure infrastructure.
No classical hierarchy conversion is used. -/
set_option maxHeartbeats 2000000

namespace PNP.BoundedTranslation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure PNP.EqualityTransport
open PNP.BoundedErasure

/-- Literal bounded arithmetic syntax: quantifier-free formulas, conjunction,
disjunction, and bounded universal/existential quantification. -/
inductive Bounded {ξ : Type*} : {n : Nat} → Semiformula ℒₒᵣ ξ n → Prop
  | matrix {n : Nat} {A : Semiformula ℒₒᵣ ξ n} : A.Open → Bounded A
  | and {n : Nat} {A B : Semiformula ℒₒᵣ ξ n} : Bounded A → Bounded B → Bounded (A ⋏ B)
  | or {n : Nat} {A B : Semiformula ℒₒᵣ ξ n} : Bounded A → Bounded B → Bounded (A ⋎ B)
  | ball {n : Nat} {A : Semiformula ℒₒᵣ ξ (n+1)} {t : Semiterm ℒₒᵣ ξ n} :
      Bounded A → Bounded (A.ballLT t)
  | bex {n : Nat} {A : Semiformula ℒₒᵣ ξ (n+1)} {t : Semiterm ℒₒᵣ ξ n} :
      Bounded A → Bounded (A.bexsLT t)

theorem Bounded.rew {ξ ζ : Type*} {n m : Nat} {A : Semiformula ℒₒᵣ ξ n}
    (hA : Bounded A) (ω : Rew ℒₒᵣ ξ n ζ m) : Bounded (ω ▹ A) := by
  induction hA generalizing m with
  | matrix h => exact .matrix (by simpa using h)
  | and _ _ ihA ihB => simpa using Bounded.and (ihA ω) (ihB ω)
  | or _ _ ihA ihB => simpa using Bounded.or (ihA ω) (ihB ω)
  | @ball n A t _ ih =>
      simpa [Semiformula.ballLT] using (Bounded.ball (t := ω t) (ih ω.q))
  | @bex n A t _ ih =>
      simpa [Semiformula.bexsLT] using (Bounded.bex (t := ω t) (ih ω.q))

/-- A literal universal prefix over the bounded NNF grammar above. -/
inductive PrenexBounded {ξ : Type*} : {n : Nat} → Semiformula ℒₒᵣ ξ n → Prop
  | matrix {n : Nat} {A : Semiformula ℒₒᵣ ξ n} : Bounded A → PrenexBounded A
  | universal {n : Nat} {A : Semiformula ℒₒᵣ ξ (n+1)} :
      PrenexBounded A → PrenexBounded (∀¹ A)

theorem PrenexBounded.rew {ξ ζ : Type*} {n m : Nat} {A : Semiformula ℒₒᵣ ξ n}
    (hA : PrenexBounded A) (ω : Rew ℒₒᵣ ξ n ζ m) : PrenexBounded (ω ▹ A) := by
  induction hA generalizing m with
  | matrix h => exact .matrix (h.rew ω)
  | universal _ ih => simpa using PrenexBounded.universal (ih ω.q)


abbrev Dec (P : Propositionᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ := P ⋎ ∼P

private theorem andErasure (P Q R S : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡘 R) 🡒 (Q 🡘 S) 🡒 ((P ⋏ Q) 🡘 (R ⋏ S)) := by
  apply OpenTheory.ofPure
  int_prover

private theorem orErasure (P Q R S : Propositionᵢ ℒₒᵣ) :
    H ⊢ Dec R 🡒 Dec S 🡒 (P 🡘 R) 🡒 (Q 🡘 S) 🡒
      (∼(∼P ⋏ ∼Q) 🡘 (R ⋎ S)) := by
  apply OpenTheory.ofPure
  int_prover 1024

private theorem decAnd (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ Dec P 🡒 Dec Q 🡒 Dec (P ⋏ Q) := by
  apply OpenTheory.ofPure
  int_prover

private theorem decOr (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ Dec P 🡒 Dec Q 🡒 Dec (P ⋎ Q) := by
  apply OpenTheory.ofPure
  int_prover

private theorem decCongr (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡘 Q) 🡒 Dec Q 🡒 Dec P := by
  apply OpenTheory.ofPure
  int_prover 512

private theorem existsFinish (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡘 Q) 🡒 Dec Q 🡒 (∼∼P 🡘 Q) := by
  apply OpenTheory.ofPure
  int_prover 1024

private theorem fromInter {P Q : Propositionᵢ ℒₒᵣ}
    (h : LJ.Derivation.InterDerivation ℒₒᵣ P Q) : H ⊢ P 🡘 Q := by
  apply OpenTheory.ofPure
  exact ⟨LJ.Derivation.positiveAnd
    (LJ.Derivation.positiveImply (h.1.cast (by simp)))
    (LJ.Derivation.positiveImply (h.2.cast (by simp)))⟩

/-- Faithful NNF bounded universal and implication-based bounded universal
are related by a proved H equivalence, never identified definitionally. -/
theorem ball_alignment (A : ArithmeticSemiproposition 1) (t : SyntacticTerm ℒₒᵣ) :
    H ⊢ intuitionisticReading (A.ballLT t) 🡘 ball (intuitionisticReading A) t := by
  have hg := guard_equiv (&0) (Rew.shift t) (Rewriting.free (intuitionisticReading A))
  have hi : H ⊢
      Rewriting.free (intuitionisticReading (“#0 < !!(Rew.bShift t)” 🡒 A)) 🡘
      Rewriting.free (ltI #0 (Rew.bShift t) 🡒 intuitionisticReading A) := by
    simp [intuitionisticReading, Semiformula.neg, ltI, Semiformula.Operator.lt_def,
      Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] at hg ⊢
    exact hg
  exact Entailment.E_intro
    (OpenTheory.allImp (Entailment.C_of_E_mp hi))
    (OpenTheory.allImp (Entailment.C_of_E_mpr hi))

@[simp] theorem bex_alignment (A : ArithmeticSemiproposition 1) (t : SyntacticTerm ℒₒᵣ) :
    intuitionisticReading (A.bexsLT t) = bex (intuitionisticReading A) t := by
  simp [Semiformula.bexsLT, bexs, bex, intuitionisticReading, Semiformula.Operator.lt_def, ltI]
  rfl

/-- The bounded universal erasure step uses the matrix's already constructed
pointwise decidability and equivalence, not any classical prenex conversion. -/
theorem ball_erasure (A : ArithmeticSemiproposition 1) (t : SyntacticTerm ℒₒᵣ)
    (hd : H ⊢ Dec (Rewriting.free (intuitionisticReading A)))
    (he : H ⊢ Rewriting.free Aᴺ 🡘 Rewriting.free (intuitionisticReading A)) :
    H ⊢ (A.ballLT t)ᴺ 🡘 intuitionisticReading (A.ballLT t) := by
  let C : ArithmeticSemiproposition 1 := “¬#0 < !!(Rew.bShift t)”
  have hc : (Rewriting.free C).Open := by simp [C]
  have hdC := quantifierFree_decidable (Rewriting.free C) hc
  have heC := quantifierFree_erasure (Rewriting.free C) hc
  have heA : H ⊢ (Rewriting.free A)ᴺ 🡘 intuitionisticReading (Rewriting.free A) := by
    simpa only [Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew] using he
  have hdA : H ⊢ Dec (intuitionisticReading (Rewriting.free A)) := by
    simpa only [PNP.ReadingTranslation.reading_rew] using hd
  have hb := Entailment.mdp (Entailment.mdp
    (Entailment.mdp (Entailment.mdp (orErasure _ _ _ _) hdC) hdA) heC) heA
  have hi : H ⊢ Rewriting.free (C ⋎ A)ᴺ 🡘
      Rewriting.free (intuitionisticReading (C ⋎ A)) := by
    simpa only [Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew,
      LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
      LogicalConnective.HomClass.map_and, Semiformula.doubleNegation_or,
      intuitionisticReading] using hb
  exact Entailment.E_intro
    (OpenTheory.allImp (Entailment.C_of_E_mp hi))
    (OpenTheory.allImp (Entailment.C_of_E_mpr hi))

/-- Bounded existential erasure uses the proved finite-search decidability of
its target. The structural induction below discharges this input. -/
theorem bex_erasure (A : ArithmeticSemiproposition 1) (t : SyntacticTerm ℒₒᵣ)
    (he : H ⊢ Rewriting.free Aᴺ 🡘 Rewriting.free (intuitionisticReading A))
    (hd : H ⊢ Dec (bex (intuitionisticReading A) t)) :
    H ⊢ (A.bexsLT t)ᴺ 🡘 intuitionisticReading (A.bexsLT t) := by
  let C : ArithmeticSemiproposition 1 := “#0 < !!(Rew.bShift t)”
  have hc : (Rewriting.free C).Open := by simp [C]
  have heC := quantifierFree_erasure (Rewriting.free C) hc
  have heA : H ⊢ (Rewriting.free A)ᴺ 🡘 intuitionisticReading (Rewriting.free A) := by
    simpa only [Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew] using he
  have hb := Entailment.mdp (Entailment.mdp (andErasure _ _ _ _) heC) heA
  have hi : H ⊢ Rewriting.free (C ⋏ A)ᴺ 🡘
      Rewriting.free (intuitionisticReading (C ⋏ A)) := by
    simpa only [Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew,
      LogicalConnective.HomClass.map_and, Semiformula.doubleNegation_and,
      intuitionisticReading] using hb
  have heExists := Entailment.E_intro
    (OpenTheory.existsImp (Entailment.C_of_E_mp hi))
    (OpenTheory.existsImp (Entailment.C_of_E_mpr hi))
  have heExists' : H ⊢ (∃¹ (C ⋏ A)ᴺ) 🡘 bex (intuitionisticReading A) t := heExists
  have hn := fromInter (PNP.NegativeTranslation.negForallNegIffDoubleNegExists (C ⋏ A)ᴺ)
  exact Entailment.E_trans hn
    (Entailment.mdp (Entailment.mdp (existsFinish _ _) heExists') hd)


@[simp] theorem rew_ballLT {ξ ζ : Type*} {n m : Nat}
    (ω : Rew ℒₒᵣ ξ n ζ m) (A : Semiformula ℒₒᵣ ξ (n+1)) (t : Semiterm ℒₒᵣ ξ n) :
    ω ▹ A.ballLT t = (ω.q ▹ A).ballLT (ω t) := by simp [Semiformula.ballLT]

@[simp] theorem rew_bexsLT {ξ ζ : Type*} {n m : Nat}
    (ω : Rew ℒₒᵣ ξ n ζ m) (A : Semiformula ℒₒᵣ ξ (n+1)) (t : Semiterm ℒₒᵣ ξ n) :
    ω ▹ A.bexsLT t = (ω.q ▹ A).bexsLT (ω t) := by simp [Semiformula.bexsLT]

/-- Simultaneous structural decidability and erasure for actual bounded NNF
arithmetic syntax. All finite-search and arithmetic hypotheses are discharged. -/
theorem bounded_decidable_erasure_rew {ξ : Type*} {n : Nat}
    {A : Semiformula ℒₒᵣ ξ n} (hA : Bounded A) :
    ∀ ω : Rew ℒₒᵣ ξ n Nat 0,
      (H ⊢ Dec (intuitionisticReading (ω ▹ A))) ∧
      (H ⊢ (ω ▹ A)ᴺ 🡘 intuitionisticReading (ω ▹ A)) := by
  induction hA with
  | matrix h =>
      intro ω
      exact ⟨quantifierFree_decidable _ (by simpa using h),
        quantifierFree_erasure _ (by simpa using h)⟩
  | and _ _ ihA ihB =>
      intro ω
      obtain ⟨hdA,heA⟩ := ihA ω
      obtain ⟨hdB,heB⟩ := ihB ω
      exact ⟨Entailment.mdp (Entailment.mdp (decAnd _ _) hdA) hdB,
        Entailment.mdp (Entailment.mdp (andErasure _ _ _ _) heA) heB⟩
  | or _ _ ihA ihB =>
      intro ω
      obtain ⟨hdA,heA⟩ := ihA ω
      obtain ⟨hdB,heB⟩ := ihB ω
      exact ⟨Entailment.mdp (Entailment.mdp (decOr _ _) hdA) hdB,
        Entailment.mdp (Entailment.mdp
          (Entailment.mdp (Entailment.mdp (orErasure _ _ _ _) hdA) hdB) heA) heB⟩
  | @ball n A t _ ih =>
      intro ω
      obtain ⟨hd,he⟩ := ih (Rew.free.comp ω.q)
      have hd' : H ⊢ Dec (Rewriting.free (intuitionisticReading (ω.q ▹ A))) := by
        simpa only [TransitiveRewriting.comp_app, PNP.ReadingTranslation.reading_rew] using hd
      have he' : H ⊢ Rewriting.free (ω.q ▹ A)ᴺ 🡘
          Rewriting.free (intuitionisticReading (ω.q ▹ A)) := by
        simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation,
          PNP.ReadingTranslation.reading_rew] using he
      have hAll : H ⊢ ∀¹ (intuitionisticReading (ω.q ▹ A) ⋎ ∼intuitionisticReading (ω.q ▹ A)) := by
        apply OpenTheory.generalize
        simpa [Dec] using hd'
      have hFinite := Entailment.mdp
        (PNP.BoundedDecidability.bounded_decidable (intuitionisticReading (ω.q ▹ A)) (ω t)) hAll
      have hDec := Entailment.mdp (Entailment.mdp (decCongr _ _)
        (ball_alignment (ω.q ▹ A) (ω t))) (Entailment.K_left hFinite)
      simpa only [rew_ballLT] using
        And.intro hDec (ball_erasure (ω.q ▹ A) (ω t) hd' he')
  | @bex n A t _ ih =>
      intro ω
      obtain ⟨hd,he⟩ := ih (Rew.free.comp ω.q)
      have hd' : H ⊢ Dec (Rewriting.free (intuitionisticReading (ω.q ▹ A))) := by
        simpa only [TransitiveRewriting.comp_app, PNP.ReadingTranslation.reading_rew] using hd
      have he' : H ⊢ Rewriting.free (ω.q ▹ A)ᴺ 🡘
          Rewriting.free (intuitionisticReading (ω.q ▹ A)) := by
        simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation,
          PNP.ReadingTranslation.reading_rew] using he
      have hAll : H ⊢ ∀¹ (intuitionisticReading (ω.q ▹ A) ⋎ ∼intuitionisticReading (ω.q ▹ A)) := by
        apply OpenTheory.generalize
        simpa [Dec] using hd'
      have hFinite := Entailment.mdp
        (PNP.BoundedDecidability.bounded_decidable (intuitionisticReading (ω.q ▹ A)) (ω t)) hAll
      have hDec := Entailment.K_right hFinite
      have hDec' : H ⊢ Dec (intuitionisticReading ((ω.q ▹ A).bexsLT (ω t))) := by
        simpa using hDec
      simpa only [rew_bexsLT] using
        And.intro hDec' (bex_erasure (ω.q ▹ A) (ω t) he' hDec)


/-- The bounded grammar is closed under classical NNF negation. -/
theorem Bounded.neg {ξ : Type*} {n : Nat} {A : Semiformula ℒₒᵣ ξ n}
    (hA : Bounded A) : Bounded (∼A) := by
  induction hA with
  | matrix h => exact .matrix (by simpa using h)
  | and _ _ ihA ihB => simpa using Bounded.or ihA ihB
  | or _ _ ihA ihB => simpa using Bounded.and ihA ihB
  | @ball n A t _ ih => simpa [Semiformula.ballLT, Semiformula.bexsLT] using Bounded.bex (t := t) ih
  | @bex n A t _ ih => simpa [Semiformula.ballLT, Semiformula.bexsLT] using Bounded.ball (t := t) ih

theorem bounded_decidable (A : ArithmeticProposition) (hA : Bounded A) :
    H ⊢ Dec (intuitionisticReading A) := by
  simpa using (bounded_decidable_erasure_rew hA Rew.id).1

theorem bounded_erasure (A : ArithmeticProposition) (hA : Bounded A) :
    H ⊢ Aᴺ 🡘 intuitionisticReading A := by
  simpa using (bounded_decidable_erasure_rew hA Rew.id).2

/-- Erasure under a literal universal prefix over a bounded terminal matrix. -/
theorem prenexBounded_erasure_rew {ξ : Type*} {n : Nat} {A : Semiformula ℒₒᵣ ξ n}
    (hA : PrenexBounded A) : ∀ ω : Rew ℒₒᵣ ξ n Nat 0,
      H ⊢ (ω ▹ A)ᴺ 🡘 intuitionisticReading (ω ▹ A) := by
  induction hA with
  | matrix h => intro ω; exact (bounded_decidable_erasure_rew h ω).2
  | @universal n A _ ih =>
      intro ω
      have hi := ih (Rew.free.comp ω.q)
      have hi' : H ⊢ Rewriting.free (ω.q ▹ A)ᴺ 🡘
          Rewriting.free (intuitionisticReading (ω.q ▹ A)) := by
        simpa only [TransitiveRewriting.comp_app,
          ← Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew] using hi
      exact Entailment.E_intro
        (OpenTheory.allImp (Entailment.C_of_E_mp hi'))
        (OpenTheory.allImp (Entailment.C_of_E_mpr hi'))

theorem prenexBounded_erasure (A : ArithmeticProposition) (hA : PrenexBounded A) :
    H ⊢ Aᴺ 🡘 intuitionisticReading A := by
  simpa using prenexBounded_erasure_rew hA Rew.id

/-- Closed H decidability for the actual bounded sentence. -/
theorem heyting_bounded_decidable (A : ArithmeticSentence) (hA : Bounded A) :
    Heyting ⊢ intuitionisticReading A ⋎ ∼intuitionisticReading A := by
  apply OpenTheory.toTheory (T := H)
  simpa only [PNP.ReadingTranslation.reading_rew, Dec,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg] using
    (bounded_decidable_erasure_rew hA Rew.emb).1

/-- The closed arithmetic equivalence requested for a supported one-variable
matrix: the universal prefix is syntactic and the terminal matrix is bounded. -/
theorem heyting_universal_erasure (A : ArithmeticSemisentence 1) (hA : PrenexBounded A) :
    Heyting ⊢ ∀¹ (Aᴺ 🡘 intuitionisticReading A) := by
  have hi := prenexBounded_erasure_rew hA (Rew.free.comp Rew.emb)
  have hi' : H ⊢ Rewriting.free
      (Rewriting.emb (Aᴺ 🡘 intuitionisticReading A) : Semipropositionᵢ ℒₒᵣ 1) := by
    simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation,
      PNP.ReadingTranslation.reading_rew, LogicalConnective.HomClass.map_iff] using hi
  apply OpenTheory.toTheory (T := H)
  simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.generalize hi'

/-- Existential quantification preserves the proved matrix equivalence. -/
theorem heyting_existential_erasure (A : ArithmeticSemisentence 1) (hA : PrenexBounded A) :
    Heyting ⊢ (∃¹ Aᴺ) 🡘 (∃¹ intuitionisticReading A) := by
  have hi := prenexBounded_erasure_rew hA (Rew.free.comp Rew.emb)
  have hi' : H ⊢ Rewriting.free (Rewriting.emb Aᴺ : Semipropositionᵢ ℒₒᵣ 1) 🡘
      Rewriting.free (Rewriting.emb (intuitionisticReading A) : Semipropositionᵢ ℒₒᵣ 1) := by
    simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation,
      PNP.ReadingTranslation.reading_rew] using hi
  have he := Entailment.E_intro
    (OpenTheory.existsImp (Entailment.C_of_E_mp hi'))
    (OpenTheory.existsImp (Entailment.C_of_E_mpr hi'))
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_iff, Rewriting.app_exs, Rew.q_emb] using he

private theorem theory_iff_of_open_equiv {P Q : Sentenceᵢ ℒₒᵣ}
    (h : H ⊢ (P : Propositionᵢ ℒₒᵣ) 🡘 (Q : Propositionᵢ ℒₒᵣ)) :
    (Heyting ⊢ P) ↔ (Heyting ⊢ Q) := by
  constructor
  · intro hp
    exact OpenTheory.toTheory ((Entailment.iff_of_E h).mp (OpenTheory.ofTheory hp))
  · intro hq
    exact OpenTheory.toTheory ((Entailment.iff_of_E h).mpr (OpenTheory.ofTheory hq))

theorem existential_provability_erasure (A : ArithmeticSemisentence 1)
    (hA : PrenexBounded A) :
    (Heyting ⊢ ∃¹ Aᴺ) ↔ (Heyting ⊢ ∃¹ intuitionisticReading A) := by
  apply theory_iff_of_open_equiv
  simpa only [LogicalConnective.HomClass.map_iff] using
    OpenTheory.ofTheory (T := H) (heyting_existential_erasure A hA)

/-- Unwrapped certificate characterization for the genuinely supported syntax. -/
theorem existential_iff_pa_certificate (A : ArithmeticSemisentence 1)
    (hA : PrenexBounded A) :
    (Heyting ⊢ ∃¹ intuitionisticReading A) ↔
      ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] :=
  (existential_provability_erasure A hA).symm.trans
    (PNP.NegativeCertificates.negative_existential_iff_pa_certificate A)

private theorem stabilityCongr (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡘 Q) 🡒 ((∼∼P 🡒 P) 🡘 (∼∼Q 🡒 Q)) := by
  apply OpenTheory.ofPure
  int_prover 1024

theorem stability_provability_erasure (A : ArithmeticSemisentence 1)
    (hA : PrenexBounded A) :
    (Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) ↔
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A)) := by
  have he := OpenTheory.ofTheory (T := H) (heyting_existential_erasure A hA)
  have he' : H ⊢ ((∃¹ Aᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading A : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using he
  have hs := Entailment.mdp (stabilityCongr _ _) he'
  apply theory_iff_of_open_equiv
  simpa only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_neg] using hs

/-- Unwrapped R01: no hidden extraction or translation-erasure premise remains
for an explicit universal prefix over a bounded arithmetic matrix. -/
theorem stability_iff_conditional_pa_certificate (A : ArithmeticSemisentence 1)
    (hA : PrenexBounded A) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A)) ↔
      ∃ m : Nat, Peano ⊢ ((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)]) :=
  (stability_provability_erasure A hA).symm.trans
    (PNP.NegativeCertificates.stability_iff_conditional_pa_certificate A)

/-- Sentence-level erasure for the same explicit syntax. -/
theorem heyting_sentence_erasure (A : ArithmeticSentence) (hA : PrenexBounded A) :
    Heyting ⊢ Aᴺ 🡘 intuitionisticReading A := by
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_iff,
    ← Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew] using
    prenexBounded_erasure_rew hA Rew.emb

/-- PA and the faithful H reading agree on provability for the supported
universal/bounded syntax. The reverse implication uses the proved actual PA-to-H
translation and erasure, with no semantic H-completeness assumption. -/
theorem reading_provable_iff_pa (A : ArithmeticSentence) (hA : PrenexBounded A) :
    (Heyting ⊢ intuitionisticReading A) ↔ (Peano ⊢ A) := by
  constructor
  · intro h
    exact (PNP.HAClassicalEmbedding.reading_provable_iff A).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa h)
  · intro h
    have he := prenexBounded_erasure_rew hA Rew.emb
    have hn := OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting h)
    apply OpenTheory.toTheory (T := H)
    simpa only [PNP.ReadingTranslation.reading_rew] using
      (Entailment.iff_of_E he).mp (by
        simpa only [Semiformula.rew_doubleNegation] using hn)



private theorem closeBoundParameters {n : Nat} (A : Semisentenceᵢ ℒₒᵣ n)
    (h : ∀ ω : Rew ℒₒᵣ Empty n Nat 0, H ⊢ ω ▹ A) : Heyting ⊢ ∀¹* A := by
  induction n with
  | zero => exact OpenTheory.toTheory (h Rew.emb)
  | succ n ih =>
      rw [allClosure_succ]
      apply ih (∀¹ A)
      intro ω
      apply OpenTheory.generalize
      have hx := h (Rew.free.comp ω.q)
      simp only [TransitiveRewriting.comp_app] at hx
      exact hx

/-- Actual universal closure of bounded-formula decidability, including every
bound parameter. The closure is a formula in H, not a family of semantic facts. -/
theorem heyting_bounded_allClosure_decidable {n : Nat} (A : ArithmeticSemisentence n)
    (hA : Bounded A) : Heyting ⊢ ∀¹* (intuitionisticReading A ⋎ ∼intuitionisticReading A) := by
  apply closeBoundParameters
  intro ω
  simpa only [PNP.ReadingTranslation.reading_rew, Dec,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg] using
    (bounded_decidable_erasure_rew hA ω).1

/-- The universally closed negative-translation equivalence for an arbitrary
number of parameters and a literal universal/bounded arithmetic matrix. -/
theorem heyting_allClosure_erasure {n : Nat} (A : ArithmeticSemisentence n)
    (hA : PrenexBounded A) : Heyting ⊢ ∀¹* (Aᴺ 🡘 intuitionisticReading A) := by
  apply closeBoundParameters
  intro ω
  simpa only [← Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew,
    LogicalConnective.HomClass.map_iff] using prenexBounded_erasure_rew hA ω

end PNP.BoundedTranslation
