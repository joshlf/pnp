import PNP.BoundedTranslation
import PNP.StandardRoot
import PNP.Witnesses

/-! Negative-translation erasure and standard-root witness extraction across
visible existential polynomial-clock prefixes over `PrenexBounded` matrices. -/
namespace PNP.ExistentialClockErasure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.BoundedTranslation PNP.StandardRoot PNP.Witnesses PNP.LJPropositional
open PNP.TranslationErasure PNP.NegativeTranslation PNP.NegativeCertificates
open PNP.ObjectLogic PNP.ReadingTranslation Entailment

def rawCert (M : ArithmeticSemisentence 3) : ArithmeticSemisentence 1 := ∃¹ (∃¹ M)

private theorem fromInter {P Q : Propositionᵢ ℒₒᵣ} (h : LJ.Derivation.InterDerivation ℒₒᵣ P Q) :
    H ⊢ P 🡘 Q := OpenTheory.ofPure ⟨LJ.Derivation.positiveAnd
  (LJ.Derivation.positiveImply (h.1.cast (by simp)))
  (LJ.Derivation.positiveImply (h.2.cast (by simp)))⟩
private theorem negCongr {P Q : Propositionᵢ ℒₒᵣ} (h : H ⊢ P 🡘 Q) : H ⊢ ∼P 🡘 ∼Q :=
  E_intro (contra (C_of_E_mpr h)) (contra (C_of_E_mp h))
private theorem tneIff (P : Propositionᵢ ℒₒᵣ) : H ⊢ ∼∼∼P 🡘 ∼P := E_intro (contra dni) dni
private theorem negDoubleNegCongr {P Q : Propositionᵢ ℒₒᵣ} (h : H ⊢ P 🡘 ∼∼Q) : H ⊢ ∼P 🡘 ∼Q :=
  E_trans (negCongr h) (tneIff Q)

private theorem negForall_to_doubleNegExists (A B : Semipropositionᵢ ℒₒᵣ 1)
    (h : H ⊢ Rewriting.free (∼A) 🡘 Rewriting.free (∼B)) : H ⊢ ∼(∀¹ ∼A) 🡘 ∼∼(∃¹ B) :=
  E_trans (negCongr (E_intro (OpenTheory.allImp (C_of_E_mp h)) (OpenTheory.allImp (C_of_E_mpr h))))
    (fromInter (negForallNegIffDoubleNegExists B))

theorem open_doubleNeg_exists_doubleNeg (A : Semipropositionᵢ ℒₒᵣ 1) :
    H ⊢ ∼∼(∃¹ (∼∼A)) 🡘 ∼∼(∃¹ A) :=
  E_trans (fromInter (negForallNegIffDoubleNegExists (∼∼A)).symm)
    (negForall_to_doubleNegExists (∼∼A) A (by change H ⊢ ∼∼∼Rewriting.free A 🡘 ∼Rewriting.free A; exact tneIff _))

theorem heyting_doubleNeg_exists_doubleNeg (A : Semisentenceᵢ ℒₒᵣ 1) :
    Heyting ⊢ ∼∼(∃¹ (∼∼A)) 🡘 ∼∼(∃¹ A) := by
  apply OpenTheory.toTheory (T := H)
  simpa [LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg,
    Rewriting.app_exs, Rew.q_emb] using open_doubleNeg_exists_doubleNeg (Rewriting.emb A)

private theorem exists_erasure_rew {n : Nat} {A : ArithmeticSemisentence (n + 1)}
    (h : ∀ ω' : Rew ℒₒᵣ Empty (n + 1) Nat 0, H ⊢ ∼(ω' ▹ A)ᴺ 🡘 ∼intuitionisticReading (ω' ▹ A))
    (ω : Rew ℒₒᵣ Empty n Nat 0) : H ⊢ (ω ▹ (∃¹ A))ᴺ 🡘 ∼∼(intuitionisticReading (ω ▹ (∃¹ A))) := by
  simpa [intuitionisticReading] using negForall_to_doubleNegExists (ω.q ▹ A)ᴺ
    (intuitionisticReading (ω.q ▹ A)) (by
      simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation, reading_rew,
        LogicalConnective.HomClass.map_neg] using h (Rew.free.comp ω.q))

private theorem rawCert_erasure_rew {M : ArithmeticSemisentence 3} (hM : PrenexBounded M) :
    ∀ ω : Rew ℒₒᵣ Empty 1 Nat 0, H ⊢ (ω ▹ rawCert M)ᴺ 🡘 ∼∼(intuitionisticReading (ω ▹ rawCert M)) :=
  exists_erasure_rew fun ω' => negDoubleNegCongr <|
    exists_erasure_rew (fun ω'' => negCongr (prenexBounded_erasure_rew hM ω'')) ω'

theorem heyting_rawCert_doubleNeg_erasure (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) :
    Heyting ⊢ (∃¹ (rawCert M))ᴺ 🡘 ∼∼(∃¹ (intuitionisticReading (rawCert M))) := by
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg,
    ← Semiformula.rew_doubleNegation, reading_rew, intuitionisticReading] using
    exists_erasure_rew (fun ω => negDoubleNegCongr (rawCert_erasure_rew hM ω)) Rew.emb

theorem heyting_rawCert_instance_doubleNeg_erasure (M : ArithmeticSemisentence 3)
    (hM : PrenexBounded M) (e : Nat) : Heyting ⊢ ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])ᴺ 🡘
      ∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) := by
  apply OpenTheory.toTheory (T := H)
  simpa only [Rewriting.subst, TransitiveRewriting.comp_app, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, ← Semiformula.rew_doubleNegation, reading_rew]
    using rawCert_erasure_rew hM (Rew.emb.comp (Rew.subst ![↑e]))

theorem pa_iff_heyting_doubleNeg_rawCert (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) :
    (Peano ⊢ ∃¹ (rawCert M)) ↔ (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M)))) := by
  have he := OpenTheory.ofTheory (T := H) (heyting_rawCert_doubleNeg_erasure M hM)
  rw [LogicalConnective.HomClass.map_iff] at he
  have hn : H ⊢ (Rewriting.emb (∃¹ (rawCert M))ᴺ : Propositionᵢ ℒₒᵣ) 🡘 (Rewriting.emb (∼∼(∃¹ (rawCert M)ᴺ)) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation] using fromInter (negForallNegIffDoubleNegExists ((Rewriting.emb (rawCert M) : ArithmeticSemiproposition 1)ᴺ))
  have hiff := iff_of_E (E_trans (E_symm hn) he)
  exact (pa_existential_iff_heyting_double_negation (rawCert M)).trans
    ⟨fun h => OpenTheory.toTheory (hiff.mp (OpenTheory.ofTheory h)),
     fun h => OpenTheory.toTheory (hiff.mpr (OpenTheory.ofTheory h))⟩

theorem heyting_rawCert_has_pa_certificate (M : ArithmeticSemisentence 3)
    (h : Heyting ⊢ ∃¹ (intuitionisticReading (rawCert M))) :
    ∃ e : Nat, Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  (heyting_standard_witness (intuitionisticReading (rawCert M)) h).elim fun e he =>
    ⟨e, (reading_instance_provable_iff (rawCert M) e).mp he⟩

private def existsIntro₃ (B : Semisentenceᵢ ℒₒᵣ 3) (t₀ t₁ t₂ : ClosedTerm ℒₒᵣ)
    (d : Heyting.Proof (B ⇜ ![t₀, t₁, t₂])) : Heyting.Proof (∃¹ (∃¹ (∃¹ B))) := by
  have hcl (ω : Rew ℒₒᵣ Empty 0 Empty 0) (u : ClosedTerm ℒₒᵣ) : ω u = u := by
    rw [show ω = Rew.id by ext x; exact Fin.elim0 x; exact Empty.elim x]; simp
  have hrew : Rew.subst ![t₀, t₁, t₂] = (Rew.subst ![t₀]).comp ((Rew.subst ![t₁]).q.comp (Rew.subst ![t₂]).q.q) := by
    ext j
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      · rfl
      · exact (hcl ((Rew.subst ![t₀]).comp Rew.bShift) t₁).symm
      · exact (hcl (((Rew.subst ![t₀]).comp (Rew.subst ![t₁]).q).comp (Rew.bShift.comp Rew.bShift)) t₂).symm
      · exact (Nat.not_lt_of_ge (Nat.le_add_left 3 _) hj).elim
    · exact Empty.elim j
  let A₂ : Semisentenceᵢ ℒₒᵣ 1 := ∃¹ ((Rew.subst ![t₂]).q.q ▹ B)
  let A₃ : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst ![t₁]).q ▹ ((Rew.subst ![t₂]).q.q ▹ B)
  have d₃ := existsIntro A₃ t₀ (by simpa [A₃, Rewriting.subst, ← TransitiveRewriting.comp_app, ← hrew] using d)
  exact existsIntro (∃¹ (∃¹ B)) t₂ (by simpa [A₂, Rewriting.subst] using existsIntro A₂ t₁ (by simpa [A₂, A₃, Rewriting.subst] using d₃))

theorem heyting_rawCert_exists_iff_pa_instance (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) :
    (Heyting ⊢ ∃¹ (intuitionisticReading (rawCert M))) ↔
      ∃ e c k : Nat, Peano ⊢ (M ⇜ ![(↑k : ClosedTerm ℒₒᵣ), (↑c : ClosedTerm ℒₒᵣ), (↑e : ClosedTerm ℒₒᵣ)]) := by
  refine ⟨fun h => ?_, ?_⟩
  · classical
    by_contra hn
    choose Mod hMod using fun i : Nat × Nat × Nat => exists_countermodel _ fun hp => hn ⟨i.1, i.2.1, i.2.2, hp⟩
    obtain ⟨d⟩ := h; obtain ⟨e, c, k, hf⟩ := heyting_sound (fun i => (Mod i).Domain) d
    have htr := (reading_truth (V := (Mod (e, c, k)).Domain) M
      (arithmeticEmbeddings (fun i => (Mod i).Domain) (e, c, k) ∘ ![k, c, e]) Empty.elim).mp
      (by simpa [leaf, Truth, Empty.eq_elim] using persistence _ _ (intuitionisticReading M) ![k, c, e] Empty.elim hf (e, c, k))
    have hval : (Semiterm.val (M := (Mod (e, c, k)).Domain) ![] Empty.elim ∘
        ⇑(Rew.subst ![(↑k : ClosedTerm ℒₒᵣ), (↑c : ClosedTerm ℒₒᵣ), (↑e : ClosedTerm ℒₒᵣ)]) ∘ Semiterm.bvar) =
        (arithmeticEmbeddings (fun i => (Mod i).Domain) (e, c, k) ∘ ![k, c, e]) := by
      funext j; rcases j with ⟨_ | _ | _ | _, hj⟩ <;> first
        | exact (Nat.not_lt_of_ge (Nat.le_add_left 3 _) hj).elim
        | (simp [Function.comp_def, Matrix.empty_eq, arithmeticEmbeddings, numeral_eq_natCast, Tarski.Structure.numeral_eq_numeral, natCastEmbedding]; rfl)
    apply hMod (e, c, k); simp only [models_iff, Rewriting.subst, Semiformula.eval_rew, hval]
    simpa only [Function.comp_def, Empty.eq_elim] using htr
  · rintro ⟨e, c, k, hp⟩
    obtain ⟨d⟩ : Heyting ⊢ (intuitionisticReading M ⇜ ![(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) := by
      simpa only [Rewriting.subst, reading_rew] using (reading_provable_iff_pa _ (hM.rew _)).mpr hp
    exact ⟨existsIntro₃ (intuitionisticReading M) ↑k ↑c ↑e d⟩

private theorem pa_reading_equiv (A : ArithmeticSentence) : Peano ⊢ classicalReading (intuitionisticReading A) 🡘 A :=
  complete.{0} Peano _ fun V _ _ => by simpa [models_iff, Truth] using reading_truth (V := V) A ![] Empty.elim

theorem heyting_rawCert_stability_conditional_certificate (M : ArithmeticSemisentence 3)
    (hs : Heyting ⊢ (∼∼(∃¹ (intuitionisticReading (rawCert M))) 🡒 ∃¹ (intuitionisticReading (rawCert M)))) :
    ∃ e : Nat, Peano ⊢ ((∃¹ (rawCert M)) 🡒 (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) := by
  obtain ⟨e, he⟩ := heyting_negative_premise_witness (∃¹ (intuitionisticReading (rawCert M))) (intuitionisticReading (rawCert M)) hs
  have hnum : numeralInstance (intuitionisticReading (rawCert M)) e = intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) := by
    simp [numeralInstance, Rewriting.subst, reading_rew]
  exact ⟨e, C_trans (C_of_E_mpr (pa_reading_equiv (∃¹ (rawCert M))))
    (C_trans he (hnum ▸ C_of_E_mp (pa_reading_equiv _)))⟩

theorem heyting_rawCert_stability_has_pa_certificate (M : ArithmeticSemisentence 3) (h_exists : Peano ⊢ ∃¹ (rawCert M))
    (hs : Heyting ⊢ (∼∼(∃¹ (intuitionisticReading (rawCert M))) 🡒 ∃¹ (intuitionisticReading (rawCert M)))) :
    ∃ e : Nat, Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  (heyting_rawCert_stability_conditional_certificate M hs).elim fun e he => ⟨e, mdp he h_exists⟩

theorem rawCert_faithful_consequences (M : ArithmeticSemisentence 3) (hM : PrenexBounded M)
    (h_exists : Peano ⊢ ∃¹ (rawCert M)) (h_no_named : ∀ e : Nat, Peano ⊬ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M)))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading (rawCert M))) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading (rawCert M))) 🡒 ∃¹ (intuitionisticReading (rawCert M)))) :=
  have hnn := (pa_iff_heyting_doubleNeg_rawCert M hM).mp h_exists
  have hnot := fun h => (heyting_rawCert_has_pa_certificate M h).elim h_no_named
  ⟨hnn, hnot, not_stable hnn hnot⟩

theorem rawCert_negative_consequences (M : ArithmeticSemisentence 3)
    (h_exists : Peano ⊢ ∃¹ (rawCert M)) (h_no_named : ∀ e : Nat, Peano ⊬ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ (rawCert M)ᴺ)) ∧ (Heyting ⊬ ∃¹ (rawCert M)ᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ (rawCert M)ᴺ) 🡒 ∃¹ (rawCert M)ᴺ)) :=
  have hnn := (pa_existential_iff_heyting_double_negation (rawCert M)).mp h_exists
  have hnot := fun h => ((negative_existential_iff_pa_certificate (rawCert M)).mp h).elim h_no_named
  ⟨hnn, hnot, not_stable hnn hnot⟩

end PNP.ExistentialClockErasure
