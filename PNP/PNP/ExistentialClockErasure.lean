import PNP.BoundedTranslation
import PNP.StandardRoot
import PNP.Witnesses

/-!
# Double-Negation Erasure Across Existential Clock Prefixes (`PNP.ExistentialClockErasure`)

This module extends `PNP.BoundedTranslation` and `PNP.Witnesses` from single-existential
`PrenexBounded` certificates to formulas `rawCert M := ∃¹ (∃¹ M)` carrying two
existential quantifiers (modeling a polynomial clock `∃ c k, M(k, c, e)` over a
`PrenexBounded` 3-ary matrix `M`):

1. **Double-negation erasure (`open_doubleNeg_exists_doubleNeg`,
   `heyting_rawCert_doubleNeg_erasure`, `heyting_rawCert_instance_doubleNeg_erasure`)**:
   Proves inside `Heyting` that the Gödel-Gentzen negative translation of
   `∃¹ (rawCert M)` (and of any numeral instance `(rawCert M)/[↑e]`) collapses
   to a single outer double negation `∼∼` around the faithful intuitionistic
   reading, provided `PrenexBounded M`.
2. **Classical-to-Heyting equivalence (`pa_iff_heyting_doubleNeg_rawCert`)**:
   `Peano ⊢ ∃¹ (rawCert M)` iff `Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M)))`.
3. **Standard-root witness extraction (`heyting_rawCert_has_pa_certificate`,
   `heyting_rawCert_exists_iff_pa_instance`, `heyting_rawCert_stability_conditional_certificate`)**:
   Extracts standard numerals `e` (or full triples `(e, c, k)`) from `Heyting`
   provability or double-negation stability of `∃¹ (intuitionisticReading (rawCert M))`,
   using the standard-root Kripke model.
4. **Packaged non-extractability consequences (`rawCert_faithful_consequences`,
   `rawCert_negative_consequences`)**: Combines (2) and (3) to turn any PA
   separation (`Peano ⊢ ∃¹ (rawCert M)` with no PA-provable standard `e : Nat`)
   into `Heyting ⊢ ∼∼∃¹`, `Heyting ⊬ ∃¹`, and unprovability of double-negation
   stability in `Heyting`.
-/

namespace PNP.ExistentialClockErasure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.BoundedTranslation PNP.StandardRoot PNP.Witnesses PNP.LJPropositional
open PNP.TranslationErasure PNP.NegativeTranslation PNP.NegativeCertificates
open PNP.ObjectLogic PNP.ReadingTranslation Entailment OpenTheory
open Semiformula (doubleNegation)

/-- Wraps a 3-ary matrix `M` (variable order `(k, c, e)`) in two existential
quantifiers `∃¹ (∃¹ M)`, leaving program code `e` as the single free bound
variable `#0`. -/
def rawCert (M : ArithmeticSemisentence 3) : ArithmeticSemisentence 1 := ∃¹ (∃¹ M)

private theorem fromInter {P Q : Propositionᵢ ℒₒᵣ} (h : LJ.Derivation.InterDerivation ℒₒᵣ P Q) :
    H ⊢ P 🡘 Q := ofPure ⟨LJ.Derivation.positiveAnd
  (LJ.Derivation.positiveImply (h.1.cast (zero_add _).symm))
  (LJ.Derivation.positiveImply (h.2.cast (zero_add _).symm))⟩
private theorem negCongr {P Q : Propositionᵢ ℒₒᵣ} (h : H ⊢ P 🡘 Q) : H ⊢ ∼P 🡘 ∼Q :=
  E_intro (contra (C_of_E_mpr h)) (contra (C_of_E_mp h))
private theorem tneIff (P : Propositionᵢ ℒₒᵣ) : H ⊢ ∼∼∼P 🡘 ∼P := E_intro (contra dni) dni
private theorem negDoubleNegCongr {P Q : Propositionᵢ ℒₒᵣ} (h : H ⊢ P 🡘 ∼∼Q) : H ⊢ ∼P 🡘 ∼Q :=
  E_trans (negCongr h) (tneIff Q)

private theorem negForall_to_doubleNegExists (A B : Semipropositionᵢ ℒₒᵣ 1)
    (h : H ⊢ Rewriting.free (∼A) 🡘 Rewriting.free (∼B)) : H ⊢ ∼(∀¹ ∼A) 🡘 ∼∼(∃¹ B) :=
  E_trans (negCongr (E_intro (allImp (C_of_E_mp h)) (allImp (C_of_E_mpr h))))
    (fromInter (negForallNegIffDoubleNegExists B))

/-- Open-theory intuitionistic equivalence `∼∼(∃¹ (∼∼A)) ↔ ∼∼(∃¹ A)`. -/
theorem open_doubleNeg_exists_doubleNeg (A : Semipropositionᵢ ℒₒᵣ 1) :
    H ⊢ ∼∼(∃¹ (∼∼A)) 🡘 ∼∼(∃¹ A) :=
  E_trans (fromInter (negForallNegIffDoubleNegExists (∼∼A)).symm)
    (negForall_to_doubleNegExists (∼∼A) A (by change H ⊢ ∼∼∼Rewriting.free A 🡘 ∼Rewriting.free A; exact tneIff _))

/-- Sentence-level `Heyting` equivalence `∼∼(∃¹ (∼∼A)) ↔ ∼∼(∃¹ A)`. -/
theorem heyting_doubleNeg_exists_doubleNeg (A : Semisentenceᵢ ℒₒᵣ 1) :
    Heyting ⊢ ∼∼(∃¹ (∼∼A)) 🡘 ∼∼(∃¹ A) := by
  apply toTheory (T := H); simpa only [LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg,
    Rewriting.app_exs, Rew.q_emb] using open_doubleNeg_exists_doubleNeg (Rewriting.emb A)

-- One-step erasure across an existential quantifier: `∼Aᴺ ↔ ∼(intuitionisticReading A)` lifts to `(∃¹ A)ᴺ ↔ ∼∼(∃¹ intuitionisticReading A)`.
private theorem exists_erasure_rew {n : Nat} {A : ArithmeticSemisentence (n + 1)}
    (h : ∀ ω' : Rew ℒₒᵣ Empty (n + 1) Nat 0, H ⊢ ∼doubleNegation (ω' ▹ A) 🡘 ∼intuitionisticReading (ω' ▹ A))
    (ω : Rew ℒₒᵣ Empty n Nat 0) : H ⊢ doubleNegation (ω ▹ (∃¹ A)) 🡘 ∼∼(intuitionisticReading (ω ▹ (∃¹ A))) := by
  simpa [intuitionisticReading] using negForall_to_doubleNegExists (doubleNegation (ω.q ▹ A))
    (intuitionisticReading (ω.q ▹ A)) (by
      simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation, reading_rew,
        LogicalConnective.HomClass.map_neg] using h (Rew.free.comp ω.q))

private theorem rawCert_erasure_rew {M : ArithmeticSemisentence 3} (hM : PrenexBounded M) :
    ∀ ω : Rew ℒₒᵣ Empty 1 Nat 0, H ⊢ doubleNegation (ω ▹ rawCert M) 🡘 ∼∼(intuitionisticReading (ω ▹ rawCert M)) :=
  exists_erasure_rew fun ω' => negDoubleNegCongr <|
    exists_erasure_rew (fun ω'' => negCongr (prenexBounded_erasure_rew hM ω'')) ω'

/-- For any `PrenexBounded` 3-ary matrix `M`, `Heyting` proves that the
negative translation of `∃¹ (rawCert M)` is equivalent to
`∼∼(∃¹ (intuitionisticReading (rawCert M)))`. -/
theorem heyting_rawCert_doubleNeg_erasure (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) :
    Heyting ⊢ (doubleNegation (∃¹ (rawCert M))) 🡘 ∼∼(∃¹ (intuitionisticReading (rawCert M))) := by
  apply toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg,
    ← Semiformula.rew_doubleNegation, reading_rew, intuitionisticReading] using
    exists_erasure_rew (fun ω => negDoubleNegCongr (rawCert_erasure_rew hM ω)) Rew.emb

/-- Instance-level double-negation erasure for a fixed standard code `e : Nat`:
`Heyting` proves `((rawCert M)/[↑e])ᴺ ↔ ∼∼(intuitionisticReading ((rawCert M)/[↑e]))`. -/
theorem heyting_rawCert_instance_doubleNeg_erasure (M : ArithmeticSemisentence 3)
    (hM : PrenexBounded M) (e : Nat) : Heyting ⊢ doubleNegation ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) 🡘
      ∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) := by
  apply toTheory (T := H)
  simpa only [Rewriting.subst, TransitiveRewriting.comp_app, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, ← Semiformula.rew_doubleNegation, reading_rew]
    using rawCert_erasure_rew hM (Rew.emb.comp (Rew.subst ![↑e]))

/-- Classical `Peano` provability of `∃¹ (rawCert M)` is equivalent to
`Heyting` provability of `∼∼(∃¹ (intuitionisticReading (rawCert M)))` whenever
`PrenexBounded M`. -/
theorem pa_iff_heyting_doubleNeg_rawCert (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) :
    (Peano ⊢ ∃¹ (rawCert M)) ↔ (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M)))) := by
  have he := ofTheory (heyting_rawCert_doubleNeg_erasure M hM)
  rw [LogicalConnective.HomClass.map_iff] at he
  have hn : H ⊢ (Rewriting.emb (doubleNegation (∃¹ (rawCert M))) : Propositionᵢ ℒₒᵣ) 🡘 (Rewriting.emb (∼∼(∃¹ doubleNegation (rawCert M))) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation] using fromInter (negForallNegIffDoubleNegExists ((doubleNegation (Rewriting.emb (rawCert M) : ArithmeticSemiproposition 1))))
  have hiff := iff_of_E (E_trans (E_symm hn) he)
  exact (pa_existential_iff_heyting_double_negation (rawCert M)).trans
    ⟨fun h => toTheory (hiff.mp (ofTheory h)),
     fun h => toTheory (hiff.mpr (ofTheory h))⟩

/-- Any `Heyting` proof of `∃¹ (intuitionisticReading (rawCert M))` yields a
standard program code `e : Nat` with `Peano ⊢ (rawCert M)/[↑e]`. -/
theorem heyting_rawCert_has_pa_certificate (M : ArithmeticSemisentence 3)
    (h : Heyting ⊢ ∃¹ (intuitionisticReading (rawCert M))) :
    ∃ e : Nat, Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  (heyting_standard_witness (intuitionisticReading (rawCert M)) h).elim fun e he => ⟨e, (reading_instance_provable_iff (rawCert M) e).mp he⟩

private def existsIntro₃ (B : Semisentenceᵢ ℒₒᵣ 3) (t₀ t₁ t₂ : ClosedTerm ℒₒᵣ)
    (d : Heyting.Proof (B ⇜ ![t₀, t₁, t₂])) : Heyting.Proof (∃¹ (∃¹ (∃¹ B))) := by
  have hcl (ω : Rew ℒₒᵣ Empty 0 Empty 0) (u : ClosedTerm ℒₒᵣ) : ω u = u :=
    (by ext x; exact x.elim0; exact x.elim : ω = Rew.id) ▸ rfl
  have hrew : Rew.subst ![t₀, t₁, t₂] = (Rew.subst ![t₀]).comp ((Rew.subst ![t₁]).q.comp (Rew.subst ![t₂]).q.q) := by
    ext j
    · refine Fin.cases rfl (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0)) j
      · exact (hcl ((Rew.subst ![t₀]).comp Rew.bShift) t₁).symm
      · exact (hcl (((Rew.subst ![t₀]).comp (Rew.subst ![t₁]).q).comp (Rew.bShift.comp Rew.bShift)) t₂).symm
    · exact Empty.elim j
  let A₂ := ∃¹ ((Rew.subst ![t₂]).q.q ▹ B)
  let A₃ := (Rew.subst ![t₁]).q ▹ ((Rew.subst ![t₂]).q.q ▹ B)
  have d₃ := existsIntro A₃ t₀ (by simpa [A₃, Rewriting.subst, ← TransitiveRewriting.comp_app, ← hrew] using d)
  exact existsIntro (∃¹ (∃¹ B)) t₂ (by simpa [A₂, Rewriting.subst] using existsIntro A₂ t₁ (by simpa [A₂, A₃, Rewriting.subst] using d₃))

/-- Full triple extraction equivalence for a `PrenexBounded` 3-ary matrix `M`:
`Heyting ⊢ ∃¹ (intuitionisticReading (rawCert M))` iff there exist standard
numerals `e c k : Nat` with `Peano ⊢ M ⇜ ![↑k, ↑c, ↑e]`. -/
theorem heyting_rawCert_exists_iff_pa_instance (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) :
    (Heyting ⊢ ∃¹ (intuitionisticReading (rawCert M))) ↔
      ∃ e c k : Nat, Peano ⊢ (M ⇜ ![(↑k : ClosedTerm ℒₒᵣ), (↑c : ClosedTerm ℒₒᵣ), (↑e : ClosedTerm ℒₒᵣ)]) := by
  refine ⟨fun h => ?_, ?_⟩
  -- Forward: glue PA countermodels indexed by `(e, c, k) : Nat × Nat × Nat` below a standard root.
  · classical
    by_contra hn
    choose Mod hMod using fun i : Nat × Nat × Nat => exists_countermodel _ fun hp => hn ⟨i.1, i.2.1, i.2.2, hp⟩
    obtain ⟨d⟩ := h; obtain ⟨e, c, k, hf⟩ := heyting_sound (fun i => (Mod i).Domain) d
    have htr := (reading_truth (V := (Mod (e, c, k)).Domain) M
      (arithmeticEmbeddings (fun i => (Mod i).Domain) (e, c, k) ∘ ![k, c, e]) Empty.elim).mp
      (by simpa only [leaf, Truth, Empty.eq_elim] using persistence _ _ (intuitionisticReading M) ![k, c, e] Empty.elim hf (e, c, k))
    have hval : (Semiterm.val (M := (Mod (e, c, k)).Domain) ![] Empty.elim ∘
        ⇑(Rew.subst ![(↑k : ClosedTerm ℒₒᵣ), (↑c : ClosedTerm ℒₒᵣ), (↑e : ClosedTerm ℒₒᵣ)]) ∘ Semiterm.bvar) =
        (arithmeticEmbeddings (fun i => (Mod i).Domain) (e, c, k) ∘ ![k, c, e]) := by
      funext j; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun l => l.elim0)) j <;>
        (simp [Function.comp_def, Matrix.empty_eq, arithmeticEmbeddings, numeral_eq_natCast, Tarski.Structure.numeral_eq_numeral, natCastEmbedding]; rfl)
    apply hMod (e, c, k); simp only [models_iff, Rewriting.subst, Semiformula.eval_rew, hval]
    simpa only [Function.comp_def, Empty.eq_elim] using htr
  -- Backward: transfer the `PrenexBounded` PA theorem to `Heyting` and introduce the three existentials.
  · rintro ⟨e, c, k, hp⟩
    obtain ⟨d⟩ : Heyting ⊢ (intuitionisticReading M ⇜ ![↑k, ↑c, ↑e]) := by
      simpa only [Rewriting.subst, reading_rew] using (reading_provable_iff_pa _ (hM.rew _)).mpr hp
    exact ⟨existsIntro₃ (intuitionisticReading M) ↑k ↑c ↑e d⟩

private theorem pa_reading_equiv (A : ArithmeticSentence) : Peano ⊢ classicalReading (intuitionisticReading A) 🡘 A :=
  complete.{0} Peano _ fun V _ _ => by simpa [models_iff, Truth] using reading_truth (V := V) A ![] Empty.elim

/-- Double-negation stability of `∃¹ (intuitionisticReading (rawCert M))` in
`Heyting` yields a single standard program code `e : Nat` with
`Peano ⊢ (∃¹ (rawCert M)) → (rawCert M)/[↑e]`. -/
theorem heyting_rawCert_stability_conditional_certificate (M : ArithmeticSemisentence 3)
    (hs : Heyting ⊢ (∼∼(∃¹ (intuitionisticReading (rawCert M))) 🡒 ∃¹ (intuitionisticReading (rawCert M)))) :
    ∃ e : Nat, Peano ⊢ ((∃¹ (rawCert M)) 🡒 (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) := by
  obtain ⟨e, he⟩ := heyting_negative_premise_witness (∃¹ (intuitionisticReading (rawCert M))) (intuitionisticReading (rawCert M)) hs
  have hnum : numeralInstance (intuitionisticReading (rawCert M)) e = intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) := by
    simp [numeralInstance, Rewriting.subst, reading_rew]
  exact ⟨e, C_trans (C_of_E_mpr (pa_reading_equiv (∃¹ (rawCert M))))
    (C_trans he (hnum ▸ C_of_E_mp (pa_reading_equiv _)))⟩

/-- Combining `Peano ⊢ ∃¹ (rawCert M)` with `Heyting`-provable double-negation
stability yields a standard program code `e : Nat` with `Peano ⊢ (rawCert M)/[↑e]`. -/
theorem heyting_rawCert_stability_has_pa_certificate (M : ArithmeticSemisentence 3) (h_exists : Peano ⊢ ∃¹ (rawCert M))
    (hs : Heyting ⊢ (∼∼(∃¹ (intuitionisticReading (rawCert M))) 🡒 ∃¹ (intuitionisticReading (rawCert M)))) :
    ∃ e : Nat, Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  (heyting_rawCert_stability_conditional_certificate M hs).elim fun e he => ⟨e, mdp he h_exists⟩

/-- Faithful `Heyting` separation from a PA unextractability witness: given
`PrenexBounded M`, `Peano ⊢ ∃¹ (rawCert M)`, and `∀ e, Peano ⊬ (rawCert M)/[↑e]`,
`Heyting` proves `∼∼(∃¹ (intuitionisticReading (rawCert M)))` while proving
neither `∃¹ (intuitionisticReading (rawCert M))` nor its double-negation stability. -/
theorem rawCert_faithful_consequences (M : ArithmeticSemisentence 3) (hM : PrenexBounded M)
    (h_exists : Peano ⊢ ∃¹ (rawCert M)) (h_no_named : ∀ e : Nat, Peano ⊬ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M)))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading (rawCert M))) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading (rawCert M))) 🡒 ∃¹ (intuitionisticReading (rawCert M)))) :=
  have hnn := (pa_iff_heyting_doubleNeg_rawCert M hM).mp h_exists
  have hnot := fun h => (heyting_rawCert_has_pa_certificate M h).elim h_no_named
  ⟨hnn, hnot, not_stable hnn hnot⟩

/-- Negative-translation `Heyting` separation from a PA unextractability witness:
for any 3-ary matrix `M` with `Peano ⊢ ∃¹ (rawCert M)` and no PA-provable
standard instance `(rawCert M)/[↑e]`, `Heyting` proves `∼∼(∃¹ (rawCert M)ᴺ)`
while proving neither `∃¹ (rawCert M)ᴺ` nor its double-negation stability. -/
theorem rawCert_negative_consequences (M : ArithmeticSemisentence 3)
    (h_exists : Peano ⊢ ∃¹ (rawCert M)) (h_no_named : ∀ e : Nat, Peano ⊬ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ doubleNegation (rawCert M))) ∧ (Heyting ⊬ ∃¹ doubleNegation (rawCert M)) ∧ (Heyting ⊬ (∼∼(∃¹ doubleNegation (rawCert M)) 🡒 ∃¹ doubleNegation (rawCert M))) :=
  have hnn := (pa_existential_iff_heyting_double_negation (rawCert M)).mp h_exists
  have hnot := fun h => ((negative_existential_iff_pa_certificate (rawCert M)).mp h).elim h_no_named
  ⟨hnn, hnot, not_stable hnn hnot⟩

end PNP.ExistentialClockErasure
