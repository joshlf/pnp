import PNP.TranslationErasure

/-!
Equality congruence and capture-avoiding formula transport inside intuitionistic
arithmetic `H`.

Function and relation congruences (`func_congr`, `rel_congr`) are derived from
universal quantifier-free schemas transferred from PA, and `formula_transport`
lifts them structurally across all intuitionistic connectives (including
implication in both directions) and both quantifiers to obtain `substitute_eq`
with no decidability premise.
-/
set_option maxHeartbeats 2000000

namespace PNP.EqualityTransport
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure

/-- Object-language equality atomic formula `s = t` in intuitionistic arithmetic
(`Semiformulaᵢ ℒₒᵣ ξ n`). -/
abbrev eqI {ξ : Type*} {n : Nat} (s t : Semiterm ℒₒᵣ ξ n) : Semiformulaᵢ ℒₒᵣ ξ n :=
  .rel Language.ORing.Rel.eq ![s,t]

/-- Reflexivity of object-language equality `t = t` inside `H`. -/
theorem eq_refl (t : SyntacticTerm ℒₒᵣ) : H ⊢ eqI t t := by
  exact equality_refl t

/-- Closing all `n` bound variables with universal quantifiers preserves the
`UniversalQF` syntactic fragment. -/
lemma universalQF_allClosure {ξ : Type*} {n : Nat}
    {A : Semiformula ℒₒᵣ ξ n} (hA : UniversalQF A) : UniversalQF (∀¹* A) := by
  induction n with
  | zero => exact hA
  | succ n ih =>
      simpa only [allClosure_succ] using ih (UniversalQF.universal hA)

/-- Transfer a PA-provable universal closure of a quantifier-free arithmetic
formula (`hA : A.Open`) into `H` and specialize its `n` bound variables to `ts`. -/
theorem qfSchema {n : Nat} (A : ArithmeticSemisentence n) (hA : A.Open)
    (h : Peano ⊢ ∀¹* A) (ts : Fin n → SyntacticTerm ℒₒᵣ) :
    H ⊢ intuitionisticReading ((Rewriting.emb A : ArithmeticSemiproposition n) ⇜ ts) := by
  have hc := (reading_provable_iff_pa (∀¹* A)
    (universalQF_allClosure (.matrix hA))).mpr h
  have ho := OpenTheory.ofTheory (T := H) hc
  simp only [reading_allClosure, Rewriting.emb_allClosure] at ho
  have hs := OpenTheory.specializeClosure ho ts
  simpa only [← PNP.ReadingTranslation.reading_rew] using hs

private theorem nnf2 (P Q R : Propositionᵢ ℒₒᵣ) :
    H ⊢ (∼P ⋎ (∼Q ⋎ R)) 🡒 P 🡒 Q 🡒 R := by
  apply OpenTheory.ofPure
  int_prover

private theorem nnf2Equiv (P Q R S : Propositionᵢ ℒₒᵣ) :
    H ⊢ (∼P ⋎ (∼Q ⋎ ((∼R ⋎ S) ⋏ (∼S ⋎ R)))) 🡒 P 🡒 Q 🡒 (R 🡘 S) := by
  apply OpenTheory.ofPure
  int_prover 2048

/-- Binary function congruence (`add`, `mul`), proved from a concrete universal
quantifier-free arithmetic schema rather than meta-level syntactic replacement. -/
theorem func_congr (f : Language.ORing.Func 2) (s t u v : SyntacticTerm ℒₒᵣ) :
    H ⊢ eqI s u 🡒 eqI t v 🡒
      eqI (.func f ![s,t]) (.func f ![u,v]) := by
  let A : ArithmeticSemisentence 4 :=
    “#0 = #2 → #1 = #3 → !!(Semiterm.func f ![#0,#1]) = !!(Semiterm.func f ![#2,#3])”
  have hA : A.Open := by simp [A, Semiformula.Open, Semiformula.Operator.eq_def]
  have hp : Peano ⊢ ∀¹* A := by
    apply complete.{0} Peano _
    intro V _ _
    simp only [models_iff, Semiformula.eval_allClosure]
    intro bv
    cases f <;> simp [A, Semiterm.val_func] <;> intro hs ht <;> simp [hs, ht]
  have hi := qfSchema A hA hp ![s,t,u,v]
  simp [A, intuitionisticReading, Semiformula.Operator.eq_def,
    Rewriting.subst,
    Matrix.fun_eq_vec_two] at hi
  exact Entailment.mdp (nnf2 _ _ _) hi

/-- Binary relation congruence (`eq`, `lt`) producing a two-way intuitionistic
equivalence inside `H`. -/
theorem rel_congr (r : Language.ORing.Rel 2) (s t u v : SyntacticTerm ℒₒᵣ) :
    H ⊢ eqI s u 🡒 eqI t v 🡒
      (Semiformulaᵢ.rel r ![s,t] 🡘 Semiformulaᵢ.rel r ![u,v]) := by
  let A : ArithmeticSemisentence 4 :=
    “#0 = #2” 🡒 “#1 = #3” 🡒
      (Semiformula.rel r ![#0,#1] 🡘 Semiformula.rel r ![#2,#3])
  have hA : A.Open := by simp [A, Semiformula.Open, Semiformula.Operator.eq_def]
  have hp : Peano ⊢ ∀¹* A := by
    apply complete.{0} Peano _
    intro V _ _
    simp only [models_iff, Semiformula.eval_allClosure]
    intro bv
    cases r <;> simp [A, Semiformula.eval_rel] <;> intro hs ht <;> simp [hs, ht]
  have hi := qfSchema A hA hp ![s,t,u,v]
  simp [A, intuitionisticReading, Semiformula.Operator.eq_def,
    Rewriting.subst, Semiformula.neg, Matrix.fun_eq_vec_two] at hi
  exact Entailment.mdp (nnf2Equiv _ _ _ _) hi


private theorem under2 {P A B R : Propositionᵢ ℒₒᵣ}
    (hr : H ⊢ A 🡒 B 🡒 R) (ha : H ⊢ P 🡒 A) (hb : H ⊢ P 🡒 B) : H ⊢ P 🡒 R := by
  have core : H ⊢ (A 🡒 B 🡒 R) 🡒 (P 🡒 A) 🡒 (P 🡒 B) 🡒 (P 🡒 R) := by
    apply OpenTheory.ofPure
    int_prover
  exact Entailment.mdp (Entailment.mdp (Entailment.mdp core hr) ha) hb

private theorem weakenProof {P A : Propositionᵢ ℒₒᵣ} (h : H ⊢ A) : H ⊢ P 🡒 A :=
  Entailment.mdp Entailment.implyK h

/-- Simultaneous term transport under an object-language antecedent `P`: if `P`
proves pointwise equality of substitutions `σ` and `τ` on all bound and free
variables, then `P` proves `σ t = τ t`. -/
theorem term_transport {ξ : Type*} {n : Nat} (t : Semiterm ℒₒᵣ ξ n)
    (σ τ : Rew ℒₒᵣ ξ n Nat 0) (P : Propositionᵢ ℒₒᵣ)
    (hb : ∀ i, H ⊢ P 🡒 eqI (σ #i) (τ #i))
    (hf : ∀ i, H ⊢ P 🡒 eqI (σ &i) (τ &i)) :
    H ⊢ P 🡒 eqI (σ t) (τ t) := by
  induction t with
  | bvar i => exact hb i
  | fvar i => exact hf i
  | @func k f v ih =>
      cases f with
      | zero =>
          simpa [Rew.func, Matrix.empty_eq, eqI] using
            (weakenProof (P := P) (eq_refl (Semiterm.func Language.ORing.Func.zero ![])))
      | one =>
          simpa [Rew.func, Matrix.empty_eq, eqI] using
            (weakenProof (P := P) (eq_refl (Semiterm.func Language.ORing.Func.one ![])))
      | add =>
          simp only [Rew.func]
          rw [Matrix.fun_eq_vec_two (σ ∘ v), Matrix.fun_eq_vec_two (τ ∘ v)]
          exact under2 (func_congr .add _ _ _ _) (ih 0) (ih 1)
      | mul =>
          simp only [Rew.func]
          rw [Matrix.fun_eq_vec_two (σ ∘ v), Matrix.fun_eq_vec_two (τ ∘ v)]
          exact under2 (func_congr .mul _ _ _ _) (ih 0) (ih 1)

private theorem andTransport (P A A' B B' : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡒 (A 🡘 A')) 🡒 (P 🡒 (B 🡘 B')) 🡒
      (P 🡒 ((A ⋏ B) 🡘 (A' ⋏ B'))) := by
  apply OpenTheory.ofPure
  int_prover 2048

private theorem orTransport (P A A' B B' : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡒 (A 🡘 A')) 🡒 (P 🡒 (B 🡘 B')) 🡒
      (P 🡒 ((A ⋎ B) 🡘 (A' ⋎ B'))) := by
  apply OpenTheory.ofPure
  int_prover 2048

private theorem impTransport (P A A' B B' : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡒 (A 🡘 A')) 🡒 (P 🡒 (B 🡘 B')) 🡒
      (P 🡒 ((A 🡒 B) 🡘 (A' 🡒 B'))) := by
  apply OpenTheory.ofPure
  int_prover 4096

private theorem iffLeft (P A B : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡒 (A 🡘 B)) 🡒 (P 🡒 A 🡒 B) := by
  apply OpenTheory.ofPure
  int_prover

private theorem iffRight (P A B : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡒 (A 🡘 B)) 🡒 (P 🡒 B 🡒 A) := by
  apply OpenTheory.ofPure
  int_prover

private theorem iffJoin (P A B : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡒 A 🡒 B) 🡒 (P 🡒 B 🡒 A) 🡒 (P 🡒 (A 🡘 B)) := by
  apply OpenTheory.ofPure
  int_prover

private theorem lifted_bound {ξ : Type*} {n : Nat}
    (σ τ : Rew ℒₒᵣ ξ n Nat 0) (P : Propositionᵢ ℒₒᵣ)
    (hb : ∀ i, H ⊢ P 🡒 eqI (σ #i) (τ #i)) (i : Fin (n+1)) :
    H ⊢ Rewriting.shift P 🡒
      eqI ((Rew.free.comp σ.q) #i) ((Rew.free.comp τ.q) #i) := by
  cases i using Fin.cases with
  | zero => simpa [Rew.comp_app, eqI] using
      (weakenProof (P := Rewriting.shift P) (eq_refl (&0)))
  | succ i =>
      simpa [Rew.comp_app, eqI, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using OpenTheory.shift (hb i)

private theorem lifted_free {ξ : Type*} {n : Nat}
    (σ τ : Rew ℒₒᵣ ξ n Nat 0) (P : Propositionᵢ ℒₒᵣ)
    (hf : ∀ i, H ⊢ P 🡒 eqI (σ &i) (τ &i)) (i : ξ) :
    H ⊢ Rewriting.shift P 🡒
      eqI ((Rew.free.comp σ.q) &i) ((Rew.free.comp τ.q) &i) := by
  simpa [Rew.comp_app, eqI, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using OpenTheory.shift (hf i)

/-- Structural equality transport for arbitrary intuitionistic formulas inside `H`.
The equality assumptions and resulting equivalence are object-language formulas;
implication is transported in both directions, and quantifiers use lifted
substitutions under the shifted antecedent `Rewriting.shift P`. -/
theorem formula_transport {ξ : Type*} {n : Nat} (A : Semiformulaᵢ ℒₒᵣ ξ n) :
    ∀ (σ τ : Rew ℒₒᵣ ξ n Nat 0) (P : Propositionᵢ ℒₒᵣ),
      (∀ i, H ⊢ P 🡒 eqI (σ #i) (τ #i)) →
      (∀ i, H ⊢ P 🡒 eqI (σ &i) (τ &i)) →
      H ⊢ P 🡒 ((σ ▹ A) 🡘 (τ ▹ A)) := by
  induction A using Semiformulaᵢ.rec' with
  | hFalsum =>
      intro σ τ P _ _
      apply OpenTheory.ofPure
      simp only [LogicalConnective.HomClass.map_bot]
      int_prover
  | hRel r v =>
      intro σ τ P hb hf
      cases r with
      | eq =>
        simp only [Semiformulaᵢ.rew_rel_eq_comp]
        rw [Matrix.fun_eq_vec_two (σ ∘ v), Matrix.fun_eq_vec_two (τ ∘ v)]
        exact under2 (rel_congr .eq _ _ _ _) (term_transport (v 0) σ τ P hb hf)
            (term_transport (v 1) σ τ P hb hf)
      | lt =>
        simp only [Semiformulaᵢ.rew_rel_eq_comp]
        rw [Matrix.fun_eq_vec_two (σ ∘ v), Matrix.fun_eq_vec_two (τ ∘ v)]
        exact under2 (rel_congr .lt _ _ _ _) (term_transport (v 0) σ τ P hb hf)
            (term_transport (v 1) σ τ P hb hf)
  | hAnd A B ihA ihB =>
      intro σ τ P hb hf
      exact Entailment.mdp (Entailment.mdp (andTransport _ _ _ _ _) (ihA σ τ P hb hf))
        (ihB σ τ P hb hf)
  | hOr A B ihA ihB =>
      intro σ τ P hb hf
      exact Entailment.mdp (Entailment.mdp (orTransport _ _ _ _ _) (ihA σ τ P hb hf))
        (ihB σ τ P hb hf)
  | hImp A B ihA ihB =>
      intro σ τ P hb hf
      exact Entailment.mdp (Entailment.mdp (impTransport _ _ _ _ _) (ihA σ τ P hb hf))
        (ihB σ τ P hb hf)
  | hAll A ih =>
      intro σ τ P hb hf
      have hi := ih (Rew.free.comp σ.q) (Rew.free.comp τ.q) (Rewriting.shift P)
        (lifted_bound σ τ P hb) (lifted_free σ τ P hf)
      simp only [TransitiveRewriting.comp_app] at hi
      have hab := OpenTheory.allImpUnder (Entailment.mdp (iffLeft _ _ _) hi)
      have hba := OpenTheory.allImpUnder (Entailment.mdp (iffRight _ _ _) hi)
      exact Entailment.mdp (Entailment.mdp (iffJoin _ _ _) hab) hba
  | hExs A ih =>
      intro σ τ P hb hf
      have hi := ih (Rew.free.comp σ.q) (Rew.free.comp τ.q) (Rewriting.shift P)
        (lifted_bound σ τ P hb) (lifted_free σ τ P hf)
      simp only [TransitiveRewriting.comp_app] at hi
      have hab := OpenTheory.existsImpUnder (Entailment.mdp (iffLeft _ _ _) hi)
      have hba := OpenTheory.existsImpUnder (Entailment.mdp (iffRight _ _ _) hi)
      exact Entailment.mdp (Entailment.mdp (iffJoin _ _ _) hab) hba

/-- Capture-avoiding equality substitution `s = t → (A/[s] ↔ A/[t])` in `H`,
for arbitrary remaining free parameters and arbitrary intuitionistic connectives
and quantifiers, with no decidability premise. -/
theorem substitute_eq (A : Semipropositionᵢ ℒₒᵣ 1) (s t : SyntacticTerm ℒₒᵣ) :
    H ⊢ eqI s t 🡒 (A/[s] 🡘 A/[t]) := by
  apply formula_transport A (Rew.subst ![s]) (Rew.subst ![t]) (eqI s t)
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  · intro i
    simpa [eqI] using (weakenProof (P := eqI s t) (eq_refl (&i)))

end PNP.EqualityTransport
