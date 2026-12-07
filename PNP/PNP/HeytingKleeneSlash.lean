import PNP.StandardRoot
import PNP.EqualityTransport
import PNP.OpenInduction

/-!
# Kleene/Aczel Slash and Numerical Existence for Heyting Arithmetic (`PNP.HeytingKleeneSlash`)

This module implements the Kleene/Aczel slash (`Slash`) and glued realizability
(`Glue A := (Heyting ⊢ A) ∧ Slash A`) over closed intuitionistic arithmetic
sentences `Sentenceᵢ ℒₒᵣ` for `StandardRoot.Heyting`, proves soundness across
all `LJ` sequent rules and every axiom of `Heyting` (including `PeanoMinus` and
closed parameterized induction `boundedSuccInd`), and establishes:

1. **Consistency (`heyting_unprovable_falsum`)**: `Heyting ⊬ ⊥`, proved directly
   from `Slash`-soundness without appeal to classical models.
2. **Full numerical existence property (`heyting_numerical_existence`)**: Every
   existential theorem `Heyting ⊢ ∃¹ A` yields a standard numeral `n : Nat`
   with an explicit `Heyting` derivation `Heyting ⊢ A/[↑n]`.
3. **Disjunction property (`heyting_disjunction_property`)**: Every disjunctive
   theorem `Heyting ⊢ A ⋎ B` satisfies `(Heyting ⊢ A) ∨ (Heyting ⊢ B)`.
4. **Presentation equivalence (`openTheory_provable_iff`, `openHeyting_provable_iff`)**:
   Shows that `StandardRoot.Heyting` (with closed `boundedSuccInd`),
   `OpenInduction.H` (the open-theory lift of `Heyting`), and `OpenHeyting`
   (the sentence-level presentation closing open-parameter induction instances
   `succIndI φ`) prove the exact same closed sentences, transferring numerical
   existence and the disjunction property to `OpenHeyting`.

## Modeling Note

`heyting_numerical_existence` and `heyting_disjunction_property` operate on the
intuitionistic arithmetic object theory `StandardRoot.Heyting` (and `OpenHeyting`).
The proof-object translations `openHeytingToHeyting` and `heytingToOpenHeyting`
use `Classical.choice` to pick derivations witnessing axiom provability and are
therefore marked `noncomputable`.
-/

namespace PNP.HeytingKleeneSlash

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.EqualityTransport PNP.LJPropositional
open LogicalConnective.HomClass (map_and map_or map_imply map_iff)
open Entailment (mdp and₃ or₁ or₂ verum implyK iff_of_E)

private abbrev HOpen : OpenTheory ℒₒᵣ := ⟨Heyting⟩

/-! ## 1. Kleene/Aczel Slash and Glued Realizability -/

/-- Kleene/Aczel slash predicate over closed intuitionistic arithmetic sentences
`Sentenceᵢ ℒₒᵣ`, defined by well-founded recursion on formula complexity. Each
compound clause glues `Heyting` provability onto the recursive `Slash` condition
so that implication and universal/existential witnesses carry explicit
provability certificates. -/
def Slash : Sentenceᵢ ℒₒᵣ → Prop
  | .falsum => False
  | .rel r ts => Truth (V := Nat) ![] Empty.elim (.rel r ts)
  | .and A B => ((Heyting ⊢ A) ∧ Slash A) ∧ ((Heyting ⊢ B) ∧ Slash B)
  | .or A B => ((Heyting ⊢ A) ∧ Slash A) ∨ ((Heyting ⊢ B) ∧ Slash B)
  | .imp A B => ((Heyting ⊢ A) ∧ Slash A) → ((Heyting ⊢ B) ∧ Slash B)
  | .all A => ∀ n : Nat, (Heyting ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)]) ∧ Slash (A/[(↑n : ClosedTerm ℒₒᵣ)])
  | .exs A => ∃ n : Nat, (Heyting ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)]) ∧ Slash (A/[(↑n : ClosedTerm ℒₒᵣ)])
termination_by A => A.complexity
decreasing_by
  all_goals
    simp only [Semiformulaᵢ.complexity_and', Semiformulaᵢ.complexity_or', Semiformulaᵢ.complexity_imp',
      Semiformulaᵢ.complexity_all', Semiformulaᵢ.complexity_exs', Rewriting.subst, Semiformulaᵢ.complexity_rew]
    first | exact Nat.lt_succ_of_le (Nat.le_max_left _ _) | exact Nat.lt_succ_of_le (Nat.le_max_right _ _) | exact Nat.lt_succ_self _

/-- Glued realizability combines `Heyting` provability with `Slash`. -/
def Glue (A : Sentenceᵢ ℒₒᵣ) : Prop := (Heyting ⊢ A) ∧ Slash A

/-- Unfolding lemma for `Slash ⊥`. -/
@[simp] theorem slash_falsum : Slash (⊥ : Sentenceᵢ ℒₒᵣ) ↔ False := by conv_lhs => unfold Slash
/-- Unfolding lemma for `Slash` on closed atomic relations (standard-model truth in `Nat`). -/
@[simp] theorem slash_rel {k : Nat} (r : (ℒₒᵣ).Rel k) (ts : Fin k → ClosedTerm ℒₒᵣ) :
    Slash (.rel r ts) ↔ Truth (V := Nat) ![] Empty.elim (.rel r ts) := by conv_lhs => unfold Slash
/-- Unfolding lemma for `Slash (A ⋏ B)` in terms of `Glue`. -/
@[simp] theorem slash_and (A B : Sentenceᵢ ℒₒᵣ) : Slash (A ⋏ B) ↔ Glue A ∧ Glue B := by
  (conv_lhs => unfold Slash); rfl
/-- Unfolding lemma for `Slash (A ⋎ B)` in terms of `Glue`. -/
@[simp] theorem slash_or (A B : Sentenceᵢ ℒₒᵣ) : Slash (A ⋎ B) ↔ Glue A ∨ Glue B := by
  (conv_lhs => unfold Slash); rfl
/-- Unfolding lemma for `Slash (A 🡒 B)` in terms of `Glue`. -/
@[simp] theorem slash_imp (A B : Sentenceᵢ ℒₒᵣ) : Slash (A 🡒 B) ↔ (Glue A → Glue B) := by
  (conv_lhs => unfold Slash); rfl
/-- Unfolding lemma for `Slash (∀¹ A)` in terms of `Glue` at every standard numeral `↑n`. -/
@[simp] theorem slash_all (A : Semisentenceᵢ ℒₒᵣ 1) :
    Slash (∀¹ A) ↔ ∀ n : Nat, Glue (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  (conv_lhs => unfold Slash); rfl
/-- Unfolding lemma for `Slash (∃¹ A)` in terms of `Glue` at a witnessing standard numeral `↑n`. -/
@[simp] theorem slash_exs (A : Semisentenceᵢ ℒₒᵣ 1) :
    Slash (∃¹ A) ↔ ∃ n : Nat, Glue (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  (conv_lhs => unfold Slash); rfl

private theorem theory_by_axiom {T : Theoryᵢ ℒₒᵣ} {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ T) : T ⊢ A :=
  OpenTheory.toTheory (OpenTheory.byAxiom (T := ⟨T⟩) hA)

private theorem heyting_mp {A B : Sentenceᵢ ℒₒᵣ}
    (hab : Heyting ⊢ A 🡒 B) (ha : Heyting ⊢ A) : Heyting ⊢ B := by
  rcases hab with ⟨dab⟩; rcases ha with ⟨da⟩; exact ⟨PNP.ObjectLogic.mp dab da⟩

private theorem heyting_and {A B : Sentenceᵢ ℒₒᵣ} (ha : Heyting ⊢ A) (hb : Heyting ⊢ B) : Heyting ⊢ A ⋏ B :=
  OpenTheory.toTheory (T := HOpen) <| mdp (mdp and₃ (OpenTheory.ofTheory ha)) (OpenTheory.ofTheory hb)
private theorem heyting_or_left {A B : Sentenceᵢ ℒₒᵣ} (ha : Heyting ⊢ A) : Heyting ⊢ A ⋎ B :=
  OpenTheory.toTheory (T := HOpen) <| mdp or₁ (OpenTheory.ofTheory ha)
private theorem heyting_or_right {A B : Sentenceᵢ ℒₒᵣ} (hb : Heyting ⊢ B) : Heyting ⊢ A ⋎ B :=
  OpenTheory.toTheory (T := HOpen) <| mdp or₂ (OpenTheory.ofTheory hb)

private theorem heyting_exists_intro {A : Semisentenceᵢ ℒₒᵣ 1}
    (t : ClosedTerm ℒₒᵣ) (h : Heyting ⊢ A/[t]) : Heyting ⊢ ∃¹ A := by
  have ho : HOpen ⊢ (Rewriting.emb A)/[(Rew.emb t : SyntacticTerm ℒₒᵣ)] := by
    simpa only [Rewriting.emb_subst_eq_subst_coe₁] using OpenTheory.ofTheory (T := HOpen) h
  have he := mdp (OpenTheory.existsIntro (Rewriting.emb A) (Rew.emb t)) ho
  exact OpenTheory.toTheory (T := HOpen) (by simpa only [Rewriting.app_exs, Rew.q_emb] using he)

private theorem heyting_specialize {A : Semisentenceᵢ ℒₒᵣ 1}
    (h : Heyting ⊢ ∀¹ A) (t : ClosedTerm ℒₒᵣ) : Heyting ⊢ A/[t] := by
  have ho : HOpen ⊢ ∀¹ (Rewriting.emb A) := by
    simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.ofTheory (T := HOpen) h
  exact OpenTheory.toTheory (T := HOpen)
    (by simpa only [← Rewriting.emb_subst_eq_subst_coe₁] using OpenTheory.specialize ho (Rew.emb t))

private theorem heyting_specializeClosure {k : Nat} {A : Semisentenceᵢ ℒₒᵣ k}
    (h : Heyting ⊢ ∀¹* A) (ts : Fin k → ClosedTerm ℒₒᵣ) : Heyting ⊢ A ⇜ ts := by
  have ho : HOpen ⊢ ∀¹* (Rewriting.emb A) := by
    simpa only [Rewriting.emb_allClosure] using OpenTheory.ofTheory (T := HOpen) h
  exact OpenTheory.toTheory (T := HOpen) (by
    simpa only [← Rewriting.emb_subst_eq_subst_emb] using
      OpenTheory.specializeClosure ho fun i => Rew.emb (ts i))

/-! ## 2. Closed-Term Evaluation and Substitution Bridge -/

/-- Standard natural-number value of a closed `ℒₒᵣ` term. -/
def closedEval (t : ClosedTerm ℒₒᵣ) : Nat := Semiterm.val (M := Nat) ![] Empty.elim t

/-- Evaluating a canonical numeral `↑n` in `Nat` returns `n`. -/
@[simp] theorem closedEval_numeral (n : Nat) : closedEval (↑n : ClosedTerm ℒₒᵣ) = n := by
  simp [closedEval, Tarski.Structure.numeral_eq_numeral]

/-- Every true quantifier-free classical arithmetic sentence is provable in `Heyting`
under its faithful intuitionistic reading (proved by transferring `Nat`-truth
to all `Peano` models via `natCastEmbedding` and applying `TranslationErasure`). -/
theorem heyting_of_open_eval {A : ArithmeticSentence} (hA : A.Open)
    (ht : A.Eval (M := Nat) ![] Empty.elim) : Heyting ⊢ intuitionisticReading A := by
  apply (PNP.TranslationErasure.reading_provable_iff_pa A (.matrix hA)).mpr
  apply complete.{0} Peano A
  intro V _ _
  have hemb := Semiformula.eval_hom_iff_of_open (natCastEmbedding V) hA (e₁ := ![]) (ε₁ := Empty.elim)
  simpa [models_iff, Matrix.empty_eq, Empty.eq_elim] using hemb.mp ht

/-- Every closed atomic relation true in `Nat` is provable in `Heyting`. -/
theorem heyting_of_atom_truth {k : Nat} {r : (ℒₒᵣ).Rel k} {ts : Fin k → ClosedTerm ℒₒᵣ}
    (ht : Truth (V := Nat) ![] Empty.elim (.rel r ts)) : Heyting ⊢ .rel r ts :=
  heyting_of_open_eval (A := Semiformula.rel r ts) (by simp) ht

/-- Two closed terms with equal standard values are provably equal in `Heyting`. -/
theorem heyting_eq_of_closedEval_eq {s t : ClosedTerm ℒₒᵣ}
    (h : closedEval s = closedEval t) : Heyting ⊢ eqI s t :=
  heyting_of_atom_truth (show closedEval s = closedEval t from h)

/-- Every closed `ℒₒᵣ` term is provably equal in `Heyting` to its evaluated numeral. -/
theorem closedTerm_eq_numeral (t : ClosedTerm ℒₒᵣ) : Heyting ⊢ eqI t (↑(closedEval t)) :=
  heyting_eq_of_closedEval_eq (by simp)

/-- Sentence-level equality substitution in `Heyting` (lifted from
`EqualityTransport.substitute_eq`). -/
theorem heyting_substitute_eq (A : Semisentenceᵢ ℒₒᵣ 1) (s t : ClosedTerm ℒₒᵣ) :
    Heyting ⊢ eqI s t 🡒 (A/[s] 🡘 A/[t]) := by
  have hs := EqualityTransport.substitute_eq (Rewriting.emb A) (Rew.emb s) (Rew.emb t)
  have heq : Rewriting.emb (eqI s t) = eqI (Rew.emb s : SyntacticTerm ℒₒᵣ) (Rew.emb t) := by
    simp only [eqI, Semiformulaᵢ.rew_rel, Semiformulaᵢ.rel.injEq, heq_eq_eq, true_and]
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with | zero => rfl | succ m => exact m.elim0
  exact OpenTheory.toTheory (T := PNP.TranslationErasure.H) (by
    simpa only [map_imply, map_iff,
      Rewriting.emb_subst_eq_subst_coe₁, heq] using hs)

private lemma emb_substs_eq {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k) (u : Fin k → ClosedTerm ℒₒᵣ) :
    (Rew.embSubsts (fun i => (Rew.emb (u i) : SyntacticTerm ℒₒᵣ))) ▹ B = Rewriting.emb (B ⇜ u) := by
  unfold Rewriting.emb Rewriting.subst; rw [← TransitiveRewriting.comp_app]
  exact Rewriting.smul_ext' (by ext x; simp [Rew.comp_app]; exact Empty.elim x)

/-- Simultaneous closed-term congruence in `Heyting`: if two closed-term tuples
`u, v` agree pointwise under `closedEval`, then `Heyting ⊢ (B ⇜ u) ↔ (B ⇜ v)`. -/
theorem heyting_substs_equiv {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k)
    (u v : Fin k → ClosedTerm ℒₒᵣ) (huv : ∀ i, closedEval (u i) = closedEval (v i)) :
    Heyting ⊢ (B ⇜ u) 🡘 (B ⇜ v) := by
  let σ : Rew ℒₒᵣ Empty k Nat 0 := Rew.embSubsts fun i => Rew.emb (u i)
  let τ : Rew ℒₒᵣ Empty k Nat 0 := Rew.embSubsts fun i => Rew.emb (v i)
  have ht : PNP.TranslationErasure.H ⊢ (⊤ : Propositionᵢ ℒₒᵣ) 🡒 ((σ ▹ B) 🡘 (τ ▹ B)) := by
    apply EqualityTransport.formula_transport B σ τ ⊤
    · intro i
      have heq := OpenTheory.ofTheory (T := PNP.TranslationErasure.H)
        (heyting_eq_of_closedEval_eq (huv i))
      exact mdp implyK
        (by simpa [σ, τ, eqI, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using heq)
    · exact fun i => i.elim
  have hiff := mdp ht verum
  rw [emb_substs_eq B u, emb_substs_eq B v] at hiff
  exact OpenTheory.toTheory (T := PNP.TranslationErasure.H)
    (by simpa only [map_iff] using hiff)

/-- Provability-level congruence for closed-term tuples with identical standard
values under `closedEval`. -/
theorem heyting_substs_iff {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k)
    (u v : Fin k → ClosedTerm ℒₒᵣ) (huv : ∀ i, closedEval (u i) = closedEval (v i)) :
    (Heyting ⊢ (B ⇜ u)) ↔ (Heyting ⊢ (B ⇜ v)) := by
  have he : HOpen ⊢ (Rewriting.emb (B ⇜ u)) 🡘 (Rewriting.emb (B ⇜ v)) := by
    simpa only [map_iff] using
      OpenTheory.ofTheory (T := HOpen) (heyting_substs_equiv B u v huv)
  exact ⟨fun h => OpenTheory.toTheory (T := HOpen) ((iff_of_E he).mp (OpenTheory.ofTheory (T := HOpen) h)),
    fun h => OpenTheory.toTheory (T := HOpen) ((iff_of_E he).mpr (OpenTheory.ofTheory (T := HOpen) h))⟩

private lemma subst_q_closed {k : Nat} (B : Semisentenceᵢ ℒₒᵣ (k + 1))
    (u : Fin k → ClosedTerm ℒₒᵣ) (t : ClosedTerm ℒₒᵣ) :
    (((Rew.subst u).q ▹ B)/[t]) = B ⇜ (t :> u) := by
  unfold Rewriting.subst; rw [← TransitiveRewriting.comp_app]
  exact Rewriting.smul_ext' (by ext x; (cases x using Fin.cases <;> simp [Rew.comp_app]); exact Empty.elim x)

/-- `Slash` is invariant under replacing closed term arguments by other closed
terms with the same `closedEval` value. -/
theorem slash_substs_congr {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k) :
    ∀ (u v : Fin k → ClosedTerm ℒₒᵣ),
      (∀ i, closedEval (u i) = closedEval (v i)) → (Slash (B ⇜ u) ↔ Slash (B ⇜ v)) := by
  induction B using Semiformulaᵢ.rec' with
  | hFalsum => intro _ _ _; rfl
  | hRel r ts =>
      intro u v huv
      have hv : (fun j => (u j).val (M := Nat) ![] Empty.elim) =
          fun j => (v j).val (M := Nat) ![] Empty.elim := funext huv
      simp only [Rewriting.subst, Semiformulaᵢ.rew_rel, slash_rel]
      rw [← Semiformulaᵢ.rew_rel, ← Rewriting.subst, ← Semiformulaᵢ.rew_rel,
        ← Rewriting.subst, truth_substs, truth_substs, hv]
  | hAnd B₁ B₂ ih₁ ih₂ =>
      intro u v huv; simp only [map_and, slash_and, Glue]
      exact and_congr (and_congr (heyting_substs_iff B₁ u v huv) (ih₁ u v huv))
        (and_congr (heyting_substs_iff B₂ u v huv) (ih₂ u v huv))
  | hOr B₁ B₂ ih₁ ih₂ =>
      intro u v huv; simp only [map_or, slash_or, Glue]
      exact or_congr (and_congr (heyting_substs_iff B₁ u v huv) (ih₁ u v huv))
        (and_congr (heyting_substs_iff B₂ u v huv) (ih₂ u v huv))
  | hImp B₁ B₂ ih₁ ih₂ =>
      intro u v huv; simp only [map_imply, slash_imp, Glue]
      exact imp_congr (and_congr (heyting_substs_iff B₁ u v huv) (ih₁ u v huv))
        (and_congr (heyting_substs_iff B₂ u v huv) (ih₂ u v huv))
  | hAll B₁ ih =>
      intro u v huv; simp only [Rewriting.app_all, slash_all, subst_q_closed, Glue]
      refine forall_congr' fun n => ?_
      have huv' : ∀ i, closedEval (((↑n : ClosedTerm ℒₒᵣ) :> u) i) =
          closedEval (((↑n : ClosedTerm ℒₒᵣ) :> v) i) := Fin.cases rfl huv
      exact and_congr (heyting_substs_iff B₁ _ _ huv') (ih _ _ huv')
  | hExs B₁ ih =>
      intro u v huv; simp only [Rewriting.app_exs, slash_exs, subst_q_closed, Glue]
      refine exists_congr fun n => ?_
      have huv' : ∀ i, closedEval (((↑n : ClosedTerm ℒₒᵣ) :> u) i) =
          closedEval (((↑n : ClosedTerm ℒₒᵣ) :> v) i) := Fin.cases rfl huv
      exact and_congr (heyting_substs_iff B₁ _ _ huv') (ih _ _ huv')

/-- `Glue` is invariant under replacing closed term arguments by other closed
terms with the same `closedEval` value. -/
theorem glue_substs_congr {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k)
    (u v : Fin k → ClosedTerm ℒₒᵣ) (huv : ∀ i, closedEval (u i) = closedEval (v i)) :
    Glue (B ⇜ u) ↔ Glue (B ⇜ v) :=
  and_congr (heyting_substs_iff B u v huv) (slash_substs_congr B u v huv)

/-- Closed-term substitution bridge: `Glue (A/[t])` agrees with `Glue` at `↑(closedEval t)`. -/
theorem glue_subst_closedEval (A : Semisentenceᵢ ℒₒᵣ 1) (t : ClosedTerm ℒₒᵣ) :
    Glue (A/[t]) ↔ Glue (A/[(↑(closedEval t) : ClosedTerm ℒₒᵣ)]) :=
  glue_substs_congr A ![t] ![(↑(closedEval t) : ClosedTerm ℒₒᵣ)] fun i => by
    rcases Subsingleton.elim i 0 with rfl; simp

/-! ## 3. Numeral Environments and Fundamental Theorem for `LJ` -/

/-- Closing open formulas by replacing each free variable `&x` with `↑(σ x)`. -/
def envRew (σ : Nat → Nat) : Rew ℒₒᵣ Nat 0 Empty 0 :=
  Rew.rewrite fun x => (↑(σ x) : ClosedTerm ℒₒᵣ)

/-- `envRew σ` acts as the identity on already-closed sentences embedded into
open propositions. -/
@[simp] theorem envRew_emb (σ : Nat → Nat) (A : Sentenceᵢ ℒₒᵣ) :
    envRew σ ▹ (A : Propositionᵢ ℒₒᵣ) = A := by
  change envRew σ ▹ Rewriting.emb A = A
  rw [Rewriting.rew_emb_eq_emb]; unfold Rewriting.emb; simp

/-- Applying `envRew (x :>ₙ σ)` after `Rewriting.shift` discards the newly
prepended head numeral `x` and recovers `envRew σ`. -/
@[simp] theorem envRew_shift (σ : Nat → Nat) (x : Nat) (B : Propositionᵢ ℒₒᵣ) :
    envRew (x :>ₙ σ) ▹ Rewriting.shift B = envRew σ ▹ B := by
  unfold Rewriting.shift; rw [← TransitiveRewriting.comp_app]
  exact Rewriting.smul_ext' (by ext i; exact i.elim0; simp [envRew, Rew.comp_app])

/-- Closing `Rewriting.free A` under `x :>ₙ σ` substitutes `↑x` for the freed
bound variable `#0` and closes remaining free variables by `σ`. -/
@[simp] theorem envRew_free (σ : Nat → Nat) (x : Nat) (A : Semipropositionᵢ ℒₒᵣ 1) :
    envRew (x :>ₙ σ) ▹ Rewriting.free A = ((envRew σ).q ▹ A)/[(↑x : ClosedTerm ℒₒᵣ)] := by
  unfold Rewriting.free Rewriting.subst
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  apply Rewriting.smul_ext'
  ext i
  · cases i using Fin.cases with | zero => simp [envRew, Rew.comp_app] | succ j => exact j.elim0
  · simp [envRew, Rew.comp_app]

/-- `envRew σ` distributes over single-variable substitution `A/[t]`. -/
@[simp] theorem envRew_subst (σ : Nat → Nat) (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    envRew σ ▹ (A/[t]) = ((envRew σ).q ▹ A)/[envRew σ t] := by
  unfold Rewriting.subst; rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  apply Rewriting.smul_ext'
  ext i
  · cases i using Fin.cases with | zero => simp [Rew.comp_app] | succ j => exact j.elim0
  · simp [Rew.comp_app]

private theorem heyting_of_closed_list (axs : List (Sentenceᵢ ℒₒᵣ)) (B : Sentenceᵢ ℒₒᵣ)
    (d : ((axs : Multiset (Sentenceᵢ ℒₒᵣ)).map Rewriting.emb ⊢ᴸᴶ¹ (B : Propositionᵢ ℒₒᵣ)))
    (h : ∀ A ∈ axs, Heyting ⊢ A) : Heyting ⊢ B := by
  induction axs generalizing B with
  | nil => exact ⟨⟨0, by simp, d.cast (by simp)⟩⟩
  | cons A axs ih =>
      have di : (axs : Multiset (Sentenceᵢ ℒₒᵣ)).map Rewriting.emb ⊢ᴸᴶ¹ ((A 🡒 B : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) :=
        LJ.Derivation.positiveImply (φ := (A : Propositionᵢ ℒₒᵣ)) (ψ := (B : Propositionᵢ ℒₒᵣ))
          (d.cast (by simp only [Multiset.map_coe, List.map_cons]; rw [add_comm]; rfl))
      exact heyting_mp (ih (A 🡒 B) di fun C hC => h C (List.mem_cons_of_mem _ hC)) (h A List.mem_cons_self)

private theorem heyting_of_closed_multiset (M : Multiset (Sentenceᵢ ℒₒᵣ)) (B : Sentenceᵢ ℒₒᵣ)
    (d : M.map Rewriting.emb ⊢ᴸᴶ¹ (B : Propositionᵢ ℒₒᵣ)) (hM : ∀ A ∈ M, Heyting ⊢ A) :
    Heyting ⊢ B := by
  induction M using Quot.ind with | mk axs => exact heyting_of_closed_list axs B d hM

/-- Any open `LJ` derivation whose numeral-closed hypotheses hold in `Heyting`
yields a `Heyting` proof of its numeral-closed conclusion. -/
theorem heyting_of_derivation {Γ : LJ.Sequent ℒₒᵣ} {B : Propositionᵢ ℒₒᵣ}
    (d : Γ ⊢ᴸᴶ¹ some B) (σ : Nat → Nat) (hΓ : ∀ C ∈ Γ, Heyting ⊢ (envRew σ ▹ C)) :
    Heyting ⊢ (envRew σ ▹ B) := by
  let f : Nat → SyntacticTerm ℒₒᵣ := fun x => Rew.emb (envRew σ &x)
  have hf : Rew.rewrite f = (Rew.emb : Rew ℒₒᵣ Empty 0 Nat 0).comp (envRew σ) := by
    ext i; exact i.elim0; rfl
  have happ : ∀ C : Propositionᵢ ℒₒᵣ, Rew.rewrite f ▹ C = Rewriting.emb (envRew σ ▹ C) :=
    fun C => by rw [hf, TransitiveRewriting.comp_app]
  have dr : (Γ.map (envRew σ ▹ ·)).map Rewriting.emb ⊢ᴸᴶ¹ (Rewriting.emb (envRew σ ▹ B) : Propositionᵢ ℒₒᵣ) :=
    (d.rewrite f).cast (by simp [Multiset.map_map, happ]) (by simp [LJ.Head.rewrite, happ])
  exact heyting_of_closed_multiset _ _ dr fun A hA => by
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hA; exact hΓ C hC

/-- Glued realizability lifted to optional `LJ` succedent heads (`none` denotes
the empty succedent, interpreted as `False`). -/
def GlueHead (σ : Nat → Nat) : LJ.Head ℒₒᵣ → Prop
  | none => False
  | some A => Glue (envRew σ ▹ A)

/-- Empty `LJ` succedent `none` has `GlueHead` value `False`. -/
@[simp] theorem glueHead_none (σ : Nat → Nat) : GlueHead σ none ↔ False := Iff.rfl
/-- Singleton `LJ` succedent `some A` has `GlueHead` value `Glue (envRew σ ▹ A)`. -/
@[simp] theorem glueHead_some (σ : Nat → Nat) (A : Propositionᵢ ℒₒᵣ) :
    GlueHead σ (some A) ↔ Glue (envRew σ ▹ A) := Iff.rfl

private abbrev GlueCtx (σ : Nat → Nat) (Γ : LJ.Sequent ℒₒᵣ) : Prop := ∀ C ∈ Γ, Glue (envRew σ ▹ C)

private theorem mem_add_atom {Γ φ σ} (h : GlueCtx σ (Γ + {φ})) : GlueCtx σ Γ ∧ Glue (envRew σ ▹ φ) :=
  ⟨fun C hC => h C (Multiset.mem_add.mpr (Or.inl hC)), h φ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self φ)))⟩

private theorem add_atom_mem {Γ φ σ} (hΓ : GlueCtx σ Γ) (hφ : Glue (envRew σ ▹ φ)) : GlueCtx σ (Γ + {φ}) :=
  fun C hC => (Multiset.mem_add.mp hC).elim (hΓ C) fun hc => Multiset.mem_singleton.mp hc ▸ hφ

private theorem hd_glue {Γ B σ} (d : Γ ⊢ᴸᴶ¹ some B) (hΓ : GlueCtx σ Γ) : Heyting ⊢ (envRew σ ▹ B) :=
  heyting_of_derivation d σ fun C hC => (hΓ C hC).1

private theorem glue_shift_map {Γ σ n} (hΓ : GlueCtx σ Γ) : GlueCtx (n :>ₙ σ) (Γ.map Rewriting.shift) :=
  fun _ hA => (Multiset.mem_map.mp hA).elim fun B hB => hB.2 ▸ (envRew_shift σ n B).symm ▸ hΓ B hB.1

/-- Fundamental soundness theorem for intuitionistic sequent calculus `LJ` with
respect to glued realizability `Glue`: under any numeral environment `σ`, if
every antecedent formula satisfies `Glue`, then the succedent satisfies `GlueHead`. -/
theorem lj_slash_sound {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ}
    (d : Γ ⊢ᴸᴶ¹ Ξ) (σ : Nat → Nat) (hΓ : ∀ C ∈ Γ, Glue (envRew σ ▹ C)) : GlueHead σ Ξ := by
  induction d generalizing σ with
  | identity => exact hΓ _ (by simp)
  | cut dA _ ihA ih => exact ih σ (add_atom_mem (Multiset.forall_mem_add.mp hΓ).2 (ihA σ (Multiset.forall_mem_add.mp hΓ).1))
  | contraction _ ih => exact ih σ (by rw [← add_assoc]; exact add_atom_mem hΓ (mem_add_atom hΓ).2)
  | weakening _ ih => exact ih σ fun C hC => hΓ C (Multiset.mem_add.mpr (Or.inl hC))
  | weakeningRight _ ih => exact (ih σ hΓ).elim
  | verum => exact ⟨hd_glue .verum hΓ, by simp [Semiformulaᵢ.verum_def]⟩
  | falsum => exact (slash_falsum.mp (hΓ ⊥ (by simp)).2).elim
  | positiveImply d ih =>
      exact ⟨hd_glue (.positiveImply d) hΓ, by simpa only [map_imply, slash_imp, glueHead_some] using fun hA => ih σ (add_atom_mem hΓ hA)⟩
  | negativeImply _ _ ihA ihB =>
      have h := mem_add_atom hΓ; have h12 := Multiset.forall_mem_add.mp h.1
      have hi' := h.2.2; simp only [map_imply, slash_imp] at hi'
      exact ihB σ (add_atom_mem h12.2 (hi' (ihA σ h12.1)))
  | positiveAnd dA dB ihA ihB =>
      exact ⟨hd_glue (.positiveAnd dA dB) hΓ, by simpa only [map_and, slash_and, glueHead_some] using And.intro (ihA σ hΓ) (ihB σ hΓ)⟩
  | negativeAnd _ ih =>
      have h := mem_add_atom hΓ; have hab := h.2.2; simp only [map_and, slash_and] at hab
      exact ih σ (by rw [← add_assoc]; exact add_atom_mem (add_atom_mem h.1 hab.1) hab.2)
  | positiveOrLeft d ih =>
      exact ⟨hd_glue (.positiveOrLeft d) hΓ, by simpa only [map_or, slash_or, glueHead_some] using Or.inl (ih σ hΓ)⟩
  | positiveOrRight d ih =>
      exact ⟨hd_glue (.positiveOrRight d) hΓ, by simpa only [map_or, slash_or, glueHead_some] using Or.inr (ih σ hΓ)⟩
  | negativeOr _ _ ihA ihB =>
      have h := mem_add_atom hΓ; have ho := h.2.2; simp only [map_or, slash_or] at ho
      exact ho.elim (fun hA => ihA σ (add_atom_mem h.1 hA)) (fun hB => ihB σ (add_atom_mem h.1 hB))
  | positiveForall d ih =>
      refine ⟨hd_glue (.positiveForall d) hΓ, ?_⟩; simp only [Rewriting.app_all, slash_all]; intro n
      simpa only [glueHead_some, envRew_free] using ih (n :>ₙ σ) (glue_shift_map hΓ)
  | negativeForall _ ih =>
      have h := mem_add_atom hΓ; have hall' := h.2.2; simp only [Rewriting.app_all, slash_all] at hall'
      -- Instantiate the universal hypothesis at the standard numeral `closedEval (envRew σ t)` and transport back via `glue_subst_closedEval`.
      exact ih σ (add_atom_mem h.1 (by rw [envRew_subst]; exact (glue_subst_closedEval _ _).mpr (hall' _)))
  | positiveExists d ih =>
      refine ⟨hd_glue (.positiveExists d) hΓ, ?_⟩; simp only [Rewriting.app_exs, slash_exs]
      exact ⟨closedEval (envRew σ _), (glue_subst_closedEval _ _).mp (by simpa only [glueHead_some, envRew_subst] using ih σ hΓ)⟩
  | negativeExists d ih =>
      rename_i Ξ A
      have h := mem_add_atom hΓ; have he := h.2.2; simp only [Rewriting.app_exs, slash_exs] at he
      rcases he with ⟨n, hn⟩
      have hd := ih (n :>ₙ σ) (add_atom_mem (glue_shift_map h.1) ((envRew_free σ n A).symm ▸ hn))
      cases Ξ with | none => exact hd | some B => simpa only [LJ.Head.shift, Option.map_some, glueHead_some, envRew_shift] using hd

/-! ## 4. Slash Validity of Base and Parameterized Induction Axioms -/

private abbrev numSub {k : Nat} (bv : Fin k → Nat) : Fin k → ClosedTerm ℒₒᵣ :=
  fun i => (↑(bv i) : ClosedTerm ℒₒᵣ)

private lemma numSub_val {k : Nat} (bv : Fin k → Nat) :
    (fun i => (numSub bv i).val (M := Nat) ![] Empty.elim) = bv :=
  funext fun i => closedEval_numeral (bv i)

private lemma numSub_cons {k : Nat} (m : Nat) (bv : Fin k → Nat) :
    ((↑m : ClosedTerm ℒₒᵣ) :> numSub bv) = numSub (m :> bv) :=
  funext fun i => by cases i using Fin.cases <;> rfl

/-- Every true `existentialMatrix` classical arithmetic formula (atoms, negated
atoms, `⊤`, `⊥`, `∧`, `∨`, `∃`) satisfies `Glue` under its faithful
intuitionistic reading at standard numerals `numSub bv`. -/
theorem glue_existentialMatrix {k : Nat} (A : ArithmeticSemisentence k)
    (bv : Fin k → Nat) (hA : existentialMatrix A = true)
    (ht : A.Eval (M := Nat) bv Empty.elim) :
    Glue ((intuitionisticReading A) ⇜ numSub bv) := by
  induction A using Semiformula.rec' with
  | hrel r ts =>
      have ht' : Truth (V := Nat) ![] Empty.elim ((.rel r ts) ⇜ numSub bv) := by
        rwa [truth_substs, numSub_val]
      exact ⟨heyting_of_atom_truth ht',
        by simpa only [intuitionisticReading, Rewriting.subst, Semiformulaᵢ.rew_rel, slash_rel] using ht'⟩
  | hnrel r ts =>
      have hprov : Heyting ⊢ ((intuitionisticReading (.nrel r ts)) ⇜ numSub bv) := by
        unfold Rewriting.subst; rw [← PNP.ReadingTranslation.reading_rew]
        apply heyting_of_open_eval (by simp)
        have hb : (Semiterm.val (M := Nat) ![] Empty.elim ∘ ⇑(Rew.subst (numSub bv)) ∘ Semiterm.bvar) = bv :=
          funext fun i => closedEval_numeral (bv i)
        simpa only [Semiformula.eval_rew, hb, Empty.eq_elim] using ht
      refine ⟨hprov, ?_⟩
      simp only [intuitionisticReading, Semiformulaᵢ.neg_def,
        map_imply, LogicalConnective.HomClass.map_bot, slash_imp]
      intro hrel
      have hs : Truth (V := Nat) ![] Empty.elim ((.rel r ts) ⇜ numSub bv) := by
        simpa only [Rewriting.subst, Semiformulaᵢ.rew_rel, slash_rel] using hrel.2
      rw [truth_substs, numSub_val] at hs
      exact (ht hs).elim
  | hverum =>
      exact ⟨by simpa [intuitionisticReading, Semiformulaᵢ.verum_def] using
          (OpenTheory.toTheory (T := HOpen) verum),
        by simp [intuitionisticReading, Semiformulaᵢ.verum_def]⟩
  | hfalsum => exact ht.elim
  | hand A B ihA ihB =>
      have hab := Bool.and_eq_true_iff.mp hA
      have gA := ihA bv hab.1 ht.1; have gB := ihB bv hab.2 ht.2
      simp only [intuitionisticReading, map_and]
      exact ⟨heyting_and gA.1 gB.1, (slash_and _ _).mpr ⟨gA, gB⟩⟩
  | hor A B ihA ihB =>
      have hab := Bool.and_eq_true_iff.mp hA
      simp only [intuitionisticReading, map_or]
      exact ht.elim (fun htA => let gA := ihA bv hab.1 htA; ⟨heyting_or_left gA.1, (slash_or _ _).mpr (Or.inl gA)⟩)
        (fun htB => let gB := ihB bv hab.2 htB; ⟨heyting_or_right gB.1, (slash_or _ _).mpr (Or.inr gB)⟩)
  | hall => simp [existentialMatrix] at hA
  | hexs A ih =>
      exact (Semiformula.eval_ex.mp ht).elim fun m hm => by
        have gm := ih (m :> bv) hA hm; rw [← numSub_cons, ← subst_q_closed] at gm
        simp only [intuitionisticReading, Rewriting.app_exs]
        exact ⟨heyting_exists_intro (↑m) gm.1, (slash_exs _).mpr ⟨m, gm⟩⟩

/-- Lifting `glue_existentialMatrix` across outer universal quantifiers: any
true, `Heyting`-provable `universalExistential` formula (the shape of all
`PeanoMinus` axioms) satisfies `Glue`. -/
theorem glue_universalExistential {k : Nat} (A : ArithmeticSemisentence k)
    (bv : Fin k → Nat) (hA : universalExistential A = true)
    (ht : A.Eval (M := Nat) bv Empty.elim)
    (hp : Heyting ⊢ ((intuitionisticReading A) ⇜ numSub bv)) :
    Glue ((intuitionisticReading A) ⇜ numSub bv) := by
  induction A using Semiformula.rec' with
  | hall A ih =>
      refine ⟨hp, ?_⟩
      simp only [intuitionisticReading, Rewriting.app_all] at hp ⊢
      rw [slash_all]; intro m; rw [subst_q_closed, numSub_cons]
      apply ih (m :> bv) hA (Semiformula.eval_all.mp ht m)
      have hm := heyting_specialize hp (↑m); rwa [subst_q_closed, numSub_cons] at hm
  | hrel | hnrel | hverum | hfalsum | hand | hor | hexs =>
      exact glue_existentialMatrix _ bv hA ht

private lemma subst_numSub_zero (B : Sentenceᵢ ℒₒᵣ) : B ⇜ numSub ![] = B := by
  unfold Rewriting.subst
  have hid : Rew.subst (numSub ![]) = (Rew.id : Rew ℒₒᵣ Empty 0 Empty 0) := by
    ext x; exact x.elim0; exact Empty.elim x
  rw [hid, ReflectiveRewriting.id_app]

/-- Every `PeanoMinus` axiom satisfies `Glue` under its faithful intuitionistic
reading. -/
theorem glue_peanoMinus {A : ArithmeticSentence} (hA : A ∈ PeanoMinus) :
    Glue (intuitionisticReading A) := by
  have hp : Heyting ⊢ intuitionisticReading A := theory_by_axiom (Or.inl ⟨A, hA, rfl⟩)
  have ht : A.Eval (M := Nat) ![] Empty.elim := by
    simpa [models_iff] using Theory.models (T := PeanoMinus) Nat hA
  have hg := glue_universalExistential A ![] (peanoMinus_universalExistential hA) ht
    (by rwa [subst_numSub_zero])
  rwa [subst_numSub_zero] at hg

/-- Universal-closure introduction for `Glue`: a `Heyting`-provable `∀¹* B`
whose every numeral specialization satisfies `Slash` satisfies `Glue`. -/
theorem glue_allClosure {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k)
    (hp : Heyting ⊢ ∀¹* B) (hB : ∀ bv : Fin k → Nat, Slash (B ⇜ numSub bv)) : Glue (∀¹* B) := by
  induction k with
  | zero => exact ⟨hp, by have hs := hB ![]; rwa [subst_numSub_zero] at hs⟩
  | succ k ih =>
      have hp' : Heyting ⊢ ∀¹* (∀¹ B) := by rwa [← allClosure_succ]
      rw [allClosure_succ]; refine ih (∀¹ B) hp' fun bv => ?_
      simp only [Rewriting.app_all, slash_all]; intro m; rw [subst_q_closed, numSub_cons]
      exact ⟨heyting_specializeClosure hp (numSub (m :> bv)), hB (m :> bv)⟩

/-- Every numeral specialization of the parameterized successor induction axiom
`boundedSuccInd A` satisfies `Slash`, proved by meta-level induction on `m : Nat`
using closed-term congruence `glue_substs_congr` to align `↑m + 1` with `↑(m + 1)`. -/
theorem slash_boundedSuccInd {k : Nat} (A : Semisentenceᵢ ℒₒᵣ (k + 1)) (bv : Fin k → Nat) :
    Slash ((boundedSuccInd A) ⇜ numSub bv) := by
  have hp : Heyting ⊢ (boundedSuccInd A) ⇜ numSub bv :=
    heyting_specializeClosure (theory_by_axiom (Or.inr ⟨k, A, rfl⟩)) (numSub bv)
  let A₀ : Sentenceᵢ ℒₒᵣ := (A ⇜ atZero k) ⇜ numSub bv
  let S : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst (numSub bv)).q ▹ (A 🡒 (A ⇜ atSuccessor k))
  let A₁ : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst (numSub bv)).q ▹ A
  change Slash (A₀ 🡒 ((∀¹ S) 🡒 ∀¹ A₁))
  change Heyting ⊢ A₀ 🡒 ((∀¹ S) 🡒 ∀¹ A₁) at hp
  rw [slash_imp]; intro hZero
  have hp₁ : Heyting ⊢ (∀¹ S) 🡒 ∀¹ A₁ := heyting_mp hp hZero.1
  refine ⟨hp₁, ?_⟩; rw [slash_imp]; intro hStep
  refine ⟨heyting_mp hp₁ hStep.1, ?_⟩; rw [slash_all]; intro m
  induction m with
  | zero =>
      have hz : A₀ = A ⇜ (Rew.subst (numSub bv) ∘ atZero k) := by
        simp only [A₀, Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
      have hg := (glue_substs_congr A (Rew.subst (numSub bv) ∘ atZero k) (numSub (0 :> bv)) fun j => by
        cases j using Fin.cases <;> simp [atZero, closedEval]).mp (hz ▸ hZero)
      simpa only [A₁, subst_q_closed, numSub_cons] using hg
  | succ m ih =>
      have hsm' : Glue (A₁/[(↑m : ClosedTerm ℒₒᵣ)]) → Glue (((Rew.subst (numSub bv)).q ▹ (A ⇜ atSuccessor k))/[(↑m : ClosedTerm ℒₒᵣ)]) := by
        simpa only [S, map_imply, slash_imp] using ((slash_all S).mp hStep.2 m).2
      let u_m := Rew.subst ((↑m : ClosedTerm ℒₒᵣ) :> numSub bv) ∘ atSuccessor k
      have hnext_eq : (((Rew.subst (numSub bv)).q ▹ (A ⇜ atSuccessor k))/[(↑m : ClosedTerm ℒₒᵣ)]) = A ⇜ u_m := by
        rw [subst_q_closed]; simp only [u_m, Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
      have hg := (glue_substs_congr A u_m (numSub ((m + 1) :> bv)) fun j => by
        cases j using Fin.cases <;> simp [u_m, atSuccessor, closedEval]).mp (hnext_eq ▸ hsm' ih)
      simpa only [A₁, subst_q_closed, numSub_cons] using hg

/-- Every axiom of `StandardRoot.Heyting` (`PeanoMinus` or `∀¹* boundedSuccInd B`)
satisfies `Glue`. -/
theorem glue_heyting_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ Heyting) : Glue A := by
  rcases hA with ⟨B, hB, rfl⟩ | ⟨k, B, rfl⟩
  · exact glue_peanoMinus hB
  · exact glue_allClosure (boundedSuccInd B) (theory_by_axiom (Or.inr ⟨k, B, rfl⟩))
      (slash_boundedSuccInd B)

/-! ## 5. Main Theorems: Numerical Existence, Disjunction, & Presentation Comparison -/

/-- Every theorem of `StandardRoot.Heyting` satisfies `Glue`. -/
theorem heyting_glue {A : Sentenceᵢ ℒₒᵣ} (h : Heyting ⊢ A) : Glue A := by
  obtain ⟨d⟩ := h
  have hd := lj_slash_sound d.derivation (fun _ => 0) fun B hB => by
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
    simpa only [envRew_emb] using glue_heyting_axiom (d.axioms_mem C hC)
  simpa only [glueHead_some, envRew_emb] using hd

/-- Soundness of Kleene/Aczel `Slash` for `StandardRoot.Heyting`. -/
theorem heyting_slash_sound {A : Sentenceᵢ ℒₒᵣ} (h : Heyting ⊢ A) : Slash A :=
  (heyting_glue h).2

/-- Direct constructive consistency (`⊬ ⊥`) of `StandardRoot.Heyting` via `Slash`. -/
theorem heyting_unprovable_falsum : Heyting ⊬ ⊥ :=
  fun h => slash_falsum.mp (heyting_slash_sound h)

/-- Full numerical existence property for `StandardRoot.Heyting`:
every existential theorem `Heyting ⊢ ∃¹ A` admits a standard numeral `n : Nat`
with an actual `Heyting` proof `Heyting ⊢ A/[↑n]`. -/
theorem heyting_numerical_existence (A : Semisentenceᵢ ℒₒᵣ 1) (h : Heyting ⊢ ∃¹ A) :
    ∃ n : Nat, Heyting ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] :=
  ((slash_exs A).mp (heyting_slash_sound h)).elim fun n hn => ⟨n, hn.1⟩

/-- Disjunction property for `StandardRoot.Heyting`. -/
theorem heyting_disjunction_property (A B : Sentenceᵢ ℒₒᵣ) (h : Heyting ⊢ (A ⋎ B)) :
    (Heyting ⊢ A) ∨ (Heyting ⊢ B) :=
  ((slash_or A B).mp (heyting_slash_sound h)).elim (fun hA => Or.inl hA.1) (fun hB => Or.inr hB.1)

/-! ### Presentation Comparison: `OpenInduction.H` and `OpenHeyting` vs `StandardRoot.Heyting` -/

/-- `OpenInduction.H` (`OpenTheory` over `Heyting`) agrees with `StandardRoot.Heyting`
on all closed sentences. -/
theorem openTheory_provable_iff (A : Sentenceᵢ ℒₒᵣ) :
    (PNP.OpenInduction.H ⊢ (A : Propositionᵢ ℒₒᵣ)) ↔ (Heyting ⊢ A) :=
  ⟨OpenTheory.toTheory (T := PNP.OpenInduction.H), OpenTheory.ofTheory (T := PNP.OpenInduction.H)⟩

/-- Full numerical existence property transferred to closed sentences in
`OpenInduction.H`. -/
theorem openTheory_numerical_existence (A : Semisentenceᵢ ℒₒᵣ 1)
    (h : PNP.OpenInduction.H ⊢ ((∃¹ A : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) :
    ∃ n : Nat, PNP.OpenInduction.H ⊢ ((A/[(↑n : ClosedTerm ℒₒᵣ)] : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) :=
  (heyting_numerical_existence A ((openTheory_provable_iff (∃¹ A)).mp h)).elim fun n hn => ⟨n, (openTheory_provable_iff _).mpr hn⟩

/-- Rewriting that binds the first `k` free variables of an open proposition into `Fin (0 + k)`. -/
def closePropRew (k : Nat) : Rew ℒₒᵣ Nat 0 Empty (0 + k) :=
  Rew.bind Fin.elim0 fun x => if h : x < k then #(Fin.natAdd 0 ⟨x, h⟩) else ‘0’

/-- Universal closure of an open intuitionistic arithmetic proposition `P`. -/
def univCloseᵢ (P : Propositionᵢ ℒₒᵣ) : Sentenceᵢ ℒₒᵣ :=
  ∀¹* (closePropRew (classicalReading P).fvSup ▹ P)

/-- Conventional sentence-level HA presentation mirroring `Foundation`'s `Peano`:
`PeanoMinus` base readings together with universal closures of open-parameter
induction instances `succIndI φ` (`φ : Semipropositionᵢ ℒₒᵣ 1`). -/
def OpenHeyting : Theoryᵢ ℒₒᵣ :=
  (intuitionisticReading '' PeanoMinus) ∪
    {ψ | ∃ φ : Semipropositionᵢ ℒₒᵣ 1, ψ = univCloseᵢ (PNP.ArithmeticTranslation.succIndI φ)}

private lemma emb_univCloseᵢ (P : Propositionᵢ ℒₒᵣ) :
    (univCloseᵢ P : Propositionᵢ ℒₒᵣ) = ∀¹* (Rew.fixitr 0 (classicalReading P).fvSup ▹ P) := by
  let k := (classicalReading P).fvSup
  change Rewriting.emb (∀¹* (closePropRew k ▹ P)) = ∀¹* (Rew.fixitr 0 k ▹ P)
  rw [Rewriting.emb_allClosure]; refine congrArg (∀¹* ·) ?_; unfold Rewriting.emb; rw [← TransitiveRewriting.comp_app]
  apply PNP.OpenInduction.rew_eq_on_support
  · intro i; exact i.elim0
  · intro x hx
    have hxk : x < k := Semiformula.lt_fvSup_of_fvar? hx
    simp [closePropRew, Rew.comp_app, Rew.fixitr_fvar, hxk]

private lemma allClosure_cast {m₁ m₂ : Nat} (h : m₁ = m₂) (E : Semipropositionᵢ ℒₒᵣ m₁) :
    ∀¹* (Rew.cast h ▹ E) = ∀¹* E := by subst h; simp

/-- Every axiom of `OpenHeyting` is provable in `StandardRoot.Heyting`. -/
theorem openHeyting_axiom_provable {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ OpenHeyting) : Heyting ⊢ A := by
  rcases hA with ⟨B, hB, rfl⟩ | ⟨φ, rfl⟩
  · exact theory_by_axiom (Or.inl ⟨B, hB, rfl⟩)
  · have hcl := OpenTheory.close (PNP.OpenInduction.open_induction φ)
      (classicalReading (PNP.ArithmeticTranslation.succIndI φ)).fvSup
    rw [← emb_univCloseᵢ] at hcl
    exact OpenTheory.toTheory (T := PNP.OpenInduction.H) hcl

/-- Every axiom of `StandardRoot.Heyting` is provable in `OpenHeyting`. -/
theorem heyting_axiom_provable_in_openHeyting {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ Heyting) :
    OpenHeyting ⊢ A := by
  let OH : OpenTheory ℒₒᵣ := ⟨OpenHeyting⟩
  rcases hA with ⟨B, hB, rfl⟩ | ⟨n, D, rfl⟩
  · exact theory_by_axiom (Or.inl ⟨B, hB, rfl⟩)
  -- Replace the `n` bound parameters of `D` with fresh free variables `&0, ..., &(n-1)` to match `OpenHeyting`'s open-parameter induction, then re-close them.
  · let ts : Fin n → SyntacticTerm ℒₒᵣ := fun i => &i.val
    let φ : Semipropositionᵢ ℒₒᵣ 1 :=
      (Rewriting.emb D : Semipropositionᵢ ℒₒᵣ (n + 1)) ⇜ (#0 :> Rew.bShift ∘ ts)
    let P : Propositionᵢ ℒₒᵣ := PNP.ArithmeticTranslation.succIndI φ
    let k : Nat := (classicalReading P).fvSup
    have ho : OH ⊢ ∀¹* (Rew.fixitr 0 k ▹ P) := by
      simpa only [emb_univCloseᵢ] using OpenTheory.byAxiom (T := OH) (Or.inr ⟨φ, rfl⟩)
    have hspec := OpenTheory.specializeClosure ho fun j : Fin (0 + k) => (&j.val : SyntacticTerm ℒₒᵣ)
    have hP : (Rew.fixitr 0 k ▹ P) ⇜ (fun j : Fin (0 + k) => (&j.val : SyntacticTerm ℒₒᵣ)) = P := by
      unfold Rewriting.subst; rw [← TransitiveRewriting.comp_app]
      conv_rhs => rw [← ReflectiveRewriting.id_app (φ := P)]
      apply PNP.OpenInduction.rew_eq_on_support
      · intro i; exact i.elim0
      · intro x hx
        have hxk : x < k := Semiformula.lt_fvSup_of_fvar? hx
        simp [Rew.comp_app, Rew.fixitr_fvar, hxk]
    rw [hP] at hspec; dsimp only [P] at hspec
    rw [← PNP.HANegativeTranslation.instantiateInduction D ts] at hspec
    have hcl := OpenTheory.close hspec n
    have hD : ∀¹* (Rew.fixitr 0 n ▹ ((Rewriting.emb (boundedSuccInd D) : Semipropositionᵢ ℒₒᵣ n) ⇜ ts)) =
        ((∀¹* boundedSuccInd D : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
      rw [← allClosure_cast (Nat.zero_add n)]
      change ∀¹* (Rew.cast (Nat.zero_add n) ▹ (Rew.fixitr 0 n ▹
        ((Rewriting.emb (boundedSuccInd D) : Semipropositionᵢ ℒₒᵣ n) ⇜ ts))) =
        Rewriting.emb (∀¹* boundedSuccInd D)
      rw [Rewriting.emb_allClosure]; refine congrArg (∀¹* ·) ?_; unfold Rewriting.emb Rewriting.subst
      rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app,
        ← TransitiveRewriting.comp_app]
      exact Rewriting.smul_ext' (by ext i; simp [ts, Rew.comp_app, Rew.fixitr_fvar]; exact Empty.elim i)
    rw [hD] at hcl
    exact OpenTheory.toTheory (T := OH) hcl

/-- Proof-object translation from `OpenHeyting` into `StandardRoot.Heyting`
(uses `Classical.choice` to select axiom derivations). -/
noncomputable def openHeytingToHeyting {A : Sentenceᵢ ℒₒᵣ}
    (d : OpenHeyting.Proof A) : Heyting.Proof A :=
  PNP.ReadingTranslation.replaceTheory
    (fun _ h => Classical.choice (openHeyting_axiom_provable h)) d

/-- Proof-object translation from `StandardRoot.Heyting` into `OpenHeyting`
(uses `Classical.choice` to select axiom derivations). -/
noncomputable def heytingToOpenHeyting {A : Sentenceᵢ ℒₒᵣ}
    (d : Heyting.Proof A) : OpenHeyting.Proof A :=
  PNP.ReadingTranslation.replaceTheory
    (fun _ h => Classical.choice (heyting_axiom_provable_in_openHeyting h)) d

/-- Sentence-level provability equivalence between `OpenHeyting` and `StandardRoot.Heyting`. -/
theorem openHeyting_provable_iff (A : Sentenceᵢ ℒₒᵣ) :
    (OpenHeyting ⊢ A) ↔ (Heyting ⊢ A) :=
  ⟨Nonempty.map openHeytingToHeyting, Nonempty.map heytingToOpenHeyting⟩

/-- Full numerical existence transferred to `OpenHeyting`. -/
theorem openHeyting_numerical_existence (A : Semisentenceᵢ ℒₒᵣ 1) (h : OpenHeyting ⊢ ∃¹ A) :
    ∃ n : Nat, OpenHeyting ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] :=
  (heyting_numerical_existence A ((openHeyting_provable_iff (∃¹ A)).mp h)).elim fun n hn => ⟨n, (openHeyting_provable_iff _).mpr hn⟩

/-- Disjunction property transferred to `OpenHeyting`. -/
theorem openHeyting_disjunction_property (A B : Sentenceᵢ ℒₒᵣ) (h : OpenHeyting ⊢ (A ⋎ B)) :
    (OpenHeyting ⊢ A) ∨ (OpenHeyting ⊢ B) :=
  (heyting_disjunction_property A B ((openHeyting_provable_iff (A ⋎ B)).mp h)).imp
    (openHeyting_provable_iff A).mpr (openHeyting_provable_iff B).mpr

end PNP.HeytingKleeneSlash
