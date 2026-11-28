import PNP.Incompleteness

/-!
Actual PA arithmetic for the finite-proof-code obstruction in §1 of the
follow-up. The bounded quantifiers range over a fixed numeral. Their refutations
are obtained from numeralwise proof-code refutations using the standard finite
initial-segment theorem in every PA model.

The controller is represented by an arithmetic graph. Its totality, uniqueness,
standard constant-zero behavior, and absence of a PA-provable named range bound
are established below. This module makes no claim about a machine implementation
or its running time.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace PNP.FiniteObstruction

/-- The arithmetic assertion that PA has a proof of contradiction. -/
noncomputable def someProof : ArithmeticSentence :=
  provabilityPred Peano (⊥ : ArithmeticSentence)

/-- A contradiction proof with code strictly below the particular numeral K. -/
noncomputable def boundedProofLT (K : ℕ) : 𝚷ᴬ₁.Sentence := .mkPi
  “∃ p < ↑K, !(proof Peano).pi p !!(⌜(⊥ : ArithmeticSentence)⌝)”

/-- The inclusive version used by the consistency-switch application. -/
noncomputable def boundedProofLE (K : ℕ) : ArithmeticSentence :=
  “∃ p ≤ ↑K, !(proof Peano).pi p !!(⌜(⊥ : ArithmeticSentence)⌝)”

/-- Semantic evaluation of `someProof` in any `𝗜𝚺₁` model: holds iff there is a `Peano` proof code of `⊥`. -/
lemma someProof_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    someProof.Evalb (M := V) ![] ↔
      ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [someProof, Provable]

/-- Semantic evaluation of `boundedProofLT K`: holds iff some `p < K` codes a `Peano` proof of `⊥`. -/
lemma boundedProofLT_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (K : ℕ) :
    (boundedProofLT K).val.Evalb (M := V) ![] ↔
      ∃ p : V, p < ORingStructure.numeral K ∧
        Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [boundedProofLT]

/-- Semantic evaluation of `boundedProofLE K`: holds iff some `p ≤ K` codes a `Peano` proof of `⊥`. -/
lemma boundedProofLE_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (K : ℕ) :
    (boundedProofLE K).Evalb (M := V) ![] ↔
      ∃ p : V, p ≤ ORingStructure.numeral K ∧
        Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [boundedProofLE]

/-- Combine any finite family of numeralwise PA refutations into one bounded
universal refutation, using that elements below a numeral are standard numerals. -/
theorem bounded_refutation_of_instances (K : ℕ)
    (h : ∀ p : ℕ, p < K → Peano ⊢ ∼Incompleteness.badProof p) :
    Peano ⊢ ∼(boundedProofLT K).val := by
  apply complete.{0} Peano _
  intro V _ _
  have hnone : ¬∃ p : V, p < ORingStructure.numeral K ∧
      Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
    rintro ⟨p, hp, hb⟩
    obtain ⟨i, rfl⟩ := lt_numeral_iff.mp hp
    have hn := Theory.Proof.sound (h i i.isLt)
      (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
    have href : ¬Proof Peano (ORingStructure.numeral i)
        (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
      simpa [Incompleteness.badProof, models_iff] using hn
    exact href hb
  simpa [models_iff, boundedProofLT_eval] using hnone

/-- Under consistency every fixed finite interval is PA-provably free of
contradiction-proof codes. -/
theorem bounded_refutation [Entailment.Consistent Peano] (K : ℕ) :
    Peano ⊢ ∼(boundedProofLT K).val :=
  bounded_refutation_of_instances K
    (fun p _ => Incompleteness.finite_proof_refutation p)

/-- `Peano` proves the equivalence between `boundedProofLE K` (`≤ K`) and `boundedProofLT (K + 1)` (`< K + 1`). -/
lemma inclusive_iff_successor (K : ℕ) :
    Peano ⊢ boundedProofLE K 🡘 (boundedProofLT (K + 1)).val := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, boundedProofLT_eval, boundedProofLE_eval,
    numeral_eq_natCast, Arithmetic.lt_succ_iff_le]

/-- Assuming `Peano` is consistent, `Peano` refutes `boundedProofLE K` for every standard numeral `K`. -/
theorem bounded_inclusive_refutation [Entailment.Consistent Peano] (K : ℕ) :
    Peano ⊢ ∼boundedProofLE K := by
  have heq := inclusive_iff_successor K
  have hno := bounded_refutation (K + 1)
  cl_prover [heq, hno]

/-- `Peano` proves that a cutoff implication `someProof → boundedProofLT K` together with `¬boundedProofLT K` yields `Peano.consistent`. -/
lemma cutoff_implies_consistency (K : ℕ) :
    Peano ⊢ (someProof 🡒 (boundedProofLT K).val) 🡒
      ∼(boundedProofLT K).val 🡒 Peano.consistent.val := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, someProof_eval, Theory.Consistent, Provable]
  tauto

/-- A certificate forcing all contradiction proofs into a fixed finite range
cannot itself have a PA proof. Its input is an actual PA proof of the reduction. -/
theorem finite_obstruction [Entailment.Consistent Peano]
    (P : ArithmeticSentence) (K : ℕ)
    (hcut : Peano ⊢ P 🡒 (someProof 🡒 (boundedProofLT K).val)) :
    Peano ⊬ P := by
  intro hP
  have hbounded := Entailment.mdp hcut hP
  have hcon := Entailment.mdp
    (Entailment.mdp (cutoff_implies_consistency K) hbounded) (bounded_refutation K)
  exact consistent_unprovable Peano hcon

/-- Inclusive cutoff obstruction: if `Peano` proves `P → (someProof → boundedProofLE K)`, then `Peano ⊬ P`. -/
theorem finite_obstruction_inclusive [Entailment.Consistent Peano]
    (P : ArithmeticSentence) (K : ℕ)
    (hcut : Peano ⊢ P 🡒 (someProof 🡒 boundedProofLE K)) :
    Peano ⊬ P := by
  apply finite_obstruction P (K + 1)
  have heq := inclusive_iff_successor K
  cl_prover [hcut, heq]

/-- The graph of f(m) = if B(m) then m+1 else 0, in actual Δ₁ arithmetic. -/
noncomputable def controllerGraph : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma
    “m y. (!(proof Peano).sigma m !!(⌜(⊥ : ArithmeticSentence)⌝) ∧ y = m + 1) ∨
      (¬!(proof Peano).pi m !!(⌜(⊥ : ArithmeticSentence)⌝) ∧ y = 0)”)
  (.mkPi
    “m y. (!(proof Peano).pi m !!(⌜(⊥ : ArithmeticSentence)⌝) ∧ y = m + 1) ∨
      (¬!(proof Peano).sigma m !!(⌜(⊥ : ArithmeticSentence)⌝) ∧ y = 0)”)

/-- Semantic evaluation of `controllerGraph`: relates `m` to `m + 1` if `m` codes a `Peano` proof of `⊥`, and to `0` otherwise. -/
lemma controllerGraph_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (m y : V) :
    controllerGraph.val.Evalb ![m, y] ↔
      (Proof Peano m (⌜(⊥ : ArithmeticSentence)⌝ : V) ∧ y = m + 1) ∨
      (¬Proof Peano m (⌜(⊥ : ArithmeticSentence)⌝ : V) ∧ y = 0) := by
  simp [controllerGraph]

/-- A particular numerical bound on all outputs of this named arithmetic graph. -/
noncomputable def rangeBound (K : ℕ) : ArithmeticSentence :=
  “∀ m, ∀ y, !controllerGraph.sigma m y → y ≤ ↑K”

/-- Semantic evaluation of `rangeBound K`: holds iff every `(m, y)` in `controllerGraph` satisfies `y ≤ K`. -/
lemma rangeBound_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (K : ℕ) :
    (rangeBound K).Evalb (M := V) ![] ↔
      ∀ m y : V, controllerGraph.val.Evalb ![m, y] →
        y ≤ ORingStructure.numeral K := by
  simp [rangeBound, controllerGraph]

/-- PA proves that the controller graph has an output for every input. -/
theorem controller_total : Peano ⊢ “∀ m, ∃ y, !controllerGraph.sigma m y” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, controllerGraph]
  intro m
  by_cases h : Proof Peano m (⌜(⊥ : ArithmeticSentence)⌝ : V)
  · exact ⟨m + 1, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨h, rfl⟩⟩

/-- PA proves functionality of the controller graph. -/
theorem controller_functional :
    Peano ⊢ “∀ m, ∀ y, ∀ z,
      !controllerGraph.sigma m y → !controllerGraph.sigma m z → y = z” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, controllerGraph]
  intro m y z hy hz
  rcases hy with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
  · rcases hz with ⟨_, rfl⟩ | ⟨hn, _⟩
    · rfl
    · exact False.elim (hn hb)
  · rcases hz with ⟨hp, _⟩ | ⟨_, rfl⟩
    · exact False.elim (hb hp)
    · rfl

/-- A named range bound forces every contradiction-proof code below its numeral. -/
theorem range_bound_forces_cutoff (K : ℕ) :
    Peano ⊢ rangeBound K 🡒 (someProof 🡒 (boundedProofLT K).val) := by
  apply complete.{0} Peano _
  intro V _ _
  have h : (rangeBound K).Evalb (M := V) ![] →
      someProof.Evalb (M := V) ![] →
        (boundedProofLT K).val.Evalb (M := V) ![] := by
    rw [rangeBound_eval, someProof_eval, boundedProofLT_eval]
    intro hbound hex
    obtain ⟨m, hm⟩ := hex
    have hgraph : controllerGraph.val.Evalb ![m, m + 1] :=
      (controllerGraph_eval m (m + 1)).mpr (Or.inl ⟨hm, rfl⟩)
    exact ⟨m, lt_of_lt_of_le (lt_add_one m) (hbound m (m + 1) hgraph), hm⟩
  simpa [models_iff] using h

/-- Despite its standard constant-zero behavior, no fixed range bound has a PA proof. -/
theorem no_named_range_bound [Entailment.Consistent Peano] (K : ℕ) :
    Peano ⊬ rangeBound K :=
  finite_obstruction (rangeBound K) K (range_bound_forces_cutoff K)

/-- Under consistency the graph is extensionally the constant-zero function on ℕ. -/
theorem standard_graph_is_zero [Entailment.Consistent Peano] (m y : ℕ) :
    controllerGraph.val.Evalb ![m, y] ↔ y = 0 := by
  have hc : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
  have hm : ¬Proof Peano m (⌜(⊥ : ArithmeticSentence)⌝ : ℕ) :=
    fun hb => hc ⟨m, hb⟩
  simp [controllerGraph_eval, hm]

/-- Every standard numerical range bound is true, including the bound zero. -/
theorem standard_range_bound [Entailment.Consistent Peano] (K : ℕ) :
    (rangeBound K).Evalb (M := ℕ) ![] := by
  rw [rangeBound_eval]
  intro m y hy
  have hy0 := (standard_graph_is_zero m y).mp hy
  simp [hy0]

/-- The same fully specified arithmetic bound is true in ℕ and unprovable in PA. -/
theorem true_but_unprovable_range_bound [Entailment.Consistent Peano] (K : ℕ) :
    (rangeBound K).Evalb (M := ℕ) ![] ∧ Peano ⊬ rangeBound K :=
  ⟨standard_range_bound K, no_named_range_bound K⟩

/-- The actual contradiction-proof relation in the standard natural numbers. -/
def badCode (m : ℕ) : Prop :=
  Proof Peano m (⌜(⊥ : ArithmeticSentence)⌝ : ℕ)

/-- The graph-defined output, as a mathematical function on ℕ. The use of a
classical decision here is not a verified executable proof-checker. -/
noncomputable def controllerOutput (m : ℕ) : ℕ := by
  classical
  exact if badCode m then m + 1 else 0

/-- The one-query controller asks the challenger only at candidate zero. -/
noncomputable def controller (g : ℕ → ℕ) : ℕ := controllerOutput (g 0)

/-- The I.6 challenge matrix uses the specified arithmetic proof predicate. -/
def challengeMatrix (w x : ℕ) : Prop :=
  if w = 0 then ¬badCode x else badCode (w - 1)

/-- In standard `ℕ`, `controllerGraph` is the exact functional graph of `controllerOutput`. -/
lemma graph_iff_output (m y : ℕ) :
    controllerGraph.val.Evalb ![m, y] ↔ y = controllerOutput m := by
  rw [controllerGraph_eval]
  by_cases h : badCode m
  · simp [controllerOutput, badCode] at h ⊢
    simp [h]
  · simp [controllerOutput, badCode] at h ⊢
    simp [h]

/-- Every supplied challenger loses at the selected candidate. No global
certificate or effective extraction theorem is assumed. -/
theorem controller_defeats_every_challenger (g : ℕ → ℕ) :
    challengeMatrix (controller g) (g (controller g)) := by
  by_cases h : badCode (g 0)
  · simp [controller, controllerOutput, h, challengeMatrix]
  · simp [controller, controllerOutput, h, challengeMatrix]

/-- Under `Consistent Peano`, no standard natural number `m` satisfies `badCode m`. -/
lemma no_badCode [Entailment.Consistent Peano] (m : ℕ) : ¬badCode m := by
  have hc : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
  exact fun hm => hc ⟨m, hm⟩

/-- The exact one-query controller is extensionally zero under consistency. -/
theorem controller_is_zero [Entailment.Consistent Peano] (g : ℕ → ℕ) :
    controller g = 0 := by
  simp [controller, controllerOutput, no_badCode]

/-- In standard `ℕ`, `rangeBound K` holds iff `controllerOutput m ≤ K` for every `m : ℕ`. -/
lemma rangeBound_iff_output_bound (K : ℕ) :
    (rangeBound K).Evalb (M := ℕ) ![] ↔ ∀ m, controllerOutput m ≤ K := by
  rw [rangeBound_eval]
  constructor
  · intro h m
    have hb := h m (controllerOutput m) ((graph_iff_output m _).mpr rfl)
    have hb' : controllerOutput m = K ∨ controllerOutput m < K := by
      simpa [Arithmetic.le_def] using hb
    exact hb'.elim Nat.le_of_eq Nat.le_of_lt
  · intro h m y hy
    have hy' := (graph_iff_output m y).mp hy
    rw [hy']
    simpa [Arithmetic.le_def] using Nat.eq_or_lt_of_le (h m)

/-- The arithmetic rangeBound sentence exactly expresses the range bound of
this controller, even when one restricts the challengers to constant functions. -/
theorem encoded_bound_iff_controller_bound (K : ℕ) :
    (rangeBound K).Evalb (M := ℕ) ![] ↔ ∀ g : ℕ → ℕ, controller g ≤ K := by
  rw [rangeBound_iff_output_bound]
  constructor
  · intro h g
    exact h (g 0)
  · intro h m
    exact h (fun _ => m)

/-- In standard `ℕ`, `rangeBound K` holds iff `controller (fun _ => m) ≤ K` on every constant challenger. -/
lemma encoded_bound_iff_constant_challengers (K : ℕ) :
    (rangeBound K).Evalb (M := ℕ) ![] ↔
      ∀ m : ℕ, controller (fun _ => m) ≤ K := by
  exact rangeBound_iff_output_bound K

/-- Even the actual constant-zero controller lacks every named, PA-certified
arithmetic range bound. The right conjunct concerns an actual PA sentence. -/
theorem controller_range_true_but_uncertifiable [Entailment.Consistent Peano] (K : ℕ) :
    (∀ g : ℕ → ℕ, controller g ≤ K) ∧ Peano ⊬ rangeBound K :=
  ⟨(encoded_bound_iff_controller_bound K).mp (standard_range_bound K),
    no_named_range_bound K⟩

/-- The least contradiction-proof code is an actual Δ₁ arithmetic predicate. -/
noncomputable def leastProof : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma
    “p. !(proof Peano).sigma p !!(⌜(⊥ : ArithmeticSentence)⌝) ∧
      ∀ q < p, ¬!(proof Peano).pi q !!(⌜(⊥ : ArithmeticSentence)⌝)”)
  (.mkPi
    “p. !(proof Peano).pi p !!(⌜(⊥ : ArithmeticSentence)⌝) ∧
      ∀ q < p, ¬!(proof Peano).sigma q !!(⌜(⊥ : ArithmeticSentence)⌝)”)

/-- Semantic evaluation of `leastProof`: holds at `p` iff `p` is the least `Peano` proof code of `⊥`. -/
lemma leastProof_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    leastProof.val.Evalb ![p] ↔
      Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) ∧
      ∀ q : V, q < p → ¬Proof Peano q (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [leastProof]

/-- Internal least-number reasoning discharges the minimization step in the
consistency-switch sketch, including in nonstandard PA models. -/
theorem someProof_has_least :
    Peano ⊢ someProof 🡒 “∃ p, !leastProof.sigma p” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, someProof, Provable, leastProof]
  intro p hp
  exact InductionOnHierarchy.least_number_sigma 𝚺 1
    (P := fun q : V => Proof Peano q (⌜(⊥ : ArithmeticSentence)⌝ : V))
    (by definability) hp

/-- PA proves uniqueness of the first contradiction-proof code. -/
theorem leastProof_unique :
    Peano ⊢ “∀ p, ∀ q, !leastProof.sigma p → !leastProof.sigma q → p = q” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, leastProof]
  intro p q hp hpmin hq hqmin
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim (hqmin p h hp)
  · exact h
  · exact False.elim (hpmin q h hq)

/-- This sentence forces the first contradiction proof to occur by a fixed
standard cutoff; it does not assert that such a proof exists. -/
noncomputable def firstProofAtMost (K : ℕ) : ArithmeticSentence :=
  “∀ p, !leastProof.sigma p → p ≤ ↑K”

/-- `Peano` proves that `firstProofAtMost K` forces the inclusive proof-code cutoff `someProof → boundedProofLE K`. -/
lemma firstProofAtMost_forces_cutoff (K : ℕ) :
    Peano ⊢ firstProofAtMost K 🡒 (someProof 🡒 boundedProofLE K) := by
  apply complete.{0} Peano _
  intro V _ _
  have hleast := Theory.Proof.sound someProof_has_least
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, firstProofAtMost, someProof, Provable, boundedProofLE,
    leastProof] at hleast ⊢
  intro hbound p hp
  obtain ⟨q, hq, hqmin⟩ := hleast p hp
  exact ⟨q, hbound q hq hqmin, hq⟩

/-- A useful certificate-facing form of the obstruction: the least-proof
existence and finite numeral checks are already discharged here. -/
theorem least_proof_obstruction [Entailment.Consistent Peano]
    (P : ArithmeticSentence) (K : ℕ)
    (hfirst : Peano ⊢ P 🡒 firstProofAtMost K) : Peano ⊬ P := by
  apply finite_obstruction_inclusive P K
  have hcut := firstProofAtMost_forces_cutoff K
  cl_prover [hfirst, hcut]

end PNP.FiniteObstruction
