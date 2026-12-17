/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LombardyS22WeightedCore
import PNP.LombardyS22QuotientTheorem
import PNP.LombardyS22SplitAlgoTheorem

/-!
# Lombardy–Sakarovitch (Fundamenta Informaticae 2022) Weighted Minimisation Atlas

Unified top-level entrypoint collecting the formalization of Sylvain Lombardy and Jacques
Sakarovitch, *"Morphisms and Minimisation of Weighted Automata"*, *Fundamenta Informaticae*
186(1-4):195–218, 2022 (`doi:10.46298/fi.8870` / `arXiv:2112.09387v5`), over an arbitrary
semiring `K`:

1. **Weighted automata, morphisms, and congruences (`LombardyS22WeightedCore`)**:
   conjugacy preserves behaviour (**Proposition 3.2**, `prop3_2_conjugate_behavior_eq`),
   kernel congruences are exactly the solutions of the class-sum equations
   (**Proposition 3.5**, `prop3_5_congruence_iff`), congruent states have equal futures
   (**Proposition 3.8**, `prop3_8_congruence_fut_eq`), the Boolean morphism conditions
   (**Remark 3.10**, `remark3_10_boolean_morphism_iff`), and augmentation (**Remark 3.11**,
   `remark3_11_augment_morphism`, `remark3_11_augCongruence_iff`).
2. **Minimal quotients and partition refinement (`LombardyS22QuotientTheorem`)**:
   the unique coarsest congruence (**Theorem 3.13**), the minimal quotient
   (**Theorem 3.12**), bisimilarity (**Proposition 3.16**), and convergence of the
   protoalgorithm on the augmented automaton (**Corollary 4.3**, `cor4_3_augmented`).
3. **Split algorithms (`LombardyS22SplitAlgoTheorem`)**: correctness and complexity of the
   Domain Split and Predecessor Class Split algorithms (**Theorem 5.1**, `theorem5_1`),
   simplifiable signatures (**Definition 6.1**, **Lemma 6.2**, **Example 6.3**), correctness
   and logarithmic extraction bounds of the Fast Predecessor Class Split algorithm
   (**Theorem 6.4**, `theorem6_4`), kernel-checked negative controls, and the example automata
   of Sections 2 and 7.

Each declaration below restates a main result of the three modules under one namespace.
-/

namespace PNP.LombardyS22Atlas

open PNP.LombardyS22

section Atlas

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- **Propositions 3.2, 3.5, and 3.8:** morphisms preserve behaviour, kernel congruences are
the solutions of the class-sum equations, and congruent states have equal futures. -/
theorem section3_morphisms_and_congruences (A : KAutomaton K α Q) :
    (∀ {R : Type} [Fintype R] [DecidableEq R] (B : KAutomaton K α R) (φ : Q → R),
      IsMorphism A B φ → A.behavior = B.behavior) ∧
    (∀ P : FinEquiv Q, IsKernelCongruence A P ↔ IsCongruenceEqs A P) ∧
    (∀ (P : FinEquiv Q), IsCongruenceEqs A P → ∀ p q, P.rel p q → A.fut p = A.fut q) :=
  ⟨fun _ _ h => morphism_behavior_eq h, prop3_5_congruence_iff A,
    fun _ hP _ _ hpq => prop3_8_congruence_fut_eq hP hpq⟩

/-- **Remark 3.11:** augmentation preserves the behaviour, and congruences of `A` correspond to
congruences of `Ã` isolating `i` and `t`. -/
theorem remark3_11_augmentation (A : KAutomaton K α Q) :
    (∀ w : List α,
      (augment A).behavior ([.marker] ++ w.map .letter ++ [.marker]) = A.behavior w) ∧
    ∀ P : FinEquiv Q, IsCongruenceEqs A P ↔ IsAugCongruence (augment A) (liftEquivToAug P) :=
  ⟨augment_behavior_bracket A, remark3_11_augCongruence_iff A⟩

/-- **Theorems 3.12 and 3.13:** the coarsest congruence is unique, and the quotient by it is a
quotient of every quotient of `A`, with the minimal number of states. -/
theorem theorems3_12_3_13_minimal_quotient (A : KAutomaton K α Q) :
    (∃! ω : FinEquiv Q,
      IsCongruenceEqs A ω ∧ ∀ P : FinEquiv Q, IsCongruenceEqs A P → P.IsFinerThan ω) ∧
    IsMorphism A (minQuotient A) (minQuotientMap A) ∧
    ∀ {R : Type} [Fintype R] [DecidableEq R] (B : KAutomaton K α R) (φ : Q → R),
      IsMorphism A B φ → Fintype.card (coarsestCongruence A).Quot ≤ Fintype.card R :=
  ⟨theorem3_13_unique_coarsest_congruence A, (theorem3_12_minimal_quotient A).1,
    fun B φ hφ => ((theorem3_12_minimal_quotient A).2 B φ hφ).2.1⟩

/-- **Proposition 3.16:** two automata are bisimilar iff their minimal quotients are
isomorphic. -/
theorem prop3_16 {R : Type} [Fintype R] [DecidableEq R] (A : KAutomaton K α Q)
    (B : KAutomaton K α R) :
    Bisimilar A B ↔ AreIsomorphic (minQuotient A) (minQuotient B) :=
  prop3_16_bisimilar_iff A B

/-- **Lemma 6.2:** automata over additively cancellative semirings and deterministic automata
over any semiring have simplifiable signatures. -/
theorem lemma6_2 :
    (∀ [IsLeftCancelAdd K] (A : KAutomaton K α Q), HasSimplifiableSignatures A) ∧
    ∀ A : KAutomaton K α Q, IsDeterministic A → HasSimplifiableSignatures A :=
  ⟨fun A => lemma6_2_of_isLeftCancelAdd A, fun _ h => lemma6_2_of_isDeterministic h⟩

variable [Fintype α] [DecidableEq K]

/-- **Corollary 4.3 (augmented form):** the protoalgorithm on `Ã` from `P₀ = {{i}, Q, {t}}`
computes the lift of the coarsest congruence of `A`. -/
theorem cor4_3 (A : KAutomaton K α Q) :
    protoalgorithm (augment A) (augInitialPartition Q) =
      liftEquivToAug (coarsestCongruence A) :=
  protoalgorithm_augment_eq A

/-- **Theorem 5.1:** the Domain Split and Predecessor Class Split algorithms terminate, every
terminal run ends at the lift of the coarsest congruence of `A`, and every state is processed
at most `|Q|` times. -/
theorem theorem5_1_atlas [Nonempty Q] (A : KAutomaton K α Q) :
    (∃ n s, StepRun (dsaStep (augment A)) (dsaInit (augInitialPartition Q) (augDsaQueue Q)) n s ∧
      s.cur = ∅ ∧ s.dirty = false) ∧
    (∀ n s, StepRun (dsaStep (augment A)) (dsaInit (augInitialPartition Q) (augDsaQueue Q)) n s →
      s.cur = ∅ → s.dirty = false →
        s.part = liftEquivToAug (coarsestCongruence A) ∧ ∀ p, s.ext p ≤ Fintype.card Q) ∧
    (∃ n s, StepRun (pcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s ∧
      s.queue = ∅) ∧
    (∀ n s, StepRun (pcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s →
      s.queue = ∅ →
        s.part = liftEquivToAug (coarsestCongruence A) ∧ ∀ p, s.ext p ≤ Fintype.card Q) :=
  theorem5_1 A

/-- **Theorem 6.4:** if `A` has simplifiable signatures, FPCSA terminates, every terminal run
ends at the lift of the coarsest congruence, and every state is extracted at most
`1 + ⌊log₂ |Q|⌋` times. -/
theorem theorem6_4_atlas [Nonempty Q] {A : KAutomaton K α Q} (hA : HasSimplifiableSignatures A) :
    (∃ n s, StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s ∧
      s.queue = ∅) ∧
    ∀ n s, StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s →
      s.queue = ∅ → s.part = liftEquivToAug (coarsestCongruence A) ∧
        (∀ p, s.ext p ≤ 1 + Nat.log 2 (Fintype.card Q)) ∧
        s.work ≤ (1 + Nat.log 2 (Fintype.card Q)) * ∑ p, (inDeg (augment A) p + 1) :=
  theorem6_4 hA

end Atlas

/-- **Example 6.3 and the remark after Theorem 6.4:** `𝒜₂` and the six-state automaton `nfa6`
are nondeterministic Boolean automata without simplifiable signatures, and some FPCSA run on
`nfa6` ends at a partition that is not a congruence. -/
theorem simplifiability_is_needed :
    ¬ HasSimplifiableSignatures autA2 ∧ ¬ HasSimplifiableSignatures nfa6 ∧
    ∃ n s, StepRun (fpcsaStep (augment nfa6))
      (pcsInit (augInitialPartition (Fin 6)) (augPcsQueue (Fin 6))) n s ∧
      s.queue = ∅ ∧ ¬ IsCongruenceEqs (augment nfa6) s.part :=
  ⟨autA2_not_hasSimplifiableSignatures, nfa6_not_hasSimplifiableSignatures,
    5, nfa6S5, nfa6_fpcsa_incorrect.1, nfa6_fpcsa_incorrect.2.1, nfa6_fpcsa_incorrect.2.2.1⟩

/-- **The initial queue must contain `Q`:** dropping `Q` from `W₀ = {Q, {t}}` breaks PCSA and
FPCSA even for a `ℤ`-automaton with simplifiable signatures. -/
theorem initial_queue_needs_Q :
    HasSimplifiableSignatures zOmit ∧
    ∃ n s, StepRun (pcsaStep (augment zOmit))
      (pcsInit (augInitialPartition (Fin 2)) {{.finalState}}) n s ∧
      s.queue = ∅ ∧ s.part ≠ liftEquivToAug (coarsestCongruence zOmit) :=
  ⟨zOmit_initial_queue_needs_Q.1, 1, zOmitS1, zOmit_initial_queue_needs_Q.2.1,
    zOmit_initial_queue_needs_Q.2.2.2.1, zOmit_initial_queue_needs_Q.2.2.2.2.2⟩

/-- **Section 7 examples:** FPCSA computes the minimal quotients of the Fibonacci automata
`ℱ_k`, of the Railroad automata (`n ≥ 1`), and of `𝒜₁`. -/
theorem section7_examples (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∀ m s, StepRun (fpcsaStep (augment (fibAut k)))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) m s →
      s.queue = ∅ → s.part = liftEquivToAug (coarsestCongruence (fibAut k))) ∧
    (∀ m s, StepRun (fpcsaStep (augment (railroad n)))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) m s →
      s.queue = ∅ → s.part = liftEquivToAug (railroadPairs n)) ∧
    ∀ m s, StepRun (fpcsaStep (augment autA1))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) m s →
      s.queue = ∅ → s.part = liftEquivToAug autA1Partition :=
  ⟨fun m s h hq => ((fibAut_fpcsa k).2 m s h hq).1,
    fun m s h hq => ((railroad_fpcsa hn).2 m s h hq).1,
    fun m s h hq => (autA1_fpcsa.2 m s h hq).1⟩

end PNP.LombardyS22Atlas
