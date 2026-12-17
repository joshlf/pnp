/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LombardyS22WeightedCore
import Mathlib.Logic.Relation

/-!
# Minimal Quotients, Bisimilarity, and Partition Refinement (Lombardy & Sakarovitch 2022)

This module formalizes Section 3.4 and Section 4 of Sylvain Lombardy and Jacques Sakarovitch,
*"Morphisms and Minimisation of Weighted Automata"*, *Fundamenta Informaticae*
186(1-4):195–218, 2022 (`doi:10.46298/fi.8870`; `arXiv:2112.09387v5`). It builds on the
weighted-automaton core `PNP.LombardyS22WeightedCore` and works over an arbitrary
`[Semiring K]`, with no commutativity or cancellation assumption.

## Main Results

1. **Congruence joins (proof of Theorem 3.12):** a partition generated (as an equivalence
   closure) by pairs that are each identified by some congruence finer than it is again a
   congruence (`isCongruenceEqs_of_eqvGen_cover`). The proof is a finite induction over the
   steps of the generating chain, which replaces the paper's index-level argument (whose
   chain condition `q_{2i+} ψ q_{2i+2}` should read `q_{2i+1} ψ q_{2i+2}`). Binary joins
   `FinEquiv.join` are least upper bounds and preserve congruences.
2. **Theorem 3.13:** every `K`-automaton has a unique coarsest congruence
   (`theorem3_13_unique_coarsest_congruence`).
3. **Theorem 3.12:** the quotient by the coarsest congruence (`minQuotient`) is a quotient of
   every quotient of `A`, has the minimal number of states, and is unique up to isomorphism.
   The factorization through an arbitrary quotient `B` uses the left inverse `Y_σ · X_φ = I_R`
   of the amalgamation matrix, which the paper leaves implicit (`quotient_factor`).
4. **Proposition 3.16:** with bisimilarity defined as a morphism cospan `A → C ← B` (the
   paper states the proposition without a definition or proof), two automata are bisimilar
   iff their minimal quotients are isomorphic (`prop3_16_bisimilar_iff`).
5. **Section 4:** signatures `sig`, global signatures `gsig`, splitting pairs, the
   refinement step `splitBy`, the protoalgorithm invariant (**Proposition 4.2**), and exact
   finite convergence of every protoalgorithm run to the coarsest congruence lying below the
   initial partition (**Corollary 4.3**), including the augmented initial partition
   `P₀ = {{i}, Q, {t}}` used by all the algorithms of Sections 4–6.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.LombardyS22

/-! ## Section 1: Sums over Saturated Sets and Coarser Classes -/

namespace FinEquiv

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- If `P` is finer than `R`, every `P`-class meeting an `R`-class `C` is contained in `C`. -/
theorem classOf_subset_of_isFinerThan {P R : FinEquiv Q} (h : P.IsFinerThan R) {C : Finset Q}
    (hC : C ∈ R.classes) {r : Q} (hr : r ∈ C) : P.classOf r ⊆ C := by
  intro s hs
  exact (R.mem_same_class_iff hC hr).mpr (h r s ((P.mem_classOf r s).mp hs))

/-- A set `C` that contains the whole `P`-class of each of its elements is the disjoint union of
the `P`-classes it contains. -/
theorem eq_biUnion_classes_of_saturated {P : FinEquiv Q} {C : Finset Q}
    (hsat : ∀ r ∈ C, P.classOf r ⊆ C) : C = (P.classes.filter (· ⊆ C)).biUnion id := by
  ext r
  simp only [Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · intro hr
    exact ⟨P.classOf r, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), hsat r hr⟩,
      P.mem_classOf_self r⟩
  · rintro ⟨D, ⟨_, hDC⟩, hrD⟩
    exact hDC hrD

/-- Sums over a `P`-saturated set decompose into sums over the `P`-classes it contains. -/
theorem sum_eq_sum_classes_of_saturated {M : Type} [AddCommMonoid M] {P : FinEquiv Q}
    {C : Finset Q} (hsat : ∀ r ∈ C, P.classOf r ⊆ C) (f : Q → M) :
    ∑ r ∈ C, f r = ∑ D ∈ P.classes.filter (· ⊆ C), ∑ r ∈ D, f r := by
  have hdisj : ((P.classes.filter (· ⊆ C) : Finset (Finset Q)) : Set (Finset Q)).PairwiseDisjoint
      id :=
    P.classes_pairwiseDisjoint.subset fun D hD => (Finset.mem_filter.mp (Finset.mem_coe.mp hD)).1
  conv_lhs => rw [eq_biUnion_classes_of_saturated hsat]
  rw [Finset.sum_biUnion hdisj]
  rfl

end FinEquiv

section CongruenceSums

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- Congruent states have equal outgoing weights into every set saturated by the congruence. -/
theorem congruence_sum_saturated {A : KAutomaton K α Q} {P : FinEquiv Q}
    (hP : IsCongruenceEqs A P) {C : Finset Q} (hsat : ∀ r ∈ C, P.classOf r ⊆ C) {p q : Q}
    (hpq : P.rel p q) (a : α) :
    ∑ r ∈ C, A.trans p a r = ∑ r ∈ C, A.trans q a r := by
  rw [FinEquiv.sum_eq_sum_classes_of_saturated hsat, FinEquiv.sum_eq_sum_classes_of_saturated hsat]
  exact Finset.sum_congr rfl fun D hD => hP.1 p q hpq a D (Finset.mem_filter.mp hD).1

/-- Congruent states have equal outgoing weights into every class of a coarser partition. -/
theorem congruence_sum_coarser_class {A : KAutomaton K α Q} {P R : FinEquiv Q}
    (hP : IsCongruenceEqs A P) (hPR : P.IsFinerThan R) {p q : Q} (hpq : P.rel p q) (a : α)
    {C : Finset Q} (hC : C ∈ R.classes) :
    ∑ r ∈ C, A.trans p a r = ∑ r ∈ C, A.trans q a r :=
  congruence_sum_saturated hP (fun _ hr => FinEquiv.classOf_subset_of_isFinerThan hPR hC hr) hpq a

/-- **Join principle (finite induction over generating chains):** if `ω` is the equivalence
closure of a relation `G`, and every generating pair `G p q` is identified by some congruence
finer than `ω`, then `ω` is itself a congruence. -/
theorem isCongruenceEqs_of_eqvGen_cover {A : KAutomaton K α Q} {ω : FinEquiv Q}
    {G : Q → Q → Prop} (hω : ∀ p q, ω.rel p q ↔ Relation.EqvGen G p q)
    (hG : ∀ p q, G p q → ∃ P : FinEquiv Q, IsCongruenceEqs A P ∧ P.IsFinerThan ω ∧ P.rel p q) :
    IsCongruenceEqs A ω := by
  have key : ∀ p q, Relation.EqvGen G p q →
      (∀ (a : α) (C : Finset Q), C ∈ ω.classes →
        ∑ r ∈ C, A.trans p a r = ∑ r ∈ C, A.trans q a r) ∧ A.final p = A.final q := by
    intro p q h
    induction h with
    | rel x y hxy =>
        obtain ⟨P, hP, hPω, hxyP⟩ := hG x y hxy
        exact ⟨fun a C hC => congruence_sum_coarser_class hP hPω hxyP a hC, hP.2 x y hxyP⟩
    | refl x => exact ⟨fun _ _ _ => rfl, rfl⟩
    | symm x y _ ih => exact ⟨fun a C hC => (ih.1 a C hC).symm, ih.2.symm⟩
    | trans x y z _ _ ih1 ih2 =>
        exact ⟨fun a C hC => (ih1.1 a C hC).trans (ih2.1 a C hC), ih1.2.trans ih2.2⟩
  exact ⟨fun p q hpq a C hC => (key p q ((hω p q).mp hpq)).1 a C hC,
    fun p q hpq => (key p q ((hω p q).mp hpq)).2⟩

end CongruenceSums

/-! ## Section 2: Joins of Partitions and the Coarsest Congruence (Theorem 3.13) -/

/-- The equivalence closure of a relation `G`, packaged as a `FinEquiv` with classical
decidability. -/
noncomputable def FinEquiv.ofEqvGen {Q : Type} (G : Q → Q → Prop) : FinEquiv Q where
  rel := Relation.EqvGen G
  iseqv := Relation.EqvGen.is_equivalence G
  dec := fun _ _ => Classical.propDecidable _

/-- The join `P ∨ R` of two partitions: the finest partition coarser than both. -/
noncomputable def FinEquiv.join {Q : Type} (P R : FinEquiv Q) : FinEquiv Q :=
  FinEquiv.ofEqvGen (fun p q => P.rel p q ∨ R.rel p q)

namespace FinEquiv

variable {Q : Type}

/-- The left argument of a join is finer than the join. -/
theorem isFinerThan_join_left (P R : FinEquiv Q) : P.IsFinerThan (P.join R) :=
  fun p q h => Relation.EqvGen.rel p q (Or.inl h)

/-- The right argument of a join is finer than the join. -/
theorem isFinerThan_join_right (P R : FinEquiv Q) : R.IsFinerThan (P.join R) :=
  fun p q h => Relation.EqvGen.rel p q (Or.inr h)

/-- The join is the least partition coarser than both arguments. -/
theorem join_isFinerThan {P R S : FinEquiv Q} (hP : P.IsFinerThan S) (hR : R.IsFinerThan S) :
    (P.join R).IsFinerThan S := by
  intro p q h
  change Relation.EqvGen _ p q at h
  induction h with
  | rel x y hxy =>
      rcases hxy with h | h
      · exact hP x y h
      · exact hR x y h
  | refl x => exact S.iseqv.refl x
  | symm x y _ ih => exact S.iseqv.symm ih
  | trans x y z _ _ ih1 ih2 => exact S.iseqv.trans ih1 ih2

/-- The finer-than order on partitions is reflexive. -/
theorem isFinerThan_refl (P : FinEquiv Q) : P.IsFinerThan P := fun _ _ h => h

/-- The finer-than order on partitions is transitive. -/
theorem isFinerThan_trans {P R S : FinEquiv Q} (h1 : P.IsFinerThan R) (h2 : R.IsFinerThan S) :
    P.IsFinerThan S := fun p q h => h2 p q (h1 p q h)

end FinEquiv

section Coarsest

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- **Theorem 3.12 (join step):** the join of two congruences is a congruence. -/
theorem theorem3_12_join_isCongruenceEqs {A : KAutomaton K α Q} {P R : FinEquiv Q}
    (hP : IsCongruenceEqs A P) (hR : IsCongruenceEqs A R) : IsCongruenceEqs A (P.join R) :=
  isCongruenceEqs_of_eqvGen_cover (fun _ _ => Iff.rfl) fun p q h => by
    rcases h with h | h
    · exact ⟨P, hP, FinEquiv.isFinerThan_join_left P R, h⟩
    · exact ⟨R, hR, FinEquiv.isFinerThan_join_right P R, h⟩

/-- Pairs of states identified by at least one congruence of `A`. -/
def CongruentPair (A : KAutomaton K α Q) (p q : Q) : Prop :=
  ∃ P : FinEquiv Q, IsCongruenceEqs A P ∧ P.rel p q

/-- The coarsest congruence of `A`: the equivalence closure of all pairs identified by some
congruence. -/
noncomputable def coarsestCongruence (A : KAutomaton K α Q) : FinEquiv Q :=
  FinEquiv.ofEqvGen (CongruentPair A)

/-- Every congruence is finer than `coarsestCongruence A`. -/
theorem isFinerThan_coarsestCongruence {A : KAutomaton K α Q} {P : FinEquiv Q}
    (hP : IsCongruenceEqs A P) : P.IsFinerThan (coarsestCongruence A) :=
  fun p q h => Relation.EqvGen.rel p q ⟨P, hP, h⟩

/-- `coarsestCongruence A` is a congruence. -/
theorem coarsestCongruence_isCongruenceEqs (A : KAutomaton K α Q) :
    IsCongruenceEqs A (coarsestCongruence A) :=
  isCongruenceEqs_of_eqvGen_cover (fun _ _ => Iff.rfl) fun _ _ ⟨P, hP, h⟩ =>
    ⟨P, hP, isFinerThan_coarsestCongruence hP, h⟩

/-- **Theorem 3.13:** every `K`-automaton has a unique coarsest congruence. -/
theorem theorem3_13_unique_coarsest_congruence (A : KAutomaton K α Q) :
    ∃! ω : FinEquiv Q,
      IsCongruenceEqs A ω ∧ ∀ P : FinEquiv Q, IsCongruenceEqs A P → P.IsFinerThan ω := by
  refine ⟨coarsestCongruence A, ⟨coarsestCongruence_isCongruenceEqs A,
    fun P hP => isFinerThan_coarsestCongruence hP⟩, ?_⟩
  rintro ω ⟨hω, hmax⟩
  exact FinEquiv.eq_of_isCoarserThan_antisymm (hmax _ (coarsestCongruence_isCongruenceEqs A))
    (isFinerThan_coarsestCongruence hω)

/-- A partition that is a congruence and is coarser than every congruence equals
`coarsestCongruence A`. -/
theorem eq_coarsestCongruence_of_maximal {A : KAutomaton K α Q} {ω : FinEquiv Q}
    (hω : IsCongruenceEqs A ω) (hmax : ∀ P : FinEquiv Q, IsCongruenceEqs A P → P.IsFinerThan ω) :
    ω = coarsestCongruence A :=
  FinEquiv.eq_of_isCoarserThan_antisymm (hmax _ (coarsestCongruence_isCongruenceEqs A))
    (isFinerThan_coarsestCongruence hω)

/-- The kernel of any morphism is a congruence (the forward direction of Proposition 3.5). -/
theorem isCongruenceEqs_kernel_of_isMorphism {R : Type} [Fintype R] [DecidableEq R]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {φ : Q → R} (hφ : IsMorphism A B φ) :
    IsCongruenceEqs A (FinEquiv.kernelEquiv φ) :=
  (prop3_5_congruence_iff A _).mp ⟨R, inferInstance, inferInstance, B, φ, hφ, fun _ _ => Iff.rfl⟩

end Coarsest

/-! ## Section 3: Minimal Quotients (Theorem 3.12) and Isomorphisms -/

section MinimalQuotient

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- Amalgamation matrix of the identity map is the identity matrix. -/
theorem amalgamationMat_id : amalgamationMat (K := K) (id : Q → Q) = idMat := by
  funext p q
  simp [amalgamationMat, idMat]

/-- Right identity law `v · I_Q = v` for row vectors. -/
@[simp] theorem rowVecMul_idMat (v : Q → K) : rowVecMul v idMat = v := by
  funext r
  simp only [rowVecMul, idMat, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

/-- Factor map `R → Q/ω` sending `r` to the class of a chosen preimage of `r` under a
surjection `φ : Q → R`. -/
noncomputable def factorMap {R : Type} (φ : Q → R) (hφ : Function.Surjective φ)
    (ω : FinEquiv Q) : R → ω.Quot :=
  fun r => Quotient.mk ω.toSetoid (Function.surjInv hφ r)

/-- **Factorization through a coarser congruence:** if `φ : A → B` is a morphism whose kernel is
finer than a congruence `ω`, then `Q/ω` is a quotient of `B` through `factorMap`. The proof uses
the left-inverse identity `Y_σ · X_φ = I_R` for a section `σ` of `φ`. -/
theorem quotient_factor {R : Type} [Fintype R] [DecidableEq R]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {φ : Q → R} (hφ : IsMorphism A B φ)
    {ω : FinEquiv Q} (hω : IsCongruenceEqs A ω) (hker : ∀ p q, φ p = φ q → ω.rel p q) :
    IsMorphism B (quotientAutomaton A ω) (factorMap φ hφ.1 ω) ∧
      ∀ q, factorMap φ hφ.1 ω (φ q) = Quotient.mk ω.toSetoid q := by
  have hsec : ∀ r, φ (Function.surjInv hφ.1 r) = r := Function.surjInv_eq hφ.1
  have hcomp : ∀ q, factorMap φ hφ.1 ω (φ q) = Quotient.mk ω.toSetoid q := fun q =>
    Quotient.sound (s := ω.toSetoid) (hker _ _ (hsec (φ q)))
  have hmor : IsMorphism A (quotientAutomaton A ω) (Quotient.mk ω.toSetoid) :=
    quotientAutomatonOfSection_morphism A ω hω Quotient.out Quotient.out_eq
  have hYX : matMul (selectionMat (K := K) (Function.surjInv hφ.1)) (amalgamationMat φ) =
      idMat := selectionMat_mul_amalgamationMat φ _ hsec
  have hXX : matMul (amalgamationMat (K := K) φ) (amalgamationMat (factorMap φ hφ.1 ω)) =
      amalgamationMat (Quotient.mk ω.toSetoid) := by
    rw [amalgamationMat_comp]
    congr 1
    funext q
    exact hcomp q
  have hYXω : matMul (selectionMat (K := K) (Function.surjInv hφ.1))
      (amalgamationMat (Quotient.mk ω.toSetoid)) = amalgamationMat (factorMap φ hφ.1 ω) := by
    funext r c
    rw [selectionMat_matMul_left]
    rfl
  refine ⟨⟨fun c => ?_, ?_, fun a => ?_, ?_⟩, hcomp⟩
  · obtain ⟨q, rfl⟩ := Quotient.exists_rep c
    exact ⟨φ q, hcomp q⟩
  · rw [← hφ.2.1, rowVecMul_matMul, hXX]
    exact hmor.2.1
  · calc matMul (B.letterMat a) (amalgamationMat (factorMap φ hφ.1 ω))
        = matMul (matMul (matMul (selectionMat (Function.surjInv hφ.1)) (amalgamationMat φ))
            (B.letterMat a)) (amalgamationMat (factorMap φ hφ.1 ω)) := by
          rw [hYX, idMat_matMul]
      _ = matMul (selectionMat (Function.surjInv hφ.1))
            (matMul (matMul (A.letterMat a) (amalgamationMat φ))
              (amalgamationMat (factorMap φ hφ.1 ω))) := by
          rw [matMul_assoc (selectionMat _) (amalgamationMat φ), ← hφ.2.2.1 a, matMul_assoc]
      _ = matMul (selectionMat (Function.surjInv hφ.1))
            (matMul (A.letterMat a) (amalgamationMat (Quotient.mk ω.toSetoid))) := by
          rw [matMul_assoc (A.letterMat a), hXX]
      _ = matMul (selectionMat (Function.surjInv hφ.1))
            (matMul (amalgamationMat (Quotient.mk ω.toSetoid))
              ((quotientAutomaton A ω).letterMat a)) := by
          rw [hmor.2.2.1 a]
      _ = matMul (amalgamationMat (factorMap φ hφ.1 ω)) ((quotientAutomaton A ω).letterMat a) := by
          rw [← matMul_assoc, hYXω]
  · calc B.final
        = matColMul (matMul (selectionMat (K := K) (Function.surjInv hφ.1)) (amalgamationMat φ))
            B.final := by rw [hYX, idMat_matColMul]
      _ = matColMul (selectionMat (Function.surjInv hφ.1)) A.final := by
          rw [matMul_matColMul, ← hφ.2.2.2]
      _ = matColMul (selectionMat (Function.surjInv hφ.1))
            (matColMul (amalgamationMat (Quotient.mk ω.toSetoid)) (quotientAutomaton A ω).final) := by
          rw [← hmor.2.2.2]
      _ = matColMul (amalgamationMat (factorMap φ hφ.1 ω)) (quotientAutomaton A ω).final := by
          rw [← matMul_matColMul, hYXω]

/-- The minimal quotient `A / ω` of `A`, where `ω` is the coarsest congruence. -/
noncomputable def minQuotient (A : KAutomaton K α Q) :
    KAutomaton K α (coarsestCongruence A).Quot :=
  quotientAutomaton A (coarsestCongruence A)

/-- The canonical morphism `Q → Q/ω` onto the minimal quotient. -/
noncomputable def minQuotientMap (A : KAutomaton K α Q) : Q → (coarsestCongruence A).Quot :=
  Quotient.mk (coarsestCongruence A).toSetoid

/-- The canonical map is a morphism from `A` onto its minimal quotient. -/
theorem minQuotient_isMorphism (A : KAutomaton K α Q) :
    IsMorphism A (minQuotient A) (minQuotientMap A) :=
  quotientAutomatonOfSection_morphism A _ (coarsestCongruence_isCongruenceEqs A) Quotient.out
    Quotient.out_eq

/-- **Universal property:** the minimal quotient is a quotient of every quotient of `A`,
compatibly with the canonical maps. -/
theorem minQuotient_universal {R : Type} [Fintype R] [DecidableEq R]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {φ : Q → R} (hφ : IsMorphism A B φ) :
    ∃ ψ : R → (coarsestCongruence A).Quot,
      IsMorphism B (minQuotient A) ψ ∧ ∀ q, ψ (φ q) = minQuotientMap A q :=
  ⟨_, quotient_factor hφ (coarsestCongruence_isCongruenceEqs A)
    (fun p q h => isFinerThan_coarsestCongruence (isCongruenceEqs_kernel_of_isMorphism hφ) p q h)⟩

/-- An isomorphism of `K`-automata: a bijective morphism. -/
def IsIsomorphism {R : Type} [Fintype R] [DecidableEq R]
    (A : KAutomaton K α Q) (B : KAutomaton K α R) (φ : Q → R) : Prop :=
  Function.Bijective φ ∧ IsMorphism A B φ

/-- Two `K`-automata are isomorphic if some bijective morphism connects them. -/
def AreIsomorphic {R : Type} [Fintype R] [DecidableEq R]
    (A : KAutomaton K α Q) (B : KAutomaton K α R) : Prop :=
  ∃ φ : Q → R, IsIsomorphism A B φ

/-- The inverse of an isomorphism is a morphism (hence an isomorphism). -/
theorem isIsomorphism_symm {R : Type} [Fintype R] [DecidableEq R]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {φ : Q → R} (h : IsIsomorphism A B φ) :
    IsIsomorphism B A (Equiv.ofBijective φ h.1).symm := by
  set e := Equiv.ofBijective φ h.1 with he
  have hφe : ∀ q, e q = φ q := fun _ => rfl
  have h1 : matMul (amalgamationMat (K := K) φ) (amalgamationMat e.symm) = idMat := by
    rw [amalgamationMat_comp]
    have : (e.symm ∘ φ) = id := by
      funext q
      simp only [Function.comp_apply, id]
      rw [← hφe q]
      exact e.symm_apply_apply q
    rw [this, amalgamationMat_id]
  have h2 : matMul (amalgamationMat (K := K) e.symm) (amalgamationMat φ) = idMat := by
    rw [amalgamationMat_comp]
    have : (φ ∘ e.symm) = id := by
      funext r
      simp only [Function.comp_apply, id]
      rw [← hφe]
      exact e.apply_symm_apply r
    rw [this, amalgamationMat_id]
  refine ⟨e.symm.bijective, e.symm.surjective, ?_, fun a => ?_, ?_⟩
  · rw [← h.2.2.1, rowVecMul_matMul, h1, rowVecMul_idMat]
  · calc matMul (B.letterMat a) (amalgamationMat e.symm)
        = matMul (matMul (matMul (amalgamationMat e.symm) (amalgamationMat φ)) (B.letterMat a))
            (amalgamationMat e.symm) := by rw [h2, idMat_matMul]
      _ = matMul (amalgamationMat e.symm)
            (matMul (matMul (A.letterMat a) (amalgamationMat φ)) (amalgamationMat e.symm)) := by
          rw [matMul_assoc (amalgamationMat e.symm), ← h.2.2.2.1 a, matMul_assoc]
      _ = matMul (amalgamationMat e.symm) (A.letterMat a) := by
          rw [matMul_assoc (A.letterMat a), h1, matMul_idMat]
  · calc B.final
        = matColMul (matMul (amalgamationMat (K := K) e.symm) (amalgamationMat φ)) B.final := by
          rw [h2, idMat_matColMul]
      _ = matColMul (amalgamationMat e.symm) A.final := by
          rw [matMul_matColMul, ← h.2.2.2.2]

/-- Isomorphism of automata is reflexive. -/
theorem AreIsomorphic.refl (A : KAutomaton K α Q) : AreIsomorphic A A :=
  ⟨id, Function.bijective_id, morphism_id A⟩

/-- Isomorphism of automata is symmetric. -/
theorem AreIsomorphic.symm {R : Type} [Fintype R] [DecidableEq R]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} (h : AreIsomorphic A B) : AreIsomorphic B A :=
  let ⟨_, hφ⟩ := h
  ⟨_, isIsomorphism_symm hφ⟩

/-- Isomorphism of automata is transitive. -/
theorem AreIsomorphic.trans {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {C : KAutomaton K α S}
    (h1 : AreIsomorphic A B) (h2 : AreIsomorphic B C) : AreIsomorphic A C :=
  let ⟨φ, hφ⟩ := h1
  let ⟨ψ, hψ⟩ := h2
  ⟨ψ ∘ φ, hψ.1.comp hφ.1, morphism_comp hφ.2 hψ.2⟩

/-- **Theorem 3.12 (Minimal Quotient):** the minimal quotient is a quotient of `A`; it is a
quotient of every quotient `B` of `A`; it has at most as many states as any quotient; and any
quotient with at most as many states is isomorphic to it. -/
theorem theorem3_12_minimal_quotient (A : KAutomaton K α Q) :
    IsMorphism A (minQuotient A) (minQuotientMap A) ∧
    ∀ {R : Type} [Fintype R] [DecidableEq R] (B : KAutomaton K α R) (φ : Q → R),
      IsMorphism A B φ →
        (∃ ψ : R → (coarsestCongruence A).Quot,
          IsMorphism B (minQuotient A) ψ ∧ ∀ q, ψ (φ q) = minQuotientMap A q) ∧
        Fintype.card (coarsestCongruence A).Quot ≤ Fintype.card R ∧
        (Fintype.card R ≤ Fintype.card (coarsestCongruence A).Quot →
          AreIsomorphic B (minQuotient A)) := by
  refine ⟨minQuotient_isMorphism A, fun B φ hφ => ?_⟩
  obtain ⟨ψ, hψ, hcomp⟩ := minQuotient_universal hφ
  have hcard := Fintype.card_le_of_surjective ψ hψ.1
  refine ⟨⟨ψ, hψ, hcomp⟩, hcard, fun hle => ⟨ψ, ?_, hψ⟩⟩
  exact (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ.1, le_antisymm hle hcard⟩

/-- A morphism `A → C` induces an isomorphism between the minimal quotients of `A` and `C`. -/
theorem areIsomorphic_minQuotient_of_isMorphism {S : Type} [Fintype S] [DecidableEq S]
    {A : KAutomaton K α Q} {C : KAutomaton K α S} {φ : Q → S} (hφ : IsMorphism A C φ) :
    AreIsomorphic (minQuotient A) (minQuotient C) := by
  obtain ⟨ψ₁, hψ₁, -⟩ := minQuotient_universal hφ
  obtain ⟨χ, hχ, -⟩ := minQuotient_universal hψ₁
  obtain ⟨ξ, hξ, -⟩ := minQuotient_universal (morphism_comp hφ (minQuotient_isMorphism C))
  have h1 := Fintype.card_le_of_surjective χ hχ.1
  have h2 := Fintype.card_le_of_surjective ξ hξ.1
  exact ⟨χ, (Fintype.bijective_iff_surjective_and_card χ).mpr ⟨hχ.1, le_antisymm h2 h1⟩, hχ⟩

end MinimalQuotient

/-! ## Section 4: Bisimilarity (Proposition 3.16) -/

section Bisimilarity

variable {K α Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Semiring K]

/-- Two `K`-automata are bisimilar if they have a common quotient, i.e. there is a morphism
cospan `A → C ← B`. -/
def Bisimilar (A : KAutomaton K α Q) (B : KAutomaton K α R) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (C : KAutomaton K α S) (φ : Q → S)
    (ψ : R → S), IsMorphism A C φ ∧ IsMorphism B C ψ

/-- **Proposition 3.16:** two `K`-automata are bisimilar iff their minimal quotients are
isomorphic. -/
theorem prop3_16_bisimilar_iff (A : KAutomaton K α Q) (B : KAutomaton K α R) :
    Bisimilar A B ↔ AreIsomorphic (minQuotient A) (minQuotient B) := by
  constructor
  · rintro ⟨S, hS, hdS, C, φ, ψ, hφ, hψ⟩
    exact (areIsomorphic_minQuotient_of_isMorphism hφ).trans
      (areIsomorphic_minQuotient_of_isMorphism hψ).symm
  · rintro ⟨θ, hθ⟩
    exact ⟨_, inferInstance, inferInstance, minQuotient B, θ ∘ minQuotientMap A, minQuotientMap B,
      morphism_comp (minQuotient_isMorphism A) hθ.2, minQuotient_isMorphism B⟩

/-- Bisimilar automata realize the same series. -/
theorem Bisimilar.behavior_eq {A : KAutomaton K α Q} {B : KAutomaton K α R}
    (h : Bisimilar A B) : A.behavior = B.behavior := by
  obtain ⟨S, hS, hdS, C, φ, ψ, hφ, hψ⟩ := h
  exact (morphism_behavior_eq hφ).trans (morphism_behavior_eq hψ).symm

/-- Every automaton is bisimilar to its minimal quotient. -/
theorem bisimilar_minQuotient (A : KAutomaton K α Q) : Bisimilar A (minQuotient A) :=
  ⟨_, inferInstance, inferInstance, minQuotient A, minQuotientMap A, id,
    minQuotient_isMorphism A, morphism_id _⟩

end Bisimilarity

/-! ## Section 5: Signatures, Stability, and Splitting Pairs (Section 4.1) -/

section Signatures

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- The signature `sig[p, D] : α → K` of a state `p` with respect to a subset `D`:
`sig[p, D](a) = ∑_{q ∈ D} E(p, a, q)`. -/
def sig (A : KAutomaton K α Q) (p : Q) (D : Finset Q) : α → K :=
  fun a => ∑ q ∈ D, A.trans p a q

/-- Unfolding of `sig` at a letter. -/
theorem sig_apply (A : KAutomaton K α Q) (p : Q) (D : Finset Q) (a : α) :
    sig A p D a = ∑ q ∈ D, A.trans p a q := rfl

/-- The signature with respect to the empty set is zero. -/
@[simp] theorem sig_empty (A : KAutomaton K α Q) (p : Q) : sig A p ∅ = 0 := by
  funext a
  simp [sig]

/-- Signatures are additive over disjoint unions. -/
theorem sig_union_of_disjoint (A : KAutomaton K α Q) (p : Q) {D E : Finset Q}
    (h : Disjoint D E) : sig A p (D ∪ E) = sig A p D + sig A p E := by
  funext a
  simp only [sig, Pi.add_apply]
  exact Finset.sum_union h

/-- Splitting a set into a subset and its complement adds the signatures. -/
theorem sig_sdiff_add (A : KAutomaton K α Q) (p : Q) {C D : Finset Q} (h : C ⊆ D) :
    sig A p (D \ C) + sig A p C = sig A p D := by
  funext a
  simp only [sig, Pi.add_apply]
  exact Finset.sum_sdiff h

/-- A partition `P` is stable with respect to a set `X` if all `P`-equivalent states have the
same signature with respect to `X`. -/
def IsStableWrt (A : KAutomaton K α Q) (P : FinEquiv Q) (X : Finset Q) : Prop :=
  ∀ p q, P.rel p q → sig A p X = sig A q X

/-- Stability is inherited by every finer partition. -/
theorem IsStableWrt.of_isFinerThan {A : KAutomaton K α Q} {P P' : FinEquiv Q} {X : Finset Q}
    (h : IsStableWrt A P X) (hP' : P'.IsFinerThan P) : IsStableWrt A P' X :=
  fun p q hpq => h p q (hP' p q hpq)

/-- Every partition is stable with respect to the empty set. -/
theorem isStableWrt_empty (A : KAutomaton K α Q) (P : FinEquiv Q) : IsStableWrt A P ∅ :=
  fun p q _ => by simp

/-- Stability is preserved by disjoint unions. -/
theorem IsStableWrt.union {A : KAutomaton K α Q} {P : FinEquiv Q} {X Y : Finset Q}
    (hX : IsStableWrt A P X) (hY : IsStableWrt A P Y) (hXY : Disjoint X Y) :
    IsStableWrt A P (X ∪ Y) := fun p q hpq => by
  rw [sig_union_of_disjoint A p hXY, sig_union_of_disjoint A q hXY, hX p q hpq, hY p q hpq]

/-- A congruence is stable with respect to every set it saturates. -/
theorem isStableWrt_of_congruence_saturated {A : KAutomaton K α Q} {P : FinEquiv Q}
    (hP : IsCongruenceEqs A P) {X : Finset Q} (hsat : ∀ r ∈ X, P.classOf r ⊆ X) :
    IsStableWrt A P X :=
  fun _ _ hpq => funext fun a => congruence_sum_saturated hP hsat hpq a

/-- A congruence finer than `P` is stable with respect to every class of `P` (the core of
**Proposition 4.2**). -/
theorem isStableWrt_of_congruence_coarser_class {A : KAutomaton K α Q} {R P : FinEquiv Q}
    (hR : IsCongruenceEqs A R) (hRP : R.IsFinerThan P) {D : Finset Q} (hD : D ∈ P.classes) :
    IsStableWrt A R D :=
  isStableWrt_of_congruence_saturated hR fun _ hr =>
    FinEquiv.classOf_subset_of_isFinerThan hRP hD hr

/-- A pair `(C, D)` of classes of `P` is a splitting pair if two states of `C` have different
signatures with respect to `D`. -/
def IsSplittingPair (A : KAutomaton K α Q) (P : FinEquiv Q) (C D : Finset Q) : Prop :=
  C ∈ P.classes ∧ D ∈ P.classes ∧ ∃ p ∈ C, ∃ q ∈ C, sig A p D ≠ sig A q D

/-- `P` has no splitting pair iff it is stable with respect to each of its classes. -/
theorem forall_not_isSplittingPair_iff (A : KAutomaton K α Q) (P : FinEquiv Q) :
    (∀ C D, ¬ IsSplittingPair A P C D) ↔ ∀ D ∈ P.classes, IsStableWrt A P D := by
  constructor
  · intro h D hD p q hpq
    by_contra hne
    exact h (P.classOf p) D ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), hD, p,
      P.mem_classOf_self p, q, (P.mem_classOf p q).mpr hpq, hne⟩
  · rintro h C D ⟨hC, hD, p, hp, q, hq, hne⟩
    exact hne (h D hD p q ((P.mem_same_class_iff hC hp).mp hq))

/-- A partition is a congruence iff it is stable with respect to each of its classes and
identifies only states with equal final weights. -/
theorem isCongruenceEqs_iff_stable (A : KAutomaton K α Q) (P : FinEquiv Q) :
    IsCongruenceEqs A P ↔
      (∀ D ∈ P.classes, IsStableWrt A P D) ∧ ∀ p q, P.rel p q → A.final p = A.final q := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun D hD p q hpq => funext fun a => h1 p q hpq a D hD, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p q hpq a C hC => congrFun (h1 C hC p q hpq) a, h2⟩

/-- **Section 4.2 criterion:** a partition whose classes have constant final weights is a
congruence iff it has no splitting pair. -/
theorem isCongruenceEqs_iff_no_splittingPair (A : KAutomaton K α Q) (P : FinEquiv Q)
    (hfin : ∀ p q, P.rel p q → A.final p = A.final q) :
    IsCongruenceEqs A P ↔ ∀ C D, ¬ IsSplittingPair A P C D := by
  rw [isCongruenceEqs_iff_stable, forall_not_isSplittingPair_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hfin⟩⟩

/-- The global signature `GSig[p]` of `p` with respect to `P`, indexed by representatives:
`GSig[p](r) = sig[p, [r]_P]`. -/
def gsig (A : KAutomaton K α Q) (P : FinEquiv Q) (p : Q) : Q → α → K :=
  fun r => sig A p (P.classOf r)

/-- Two global signatures agree iff the signatures agree with respect to every class. -/
theorem gsig_eq_iff (A : KAutomaton K α Q) (P : FinEquiv Q) (p q : Q) :
    gsig A P p = gsig A P q ↔ ∀ D ∈ P.classes, sig A p D = sig A q D := by
  constructor
  · intro h D hD
    rw [FinEquiv.classes, Finset.mem_image] at hD
    obtain ⟨r, _, rfl⟩ := hD
    exact congrFun h r
  · intro h
    funext r
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))

/-- A partition with constant final weights on classes is a congruence iff all equivalent
states have equal global signatures. -/
theorem isCongruenceEqs_iff_gsig (A : KAutomaton K α Q) (P : FinEquiv Q)
    (hfin : ∀ p q, P.rel p q → A.final p = A.final q) :
    IsCongruenceEqs A P ↔ ∀ p q, P.rel p q → gsig A P p = gsig A P q := by
  rw [isCongruenceEqs_iff_stable]
  constructor
  · rintro ⟨h, -⟩ p q hpq
    exact (gsig_eq_iff A P p q).mpr fun D hD => h D hD p q hpq
  · intro h
    exact ⟨fun D hD p q hpq => (gsig_eq_iff A P p q).mp (h p q hpq) D hD, hfin⟩

end Signatures

/-! ## Section 6: Refinement Steps and the Protoalgorithm (Proposition 4.2, Corollary 4.3) -/

/-- Refinement of a partition by a key function: two states stay equivalent iff they were
equivalent and have the same key. -/
def FinEquiv.refineBy {Q β : Type} [DecidableEq β] (P : FinEquiv Q) (f : Q → β) : FinEquiv Q where
  rel p q := P.rel p q ∧ f p = f q
  iseqv :=
    ⟨fun p => ⟨P.iseqv.refl p, rfl⟩, fun h => ⟨P.iseqv.symm h.1, h.2.symm⟩,
      fun h1 h2 => ⟨P.iseqv.trans h1.1 h2.1, h1.2.trans h2.2⟩⟩
  dec p q := inferInstanceAs (Decidable (P.rel p q ∧ f p = f q))

namespace FinEquiv

variable {Q β : Type} [DecidableEq β]

/-- Unfolding of the refined relation. -/
theorem refineBy_rel (P : FinEquiv Q) (f : Q → β) (p q : Q) :
    (P.refineBy f).rel p q ↔ P.rel p q ∧ f p = f q := Iff.rfl

/-- A refinement is finer than the original partition. -/
theorem refineBy_isFinerThan (P : FinEquiv Q) (f : Q → β) : (P.refineBy f).IsFinerThan P :=
  fun _ _ h => h.1

/-- Any partition finer than `P` on which the key is invariant stays finer than the
refinement. -/
theorem isFinerThan_refineBy {P R : FinEquiv Q} {f : Q → β} (hRP : R.IsFinerThan P)
    (hf : ∀ p q, R.rel p q → f p = f q) : R.IsFinerThan (P.refineBy f) :=
  fun p q h => ⟨hRP p q h, hf p q h⟩

end FinEquiv

section Protoalgorithm

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K] [Fintype α] [DecidableEq K]

/-- Key used by the split of `C` by `D`: states of `C` are keyed by their signature with
respect to `D`, and states outside `C` all receive the same key. -/
def splitKey (A : KAutomaton K α Q) (C D : Finset Q) (p : Q) : Option (α → K) :=
  if p ∈ C then some (sig A p D) else none

/-- The refinement `P ⊲ split[C, D]` of the protoalgorithm. -/
def splitBy (A : KAutomaton K α Q) (P : FinEquiv Q) (C D : Finset Q) : FinEquiv Q :=
  P.refineBy (splitKey A C D)

/-- A split is finer than the original partition. -/
theorem splitBy_isFinerThan (A : KAutomaton K α Q) (P : FinEquiv Q) (C D : Finset Q) :
    (splitBy A P C D).IsFinerThan P :=
  FinEquiv.refineBy_isFinerThan P _

/-- Splitting along a splitting pair changes the partition. -/
theorem splitBy_ne_of_isSplittingPair {A : KAutomaton K α Q} {P : FinEquiv Q} {C D : Finset Q}
    (h : IsSplittingPair A P C D) : splitBy A P C D ≠ P := by
  obtain ⟨hC, _, p, hp, q, hq, hne⟩ := h
  intro heq
  have hpq : P.rel p q := (P.mem_same_class_iff hC hp).mp hq
  rw [← heq] at hpq
  have hkey := hpq.2
  simp only [splitKey, hp, hq, ↓reduceIte, Option.some.injEq] at hkey
  exact hne hkey

/-- **Proposition 4.2 (one step):** if a congruence `R` is finer than `P`, it remains finer
than every split of a class of `P` by a class of `P`. -/
theorem prop4_2_splitBy_preserves {A : KAutomaton K α Q} {P R : FinEquiv Q}
    (hR : IsCongruenceEqs A R) (hRP : R.IsFinerThan P) {C D : Finset Q} (hC : C ∈ P.classes)
    (hD : D ∈ P.classes) : R.IsFinerThan (splitBy A P C D) := by
  refine FinEquiv.isFinerThan_refineBy hRP fun p q hpq => ?_
  have hPpq := hRP p q hpq
  unfold splitKey
  by_cases hp : p ∈ C
  · have hq : q ∈ C := (P.mem_same_class_iff hC hp).mpr hPpq
    simp only [hp, hq, ↓reduceIte]
    rw [isStableWrt_of_congruence_coarser_class hR hRP hD p q hpq]
  · have hq : q ∉ C := fun hq => hp ((P.mem_same_class_iff hC hq).mpr (P.iseqv.symm hPpq))
    simp only [hp, hq, ↓reduceIte]

/-- One step of the protoalgorithm: split along some splitting pair. -/
def ProtoStep (A : KAutomaton K α Q) (P P' : FinEquiv Q) : Prop :=
  ∃ C D, IsSplittingPair A P C D ∧ P' = splitBy A P C D

/-- A run of `n` protoalgorithm steps from `P₀` to `P`. -/
inductive ProtoRun (A : KAutomaton K α Q) (P₀ : FinEquiv Q) : ℕ → FinEquiv Q → Prop where
  -- The empty run.
  | refl : ProtoRun A P₀ 0 P₀
  -- Extend a run by one splitting step.
  | tail {n : ℕ} {P P' : FinEquiv Q} : ProtoRun A P₀ n P → ProtoStep A P P' →
      ProtoRun A P₀ (n + 1) P'

/-- Each protoalgorithm step strictly increases the number of classes. -/
theorem ProtoStep.card_lt {A : KAutomaton K α Q} {P P' : FinEquiv Q} (h : ProtoStep A P P') :
    P.classes.card < P'.classes.card := by
  obtain ⟨C, D, hsp, rfl⟩ := h
  exact FinEquiv.classes_card_lt_of_strict_finer (splitBy_isFinerThan A P C D)
    (splitBy_ne_of_isSplittingPair hsp)

/-- Each protoalgorithm step produces a finer partition. -/
theorem ProtoStep.isFinerThan {A : KAutomaton K α Q} {P P' : FinEquiv Q} (h : ProtoStep A P P') :
    P'.IsFinerThan P := by
  obtain ⟨C, D, _, rfl⟩ := h
  exact splitBy_isFinerThan A P C D

/-- **Exact finite convergence bound:** a run of `n` steps from `P₀` satisfies
`|P₀| + n ≤ |Q|`, so every run has at most `|Q| - |P₀|` steps. -/
theorem ProtoRun.card_add_le {A : KAutomaton K α Q} {P₀ P : FinEquiv Q} {n : ℕ}
    (h : ProtoRun A P₀ n P) : P₀.classes.card + n ≤ P.classes.card := by
  induction h with
  | refl => simp
  | tail _ hstep ih =>
      have := hstep.card_lt
      omega

/-- Every protoalgorithm run has at most `|Q| - |P₀|` steps. -/
theorem ProtoRun.length_le {A : KAutomaton K α Q} {P₀ P : FinEquiv Q} {n : ℕ}
    (h : ProtoRun A P₀ n P) : n ≤ Fintype.card Q - P₀.classes.card := by
  have h1 := h.card_add_le
  have h2 := FinEquiv.classes_card_le_card P
  omega

/-- The reverse step relation of the protoalgorithm is well founded: there is no infinite run. -/
theorem protoStep_wellFounded (A : KAutomaton K α Q) :
    WellFounded (fun P' P : FinEquiv Q => ProtoStep A P P') :=
  Subrelation.wf (fun {P' P} (h : ProtoStep A P P') => by
      show Fintype.card Q - P'.classes.card < Fintype.card Q - P.classes.card
      have h1 := h.card_lt
      have h2 := FinEquiv.classes_card_le_card P'
      omega)
    (measure fun P : FinEquiv Q => Fintype.card Q - P.classes.card).wf

/-- A run ends in a partition finer than its start. -/
theorem ProtoRun.isFinerThan {A : KAutomaton K α Q} {P₀ P : FinEquiv Q} {n : ℕ}
    (h : ProtoRun A P₀ n P) : P.IsFinerThan P₀ := by
  induction h with
  | refl => exact FinEquiv.isFinerThan_refl _
  | tail _ hstep ih => exact FinEquiv.isFinerThan_trans hstep.isFinerThan ih

/-- **Proposition 4.2 (invariant):** every congruence finer than the initial partition stays
finer than the current partition throughout a run. -/
theorem prop4_2_protoRun_invariant {A : KAutomaton K α Q} {P₀ P R : FinEquiv Q} {n : ℕ}
    (h : ProtoRun A P₀ n P) (hR : IsCongruenceEqs A R) (hR₀ : R.IsFinerThan P₀) :
    R.IsFinerThan P := by
  induction h with
  | refl => exact hR₀
  | tail _ hstep ih =>
      obtain ⟨C, D, ⟨hC, hD, _⟩, rfl⟩ := hstep
      exact prop4_2_splitBy_preserves hR ih hC hD

/-- **Corollary 4.3:** if the initial partition has constant final weights on its classes, a run
that ends without splitting pairs ends at a congruence that is coarser than every congruence
finer than the initial partition. -/
theorem cor4_3_protoRun_terminal {A : KAutomaton K α Q} {P₀ P : FinEquiv Q} {n : ℕ}
    (h : ProtoRun A P₀ n P) (hfin : ∀ p q, P₀.rel p q → A.final p = A.final q)
    (hterm : ∀ C D, ¬ IsSplittingPair A P C D) :
    IsCongruenceEqs A P ∧ P.IsFinerThan P₀ ∧
      ∀ R : FinEquiv Q, IsCongruenceEqs A R → R.IsFinerThan P₀ → R.IsFinerThan P := by
  have hfine := h.isFinerThan
  refine ⟨(isCongruenceEqs_iff_no_splittingPair A P fun p q hpq => hfin p q (hfine p q hpq)).mpr
    hterm, hfine, fun R hR hR₀ => prop4_2_protoRun_invariant h hR hR₀⟩

open Classical in
/-- The deterministic protoalgorithm, splitting along a chosen splitting pair until none
remains. -/
noncomputable def protoalgorithm (A : KAutomaton K α Q) (P : FinEquiv Q) : FinEquiv Q :=
  if h : ∃ C D, IsSplittingPair A P C D then
    protoalgorithm A (splitBy A P h.choose h.choose_spec.choose)
  else P
termination_by Fintype.card Q - P.classes.card
decreasing_by
  have hlt := FinEquiv.classes_card_lt_of_strict_finer (splitBy_isFinerThan A P _ _)
    (splitBy_ne_of_isSplittingPair h.choose_spec.choose_spec)
  have hle := FinEquiv.classes_card_le_card (splitBy A P h.choose h.choose_spec.choose)
  omega

/-- The deterministic protoalgorithm is realized by a terminating run with no splitting pair
left at its end. -/
theorem protoalgorithm_spec (A : KAutomaton K α Q) (P : FinEquiv Q) :
    ∃ n, ProtoRun A P n (protoalgorithm A P) ∧
      ∀ C D, ¬ IsSplittingPair A (protoalgorithm A P) C D := by
  suffices H : ∀ m (P' : FinEquiv Q) (k : ℕ), Fintype.card Q - P'.classes.card = m →
      ProtoRun A P k P' → ∃ n, ProtoRun A P n (protoalgorithm A P') ∧
        ∀ C D, ¬ IsSplittingPair A (protoalgorithm A P') C D from
    H _ P 0 rfl ProtoRun.refl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro P' k hm hrun
      rw [protoalgorithm]
      split_ifs with hs
      · have hstep : ProtoStep A P' (splitBy A P' hs.choose hs.choose_spec.choose) :=
          ⟨_, _, hs.choose_spec.choose_spec, rfl⟩
        have hlt := hstep.card_lt
        have hle := FinEquiv.classes_card_le_card (splitBy A P' hs.choose hs.choose_spec.choose)
        exact ih _ (by omega) _ (k + 1) rfl (hrun.tail hstep)
      · simp only [not_exists] at hs
        exact ⟨k, hrun, fun C D => hs C D⟩

/-- The protoalgorithm started from the kernel of the final-weight map computes the coarsest
congruence of `A`. -/
theorem protoalgorithm_finalKernel_eq_coarsest (A : KAutomaton K α Q) {n : ℕ} {P : FinEquiv Q}
    (h : ProtoRun A (FinEquiv.kernelEquiv A.final) n P) (hterm : ∀ C D, ¬ IsSplittingPair A P C D) :
    P = coarsestCongruence A := by
  obtain ⟨hP, -, hmax⟩ := cor4_3_protoRun_terminal h (fun _ _ h => h) hterm
  exact eq_coarsestCongruence_of_maximal hP fun R hR => hmax R hR fun p q hpq => hR.2 p q hpq

end Protoalgorithm

/-! ## Section 7: The Augmented Initial Partition `P₀ = {{i}, Q, {t}}` -/

/-- The initial partition `P₀ = {{i}, Q, {t}}` of the augmented state space. -/
def augInitialPartition (Q : Type) : FinEquiv (AugState Q) :=
  liftEquivToAug (FinEquiv.univEquiv Q)

/-- Lifting partitions to augmented state spaces is monotone. -/
theorem liftEquivToAug_isFinerThan {Q : Type} {P R : FinEquiv Q} (h : P.IsFinerThan R) :
    (liftEquivToAug P).IsFinerThan (liftEquivToAug R) := by
  intro s₁ s₂ hs
  cases s₁ <;> cases s₂ <;> first | exact hs | exact h _ _ hs

/-- Restricting partitions from augmented state spaces is monotone. -/
theorem restrictAugEquiv_isFinerThan {Q : Type} {P R : FinEquiv (AugState Q)}
    (h : P.IsFinerThan R) : (restrictAugEquiv P).IsFinerThan (restrictAugEquiv R) :=
  fun _ _ hpq => h _ _ hpq

/-- Every lifted partition is finer than `P₀`. -/
theorem liftEquivToAug_isFinerThan_initial {Q : Type} (P : FinEquiv Q) :
    (liftEquivToAug P).IsFinerThan (augInitialPartition Q) :=
  liftEquivToAug_isFinerThan fun _ _ _ => trivial

/-- Every partition finer than `P₀` isolates `i` and `t` (Eq. (10)). -/
theorem isEq10_of_isFinerThan_initial {Q : Type} [Fintype Q] {P : FinEquiv (AugState Q)}
    (h : P.IsFinerThan (augInitialPartition Q)) : IsEq10 P := by
  rw [isEq10_iff]
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h0 := h _ _ hs
    cases s <;> first | rfl | exact h0.elim
  · have h0 := h _ _ hs
    cases s <;> first | rfl | exact h0.elim

section AugmentedCoarsest

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- The classes of `P₀` have constant final weights in every augmented automaton. -/
theorem augInitialPartition_final (A : KAutomaton K α Q) :
    ∀ s₁ s₂, (augInitialPartition Q).rel s₁ s₂ → (augment A).final s₁ = (augment A).final s₂ := by
  intro s₁ s₂ hs
  cases s₁ <;> cases s₂ <;> first | rfl | exact hs.elim

/-- **Identification of the augmented result:** a congruence of `Ã` that is finer than `P₀` and
coarser than every congruence of `Ã` finer than `P₀` is the lift of the coarsest congruence
of `A`. -/
theorem eq_lift_coarsest_of_maximal {A : KAutomaton K α Q} {P : FinEquiv (AugState Q)}
    (hP : IsCongruenceEqs (augment A) P) (hP₀ : P.IsFinerThan (augInitialPartition Q))
    (hmax : ∀ R : FinEquiv (AugState Q), IsCongruenceEqs (augment A) R →
      R.IsFinerThan (augInitialPartition Q) → R.IsFinerThan P) :
    P = liftEquivToAug (coarsestCongruence A) := by
  have h10 := isEq10_of_isFinerThan_initial hP₀
  have hres : IsCongruenceEqs A (restrictAugEquiv P) :=
    (remark3_11_eq11_of_eq10 A h10).2 ⟨h10, hP⟩
  have hlift : IsCongruenceEqs (augment A) (liftEquivToAug (coarsestCongruence A)) :=
    ((remark3_11_augCongruence_iff A _).mp (coarsestCongruence_isCongruenceEqs A)).2
  apply FinEquiv.eq_of_isCoarserThan_antisymm
  · exact hmax _ hlift (liftEquivToAug_isFinerThan_initial _)
  · rw [← lift_restrictAugEquiv h10]
    exact liftEquivToAug_isFinerThan (isFinerThan_coarsestCongruence hres)

variable [Fintype α] [DecidableEq K]

/-- **Corollary 4.3 (augmented form):** every protoalgorithm run on `Ã` from `P₀` that ends
without splitting pairs ends at the lift of the coarsest congruence of `A`. -/
theorem cor4_3_augmented {A : KAutomaton K α Q} {n : ℕ} {P : FinEquiv (AugState Q)}
    (h : ProtoRun (augment A) (augInitialPartition Q) n P)
    (hterm : ∀ C D, ¬ IsSplittingPair (augment A) P C D) :
    P = liftEquivToAug (coarsestCongruence A) := by
  obtain ⟨hP, hP₀, hmax⟩ := cor4_3_protoRun_terminal h (augInitialPartition_final A) hterm
  exact eq_lift_coarsest_of_maximal hP hP₀ hmax

/-- The deterministic protoalgorithm on `Ã` from `P₀` computes the lift of the coarsest
congruence of `A`. -/
theorem protoalgorithm_augment_eq (A : KAutomaton K α Q) :
    protoalgorithm (augment A) (augInitialPartition Q) = liftEquivToAug (coarsestCongruence A) := by
  obtain ⟨_, hrun, hterm⟩ := protoalgorithm_spec (augment A) (augInitialPartition Q)
  exact cor4_3_augmented hrun hterm

end AugmentedCoarsest

end PNP.LombardyS22
