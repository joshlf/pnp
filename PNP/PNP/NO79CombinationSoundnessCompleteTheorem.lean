/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NO79DisjointTheoryAndPurifyCore
import PNP.NO79StablyInfiniteAmalgamCore
import Mathlib.Data.Finset.Card

/-!
# Nelson–Oppen (1979): Combination Soundness, Completeness, Convex Propagation, & Sharpness

This module establishes the three main combination and sharpness theorems of the Nelson–Oppen
framework following Greg Nelson and Derek C. Oppen, *"Simplification by Cooperating Decision
Procedures"*, *ACM Transactions on Programming Languages and Systems* **1**(2):245–257 (October
1979), `doi:10.1145/357073.357079`, Derek C. Oppen, *"Complexity, Convexity and Combinations of
Theories"*, *Theoretical Computer Science* **12**(3):291–302 (1980), Cesare Tinelli and Mehdi T.
Harandi (FroCoS 1996), and Aaron R. Bradley and Zohar Manna (*The Calculus of Computation*, 2007).

## Contents

1. **Flagship Theorem 2 — Non-Deterministic Nelson–Oppen Soundness & Completeness:**
   - `nelson_oppen_nondet_iff`: for signature-disjoint stably infinite theories `T₁`, `T₂` and
     pure conjunctions `Φ₁`, `Φ₂` with `sharedVars Φ₁ Φ₂ ⊆ V`,
     `Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂)` iff there exists an arrangement
     `A : Arrangement V` with `Sat T₁ (Φ₁ ++ A.toConj S₁)` and `Sat T₂ (Φ₂ ++ A.toConj S₂)`.
   - `nelson_oppen_purified_iff`: combines purification (`purify`) with `nelson_oppen_nondet_iff`
     for arbitrary mixed `(S₁ ⊕ S₂)`-conjunctions `Φ`.
   - `nelsonOppenDecide` and `nelsonOppenDecide_iff`: total, terminating, sound, and complete
     combined decision procedure obtained from computable `T₁`- and `T₂`-satisfiability deciders
     by searching over `allArrangements (sharedVars Φ₁ Φ₂)`.
2. **Flagship Theorem 3 — Deterministic Convex Equality-Propagation Procedure:**
   - Theory entailment `EntailsEq`, disjunctive equality entailment `EntailsEqDisj`, and
     **Convexity (`Convex T`)**: every `T`-satisfiable conjunction entailing a finite disjunction
     of variable equalities entails at least one disjunct individually.
   - `convex_sat_arrangement_of_entailed`: under `Convex T`, any `T`-satisfiable `Φ` is
     consistent with the arrangement equating precisely the pairs `EntailsEq T Φ x y`.
   - `transClosure`, `numClasses`, and `numClasses_lt_of_strict_merge`: proves that every strict
     equality merge on `V` strictly decreases the number of equivalence classes in `V`.
   - `convexPropLoop`, `convexPropPureDecide`, `convexPropDecide`, and `convexPropDecide_iff`:
     deterministic equality propagation without arrangement guessing terminates in at most
     `|V|` rounds and is exact (sound and complete) whenever both `T₁` and `T₂` are stably
     infinite and convex.
3. **Flagship Theorem 4 — Two Sharpness Counterexamples & Concrete `rfl` Witnesses:**
   - **(a) Non-Stably-Infinite Failure (`non_stably_infinite_combination_failure`):**
     `T_atMost2` (models of size `≤ 2`, not stably infinite) and `T_atLeast3` (models of size
     `≥ 3`, stably infinite) over `Sig.empty` both satisfy `Φ₁ ∧ A` and `Φ₂ ∧ A` for the shared
     arrangement on `{0, 1}`, yet `T_atMost2.union T_atLeast3` is unsatisfiable.
   - **(b) Non-Convexity Failure of Deterministic Propagation (`non_convex_propagation_failure`):**
     The stably infinite non-convex theory `T_in12` (`c₁ = 1, c₂ = 2, P(x) ↔ x = 1 ∨ x = 2`)
     combined with stably infinite unary EUF `T_euf` yields a `(T_in12 ∪ T_euf)`-unsatisfiable
     conjunction where neither theory individually entails any non-trivial shared variable
     equality — causing deterministic propagation to report a false positive while
     non-deterministic Nelson–Oppen detects unsatisfiability.
   - **(c) Concrete `rfl` Combination Witnesses (`nelson_oppen_concrete_decide_witnesses`):**
     Computable congruence-closure and finite-domain deciders checked by `rfl` on multi-step
     propagation UNSAT, combined SAT, mixed nested-term purification UNSAT, and the non-convex
     divergence witness.

## Prior Art

The combination method was introduced by Nelson and Oppen (1979, `doi:10.1145/357073.357079`),
with convexity formalized by Oppen (1980) and the non-deterministic arrangement characterization
proven by Tinelli and Harandi (1996) and Manna and Zarba (2003). Prior mechanized
formalizations of Nelson–Oppen combination and convexity exist in Coq, Isabelle/HOL, and Lean.
-/

namespace PNP.NO79CombinationSoundnessCompleteTheorem

open PNP.NO79DisjointTheoryAndPurifyCore
open PNP.NO79StablyInfiniteAmalgamCore

/-! ## 1. Flagship Theorem 2 — Non-Deterministic Nelson–Oppen Soundness & Completeness -/

/-- **Flagship Theorem 2a — Non-Deterministic Nelson–Oppen Characterization
(`nelson_oppen_nondet_iff`):**
For signature-disjoint stably infinite theories `T₁ : Theory S₁` and `T₂ : Theory S₂`, pure
conjunctions `Φ₁ : QFConj S₁` and `Φ₂ : QFConj S₂`, and any finite variable set `V` containing
`sharedVars Φ₁ Φ₂`, `Φ₁ ∧ Φ₂` is `(T₁ ∪ T₂)`-satisfiable if and only if there exists an
arrangement `A : Arrangement V` such that `Φ₁ ∧ A` is `T₁`-satisfiable and `Φ₂ ∧ A` is
`T₂`-satisfiable. -/
theorem nelson_oppen_nondet_iff {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (hshared : sharedVars Φ₁ Φ₂ ⊆ V) :
    Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂) ↔
    ∃ A : Arrangement V, Sat T₁ (Φ₁ ++ A.toConj S₁) ∧ Sat T₂ (Φ₂ ++ A.toConj S₂) := by
  constructor
  · rintro ⟨D, M, ρ, hM, heval⟩
    rw [evalConj_append, evalConj_liftLeftConj, evalConj_liftRightConj] at heval
    refine ⟨arrangementOfVal V ρ, ?_, ?_⟩
    · refine ⟨D, M.reductLeft, ρ, hM.1, ?_⟩
      rw [evalConj_append]
      exact ⟨heval.1, evalConj_arrangementOfVal M.reductLeft ρ⟩
    · refine ⟨D, M.reductRight, ρ, hM.2, ?_⟩
      rw [evalConj_append]
      exact ⟨heval.2, evalConj_arrangementOfVal M.reductRight ρ⟩
  · rintro ⟨A, hsat₁, hsat₂⟩
    exact stably_infinite_amalgamation_sat hSI₁ hSI₂ Φ₁ Φ₂ V hshared A hsat₁ hsat₂

/-- **Flagship Theorem 2b — Purified Mixed-Formula Combination (`nelson_oppen_purified_iff`):**
For any mixed `(S₁ ⊕ S₂)`-conjunction `Φ`, `Φ` is `(T₁ ∪ T₂)`-satisfiable if and only if its
purified components `(Φ₁, Φ₂) := purify Φ` possess a shared-variable arrangement
`A : Arrangement (sharedVars Φ₁ Φ₂)` jointly satisfiable in `T₁` and `T₂`. -/
theorem nelson_oppen_purified_iff {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (Φ : QFConj (S₁.union S₂)) :
    Sat (T₁.union T₂) Φ ↔
    ∃ A : Arrangement (sharedVars (purify Φ).1 (purify Φ).2),
      Sat T₁ ((purify Φ).1 ++ A.toConj S₁) ∧ Sat T₂ ((purify Φ).2 ++ A.toConj S₂) := by
  rw [purify_equisat T₁ T₂ Φ]
  exact nelson_oppen_nondet_iff hSI₁ hSI₂ (purify Φ).1 (purify Φ).2 _ (Finset.Subset.refl _)

/-- Computable non-deterministic Nelson–Oppen combination procedure on already-pure conjunctions
`Φ₁`, `Φ₂` over shared variable superset `V`. -/
def nelsonOppenPureDecide {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var) : Bool :=
  (allArrangements V).any fun A =>
    dec₁ (Φ₁ ++ A.toConj S₁) && dec₂ (Φ₂ ++ A.toConj S₂)

/-- Computable non-deterministic Nelson–Oppen combined decision procedure for arbitrary mixed
`(S₁ ⊕ S₂)`-conjunctions `Φ`: purifies `Φ` into `(Φ₁, Φ₂)` and searches over `allArrangements`
of `sharedVars Φ₁ Φ₂`. -/
def nelsonOppenDecide {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ : QFConj (S₁.union S₂)) : Bool :=
  let p := purify Φ
  nelsonOppenPureDecide dec₁ dec₂ p.1 p.2 (sharedVars p.1 p.2)

/-- Soundness and completeness of `nelsonOppenPureDecide` for pure conjunctions. -/
theorem nelsonOppenPureDecide_iff {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (hshared : sharedVars Φ₁ Φ₂ ⊆ V) :
    nelsonOppenPureDecide dec₁ dec₂ Φ₁ Φ₂ V = true ↔
    Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂) := by
  rw [nelson_oppen_nondet_iff hSI₁ hSI₂ Φ₁ Φ₂ V hshared]
  simp only [nelsonOppenPureDecide, List.any_eq_true, Bool.and_eq_true, hdec₁, hdec₂]
  constructor
  · rintro ⟨A, _, h1, h2⟩
    exact ⟨A, h1, h2⟩
  · rintro ⟨A, h1, h2⟩
    obtain ⟨A', hmem, hagree⟩ := allArrangements_complete A
    refine ⟨A', hmem, ?_, ?_⟩
    · rwa [Arrangement.toConj_congr S₁ A' A hagree]
    · rwa [Arrangement.toConj_congr S₂ A' A hagree]

/-- **Flagship Theorem 2c — Combined Decision Procedure Soundness, Completeness, & Termination
(`nelsonOppenDecide_iff`):**
Given sound and complete quantifier-free satisfiability deciders `dec₁` for `T₁` and `dec₂` for
`T₂` with both theories stably infinite, `nelsonOppenDecide dec₁ dec₂` is a total, terminating,
sound, and complete decision procedure for `Sat (T₁.union T₂)`. -/
theorem nelsonOppenDecide_iff {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ : QFConj (S₁.union S₂)) :
    nelsonOppenDecide dec₁ dec₂ Φ = true ↔ Sat (T₁.union T₂) Φ := by
  rw [purify_equisat T₁ T₂ Φ]
  exact nelsonOppenPureDecide_iff hSI₁ hSI₂ dec₁ dec₂ hdec₁ hdec₂
    (purify Φ).1 (purify Φ).2 _ (Finset.Subset.refl _)

/-! ## 2. Flagship Theorem 3 — Deterministic Convex Equality-Propagation Procedure -/

/-- Semantic variable-equality entailment `Φ ⊨_T (x = y)`. -/
def EntailsEq {S : Sig} (T : Theory S) (Φ : QFConj S) (x y : Var) : Prop :=
  ∀ (D : Type) (M : Interp S D) (ρ : Var → D), T.models D M → evalConj M ρ Φ → ρ x = ρ y

/-- Semantic disjunctive variable-equality entailment `Φ ⊨_T ⋁_{(x,y) ∈ pairs} (x = y)`. -/
def EntailsEqDisj {S : Sig} (T : Theory S) (Φ : QFConj S) (pairs : List (Var × Var)) : Prop :=
  ∀ (D : Type) (M : Interp S D) (ρ : Var → D),
    T.models D M → evalConj M ρ Φ → ∃ p ∈ pairs, ρ p.1 = ρ p.2

/-- Variable-equality entailment is equivalent to unsatisfiability of `Φ ∧ (x ≠ y)`. -/
theorem entailsEq_iff_not_sat_neq {S : Sig} (T : Theory S) (Φ : QFConj S) (x y : Var) :
    EntailsEq T Φ x y ↔ ¬ Sat T (Φ ++ [.neq (.var x) (.var y)]) := by
  constructor
  · intro hent ⟨D, M, ρ, hM, heval⟩
    rw [evalConj_append] at heval
    have hneq : ρ x ≠ ρ y := heval.2 _ List.mem_cons_self
    exact hneq (hent D M ρ hM heval.1)
  · intro hnsat D M ρ hM heval
    by_contra hne
    apply hnsat
    refine ⟨D, M, ρ, hM, ?_⟩
    rw [evalConj_append]
    refine ⟨heval, fun l hl => ?_⟩
    rw [List.mem_singleton.mp hl]
    exact hne

/-- Disjunctive equality entailment is equivalent to unsatisfiability of `Φ` extended with all
corresponding disequalities. -/
theorem entailsEqDisj_iff_not_sat_neqs {S : Sig} (T : Theory S) (Φ : QFConj S)
    (pairs : List (Var × Var)) :
    EntailsEqDisj T Φ pairs ↔
    ¬ Sat T (Φ ++ pairs.map fun p => QFLit.neq (.var p.1) (.var p.2)) := by
  constructor
  · intro hent ⟨D, M, ρ, hM, heval⟩
    rw [evalConj_append] at heval
    obtain ⟨p, hp, hpeq⟩ := hent D M ρ hM heval.1
    have hneq : ρ p.1 ≠ ρ p.2 :=
      heval.2 (.neq (.var p.1) (.var p.2)) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact hneq hpeq
  · intro hnsat D M ρ hM heval
    by_contra hnone
    apply hnsat
    refine ⟨D, M, ρ, hM, ?_⟩
    rw [evalConj_append]
    refine ⟨heval, fun l hl => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    simp only [evalLit, evalTerm]
    intro heq
    exact hnone ⟨p, hp, heq⟩

/-- **Convex Theory (`Convex T`, Oppen 1980):**
A theory `T` is *convex* if whenever a `T`-satisfiable quantifier-free conjunction `Φ` entails
a finite disjunction of variable equalities `⋁_{(x,y) ∈ pairs} (x = y)`, `Φ` already entails at
least one individual equality `x = y` from `pairs`. -/
def Convex {S : Sig} (T : Theory S) : Prop :=
  ∀ (Φ : QFConj S) (pairs : List (Var × Var)),
    Sat T Φ → EntailsEqDisj T Φ pairs → ∃ p ∈ pairs, EntailsEq T Φ p.1 p.2

/-- Key semantic lemma for convex theories: if `T` is convex, `Φ` is `T`-satisfiable, and `A` is
an arrangement on `V` whose equivalence relation coincides with `EntailsEq T Φ` on `V`, then
`Φ ∧ A` is `T`-satisfiable. -/
theorem convex_sat_arrangement_of_entailed {S : Sig} {T : Theory S} (hConv : Convex T)
    {Φ : QFConj S} (hsat : Sat T Φ) {V : Finset Var} (A : Arrangement V)
    (hagree : ∀ x ∈ V, ∀ y ∈ V, A.rel x y = true ↔ EntailsEq T Φ x y) :
    Sat T (Φ ++ A.toConj S) := by
  let diseqPairs : List (Var × Var) :=
    (sortedVars V).flatMap fun x =>
      (sortedVars V).filterMap fun y =>
        if A.rel x y then none else some (x, y)
  have hsat_diseqs : Sat T (Φ ++ diseqPairs.map fun p => QFLit.neq (.var p.1) (.var p.2)) := by
    by_contra hnsat
    have hdisj : EntailsEqDisj T Φ diseqPairs :=
      (entailsEqDisj_iff_not_sat_neqs T Φ diseqPairs).mpr hnsat
    obtain ⟨⟨x, y⟩, hmem, hent⟩ := hConv Φ diseqPairs hsat hdisj
    simp only [diseqPairs, List.mem_flatMap, List.mem_filterMap] at hmem
    obtain ⟨a, ha, b, hb, hcond⟩ := hmem
    cases hrel : A.rel a b with
    | true =>
      simp [hrel] at hcond
    | false =>
      simp only [hrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      have htrue : A.rel a b = true :=
        (hagree a (mem_sortedVars.mp ha) b (mem_sortedVars.mp hb)).mpr hent
      rw [hrel] at htrue
      cases htrue
  obtain ⟨D, M, ρ, hM, heval⟩ := hsat_diseqs
  rw [evalConj_append] at heval
  refine ⟨D, M, ρ, hM, ?_⟩
  rw [evalConj_append]
  refine ⟨heval.1, ?_⟩
  rw [evalConj_arrangement_iff]
  intro x hx y hy
  constructor
  · intro hrel
    exact (hagree x hx y hy).mp hrel D M ρ hM heval.1
  · intro hxy
    by_contra hfalse
    have hrel_f : A.rel x y = false := Bool.eq_false_iff.mpr hfalse
    have hpair_mem : (x, y) ∈ diseqPairs := by
      simp only [diseqPairs, List.mem_flatMap, List.mem_filterMap]
      refine ⟨x, mem_sortedVars.mpr hx, y, mem_sortedVars.mpr hy, ?_⟩
      simp [hrel_f]
    have hneq : ρ x ≠ ρ y :=
      heval.2 (.neq (.var x) (.var y)) (List.mem_map.mpr ⟨(x, y), hpair_mem, rfl⟩)
    exact hneq hxy

/-- Encode only the positive equalities (`R x y = true`) of a Boolean relation `R` over `V`. -/
def eqsOfRel (S : Sig) (V : Finset Var) (R : Var → Var → Bool) : QFConj S :=
  (sortedVars V).flatMap fun x =>
    (sortedVars V).filterMap fun y =>
      if R x y then some (QFLit.eq (.var x) (.var y)) else none

/-- Characterization of `evalConj` on `eqsOfRel`: holds iff `ρ` satisfies every equality
`R x y = true` on `V`. -/
theorem evalConj_eqsOfRel_iff {S : Sig} {V : Finset Var} {D : Type}
    (M : Interp S D) (ρ : Var → D) (R : Var → Var → Bool) :
    evalConj M ρ (eqsOfRel S V R) ↔
    ∀ x ∈ V, ∀ y ∈ V, R x y = true → ρ x = ρ y := by
  simp only [evalConj, eqsOfRel, List.mem_flatMap, List.mem_filterMap]
  constructor
  · intro hsat x hx y hy hrel
    have hl := hsat (.eq (.var x) (.var y))
      ⟨x, mem_sortedVars.mpr hx, y, mem_sortedVars.mpr hy, by simp [hrel]⟩
    exact hl
  · intro hagree l ⟨x, hx, y, hy, hcond⟩
    cases hrel : R x y with
    | false => simp [hrel] at hcond
    | true =>
      simp only [hrel, ↓reduceIte, Option.some.injEq] at hcond
      rw [← hcond]
      exact hagree x (mem_sortedVars.mp hx) y (mem_sortedVars.mp hy) hrel

/-- One Floyd–Warshall transitive-closure pivot step through intermediate variable `k`. -/
def fwStep (k : Var) (R : Var → Var → Bool) (x y : Var) : Bool :=
  R x y || (R x k && R k y)

/-- Iterated Floyd–Warshall transitive closure over a list of intermediate pivot variables. -/
def fwList : List Var → (Var → Var → Bool) → (Var → Var → Bool)
  | [], R => R
  | k :: ks, R => fwList ks (fwStep k R)

/-- Transitive closure of a Boolean relation `R` over `V` via Floyd–Warshall on `sortedVars V`. -/
def transClosure (V : Finset Var) (R : Var → Var → Bool) : Var → Var → Bool :=
  fwList (sortedVars V) R

/-- `fwStep` monotonically extends `R`. -/
theorem fwStep_of_rel (k : Var) (R : Var → Var → Bool) {x y : Var}
    (h : R x y = true) : fwStep k R x y = true := by
  simp [fwStep, h]

/-- `fwList` monotonically extends `R`. -/
theorem fwList_of_rel : ∀ (ks : List Var) (R : Var → Var → Bool) {x y : Var},
    R x y = true → fwList ks R x y = true
  | [], _, _, _, h => h
  | k :: ks, R, _, _, h => fwList_of_rel ks (fwStep k R) (fwStep_of_rel k R h)

/-- `transClosure` monotonically extends `R`. -/
theorem transClosure_of_rel (V : Finset Var) (R : Var → Var → Bool) {x y : Var}
    (h : R x y = true) : transClosure V R x y = true :=
  fwList_of_rel (sortedVars V) R h

/-- `fwStep` preserves symmetry on `V` when `k ∈ V`. -/
theorem fwStep_symm (V : Finset Var) {k : Var} (hk : k ∈ V) (R : Var → Var → Bool)
    (hsymm : ∀ x ∈ V, ∀ y ∈ V, R x y = R y x) :
    ∀ x ∈ V, ∀ y ∈ V, fwStep k R x y = fwStep k R y x := by
  intro x hx y hy
  simp only [fwStep]
  rw [hsymm x hx y hy, hsymm x hx k hk, hsymm k hk y hy, Bool.and_comm]

/-- `fwList` preserves symmetry on `V` when all pivots belong to `V`. -/
theorem fwList_symm (V : Finset Var) :
    ∀ (ks : List Var) (R : Var → Var → Bool),
      (∀ k ∈ ks, k ∈ V) →
      (∀ x ∈ V, ∀ y ∈ V, R x y = R y x) →
      ∀ x ∈ V, ∀ y ∈ V, fwList ks R x y = fwList ks R y x
  | [], _, _, hsymm => hsymm
  | k :: ks, R, hks, hsymm =>
    fwList_symm V ks (fwStep k R)
      (fun u hu => hks u (List.mem_cons_of_mem k hu))
      (fwStep_symm V (hks k List.mem_cons_self) R hsymm)

/-- `transClosure` preserves symmetry on `V`. -/
theorem transClosure_symm (V : Finset Var) (R : Var → Var → Bool)
    (hsymm : ∀ x ∈ V, ∀ y ∈ V, R x y = R y x) :
    ∀ x ∈ V, ∀ y ∈ V, transClosure V R x y = transClosure V R y x :=
  fwList_symm V (sortedVars V) R (fun _ hk => mem_sortedVars.mp hk) hsymm

/-- `fwStep` preserves valuation-equality soundness on `V` when `k ∈ V`. -/
theorem fwStep_sound {D : Type} (V : Finset Var) (ρ : Var → D) {k : Var} (hk : k ∈ V)
    (R : Var → Var → Bool) (hsound : ∀ x ∈ V, ∀ y ∈ V, R x y = true → ρ x = ρ y) :
    ∀ x ∈ V, ∀ y ∈ V, fwStep k R x y = true → ρ x = ρ y := by
  intro x hx y hy hstep
  simp only [fwStep, Bool.or_eq_true, Bool.and_eq_true] at hstep
  rcases hstep with hxy | ⟨hxk, hky⟩
  · exact hsound x hx y hy hxy
  · exact (hsound x hx k hk hxk).trans (hsound k hk y hy hky)

/-- `fwList` preserves valuation-equality soundness on `V`. -/
theorem fwList_sound {D : Type} (V : Finset Var) (ρ : Var → D) :
    ∀ (ks : List Var) (R : Var → Var → Bool),
      (∀ k ∈ ks, k ∈ V) →
      (∀ x ∈ V, ∀ y ∈ V, R x y = true → ρ x = ρ y) →
      ∀ x ∈ V, ∀ y ∈ V, fwList ks R x y = true → ρ x = ρ y
  | [], _, _, hsound => hsound
  | k :: ks, R, hks, hsound =>
    fwList_sound V ρ ks (fwStep k R)
      (fun u hu => hks u (List.mem_cons_of_mem k hu))
      (fwStep_sound V ρ (hks k List.mem_cons_self) R hsound)

/-- `transClosure` preserves valuation-equality soundness on `V`. -/
theorem transClosure_sound {D : Type} (V : Finset Var) (ρ : Var → D) (R : Var → Var → Bool)
    (hsound : ∀ x ∈ V, ∀ y ∈ V, R x y = true → ρ x = ρ y) :
    ∀ x ∈ V, ∀ y ∈ V, transClosure V R x y = true → ρ x = ρ y :=
  fwList_sound V ρ (sortedVars V) R (fun _ hk => mem_sortedVars.mp hk) hsound

/-- Core Floyd–Warshall invariant: if `R` is already transitive across all pivots in `done`,
then `fwStep k R` is transitive across all pivots in `k :: done`. -/
theorem fwStep_trans_invariant (k : Var) (done : List Var) (R : Var → Var → Bool)
    (htrans : ∀ z ∈ done, ∀ x y, R x z = true → R z y = true → R x y = true) :
    ∀ z ∈ k :: done, ∀ x y,
      fwStep k R x z = true → fwStep k R z y = true → fwStep k R x y = true := by
  intro z hz x y hxz hzy
  simp only [fwStep, Bool.or_eq_true, Bool.and_eq_true] at hxz hzy ⊢
  rcases List.mem_cons.mp hz with rfl | hz'
  · have hxk : R x z = true := by rcases hxz with h | ⟨h, _⟩ <;> exact h
    have hky : R z y = true := by rcases hzy with h | ⟨_, h⟩ <;> exact h
    exact Or.inr ⟨hxk, hky⟩
  · rcases hxz with hxz' | ⟨hxk, hkz⟩ <;> rcases hzy with hzy' | ⟨hzk, hky⟩
    · exact Or.inl (htrans z hz' x y hxz' hzy')
    · exact Or.inr ⟨htrans z hz' x k hxz' hzk, hky⟩
    · exact Or.inr ⟨hxk, htrans z hz' k y hkz hzy'⟩
    · exact Or.inr ⟨hxk, hky⟩

/-- Iterated Floyd–Warshall invariant: after pivoting through `ks`, `fwList ks R` is transitive
across all pivots in `ks ++ done`. -/
theorem fwList_trans_invariant :
    ∀ (ks done : List Var) (R : Var → Var → Bool),
      (∀ z ∈ done, ∀ x y, R x z = true → R z y = true → R x y = true) →
      ∀ z ∈ ks ++ done, ∀ x y,
        fwList ks R x z = true → fwList ks R z y = true → fwList ks R x y = true
  | [], done, R, htrans => htrans
  | k :: ks, done, R, htrans => by
    intro z hz x y hxz hzy
    have hstep := fwStep_trans_invariant k done R htrans
    have hrec := fwList_trans_invariant ks (k :: done) (fwStep k R) hstep
    have hz' : z ∈ ks ++ (k :: done) := by
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    exact hrec z hz' x y hxz hzy

/-- `transClosure V R` is transitive across all variables in `V`. -/
theorem transClosure_trans (V : Finset Var) (R : Var → Var → Bool) :
    ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      transClosure V R x y = true → transClosure V R y z = true →
      transClosure V R x z = true := by
  intro x _ y hy z _ hxy hyz
  have h := fwList_trans_invariant (sortedVars V) [] R (fun _ hmem => by cases hmem)
  rw [List.append_nil] at h
  exact h y (mem_sortedVars.mpr hy) x z hxy hyz

/-- Equivalence class of `x` inside `V` under relation `R`. -/
def eqClass (V : Finset Var) (R : Var → Var → Bool) (x : Var) : Finset Var :=
  V.filter (fun y => R x y)

/-- Number of distinct equivalence classes of `V` under `R`. -/
def numClasses (V : Finset Var) (R : Var → Var → Bool) : ℕ :=
  (V.image (eqClass V R)).card

/-- `numClasses V R` is always at most `V.card`. -/
theorem numClasses_le_card (V : Finset Var) (R : Var → Var → Bool) :
    numClasses V R ≤ V.card :=
  Finset.card_image_le

/-- If `V` is nonempty, `numClasses V R ≥ 1`. -/
theorem numClasses_pos_of_mem {V : Finset Var} {R : Var → Var → Bool} {a : Var} (ha : a ∈ V) :
    1 ≤ numClasses V R := by
  have hmem : eqClass V R a ∈ V.image (eqClass V R) := Finset.mem_image_of_mem _ ha
  exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- Strict merge decreases equivalence-class count: if `R₁` and `R₂` are equivalence relations
on `V` with `R₁ ⊆ R₂` on `V × V` and some pair `a, b ∈ V` merged in `R₂` (`R₂ a b = true`)
but separated in `R₁` (`R₁ a b = false`), then `numClasses V R₂ < numClasses V R₁`. -/
theorem numClasses_lt_of_strict_merge (V : Finset Var) (R₁ R₂ : Var → Var → Bool)
    (hrefl₁ : ∀ x ∈ V, R₁ x x = true)
    (_hsymm₁ : ∀ x ∈ V, ∀ y ∈ V, R₁ x y = R₁ y x)
    (_htrans₁ : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, R₁ x y = true → R₁ y z = true → R₁ x z = true)
    (hsymm₂ : ∀ x ∈ V, ∀ y ∈ V, R₂ x y = R₂ y x)
    (htrans₂ : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, R₂ x y = true → R₂ y z = true → R₂ x z = true)
    (hsub : ∀ x ∈ V, ∀ y ∈ V, R₁ x y = true → R₂ x y = true)
    {a b : Var} (ha : a ∈ V) (hb : b ∈ V)
    (hnew : R₂ a b = true) (hold : R₁ a b = false) :
    numClasses V R₂ < numClasses V R₁ := by
  classical
  -- Map each `R₁`-class `C` to the `R₂`-class of any representative in `C`
  let liftClass (C : Finset Var) : Finset Var :=
    if h : C.Nonempty then eqClass V R₂ (Classical.choose h) else ∅
  have hlift_eq : ∀ x ∈ V, liftClass (eqClass V R₁ x) = eqClass V R₂ x := by
    intro x hx
    have hne : (eqClass V R₁ x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hrefl₁ x hx⟩⟩
    simp only [liftClass, hne, ↓reduceDIte]
    set u := Classical.choose hne
    have hu_mem : u ∈ eqClass V R₁ x := Classical.choose_spec hne
    have huV : u ∈ V := (Finset.mem_filter.mp hu_mem).1
    have hxu₁ : R₁ x u = true := (Finset.mem_filter.mp hu_mem).2
    have hxu₂ : R₂ x u = true := hsub x hx u huV hxu₁
    have hux₂ : R₂ u x = true := by rw [hsymm₂ u huV x hx]; exact hxu₂
    ext y
    simp only [eqClass, Finset.mem_filter]
    constructor
    · rintro ⟨hyV, huy⟩
      exact ⟨hyV, htrans₂ x hx u huV y hyV hxu₂ huy⟩
    · rintro ⟨hyV, hxy⟩
      exact ⟨hyV, htrans₂ u huV x hx y hyV hux₂ hxy⟩
  have hsurj : V.image (eqClass V R₂) ⊆ (V.image (eqClass V R₁)).image liftClass := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_image.mpr ⟨eqClass V R₁ x, Finset.mem_image_of_mem _ hx, hlift_eq x hx⟩
  have hca_ne_cb : eqClass V R₁ a ≠ eqClass V R₁ b := by
    intro heq
    have hb_in : b ∈ eqClass V R₁ b := Finset.mem_filter.mpr ⟨hb, hrefl₁ b hb⟩
    rw [← heq] at hb_in
    have hab : R₁ a b = true := (Finset.mem_filter.mp hb_in).2
    rw [hold] at hab
    cases hab
  have hlift_ab : liftClass (eqClass V R₁ a) = liftClass (eqClass V R₁ b) := by
    rw [hlift_eq a ha, hlift_eq b hb]
    ext y
    simp only [eqClass, Finset.mem_filter]
    have hba : R₂ b a = true := by rw [hsymm₂ b hb a ha]; exact hnew
    constructor
    · rintro ⟨hyV, hay⟩
      exact ⟨hyV, htrans₂ b hb a ha y hyV hba hay⟩
    · rintro ⟨hyV, hby⟩
      exact ⟨hyV, htrans₂ a ha b hb y hyV hnew hby⟩
  -- Since `liftClass` sends two distinct elements of `S₁` to the same image,
  -- `S₁.image liftClass` equals `(S₁.erase (eqClass V R₁ b)).image liftClass`.
  let S₁ := V.image (eqClass V R₁)
  have hcb_mem : eqClass V R₁ b ∈ S₁ := Finset.mem_image_of_mem _ hb
  have hca_erase : eqClass V R₁ a ∈ S₁.erase (eqClass V R₁ b) :=
    Finset.mem_erase.mpr ⟨hca_ne_cb, Finset.mem_image_of_mem _ ha⟩
  have himg_eq : S₁.image liftClass ⊆ (S₁.erase (eqClass V R₁ b)).image liftClass := by
    intro y hy
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
    by_cases hCb : C = eqClass V R₁ b
    · rw [hCb, ← hlift_ab]
      exact Finset.mem_image_of_mem liftClass hca_erase
    · exact Finset.mem_image_of_mem liftClass (Finset.mem_erase.mpr ⟨hCb, hC⟩)
  have hle1 : numClasses V R₂ ≤ ((S₁.erase (eqClass V R₁ b)).image liftClass).card :=
    Finset.card_le_card (hsurj.trans himg_eq)
  have hle2 : ((S₁.erase (eqClass V R₁ b)).image liftClass).card ≤
      (S₁.erase (eqClass V R₁ b)).card := Finset.card_image_le
  have hlt3 : (S₁.erase (eqClass V R₁ b)).card < S₁.card := Finset.card_erase_lt_of_mem hcb_mem
  exact Nat.lt_of_le_of_lt (Nat.le_trans hle1 hle2) hlt3

/-- One propagation step computing all variable equalities on `V` entailed by either
`Φ₁ ++ eqsOfRel S₁ V R` or `Φ₂ ++ eqsOfRel S₂ V R`, followed by Floyd–Warshall transitive
closure on `V`. -/
def convexPropStep {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (R : Var → Var → Bool) : Var → Var → Bool :=
  let eqs₁ := eqsOfRel S₁ V R
  let eqs₂ := eqsOfRel S₂ V R
  let raw : Var → Var → Bool := fun x y =>
    !(dec₁ (Φ₁ ++ eqs₁ ++ [.neq (.var x) (.var y)])) ||
    !(dec₂ (Φ₂ ++ eqs₂ ++ [.neq (.var x) (.var y)]))
  transClosure V raw

/-- Boolean fixed-point check on `V × V` between two relations `R` and `R'`. -/
def relEqOn (V : Finset Var) (R R' : Var → Var → Bool) : Bool :=
  (sortedVars V).all fun x => (sortedVars V).all fun y => R x y == R' x y

/-- Characterization of `relEqOn`. -/
theorem relEqOn_eq_true_iff (V : Finset Var) (R R' : Var → Var → Bool) :
    relEqOn V R R' = true ↔ ∀ x ∈ V, ∀ y ∈ V, R x y = R' x y := by
  simp only [relEqOn, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h x hx y hy
    exact h x (mem_sortedVars.mpr hx) y (mem_sortedVars.mpr hy)
  · intro h x hx y hy
    exact h x (mem_sortedVars.mp hx) y (mem_sortedVars.mp hy)

/-- Deterministic convex equality-propagation loop with round budget `fuel`:
at each round checks joint satisfiability of `Φ₁ ∧ R` and `Φ₂ ∧ R`; if satisfiable, computes
`R' := convexPropStep ... R`, returning `true` immediately upon fixed point (`R' = R` on `V`)
and otherwise recursing with `fuel - 1`. -/
def convexPropLoop {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var) :
    ℕ → (Var → Var → Bool) → Bool
  | 0, R =>
    dec₁ (Φ₁ ++ eqsOfRel S₁ V R) && dec₂ (Φ₂ ++ eqsOfRel S₂ V R)
  | fuel + 1, R =>
    if dec₁ (Φ₁ ++ eqsOfRel S₁ V R) && dec₂ (Φ₂ ++ eqsOfRel S₂ V R) then
      let R' := convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R
      if relEqOn V R R' then true else convexPropLoop dec₁ dec₂ Φ₁ Φ₂ V fuel R'
    else
      false

/-- Deterministic convex equality-propagation decision procedure for pure conjunctions `Φ₁`, `Φ₂`
over shared variable superset `V`, running for at most `|V|` propagation rounds. -/
def convexPropPureDecide {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var) : Bool :=
  convexPropLoop dec₁ dec₂ Φ₁ Φ₂ V V.card (fun x y => decide (x = y))

/-- Deterministic convex Nelson–Oppen combined decision procedure for arbitrary mixed
`(S₁ ⊕ S₂)`-conjunctions `Φ`: purifies `Φ` into `(Φ₁, Φ₂)` and runs deterministic equality
propagation for at most `|sharedVars Φ₁ Φ₂|` rounds (no arrangement guessing). -/
def convexPropDecide {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ : QFConj (S₁.union S₂)) : Bool :=
  let p := purify Φ
  convexPropPureDecide dec₁ dec₂ p.1 p.2 (sharedVars p.1 p.2)

/-- Soundness of one `convexPropStep`: if every equality in `R` is entailed by `Φ₁ ∧ Φ₂` in
`T₁.union T₂`, then every equality in `convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R` is also entailed by
`Φ₁ ∧ Φ₂` in `T₁.union T₂`. -/
theorem convexPropStep_sound {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (R : Var → Var → Bool)
    (hR : ∀ (D : Type) (M : Interp (S₁.union S₂) D) (ρ : Var → D),
      (T₁.union T₂).models D M →
      evalConj M ρ (liftLeftConj Φ₁ ++ liftRightConj Φ₂) →
      ∀ x ∈ V, ∀ y ∈ V, R x y = true → ρ x = ρ y) :
    ∀ (D : Type) (M : Interp (S₁.union S₂) D) (ρ : Var → D),
      (T₁.union T₂).models D M →
      evalConj M ρ (liftLeftConj Φ₁ ++ liftRightConj Φ₂) →
      ∀ x ∈ V, ∀ y ∈ V, convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R x y = true → ρ x = ρ y := by
  intro D M ρ hM heval
  apply transClosure_sound V ρ
  intro x hx y hy hraw
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hraw
  have heval' := heval
  rw [evalConj_append, evalConj_liftLeftConj, evalConj_liftRightConj] at heval'
  have hRρ := hR D M ρ hM heval
  rcases hraw with h1 | h2
  · have hnsat : ¬ Sat T₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var x) (.var y)]) := by
      intro hsat
      have htrue := (hdec₁ _).mpr hsat
      rw [h1] at htrue; cases htrue
    have hent := (entailsEq_iff_not_sat_neq T₁ _ x y).mpr hnsat
    apply hent D M.reductLeft ρ hM.1
    rw [evalConj_append]
    exact ⟨heval'.1, (evalConj_eqsOfRel_iff M.reductLeft ρ R).mpr hRρ⟩
  · have hnsat : ¬ Sat T₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var x) (.var y)]) := by
      intro hsat
      have htrue := (hdec₂ _).mpr hsat
      rw [h2] at htrue; cases htrue
    have hent := (entailsEq_iff_not_sat_neq T₂ _ x y).mpr hnsat
    apply hent D M.reductRight ρ hM.2
    rw [evalConj_append]
    exact ⟨heval'.2, (evalConj_eqsOfRel_iff M.reductRight ρ R).mpr hRρ⟩

/-- Structural properties of `R' := convexPropStep ... R`: `R'` is reflexive, symmetric,
transitive on `V`, and extends `R` on `V × V` (and agrees with entailment at a fixed point). -/
theorem convexPropStep_properties {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (R : Var → Var → Bool) :
    let R' := convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R
    (∀ x ∈ V, R' x x = true) ∧
    (∀ x ∈ V, ∀ y ∈ V, R' x y = R' y x) ∧
    (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, R' x y = true → R' y z = true → R' x z = true) ∧
    (∀ x ∈ V, ∀ y ∈ V, R x y = true → R' x y = true) ∧
    (∀ x ∈ V, ∀ y ∈ V, EntailsEq T₁ (Φ₁ ++ eqsOfRel S₁ V R) x y → R' x y = true) ∧
    (∀ x ∈ V, ∀ y ∈ V, EntailsEq T₂ (Φ₂ ++ eqsOfRel S₂ V R) x y → R' x y = true) := by
  let raw : Var → Var → Bool := fun x y =>
    !(dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var x) (.var y)])) ||
    !(dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var x) (.var y)]))
  have hraw_of_ent₁ : ∀ x y, EntailsEq T₁ (Φ₁ ++ eqsOfRel S₁ V R) x y → raw x y = true := by
    intro x y hent
    have hnsat := (entailsEq_iff_not_sat_neq T₁ _ x y).mp hent
    have hfalse : dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var x) (.var y)]) = false :=
      Bool.eq_false_iff.mpr (fun h => hnsat ((hdec₁ _).mp h))
    show (!(dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var x) (.var y)])) ||
      !(dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var x) (.var y)]))) = true
    rw [hfalse]
    rfl
  have hraw_of_ent₂ : ∀ x y, EntailsEq T₂ (Φ₂ ++ eqsOfRel S₂ V R) x y → raw x y = true := by
    intro x y hent
    have hnsat := (entailsEq_iff_not_sat_neq T₂ _ x y).mp hent
    have hfalse : dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var x) (.var y)]) = false :=
      Bool.eq_false_iff.mpr (fun h => hnsat ((hdec₂ _).mp h))
    show (!(dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var x) (.var y)])) ||
      !(dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var x) (.var y)]))) = true
    rw [hfalse]
    simp
  have hraw_symm : ∀ x ∈ V, ∀ y ∈ V, raw x y = raw y x := by
    intro x _ y _
    have h1 : dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var x) (.var y)]) =
        dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var y) (.var x)]) := by
      apply Bool.eq_iff_iff.mpr
      rw [hdec₁, hdec₁]
      constructor <;> rintro ⟨D, M, ρ, hM, heval⟩ <;> refine ⟨D, M, ρ, hM, ?_⟩
      · rw [evalConj_append] at heval ⊢
        refine ⟨heval.1, fun l hl => ?_⟩
        rw [List.mem_singleton.mp hl]
        have hneq : ρ x ≠ ρ y := heval.2 _ List.mem_cons_self
        exact Ne.symm hneq
      · rw [evalConj_append] at heval ⊢
        refine ⟨heval.1, fun l hl => ?_⟩
        rw [List.mem_singleton.mp hl]
        have hneq : ρ y ≠ ρ x := heval.2 _ List.mem_cons_self
        exact Ne.symm hneq
    have h2 : dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var x) (.var y)]) =
        dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var y) (.var x)]) := by
      apply Bool.eq_iff_iff.mpr
      rw [hdec₂, hdec₂]
      constructor <;> rintro ⟨D, M, ρ, hM, heval⟩ <;> refine ⟨D, M, ρ, hM, ?_⟩
      · rw [evalConj_append] at heval ⊢
        refine ⟨heval.1, fun l hl => ?_⟩
        rw [List.mem_singleton.mp hl]
        have hneq : ρ x ≠ ρ y := heval.2 _ List.mem_cons_self
        exact Ne.symm hneq
      · rw [evalConj_append] at heval ⊢
        refine ⟨heval.1, fun l hl => ?_⟩
        rw [List.mem_singleton.mp hl]
        have hneq : ρ y ≠ ρ x := heval.2 _ List.mem_cons_self
        exact Ne.symm hneq
    show (!(dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var x) (.var y)])) ||
          !(dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var x) (.var y)]))) =
         (!(dec₁ (Φ₁ ++ eqsOfRel S₁ V R ++ [.neq (.var y) (.var x)])) ||
          !(dec₂ (Φ₂ ++ eqsOfRel S₂ V R ++ [.neq (.var y) (.var x)])))
    rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact transClosure_of_rel V raw (hraw_of_ent₁ x x (fun _ _ _ _ _ => rfl))
  · exact transClosure_symm V raw hraw_symm
  · exact transClosure_trans V raw
  · intro x hx y hy hxy
    apply transClosure_of_rel V raw
    apply hraw_of_ent₁
    intro D M ρ _ heval
    rw [evalConj_append] at heval
    exact (evalConj_eqsOfRel_iff M ρ R).mp heval.2 x hx y hy hxy
  · intro x _ y _ hent
    exact transClosure_of_rel V raw (hraw_of_ent₁ x y hent)
  · intro x _ y _ hent
    exact transClosure_of_rel V raw (hraw_of_ent₂ x y hent)

/-- Exactness (soundness and completeness) of `convexPropLoop` whenever `numClasses V R ≤ fuel + 1`
and `R` is an entailed equivalence relation on `V`. -/
theorem convexPropLoop_iff {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (hConv₁ : Convex T₁) (hConv₂ : Convex T₂)
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (hshared : sharedVars Φ₁ Φ₂ ⊆ V) :
    ∀ (fuel : ℕ) (R : Var → Var → Bool),
      (∀ x ∈ V, R x x = true) →
      (∀ x ∈ V, ∀ y ∈ V, R x y = R y x) →
      (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, R x y = true → R y z = true → R x z = true) →
      numClasses V R ≤ fuel + 1 →
      (∀ (D : Type) (M : Interp (S₁.union S₂) D) (ρ : Var → D),
        (T₁.union T₂).models D M →
        evalConj M ρ (liftLeftConj Φ₁ ++ liftRightConj Φ₂) →
        ∀ x ∈ V, ∀ y ∈ V, R x y = true → ρ x = ρ y) →
      (convexPropLoop dec₁ dec₂ Φ₁ Φ₂ V fuel R = true ↔
        Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂)) := by
  -- Helper proving completeness at any fixed point of `convexPropStep`
  have hfixed_complete : ∀ (R : Var → Var → Bool)
      (hrefl : ∀ x ∈ V, R x x = true)
      (hsymm : ∀ x ∈ V, ∀ y ∈ V, R x y = R y x)
      (htrans : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, R x y = true → R y z = true → R x z = true),
      Sat T₁ (Φ₁ ++ eqsOfRel S₁ V R) →
      Sat T₂ (Φ₂ ++ eqsOfRel S₂ V R) →
      (∀ x ∈ V, ∀ y ∈ V, R x y = convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R x y) →
      Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂) := by
    intro R hrefl hsymm htrans hsat₁ hsat₂ hfp
    have hprops := convexPropStep_properties dec₁ dec₂ hdec₁ hdec₂ Φ₁ Φ₂ V R
    let A : Arrangement V := ⟨R, hrefl, hsymm, htrans⟩
    have hagree₁ : ∀ x ∈ V, ∀ y ∈ V,
        A.rel x y = true ↔ EntailsEq T₁ (Φ₁ ++ eqsOfRel S₁ V R) x y := by
      intro x hx y hy
      constructor
      · intro hxy D M ρ _ heval
        rw [evalConj_append] at heval
        exact (evalConj_eqsOfRel_iff M ρ R).mp heval.2 x hx y hy hxy
      · intro hent
        have hstep := hprops.2.2.2.2.1 x hx y hy hent
        change R x y = true
        rw [hfp x hx y hy]
        exact hstep
    have hagree₂ : ∀ x ∈ V, ∀ y ∈ V,
        A.rel x y = true ↔ EntailsEq T₂ (Φ₂ ++ eqsOfRel S₂ V R) x y := by
      intro x hx y hy
      constructor
      · intro hxy D M ρ _ heval
        rw [evalConj_append] at heval
        exact (evalConj_eqsOfRel_iff M ρ R).mp heval.2 x hx y hy hxy
      · intro hent
        have hstep := hprops.2.2.2.2.2 x hx y hy hent
        change R x y = true
        rw [hfp x hx y hy]
        exact hstep
    have hA₁_ext := convex_sat_arrangement_of_entailed hConv₁ hsat₁ A hagree₁
    have hA₂_ext := convex_sat_arrangement_of_entailed hConv₂ hsat₂ A hagree₂
    have hA₁ : Sat T₁ (Φ₁ ++ A.toConj S₁) := by
      obtain ⟨D, M, ρ, hM, heval⟩ := hA₁_ext
      rw [evalConj_append, evalConj_append] at heval
      exact ⟨D, M, ρ, hM, (evalConj_append M ρ _ _).mpr ⟨heval.1.1, heval.2⟩⟩
    have hA₂ : Sat T₂ (Φ₂ ++ A.toConj S₂) := by
      obtain ⟨D, M, ρ, hM, heval⟩ := hA₂_ext
      rw [evalConj_append, evalConj_append] at heval
      exact ⟨D, M, ρ, hM, (evalConj_append M ρ _ _).mpr ⟨heval.1.1, heval.2⟩⟩
    exact stably_infinite_amalgamation_sat hSI₁ hSI₂ Φ₁ Φ₂ V hshared A hA₁ hA₂
  -- Helper proving necessity of `dec₁ && dec₂ = true` whenever `Φ₁ ∧ Φ₂` is satisfiable
  have hsat_nec : ∀ (R : Var → Var → Bool),
      (∀ (D : Type) (M : Interp (S₁.union S₂) D) (ρ : Var → D),
        (T₁.union T₂).models D M →
        evalConj M ρ (liftLeftConj Φ₁ ++ liftRightConj Φ₂) →
        ∀ x ∈ V, ∀ y ∈ V, R x y = true → ρ x = ρ y) →
      Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂) →
      (dec₁ (Φ₁ ++ eqsOfRel S₁ V R) && dec₂ (Φ₂ ++ eqsOfRel S₂ V R)) = true := by
    intro R hR ⟨D, M, ρ, hM, heval⟩
    have hRρ := hR D M ρ hM heval
    rw [evalConj_append, evalConj_liftLeftConj, evalConj_liftRightConj] at heval
    rw [Bool.and_eq_true, hdec₁, hdec₂]
    refine ⟨⟨D, M.reductLeft, ρ, hM.1, ?_⟩, ⟨D, M.reductRight, ρ, hM.2, ?_⟩⟩
    · rw [evalConj_append]
      exact ⟨heval.1, (evalConj_eqsOfRel_iff M.reductLeft ρ R).mpr hRρ⟩
    · rw [evalConj_append]
      exact ⟨heval.2, (evalConj_eqsOfRel_iff M.reductRight ρ R).mpr hRρ⟩
  intro fuel
  induction fuel with
  | zero =>
    intro R hrefl hsymm htrans hnum hR
    simp only [convexPropLoop]
    constructor
    · intro hboth
      rw [Bool.and_eq_true, hdec₁, hdec₂] at hboth
      have hprops := convexPropStep_properties dec₁ dec₂ hdec₁ hdec₂ Φ₁ Φ₂ V R
      -- Since `numClasses V R ≤ 1`, `R` is ALREADY a fixed point!
      have hfp : ∀ x ∈ V, ∀ y ∈ V, R x y = convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R x y := by
        intro x hx y hy
        cases hRx : R x y with
        | true => exact (hprops.2.2.2.1 x hx y hy hRx).symm
        | false =>
          cases hRx' : convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R x y with
          | false => rfl
          | true =>
            have hlt := numClasses_lt_of_strict_merge V R (convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R)
              hrefl hsymm htrans hprops.2.1 hprops.2.2.1 hprops.2.2.2.1 hx hy hRx' hRx
            have hpos := numClasses_pos_of_mem (R := convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R) hx
            omega
      exact hfixed_complete R hrefl hsymm htrans hboth.1 hboth.2 hfp
    · exact hsat_nec R hR
  | succ fuel ih =>
    intro R hrefl hsymm htrans hnum hR
    simp only [convexPropLoop]
    cases hboth : (dec₁ (Φ₁ ++ eqsOfRel S₁ V R) && dec₂ (Φ₂ ++ eqsOfRel S₂ V R)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro hsat
        have ht := hsat_nec R hR hsat
        rw [hboth] at ht
        cases ht
    | true =>
      simp only [↓reduceIte]
      set R' := convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R
      cases hfp : relEqOn V R R' with
      | true =>
        simp only [↓reduceIte, true_iff]
        rw [Bool.and_eq_true, hdec₁, hdec₂] at hboth
        exact hfixed_complete R hrefl hsymm htrans hboth.1 hboth.2
          ((relEqOn_eq_true_iff V R R').mp hfp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hprops := convexPropStep_properties dec₁ dec₂ hdec₁ hdec₂ Φ₁ Φ₂ V R
        have hR' : ∀ (D : Type) (M : Interp (S₁.union S₂) D) (ρ : Var → D),
            (T₁.union T₂).models D M →
            evalConj M ρ (liftLeftConj Φ₁ ++ liftRightConj Φ₂) →
            ∀ x ∈ V, ∀ y ∈ V, R' x y = true → ρ x = ρ y :=
          convexPropStep_sound dec₁ dec₂ hdec₁ hdec₂ Φ₁ Φ₂ V R hR
        have hstrict : numClasses V R' < numClasses V R := by
          have hnot : ¬ ∀ x ∈ V, ∀ y ∈ V, R x y = R' x y := by
            intro hall
            have ht := (relEqOn_eq_true_iff V R R').mpr hall
            rw [hfp] at ht; cases ht
          classical
          push Not at hnot
          obtain ⟨a, ha, b, hb, hne⟩ := hnot
          cases hRab : R a b with
          | true =>
            exact absurd (hprops.2.2.2.1 a ha b hb hRab).symm (by simpa [hRab] using hne)
          | false =>
            have hR'ab : R' a b = true := by
              cases h : R' a b
              · exact absurd (by rw [hRab, h]) hne
              · rfl
            exact numClasses_lt_of_strict_merge V R R'
              hrefl hsymm htrans hprops.2.1 hprops.2.2.1 hprops.2.2.2.1 ha hb hR'ab hRab
        exact ih R' hprops.1 hprops.2.1 hprops.2.2.1 (by omega) hR'

/-- **Flagship Theorem 3a — Deterministic Convex Equality Propagation on Pure Conjunctions
(`convexPropPureDecide_iff`):**
When `T₁` and `T₂` are both stably infinite and convex, deterministic equality propagation
without arrangement guessing terminates in at most `|V|` rounds and is exact (sound and
complete). -/
theorem convexPropPureDecide_iff {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (hConv₁ : Convex T₁) (hConv₂ : Convex T₂)
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (hshared : sharedVars Φ₁ Φ₂ ⊆ V) :
    convexPropPureDecide dec₁ dec₂ Φ₁ Φ₂ V = true ↔
    Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂) := by
  apply convexPropLoop_iff hSI₁ hSI₂ hConv₁ hConv₂ dec₁ dec₂ hdec₁ hdec₂ Φ₁ Φ₂ V hshared V.card
  · intro x _; simp
  · intro x _ y _; simp [eq_comm]
  · intro x _ y _ z _ hxy hyz
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  · exact Nat.le_trans (numClasses_le_card V _) (Nat.le_succ _)
  · intro _ _ ρ _ _ x _ y _ hxy
    rw [of_decide_eq_true hxy]

/-- **Flagship Theorem 3b — Deterministic Convex Equality Propagation for Mixed Formulas
(`convexPropDecide_iff`):**
For arbitrary mixed `(S₁ ⊕ S₂)`-conjunctions `Φ`, purifying and running deterministic equality
propagation for at most `|sharedVars Φ₁ Φ₂|` rounds is sound, complete, and terminating whenever
`T₁` and `T₂` are stably infinite and convex. -/
theorem convexPropDecide_iff {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (hConv₁ : Convex T₁) (hConv₂ : Convex T₂)
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ : QFConj (S₁.union S₂)) :
    convexPropDecide dec₁ dec₂ Φ = true ↔ Sat (T₁.union T₂) Φ := by
  rw [purify_equisat T₁ T₂ Φ]
  exact convexPropPureDecide_iff hSI₁ hSI₂ hConv₁ hConv₂ dec₁ dec₂ hdec₁ hdec₂
    (purify Φ).1 (purify Φ).2 _ (Finset.Subset.refl _)

/-! ## 3. Flagship Theorem 4 — Two Sharpness Counterexamples & Concrete `rfl` Witnesses -/

/-! ### 3a. Sharpness Counterexample 1: Failure Without Stable Infiniteness -/

/-- Theory over `Sig.empty` whose models have cardinality at most 2. -/
def T_atMost2 : Theory Sig.empty where
  models D _ := ∀ a b c : D, a = b ∨ a = c ∨ b = c
  iso_closed := by
    intro D₁ D₂ _ e h a b c
    rcases h (e.symm a) (e.symm b) (e.symm c) with hab | hac | hbc
    · exact Or.inl (e.symm.injective hab)
    · exact Or.inr (Or.inl (e.symm.injective hac))
    · exact Or.inr (Or.inr (e.symm.injective hbc))

/-- Theory over `Sig.empty` whose models have cardinality at least 3. -/
def T_atLeast3 : Theory Sig.empty where
  models D _ := ∃ a b c : D, a ≠ b ∧ a ≠ c ∧ b ≠ c
  iso_closed := by
    intro D₁ D₂ _ e ⟨a, b, c, hab, hac, hbc⟩
    exact ⟨e a, e b, e c,
      fun h => hab (e.injective h),
      fun h => hac (e.injective h),
      fun h => hbc (e.injective h)⟩

/-- Helper: any three elements of `Fin 2` include two equal elements. -/
theorem fin2_pigeonhole (a b c : Fin 2) : a = b ∨ a = c ∨ b = c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  by_cases hab : a.val = b.val
  · exact Or.inl (Fin.ext hab)
  · by_cases hac : a.val = c.val
    · exact Or.inr (Or.inl (Fin.ext hac))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

/-- `T_atMost2` is NOT stably infinite (no model can be in bijection with `ℕ`). -/
theorem T_atMost2_not_stablyInfinite : ¬ StablyInfinite T_atMost2 := by
  intro hSI
  have hsat : Sat T_atMost2 [] :=
    ⟨Fin 2, ⟨fun f _ => Empty.elim f, fun p _ => Empty.elim p⟩,
     fun _ => 0, fin2_pigeonhole, fun _ h => by cases h⟩
  obtain ⟨M, _, hM, _⟩ := (stablyInfinite_iff_nat_model T_atMost2).mp hSI [] hsat
  rcases hM 0 1 2 with h | h | h <;> cases h

/-- `T_atLeast3` IS stably infinite: any `T_atLeast3`-satisfiable conjunction over `Sig.empty`
has a model on `ℕ` (by injecting the finite variable image into `ℕ`). -/
theorem T_atLeast3_stablyInfinite : StablyInfinite T_atLeast3 := by
  rw [stablyInfinite_iff_nat_model]
  intro Φ ⟨D, M, ρ, ⟨a, _, _, _, _, _⟩, hsat⟩
  have hfree : Sat (Theory.free Sig.empty) Φ := ⟨D, M, ρ, ⟨a⟩, hsat⟩
  obtain ⟨M_nat, ρ_nat, _, hsat_nat⟩ :=
    (stablyInfinite_iff_nat_model (Theory.free Sig.empty)).mp
      (Theory.free_stablyInfinite Sig.empty) Φ hfree
  exact ⟨M_nat, ρ_nat, ⟨0, 1, 2, by decide, by decide, by decide⟩, hsat_nat⟩

/-- **Flagship Theorem 4a — Sharpness of Stable Infiniteness
(`non_stably_infinite_combination_failure`):**
`T_atMost2` (not stably infinite) and `T_atLeast3` (stably infinite) over disjoint empty
signatures both satisfy `Φ₁ ∧ A` and `Φ₂ ∧ A` on `V = {0, 1}` for `Φ₁ = Φ₂ = [x₀ ≠ x₁]` and the
distinctness arrangement `A : x₀ ≠ x₁`, yet `Φ₁ ∧ Φ₂` is `(T_atMost2 ∪ T_atLeast3)`-unsatisfiable. -/
theorem non_stably_infinite_combination_failure :
    let Φ₁ : QFConj Sig.empty := [.neq (.var 0) (.var 1)]
    let Φ₂ : QFConj Sig.empty := [.neq (.var 0) (.var 1)]
    let V : Finset Var := {0, 1}
    let A : Arrangement V := {
      rel := fun x y => decide (x = y)
      refl := fun _ _ => by simp
      symm := fun _ _ _ _ => by simp [eq_comm]
      trans := fun _ _ _ _ _ _ h₁ h₂ => by
        simp only [decide_eq_true_eq] at h₁ h₂ ⊢; exact h₁.trans h₂
    }
    ¬ StablyInfinite T_atMost2 ∧
    StablyInfinite T_atLeast3 ∧
    Sat T_atMost2 (Φ₁ ++ A.toConj Sig.empty) ∧
    Sat T_atLeast3 (Φ₂ ++ A.toConj Sig.empty) ∧
    ¬ Sat (T_atMost2.union T_atLeast3) (liftLeftConj Φ₁ ++ liftRightConj Φ₂) := by
  refine ⟨T_atMost2_not_stablyInfinite, T_atLeast3_stablyInfinite, ?_, ?_, ?_⟩
  · refine ⟨Fin 2, ⟨fun f _ => Empty.elim f, fun p _ => Empty.elim p⟩,
      fun x => if x = 0 then 0 else 1, fin2_pigeonhole, ?_⟩
    rw [evalConj_append]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_singleton.mp hl]
      simp [evalLit, evalTerm]
    · rw [evalConj_arrangement_iff]
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · refine ⟨ℕ, ⟨fun f _ => Empty.elim f, fun p _ => Empty.elim p⟩, id,
      ⟨0, 1, 2, by decide, by decide, by decide⟩, ?_⟩
    rw [evalConj_append]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_singleton.mp hl]
      simp [evalLit, evalTerm]
    · rw [evalConj_arrangement_iff]
      intro x _ y _
      simp [id]
  · rintro ⟨D, M, _, ⟨hle2, ⟨a, b, c, hab, hac, hbc⟩⟩, _⟩
    rcases hle2 a b c with h | h | h
    · exact hab h
    · exact hac h
    · exact hbc h

/-! ### 3b. Sharpness Counterexample 2: Failure of Deterministic Propagation Without Convexity -/

/-- Function symbols for the two-constant finite-range signature `SigIn12`. -/
inductive In12Func : Type where
  | c1 : In12Func
  | c2 : In12Func
  deriving DecidableEq

/-- Predicate symbols for `SigIn12`: unary membership in `{c1, c2}`. -/
inductive In12Pred : Type where
  | in12 : In12Pred
  deriving DecidableEq

/-- Signature with two constants `c1, c2` and unary predicate `in12` (`1 ≤ x ≤ 2`). -/
def SigIn12 : Sig where
  Func := In12Func
  Pred := In12Pred
  funcArity := fun _ => 0
  predArity := fun _ => 1

/-- Standard `ℕ`-structure for `SigIn12`: `c1 = 1`, `c2 = 2`, `in12 n ↔ n = 1 ∨ n = 2`. -/
def M_in12_nat : Interp SigIn12 ℕ where
  func f _ := match f with
    | .c1 => 1
    | .c2 => 2
  pred _ args := args ⟨0, Nat.zero_lt_one⟩ = 1 ∨ args ⟨0, Nat.zero_lt_one⟩ = 2

/-- Stably infinite, non-convex theory `T_in12`: isomorphism class of `M_in12_nat`. -/
def T_in12 : Theory SigIn12 := Theory.ofModel M_in12_nat

/-- Signature with a single unary uninterpreted function symbol `f`. -/
def SigUnaryF : Sig where
  Func := Unit
  Pred := Empty
  funcArity := fun _ => 1
  predArity := Empty.elim

/-- Stably infinite unary EUF theory `T_euf := Theory.free SigUnaryF`. -/
def T_euf : Theory SigUnaryF := Theory.free SigUnaryF

/-- Pure `SigIn12` conjunction encoding `in12(x₀) ∧ x₁ = c1 ∧ x₂ = c2`. -/
def nonConvexPhi1 : QFConj SigIn12 :=
  [.pred .in12 (fun _ => .var 0),
   .eq (.var 1) (.app .c1 Fin.elim0),
   .eq (.var 2) (.app .c2 Fin.elim0)]

/-- Pure `SigUnaryF` conjunction encoding `f(x₀) ≠ f(x₁) ∧ f(x₀) ≠ f(x₂)`. -/
def nonConvexPhi2 : QFConj SigUnaryF :=
  [.neq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 1)),
   .neq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 2))]

/-- `T_in12` is stably infinite. -/
theorem T_in12_stablyInfinite : StablyInfinite T_in12 :=
  Theory.ofModel_nat_stablyInfinite M_in12_nat

/-- `T_euf` is stably infinite. -/
theorem T_euf_stablyInfinite : StablyInfinite T_euf :=
  Theory.free_stablyInfinite SigUnaryF

/-- `T_in12` is NOT convex: `nonConvexPhi1` is `T_in12`-satisfiable and entails
`x₀ = x₁ ∨ x₀ = x₂`, yet entails neither `x₀ = x₁` nor `x₀ = x₂` individually. -/
theorem T_in12_not_convex : ¬ Convex T_in12 := by
  intro hConv
  have hsat : Sat T_in12 nonConvexPhi1 := by
    refine ⟨ℕ, M_in12_nat, fun x => if x = 2 then 2 else 1,
      ⟨Equiv.refl ℕ, (Interp.transport_refl M_in12_nat).symm⟩, ?_⟩
    intro l hl
    simp only [nonConvexPhi1, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [evalLit, evalTerm, M_in12_nat]
  have hdisj : EntailsEqDisj T_in12 nonConvexPhi1 [(0, 1), (0, 2)] := by
    intro D M ρ ⟨e, hM⟩ heval
    have h0 : evalLit M ρ (.pred .in12 (fun _ => .var 0)) := heval _ List.mem_cons_self
    have h1 : evalLit M ρ (.eq (.var 1) (.app .c1 Fin.elim0)) :=
      heval _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 : evalLit M ρ (.eq (.var 2) (.app .c2 Fin.elim0)) :=
      heval _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    subst hM
    simp only [evalLit, evalTerm, Interp.transport, M_in12_nat] at h0 h1 h2
    rcases h0 with h01 | h02
    · refine ⟨(0, 1), List.mem_cons_self, ?_⟩
      rw [h1]
      exact (e.symm_apply_eq).mp h01
    · refine ⟨(0, 2), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [h2]
      exact (e.symm_apply_eq).mp h02
  obtain ⟨p, hp, hent⟩ := hConv nonConvexPhi1 [(0, 1), (0, 2)] hsat hdisj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · -- Countermodel for `x₀ = x₁`: `x₀ = 2, x₁ = 1, x₂ = 2`
    have h21 := hent ℕ M_in12_nat (fun x => if x = 1 then 1 else 2)
      ⟨Equiv.refl ℕ, (Interp.transport_refl M_in12_nat).symm⟩ (by
        intro l hl
        simp only [nonConvexPhi1, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [evalLit, evalTerm, M_in12_nat])
    simp at h21
  · -- Countermodel for `x₀ = x₂`: `x₀ = 1, x₁ = 1, x₂ = 2`
    have h12 := hent ℕ M_in12_nat (fun x => if x = 2 then 2 else 1)
      ⟨Equiv.refl ℕ, (Interp.transport_refl M_in12_nat).symm⟩ (by
        intro l hl
        simp only [nonConvexPhi1, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [evalLit, evalTerm, M_in12_nat])
    simp at h12

/-- **Flagship Theorem 4b — Sharpness of Convexity for Deterministic Propagation
(`non_convex_propagation_failure`):**
In the disjoint combination `T_in12 ∪ T_euf` (both theories stably infinite, `T_in12` non-convex),
`nonConvexPhi1 ∧ nonConvexPhi2` is `(T_in12 ∪ T_euf)`-unsatisfiable, yet NEITHER `T_in12` nor
`T_euf` individually entails any non-trivial shared variable equality on `{0, 1, 2}` — so
deterministic equality propagation terminates at round 0 with zero propagated equalities! -/
theorem non_convex_propagation_failure :
    StablyInfinite T_in12 ∧
    StablyInfinite T_euf ∧
    ¬ Convex T_in12 ∧
    (∀ x ∈ ({0, 1, 2} : Finset Var), ∀ y ∈ ({0, 1, 2} : Finset Var), x ≠ y →
      ¬ EntailsEq T_in12 nonConvexPhi1 x y ∧ ¬ EntailsEq T_euf nonConvexPhi2 x y) ∧
    ¬ Sat (T_in12.union T_euf) (liftLeftConj nonConvexPhi1 ++ liftRightConj nonConvexPhi2) := by
  refine ⟨T_in12_stablyInfinite, T_euf_stablyInfinite, T_in12_not_convex, ?_, ?_⟩
  · intro x hx y hy hne
    have hmodel1 : ∀ (ρ : Var → ℕ), ρ 0 = 1 ∨ ρ 0 = 2 → ρ 1 = 1 → ρ 2 = 2 →
        evalConj M_in12_nat ρ nonConvexPhi1 := by
      intro ρ h0 h1 h2 l hl
      simp only [nonConvexPhi1, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [evalLit, evalTerm, M_in12_nat, h0, h1, h2]
    have hM1 : T_in12.models ℕ M_in12_nat := ⟨Equiv.refl ℕ, (Interp.transport_refl _).symm⟩
    have hM2 : T_euf.models ℕ
        ⟨fun _ args => args ⟨0, Nat.zero_lt_one⟩, fun p _ => Empty.elim p⟩ := ⟨0⟩
    have hmodel2 : evalConj
        (⟨fun _ args => args ⟨0, Nat.zero_lt_one⟩, fun p _ => Empty.elim p⟩ : Interp SigUnaryF ℕ)
        id nonConvexPhi2 := by
      intro l hl
      simp only [nonConvexPhi2, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [evalLit, evalTerm]
    constructor
    · intro hent
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hne rfl
      · have h := hent ℕ M_in12_nat (fun v => if v = 1 then 1 else 2) hM1
          (hmodel1 _ (Or.inr rfl) rfl rfl)
        simp at h
      · have h := hent ℕ M_in12_nat (fun v => if v = 2 then 2 else 1) hM1
          (hmodel1 _ (Or.inl rfl) rfl rfl)
        simp at h
      · have h := hent ℕ M_in12_nat (fun v => if v = 1 then 1 else 2) hM1
          (hmodel1 _ (Or.inr rfl) rfl rfl)
        simp at h
      · exact hne rfl
      · have h := hent ℕ M_in12_nat (fun v => if v = 2 then 2 else 1) hM1
          (hmodel1 _ (Or.inl rfl) rfl rfl)
        simp at h
      · have h := hent ℕ M_in12_nat (fun v => if v = 2 then 2 else 1) hM1
          (hmodel1 _ (Or.inl rfl) rfl rfl)
        simp at h
      · have h := hent ℕ M_in12_nat (fun v => if v = 2 then 2 else 1) hM1
          (hmodel1 _ (Or.inl rfl) rfl rfl)
        simp at h
      · exact hne rfl
    · intro hent
      exact hne (hent ℕ
        ⟨fun _ args => args ⟨0, Nat.zero_lt_one⟩, fun p _ => Empty.elim p⟩ id hM2 hmodel2)
  · rintro ⟨D, M, ρ, ⟨⟨e, hM₁⟩, _⟩, heval⟩
    rw [evalConj_append, evalConj_liftLeftConj, evalConj_liftRightConj] at heval
    have h0 : evalLit M.reductLeft ρ (.pred .in12 (fun _ => .var 0)) :=
      heval.1 _ List.mem_cons_self
    have h1 : evalLit M.reductLeft ρ (.eq (.var 1) (.app .c1 Fin.elim0)) :=
      heval.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 : evalLit M.reductLeft ρ (.eq (.var 2) (.app .c2 Fin.elim0)) :=
      heval.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hf1 : evalLit M.reductRight ρ
        (.neq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 1))) :=
      heval.2 _ List.mem_cons_self
    have hf2 : evalLit M.reductRight ρ
        (.neq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 2))) :=
      heval.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hM₁] at h0 h1 h2
    simp only [evalLit, evalTerm, Interp.transport, M_in12_nat] at h0 h1 h2
    simp only [evalLit, evalTerm] at hf1 hf2
    rcases h0 with h01 | h02
    · have heq01 : ρ 0 = ρ 1 := by rw [h1]; exact (e.symm_apply_eq).mp h01
      apply hf1
      congr 1; funext _; exact heq01
    · have heq02 : ρ 0 = ρ 2 := by rw [h2]; exact (e.symm_apply_eq).mp h02
      apply hf2
      congr 1; funext _; exact heq02

/-! ### 3c. Concrete Computable Congruence-Closure & Finite-Range `rfl` Witnesses -/

/-- Decidable syntactic equality on `QFTerm SigUnaryF` (unary uninterpreted function `f`). -/
def beqUnaryTerm : QFTerm SigUnaryF → QFTerm SigUnaryF → Bool
  | .var x, .var y => decide (x = y)
  | .app () a, .app () b => beqUnaryTerm (a ⟨0, Nat.zero_lt_one⟩) (b ⟨0, Nat.zero_lt_one⟩)
  | _, _ => false

/-- Deduplicate a list of `SigUnaryF` terms using `beqUnaryTerm`. -/
def dedupUnary : List (QFTerm SigUnaryF) → List (QFTerm SigUnaryF)
  | [] => []
  | t :: ts =>
    let rest := dedupUnary ts
    if rest.any (beqUnaryTerm t) then rest else t :: rest

/-- Find the index of a `SigUnaryF` term in a list `ts` via `beqUnaryTerm`. -/
def idxUnary (ts : List (QFTerm SigUnaryF)) (t : QFTerm SigUnaryF) : ℕ :=
  ts.findIdx (beqUnaryTerm t)

/-- Merge two class identifiers `c₁` and `c₂` in a flat class-ID table `cls`. -/
def mergeClass (cls : List ℕ) (c₁ c₂ : ℕ) : List ℕ :=
  if c₁ == c₂ then cls else cls.map (fun c => if c == c₂ then c₁ else c)

/-- Depth of a `SigUnaryF` term (`0` for variables, `1 + depth a` for `f(a)`). -/
def depthUnaryTerm : QFTerm SigUnaryF → ℕ
  | .var _ => 0
  | .app () a => depthUnaryTerm (a ⟨0, Nat.zero_lt_one⟩) + 1

/-- Maximum term depth occurring in a `SigUnaryF` conjunction. -/
def maxDepthUnary (Φ : QFConj SigUnaryF) : ℕ :=
  (subtermsConj Φ).foldl (fun m t => max m (depthUnaryTerm t)) 0

/-- Filter a list of `SigUnaryF` terms to compound `f(a)` applications with their indices in `ts`. -/
def indexedAppsUnary (ts : List (QFTerm SigUnaryF)) : List (ℕ × QFTerm SigUnaryF) :=
  (List.range ts.length).filterMap fun i =>
    match ts.getD i (.var 0) with
    | .app () a => some (i, a ⟨0, Nat.zero_lt_one⟩)
    | .var _ => none

/-- One congruence-closure pass over pairs `(i, a)` and `(j, b)` of compound applications with
`i < j` using a flat class-ID table `cls`. -/
def ccPassUnary (ts : List (QFTerm SigUnaryF)) (apps : List (ℕ × QFTerm SigUnaryF))
    (cls : List ℕ) : List ℕ :=
  apps.foldl (fun acc p =>
    let ia := idxUnary ts p.2
    apps.foldl (fun acc2 q =>
      if p.1 < q.1 then
        let ib := idxUnary ts q.2
        if acc2.getD ia 0 == acc2.getD ib 0 then
          mergeClass acc2 (acc2.getD p.1 0) (acc2.getD q.1 0)
        else acc2
      else acc2) acc) cls

/-- Iterate `ccPassUnary` `k` times over a flat class-ID table `cls`. -/
def ccIterUnary (ts : List (QFTerm SigUnaryF)) (apps : List (ℕ × QFTerm SigUnaryF)) :
    ℕ → List ℕ → List ℕ
  | 0, cls => cls
  | k + 1, cls => ccIterUnary ts apps k (ccPassUnary ts apps cls)

/-- Computable polynomial-time congruence-closure satisfiability decider for `QFConj SigUnaryF`
(`T_euf`) backed by a flat union-find class table. -/
def decUnaryF (Φ : QFConj SigUnaryF) : Bool :=
  let ts := dedupUnary (subtermsConj Φ)
  let apps := indexedAppsUnary ts
  let cls0 := List.range ts.length
  let clsEq := Φ.foldl (fun acc l =>
    match l with
    | .eq a b => mergeClass acc (acc.getD (idxUnary ts a) 0) (acc.getD (idxUnary ts b) 0)
    | _ => acc) cls0
  let cls := ccIterUnary ts apps (maxDepthUnary Φ) clsEq
  Φ.all fun l => match l with
    | .neq s t => cls.getD (idxUnary ts s) 0 != cls.getD (idxUnary ts t) 0
    | _ => true

/-- Pure list-based variable extraction for terms (100% kernel-reducible without `Finset.sort`). -/
def termVarsList {S : Sig} : QFTerm S → List Var
  | .var x => [x]
  | .app f args => (List.finRange (S.funcArity f)).flatMap (fun i => termVarsList (args i))

/-- Pure list-based variable extraction for literals. -/
def litVarsList {S : Sig} : QFLit S → List Var
  | .eq s t => termVarsList s ++ termVarsList t
  | .neq s t => termVarsList s ++ termVarsList t
  | .pred p args => (List.finRange (S.predArity p)).flatMap (fun i => termVarsList (args i))
  | .npred p args => (List.finRange (S.predArity p)).flatMap (fun i => termVarsList (args i))

/-- Pure list-based deduplicated variable extraction for conjunctions. -/
def conjVarsList {S : Sig} (Φ : QFConj S) : List Var :=
  (Φ.flatMap litVarsList).dedup

/-- Pure list-based arrangement conjunction over an explicit variable list `xs` and coloring `cs`. -/
def arrConjList (S : Sig) (xs : List Var) (cs : List ℕ) : QFConj S :=
  xs.flatMap fun x =>
    xs.map fun y =>
      let rel :=
        match xs.idxOf? x, xs.idxOf? y with
        | some i, some j => decide (cs.getD i 0 = cs.getD j 0)
        | none, none => decide (x = y)
        | _, _ => false
      if rel then QFLit.eq (.var x) (.var y) else QFLit.neq (.var x) (.var y)

/-- Pure list-based non-deterministic Nelson–Oppen decider (kernel-reducible by `rfl`). -/
def nelsonOppenListDecide {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (xs : List Var) : Bool :=
  (rgs xs.length 0).any fun cs =>
    dec₁ (Φ₁ ++ arrConjList S₁ xs cs) && dec₂ (Φ₂ ++ arrConjList S₂ xs cs)

/-- Pure list-based positive equality encoding of relation `R` over `xs`. -/
def eqsOfRelList (S : Sig) (xs : List Var) (R : Var → Var → Bool) : QFConj S :=
  xs.flatMap fun x =>
    xs.filterMap fun y =>
      if R x y then some (QFLit.eq (.var x) (.var y)) else none

/-- Pure list-based deterministic convex propagation loop (kernel-reducible by `rfl`). -/
def convexPropListLoop {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (xs : List Var) :
    ℕ → (Var → Var → Bool) → Bool
  | 0, R =>
    dec₁ (Φ₁ ++ eqsOfRelList S₁ xs R) && dec₂ (Φ₂ ++ eqsOfRelList S₂ xs R)
  | fuel + 1, R =>
    if dec₁ (Φ₁ ++ eqsOfRelList S₁ xs R) && dec₂ (Φ₂ ++ eqsOfRelList S₂ xs R) then
      let eqs₁ := eqsOfRelList S₁ xs R
      let eqs₂ := eqsOfRelList S₂ xs R
      let raw : Var → Var → Bool := fun x y =>
        !(dec₁ (Φ₁ ++ eqs₁ ++ [.neq (.var x) (.var y)])) ||
        !(dec₂ (Φ₂ ++ eqs₂ ++ [.neq (.var x) (.var y)]))
      let R' := fwList xs raw
      if xs.all (fun x => xs.all (fun y => R x y == R' x y)) then true
      else convexPropListLoop dec₁ dec₂ Φ₁ Φ₂ xs fuel R'
    else
      false

/-- Pure list-based deterministic convex propagation decider over `xs` (kernel-reducible by `rfl`). -/
def convexPropListDecide {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (xs : List Var) : Bool :=
  convexPropListLoop dec₁ dec₂ Φ₁ Φ₂ xs xs.length (fun x y => decide (x = y))

/-- Exact definitional bridge: `nelsonOppenPureDecide` on `V` equals `nelsonOppenListDecide` on
`sortedVars V`. -/
theorem nelsonOppenPureDecide_eq_list {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var) :
    nelsonOppenPureDecide dec₁ dec₂ Φ₁ Φ₂ V =
    nelsonOppenListDecide dec₁ dec₂ Φ₁ Φ₂ (sortedVars V) := by
  simp only [nelsonOppenPureDecide, allArrangements, List.any_map, nelsonOppenListDecide]
  rfl

/-- Exact bridge: `convexPropLoop` on `V` equals `convexPropListLoop` on `sortedVars V`. -/
theorem convexPropLoop_eq_list {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var) :
    ∀ (fuel : ℕ) (R : Var → Var → Bool),
      convexPropLoop dec₁ dec₂ Φ₁ Φ₂ V fuel R =
      convexPropListLoop dec₁ dec₂ Φ₁ Φ₂ (sortedVars V) fuel R
  | 0, _ => rfl
  | fuel + 1, R => by
    unfold convexPropLoop convexPropListLoop
    change (if dec₁ (Φ₁ ++ eqsOfRelList S₁ (sortedVars V) R) &&
        dec₂ (Φ₂ ++ eqsOfRelList S₂ (sortedVars V) R) then
      let R' := convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R
      if relEqOn V R R' then true else convexPropLoop dec₁ dec₂ Φ₁ Φ₂ V fuel R'
      else false) = _
    cases h1 : (dec₁ (Φ₁ ++ eqsOfRelList S₁ (sortedVars V) R) &&
        dec₂ (Φ₂ ++ eqsOfRelList S₂ (sortedVars V) R)) with
    | false => rfl
    | true =>
      dsimp only
      have hcond_eq : relEqOn V R (convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R) =
          ((sortedVars V).all fun x => (sortedVars V).all fun y =>
            R x y == fwList (sortedVars V) (fun a b =>
              !(dec₁ (Φ₁ ++ eqsOfRelList S₁ (sortedVars V) R ++ [.neq (.var a) (.var b)])) ||
              !(dec₂ (Φ₂ ++ eqsOfRelList S₂ (sortedVars V) R ++ [.neq (.var a) (.var b)]))) x y) :=
        rfl
      rw [← hcond_eq]
      cases relEqOn V R (convexPropStep dec₁ dec₂ Φ₁ Φ₂ V R) with
      | true => rfl
      | false => exact convexPropLoop_eq_list dec₁ dec₂ Φ₁ Φ₂ V fuel _

/-- Exact bridge: `convexPropPureDecide` on `V` equals `convexPropListDecide` on `sortedVars V`. -/
theorem convexPropPureDecide_eq_list {S₁ S₂ : Sig}
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var) :
    convexPropPureDecide dec₁ dec₂ Φ₁ Φ₂ V =
    convexPropListDecide dec₁ dec₂ Φ₁ Φ₂ (sortedVars V) := by
  simp only [convexPropPureDecide, convexPropListDecide]
  have hlen : (sortedVars V).length = V.card := Finset.length_sort (· ≤ ·)
  rw [← hlen]
  exact convexPropLoop_eq_list dec₁ dec₂ Φ₁ Φ₂ V (sortedVars V).length _

/-- Computable pure-equality satisfiability decider for `QFConj Sig.empty` via Floyd–Warshall
transitive closure over `conjVarsList Φ` (100% kernel-reducible by `rfl`). -/
def decPureEq (Φ : QFConj Sig.empty) : Bool :=
  let xs := conjVarsList Φ
  let R0 : Var → Var → Bool := fun x y =>
    decide (x = y) ||
    Φ.any fun l => match l with
      | .eq (.var a) (.var b) => (decide (x = a) && decide (y = b)) ||
          (decide (x = b) && decide (y = a))
      | _ => false
  let R := fwList xs R0
  Φ.all fun l => match l with
    | .neq (.var a) (.var b) => !(R a b)
    | _ => true

/-- Evaluate a `SigIn12` term on a valuation `ρ : Var → ℕ`. -/
def evalIn12TermNat (ρ : Var → ℕ) : QFTerm SigIn12 → ℕ
  | .var x => ρ x
  | .app .c1 _ => 1
  | .app .c2 _ => 2

/-- Evaluate a `SigIn12` literal on a valuation `ρ : Var → ℕ` as a `Bool`. -/
def evalIn12LitBool (ρ : Var → ℕ) : QFLit SigIn12 → Bool
  | .eq s t => decide (evalIn12TermNat ρ s = evalIn12TermNat ρ t)
  | .neq s t => decide (evalIn12TermNat ρ s ≠ evalIn12TermNat ρ t)
  | .pred .in12 args =>
    let v := evalIn12TermNat ρ (args ⟨0, Nat.zero_lt_one⟩)
    decide (v = 1 ∨ v = 2)
  | .npred .in12 args =>
    let v := evalIn12TermNat ρ (args ⟨0, Nat.zero_lt_one⟩)
    !(decide (v = 1 ∨ v = 2))

/-- Direct backtracking search over assignments of `xs : List Var` into `{1, ..., bound}` without
allocating an exponential list (stack depth `≤ xs.length`, 100% kernel-reducible by `rfl`). -/
def searchIn12 (bound : ℕ) (Φ : QFConj SigIn12) : List Var → (Var → ℕ) → Bool
  | [], ρ => Φ.all (evalIn12LitBool ρ)
  | x :: xs, ρ =>
    (List.range bound).any fun v =>
      searchIn12 bound Φ xs (fun y => if y = x then v + 1 else ρ y)

/-- Computable finite-model satisfiability decider for `QFConj SigIn12` (`T_in12`): checks all
valuations of `conjVarsList Φ` into `{1, 2, ..., |V| + 2}` (100% kernel-reducible by `rfl`). -/
def decIn12 (Φ : QFConj SigIn12) : Bool :=
  let xs := conjVarsList Φ
  searchIn12 (xs.length + 2) Φ xs (fun _ => 1)

/-- Helper: `sortedVars {0, 1, 2} = [0, 1, 2]`. -/
theorem sortedVars_012 : sortedVars ({0, 1, 2} : Finset Var) = [0, 1, 2] := by
  have hperm : (sortedVars ({0, 1, 2} : Finset Var)).Perm [0, 1, 2] := by
    refine (List.perm_ext_iff_of_nodup (sortedVars_nodup _) (by decide)).mpr ?_
    intro x
    simp [mem_sortedVars]
  have hsorted₁ : (sortedVars ({0, 1, 2} : Finset Var)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ (· ≤ ·)
  have hsorted₂ : ([0, 1, 2] : List Var).Pairwise (· ≤ ·) := by decide
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2) hsorted₁ hsorted₂

/-- **Flagship Theorem 4c — Concrete `rfl` Nelson–Oppen Combination Witnesses
(`nelson_oppen_concrete_decide_witnesses`):**
Kernel-checked (`rfl`) executions demonstrating:
1. Multi-step equality propagation UNSAT (`x₀ = x₁ ∧ x₁ = x₂` in `T_eq`, `f(x₀) ≠ f(x₂)` in
   `T_euf`): both `convexPropListDecide` and `nelsonOppenListDecide` return `false` by `rfl`.
2. Combined SAT (`x₀ = x₁ ∧ x₁ ≠ x₂` in `T_eq`, `f(x₀) = f(x₁) ∧ f(x₁) ≠ f(x₂)` in `T_euf`):
   both `convexPropListDecide` and `nelsonOppenListDecide` return `true` by `rfl`.
3. Non-convex divergence witness (`nonConvexPhi1` in `T_in12`, `nonConvexPhi2` in `T_euf`):
   deterministic `convexPropListDecide` returns `true` (false positive!) by `rfl`, whereas
   non-deterministic `nelsonOppenListDecide` returns `false` (exact UNSAT!) by `rfl`. -/
theorem nelson_oppen_concrete_decide_witnesses :
    let phiEqUnsat : QFConj Sig.empty := [.eq (.var 0) (.var 1), .eq (.var 1) (.var 2)]
    let phiEufUnsat : QFConj SigUnaryF :=
      [.neq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 2))]
    let phiEqSat : QFConj Sig.empty := [.eq (.var 0) (.var 1), .neq (.var 1) (.var 2)]
    let phiEufSat : QFConj SigUnaryF :=
      [.eq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 1)),
       .neq (.app () (fun _ => .var 1)) (.app () (fun _ => .var 2))]
    convexPropListDecide decPureEq decUnaryF phiEqUnsat phiEufUnsat [0, 1, 2] = false ∧
    nelsonOppenListDecide decPureEq decUnaryF phiEqUnsat phiEufUnsat [0, 1, 2] = false ∧
    convexPropListDecide decPureEq decUnaryF phiEqSat phiEufSat [0, 1, 2] = true ∧
    nelsonOppenListDecide decPureEq decUnaryF phiEqSat phiEufSat [0, 1, 2] = true ∧
    convexPropListDecide decIn12 decUnaryF nonConvexPhi1 nonConvexPhi2 [0, 1, 2] = true ∧
    nelsonOppenListDecide decIn12 decUnaryF nonConvexPhi1 nonConvexPhi2 [0, 1, 2] = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lifted `Finset Var` concrete Nelson–Oppen combination witnesses on `{0, 1, 2}`: transfers the
kernel-checked `rfl` executions directly to `convexPropPureDecide` and `nelsonOppenPureDecide`. -/
theorem nelson_oppen_concrete_finset_witnesses :
    let phiEqUnsat : QFConj Sig.empty := [.eq (.var 0) (.var 1), .eq (.var 1) (.var 2)]
    let phiEufUnsat : QFConj SigUnaryF :=
      [.neq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 2))]
    let phiEqSat : QFConj Sig.empty := [.eq (.var 0) (.var 1), .neq (.var 1) (.var 2)]
    let phiEufSat : QFConj SigUnaryF :=
      [.eq (.app () (fun _ => .var 0)) (.app () (fun _ => .var 1)),
       .neq (.app () (fun _ => .var 1)) (.app () (fun _ => .var 2))]
    convexPropPureDecide decPureEq decUnaryF phiEqUnsat phiEufUnsat {0, 1, 2} = false ∧
    nelsonOppenPureDecide decPureEq decUnaryF phiEqUnsat phiEufUnsat {0, 1, 2} = false ∧
    convexPropPureDecide decPureEq decUnaryF phiEqSat phiEufSat {0, 1, 2} = true ∧
    nelsonOppenPureDecide decPureEq decUnaryF phiEqSat phiEufSat {0, 1, 2} = true ∧
    convexPropPureDecide decIn12 decUnaryF nonConvexPhi1 nonConvexPhi2 {0, 1, 2} = true ∧
    nelsonOppenPureDecide decIn12 decUnaryF nonConvexPhi1 nonConvexPhi2 {0, 1, 2} = false := by
  simp only [convexPropPureDecide_eq_list, nelsonOppenPureDecide_eq_list, sortedVars_012]
  exact nelson_oppen_concrete_decide_witnesses

end PNP.NO79CombinationSoundnessCompleteTheorem
