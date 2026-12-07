/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Kleene Algebra with Tests (`KAT`), Canonical Models, and Guarded-String Semantics

This module establishes the algebraic and semantic foundations of Dexter Kozen's
*Kleene algebra with tests* from *"Kleene algebra with tests"*, *ACM Transactions on
Programming Languages and Systems* **19**(3):427–443 (May 1997),
`doi:10.1145/256167.256195`, together with the guarded-string semantics of Kozen & Smith (1996)
and Kozen's (1994) underlying Kleene algebra axioms.

## Contents

1. **Kleene Algebra Axioms & Equational Calculus (`KleeneAlg`):**
   - Idempotent semirings equipped with the natural partial order `kleeneLE a b := (a + b = b)`
     and Kleene star `kstar` satisfying Kozen's left/right unfold and left/right induction
     quasi-equations.
   - Derived calculus: monotonicity, `0⋆ = 1`, `1⋆ = 1`, `a⋆ * a⋆ = a⋆`, `a⋆⋆ = a⋆`,
     `(1 + a)⋆ = a⋆`, denesting `(a + b)⋆ = a⋆ * (b * a⋆)⋆`, sliding
     `a * (b * a)⋆ = (a * b)⋆ * a`, and left/right bisimulation rules.
2. **Kleene Algebra with Tests (`KAT`):**
   - Test signature `TestOps B` (`tZero`, `tOne`, `tAdd`, `tMul`, `tNot`) and two-sorted
     algebra `KAT K B` embedding `B` into a Kleene algebra `K` via `testEmb : B → K` preserving
     `0, 1, +, *`, with `testEmb b ≤ₖ 1`, idempotence, commutativity, and Boolean
     complementation `testEmb b + testEmb (tNot b) = 1` and `testEmb b * testEmb (tNot b) = 0`.
   - Complete derived Boolean test calculus: uniqueness of complements, double negation,
     De Morgan laws, absorption, and order characterizations
     (`tEmb b ≤ₖ tEmb c ↔ tEmb b * tEmb (tNot c) = 0`).
3. **Canonical Models:**
   - **Relational KAT (`RelKAT S`):** binary relations `S → S → Prop` with relational union,
     composition, reflexive-transitive closure `Relation.ReflTransGen`, and sub-identity tests
     `{ (s, s) | s ∈ P }`.
   - **Guarded-String Language KAT (`GSKAT Atom A`):** sets of guarded strings
     `α₀ p₁ α₁ ... pₙ αₙ` with coalesced product `⋄`, Kleene star, and single-atom tests.
4. **Syntax, Semantics, and Boolean-Test Normal Form:**
   - Boolean test expressions `BExpr T` and KAT expressions `KATExpr T A`.
   - Universal interpretation `KATExpr.evalKAT`, relational evaluation `relEval`, and
     guarded-string language semantics `gsLang`.
   - Atom decomposition (`atomOfList`) and Boolean-test disjunctive normal form
     (`evalK_normalForm`), proving completeness, orthogonality, and idempotence of atoms in
     every `KAT`.
5. **Matrix Kleene Algebras (`FMat Q K`), Formal Languages (`LangKA`), and Antimirov Derivatives:**
   - Finite square matrices over any `KleeneAlg K` form a Kleene algebra (`matStarFin`,
     `instKleeneAlgFMat`), together with vector induction and rectangular matrix bisimulation
     (`fmat_bisim`).
   - Formal language Kleene algebra `LangKA Γ`, regular expressions `KARegExp Γ`, and Antimirov
     partial derivatives (`pderivList`, `closureList`, `evalKA_eq_null_add_pderiv`).

## Prior-Art Credits

Kleene algebra with tests has established prior mechanizations in other proof assistants,
notably Damien Pous's Coq `RelationAlgebra` library (KAT, guarded strings, and automata-based
decision procedures) and the Isabelle/HOL Archive of Formal Proofs `KAT_and_DRA` entry by
Alasdair Armstrong, Victor B. F. Gomes, and Georg Struth. The present module provides a
self-contained Lean 4 development supporting the guarded-string completeness, relational
completeness, decidable equivalence, Propositional Hoare Logic, and compiler optimization
theorems in companion modules.
-/

namespace PNP.Kozen97KATAlgebraAndGuardedCore

universe u v w

/-! ## Section 1: Kleene Algebra Axioms and Derived Calculus -/

/-- Natural additive partial order on an idempotent additive structure: `a ≤ₖ b ↔ a + b = b`. -/
def kleeneLE {K : Type u} [Add K] (a b : K) : Prop :=
  a + b = b

scoped infix:50 " ≤ₖ " => kleeneLE

/-- Kozen's (1994) Kleene algebra typeclass over a `Semiring`: an idempotent semiring equipped
with a unary Kleene star `kstar` satisfying left/right unfold and left/right induction. -/
class KleeneAlg (K : Type u) [Semiring K] where
  -- Additive idempotence: `a + a = a`.
  add_idem : ∀ a : K, a + a = a
  -- Kleene star operation.
  kstar : K → K
  -- Left unfold axiom: `1 + a * a⋆ ≤ₖ a⋆`.
  star_unfold_left : ∀ a : K, 1 + a * kstar a ≤ₖ kstar a
  -- Right unfold axiom: `1 + a⋆ * a ≤ₖ a⋆`.
  star_unfold_right : ∀ a : K, 1 + kstar a * a ≤ₖ kstar a
  -- Left induction quasi-equation: `b + a * x ≤ₖ x → a⋆ * b ≤ₖ x`.
  star_ind_left : ∀ a b x : K, b + a * x ≤ₖ x → kstar a * b ≤ₖ x
  -- Right induction quasi-equation: `b + x * a ≤ₖ x → b * a⋆ ≤ₖ x`.
  star_ind_right : ∀ a b x : K, b + x * a ≤ₖ x → b * kstar a ≤ₖ x

scoped postfix:max "⋆" => KleeneAlg.kstar

section SemiringOrder

variable {K : Type u} [Semiring K]

/-- Transitivity of the natural Kleene order `≤ₖ`. -/
theorem kleeneLE_trans {a b c : K} (hab : a ≤ₖ b) (hbc : b ≤ₖ c) : a ≤ₖ c := by
  unfold kleeneLE at *
  calc
    a + c = a + (b + c) := by rw [hbc]
    _ = (a + b) + c := by rw [add_assoc]
    _ = b + c := by rw [hab]
    _ = c := hbc

instance : Trans (kleeneLE (K := K)) (kleeneLE (K := K)) (kleeneLE (K := K)) where
  trans := kleeneLE_trans

/-- Antisymmetry of the natural Kleene order `≤ₖ`. -/
theorem kleeneLE_antisymm {a b : K} (hab : a ≤ₖ b) (hba : b ≤ₖ a) : a = b := by
  unfold kleeneLE at *
  calc
    a = b + a := hba.symm
    _ = a + b := add_comm b a
    _ = b := hab

/-- `0` is the bottom element under `≤ₖ`. -/
theorem zero_kleeneLE (a : K) : (0 : K) ≤ₖ a :=
  zero_add a

/-- Anything `≤ₖ 0` equals `0`. -/
theorem kleeneLE_zero_iff {a : K} : a ≤ₖ (0 : K) ↔ a = 0 :=
  ⟨fun h => kleeneLE_antisymm h (zero_kleeneLE a), fun h => h ▸ zero_add (0 : K)⟩

/-- Join introduction: if `a ≤ₖ c` and `b ≤ₖ c` then `a + b ≤ₖ c`. -/
theorem add_kleeneLE {a b c : K} (ha : a ≤ₖ c) (hb : b ≤ₖ c) : a + b ≤ₖ c := by
  unfold kleeneLE at *
  rw [add_assoc, hb, ha]

/-- Left monotonicity of multiplication under `≤ₖ`. -/
theorem mul_kleeneLE_mul_left (c : K) {a b : K} (hab : a ≤ₖ b) : c * a ≤ₖ c * b := by
  unfold kleeneLE at *
  rw [← left_distrib, hab]

/-- Right monotonicity of multiplication under `≤ₖ`. -/
theorem mul_kleeneLE_mul_right {a b : K} (hab : a ≤ₖ b) (c : K) : a * c ≤ₖ b * c := by
  unfold kleeneLE at *
  rw [← right_distrib, hab]

/-- Combined monotonicity of multiplication under `≤ₖ`. -/
theorem mul_kleeneLE_mul {a b c d : K} (hab : a ≤ₖ b) (hcd : c ≤ₖ d) : a * c ≤ₖ b * d :=
  kleeneLE_trans (mul_kleeneLE_mul_right hab c) (mul_kleeneLE_mul_left b hcd)

/-- A finite sum of elements bounded by `c` is bounded by `c`. -/
theorem finset_sum_kleeneLE {ι : Type*} (s : Finset ι) (f : ι → K) (c : K)
    (h : ∀ i ∈ s, f i ≤ₖ c) : (∑ i ∈ s, f i) ≤ₖ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_kleeneLE c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_kleeneLE (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end SemiringOrder

section KleeneCalculus

variable {K : Type u} [Semiring K] [KleeneAlg K]

/-- Reflexivity of the natural Kleene order `≤ₖ`. -/
theorem kleeneLE_refl (a : K) : a ≤ₖ a :=
  KleeneAlg.add_idem a

/-- Left summand bound `a ≤ₖ a + b`. -/
theorem kleeneLE_add_left (a b : K) : a ≤ₖ a + b := by
  unfold kleeneLE
  rw [← add_assoc, KleeneAlg.add_idem]

/-- Right summand bound `b ≤ₖ a + b`. -/
theorem kleeneLE_add_right (a b : K) : b ≤ₖ a + b := by
  rw [add_comm]
  exact kleeneLE_add_left b a

/-- Join universal property: `a + b ≤ₖ c ↔ a ≤ₖ c ∧ b ≤ₖ c`. -/
theorem add_kleeneLE_iff {a b c : K} : a + b ≤ₖ c ↔ a ≤ₖ c ∧ b ≤ₖ c :=
  ⟨fun h => ⟨kleeneLE_trans (kleeneLE_add_left a b) h,
             kleeneLE_trans (kleeneLE_add_right a b) h⟩,
   fun ⟨ha, hb⟩ => add_kleeneLE ha hb⟩

/-- Monotonicity of addition under `≤ₖ`. -/
theorem add_kleeneLE_add {a b c d : K} (hab : a ≤ₖ b) (hcd : c ≤ₖ d) : a + c ≤ₖ b + d :=
  add_kleeneLE (kleeneLE_trans hab (kleeneLE_add_left b d))
               (kleeneLE_trans hcd (kleeneLE_add_right b d))

/-- Any term of a finite sum is bounded by the sum. -/
theorem le_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K) {i : ι} (hi : i ∈ s) :
    f i ≤ₖ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  exact kleeneLE_add_left _ _

/-- Monotonicity of finite sums under `≤ₖ`. -/
theorem finset_sum_kleeneLE_sum {ι : Type*} (s : Finset ι) (f g : ι → K)
    (h : ∀ i ∈ s, f i ≤ₖ g i) : (∑ i ∈ s, f i) ≤ₖ ∑ i ∈ s, g i :=
  finset_sum_kleeneLE s f _ fun i hi => kleeneLE_trans (h i hi) (le_finset_sum s g hi)

/-- A nonempty finite sum of a constant equals that constant by additive idempotence. -/
theorem finset_sum_const_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : K) :
    (∑ _i ∈ s, c) = c := by
  classical
  obtain ⟨x, hx⟩ := hs
  refine kleeneLE_antisymm
    (finset_sum_kleeneLE s (fun _ => c) c fun _ _ => kleeneLE_refl c)
    (le_finset_sum s (fun _ => c) hx)

/-- `1 ≤ₖ a⋆`. -/
theorem one_le_kstar (a : K) : (1 : K) ≤ₖ a⋆ :=
  (add_kleeneLE_iff.mp (KleeneAlg.star_unfold_left a)).1

/-- `a * a⋆ ≤ₖ a⋆`. -/
theorem mul_kstar_le_kstar (a : K) : a * a⋆ ≤ₖ a⋆ :=
  (add_kleeneLE_iff.mp (KleeneAlg.star_unfold_left a)).2

/-- `a⋆ * a ≤ₖ a⋆`. -/
theorem kstar_mul_le_kstar (a : K) : a⋆ * a ≤ₖ a⋆ :=
  (add_kleeneLE_iff.mp (KleeneAlg.star_unfold_right a)).2

/-- `a ≤ₖ a⋆`. -/
theorem le_kstar (a : K) : a ≤ₖ a⋆ := by
  calc
    a = a * 1 := (mul_one a).symm
    _ ≤ₖ a * a⋆ := mul_kleeneLE_mul_left a (one_le_kstar a)
    _ ≤ₖ a⋆ := mul_kstar_le_kstar a

/-- Left unfold equality: `1 + a * a⋆ = a⋆`. -/
theorem kstar_unfold_left_eq (a : K) : 1 + a * a⋆ = a⋆ := by
  refine kleeneLE_antisymm (KleeneAlg.star_unfold_left a) ?_
  have h1 : a⋆ * 1 ≤ₖ 1 + a * a⋆ := by
    apply KleeneAlg.star_ind_left
    refine add_kleeneLE (kleeneLE_add_left 1 (a * a⋆)) ?_
    have hmul : a * (1 + a * a⋆) ≤ₖ a * a⋆ :=
      mul_kleeneLE_mul_left a (KleeneAlg.star_unfold_left a)
    exact kleeneLE_trans hmul (kleeneLE_add_right 1 (a * a⋆))
  simpa using h1

/-- Right unfold equality: `1 + a⋆ * a = a⋆`. -/
theorem kstar_unfold_right_eq (a : K) : 1 + a⋆ * a = a⋆ := by
  refine kleeneLE_antisymm (KleeneAlg.star_unfold_right a) ?_
  have h1 : 1 * a⋆ ≤ₖ 1 + a⋆ * a := by
    apply KleeneAlg.star_ind_right
    refine add_kleeneLE (kleeneLE_add_left 1 (a⋆ * a)) ?_
    have hmul : (1 + a⋆ * a) * a ≤ₖ a⋆ * a :=
      mul_kleeneLE_mul_right (KleeneAlg.star_unfold_right a) a
    exact kleeneLE_trans hmul (kleeneLE_add_right 1 (a⋆ * a))
  simpa using h1

/-- Monotonicity of Kleene star: `a ≤ₖ b → a⋆ ≤ₖ b⋆`. -/
theorem kstar_mono {a b : K} (hab : a ≤ₖ b) : a⋆ ≤ₖ b⋆ := by
  have h : a⋆ * 1 ≤ₖ b⋆ := by
    apply KleeneAlg.star_ind_left
    exact add_kleeneLE (one_le_kstar b)
      (kleeneLE_trans (mul_kleeneLE_mul_right hab (b⋆)) (mul_kstar_le_kstar b))
  simpa using h

/-- `0⋆ = 1`. -/
theorem kstar_zero : (0 : K)⋆ = 1 := by
  refine kleeneLE_antisymm ?_ (one_le_kstar 0)
  have h : (0 : K)⋆ * 1 ≤ₖ 1 := by
    apply KleeneAlg.star_ind_left
    simp [kleeneLE_refl]
  simpa using h

/-- `1⋆ = 1`. -/
theorem kstar_one : (1 : K)⋆ = 1 := by
  refine kleeneLE_antisymm ?_ (one_le_kstar 1)
  have h : (1 : K)⋆ * 1 ≤ₖ 1 := by
    apply KleeneAlg.star_ind_left
    rw [mul_one, KleeneAlg.add_idem]
    exact kleeneLE_refl 1
  simpa using h

/-- `a⋆ * a⋆ = a⋆`. -/
theorem kstar_mul_kstar (a : K) : a⋆ * a⋆ = a⋆ := by
  refine kleeneLE_antisymm ?_ ?_
  · apply KleeneAlg.star_ind_left
    exact add_kleeneLE (kleeneLE_refl (a⋆)) (mul_kstar_le_kstar a)
  · calc
      a⋆ = 1 * a⋆ := (one_mul _).symm
      _ ≤ₖ a⋆ * a⋆ := mul_kleeneLE_mul_right (one_le_kstar a) (a⋆)

/-- Idempotence of Kleene star: `a⋆⋆ = a⋆`. -/
theorem kstar_kstar (a : K) : (a⋆)⋆ = a⋆ := by
  refine kleeneLE_antisymm ?_ (le_kstar (a⋆))
  have h : (a⋆)⋆ * 1 ≤ₖ a⋆ := by
    apply KleeneAlg.star_ind_left
    exact add_kleeneLE (one_le_kstar a) (by rw [kstar_mul_kstar]; exact kleeneLE_refl _)
  simpa using h

/-- Adding `1` inside Kleene star is redundant: `(1 + a)⋆ = a⋆`. -/
theorem kstar_one_add (a : K) : (1 + a)⋆ = a⋆ := by
  refine kleeneLE_antisymm ?_ (kstar_mono (kleeneLE_add_right 1 a))
  have h : (1 + a)⋆ * 1 ≤ₖ a⋆ := by
    apply KleeneAlg.star_ind_left
    refine add_kleeneLE (one_le_kstar a) ?_
    rw [right_distrib, one_mul]
    exact add_kleeneLE (kleeneLE_refl (a⋆)) (mul_kstar_le_kstar a)
  simpa using h

/-- Sliding rule: `a * (b * a)⋆ = (a * b)⋆ * a`. -/
theorem kstar_slide (a b : K) : a * (b * a)⋆ = (a * b)⋆ * a := by
  refine kleeneLE_antisymm ?_ ?_
  · apply KleeneAlg.star_ind_right
    refine add_kleeneLE ?_ ?_
    · calc
        a = 1 * a := (one_mul a).symm
        _ ≤ₖ (a * b)⋆ * a := mul_kleeneLE_mul_right (one_le_kstar (a * b)) a
    · calc
        (a * b)⋆ * a * (b * a) = ((a * b)⋆ * (a * b)) * a := by simp [mul_assoc]
        _ ≤ₖ (a * b)⋆ * a := mul_kleeneLE_mul_right (kstar_mul_le_kstar (a * b)) a
  · apply KleeneAlg.star_ind_left
    refine add_kleeneLE ?_ ?_
    · calc
        a = a * 1 := (mul_one a).symm
        _ ≤ₖ a * (b * a)⋆ := mul_kleeneLE_mul_left a (one_le_kstar (b * a))
    · calc
        (a * b) * (a * (b * a)⋆) = a * ((b * a) * (b * a)⋆) := by simp [mul_assoc]
        _ ≤ₖ a * (b * a)⋆ := mul_kleeneLE_mul_left a (mul_kstar_le_kstar (b * a))

/-- Denesting rule: `(a + b)⋆ = a⋆ * (b * a⋆)⋆`. -/
theorem kstar_denest (a b : K) : (a + b)⋆ = a⋆ * (b * a⋆)⋆ := by
  refine kleeneLE_antisymm ?_ ?_
  · have h : (a + b)⋆ * 1 ≤ₖ a⋆ * (b * a⋆)⋆ := by
      apply KleeneAlg.star_ind_left
      refine add_kleeneLE ?_ ?_
      · calc
          (1 : K) = 1 * 1 := (mul_one 1).symm
          _ ≤ₖ a⋆ * (b * a⋆)⋆ := mul_kleeneLE_mul (one_le_kstar a) (one_le_kstar (b * a⋆))
      · rw [right_distrib]
        refine add_kleeneLE ?_ ?_
        · calc
            a * (a⋆ * (b * a⋆)⋆) = (a * a⋆) * (b * a⋆)⋆ := by rw [mul_assoc]
            _ ≤ₖ a⋆ * (b * a⋆)⋆ := mul_kleeneLE_mul_right (mul_kstar_le_kstar a) _
        · calc
            b * (a⋆ * (b * a⋆)⋆) = 1 * ((b * a⋆) * (b * a⋆)⋆) := by simp [mul_assoc]
            _ ≤ₖ a⋆ * (b * a⋆)⋆ :=
              mul_kleeneLE_mul (one_le_kstar a) (mul_kstar_le_kstar (b * a⋆))
    simpa using h
  · have ha : a⋆ ≤ₖ (a + b)⋆ := kstar_mono (kleeneLE_add_left a b)
    have hb : b * a⋆ ≤ₖ (a + b)⋆ := by
      calc
        b * a⋆ ≤ₖ (a + b) * (a + b)⋆ := mul_kleeneLE_mul (kleeneLE_add_right a b) ha
        _ ≤ₖ (a + b)⋆ := mul_kstar_le_kstar (a + b)
    have hba : (b * a⋆)⋆ ≤ₖ (a + b)⋆ := by
      calc
        (b * a⋆)⋆ ≤ₖ ((a + b)⋆)⋆ := kstar_mono hb
        _ = (a + b)⋆ := kstar_kstar (a + b)
    calc
      a⋆ * (b * a⋆)⋆ ≤ₖ (a + b)⋆ * (a + b)⋆ := mul_kleeneLE_mul ha hba
      _ = (a + b)⋆ := kstar_mul_kstar (a + b)

/-- Left simulation / bisimulation inequality: `a * x ≤ₖ x * b → a⋆ * x ≤ₖ x * b⋆`. -/
theorem kstar_bisim_le {a b x : K} (h : a * x ≤ₖ x * b) : a⋆ * x ≤ₖ x * b⋆ := by
  apply KleeneAlg.star_ind_left
  refine add_kleeneLE ?_ ?_
  · calc
      x = x * 1 := (mul_one x).symm
      _ ≤ₖ x * b⋆ := mul_kleeneLE_mul_left x (one_le_kstar b)
  · calc
      a * (x * b⋆) = (a * x) * b⋆ := by rw [mul_assoc]
      _ ≤ₖ (x * b) * b⋆ := mul_kleeneLE_mul_right h (b⋆)
      _ = x * (b * b⋆) := by rw [mul_assoc]
      _ ≤ₖ x * b⋆ := mul_kleeneLE_mul_left x (mul_kstar_le_kstar b)

/-- Right simulation / bisimulation inequality: `x * b ≤ₖ a * x → x * b⋆ ≤ₖ a⋆ * x`. -/
theorem kstar_bisim_right_le {a b x : K} (h : x * b ≤ₖ a * x) : x * b⋆ ≤ₖ a⋆ * x := by
  apply KleeneAlg.star_ind_right
  refine add_kleeneLE ?_ ?_
  · calc
      x = 1 * x := (one_mul x).symm
      _ ≤ₖ a⋆ * x := mul_kleeneLE_mul_right (one_le_kstar a) x
  · calc
      (a⋆ * x) * b = a⋆ * (x * b) := by rw [mul_assoc]
      _ ≤ₖ a⋆ * (a * x) := mul_kleeneLE_mul_left (a⋆) h
      _ = (a⋆ * a) * x := by rw [mul_assoc]
      _ ≤ₖ a⋆ * x := mul_kleeneLE_mul_right (kstar_mul_le_kstar a) x

/-- Equational bisimulation rule: `a * x = x * b → a⋆ * x = x * b⋆`. -/
theorem kstar_bisim {a b x : K} (h : a * x = x * b) : a⋆ * x = x * b⋆ :=
  kleeneLE_antisymm (kstar_bisim_le (h ▸ kleeneLE_refl _))
                    (kstar_bisim_right_le (h.symm ▸ kleeneLE_refl _))

/-- If `a ≤ₖ 1`, then `a⋆ = 1`. -/
theorem kstar_eq_one_of_le_one {a : K} (ha : a ≤ₖ 1) : a⋆ = 1 := by
  refine kleeneLE_antisymm ?_ (one_le_kstar a)
  calc
    a⋆ ≤ₖ (1 : K)⋆ := kstar_mono ha
    _ = 1 := kstar_one

end KleeneCalculus

/-! ## Section 2: Kleene Algebra with Tests (`KAT`) -/

/-- Signature of Boolean test operations on a test carrier `B`. -/
class TestOps (B : Type v) where
  -- False test `0`.
  tZero : B
  -- True test `1`.
  tOne : B
  -- Test disjunction `b + c`.
  tAdd : B → B → B
  -- Test conjunction `b · c`.
  tMul : B → B → B
  -- Test negation `¬b`.
  tNot : B → B

/-- Canonical Boolean test operations on subsets `Set S`. -/
instance {S : Type u} : TestOps (Set S) where
  tZero := ∅
  tOne := Set.univ
  tAdd P Q := P ∪ Q
  tMul P Q := P ∩ Q
  tNot P := Pᶜ

/-- Kozen's (1997) Kleene algebra with tests (`KAT`): a Kleene algebra `K` together with a
test sort `B` equipped with Boolean operations `TestOps B` embedded into `K` via
`testEmb : B → K`.

All Boolean test laws are enforced via `testEmb`, allowing both semantic models (`RelKAT`,
`GSKAT`) and the free syntactic quotient (`KATQuot`) to instantiate `KAT` directly without
circularity. -/
class KAT (K : Type u) (B : Type v) [Semiring K] [KleeneAlg K] [TestOps B] where
  -- Embedding of tests into the Kleene algebra carrier `K`.
  testEmb : B → K
  -- Embedding preserves `0`.
  emb_zero : testEmb TestOps.tZero = 0
  -- Embedding preserves `1`.
  emb_one : testEmb TestOps.tOne = 1
  -- Embedding preserves disjunction (`+`).
  emb_add : ∀ b c : B, testEmb (TestOps.tAdd b c) = testEmb b + testEmb c
  -- Embedding preserves conjunction (`*`).
  emb_mul : ∀ b c : B, testEmb (TestOps.tMul b c) = testEmb b * testEmb c
  -- Every test lies below `1`.
  emb_le_one : ∀ b : B, testEmb b ≤ₖ 1
  -- Test multiplication is idempotent: `b · b = b`.
  emb_mul_self : ∀ b : B, testEmb b * testEmb b = testEmb b
  -- Test multiplication is commutative: `b · c = c · b`.
  emb_mul_comm : ∀ b c : B, testEmb b * testEmb c = testEmb c * testEmb b
  -- Law of excluded middle on tests: `b + ¬b = 1`.
  emb_add_not : ∀ b : B, testEmb b + testEmb (TestOps.tNot b) = 1
  -- Law of non-contradiction on tests: `b · ¬b = 0`.
  emb_mul_not : ∀ b : B, testEmb b * testEmb (TestOps.tNot b) = 0

/-- Shorthand for embedding a test `b : B` into a `KAT` carrier `K`. -/
abbrev tEmb {K : Type u} {B : Type v} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (b : B) : K :=
  KAT.testEmb (K := K) b

section KATCalculus

variable {K : Type u} {B : Type v} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]

/-- `¬b + b = 1` in any `KAT`. -/
theorem emb_not_add_self (b : B) : tEmb (K := K) (TestOps.tNot b) + tEmb b = 1 := by
  rw [add_comm, KAT.emb_add_not]

/-- `¬b * b = 0` in any `KAT`. -/
theorem emb_not_mul_self (b : B) : tEmb (K := K) (TestOps.tNot b) * tEmb b = 0 := by
  rw [KAT.emb_mul_comm, KAT.emb_mul_not]

/-- Uniqueness of Boolean complements in a `KAT`: if `b + x = 1` and `b * x = 0` for a test `x`,
then `x = ¬b`. -/
theorem emb_compl_unique {b x : B} (hadd : tEmb (K := K) b + tEmb x = 1)
    (hmul : tEmb (K := K) b * tEmb x = 0) :
    tEmb (K := K) x = tEmb (TestOps.tNot b) := by
  calc
    tEmb (K := K) x = 1 * tEmb x := (one_mul _).symm
    _ = (tEmb b + tEmb (TestOps.tNot b)) * tEmb x := by rw [KAT.emb_add_not]
    _ = tEmb b * tEmb x + tEmb (TestOps.tNot b) * tEmb x := right_distrib _ _ _
    _ = 0 + tEmb (TestOps.tNot b) * tEmb x := by rw [hmul]
    _ = tEmb (TestOps.tNot b) * tEmb x := zero_add _
    _ = tEmb (TestOps.tNot b) * tEmb b + tEmb (TestOps.tNot b) * tEmb x := by
      rw [emb_not_mul_self, zero_add]
    _ = tEmb (TestOps.tNot b) * (tEmb b + tEmb x) := (left_distrib _ _ _).symm
    _ = tEmb (TestOps.tNot b) * 1 := by rw [hadd]
    _ = tEmb (TestOps.tNot b) := mul_one _

/-- Double negation on tests: `¬(¬b) = b`. -/
theorem emb_not_not (b : B) : tEmb (K := K) (TestOps.tNot (TestOps.tNot b)) = tEmb b :=
  (emb_compl_unique (emb_not_add_self b) (emb_not_mul_self b)).symm

/-- Negation of `0` is `1`. -/
theorem emb_not_zero : tEmb (K := K) (TestOps.tNot (TestOps.tZero : B)) = 1 := by
  have h := KAT.emb_add_not (K := K) (TestOps.tZero : B)
  rw [KAT.emb_zero, zero_add] at h
  exact h

/-- Negation of `1` is `0`. -/
theorem emb_not_one : tEmb (K := K) (TestOps.tNot (TestOps.tOne : B)) = 0 := by
  have h := KAT.emb_mul_not (K := K) (TestOps.tOne : B)
  rw [KAT.emb_one, one_mul] at h
  exact h

/-- De Morgan law: `¬(b + c) = ¬b · ¬c`. -/
theorem emb_not_add (b c : B) :
    tEmb (K := K) (TestOps.tNot (TestOps.tAdd b c)) =
      tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c) := by
  dsimp only [tEmb]
  rw [← KAT.emb_mul]
  symm
  apply emb_compl_unique
  · dsimp only [tEmb]
    rw [KAT.emb_add, KAT.emb_mul]
    have habs : tEmb (K := K) c * tEmb b + tEmb b = tEmb b := by
      calc
        tEmb (K := K) c * tEmb b ≤ₖ 1 * tEmb b := mul_kleeneLE_mul_right (KAT.emb_le_one c) _
        _ = tEmb b := one_mul _
    calc
      tEmb (K := K) b + tEmb c + tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)
          = tEmb b + (tEmb c * 1 + tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)) := by
            rw [mul_one, add_assoc]
      _ = tEmb b + (tEmb c * (tEmb b + tEmb (TestOps.tNot b)) +
            tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)) := by rw [KAT.emb_add_not]
      _ = (tEmb b + tEmb c * tEmb b) +
            (tEmb c * tEmb (TestOps.tNot b) + tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)) := by
            rw [left_distrib]; ac_rfl
      _ = tEmb b + tEmb (TestOps.tNot b) * (tEmb c + tEmb (TestOps.tNot c)) := by
            rw [add_comm (tEmb (K := K) b) (tEmb c * tEmb b), habs,
                KAT.emb_mul_comm c (TestOps.tNot b), ← left_distrib]
      _ = tEmb b + tEmb (TestOps.tNot b) * 1 := by rw [KAT.emb_add_not]
      _ = 1 := by rw [mul_one, KAT.emb_add_not]
  · dsimp only [tEmb]
    rw [KAT.emb_add, KAT.emb_mul, right_distrib]
    have h1 : tEmb (K := K) b * (tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)) = 0 := by
      rw [← mul_assoc, KAT.emb_mul_not, zero_mul]
    have h2 : tEmb (K := K) c * (tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)) = 0 := by
      rw [← mul_assoc, KAT.emb_mul_comm c (TestOps.tNot b), mul_assoc, KAT.emb_mul_not, mul_zero]
    rw [h1, h2, add_zero]

/-- De Morgan law: `¬(b · c) = ¬b + ¬c`. -/
theorem emb_not_mul (b c : B) :
    tEmb (K := K) (TestOps.tNot (TestOps.tMul b c)) =
      tEmb (TestOps.tNot b) + tEmb (TestOps.tNot c) := by
  dsimp only [tEmb]
  rw [← KAT.emb_add]
  symm
  apply emb_compl_unique
  · dsimp only [tEmb]
    rw [KAT.emb_mul, KAT.emb_add]
    have h1 : tEmb (K := K) b * tEmb c + tEmb (TestOps.tNot c) =
        tEmb b + tEmb (TestOps.tNot c) := by
      refine kleeneLE_antisymm ?_ ?_
      · refine add_kleeneLE_add ?_ (kleeneLE_refl _)
        calc
          tEmb (K := K) b * tEmb c ≤ₖ tEmb b * 1 := mul_kleeneLE_mul_left _ (KAT.emb_le_one c)
          _ = tEmb b := mul_one _
      · refine add_kleeneLE ?_ (kleeneLE_add_right _ _)
        calc
          tEmb (K := K) b = tEmb b * (tEmb c + tEmb (TestOps.tNot c)) := by
            rw [KAT.emb_add_not, mul_one]
          _ = tEmb b * tEmb c + tEmb b * tEmb (TestOps.tNot c) := left_distrib _ _ _
          _ ≤ₖ tEmb b * tEmb c + 1 * tEmb (TestOps.tNot c) :=
            add_kleeneLE_add (kleeneLE_refl _) (mul_kleeneLE_mul_right (KAT.emb_le_one b) _)
          _ = tEmb b * tEmb c + tEmb (TestOps.tNot c) := by rw [one_mul]
    calc
      tEmb (K := K) b * tEmb c + (tEmb (TestOps.tNot b) + tEmb (TestOps.tNot c))
          = (tEmb b * tEmb c + tEmb (TestOps.tNot c)) + tEmb (TestOps.tNot b) := by ac_rfl
      _ = (tEmb b + tEmb (TestOps.tNot c)) + tEmb (TestOps.tNot b) := by rw [h1]
      _ = (tEmb b + tEmb (TestOps.tNot b)) + tEmb (TestOps.tNot c) := by ac_rfl
      _ = 1 + tEmb (TestOps.tNot c) := by rw [KAT.emb_add_not]
      _ = 1 := by
          rw [add_comm]
          exact KAT.emb_le_one (TestOps.tNot c)
  · dsimp only [tEmb]
    rw [KAT.emb_mul, KAT.emb_add, left_distrib]
    have h1 : tEmb (K := K) b * tEmb c * tEmb (TestOps.tNot b) = 0 := by
      rw [KAT.emb_mul_comm b c, mul_assoc, KAT.emb_mul_not, mul_zero]
    have h2 : tEmb (K := K) b * tEmb c * tEmb (TestOps.tNot c) = 0 := by
      rw [mul_assoc, KAT.emb_mul_not, mul_zero]
    rw [h1, h2, add_zero]

/-- Kleene star of any test equals `1`: `b⋆ = 1`. -/
theorem emb_kstar (b : B) : (tEmb (K := K) b)⋆ = 1 :=
  kstar_eq_one_of_le_one (KAT.emb_le_one b)

/-- Product of two tests is bounded by the left factor: `b · c ≤ₖ b`. -/
theorem emb_mul_le_left (b c : B) : tEmb (K := K) b * tEmb c ≤ₖ tEmb b := by
  calc
    tEmb (K := K) b * tEmb c ≤ₖ tEmb b * 1 := mul_kleeneLE_mul_left _ (KAT.emb_le_one c)
    _ = tEmb b := mul_one _

/-- Product of two tests is bounded by the right factor: `b · c ≤ₖ c`. -/
theorem emb_mul_le_right (b c : B) : tEmb (K := K) b * tEmb c ≤ₖ tEmb c := by
  rw [KAT.emb_mul_comm]
  exact emb_mul_le_left c b

/-- Test order characterization via conjunction: `b ≤ₖ c ↔ b = b · c`. -/
theorem emb_le_iff_mul_eq (b c : B) :
    tEmb (K := K) b ≤ₖ tEmb c ↔ tEmb (K := K) b = tEmb b * tEmb c := by
  constructor
  · intro hbc
    refine kleeneLE_antisymm ?_ (emb_mul_le_left b c)
    calc
      tEmb (K := K) b = tEmb b * tEmb b := (KAT.emb_mul_self b).symm
      _ ≤ₖ tEmb b * tEmb c := mul_kleeneLE_mul_left _ hbc
  · intro heq
    rw [heq]
    exact emb_mul_le_right b c

/-- Test order characterization via complement annihilation: `b ≤ₖ c ↔ b · ¬c = 0`. -/
theorem emb_le_iff_mul_not_eq_zero (b c : B) :
    tEmb (K := K) b ≤ₖ tEmb c ↔ tEmb (K := K) b * tEmb (TestOps.tNot c) = 0 := by
  constructor
  · intro hbc
    rw [emb_le_iff_mul_eq] at hbc
    calc
      tEmb (K := K) b * tEmb (TestOps.tNot c)
          = (tEmb b * tEmb c) * tEmb (TestOps.tNot c) := by rw [← hbc]
      _ = tEmb b * (tEmb c * tEmb (TestOps.tNot c)) := mul_assoc _ _ _
      _ = 0 := by rw [KAT.emb_mul_not, mul_zero]
  · intro hzero
    rw [emb_le_iff_mul_eq]
    calc
      tEmb (K := K) b = tEmb b * 1 := (mul_one _).symm
      _ = tEmb b * (tEmb c + tEmb (TestOps.tNot c)) := by rw [KAT.emb_add_not]
      _ = tEmb b * tEmb c + tEmb b * tEmb (TestOps.tNot c) := left_distrib _ _ _
      _ = tEmb b * tEmb c := by rw [hzero, add_zero]

/-- Contraposition on tests: `b ≤ₖ c ↔ ¬c ≤ₖ ¬b`. -/
theorem emb_le_iff_not_le_not (b c : B) :
    tEmb (K := K) b ≤ₖ tEmb c ↔
      tEmb (K := K) (TestOps.tNot c) ≤ₖ tEmb (TestOps.tNot b) := by
  rw [emb_le_iff_mul_not_eq_zero, emb_le_iff_mul_not_eq_zero, emb_not_not, KAT.emb_mul_comm]

/-- Left multiplication by a test shrinks any element: `b · p ≤ₖ p`. -/
theorem emb_mul_le (b : B) (p : K) : tEmb (K := K) b * p ≤ₖ p := by
  calc
    tEmb (K := K) b * p ≤ₖ 1 * p := mul_kleeneLE_mul_right (KAT.emb_le_one b) p
    _ = p := one_mul p

/-- Right multiplication by a test shrinks any element: `p · b ≤ₖ p`. -/
theorem mul_emb_le (p : K) (b : B) : p * tEmb (K := K) b ≤ₖ p := by
  calc
    p * tEmb (K := K) b ≤ₖ p * 1 := mul_kleeneLE_mul_left p (KAT.emb_le_one b)
    _ = p := mul_one p

/-- Key KAT cancellation lemma: `p * ¬c = 0 ↔ p = p * c`. -/
theorem mul_not_eq_zero_iff (p : K) (c : B) :
    p * tEmb (K := K) (TestOps.tNot c) = 0 ↔ p = p * tEmb c := by
  constructor
  · intro h
    calc
      p = p * 1 := (mul_one p).symm
      _ = p * (tEmb c + tEmb (TestOps.tNot c)) := by rw [KAT.emb_add_not]
      _ = p * tEmb c + p * tEmb (TestOps.tNot c) := left_distrib _ _ _
      _ = p * tEmb c := by rw [h, add_zero]
  · intro h
    calc
      p * tEmb (K := K) (TestOps.tNot c) = (p * tEmb c) * tEmb (TestOps.tNot c) := by rw [← h]
      _ = p * (tEmb c * tEmb (TestOps.tNot c)) := mul_assoc _ _ _
      _ = 0 := by rw [KAT.emb_mul_not, mul_zero]

/-- Symmetric KAT cancellation lemma: `¬b * p = 0 ↔ p = b * p`. -/
theorem not_mul_eq_zero_iff (b : B) (p : K) :
    tEmb (K := K) (TestOps.tNot b) * p = 0 ↔ p = tEmb b * p := by
  constructor
  · intro h
    calc
      p = 1 * p := (one_mul p).symm
      _ = (tEmb b + tEmb (TestOps.tNot b)) * p := by rw [KAT.emb_add_not]
      _ = tEmb b * p + tEmb (TestOps.tNot b) * p := right_distrib _ _ _
      _ = tEmb b * p := by rw [h, add_zero]
  · intro h
    calc
      tEmb (K := K) (TestOps.tNot b) * p = tEmb (TestOps.tNot b) * (tEmb b * p) := by rw [← h]
      _ = (tEmb (TestOps.tNot b) * tEmb b) * p := (mul_assoc _ _ _).symm
      _ = 0 := by rw [emb_not_mul_self, zero_mul]

/-- Test commutation characterization: `p · b = b · p` iff `b · p · ¬b = 0` and `¬b · p · b = 0`. -/
theorem test_comm_iff_annihilates (p : K) (b : B) :
    p * tEmb (K := K) b = tEmb b * p ↔
      tEmb (K := K) b * p * tEmb (TestOps.tNot b) = 0 ∧
      tEmb (K := K) (TestOps.tNot b) * p * tEmb b = 0 := by
  constructor
  · intro hcomm
    constructor
    · calc
        tEmb (K := K) b * p * tEmb (TestOps.tNot b)
            = p * tEmb b * tEmb (TestOps.tNot b) := by rw [hcomm]
        _ = p * (tEmb b * tEmb (TestOps.tNot b)) := mul_assoc _ _ _
        _ = 0 := by rw [KAT.emb_mul_not, mul_zero]
    · calc
        tEmb (K := K) (TestOps.tNot b) * p * tEmb b
            = tEmb (TestOps.tNot b) * (p * tEmb b) := mul_assoc _ _ _
        _ = tEmb (TestOps.tNot b) * (tEmb b * p) := by rw [hcomm]
        _ = (tEmb (TestOps.tNot b) * tEmb b) * p := (mul_assoc _ _ _).symm
        _ = 0 := by rw [emb_not_mul_self, zero_mul]
  · rintro ⟨h1, h2⟩
    have ha : tEmb (K := K) b * p = tEmb b * p * tEmb b :=
      (mul_not_eq_zero_iff (tEmb b * p) b).mp h1
    have hb : p * tEmb (K := K) b = tEmb b * (p * tEmb b) := by
      apply (not_mul_eq_zero_iff b (p * tEmb b)).mp
      rw [← mul_assoc]
      exact h2
    calc
      p * tEmb (K := K) b = tEmb b * (p * tEmb b) := hb
      _ = tEmb b * p * tEmb b := (mul_assoc _ _ _).symm
      _ = tEmb b * p := ha.symm

end KATCalculus

/-! ## Section 3: Canonical Model 1 — Relational KAT (`RelKAT S`) -/

/-- Binary relations on a state space `S`, forming the canonical relational KAT. -/
@[ext]
structure RelKAT (S : Type u) where
  -- Underlying binary relation on states.
  rel : S → S → Prop

namespace RelKAT

variable {S : Type u}

/-- Empty relation `0`. -/
def zero : RelKAT S := ⟨fun _ _ => False⟩

/-- Identity (diagonal) relation `1`. -/
def one : RelKAT S := ⟨fun s t => s = t⟩

/-- Union of binary relations `R₁ + R₂`. -/
def add (R₁ R₂ : RelKAT S) : RelKAT S := ⟨fun s t => R₁.rel s t ∨ R₂.rel s t⟩

/-- Relational composition `R₁ · R₂`. -/
def mul (R₁ R₂ : RelKAT S) : RelKAT S := ⟨fun s t => ∃ u, R₁.rel s u ∧ R₂.rel u t⟩

/-- Reflexive-transitive closure `R⋆`. -/
def star (R : RelKAT S) : RelKAT S := ⟨Relation.ReflTransGen R.rel⟩

/-- Sub-identity test relation `{ (s, s) | s ∈ P }`. -/
def ofPred (P : Set S) : RelKAT S := ⟨fun s t => s = t ∧ s ∈ P⟩

instance : Zero (RelKAT S) := ⟨zero⟩
instance : One (RelKAT S) := ⟨one⟩
instance : Add (RelKAT S) := ⟨add⟩
instance : Mul (RelKAT S) := ⟨mul⟩

instance : Semiring (RelKAT S) where
  add_assoc a b c := by ext s t; exact or_assoc
  zero_add a := by ext s t; change (False ∨ a.rel s t) ↔ a.rel s t; tauto
  add_zero a := by ext s t; change (a.rel s t ∨ False) ↔ a.rel s t; tauto
  add_comm a b := by ext s t; exact or_comm
  nsmul := nsmulRec
  mul_assoc a b c := by
    ext s t
    constructor
    · rintro ⟨u, ⟨v, hsv, hvu⟩, hut⟩
      exact ⟨v, hsv, u, hvu, hut⟩
    · rintro ⟨v, hsv, u, hvu, hut⟩
      exact ⟨u, ⟨v, hsv, hvu⟩, hut⟩
  zero_mul a := by
    ext s t
    change (∃ u, False ∧ a.rel u t) ↔ False
    simp
  mul_zero a := by
    ext s t
    change (∃ u, a.rel s u ∧ False) ↔ False
    simp
  one_mul a := by
    ext s t
    change (∃ u, s = u ∧ a.rel u t) ↔ a.rel s t
    constructor
    · rintro ⟨u, rfl, h⟩; exact h
    · intro h; exact ⟨s, rfl, h⟩
  mul_one a := by
    ext s t
    change (∃ u, a.rel s u ∧ u = t) ↔ a.rel s t
    constructor
    · rintro ⟨u, h, rfl⟩; exact h
    · intro h; exact ⟨t, h, rfl⟩
  left_distrib a b c := by
    ext s t
    change (∃ u, a.rel s u ∧ (b.rel u t ∨ c.rel u t)) ↔
      (∃ u, a.rel s u ∧ b.rel u t) ∨ (∃ u, a.rel s u ∧ c.rel u t)
    constructor
    · rintro ⟨u, ha, hb | hc⟩
      · exact Or.inl ⟨u, ha, hb⟩
      · exact Or.inr ⟨u, ha, hc⟩
    · rintro (⟨u, ha, hb⟩ | ⟨u, ha, hc⟩)
      · exact ⟨u, ha, Or.inl hb⟩
      · exact ⟨u, ha, Or.inr hc⟩
  right_distrib a b c := by
    ext s t
    change (∃ u, (a.rel s u ∨ b.rel s u) ∧ c.rel u t) ↔
      (∃ u, a.rel s u ∧ c.rel u t) ∨ (∃ u, b.rel s u ∧ c.rel u t)
    constructor
    · rintro ⟨u, ha | hb, hc⟩
      · exact Or.inl ⟨u, ha, hc⟩
      · exact Or.inr ⟨u, hb, hc⟩
    · rintro (⟨u, ha, hc⟩ | ⟨u, hb, hc⟩)
      · exact ⟨u, Or.inl ha, hc⟩
      · exact ⟨u, Or.inr hb, hc⟩

/-- Characterization of the Kleene order on `RelKAT S` as relational inclusion. -/
theorem kleeneLE_iff {R₁ R₂ : RelKAT S} :
    R₁ ≤ₖ R₂ ↔ ∀ s t, R₁.rel s t → R₂.rel s t := by
  constructor
  · intro h s t h1
    have := congrArg (fun R : RelKAT S => R.rel s t) h
    exact this.mp (Or.inl h1)
  · intro h
    ext s t
    exact ⟨fun hor => hor.elim (h s t) id, Or.inr⟩

instance : KleeneAlg (RelKAT S) where
  add_idem a := by ext s t; change (a.rel s t ∨ a.rel s t) ↔ a.rel s t; tauto
  kstar := star
  star_unfold_left a := by
    rw [kleeneLE_iff]
    intro s t h
    rcases h with rfl | ⟨u, hsu, hut⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hsu hut
  star_unfold_right a := by
    rw [kleeneLE_iff]
    intro s t h
    rcases h with rfl | ⟨u, hsu, hut⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hsu hut
  star_ind_left a b x h := by
    rw [kleeneLE_iff] at h ⊢
    rintro s t ⟨u, hsu, hut⟩
    exact Relation.ReflTransGen.head_induction_on hsu
      (h u t (Or.inl hut))
      (fun hstep _ ih => h _ _ (Or.inr ⟨_, hstep, ih⟩))
  star_ind_right a b x h := by
    rw [kleeneLE_iff] at h ⊢
    rintro s t ⟨u, hsu, hut⟩
    induction hut with
    | refl => exact h s u (Or.inl hsu)
    | tail _ hstep ih => exact h _ _ (Or.inr ⟨_, ih, hstep⟩)

instance : KAT (RelKAT S) (Set S) where
  testEmb := ofPred
  emb_zero := by ext s t; change (s = t ∧ False) ↔ False; simp
  emb_one := by ext s t; change (s = t ∧ True) ↔ s = t; simp
  emb_add P Q := by
    ext s t
    change (s = t ∧ (s ∈ P ∨ s ∈ Q)) ↔ (s = t ∧ s ∈ P) ∨ (s = t ∧ s ∈ Q)
    tauto
  emb_mul P Q := by
    ext s t
    change (s = t ∧ s ∈ P ∧ s ∈ Q) ↔ ∃ u, (s = u ∧ s ∈ P) ∧ (u = t ∧ u ∈ Q)
    constructor
    · rintro ⟨rfl, hp, hq⟩; exact ⟨s, ⟨rfl, hp⟩, ⟨rfl, hq⟩⟩
    · rintro ⟨u, ⟨rfl, hp⟩, ⟨rfl, hq⟩⟩; exact ⟨rfl, hp, hq⟩
  emb_le_one P := by
    rw [kleeneLE_iff]
    rintro s t ⟨rfl, _⟩
    rfl
  emb_mul_self P := by
    ext s t
    change (∃ u, (s = u ∧ s ∈ P) ∧ (u = t ∧ u ∈ P)) ↔ (s = t ∧ s ∈ P)
    constructor
    · rintro ⟨u, ⟨rfl, hp⟩, ⟨rfl, _⟩⟩; exact ⟨rfl, hp⟩
    · rintro ⟨rfl, hp⟩; exact ⟨s, ⟨rfl, hp⟩, ⟨rfl, hp⟩⟩
  emb_mul_comm P Q := by
    ext s t
    change (∃ u, (s = u ∧ s ∈ P) ∧ (u = t ∧ u ∈ Q)) ↔
      (∃ u, (s = u ∧ s ∈ Q) ∧ (u = t ∧ u ∈ P))
    constructor
    · rintro ⟨u, ⟨rfl, hp⟩, ⟨rfl, hq⟩⟩; exact ⟨s, ⟨rfl, hq⟩, ⟨rfl, hp⟩⟩
    · rintro ⟨u, ⟨rfl, hq⟩, ⟨rfl, hp⟩⟩; exact ⟨s, ⟨rfl, hp⟩, ⟨rfl, hq⟩⟩
  emb_add_not P := by
    ext s t
    change (s = t ∧ s ∈ P) ∨ (s = t ∧ s ∉ P) ↔ s = t
    by_cases hp : s ∈ P <;> simp [hp]
  emb_mul_not P := by
    ext s t
    change (∃ u, (s = u ∧ s ∈ P) ∧ (u = t ∧ u ∉ P)) ↔ False
    constructor
    · rintro ⟨u, ⟨rfl, hp⟩, ⟨rfl, hnp⟩⟩; exact hnp hp
    · exact False.elim

/-- Test embedding into `RelKAT S` is injective. -/
theorem ofPred_injective : Function.Injective (ofPred (S := S)) := by
  intro P Q h
  ext s
  have := congrArg (fun R : RelKAT S => R.rel s s) h
  simpa [ofPred] using this

/-- Relational characterization of the KAT Hoare equation `b · p · ¬c = 0`: every `p`-transition
starting in a state satisfying `b` lands in a state satisfying `c`. -/
theorem hoare_eq_zero_iff (P Q : Set S) (R : RelKAT S) :
    ofPred P * R * ofPred Qᶜ = 0 ↔ ∀ s t, s ∈ P → R.rel s t → t ∈ Q := by
  constructor
  · intro h s t hs hst
    by_contra ht
    have hmem : (ofPred P * R * ofPred Qᶜ).rel s t :=
      ⟨t, ⟨s, ⟨rfl, hs⟩, hst⟩, ⟨rfl, ht⟩⟩
    have := congrArg (fun X : RelKAT S => X.rel s t) h
    exact this.mp hmem
  · intro h
    ext s t
    constructor
    · rintro ⟨u, ⟨v, ⟨rfl, hs⟩, hvu⟩, ⟨rfl, hnu⟩⟩
      exact hnu (h s u hs hvu)
    · exact False.elim

end RelKAT

/-! ## Section 4: Canonical Model 2 — Guarded-String Language KAT (`GSKAT Atom A`) -/

/-- A guarded string `α₀ p₁ α₁ ... pₙ αₙ` over test atoms `Atom` and action letters `A`,
represented canonically by its list of `(atom, action)` transitions `steps` followed by its
final atom `last`. -/
@[ext]
structure GuardedString (Atom : Type u) (A : Type v) where
  -- Sequence of `(preceding atom, action letter)` pairs.
  steps : List (Atom × A)
  -- Final test atom at the right end of the guarded string.
  last : Atom
  deriving DecidableEq, Repr

namespace GuardedString

variable {Atom : Type u} {A : Type v}

/-- First (leftmost) test atom of a guarded string. -/
def first (gs : GuardedString Atom A) : Atom :=
  match gs.steps with
  | [] => gs.last
  | (α, _) :: _ => α

/-- Single-atom guarded string `α` (zero actions). -/
def ofAtom (α : Atom) : GuardedString Atom A :=
  ⟨[], α⟩

/-- Single-step guarded string `α p β`. -/
def ofStep (α : Atom) (p : A) (β : Atom) : GuardedString Atom A :=
  ⟨[(α, p)], β⟩

/-- First atom of `ofAtom α` is `α`. -/
@[simp] theorem first_ofAtom (α : Atom) : (ofAtom (A := A) α).first = α := rfl

/-- Last atom of `ofAtom α` is `α`. -/
@[simp] theorem last_ofAtom (α : Atom) : (ofAtom (A := A) α).last = α := rfl

/-- First atom of `ofStep α p β` is `α`. -/
@[simp] theorem first_ofStep (α : Atom) (p : A) (β : Atom) : (ofStep α p β).first = α := rfl

/-- Last atom of `ofStep α p β` is `β`. -/
@[simp] theorem last_ofStep (α : Atom) (p : A) (β : Atom) : (ofStep α p β).last = β := rfl

/-- First atom of the coalesced concatenation `⟨x.steps ++ y.steps, y.last⟩` when
`x.last = y.first`. -/
theorem first_append {x y : GuardedString Atom A} (h : x.last = y.first) :
    (GuardedString.mk (x.steps ++ y.steps) y.last).first = x.first := by
  cases hx : x.steps with
  | nil =>
    simp only [first, hx, List.nil_append] at h ⊢
    exact h.symm
  | cons hd tl =>
    simp [first, hx]

/-- Partial coalesced product `x ⋄ y` of guarded strings, defined iff `x.last = y.first`. -/
def coalesce? [DecidableEq Atom] (x y : GuardedString Atom A) :
    Option (GuardedString Atom A) :=
  if x.last = y.first then some ⟨x.steps ++ y.steps, y.last⟩ else none

/-- Coalesced product returns `some z` iff `x.last = y.first` and
`z = ⟨x.steps ++ y.steps, y.last⟩`. -/
theorem coalesce?_eq_some [DecidableEq Atom] {x y z : GuardedString Atom A} :
    coalesce? x y = some z ↔ x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩ := by
  unfold coalesce?
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- Associativity of partial coalesced product `⋄`. -/
theorem coalesce?_assoc [DecidableEq Atom] (x y z : GuardedString Atom A) :
    (coalesce? x y).bind (fun xy => coalesce? xy z) =
      (coalesce? y z).bind (fun yz => coalesce? x yz) := by
  unfold coalesce?
  split_ifs with hxy hyz
  · have h1 : (GuardedString.mk (y.steps ++ z.steps) z.last).first = y.first :=
      first_append hyz
    simp [hxy, hyz, h1, List.append_assoc]
  · simp [hyz]
  · rename_i hyz
    have h1 : (GuardedString.mk (y.steps ++ z.steps) z.last).first = y.first :=
      first_append hyz
    simp [hxy, h1]
  · rfl

end GuardedString

/-- Guarded-string language KAT over atoms `Atom` and actions `A` (Kozen & Smith 1996). -/
@[ext]
structure GSKAT (Atom : Type u) (A : Type v) where
  -- Set of guarded strings in the language.
  carrier : Set (GuardedString Atom A)

namespace GSKAT

variable {Atom : Type u} {A : Type v}

/-- Empty guarded-string language `0`. -/
def zero : GSKAT Atom A := ⟨∅⟩

/-- Unit guarded-string language `1 = { α | α : Atom }`. -/
def one : GSKAT Atom A := ⟨{ gs | gs.steps = [] }⟩

/-- Union of guarded-string languages `L₁ + L₂`. -/
def add (L₁ L₂ : GSKAT Atom A) : GSKAT Atom A := ⟨L₁.carrier ∪ L₂.carrier⟩

/-- Coalesced product of guarded-string languages `L₁ ⋄ L₂`. -/
def mul (L₁ L₂ : GSKAT Atom A) : GSKAT Atom A :=
  ⟨{ z | ∃ x ∈ L₁.carrier, ∃ y ∈ L₂.carrier,
      x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩ }⟩

/-- Single-atom test language `{ α | α ∈ P }`. -/
def ofPred (P : Set Atom) : GSKAT Atom A :=
  ⟨{ gs | gs.steps = [] ∧ gs.last ∈ P }⟩

/-- Guarded-string language of a single action letter `p`: `{ α p β | α, β : Atom }`. -/
def act (p : A) : GSKAT Atom A :=
  ⟨{ gs | ∃ α β : Atom, gs = GuardedString.ofStep α p β }⟩

instance : Zero (GSKAT Atom A) := ⟨zero⟩
instance : One (GSKAT Atom A) := ⟨one⟩
instance : Add (GSKAT Atom A) := ⟨add⟩
instance : Mul (GSKAT Atom A) := ⟨mul⟩

/-- `n`-fold coalesced power of a guarded-string language. -/
def pow (L : GSKAT Atom A) : ℕ → GSKAT Atom A
  | 0 => 1
  | n + 1 => L * pow L n

/-- Kleene star of a guarded-string language: `L⋆ = ⋃ n, L^n`. -/
def star (L : GSKAT Atom A) : GSKAT Atom A :=
  ⟨⋃ n : ℕ, (pow L n).carrier⟩

instance : Semiring (GSKAT Atom A) where
  add_assoc a b c := by ext z; exact or_assoc
  zero_add a := by ext z; change (False ∨ z ∈ a.carrier) ↔ z ∈ a.carrier; tauto
  add_zero a := by ext z; change (z ∈ a.carrier ∨ False) ↔ z ∈ a.carrier; tauto
  add_comm a b := by ext z; exact or_comm
  nsmul := nsmulRec
  mul_assoc a b c := by
    ext z
    constructor
    · rintro ⟨xy, ⟨x, hx, y, hy, hxy, rfl⟩, w, hw, hxyw, rfl⟩
      have hyw : y.last = w.first := hxyw
      refine ⟨x, hx, ⟨y.steps ++ w.steps, w.last⟩, ⟨y, hy, w, hw, hyw, rfl⟩, ?_, ?_⟩
      · rw [GuardedString.first_append (x := y) (y := w) hyw]; exact hxy
      · simp [List.append_assoc]
    · rintro ⟨x, hx, yw, ⟨y, hy, w, hw, hyw, rfl⟩, hxyw, rfl⟩
      rw [GuardedString.first_append (x := y) (y := w) hyw] at hxyw
      refine ⟨⟨x.steps ++ y.steps, y.last⟩, ⟨x, hx, y, hy, hxyw, rfl⟩, w, hw, hyw, ?_⟩
      simp [List.append_assoc]
  zero_mul a := by
    ext z
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · exact False.elim
  mul_zero a := by
    ext z
    constructor
    · rintro ⟨_, _, _, hy, _⟩; exact hy
    · exact False.elim
  one_mul a := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      cases x with
      | mk xs xl =>
        change xs = [] at hx
        subst hx
        simpa using hy
    · intro hz
      exact ⟨GuardedString.ofAtom z.first, rfl, z, hz, rfl, by cases z; rfl⟩
  mul_one a := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      cases y with
      | mk ys yl =>
        change ys = [] at hy
        subst hy
        change x.last = yl at hxy
        cases x with
        | mk xs xl =>
          simp only at hxy
          subst hxy
          simpa using hx
    · intro hz
      exact ⟨z, hz, GuardedString.ofAtom z.last, rfl, rfl, by cases z; simp [GuardedString.ofAtom]⟩
  left_distrib a b c := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy | hy, hxy, rfl⟩
      · exact Or.inl ⟨x, hx, y, hy, hxy, rfl⟩
      · exact Or.inr ⟨x, hx, y, hy, hxy, rfl⟩
    · rintro (⟨x, hx, y, hy, hxy, rfl⟩ | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact ⟨x, hx, y, Or.inl hy, hxy, rfl⟩
      · exact ⟨x, hx, y, Or.inr hy, hxy, rfl⟩
  right_distrib a b c := by
    ext z
    constructor
    · rintro ⟨x, hx | hx, y, hy, hxy, rfl⟩
      · exact Or.inl ⟨x, hx, y, hy, hxy, rfl⟩
      · exact Or.inr ⟨x, hx, y, hy, hxy, rfl⟩
    · rintro (⟨x, hx, y, hy, hxy, rfl⟩ | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact ⟨x, Or.inl hx, y, hy, hxy, rfl⟩
      · exact ⟨x, Or.inr hx, y, hy, hxy, rfl⟩

/-- Characterization of the Kleene order on `GSKAT` as language inclusion. -/
theorem kleeneLE_iff {L₁ L₂ : GSKAT Atom A} :
    L₁ ≤ₖ L₂ ↔ L₁.carrier ⊆ L₂.carrier := by
  constructor
  · intro h z hz
    have := congrArg (fun L : GSKAT Atom A => z ∈ L.carrier) h
    exact this.mp (Or.inl hz)
  · intro h
    ext z
    exact ⟨fun hor => hor.elim (fun hz => h hz) id, Or.inr⟩

/-- Right step of coalesced power: `L^n * L = L^(n + 1)`. -/
theorem pow_mul_self (L : GSKAT Atom A) (n : ℕ) : pow L n * L = pow L (n + 1) := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    calc
      pow L (n + 1) * L = L * (pow L n * L) := by simp [pow, mul_assoc]
      _ = L * pow L (n + 1) := by rw [ih]
      _ = pow L (n + 2) := rfl

instance : KleeneAlg (GSKAT Atom A) where
  add_idem a := by ext z; change (z ∈ a.carrier ∨ z ∈ a.carrier) ↔ z ∈ a.carrier; tauto
  kstar := star
  star_unfold_left a := by
    rw [kleeneLE_iff]
    rintro z (hz | ⟨x, hx, y, hy, hxy, rfl⟩)
    · exact Set.mem_iUnion.mpr ⟨0, hz⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨n + 1, ⟨x, hx, y, hn, hxy, rfl⟩⟩
  star_unfold_right a := by
    rw [kleeneLE_iff]
    rintro z (hz | ⟨x, hx, y, hy, hxy, rfl⟩)
    · exact Set.mem_iUnion.mpr ⟨0, hz⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [← pow_mul_self]
      exact ⟨x, hn, y, hy, hxy, rfl⟩
  star_ind_left a b x h := by
    rw [kleeneLE_iff] at h ⊢
    rintro z ⟨u, hu, v, hv, huv, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    have hstep : ∀ m w, w ∈ (pow a m * b).carrier → w ∈ x.carrier := by
      intro m
      induction m with
      | zero =>
        intro w hw
        rw [pow, one_mul] at hw
        exact h (Or.inl hw)
      | succ m ih =>
        intro w hw
        rw [pow, mul_assoc] at hw
        obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hw
        exact h (Or.inr ⟨p, hp, q, ih q hq, hpq, rfl⟩)
    exact hstep n _ ⟨u, hn, v, hv, huv, rfl⟩
  star_ind_right a b x h := by
    rw [kleeneLE_iff] at h ⊢
    rintro z ⟨u, hu, v, hv, huv, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    have hstep : ∀ m w, w ∈ (b * pow a m).carrier → w ∈ x.carrier := by
      intro m
      induction m with
      | zero =>
        intro w hw
        rw [pow, mul_one] at hw
        exact h (Or.inl hw)
      | succ m ih =>
        intro w hw
        rw [← pow_mul_self, ← mul_assoc] at hw
        obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hw
        exact h (Or.inr ⟨p, ih p hp, q, hq, hpq, rfl⟩)
    exact hstep n _ ⟨u, hu, v, hn, huv, rfl⟩

instance : KAT (GSKAT Atom A) (Set Atom) where
  testEmb := ofPred
  emb_zero := by ext gs; change (gs.steps = [] ∧ False) ↔ False; simp
  emb_one := by ext gs; change (gs.steps = [] ∧ True) ↔ gs.steps = []; simp
  emb_add P Q := by
    ext gs
    change (gs.steps = [] ∧ (gs.last ∈ P ∨ gs.last ∈ Q)) ↔
      (gs.steps = [] ∧ gs.last ∈ P) ∨ (gs.steps = [] ∧ gs.last ∈ Q)
    tauto
  emb_mul P Q := by
    ext gs
    constructor
    · rintro ⟨hs, hp, hq⟩
      exact ⟨gs, ⟨hs, hp⟩, gs, ⟨hs, hq⟩, by simp [GuardedString.first, hs],
             by cases gs; simp_all⟩
    · rintro ⟨x, ⟨hxs, hxp⟩, y, ⟨hys, hyq⟩, hxy, rfl⟩
      cases x with
      | mk xs xl =>
        cases y with
        | mk ys yl =>
          simp only at hxs hys
          subst hxs; subst hys
          change xl = yl at hxy
          subst hxy
          exact ⟨rfl, hxp, hyq⟩
  emb_le_one P := by
    rw [kleeneLE_iff]
    rintro gs ⟨hs, _⟩
    exact hs
  emb_mul_self P := by
    ext gs
    constructor
    · rintro ⟨x, ⟨hxs, hxp⟩, y, ⟨hys, _⟩, hxy, rfl⟩
      cases x; cases y; simp only at hxs hys; subst hxs; subst hys
      change _ = _ at hxy; subst hxy
      exact ⟨rfl, hxp⟩
    · rintro ⟨hs, hp⟩
      exact ⟨gs, ⟨hs, hp⟩, gs, ⟨hs, hp⟩, by simp [GuardedString.first, hs],
             by cases gs; simp_all⟩
  emb_mul_comm P Q := by
    ext gs
    constructor
    · rintro ⟨x, ⟨hxs, hxp⟩, y, ⟨hys, hyq⟩, hxy, rfl⟩
      cases x; cases y; simp only at hxs hys; subst hxs; subst hys
      change _ = _ at hxy; subst hxy
      exact ⟨GuardedString.ofAtom _, ⟨rfl, hyq⟩, GuardedString.ofAtom _, ⟨rfl, hxp⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hxs, hxq⟩, y, ⟨hys, hyp⟩, hxy, rfl⟩
      cases x; cases y; simp only at hxs hys; subst hxs; subst hys
      change _ = _ at hxy; subst hxy
      exact ⟨GuardedString.ofAtom _, ⟨rfl, hyp⟩, GuardedString.ofAtom _, ⟨rfl, hxq⟩, rfl, rfl⟩
  emb_add_not P := by
    ext gs
    change (gs.steps = [] ∧ gs.last ∈ P) ∨ (gs.steps = [] ∧ gs.last ∉ P) ↔ gs.steps = []
    by_cases hp : gs.last ∈ P <;> simp [hp]
  emb_mul_not P := by
    ext gs
    constructor
    · rintro ⟨x, ⟨hxs, hxp⟩, y, ⟨hys, hynp⟩, hxy, rfl⟩
      cases x; cases y; simp only at hxs hys; subst hxs; subst hys
      change _ = _ at hxy; subst hxy
      exact hynp hxp
    · exact False.elim

/-- Test embedding into `GSKAT Atom A` is injective. -/
theorem ofPred_injective : Function.Injective (ofPred (Atom := Atom) (A := A)) := by
  intro P Q h
  ext α
  have := congrArg (fun L : GSKAT Atom A => GuardedString.ofAtom (A := A) α ∈ L.carrier) h
  simpa [ofPred, GuardedString.ofAtom] using this

end GSKAT

/-! ## Section 5: Concrete KAT Syntax, Semantics, and Boolean-Test Normal Form -/

/-- Boolean test expression syntax over primitive test symbols `T`. -/
inductive BExpr (T : Type u) : Type u where
  -- Constant false test `0`.
  | zero : BExpr T
  -- Constant true test `1`.
  | one : BExpr T
  -- Primitive test symbol `t ∈ T`.
  | var : T → BExpr T
  -- Disjunction `b₁ + b₂`.
  | add : BExpr T → BExpr T → BExpr T
  -- Conjunction `b₁ · b₂`.
  | mul : BExpr T → BExpr T → BExpr T
  -- Boolean negation `¬b`.
  | neg : BExpr T → BExpr T
  deriving DecidableEq, Repr

instance {T : Type u} : TestOps (BExpr T) where
  tZero := BExpr.zero
  tOne := BExpr.one
  tAdd := BExpr.add
  tMul := BExpr.mul
  tNot := BExpr.neg

/-- A test atom over primitive test symbols `T` is a Boolean valuation `T → Bool`. -/
abbrev Atom (T : Type u) := T → Bool

namespace BExpr

/-- Truth-table evaluation of a Boolean test expression on an atom `α : Atom T`. -/
def eval {T : Type u} (α : Atom T) : BExpr T → Bool
  | zero => false
  | one => true
  | var t => α t
  | add b₁ b₂ => eval α b₁ || eval α b₂
  | mul b₁ b₂ => eval α b₁ && eval α b₂
  | neg b => !(eval α b)

/-- Interpretation of a Boolean test expression in any test carrier `B` with `[TestOps B]`. -/
def evalB {T : Type u} {B : Type w} [TestOps B] (σT : T → B) : BExpr T → B
  | zero => TestOps.tZero
  | one => TestOps.tOne
  | var t => σT t
  | add b₁ b₂ => TestOps.tAdd (evalB σT b₁) (evalB σT b₂)
  | mul b₁ b₂ => TestOps.tMul (evalB σT b₁) (evalB σT b₂)
  | neg b => TestOps.tNot (evalB σT b)

/-- Embedded interpretation `tEmb (evalB σT b) : K` in any `KAT K B`. -/
def evalK {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (b : BExpr T) : K :=
  tEmb (K := K) (evalB σT b)

/-- Simplification of `evalK` on `zero`. -/
@[simp] theorem evalK_zero {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B] (σT : T → B) :
    evalK (K := K) σT BExpr.zero = 0 :=
  KAT.emb_zero

/-- Simplification of `evalK` on `one`. -/
@[simp] theorem evalK_one {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B] (σT : T → B) :
    evalK (K := K) σT BExpr.one = 1 :=
  KAT.emb_one

/-- Simplification of `evalK` on `add`. -/
@[simp] theorem evalK_add {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B] (σT : T → B) (b₁ b₂ : BExpr T) :
    evalK (K := K) σT (b₁.add b₂) = evalK σT b₁ + evalK σT b₂ :=
  KAT.emb_add _ _

/-- Simplification of `evalK` on `mul`. -/
@[simp] theorem evalK_mul {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B] (σT : T → B) (b₁ b₂ : BExpr T) :
    evalK (K := K) σT (b₁.mul b₂) = evalK σT b₁ * evalK σT b₂ :=
  KAT.emb_mul _ _

/-- Syntactic atom test expression built from a list of primitive tests `ts`. -/
def atomOfList {T : Type u} : List T → Atom T → BExpr T
  | [], _ => BExpr.one
  | t :: ts, α =>
    BExpr.mul (if α t then BExpr.var t else BExpr.neg (BExpr.var t)) (atomOfList ts α)

/-- Evaluation of `atomOfList ts α` on another atom `β` checks agreement on all `t ∈ ts`. -/
theorem eval_atomOfList {T : Type u} (ts : List T) (α β : Atom T) :
    (atomOfList ts α).eval β = true ↔ ∀ t ∈ ts, β t = α t := by
  induction ts with
  | nil => simp [atomOfList, eval]
  | cons t ts ih =>
    simp only [atomOfList, eval, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]
    cases hα : α t <;> cases hβ : β t <;> simp [eval, hβ]

/-- For a complete list `ts` covering `T`, `atomOfList ts α` evaluates to `true` on `β` iff
`β = α`. -/
theorem eval_atomOfList_complete {T : Type u} {ts : List T} (hts : ∀ t : T, t ∈ ts)
    (α β : Atom T) :
    (atomOfList ts α).eval β = true ↔ β = α := by
  rw [eval_atomOfList]
  constructor
  · intro h; funext t; exact h t (hts t)
  · rintro rfl t _; rfl

/-- Syntactic sum of a list of `BExpr`s. -/
def sumList {T : Type u} : List (BExpr T) → BExpr T
  | [] => BExpr.zero
  | b :: bs => BExpr.add b (sumList bs)

/-- Evaluation of `sumList` on an atom `α`. -/
theorem eval_sumList {T : Type u} (bs : List (BExpr T)) (α : Atom T) :
    (sumList bs).eval α = true ↔ ∃ b ∈ bs, b.eval α = true := by
  induction bs with
  | nil => simp [sumList, eval]
  | cons b bs ih =>
    simp [sumList, eval, ih]

/-- `evalK` of `sumList` equals the list sum of `evalK` values. -/
theorem evalK_sumList {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B] (σT : T → B) (bs : List (BExpr T)) :
    evalK (K := K) σT (sumList bs) = (bs.map (evalK (K := K) σT)).sum := by
  induction bs with
  | nil => simp [sumList]
  | cons b bs ih => simp [sumList, ih]

/-- Disjunctive Boolean-test normal form of `b` over a list of primitive tests `ts` and a list
of all atoms `atoms`. -/
def normalForm {T : Type u} (ts : List T) (atoms : List (Atom T)) (b : BExpr T) : BExpr T :=
  sumList ((atoms.filter (fun α => b.eval α)).map (atomOfList ts))

/-- Semantic truth-table preservation of `normalForm` when `ts` and `atoms` are complete. -/
theorem eval_normalForm {T : Type u} {ts : List T} {atoms : List (Atom T)}
    (hts : ∀ t : T, t ∈ ts) (hatoms : ∀ α : Atom T, α ∈ atoms)
    (b : BExpr T) (β : Atom T) :
    (normalForm ts atoms b).eval β = b.eval β := by
  apply Bool.eq_iff_iff.mpr
  rw [normalForm, eval_sumList]
  constructor
  · rintro ⟨e, he, hβ⟩
    simp only [List.mem_map, List.mem_filter] at he
    obtain ⟨α, ⟨_, hbα⟩, rfl⟩ := he
    have hβα : β = α := (eval_atomOfList_complete hts α β).mp hβ
    subst hβα
    exact hbα
  · intro hbβ
    refine ⟨atomOfList ts β, ?_, (eval_atomOfList_complete hts β β).mpr rfl⟩
    simp only [List.mem_map, List.mem_filter]
    exact ⟨β, ⟨hatoms β, hbβ⟩, rfl⟩

/-- Orthogonality of distinct atoms in any `KAT`: if `α t ≠ β t` for some `t ∈ ts`, then
`atomOfList ts α * atomOfList ts β = 0`. -/
theorem evalK_atomOfList_mul_eq_zero {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B] (σT : T → B)
    (ts : List T) {α β : Atom T} (hdiff : ∃ t ∈ ts, α t ≠ β t) :
    evalK (K := K) σT (atomOfList ts α) * evalK σT (atomOfList ts β) = 0 := by
  induction ts with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hdiff
    cases hmem
  | cons t ts ih =>
    simp only [atomOfList, evalK_mul]
    by_cases ht : α t = β t
    · obtain ⟨t', ht', hne⟩ := hdiff
      have ht'mem : t' ∈ ts := by
        rcases List.mem_cons.mp ht' with rfl | hmem
        · exact absurd ht hne
        · exact hmem
      set a₁ : B := evalB σT (if α t then BExpr.var t else BExpr.neg (BExpr.var t))
      set b₁ : B := evalB σT (if β t then BExpr.var t else BExpr.neg (BExpr.var t))
      set a₂ : B := evalB σT (atomOfList ts α)
      set b₂ : B := evalB σT (atomOfList ts β)
      have hsub : tEmb (K := K) a₂ * tEmb b₂ = 0 := ih ⟨t', ht'mem, hne⟩
      change tEmb (K := K) a₁ * tEmb a₂ * (tEmb b₁ * tEmb b₂) = 0
      calc
        tEmb (K := K) a₁ * tEmb a₂ * (tEmb b₁ * tEmb b₂)
            = tEmb a₁ * (tEmb a₂ * tEmb b₁) * tEmb b₂ := by simp [mul_assoc]
        _ = tEmb a₁ * (tEmb b₁ * tEmb a₂) * tEmb b₂ := by rw [KAT.emb_mul_comm a₂ b₁]
        _ = (tEmb a₁ * tEmb b₁) * (tEmb a₂ * tEmb b₂) := by simp [mul_assoc]
        _ = (tEmb a₁ * tEmb b₁) * 0 := by rw [hsub]
        _ = 0 := mul_zero _
    · set a₁ : B := evalB σT (if α t then BExpr.var t else BExpr.neg (BExpr.var t))
      set b₁ : B := evalB σT (if β t then BExpr.var t else BExpr.neg (BExpr.var t))
      set a₂ : B := evalB σT (atomOfList ts α)
      set b₂ : B := evalB σT (atomOfList ts β)
      have hhead : tEmb (K := K) a₁ * tEmb b₁ = 0 := by
        cases hα : α t <;> cases hβ : β t
        · exact absurd (hα.trans hβ.symm) ht
        · simp [a₁, b₁, hα, hβ, evalB, emb_not_mul_self]
        · simp [a₁, b₁, hα, hβ, evalB, KAT.emb_mul_not]
        · exact absurd (hα.trans hβ.symm) ht
      change tEmb (K := K) a₁ * tEmb a₂ * (tEmb b₁ * tEmb b₂) = 0
      calc
        tEmb (K := K) a₁ * tEmb a₂ * (tEmb b₁ * tEmb b₂)
            = tEmb a₁ * (tEmb a₂ * tEmb b₁) * tEmb b₂ := by simp [mul_assoc]
        _ = tEmb a₁ * (tEmb b₁ * tEmb a₂) * tEmb b₂ := by rw [KAT.emb_mul_comm a₂ b₁]
        _ = (tEmb a₁ * tEmb b₁) * (tEmb a₂ * tEmb b₂) := by simp [mul_assoc]
        _ = 0 * (tEmb a₂ * tEmb b₂) := by rw [hhead]
        _ = 0 := zero_mul _

/-- Completeness of atoms in any `KAT`: the sum of `atomOfList ts α` over all atoms `α` equals
`1`. -/
theorem finset_sum_evalK_atomOfList {T : Type u} [Fintype T] [DecidableEq T]
    {K : Type v} {B : Type w} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (ts : List T) :
    (∑ α : Atom T, evalK (K := K) σT (atomOfList ts α)) = 1 := by
  classical
  induction ts with
  | nil =>
    simp only [atomOfList, evalK_one]
    exact finset_sum_const_of_nonempty Finset.univ_nonempty 1
  | cons t l ih =>
    have hpart :
        (∑ α : Atom T, evalK (K := K) σT (atomOfList (t :: l) α)) =
        (∑ α ∈ Finset.univ.filter (fun α : Atom T => α t = true),
          tEmb (K := K) (σT t) * evalK σT (atomOfList l α)) +
        (∑ α ∈ Finset.univ.filter (fun α : Atom T => α t = false),
          tEmb (K := K) (TestOps.tNot (σT t)) * evalK σT (atomOfList l α)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Atom T)))
          (p := fun α : Atom T => α t = true)]
      congr 1
      · apply Finset.sum_congr rfl
        intro α hα
        have ht : α t = true := (Finset.mem_filter.mp hα).2
        simp [atomOfList, ht, evalK, evalB, KAT.emb_mul]
      · apply Finset.sum_congr
        · ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
        · intro α hα
          have ht : α t = false := (Finset.mem_filter.mp hα).2
          simp [atomOfList, ht, evalK, evalB, KAT.emb_mul]
    rw [hpart, ← Finset.mul_sum, ← Finset.mul_sum]
    have htrue :
        tEmb (K := K) (σT t) *
          (∑ α ∈ Finset.univ.filter (fun α : Atom T => α t = true),
            evalK (K := K) σT (atomOfList l α)) =
        tEmb (K := K) (σT t) * (∑ α : Atom T, evalK (K := K) σT (atomOfList l α)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine kleeneLE_antisymm
        (finset_sum_kleeneLE _ _ _ fun α _ =>
          le_finset_sum Finset.univ (fun i => tEmb (K := K) (σT t) * evalK σT (atomOfList l i))
            (Finset.mem_univ α))
        (finset_sum_kleeneLE _ _ _ fun α _ => ?_)
      by_cases hαt : α t = true
      · exact le_finset_sum (Finset.univ.filter (fun γ : Atom T => γ t = true))
          (fun i => tEmb (K := K) (σT t) * evalK σT (atomOfList l i))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hαt⟩)
      · by_cases htl : t ∈ l
        · have hzero : tEmb (K := K) (σT t) * evalK (K := K) σT (atomOfList l α) = 0 := by
            have hfl : α t = false := Bool.eq_false_iff.mpr hαt
            have haux : ∀ m : List T, t ∈ m →
                tEmb (K := K) (σT t) * evalK (K := K) σT (atomOfList m α) = 0 := by
              intro m hm
              induction m with
              | nil => cases hm
              | cons x xs ihx =>
                simp only [atomOfList, evalK_mul]
                rcases List.mem_cons.mp hm with rfl | hxs
                · simp only [hfl, Bool.false_eq_true, ↓reduceIte, evalK, evalB]
                  rw [← mul_assoc, KAT.emb_mul_not, zero_mul]
                · set bx : B := evalB σT
                    (if α x then BExpr.var x else BExpr.neg (BExpr.var x))
                  set bxs : B := evalB σT (atomOfList xs α)
                  have hih : tEmb (K := K) (σT t) * tEmb bxs = 0 := ihx hxs
                  change tEmb (K := K) (σT t) * (tEmb bx * tEmb bxs) = 0
                  calc
                    tEmb (K := K) (σT t) * (tEmb bx * tEmb bxs)
                        = (tEmb (σT t) * tEmb bx) * tEmb bxs := (mul_assoc _ _ _).symm
                    _ = (tEmb bx * tEmb (σT t)) * tEmb bxs := by rw [KAT.emb_mul_comm]
                    _ = tEmb bx * (tEmb (σT t) * tEmb bxs) := mul_assoc _ _ _
                    _ = tEmb bx * 0 := by rw [hih]
                    _ = 0 := mul_zero _
            exact haux l htl
          rw [hzero]
          exact zero_kleeneLE _
        · let α' : Atom T := Function.update α t true
          have hsame : atomOfList l α = atomOfList l α' := by
            have haux : ∀ m : List T, t ∉ m → atomOfList m α = atomOfList m α' := by
              intro m hm
              induction m with
              | nil => rfl
              | cons x xs ihx =>
                have hxt : x ≠ t := fun h => hm (h ▸ List.mem_cons_self)
                have hxs : t ∉ xs := fun h => hm (List.mem_cons_of_mem _ h)
                simp [atomOfList, α', Function.update_of_ne hxt, ihx hxs]
            exact haux l htl
          rw [hsame]
          exact le_finset_sum (Finset.univ.filter (fun γ : Atom T => γ t = true))
            (fun i => tEmb (K := K) (σT t) * evalK σT (atomOfList l i))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ α', by simp [α']⟩)
    have hfalse :
        tEmb (K := K) (TestOps.tNot (σT t)) *
          (∑ α ∈ Finset.univ.filter (fun α : Atom T => α t = false),
            evalK (K := K) σT (atomOfList l α)) =
        tEmb (K := K) (TestOps.tNot (σT t)) *
          (∑ α : Atom T, evalK (K := K) σT (atomOfList l α)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine kleeneLE_antisymm
        (finset_sum_kleeneLE _ _ _ fun α _ =>
          le_finset_sum Finset.univ
            (fun i => tEmb (K := K) (TestOps.tNot (σT t)) * evalK σT (atomOfList l i))
            (Finset.mem_univ α))
        (finset_sum_kleeneLE _ _ _ fun α _ => ?_)
      by_cases hαt : α t = false
      · exact le_finset_sum (Finset.univ.filter (fun γ : Atom T => γ t = false))
          (fun i => tEmb (K := K) (TestOps.tNot (σT t)) * evalK σT (atomOfList l i))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hαt⟩)
      · by_cases htl : t ∈ l
        · have htr : α t = true := Bool.eq_true_of_not_eq_false hαt
          have hzero :
              tEmb (K := K) (TestOps.tNot (σT t)) * evalK (K := K) σT (atomOfList l α) = 0 := by
            have haux : ∀ m : List T, t ∈ m →
                tEmb (K := K) (TestOps.tNot (σT t)) * evalK (K := K) σT (atomOfList m α) = 0 := by
              intro m hm
              induction m with
              | nil => cases hm
              | cons x xs ihx =>
                simp only [atomOfList, evalK_mul]
                rcases List.mem_cons.mp hm with rfl | hxs
                · simp only [htr, ↓reduceIte, evalK, evalB]
                  rw [← mul_assoc, emb_not_mul_self, zero_mul]
                · set bx : B := evalB σT
                    (if α x then BExpr.var x else BExpr.neg (BExpr.var x))
                  set bxs : B := evalB σT (atomOfList xs α)
                  have hih : tEmb (K := K) (TestOps.tNot (σT t)) * tEmb bxs = 0 := ihx hxs
                  change tEmb (K := K) (TestOps.tNot (σT t)) * (tEmb bx * tEmb bxs) = 0
                  calc
                    tEmb (K := K) (TestOps.tNot (σT t)) * (tEmb bx * tEmb bxs)
                        = (tEmb (TestOps.tNot (σT t)) * tEmb bx) * tEmb bxs :=
                          (mul_assoc _ _ _).symm
                    _ = (tEmb bx * tEmb (TestOps.tNot (σT t))) * tEmb bxs := by
                          rw [KAT.emb_mul_comm]
                    _ = tEmb bx * (tEmb (TestOps.tNot (σT t)) * tEmb bxs) := mul_assoc _ _ _
                    _ = tEmb bx * 0 := by rw [hih]
                    _ = 0 := mul_zero _
            exact haux l htl
          rw [hzero]
          exact zero_kleeneLE _
        · let α' : Atom T := Function.update α t false
          have hsame : atomOfList l α = atomOfList l α' := by
            have haux : ∀ m : List T, t ∉ m → atomOfList m α = atomOfList m α' := by
              intro m hm
              induction m with
              | nil => rfl
              | cons x xs ihx =>
                have hxt : x ≠ t := fun h => hm (h ▸ List.mem_cons_self)
                have hxs : t ∉ xs := fun h => hm (List.mem_cons_of_mem _ h)
                simp [atomOfList, α', Function.update_of_ne hxt, ihx hxs]
            exact haux l htl
          rw [hsame]
          exact le_finset_sum (Finset.univ.filter (fun γ : Atom T => γ t = false))
            (fun i => tEmb (K := K) (TestOps.tNot (σT t)) * evalK σT (atomOfList l i))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ α', by simp [α']⟩)
    rw [htrue, hfalse, ih, mul_one, mul_one, KAT.emb_add_not]

/-- Absorption of a Boolean test expression by an atom: in any `KAT`,
`evalK σT b * evalK σT (atomOfList ts α) = if b.eval α then evalK σT (atomOfList ts α) else 0`. -/
theorem evalK_mul_atomOfList {T : Type u} {K : Type v} {B : Type w}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) {ts : List T} (hts : ∀ t : T, t ∈ ts) (b : BExpr T) (α : Atom T) :
    evalK (K := K) σT b * evalK σT (atomOfList ts α) =
      if b.eval α then evalK (K := K) σT (atomOfList ts α) else 0 := by
  induction b with
  | zero => simp [eval]
  | one => simp [eval]
  | var t =>
    have htmem : t ∈ ts := hts t
    simp only [eval]
    by_cases hα : α t = true
    · simp only [hα, ↓reduceIte]
      have haux : ∀ m : List T, t ∈ m →
          evalK (K := K) σT (BExpr.var t) * evalK σT (atomOfList m α) =
            evalK σT (atomOfList m α) := by
        intro m hm
        induction m with
        | nil => cases hm
        | cons x xs ihx =>
          simp only [atomOfList, evalK_mul]
          rcases List.mem_cons.mp hm with rfl | hxs
          · simp only [hα, ↓reduceIte, evalK, evalB]
            rw [← mul_assoc, KAT.emb_mul_self]
          · set bx : B := evalB σT
              (if α x then BExpr.var x else BExpr.neg (BExpr.var x))
            set bxs : B := evalB σT (atomOfList xs α)
            have hih : tEmb (K := K) (σT t) * tEmb bxs = tEmb bxs := ihx hxs
            change tEmb (K := K) (σT t) * (tEmb bx * tEmb bxs) = tEmb bx * tEmb bxs
            calc
              tEmb (K := K) (σT t) * (tEmb bx * tEmb bxs)
                  = (tEmb (σT t) * tEmb bx) * tEmb bxs := (mul_assoc _ _ _).symm
              _ = (tEmb bx * tEmb (σT t)) * tEmb bxs := by rw [KAT.emb_mul_comm]
              _ = tEmb bx * (tEmb (σT t) * tEmb bxs) := mul_assoc _ _ _
              _ = tEmb bx * tEmb bxs := by rw [hih]
      exact haux ts htmem
    · have hαf : α t = false := Bool.eq_false_iff.mpr hα
      simp only [hαf, Bool.false_eq_true, ↓reduceIte]
      have haux : ∀ m : List T, t ∈ m →
          evalK (K := K) σT (BExpr.var t) * evalK σT (atomOfList m α) = 0 := by
        intro m hm
        induction m with
        | nil => cases hm
        | cons x xs ihx =>
          simp only [atomOfList, evalK_mul]
          rcases List.mem_cons.mp hm with rfl | hxs
          · simp only [hαf, Bool.false_eq_true, ↓reduceIte, evalK, evalB]
            rw [← mul_assoc, KAT.emb_mul_not, zero_mul]
          · set bx : B := evalB σT
              (if α x then BExpr.var x else BExpr.neg (BExpr.var x))
            set bxs : B := evalB σT (atomOfList xs α)
            have hih : tEmb (K := K) (σT t) * tEmb bxs = 0 := ihx hxs
            change tEmb (K := K) (σT t) * (tEmb bx * tEmb bxs) = 0
            calc
              tEmb (K := K) (σT t) * (tEmb bx * tEmb bxs)
                  = (tEmb (σT t) * tEmb bx) * tEmb bxs := (mul_assoc _ _ _).symm
              _ = (tEmb bx * tEmb (σT t)) * tEmb bxs := by rw [KAT.emb_mul_comm]
              _ = tEmb bx * (tEmb (σT t) * tEmb bxs) := mul_assoc _ _ _
              _ = tEmb bx * 0 := by rw [hih]
              _ = 0 := mul_zero _
      exact haux ts htmem
  | add b₁ b₂ ih₁ ih₂ =>
    simp only [evalK_add, right_distrib, ih₁, ih₂, eval]
    by_cases h₁ : b₁.eval α = true <;> by_cases h₂ : b₂.eval α = true <;>
      simp [h₁, h₂, KleeneAlg.add_idem]
  | mul b₁ b₂ ih₁ ih₂ =>
    simp only [evalK_mul, mul_assoc, ih₂, eval]
    by_cases h₂ : b₂.eval α = true
    · simp only [h₂, ↓reduceIte, Bool.and_true]
      exact ih₁
    · have h₂f : b₂.eval α = false := Bool.eq_false_iff.mpr h₂
      simp [h₂f]
  | neg b ih =>
    simp only [eval]
    have hsum :
        evalK (K := K) σT b * evalK σT (atomOfList ts α) +
        evalK (K := K) σT (BExpr.neg b) * evalK σT (atomOfList ts α) =
        evalK (K := K) σT (atomOfList ts α) := by
      rw [← right_distrib]
      change (tEmb (K := K) (evalB σT b) + tEmb (TestOps.tNot (evalB σT b))) *
        evalK σT (atomOfList ts α) = evalK σT (atomOfList ts α)
      rw [KAT.emb_add_not, one_mul]
    by_cases hb : b.eval α = true
    · simp only [hb, ↓reduceIte] at ih
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      calc
        evalK (K := K) σT (BExpr.neg b) * evalK σT (atomOfList ts α)
            = evalK σT (BExpr.neg b) * (evalK σT b * evalK σT (atomOfList ts α)) := by
              rw [ih]
        _ = (evalK σT (BExpr.neg b) * evalK σT b) * evalK σT (atomOfList ts α) :=
              (mul_assoc _ _ _).symm
        _ = 0 * evalK σT (atomOfList ts α) := by
              change (tEmb (K := K) (TestOps.tNot (evalB σT b)) * tEmb (evalB σT b)) * _ = _
              rw [emb_not_mul_self]
        _ = 0 := zero_mul _
    · have hbf : b.eval α = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at ih
      rw [ih, zero_add] at hsum
      simp [hbf, hsum]

/-- **Boolean-Test Normal Form Theorem:** In every `KAT`, every Boolean test `b` equals the sum
of all atoms satisfying `b`. -/
theorem evalK_eq_sum_atoms {T : Type u} [Fintype T] [DecidableEq T]
    {K : Type v} {B : Type w} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) {ts : List T} (hts : ∀ t : T, t ∈ ts) (b : BExpr T) :
    evalK (K := K) σT b =
      ∑ α : Atom T, if b.eval α then evalK (K := K) σT (atomOfList ts α) else 0 := by
  calc
    evalK (K := K) σT b = evalK σT b * 1 := (mul_one _).symm
    _ = evalK σT b * ∑ α : Atom T, evalK σT (atomOfList ts α) := by
          rw [finset_sum_evalK_atomOfList σT ts]
    _ = ∑ α : Atom T, evalK σT b * evalK σT (atomOfList ts α) := Finset.mul_sum _ _ _
    _ = ∑ α : Atom T, if b.eval α then evalK σT (atomOfList ts α) else 0 := by
          apply Finset.sum_congr rfl
          intro α _
          exact evalK_mul_atomOfList σT hts b α

/-- Syntactic `normalForm` equals `b` in every `KAT`. -/
theorem evalK_normalForm {T : Type u} [Fintype T] [DecidableEq T]
    {K : Type v} {B : Type w} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) {ts : List T} {atoms : List (Atom T)}
    (hts : ∀ t : T, t ∈ ts) (hatoms : ∀ α : Atom T, α ∈ atoms) (b : BExpr T) :
    evalK (K := K) σT (normalForm ts atoms b) = evalK (K := K) σT b := by
  rw [evalK_eq_sum_atoms σT hts b]
  rw [normalForm, evalK_sumList]
  refine kleeneLE_antisymm ?_ ?_
  · have hlist : ∀ (l : List (Atom T)),
        (∀ α ∈ l, b.eval α = true) →
        (l.map (fun α => evalK (K := K) σT (atomOfList ts α))).sum ≤ₖ
          ∑ α : Atom T, if b.eval α then evalK (K := K) σT (atomOfList ts α) else 0 := by
      intro l hl
      induction l with
      | nil => exact zero_kleeneLE _
      | cons α l ih =>
        simp only [List.map_cons, List.sum_cons]
        refine add_kleeneLE ?_ (ih fun β hβ => hl β (List.mem_cons_of_mem _ hβ))
        have hbα : b.eval α = true := hl α List.mem_cons_self
        have hle := le_finset_sum (Finset.univ : Finset (Atom T))
          (fun γ => if b.eval γ then evalK (K := K) σT (atomOfList ts γ) else 0)
          (Finset.mem_univ α)
        simpa [hbα] using hle
    rw [List.map_map]
    exact hlist _ fun α hα => (List.mem_filter.mp hα).2
  · rw [List.map_map]
    apply finset_sum_kleeneLE
    intro α _
    split_ifs with hbα
    · have hmem : α ∈ atoms.filter (fun γ => b.eval γ) :=
        List.mem_filter.mpr ⟨hatoms α, hbα⟩
      have hlistMem : ∀ (l : List (Atom T)), α ∈ l →
          evalK (K := K) σT (atomOfList ts α) ≤ₖ
            (l.map (fun γ => evalK (K := K) σT (atomOfList ts γ))).sum := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hl with rfl | hxs
          · exact kleeneLE_add_left _ _
          · exact kleeneLE_trans (ih hxs) (kleeneLE_add_right _ _)
      exact hlistMem _ hmem
    · exact zero_kleeneLE _

/-- Two truth-table-equivalent Boolean test expressions have identical value in every `KAT`. -/
theorem evalK_eq_of_eval_eq {T : Type u} [Fintype T] [DecidableEq T]
    {K : Type v} {B : Type w} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) {b₁ b₂ : BExpr T} (h : ∀ α : Atom T, b₁.eval α = b₂.eval α) :
    evalK (K := K) σT b₁ = evalK (K := K) σT b₂ := by
  classical
  let ts : List T := (Finset.univ : Finset T).toList
  have hts : ∀ t : T, t ∈ ts := fun t => Finset.mem_toList.mpr (Finset.mem_univ t)
  rw [evalK_eq_sum_atoms σT hts b₁, evalK_eq_sum_atoms σT hts b₂]
  apply Finset.sum_congr rfl
  intro α _
  rw [h α]

end BExpr

/-- Kleene Algebra with Tests (`KAT`) expression syntax over primitive tests `T` and primitive
actions `A`. -/
inductive KATExpr (T : Type u) (A : Type v) : Type (max u v) where
  -- Empty / failure `0`.
  | zero : KATExpr T A
  -- Skip / identity `1`.
  | one : KATExpr T A
  -- Boolean test expression `b`.
  | test : BExpr T → KATExpr T A
  -- Primitive action `p ∈ A`.
  | act : A → KATExpr T A
  -- Nondeterministic choice `e₁ + e₂`.
  | add : KATExpr T A → KATExpr T A → KATExpr T A
  -- Sequential composition `e₁ · e₂`.
  | mul : KATExpr T A → KATExpr T A → KATExpr T A
  -- Finite iteration `e⋆`.
  | star : KATExpr T A → KATExpr T A
  deriving DecidableEq, Repr

namespace KATExpr

/-- Universal interpretation of a `KATExpr T A` in any `KAT K B`. -/
def evalKAT {T : Type u} {A : Type v} {K : Type w} {B : Type*}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (σA : A → K) : KATExpr T A → K
  | zero => 0
  | one => 1
  | test b => BExpr.evalK (K := K) σT b
  | act p => σA p
  | add e₁ e₂ => evalKAT σT σA e₁ + evalKAT σT σA e₂
  | mul e₁ e₂ => evalKAT σT σA e₁ * evalKAT σT σA e₂
  | star e => (evalKAT σT σA e)⋆

/-- Relational evaluation of a `KATExpr T A` in `RelKAT S`. -/
def relEval {T : Type u} {A : Type v} (S : Type w)
    (ρT : T → Set S) (ρA : A → RelKAT S) (e : KATExpr T A) : RelKAT S :=
  e.evalKAT (K := RelKAT S) ρT ρA

/-- Canonical guarded-string interpretation of a `KATExpr T A` in `GSKAT (Atom T) A`. -/
def gsEval {T : Type u} {A : Type v} (e : KATExpr T A) : GSKAT (Atom T) A :=
  e.evalKAT (K := GSKAT (Atom T) A)
    (fun t => { α : Atom T | α t = true })
    GSKAT.act

/-- Guarded-string language `G(e) ⊆ GuardedString (Atom T) A` of a KAT expression `e`. -/
def gsLang {T : Type u} {A : Type v} (e : KATExpr T A) : Set (GuardedString (Atom T) A) :=
  e.gsEval.carrier

/-- Exact characterization of `BExpr.evalB` in `Set (Atom T)`. -/
theorem gs_evalB_eq {T : Type u} (b : BExpr T) :
    BExpr.evalB (fun t => { α : Atom T | α t = true }) b =
      { α : Atom T | b.eval α = true } := by
  induction b with
  | zero => ext α; simp [BExpr.evalB, BExpr.eval, TestOps.tZero]
  | one => ext α; simp [BExpr.evalB, BExpr.eval, TestOps.tOne]
  | var t => rfl
  | add b₁ b₂ ih₁ ih₂ =>
    ext α
    change α ∈ BExpr.evalB (fun t => { α : Atom T | α t = true }) b₁ ∪
        BExpr.evalB (fun t => { α : Atom T | α t = true }) b₂ ↔ (b₁.eval α || b₂.eval α) = true
    rw [ih₁, ih₂]
    simp [Bool.or_eq_true]
  | mul b₁ b₂ ih₁ ih₂ =>
    ext α
    change α ∈ BExpr.evalB (fun t => { α : Atom T | α t = true }) b₁ ∩
        BExpr.evalB (fun t => { α : Atom T | α t = true }) b₂ ↔ (b₁.eval α && b₂.eval α) = true
    rw [ih₁, ih₂]
    simp [Bool.and_eq_true]
  | neg b ih =>
    ext α
    change α ∉ BExpr.evalB (fun t => { α : Atom T | α t = true }) b ↔ (!(b.eval α)) = true
    rw [ih]
    change ¬(b.eval α = true) ↔ (!(b.eval α)) = true
    cases b.eval α <;> simp

/-- Guarded-string language of `KATExpr.zero`. -/
@[simp] theorem gsLang_zero {T : Type u} {A : Type v} :
    (KATExpr.zero : KATExpr T A).gsLang = ∅ := rfl

/-- Guarded-string language of `KATExpr.one`. -/
@[simp] theorem gsLang_one {T : Type u} {A : Type v} :
    (KATExpr.one : KATExpr T A).gsLang = { gs | gs.steps = [] } := rfl

/-- Guarded-string language of `KATExpr.test b`. -/
theorem gsLang_test {T : Type u} {A : Type v} (b : BExpr T) :
    (KATExpr.test b : KATExpr T A).gsLang =
      { gs | gs.steps = [] ∧ b.eval gs.last = true } := by
  unfold gsLang gsEval evalKAT BExpr.evalK
  rw [gs_evalB_eq]
  rfl

/-- Guarded-string language of `KATExpr.act p`. -/
@[simp] theorem gsLang_act {T : Type u} {A : Type v} (p : A) :
    (KATExpr.act p : KATExpr T A).gsLang =
      { gs | ∃ α β : Atom T, gs = GuardedString.ofStep α p β } := rfl

/-- Guarded-string language of `KATExpr.add e₁ e₂`. -/
@[simp] theorem gsLang_add {T : Type u} {A : Type v} (e₁ e₂ : KATExpr T A) :
    (e₁.add e₂).gsLang = e₁.gsLang ∪ e₂.gsLang := rfl

/-- Guarded-string language of `KATExpr.mul e₁ e₂`. -/
@[simp] theorem gsLang_mul {T : Type u} {A : Type v} (e₁ e₂ : KATExpr T A) :
    (e₁.mul e₂).gsLang =
      { z | ∃ x ∈ e₁.gsLang, ∃ y ∈ e₂.gsLang,
          x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩ } := rfl

/-- Guarded-string language of `KATExpr.star e`. -/
@[simp] theorem gsLang_star {T : Type u} {A : Type v} (e : KATExpr T A) :
    e.star.gsLang = ⋃ n : ℕ, (GSKAT.pow e.gsEval n).carrier := rfl

/-- Functorial renaming of primitive actions in a `KATExpr`. -/
def mapAct {T : Type u} {A₁ A₂ : Type v} (f : A₁ → A₂) : KATExpr T A₁ → KATExpr T A₂
  | zero => zero
  | one => one
  | test b => test b
  | act p => act (f p)
  | add e₁ e₂ => add (mapAct f e₁) (mapAct f e₂)
  | mul e₁ e₂ => mul (mapAct f e₁) (mapAct f e₂)
  | star e => star (mapAct f e)

/-- `evalKAT` commutes with action renaming `mapAct`. -/
theorem evalKAT_mapAct {T : Type u} {A₁ A₂ : Type v} {K : Type w} {B : Type*}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (σA : A₂ → K) (f : A₁ → A₂) (e : KATExpr T A₁) :
    (e.mapAct f).evalKAT σT σA = e.evalKAT σT (σA ∘ f) := by
  induction e with
  | zero => rfl
  | one => rfl
  | test b => rfl
  | act p => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [mapAct, evalKAT, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [mapAct, evalKAT, ih₁, ih₂]
  | star e ih => simp [mapAct, evalKAT, ih]

end KATExpr


/-! ## Section 6: Matrix Kleene Algebras (`FMat Q K`) -/

/-- Square matrices indexed by `Q` over a carrier `K`. -/
@[ext]
structure FMat (Q : Type u) (K : Type v) where
  -- Matrix entry at row `i` and column `j`.
  entry : Q → Q → K

namespace FMat

section SemiringMat

variable {Q : Type u} [Fintype Q] [DecidableEq Q] {K : Type v} [Semiring K]

/-- Zero matrix. -/
def zero : FMat Q K := ⟨fun _ _ => 0⟩

/-- Identity matrix. -/
def one : FMat Q K := ⟨fun i j => if i = j then 1 else 0⟩

/-- Entrywise matrix addition. -/
def add (M N : FMat Q K) : FMat Q K := ⟨fun i j => M.entry i j + N.entry i j⟩

/-- Matrix multiplication. -/
def mul (M N : FMat Q K) : FMat Q K :=
  ⟨fun i j => ∑ k : Q, M.entry i k * N.entry k j⟩

instance : Zero (FMat Q K) := ⟨zero⟩
instance : One (FMat Q K) := ⟨one⟩
instance : Add (FMat Q K) := ⟨add⟩
instance : Mul (FMat Q K) := ⟨mul⟩

/-- Entry of zero matrix. -/
@[simp] theorem zero_entry {Q : Type u} {K : Type v} [Semiring K] (i j : Q) :
    (0 : FMat Q K).entry i j = 0 := rfl

/-- Entry of identity matrix. -/
@[simp] theorem one_entry {Q : Type u} [DecidableEq Q] {K : Type v} [Semiring K] (i j : Q) :
    (1 : FMat Q K).entry i j = if i = j then 1 else 0 := rfl

/-- Entry of matrix sum. -/
@[simp] theorem add_entry {Q : Type u} {K : Type v} [Semiring K] (M N : FMat Q K) (i j : Q) :
    (M + N).entry i j = M.entry i j + N.entry i j := rfl

/-- Entry of matrix product. -/
@[simp] theorem mul_entry {Q : Type u} [Fintype Q] {K : Type v} [Semiring K]
    (M N : FMat Q K) (i j : Q) :
    (M * N).entry i j = ∑ k : Q, M.entry i k * N.entry k j := rfl

instance : Semiring (FMat Q K) where
  add_assoc a b c := by ext i j; exact add_assoc _ _ _
  zero_add a := by ext i j; exact zero_add _
  add_zero a := by ext i j; exact add_zero _
  add_comm a b := by ext i j; exact add_comm _ _
  nsmul := nsmulRec
  mul_assoc a b c := by
    ext i j
    simp only [mul_entry, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  zero_mul a := by ext i j; simp [mul_entry]
  mul_zero a := by ext i j; simp [mul_entry]
  one_mul a := by
    ext i j
    simp [mul_entry]
  mul_one a := by
    ext i j
    simp [mul_entry]
  left_distrib a b c := by
    ext i j
    simp [mul_entry, left_distrib, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext i j
    simp [mul_entry, right_distrib, Finset.sum_add_distrib]

/-- Characterization of `≤ₖ` on `FMat Q K` as entrywise `≤ₖ`. -/
theorem kleeneLE_iff {Q : Type u} {K : Type v} [Semiring K] {M N : FMat Q K} :
    M ≤ₖ N ↔ ∀ i j : Q, M.entry i j ≤ₖ N.entry i j := by
  constructor
  · intro h i j
    exact congrArg (fun X : FMat Q K => X.entry i j) h
  · intro h
    ext i j
    exact h i j

/-- Column matrix repeating a vector `v : Q → K` in every column. -/
def colMat {Q : Type u} {K : Type v} (v : Q → K) : FMat Q K := ⟨fun i _ => v i⟩

/-- Row matrix repeating a vector `v : Q → K` in every row. -/
def rowMat {Q : Type u} {K : Type v} (v : Q → K) : FMat Q K := ⟨fun _ j => v j⟩

/-- Product with `colMat` computes matrix-vector multiplication in every column. -/
@[simp] theorem mul_colMat {Q : Type u} [Fintype Q] {K : Type v} [Semiring K]
    (M : FMat Q K) (v : Q → K) (i j : Q) :
    (M * colMat v).entry i j = ∑ k : Q, M.entry i k * v k := rfl

/-- Product with `rowMat` computes vector-matrix multiplication in every row. -/
@[simp] theorem rowMat_mul {Q : Type u} [Fintype Q] {K : Type v} [Semiring K]
    (v : Q → K) (M : FMat Q K) (i j : Q) :
    (rowMat v * M).entry i j = ∑ k : Q, v k * M.entry k j := rfl

end SemiringMat

section BlockStar

variable {K : Type v} [Semiring K] [KleeneAlg K]

/-- Recursive `1 + n` block-matrix Kleene star on `FMat (Fin n) K` (Kozen 1994). -/
def matStarFin : ∀ {n : ℕ}, FMat (Fin n) K → FMat (Fin n) K
  | 0, _ => ⟨fun i => Fin.elim0 i⟩
  | n + 1, M =>
    let a : K := M.entry 0 0
    let b : Fin n → K := fun j => M.entry 0 j.succ
    let c : Fin n → K := fun i => M.entry i.succ 0
    let d : FMat (Fin n) K := ⟨fun i j => M.entry i.succ j.succ⟩
    let ds : FMat (Fin n) K := matStarFin d
    let bds : Fin n → K := fun j => ∑ k : Fin n, b k * ds.entry k j
    let dsc : Fin n → K := fun i => ∑ k : Fin n, ds.entry i k * c k
    let f : K := (a + ∑ k : Fin n, b k * dsc k)⋆
    ⟨fun i j =>
      Fin.cases
        (Fin.cases f (fun j' => f * bds j') j)
        (fun i' => Fin.cases (dsc i' * f) (fun j' => ds.entry i' j' + dsc i' * f * bds j') j)
        i⟩

/-- Kleene algebra instance on `FMat (Fin n) K` proved by induction on `n`. -/
theorem matStarFin_axioms : ∀ (n : ℕ),
    (∀ M : FMat (Fin n) K, 1 + M * matStarFin M ≤ₖ matStarFin M) ∧
    (∀ M : FMat (Fin n) K, 1 + matStarFin M * M ≤ₖ matStarFin M) ∧
    (∀ M B X : FMat (Fin n) K, B + M * X ≤ₖ X → matStarFin M * B ≤ₖ X) ∧
    (∀ M B X : FMat (Fin n) K, B + X * M ≤ₖ X → B * matStarFin M ≤ₖ X)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro M <;>
      (try intro B X _) <;> rw [kleeneLE_iff] <;> intro i <;> exact Fin.elim0 i
  | n + 1 => by
    obtain ⟨ihUL, ihUR, ihIL, ihIR⟩ := matStarFin_axioms n
    have vec_ind_left : ∀ (d : FMat (Fin n) K) (v y : Fin n → K),
        (∀ i, v i + ∑ k, d.entry i k * y k ≤ₖ y i) →
        ∀ i, (∑ k, (matStarFin d).entry i k * v k) ≤ₖ y i := by
      intro d v y h i
      have hmat : colMat v + d * colMat y ≤ₖ colMat y := by
        rw [kleeneLE_iff]
        intro r _
        exact h r
      have hres := ihIL d (colMat v) (colMat y) hmat
      rw [kleeneLE_iff] at hres
      exact hres i i
    have vec_ind_right : ∀ (d : FMat (Fin n) K) (v y : Fin n → K),
        (∀ j, v j + ∑ k, y k * d.entry k j ≤ₖ y j) →
        ∀ j, (∑ k, v k * (matStarFin d).entry k j) ≤ₖ y j := by
      intro d v y h j
      have hmat : rowMat v + rowMat y * d ≤ₖ rowMat y := by
        rw [kleeneLE_iff]
        intro _ col
        exact h col
      have hres := ihIR d (rowMat v) (rowMat y) hmat
      rw [kleeneLE_iff] at hres
      exact hres j j
    have hsum_comm : ∀ (b c : Fin n → K) (ds : FMat (Fin n) K),
        (∑ k : Fin n, b k * ∑ l : Fin n, ds.entry k l * c l) =
        ∑ l : Fin n, (∑ k : Fin n, b k * ds.entry k l) * c l := by
      intro b c ds
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- star_unfold_left
      intro M
      set a : K := M.entry 0 0
      set b : Fin n → K := fun j => M.entry 0 j.succ
      set c : Fin n → K := fun i => M.entry i.succ 0
      set d : FMat (Fin n) K := ⟨fun i j => M.entry i.succ j.succ⟩
      set ds : FMat (Fin n) K := matStarFin d
      set bds : Fin n → K := fun j => ∑ k : Fin n, b k * ds.entry k j
      set dsc : Fin n → K := fun i => ∑ k : Fin n, ds.entry i k * c k
      set q : K := a + ∑ k : Fin n, b k * dsc k
      set f : K := q⋆
      have hd_ul : ∀ i j, (if i = j then (1 : K) else 0) + ∑ k, d.entry i k * ds.entry k j ≤ₖ
          ds.entry i j := kleeneLE_iff.mp (ihUL d)
      have hdsc : ∀ i, c i + ∑ k, d.entry i k * dsc k ≤ₖ dsc i := by
        intro i
        have h1 : c i = ∑ j : Fin n, (if i = j then (1 : K) else 0) * c j := by simp
        have h2 : (∑ k, d.entry i k * dsc k) =
            ∑ j, (∑ k, d.entry i k * ds.entry k j) * c j := by
          simp only [dsc, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        rw [h1, h2, ← Finset.sum_add_distrib]
        apply finset_sum_kleeneLE_sum
        intro j _
        rw [← right_distrib]
        exact mul_kleeneLE_mul_right (hd_ul i j) (c j)
      rw [kleeneLE_iff]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · -- (0, 0)
          simp only [add_entry, one_entry, ↓reduceIte, mul_entry, Fin.sum_univ_succ, matStarFin]
          change 1 + (a * f + ∑ k : Fin n, b k * (dsc k * f)) ≤ₖ f
          have hrew : a * f + ∑ k : Fin n, b k * (dsc k * f) = q * f := by
            simp only [q, right_distrib, Finset.sum_mul, mul_assoc]
          rw [hrew]
          exact KleeneAlg.star_unfold_left q
        · -- (0, j'+1)
          simp only [add_entry, one_entry, (Fin.succ_ne_zero j').symm, ↓reduceIte, zero_add,
                     mul_entry, Fin.sum_univ_succ, matStarFin]
          change a * (f * bds j') +
              ∑ k : Fin n, b k * (ds.entry k j' + dsc k * f * bds j') ≤ₖ f * bds j'
          have hsplit : (∑ k : Fin n, b k * (ds.entry k j' + dsc k * f * bds j')) =
              bds j' + (∑ k : Fin n, b k * dsc k) * (f * bds j') := by
            simp only [left_distrib, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, bds]
          rw [hsplit]
          calc
            a * (f * bds j') + (bds j' + (∑ k : Fin n, b k * dsc k) * (f * bds j'))
                = (1 + q * f) * bds j' := by
                  simp only [q, right_distrib, one_mul, mul_assoc]
                  ac_rfl
            _ ≤ₖ f * bds j' := mul_kleeneLE_mul_right (KleeneAlg.star_unfold_left q) (bds j')
      · refine Fin.cases ?_ (fun j' => ?_) j
        · -- (i'+1, 0)
          simp only [add_entry, one_entry, Fin.succ_ne_zero, ↓reduceIte, zero_add,
                     mul_entry, Fin.sum_univ_succ, matStarFin]
          change c i' * f + ∑ k : Fin n, d.entry i' k * (dsc k * f) ≤ₖ dsc i' * f
          have hfac : c i' * f + ∑ k : Fin n, d.entry i' k * (dsc k * f) =
              (c i' + ∑ k : Fin n, d.entry i' k * dsc k) * f := by
            simp only [right_distrib, Finset.sum_mul, mul_assoc]
          rw [hfac]
          exact mul_kleeneLE_mul_right (hdsc i') f
        · -- (i'+1, j'+1)
          simp only [add_entry, one_entry, Fin.succ_inj, mul_entry, Fin.sum_univ_succ, matStarFin]
          change (if i' = j' then (1 : K) else 0) +
              (c i' * (f * bds j') +
                ∑ k : Fin n, d.entry i' k * (ds.entry k j' + dsc k * f * bds j')) ≤ₖ
              ds.entry i' j' + dsc i' * f * bds j'
          have hsplit :
              (∑ k : Fin n, d.entry i' k * (ds.entry k j' + dsc k * f * bds j')) =
              (∑ k : Fin n, d.entry i' k * ds.entry k j') +
              (∑ k : Fin n, d.entry i' k * dsc k) * (f * bds j') := by
            simp only [left_distrib, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          rw [hsplit]
          have hrearr :
              (if i' = j' then (1 : K) else 0) +
                (c i' * (f * bds j') +
                  ((∑ k : Fin n, d.entry i' k * ds.entry k j') +
                    (∑ k : Fin n, d.entry i' k * dsc k) * (f * bds j'))) =
              ((if i' = j' then (1 : K) else 0) + ∑ k : Fin n, d.entry i' k * ds.entry k j') +
                (c i' + ∑ k : Fin n, d.entry i' k * dsc k) * (f * bds j') := by
            rw [right_distrib]; ac_rfl
          rw [hrearr, mul_assoc]
          exact add_kleeneLE_add (hd_ul i' j') (mul_kleeneLE_mul_right (hdsc i') (f * bds j'))
    · -- star_unfold_right
      intro M
      set a : K := M.entry 0 0
      set b : Fin n → K := fun j => M.entry 0 j.succ
      set c : Fin n → K := fun i => M.entry i.succ 0
      set d : FMat (Fin n) K := ⟨fun i j => M.entry i.succ j.succ⟩
      set ds : FMat (Fin n) K := matStarFin d
      set bds : Fin n → K := fun j => ∑ k : Fin n, b k * ds.entry k j
      set dsc : Fin n → K := fun i => ∑ k : Fin n, ds.entry i k * c k
      set q : K := a + ∑ k : Fin n, b k * dsc k
      set f : K := q⋆
      have hq_eq : q = a + ∑ k : Fin n, bds k * c k := by
        simp only [q, dsc, bds, hsum_comm]
      have hd_ur : ∀ i j, (if i = j then (1 : K) else 0) + ∑ k, ds.entry i k * d.entry k j ≤ₖ
          ds.entry i j := kleeneLE_iff.mp (ihUR d)
      have hbds : ∀ j, b j + ∑ k, bds k * d.entry k j ≤ₖ bds j := by
        intro j
        have h1 : b j = ∑ i : Fin n, b i * (if i = j then (1 : K) else 0) := by simp
        have h2 : (∑ k, bds k * d.entry k j) =
            ∑ i, b i * (∑ k, ds.entry i k * d.entry k j) := by
          simp only [bds, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [h1, h2, ← Finset.sum_add_distrib]
        apply finset_sum_kleeneLE_sum
        intro i _
        rw [← left_distrib]
        exact mul_kleeneLE_mul_left (b i) (hd_ur i j)
      rw [kleeneLE_iff]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · -- (0, 0)
          simp only [add_entry, one_entry, ↓reduceIte, mul_entry, Fin.sum_univ_succ, matStarFin]
          change 1 + (f * a + ∑ k : Fin n, (f * bds k) * c k) ≤ₖ f
          have hrew : f * a + ∑ k : Fin n, (f * bds k) * c k = f * q := by
            rw [hq_eq, left_distrib, Finset.mul_sum]
            simp [mul_assoc]
          rw [hrew]
          exact KleeneAlg.star_unfold_right q
        · -- (0, j'+1)
          simp only [add_entry, one_entry, (Fin.succ_ne_zero j').symm, ↓reduceIte, zero_add,
                     mul_entry, Fin.sum_univ_succ, matStarFin]
          change f * b j' + ∑ k : Fin n, (f * bds k) * d.entry k j' ≤ₖ f * bds j'
          have hfac : f * b j' + ∑ k : Fin n, (f * bds k) * d.entry k j' =
              f * (b j' + ∑ k : Fin n, bds k * d.entry k j') := by
            simp only [left_distrib, Finset.mul_sum, mul_assoc]
          rw [hfac]
          exact mul_kleeneLE_mul_left f (hbds j')
      · refine Fin.cases ?_ (fun j' => ?_) j
        · -- (i'+1, 0)
          simp only [add_entry, one_entry, Fin.succ_ne_zero, ↓reduceIte, zero_add,
                     mul_entry, Fin.sum_univ_succ, matStarFin]
          change (dsc i' * f) * a +
              ∑ k : Fin n, (ds.entry i' k + dsc i' * f * bds k) * c k ≤ₖ dsc i' * f
          have hsplit : (∑ k : Fin n, (ds.entry i' k + dsc i' * f * bds k) * c k) =
              dsc i' + (dsc i' * f) * (∑ k : Fin n, bds k * c k) := by
            simp only [right_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, dsc]
          rw [hsplit]
          calc
            (dsc i' * f) * a + (dsc i' + (dsc i' * f) * ∑ k : Fin n, bds k * c k)
                = dsc i' * (1 + f * q) := by
                  rw [hq_eq]
                  simp only [left_distrib, mul_one, mul_assoc]
                  ac_rfl
            _ ≤ₖ dsc i' * f := mul_kleeneLE_mul_left (dsc i') (KleeneAlg.star_unfold_right q)
        · -- (i'+1, j'+1)
          simp only [add_entry, one_entry, Fin.succ_inj, mul_entry, Fin.sum_univ_succ, matStarFin]
          change (if i' = j' then (1 : K) else 0) +
              ((dsc i' * f) * b j' +
                ∑ k : Fin n, (ds.entry i' k + dsc i' * f * bds k) * d.entry k j') ≤ₖ
              ds.entry i' j' + dsc i' * f * bds j'
          have hsplit :
              (∑ k : Fin n, (ds.entry i' k + dsc i' * f * bds k) * d.entry k j') =
              (∑ k : Fin n, ds.entry i' k * d.entry k j') +
              (dsc i' * f) * (∑ k : Fin n, bds k * d.entry k j') := by
            simp only [right_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          rw [hsplit]
          have hrearr :
              (if i' = j' then (1 : K) else 0) +
                ((dsc i' * f) * b j' +
                  ((∑ k : Fin n, ds.entry i' k * d.entry k j') +
                    (dsc i' * f) * (∑ k : Fin n, bds k * d.entry k j'))) =
              ((if i' = j' then (1 : K) else 0) + ∑ k : Fin n, ds.entry i' k * d.entry k j') +
                (dsc i' * f) * (b j' + ∑ k : Fin n, bds k * d.entry k j') := by
            rw [left_distrib]; ac_rfl
          rw [hrearr]
          exact add_kleeneLE_add (hd_ur i' j') (mul_kleeneLE_mul_left (dsc i' * f) (hbds j'))
    · -- star_ind_left
      intro M B X hBX
      set a : K := M.entry 0 0
      set b : Fin n → K := fun j => M.entry 0 j.succ
      set c : Fin n → K := fun i => M.entry i.succ 0
      set d : FMat (Fin n) K := ⟨fun i j => M.entry i.succ j.succ⟩
      set ds : FMat (Fin n) K := matStarFin d
      set bds : Fin n → K := fun j => ∑ k : Fin n, b k * ds.entry k j
      set dsc : Fin n → K := fun i => ∑ k : Fin n, ds.entry i k * c k
      set q : K := a + ∑ k : Fin n, b k * dsc k
      set f : K := q⋆
      rw [kleeneLE_iff] at hBX ⊢
      intro i col
      set u : K := B.entry 0 col
      set v : Fin n → K := fun k => B.entry k.succ col
      set x : K := X.entry 0 col
      set y : Fin n → K := fun k => X.entry k.succ col
      have h0 : u + (a * x + ∑ k : Fin n, b k * y k) ≤ₖ x := by
        have := hBX 0 col
        simpa only [add_entry, mul_entry, Fin.sum_univ_succ] using this
      have h1 : ∀ r : Fin n, (v r + c r * x) + ∑ k : Fin n, d.entry r k * y k ≤ₖ y r := by
        intro r
        have := hBX r.succ col
        simp only [add_entry, mul_entry, Fin.sum_univ_succ] at this
        simpa [add_assoc] using this
      have hy : ∀ r : Fin n, (∑ k : Fin n, ds.entry r k * v k) + dsc r * x ≤ₖ y r := by
        intro r
        have hres := vec_ind_left d (fun k => v k + c k * x) y h1 r
        have hrew : (∑ k : Fin n, ds.entry r k * (v k + c k * x)) =
            (∑ k : Fin n, ds.entry r k * v k) + dsc r * x := by
          simp only [left_distrib, Finset.sum_add_distrib, dsc, Finset.sum_mul, mul_assoc]
        rwa [hrew] at hres
      have hx_pre : (u + ∑ k : Fin n, bds k * v k) + q * x ≤ₖ x := by
        have hsum_le : (∑ k : Fin n, b k * ((∑ l : Fin n, ds.entry k l * v l) + dsc k * x)) ≤ₖ
            ∑ k : Fin n, b k * y k :=
          finset_sum_kleeneLE_sum Finset.univ _ _ fun k _ => mul_kleeneLE_mul_left (b k) (hy k)
        have hsum_eq : (∑ k : Fin n, b k * ((∑ l : Fin n, ds.entry k l * v l) + dsc k * x)) =
            (∑ l : Fin n, bds l * v l) + (∑ k : Fin n, b k * dsc k) * x := by
          simp only [left_distrib, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          congr 1
          exact hsum_comm b v ds
        calc
          (u + ∑ k : Fin n, bds k * v k) + q * x
              = u + (a * x + ((∑ l : Fin n, bds l * v l) + (∑ k : Fin n, b k * dsc k) * x)) := by
                simp only [q, right_distrib]; ac_rfl
          _ = u + (a * x + ∑ k : Fin n, b k * ((∑ l : Fin n, ds.entry k l * v l) + dsc k * x)) := by
                rw [hsum_eq]
          _ ≤ₖ u + (a * x + ∑ k : Fin n, b k * y k) :=
                add_kleeneLE_add (kleeneLE_refl u) (add_kleeneLE_add (kleeneLE_refl _) hsum_le)
          _ ≤ₖ x := h0
      have hx : f * (u + ∑ k : Fin n, bds k * v k) ≤ₖ x :=
        KleeneAlg.star_ind_left q _ x hx_pre
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [mul_entry, Fin.sum_univ_succ, matStarFin]
        change f * u + ∑ k : Fin n, (f * bds k) * v k ≤ₖ x
        have hrew : f * u + ∑ k : Fin n, (f * bds k) * v k =
            f * (u + ∑ k : Fin n, bds k * v k) := by
          simp only [left_distrib, Finset.mul_sum, mul_assoc]
        rwa [hrew]
      · simp only [mul_entry, Fin.sum_univ_succ, matStarFin]
        change (dsc i' * f) * u +
            ∑ k : Fin n, (ds.entry i' k + dsc i' * f * bds k) * v k ≤ₖ y i'
        have hrew : (dsc i' * f) * u +
            ∑ k : Fin n, (ds.entry i' k + dsc i' * f * bds k) * v k =
            (∑ k : Fin n, ds.entry i' k * v k) +
              dsc i' * (f * (u + ∑ k : Fin n, bds k * v k)) := by
          have h1 : (∑ k : Fin n, (ds.entry i' k + dsc i' * f * bds k) * v k) =
              (∑ k : Fin n, ds.entry i' k * v k) +
              ∑ k : Fin n, dsc i' * (f * (bds k * v k)) := by
            simp only [right_distrib, Finset.sum_add_distrib, mul_assoc]
          rw [h1, ← Finset.mul_sum, ← Finset.mul_sum, ← add_assoc,
              add_comm ((dsc i' * f) * u) (∑ k : Fin n, ds.entry i' k * v k),
              add_assoc, mul_assoc, ← left_distrib, ← left_distrib]
        rw [hrew]
        exact kleeneLE_trans
          (add_kleeneLE_add (kleeneLE_refl _) (mul_kleeneLE_mul_left (dsc i') hx))
          (hy i')
    · -- star_ind_right
      intro M B X hBX
      set a : K := M.entry 0 0
      set b : Fin n → K := fun j => M.entry 0 j.succ
      set c : Fin n → K := fun i => M.entry i.succ 0
      set d : FMat (Fin n) K := ⟨fun i j => M.entry i.succ j.succ⟩
      set ds : FMat (Fin n) K := matStarFin d
      set bds : Fin n → K := fun j => ∑ k : Fin n, b k * ds.entry k j
      set dsc : Fin n → K := fun i => ∑ k : Fin n, ds.entry i k * c k
      set q : K := a + ∑ k : Fin n, b k * dsc k
      set f : K := q⋆
      have hq_eq : q = a + ∑ k : Fin n, bds k * c k := by
        simp only [q, dsc, bds, hsum_comm]
      rw [kleeneLE_iff] at hBX ⊢
      intro row j
      set u : K := B.entry row 0
      set v : Fin n → K := fun k => B.entry row k.succ
      set x : K := X.entry row 0
      set y : Fin n → K := fun k => X.entry row k.succ
      have h0 : u + (x * a + ∑ k : Fin n, y k * c k) ≤ₖ x := by
        have := hBX row 0
        simpa only [add_entry, mul_entry, Fin.sum_univ_succ] using this
      have h1 : ∀ col : Fin n, (v col + x * b col) + ∑ k : Fin n, y k * d.entry k col ≤ₖ y col := by
        intro col
        have := hBX row col.succ
        simp only [add_entry, mul_entry, Fin.sum_univ_succ] at this
        simpa [add_assoc] using this
      have hy : ∀ col : Fin n, (∑ k : Fin n, v k * ds.entry k col) + x * bds col ≤ₖ y col := by
        intro col
        have hres := vec_ind_right d (fun k => v k + x * b k) y h1 col
        have hrew : (∑ k : Fin n, (v k + x * b k) * ds.entry k col) =
            (∑ k : Fin n, v k * ds.entry k col) + x * bds col := by
          simp only [right_distrib, Finset.sum_add_distrib, bds, Finset.mul_sum, mul_assoc]
        rwa [hrew] at hres
      have hx_pre : (u + ∑ k : Fin n, v k * dsc k) + x * q ≤ₖ x := by
        have hsum_le : (∑ k : Fin n, ((∑ l : Fin n, v l * ds.entry l k) + x * bds k) * c k) ≤ₖ
            ∑ k : Fin n, y k * c k :=
          finset_sum_kleeneLE_sum Finset.univ _ _ fun k _ => mul_kleeneLE_mul_right (hy k) (c k)
        have hsum_eq : (∑ k : Fin n, ((∑ l : Fin n, v l * ds.entry l k) + x * bds k) * c k) =
            (∑ l : Fin n, v l * dsc l) + x * (∑ k : Fin n, bds k * c k) := by
          simp only [right_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          congr 1
          exact (hsum_comm v c ds).symm
        calc
          (u + ∑ k : Fin n, v k * dsc k) + x * q
              = u + (x * a + ((∑ l : Fin n, v l * dsc l) + x * (∑ k : Fin n, bds k * c k))) := by
                rw [hq_eq, left_distrib]; ac_rfl
          _ = u + (x * a +
                ∑ k : Fin n, ((∑ l : Fin n, v l * ds.entry l k) + x * bds k) * c k) := by
                rw [hsum_eq]
          _ ≤ₖ u + (x * a + ∑ k : Fin n, y k * c k) :=
                add_kleeneLE_add (kleeneLE_refl u) (add_kleeneLE_add (kleeneLE_refl _) hsum_le)
          _ ≤ₖ x := h0
      have hx : (u + ∑ k : Fin n, v k * dsc k) * f ≤ₖ x :=
        KleeneAlg.star_ind_right q _ x hx_pre
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [mul_entry, Fin.sum_univ_succ, matStarFin]
        change u * f + ∑ k : Fin n, v k * (dsc k * f) ≤ₖ x
        have hrew : u * f + ∑ k : Fin n, v k * (dsc k * f) =
            (u + ∑ k : Fin n, v k * dsc k) * f := by
          simp only [right_distrib, Finset.sum_mul, mul_assoc]
        rwa [hrew]
      · simp only [mul_entry, Fin.sum_univ_succ, matStarFin]
        change u * (f * bds j') +
            ∑ k : Fin n, v k * (ds.entry k j' + dsc k * f * bds j') ≤ₖ y j'
        have hrew : u * (f * bds j') +
            ∑ k : Fin n, v k * (ds.entry k j' + dsc k * f * bds j') =
            (∑ k : Fin n, v k * ds.entry k j') +
              ((u + ∑ k : Fin n, v k * dsc k) * f) * bds j' := by
          have h1 : (∑ k : Fin n, v k * (ds.entry k j' + dsc k * f * bds j')) =
              (∑ k : Fin n, v k * ds.entry k j') +
              ∑ k : Fin n, ((v k * dsc k) * f) * bds j' := by
            simp only [left_distrib, Finset.sum_add_distrib, mul_assoc]
          rw [h1, ← Finset.sum_mul, ← Finset.sum_mul, ← add_assoc,
              add_comm (u * (f * bds j')) (∑ k : Fin n, v k * ds.entry k j'),
              add_assoc, ← mul_assoc u f (bds j'), ← right_distrib, ← right_distrib]
        rw [hrew]
        exact kleeneLE_trans
          (add_kleeneLE_add (kleeneLE_refl _) (mul_kleeneLE_mul_right hx (bds j')))
          (hy j')

instance instKleeneAlgFin {n : ℕ} : KleeneAlg (FMat (Fin n) K) where
  add_idem a := by ext i j; exact KleeneAlg.add_idem _
  kstar := matStarFin
  star_unfold_left := (matStarFin_axioms n).1
  star_unfold_right := (matStarFin_axioms n).2.1
  star_ind_left := (matStarFin_axioms n).2.2.1
  star_ind_right := (matStarFin_axioms n).2.2.2

end BlockStar

section Reindex

variable {K : Type v} [Semiring K]

/-- Reindex a matrix along an equivalence `e : Q₁ ≃ Q₂`. -/
def reindex {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) (M : FMat Q₁ K) : FMat Q₂ K :=
  ⟨fun i j => M.entry (e.symm i) (e.symm j)⟩

/-- `reindex` preserves matrix addition. -/
theorem reindex_add {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) (M N : FMat Q₁ K) :
    reindex e (M + N) = reindex e M + reindex e N := rfl

/-- `reindex` preserves identity matrix. -/
theorem reindex_one {Q₁ Q₂ : Type*} [DecidableEq Q₁] [DecidableEq Q₂] (e : Q₁ ≃ Q₂) :
    reindex (K := K) e 1 = 1 := by
  ext i j
  simp [reindex, one_entry]

/-- `reindex` preserves matrix multiplication. -/
theorem reindex_mul {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂] (e : Q₁ ≃ Q₂)
    (M N : FMat Q₁ K) :
    reindex e (M * N) = reindex e M * reindex e N := by
  ext i j
  simp only [reindex, mul_entry]
  exact (Equiv.sum_comp e.symm (fun k => M.entry (e.symm i) k * N.entry k (e.symm j))).symm

/-- `reindex` preserves and reflects `≤ₖ`. -/
theorem reindex_kleeneLE_iff {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) {M N : FMat Q₁ K} :
    reindex e M ≤ₖ reindex e N ↔ M ≤ₖ N := by
  rw [kleeneLE_iff, kleeneLE_iff]
  constructor
  · intro h i j
    simpa [reindex] using h (e i) (e j)
  · intro h i j
    exact h (e.symm i) (e.symm j)

end Reindex

section BlockStarLift

variable {K : Type v} [Semiring K] [KleeneAlg K]

/-- Kleene star on `FMat Q K` for any finite index type `Q`. -/
noncomputable def matStar {Q : Type u} [Fintype Q] [DecidableEq Q] (M : FMat Q K) : FMat Q K :=
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  reindex e.symm (matStarFin (reindex e M))

-- Every finite square matrix algebra `FMat Q K` over a `KleeneAlg K` is a `KleeneAlg`.
noncomputable instance instKleeneAlgFMat {Q : Type u} [Fintype Q] [DecidableEq Q] :
    KleeneAlg (FMat Q K) where
  add_idem a := by ext i j; exact KleeneAlg.add_idem _
  kstar := matStar
  star_unfold_left M := by
    unfold matStar
    set e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    rw [← reindex_kleeneLE_iff e]
    have h1 : reindex e (reindex e.symm (matStarFin (reindex e M))) = matStarFin (reindex e M) := by
      ext i j; simp [reindex]
    rw [reindex_add, reindex_one, reindex_mul, h1]
    exact (matStarFin_axioms (Fintype.card Q)).1 (reindex e M)
  star_unfold_right M := by
    unfold matStar
    set e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    rw [← reindex_kleeneLE_iff e]
    have h1 : reindex e (reindex e.symm (matStarFin (reindex e M))) = matStarFin (reindex e M) := by
      ext i j; simp [reindex]
    rw [reindex_add, reindex_one, reindex_mul, h1]
    exact (matStarFin_axioms (Fintype.card Q)).2.1 (reindex e M)
  star_ind_left M B X h := by
    unfold matStar
    set e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    rw [← reindex_kleeneLE_iff e] at h ⊢
    have h1 : reindex e (reindex e.symm (matStarFin (reindex e M))) = matStarFin (reindex e M) := by
      ext i j; simp [reindex]
    rw [reindex_add, reindex_mul] at h
    rw [reindex_mul, h1]
    exact (matStarFin_axioms (Fintype.card Q)).2.2.1 (reindex e M) (reindex e B) (reindex e X) h
  star_ind_right M B X h := by
    unfold matStar
    set e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    rw [← reindex_kleeneLE_iff e] at h ⊢
    have h1 : reindex e (reindex e.symm (matStarFin (reindex e M))) = matStarFin (reindex e M) := by
      ext i j; simp [reindex]
    rw [reindex_add, reindex_mul] at h
    rw [reindex_mul, h1]
    exact (matStarFin_axioms (Fintype.card Q)).2.2.2 (reindex e M) (reindex e B) (reindex e X) h

/-- Left vector induction for any finite square matrix `M : FMat Q K`. -/
theorem fmat_vec_ind_left {Q : Type u} [Fintype Q] [DecidableEq Q]
    (M : FMat Q K) (v x : Q → K)
    (h : ∀ i : Q, v i + ∑ k : Q, M.entry i k * x k ≤ₖ x i) :
    ∀ i : Q, (∑ k : Q, (M⋆).entry i k * v k) ≤ₖ x i := by
  intro i
  have hmat : colMat v + M * colMat x ≤ₖ colMat x := by
    rw [kleeneLE_iff]
    intro r _
    exact h r
  have hres := KleeneAlg.star_ind_left M (colMat v) (colMat x) hmat
  rw [kleeneLE_iff] at hres
  exact hres i i

/-- Right vector induction for any finite square matrix `M : FMat Q K`. -/
theorem fmat_vec_ind_right {Q : Type u} [Fintype Q] [DecidableEq Q]
    (M : FMat Q K) (v x : Q → K)
    (h : ∀ j : Q, v j + ∑ k : Q, x k * M.entry k j ≤ₖ x j) :
    ∀ j : Q, (∑ k : Q, v k * (M⋆).entry k j) ≤ₖ x j := by
  intro j
  have hmat : rowMat v + rowMat x * M ≤ₖ rowMat x := by
    rw [kleeneLE_iff]
    intro _ c
    exact h c
  have hres := KleeneAlg.star_ind_right M (rowMat v) (rowMat x) hmat
  rw [kleeneLE_iff] at hres
  exact hres j j

/-- Rectangular matrix bisimulation: if `M₁ * H = H * M₂`, then `M₁⋆ * H = H * M₂⋆`. -/
theorem fmat_bisim {Q₁ Q₂ : Type u} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : FMat Q₁ K) (M₂ : FMat Q₂ K) (H : Q₁ → Q₂ → K)
    (hcomm : ∀ i : Q₁, ∀ j : Q₂,
      (∑ k : Q₁, M₁.entry i k * H k j) = ∑ l : Q₂, H i l * M₂.entry l j) :
    ∀ i : Q₁, ∀ j : Q₂,
      (∑ k : Q₁, (M₁⋆).entry i k * H k j) = ∑ l : Q₂, H i l * (M₂⋆).entry l j := by
  intro i j
  refine kleeneLE_antisymm ?_ ?_
  · -- `M₁⋆ * H ≤ₖ H * M₂⋆` via `fmat_vec_ind_left` on column `j`
    apply fmat_vec_ind_left M₁ (fun k => H k j) (fun r => ∑ l : Q₂, H r l * (M₂⋆).entry l j)
    intro r
    have h1 : H r j ≤ₖ ∑ l : Q₂, H r l * (M₂⋆).entry l j := by
      calc
        H r j = ∑ l : Q₂, H r l * (if l = j then 1 else 0) := by simp
        _ ≤ₖ ∑ l : Q₂, H r l * (M₂⋆).entry l j :=
          finset_sum_kleeneLE_sum Finset.univ _ _ fun l _ =>
            mul_kleeneLE_mul_left (H r l) (kleeneLE_iff.mp (one_le_kstar M₂) l j)
    have h2 : (∑ k : Q₁, M₁.entry r k * ∑ l : Q₂, H k l * (M₂⋆).entry l j) ≤ₖ
        ∑ l : Q₂, H r l * (M₂⋆).entry l j := by
      calc
        (∑ k : Q₁, M₁.entry r k * ∑ l : Q₂, H k l * (M₂⋆).entry l j)
            = ∑ l : Q₂, (∑ k : Q₁, M₁.entry r k * H k l) * (M₂⋆).entry l j := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = ∑ l : Q₂, (∑ m : Q₂, H r m * M₂.entry m l) * (M₂⋆).entry l j := by
              apply Finset.sum_congr rfl; intro l _; rw [hcomm r l]
        _ = ∑ m : Q₂, H r m * (∑ l : Q₂, M₂.entry m l * (M₂⋆).entry l j) := by
              simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
        _ ≤ₖ ∑ m : Q₂, H r m * (M₂⋆).entry m j :=
              finset_sum_kleeneLE_sum Finset.univ _ _ fun m _ =>
                mul_kleeneLE_mul_left (H r m) (kleeneLE_iff.mp (mul_kstar_le_kstar M₂) m j)
    exact add_kleeneLE h1 h2
  · -- `H * M₂⋆ ≤ₖ M₁⋆ * H` via `fmat_vec_ind_right` on row `i`
    apply fmat_vec_ind_right M₂ (fun l => H i l) (fun c => ∑ k : Q₁, (M₁⋆).entry i k * H k c)
    intro c
    have h1 : H i c ≤ₖ ∑ k : Q₁, (M₁⋆).entry i k * H k c := by
      calc
        H i c = ∑ k : Q₁, (if i = k then 1 else 0) * H k c := by simp
        _ ≤ₖ ∑ k : Q₁, (M₁⋆).entry i k * H k c :=
          finset_sum_kleeneLE_sum Finset.univ _ _ fun k _ =>
            mul_kleeneLE_mul_right (kleeneLE_iff.mp (one_le_kstar M₁) i k) (H k c)
    have h2 : (∑ l : Q₂, (∑ k : Q₁, (M₁⋆).entry i k * H k l) * M₂.entry l c) ≤ₖ
        ∑ k : Q₁, (M₁⋆).entry i k * H k c := by
      calc
        (∑ l : Q₂, (∑ k : Q₁, (M₁⋆).entry i k * H k l) * M₂.entry l c)
            = ∑ k : Q₁, (M₁⋆).entry i k * (∑ l : Q₂, H k l * M₂.entry l c) := by
              simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
        _ = ∑ k : Q₁, (M₁⋆).entry i k * (∑ r : Q₁, M₁.entry k r * H r c) := by
              apply Finset.sum_congr rfl; intro k _; rw [← hcomm k c]
        _ = ∑ r : Q₁, (∑ k : Q₁, (M₁⋆).entry i k * M₁.entry k r) * H r c := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ ≤ₖ ∑ r : Q₁, (M₁⋆).entry i r * H r c :=
              finset_sum_kleeneLE_sum Finset.univ _ _ fun r _ =>
                mul_kleeneLE_mul_right (kleeneLE_iff.mp (kstar_mul_le_kstar M₁) i r) (H r c)
    exact add_kleeneLE h1 h2

end BlockStarLift

end FMat

/-! ## Section 7: Formal Languages (`LangKA`), Regular Expressions, and Antimirov Derivatives -/

/-- Formal languages over an alphabet `Γ`, forming the standard language Kleene algebra. -/
@[ext]
structure LangKA (Γ : Type u) where
  -- Underlying set of words.
  carrier : Set (List Γ)

namespace LangKA

variable {Γ : Type u}

/-- Empty language `0`. -/
def zero : LangKA Γ := ⟨∅⟩

/-- Empty-word language `{[]}`. -/
def one : LangKA Γ := ⟨{[]}⟩

/-- Singleton-letter language `{[a]}`. -/
def singleton (a : Γ) : LangKA Γ := ⟨{[a]}⟩

/-- Union of languages. -/
def add (L₁ L₂ : LangKA Γ) : LangKA Γ := ⟨L₁.carrier ∪ L₂.carrier⟩

/-- Concatenation of languages. -/
def mul (L₁ L₂ : LangKA Γ) : LangKA Γ :=
  ⟨{ w | ∃ u ∈ L₁.carrier, ∃ v ∈ L₂.carrier, w = u ++ v }⟩

instance : Zero (LangKA Γ) := ⟨zero⟩
instance : One (LangKA Γ) := ⟨one⟩
instance : Add (LangKA Γ) := ⟨add⟩
instance : Mul (LangKA Γ) := ⟨mul⟩

/-- Carrier of the empty language `0`. -/
@[simp] theorem zero_carrier : (0 : LangKA Γ).carrier = ∅ := rfl

/-- Carrier of the empty-word language `1`. -/
@[simp] theorem one_carrier : (1 : LangKA Γ).carrier = {[]} := rfl

/-- `n`-fold concatenation power of a formal language. -/
def pow (L : LangKA Γ) : ℕ → LangKA Γ
  | 0 => 1
  | n + 1 => L * pow L n

/-- Kleene star of a formal language. -/
def star (L : LangKA Γ) : LangKA Γ := ⟨⋃ n : ℕ, (pow L n).carrier⟩

instance : Semiring (LangKA Γ) where
  add_assoc a b c := by ext w; exact or_assoc
  zero_add a := by ext w; change (False ∨ w ∈ a.carrier) ↔ w ∈ a.carrier; tauto
  add_zero a := by ext w; change (w ∈ a.carrier ∨ False) ↔ w ∈ a.carrier; tauto
  add_comm a b := by ext w; exact or_comm
  nsmul := nsmulRec
  mul_assoc a b c := by
    ext w
    constructor
    · rintro ⟨uv, ⟨u, hu, v, hv, rfl⟩, x, hx, rfl⟩
      exact ⟨u, hu, v ++ x, ⟨v, hv, x, hx, rfl⟩, by simp [List.append_assoc]⟩
    · rintro ⟨u, hu, vx, ⟨v, hv, x, hx, rfl⟩, rfl⟩
      exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, x, hx, by simp [List.append_assoc]⟩
  zero_mul a := by
    ext w; constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · exact False.elim
  mul_zero a := by
    ext w; constructor
    · rintro ⟨_, _, _, hx, _⟩; exact hx
    · exact False.elim
  one_mul a := by
    ext w; constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; cases hu; simpa using hv
    · intro hw; exact ⟨[], rfl, w, hw, rfl⟩
  mul_one a := by
    ext w; constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; cases hv; simpa using hu
    · intro hw; exact ⟨w, hw, [], rfl, by simp⟩
  left_distrib a b c := by
    ext w; constructor
    · rintro ⟨u, hu, v, hv | hv, rfl⟩
      · exact Or.inl ⟨u, hu, v, hv, rfl⟩
      · exact Or.inr ⟨u, hu, v, hv, rfl⟩
    · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
      · exact ⟨u, hu, v, Or.inl hv, rfl⟩
      · exact ⟨u, hu, v, Or.inr hv, rfl⟩
  right_distrib a b c := by
    ext w; constructor
    · rintro ⟨u, hu | hu, v, hv, rfl⟩
      · exact Or.inl ⟨u, hu, v, hv, rfl⟩
      · exact Or.inr ⟨u, hu, v, hv, rfl⟩
    · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
      · exact ⟨u, Or.inl hu, v, hv, rfl⟩
      · exact ⟨u, Or.inr hu, v, hv, rfl⟩

/-- Order on `LangKA Γ` is set inclusion. -/
theorem kleeneLE_iff {L₁ L₂ : LangKA Γ} : L₁ ≤ₖ L₂ ↔ L₁.carrier ⊆ L₂.carrier := by
  constructor
  · intro h w hw
    have := congrArg (fun L : LangKA Γ => w ∈ L.carrier) h
    exact this.mp (Or.inl hw)
  · intro h; ext w; exact ⟨fun hor => hor.elim (fun hw => h hw) id, Or.inr⟩

/-- Right step of language power: `L^n * L = L^(n+1)`. -/
theorem pow_mul_self (L : LangKA Γ) (n : ℕ) : pow L n * L = pow L (n + 1) := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    calc
      pow L (n + 1) * L = L * (pow L n * L) := by simp [pow, mul_assoc]
      _ = L * pow L (n + 1) := by rw [ih]
      _ = pow L (n + 2) := rfl

instance : KleeneAlg (LangKA Γ) where
  add_idem a := by ext w; change (w ∈ a.carrier ∨ w ∈ a.carrier) ↔ w ∈ a.carrier; tauto
  kstar := star
  star_unfold_left a := by
    rw [kleeneLE_iff]
    rintro w (hw | ⟨u, hu, v, hv, rfl⟩)
    · exact Set.mem_iUnion.mpr ⟨0, hw⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
      exact Set.mem_iUnion.mpr ⟨n + 1, ⟨u, hu, v, hn, rfl⟩⟩
  star_unfold_right a := by
    rw [kleeneLE_iff]
    rintro w (hw | ⟨u, hu, v, hv, rfl⟩)
    · exact Set.mem_iUnion.mpr ⟨0, hw⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [← pow_mul_self]
      exact ⟨u, hn, v, hv, rfl⟩
  star_ind_left a b x h := by
    rw [kleeneLE_iff] at h ⊢
    rintro w ⟨u, hu, v, hv, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    have hstep : ∀ m z, z ∈ (pow a m * b).carrier → z ∈ x.carrier := by
      intro m
      induction m with
      | zero =>
        intro z hz; rw [pow, one_mul] at hz; exact h (Or.inl hz)
      | succ m ih =>
        intro z hz; rw [pow, mul_assoc] at hz
        obtain ⟨p, hp, q, hq, rfl⟩ := hz
        exact h (Or.inr ⟨p, hp, q, ih q hq, rfl⟩)
    exact hstep n _ ⟨u, hn, v, hv, rfl⟩
  star_ind_right a b x h := by
    rw [kleeneLE_iff] at h ⊢
    rintro w ⟨u, hu, v, hv, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    have hstep : ∀ m z, z ∈ (b * pow a m).carrier → z ∈ x.carrier := by
      intro m
      induction m with
      | zero =>
        intro z hz; rw [pow, mul_one] at hz; exact h (Or.inl hz)
      | succ m ih =>
        intro z hz; rw [← pow_mul_self, ← mul_assoc] at hz
        obtain ⟨p, hp, q, hq, rfl⟩ := hz
        exact h (Or.inr ⟨p, ih p hp, q, hq, rfl⟩)
    exact hstep n _ ⟨u, hu, v, hn, rfl⟩

end LangKA

/-- Plain Kleene algebra regular expression syntax over alphabet `Γ`. -/
inductive KARegExp (Γ : Type u) : Type u where
  -- Empty language `0`.
  | zero : KARegExp Γ
  -- Empty word `1`.
  | one : KARegExp Γ
  -- Atomic letter `a ∈ Γ`.
  | sym : Γ → KARegExp Γ
  -- Union `e₁ + e₂`.
  | add : KARegExp Γ → KARegExp Γ → KARegExp Γ
  -- Concatenation `e₁ · e₂`.
  | mul : KARegExp Γ → KARegExp Γ → KARegExp Γ
  -- Kleene star `e⋆`.
  | star : KARegExp Γ → KARegExp Γ
  deriving DecidableEq, Repr

namespace KARegExp

/-- Universal evaluation of `KARegExp Γ` in any `KleeneAlg K`. -/
def evalKA {Γ : Type u} {K : Type v} [Semiring K] [KleeneAlg K] (σ : Γ → K) : KARegExp Γ → K
  | zero => 0
  | one => 1
  | sym a => σ a
  | add e₁ e₂ => evalKA σ e₁ + evalKA σ e₂
  | mul e₁ e₂ => evalKA σ e₁ * evalKA σ e₂
  | star e => (evalKA σ e)⋆

/-- Formal language semantics of `KARegExp Γ`. -/
def lang {Γ : Type u} (e : KARegExp Γ) : Set (List Γ) :=
  (e.evalKA LangKA.singleton).carrier

/-- Functorial renaming of alphabet letters in `KARegExp`. -/
def map {Γ₁ Γ₂ : Type*} (f : Γ₁ → Γ₂) : KARegExp Γ₁ → KARegExp Γ₂
  | zero => zero
  | one => one
  | sym a => sym (f a)
  | add e₁ e₂ => add (map f e₁) (map f e₂)
  | mul e₁ e₂ => mul (map f e₁) (map f e₂)
  | star e => star (map f e)

/-- `evalKA` commutes with `KARegExp.map`. -/
theorem evalKA_map {Γ₁ Γ₂ : Type*} {K : Type*} [Semiring K] [KleeneAlg K]
    (σ : Γ₂ → K) (f : Γ₁ → Γ₂) (e : KARegExp Γ₁) :
    (e.map f).evalKA σ = e.evalKA (σ ∘ f) := by
  induction e with
  | zero => rfl
  | one => rfl
  | sym a => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [map, evalKA, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [map, evalKA, ih₁, ih₂]
  | star e ih => simp [map, evalKA, ih]

/-- Language of `e.map f` is the image of `e.lang` under `List.map f`. -/
theorem lang_map {Γ₁ Γ₂ : Type*} (f : Γ₁ → Γ₂) (e : KARegExp Γ₁) :
    (e.map f).lang = List.map f '' e.lang := by
  induction e with
  | zero =>
    ext w
    change False ↔ ∃ u, False ∧ List.map f u = w
    simp
  | one =>
    ext w
    change w = [] ↔ ∃ u, u = [] ∧ List.map f u = w
    simp [eq_comm]
  | sym a =>
    ext w
    change w = [f a] ↔ ∃ u, u = [a] ∧ List.map f u = w
    simp [eq_comm]
  | add e₁ e₂ ih₁ ih₂ =>
    change (e₁.map f).lang ∪ (e₂.map f).lang = List.map f '' (e₁.lang ∪ e₂.lang)
    rw [ih₁, ih₂, Set.image_union]
  | mul e₁ e₂ ih₁ ih₂ =>
    ext w
    change (∃ u ∈ (e₁.map f).lang, ∃ v ∈ (e₂.map f).lang, w = u ++ v) ↔
      ∃ z, (∃ u ∈ e₁.lang, ∃ v ∈ e₂.lang, z = u ++ v) ∧ List.map f z = w
    rw [ih₁, ih₂]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨List.map f u, ⟨u, hu, rfl⟩, List.map f v, ⟨v, hv, rfl⟩, by simp⟩
  | star e ih =>
    have hpow : ∀ n, (LangKA.pow ((e.map f).evalKA LangKA.singleton) n).carrier =
        List.map f '' (LangKA.pow (e.evalKA LangKA.singleton) n).carrier := by
      intro n
      induction n with
      | zero =>
        ext w
        change w = [] ↔ ∃ u, u = [] ∧ List.map f u = w
        simp [eq_comm]
      | succ n ihn =>
        ext w
        change (∃ u ∈ (e.map f).lang,
            ∃ v ∈ (LangKA.pow ((e.map f).evalKA LangKA.singleton) n).carrier, w = u ++ v) ↔
          ∃ z, (∃ u ∈ e.lang,
            ∃ v ∈ (LangKA.pow (e.evalKA LangKA.singleton) n).carrier, z = u ++ v) ∧
            List.map f z = w
        rw [ih, ihn]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
          exact ⟨List.map f u, ⟨u, hu, rfl⟩, List.map f v, ⟨v, hv, rfl⟩, by simp⟩
    ext w
    change w ∈ ⋃ n, (LangKA.pow ((e.map f).evalKA LangKA.singleton) n).carrier ↔
      w ∈ List.map f '' (⋃ n, (LangKA.pow (e.evalKA LangKA.singleton) n).carrier)
    simp only [Set.mem_iUnion, Set.mem_image, hpow]
    constructor
    · rintro ⟨n, u, hu, rfl⟩; exact ⟨u, ⟨n, hu⟩, rfl⟩
    · rintro ⟨u, ⟨n, hu⟩, rfl⟩; exact ⟨n, u, hu, rfl⟩

/-- Syntactic sum of a list of regular expressions. -/
def sumList {Γ : Type u} : List (KARegExp Γ) → KARegExp Γ
  | [] => zero
  | e :: es => add e (sumList es)

/-- `evalKA` of `sumList` equals the list sum of `evalKA` values. -/
theorem evalKA_sumList {Γ : Type u} {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) (es : List (KARegExp Γ)) :
    (sumList es).evalKA σ = (es.map (evalKA σ)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [sumList, evalKA, ih]

/-- Nullability predicate: whether `[] ∈ e.lang`. -/
def nullable {Γ : Type u} : KARegExp Γ → Bool
  | zero => false
  | one => true
  | sym _ => false
  | add e₁ e₂ => nullable e₁ || nullable e₂
  | mul e₁ e₂ => nullable e₁ && nullable e₂
  | star _ => true

/-- Antimirov partial derivative list `∂_a e`. -/
def pderivList {Γ : Type u} [DecidableEq Γ] : KARegExp Γ → Γ → List (KARegExp Γ)
  | zero, _ => []
  | one, _ => []
  | sym b, a => if a = b then [one] else []
  | add e₁ e₂, a => pderivList e₁ a ++ pderivList e₂ a
  | mul e₁ e₂, a =>
    (pderivList e₁ a).map (fun d => mul d e₂) ++ (if nullable e₁ then pderivList e₂ a else [])
  | star e, a => (pderivList e a).map (fun d => mul d (star e))

/-- Finite Antimirov derivative closure list containing `e` and closed under `pderivList`. -/
def closureList {Γ : Type u} : KARegExp Γ → List (KARegExp Γ)
  | zero => [zero]
  | one => [one]
  | sym a => [sym a, one]
  | add e₁ e₂ => add e₁ e₂ :: (closureList e₁ ++ closureList e₂)
  | mul e₁ e₂ => (closureList e₁).map (fun d => mul d e₂) ++ closureList e₂
  | star e => star e :: (closureList e).map (fun d => mul d (star e))

/-- Every expression belongs to its own `closureList`. -/
theorem mem_closureList_self {Γ : Type u} (e : KARegExp Γ) : e ∈ closureList e := by
  induction e with
  | zero => simp [closureList]
  | one => simp [closureList]
  | sym a => simp [closureList]
  | add e₁ e₂ _ _ => simp [closureList]
  | mul e₁ e₂ ih₁ _ =>
    simp only [closureList, List.mem_append, List.mem_map]
    exact Or.inl ⟨e₁, ih₁, rfl⟩
  | star e _ => simp [closureList]

/-- `closureList e` is closed under Antimirov partial derivatives `pderivList`. -/
theorem pderivList_mem_closureList {Γ : Type u} [DecidableEq Γ] (e : KARegExp Γ) :
    ∀ x ∈ closureList e, ∀ a : Γ, ∀ y ∈ pderivList x a, y ∈ closureList e := by
  induction e with
  | zero =>
    intro x hx a y hy
    simp only [closureList, List.mem_singleton] at hx
    subst hx
    simp [pderivList] at hy
  | one =>
    intro x hx a y hy
    simp only [closureList, List.mem_singleton] at hx
    subst hx
    simp [pderivList] at hy
  | sym b =>
    intro x hx a y hy
    simp only [closureList, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · simp only [pderivList] at hy
      split_ifs at hy
      · simp only [List.mem_singleton] at hy; subst hy; simp [closureList]
      · cases hy
    · simp [pderivList] at hy
    · cases hx
  | add e₁ e₂ ih₁ ih₂ =>
    intro x hx a y hy
    simp only [closureList, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | hx₁ | hx₂
    · simp only [pderivList, List.mem_append] at hy
      rcases hy with hy₁ | hy₂
      · exact Or.inr (Or.inl (ih₁ e₁ (mem_closureList_self e₁) a y hy₁))
      · exact Or.inr (Or.inr (ih₂ e₂ (mem_closureList_self e₂) a y hy₂))
    · exact Or.inr (Or.inl (ih₁ x hx₁ a y hy))
    · exact Or.inr (Or.inr (ih₂ x hx₂ a y hy))
  | mul e₁ e₂ ih₁ ih₂ =>
    intro x hx a y hy
    simp only [closureList, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with ⟨d, hd, rfl⟩ | hx₂
    · simp only [pderivList, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨d', hd', rfl⟩ | hnull
      · exact Or.inl ⟨d', ih₁ d hd a d' hd', rfl⟩
      · split_ifs at hnull
        · exact Or.inr (ih₂ e₂ (mem_closureList_self e₂) a y hnull)
        · cases hnull
    · exact Or.inr (ih₂ x hx₂ a y hy)
  | star e ih =>
    intro x hx a y hy
    simp only [closureList, List.mem_cons, List.mem_map] at hx ⊢
    rcases hx with rfl | ⟨d, hd, rfl⟩
    · simp only [pderivList, List.mem_map] at hy
      obtain ⟨d', hd', rfl⟩ := hy
      exact Or.inr ⟨d', ih e (mem_closureList_self e) a d' hd', rfl⟩
    · simp only [pderivList, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨d', hd', rfl⟩ | hnull
      · exact Or.inr ⟨d', ih d hd a d' hd', rfl⟩
      · split_ifs at hnull
        · simp only [List.mem_map] at hnull
          obtain ⟨d', hd', rfl⟩ := hnull
          exact Or.inr ⟨d', ih e (mem_closureList_self e) a d' hd', rfl⟩
        · cases hnull

/-- Sum of `evalKA` over a deduplicated/raw list equals the `Finset.sum` over `l.toFinset`. -/
theorem list_sum_evalKA_eq_toFinset_sum {Γ : Type u} [DecidableEq Γ] {K : Type v}
    [Semiring K] [KleeneAlg K] (σ : Γ → K) (l : List (KARegExp Γ)) :
    (l.map (evalKA σ)).sum = ∑ d ∈ l.toFinset, d.evalKA σ := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, ih]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      have hle := le_finset_sum xs.toFinset (evalKA σ) hx
      exact hle
    · rw [Finset.sum_insert hx]

/-- **Antimirov Fundamental Theorem in every `KleeneAlg`:**
`e = nullable(e) + ∑ a : Γ, σ a * (∑ d ∈ ∂_a e, d)`. -/
theorem evalKA_eq_null_add_pderiv {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    {K : Type v} [Semiring K] [KleeneAlg K] (σ : Γ → K) (e : KARegExp Γ) :
    e.evalKA σ =
      (if e.nullable then (1 : K) else 0) +
      ∑ a : Γ, σ a * ((pderivList e a).map (evalKA σ)).sum := by
  induction e with
  | zero => simp [evalKA, nullable, pderivList]
  | one => simp [evalKA, nullable, pderivList]
  | sym b =>
    simp only [evalKA, nullable, Bool.false_eq_true, ↓reduceIte, zero_add, pderivList]
    have hsum : (∑ a : Γ, σ a * ((if a = b then [one] else []).map (evalKA σ)).sum) = σ b := by
      calc
        (∑ a : Γ, σ a * ((if a = b then [one] else []).map (evalKA σ)).sum)
            = ∑ a : Γ, if a = b then σ b else 0 := by
              apply Finset.sum_congr rfl
              intro a _
              split_ifs with h
              · subst h; simp [evalKA]
              · simp
        _ = σ b := by simp
    exact hsum.symm
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalKA, nullable, pderivList, List.map_append, List.sum_append, left_distrib,
               Finset.sum_add_distrib]
    rw [ih₁, ih₂]
    by_cases h₁ : e₁.nullable = true <;> by_cases h₂ : e₂.nullable = true
    · simp only [h₁, h₂, Bool.or_true, ↓reduceIte]
      calc
        (1 + ∑ a : Γ, σ a * ((pderivList e₁ a).map (evalKA σ)).sum) +
            (1 + ∑ a : Γ, σ a * ((pderivList e₂ a).map (evalKA σ)).sum)
            = (1 + 1) +
              ((∑ a : Γ, σ a * ((pderivList e₁ a).map (evalKA σ)).sum) +
               ∑ a : Γ, σ a * ((pderivList e₂ a).map (evalKA σ)).sum) := by ac_rfl
        _ = 1 +
              ((∑ a : Γ, σ a * ((pderivList e₁ a).map (evalKA σ)).sum) +
               ∑ a : Γ, σ a * ((pderivList e₂ a).map (evalKA σ)).sum) := by
              rw [KleeneAlg.add_idem]
    · simp only [h₁, Bool.eq_false_iff.mpr h₂, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
                 zero_add]
      ac_rfl
    · simp only [Bool.eq_false_iff.mpr h₁, h₂, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                 zero_add]
      ac_rfl
    · simp only [Bool.eq_false_iff.mpr h₁, Bool.eq_false_iff.mpr h₂, Bool.false_or,
                 Bool.false_eq_true, ↓reduceIte, zero_add]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalKA, nullable, pderivList, List.map_append, List.sum_append, left_distrib,
               Finset.sum_add_distrib]
    have hmap : ∀ a : Γ,
        (((pderivList e₁ a).map (fun d => d.mul e₂)).map (evalKA σ)).sum =
        ((pderivList e₁ a).map (evalKA σ)).sum * e₂.evalKA σ := by
      intro a
      induction pderivList e₁ a with
      | nil => simp
      | cons d ds ihd => simp only [List.map_cons, List.sum_cons, evalKA, add_mul, ihd]
    simp only [hmap]
    by_cases h1 : e₁.nullable = true
    · simp only [h1, ↓reduceIte, Bool.true_and]
      calc
        e₁.evalKA σ * e₂.evalKA σ
            = (1 + ∑ a : Γ, σ a * ((pderivList e₁ a).map (evalKA σ)).sum) * e₂.evalKA σ := by
              rw [ih₁]; simp [h1]
        _ = e₂.evalKA σ +
              ∑ a : Γ, σ a * (((pderivList e₁ a).map (evalKA σ)).sum * e₂.evalKA σ) := by
              rw [right_distrib, one_mul, Finset.sum_mul]
              congr 1
              apply Finset.sum_congr rfl
              intro a _; exact mul_assoc _ _ _
        _ = ((if e₂.nullable = true then (1 : K) else 0) +
              ∑ a : Γ, σ a * ((pderivList e₂ a).map (evalKA σ)).sum) +
              ∑ a : Γ, σ a * (((pderivList e₁ a).map (evalKA σ)).sum * e₂.evalKA σ) := by
              rw [← ih₂]
        _ = (if e₂.nullable = true then (1 : K) else 0) +
              ((∑ a : Γ, σ a * (((pderivList e₁ a).map (evalKA σ)).sum * e₂.evalKA σ)) +
               ∑ a : Γ, σ a * ((pderivList e₂ a).map (evalKA σ)).sum) := by ac_rfl
    · have h1f : e₁.nullable = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.map_nil,
                 List.sum_nil, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      calc
        e₁.evalKA σ * e₂.evalKA σ
            = (∑ a : Γ, σ a * ((pderivList e₁ a).map (evalKA σ)).sum) * e₂.evalKA σ := by
              rw [ih₁]; simp [h1f]
        _ = ∑ a : Γ, σ a * (((pderivList e₁ a).map (evalKA σ)).sum * e₂.evalKA σ) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro a _; exact mul_assoc _ _ _
  | star e ih =>
    simp only [evalKA, nullable, ↓reduceIte, pderivList]
    have hmap : ∀ a : Γ,
        (((pderivList e a).map (fun d => d.mul (star e))).map (evalKA σ)).sum =
        ((pderivList e a).map (evalKA σ)).sum * (e.evalKA σ)⋆ := by
      intro a
      induction pderivList e a with
      | nil => simp
      | cons d ds ihd => simp only [List.map_cons, List.sum_cons, evalKA, add_mul, ihd]
    simp only [hmap]
    set R : K := ∑ a : Γ, σ a * ((pderivList e a).map (evalKA σ)).sum
    have hRstar : (e.evalKA σ)⋆ = R⋆ := by
      rw [ih]
      by_cases hn : e.nullable = true
      · simp only [hn, ↓reduceIte]; exact kstar_one_add R
      · simp [hn]
    have hsumR : (∑ a : Γ, σ a * (((pderivList e a).map (evalKA σ)).sum * (e.evalKA σ)⋆)) =
        R * (e.evalKA σ)⋆ := by
      simp only [R, Finset.sum_mul, mul_assoc]
    rw [hsumR, hRstar]
    exact (kstar_unfold_left_eq R).symm

/-- Nullability agrees with empty-word membership in `e.lang`. -/
theorem nullable_iff_nil_mem_lang {Γ : Type u} [Fintype Γ] [DecidableEq Γ] (e : KARegExp Γ) :
    e.nullable = true ↔ [] ∈ e.lang := by
  have h := evalKA_eq_null_add_pderiv LangKA.singleton e
  have hmem := congrArg (fun L : LangKA Γ => ([] : List Γ) ∈ L.carrier) h
  have hright : ([] : List Γ) ∉
      (∑ a : Γ, LangKA.singleton a *
        ((pderivList e a).map (evalKA LangKA.singleton)).sum).carrier := by
    intro hc
    have hfin : ∀ (s : Finset Γ),
        ([] : List Γ) ∉
          (∑ a ∈ s, LangKA.singleton a *
            ((pderivList e a).map (evalKA LangKA.singleton)).sum).carrier := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
        rw [Finset.sum_insert ha]
        rintro (⟨u, hu, v, _, hnil⟩ | hs)
        · change u = [a] at hu
          subst hu
          cases hnil
        · exact ihs hs
    exact hfin Finset.univ hc
  change e.nullable = true ↔ ([] : List Γ) ∈ (e.evalKA LangKA.singleton).carrier
  rw [hmem]
  change e.nullable = true ↔
    ([] : List Γ) ∈ (if e.nullable = true then (1 : LangKA Γ) else 0).carrier ∨
    ([] : List Γ) ∈
      (∑ a : Γ, LangKA.singleton a *
        ((pderivList e a).map (evalKA LangKA.singleton)).sum).carrier
  by_cases hn : e.nullable = true
  · simp [hn]
  · simp [hn, hright]

/-- Antimirov partial derivative matches Brzozowski left quotient on `lang`:
`a :: w ∈ e.lang ↔ ∃ d ∈ pderivList e a, w ∈ d.lang`. -/
theorem cons_mem_lang_iff_pderivList {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    (e : KARegExp Γ) (a : Γ) (w : List Γ) :
    a :: w ∈ e.lang ↔ ∃ d ∈ pderivList e a, w ∈ d.lang := by
  have h := evalKA_eq_null_add_pderiv LangKA.singleton e
  have hmem := congrArg (fun L : LangKA Γ => (a :: w : List Γ) ∈ L.carrier) h
  have hlist_mem : ∀ (l : List (KARegExp Γ)) (z : List Γ),
      z ∈ (l.map (evalKA LangKA.singleton)).sum.carrier ↔ ∃ d ∈ l, z ∈ d.lang := by
    intro l z
    induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      change z ∈ d.lang ∨ z ∈ (ds.map (evalKA LangKA.singleton)).sum.carrier ↔ _
      rw [ih]
      constructor
      · rintro (hd | ⟨d', hd', hz⟩)
        · exact ⟨d, Or.inl rfl, hd⟩
        · exact ⟨d', Or.inr hd', hz⟩
      · rintro ⟨d', rfl | hd', hz⟩
        · exact Or.inl hz
        · exact Or.inr ⟨d', hd', hz⟩
  have hfin_mem : ∀ (s : Finset Γ),
      a :: w ∈
        (∑ b ∈ s, LangKA.singleton b *
          ((pderivList e b).map (evalKA LangKA.singleton)).sum).carrier ↔
      a ∈ s ∧ ∃ d ∈ pderivList e a, w ∈ d.lang := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ihs =>
      rw [Finset.sum_insert hb]
      change (∃ u ∈ ({[b]} : Set (List Γ)),
          ∃ v ∈ ((pderivList e b).map (evalKA LangKA.singleton)).sum.carrier, a :: w = u ++ v) ∨
        a :: w ∈ (∑ c ∈ s, LangKA.singleton c *
          ((pderivList e c).map (evalKA LangKA.singleton)).sum).carrier ↔
        a ∈ insert b s ∧ ∃ d ∈ pderivList e a, w ∈ d.lang
      rw [ihs]
      constructor
      · rintro (⟨u, hu, v, hv, heq⟩ | ⟨has, hex⟩)
        · change u = [b] at hu; subst hu
          simp only [List.singleton_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨Finset.mem_insert_self a s, (hlist_mem _ _).mp hv⟩
        · exact ⟨Finset.mem_insert_of_mem has, hex⟩
      · rintro ⟨ha, hex⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact Or.inl ⟨[a], rfl, w, (hlist_mem _ _).mpr hex, rfl⟩
        · exact Or.inr ⟨has, hex⟩
  change a :: w ∈ (e.evalKA LangKA.singleton).carrier ↔ _
  rw [hmem]
  change a :: w ∈ (if e.nullable = true then (1 : LangKA Γ) else 0).carrier ∨
    a :: w ∈ (∑ b : Γ, LangKA.singleton b *
      ((pderivList e b).map (evalKA LangKA.singleton)).sum).carrier ↔ _
  rw [hfin_mem Finset.univ]
  have hnot_nil : a :: w ∉ (if e.nullable = true then (1 : LangKA Γ) else 0).carrier := by
    split_ifs <;> simp
  simp [hnot_nil]

end KARegExp


end PNP.Kozen97KATAlgebraAndGuardedCore
