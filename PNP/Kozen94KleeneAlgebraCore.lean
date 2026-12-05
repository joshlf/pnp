/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

/-!
# Kozen (1994) Kleene Algebra Axioms, Derived Calculus, and Standard Models

This module formalizes Dexter Kozen's axiomatization of Kleene algebras from
*"A Completeness Theorem for Kleene Algebras and the Algebra of Regular Events"*,
*Information and Computation* 110(2):366–390 (May 1994), `doi:10.1006/inco.1994.1037`.

## Contents

1. **Axiomatic Class (`KleeneAlg`):** An idempotent semiring `(K, 0, 1, +, *)` equipped with
   the natural partial order `kleeneLE a b := (a + b = b)` and a unary Kleene star `kstar : K → K`
   satisfying Kozen's four axioms:
   - `star_unfold_left`: `1 + a * a⋆ ≤ a⋆`,
   - `star_unfold_right`: `1 + a⋆ * a ≤ a⋆`,
   - `star_ind_left`: `b + a * x ≤ x → a⋆ * b ≤ x`,
   - `star_ind_right`: `b + x * a ≤ x → b * a⋆ ≤ x`.
2. **Order & Equational Calculus:** Reflexivity, transitivity, antisymmetry, join properties,
   monotonicity of `+`, `*`, finite sums, and `kstar`, uniqueness of `kstar`, `0⋆ = 1`, `1⋆ = 1`,
   `a⋆⋆ = a⋆`, `a⋆ * a⋆ = a⋆`, **Denesting** `(a + b)⋆ = a⋆ * (b * a⋆)⋆`, **Sliding**
   `a * (b * a)⋆ = (a * b)⋆ * a`, and **Bisimulation / Simulation**
   (`a * x ≤ x * b → a⋆ * x ≤ x * b⋆` and `a * x = x * b → a⋆ * x = x * b⋆`).
3. **Homomorphisms & Transport:** `KleeneHom` preserving `0, 1, +, *, kstar`, transport of
   `KleeneAlg` across `RingEquiv`, and the canonical `{0, 1}` embedding `boolToKA : BoolKA → K`.
4. **Standard Concrete Instances:**
   - `LangKA Σ`: formal languages `Set (List Σ)` with union, concatenation, and Kleene star.
   - `RelKA α`: binary relations `α → α → Prop` with union, relational composition, and
     `Relation.ReflTransGen`.
   - `BoolKA`: the two-element Boolean Kleene algebra `{false, true}`.
   - `TropicalKA`: the min-plus tropical Kleene algebra over `ENat` (`+ := min`, `* := +`,
     `0 := ⊤`, `1 := 0`, `kstar _ := 0`).
-/

namespace PNP.Kozen94KleeneAlgebraCore

universe u v

/-- Natural additive partial order on an idempotent additive structure: `a ≤ b ↔ a + b = b`. -/
def kleeneLE {K : Type u} [Add K] (a b : K) : Prop :=
  a + b = b

-- Scoped notation `≤ₖ` for the natural Kleene algebra partial order `a + b = b`.
scoped infix:50 " ≤ₖ " => kleeneLE

/-- Kozen's (1994) Kleene algebra typeclass: an idempotent semiring equipped with a unary
Kleene star `kstar` satisfying the left/right unfold and left/right induction axioms. -/
class KleeneAlg (K : Type u) [Semiring K] where
  -- Addition is idempotent: `a + a = a`.
  add_idem : ∀ a : K, a + a = a
  -- Kleene star operation.
  kstar : K → K
  -- Left unfold axiom: `1 + a * a⋆ ≤ a⋆`.
  star_unfold_left : ∀ a : K, 1 + a * kstar a ≤ₖ kstar a
  -- Right unfold axiom: `1 + a⋆ * a ≤ a⋆`.
  star_unfold_right : ∀ a : K, 1 + kstar a * a ≤ₖ kstar a
  -- Left induction quasi-equation: `b + a * x ≤ x → a⋆ * b ≤ x`.
  star_ind_left : ∀ a b x : K, b + a * x ≤ₖ x → kstar a * b ≤ₖ x
  -- Right induction quasi-equation: `b + x * a ≤ x → b * a⋆ ≤ x`.
  star_ind_right : ∀ a b x : K, b + x * a ≤ₖ x → b * kstar a ≤ₖ x

-- Scoped postfix notation `a⋆` for `KleeneAlg.kstar a`.
scoped postfix:max "⋆" => KleeneAlg.kstar

section OrderTheory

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

/-- Left multiplication is monotone under `≤ₖ`. -/
theorem kleeneLE_mul_left (a : K) {b c : K} (hbc : b ≤ₖ c) : a * b ≤ₖ a * c := by
  unfold kleeneLE at *
  rw [← mul_add, hbc]

/-- Right multiplication is monotone under `≤ₖ`. -/
theorem kleeneLE_mul_right {a b : K} (hab : a ≤ₖ b) (c : K) : a * c ≤ₖ b * c := by
  unfold kleeneLE at *
  rw [← add_mul, hab]

/-- Multiplication is monotone in both arguments under `≤ₖ`. -/
theorem kleeneLE_mul_mono {a b c d : K} (hab : a ≤ₖ b) (hcd : c ≤ₖ d) : a * c ≤ₖ b * d :=
  kleeneLE_trans (kleeneLE_mul_right hab c) (kleeneLE_mul_left b hcd)

variable [KleeneAlg K]

/-- Reflexivity of the natural Kleene order `≤ₖ`. -/
theorem kleeneLE_refl (a : K) : a ≤ₖ a :=
  KleeneAlg.add_idem a

/-- Left summand is below the sum: `a ≤ₖ a + b`. -/
theorem kleeneLE_add_left (a b : K) : a ≤ₖ a + b := by
  unfold kleeneLE
  rw [← add_assoc, KleeneAlg.add_idem]

/-- Right summand is below the sum: `b ≤ₖ a + b`. -/
theorem kleeneLE_add_right (a b : K) : b ≤ₖ a + b := by
  rw [add_comm]
  exact kleeneLE_add_left b a

/-- Least upper bound characterization of addition under `≤ₖ`. -/
theorem add_kleeneLE_iff {a b c : K} : a + b ≤ₖ c ↔ a ≤ₖ c ∧ b ≤ₖ c := by
  constructor
  · intro h
    exact ⟨kleeneLE_trans (kleeneLE_add_left a b) h,
      kleeneLE_trans (kleeneLE_add_right a b) h⟩
  · rintro ⟨ha, hb⟩
    unfold kleeneLE at *
    rw [add_assoc, hb, ha]

/-- Addition is monotone in both arguments under `≤ₖ`. -/
theorem kleeneLE_add_mono {a b c d : K} (hab : a ≤ₖ b) (hcd : c ≤ₖ d) : a + c ≤ₖ b + d :=
  add_kleeneLE_iff.mpr
    ⟨kleeneLE_trans hab (kleeneLE_add_left b d),
      kleeneLE_trans hcd (kleeneLE_add_right b d)⟩

/-- Package `kleeneLE` as an explicit `PartialOrder K` without creating global instance diamonds. -/
@[instance_reducible]
def kleenePartialOrder (K : Type u) [Semiring K] [KleeneAlg K] : PartialOrder K where
  le := kleeneLE
  le_refl := kleeneLE_refl
  le_trans := fun _ _ _ => kleeneLE_trans
  le_antisymm := fun _ _ => kleeneLE_antisymm

/-- A finite sum over a `Finset` is bounded above by `c` iff every summand is bounded by `c`. -/
theorem finset_sum_kleeneLE_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) (c : K) :
    (∑ i ∈ s, f i) ≤ₖ c ↔ ∀ i ∈ s, f i ≤ₖ c := by
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_kleeneLE]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_kleeneLE_iff, ih]
    simp

/-- A single term of a finite sum is bounded above by the full sum. -/
theorem single_kleeneLE_finset_sum {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (f : ι → K) :
    f i ≤ₖ ∑ j ∈ s, f j := by
  rw [← Finset.add_sum_erase s f hi]
  exact kleeneLE_add_left _ _

/-- Pointwise monotonicity of finite sums under `≤ₖ`. -/
theorem finset_sum_kleeneLE_mono {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → K)
    (h : ∀ i ∈ s, f i ≤ₖ g i) : (∑ i ∈ s, f i) ≤ₖ ∑ i ∈ s, g i := by
  rw [finset_sum_kleeneLE_iff]
  intro i hi
  exact kleeneLE_trans (h i hi) (single_kleeneLE_finset_sum hi g)

end OrderTheory

section StarCalculus

variable {K : Type u} [Semiring K] [KleeneAlg K]

/-- `1 ≤ₖ a⋆` in every Kleene algebra. -/
theorem one_kleeneLE_star (a : K) : (1 : K) ≤ₖ a⋆ :=
  (add_kleeneLE_iff.mp (KleeneAlg.star_unfold_left a)).1

/-- `a * a⋆ ≤ₖ a⋆` in every Kleene algebra. -/
theorem mul_star_kleeneLE_star (a : K) : a * a⋆ ≤ₖ a⋆ :=
  (add_kleeneLE_iff.mp (KleeneAlg.star_unfold_left a)).2

/-- `a⋆ * a ≤ₖ a⋆` in every Kleene algebra. -/
theorem star_mul_kleeneLE_star (a : K) : a⋆ * a ≤ₖ a⋆ :=
  (add_kleeneLE_iff.mp (KleeneAlg.star_unfold_right a)).2

/-- `a ≤ₖ a⋆` in every Kleene algebra. -/
theorem le_star (a : K) : a ≤ₖ a⋆ := by
  calc
    a = a * 1 := (mul_one a).symm
    _ ≤ₖ a * a⋆ := kleeneLE_mul_left a (one_kleeneLE_star a)
    _ ≤ₖ a⋆ := mul_star_kleeneLE_star a

/-- Exact left unfold equation: `1 + a * a⋆ = a⋆`. -/
theorem star_unfold_left_eq (a : K) : 1 + a * a⋆ = a⋆ := by
  apply kleeneLE_antisymm (KleeneAlg.star_unfold_left a)
  have h : 1 + a * (1 + a * a⋆) ≤ₖ 1 + a * a⋆ := by
    refine add_kleeneLE_iff.mpr ⟨kleeneLE_add_left _ _, ?_⟩
    exact kleeneLE_trans (kleeneLE_mul_left a (KleeneAlg.star_unfold_left a))
      (kleeneLE_add_right _ _)
  simpa only [mul_one] using KleeneAlg.star_ind_left a 1 (1 + a * a⋆) h

/-- Exact right unfold equation: `1 + a⋆ * a = a⋆`. -/
theorem star_unfold_right_eq (a : K) : 1 + a⋆ * a = a⋆ := by
  apply kleeneLE_antisymm (KleeneAlg.star_unfold_right a)
  have h : 1 + (1 + a⋆ * a) * a ≤ₖ 1 + a⋆ * a := by
    refine add_kleeneLE_iff.mpr ⟨kleeneLE_add_left _ _, ?_⟩
    exact kleeneLE_trans (kleeneLE_mul_right (KleeneAlg.star_unfold_right a) a)
      (kleeneLE_add_right _ _)
  simpa only [one_mul] using KleeneAlg.star_ind_right a 1 (1 + a⋆ * a) h

/-- Homogeneous left induction: `a * x ≤ₖ x → a⋆ * x ≤ₖ x`. -/
theorem star_ind_left_hom {a x : K} (h : a * x ≤ₖ x) : a⋆ * x ≤ₖ x :=
  KleeneAlg.star_ind_left a x x (add_kleeneLE_iff.mpr ⟨kleeneLE_refl x, h⟩)

/-- Homogeneous right induction: `x * a ≤ₖ x → x * a⋆ ≤ₖ x`. -/
theorem star_ind_right_hom {a x : K} (h : x * a ≤ₖ x) : x * a⋆ ≤ₖ x :=
  KleeneAlg.star_ind_right a x x (add_kleeneLE_iff.mpr ⟨kleeneLE_refl x, h⟩)

/-- Uniqueness of Kleene star: any element satisfying left unfold and left least-fixpoint
induction equals `a⋆`. -/
theorem star_unique {a s : K} (hunfold : 1 + a * s ≤ₖ s)
    (hind : ∀ x : K, 1 + a * x ≤ₖ x → s ≤ₖ x) : s = a⋆ := by
  apply kleeneLE_antisymm
  · exact hind (a⋆) (KleeneAlg.star_unfold_left a)
  · simpa only [mul_one] using KleeneAlg.star_ind_left a 1 s hunfold

/-- Monotonicity of Kleene star: `a ≤ₖ b → a⋆ ≤ₖ b⋆`. -/
theorem star_mono {a b : K} (hab : a ≤ₖ b) : a⋆ ≤ₖ b⋆ := by
  have h : 1 + a * b⋆ ≤ₖ b⋆ :=
    add_kleeneLE_iff.mpr
      ⟨one_kleeneLE_star b,
        kleeneLE_trans (kleeneLE_mul_right hab (b⋆)) (mul_star_kleeneLE_star b)⟩
  simpa only [mul_one] using KleeneAlg.star_ind_left a 1 (b⋆) h

/-- `0⋆ = 1` in every Kleene algebra. -/
theorem star_zero : (0 : K)⋆ = 1 := by
  apply kleeneLE_antisymm
  · have h : (1 : K) + 0 * 1 ≤ₖ 1 := by
      simp [kleeneLE_refl]
    simpa only [mul_one] using KleeneAlg.star_ind_left 0 1 1 h
  · exact one_kleeneLE_star 0

/-- `1⋆ = 1` in every Kleene algebra. -/
theorem star_one : (1 : K)⋆ = 1 := by
  apply kleeneLE_antisymm
  · have h : (1 : K) + 1 * 1 ≤ₖ 1 := by
      rw [mul_one, KleeneAlg.add_idem]
      exact kleeneLE_refl 1
    simpa only [mul_one] using KleeneAlg.star_ind_left 1 1 1 h
  · exact one_kleeneLE_star 1

/-- Multiplicative idempotence of star: `a⋆ * a⋆ = a⋆`. -/
theorem star_mul_star (a : K) : a⋆ * a⋆ = a⋆ := by
  apply kleeneLE_antisymm
  · exact star_ind_left_hom (mul_star_kleeneLE_star a)
  · calc
      a⋆ = a⋆ * 1 := (mul_one _).symm
      _ ≤ₖ a⋆ * a⋆ := kleeneLE_mul_left (a⋆) (one_kleeneLE_star a)

/-- Idempotence of Kleene star: `(a⋆)⋆ = a⋆`. -/
theorem star_idem (a : K) : (a⋆)⋆ = a⋆ := by
  apply kleeneLE_antisymm
  · have h : 1 + a⋆ * a⋆ ≤ₖ a⋆ := by
      rw [star_mul_star]
      exact add_kleeneLE_iff.mpr ⟨one_kleeneLE_star a, kleeneLE_refl (a⋆)⟩
    simpa only [mul_one] using KleeneAlg.star_ind_left (a⋆) 1 (a⋆) h
  · exact le_star (a⋆)

/-- Left simulation (inequational bisimulation): `a * x ≤ₖ x * b → a⋆ * x ≤ₖ x * b⋆`. -/
theorem star_sim_left {a b x : K} (h : a * x ≤ₖ x * b) : a⋆ * x ≤ₖ x * b⋆ := by
  apply KleeneAlg.star_ind_left a x (x * b⋆)
  refine add_kleeneLE_iff.mpr ⟨?_, ?_⟩
  · calc
      x = x * 1 := (mul_one x).symm
      _ ≤ₖ x * b⋆ := kleeneLE_mul_left x (one_kleeneLE_star b)
  · calc
      a * (x * b⋆) = (a * x) * b⋆ := (mul_assoc a x (b⋆)).symm
      _ ≤ₖ (x * b) * b⋆ := kleeneLE_mul_right h (b⋆)
      _ = x * (b * b⋆) := mul_assoc x b (b⋆)
      _ ≤ₖ x * b⋆ := kleeneLE_mul_left x (mul_star_kleeneLE_star b)

/-- Right simulation (inequational bisimulation): `x * b ≤ₖ a * x → x * b⋆ ≤ₖ a⋆ * x`. -/
theorem star_sim_right {a b x : K} (h : x * b ≤ₖ a * x) : x * b⋆ ≤ₖ a⋆ * x := by
  apply KleeneAlg.star_ind_right b x (a⋆ * x)
  refine add_kleeneLE_iff.mpr ⟨?_, ?_⟩
  · calc
      x = 1 * x := (one_mul x).symm
      _ ≤ₖ a⋆ * x := kleeneLE_mul_right (one_kleeneLE_star a) x
  · calc
      (a⋆ * x) * b = a⋆ * (x * b) := mul_assoc (a⋆) x b
      _ ≤ₖ a⋆ * (a * x) := kleeneLE_mul_left (a⋆) h
      _ = (a⋆ * a) * x := (mul_assoc (a⋆) a x).symm
      _ ≤ₖ a⋆ * x := kleeneLE_mul_right (star_mul_kleeneLE_star a) x

/-- Kozen's Bisimulation Rule: `a * x = x * b → a⋆ * x = x * b⋆`. -/
theorem star_bisim {a b x : K} (h : a * x = x * b) : a⋆ * x = x * b⋆ :=
  kleeneLE_antisymm
    (star_sim_left (h ▸ kleeneLE_refl (a * x)))
    (star_sim_right (h ▸ kleeneLE_refl (a * x)))

/-- Kozen's Sliding Rule: `a * (b * a)⋆ = (a * b)⋆ * a`. -/
theorem star_slide (a b : K) : a * (b * a)⋆ = (a * b)⋆ * a :=
  (star_bisim (mul_assoc a b a)).symm

/-- Kozen's Denesting Rule: `(a + b)⋆ = a⋆ * (b * a⋆)⋆`. -/
theorem star_denest (a b : K) : (a + b)⋆ = a⋆ * (b * a⋆)⋆ := by
  apply kleeneLE_antisymm
  · have h : 1 + (a + b) * (a⋆ * (b * a⋆)⋆) ≤ₖ a⋆ * (b * a⋆)⋆ := by
      refine add_kleeneLE_iff.mpr ⟨?_, ?_⟩
      · calc
          (1 : K) = 1 * 1 := (mul_one 1).symm
          _ ≤ₖ a⋆ * (b * a⋆)⋆ := kleeneLE_mul_mono (one_kleeneLE_star a) (one_kleeneLE_star _)
      · rw [add_mul]
        refine add_kleeneLE_iff.mpr ⟨?_, ?_⟩
        · rw [← mul_assoc]
          exact kleeneLE_mul_right (mul_star_kleeneLE_star a) _
        · calc
            b * (a⋆ * (b * a⋆)⋆) = 1 * ((b * a⋆) * (b * a⋆)⋆) := by rw [one_mul, mul_assoc]
            _ ≤ₖ a⋆ * (b * a⋆)⋆ :=
              kleeneLE_mul_mono (one_kleeneLE_star a) (mul_star_kleeneLE_star (b * a⋆))
    simpa only [mul_one] using KleeneAlg.star_ind_left (a + b) 1 (a⋆ * (b * a⋆)⋆) h
  · have ha : a⋆ ≤ₖ (a + b)⋆ := star_mono (kleeneLE_add_left a b)
    have hb : b * a⋆ ≤ₖ (a + b)⋆ := by
      calc
        b * a⋆ ≤ₖ (a + b) * (a + b)⋆ := kleeneLE_mul_mono (kleeneLE_add_right a b) ha
        _ ≤ₖ (a + b)⋆ := mul_star_kleeneLE_star (a + b)
    have hba : (b * a⋆)⋆ ≤ₖ (a + b)⋆ :=
      kleeneLE_trans (star_mono hb) (by rw [star_idem]; exact kleeneLE_refl _)
    calc
      a⋆ * (b * a⋆)⋆ ≤ₖ (a + b)⋆ * (a + b)⋆ := kleeneLE_mul_mono ha hba
      _ = (a + b)⋆ := star_mul_star (a + b)

/-- Symmetric denesting rule: `(a + b)⋆ = (a⋆ * b)⋆ * a⋆`. -/
theorem star_denest_right (a b : K) : (a + b)⋆ = (a⋆ * b)⋆ * a⋆ := by
  rw [star_denest, star_slide]

/-- Product-of-stars absorption: `(a⋆ * b⋆)⋆ = (a + b)⋆`. -/
theorem star_mul_star_star (a b : K) : (a⋆ * b⋆)⋆ = (a + b)⋆ := by
  apply kleeneLE_antisymm
  · have h1 : a⋆ * b⋆ ≤ₖ (a + b)⋆ := by
      calc
        a⋆ * b⋆ ≤ₖ (a + b)⋆ * (a + b)⋆ :=
          kleeneLE_mul_mono (star_mono (kleeneLE_add_left a b))
            (star_mono (kleeneLE_add_right a b))
        _ = (a + b)⋆ := star_mul_star (a + b)
    exact kleeneLE_trans (star_mono h1) (by rw [star_idem]; exact kleeneLE_refl _)
  · apply star_mono
    refine add_kleeneLE_iff.mpr ⟨?_, ?_⟩
    · calc
        a = a * 1 := (mul_one a).symm
        _ ≤ₖ a⋆ * b⋆ := kleeneLE_mul_mono (le_star a) (one_kleeneLE_star b)
    · calc
        b = 1 * b := (one_mul b).symm
        _ ≤ₖ a⋆ * b⋆ := kleeneLE_mul_mono (one_kleeneLE_star a) (le_star b)

end StarCalculus

section Homomorphisms

/-- A Kleene algebra homomorphism preserves `0, 1, +, *`, and `kstar`. -/
structure KleeneHom (K₁ : Type u) (K₂ : Type v) [Semiring K₁] [Semiring K₂]
    [KleeneAlg K₁] [KleeneAlg K₂] extends K₁ →+* K₂ where
  -- Preservation of the Kleene star operation.
  map_kstar' : ∀ a : K₁, toFun (a⋆) = (toFun a)⋆

/-- Application lemma for `KleeneHom` preserving Kleene star. -/
theorem KleeneHom.map_kstar {K₁ : Type u} {K₂ : Type v} [Semiring K₁] [Semiring K₂]
    [KleeneAlg K₁] [KleeneAlg K₂]
    (f : KleeneHom K₁ K₂) (a : K₁) : f.toRingHom (a⋆) = (f.toRingHom a)⋆ :=
  f.map_kstar' a

/-- Any ring homomorphism between Kleene algebras is monotone for `≤ₖ`. -/
theorem ringHom_kleeneLE {K₁ : Type u} {K₂ : Type v} [Semiring K₁] [Semiring K₂]
    [KleeneAlg K₁] [KleeneAlg K₂]
    (f : K₁ →+* K₂) {a b : K₁} (h : a ≤ₖ b) : f a ≤ₖ f b := by
  unfold kleeneLE at *
  rw [← map_add, h]

/-- Transport a `KleeneAlg` instance across a `RingEquiv`. -/
@[instance_reducible]
def kleeneAlgOfRingEquiv {K₁ : Type u} {K₂ : Type v} [Semiring K₁] [KleeneAlg K₁] [Semiring K₂]
    (e : K₁ ≃+* K₂) : KleeneAlg K₂ where
  add_idem a := by
    rw [← e.apply_symm_apply a, ← map_add, KleeneAlg.add_idem]
  kstar a := e ((e.symm a)⋆)
  star_unfold_left a := by
    unfold kleeneLE
    have h := KleeneAlg.star_unfold_left (e.symm a)
    unfold kleeneLE at h
    have := congrArg e h
    simpa only [map_add, map_one, map_mul, e.apply_symm_apply] using this
  star_unfold_right a := by
    unfold kleeneLE
    have h := KleeneAlg.star_unfold_right (e.symm a)
    unfold kleeneLE at h
    have := congrArg e h
    simpa only [map_add, map_one, map_mul, e.apply_symm_apply] using this
  star_ind_left a b x h := by
    unfold kleeneLE at *
    have h' : e.symm b + e.symm a * e.symm x ≤ₖ e.symm x := by
      unfold kleeneLE
      have := congrArg e.symm h
      simpa only [map_add, map_mul] using this
    have hind := KleeneAlg.star_ind_left (e.symm a) (e.symm b) (e.symm x) h'
    unfold kleeneLE at hind
    have := congrArg e hind
    simpa only [map_add, map_mul, e.apply_symm_apply] using this
  star_ind_right a b x h := by
    unfold kleeneLE at *
    have h' : e.symm b + e.symm x * e.symm a ≤ₖ e.symm x := by
      unfold kleeneLE
      have := congrArg e.symm h
      simpa only [map_add, map_mul] using this
    have hind := KleeneAlg.star_ind_right (e.symm a) (e.symm b) (e.symm x) h'
    unfold kleeneLE at hind
    have := congrArg e hind
    simpa only [map_add, map_mul, e.apply_symm_apply] using this

end Homomorphisms

/-! ## Concrete Standard Models of Kozen's Kleene Algebra -/

section BoolModel

/-- The two-element Boolean Kleene algebra `{false, true}` (`+ = ||`, `* = &&`, `0 = false`,
`1 = true`, `b⋆ = true`). -/
@[ext]
structure BoolKA where
  -- Underlying Boolean value.
  val : Bool
  deriving DecidableEq, Repr

instance : Fintype BoolKA where
  elems := {⟨false⟩, ⟨true⟩}
  complete := by
    rintro ⟨b⟩
    cases b <;> simp

instance : Zero BoolKA := ⟨⟨false⟩⟩
instance : One BoolKA := ⟨⟨true⟩⟩
instance : Add BoolKA := ⟨fun a b => ⟨a.val || b.val⟩⟩
instance : Mul BoolKA := ⟨fun a b => ⟨a.val && b.val⟩⟩

instance : Semiring BoolKA where
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by rintro ⟨a⟩; cases a <;> rfl
  add_zero := by rintro ⟨a⟩; cases a <;> rfl
  nsmul := nsmulRec
  add_comm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  zero_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_zero := by rintro ⟨a⟩; cases a <;> rfl
  one_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_one := by rintro ⟨a⟩; cases a <;> rfl
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl

instance : KleeneAlg BoolKA where
  add_idem := by rintro ⟨a⟩; cases a <;> rfl
  kstar _ := ⟨true⟩
  star_unfold_left := by rintro ⟨a⟩; cases a <;> rfl
  star_unfold_right := by rintro ⟨a⟩; cases a <;> rfl
  star_ind_left := by
    rintro ⟨a⟩ ⟨b⟩ ⟨x⟩ h
    cases a <;> cases b <;> cases x <;> first | rfl | cases h
  star_ind_right := by
    rintro ⟨a⟩ ⟨b⟩ ⟨x⟩ h
    cases a <;> cases b <;> cases x <;> first | rfl | cases h

/-- Embed a `Bool` into any Kleene algebra via `false ↦ 0`, `true ↦ 1`. -/
def boolToKA {K : Type u} [Semiring K] (b : Bool) : K :=
  if b then 1 else 0

/-- `boolToKA` maps `false` to `0`. -/
@[simp] theorem boolToKA_false {K : Type u} [Semiring K] : boolToKA (K := K) false = 0 := rfl

/-- `boolToKA` maps `true` to `1`. -/
@[simp] theorem boolToKA_true {K : Type u} [Semiring K] : boolToKA (K := K) true = 1 := rfl

/-- `boolToKA` is central in every semiring: `boolToKA b * x = x * boolToKA b`. -/
theorem boolToKA_comm {K : Type u} [Semiring K] (b : Bool) (x : K) :
    boolToKA b * x = x * boolToKA b := by
  cases b <;> simp

/-- `boolToKA` turns Boolean disjunction into Kleene addition. -/
theorem boolToKA_or {K : Type u} [Semiring K] [KleeneAlg K] (a b : Bool) :
    boolToKA (K := K) (a || b) = boolToKA a + boolToKA b := by
  cases a <;> cases b <;> simp [KleeneAlg.add_idem]

/-- `boolToKA` turns Boolean conjunction into Kleene multiplication. -/
theorem boolToKA_and {K : Type u} [Semiring K] (a b : Bool) :
    boolToKA (K := K) (a && b) = boolToKA a * boolToKA b := by
  cases a <;> cases b <;> simp

/-- The canonical Kleene algebra homomorphism `BoolKA → K` sending `⟨false⟩ ↦ 0` and `⟨true⟩ ↦ 1`. -/
def boolKAHom (K : Type u) [Semiring K] [KleeneAlg K] : KleeneHom BoolKA K where
  toFun b := boolToKA b.val
  map_one' := rfl
  map_mul' a b := boolToKA_and a.val b.val
  map_zero' := rfl
  map_add' a b := boolToKA_or a.val b.val
  map_kstar' a := by
    cases a with
    | mk v =>
      cases v
      · exact star_zero.symm
      · exact star_one.symm

/-- Summing `boolToKA (p i)` over a `Finset` equals `boolToKA (decide (∃ i ∈ s, p i = true))`. -/
theorem sum_boolToKA_eq_exists {K : Type u} [Semiring K] [KleeneAlg K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → Bool) :
    (∑ i ∈ s, boolToKA (K := K) (p i)) = boolToKA (decide (∃ i ∈ s, p i = true)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← boolToKA_or]
    congr 1
    by_cases hpa : p a = true
    · simp [hpa]
    · simp [hpa]

end BoolModel

section LanguageModel

/-- Formal languages over an alphabet `α` equipped with Kozen's Kleene algebra structure. -/
@[ext]
structure LangKA (α : Type u) : Type u where
  -- Underlying set of finite words over `α`.
  carrier : Set (List α)

namespace LangKA

variable {α : Type u}

/-- Language concatenation: `{w | ∃ u ∈ L₁, ∃ v ∈ L₂, w = u ++ v}`. -/
def mulCarrier (L₁ L₂ : Set (List α)) : Set (List α) :=
  {w | ∃ u ∈ L₁, ∃ v ∈ L₂, w = u ++ v}

/-- Language Kleene star: `{w | ∃ ws, (∀ u ∈ ws, u ∈ L) ∧ w = ws.flatten}`. -/
def starCarrier (L : Set (List α)) : Set (List α) :=
  {w | ∃ ws : List (List α), (∀ u ∈ ws, u ∈ L) ∧ w = ws.flatten}

/-- Singleton-symbol language `{[a]}`. -/
def singleton (a : α) : LangKA α :=
  ⟨{[a]}⟩

instance : Zero (LangKA α) := ⟨⟨∅⟩⟩
instance : One (LangKA α) := ⟨⟨{[]}⟩⟩
instance : Add (LangKA α) := ⟨fun L₁ L₂ => ⟨L₁.carrier ∪ L₂.carrier⟩⟩
instance : Mul (LangKA α) := ⟨fun L₁ L₂ => ⟨mulCarrier L₁.carrier L₂.carrier⟩⟩

/-- Simplification lemma for `0` in `LangKA α`. -/
@[simp] theorem zero_carrier : (0 : LangKA α).carrier = ∅ := rfl

/-- Simplification lemma for `1` in `LangKA α`. -/
@[simp] theorem one_carrier : (1 : LangKA α).carrier = {[]} := rfl

/-- Simplification lemma for `+` in `LangKA α`. -/
@[simp] theorem add_carrier (L₁ L₂ : LangKA α) : (L₁ + L₂).carrier = L₁.carrier ∪ L₂.carrier := rfl

/-- Simplification lemma for `*` in `LangKA α`. -/
@[simp] theorem mul_carrier (L₁ L₂ : LangKA α) :
    (L₁ * L₂).carrier = mulCarrier L₁.carrier L₂.carrier := rfl

instance : Semiring (LangKA α) where
  add_assoc a b c := by ext w; simp [Set.union_assoc]
  zero_add a := by ext w; simp
  add_zero a := by ext w; simp
  nsmul := nsmulRec
  add_comm a b := by ext w; simp [Set.union_comm]
  mul_assoc a b c := by
    ext w
    simp only [mul_carrier, mulCarrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, v, hv, rfl⟩
      exact ⟨u₁, hu₁, u₂ ++ v, ⟨u₂, hu₂, v, hv, rfl⟩, List.append_assoc u₁ u₂ v⟩
    · rintro ⟨u₁, hu₁, v, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, v₂, hv₂, (List.append_assoc u₁ u₂ v₂).symm⟩
  zero_mul a := by ext w; simp [mulCarrier]
  mul_zero a := by ext w; simp [mulCarrier]
  one_mul a := by
    ext w
    simp only [mul_carrier, one_carrier, mulCarrier, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl, v, hv, rfl⟩; exact hv
    · intro hw; exact ⟨[], rfl, w, hw, rfl⟩
  mul_one a := by
    ext w
    simp only [mul_carrier, one_carrier, mulCarrier, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, v, rfl, rfl⟩; simpa using hu
    · intro hw; exact ⟨w, hw, [], rfl, (List.append_nil w).symm⟩
  left_distrib a b c := by
    ext w
    simp only [mul_carrier, add_carrier, mulCarrier, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨u, hu, v, hv | hv, rfl⟩
      · exact Or.inl ⟨u, hu, v, hv, rfl⟩
      · exact Or.inr ⟨u, hu, v, hv, rfl⟩
    · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
      · exact ⟨u, hu, v, Or.inl hv, rfl⟩
      · exact ⟨u, hu, v, Or.inr hv, rfl⟩
  right_distrib a b c := by
    ext w
    simp only [mul_carrier, add_carrier, mulCarrier, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨u, hu | hu, v, hv, rfl⟩
      · exact Or.inl ⟨u, hu, v, hv, rfl⟩
      · exact Or.inr ⟨u, hu, v, hv, rfl⟩
    · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
      · exact ⟨u, Or.inl hu, v, hv, rfl⟩
      · exact ⟨u, Or.inr hu, v, hv, rfl⟩

/-- `kleeneLE` on `LangKA α` coincides with set inclusion of carriers. -/
theorem kleeneLE_iff_subset {L₁ L₂ : LangKA α} : L₁ ≤ₖ L₂ ↔ L₁.carrier ⊆ L₂.carrier := by
  constructor
  · intro h w hw
    have : w ∈ (L₁ + L₂).carrier := Or.inl hw
    rwa [h] at this
  · intro h
    ext w
    constructor
    · rintro (hw | hw)
      · exact h hw
      · exact hw
    · exact Or.inr

instance : KleeneAlg (LangKA α) where
  add_idem a := by ext w; simp [HAdd.hAdd, Add.add]
  kstar a := ⟨starCarrier a.carrier⟩
  star_unfold_left a := by
    rw [kleeneLE_iff_subset]
    rintro w (rfl | ⟨u, hu, v, ⟨ws, hws, rfl⟩, rfl⟩)
    · exact ⟨[], by simp, rfl⟩
    · refine ⟨u :: ws, ?_, rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · exact hws x hx'
  star_unfold_right a := by
    rw [kleeneLE_iff_subset]
    rintro w (rfl | ⟨u, ⟨ws, hws, rfl⟩, v, hv, rfl⟩)
    · exact ⟨[], by simp, rfl⟩
    · refine ⟨ws ++ [v], ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hws x hx'
        · rw [List.mem_singleton.mp hx']; exact hv
      · simp
  star_ind_left a b x h := by
    rw [kleeneLE_iff_subset] at h ⊢
    rintro w ⟨u, ⟨ws, hws, rfl⟩, v, hv, rfl⟩
    induction ws generalizing v with
    | nil =>
      simpa using h (Or.inl hv)
    | cons u₁ ws ih =>
      have hu₁ : u₁ ∈ a.carrier := hws u₁ (by simp)
      have hws' : ∀ z ∈ ws, z ∈ a.carrier := fun z hz => hws z (by simp [hz])
      have hv' : ws.flatten ++ v ∈ x.carrier := ih hws' v hv
      have : u₁ ++ (ws.flatten ++ v) ∈ (b + a * x).carrier :=
        Or.inr ⟨u₁, hu₁, ws.flatten ++ v, hv', rfl⟩
      simpa [List.append_assoc] using h this
  star_ind_right a b x h := by
    rw [kleeneLE_iff_subset] at h ⊢
    rintro w ⟨u, hu, v, ⟨ws, hws, rfl⟩, rfl⟩
    induction ws using List.reverseRecOn with
    | nil =>
      simpa using h (Or.inl hu)
    | append_singleton ws z ih =>
      have hws' : ∀ y ∈ ws, y ∈ a.carrier := fun y hy => hws y (by simp [hy])
      have hz : z ∈ a.carrier := hws z (by simp)
      have hu' : u ++ ws.flatten ∈ x.carrier := ih hws'
      have : (u ++ ws.flatten) ++ z ∈ (b + x * a).carrier :=
        Or.inr ⟨u ++ ws.flatten, hu', z, hz, rfl⟩
      simpa [List.append_assoc] using h this

/-- Simplification lemma for `kstar` in `LangKA α`. -/
@[simp] theorem star_carrier (L : LangKA α) : (L⋆).carrier = starCarrier L.carrier := rfl

/-- Membership in `boolToKA b` inside `LangKA α`. -/
theorem mem_boolToKA (b : Bool) (w : List α) :
    w ∈ (boolToKA (K := LangKA α) b).carrier ↔ b = true ∧ w = [] := by
  cases b <;> simp

/-- Membership in a finite sum inside `LangKA α`. -/
theorem mem_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → LangKA α) (w : List α) :
    w ∈ (∑ i ∈ s, f i).carrier ↔ ∃ i ∈ s, w ∈ (f i).carrier := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_carrier, Set.mem_union, ih]
    simp

end LangKA

end LanguageModel

section RelationModel

/-- Binary relations on a type `α` equipped with Kozen's Kleene algebra structure
(`0 := ⊥`, `1 := Eq`, `+ := ∨`, `* := Relation.Comp`, `kstar := Relation.ReflTransGen`). -/
@[ext]
structure RelKA (α : Type u) : Type u where
  -- Underlying binary predicate on `α`.
  rel : α → α → Prop

namespace RelKA

variable {α : Type u}

/-- Relational composition of two binary predicates. -/
def comp (R S : α → α → Prop) (x z : α) : Prop :=
  ∃ y, R x y ∧ S y z

instance : Zero (RelKA α) := ⟨⟨fun _ _ => False⟩⟩
instance : One (RelKA α) := ⟨⟨Eq⟩⟩
instance : Add (RelKA α) := ⟨fun R S => ⟨fun x y => R.rel x y ∨ S.rel x y⟩⟩
instance : Mul (RelKA α) := ⟨fun R S => ⟨comp R.rel S.rel⟩⟩

/-- Simplification lemma for `0` in `RelKA α`. -/
@[simp] theorem zero_rel (x y : α) : (0 : RelKA α).rel x y ↔ False := Iff.rfl

/-- Simplification lemma for `1` in `RelKA α`. -/
@[simp] theorem one_rel (x y : α) : (1 : RelKA α).rel x y ↔ x = y := Iff.rfl

/-- Simplification lemma for `+` in `RelKA α`. -/
@[simp] theorem add_rel (R S : RelKA α) (x y : α) : (R + S).rel x y ↔ R.rel x y ∨ S.rel x y :=
  Iff.rfl

/-- Simplification lemma for `*` in `RelKA α`. -/
@[simp] theorem mul_rel (R S : RelKA α) (x y : α) : (R * S).rel x y ↔ comp R.rel S.rel x y :=
  Iff.rfl

instance : Semiring (RelKA α) where
  add_assoc a b c := by ext x y; simp [or_assoc]
  zero_add a := by ext x y; simp
  add_zero a := by ext x y; simp
  nsmul := nsmulRec
  add_comm a b := by ext x y; simp [or_comm]
  mul_assoc a b c := by
    ext x w
    simp only [mul_rel, comp]
    constructor
    · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩; exact ⟨y, hxy, z, hyz, hzw⟩
    · rintro ⟨y, hxy, z, hyz, hzw⟩; exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
  zero_mul a := by ext x y; simp [comp]
  mul_zero a := by ext x y; simp [comp]
  one_mul a := by
    ext x y
    simp only [mul_rel, one_rel, comp]
    constructor
    · rintro ⟨z, rfl, hzy⟩; exact hzy
    · intro hxy; exact ⟨x, rfl, hxy⟩
  mul_one a := by
    ext x y
    simp only [mul_rel, one_rel, comp]
    constructor
    · rintro ⟨z, hxz, rfl⟩; exact hxz
    · intro hxy; exact ⟨y, hxy, rfl⟩
  left_distrib a b c := by
    ext x z
    simp only [mul_rel, add_rel, comp]
    constructor
    · rintro ⟨y, hxy, hyz | hyz⟩
      · exact Or.inl ⟨y, hxy, hyz⟩
      · exact Or.inr ⟨y, hxy, hyz⟩
    · rintro (⟨y, hxy, hyz⟩ | ⟨y, hxy, hyz⟩)
      · exact ⟨y, hxy, Or.inl hyz⟩
      · exact ⟨y, hxy, Or.inr hyz⟩
  right_distrib a b c := by
    ext x z
    simp only [mul_rel, add_rel, comp]
    constructor
    · rintro ⟨y, hxy | hxy, hyz⟩
      · exact Or.inl ⟨y, hxy, hyz⟩
      · exact Or.inr ⟨y, hxy, hyz⟩
    · rintro (⟨y, hxy, hyz⟩ | ⟨y, hxy, hyz⟩)
      · exact ⟨y, Or.inl hxy, hyz⟩
      · exact ⟨y, Or.inr hxy, hyz⟩

/-- `kleeneLE` on `RelKA α` coincides with pointwise implication of relations. -/
theorem kleeneLE_iff_imp {R S : RelKA α} : R ≤ₖ S ↔ ∀ x y, R.rel x y → S.rel x y := by
  constructor
  · intro h x y hxy
    have hEq := congrFun (congrFun (congrArg RelKA.rel h) x) y
    exact hEq.mp (Or.inl hxy)
  · intro h
    ext x y
    constructor
    · rintro (hxy | hxy)
      · exact h x y hxy
      · exact hxy
    · exact Or.inr

instance : KleeneAlg (RelKA α) where
  add_idem a := by ext x y; simp
  kstar R := ⟨Relation.ReflTransGen R.rel⟩
  star_unfold_left R := by
    rw [kleeneLE_iff_imp]
    rintro x z (rfl | ⟨y, hxy, hyz⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hxy hyz
  star_unfold_right R := by
    rw [kleeneLE_iff_imp]
    rintro x z (rfl | ⟨y, hxy, hyz⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hxy hyz
  star_ind_left R B X h := by
    rw [kleeneLE_iff_imp] at h ⊢
    rintro x z ⟨y, hxy, hyz⟩
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact h y z (Or.inl hyz)
    | @head a b hab _ ih =>
      exact h a z (Or.inr ⟨b, hab, ih⟩)
  star_ind_right R B X h := by
    rw [kleeneLE_iff_imp] at h ⊢
    rintro x z ⟨y, hxy, hyz⟩
    induction hyz with
    | refl =>
      exact h x y (Or.inl hxy)
    | @tail b c _ hbc ih =>
      exact h x c (Or.inr ⟨b, ih, hbc⟩)

/-- Explicit reflexive-transitive closure characterization of `kstar` in `RelKA α`. -/
@[simp] theorem star_rel (R : RelKA α) : (R⋆).rel = Relation.ReflTransGen R.rel := rfl

end RelKA

end RelationModel

section TropicalModel

/-- The min-plus tropical Kleene algebra over `ℕ ∪ {∞}` (`0 := infty`, `1 := fin 0`,
`+ := min`, `* := +`, `kstar _ := fin 0`), modeling shortest-path weights in non-negative
weighted graphs. -/
inductive TropicalKA : Type where
  -- Finite non-negative path weight.
  | fin : ℕ → TropicalKA
  -- Infinite weight (no path), acting as the additive zero `0`.
  | infty : TropicalKA
  deriving DecidableEq, Repr

namespace TropicalKA

/-- Tropical addition (`min` on `ℕ ∪ {∞}`). -/
def tadd : TropicalKA → TropicalKA → TropicalKA
  | infty, y => y
  | x, infty => x
  | fin m, fin n => fin (min m n)

/-- Tropical multiplication (`+` on `ℕ ∪ {∞}`, with `∞` absorbing). -/
def tmul : TropicalKA → TropicalKA → TropicalKA
  | infty, _ => infty
  | _, infty => infty
  | fin m, fin n => fin (m + n)

instance : Zero TropicalKA := ⟨infty⟩
instance : One TropicalKA := ⟨fin 0⟩
instance : Add TropicalKA := ⟨tadd⟩
instance : Mul TropicalKA := ⟨tmul⟩

/-- Simplification lemma for `0` in `TropicalKA`. -/
@[simp] theorem zero_eq : (0 : TropicalKA) = infty := rfl

/-- Simplification lemma for `1` in `TropicalKA`. -/
@[simp] theorem one_eq : (1 : TropicalKA) = fin 0 := rfl

/-- Simplification lemma for `+` in `TropicalKA`. -/
@[simp] theorem add_eq (a b : TropicalKA) : a + b = tadd a b := rfl

/-- Simplification lemma for `*` in `TropicalKA`. -/
@[simp] theorem mul_eq (a b : TropicalKA) : a * b = tmul a b := rfl

instance : Semiring TropicalKA where
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [tadd, min_assoc]
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by
    cases a <;> cases b <;> simp [tadd, min_comm]
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [tmul, Nat.add_assoc]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by cases a <;> simp [tmul]
  mul_one a := by cases a <;> simp [tmul]
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp [tadd, tmul]
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp [tadd, tmul]

instance : KleeneAlg TropicalKA where
  add_idem a := by
    cases a <;> simp [tadd]
  kstar _ := fin 0
  star_unfold_left a := by
    cases a <;> simp [kleeneLE, tadd, tmul]
  star_unfold_right a := by
    cases a <;> simp [kleeneLE, tadd, tmul]
  star_ind_left a b x h := by
    unfold kleeneLE at h ⊢
    cases a <;> cases b <;> cases x <;> simp [tadd, tmul] at h ⊢ <;> omega
  star_ind_right a b x h := by
    unfold kleeneLE at h ⊢
    cases a <;> cases b <;> cases x <;> simp [tadd, tmul] at h ⊢ <;> omega

end TropicalKA

end TropicalModel

end PNP.Kozen94KleeneAlgebraCore
