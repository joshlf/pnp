/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.ChienSinclairPIAlgebraDetLBCore

/-!
# Bläser Noncommutative Algebras, `Lemma 3`, and Hensel–Newton Wedderburn–Malcev Core

This module builds the algebraic foundation for Markus Bläser's complete complexity dichotomy
for the noncommutative Cayley determinant (*Noncommutativity Makes Determinants Hard*,
*ECCC* `TR12-142` https://eccc.weizmann.ac.il/report/2012/142/ , *ICALP '13* LNCS 7965:156–167,
`doi:10.1007/978-3-642-39206-1_15`, *Inf. Comput.* 243:133–144, 2015,
`doi:10.1016/j.ic.2014.12.010`):

1. **Cayley Determinant, Commutator Ideal, Nilpotency Index, & `ncDet` Bridge (`Section 1`):**
   - Defines row-ordered `cayleyDet` and `cayleyPerm` over arbitrary associative rings `[Ring A]`,
     matching `Matrix.det` over `[CommRing A]` and `ChienSinclairPIAlgebraDetLBCore.ncDet` via
     `ncEvalAlg`.
   - Defines the two-sided commutator ideal `commIdeal A`, exact `WithTop Nat` nilpotency index
     `nilpotencyIndex I` (minimal `s ≥ 1` with `I ^ s = ⊥`), the list-product ideal-power lemma
     (`list_prod_eq_zero_of_count_mem_ideal`), and complete ideals of noncommuting elements
     `IsCompleteNoncommIdeal B J`.
2. **Inline Artin–Wedderburn & Characteristic-Free `Lemma 3` (`Section 2`):**
   - Proves unit lifting modulo nilpotent two-sided ideals (`liftUnitOfQuotUnit`).
   - Constructs explicit invertible witness matrices `i₀ = I + E_{0,1}` and `j₀ = swap(0, 1)`
     in `M_s(D)` (`s ≥ 2`), proving `(1 - i₀ j₀ i₀⁻¹ j₀⁻¹)^6` is a nonzero idempotent over
     **every** division ring `D` (including `char = 2`), alongside the division-ring witness.
   - Derives Bläser's `Lemma 3` (`blaser_lemma3`): for every finite-dimensional associative
     `k`-algebra `A`, `A / rad A` is noncommutative iff there exist units `i, j ∈ Aˣ` with
     `1 - i j i⁻¹ j⁻¹` non-nilpotent.
3. **Inline Characteristic-Free Hensel (`3e^2 - 2e^3`) & Newton Commutative Wedderburn–Malcev
   Splitting (`Section 3`):**
   - Proves the exact characteristic-free Hensel idempotent identity
     `(3e^2 - 2e^3)^2 - (3e^2 - 2e^3) = (4(e^2 - e) - 3)(e^2 - e)^2` and inductively lifts
     orthogonal idempotents modulo `Ring.jacobson A` inside Peirce corners.
   - Lifts primitive elements of finite separable extensions (`Algebra.IsSeparable`,
     `Field.exists_primitive_element`) via quadratic Taylor–Newton iteration inside `k[x₀]`,
     establishing the commutative Wedderburn–Malcev splitting `A = B ⊕ rad A` over every
     `PerfectField k`, plus explicit `M_2`, `UT_3`, `UT_4`, and exterior `Λ_6` witnesses.
-/

set_option autoImplicit false

namespace PNP.Blaser13NoncommAlgebraWedderburnCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.ChienSinclairPIAlgebraDetLBCore

/-! ## Section 1: Cayley Determinant, Commutator Ideal, Nilpotency Index, & `ncDet` Bridge -/

private theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by
  split_ifs
  rfl

private theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  split_ifs
  rfl

/-- Row-ordered noncommutative Cayley determinant of an `n × n` matrix `M` over any ring `A`:
`∑ σ ∈ S_n, sgn(σ) • (M_{0, σ(0)} * M_{1, σ(1)} * ... * M_{n-1, σ(n-1)})`. -/
def cayleyDet {A : Type*} [Ring A] {n : Nat} (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map (fun i => M i (σ i))).prod

/-- Row-ordered noncommutative Cayley permanent of an `n × n` matrix `M` over a semiring `A`. -/
def cayleyPerm {A : Type*} [Semiring A] {n : Nat} (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ σ : Equiv.Perm (Fin n), ((List.finRange n).map (fun i => M i (σ i))).prod

/-- In a commutative ring `R`, the row-ordered product along `List.finRange n` equals the
unordered `Finset.univ` product. -/
theorem list_finRange_prod_eq_finset_prod {R : Type*} [CommMonoid R] {n : Nat} (f : Fin n → R) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  rw [← List.prod_toFinset f hnd]
  congr 1
  ext i
  simp

/-- Over any commutative ring `R`, `cayleyDet M` agrees identically with `Matrix.det M`. -/
theorem cayleyDet_eq_det {R : Type*} [CommRing R] {n : Nat} (M : Matrix (Fin n) (Fin n) R) :
    cayleyDet M = M.det := by
  unfold cayleyDet
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [list_finRange_prod_eq_finset_prod, Units.smul_def]
  rfl

/-- Mapping a matrix entrywise along a ring homomorphism `φ : A →+* B` preserves `cayleyDet`. -/
theorem map_cayleyDet {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) {n : Nat}
    (M : Matrix (Fin n) (Fin n) A) :
    φ (cayleyDet M) = cayleyDet (M.map φ) := by
  unfold cayleyDet
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul]
  congr 1
  have hl : (List.finRange n).map (fun i => (M.map φ) i (σ i)) =
      ((List.finRange n).map (fun i => M i (σ i))).map φ := by
    simp [List.map_map, Function.comp_def]
  rw [hl, map_list_prod]

/-- Row coordinate of a flattened `n × n` matrix index `idx : Fin (n * n)`. -/
def flatRow (n : Nat) (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩

/-- Column coordinate of a flattened `n × n` matrix index `idx : Fin (n * n)`. -/
def flatCol (n : Nat) (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val % n, Nat.mod_lt _ (by
    cases n with
    | zero => exact absurd idx.isLt (Nat.not_lt_zero _)
    | succ k => exact Nat.succ_pos k)⟩

@[simp] private theorem flatRow_matVarIdx {n : Nat} (i j : Fin n) :
    flatRow n (matVarIdx n i j) = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  ext
  dsimp only [flatRow, matVarIdx]
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] private theorem flatCol_matVarIdx {n : Nat} (i j : Fin n) :
    flatCol n (matVarIdx n i j) = j := by
  ext
  dsimp only [flatCol, matVarIdx]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Over any associative `F`-algebra `A`, `cayleyDet M` coincides with evaluating the universal
noncommutative determinant polynomial `ncDet F n` (`Nisan91ExpDetPermLowerBoundTheorem`) at the
flattened entries of `M`. -/
theorem cayleyDet_eq_ncEvalAlg_ncDet {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (n : Nat) (M : Matrix (Fin n) (Fin n) A) :
    cayleyDet M = ncEvalAlg (fun idx : Fin (n * n) => M (flatRow n idx) (flatCol n idx))
      (ncDet F n) := by
  unfold cayleyDet
  rw [← ncWeightPerm_neg_one, ncWeightPerm, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ncEvalAlg_ncMonomial, invWeight_neg_one]
  have hprod : (List.map (fun idx : Fin (n * n) => M (flatRow n idx) (flatCol n idx))
      (List.ofFn (permWord n σ))).prod =
      (List.map (fun i => M i (σ i)) (List.finRange n)).prod := by
    rw [List.map_ofFn, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    change M (flatRow n (matVarIdx n i (σ i))) (flatCol n (matVarIdx n i (σ i))) = M i (σ i)
    rw [flatRow_matVarIdx, flatCol_matVarIdx]
  rw [hprod]
  have hcast : ∀ (z : ℤ) (x : A), ((z : F) • x) = z • x := fun z x => by
    rw [Algebra.smul_def, zsmul_eq_mul]
    congr 1
    induction z using Int.induction_on with
    | zero => simp
    | succ k _ => simp
    | pred k _ => simp
  exact (hcast _ _).symm

/-- Two-sided commutator ideal `com(A)` of a ring `A`, generated as a two-sided ideal by all
additive commutators `a * b - b * a`. -/
def commIdeal (A : Type*) [Ring A] : Ideal A :=
  (TwoSidedIdeal.span { x : A | ∃ a b : A, x = a * b - b * a }).asIdeal

instance commIdeal_isTwoSided (A : Type*) [Ring A] : (commIdeal A).IsTwoSided := by
  unfold commIdeal
  infer_instance

/-- Every additive commutator `a * b - b * a` belongs to `commIdeal A`. -/
theorem sub_mul_mem_commIdeal {A : Type*} [Ring A] (a b : A) :
    a * b - b * a ∈ commIdeal A :=
  TwoSidedIdeal.subset_span ⟨a, b, rfl⟩

/-- Every element of `commIdeal A` is a finite sum of sandwich terms `l * (x * y - y * x) * r`. -/
theorem commIdeal_mem_iff_sum_sandwiches {A : Type*} [Ring A] {z : A} :
    z ∈ commIdeal A ↔
      ∃ ts : List (A × A × A × A),
        z = (ts.map fun p => p.1 * (p.2.1 * p.2.2.1 - p.2.2.1 * p.2.1) * p.2.2.2).sum := by
  constructor
  · intro hz
    let s : Set A := { x : A | ∃ a b : A, x = a * b - b * a }
    let P : (x : A) → x ∈ TwoSidedIdeal.span s → Prop := fun x _ =>
      ∃ ts : List (A × A × A × A),
        x = (ts.map fun p => p.1 * (p.2.1 * p.2.2.1 - p.2.2.1 * p.2.1) * p.2.2.2).sum
    have hspan : z ∈ TwoSidedIdeal.span s := hz
    refine TwoSidedIdeal.span_induction (p := P)
      (fun x hx => by
        rcases hx with ⟨a, b, rfl⟩
        exact ⟨[(1, a, b, 1)], by simp⟩)
      ⟨[], by simp⟩
      (fun x y _ _ ihx ihy => by
        rcases ihx with ⟨tx, hx⟩
        rcases ihy with ⟨ty, hy⟩
        exact ⟨tx ++ ty, by simp [hx, hy, List.map_append, List.sum_append]⟩)
      (fun x _ ihx => by
        rcases ihx with ⟨tx, hx⟩
        refine ⟨tx.map fun p => (-p.1, p.2.1, p.2.2.1, p.2.2.2), ?_⟩
        rw [hx]
        clear hx
        induction tx with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [neg_add, neg_mul, neg_mul, ih])
      (fun a x _ ihx => by
        rcases ihx with ⟨tx, hx⟩
        refine ⟨tx.map fun p => (a * p.1, p.2.1, p.2.2.1, p.2.2.2), ?_⟩
        rw [hx]
        clear hx
        induction tx with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [mul_add, ih, ← mul_assoc, ← mul_assoc])
      (fun b x _ ihx => by
        rcases ihx with ⟨tx, hx⟩
        refine ⟨tx.map fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2 * b), ?_⟩
        rw [hx]
        clear hx
        induction tx with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [add_mul, ih, mul_assoc])
      hspan
  · rintro ⟨ts, rfl⟩
    have hmem : ∀ p ∈ ts,
        p.1 * (p.2.1 * p.2.2.1 - p.2.2.1 * p.2.1) * p.2.2.2 ∈ commIdeal A := fun p _ =>
      (commIdeal A).mul_mem_right _
        ((commIdeal A).mul_mem_left _ (sub_mul_mem_commIdeal p.2.1 p.2.2.1))
    induction ts with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (commIdeal A).add_mem (hmem hd List.mem_cons_self)
        (ih fun p hp => hmem p (List.mem_cons_of_mem _ hp))

/-- Nilpotency index of an ideal `I : Ideal A` as an element of `WithTop Nat`: the least
positive integer `s ≥ 1` with `I ^ s = ⊥`, or `⊤` (`∞`) when `I` is not nilpotent. -/
noncomputable def nilpotencyIndex {A : Type*} [Ring A] (I : Ideal A) : WithTop Nat :=
  open Classical in
  if h : ∃ s : Nat, 1 ≤ s ∧ I ^ s = ⊥ then (Nat.find h : WithTop Nat) else ⊤

private theorem natCast_withTop_eq_some : ∀ n : Nat, (n : WithTop Nat) = WithTop.some n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.cast_succ, natCast_withTop_eq_some n]
    rfl

/-- Characterization of strict lower bounds on `nilpotencyIndex I`: for every `t : Nat`,
`(t : WithTop Nat) < nilpotencyIndex I ↔ I ^ t ≠ ⊥` whenever `Nontrivial A`. -/
theorem lt_nilpotencyIndex_iff_pow_ne_bot {A : Type*} [Ring A] [Nontrivial A] (I : Ideal A)
    (t : Nat) : (t : WithTop Nat) < nilpotencyIndex I ↔ I ^ t ≠ ⊥ := by
  classical
  unfold nilpotencyIndex
  split_ifs with h
  · rw [natCast_withTop_eq_some, natCast_withTop_eq_some, WithTop.coe_lt_coe]
    have hspec := Nat.find_spec h
    constructor
    · intro hlt hbot
      by_cases ht0 : t = 0
      · subst ht0
        rw [Submodule.pow_zero, Ideal.one_eq_top] at hbot
        exact top_ne_bot hbot
      · have hle : Nat.find h ≤ t := Nat.find_min' h ⟨Nat.one_le_iff_ne_zero.mpr ht0, hbot⟩
        omega
    · intro hne
      by_contra hle
      have hge : Nat.find h ≤ t := Nat.le_of_not_lt hle
      have hmono : I ^ t ≤ I ^ Nat.find h := Ideal.pow_le_pow_right hge
      rw [hspec.2] at hmono
      exact hne (le_bot_iff.mp hmono)
  · constructor
    · intro _ hbot
      by_cases ht0 : t = 0
      · subst ht0
        rw [Submodule.pow_zero, Ideal.one_eq_top] at hbot
        exact top_ne_bot hbot
      · exact h ⟨t, Nat.one_le_iff_ne_zero.mpr ht0, hbot⟩
    · intro _
      rw [natCast_withTop_eq_some]
      exact WithTop.coe_lt_top t

/-- Every element of a nilpotent ideal `I` (`I ^ r = ⊥`) is nilpotent (`x ^ r = 0`). -/
theorem isNilpotent_of_mem_of_pow_eq_bot {A : Type*} [Ring A] {I : Ideal A} {r : Nat}
    (hr : I ^ r = ⊥) {x : A} (hx : x ∈ I) : IsNilpotent x := by
  refine ⟨r, ?_⟩
  have hmem : x ^ r ∈ I ^ r := Ideal.pow_mem_pow hx r
  rw [hr] at hmem
  exact hmem

section
open Classical

/-- A list product containing at least `m` elements of a two-sided ideal `I` belongs to `I ^ m`. -/
theorem list_prod_mem_ideal_pow_of_count {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] :
    ∀ (xs : List A) (m : Nat),
      m ≤ (xs.filter (fun x => decide (x ∈ I))).length → xs.prod ∈ I ^ m := by
  intro xs
  induction xs with
  | nil =>
    intro m hm
    simp only [List.filter_nil, List.length_nil] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [List.prod_nil, Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons a xs ih =>
    intro m hm
    rw [List.prod_cons]
    by_cases ha : a ∈ I
    · cases m with
      | zero =>
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ m' =>
        rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons] at hm
        have hxs : xs.prod ∈ I ^ m' := ih m' (by omega)
        rw [Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul ha hxs
    · rw [List.filter_cons_of_neg (by simpa using ha)] at hm
      exact (I ^ m).mul_mem_left a (ih m hm)

/-- If a two-sided ideal `I` satisfies `I ^ r = ⊥`, then any list product containing at least `r`
elements from `I` vanishes identically. -/
theorem list_prod_eq_zero_of_count_mem_ideal {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    {r : Nat} (hr : I ^ r = ⊥) (xs : List A)
    (hcnt : r ≤ (xs.filter (fun x => decide (x ∈ I))).length) : xs.prod = 0 := by
  have hmem := list_prod_mem_ideal_pow_of_count I xs r hcnt
  rw [hr] at hmem
  exact hmem

end

-- Left-multiplier helper: if `l * ∏ xs = 0` for all `t`-tuples in `I`, then `l * y = 0` on `I ^ t`.
private theorem left_mul_eq_zero_on_ideal_pow {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] :
    ∀ (t : Nat) (l : A),
      (∀ xs : Fin t → A, (∀ i, xs i ∈ I) → l * ((List.finRange t).map xs).prod = 0) →
      ∀ y ∈ I ^ t, l * y = 0
  | 0, l, h, y, _ => by
    have h1 := h Fin.elim0 (fun i => i.elim0)
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, mul_one] at h1
    rw [h1, zero_mul]
  | t + 1, l, h, y, hy => by
    rw [Ideal.IsTwoSided.pow_succ] at hy
    let K : Ideal A :=
      { carrier := { z : A | ∀ a : A, (l * a) * z = 0 }
        zero_mem' := fun a => by simp
        add_mem' := fun hz₁ hz₂ a => by rw [mul_add, hz₁ a, hz₂ a, add_zero]
        smul_mem' := fun c z hz a => by
          change (l * a) * (c * z) = 0
          rw [← mul_assoc, mul_assoc l a c]
          exact hz (a * c) }
    have hle : I * I ^ t ≤ K := by
      rw [Ideal.mul_le]
      intro u hu v hv a
      have hau : a * u ∈ I := I.mul_mem_left a hu
      have hrec := left_mul_eq_zero_on_ideal_pow I t (l * (a * u)) (fun ys hys => by
        let xs : Fin (t + 1) → A := Fin.cases (a * u) ys
        have hxs : ∀ i, xs i ∈ I := fun i => Fin.cases hau hys i
        have hp := h xs hxs
        rw [List.finRange_succ, List.map_cons, List.prod_cons] at hp
        have htail : List.map xs (List.map Fin.succ (List.finRange t)) =
            List.map ys (List.finRange t) := by
          rw [List.map_map]
          rfl
        change l * (xs 0 * (List.map xs (List.map Fin.succ (List.finRange t))).prod) = 0 at hp
        rw [htail] at hp
        change l * (a * u) * (List.map ys (List.finRange t)).prod = 0
        rw [mul_assoc]
        exact hp) v hv
      change (l * a) * (u * v) = 0
      simpa only [mul_assoc] using hrec
    have h1 := hle hy 1
    rwa [mul_one] at h1

/-- If `I ^ t ≠ ⊥` for a two-sided ideal `I`, there exists an explicit `t`-tuple of elements of
`I` whose ordered product is nonzero. -/
theorem exists_tuple_prod_ne_zero_of_ideal_pow_ne_bot {A : Type*} [Ring A] (I : Ideal A)
    [I.IsTwoSided] (t : Nat) (hne : I ^ t ≠ ⊥) :
    ∃ xs : Fin t → A, (∀ i, xs i ∈ I) ∧ ((List.finRange t).map xs).prod ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hne
  rw [eq_bot_iff]
  intro y hy
  have hz := left_mul_eq_zero_on_ideal_pow I t 1 (fun xs hxs => by
    rw [one_mul]; exact hall xs hxs) y hy
  rwa [one_mul] at hz

/-- A two-sided ideal `J` is a **complete ideal of noncommuting elements** relative to a
subalgebra `B` (`Definition 6`) if `B + Z(A) + J = A`. -/
def IsCompleteNoncommIdeal {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (B : Subalgebra k A) (J : Ideal A) [J.IsTwoSided] : Prop :=
  ∀ a : A, ∃ c ∈ B ⊔ Subalgebra.center k A, ∃ j ∈ J, a = c + j

/-- If `B : Subalgebra k A` is commutative, then `B ⊔ Subalgebra.center k A` is a commutative
`k`-subalgebra of `A`. -/
theorem subalgebra_sup_center_commutative {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) :
    ∀ x y : ↥(B ⊔ Subalgebra.center k A), x * y = y * x := by
  have hcomm_left : ∀ a ∈ B ⊔ Subalgebra.center k A, ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    let Zb : Subalgebra k A :=
      { carrier := { x : A | x * b = b * x }
        mul_mem' := fun {x y} hx hy => by
          change (x * y) * b = b * (x * y)
          change x * b = b * x at hx
          change y * b = b * y at hy
          rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        one_mem' := by change 1 * b = b * 1; simp
        add_mem' := fun {x y} hx hy => by
          change (x + y) * b = b * (x + y)
          change x * b = b * x at hx
          change y * b = b * y at hy
          rw [add_mul, mul_add, hx, hy]
        zero_mem' := by change 0 * b = b * 0; simp
        algebraMap_mem' := fun c => Algebra.commutes c b }
    have hsup : B ⊔ Subalgebra.center k A ≤ Zb := sup_le
      (fun u hu => congrArg Subtype.val (hB ⟨u, hu⟩ ⟨b, hb⟩))
      (fun u hu => (Subalgebra.mem_center_iff.mp hu b).symm)
    exact hsup ha
  intro x y
  ext
  let Zx : Subalgebra k A :=
    { carrier := { z : A | (x : A) * z = z * (x : A) }
      mul_mem' := fun {z₁ z₂} hz₁ hz₂ => by
        change (x : A) * (z₁ * z₂) = (z₁ * z₂) * (x : A)
        change (x : A) * z₁ = z₁ * (x : A) at hz₁
        change (x : A) * z₂ = z₂ * (x : A) at hz₂
        rw [← mul_assoc, hz₁, mul_assoc, hz₂, ← mul_assoc]
      one_mem' := by change (x : A) * 1 = 1 * (x : A); simp
      add_mem' := fun {z₁ z₂} hz₁ hz₂ => by
        change (x : A) * (z₁ + z₂) = (z₁ + z₂) * (x : A)
        change (x : A) * z₁ = z₁ * (x : A) at hz₁
        change (x : A) * z₂ = z₂ * (x : A) at hz₂
        rw [mul_add, add_mul, hz₁, hz₂]
      zero_mem' := by change (x : A) * 0 = 0 * (x : A); simp
      algebraMap_mem' := fun c => (Algebra.commutes c (x : A)).symm }
  have hsup : B ⊔ Subalgebra.center k A ≤ Zx := sup_le
    (fun b hb => hcomm_left (x : A) x.2 b hb)
    (fun z hz => Subalgebra.mem_center_iff.mp hz (x : A))
  exact hsup y.2

/-! ## Section 2: Nilpotent Unit Lifting, Matrix Witness, & Inline `Lemma 3` -/

-- Finite geometric series helper: `(1 - z) * (∑ k < r, z ^ k) = 1 - z ^ r` in any ring.
private theorem one_sub_mul_geom_sum {A : Type*} [Ring A] (z : A) :
    ∀ r : Nat, (1 - z) * (∑ k ∈ Finset.range r, z ^ k) = 1 - z ^ r
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum z r, sub_mul, one_mul, ← pow_succ']
    abel

-- Right-handed finite geometric series helper: `(∑ k < r, z ^ k) * (1 - z) = 1 - z ^ r`.
private theorem geom_sum_mul_one_sub {A : Type*} [Ring A] (z : A) :
    ∀ r : Nat, (∑ k ∈ Finset.range r, z ^ k) * (1 - z) = 1 - z ^ r
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub z r, mul_sub, mul_one, ← pow_succ,
      sub_add_sub_cancel]

/-- Lift a unit of `A ⧸ I` to a unit of `A` whenever `I` is a nilpotent two-sided ideal. -/
theorem liftUnitOfQuotUnit {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    {r : Nat} (hr : I ^ r = ⊥) (uBar : (A ⧸ I)ˣ) :
    ∃ u : Aˣ, Ideal.Quotient.mk I (u : A) = (uBar : A ⧸ I) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (uBar : A ⧸ I)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I) ((uBar⁻¹ : (A ⧸ I)ˣ) : A ⧸ I)
  have h1 : 1 - a * b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, ha, hb, Units.mul_inv,
      sub_self]
  have h2 : 1 - b * a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hb, ha, Units.inv_mul,
      sub_self]
  let z1 := 1 - a * b
  let z2 := 1 - b * a
  have hz1 : z1 ^ r = 0 := by
    have hmem : z1 ^ r ∈ I ^ r := Ideal.pow_mem_pow h1 r
    rw [hr] at hmem
    exact hmem
  have hz2 : z2 ^ r = 0 := by
    have hmem : z2 ^ r ∈ I ^ r := Ideal.pow_mem_pow h2 r
    rw [hr] at hmem
    exact hmem
  let invR := b * ∑ k ∈ Finset.range r, z1 ^ k
  let invL := (∑ k ∈ Finset.range r, z2 ^ k) * b
  have hR : a * invR = 1 := by
    dsimp only [invR]
    rw [← mul_assoc]
    have hab : a * b = 1 - z1 := by dsimp only [z1]; abel
    rw [hab, one_sub_mul_geom_sum z1 r, hz1, sub_zero]
  have hL : invL * a = 1 := by
    dsimp only [invL]
    rw [mul_assoc]
    have hba : b * a = 1 - z2 := by dsimp only [z2]; abel
    rw [hba, geom_sum_mul_one_sub z2 r, hz2, sub_zero]
  have hinv_eq : invL = invR := by
    calc invL = invL * (a * invR) := by rw [hR, mul_one]
      _ = (invL * a) * invR := by rw [← mul_assoc]
      _ = invR := by rw [hL, one_mul]
  refine ⟨⟨a, invR, hR, hinv_eq ▸ hL⟩, ha⟩

-- Upper-triangular unit `I + E_{0,1}` in `M_s(D)` (`s ≥ 2`).
private def matElem01 (D : Type*) [Ring D] (s : Nat) : Matrix (Fin s) (Fin s) D :=
  fun r c => if r = c then 1 else if r.val = 0 ∧ c.val = 1 then 1 else 0

-- Inverse `I - E_{0,1}` of `matElem01`.
private def matElem01Inv (D : Type*) [Ring D] (s : Nat) : Matrix (Fin s) (Fin s) D :=
  fun r c => if r = c then 1 else if r.val = 0 ∧ c.val = 1 then -1 else 0

-- Permutation transposition `swap 0 1` on `Fin s` (`2 ≤ s`).
private def finSwap01 {s : Nat} (hs : 2 ≤ s) : Equiv.Perm (Fin s) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

-- Permutation matrix `swap(0, 1)` in `M_s(D)` (`s ≥ 2`).
private def matSwap01 (D : Type*) [Ring D] {s : Nat} (hs : 2 ≤ s) : Matrix (Fin s) (Fin s) D :=
  fun r c => if c = finSwap01 hs r then 1 else 0

-- Explicit 2×2 upper-left block embedding for verifying matrix powers uniformly for all `s ≥ 2`.
private def topLeft2Mat {D : Type*} [Ring D] {s : Nat} (a00 a01 a10 a11 dRest : D) :
    Matrix (Fin s) (Fin s) D :=
  fun r c =>
    if r.val = 0 ∧ c.val = 0 then a00
    else if r.val = 0 ∧ c.val = 1 then a01
    else if r.val = 1 ∧ c.val = 0 then a10
    else if r.val = 1 ∧ c.val = 1 then a11
    else if r = c ∧ 2 ≤ r.val then dRest
    else 0

-- Multiplication formula for two `topLeft2Mat` matrices over any `Ring D` (`2 ≤ s`).
private theorem topLeft2Mat_mul {D : Type*} [Ring D] {s : Nat} (hs : 2 ≤ s)
    (a00 a01 a10 a11 d1 b00 b01 b10 b11 d2 : D) :
    topLeft2Mat (s := s) a00 a01 a10 a11 d1 * topLeft2Mat (s := s) b00 b01 b10 b11 d2 =
      topLeft2Mat (s := s)
        (a00 * b00 + a01 * b10) (a00 * b01 + a01 * b11)
        (a10 * b00 + a11 * b10) (a10 * b01 + a11 * b11) (d1 * d2) := by
  let f0 : Fin s := ⟨0, by omega⟩
  let f1 : Fin s := ⟨1, by omega⟩
  ext r c
  rw [Matrix.mul_apply]
  have hsum : ∀ F : Fin s → D,
      (∀ k : Fin s, k.val ≥ 2 → k ≠ r → F k = 0) →
      (∀ k : Fin s, k.val ≥ 2 → k ≠ c → F k = 0) →
      (∑ k : Fin s, F k) =
        F f0 + F f1 + (if hr2 : 2 ≤ r.val then if r = c then F r else 0 else 0) := by
    intro F hFr hFc
    have hsplit : ∑ k : Fin s, F k =
        F f0 + F f1 + ∑ k ∈ (Finset.univ \ {f0, f1}), F k := by
      have hf01 : f0 ≠ f1 := fun h => by
        have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
      have h01 : Finset.univ = insert f0 (insert f1 (Finset.univ \ {f0, f1})) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_singleton, true_iff]; tauto
      conv_lhs => rw [h01]
      rw [Finset.sum_insert, Finset.sum_insert]
      · abel
      · simp
      · simp [hf01]
    rw [hsplit]
    congr 1
    split_ifs with hr2 hrc
    · refine Finset.sum_eq_single r ?_ ?_
      · intro k hk hkr
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hk
        have hk2 : 2 ≤ k.val := by
          by_contra hklt
          have h01 : k.val = 0 ∨ k.val = 1 := by omega
          rcases h01 with h0 | h1
          · exact hk.1 (Fin.ext h0)
          · exact hk.2 (Fin.ext h1)
        exact hFr k hk2 hkr
      · intro hrn
        exfalso
        apply hrn
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and]
        rintro (rfl | rfl) <;> dsimp [f0, f1] at hr2 <;> omega
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : 2 ≤ k.val := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hk
        by_contra hklt
        have h01 : k.val = 0 ∨ k.val = 1 := by omega
        rcases h01 with h0 | h1
        · exact hk.1 (Fin.ext h0)
        · exact hk.2 (Fin.ext h1)
      by_cases hkr : k = r
      · rw [hkr]
        exact hFc r hr2 hrc
      · exact hFr k hk2 hkr
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : 2 ≤ k.val := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hk
        by_contra hklt
        have h01 : k.val = 0 ∨ k.val = 1 := by omega
        rcases h01 with h0 | h1
        · exact hk.1 (Fin.ext h0)
        · exact hk.2 (Fin.ext h1)
      exact hFr k hk2 (fun h => hr2 (h ▸ hk2))
  have h1 : ∀ k : Fin s, 2 ≤ k.val → k ≠ r →
      topLeft2Mat a00 a01 a10 a11 d1 r k * topLeft2Mat b00 b01 b10 b11 d2 k c = 0 := by
    intro k hk2 hkr
    have hk0 : k.val ≠ 0 := by omega
    have hk1 : k.val ≠ 1 := by omega
    have hL : topLeft2Mat (s := s) a00 a01 a10 a11 d1 r k = 0 := by
      dsimp only [topLeft2Mat]
      rw [ite_neg' (fun h => hk0 h.2), ite_neg' (fun h => hk1 h.2),
        ite_neg' (fun h => hk0 h.2), ite_neg' (fun h => hk1 h.2),
        ite_neg' (fun h => hkr h.1.symm)]
    rw [hL, zero_mul]
  have h2 : ∀ k : Fin s, 2 ≤ k.val → k ≠ c →
      topLeft2Mat a00 a01 a10 a11 d1 r k * topLeft2Mat b00 b01 b10 b11 d2 k c = 0 := by
    intro k hk2 hkc
    have hk0 : k.val ≠ 0 := by omega
    have hk1 : k.val ≠ 1 := by omega
    have hR : topLeft2Mat (s := s) b00 b01 b10 b11 d2 k c = 0 := by
      dsimp only [topLeft2Mat]
      rw [ite_neg' (fun h => hk0 h.1), ite_neg' (fun h => hk0 h.1),
        ite_neg' (fun h => hk1 h.1), ite_neg' (fun h => hk1 h.1),
        ite_neg' (fun h => hkc h.1)]
    rw [hR, mul_zero]
  rw [hsum _ h1 h2]
  rcases Nat.lt_trichotomy r.val 1 with hr0 | hr1 | hr2
  · have hr0' : r.val = 0 := by omega
    rcases Nat.lt_trichotomy c.val 1 with hc0 | hc1 | hc2
    · have hc0' : c.val = 0 := by omega
      simp [topLeft2Mat, f0, f1, hr0', hc0']
    · simp [topLeft2Mat, f0, f1, hr0', hc1]
    · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [topLeft2Mat, f0, f1, hr0', show c.val ≠ 0 by omega, show c.val ≠ 1 by omega]
  · rcases Nat.lt_trichotomy c.val 1 with hc0 | hc1 | hc2
    · have hc0' : c.val = 0 := by omega
      simp [topLeft2Mat, f0, f1, hr1, hc0']
    · simp [topLeft2Mat, f0, f1, hr1, hc1]
    · simp [topLeft2Mat, f0, f1, hr1, show c.val ≠ 0 by omega, show c.val ≠ 1 by omega]
  · have hr2' : 2 ≤ r.val := hr2
    have hrn0 : r ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0] at this; omega
    have hrn1 : r ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f1] at this; omega
    rcases Nat.lt_trichotomy c.val 1 with hc0 | hc1 | hc2
    · have hc0' : c.val = 0 := by omega
      have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [topLeft2Mat, show r.val ≠ 0 by omega, show r.val ≠ 1 by omega, hc0', hrn0, hrn1, hrc]
    · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [topLeft2Mat, show r.val ≠ 0 by omega, show r.val ≠ 1 by omega, hc1, hrn0, hrn1, hrc]
    · by_cases hrc : r = c
      · subst hrc
        simp [topLeft2Mat, show r.val ≠ 0 by omega, show r.val ≠ 1 by omega, hrn0, hrn1, hr2']
      · simp [topLeft2Mat, show r.val ≠ 0 by omega, show r.val ≠ 1 by omega,
          show c.val ≠ 0 by omega, show c.val ≠ 1 by omega, hrn0, hrn1, hrc]

private theorem matElem01_eq_topLeft2Mat (D : Type*) [Ring D] {s : Nat} (_hs : 2 ≤ s) :
    matElem01 D s = topLeft2Mat (s := s) 1 1 0 1 1 := by
  ext r c
  dsimp only [matElem01, topLeft2Mat]
  by_cases hrc : r = c
  · subst hrc
    by_cases h0 : r.val = 0
    · simp [h0]
    · by_cases h1 : r.val = 1
      · simp [h1]
      · simp [h0, h1, show 2 ≤ r.val by omega]
  · have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
    by_cases h01 : r.val = 0 ∧ c.val = 1
    · simp [hrc, h01]
    · by_cases h10 : r.val = 1 ∧ c.val = 0
      · simp [hrc, h10]
      · rw [ite_neg' hrc, ite_neg' h01,
          ite_neg' (fun h => hval (h.1.trans h.2.symm)),
          ite_neg' h01, ite_neg' h10,
          ite_neg' (fun h => hval (h.1.trans h.2.symm)),
          ite_neg' (fun h => hrc h.1)]

private theorem matElem01Inv_eq_topLeft2Mat (D : Type*) [Ring D] {s : Nat} (_hs : 2 ≤ s) :
    matElem01Inv D s = topLeft2Mat (s := s) 1 (-1) 0 1 1 := by
  ext r c
  dsimp only [matElem01Inv, topLeft2Mat]
  by_cases hrc : r = c
  · subst hrc
    by_cases h0 : r.val = 0
    · simp [h0]
    · by_cases h1 : r.val = 1
      · simp [h1]
      · simp [h0, h1, show 2 ≤ r.val by omega]
  · have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
    by_cases h01 : r.val = 0 ∧ c.val = 1
    · simp [hrc, h01]
    · by_cases h10 : r.val = 1 ∧ c.val = 0
      · simp [hrc, h10]
      · rw [ite_neg' hrc, ite_neg' h01,
          ite_neg' (fun h => hval (h.1.trans h.2.symm)),
          ite_neg' h01, ite_neg' h10,
          ite_neg' (fun h => hval (h.1.trans h.2.symm)),
          ite_neg' (fun h => hrc h.1)]

private theorem matSwap01_eq_topLeft2Mat (D : Type*) [Ring D] {s : Nat} (hs : 2 ≤ s) :
    matSwap01 D hs = topLeft2Mat (s := s) 0 1 1 0 1 := by
  let f0 : Fin s := ⟨0, by omega⟩
  let f1 : Fin s := ⟨1, by omega⟩
  ext r c
  dsimp only [matSwap01, topLeft2Mat]
  by_cases hr0 : r.val = 0
  · have hrf : r = f0 := Fin.ext hr0
    have hsw : finSwap01 hs r = f1 := by
      subst hrf
      dsimp only [finSwap01, f0, f1]
      exact Equiv.swap_apply_left _ _
    simp only [hsw]
    by_cases hc1 : c.val = 1
    · have hcf : c = f1 := Fin.ext hc1
      simp [hr0, hcf, f1]
    · have hcne : c ≠ f1 := fun h => hc1 (congrArg Fin.val h)
      by_cases hc0 : c.val = 0
      · simp [hr0, hc0, hcne]
      · simp [hr0, hc0, hc1, hcne]
  · by_cases hr1 : r.val = 1
    · have hrf : r = f1 := Fin.ext hr1
      have hsw : finSwap01 hs r = f0 := by
        subst hrf
        dsimp only [finSwap01, f0, f1]
        exact Equiv.swap_apply_right _ _
      simp only [hsw]
      by_cases hc0 : c.val = 0
      · have hcf : c = f0 := Fin.ext hc0
        simp [hr1, hcf, f0]
      · have hcne : c ≠ f0 := fun h => hc0 (congrArg Fin.val h)
        by_cases hc1 : c.val = 1
        · simp [hr1, hc1, hcne]
        · simp [hr1, hc0, hc1, hcne]
    · have hr2 : 2 ≤ r.val := by omega
      have hrn0 : r ≠ f0 := fun h => hr0 (congrArg Fin.val h)
      have hrn1 : r ≠ f1 := fun h => hr1 (congrArg Fin.val h)
      have hsw : finSwap01 hs r = r := Equiv.swap_apply_of_ne_of_ne hrn0 hrn1
      simp only [hsw]
      by_cases hrc : r = c
      · subst hrc; simp [hr0, hr1, hr2]
      · have hcn : c ≠ r := fun h => hrc h.symm
        simp [hr0, hr1, hrc, hcn]

private theorem one_eq_topLeft2Mat (D : Type*) [Ring D] {s : Nat} (_hs : 2 ≤ s) :
    (1 : Matrix (Fin s) (Fin s) D) = topLeft2Mat (s := s) 1 0 0 1 1 := by
  ext r c
  dsimp only [topLeft2Mat]
  by_cases hrc : r = c
  · subst hrc
    simp only [Matrix.one_apply_eq]
    by_cases h0 : r.val = 0
    · simp [h0]
    · by_cases h1 : r.val = 1
      · simp [h1]
      · simp [h0, h1, show 2 ≤ r.val by omega]
  · simp only [Matrix.one_apply_ne hrc]
    have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
    by_cases h01 : r.val = 0 ∧ c.val = 1
    · simp [h01]
    · by_cases h10 : r.val = 1 ∧ c.val = 0
      · simp [h10]
      · rw [ite_neg' (fun h => hval (h.1.trans h.2.symm)),
          ite_neg' h01, ite_neg' h10,
          ite_neg' (fun h => hval (h.1.trans h.2.symm)),
          ite_neg' (fun h => hrc h.1)]

/-- Explicit `M_s(D)` (`s ≥ 2`) witness for Bläser `Lemma 3`:
for `i₀ = I + E_{0,1}` and `j₀ = swap(0, 1)`, `i₀, j₀` are invertible and
`1 - i₀ * j₀ * i₀⁻¹ * j₀⁻¹` is **non-nilpotent** over EVERY nontrivial ring `D`
(including characteristic `2`). -/
theorem matrix_ge2_nonnilpotent_commutator {D : Type*} [Ring D] [Nontrivial D] {s : Nat}
    (hs : 2 ≤ s) :
    ∃ i j : (Matrix (Fin s) (Fin s) D)ˣ,
      ∀ m : Nat, (1 - (i : Matrix (Fin s) (Fin s) D) * j * (i⁻¹ : _) * (j⁻¹ : _)) ^ m ≠ 0 := by
  have hiR : matElem01 D s * matElem01Inv D s = 1 := by
    rw [matElem01_eq_topLeft2Mat D hs, matElem01Inv_eq_topLeft2Mat D hs,
      topLeft2Mat_mul hs, one_eq_topLeft2Mat D hs]
    simp
  have hiL : matElem01Inv D s * matElem01 D s = 1 := by
    rw [matElem01_eq_topLeft2Mat D hs, matElem01Inv_eq_topLeft2Mat D hs,
      topLeft2Mat_mul hs, one_eq_topLeft2Mat D hs]
    simp
  have hj : matSwap01 D hs * matSwap01 D hs = 1 := by
    rw [matSwap01_eq_topLeft2Mat D hs, topLeft2Mat_mul hs, one_eq_topLeft2Mat D hs]
    simp
  let i : (Matrix (Fin s) (Fin s) D)ˣ := ⟨matElem01 D s, matElem01Inv D s, hiR, hiL⟩
  let j : (Matrix (Fin s) (Fin s) D)ˣ := ⟨matSwap01 D hs, matSwap01 D hs, hj, hj⟩
  refine ⟨i, j, ?_⟩
  let M : Matrix (Fin s) (Fin s) D := 1 - (i : _) * j * (i⁻¹ : _) * (j⁻¹ : _)
  have hM : M = topLeft2Mat (s := s) 1 (-1) 1 0 0 := by
    change (1 : Matrix (Fin s) (Fin s) D) -
      matElem01 D s * matSwap01 D hs * matElem01Inv D s * matSwap01 D hs = _
    rw [matElem01_eq_topLeft2Mat D hs, matSwap01_eq_topLeft2Mat D hs,
      matElem01Inv_eq_topLeft2Mat D hs, one_eq_topLeft2Mat D hs,
      topLeft2Mat_mul hs, topLeft2Mat_mul hs, topLeft2Mat_mul hs]
    ext r c
    dsimp only [Matrix.sub_apply, topLeft2Mat]
    split_ifs <;> simp
  have hM2 : M ^ 2 = topLeft2Mat (s := s) 0 (-1) 1 (-1) 0 := by
    rw [sq, hM, topLeft2Mat_mul hs]; simp
  have hM3 : M ^ 3 = topLeft2Mat (s := s) (-1) 0 0 (-1) 0 := by
    rw [pow_succ, hM2, hM, topLeft2Mat_mul hs]; simp
  have hM6 : M ^ 6 = topLeft2Mat (s := s) 1 0 0 1 0 := by
    rw [show (6 : Nat) = 3 + 3 from rfl, pow_add, hM3, topLeft2Mat_mul hs]; simp
  have hM6_idem : M ^ 6 * M ^ 6 = M ^ 6 := by
    rw [hM6, topLeft2Mat_mul hs]; simp
  have hM6_pow : ∀ k : Nat, 1 ≤ k → (M ^ 6) ^ k = M ^ 6 := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k => rw [pow_succ, ih (by omega), hM6_idem]
  have hM6_nz : M ^ 6 ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [hM6] at h00
    simp [topLeft2Mat] at h00
  intro m hm
  apply hM6_nz
  calc M ^ 6 = (M ^ 6) ^ (m + 1) := (hM6_pow (m + 1) (by omega)).symm
    _ = M ^ (6 * (m + 1)) := (pow_mul M 6 (m + 1)).symm
    _ = M ^ m * M ^ (5 * m + 6) := by
      rw [← pow_add]; congr 1; omega
    _ = 0 := by rw [hm, zero_mul]

/-- **Bläser `Lemma 3` (Exact Non-Nilpotent Unit-Commutator Characterization):**
For any finite-dimensional associative `k`-algebra `A`, the semisimple quotient
`A ⧸ Ring.jacobson A` is noncommutative if and only if there exist invertible elements
`i, j : Aˣ` such that `1 - (i : A) * j * (i⁻¹ : Aˣ) * (j⁻¹ : Aˣ)` is not nilpotent
(equivalently, all powers are nonzero). -/
theorem blaser_lemma3_explicit (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] :
    (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) ↔
      ∃ i j : Aˣ, ∀ m : Nat,
        (1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)) ^ m ≠ 0 := by
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have hr : ∃ r : Nat, (Ring.jacobson A) ^ r = ⊥ := IsSemiprimaryRing.isNilpotent
  rcases hr with ⟨r, hr⟩
  let Jac := Ring.jacobson A
  let π : A →+* A ⧸ Jac := Ideal.Quotient.mk Jac
  constructor
  · rintro ⟨x, y, hxy⟩
    have : Module.Finite k (A ⧸ Jac) := Module.Finite.quotient k Jac
    obtain ⟨t, D, d, instDiv, instAlg, _, hd_nz, ⟨e⟩⟩ :=
      IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k (A ⧸ Jac)
    have hcomp_nc : ∃ α : Fin t, ∃ X Y : Matrix (Fin (d α)) (Fin (d α)) (D α),
        X * Y ≠ Y * X := by
      by_contra hall
      push Not at hall
      apply hxy
      apply e.injective
      rw [map_mul, map_mul]
      funext α
      exact hall α (e x α) (e y α)
    rcases hcomp_nc with ⟨α, X, Y, hXY⟩
    have hquot_witness : ∃ iBar jBar : (A ⧸ Jac)ˣ,
        ∀ m : Nat, (1 - (iBar : A ⧸ Jac) * jBar * (iBar⁻¹ : _) * (jBar⁻¹ : _)) ^ m ≠ 0 := by
      have hd_pos : 1 ≤ d α := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (d α))
      by_cases hd2 : 2 ≤ d α
      · obtain ⟨i₀, j₀, hpow⟩ := matrix_ge2_nonnilpotent_commutator (D := D α) hd2
        classical
        let mkUnit : (Matrix (Fin (d α)) (Fin (d α)) (D α))ˣ →
            (Π β : Fin t, Matrix (Fin (d β)) (Fin (d β)) (D β))ˣ := fun u =>
          { val := fun β => if h : β = α then h ▸ (u : _) else 1
            inv := fun β => if h : β = α then h ▸ ((u⁻¹ : _) : _) else 1
            val_inv := funext fun β => by
              dsimp only [Pi.mul_apply, Pi.one_apply]
              split_ifs with h
              · subst h; simp
              · simp
            inv_val := funext fun β => by
              dsimp only [Pi.mul_apply, Pi.one_apply]
              split_ifs with h
              · subst h; simp
              · simp }
        let uPi := mkUnit i₀
        let vPi := mkUnit j₀
        let iBar : (A ⧸ Jac)ˣ := Units.map e.symm.toRingEquiv.toMonoidHom uPi
        let jBar : (A ⧸ Jac)ˣ := Units.map e.symm.toRingEquiv.toMonoidHom vPi
        refine ⟨iBar, jBar, fun m hm => hpow m ?_⟩
        have hm' := congrFun (congrArg e hm) α
        simp only [map_pow, map_sub, map_one, map_mul, map_zero, Pi.zero_apply] at hm'
        simpa [iBar, jBar, uPi, vPi, mkUnit] using hm'
      · have hd1 : d α = 1 := by omega
        let a0 : D α := X ⟨0, by omega⟩ ⟨0, by omega⟩
        let b0 : D α := Y ⟨0, by omega⟩ ⟨0, by omega⟩
        have hab_ne : a0 * b0 ≠ b0 * a0 := by
          intro heq
          apply hXY
          ext r0 c0
          have hr0 : r0 = ⟨0, by omega⟩ := Fin.ext (by have := r0.isLt; omega)
          have hc0 : c0 = ⟨0, by omega⟩ := Fin.ext (by have := c0.isLt; omega)
          subst hr0 hc0
          simp only [Matrix.mul_apply]
          have hfin : (Finset.univ : Finset (Fin (d α))) = {⟨0, by omega⟩} := by
            ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by have := k.isLt; omega)
          rw [hfin, Finset.sum_singleton, Finset.sum_singleton]
          exact heq
        have ha0 : a0 ≠ 0 := fun h => hab_ne (by simp [h])
        have hb0 : b0 ≠ 0 := fun h => hab_ne (by simp [h])
        let c0 : D α := 1 - a0 * b0 * a0⁻¹ * b0⁻¹
        have hc0 : c0 ≠ 0 := by
          intro hc
          apply hab_ne
          have hc' : a0 * b0 * a0⁻¹ * b0⁻¹ = 1 := (sub_eq_zero.mp hc).symm
          calc a0 * b0
              = a0 * b0 * (a0⁻¹ * a0) := by rw [inv_mul_cancel₀ ha0, mul_one]
            _ = (a0 * b0 * a0⁻¹) * 1 * a0 := by rw [← mul_assoc, mul_one]
            _ = (a0 * b0 * a0⁻¹) * (b0⁻¹ * b0) * a0 := by rw [inv_mul_cancel₀ hb0]
            _ = (a0 * b0 * a0⁻¹ * b0⁻¹) * b0 * a0 := by rw [← mul_assoc (a0 * b0 * a0⁻¹)]
            _ = 1 * b0 * a0 := by rw [hc']
            _ = b0 * a0 := by rw [one_mul]
        let u0 : (D α)ˣ := Units.mk0 a0 ha0
        let v0 : (D α)ˣ := Units.mk0 b0 hb0
        let mkMat1 : (D α)ˣ → (Matrix (Fin (d α)) (Fin (d α)) (D α))ˣ := fun u =>
          { val := Matrix.scalar (Fin (d α)) (u : D α)
            inv := Matrix.scalar (Fin (d α)) ((u⁻¹ : (D α)ˣ) : D α)
            val_inv := by rw [← map_mul, Units.mul_inv, map_one]
            inv_val := by rw [← map_mul, Units.inv_mul, map_one] }
        classical
        let mkUnit : (Matrix (Fin (d α)) (Fin (d α)) (D α))ˣ →
            (Π β : Fin t, Matrix (Fin (d β)) (Fin (d β)) (D β))ˣ := fun u =>
          { val := fun β => if h : β = α then h ▸ (u : _) else 1
            inv := fun β => if h : β = α then h ▸ ((u⁻¹ : _) : _) else 1
            val_inv := funext fun β => by
              dsimp only [Pi.mul_apply, Pi.one_apply]
              split_ifs with h
              · subst h; simp
              · simp
            inv_val := funext fun β => by
              dsimp only [Pi.mul_apply, Pi.one_apply]
              split_ifs with h
              · subst h; simp
              · simp }
        let iBar : (A ⧸ Jac)ˣ := Units.map e.symm.toRingEquiv.toMonoidHom (mkUnit (mkMat1 u0))
        let jBar : (A ⧸ Jac)ˣ := Units.map e.symm.toRingEquiv.toMonoidHom (mkUnit (mkMat1 v0))
        refine ⟨iBar, jBar, fun m hm => ?_⟩
        have hm' := congrFun (congrFun (congrFun (congrArg e hm) α) ⟨0, by omega⟩) ⟨0, by omega⟩
        simp only [map_pow, map_sub, map_one, map_mul, map_zero, Pi.zero_apply,
          Matrix.zero_apply] at hm'
        have hfin : (Finset.univ : Finset (Fin (d α))) = {⟨0, by omega⟩} := by
          ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := k.isLt; omega)
        have hdiag_pow : ∀ (x : D α) (k : Nat),
            ((Matrix.diagonal (fun _ : Fin (d α) => x)) ^ k)
              ⟨0, by omega⟩ ⟨0, by omega⟩ = x ^ k := fun x k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, Matrix.mul_apply, hfin, Finset.sum_singleton, ih,
              Matrix.diagonal_apply_eq, pow_succ]
        have h1_sub : (1 - Matrix.diagonal (fun _ : Fin (d α) => a0 * b0 * a0⁻¹ * b0⁻¹)) =
            Matrix.diagonal (fun _ : Fin (d α) => c0) := by
          ext p q
          rcases eq_or_ne p q with rfl | hne
          · simp [c0]
          · simp [hne]
        have hm'' : ((1 - Matrix.diagonal (fun _ : Fin (d α) => a0 * b0 * a0⁻¹ * b0⁻¹)) ^ m)
            ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
          simpa [iBar, jBar, mkUnit, mkMat1, u0, v0, Matrix.scalar_apply] using hm'
        rw [h1_sub, hdiag_pow] at hm''
        exact pow_ne_zero m hc0 hm''
    rcases hquot_witness with ⟨iBar, jBar, hpow⟩
    obtain ⟨i, hi⟩ := liftUnitOfQuotUnit Jac hr iBar
    obtain ⟨j, hj⟩ := liftUnitOfQuotUnit Jac hr jBar
    refine ⟨i, j, fun m hm => hpow m ?_⟩
    have hi_inv : π ((i⁻¹ : Aˣ) : A) = ((iBar⁻¹ : (A ⧸ Jac)ˣ) : A ⧸ Jac) := by
      have h1 : π (i : A) * π ((i⁻¹ : Aˣ) : A) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hi] at h1
      calc π ((i⁻¹ : Aˣ) : A)
          = ((iBar⁻¹ : _) : A ⧸ Jac) * ((iBar : A ⧸ Jac) * π ((i⁻¹ : Aˣ) : A)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((iBar⁻¹ : _) : A ⧸ Jac) := by rw [h1, mul_one]
    have hj_inv : π ((j⁻¹ : Aˣ) : A) = ((jBar⁻¹ : (A ⧸ Jac)ˣ) : A ⧸ Jac) := by
      have h1 : π (j : A) * π ((j⁻¹ : Aˣ) : A) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hj] at h1
      calc π ((j⁻¹ : Aˣ) : A)
          = ((jBar⁻¹ : _) : A ⧸ Jac) * ((jBar : A ⧸ Jac) * π ((j⁻¹ : Aˣ) : A)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((jBar⁻¹ : _) : A ⧸ Jac) := by rw [h1, mul_one]
    have hmap := congrArg π hm
    rw [map_pow, map_sub, map_one, map_mul, map_mul, map_mul, map_zero,
      hi, hj, hi_inv, hj_inv] at hmap
    exact hmap
  · rintro ⟨i, j, hpow⟩
    refine ⟨π (i : A), π (j : A), ?_⟩
    intro hcomm
    apply hpow r
    have h1 : 1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A) ∈ Jac := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, map_mul, map_mul, hcomm]
      have hi1 : π (i : A) * π ((i⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      have hj1 : π (j : A) * π ((j⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [mul_assoc (π (j : A)) (π (i : A)) _, hi1, mul_one, hj1, sub_self]
    have hmem : (1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)) ^ r ∈ Jac ^ r :=
      Ideal.pow_mem_pow h1 r
    rw [hr] at hmem
    exact hmem

/-- Standard `IsNilpotent` phrasing of Bläser's `Lemma 3` (`blaser_lemma3`). -/
theorem blaser_lemma3 (k A : Type*) [Field k] [Ring A] [Algebra k A] [Module.Finite k A] :
    (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) ↔
      ∃ i j : Aˣ, ¬ IsNilpotent (1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)) := by
  rw [blaser_lemma3_explicit k A]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, fun ⟨m, hm⟩ => h m hm⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, fun m hm => h ⟨m, hm⟩⟩

/-! ## Section 3: Characteristic-Free Hensel & Newton Commutative Wedderburn–Malcev Splitting -/

/-- Characteristic-free Hensel idempotent polishing polynomial `x ↦ 3x^2 - 2x^3` over `ℤ`. -/
def henselPoly {A : Type*} [Ring A] (x : A) : A :=
  3 * x ^ 2 - 2 * x ^ 3

/-- Exact characteristic-free quadratic error-squaring identity:
`henselPoly x ^ 2 - henselPoly x = (4 * (x ^ 2 - x) - 3) * (x ^ 2 - x) ^ 2`. -/
theorem henselPoly_idem_err {A : Type*} [Ring A] (x : A) :
    henselPoly x ^ 2 - henselPoly x = (4 * (x ^ 2 - x) - 3) * (x ^ 2 - x) ^ 2 := by
  dsimp only [henselPoly]
  simp only [pow_succ]
  noncomm_ring

/-- Exact congruence difference `henselPoly x - x = (1 - 2 * x) * (x ^ 2 - x)`. -/
theorem henselPoly_sub_self {A : Type*} [Ring A] (x : A) :
    henselPoly x - x = (1 - 2 * x) * (x ^ 2 - x) := by
  dsimp only [henselPoly]
  simp only [pow_succ]
  noncomm_ring

-- Helper sequence for iterated Hensel idempotent polishing `x ↦ 3x^2 - 2x^3`.
private def henselStep {A : Type*} [Ring A] (x₀ : A) : Nat → A
  | 0 => x₀
  | m + 1 => henselPoly (henselStep x₀ m)

/-- Iterated Hensel lift of an approximate idempotent modulo a nilpotent two-sided ideal `I`. -/
theorem henselLiftIdempotent {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] {r : Nat}
    (hr : I ^ r = ⊥) (x₀ : A) (hx₀ : x₀ ^ 2 - x₀ ∈ I) :
    ∃ e : A, e ^ 2 = e ∧ e - x₀ ∈ I ∧
      (∀ z : A, z * x₀ = 0 → z * e = 0) ∧
      (∀ z : A, x₀ * z = 0 → e * z = 0) := by
  have hstep_err : ∀ m : Nat, (henselStep x₀ m) ^ 2 - henselStep x₀ m ∈ I ^ (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.pow_zero, Submodule.pow_one]
      exact hx₀
    | succ m ih =>
      dsimp only [henselStep]
      rw [henselPoly_idem_err, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, Ideal.IsTwoSided.pow_add]
      have hsq := Ideal.mul_mem_mul ih ih
      rw [← sq (henselStep x₀ m ^ 2 - henselStep x₀ m)] at hsq
      exact (I ^ (2 ^ m) * I ^ (2 ^ m)).mul_mem_left _ hsq
  have hstep_mod : ∀ m : Nat, henselStep x₀ m - x₀ ∈ I := by
    intro m
    induction m with
    | zero => simp [henselStep]
    | succ m ih =>
      have hdiff : henselStep x₀ (m + 1) - henselStep x₀ m ∈ I := by
        dsimp only [henselStep]
        rw [henselPoly_sub_self]
        have hpow_le : I ^ (2 ^ m) ≤ I :=
          Ideal.pow_le_self (Nat.ne_of_gt (Nat.pow_pos (by decide)))
        exact I.mul_mem_left _ (hpow_le (hstep_err m))
      simpa [sub_add_sub_cancel] using I.add_mem hdiff ih
  have hstep_lzero : ∀ m (z : A), z * x₀ = 0 → z * henselStep x₀ m = 0 := by
    intro m z hz
    induction m with
    | zero => exact hz
    | succ m ih =>
      dsimp only [henselStep, henselPoly]
      rw [mul_sub]
      have hz2 : z * ((3 : A) * henselStep x₀ m ^ 2) = 0 := by
        have h3 : z * ((3 : ℕ) : A) = ((3 : ℕ) : A) * z := (Nat.cast_comm 3 z).symm
        change z * (((3 : ℕ) : A) * henselStep x₀ m ^ 2) = 0
        rw [← mul_assoc, h3, mul_assoc, sq, ← mul_assoc z (henselStep x₀ m), ih, zero_mul, mul_zero]
      have hz3 : z * ((2 : A) * henselStep x₀ m ^ 3) = 0 := by
        have h2 : z * ((2 : ℕ) : A) = ((2 : ℕ) : A) * z := (Nat.cast_comm 2 z).symm
        change z * (((2 : ℕ) : A) * henselStep x₀ m ^ 3) = 0
        rw [← mul_assoc, h2, mul_assoc, pow_succ', ← mul_assoc z (henselStep x₀ m), ih,
          zero_mul, mul_zero]
      rw [hz2, hz3, sub_zero]
  have hstep_rzero : ∀ m (z : A), x₀ * z = 0 → henselStep x₀ m * z = 0 := by
    intro m z hz
    induction m with
    | zero => exact hz
    | succ m ih =>
      dsimp only [henselStep, henselPoly]
      rw [sub_mul]
      have hz2 : (3 : A) * henselStep x₀ m ^ 2 * z = 0 := by
        rw [mul_assoc, sq, mul_assoc, ih, mul_zero, mul_zero]
      have hz3 : (2 : A) * henselStep x₀ m ^ 3 * z = 0 := by
        rw [mul_assoc, pow_succ, mul_assoc, ih, mul_zero, mul_zero]
      rw [hz2, hz3, sub_zero]
  have hle : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have hbot : (henselStep x₀ r) ^ 2 - henselStep x₀ r = 0 := by
    have hmem := Ideal.pow_le_pow_right hle (hstep_err r)
    rw [hr] at hmem
    exact hmem
  exact ⟨henselStep x₀ r, sub_eq_zero.mp hbot, hstep_mod r, hstep_lzero r, hstep_rzero r⟩

-- Inductive Peirce-corner lifting of a complete family of orthogonal idempotents.
private theorem liftOrthoIdempotents {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    {r : Nat} (hr : I ^ r = ⊥) {t : Nat} (eBar : Fin t → A ⧸ I)
    (heBar_idem : ∀ s, eBar s ^ 2 = eBar s)
    (heBar_ortho : ∀ s₁ s₂, s₁ ≠ s₂ → eBar s₁ * eBar s₂ = 0) :
    ∀ (k : Nat) (hk : k ≤ t),
      ∃ e : Fin k → A,
        (∀ s, e s ^ 2 = e s) ∧
        (∀ s₁ s₂, s₁ ≠ s₂ → e s₁ * e s₂ = 0) ∧
        (∀ s : Fin k, Ideal.Quotient.mk I (e s) = eBar ⟨s.val, lt_of_lt_of_le s.isLt hk⟩)
  | 0, _ => ⟨Fin.elim0, fun s => s.elim0, fun s₁ => s₁.elim0, fun s => s.elim0⟩
  | k + 1, hk => by
    obtain ⟨ePrev, hidem, hortho, hmk⟩ := liftOrthoIdempotents I hr eBar heBar_idem heBar_ortho k (by omega)
    let S : A := ∑ i : Fin k, ePrev i
    let f : A := 1 - S
    have hS_e : ∀ i : Fin k, S * ePrev i = ePrev i ∧ ePrev i * S = ePrev i := fun i => by
      constructor
      · dsimp only [S]
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · rw [← sq, hidem i]
        · intro j _ hji; exact hortho j i hji
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · dsimp only [S]
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [← sq, hidem i]
        · intro j _ hji; exact hortho i j hji.symm
        · intro hi; exact absurd (Finset.mem_univ i) hi
    have hf_e : ∀ i : Fin k, f * ePrev i = 0 ∧ ePrev i * f = 0 := fun i => by
      dsimp only [f]
      rw [sub_mul, one_mul, (hS_e i).1, sub_self, mul_sub, mul_one, (hS_e i).2, sub_self]
      exact ⟨rfl, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (eBar ⟨k, by omega⟩)
    let x₀ : A := f * a * f
    have hx₀_mk : Ideal.Quotient.mk I x₀ = eBar ⟨k, by omega⟩ := by
      have hf_mk : Ideal.Quotient.mk I f = 1 - ∑ i : Fin k, eBar ⟨i.val, by have := i.isLt; omega⟩ := by
        dsimp only [f, S]
        rw [map_sub, map_one, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hmk i
      have he_left : (1 - ∑ i : Fin k, eBar ⟨i.val, by have := i.isLt; omega⟩) * eBar ⟨k, by omega⟩ =
          eBar ⟨k, by omega⟩ := by
        rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero, sub_zero]
        intro i _
        have hne : (⟨i.val, by have := i.isLt; omega⟩ : Fin t) ≠ ⟨k, by omega⟩ := fun h => by
          have : i.val = k := congrArg Fin.val h
          have := i.isLt
          omega
        exact heBar_ortho _ _ hne
      have he_right : eBar ⟨k, by omega⟩ * (1 - ∑ i : Fin k, eBar ⟨i.val, by have := i.isLt; omega⟩) =
          eBar ⟨k, by omega⟩ := by
        rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero, sub_zero]
        intro i _
        have hne : (⟨i.val, by have := i.isLt; omega⟩ : Fin t) ≠ ⟨k, by omega⟩ := fun h => by
          have : i.val = k := congrArg Fin.val h
          have := i.isLt
          omega
        exact heBar_ortho _ _ hne.symm
      dsimp only [x₀]
      rw [map_mul, map_mul, hf_mk, ha, he_left, he_right]
    have hx₀_idem : x₀ ^ 2 - x₀ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hx₀_mk, heBar_idem, sub_self]
    obtain ⟨ek, hek_idem, hek_mod, hek_lz, hek_rz⟩ :=
      henselLiftIdempotent I hr x₀ hx₀_idem
    have hek_e : ∀ i : Fin k, ePrev i * ek = 0 ∧ ek * ePrev i = 0 := fun i =>
      ⟨hek_lz (ePrev i) (by dsimp only [x₀]; rw [← mul_assoc, ← mul_assoc, (hf_e i).2, zero_mul, zero_mul]),
       hek_rz (ePrev i) (by dsimp only [x₀]; rw [mul_assoc, (hf_e i).1, mul_zero])⟩
    let eNew : Fin (k + 1) → A := Fin.snoc ePrev ek
    refine ⟨eNew, ?_, ?_, ?_⟩
    · intro s
      refine Fin.lastCases ?_ (fun i => ?_) s
      · simpa [eNew] using hek_idem
      · simpa [eNew] using hidem i
    · intro s₁ s₂ hne
      cases s₁ using Fin.lastCases with
      | last =>
        cases s₂ using Fin.lastCases with
        | last => exact absurd rfl hne
        | cast i₂ => simpa [eNew] using (hek_e i₂).2
      | cast i₁ =>
        cases s₂ using Fin.lastCases with
        | last => simpa [eNew] using (hek_e i₁).1
        | cast i₂ =>
          have hi_ne : i₁ ≠ i₂ := fun h => hne (congrArg Fin.castSucc h)
          simpa [eNew] using hortho i₁ i₂ hi_ne
    · intro s
      refine Fin.lastCases ?_ (fun i => ?_) s
      · simp only [eNew, Fin.snoc_last, Fin.val_last]
        have hsub : Ideal.Quotient.mk I (ek - x₀) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hek_mod
        rw [map_sub, sub_eq_zero] at hsub
        rw [hsub, hx₀_mk]
      · simp only [eNew, Fin.snoc_castSucc, Fin.val_castSucc]
        exact hmk i

section CornerSubSection

-- Peirce corner `e A e` as an associative `k`-algebra with identity `e`.
private structure CornerSub (A : Type*) [Ring A] (e : A) (he : e ^ 2 = e) where
  val : A
  left_id : e * val = val
  right_id : val * e = val

private theorem cornerSub_ext {A : Type*} [Ring A] {e : A} {he : e ^ 2 = e}
    {x y : CornerSub A e he} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

@[instance_reducible]
private def cornerAddCommGroup (A : Type*) [Ring A] (e : A) (he : e ^ 2 = e) :
    AddCommGroup (CornerSub A e he) where
  add x y := ⟨x.val + y.val, by rw [mul_add, x.left_id, y.left_id],
    by rw [add_mul, x.right_id, y.right_id]⟩
  add_assoc x y z := cornerSub_ext (add_assoc x.val y.val z.val)
  zero := ⟨0, by simp, by simp⟩
  zero_add x := cornerSub_ext (zero_add x.val)
  add_zero x := cornerSub_ext (add_zero x.val)
  nsmul n x := ⟨n • x.val,
    by rw [nsmul_eq_mul, ← mul_assoc, (Nat.cast_comm n e).symm, mul_assoc, x.left_id, ← nsmul_eq_mul],
    by rw [nsmul_eq_mul, mul_assoc, x.right_id, ← nsmul_eq_mul]⟩
  nsmul_zero x := cornerSub_ext (zero_nsmul _)
  nsmul_succ n x := cornerSub_ext (succ_nsmul _ _)
  neg x := ⟨-x.val, by rw [mul_neg, x.left_id], by rw [neg_mul, x.right_id]⟩
  zsmul z x := ⟨z • x.val,
    by rw [zsmul_eq_mul, ← mul_assoc, (Int.cast_comm z e).symm, mul_assoc, x.left_id, ← zsmul_eq_mul],
    by rw [zsmul_eq_mul, mul_assoc, x.right_id, ← zsmul_eq_mul]⟩
  zsmul_zero' x := cornerSub_ext (zero_zsmul _)
  zsmul_succ' n x := cornerSub_ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := cornerSub_ext (by
    change (Int.negSucc n : ℤ) • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel x := cornerSub_ext (neg_add_cancel x.val)
  add_comm x y := cornerSub_ext (add_comm x.val y.val)

@[instance_reducible]
private def cornerRing (A : Type*) [Ring A] (e : A) (he : e ^ 2 = e) :
    Ring (CornerSub A e he) where
  __ := cornerAddCommGroup A e he
  one := ⟨e, by rw [← sq, he], by rw [← sq, he]⟩
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.left_id], by rw [mul_assoc, y.right_id]⟩
  mul_assoc x y z := cornerSub_ext (mul_assoc x.val y.val z.val)
  one_mul x := cornerSub_ext x.left_id
  mul_one x := cornerSub_ext x.right_id
  left_distrib x y z := cornerSub_ext (left_distrib x.val y.val z.val)
  right_distrib x y z := cornerSub_ext (right_distrib x.val y.val z.val)
  zero_mul x := cornerSub_ext (zero_mul x.val)
  mul_zero x := cornerSub_ext (mul_zero x.val)
  natCast n := ⟨(n : A) * e,
    by rw [← mul_assoc, (Nat.cast_comm n e).symm, mul_assoc, ← sq, he],
    by rw [mul_assoc, ← sq, he]⟩
  natCast_zero := cornerSub_ext (by change ((0 : ℕ) : A) * e = 0; simp)
  natCast_succ n := cornerSub_ext (by
    change ((n + 1 : ℕ) : A) * e = (n : A) * e + e
    simp [add_mul])
  intCast z := ⟨(z : A) * e,
    by rw [← mul_assoc, (Int.cast_comm z e).symm, mul_assoc, ← sq, he],
    by rw [mul_assoc, ← sq, he]⟩
  intCast_ofNat n := cornerSub_ext (by change ((n : ℤ) : A) * e = (n : A) * e; simp)
  intCast_negSucc n := cornerSub_ext (by
    change (Int.negSucc n : A) * e = -(((n + 1 : ℕ) : A) * e)
    simp [Int.negSucc_eq, add_mul, neg_mul])

@[instance_reducible]
private def cornerAlgebra {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (e : A) (he : e ^ 2 = e) :
    letI := cornerRing A e he
    Algebra k (CornerSub A e he) :=
  letI := cornerRing A e he
  { smul := fun c x => ⟨c • x.val, by rw [mul_smul_comm, x.left_id],
      by rw [smul_mul_assoc, x.right_id]⟩
    algebraMap :=
      { toFun := fun c => ⟨c • e, by rw [mul_smul_comm, ← sq, he], by rw [smul_mul_assoc, ← sq, he]⟩
        map_one' := cornerSub_ext (one_smul k e)
        map_mul' := fun c₁ c₂ => cornerSub_ext (by
          change (c₁ * c₂) • e = (c₁ • e) * (c₂ • e)
          rw [smul_mul_smul_comm, ← sq, he])
        map_zero' := cornerSub_ext (zero_smul k e)
        map_add' := fun c₁ c₂ => cornerSub_ext (add_smul c₁ c₂ e) }
    commutes' := fun c x => cornerSub_ext (by
      change (c • e) * x.val = x.val * (c • e)
      rw [smul_mul_assoc, x.left_id, mul_smul_comm, x.right_id])
    smul_def' := fun c x => cornerSub_ext (by
      change c • x.val = (c • e) * x.val
      rw [smul_mul_assoc, x.left_id]) }

attribute [local instance] cornerRing cornerAlgebra

-- Polynomial step `c * X^(m+1) = (c * X^m) * X` compatible across Mathlib versions.
private theorem monomial_succ_eq_mul_X' {k : Type*} [Semiring k] (m : Nat) (c : k) :
    Polynomial.monomial (m + 1) c = Polynomial.monomial m c * Polynomial.X := by
  ext t; cases t with
  | zero => simp
  | succ t => simp [Polynomial.coeff_monomial]

-- First-order Taylor expansion in any commutative `k`-algebra `R`.
private theorem aeval_add_taylor {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (p : Polynomial k) (x h : R) :
    ∃ q : R, Polynomial.aeval (x + h) p =
      Polynomial.aeval x p + Polynomial.aeval x (Polynomial.derivative p) * h + h ^ 2 * q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, hq₁⟩
    rcases ih₂ with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    simp only [map_add, hq₁, hq₂]
    ring
  | monomial n a =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      rcases ih with ⟨q, hq⟩
      rw [monomial_succ_eq_mul_X' n a]
      simp only [map_mul, Polynomial.aeval_X, Polynomial.derivative_mul, Polynomial.derivative_X,
        mul_one, map_add]
      rw [hq]
      refine ⟨Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a)) +
        q * (x + h), ?_⟩
      ring

-- Newton root lifting in a single Peirce corner `CornerSub A e he`.
private theorem newtonLiftRootCorner {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {I : Ideal A} [I.IsTwoSided] {r : Nat} (hr : I ^ r = ⊥)
    (e : A) (he : e ^ 2 = e)
    (K : Type*) [Field K] [Algebra k K]
    (π_corner : RingHom (CornerSub A e he) K)
    (hker_nilp : ∀ z : CornerSub A e he, π_corner z = 0 → z.val ∈ I)
    (hπ_alg : ∀ c : k, π_corner (algebraMap k (CornerSub A e he) c) = algebraMap k K c)
    (αBar : K) (hsep : Polynomial.aeval αBar (Polynomial.derivative (minpoly k αBar)) ≠ 0)
    (hprim : ∀ y : K, ∃ g : Polynomial k, Polynomial.aeval αBar g = y)
    (x₀ : CornerSub A e he) (hx₀ : π_corner x₀ = αBar) :
    ∃ b : CornerSub A e he,
      Polynomial.aeval b (minpoly k αBar) = 0 ∧ π_corner b = αBar := by
  let φ : Polynomial k →ₐ[k] CornerSub A e he := Polynomial.aeval x₀
  let C : Subalgebra k (CornerSub A e he) := φ.range
  have hC_comm : ∀ u v : C, u * v = v * u := by
    rintro ⟨u, p, rfl⟩ ⟨v, q, rfl⟩
    ext
    change Polynomial.aeval x₀ p * Polynomial.aeval x₀ q =
      Polynomial.aeval x₀ q * Polynomial.aeval x₀ p
    rw [← map_mul, ← map_mul, mul_comm p q]
  let : CommRing C :=
    { (inferInstance : Ring C) with
      mul_comm := hC_comm }
  let πC : C →ₐ[k] K :=
    { toFun := fun u => π_corner u.1
      map_one' := π_corner.map_one
      map_mul' := fun u v => π_corner.map_mul u.1 v.1
      map_zero' := π_corner.map_zero
      map_add' := fun u v => π_corner.map_add u.1 v.1
      commutes' := fun c => hπ_alg c }
  have hπC_aeval : ∀ (u : C) (q : Polynomial k),
      πC (Polynomial.aeval u q) = Polynomial.aeval (πC u) q := by
    intro u q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes]
  let kerC : Ideal C := RingHom.ker πC.toRingHom
  have hkerC_nilp : kerC ^ r = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hmem : ∀ s : Nat, ∀ y ∈ kerC ^ s, y.1.val ∈ I ^ s := by
      intro s
      induction s with
      | zero =>
        intro y _
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ s ih =>
        intro y hy
        rw [pow_succ'] at hy
        let J_lift : Ideal C :=
          { carrier := { w : C | w.1.val ∈ I ^ (s + 1) }
            zero_mem' := by change (0 : C).1.val ∈ I ^ (s + 1); exact (I ^ (s + 1)).zero_mem
            add_mem' := fun ha hb => (I ^ (s + 1)).add_mem ha hb
            smul_mem' := fun c w hw => by
              change (c.1.val * w.1.val) ∈ I ^ (s + 1)
              exact (I ^ (s + 1)).mul_mem_left _ hw }
        have hle : kerC * kerC ^ s ≤ J_lift := by
          rw [Ideal.mul_le]
          intro a ha b hb
          change (a.1.val * b.1.val) ∈ I ^ (s + 1)
          rw [Ideal.IsTwoSided.pow_succ]
          exact Ideal.mul_mem_mul (hker_nilp a.1 ha) (ih b hb)
        exact hle hy
    have hzI := hmem r z hz
    rw [hr] at hzI
    exact Subtype.ext (cornerSub_ext hzI)
  let p := minpoly k αBar
  let xC0 : C := ⟨x₀, Polynomial.X, by simp [φ]⟩
  obtain ⟨g, hg⟩ := hprim (Polynomial.aeval αBar (Polynomial.derivative p))⁻¹
  let gC0 : C := ⟨Polynomial.aeval x₀ g, g, rfl⟩
  have hxC0_mk : πC xC0 = αBar := hx₀
  have hu0 : Polynomial.aeval xC0 p ∈ kerC := by
    change πC (Polynomial.aeval xC0 p) = 0
    rw [hπC_aeval, hxC0_mk, minpoly.aeval]
  have hw0 : 1 - Polynomial.aeval xC0 (Polynomial.derivative p) * gC0 ∈ kerC := by
    change πC (1 - Polynomial.aeval xC0 (Polynomial.derivative p) * gC0) = 0
    have hg_eval : πC gC0 = Polynomial.aeval αBar g := by
      have hg_eq : gC0 = Polynomial.aeval xC0 g := by
        ext
        change Polynomial.aeval x₀ g = C.val (Polynomial.aeval xC0 g)
        exact Polynomial.aeval_algHom_apply C.val xC0 g
      rw [hg_eq, hπC_aeval, hxC0_mk]
    rw [map_sub, map_one, map_mul, hπC_aeval, hxC0_mk, hg_eval, hg, mul_inv_cancel₀ hsep,
      sub_self]
  -- Invert `1 - w` for any `w ∈ kerC` via finite geometric sum.
  have inv_of_one_sub_ker : ∀ w ∈ kerC, ∃ invW : C, (1 - w) * invW = 1 := fun w hw => by
    have hwr : w ^ r = 0 := by
      have hm := Ideal.pow_mem_pow hw r
      rw [hkerC_nilp] at hm
      exact hm
    refine ⟨∑ j ∈ Finset.range r, w ^ j, ?_⟩
    rw [one_sub_mul_geom_sum w r, hwr, sub_zero]
  have hd0_unit : IsUnit (Polynomial.aeval xC0 (Polynomial.derivative p)) := by
    obtain ⟨inv1, hinv1⟩ := inv_of_one_sub_ker _ hw0
    have hmul : Polynomial.aeval xC0 (Polynomial.derivative p) * (gC0 * inv1) = 1 := by
      have h1 : Polynomial.aeval xC0 (Polynomial.derivative p) * gC0 =
          1 - (1 - Polynomial.aeval xC0 (Polynomial.derivative p) * gC0) := by ring
      rw [← mul_assoc, h1, hinv1]
    exact IsUnit.of_mul_eq_one _ hmul
  -- Quadratic Newton iteration in `C`.
  have hiter : ∀ m : Nat, ∃ xm : C,
      πC xm = αBar ∧
      Polynomial.aeval xm p ∈ kerC ^ (2 ^ m) ∧
      IsUnit (Polynomial.aeval xm (Polynomial.derivative p)) := by
    intro m
    induction m with
    | zero => exact ⟨xC0, hxC0_mk, by simpa using hu0, hd0_unit⟩
    | succ m ih =>
      rcases ih with ⟨xm, hxm_mk, hum, hdm⟩
      rcases hdm.exists_right_inv with ⟨inv_dm, hinv_dm⟩
      let hm_step : C := -(Polynomial.aeval xm p * inv_dm)
      have h_mem : hm_step ∈ kerC ^ (2 ^ m) :=
        Submodule.neg_mem _ ((kerC ^ (2 ^ m)).mul_mem_right _ hum)
      have h_in_ker : hm_step ∈ kerC :=
        Ideal.pow_le_self (Nat.ne_of_gt (Nat.pow_pos (by decide))) h_mem
      have hxm1_mk : πC (xm + hm_step) = αBar := by
        have h0 : πC hm_step = 0 := h_in_ker
        rw [map_add, h0, add_zero, hxm_mk]
      obtain ⟨q, hq⟩ := aeval_add_taylor p xm hm_step
      have hum1 : Polynomial.aeval (xm + hm_step) p ∈ kerC ^ (2 ^ (m + 1)) := by
        have hcancel : Polynomial.aeval xm p +
            Polynomial.aeval xm (Polynomial.derivative p) * hm_step = 0 := by
          dsimp only [hm_step]
          calc Polynomial.aeval xm p +
                Polynomial.aeval xm (Polynomial.derivative p) * -(Polynomial.aeval xm p * inv_dm)
              = Polynomial.aeval xm p -
                (Polynomial.aeval xm (Polynomial.derivative p) * inv_dm) * Polynomial.aeval xm p := by
                  ring
            _ = 0 := by rw [hinv_dm, one_mul, sub_self]
        rw [hq, hcancel, zero_add, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, pow_add, sq]
        exact (kerC ^ (2 ^ m) * kerC ^ (2 ^ m)).mul_mem_right _
          (Ideal.mul_mem_mul h_mem h_mem)
      obtain ⟨q', hq'⟩ := aeval_add_taylor (Polynomial.derivative p) xm hm_step
      let w : C := -(inv_dm * (Polynomial.aeval xm (Polynomial.derivative (Polynomial.derivative p)) *
        hm_step + hm_step ^ 2 * q'))
      have hw_mem : w ∈ kerC := by
        refine Submodule.neg_mem _ (kerC.mul_mem_left _ (kerC.add_mem
          (kerC.mul_mem_left _ h_in_ker)
          (kerC.mul_mem_right _ (by rw [sq]; exact kerC.mul_mem_left _ h_in_ker))))
      obtain ⟨inv1, hinv1⟩ := inv_of_one_sub_ker w hw_mem
      have hdm1 : IsUnit (Polynomial.aeval (xm + hm_step) (Polynomial.derivative p)) := by
        refine IsUnit.of_mul_eq_one (inv_dm * inv1) ?_
        have hfac : Polynomial.aeval (xm + hm_step) (Polynomial.derivative p) =
            Polynomial.aeval xm (Polynomial.derivative p) * (1 - w) := by
          rw [hq']
          dsimp only [w]
          calc Polynomial.aeval xm (Polynomial.derivative p) +
                Polynomial.aeval xm (Polynomial.derivative (Polynomial.derivative p)) * hm_step +
                hm_step ^ 2 * q'
              = Polynomial.aeval xm (Polynomial.derivative p) +
                  (Polynomial.aeval xm (Polynomial.derivative p) * inv_dm) *
                    (Polynomial.aeval xm (Polynomial.derivative (Polynomial.derivative p)) *
                      hm_step + hm_step ^ 2 * q') := by
                    rw [hinv_dm, one_mul]; ring
            _ = Polynomial.aeval xm (Polynomial.derivative p) * (1 -
                  -(inv_dm * (Polynomial.aeval xm (Polynomial.derivative (Polynomial.derivative p)) *
                    hm_step + hm_step ^ 2 * q'))) := by ring
        rw [hfac, mul_assoc, ← mul_assoc (1 - w), mul_comm (1 - w) inv_dm,
          mul_assoc inv_dm (1 - w) inv1, hinv1, mul_one, hinv_dm]
      exact ⟨xm + hm_step, hxm1_mk, hum1, hdm1⟩
  obtain ⟨xr, hxr_mk, hxr_mem, _⟩ := hiter r
  have hle : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have hbot : Polynomial.aeval xr p = 0 := by
    have hmem := Ideal.pow_le_pow_right hle hxr_mem
    rw [hkerC_nilp] at hmem
    exact hmem
  refine ⟨xr.1, ?_, hxr_mk⟩
  have hsub := congrArg Subtype.val hbot
  change C.val (Polynomial.aeval xr p) = 0 at hsub
  rwa [← Polynomial.aeval_algHom_apply] at hsub

/-- **Commutative Wedderburn–Malcev Splitting (`commutative_wedderburn_malcev_splitting`):**
Over every perfect field `k` (`[PerfectField k]`), if a finite-dimensional associative `k`-algebra
`A` has a commutative semisimple quotient `A ⧸ Ring.jacobson A`, then there exists a
**commutative** `k`-subalgebra `B : Subalgebra k A` splitting `A = B ⊕ rad A`
(with `∀ a : A, ∃ b ∈ B, ∃ j ∈ Ring.jacobson A, a = b + j` and `B ⊓ Ring.jacobson A = ⊥` as
`k`-submodules), together with `r : Nat` such that `(Ring.jacobson A) ^ r = ⊥`. -/
theorem commutative_wedderburn_malcev_splitting (k A : Type*) [Field k] [PerfectField k]
    [Ring A] [Algebra k A] [Module.Finite k A]
    (hcomm : ∀ x y : A ⧸ Ring.jacobson A, x * y = y * x) :
    ∃ (B : Subalgebra k A) (r : Nat),
      (∀ x y : B, x * y = y * x) ∧
      (∀ a : A, ∃ b ∈ B, ∃ j ∈ Ring.jacobson A, a = b + j) ∧
      (∀ b ∈ B, b ∈ Ring.jacobson A → b = 0) ∧
      (Ring.jacobson A) ^ r = ⊥ := by
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  obtain ⟨r, hr⟩ := (IsSemiprimaryRing.isNilpotent : ∃ r : Nat, (Ring.jacobson A) ^ r = ⊥)
  let Jac := Ring.jacobson A
  have : Module.Finite k (A ⧸ Jac) := Module.Finite.quotient k Jac
  obtain ⟨t, D, d, instDiv, instAlg, instFinD, hd_nz, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k (A ⧸ Jac)
  have hd_eq_one : ∀ s : Fin t, d s = 1 := fun s => by
    by_contra hne
    have hd2 : 2 ≤ d s := by have := NeZero.ne (d s); omega
    let : DivisionRing (D s) := instDiv s
    obtain ⟨i₀, j₀, hpow⟩ := matrix_ge2_nonnilpotent_commutator (D := D s) hd2
    have hmat_comm : (i₀ : Matrix (Fin (d s)) (Fin (d s)) (D s)) * j₀ =
        (j₀ : _) * i₀ := by
      let ui : Π α : Fin t, Matrix (Fin (d α)) (Fin (d α)) (D α) :=
        fun α => if h : α = s then h ▸ (i₀ : _) else 0
      let uj : Π α : Fin t, Matrix (Fin (d α)) (Fin (d α)) (D α) :=
        fun α => if h : α = s then h ▸ (j₀ : _) else 0
      have hc := congrFun (congrArg e (hcomm (e.symm ui) (e.symm uj))) s
      simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply] at hc
      have hui : ui s = i₀ := by dsimp only [ui]; split_ifs with h <;> [rfl; exact absurd rfl h]
      have huj : uj s = j₀ := by dsimp only [uj]; split_ifs with h <;> [rfl; exact absurd rfl h]
      rw [hui, huj] at hc
      exact hc
    apply hpow 1
    simp [pow_one, hmat_comm]
  have hD_comm : ∀ s : Fin t, ∀ a b : D s, a * b = b * a := fun s a b => by
    let : DivisionRing (D s) := instDiv s
    let ua : Π α : Fin t, Matrix (Fin (d α)) (Fin (d α)) (D α) :=
      fun α => if h : α = s then h ▸ Matrix.scalar (Fin (d s)) a else 0
    let ub : Π α : Fin t, Matrix (Fin (d α)) (Fin (d α)) (D α) :=
      fun α => if h : α = s then h ▸ Matrix.scalar (Fin (d s)) b else 0
    have hc := congrFun (congrFun (congrFun (congrArg e (hcomm (e.symm ua) (e.symm ub))) s)
      ⟨0, by have := hd_eq_one s; omega⟩) ⟨0, by have := hd_eq_one s; omega⟩
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply] at hc
    have hfin : (Finset.univ : Finset (Fin (d s))) = {⟨0, by have := hd_eq_one s; omega⟩} := by
      ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := m.isLt; have := hd_eq_one s; omega)
    have hua : ua s = Matrix.scalar (Fin (d s)) a := by
      dsimp only [ua]; split_ifs with h <;> [rfl; exact absurd rfl h]
    have hub : ub s = Matrix.scalar (Fin (d s)) b := by
      dsimp only [ub]; split_ifs with h <;> [rfl; exact absurd rfl h]
    rw [hua, hub] at hc
    rw [Matrix.mul_apply, Matrix.mul_apply, hfin, Finset.sum_singleton, Finset.sum_singleton] at hc
    simpa [Matrix.scalar_apply] using hc
  let instField : ∀ s : Fin t, Field (D s) := fun s =>
    { (instDiv s) with
      mul_comm := hD_comm s }
  let e_field : (A ⧸ Jac) ≃ₐ[k] Π s : Fin t, D s :=
    { toFun := fun q s => e q s ⟨0, by have := hd_eq_one s; omega⟩ ⟨0, by have := hd_eq_one s; omega⟩
      invFun := fun v => e.symm fun s => Matrix.scalar (Fin (d s)) (v s)
      left_inv := fun q => by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        funext s i j
        have hi0 : i = ⟨0, by have := hd_eq_one s; omega⟩ :=
          Fin.ext (by have := i.isLt; have := hd_eq_one s; omega)
        have hj0 : j = ⟨0, by have := hd_eq_one s; omega⟩ :=
          Fin.ext (by have := j.isLt; have := hd_eq_one s; omega)
        subst hi0 hj0
        simp [Matrix.scalar_apply]
      right_inv := fun v => funext fun s => by
        dsimp only
        rw [AlgEquiv.apply_symm_apply]
        simp [Matrix.scalar_apply]
      map_mul' := fun q₁ q₂ => funext fun s => by
        dsimp only [Pi.mul_apply]
        rw [map_mul]
        dsimp only [Pi.mul_apply]
        rw [Matrix.mul_apply]
        have hfin : (Finset.univ : Finset (Fin (d s))) = {⟨0, by have := hd_eq_one s; omega⟩} := by
          ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := m.isLt; have := hd_eq_one s; omega)
        rw [hfin, Finset.sum_singleton]
      map_add' := fun q₁ q₂ => funext fun s => by simp [map_add]
      commutes' := fun c => funext fun s => by
        dsimp only [Pi.algebraMap_apply]
        rw [e.commutes c]
        change (algebraMap k (Matrix (Fin (d s)) (Fin (d s)) (D s)) c)
          ⟨0, by have := hd_eq_one s; omega⟩ ⟨0, by have := hd_eq_one s; omega⟩ =
          algebraMap k (D s) c
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
          ← Algebra.algebraMap_eq_smul_one] }
  classical
  let eBar : Fin t → A ⧸ Jac := fun s => e_field.symm (Pi.single s 1)
  have heBar_idem : ∀ s, eBar s ^ 2 = eBar s := fun s => by
    apply e_field.injective
    simp only [sq, map_mul, eBar, AlgEquiv.apply_symm_apply]
    funext α
    rcases eq_or_ne α s with rfl | hne
    · simp
    · simp [hne]
  have heBar_ortho : ∀ s₁ s₂, s₁ ≠ s₂ → eBar s₁ * eBar s₂ = 0 := fun s₁ s₂ hne => by
    apply e_field.injective
    simp only [map_mul, map_zero, eBar, AlgEquiv.apply_symm_apply]
    funext α
    dsimp only [Pi.mul_apply, Pi.zero_apply]
    by_cases h1 : α = s₁
    · subst h1; simp [hne.symm]
    · simp [h1]
  obtain ⟨e_lift, he_idem, he_ortho, he_mk⟩ :=
    liftOrthoIdempotents Jac hr eBar heBar_idem heBar_ortho t (le_refl t)
  have he_sum_one : (∑ s : Fin t, e_lift s) = 1 := by
    let z : A := 1 - ∑ s : Fin t, e_lift s
    have hz_in : z ∈ Jac := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      dsimp only [z]
      rw [map_sub, map_one, map_sum]
      have hsum_bar : (∑ s : Fin t, Ideal.Quotient.mk Jac (e_lift s)) = 1 := by
        apply e_field.injective
        rw [map_sum, map_one]
        funext α
        simp only [Finset.sum_apply, Pi.one_apply]
        rw [Finset.sum_eq_single α]
        · rw [he_mk α]; simp [eBar]
        · intro s _ hs; rw [he_mk s]; simp [eBar, hs.symm]
        · intro h; exact absurd (Finset.mem_univ α) h
      rw [hsum_bar, sub_self]
    have hz_idem : z ^ 2 = z := by
      have hS_idem : (∑ s : Fin t, e_lift s) ^ 2 = ∑ s : Fin t, e_lift s := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single s]
        · rw [← sq, he_idem s]
        · intro s' _ hs'; exact he_ortho s s' hs'.symm
        · intro h; exact absurd (Finset.mem_univ s) h
      dsimp only [z]
      calc (1 - ∑ s : Fin t, e_lift s) ^ 2
          = (1 - ∑ s : Fin t, e_lift s) * (1 - ∑ s : Fin t, e_lift s) := sq _
        _ = 1 - ∑ s : Fin t, e_lift s -
              (∑ s : Fin t, e_lift s - (∑ s : Fin t, e_lift s) ^ 2) := by noncomm_ring
        _ = 1 - ∑ s : Fin t, e_lift s := by rw [hS_idem, sub_self, sub_zero]
    have hz_pow : ∀ m : Nat, 1 ≤ m → z ^ m = z := fun m hm => by
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m => rw [pow_succ, ih (by omega), ← sq, hz_idem]
    have hz_nilp : z ^ r = 0 := by
      have hmem := Ideal.pow_mem_pow hz_in r
      rw [hr] at hmem
      exact hmem
    have hz0 : z = 0 := by
      by_cases hr0 : r = 0
      · subst hr0
        have hbot : (⊤ : Ideal A) = ⊥ := by
          rw [← Ideal.one_eq_top, ← Submodule.pow_zero (Ring.jacobson A), hr]
          rfl
        have h10 : (1 : A) = 0 := by
          change (1 : A) ∈ (⊥ : Ideal A)
          rw [← hbot]
          exact Submodule.mem_top
        rw [← mul_one z, h10, mul_zero]
      · rw [← hz_pow r (Nat.one_le_iff_ne_zero.mpr hr0), hz_nilp]
    exact (sub_eq_zero.mp hz0).symm
  -- Lift primitive element `ᾱ_s ∈ D s` inside each Peirce corner `CornerSub A (e_lift s) (he_idem s)`.
  have hlift_b : ∀ s : Fin t, ∃ (αBar : D s) (b : CornerSub A (e_lift s) (he_idem s)),
      (let _ := instField s; let _ := instAlg s; IntermediateField.adjoin k {αBar} = ⊤) ∧
      Polynomial.aeval b (minpoly k αBar) = 0 ∧
      e_field (Ideal.Quotient.mk Jac b.val) s = αBar ∧
      (∀ s' : Fin t, s' ≠ s → e_field (Ideal.Quotient.mk Jac b.val) s' = 0) := fun s => by
    let : Field (D s) := instField s
    let : Algebra k (D s) := instAlg s
    let : Module.Finite k (D s) := instFinD s
    have : Algebra.IsSeparable k (D s) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    obtain ⟨αBar, hαBar⟩ := Field.exists_primitive_element k (D s)
    have hsep : Polynomial.aeval αBar (Polynomial.derivative (minpoly k αBar)) ≠ 0 := by
      have hsep_p : (minpoly k αBar).Separable := Algebra.IsSeparable.isSeparable k αBar
      rcases hsep_p with ⟨a, b, hab⟩
      have hev := congrArg (Polynomial.aeval αBar) hab
      rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at hev
      intro h0
      rw [h0, mul_zero] at hev
      exact zero_ne_one hev
    have hprim : ∀ y : D s, ∃ g : Polynomial k, Polynomial.aeval αBar g = y := fun y => by
      have hy : y ∈ (IntermediateField.adjoin k {αBar}).toSubalgebra := by
        rw [hαBar]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic αBar), Algebra.adjoin_singleton_eq_range_aeval] at hy
      exact hy
    let π_corner : CornerSub A (e_lift s) (he_idem s) →+* D s :=
      { toFun := fun x => e_field (Ideal.Quotient.mk Jac x.val) s
        map_one' := by
          change e_field (Ideal.Quotient.mk Jac (e_lift s)) s = 1
          rw [he_mk s]; simp [eBar]
        map_mul' := fun x y => by
          change e_field (Ideal.Quotient.mk Jac (x.val * y.val)) s = _
          simp [map_mul]
        map_zero' := by
          change e_field (Ideal.Quotient.mk Jac 0) s = 0
          simp
        map_add' := fun x y => by
          change e_field (Ideal.Quotient.mk Jac (x.val + y.val)) s = _
          simp [map_add] }
    have hker_nilp : ∀ z : CornerSub A (e_lift s) (he_idem s),
        π_corner z = 0 → z.val ∈ Jac := fun z hz => by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply e_field.injective
      rw [map_zero]
      funext s'
      by_cases hs' : s' = s
      · subst hs'; exact hz
      · have hmul : Ideal.Quotient.mk Jac z.val =
            Ideal.Quotient.mk Jac (e_lift s) * Ideal.Quotient.mk Jac z.val := by
          rw [← map_mul, z.left_id]
        rw [hmul, map_mul, he_mk s]
        simp [eBar, hs']
    have hπ_alg : ∀ c : k, π_corner (algebraMap k (CornerSub A (e_lift s) (he_idem s)) c) =
        algebraMap k (D s) c := fun c => by
      change e_field (Ideal.Quotient.mk Jac (c • e_lift s)) s = algebraMap k (D s) c
      have hsm : c • e_lift s = algebraMap k A c * e_lift s := Algebra.smul_def c (e_lift s)
      rw [hsm, map_mul, Ideal.Quotient.mk_algebraMap, map_mul, AlgEquiv.commutes, he_mk s]
      simp [eBar]
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (I := Jac) (e_field.symm (Pi.single s αBar))
    let x₀ : CornerSub A (e_lift s) (he_idem s) :=
      ⟨e_lift s * a₀ * e_lift s,
       by rw [← mul_assoc, ← mul_assoc, ← sq, he_idem s],
       by rw [mul_assoc, ← sq, he_idem s]⟩
    have hx₀ : π_corner x₀ = αBar := by
      change e_field (Ideal.Quotient.mk Jac (e_lift s * a₀ * e_lift s)) s = αBar
      simp only [map_mul, he_mk s, ha₀]
      simp [eBar]
    obtain ⟨b, hb_aeval, hb_mk⟩ :=
      newtonLiftRootCorner hr (e_lift s) (he_idem s) (D s) π_corner hker_nilp hπ_alg αBar
        hsep hprim x₀ hx₀
    refine ⟨αBar, b, hαBar, hb_aeval, hb_mk, fun s' hs' => ?_⟩
    have hmul : Ideal.Quotient.mk Jac b.val =
        Ideal.Quotient.mk Jac (e_lift s) * Ideal.Quotient.mk Jac b.val := by
      rw [← map_mul, b.left_id]
    rw [hmul, map_mul, he_mk s]
    simp [eBar, hs']
  let αBar_of : (s : Fin t) → D s := fun s => (hlift_b s).choose
  let b_of : ∀ s : Fin t, CornerSub A (e_lift s) (he_idem s) :=
    fun s => (hlift_b s).choose_spec.choose
  have hb_spec : ∀ s : Fin t,
      (let _ := instField s; let _ := instAlg s; IntermediateField.adjoin k {αBar_of s} = ⊤) ∧
      Polynomial.aeval (b_of s) (minpoly k (αBar_of s)) = 0 ∧
      e_field (Ideal.Quotient.mk Jac (b_of s).val) s = αBar_of s ∧
      (∀ s' : Fin t, s' ≠ s → e_field (Ideal.Quotient.mk Jac (b_of s).val) s' = 0) :=
    fun s => (hlift_b s).choose_spec.choose_spec
  let evalCorner : ∀ s : Fin t, Polynomial k →ₐ[k] CornerSub A (e_lift s) (he_idem s) :=
    fun s => Polynomial.aeval (b_of s)
  let Φ : (Fin t → Polynomial k) →ₐ[k] A :=
    { toFun := fun q => ∑ s : Fin t, (evalCorner s (q s)).val
      map_one' := by
        simp only [Pi.one_apply, map_one]
        exact he_sum_one
      map_mul' := fun q₁ q₂ => by
        simp only [Pi.mul_apply, map_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single s₁]
        · rfl
        · intro s₂ _ hs₂
          have hl : (evalCorner s₁ (q₁ s₁)).val =
              (evalCorner s₁ (q₁ s₁)).val * e_lift s₁ := (evalCorner s₁ (q₁ s₁)).right_id.symm
          have hr' : (evalCorner s₂ (q₂ s₂)).val =
              e_lift s₂ * (evalCorner s₂ (q₂ s₂)).val := (evalCorner s₂ (q₂ s₂)).left_id.symm
          rw [hl, hr', mul_assoc, ← mul_assoc (e_lift s₁), he_ortho s₁ s₂ hs₂.symm,
            zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ s₁) h
      map_zero' := by
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [Pi.zero_apply, map_zero]
        rfl
      map_add' := fun q₁ q₂ => by
        simp only [Pi.add_apply, map_add]
        exact Finset.sum_add_distrib
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, map_smul, map_one]
        have hterm : ∀ s : Fin t,
            (c • (1 : CornerSub A (e_lift s) (he_idem s))).val = c • e_lift s := fun _ => rfl
        simp_rw [hterm, ← Finset.smul_sum, he_sum_one] }
  have h_eval : ∀ (s : Fin t) (r_p : Polynomial k),
      let _ := instField s; let _ := instAlg s
      e_field (Ideal.Quotient.mk Jac (evalCorner s r_p).val) s =
        Polynomial.aeval (αBar_of s) r_p := fun s r_p => by
    let : Field (D s) := instField s
    let : Algebra k (D s) := instAlg s
    let πCornerAlg : CornerSub A (e_lift s) (he_idem s) →ₐ[k] D s :=
      { toFun := fun x => e_field (Ideal.Quotient.mk Jac x.val) s
        map_one' := by
          change e_field (Ideal.Quotient.mk Jac (e_lift s)) s = 1
          rw [he_mk s]; simp [eBar]
        map_mul' := fun x y => by
          change e_field (Ideal.Quotient.mk Jac (x.val * y.val)) s = _
          simp [map_mul]
        map_zero' := by
          change e_field (Ideal.Quotient.mk Jac 0) s = 0
          simp
        map_add' := fun x y => by
          change e_field (Ideal.Quotient.mk Jac (x.val + y.val)) s = _
          simp [map_add]
        commutes' := fun c => by
          change e_field (Ideal.Quotient.mk Jac (c • e_lift s)) s = algebraMap k (D s) c
          rw [Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap, map_mul,
            AlgEquiv.commutes, he_mk s]
          simp [eBar] }
    change πCornerAlg (evalCorner s r_p) = Polynomial.aeval (αBar_of s) r_p
    dsimp only [evalCorner]
    rw [← Polynomial.aeval_algHom_apply πCornerAlg (b_of s) r_p]
    change Polynomial.aeval (e_field (Ideal.Quotient.mk Jac (b_of s).val) s) r_p = _
    rw [(hb_spec s).2.2.1]
  let B : Subalgebra k A := Φ.range
  refine ⟨B, r, ?_, ?_, ?_, hr⟩
  · rintro ⟨_, q₁, rfl⟩ ⟨_, q₂, rfl⟩
    ext
    change Φ q₁ * Φ q₂ = Φ q₂ * Φ q₁
    rw [← map_mul, ← map_mul, mul_comm q₁ q₂]
  · intro a
    have ha_comp : ∀ s : Fin t, ∃ q_s : Polynomial k,
        let _ := instField s; let _ := instAlg s
        Polynomial.aeval (αBar_of s) q_s = e_field (Ideal.Quotient.mk Jac a) s := fun s => by
      let : Field (D s) := instField s
      let : Algebra k (D s) := instAlg s
      let : Module.Finite k (D s) := instFinD s
      have hy : e_field (Ideal.Quotient.mk Jac a) s ∈
          (IntermediateField.adjoin k {αBar_of s}).toSubalgebra := by
        rw [(hb_spec s).1]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (αBar_of s)), Algebra.adjoin_singleton_eq_range_aeval] at hy
      exact hy
    let q : Fin t → Polynomial k := fun s => (ha_comp s).choose
    refine ⟨Φ q, ⟨q, rfl⟩, a - Φ q, ?_, by abel⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    apply e_field.injective
    funext s'
    change e_field (Ideal.Quotient.mk Jac a) s' = e_field (Ideal.Quotient.mk Jac (Φ q)) s'
    dsimp only [Φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_sum, map_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single s']
    · have he := h_eval s' (q s')
      dsimp only at he
      rw [he]
      exact (ha_comp s').choose_spec.symm
    · intro s _ hs
      have hmul : Ideal.Quotient.mk Jac (evalCorner s (q s)).val =
          Ideal.Quotient.mk Jac (e_lift s) * Ideal.Quotient.mk Jac (evalCorner s (q s)).val := by
        rw [← map_mul, (evalCorner s (q s)).left_id]
      rw [hmul, map_mul, he_mk s]
      simp [eBar, hs]
    · intro h; exact absurd (Finset.mem_univ s') h
  · rintro _ ⟨q, rfl⟩ hJac
    have hq_zero : ∀ s : Fin t,
        let _ := instField s; let _ := instAlg s
        Polynomial.aeval (αBar_of s) (q s) = 0 := fun s => by
      have h0q : Ideal.Quotient.mk Jac (Φ q) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hJac
      have h0 : e_field (Ideal.Quotient.mk Jac (Φ q)) s = 0 := by
        rw [h0q, map_zero, Pi.zero_apply]
      dsimp only [Φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h0
      rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single s] at h0
      · have he := h_eval s (q s)
        dsimp only at he ⊢
        rw [← he]
        exact h0
      · intro s' _ hs'
        have hmul : Ideal.Quotient.mk Jac (evalCorner s' (q s')).val =
            Ideal.Quotient.mk Jac (e_lift s') *
              Ideal.Quotient.mk Jac (evalCorner s' (q s')).val := by
          rw [← map_mul, (evalCorner s' (q s')).left_id]
        rw [hmul, map_mul, he_mk s']
        simp [eBar, hs'.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hterm_zero : ∀ s : Fin t, (evalCorner s (q s)).val = 0 := fun s => by
      let : Field (D s) := instField s
      let : Algebra k (D s) := instAlg s
      obtain ⟨g, hg⟩ := minpoly.dvd k (αBar_of s) (hq_zero s)
      have hev : evalCorner s (q s) = 0 := by
        dsimp only [evalCorner]
        rw [hg, map_mul, (hb_spec s).2.1, zero_mul]
      exact congrArg CornerSub.val hev
    dsimp only [Φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact Finset.sum_eq_zero fun s _ => hterm_zero s

end CornerSubSection

/-! ## Section 4: Explicit `UT_3`, `UT_4`, `M_2`, and Exterior `Λ_6` Witnesses (`[Blaser13-E2, E3]`) -/

/-- Upper-triangular `3 × 3` matrix algebra `UT_3(R)` over a commutative ring `R`. -/
abbrev UT3Mat (R : Type*) [CommRing R] :=
  { M : Matrix (Fin 3) (Fin 3) R // ∀ i j : Fin 3, j < i → M i j = 0 }

/-- Upper-triangular `4 × 4` matrix algebra `UT_4(R)` over a commutative ring `R`. -/
abbrev UT4Mat (R : Type*) [CommRing R] :=
  { M : Matrix (Fin 4) (Fin 4) R // ∀ i j : Fin 4, j < i → M i j = 0 }

-- Subring/Ring/Algebra instances for upper-triangular `d × d` matrices `M` with `j < i → M i j = 0`.
private def utSubalgebra (k : Type*) [CommRing k] (d : Nat) :
    Subalgebra k (Matrix (Fin d) (Fin d) k) where
  carrier := { M : Matrix (Fin d) (Fin d) k | ∀ i j : Fin d, j < i → M i j = 0 }
  mul_mem' {A B} hA hB i j hji := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hmi : m < i
    · rw [hA i m hmi, zero_mul]
    · have him : i ≤ m := not_lt.mp hmi
      have hjm : j < m := lt_of_lt_of_le hji him
      rw [hB m j hjm, mul_zero]
  one_mem' i j hji := by
    have hne : i ≠ j := ne_of_gt hji
    exact Matrix.one_apply_ne hne
  add_mem' {A B} hA hB i j hji := by
    simp [hA i j hji, hB i j hji]
  zero_mem' i j _ := rfl
  algebraMap_mem' c i j hji := by
    have hne : i ≠ j := ne_of_gt hji
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hne]

/-- Subalgebra `UT_d(k)` of upper-triangular `d × d` matrices over `k`. -/
def utAlgebra (k : Type*) [CommRing k] (d : Nat) : Subalgebra k (Matrix (Fin d) (Fin d) k) :=
  utSubalgebra k d

/-- In `UT_3(k)`, every element of `commIdeal (utAlgebra k 3)` is strictly upper-triangular, so
`(commIdeal (utAlgebra k 3)) ^ 3 = ⊥` (nilpotency index `≤ 3`, refuting `≥ 3m/2` at `m = 2`). -/
theorem ut3_commIdeal_cube_eq_bot (k : Type*) [CommRing k] :
    (commIdeal (utAlgebra k 3)) ^ 3 = ⊥ := by
  have hstrict : ∀ z ∈ commIdeal (utAlgebra k 3), ∀ i j : Fin 3, j ≤ i → z.1 i j = 0 := by
    intro z hz
    obtain ⟨ts, rfl⟩ := commIdeal_mem_iff_sum_sandwiches.mp hz
    have hterm : ∀ p : utAlgebra k 3 × utAlgebra k 3 × utAlgebra k 3 × utAlgebra k 3,
        ∀ i j : Fin 3, j ≤ i →
          (p.1 * (p.2.1 * p.2.2.1 - p.2.2.1 * p.2.1) * p.2.2.2).1 i j = 0 := by
      rintro ⟨l, a, b, r⟩ i j hji
      have hcomm_diag : ∀ m : Fin 3, (a * b - b * a).1 m m = 0 := fun m => by
        change (a.1 * b.1 - b.1 * a.1) m m = 0
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
        have hdiag : ∀ (X Y : utAlgebra k 3) (m : Fin 3),
            (∑ t : Fin 3, X.1 m t * Y.1 t m) = X.1 m m * Y.1 m m := fun X Y m => by
          refine Finset.sum_eq_single m (fun t _ htm => ?_) (fun hm => absurd (Finset.mem_univ m) hm)
          rcases lt_or_gt_of_ne htm with hlt | hgt
          · rw [X.2 m t hlt, zero_mul]
          · rw [Y.2 t m hgt, mul_zero]
        rw [hdiag a b m, hdiag b a m, mul_comm, sub_self]
      have hcomm_strict : ∀ p q : Fin 3, q ≤ p → (a * b - b * a).1 p q = 0 := fun p q hqp => by
        rcases eq_or_lt_of_le hqp with hpq | hlt
        · rw [hpq]; exact hcomm_diag p
        · exact (a * b - b * a).2 p q hlt
      change ((l.1 * (a * b - b * a).1) * r.1) i j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hjt : j < t
      · rw [r.2 t j hjt, mul_zero]
      · have htj : t ≤ j := not_lt.mp hjt
        have hti : t ≤ i := htj.trans hji
        have hl : (l.1 * (a * b - b * a).1) i t = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hui : u < i
          · rw [l.2 i u hui, zero_mul]
          · have hiu : i ≤ u := not_lt.mp hui
            rw [hcomm_strict u t (hti.trans hiu), mul_zero]
        rw [hl, zero_mul]
    clear hz
    induction ts with
    | nil => intro i j _; simp
    | cons hd tl ih =>
      intro i j hji
      simp only [List.map_cons, List.sum_cons, Subalgebra.coe_add, Matrix.add_apply]
      rw [hterm hd i j hji, ih i j hji, add_zero]
  rw [eq_bot_iff]
  intro x hx
  have hz := left_mul_eq_zero_on_ideal_pow (commIdeal (utAlgebra k 3)) 3 1 (fun xs hxs => ?_) x hx
  · rwa [one_mul] at hz
  have h2 : ∀ i t : Fin 3, t.val ≤ i.val + 1 → (xs 0 * xs 1).1 i t = 0 := by
    intro i t hit
    rw [Subalgebra.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hui : u ≤ i
    · rw [hstrict (xs 0) (hxs 0) i u hui, zero_mul]
    · have hiu : i.val + 1 ≤ u.val := Fin.lt_def.mp (not_le.mp hui)
      have htu : t ≤ u := Fin.le_def.mpr (by omega)
      rw [hstrict (xs 1) (hxs 1) u t htu, mul_zero]
  rw [one_mul]
  apply Subtype.ext
  ext i j
  have hprod : ((List.finRange 3).map xs).prod = (xs 0 * xs 1) * xs 2 := by
    simp [List.finRange_succ, mul_assoc]
  rw [hprod, Subalgebra.coe_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hit : t.val ≤ i.val + 1
  · rw [h2 i t hit, zero_mul]
  · have hjt : j ≤ t := by
      have hj3 : j.val < 3 := j.isLt
      exact Fin.le_def.mpr (by omega)
    rw [hstrict (xs 2) (hxs 2) t j hjt, mul_zero]

-- Upper-triangular elementary matrix unit `E_{i, j}` in `utAlgebra k d` (`i ≤ j`).
private def utBasis {k : Type*} [CommRing k] {d : Nat} (i j : Fin d) (hij : i ≤ j) :
    utAlgebra k d :=
  ⟨fun r c => if r = i ∧ c = j then 1 else 0, fun r c hcr => by
    apply ite_neg'
    rintro ⟨rfl, rfl⟩
    exact not_lt_of_ge hij hcr⟩

private theorem utBasis_mul {k : Type*} [CommRing k] {d : Nat} (i j l : Fin d)
    (hij : i ≤ j) (hjl : j ≤ l) :
    utBasis (k := k) i j hij * utBasis j l hjl = utBasis i l (hij.trans hjl) := by
  apply Subtype.ext
  ext r c
  rw [Subalgebra.coe_mul, Matrix.mul_apply]
  dsimp only [utBasis]
  by_cases hrc : r = i ∧ c = l
  · rw [ite_pos' hrc]
    rcases hrc with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro u _ huj
      simp [huj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_neg' hrc]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hri : r = i ∧ u = j
    · rcases hri with ⟨rfl, rfl⟩
      have hne : ¬ (u = u ∧ c = l) := fun h => hrc ⟨rfl, h.2⟩
      rw [ite_neg' hne, mul_zero]
    · rw [ite_neg' hri, zero_mul]

private theorem utBasis_mul_ne {k : Type*} [CommRing k] {d : Nat} (i j a b : Fin d)
    (hij : i ≤ j) (hab : a ≤ b) (hne : j ≠ a) :
    utBasis (k := k) i j hij * utBasis a b hab = 0 := by
  apply Subtype.ext
  ext r c
  rw [Subalgebra.coe_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  dsimp only [utBasis]
  by_cases hu : u = j
  · subst hu
    have hna : ¬ (u = a ∧ c = b) := fun h => hne h.1
    rw [ite_neg' hna, mul_zero]
  · have hnj : ¬ (r = i ∧ u = j) := fun h => hu h.2
    rw [ite_neg' hnj, zero_mul]

private theorem utBasis_mem_commIdeal {k : Type*} [CommRing k] {d : Nat} (i j : Fin d)
    (hij : i < j) : utBasis (k := k) i j (le_of_lt hij) ∈ commIdeal (utAlgebra k d) := by
  have hcomm : utBasis (k := k) i i le_rfl * utBasis i j (le_of_lt hij) -
      utBasis i j (le_of_lt hij) * utBasis i i le_rfl = utBasis i j (le_of_lt hij) := by
    rw [utBasis_mul i i j le_rfl (le_of_lt hij),
      utBasis_mul_ne i j i i (le_of_lt hij) le_rfl (ne_of_gt hij), sub_zero]
  rw [← hcomm]
  exact sub_mul_mem_commIdeal _ _

private theorem utBasis_ne_zero {k : Type*} [CommRing k] [Nontrivial k] {d : Nat}
    (i j : Fin d) (hij : i ≤ j) : utBasis (k := k) i j hij ≠ 0 := by
  intro h
  have hij_eq := congrFun (congrFun (congrArg Subtype.val h) i) j
  dsimp only [utBasis, ZeroMemClass.coe_zero, Matrix.zero_apply] at hij_eq
  rw [ite_pos' ⟨rfl, rfl⟩] at hij_eq
  exact one_ne_zero hij_eq

/-- In `UT_3(k)` (`[Nontrivial k]`), `(commIdeal (utAlgebra k 3)) ^ 2 ≠ ⊥`, so the exact
nilpotency index is `3` (counterexample to claiming `> 3m/2` holds without `UT_4`-sized gaps). -/
theorem ut3_commIdeal_sq_ne_bot (k : Type*) [CommRing k] [Nontrivial k] :
    (commIdeal (utAlgebra k 3)) ^ 2 ≠ ⊥ := by
  have h01 : utBasis (k := k) (0 : Fin 3) 1 (by decide) ∈ commIdeal (utAlgebra k 3) :=
    utBasis_mem_commIdeal 0 1 (by decide)
  have h12 : utBasis (k := k) (1 : Fin 3) 2 (by decide) ∈ commIdeal (utAlgebra k 3) :=
    utBasis_mem_commIdeal 1 2 (by decide)
  have hpow : (commIdeal (utAlgebra k 3)) ^ 2 =
      commIdeal (utAlgebra k 3) * commIdeal (utAlgebra k 3) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
  have hprod : utBasis (k := k) (0 : Fin 3) 1 (by decide) *
      utBasis (1 : Fin 3) 2 (by decide) ∈ (commIdeal (utAlgebra k 3)) ^ 2 := by
    rw [hpow]
    exact Ideal.mul_mem_mul h01 h12
  rw [utBasis_mul] at hprod
  intro hbot
  rw [hbot] at hprod
  exact utBasis_ne_zero (k := k) (0 : Fin 3) 2 (by decide) hprod

/-- Exact nilpotency index `nilpotencyIndex (commIdeal (utAlgebra k 3)) = 3` (`[Nontrivial k]`). -/
theorem ut3_nilpotencyIndex_eq_three (k : Type*) [CommRing k] [Nontrivial k] :
    nilpotencyIndex (commIdeal (utAlgebra k 3)) = 3 := by
  have : Nontrivial (utAlgebra k 3) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrFun (congrFun (congrArg Subtype.val h) 0) 0)⟩⟩
  have hlt2 : (2 : WithTop Nat) < nilpotencyIndex (commIdeal (utAlgebra k 3)) :=
    (lt_nilpotencyIndex_iff_pow_ne_bot _ 2).mpr (ut3_commIdeal_sq_ne_bot k)
  classical
  have hex : ∃ s : Nat, 1 ≤ s ∧ (commIdeal (utAlgebra k 3)) ^ s = ⊥ :=
    ⟨3, by decide, ut3_commIdeal_cube_eq_bot k⟩
  have hnilp : nilpotencyIndex (commIdeal (utAlgebra k 3)) = (Nat.find hex : WithTop Nat) := by
    unfold nilpotencyIndex
    split_ifs with h
    · rfl
    · exact absurd hex h
  have hle3 : Nat.find hex ≤ 3 := Nat.find_min' hex ⟨by decide, ut3_commIdeal_cube_eq_bot k⟩
  have hgt2 : 2 < Nat.find hex := by
    rw [hnilp] at hlt2
    have hlt2' : (Nat.cast 2 : WithTop Nat) < (Nat.find hex : WithTop Nat) := hlt2
    rw [natCast_withTop_eq_some, natCast_withTop_eq_some, WithTop.coe_lt_coe] at hlt2'
    exact hlt2'
  have hfind : Nat.find hex = 3 := by omega
  rw [hnilp, hfind]
  rfl

/-- In `UT_4(k)` (`[Nontrivial k]`), `E_{0,1} * E_{1,2} * E_{2,3} = E_{0,3} ≠ 0` lies in
`(commIdeal (utAlgebra k 4)) ^ 3`, so `(commIdeal (utAlgebra k 4)) ^ 3 ≠ ⊥` and
`nilpotencyIndex (commIdeal (utAlgebra k 4)) > 3` (`m = 2` witness for `Theorem 5`). -/
theorem ut4_commIdeal_cube_ne_bot (k : Type*) [CommRing k] [Nontrivial k] :
    (commIdeal (utAlgebra k 4)) ^ 3 ≠ ⊥ ∧
      (3 : WithTop Nat) < nilpotencyIndex (commIdeal (utAlgebra k 4)) := by
  have : Nontrivial (utAlgebra k 4) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrFun (congrFun (congrArg Subtype.val h) 0) 0)⟩⟩
  have h01 : utBasis (k := k) (0 : Fin 4) 1 (by decide) ∈ commIdeal (utAlgebra k 4) :=
    utBasis_mem_commIdeal 0 1 (by decide)
  have h12 : utBasis (k := k) (1 : Fin 4) 2 (by decide) ∈ commIdeal (utAlgebra k 4) :=
    utBasis_mem_commIdeal 1 2 (by decide)
  have h23 : utBasis (k := k) (2 : Fin 4) 3 (by decide) ∈ commIdeal (utAlgebra k 4) :=
    utBasis_mem_commIdeal 2 3 (by decide)
  have hpow : (commIdeal (utAlgebra k 4)) ^ 3 =
      (commIdeal (utAlgebra k 4) * commIdeal (utAlgebra k 4)) * commIdeal (utAlgebra k 4) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Submodule.pow_succ,
      show (2 : Nat) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
  have hprod : (utBasis (k := k) (0 : Fin 4) 1 (by decide) *
      utBasis (1 : Fin 4) 2 (by decide)) * utBasis (2 : Fin 4) 3 (by decide) ∈
      (commIdeal (utAlgebra k 4)) ^ 3 := by
    rw [hpow]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h01 h12) h23
  rw [utBasis_mul, utBasis_mul] at hprod
  have hne : (commIdeal (utAlgebra k 4)) ^ 3 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hprod
    exact utBasis_ne_zero (k := k) (0 : Fin 4) 3 (by decide) hprod
  exact ⟨hne, (lt_nilpotencyIndex_iff_pow_ne_bot _ 3).mpr hne⟩

/-- In `M_2(k)` (`[Nontrivial k]`), the commutator ideal is `⊤` (so `nilpotencyIndex = ⊤`). -/
theorem mat2_commIdeal_eq_top (k : Type*) [CommRing k] [Nontrivial k] :
    commIdeal (Matrix (Fin 2) (Fin 2) k) = ⊤ ∧
      nilpotencyIndex (commIdeal (Matrix (Fin 2) (Fin 2) k)) = ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) k := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) k := !![0, 0; 1, 0]
  have hC : A * B - B * A ∈ commIdeal (Matrix (Fin 2) (Fin 2) k) := sub_mul_mem_commIdeal A B
  have hsq : (A * B - B * A) * (A * B - B * A) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) k) ∈ commIdeal (Matrix (Fin 2) (Fin 2) k) := by
    rw [← hsq]
    exact (commIdeal (Matrix (Fin 2) (Fin 2) k)).mul_mem_left _ hC
  have htop : commIdeal (Matrix (Fin 2) (Fin 2) k) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr h1
  refine ⟨htop, ?_⟩
  classical
  unfold nilpotencyIndex
  split_ifs with hex
  · exfalso
    rcases hex with ⟨s, _, hs⟩
    have h1pow : (1 : Matrix (Fin 2) (Fin 2) k) ∈ (commIdeal (Matrix (Fin 2) (Fin 2) k)) ^ s := by
      simpa using Ideal.pow_mem_pow h1 s
    rw [hs] at h1pow
    exact one_ne_zero (congrFun (congrFun h1pow 0) 0)
  · rfl

/-- Exterior algebra `Λ_n(k) := CliffordAlgebra (0 : QuadraticForm k (Fin n → k))`. -/
abbrev ExteriorAlg (n : Nat) (k : Type*) [Field k] :=
  CliffordAlgebra (0 : QuadraticForm k (Fin n → k))

/-- `i`-th canonical Grassmann generator `e_i` of `ExteriorAlg n k`. -/
noncomputable def exteriorGen {n : Nat} {k : Type*} [Field k] (i : Fin n) : ExteriorAlg n k :=
  CliffordAlgebra.ι 0 (Pi.single i 1)

/-- Every Grassmann generator satisfies `e_i ^ 2 = 0`. -/
theorem exteriorGen_sq_zero {n : Nat} {k : Type*} [Field k] (i : Fin n) :
    exteriorGen (n := n) (k := k) i ^ 2 = 0 := by
  rw [sq, exteriorGen, CliffordAlgebra.ι_sq_scalar]
  simp

/-- Grassmann generators anticommute: `e_i * e_j = -(e_j * e_i)`. -/
theorem exteriorGen_anticomm {n : Nat} {k : Type*} [Field k] (i j : Fin n) :
    exteriorGen (n := n) (k := k) i * exteriorGen j =
      -(exteriorGen j * exteriorGen i) := by
  have hsq : CliffordAlgebra.ι (0 : QuadraticForm k (Fin n → k))
      (Pi.single i 1 + Pi.single j 1) *
      CliffordAlgebra.ι 0 (Pi.single i 1 + Pi.single j 1) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp
  rw [map_add, add_mul, mul_add, mul_add] at hsq
  change (exteriorGen i * exteriorGen i + exteriorGen i * exteriorGen j) +
    (exteriorGen j * exteriorGen i + exteriorGen j * exteriorGen j) = 0 at hsq
  have hi := exteriorGen_sq_zero (n := n) (k := k) i
  have hj := exteriorGen_sq_zero (n := n) (k := k) j
  rw [sq] at hi hj
  rw [hi, hj, zero_add, add_zero] at hsq
  exact eq_neg_of_add_eq_zero_left hsq

/-- Quadratic commutator generator `[e_i, e_j] = e_i * e_j - e_j * e_i ∈ Λ_n(k)`. -/
noncomputable def exteriorComm2 {n : Nat} {k : Type*} [Field k] (i j : Fin n) :
    ExteriorAlg n k :=
  exteriorGen i * exteriorGen j - exteriorGen j * exteriorGen i

/-- Every simple commutator `[e_i, e_j]` lies in `commIdeal (ExteriorAlg n k)` and satisfies
`[e_i, e_j] ^ 2 = 0`. -/
theorem exteriorComm2_mem_and_sq_zero {n : Nat} {k : Type*} [Field k] (i j : Fin n) :
    exteriorComm2 (n := n) (k := k) i j ∈ commIdeal (ExteriorAlg n k) ∧
      exteriorComm2 (n := n) (k := k) i j ^ 2 = 0 := by
  refine ⟨sub_mul_mem_commIdeal _ _, ?_⟩
  have h2 : exteriorComm2 (n := n) (k := k) i j =
      2 * (exteriorGen i * exteriorGen j) := by
    dsimp only [exteriorComm2]
    rw [exteriorGen_anticomm j i, sub_neg_eq_add, two_mul]
  have hzero : (exteriorGen (n := n) (k := k) i * exteriorGen j) *
      (exteriorGen i * exteriorGen j) = 0 := by
    calc (exteriorGen (n := n) (k := k) i * exteriorGen j) *
          (exteriorGen i * exteriorGen j)
        = exteriorGen i * (exteriorGen j * exteriorGen i) * exteriorGen j := by
          simp only [mul_assoc]
      _ = exteriorGen i * (-(exteriorGen i * exteriorGen j)) * exteriorGen j := by
          rw [exteriorGen_anticomm j i]
      _ = -((exteriorGen i * exteriorGen i) * exteriorGen j * exteriorGen j) := by
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = 0 := by
          have hsq : exteriorGen (n := n) (k := k) i * exteriorGen i = 0 := by
            simpa [sq] using exteriorGen_sq_zero (n := n) (k := k) i
          rw [hsq, zero_mul, zero_mul, neg_zero]
  rw [h2, sq, two_mul, add_mul, mul_add, hzero, add_zero, add_zero]

-- Explicit Koszul/wedge sign helper for `ExteriorAlg 6 ℚ`.
private def wedgeSign (i : Fin 6) (S : Finset (Fin 6)) : ℚ :=
  if (S.filter (· < i)).card % 2 = 0 then 1 else -1

-- Explicit interior-product linear operator representing `e_i` on `Finset (Fin 6) → ℚ`.
private def wedgeEnd (i : Fin 6) : Module.End ℚ (Finset (Fin 6) → ℚ) where
  toFun f S := if i ∈ S then wedgeSign i S * f (S.erase i) else 0
  map_add' f g := funext fun S => by
    dsimp only [Pi.add_apply]
    split_ifs with h
    · ring
    · simp
  map_smul' c f := funext fun S => by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · ring
    · simp

private theorem wedgeEnd_sq_zero (i : Fin 6) : wedgeEnd i * wedgeEnd i = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  change wedgeEnd i (wedgeEnd i f) S = 0
  dsimp only [wedgeEnd, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i ∈ S
  · have hni : i ∉ S.erase i := Finset.notMem_erase i S
    simp [hi, hni]
  · simp [hi]

private theorem wedgeEnd_anticomm (i j : Fin 6) (hne : i ≠ j) :
    wedgeEnd i * wedgeEnd j + wedgeEnd j * wedgeEnd i = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  change wedgeEnd i (wedgeEnd j f) S + wedgeEnd j (wedgeEnd i f) S = 0
  dsimp only [wedgeEnd, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have hij_in : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
      have hji_in : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
      rw [ite_pos' hi, ite_pos' hji_in,
        ite_pos' hj, ite_pos' hij_in, Finset.erase_right_comm]
      have hsgn : wedgeSign i S * wedgeSign j (S.erase i) +
          wedgeSign j S * wedgeSign i (S.erase j) = 0 := by
        dsimp only [wedgeSign]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hfi : (S.erase j).filter (· < i) = S.filter (· < i) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hx⟩, hxi⟩; exact ⟨hx, hxi⟩
            · rintro ⟨hx, hxi⟩; refine ⟨⟨fun h => ?_, hx⟩, hxi⟩
              subst h; exact absurd (hlt.trans hxi) (lt_irrefl _)
          have hfj : (S.erase i).filter (· < j) = (S.filter (· < j)).erase i := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            tauto
          have him : i ∈ S.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hlt⟩
          have hcard : ((S.filter (· < j)).erase i).card + 1 = (S.filter (· < j)).card :=
            Finset.card_erase_add_one him
          rw [hfi, hfj]
          by_cases h1 : (S.filter (· < i)).card % 2 = 0 <;>
            by_cases h2 : ((S.filter (· < j)).erase i).card % 2 = 0
          · have h2' : (S.filter (· < j)).card % 2 ≠ 0 := by omega
            simp [h1, h2, h2']
          · have h2' : (S.filter (· < j)).card % 2 = 0 := by omega
            simp [h1, h2, h2']
          · have h2' : (S.filter (· < j)).card % 2 ≠ 0 := by omega
            simp [h1, h2, h2']
          · have h2' : (S.filter (· < j)).card % 2 = 0 := by omega
            simp [h1, h2, h2']
        · have hfj : (S.erase i).filter (· < j) = S.filter (· < j) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hx⟩, hxj⟩; exact ⟨hx, hxj⟩
            · rintro ⟨hx, hxj⟩; refine ⟨⟨fun h => ?_, hx⟩, hxj⟩
              subst h; exact absurd (hgt.trans hxj) (lt_irrefl _)
          have hfi : (S.erase j).filter (· < i) = (S.filter (· < i)).erase j := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            tauto
          have hjm : j ∈ S.filter (· < i) := Finset.mem_filter.mpr ⟨hj, hgt⟩
          have hcard : ((S.filter (· < i)).erase j).card + 1 = (S.filter (· < i)).card :=
            Finset.card_erase_add_one hjm
          rw [hfj, hfi]
          by_cases h1 : ((S.filter (· < i)).erase j).card % 2 = 0 <;>
            by_cases h2 : (S.filter (· < j)).card % 2 = 0
          · have h1' : (S.filter (· < i)).card % 2 ≠ 0 := by omega
            simp [h1, h1', h2]
          · have h1' : (S.filter (· < i)).card % 2 ≠ 0 := by omega
            simp [h1, h1', h2]
          · have h1' : (S.filter (· < i)).card % 2 = 0 := by omega
            simp [h1, h1', h2]
          · have h1' : (S.filter (· < i)).card % 2 = 0 := by omega
            simp [h1, h1', h2]
      calc wedgeSign i S * (wedgeSign j (S.erase i) * f ((S.erase j).erase i)) +
            wedgeSign j S * (wedgeSign i (S.erase j) * f ((S.erase j).erase i))
          = (wedgeSign i S * wedgeSign j (S.erase i) +
              wedgeSign j S * wedgeSign i (S.erase j)) * f ((S.erase j).erase i) := by ring
        _ = 0 := by rw [hsgn, zero_mul]
    · have hj_er : j ∉ S.erase i := fun h => hj (Finset.mem_erase.mp h).2
      simp [hj, hj_er]
  · have hi_er : i ∉ S.erase j := fun h => hi (Finset.mem_erase.mp h).2
    simp [hi, hi_er]

/-- **Exterior Algebra `Λ_6(ℚ)` Commutator-Pair Witness (`[Blaser13-E3]`):**
In the exterior algebra `ExteriorAlg 6 ℚ`, simple commutators `w₀ = [e₀, e₁]`, `w₁ = [e₂, e₃]`,
`w₂ = [e₄, e₅]` each satisfy `w_k^2 = 0`, yet `w₀ * w₁ * w₂ ≠ 0`, proving
`(commIdeal (ExteriorAlg 6 ℚ)) ^ 3 ≠ ⊥` (`3 < nilpotencyIndex (commIdeal (ExteriorAlg 6 ℚ))`). -/
theorem exterior6_commIdeal_witness :
    Nontrivial (ExteriorAlg 6 ℚ) ∧
    (exteriorComm2 (n := 6) (k := ℚ) 0 1 ^ 2 = 0 ∧
      exteriorComm2 (n := 6) (k := ℚ) 2 3 ^ 2 = 0 ∧
      exteriorComm2 (n := 6) (k := ℚ) 4 5 ^ 2 = 0) ∧
    exteriorComm2 (n := 6) (k := ℚ) 0 1 *
      exteriorComm2 (n := 6) (k := ℚ) 2 3 *
      exteriorComm2 (n := 6) (k := ℚ) 4 5 ≠ 0 ∧
    (commIdeal (ExteriorAlg 6 ℚ)) ^ 3 ≠ ⊥ ∧
    (3 : WithTop Nat) < nilpotencyIndex (commIdeal (ExteriorAlg 6 ℚ)) := by
  let L : (Fin 6 → ℚ) →ₗ[ℚ] Module.End ℚ (Finset (Fin 6) → ℚ) :=
    { toFun := fun v => ∑ i : Fin 6, v i • wedgeEnd i
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_assoc, Finset.smul_sum] }
  have hLv : ∀ v : Fin 6 → ℚ, L v * L v = 0 := fun v => by
    have h2 : (2 : ℚ) • (L v * L v) = 0 := by
      have hexp : L v * L v =
          ∑ i : Fin 6, ∑ j : Fin 6, (v i * v j) • (wedgeEnd i * wedgeEnd j) := by
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_smul_comm]
      have hexp' : L v * L v =
          ∑ i : Fin 6, ∑ j : Fin 6, (v i * v j) • (wedgeEnd j * wedgeEnd i) := by
        rw [hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (v i) (v j)]
      rw [two_smul]
      conv_lhs => arg 1; rw [hexp]
      conv_lhs => arg 2; rw [hexp']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← smul_add]
      by_cases hij : i = j
      · subst hij; rw [wedgeEnd_sq_zero, add_zero, smul_zero]
      · rw [wedgeEnd_anticomm i j hij, smul_zero]
    exact (smul_eq_zero.mp h2).resolve_left (by decide)
  let φ : ExteriorAlg 6 ℚ →ₐ[ℚ] Module.End ℚ (Finset (Fin 6) → ℚ) :=
    CliffordAlgebra.lift 0 ⟨L, fun v => by simp [hLv v]⟩
  have hφ_gen : ∀ i : Fin 6, φ (exteriorGen i) = wedgeEnd i := fun i => by
    dsimp only [φ, exteriorGen]
    rw [CliffordAlgebra.lift_ι_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, L]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hprod_ne : exteriorComm2 (n := 6) (k := ℚ) 0 1 *
      exteriorComm2 (n := 6) (k := ℚ) 2 3 *
      exteriorComm2 (n := 6) (k := ℚ) 4 5 ≠ 0 := by
    have heq : exteriorComm2 (n := 6) (k := ℚ) 0 1 *
        exteriorComm2 (n := 6) (k := ℚ) 2 3 *
        exteriorComm2 (n := 6) (k := ℚ) 4 5 =
        (8 : ℚ) • (exteriorGen 0 * exteriorGen 1 * exteriorGen 2 *
          exteriorGen 3 * exteriorGen 4 * exteriorGen 5) := by
      have h2 : ∀ i j : Fin 6, exteriorComm2 (n := 6) (k := ℚ) i j =
          (2 : ℚ) • (exteriorGen i * exteriorGen j) := fun i j => by
        dsimp only [exteriorComm2]
        rw [exteriorGen_anticomm j i, sub_neg_eq_add, ← two_mul]
        change (2 : ExteriorAlg 6 ℚ) * (exteriorGen i * exteriorGen j) =
          (2 : ℚ) • (exteriorGen i * exteriorGen j)
        rw [Algebra.smul_def, map_ofNat]
      rw [h2 0 1, h2 2 3, h2 4 5, smul_mul_smul_comm, smul_mul_smul_comm]
      norm_num [mul_assoc]
    intro h0
    have hval := congrFun (congrArg (fun T : Module.End ℚ (Finset (Fin 6) → ℚ) =>
      T (fun S => if S = ∅ then 1 else 0)) (congrArg φ h0)) Finset.univ
    rw [map_zero, LinearMap.zero_apply] at hval
    have hw_step : ∀ (i : Fin 6) (S : Finset (Fin 6)) (f : Finset (Fin 6) → ℚ),
        (∀ j ∈ S, i ≤ j) → i ∈ S →
        wedgeEnd i f S = f (S.erase i) := fun i S f hmin hi => by
      have hf0 : S.filter (· < i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj
        exact not_lt_of_ge (hmin j hj)
      change (if i ∈ S then wedgeSign i S * f (S.erase i) else 0) = f (S.erase i)
      rw [ite_pos' hi]
      simp [wedgeSign, hf0]
    have hstep0 : φ (exteriorGen 0 * exteriorGen 1 * exteriorGen 2 *
        exteriorGen 3 * exteriorGen 4 * exteriorGen 5) (fun S => if S = ∅ then 1 else 0)
        Finset.univ = 1 := by
      simp only [map_mul, hφ_gen]
      change (wedgeEnd 0 (wedgeEnd 1 (wedgeEnd 2 (wedgeEnd 3 (wedgeEnd 4 (wedgeEnd 5
        (fun S => if S = ∅ then 1 else 0))))))) Finset.univ = 1
      rw [hw_step 0 _ _ (fun j _ => Fin.zero_le j) (Finset.mem_univ 0)]
      rw [hw_step 1 _ _ (fun j hj => by
          simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, and_true] at hj
          exact Fin.le_def.mpr (by have := j.isLt; omega)) (by simp)]
      rw [hw_step 2 _ _ (fun j hj => by
          simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, and_true] at hj
          exact Fin.le_def.mpr (by have := j.isLt; omega)) (by simp)]
      rw [hw_step 3 _ _ (fun j hj => by
          simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, and_true] at hj
          exact Fin.le_def.mpr (by have := j.isLt; omega)) (by simp)]
      rw [hw_step 4 _ _ (fun j hj => by
          simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, and_true] at hj
          exact Fin.le_def.mpr (by have := j.isLt; omega)) (by simp)]
      rw [hw_step 5 _ _ (fun j hj => by
          simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, and_true] at hj
          exact Fin.le_def.mpr (by have := j.isLt; omega)) (by simp)]
      have hempty : ((((((Finset.univ : Finset (Fin 6)).erase 0).erase 1).erase 2).erase 3).erase 4).erase 5 =
          ∅ := by decide
      rw [hempty]
      simp
    rw [heq, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hstep0, mul_one] at hval
    exact absurd hval (by decide)
  have hnt : Nontrivial (ExteriorAlg 6 ℚ) :=
    ⟨⟨_, 0, hprod_ne⟩⟩
  have hmem3 : exteriorComm2 (n := 6) (k := ℚ) 0 1 *
      exteriorComm2 (n := 6) (k := ℚ) 2 3 *
      exteriorComm2 (n := 6) (k := ℚ) 4 5 ∈ (commIdeal (ExteriorAlg 6 ℚ)) ^ 3 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Submodule.pow_succ,
      show (2 : Nat) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
    exact Ideal.mul_mem_mul
      (Ideal.mul_mem_mul
        (exteriorComm2_mem_and_sq_zero 0 1).1 (exteriorComm2_mem_and_sq_zero 2 3).1)
      (exteriorComm2_mem_and_sq_zero 4 5).1
  have hpow3 : (commIdeal (ExteriorAlg 6 ℚ)) ^ 3 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmem3
    exact hprod_ne hmem3
  exact ⟨hnt, ⟨(exteriorComm2_mem_and_sq_zero 0 1).2, (exteriorComm2_mem_and_sq_zero 2 3).2,
      (exteriorComm2_mem_and_sq_zero 4 5).2⟩, hprod_ne, hpow3,
    (lt_nilpotencyIndex_iff_pow_ne_bot _ 3).mpr hpow3⟩

end PNP.Blaser13NoncommAlgebraWedderburnCore
