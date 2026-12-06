/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Pi

/-!
# Multivariate Newton Polytopes, Ostrowski's Identity, & `BSV '20` Factor Sparsity

This module formalizes the convex-geometric core of Bhargava, Saraf, and Volkovich
(*"Deterministic Factorization of Sparse Polynomials with Bounded Individual Degree"*,
*J. ACM* 67(2):10:1–28, 2020, `doi:10.1145/3365667`; conf. *FOCS '18*,
`doi:10.1109/FOCS.2018.00053`):

1. **Multivariate Newton Polytopes & Ostrowski's Minkowski-Sum Identity (`Section 1`):**
   - Defines `newtonPolytope f : Set (Fin n → Real)` as the convex hull of the real-embedded
     exponent support `expToReal '' f.support`.
   - Proves **Ostrowski's theorem** (`ostrowski_newtonPolytope_mul`): over any integral domain
     `[CommRing R] [IsDomain R]`, `newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g`,
     using supporting-hyperplane separation (`geometric_hahn_banach_closed_point`) and
     base-`B` lexicographic tie-breaking on the finite supports.

2. **`ℓ_∞` Approximate Carathéodory via Finite Maurey–Hoeffding (`Section 2`):**
   - Proves Hoeffding's finite moment-generating bound on `[0, d]` via `Real.cosh_le_exp_half_sq`
     and applies a finite product union bound over `Fin k → S` (`k = O(d^2 log n)`) to show that
     every lattice point `m₀` inside `convexHull Real (expToReal '' S)` (`S ⊆ {0..d}^n`) lies
     within `ℓ_∞` distance `< 1/2` of the average of a `k`-tuple from `S`.

3. **`BSV '20` Factor-Sparsity Bound `s^{O(d^2 log n)}` (`Section 3`):**
   - Combines Ostrowski's Minkowski-sum identity with `ℓ_∞` Approximate Carathéodory to prove
     `bsv_factor_sparsity_bound`: any factor `g ∣ f` of a nonzero `s`-sparse `n`-variate
     polynomial `f` of individual degree `≤ d` has individual degree `≤ d` and sparsity at most
     `s ^ (8 * (max 1 d)^2 * (Nat.log 2 (2 * n + 1) + 2))`.

4. **Unbounded-Degree Necessity Counterexample (`Section 4`):**
   - Proves via `decide` (and lifts to `MvPolynomial (Fin 1) Rat`) that `x^64 - 1` has
     sparsity `2`, while its factor `(x^64 - 1) / (x - 1) = ∑_{i=0}^{63} x^i` has sparsity `64`,
     confirming that bounded individual degree `d` is strictly required for `BSV '20`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSVNewtonPolytopeFactorSparsityCore

open scoped BigOperators Pointwise

/-! ## Section 1: Multivariate Newton Polytopes & Ostrowski's Identity -/

section OstrowskiNewtonPolytope

/-- Embed an integer exponent vector `m : Fin n →₀ Nat` into `Fin n → Real`. -/
def expToReal {n : Nat} (m : Fin n →₀ Nat) : Fin n → Real :=
  fun i => (m i : Real)

/-- `expToReal` maps zero to zero. -/
@[simp] theorem expToReal_zero {n : Nat} : expToReal (0 : Fin n →₀ Nat) = 0 := by
  ext i; simp [expToReal]

/-- `expToReal` is additive. -/
@[simp] theorem expToReal_add {n : Nat} (a b : Fin n →₀ Nat) :
    expToReal (a + b) = expToReal a + expToReal b := by
  ext i; simp [expToReal, Nat.cast_add]

/-- `expToReal` is injective. -/
theorem expToReal_injective {n : Nat} : Function.Injective (expToReal (n := n)) := by
  intro a b hab
  ext i
  exact Nat.cast_injective (congrFun hab i)

/-- The **Newton polytope** of `f : MvPolynomial (Fin n) R` in `Real^n`, defined as the convex
hull of the exponent vectors in `f.support`. -/
def newtonPolytope {R : Type} [CommSemiring R] {n : Nat}
    (f : MvPolynomial (Fin n) R) : Set (Fin n → Real) :=
  convexHull Real (expToReal '' (f.support : Set (Fin n →₀ Nat)))

/-- The Newton polytope of the zero polynomial is empty. -/
@[simp] theorem newtonPolytope_zero {R : Type} [CommSemiring R] {n : Nat} :
    newtonPolytope (0 : MvPolynomial (Fin n) R) = ∅ := by
  simp [newtonPolytope]

/-- The Newton polytope of a nonzero constant polynomial is `{0}`. -/
theorem newtonPolytope_C {R : Type} [CommSemiring R] {n : Nat} {c : R} (hc : c ≠ 0) :
    newtonPolytope (MvPolynomial.C c : MvPolynomial (Fin n) R) = {0} := by
  classical
  have hsup : (MvPolynomial.C c : MvPolynomial (Fin n) R).support = {0} := by
    rw [← MvPolynomial.monomial_zero', MvPolynomial.support_monomial]
    simp [hc]
  simp [newtonPolytope, hsup]

/-- Every exponent vector in `f.support` embeds into `newtonPolytope f`. -/
theorem expToReal_mem_newtonPolytope {R : Type} [CommSemiring R] {n : Nat}
    {f : MvPolynomial (Fin n) R} {m : Fin n →₀ Nat} (hm : m ∈ f.support) :
    expToReal m ∈ newtonPolytope f :=
  subset_convexHull Real _ ⟨m, hm, rfl⟩

/-- `newtonPolytope f` is always convex. -/
theorem newtonPolytope_convex {R : Type} [CommSemiring R] {n : Nat}
    (f : MvPolynomial (Fin n) R) : Convex Real (newtonPolytope f) :=
  convex_convexHull Real _

/-- Forward inclusion of Ostrowski's identity: `NP(f * g) ⊆ NP(f) + NP(g)` over any commutative
semiring `R`. -/
theorem newtonPolytope_mul_subset {R : Type} [CommSemiring R] {n : Nat}
    (f g : MvPolynomial (Fin n) R) :
    newtonPolytope (f * g) ⊆ newtonPolytope f + newtonPolytope g := by
  unfold newtonPolytope
  rw [← convexHull_add]
  refine convexHull_mono ?_
  rintro x ⟨m, hm, rfl⟩
  have hm_add := MvPolynomial.support_mul f g hm
  rcases Finset.mem_add.mp hm_add with ⟨a, ha, b, hb, rfl⟩
  rw [expToReal_add]
  exact Set.add_mem_add (Set.mem_image_of_mem expToReal ha) (Set.mem_image_of_mem expToReal hb)

private def lexWeight {n : Nat} (B : Nat) (m : Fin n →₀ Nat) : Nat :=
  ∑ i : Fin n, m i * B ^ (i : Nat)

private theorem lexWeight_add {n : Nat} (B : Nat) (a b : Fin n →₀ Nat) :
    lexWeight B (a + b) = lexWeight B a + lexWeight B b := by
  simp only [lexWeight, Finsupp.coe_add, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]

private theorem lexWeight_sum_lt {n : Nat} {B : Nat} (hB : 1 ≤ B) (x : Fin n →₀ Nat)
    (hx : ∀ i : Fin n, x i < B) :
    ∀ k : Nat, k ≤ n → (∑ i : Fin n, if (i : Nat) < k then x i * B ^ (i : Nat) else 0) < B ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := lexWeight_sum_lt hB x hx k (Nat.le_of_succ_le hk)
    let ik : Fin n := ⟨k, hk⟩
    have hsplit :
        (∑ i : Fin n, if (i : Nat) < k + 1 then x i * B ^ (i : Nat) else 0) =
          (∑ i : Fin n, if (i : Nat) < k then x i * B ^ (i : Nat) else 0) +
            x ik * B ^ k := by
      have hterm : ∀ i : Fin n,
          (if (i : Nat) < k + 1 then x i * B ^ (i : Nat) else 0) =
            (if (i : Nat) < k then x i * B ^ (i : Nat) else 0) +
              (if i = ik then x ik * B ^ k else 0) := by
        intro i
        by_cases hi : i = ik
        · subst hi; simp [ik]
        · have hne : (i : Nat) ≠ k := fun h => hi (Fin.ext h)
          split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
      simp
    rw [hsplit]
    have hxk : x ik + 1 ≤ B := hx ik
    calc
      (∑ i : Fin n, if (i : Nat) < k then x i * B ^ (i : Nat) else 0) + x ik * B ^ k
          < B ^ k + x ik * B ^ k := Nat.add_lt_add_right ih _
      _ = (x ik + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ hxk
      _ = B ^ (k + 1) := by rw [pow_succ']

private theorem lexWeight_injOn_lt {n : Nat} {B : Nat} (hB : 1 ≤ B)
    {x y : Fin n →₀ Nat} (hx : ∀ i : Fin n, x i < B) (hy : ∀ i : Fin n, y i < B)
    (heq : lexWeight B x = lexWeight B y) : x = y := by
  by_contra hne
  let diffs : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  have hne_diffs : diffs.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    by_contra hi
    have hmem : i ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  let k₀ : Fin n := diffs.max' hne_diffs
  have hk₀_mem : k₀ ∈ diffs := Finset.max'_mem diffs hne_diffs
  have hk₀_ne : x k₀ ≠ y k₀ := (Finset.mem_filter.mp hk₀_mem).2
  have hgt_eq : ∀ j : Fin n, k₀ < j → x j = y j := by
    intro j hj
    by_contra hjd
    have hjm : j ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjd⟩
    have hle := Finset.le_max' diffs j hjm
    exact absurd (lt_of_lt_of_le hj hle) (lt_irrefl _)
  have htail_eq :
      (∑ j : Fin n, if k₀ < j then x j * B ^ (j : Nat) else 0) =
        (∑ j : Fin n, if k₀ < j then y j * B ^ (j : Nat) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hgt_eq j hj]
    · rfl
  have hsplit_sum : ∀ z : Fin n →₀ Nat,
      lexWeight B z =
        (∑ j : Fin n, if (j : Nat) < k₀.val then z j * B ^ (j : Nat) else 0) +
          z k₀ * B ^ k₀.val +
          (∑ j : Fin n, if k₀ < j then z j * B ^ (j : Nat) else 0) := by
    intro z
    unfold lexWeight
    have hterm : ∀ j : Fin n,
        z j * B ^ (j : Nat) =
          (if (j : Nat) < k₀.val then z j * B ^ (j : Nat) else 0) +
            (if j = k₀ then z k₀ * B ^ k₀.val else 0) +
            (if k₀ < j then z j * B ^ (j : Nat) else 0) := by
      intro j
      by_cases hlt : (j : Nat) < k₀.val
      · have hnot : ¬ (k₀ < j) := fun h => absurd (lt_trans hlt h) (lt_irrefl _)
        have hne' : j ≠ k₀ := fun h => by subst h; exact lt_irrefl _ hlt
        simp [hlt, hnot, hne']
      · by_cases heqj : j = k₀
        · subst heqj; simp
        · have hgt : k₀ < j := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heqj)
          simp [hlt, hgt, heqj]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  have hpre_eq :
      (∑ j : Fin n, if (j : Nat) < k₀.val then x j * B ^ (j : Nat) else 0) + x k₀ * B ^ k₀.val =
        (∑ j : Fin n, if (j : Nat) < k₀.val then y j * B ^ (j : Nat) else 0) + y k₀ * B ^ k₀.val := by
    have he1 := hsplit_sum x
    have he2 := hsplit_sum y
    rw [heq, he2, htail_eq] at he1
    omega
  have hrx := lexWeight_sum_lt hB x hx k₀.val (Nat.le_of_lt k₀.isLt)
  have hry := lexWeight_sum_lt hB y hy k₀.val (Nat.le_of_lt k₀.isLt)
  rcases lt_trichotomy (x k₀) (y k₀) with hxy | hxy | hxy
  · have hbound :
        (∑ j : Fin n, if (j : Nat) < k₀.val then x j * B ^ (j : Nat) else 0) + x k₀ * B ^ k₀.val <
          (∑ j : Fin n, if (j : Nat) < k₀.val then y j * B ^ (j : Nat) else 0) + y k₀ * B ^ k₀.val := by
      have hstep : (x k₀ + 1) * B ^ k₀.val ≤ y k₀ * B ^ k₀.val :=
        Nat.mul_le_mul_right _ hxy
      calc
        (∑ j : Fin n, if (j : Nat) < k₀.val then x j * B ^ (j : Nat) else 0) + x k₀ * B ^ k₀.val
            < B ^ k₀.val + x k₀ * B ^ k₀.val := Nat.add_lt_add_right hrx _
        _ = (x k₀ + 1) * B ^ k₀.val := by ring
        _ ≤ y k₀ * B ^ k₀.val := hstep
        _ ≤ (∑ j : Fin n, if (j : Nat) < k₀.val then y j * B ^ (j : Nat) else 0) + y k₀ * B ^ k₀.val :=
            Nat.le_add_left _ _
    exact absurd hpre_eq (ne_of_lt hbound)
  · exact hk₀_ne hxy
  · have hbound :
        (∑ j : Fin n, if (j : Nat) < k₀.val then y j * B ^ (j : Nat) else 0) + y k₀ * B ^ k₀.val <
          (∑ j : Fin n, if (j : Nat) < k₀.val then x j * B ^ (j : Nat) else 0) + x k₀ * B ^ k₀.val := by
      have hstep : (y k₀ + 1) * B ^ k₀.val ≤ x k₀ * B ^ k₀.val :=
        Nat.mul_le_mul_right _ hxy
      calc
        (∑ j : Fin n, if (j : Nat) < k₀.val then y j * B ^ (j : Nat) else 0) + y k₀ * B ^ k₀.val
            < B ^ k₀.val + y k₀ * B ^ k₀.val := Nat.add_lt_add_right hry _
        _ = (y k₀ + 1) * B ^ k₀.val := by ring
        _ ≤ x k₀ * B ^ k₀.val := hstep
        _ ≤ (∑ j : Fin n, if (j : Nat) < k₀.val then x j * B ^ (j : Nat) else 0) + x k₀ * B ^ k₀.val :=
            Nat.le_add_left _ _
    exact absurd hpre_eq (ne_of_gt hbound)

private theorem functional_le_on_newtonPolytope {R : Type} [CommSemiring R] {n : Nat}
    (w : StrongDual Real (Fin n → Real)) (f : MvPolynomial (Fin n) R) (M : Real)
    (hM : ∀ m ∈ f.support, w (expToReal m) ≤ M) :
    ∀ x ∈ newtonPolytope f, w x ≤ M := by
  have hconv : Convex Real { x : Fin n → Real | w x ≤ M } := by
    intro x hx y hy a b ha hb hab
    change w x ≤ M at hx
    change w y ≤ M at hy
    change w (a • x + b • y) ≤ M
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * w x + b * w y
        ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  have hsub : expToReal '' (f.support : Set (Fin n →₀ Nat)) ⊆ { x : Fin n → Real | w x ≤ M } := by
    rintro _ ⟨m, hm, rfl⟩
    exact hM m hm
  exact convexHull_min hsub hconv

private theorem coeff_mul_eq_single_of_uniq {R : Type} [CommRing R] {n : Nat}
    (f g : MvPolynomial (Fin n) R) (m₁ m₂ : Fin n →₀ Nat)
    (huniq : ∀ a ∈ f.support, ∀ b ∈ g.support, a + b = m₁ + m₂ → a = m₁ ∧ b = m₂) :
    (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ := by
  classical
  rw [MvPolynomial.coeff_mul]
  have hterm : ∀ ab ∈ Finset.antidiagonal (m₁ + m₂),
      f.coeff ab.1 * g.coeff ab.2 =
        if ab = (m₁, m₂) then f.coeff m₁ * g.coeff m₂ else 0 := by
    intro ab hab
    by_cases heq : ab = (m₁, m₂)
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      by_cases ha : ab.1 ∈ f.support
      · by_cases hb : ab.2 ∈ g.support
        · exfalso
          apply heq
          obtain ⟨h1, h2⟩ := huniq ab.1 ha ab.2 hb (Finset.mem_antidiagonal.mp hab)
          exact Prod.ext h1 h2
        · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.mem_antidiagonal]

/-- **Ostrowski's Minkowski-Sum Theorem (`ostrowski_newtonPolytope_mul`):**
Over any integral domain `R`, the Newton polytope of a product `f * g` equals the Minkowski sum
of the Newton polytopes of `f` and `g`: `NP(f * g) = NP(f) + NP(g)`. -/
theorem ostrowski_newtonPolytope_mul {R : Type} [CommRing R] [IsDomain R] {n : Nat}
    (f g : MvPolynomial (Fin n) R) :
    newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g := by
  by_cases hf : f = 0
  · subst hf; simp
  by_cases hg : g = 0
  · subst hg; simp
  refine Set.Subset.antisymm (newtonPolytope_mul_subset f g) ?_
  intro z hz
  by_contra hnot
  have hfin_fg : (expToReal '' ((f * g).support : Set (Fin n →₀ Nat))).Finite :=
    Set.Finite.image _ (f * g).support.finite_toSet
  have hclosed_fg : IsClosed (newtonPolytope (f * g)) :=
    hfin_fg.isClosed_convexHull Real
  obtain ⟨w, c, hlt_fg, hgt_z⟩ :=
    geometric_hahn_banach_closed_point (newtonPolytope_convex (f * g)) hclosed_fg hnot
  have hf_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have hg_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
  obtain ⟨mf₀, hmf₀_mem, hmf₀_max⟩ :=
    Finset.exists_max_image f.support (fun m => w (expToReal m)) hf_ne
  obtain ⟨mg₀, hmg₀_mem, hmg₀_max⟩ :=
    Finset.exists_max_image g.support (fun m => w (expToReal m)) hg_ne
  let max_f : Real := w (expToReal mf₀)
  let max_g : Real := w (expToReal mg₀)
  rcases Set.mem_add.mp hz with ⟨xf, hxf, xg, hxg, rfl⟩
  have hxf_le : w xf ≤ max_f :=
    functional_le_on_newtonPolytope w f max_f (fun m hm => hmf₀_max m hm) xf hxf
  have hxg_le : w xg ≤ max_g :=
    functional_le_on_newtonPolytope w g max_g (fun m hm => hmg₀_max m hm) xg hxg
  have hz_le : w (xf + xg) ≤ max_f + max_g := by
    rw [map_add]
    exact add_le_add hxf_le hxg_le
  let B : Nat := 1 + (f.support ∪ g.support).sup (fun m => Finset.univ.sup fun i : Fin n => m i)
  have hB : 1 ≤ B := by omega
  have hm_lt_B : ∀ m ∈ f.support ∪ g.support, ∀ i : Fin n, m i < B := by
    intro m hm i
    have h1 : m i ≤ Finset.univ.sup (fun j : Fin n => m j) :=
      Finset.le_sup (f := fun j : Fin n => m j) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin n => m j) ≤
        (f.support ∪ g.support).sup (fun m' => Finset.univ.sup fun j : Fin n => m' j) :=
      Finset.le_sup (f := fun m' => Finset.univ.sup fun j : Fin n => m' j) hm
    omega
  let S₁ : Finset (Fin n →₀ Nat) := f.support.filter fun m => w (expToReal m) = max_f
  let S₂ : Finset (Fin n →₀ Nat) := g.support.filter fun m => w (expToReal m) = max_g
  have hS₁_ne : S₁.Nonempty := ⟨mf₀, Finset.mem_filter.mpr ⟨hmf₀_mem, rfl⟩⟩
  have hS₂_ne : S₂.Nonempty := ⟨mg₀, Finset.mem_filter.mpr ⟨hmg₀_mem, rfl⟩⟩
  obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := Finset.exists_max_image S₁ (lexWeight B) hS₁_ne
  obtain ⟨m₂, hm₂_mem, hm₂_max⟩ := Finset.exists_max_image S₂ (lexWeight B) hS₂_ne
  have hm₁_sup : m₁ ∈ f.support := (Finset.mem_filter.mp hm₁_mem).1
  have hm₂_sup : m₂ ∈ g.support := (Finset.mem_filter.mp hm₂_mem).1
  have hm₁_w : w (expToReal m₁) = max_f := (Finset.mem_filter.mp hm₁_mem).2
  have hm₂_w : w (expToReal m₂) = max_g := (Finset.mem_filter.mp hm₂_mem).2
  have huniq : ∀ a ∈ f.support, ∀ b ∈ g.support, a + b = m₁ + m₂ → a = m₁ ∧ b = m₂ := by
    intro a ha b hb hab_sum
    have hwa_le : w (expToReal a) ≤ max_f := hmf₀_max a ha
    have hwb_le : w (expToReal b) ≤ max_g := hmg₀_max b hb
    have hw_sum : w (expToReal a) + w (expToReal b) = max_f + max_g := by
      calc w (expToReal a) + w (expToReal b)
          = w (expToReal a + expToReal b) := (map_add w _ _).symm
        _ = w (expToReal (a + b)) := by rw [expToReal_add]
        _ = w (expToReal (m₁ + m₂)) := by rw [hab_sum]
        _ = w (expToReal m₁ + expToReal m₂) := by rw [expToReal_add]
        _ = w (expToReal m₁) + w (expToReal m₂) := map_add w _ _
        _ = max_f + max_g := by rw [hm₁_w, hm₂_w]
    have ha_S₁ : a ∈ S₁ := Finset.mem_filter.mpr ⟨ha, by linarith⟩
    have hb_S₂ : b ∈ S₂ := Finset.mem_filter.mpr ⟨hb, by linarith⟩
    have hla : lexWeight B a ≤ lexWeight B m₁ := hm₁_max a ha_S₁
    have hlb : lexWeight B b ≤ lexWeight B m₂ := hm₂_max b hb_S₂
    have hl_sum : lexWeight B a + lexWeight B b = lexWeight B m₁ + lexWeight B m₂ := by
      rw [← lexWeight_add, hab_sum, lexWeight_add]
    have hla_eq : lexWeight B a = lexWeight B m₁ := by omega
    have ha_eq : a = m₁ :=
      lexWeight_injOn_lt hB (hm_lt_B a (Finset.mem_union_left _ ha))
        (hm_lt_B m₁ (Finset.mem_union_left _ hm₁_sup)) hla_eq
    have hb_eq : b = m₂ := by
      rw [ha_eq] at hab_sum
      exact add_left_cancel hab_sum
    exact ⟨ha_eq, hb_eq⟩
  have hcoeff_eq : (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ :=
    coeff_mul_eq_single_of_uniq f g m₁ m₂ huniq
  have hcoeff_ne : (f * g).coeff (m₁ + m₂) ≠ 0 := by
    rw [hcoeff_eq]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₁_sup)
      (MvPolynomial.mem_support_iff.mp hm₂_sup)
  have hmem_fg : m₁ + m₂ ∈ (f * g).support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
  have hlt_pt := hlt_fg (expToReal (m₁ + m₂)) (expToReal_mem_newtonPolytope hmem_fg)
  have hw_pt : w (expToReal (m₁ + m₂)) = max_f + max_g := by
    rw [expToReal_add, map_add, hm₁_w, hm₂_w]
  linarith

end OstrowskiNewtonPolytope

/-! ## Section 2: `ℓ_∞` Approximate Carathéodory via Finite Maurey–Hoeffding -/

section ApproxCaratheodory

private theorem hoeffding_unit_interval_mgf {α : Type} (S : Finset α)
    (lam : α → Real) (hlam_nn : ∀ s ∈ S, 0 ≤ lam s) (hlam_sum : ∑ s ∈ S, lam s = 1)
    (X : α → Real) (d : Nat) (hX : ∀ s ∈ S, 0 ≤ X s ∧ X s ≤ (d : Real)) (t : Real) :
    let μ := ∑ s ∈ S, lam s * X s
    ∑ s ∈ S, lam s * Real.exp (t * (X s - μ)) ≤ Real.exp ((t * (d : Real)) ^ 2 / 2) := by
  intro μ
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hμ0 : μ = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs0 := hX s hs
      simp only [Nat.cast_zero] at hs0
      have hxs : X s = 0 := le_antisymm hs0.2 hs0.1
      rw [hxs, mul_zero]
    have hsum1 : ∑ s ∈ S, lam s * Real.exp (t * (X s - μ)) = 1 := by
      have hcongr : ∑ s ∈ S, lam s * Real.exp (t * (X s - μ)) = ∑ s ∈ S, lam s := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs0 := hX s hs
        simp only [Nat.cast_zero] at hs0
        have hxs : X s = 0 := le_antisymm hs0.2 hs0.1
        rw [hxs, hμ0, sub_zero, mul_zero, Real.exp_zero, mul_one]
      rw [hcongr, hlam_sum]
    rw [hsum1]
    simp
  · have hd_real : (0 : Real) < d := Nat.cast_pos.mpr hd_pos
    have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun s hs => mul_nonneg (hlam_nn s hs) (hX s hs).1
    have hμ_le : μ ≤ d := by
      calc μ = ∑ s ∈ S, lam s * X s := rfl
        _ ≤ ∑ s ∈ S, lam s * (d : Real) :=
            Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hX s hs).2 (hlam_nn s hs)
        _ = (∑ s ∈ S, lam s) * (d : Real) := by rw [← Finset.sum_mul]
        _ = d := by rw [hlam_sum, one_mul]
    have hconv_pt : ∀ s ∈ S,
        Real.exp (t * (X s - μ)) ≤
          (((d : Real) - (X s - μ)) / (2 * d)) * Real.exp (-(t * d)) +
          (((d : Real) + (X s - μ)) / (2 * d)) * Real.exp (t * d) := by
      intro s hs
      set y := X s - μ
      have hy_lo : -(d : Real) ≤ y := by linarith [(hX s hs).1]
      have hy_hi : y ≤ (d : Real) := by linarith [(hX s hs).2]
      set a := ((d : Real) - y) / (2 * d)
      set b := ((d : Real) + y) / (2 * d)
      have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp
        ring
      have hy_comb : a * (-(t * d)) + b * (t * d) = t * y := by
        dsimp only [a, b]
        field_simp
        ring
      have hc := convexOn_exp.2 (Set.mem_univ (-(t * d))) (Set.mem_univ (t * d)) ha hb hab
      simp only [smul_eq_mul] at hc
      rwa [hy_comb] at hc
    have hsum_le :
        ∑ s ∈ S, lam s * Real.exp (t * (X s - μ)) ≤
          ∑ s ∈ S, lam s *
            ((((d : Real) - (X s - μ)) / (2 * d)) * Real.exp (-(t * d)) +
              (((d : Real) + (X s - μ)) / (2 * d)) * Real.exp (t * d)) :=
      Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hconv_pt s hs) (hlam_nn s hs)
    have hmean_zero : ∑ s ∈ S, lam s * (X s - μ) = 0 := by
      have h1 : ∑ s ∈ S, lam s * (X s - μ) =
          (∑ s ∈ S, lam s * X s) - (∑ s ∈ S, lam s) * μ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [h1, hlam_sum, one_mul, sub_self]
    have hrhs_eq :
        ∑ s ∈ S, lam s *
          ((((d : Real) - (X s - μ)) / (2 * d)) * Real.exp (-(t * d)) +
            (((d : Real) + (X s - μ)) / (2 * d)) * Real.exp (t * d)) =
          Real.cosh (t * d) := by
      have hexp : ∀ s ∈ S,
          lam s * ((((d : Real) - (X s - μ)) / (2 * d)) * Real.exp (-(t * d)) +
            (((d : Real) + (X s - μ)) / (2 * d)) * Real.exp (t * d)) =
          (Real.exp (-(t * d)) + Real.exp (t * d)) / 2 * lam s +
            ((Real.exp (t * d) - Real.exp (-(t * d))) / (2 * d)) * (lam s * (X s - μ)) := by
        intro s _
        field_simp
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hlam_sum, hmean_zero, mul_one, mul_zero, add_zero, Real.cosh_eq]
      ring
    exact hsum_le.trans (hrhs_eq ▸ Real.cosh_le_exp_half_sq (t * d))

private theorem sum_piFinset_prod_const {α : Type} [DecidableEq α] (S : Finset α)
    (g : α → Real) :
    ∀ k : Nat, ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S), (∏ j : Fin k, g (u j)) =
      (∑ s ∈ S, g s) ^ k := by
  intro k
  have hps := Finset.prod_sum (s := Finset.univ) (t := fun _ : Fin k => S) (f := fun _ s => g s)
  have hps' : (∏ _j : Fin k, ∑ s ∈ S, g s) =
      ∑ p ∈ Finset.univ.pi (fun _ : Fin k => S), ∏ j : Fin k, g (p j (Finset.mem_univ j)) := by
    refine hps.trans (Finset.sum_congr rfl fun p _ => ?_)
    exact (Finset.prod_attach (Finset.univ : Finset (Fin k))
      (fun j => g (p j (Finset.mem_univ j))))
  have hpi :
      ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S), (∏ j : Fin k, g (u j)) =
        ∑ p ∈ Finset.univ.pi (fun _ : Fin k => S), ∏ j : Fin k, g (p j (Finset.mem_univ j)) := by
    simp only [Fintype.piFinset, Finset.sum_map]
    rfl
  rw [hpi, ← hps', Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_union_le_add_of_nonneg {α : Type} [DecidableEq α]
    (A B : Finset α) (f : α → Real) (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg hf
  linarith

private theorem sum_biUnion_le_sum_of_nonneg {ι α : Type} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (t : ι → Finset α) (f : α → Real)
    (hf : ∀ i ∈ I, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ I.biUnion t, f x ≤ ∑ i ∈ I, ∑ x ∈ t i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hnn : ∀ x ∈ t i ∩ I.biUnion t, 0 ≤ f x := by
      intro x hx
      exact hf i (Finset.mem_insert_self i I) x (Finset.mem_inter.mp hx).1
    have h1 := sum_union_le_add_of_nonneg (t i) (I.biUnion t) f hnn
    have h2 := ih (fun j hj x hx => hf j (Finset.mem_insert_of_mem hj) x hx)
    linarith

private theorem prod_mgf_le {α : Type} [DecidableEq α] (S : Finset α)
    (lam : α → Real) (hlam_nn : ∀ s ∈ S, 0 ≤ lam s) (hlam_sum : ∑ s ∈ S, lam s = 1)
    (X : α → Real) (d : Nat) (hX : ∀ s ∈ S, 0 ≤ X s ∧ X s ≤ (d : Real)) (t : Real) (k : Nat) :
    let μ := ∑ s ∈ S, lam s * X s
    let Ω := Fintype.piFinset fun _ : Fin k => S
    ∑ u ∈ Ω, (∏ j : Fin k, lam (u j)) *
        Real.exp (t * ∑ j : Fin k, (X (u j) - μ)) ≤
      Real.exp ((k : Real) * (t * (d : Real)) ^ 2 / 2) := by
  intro μ Ω
  have hsingle := hoeffding_unit_interval_mgf S lam hlam_nn hlam_sum X d hX t
  dsimp only at hsingle
  have hfactor :
      ∑ u ∈ Ω, (∏ j : Fin k, lam (u j)) * Real.exp (t * ∑ j : Fin k, (X (u j) - μ)) =
        (∑ s ∈ S, lam s * Real.exp (t * (X s - μ))) ^ k := by
    have hexp : ∀ u : Fin k → α,
        (∏ j : Fin k, lam (u j)) * Real.exp (t * ∑ j : Fin k, (X (u j) - μ)) =
          ∏ j : Fin k, (lam (u j) * Real.exp (t * (X (u j) - μ))) := by
      intro u
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl (fun u _ => hexp u)]
    exact sum_piFinset_prod_const S (fun s => lam s * Real.exp (t * (X s - μ))) k
  rw [hfactor]
  have hnonneg : 0 ≤ ∑ s ∈ S, lam s * Real.exp (t * (X s - μ)) :=
    Finset.sum_nonneg fun s hs => mul_nonneg (hlam_nn s hs) (Real.exp_pos _).le
  calc (∑ s ∈ S, lam s * Real.exp (t * (X s - μ))) ^ k
      ≤ (Real.exp ((t * (d : Real)) ^ 2 / 2)) ^ k := pow_le_pow_left₀ hnonneg hsingle k
    _ = Real.exp ((k : Real) * ((t * (d : Real)) ^ 2 / 2)) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp ((k : Real) * (t * (d : Real)) ^ 2 / 2) := by ring_nf

private theorem prod_prob_sum {α : Type} [DecidableEq α] (S : Finset α)
    (lam : α → Real) (hlam_sum : ∑ s ∈ S, lam s = 1) (k : Nat) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S), (∏ j : Fin k, lam (u j)) = 1 := by
  rw [sum_piFinset_prod_const S lam k, hlam_sum, one_pow]

private theorem two_pow_lt_exp_of_gt {m : Nat} : (2 : Real) ^ m ≤ Real.exp m := by
  have h2e : (2 : Real) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : Real)
    linarith
  calc (2 : Real) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
    _ = Real.exp ((m : Real) * 1) := (Real.exp_nat_mul 1 m).symm
    _ = Real.exp m := by rw [mul_one]

private theorem approx_caratheodory_bad_coord {n k D : Nat}
    (hk_pos : 0 < k) (hD_pos : 0 < D)
    (S : Finset (Fin n →₀ Nat)) (lam : (Fin n →₀ Nat) → Real)
    (hlam_nn : ∀ m ∈ S, 0 ≤ lam m) (hlam_sum : ∑ m ∈ S, lam m = 1)
    (hS_deg : ∀ m ∈ S, ∀ i : Fin n, m i ≤ D)
    (m₀ : Fin n →₀ Nat) (hmean : ∀ i : Fin n, ∑ m ∈ S, lam m * (m i : Real) = (m₀ i : Real))
    (i : Fin n) :
    let Ω := Fintype.piFinset fun _ : Fin k => S
    let p_u : (Fin k → Fin n →₀ Nat) → Real := fun u => ∏ j : Fin k, lam (u j)
    ∑ u ∈ Ω with (1 / 2 : Real) ≤ |(m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k|, p_u u ≤
      2 * Real.exp (-((k : Real) / (8 * (D : Real) ^ 2))) := by
  intro Ω p_u
  have hk_real : (0 : Real) < k := Nat.cast_pos.mpr hk_pos
  have hD_real : (0 : Real) < D := Nat.cast_pos.mpr hD_pos
  let t : Real := 1 / (2 * (D : Real) ^ 2)
  have ht_pos : 0 < t := by positivity
  have hp_nn : ∀ u ∈ Ω, 0 ≤ p_u u := fun u hu =>
    Finset.prod_nonneg fun j _ => hlam_nn (u j) ((Fintype.mem_piFinset.mp hu) j)
  let X : (Fin n →₀ Nat) → Real := fun m => (m i : Real)
  have hX_bd : ∀ m ∈ S, 0 ≤ X m ∧ X m ≤ (D : Real) := fun m hm =>
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hS_deg m hm i)⟩
  have hμ : ∑ m ∈ S, lam m * X m = (m₀ i : Real) := hmean i
  have hmgf_pos := prod_mgf_le S lam hlam_nn hlam_sum X D hX_bd t k
  have hmgf_neg := prod_mgf_le S lam hlam_nn hlam_sum X D hX_bd (-t) k
  dsimp only at hmgf_pos hmgf_neg
  rw [hμ] at hmgf_pos hmgf_neg
  let B_hi := Ω.filter fun u => (1 / 2 : Real) ≤ (∑ j : Fin k, (u j i : Real)) / k - (m₀ i : Real)
  let B_lo := Ω.filter fun u => (1 / 2 : Real) ≤ (m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k
  have hmarkov_hi :
      ∑ u ∈ B_hi, p_u u ≤ Real.exp (-((k : Real) / (8 * (D : Real) ^ 2))) := by
    have hterm1 :
        ∑ u ∈ B_hi, p_u u * Real.exp (t * ((k : Real) / 2)) ≤
          ∑ u ∈ B_hi, p_u u * Real.exp (t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hbu := (Finset.mem_filter.mp hu).2
      refine mul_le_mul_of_nonneg_left ?_ (hp_nn u (Finset.filter_subset _ _ hu))
      rw [Real.exp_le_exp]
      have hsum_eq : ∑ j : Fin k, (X (u j) - (m₀ i : Real)) =
          (∑ j : Fin k, (u j i : Real)) - (k : Real) * (m₀ i : Real) := by
        simp [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hineq : (k : Real) / 2 ≤ (∑ j : Fin k, (u j i : Real)) - (k : Real) * (m₀ i : Real) := by
        have := mul_le_mul_of_nonneg_left hbu hk_real.le
        field_simp at this ⊢
        linarith
      exact mul_le_mul_of_nonneg_left hineq ht_pos.le
    have hterm2 :
        ∑ u ∈ B_hi, p_u u * Real.exp (t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) ≤
          ∑ u ∈ Ω, p_u u * Real.exp (t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
        mul_nonneg (hp_nn u hu) (Real.exp_pos _).le
    have hterm := hterm1.trans hterm2
    have hcalc : Real.exp (t * ((k : Real) / 2)) * ∑ u ∈ B_hi, p_u u ≤
        Real.exp ((k : Real) * (t * (D : Real)) ^ 2 / 2) := by
      calc Real.exp (t * ((k : Real) / 2)) * ∑ u ∈ B_hi, p_u u
          = ∑ u ∈ B_hi, p_u u * Real.exp (t * ((k : Real) / 2)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => mul_comm _ _
        _ ≤ ∑ u ∈ Ω, p_u u * Real.exp (t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) := hterm
        _ ≤ Real.exp ((k : Real) * (t * (D : Real)) ^ 2 / 2) := hmgf_pos
    have hexp_pos : 0 < Real.exp (t * ((k : Real) / 2)) := Real.exp_pos _
    rw [← le_div_iff₀' hexp_pos, ← Real.exp_sub] at hcalc
    have hexp_simpl : (k : Real) * (t * (D : Real)) ^ 2 / 2 - t * ((k : Real) / 2) =
        -((k : Real) / (8 * (D : Real) ^ 2)) := by
      dsimp only [t]
      field_simp
      ring
    rwa [hexp_simpl] at hcalc
  have hmarkov_lo :
      ∑ u ∈ B_lo, p_u u ≤ Real.exp (-((k : Real) / (8 * (D : Real) ^ 2))) := by
    have hterm1 :
        ∑ u ∈ B_lo, p_u u * Real.exp (t * ((k : Real) / 2)) ≤
          ∑ u ∈ B_lo, p_u u * Real.exp (-t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hbu := (Finset.mem_filter.mp hu).2
      refine mul_le_mul_of_nonneg_left ?_ (hp_nn u (Finset.filter_subset _ _ hu))
      rw [Real.exp_le_exp]
      have hsum_eq : ∑ j : Fin k, (X (u j) - (m₀ i : Real)) =
          (∑ j : Fin k, (u j i : Real)) - (k : Real) * (m₀ i : Real) := by
        simp [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hineq : (k : Real) / 2 ≤ (k : Real) * (m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) := by
        have := mul_le_mul_of_nonneg_left hbu hk_real.le
        field_simp at this ⊢
        linarith
      have hneg : t * ((k : Real) / 2) ≤
          (-t) * ((∑ j : Fin k, (u j i : Real)) - (k : Real) * (m₀ i : Real)) := by
        have := mul_le_mul_of_nonneg_left hineq ht_pos.le
        linarith
      exact hneg
    have hterm2 :
        ∑ u ∈ B_lo, p_u u * Real.exp (-t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) ≤
          ∑ u ∈ Ω, p_u u * Real.exp (-t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
        mul_nonneg (hp_nn u hu) (Real.exp_pos _).le
    have hterm := hterm1.trans hterm2
    have hcalc : Real.exp (t * ((k : Real) / 2)) * ∑ u ∈ B_lo, p_u u ≤
        Real.exp ((k : Real) * (-t * (D : Real)) ^ 2 / 2) := by
      calc Real.exp (t * ((k : Real) / 2)) * ∑ u ∈ B_lo, p_u u
          = ∑ u ∈ B_lo, p_u u * Real.exp (t * ((k : Real) / 2)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => mul_comm _ _
        _ ≤ ∑ u ∈ Ω, p_u u * Real.exp (-t * ∑ j : Fin k, (X (u j) - (m₀ i : Real))) := hterm
        _ ≤ Real.exp ((k : Real) * (-t * (D : Real)) ^ 2 / 2) := hmgf_neg
    have hexp_pos : 0 < Real.exp (t * ((k : Real) / 2)) := Real.exp_pos _
    rw [← le_div_iff₀' hexp_pos, ← Real.exp_sub] at hcalc
    have hexp_simpl : (k : Real) * (-t * (D : Real)) ^ 2 / 2 - t * ((k : Real) / 2) =
        -((k : Real) / (8 * (D : Real) ^ 2)) := by
      dsimp only [t]
      field_simp
      ring
    rwa [hexp_simpl] at hcalc
  have hsub_union :
      (Ω.filter fun u => (1 / 2 : Real) ≤ |(m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k|) ⊆
        B_hi ∪ B_lo := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs.mp hu.2 with h1 | h2
    · exact Or.inr ⟨hu.1, h1⟩
    · exact Or.inl ⟨hu.1, by linarith⟩
  calc ∑ u ∈ Ω with (1 / 2 : Real) ≤ |(m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k|, p_u u
      ≤ ∑ u ∈ B_hi ∪ B_lo, p_u u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun u hu _ =>
          hp_nn u (by rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).1)
    _ ≤ ∑ u ∈ B_hi, p_u u + ∑ u ∈ B_lo, p_u u :=
        sum_union_le_add_of_nonneg B_hi B_lo p_u (fun u hu =>
          hp_nn u (Finset.filter_subset _ _ (Finset.mem_inter.mp hu).1))
    _ ≤ Real.exp (-((k : Real) / (8 * (D : Real) ^ 2))) +
          Real.exp (-((k : Real) / (8 * (D : Real) ^ 2))) := add_le_add hmarkov_hi hmarkov_lo
    _ = 2 * Real.exp (-((k : Real) / (8 * (D : Real) ^ 2))) := by ring

private theorem approx_caratheodory_exists_of_params {n k D : Nat}
    (hk_pos : 0 < k) (hD_pos : 0 < D)
    (S : Finset (Fin n →₀ Nat)) (lam : (Fin n →₀ Nat) → Real)
    (hlam_nn : ∀ m ∈ S, 0 ≤ lam m) (hlam_sum : ∑ m ∈ S, lam m = 1)
    (hS_deg : ∀ m ∈ S, ∀ i : Fin n, m i ≤ D)
    (m₀ : Fin n →₀ Nat) (hmean : ∀ i : Fin n, ∑ m ∈ S, lam m * (m i : Real) = (m₀ i : Real))
    (hlt_one : (n : Real) * (2 * Real.exp (-((k : Real) / (8 * (D : Real) ^ 2)))) < 1) :
    ∃ u : Fin k → Fin n →₀ Nat,
      (∀ j : Fin k, u j ∈ S) ∧
      ∀ i : Fin n, |(m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k| < 1 / 2 := by
  let Ω : Finset (Fin k → Fin n →₀ Nat) := Fintype.piFinset fun _ : Fin k => S
  let p_u : (Fin k → Fin n →₀ Nat) → Real := fun u => ∏ j : Fin k, lam (u j)
  have hp_nn : ∀ u ∈ Ω, 0 ≤ p_u u := fun u hu =>
    Finset.prod_nonneg fun j _ => hlam_nn (u j) ((Fintype.mem_piFinset.mp hu) j)
  have hp_sum : ∑ u ∈ Ω, p_u u = 1 := prod_prob_sum S lam hlam_sum k
  let bad_i : Fin n → Finset (Fin k → Fin n →₀ Nat) := fun i =>
    Ω.filter fun u => (1 / 2 : Real) ≤ |(m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k|
  let B_all := Ω.filter fun u =>
    ∃ i : Fin n, (1 / 2 : Real) ≤ |(m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k|
  have hB_all_sub : B_all ⊆ Finset.univ.biUnion bad_i := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hi⟩⟩
  have hsum_le : ∑ u ∈ B_all, p_u u ≤ ∑ i : Fin n, ∑ u ∈ bad_i i, p_u u := by
    calc ∑ u ∈ B_all, p_u u
        ≤ ∑ u ∈ Finset.univ.biUnion bad_i, p_u u :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_all_sub fun u hu _ => by
            rcases Finset.mem_biUnion.mp hu with ⟨i, _, hi⟩
            exact hp_nn u (Finset.filter_subset _ _ hi)
      _ ≤ ∑ i : Fin n, ∑ u ∈ bad_i i, p_u u :=
          sum_biUnion_le_sum_of_nonneg Finset.univ bad_i p_u
            (fun _ _ u hu => hp_nn u (Finset.filter_subset _ _ hu))
  have hcoord_sum : ∑ i : Fin n, ∑ u ∈ bad_i i, p_u u ≤
      (n : Real) * (2 * Real.exp (-((k : Real) / (8 * (D : Real) ^ 2)))) := by
    calc ∑ i : Fin n, ∑ u ∈ bad_i i, p_u u
        ≤ ∑ _i : Fin n, (2 * Real.exp (-((k : Real) / (8 * (D : Real) ^ 2)))) :=
          Finset.sum_le_sum fun i _ =>
            approx_caratheodory_bad_coord hk_pos hD_pos S lam hlam_nn hlam_sum hS_deg m₀ hmean i
      _ = (n : Real) * (2 * Real.exp (-((k : Real) / (8 * (D : Real) ^ 2)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hB_all_lt : ∑ u ∈ B_all, p_u u < 1 := lt_of_le_of_lt (hsum_le.trans hcoord_sum) hlt_one
  have hgood_ne : (Ω \ B_all).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hsum_ge : 1 ≤ ∑ u ∈ B_all, p_u u := by
      rw [← hp_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hemp fun u hu _ =>
        hp_nn u (Finset.filter_subset _ _ hu)
    linarith
  obtain ⟨u, hu⟩ := hgood_ne
  rw [Finset.mem_sdiff, Finset.mem_filter] at hu
  refine ⟨u, fun j => (Fintype.mem_piFinset.mp hu.1) j, fun i => ?_⟩
  by_contra hnot_lt
  push Not at hnot_lt
  exact hu.2 ⟨hu.1, i, hnot_lt⟩

/-- **Approximate Carathéodory in `ℓ_∞` for Lattice Points (`approx_caratheodory_lattice_points`):**
Given a nonempty finite set `S ⊆ {0, ..., d}^n` (`∀ m ∈ S, ∀ i, m i ≤ d`) and any lattice point
`m₀ : Fin n →₀ Nat` in `convexHull Real (expToReal '' S)`, for
`k = 8 * (max 1 d)^2 * (Nat.log 2 (2 * n + 1) + 2)`, there exists a `k`-tuple `u : Fin k → S`
whose average approximates `m₀` within `< 1/2` in every coordinate. -/
theorem approx_caratheodory_lattice_points {n d : Nat}
    (S : Finset (Fin n →₀ Nat)) (hS_ne : S.Nonempty)
    (hS_deg : ∀ m ∈ S, ∀ i : Fin n, m i ≤ d)
    (m₀ : Fin n →₀ Nat)
    (hm₀ : expToReal m₀ ∈ convexHull Real (expToReal '' (S : Set (Fin n →₀ Nat)))) :
    let k := 8 * (max 1 d) ^ 2 * (Nat.log 2 (2 * n + 1) + 2)
    ∃ u : Fin k → Fin n →₀ Nat,
      (∀ j : Fin k, u j ∈ S) ∧
      ∀ i : Fin n, |(m₀ i : Real) - (∑ j : Fin k, (u j i : Real)) / k| < 1 / 2 := by
  intro k
  have hk_pos : 0 < k := by
    have h1 : 1 ≤ max 1 d := le_max_left 1 d
    have h2 : 1 ≤ (max 1 d) ^ 2 := Nat.one_le_pow 2 _ h1
    have h3 : 2 ≤ Nat.log 2 (2 * n + 1) + 2 := by omega
    dsimp only [k]
    nlinarith
  have hm₀' : expToReal m₀ ∈ convexHull Real ((S.image expToReal : Finset (Fin n → Real)) : Set (Fin n → Real)) := by
    simpa [Finset.coe_image] using hm₀
  rw [Finset.mem_convexHull'] at hm₀'
  rcases hm₀' with ⟨lam_pt, hlam_pt_nn, hlam_pt_sum, hlam_pt_comb⟩
  let w_orig : (Fin n → Real) → Fin n →₀ Nat := fun p =>
    if hp : p ∈ (S.image expToReal) then
      Classical.choose (Finset.mem_image.mp hp)
    else hS_ne.choose
  let lam : (Fin n →₀ Nat) → Real := fun m =>
    if _hm : m ∈ S then
      if m = w_orig (expToReal m) then lam_pt (expToReal m) else 0
    else 0
  have hlam_nn : ∀ m ∈ S, 0 ≤ lam m := by
    intro m hm
    dsimp only [lam]
    split_ifs
    · exact hlam_pt_nn (expToReal m) (by simpa [Finset.mem_coe] using Finset.mem_image_of_mem expToReal hm)
    · exact le_refl 0
  have hw_orig_spec : ∀ p ∈ S.image expToReal, w_orig p ∈ S ∧ expToReal (w_orig p) = p := by
    intro p hp
    dsimp only [w_orig]
    split_ifs
    exact Classical.choose_spec (Finset.mem_image.mp hp)
  have hlam_sum : ∑ m ∈ S, lam m = 1 := by
    have himg : ∑ m ∈ S, lam m = ∑ p ∈ S.image expToReal, lam_pt p := by
      have hfib : ∑ m ∈ S, lam m =
          ∑ p ∈ S.image expToReal, ∑ m ∈ S with expToReal m = p, lam m := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem expToReal hm) lam
      rw [hfib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hwo := hw_orig_spec p hp
      rw [Finset.sum_eq_single (w_orig p)]
      · simp [lam, hwo.1, hwo.2]
      · intro m hm hne
        rw [Finset.mem_filter] at hm
        simp [lam, hm.1, hm.2, hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hwo.1, hwo.2⟩)
    rw [himg]
    simpa [Finset.coe_image] using hlam_pt_sum
  have hlam_comb : ∑ m ∈ S, lam m • expToReal m = expToReal m₀ := by
    have himg : ∑ m ∈ S, lam m • expToReal m = ∑ p ∈ S.image expToReal, lam_pt p • p := by
      have hfib : ∑ m ∈ S, lam m • expToReal m =
          ∑ p ∈ S.image expToReal, ∑ m ∈ S with expToReal m = p, lam m • expToReal m := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem expToReal hm)
          (fun m => lam m • expToReal m)
      rw [hfib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hwo := hw_orig_spec p hp
      rw [Finset.sum_eq_single (w_orig p)]
      · simp [lam, hwo.1, hwo.2]
      · intro m hm hne
        rw [Finset.mem_filter] at hm
        simp [lam, hm.1, hm.2, hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hwo.1, hwo.2⟩)
    rw [himg]
    simpa [Finset.coe_image, Finset.centerMass, hlam_pt_sum] using hlam_pt_comb
  have hmean_i : ∀ i : Fin n, ∑ m ∈ S, lam m * (m i : Real) = (m₀ i : Real) := by
    intro i
    have hci := congrFun hlam_comb i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expToReal] using hci
  rcases Nat.eq_zero_or_pos n with rfl | _hn_pos
  · exact ⟨fun _ => hS_ne.choose, fun _ => hS_ne.choose_spec, fun i => i.elim0⟩
  let D := max 1 d
  have hD_pos : 0 < D := by omega
  have hS_deg_D : ∀ m ∈ S, ∀ i : Fin n, m i ≤ D := fun m hm i =>
    le_trans (hS_deg m hm i) (le_max_right 1 d)
  have hexp_simpl : (k : Real) / (8 * (D : Real) ^ 2) = ((Nat.log 2 (2 * n + 1) + 2 : Nat) : Real) := by
    have hD_cast : (D : Real) = max (1 : Real) (d : Real) := by simp [D, Nat.cast_max]
    have hD_ne : (D : Real) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [k]
    push_cast
    rw [← hD_cast]
    field_simp [hD_ne]
  have hpow_gt : (2 * n : Real) < 2 ^ (Nat.log 2 (2 * n + 1) + 2) := by
    have hlog : 2 * n + 1 < 2 ^ (Nat.log 2 (2 * n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (2 * n + 1)
    have hle : 2 * n + 1 ≤ 2 ^ (Nat.log 2 (2 * n + 1) + 2) :=
      le_trans hlog.le (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast (by omega : 2 * n < 2 ^ (Nat.log 2 (2 * n + 1) + 2))
  have hlt_one : (n : Real) * (2 * Real.exp (-((k : Real) / (8 * (D : Real) ^ 2)))) < 1 := by
    rw [hexp_simpl, Real.exp_neg]
    have h2exp : (2 * n : Real) < Real.exp ((Nat.log 2 (2 * n + 1) + 2 : Nat) : Real) :=
      lt_of_lt_of_le hpow_gt two_pow_lt_exp_of_gt
    have hpos : (0 : Real) < Real.exp ((Nat.log 2 (2 * n + 1) + 2 : Nat) : Real) := Real.exp_pos _
    calc (n : Real) * (2 * (Real.exp ((Nat.log 2 (2 * n + 1) + 2 : Nat) : Real))⁻¹)
        = (2 * (n : Real)) / Real.exp ((Nat.log 2 (2 * n + 1) + 2 : Nat) : Real) := by ring
      _ < 1 := (div_lt_one hpos).mpr (by linarith)
  exact approx_caratheodory_exists_of_params hk_pos hD_pos S lam hlam_nn hlam_sum hS_deg_D m₀ hmean_i hlt_one

end ApproxCaratheodory

/-! ## Section 3: `BSV '20` Factor-Sparsity Bound `s^{O(d^2 log n)}` -/

section BSVFactorSparsity

/-- Explicit exponent `8 * (max 1 d)^2 * (Nat.log 2 (2 * n + 1) + 2)` in the `BSV '20`
`s^{O(d^2 log n)}` factor-sparsity theorem. -/
def bsvSparsityExp (n d : Nat) : Nat :=
  8 * (max 1 d) ^ 2 * (Nat.log 2 (2 * n + 1) + 2)

/-- Explicit `BSV '20` factor-sparsity bound `s ^ (bsvSparsityExp n d)`. -/
def bsvFactorSparsityBound (n d s : Nat) : Nat :=
  s ^ bsvSparsityExp n d

/-- Over an integral domain `R`, every nonzero factor `g ∣ f` satisfies `g.degreeOf i ≤ f.degreeOf i`. -/
theorem degreeOf_le_of_dvd {R : Type} [CommRing R] [IsDomain R] {n : Nat}
    {f g : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hdvd : g ∣ f) (i : Fin n) :
    g.degreeOf i ≤ f.degreeOf i := by
  rcases hdvd with ⟨h, rfl⟩
  have hg : g ≠ 0 := fun h0 => hf (by rw [h0, zero_mul])
  have hh : h ≠ 0 := fun h0 => hf (by rw [h0, mul_zero])
  have heq := MvPolynomial.degreeOf_mul_eq (n := i) hg hh
  omega

/-- Over an integral domain `R`, if `f` has individual degree `≤ d`, then every factor `g ∣ f`
also has individual degree `≤ d`. -/
theorem factor_indivDeg_le {R : Type} [CommRing R] [IsDomain R] {n d : Nat}
    {f g : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hdeg : ∀ i : Fin n, f.degreeOf i ≤ d)
    (hdvd : g ∣ f) (i : Fin n) :
    g.degreeOf i ≤ d :=
  le_trans (degreeOf_le_of_dvd hf hdvd i) (hdeg i)

/-- **Main `BSV '20` Factor-Sparsity Theorem (`bsv_factor_sparsity_bound`):**
Over any integral domain `R`, if `f : MvPolynomial (Fin n) R` is nonzero with individual degree
`≤ d` (`∀ i, f.degreeOf i ≤ d`) and sparsity `s = f.support.card`, then every factor `g ∣ f` has
individual degree `≤ d` and sparsity at most `s ^ (8 * (max 1 d)^2 * (Nat.log 2 (2 * n + 1) + 2))`
(`s^{O(d^2 log n)}`). -/
theorem bsv_factor_sparsity_bound {R : Type} [CommRing R] [IsDomain R] {n d : Nat}
    {f g : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hdeg : ∀ i : Fin n, f.degreeOf i ≤ d)
    (hdvd : g ∣ f) :
    (∀ i : Fin n, g.degreeOf i ≤ d) ∧
      g.support.card ≤ bsvFactorSparsityBound n d f.support.card := by
  refine ⟨factor_indivDeg_le hf hdeg hdvd, ?_⟩
  rcases hdvd with ⟨h, hfg⟩
  have hg : g ≠ 0 := fun h0 => hf (by rw [hfg, h0, zero_mul])
  have hh : h ≠ 0 := fun h0 => hf (by rw [hfg, h0, mul_zero])
  have hf_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have hh_ne : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hh
  obtain ⟨m_h, hm_h⟩ := hh_ne
  have hf_deg_m : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ d := by
    intro m hm i
    exact le_trans (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
  let k := bsvSparsityExp n d
  have hwitness : ∀ m ∈ g.support, ∃ u : Fin k → Fin n →₀ Nat,
      (∀ j : Fin k, u j ∈ f.support) ∧
      ∀ i : Fin n, |((m + m_h) i : Real) - (∑ j : Fin k, (u j i : Real)) / k| < 1 / 2 := by
    intro m hm
    have hmem_sum : expToReal (m + m_h) ∈ newtonPolytope g + newtonPolytope h := by
      rw [expToReal_add]
      exact Set.add_mem_add (expToReal_mem_newtonPolytope hm) (expToReal_mem_newtonPolytope hm_h)
    have hmem_f : expToReal (m + m_h) ∈ newtonPolytope f := by
      rw [hfg, ostrowski_newtonPolytope_mul]
      exact hmem_sum
    exact approx_caratheodory_lattice_points f.support hf_ne hf_deg_m (m + m_h) hmem_f
  choose witness hw_mem hw_approx using hwitness
  let mapFn : (m : Fin n →₀ Nat) → (Fin k → f.support) := fun m =>
    if hm : m ∈ g.support then fun j => ⟨witness m hm j, hw_mem m hm j⟩
    else fun _ => ⟨hf_ne.choose, hf_ne.choose_spec⟩
  have hinj : Set.InjOn mapFn (g.support : Set (Fin n →₀ Nat)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' : m₁ ∈ g.support := hm₁
    have hm₂' : m₂ ∈ g.support := hm₂
    have hw_eq : ∀ j : Fin k, witness m₁ hm₁' j = witness m₂ hm₂' j := by
      intro j
      have h := congrArg (fun f : Fin k → f.support => (f j).1) heq
      simpa [mapFn, hm₁', hm₂'] using h
    have hadd_eq : m₁ + m_h = m₂ + m_h := by
      ext i
      have h1 := hw_approx m₁ hm₁' i
      have h2 := hw_approx m₂ hm₂' i
      have hsum_eq : (∑ j : Fin k, (witness m₁ hm₁' j i : Real)) / k =
          (∑ j : Fin k, (witness m₂ hm₂' j i : Real)) / k := by
        simp_rw [hw_eq]
      rw [hsum_eq] at h1
      have hdiff : |((m₁ + m_h) i : Real) - ((m₂ + m_h) i : Real)| < 1 := by
        calc |((m₁ + m_h) i : Real) - ((m₂ + m_h) i : Real)|
            = |(((m₁ + m_h) i : Real) - (∑ j : Fin k, (witness m₂ hm₂' j i : Real)) / k) -
                (((m₂ + m_h) i : Real) - (∑ j : Fin k, (witness m₂ hm₂' j i : Real)) / k)| := by
                ring_nf
          _ ≤ |((m₁ + m_h) i : Real) - (∑ j : Fin k, (witness m₂ hm₂' j i : Real)) / k| +
                |((m₂ + m_h) i : Real) - (∑ j : Fin k, (witness m₂ hm₂' j i : Real)) / k| :=
                abs_sub _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
          _ = 1 := by norm_num
      have hcast_eq : (((m₁ + m_h) i : Nat) : Int) = (((m₂ + m_h) i : Nat) : Int) := by
        by_contra hne_int
        have h1_le : (1 : Real) ≤ |((m₁ + m_h) i : Real) - ((m₂ + m_h) i : Real)| := by
          rcases lt_or_gt_of_ne hne_int with hlt | hgt
          · have hlt' : (m₁ + m_h) i + 1 ≤ (m₂ + m_h) i := by omega
            have hle_r : ((m₁ + m_h) i : Real) + 1 ≤ ((m₂ + m_h) i : Real) := by
              exact_mod_cast hlt'
            rw [abs_of_neg (by linarith)]
            linarith
          · have hgt' : (m₂ + m_h) i + 1 ≤ (m₁ + m_h) i := by omega
            have hle_r : ((m₂ + m_h) i : Real) + 1 ≤ ((m₁ + m_h) i : Real) := by
              exact_mod_cast hgt'
            rw [abs_of_pos (by linarith)]
            linarith
        linarith
      exact_mod_cast hcast_eq
    exact add_right_cancel hadd_eq
  calc g.support.card
      = (g.support.image mapFn).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin k → f.support) := Finset.card_le_univ _
    _ = f.support.card ^ bsvSparsityExp n d := by
        simp [k, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

end BSVFactorSparsity

/-! ## Section 4: Unbounded-Degree Necessity Counterexample (`x^64 - 1`) -/

section UnboundedDegreeCounterexample

/-- Computable dense representation of univariate polynomials over `Int` of degree `< 65`. -/
abbrev Poly65 := Fin 65 → Int

/-- Computable support cardinality (`count` of nonzero coefficients) for `Poly65`. -/
def poly65Sparsity (p : Poly65) : Nat :=
  (Finset.univ.filter fun i : Fin 65 => p i ≠ 0).card

/-- Computable product of `(X - 1)` and `p : Poly65` (truncated at index `65`). -/
def mulXSubOne65 (p : Poly65) : Poly65 :=
  fun i => if h : 0 < i.val then p ⟨i.val - 1, by omega⟩ - p i else -p i

/-- `x^64 - 1` represented as a `Poly65`. -/
def x64MinusOne65 : Poly65 :=
  fun i => if i.val = 64 then 1 else if i.val = 0 then -1 else 0

/-- `∑_{i=0}^{63} x^i = (x^64 - 1)/(x - 1)` represented as a `Poly65`. -/
def cyclotomicQuot65 : Poly65 :=
  fun i => if i.val < 64 then 1 else 0

/-- **Kernel-Checked (`decide`) Unbounded-Degree Counterexample on `Poly65`:**
`x^64 - 1` has sparsity `2`, `(x - 1) * (∑_{i=0}^{63} x^i) = x^64 - 1`, and the quotient factor
`∑_{i=0}^{63} x^i` has sparsity `64` (showing `BSV '20`'s bounded individual degree hypothesis
`d` is strictly required). -/
theorem x64_minus_one_sparsity_counterexample_decide :
    poly65Sparsity x64MinusOne65 = 2 ∧
    poly65Sparsity cyclotomicQuot65 = 64 ∧
    mulXSubOne65 cyclotomicQuot65 = x64MinusOne65 := by
  decide

/-- Lifted `MvPolynomial (Fin 1) Rat` witness: `X_0^64 - 1 = (X_0 - 1) * ∑_{i<64} X_0^i`, where
`X_0^64 - 1` has support cardinality `2` while the factor `∑_{i<64} X_0^i` has support cardinality
`64` (`> 2`). -/
theorem x64_minus_one_mvPoly_counterexample :
    let x : MvPolynomial (Fin 1) Rat := MvPolynomial.X 0
    let f : MvPolynomial (Fin 1) Rat := x ^ 64 - 1
    let g : MvPolynomial (Fin 1) Rat := ∑ i ∈ Finset.range 64, x ^ i
    f = (x - 1) * g ∧ g ∣ f ∧ f.support.card = 2 ∧ g.support.card = 64 := by
  intro x f g
  have hfac : f = (x - 1) * g := by
    dsimp only [f, g]
    symm
    exact mul_geom_sum x 64
  have hpow_mon : ∀ k : Nat, (x ^ k : MvPolynomial (Fin 1) Rat) =
      MvPolynomial.monomial (Finsupp.single 0 k) (1 : Rat) := by
    intro k
    dsimp only [x]
    rw [MvPolynomial.X_pow_eq_monomial]
  have hf_sup : f.support = {Finsupp.single 0 64, (0 : Fin 1 →₀ Nat)} := by
    dsimp only [f]
    rw [hpow_mon 64, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero']
    have hne : Finsupp.single (0 : Fin 1) 64 ≠ 0 := by
      intro h0
      have := congrArg (fun m : Fin 1 →₀ Nat => m 0) h0
      simp at this
    ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : m = Finsupp.single 0 64
    · subst h1; simp [hne.symm]
    · by_cases h0 : m = 0
      · subst h0; simp [hne]
      · simp [Ne.symm h1, Ne.symm h0]
        exact ⟨h1, h0⟩
  have hg_sup : g.support = (Finset.range 64).image (Finsupp.single (0 : Fin 1)) := by
    dsimp only [g]
    have hsum : ∑ i ∈ Finset.range 64, x ^ i =
        ∑ i ∈ Finset.range 64, MvPolynomial.monomial (Finsupp.single 0 i) (1 : Rat) :=
      Finset.sum_congr rfl fun i _ => hpow_mon i
    rw [hsum]
    ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hm
      by_contra hnot
      apply hm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right_iff]
      intro heq
      exact absurd ⟨i, Finset.mem_range.mp hi, heq⟩ hnot
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        rw [ite_eq_right_iff]
        intro heq
        have := congrArg (fun m : Fin 1 →₀ Nat => m 0) heq
        simp at this
        exact absurd this hne
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  have hcard_f : f.support.card = 2 := by
    rw [hf_sup, Finset.card_pair]
    intro h0
    have := congrArg (fun m : Fin 1 →₀ Nat => m 0) h0
    simp at this
  have hcard_g : g.support.card = 64 := by
    rw [hg_sup, Finset.card_image_of_injective _ (Finsupp.single_injective 0),
      Finset.card_range]
  exact ⟨hfac, ⟨x - 1, by rw [mul_comm, hfac]⟩, hcard_f, hcard_g⟩

end UnboundedDegreeCounterexample

end PNP.BSVNewtonPolytopeFactorSparsityCore
