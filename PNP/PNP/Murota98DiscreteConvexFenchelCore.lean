/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DressWenzel92ValuatedMatroidCore

/-!
# Discrete Convex Analysis (`M`/`M^♮`/`L`/`L^♮`-Convexity) & Integral Fenchel Duality

This module formalizes Kazuo Murota's **Discrete Convex Analysis** on the integer lattice `ℤ^n`,
establishing local-to-global optimality, homogenization equivalences, arbitrary-dimension integral
discrete Fenchel strong duality, valuated matroid intersection duality, and exact sharpness
counterexamples following:

- Kazuo Murota (1996), *"Convexity and Steinitz's Exchange Property"*, *Advances in Mathematics*
  124(2):272–310 (`doi:10.1006/aima.1996.0084`),
- Kazuo Murota (1996), *"Valuated Matroid Intersection I: Optimality Criteria"*, *SIAM Journal on
  Discrete Mathematics* 9(4):545–561 (`doi:10.1137/S0895480195279994`),
- Kazuo Murota (1996), *"Valuated Matroid Intersection II: Algorithms"*, *SIAM Journal on Discrete
  Mathematics* 9(4):562–576 (`doi:10.1137/S0895480195280009`),
- Kazuo Murota (1998), *"Discrete convex analysis"*, *Mathematical Programming* 83(1–3):313–371
  (`doi:10.1007/BF02680565`),
- Kazuo Murota and Akiyoshi Shioura (1999), *"M-Convex Function on Generalized Polymatroid"*,
  *Mathematics of Operations Research* 24(1):95–105 (`doi:10.1287/moor.24.1.95`),
- Kazuo Murota (2003), *"Discrete Convex Analysis"*, SIAM Monographs on Discrete Mathematics and
  Applications (`doi:10.1137/1.9780898718508`).

## Main Results

1. **Discrete Convexity Classes (`Section 1`):**
   - Defines `IsMConvex`, `IsMNatConvex` (Murota–Shioura zero-sum homogenization), `IsLConvex`,
     and `IsLNatConvex` for functions `f : (Fin n → ℤ) → WithTop Γ` over any totally ordered
     abelian group `Γ`.
   - Proves constant-sum hyperplane containment for `M`-convex effective domains
     (`IsMConvex.sum_eq`), `IsMConvex.toMNatConvex`, the 1-clause `M^♮`-exchange property
     (`IsMNatConvex.toExchange`), the valuated-matroid embedding (`valMatToMConvex_isMConvex`),
     `L^♮`-homogenization (`isLNatConvex_iff_lHomogenize_isLConvex`), and `L^♮`-convexity implies
     submodularity and discrete midpoint convexity (`IsLNatConvex.toDiscreteMidpoint`).
2. **Local-Implies-Global Minimality (`Section 2`):**
   - Proves `IsMConvex.locallyOptimal_iff_globallyOptimal`,
     `IsMNatConvex.locallyOptimal_iff_globallyOptimal`, and
     `IsLNatConvex.locallyOptimal_iff_globallyOptimal` unconditionally in arbitrary dimension `n`.
3. **Discrete Fenchel Weak & Arbitrary-Dimension Integral Strong Duality (`Section 3`):**
   - Proves general weak duality (`discrete_fenchel_weak_duality`) over any `Γ`.
   - Proves **Murota's Integral Discrete Fenchel Strong Duality Theorem**
     (`murota_discrete_fenchel_strong_duality_int`, Murota '98 Thm 5.3 / '03 Thm 8.21)
     **unconditionally in arbitrary dimension `n`** for `ℤ`-valued `M^♮`-convex functions `f, h`:
     via exchange-graph triangle inequality, unique-minimum-matching subadditivity, the
     circle-winding chord-cycle decomposition, and finite Bellman–Ford integer potentials, yields
     an explicit integer dual vector `p : Fin n → ℤ` achieving `-f^*(p) - h^*(-p) = f(x*) + h(x*)`.
   - Derives **Murota's Valuated Matroid Intersection Duality**
     (`valuated_matroid_intersection_duality`, Murota '96 Thm 3.1) as a direct corollary.
4. **Sharpness Counterexamples (`Section 4`) & Choice-Free Witnesses (`Section 5`):**
   - Proves `fenchel_non_integral_strict_gap`: dropping `ℤ`-valuedness (`f(x) = x/2`, `h(x) = -x/2`
     on `{0, 1} ⊆ ℤ^1`, both `M^♮`-convex and `L^♮`-convex) yields primal minimum `0` (and rational
     dual `0` at `p = 1/2`), yet every integer dual `p ∈ ℤ` satisfies `-f^*(p) - h^*(-p) ≤ -1/2`,
     creating a strict integral Fenchel duality gap `0 > -1/2`.
   - Proves `fenchel_m_plus_l_unbounded_gap`: even for `ℤ`-valued functions on `ℤ^2`, pairing an
     `M`-convex indicator (`x₀ + x₁ = 1`) with an `L`-convex indicator (`x₀ = x₁`) yields an
     unbounded duality gap (`+∞ > 0`).

## Prior Art Attribution

- Prior Lean 4 formalization work credited: https://github.com/google-deepmind/formal-papers
  (commit `91adefe6`, `DiscreteConvex.lean`, formalizing `M`/`M^♮`-convexity). This module and its
  companion modules extend beyond that baseline with Dress–Wenzel valuated matroids and
  `Dr(3, 7) ⊋ Trop(Gr(3, 7))` / `Dr(4, 8) ⊋ Trop(Gr(4, 8))`, the `ℤ`-valued Fenchel sharpness
  `±x/2` counterexample, existential-demand Fujishige–Yang `GS ↔ M^♮`-concavity, and cross-domain
  synthesis bridges.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.Murota98DiscreteConvexFenchelCore

open scoped BigOperators
open PNP.DressWenzel92ValuatedMatroidCore

/-! ## Section 1: `M`-, `M^♮`-, `L`-, and `L^♮`-Convex Functions on `ℤ^n` -/

section DiscreteConvexClasses

/-- Standard `i`-th unit basis vector `e_i : Fin n → ℤ`. -/
def eVec {n : Nat} (i : Fin n) : Fin n → ℤ :=
  fun k => if k = i then 1 else 0

/-- All-ones vector `𝟏 : Fin n → ℤ`. -/
def allOnes (n : Nat) : Fin n → ℤ :=
  fun _ => 1

/-- Indicator vector `χ_A : Fin n → ℤ` of a finite subset `A : Finset (Fin n)`. -/
def chiVec {n : Nat} (A : Finset (Fin n)) : Fin n → ℤ :=
  fun k => if k ∈ A then 1 else 0

/-- Integer dot product `⟨p, x⟩ = ∑_i p_i * x_i` on `Fin n → ℤ`. -/
def zDot {n : Nat} (p x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, p i * x i

/-- Bilinear pairing `⟨p, x⟩ = ∑_i x_i • p_i` between `p : Fin n → Γ` and `x : Fin n → ℤ`. -/
def linDot {n : Nat} {Γ : Type*} [AddCommGroup Γ] (p : Fin n → Γ) (x : Fin n → ℤ) : Γ :=
  ∑ i : Fin n, x i • p i

/-- Coordinatewise minimum `x ⊓ y` on `Fin n → ℤ`. -/
def zInf {n : Nat} (x y : Fin n → ℤ) : Fin n → ℤ :=
  fun i => min (x i) (y i)

/-- Coordinatewise maximum `x ⊔ y` on `Fin n → ℤ`. -/
def zSup {n : Nat} (x y : Fin n → ℤ) : Fin n → ℤ :=
  fun i => max (x i) (y i)

/-- Coordinatewise floor midpoint `⌊(x + y) / 2⌋` on `Fin n → ℤ`. -/
def zFloorMid {n : Nat} (x y : Fin n → ℤ) : Fin n → ℤ :=
  fun i => (x i + y i) / 2

/-- Coordinatewise ceiling midpoint `⌈(x + y) / 2⌉` on `Fin n → ℤ`. -/
def zCeilMid {n : Nat} (x y : Fin n → ℤ) : Fin n → ℤ :=
  fun i => (x i + y i + 1) / 2

/-- `ℓ₁`-distance `∑_i |x_i - y_i|` between integer vectors `x, y : Fin n → ℤ`. -/
def l1Dist {n : Nat} (x y : Fin n → ℤ) : Nat :=
  ∑ i : Fin n, (x i - y i).natAbs

/-- Positive-part `ℓ₁`-excess `∑_i max(x_i - y_i, 0)` on `Fin n → ℤ`. -/
def posExcess {n : Nat} (x y : Fin n → ℤ) : Nat :=
  ∑ i : Fin n, (max (x i - y i) 0).toNat

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Auxiliary lemma: `a + b ≠ ⊤` in `WithTop Γ` iff both `a ≠ ⊤` and `b ≠ ⊤`. -/
theorem withTop_add_ne_top_iff {a b : WithTop Γ} : a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  cases a <;> cases b <;> simp

/-- Cancellation on the left in `WithTop Γ` when `a ≠ ⊤`. -/
theorem withTop_le_of_add_le_add_left {a b c : WithTop Γ} (ha : a ≠ ⊤)
    (h : a + b ≤ a + c) : b ≤ c := by
  cases a with
  | top => exact (ha rfl).elim
  | coe x =>
    cases c with
    | top => exact le_top
    | coe z =>
      cases b with
      | top =>
        have : (⊤ : WithTop Γ) ≤ ((x + z : Γ) : WithTop Γ) := by
          rw [← WithTop.coe_add] at h
          exact h
        exact (WithTop.coe_ne_top (top_unique this)).elim
      | coe y =>
        rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h
        exact WithTop.coe_le_coe.mpr (le_of_add_le_add_left h)

private theorem withTop_coe_sum {ι : Type*} (s : Finset ι) (f : ι → Γ) :
    ((∑ i ∈ s, f i : Γ) : WithTop Γ) = ∑ i ∈ s, (f i : WithTop Γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add, ih]

private theorem withTop_sum_eq_top_iff {ι : Type*} (s : Finset ι) (f : ι → WithTop Γ) :
    (∑ i ∈ s, f i) = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, WithTop.add_eq_top, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨a, Finset.mem_insert_self a t, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl h
      · exact Or.inr ⟨i, hi', h⟩

/-- **M-Convexity (`IsMConvex`, Murota '96/'98):**
For all `x, y ∈ dom f` and every `i` with `x i > y i`, there exists `j` with `x j < y j` such that
`f(x - e_i + e_j) + f(y + e_i - e_j) ≤ f(x) + f(y)`. -/
def IsMConvex {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) : Prop :=
  ∀ x y : Fin n → ℤ, f x ≠ ⊤ → f y ≠ ⊤ → ∀ i : Fin n, y i < x i →
    ∃ j : Fin n, x j < y j ∧
      f (x - eVec i + eVec j) + f (y + eVec i - eVec j) ≤ f x + f y

/-- Zero-sum homogenization of `f : (Fin n → ℤ) → WithTop Γ` to `Fin (n + 1) → ℤ`:
`mHomogenize f z = f (z_0, ..., z_{n-1})` if `∑_k z_k = 0`, and `⊤` otherwise. -/
def mHomogenize {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (z : Fin (n + 1) → ℤ) : WithTop Γ :=
  if ∑ k : Fin (n + 1), z k = 0 then f (fun i => z i.castSucc) else ⊤

/-- Canonical zero-sum lift `liftZeroSum x : Fin (n + 1) → ℤ` placing `-∑ x` in the last entry. -/
def liftZeroSum {n : Nat} (x : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc x (-(∑ i : Fin n, x i))

/-- Coordinate sum of `liftZeroSum x` is identically `0`. -/
theorem sum_liftZeroSum {n : Nat} (x : Fin n → ℤ) :
    ∑ k : Fin (n + 1), liftZeroSum x k = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [liftZeroSum]

/-- `mHomogenize f (liftZeroSum x) = f x`. -/
theorem mHomogenize_liftZeroSum {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (x : Fin n → ℤ) :
    mHomogenize f (liftZeroSum x) = f x := by
  unfold mHomogenize
  simp only [sum_liftZeroSum, ↓reduceIte]
  congr 1
  funext i
  simp [liftZeroSum]

/-- **`M^♮`-Convexity (`IsMNatConvex`, Murota–Shioura '99 Def. 2.1):**
A function `f : (Fin n → ℤ) → WithTop Γ` is `M^♮`-convex iff its zero-sum homogenization
`mHomogenize f : (Fin (n + 1) → ℤ) → WithTop Γ` is `M`-convex. -/
def IsMNatConvex {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) : Prop :=
  IsMConvex (mHomogenize f)

private theorem sum_eVec {n : Nat} (i : Fin n) : ∑ k : Fin n, eVec i k = 1 := by
  simp [eVec]

private theorem posExcess_step_swap {n : Nat} (x y : Fin n → ℤ) {i j : Fin n}
    (hi : y i < x i) (hj : x j < y j) :
    posExcess (x - eVec i + eVec j) y + 1 = posExcess x y := by
  have hij : i ≠ j := fun h => by subst h; omega
  unfold posExcess
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k => (max (x k - y k) 0).toNat) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun k => (max ((x - eVec i + eVec j) k - y k) 0).toNat) (Finset.mem_univ i)
  have hrest : ∑ k ∈ Finset.univ.erase i, (max ((x - eVec i + eVec j) k - y k) 0).toNat =
      ∑ k ∈ Finset.univ.erase i, (max (x k - y k) 0).toNat := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    by_cases hkj : k = j
    · subst hkj
      simp only [Pi.add_apply, Pi.sub_apply, eVec, hij.symm, ↓reduceIte, sub_zero]
      have h1' : max (x k + 1 - y k) 0 = 0 := max_eq_right (by omega)
      have h2' : max (x k - y k) 0 = 0 := max_eq_right (by omega)
      rw [h1', h2']
    · simp [eVec, hki, hkj]
  have hi_eq : (max ((x - eVec i + eVec j) i - y i) 0).toNat + 1 = (max (x i - y i) 0).toNat := by
    simp only [Pi.add_apply, Pi.sub_apply, eVec, ↓reduceIte, hij, add_zero]
    omega
  omega

/-- **Constant-Sum Hyperplane Theorem (`IsMConvex.sum_eq`, Murota '96):**
Any two points `x, y` in the effective domain of an `M`-convex function have equal coordinate
sum (`∑ k, x k = ∑ k, y k`). -/
theorem IsMConvex.sum_eq {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsMConvex f) {x y : Fin n → ℤ} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) :
    (∑ k : Fin n, x k) = ∑ k : Fin n, y k := by
  have hle : ∀ u v : Fin n → ℤ, f u ≠ ⊤ → f v ≠ ⊤ → (∑ k : Fin n, u k) ≤ ∑ k : Fin n, v k := by
    suffices h : ∀ d : Nat, ∀ u v : Fin n → ℤ, posExcess u v = d →
        f u ≠ ⊤ → f v ≠ ⊤ → (∑ k : Fin n, u k) ≤ ∑ k : Fin n, v k from
      fun u v hu hv => h (posExcess u v) u v rfl hu hv
    intro d
    induction d with
    | zero =>
      intro u v hd0 _ _
      apply Finset.sum_le_sum
      intro k _
      have hk0 : (max (u k - v k) 0).toNat = 0 := by
        have hle' := Finset.single_le_sum (f := fun j => (max (u j - v j) 0).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change _ ≤ posExcess u v at hle'
        omega
      omega
    | succ d ih =>
      intro u v hd hu hv
      have hex : ∃ i : Fin n, v i < u i := by
        by_contra hall
        push Not at hall
        have h0 : posExcess u v = 0 := by
          unfold posExcess
          apply Finset.sum_eq_zero
          intro k _
          have := hall k
          have : max (u k - v k) 0 = 0 := max_eq_right (by omega)
          simp [this]
        omega
      obtain ⟨i, hi⟩ := hex
      obtain ⟨j, hj, hexch⟩ := hf u v hu hv i hi
      have hne_rhs : f u + f v ≠ ⊤ := withTop_add_ne_top_iff.mpr ⟨hu, hv⟩
      have hne_lhs : f (u - eVec i + eVec j) + f (v + eVec i - eVec j) ≠ ⊤ := by
        intro htop; rw [htop] at hexch; exact hne_rhs (top_unique hexch)
      have hu' : f (u - eVec i + eVec j) ≠ ⊤ := (withTop_add_ne_top_iff.mp hne_lhs).1
      have hpos' : posExcess (u - eVec i + eVec j) v = d := by
        have := posExcess_step_swap u v hi hj; omega
      have hsum_eq : ∑ k : Fin n, (u - eVec i + eVec j) k = ∑ k : Fin n, u k := by
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          eVec, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [← hsum_eq]
      exact ih _ v hpos' hu' hv
  exact le_antisymm (hle x y hx hy) (hle y x hy hx)

/-- Every `M`-convex function is `M^♮`-convex (`IsMConvex.toMNatConvex`). -/
theorem IsMConvex.toMNatConvex {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsMConvex f) : IsMNatConvex f := by
  intro x y hx hy i hi
  have hsumx : ∑ k : Fin (n + 1), x k = 0 := by
    by_contra h; simp [mHomogenize, h] at hx
  have hsumy : ∑ k : Fin (n + 1), y k = 0 := by
    by_contra h; simp [mHomogenize, h] at hy
  let x' : Fin n → ℤ := fun k => x k.castSucc
  let y' : Fin n → ℤ := fun k => y k.castSucc
  have hx' : f x' ≠ ⊤ := by simpa [mHomogenize, hsumx, x'] using hx
  have hy' : f y' ≠ ⊤ := by simpa [mHomogenize, hsumy, y'] using hy
  have hsum_eq : ∑ k : Fin n, x' k = ∑ k : Fin n, y' k := hf.sum_eq hx' hy'
  have hlast_eq : x (Fin.last n) = y (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hsumx hsumy
    dsimp only [x', y'] at hsum_eq
    omega
  refine Fin.lastCases ?_ ?_ i hi
  · intro hlt; omega
  · intro i₀ hi₀
    obtain ⟨j₀, hj₀, hswap⟩ := hf x' y' hx' hy' i₀ hi₀
    refine ⟨j₀.castSucc, hj₀, ?_⟩
    have hs1 : ∑ k : Fin (n + 1), (x - eVec i₀.castSucc + eVec j₀.castSucc) k = 0 := by
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_eVec, hsumx]
      ring
    have hs2 : ∑ k : Fin (n + 1), (y + eVec i₀.castSucc - eVec j₀.castSucc) k = 0 := by
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_eVec, hsumy]
      ring
    simp only [mHomogenize, hsumx, hsumy, hs1, hs2, ↓reduceIte]
    have h1 : (fun k : Fin n => (x - eVec i₀.castSucc + eVec j₀.castSucc) k.castSucc) =
        x' - eVec i₀ + eVec j₀ := by funext k; simp [eVec, x']
    have h2 : (fun k : Fin n => (y + eVec i₀.castSucc - eVec j₀.castSucc) k.castSucc) =
        y' + eVec i₀ - eVec j₀ := by funext k; simp [eVec, y']
    rw [h1, h2]
    exact hswap

/-- **Murota–Shioura `M^♮`-Exchange Property (`IsMNatConvex.toExchange`):**
Every `M^♮`-convex function obeys the single-step / swap exchange inequality on `ℤ^n`:
for `x, y ∈ dom f` and `i` with `y i < x i`, either `f(x - e_i) + f(y + e_i) ≤ f(x) + f(y)` or
there exists `j` with `x j < y j` such that `f(x - e_i + e_j) + f(y + e_i - e_j) ≤ f(x) + f(y)`. -/
theorem IsMNatConvex.toExchange {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsMNatConvex f) :
    ∀ x y : Fin n → ℤ, f x ≠ ⊤ → f y ≠ ⊤ → ∀ i : Fin n, y i < x i →
      (f (x - eVec i) + f (y + eVec i) ≤ f x + f y) ∨
      (∃ j : Fin n, x j < y j ∧
        f (x - eVec i + eVec j) + f (y + eVec i - eVec j) ≤ f x + f y) := by
  intro x y hx hy i hi
  have hx' : mHomogenize f (liftZeroSum x) ≠ ⊤ := by rwa [mHomogenize_liftZeroSum]
  have hy' : mHomogenize f (liftZeroSum y) ≠ ⊤ := by rwa [mHomogenize_liftZeroSum]
  have hi' : liftZeroSum y i.castSucc < liftZeroSum x i.castSucc := by simpa [liftZeroSum] using hi
  obtain ⟨j, hj, hexch⟩ := hf (liftZeroSum x) (liftZeroSum y) hx' hy' i.castSucc hi'
  have hsum_step : ∀ a b : Fin (n + 1),
      (∑ k : Fin (n + 1), (liftZeroSum x - eVec a + eVec b) k = 0) ∧
      (∑ k : Fin (n + 1), (liftZeroSum y + eVec a - eVec b) k = 0) := by
    intro a b
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_eVec, sum_liftZeroSum]
    exact ⟨by ring, by ring⟩
  refine Fin.lastCases ?_ ?_ j hj hexch
  · intro _ hexch'
    left
    have hs := hsum_step i.castSucc (Fin.last n)
    simp only [mHomogenize, sum_liftZeroSum, hs.1, hs.2, ↓reduceIte] at hexch'
    have h1 : (fun k : Fin n => (liftZeroSum x - eVec i.castSucc + eVec (Fin.last n)) k.castSucc) =
        x - eVec i := by
      funext k; simp [liftZeroSum, eVec, Fin.castSucc_ne_last]
    have h2 : (fun k : Fin n => (liftZeroSum y + eVec i.castSucc - eVec (Fin.last n)) k.castSucc) =
        y + eVec i := by
      funext k; simp [liftZeroSum, eVec, Fin.castSucc_ne_last]
    have h3 : (fun k : Fin n => liftZeroSum x k.castSucc) = x := by funext k; simp [liftZeroSum]
    have h4 : (fun k : Fin n => liftZeroSum y k.castSucc) = y := by funext k; simp [liftZeroSum]
    rw [h1, h2, h3, h4] at hexch'
    exact hexch'
  · intro j₀ hj₀ hexch'
    right
    have hj₀' : x j₀ < y j₀ := by simpa [liftZeroSum] using hj₀
    refine ⟨j₀, hj₀', ?_⟩
    have hs := hsum_step i.castSucc j₀.castSucc
    simp only [mHomogenize, sum_liftZeroSum, hs.1, hs.2, ↓reduceIte] at hexch'
    have h1 : (fun k : Fin n => (liftZeroSum x - eVec i.castSucc + eVec j₀.castSucc) k.castSucc) =
        x - eVec i + eVec j₀ := by funext k; simp [liftZeroSum, eVec]
    have h2 : (fun k : Fin n => (liftZeroSum y + eVec i.castSucc - eVec j₀.castSucc) k.castSucc) =
        y + eVec i - eVec j₀ := by funext k; simp [liftZeroSum, eVec]
    have h3 : (fun k : Fin n => liftZeroSum x k.castSucc) = x := by funext k; simp [liftZeroSum]
    have h4 : (fun k : Fin n => liftZeroSum y k.castSucc) = y := by funext k; simp [liftZeroSum]
    rw [h1, h2, h3, h4] at hexch'
    exact hexch'

/-- Embedding a `ValuatedMatroid n Γ` as a `{0, 1}`-supported `M`-convex function on `ℤ^n` via
negated basis valuation (`valMatToMConvex M (χ_B) = -M.val B`, `⊤` off `{0, 1}^n`). -/
def valMatToMConvex {n : Nat} (M : ValuatedMatroid n Γ) (x : Fin n → ℤ) : WithTop Γ :=
  if ∀ k : Fin n, x k = 0 ∨ x k = 1 then
    match M.val (Finset.univ.filter fun k => x k = 1) with
    | ⊥ => ⊤
    | WithBot.some v => ((-v : Γ) : WithTop Γ)
  else ⊤

/-- **Valuated Matroids Embed into `M`-Convex Functions (`valMatToMConvex_isMConvex`):**
For every `M : ValuatedMatroid n Γ`, `valMatToMConvex M` is `M`-convex on `ℤ^n`. -/
theorem valMatToMConvex_isMConvex {n : Nat} (M : ValuatedMatroid n Γ) :
    IsMConvex (valMatToMConvex M) := by
  intro x y hx hy i hi
  have hx01 : ∀ k : Fin n, x k = 0 ∨ x k = 1 := by
    by_contra h; simp [valMatToMConvex, h] at hx
  have hy01 : ∀ k : Fin n, y k = 0 ∨ y k = 1 := by
    by_contra h; simp [valMatToMConvex, h] at hy
  let X : Finset (Fin n) := Finset.univ.filter fun k => x k = 1
  let Y : Finset (Fin n) := Finset.univ.filter fun k => y k = 1
  have hXv : M.val X ≠ ⊥ := by
    intro hbot; simp [valMatToMConvex, hx01, X, hbot] at hx
  have hYv : M.val Y ≠ ⊥ := by
    intro hbot; simp [valMatToMConvex, hy01, Y, hbot] at hy
  have hxi1 : x i = 1 := by rcases hx01 i with h | h <;> rcases hy01 i with h' | h' <;> omega
  have hyi0 : y i = 0 := by rcases hx01 i with h | h <;> rcases hy01 i with h' | h' <;> omega
  have hiX : i ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi1⟩
  have hiY : i ∉ Y := fun h => by have := (Finset.mem_filter.mp h).2; omega
  obtain ⟨j, hjY, hjX, hexch⟩ := M.exchange X Y hXv hYv i hiX hiY
  have hyj1 : y j = 1 := (Finset.mem_filter.mp hjY).2
  have hxj0 : x j = 0 := by
    rcases hx01 j with h | h
    · exact h
    · exact (hjX (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)).elim
  have hij : i ≠ j := fun h => by subst h; omega
  refine ⟨j, by omega, ?_⟩
  have hx'01 : ∀ k : Fin n, (x - eVec i + eVec j) k = 0 ∨ (x - eVec i + eVec j) k = 1 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [eVec, hij, hxi1]
    · by_cases hkj : k = j
      · subst hkj; simp [eVec, hki, hxj0]
      · simp [eVec, hki, hkj, hx01 k]
  have hy'01 : ∀ k : Fin n, (y + eVec i - eVec j) k = 0 ∨ (y + eVec i - eVec j) k = 1 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [eVec, hij, hyi0]
    · by_cases hkj : k = j
      · subst hkj; simp [eVec, hki, hyj1]
      · simp [eVec, hki, hkj, hy01 k]
  have hX' : Finset.univ.filter (fun k => (x - eVec i + eVec j) k = 1) = insert j (X.erase i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, X]
    by_cases hki : k = i
    · subst hki; simp [eVec, hij, hxi1]
    · by_cases hkj : k = j
      · subst hkj; simp [eVec, hki, hxj0]
      · simp [eVec, hki, hkj]
  have hY' : Finset.univ.filter (fun k => (y + eVec i - eVec j) k = 1) = insert i (Y.erase j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, Y]
    by_cases hki : k = i
    · subst hki; simp [eVec, hij, hyi0]
    · by_cases hkj : k = j
      · subst hkj; simp [eVec, hki, hyj1]
      · simp [eVec, hki, hkj]
  simp only [valMatToMConvex, hx01, hy01, hx'01, hy'01, forall_const, ↓reduceIte, hX', hY']
  cases h1 : M.val X with
  | bot => exact (hXv h1).elim
  | coe vx =>
    cases h2 : M.val Y with
    | bot => exact (hYv h2).elim
    | coe vy =>
      cases h3 : M.val (insert j (X.erase i)) with
      | bot =>
        rw [h1, h2, h3] at hexch
        have hsum : ((vx + vy : Γ) : WithBot Γ) ≤ ⊥ := by
          rw [← WithBot.coe_add] at hexch
          exact hexch
        exact (WithBot.coe_ne_bot (le_bot_iff.mp hsum)).elim
      | coe vx' =>
        cases h4 : M.val (insert i (Y.erase j)) with
        | bot =>
          rw [h1, h2, h4, WithBot.add_bot] at hexch
          have hsum : ((vx + vy : Γ) : WithBot Γ) ≤ ⊥ := by
            rw [← WithBot.coe_add] at hexch
            exact hexch
          exact (WithBot.coe_ne_bot (le_bot_iff.mp hsum)).elim
        | coe vy' =>
          rw [h1, h2, h3, h4, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hexch
          have hite : ∀ z : Γ, (if ∀ _ : Fin n, True then (z : WithTop Γ) else ⊤) = z :=
            fun _ => by simp
          rw [hite, hite, hite, hite, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
          have : -(vx' + vy') ≤ -(vx + vy) := neg_le_neg hexch
          simpa [neg_add, add_comm] using this

/-- **L-Convexity (`IsLConvex`, Murota '98):**
Submodularity `f(x ⊓ y) + f(x ⊔ y) ≤ f(x) + f(y)` together with discrete linearity along `𝟏`:
`∃ r : Γ, ∀ x, f(x + 𝟏) = f(x) + r`. -/
def IsLConvex {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) : Prop :=
  (∀ x y : Fin n → ℤ, f (zInf x y) + f (zSup x y) ≤ f x + f y) ∧
  (∃ r : Γ, ∀ x : Fin n → ℤ, f (x + allOnes n) = f x + (r : WithTop Γ))

/-- **`L^♮`-Convexity (`IsLNatConvex`, Fujishige–Murota '00 / Murota '03):**
Translation-submodularity: for all `x, y : Fin n → ℤ` and every `α : ℤ` with `0 ≤ α`,
`f((x - α•𝟏) ⊔ y) + f(x ⊓ (y + α•𝟏)) ≤ f(x) + f(y)`. -/
def IsLNatConvex {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) : Prop :=
  ∀ x y : Fin n → ℤ, ∀ α : ℤ, 0 ≤ α →
    f (zSup (fun k => x k - α) y) + f (zInf x (fun k => y k + α)) ≤ f x + f y

/-- Shift-homogenization of `f : (Fin n → ℤ) → WithTop Γ` to `Fin (n + 1) → ℤ`:
`lHomogenize f z = f (z_0 - z_n, ..., z_{n-1} - z_n)`. -/
def lHomogenize {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (z : Fin (n + 1) → ℤ) : WithTop Γ :=
  f (fun i : Fin n => z i.castSucc - z (Fin.last n))

/-- **Fujishige–Murota `L^♮`-Homogenization Equivalence (`isLNatConvex_iff_lHomogenize_isLConvex`):**
`f` is `L^♮`-convex if and only if `lHomogenize f` is `L`-convex (with shift constant `r = 0`). -/
theorem isLNatConvex_iff_lHomogenize_isLConvex {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) :
    IsLNatConvex f ↔ IsLConvex (lHomogenize f) := by
  constructor
  · intro hf
    refine ⟨?_, ⟨0, ?_⟩⟩
    · intro x y
      unfold lHomogenize
      rcases le_total (x (Fin.last n)) (y (Fin.last n)) with hle | hle
      · let α : ℤ := y (Fin.last n) - x (Fin.last n)
        have hα : 0 ≤ α := by omega
        have hsub := hf (fun i => x i.castSucc - x (Fin.last n))
          (fun i => y i.castSucc - y (Fin.last n)) α hα
        have h1 : (fun i : Fin n => zInf x y i.castSucc - zInf x y (Fin.last n)) =
            zInf (fun i => x i.castSucc - x (Fin.last n))
              (fun i => y i.castSucc - y (Fin.last n) + α) := by
          funext i; simp only [zInf, α, min_eq_left hle, min_def]; split_ifs <;> omega
        have h2 : (fun i : Fin n => zSup x y i.castSucc - zSup x y (Fin.last n)) =
            zSup (fun i => x i.castSucc - x (Fin.last n) - α)
              (fun i => y i.castSucc - y (Fin.last n)) := by
          funext i; simp only [zSup, α, max_eq_right hle, max_def]; split_ifs <;> omega
        rw [h1, h2, add_comm (f (zInf _ _))]
        exact hsub
      · let α : ℤ := x (Fin.last n) - y (Fin.last n)
        have hα : 0 ≤ α := by omega
        have hsub := hf (fun i => y i.castSucc - y (Fin.last n))
          (fun i => x i.castSucc - x (Fin.last n)) α hα
        have h1 : (fun i : Fin n => zInf x y i.castSucc - zInf x y (Fin.last n)) =
            zInf (fun i => y i.castSucc - y (Fin.last n))
              (fun i => x i.castSucc - x (Fin.last n) + α) := by
          funext i; simp only [zInf, α, min_eq_right hle, min_def]; split_ifs <;> omega
        have h2 : (fun i : Fin n => zSup x y i.castSucc - zSup x y (Fin.last n)) =
            zSup (fun i => y i.castSucc - y (Fin.last n) - α)
              (fun i => x i.castSucc - x (Fin.last n)) := by
          funext i; simp only [zSup, α, max_eq_left hle, max_def]; split_ifs <;> omega
        rw [h1, h2, add_comm (f (zInf _ _)), add_comm (f (fun i => x i.castSucc - x (Fin.last n)))]
        exact hsub
    · intro x
      unfold lHomogenize
      have h : (fun i : Fin n => (x + allOnes (n + 1)) i.castSucc - (x + allOnes (n + 1)) (Fin.last n)) =
          (fun i : Fin n => x i.castSucc - x (Fin.last n)) := by
        funext i; simp only [Pi.add_apply, allOnes]; ring
      rw [h]
      cases f (fun i : Fin n => x i.castSucc - x (Fin.last n)) <;> simp
  · rintro ⟨hsub, _⟩ x y α hα
    let X : Fin (n + 1) → ℤ := Fin.snoc (fun i => x i - α) (-α)
    let Y : Fin (n + 1) → ℤ := Fin.snoc y 0
    have h := hsub X Y
    unfold lHomogenize at h
    have hX : (fun i : Fin n => X i.castSucc - X (Fin.last n)) = x := by
      funext i; simp [X]
    have hY : (fun i : Fin n => Y i.castSucc - Y (Fin.last n)) = y := by
      funext i; simp [Y]
    have hInf : (fun i : Fin n => zInf X Y i.castSucc - zInf X Y (Fin.last n)) =
        zInf x (fun k => y k + α) := by
      funext i
      simp only [zInf, X, Y, Fin.snoc_castSucc, Fin.snoc_last, min_eq_left (by omega : -α ≤ 0)]
      omega
    have hSup : (fun i : Fin n => zSup X Y i.castSucc - zSup X Y (Fin.last n)) =
        zSup (fun k => x k - α) y := by
      funext i
      simp only [zSup, X, Y, Fin.snoc_castSucc, Fin.snoc_last, max_eq_right (by omega : -α ≤ 0)]
      omega
    rw [hX, hY, hInf, hSup, add_comm (f (zInf _ _))] at h
    exact h

/-- Every `L^♮`-convex function is submodular (`α = 0`). -/
theorem IsLNatConvex.toSubmodular {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsLNatConvex f) (x y : Fin n → ℤ) :
    f (zInf x y) + f (zSup x y) ≤ f x + f y := by
  have h := hf x y 0 le_rfl
  have h1 : zSup (fun k => x k - 0) y = zSup x y := by funext k; simp [zSup]
  have h2 : zInf x (fun k => y k + 0) = zInf x y := by funext k; simp [zInf]
  rw [h1, h2, add_comm (f (zSup x y))] at h
  exact h

/-- **Discrete Midpoint Convexity of `L^♮`-Convex Functions (`IsLNatConvex.toDiscreteMidpoint`):**
Every `L^♮`-convex function satisfies `f(⌈(x + y) / 2⌉) + f(⌊(x + y) / 2⌋) ≤ f(x) + f(y)`. -/
theorem IsLNatConvex.toDiscreteMidpoint {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsLNatConvex f) (x y : Fin n → ℤ) :
    f (zCeilMid x y) + f (zFloorMid x y) ≤ f x + f y := by
  have hordered : ∀ d : Nat, ∀ u v : Fin n → ℤ,
      (∀ k, v k ≤ u k) → (∑ k : Fin n, (u k - v k).toNat) = d →
      f (zCeilMid u v) + f (zFloorMid u v) ≤ f u + f v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u v huv hd
      by_cases hall : ∀ k : Fin n, u k - v k ≤ 1
      · have h1 : zCeilMid u v = u := by
          funext k; have := huv k; have := hall k; simp only [zCeilMid]; omega
        have h2 : zFloorMid u v = v := by
          funext k; have := huv k; have := hall k; simp only [zFloorMid]; omega
        rw [h1, h2]
      · push Not at hall
        obtain ⟨k₀, hk₀⟩ := hall
        let u₁ := zSup (fun k => u k - 1) v
        let v₁ := zInf u (fun k => v k + 1)
        let u₂ := zSup u₁ v₁
        let v₂ := zInf u₁ v₁
        have hstep1 : f u₁ + f v₁ ≤ f u + f v := hf u v 1 (by omega)
        have hstep2 : f v₂ + f u₂ ≤ f u₁ + f v₁ := hf.toSubmodular u₁ v₁
        have hle2 : ∀ k, v₂ k ≤ u₂ k := fun k => by simp only [v₂, u₂, zInf, zSup]; omega
        have hsum_mid : ∀ k, u₂ k + v₂ k = u k + v k := fun k => by
          have := huv k
          simp only [u₂, v₂, u₁, v₁, zSup, zInf]
          omega
        have hceil_eq : zCeilMid u₂ v₂ = zCeilMid u v := by
          funext k; simp only [zCeilMid, hsum_mid k]
        have hfloor_eq : zFloorMid u₂ v₂ = zFloorMid u v := by
          funext k; simp only [zFloorMid, hsum_mid k]
        have hgap_le : ∀ k : Fin n, (u₂ k - v₂ k).toNat ≤ (u k - v k).toNat := fun k => by
          have := huv k
          simp only [u₂, v₂, u₁, v₁, zSup, zInf]
          omega
        have hgap_lt : (u₂ k₀ - v₂ k₀).toNat < (u k₀ - v k₀).toNat := by
          have := huv k₀
          simp only [u₂, v₂, u₁, v₁, zSup, zInf]
          omega
        have hd2_lt : (∑ k : Fin n, (u₂ k - v₂ k).toNat) < d := by
          rw [← hd]
          exact Finset.sum_lt_sum (fun k _ => hgap_le k) ⟨k₀, Finset.mem_univ k₀, hgap_lt⟩
        have hih := ih _ hd2_lt u₂ v₂ hle2 rfl
        rw [hceil_eq, hfloor_eq] at hih
        calc
          f (zCeilMid u v) + f (zFloorMid u v) ≤ f u₂ + f v₂ := hih
          _ = f v₂ + f u₂ := add_comm _ _
          _ ≤ f u₁ + f v₁ := hstep2
          _ ≤ f u + f v := hstep1
  have hsub := hf.toSubmodular x y
  have hsum_xy : ∀ k, zSup x y k + zInf x y k = x k + y k := fun k => by
    simp only [zSup, zInf]; omega
  have h1 : zCeilMid (zSup x y) (zInf x y) = zCeilMid x y := by
    funext k; simp only [zCeilMid, hsum_xy k]
  have h2 : zFloorMid (zSup x y) (zInf x y) = zFloorMid x y := by
    funext k; simp only [zFloorMid, hsum_xy k]
  have hord := hordered _ (zSup x y) (zInf x y) (fun k => by simp only [zSup, zInf]; omega) rfl
  rw [h1, h2] at hord
  exact hord.trans ((add_comm (f (zSup x y)) (f (zInf x y))).le.trans hsub)

/-- Linearly tilted function `tiltFn f p x = f(x) - ⟨p, x⟩` on `ℤ^n`. -/
def tiltFn {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (p : Fin n → Γ) (x : Fin n → ℤ) : WithTop Γ :=
  f x + ((-linDot p x : Γ) : WithTop Γ)

private theorem linDot_add {n : Nat} (p : Fin n → Γ) (x y : Fin n → ℤ) :
    linDot p (x + y) = linDot p x + linDot p y := by
  simp only [linDot, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

private theorem linDot_sub {n : Nat} (p : Fin n → Γ) (x y : Fin n → ℤ) :
    linDot p (x - y) = linDot p x - linDot p y := by
  simp only [linDot, Pi.sub_apply, sub_zsmul, ← sub_eq_add_neg, Finset.sum_sub_distrib]

private theorem linDot_eVec {n : Nat} (p : Fin n → Γ) (i : Fin n) :
    linDot p (eVec i) = p i := by
  simp only [linDot, eVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Linear tilting preserves `M`-convexity (`IsMConvex.tilt`). -/
theorem IsMConvex.tilt {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsMConvex f) (p : Fin n → Γ) : IsMConvex (tiltFn f p) := by
  intro x y hx hy i hi
  have hfx : f x ≠ ⊤ := (withTop_add_ne_top_iff.mp hx).1
  have hfy : f y ≠ ⊤ := (withTop_add_ne_top_iff.mp hy).1
  obtain ⟨j, hj, hexch⟩ := hf x y hfx hfy i hi
  refine ⟨j, hj, ?_⟩
  have hdot : -linDot p (x - eVec i + eVec j) + -linDot p (y + eVec i - eVec j) =
      -linDot p x + -linDot p y := by
    simp only [linDot_add, linDot_sub, linDot_eVec]
    abel
  have hdot' : ((-linDot p (x - eVec i + eVec j) : Γ) : WithTop Γ) +
      ((-linDot p (y + eVec i - eVec j) : Γ) : WithTop Γ) =
      ((-linDot p x : Γ) : WithTop Γ) + ((-linDot p y : Γ) : WithTop Γ) := by
    rw [← WithTop.coe_add, ← WithTop.coe_add, hdot]
  unfold tiltFn
  calc
    (f (x - eVec i + eVec j) + ↑(-linDot p (x - eVec i + eVec j))) +
      (f (y + eVec i - eVec j) + ↑(-linDot p (y + eVec i - eVec j)))
        = (f (x - eVec i + eVec j) + f (y + eVec i - eVec j)) +
          (↑(-linDot p (x - eVec i + eVec j)) + ↑(-linDot p (y + eVec i - eVec j))) := by ac_rfl
    _ ≤ (f x + f y) + (↑(-linDot p x) + ↑(-linDot p y)) := by
          rw [hdot']; exact add_le_add hexch le_rfl
    _ = (f x + ↑(-linDot p x)) + (f y + ↑(-linDot p y)) := by ac_rfl

/-- Linear tilting preserves `M^♮`-convexity (`IsMNatConvex.tilt`). -/
theorem IsMNatConvex.tilt {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsMNatConvex f) (p : Fin n → Γ) : IsMNatConvex (tiltFn f p) := by
  let p' : Fin (n + 1) → Γ := Fin.snoc p 0
  have hhom : mHomogenize (tiltFn f p) = tiltFn (mHomogenize f) p' := by
    funext z
    unfold mHomogenize tiltFn
    by_cases hsum : ∑ k : Fin (n + 1), z k = 0
    · simp only [hsum, ↓reduceIte]
      have hd : linDot p' z = linDot p (fun i => z i.castSucc) := by
        unfold linDot
        rw [Fin.sum_univ_castSucc]
        simp [p']
      rw [hd]
    · simp [hsum]
  unfold IsMNatConvex
  rw [hhom]
  exact IsMConvex.tilt hf p'

end DiscreteConvexClasses

/-! ## Section 2: Local-Implies-Global Minimality (`M`, `M^♮`, `L^♮`) -/

section LocalImpliesGlobal

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Local `M`-minimality at `x`: `f(x) ≠ ⊤` and no single exchange `x - e_i + e_j` decreases `f`. -/
def IsLocallyMMinimal {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (x : Fin n → ℤ) : Prop :=
  f x ≠ ⊤ ∧ ∀ i j : Fin n, f x ≤ f (x - eVec i + eVec j)

/-- Local `M^♮`-minimality at `x`: `f(x) ≠ ⊤` and no unit step `x ± e_i` or swap
`x - e_i + e_j` decreases `f`. -/
def IsLocallyMNatMinimal {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (x : Fin n → ℤ) : Prop :=
  f x ≠ ⊤ ∧
  (∀ i : Fin n, f x ≤ f (x + eVec i)) ∧
  (∀ i : Fin n, f x ≤ f (x - eVec i)) ∧
  (∀ i j : Fin n, f x ≤ f (x - eVec i + eVec j))

/-- Local `L^♮`-minimality at `x`: `f(x) ≠ ⊤` and no `{0, 1}` step `x ± χ_A` decreases `f`. -/
def IsLocallyLNatMinimal {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (x : Fin n → ℤ) : Prop :=
  f x ≠ ⊤ ∧
  (∀ A : Finset (Fin n), f x ≤ f (x + chiVec A)) ∧
  (∀ A : Finset (Fin n), f x ≤ f (x - chiVec A))

/-- Global minimality of `f` at `x` over all of `ℤ^n`. -/
def IsGloballyMinimal {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (x : Fin n → ℤ) : Prop :=
  f x ≠ ⊤ ∧ ∀ y : Fin n → ℤ, f x ≤ f y

/-- **Local-Implies-Global Minimality for `M`-Convex Functions (`IsMConvex.locallyOptimal_iff_globallyOptimal`,
Murota '98 Thm 4.1):**
In any dimension `n`, `x` is a global minimizer of an `M`-convex function `f` iff `f x ≤ f(x - e_i + e_j)`
for all `i, j : Fin n`. -/
theorem IsMConvex.locallyOptimal_iff_globallyOptimal {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsMConvex f) (x : Fin n → ℤ) :
    IsLocallyMMinimal f x ↔ IsGloballyMinimal f x := by
  constructor
  · rintro ⟨hx, hloc⟩
    refine ⟨hx, fun y => ?_⟩
    suffices h : ∀ d : Nat, ∀ z : Fin n → ℤ, posExcess x z = d → f x ≤ f z from
      h (posExcess x y) y rfl
    intro d
    induction d with
    | zero =>
      intro z hd0
      by_cases hz : f z = ⊤
      · rw [hz]; exact le_top
      · have hle : ∀ k : Fin n, x k ≤ z k := by
          intro k
          have hk0 : (max (x k - z k) 0).toNat = 0 := by
            have hle' := Finset.single_le_sum (f := fun j => (max (x j - z j) 0).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            change _ ≤ posExcess x z at hle'
            omega
          omega
        have hsum : ∑ k : Fin n, x k = ∑ k : Fin n, z k := hf.sum_eq hx hz
        have heq : x = z := by
          funext k
          by_contra hne
          have hlt : x k < z k := lt_of_le_of_ne (hle k) hne
          have hsum_lt : ∑ j : Fin n, x j < ∑ j : Fin n, z j :=
            Finset.sum_lt_sum (fun j _ => hle j) ⟨k, Finset.mem_univ k, hlt⟩
          omega
        rw [heq]
    | succ d ih =>
      intro z hzd
      by_cases hz : f z = ⊤
      · rw [hz]; exact le_top
      · have hex : ∃ i : Fin n, z i < x i := by
          by_contra hall
          push Not at hall
          have h0 : posExcess x z = 0 := by
            unfold posExcess
            apply Finset.sum_eq_zero
            intro k _
            have := hall k
            have : max (x k - z k) 0 = 0 := max_eq_right (by omega)
            simp [this]
          omega
        obtain ⟨i, hi⟩ := hex
        obtain ⟨j, hj, hexch⟩ := hf x z hx hz i hi
        have h1 : f x ≤ f (x - eVec i + eVec j) := hloc i j
        have hpos' : posExcess x (z + eVec i - eVec j) = d := by
          have hij : i ≠ j := fun h => by subst h; omega
          have hstep : posExcess x (z + eVec i - eVec j) + 1 = posExcess x z := by
            unfold posExcess
            have ha := Finset.add_sum_erase Finset.univ
              (fun k => (max (x k - z k) 0).toNat) (Finset.mem_univ i)
            have hb := Finset.add_sum_erase Finset.univ
              (fun k => (max (x k - (z + eVec i - eVec j) k) 0).toNat) (Finset.mem_univ i)
            have hrest : ∑ k ∈ Finset.univ.erase i, (max (x k - (z + eVec i - eVec j) k) 0).toNat =
                ∑ k ∈ Finset.univ.erase i, (max (x k - z k) 0).toNat := by
              apply Finset.sum_congr rfl
              intro k hk
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              by_cases hkj : k = j
              · subst hkj
                simp only [Pi.add_apply, Pi.sub_apply, eVec, hij.symm, ↓reduceIte, add_zero]
                have h1' : max (x k - (z k - 1)) 0 = 0 := max_eq_right (by omega)
                have h2' : max (x k - z k) 0 = 0 := max_eq_right (by omega)
                rw [h1', h2']
              · simp [eVec, hki, hkj]
            have hi_eq : (max (x i - (z + eVec i - eVec j) i) 0).toNat + 1 =
                (max (x i - z i) 0).toNat := by
              simp only [Pi.add_apply, Pi.sub_apply, eVec, ↓reduceIte, hij, sub_zero]
              omega
            omega
          omega
        have h2 : f x ≤ f (z + eVec i - eVec j) := ih _ hpos'
        exact withTop_le_of_add_le_add_left hx ((add_le_add h1 h2).trans hexch)
  · rintro ⟨hx, hglob⟩
    exact ⟨hx, fun i j => hglob (x - eVec i + eVec j)⟩

/-- **Local-Implies-Global Minimality for `M^♮`-Convex Functions
(`IsMNatConvex.locallyOptimal_iff_globallyOptimal`, Murota–Shioura '99):**
In any dimension `n`, `x` is a global minimizer of an `M^♮`-convex function `f` iff
`f x ≤ f(x + e_i)`, `f x ≤ f(x - e_i)`, and `f x ≤ f(x - e_i + e_j)` for all `i, j : Fin n`. -/
theorem IsMNatConvex.locallyOptimal_iff_globallyOptimal {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsMNatConvex f) (x : Fin n → ℤ) :
    IsLocallyMNatMinimal f x ↔ IsGloballyMinimal f x := by
  constructor
  · rintro ⟨hx, hplus, hminus, hswap⟩
    have hloc_hom : IsLocallyMMinimal (mHomogenize f) (liftZeroSum x) := by
      refine ⟨by rwa [mHomogenize_liftZeroSum], fun i j => ?_⟩
      rw [mHomogenize_liftZeroSum]
      have hsum : ∑ k : Fin (n + 1), (liftZeroSum x - eVec i + eVec j) k = 0 := by
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          sum_eVec, sum_liftZeroSum]
        ring
      simp only [mHomogenize, hsum, ↓reduceIte]
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · have h : (fun k : Fin n => (liftZeroSum x - eVec (Fin.last n) + eVec (Fin.last n)) k.castSucc) = x := by
            funext k; simp [liftZeroSum]
          rw [h]
        · intro j₀
          have h : (fun k : Fin n => (liftZeroSum x - eVec (Fin.last n) + eVec j₀.castSucc) k.castSucc) =
              x + eVec j₀ := by
            funext k; simp [liftZeroSum, eVec, Fin.castSucc_ne_last]
          rw [h]; exact hplus j₀
      · intro i₀
        refine Fin.lastCases ?_ ?_ j
        · have h : (fun k : Fin n => (liftZeroSum x - eVec i₀.castSucc + eVec (Fin.last n)) k.castSucc) =
              x - eVec i₀ := by
            funext k; simp [liftZeroSum, eVec, Fin.castSucc_ne_last]
          rw [h]; exact hminus i₀
        · intro j₀
          have h : (fun k : Fin n => (liftZeroSum x - eVec i₀.castSucc + eVec j₀.castSucc) k.castSucc) =
              x - eVec i₀ + eVec j₀ := by
            funext k; simp [liftZeroSum, eVec]
          rw [h]; exact hswap i₀ j₀
    have hglob_hom := (IsMConvex.locallyOptimal_iff_globallyOptimal hf (liftZeroSum x)).mp hloc_hom
    refine ⟨hx, fun y => ?_⟩
    have := hglob_hom.2 (liftZeroSum y)
    rwa [mHomogenize_liftZeroSum, mHomogenize_liftZeroSum] at this
  · rintro ⟨hx, hglob⟩
    exact ⟨hx, fun i => hglob _, fun i => hglob _, fun i j => hglob _⟩

/-- **Local-Implies-Global Minimality for `L^♮`-Convex Functions
(`IsLNatConvex.locallyOptimal_iff_globallyOptimal`, Murota '03 Thm 7.14):**
In any dimension `n`, `x` is a global minimizer of an `L^♮`-convex function `f` iff
`f x ≤ f(x + χ_A)` and `f x ≤ f(x - χ_A)` for every subset `A : Finset (Fin n)`. -/
theorem IsLNatConvex.locallyOptimal_iff_globallyOptimal {n : Nat} {f : (Fin n → ℤ) → WithTop Γ}
    (hf : IsLNatConvex f) (x : Fin n → ℤ) :
    IsLocallyLNatMinimal f x ↔ IsGloballyMinimal f x := by
  constructor
  · rintro ⟨hx, hplus, hminus⟩
    have hge : ∀ d : Nat, ∀ z : Fin n → ℤ, (∀ k, x k ≤ z k) →
        (∑ k : Fin n, (z k - x k).toNat) = d → f x ≤ f z := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro z hxz hd
        by_cases hall : ∀ k : Fin n, z k - x k ≤ 1
        · let A : Finset (Fin n) := Finset.univ.filter fun k => z k = x k + 1
          have heq : z = x + chiVec A := by
            funext k
            have := hxz k; have := hall k
            simp only [Pi.add_apply, chiVec, A, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> omega
          rw [heq]; exact hplus A
        · push Not at hall
          obtain ⟨k₀, hk₀⟩ := hall
          let u := zCeilMid x z
          let v := zFloorMid x z
          have hmid : f u + f v ≤ f x + f z := hf.toDiscreteMidpoint x z
          have hxu : ∀ k, x k ≤ u k := fun k => by have := hxz k; simp only [u, zCeilMid]; omega
          have hxv : ∀ k, x k ≤ v k := fun k => by have := hxz k; simp only [v, zFloorMid]; omega
          have hu_lt : (∑ k : Fin n, (u k - x k).toNat) < d := by
            rw [← hd]
            apply Finset.sum_lt_sum
            · intro k _; have := hxz k; simp only [u, zCeilMid]; omega
            · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩; simp only [u, zCeilMid]; omega
          have hv_lt : (∑ k : Fin n, (v k - x k).toNat) < d := by
            rw [← hd]
            apply Finset.sum_lt_sum
            · intro k _; have := hxz k; simp only [v, zFloorMid]; omega
            · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩; simp only [v, zFloorMid]; omega
          have hfu : f x ≤ f u := ih _ hu_lt u hxu rfl
          have hfv : f x ≤ f v := ih _ hv_lt v hxv rfl
          exact withTop_le_of_add_le_add_left hx ((add_le_add hfu hfv).trans hmid)
    have hle : ∀ d : Nat, ∀ z : Fin n → ℤ, (∀ k, z k ≤ x k) →
        (∑ k : Fin n, (x k - z k).toNat) = d → f x ≤ f z := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro z hzx hd
        by_cases hall : ∀ k : Fin n, x k - z k ≤ 1
        · let A : Finset (Fin n) := Finset.univ.filter fun k => z k = x k - 1
          have heq : z = x - chiVec A := by
            funext k
            have := hzx k; have := hall k
            simp only [Pi.sub_apply, chiVec, A, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> omega
          rw [heq]; exact hminus A
        · push Not at hall
          obtain ⟨k₀, hk₀⟩ := hall
          let u := zCeilMid x z
          let v := zFloorMid x z
          have hmid : f u + f v ≤ f x + f z := hf.toDiscreteMidpoint x z
          have hux : ∀ k, u k ≤ x k := fun k => by have := hzx k; simp only [u, zCeilMid]; omega
          have hvx : ∀ k, v k ≤ x k := fun k => by have := hzx k; simp only [v, zFloorMid]; omega
          have hu_lt : (∑ k : Fin n, (x k - u k).toNat) < d := by
            rw [← hd]
            apply Finset.sum_lt_sum
            · intro k _; have := hzx k; simp only [u, zCeilMid]; omega
            · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩; simp only [u, zCeilMid]; omega
          have hv_lt : (∑ k : Fin n, (x k - v k).toNat) < d := by
            rw [← hd]
            apply Finset.sum_lt_sum
            · intro k _; have := hzx k; simp only [v, zFloorMid]; omega
            · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩; simp only [v, zFloorMid]; omega
          have hfu : f x ≤ f u := ih _ hu_lt u hux rfl
          have hfv : f x ≤ f v := ih _ hv_lt v hvx rfl
          exact withTop_le_of_add_le_add_left hx ((add_le_add hfu hfv).trans hmid)
    refine ⟨hx, fun y => ?_⟩
    have hsub := hf.toSubmodular x y
    have h1 : f x ≤ f (zInf x y) := hle _ (zInf x y) (fun k => min_le_left _ _) rfl
    have h2 : f x ≤ f (zSup x y) := hge _ (zSup x y) (fun k => le_max_left _ _) rfl
    exact withTop_le_of_add_le_add_left hx ((add_le_add h1 h2).trans hsub)
  · rintro ⟨hx, hglob⟩
    exact ⟨hx, fun A => hglob _, fun A => hglob _⟩

end LocalImpliesGlobal

/-! ## Section 3: Discrete Fenchel Weak & Arbitrary-Dimension Integral Strong Duality -/

section DiscreteFenchelDuality

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Upper bound predicate for the Legendre–Fenchel conjugate: `FenchelConjLE f p c` expresses
`f^*(p) = sup_{x ∈ ℤ^n} (⟨p, x⟩ - f(x)) ≤ c`. -/
def FenchelConjLE {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (p : Fin n → Γ) (c : Γ) : Prop :=
  ∀ x : Fin n → ℤ, ∀ v : Γ, f x = ↑v → linDot p x - v ≤ c

/-- Exact attained value predicate for the Legendre–Fenchel conjugate: `FenchelConjEq f p c`
expresses `f^*(p) = c` with attainment at some `x ∈ dom f`. -/
def FenchelConjEq {n : Nat} (f : (Fin n → ℤ) → WithTop Γ) (p : Fin n → Γ) (c : Γ) : Prop :=
  FenchelConjLE f p c ∧ ∃ x : Fin n → ℤ, ∃ v : Γ, f x = ↑v ∧ linDot p x - v = c

/-- **Discrete Fenchel Weak Duality (`discrete_fenchel_weak_duality`):**
For arbitrary functions `f, h : (Fin n → ℤ) → WithTop Γ`, any dual vector `p : Fin n → Γ`, any
upper bounds `f^*(p) ≤ a` and `h^*(-p) ≤ b`, and every `x ∈ dom f ∩ dom h`,
`-a - b ≤ f(x) + h(x)`. -/
theorem discrete_fenchel_weak_duality {n : Nat}
    (f h : (Fin n → ℤ) → WithTop Γ) (p : Fin n → Γ) (a b : Γ)
    (ha : FenchelConjLE f p a) (hb : FenchelConjLE h (fun i => -p i) b)
    (x : Fin n → ℤ) (fx hx : Γ) (hfx : f x = ↑fx) (hhx : h x = ↑hx) :
    -a - b ≤ fx + hx := by
  have h1 : linDot p x - fx ≤ a := ha x fx hfx
  have h2 : linDot (fun i => -p i) x - hx ≤ b := hb x hx hhx
  have hneg : linDot (fun i => -p i) x = -linDot p x := by
    simp only [linDot, smul_neg, Finset.sum_neg_distrib]
  rw [hneg] at h2
  have hsum : (linDot p x - fx) + (-linDot p x - hx) ≤ a + b := add_le_add h1 h2
  have hsimp : (linDot p x - fx) + (-linDot p x - hx) = -(fx + hx) := by abel
  rw [hsimp] at hsum
  have hneg_le : -(a + b) ≤ -(-(fx + hx)) := neg_le_neg hsum
  have hl : -(a + b) = -a - b := by abel
  rw [hl, neg_neg] at hneg_le
  exact hneg_le

/-! ### Helper 1: Exchange-Graph Weights & Triangle Inequality -/

/-- Relative exchange weight `exWeight f x u v := f(x - e_u + e_v) - f(x)` for `M`-convex `f`
at base point `x` with `f x = ↑fx` (values in `WithTop ℤ`). -/
def exWeight {m : Nat} (f : (Fin m → ℤ) → WithTop ℤ) (x : Fin m → ℤ) (fx : ℤ)
    (u v : Fin m) : WithTop ℤ :=
  match f (x - eVec u + eVec v) with
  | ⊤ => ⊤
  | WithTop.some w => ((w - fx : ℤ) : WithTop ℤ)

private theorem exWeight_self {m : Nat} (f : (Fin m → ℤ) → WithTop ℤ) (x : Fin m → ℤ) (fx : ℤ)
    (hfx : f x = ↑fx) (u : Fin m) : exWeight f x fx u u = 0 := by
  have h : x - eVec u + eVec u = x := by funext k; simp
  simp [exWeight, h, hfx]

private theorem exWeight_eq_coe_iff {m : Nat} (f : (Fin m → ℤ) → WithTop ℤ) (x : Fin m → ℤ)
    (fx : ℤ) (u v : Fin m) (c : ℤ) :
    exWeight f x fx u v = ↑c ↔ f (x - eVec u + eVec v) = ↑(fx + c) := by
  unfold exWeight
  cases h : f (x - eVec u + eVec v) with
  | top =>
    simp only [WithTop.top_ne_coe, false_iff]
  | coe w =>
    simp only [WithTop.coe_eq_coe]
    constructor <;> intro heq <;> omega

private theorem exWeight_add_fx {m : Nat} (f : (Fin m → ℤ) → WithTop ℤ) (x : Fin m → ℤ)
    (fx : ℤ) (u v : Fin m) :
    exWeight f x fx u v + (fx : WithTop ℤ) = f (x - eVec u + eVec v) := by
  unfold exWeight
  cases f (x - eVec u + eVec v) with
  | top => simp
  | coe w =>
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]
    omega

/-- **Exchange-Graph Triangle Inequality (`exWeight_triangle`):**
For any `M`-convex `f : (Fin m → ℤ) → WithTop ℤ` and `x` with `f x = ↑fx`,
`exWeight f x fx u w ≤ exWeight f x fx u v + exWeight f x fx v w`. -/
theorem exWeight_triangle {m : Nat} {f : (Fin m → ℤ) → WithTop ℤ}
    (hf : IsMConvex f) {x : Fin m → ℤ} {fx : ℤ} (hfx : f x = ↑fx) (u v w : Fin m) :
    exWeight f x fx u w ≤ exWeight f x fx u v + exWeight f x fx v w := by
  by_cases huv : u = v
  · subst huv; rw [exWeight_self f x fx hfx u, zero_add]
  by_cases hvw : v = w
  · subst hvw; rw [exWeight_self f x fx hfx v, add_zero]
  by_cases huw : u = w
  · subst huw
    rw [exWeight_self f x fx hfx u]
    cases h1 : f (x - eVec u + eVec v) with
    | top => simp [exWeight, h1]
    | coe c1 =>
      cases h2 : f (x - eVec v + eVec u) with
      | top => simp [exWeight, h2]
      | coe c2 =>
        have ha : f (x - eVec u + eVec v) ≠ ⊤ := by simp [h1]
        have hb : f (x - eVec v + eVec u) ≠ ⊤ := by simp [h2]
        have hvu : v ≠ u := Ne.symm huv
        have hlt : (x - eVec v + eVec u) v < (x - eVec u + eVec v) v := by
          simp [eVec, hvu]; omega
        obtain ⟨j, hj, hexch⟩ := hf _ _ ha hb v hlt
        have hju : j = u := by
          by_contra hne
          have hjv : j ≠ v := fun h => by subst h; omega
          simp only [Pi.add_apply, Pi.sub_apply, eVec, hne, hjv, ↓reduceIte] at hj
          omega
        rw [hju] at hexch
        have h3 : (x - eVec u + eVec v) - eVec v + eVec u = x := by
          funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
        have h4 : (x - eVec v + eVec u) + eVec v - eVec u = x := by
          funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [h3, h4, hfx, h1, h2, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hexch
        simp only [exWeight, h1, h2]
        rw [← WithTop.coe_zero, ← WithTop.coe_add, WithTop.coe_le_coe]
        omega
  · cases h1 : f (x - eVec u + eVec v) with
    | top => simp [exWeight, h1]
    | coe c1 =>
      cases h2 : f (x - eVec v + eVec w) with
      | top => simp [exWeight, h2]
      | coe c2 =>
        have ha : f (x - eVec u + eVec v) ≠ ⊤ := by simp [h1]
        have hb : f (x - eVec v + eVec w) ≠ ⊤ := by simp [h2]
        have hvu : v ≠ u := Ne.symm huv
        have hlt : (x - eVec v + eVec w) v < (x - eVec u + eVec v) v := by
          simp [eVec, hvw, hvu]; omega
        obtain ⟨j, hj, hexch⟩ := hf _ _ ha hb v hlt
        have hj_cases : j = u ∨ j = w := by
          by_contra hneither
          push Not at hneither
          have hjv : j ≠ v := fun h => by subst h; omega
          simp only [Pi.add_apply, Pi.sub_apply, eVec, hneither.1, hneither.2, hjv, ↓reduceIte] at hj
          omega
        have h_ineq : f x + f (x - eVec u + eVec w) ≤ f (x - eVec u + eVec v) + f (x - eVec v + eVec w) := by
          rcases hj_cases with hju | hjw
          · rw [hju] at hexch
            have h3 : (x - eVec u + eVec v) - eVec v + eVec u = x := by
              funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
            have h4 : (x - eVec v + eVec w) + eVec v - eVec u = x - eVec u + eVec w := by
              funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
            rwa [h3, h4] at hexch
          · rw [hjw] at hexch
            have h3 : (x - eVec u + eVec v) - eVec v + eVec w = x - eVec u + eVec w := by
              funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
            have h4 : (x - eVec v + eVec w) + eVec v - eVec w = x := by
              funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
            rw [h3, h4, add_comm] at hexch
            exact hexch
        rw [hfx, h1, h2] at h_ineq
        cases h3 : f (x - eVec u + eVec w) with
        | top =>
          rw [h3, WithTop.add_top, ← WithTop.coe_add] at h_ineq
          exact (WithTop.coe_ne_top (top_unique h_ineq)).elim
        | coe c3 =>
          rw [h3, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h_ineq
          simp only [exWeight, h1, h2, h3]
          rw [← WithTop.coe_add, WithTop.coe_le_coe]
          omega

/-! ### Helper 2 & 3: Matching Lower Bound & Unique-Min-Matching Subadditivity -/

private def sumVec {m k : Nat} (u : Fin k → Fin m) : Fin m → ℤ :=
  fun r => ∑ t : Fin k, eVec (u t) r

private theorem sumVec_apply_of_inj {m k : Nat} {u : Fin k → Fin m} (hu : Function.Injective u)
    (r : Fin m) : sumVec u r = if ∃ t : Fin k, u t = r then 1 else 0 := by
  unfold sumVec
  by_cases h : ∃ t : Fin k, u t = r
  · obtain ⟨t₀, ht₀⟩ := h
    have hex : ∃ t : Fin k, u t = r := ⟨t₀, ht₀⟩
    simp only [hex, ↓reduceIte]
    rw [Finset.sum_eq_single t₀]
    · simp [eVec, ht₀]
    · intro t _ htt
      have hne : r ≠ u t := fun heq => htt (hu (heq.symm.trans ht₀.symm))
      simp [eVec, hne]
    · intro hm; exact (hm (Finset.mem_univ t₀)).elim
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro t _
    have hne : r ≠ u t := fun heq => h ⟨t, heq.symm⟩
    simp [eVec, hne]

private theorem sumVec_succ {m k : Nat} (u : Fin (k + 1) → Fin m) :
    sumVec u = sumVec (fun t : Fin k => u t.castSucc) + eVec (u (Fin.last k)) := by
  funext r
  simp only [sumVec, Pi.add_apply, Fin.sum_univ_castSucc]

private theorem sumVec_perm_eq {m k : Nat} (u : Fin k → Fin m) (π : Equiv.Perm (Fin k)) :
    sumVec (u ∘ π) = sumVec u := by
  funext r
  simp only [sumVec, Function.comp_apply]
  exact Equiv.sum_comp π (fun t => eVec (u t) r)

private def finInsertAt {k : Nat} (s : Fin (k + 1)) : Fin k ↪ Fin (k + 1) :=
  ⟨s.succAbove, s.succAbove_right_injective⟩

private theorem sumVec_succAbove {m k : Nat} (u : Fin (k + 1) → Fin m) (s : Fin (k + 1)) :
    sumVec u = sumVec (fun t : Fin k => u (s.succAbove t)) + eVec (u s) := by
  funext r
  simp only [sumVec, Pi.add_apply]
  rw [Fin.sum_univ_succAbove _ s, add_comm]

private theorem matching_lower_bound {m : Nat} {f : (Fin m → ℤ) → WithTop ℤ}
    (hf : IsMConvex f) {x : Fin m → ℤ} {fx : ℤ} (hfx : f x = ↑fx) :
    ∀ k : Nat, ∀ (u v : Fin k → Fin m),
      Function.Injective u → Function.Injective v → (∀ a b, u a ≠ v b) →
      ∀ val : ℤ, f (x - sumVec u + sumVec v) = ↑val →
      ∃ π : Equiv.Perm (Fin k),
        (∑ t : Fin k, exWeight f x fx (u t) (v (π t))) ≤ ((val - fx : ℤ) : WithTop ℤ) := by
  intro k
  induction k with
  | zero =>
    intro u v _ _ _ val hval
    have h0 : x - sumVec u + sumVec v = x := by funext r; simp [sumVec]
    rw [h0, hfx, WithTop.coe_eq_coe] at hval
    refine ⟨1, ?_⟩
    simp [hval]
  | succ k ih =>
    intro u v hu hv hdisj val hval
    let y : Fin m → ℤ := x - sumVec u + sumVec v
    have hyne : f y ≠ ⊤ := by simp [y, hval]
    have hxne : f x ≠ ⊤ := by simp [hfx]
    have hv0_lt : x (v 0) < y (v 0) := by
      simp only [y, Pi.add_apply, Pi.sub_apply, sumVec_apply_of_inj hu, sumVec_apply_of_inj hv]
      have h1 : ¬ ∃ t, u t = v 0 := fun ⟨t, ht⟩ => hdisj t 0 ht
      have h2 : ∃ t, v t = v 0 := ⟨0, rfl⟩
      simp [h1, h2]
    obtain ⟨r, hr_lt, hexch⟩ := hf y x hyne hxne (v 0) hv0_lt
    have hr_in_u : ∃ s : Fin (k + 1), u s = r := by
      by_contra hno
      simp only [y, Pi.add_apply, Pi.sub_apply, sumVec_apply_of_inj hu, sumVec_apply_of_inj hv,
        hno, ↓reduceIte, sub_zero] at hr_lt
      split_ifs at hr_lt <;> omega
    obtain ⟨s, rfl⟩ := hr_in_u
    let u' : Fin k → Fin m := fun t => u (s.succAbove t)
    let v' : Fin k → Fin m := fun t => v t.succ
    have hy' : y - eVec (v 0) + eVec (u s) = x - sumVec u' + sumVec v' := by
      have hsu := sumVec_succAbove u s
      have hsv := sumVec_succAbove v 0
      funext r
      have h1 := congrFun hsu r
      have h2 := congrFun hsv r
      simp only [y, u', v', Pi.add_apply, Pi.sub_apply, Fin.succAbove_zero] at h1 h2 ⊢
      linarith
    have hx' : x + eVec (v 0) - eVec (u s) = x - eVec (u s) + eVec (v 0) := by
      funext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hy', hx', hval, hfx] at hexch
    cases hfy' : f (x - sumVec u' + sumVec v') with
    | top =>
      rw [hfy', WithTop.top_add, ← WithTop.coe_add] at hexch
      exact (WithTop.coe_ne_top (top_unique hexch)).elim
    | coe val' =>
      cases hfw : f (x - eVec (u s) + eVec (v 0)) with
      | top =>
        rw [hfw, WithTop.add_top, ← WithTop.coe_add] at hexch
        exact (WithTop.coe_ne_top (top_unique hexch)).elim
      | coe w0 =>
        rw [hfy', hfw, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hexch
        have hu' : Function.Injective u' := hu.comp s.succAbove_right_injective
        have hv' : Function.Injective v' := hv.comp (Fin.succ_injective k)
        have hdisj' : ∀ a b, u' a ≠ v' b := fun a b => hdisj _ _
        obtain ⟨π', hπ'⟩ := ih u' v' hu' hv' hdisj' val' hfy'
        -- Build `π : Equiv.Perm (Fin (k + 1))` mapping `s ↦ 0` and `s.succAbove t ↦ (π' t).succ`.
        let e1 : Fin (k + 1) ≃ Option (Fin k) := (finSuccEquiv' s)
        let e2 : Option (Fin k) ≃ Option (Fin k) := Equiv.optionCongr π'
        let e3 : Option (Fin k) ≃ Fin (k + 1) := (finSuccEquiv' (0 : Fin (k + 1))).symm
        let π : Equiv.Perm (Fin (k + 1)) := e1.trans (e2.trans e3)
        have hπs : π s = 0 := by simp [π, e1, e2, e3]
        have hπabove : ∀ t : Fin k, π (s.succAbove t) = (π' t).succ := by
          intro t
          simp [π, e1, e2, e3, Fin.succAbove_zero]
        refine ⟨π, ?_⟩
        rw [Fin.sum_univ_succAbove _ s, hπs]
        have hsum_eq : ∑ t : Fin k, exWeight f x fx (u (s.succAbove t)) (v (π (s.succAbove t))) =
            ∑ t : Fin k, exWeight f x fx (u' t) (v' (π' t)) := by
          apply Finset.sum_congr rfl
          intro t _; simp [u', v', hπabove t]
        rw [hsum_eq]
        have hw0_eq : exWeight f x fx (u s) (v 0) = ((w0 - fx : ℤ) : WithTop ℤ) := by
          simp [exWeight, hfw]
        rw [hw0_eq]
        calc
          ((w0 - fx : ℤ) : WithTop ℤ) + ∑ t : Fin k, exWeight f x fx (u' t) (v' (π' t))
              ≤ ((w0 - fx : ℤ) : WithTop ℤ) + ((val' - fx : ℤ) : WithTop ℤ) :=
                add_le_add le_rfl hπ'
          _ = (((w0 - fx) + (val' - fx) : ℤ) : WithTop ℤ) := (WithTop.coe_add _ _).symm
          _ ≤ ((val - fx : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)

private theorem finSuccEquiv'_last_castSucc {k : Nat} (t : Fin k) :
    finSuccEquiv' (Fin.last k) t.castSucc = some t := by
  rw [← Fin.succAbove_last]
  exact finSuccEquiv'_succAbove (Fin.last k) t

private theorem finSuccEquiv'_last_symm_some {k : Nat} (t : Fin k) :
    (finSuccEquiv' (Fin.last k)).symm (some t) = t.castSucc := by
  rw [← finSuccEquiv'_last_castSucc t, Equiv.symm_apply_apply]

private theorem unique_min_matching_subadd {m : Nat} {f : (Fin m → ℤ) → WithTop ℤ}
    (hf : IsMConvex f) {x : Fin m → ℤ} {fx : ℤ} (hfx : f x = ↑fx) :
    ∀ k : Nat, ∀ (u v : Fin k → Fin m),
      Function.Injective u → Function.Injective v → (∀ a b, u a ≠ v b) →
      (∀ t : Fin k, exWeight f x fx (u t) (v t) ≠ ⊤) →
      (∀ π : Equiv.Perm (Fin k), π ≠ 1 →
        (∑ t : Fin k, exWeight f x fx (u t) (v t)) <
        (∑ t : Fin k, exWeight f x fx (u t) (v (π t)))) →
      f (x - sumVec u + sumVec v) ≤ (fx : WithTop ℤ) + ∑ t : Fin k, exWeight f x fx (u t) (v t) := by
  intro k
  induction k with
  | zero =>
    intro u v _ _ _ _ _
    have h0 : x - sumVec u + sumVec v = x := by funext r; simp [sumVec]
    rw [h0, hfx]; simp
  | succ k ih =>
    intro u v hu hv hdisj hfin huniq
    let u' : Fin k → Fin m := fun t => u t.castSucc
    let v' : Fin k → Fin m := fun t => v t.castSucc
    have hu' : Function.Injective u' := hu.comp (Fin.castSucc_injective k)
    have hv' : Function.Injective v' := hv.comp (Fin.castSucc_injective k)
    have hdisj' : ∀ a b, u' a ≠ v' b := fun a b => hdisj _ _
    have hfin' : ∀ t : Fin k, exWeight f x fx (u' t) (v' t) ≠ ⊤ := fun t => hfin t.castSucc
    have huniq' : ∀ π' : Equiv.Perm (Fin k), π' ≠ 1 →
        (∑ t : Fin k, exWeight f x fx (u' t) (v' t)) <
        (∑ t : Fin k, exWeight f x fx (u' t) (v' (π' t))) := by
      intro π' hne
      let e := finSuccEquiv' (Fin.last k)
      let π : Equiv.Perm (Fin (k + 1)) := e.trans ((Equiv.optionCongr π').trans e.symm)
      have hπlast : π (Fin.last k) = Fin.last k := by simp [π, e]
      have hπcast : ∀ t : Fin k, π t.castSucc = (π' t).castSucc := by
        intro t
        simp only [π, e, Equiv.trans_apply, finSuccEquiv'_last_castSucc, Equiv.optionCongr_apply,
          Option.map_some, finSuccEquiv'_last_symm_some]
      have hπne : π ≠ 1 := by
        intro h1
        apply hne
        ext t
        have := congrFun (congrArg DFunLike.coe h1) t.castSucc
        rw [hπcast t] at this
        exact congrArg Fin.val (Fin.castSucc_injective k this)
      have hlt := huniq π hπne
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hπlast] at hlt
      have heq1 : ∑ t : Fin k, exWeight f x fx (u t.castSucc) (v (π t.castSucc)) =
          ∑ t : Fin k, exWeight f x fx (u' t) (v' (π' t)) := by
        apply Finset.sum_congr rfl; intro t _; simp [u', v', hπcast t]
      rw [heq1] at hlt
      have hfl := hfin (Fin.last k)
      cases hw : exWeight f x fx (u (Fin.last k)) (v (Fin.last k)) with
      | top => exact (hfl hw).elim
      | coe wlast =>
        rw [hw] at hlt
        cases hL : ∑ t : Fin k, exWeight f x fx (u' t) (v' t) with
        | top =>
          rw [hL] at hlt; simp at hlt
        | coe L =>
          cases hR : ∑ t : Fin k, exWeight f x fx (u' t) (v' (π' t)) with
          | top => exact WithTop.coe_lt_top L
          | coe R =>
            rw [hL, hR, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
            exact WithTop.coe_lt_coe.mpr (by omega)
    have hih := ih u' v' hu' hv' hdisj' hfin' huniq'
    let a : Fin m → ℤ := x - sumVec u' + sumVec v'
    let b : Fin m → ℤ := x - eVec (u (Fin.last k)) + eVec (v (Fin.last k))
    have hsum_fin : (∑ t : Fin k, exWeight f x fx (u' t) (v' t)) ≠ ⊤ := by
      intro htop
      obtain ⟨t, _, ht⟩ := (withTop_sum_eq_top_iff Finset.univ _).mp htop
      exact hfin' t ht
    have hane : f a ≠ ⊤ := by
      intro htop
      rw [htop] at hih
      have hne_rhs : (fx : WithTop ℤ) + ∑ t : Fin k, exWeight f x fx (u' t) (v' t) ≠ ⊤ :=
        withTop_add_ne_top_iff.mpr ⟨WithTop.coe_ne_top, hsum_fin⟩
      exact hne_rhs (top_unique hih)
    have hbne : f b ≠ ⊤ := by
      intro htop
      have h1 := exWeight_add_fx f x fx (u (Fin.last k)) (v (Fin.last k))
      rw [show x - eVec (u (Fin.last k)) + eVec (v (Fin.last k)) = b from rfl, htop] at h1
      exact hfin (Fin.last k) (by cases h : exWeight f x fx (u (Fin.last k)) (v (Fin.last k)) <;> simp [h] at h1 ⊢)
    have hlt_ulast : b (u (Fin.last k)) < a (u (Fin.last k)) := by
      have h1 : ¬ ∃ t : Fin k, u' t = u (Fin.last k) := fun ⟨t, ht⟩ =>
        Fin.castSucc_ne_last t (hu ht)
      have h2 : ¬ ∃ t : Fin k, v' t = u (Fin.last k) := fun ⟨t, ht⟩ =>
        hdisj (Fin.last k) t.castSucc ht.symm
      have h3 : u (Fin.last k) ≠ v (Fin.last k) := hdisj _ _
      simp only [a, b, Pi.add_apply, Pi.sub_apply, sumVec_apply_of_inj hu', sumVec_apply_of_inj hv',
        h1, h2, ↓reduceIte, eVec, h3]
      omega
    obtain ⟨r, hr_lt, hexch⟩ := hf a b hane hbne (u (Fin.last k)) hlt_ulast
    have hr_cases : r = v (Fin.last k) ∨ ∃ s : Fin k, u' s = r := by
      by_contra hno
      push Not at hno
      have h1 : ¬ ∃ t : Fin k, u' t = r := not_exists.mpr hno.2
      have h2 : r ≠ v (Fin.last k) := hno.1
      have h3 : r ≠ u (Fin.last k) := fun h => by subst h; omega
      simp only [a, b, Pi.add_apply, Pi.sub_apply, sumVec_apply_of_inj hu', sumVec_apply_of_inj hv',
        h1, ↓reduceIte, eVec, h2, h3] at hr_lt
      split_ifs at hr_lt <;> omega
    rcases hr_cases with rfl | ⟨s, rfl⟩
    · have ha' : a - eVec (u (Fin.last k)) + eVec (v (Fin.last k)) = x - sumVec u + sumVec v := by
        rw [sumVec_succ u, sumVec_succ v]
        funext r; simp only [a, u', v', Pi.add_apply, Pi.sub_apply]; ring
      have hb' : b + eVec (u (Fin.last k)) - eVec (v (Fin.last k)) = x := by
        funext r; simp only [b, Pi.add_apply, Pi.sub_apply]; ring
      rw [ha', hb', hfx] at hexch
      have hcomb : (fx : WithTop ℤ) + f (x - sumVec u + sumVec v) ≤
          (fx : WithTop ℤ) + ((fx : WithTop ℤ) + ∑ t : Fin (k + 1), exWeight f x fx (u t) (v t)) := by
        calc
          (fx : WithTop ℤ) + f (x - sumVec u + sumVec v)
              = f (x - sumVec u + sumVec v) + (fx : WithTop ℤ) := add_comm _ _
          _ ≤ f a + f b := hexch
          _ = f a + (exWeight f x fx (u (Fin.last k)) (v (Fin.last k)) + (fx : WithTop ℤ)) := by
              rw [exWeight_add_fx]
          _ ≤ ((fx : WithTop ℤ) + ∑ t : Fin k, exWeight f x fx (u' t) (v' t)) +
              (exWeight f x fx (u (Fin.last k)) (v (Fin.last k)) + (fx : WithTop ℤ)) :=
              add_le_add hih le_rfl
          _ = (fx : WithTop ℤ) + ((fx : WithTop ℤ) +
              ((∑ t : Fin k, exWeight f x fx (u' t) (v' t)) +
                exWeight f x fx (u (Fin.last k)) (v (Fin.last k)))) := by ac_rfl
          _ = (fx : WithTop ℤ) + ((fx : WithTop ℤ) + ∑ t : Fin (k + 1), exWeight f x fx (u t) (v t)) := by
              rw [Fin.sum_univ_castSucc]
      exact withTop_le_of_add_le_add_left WithTop.coe_ne_top hcomb
    · exfalso
      let u'' : Fin k → Fin m := fun t => if t = s then u (Fin.last k) else u' t
      have hu''_inj : Function.Injective u'' := by
        intro t₁ t₂ heq
        by_cases h1 : t₁ = s <;> by_cases h2 : t₂ = s
        · exact h1.trans h2.symm
        · simp only [u'', h1, h2, ↓reduceIte] at heq
          exact (Fin.castSucc_ne_last t₂ (hu heq.symm)).elim
        · simp only [u'', h1, h2, ↓reduceIte] at heq
          exact (Fin.castSucc_ne_last t₁ (hu heq)).elim
        · simp only [u'', h1, h2, ↓reduceIte] at heq
          exact hu' heq
      have hdisj'' : ∀ t₁ t₂, u'' t₁ ≠ v' t₂ := by
        intro t₁ t₂
        by_cases h1 : t₁ = s
        · simp only [u'', h1, ↓reduceIte]; exact hdisj _ _
        · simp only [u'', h1, ↓reduceIte]; exact hdisj' _ _
      have ha' : a - eVec (u (Fin.last k)) + eVec (u' s) = x - sumVec u'' + sumVec v' := by
        funext r
        have hsum_diff : sumVec u'' r + eVec (u' s) r = sumVec u' r + eVec (u (Fin.last k)) r := by
          unfold sumVec
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
            ← Finset.add_sum_erase _ (fun t => eVec (u' t) r) (Finset.mem_univ s)]
          have hrest : ∑ t ∈ Finset.univ.erase s, eVec (u'' t) r =
              ∑ t ∈ Finset.univ.erase s, eVec (u' t) r := by
            apply Finset.sum_congr rfl
            intro t ht; simp [u'', (Finset.mem_erase.mp ht).1]
          rw [hrest]
          simp only [u'', ↓reduceIte]
          ring
        simp only [a, Pi.add_apply, Pi.sub_apply]
        linarith
      have hb' : b + eVec (u (Fin.last k)) - eVec (u' s) = x - eVec (u' s) + eVec (v (Fin.last k)) := by
        funext r; simp only [b, Pi.add_apply, Pi.sub_apply]; ring
      rw [ha', hb'] at hexch
      have hne_rhs : f a + f b ≠ ⊤ := withTop_add_ne_top_iff.mpr ⟨hane, hbne⟩
      cases hfa' : f (x - sumVec u'' + sumVec v') with
      | top => rw [hfa', WithTop.top_add] at hexch; exact hne_rhs (top_unique hexch)
      | coe val' =>
        cases hfb' : f (x - eVec (u' s) + eVec (v (Fin.last k))) with
        | top => rw [hfb', WithTop.add_top] at hexch; exact hne_rhs (top_unique hexch)
        | coe wsv =>
          obtain ⟨π', hπ'⟩ := matching_lower_bound hf hfx k u'' v' hu''_inj hv' hdisj'' val' hfa'
          let swap_sl : Equiv.Perm (Fin (k + 1)) := Equiv.swap s.castSucc (Fin.last k)
          let e := finSuccEquiv' (Fin.last k)
          let liftπ' : Equiv.Perm (Fin (k + 1)) := e.trans ((Equiv.optionCongr π').trans e.symm)
          let π : Equiv.Perm (Fin (k + 1)) := swap_sl.trans liftπ'
          have hπs : π s.castSucc = Fin.last k := by simp [π, swap_sl, liftπ', e]
          have hπlast : π (Fin.last k) = (π' s).castSucc := by
            simp only [π, swap_sl, Equiv.trans_apply, Equiv.swap_apply_right, liftπ', e,
              finSuccEquiv'_last_castSucc, Equiv.optionCongr_apply, Option.map_some,
              finSuccEquiv'_last_symm_some]
          have hπother : ∀ t : Fin k, t ≠ s → π t.castSucc = (π' t).castSucc := by
            intro t hts
            have h1 : swap_sl t.castSucc = t.castSucc :=
              Equiv.swap_apply_of_ne_of_ne (fun h => hts (Fin.castSucc_injective k h))
                (Fin.castSucc_ne_last t)
            simp only [π, Equiv.trans_apply, h1, liftπ', e, finSuccEquiv'_last_castSucc,
              Equiv.optionCongr_apply, Option.map_some, finSuccEquiv'_last_symm_some]
          have hπne : π ≠ 1 := by
            intro h1
            have := congrFun (congrArg DFunLike.coe h1) s.castSucc
            rw [hπs] at this
            exact Fin.castSucc_ne_last s this.symm
          have hsum_π : ∑ t : Fin (k + 1), exWeight f x fx (u t) (v (π t)) =
              exWeight f x fx (u' s) (v (Fin.last k)) +
              ∑ t : Fin k, exWeight f x fx (u'' t) (v' (π' t)) := by
            rw [Fin.sum_univ_castSucc, hπlast,
              ← Finset.add_sum_erase _ (fun t : Fin k => exWeight f x fx (u t.castSucc) (v (π t.castSucc)))
                (Finset.mem_univ s),
              ← Finset.add_sum_erase _ (fun t : Fin k => exWeight f x fx (u'' t) (v' (π' t)))
                (Finset.mem_univ s)]
            have hrest : ∑ t ∈ Finset.univ.erase s, exWeight f x fx (u t.castSucc) (v (π t.castSucc)) =
                ∑ t ∈ Finset.univ.erase s, exWeight f x fx (u'' t) (v' (π' t)) := by
              apply Finset.sum_congr rfl
              intro t ht
              have hts : t ≠ s := (Finset.mem_erase.mp ht).1
              simp [u', u'', v', hts, hπother t hts]
            rw [hrest, hπs]
            simp only [u'', v', ↓reduceIte]
            ac_rfl
          have hle_total : ∑ t : Fin (k + 1), exWeight f x fx (u t) (v (π t)) ≤
              ∑ t : Fin (k + 1), exWeight f x fx (u t) (v t) := by
            have h1 : ((fx : WithTop ℤ) + (fx : WithTop ℤ)) +
                ∑ t : Fin (k + 1), exWeight f x fx (u t) (v (π t)) ≤
                ((fx : WithTop ℤ) + (fx : WithTop ℤ)) +
                ∑ t : Fin (k + 1), exWeight f x fx (u t) (v t) := by
              rw [hsum_π]
              have hwsv_eq : exWeight f x fx (u' s) (v (Fin.last k)) = ((wsv - fx : ℤ) : WithTop ℤ) := by
                simp [exWeight, hfb']
              calc
                ((fx : WithTop ℤ) + (fx : WithTop ℤ)) +
                  (exWeight f x fx (u' s) (v (Fin.last k)) +
                    ∑ t : Fin k, exWeight f x fx (u'' t) (v' (π' t)))
                    ≤ ((fx : WithTop ℤ) + (fx : WithTop ℤ)) +
                      (((wsv - fx : ℤ) : WithTop ℤ) + ((val' - fx : ℤ) : WithTop ℤ)) := by
                        rw [hwsv_eq]; exact add_le_add le_rfl (add_le_add le_rfl hπ')
                _ = (val' : WithTop ℤ) + (wsv : WithTop ℤ) := by
                      repeat rw [← WithTop.coe_add]
                      rw [WithTop.coe_eq_coe]; ring
                _ = f (x - sumVec u'' + sumVec v') + f (x - eVec (u' s) + eVec (v (Fin.last k))) := by
                      rw [hfa', hfb']
                _ ≤ f a + f b := hexch
                _ = f a + (exWeight f x fx (u (Fin.last k)) (v (Fin.last k)) + (fx : WithTop ℤ)) := by
                      rw [exWeight_add_fx]
                _ ≤ ((fx : WithTop ℤ) + ∑ t : Fin k, exWeight f x fx (u' t) (v' t)) +
                    (exWeight f x fx (u (Fin.last k)) (v (Fin.last k)) + (fx : WithTop ℤ)) :=
                      add_le_add hih le_rfl
                _ = ((fx : WithTop ℤ) + (fx : WithTop ℤ)) +
                    ∑ t : Fin (k + 1), exWeight f x fx (u t) (v t) := by
                      rw [Fin.sum_univ_castSucc]; ac_rfl
            exact withTop_le_of_add_le_add_left
              (withTop_add_ne_top_iff.mpr ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩) h1
          exact not_lt_of_ge hle_total (huniq π hπne)

/-! ### Helper 4: Circle-Winding Chord Decomposition -/

private def cycDist {k : Nat} (a b : Fin k) : Nat :=
  (b.val + k - a.val) % k

private def cycSucc {k : Nat} (hk : 0 < k) (r : Fin k) : Fin k :=
  ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩

private def inCycArc {k : Nat} (a b r : Fin k) : Prop :=
  a ≠ b ∧ cycDist a r < cycDist a b

private instance {k : Nat} (a b r : Fin k) : Decidable (inCycArc a b r) := by
  unfold inCycArc; infer_instance

private theorem cycDist_self {k : Nat} (a : Fin k) : cycDist a a = 0 := by
  unfold cycDist
  have : a.val + k - a.val = k := by omega
  rw [this, Nat.mod_self]

private theorem cycDist_pos_of_ne {k : Nat} {a b : Fin k} (h : a ≠ b) : 0 < cycDist a b := by
  unfold cycDist
  have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
  by_cases hlt : a.val < b.val
  · have : (b.val + k - a.val) % k = b.val - a.val := by
      have h1 : b.val + k - a.val = (b.val - a.val) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (b.val + k - a.val) % k = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
    omega

private theorem cycDist_lt {k : Nat} (hk : 0 < k) (a b : Fin k) : cycDist a b < k :=
  Nat.mod_lt _ hk

private theorem cycDist_succ {k : Nat} (hk : 0 < k) (a r : Fin k) :
    cycDist a (cycSucc hk r) = (cycDist a r + 1) % k := by
  unfold cycDist cycSucc
  dsimp only
  by_cases hr : r.val + 1 < k
  · rw [Nat.mod_eq_of_lt hr]
    have h1 : (r.val + 1) + k - a.val = (r.val + k - a.val) + 1 := by omega
    rw [h1, Nat.mod_add_mod]
  · have hreq : r.val + 1 = k := by omega
    rw [hreq, Nat.mod_self, zero_add]
    have h1 : (r.val + k - a.val) + 1 = (k - a.val) + k := by omega
    rw [← Nat.add_mod_right (k - a.val) k, ← h1, Nat.mod_add_mod]

private theorem inCycArc_succ_iff {k : Nat} (hk : 0 < k) (a b r : Fin k) :
    inCycArc a b (cycSucc hk r) ↔
      (inCycArc a b r ∧ cycSucc hk r ≠ b) ∨ (cycSucc hk r = a ∧ a ≠ b) := by
  unfold inCycArc
  rw [cycDist_succ hk a r]
  by_cases hab : a = b
  · subst hab; simp [cycDist_self]
  · have hdb_pos : 0 < cycDist a b := cycDist_pos_of_ne hab
    have hdb_lt : cycDist a b < k := cycDist_lt hk a b
    have hdr_lt : cycDist a r < k := cycDist_lt hk a r
    have hsr_a : cycSucc hk r = a ↔ (cycDist a r + 1) % k = 0 := by
      constructor
      · intro h; rw [← cycDist_succ hk a r, h, cycDist_self]
      · intro h
        rw [← cycDist_succ hk a r] at h
        by_contra hne
        have := cycDist_pos_of_ne (Ne.symm hne)
        omega
    have hsr_b : cycSucc hk r = b ↔ (cycDist a r + 1) % k = cycDist a b := by
      constructor
      · intro h; rw [← cycDist_succ hk a r, h]
      · intro h
        rw [← cycDist_succ hk a r] at h
        unfold cycDist at h
        have h1 : (cycSucc hk r).val < k := (cycSucc hk r).isLt
        have h2 : b.val < k := b.isLt
        have h3 : a.val < k := a.isLt
        apply Fin.ext
        by_cases hc1 : a.val ≤ (cycSucc hk r).val <;> by_cases hc2 : a.val ≤ b.val
        · have e1 : ((cycSucc hk r).val + k - a.val) % k = (cycSucc hk r).val - a.val := by
            have : (cycSucc hk r).val + k - a.val = ((cycSucc hk r).val - a.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (b.val + k - a.val) % k = b.val - a.val := by
            have : b.val + k - a.val = (b.val - a.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : ((cycSucc hk r).val + k - a.val) % k = (cycSucc hk r).val - a.val := by
            have : (cycSucc hk r).val + k - a.val = ((cycSucc hk r).val - a.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (b.val + k - a.val) % k = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
          omega
        · have e1 : ((cycSucc hk r).val + k - a.val) % k = (cycSucc hk r).val + k - a.val :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (b.val + k - a.val) % k = b.val - a.val := by
            have : b.val + k - a.val = (b.val - a.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : ((cycSucc hk r).val + k - a.val) % k = (cycSucc hk r).val + k - a.val :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (b.val + k - a.val) % k = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
          omega
    simp only [hab, ne_eq, not_false_eq_true, true_and, and_true, hsr_a, hsr_b]
    by_cases hwrap : cycDist a r + 1 < k
    · rw [Nat.mod_eq_of_lt hwrap]
      omega
    · have hreq : cycDist a r + 1 = k := by omega
      rw [hreq, Nat.mod_self]
      omega

/-- **Circle-Winding Chord-Cycle Decomposition (`winding_chord_cycle_neg`):**
Given a cyclic alternation of length `2k` with edge weights `w1, w2 : Fin k → Fin k → ℤ`
satisfying `∑ t, (w1 t t + w2 t (cycSucc t)) < 0`, if any non-identity permutation `π ≠ 1` has
`∑ t, w1 t (π t) ≤ ∑ t, w1 t t`, then there exists `t` with `π t ≠ t` whose strictly shorter
chord cycle `(t →₁ π t →₂ π t + 1 →₁ ... →₂ t)` has strictly negative total weight. -/
theorem winding_chord_cycle_neg {k : Nat} (hk : 0 < k)
    (w1 w2 : Fin k → Fin k → ℤ) (π : Equiv.Perm (Fin k)) (hπ : π ≠ 1)
    (hCneg : (∑ t : Fin k, (w1 t t + w2 t (cycSucc hk t))) < 0)
    (hπle : (∑ t : Fin k, w1 t (π t)) ≤ ∑ t : Fin k, w1 t t) :
    ∃ t : Fin k, π t ≠ t ∧
      w1 t (π t) +
      (∑ r : Fin k, if inCycArc (π t) t r then w2 r (cycSucc hk r) else 0) +
      (∑ r : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then w1 r r else 0) < 0 := by
  let cnt : Fin k → ℤ := fun r => ∑ t : Fin k, if inCycArc (π t) t r then (1 : ℤ) else 0
  have hcnt_step : ∀ r : Fin k, cnt (cycSucc hk r) = cnt r := by
    intro r
    let s := cycSucc hk r
    have hpt : ∀ t : Fin k,
        (if inCycArc (π t) t s then (1 : ℤ) else 0) =
        (if inCycArc (π t) t r then (1 : ℤ) else 0)
        - (if t = s ∧ π t ≠ t then (1 : ℤ) else 0)
        + (if π t = s ∧ π t ≠ t then (1 : ℤ) else 0) := by
      intro t
      have hiff := inCycArc_succ_iff hk (π t) t r
      by_cases h1 : inCycArc (π t) t r
      · have hne : π t ≠ t := h1.1
        by_cases hts : t = s
        · have hns : ¬ inCycArc (π t) t s := by rw [← hts]; intro h; have := h.2; omega
          have hps : π t ≠ s := by rw [← hts]; exact hne
          have hne' : π s ≠ s := hts ▸ hne
          simp only [h1, hns, ↓reduceIte]
          simp [hts, hne']
        · have hs_in : inCycArc (π t) t s := hiff.mpr (Or.inl ⟨h1, Ne.symm hts⟩)
          have hps : π t ≠ s := by
            intro hp
            have : cycDist (π t) s = 0 := by rw [hp, cycDist_self]
            have hsr : cycDist (π t) s = (cycDist (π t) r + 1) % k := cycDist_succ hk (π t) r
            have := h1.2
            have hlt_k : cycDist (π t) t < k := cycDist_lt hk (π t) t
            have hwrap : cycDist (π t) r + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hwrap] at hsr
            omega
          simp only [h1, hs_in, ↓reduceIte]
          simp only [hts, hps, ↓reduceIte, false_and]; ring
      · by_cases hps : π t = s
        · by_cases hne : π t ≠ t
          · have hs_in : inCycArc (π t) t s := hiff.mpr (Or.inr ⟨hps.symm, hne⟩)
            have hts : t ≠ s := fun h => hne (hps.trans h.symm)
            simp only [h1, hs_in, ↓reduceIte]
            simp [hts, hps, hts.symm]
          · push Not at hne
            have hns : ¬ inCycArc (π t) t s := fun h => h.1 hne
            simp only [h1, hns, ↓reduceIte]
            simp only [hne, ne_eq, not_true_eq_false, and_false, ↓reduceIte]; ring
        · have hns : ¬ inCycArc (π t) t s := by
            intro hs_in
            rcases hiff.mp hs_in with ⟨h1', _⟩ | ⟨heq, _⟩
            · exact h1 h1'
            · exact hps heq.symm
          by_cases hts : t = s
          · have : ¬ (t = s ∧ π t ≠ t) := by
              rintro ⟨_, hne⟩
              -- If `t = s` and `π t ≠ t`, then `r` (predecessor of `s`) MUST lie in `[π t, t)`!
              have hr_in : inCycArc (π t) t r := by
                refine ⟨hne, ?_⟩
                have hsr : cycDist (π t) s = (cycDist (π t) r + 1) % k := cycDist_succ hk (π t) r
                rw [← hts] at hsr
                have hdt_pos : 0 < cycDist (π t) t := cycDist_pos_of_ne hne
                have hdr_lt : cycDist (π t) r < k := cycDist_lt hk (π t) r
                by_cases hw : cycDist (π t) r + 1 < k
                · rw [Nat.mod_eq_of_lt hw] at hsr; omega
                · have hreq : cycDist (π t) r + 1 = k := by omega
                  rw [hreq, Nat.mod_self] at hsr; omega
              exact h1 hr_in
            simp only [h1, hns, ↓reduceIte]
            simp only [hps, this, false_and, ↓reduceIte]; ring
          · simp only [h1, hns, ↓reduceIte]
            simp only [hps, hts, false_and, ↓reduceIte]; ring
    change (∑ t : Fin k, if inCycArc (π t) t s then (1 : ℤ) else 0) =
      ∑ t : Fin k, if inCycArc (π t) t r then (1 : ℤ) else 0
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ t : Fin k, if t = s ∧ π t ≠ t then (1 : ℤ) else 0) =
        if π s ≠ s then 1 else 0 := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [hts]
      · intro hm; exact (hm (Finset.mem_univ s)).elim
    have hs2 : (∑ t : Fin k, if π t = s ∧ π t ≠ t then (1 : ℤ) else 0) =
        if π s ≠ s then 1 else 0 := by
      rw [Finset.sum_eq_single (π.symm s)]
      · simp only [Equiv.apply_symm_apply, true_and]
        have hiff : s ≠ π.symm s ↔ π s ≠ s := by
          constructor <;> intro h heq
          · have h1 := congrArg π.symm heq; simp at h1; exact h h1
          · have h1 := congrArg π heq; simp at h1; exact h h1
        by_cases h : π s ≠ s
        · have h' : s ≠ π.symm s := hiff.mpr h
          simp [h, h']
        · have h' : ¬ s ≠ π.symm s := fun h1 => h (hiff.mp h1)
          simp [h, h']
      · intro t _ ht
        have : π t ≠ s := fun heq => ht (by rw [← heq, Equiv.symm_apply_apply])
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hs1, hs2]
    ring
  let m : ℤ := cnt ⟨0, hk⟩
  have hcnt_const : ∀ r : Fin k, cnt r = m := by
    intro ⟨rv, hrv⟩
    induction rv with
    | zero => rfl
    | succ rv ih =>
      have hlt : rv < k := Nat.lt_of_succ_lt hrv
      have hstep := hcnt_step ⟨rv, hlt⟩
      have hsucc : cycSucc hk ⟨rv, hlt⟩ = ⟨rv + 1, hrv⟩ := by
        apply Fin.ext; simp [cycSucc, Nat.mod_eq_of_lt hrv]
      rw [hsucc] at hstep
      exact hstep.trans (ih hlt)
  have hm_pos : 1 ≤ m := by
    have hex : ∃ t : Fin k, π t ≠ t := by
      by_contra hall; push Not at hall; exact hπ (Equiv.ext hall)
    obtain ⟨t₀, ht₀⟩ := hex
    rw [← hcnt_const (π t₀)]
    have hmem : inCycArc (π t₀) t₀ (π t₀) := ⟨ht₀, by rw [cycDist_self]; exact cycDist_pos_of_ne ht₀⟩
    have hge := Finset.single_le_sum (s := Finset.univ)
      (f := fun t => if inCycArc (π t) t (π t₀) then (1 : ℤ) else 0)
      (fun t _ => by split_ifs <;> omega) (Finset.mem_univ t₀)
    simpa [cnt, hmem] using hge
  -- Sum the chord-cycle weights over all `t` with `π t ≠ t`.
  let chordWt : Fin k → ℤ := fun t =>
    w1 t (π t) +
    (∑ r : Fin k, if inCycArc (π t) t r then w2 r (cycSucc hk r) else 0) +
    (∑ r : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then w1 r r else 0)
  have htotal : (∑ t : Fin k, if π t ≠ t then chordWt t else 0) =
      (m - 1) * (∑ r : Fin k, (w1 r r + w2 r (cycSucc hk r))) +
      ((∑ t : Fin k, w1 t (π t)) + ∑ r : Fin k, w2 r (cycSucc hk r)) := by
    have hpart1 : (∑ t : Fin k, if π t ≠ t then w1 t (π t) else 0) +
        (∑ r : Fin k, if π r = r then w1 r r else 0) = ∑ t : Fin k, w1 t (π t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _; by_cases h : π t = t <;> simp [h]
    have hpart2 : (∑ t : Fin k, if π t ≠ t then
          (∑ r : Fin k, if inCycArc (π t) t r then w2 r (cycSucc hk r) else 0) else 0) =
        m * ∑ r : Fin k, w2 r (cycSucc hk r) := by
      have h1 : ∀ t : Fin k, (if π t ≠ t then
            (∑ r : Fin k, if inCycArc (π t) t r then w2 r (cycSucc hk r) else 0) else 0) =
          ∑ r : Fin k, if inCycArc (π t) t r then w2 r (cycSucc hk r) else 0 := by
        intro t
        by_cases h : π t ≠ t
        · simp [h]
        · push Not at h; simp [h, inCycArc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [← hcnt_const r]
      simp only [cnt, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _; split_ifs <;> ring
    have hpart3 : (∑ t : Fin k, if π t ≠ t then
          (∑ r : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then w1 r r else 0) else 0) =
        (m - 1) * (∑ r : Fin k, w1 r r) + ∑ r : Fin k, if π r = r then w1 r r else 0 := by
      have h1 : ∀ t : Fin k, (if π t ≠ t then
            (∑ r : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then w1 r r else 0) else 0) =
          ∑ r : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then w1 r r else 0 := by
        intro t
        by_cases h : π t ≠ t
        · simp [h]
        · push Not at h; simp [h, inCycArc]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have hcount_open : (∑ t : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then (1 : ℤ) else 0) =
          m - (if π r = r then 0 else 1) := by
        rw [← hcnt_const r]
        have hsplit : ∀ t : Fin k,
            (if inCycArc (π t) t r then (1 : ℤ) else 0) =
            (if inCycArc (π t) t r ∧ r ≠ π t then (1 : ℤ) else 0) +
            (if r = π t ∧ π t ≠ t then (1 : ℤ) else 0) := by
          intro t
          by_cases h_in : inCycArc (π t) t r
          · by_cases hrp : r = π t
            · simp only [h_in, ↓reduceIte]
              simp only [hrp, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
                h_in.1, not_false_eq_true, and_self, zero_add]
            · simp only [h_in, ↓reduceIte]
              simp only [hrp, ne_eq, not_false_eq_true, and_self, false_and, ↓reduceIte, add_zero]
          · by_cases hrp : r = π t
            · by_cases hne : π t ≠ t
              · exfalso
                exact h_in ⟨hne, by rw [hrp, cycDist_self]; exact cycDist_pos_of_ne hne⟩
              · simp [h_in, hne]
            · simp [h_in, hrp]
        dsimp only [cnt]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        have hsingle : (∑ t : Fin k, if r = π t ∧ π t ≠ t then (1 : ℤ) else 0) =
            if π r = r then 0 else 1 := by
          rw [Finset.sum_eq_single (π.symm r)]
          · simp only [Equiv.apply_symm_apply, true_and]
            have hiff : r ≠ π.symm r ↔ π r ≠ r := by
              constructor <;> intro h heq
              · have h1 := congrArg π.symm heq; simp at h1; exact h h1
              · have h1 := congrArg π heq; simp at h1; exact h h1
            by_cases h : π r = r
            · have h' : ¬ r ≠ π.symm r := fun h1 => hiff.mp h1 h
              simp [h, h']
            · have h' : r ≠ π.symm r := hiff.mpr h
              simp [h, h']
          · intro t _ ht
            have : r ≠ π t := fun heq => ht (by rw [heq, Equiv.symm_apply_apply])
            simp [this]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsingle]; ring
      have hmul : (∑ t : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then w1 r r else 0) =
          (∑ t : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then (1 : ℤ) else 0) * w1 r r := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _; split_ifs <;> ring
      rw [hmul, hcount_open]
      split_ifs <;> ring
    have hsplit_all : (∑ t : Fin k, if π t ≠ t then chordWt t else 0) =
        (∑ t : Fin k, if π t ≠ t then w1 t (π t) else 0) +
        (∑ t : Fin k, if π t ≠ t then
          (∑ r : Fin k, if inCycArc (π t) t r then w2 r (cycSucc hk r) else 0) else 0) +
        (∑ t : Fin k, if π t ≠ t then
          (∑ r : Fin k, if inCycArc (π t) t r ∧ r ≠ π t then w1 r r else 0) else 0) := by
      simp only [chordWt]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _; split_ifs <;> ring
    rw [hsplit_all, hpart2, hpart3, Finset.sum_add_distrib]
    linarith [hpart1]
  have hsum_neg : (∑ t : Fin k, if π t ≠ t then chordWt t else 0) < 0 := by
    rw [htotal]
    have h1 : (m - 1) * (∑ r : Fin k, (w1 r r + w2 r (cycSucc hk r))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (le_of_lt hCneg)
    have h2 : (∑ t : Fin k, w1 t (π t)) + ∑ r : Fin k, w2 r (cycSucc hk r) < 0 := by
      rw [Finset.sum_add_distrib] at hCneg; linarith
    linarith
  by_contra hall
  push Not at hall
  have hge : 0 ≤ ∑ t : Fin k, if π t ≠ t then chordWt t else 0 := by
    apply Finset.sum_nonneg
    intro t _
    split_ifs with h
    · exact hall t h
    · exact le_rfl
  linarith

/-! ### Helper 5: Finite-Graph Bellman–Ford Integer Potential -/

/-- Edge weight of a directed walk `v :: rest` in a weighted digraph `w : Fin m → Fin m → WithTop ℤ`. -/
def walkWt {m : Nat} (w : Fin m → Fin m → WithTop ℤ) : Fin m → List (Fin m) → WithTop ℤ
  | _, [] => (0 : ℤ)
  | u, v :: rest => w u v + walkWt w v rest

private theorem getLastD_append_singleton {α : Type*} (l : List α) (u v : α) :
    (l ++ [v]).getLastD u = v := by
  induction l generalizing u with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih a

private theorem getLastD_eq_getElem_last {α : Type*} :
    ∀ (l : List α) (u : α) (hl : 0 < l.length), l.getLastD u = l[l.length - 1]
  | [], _, hl => by simp at hl
  | [x], _, _ => rfl
  | _ :: y :: rest, u, _ => by
    simpa [List.getLastD_cons] using getLastD_eq_getElem_last (y :: rest) u (by simp)

private theorem getLastD_append_of_ne_nil {α : Type*} (a b : List α) (u : α) (hb : b ≠ []) :
    (a ++ b).getLastD u = b.getLastD (a.getLastD u) := by
  induction a generalizing u with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact (hb rfl).elim
      | cons y ys => rfl
    | cons x' xs' =>
      simpa [List.getLastD_cons] using ih u

private theorem walkWt_append {m : Nat} (w : Fin m → Fin m → WithTop ℤ) :
    ∀ (u : Fin m) (p q : List (Fin m)),
      walkWt w u (p ++ q) = walkWt w u p + walkWt w (p.getLastD u) q
  | u, [], q => by simp [walkWt]
  | u, [v], q => by simp [walkWt]
  | u, v :: x :: xs, q => by
    simp only [List.cons_append, walkWt, List.getLastD_cons]
    rw [walkWt_append w x xs q, add_assoc, add_assoc]

/-- Bellman–Ford shortest-walk DP table on `Fin m` (`m ≥ 1`), computing the minimum weight of all
walks of length `≤ s` ending at vertex `v`. -/
def bellmanDP {m : Nat} (hm : 0 < m) (w : Fin m → Fin m → WithTop ℤ) : Nat → Fin m → ℤ
  | 0, _ => 0
  | s + 1, v =>
      let prev := bellmanDP hm w s
      min (prev v)
        (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun u =>
          match w u v with
          | ⊤ => prev v
          | WithTop.some c => prev u + c)

private theorem bellmanDP_le_prev {m : Nat} (hm : 0 < m) (w : Fin m → Fin m → WithTop ℤ)
    (s : Nat) (v : Fin m) : bellmanDP hm w (s + 1) v ≤ bellmanDP hm w s v :=
  min_le_left _ _

private theorem bellmanDP_step_le {m : Nat} (hm : 0 < m) (w : Fin m → Fin m → WithTop ℤ)
    (s : Nat) (u v : Fin m) (c : ℤ) (hw : w u v = ↑c) :
    bellmanDP hm w (s + 1) v ≤ bellmanDP hm w s u + c := by
  change min (bellmanDP hm w s v) _ ≤ bellmanDP hm w s u + c
  refine (min_le_right _ _).trans ?_
  have h := Finset.inf'_le (s := Finset.univ)
    (f := fun u' => match w u' v with | ⊤ => bellmanDP hm w s v | WithTop.some c' => bellmanDP hm w s u' + c')
    (Finset.mem_univ u)
  simpa [hw] using h

private theorem bellmanDP_le_walk {m : Nat} (hm : 0 < m) (w : Fin m → Fin m → WithTop ℤ) :
    ∀ (s : Nat) (u : Fin m) (p : List (Fin m)) (c : ℤ),
      p.length ≤ s → walkWt w u p = ↑c → bellmanDP hm w s (p.getLastD u) ≤ c := by
  intro s
  induction s with
  | zero =>
    intro u p c hlen hwt
    cases p with
    | nil => simp [walkWt] at hwt; simp [bellmanDP, hwt]
    | cons _ _ => simp at hlen
  | succ s ih =>
    intro u p c hlen hwt
    cases hrev : p.reverse with
    | nil =>
      have hp : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst hp
      simp [walkWt] at hwt
      have hle : bellmanDP hm w (s + 1) u ≤ bellmanDP hm w s u := bellmanDP_le_prev hm w s u
      have h0 := ih u [] 0 (Nat.zero_le s) rfl
      simp only [List.getLastD_nil] at h0 ⊢
      omega
    | cons v qrev =>
      have hp : p = qrev.reverse ++ [v] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hp
      rw [getLastD_append_singleton]
      rw [walkWt_append] at hwt
      let u' := qrev.reverse.getLastD u
      have hwt' : walkWt w u qrev.reverse + w u' v = ↑c := by
        simpa [walkWt, u'] using hwt
      cases hq : walkWt w u qrev.reverse with
      | top => rw [hq] at hwt'; simp at hwt'
      | coe cq =>
        cases hw : w u' v with
        | top => rw [hw] at hwt'; simp at hwt'
        | coe cw =>
          rw [hq, hw, ← WithTop.coe_add, WithTop.coe_eq_coe] at hwt'
          have hqlen : qrev.reverse.length ≤ s := by simp at hlen ⊢; omega
          have hih := ih u qrev.reverse cq hqlen hq
          have hstep := bellmanDP_step_le hm w s u' v cw hw
          dsimp only [u'] at hstep
          omega

private theorem bellmanDP_attained {m : Nat} (hm : 0 < m) (w : Fin m → Fin m → WithTop ℤ) :
    ∀ (s : Nat) (v : Fin m),
      ∃ (u : Fin m) (p : List (Fin m)),
        p.length ≤ s ∧ p.getLastD u = v ∧ walkWt w u p = ↑(bellmanDP hm w s v) := by
  intro s
  induction s with
  | zero =>
    intro v
    exact ⟨v, [], le_rfl, rfl, rfl⟩
  | succ s ih =>
    intro v
    change ∃ u p, p.length ≤ s + 1 ∧ p.getLastD u = v ∧
      walkWt w u p = ↑(min (bellmanDP hm w s v)
        (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun u =>
          match w u v with | ⊤ => bellmanDP hm w s v | WithTop.some c => bellmanDP hm w s u + c))
    let f : Fin m → ℤ := fun u =>
      match w u v with | ⊤ => bellmanDP hm w s v | WithTop.some c => bellmanDP hm w s u + c
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ f
    rcases le_total (bellmanDP hm w s v) (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ f) with h | h
    · rw [min_eq_left h]
      obtain ⟨u, p, hlen, hlast, hwt⟩ := ih v
      exact ⟨u, p, Nat.le_succ_of_le hlen, hlast, hwt⟩
    · rw [min_eq_right h, hu₀]
      cases hw : w u₀ v with
      | top =>
        simp only [f, hw]
        obtain ⟨u, p, hlen, hlast, hwt⟩ := ih v
        exact ⟨u, p, Nat.le_succ_of_le hlen, hlast, hwt⟩
      | coe c =>
        simp only [f, hw]
        obtain ⟨u, p, hlen, hlast, hwt⟩ := ih u₀
        refine ⟨u, p ++ [v], by simp; omega, getLastD_append_singleton p u v, ?_⟩
        rw [walkWt_append, hwt, hlast]
        simp [walkWt, hw, ← WithTop.coe_add]

private theorem walk_pigeonhole_split {m : Nat} :
    ∀ (u : Fin m) (p : List (Fin m)), m ≤ p.length →
      ∃ (a b c : List (Fin m)),
        p = a ++ b ++ c ∧ 0 < b.length ∧ b.getLastD (a.getLastD u) = a.getLastD u := by
  intro u p hlen
  let seq : Fin (p.length + 1) → Fin m := fun i =>
    match hi : i.val with
    | 0 => u
    | k + 1 => p.get ⟨k, by omega⟩
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (p.length + 1)) := by
    simp; omega
  obtain ⟨i, j, hij, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hseq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let a := p.take i.val
  let b := (p.drop i.val).take (j.val - i.val)
  let c := p.drop j.val
  have hab_eq : a ++ b = p.take j.val := by
    have hadd : i.val + (j.val - i.val) = j.val := by omega
    calc
      a ++ b = p.take i.val ++ (p.drop i.val).take (j.val - i.val) := rfl
      _ = p.take (i.val + (j.val - i.val)) := (List.take_add (l := p)).symm
      _ = p.take j.val := by rw [hadd]
  have hp_eq : p = a ++ b ++ c := by
    rw [hab_eq, List.take_append_drop]
  have hblen : 0 < b.length := by
    simp only [b, List.length_take, List.length_drop]
    omega
  have hseq0 : ∀ x : Fin (p.length + 1), x.val = 0 → seq x = u := by
    intro x hx; dsimp only [seq]; split <;> omega
  have hseqS : ∀ x : Fin (p.length + 1), ∀ k : Nat, x.val = k + 1 → (hk : k < p.length) →
      seq x = p[k] := by
    intro x k hx hk; dsimp only [seq]; split
    · omega
    · rename_i k' hk'; simp only [List.get_eq_getElem]; congr 1; omega
  have ha_last : a.getLastD u = seq i := by
    cases hi : i.val with
    | zero => rw [hseq0 i hi]; simp [a, hi]
    | succ k =>
      have hk : k < p.length := by omega
      have hlen_a : (p.take i.val).length = k + 1 := by simp [hi]; omega
      have hpos : 0 < a.length := by change 0 < (p.take i.val).length; omega
      rw [getLastD_eq_getElem_last a u hpos, hseqS i k hi hk]
      simp only [a, List.getElem_take]
      congr 1; omega
  have hab_last : (a ++ b).getLastD u = seq j := by
    rw [hab_eq]
    cases hj : j.val with
    | zero => omega
    | succ k =>
      have hk : k < p.length := by omega
      have hlen_t : (p.take (k + 1)).length = k + 1 := by simp; omega
      have hpos : 0 < (p.take (k + 1)).length := by omega
      rw [getLastD_eq_getElem_last (p.take (k + 1)) u hpos, hseqS j k hj hk]
      simp only [List.getElem_take]
      congr 1; omega
  have hb_ne : b ≠ [] := List.ne_nil_of_length_pos hblen
  have hb_last : b.getLastD (a.getLastD u) = (a ++ b).getLastD u :=
    (getLastD_append_of_ne_nil a b u hb_ne).symm
  exact ⟨a, b, c, hp_eq, hblen, by rw [hb_last, hab_last, ha_last, hseq]⟩

/-- **Bellman–Ford Integer Potential Theorem (`bellman_ford_potential`):**
On any finite digraph `Fin m` (`m ≥ 1`) with `WithTop ℤ` edge weights, if every nonempty directed
cycle has nonnegative total weight, then there exists an integer potential `q : Fin m → ℤ`
satisfying `q v ≤ q u + c` whenever `w u v = ↑c`. -/
theorem bellman_ford_potential {m : Nat} (hm : 0 < m) (w : Fin m → Fin m → WithTop ℤ)
    (hnoneg : ∀ (u : Fin m) (cyc : List (Fin m)), 0 < cyc.length → cyc.getLastD u = u →
      ∀ c : ℤ, walkWt w u cyc = ↑c → 0 ≤ c) :
    ∃ q : Fin m → ℤ, ∀ u v : Fin m, ∀ c : ℤ, w u v = ↑c → q v ≤ q u + c := by
  refine ⟨bellmanDP hm w m, fun u v c hw => ?_⟩
  have hstep : bellmanDP hm w (m + 1) v ≤ bellmanDP hm w m u + c :=
    bellmanDP_step_le hm w m u v c hw
  have hstab : bellmanDP hm w m v ≤ bellmanDP hm w (m + 1) v := by
    obtain ⟨u₀, p, hlen, hlast, hwt⟩ := bellmanDP_attained hm w (m + 1) v
    by_cases hp : p.length ≤ m
    · have hle := bellmanDP_le_walk hm w m u₀ p (bellmanDP hm w (m + 1) v) hp hwt
      rwa [hlast] at hle
    · have hpm : m ≤ p.length := by omega
      obtain ⟨a, b, rest, hp_eq, hblen, hblast⟩ := walk_pigeonhole_split u₀ p hpm
      have hbne : b ≠ [] := List.ne_nil_of_length_pos hblen
      have hab_last : (a ++ b).getLastD u₀ = a.getLastD u₀ := by
        rw [getLastD_append_of_ne_nil a b u₀ hbne, hblast]
      rw [hp_eq, walkWt_append, walkWt_append, hab_last] at hwt
      cases ha : walkWt w u₀ a with
      | top => rw [ha] at hwt; simp at hwt
      | coe ca =>
        cases hb : walkWt w (a.getLastD u₀) b with
        | top => rw [hb] at hwt; simp at hwt
        | coe cb =>
          cases hc : walkWt w (a.getLastD u₀) rest with
          | top => rw [hc] at hwt; simp at hwt
          | coe cc =>
            rw [ha, hb, hc, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hwt
            have hcb : 0 ≤ cb := hnoneg (a.getLastD u₀) b hblen hblast cb hb
            have hshort_len : (a ++ rest).length ≤ m := by
              rw [hp_eq] at hlen; simp at hlen ⊢; omega
            have hshort_last : (a ++ rest).getLastD u₀ = v := by
              rw [hp_eq] at hlast
              cases hrest : rest with
              | nil =>
                simp only [hrest, List.append_nil] at hlast ⊢
                rwa [hab_last] at hlast
              | cons r rs =>
                have hrne : r :: rs ≠ [] := List.cons_ne_nil r rs
                rw [hrest, getLastD_append_of_ne_nil (a ++ b) (r :: rs) u₀ hrne, hab_last] at hlast
                rw [getLastD_append_of_ne_nil a (r :: rs) u₀ hrne]
                exact hlast
            have hshort_wt : walkWt w u₀ (a ++ rest) = ↑(ca + cc) := by
              rw [walkWt_append, ha, hc, ← WithTop.coe_add]
            have hle := bellmanDP_le_walk hm w m u₀ (a ++ rest) (ca + cc) hshort_len hshort_wt
            rw [hshort_last] at hle
            omega
  omega

/-! ### Main Theorem: Unconditional Arbitrary-Dimension Integral Discrete Fenchel Strong Duality -/

private theorem alt_cycle_unique_min_matching {m k : Nat} (hk : 0 < k)
    (eWt : Bool → Fin m → Fin m → WithTop ℤ)
    (hshort_nn : ∀ L' : Nat, (hL' : 0 < L') → L' < 2 * k →
      ∀ (Vc : Fin L' → Fin m) (Cc : Fin L' → Bool) (Ec : Fin L' → ℤ),
        (∀ s : Fin L', eWt (Cc s) (Vc s) (Vc (cycSucc hL' s)) = ↑(Ec s)) →
        0 ≤ ∑ s : Fin L', Ec s)
    (u v : Fin k → Fin m) (e0 e1 : Fin k → ℤ)
    (hE0 : ∀ t : Fin k, eWt false (u t) (v t) = ↑(e0 t))
    (hE1 : ∀ t : Fin k, eWt true (v t) (u (cycSucc hk t)) = ↑(e1 t))
    (hCneg : (∑ t : Fin k, (e0 t + e1 t)) < 0) :
    ∀ π : Equiv.Perm (Fin k), π ≠ 1 →
      (∑ t : Fin k, eWt false (u t) (v t)) <
      (∑ t : Fin k, eWt false (u t) (v (π t))) := by
  have hchord_nn : ∀ (t p : Fin k) (c1 : ℤ), p ≠ t →
      eWt false (u t) (v p) = ↑c1 →
      0 ≤ c1 + (∑ r : Fin k, if inCycArc p t r then e1 r else 0) +
        (∑ r : Fin k, if inCycArc p t r ∧ r ≠ p then e0 r else 0) := by
    intro t p c1 hpt hc1
    let d : Nat := cycDist p t
    have hd_pos : 0 < d := cycDist_pos_of_ne hpt
    have hd_lt : d < k := cycDist_lt hk p t
    have h2d_pos : 0 < 2 * d := by omega
    have h2d_lt : 2 * d < 2 * k := by omega
    let rAt : Nat → Fin k := fun j => ⟨(p.val + j) % k, Nat.mod_lt _ hk⟩
    let Vc : Fin (2 * d) → Fin m := fun s =>
      if s.val = 0 then u t
      else if s.val % 2 = 1 then v (rAt (s.val / 2))
      else u (rAt (s.val / 2))
    let Cc : Fin (2 * d) → Bool := fun s => s.val % 2 == 1
    let Ec : Fin (2 * d) → ℤ := fun s =>
      if s.val = 0 then c1
      else if s.val % 2 = 1 then e1 (rAt (s.val / 2))
      else e0 (rAt (s.val / 2))
    have hrAt_succ : ∀ j : Nat, cycSucc hk (rAt j) = rAt (j + 1) := by
      intro j; apply Fin.ext; simp only [cycSucc, rAt]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hrAt_d : rAt d = t := by
      apply Fin.ext; simp only [rAt, d, cycDist]
      have h1 : p.val + (t.val + k - p.val) % k ≡ t.val [MOD k] := by
        calc
          p.val + (t.val + k - p.val) % k ≡ p.val + (t.val + k - p.val) [MOD k] :=
            Nat.ModEq.add_left p.val (Nat.mod_modEq _ _)
          _ = t.val + k := by omega
          _ ≡ t.val [MOD k] := Nat.add_mod_right t.val k
      have h2 : (p.val + (t.val + k - p.val) % k) % k = t.val % k := h1
      rwa [Nat.mod_eq_of_lt t.isLt] at h2
    have hEc_ok : ∀ s : Fin (2 * d),
        eWt (Cc s) (Vc s) (Vc (cycSucc h2d_pos s)) = ↑(Ec s) := by
      intro s
      by_cases hs0 : s.val = 0
      · have hsc : (cycSucc h2d_pos s).val = 1 := by
          simp only [cycSucc, hs0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hr0 : rAt 0 = p := Fin.ext (by simp [rAt, Nat.mod_eq_of_lt p.isLt])
        simp only [Cc, Vc, Ec, hs0, hsc, ↓reduceIte, beq_iff_eq, show (0 : Nat) % 2 ≠ 1 by omega,
          show (1 : Nat) ≠ 0 by omega, show (1 : Nat) % 2 = 1 by omega, show (1 : Nat) / 2 = 0 by omega,
          hr0]
        exact hc1
      · by_cases hodd : s.val % 2 = 1
        · by_cases hlast : s.val + 1 < 2 * d
          · have hsc : (cycSucc h2d_pos s).val = s.val + 1 := by
              simp [cycSucc, Nat.mod_eq_of_lt hlast]
            have hsc_even : (s.val + 1) % 2 ≠ 1 := by omega
            have hdiv : (s.val + 1) / 2 = s.val / 2 + 1 := by omega
            simp only [Cc, Vc, Ec, hs0, hodd, hsc, hsc_even, show s.val + 1 ≠ 0 by omega,
              ↓reduceIte, beq_iff_eq, hdiv, ← hrAt_succ]
            exact hE1 (rAt (s.val / 2))
          · have hseq : s.val + 1 = 2 * d := by omega
            have hsc : (cycSucc h2d_pos s).val = 0 := by simp [cycSucc, hseq]
            have hdiv : s.val / 2 + 1 = d := by omega
            have hr_end : cycSucc hk (rAt (s.val / 2)) = t := by rw [hrAt_succ, hdiv, hrAt_d]
            simp only [Cc, Vc, Ec, hs0, hodd, hsc, ↓reduceIte, beq_iff_eq]
            rw [← hr_end]
            exact hE1 (rAt (s.val / 2))
        · have hlast : s.val + 1 < 2 * d := by omega
          have hsc : (cycSucc h2d_pos s).val = s.val + 1 := by
            simp [cycSucc, Nat.mod_eq_of_lt hlast]
          have hsc_odd : (s.val + 1) % 2 = 1 := by omega
          have hdiv : (s.val + 1) / 2 = s.val / 2 := by omega
          have hbeq : (s.val % 2 == 1) = false := by simp [hodd]
          simp only [Cc, Vc, Ec, hs0, hodd, hbeq, hsc, hsc_odd, show s.val + 1 ≠ 0 by omega,
            ↓reduceIte, hdiv]
          exact hE0 (rAt (s.val / 2))
    have hnn := hshort_nn (2 * d) h2d_pos h2d_lt Vc Cc Ec hEc_ok
    have hsum_Ec : (∑ s : Fin (2 * d), Ec s) =
        c1 + (∑ r : Fin k, if inCycArc p t r then e1 r else 0) +
        (∑ r : Fin k, if inCycArc p t r ∧ r ≠ p then e0 r else 0) := by
      have hbij_even : (∑ j : Fin d, e1 (rAt j.val)) =
          ∑ r : Fin k, if inCycArc p t r then e1 r else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin d) _ => rAt j.val) ?_ ?_ ?_ ?_
        · intro j _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt, ?_⟩
          dsimp only [cycDist, rAt]
          have hjlt : j.val < k := j.isLt.trans hd_lt
          by_cases hc : p.val + j.val < k
          · rw [Nat.mod_eq_of_lt hc]
            have : p.val + j.val + k - p.val = j.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]; exact j.isLt
          · have hmod : (p.val + j.val) % k = p.val + j.val - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have : p.val + j.val - k + k - p.val = j.val := by omega
            rw [this, Nat.mod_eq_of_lt hjlt]; exact j.isLt
        · intro a _ b _ hab
          have hv := congrArg Fin.val hab; dsimp only [rAt] at hv
          have ha : a.val < k := a.isLt.trans hd_lt
          have hb : b.val < k := b.isLt.trans hd_lt
          apply Fin.ext
          by_cases hc1' : p.val + a.val < k <;> by_cases hc2' : p.val + b.val < k
          · rw [Nat.mod_eq_of_lt hc1', Nat.mod_eq_of_lt hc2'] at hv; omega
          · rw [Nat.mod_eq_of_lt hc1', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc2'] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · intro r hr
          have hrc := (Finset.mem_filter.mp hr).2
          refine ⟨⟨cycDist p r, hrc.2⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; simp only [rAt, cycDist]
          have hm : p.val + (r.val + k - p.val) % k ≡ r.val [MOD k] := by
            calc
              p.val + (r.val + k - p.val) % k ≡ p.val + (r.val + k - p.val) [MOD k] :=
                Nat.ModEq.add_left p.val (Nat.mod_modEq _ _)
              _ = r.val + k := by omega
              _ ≡ r.val [MOD k] := Nat.add_mod_right r.val k
          have hm' : (p.val + (r.val + k - p.val) % k) % k = r.val % k := hm
          rwa [Nat.mod_eq_of_lt r.isLt] at hm'
        · intro _ _; rfl
      have hbij_odd : (∑ j : Fin d, if j.val = 0 then 0 else e0 (rAt j.val)) =
          ∑ r : Fin k, if inCycArc p t r ∧ r ≠ p then e0 r else 0 := by
        have hL : (∑ j : Fin d, if j.val = 0 then 0 else e0 (rAt j.val)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val ≠ 0), e0 (rAt j.val) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _; by_cases h : j.val = 0 <;> simp [h]
        rw [hL, ← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin d) _ => rAt j.val) ?_ ?_ ?_ ?_
        · intro j hj
          have hj0 : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
          have hdist : cycDist p (rAt j.val) = j.val := by
            dsimp only [cycDist, rAt]
            have hjlt : j.val < k := j.isLt.trans hd_lt
            by_cases hc : p.val + j.val < k
            · rw [Nat.mod_eq_of_lt hc]
              have : p.val + j.val + k - p.val = j.val + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
            · have hmod : (p.val + j.val) % k = p.val + j.val - k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
              have : p.val + j.val - k + k - p.val = j.val := by omega
              rw [this, Nat.mod_eq_of_lt hjlt]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hpt, hdist.symm ▸ j.isLt⟩, ?_⟩
          intro heq; rw [heq, cycDist_self] at hdist; omega
        · intro a _ b _ hab
          have hv := congrArg Fin.val hab; dsimp only [rAt] at hv
          have ha : a.val < k := a.isLt.trans hd_lt
          have hb : b.val < k := b.isLt.trans hd_lt
          apply Fin.ext
          by_cases hc1' : p.val + a.val < k <;> by_cases hc2' : p.val + b.val < k
          · rw [Nat.mod_eq_of_lt hc1', Nat.mod_eq_of_lt hc2'] at hv; omega
          · rw [Nat.mod_eq_of_lt hc1', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc2'] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · intro r hr
          have ⟨hrc, hrp⟩ := (Finset.mem_filter.mp hr).2
          have hdpos : 0 < cycDist p r := cycDist_pos_of_ne hrp.symm
          refine ⟨⟨cycDist p r, hrc.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          apply Fin.ext; simp only [rAt, cycDist]
          have hm : p.val + (r.val + k - p.val) % k ≡ r.val [MOD k] := by
            calc
              p.val + (r.val + k - p.val) % k ≡ p.val + (r.val + k - p.val) [MOD k] :=
                Nat.ModEq.add_left p.val (Nat.mod_modEq _ _)
              _ = r.val + k := by omega
              _ ≡ r.val [MOD k] := Nat.add_mod_right r.val k
          have hm' : (p.val + (r.val + k - p.val) % k) % k = r.val % k := hm
          rwa [Nat.mod_eq_of_lt r.isLt] at hm'
        · intro _ _; rfl
      let e2 : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
        Equiv.ofBijective
          (Sum.elim (fun j : Fin d => (⟨2 * j.val, by omega⟩ : Fin (2 * d)))
            (fun j : Fin d => (⟨2 * j.val + 1, by omega⟩ : Fin (2 * d))))
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
            intro a b hab
            have hv := congrArg Fin.val hab
            rcases a with j1 | j1 <;> rcases b with j2 | j2 <;> simp at hv
            · exact congrArg Sum.inl (Fin.ext (by omega))
            · omega
            · omega
            · exact congrArg Sum.inr (Fin.ext (by omega))
          , by simp; omega⟩)
      rw [← Equiv.sum_comp e2 Ec, Fintype.sum_sum_type]
      have hL_part : (∑ j : Fin d, Ec (e2 (Sum.inl j))) =
          c1 + ∑ j : Fin d, if j.val = 0 then 0 else e0 (rAt j.val) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd_pos⟩ : Fin d)),
          ← Finset.add_sum_erase _ (fun j : Fin d => if j.val = 0 then 0 else e0 (rAt j.val))
            (Finset.mem_univ (⟨0, hd_pos⟩ : Fin d))]
        simp only [e2, Equiv.ofBijective_apply, Sum.elim_inl, Ec, mul_zero, ↓reduceIte, zero_add]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [hj0, show 2 * j.val ≠ 0 by omega, show (2 * j.val) % 2 ≠ 1 by omega]
      have hR_part : (∑ j : Fin d, Ec (e2 (Sum.inr j))) = ∑ j : Fin d, e1 (rAt j.val) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [e2, Equiv.ofBijective_apply, Sum.elim_inr, Ec,
          show 2 * j.val + 1 ≠ 0 by omega, show (2 * j.val + 1) % 2 = 1 by omega,
          show (2 * j.val + 1) / 2 = j.val by omega]
      rw [hL_part, hR_part, hbij_even, hbij_odd]
      ring
    linarith
  intro π hπ
  by_contra hnotlt
  push Not at hnotlt
  have hlhs : ∑ t : Fin k, eWt false (u t) (v t) = ↑(∑ t : Fin k, e0 t) := by
    simp_rw [hE0]; exact (withTop_coe_sum Finset.univ e0).symm
  rw [hlhs] at hnotlt
  have hfinπ : ∀ t : Fin k, ∃ c1 : ℤ, eWt false (u t) (v (π t)) = ↑c1 := by
    intro t
    cases h : eWt false (u t) (v (π t)) with
    | top =>
      have htop : (∑ s : Fin k, eWt false (u s) (v (π s))) = ⊤ :=
        (withTop_sum_eq_top_iff Finset.univ _).mpr ⟨t, Finset.mem_univ t, h⟩
      rw [htop] at hnotlt
      exact (WithTop.coe_ne_top (top_unique hnotlt)).elim
    | coe c1 => exact ⟨c1, rfl⟩
  let w1 : Fin k → Fin k → ℤ := fun a b =>
    match eWt false (u a) (v b) with | ⊤ => 0 | WithTop.some z => z
  let w2 : Fin k → Fin k → ℤ := fun r _ => e1 r
  have hw1_diag : ∀ t : Fin k, w1 t t = e0 t := fun t => by simp [w1, hE0 t]
  have hw1_π : ∀ t : Fin k, eWt false (u t) (v (π t)) = ↑(w1 t (π t)) := fun t => by
    obtain ⟨c1, hc1⟩ := hfinπ t; simp [w1, hc1]
  have hsum_π_le : (∑ t : Fin k, w1 t (π t)) ≤ ∑ t : Fin k, w1 t t := by
    simp_rw [hw1_π] at hnotlt
    rw [← withTop_coe_sum, WithTop.coe_le_coe] at hnotlt
    simpa [hw1_diag] using hnotlt
  have hCneg' : (∑ t : Fin k, (w1 t t + w2 t (cycSucc hk t))) < 0 := by
    simpa [hw1_diag, w2] using hCneg
  obtain ⟨t, htne, hneg_ch⟩ := winding_chord_cycle_neg hk w1 w2 π hπ hCneg' hsum_π_le
  have hnn := hchord_nn t (π t) (w1 t (π t)) htne (hw1_π t)
  simp only [w2, hw1_diag] at hneg_ch
  linarith

private theorem no_neg_cycle_in_combined_exchange {m : Nat} (_hm : 0 < m)
    {f1 f2 : (Fin m → ℤ) → WithTop ℤ} (hf1 : IsMConvex f1) (hf2 : IsMConvex f2)
    {x : Fin m → ℤ} {v1 v2 : ℤ} (hv1 : f1 x = ↑v1) (hv2 : f2 x = ↑v2)
    (hmin : ∀ y : Fin m → ℤ, f1 x + f2 x ≤ f1 y + f2 y) :
    let w : Fin m → Fin m → WithTop ℤ := fun u v =>
      min (exWeight f1 x v1 u v) (exWeight f2 x v2 v u)
    ∀ (u : Fin m) (cyc : List (Fin m)), 0 < cyc.length → cyc.getLastD u = u →
      ∀ c : ℤ, walkWt w u cyc = ↑c → 0 ≤ c := by
  intro w
  let eWt (col : Bool) (a b : Fin m) : WithTop ℤ :=
    if col then exWeight f2 x v2 b a else exWeight f1 x v1 a b
  have heWt_self : ∀ col a, eWt col a a = (0 : ℤ) := by
    intro col a; cases col <;> simp [eWt, exWeight_self, hv1, hv2]
  have heWt_tri : ∀ col a b c, eWt col a c ≤ eWt col a b + eWt col b c := by
    intro col a b c
    cases col
    · exact exWeight_triangle hf1 hv1 a b c
    · simpa [eWt, add_comm] using exWeight_triangle hf2 hv2 c b a
  -- Step 1: Extract a `Fin L`-indexed colored cycle from any closed finite walk.
  have hwalk_to_cyc : ∀ (u : Fin m) (cyc : List (Fin m)) (c : ℤ),
      (hL : 0 < cyc.length) → cyc.getLastD u = u → walkWt w u cyc = ↑c →
      ∃ (V : Fin cyc.length → Fin m) (C : Fin cyc.length → Bool) (E : Fin cyc.length → ℤ),
        (∀ t : Fin cyc.length, eWt (C t) (V t) (V (cycSucc hL t)) = ↑(E t)) ∧
        (∑ t : Fin cyc.length, E t) = c := by
    have hwalk_edges : ∀ (u : Fin m) (p : List (Fin m)) (c : ℤ), walkWt w u p = ↑c →
        ∃ (C : Fin p.length → Bool) (E : Fin p.length → ℤ),
          (∀ t : Fin p.length,
            let src := match htv : t.val with | 0 => u | j + 1 => p.get ⟨j, by omega⟩
            let dst := p.get t
            eWt (C t) src dst = ↑(E t)) ∧
          (∑ t : Fin p.length, E t) = c := by
      intro u p
      induction p generalizing u with
      | nil =>
        intro c hc; simp [walkWt] at hc
        exact ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, by simp [hc]⟩
      | cons v rest ih =>
        intro c hc
        simp only [walkWt] at hc
        cases hw1 : w u v with
        | top => rw [hw1] at hc; simp at hc
        | coe cw =>
          cases hrest : walkWt w v rest with
          | top => rw [hrest] at hc; simp at hc
          | coe cr =>
            rw [hw1, hrest, ← WithTop.coe_add, WithTop.coe_eq_coe] at hc
            obtain ⟨C', E', hE', hsum'⟩ := ih v cr hrest
            have hcol : ∃ col : Bool, eWt col u v = ↑cw := by
              rcases min_choice (exWeight f1 x v1 u v) (exWeight f2 x v2 v u) with h | h
              · exact ⟨false, by simpa [eWt, w, h] using hw1⟩
              · exact ⟨true, by simpa [eWt, w, h] using hw1⟩
            obtain ⟨col, hcol_eq⟩ := hcol
            let C : Fin (rest.length + 1) → Bool := Fin.cons col C'
            let E : Fin (rest.length + 1) → ℤ := Fin.cons cw E'
            refine ⟨C, E, ?_, ?_⟩
            · intro t
              refine Fin.cases ?_ ?_ t
              · simpa [C, E] using hcol_eq
              · intro t'
                rcases t' with ⟨val, hval⟩
                have ht' := hE' ⟨val, hval⟩
                simp only [C, E, Fin.cons_succ, Fin.val_succ, List.get_eq_getElem,
                  List.getElem_cons_succ]
                cases val with
                | zero =>
                  simpa [List.get_eq_getElem] using ht'
                | succ j =>
                  simpa [List.get_eq_getElem] using ht'
            · change (∑ t : Fin (rest.length + 1), Fin.cons cw E' t) = c
              rw [Fin.sum_univ_succ]; simp [hsum', hc]
    intro u cyc c hL hlast hwt
    obtain ⟨C, E, hE, hsum⟩ := hwalk_edges u cyc c hwt
    let V : Fin cyc.length → Fin m := fun t =>
      match htv : t.val with
      | 0 => u
      | j + 1 => cyc.get ⟨j, by omega⟩
    refine ⟨V, C, E, ?_, hsum⟩
    intro t
    have hdst : cyc.get t = V (cycSucc hL t) := by
      by_cases hlt : t.val + 1 < cyc.length
      · simp [V, cycSucc, Nat.mod_eq_of_lt hlt]
      · have heq : t.val + 1 = cyc.length := by omega
        have h0 : cycSucc hL t = ⟨0, hL⟩ := Fin.ext (by simp [cycSucc, heq])
        rw [h0]
        dsimp only [V]
        rw [getLastD_eq_getElem_last cyc u hL] at hlast
        rw [← hlast, List.get_eq_getElem]
        congr 1; omega
    rw [← hdst]
    exact hE t
  -- Step 2: Strong induction on cycle length `L > 0`.
  suffices hno_cyc : ∀ L : Nat, (hL : 0 < L) →
      ∀ (V : Fin L → Fin m) (C : Fin L → Bool) (E : Fin L → ℤ),
        (∀ t : Fin L, eWt (C t) (V t) (V (cycSucc hL t)) = ↑(E t)) →
        0 ≤ ∑ t : Fin L, E t by
    intro u cyc hL hlast c hwt
    obtain ⟨V, C, E, hE, hsum⟩ := hwalk_to_cyc u cyc c hL hlast hwt
    rw [← hsum]
    exact hno_cyc cyc.length hL V C E hE
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL V C E hE
    by_contra hneg
    push Not at hneg
    have hL2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      subst hL1
      have h0 : cycSucc hL ⟨0, hL⟩ = ⟨0, hL⟩ := Fin.ext (by simp [cycSucc])
      have he0 := hE ⟨0, hL⟩
      rw [h0, heWt_self, WithTop.coe_eq_coe] at he0
      have hsum : (∑ t : Fin 1, E t) = E ⟨0, hL⟩ := by simp
      omega
    -- Sub-step A: `V` is injective.
    have hVinj : Function.Injective V := by
      intro a b hVab
      by_contra hab
      let d1 : Nat := cycDist a b
      let d2 : Nat := L - d1
      have hd1_pos : 0 < d1 := cycDist_pos_of_ne hab
      have hd1_lt : d1 < L := cycDist_lt hL a b
      have hd2_pos : 0 < d2 := by omega
      have hd2_lt : d2 < L := by omega
      let shift1 : Fin d1 → Fin L := fun s => ⟨(a.val + s.val) % L, Nat.mod_lt _ hL⟩
      let shift2 : Fin d2 → Fin L := fun s => ⟨(b.val + s.val) % L, Nat.mod_lt _ hL⟩
      have hsh1_succ : ∀ s : Fin d1,
          V (shift1 (cycSucc hd1_pos s)) = V (cycSucc hL (shift1 s)) := by
        intro s
        by_cases hlast : s.val + 1 < d1
        · congr 1; apply Fin.ext
          simp only [shift1, cycSucc, Nat.mod_eq_of_lt hlast]
          rw [Nat.add_mod ((a.val + s.val) % L), Nat.mod_mod, ← Nat.add_mod, add_assoc]
        · have hseq : s.val + 1 = d1 := by omega
          have h0 : cycSucc hd1_pos s = ⟨0, hd1_pos⟩ := Fin.ext (by simp [cycSucc, hseq])
          rw [h0]
          have hsh0 : shift1 ⟨0, hd1_pos⟩ = a := Fin.ext (by simp [shift1, Nat.mod_eq_of_lt a.isLt])
          have hshb : cycSucc hL (shift1 s) = b := by
            apply Fin.ext; simp only [shift1, cycSucc]
            have h1 : (a.val + s.val) % L + 1 ≡ a.val + (s.val + 1) [MOD L] := by
              calc
                (a.val + s.val) % L + 1 ≡ (a.val + s.val) + 1 [MOD L] :=
                  Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
                _ = a.val + (s.val + 1) := by ring
            have h2 : a.val + d1 ≡ b.val [MOD L] := by
              dsimp only [d1, cycDist]
              calc
                a.val + ((b.val + L - a.val) % L) ≡ a.val + (b.val + L - a.val) [MOD L] :=
                  Nat.ModEq.add_left a.val (Nat.mod_modEq _ _)
                _ = b.val + L := by omega
                _ ≡ b.val [MOD L] := Nat.add_mod_right b.val L
            have h3 : ((a.val + s.val) % L + 1) % L = b.val % L :=
              h1.trans (by rw [hseq]; exact h2)
            rwa [Nat.mod_eq_of_lt b.isLt] at h3
          rw [hsh0, hshb, hVab]
      have hsh2_succ : ∀ s : Fin d2,
          V (shift2 (cycSucc hd2_pos s)) = V (cycSucc hL (shift2 s)) := by
        intro s
        by_cases hlast : s.val + 1 < d2
        · congr 1; apply Fin.ext
          simp only [shift2, cycSucc, Nat.mod_eq_of_lt hlast]
          rw [Nat.add_mod ((b.val + s.val) % L), Nat.mod_mod, ← Nat.add_mod, add_assoc]
        · have hseq : s.val + 1 = d2 := by omega
          have h0 : cycSucc hd2_pos s = ⟨0, hd2_pos⟩ := Fin.ext (by simp [cycSucc, hseq])
          rw [h0]
          have hsh0 : shift2 ⟨0, hd2_pos⟩ = b := Fin.ext (by simp [shift2, Nat.mod_eq_of_lt b.isLt])
          have hsha : cycSucc hL (shift2 s) = a := by
            apply Fin.ext; simp only [shift2, cycSucc]
            have h1 : (b.val + s.val) % L + 1 ≡ b.val + d2 [MOD L] := by
              calc
                (b.val + s.val) % L + 1 ≡ (b.val + s.val) + 1 [MOD L] :=
                  Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
                _ = b.val + d2 := by omega
            have hd1_add : a.val + d1 ≡ b.val [MOD L] := by
              calc
                a.val + (b.val + L - a.val) % L ≡ a.val + (b.val + L - a.val) [MOD L] :=
                  Nat.ModEq.add_left a.val (Nat.mod_modEq _ _)
                _ = b.val + L := by omega
                _ ≡ b.val [MOD L] := Nat.add_mod_right b.val L
            have h2 : b.val + d2 ≡ a.val [MOD L] := by
              calc
                b.val + d2 ≡ (a.val + d1) + d2 [MOD L] := Nat.ModEq.add_right d2 hd1_add.symm
                _ = a.val + L := by omega
                _ ≡ a.val [MOD L] := Nat.add_mod_right a.val L
            have h3 : ((b.val + s.val) % L + 1) % L = a.val % L := h1.trans h2
            rwa [Nat.mod_eq_of_lt a.isLt] at h3
          rw [hsh0, hsha, hVab]
      have hnn1 : 0 ≤ ∑ s : Fin d1, E (shift1 s) :=
        ih d1 hd1_lt hd1_pos (V ∘ shift1) (C ∘ shift1) (E ∘ shift1)
          (fun s => by simp only [Function.comp_apply, hsh1_succ s]; exact hE (shift1 s))
      have hnn2 : 0 ≤ ∑ s : Fin d2, E (shift2 s) :=
        ih d2 hd2_lt hd2_pos (V ∘ shift2) (C ∘ shift2) (E ∘ shift2)
          (fun s => by simp only [Function.comp_apply, hsh2_succ s]; exact hE (shift2 s))
      have hpart : (∑ s : Fin d1, E (shift1 s)) + (∑ s : Fin d2, E (shift2 s)) = ∑ t : Fin L, E t := by
        let e : Fin d1 ⊕ Fin d2 ≃ Fin L :=
          Equiv.ofBijective (Sum.elim shift1 shift2)
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
              intro x y hxy
              have hda : ∀ s : Fin d1, cycDist a (shift1 s) = s.val := by
                intro s; dsimp only [cycDist, shift1]
                have hlt : s.val < L := s.isLt.trans hd1_lt
                by_cases c1 : a.val + s.val < L
                · rw [Nat.mod_eq_of_lt c1]
                  have : a.val + s.val + L - a.val = s.val + L := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
                · have hmod : (a.val + s.val) % L = a.val + s.val - L := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hmod]
                  have : a.val + s.val - L + L - a.val = s.val := by omega
                  rw [this, Nat.mod_eq_of_lt hlt]
              have hdb : ∀ s : Fin d2, cycDist a (shift2 s) = d1 + s.val := by
                intro s; unfold cycDist shift2
                have hlt : d1 + s.val < L := by omega
                have hd1_eq : (b.val + L - a.val) % L = d1 := rfl
                have hm1 : (b.val + s.val) % L + L - a.val ≡ b.val + s.val + L - a.val [MOD L] := by
                  by_cases c1 : b.val + s.val < L
                  · rw [Nat.mod_eq_of_lt c1]
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    have : b.val + s.val + L - a.val = (b.val + s.val - L + L - a.val) + L := by omega
                    rw [this]; exact (Nat.add_mod_right _ L).symm
                have hm2 : b.val + s.val + L - a.val ≡ d1 + s.val [MOD L] := by
                  have : b.val + s.val + L - a.val = (b.val + L - a.val) + s.val := by omega
                  rw [this, ← hd1_eq]
                  exact Nat.ModEq.add_right s.val (Nat.mod_modEq _ _).symm
                have hm3 : ((b.val + s.val) % L + L - a.val) % L = (d1 + s.val) % L := hm1.trans hm2
                rwa [Nat.mod_eq_of_lt hlt] at hm3
              rcases x with s1 | s2 <;> rcases y with t1 | t2
              · have h1 := hda s1; have h2 := hda t1
                rw [show shift1 s1 = shift1 t1 from hxy] at h1
                exact congrArg Sum.inl (Fin.ext (by omega))
              · exfalso
                have h1 := hda s1; have h2 := hdb t2
                rw [show shift1 s1 = shift2 t2 from hxy] at h1; omega
              · exfalso
                have h1 := hda t1; have h2 := hdb s2
                rw [show shift1 t1 = shift2 s2 from hxy.symm] at h1; omega
              · have h1 := hdb s2; have h2 := hdb t2
                rw [show shift2 s2 = shift2 t2 from hxy] at h1
                exact congrArg Sum.inr (Fin.ext (by omega))
            , by simp; omega⟩)
        rw [← Equiv.sum_comp e E, Fintype.sum_sum_type]; rfl
      linarith
    -- Sub-step B: Colors strictly alternate.
    have hCalt : ∀ t : Fin L, C (cycSucc hL t) ≠ C t := by
      intro t₀ hsame
      have htri := heWt_tri (C t₀) (V t₀) (V (cycSucc hL t₀)) (V (cycSucc hL (cycSucc hL t₀)))
      have hE2 := hE (cycSucc hL t₀)
      rw [hsame] at hE2
      rw [hE t₀, hE2, ← WithTop.coe_add] at htri
      cases hshort : eWt (C t₀) (V t₀) (V (cycSucc hL (cycSucc hL t₀))) with
      | top =>
        rw [hshort] at htri
        exact (WithTop.coe_ne_top (top_unique htri)).elim
      | coe cshort =>
        rw [hshort, WithTop.coe_le_coe] at htri
        let L' := L - 1
        have hL'_pos : 0 < L' := by omega
        have hL'_lt : L' < L := by omega
        let idx : Fin L' → Fin L := fun s =>
          if s.val = 0 then t₀
          else ⟨(t₀.val + s.val + 1) % L, Nat.mod_lt _ hL⟩
        let E' : Fin L' → ℤ := fun s => if s.val = 0 then cshort else E (idx s)
        have hE'_ok : ∀ s : Fin L',
            eWt (C (idx s)) (V (idx s)) (V (idx (cycSucc hL'_pos s))) = ↑(E' s) := by
          intro s
          by_cases hs0 : s.val = 0
          · simp only [E', idx, hs0, ↓reduceIte]
            by_cases hL'1 : L' = 1
            · have hsc : cycSucc hL'_pos s = ⟨0, hL'_pos⟩ :=
                Fin.ext (by simp [cycSucc, hL'1, Nat.mod_one])
              have hsc2 : cycSucc hL (cycSucc hL t₀) = t₀ := by
                apply Fin.ext; simp only [cycSucc]
                have hL2' : L = 2 := by omega
                have ht0 : t₀.val < 2 := hL2' ▸ t₀.isLt
                generalize t₀.val = v at ht0 ⊢
                rw [hL2']; omega
              simp only [hsc, hsc2] at hshort ⊢; exact hshort
            · have hsc : (cycSucc hL'_pos s).val = 1 := by
                simp only [cycSucc, hs0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
              simp only [show (cycSucc hL'_pos s).val ≠ 0 by omega, ↓reduceIte, hsc]
              have heq_idx : (⟨(t₀.val + 1 + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
                  cycSucc hL (cycSucc hL t₀) := by
                apply Fin.ext; simp only [cycSucc]
                symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [heq_idx]; exact hshort
          · simp only [E', hs0, ↓reduceIte]
            have hnext : idx (cycSucc hL'_pos s) = cycSucc hL (idx s) := by
              by_cases hlast : s.val + 1 < L'
              · have hsc : (cycSucc hL'_pos s).val = s.val + 1 := by
                  simp [cycSucc, Nat.mod_eq_of_lt hlast]
                apply Fin.ext
                simp only [idx, hs0, show (cycSucc hL'_pos s).val ≠ 0 by omega, ↓reduceIte]
                rw [hsc]; simp only [cycSucc]
                symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                apply congrArg (· % L); ring
              · have hseq : s.val + 1 = L' := by omega
                have hsc : (cycSucc hL'_pos s).val = 0 := by simp [cycSucc, hseq]
                apply Fin.ext
                simp only [idx, hs0, ↓reduceIte]
                rw [hsc]; simp only [↓reduceIte, cycSucc]
                have h1 : (t₀.val + s.val + 1) % L + 1 ≡ t₀.val + L [MOD L] := by
                  calc
                    (t₀.val + s.val + 1) % L + 1 ≡ (t₀.val + s.val + 1) + 1 [MOD L] :=
                      Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
                    _ = t₀.val + L := by omega
                have h2 : ((t₀.val + s.val + 1) % L + 1) % L = t₀.val % L :=
                  h1.trans (Nat.add_mod_right t₀.val L)
                exact (h2.trans (Nat.mod_eq_of_lt t₀.isLt)).symm
            rw [hnext]; exact hE (idx s)
        have hnn' : 0 ≤ ∑ s : Fin L', E' s :=
          ih L' hL'_lt hL'_pos (V ∘ idx) (C ∘ idx) E' hE'_ok
        have hsum_le : (∑ s : Fin L', E' s) ≤ ∑ t : Fin L, E t := by
          let shift : Fin L → Fin L := fun r => ⟨(t₀.val + r.val) % L, Nat.mod_lt _ hL⟩
          have hsh_bij : Function.Bijective shift :=
            (Fintype.bijective_iff_injective_and_card shift).mpr ⟨by
              intro r1 r2 hr; have hv := congrArg Fin.val hr; dsimp only [shift] at hv; apply Fin.ext
              by_cases c1 : t₀.val + r1.val < L <;> by_cases c2 : t₀.val + r2.val < L
              · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
              · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            , rfl⟩
          let eSh := Equiv.ofBijective shift hsh_bij
          rw [← Equiv.sum_comp eSh E]
          have hsh0 : eSh ⟨0, hL⟩ = t₀ := Fin.ext (by simp [eSh, shift, Nat.mod_eq_of_lt t₀.isLt])
          have hsh1 : eSh ⟨1, by omega⟩ = cycSucc hL t₀ := Fin.ext (by simp [eSh, shift, cycSucc])
          have hsplitE : (∑ r : Fin L, E (eSh r)) =
              E t₀ + E (cycSucc hL t₀) + ∑ s : Fin L', if s.val = 0 then 0 else E (idx s) := by
            let r0 : Fin L := ⟨0, hL⟩
            let r1 : Fin L := ⟨1, by omega⟩
            have hr01 : r1 ≠ r0 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr01, Finset.mem_univ r1⟩),
              hsh0, hsh1, ← add_assoc]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hL'_pos⟩ : Fin L'))]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_bij (fun (r : Fin L) _ => (⟨r.val - 1, by omega⟩ : Fin L')) ?_ ?_ ?_ ?_
            · intro r hr
              have hr1 : r ≠ r1 := (Finset.mem_erase.mp hr).1
              have hr0 : r ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have hv0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
              have hv1 : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
              exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                Finset.mem_univ _⟩
            · intro a ha b hb hab
              have ha0 : a ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              have hb0 : b ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
              have hval := congrArg Fin.val hab; dsimp at hval
              have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
              have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
              exact Fin.ext (by omega)
            · intro s hs
              have hs0 : s.val ≠ 0 := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
              refine ⟨⟨s.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
              exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [r1] at this; omega,
                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [r0] at this,
                  Finset.mem_univ _⟩⟩
            · intro r hr
              have hr1 : r ≠ r1 := (Finset.mem_erase.mp hr).1
              have hr0 : r ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have hv0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
              have hv1 : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
              have hne0 : r.val - 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, idx, eSh, Equiv.ofBijective_apply, shift]
              congr 1; apply Fin.ext; dsimp; congr 1; omega
          have hsplitE' : (∑ s : Fin L', E' s) =
              cshort + ∑ s : Fin L', if s.val = 0 then 0 else E (idx s) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hL'_pos⟩ : Fin L')),
              ← Finset.add_sum_erase _ (fun s : Fin L' => if s.val = 0 then 0 else E (idx s))
                (Finset.mem_univ (⟨0, hL'_pos⟩ : Fin L'))]
            simp only [E', ↓reduceIte, zero_add]
            congr 1
            apply Finset.sum_congr rfl
            intro s hs
            have hs0 : s.val ≠ 0 := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
            simp [hs0]
          rw [hsplitE, hsplitE']; linarith
        linarith
    -- Sub-step C: Even length `L = 2 * k`, extract disjoint `u, v : Fin k → Fin m`.
    have hCstep : ∀ r : Nat, (hr : r < L) → C ⟨r, hr⟩ = if r % 2 = 0 then C ⟨0, hL⟩ else !C ⟨0, hL⟩ := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ihr =>
        intro hr
        have hlt : r < L := Nat.lt_of_succ_lt hr
        have hprev := ihr hlt
        have halt := hCalt ⟨r, hlt⟩
        have hsc : cycSucc hL ⟨r, hlt⟩ = ⟨r + 1, hr⟩ := Fin.ext (by simp [cycSucc, Nat.mod_eq_of_lt hr])
        rw [hsc, hprev] at halt
        have hr2 : (r + 1) % 2 = 0 ↔ r % 2 ≠ 0 := by omega
        by_cases hpar : r % 2 = 0
        · have hpar1 : (r + 1) % 2 ≠ 0 := fun h => hr2.mp h hpar
          simp only [hpar, ↓reduceIte] at halt
          simp only [hpar1, ↓reduceIte]
          cases h0 : C ⟨0, hL⟩ <;> cases hc : C ⟨r + 1, hr⟩ <;> simp_all
        · have hpar1 : (r + 1) % 2 = 0 := hr2.mpr hpar
          simp only [hpar, ↓reduceIte] at halt
          simp only [hpar1, ↓reduceIte]
          cases h0 : C ⟨0, hL⟩ <;> cases hc : C ⟨r + 1, hr⟩ <;> simp_all
    have hLeven : L % 2 = 0 := by
      have halt := hCalt ⟨L - 1, by omega⟩
      have hsc : cycSucc hL ⟨L - 1, by omega⟩ = ⟨0, hL⟩ := by
        apply Fin.ext; simp only [cycSucc]
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      rw [hsc, hCstep (L - 1) (by omega)] at halt
      by_cases hpar : (L - 1) % 2 = 0
      · simp [hpar] at halt
      · omega
    let k : Nat := L / 2
    have hk : 0 < k := by omega
    have hL2k : 2 * k = L := by omega
    let off : Nat := if C ⟨0, hL⟩ = false then 0 else 1
    let idx0 : Fin k → Fin L := fun t => ⟨(2 * t.val + off) % L, Nat.mod_lt _ hL⟩
    let idx1 : Fin k → Fin L := fun t => ⟨(2 * t.val + off + 1) % L, Nat.mod_lt _ hL⟩
    let u : Fin k → Fin m := fun t => V (idx0 t)
    let v : Fin k → Fin m := fun t => V (idx1 t)
    have hidx0_succ : ∀ t : Fin k, cycSucc hL (idx0 t) = idx1 t := by
      intro t; apply Fin.ext; simp only [cycSucc, idx0, idx1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hidx1_succ : ∀ t : Fin k, cycSucc hL (idx1 t) = idx0 (cycSucc hk t) := by
      intro t; apply Fin.ext; simp only [cycSucc, idx0, idx1]
      by_cases hlt : t.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
      · have hteq : t.val + 1 = k := by omega
        rw [hteq, Nat.mod_self, mul_zero, zero_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : 2 * t.val + off + 1 + 1 = off + L := by omega
        rw [this, Nat.add_mod_right]
    have hC0 : ∀ t : Fin k, C (idx0 t) = false := by
      intro t
      have hpar : (2 * t.val + off) % L % 2 = off % 2 := by
        have h1 : (2 * t.val + off) % L ≡ 2 * t.val + off [MOD 2] :=
          Nat.ModEq.of_dvd (by omega : 2 ∣ L) (Nat.mod_modEq (2 * t.val + off) L)
        have h2 : 2 * t.val + off ≡ off [MOD 2] := by
          change (2 * t.val + off) % 2 = off % 2; omega
        exact h1.trans h2
      rw [hCstep ((2 * t.val + off) % L) (Nat.mod_lt _ hL), hpar]
      cases hc0 : C ⟨0, hL⟩ <;> simp [off, hc0]
    have hC1 : ∀ t : Fin k, C (idx1 t) = true := by
      intro t
      have halt := hCalt (idx0 t)
      rw [hidx0_succ t, hC0 t] at halt
      cases hc : C (idx1 t)
      · exact (halt hc).elim
      · rfl
    have hidx_inj : Function.Injective (Sum.elim idx0 idx1) := by
      intro a b hab
      have hv := congrArg Fin.val hab
      rcases a with t1 | t1 <;> rcases b with t2 | t2
      · simp only [Sum.elim_inl, idx0] at hv
        apply congrArg Sum.inl; apply Fin.ext
        have h1 : off = 0 ∨ off = 1 := by dsimp only [off]; split_ifs <;> omega
        rcases h1 with ho | ho
        · rw [ho, add_zero, add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [ho, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exfalso; have h1 := hC0 t1; have h2 := hC1 t2
        rw [show idx0 t1 = idx1 t2 from hab] at h1; rw [h1] at h2; cases h2
      · exfalso; have h1 := hC0 t2; have h2 := hC1 t1
        rw [show idx1 t1 = idx0 t2 from hab] at h2; rw [h1] at h2; cases h2
      · simp only [Sum.elim_inr, idx1] at hv
        apply congrArg Sum.inr; apply Fin.ext
        have h1 : off = 0 ∨ off = 1 := by dsimp only [off]; split_ifs <;> omega
        rcases h1 with ho | ho
        · rw [ho, add_zero, add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [ho] at hv
          by_cases c1 : 2 * t1.val + 1 + 1 < L <;> by_cases c2 : 2 * t2.val + 1 + 1 < L
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
          · rw [Nat.mod_eq_of_lt c1, show 2 * t2.val + 1 + 1 = L by omega, Nat.mod_self] at hv; omega
          · rw [show 2 * t1.val + 1 + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
          · omega
    have hu_inj : Function.Injective u := fun a b h => Sum.inl.inj (hidx_inj (hVinj h))
    have hv_inj : Function.Injective v := fun a b h => Sum.inr.inj (hidx_inj (hVinj h))
    have huv_disj : ∀ a b : Fin k, u a ≠ v b := fun a b h => Sum.inl_ne_inr (hidx_inj (hVinj h))
    have hE0 : ∀ t : Fin k, eWt false (u t) (v t) = ↑(E (idx0 t)) := by
      intro t; have h := hE (idx0 t); rw [hC0 t, hidx0_succ t] at h; simpa [u, v] using h
    have hE1 : ∀ t : Fin k, eWt true (v t) (u (cycSucc hk t)) = ↑(E (idx1 t)) := by
      intro t; have h := hE (idx1 t); rw [hC1 t, hidx1_succ t] at h; simpa [u, v] using h
    have hsum_split : (∑ t : Fin k, (E (idx0 t) + E (idx1 t))) = ∑ r : Fin L, E r := by
      let e : Fin k ⊕ Fin k ≃ Fin L :=
        Equiv.ofBijective (Sum.elim idx0 idx1)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hidx_inj, by simp; omega⟩)
      rw [← Equiv.sum_comp e E, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl
    have hCneg_k : (∑ t : Fin k, (E (idx0 t) + E (idx1 t))) < 0 := by rwa [hsum_split]
    -- Sub-step D1: Apply `alt_cycle_unique_min_matching` to `(eWt, u, v)`.
    have huniq1 : ∀ π : Equiv.Perm (Fin k), π ≠ 1 →
        (∑ t : Fin k, exWeight f1 x v1 (u t) (v t)) <
        (∑ t : Fin k, exWeight f1 x v1 (u t) (v (π t))) :=
      alt_cycle_unique_min_matching hk eWt
        (fun L' hL' hlt => ih L' (hL2k ▸ hlt) hL')
        u v (fun t => E (idx0 t)) (fun t => E (idx1 t)) hE0 hE1 hCneg_k
    -- Sub-step D2: Apply `alt_cycle_unique_min_matching` to the reversed graph `eWtSwap`!
    let eWtSwap (col : Bool) (a b : Fin m) : WithTop ℤ := eWt (!col) b a
    have hshort_swap : ∀ L' : Nat, (hL' : 0 < L') → L' < 2 * k →
        ∀ (Vc : Fin L' → Fin m) (Cc : Fin L' → Bool) (Ec : Fin L' → ℤ),
          (∀ s : Fin L', eWtSwap (Cc s) (Vc s) (Vc (cycSucc hL' s)) = ↑(Ec s)) →
          0 ≤ ∑ s : Fin L', Ec s := by
      intro L' hL' hlt Vc Cc Ec hEc
      let revL : Equiv.Perm (Fin L') :=
        Equiv.ofBijective (fun s : Fin L' => ⟨L' - 1 - s.val, by omega⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩)
      have hrevL_succ : ∀ s : Fin L', cycSucc hL' (revL (cycSucc hL' s)) = revL s := by
        intro s; apply Fin.ext; simp only [cycSucc, revL, Equiv.ofBijective_apply]
        by_cases hl : s.val + 1 < L'
        · rw [Nat.mod_eq_of_lt hl]
          have : L' - 1 - (s.val + 1) + 1 = L' - 1 - s.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · have heq : s.val + 1 = L' := by omega
          rw [heq, Nat.mod_self, Nat.sub_zero]
          have : L' - 1 + 1 = L' := by omega
          rw [this, Nat.mod_self]; omega
      let Vr : Fin L' → Fin m := fun s => Vc (revL s)
      let Cr : Fin L' → Bool := fun s => !Cc (revL (cycSucc hL' s))
      let Er : Fin L' → ℤ := fun s => Ec (revL (cycSucc hL' s))
      have hEr_ok : ∀ s : Fin L', eWt (Cr s) (Vr s) (Vr (cycSucc hL' s)) = ↑(Er s) := by
        intro s
        have h := hEc (revL (cycSucc hL' s))
        rw [hrevL_succ s] at h
        simpa [eWtSwap, Vr, Cr, Er] using h
      have hnn := ih L' (hL2k ▸ hlt) hL' Vr Cr Er hEr_ok
      let cperm : Equiv.Perm (Fin L') :=
        Equiv.ofBijective (cycSucc hL')
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
            intro a b h
            have h1 := congrArg revL h
            have h2 : revL (cycSucc hL' a) = revL (cycSucc hL' b) := h1
            have := congrArg (cycSucc hL') h2
            rw [hrevL_succ a, hrevL_succ b] at this
            exact revL.injective this
          , rfl⟩)
      have hsum_eq : (∑ s : Fin L', Er s) = ∑ s : Fin L', Ec s := by
        have h1 : (∑ s : Fin L', Ec (revL (cperm s))) = ∑ s : Fin L', Ec s :=
          Equiv.sum_comp (cperm.trans revL) Ec
        exact h1
      rwa [← hsum_eq]
    let rev : Equiv.Perm (Fin k) :=
      Equiv.ofBijective (fun t : Fin k => ⟨k - 1 - t.val, by omega⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩)
    have hrev_succ : ∀ t : Fin k, cycSucc hk (rev (cycSucc hk t)) = rev t := by
      intro t; apply Fin.ext; simp only [cycSucc, rev, Equiv.ofBijective_apply]
      by_cases hl : t.val + 1 < k
      · rw [Nat.mod_eq_of_lt hl]
        have : k - 1 - (t.val + 1) + 1 = k - 1 - t.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have heq : t.val + 1 = k := by omega
        rw [heq, Nat.mod_self, Nat.sub_zero]
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]; omega
    let u2 : Fin k → Fin m := fun t => u (cycSucc hk t)
    let u2R : Fin k → Fin m := fun r => u2 (rev r)
    let vR : Fin k → Fin m := fun r => v (rev r)
    have hE0R : ∀ r : Fin k, eWtSwap false (u2R r) (vR r) = ↑(E (idx1 (rev r))) := by
      intro r; simpa [eWtSwap, u2R, vR, u2] using hE1 (rev r)
    have hE1R : ∀ r : Fin k, eWtSwap true (vR r) (u2R (cycSucc hk r)) = ↑(E (idx0 (rev r))) := by
      intro r
      have h := hE0 (rev r)
      simpa [eWtSwap, u2R, vR, u2, hrev_succ r] using h
    have hCnegR : (∑ r : Fin k, (E (idx1 (rev r)) + E (idx0 (rev r)))) < 0 := by
      have h1 : (∑ r : Fin k, (E (idx1 (rev r)) + E (idx0 (rev r)))) =
          ∑ t : Fin k, (E (idx0 t) + E (idx1 t)) := by
        rw [Equiv.sum_comp rev (fun t => E (idx1 t) + E (idx0 t))]
        apply Finset.sum_congr rfl; intro t _; ring
      linarith
    have huniq2R := alt_cycle_unique_min_matching hk eWtSwap hshort_swap
      u2R vR (fun r => E (idx1 (rev r))) (fun r => E (idx0 (rev r))) hE0R hE1R hCnegR
    have huniq2 : ∀ π : Equiv.Perm (Fin k), π ≠ 1 →
        (∑ t : Fin k, exWeight f2 x v2 (u2 t) (v t)) <
        (∑ t : Fin k, exWeight f2 x v2 (u2 t) (v (π t))) := by
      intro π hπ
      let πR : Equiv.Perm (Fin k) := rev.trans (π.trans rev.symm)
      have hπRne : πR ≠ 1 := by
        intro h1; apply hπ; ext t
        have := congrFun (congrArg DFunLike.coe h1) (rev.symm t)
        simp only [πR, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq] at this
        have := congrArg rev this
        exact congrArg Fin.val (by simpa using this)
      have hlt := huniq2R πR hπRne
      have hL_eq : (∑ r : Fin k, eWtSwap false (u2R r) (vR r)) =
          ∑ t : Fin k, exWeight f2 x v2 (u2 t) (v t) :=
        Equiv.sum_comp rev (fun t => exWeight f2 x v2 (u2 t) (v t))
      have hR_eq : (∑ r : Fin k, eWtSwap false (u2R r) (vR (πR r))) =
          ∑ t : Fin k, exWeight f2 x v2 (u2 t) (v (π t)) := by
        have hpt : ∀ r : Fin k, eWtSwap false (u2R r) (vR (πR r)) =
            exWeight f2 x v2 (u2 (rev r)) (v (π (rev r))) := by
          intro r; simp [eWtSwap, eWt, u2R, vR, πR]
        simp_rw [hpt]
        exact Equiv.sum_comp rev (fun t => exWeight f2 x v2 (u2 t) (v (π t)))
      rwa [hL_eq, hR_eq] at hlt
    -- Sub-step E: Combine `unique_min_matching_subadd` for `f1` and `f2` at `y = x - sumVec u + sumVec v`.
    have hu2_inj : Function.Injective u2 := by
      intro a b h
      have h1 := hu_inj h
      have h2 := congrArg rev h1
      have : ∀ t : Fin k, rev (rev t) = t := fun t => Fin.ext (by simp [rev]; omega)
      have ha := hrev_succ (rev a)
      have hb := hrev_succ (rev b)
      -- Simply use injectivity of `cycSucc hk`!
      apply Fin.ext
      have hv := congrArg Fin.val h1; simp only [cycSucc] at hv
      by_cases ha' : a.val + 1 < k <;> by_cases hb' : b.val + 1 < k
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv; omega
      · rw [Nat.mod_eq_of_lt ha', show b.val + 1 = k by omega, Nat.mod_self] at hv; omega
      · rw [show a.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hv; omega
      · omega
    have hu2v_disj : ∀ a b : Fin k, u2 a ≠ v b := fun a b => huv_disj _ _
    have hfin1 : ∀ t : Fin k, exWeight f1 x v1 (u t) (v t) ≠ ⊤ := fun t => by
      simpa [eWt] using (show eWt false (u t) (v t) ≠ ⊤ by simp [hE0 t])
    have hfin2 : ∀ t : Fin k, exWeight f2 x v2 (u2 t) (v t) ≠ ⊤ := fun t => by
      simpa [eWt, u2] using (show eWt true (v t) (u (cycSucc hk t)) ≠ ⊤ by simp [hE1 t])
    have hsub1 := unique_min_matching_subadd hf1 hv1 k u v hu_inj hv_inj huv_disj hfin1 huniq1
    have hsub2 := unique_min_matching_subadd hf2 hv2 k u2 v hu2_inj hv_inj hu2v_disj hfin2 huniq2
    have hsum_u2 : sumVec u2 = sumVec u := by
      let cperm : Equiv.Perm (Fin k) :=
        Equiv.ofBijective (cycSucc hk)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b h => hu2_inj (by simpa [u2] using congrArg u h), rfl⟩)
      exact sumVec_perm_eq u cperm
    rw [hsum_u2] at hsub2
    have hcomb : f1 (x - sumVec u + sumVec v) + f2 (x - sumVec u + sumVec v) ≤
        ((v1 + v2 + ∑ t : Fin k, (E (idx0 t) + E (idx1 t)) : ℤ) : WithTop ℤ) := by
      have h1 : f1 (x - sumVec u + sumVec v) ≤ ((v1 + ∑ t : Fin k, E (idx0 t) : ℤ) : WithTop ℤ) := by
        have hs : (∑ t : Fin k, exWeight f1 x v1 (u t) (v t)) = ((∑ t : Fin k, E (idx0 t) : ℤ) : WithTop ℤ) := by
          rw [withTop_coe_sum]; apply Finset.sum_congr rfl; intro t _; simpa [eWt] using hE0 t
        rw [hs, ← WithTop.coe_add] at hsub1; exact hsub1
      have h2 : f2 (x - sumVec u + sumVec v) ≤ ((v2 + ∑ t : Fin k, E (idx1 t) : ℤ) : WithTop ℤ) := by
        have hs : (∑ t : Fin k, exWeight f2 x v2 (u (cycSucc hk t)) (v t)) =
            ((∑ t : Fin k, E (idx1 t) : ℤ) : WithTop ℤ) := by
          rw [withTop_coe_sum]; apply Finset.sum_congr rfl; intro t _; simpa [eWt] using hE1 t
        simpa [u2, hs, ← WithTop.coe_add] using hsub2
      calc
        f1 (x - sumVec u + sumVec v) + f2 (x - sumVec u + sumVec v)
            ≤ ((v1 + ∑ t : Fin k, E (idx0 t) : ℤ) : WithTop ℤ) +
              ((v2 + ∑ t : Fin k, E (idx1 t) : ℤ) : WithTop ℤ) := add_le_add h1 h2
        _ = ((v1 + v2 + ∑ t : Fin k, (E (idx0 t) + E (idx1 t)) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add, WithTop.coe_eq_coe, Finset.sum_add_distrib]; ring
    have hge := hmin (x - sumVec u + sumVec v)
    rw [hv1, hv2, ← WithTop.coe_add] at hge
    have hcontra := hge.trans hcomb
    rw [WithTop.coe_le_coe] at hcontra
    linarith

/-- **Murota's Integral Discrete Fenchel Strong Duality Theorem (Arbitrary Dimension `n`,
`murota_discrete_fenchel_strong_duality_int`, Murota '98 Thm 5.3 / Murota '03 Thm 8.21):**
Let `f, h : (Fin n → ℤ) → WithTop ℤ` be `ℤ`-valued `M^♮`-convex functions on `ℤ^n`. If `x*` attains
a finite global minimum of `f + h` (`f x* = ↑fx`, `h x* = ↑hx`, `∀ x, f x* + h x* ≤ f x + h x`),
then there exists an **integer** dual vector `p : Fin n → ℤ` such that:
1. `FenchelConjEq f p (linDot p x* - fx)` (`f^*(p) = ⟨p, x*⟩ - f(x*)`),
2. `FenchelConjEq h (fun i => -p i) (-linDot p x* - hx)` (`h^*(-p) = -⟨p, x*⟩ - h(x*)`), and
3. `-f^*(p) - h^*(-p) = fx + hx` (zero integral duality gap). -/
theorem murota_discrete_fenchel_strong_duality_int {n : Nat}
    {f h : (Fin n → ℤ) → WithTop ℤ} (hf : IsMNatConvex f) (hh : IsMNatConvex h)
    {xstar : Fin n → ℤ} {fx hx : ℤ}
    (hfx : f xstar = ↑fx) (hhx : h xstar = ↑hx)
    (hmin : ∀ x : Fin n → ℤ, f xstar + h xstar ≤ f x + h x) :
    ∃ p : Fin n → ℤ,
      FenchelConjEq f p (linDot p xstar - fx) ∧
      FenchelConjEq h (fun i => -p i) (-linDot p xstar - hx) ∧
      -(linDot p xstar - fx) - (-linDot p xstar - hx) = fx + hx := by
  let f1 := mHomogenize f
  let f2 := mHomogenize h
  let zstar := liftZeroSum xstar
  have hv1 : f1 zstar = ↑fx := by simpa [f1, zstar, mHomogenize_liftZeroSum] using hfx
  have hv2 : f2 zstar = ↑hx := by simpa [f2, zstar, mHomogenize_liftZeroSum] using hhx
  have hzmin : ∀ z : Fin (n + 1) → ℤ, f1 zstar + f2 zstar ≤ f1 z + f2 z := by
    intro z
    by_cases hs : ∑ k : Fin (n + 1), z k = 0
    · rw [hv1, hv2]
      have h1 : f1 z = f (fun i => z i.castSucc) := by simp [f1, mHomogenize, hs]
      have h2 : f2 z = h (fun i => z i.castSucc) := by simp [f2, mHomogenize, hs]
      rw [h1, h2, ← hfx, ← hhx]
      exact hmin (fun i => z i.castSucc)
    · simp [f1, f2, mHomogenize, hs]
  let w : Fin (n + 1) → Fin (n + 1) → WithTop ℤ := fun u v =>
    min (exWeight f1 zstar fx u v) (exWeight f2 zstar hx v u)
  have hnoneg := no_neg_cycle_in_combined_exchange (Nat.succ_pos n) hf hh hv1 hv2 hzmin
  obtain ⟨q, hq⟩ := bellman_ford_potential (Nat.succ_pos n) w hnoneg
  let p : Fin n → ℤ := fun i => q i.castSucc - q (Fin.last n)
  let q' : Fin (n + 1) → ℤ := Fin.snoc p 0
  have hq'_diff : ∀ u v : Fin (n + 1), q' v - q' u = q v - q u := by
    intro u v
    refine Fin.lastCases ?_ ?_ u <;> refine Fin.lastCases ?_ ?_ v
    · simp [q']
    · intro j; simp [q', p]
    · intro i; simp [q', p]
    · intro i j; simp [q', p]
  have hloc1 : IsLocallyMMinimal (tiltFn f1 q') zstar := by
    refine ⟨by simp [tiltFn, hv1], fun a b => ?_⟩
    unfold tiltFn
    rw [hv1]
    cases hfa : f1 (zstar - eVec a + eVec b) with
    | top => simp
    | coe va =>
      have hw1 : exWeight f1 zstar fx a b = ↑(va - fx) := by simp [exWeight, hfa]
      cases hw : w a b with
      | top =>
        have hle : w a b ≤ exWeight f1 zstar fx a b := min_le_left _ _
        rw [hw, hw1] at hle
        exact (WithTop.coe_ne_top (top_unique hle)).elim
      | coe cw =>
        have hcw_le : cw ≤ va - fx := by
          have hle : w a b ≤ exWeight f1 zstar fx a b := min_le_left _ _
          rw [hw, hw1, WithTop.coe_le_coe] at hle
          exact hle
        have hpot := hq a b cw hw
        have hdot : linDot q' (zstar - eVec a + eVec b) = linDot q' zstar - q' a + q' b := by
          simp only [linDot_add, linDot_sub, linDot_eVec]
        rw [hdot, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
        have hqd := hq'_diff a b
        omega
  have hloc2 : IsLocallyMMinimal (tiltFn f2 (fun k => -q' k)) zstar := by
    refine ⟨by simp [tiltFn, hv2], fun a b => ?_⟩
    unfold tiltFn
    rw [hv2]
    cases hfb : f2 (zstar - eVec a + eVec b) with
    | top => simp
    | coe vb =>
      have hw2 : exWeight f2 zstar hx a b = ↑(vb - hx) := by simp [exWeight, hfb]
      cases hw : w b a with
      | top =>
        have hle : w b a ≤ exWeight f2 zstar hx a b := min_le_right _ _
        rw [hw, hw2] at hle
        exact (WithTop.coe_ne_top (top_unique hle)).elim
      | coe cw =>
        have hcw_le : cw ≤ vb - hx := by
          have hle : w b a ≤ exWeight f2 zstar hx a b := min_le_right _ _
          rw [hw, hw2, WithTop.coe_le_coe] at hle
          exact hle
        have hpot := hq b a cw hw
        have hdot : linDot (fun k => -q' k) (zstar - eVec a + eVec b) =
            linDot (fun k => -q' k) zstar + q' a - q' b := by
          simp only [linDot_add, linDot_sub, linDot_eVec]; ring
        rw [hdot, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
        have hqd := hq'_diff b a
        omega
  have hglob1 := ((IsMConvex.tilt hf q').locallyOptimal_iff_globallyOptimal zstar).mp hloc1
  have hglob2 :=
    ((IsMConvex.tilt hh (fun k => -q' k)).locallyOptimal_iff_globallyOptimal zstar).mp hloc2
  have hdot_lift : ∀ x : Fin n → ℤ, linDot q' (liftZeroSum x) = linDot p x := by
    intro x; unfold linDot; rw [Fin.sum_univ_castSucc]; simp [q', liftZeroSum]
  have hdot_lift_neg : ∀ x : Fin n → ℤ,
      linDot (fun k => -q' k) (liftZeroSum x) = -linDot p x := by
    intro x
    have : linDot (fun k => -q' k) (liftZeroSum x) = -linDot q' (liftZeroSum x) := by
      simp only [linDot, smul_neg, Finset.sum_neg_distrib]
    rw [this, hdot_lift]
  refine ⟨p, ⟨?_, xstar, fx, hfx, rfl⟩, ⟨?_, xstar, hx, hhx, ?_⟩, by ring⟩
  · intro x v hfv
    have hle := hglob1.2 (liftZeroSum x)
    simp only [tiltFn, f1, mHomogenize_liftZeroSum, zstar, hfx, hfv, hdot_lift,
      ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    omega
  · intro x v hhv
    have hle := hglob2.2 (liftZeroSum x)
    simp only [tiltFn, f2, mHomogenize_liftZeroSum, zstar, hhx, hhv, hdot_lift_neg,
      ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    have hneg : linDot (fun i => -p i) x = -linDot p x := by
      simp only [linDot, smul_neg, Finset.sum_neg_distrib]
    rw [hneg]
    omega
  · have hneg : linDot (fun i => -p i) xstar = -linDot p xstar := by
      simp only [linDot, smul_neg, Finset.sum_neg_distrib]
    rw [hneg]

/-- **Murota's Valuated Matroid Intersection Duality (`valuated_matroid_intersection_duality`,
Murota '96 Thm 3.1):**
Given any two `ℤ`-valued valuated matroids `M₁, M₂` on `Fin n` sharing an optimal common basis
`B*` (`M₁.val B* = ↑v1`, `M₂.val B* = ↑v2`, `∀ B, M₁.val B + M₂.val B ≤ M₁.val B* + M₂.val B*`),
there exists an **integer weight-splitting vector `p : Fin n → ℤ`** such that `B*` simultaneously
maximizes `M₁.tilt p` AND `M₂.tilt (-p)`, achieving exact weight-splitting duality. -/
theorem valuated_matroid_intersection_duality {n : Nat}
    (M₁ M₂ : ValuatedMatroid n ℤ) {Bstar : Finset (Fin n)} {v1 v2 : ℤ}
    (h1 : M₁.val Bstar = ↑v1) (h2 : M₂.val Bstar = ↑v2)
    (hmax : ∀ B : Finset (Fin n), M₁.val B + M₂.val B ≤ M₁.val Bstar + M₂.val Bstar) :
    ∃ p : Fin n → ℤ,
      IsGloballyOptimal (M₁.tilt p) Bstar ∧
      IsGloballyOptimal (M₂.tilt (fun i => -p i)) Bstar := by
  let f1 := valMatToMConvex M₁
  let f2 := valMatToMConvex M₂
  have hf1 : IsMNatConvex f1 := (valMatToMConvex_isMConvex M₁).toMNatConvex
  have hf2 : IsMNatConvex f2 := (valMatToMConvex_isMConvex M₂).toMNatConvex
  have hchi01 : ∀ B : Finset (Fin n), ∀ k : Fin n, chiVec B k = 0 ∨ chiVec B k = 1 := by
    intro B k; unfold chiVec; split_ifs <;> simp
  have hchi_filt : ∀ B : Finset (Fin n), (Finset.univ.filter fun k => chiVec B k = 1) = B := by
    intro B; ext k; simp [chiVec]
  have hf1B : f1 (chiVec Bstar) = ↑(-v1) := by
    simp [f1, valMatToMConvex, hchi01 Bstar, hchi_filt Bstar, h1]
  have hf2B : f2 (chiVec Bstar) = ↑(-v2) := by
    simp [f2, valMatToMConvex, hchi01 Bstar, hchi_filt Bstar, h2]
  have hmin : ∀ x : Fin n → ℤ, f1 (chiVec Bstar) + f2 (chiVec Bstar) ≤ f1 x + f2 x := by
    intro x
    by_cases hx01 : ∀ k : Fin n, x k = 0 ∨ x k = 1
    · let B : Finset (Fin n) := Finset.univ.filter fun k => x k = 1
      have hBmax := hmax B
      rw [h1, h2] at hBmax
      cases hb1 : M₁.val B with
      | bot => simp [f1, valMatToMConvex, hx01, B, hb1]
      | coe w1 =>
        cases hb2 : M₂.val B with
        | bot => simp [f2, valMatToMConvex, hx01, B, hb2]
        | coe w2 =>
          rw [hb1, hb2, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hBmax
          have hite : ∀ z : ℤ, (if ∀ _ : Fin n, True then (z : WithTop ℤ) else ⊤) = z :=
            fun _ => by simp
          simp only [f1, f2, valMatToMConvex, hx01, B, hb1, hb2, hf1B, hf2B, ↓reduceIte]
          rw [hite, hite, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
          omega
    · simp [f1, valMatToMConvex, hx01]
  obtain ⟨p, hp1, hp2, _⟩ := murota_discrete_fenchel_strong_duality_int hf1 hf2 hf1B hf2B hmin
  have hdot_chi : ∀ (q : Fin n → ℤ) (B : Finset (Fin n)),
      linDot q (chiVec B) = ∑ k ∈ B, q k := by
    intro q B
    unfold linDot chiVec
    have hpt : ∀ i : Fin n, (if i ∈ B then (1 : ℤ) else 0) • q i = if i ∈ B then q i else 0 :=
      fun i => by split_ifs <;> simp
    simp_rw [hpt]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext k; simp
    · intro k _; rfl
  refine ⟨p, ?_, ?_⟩
  · refine ⟨by simp [ValuatedMatroid.tilt, h1], fun B => ?_⟩
    cases hb : M₁.val B with
    | bot => simp [ValuatedMatroid.tilt, hb]
    | coe w =>
      have hfb : f1 (chiVec B) = ↑(-w) := by
        simp [f1, valMatToMConvex, hchi01 B, hchi_filt B, hb]
      have hle := hp1.1 (chiVec B) (-w) hfb
      rw [hdot_chi p B, hdot_chi p Bstar] at hle
      simp only [ValuatedMatroid.tilt, hb, h1, ← WithBot.coe_add, WithBot.coe_le_coe]
      omega
  · refine ⟨by simp [ValuatedMatroid.tilt, h2], fun B => ?_⟩
    cases hb : M₂.val B with
    | bot => simp [ValuatedMatroid.tilt, hb]
    | coe w =>
      have hfb : f2 (chiVec B) = ↑(-w) := by
        simp [f2, valMatToMConvex, hchi01 B, hchi_filt B, hb]
      have hle := hp2.1 (chiVec B) (-w) hfb
      have hneg : ∀ S : Finset (Fin n), linDot (fun i => -p i) (chiVec S) = ∑ k ∈ S, -p k :=
        fun S => hdot_chi (fun i => -p i) S
      rw [hneg B, hdot_chi p Bstar] at hle
      have hnegS : -∑ k ∈ Bstar, p k = ∑ k ∈ Bstar, -p k := by rw [Finset.sum_neg_distrib]
      simp only [ValuatedMatroid.tilt, hb, h2, ← WithBot.coe_add, WithBot.coe_le_coe]
      omega

end DiscreteFenchelDuality

/-! ## Section 4: Sharpness Counterexamples (Integrality Gap & `M`/`L` Mismatch) -/

section SharpnessCounterexamples

/-- Half-integral `ℚ`-valued function `f(x) = x₀ / 2` on `{0, 1} ⊆ ℤ^1` (`⊤` elsewhere). -/
def halfPos (x : Fin 1 → ℤ) : WithTop ℚ :=
  if x 0 = 0 ∨ x 0 = 1 then (((x 0 : ℚ) / 2 : ℚ) : WithTop ℚ) else ⊤

/-- Half-integral `ℚ`-valued function `h(x) = -x₀ / 2` on `{0, 1} ⊆ ℤ^1` (`⊤` elsewhere). -/
def halfNeg (x : Fin 1 → ℤ) : WithTop ℚ :=
  if x 0 = 0 ∨ x 0 = 1 then ((-(x 0 : ℚ) / 2 : ℚ) : WithTop ℚ) else ⊤

private theorem half_isMNatConvex (c : ℚ) :
    IsMNatConvex (fun x : Fin 1 → ℤ =>
      if x 0 = 0 ∨ x 0 = 1 then (((x 0 : ℚ) * c : ℚ) : WithTop ℚ) else ⊤) := by
  intro x y hx hy i hi
  have hsx : x 0 + x 1 = 0 := by
    by_contra h
    have : ∑ k : Fin (1 + 1), x k ≠ 0 := by simpa [Fin.sum_univ_two] using h
    simp [mHomogenize, this] at hx; exact h hx.1
  have hsy : y 0 + y 1 = 0 := by
    by_contra h
    have : ∑ k : Fin (1 + 1), y k ≠ 0 := by simpa [Fin.sum_univ_two] using h
    simp [mHomogenize, this] at hy; exact h hy.1
  have hx0 : x 0 = 0 ∨ x 0 = 1 := by
    by_contra h
    have hs : ∑ k : Fin (1 + 1), x k = 0 := by simpa [Fin.sum_univ_two] using hsx
    simp [mHomogenize, hs, h] at hx
  have hy0 : y 0 = 0 ∨ y 0 = 1 := by
    by_contra h
    have hs : ∑ k : Fin (1 + 1), y k = 0 := by simpa [Fin.sum_univ_two] using hsy
    simp [mHomogenize, hs, h] at hy
  match i with
  | ⟨0, _⟩ =>
    change y 0 < x 0 at hi
    have hx1 : x 0 = 1 := by omega
    have hy1 : y 0 = 0 := by omega
    refine ⟨1, by omega, ?_⟩
    have h1 : x - eVec 0 + eVec 1 = y := by
      funext k; match k with | ⟨0, _⟩ => simp [eVec]; omega | ⟨1, _⟩ => simp [eVec]; omega
    have h2 : y + eVec 0 - eVec 1 = x := by
      funext k; match k with | ⟨0, _⟩ => simp [eVec]; omega | ⟨1, _⟩ => simp [eVec]; omega
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, h1, h2, add_comm]
  | ⟨1, _⟩ =>
    change y 1 < x 1 at hi
    have hx1 : x 0 = 0 := by omega
    have hy1 : y 0 = 1 := by omega
    refine ⟨0, by omega, ?_⟩
    have h1 : x - eVec 1 + eVec 0 = y := by
      funext k; match k with | ⟨0, _⟩ => simp [eVec]; omega | ⟨1, _⟩ => simp [eVec]; omega
    have h2 : y + eVec 1 - eVec 0 = x := by
      funext k; match k with | ⟨0, _⟩ => simp [eVec]; omega | ⟨1, _⟩ => simp [eVec]; omega
    rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, h1, h2, add_comm]

private theorem half_isLNatConvex (c : ℚ) :
    IsLNatConvex (fun x : Fin 1 → ℤ =>
      if x 0 = 0 ∨ x 0 = 1 then (((x 0 : ℚ) * c : ℚ) : WithTop ℚ) else ⊤) := by
  intro x y α hα
  by_cases hx : x 0 = 0 ∨ x 0 = 1
  · by_cases hy : y 0 = 0 ∨ y 0 = 1
    · have hpair : (zSup (fun k => x k - α) y = x ∧ zInf x (fun k => y k + α) = y) ∨
          (zSup (fun k => x k - α) y = y ∧ zInf x (fun k => y k + α) = x) := by
        rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
        · left; constructor <;>
            (funext k; rw [Subsingleton.elim k 0]; simp only [zSup, zInf, max_def, min_def]; split_ifs <;> omega)
        · right; constructor <;>
            (funext k; rw [Subsingleton.elim k 0]; simp only [zSup, zInf, max_def, min_def]; split_ifs <;> omega)
        · by_cases hα0 : α = 0
          · left; constructor <;>
              (funext k; rw [Subsingleton.elim k 0]; simp only [zSup, zInf, max_def, min_def]; split_ifs <;> omega)
          · right; constructor <;>
              (funext k; rw [Subsingleton.elim k 0]; simp only [zSup, zInf, max_def, min_def]; split_ifs <;> omega)
        · left; constructor <;>
            (funext k; rw [Subsingleton.elim k 0]; simp only [zSup, zInf, max_def, min_def]; split_ifs <;> omega)
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    · simp [hy]
  · simp [hx]

/-- **Sharpness Counterexample #1: Dropping `ℤ`-Valuedness Creates a Strict Integral Fenchel
Duality Gap `0 > -1/2` (`fenchel_non_integral_strict_gap`):**
On `ℤ^1`, `halfPos(x) = x₀ / 2` and `halfNeg(x) = -x₀ / 2` on `{0, 1}` are both simultaneously
`M^♮`-convex and `L^♮`-convex. Their primal minimum over `ℤ^1` is exact `0` (matched by the
rational dual at `p = 1/2`), yet for **every integer dual vector `p : Fin 1 → ℤ`**,
`-f^*(p) - h^*(-p) ≤ -1/2` (attained at `p = 0` and `p = 1`), proving that the `ℤ`-valuedness
hypothesis in Murota's integral Fenchel strong duality theorem cannot be dropped. -/
theorem fenchel_non_integral_strict_gap :
    IsMNatConvex halfPos ∧ IsMNatConvex halfNeg ∧
    IsLNatConvex halfPos ∧ IsLNatConvex halfNeg ∧
    (∀ x : Fin 1 → ℤ, ((0 : ℚ) : WithTop ℚ) ≤ halfPos x + halfNeg x) ∧
    (halfPos (fun _ => 0) + halfNeg (fun _ => 0) = ((0 : ℚ) : WithTop ℚ)) ∧
    (FenchelConjEq halfPos (fun _ => (1 / 2 : ℚ)) 0 ∧
      FenchelConjEq halfNeg (fun _ => -(1 / 2 : ℚ)) 0) ∧
    (∀ p : Fin 1 → ℤ, ∀ a b : ℚ,
      FenchelConjLE halfPos (fun i => (p i : ℚ)) a →
      FenchelConjLE halfNeg (fun i => -(p i : ℚ)) b →
      -a - b ≤ -(1 / 2 : ℚ)) ∧
    (FenchelConjEq halfPos (fun _ => (0 : ℚ)) 0 ∧
      FenchelConjEq halfNeg (fun _ => (0 : ℚ)) (1 / 2 : ℚ)) := by
  have hpos_eq : halfPos = fun x : Fin 1 → ℤ =>
      if x 0 = 0 ∨ x 0 = 1 then (((x 0 : ℚ) * (1 / 2 : ℚ) : ℚ) : WithTop ℚ) else ⊤ := by
    funext x; unfold halfPos; split_ifs <;> simp [div_eq_mul_inv]
  have hneg_eq : halfNeg = fun x : Fin 1 → ℤ =>
      if x 0 = 0 ∨ x 0 = 1 then (((x 0 : ℚ) * (-(1 / 2 : ℚ)) : ℚ) : WithTop ℚ) else ⊤ := by
    funext x; unfold halfNeg; split_ifs <;> simp [div_eq_mul_inv]
  refine ⟨hpos_eq ▸ half_isMNatConvex (1 / 2), hneg_eq ▸ half_isMNatConvex (-(1 / 2)),
    hpos_eq ▸ half_isLNatConvex (1 / 2), hneg_eq ▸ half_isLNatConvex (-(1 / 2)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold halfPos halfNeg
    split_ifs with h
    · rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith
    · simp
  · simp [halfPos, halfNeg]
  · refine ⟨⟨?_, fun _ => 0, 0, by simp [halfPos], by simp [linDot]⟩,
      ⟨?_, fun _ => 0, 0, by simp [halfNeg], by simp [linDot]⟩⟩
    · intro x v hv
      by_cases hx : x 0 = 0 ∨ x 0 = 1
      · simp only [halfPos, hx, ↓reduceIte, WithTop.coe_eq_coe] at hv
        rcases hx with h0 | h1
        · simp [linDot, h0, ← hv]
        · simp [linDot, h1, ← hv]
      · simp [halfPos, hx] at hv
    · intro x v hv
      by_cases hx : x 0 = 0 ∨ x 0 = 1
      · simp only [halfNeg, hx, ↓reduceIte, WithTop.coe_eq_coe] at hv
        rcases hx with h0 | h1
        · simp [linDot, h0, ← hv]
        · simp [linDot, h1, ← hv]; norm_num
      · simp [halfNeg, hx] at hv
  · intro p a b ha hb
    have ha0 : (0 : ℚ) ≤ a := by
      have := ha (fun _ => 0) 0 (by simp [halfPos]); simpa [linDot] using this
    have ha1 : (p 0 : ℚ) - (1 / 2 : ℚ) ≤ a := by
      have := ha (fun _ => 1) (1 / 2 : ℚ) (by simp [halfPos]); simpa [linDot] using this
    have hb0 : (0 : ℚ) ≤ b := by
      have := hb (fun _ => 0) 0 (by simp [halfNeg]); simpa [linDot] using this
    have hb1 : -(p 0 : ℚ) + (1 / 2 : ℚ) ≤ b := by
      have := hb (fun _ => 1) (-(1 / 2 : ℚ)) (by simp [halfNeg]; norm_num)
      simp only [linDot, Fin.sum_univ_one, one_zsmul] at this
      linarith
    rcases le_or_gt (p 0) 0 with hp | hp
    · have hpq : (p 0 : ℚ) ≤ 0 := by exact_mod_cast hp
      linarith
    · have hp1 : (1 : ℤ) ≤ p 0 := by omega
      have hpq : (1 : ℚ) ≤ (p 0 : ℚ) := by exact_mod_cast hp1
      linarith
  · refine ⟨⟨?_, fun _ => 0, 0, by simp [halfPos], by simp [linDot]⟩,
      ⟨?_, fun _ => 1, -(1 / 2 : ℚ), by simp [halfNeg]; norm_num, by simp [linDot]⟩⟩
    · intro x v hv
      by_cases hx : x 0 = 0 ∨ x 0 = 1
      · simp only [halfPos, hx, ↓reduceIte, WithTop.coe_eq_coe] at hv
        rcases hx with h0 | h1
        · simp [linDot, h0, ← hv]
        · simp [linDot, h1, ← hv]
      · simp [halfPos, hx] at hv
    · intro x v hv
      by_cases hx : x 0 = 0 ∨ x 0 = 1
      · simp only [halfNeg, hx, ↓reduceIte, WithTop.coe_eq_coe] at hv
        rcases hx with h0 | h1
        · simp [linDot, h0, ← hv]
        · simp [linDot, h1, ← hv]; norm_num
      · simp [halfNeg, hx] at hv

/-- Indicator of the hyperplane `{x ∈ ℤ^2 | x₀ + x₁ = 1}` (`M`-convex, `ℤ`-valued). -/
def indSumOne (x : Fin 2 → ℤ) : WithTop ℤ :=
  if x 0 + x 1 = 1 then (0 : ℤ) else ⊤

/-- Indicator of the diagonal `{x ∈ ℤ^2 | x₀ = x₁}` (`L`-convex, `ℤ`-valued). -/
def indDiag (x : Fin 2 → ℤ) : WithTop ℤ :=
  if x 0 = x 1 then (0 : ℤ) else ⊤

/-- **Sharpness Counterexample #2: `M`-Convex + `L`-Convex Unbounded Integral Gap
(`fenchel_m_plus_l_unbounded_gap`):**
Even for `ℤ`-valued functions on `ℤ^2`, pairing an `M`-convex indicator (`x₀ + x₁ = 1`) with an
`L`-convex indicator (`x₀ = x₁`) yields an empty integer intersection (`f(x) + h(x) = ⊤` for all
`x ∈ ℤ^2`), yet `p = (0, 0)` attains finite dual value `-f^*(0) - h^*(0) = 0` (`+∞ > 0` gap). -/
theorem fenchel_m_plus_l_unbounded_gap :
    IsMConvex indSumOne ∧ IsLConvex indDiag ∧
    (∀ x : Fin 2 → ℤ, indSumOne x + indDiag x = ⊤) ∧
    (FenchelConjEq indSumOne (fun _ => 0) 0 ∧ FenchelConjEq indDiag (fun _ => 0) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy i hi
    have hsx : x 0 + x 1 = 1 := by by_contra h; simp [indSumOne, h] at hx
    have hsy : y 0 + y 1 = 1 := by by_contra h; simp [indSumOne, h] at hy
    match i with
    | ⟨0, _⟩ =>
      change y 0 < x 0 at hi
      refine ⟨1, by omega, ?_⟩
      have h1 : (x - eVec (0 : Fin 2) + eVec (1 : Fin 2)) 0 +
          (x - eVec (0 : Fin 2) + eVec (1 : Fin 2)) 1 = 1 := by simp [eVec]; omega
      have h2 : (y + eVec (0 : Fin 2) - eVec (1 : Fin 2)) 0 +
          (y + eVec (0 : Fin 2) - eVec (1 : Fin 2)) 1 = 1 := by simp [eVec]; omega
      rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
      simp only [indSumOne, hsx, hsy, h1, h2, ↓reduceIte, add_zero, le_refl]
    | ⟨1, _⟩ =>
      change y 1 < x 1 at hi
      refine ⟨0, by omega, ?_⟩
      have h1 : (x - eVec (1 : Fin 2) + eVec (0 : Fin 2)) 0 +
          (x - eVec (1 : Fin 2) + eVec (0 : Fin 2)) 1 = 1 := by simp [eVec]; omega
      have h2 : (y + eVec (1 : Fin 2) - eVec (0 : Fin 2)) 0 +
          (y + eVec (1 : Fin 2) - eVec (0 : Fin 2)) 1 = 1 := by simp [eVec]; omega
      rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
      simp only [indSumOne, hsx, hsy, h1, h2, ↓reduceIte, add_zero, le_refl]
  · refine ⟨?_, 0, ?_⟩
    · intro x y
      by_cases hx : x 0 = x 1
      · by_cases hy : y 0 = y 1
        · have h1 : zInf x y 0 = zInf x y 1 := by simp [zInf, hx, hy]
          have h2 : zSup x y 0 = zSup x y 1 := by simp [zSup, hx, hy]
          simp [indDiag, hx, hy, h1, h2]
        · simp [indDiag, hy]
      · simp [indDiag, hx]
    · intro x
      unfold indDiag
      have hiff : (x + allOnes 2) 0 = (x + allOnes 2) 1 ↔ x 0 = x 1 := by
        simp only [Pi.add_apply, allOnes]; omega
      by_cases h : x 0 = x 1
      · simp [h, hiff.mpr h]
      · have h2 : ¬ (x + allOnes 2) 0 = (x + allOnes 2) 1 := mt hiff.mp h
        simp only [h, h2, ↓reduceIte, WithTop.top_add]
  · intro x
    by_cases h1 : x 0 + x 1 = 1
    · have h2 : x 0 ≠ x 1 := by omega
      simp [indSumOne, indDiag, h1, h2]
    · simp [indSumOne, h1]
  · refine ⟨⟨?_, ![1, 0], 0, by simp [indSumOne], by simp [linDot]⟩,
      ⟨?_, fun _ => 0, 0, by simp [indDiag], by simp [linDot]⟩⟩
    · intro x v hv
      by_cases h : x 0 + x 1 = 1
      · simp only [indSumOne, h, ↓reduceIte, WithTop.coe_eq_coe] at hv
        simp [linDot, ← hv]
      · simp [indSumOne, h] at hv
    · intro x v hv
      by_cases h : x 0 = x 1
      · simp only [indDiag, h, ↓reduceIte, WithTop.coe_eq_coe] at hv
        simp [linDot, ← hv]
      · simp [indDiag, h] at hv

end SharpnessCounterexamples

/-! ## Section 5: Choice-Free `decide` Witnesses -/

section ChoiceFreeWitnesses

/-- Computable `ℤ`-valued `M^♮`-convex table `f(x₀, x₁) = x₀² + x₁²` on `{0, 1, 2}²` witnessing
exact integer Fenchel strong duality at `x* = (1, 0)` and `p* = (3, 1)`. -/
def fenchelDemoF (x₀ x₁ : Fin 3) : Int :=
  (x₀.val : Int) * (x₀.val : Int) + (x₁.val : Int) * (x₁.val : Int)

/-- Second `ℤ`-valued function `h(x₀, x₁) = -3 x₀ - x₁` on `{0, 1, 2}²` for the choice-free
integer Fenchel duality witness. -/
def fenchelDemoH (x₀ x₁ : Fin 3) : Int :=
  -3 * (x₀.val : Int) - (x₁.val : Int)

/-- Strictly choice-free `decide` witness (`[propext]` only, zero `Classical.choice`) verifying:
1. Primal minimum of `fenchelDemoF + fenchelDemoH` on `{0,1,2}²` is `-2` (attained at `(1, 0)`),
2. At integer dual `p = (3, 1)`, `f^*(3, 1) = 2` and `h^*(-3, -1) = 0`, achieving exact
   `-f^*(p) - h^*(-p) = -2 = primal min`, and
3. On `{0, 1}` half-integral `±x/2` scaled by `× 2`, every integer `p ∈ [-3, 3]` obeys
   `-(max 0 (2p - 1)) - (max 0 (-2p + 1)) ≤ -1` (strict integral gap `-1/2 < 0`). -/
theorem witness_murota_fenchel_choice_free :
    (∀ x₀ x₁ : Fin 3, -2 ≤ fenchelDemoF x₀ x₁ + fenchelDemoH x₀ x₁) ∧
    (fenchelDemoF ⟨1, by decide⟩ ⟨0, by decide⟩ + fenchelDemoH ⟨1, by decide⟩ ⟨0, by decide⟩ = -2) ∧
    (∀ x₀ x₁ : Fin 3, 3 * (x₀.val : Int) + 1 * (x₁.val : Int) - fenchelDemoF x₀ x₁ ≤ 2) ∧
    (3 * (1 : Int) + 1 * (0 : Int) - fenchelDemoF ⟨1, by decide⟩ ⟨0, by decide⟩ = 2) ∧
    (∀ x₀ x₁ : Fin 3, -3 * (x₀.val : Int) - 1 * (x₁.val : Int) - fenchelDemoH x₀ x₁ ≤ 0) ∧
    (∀ k : Fin 7,
      -(max 0 (2 * ((k.val : Int) - 3) - 1)) -
        (max 0 (-2 * ((k.val : Int) - 3) + 1)) ≤ -1) := by
  decide

end ChoiceFreeWitnesses

end PNP.Murota98DiscreteConvexFenchelCore
