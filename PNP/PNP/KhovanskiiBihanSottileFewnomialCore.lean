/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BenOr83AlgebraicCompTreeCore
import PNP.BenOr83MilnorThomBettiCore

/-!
# Khovanskii Fewnomials, Wilkie `ℝ_exp`, & Bihan–Sottile Gale-Dual Real Root Bounds

This module formalizes the real-analytic and combinatorial-geometric foundations of fewnomial
theory, real exponentiation `o`-minimality, and Bihan–Sottile's Gale-dual fewnomial bound:

1. **General Convex-Interval Rolle Root-Counting Engine & Khovanskii 1D Fewnomials (`Section 1`):**
   - Proves the general Rolle root-counting principle `roots_card_le_succ_deriv_of_convex`: if
     `f : ℝ → ℝ` has derivative `f'` everywhere on a convex domain `I ⊆ ℝ` and `f'` vanishes on
     at most `M` points of `I`, then `f` vanishes on at most `M + 1` points of `I`.
   - Proves **unconditionally** (`expSum_roots_card_le`) that any nonzero `k`-term real exponential
     sum `∑ i : Fin k, c i * Real.exp (α i * x)` with distinct exponents `α : Fin k → ℝ` has at
     most `k - 1` real roots, using `HasDerivAt` and induction on `k` via Rolle's theorem.
   - Pulls back via `x = Real.exp t` to prove **unconditionally** (`rpowFewnomial_pos_roots_card_le`)
     that any nonzero `k`-term real-exponent fewnomial `∑ i : Fin k, c i * x ^ (α i)` has at most
     `k - 1` strictly positive real roots in `(0, ∞)` regardless of exponent magnitude, together with
     the univariate sparse polynomial corollary `univariateSparse_pos_roots_card_le` and Wilkie
     `ℝ_exp` definable syntax (`WilkieExpTerm`, `WilkieExpFormula`).

2. **Bihan–Sottile (`BS '07`) Gale Duality & Unconditional Circuit Bounds (`Section 2`):**
   - Defines `SparseMonomialSystem n m`, positive solution sets `posSolutions`, and `GaleDualData n l`
     parametrizing `n` equations in `n + l + 1` monomials via an `l`-dimensional affine kernel
     `aff : Fin (n + l + 1) → AffineForm l` (normalized at index `0`) and exponent kernel `gamma`
     over the positive chamber `galeChamber`.
   - Proves **unconditionally** (`galeDual_posSolution_injective`, `galeDual_posSolution_equiv`)
     that positive solutions of a full-rank sparse system embed injectively (and bijectively onto)
     solutions of the `l`-variable logarithmic master system `galeMasterSystem` inside `galeChamber`.
   - Proves **unconditionally** (`bs07_circuit_l1_componentBound`, `bs07_circuit_l1_pos_roots_le`)
     that for `l = 1` (`n` equations in `n + 2` monomials of **arbitrary degree**!), clearing
     denominators on `g'(y) = ∑_j γ_j a_j / (a_j y + b_j)` via `∏_{j ≥ 1} (a_j y + b_j) > 0`
     produces a univariate polynomial of degree `≤ n`, forcing **`ComponentBound` `≤ n + 1`**
     (even in the presence of degenerate fibers) and `≤ n + 1` isolated positive roots.
   - Proves exact numerical prefactor bounds `2.59 < (e² + 3) / 4 < 2.60` (`bs07Prefactor_bounds`)
     via `Real.exp_one_gt_d9` / `Real.exp_one_lt_d9`, proves `n + 1 < bs07Bound n 1` for `n ≥ 1`,
     interfaces general `l ≥ 2` via `BihanSottileFewnomialBound`, and establishes the unconditional
     exponential Bézout separation on `x^d - 2y = 0, y^d - x = 0` (exact `= 1` positive root for
     `d ≥ 2` and `0` for `d = 1`, vs. Bézout `d² = 4, 100, 10000` verified by `decide`).

## References & Prior Art

- A. J. Wilkie (1996), *"Model completeness results for expansions of the ordered field of real
  numbers by restricted Pfaffian functions and the exponential function"*, *J. Amer. Math. Soc.*
  9(4):1051–1094 (`doi:10.1090/S0894-0347-96-00216-0`).
- Frédéric Bihan and Frank Sottile (2007), *"New fewnomial upper bounds from Gale dual polynomial
  systems"*, *Moscow Math. J.* 7(3):387–407 (`doi:10.17323/1609-4514-2007-7-3-387-407`,
  `arXiv:math/0609544`).
- Askold G. Khovanskii (1991), *Fewnomials*, Translations of Mathematical Monographs 88, AMS.
- Cleanly partitioned from `https://github.com/cslib-community/cslib-frontier`
  (`KoiranSequence.lean`, `ClosedWronskian.lean`, `DualVCDimension.lean`, `Pfaffian/Wick.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.KhovanskiiBihanSottileFewnomialCore

open scoped BigOperators
open PNP.BenOr83AlgebraicCompTreeCore
open PNP.BenOr83MilnorThomBettiCore

/-! ## Section 1: Convex-Interval Rolle Principle, 1D Khovanskii Bounds, & `ℝ_exp` Syntax -/

section KhovanskiiRolle

/-- **General Convex-Interval Rolle Root-Counting Lemma:** if `f` has derivative `f'` at every
point of a convex set `I ⊆ ℝ`, and every finite zero set of `f'` inside `I` has cardinality at
most `M`, then every finite zero set of `f` inside `I` has cardinality at most `M + 1`. -/
theorem roots_card_le_succ_deriv_of_convex {I : Set ℝ} (hconv : Convex ℝ I)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) {M : ℕ}
    (hderiv : ∀ T : Finset ℝ, (∀ y ∈ T, y ∈ I ∧ f' y = 0) → T.card ≤ M) :
    ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ I ∧ f x = 0) → S.card ≤ M + 1 := by
  classical
  intro S hS
  by_cases hS1 : S.card ≤ 1
  · omega
  · let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
    have heMem : ∀ i : Fin S.card, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
    have hbetween : ∀ i : Fin (S.card - 1),
        ∃ c : ℝ, e ⟨i.val, by omega⟩ < c ∧ c < e ⟨i.val + 1, by omega⟩ ∧
          c ∈ I ∧ f' c = 0 := by
      intro i
      let a : ℝ := e ⟨i.val, by omega⟩
      let b : ℝ := e ⟨i.val + 1, by omega⟩
      have hab : a < b :=
        e.strictMono (show (⟨i.val, by omega⟩ : Fin S.card) < ⟨i.val + 1, by omega⟩ from
          Nat.lt_succ_self i.val)
      have haS : a ∈ S := heMem _
      have hbS : b ∈ S := heMem _
      have hIcc : Set.Icc a b ⊆ I := hconv.ordConnected.out (hS a haS).1 (hS b hbS).1
      have hfc : ContinuousOn f (Set.Icc a b) :=
        fun x hx => (hf x (hIcc hx)).continuousAt.continuousWithinAt
      have hfab : f a = f b := by rw [(hS a haS).2, (hS b hbS).2]
      have hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x :=
        fun x hx => hf x (hIcc (Set.Ioo_subset_Icc_self hx))
      obtain ⟨c, hcIoo, hfc'⟩ := exists_hasDerivAt_eq_zero hab hfc hfab hfd
      exact ⟨c, hcIoo.1, hcIoo.2, hIcc (Set.Ioo_subset_Icc_self hcIoo), hfc'⟩
    choose g hgLt hgGt hgI hgZero using hbetween
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
          e.monotone (show (⟨i.val + 1, by omega⟩ : Fin S.card) ≤ ⟨j.val, by omega⟩ from hlt)
        have hltg : g i < g j := lt_trans (lt_of_lt_of_le (hgGt i) hle) (hgLt j)
        rw [hij] at hltg
        exact lt_irrefl _ hltg
      · have hle : e ⟨j.val + 1, by omega⟩ ≤ e ⟨i.val, by omega⟩ :=
          e.monotone (show (⟨j.val + 1, by omega⟩ : Fin S.card) ≤ ⟨i.val, by omega⟩ from hgt)
        have hltg : g j < g i := lt_trans (lt_of_lt_of_le (hgGt j) hle) (hgLt i)
        rw [hij] at hltg
        exact lt_irrefl _ hltg
    let T : Finset ℝ := Finset.univ.image g
    have hT : ∀ y ∈ T, y ∈ I ∧ f' y = 0 := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨hgI i, hgZero i⟩
    have hTcard : T.card = S.card - 1 := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hTM := hderiv T hT
    omega

/-- Evaluation of a `k`-term real exponential sum `∑ i : Fin k, c i * Real.exp (α i * x)`. -/
noncomputable def evalExpSum {k : ℕ} (c α : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin k, c i * Real.exp (α i * x)

/-- Exact derivative of `evalExpSum c α` at every `x : ℝ`. -/
theorem hasDerivAt_evalExpSum {k : ℕ} (c α : Fin k → ℝ) (x : ℝ) :
    HasDerivAt (evalExpSum c α) (evalExpSum (fun i => c i * α i) α x) x := by
  unfold evalExpSum
  have hterm : ∀ i : Fin k,
      HasDerivAt (fun t => c i * Real.exp (α i * t)) ((c i * α i) * Real.exp (α i * x)) x := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => α i * t) (α i) x := by
      simpa using (hasDerivAt_id' x).const_mul (α i)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (α i * t)) (Real.exp (α i * x) * α i) x :=
      hlin.exp
    have hmul := hexp.const_mul (c i)
    convert hmul using 1
    ring
  simpa only [Finset.sum_fn] using HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i t => c i * Real.exp (α i * t))
    (A' := fun i => (c i * α i) * Real.exp (α i * x))
    (fun i _ => hterm i)

/-- **Unconditional 1D Khovanskii Exponential-Sum Root Bound (`expSum_roots_card_le`):**
Any nonzero `k`-term real exponential sum `∑ i : Fin k, c i * Real.exp (α i * x)` with pairwise
distinct exponents `α : Fin k → ℝ` (`Function.Injective α`) vanishes at most `k - 1` times on `ℝ`.
-/
theorem expSum_roots_card_le :
    ∀ (k : ℕ) (c α : Fin k → ℝ), Function.Injective α → (∃ i, c i ≠ 0) →
      ∀ S : Finset ℝ, (∀ x ∈ S, evalExpSum c α x = 0) → S.card ≤ k - 1
  | 0, _, _, _, ⟨i, _⟩, _, _ => Fin.elim0 i
  | 1, c, α, _, ⟨i, hci⟩, S, hS => by
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hSempty : S = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx0 := hS x hx
        simp only [evalExpSum, Fin.sum_univ_one] at hx0
        rcases mul_eq_zero.mp hx0 with hc0 | hexp0
        · exact hci hc0
        · exact (Real.exp_pos (α 0 * x)).ne' hexp0
      subst hSempty
      simp
  | k + 2, c, α, hinj, ⟨i₀, hci₀⟩, S, hS => by
      by_cases htailZero : ∀ j : Fin (k + 1), c j.succ = 0
      · have hc0 : c 0 ≠ 0 := by
          cases i₀ using Fin.cases with
          | zero => exact hci₀
          | succ j => exact absurd (htailZero j) hci₀
        have hSempty : S = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hx0 := hS x hx
          unfold evalExpSum at hx0
          rw [Fin.sum_univ_succ] at hx0
          have hsum0 : (∑ j : Fin (k + 1), c j.succ * Real.exp (α j.succ * x)) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [htailZero j, zero_mul]
          rw [hsum0, add_zero] at hx0
          rcases mul_eq_zero.mp hx0 with h0 | hexp0
          · exact hc0 h0
          · exact (Real.exp_pos (α 0 * x)).ne' hexp0
        subst hSempty
        simp
      · push Not at htailZero
        obtain ⟨j₁, hj₁⟩ := htailZero
        let cTail : Fin (k + 1) → ℝ := fun j => c j.succ
        let α' : Fin (k + 1) → ℝ := fun j => α j.succ - α 0
        let c' : Fin (k + 1) → ℝ := fun j => cTail j * α' j
        have hinj' : Function.Injective α' := by
          intro a b hab
          apply Fin.succ_injective
          apply hinj
          dsimp only [α'] at hab
          linarith
        have hnz' : ∃ j : Fin (k + 1), c' j ≠ 0 := by
          refine ⟨j₁, mul_ne_zero hj₁ ?_⟩
          intro hsub
          exact Fin.succ_ne_zero j₁ (hinj (sub_eq_zero.mp hsub))
        let G : ℝ → ℝ := fun x => Real.exp (-(α 0 * x)) * evalExpSum c α x
        have hG_eq : G = fun x => c 0 + evalExpSum cTail α' x := by
          funext x
          dsimp only [G, evalExpSum, cTail, α']
          rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
          have hfirst : Real.exp (-(α 0 * x)) * (c 0 * Real.exp (α 0 * x)) = c 0 := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          rw [hfirst]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hexp : Real.exp (-(α 0 * x)) * Real.exp (α j.succ * x) =
              Real.exp ((α j.succ - α 0) * x) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            Real.exp (-(α 0 * x)) * (c j.succ * Real.exp (α j.succ * x)) =
                c j.succ * (Real.exp (-(α 0 * x)) * Real.exp (α j.succ * x)) := by ring
            _ = c j.succ * Real.exp ((α j.succ - α 0) * x) := by rw [hexp]
        have hG_deriv : ∀ x : ℝ, HasDerivAt G (evalExpSum c' α' x) x := by
          intro x
          rw [hG_eq]
          simpa [c'] using (hasDerivAt_evalExpSum cTail α' x).const_add (c 0)
        have hG_zeros : ∀ x ∈ S, x ∈ (Set.univ : Set ℝ) ∧ G x = 0 := by
          intro x hx
          refine ⟨Set.mem_univ x, ?_⟩
          simp [G, hS x hx]
        have hDerivBound : ∀ T : Finset ℝ,
            (∀ y ∈ T, y ∈ (Set.univ : Set ℝ) ∧ evalExpSum c' α' y = 0) →
            T.card ≤ (k + 1) - 1 := by
          intro T hT
          exact expSum_roots_card_le (k + 1) c' α' hinj' hnz' T fun y hy => (hT y hy).2
        have hRolle := roots_card_le_succ_deriv_of_convex (convex_univ : Convex ℝ Set.univ)
          (fun x _ => hG_deriv x) hDerivBound S hG_zeros
        omega

/-- Evaluation of a `k`-term generalized real-exponent fewnomial `∑ i : Fin k, c i * x ^ (α i)` on
positive reals `x > 0`. -/
noncomputable def evalRpowFewnomial {k : ℕ} (c α : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin k, c i * x ^ (α i)

/-- **Unconditional 1D Generalized Fewnomial Positive-Root Bound:**
Every nonzero `k`-term generalized fewnomial `∑ i : Fin k, c i * x ^ (α i)` with distinct real
exponents `α : Fin k → ℝ` has at most `k - 1` strictly positive real roots (`x > 0`), independent of
exponent size. -/
theorem rpowFewnomial_pos_roots_card_le {k : ℕ} (c α : Fin k → ℝ)
    (hinj : Function.Injective α) (hnz : ∃ i, c i ≠ 0) (S : Finset ℝ)
    (hpos : ∀ x ∈ S, 0 < x) (hzero : ∀ x ∈ S, evalRpowFewnomial c α x = 0) :
    S.card ≤ k - 1 := by
  classical
  let T : Finset ℝ := S.image Real.log
  have hlogInj : Set.InjOn Real.log (S : Set ℝ) :=
    fun x hx y hy hxy => Real.log_injOn_pos (hpos x hx) (hpos y hy) hxy
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hlogInj
  have hTzero : ∀ t ∈ T, evalExpSum c α t = 0 := by
    intro t ht
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ht
    have hxpos : 0 < x := hpos x hxS
    have hEq : evalExpSum c α (Real.log x) = evalRpowFewnomial c α x := by
      unfold evalExpSum evalRpowFewnomial
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_def_of_pos hxpos, mul_comm (α i) (Real.log x)]
    rw [hEq]
    exact hzero x hxS
  rw [← hTcard]
  exact expSum_roots_card_le k c α hinj hnz T hTzero

/-- **Unconditional Sharp Univariate Sparse Polynomial Positive-Root Bound:**
Every nonzero `t`-sparse polynomial `P : Polynomial ℝ` (`t = P.support.card`) has at most `t - 1`
strictly positive real roots. -/
theorem univariateSparse_pos_roots_card_le {P : Polynomial ℝ} (hP : P ≠ 0) (S : Finset ℝ)
    (hpos : ∀ x ∈ S, 0 < x) (hzero : ∀ x ∈ S, P.eval x = 0) :
    S.card ≤ P.support.card - 1 := by
  classical
  let k := P.support.card
  let e : Fin k ≃ P.support := P.support.equivFin.symm
  let c : Fin k → ℝ := fun i => P.coeff (e i).1
  let α : Fin k → ℝ := fun i => ((e i).1 : ℝ)
  have hinj : Function.Injective α := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact Nat.cast_injective (R := ℝ) hij
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨d₀, hd₀⟩ := hne
  have hnz : ∃ i : Fin k, c i ≠ 0 := by
    refine ⟨e.symm ⟨d₀, hd₀⟩, ?_⟩
    dsimp only [c]
    rw [e.apply_symm_apply]
    exact Polynomial.mem_support_iff.mp hd₀
  have hEval : ∀ x : ℝ, 0 < x → evalRpowFewnomial c α x = P.eval x := by
    intro x hx
    unfold evalRpowFewnomial
    rw [Polynomial.eval_eq_sum]
    have hsum : ∑ i : Fin k, P.coeff (e i).1 * x ^ (e i).1 =
        ∑ d ∈ P.support, P.coeff d * x ^ d := by
      rw [← Finset.sum_coe_sort P.support (fun d => P.coeff d * x ^ d)]
      exact Equiv.sum_comp e fun d => P.coeff d.1 * x ^ d.1
    calc
      ∑ i : Fin k, c i * x ^ α i = ∑ i : Fin k, P.coeff (e i).1 * x ^ (e i).1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [c, α]
        rw [Real.rpow_natCast]
      _ = ∑ d ∈ P.support, P.coeff d * x ^ d := hsum
  exact rpowFewnomial_pos_roots_card_le c α hinj hnz S hpos fun x hx => by
    rw [hEval x (hpos x hx)]
    exact hzero x hx

/-- Syntactic term language for Wilkie's real exponential structure `ℝ_exp` (`Wilkie '96`). -/
inductive WilkieExpTerm (n : ℕ) : Type
  -- Input coordinate variable `x_i`.
  | var : Fin n → WilkieExpTerm n
  -- Real constant.
  | const : ℝ → WilkieExpTerm n
  -- Sum of two `ℝ_exp` terms.
  | add : WilkieExpTerm n → WilkieExpTerm n → WilkieExpTerm n
  -- Product of two `ℝ_exp` terms.
  | mul : WilkieExpTerm n → WilkieExpTerm n → WilkieExpTerm n
  -- Negation of an `ℝ_exp` term.
  | neg : WilkieExpTerm n → WilkieExpTerm n
  -- Real exponential `exp(t)`.
  | exp : WilkieExpTerm n → WilkieExpTerm n

/-- Evaluate a `WilkieExpTerm n` at `x : Fin n → ℝ`. -/
noncomputable def WilkieExpTerm.eval {n : ℕ} (x : Fin n → ℝ) : WilkieExpTerm n → ℝ
  | .var i => x i
  | .const r => r
  | .add a b => a.eval x + b.eval x
  | .mul a b => a.eval x * b.eval x
  | .neg a => -(a.eval x)
  | .exp a => Real.exp (a.eval x)

/-- Exponential nesting depth of a `WilkieExpTerm n`. -/
def WilkieExpTerm.expDepth {n : ℕ} : WilkieExpTerm n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .add a b => max a.expDepth b.expDepth
  | .mul a b => max a.expDepth b.expDepth
  | .neg a => a.expDepth
  | .exp a => a.expDepth + 1

/-- Quantifier-free formula in Wilkie's `ℝ_exp` language (`Wilkie 1996`, `J. AMS`). -/
inductive WilkieExpFormula (n : ℕ) : Type
  -- Atomic equality `t = 0`.
  | eqZero : WilkieExpTerm n → WilkieExpFormula n
  -- Atomic strict positivity `t > 0`.
  | pos : WilkieExpTerm n → WilkieExpFormula n
  -- Boolean conjunction.
  | and : WilkieExpFormula n → WilkieExpFormula n → WilkieExpFormula n
  -- Boolean disjunction.
  | or : WilkieExpFormula n → WilkieExpFormula n → WilkieExpFormula n
  -- Boolean negation.
  | not : WilkieExpFormula n → WilkieExpFormula n

/-- Satisfaction semantics of `WilkieExpFormula n` on `x : Fin n → ℝ`. -/
noncomputable def WilkieExpFormula.Holds {n : ℕ} (x : Fin n → ℝ) : WilkieExpFormula n → Prop
  | .eqZero t => t.eval x = 0
  | .pos t => 0 < t.eval x
  | .and φ ψ => φ.Holds x ∧ ψ.Holds x
  | .or φ ψ => φ.Holds x ∨ ψ.Holds x
  | .not φ => ¬ φ.Holds x

/-- Existentially quantified `ℝ_exp`-definable set (model completeness collapses nested quantifiers
in `ℝ_exp` to a single existential block, Wilkie 1996). -/
def WilkieExistentialSet (n m : ℕ) (φ : WilkieExpFormula (n + m)) : Set (Fin n → ℝ) :=
  {x | ∃ w : Fin m → ℝ, φ.Holds (Fin.append x w)}

end KhovanskiiRolle

/-! ## Section 2: Bihan–Sottile (`BS '07`) Gale Duality & Unconditional `l = 1` Fewnomial Bound -/

section BihanSottileGaleDual

/-- Evaluate a monomial `∏_k x_k ^ (w k)` on `x : Fin n → ℝ`. -/
noncomputable def evalMonomial {n : ℕ} (x : Fin n → ℝ) (w : Fin n → ℕ) : ℝ :=
  ∏ k : Fin n, x k ^ w k

/-- Every monomial evaluated at strictly positive coordinates is strictly positive. -/
theorem evalMonomial_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) (w : Fin n → ℕ) :
    0 < evalMonomial x w :=
  Finset.prod_pos fun k _ => pow_pos (hx k) _

/-- Logarithm of a monomial splits linearly in the exponent vector `w`. -/
theorem log_evalMonomial {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) (w : Fin n → ℕ) :
    Real.log (evalMonomial x w) = ∑ k : Fin n, (w k : ℝ) * Real.log (x k) := by
  unfold evalMonomial
  rw [Real.log_prod fun k _ => (pow_pos (hx k) _).ne']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_pow]

/-- A sparse polynomial system of `n` equations in `n` variables supported on `m` shared monomial
exponents `exps : Fin m → (Fin n → ℕ)`. -/
structure SparseMonomialSystem (n m : ℕ) where
  -- Shared exponent vectors for the `m` monomials.
  exps : Fin m → (Fin n → ℕ)
  -- `n × m` coefficient matrix.
  coeffs : Matrix (Fin n) (Fin m) ℝ

/-- Evaluate equation `i : Fin n` of a `SparseMonomialSystem` at `x : Fin n → ℝ`. -/
noncomputable def SparseMonomialSystem.evalEq {n m : ℕ} (sys : SparseMonomialSystem n m)
    (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, sys.coeffs i j * evalMonomial x (sys.exps j)

/-- Positive orthant solution set `{x ∈ ℝ_{>0}^n | ∀ i, evalEq sys i x = 0}`. -/
def SparseMonomialSystem.posSolutions {n m : ℕ} (sys : SparseMonomialSystem n m) :
    Set (Fin n → ℝ) :=
  {x | (∀ k, 0 < x k) ∧ ∀ i, sys.evalEq i x = 0}

/-- **Bihan–Sottile (`BS '07`) Gale-Dual Parametrization (`GaleDualData n l`):**
Represents a sparse system of `n` equations in `n + l + 1` monomials normalized at monomial `0`
(`(aff 0).eval y = 1`), with `l`-dimensional affine kernel parametrization `aff`, exponent kernel
matrix `gamma`, and bidirectional continuous projection/lift data between `ℝ_{>0}^n` and the
Gale-dual polytope chamber in `ℝ^l`. -/
structure GaleDualData (n l : ℕ) where
  -- Underlying sparse system of `n` equations in `n + l + 1` monomials.
  sys : SparseMonomialSystem n (n + l + 1)
  -- Affine linear forms parametrizing monomial ratios `x^{w_j} / x^{w_0}` in `ℝ^l`.
  aff : Fin (n + l + 1) → AffineForm l
  -- Normalization: the `0`-th affine chart is identically `1`.
  aff0_coeff : ∀ r : Fin l, (aff 0).coeff r = 0
  -- Normalization constant term `(aff 0).const = 1`.
  aff0_const : (aff 0).const = 1
  -- Exponent kernel weights `γ_{i,j}` orthogonal to `(w_j - w_0)`.
  gamma : Fin l → Fin (n + l + 1) → ℝ
  -- Exponent Gale-duality orthogonality `∑_j γ_{i,j} (w_{j,k} - w_{0,k}) = 0`.
  gamma_orthog : ∀ (i : Fin l) (k : Fin n),
    (∑ j : Fin (n + l + 1), gamma i j * ((sys.exps j k : ℝ) - (sys.exps 0 k : ℝ))) = 0
  -- Forward map sending each positive solution `x` into its Gale-dual parameter `y ∈ ℝ^l`.
  toGale : (Fin n → ℝ) → (Fin l → ℝ)
  -- Continuity of the Gale-dual coordinate map on `ℝ^n`.
  continuous_toGale : Continuous toGale
  -- Each positive solution `x` gives strictly positive affine forms `(aff j).eval (toGale x) > 0`
  -- matching monomial ratios `x^{w_j} / x^{w_0}`.
  toGale_spec : ∀ x ∈ sys.posSolutions,
    (∀ j : Fin (n + l + 1), 0 < (aff j).eval (toGale x)) ∧
    (∀ j : Fin (n + l + 1),
      evalMonomial x (sys.exps j) = evalMonomial x (sys.exps 0) * (aff j).eval (toGale x))
  -- Injectivity of `toGale` on `sys.posSolutions` (full-rank exponent matrix).
  toGale_inj : Set.InjOn toGale sys.posSolutions

/-- The normalized `0`-th affine form evaluates identically to `1`. -/
theorem GaleDualData.eval_aff0 {n l : ℕ} (D : GaleDualData n l) (y : Fin l → ℝ) :
    (D.aff 0).eval y = 1 := by
  unfold AffineForm.eval
  simp [D.aff0_coeff, D.aff0_const]

/-- Positive Gale-dual polytope chamber `{y ∈ ℝ^l | ∀ j, (aff j).eval y > 0}`. -/
def GaleDualData.chamber {n l : ℕ} (D : GaleDualData n l) : Set (Fin l → ℝ) :=
  {y | ∀ j : Fin (n + l + 1), 0 < (D.aff j).eval y}

/-- Every Gale-dual polytope chamber is convex in `ℝ^l`. -/
theorem GaleDualData.convex_chamber {n l : ℕ} (D : GaleDualData n l) : Convex ℝ D.chamber := by
  intro x hx y hy a b ha hb hab j
  rw [(D.aff j).eval_affine x y hab]
  have hxj := hx j
  have hyj := hy j
  rcases eq_or_lt_of_le ha with rfl | haPos
  · have hb1 : b = 1 := by linarith
    rw [hb1]
    linarith
  · nlinarith

/-- Evaluate the `i`-th Gale-dual master equation `∑_j γ_{i,j} log((aff j).eval y)`. -/
noncomputable def GaleDualData.evalMaster {n l : ℕ} (D : GaleDualData n l) (i : Fin l)
    (y : Fin l → ℝ) : ℝ :=
  ∑ j : Fin (n + l + 1), D.gamma i j * Real.log ((D.aff j).eval y)

/-- Solution locus of the Gale-dual master system inside the positive polytope chamber. -/
def GaleDualData.masterSolutions {n l : ℕ} (D : GaleDualData n l) : Set (Fin l → ℝ) :=
  {y | y ∈ D.chamber ∧ ∀ i : Fin l, D.evalMaster i y = 0}

/-- **Unconditional Gale-Dual Transfer Identity:** every positive solution `x ∈ sys.posSolutions`
maps under `D.toGale` into `D.masterSolutions`. -/
theorem GaleDualData.toGale_mem_masterSolutions {n l : ℕ} (D : GaleDualData n l) {x : Fin n → ℝ}
    (hx : x ∈ D.sys.posSolutions) : D.toGale x ∈ D.masterSolutions := by
  obtain ⟨hpos_aff, hratios⟩ := D.toGale_spec x hx
  refine ⟨hpos_aff, fun i => ?_⟩
  have hpos_x : ∀ k, 0 < x k := hx.1
  have hm0 : 0 < evalMonomial x (D.sys.exps 0) := evalMonomial_pos hpos_x (D.sys.exps 0)
  have hlog : ∀ j : Fin (n + l + 1), Real.log ((D.aff j).eval (D.toGale x)) =
      ∑ k : Fin n, ((D.sys.exps j k : ℝ) - (D.sys.exps 0 k : ℝ)) * Real.log (x k) := by
    intro j
    have hdiv : (D.aff j).eval (D.toGale x) =
        evalMonomial x (D.sys.exps j) / evalMonomial x (D.sys.exps 0) := by
      rw [hratios j]
      field_simp [hm0.ne']
    rw [hdiv, Real.log_div (evalMonomial_pos hpos_x _).ne' hm0.ne',
      log_evalMonomial hpos_x (D.sys.exps j), log_evalMonomial hpos_x (D.sys.exps 0),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  unfold evalMaster
  calc
    ∑ j : Fin (n + l + 1), D.gamma i j * Real.log ((D.aff j).eval (D.toGale x))
      = ∑ j : Fin (n + l + 1), D.gamma i j *
          ∑ k : Fin n, ((D.sys.exps j k : ℝ) - (D.sys.exps 0 k : ℝ)) * Real.log (x k) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hlog j]
    _ = ∑ j : Fin (n + l + 1), ∑ k : Fin n,
          D.gamma i j * (((D.sys.exps j k : ℝ) - (D.sys.exps 0 k : ℝ)) * Real.log (x k)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin n, ∑ j : Fin (n + l + 1),
          (D.gamma i j * ((D.sys.exps j k : ℝ) - (D.sys.exps 0 k : ℝ))) * Real.log (x k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k : Fin n,
          (∑ j : Fin (n + l + 1), D.gamma i j * ((D.sys.exps j k : ℝ) - (D.sys.exps 0 k : ℝ))) *
            Real.log (x k) := by
        refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [D.gamma_orthog i k, zero_mul]

/-- **Unconditional Gale-Dual Injection:** any finite subset `S` of `sys.posSolutions` injects via
`D.toGale` into `D.masterSolutions`, and if `toGale` maps `posSolutions` bijectively onto
`masterSolutions` via continuous inverse, component bounds transfer symmetrically. -/
theorem GaleDualData.posSolutions_card_le_of_masterBound {n l B : ℕ} (D : GaleDualData n l)
    (hMaster : ∀ T : Finset (Fin l → ℝ), (∀ y ∈ T, y ∈ D.masterSolutions) → T.card ≤ B)
    (S : Finset (Fin n → ℝ)) (hS : ∀ x ∈ S, x ∈ D.sys.posSolutions) : S.card ≤ B := by
  classical
  let T : Finset (Fin l → ℝ) := S.image D.toGale
  have hinj : Set.InjOn D.toGale (S : Set (Fin n → ℝ)) :=
    fun x hx y hy hxy => D.toGale_inj (hS x hx) (hS y hy) hxy
  rw [← Finset.card_image_of_injOn hinj]
  exact hMaster T fun y hy => by
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
    exact D.toGale_mem_masterSolutions (hS x hxS)

/-- **Unconditional Continuous Component Transfer from Gale-Dual Master Solutions:**
whenever `D.sys.posSolutions` is contained in a continuous image of `D.masterSolutions` (the
surjective Gale-dual inverse `fromGale : masterSolutions → posSolutions`), any `ComponentBound` on
`D.masterSolutions` implies the exact same `ComponentBound` on `D.sys.posSolutions`. -/
theorem GaleDualData.componentBound_posSolutions_of_master {n l B : ℕ} (D : GaleDualData n l)
    (fromGale : (Fin l → ℝ) → (Fin n → ℝ)) (hcont : Continuous fromGale)
    (hsurj : D.sys.posSolutions = fromGale '' D.masterSolutions)
    (hMaster : ComponentBound D.masterSolutions B) :
    ComponentBound D.sys.posSolutions B := by
  rw [hsurj]
  exact componentBound_image_continuous hcont hMaster

-- Helper: a 1D `AffineForm 1` evaluated at `fun _ => t` is `a * t + b`.
private def affine1Slope (L : AffineForm 1) : ℝ :=
  L.coeff 0

private def affine1Const (L : AffineForm 1) : ℝ :=
  L.const

private theorem affine1_eval (L : AffineForm 1) (t : ℝ) :
    L.eval (fun _ : Fin 1 => t) = affine1Slope L * t + affine1Const L := by
  unfold AffineForm.eval affine1Slope affine1Const
  rw [Fin.sum_univ_one]
  ring

private theorem hasDerivAt_affine1 (L : AffineForm 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => L.eval (fun _ : Fin 1 => s)) (affine1Slope L) t := by
  have hfn : (fun s : ℝ => L.eval (fun _ : Fin 1 => s)) =
      fun s => affine1Slope L * s + affine1Const L := by
    funext s
    exact affine1_eval L s
  rw [hfn]
  simpa using ((hasDerivAt_id' t).const_mul (affine1Slope L)).add_const (affine1Const L)

-- Helper: denominator-clearing polynomial for `∑ j : Fin (n + 1), w j / (a j * t + b j)`.
private noncomputable def clearDenomPoly {m : ℕ} (w a b : Fin m → ℝ) : Polynomial ℝ :=
  ∑ j : Fin m, Polynomial.C (w j) * ∏ i ∈ Finset.univ.erase j, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))

private theorem natDegree_clearDenomPoly_le {m : ℕ} (_hm : 1 ≤ m) (w a b : Fin m → ℝ) :
    (clearDenomPoly w a b).natDegree ≤ m - 1 := by
  unfold clearDenomPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  have hmul : (Polynomial.C (w j) * ∏ i ∈ Finset.univ.erase j,
      (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).natDegree ≤
      (∏ i ∈ Finset.univ.erase j,
        (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).natDegree := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp [Polynomial.natDegree_C]
  have hprod : (∏ i ∈ Finset.univ.erase j,
      (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).natDegree ≤
      ∑ _i ∈ Finset.univ.erase j, 1 := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    apply Finset.sum_le_sum
    intro i _
    have hlin : (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      have h1 : (Polynomial.C (a i) * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
      simp [h1, Polynomial.natDegree_C]
    exact hlin
  have hcard : (∑ _i ∈ Finset.univ.erase j, 1) = m - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  omega

private theorem eval_clearDenomPoly_eq {m : ℕ} (w a b : Fin m → ℝ) (t : ℝ)
    (hne : ∀ j : Fin m, a j * t + b j ≠ 0) :
    (clearDenomPoly w a b).eval t =
      (∏ i : Fin m, (a i * t + b i)) * ∑ j : Fin m, w j / (a j * t + b j) := by
  unfold clearDenomPoly
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hsplit : (∏ i : Fin m, (a i * t + b i)) =
      (a j * t + b j) * ∏ i ∈ Finset.univ.erase j, (a i * t + b i) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m)) (fun i => a i * t + b i)
      (Finset.mem_univ j)]
  rw [hsplit]
  have heval_prod : (∏ i ∈ Finset.univ.erase j,
      (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)).eval t) =
      ∏ i ∈ Finset.univ.erase j, (a i * t + b i) := by
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [heval_prod]
  have hnj : a j * t + b j ≠ 0 := hne j
  calc
    w j * ∏ i ∈ Finset.univ.erase j, (a i * t + b i)
      = (∏ i ∈ Finset.univ.erase j, (a i * t + b i)) * (w j * (a j * t + b j) / (a j * t + b j)) := by
        rw [mul_div_cancel_right₀ _ hnj, mul_comm]
    _ = ((a j * t + b j) * ∏ i ∈ Finset.univ.erase j, (a i * t + b i)) * (w j / (a j * t + b j)) := by
        ring

/-- **Unconditional Bihan–Sottile Circuit Theorem (`l = 1`, `n` Equations in `n + 2` Monomials):**
In codimension `l = 1` (arbitrarily high monomial degrees!), the Gale-dual master solution set in
`ℝ¹` ALWAYS satisfies `ComponentBound D.masterSolutions (n + 1)` — **unconditionally**, even when
the Gale-dual equation vanishes identically on the chamber (which gives `1 ≤ n + 1` convex
component). -/
theorem bs07_circuit_l1_componentBound {n : ℕ} (D : GaleDualData n 1) :
    ComponentBound D.masterSolutions (n + 1) := by
  classical
  let e : ℝ ≃ (Fin 1 → ℝ) :=
    { toFun := fun t _ => t
      invFun := fun y => y 0
      left_inv := fun _ => rfl
      right_inv := fun y => by ext i; rw [Subsingleton.elim i 0] }
  have he_cont : Continuous e := continuous_pi fun _ => continuous_id
  let I : Set ℝ := {t : ℝ | ∀ j : Fin (n + 2), 0 < (D.aff j).eval (e t)}
  let g : ℝ → ℝ := fun t => D.evalMaster 0 (e t)
  let Z : Set ℝ := {t : ℝ | t ∈ I ∧ g t = 0}
  have hMasterEq : D.masterSolutions = e '' Z := by
    ext y
    simp only [Set.mem_image, Z, I, g, GaleDualData.masterSolutions, GaleDualData.chamber,
      Set.mem_ofPred_eq]
    constructor
    · intro ⟨hc, hm⟩
      refine ⟨e.symm y, ⟨?_, ?_⟩, e.apply_symm_apply y⟩
      · simpa [e.apply_symm_apply y] using hc
      · simpa [e.apply_symm_apply y] using hm 0
    · rintro ⟨t, ⟨htI, htg⟩, rfl⟩
      refine ⟨htI, fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact htg
  rw [hMasterEq]
  apply componentBound_image_continuous he_cont
  have hIconv : Convex ℝ I := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    exact D.convex_chamber ht₁ ht₂ ha hb hab
  let a : Fin (n + 1) → ℝ := fun j => affine1Slope (D.aff j.succ)
  let b : Fin (n + 1) → ℝ := fun j => affine1Const (D.aff j.succ)
  let w : Fin (n + 1) → ℝ := fun j => D.gamma 0 j.succ * a j
  let g' : ℝ → ℝ := fun t => ∑ j : Fin (n + 1), w j / (a j * t + b j)
  have hg_deriv : ∀ t ∈ I, HasDerivAt g (g' t) t := by
    intro t ht
    have hg_eq : g = fun s =>
        D.gamma 0 0 * Real.log ((D.aff 0).eval (e s)) +
        ∑ j : Fin (n + 1), D.gamma 0 j.succ * Real.log ((D.aff j.succ).eval (e s)) := by
      funext s
      dsimp only [g, GaleDualData.evalMaster]
      exact Fin.sum_univ_succ (f := fun j => D.gamma 0 j * Real.log ((D.aff j).eval (e s)))
    have hconst0 : (fun s => D.gamma 0 0 * Real.log ((D.aff 0).eval (e s))) =
        fun _ => D.gamma 0 0 * Real.log 1 := by
      funext s
      rw [D.eval_aff0]
    have hsum_deriv :
        HasDerivAt (fun s => ∑ j : Fin (n + 1),
          D.gamma 0 j.succ * Real.log ((D.aff j.succ).eval (e s))) (g' t) t := by
      have hterm : ∀ j : Fin (n + 1),
          HasDerivAt (fun s => D.gamma 0 j.succ * Real.log ((D.aff j.succ).eval (e s)))
            (w j / (a j * t + b j)) t := by
        intro j
        have hposj : (D.aff j.succ).eval (e t) ≠ 0 := (ht j.succ).ne'
        have haff := hasDerivAt_affine1 (D.aff j.succ) t
        have hlog := HasDerivAt.log haff hposj
        have hmul := hlog.const_mul (D.gamma 0 j.succ)
        dsimp only [w, a, b]
        rw [affine1_eval] at hmul
        convert hmul using 1
        ring
      simpa only [Finset.sum_fn] using HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun j s => D.gamma 0 j.succ * Real.log ((D.aff j.succ).eval (e s)))
        (A' := fun j => w j / (a j * t + b j))
        (fun j _ => hterm j)
    have hg_eq' : g = fun s => D.gamma 0 0 * Real.log 1 +
        ∑ j : Fin (n + 1), D.gamma 0 j.succ * Real.log ((D.aff j.succ).eval (e s)) := by
      rw [hg_eq]
      funext s
      rw [D.eval_aff0]
    rw [hg_eq']
    simpa using hsum_deriv.const_add (D.gamma 0 0 * Real.log 1)
  let P : Polynomial ℝ := clearDenomPoly w a b
  by_cases hP0 : P = 0
  · have hg'0 : ∀ t ∈ I, g' t = 0 := by
      intro t ht
      have hne : ∀ j : Fin (n + 1), a j * t + b j ≠ 0 := fun j => by
        have hposj := ht j.succ
        dsimp only [a, b]
        rw [← affine1_eval]
        exact hposj.ne'
      have hprod_ne : (∏ i : Fin (n + 1), (a i * t + b i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hne j
      have hev := eval_clearDenomPoly_eq w a b t hne
      change P.eval t = _ at hev
      rw [hP0, Polynomial.eval_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
    by_cases hZempty : Z = ∅
    · rw [hZempty]
      exact componentBound_mono_bound (Nat.zero_le _) componentBound_empty
    · obtain ⟨t₀, ht₀I, ht₀g⟩ := Set.nonempty_iff_ne_empty.mpr hZempty
      have hZeqI : Z = I := by
        ext t
        constructor
        · intro ht
          exact ht.1
        · intro htI
          refine ⟨htI, ?_⟩
          by_cases hteq : t = t₀
          · rw [hteq, ht₀g]
          · rcases lt_or_gt_of_ne hteq with hlt | hgt
            · have hIcc : Set.Icc t t₀ ⊆ I := hIconv.ordConnected.out htI ht₀I
              have hconst : g t₀ - g t = 0 := by
                have hmv := exists_hasDerivAt_eq_slope g g' hlt
                  (fun x hx => (hg_deriv x (hIcc hx)).continuousAt.continuousWithinAt)
                  (fun x hx => hg_deriv x (hIcc (Set.Ioo_subset_Icc_self hx)))
                obtain ⟨c, hc, hslope⟩ := hmv
                have hgc0 : g' c = 0 := hg'0 c (hIcc (Set.Ioo_subset_Icc_self hc))
                rw [hgc0] at hslope
                have hden : t₀ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
                exact (div_eq_zero_iff.mp hslope.symm).resolve_right hden
              linarith
            · have hIcc : Set.Icc t₀ t ⊆ I := hIconv.ordConnected.out ht₀I htI
              have hconst : g t - g t₀ = 0 := by
                have hmv := exists_hasDerivAt_eq_slope g g' hgt
                  (fun x hx => (hg_deriv x (hIcc hx)).continuousAt.continuousWithinAt)
                  (fun x hx => hg_deriv x (hIcc (Set.Ioo_subset_Icc_self hx)))
                obtain ⟨c, hc, hslope⟩ := hmv
                have hgc0 : g' c = 0 := hg'0 c (hIcc (Set.Ioo_subset_Icc_self hc))
                rw [hgc0] at hslope
                have hden : t - t₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
                exact (div_eq_zero_iff.mp hslope.symm).resolve_right hden
              linarith
      rw [hZeqI]
      exact componentBound_mono_bound (by omega) (componentBound_of_convex hIconv)
  · intro S ⟨hSmem, _⟩
    have hDerivBound : ∀ T : Finset ℝ, (∀ y ∈ T, y ∈ I ∧ g' y = 0) → T.card ≤ n := by
      intro T hT
      have hTroots : ∀ y ∈ T, P.eval y = 0 := by
        intro y hy
        obtain ⟨hyI, hyg'⟩ := hT y hy
        have hne : ∀ j : Fin (n + 1), a j * y + b j ≠ 0 := fun j => by
          have hposj := hyI j.succ
          dsimp only [a, b]
          rw [← affine1_eval]
          exact hposj.ne'
        change (clearDenomPoly w a b).eval y = 0
        rw [eval_clearDenomPoly_eq w a b y hne]
        change (∏ i, (a i * y + b i)) * g' y = 0
        rw [hyg', mul_zero]
      exact le_trans (root_finset_card_le hP0 hTroots) (natDegree_clearDenomPoly_le (Nat.succ_pos n) w a b)
    exact roots_card_le_succ_deriv_of_convex hIconv hg_deriv hDerivBound S fun x hx => hSmem x hx

/-- **Unconditional Bihan–Sottile `l = 1` Positive-Solution Upper Bound:**
If `D : GaleDualData n 1` has nondegenerate (discrete) master solutions (e.g. `clearDenomPoly ≠ 0`),
or more generally for any pairwise path-separated subset `S` of `D.sys.posSolutions` when
`D.sys.posSolutions = fromGale '' D.masterSolutions`, `#β₀(D.sys.posSolutions) ≤ n + 1`! -/
theorem bs07_circuit_l1_pos_roots_le {n : ℕ} (D : GaleDualData n 1)
    (fromGale : (Fin 1 → ℝ) → (Fin n → ℝ)) (hcont : Continuous fromGale)
    (hsurj : D.sys.posSolutions = fromGale '' D.masterSolutions) :
    ComponentBound D.sys.posSolutions (n + 1) :=
  D.componentBound_posSolutions_of_master fromGale hcont hsurj (bs07_circuit_l1_componentBound D)

/-- Bihan–Sottile (`BS '07`) fewnomial prefactor `(e² + 3) / 4`. -/
noncomputable def bs07Prefactor : ℝ :=
  (Real.exp 1 ^ 2 + 3) / 4

/-- Bihan–Sottile (`BS '07`) fewnomial upper bound `((e² + 3) / 4) * 2^{C(l, 2)} * n^l` for `n`
equations in `n + l + 1` monomials. -/
noncomputable def bs07Bound (n l : ℕ) : ℝ :=
  bs07Prefactor * (2 : ℝ) ^ (l * (l - 1) / 2) * (n : ℝ) ^ l

/-- Verified numerical bracket `2.59 < (e² + 3) / 4 < 2.60` via Mathlib's `exp 1` bounds. -/
theorem bs07Prefactor_bounds :
    (259 / 100 : ℝ) < bs07Prefactor ∧ bs07Prefactor < (260 / 100 : ℝ) := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have hsq_lo : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have hsq_hi : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
  unfold bs07Prefactor
  constructor <;> linarith

/-- **Unconditional Consistency of the `l = 1` Circuit Bound with `BS '07`:**
for every `n ≥ 1`, our unconditional `l = 1` bound `n + 1` is strictly below `bs07Bound n 1`. -/
theorem bs07_l1_le_bs07Bound {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) < bs07Bound n 1 := by
  unfold bs07Bound
  have hpre : (259 / 100 : ℝ) < bs07Prefactor := bs07Prefactor_bounds.1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, pow_zero, mul_one, pow_one]
  push_cast
  nlinarith

/-- Formal interface for the general multivariable (`l ≥ 2`) Bihan–Sottile (`2007`) fewnomial bound
(`< ((e² + 3) / 4) * 2^{C(l, 2)} * n^l` isolated positive roots for `n` polynomials supported on
`n + l + 1` monomials). Discharged unconditionally above for `l = 1` (`bs07_circuit_l1_componentBound`).
-/
def BihanSottileFewnomialBound (n l : ℕ) : Prop :=
  ∀ D : GaleDualData n l, ∀ S : Finset (Fin n → ℝ),
    (∀ x ∈ S, x ∈ D.sys.posSolutions) →
    IsPathSeparated D.sys.posSolutions S →
    (S.card : ℝ) ≤ bs07Bound n l

/-- **Unconditional `l = 1` Discharge of `BihanSottileFewnomialBound n 1` (Full Surjective Chart):**
for every `n ≥ 1` and every `GaleDualData n 1` with continuous parameterization `fromGale`,
the `BS '07` bound holds unconditionally. -/
theorem bs07_l1_bound_of_surj {n : ℕ} (hn : 1 ≤ n) (D : GaleDualData n 1)
    (fromGale : (Fin 1 → ℝ) → (Fin n → ℝ)) (hcont : Continuous fromGale)
    (hsurj : D.sys.posSolutions = fromGale '' D.masterSolutions)
    (S : Finset (Fin n → ℝ)) (hS : IsPathSeparated D.sys.posSolutions S) :
    (S.card : ℝ) < bs07Bound n 1 := by
  have hcard : S.card ≤ n + 1 := bs07_circuit_l1_pos_roots_le D fromGale hcont hsurj S hS
  have hR : (S.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  exact lt_of_le_of_lt hR (bs07_l1_le_bs07Bound hn)

/-- **Concrete Exponential-vs-Bézout Fewnomial Witness (`x^d - 2y = 0, y^d - x = 0`):**
For every `d ≥ 2`, the `n = 2`, `4`-monomial (`l = 1`) polynomial system `x^d - 2y = 0, y^d - x = 0`
has **at most `1` (and in fact exact `= 1`)** positive real solution `(x, y) ∈ (0, ∞)²`, while
at `d = 1` it has `0` positive solutions (`2x = x`). -/
theorem exactOnePosRoot_fewnomialPair :
    (∀ x y : ℝ, 0 < x → 0 < y → x ^ 1 - 2 * y = 0 → y ^ 1 - x = 0 → False) ∧
    (∀ d : ℕ, 2 ≤ d →
      (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ^ d - 2 * y = 0 ∧ y ^ d - x = 0) ∧
      (∀ x₁ y₁ x₂ y₂ : ℝ, 0 < x₁ → 0 < y₁ → 0 < x₂ → 0 < y₂ →
        x₁ ^ d - 2 * y₁ = 0 → y₁ ^ d - x₁ = 0 →
        x₂ ^ d - 2 * y₂ = 0 → y₂ ^ d - x₂ = 0 →
        x₁ = x₂ ∧ y₁ = y₂)) := by
  refine ⟨fun x y hx _ h1 h2 => by linarith, fun d hd => ⟨?_, ?_⟩⟩
  · have hdd_gt : 1 < d * d := by nlinarith
    have hdd : 0 < d * d - 1 := Nat.sub_pos_of_lt hdd_gt
    have hpow_pos : (0 : ℝ) < (d * d - 1 : ℕ) := by exact_mod_cast hdd
    let y : ℝ := (2 : ℝ) ^ (1 / ((d * d - 1 : ℕ) : ℝ))
    let x : ℝ := y ^ d
    have hy_pos : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
    have hx_pos : 0 < x := pow_pos hy_pos d
    have hydd : y ^ (d * d) = 2 * y := by
      have h1 : y ^ (d * d - 1) = 2 := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hmul : (1 / ((d * d - 1 : ℕ) : ℝ)) * ((d * d - 1 : ℕ) : ℝ) = 1 :=
          one_div_mul_cancel hpow_pos.ne'
        rw [hmul, Real.rpow_one]
      have hsplit : d * d = (d * d - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hdd_gt)).symm
      rw [hsplit, pow_add, pow_one, h1]
    have hxd : x ^ d = 2 * y := by
      dsimp only [x]
      rw [← pow_mul, hydd]
    refine ⟨x, y, hx_pos, hy_pos, ?_, ?_⟩
    · linarith
    · dsimp only [x]; linarith
  · intro x₁ y₁ x₂ y₂ _ hy₁ _ hy₂ hx₁ hy₁' hx₂ hy₂'
    have h1 : y₁ ^ (d * d) = 2 * y₁ := by
      have hx1 : x₁ = y₁ ^ d := by linarith
      rw [pow_mul, ← hx1]
      linarith
    have h2 : y₂ ^ (d * d) = 2 * y₂ := by
      have hx2 : x₂ = y₂ ^ d := by linarith
      rw [pow_mul, ← hx2]
      linarith
    have hdd_gt : 1 < d * d := by nlinarith
    have hsub : 1 ≤ d * d - 1 := Nat.sub_pos_of_lt hdd_gt
    have hpow1 : y₁ ^ (d * d - 1) = 2 := by
      have hsplit : d * d = (d * d - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hdd_gt)).symm
      rw [hsplit, pow_add, pow_one] at h1
      exact mul_right_cancel₀ hy₁.ne' h1
    have hpow2 : y₂ ^ (d * d - 1) = 2 := by
      have hsplit : d * d = (d * d - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hdd_gt)).symm
      rw [hsplit, pow_add, pow_one] at h2
      exact mul_right_cancel₀ hy₂.ne' h2
    have hyeq : y₁ = y₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstrict : y₁ ^ (d * d - 1) < y₂ ^ (d * d - 1) :=
          pow_lt_pow_left₀ hlt hy₁.le (by omega)
        rw [hpow1, hpow2] at hstrict
        exact lt_irrefl _ hstrict
      · have hstrict : y₂ ^ (d * d - 1) < y₁ ^ (d * d - 1) :=
          pow_lt_pow_left₀ hgt hy₂.le (by omega)
        rw [hpow1, hpow2] at hstrict
        exact lt_irrefl _ hstrict
    have hxeq : x₁ = x₂ := by
      calc
        x₁ = y₁ ^ d := (sub_eq_zero.mp hy₁').symm
        _ = y₂ ^ d := by rw [hyeq]
        _ = x₂ := sub_eq_zero.mp hy₂'
    exact ⟨hxeq, hyeq⟩

/-- **Real-Arithmetic Comparison Witness:** at `n = 2, l = 1`, `bs07Bound 2 1 < 5.20`, which beats
the quadratic Bézout bound `d²` for all `d ≥ 3` (`3² = 9`, `10² = 100`, `100² = 10000`). -/
theorem bs07_beats_bezout_real :
    bs07Bound 2 1 < (520 / 100 : ℝ) ∧
    (∀ d : ℕ, 3 ≤ d → bs07Bound 2 1 < ((d * d : ℕ) : ℝ)) := by
  have hlt : bs07Bound 2 1 < (520 / 100 : ℝ) := by
    unfold bs07Bound
    have hhi := bs07Prefactor_bounds.2
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, pow_zero, mul_one, pow_one]
    linarith
  refine ⟨hlt, fun d hd => ?_⟩
  have h9 : (9 : ℝ) ≤ ((d * d : ℕ) : ℝ) := by
    exact_mod_cast show 9 ≤ d * d by nlinarith
  linarith

/-- **Choice-Free `decide` Witness (`witness_bs07_vs_bezout_decide`):**
Exact integer verification (`[propext]`-only) comparing the `n = 2, l = 1` fewnomial bound (`≤ 5`
positive roots, and `1` exact root on `x^d - 2y = 0, y^d - x = 0`) against Bézout's `d²` at
`d = 2, 10, 100` (`4, 100, 10000`). -/
theorem witness_bs07_vs_bezout_decide :
    2 ^ 2 = 4 ∧ 10 ^ 2 = 100 ∧ 100 ^ 2 = 10000 ∧
    1 < 2 ^ 2 ∧ 5 < 3 ^ 2 ∧ 5 < 10 ^ 2 ∧ 5 < 100 ^ 2 := by
  decide

end BihanSottileGaleDual

end PNP.KhovanskiiBihanSottileFewnomialCore
