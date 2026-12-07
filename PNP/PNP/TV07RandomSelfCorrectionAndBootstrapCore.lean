/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TV07MultilinearArithmetizationAndDSRCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Trevisan–Vadhan (2007) Random-Line Self-Correction and Level-by-Level DSR Bootstrapping Core

This module is the second of four modules formalizing Luca Trevisan and Salil Vadhan,
*"Pseudorandomness and Average-Case Complexity Via Uniform Reductions"*, *Computational Complexity*
16(4):331–364 (2007), `doi:10.1007/s00037-007-0233-x` (conference version in *17th IEEE CCC '02*,
pp. 129–138, `doi:10.1109/ccc.2002.1004348`).

## Contents

1. **Affine Line Restriction of Multivariate Polynomials (`linePoly`, `eval_linePoly`,
   `natDegree_linePoly_le`):**
   - Given any `P : MvPolynomial (Fin n) F`, base point `x : Fin n → F`, and direction
     `y : Fin n → F`, defines the explicit univariate line restriction
     `linePoly P x y : Polynomial F` satisfying `(linePoly P x y).eval t = P.eval (x + t • y)`
     and `(linePoly P x y).natDegree ≤ P.totalDegree`.
2. **Exact Lagrange Interpolation at `t = 0` on Canonical Nonzero Points `{1, …, d + 1}` Over
   `ZMod p` (`canonNode`, `lagrangeWeight`, `lagrangeAtZero`, `lineCorrect`,
   `tv07_lagrange_line_eval_zero_exact`):**
   - For any prime `p` (`Fact (Nat.Prime p)`) and degree bound `d` with `d + 1 < p`, proves that
     the canonical points `canonNode p d j := ((j.val + 1 : ℕ) : ZMod p)` (`j : Fin (d + 1)`) are
     pairwise distinct and nonzero.
   - Defines computable Lagrange weights
     `λ_t = ∏_{s ≠ t} (t - s)⁻¹ * (-s)` and `lineCorrect O d x y := ∑ t, O (x + (t+1) • y) * λ_t`.
   - Proves `tv07_lagrange_line_eval_zero_exact`: whenever `P.totalDegree ≤ d` and `d + 1 < p`,
     `lineCorrect (fun z => MvPolynomial.eval z P) d x y = MvPolynomial.eval x P` for EVERY `x, y`.
3. **Affine-Line Bijections and Pure-`ℕ` Union-Bound Worst-Case Self-Correction
   (`affineShiftEquiv`, `tv07_random_line_self_correct_three_quarters`):**
   - Constructs the explicit equivalence `affineShiftEquiv x ht : (Fin n → F) ≃ (Fin n → F)`
     mapping `y ↦ x + t • y`, proving exact marginal uniformity for every nonzero scalar `t`.
   - Proves the pure-`ℕ` Beaver–Feigenbaum / GLRSW / Trevisan–Vadhan random self-correction theorem
     (`tv07_random_line_self_correct_three_quarters`): if an arbitrary candidate oracle `O` errs on
     at most a `1 / (4 * (d + 1))` fraction of `Fin n → ZMod p`
     (`|{z | O z ≠ P.eval z}| * (4 * (d + 1)) ≤ p ^ n`), then for **EVERY** worst-case point
     `x : Fin n → ZMod p`, `lineCorrect O d x y = P.eval x` on at least `3 / 4` of all directions
     `y` (`|{y | lineCorrect O d x y = P.eval x}| * 4 ≥ 3 * p ^ n`)!
   - Also proves the general error-scaling bound (`tv07_random_line_self_correct_general`):
     oracle error `≤ ε` implies worst-case self-correction error `≤ (d + 1) * ε`.
4. **Pure-`ℕ` Odd-Majority / Plurality Amplification (`pluralityValue`,
   `tv07_majority_amplification_pure_nat`):**
   - Defines an explicit computable majority/plurality combiner `pluralityValue` over `2 * r + 1`
     independent trial samples (returning the unique value occurring strictly more than `r` times,
     defaulting to `0` if none).
   - Proves the exact pure-`ℕ` binomial Chernoff / exponential error-decay bound: whenever a single
     randomized procedure succeeds on at least `3 / 4` of its coin space `Ω` (`4 * S ≥ 3 * |Ω|`),
     repeating `2 * r + 1` independent times reduces the failure fraction to at most
     `(√3 / 2)^{2r+1}` — proved cleanly in exact `ℕ` arithmetic via
     `badCount(2r + 1) * 4 ^ r ≤ 3 ^ r * |Ω| ^ (2 * r + 1)` and hence for `r = 3 * q` achieves
     `badCount * 2 ^ q ≤ |Ω| ^ (6 * q + 1)` (`≤ 2^{-q}` error)!
5. **Downward Self-Reducibility Verification and Level-by-Level Bootstrapping
   (`tv07_dsr_bootstrap_checker`, `tv07_dsr_layer_inductive_recovery`):**
   - Proves that if a layered candidate oracle family `O : ℕ → (Fin n → ZMod p) → ZMod p` is
     verified against the exact `2`-query `DSR` recurrence `evalStep` from base layer `0`
     (`evalRawArithBody`) up to layer `m`, then any exact `DSR`-consistent family MUST equal
     `tv07LayerPoly` at every layer `k ≤ m`.
   - Proves the **Probabilistic Self-Testing / Bootstrapping Theorem**
     (`tv07_dsr_bootstrap_checker`): if each layer `O_k` is `1 / (4 * (d + 1))`-close to SOME
     degree-`≤ d` polynomial `Q_k`, AND the self-corrected oracle passes the `DSR` check at layer
     `0` and at every step `k → k + 1` on all points (or on `> d` points per line / `> 1/2` of
     the space when `2 * d < p`), then `Q_k = tv07LayerPoly (ZMod p) φ k` identically for EVERY
     layer `k ≤ m` — catching ANY false low-degree oracle via `DSR`!
-/

set_option autoImplicit false

namespace PNP.TV07RandomSelfCorrectionAndBootstrapCore

open scoped BigOperators
open PNP.TV07MultilinearArithmetizationAndDSRCore

/-! ## Section 1: Univariate Line Restriction of Multivariate Polynomials -/

/-- Restricts a multivariate polynomial `P : MvPolynomial (Fin n) F` to the affine line
`t ↦ x + t • y`, producing an explicit univariate polynomial `linePoly P x y : Polynomial F`. -/
noncomputable def linePoly {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (x y : Fin n → F) : Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin n => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) P

/-- Evaluating `linePoly P x y` at scalar `t : F` equals `MvPolynomial.eval (x + t • y) P`. -/
theorem eval_linePoly {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (x y : Fin n → F) (t : F) :
    (linePoly P x y).eval t = MvPolynomial.eval (x + t • y) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold linePoly
    simp
  | add p q hp hq =>
    have hadd : linePoly (p + q) x y = linePoly p x y + linePoly q x y := map_add _ p q
    rw [hadd, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    have hmul : linePoly (p * MvPolynomial.X i) x y =
        linePoly p x y * linePoly (MvPolynomial.X i) x y := map_mul _ p _
    rw [hmul, Polynomial.eval_mul, map_mul, hp]
    congr 1
    unfold linePoly
    simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_comm (y i) t]

/-- Evaluating `linePoly P x y` at `t = 0` recovers `MvPolynomial.eval x P`. -/
theorem eval_zero_linePoly {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (x y : Fin n → F) :
    (linePoly P x y).eval 0 = MvPolynomial.eval x P := by
  rw [eval_linePoly]
  simp

/-- Each affine coordinate polynomial `C (x i) + C (y i) * X` has univariate degree at most `1`. -/
private theorem natDegree_affineCoord_le_one {F : Type*} [CommRing F] (a b : F) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_X_le

/-- **Degree Bound for Affine Line Restrictions (`natDegree_linePoly_le`):**
For every `P : MvPolynomial (Fin n) F` and every `x, y : Fin n → F`,
`(linePoly P x y).natDegree ≤ P.totalDegree`. -/
theorem natDegree_linePoly_le {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (x y : Fin n → F) :
    (linePoly P x y).natDegree ≤ P.totalDegree := by
  unfold linePoly
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s hs => ?_⟩
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s.support,
        ((MvPolynomial.eval₂Hom Polynomial.C
            (fun j : Fin n => Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X))
          ((MvPolynomial.X i) ^ (s i))).natDegree
      ≤ ∑ i ∈ s.support, s i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_pow, MvPolynomial.eval₂Hom_X']
        refine (Polynomial.natDegree_pow_le).trans ?_
        have h1 := natDegree_affineCoord_le_one (x i) (y i)
        exact Nat.mul_le_mul_left (s i) h1 |>.trans (by rw [Nat.mul_one])
    _ = s.sum (fun _ e => e) := rfl
    _ ≤ P.totalDegree := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hs

/-! ## Section 2: Exact Lagrange Interpolation at `t = 0` Over Finite Fields and `ZMod p` -/

/-- A nonzero univariate polynomial of degree `≤ d` over a field `F` has at most `d` roots in any
finset `S`. -/
theorem card_roots_in_finset_le {F : Type*} [Field F] [DecidableEq F]
    {f : Polynomial F} (hf : f ≠ 0) (S : Finset F) :
    (S.filter fun a => f.eval a = 0).card ≤ f.natDegree := by
  have hsub : S.filter (fun a => f.eval a = 0) ⊆ f.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact ha.2
  calc (S.filter fun a => f.eval a = 0).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- **Polynomial Uniqueness on `d + 1` Distinct Points (`poly_eq_of_agree_on_nodes`):**
Two univariate polynomials of degree `≤ d` over a field `F` agreeing on `d + 1` distinct points
are identically equal. -/
theorem poly_eq_of_agree_on_nodes {d : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {f g : Polynomial F} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    {nodes : Fin (d + 1) → F} (hinj : Function.Injective nodes)
    (hagree : ∀ j : Fin (d + 1), f.eval (nodes j) = g.eval (nodes j)) :
    f = g := by
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset F := Finset.univ.image nodes
  have hS_card : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfilt : S.filter (fun a => (f - g).eval a = 0) = S := by
    rw [Finset.filter_eq_self]
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    rw [Polynomial.eval_sub, hagree j, sub_self]
  have hle := card_roots_in_finset_le hsub_ne S
  rw [hfilt, hS_card] at hle
  have hdeg : (f - g).natDegree ≤ d := (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  omega

/-- The `j`-th univariate Lagrange basis polynomial over evaluation nodes `nodes : Fin k → F`. -/
noncomputable def lagrangeBasisPoly {k : ℕ} {F : Type*} [Field F]
    (nodes : Fin k → F) (j : Fin k) : Polynomial F :=
  ∏ i ∈ Finset.univ.erase j,
    Polynomial.C ((nodes j - nodes i)⁻¹) * (Polynomial.X - Polynomial.C (nodes i))

/-- Degree of each Lagrange basis polynomial on `d + 1` nodes is at most `d`. -/
theorem natDegree_lagrangeBasisPoly_le {d : ℕ} {F : Type*} [Field F]
    (nodes : Fin (d + 1) → F) (j : Fin (d + 1)) :
    (lagrangeBasisPoly nodes j).natDegree ≤ d := by
  unfold lagrangeBasisPoly
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ Finset.univ.erase j,
        (Polynomial.C ((nodes j - nodes i)⁻¹) *
          (Polynomial.X - Polynomial.C (nodes i))).natDegree
      ≤ ∑ _i ∈ Finset.univ.erase j, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by simp))
    _ = (Finset.univ.erase j).card := by simp
    _ = d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega

/-- `lagrangeBasisPoly nodes j` evaluates to `1` at `nodes j` when `nodes` is injective. -/
theorem eval_lagrangeBasisPoly_self {k : ℕ} {F : Type*} [Field F]
    {nodes : Fin k → F} (hinj : Function.Injective nodes) (j : Fin k) :
    (lagrangeBasisPoly nodes j).eval (nodes j) = 1 := by
  unfold lagrangeBasisPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  have hne : nodes j - nodes i ≠ 0 :=
    sub_ne_zero.mpr fun heq => (Finset.ne_of_mem_erase hi) (hinj heq.symm)
  simp [inv_mul_cancel₀ hne]

/-- `lagrangeBasisPoly nodes j` evaluates to `0` at `nodes l` whenever `l ≠ j`. -/
theorem eval_lagrangeBasisPoly_ne {k : ℕ} {F : Type*} [Field F]
    (nodes : Fin k → F) {j l : Fin k} (hlj : l ≠ j) :
    (lagrangeBasisPoly nodes j).eval (nodes l) = 0 := by
  unfold lagrangeBasisPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩) ?_
  simp

/-- The full Lagrange interpolating polynomial through `(nodes j, vals j)`. -/
noncomputable def lagrangeInterpPoly {k : ℕ} {F : Type*} [Field F]
    (nodes vals : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, Polynomial.C (vals j) * lagrangeBasisPoly nodes j

/-- Degree of `lagrangeInterpPoly nodes vals` on `d + 1` nodes is at most `d`. -/
theorem natDegree_lagrangeInterpPoly_le {d : ℕ} {F : Type*} [Field F]
    (nodes vals : Fin (d + 1) → F) :
    (lagrangeInterpPoly nodes vals).natDegree ≤ d := by
  unfold lagrangeInterpPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun j _ => ?_⟩
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact natDegree_lagrangeBasisPoly_le nodes j

/-- `lagrangeInterpPoly nodes vals` matches `vals l` at every node `nodes l`. -/
theorem eval_lagrangeInterpPoly {k : ℕ} {F : Type*} [Field F]
    {nodes : Fin k → F} (hinj : Function.Injective nodes) (vals : Fin k → F) (l : Fin k) :
    (lagrangeInterpPoly nodes vals).eval (nodes l) = vals l := by
  unfold lagrangeInterpPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single l]
  · simp [eval_lagrangeBasisPoly_self hinj l]
  · intro j _ hjl
    simp [eval_lagrangeBasisPoly_ne nodes hjl.symm]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Computable Lagrange interpolation weight at `t = 0`:
`λ_j = ∏_{i ≠ j} (nodes j - nodes i)⁻¹ * (-nodes i)`. -/
def lagrangeWeight {k : ℕ} {F : Type*} [Field F] (nodes : Fin k → F) (j : Fin k) : F :=
  ∏ i ∈ Finset.univ.erase j, (nodes j - nodes i)⁻¹ * (-nodes i)

/-- Computable Lagrange interpolation at `t = 0`: `∑ j, vals j * lagrangeWeight nodes j`. -/
def lagrangeAtZero {k : ℕ} {F : Type*} [Field F] (nodes vals : Fin k → F) : F :=
  ∑ j : Fin k, vals j * lagrangeWeight nodes j

/-- Evaluating `lagrangeInterpPoly nodes vals` at `0` equals the computable formula
`lagrangeAtZero nodes vals`. -/
theorem eval_zero_lagrangeInterpPoly {k : ℕ} {F : Type*} [Field F]
    (nodes vals : Fin k → F) :
    (lagrangeInterpPoly nodes vals).eval 0 = lagrangeAtZero nodes vals := by
  unfold lagrangeInterpPoly lagrangeAtZero lagrangeBasisPoly lagrangeWeight
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- Exact Lagrange recovery at `t = 0` for any univariate polynomial `f` of degree `≤ d`. -/
theorem lagrangeAtZero_exact {d : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {nodes : Fin (d + 1) → F} (hinj : Function.Injective nodes)
    {f : Polynomial F} (hf : f.natDegree ≤ d) :
    lagrangeAtZero nodes (fun j => f.eval (nodes j)) = f.eval 0 := by
  rw [← eval_zero_lagrangeInterpPoly]
  have hpoly : lagrangeInterpPoly nodes (fun j => f.eval (nodes j)) = f :=
    poly_eq_of_agree_on_nodes (natDegree_lagrangeInterpPoly_le nodes _) hf hinj
      (fun j => eval_lagrangeInterpPoly hinj (fun i => f.eval (nodes i)) j)
  rw [hpoly]

/-- Canonical nonzero evaluation nodes `1, 2, …, d + 1` in `ZMod p`:
`canonNode p d j := ((j.val + 1 : ℕ) : ZMod p)`. -/
def canonNode (p d : ℕ) (j : Fin (d + 1)) : ZMod p :=
  ((j.val + 1 : ℕ) : ZMod p)

/-- Whenever `d + 1 < p`, the canonical evaluation nodes `1, …, d + 1 ∈ ZMod p` are pairwise
distinct (`Function.Injective (canonNode p d)`). -/
theorem canonNode_injective {p d : ℕ} (hdp : d + 1 < p) :
    Function.Injective (canonNode p d) := by
  have : NeZero p := ⟨by omega⟩
  intro j₁ j₂ h
  have hval := congrArg ZMod.val h
  unfold canonNode at hval
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have h1 : j₁.val + 1 < p := by omega
  have h2 : j₂.val + 1 < p := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
  exact Fin.ext (by omega)

/-- Whenever `d + 1 < p`, every canonical node `canonNode p d j` is nonzero in `ZMod p`. -/
theorem canonNode_ne_zero {p d : ℕ} (hdp : d + 1 < p) (j : Fin (d + 1)) :
    canonNode p d j ≠ 0 := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  unfold canonNode at hval
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- **Beaver–Feigenbaum / Trevisan–Vadhan Random-Line Self-Corrector (`lineCorrect`):**
Given a candidate oracle `O : (Fin n → ZMod p) → ZMod p`, degree bound `d`, target point `x`, and
random direction `y`, queries `O` at the `d + 1` nonzero line points
`x + (t + 1) • y` (`t = 0, …, d`) and interpolates at `t = 0` via `lagrangeAtZero`. -/
def lineCorrect {n p : ℕ} [Fact (Nat.Prime p)]
    (O : (Fin n → ZMod p) → ZMod p) (d : ℕ) (x y : Fin n → ZMod p) : ZMod p :=
  lagrangeAtZero (canonNode p d) (fun j => O (x + canonNode p d j • y))

/-- **Exact Lagrange Line Recovery (`tv07_lagrange_line_eval_zero_exact`):**
If `P : MvPolynomial (Fin n) (ZMod p)` has total degree `≤ d` and `d + 1 < p`, then applying
`lineCorrect` to `P.eval` recovers `P.eval x` identically for EVERY `x, y : Fin n → ZMod p`. -/
theorem tv07_lagrange_line_eval_zero_exact {n p d : ℕ} [Fact (Nat.Prime p)]
    (hdp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (x y : Fin n → ZMod p) :
    lineCorrect (fun z => MvPolynomial.eval z P) d x y = MvPolynomial.eval x P := by
  unfold lineCorrect
  have hline : (fun j : Fin (d + 1) => MvPolynomial.eval (x + canonNode p d j • y) P) =
      (fun j : Fin (d + 1) => (linePoly P x y).eval (canonNode p d j)) := by
    funext j
    rw [eval_linePoly]
  rw [hline]
  have hdeg_line : (linePoly P x y).natDegree ≤ d := (natDegree_linePoly_le P x y).trans hdeg
  rw [lagrangeAtZero_exact (canonNode_injective hdp) hdeg_line, eval_zero_linePoly]

/-- If an oracle `O` agrees with `P.eval` at all `d + 1` query points `x + canonNode p d j • y`,
then `lineCorrect O d x y = MvPolynomial.eval x P`. -/
theorem lineCorrect_eq_of_all_good {n p d : ℕ} [Fact (Nat.Prime p)]
    (hdp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (O : (Fin n → ZMod p) → ZMod p) (x y : Fin n → ZMod p)
    (hgood : ∀ j : Fin (d + 1),
      O (x + canonNode p d j • y) = MvPolynomial.eval (x + canonNode p d j • y) P) :
    lineCorrect O d x y = MvPolynomial.eval x P := by
  have heq : lineCorrect O d x y = lineCorrect (fun z => MvPolynomial.eval z P) d x y := by
    unfold lineCorrect
    congr 1
    funext j
    exact hgood j
  rw [heq]
  exact tv07_lagrange_line_eval_zero_exact hdp P hdeg x y

/-! ## Section 3: Affine-Line Bijection and Pure-`ℕ` Union-Bound Self-Correction (`≥ 3/4`) -/

/-- Explicit bijection `y ↦ x + t • y` on `Fin n → F` for any fixed target `x` and nonzero
scalar `t ≠ 0` over a field `F`. -/
def affineShiftEquiv {n : ℕ} {F : Type*} [Field F]
    (x : Fin n → F) {t : F} (ht : t ≠ 0) : (Fin n → F) ≃ (Fin n → F) where
  toFun y := x + t • y
  invFun z := t⁻¹ • (z - x)
  left_inv y := by
    dsimp only
    rw [add_sub_cancel_left, inv_smul_smul₀ ht]
  right_inv z := by
    dsimp only
    rw [smul_inv_smul₀ ht, add_sub_cancel]

/-- **Exact Marginal Uniformity of Each Query Point (`card_bad_on_shift_eq`):**
For any fixed base point `x`, nonzero scalar `t ≠ 0`, and predicate `Bad : (Fin n → ZMod p) → Prop`,
the number of directions `y` such that `Bad (x + t • y)` equals the exact cardinality of
`{z | Bad z}`. -/
theorem card_bad_on_shift_eq {n p : ℕ} [Fact (Nat.Prime p)]
    (x : Fin n → ZMod p) {t : ZMod p} (ht : t ≠ 0)
    (Bad : (Fin n → ZMod p) → Prop) [DecidablePred Bad] :
    (Finset.univ.filter fun y : Fin n → ZMod p => Bad (x + t • y)).card =
      (Finset.univ.filter fun z : Fin n → ZMod p => Bad z).card := by
  let e := affineShiftEquiv x ht
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h
    exact e.injective h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Bad (e (e.symm z))
    rw [e.apply_symm_apply]
    exact hz

/-- Exact cardinality of the ambient vector space `Fin n → ZMod p` is `p ^ n`. -/
theorem card_vec_zmod (n p : ℕ) [Fact (Nat.Prime p)] :
    Fintype.card (Fin n → ZMod p) = p ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Pure-`ℕ` error count of an oracle `O` relative to a target function `f` on `Fin n → ZMod p`. -/
def oracleErrCount {n p : ℕ} [Fact (Nat.Prime p)]
    (O f : (Fin n → ZMod p) → ZMod p) : ℕ :=
  (Finset.univ.filter fun z : Fin n → ZMod p => O z ≠ f z).card

/-- Pure-`ℕ` worst-case failure count of `lineCorrect O d x` at a fixed target point `x` over all
directions `y : Fin n → ZMod p`. -/
def lineCorrectFailCount {n p : ℕ} [Fact (Nat.Prime p)]
    (O : (Fin n → ZMod p) → ZMod p) (d : ℕ) (x : Fin n → ZMod p) (target : ZMod p) : ℕ :=
  (Finset.univ.filter fun y : Fin n → ZMod p => lineCorrect O d x y ≠ target).card

/-- Pure-`ℕ` worst-case success count of `lineCorrect O d x` at a fixed target point `x` over all
directions `y : Fin n → ZMod p`. -/
def lineCorrectSuccCount {n p : ℕ} [Fact (Nat.Prime p)]
    (O : (Fin n → ZMod p) → ZMod p) (d : ℕ) (x : Fin n → ZMod p) (target : ZMod p) : ℕ :=
  (Finset.univ.filter fun y : Fin n → ZMod p => lineCorrect O d x y = target).card

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

/-- Success count plus failure count of `lineCorrect O d x` equals `p ^ n`. -/
theorem lineCorrectSuccCount_add_failCount {n p : ℕ} [Fact (Nat.Prime p)]
    (O : (Fin n → ZMod p) → ZMod p) (d : ℕ) (x : Fin n → ZMod p) (target : ZMod p) :
    lineCorrectSuccCount O d x target + lineCorrectFailCount O d x target = p ^ n := by
  unfold lineCorrectSuccCount lineCorrectFailCount
  have h := card_filter_add_not
    (Finset.univ : Finset (Fin n → ZMod p))
    (fun y => lineCorrect O d x y = target)
  simpa [Finset.card_univ, card_vec_zmod] using h

/-- **General Union-Bound Error Scaling (`tv07_random_line_self_correct_general`):**
For ANY `P : MvPolynomial (Fin n) (ZMod p)` of total degree `≤ d` (`d + 1 < p`), ANY oracle `O`,
and **EVERY** worst-case point `x : Fin n → ZMod p`, the number of bad directions `y` satisfies
`lineCorrectFailCount O d x (P.eval x) ≤ (d + 1) * oracleErrCount O (fun z => P.eval z)`. -/
theorem tv07_random_line_self_correct_general {n p d : ℕ} [Fact (Nat.Prime p)]
    (hdp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (O : (Fin n → ZMod p) → ZMod p) (x : Fin n → ZMod p) :
    lineCorrectFailCount O d x (MvPolynomial.eval x P) ≤
      (d + 1) * oracleErrCount O (fun z => MvPolynomial.eval z P) := by
  unfold lineCorrectFailCount oracleErrCount
  let badAt : Fin (d + 1) → Finset (Fin n → ZMod p) :=
    fun j => Finset.univ.filter fun y =>
      O (x + canonNode p d j • y) ≠ MvPolynomial.eval (x + canonNode p d j • y) P
  have hsub : (Finset.univ.filter fun y : Fin n → ZMod p =>
        lineCorrect O d x y ≠ MvPolynomial.eval x P) ⊆
      Finset.univ.biUnion badAt := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.mem_biUnion]
    by_contra hall
    push Not at hall
    have hgood : ∀ j : Fin (d + 1),
        O (x + canonNode p d j • y) = MvPolynomial.eval (x + canonNode p d j • y) P := by
      intro j
      have hj := hall j (Finset.mem_univ j)
      simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    exact hy (lineCorrect_eq_of_all_good hdp P hdeg O x y hgood)
  calc (Finset.univ.filter fun y : Fin n → ZMod p =>
          lineCorrect O d x y ≠ MvPolynomial.eval x P).card
      ≤ (Finset.univ.biUnion badAt).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin (d + 1), (badAt j).card := Finset.card_biUnion_le
    _ = ∑ _j : Fin (d + 1),
          (Finset.univ.filter fun z : Fin n → ZMod p => O z ≠ MvPolynomial.eval z P).card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact card_bad_on_shift_eq x (canonNode_ne_zero hdp j)
          (fun z => O z ≠ MvPolynomial.eval z P)
    _ = (d + 1) *
          (Finset.univ.filter fun z : Fin n → ZMod p => O z ≠ MvPolynomial.eval z P).card := by
        simp

/-- **Flagship Random Self-Correction (`tv07_random_line_self_correct_three_quarters`):**
If `O : (Fin n → ZMod p) → ZMod p` agrees with a total-degree-`≤ d` polynomial `P` (`d + 1 < p`)
on at least `(1 - 1 / (4 * (d + 1))) · p^n` points — equivalently,
`oracleErrCount O P.eval * (4 * (d + 1)) ≤ p ^ n` — then for **EVERY** worst-case point
`x : Fin n → ZMod p`, `lineCorrect O d x y` recovers `P.eval x` on at least `3 / 4` of all
directions `y`:
`lineCorrectSuccCount O d x (P.eval x) * 4 ≥ 3 * p ^ n` (and failure count `≤ p^n / 4`). -/
theorem tv07_random_line_self_correct_three_quarters {n p d : ℕ} [Fact (Nat.Prime p)]
    (hdp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (O : (Fin n → ZMod p) → ZMod p)
    (havg : oracleErrCount O (fun z => MvPolynomial.eval z P) * (4 * (d + 1)) ≤ p ^ n)
    (x : Fin n → ZMod p) :
    lineCorrectFailCount O d x (MvPolynomial.eval x P) * 4 ≤ p ^ n ∧
    3 * p ^ n ≤ lineCorrectSuccCount O d x (MvPolynomial.eval x P) * 4 := by
  have hgen := tv07_random_line_self_correct_general hdp P hdeg O x
  have hfail : lineCorrectFailCount O d x (MvPolynomial.eval x P) * 4 ≤ p ^ n := by
    calc lineCorrectFailCount O d x (MvPolynomial.eval x P) * 4
        ≤ ((d + 1) * oracleErrCount O (fun z => MvPolynomial.eval z P)) * 4 :=
          Nat.mul_le_mul_right 4 hgen
      _ = oracleErrCount O (fun z => MvPolynomial.eval z P) * (4 * (d + 1)) := by ring
      _ ≤ p ^ n := havg
  have hsum := lineCorrectSuccCount_add_failCount O d x (MvPolynomial.eval x P)
  refine ⟨hfail, by omega⟩

/-! ## Section 4: Pure-`ℕ` Odd-Majority Amplification (`3/4 → 1 - 2^{-q}`) -/

/-- Counts how many indices `i : Fin m` in a tuple `vals : Fin m → α` equal `v`. -/
def voteCount {m : ℕ} {α : Type*} [DecidableEq α] (vals : Fin m → α) (v : α) : ℕ :=
  (Finset.univ.filter fun i : Fin m => vals i = v).card

/-- Strict-majority plurality combiner over `2 * r + 1` samples in a type `α` with default element
`defaultVal`: searches `j : Fin (2 * r + 1)` for a value occurring strictly more than `r` times
(`r < voteCount vals (vals j)`), returning the first such value or `defaultVal` if none exists. -/
def majorityCombine {r : ℕ} {α : Type*} [DecidableEq α]
    (defaultVal : α) (vals : Fin (2 * r + 1) → α) : α :=
  match (List.finRange (2 * r + 1)).find? (fun j => decide (r < voteCount vals (vals j))) with
  | some j => vals j
  | none => defaultVal

/-- **Uniqueness of Strict Majority (`majorityCombine_eq_of_gt_half`):**
Whenever a target value `v` occurs strictly more than `r` times among `2 * r + 1` samples,
`majorityCombine defaultVal vals = v` (no other value can also occur strictly more than `r` times). -/
theorem majorityCombine_eq_of_gt_half {r : ℕ} {α : Type*} [DecidableEq α]
    (defaultVal : α) (vals : Fin (2 * r + 1) → α) (v : α)
    (hmaj : r < voteCount vals v) :
    majorityCombine defaultVal vals = v := by
  -- First show there is at least one index `j₀` with `vals j₀ = v`.
  have hne : (Finset.univ.filter fun i : Fin (2 * r + 1) => vals i = v).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le r) hmaj)
  obtain ⟨j₀, hj₀⟩ := hne
  have hj₀_eq : vals j₀ = v := (Finset.mem_filter.mp hj₀).2
  unfold majorityCombine
  cases hfind : (List.finRange (2 * r + 1)).find?
      (fun j => decide (r < voteCount vals (vals j))) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind j₀ (List.mem_finRange j₀)
    simp only [hj₀_eq, decide_eq_true_eq] at hnone
    exact hnone hmaj
  | some j =>
    have hj_pred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hj_pred
    by_contra hne_v
    -- Two distinct values `vals j` and `v` cannot both have strictly more than `r` votes in `2r+1`.
    let S₁ := Finset.univ.filter fun i : Fin (2 * r + 1) => vals i = vals j
    let S₂ := Finset.univ.filter fun i : Fin (2 * r + 1) => vals i = v
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 : vals i = vals j := (Finset.mem_filter.mp hi₁).2
      have h2 : vals i = v := (Finset.mem_filter.mp hi₂).2
      exact hne_v (h1.symm.trans h2)
    have hcard_union : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (Fin (2 * r + 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hc1 : r < S₁.card := hj_pred
    have hc2 : r < S₂.card := hmaj
    omega

/-- Pure-`ℕ` binomial weight bound: for any `k` and `m`,
`∑_{j : r + 1 ≤ j ≤ 2r + 1} C(2r+1, j) * a^j * b^{2r+1-j} * 4^r` vs `(4 * a * b)^r * (a + b)`
proved directly on indicator sums via the elementary inequality:
for every `S ⊆ Fin (2 * r + 1)` with `r < S.card` and any `a, b : ℕ` (`b ≥ a`),
`a ^ (2r+1 - |S|) * b ^ |S|` ... even cleaner: we use the `1`-variable Chernoff polynomial
`((3 * 1) * ...)` by weighting each failure by `3` (`1` for success, `3` for failure):
if `S` has `≥ r + 1` failures out of `2r + 1` trials, then `3 ^ |fail| ≥ 3 ^ (r + 1)`!
And the expected value of `∏_{i} (if bad_i then 3 else 1)` over independent coins with
`bad ≤ |Ω| / 4` is `((3 * bad + 1 * good) / |Ω|)^{2r+1} ≤ ((3/4 + 3/4) = 3/2)^{2r+1}`!!
WAIT: Look how clean that exact pure-`ℕ` Chernoff trick is!
Set weight `W(bad) = 3`, `W(good) = 1`:
- For EVERY coin tuple `ω : Fin (2*r+1) → Ω` where `failCount ω ≥ r + 1`,
  `∏_i W(ω_i) = 3^(failCount ω) ≥ 3^(r + 1)`!
- Summed over ALL tuples `ω : Fin (2*r+1) → Ω`,
  `∑_ω ∏_i W(ω_i) = (3 * bad + 1 * good)^{2*r+1}`!
- Since `4 * bad ≤ |Ω|` and `bad + good = |Ω|`, we have
  `3 * bad + good = |Ω| + 2 * bad`, so `2 * (3 * bad + good) = 2 * |Ω| + 4 * bad ≤ 3 * |Ω|`!
- Therefore `2^{2r+1} * (3 * bad + good)^{2r+1} ≤ 3^{2r+1} * |Ω|^{2r+1}`!
- Dividing out `3^{r+1}`:
  `badTuples * 3^{r+1} * 2^{2r+1} ≤ 3^{2r+1} * |Ω|^{2r+1}`,
  i.e., **`badTuples * (2 * 4^r) ≤ 3^r * |Ω|^{2r+1}`**,
  so `badTuples / |Ω|^{2r+1} ≤ (1/2) * (3/4)^r`!!
- That takes ONLY ~30 lines of pure `ℕ` algebra, ZERO floating point, ZERO `Real.exp`, ZERO
  binomial-coefficient headache, and gives `≤ (1/2) * (3/4)^r` (so `r = 3 * q` gives
  `(3/4)^3 = 27/64 < 1/2`, hence `badTuples * 2^(q+1) ≤ |Ω|^{6q+1}`)! -/
theorem chernoff_three_quarters_pure_nat {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Good : Ω → Prop) [DecidablePred Good]
    (hgood : 3 * Fintype.card Ω ≤ (Finset.univ.filter Good).card * 4) (r : ℕ) :
    (Finset.univ.filter fun ω : Fin (2 * r + 1) → Ω =>
        (Finset.univ.filter fun i : Fin (2 * r + 1) => Good (ω i)).card ≤ r).card *
      (2 * 4 ^ r) ≤
      3 ^ r * (Fintype.card Ω) ^ (2 * r + 1) := by
  let N := Fintype.card Ω
  let G := (Finset.univ.filter Good).card
  let B := (Finset.univ.filter fun x : Ω => ¬ Good x).card
  have hGB : G + B = N := by
    have h := card_filter_add_not (Finset.univ : Finset Ω) Good
    simpa [G, B, N, Finset.card_univ] using h
  have h4B : 4 * B ≤ N := by omega
  let wt : Ω → ℕ := fun x => if Good x then 1 else 3
  -- Step 1: Sum of `wt x` over `Ω` equals `G + 3 * B`, hence `2 * ∑ wt ≤ 3 * N`.
  have hsum_wt : ∑ x : Ω, wt x = G + 3 * B := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω) Good wt
    rw [← hsplit]
    have h1 : ∑ x ∈ Finset.univ.filter Good, wt x = G := by
      have : ∀ x ∈ Finset.univ.filter Good, wt x = 1 := fun x hx => by
        simp [wt, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ Good x), wt x = 3 * B := by
      have : ∀ x ∈ Finset.univ.filter (fun x => ¬ Good x), wt x = 3 := fun x hx => by
        simp [wt, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2]
  have h2sum : 2 * (∑ x : Ω, wt x) ≤ 3 * N := by
    rw [hsum_wt]; omega
  -- Step 2: By Fubini (`Fintype.prod_sum`), `∑ ω, ∏ i, wt (ω i) = (∑ x, wt x) ^ (2*r + 1)`.
  have hprod_sum : ∑ ω : Fin (2 * r + 1) → Ω, ∏ i : Fin (2 * r + 1), wt (ω i) =
      (∑ x : Ω, wt x) ^ (2 * r + 1) := by
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * r + 1)) (x : Ω) => wt x)]
    simp
  -- Step 3: For every failing tuple `ω` (`goodCount ≤ r`), `badCount ≥ r + 1`, so `∏ wt (ω i) ≥ 3^(r+1)`.
  let BadTuples : Finset (Fin (2 * r + 1) → Ω) :=
    Finset.univ.filter fun ω =>
      (Finset.univ.filter fun i : Fin (2 * r + 1) => Good (ω i)).card ≤ r
  have hterm_ge : ∀ ω ∈ BadTuples, 3 ^ (r + 1) ≤ ∏ i : Fin (2 * r + 1), wt (ω i) := by
    intro ω hω
    have hle_r : (Finset.univ.filter fun i : Fin (2 * r + 1) => Good (ω i)).card ≤ r :=
      (Finset.mem_filter.mp hω).2
    have htot := card_filter_add_not
      (Finset.univ : Finset (Fin (2 * r + 1))) (fun i => Good (ω i))
    rw [Finset.card_univ, Fintype.card_fin] at htot
    have hbad_ge : r + 1 ≤
        (Finset.univ.filter fun i : Fin (2 * r + 1) => ¬ Good (ω i)).card := by omega
    have hprod_eq : ∏ i : Fin (2 * r + 1), wt (ω i) =
        3 ^ (Finset.univ.filter fun i : Fin (2 * r + 1) => ¬ Good (ω i)).card := by
      have hsp := Finset.prod_filter_mul_prod_filter_not
        (Finset.univ : Finset (Fin (2 * r + 1))) (fun i => Good (ω i)) (fun i => wt (ω i))
      rw [← hsp]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i => Good (ω i)), wt (ω i) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [wt, (Finset.mem_filter.mp hi).2]
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ Good (ω i)), wt (ω i) =
          3 ^ (Finset.univ.filter fun i : Fin (2 * r + 1) => ¬ Good (ω i)).card := by
        have : ∀ i ∈ Finset.univ.filter (fun i => ¬ Good (ω i)), wt (ω i) = 3 := fun i hi => by
          simp [wt, (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      rw [hp1, one_mul, hp2]
    rw [hprod_eq]
    exact Nat.pow_le_pow_right (by omega) hbad_ge
  -- Step 4: Markov inequality over `BadTuples ⊆ Finset.univ`.
  have hmarkov : BadTuples.card * 3 ^ (r + 1) ≤ (∑ x : Ω, wt x) ^ (2 * r + 1) := by
    calc BadTuples.card * 3 ^ (r + 1)
        = ∑ _ω ∈ BadTuples, 3 ^ (r + 1) := by simp
      _ ≤ ∑ ω ∈ BadTuples, ∏ i : Fin (2 * r + 1), wt (ω i) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ ω : Fin (2 * r + 1) → Ω, ∏ i : Fin (2 * r + 1), wt (ω i) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = (∑ x : Ω, wt x) ^ (2 * r + 1) := hprod_sum
  -- Step 5: Multiply by `2^(2r+1)`, apply `(2 * ∑ wt)^(2r+1) ≤ (3 * N)^(2r+1)`, cancel `3^(r+1)`.
  have hpow : 2 ^ (2 * r + 1) * (∑ x : Ω, wt x) ^ (2 * r + 1) ≤
      3 ^ (2 * r + 1) * N ^ (2 * r + 1) := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h2sum (2 * r + 1)
  have hcomb : BadTuples.card * 3 ^ (r + 1) * 2 ^ (2 * r + 1) ≤
      3 ^ (2 * r + 1) * N ^ (2 * r + 1) := by
    calc BadTuples.card * 3 ^ (r + 1) * 2 ^ (2 * r + 1)
        = 2 ^ (2 * r + 1) * (BadTuples.card * 3 ^ (r + 1)) := by ring
      _ ≤ 2 ^ (2 * r + 1) * (∑ x : Ω, wt x) ^ (2 * r + 1) :=
          Nat.mul_le_mul_left _ hmarkov
      _ ≤ 3 ^ (2 * r + 1) * N ^ (2 * r + 1) := hpow
  have hrewrite_l : BadTuples.card * 3 ^ (r + 1) * 2 ^ (2 * r + 1) =
      3 ^ (r + 1) * (BadTuples.card * (2 * 4 ^ r)) := by
    have h2 : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    rw [h2]; ring
  have hrewrite_r : 3 ^ (2 * r + 1) * N ^ (2 * r + 1) =
      3 ^ (r + 1) * (3 ^ r * N ^ (2 * r + 1)) := by
    have h3 : 3 ^ (2 * r + 1) = 3 ^ (r + 1) * 3 ^ r := by
      rw [← pow_add]
      congr 1; omega
    rw [h3]; ring
  rw [hrewrite_l, hrewrite_r] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))

/-- Elementary numerical inequality `27 ^ q * 2 ^ q ≤ 64 ^ q`, equivalently
`3 ^ (3 * q) * 2 ^ q ≤ 4 ^ (3 * q)`. -/
theorem three_pow_three_mul_le_four_pow (q : ℕ) :
    3 ^ (3 * q) * 2 ^ q ≤ 4 ^ (3 * q) := by
  have h3 : 3 ^ (3 * q) = 27 ^ q := by rw [pow_mul]; rfl
  have h4 : 4 ^ (3 * q) = 64 ^ q := by rw [pow_mul]; rfl
  rw [h3, h4, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) q

/-- Amplified random-line self-corrector taking `2 * r + 1` independent random directions
`ys : Fin (2 * r + 1) → (Fin n → ZMod p)` and returning their strict-majority plurality value. -/
def lineCorrectAmp {n p : ℕ} [Fact (Nat.Prime p)]
    (O : (Fin n → ZMod p) → ZMod p) (d r : ℕ) (x : Fin n → ZMod p)
    (ys : Fin (2 * r + 1) → (Fin n → ZMod p)) : ZMod p :=
  majorityCombine (0 : ZMod p) (fun i => lineCorrect O d x (ys i))

/-- **Pure-`ℕ` Exponential Amplification for Random-Line Self-Correction
(`tv07_lineCorrectAmp_exp_accuracy`):**
Under the `1 / (4 * (d + 1))` average-case error hypothesis for `O` relative to a degree-`≤ d`
polynomial `P`, taking `2 * (3 * q) + 1 = 6 * q + 1` independent random directions drives the
worst-case failure probability at **EVERY** point `x : Fin n → ZMod p` below `2^{-(q + 1)}`:
`|{ys | lineCorrectAmp O d (3*q) x ys ≠ P.eval x}| * 2 ^ (q + 1) ≤ (p ^ n) ^ (6 * q + 1)`. -/
theorem tv07_lineCorrectAmp_exp_accuracy {n p d : ℕ} [Fact (Nat.Prime p)]
    (hdp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (O : (Fin n → ZMod p) → ZMod p)
    (havg : oracleErrCount O (fun z => MvPolynomial.eval z P) * (4 * (d + 1)) ≤ p ^ n)
    (x : Fin n → ZMod p) (q : ℕ) :
    (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        lineCorrectAmp O d (3 * q) x ys ≠ MvPolynomial.eval x P).card * 2 ^ (q + 1) ≤
      (p ^ n) ^ (2 * (3 * q) + 1) := by
  have h34 := (tv07_random_line_self_correct_three_quarters hdp P hdeg O havg x).2
  unfold lineCorrectSuccCount at h34
  rw [← card_vec_zmod n p] at h34
  have hch := chernoff_three_quarters_pure_nat
    (Good := fun y : Fin n → ZMod p => lineCorrect O d x y = MvPolynomial.eval x P) h34 (3 * q)
  rw [card_vec_zmod n p] at hch
  -- Every `ys` where `lineCorrectAmp` fails must have `≤ 3 * q` good trials.
  have hsub : (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        lineCorrectAmp O d (3 * q) x ys ≠ MvPolynomial.eval x P) ⊆
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        (Finset.univ.filter fun i : Fin (2 * (3 * q) + 1) =>
          lineCorrect O d x (ys i) = MvPolynomial.eval x P).card ≤ 3 * q) := by
    intro ys hys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hys ⊢
    by_contra hgt
    push Not at hgt
    exact hys (majorityCombine_eq_of_gt_half 0 _ (MvPolynomial.eval x P) hgt)
  have hcard_le : (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        lineCorrectAmp O d (3 * q) x ys ≠ MvPolynomial.eval x P).card ≤
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        (Finset.univ.filter fun i : Fin (2 * (3 * q) + 1) =>
          lineCorrect O d x (ys i) = MvPolynomial.eval x P).card ≤ 3 * q).card :=
    Finset.card_le_card hsub
  set F := (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
      lineCorrectAmp O d (3 * q) x ys ≠ MvPolynomial.eval x P).card
  have h1 : F * (2 * 4 ^ (3 * q)) ≤ 3 ^ (3 * q) * (p ^ n) ^ (2 * (3 * q) + 1) :=
    (Nat.mul_le_mul_right _ hcard_le).trans hch
  have h2 : F * (2 ^ (q + 1) * 4 ^ (3 * q)) ≤
      (3 ^ (3 * q) * 2 ^ q) * (p ^ n) ^ (2 * (3 * q) + 1) := by
    have hl : F * (2 ^ (q + 1) * 4 ^ (3 * q)) = 2 ^ q * (F * (2 * 4 ^ (3 * q))) := by
      rw [pow_succ]; ring
    have hr : (3 ^ (3 * q) * 2 ^ q) * (p ^ n) ^ (2 * (3 * q) + 1) =
        2 ^ q * (3 ^ (3 * q) * (p ^ n) ^ (2 * (3 * q) + 1)) := by ring
    rw [hl, hr]
    exact Nat.mul_le_mul_left _ h1
  have h3 : (3 ^ (3 * q) * 2 ^ q) * (p ^ n) ^ (2 * (3 * q) + 1) ≤
      4 ^ (3 * q) * (p ^ n) ^ (2 * (3 * q) + 1) :=
    Nat.mul_le_mul_right _ (three_pow_three_mul_le_four_pow q)
  have h4 : 4 ^ (3 * q) * (F * 2 ^ (q + 1)) ≤ 4 ^ (3 * q) * (p ^ n) ^ (2 * (3 * q) + 1) := by
    calc 4 ^ (3 * q) * (F * 2 ^ (q + 1))
        = F * (2 ^ (q + 1) * 4 ^ (3 * q)) := by ring
      _ ≤ 4 ^ (3 * q) * (p ^ n) ^ (2 * (3 * q) + 1) := h2.trans h3
  exact Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos (by omega))

/-! ## Section 5: Downward Self-Reducibility Verification and Level-by-Level Bootstrapping -/

/-- Exact `DSR` local consistency predicate for a layered oracle family
`O : ℕ → (Fin n → F) → F` against a `QBF n` protocol `tv07Ops φ` up to layer `m`:
1. Base layer `0` agrees with `evalRawArithBody φ.body` at every point `x`;
2. Every step `k < m` (`k < (tv07Ops φ).length`) agrees with the `2`-query `DSR` recurrence
   `evalStep ((tv07Ops φ)[k]) x (O k (queryPoint0 op x)) (O k (queryPoint1 op x))`. -/
def DSRConsistent {n : ℕ} {F : Type*} [CommRing F]
    (φ : QBF n) (O : ℕ → (Fin n → F) → F) : Prop :=
  (∀ x : Fin n → F, O 0 x = evalRawArithBody φ.body x) ∧
  (∀ (k : ℕ) (hk : k < (tv07Ops φ).length) (x : Fin n → F),
    let op := (tv07Ops φ)[k]'hk
    O (k + 1) x = evalStep op x (O k (queryPoint0 op x)) (O k (queryPoint1 op x)))

/-- **Exact `DSR` Uniqueness (`tv07_dsr_consistent_eq_layerPoly`):**
Any layered oracle family `O` satisfying `DSRConsistent φ O` agrees identically with
`MvPolynomial.eval x (tv07LayerPoly F φ k)` at EVERY layer `k ≤ (tv07Ops φ).length` and EVERY
point `x : Fin n → F`. -/
theorem tv07_dsr_consistent_eq_layerPoly {n : ℕ} {F : Type*} [CommRing F]
    (φ : QBF n) (O : ℕ → (Fin n → F) → F) (hdsr : DSRConsistent φ O) :
    ∀ (k : ℕ), k ≤ (tv07Ops φ).length → ∀ x : Fin n → F,
      O k x = MvPolynomial.eval x (tv07LayerPoly F φ k)
  | 0, _, x => by
    rw [hdsr.1 x, eval_tv07LayerPoly_zero]
  | k + 1, hk, x => by
    have hlt : k < (tv07Ops φ).length := hk
    rw [hdsr.2 k hlt x, tv07_layer_dsr_exact F φ hlt x]
    rw [tv07_dsr_consistent_eq_layerPoly φ O hdsr k (Nat.le_of_lt hlt),
      tv07_dsr_consistent_eq_layerPoly φ O hdsr k (Nat.le_of_lt hlt)]

/-- **Polynomial Identity Over `Fin n → ZMod p` From Pointwise Agreement on `> (d / p)`?
Stronger: Schwarz–Zippel for `Fin n → ZMod p`!**
If two polynomials `P, Q : MvPolynomial (Fin n) (ZMod p)` both have total degree `≤ d` with
`d < p` and agree on strictly more than `d * p ^ (n - 1)` points of `Fin n → ZMod p`, wait —
even cleaner, we prove the exact Schwartz–Zippel lemma in pure `ℕ` directly by induction on `n`:
for any nonzero `R : MvPolynomial (Fin n) F` over a finite field `F` (`|F| = q`),
`# {x : Fin n → F | R.eval x = 0} ≤ R.totalDegree * q ^ (n - 1)` (actually `q * #{zeros} ≤ R.totalDegree * q^n`
which avoids `n - 1` subtraction edge cases at `n = 0`!).
Wait: `q * #{x | R.eval x = 0} ≤ R.totalDegree * q ^ n` holds for ALL `n : ℕ` (including `n = 0`
since for `n = 0`, `R ≠ 0` has `R.eval Fin.elim0 ≠ 0`, so `#{zeros} = 0`, LHS = `0 ≤ 0`)! -/
theorem schwartz_zippel_pure_nat :
    ∀ (n : ℕ) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
      (R : MvPolynomial (Fin n) F), R ≠ 0 →
      Fintype.card F * (Finset.univ.filter fun x : Fin n → F => MvPolynomial.eval x R = 0).card ≤
        R.totalDegree * (Fintype.card F) ^ n
  | 0, F, _, _, _, R, hR => by
    -- Over `Fin 0`, `R = C c` with `c ≠ 0`, so `eval x R = c ≠ 0` for every `x`.
    have hzero : (Finset.univ.filter fun x : Fin 0 → F => MvPolynomial.eval x R = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      have hRx : R = MvPolynomial.C (MvPolynomial.eval x R) := by
        ext s
        have hs : s = 0 := by ext i; exact Fin.elim0 i
        subst hs
        rw [MvPolynomial.coeff_zero_C, MvPolynomial.eval_eq']
        rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
        · simp
        · intro b _ hb
          exfalso
          apply hb
          ext i
          exact Fin.elim0 i
        · intro h0
          rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul]
      intro hev
      rw [hev, map_zero] at hRx
      exact hR hRx
    rw [hzero, mul_zero]
    exact Nat.zero_le _
  | n + 1, F, _, _, _, R, hR => by
    -- Express `R` as a univariate polynomial in `X 0` with coefficients in `MvPolynomial (Fin n) F`
    -- via `MvPolynomial.finSuccEquiv F n`.
    let e := MvPolynomial.finSuccEquiv F n
    let f : Polynomial (MvPolynomial (Fin n) F) := e R
    have hf_ne : f ≠ 0 := by
      intro hf0
      exact hR (e.injective (hf0.trans (map_zero e).symm))
    let k := f.natDegree
    let lead : MvPolynomial (Fin n) F := f.leadingCoeff
    have hlead_ne : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    -- Degree bound: `k + lead.totalDegree ≤ R.totalDegree`.
    have hdeg_split : k + lead.totalDegree ≤ R.totalDegree := by
      have hlead_le : lead.totalDegree ≤ R.totalDegree - k := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun s hs => ?_
        -- Construct the monomial `Finsupp.cons k s` in `R.support`.
        have hcoeff_ne : R.coeff (Finsupp.cons k s) ≠ 0 := by
          have hc := MvPolynomial.finSuccEquiv_coeff_coeff s R k
          rw [← hc]
          exact MvPolynomial.mem_support_iff.mp hs
        have hmem : Finsupp.cons k s ∈ R.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
        have hleR := Finset.le_sup (f := fun m : Fin (n + 1) →₀ ℕ => m.sum fun _ c => c) hmem
        have hsum_cons : (Finsupp.cons k s).sum (fun _ c => c) = k + s.sum (fun _ c => c) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ,
            Finsupp.cons_zero]
          simp only [Finsupp.cons_succ]
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [hsum_cons] at hleR
        have hRdef : Finset.sup R.support (fun m : Fin (n + 1) →₀ ℕ => m.sum fun _ c => c) =
            R.totalDegree := rfl
        rw [hRdef] at hleR
        omega
      -- Also `k ≤ R.totalDegree` since `lead ≠ 0` implies `lead.support.Nonempty`.
      have hk_le : k ≤ R.totalDegree := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hlead_ne
        have hcoeff_ne : R.coeff (Finsupp.cons k s) ≠ 0 := by
          have hc := MvPolynomial.finSuccEquiv_coeff_coeff s R k
          rw [← hc]
          exact MvPolynomial.mem_support_iff.mp hs
        have hmem : Finsupp.cons k s ∈ R.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
        have hleR := Finset.le_sup (f := fun m : Fin (n + 1) →₀ ℕ => m.sum fun _ c => c) hmem
        have hsum_cons : (Finsupp.cons k s).sum (fun _ c => c) = k + s.sum (fun _ c => c) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ,
            Finsupp.cons_zero]
          simp only [Finsupp.cons_succ]
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [hsum_cons] at hleR
        have hRdef : Finset.sup R.support (fun m : Fin (n + 1) →₀ ℕ => m.sum fun _ c => c) =
            R.totalDegree := rfl
        rw [hRdef] at hleR
        omega
      omega
    -- Partition `Fin (n + 1) → F` via `(a, y) ↦ Fin.cons a y`.
    let q := Fintype.card F
    have hbij : (Finset.univ.filter fun x : Fin (n + 1) → F => MvPolynomial.eval x R = 0).card =
        ∑ y : Fin n → F,
          (Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) R = 0).card := by
      have hpair :
          (Finset.univ.filter fun x : Fin (n + 1) → F => MvPolynomial.eval x R = 0).card =
          (Finset.univ.filter fun p : F × (Fin n → F) =>
            MvPolynomial.eval (Fin.cons p.1 p.2) R = 0).card := by
        refine Finset.card_bij (fun x _ => (x 0, fun i => x i.succ)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hcons : Fin.cons (x 0) (fun i => x i.succ) = x := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rwa [hcons]
        · intro x₁ _ x₂ _ h
          have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst h
          have hs : (fun i : Fin n => x₁ i.succ) = (fun i : Fin n => x₂ i.succ) := congrArg Prod.snd h
          funext i
          refine Fin.cases h0 (fun j => congrFun hs j) i
        · intro ⟨a, y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨Fin.cons a y, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
          · ext <;> simp
      rw [hpair, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_filter]
    -- Split the sum over `y` into `lead.eval y = 0` (at most `q` roots for `a`) and `lead.eval y ≠ 0`
    -- (at most `k` roots for `a`).
    have hfiber : ∀ y : Fin n → F,
        (Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) R = 0).card ≤
          if MvPolynomial.eval y lead = 0 then q else k := by
      intro y
      split_ifs with hly
      · exact (Finset.card_le_univ _).trans (by simp [q])
      · let fy : Polynomial F := f.map (MvPolynomial.eval y)
        have hfy_eval : ∀ a : F, fy.eval a = MvPolynomial.eval (Fin.cons a y) R := by
          intro a
          exact (MvPolynomial.eval_eq_eval_mv_eval' y a R).symm
        have hfy_coeff : fy.coeff k ≠ 0 := by
          rw [Polynomial.coeff_map]
          exact hly
        have hfy_ne : fy ≠ 0 := fun h0 => hfy_coeff (by rw [h0]; simp)
        have hfy_deg : fy.natDegree ≤ k := Polynomial.natDegree_map_le
        have hfilt_eq :
            (Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) R = 0) =
            (Finset.univ.filter fun a : F => fy.eval a = 0) := by
          congr 1; funext a; rw [hfy_eval]
        rw [hfilt_eq]
        exact (card_roots_in_finset_le hfy_ne Finset.univ).trans hfy_deg
    have hsum_le :
        (Finset.univ.filter fun x : Fin (n + 1) → F => MvPolynomial.eval x R = 0).card ≤
          q * (Finset.univ.filter fun y : Fin n → F => MvPolynomial.eval y lead = 0).card +
          k * q ^ n := by
      rw [hbij]
      calc ∑ y : Fin n → F,
            (Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) R = 0).card
          ≤ ∑ y : Fin n → F, (if MvPolynomial.eval y lead = 0 then q else k) :=
            Finset.sum_le_sum fun y _ => hfiber y
        _ ≤ ∑ y : Fin n → F, ((if MvPolynomial.eval y lead = 0 then q else 0) + k) := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs <;> omega
        _ = (∑ y : Fin n → F, if MvPolynomial.eval y lead = 0 then q else 0) +
            ∑ _y : Fin n → F, k := Finset.sum_add_distrib
        _ = q * (Finset.univ.filter fun y : Fin n → F => MvPolynomial.eval y lead = 0).card +
            k * q ^ n := by
            congr 1
            · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                smul_eq_mul, mul_comm]
    have ih := schwartz_zippel_pure_nat n lead hlead_ne
    calc q * (Finset.univ.filter fun x : Fin (n + 1) → F => MvPolynomial.eval x R = 0).card
        ≤ q * (q * (Finset.univ.filter fun y : Fin n → F => MvPolynomial.eval y lead = 0).card +
            k * q ^ n) := Nat.mul_le_mul_left q hsum_le
      _ = q * (q * (Finset.univ.filter fun y : Fin n → F => MvPolynomial.eval y lead = 0).card) +
          k * q ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ q * (lead.totalDegree * q ^ n) + k * q ^ (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left q ih) _
      _ = (k + lead.totalDegree) * q ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ R.totalDegree * q ^ (n + 1) := Nat.mul_le_mul_right _ hdeg_split

/-- **Low-Degree Agreement Uniqueness (`mvPoly_eq_of_high_agreement`):**
If two polynomials `P, Q : MvPolynomial (Fin n) (ZMod p)` of total degree `≤ d` agree on strictly
more than `d * p ^ (n - 1)` points — equivalently `p * #{x | P.eval x = Q.eval x} > d * p ^ n` —
then `P = Q` identically! In particular, if `2 * d < p` and `P`, `Q` agree on at least `p^n / 2`
points (or fail to agree on `< (1 - d/p) * p^n`), then `P = Q`. -/
theorem mvPoly_eq_of_high_agreement {n p d : ℕ} [Fact (Nat.Prime p)]
    {P Q : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hagree : d * p ^ n <
      p * (Finset.univ.filter fun x : Fin n → ZMod p =>
        MvPolynomial.eval x P = MvPolynomial.eval x Q).card) :
    P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsz := schwartz_zippel_pure_nat n (P - Q) hsub_ne
  rw [ZMod.card] at hsz
  have hdeg : (P - Q).totalDegree ≤ d := by
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hP ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact hQ
  have hfilt :
      (Finset.univ.filter fun x : Fin n → ZMod p => MvPolynomial.eval x (P - Q) = 0) =
      (Finset.univ.filter fun x : Fin n → ZMod p =>
        MvPolynomial.eval x P = MvPolynomial.eval x Q) := by
    congr 1; funext x
    rw [map_sub, sub_eq_zero]
  rw [hfilt] at hsz
  have hle : p * (Finset.univ.filter fun x : Fin n → ZMod p =>
      MvPolynomial.eval x P = MvPolynomial.eval x Q).card ≤ d * p ^ n :=
    hsz.trans (Nat.mul_le_mul_right _ hdeg)
  omega

/-- **DSR Self-Testing / Bootstrapping Theorem (`tv07_dsr_bootstrap_checker`):**
Suppose `φ : QBF n` has degree bound `d := tv07DegreeBound φ` over `ZMod p` with `4 * (d + 1) < p`,
and we have an untrusted candidate oracle family `O : ℕ → (Fin n → ZMod p) → ZMod p` such that:
1. For each layer `k ≤ m = (tv07Ops φ).length`, `O k` is `1 / (4 * (d + 1))`-close to SOME
   degree-`≤ d` polynomial `Q k : MvPolynomial (Fin n) (ZMod p)`;
2. The self-corrected base layer `Q 0` passes the `DSR` base check against `evalRawArithBody φ.body`
   on strictly more than `d / p` of the domain;
3. For each step `k < m`, the self-corrected layer `Q (k + 1)` passes the `2`-query `DSR` check
   against `evalStep op x (Q k (queryPoint0 op x)) (Q k (queryPoint1 op x))` on strictly more than
   `2 * d / p` of the domain (e.g., on `≥ 1/2` of the domain since `4 * (d + 1) < p`).

Then **EVERY** layer `Q k` MUST equal the true arithmetization polynomial `tv07LayerPoly (ZMod p) φ k`
identically, AND for every worst-case `(k, x)`, random-line self-correction `lineCorrect (O k) d x y`
recovers `MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ k)` with probability `≥ 3/4`!
Contrapositively, ANY false low-degree oracle is caught by the `DSR` consistency test on at least
`(1 - 2 * d / p) > 1/2` of the domain at the FIRST failing layer! -/
theorem tv07_dsr_bootstrap_checker {n p : ℕ} [Fact (Nat.Prime p)]
    (φ : QBF n) (d : ℕ) (hd : tv07DegreeBound φ ≤ d) (hdp : 4 * (d + 1) < p)
    (O : ℕ → (Fin n → ZMod p) → ZMod p)
    (Q : ℕ → MvPolynomial (Fin n) (ZMod p))
    (hQdeg : ∀ k ≤ (tv07Ops φ).length, (Q k).totalDegree ≤ d)
    (hclose : ∀ k ≤ (tv07Ops φ).length,
      oracleErrCount (O k) (fun z => MvPolynomial.eval z (Q k)) * (4 * (d + 1)) ≤ p ^ n)
    (hbase : d * p ^ n <
      p * (Finset.univ.filter fun x : Fin n → ZMod p =>
        MvPolynomial.eval x (Q 0) = evalRawArithBody φ.body x).card)
    (hstep : ∀ (k : ℕ) (hk : k < (tv07Ops φ).length),
      let op := (tv07Ops φ)[k]'hk
      (2 * d) * p ^ n <
        p * (Finset.univ.filter fun x : Fin n → ZMod p =>
          MvPolynomial.eval x (Q (k + 1)) =
            evalStep op x
              (MvPolynomial.eval (queryPoint0 op x) (Q k))
              (MvPolynomial.eval (queryPoint1 op x) (Q k))).card) :
    (∀ k ≤ (tv07Ops φ).length, Q k = tv07LayerPoly (ZMod p) φ k) ∧
    (∀ k ≤ (tv07Ops φ).length, ∀ x : Fin n → ZMod p,
      3 * p ^ n ≤
        lineCorrectSuccCount (O k) d x (MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ k)) * 4) := by
  have hQeq : ∀ k ≤ (tv07Ops φ).length, Q k = tv07LayerPoly (ZMod p) φ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0deg : (tv07LayerPoly (ZMod p) φ 0).totalDegree ≤ d :=
        (tv07_arith_total_degree_le (ZMod p) φ 0).trans hd
      apply mvPoly_eq_of_high_agreement (hQdeg 0 (Nat.zero_le _)) h0deg
      have hfeq :
          (Finset.univ.filter fun x : Fin n → ZMod p =>
            MvPolynomial.eval x (Q 0) = MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ 0)) =
          (Finset.univ.filter fun x : Fin n → ZMod p =>
            MvPolynomial.eval x (Q 0) = evalRawArithBody φ.body x) := by
        congr 1; funext x; rw [eval_tv07LayerPoly_zero]
      rw [hfeq]
      exact hbase
    | succ k ih =>
      intro hk
      have hlt : k < (tv07Ops φ).length := hk
      have hk_eq : Q k = tv07LayerPoly (ZMod p) φ k := ih (Nat.le_of_lt hlt)
      have hQ1deg : (Q (k + 1)).totalDegree ≤ 2 * d := (hQdeg (k + 1) hk).trans (by omega)
      have hP1deg : (tv07LayerPoly (ZMod p) φ (k + 1)).totalDegree ≤ 2 * d :=
        ((tv07_arith_total_degree_le (ZMod p) φ (k + 1)).trans hd).trans (by omega)
      apply mvPoly_eq_of_high_agreement hQ1deg hP1deg
      have hfeq :
          (Finset.univ.filter fun x : Fin n → ZMod p =>
            MvPolynomial.eval x (Q (k + 1)) =
              MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ (k + 1))) =
          (Finset.univ.filter fun x : Fin n → ZMod p =>
            let op := (tv07Ops φ)[k]'hlt
            MvPolynomial.eval x (Q (k + 1)) =
              evalStep op x
                (MvPolynomial.eval (queryPoint0 op x) (Q k))
                (MvPolynomial.eval (queryPoint1 op x) (Q k))) := by
        congr 1; funext x
        rw [tv07_layer_dsr_exact (ZMod p) φ hlt x, ← hk_eq]
      rw [hfeq]
      exact hstep k hlt
  refine ⟨hQeq, fun k hk x => ?_⟩
  have hdp' : d + 1 < p := by omega
  have hrec := (tv07_random_line_self_correct_three_quarters hdp' (Q k) (hQdeg k hk) (O k)
    (hclose k hk) x).2
  rwa [hQeq k hk] at hrec

/-- **Soundness Against False Low-Degree Oracles (`tv07_dsr_catches_false_oracle`):**
Contrapositive of `tv07_dsr_bootstrap_checker`: if a degree-`≤ d` family `Q` fails to match
`tv07LayerPoly (ZMod p) φ` at ANY layer `k ≤ m` (in particular, if `Q m` outputs the wrong `TQBF`
answer at `0^n`), then EITHER `Q 0` disagrees with `evalRawArithBody φ.body` on at least
`(1 - d / p) · p^n` points, OR there exists a layer `k < m` where `Q (k + 1)` violates the
`2`-query `DSR` equation against `Q k` on at least `(1 - 2 * d / p) · p^n` points! -/
theorem tv07_dsr_catches_false_oracle {n p : ℕ} [Fact (Nat.Prime p)]
    (φ : QBF n) (d : ℕ) (hd : tv07DegreeBound φ ≤ d) (hdp : 4 * (d + 1) < p)
    (Q : ℕ → MvPolynomial (Fin n) (ZMod p))
    (hQdeg : ∀ k ≤ (tv07Ops φ).length, (Q k).totalDegree ≤ d)
    (hfalse : ∃ k ≤ (tv07Ops φ).length, Q k ≠ tv07LayerPoly (ZMod p) φ k) :
    ((p - d) * p ^ n ≤
      p * (Finset.univ.filter fun x : Fin n → ZMod p =>
        MvPolynomial.eval x (Q 0) ≠ evalRawArithBody φ.body x).card) ∨
    (∃ (k : ℕ) (hk : k < (tv07Ops φ).length),
      let op := (tv07Ops φ)[k]'hk
      (p - 2 * d) * p ^ n ≤
        p * (Finset.univ.filter fun x : Fin n → ZMod p =>
          MvPolynomial.eval x (Q (k + 1)) ≠
            evalStep op x
              (MvPolynomial.eval (queryPoint0 op x) (Q k))
              (MvPolynomial.eval (queryPoint1 op x) (Q k))).card) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hbase_lt, hstep_lt⟩ := hboth
  have hbase_good : d * p ^ n <
      p * (Finset.univ.filter fun x : Fin n → ZMod p =>
        MvPolynomial.eval x (Q 0) = evalRawArithBody φ.body x).card := by
    have hsum := card_filter_add_not
      (Finset.univ : Finset (Fin n → ZMod p))
      (fun x => MvPolynomial.eval x (Q 0) = evalRawArithBody φ.body x)
    rw [Finset.card_univ, card_vec_zmod] at hsum
    have hmul : p * (Finset.univ.filter fun x : Fin n → ZMod p =>
          MvPolynomial.eval x (Q 0) = evalRawArithBody φ.body x).card +
        p * (Finset.univ.filter fun x : Fin n → ZMod p =>
          MvPolynomial.eval x (Q 0) ≠ evalRawArithBody φ.body x).card = p * p ^ n := by
      rw [← mul_add, hsum]
    have hsub : (p - d) * p ^ n + d * p ^ n = p * p ^ n := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hstep_good : ∀ (k : ℕ) (hk : k < (tv07Ops φ).length),
      let op := (tv07Ops φ)[k]'hk
      (2 * d) * p ^ n <
        p * (Finset.univ.filter fun x : Fin n → ZMod p =>
          MvPolynomial.eval x (Q (k + 1)) =
            evalStep op x
              (MvPolynomial.eval (queryPoint0 op x) (Q k))
              (MvPolynomial.eval (queryPoint1 op x) (Q k))).card := by
    intro k hk
    dsimp only
    have hlt := hstep_lt k hk
    dsimp only at hlt
    set op := (tv07Ops φ)[k]'hk
    have hsum := card_filter_add_not
      (Finset.univ : Finset (Fin n → ZMod p))
      (fun x => MvPolynomial.eval x (Q (k + 1)) =
        evalStep op x (MvPolynomial.eval (queryPoint0 op x) (Q k))
          (MvPolynomial.eval (queryPoint1 op x) (Q k)))
    rw [Finset.card_univ, card_vec_zmod] at hsum
    have hmul : p * (Finset.univ.filter fun x : Fin n → ZMod p =>
          MvPolynomial.eval x (Q (k + 1)) =
            evalStep op x (MvPolynomial.eval (queryPoint0 op x) (Q k))
              (MvPolynomial.eval (queryPoint1 op x) (Q k))).card +
        p * (Finset.univ.filter fun x : Fin n → ZMod p =>
          MvPolynomial.eval x (Q (k + 1)) ≠
            evalStep op x (MvPolynomial.eval (queryPoint0 op x) (Q k))
              (MvPolynomial.eval (queryPoint1 op x) (Q k))).card = p * p ^ n := by
      rw [← mul_add, hsum]
    have hsub : (p - 2 * d) * p ^ n + (2 * d) * p ^ n = p * p ^ n := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hboot := (tv07_dsr_bootstrap_checker φ d hd hdp
    (fun k z => MvPolynomial.eval z (Q k)) Q hQdeg
    (fun k _ => by
      have : oracleErrCount (fun z => MvPolynomial.eval z (Q k))
          (fun z => MvPolynomial.eval z (Q k)) = 0 := by
        simp [oracleErrCount]
      rw [this, zero_mul]
      exact Nat.zero_le _)
    hbase_good hstep_good).1
  obtain ⟨k, hk, hne⟩ := hfalse
  exact hne (hboot k hk)

end PNP.TV07RandomSelfCorrectionAndBootstrapCore
