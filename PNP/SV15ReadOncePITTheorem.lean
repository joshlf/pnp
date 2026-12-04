/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SV15GeneratorAndJustificationCore
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Shpilka–Volkovich (2015) Read-Once Polynomial Identity Testing & Reconstruction Theorems

This module assembles the flagship black-box polynomial identity testing (`PIT`), equivalence
testing, exact top-gate/polynomial reconstruction, and sharpness/necessity counterexamples of
Amir Shpilka and Ilya Volkovich (*Read-once polynomial identity testing*, *Comput. Complex.*
24(3):477–532, 2015, `doi:10.1007/s00037-015-0105-8`) atop `PNP.SV15ReadOnceFormulaCore` and
`PNP.SV15GeneratorAndJustificationCore`:

1. **Weight-`≤ 2` Derivatives, Top-Gate Dichotomy, & Exact Reconstruction (`Section 1`):**
   - Proves exact weight-`≤ 1` and weight-`≤ 2` evaluation formulas for multilinear partial
     derivatives at the origin (`eval_zero_pderiv_eq_weight1`, `eval_zero_pderiv_pderiv_eq_weight2`).
   - Proves the multilinear additive splitting lemma (`multilinear_add_split_of_pderiv2_zero`) and
     the `0`-justified multiplicative ratio-cut splitting lemma (`sv15_rof_mul_split_of_ratio_cut`).
   - Proves the mutually exclusive and exhaustive top-gate dichotomy (`sv15_rof_top_gate_dichotomy`)
     for every `0`-justified ROF with at least two essential variables, showing that the top gate
     operation (`+` vs. `*`) and, in the `*` case, the top multiplicative value `α = P(0) * Q(0)`
     and additive offset `c = Φ(0) - α` are uniquely determined by weight-`≤ 2` evaluations.
   - Proves exact weight-`≤ 2` polynomial uniqueness (`sv15_two_zeroJustified_weight2_eq`) and
     evaluation-based reconstruction (`sv15_rof_exact_reconstruction`) over every field `F`.
2. **Sharp `k = 2` (`SV_3`) Non-Vanishing & Flagship Black-Box PIT Theorems (`Section 2`):**
   - `sv15_two_rof_SV3_nonzero`: for any two ROFs `Φ₁, Φ₂` with `Φ₁.toMvPoly ≠ Φ₂.toMvPoly`,
     `evalSV 3 α (Φ₁.toMvPoly - Φ₂.toMvPoly) ≠ 0`.
   - `sv15_single_rof_blackbox_pit` and computable decider `sv15DecideSingleROFZero`: deterministic
     black-box PIT for single ROFs via `svHittingSet 1 α S` of size `≤ |S|^2` whenever `n^2 < |S|`.
   - `sv15_two_rof_equivalence_pit` and computable decider `sv15DecideTwoROFEquiv`: deterministic
     black-box equivalence testing for two ROFs via `svHittingSet 3 α S` of size `≤ |S|^6`
     whenever `n^2 < |S|`.
   - `sv15_sum_of_k_rofs_blackbox_pit`, `sv15_sum_of_k_rofs_blackbox_pit_SV3k`, and computable
     decider `sv15DecideSumOfKROFsZero`: deterministic black-box PIT for sums of `k ≥ 1` ROFs via
     `svHittingSet (3 * k - 2) α S` of size `≤ |S|^(6 * k - 4)` (and `SV_{3k}` of size `≤ |S|^(6k)`)
     whenever `n^2 < |S|`.
3. **Sharpness & Necessity Counterexamples (`Section 3`):**
   - `sv15_weight_k_zero_centered_counterexample`: `∏ i : Fin (k + 1), X i` is a nonzero single ROF
     vanishing on every point of Hamming weight `≤ k` around `0` (and every `|S| ≤ k` restriction).
   - `sv15_f2_vanishing_counterexample`: over `ZMod 2`, `X 0 ^ 2 - X 0` vanishes everywhere on
     `ZMod 2`, and `X 0 * X 1` is a nonzero single ROF whose `evalSV 1 α (X 0 * X 1)` is formally
     nonzero yet vanishes on every point of `svHittingSet 1 α Finset.univ`.
   - `sv15_distinct_nodes_field_card_lb`: existence of `α : Fin n ↪ F` forces `n ≤ Fintype.card F`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SV15ReadOncePITTheorem

open scoped BigOperators
open PNP.SV15ReadOnceFormulaCore
open PNP.SV15GeneratorAndJustificationCore

/-! ## Section 1: Weight-`≤ 2` Derivatives, Top-Gate Dichotomy, & Exact Reconstruction -/

section ExactReconstruction

/-- Weight-`1` evaluation formula for the first partial derivative of any multilinear polynomial at
the origin: `(∂_i P)(0) = P(e_i) - P(0)`. -/
theorem eval_zero_pderiv_eq_weight1 {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (i : α) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv i P) =
      MvPolynomial.eval (Function.update (0 : α → F) i 1) P - MvPolynomial.eval 0 P := by
  have h := eval_update_of_isMultilinear hP (0 : α → F) i 1
  simp only [Pi.zero_apply, sub_zero, one_mul] at h
  rw [h, add_sub_cancel_left]

/-- Weight-`≤ 2` evaluation formula for the mixed second partial derivative of any multilinear
polynomial at the origin: for `i ≠ j`,
`(∂_j ∂_i P)(0) = P(e_i + e_j) - P(e_i) - P(e_j) + P(0)`. -/
theorem eval_zero_pderiv_pderiv_eq_weight2 {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) {i j : α} (hij : i ≠ j) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) =
      MvPolynomial.eval (Function.update (Function.update (0 : α → F) i 1) j 1) P -
        MvPolynomial.eval (Function.update (0 : α → F) i 1) P -
        MvPolynomial.eval (Function.update (0 : α → F) j 1) P +
        MvPolynomial.eval 0 P := by
  have hml_i : IsMultilinear (MvPolynomial.pderiv i P) := isMultilinear_pderiv hP i
  have h1 := eval_update_of_isMultilinear hml_i (0 : α → F) j 1
  simp only [Pi.zero_apply, sub_zero, one_mul] at h1
  have h2 := eval_update_of_isMultilinear hP (Function.update (0 : α → F) j 1) i 1
  have hji : Function.update (0 : α → F) j 1 i = 0 := by
    simp [Function.update, hij]
  rw [hji, sub_zero, one_mul] at h2
  have hcomm : Function.update (Function.update (0 : α → F) j 1) i 1 =
      Function.update (Function.update (0 : α → F) i 1) j 1 :=
    Function.update_comm (Ne.symm hij) 1 1 (0 : α → F)
  rw [hcomm] at h2
  have h3 := eval_zero_pderiv_eq_weight1 hP i
  have hsub : MvPolynomial.eval (Function.update (0 : α → F) j 1) (MvPolynomial.pderiv i P) =
      MvPolynomial.eval (Function.update (Function.update (0 : α → F) i 1) j 1) P -
        MvPolynomial.eval (Function.update (0 : α → F) j 1) P := by
    rw [h2, add_sub_cancel_left]
  rw [hsub, h3] at h1
  have hgoal :
      MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) =
        (MvPolynomial.eval (Function.update (Function.update (0 : α → F) i 1) j 1) P -
          MvPolynomial.eval (Function.update (0 : α → F) j 1) P) -
        (MvPolynomial.eval (Function.update (0 : α → F) i 1) P - MvPolynomial.eval 0 P) := by
    rw [h1, add_sub_cancel_left]
  rw [hgoal]
  ring

/-- Hessian interaction predicate: `i ≠ j` and `∂_j ∂_i P ≠ 0`. -/
def svInteraction {F α : Type*} [CommRing F] (P : MvPolynomial α F) (i j : α) : Prop :=
  i ≠ j ∧ MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ≠ 0

/-- Ratio-mismatch edge predicate for a candidate multiplicative constant `α : F`. -/
def svRatioEdge {F α : Type*} [CommRing F] (P : MvPolynomial α F) (val : F) (i j : α) : Prop :=
  i ≠ j ∧
    (MvPolynomial.pderiv j (MvPolynomial.pderiv i P) = 0 ∨
      MvPolynomial.eval 0 (MvPolynomial.pderiv i P) *
        MvPolynomial.eval 0 (MvPolynomial.pderiv j P) ≠
        val * MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)))

/-- Partial derivatives commute in `MvPolynomial α F`. -/
theorem pderiv_comm {F α : Type*} [CommRing F] (i j : α) (P : MvPolynomial α F) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  classical
  ext μ
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have hadd : μ + Finsupp.single i 1 + Finsupp.single j 1 =
      μ + Finsupp.single j 1 + Finsupp.single i 1 := add_right_comm μ _ _
  rw [hadd]
  by_cases h : i = j
  · subst h; rfl
  · have hji : j ≠ i := Ne.symm h
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne hji,
      add_zero]
    ring

/-- Evaluating a multivariate polynomial at `0` extracts its constant coefficient `P.coeff 0`. -/
theorem eval_zero_eq_coeff_zero {F α : Type*} [CommRing F] (P : MvPolynomial α F) :
    MvPolynomial.eval (0 : α → F) P = P.coeff 0 := by
  classical
  have hPeq : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := MvPolynomial.as_sum P
  conv_lhs => rw [hPeq, map_sum]
  by_cases h0m : (0 : α →₀ Nat) ∈ P.support
  · rw [Finset.sum_eq_single 0]
    · simp [MvPolynomial.eval_monomial]
    · intro m _ hm0
      rw [MvPolynomial.eval_monomial]
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hprod : (m.prod fun n e => (0 : α → F) n ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hu ?_
        exact zero_pow (Finsupp.mem_support_iff.mp hu)
      rw [hprod, mul_zero]
    · intro hnot; exact absurd h0m hnot
  · have h0c : P.coeff 0 = 0 := by simpa [MvPolynomial.mem_support_iff] using h0m
    rw [h0c]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m ≠ 0 := fun h => h0m (h ▸ hm)
    rw [MvPolynomial.eval_monomial]
    obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hprod : (m.prod fun n e => (0 : α → F) n ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hu ?_
      exact zero_pow (Finsupp.mem_support_iff.mp hu)
    rw [hprod, mul_zero]

/-- Helper: if `P` is multilinear and `μ ∈ P.support` contains two distinct variables `i ≠ j`,
then `∂_j ∂_i P ≠ 0`. -/
theorem pderiv_pderiv_ne_zero_of_mem_support {F α : Type*} [CommRing F]
    {P : MvPolynomial α F} (hP : IsMultilinear P) {μ : α →₀ Nat} (hμ : μ ∈ P.support)
    {i j : α} (hij : i ≠ j) (hi : i ∈ μ.support) (hj : j ∈ μ.support) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ≠ 0 := by
  classical
  have hμi : μ i = 1 := Nat.le_antisymm (hP μ hμ i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hμj : μ j = 1 := Nat.le_antisymm (hP μ hμ j)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  let ν : α →₀ Nat := μ - Finsupp.single i 1 - Finsupp.single j 1
  have hν_add : ν + Finsupp.single j 1 + Finsupp.single i 1 = μ := by
    ext u
    simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hui : u = i
    · subst hui
      have hju : (Finsupp.single j (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne hij
      simp [hju, hμi]
    · by_cases huj : u = j
      · subst huj
        have hiu : (Finsupp.single i (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne (Ne.symm hij)
        simp [hiu, hμj]
      · have hiu : (Finsupp.single i (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne hui
        have hju : (Finsupp.single j (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne huj
        rw [hiu, hju]; omega
  have hν_j : ν j = 0 := by
    simp [ν, Finsupp.tsub_apply, hμj]
  have hν_i : (ν + Finsupp.single j 1 : α →₀ Nat) i = 0 := by
    have hji : (Finsupp.single j (1 : Nat)) i = 0 := Finsupp.single_eq_of_ne hij
    simp [ν, Finsupp.add_apply, Finsupp.tsub_apply, hji, hμi]
  intro h0
  have hc := congrArg (fun Q : MvPolynomial α F => Q.coeff ν) h0
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hc
  have h0' : (0 : MvPolynomial α F).coeff ν = 0 := by simp
  rw [h0', hν_add, hν_j, hν_i] at hc
  simp at hc
  exact (MvPolynomial.mem_support_iff.mp hμ) hc

/-- **Multilinear Additive Splitting Lemma (`multilinear_add_split_of_pderiv2_zero`):**
If `P` is multilinear, `P.vars ⊆ A ∪ B` with `Disjoint A B`, and `∂_j ∂_i P = 0` for every
`i ∈ A` and `j ∈ B`, then
`P = restrictZeroOutsidePoly A P + restrictZeroOutsidePoly B P - C (eval 0 P)`. -/
theorem multilinear_add_split_of_pderiv2_zero {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) {A B : Finset α}
    (hd : Disjoint A B) (hsub : P.vars ⊆ A ∪ B)
    (hzero : ∀ i ∈ A, ∀ j ∈ B, MvPolynomial.pderiv j (MvPolynomial.pderiv i P) = 0) :
    P = restrictZeroOutsidePoly A P + restrictZeroOutsidePoly B P -
      MvPolynomial.C (MvPolynomial.eval 0 P) := by
  ext μ
  rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_restrictZeroOutsidePoly, coeff_restrictZeroOutsidePoly, MvPolynomial.coeff_C]
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [eval_zero_eq_coeff_zero]; simp
  · simp only [Ne.symm hμ0, ↓reduceIte, sub_zero]
    by_cases hμP : μ ∈ P.support
    · have hμ_sub : μ.support ⊆ A ∪ B := fun u hu =>
        hsub ((MvPolynomial.mem_vars_iff_mem_support u).mpr ⟨μ, hμP, hu⟩)
      by_cases hA : μ.support ⊆ A
      · have hnotB : ¬ μ.support ⊆ B := by
          intro hB
          obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hμ0
          exact Finset.disjoint_left.mp hd (hA hu) (hB hu)
        simp [hA, hnotB]
      · have hB : μ.support ⊆ B := by
          intro u hu
          rcases Finset.mem_union.mp (hμ_sub hu) with huA | huB
          · exfalso
            have hnot_all_A : ∃ v ∈ μ.support, v ∉ A := by
              by_contra hall; push Not at hall; exact hA hall
            rcases hnot_all_A with ⟨v, hv, hvA⟩
            have hvB : v ∈ B := by
              rcases Finset.mem_union.mp (hμ_sub hv) with h1 | h2
              · exact absurd h1 hvA
              · exact h2
            have huv : u ≠ v := fun h => hvA (h ▸ huA)
            exact pderiv_pderiv_ne_zero_of_mem_support hP hμP huv hu hv (hzero u huA v hvB)
          · exact huB
        simp [hA, hB]
    · have hc0 : P.coeff μ = 0 := by simpa [MvPolynomial.mem_support_iff] using hμP
      rw [hc0]
      split_ifs <;> simp

/-- Helper: `restrictZeroOutsidePoly S` fixes any polynomial whose variables are contained in `S`. -/
theorem restrictZeroOutsidePoly_eq_self_of_vars_subset {F α : Type*} [CommRing F] [DecidableEq α]
    {S : Finset α} {P : MvPolynomial α F} (hsub : P.vars ⊆ S) :
    restrictZeroOutsidePoly S P = P := by
  ext μ
  rw [coeff_restrictZeroOutsidePoly]
  by_cases hμ : μ.support ⊆ S
  · simp [hμ]
  · simp only [hμ, ↓reduceIte]
    symm
    by_contra hnz
    apply hμ
    intro u hu
    exact hsub ((MvPolynomial.mem_vars_iff_mem_support u).mpr
      ⟨μ, MvPolynomial.mem_support_iff.mpr hnz, hu⟩)

/-- Helper: `restrictZeroOutsidePoly S P = C (eval 0 P)` whenever `Disjoint P.vars S`. -/
theorem restrictZeroOutsidePoly_eq_C_eval_of_disjoint {F α : Type*} [CommRing F] [DecidableEq α]
    {S : Finset α} {P : MvPolynomial α F} (hd : Disjoint P.vars S) :
    restrictZeroOutsidePoly S P = MvPolynomial.C (MvPolynomial.eval 0 P) := by
  have hempty : (restrictZeroOutsidePoly S P).vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := vars_restrictZeroOutsidePoly_subset S P hi
    rcases Finset.mem_inter.mp h with ⟨h1, h2⟩
    exact Finset.disjoint_left.mp hd h1 h2
  have hconst := eq_C_eval_of_vars_empty hempty (0 : α → F)
  rw [hconst, eval_restrictZeroOutsidePoly]
  congr 1
  refine congrArg (fun f => MvPolynomial.eval f P) ?_
  funext i; split_ifs <;> rfl

/-- Helper: restricting `P` to `S` and then to `T ⊆ S` equals restricting directly to `T`. -/
theorem restrictZeroOutsidePoly_subset_comp {F α : Type*} [CommRing F] [DecidableEq α]
    {T S : Finset α} (hTS : T ⊆ S) (P : MvPolynomial α F) :
    restrictZeroOutsidePoly T (restrictZeroOutsidePoly S P) = restrictZeroOutsidePoly T P := by
  ext μ
  rw [coeff_restrictZeroOutsidePoly, coeff_restrictZeroOutsidePoly, coeff_restrictZeroOutsidePoly]
  by_cases hT : μ.support ⊆ T
  · have hS : μ.support ⊆ S := hT.trans hTS
    simp [hT, hS]
  · simp [hT]

/-- Helper: if `e : ROFExpr F α` has `e.toMvPoly.vars = ∅`, then `e.toMvPoly = C (e.eval 0)`. -/
theorem ROFExpr.toMvPoly_eq_C_of_vars_empty {F α : Type*} [CommRing F] [DecidableEq α]
    {e : ROFExpr F α} (he : e.toMvPoly.vars = ∅) :
    e.toMvPoly = MvPolynomial.C (e.eval 0) := by
  rw [← ROFExpr.eval_toMvPoly]
  exact eq_C_eval_of_vars_empty he 0

/-- **Multiplicative Ratio-Cut Splitting Lemma (`sv15_rof_mul_split_of_ratio_cut`):**
Let `e : ROFExpr F α` be read-once and `0`-justified over a field `F`, let `β : F`, and set
`P := e.toMvPoly + C β`. If `P(0) ≠ 0`, `A` and `B` are disjoint subsets covering `e.toMvPoly.vars`,
and every cross pair `(i ∈ A ∩ P.vars, j ∈ B ∩ P.vars)` satisfies `∂_j ∂_i P ≠ 0` and the exact
product ratio `(∂_i P)(0) * (∂_j P)(0) = P(0) * (∂_j ∂_i P)(0)`, then
`P = C (P(0)⁻¹) * restrictZeroOutsidePoly A P * restrictZeroOutsidePoly B P`. -/
theorem sv15_rof_mul_split_of_ratio_cut {F α : Type*} [Field F] [DecidableEq α] :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → e.IsZeroJustified →
      ∀ (β : F) (A B : Finset α),
        Disjoint A B → e.toMvPoly.vars ⊆ A ∪ B →
        let P := e.toMvPoly + MvPolynomial.C β
        MvPolynomial.eval 0 P ≠ 0 →
        (∀ i ∈ A, i ∈ P.vars → ∀ j ∈ B, j ∈ P.vars →
          MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ≠ 0 ∧
          MvPolynomial.eval 0 (MvPolynomial.pderiv i P) *
            MvPolynomial.eval 0 (MvPolynomial.pderiv j P) =
            MvPolynomial.eval 0 P *
              MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))) →
        P = MvPolynomial.C ((MvPolynomial.eval 0 P)⁻¹) *
          restrictZeroOutsidePoly A P * restrictZeroOutsidePoly B P := by
  intro e
  induction e with
  | const c =>
      intro _ _ β A B _ _ P hP0 _
      have hvars : P.vars = ∅ := by
        simp only [P, ROFExpr.toMvPoly, ← map_add, MvPolynomial.vars_C]
      rw [restrictZeroOutsidePoly_eq_self_of_vars_subset (by rw [hvars]; exact Finset.empty_subset _),
        restrictZeroOutsidePoly_eq_C_eval_of_disjoint (by rw [hvars]; simp)]
      rw [mul_comm (MvPolynomial.C ((MvPolynomial.eval 0 P)⁻¹)) P, mul_assoc, ← map_mul,
        inv_mul_cancel₀ hP0, map_one, mul_one]
  | affine a u b =>
      intro _ _ β A B hd hsub P hP0 _
      have hPvars_eq : P.vars = (ROFExpr.affine a u b).toMvPoly.vars := by
        have hml := ROFExpr.isMultilinear_toMvPoly (e := ROFExpr.affine a u b) trivial
        have hmlP := isMultilinear_add hml (isMultilinear_C β)
        ext v
        rw [mem_vars_iff_pderiv_ne_zero hmlP v, mem_vars_iff_pderiv_ne_zero hml v]
        simp [P]
      have hcard : P.vars.card ≤ 1 := by
        rw [hPvars_eq]
        calc (ROFExpr.affine a u b).toMvPoly.vars.card
            ≤ (ROFExpr.affine a u b).vars.card := Finset.card_le_card (ROFExpr.vars_toMvPoly_subset _)
          _ = 1 := by simp [ROFExpr.vars]
      have hside : P.vars ⊆ A ∨ P.vars ⊆ B := by
        rcases Finset.eq_empty_or_nonempty P.vars with hE | ⟨v, hv⟩
        · exact Or.inl (by rw [hE]; exact Finset.empty_subset _)
        · have hv_eq : P.vars = {v} := by
            have h1 : P.vars.card = 1 := Nat.le_antisymm hcard (Finset.card_pos.mpr ⟨v, hv⟩)
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
            have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hv)
            rwa [hvw]
          have hvAB : v ∈ A ∪ B := hsub (hPvars_eq ▸ hv)
          rcases Finset.mem_union.mp hvAB with hvA | hvB
          · exact Or.inl (by rw [hv_eq, Finset.singleton_subset_iff]; exact hvA)
          · exact Or.inr (by rw [hv_eq, Finset.singleton_subset_iff]; exact hvB)
      rcases hside with hPA | hPB
      · rw [restrictZeroOutsidePoly_eq_self_of_vars_subset hPA,
          restrictZeroOutsidePoly_eq_C_eval_of_disjoint (hd.mono_left hPA)]
        rw [mul_comm (MvPolynomial.C ((MvPolynomial.eval 0 P)⁻¹)) P, mul_assoc, ← map_mul,
          inv_mul_cancel₀ hP0, map_one, mul_one]
      · rw [restrictZeroOutsidePoly_eq_C_eval_of_disjoint (hd.symm.mono_left hPB),
          restrictZeroOutsidePoly_eq_self_of_vars_subset hPB]
        rw [← map_mul, inv_mul_cancel₀ hP0, map_one, one_mul]
  | add l r ihl ihr =>
      rintro ⟨hd_lr, hl_ro, hr_ro⟩ ⟨_, hl_j, hr_j⟩ β A B hdAB hsub P hP0 hratio
      have hml_add := ROFExpr.isMultilinear_toMvPoly (e := ROFExpr.add l r) ⟨hd_lr, hl_ro, hr_ro⟩
      have hmlP := isMultilinear_add hml_add (isMultilinear_C β)
      have hPvars_eq : P.vars = (ROFExpr.add l r).toMvPoly.vars := by
        ext v
        rw [mem_vars_iff_pderiv_ne_zero hmlP v, mem_vars_iff_pderiv_ne_zero hml_add v]
        simp [P]
      -- If `P.vars ⊆ A` or `P.vars ⊆ B`, the identity is immediate.
      by_cases hPA : P.vars ⊆ A
      · rw [restrictZeroOutsidePoly_eq_self_of_vars_subset hPA,
          restrictZeroOutsidePoly_eq_C_eval_of_disjoint (hdAB.mono_left hPA)]
        rw [mul_comm (MvPolynomial.C ((MvPolynomial.eval 0 P)⁻¹)) P, mul_assoc, ← map_mul,
          inv_mul_cancel₀ hP0, map_one, mul_one]
      by_cases hPB : P.vars ⊆ B
      · rw [restrictZeroOutsidePoly_eq_C_eval_of_disjoint (hdAB.symm.mono_left hPB),
          restrictZeroOutsidePoly_eq_self_of_vars_subset hPB]
        rw [← map_mul, inv_mul_cancel₀ hP0, map_one, one_mul]
      -- Otherwise `P.vars` meets both `A` and `B`.
      have hdisj_mv : Disjoint l.toMvPoly.vars r.toMvPoly.vars :=
        hd_lr.mono (ROFExpr.vars_toMvPoly_subset l) (ROFExpr.vars_toMvPoly_subset r)
      have hvars_union : (ROFExpr.add l r).toMvPoly.vars = l.toMvPoly.vars ∪ r.toMvPoly.vars := by
        simp only [ROFExpr.toMvPoly]
        exact MvPolynomial.vars_add_of_disjoint hdisj_mv
      rcases Finset.eq_empty_or_nonempty l.toMvPoly.vars with hlE | ⟨i₀, hi₀⟩
      · -- `l.toMvPoly = C c₀`: absorb `c₀` into `β` and recurse on `r`!
        have hlC := ROFExpr.toMvPoly_eq_C_of_vars_empty hlE
        have hPeq : P = r.toMvPoly + MvPolynomial.C (l.eval 0 + β) := by
          simp only [P, ROFExpr.toMvPoly, hlC, map_add]
          ring
        have hr_sub : r.toMvPoly.vars ⊆ A ∪ B := by
          have : r.toMvPoly.vars ⊆ (ROFExpr.add l r).toMvPoly.vars := by
            rw [hvars_union]; exact Finset.subset_union_right
          exact this.trans hsub
        rw [hPeq] at hP0 hratio ⊢
        exact ihr hr_ro hr_j (l.eval 0 + β) A B hdAB hr_sub hP0 hratio
      · rcases Finset.eq_empty_or_nonempty r.toMvPoly.vars with hrE | ⟨j₀, hj₀⟩
        · -- `r.toMvPoly = C c₀`: absorb `c₀` into `β` and recurse on `l`!
          have hrC := ROFExpr.toMvPoly_eq_C_of_vars_empty hrE
          have hPeq : P = l.toMvPoly + MvPolynomial.C (r.eval 0 + β) := by
            simp only [P, ROFExpr.toMvPoly, hrC, map_add]
            ring
          have hl_sub : l.toMvPoly.vars ⊆ A ∪ B := by
            have : l.toMvPoly.vars ⊆ (ROFExpr.add l r).toMvPoly.vars := by
              rw [hvars_union]; exact Finset.subset_union_left
            exact this.trans hsub
          rw [hPeq] at hP0 hratio ⊢
          exact ihl hl_ro hl_j (r.eval 0 + β) A B hdAB hl_sub hP0 hratio
        · -- Both `l.toMvPoly.vars` and `r.toMvPoly.vars` are nonempty: impossible since cross
          -- pairs across `+` have `∂_j ∂_i = 0`!
          exfalso
          have hA_ne : ∃ i ∈ P.vars, i ∈ A := by
            by_contra h; push Not at h
            apply hPB
            intro u hu
            rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hu)) with h1 | h2
            · exact absurd h1 (h u hu)
            · exact h2
          have hB_ne : ∃ j ∈ P.vars, j ∈ B := by
            by_contra h; push Not at h
            apply hPA
            intro u hu
            rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hu)) with h1 | h2
            · exact h1
            · exact absurd h2 (h u hu)
          rcases hA_ne with ⟨uA, huA_P, huA⟩
          rcases hB_ne with ⟨uB, huB_P, huB⟩
          have hcross0 : ∀ i ∈ l.toMvPoly.vars, ∀ j ∈ r.toMvPoly.vars,
              MvPolynomial.pderiv j (MvPolynomial.pderiv i P) = 0 := by
            intro i hi j hj
            simp only [P, map_add, MvPolynomial.pderiv_C, add_zero]
            exact pderiv_pderiv_add_eq_zero hd_lr (ROFExpr.vars_toMvPoly_subset l hi)
              (ROFExpr.vars_toMvPoly_subset r hj)
          have hcross0' : ∀ i ∈ r.toMvPoly.vars, ∀ j ∈ l.toMvPoly.vars,
              MvPolynomial.pderiv j (MvPolynomial.pderiv i P) = 0 := by
            intro i hi j hj
            rw [pderiv_comm]
            exact hcross0 j hj i hi
          have hi₀P : i₀ ∈ P.vars := by
            rw [hPvars_eq, hvars_union]; exact Finset.mem_union_left _ hi₀
          have hj₀P : j₀ ∈ P.vars := by
            rw [hPvars_eq, hvars_union]; exact Finset.mem_union_right _ hj₀
          rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hi₀P)) with hi₀A | hi₀B
          · rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hj₀P)) with hj₀A | hj₀B
            · -- Both `i₀, j₀ ∈ A`, while `uB ∈ B` is in either `l` or `r`.
              rw [hPvars_eq, hvars_union] at huB_P
              rcases Finset.mem_union.mp huB_P with huBl | huBr
              · have huB_P' : uB ∈ P.vars := by
                  rw [hPvars_eq, hvars_union]; exact Finset.mem_union_left _ huBl
                exact (hratio j₀ hj₀A hj₀P uB huB huB_P').1 (hcross0' j₀ hj₀ uB huBl)
              · have huB_P' : uB ∈ P.vars := by
                  rw [hPvars_eq, hvars_union]; exact Finset.mem_union_right _ huBr
                exact (hratio i₀ hi₀A hi₀P uB huB huB_P').1 (hcross0 i₀ hi₀ uB huBr)
            · exact (hratio i₀ hi₀A hi₀P j₀ hj₀B hj₀P).1 (hcross0 i₀ hi₀ j₀ hj₀)
          · rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hj₀P)) with hj₀A | hj₀B
            · exact (hratio j₀ hj₀A hj₀P i₀ hi₀B hi₀P).1 (hcross0' j₀ hj₀ i₀ hi₀)
            · -- Both `i₀, j₀ ∈ B`, while `uA ∈ A` is in either `l` or `r`.
              rw [hPvars_eq, hvars_union] at huA_P
              rcases Finset.mem_union.mp huA_P with huAl | huAr
              · have huA_P' : uA ∈ P.vars := by
                  rw [hPvars_eq, hvars_union]; exact Finset.mem_union_left _ huAl
                exact (hratio uA huA huA_P' j₀ hj₀B hj₀P).1 (hcross0 uA huAl j₀ hj₀)
              · have huA_P' : uA ∈ P.vars := by
                  rw [hPvars_eq, hvars_union]; exact Finset.mem_union_right _ huAr
                exact (hratio uA huA huA_P' i₀ hi₀B hi₀P).1 (hcross0' uA huAr i₀ hi₀)
  | mul l r ihl ihr =>
      rintro ⟨hd_lr, hl_ro, hr_ro⟩ ⟨_, hl_j, hr_j⟩ β A B hdAB hsub P hP0 hratio
      have hml_mul := ROFExpr.isMultilinear_toMvPoly (e := ROFExpr.mul l r) ⟨hd_lr, hl_ro, hr_ro⟩
      have hmlP := isMultilinear_add hml_mul (isMultilinear_C β)
      have hPvars_eq : P.vars = (ROFExpr.mul l r).toMvPoly.vars := by
        ext v
        rw [mem_vars_iff_pderiv_ne_zero hmlP v, mem_vars_iff_pderiv_ne_zero hml_mul v]
        simp [P]
      by_cases hPA : P.vars ⊆ A
      · rw [restrictZeroOutsidePoly_eq_self_of_vars_subset hPA,
          restrictZeroOutsidePoly_eq_C_eval_of_disjoint (hdAB.mono_left hPA)]
        rw [mul_comm (MvPolynomial.C ((MvPolynomial.eval 0 P)⁻¹)) P, mul_assoc, ← map_mul,
          inv_mul_cancel₀ hP0, map_one, mul_one]
      by_cases hPB : P.vars ⊆ B
      · rw [restrictZeroOutsidePoly_eq_C_eval_of_disjoint (hdAB.symm.mono_left hPB),
          restrictZeroOutsidePoly_eq_self_of_vars_subset hPB]
        rw [← map_mul, inv_mul_cancel₀ hP0, map_one, one_mul]
      -- `P.vars` meets both `A` and `B`, so `(ROFExpr.mul l r).toMvPoly ≠ 0` (hence `l, r ≠ 0`).
      have hPvars_ne : P.vars.Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        exact hPA (by rw [hE]; exact Finset.empty_subset _)
      have hmul_ne : (ROFExpr.mul l r).toMvPoly ≠ 0 := by
        intro h0
        rcases hPvars_ne with ⟨u, hu⟩
        rw [hPvars_eq, h0] at hu
        simp at hu
      have hl_ne : l.toMvPoly ≠ 0 := left_ne_zero_of_mul hmul_ne
      have hr_ne : r.toMvPoly ≠ 0 := right_ne_zero_of_mul hmul_ne
      have hl0_ne : MvPolynomial.eval 0 l.toMvPoly ≠ 0 := by
        rw [ROFExpr.eval_toMvPoly]
        exact ROFExpr.eval_zero_ne_zero_of_isZeroJustified hl_j hl_ne
      have hr0_ne : MvPolynomial.eval 0 r.toMvPoly ≠ 0 := by
        rw [ROFExpr.eval_toMvPoly]
        exact ROFExpr.eval_zero_ne_zero_of_isZeroJustified hr_j hr_ne
      have hdisj_mv : Disjoint l.toMvPoly.vars r.toMvPoly.vars :=
        hd_lr.mono (ROFExpr.vars_toMvPoly_subset l) (ROFExpr.vars_toMvPoly_subset r)
      have hvars_union : (ROFExpr.mul l r).toMvPoly.vars = l.toMvPoly.vars ∪ r.toMvPoly.vars := by
        refine Finset.Subset.antisymm (MvPolynomial.vars_mul _ _) ?_
        intro v hv
        rw [mem_vars_iff_pderiv_ne_zero hml_mul v, ROFExpr.toMvPoly, MvPolynomial.pderiv_mul]
        rcases Finset.mem_union.mp hv with hvl | hvr
        · have hnr : v ∉ r.toMvPoly.vars := Finset.disjoint_left.mp hdisj_mv hvl
          rw [pderiv_eq_zero_of_notMem_vars hnr, mul_zero, add_zero]
          exact mul_ne_zero ((mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hl_ro) v).mp hvl)
            hr_ne
        · have hnl : v ∉ l.toMvPoly.vars := Finset.disjoint_right.mp hdisj_mv hvr
          rw [pderiv_eq_zero_of_notMem_vars hnl, zero_mul, zero_add]
          exact mul_ne_zero hl_ne
            ((mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hr_ro) v).mp hvr)
      rcases Finset.eq_empty_or_nonempty l.toMvPoly.vars with hlE | ⟨i₀, hi₀⟩
      · -- `l.toMvPoly = C c₀` (`c₀ ≠ 0`): factor out `c₀` and recurse on `r`!
        let c₀ : F := l.eval 0
        have hlC : l.toMvPoly = MvPolynomial.C c₀ := ROFExpr.toMvPoly_eq_C_of_vars_empty hlE
        have hc₀ : c₀ ≠ 0 := by
          intro h0; apply hl_ne; rw [hlC, h0, map_zero]
        let Q := r.toMvPoly + MvPolynomial.C (c₀⁻¹ * β)
        have hP_eq : P = MvPolynomial.C c₀ * Q := by
          simp only [P, Q, ROFExpr.toMvPoly, hlC, mul_add, ← map_mul,
            mul_inv_cancel_left₀ hc₀]
        have hQ0 : MvPolynomial.eval 0 Q ≠ 0 := by
          intro h0; apply hP0; rw [hP_eq, map_mul, h0, mul_zero]
        have hr_sub : r.toMvPoly.vars ⊆ A ∪ B := by
          have : r.toMvPoly.vars ⊆ (ROFExpr.mul l r).toMvPoly.vars := by
            rw [hvars_union]; exact Finset.subset_union_right
          exact this.trans hsub
        have hQvars : Q.vars = P.vars := by
          have hmlQ : IsMultilinear Q := isMultilinear_add (ROFExpr.isMultilinear_toMvPoly hr_ro)
            (isMultilinear_C (c₀⁻¹ * β))
          have hmlP' : IsMultilinear P := hmlP
          ext v
          rw [mem_vars_iff_pderiv_ne_zero hmlQ v, mem_vars_iff_pderiv_ne_zero hmlP' v, hP_eq,
            MvPolynomial.pderiv_C_mul]
          constructor
          · intro h h0
            have h1 : MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * MvPolynomial.pderiv v Q) = 0 := by
              rw [h0, mul_zero]
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul] at h1
            exact h h1
          · intro h h0; exact h (by rw [h0, mul_zero])
        have hQratio : ∀ i ∈ A, i ∈ Q.vars → ∀ j ∈ B, j ∈ Q.vars →
            MvPolynomial.pderiv j (MvPolynomial.pderiv i Q) ≠ 0 ∧
            MvPolynomial.eval 0 (MvPolynomial.pderiv i Q) *
              MvPolynomial.eval 0 (MvPolynomial.pderiv j Q) =
              MvPolynomial.eval 0 Q *
                MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) := by
          intro i hiA hiQ j hjB hjQ
          obtain ⟨hpd_ne, hrat⟩ := hratio i hiA (hQvars ▸ hiQ) j hjB (hQvars ▸ hjQ)
          rw [hP_eq] at hpd_ne hrat
          simp only [MvPolynomial.pderiv_C_mul] at hpd_ne hrat
          refine ⟨right_ne_zero_of_mul hpd_ne, ?_⟩
          simp only [map_mul, MvPolynomial.eval_C] at hrat
          have hmul : (c₀ * c₀) * (MvPolynomial.eval 0 (MvPolynomial.pderiv i Q) *
              MvPolynomial.eval 0 (MvPolynomial.pderiv j Q)) =
            (c₀ * c₀) * (MvPolynomial.eval 0 Q *
              MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q))) := by
            linear_combination hrat
          exact mul_left_cancel₀ (mul_ne_zero hc₀ hc₀) hmul
        have hQsplit : Q = MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
            restrictZeroOutsidePoly A Q * restrictZeroOutsidePoly B Q :=
          ihr hr_ro hr_j (c₀⁻¹ * β) A B hdAB hr_sub hQ0 hQratio
        rw [hP_eq, map_mul, map_mul, map_mul, MvPolynomial.eval_C, mul_inv, map_mul]
        simp only [restrictZeroOutsidePoly, partialSubstHom, MvPolynomial.eval₂Hom_C]
        calc MvPolynomial.C c₀ * Q
            = MvPolynomial.C c₀ * (MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                restrictZeroOutsidePoly A Q * restrictZeroOutsidePoly B Q) := by
              conv_lhs => rw [hQsplit]
          _ = MvPolynomial.C c₀⁻¹ * MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                (MvPolynomial.C c₀ * restrictZeroOutsidePoly A Q) *
                (MvPolynomial.C c₀ * restrictZeroOutsidePoly B Q) := by
              have hinv : MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀ = (1 : MvPolynomial α F) := by
                rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
              calc MvPolynomial.C c₀ * (MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                      restrictZeroOutsidePoly A Q * restrictZeroOutsidePoly B Q)
                  = 1 * MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                      (MvPolynomial.C c₀ * restrictZeroOutsidePoly A Q) *
                      restrictZeroOutsidePoly B Q := by ring
                _ = (MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀) *
                      MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                      (MvPolynomial.C c₀ * restrictZeroOutsidePoly A Q) *
                      restrictZeroOutsidePoly B Q := by rw [hinv]
                _ = _ := by ring
      · rcases Finset.eq_empty_or_nonempty r.toMvPoly.vars with hrE | ⟨j₀, hj₀⟩
        · -- `r.toMvPoly = C c₀` (`c₀ ≠ 0`): symmetric!
          let c₀ : F := r.eval 0
          have hrC : r.toMvPoly = MvPolynomial.C c₀ := ROFExpr.toMvPoly_eq_C_of_vars_empty hrE
          have hc₀ : c₀ ≠ 0 := by
            intro h0; apply hr_ne; rw [hrC, h0, map_zero]
          let Q := l.toMvPoly + MvPolynomial.C (c₀⁻¹ * β)
          have hP_eq : P = MvPolynomial.C c₀ * Q := by
            simp only [P, Q, ROFExpr.toMvPoly, hrC, mul_add, ← map_mul,
              mul_inv_cancel_left₀ hc₀]
            ring
          have hQ0 : MvPolynomial.eval 0 Q ≠ 0 := by
            intro h0; apply hP0; rw [hP_eq, map_mul, h0, mul_zero]
          have hl_sub : l.toMvPoly.vars ⊆ A ∪ B := by
            have : l.toMvPoly.vars ⊆ (ROFExpr.mul l r).toMvPoly.vars := by
              rw [hvars_union]; exact Finset.subset_union_left
            exact this.trans hsub
          have hQvars : Q.vars = P.vars := by
            have hmlQ : IsMultilinear Q := isMultilinear_add (ROFExpr.isMultilinear_toMvPoly hl_ro)
              (isMultilinear_C (c₀⁻¹ * β))
            have hmlP' : IsMultilinear P := hmlP
            ext v
            rw [mem_vars_iff_pderiv_ne_zero hmlQ v, mem_vars_iff_pderiv_ne_zero hmlP' v, hP_eq,
              MvPolynomial.pderiv_C_mul]
            constructor
            · intro h h0
              have h1 : MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * MvPolynomial.pderiv v Q) = 0 := by
                rw [h0, mul_zero]
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul] at h1
              exact h h1
            · intro h h0; exact h (by rw [h0, mul_zero])
          have hQratio : ∀ i ∈ A, i ∈ Q.vars → ∀ j ∈ B, j ∈ Q.vars →
              MvPolynomial.pderiv j (MvPolynomial.pderiv i Q) ≠ 0 ∧
              MvPolynomial.eval 0 (MvPolynomial.pderiv i Q) *
                MvPolynomial.eval 0 (MvPolynomial.pderiv j Q) =
                MvPolynomial.eval 0 Q *
                  MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) := by
            intro i hiA hiQ j hjB hjQ
            obtain ⟨hpd_ne, hrat⟩ := hratio i hiA (hQvars ▸ hiQ) j hjB (hQvars ▸ hjQ)
            rw [hP_eq] at hpd_ne hrat
            simp only [MvPolynomial.pderiv_C_mul] at hpd_ne hrat
            refine ⟨right_ne_zero_of_mul hpd_ne, ?_⟩
            simp only [map_mul, MvPolynomial.eval_C] at hrat
            have hmul : (c₀ * c₀) * (MvPolynomial.eval 0 (MvPolynomial.pderiv i Q) *
                MvPolynomial.eval 0 (MvPolynomial.pderiv j Q)) =
              (c₀ * c₀) * (MvPolynomial.eval 0 Q *
                MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q))) := by
              linear_combination hrat
            exact mul_left_cancel₀ (mul_ne_zero hc₀ hc₀) hmul
          have hQsplit : Q = MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
              restrictZeroOutsidePoly A Q * restrictZeroOutsidePoly B Q :=
            ihl hl_ro hl_j (c₀⁻¹ * β) A B hdAB hl_sub hQ0 hQratio
          rw [hP_eq, map_mul, map_mul, map_mul, MvPolynomial.eval_C, mul_inv, map_mul]
          simp only [restrictZeroOutsidePoly, partialSubstHom, MvPolynomial.eval₂Hom_C]
          calc MvPolynomial.C c₀ * Q
              = MvPolynomial.C c₀ * (MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                  restrictZeroOutsidePoly A Q * restrictZeroOutsidePoly B Q) := by
                conv_lhs => rw [hQsplit]
            _ = MvPolynomial.C c₀⁻¹ * MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                  (MvPolynomial.C c₀ * restrictZeroOutsidePoly A Q) *
                  (MvPolynomial.C c₀ * restrictZeroOutsidePoly B Q) := by
                have hinv : MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀ = (1 : MvPolynomial α F) := by
                  rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
                calc MvPolynomial.C c₀ * (MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                        restrictZeroOutsidePoly A Q * restrictZeroOutsidePoly B Q)
                    = 1 * MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                        (MvPolynomial.C c₀ * restrictZeroOutsidePoly A Q) *
                        restrictZeroOutsidePoly B Q := by ring
                  _ = (MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀) *
                        MvPolynomial.C (MvPolynomial.eval 0 Q)⁻¹ *
                        (MvPolynomial.C c₀ * restrictZeroOutsidePoly A Q) *
                        restrictZeroOutsidePoly B Q := by rw [hinv]
                  _ = _ := by ring
        · -- Both `l.toMvPoly.vars` and `r.toMvPoly.vars` are nonempty!
          -- First find a cross pair `(u, v)` with one in `l` and one in `r`, and one in `A` and
          -- one in `B`.
          have hA_ne : ∃ u ∈ P.vars, u ∈ A := by
            by_contra h; push Not at h
            apply hPB; intro u hu
            rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hu)) with h1 | h2
            · exact absurd h1 (h u hu)
            · exact h2
          have hB_ne : ∃ v ∈ P.vars, v ∈ B := by
            by_contra h; push Not at h
            apply hPA; intro u hu
            rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hu)) with h1 | h2
            · exact h1
            · exact absurd h2 (h u hu)
          rcases hA_ne with ⟨uA, huA_P, huA⟩
          rcases hB_ne with ⟨uB, huB_P, huB⟩
          -- Prove `β = 0` from any pair `(x, y)` with `x ∈ l`, `y ∈ r`, separated by `(A, B)`.
          have hβ_zero : β = 0 := by
            have hkill : ∀ (x y : α), x ∈ l.toMvPoly.vars → y ∈ r.toMvPoly.vars →
                ((x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)) → β = 0 := by
              intro x y hx hy hsep
              have hxP : x ∈ P.vars := by
                rw [hPvars_eq, hvars_union]; exact Finset.mem_union_left _ hx
              have hyP : y ∈ P.vars := by
                rw [hPvars_eq, hvars_union]; exact Finset.mem_union_right _ hy
              have hrat_xy :
                  MvPolynomial.eval 0 (MvPolynomial.pderiv x P) *
                    MvPolynomial.eval 0 (MvPolynomial.pderiv y P) =
                    MvPolynomial.eval 0 P *
                      MvPolynomial.eval 0 (MvPolynomial.pderiv y (MvPolynomial.pderiv x P)) := by
                rcases hsep with ⟨hxA, hyB⟩ | ⟨hyA, hxB⟩
                · exact (hratio x hxA hxP y hyB hyP).2
                · have h := (hratio y hyA hyP x hxB hxP).2
                  rw [mul_comm, pderiv_comm] at h
                  exact h
              have hxr : x ∉ r.toMvPoly.vars := Finset.disjoint_left.mp hdisj_mv hx
              have hyl : y ∉ l.toMvPoly.vars := Finset.disjoint_right.mp hdisj_mv hy
              have hpd_x : MvPolynomial.pderiv x P = MvPolynomial.pderiv x l.toMvPoly * r.toMvPoly := by
                simp only [P, ROFExpr.toMvPoly, map_add, MvPolynomial.pderiv_C, add_zero,
                  MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hxr, mul_zero, add_zero]
              have hpd_y : MvPolynomial.pderiv y P = l.toMvPoly * MvPolynomial.pderiv y r.toMvPoly := by
                simp only [P, ROFExpr.toMvPoly, map_add, MvPolynomial.pderiv_C, add_zero,
                  MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hyl, zero_mul, zero_add]
              have hpd_xy : MvPolynomial.pderiv y (MvPolynomial.pderiv x P) =
                  MvPolynomial.pderiv x l.toMvPoly * MvPolynomial.pderiv y r.toMvPoly := by
                simp only [P, map_add, MvPolynomial.pderiv_C, add_zero]
                exact pderiv_pderiv_mul_eq hd_lr (ROFExpr.vars_toMvPoly_subset l hx)
                  (ROFExpr.vars_toMvPoly_subset r hy)
              have hdx0 : MvPolynomial.eval 0 (MvPolynomial.pderiv x l.toMvPoly) ≠ 0 :=
                (sv15_rof_essential_var_witness (Φ := ⟨l, hl_ro⟩) hl_j hx).2.1
              have hdy0 : MvPolynomial.eval 0 (MvPolynomial.pderiv y r.toMvPoly) ≠ 0 :=
                (sv15_rof_essential_var_witness (Φ := ⟨r, hr_ro⟩) hr_j hy).2.1
              rw [hpd_xy, hpd_x, hpd_y] at hrat_xy
              simp only [P, ROFExpr.toMvPoly, map_add, map_mul, MvPolynomial.eval_C] at hrat_xy
              have hprod0 : (MvPolynomial.eval 0 (MvPolynomial.pderiv x l.toMvPoly) *
                  MvPolynomial.eval 0 (MvPolynomial.pderiv y r.toMvPoly)) * β = 0 := by
                linear_combination -hrat_xy
              exact (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hdx0 hdy0)
            have hi₀P : i₀ ∈ P.vars := by
              rw [hPvars_eq, hvars_union]; exact Finset.mem_union_left _ hi₀
            have hj₀P : j₀ ∈ P.vars := by
              rw [hPvars_eq, hvars_union]; exact Finset.mem_union_right _ hj₀
            rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hi₀P)) with hi₀A | hi₀B
            · rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hj₀P)) with hj₀A | hj₀B
              · rw [hPvars_eq, hvars_union] at huB_P
                rcases Finset.mem_union.mp huB_P with huBl | huBr
                · exact hkill uB j₀ huBl hj₀ (Or.inr ⟨hj₀A, huB⟩)
                · exact hkill i₀ uB hi₀ huBr (Or.inl ⟨hi₀A, huB⟩)
              · exact hkill i₀ j₀ hi₀ hj₀ (Or.inl ⟨hi₀A, hj₀B⟩)
            · rcases Finset.mem_union.mp (hsub (hPvars_eq ▸ hj₀P)) with hj₀A | hj₀B
              · exact hkill i₀ j₀ hi₀ hj₀ (Or.inr ⟨hj₀A, hi₀B⟩)
              · rw [hPvars_eq, hvars_union] at huA_P
                rcases Finset.mem_union.mp huA_P with huAl | huAr
                · exact hkill uA j₀ huAl hj₀ (Or.inl ⟨huA, hj₀B⟩)
                · exact hkill i₀ uA hi₀ huAr (Or.inr ⟨huA, hi₀B⟩)
          -- With `β = 0`, `P = l.toMvPoly * r.toMvPoly`; apply IH to both `l` and `r`!
          have hP_mul : P = l.toMvPoly * r.toMvPoly := by
            simp [P, ROFExpr.toMvPoly, hβ_zero]
          have hl_sub : l.toMvPoly.vars ⊆ A ∪ B := by
            have : l.toMvPoly.vars ⊆ (ROFExpr.mul l r).toMvPoly.vars := by
              rw [hvars_union]; exact Finset.subset_union_left
            exact this.trans hsub
          have hr_sub : r.toMvPoly.vars ⊆ A ∪ B := by
            have : r.toMvPoly.vars ⊆ (ROFExpr.mul l r).toMvPoly.vars := by
              rw [hvars_union]; exact Finset.subset_union_right
            exact this.trans hsub
          have hl_split : l.toMvPoly = MvPolynomial.C (MvPolynomial.eval 0 l.toMvPoly)⁻¹ *
              restrictZeroOutsidePoly A l.toMvPoly * restrictZeroOutsidePoly B l.toMvPoly := by
            have h := ihl hl_ro hl_j 0 A B hdAB hl_sub (by simpa using hl0_ne) (by
              intro i hiA hiL j hjB hjL
              simp only [map_zero, add_zero] at hiL hjL ⊢
              have hiP : i ∈ P.vars := by
                rw [hPvars_eq, hvars_union]; exact Finset.mem_union_left _ hiL
              have hjP : j ∈ P.vars := by
                rw [hPvars_eq, hvars_union]; exact Finset.mem_union_left _ hjL
              obtain ⟨hpd_ne, hrat⟩ := hratio i hiA hiP j hjB hjP
              have hir : i ∉ r.toMvPoly.vars := Finset.disjoint_left.mp hdisj_mv hiL
              have hjr : j ∉ r.toMvPoly.vars := Finset.disjoint_left.mp hdisj_mv hjL
              have hpi : MvPolynomial.pderiv i P = MvPolynomial.pderiv i l.toMvPoly * r.toMvPoly := by
                rw [hP_mul, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hir, mul_zero,
                  add_zero]
              have hpj : MvPolynomial.pderiv j P = MvPolynomial.pderiv j l.toMvPoly * r.toMvPoly := by
                rw [hP_mul, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hjr, mul_zero,
                  add_zero]
              have hpij : MvPolynomial.pderiv j (MvPolynomial.pderiv i P) =
                  MvPolynomial.pderiv j (MvPolynomial.pderiv i l.toMvPoly) * r.toMvPoly := by
                rw [hpi, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hjr, mul_zero,
                  add_zero]
              rw [hpij] at hpd_ne hrat
              rw [hpi, hpj, hP_mul] at hrat
              refine ⟨left_ne_zero_of_mul hpd_ne, ?_⟩
              simp only [map_mul] at hrat
              have hmul : (MvPolynomial.eval 0 r.toMvPoly * MvPolynomial.eval 0 r.toMvPoly) *
                  (MvPolynomial.eval 0 (MvPolynomial.pderiv i l.toMvPoly) *
                    MvPolynomial.eval 0 (MvPolynomial.pderiv j l.toMvPoly)) =
                (MvPolynomial.eval 0 r.toMvPoly * MvPolynomial.eval 0 r.toMvPoly) *
                  (MvPolynomial.eval 0 l.toMvPoly *
                    MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i l.toMvPoly))) := by
                linear_combination hrat
              exact mul_left_cancel₀ (mul_ne_zero hr0_ne hr0_ne) hmul)
            simpa using h
          have hr_split : r.toMvPoly = MvPolynomial.C (MvPolynomial.eval 0 r.toMvPoly)⁻¹ *
              restrictZeroOutsidePoly A r.toMvPoly * restrictZeroOutsidePoly B r.toMvPoly := by
            have h := ihr hr_ro hr_j 0 A B hdAB hr_sub (by simpa using hr0_ne) (by
              intro i hiA hiR j hjB hjR
              simp only [map_zero, add_zero] at hiR hjR ⊢
              have hiP : i ∈ P.vars := by
                rw [hPvars_eq, hvars_union]; exact Finset.mem_union_right _ hiR
              have hjP : j ∈ P.vars := by
                rw [hPvars_eq, hvars_union]; exact Finset.mem_union_right _ hjR
              obtain ⟨hpd_ne, hrat⟩ := hratio i hiA hiP j hjB hjP
              have hil : i ∉ l.toMvPoly.vars := Finset.disjoint_right.mp hdisj_mv hiR
              have hjl : j ∉ l.toMvPoly.vars := Finset.disjoint_right.mp hdisj_mv hjR
              have hpi : MvPolynomial.pderiv i P = l.toMvPoly * MvPolynomial.pderiv i r.toMvPoly := by
                rw [hP_mul, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hil, zero_mul,
                  zero_add]
              have hpj : MvPolynomial.pderiv j P = l.toMvPoly * MvPolynomial.pderiv j r.toMvPoly := by
                rw [hP_mul, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hjl, zero_mul,
                  zero_add]
              have hpij : MvPolynomial.pderiv j (MvPolynomial.pderiv i P) =
                  l.toMvPoly * MvPolynomial.pderiv j (MvPolynomial.pderiv i r.toMvPoly) := by
                rw [hpi, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hjl, zero_mul,
                  zero_add]
              rw [hpij] at hpd_ne hrat
              rw [hpi, hpj, hP_mul] at hrat
              refine ⟨right_ne_zero_of_mul hpd_ne, ?_⟩
              simp only [map_mul] at hrat
              have hmul : (MvPolynomial.eval 0 l.toMvPoly * MvPolynomial.eval 0 l.toMvPoly) *
                  (MvPolynomial.eval 0 (MvPolynomial.pderiv i r.toMvPoly) *
                    MvPolynomial.eval 0 (MvPolynomial.pderiv j r.toMvPoly)) =
                (MvPolynomial.eval 0 l.toMvPoly * MvPolynomial.eval 0 l.toMvPoly) *
                  (MvPolynomial.eval 0 r.toMvPoly *
                    MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i r.toMvPoly))) := by
                linear_combination hrat
              exact mul_left_cancel₀ (mul_ne_zero hl0_ne hl0_ne) hmul)
            simpa using h
          rw [hP_mul, map_mul, map_mul, map_mul, mul_inv, map_mul]
          conv_lhs => rw [hl_split, hr_split]
          ring

/-- Every pair of nontrivial bipartitions `(A₁, B₁)` and `(A₂, B₂)` of the same set `V` shares
a crossing pair `(i, j)` that crosses BOTH bipartitions simultaneously. -/
theorem exists_common_crossing_pair {α : Type*} [DecidableEq α] {V A₁ B₁ A₂ B₂ : Finset α}
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) (hU₁ : A₁ ∪ B₁ = V)
    (hA₂ : A₂.Nonempty) (hB₂ : B₂.Nonempty) (hU₂ : A₂ ∪ B₂ = V) :
    ∃ i j : α,
      ((i ∈ A₁ ∧ j ∈ B₁) ∨ (j ∈ A₁ ∧ i ∈ B₁)) ∧
      ((i ∈ A₂ ∧ j ∈ B₂) ∨ (j ∈ A₂ ∧ i ∈ B₂)) := by
  by_cases h1 : (A₁ ∩ A₂).Nonempty ∧ (B₁ ∩ B₂).Nonempty
  · rcases h1 with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, Or.inl ⟨(Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hj).1⟩,
      Or.inl ⟨(Finset.mem_inter.mp hi).2, (Finset.mem_inter.mp hj).2⟩⟩
  by_cases h2 : (A₁ ∩ B₂).Nonempty ∧ (B₁ ∩ A₂).Nonempty
  · rcases h2 with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, Or.inl ⟨(Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hj).1⟩,
      Or.inr ⟨(Finset.mem_inter.mp hj).2, (Finset.mem_inter.mp hi).2⟩⟩
  exfalso
  rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h1 h2
  rcases h1 with hAA | hBB <;> rcases h2 with hAB | hBA
  · rcases hA₁ with ⟨x, hx⟩
    have hxV : x ∈ A₂ ∪ B₂ := hU₂ ▸ hU₁ ▸ Finset.mem_union_left B₁ hx
    rcases Finset.mem_union.mp hxV with hxA₂ | hxB₂
    · have : x ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hx, hxA₂⟩
      rw [hAA] at this; simp at this
    · have : x ∈ A₁ ∩ B₂ := Finset.mem_inter.mpr ⟨hx, hxB₂⟩
      rw [hAB] at this; simp at this
  · rcases hA₂ with ⟨x, hx⟩
    have hxV : x ∈ A₁ ∪ B₁ := hU₁ ▸ hU₂ ▸ Finset.mem_union_left B₂ hx
    rcases Finset.mem_union.mp hxV with hxA₁ | hxB₁
    · have : x ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hxA₁, hx⟩
      rw [hAA] at this; simp at this
    · have : x ∈ B₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hxB₁, hx⟩
      rw [hBA] at this; simp at this
  · rcases hB₂ with ⟨x, hx⟩
    have hxV : x ∈ A₁ ∪ B₁ := hU₁ ▸ hU₂ ▸ Finset.mem_union_right A₂ hx
    rcases Finset.mem_union.mp hxV with hxA₁ | hxB₁
    · have : x ∈ A₁ ∩ B₂ := Finset.mem_inter.mpr ⟨hxA₁, hx⟩
      rw [hAB] at this; simp at this
    · have : x ∈ B₁ ∩ B₂ := Finset.mem_inter.mpr ⟨hxB₁, hx⟩
      rw [hBB] at this; simp at this
  · rcases hB₁ with ⟨x, hx⟩
    have hxV : x ∈ A₂ ∪ B₂ := hU₂ ▸ hU₁ ▸ Finset.mem_union_right A₁ hx
    rcases Finset.mem_union.mp hxV with hxA₂ | hxB₂
    · have : x ∈ B₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hx, hxA₂⟩
      rw [hBA] at this; simp at this
    · have : x ∈ B₁ ∩ B₂ := Finset.mem_inter.mpr ⟨hx, hxB₂⟩
      rw [hBB] at this; simp at this

/-- Predicate asserting that `P` admits a nontrivial additive top-gate cut `(A, B)`. -/
def HasTopAddCut {F α : Type*} [CommRing F] [DecidableEq α] (P : MvPolynomial α F) : Prop :=
  ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = P.vars ∧
    ∀ i ∈ A, ∀ j ∈ B, MvPolynomial.pderiv j (MvPolynomial.pderiv i P) = 0

/-- Predicate asserting that `P` admits a nontrivial multiplicative ratio cut with parameter `val`. -/
def HasTopMulCut {F α : Type*} [CommRing F] [DecidableEq α] (P : MvPolynomial α F) (val : F) :
    Prop :=
  val ≠ 0 ∧ ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = P.vars ∧
    ∀ i ∈ A, ∀ j ∈ B,
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ≠ 0 ∧
      MvPolynomial.eval 0 (MvPolynomial.pderiv i P) *
        MvPolynomial.eval 0 (MvPolynomial.pderiv j P) =
        val * MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))

/-- **Canonical Top-Gate Dichotomy (`sv15_rof_top_gate_dichotomy`):**
Every `0`-justified read-once expression `e` over a field `F` with `2 ≤ e.toMvPoly.vars.card`
satisfies **exactly one** of:
1. `HasTopAddCut e.toMvPoly` (disconnected Hessian interaction graph `svInteraction`), OR
2. `¬ HasTopAddCut e.toMvPoly ∧ ∃! val : F, HasTopMulCut e.toMvPoly val` (connected Hessian
   interaction graph with a **unique** nonzero ratio parameter `val`, uniquely determining the
   top additive offset `c = e.eval 0 - val`). -/
theorem sv15_rof_top_gate_dichotomy {F α : Type*} [Field F] [DecidableEq α] :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → e.IsZeroJustified →
      2 ≤ e.toMvPoly.vars.card →
      (HasTopAddCut e.toMvPoly ∧ ∀ val : F, ¬ HasTopMulCut e.toMvPoly val) ∨
      (¬ HasTopAddCut e.toMvPoly ∧ ∃! val : F, HasTopMulCut e.toMvPoly val) := by
  -- Helper proving mutual exclusion + uniqueness of `val` once a witness for `HasTopMulCut` exists.
  have hmul_excl : ∀ {P : MvPolynomial α F} {val : F},
      (∀ i j, MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ≠ 0 →
        MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) ≠ 0) →
      HasTopMulCut P val →
      ¬ HasTopAddCut P ∧ ∀ val' : F, HasTopMulCut P val' → val' = val := by
    intro P val hev0 ⟨hval_ne, A, B, hA, hB, hdAB, hUAB, hAB⟩
    constructor
    · rintro ⟨A', B', hA', hB', _, hU', h0⟩
      obtain ⟨i, j, h1, h2⟩ := exists_common_crossing_pair hA hB hUAB hA' hB' hU'
      have hne : MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ≠ 0 := by
        rcases h1 with ⟨hiA, hjB⟩ | ⟨hjA, hiB⟩
        · exact (hAB i hiA j hjB).1
        · rw [pderiv_comm]; exact (hAB j hjA i hiB).1
      have heq0 : MvPolynomial.pderiv j (MvPolynomial.pderiv i P) = 0 := by
        rcases h2 with ⟨hiA', hjB'⟩ | ⟨hjA', hiB'⟩
        · exact h0 i hiA' j hjB'
        · rw [pderiv_comm]; exact h0 j hjA' i hiB'
      exact hne heq0
    · rintro val' ⟨_, A', B', hA', hB', _, hU', hAB'⟩
      obtain ⟨i, j, h1, h2⟩ := exists_common_crossing_pair hA hB hUAB hA' hB' hU'
      have hne : MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ≠ 0 := by
        rcases h1 with ⟨hiA, hjB⟩ | ⟨hjA, hiB⟩
        · exact (hAB i hiA j hjB).1
        · rw [pderiv_comm]; exact (hAB j hjA i hiB).1
      have hrat1 : MvPolynomial.eval 0 (MvPolynomial.pderiv i P) *
          MvPolynomial.eval 0 (MvPolynomial.pderiv j P) =
          val * MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
        rcases h1 with ⟨hiA, hjB⟩ | ⟨hjA, hiB⟩
        · exact (hAB i hiA j hjB).2
        · rw [mul_comm, pderiv_comm]; exact (hAB j hjA i hiB).2
      have hrat2 : MvPolynomial.eval 0 (MvPolynomial.pderiv i P) *
          MvPolynomial.eval 0 (MvPolynomial.pderiv j P) =
          val' * MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
        rcases h2 with ⟨hiA', hjB'⟩ | ⟨hjA', hiB'⟩
        · exact (hAB' i hiA' j hjB').2
        · rw [mul_comm, pderiv_comm]; exact (hAB' j hjA' i hiB').2
      exact mul_right_cancel₀ (hev0 i j hne) (hrat2.symm.trans hrat1)
  -- Main structural induction on `e`.
  intro e
  induction e with
  | const c =>
      intro _ _ h2; simp [ROFExpr.toMvPoly] at h2
  | affine a u b =>
      intro _ _ h2
      have h1 : (ROFExpr.affine a u b).toMvPoly.vars.card ≤ 1 := by
        calc (ROFExpr.affine a u b).toMvPoly.vars.card
            ≤ (ROFExpr.affine a u b).vars.card := Finset.card_le_card (ROFExpr.vars_toMvPoly_subset _)
          _ = 1 := by simp [ROFExpr.vars]
      omega
  | add l r ihl ihr =>
      rintro ⟨hd_lr, hl_ro, hr_ro⟩ ⟨hroot_j, hl_j, hr_j⟩ h2
      have hdisj_mv : Disjoint l.toMvPoly.vars r.toMvPoly.vars :=
        hd_lr.mono (ROFExpr.vars_toMvPoly_subset l) (ROFExpr.vars_toMvPoly_subset r)
      have hvars_union : (ROFExpr.add l r).toMvPoly.vars = l.toMvPoly.vars ∪ r.toMvPoly.vars := by
        simp only [ROFExpr.toMvPoly]
        exact MvPolynomial.vars_add_of_disjoint hdisj_mv
      have hev0_e : ∀ i j,
          MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.add l r).toMvPoly) ≠ 0 →
          MvPolynomial.eval 0
            (MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.add l r).toMvPoly)) ≠ 0 :=
        fun i j =>
          (eval_zero_pderiv_pderiv_ne_zero_iff (Φ := ⟨ROFExpr.add l r, ⟨hd_lr, hl_ro, hr_ro⟩⟩)
            ⟨hroot_j, hl_j, hr_j⟩ i j).mpr
      rcases Finset.eq_empty_or_nonempty l.toMvPoly.vars with hlE | hlNE
      · have hlC := ROFExpr.toMvPoly_eq_C_of_vars_empty hlE
        have hvars_r : (ROFExpr.add l r).toMvPoly.vars = r.toMvPoly.vars := by
          rw [hvars_union, hlE, Finset.empty_union]
        have hpd_eq : ∀ i, MvPolynomial.pderiv i (ROFExpr.add l r).toMvPoly =
            MvPolynomial.pderiv i r.toMvPoly := fun i => by
          simp [ROFExpr.toMvPoly, hlC]
        have hadd_iff : HasTopAddCut (ROFExpr.add l r).toMvPoly ↔ HasTopAddCut r.toMvPoly := by
          simp only [HasTopAddCut, hvars_r, hpd_eq]
        have hmul_iff : ∀ val, HasTopMulCut (ROFExpr.add l r).toMvPoly val ↔
            HasTopMulCut r.toMvPoly val := fun val => by
          simp only [HasTopMulCut, hvars_r, hpd_eq]
        rcases ihr hr_ro hr_j (by rwa [← hvars_r]) with ⟨hA, hnoM⟩ | ⟨hnoA, val, hM, huniq⟩
        · exact Or.inl ⟨hadd_iff.mpr hA, fun val hv => hnoM val ((hmul_iff val).mp hv)⟩
        · exact Or.inr ⟨fun h => hnoA (hadd_iff.mp h),
            val, (hmul_iff val).mpr hM, fun val' hv' => huniq val' ((hmul_iff val').mp hv')⟩
      · rcases Finset.eq_empty_or_nonempty r.toMvPoly.vars with hrE | hrNE
        · have hrC := ROFExpr.toMvPoly_eq_C_of_vars_empty hrE
          have hvars_l : (ROFExpr.add l r).toMvPoly.vars = l.toMvPoly.vars := by
            rw [hvars_union, hrE, Finset.union_empty]
          have hpd_eq : ∀ i, MvPolynomial.pderiv i (ROFExpr.add l r).toMvPoly =
              MvPolynomial.pderiv i l.toMvPoly := fun i => by
            simp [ROFExpr.toMvPoly, hrC]
          have hadd_iff : HasTopAddCut (ROFExpr.add l r).toMvPoly ↔ HasTopAddCut l.toMvPoly := by
            simp only [HasTopAddCut, hvars_l, hpd_eq]
          have hmul_iff : ∀ val, HasTopMulCut (ROFExpr.add l r).toMvPoly val ↔
              HasTopMulCut l.toMvPoly val := fun val => by
            simp only [HasTopMulCut, hvars_l, hpd_eq]
          rcases ihl hl_ro hl_j (by rwa [← hvars_l]) with ⟨hA, hnoM⟩ | ⟨hnoA, val, hM, huniq⟩
          · exact Or.inl ⟨hadd_iff.mpr hA, fun val hv => hnoM val ((hmul_iff val).mp hv)⟩
          · exact Or.inr ⟨fun h => hnoA (hadd_iff.mp h),
              val, (hmul_iff val).mpr hM, fun val' hv' => huniq val' ((hmul_iff val').mp hv')⟩
        · left
          have hAdd : HasTopAddCut (ROFExpr.add l r).toMvPoly :=
            ⟨l.toMvPoly.vars, r.toMvPoly.vars, hlNE, hrNE, hdisj_mv, hvars_union.symm,
              fun i hi j hj => pderiv_pderiv_add_eq_zero hd_lr
                (ROFExpr.vars_toMvPoly_subset l hi) (ROFExpr.vars_toMvPoly_subset r hj)⟩
          exact ⟨hAdd, fun val hM => (hmul_excl hev0_e hM).1 hAdd⟩
  | mul l r ihl ihr =>
      rintro ⟨hd_lr, hl_ro, hr_ro⟩ ⟨hroot_j, hl_j, hr_j⟩ h2
      have hmul_ne : (ROFExpr.mul l r).toMvPoly ≠ 0 := by
        intro h0; rw [h0] at h2; simp at h2
      have hl_ne : l.toMvPoly ≠ 0 := left_ne_zero_of_mul hmul_ne
      have hr_ne : r.toMvPoly ≠ 0 := right_ne_zero_of_mul hmul_ne
      have hml_mul := ROFExpr.isMultilinear_toMvPoly (e := ROFExpr.mul l r) ⟨hd_lr, hl_ro, hr_ro⟩
      have hdisj_mv : Disjoint l.toMvPoly.vars r.toMvPoly.vars :=
        hd_lr.mono (ROFExpr.vars_toMvPoly_subset l) (ROFExpr.vars_toMvPoly_subset r)
      have hvars_union : (ROFExpr.mul l r).toMvPoly.vars = l.toMvPoly.vars ∪ r.toMvPoly.vars := by
        refine Finset.Subset.antisymm (MvPolynomial.vars_mul _ _) ?_
        intro v hv
        rw [mem_vars_iff_pderiv_ne_zero hml_mul v, ROFExpr.toMvPoly, MvPolynomial.pderiv_mul]
        rcases Finset.mem_union.mp hv with hvl | hvr
        · have hnr : v ∉ r.toMvPoly.vars := Finset.disjoint_left.mp hdisj_mv hvl
          rw [pderiv_eq_zero_of_notMem_vars hnr, mul_zero, add_zero]
          exact mul_ne_zero ((mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hl_ro) v).mp hvl)
            hr_ne
        · have hnl : v ∉ l.toMvPoly.vars := Finset.disjoint_right.mp hdisj_mv hvr
          rw [pderiv_eq_zero_of_notMem_vars hnl, zero_mul, zero_add]
          exact mul_ne_zero hl_ne
            ((mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hr_ro) v).mp hvr)
      have hev0_e : ∀ i j,
          MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly) ≠ 0 →
          MvPolynomial.eval 0
            (MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly)) ≠ 0 :=
        fun i j =>
          (eval_zero_pderiv_pderiv_ne_zero_iff (Φ := ⟨ROFExpr.mul l r, ⟨hd_lr, hl_ro, hr_ro⟩⟩)
            ⟨hroot_j, hl_j, hr_j⟩ i j).mpr
      rcases Finset.eq_empty_or_nonempty l.toMvPoly.vars with hlE | hlNE
      · let c₀ : F := l.eval 0
        have hlC : l.toMvPoly = MvPolynomial.C c₀ := ROFExpr.toMvPoly_eq_C_of_vars_empty hlE
        have hc₀ : c₀ ≠ 0 := fun h0 => hl_ne (by rw [hlC, h0, map_zero])
        have hvars_r : (ROFExpr.mul l r).toMvPoly.vars = r.toMvPoly.vars := by
          rw [hvars_union, hlE, Finset.empty_union]
        have hpd_eq : ∀ i, MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly =
            MvPolynomial.C c₀ * MvPolynomial.pderiv i r.toMvPoly := fun i => by
          rw [ROFExpr.toMvPoly, hlC, MvPolynomial.pderiv_C_mul]
        have hpd2_eq : ∀ i j, MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly) =
            MvPolynomial.C c₀ * MvPolynomial.pderiv j (MvPolynomial.pderiv i r.toMvPoly) := fun i j => by
          rw [hpd_eq, MvPolynomial.pderiv_C_mul]
        have hC_ne : (MvPolynomial.C c₀ : MvPolynomial α F) ≠ 0 := by
          intro h0; exact hc₀ (MvPolynomial.C_injective α F (by simpa using h0))
        have hadd_iff : HasTopAddCut (ROFExpr.mul l r).toMvPoly ↔ HasTopAddCut r.toMvPoly := by
          simp only [HasTopAddCut, hvars_r, hpd2_eq, mul_eq_zero, hC_ne, false_or]
        have hmul_iff : ∀ val, HasTopMulCut (ROFExpr.mul l r).toMvPoly (c₀ * val) ↔
            HasTopMulCut r.toMvPoly val := by
          intro val
          constructor
          · rintro ⟨hcv, A, B, hA, hB, hdAB, hU, hAB⟩
            refine ⟨right_ne_zero_of_mul hcv, A, B, hA, hB, hdAB, hvars_r ▸ hU, fun i hi j hj => ?_⟩
            obtain ⟨hne, hrat⟩ := hAB i hi j hj
            rw [hpd2_eq] at hne hrat
            rw [hpd_eq, hpd_eq] at hrat
            refine ⟨right_ne_zero_of_mul hne, ?_⟩
            simp only [map_mul, MvPolynomial.eval_C] at hrat
            have hmul : (c₀ * c₀) * (MvPolynomial.eval 0 (MvPolynomial.pderiv i r.toMvPoly) *
                MvPolynomial.eval 0 (MvPolynomial.pderiv j r.toMvPoly)) =
              (c₀ * c₀) * (val *
                MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i r.toMvPoly))) := by
              linear_combination hrat
            exact mul_left_cancel₀ (mul_ne_zero hc₀ hc₀) hmul
          · rintro ⟨hv, A, B, hA, hB, hdAB, hU, hAB⟩
            refine ⟨mul_ne_zero hc₀ hv, A, B, hA, hB, hdAB, hvars_r.symm ▸ hU, fun i hi j hj => ?_⟩
            obtain ⟨hne, hrat⟩ := hAB i hi j hj
            rw [hpd2_eq, hpd_eq, hpd_eq]
            refine ⟨mul_ne_zero hC_ne hne, ?_⟩
            simp only [map_mul, MvPolynomial.eval_C]
            linear_combination (c₀ * c₀) * hrat
        rcases ihr hr_ro hr_j (by rwa [← hvars_r]) with ⟨hA, hnoM⟩ | ⟨hnoA, val, hM, huniq⟩
        · refine Or.inl ⟨hadd_iff.mpr hA, fun val' hv' => ?_⟩
          have h := (hmul_iff (c₀⁻¹ * val')).mp (by rwa [mul_inv_cancel_left₀ hc₀])
          exact hnoM _ h
        · refine Or.inr ⟨fun h => hnoA (hadd_iff.mp h), c₀ * val, (hmul_iff val).mpr hM,
            fun val' hv' => ?_⟩
          have h := huniq (c₀⁻¹ * val') ((hmul_iff (c₀⁻¹ * val')).mp (by rwa [mul_inv_cancel_left₀ hc₀]))
          calc val' = c₀ * (c₀⁻¹ * val') := (mul_inv_cancel_left₀ hc₀ val').symm
            _ = c₀ * val := by rw [h]
      · rcases Finset.eq_empty_or_nonempty r.toMvPoly.vars with hrE | hrNE
        · let c₀ : F := r.eval 0
          have hrC : r.toMvPoly = MvPolynomial.C c₀ := ROFExpr.toMvPoly_eq_C_of_vars_empty hrE
          have hc₀ : c₀ ≠ 0 := fun h0 => hr_ne (by rw [hrC, h0, map_zero])
          have hvars_l : (ROFExpr.mul l r).toMvPoly.vars = l.toMvPoly.vars := by
            rw [hvars_union, hrE, Finset.union_empty]
          have hpd_eq : ∀ i, MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly =
              MvPolynomial.C c₀ * MvPolynomial.pderiv i l.toMvPoly := fun i => by
            rw [ROFExpr.toMvPoly, hrC, mul_comm, MvPolynomial.pderiv_C_mul]
          have hpd2_eq : ∀ i j, MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly) =
              MvPolynomial.C c₀ * MvPolynomial.pderiv j (MvPolynomial.pderiv i l.toMvPoly) := fun i j => by
            rw [hpd_eq, MvPolynomial.pderiv_C_mul]
          have hC_ne : (MvPolynomial.C c₀ : MvPolynomial α F) ≠ 0 := by
            intro h0; exact hc₀ (MvPolynomial.C_injective α F (by simpa using h0))
          have hadd_iff : HasTopAddCut (ROFExpr.mul l r).toMvPoly ↔ HasTopAddCut l.toMvPoly := by
            simp only [HasTopAddCut, hvars_l, hpd2_eq, mul_eq_zero, hC_ne, false_or]
          have hmul_iff : ∀ val, HasTopMulCut (ROFExpr.mul l r).toMvPoly (c₀ * val) ↔
              HasTopMulCut l.toMvPoly val := by
            intro val
            constructor
            · rintro ⟨hcv, A, B, hA, hB, hdAB, hU, hAB⟩
              refine ⟨right_ne_zero_of_mul hcv, A, B, hA, hB, hdAB, hvars_l ▸ hU, fun i hi j hj => ?_⟩
              obtain ⟨hne, hrat⟩ := hAB i hi j hj
              rw [hpd2_eq] at hne hrat
              rw [hpd_eq, hpd_eq] at hrat
              refine ⟨right_ne_zero_of_mul hne, ?_⟩
              simp only [map_mul, MvPolynomial.eval_C] at hrat
              have hmul : (c₀ * c₀) * (MvPolynomial.eval 0 (MvPolynomial.pderiv i l.toMvPoly) *
                  MvPolynomial.eval 0 (MvPolynomial.pderiv j l.toMvPoly)) =
                (c₀ * c₀) * (val *
                  MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i l.toMvPoly))) := by
                linear_combination hrat
              exact mul_left_cancel₀ (mul_ne_zero hc₀ hc₀) hmul
            · rintro ⟨hv, A, B, hA, hB, hdAB, hU, hAB⟩
              refine ⟨mul_ne_zero hc₀ hv, A, B, hA, hB, hdAB, hvars_l.symm ▸ hU, fun i hi j hj => ?_⟩
              obtain ⟨hne, hrat⟩ := hAB i hi j hj
              rw [hpd2_eq, hpd_eq, hpd_eq]
              refine ⟨mul_ne_zero hC_ne hne, ?_⟩
              simp only [map_mul, MvPolynomial.eval_C]
              linear_combination (c₀ * c₀) * hrat
          rcases ihl hl_ro hl_j (by rwa [← hvars_l]) with ⟨hA, hnoM⟩ | ⟨hnoA, val, hM, huniq⟩
          · refine Or.inl ⟨hadd_iff.mpr hA, fun val' hv' => ?_⟩
            have h := (hmul_iff (c₀⁻¹ * val')).mp (by rwa [mul_inv_cancel_left₀ hc₀])
            exact hnoM _ h
          · refine Or.inr ⟨fun h => hnoA (hadd_iff.mp h), c₀ * val, (hmul_iff val).mpr hM,
              fun val' hv' => ?_⟩
            have h := huniq (c₀⁻¹ * val') ((hmul_iff (c₀⁻¹ * val')).mp (by rwa [mul_inv_cancel_left₀ hc₀]))
            calc val' = c₀ * (c₀⁻¹ * val') := (mul_inv_cancel_left₀ hc₀ val').symm
              _ = c₀ * val := by rw [h]
        · -- Both `l.toMvPoly.vars` and `r.toMvPoly.vars` are nonempty: `HasTopMulCut` holds with
          -- `val = l.eval 0 * r.eval 0`!
          right
          let val : F := MvPolynomial.eval 0 l.toMvPoly * MvPolynomial.eval 0 r.toMvPoly
          have hl0_ne : MvPolynomial.eval 0 l.toMvPoly ≠ 0 := by
            rw [ROFExpr.eval_toMvPoly]
            exact ROFExpr.eval_zero_ne_zero_of_isZeroJustified hl_j hl_ne
          have hr0_ne : MvPolynomial.eval 0 r.toMvPoly ≠ 0 := by
            rw [ROFExpr.eval_toMvPoly]
            exact ROFExpr.eval_zero_ne_zero_of_isZeroJustified hr_j hr_ne
          have hM : HasTopMulCut (ROFExpr.mul l r).toMvPoly val := by
            refine ⟨mul_ne_zero hl0_ne hr0_ne, l.toMvPoly.vars, r.toMvPoly.vars, hlNE, hrNE,
              hdisj_mv, hvars_union.symm, fun i hi j hj => ?_⟩
            have hiM : i ∈ (ROFExpr.mul l r).toMvPoly.vars := by
              rw [hvars_union]; exact Finset.mem_union_left _ hi
            have hjM : j ∈ (ROFExpr.mul l r).toMvPoly.vars := by
              rw [hvars_union]; exact Finset.mem_union_right _ hj
            have hne := ((sv15_rof_hessian_criterion hd_lr hl_ro hr_ro
              (ROFExpr.vars_toMvPoly_subset l hi) (ROFExpr.vars_toMvPoly_subset r hj)).2 hiM hjM).1
            refine ⟨hne, ?_⟩
            have hir : i ∉ r.toMvPoly.vars := Finset.disjoint_left.mp hdisj_mv hi
            have hjl : j ∉ l.toMvPoly.vars := Finset.disjoint_right.mp hdisj_mv hj
            have hpi : MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly =
                MvPolynomial.pderiv i l.toMvPoly * r.toMvPoly := by
              rw [ROFExpr.toMvPoly, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hir,
                mul_zero, add_zero]
            have hpj : MvPolynomial.pderiv j (ROFExpr.mul l r).toMvPoly =
                l.toMvPoly * MvPolynomial.pderiv j r.toMvPoly := by
              rw [ROFExpr.toMvPoly, MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hjl,
                zero_mul, zero_add]
            have hpij := pderiv_pderiv_mul_eq hd_lr (ROFExpr.vars_toMvPoly_subset l hi)
              (ROFExpr.vars_toMvPoly_subset r hj)
            rw [hpij, hpi, hpj]
            simp only [map_mul, val]
            ring
          obtain ⟨hnoA, huniq⟩ := hmul_excl hev0_e hM
          exact ⟨hnoA, val, hM, huniq⟩

/-- Helper: if two polynomials agree on all subsets `S` of size `≤ 2`, then they have the same
value at `0`, same first partial derivatives at `0`, and same mixed second partial derivatives at
`0`. -/
theorem weight2_restrictions_agree_derivs {F α : Type*} [CommRing F] [DecidableEq α]
    {P₁ P₂ : MvPolynomial α F}
    (hagree : ∀ S : Finset α, S.card ≤ 2 →
      restrictZeroOutsidePoly S P₁ = restrictZeroOutsidePoly S P₂) :
    MvPolynomial.eval 0 P₁ = MvPolynomial.eval 0 P₂ ∧
    (∀ i : α, MvPolynomial.eval 0 (MvPolynomial.pderiv i P₁) =
      MvPolynomial.eval 0 (MvPolynomial.pderiv i P₂)) ∧
    (∀ i j : α, i ≠ j →
      MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P₁)) =
        MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P₂))) := by
  have hev0 : MvPolynomial.eval 0 P₁ = MvPolynomial.eval 0 P₂ := by
    have h0 := congrArg (MvPolynomial.eval (0 : α → F)) (hagree ∅ (by simp))
    rw [eval_restrictZeroOutsidePoly, eval_restrictZeroOutsidePoly] at h0
    have hz : (fun _ : α => (0 : F)) = (0 : α → F) := rfl
    simpa [hz] using h0
  have hev1 : ∀ i : α, MvPolynomial.eval 0 (MvPolynomial.pderiv i P₁) =
      MvPolynomial.eval 0 (MvPolynomial.pderiv i P₂) := by
    intro i
    have h1 := congrArg (fun Q => MvPolynomial.eval 0 (MvPolynomial.pderiv i Q))
      (hagree {i} (by simp))
    rw [pderiv_restrictZeroOutsidePoly_of_mem (Finset.mem_singleton_self i),
      pderiv_restrictZeroOutsidePoly_of_mem (Finset.mem_singleton_self i),
      eval_restrictZeroOutsidePoly, eval_restrictZeroOutsidePoly] at h1
    have hz : (fun j : α => if j ∈ ({i} : Finset α) then (0 : α → F) j else 0) = (0 : α → F) := by
      funext j; split_ifs <;> rfl
    simpa [hz] using h1
  have hev2 : ∀ i j : α, i ≠ j →
      MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P₁)) =
        MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P₂)) := by
    intro i j _
    have hcard : ({i, j} : Finset α).card ≤ 2 := Finset.card_le_two
    have hi : i ∈ ({i, j} : Finset α) := by simp
    have hj : j ∈ ({i, j} : Finset α) := by simp
    have h2 := congrArg (fun Q => MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)))
      (hagree {i, j} hcard)
    rw [pderiv_restrictZeroOutsidePoly_of_mem hi, pderiv_restrictZeroOutsidePoly_of_mem hi,
      pderiv_restrictZeroOutsidePoly_of_mem hj, pderiv_restrictZeroOutsidePoly_of_mem hj,
      eval_restrictZeroOutsidePoly, eval_restrictZeroOutsidePoly] at h2
    have hz : (fun u : α => if u ∈ ({i, j} : Finset α) then (0 : α → F) u else 0) = (0 : α → F) := by
      funext u; split_ifs <;> rfl
    simpa [hz] using h2
  exact ⟨hev0, hev1, hev2⟩

/-- **Sharp `k = 2` Weight-`≤ 2` Uniqueness for `0`-Justified ROFs (`sv15_two_zeroJustified_weight2_eq`):**
Over ANY field `F`, if `Φ₁, Φ₂ : ROF F α` are `0`-justified read-once formulas whose restrictions to
all subsets `S` of size `S.card ≤ 2` coincide, then `Φ₁.toMvPoly = Φ₂.toMvPoly`. -/
theorem sv15_two_zeroJustified_weight2_eq {F α : Type*} [Field F] [DecidableEq α]
    (Φ₁ Φ₂ : ROF F α) (h₁ : Φ₁.IsZeroJustified) (h₂ : Φ₂.IsZeroJustified)
    (hagree : ∀ S : Finset α, S.card ≤ 2 →
      restrictZeroOutsidePoly S Φ₁.toMvPoly = restrictZeroOutsidePoly S Φ₂.toMvPoly) :
    Φ₁.toMvPoly = Φ₂.toMvPoly := by
  -- Strong induction on `n = Φ₁.toMvPoly.vars.card`.
  have hstrong : ∀ (m : Nat) (Ψ₁ Ψ₂ : ROF F α),
      Ψ₁.toMvPoly.vars.card ≤ m →
      Ψ₁.IsZeroJustified → Ψ₂.IsZeroJustified →
      (∀ S : Finset α, S.card ≤ 2 →
        restrictZeroOutsidePoly S Ψ₁.toMvPoly = restrictZeroOutsidePoly S Ψ₂.toMvPoly) →
      Ψ₁.toMvPoly = Ψ₂.toMvPoly := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro Ψ₁ Ψ₂ hcard hΨ₁ hΨ₂ hag
        -- First, `Ψ₁` and `Ψ₂` have the exact same essential variable set `V`.
        have hvars_eq : Ψ₁.toMvPoly.vars = Ψ₂.toMvPoly.vars := by
          have hv1 := (sv15_zeroJustified_iff_var_preserved (isMultilinear_evalROF Ψ₁)).mp
            (fun i hi => (sv15_rof_essential_var_witness hΨ₁ hi).2.1)
          have hv2 := (sv15_zeroJustified_iff_var_preserved (isMultilinear_evalROF Ψ₂)).mp
            (fun i hi => (sv15_rof_essential_var_witness hΨ₂ hi).2.1)
          ext i
          have h1 := congrArg MvPolynomial.vars (hag {i} (by simp))
          rw [hv1 {i}, hv2 {i}] at h1
          constructor
          · intro hi
            have hm : i ∈ Ψ₁.toMvPoly.vars ∩ {i} := Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩
            rw [h1] at hm
            exact (Finset.mem_inter.mp hm).1
          · intro hi
            have hm : i ∈ Ψ₂.toMvPoly.vars ∩ {i} := Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩
            rw [← h1] at hm
            exact (Finset.mem_inter.mp hm).1
        -- Base case: `|V| ≤ 2`.
        by_cases hle2 : Ψ₁.toMvPoly.vars.card ≤ 2
        · have h1 := restrictZeroOutsidePoly_eq_self_of_vars_subset
            (S := Ψ₁.toMvPoly.vars) (P := Ψ₁.toMvPoly) (Finset.Subset.refl _)
          have h2 := restrictZeroOutsidePoly_eq_self_of_vars_subset
            (S := Ψ₁.toMvPoly.vars) (P := Ψ₂.toMvPoly) (by rw [hvars_eq])
          rw [← h1, ← h2]
          exact hag Ψ₁.toMvPoly.vars hle2
        -- Inductive step: `|V| ≥ 3` (hence `2 ≤ |V|`).
        have hge2 : 2 ≤ Ψ₁.toMvPoly.vars.card := by omega
        obtain ⟨hev0, hev1, hev2⟩ := weight2_restrictions_agree_derivs hag
        -- Helper: applying the strong IH to any proper subset `A ⊊ V`.
        have hrec_sub : ∀ {A : Finset α}, A ⊆ Ψ₁.toMvPoly.vars → A.card < Ψ₁.toMvPoly.vars.card →
            restrictZeroOutsidePoly A Ψ₁.toMvPoly = restrictZeroOutsidePoly A Ψ₂.toMvPoly := by
          intro A hAsub hAlt
          let Ψ₁A := Ψ₁.restrictZeroOutside A
          let Ψ₂A := Ψ₂.restrictZeroOutside A
          have h1A : Ψ₁A.toMvPoly = restrictZeroOutsidePoly A Ψ₁.toMvPoly := ROF.toMvPoly_subst _ Ψ₁
          have h2A : Ψ₂A.toMvPoly = restrictZeroOutsidePoly A Ψ₂.toMvPoly := ROF.toMvPoly_subst _ Ψ₂
          rw [← h1A, ← h2A]
          have hcardA : Ψ₁A.toMvPoly.vars.card ≤ A.card := by
            rw [h1A]
            exact Finset.card_le_card ((vars_restrictZeroOutsidePoly_subset A _).trans Finset.inter_subset_right)
          refine ih A.card (lt_of_lt_of_le hAlt hcard) Ψ₁A Ψ₂A hcardA
            (ROF.isZeroJustified_restrictZeroOutside A hΨ₁)
            (ROF.isZeroJustified_restrictZeroOutside A hΨ₂) fun S hS => ?_
          rw [h1A, h2A]
          -- Note `restrictZeroOutsidePoly S (restrictZeroOutsidePoly A P) = restrictZeroOutsidePoly (S ∩ A) P`.
          have hinter : ∀ P : MvPolynomial α F,
              restrictZeroOutsidePoly S (restrictZeroOutsidePoly A P) =
                restrictZeroOutsidePoly (S ∩ A) P := by
            intro P
            ext μ
            rw [coeff_restrictZeroOutsidePoly, coeff_restrictZeroOutsidePoly,
              coeff_restrictZeroOutsidePoly]
            by_cases h1 : μ.support ⊆ S
            · by_cases h2 : μ.support ⊆ A
              · have h3 : μ.support ⊆ S ∩ A := Finset.subset_inter h1 h2
                simp [h1, h2, h3]
              · have h3 : ¬ μ.support ⊆ S ∩ A := fun h => h2 (h.trans Finset.inter_subset_right)
                simp [h1, h2, h3]
            · have h3 : ¬ μ.support ⊆ S ∩ A := fun h => h1 (h.trans Finset.inter_subset_left)
              simp [h1, h3]
          rw [hinter, hinter]
          exact hag (S ∩ A) ((Finset.card_le_card Finset.inter_subset_left).trans hS)
        -- Apply the top-gate dichotomy to `Ψ₁`!
        rcases sv15_rof_top_gate_dichotomy Ψ₁.readOnce hΨ₁ hge2 with ⟨hTopAdd, _⟩ | ⟨_, val, hTopMul, _⟩
        · -- Case A: `Ψ₁` has a `TopAdd` cut `(A, B)`.
          change HasTopAddCut Ψ₁.toMvPoly at hTopAdd
          rcases hTopAdd with ⟨A, B, hA, hB, hdAB, hUAB, hAB0⟩
          have hAsub : A ⊆ Ψ₁.toMvPoly.vars := by rw [← hUAB]; exact Finset.subset_union_left
          have hBsub : B ⊆ Ψ₁.toMvPoly.vars := by rw [← hUAB]; exact Finset.subset_union_right
          have hcard_sum : A.card + B.card = Ψ₁.toMvPoly.vars.card := by
            rw [← Finset.card_union_of_disjoint hdAB, hUAB]
          have hAlt : A.card < Ψ₁.toMvPoly.vars.card := by
            have := Finset.card_pos.mpr hB; omega
          have hBlt : B.card < Ψ₁.toMvPoly.vars.card := by
            have := Finset.card_pos.mpr hA; omega
          have hAB0_2 : ∀ i ∈ A, ∀ j ∈ B,
              MvPolynomial.pderiv j (MvPolynomial.pderiv i Ψ₂.toMvPoly) = 0 := by
            intro i hi j hj
            have hij : i ≠ j := fun h => Finset.disjoint_left.mp hdAB hi (h ▸ hj)
            by_contra hne
            have hnz2 := (eval_zero_pderiv_pderiv_ne_zero_iff hΨ₂ i j).mpr hne
            rw [← hev2 i j hij, hAB0 i hi j hj, map_zero] at hnz2
            exact hnz2 rfl
          have hsplit1 := multilinear_add_split_of_pderiv2_zero (isMultilinear_evalROF Ψ₁)
            hdAB (by rw [hUAB]) hAB0
          have hsplit2 := multilinear_add_split_of_pderiv2_zero (isMultilinear_evalROF Ψ₂)
            hdAB (by rw [← hvars_eq, hUAB]) hAB0_2
          rw [hsplit1, hsplit2, hrec_sub hAsub hAlt, hrec_sub hBsub hBlt, hev0]
        · -- Case B: `Ψ₁` has a `TopMul` cut `(A, B)` with ratio parameter `val ≠ 0`.
          change HasTopMulCut Ψ₁.toMvPoly val at hTopMul
          rcases hTopMul with ⟨hval_ne, A, B, hA, hB, hdAB, hUAB, hAB⟩
          have hAsub : A ⊆ Ψ₁.toMvPoly.vars := by rw [← hUAB]; exact Finset.subset_union_left
          have hBsub : B ⊆ Ψ₁.toMvPoly.vars := by rw [← hUAB]; exact Finset.subset_union_right
          have hcard_sum : A.card + B.card = Ψ₁.toMvPoly.vars.card := by
            rw [← Finset.card_union_of_disjoint hdAB, hUAB]
          have hAlt : A.card < Ψ₁.toMvPoly.vars.card := by
            have := Finset.card_pos.mpr hB; omega
          have hBlt : B.card < Ψ₁.toMvPoly.vars.card := by
            have := Finset.card_pos.mpr hA; omega
          -- Shift both `Ψ₁` and `Ψ₂` by `β := val - Ψ₁(0)` so `(Ψ_t + C β)(0) = val ≠ 0`!
          let β : F := val - MvPolynomial.eval 0 Ψ₁.toMvPoly
          have hP10 : MvPolynomial.eval 0 (Ψ₁.toMvPoly + MvPolynomial.C β) = val := by
            simp [β]
          have hP20 : MvPolynomial.eval 0 (Ψ₂.toMvPoly + MvPolynomial.C β) = val := by
            rw [map_add, MvPolynomial.eval_C, ← hev0]
            dsimp only [β]
            ring
          have hsplit1 : Ψ₁.toMvPoly + MvPolynomial.C β =
              MvPolynomial.C (MvPolynomial.eval 0 (Ψ₁.toMvPoly + MvPolynomial.C β))⁻¹ *
                restrictZeroOutsidePoly A (Ψ₁.toMvPoly + MvPolynomial.C β) *
                restrictZeroOutsidePoly B (Ψ₁.toMvPoly + MvPolynomial.C β) :=
            sv15_rof_mul_split_of_ratio_cut Ψ₁.readOnce hΨ₁ β A B hdAB
              (by change Ψ₁.toMvPoly.vars ⊆ A ∪ B; rw [hUAB])
              (by change MvPolynomial.eval 0 (Ψ₁.toMvPoly + MvPolynomial.C β) ≠ 0; rw [hP10]; exact hval_ne)
              (by
                intro i hi _ j hj _
                change MvPolynomial.pderiv j (MvPolynomial.pderiv i (Ψ₁.toMvPoly + MvPolynomial.C β)) ≠ 0 ∧
                  MvPolynomial.eval 0 (MvPolynomial.pderiv i (Ψ₁.toMvPoly + MvPolynomial.C β)) *
                    MvPolynomial.eval 0 (MvPolynomial.pderiv j (Ψ₁.toMvPoly + MvPolynomial.C β)) =
                    MvPolynomial.eval 0 (Ψ₁.toMvPoly + MvPolynomial.C β) *
                      MvPolynomial.eval 0
                        (MvPolynomial.pderiv j (MvPolynomial.pderiv i (Ψ₁.toMvPoly + MvPolynomial.C β)))
                simp only [map_add, MvPolynomial.pderiv_C, add_zero, hP10]
                exact hAB i hi j hj)
          have hsplit2 : Ψ₂.toMvPoly + MvPolynomial.C β =
              MvPolynomial.C (MvPolynomial.eval 0 (Ψ₂.toMvPoly + MvPolynomial.C β))⁻¹ *
                restrictZeroOutsidePoly A (Ψ₂.toMvPoly + MvPolynomial.C β) *
                restrictZeroOutsidePoly B (Ψ₂.toMvPoly + MvPolynomial.C β) :=
            sv15_rof_mul_split_of_ratio_cut Ψ₂.readOnce hΨ₂ β A B hdAB
              (by change Ψ₂.toMvPoly.vars ⊆ A ∪ B; rw [← hvars_eq, hUAB])
              (by change MvPolynomial.eval 0 (Ψ₂.toMvPoly + MvPolynomial.C β) ≠ 0; rw [hP20]; exact hval_ne)
              (by
                intro i hi _ j hj _
                have hij : i ≠ j := fun h => Finset.disjoint_left.mp hdAB hi (h ▸ hj)
                change MvPolynomial.pderiv j (MvPolynomial.pderiv i (Ψ₂.toMvPoly + MvPolynomial.C β)) ≠ 0 ∧
                  MvPolynomial.eval 0 (MvPolynomial.pderiv i (Ψ₂.toMvPoly + MvPolynomial.C β)) *
                    MvPolynomial.eval 0 (MvPolynomial.pderiv j (Ψ₂.toMvPoly + MvPolynomial.C β)) =
                    MvPolynomial.eval 0 (Ψ₂.toMvPoly + MvPolynomial.C β) *
                      MvPolynomial.eval 0
                        (MvPolynomial.pderiv j (MvPolynomial.pderiv i (Ψ₂.toMvPoly + MvPolynomial.C β)))
                simp only [map_add, MvPolynomial.pderiv_C, add_zero, hP20]
                have hne1 := (hAB i hi j hj).1
                have hnz1 := (eval_zero_pderiv_pderiv_ne_zero_iff hΨ₁ i j).mpr hne1
                have hnz2 : MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i Ψ₂.toMvPoly)) ≠ 0 := by
                  rwa [← hev2 i j hij]
                have hne2 : MvPolynomial.pderiv j (MvPolynomial.pderiv i Ψ₂.toMvPoly) ≠ 0 :=
                  (eval_zero_pderiv_pderiv_ne_zero_iff hΨ₂ i j).mp hnz2
                refine ⟨hne2, ?_⟩
                rw [← hev1 i, ← hev1 j, ← hev2 i j hij]
                exact (hAB i hi j hj).2)
          have hAeq : restrictZeroOutsidePoly A (Ψ₁.toMvPoly + MvPolynomial.C β) =
              restrictZeroOutsidePoly A (Ψ₂.toMvPoly + MvPolynomial.C β) := by
            rw [map_add, map_add, hrec_sub hAsub hAlt]
          have hBeq : restrictZeroOutsidePoly B (Ψ₁.toMvPoly + MvPolynomial.C β) =
              restrictZeroOutsidePoly B (Ψ₂.toMvPoly + MvPolynomial.C β) := by
            rw [map_add, map_add, hrec_sub hBsub hBlt]
          have hshift_eq : Ψ₁.toMvPoly + MvPolynomial.C β = Ψ₂.toMvPoly + MvPolynomial.C β := by
            rw [hsplit1, hsplit2, hP10, hP20, hAeq, hBeq]
          exact add_right_cancel hshift_eq
  exact hstrong Φ₁.toMvPoly.vars.card Φ₁ Φ₂ (Nat.le_refl _) h₁ h₂ hagree

/-- Helper: for any multilinear polynomial `P` and subset `S` with `S.card ≤ 2`, `restrictZeroOutsidePoly S P`
is uniquely determined by the evaluations of `P` on `0`, `e_i`, and `e_i + e_j` (`i, j ∈ S`). -/
theorem restrictZeroOutsidePoly_eq_of_weight2_eval_eq {F α : Type*} [CommRing F] [DecidableEq α]
    {P₁ P₂ : MvPolynomial α F} (h₁ : IsMultilinear P₁) (h₂ : IsMultilinear P₂)
    (he0 : MvPolynomial.eval 0 P₁ = MvPolynomial.eval 0 P₂)
    (he1 : ∀ i : α, MvPolynomial.eval (Function.update (0 : α → F) i 1) P₁ =
      MvPolynomial.eval (Function.update (0 : α → F) i 1) P₂)
    (he2 : ∀ i j : α, i ≠ j →
      MvPolynomial.eval (Function.update (Function.update (0 : α → F) i 1) j 1) P₁ =
        MvPolynomial.eval (Function.update (Function.update (0 : α → F) i 1) j 1) P₂)
    {S : Finset α} (hS : S.card ≤ 2) :
    restrictZeroOutsidePoly S P₁ = restrictZeroOutsidePoly S P₂ := by
  ext μ
  rw [coeff_restrictZeroOutsidePoly, coeff_restrictZeroOutsidePoly]
  by_cases hμS : μ.support ⊆ S
  · simp only [hμS, ↓reduceIte]
    -- Since `P₁, P₂` are multilinear and `|μ.support| ≤ |S| ≤ 2`, `μ` has `0`, `1`, or `2` vars!
    have hcard : μ.support.card ≤ 2 := (Finset.card_le_card hμS).trans hS
    -- If any coordinate has `μ u ≥ 2`, both coefficients are `0` by multilinearity.
    by_cases hmlμ : ∀ u : α, μ u ≤ 1
    · rcases Nat.eq_zero_or_pos μ.support.card with h0 | hpos
      · have hμ0 : μ = 0 := by
          have := Finset.card_eq_zero.mp h0
          exact Finsupp.support_eq_empty.mp this
        subst hμ0
        rw [← eval_zero_eq_coeff_zero P₁, ← eval_zero_eq_coeff_zero P₂, he0]
      · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
        · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1.symm
          have hμ_eq : μ = Finsupp.single i 1 := by
            ext u
            by_cases hui : u = i
            · subst hui
              have hu_mem : u ∈ μ.support := by rw [hi_eq]; simp
              have hu_pos : 0 < μ u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu_mem)
              have hu_le : μ u ≤ 1 := hmlμ u
              simp; omega
            · have hu_not : u ∉ μ.support := by rw [hi_eq]; simp [hui]
              have hu0 : μ u = 0 := by simpa [Finsupp.mem_support_iff] using hu_not
              rw [hu0, Finsupp.single_eq_of_ne hui]
          subst hμ_eq
          have h1c : ∀ P : MvPolynomial α F, IsMultilinear P →
              P.coeff (Finsupp.single i 1) = MvPolynomial.eval 0 (MvPolynomial.pderiv i P) := by
            intro P _
            rw [eval_zero_eq_coeff_zero, MvPolynomial.coeff_pderiv]
            simp
          rw [h1c P₁ h₁, h1c P₂ h₂, eval_zero_pderiv_eq_weight1 h₁ i,
            eval_zero_pderiv_eq_weight1 h₂ i, he1 i, he0]
        · have h2c : μ.support.card = 2 := by omega
          obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2c
          have hμ_eq : μ = Finsupp.single i 1 + Finsupp.single j 1 := by
            ext u
            simp only [Finsupp.add_apply]
            by_cases hui : u = i
            · subst hui
              have hu_mem : u ∈ μ.support := by rw [hij_eq]; simp
              have hu_pos : 0 < μ u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu_mem)
              have hu_le : μ u ≤ 1 := hmlμ u
              have hju : (Finsupp.single j (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne hij
              simp [hju]; omega
            · by_cases huj : u = j
              · subst huj
                have hu_mem : u ∈ μ.support := by rw [hij_eq]; simp
                have hu_pos : 0 < μ u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu_mem)
                have hu_le : μ u ≤ 1 := hmlμ u
                have hiu : (Finsupp.single i (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne (Ne.symm hij)
                simp [hiu]; omega
              · have hu_not : u ∉ μ.support := by rw [hij_eq]; simp [hui, huj]
                have hu0 : μ u = 0 := by simpa [Finsupp.mem_support_iff] using hu_not
                have hiu : (Finsupp.single i (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne hui
                have hju : (Finsupp.single j (1 : Nat)) u = 0 := Finsupp.single_eq_of_ne huj
                rw [hu0, hiu, hju]
          subst hμ_eq
          have h2_coeff : ∀ P : MvPolynomial α F,
              P.coeff (Finsupp.single i 1 + Finsupp.single j 1) =
                MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
            intro P
            rw [eval_zero_eq_coeff_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
            have hji : (Finsupp.single j (1 : Nat)) i = 0 := Finsupp.single_eq_of_ne hij
            simp [hji, add_comm]
          rw [h2_coeff P₁, h2_coeff P₂, eval_zero_pderiv_pderiv_eq_weight2 h₁ hij,
            eval_zero_pderiv_pderiv_eq_weight2 h₂ hij, he2 i j hij, he1 i, he1 j, he0]
    · push Not at hmlμ
      rcases hmlμ with ⟨u, hu⟩
      have h1_0 : P₁.coeff μ = 0 := by
        by_contra hnz
        have := h₁ μ (MvPolynomial.mem_support_iff.mpr hnz) u
        omega
      have h2_0 : P₂.coeff μ = 0 := by
        by_contra hnz
        have := h₂ μ (MvPolynomial.mem_support_iff.mpr hnz) u
        omega
      rw [h1_0, h2_0]
  · simp [hμS]

/-- **Exact Read-Once Formula Reconstruction from Weight-`≤ 2` Evaluations
(`sv15_rof_exact_reconstruction`):**
Over ANY field `F`, if two `0`-justified read-once formulas `Φ₁, Φ₂ : ROF F α` agree on the
origin `0`, all weight-`1` unit vectors `e_i`, and all weight-`2` unit vectors `e_i + e_j` (`i ≠ j`),
then they compute the **exact same formal polynomial** `Φ₁.toMvPoly = Φ₂.toMvPoly` (and therefore
have identical essential variables, identical canonical top-gate type `+` vs. `*`, and in the `*`
case identical unique multiplicative parameter `val` and top additive constant `c = Φ(0) - val`). -/
theorem sv15_rof_exact_reconstruction {F α : Type*} [Field F] [DecidableEq α]
    (Φ₁ Φ₂ : ROF F α) (h₁ : Φ₁.IsZeroJustified) (h₂ : Φ₂.IsZeroJustified)
    (he0 : Φ₁.eval 0 = Φ₂.eval 0)
    (he1 : ∀ i : α, Φ₁.eval (Function.update (0 : α → F) i 1) =
      Φ₂.eval (Function.update (0 : α → F) i 1))
    (he2 : ∀ i j : α, i ≠ j →
      Φ₁.eval (Function.update (Function.update (0 : α → F) i 1) j 1) =
        Φ₂.eval (Function.update (Function.update (0 : α → F) i 1) j 1)) :
    Φ₁.toMvPoly = Φ₂.toMvPoly ∧
      (HasTopAddCut Φ₁.toMvPoly ↔ HasTopAddCut Φ₂.toMvPoly) ∧
      (∀ val : F, HasTopMulCut Φ₁.toMvPoly val ↔ HasTopMulCut Φ₂.toMvPoly val) := by
  have heq : Φ₁.toMvPoly = Φ₂.toMvPoly := by
    refine sv15_two_zeroJustified_weight2_eq Φ₁ Φ₂ h₁ h₂ fun S hS => ?_
    refine restrictZeroOutsidePoly_eq_of_weight2_eval_eq (isMultilinear_evalROF Φ₁)
      (isMultilinear_evalROF Φ₂) ?_ ?_ ?_ hS
    · rw [ROF.eval_toMvPoly, ROF.eval_toMvPoly]; exact he0
    · intro i; rw [ROF.eval_toMvPoly, ROF.eval_toMvPoly]; exact he1 i
    · intro i j hij; rw [ROF.eval_toMvPoly, ROF.eval_toMvPoly]; exact he2 i j hij
  exact ⟨heq, by rw [heq], fun val => by rw [heq]⟩

end ExactReconstruction

/-! ## Section 2: Sharp `k = 2` (`SV_3`) Non-Vanishing & Flagship Black-Box PIT Theorems -/

section FlagshipPIT

/-- **Sharp `k = 2` (`SV_3`) Non-Vanishing Theorem (`sv15_two_rof_SV3_nonzero`):**
Over ANY field `F` and any `n` distinct evaluation points `α : Fin n ↪ F`, if two read-once
formulas `Φ₁, Φ₂ : ROF F (Fin n)` compute distinct polynomials (`Φ₁.toMvPoly ≠ Φ₂.toMvPoly`),
then the `3`-level Shpilka–Volkovich generator does NOT annihilate their difference:
`evalSV 3 α (Φ₁.toMvPoly - Φ₂.toMvPoly) ≠ 0`. -/
theorem sv15_two_rof_SV3_nonzero {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (Φ₁ Φ₂ : ROF F (Fin n)) (hne : Φ₁.toMvPoly ≠ Φ₂.toMvPoly) :
    evalSV 3 α (Φ₁.toMvPoly - Φ₂.toMvPoly) ≠ 0 := by
  intro hzero
  let K := SVJustifyField F
  let a : Fin n → K := svUniversalJustifyPoint α
  let Ψ₁ : ROF K (Fin n) := (Φ₁.map svBaseToJustify).shift a
  let Ψ₂ : ROF K (Fin n) := (Φ₂.map svBaseToJustify).shift a
  have hΨ₁_j : Ψ₁.IsZeroJustified := sv15_universal_justifying_point α Φ₁
  have hΨ₂_j : Ψ₂.IsZeroJustified := sv15_universal_justifying_point α Φ₂
  have hagree : ∀ S : Finset (Fin n), S.card ≤ 2 →
      restrictZeroOutsidePoly S Ψ₁.toMvPoly = restrictZeroOutsidePoly S Ψ₂.toMvPoly := by
    intro S hS
    have hdiff := sv15_evalSV_zero_implies_shifted_weight_zero (r := 2) α
      (Φ₁.toMvPoly - Φ₂.toMvPoly) hzero S hS
    rw [map_sub, map_sub, map_sub] at hdiff
    have h1 : Ψ₁.toMvPoly = shiftPoly a (MvPolynomial.map svBaseToJustify Φ₁.toMvPoly) := by
      dsimp only [Ψ₁]; rw [ROF.toMvPoly_shift, ROF.toMvPoly_map]
    have h2 : Ψ₂.toMvPoly = shiftPoly a (MvPolynomial.map svBaseToJustify Φ₂.toMvPoly) := by
      dsimp only [Ψ₂]; rw [ROF.toMvPoly_shift, ROF.toMvPoly_map]
    rw [h1, h2]
    exact sub_eq_zero.mp hdiff
  have heqK : Ψ₁.toMvPoly = Ψ₂.toMvPoly :=
    sv15_two_zeroJustified_weight2_eq Ψ₁ Ψ₂ hΨ₁_j hΨ₂_j hagree
  have h1 : Ψ₁.toMvPoly = shiftPoly a (MvPolynomial.map svBaseToJustify Φ₁.toMvPoly) := by
    dsimp only [Ψ₁]; rw [ROF.toMvPoly_shift, ROF.toMvPoly_map]
  have h2 : Ψ₂.toMvPoly = shiftPoly a (MvPolynomial.map svBaseToJustify Φ₂.toMvPoly) := by
    dsimp only [Ψ₂]; rw [ROF.toMvPoly_shift, ROF.toMvPoly_map]
  rw [h1, h2] at heqK
  have hshift_back : ∀ Q : MvPolynomial (Fin n) K, shiftPoly (-a) (shiftPoly a Q) = Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [shiftPoly]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih =>
        rw [map_mul, map_mul, ih]
        congr 1
        simp [shiftPoly, add_assoc]
  have hmap_eq : MvPolynomial.map svBaseToJustify Φ₁.toMvPoly =
      MvPolynomial.map svBaseToJustify Φ₂.toMvPoly := by
    have h := congrArg (shiftPoly (-a)) heqK
    rw [hshift_back, hshift_back] at h
    exact h
  apply hne
  ext μ
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) K => Q.coeff μ) hmap_eq
  simp only [MvPolynomial.coeff_map] at hcoeff
  exact RingHom.injective (svBaseToJustify (F := F)) hcoeff

/-- **Flagship Theorem 1 — Single-ROF Deterministic Black-Box PIT (`sv15_single_rof_blackbox_pit`):**
Over any field `F` with `n` distinct evaluation points `α : Fin n ↪ F` and any finite grid
`S : Finset F` with `n * n < S.card`:
1. The explicit hitting set `svHittingSet 1 α S` has cardinality at most `S.card ^ 2`;
2. Every read-once formula `Φ : ROF F (Fin n)` satisfies `Φ.toMvPoly = 0` if and only if
   `∀ x ∈ svHittingSet 1 α S, Φ.eval x = 0`. -/
theorem sv15_single_rof_blackbox_pit {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (svHittingSet 1 α S).card ≤ S.card ^ 2 ∧
    ∀ Φ : ROF F (Fin n),
      Φ.toMvPoly = 0 ↔ ∀ x ∈ svHittingSet 1 α S, Φ.eval x = 0 := by
  refine ⟨by simpa using card_svHittingSet_le 1 α S, fun Φ => ?_⟩
  constructor
  · intro h0 x _
    rw [← ROF.eval_toMvPoly, h0, map_zero]
  · intro hvan
    by_contra hne
    have hdeg_le : Φ.toMvPoly.totalDegree ≤ n := by
      calc Φ.toMvPoly.totalDegree
          ≤ Φ.vars.card := Φ.totalDegree_toMvPoly_le
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    obtain ⟨x, hx_mem, hx_ne⟩ :=
      sv15_hsg_nonzero_of_evalSV_ne_zero 1 α (sv15_single_rof_SV1_nonzero α Φ hne) hdeg_le hS
    rw [ROF.eval_toMvPoly] at hx_ne
    exact hx_ne (hvan x hx_mem)

/-- Computable deterministic black-box zero-tester for a single ROF over `[Field F] [DecidableEq F]`
using the `O(|S|^2)` Shpilka–Volkovich hitting set `svHittingSet 1 α S`. -/
noncomputable def sv15DecideSingleROFZero {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (Φ : ROF F (Fin n)) : Bool :=
  decide (∀ x ∈ svHittingSet 1 α S, Φ.eval x = 0)

/-- Exact soundness and completeness of `sv15DecideSingleROFZero`. -/
theorem sv15DecideSingleROFZero_eq_true_iff {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) (Φ : ROF F (Fin n)) :
    sv15DecideSingleROFZero α S Φ = true ↔ Φ.toMvPoly = 0 := by
  simp only [sv15DecideSingleROFZero, decide_eq_true_eq]
  exact ((sv15_single_rof_blackbox_pit α S hS).2 Φ).symm

/-- **Flagship Theorem 2 — Two-ROF Deterministic Black-Box Equivalence Testing
(`sv15_two_rof_equivalence_pit`):**
Over any field `F` with `n` distinct evaluation points `α : Fin n ↪ F` and any finite grid
`S : Finset F` with `n * n < S.card`:
1. The explicit hitting set `svHittingSet 3 α S` has cardinality at most `S.card ^ 6`;
2. Any two read-once formulas `Φ₁, Φ₂ : ROF F (Fin n)` compute the same polynomial
   (`Φ₁.toMvPoly = Φ₂.toMvPoly`) if and only if they agree on every point of `svHittingSet 3 α S`. -/
theorem sv15_two_rof_equivalence_pit {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (svHittingSet 3 α S).card ≤ S.card ^ 6 ∧
    ∀ Φ₁ Φ₂ : ROF F (Fin n),
      Φ₁.toMvPoly = Φ₂.toMvPoly ↔ ∀ x ∈ svHittingSet 3 α S, Φ₁.eval x = Φ₂.eval x := by
  refine ⟨by simpa using card_svHittingSet_le 3 α S, fun Φ₁ Φ₂ => ?_⟩
  constructor
  · intro heq x _
    rw [← ROF.eval_toMvPoly, ← ROF.eval_toMvPoly, heq]
  · intro hagree
    by_contra hne
    have hdeg1 : Φ₁.toMvPoly.totalDegree ≤ n :=
      Φ₁.totalDegree_toMvPoly_le.trans (by simpa using Finset.card_le_univ Φ₁.vars)
    have hdeg2 : Φ₂.toMvPoly.totalDegree ≤ n :=
      Φ₂.totalDegree_toMvPoly_le.trans (by simpa using Finset.card_le_univ Φ₂.vars)
    have hdeg_diff : (Φ₁.toMvPoly - Φ₂.toMvPoly).totalDegree ≤ n := by
      have := MvPolynomial.totalDegree_sub Φ₁.toMvPoly Φ₂.toMvPoly
      exact this.trans (max_le hdeg1 hdeg2)
    obtain ⟨x, hx_mem, hx_ne⟩ :=
      sv15_hsg_nonzero_of_evalSV_ne_zero 3 α (sv15_two_rof_SV3_nonzero α Φ₁ Φ₂ hne) hdeg_diff hS
    rw [map_sub, ROF.eval_toMvPoly, ROF.eval_toMvPoly, sub_ne_zero] at hx_ne
    exact hx_ne (hagree x hx_mem)

/-- Computable deterministic black-box equivalence tester for two ROFs using `svHittingSet 3 α S`. -/
noncomputable def sv15DecideTwoROFEquiv {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (Φ₁ Φ₂ : ROF F (Fin n)) : Bool :=
  decide (∀ x ∈ svHittingSet 3 α S, Φ₁.eval x = Φ₂.eval x)

/-- Exact soundness and completeness of `sv15DecideTwoROFEquiv`. -/
theorem sv15DecideTwoROFEquiv_eq_true_iff {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) (Φ₁ Φ₂ : ROF F (Fin n)) :
    sv15DecideTwoROFEquiv α S Φ₁ Φ₂ = true ↔ Φ₁.toMvPoly = Φ₂.toMvPoly := by
  simp only [sv15DecideTwoROFEquiv, decide_eq_true_eq]
  exact ((sv15_two_rof_equivalence_pit α S hS).2 Φ₁ Φ₂).symm

/-- **Flagship Theorem 3 — Sum-of-`k`-ROFs Deterministic Black-Box PIT (`sv15_sum_of_k_rofs_blackbox_pit`):**
Over any field `F` with `n` distinct evaluation points `α : Fin n ↪ F` and any finite grid
`S : Finset F` with `n * n < S.card`, for every `k ≥ 1`:
1. The explicit hitting set `svHittingSet (3 * k - 2) α S` has cardinality at most
   `S.card ^ (2 * (3 * k - 2))` (polynomial in `|S|` for every fixed `k`);
2. For every `k`-tuple `Φ : Fin k → ROF F (Fin n)`, the sum `∑ m : Fin k, (Φ m).toMvPoly` is the
   zero polynomial if and only if `∀ x ∈ svHittingSet (3 * k - 2) α S, ∑ m, (Φ m).eval x = 0`. -/
theorem sv15_sum_of_k_rofs_blackbox_pit {F : Type} [Field F] [DecidableEq F] {n k : Nat}
    (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (svHittingSet (3 * k - 2) α S).card ≤ S.card ^ (2 * (3 * k - 2)) ∧
    ∀ Φ : Fin k → ROF F (Fin n),
      (∑ m : Fin k, (Φ m).toMvPoly) = 0 ↔
        ∀ x ∈ svHittingSet (3 * k - 2) α S, (∑ m : Fin k, (Φ m).eval x) = 0 := by
  refine ⟨card_svHittingSet_le (3 * k - 2) α S, fun Φ => ?_⟩
  constructor
  · intro h0 x _
    have hev := congrArg (MvPolynomial.eval x) h0
    simpa [map_sum, ROF.eval_toMvPoly] using hev
  · intro hvan
    by_contra hne
    have hdeg_le : (∑ m : Fin k, (Φ m).toMvPoly).totalDegree ≤ n := by
      refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
      refine Finset.sup_le fun m _ => ?_
      exact (Φ m).totalDegree_toMvPoly_le.trans (by simpa using Finset.card_le_univ (Φ m).vars)
    obtain ⟨x, hx_mem, hx_ne⟩ :=
      sv15_hsg_nonzero_of_evalSV_ne_zero (3 * k - 2) α
        (sv15_sum_of_k_rofs_SV_nonzero hk α Φ hne) hdeg_le hS
    rw [map_sum] at hx_ne
    have heq : (∑ m : Fin k, MvPolynomial.eval x (Φ m).toMvPoly) = ∑ m : Fin k, (Φ m).eval x :=
      Finset.sum_congr rfl fun m _ => ROF.eval_toMvPoly x (Φ m)
    rw [heq] at hx_ne
    exact hx_ne (hvan x hx_mem)

/-- **`SV_{3k}` Form of Sum-of-`k`-ROFs Black-Box PIT (`sv15_sum_of_k_rofs_blackbox_pit_SV3k`):**
States the same deterministic black-box PIT using `svHittingSet (3 * k) α S` of size
`≤ S.card ^ (6 * k)` (matching the `SV_{3k}` theorem statement of Shpilka–Volkovich 2015). -/
theorem sv15_sum_of_k_rofs_blackbox_pit_SV3k {F : Type} [Field F] [DecidableEq F] {n k : Nat}
    (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (svHittingSet (3 * k) α S).card ≤ S.card ^ (6 * k) ∧
    ∀ Φ : Fin k → ROF F (Fin n),
      (∑ m : Fin k, (Φ m).toMvPoly) = 0 ↔
        ∀ x ∈ svHittingSet (3 * k) α S, (∑ m : Fin k, (Φ m).eval x) = 0 := by
  have hcard : (svHittingSet (3 * k) α S).card ≤ S.card ^ (6 * k) := by
    have h := card_svHittingSet_le (3 * k) α S
    have heq : 2 * (3 * k) = 6 * k := by omega
    rwa [heq] at h
  refine ⟨hcard, fun Φ => ?_⟩
  constructor
  · intro h0 x _
    have hev := congrArg (MvPolynomial.eval x) h0
    simpa [map_sum, ROF.eval_toMvPoly] using hev
  · intro hvan
    by_contra hne
    have hdeg_le : (∑ m : Fin k, (Φ m).toMvPoly).totalDegree ≤ n := by
      refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
      refine Finset.sup_le fun m _ => ?_
      exact (Φ m).totalDegree_toMvPoly_le.trans (by simpa using Finset.card_le_univ (Φ m).vars)
    obtain ⟨x, hx_mem, hx_ne⟩ :=
      sv15_hsg_nonzero_of_evalSV_ne_zero (3 * k) α
        (sv15_sum_of_k_rofs_SV3k_nonzero hk α Φ hne) hdeg_le hS
    rw [map_sum] at hx_ne
    have heq : (∑ m : Fin k, MvPolynomial.eval x (Φ m).toMvPoly) = ∑ m : Fin k, (Φ m).eval x :=
      Finset.sum_congr rfl fun m _ => ROF.eval_toMvPoly x (Φ m)
    rw [heq] at hx_ne
    exact hx_ne (hvan x hx_mem)

/-- Computable deterministic black-box zero-tester for sums of `k` ROFs using
`svHittingSet (3 * k - 2) α S`. -/
noncomputable def sv15DecideSumOfKROFsZero {F : Type} [Field F] [DecidableEq F] {n k : Nat}
    (α : Fin n ↪ F) (S : Finset F) (Φ : Fin k → ROF F (Fin n)) : Bool :=
  by classical exact decide (∀ x ∈ svHittingSet (3 * k - 2) α S, (∑ m : Fin k, (Φ m).eval x) = 0)

/-- Exact soundness and completeness of `sv15DecideSumOfKROFsZero`. -/
theorem sv15DecideSumOfKROFsZero_eq_true_iff {F : Type} [Field F] [DecidableEq F] {n k : Nat}
    (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card)
    (Φ : Fin k → ROF F (Fin n)) :
    sv15DecideSumOfKROFsZero α S Φ = true ↔ (∑ m : Fin k, (Φ m).toMvPoly) = 0 := by
  simp only [sv15DecideSumOfKROFsZero, decide_eq_true_eq]
  exact ((sv15_sum_of_k_rofs_blackbox_pit hk α S hS).2 Φ).symm

end FlagshipPIT

/-! ## Section 3: Sharpness & Necessity Counterexamples -/

section SharpnessAndNecessity

/-- Construct the read-once expression `∏ i : Fin m, X i` over any commutative ring `F`. -/
def rofFullMonomialExpr (F : Type*) [CommRing F] : (m : Nat) → ROFExpr F (Fin m)
  | 0 => ROFExpr.const 1
  | m + 1 => ROFExpr.mul (ROFExpr.affine 1 0 0) ((rofFullMonomialExpr F m).reindex Fin.succ)

/-- `rofFullMonomialExpr F m` is read-once for every `m : Nat`. -/
theorem rofFullMonomialExpr_isReadOnce (F : Type*) [CommRing F] :
    ∀ m : Nat, (rofFullMonomialExpr F m).IsReadOnce
  | 0 => trivial
  | m + 1 => by
      refine ⟨?_, trivial, ROFExpr.isReadOnce_reindex (Fin.succ_injective m)
        (rofFullMonomialExpr_isReadOnce F m)⟩
      rw [ROFExpr.vars, ROFExpr.vars_reindex, Finset.disjoint_singleton_left]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact Fin.succ_ne_zero i hi

/-- Bundled read-once formula `rofFullMonomial F m` computing `fullMonomial F m = ∏ i : Fin m, X i`. -/
def rofFullMonomial (F : Type*) [CommRing F] (m : Nat) : ROF F (Fin m) :=
  ⟨rofFullMonomialExpr F m, rofFullMonomialExpr_isReadOnce F m⟩

/-- `(rofFullMonomial F m).toMvPoly = fullMonomial F m`. -/
theorem rofFullMonomial_toMvPoly (F : Type*) [CommRing F] :
    ∀ m : Nat, (rofFullMonomial F m).toMvPoly = fullMonomial F m
  | 0 => by simp [rofFullMonomial, rofFullMonomialExpr, ROF.toMvPoly, ROFExpr.toMvPoly, fullMonomial]
  | m + 1 => by
      change (ROFExpr.affine (1 : F) (0 : Fin (m + 1)) 0).toMvPoly *
        ((rofFullMonomialExpr F m).reindex Fin.succ).toMvPoly = fullMonomial F (m + 1)
      rw [ROFExpr.toMvPoly_reindex]
      change (ROFExpr.affine (1 : F) (0 : Fin (m + 1)) 0).toMvPoly *
        MvPolynomial.rename Fin.succ (rofFullMonomial F m).toMvPoly = fullMonomial F (m + 1)
      rw [rofFullMonomial_toMvPoly F m]
      simp only [ROFExpr.toMvPoly, map_one, one_mul, map_zero, add_zero, fullMonomial,
        Fin.prod_univ_succ, map_prod, MvPolynomial.rename_X]

/-- **Weight-`k` Zero-Centered Sharpness Counterexample (`sv15_weight_k_zero_centered_counterexample`):**
Over ANY nontrivial commutative ring `F` and ANY `k : Nat`, the single read-once formula
`Φ := rofFullMonomial F (k + 1)` computing `∏ i : Fin (k + 1), X i` satisfies:
1. `Φ.toMvPoly ≠ 0`;
2. `Φ.eval x = 0` for EVERY point `x : Fin (k + 1) → F` of Hamming weight `≤ k`;
3. `restrictZeroOutsidePoly S Φ.toMvPoly = 0` for EVERY subset `S : Finset (Fin (k + 1))` with
   `S.card ≤ k`.

This proves why a `0`-centered weight-`k` hitting set fails even for a single ROF whenever `k < n`,
and why Shpilka–Volkovich's justifying shift / `SV` generator is mathematically indispensable. -/
theorem sv15_weight_k_zero_centered_counterexample (F : Type*) [CommRing F] [Nontrivial F]
    [DecidableEq F] (k : Nat) :
    let Φ := rofFullMonomial F (k + 1)
    Φ.toMvPoly ≠ 0 ∧
    (∀ x : Fin (k + 1) → F, (Finset.univ.filter fun i => x i ≠ 0).card ≤ k → Φ.eval x = 0) ∧
    (∀ S : Finset (Fin (k + 1)), S.card ≤ k → restrictZeroOutsidePoly S Φ.toMvPoly = 0) := by
  intro Φ
  have hpoly : Φ.toMvPoly = fullMonomial F (k + 1) := rofFullMonomial_toMvPoly F (k + 1)
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin (k + 1) => (1 : F))) h0
    rw [hpoly] at hev
    simp [fullMonomial] at hev
  · intro x hwt
    rw [← ROF.eval_toMvPoly, hpoly]
    simp only [fullMonomial, map_prod, MvPolynomial.eval_X]
    have hlt : (Finset.univ.filter fun i : Fin (k + 1) => x i ≠ 0).card <
        (Finset.univ : Finset (Fin (k + 1))).card := by
      simp; omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hx0 : x i₀ = 0 := by
      by_contra hnz
      exact hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hx0
  · intro S hS
    rw [hpoly]
    have hlt : S.card < (Finset.univ : Finset (Fin (k + 1))).card := by simp; omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [fullMonomial, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [restrictZeroOutsidePoly, partialSubstHom, hi₀]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Field-Size Necessity Counterexamples over `𝔽₂ = ZMod 2` (`sv15_f2_vanishing_counterexample`):**
Demonstrates two sharp field-size obstructions over `ZMod 2`:
1. The nonzero univariate polynomial `X 0 ^ 2 - X 0 ∈ MvPolynomial (Fin 1) (ZMod 2)` vanishes at
   every point `x : Fin 1 → ZMod 2`;
2. Even with `n = 2` distinct Lagrange nodes `α : Fin 2 ↪ ZMod 2` (`|ZMod 2| = 2 = n`), the single
   nonzero read-once formula `Φ := rofFullMonomial (ZMod 2) 2` computing `X 0 * X 1` has
   `evalSV 1 α Φ.toMvPoly ≠ 0` formally, YET `Φ.eval x = 0` for EVERY point
   `x ∈ svHittingSet 1 α Finset.univ`! Thus `|F| = n` suffices for distinct Lagrange nodes and
   formal non-vanishing of `SV_1`, while black-box evaluation hitting requires `|F| > n` (and
   `n^2 < |S|` in the general Schwartz–Zippel bound). -/
theorem sv15_f2_vanishing_counterexample :
    ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 ∧
      ∀ x : Fin 1 → ZMod 2,
        MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0) = 0) ∧
    (∃ α : Fin 2 ↪ ZMod 2,
      let Φ := rofFullMonomial (ZMod 2) 2
      Φ.toMvPoly ≠ 0 ∧
      evalSV 1 α Φ.toMvPoly ≠ 0 ∧
      ∀ x ∈ svHittingSet 1 α Finset.univ, Φ.eval x = 0) := by
  constructor
  · constructor
    · intro h0
      have hc := congrArg (fun P : MvPolynomial (Fin 1) (ZMod 2) => P.coeff (Finsupp.single 0 1)) h0
      have h0' : (0 : MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 1) = 0 := by simp
      rw [h0', MvPolynomial.coeff_sub, MvPolynomial.coeff_X] at hc
      have hsq : (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).coeff
          (Finsupp.single 0 1) = 0 := by
        rw [sq, MvPolynomial.coeff_X_mul']
        have hnot : ¬ (Finsupp.single (0 : Fin 1) 1 ≤ Finsupp.single (0 : Fin 1) 1 - Finsupp.single 0 1) := by
          intro h
          have := h 0
          simp at this
        have hcoeff0 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)).coeff 0 = 0 := by
          rw [MvPolynomial.coeff_X]
          simp [Finsupp.single_ne_zero]
        simp [hcoeff0]
      rw [hsq] at hc
      simp at hc
    · intro x
      simp only [map_sub, map_pow, MvPolynomial.eval_X]
      generalize x 0 = v
      fin_cases v <;> decide
  · let α : Fin 2 ↪ ZMod 2 :=
      ⟨fun i => (i.val : ZMod 2), fun a b hab => by fin_cases a <;> fin_cases b <;> revert hab <;> decide⟩
    refine ⟨α, ?_⟩
    intro Φ
    have hpoly : Φ.toMvPoly = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      rw [rofFullMonomial_toMvPoly]
      simp [fullMonomial, Fin.prod_univ_two]
    have hne : Φ.toMvPoly ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2))) h0
      rw [hpoly] at hev
      simp at hev
    refine ⟨hne, sv15_single_rof_SV1_nonzero α Φ hne, ?_⟩
    intro x hx
    rw [← ROF.eval_toMvPoly, hpoly, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    simp only [svPoint, Fin.sum_univ_one]
    have hL0 : (svLagrange α 0).eval (p (Fin.castAdd 1 0)) *
        (svLagrange α 1).eval (p (Fin.castAdd 1 0)) = 0 := by
      generalize p (Fin.castAdd 1 0) = y0
      fin_cases y0
      · change (svLagrange α 0).eval (α 0) * (svLagrange α 1).eval (α 0) = 0
        rw [svLagrange_eval_ne α (by decide : (0 : Fin 2) ≠ 1), mul_zero]
      · change (svLagrange α 0).eval (α 1) * (svLagrange α 1).eval (α 1) = 0
        rw [svLagrange_eval_ne α (by decide : (1 : Fin 2) ≠ 0), zero_mul]
    calc ((svLagrange α 0).eval (p (Fin.castAdd 1 0)) * p (Fin.natAdd 1 0)) *
          ((svLagrange α 1).eval (p (Fin.castAdd 1 0)) * p (Fin.natAdd 1 0))
        = ((svLagrange α 0).eval (p (Fin.castAdd 1 0)) *
            (svLagrange α 1).eval (p (Fin.castAdd 1 0))) *
          (p (Fin.natAdd 1 0) * p (Fin.natAdd 1 0)) := by ring
      _ = 0 := by rw [hL0, zero_mul]

/-- **Distinct-Node Cardinality Lower Bound (`sv15_distinct_nodes_field_card_lb`):**
Any finite field `F` supporting `n` distinct Shpilka–Volkovich Lagrange interpolation nodes
`α : Fin n ↪ F` must satisfy `n ≤ Fintype.card F`. -/
theorem sv15_distinct_nodes_field_card_lb {F : Type*} [Fintype F] {n : Nat}
    (α : Fin n ↪ F) : n ≤ Fintype.card F := by
  simpa using Fintype.card_le_of_injective α α.injective

end SharpnessAndNecessity

end PNP.SV15ReadOncePITTheorem
