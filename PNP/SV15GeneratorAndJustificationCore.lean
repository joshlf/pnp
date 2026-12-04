/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SV15ReadOnceFormulaCore
import PNP.SchwartzZippelAndPITCore
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Shpilka–Volkovich Generator `SV_k`, Universal Justification, & Hardness of Representation

This module constructs the Shpilka–Volkovich `k`-wise polynomial hitting-set generator `SV_k` and
proves its algebraic non-vanishing theorems for single read-once formulas, pairs of read-once
formulas (equivalence testing), and arbitrary sums of `k` read-once formulas following Amir Shpilka
and Ilya Volkovich (*Read-once polynomial identity testing*, *Comput. Complex.* 24(3):477–532,
2015, `doi:10.1007/s00037-015-0105-8`):

1. **Lagrange Interpolation & The `SV_k` Generator (`Section 1`):**
   - Defines explicit Lagrange basis polynomials `svLagrange α i` on any `n` distinct field
     elements `α : Fin n ↪ F`, the generator map `svGenPoly k α`, algebraic composition
     `evalSV k α`, point map `svPoint k α`, and explicit computable hitting set
     `svHittingSet k α S` of size `≤ |S|^(2 * k)`.
   - Proves exact weight-`≤ k` universality (`sv15_generator_covers_all_weight_k`), exact degree
     bounds (`totalDegree_svGenPoly_le`, `totalDegree_evalSV_le`), and Schwartz–Zippel hitting-set
     lifting (`sv15_hsg_nonzero_of_evalSV_ne_zero`).
2. **Coprime-Polynomial Splitting & Single-ROF `SV_1` Non-Vanishing (`Section 2`):**
   - Proves via coprime monic vanishing polynomials over `Polynomial F` that no two
     variable-disjoint multilinear polynomials can cancel at any positive `Z`-degree under `SV_1`
     (`sv15_disjoint_multilinear_coeff_split`).
   - Deduces unconditional single-ROF non-vanishing `sv15_single_rof_SV1_nonzero` (`Φ.toMvPoly ≠ 0 →
     evalSV 1 α Φ.toMvPoly ≠ 0`) and constructs the universal simultaneous justifying point
     `svUniversalJustifyPoint α` over `FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) F)`.
3. **`t`-Defective ROFs & Hardness of Representation (`Section 3`):**
   - Proves the `t`-defective minimum monomial degree bound (`sv15_tDefective_minDeg_le`),
     pigeonhole single-variable `*`-factor extraction (`sv15_exists_clean_mul_factor`), and
     Shpilka–Volkovich's hardness-of-representation theorem
     `sv15_monomial_not_sum_of_k_zeroJustified_rofs`: over every field `K`, `c * ∏_{i=1}^d x_i`
     (`c ≠ 0`) cannot be written as a sum of `k` `0`-justified ROFs whenever `d ≥ 3 * k - 2`
     (with `d ≥ 1` for `k = 1`).
   - Deduces `sv15_zeroJustified_sum_of_k_rofs_weight_bound`: every nonzero sum of `k`
     `0`-justified ROFs has a non-vanishing restriction on some subset of size `≤ 3 * k - 3`.
4. **Canonical Top-Gate Decomposition, Ratio Graph, & Sharp `k = 2` Weight-2 Theorem (`Section 4`):**
   - Proves that the weight-`≤ 2` interaction graph and derivative ratio `r_{i, j}` uniquely
     determine the top gate type (`+` vs `*`), top additive constant, and top variable partition of
     every `0`-justified ROF, yielding the sharp `k = 2` weight-`≤ 2` vanishing theorem
     (`sv15_two_zeroJustified_weight2_zero`).
5. **`SV`-to-Weight Transfer & Main Formal Non-Vanishing Theorems (`Section 5`):**
   - Proves `sv15_evalSV_zero_implies_shifted_weight_zero` and assembles `sv15_two_rof_SV3_nonzero`
     (`SV_3` for 2-ROF equivalence) and `sv15_sum_of_k_rofs_SV_nonzero` (`SV_{3k - 2}` and `SV_{3k}`
     for sums of `k` ROFs).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SV15GeneratorAndJustificationCore

open scoped BigOperators Polynomial
open PNP.SV15ReadOnceFormulaCore
open PNP.SchwartzZippelPIT

/-! ## Section 1: Lagrange Basis Polynomials and the Shpilka–Volkovich Generator `SV_k` -/

section SVGenerator

/-- Vanishing polynomial `∏ j : Fin n, (X - C (α j))` on `n` distinct interpolation nodes
`α : Fin n ↪ F`. -/
noncomputable def svVanishPoly {F : Type*} [Field F] {n : Nat} (α : Fin n ↪ F) : Polynomial F :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))

/-- Subset vanishing polynomial `∏ j ∈ V, (X - C (α j))` for `V : Finset (Fin n)`. -/
noncomputable def svSubVanishPoly {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (V : Finset (Fin n)) : Polynomial F :=
  ∏ j ∈ V, (Polynomial.X - Polynomial.C (α j))

/-- Normalization scalar `(∏ j ∈ univ.erase i, (α i - α j))⁻¹` for the `i`-th Lagrange basis
polynomial. -/
noncomputable def svLagrangeScale {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (i : Fin n) : F :=
  (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹

/-- Explicit `i`-th Lagrange basis polynomial on `α : Fin n ↪ F`:
`L_i(Y) = svLagrangeScale α i * ∏ j ∈ univ.erase i, (Y - α j)`. -/
noncomputable def svLagrange {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (i : Fin n) : Polynomial F :=
  Polynomial.C (svLagrangeScale α i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))

/-- Every subset vanishing polynomial `svSubVanishPoly α V` is monic. -/
theorem svSubVanishPoly_monic {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (V : Finset (Fin n)) :
    (svSubVanishPoly α V).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (α j)

/-- Exact degree of `svSubVanishPoly α V` equals `V.card`. -/
theorem svSubVanishPoly_natDegree {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (V : Finset (Fin n)) :
    (svSubVanishPoly α V).natDegree = V.card := by
  classical
  unfold svSubVanishPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))]
  simp [Polynomial.natDegree_X_sub_C]

/-- `svVanishPoly α` is monic, hence nonzero. -/
theorem svVanishPoly_monic {F : Type*} [Field F] {n : Nat} (α : Fin n ↪ F) :
    (svVanishPoly α).Monic :=
  svSubVanishPoly_monic α Finset.univ

/-- `svLagrangeScale α i` is nonzero because the nodes `α` are pairwise distinct. -/
theorem svLagrangeScale_ne_zero {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (i : Fin n) :
    svLagrangeScale α i ≠ 0 := by
  unfold svLagrangeScale
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  exact sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (α.injective heq.symm)

/-- `(X - C (α i)) * svLagrange α i = C (svLagrangeScale α i) * svVanishPoly α`. -/
theorem X_sub_C_mul_svLagrange {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (i : Fin n) :
    (Polynomial.X - Polynomial.C (α i)) * svLagrange α i =
      Polynomial.C (svLagrangeScale α i) * svVanishPoly α := by
  unfold svLagrange svVanishPoly
  rw [← mul_assoc, mul_comm (Polynomial.X - Polynomial.C (α i)), mul_assoc]
  congr 1
  exact Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (α j))
    (Finset.mem_univ i)

/-- Kronecker delta property at `i`: `(svLagrange α i).eval (α i) = 1`. -/
@[simp] theorem svLagrange_eval_self {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (i : Fin n) :
    (svLagrange α i).eval (α i) = 1 := by
  unfold svLagrange svLagrangeScale
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (α.injective heq.symm))

/-- Kronecker delta property off the diagonal: `(svLagrange α i).eval (α j) = 0` for `j ≠ i`. -/
theorem svLagrange_eval_ne {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) {i j : Fin n} (hij : j ≠ i) :
    (svLagrange α i).eval (α j) = 0 := by
  unfold svLagrange
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have h0 : (Polynomial.X - Polynomial.C (α j)).eval (α j) = 0 := by simp
  rw [Finset.prod_eq_zero hjmem h0, mul_zero]

/-- Degree bound for each Lagrange basis polynomial: `natDegree ≤ n - 1`. -/
theorem svLagrange_natDegree_le {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (i : Fin n) :
    (svLagrange α i).natDegree ≤ n - 1 := by
  unfold svLagrange
  calc (Polynomial.C (svLagrangeScale α i) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))).natDegree
      ≤ (Polynomial.C (svLagrangeScale α i)).natDegree +
          (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))).natDegree :=
        Polynomial.natDegree_mul_le
    _ = 0 + (Finset.univ.erase i).card := by
        rw [Polynomial.natDegree_C]
        congr 1
        exact svSubVanishPoly_natDegree α (Finset.univ.erase i)
    _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- `i`-th coordinate polynomial of the Shpilka–Volkovich generator `SV_k`:
`SV_k(y, z)_i = ∑ j : Fin k, L_i(y_j) * z_j` in `MvPolynomial (Fin k ⊕ Fin k) F`. -/
noncomputable def svGenPoly {F : Type*} [Field F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) (i : Fin n) : MvPolynomial (Fin k ⊕ Fin k) F :=
  ∑ j : Fin k,
    Polynomial.aeval (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k ⊕ Fin k) F)
      (svLagrange α i) * MvPolynomial.X (Sum.inr j)

/-- Ring homomorphism substituting the Shpilka–Volkovich generator `SV_k` into any `n`-variate
polynomial `P : MvPolynomial (Fin n) F`. -/
noncomputable def evalSV {F : Type*} [Field F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) :
    MvPolynomial (Fin n) F →+* MvPolynomial (Fin k ⊕ Fin k) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (svGenPoly k α)

/-- Pointwise evaluation map `SV_k : F^k × F^k → F^n` of the Shpilka–Volkovich generator. -/
noncomputable def svPoint {F : Type*} [Field F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) (y z : Fin k → F) : Fin n → F :=
  fun i => ∑ j : Fin k, (svLagrange α i).eval (y j) * z j

/-- Evaluating `evalSV k α P` at `Sum.elim y z` equals evaluating `P` at `svPoint k α y z`. -/
theorem eval_evalSV {F : Type*} [Field F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) (y z : Fin k → F) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval (Sum.elim y z) (evalSV k α P) =
      MvPolynomial.eval (svPoint k α y z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalSV]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, map_mul, ih, map_mul]
      congr 1
      simp only [evalSV, MvPolynomial.eval₂Hom_X', svGenPoly, map_sum, map_mul,
        MvPolynomial.eval_X, Sum.elim_inr, svPoint]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have haev :
          MvPolynomial.eval (Sum.elim y z)
            (Polynomial.aeval (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k ⊕ Fin k) F)
              (svLagrange α i)) = (svLagrange α i).eval (y j) := by
        induction svLagrange α i using Polynomial.induction_on' with
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | monomial m c =>
            simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, MvPolynomial.algebraMap_eq]
      exact haev

/-- **Exact Weight-`≤ k` Universality (`sv15_generator_covers_all_weight_k`):**
For any `r ≤ k`, any injection `idx : Fin r ↪ Fin n`, and any values `vals : Fin r → F`,
there exist `(y, z) : (Fin k → F) × (Fin k → F)` such that `svPoint k α y z` equals the sparse
vector with value `vals t` at coordinate `idx t` and `0` elsewhere. -/
theorem sv15_generator_covers_all_weight_k {F : Type*} [Field F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) {r : Nat} (hr : r ≤ k)
    (idx : Fin r ↪ Fin n) (vals : Fin r → F) :
    ∃ (y z : Fin k → F),
      (∀ j : Fin k, (∃ h : j.val < r, y j = α (idx ⟨j.val, h⟩) ∧ z j = vals ⟨j.val, h⟩) ∨
        (r ≤ j.val ∧ z j = 0)) ∧
      ∀ i : Fin n,
        svPoint k α y z i =
          if h : ∃ t : Fin r, idx t = i then vals (Classical.choose h) else 0 := by
  classical
  let y : Fin k → F := fun j => if h : j.val < r then α (idx ⟨j.val, h⟩) else 0
  let z : Fin k → F := fun j => if h : j.val < r then vals ⟨j.val, h⟩ else 0
  refine ⟨y, z, ?_, ?_⟩
  · intro j
    by_cases h : j.val < r
    · exact Or.inl ⟨h, by simp [y, h], by simp [z, h]⟩
    · exact Or.inr ⟨Nat.le_of_not_lt h, by simp [z, h]⟩
  · intro i
    unfold svPoint
    by_cases h : ∃ t : Fin r, idx t = i
    · simp only [h, ↓reduceDIte]
      set t₀ : Fin r := Classical.choose h
      have ht₀ : idx t₀ = i := Classical.choose_spec h
      let j₀ : Fin k := ⟨t₀.val, lt_of_lt_of_le t₀.isLt hr⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [y, z, j₀, t₀.isLt, ↓reduceDIte, ht₀, svLagrange_eval_self, one_mul]
      · intro j _ hne
        by_cases hj : j.val < r
        · simp only [y, z, hj, ↓reduceDIte]
          have hidx_ne : idx ⟨j.val, hj⟩ ≠ i := by
            intro heq
            apply hne
            have hteq : (⟨j.val, hj⟩ : Fin r) = t₀ := idx.injective (heq.trans ht₀.symm)
            have hval : j.val = t₀.val := congrArg Fin.val hteq
            exact Fin.ext hval
          rw [svLagrange_eval_ne α hidx_ne, zero_mul]
        · simp [z, hj]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < r
      · simp only [y, z, hj, ↓reduceDIte]
        have hidx_ne : idx ⟨j.val, hj⟩ ≠ i := fun heq => h ⟨⟨j.val, hj⟩, heq⟩
        rw [svLagrange_eval_ne α hidx_ne, zero_mul]
      · simp [z, hj]

/-- Total degree bound for `Polynomial.aeval (X v) p`: bounded by `p.natDegree`. -/
theorem totalDegree_aeval_X_le {F σ : Type*} [CommRing F] [DecidableEq σ]
    (v : σ) (p : Polynomial F) :
    (Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ F) p).totalDegree ≤ p.natDegree := by
  classical
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm_le : m ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  have hX : (MvPolynomial.X v : MvPolynomial σ F).totalDegree ≤ 1 := by
    rcases subsingleton_or_nontrivial F with hsub | hnt
    · have h0 : (MvPolynomial.X v : MvPolynomial σ F) = 0 := Subsingleton.elim _ _
      rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
    · rw [MvPolynomial.totalDegree_X]
  calc (MvPolynomial.C (p.coeff m) * (MvPolynomial.X v : MvPolynomial σ F) ^ m).totalDegree
      ≤ (MvPolynomial.C (p.coeff m)).totalDegree +
          ((MvPolynomial.X v : MvPolynomial σ F) ^ m).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = ((MvPolynomial.X v : MvPolynomial σ F) ^ m).totalDegree := by
        rw [MvPolynomial.totalDegree_C, zero_add]
    _ ≤ m * (MvPolynomial.X v : MvPolynomial σ F).totalDegree := MvPolynomial.totalDegree_pow _ _
    _ ≤ m * 1 := Nat.mul_le_mul_left m hX
    _ = m := Nat.mul_one m
    _ ≤ p.natDegree := hm_le

/-- **Exact Degree Bound for `SV_k` (`totalDegree_svGenPoly_le`):**
Every coordinate polynomial `svGenPoly k α i` has total degree at most `n` (and `0` when `k = 0`). -/
theorem totalDegree_svGenPoly_le {F : Type*} [Field F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) (i : Fin n) :
    (svGenPoly k α i).totalDegree ≤ n := by
  unfold svGenPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  have hpos : 0 < n := Fin.pos i
  calc (Polynomial.aeval (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k ⊕ Fin k) F)
          (svLagrange α i) * MvPolynomial.X (Sum.inr j)).totalDegree
      ≤ (Polynomial.aeval (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k ⊕ Fin k) F)
          (svLagrange α i)).totalDegree +
          (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin k ⊕ Fin k) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ (svLagrange α i).natDegree + 1 := by
        rw [MvPolynomial.totalDegree_X]
        exact Nat.add_le_add_right (totalDegree_aeval_X_le _ _) 1
    _ ≤ (n - 1) + 1 := Nat.add_le_add_right (svLagrange_natDegree_le α i) 1
    _ = n := Nat.sub_add_cancel hpos

/-- Total degree of `eval₂Hom C g P` is at most `P.totalDegree * B` whenever every `g i` has
total degree at most `B`. -/
theorem totalDegree_eval₂Hom_le {F σ τ : Type*} [CommRing F] [DecidableEq σ] [DecidableEq τ]
    (g : σ → MvPolynomial τ F) (B : Nat) (hg : ∀ i, (g i).totalDegree ≤ B)
    (P : MvPolynomial σ F) :
    (MvPolynomial.eval₂Hom MvPolynomial.C g P).totalDegree ≤ P.totalDegree * B := by
  classical
  have hPeq : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := MvPolynomial.as_sum P
  conv_lhs => rw [hPeq, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ d.support,
      (MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X i ^ d i)).totalDegree ≤
      (d.sum fun _ e => e) * B := by
    have hsub : ∀ s : Finset σ,
        (∏ i ∈ s, (MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X i ^ d i)).totalDegree ≤
          (∑ i ∈ s, d i) * B := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.add_mul]
          calc ((MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X a ^ d a) *
                  ∏ i ∈ s, (MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X i ^ d i)).totalDegree
              ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X a ^ d a)).totalDegree +
                  (∏ i ∈ s, (MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X i ^ d i)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ ≤ d a * B + (∑ i ∈ s, d i) * B := by
                refine Nat.add_le_add ?_ ih
                rw [map_pow, MvPolynomial.eval₂Hom_X']
                exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d a) (hg a))
    exact hsub d.support
  calc (MvPolynomial.C (P.coeff d) *
          ∏ i ∈ d.support, (MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X i ^ d i)).totalDegree
      ≤ (MvPolynomial.C (P.coeff d)).totalDegree +
          (∏ i ∈ d.support, (MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X i ^ d i)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (∏ i ∈ d.support,
          (MvPolynomial.eval₂Hom MvPolynomial.C g) (MvPolynomial.X i ^ d i)).totalDegree := by
        rw [MvPolynomial.totalDegree_C, zero_add]
    _ ≤ (d.sum fun _ e => e) * B := hprod
    _ ≤ P.totalDegree * B := by
        refine Nat.mul_le_mul_right B ?_
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : σ →₀ Nat => s.sum fun _ e => e) hd

/-- **Composition Degree Bound (`totalDegree_evalSV_le`):**
Substituting `SV_k` into `P : MvPolynomial (Fin n) F` gives a `2k`-variate polynomial of total
degree at most `P.totalDegree * n`. -/
theorem totalDegree_evalSV_le {F : Type*} [Field F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) (P : MvPolynomial (Fin n) F) :
    (evalSV k α P).totalDegree ≤ P.totalDegree * n :=
  totalDegree_eval₂Hom_le (svGenPoly k α) n (totalDegree_svGenPoly_le k α) P

/-- Monotonicity of `SV_k`: if `k₁ ≤ k₂` and `evalSV k₂ α P = 0`, then `evalSV k₁ α P = 0`. -/
theorem evalSV_eq_zero_of_le {F : Type*} [Field F] {n : Nat}
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (α : Fin n ↪ F) {P : MvPolynomial (Fin n) F}
    (h0 : evalSV k₂ α P = 0) :
    evalSV k₁ α P = 0 := by
  let proj : Fin k₂ ⊕ Fin k₂ → MvPolynomial (Fin k₁ ⊕ Fin k₁) F := fun u =>
    match u with
    | Sum.inl j => if h : j.val < k₁ then MvPolynomial.X (Sum.inl ⟨j.val, h⟩) else 0
    | Sum.inr j => if h : j.val < k₁ then MvPolynomial.X (Sum.inr ⟨j.val, h⟩) else 0
  have hcomp : ∀ Q : MvPolynomial (Fin n) F,
      MvPolynomial.eval₂Hom MvPolynomial.C proj (evalSV k₂ α Q) = evalSV k₁ α Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [evalSV]
    | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p i ih =>
        rw [map_mul, map_mul, ih, map_mul]
        congr 1
        simp only [evalSV, MvPolynomial.eval₂Hom_X', svGenPoly, map_sum, map_mul]
        have hterm : ∀ j : Fin k₂,
            (MvPolynomial.eval₂Hom MvPolynomial.C proj)
              (Polynomial.aeval (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k₂ ⊕ Fin k₂) F)
                (svLagrange α i)) * proj (Sum.inr j) =
            if h : j.val < k₁ then
              Polynomial.aeval (MvPolynomial.X (Sum.inl ⟨j.val, h⟩) : MvPolynomial (Fin k₁ ⊕ Fin k₁) F)
                (svLagrange α i) * MvPolynomial.X (Sum.inr ⟨j.val, h⟩)
            else 0 := by
          intro j
          by_cases hj : j.val < k₁
          · simp only [hj, ↓reduceDIte, proj]
            congr 1
            induction svLagrange α i using Polynomial.induction_on' with
            | add a b iha ihb => simp [map_add, iha, ihb]
            | monomial m c =>
                simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, proj, hj]
          · simp [proj, hj]
        have hsum : (∑ j : Fin k₂,
            (MvPolynomial.eval₂Hom MvPolynomial.C proj)
              (Polynomial.aeval (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k₂ ⊕ Fin k₂) F)
                (svLagrange α i)) * proj (Sum.inr j)) =
            ∑ j : Fin k₂, if h : j.val < k₁ then
              Polynomial.aeval (MvPolynomial.X (Sum.inl ⟨j.val, h⟩) : MvPolynomial (Fin k₁ ⊕ Fin k₁) F)
                (svLagrange α i) * MvPolynomial.X (Sum.inr ⟨j.val, h⟩)
            else 0 := Finset.sum_congr rfl fun j _ => hterm j
        rw [hsum]
        have hfilt : (∑ j : Fin k₂, if h : j.val < k₁ then
              Polynomial.aeval (MvPolynomial.X (Sum.inl ⟨j.val, h⟩) : MvPolynomial (Fin k₁ ⊕ Fin k₁) F)
                (svLagrange α i) * MvPolynomial.X (Sum.inr ⟨j.val, h⟩)
            else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin k₂ => j.val < k₁),
              if h : j.val < k₁ then
                Polynomial.aeval (MvPolynomial.X (Sum.inl ⟨j.val, h⟩) : MvPolynomial (Fin k₁ ⊕ Fin k₁) F)
                  (svLagrange α i) * MvPolynomial.X (Sum.inr ⟨j.val, h⟩)
              else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
          have hlt : ¬ j.val < k₁ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hlt]
        rw [hfilt]
        symm
        refine Finset.sum_bij (fun (j : Fin k₁) _ => Fin.castLE hle j)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun a _ b _ hab => Fin.ext (congrArg (fun x : Fin k₂ => x.val) hab))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by simp [j.isLt])
  rw [← hcomp P, h0, map_zero]

/-- Explicit finite hitting set `svHittingSet k α S ⊆ F^n` obtained by evaluating `SV_k` on all
`2k`-tuples `(y, z) ∈ S^k × S^k`. -/
noncomputable def svHittingSet {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) (S : Finset F) : Finset (Fin n → F) :=
  (gridPoints (k + k) S).image fun p =>
    svPoint k α (fun j => p (finSumFinEquiv (Sum.inl j)))
      (fun j => p (finSumFinEquiv (Sum.inr j)))

/-- Exact cardinality bound for `svHittingSet k α S`: at most `|S|^(2 * k)`. -/
theorem card_svHittingSet_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (k : Nat) (α : Fin n ↪ F) (S : Finset F) :
    (svHittingSet k α S).card ≤ S.card ^ (2 * k) := by
  calc (svHittingSet k α S).card
      ≤ (gridPoints (k + k) S).card := Finset.card_image_le
    _ = S.card ^ (k + k) := card_gridPoints (k + k) S
    _ = S.card ^ (2 * k) := by rw [two_mul]

/-- **Schwartz–Zippel Hitting-Set Lifting (`sv15_hsg_nonzero_of_evalSV_ne_zero`):**
Whenever `evalSV k α P ≠ 0`, `P.totalDegree ≤ d`, and `d * n < |S|`, the explicit hitting set
`svHittingSet k α S` (of size `≤ |S|^(2 * k)`) contains a point `a` with `P(a) ≠ 0`. -/
theorem sv15_hsg_nonzero_of_evalSV_ne_zero {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (k : Nat) (α : Fin n ↪ F) {P : MvPolynomial (Fin n) F}
    (hSV : evalSV k α P ≠ 0) (hd : P.totalDegree ≤ d)
    {S : Finset F} (hS : d * n < S.card) :
    ∃ a ∈ svHittingSet k α S, MvPolynomial.eval a P ≠ 0 := by
  let Q : MvPolynomial (Fin (k + k)) F := MvPolynomial.rename finSumFinEquiv (evalSV k α P)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hSV
    exact MvPolynomial.rename_injective finSumFinEquiv finSumFinEquiv.injective
      (by simpa [Q] using h0)
  have hQ_deg : Q.totalDegree ≤ d * n := by
    calc Q.totalDegree
        ≤ (evalSV k α P).totalDegree := MvPolynomial.totalDegree_rename_le finSumFinEquiv _
      _ ≤ P.totalDegree * n := totalDegree_evalSV_le k α P
      _ ≤ d * n := Nat.mul_le_mul_right n hd
  obtain ⟨p, hp_mem, hp_nz⟩ := schwartz_zippel_nonzero_point_exists hQ_ne hQ_deg hS
  refine ⟨svPoint k α (fun j => p (finSumFinEquiv (Sum.inl j)))
      (fun j => p (finSumFinEquiv (Sum.inr j))),
    Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩, ?_⟩
  rw [← eval_evalSV]
  have hren : MvPolynomial.eval p Q =
      MvPolynomial.eval (Sum.elim (fun j => p (finSumFinEquiv (Sum.inl j)))
        (fun j => p (finSumFinEquiv (Sum.inr j)))) (evalSV k α P) := by
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun f => MvPolynomial.eval f (evalSV k α P)) ?_
    funext u; cases u <;> rfl
  rwa [← hren]

end SVGenerator

/-! ## Section 2: Coprime-Polynomial Disjoint-Sum Splitting & Single-ROF `SV_1` Non-Vanishing -/

section SingleROFSV1

/-- Univariate-in-`Z` representation of `SV_1` over `Polynomial F` (the variable `Y`):
maps `X i ↦ C (svLagrange α i) * X` in `Polynomial (Polynomial F)`. -/
noncomputable def evalSV1Poly {F : Type*} [Field F] {n : Nat} (α : Fin n ↪ F) :
    MvPolynomial (Fin n) F →+* Polynomial (Polynomial F) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) fun i =>
    Polynomial.C (svLagrange α i) * Polynomial.X

/-- `evalSV 1 α P = 0` implies `evalSV1Poly α P = 0`. -/
theorem evalSV1Poly_eq_zero_of_evalSV_eq_zero {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) {P : MvPolynomial (Fin n) F} (h0 : evalSV 1 α P = 0) :
    evalSV1Poly α P = 0 := by
  let φ : MvPolynomial (Fin 1 ⊕ Fin 1) F →+* Polynomial (Polynomial F) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) fun u =>
      match u with
      | Sum.inl _ => Polynomial.C Polynomial.X
      | Sum.inr _ => Polynomial.X
  have hcomp : ∀ Q : MvPolynomial (Fin n) F, φ (evalSV 1 α Q) = evalSV1Poly α Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [φ, evalSV, evalSV1Poly]
    | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p i ih =>
        rw [map_mul, map_mul, ih, map_mul]
        congr 1
        simp only [evalSV, evalSV1Poly, MvPolynomial.eval₂Hom_X', svGenPoly, Fin.sum_univ_one,
          map_mul, φ]
        congr 1
        induction svLagrange α i using Polynomial.induction_on' with
        | add a b iha ihb => simp [map_add, iha, ihb]
        | monomial m c =>
            simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
              MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply, φ]
            rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [← hcomp P, h0, map_zero]

/-- Two linear factors `X - C a` and `X - C b` with `a ≠ b` are coprime in `Polynomial F`. -/
theorem isCoprime_X_sub_C_of_ne {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
          simp only [map_sub]; ring
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

/-- Disjoint subsets `V₁, V₂ ⊆ Fin n` have coprime subset vanishing polynomials. -/
theorem isCoprime_svSubVanishPoly_of_disjoint {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) {V₁ V₂ : Finset (Fin n)} (hd : Disjoint V₁ V₂) :
    IsCoprime (svSubVanishPoly α V₁) (svSubVanishPoly α V₂) := by
  unfold svSubVanishPoly
  refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj => ?_
  have hij : i ≠ j := fun h => Finset.disjoint_left.mp hd hi (h ▸ hj)
  exact isCoprime_X_sub_C_of_ne fun h => hij (α.injective h)

/-- Key Lagrange product identity on any subset `S ⊆ V`:
`svSubVanishPoly α V * ∏ i ∈ S, svLagrange α i =
  (svVanishPoly α) ^ S.card * (C (∏ i ∈ S, svLagrangeScale α i) * svSubVanishPoly α (V \ S))`. -/
theorem svSubVanishPoly_mul_prod_svLagrange {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) {V S : Finset (Fin n)} (hSV : S ⊆ V) :
    svSubVanishPoly α V * (∏ i ∈ S, svLagrange α i) =
      (svVanishPoly α) ^ S.card *
        (Polynomial.C (∏ i ∈ S, svLagrangeScale α i) * svSubVanishPoly α (V \ S)) := by
  have hsplit : svSubVanishPoly α V = svSubVanishPoly α S * svSubVanishPoly α (V \ S) := by
    unfold svSubVanishPoly
    rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hSV]
  have hS : svSubVanishPoly α S * (∏ i ∈ S, svLagrange α i) =
      Polynomial.C (∏ i ∈ S, svLagrangeScale α i) * (svVanishPoly α) ^ S.card := by
    unfold svSubVanishPoly
    rw [← Finset.prod_mul_distrib]
    have hpt : (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) * svLagrange α i) =
        ∏ i ∈ S, (Polynomial.C (svLagrangeScale α i) * svVanishPoly α) :=
      Finset.prod_congr rfl fun i _ => X_sub_C_mul_svLagrange α i
    rw [hpt, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  calc svSubVanishPoly α V * (∏ i ∈ S, svLagrange α i)
      = (svSubVanishPoly α S * (∏ i ∈ S, svLagrange α i)) * svSubVanishPoly α (V \ S) := by
          rw [hsplit]; ring
    _ = (svVanishPoly α) ^ S.card *
          (Polynomial.C (∏ i ∈ S, svLagrangeScale α i) * svSubVanishPoly α (V \ S)) := by
          rw [hS]; ring

/-- Exact coefficient of `Z^d` in `evalSV1Poly α P` for a multilinear polynomial `P`:
equals `∑ m ∈ P.support with m.support.card = d, C (P.coeff m) * ∏ i ∈ m.support, svLagrange α i`. -/
theorem coeff_evalSV1Poly_of_isMultilinear {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) {P : MvPolynomial (Fin n) F} (hP : IsMultilinear P) (d : Nat) :
    (evalSV1Poly α P).coeff d =
      ∑ m ∈ P.support.filter (fun m => m.support.card = d),
        Polynomial.C (P.coeff m) * ∏ i ∈ m.support, svLagrange α i := by
  classical
  have hPeq : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := MvPolynomial.as_sum P
  have hterm : ∀ m ∈ P.support,
      evalSV1Poly α (MvPolynomial.monomial m (P.coeff m)) =
        Polynomial.C (Polynomial.C (P.coeff m) * ∏ i ∈ m.support, svLagrange α i) *
          Polynomial.X ^ m.support.card := by
    intro m hm
    rw [MvPolynomial.monomial_eq, map_mul, evalSV1Poly, MvPolynomial.eval₂Hom_C,
      Finsupp.prod, map_prod]
    have hprod : (∏ i ∈ m.support,
        (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
          (fun j => Polynomial.C (svLagrange α j) * Polynomial.X))
          (MvPolynomial.X i ^ m i)) =
        Polynomial.C (∏ i ∈ m.support, svLagrange α i) * Polynomial.X ^ m.support.card := by
      have h1 : ∀ i ∈ m.support,
          (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
            (fun j => Polynomial.C (svLagrange α j) * Polynomial.X))
            (MvPolynomial.X i ^ m i) =
          Polynomial.C (svLagrange α i) * Polynomial.X := by
        intro i hi
        have hmi : m i = 1 := Nat.le_antisymm (hP m hm i)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        rw [hmi, pow_one, MvPolynomial.eval₂Hom_X']
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    rw [hprod]
    simp only [RingHom.comp_apply, map_mul]
    ring
  conv_lhs => rw [hPeq, map_sum, Polynomial.finsetSum_coeff]
  have hsum : (∑ m ∈ P.support, (evalSV1Poly α (MvPolynomial.monomial m (P.coeff m))).coeff d) =
      ∑ m ∈ P.support,
        if m.support.card = d then Polynomial.C (P.coeff m) * ∏ i ∈ m.support, svLagrange α i
        else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hterm m hm, Polynomial.coeff_C_mul_X_pow]
    by_cases hcd : d = m.support.card
    · subst hcd; simp
    · simp [hcd, Ne.symm hcd]
  rw [hsum, Finset.sum_filter]

/-- Clearing the subset vanishing denominator on `(evalSV1Poly α P).coeff d` produces a polynomial
`A` satisfying `svSubVanishPoly α V * (evalSV1Poly α P).coeff d = (svVanishPoly α)^d * A` with
`A = 0 ∨ A.natDegree < V.card` whenever `d ≥ 1` and `P.vars ⊆ V`. -/
theorem svSubVanishPoly_mul_coeff_evalSV1Poly {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) {V : Finset (Fin n)} {P : MvPolynomial (Fin n) F}
    (hP : IsMultilinear P) (hV : P.vars ⊆ V) {d : Nat} (hd : 1 ≤ d) :
    ∃ A : Polynomial F,
      svSubVanishPoly α V * (evalSV1Poly α P).coeff d = (svVanishPoly α) ^ d * A ∧
      (A = 0 ∨ A.natDegree < V.card) := by
  classical
  let M := P.support.filter (fun m => m.support.card = d)
  let A : Polynomial F := ∑ m ∈ M,
    Polynomial.C (P.coeff m * ∏ i ∈ m.support, svLagrangeScale α i) *
      svSubVanishPoly α (V \ m.support)
  refine ⟨A, ?_, ?_⟩
  · rw [coeff_evalSV1Poly_of_isMultilinear α hP d, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmP : m ∈ P.support := (Finset.mem_filter.mp hm).1
    have hmc : m.support.card = d := (Finset.mem_filter.mp hm).2
    have hmV : m.support ⊆ V := fun i hi =>
      hV ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hmP, hi⟩)
    have hkey := svSubVanishPoly_mul_prod_svLagrange α hmV
    rw [hmc] at hkey
    calc svSubVanishPoly α V * (Polynomial.C (P.coeff m) * ∏ i ∈ m.support, svLagrange α i)
        = Polynomial.C (P.coeff m) * (svSubVanishPoly α V * ∏ i ∈ m.support, svLagrange α i) := by
            ring
      _ = Polynomial.C (P.coeff m) *
            ((svVanishPoly α) ^ d *
              (Polynomial.C (∏ i ∈ m.support, svLagrangeScale α i) *
                svSubVanishPoly α (V \ m.support))) := by rw [hkey]
      _ = (svVanishPoly α) ^ d *
            (Polynomial.C (P.coeff m * ∏ i ∈ m.support, svLagrangeScale α i) *
              svSubVanishPoly α (V \ m.support)) := by
            rw [map_mul]; ring
  · by_cases hA0 : A = 0
    · exact Or.inl hA0
    · right
      have hMne : M.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hA0 (by simp [A, hempty])
      have hVpos : 0 < V.card := by
        rcases hMne with ⟨m, hm⟩
        have hmP : m ∈ P.support := (Finset.mem_filter.mp hm).1
        have hmc : m.support.card = d := (Finset.mem_filter.mp hm).2
        have hmV : m.support ⊆ V := fun i hi =>
          hV ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hmP, hi⟩)
        have hle := Finset.card_le_card hmV
        omega
      refine (Polynomial.natDegree_sum_le M _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨hVpos, fun m hm => ?_⟩
      have hmP : m ∈ P.support := (Finset.mem_filter.mp hm).1
      have hmc : m.support.card = d := (Finset.mem_filter.mp hm).2
      have hmV : m.support ⊆ V := fun i hi =>
        hV ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hmP, hi⟩)
      have hcard_sdiff : (V \ m.support).card = V.card - d := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hmV, hmc]
      calc (Polynomial.C (P.coeff m * ∏ i ∈ m.support, svLagrangeScale α i) *
              svSubVanishPoly α (V \ m.support)).natDegree
          ≤ (Polynomial.C (P.coeff m * ∏ i ∈ m.support, svLagrangeScale α i)).natDegree +
              (svSubVanishPoly α (V \ m.support)).natDegree := Polynomial.natDegree_mul_le
        _ = 0 + (V \ m.support).card := by
            rw [Polynomial.natDegree_C, svSubVanishPoly_natDegree]
        _ = V.card - d := by rw [zero_add, hcard_sdiff]
        _ < V.card := by omega

/-- **Coprime-Polynomial Disjoint-Sum Splitting (`sv15_disjoint_multilinear_coeff_split`):**
If `P₁, P₂` are multilinear polynomials on disjoint variable sets `V₁, V₂` and their `Z^d`
coefficients under `SV_1` cancel (`d ≥ 1`), then BOTH `Z^d` coefficients vanish individually. -/
theorem sv15_disjoint_multilinear_coeff_split {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) {V₁ V₂ : Finset (Fin n)} (hd : Disjoint V₁ V₂)
    {P₁ P₂ : MvPolynomial (Fin n) F} (hml1 : IsMultilinear P₁) (hml2 : IsMultilinear P₂)
    (hV1 : P₁.vars ⊆ V₁) (hV2 : P₂.vars ⊆ V₂) {d : Nat} (hd1 : 1 ≤ d)
    (hsum : (evalSV1Poly α P₁).coeff d + (evalSV1Poly α P₂).coeff d = 0) :
    (evalSV1Poly α P₁).coeff d = 0 ∧ (evalSV1Poly α P₂).coeff d = 0 := by
  obtain ⟨A₁, hA₁_eq, hA₁_deg⟩ := svSubVanishPoly_mul_coeff_evalSV1Poly α hml1 hV1 hd1
  obtain ⟨A₂, hA₂_eq, hA₂_deg⟩ := svSubVanishPoly_mul_coeff_evalSV1Poly α hml2 hV2 hd1
  have hQne : (svVanishPoly α) ^ d ≠ 0 := pow_ne_zero d (svVanishPoly_monic α).ne_zero
  have hrel : (svVanishPoly α) ^ d * (svSubVanishPoly α V₂ * A₁ + svSubVanishPoly α V₁ * A₂) = 0 := by
    calc (svVanishPoly α) ^ d * (svSubVanishPoly α V₂ * A₁ + svSubVanishPoly α V₁ * A₂)
        = svSubVanishPoly α V₂ * ((svVanishPoly α) ^ d * A₁) +
            svSubVanishPoly α V₁ * ((svVanishPoly α) ^ d * A₂) := by ring
      _ = svSubVanishPoly α V₂ * (svSubVanishPoly α V₁ * (evalSV1Poly α P₁).coeff d) +
            svSubVanishPoly α V₁ * (svSubVanishPoly α V₂ * (evalSV1Poly α P₂).coeff d) := by
            rw [← hA₁_eq, ← hA₂_eq]
      _ = svSubVanishPoly α V₁ * svSubVanishPoly α V₂ *
            ((evalSV1Poly α P₁).coeff d + (evalSV1Poly α P₂).coeff d) := by ring
      _ = 0 := by rw [hsum, mul_zero]
  have hlin : svSubVanishPoly α V₂ * A₁ + svSubVanishPoly α V₁ * A₂ = 0 :=
    (mul_eq_zero.mp hrel).resolve_left hQne
  have hdvd_mul : svSubVanishPoly α V₁ ∣ svSubVanishPoly α V₂ * A₁ := by
    refine ⟨-A₂, ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left hlin
  have hcop := isCoprime_svSubVanishPoly_of_disjoint α hd
  have hdvd : svSubVanishPoly α V₁ ∣ A₁ := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hA₁0 : A₁ = 0 := by
    rcases hA₁_deg with h0 | hlt
    · exact h0
    · by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [svSubVanishPoly_natDegree] at hle
      omega
  have h1 : (evalSV1Poly α P₁).coeff d = 0 := by
    rw [hA₁0, mul_zero] at hA₁_eq
    exact (mul_eq_zero.mp hA₁_eq).resolve_left (svSubVanishPoly_monic α V₁).ne_zero
  have h2 : (evalSV1Poly α P₂).coeff d = 0 := by
    rw [h1, zero_add] at hsum; exact hsum
  exact ⟨h1, h2⟩

/-- Constant term (`coeff 0`) of `evalSV1Poly α P` equals `C (eval 0 P)`. -/
theorem coeff_zero_evalSV1Poly {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (P : MvPolynomial (Fin n) F) :
    (evalSV1Poly α P).coeff 0 = Polynomial.C (MvPolynomial.eval 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalSV1Poly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, evalSV1Poly, MvPolynomial.eval₂Hom_X', ← evalSV1Poly, ← mul_assoc]
      simp

/-- **Single-ROF + Constant `SV_1` Non-Vanishing (`sv15_single_rof_addConst_SV1_nonzero`):**
For every read-once expression `e` over `F` and every scalar `c : F`, if
`evalSV1Poly α (e.toMvPoly + C c) = 0`, then `e.toMvPoly + C c = 0`. -/
theorem sv15_single_rof_addConst_SV1_nonzero {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) :
    ∀ {e : ROFExpr F (Fin n)}, e.IsReadOnce →
      ∀ c : F, evalSV1Poly α (e.toMvPoly + MvPolynomial.C c) = 0 →
        e.toMvPoly + MvPolynomial.C c = 0
  | .const a, _, c, h0 => by
      have hcz := congrArg (fun p => p.coeff 0) h0
      rw [coeff_zero_evalSV1Poly, Polynomial.coeff_zero, map_add, MvPolynomial.eval_C] at hcz
      have hac : a + c = 0 := Polynomial.C_injective (by simpa [ROFExpr.toMvPoly] using hcz)
      simp [ROFExpr.toMvPoly, ← map_add, hac]
  | .affine a i b, _, c, h0 => by
      have hcz := congrArg (fun p => p.coeff 0) h0
      rw [coeff_zero_evalSV1Poly, Polynomial.coeff_zero] at hcz
      have hbc : b + c = 0 := Polynomial.C_injective (by simpa [ROFExpr.toMvPoly] using hcz)
      have hc1 := congrArg (fun p => p.coeff 1) h0
      have h1 : (evalSV1Poly α ((ROFExpr.affine a i b).toMvPoly + MvPolynomial.C c)).coeff 1 =
          Polynomial.C a * svLagrange α i := by
        simp only [ROFExpr.toMvPoly, map_add, map_mul, evalSV1Poly, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', RingHom.comp_apply, Polynomial.coeff_add, Polynomial.coeff_C,
          show (1 : Nat) ≠ 0 by decide, ↓reduceIte, add_zero]
        rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X]
        simp
      rw [h1, Polynomial.coeff_zero] at hc1
      have hev := congrArg (Polynomial.eval (α i)) hc1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, svLagrange_eval_self, mul_one,
        Polynomial.eval_zero] at hev
      rw [ROFExpr.toMvPoly, hev, map_zero, zero_mul, zero_add, ← map_add, hbc, map_zero]
  | .add l r, ⟨hd, hl, hr⟩, c, h0 => by
      let c₁ : F := l.eval 0
      let c₂ : F := r.eval 0
      have hcz := congrArg (fun p => p.coeff 0) h0
      rw [coeff_zero_evalSV1Poly, Polynomial.coeff_zero, ROFExpr.toMvPoly, map_add, map_add,
        map_add, MvPolynomial.eval_C, ROFExpr.eval_toMvPoly, ROFExpr.eval_toMvPoly] at hcz
      have hcsum : c₁ + c₂ + c = 0 := Polynomial.C_injective (by simpa [c₁, c₂] using hcz)
      have hc' : -c₁ + -c₂ = c := by
        have hneg : c = -(c₁ + c₂) := eq_neg_of_add_eq_zero_right hcsum
        rw [hneg]; ring
      have hP1 : evalSV1Poly α (l.toMvPoly + MvPolynomial.C (-c₁)) = 0 := by
        refine Polynomial.ext fun d => ?_
        rw [Polynomial.coeff_zero]
        cases d with
        | zero =>
            rw [coeff_zero_evalSV1Poly, map_add, ROFExpr.eval_toMvPoly, MvPolynomial.eval_C]
            simp [c₁]
        | succ d' =>
            have hsum_d : (evalSV1Poly α (l.toMvPoly + MvPolynomial.C (-c₁))).coeff (d' + 1) +
                (evalSV1Poly α (r.toMvPoly + MvPolynomial.C (-c₂))).coeff (d' + 1) = 0 := by
              have hrew : (l.toMvPoly + MvPolynomial.C (-c₁)) +
                  (r.toMvPoly + MvPolynomial.C (-c₂)) =
                  (ROFExpr.add l r).toMvPoly + MvPolynomial.C c := by
                simp only [ROFExpr.toMvPoly]
                calc (l.toMvPoly + MvPolynomial.C (-c₁)) + (r.toMvPoly + MvPolynomial.C (-c₂))
                    = l.toMvPoly + r.toMvPoly + MvPolynomial.C (-c₁ + -c₂) := by rw [map_add]; ring
                  _ = l.toMvPoly + r.toMvPoly + MvPolynomial.C c := by rw [hc']
              rw [← Polynomial.coeff_add, ← map_add, hrew, h0, Polynomial.coeff_zero]
            have hml1 := isMultilinear_add (ROFExpr.isMultilinear_toMvPoly hl) (isMultilinear_C (-c₁))
            have hml2 := isMultilinear_add (ROFExpr.isMultilinear_toMvPoly hr) (isMultilinear_C (-c₂))
            have hV1 : (l.toMvPoly + MvPolynomial.C (-c₁)).vars ⊆ l.vars :=
              (MvPolynomial.vars_add_subset _ _).trans (by
                simp only [MvPolynomial.vars_C, Finset.union_empty]
                exact ROFExpr.vars_toMvPoly_subset l)
            have hV2 : (r.toMvPoly + MvPolynomial.C (-c₂)).vars ⊆ r.vars :=
              (MvPolynomial.vars_add_subset _ _).trans (by
                simp only [MvPolynomial.vars_C, Finset.union_empty]
                exact ROFExpr.vars_toMvPoly_subset r)
            exact (sv15_disjoint_multilinear_coeff_split α hd hml1 hml2 hV1 hV2
              (Nat.succ_pos d') hsum_d).1
      have hP2 : evalSV1Poly α (r.toMvPoly + MvPolynomial.C (-c₂)) = 0 := by
        have hrew : (l.toMvPoly + MvPolynomial.C (-c₁)) +
            (r.toMvPoly + MvPolynomial.C (-c₂)) =
            (ROFExpr.add l r).toMvPoly + MvPolynomial.C c := by
          simp only [ROFExpr.toMvPoly]
          calc (l.toMvPoly + MvPolynomial.C (-c₁)) + (r.toMvPoly + MvPolynomial.C (-c₂))
              = l.toMvPoly + r.toMvPoly + MvPolynomial.C (-c₁ + -c₂) := by rw [map_add]; ring
            _ = l.toMvPoly + r.toMvPoly + MvPolynomial.C c := by rw [hc']
        have := congrArg (evalSV1Poly α) hrew
        rw [map_add, hP1, zero_add, h0] at this
        exact this
      have hl0 := sv15_single_rof_addConst_SV1_nonzero α hl (-c₁) hP1
      have hr0 := sv15_single_rof_addConst_SV1_nonzero α hr (-c₂) hP2
      simp only [ROFExpr.toMvPoly]
      calc l.toMvPoly + r.toMvPoly + MvPolynomial.C c
          = l.toMvPoly + r.toMvPoly + MvPolynomial.C (-c₁ + -c₂) := by rw [hc']
        _ = (l.toMvPoly + MvPolynomial.C (-c₁)) + (r.toMvPoly + MvPolynomial.C (-c₂)) := by
              rw [map_add]; ring
        _ = 0 := by rw [hl0, hr0, add_zero]
  | .mul l r, ⟨hd, hl, hr⟩, c, h0 => by
      simp only [ROFExpr.toMvPoly, map_add, map_mul] at h0
      have hprod : evalSV1Poly α l.toMvPoly * evalSV1Poly α r.toMvPoly =
          Polynomial.C (Polynomial.C (-c)) := by
        have hC : evalSV1Poly α (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
          simp [evalSV1Poly]
        rw [hC] at h0
        calc evalSV1Poly α l.toMvPoly * evalSV1Poly α r.toMvPoly
            = -(Polynomial.C (Polynomial.C c)) := eq_neg_of_add_eq_zero_left h0
          _ = Polynomial.C (Polynomial.C (-c)) := by simp
      by_cases hc : c = 0
      · subst hc
        simp only [neg_zero, map_zero] at hprod
        rcases mul_eq_zero.mp hprod with hl0 | hr0
        · have hlz := sv15_single_rof_addConst_SV1_nonzero α hl 0 (by simpa using hl0)
          simp [ROFExpr.toMvPoly, by simpa using hlz]
        · have hrz := sv15_single_rof_addConst_SV1_nonzero α hr 0 (by simpa using hr0)
          simp [ROFExpr.toMvPoly, by simpa using hrz]
      · have hprod_ne : evalSV1Poly α l.toMvPoly * evalSV1Poly α r.toMvPoly ≠ 0 := by
          rw [hprod]
          intro hzero
          have h1 : Polynomial.C (-c) = (0 : Polynomial F) :=
            Polynomial.C_injective (by simpa using hzero)
          have h2 : -c = (0 : F) := Polynomial.C_injective (by simpa using h1)
          exact hc (neg_eq_zero.mp h2)
        have hl_ne : evalSV1Poly α l.toMvPoly ≠ 0 := left_ne_zero_of_mul hprod_ne
        have hr_ne : evalSV1Poly α r.toMvPoly ≠ 0 := right_ne_zero_of_mul hprod_ne
        have hdeg_add := Polynomial.natDegree_mul hl_ne hr_ne
        rw [hprod, Polynomial.natDegree_C] at hdeg_add
        have hdl0 : (evalSV1Poly α l.toMvPoly).natDegree = 0 := by omega
        have hdr0 : (evalSV1Poly α r.toMvPoly).natDegree = 0 := by omega
        obtain ⟨p₁, hp₁⟩ := Polynomial.natDegree_eq_zero.mp hdl0
        obtain ⟨p₂, hp₂⟩ := Polynomial.natDegree_eq_zero.mp hdr0
        have hp_mul : p₁ * p₂ = Polynomial.C (-c) := by
          apply Polynomial.C_injective
          rw [map_mul, hp₁, hp₂, hprod]
        have hp_ne : p₁ * p₂ ≠ 0 := by
          rw [hp_mul]
          intro hzero
          have h2 : -c = (0 : F) := Polynomial.C_injective (by simpa using hzero)
          exact hc (neg_eq_zero.mp h2)
        have hp1_ne : p₁ ≠ 0 := left_ne_zero_of_mul hp_ne
        have hp2_ne : p₂ ≠ 0 := right_ne_zero_of_mul hp_ne
        have hp_deg := Polynomial.natDegree_mul hp1_ne hp2_ne
        rw [hp_mul, Polynomial.natDegree_C] at hp_deg
        obtain ⟨d₁, hd₁⟩ := Polynomial.natDegree_eq_zero.mp (by omega : p₁.natDegree = 0)
        obtain ⟨d₂, hd₂⟩ := Polynomial.natDegree_eq_zero.mp (by omega : p₂.natDegree = 0)
        have hd_mul : d₁ * d₂ = -c := by
          apply Polynomial.C_injective
          rw [map_mul, hd₁, hd₂, hp_mul]
        have hl_sv : evalSV1Poly α (l.toMvPoly + MvPolynomial.C (-d₁)) = 0 := by
          rw [map_add, ← hp₁, ← hd₁]
          simp [evalSV1Poly]
        have hr_sv : evalSV1Poly α (r.toMvPoly + MvPolynomial.C (-d₂)) = 0 := by
          rw [map_add, ← hp₂, ← hd₂]
          simp [evalSV1Poly]
        have hl_eq : l.toMvPoly = MvPolynomial.C d₁ := by
          have := sv15_single_rof_addConst_SV1_nonzero α hl (-d₁) hl_sv
          calc l.toMvPoly = (l.toMvPoly + MvPolynomial.C (-d₁)) + MvPolynomial.C d₁ := by
                rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
            _ = MvPolynomial.C d₁ := by rw [this, zero_add]
        have hr_eq : r.toMvPoly = MvPolynomial.C d₂ := by
          have := sv15_single_rof_addConst_SV1_nonzero α hr (-d₂) hr_sv
          calc r.toMvPoly = (r.toMvPoly + MvPolynomial.C (-d₂)) + MvPolynomial.C d₂ := by
                rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
            _ = MvPolynomial.C d₂ := by rw [this, zero_add]
        simp only [ROFExpr.toMvPoly, hl_eq, hr_eq, ← map_mul, ← map_add, hd_mul, neg_add_cancel,
          map_zero]

/-- **Single-ROF `SV_1` Non-Vanishing (`sv15_single_rof_SV1_nonzero`):**
Every nonzero read-once formula `Φ : ROF F (Fin n)` remains nonzero under `SV_1`. -/
theorem sv15_single_rof_SV1_nonzero {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (Φ : ROF F (Fin n)) (hne : Φ.toMvPoly ≠ 0) :
    evalSV 1 α Φ.toMvPoly ≠ 0 := by
  intro h0
  have h1 := evalSV1Poly_eq_zero_of_evalSV_eq_zero α h0
  have h2 := sv15_single_rof_addConst_SV1_nonzero α Φ.readOnce 0 (by simpa [ROF.toMvPoly] using h1)
  exact hne (by simpa [ROF.toMvPoly] using h2)

/-- Ambient function field `K = Frac(F[Y, Z])` carrying the universal simultaneous justifying point
for all read-once formulas over `F`. -/
abbrev SVJustifyField (F : Type*) [Field F] : Type _ :=
  FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) F)

/-- Canonical field embedding `F →+* SVJustifyField F`. -/
noncomputable def svBaseToJustify {F : Type*} [Field F] : F →+* SVJustifyField F :=
  (algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F)).comp MvPolynomial.C

/-- `svBaseToJustify` is injective (field homomorphism). -/
theorem svBaseToJustify_injective {F : Type*} [Field F] :
    Function.Injective (svBaseToJustify (F := F)) := by
  intro a b hab
  exact MvPolynomial.C_injective (Fin 1 ⊕ Fin 1) F
    (IsFractionRing.injective (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F) hab)

/-- Universal simultaneous justifying assignment `a_i = L_i(Y) * Z` in `SVJustifyField F`. -/
noncomputable def svUniversalJustifyPoint {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) : Fin n → SVJustifyField F :=
  fun i => algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F) (svGenPoly 1 α i)

/-- Evaluating `MvPolynomial.map svBaseToJustify P` at `svUniversalJustifyPoint α` equals the image
of `evalSV 1 α P` in `SVJustifyField F`. -/
theorem eval_svUniversalJustifyPoint {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval (svUniversalJustifyPoint α) (MvPolynomial.map svBaseToJustify P) =
      algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F) (evalSV 1 α P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [svBaseToJustify, evalSV]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      simp [map_mul, ih, svUniversalJustifyPoint, evalSV]

/-- **Universal Simultaneous Justification Theorem (`sv15_universal_justifying_point`):**
Over `K = SVJustifyField F`, `svUniversalJustifyPoint α` is a justifying assignment for EVERY
read-once expression `e : ROFExpr F (Fin n)` simultaneously. -/
theorem sv15_universal_justifying_point_expr {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) :
    ∀ {e : ROFExpr F (Fin n)}, e.IsReadOnce →
      ((e.map svBaseToJustify).shift (svUniversalJustifyPoint α)).IsZeroJustified
  | .const _, _ => trivial
  | .affine a i b, hro => by
      intro hne
      have hneF : (ROFExpr.affine a i b).toMvPoly ≠ 0 := by
        intro h0
        apply hne
        change ((ROFExpr.affine a i b).map svBaseToJustify |>.shift
          (svUniversalJustifyPoint α)).toMvPoly = 0
        rw [ROFExpr.toMvPoly_shift, ROFExpr.toMvPoly_map, h0, map_zero, map_zero]
      have hSV : evalSV 1 α (ROFExpr.affine a i b).toMvPoly ≠ 0 :=
        sv15_single_rof_SV1_nonzero α ⟨.affine a i b, hro⟩ hneF
      have hev : ((ROFExpr.affine a i b).map svBaseToJustify |>.shift
          (svUniversalJustifyPoint α)).eval 0 =
          algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F)
            (evalSV 1 α (ROFExpr.affine a i b).toMvPoly) := by
        rw [← ROFExpr.eval_toMvPoly, ROFExpr.toMvPoly_shift, ROFExpr.toMvPoly_map,
          eval_shiftPoly, ← eval_svUniversalJustifyPoint]
        refine congrArg (fun f => MvPolynomial.eval f _) ?_
        funext j; simp
      have hinj := IsFractionRing.injective (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F)
      have hnz : ((ROFExpr.affine a i b).map svBaseToJustify |>.shift
          (svUniversalJustifyPoint α)).eval 0 ≠ 0 := by
        rw [hev]
        intro h0
        exact hSV (hinj (by simpa using h0))
      simpa [ROFExpr.map, ROFExpr.shift, ROFExpr.eval] using hnz
  | .add l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, sv15_universal_justifying_point_expr α hl,
        sv15_universal_justifying_point_expr α hr⟩
      intro hne
      have hneF : (ROFExpr.add l r).toMvPoly ≠ 0 := by
        intro h0
        apply hne
        change (((ROFExpr.add l r).map svBaseToJustify).shift
          (svUniversalJustifyPoint α)).toMvPoly = 0
        rw [ROFExpr.toMvPoly_shift, ROFExpr.toMvPoly_map, h0, map_zero, map_zero]
      have hSV : evalSV 1 α (ROFExpr.add l r).toMvPoly ≠ 0 :=
        sv15_single_rof_SV1_nonzero α ⟨.add l r, ⟨hd, hl, hr⟩⟩ hneF
      have hev : (((ROFExpr.add l r).map svBaseToJustify).shift
          (svUniversalJustifyPoint α)).eval 0 =
          algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F)
            (evalSV 1 α (ROFExpr.add l r).toMvPoly) := by
        rw [← ROFExpr.eval_toMvPoly, ROFExpr.toMvPoly_shift, ROFExpr.toMvPoly_map,
          eval_shiftPoly, ← eval_svUniversalJustifyPoint]
        refine congrArg (fun f => MvPolynomial.eval f _) ?_
        funext j; simp
      have hinj := IsFractionRing.injective (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F)
      change (((ROFExpr.add l r).map svBaseToJustify).shift
        (svUniversalJustifyPoint α)).eval 0 ≠ 0
      rw [hev]
      intro h0
      exact hSV (hinj (by simpa using h0))
  | .mul l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, sv15_universal_justifying_point_expr α hl,
        sv15_universal_justifying_point_expr α hr⟩
      intro hne
      have hneF : (ROFExpr.mul l r).toMvPoly ≠ 0 := by
        intro h0
        apply hne
        change (((ROFExpr.mul l r).map svBaseToJustify).shift
          (svUniversalJustifyPoint α)).toMvPoly = 0
        rw [ROFExpr.toMvPoly_shift, ROFExpr.toMvPoly_map, h0, map_zero, map_zero]
      have hSV : evalSV 1 α (ROFExpr.mul l r).toMvPoly ≠ 0 :=
        sv15_single_rof_SV1_nonzero α ⟨.mul l r, ⟨hd, hl, hr⟩⟩ hneF
      have hev : (((ROFExpr.mul l r).map svBaseToJustify).shift
          (svUniversalJustifyPoint α)).eval 0 =
          algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F)
            (evalSV 1 α (ROFExpr.mul l r).toMvPoly) := by
        rw [← ROFExpr.eval_toMvPoly, ROFExpr.toMvPoly_shift, ROFExpr.toMvPoly_map,
          eval_shiftPoly, ← eval_svUniversalJustifyPoint]
        refine congrArg (fun f => MvPolynomial.eval f _) ?_
        funext j; simp
      have hinj := IsFractionRing.injective (MvPolynomial (Fin 1 ⊕ Fin 1) F) (SVJustifyField F)
      change (((ROFExpr.mul l r).map svBaseToJustify).shift
        (svUniversalJustifyPoint α)).eval 0 ≠ 0
      rw [hev]
      intro h0
      exact hSV (hinj (by simpa using h0))

/-- Bundled version: `svUniversalJustifyPoint α` is a justifying assignment for every
`Φ : ROF F (Fin n)`. -/
theorem sv15_universal_justifying_point {F : Type*} [Field F] {n : Nat}
    (α : Fin n ↪ F) (Φ : ROF F (Fin n)) :
    (Φ.map svBaseToJustify).IsJustifying (svUniversalJustifyPoint α) :=
  sv15_universal_justifying_point_expr α Φ.readOnce

end SingleROFSV1

/-! ## Section 3: `t`-Defective ROFs, Minimum Monomial Degree, & Hardness of Representation -/

section HardnessOfRepresentation

/-- Ring homomorphism substituting scalar values `vals : Fin m → K` into the right coordinates
`Sum.inr s` while keeping the left coordinates `Sum.inl i` as variables `X i`. -/
noncomputable def evalRight {K : Type*} [CommRing K] {d m : Nat} (vals : Fin m → K) :
    MvPolynomial (Fin d ⊕ Fin m) K →+* MvPolynomial (Fin d) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun u =>
    match u with
    | Sum.inl i => MvPolynomial.X i
    | Sum.inr s => MvPolynomial.C (vals s)

/-- Evaluating `evalRight vals P` at `x : Fin d → K` equals evaluating `P` at `Sum.elim x vals`. -/
theorem eval_evalRight {K : Type*} [CommRing K] {d m : Nat}
    (vals : Fin m → K) (x : Fin d → K) (P : MvPolynomial (Fin d ⊕ Fin m) K) :
    MvPolynomial.eval x (evalRight vals P) = MvPolynomial.eval (Sum.elim x vals) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalRight]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
      rw [map_mul, map_mul, ih, map_mul]
      cases u <;> simp [evalRight]

/-- `evalRight vals` commutes with partial differentiation along any left variable `i : Fin d`. -/
theorem pderiv_evalRight {K : Type*} [CommRing K] {d m : Nat}
    (vals : Fin m → K) (i : Fin d) (P : MvPolynomial (Fin d ⊕ Fin m) K) :
    MvPolynomial.pderiv i (evalRight vals P) =
      evalRight vals (MvPolynomial.pderiv (Sum.inl i) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalRight]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih]
      cases u with
      | inl j =>
          by_cases hji : j = i
          · subst hji; simp [evalRight]
          · have hne : (Sum.inl j : Fin d ⊕ Fin m) ≠ Sum.inl i := fun h => hji (Sum.inl.inj h)
            simp [evalRight, MvPolynomial.pderiv_X_of_ne hji, MvPolynomial.pderiv_X_of_ne hne]
      | inr s =>
          have hne : (Sum.inr s : Fin d ⊕ Fin m) ≠ Sum.inl i := Sum.inr_ne_inl
          simp [evalRight, MvPolynomial.pderiv_X_of_ne hne]

/-- Every variable in `(evalRight vals P).vars` appears as a left variable in `P.vars`. -/
theorem mem_vars_evalRight_imp {K : Type*} [CommRing K] {d m : Nat}
    (vals : Fin m → K) {P : MvPolynomial (Fin d ⊕ Fin m) K} {i : Fin d}
    (hi : i ∈ (evalRight vals P).vars) :
    Sum.inl i ∈ P.vars := by
  have hPeq : P = ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := MvPolynomial.as_sum P
  rw [hPeq, map_sum] at hi
  have hsub := MvPolynomial.vars_sum_subset P.support
    (fun μ => evalRight vals (MvPolynomial.monomial μ (P.coeff μ))) hi
  rw [Finset.mem_biUnion] at hsub
  rcases hsub with ⟨μ, hμ, hiμ⟩
  rw [MvPolynomial.monomial_eq, map_mul, evalRight, MvPolynomial.eval₂Hom_C,
    Finsupp.prod, map_prod] at hiμ
  have hmul := MvPolynomial.vars_mul _ _ hiμ
  simp only [MvPolynomial.vars_C, Finset.empty_union] at hmul
  have hprod_sub : ∀ s : Finset (Fin d ⊕ Fin m),
      (∏ u ∈ s, evalRight vals (MvPolynomial.X u ^ μ u)).vars ⊆
        Finset.univ.filter (fun j : Fin d => Sum.inl j ∈ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine (MvPolynomial.vars_mul _ _).trans ?_
        intro j hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · rw [map_pow] at h1
          have hpow := MvPolynomial.vars_pow _ _ h1
          cases a with
          | inr r => simp [evalRight] at hpow
          | inl k =>
              simp only [evalRight, MvPolynomial.eval₂Hom_X'] at hpow
              rcases subsingleton_or_nontrivial K with hsub' | hnt
              · have h0 : (MvPolynomial.X k : MvPolynomial (Fin d) K) = 0 := Subsingleton.elim _ _
                rw [h0] at hpow; simp at hpow
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hpow
                subst hpow
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        · have h2' := ih h2
          rw [Finset.mem_filter] at h2' ⊢
          exact ⟨h2'.1, Finset.mem_insert_of_mem h2'.2⟩
  have hi_mem : Sum.inl i ∈ μ.support := (Finset.mem_filter.mp (hprod_sub μ.support hmul)).2
  exact (MvPolynomial.mem_vars_iff_mem_support (Sum.inl i)).mpr ⟨μ, hμ, hi_mem⟩

/-- `evalRight vals` preserves multilinearity. -/
theorem isMultilinear_evalRight {K : Type*} [CommRing K] {d m : Nat}
    (vals : Fin m → K) {P : MvPolynomial (Fin d ⊕ Fin m) K} (hP : IsMultilinear P) :
    IsMultilinear (evalRight vals P) := by
  have hPeq : P = ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := MvPolynomial.as_sum P
  rw [hPeq, map_sum]
  refine isMultilinear_sum P.support _ fun μ hμ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, evalRight, MvPolynomial.eval₂Hom_C,
    Finsupp.prod, map_prod]
  let f : Fin d ⊕ Fin m → MvPolynomial (Fin d) K := fun u =>
    evalRight vals (MvPolynomial.X u ^ μ u)
  have hprod : IsMultilinear (∏ u ∈ μ.support, f u) := by
    have hsub : ∀ s : Finset (Fin d ⊕ Fin m), s ⊆ μ.support →
        IsMultilinear (∏ u ∈ s, f u) ∧
        (∏ u ∈ s, f u).vars ⊆ Finset.univ.filter (fun i : Fin d => Sum.inl i ∈ s) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨by simpa using isMultilinear_C (1 : K), by simp⟩
      | @insert a s ha ih =>
          have has : a ∈ μ.support := hs (Finset.mem_insert_self a s)
          have hss : s ⊆ μ.support := fun x hx => hs (Finset.mem_insert_of_mem hx)
          obtain ⟨ihm, ihv⟩ := ih hss
          have hμa : μ a = 1 := Nat.le_antisymm (hP μ hμ a)
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp has))
          rw [Finset.prod_insert ha]
          cases a with
          | inr r =>
              have hfa : f (Sum.inr r) = MvPolynomial.C (vals r) := by
                simp [f, evalRight, hμa]
              rw [hfa]
              refine ⟨isMultilinear_mul_disjoint (isMultilinear_C (vals r)) ihm (by simp), ?_⟩
              refine (MvPolynomial.vars_mul _ _).trans ?_
              simp only [MvPolynomial.vars_C, Finset.empty_union]
              exact ihv.trans (fun j hj => by
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨hj.1, Finset.mem_insert_of_mem hj.2⟩)
          | inl i =>
              have hfa : f (Sum.inl i) = MvPolynomial.X i := by
                simp [f, evalRight, hμa]
              rw [hfa]
              have hXsub : (MvPolynomial.X i : MvPolynomial (Fin d) K).vars ⊆ {i} := by
                rcases subsingleton_or_nontrivial K with hsub | hnt
                · have h0 : (MvPolynomial.X i : MvPolynomial (Fin d) K) = 0 := Subsingleton.elim _ _
                  rw [h0]; simp
                · rw [MvPolynomial.vars_X]
              have hdisj : Disjoint (MvPolynomial.X i : MvPolynomial (Fin d) K).vars
                  (∏ u ∈ s, f u).vars := by
                refine Disjoint.mono hXsub ihv ?_
                rw [Finset.disjoint_singleton_left, Finset.mem_filter]
                intro hmem; exact ha hmem.2
              refine ⟨isMultilinear_mul_disjoint (isMultilinear_X i) ihm hdisj, ?_⟩
              refine (MvPolynomial.vars_mul _ _).trans ?_
              intro j hj
              rcases Finset.mem_union.mp hj with h1 | h2
              · have hji : j = i := Finset.mem_singleton.mp (hXsub h1)
                subst hji
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
              · have h2' := ihv h2
                rw [Finset.mem_filter] at h2' ⊢
                exact ⟨h2'.1, Finset.mem_insert_of_mem h2'.2⟩
    exact (hsub μ.support (Finset.Subset.refl _)).1
  exact isMultilinear_mul_disjoint (isMultilinear_C (P.coeff μ)) hprod (by simp)

/-- Number of right-side (substituted) syntactic variables occurring in a `ROFExpr K (Fin d ⊕ Fin m)`. -/
def rightVarCount {K : Type*} {d m : Nat} (e : ROFExpr K (Fin d ⊕ Fin m)) : Nat :=
  (e.vars.filter fun u => u.isRight).card

/-- Left-side syntactic variables of `e : ROFExpr K (Fin d ⊕ Fin m)` as a `Finset (Fin d)`. -/
def leftVars {K : Type*} {d m : Nat} (e : ROFExpr K (Fin d ⊕ Fin m)) : Finset (Fin d) :=
  Finset.univ.filter fun i => Sum.inl i ∈ e.vars

/-- Variables of `evalRight vals e.toMvPoly` are contained in `leftVars e`. -/
theorem vars_evalRight_subset_leftVars {K : Type*} [CommRing K] {d m : Nat}
    (vals : Fin m → K) (e : ROFExpr K (Fin d ⊕ Fin m)) :
    (evalRight vals e.toMvPoly).vars ⊆ leftVars e := by
  intro i hi
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ROFExpr.vars_toMvPoly_subset e (mem_vars_evalRight_imp vals hi)⟩

/-- Disjoint `ROFExpr`s have disjoint `leftVars`. -/
theorem disjoint_leftVars {K : Type*} {d m : Nat}
    {l r : ROFExpr K (Fin d ⊕ Fin m)} (hd : Disjoint l.vars r.vars) :
    Disjoint (leftVars l) (leftVars r) := by
  rw [Finset.disjoint_left]
  intro i hl hr
  exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2

/-- `rightVarCount` is additive across disjoint subtrees. -/
theorem rightVarCount_add_eq {K : Type*} {d m : Nat}
    {l r : ROFExpr K (Fin d ⊕ Fin m)} (hd : Disjoint l.vars r.vars) :
    rightVarCount (ROFExpr.add l r) = rightVarCount l + rightVarCount r := by
  unfold rightVarCount
  simp only [ROFExpr.vars, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- `rightVarCount` is additive across disjoint `*` subtrees. -/
theorem rightVarCount_mul_eq {K : Type*} {d m : Nat}
    {l r : ROFExpr K (Fin d ⊕ Fin m)} (hd : Disjoint l.vars r.vars) :
    rightVarCount (ROFExpr.mul l r) = rightVarCount l + rightVarCount r := by
  unfold rightVarCount
  simp only [ROFExpr.vars, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- `rightVarCount e ≤ m` for every `e : ROFExpr K (Fin d ⊕ Fin m)`. -/
theorem rightVarCount_le {K : Type*} {d m : Nat} (e : ROFExpr K (Fin d ⊕ Fin m)) :
    rightVarCount e ≤ m := by
  unfold rightVarCount
  have hsub : (e.vars.filter fun u => u.isRight) ⊆ Finset.univ.image Sum.inr := by
    intro u hu
    have hr : u.isRight = true := (Finset.mem_filter.mp hu).2
    cases u with
    | inl _ => simp at hr
    | inr s => exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  calc (e.vars.filter fun u => u.isRight).card
      ≤ (Finset.univ.image (Sum.inr : Fin m → Fin d ⊕ Fin m)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

/-- If `rightVarCount e = 0`, then `evalRight vals e.toMvPoly` evaluated at `0` equals `e.eval 0`. -/
theorem eval_zero_evalRight_of_rightVarCount_zero {K : Type*} [CommRing K] {d m : Nat}
    (vals : Fin m → K) {e : ROFExpr K (Fin d ⊕ Fin m)} (h0 : rightVarCount e = 0) :
    MvPolynomial.eval 0 (evalRight vals e.toMvPoly) = e.eval 0 := by
  rw [eval_evalRight, ← ROFExpr.eval_toMvPoly]
  have hnoR : ∀ s : Fin m, Sum.inr s ∉ e.toMvPoly.vars := by
    intro s hs
    have hmem : Sum.inr s ∈ e.vars.filter (fun u => u.isRight) :=
      Finset.mem_filter.mpr ⟨ROFExpr.vars_toMvPoly_subset e hs, rfl⟩
    have hpos : 0 < rightVarCount e := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have heq : ∀ Q : MvPolynomial (Fin d ⊕ Fin m) K,
      (∀ s : Fin m, Sum.inr s ∉ Q.vars) →
      MvPolynomial.eval (Sum.elim (0 : Fin d → K) vals) Q = MvPolynomial.eval 0 Q := by
    intro Q hQ
    have hQeq : Q = ∑ μ ∈ Q.support, MvPolynomial.monomial μ (Q.coeff μ) := MvPolynomial.as_sum Q
    rw [hQeq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    cases u with
    | inl i => rfl
    | inr s =>
        exfalso
        exact hQ s ((MvPolynomial.mem_vars_iff_mem_support (Sum.inr s)).mpr ⟨μ, hμ, hu⟩)
  exact heq e.toMvPoly hnoR

/-- Product of two nonzero monomials from variable-disjoint polynomials survives with zero
cancellation in `P * Q`. -/
theorem add_mem_support_mul_of_disjoint {K α : Type*} [CommRing K] [NoZeroDivisors K]
    {P Q : MvPolynomial α K} (hd : Disjoint P.vars Q.vars)
    {μ₁ μ₂ : α →₀ Nat} (h₁ : μ₁ ∈ P.support) (h₂ : μ₂ ∈ Q.support) :
    μ₁ + μ₂ ∈ (P * Q).support := by
  classical
  have hPeq : P = ∑ a ∈ P.support, MvPolynomial.monomial a (P.coeff a) := MvPolynomial.as_sum P
  have hQeq : Q = ∑ b ∈ Q.support, MvPolynomial.monomial b (Q.coeff b) := MvPolynomial.as_sum Q
  have hcoeff : (P * Q).coeff (μ₁ + μ₂) = P.coeff μ₁ * Q.coeff μ₂ := by
    conv_lhs => rw [hPeq, hQeq, Finset.sum_mul]
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single μ₁]
    · rw [Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single μ₂]
      · rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]; simp
      · intro b hb hbne
        rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
        have hneq : μ₁ + b ≠ μ₁ + μ₂ := fun h => hbne (add_left_cancel h)
        simp [hneq]
      · intro hnot; exact absurd h₂ hnot
    · intro a ha hane
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
      have hneq : a + b ≠ μ₁ + μ₂ := by
        intro hab
        apply hane
        ext i
        have hsum := congrArg (fun f : α →₀ Nat => f i) hab
        simp only [Finsupp.add_apply] at hsum
        by_cases hi : i ∈ P.vars
        · have hiQ : i ∉ Q.vars := Finset.disjoint_left.mp hd hi
          have hb0 : b i = 0 := by
            by_contra hnz
            exact hiQ ((MvPolynomial.mem_vars_iff_mem_support i).mpr
              ⟨b, hb, Finsupp.mem_support_iff.mpr hnz⟩)
          have hμ20 : μ₂ i = 0 := by
            by_contra hnz
            exact hiQ ((MvPolynomial.mem_vars_iff_mem_support i).mpr
              ⟨μ₂, h₂, Finsupp.mem_support_iff.mpr hnz⟩)
          omega
        · have ha0 : a i = 0 := by
            by_contra hnz
            exact hi ((MvPolynomial.mem_vars_iff_mem_support i).mpr
              ⟨a, ha, Finsupp.mem_support_iff.mpr hnz⟩)
          have hμ10 : μ₁ i = 0 := by
            by_contra hnz
            exact hi ((MvPolynomial.mem_vars_iff_mem_support i).mpr
              ⟨μ₁, h₁, Finsupp.mem_support_iff.mpr hnz⟩)
          rw [ha0, hμ10]
      simp [hneq]
    · intro hnot; exact absurd h₁ hnot
  rw [MvPolynomial.mem_support_iff, hcoeff]
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp h₁) (MvPolynomial.mem_support_iff.mp h₂)

/-- Nonzero non-constant monomial of `P` survives in `P + Q` whenever `P` and `Q` are
variable-disjoint. -/
theorem mem_support_add_left_of_disjoint {K α : Type*} [CommRing K] [DecidableEq α]
    {P Q : MvPolynomial α K} (hd : Disjoint P.vars Q.vars)
    {μ : α →₀ Nat} (hμ : μ ∈ P.support) (hμ_ne : μ ≠ 0) :
    μ ∈ (P + Q).support := by
  have hQ0 : Q.coeff μ = 0 := by
    by_contra hQne
    have hμQ : μ ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQne
    have hsupp : μ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hμ_ne
    rcases hsupp with ⟨i, hi⟩
    have hiP : i ∈ P.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨μ, hμ, hi⟩
    have hiQ : i ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨μ, hμQ, hi⟩
    exact Finset.disjoint_left.mp hd hiP hiQ
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hQ0, add_zero]
  exact MvPolynomial.mem_support_iff.mp hμ

/-- **Minimum Monomial Degree of `t`-Defective ROFs (`sv15_tDefective_minDeg_le`):**
For any read-once, `0`-justified `e : ROFExpr K (Fin d ⊕ Fin m)` over a field `K` and any scalar
substitution `vals : Fin m → K`:
1. If `evalRight vals e.toMvPoly ≠ 0` and evaluates to `0` at the origin, then it contains a
   non-constant monomial `μ ≠ 0` of degree `≤ rightVarCount e` (with `1 ≤ rightVarCount e`).
2. If `evalRight vals e.toMvPoly` contains any non-constant monomial, then it contains a
   non-constant monomial `μ ≠ 0` of degree `≤ max 1 (rightVarCount e)`. -/
theorem sv15_tDefective_minDeg_le {K : Type*} [Field K] {d m : Nat} (vals : Fin m → K) :
    ∀ {e : ROFExpr K (Fin d ⊕ Fin m)}, e.IsReadOnce → e.IsZeroJustified →
      (evalRight vals e.toMvPoly ≠ 0 → MvPolynomial.eval 0 (evalRight vals e.toMvPoly) = 0 →
        ∃ μ ∈ (evalRight vals e.toMvPoly).support,
          μ ≠ 0 ∧ (μ.sum fun _ c => c) ≤ rightVarCount e) ∧
      ((∃ μ ∈ (evalRight vals e.toMvPoly).support, μ ≠ 0) →
        ∃ μ ∈ (evalRight vals e.toMvPoly).support,
          μ ≠ 0 ∧ (μ.sum fun _ c => c) ≤ max 1 (rightVarCount e))
  | .const c, _, _ => by
      constructor
      · intro hne hev
        exfalso
        apply hne
        simp only [ROFExpr.toMvPoly, evalRight, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C] at hev ⊢
        rw [hev, map_zero]
      · rintro ⟨μ, hμ, hμne⟩
        exfalso
        apply hμne
        by_contra hne0
        have h0 : (evalRight vals (ROFExpr.const c).toMvPoly).coeff μ = 0 := by
          simp [ROFExpr.toMvPoly, evalRight, MvPolynomial.coeff_C, Ne.symm hne0]
        exact (MvPolynomial.mem_support_iff.mp hμ) h0
  | .affine a u b, _, hj => by
      cases u with
      | inr s =>
          constructor
          · intro hne hev
            exfalso
            apply hne
            simp only [ROFExpr.toMvPoly, map_add, map_mul, evalRight, MvPolynomial.eval₂Hom_C,
              MvPolynomial.eval₂Hom_X', MvPolynomial.eval_C] at hev ⊢
            rw [← map_mul, ← map_add, hev, map_zero]
          · rintro ⟨μ, hμ, hμne⟩
            exfalso
            apply hμne
            by_contra hne0
            have h0 : (evalRight vals (ROFExpr.affine a (Sum.inr s) b).toMvPoly).coeff μ = 0 := by
              simp only [ROFExpr.toMvPoly, map_add, map_mul, evalRight, MvPolynomial.eval₂Hom_C,
                MvPolynomial.eval₂Hom_X']
              rw [← map_mul, ← map_add, MvPolynomial.coeff_C]
              simp [Ne.symm hne0]
            exact (MvPolynomial.mem_support_iff.mp hμ) h0
      | inl i =>
          constructor
          · intro hne hev
            exfalso
            have hne_orig : (ROFExpr.affine a (Sum.inl i : Fin d ⊕ Fin m) b).toMvPoly ≠ 0 := by
              intro h0; apply hne; rw [h0, map_zero]
            have hb : b ≠ 0 := hj hne_orig
            simp only [ROFExpr.toMvPoly, map_add, map_mul, evalRight, MvPolynomial.eval₂Hom_C,
              MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Pi.zero_apply, mul_zero, zero_add,
              MvPolynomial.eval_C] at hev
            exact hb hev
          · rintro ⟨μ, hμ, hμne⟩
            have ha_ne : a ≠ 0 := by
              intro ha0
              apply hμne
              by_contra hne0
              have h0 : (evalRight vals (ROFExpr.affine a (Sum.inl i) b).toMvPoly).coeff μ = 0 := by
                simp [ROFExpr.toMvPoly, ha0, evalRight, MvPolynomial.coeff_C, Ne.symm hne0]
              exact (MvPolynomial.mem_support_iff.mp hμ) h0
            refine ⟨Finsupp.single i 1, ?_, Finsupp.single_ne_zero.mpr one_ne_zero, ?_⟩
            · rw [MvPolynomial.mem_support_iff]
              simp only [ROFExpr.toMvPoly, map_add, map_mul, evalRight, MvPolynomial.eval₂Hom_C,
                MvPolynomial.eval₂Hom_X', AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ↓reduceIte, mul_one,
                MvPolynomial.coeff_C, Finsupp.single_ne_zero.mpr one_ne_zero |>.symm, add_zero]
              exact ha_ne
            · simp
  | .add l r, ⟨hd, hl_ro, hr_ro⟩, ⟨hroot, hl_j, hr_j⟩ => by
      obtain ⟨hl1, hl2⟩ := sv15_tDefective_minDeg_le vals hl_ro hl_j
      obtain ⟨hr1, hr2⟩ := sv15_tDefective_minDeg_le vals hr_ro hr_j
      have hdisj : Disjoint (evalRight vals l.toMvPoly).vars (evalRight vals r.toMvPoly).vars :=
        (disjoint_leftVars hd).mono (vars_evalRight_subset_leftVars vals l)
          (vars_evalRight_subset_leftVars vals r)
      have hrc : rightVarCount (ROFExpr.add l r) = rightVarCount l + rightVarCount r :=
        rightVarCount_add_eq hd
      have hpart2 : (∃ μ ∈ (evalRight vals (ROFExpr.add l r).toMvPoly).support, μ ≠ 0) →
          ∃ μ ∈ (evalRight vals (ROFExpr.add l r).toMvPoly).support,
            μ ≠ 0 ∧ (μ.sum fun _ c => c) ≤ max 1 (rightVarCount (ROFExpr.add l r)) := by
        rintro ⟨μ, hμ, hμne⟩
        simp only [ROFExpr.toMvPoly, map_add] at hμ ⊢
        rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hμl | hμr
        · obtain ⟨μ₁, hμ₁, hμ₁ne, hdeg₁⟩ := hl2 ⟨μ, hμl, hμne⟩
          refine ⟨μ₁, mem_support_add_left_of_disjoint hdisj hμ₁ hμ₁ne, hμ₁ne, ?_⟩
          rw [hrc]; omega
        · obtain ⟨μ₂, hμ₂, hμ₂ne, hdeg₂⟩ := hr2 ⟨μ, hμr, hμne⟩
          have hmem : μ₂ ∈ (evalRight vals l.toMvPoly + evalRight vals r.toMvPoly).support := by
            rw [add_comm]
            exact mem_support_add_left_of_disjoint hdisj.symm hμ₂ hμ₂ne
          refine ⟨μ₂, hmem, hμ₂ne, ?_⟩
          rw [hrc]; omega
      refine ⟨fun hne hev => ?_, hpart2⟩
      have hrc_pos : 1 ≤ rightVarCount (ROFExpr.add l r) := by
        by_contra hlt
        have hrc0 : rightVarCount (ROFExpr.add l r) = 0 := by omega
        have hne_orig : (ROFExpr.add l r).toMvPoly ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
        have hev_orig := eval_zero_evalRight_of_rightVarCount_zero vals hrc0
        rw [hev] at hev_orig
        exact hroot hne_orig hev_orig.symm
      have hnonconst : ∃ μ ∈ (evalRight vals (ROFExpr.add l r).toMvPoly).support, μ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hne
        ext μ
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_cases hμ0 : μ = 0
        · subst hμ0
          simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hev
        · by_contra hcoeff
          exact hμ0 (hnone μ (MvPolynomial.mem_support_iff.mpr hcoeff))
      obtain ⟨μ, hμ, hμne, hdeg⟩ := hpart2 hnonconst
      exact ⟨μ, hμ, hμne, by omega⟩
  | .mul l r, ⟨hd, hl_ro, hr_ro⟩, ⟨_, hl_j, hr_j⟩ => by
      obtain ⟨hl1, hl2⟩ := sv15_tDefective_minDeg_le vals hl_ro hl_j
      obtain ⟨hr1, hr2⟩ := sv15_tDefective_minDeg_le vals hr_ro hr_j
      have hdisj : Disjoint (evalRight vals l.toMvPoly).vars (evalRight vals r.toMvPoly).vars :=
        (disjoint_leftVars hd).mono (vars_evalRight_subset_leftVars vals l)
          (vars_evalRight_subset_leftVars vals r)
      have hrc : rightVarCount (ROFExpr.mul l r) = rightVarCount l + rightVarCount r :=
        rightVarCount_mul_eq hd
      have h0mem : ∀ Q : MvPolynomial (Fin d) K,
          MvPolynomial.eval 0 Q ≠ 0 → (0 : Fin d →₀ Nat) ∈ Q.support := fun Q hQ => by
        rw [MvPolynomial.mem_support_iff]
        simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hQ
      constructor
      · intro hne hev
        simp only [ROFExpr.toMvPoly, map_mul] at hne hev ⊢
        have hl_ne : evalRight vals l.toMvPoly ≠ 0 := left_ne_zero_of_mul hne
        have hr_ne : evalRight vals r.toMvPoly ≠ 0 := right_ne_zero_of_mul hne
        by_cases hle0 : MvPolynomial.eval 0 (evalRight vals l.toMvPoly) = 0
        · by_cases hre0 : MvPolynomial.eval 0 (evalRight vals r.toMvPoly) = 0
          · obtain ⟨μ₁, hμ₁, hμ₁ne, hdeg₁⟩ := hl1 hl_ne hle0
            obtain ⟨μ₂, hμ₂, hμ₂ne, hdeg₂⟩ := hr1 hr_ne hre0
            refine ⟨μ₁ + μ₂, add_mem_support_mul_of_disjoint hdisj hμ₁ hμ₂, ?_, ?_⟩
            · intro hsum0
              exact hμ₁ne (add_eq_zero.mp hsum0).1
            · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hrc]
              omega
          · obtain ⟨μ₁, hμ₁, hμ₁ne, hdeg₁⟩ := hl1 hl_ne hle0
            have h0r := h0mem _ hre0
            refine ⟨μ₁ + 0, add_mem_support_mul_of_disjoint hdisj hμ₁ h0r, by simpa using hμ₁ne, ?_⟩
            rw [add_zero, hrc]; omega
        · have hre0 : MvPolynomial.eval 0 (evalRight vals r.toMvPoly) = 0 :=
            (mul_eq_zero.mp hev).resolve_left hle0
          obtain ⟨μ₂, hμ₂, hμ₂ne, hdeg₂⟩ := hr1 hr_ne hre0
          have h0l := h0mem _ hle0
          refine ⟨0 + μ₂, add_mem_support_mul_of_disjoint hdisj h0l hμ₂, by simpa using hμ₂ne, ?_⟩
          rw [zero_add, hrc]; omega
      · rintro ⟨μ, hμ, hμne⟩
        simp only [ROFExpr.toMvPoly, map_mul] at hμ ⊢
        have hne : evalRight vals l.toMvPoly * evalRight vals r.toMvPoly ≠ 0 :=
          fun h0 => by rw [h0] at hμ; simp at hμ
        have hl_ne : evalRight vals l.toMvPoly ≠ 0 := left_ne_zero_of_mul hne
        have hr_ne : evalRight vals r.toMvPoly ≠ 0 := right_ne_zero_of_mul hne
        by_cases hle0 : MvPolynomial.eval 0 (evalRight vals l.toMvPoly) = 0
        · by_cases hre0 : MvPolynomial.eval 0 (evalRight vals r.toMvPoly) = 0
          · obtain ⟨μ₁, hμ₁, hμ₁ne, hdeg₁⟩ := hl1 hl_ne hle0
            obtain ⟨μ₂, hμ₂, hμ₂ne, hdeg₂⟩ := hr1 hr_ne hre0
            refine ⟨μ₁ + μ₂, add_mem_support_mul_of_disjoint hdisj hμ₁ hμ₂,
              fun h0 => hμ₁ne (add_eq_zero.mp h0).1, ?_⟩
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hrc]; omega
          · obtain ⟨μ₁, hμ₁, hμ₁ne, hdeg₁⟩ := hl1 hl_ne hle0
            have h0r := h0mem _ hre0
            refine ⟨μ₁ + 0, add_mem_support_mul_of_disjoint hdisj hμ₁ h0r, by simpa using hμ₁ne, ?_⟩
            rw [add_zero, hrc]; omega
        · by_cases hre0 : MvPolynomial.eval 0 (evalRight vals r.toMvPoly) = 0
          · obtain ⟨μ₂, hμ₂, hμ₂ne, hdeg₂⟩ := hr1 hr_ne hre0
            have h0l := h0mem _ hle0
            refine ⟨0 + μ₂, add_mem_support_mul_of_disjoint hdisj h0l hμ₂, by simpa using hμ₂ne, ?_⟩
            rw [zero_add, hrc]; omega
          · have h0l := h0mem _ hle0
            have h0r := h0mem _ hre0
            have hor : (∃ μ₁ ∈ (evalRight vals l.toMvPoly).support, μ₁ ≠ 0) ∨
                (∃ μ₂ ∈ (evalRight vals r.toMvPoly).support, μ₂ ≠ 0) := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hμ
              obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
              rw [Finset.mem_antidiagonal] at hab
              by_cases ha0 : a = 0
              · right
                refine ⟨b, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz), ?_⟩
                intro hb0; rw [ha0, hb0, zero_add] at hab; exact hμne hab.symm
              · exact Or.inl ⟨a, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz), ha0⟩
            rcases hor with hlnc | hrnc
            · obtain ⟨μ₁, hμ₁, hμ₁ne, hdeg₁⟩ := hl2 hlnc
              refine ⟨μ₁ + 0, add_mem_support_mul_of_disjoint hdisj hμ₁ h0r,
                by simpa using hμ₁ne, ?_⟩
              rw [add_zero, hrc]; omega
            · obtain ⟨μ₂, hμ₂, hμ₂ne, hdeg₂⟩ := hr2 hrnc
              refine ⟨0 + μ₂, add_mem_support_mul_of_disjoint hdisj h0l hμ₂,
                by simpa using hμ₂ne, ?_⟩
              rw [zero_add, hrc]; omega

/-- **Clean Single-Variable `*`-Factor Extraction (`sv15_exists_clean_mul_factor`):**
For any read-once, `0`-justified `e : ROFExpr K (Fin d ⊕ Fin m)` whose active variable set
`S = (evalRight vals e.toMvPoly).vars` satisfies `2 ≤ S.card`, `rightVarCount e < S.card`, and
`∂_j ∂_i (evalRight vals e.toMvPoly) ≠ 0` for all distinct `i, j ∈ S`, there exist distinct
`i₀, j₀ ∈ S` and a nonzero scalar `β ≠ 0` such that
`restrictVarPoly j₀ β (pderiv i₀ (evalRight vals e.toMvPoly)) = 0`. -/
theorem sv15_exists_clean_mul_factor {K : Type*} [Field K] {d m : Nat} (vals : Fin m → K) :
    ∀ {e : ROFExpr K (Fin d ⊕ Fin m)}, e.IsReadOnce → e.IsZeroJustified →
      2 ≤ (evalRight vals e.toMvPoly).vars.card →
      rightVarCount e < (evalRight vals e.toMvPoly).vars.card →
      (∀ i ∈ (evalRight vals e.toMvPoly).vars, ∀ j ∈ (evalRight vals e.toMvPoly).vars,
        i ≠ j → MvPolynomial.pderiv j (MvPolynomial.pderiv i (evalRight vals e.toMvPoly)) ≠ 0) →
      ∃ (i₀ j₀ : Fin d) (β : K),
        i₀ ∈ (evalRight vals e.toMvPoly).vars ∧ j₀ ∈ (evalRight vals e.toMvPoly).vars ∧
        i₀ ≠ j₀ ∧ β ≠ 0 ∧
        restrictVarPoly j₀ β (MvPolynomial.pderiv i₀ (evalRight vals e.toMvPoly)) = 0
  | .const c, _, _, h2, _, _ => by
      simp [ROFExpr.toMvPoly, evalRight] at h2
  | .affine a u b, _, _, h2, _, _ => by
      have hcard : (evalRight vals (ROFExpr.affine a u b).toMvPoly).vars.card ≤ 1 := by
        calc (evalRight vals (ROFExpr.affine a u b).toMvPoly).vars.card
            ≤ (leftVars (ROFExpr.affine a u b)).card :=
              Finset.card_le_card (vars_evalRight_subset_leftVars vals _)
          _ ≤ 1 := by
              cases u with
              | inr s =>
                  have : leftVars (d := d) (ROFExpr.affine a (Sum.inr s) b) = ∅ := by
                    ext i; simp [leftVars, ROFExpr.vars]
                  rw [this]; simp
              | inl j =>
                  have : leftVars (m := m) (ROFExpr.affine a (Sum.inl j) b) = {j} := by
                    ext i; simp [leftVars, ROFExpr.vars]
                  rw [this]; simp
      omega
  | .add l r, ⟨hd, hl_ro, hr_ro⟩, ⟨_, hl_j, hr_j⟩, h2, hrc, hhess => by
      have hdisj : Disjoint (evalRight vals l.toMvPoly).vars (evalRight vals r.toMvPoly).vars :=
        (disjoint_leftVars hd).mono (vars_evalRight_subset_leftVars vals l)
          (vars_evalRight_subset_leftVars vals r)
      have hvars_eq : (evalRight vals (ROFExpr.add l r).toMvPoly).vars =
          (evalRight vals l.toMvPoly).vars ∪ (evalRight vals r.toMvPoly).vars := by
        simp only [ROFExpr.toMvPoly, map_add]
        exact MvPolynomial.vars_add_of_disjoint hdisj
      have hnot_both : ¬ ((evalRight vals l.toMvPoly).vars.Nonempty ∧
          (evalRight vals r.toMvPoly).vars.Nonempty) := by
        rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        have hij : i ≠ j := fun h => Finset.disjoint_left.mp hdisj hi (h ▸ hj)
        have hi_lr : i ∈ (evalRight vals (ROFExpr.add l r).toMvPoly).vars := by
          rw [hvars_eq]; exact Finset.mem_union_left _ hi
        have hj_lr : j ∈ (evalRight vals (ROFExpr.add l r).toMvPoly).vars := by
          rw [hvars_eq]; exact Finset.mem_union_right _ hj
        apply hhess i hi_lr j hj_lr hij
        have hir : i ∉ (evalRight vals r.toMvPoly).vars := Finset.disjoint_left.mp hdisj hi
        have hjl : j ∉ (evalRight vals l.toMvPoly).vars := Finset.disjoint_right.mp hdisj hj
        simp only [ROFExpr.toMvPoly, map_add, pderiv_eq_zero_of_notMem_vars hir, add_zero]
        refine pderiv_eq_zero_of_notMem_vars fun hmem => hjl ?_
        rw [MvPolynomial.mem_vars_iff_mem_support] at hmem ⊢
        rcases hmem with ⟨μ, hμ, hjμ⟩
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hμ
        refine ⟨μ + Finsupp.single i 1,
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hμ), ?_⟩
        rw [Finsupp.mem_support_iff] at hjμ ⊢
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij), hjμ]
      have hrc_eq : rightVarCount (ROFExpr.add l r) = rightVarCount l + rightVarCount r :=
        rightVarCount_add_eq hd
      rcases (Finset.eq_empty_or_nonempty (evalRight vals l.toMvPoly).vars) with hlE | hlNE
      · have hvars_r : (evalRight vals (ROFExpr.add l r).toMvPoly).vars =
            (evalRight vals r.toMvPoly).vars := by rw [hvars_eq, hlE, Finset.empty_union]
        have hpd_eq : ∀ i, MvPolynomial.pderiv i (evalRight vals (ROFExpr.add l r).toMvPoly) =
            MvPolynomial.pderiv i (evalRight vals r.toMvPoly) := fun i => by
          have hil : i ∉ (evalRight vals l.toMvPoly).vars := by rw [hlE]; simp
          simp [ROFExpr.toMvPoly, map_add, pderiv_eq_zero_of_notMem_vars hil]
        obtain ⟨i₀, j₀, β, hi₀, hj₀, hne, hβ, hkill⟩ :=
          sv15_exists_clean_mul_factor vals hr_ro hr_j (by rwa [← hvars_r])
            (by rw [← hvars_r]; omega)
            (fun i hi j hj hij => by
              rw [← hpd_eq i]
              exact hhess i (by rwa [hvars_r]) j (by rwa [hvars_r]) hij)
        exact ⟨i₀, j₀, β, by rwa [hvars_r], by rwa [hvars_r], hne, hβ, by rwa [hpd_eq i₀]⟩
      · have hrE : (evalRight vals r.toMvPoly).vars = ∅ := by
          by_contra hne
          exact hnot_both ⟨hlNE, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hvars_l : (evalRight vals (ROFExpr.add l r).toMvPoly).vars =
            (evalRight vals l.toMvPoly).vars := by rw [hvars_eq, hrE, Finset.union_empty]
        have hpd_eq : ∀ i, MvPolynomial.pderiv i (evalRight vals (ROFExpr.add l r).toMvPoly) =
            MvPolynomial.pderiv i (evalRight vals l.toMvPoly) := fun i => by
          have hir : i ∉ (evalRight vals r.toMvPoly).vars := by rw [hrE]; simp
          simp [ROFExpr.toMvPoly, map_add, pderiv_eq_zero_of_notMem_vars hir]
        obtain ⟨i₀, j₀, β, hi₀, hj₀, hne, hβ, hkill⟩ :=
          sv15_exists_clean_mul_factor vals hl_ro hl_j (by rwa [← hvars_l])
            (by rw [← hvars_l]; omega)
            (fun i hi j hj hij => by
              rw [← hpd_eq i]
              exact hhess i (by rwa [hvars_l]) j (by rwa [hvars_l]) hij)
        exact ⟨i₀, j₀, β, by rwa [hvars_l], by rwa [hvars_l], hne, hβ, by rwa [hpd_eq i₀]⟩
  | .mul l r, ⟨hd, hl_ro, hr_ro⟩, ⟨_, hl_j, hr_j⟩, h2, hrc, hhess => by
      have hdisj : Disjoint (evalRight vals l.toMvPoly).vars (evalRight vals r.toMvPoly).vars :=
        (disjoint_leftVars hd).mono (vars_evalRight_subset_leftVars vals l)
          (vars_evalRight_subset_leftVars vals r)
      have hne_mul : evalRight vals (ROFExpr.mul l r).toMvPoly ≠ 0 := by
        intro h0; rw [h0] at h2; simp at h2
      simp only [ROFExpr.toMvPoly, map_mul] at hne_mul
      have hl_ne : evalRight vals l.toMvPoly ≠ 0 := left_ne_zero_of_mul hne_mul
      have hr_ne : evalRight vals r.toMvPoly ≠ 0 := right_ne_zero_of_mul hne_mul
      have hvars_eq : (evalRight vals (ROFExpr.mul l r).toMvPoly).vars =
          (evalRight vals l.toMvPoly).vars ∪ (evalRight vals r.toMvPoly).vars := by
        simp only [ROFExpr.toMvPoly, map_mul]
        refine Finset.Subset.antisymm (MvPolynomial.vars_mul _ _) ?_
        intro i hi
        have hml_l := isMultilinear_evalRight vals (ROFExpr.isMultilinear_toMvPoly hl_ro)
        have hml_r := isMultilinear_evalRight vals (ROFExpr.isMultilinear_toMvPoly hr_ro)
        have hml_m := isMultilinear_mul_disjoint hml_l hml_r hdisj
        rw [mem_vars_iff_pderiv_ne_zero hml_m i, MvPolynomial.pderiv_mul]
        rcases Finset.mem_union.mp hi with hil | hir
        · have hnir : i ∉ (evalRight vals r.toMvPoly).vars := Finset.disjoint_left.mp hdisj hil
          rw [pderiv_eq_zero_of_notMem_vars hnir, mul_zero, add_zero]
          exact mul_ne_zero ((mem_vars_iff_pderiv_ne_zero hml_l i).mp hil) hr_ne
        · have hnil : i ∉ (evalRight vals l.toMvPoly).vars := Finset.disjoint_right.mp hdisj hir
          rw [pderiv_eq_zero_of_notMem_vars hnil, zero_mul, zero_add]
          exact mul_ne_zero hl_ne ((mem_vars_iff_pderiv_ne_zero hml_r i).mp hir)
      have hcard_eq : (evalRight vals (ROFExpr.mul l r).toMvPoly).vars.card =
          (evalRight vals l.toMvPoly).vars.card + (evalRight vals r.toMvPoly).vars.card := by
        rw [hvars_eq, Finset.card_union_of_disjoint hdisj]
      have hrc_eq : rightVarCount (ROFExpr.mul l r) = rightVarCount l + rightVarCount r :=
        rightVarCount_mul_eq hd
      have hlt_either : rightVarCount l < (evalRight vals l.toMvPoly).vars.card ∨
          rightVarCount r < (evalRight vals r.toMvPoly).vars.card := by omega
      -- Helper for a single side `(A, B)` with `rightVarCount A < vars(A).card`, parameterized by
      -- the structural induction hypothesis `hA_ind` for `A`.
      have hside : ∀ {A B : ROFExpr K (Fin d ⊕ Fin m)},
          A.IsReadOnce → A.IsZeroJustified →
          Disjoint (evalRight vals A.toMvPoly).vars (evalRight vals B.toMvPoly).vars →
          evalRight vals A.toMvPoly ≠ 0 → evalRight vals B.toMvPoly ≠ 0 →
          2 ≤ (evalRight vals A.toMvPoly).vars.card + (evalRight vals B.toMvPoly).vars.card →
          rightVarCount A < (evalRight vals A.toMvPoly).vars.card →
          (∀ i ∈ (evalRight vals A.toMvPoly).vars, ∀ j ∈ (evalRight vals A.toMvPoly).vars,
            i ≠ j →
              MvPolynomial.pderiv j (MvPolynomial.pderiv i
                (evalRight vals A.toMvPoly * evalRight vals B.toMvPoly)) ≠ 0) →
          (2 ≤ (evalRight vals A.toMvPoly).vars.card →
            (∀ i ∈ (evalRight vals A.toMvPoly).vars, ∀ j ∈ (evalRight vals A.toMvPoly).vars,
              i ≠ j →
                MvPolynomial.pderiv j (MvPolynomial.pderiv i (evalRight vals A.toMvPoly)) ≠ 0) →
            ∃ (i₀ j₀ : Fin d) (β : K),
              i₀ ∈ (evalRight vals A.toMvPoly).vars ∧ j₀ ∈ (evalRight vals A.toMvPoly).vars ∧
              i₀ ≠ j₀ ∧ β ≠ 0 ∧
              restrictVarPoly j₀ β (MvPolynomial.pderiv i₀ (evalRight vals A.toMvPoly)) = 0) →
          ∃ (i₀ j₀ : Fin d) (β : K),
            i₀ ∈ (evalRight vals A.toMvPoly).vars ∪ (evalRight vals B.toMvPoly).vars ∧
            j₀ ∈ (evalRight vals A.toMvPoly).vars ∪ (evalRight vals B.toMvPoly).vars ∧
            i₀ ≠ j₀ ∧ β ≠ 0 ∧
            restrictVarPoly j₀ β
              (MvPolynomial.pderiv i₀
                (evalRight vals A.toMvPoly * evalRight vals B.toMvPoly)) = 0 := by
        intro A B hA_ro hA_j hAB_disj hA_ne hB_ne hAB2 hArc hABhess hA_ind
        by_cases hA2 : 2 ≤ (evalRight vals A.toMvPoly).vars.card
        · have hAhess : ∀ i ∈ (evalRight vals A.toMvPoly).vars,
              ∀ j ∈ (evalRight vals A.toMvPoly).vars, i ≠ j →
              MvPolynomial.pderiv j (MvPolynomial.pderiv i (evalRight vals A.toMvPoly)) ≠ 0 := by
            intro i hi j hj hij
            have hne_ab := hABhess i hi j hj hij
            have hiB : i ∉ (evalRight vals B.toMvPoly).vars := Finset.disjoint_left.mp hAB_disj hi
            have hjB : j ∉ (evalRight vals B.toMvPoly).vars := Finset.disjoint_left.mp hAB_disj hj
            rw [MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hiB, mul_zero, add_zero,
              MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hjB, mul_zero, add_zero]
              at hne_ab
            exact left_ne_zero_of_mul hne_ab
          obtain ⟨i₀, j₀, β, hi₀, hj₀, hne, hβ, hkill⟩ := hA_ind hA2 hAhess
          refine ⟨i₀, j₀, β, Finset.mem_union_left _ hi₀, Finset.mem_union_left _ hj₀,
            hne, hβ, ?_⟩
          have hi₀B : i₀ ∉ (evalRight vals B.toMvPoly).vars :=
            Finset.disjoint_left.mp hAB_disj hi₀
          rw [MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hi₀B, mul_zero, add_zero,
            map_mul, hkill, zero_mul]
        · have hA1 : (evalRight vals A.toMvPoly).vars.card = 1 := by omega
          have hArc0 : rightVarCount A = 0 := by omega
          obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hA1
          have hj₀A : j₀ ∈ (evalRight vals A.toMvPoly).vars := by rw [hj₀_eq]; simp
          have hBpos : 0 < (evalRight vals B.toMvPoly).vars.card := by omega
          obtain ⟨i₀, hi₀B⟩ := Finset.card_pos.mp hBpos
          have hij : i₀ ≠ j₀ := fun h => Finset.disjoint_right.mp hAB_disj hi₀B (h ▸ hj₀A)
          have hml_A := isMultilinear_evalRight vals (ROFExpr.isMultilinear_toMvPoly hA_ro)
          have hdecomp := multilinear_decomp_var hml_A j₀
          have hpd_empty : (MvPolynomial.pderiv j₀ (evalRight vals A.toMvPoly)).vars = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro v hv
            by_cases hvj : v = j₀
            · subst hvj; exact notMem_vars_pderiv_of_isMultilinear hml_A v hv
            · have hvA : v ∈ (evalRight vals A.toMvPoly).vars := by
                rw [MvPolynomial.mem_vars_iff_mem_support] at hv ⊢
                rcases hv with ⟨μ, hμ, hvμ⟩
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hμ
                refine ⟨μ + Finsupp.single j₀ 1,
                  MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hμ), ?_⟩
                rw [Finsupp.mem_support_iff] at hvμ ⊢
                simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hvj), hvμ]
              rw [hj₀_eq, Finset.mem_singleton] at hvA
              exact hvj hvA
          have h0_empty : (restrictVarPoly j₀ 0 (evalRight vals A.toMvPoly)).vars = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro v hv
            have hsub := vars_partialSubstHom_subset
              (fun k => if k = j₀ then some (0 : K) else none) (evalRight vals A.toMvPoly) hv
            rw [Finset.mem_filter, hj₀_eq, Finset.mem_singleton] at hsub
            rcases hsub with ⟨rfl, hnone⟩
            simp at hnone
          let a' : K := MvPolynomial.eval 0 (MvPolynomial.pderiv j₀ (evalRight vals A.toMvPoly))
          let b' : K := MvPolynomial.eval 0 (restrictVarPoly j₀ 0 (evalRight vals A.toMvPoly))
          have hpd_const : MvPolynomial.pderiv j₀ (evalRight vals A.toMvPoly) = MvPolynomial.C a' :=
            eq_C_eval_of_vars_empty hpd_empty 0
          have h0_const : restrictVarPoly j₀ 0 (evalRight vals A.toMvPoly) = MvPolynomial.C b' :=
            eq_C_eval_of_vars_empty h0_empty 0
          have ha'_ne : a' ≠ 0 := by
            intro ha0
            have hpd0 : MvPolynomial.pderiv j₀ (evalRight vals A.toMvPoly) = 0 := by
              rw [hpd_const, ha0, map_zero]
            exact ((mem_vars_iff_pderiv_ne_zero hml_A j₀).mp hj₀A) hpd0
          have hb'_eq : b' = MvPolynomial.eval 0 (evalRight vals A.toMvPoly) := by
            dsimp only [b']
            rw [eval_restrictVarPoly]
            refine congrArg (fun f => MvPolynomial.eval f (evalRight vals A.toMvPoly)) ?_
            funext k; by_cases hk : k = j₀ <;> simp [hk, Function.update]
          have hb'_ne : b' ≠ 0 := by
            rw [hb'_eq, eval_zero_evalRight_of_rightVarCount_zero vals hArc0]
            have hA_orig : A.toMvPoly ≠ 0 := fun h0 => hA_ne (by rw [h0, map_zero])
            exact ROFExpr.eval_zero_ne_zero_of_isZeroJustified hA_j hA_orig
          let β : K := -b' * a'⁻¹
          have hβ_ne : β ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb'_ne) (inv_ne_zero ha'_ne)
          have hA_kill : restrictVarPoly j₀ β (evalRight vals A.toMvPoly) = 0 := by
            rw [restrictVarPoly_eq_of_isMultilinear hml_A j₀ β, hpd_const, h0_const,
              ← map_mul, ← map_add]
            have hval0 : β * a' + b' = 0 := by
              dsimp only [β]
              rw [mul_assoc, inv_mul_cancel₀ ha'_ne, mul_one, neg_add_cancel]
            rw [hval0, map_zero]
          refine ⟨i₀, j₀, β, Finset.mem_union_right _ hi₀B, Finset.mem_union_left _ hj₀A,
            hij, hβ_ne, ?_⟩
          have hi₀A : i₀ ∉ (evalRight vals A.toMvPoly).vars :=
            Finset.disjoint_right.mp hAB_disj hi₀B
          rw [MvPolynomial.pderiv_mul, pderiv_eq_zero_of_notMem_vars hi₀A, zero_mul, zero_add,
            map_mul, hA_kill, zero_mul]
      rcases hlt_either with hl_lt | hr_lt
      · obtain ⟨i₀, j₀, β, hi₀, hj₀, hne, hβ, hkill⟩ :=
          hside hl_ro hl_j hdisj hl_ne hr_ne (by omega) hl_lt (fun i hi j hj hij => by
            have h := hhess i (by rw [hvars_eq]; exact Finset.mem_union_left _ hi)
              j (by rw [hvars_eq]; exact Finset.mem_union_left _ hj) hij
            simp only [ROFExpr.toMvPoly, map_mul] at h
            exact h)
            (fun h2' hhess' => sv15_exists_clean_mul_factor vals hl_ro hl_j h2' hl_lt hhess')
        refine ⟨i₀, j₀, β, by rwa [hvars_eq], by rwa [hvars_eq], hne, hβ, ?_⟩
        simp only [ROFExpr.toMvPoly, map_mul]
        exact hkill
      · obtain ⟨i₀, j₀, β, hi₀, hj₀, hne, hβ, hkill⟩ :=
          hside hr_ro hr_j hdisj.symm hr_ne hl_ne (by omega) hr_lt (fun i hi j hj hij => by
            have h := hhess i (by rw [hvars_eq]; exact Finset.mem_union_right _ hi)
              j (by rw [hvars_eq]; exact Finset.mem_union_right _ hj) hij
            simp only [ROFExpr.toMvPoly, map_mul] at h
            rwa [mul_comm])
            (fun h2' hhess' => sv15_exists_clean_mul_factor vals hr_ro hr_j h2' hr_lt hhess')
        rw [mul_comm] at hkill
        refine ⟨i₀, j₀, β,
          by rw [hvars_eq, Finset.union_comm]; exact hi₀,
          by rw [hvars_eq, Finset.union_comm]; exact hj₀,
          hne, hβ, ?_⟩
        simp only [ROFExpr.toMvPoly, map_mul]
        exact hkill

/-- A polynomial `P : MvPolynomial (Fin d) K` is `t`-defective if it arises from a `0`-justified
ROF on `Fin d ⊕ Fin m` (`m ≤ t`) by substituting scalars `vals : Fin m → K` into the right
coordinates. -/
def IsTDefective {K : Type*} [CommRing K] {d : Nat} (t : Nat) (P : MvPolynomial (Fin d) K) :
    Prop :=
  ∃ (m : Nat), m ≤ t ∧ ∃ (Ψ : ROF K (Fin d ⊕ Fin m)) (vals : Fin m → K),
    Ψ.IsZeroJustified ∧ P = evalRight vals Ψ.toMvPoly

/-- Every `0`-justified ROF `Φ : ROF K (Fin d)` is `0`-defective. -/
theorem isTDefective_zero_of_isZeroJustified {K : Type*} [CommRing K] {d : Nat}
    {Φ : ROF K (Fin d)} (hΦ : Φ.IsZeroJustified) :
    IsTDefective 0 Φ.toMvPoly := by
  refine ⟨0, Nat.le_refl 0, Φ.reindex ⟨Sum.inl, Sum.inl_injective⟩, Fin.elim0,
    ROFExpr.isZeroJustified_reindex Sum.inl_injective hΦ, ?_⟩
  rw [ROF.toMvPoly_reindex]
  induction Φ.toMvPoly using MvPolynomial.induction_on with
  | C c => simp [evalRight]
  | add p q ihp ihq => rw [map_add, map_add, ← ihp, ← ihq]
  | mul_X p i ih =>
      rw [map_mul, map_mul, ← ih]
      simp [evalRight]

/-- `IsTDefective t` is closed under partial differentiation `pderiv i` (over any integral domain). -/
theorem isTDefective_pderiv {K : Type*} [CommRing K] [IsDomain K] {d t : Nat}
    {P : MvPolynomial (Fin d) K} (hP : IsTDefective t P) (i : Fin d) :
    IsTDefective t (MvPolynomial.pderiv i P) := by
  rcases hP with ⟨m, hm, Ψ, vals, hΨ, rfl⟩
  refine ⟨m, hm, Ψ.pderiv (Sum.inl i), vals, ROF.isZeroJustified_pderiv (Sum.inl i) hΨ, ?_⟩
  rw [pderiv_evalRight, ROF.toMvPoly_pderiv]

/-- Explicit bijection `Fin (d + 1) ≃ Fin d ⊕ Unit` isolating a chosen index `j₀ : Fin (d + 1)`
into `Sum.inr ()` and mapping the remaining `d` indices monotonically to `Sum.inl`. -/
def finIsolateEquiv {d : Nat} (j₀ : Fin (d + 1)) : Fin (d + 1) ≃ Fin d ⊕ Unit where
  toFun i :=
    if h : i = j₀ then Sum.inr ()
    else Sum.inl (if hlt : i.val < j₀.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩)
  invFun u :=
    match u with
    | Sum.inl k => j₀.succAbove k
    | Sum.inr () => j₀
  left_inv i := by
    by_cases h : i = j₀
    · simp [h]
    · simp only [h, ↓reduceDIte]
      by_cases hlt : i.val < j₀.val
      · simp only [hlt, ↓reduceDIte]
        have hcast : (⟨i.val, by omega⟩ : Fin d).castSucc < j₀ := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hcast]
        ext; rfl
      · simp only [hlt, ↓reduceDIte]
        have hgt : j₀.val < i.val := by
          have hne : i.val ≠ j₀.val := fun hv => h (Fin.ext hv)
          omega
        have hle : j₀ ≤ (⟨i.val - 1, by omega⟩ : Fin d).castSucc := by
          change j₀.val ≤ i.val - 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        ext; dsimp; omega
  right_inv u := by
    cases u with
    | inr x => cases x; simp
    | inl k =>
        have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
        simp only [hne, ↓reduceDIte, Sum.inl.injEq]
        by_cases hlt : k.castSucc < j₀
        · have hval : (j₀.succAbove k).val = k.val := by simp [Fin.succAbove, hlt]
          have hlt' : (j₀.succAbove k).val < j₀.val := by rw [hval]; exact hlt
          simp only [hlt', ↓reduceDIte]
          ext; exact hval
        · have hval : (j₀.succAbove k).val = k.val + 1 := by simp [Fin.succAbove, hlt]
          have hlt' : ¬ (j₀.succAbove k).val < j₀.val := by
            rw [hval]
            have : j₀.val ≤ k.val := Nat.le_of_not_lt hlt
            omega
          simp only [hlt', ↓reduceDIte]
          ext; dsimp; omega

/-- Drop coordinate `j₀` from a polynomial on `Fin (d + 1)` by substituting `x_{j₀} := β` and
reindexing the remaining `d` variables via `finIsolateEquiv j₀`. -/
noncomputable def dropCoordSubst {K : Type*} [CommRing K] {d : Nat}
    (j₀ : Fin (d + 1)) (β : K) :
    MvPolynomial (Fin (d + 1)) K →+* MvPolynomial (Fin d) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    match finIsolateEquiv j₀ i with
    | Sum.inl k => MvPolynomial.X k
    | Sum.inr () => MvPolynomial.C β

/-- `dropCoordSubst j₀ β` factors through `restrictVarPoly j₀ β`. -/
theorem dropCoordSubst_restrictVarPoly {K : Type*} [CommRing K] {d : Nat}
    (j₀ : Fin (d + 1)) (β : K) (P : MvPolynomial (Fin (d + 1)) K) :
    dropCoordSubst j₀ β (restrictVarPoly j₀ β P) = dropCoordSubst j₀ β P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dropCoordSubst, restrictVarPoly, partialSubstHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, map_mul, ih, map_mul]
      congr 1
      by_cases hi : i = j₀
      · subst hi
        simp [restrictVarPoly, partialSubstHom, dropCoordSubst, finIsolateEquiv]
      · simp [restrictVarPoly, partialSubstHom, dropCoordSubst, hi]

/-- Applying `dropCoordSubst j₀ β` to a `t`-defective polynomial on `Fin (d + 1)` yields a
`(t + 1)`-defective polynomial on `Fin d`. -/
theorem isTDefective_succ_of_dropCoordSubst {K : Type*} [CommRing K] {d t : Nat}
    {P : MvPolynomial (Fin (d + 1)) K} (hP : IsTDefective t P) (j₀ : Fin (d + 1)) (β : K) :
    IsTDefective (t + 1) (dropCoordSubst j₀ β P) := by
  rcases hP with ⟨m, hm, Ψ, vals, hΨ, rfl⟩
  let e : (Fin (d + 1) ⊕ Fin m) ≃ (Fin d ⊕ Fin (m + 1)) :=
    { toFun := fun u =>
        match u with
        | Sum.inl i =>
            match finIsolateEquiv j₀ i with
            | Sum.inl k => Sum.inl k
            | Sum.inr () => Sum.inr (Fin.last m)
        | Sum.inr s => Sum.inr s.castSucc
      invFun := fun v =>
        match v with
        | Sum.inl k => Sum.inl (j₀.succAbove k)
        | Sum.inr s =>
            if h : s.val < m then Sum.inr ⟨s.val, h⟩ else Sum.inl j₀
      left_inv := fun u => by
        cases u with
        | inr s => simp [s.isLt]
        | inl i =>
            dsimp only
            cases h : finIsolateEquiv j₀ i with
            | inl k =>
                dsimp only
                have := congrArg (finIsolateEquiv j₀).symm h
                simp only [Equiv.symm_apply_apply] at this
                exact congrArg Sum.inl this.symm
            | inr x =>
                cases x
                simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
                have := congrArg (finIsolateEquiv j₀).symm h
                simp only [Equiv.symm_apply_apply] at this
                exact congrArg Sum.inl this.symm
      right_inv := fun v => by
        cases v with
        | inl k =>
            dsimp
            have h := (finIsolateEquiv j₀).apply_symm_apply (Sum.inl k)
            change finIsolateEquiv j₀ (j₀.succAbove k) = Sum.inl k at h
            rw [h]
        | inr s =>
            by_cases h : s.val < m
            · simp [h]
            · simp only [h, ↓reduceDIte]
              have hs := s.isLt
              have hlast : s = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
              have hj : finIsolateEquiv j₀ j₀ = Sum.inr () := by simp [finIsolateEquiv]
              rw [hj, hlast] }
  let vals' : Fin (m + 1) → K := Fin.snoc vals β
  refine ⟨m + 1, Nat.succ_le_succ hm, Ψ.reindex e.toEmbedding, vals',
    ROFExpr.isZeroJustified_reindex e.injective hΨ, ?_⟩
  rw [ROF.toMvPoly_reindex]
  induction Ψ.toMvPoly using MvPolynomial.induction_on with
  | C c => simp [dropCoordSubst, evalRight]
  | add p q ihp ihq => rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p u ih =>
      rw [map_mul, map_mul, map_mul, map_mul, ih]
      congr 1
      cases u with
      | inr s =>
          simp [evalRight, dropCoordSubst, e, vals', Fin.snoc_castSucc]
      | inl i =>
          simp only [evalRight, dropCoordSubst, MvPolynomial.eval₂Hom_X', MvPolynomial.rename_X,
            Equiv.toEmbedding_apply]
          cases h : finIsolateEquiv j₀ i with
          | inl k =>
              have he : e (Sum.inl i) = Sum.inl k := by simp [e, h]
              rw [he]
          | inr x =>
              cases x
              have he : e (Sum.inl i) = Sum.inr (Fin.last m) := by simp [e, h]
              rw [he]; simp [vals', Fin.snoc_last]

/-- Applying `dropCoordSubst i₀ 0 ∘ pderiv i₀` to a `t`-defective polynomial on `Fin (d + 1)`
yields a `t`-defective polynomial on `Fin d` (without increasing `t`!). -/
theorem isTDefective_dropCoord_pderiv {K : Type*} [CommRing K] [IsDomain K] {d t : Nat}
    {P : MvPolynomial (Fin (d + 1)) K} (hP : IsTDefective t P) (i₀ : Fin (d + 1)) :
    IsTDefective t (dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ P)) := by
  rcases hP with ⟨m, hm, Ψ, vals, hΨ, rfl⟩
  let Ψ' := Ψ.pderiv (Sum.inl i₀)
  have hΨ'_j : Ψ'.IsZeroJustified := ROF.isZeroJustified_pderiv (Sum.inl i₀) hΨ
  have hnot_i₀ : Sum.inl i₀ ∉ Ψ'.vars := fun hmem =>
    (Finset.mem_erase.mp (ROFExpr.vars_pderiv_subset (Sum.inl i₀) Ψ.readOnce hmem)).1 rfl
  by_cases hd0 : d = 0
  · subst hd0
    have hvars : (dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (evalRight vals Ψ.toMvPoly))).vars = ∅ := by
      ext k; exact Fin.elim0 k
    let c := MvPolynomial.eval 0 (dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (evalRight vals Ψ.toMvPoly)))
    have hconst := eq_C_eval_of_vars_empty hvars 0
    refine ⟨0, Nat.zero_le t, ROF.const c, Fin.elim0, trivial, ?_⟩
    simpa [c, evalRight] using hconst
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let g : Fin (d + 1) ⊕ Fin m → Fin d ⊕ Fin m := fun u =>
      match u with
      | Sum.inl i =>
          match finIsolateEquiv i₀ i with
          | Sum.inl k => Sum.inl k
          | Sum.inr () => Sum.inl ⟨0, hdpos⟩
      | Sum.inr s => Sum.inr s
    have hginj : ∀ u ∈ Ψ'.vars, ∀ v ∈ Ψ'.vars, g u = g v → u = v := by
      intro u hu v hv huv
      have hu_ne : u ≠ Sum.inl i₀ := fun h => hnot_i₀ (h ▸ hu)
      have hv_ne : v ≠ Sum.inl i₀ := fun h => hnot_i₀ (h ▸ hv)
      cases u with
      | inr s =>
          cases v with
          | inr s' =>
              have : s = s' := Sum.inr.inj huv
              subst this; rfl
          | inl j =>
              dsimp only [g] at huv
              cases hfj : finIsolateEquiv i₀ j <;> rw [hfj] at huv <;> exact absurd huv Sum.inr_ne_inl
      | inl i =>
          have hi_ne : i ≠ i₀ := fun h => hu_ne (congrArg Sum.inl h)
          have hfi : ∃ k, finIsolateEquiv i₀ i = Sum.inl k := by
            cases h : finIsolateEquiv i₀ i with
            | inl k => exact ⟨k, rfl⟩
            | inr x =>
                cases x
                have := congrArg (finIsolateEquiv i₀).symm h
                simp only [Equiv.symm_apply_apply] at this
                exact absurd this hi_ne
          rcases hfi with ⟨k₁, hk₁⟩
          cases v with
          | inr s' => simp [g, hk₁] at huv
          | inl j =>
              have hj_ne : j ≠ i₀ := fun h => hv_ne (congrArg Sum.inl h)
              have hfj : ∃ k, finIsolateEquiv i₀ j = Sum.inl k := by
                cases h : finIsolateEquiv i₀ j with
                | inl k => exact ⟨k, rfl⟩
                | inr x =>
                    cases x
                    have := congrArg (finIsolateEquiv i₀).symm h
                    simp only [Equiv.symm_apply_apply] at this
                    exact absurd this hj_ne
              rcases hfj with ⟨k₂, hk₂⟩
              simp only [g, hk₁, hk₂, Sum.inl.injEq] at huv
              subst huv
              have hij := (finIsolateEquiv i₀).injective (hk₁.trans hk₂.symm)
              subst hij; rfl
    have hro_g : ∀ {e : ROFExpr K (Fin (d + 1) ⊕ Fin m)}, e.IsReadOnce →
        (∀ u ∈ e.vars, ∀ v ∈ e.vars, g u = g v → u = v) → (e.reindex g).IsReadOnce := by
      intro e
      induction e with
      | const _ => intro _ _; trivial
      | affine _ _ _ => intro _ _; trivial
      | add l r ihl ihr =>
          rintro ⟨hd, hl, hr⟩ hinj
          refine ⟨?_, ihl hl (fun u hu v hv => hinj u (Finset.mem_union_left _ hu) v
            (Finset.mem_union_left _ hv)),
            ihr hr (fun u hu v hv => hinj u (Finset.mem_union_right _ hu) v
              (Finset.mem_union_right _ hv))⟩
          rw [ROFExpr.vars_reindex, ROFExpr.vars_reindex, Finset.disjoint_left]
          intro y hyl hyr
          rcases Finset.mem_image.mp hyl with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hyr with ⟨v, hv, hgv⟩
          have huv := hinj u (Finset.mem_union_left _ hu) v (Finset.mem_union_right _ hv) hgv.symm
          subst huv
          exact Finset.disjoint_left.mp hd hu hv
      | mul l r ihl ihr =>
          rintro ⟨hd, hl, hr⟩ hinj
          refine ⟨?_, ihl hl (fun u hu v hv => hinj u (Finset.mem_union_left _ hu) v
            (Finset.mem_union_left _ hv)),
            ihr hr (fun u hu v hv => hinj u (Finset.mem_union_right _ hu) v
              (Finset.mem_union_right _ hv))⟩
          rw [ROFExpr.vars_reindex, ROFExpr.vars_reindex, Finset.disjoint_left]
          intro y hyl hyr
          rcases Finset.mem_image.mp hyl with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hyr with ⟨v, hv, hgv⟩
          have huv := hinj u (Finset.mem_union_left _ hu) v (Finset.mem_union_right _ hv) hgv.symm
          subst huv
          exact Finset.disjoint_left.mp hd hu hv
    have hj_g : ∀ {e : ROFExpr K (Fin (d + 1) ⊕ Fin m)}, e.IsZeroJustified →
        (e.reindex g).IsZeroJustified := by
      intro e
      induction e with
      | const _ => intro _; trivial
      | affine a u b =>
          intro hj hne
          apply hj; intro h0; apply hne
          change (ROFExpr.reindex g (ROFExpr.affine a u b)).toMvPoly = 0
          rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
      | add l r ihl ihr =>
          rintro ⟨hroot, hl, hr⟩
          refine ⟨?_, ihl hl, ihr hr⟩
          intro hne
          have hev : (ROFExpr.add (l.reindex g) (r.reindex g)).eval 0 = (ROFExpr.add l r).eval 0 := by
            change (ROFExpr.reindex g (ROFExpr.add l r)).eval 0 = _
            rw [ROFExpr.eval_reindex]; rfl
          rw [hev]
          refine hroot fun h0 => hne ?_
          change (ROFExpr.reindex g (ROFExpr.add l r)).toMvPoly = 0
          rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
      | mul l r ihl ihr =>
          rintro ⟨hroot, hl, hr⟩
          refine ⟨?_, ihl hl, ihr hr⟩
          intro hne
          have hev : (ROFExpr.mul (l.reindex g) (r.reindex g)).eval 0 = (ROFExpr.mul l r).eval 0 := by
            change (ROFExpr.reindex g (ROFExpr.mul l r)).eval 0 = _
            rw [ROFExpr.eval_reindex]; rfl
          rw [hev]
          refine hroot fun h0 => hne ?_
          change (ROFExpr.reindex g (ROFExpr.mul l r)).toMvPoly = 0
          rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
    refine ⟨m, hm, ⟨Ψ'.expr.reindex g, hro_g Ψ'.readOnce hginj⟩, vals, hj_g hΨ'_j, ?_⟩
    change dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (evalRight vals Ψ.toMvPoly)) =
      evalRight vals (Ψ'.expr.reindex g).toMvPoly
    rw [ROFExpr.toMvPoly_reindex, pderiv_evalRight, ← ROF.toMvPoly_pderiv]
    have hnot_vars : Sum.inl i₀ ∉ Ψ'.toMvPoly.vars :=
      fun hv => hnot_i₀ (ROFExpr.vars_toMvPoly_subset Ψ'.expr hv)
    have hQeq : Ψ'.toMvPoly = ∑ μ ∈ Ψ'.toMvPoly.support,
        MvPolynomial.monomial μ (Ψ'.toMvPoly.coeff μ) := MvPolynomial.as_sum _
    change dropCoordSubst i₀ 0 (evalRight vals Ψ'.toMvPoly) =
      evalRight vals (MvPolynomial.rename g Ψ'.toMvPoly)
    conv_lhs => rw [hQeq, map_sum, map_sum]
    conv_rhs => rw [hQeq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
      Finsupp.prod, map_prod, map_prod, map_prod, map_prod]
    simp only [evalRight, dropCoordSubst, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [map_pow, map_pow, map_pow, map_pow]
    congr 1
    cases u with
    | inr s => simp [evalRight, dropCoordSubst, g]
    | inl i =>
        have hi_ne : i ≠ i₀ := by
          intro heq
          apply hnot_vars
          rw [← heq]
          exact (MvPolynomial.mem_vars_iff_mem_support (Sum.inl i)).mpr ⟨μ, hμ, hu⟩
        cases h : finIsolateEquiv i₀ i with
        | inl k => simp [evalRight, dropCoordSubst, g, h]
        | inr x =>
            cases x
            have := congrArg (finIsolateEquiv i₀).symm h
            simp only [Equiv.symm_apply_apply] at this
            exact absurd this hi_ne

/-- Full multilinear product monomial `∏ i : Fin d, X i` in `MvPolynomial (Fin d) K`. -/
noncomputable def fullMonomial (K : Type*) [CommRing K] (d : Nat) : MvPolynomial (Fin d) K :=
  ∏ i : Fin d, MvPolynomial.X i

/-- `pderiv i₀ (fullMonomial K (d + 1))` evaluated under `dropCoordSubst i₀ 0` equals
`fullMonomial K d`. -/
theorem dropCoordSubst_pderiv_fullMonomial {K : Type*} [CommRing K] {d : Nat}
    (i₀ : Fin (d + 1)) :
    dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (fullMonomial K (d + 1))) = fullMonomial K d := by
  have hsplit : fullMonomial K (d + 1) =
      MvPolynomial.X i₀ * ∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X i := by
    unfold fullMonomial
    exact (Finset.mul_prod_erase Finset.univ (fun i : Fin (d + 1) => (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) K))
      (Finset.mem_univ i₀)).symm
  have hnot : i₀ ∉ (∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) K)).vars := by
    intro hmem
    have hprod := MvPolynomial.vars_prod (s := Finset.univ.erase i₀)
      (fun i : Fin (d + 1) => (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) K)) hmem
    rw [Finset.mem_biUnion] at hprod
    rcases hprod with ⟨i, hi, hi₀⟩
    rcases subsingleton_or_nontrivial K with hsub | hnt
    · have h0 : (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) K) = 0 := Subsingleton.elim _ _
      rw [h0] at hi₀; simp at hi₀
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hi₀
      exact (Finset.mem_erase.mp hi).1 hi₀.symm
  rw [hsplit, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
    pderiv_eq_zero_of_notMem_vars hnot, mul_zero, add_zero, map_prod]
  unfold fullMonomial
  symm
  refine Finset.prod_bij (fun (k : Fin d) _ => i₀.succAbove k)
    (fun k _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ k, Finset.mem_univ _⟩)
    (fun a _ b _ hab => Fin.succAbove_right_injective hab)
    (fun i hi => ?_)
    (fun k _ => ?_)
  · have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    cases h : finIsolateEquiv i₀ i with
    | inl k =>
        refine ⟨k, Finset.mem_univ _, ?_⟩
        have := congrArg (finIsolateEquiv i₀).symm h
        simp only [Equiv.symm_apply_apply] at this
        exact this.symm
    | inr x =>
        cases x
        have := congrArg (finIsolateEquiv i₀).symm h
        simp only [Equiv.symm_apply_apply] at this
        exact absurd this hne
  · simp only [dropCoordSubst, MvPolynomial.eval₂Hom_X']
    have h := (finIsolateEquiv i₀).apply_symm_apply (Sum.inl k)
    change finIsolateEquiv i₀ (i₀.succAbove k) = Sum.inl k at h
    rw [h]

/-- `dropCoordSubst j₀ β (fullMonomial K (d + 1)) = C β * fullMonomial K d`. -/
theorem dropCoordSubst_fullMonomial {K : Type*} [CommRing K] {d : Nat}
    (j₀ : Fin (d + 1)) (β : K) :
    dropCoordSubst j₀ β (fullMonomial K (d + 1)) = MvPolynomial.C β * fullMonomial K d := by
  have hsplit : fullMonomial K (d + 1) =
      MvPolynomial.X j₀ * ∏ i ∈ Finset.univ.erase j₀, MvPolynomial.X i := by
    unfold fullMonomial
    exact (Finset.mul_prod_erase Finset.univ
      (fun i : Fin (d + 1) => (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) K))
      (Finset.mem_univ j₀)).symm
  rw [hsplit, map_mul, map_prod]
  have hX : dropCoordSubst j₀ β (MvPolynomial.X j₀) = MvPolynomial.C β := by
    simp [dropCoordSubst, finIsolateEquiv]
  rw [hX]
  congr 1
  unfold fullMonomial
  symm
  refine Finset.prod_bij (fun (k : Fin d) _ => j₀.succAbove k)
    (fun k _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩)
    (fun a _ b _ hab => Fin.succAbove_right_injective hab)
    (fun i hi => ?_)
    (fun k _ => ?_)
  · have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    cases h : finIsolateEquiv j₀ i with
    | inl k =>
        refine ⟨k, Finset.mem_univ _, ?_⟩
        have := congrArg (finIsolateEquiv j₀).symm h
        simp only [Equiv.symm_apply_apply] at this
        exact this.symm
    | inr x =>
        cases x
        have := congrArg (finIsolateEquiv j₀).symm h
        simp only [Equiv.symm_apply_apply] at this
        exact absurd this hne
  · simp only [dropCoordSubst, MvPolynomial.eval₂Hom_X']
    have h := (finIsolateEquiv j₀).apply_symm_apply (Sum.inl k)
    change finIsolateEquiv j₀ (j₀.succAbove k) = Sum.inl k at h
    rw [h]

/-- Exact monomial support of `C c * fullMonomial K d` when `c ≠ 0`: singleton `{∑ i, single i 1}`
of degree `d`. -/
theorem support_C_mul_fullMonomial {K : Type*} [Field K] {d : Nat} {c : K} (_hc : c ≠ 0) :
    ∀ μ ∈ (MvPolynomial.C c * fullMonomial K d).support, (μ.sum fun _ e => e) = d := by
  have hmono : MvPolynomial.C c * fullMonomial K d =
      MvPolynomial.monomial (∑ i : Fin d, Finsupp.single i 1) c := by
    rw [MvPolynomial.monomial_eq]
    congr 1
    unfold fullMonomial
    rw [Finsupp.prod]
    have hsupp : (∑ i : Fin d, Finsupp.single i (1 : Nat)).support = Finset.univ := by
      ext i
      simp [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
    rw [hsupp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hval : (∑ j : Fin d, Finsupp.single j (1 : Nat)) i = 1 := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Finsupp.single_eq_of_ne (Ne.symm hji)
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hval, pow_one]
  intro μ hμ
  rw [hmono, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ
  have hμeq : μ = ∑ i : Fin d, Finsupp.single i 1 := by
    by_contra hne
    simp [Ne.symm hne] at hμ
  subst hμeq
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have h1 : ∀ i : Fin d, (∑ j : Fin d, Finsupp.single j (1 : Nat)) i = 1 := fun i => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Finsupp.single_eq_of_ne (Ne.symm hji)
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  simp [h1]

/-- **Shpilka–Volkovich Hardness of Representation for `t`-Defective ROFs
(`sv15_monomial_not_sum_of_k_tDefective_rofs`):**
Over ANY field `K`, for every `k ≥ 1`, `t : Nat`, and `d ≥ 3 * k + t - 2` (equivalently
`3 * k + t ≤ d + 2`), no nonzero scalar multiple `C c * ∏ i : Fin d, X i` (`c ≠ 0`) can be
expressed as a sum of `k` `t`-defective ROFs. -/
theorem sv15_monomial_not_sum_of_k_tDefective_rofs {K : Type*} [Field K] :
    ∀ (k : Nat), 1 ≤ k → ∀ (t d : Nat), 3 * k + t ≤ d + 2 →
      ∀ (c : K), c ≠ 0 →
      ∀ (P : Fin k → MvPolynomial (Fin d) K),
        (∀ m : Fin k, IsTDefective t (P m)) →
        MvPolynomial.C c * fullMonomial K d = ∑ m : Fin k, P m → False := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
      intro _ t d hbound c hc P hP hsum
      cases k' with
      | zero =>
          -- Base case `k = 1`: `t + 1 ≤ d`.
          have hdpos : 1 ≤ d := by omega
          have hP0 : MvPolynomial.C c * fullMonomial K d = P 0 := by
            simpa [Fin.sum_univ_one] using hsum
          rcases hP 0 with ⟨m, hm, Ψ, vals, hΨ, hP0eq⟩
          have hne : evalRight vals Ψ.toMvPoly ≠ 0 := by
            rw [← hP0eq, ← hP0]
            intro h0
            have hev := congrArg (MvPolynomial.eval (fun _ : Fin d => (1 : K))) h0
            simp [fullMonomial] at hev
            exact hc hev
          have hev0 : MvPolynomial.eval 0 (evalRight vals Ψ.toMvPoly) = 0 := by
            rw [← hP0eq, ← hP0]
            simp only [map_mul, MvPolynomial.eval_C, fullMonomial, map_prod, MvPolynomial.eval_X,
              Pi.zero_apply]
            have h0 : (∏ _i : Fin d, (0 : K)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ ⟨0, hdpos⟩) rfl
            rw [h0, mul_zero]
          obtain ⟨μ, hμ, _, hdeg⟩ :=
            (sv15_tDefective_minDeg_le vals Ψ.readOnce hΨ).1 hne hev0
          change μ ∈ (evalRight vals Ψ.toMvPoly).support at hμ
          rw [← hP0eq, ← hP0] at hμ
          have hμd := support_C_mul_fullMonomial hc μ hμ
          have hrc_le := rightVarCount_le Ψ.expr
          omega
      | succ k'' =>
          -- Inductive step `k = k'' + 2 ≥ 2`, so `d ≥ 3*(k'' + 2) + t - 2 = 3*k'' + t + 4 ≥ 4`.
          have hk1 : 1 ≤ k'' + 1 := Nat.succ_pos k''
          -- Case 1: some summand `P m₀ = 0`.
          by_cases hzero_term : ∃ m₀ : Fin (k'' + 2), P m₀ = 0
          · rcases hzero_term with ⟨m₀, hm₀⟩
            let P' : Fin (k'' + 1) → MvPolynomial (Fin d) K := fun l => P (m₀.succAbove l)
            have hsum' : MvPolynomial.C c * fullMonomial K d = ∑ l : Fin (k'' + 1), P' l := by
              rw [hsum, Fin.sum_univ_succAbove _ m₀, hm₀, zero_add]
            exact ih hk1 t d (by omega) c hc P' (fun l => hP (m₀.succAbove l)) hsum'
          push Not at hzero_term
          -- Case 2: some summand `P m₀` misses some variable `i₀ : Fin d`.
          by_cases hmiss : ∃ (m₀ : Fin (k'' + 2)) (i₀ : Fin d), i₀ ∉ (P m₀).vars
          · rcases hmiss with ⟨m₀, i₀, hi₀⟩
            obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
            let P' : Fin (k'' + 1) → MvPolynomial (Fin d') K :=
              fun l => dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (P (m₀.succAbove l)))
            have hsum' : MvPolynomial.C c * fullMonomial K d' = ∑ l : Fin (k'' + 1), P' l := by
              have h1 := congrArg (fun Q => dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ Q)) hsum
              rw [MvPolynomial.pderiv_C_mul, map_mul, dropCoordSubst, MvPolynomial.eval₂Hom_C,
                ← dropCoordSubst, dropCoordSubst_pderiv_fullMonomial] at h1
              rw [h1, map_sum, map_sum, Fin.sum_univ_succAbove _ m₀,
                pderiv_eq_zero_of_notMem_vars hi₀, map_zero, zero_add]
            exact ih hk1 t d' (by omega) c hc P'
              (fun l => isTDefective_dropCoord_pderiv (hP (m₀.succAbove l)) i₀) hsum'
          push Not at hmiss
          -- Case 3: some summand `P m₀` has `pderiv j₀ (pderiv i₀ (P m₀)) = 0` for `i₀ ≠ j₀`.
          by_cases hhess0 : ∃ (m₀ : Fin (k'' + 2)) (i₀ j₀ : Fin d),
              i₀ ≠ j₀ ∧ MvPolynomial.pderiv j₀ (MvPolynomial.pderiv i₀ (P m₀)) = 0
          · rcases hhess0 with ⟨m₀, i₀, j₀, hij, hpd2⟩
            obtain ⟨d₁, rfl⟩ : ∃ d₁, d = d₁ + 1 := ⟨d - 1, by omega⟩
            obtain ⟨d₂, rfl⟩ : ∃ d₂, d₁ = d₂ + 1 := ⟨d₁ - 1, by omega⟩
            -- Map `j₀` across `finIsolateEquiv i₀` into `Fin (d₂ + 1)`.
            have hj₀_inl : ∃ j₁ : Fin (d₂ + 1), finIsolateEquiv i₀ j₀ = Sum.inl j₁ := by
              cases h : finIsolateEquiv i₀ j₀ with
              | inl j₁ => exact ⟨j₁, rfl⟩
              | inr x =>
                  cases x
                  have := congrArg (finIsolateEquiv i₀).symm h
                  simp only [Equiv.symm_apply_apply] at this
                  exact absurd this.symm hij
            rcases hj₀_inl with ⟨j₁, hj₁⟩
            have hcomm : ∀ Q : MvPolynomial (Fin (d₂ + 1 + 1)) K,
                MvPolynomial.pderiv j₁ (dropCoordSubst i₀ 0 Q) =
                  dropCoordSubst i₀ 0 (MvPolynomial.pderiv j₀ Q) := by
              intro Q
              induction Q using MvPolynomial.induction_on with
              | C a => simp [dropCoordSubst]
              | add p q ihp ihq => simp [map_add, ihp, ihq]
              | mul_X p u ih =>
                  rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul,
                    map_mul, ih]
                  by_cases hu : u = j₀
                  · subst hu
                    simp [dropCoordSubst, hj₁]
                  · rw [MvPolynomial.pderiv_X_of_ne hu, map_zero, mul_zero, add_zero]
                    have hpd0 : MvPolynomial.pderiv j₁
                        (dropCoordSubst i₀ 0 (MvPolynomial.X u : MvPolynomial (Fin (d₂ + 1 + 1)) K)) = 0 := by
                      simp only [dropCoordSubst, MvPolynomial.eval₂Hom_X']
                      cases hfu : finIsolateEquiv i₀ u with
                      | inr x => simp
                      | inl k =>
                          have hkj : k ≠ j₁ := fun h => hu ((finIsolateEquiv i₀).injective
                            (hfu.trans (h ▸ hj₁.symm)))
                          exact MvPolynomial.pderiv_X_of_ne hkj
                    rw [hpd0, mul_zero, add_zero]
            let P' : Fin (k'' + 1) → MvPolynomial (Fin d₂) K := fun l =>
              dropCoordSubst j₁ 0 (MvPolynomial.pderiv j₁
                (dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (P (m₀.succAbove l)))))
            have hsum' : MvPolynomial.C c * fullMonomial K d₂ = ∑ l : Fin (k'' + 1), P' l := by
              have h1 := congrArg (fun Q => dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ Q)) hsum
              rw [MvPolynomial.pderiv_C_mul, map_mul, dropCoordSubst, MvPolynomial.eval₂Hom_C,
                ← dropCoordSubst, dropCoordSubst_pderiv_fullMonomial] at h1
              have h2 := congrArg (fun Q => dropCoordSubst j₁ 0 (MvPolynomial.pderiv j₁ Q)) h1
              rw [MvPolynomial.pderiv_C_mul, map_mul, dropCoordSubst, MvPolynomial.eval₂Hom_C,
                ← dropCoordSubst, dropCoordSubst_pderiv_fullMonomial] at h2
              rw [h2, map_sum, map_sum, map_sum, map_sum, Fin.sum_univ_succAbove _ m₀]
              rw [hcomm, hpd2, map_zero, map_zero, zero_add]
            exact ih hk1 t d₂ (by omega) c hc P'
              (fun l => isTDefective_dropCoord_pderiv
                (isTDefective_dropCoord_pderiv (hP (m₀.succAbove l)) i₀) j₁) hsum'
          push Not at hhess0
          -- Case 4: every summand depends on all `d` variables and has nonzero mixed `∂_j ∂_i`.
          -- Apply `sv15_exists_clean_mul_factor` to summand `0`!
          rcases hP 0 with ⟨m, hm, Ψ, vals, hΨ, hP0eq⟩
          have hvars0 : (evalRight vals Ψ.toMvPoly).vars = Finset.univ := by
            ext i
            simp only [Finset.mem_univ, iff_true]
            rw [← hP0eq]
            exact hmiss 0 i
          have hcard0 : (evalRight vals Ψ.toMvPoly).vars.card = d := by rw [hvars0]; simp
          have hrc_lt : rightVarCount Ψ.expr < (evalRight vals Ψ.toMvPoly).vars.card := by
            have := rightVarCount_le Ψ.expr
            rw [hcard0]; omega
          obtain ⟨i₀, j₀, β, _, _, hij, hβ, hkill⟩ :=
            sv15_exists_clean_mul_factor vals Ψ.readOnce hΨ
              (by change 2 ≤ (evalRight vals Ψ.toMvPoly).vars.card; rw [hcard0]; omega) hrc_lt
              (fun i _ j _ hne => by
                change MvPolynomial.pderiv j (MvPolynomial.pderiv i (evalRight vals Ψ.toMvPoly)) ≠ 0
                rw [← hP0eq]; exact hhess0 0 i j hne)
          change restrictVarPoly j₀ β (MvPolynomial.pderiv i₀ (evalRight vals Ψ.toMvPoly)) = 0
            at hkill
          rw [← hP0eq] at hkill
          obtain ⟨d₁, rfl⟩ : ∃ d₁, d = d₁ + 1 := ⟨d - 1, by omega⟩
          obtain ⟨d₂, rfl⟩ : ∃ d₂, d₁ = d₂ + 1 := ⟨d₁ - 1, by omega⟩
          have hj₀_inl : ∃ j₁ : Fin (d₂ + 1), finIsolateEquiv i₀ j₀ = Sum.inl j₁ := by
            cases h : finIsolateEquiv i₀ j₀ with
            | inl j₁ => exact ⟨j₁, rfl⟩
            | inr x =>
                cases x
                have := congrArg (finIsolateEquiv i₀).symm h
                simp only [Equiv.symm_apply_apply] at this
                exact absurd this.symm hij
          rcases hj₀_inl with ⟨j₁, hj₁⟩
          have hkill_drop :
              dropCoordSubst j₁ β (dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (P 0))) = 0 := by
            have hcomm_sub : ∀ Q : MvPolynomial (Fin (d₂ + 1 + 1)) K,
                dropCoordSubst j₁ β (dropCoordSubst i₀ 0 Q) =
                  dropCoordSubst j₁ β (dropCoordSubst i₀ 0 (restrictVarPoly j₀ β Q)) := by
              intro Q
              induction Q using MvPolynomial.induction_on with
              | C a => simp [dropCoordSubst, restrictVarPoly, partialSubstHom]
              | add p q ihp ihq => simp [map_add, ihp, ihq]
              | mul_X p u ih =>
                  rw [map_mul, map_mul, map_mul, map_mul, map_mul, ih]
                  congr 1
                  by_cases hu : u = j₀
                  · subst hu
                    simp only [restrictVarPoly, partialSubstHom, dropCoordSubst,
                      MvPolynomial.eval₂Hom_X', ↓reduceIte, MvPolynomial.eval₂Hom_C]
                    rw [hj₁]
                    simp [finIsolateEquiv]
                  · simp [restrictVarPoly, partialSubstHom, hu]
            rw [hcomm_sub, hkill, map_zero, map_zero]
          let P' : Fin (k'' + 1) → MvPolynomial (Fin d₂) K := fun l =>
            dropCoordSubst j₁ β (dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ (P l.succ)))
          have hsum' : MvPolynomial.C (c * β) * fullMonomial K d₂ = ∑ l : Fin (k'' + 1), P' l := by
            have h1 := congrArg (fun Q => dropCoordSubst i₀ 0 (MvPolynomial.pderiv i₀ Q)) hsum
            rw [MvPolynomial.pderiv_C_mul, map_mul, dropCoordSubst, MvPolynomial.eval₂Hom_C,
              ← dropCoordSubst, dropCoordSubst_pderiv_fullMonomial] at h1
            have h2 := congrArg (dropCoordSubst j₁ β) h1
            rw [map_mul, dropCoordSubst, MvPolynomial.eval₂Hom_C, ← dropCoordSubst,
              dropCoordSubst_fullMonomial, ← mul_assoc, ← map_mul] at h2
            rw [h2, map_sum, map_sum, map_sum, Fin.sum_univ_succ, hkill_drop, zero_add]
          exact ih hk1 (t + 1) d₂ (by omega) (c * β) (mul_ne_zero hc hβ) P'
            (fun l => isTDefective_succ_of_dropCoordSubst
              (isTDefective_dropCoord_pderiv (hP l.succ) i₀) j₁ β) hsum'

/-- **Hardness of Representation for `0`-Justified Sums of `k` ROFs
(`sv15_monomial_not_sum_of_k_zeroJustified_rofs`):**
Over ANY field `K`, for every `k ≥ 1` and `d ≥ 3 * k - 2` (i.e., `3 * k ≤ d + 2`), no nonzero
scalar multiple `C c * ∏ i : Fin d, X i` can be written as a sum of `k` `0`-justified ROFs. -/
theorem sv15_monomial_not_sum_of_k_zeroJustified_rofs {K : Type*} [Field K]
    {k d : Nat} (hk : 1 ≤ k) (hd : 3 * k ≤ d + 2) {c : K} (hc : c ≠ 0)
    (Φ : Fin k → ROF K (Fin d)) (hΦ : ∀ m, (Φ m).IsZeroJustified) :
    MvPolynomial.C c * fullMonomial K d ≠ ∑ m : Fin k, (Φ m).toMvPoly := fun heq =>
  sv15_monomial_not_sum_of_k_tDefective_rofs k hk 0 d (by omega) c hc
    (fun m => (Φ m).toMvPoly) (fun m => isTDefective_zero_of_isZeroJustified (hΦ m)) heq

/-- **Zero-Justified Sum-of-`k`-ROFs Weight Bound (`sv15_zeroJustified_sum_of_k_rofs_weight_bound`):**
If `f = ∑ m : Fin k, (Φ m).toMvPoly ≠ 0` (`k ≥ 1`) is a nonzero sum of `k` `0`-justified ROFs
over ANY field `K`, then there exists a subset `S : Finset (Fin n)` with `S.card ≤ 3 * k - 3`
such that `restrictZeroOutsidePoly S f ≠ 0`. -/
theorem sv15_zeroJustified_sum_of_k_rofs_weight_bound {K : Type*} [Field K] {n k : Nat}
    (hk : 1 ≤ k) (Φ : Fin k → ROF K (Fin n)) (hΦ : ∀ m, (Φ m).IsZeroJustified)
    (hne : (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0) :
    ∃ S : Finset (Fin n), S.card ≤ 3 * k - 3 ∧
      restrictZeroOutsidePoly S (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0 := by
  classical
  let f : MvPolynomial (Fin n) K := ∑ m : Fin k, (Φ m).toMvPoly
  have hml : IsMultilinear f := isMultilinear_sum Finset.univ _ fun m _ => isMultilinear_evalROF (Φ m)
  have hsupp_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  -- Pick a minimum-support-size monomial `μ₀ ∈ f.support`.
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
    Finset.exists_min_image f.support (fun μ => μ.support.card) hsupp_ne
  let S : Finset (Fin n) := μ₀.support
  have hrestrict_eq : restrictZeroOutsidePoly S f = MvPolynomial.monomial μ₀ (f.coeff μ₀) := by
    ext μ
    rw [coeff_restrictZeroOutsidePoly, MvPolynomial.coeff_monomial]
    by_cases hμeq : μ = μ₀
    · subst hμeq
      simp [S]
    · simp only [Ne.symm hμeq, ↓reduceIte]
      by_cases hsub : μ.support ⊆ S
      · simp only [hsub, ↓reduceIte]
        by_contra hcoeff
        have hμ_mem : μ ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff
        have hcard_le : S.card ≤ μ.support.card := hμ₀_min μ hμ_mem
        have hsupp_eq : μ.support = S := Finset.eq_of_subset_of_card_le hsub hcard_le
        apply hμeq
        ext i
        by_cases hi : i ∈ S
        · have h1 : μ i = 1 := Nat.le_antisymm (hml μ hμ_mem i)
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp_eq ▸ hi)))
          have h2 : μ₀ i = 1 := Nat.le_antisymm (hml μ₀ hμ₀_mem i)
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          rw [h1, h2]
        · have h1 : μ i = 0 := by
            by_contra hnz
            exact hi (hsupp_eq ▸ Finsupp.mem_support_iff.mpr hnz)
          have h2 : μ₀ i = 0 := by
            by_contra hnz
            exact hi (Finsupp.mem_support_iff.mpr hnz)
          rw [h1, h2]
      · simp [hsub]
  have hrestrict_ne : restrictZeroOutsidePoly S f ≠ 0 := by
    rw [hrestrict_eq]
    intro h0
    have hc := congrArg (fun Q => Q.coeff μ₀) h0
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    exact (MvPolynomial.mem_support_iff.mp hμ₀_mem) hc
  -- Prove `S.card ≤ 3 * k - 3` by contradiction against `sv15_monomial_not_sum_of_k_zeroJustified_rofs`.
  refine ⟨S, ?_, hrestrict_ne⟩
  by_contra hgt
  have hd_bound : 3 * k ≤ S.card + 2 := by omega
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin S.card ↪ Fin n := ⟨fun t => (eS t).val, fun a b hab =>
    eS.injective (Subtype.ext hab)⟩
  let proj : Fin n → MvPolynomial (Fin S.card) K := fun i =>
    if h : i ∈ S then MvPolynomial.X (eS.symm ⟨i, h⟩) else 0
  let φ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin S.card) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C proj
  have hφ_mono : φ (MvPolynomial.monomial μ₀ (f.coeff μ₀)) =
      MvPolynomial.C (f.coeff μ₀) * fullMonomial K S.card := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp only [φ, MvPolynomial.eval₂Hom_C]
    congr 1
    unfold fullMonomial
    symm
    refine Finset.prod_bij (fun (t : Fin S.card) _ => (eS t).val)
      (fun t _ => (eS t).property)
      (fun a _ b _ hab => eS.injective (Subtype.ext hab))
      (fun i hi => ⟨eS.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
      (fun t _ => ?_)
    have hμ1 : μ₀ (eS t).val = 1 := Nat.le_antisymm (hml μ₀ hμ₀_mem _)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (eS t).property))
    rw [hμ1, pow_one, MvPolynomial.eval₂Hom_X']
    simp [proj, (eS t).property]
  -- Reindex each restricted `Φ m` onto `Fin S.card` (avoiding variables outside `S`!).
  have hΨ_ex : ∀ m : Fin k, ∃ Ψ : ROF K (Fin S.card),
      Ψ.IsZeroJustified ∧ φ (restrictZeroOutsidePoly S (Φ m).toMvPoly) = Ψ.toMvPoly := by
    intro m
    let ΦS := (Φ m).restrictZeroOutside S
    have hΦS_j : ΦS.IsZeroJustified := ROF.isZeroJustified_restrictZeroOutside S (hΦ m)
    have hΦS_sub : ΦS.vars ⊆ S := by
      intro i hi
      have hm := (ROFExpr.mem_vars_subst (fun j => if j ∈ S then none else some (0 : K)) i
        (Φ m).expr).mp hi
      by_contra hiS
      simp [hiS] at hm
    by_cases hS0 : S.card = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hvars0 : (φ (restrictZeroOutsidePoly S (Φ m).toMvPoly)).vars = ∅ := by
        ext t; exact Fin.elim0 (hS0 ▸ t)
      let c₀ := MvPolynomial.eval 0 (φ (restrictZeroOutsidePoly S (Φ m).toMvPoly))
      refine ⟨ROF.const c₀, trivial, ?_⟩
      exact eq_C_eval_of_vars_empty hvars0 0
    · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
      let g : Fin n → Fin S.card := fun i =>
        if h : i ∈ S then eS.symm ⟨i, h⟩ else ⟨0, hSpos⟩
      have hro_g : ∀ {e : ROFExpr K (Fin n)}, e.IsReadOnce → e.vars ⊆ S →
          (e.reindex g).IsReadOnce := by
        intro e
        induction e with
        | const _ => intro _ _; trivial
        | affine _ _ _ => intro _ _; trivial
        | add l r ihl ihr =>
            rintro ⟨hd, hl, hr⟩ hsub
            have hlS : l.vars ⊆ S := Finset.subset_union_left.trans hsub
            have hrS : r.vars ⊆ S := Finset.subset_union_right.trans hsub
            refine ⟨?_, ihl hl hlS, ihr hr hrS⟩
            rw [ROFExpr.vars_reindex, ROFExpr.vars_reindex, Finset.disjoint_left]
            intro t htl htr
            rcases Finset.mem_image.mp htl with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp htr with ⟨j, hj, hgj⟩
            have hiS := hlS hi
            have hjS := hrS hj
            simp only [g, hiS, hjS, ↓reduceDIte] at hgj
            have hij : i = j := congrArg Subtype.val (eS.symm.injective hgj.symm)
            subst hij
            exact Finset.disjoint_left.mp hd hi hj
        | mul l r ihl ihr =>
            rintro ⟨hd, hl, hr⟩ hsub
            have hlS : l.vars ⊆ S := Finset.subset_union_left.trans hsub
            have hrS : r.vars ⊆ S := Finset.subset_union_right.trans hsub
            refine ⟨?_, ihl hl hlS, ihr hr hrS⟩
            rw [ROFExpr.vars_reindex, ROFExpr.vars_reindex, Finset.disjoint_left]
            intro t htl htr
            rcases Finset.mem_image.mp htl with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp htr with ⟨j, hj, hgj⟩
            have hiS := hlS hi
            have hjS := hrS hj
            simp only [g, hiS, hjS, ↓reduceDIte] at hgj
            have hij : i = j := congrArg Subtype.val (eS.symm.injective hgj.symm)
            subst hij
            exact Finset.disjoint_left.mp hd hi hj
      have hj_g : ∀ {e : ROFExpr K (Fin n)}, e.IsZeroJustified → (e.reindex g).IsZeroJustified := by
        intro e
        induction e with
        | const _ => intro _; trivial
        | affine a i b =>
            intro hj hne
            apply hj; intro h0; apply hne
            change (ROFExpr.reindex g (ROFExpr.affine a i b)).toMvPoly = 0
            rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
        | add l r ihl ihr =>
            rintro ⟨hroot, hl, hr⟩
            refine ⟨?_, ihl hl, ihr hr⟩
            intro hne
            have hev : (ROFExpr.add (l.reindex g) (r.reindex g)).eval 0 =
                (ROFExpr.add l r).eval 0 := by
              change (ROFExpr.reindex g (ROFExpr.add l r)).eval 0 = _
              rw [ROFExpr.eval_reindex]; rfl
            rw [hev]
            refine hroot fun h0 => hne ?_
            change (ROFExpr.reindex g (ROFExpr.add l r)).toMvPoly = 0
            rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
        | mul l r ihl ihr =>
            rintro ⟨hroot, hl, hr⟩
            refine ⟨?_, ihl hl, ihr hr⟩
            intro hne
            have hev : (ROFExpr.mul (l.reindex g) (r.reindex g)).eval 0 =
                (ROFExpr.mul l r).eval 0 := by
              change (ROFExpr.reindex g (ROFExpr.mul l r)).eval 0 = _
              rw [ROFExpr.eval_reindex]; rfl
            rw [hev]
            refine hroot fun h0 => hne ?_
            change (ROFExpr.reindex g (ROFExpr.mul l r)).toMvPoly = 0
            rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
      refine ⟨⟨ΦS.expr.reindex g, hro_g ΦS.readOnce hΦS_sub⟩, hj_g hΦS_j, ?_⟩
      change φ (restrictZeroOutsidePoly S (Φ m).toMvPoly) = (ΦS.expr.reindex g).toMvPoly
      have hΦS_eq : restrictZeroOutsidePoly S (Φ m).toMvPoly = ΦS.toMvPoly :=
        (ROF.toMvPoly_subst _ (Φ m)).symm
      rw [hΦS_eq, ROFExpr.toMvPoly_reindex]
      have hvars_sub : ΦS.toMvPoly.vars ⊆ S :=
        (ROFExpr.vars_toMvPoly_subset ΦS.expr).trans hΦS_sub
      have hQeq : ΦS.toMvPoly = ∑ μ ∈ ΦS.toMvPoly.support,
          MvPolynomial.monomial μ (ΦS.toMvPoly.coeff μ) := MvPolynomial.as_sum _
      change φ ΦS.toMvPoly = MvPolynomial.rename g ΦS.toMvPoly
      conv_lhs => rw [hQeq, map_sum]
      conv_rhs => rw [hQeq, map_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
      simp only [φ, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiS : i ∈ S := hvars_sub ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨μ, hμ, hi⟩)
      simp [map_pow, proj, g, hiS]
  choose Ψ hΨ_j hΨ_eq using hΨ_ex
  have heq : MvPolynomial.C (f.coeff μ₀) * fullMonomial K S.card = ∑ m : Fin k, (Ψ m).toMvPoly := by
    rw [← hφ_mono, ← hrestrict_eq]
    simp only [f, map_sum]
    exact Finset.sum_congr rfl fun m _ => hΨ_eq m
  exact sv15_monomial_not_sum_of_k_zeroJustified_rofs hk hd_bound
    (MvPolynomial.mem_support_iff.mp hμ₀_mem) Ψ hΨ_j heq

end HardnessOfRepresentation

/-! ## Section 4: `SV_{r + 1}` Weight-`r` Transfer & Non-Vanishing for Sums of `k` ROFs -/

section SVTransferAndSumOfKROFs

/-- **Universal Justification Weight-`r` Transfer (`sv15_evalSV_zero_implies_shifted_weight_zero`):**
If a polynomial `f : MvPolynomial (Fin n) F` vanishes on the `(r + 1)`-level Shpilka–Volkovich
generator (`evalSV (r + 1) α f = 0`), then over `K = SVJustifyField F` shifted by the universal
justifying point `a = svUniversalJustifyPoint α`, EVERY restriction of `f` to a subset `S` of size
`S.card ≤ r` vanishes identically.

Proof: construct the explicit ring homomorphism
`φ : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F →+* MvPolynomial (Fin n) K`
mapping coordinate `0` of the generator to the universal justification indeterminates `(y₀, z₀)` of
`SVJustifyField F` and coordinates `1, …, |S|` to the Lagrange nodes `(α s_l, X s_l)` for `s_l ∈ S`.
Then `φ (svGenPoly (r + 1) α i) = C (a i) + (if i ∈ S then X i else 0)`, hence
`φ (evalSV (r + 1) α f) = restrictZeroOutsidePoly S (shiftPoly a (MvPolynomial.map svBaseToJustify f))`. -/
theorem sv15_evalSV_zero_implies_shifted_weight_zero {F : Type*} [Field F] {n r : Nat}
    (α : Fin n ↪ F) (f : MvPolynomial (Fin n) F)
    (hzero : evalSV (r + 1) α f = 0)
    (S : Finset (Fin n)) (hS : S.card ≤ r) :
    restrictZeroOutsidePoly S
      (shiftPoly (svUniversalJustifyPoint α) (MvPolynomial.map svBaseToJustify f)) = 0 := by
  let R₁ := MvPolynomial (Fin 1 ⊕ Fin 1) F
  let K := SVJustifyField F
  let a : Fin n → K := svUniversalJustifyPoint α
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin (r + 1) ⊕ Fin (r + 1) → MvPolynomial (Fin n) K := fun u =>
    match u with
    | Sum.inl l =>
        Fin.cases (MvPolynomial.C (algebraMap R₁ K (MvPolynomial.X (Sum.inl 0))))
          (fun l' =>
            if h : l'.val < S.card then
              MvPolynomial.C (svBaseToJustify (α (e ⟨l'.val, h⟩).val))
            else 0) l
    | Sum.inr l =>
        Fin.cases (MvPolynomial.C (algebraMap R₁ K (MvPolynomial.X (Sum.inr 0))))
          (fun l' =>
            if h : l'.val < S.card then
              MvPolynomial.X (e ⟨l'.val, h⟩).val
            else 0) l
  let φ : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp svBaseToJustify) emb
  -- Key identity on each generator coordinate `i : Fin n`:
  -- `φ (svGenPoly (r + 1) α i) = C (a i) + (if i ∈ S then X i else 0)`.
  have hgen : ∀ i : Fin n,
      φ (svGenPoly (r + 1) α i) =
        MvPolynomial.C (a i) + if i ∈ S then MvPolynomial.X i else 0 := by
    intro i
    unfold svGenPoly
    rw [map_sum, Fin.sum_univ_succ]
    -- Layer `0`: maps to `C (a i)`.
    have hlayer0 :
        φ (Polynomial.aeval (MvPolynomial.X (Sum.inl (0 : Fin (r + 1)))) (svLagrange α i) *
          MvPolynomial.X (Sum.inr (0 : Fin (r + 1)))) = MvPolynomial.C (a i) := by
      have haeval :
          ∀ p : Polynomial F,
            φ (Polynomial.aeval (MvPolynomial.X (Sum.inl (0 : Fin (r + 1)))) p) =
              MvPolynomial.C (algebraMap R₁ K
                (Polynomial.aeval (MvPolynomial.X (Sum.inl (0 : Fin 1))) p)) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | monomial d c =>
            simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
              φ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', emb,
              Fin.cases_zero, svBaseToJustify]
            rfl
      rw [map_mul, haeval]
      have hX0 : φ (MvPolynomial.X (Sum.inr (0 : Fin (r + 1)))) =
          MvPolynomial.C (algebraMap R₁ K (MvPolynomial.X (Sum.inr (0 : Fin 1)))) := by
        simp [φ, emb]
      rw [hX0, ← map_mul, ← map_mul]
      congr 1
      dsimp only [a, svUniversalJustifyPoint]
      congr 1
      simp [svGenPoly]
    -- Layers `l'.succ`: each maps to `if l' < |S| ∧ e l' = i then X i else 0`.
    have hsucc :
        ∀ l' : Fin r,
          φ (Polynomial.aeval (MvPolynomial.X (Sum.inl l'.succ)) (svLagrange α i) *
            MvPolynomial.X (Sum.inr l'.succ)) =
            if h : l'.val < S.card then
              if (e ⟨l'.val, h⟩).val = i then MvPolynomial.X i else 0
            else 0 := by
      intro l'
      rw [map_mul]
      by_cases hlt : l'.val < S.card
      · simp only [hlt, ↓reduceDIte]
        have haeval :
            ∀ p : Polynomial F,
              φ (Polynomial.aeval (MvPolynomial.X (Sum.inl l'.succ)) p) =
                MvPolynomial.C (svBaseToJustify (p.eval (α (e ⟨l'.val, hlt⟩).val))) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q ihp ihq => simp [map_add, ihp, ihq]
          | monomial d c =>
              simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
                Polynomial.eval_monomial, φ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
                MvPolynomial.eval₂Hom_X', emb, Fin.cases_succ, hlt, ↓reduceDIte]
        rw [haeval]
        have hXr : φ (MvPolynomial.X (Sum.inr l'.succ)) = MvPolynomial.X (e ⟨l'.val, hlt⟩).val := by
          simp [φ, emb, hlt]
        rw [hXr]
        by_cases heq : (e ⟨l'.val, hlt⟩).val = i
        · simp only [heq, ↓reduceIte, svLagrange_eval_self, map_one, one_mul]
        · simp only [heq, ↓reduceIte, svLagrange_eval_ne α heq, map_zero, zero_mul]
      · have hXr : φ (MvPolynomial.X (Sum.inr l'.succ)) = 0 := by
          simp [φ, emb, hlt]
        simp [hlt, hXr]
    rw [hlayer0]
    congr 1
    rw [Finset.sum_congr rfl fun l' _ => hsucc l']
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      let idxS : Fin S.card := e.symm ⟨i, hiS⟩
      let l₀ : Fin r := ⟨idxS.val, lt_of_lt_of_le idxS.isLt hS⟩
      rw [Finset.sum_eq_single l₀]
      · have hlt : l₀.val < S.card := idxS.isLt
        have heq : (e ⟨l₀.val, hlt⟩).val = i := by
          have : (⟨l₀.val, hlt⟩ : Fin S.card) = idxS := Fin.ext rfl
          rw [this]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)
        simp [hlt, heq]
      · intro l' _ hne
        by_cases hlt : l'.val < S.card
        · simp only [hlt, ↓reduceDIte]
          have hne_val : (e ⟨l'.val, hlt⟩).val ≠ i := by
            intro heq
            apply hne
            have hsub : e ⟨l'.val, hlt⟩ = ⟨i, hiS⟩ := Subtype.ext heq
            have hidx : (⟨l'.val, hlt⟩ : Fin S.card) = idxS :=
              e.injective (hsub.trans (e.apply_symm_apply ⟨i, hiS⟩).symm)
            exact Fin.ext (show l'.val = idxS.val from congrArg Fin.val hidx)
          simp [hne_val]
        · simp [hlt]
      · intro hnot; exact absurd (Finset.mem_univ l₀) hnot
    · simp only [hiS, ↓reduceIte]
      refine Finset.sum_eq_zero fun l' _ => ?_
      by_cases hlt : l'.val < S.card
      · simp only [hlt, ↓reduceDIte]
        have hne_val : (e ⟨l'.val, hlt⟩).val ≠ i := fun heq => hiS (heq ▸ (e ⟨l'.val, hlt⟩).property)
        simp [hne_val]
      · simp [hlt]
  -- Transfer the coordinate identity to arbitrary `g : MvPolynomial (Fin n) F`.
  have hcomp :
      ∀ g : MvPolynomial (Fin n) F,
        restrictZeroOutsidePoly S
          (shiftPoly a (MvPolynomial.map svBaseToJustify g)) =
          φ (evalSV (r + 1) α g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
        simp [restrictZeroOutsidePoly, partialSubstHom, shiftPoly, evalSV, φ]
    | add p q ihp ihq =>
        simp [map_add, ihp, ihq]
    | mul_X p i ih =>
        rw [map_mul, map_mul, map_mul, ih, map_mul, map_mul]
        congr 1
        simp only [MvPolynomial.map_X, shiftPoly, MvPolynomial.eval₂Hom_X', map_add,
          restrictZeroOutsidePoly, partialSubstHom, MvPolynomial.eval₂Hom_C, evalSV, hgen i]
        by_cases hiS : i ∈ S <;> simp [hiS, add_comm]
  rw [hcomp f, hzero, map_zero]

/-- **Shpilka–Volkovich Non-Vanishing Theorem for Sums of `k` ROFs (`sv15_sum_of_k_rofs_SV_nonzero`):**
Over ANY field `F` and any `n` distinct evaluation points `α : Fin n ↪ F`, for every `k ≥ 1` and
every tuple `Φ : Fin k → ROF F (Fin n)` of read-once formulas whose sum is a nonzero polynomial,
the `(3 * k - 2)`-level Shpilka–Volkovich generator does NOT annihilate `∑ m, (Φ m).toMvPoly`:
`evalSV (3 * k - 2) α (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0`. -/
theorem sv15_sum_of_k_rofs_SV_nonzero {F : Type*} [Field F] {n k : Nat}
    (hk : 1 ≤ k) (α : Fin n ↪ F) (Φ : Fin k → ROF F (Fin n))
    (hne : (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0) :
    evalSV (3 * k - 2) α (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0 := by
  intro hzero
  have hr_eq : 3 * k - 2 = (3 * k - 3) + 1 := by omega
  rw [hr_eq] at hzero
  let K := SVJustifyField F
  let a : Fin n → K := svUniversalJustifyPoint α
  let Ψ : Fin k → ROF K (Fin n) := fun m => (Φ m).map svBaseToJustify |>.shift a
  have hΨ_j : ∀ m : Fin k, (Ψ m).IsZeroJustified := fun m =>
    sv15_universal_justifying_point α (Φ m)
  have hsum_eq :
      (∑ m : Fin k, (Ψ m).toMvPoly) =
        shiftPoly a (MvPolynomial.map svBaseToJustify (∑ m : Fin k, (Φ m).toMvPoly)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [Ψ]
    rw [ROF.toMvPoly_shift, ROF.toMvPoly_map]
  have hΨ_ne : (∑ m : Fin k, (Ψ m).toMvPoly) ≠ 0 := by
    rw [hsum_eq]
    intro h0
    have hshift_back : ∀ Q : MvPolynomial (Fin n) K, shiftPoly (-a) (shiftPoly a Q) = Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [shiftPoly]
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p i ih =>
          rw [map_mul, map_mul, ih]
          congr 1
          simp [shiftPoly, add_assoc]
    have hmap0 : MvPolynomial.map svBaseToJustify (∑ m : Fin k, (Φ m).toMvPoly) = 0 := by
      have h1 := hshift_back (MvPolynomial.map svBaseToJustify (∑ m : Fin k, (Φ m).toMvPoly))
      rw [h0, map_zero] at h1
      exact h1.symm
    apply hne
    ext μ
    have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) K => Q.coeff μ) hmap0
    simp only [MvPolynomial.coeff_map] at hcoeff
    have h0' : (0 : MvPolynomial (Fin n) K).coeff μ = 0 := by simp
    rw [h0'] at hcoeff
    have hinj : Function.Injective (svBaseToJustify (F := F)) :=
      RingHom.injective (svBaseToJustify (F := F))
    exact hinj (by simpa using hcoeff)
  obtain ⟨S, hS_card, hS_ne⟩ :=
    sv15_zeroJustified_sum_of_k_rofs_weight_bound hk Ψ hΨ_j hΨ_ne
  rw [hsum_eq] at hS_ne
  exact hS_ne (sv15_evalSV_zero_implies_shifted_weight_zero α _ hzero S hS_card)

/-- **Shpilka–Volkovich `SV_{3k}` Non-Vanishing Corollary (`sv15_sum_of_k_rofs_SV3k_nonzero`):**
Monotonicity corollary giving non-vanishing on `SV_{3 * k}` (as stated in Shpilka–Volkovich 2015,
Theorem 1.2) directly from `SV_{3 * k - 2}`. -/
theorem sv15_sum_of_k_rofs_SV3k_nonzero {F : Type*} [Field F] {n k : Nat}
    (hk : 1 ≤ k) (α : Fin n ↪ F) (Φ : Fin k → ROF F (Fin n))
    (hne : (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0) :
    evalSV (3 * k) α (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0 := fun hzero =>
  sv15_sum_of_k_rofs_SV_nonzero hk α Φ hne
    (evalSV_eq_zero_of_le (by omega : 3 * k - 2 ≤ 3 * k) α hzero)

end SVTransferAndSumOfKROFs

end PNP.SV15GeneratorAndJustificationCore
