/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Smol93HilbertDimensionCore

/-!
# Hilbert Functions, Regularity, Inclusion Matrices, & Versatility over `𝔽_2` (Remscrim 2016)

This module formalizes the commutative and linear-algebraic foundation of Zachary Remscrim,
*The Hilbert Function, Algebraic Extractors, and Recursive Fourier Sampling* (*FOCS* 2016,
`doi:10.1109/focs.2016.29`; *ECCC* `TR16-020`), Sections 2, 3, and 6 (`Theorem 4`), working over
`𝔽_2` (`ZMod 2`) atop `PNP.Smol93HilbertDimensionCore`:

1. **Multilinear `𝔽_2` Algebra & Möbius Coefficient Inversion (`Section 1`):**
   - Explicit `𝔽_2`-Möbius multilinear expansion `mlCoeff f T = ∑_{S ⊆ T} f(1_S)`, multilinear
     support `mlSupport`, multilinear degree `mldeg`, equivalence `f ∈ PolyLe (ZMod 2) n d ↔ mldeg f ≤ d`,
     and bidirectional bridge (`mvEvalBool`, `toMvPoly`) to `MvPolynomial (Fin n) (ZMod 2)`.
2. **Graded Term Order, Vanishing Ideals, Standard Monomials & `Lemma 1` (`Section 2`):**
   - Graded binary colex term encoding `termCode`, leading monomial `lm`, vanishing ideal
     `vanishingIdeal V`, `LM V`, `SM V`, affine Hilbert function `hilbertAffine V d`, Castelnuovo–
     Mumford regularity `reg V`, minimum-degree invariant `aMinDeg`, and `Lemma 1(a)–(e)`.
   - Also proves `lm_comp_xor` (`lm(x ↦ q(x ⊕ c)) = lm(q)`).
3. **`0`-BB `𝔽_2`-Möbius Duality (`Lemma 2`), Inclusion Rank (`Lemma 3`), & `Theorem 4` (`Section 3`):**
   - Proves `Lemma 2` (`aMinDeg Vᶜ + reg V = n` for all nonempty `V ⊆ Cube n`) self-contained via
     the `𝔽_2` inner product `f2Inner` and Möbius orthogonality.
   - Defines `inclusionMatrix V d`, proves `Lemma 3` (`hilbertAffine V d = Matrix.rank (inclusionMatrix V d)`),
     and proves repaired `Theorem 4` (`r : ℕ`, explicitly covering singletons `|C| = 1` where
     `reg(C) = 0`, together with an explicit singleton counterexample to `r ≥ 1`).
4. **Transport, Product Regularity, Critical Sets & `δ`-Versatility (`Section 4`):**
   - Proves odd-sum regularity upper bound `reg_le_of_exists_odd_sum_monomial`, `Equiv` transport
     lemmas, Cartesian product regularity `reg (V₁ ×ˢ V₂) ≤ reg V₁ + reg V₂`, `IsVersatile`,
     `Lemma 4`, `IsDeltaVersatile`, `Lemma 6`, `IsCritical`, `Lemma 7`, and `Lemma 8`.
-/

set_option autoImplicit false

namespace PNP.Remscrim16HilbertRegCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore

/-! ## Section 1: Multilinear `𝔽_2` Algebra & Möbius Inversion -/

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every element of `ZMod 2` adds with itself to `0`. -/
@[simp] theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Subtraction equals addition in `ZMod 2`. -/
theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Powers of `2` in `ZMod 2` evaluate to `1` iff the exponent is `0`. -/
theorem zmod2_two_pow_eq_ite (k : ℕ) : ((2 ^ k : ℕ) : ZMod 2) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have hmul : (2 ^ (k + 1) : ℕ) = 2 * 2 ^ k := by ring
    rw [hmul, Nat.cast_mul, h2, zero_mul]
    simp

/-- Evaluating `boolToField (ZMod 2) b` at a positive natural power leaves it unchanged. -/
theorem boolToField_pow_pos (b : Bool) {k : ℕ} (hk : 1 ≤ k) :
    boolToField (ZMod 2) b ^ k = boolToField (ZMod 2) b := by
  cases b with
  | false =>
    rw [boolToField_false, zero_pow (Nat.ne_of_gt hk)]
  | true =>
    rw [boolToField_true, one_pow]

/-- Subset-indicator set `supportBool x = {i | x i = true}` of a Boolean vector `x : Cube n`. -/
def supportBool {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- `indicatorVec (supportBool x) = x` for every `x : Cube n`. -/
@[simp] theorem indicatorVec_supportBool {n : ℕ} (x : Cube n) :
    indicatorVec (supportBool x) = x := by
  funext i
  simp [indicatorVec, supportBool]

/-- `supportBool (indicatorVec T) = T` for every `T : Finset (Fin n)`. -/
@[simp] theorem supportBool_indicatorVec {n : ℕ} (T : Finset (Fin n)) :
    supportBool (indicatorVec T) = T := by
  ext i
  simp [supportBool, indicatorVec]

/-- Explicit `𝔽_2`-Möbius multilinear coefficient of monomial `x_T` in `f : FuncSpace (ZMod 2) n`:
`mlCoeff f T = ∑_{S ⊆ T} f(1_S) (mod 2)`. -/
def mlCoeff {n : ℕ} (f : FuncSpace (ZMod 2) n) (T : Finset (Fin n)) : ZMod 2 :=
  ∑ S ∈ T.powerset, f (indicatorVec S)

/-- `mlCoeff` is additive in `f`. -/
theorem mlCoeff_add {n : ℕ} (f g : FuncSpace (ZMod 2) n) (T : Finset (Fin n)) :
    mlCoeff (f + g) T = mlCoeff f T + mlCoeff g T := by
  simp [mlCoeff, Finset.sum_add_distrib]

/-- `mlCoeff` commutes with scalar multiplication over `ZMod 2`. -/
theorem mlCoeff_smul {n : ℕ} (c : ZMod 2) (f : FuncSpace (ZMod 2) n) (T : Finset (Fin n)) :
    mlCoeff (c • f) T = c * mlCoeff f T := by
  simp [mlCoeff, Finset.mul_sum]

/-- `mlCoeff` vanishes on `0`. -/
@[simp] theorem mlCoeff_zero {n : ℕ} (T : Finset (Fin n)) :
    mlCoeff (0 : FuncSpace (ZMod 2) n) T = 0 := by
  simp [mlCoeff]

-- Number of subsets S with U ⊆ S ⊆ T equals 2^(T \ U).card when U ⊆ T.
private theorem card_powerset_filter_superset {n : ℕ} {U T : Finset (Fin n)} (hUT : U ⊆ T) :
    (T.powerset.filter (fun S => U ⊆ S)).card = 2 ^ (T \ U).card := by
  rw [← Finset.card_powerset (T \ U)]
  apply Finset.card_bij (fun S _ => S \ U)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl U)
  · intro S₁ hS₁ S₂ hS₂ hEq
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
    have h1 : S₁ = (S₁ \ U) ∪ U := (Finset.sdiff_union_of_subset hS₁.2).symm
    have h2 : S₂ = (S₂ \ U) ∪ U := (Finset.sdiff_union_of_subset hS₂.2).symm
    rw [h1, h2, hEq]
  · intro R hR
    simp only [Finset.mem_powerset] at hR
    refine ⟨R ∪ U, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hUT, Finset.subset_union_right⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxR | hxU, hnxU⟩
        · exact hxR
        · exact absurd hxU hnxU
      · intro hxR
        have hxTU := hR hxR
        rw [Finset.mem_sdiff] at hxTU
        exact ⟨Or.inl hxR, hxTU.2⟩

/-- Evaluation of `mlCoeff` on a multilinear monomial `monomialFun (ZMod 2) U` yields `1` iff
`U = T`. -/
theorem mlCoeff_monomialFun {n : ℕ} (U T : Finset (Fin n)) :
    mlCoeff (monomialFun (ZMod 2) U) T = if U = T then 1 else 0 := by
  unfold mlCoeff
  have hterm : ∀ S : Finset (Fin n),
      monomialFun (ZMod 2) U (indicatorVec S) = if U ⊆ S then (1 : ZMod 2) else 0 := by
    intro S
    exact monomialFun_indicatorVec (ZMod 2) U S
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hUT : U ⊆ T
  · rw [card_powerset_filter_superset hUT, zmod2_two_pow_eq_ite]
    have hiff : (T \ U).card = 0 ↔ U = T := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hTU => Finset.Subset.antisymm hUT hTU, fun h => h ▸ Finset.Subset.refl T⟩
    simp [hiff]
  · have hemp : T.powerset.filter (fun S => U ⊆ S) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
      intro hST hUS
      exact hUT (hUS.trans hST)
    have hne : U ≠ T := fun h => hUT (h ▸ Finset.Subset.refl T)
    simp [hemp, hne]

/-- **Explicit `𝔽_2`-Möbius Multilinear Expansion:** Every function `f : FuncSpace (ZMod 2) n` equals
`∑ T, mlCoeff f T • monomialFun (ZMod 2) T`. -/
theorem sum_mlCoeff_smul_monomialFun {n : ℕ} (f : FuncSpace (ZMod 2) n) :
    (∑ T : Finset (Fin n), mlCoeff f T • monomialFun (ZMod 2) T) = f := by
  funext x
  rw [← indicatorVec_supportBool x]
  set A := supportBool x
  rw [Finset.sum_apply]
  have h1 : ∀ T : Finset (Fin n),
      (mlCoeff f T • monomialFun (ZMod 2) T) (indicatorVec A) =
        if T ⊆ A then mlCoeff f T else 0 := by
    intro T
    rw [Pi.smul_apply, smul_eq_mul, monomialFun_indicatorVec]
    split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ A)) = A.powerset := by
    ext T; simp
  rw [hfilt]
  simp_rw [mlCoeff]
  have hpair : (∑ T ∈ A.powerset, ∑ S ∈ T.powerset, f (indicatorVec S)) =
      ∑ S ∈ A.powerset, ∑ T ∈ A.powerset.filter (fun T => S ⊆ T), f (indicatorVec S) := by
    have h1 : ∀ T ∈ A.powerset,
        (∑ S ∈ T.powerset, f (indicatorVec S)) =
          ∑ S ∈ A.powerset, if S ⊆ T then f (indicatorVec S) else 0 := by
      intro T hT
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hT), h⟩, fun h => h.2⟩
    calc (∑ T ∈ A.powerset, ∑ S ∈ T.powerset, f (indicatorVec S))
        = ∑ T ∈ A.powerset, ∑ S ∈ A.powerset, if S ⊆ T then f (indicatorVec S) else 0 :=
          Finset.sum_congr rfl h1
      _ = ∑ S ∈ A.powerset, ∑ T ∈ A.powerset, if S ⊆ T then f (indicatorVec S) else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ A.powerset, ∑ T ∈ A.powerset with S ⊆ T, f (indicatorVec S) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter]
  rw [hpair]
  have hinner : ∀ S ∈ A.powerset,
      (∑ _T ∈ A.powerset.filter (fun T => S ⊆ T), f (indicatorVec S)) =
        if S = A then f (indicatorVec A) else 0 := by
    intro S hS
    rw [Finset.sum_const, nsmul_eq_mul, card_powerset_filter_superset (Finset.mem_powerset.mp hS)]
    have hc : ((2 ^ (A \ S).card : ℕ) : ZMod 2) = if (A \ S).card = 0 then 1 else 0 :=
      zmod2_two_pow_eq_ite _
    have hSA : (A \ S).card = 0 ↔ S = A := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hAS => Finset.Subset.antisymm (Finset.mem_powerset.mp hS) hAS,
        fun h => h ▸ Finset.Subset.refl A⟩
    by_cases hEq : S = A
    · have h0 : (A \ S).card = 0 := hSA.mpr hEq
      have hc' : ((2 ^ (A \ S).card : ℕ) : ZMod 2) = 1 := by
        rw [hc]; simp only [h0, ↓reduceIte]
      rw [hc', hEq, one_mul]; simp
    · have hne0 : (A \ S).card ≠ 0 := fun hz => hEq (hSA.mp hz)
      have hc' : ((2 ^ (A \ S).card : ℕ) : ZMod 2) = 0 := by
        rw [hc]; simp only [hne0, ↓reduceIte]
      rw [hc', zero_mul]; simp only [hEq, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Uniqueness of multilinear expansion over `𝔽_2`: if `f = ∑ U, c U • x_U`, then `c T = mlCoeff f T`. -/
theorem mlCoeff_eq_of_eq_sum {n : ℕ} (c : Finset (Fin n) → ZMod 2) {f : FuncSpace (ZMod 2) n}
    (hf : f = ∑ U : Finset (Fin n), c U • monomialFun (ZMod 2) U) (T : Finset (Fin n)) :
    mlCoeff f T = c T := by
  subst hf
  have hlin : ∀ s : Finset (Finset (Fin n)),
      mlCoeff (∑ U ∈ s, c U • monomialFun (ZMod 2) U) T =
        ∑ U ∈ s, c U * mlCoeff (monomialFun (ZMod 2) U) T := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, mlCoeff_add, mlCoeff_smul, ih, Finset.sum_insert ha]
  rw [hlin Finset.univ]
  simp [mlCoeff_monomialFun]

/-- Multilinear support of `f : FuncSpace (ZMod 2) n`: subsets `T` with nonzero `mlCoeff f T`. -/
def mlSupport {n : ℕ} (f : FuncSpace (ZMod 2) n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun T => mlCoeff f T ≠ 0)

/-- `f` is nonzero iff its multilinear support is nonempty. -/
theorem mlSupport_nonempty_iff {n : ℕ} (f : FuncSpace (ZMod 2) n) :
    (mlSupport f).Nonempty ↔ f ≠ 0 := by
  constructor
  · rintro ⟨T, hT⟩ hf0
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact hT (by rw [hf0, mlCoeff_zero])
  · intro hf0
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf0
    rw [← sum_mlCoeff_smul_monomialFun f]
    apply Finset.sum_eq_zero
    intro T _
    have h0 : mlCoeff f T = 0 := by
      by_contra hne
      have hmem : T ∈ mlSupport f := by simp [mlSupport, hne]
      rw [hemp] at hmem
      exact Finset.notMem_empty T hmem
    simp [h0]

/-- Multilinear degree `mldeg f` of `f : FuncSpace (ZMod 2) n` (`0` for `f = 0`). -/
def mldeg {n : ℕ} (f : FuncSpace (ZMod 2) n) : ℕ :=
  (mlSupport f).sup Finset.card

/-- The multilinear degree of `0` is `0`. -/
@[simp] theorem mldeg_zero (n : ℕ) : mldeg (0 : FuncSpace (ZMod 2) n) = 0 := by
  have hemp : mlSupport (0 : FuncSpace (ZMod 2) n) = ∅ := by
    ext T; simp [mlSupport]
  simp [mldeg, hemp]

/-- The multilinear degree never exceeds the ambient dimension `n`. -/
theorem mldeg_le_dim {n : ℕ} (f : FuncSpace (ZMod 2) n) : mldeg f ≤ n := by
  apply Finset.sup_le
  intro T _
  simpa using Finset.card_le_univ T

/-- `f` has multilinear degree `≤ d` iff `f ∈ PolyLe (ZMod 2) n d`. -/
theorem mem_polyLe_iff_mldeg_le {n d : ℕ} (f : FuncSpace (ZMod 2) n) :
    f ∈ PolyLe (ZMod 2) n d ↔ mldeg f ≤ d := by
  constructor
  · intro hf
    rw [mldeg, Finset.sup_le_iff]
    intro T hT
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨U, hU⟩, rfl⟩
      rw [mlCoeff_monomialFun] at hT
      split_ifs at hT with hEq
      · exact hEq ▸ hU
      · exact absurd rfl hT
    | zero => exact absurd (mlCoeff_zero T) hT
    | add x y hx hy ihx ihy =>
      rw [mlCoeff_add] at hT
      by_cases hx0 : mlCoeff x T = 0
      · rw [hx0, zero_add] at hT
        exact ihy hT
      · exact ihx hx0
    | smul a x hx ihx =>
      rw [mlCoeff_smul] at hT
      have hx0 : mlCoeff x T ≠ 0 := fun h => hT (by rw [h, mul_zero])
      exact ihx hx0
  · intro hdeg
    rw [← sum_mlCoeff_smul_monomialFun f]
    apply Submodule.sum_mem
    intro T _
    by_cases h0 : mlCoeff f T = 0
    · simp [h0]
    · have hmem : T ∈ mlSupport f := by simp [mlSupport, h0]
      have hcard : T.card ≤ d := le_trans (Finset.le_sup hmem) hdeg
      exact Submodule.smul_mem _ _ (monomialFun_mem_polyLe (ZMod 2) hcard)

/-- Multilinear degree of a monomial `monomialFun (ZMod 2) T` equals `T.card`. -/
theorem mldeg_monomialFun {n : ℕ} (T : Finset (Fin n)) :
    mldeg (monomialFun (ZMod 2) T) = T.card := by
  apply le_antisymm
  · exact (mem_polyLe_iff_mldeg_le _).mp (monomialFun_mem_polyLe (ZMod 2) (le_refl T.card))
  · apply Finset.le_sup
    simp [mlSupport, mlCoeff_monomialFun]

/-- Multilinear degree is subadditive under addition. -/
theorem mldeg_add_le {n : ℕ} (f g : FuncSpace (ZMod 2) n) :
    mldeg (f + g) ≤ max (mldeg f) (mldeg g) := by
  rw [← mem_polyLe_iff_mldeg_le]
  exact Submodule.add_mem _
    ((mem_polyLe_iff_mldeg_le f).mpr (le_max_left _ _))
    ((mem_polyLe_iff_mldeg_le g).mpr (le_max_right _ _))

/-- Multilinear degree is subadditive under multiplication. -/
theorem mldeg_mul_le {n : ℕ} (f g : FuncSpace (ZMod 2) n) :
    mldeg (f * g) ≤ mldeg f + mldeg g := by
  rw [← mem_polyLe_iff_mldeg_le]
  exact polyLe_mul_mem (ZMod 2)
    ((mem_polyLe_iff_mldeg_le f).mpr (le_refl _))
    ((mem_polyLe_iff_mldeg_le g).mpr (le_refl _))

/-- Multilinear degree of a finite product is at most the sum of the degrees. -/
theorem mldeg_prod_le {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → FuncSpace (ZMod 2) n) :
    mldeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, mldeg (f i) := by
  rw [← mem_polyLe_iff_mldeg_le]
  exact polyLe_prod_mem (ZMod 2) s f (fun i => mldeg (f i))
    fun i _ => (mem_polyLe_iff_mldeg_le (f i)).mpr (le_refl _)

/-- Multilinear degree of the constant-`1` function is `0`. -/
@[simp] theorem mldeg_one (n : ℕ) : mldeg (1 : FuncSpace (ZMod 2) n) = 0 := by
  rw [← monomialFun_empty (ZMod 2) n, mldeg_monomialFun, Finset.card_empty]

/-- Evaluate a genuine multivariate polynomial `p : MvPolynomial (Fin n) (ZMod 2)` on `Cube n`. -/
noncomputable def mvEvalBool {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) : FuncSpace (ZMod 2) n :=
  fun x => MvPolynomial.eval (fun i => boolToField (ZMod 2) (x i)) p

/-- Evaluating a monomial `MvPolynomial.monomial s c` on `Cube n` reduces via `x_i^k = x_i` (`k ≥ 1`)
to `c • monomialFun (ZMod 2) s.support`. -/
theorem mvEvalBool_monomial {n : ℕ} (s : Fin n →₀ ℕ) (c : ZMod 2) :
    mvEvalBool (MvPolynomial.monomial s c) = c • monomialFun (ZMod 2) s.support := by
  funext x
  simp only [mvEvalBool, MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, monomialFun]
  rw [Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hpos : 1 ≤ s i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  exact boolToField_pow_pos (x i) hpos

/-- Any `p : MvPolynomial (Fin n) (ZMod 2)` evaluates on `Cube n` to a function in
`PolyLe (ZMod 2) n p.totalDegree` (`mldeg (mvEvalBool p) ≤ p.totalDegree`). -/
theorem mvEvalBool_mem_polyLe {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) :
    mvEvalBool p ∈ PolyLe (ZMod 2) n p.totalDegree := by
  have hp : mvEvalBool p =
      ∑ s ∈ p.support, p.coeff s • monomialFun (ZMod 2) s.support := by
    funext x
    have hrepr : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) :=
      MvPolynomial.as_sum p
    conv_lhs => rw [hrepr]
    simp only [mvEvalBool, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrFun (mvEvalBool_monomial s (p.coeff s)) x
  rw [hp]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.smul_mem
  apply monomialFun_mem_polyLe
  have hsupp : s.support.card ≤ s.sum (fun _ e => e) := by
    rw [Finsupp.sum]
    calc s.support.card = ∑ _i ∈ s.support, 1 := by simp
      _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i hi =>
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  exact le_trans hsupp (MvPolynomial.le_totalDegree hs)

/-- Canonical multilinear polynomial lift `toMvPoly f : MvPolynomial (Fin n) (ZMod 2)` of
`f : FuncSpace (ZMod 2) n`. -/
noncomputable def toMvPoly {n : ℕ} (f : FuncSpace (ZMod 2) n) : MvPolynomial (Fin n) (ZMod 2) :=
  ∑ T ∈ mlSupport f, MvPolynomial.C (mlCoeff f T) * ∏ i ∈ T, MvPolynomial.X i

/-- `toMvPoly f` evaluates pointwise to `f` on `Cube n`. -/
theorem mvEvalBool_toMvPoly {n : ℕ} (f : FuncSpace (ZMod 2) n) :
    mvEvalBool (toMvPoly f) = f := by
  funext x
  simp only [mvEvalBool, toMvPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X]
  conv_rhs => rw [← sum_mlCoeff_smul_monomialFun f]
  rw [Finset.sum_apply]
  have hsupp : (∑ T ∈ mlSupport f, mlCoeff f T * ∏ i ∈ T, boolToField (ZMod 2) (x i)) =
      ∑ T : Finset (Fin n), (mlCoeff f T • monomialFun (ZMod 2) T) x := by
    simp only [Pi.smul_apply, smul_eq_mul, monomialFun]
    rw [← Finset.sum_subset (Finset.subset_univ (mlSupport f))]
    intro T _ hT
    have hc0 : mlCoeff f T = 0 := by
      by_contra hne
      exact hT (by simp [mlSupport, hne])
    simp [hc0]
  exact hsupp

/-- `toMvPoly f` has `totalDegree ≤ mldeg f`. -/
theorem totalDegree_toMvPoly_le {n : ℕ} (f : FuncSpace (ZMod 2) n) :
    (toMvPoly f).totalDegree ≤ mldeg f := by
  unfold toMvPoly
  calc (∑ T ∈ mlSupport f, MvPolynomial.C (mlCoeff f T) * ∏ i ∈ T, MvPolynomial.X i).totalDegree
      ≤ (mlSupport f).sup (fun T =>
          (MvPolynomial.C (mlCoeff f T) * ∏ i ∈ T, MvPolynomial.X i).totalDegree) :=
        MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ (mlSupport f).sup Finset.card := by
        apply Finset.sup_mono_fun
        intro T _
        calc (MvPolynomial.C (mlCoeff f T) * ∏ i ∈ T, MvPolynomial.X i).totalDegree
            ≤ (MvPolynomial.C (mlCoeff f T)).totalDegree +
                (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + ∑ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree := by
              rw [MvPolynomial.totalDegree_C]
              exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd T
                (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)))) 0
          _ = T.card := by
              rw [Nat.zero_add]
              calc ∑ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree
                  = ∑ _i ∈ T, 1 := Finset.sum_congr rfl fun i _ => MvPolynomial.totalDegree_X i
                _ = T.card := by simp

/-! ## Section 2: Graded Term Order, Vanishing Ideals, Standard Monomials & Lemma 1 -/

/-- Binary encoding `∑_{i ∈ T} 2^i` of a subset `T : Finset (Fin n)`. -/
def toBinaryNat {n : ℕ} (T : Finset (Fin n)) : ℕ :=
  ∑ i ∈ T, 2 ^ i.val

/-- Every binary encoding `toBinaryNat T` is strictly less than `2^n`. -/
theorem toBinaryNat_lt_two_pow {n : ℕ} (T : Finset (Fin n)) : toBinaryNat T < 2 ^ n := by
  unfold toBinaryNat
  have hall : (∑ i ∈ T, 2 ^ i.val) ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum : (∑ i : Fin n, 2 ^ i.val) + 1 = 2 ^ n := by
    clear T hall
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
  omega

/-- `toBinaryNat` is disjoint-additive. -/
theorem toBinaryNat_union_of_disjoint {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    toBinaryNat (A ∪ B) = toBinaryNat A + toBinaryNat B :=
  Finset.sum_union hAB

-- Bit test on `toBinaryNat`: i ∈ T iff the i-th bit of `toBinaryNat T` is true.
private theorem testBit_toBinaryNat {n : ℕ} (T : Finset (Fin n)) (j : Fin n) :
    (toBinaryNat T).testBit j.val = decide (j ∈ T) := by
  unfold toBinaryNat
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    let T0 : Finset (Fin n) := T.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hsplit : (∑ i ∈ T, 2 ^ i.val) =
        (∑ i ∈ T0, 2 ^ i.val) + (if Fin.last n ∈ T then 2 ^ n else 0) := by
      have hpart : T = (T0.image Fin.castSucc) ∪
          (if Fin.last n ∈ T then {Fin.last n} else ∅) := by
        ext x
        by_cases hx : x = Fin.last n
        · rw [hx]
          split_ifs with hmem <;>
            simp [T0, hmem, fun a : Fin n => (Fin.castSucc_lt_last a).ne]
        · have hlt_x : x.val < n :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) fun h => hx (Fin.ext h)
          let y : Fin n := ⟨x.val, hlt_x⟩
          have hyx : x = y.castSucc := Fin.ext rfl
          rw [hyx]
          split_ifs with hmem <;>
            simp [T0, (Fin.castSucc_lt_last y).ne]
      have hdisj : Disjoint (T0.image Fin.castSucc)
          (if Fin.last n ∈ T then {Fin.last n} else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨y, _, rfl⟩
        split_ifs at hx2 with hmem
        · rw [Finset.mem_singleton] at hx2
          exact (Fin.castSucc_lt_last y).ne hx2
        · exact Finset.notMem_empty _ hx2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective n h)]
      congr 1
      split_ifs <;> simp
    rw [hsplit]
    have hlt : (∑ i ∈ T0, 2 ^ i.val) < 2 ^ n := toBinaryNat_lt_two_pow T0
    by_cases hj : j = Fin.last n
    · rw [hj]
      simp only [Fin.val_last]
      split_ifs with hmem
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq (x := ∑ i ∈ T0, 2 ^ i.val) (i := n),
          Nat.testBit_lt_two_pow hlt]
        simp [hmem]
      · rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
        simp [hmem]
    · have hlt_j : j.val < n :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h => hj (Fin.ext h)
      let y : Fin n := ⟨j.val, hlt_j⟩
      have hyj : j = y.castSucc := Fin.ext rfl
      rw [hyj]
      simp only [Fin.val_castSucc]
      have hy : y.val < n := y.isLt
      have ih_y := ih T0 y
      have hmem_iff : y ∈ T0 ↔ y.castSucc ∈ T := by simp [T0]
      split_ifs with hmem
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hy, ih_y]
        by_cases hy0 : y ∈ T0
        · simp [hy0, hmem_iff.mp hy0]
        · simp [hy0, mt hmem_iff.mpr hy0]
      · rw [Nat.add_zero, ih_y]
        by_cases hy0 : y ∈ T0
        · simp [hy0, hmem_iff.mp hy0]
        · simp [hy0, mt hmem_iff.mpr hy0]

/-- `toBinaryNat` is injective on `Finset (Fin n)`. -/
theorem toBinaryNat_injective {n : ℕ} : Function.Injective (toBinaryNat (n := n)) := by
  intro A B hEq
  ext i
  have ht := congrArg (fun m => m.testBit i.val) hEq
  rw [testBit_toBinaryNat, testBit_toBinaryNat] at ht
  simpa using ht

/-- Graded colex term code `termCode T = T.card * 2^n + toBinaryNat T`, giving a degree-
compatible total order on multilinear monomials `Finset (Fin n)`. -/
def termCode {n : ℕ} (T : Finset (Fin n)) : ℕ :=
  T.card * 2 ^ n + toBinaryNat T

/-- `termCode` is injective on `Finset (Fin n)`. -/
theorem termCode_injective {n : ℕ} : Function.Injective (termCode (n := n)) := by
  intro A B hEq
  unfold termCode at hEq
  have hA := toBinaryNat_lt_two_pow A
  have hB := toBinaryNat_lt_two_pow B
  have hpos : 0 < 2 ^ n := pow_pos (by decide) n
  have hcard : A.card = B.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : A.card * 2 ^ n + toBinaryNat A < B.card * 2 ^ n := by nlinarith
      omega
    · have : B.card * 2 ^ n + toBinaryNat B < A.card * 2 ^ n := by nlinarith
      omega
  have hbin : toBinaryNat A = toBinaryNat B := by
    rw [hcard] at hEq
    omega
  exact toBinaryNat_injective hbin

/-- Smaller cardinality strictly implies smaller `termCode`. -/
theorem termCode_lt_of_card_lt {n : ℕ} {A B : Finset (Fin n)} (h : A.card < B.card) :
    termCode A < termCode B := by
  unfold termCode
  have hA := toBinaryNat_lt_two_pow A
  nlinarith

/-- Ordering by `termCode` respects cardinality (`termCode A ≤ termCode B → A.card ≤ B.card`). -/
theorem card_le_of_termCode_le {n : ℕ} {A B : Finset (Fin n)} (h : termCode A ≤ termCode B) :
    A.card ≤ B.card := by
  by_contra hgt
  exact absurd h (not_le_of_gt (termCode_lt_of_card_lt (lt_of_not_ge hgt)))

/-- Subset inclusion implies `termCode A ≤ termCode B`. -/
theorem termCode_le_of_subset {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) :
    termCode A ≤ termCode B := by
  by_cases hEq : A = B
  · subst hEq; exact le_refl _
  · have hlt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hEq⟩)
    exact le_of_lt (termCode_lt_of_card_lt hlt)

/-- Multiplicative compatibility for disjoint union: if `termCode A < termCode B` and `Disjoint B D`,
then `termCode (A ∪ D) < termCode (B ∪ D)`. -/
theorem termCode_union_lt_of_disjoint_right {n : ℕ} {A B D : Finset (Fin n)}
    (hAB : termCode A < termCode B) (hBD : Disjoint B D) :
    termCode (A ∪ D) < termCode (B ∪ D) := by
  have hcard_le : A.card ≤ B.card := card_le_of_termCode_le (le_of_lt hAB)
  rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
  · by_cases hAD : Disjoint A D
    · unfold termCode at hAB ⊢
      rw [hcard_eq] at hAB
      have hbin : toBinaryNat A < toBinaryNat B := by omega
      rw [Finset.card_union_of_disjoint hAD, Finset.card_union_of_disjoint hBD, hcard_eq,
        toBinaryNat_union_of_disjoint hAD, toBinaryNat_union_of_disjoint hBD]
      omega
    · apply termCode_lt_of_card_lt
      rw [Finset.card_union_of_disjoint hBD, ← hcard_eq]
      have hinter_ne : (A ∩ D).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hAD
      have hinter_pos : 0 < (A ∩ D).card := Finset.card_pos.mpr hinter_ne
      have hadd := Finset.card_union_add_card_inter A D
      omega
  · apply termCode_lt_of_card_lt
    calc (A ∪ D).card ≤ A.card + D.card := Finset.card_union_le A D
      _ < B.card + D.card := Nat.add_lt_add_right hcard_lt D.card
      _ = (B ∪ D).card := (Finset.card_union_of_disjoint hBD).symm

/-- Leading multilinear monomial `lm f` with respect to the graded term order `termCode` (`∅` for `f = 0`). -/
noncomputable def lm {n : ℕ} (f : FuncSpace (ZMod 2) n) : Finset (Fin n) :=
  if h : (mlSupport f).Nonempty then
    Classical.choose (Finset.exists_max_image (mlSupport f) termCode h)
  else ∅

/-- For nonzero `f`, `lm f` belongs to `mlSupport f`. -/
theorem lm_mem_mlSupport {n : ℕ} {f : FuncSpace (ZMod 2) n} (hf : f ≠ 0) :
    lm f ∈ mlSupport f := by
  have hne := (mlSupport_nonempty_iff f).mpr hf
  unfold lm
  split_ifs
  exact (Classical.choose_spec (Finset.exists_max_image (mlSupport f) termCode hne)).1

/-- Every monomial `T ∈ mlSupport f` satisfies `termCode T ≤ termCode (lm f)`. -/
theorem termCode_le_termCode_lm {n : ℕ} {f : FuncSpace (ZMod 2) n}
    {T : Finset (Fin n)} (hT : T ∈ mlSupport f) :
    termCode T ≤ termCode (lm f) := by
  have hf : f ≠ 0 := (mlSupport_nonempty_iff f).mp ⟨T, hT⟩
  have hne := (mlSupport_nonempty_iff f).mpr hf
  unfold lm
  split_ifs
  exact (Classical.choose_spec (Finset.exists_max_image (mlSupport f) termCode hne)).2 T hT

/-- Characterization of `lm f = T` for nonzero `f`. -/
theorem lm_eq_iff {n : ℕ} {f : FuncSpace (ZMod 2) n} (hf : f ≠ 0) (T : Finset (Fin n)) :
    lm f = T ↔ T ∈ mlSupport f ∧ ∀ U ∈ mlSupport f, termCode U ≤ termCode T := by
  constructor
  · rintro rfl
    exact ⟨lm_mem_mlSupport hf, fun U hU => termCode_le_termCode_lm hU⟩
  · rintro ⟨hT, hmax⟩
    exact termCode_injective (le_antisymm (hmax _ (lm_mem_mlSupport hf)) (termCode_le_termCode_lm hT))

/-- The cardinality of `lm f` equals `mldeg f` for all `f : FuncSpace (ZMod 2) n`. -/
theorem card_lm_eq_mldeg {n : ℕ} (f : FuncSpace (ZMod 2) n) :
    (lm f).card = mldeg f := by
  by_cases hf : f = 0
  · subst hf
    have hemp : ¬ (mlSupport (0 : FuncSpace (ZMod 2) n)).Nonempty := by
      rw [mlSupport_nonempty_iff]; exact not_not.mpr rfl
    simp [lm, hemp, mldeg_zero]
  · apply le_antisymm
    · exact Finset.le_sup (lm_mem_mlSupport hf)
    · apply Finset.sup_le
      intro T hT
      exact card_le_of_termCode_le (termCode_le_termCode_lm hT)

/-- Adding two nonzero functions with the same leading monomial strictly drops `termCode (lm _)`. -/
theorem termCode_lm_add_lt {n : ℕ} {f g : FuncSpace (ZMod 2) n}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlm : lm f = lm g) (hfg : f + g ≠ 0) :
    termCode (lm (f + g)) < termCode (lm f) := by
  have hmem := lm_mem_mlSupport hfg
  have hsupp : lm (f + g) ∈ mlSupport f ∪ mlSupport g := by
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and, mlCoeff_add,
      Finset.mem_union] at hmem ⊢
    by_contra hboth
    push Not at hboth
    exact hmem (by rw [hboth.1, hboth.2, add_zero])
  have hle : termCode (lm (f + g)) ≤ termCode (lm f) := by
    rcases Finset.mem_union.mp hsupp with h | h
    · exact termCode_le_termCode_lm h
    · rw [hlm]
      exact termCode_le_termCode_lm h
  refine lt_of_le_of_ne hle ?_
  intro hEq
  have hsame : lm (f + g) = lm f := termCode_injective hEq
  have hmem' : lm f ∈ mlSupport (f + g) := hsame ▸ hmem
  simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and, mlCoeff_add] at hmem'
  have hf1 : mlCoeff f (lm f) = 1 := by
    have hm := lm_mem_mlSupport hf
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases zmod2_eq_zero_or_one (mlCoeff f (lm f)) with h0 | h1
    · exact absurd h0 hm
    · exact h1
  have hg1 : mlCoeff g (lm f) = 1 := by
    have hm := lm_mem_mlSupport hg
    rw [← hlm] at hm
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases zmod2_eq_zero_or_one (mlCoeff g (lm f)) with h0 | h1
    · exact absurd h0 hm
    · exact h1
  rw [hf1, hg1, zmod2_add_self] at hmem'
  exact hmem' rfl

/-- Leading monomial of `monomialFun (ZMod 2) T` is `T`. -/
theorem lm_monomialFun {n : ℕ} (T : Finset (Fin n)) :
    lm (monomialFun (ZMod 2) T) = T := by
  have hne : monomialFun (ZMod 2) T ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (indicatorVec T)
    simp [monomialFun_indicatorVec] at h1
  rw [lm_eq_iff hne]
  refine ⟨?_, ?_⟩
  · simp [mlSupport, mlCoeff_monomialFun]
  · intro U hU
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      mlCoeff_monomialFun] at hU
    split_ifs at hU with hEq
    · rw [hEq]
    · exact absurd rfl hU

/-- Multiplying `f` by a disjoint monomial `x_D` (`Disjoint (lm f) D`) shifts `lm (f * x_D) = lm f ∪ D`. -/
theorem lm_mul_monomialFun_of_disjoint {n : ℕ} {f : FuncSpace (ZMod 2) n} {D : Finset (Fin n)}
    (hf : f ≠ 0) (hdisj : Disjoint (lm f) D) :
    f * monomialFun (ZMod 2) D ≠ 0 ∧ lm (f * monomialFun (ZMod 2) D) = lm f ∪ D := by
  have hprod : f * monomialFun (ZMod 2) D =
      ∑ T : Finset (Fin n), mlCoeff f T • monomialFun (ZMod 2) (T ∪ D) := by
    conv_lhs => rw [← sum_mlCoeff_smul_monomialFun f]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [smul_mul_assoc, monomialFun_mul]
  have hcoeff : ∀ U : Finset (Fin n),
      mlCoeff (f * monomialFun (ZMod 2) D) U =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ∪ D = U), mlCoeff f T := by
    intro U
    rw [hprod]
    have hlin : ∀ s : Finset (Finset (Fin n)),
        mlCoeff (∑ T ∈ s, mlCoeff f T • monomialFun (ZMod 2) (T ∪ D)) U =
          ∑ T ∈ s, mlCoeff f T * mlCoeff (monomialFun (ZMod 2) (T ∪ D)) U := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, mlCoeff_add, mlCoeff_smul, ih, Finset.sum_insert ha]
    rw [hlin Finset.univ]
    simp_rw [mlCoeff_monomialFun]
    have hite : (∑ T : Finset (Fin n), mlCoeff f T * (if T ∪ D = U then 1 else 0)) =
        ∑ T : Finset (Fin n), if T ∪ D = U then mlCoeff f T else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> simp
    rw [hite, Finset.sum_filter]
  have htop_only : ∀ T : Finset (Fin n), T ∪ D = lm f ∪ D → T ∈ mlSupport f → T = lm f := by
    intro T hTU hTf
    by_contra hne
    have hlt : termCode T < termCode (lm f) :=
      lt_of_le_of_ne (termCode_le_termCode_lm hTf) fun h => hne (termCode_injective h)
    have hlt2 := termCode_union_lt_of_disjoint_right hlt hdisj
    rw [hTU] at hlt2
    exact lt_irrefl _ hlt2
  have htop_coeff : mlCoeff (f * monomialFun (ZMod 2) D) (lm f ∪ D) = 1 := by
    rw [hcoeff]
    have hmem_lm : lm f ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ∪ D = lm f ∪ D) := by
      simp
    rw [Finset.sum_eq_single (lm f)]
    · have hm := lm_mem_mlSupport hf
      simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases zmod2_eq_zero_or_one (mlCoeff f (lm f)) with h0 | h1
      · exact absurd h0 hm
      · exact h1
    · intro T hT hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      by_contra hnz
      exact hne (htop_only T hT (by simp [mlSupport, hnz]))
    · intro habs; exact absurd hmem_lm habs
  have hne_prod : f * monomialFun (ZMod 2) D ≠ 0 := by
    intro h0
    rw [h0, mlCoeff_zero] at htop_coeff
    exact one_ne_zero htop_coeff.symm
  refine ⟨hne_prod, ?_⟩
  rw [lm_eq_iff hne_prod]
  refine ⟨by simp [mlSupport, htop_coeff], ?_⟩
  intro U hU
  simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hU
  rw [hcoeff] at hU
  have hex : ∃ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ∪ D = U),
      mlCoeff f T ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hU (Finset.sum_eq_zero hnone)
  rcases hex with ⟨T, hTU, hTf⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTU
  have hTf_mem : T ∈ mlSupport f := by simp [mlSupport, hTf]
  subst hTU
  by_cases hEq : T = lm f
  · rw [hEq]
  · exact le_of_lt (termCode_union_lt_of_disjoint_right
      (lt_of_le_of_ne (termCode_le_termCode_lm hTf_mem) fun h => hEq (termCode_injective h))
      hdisj)

/-- Bitwise XOR shift invariance of leading monomials: `lm (x ↦ q (fun i => xor (x i) (c i))) = lm q`.
This underlies symmetry arguments such as `Lemma 13`. -/
theorem lm_comp_xor {n : ℕ} (q : FuncSpace (ZMod 2) n) (c : Cube n) :
    lm (fun x : Cube n => q (fun i => xor (x i) (c i))) = lm q := by
  let q' : FuncSpace (ZMod 2) n := fun x => q (fun i => xor (x i) (c i))
  change lm q' = lm q
  have hmon : ∀ (T : Finset (Fin n)),
      ∃ tail ∈ PolyLe (ZMod 2) n (T.card - 1),
        (T.card = 0 → tail = 0) ∧
        (fun x : Cube n => monomialFun (ZMod 2) T (fun i => xor (x i) (c i))) =
          monomialFun (ZMod 2) T + tail := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨0, Submodule.zero_mem _, fun _ => rfl, ?_⟩
      funext x; simp [monomialFun]
    | insert a S ha ih =>
      rcases ih with ⟨tail, htail_deg, htail0, hS_eq⟩
      have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
      let linA : FuncSpace (ZMod 2) n := fun x => boolToField (ZMod 2) (xor (x a) (c a))
      have hlinA : linA = monomialFun (ZMod 2) {a} +
          (fun _ : Cube n => boolToField (ZMod 2) (c a)) := by
        funext x
        cases hxa : x a <;> cases hca : c a <;>
          simp [linA, monomialFun, boolToField, hxa, hca]
      let constC : FuncSpace (ZMod 2) n := fun _ => boolToField (ZMod 2) (c a)
      let tail' : FuncSpace (ZMod 2) n :=
        monomialFun (ZMod 2) {a} * tail + constC * (monomialFun (ZMod 2) S + tail)
      have htail'_deg : tail' ∈ PolyLe (ZMod 2) n ((insert a S).card - 1) := by
        rw [hcard, Nat.add_sub_cancel]
        apply Submodule.add_mem
        · by_cases hS0 : S.card = 0
          · rw [htail0 hS0, mul_zero]; exact Submodule.zero_mem _
          · have h1 : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Nat.pos_of_ne_zero hS0)
            have hmem1 : monomialFun (ZMod 2) {a} ∈ PolyLe (ZMod 2) n 1 :=
              monomialFun_mem_polyLe (ZMod 2) (by simp)
            have hp := polyLe_mul_mem (ZMod 2) hmem1 htail_deg
            rw [Nat.add_comm 1 (S.card - 1), h1] at hp
            exact hp
        · have hc : constC ∈ PolyLe (ZMod 2) n 0 := const_mem_polyLe (ZMod 2) n 0 _
          have hSt : monomialFun (ZMod 2) S + tail ∈ PolyLe (ZMod 2) n S.card :=
            Submodule.add_mem _ (monomialFun_mem_polyLe (ZMod 2) (le_refl _))
              (polyLe_mono (ZMod 2) (Nat.sub_le S.card 1) htail_deg)
          simpa using polyLe_mul_mem (ZMod 2) hc hSt
      refine ⟨tail', htail'_deg, fun h => by simp [hcard] at h, ?_⟩
      funext x
      have hprod : monomialFun (ZMod 2) (insert a S) (fun i => xor (x i) (c i)) =
          linA x * monomialFun (ZMod 2) S (fun i => xor (x i) (c i)) := by
        simp [monomialFun, Finset.prod_insert ha, linA]
      rw [hprod]
      have hS_x := congrFun hS_eq x
      have hlin_x := congrFun hlinA x
      rw [hS_x, hlin_x]
      have haS : monomialFun (ZMod 2) (insert a S) =
          monomialFun (ZMod 2) {a} * monomialFun (ZMod 2) S := by
        rw [monomialFun_mul, Finset.singleton_union]
      rw [haS]
      simp only [tail', Pi.add_apply, Pi.mul_apply, constC]
      ring
  have hcomp_eq : q' = q + ∑ T ∈ mlSupport q,
      mlCoeff q T • (Classical.choose (hmon T)) := by
    funext x
    have hq_exp : q = ∑ T ∈ mlSupport q, mlCoeff q T • monomialFun (ZMod 2) T := by
      conv_lhs => rw [← sum_mlCoeff_smul_monomialFun q]
      rw [← Finset.sum_subset (Finset.subset_univ (mlSupport q))]
      intro T _ hT
      have hc0 : mlCoeff q T = 0 := by
        by_contra hne
        exact hT (by simp [mlSupport, hne])
      simp [hc0]
    conv_lhs => change q (fun i => xor (x i) (c i))
    conv_lhs => rw [hq_exp]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ T ∈ mlSupport q,
        mlCoeff q T * monomialFun (ZMod 2) T (fun i => xor (x i) (c i)) =
          mlCoeff q T * monomialFun (ZMod 2) T x +
          mlCoeff q T * (Classical.choose (hmon T)) x := by
      intro T _
      have hsp := (Classical.choose_spec (hmon T)).2.2
      rw [congrFun hsp x, Pi.add_apply, mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    conv_rhs =>
      arg 1
      rw [hq_exp, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hq0 : q = 0
  · subst hq0
    have hq'0 : q' = 0 := by funext x; simp [q']
    rw [hq'0]
  · have htail_lt : ∀ U ∈ mlSupport (∑ T ∈ mlSupport q, mlCoeff q T • (Classical.choose (hmon T))),
        termCode U < termCode (lm q) := by
      intro U hU
      have hdeg_tail : ∀ T ∈ mlSupport q,
          mldeg (mlCoeff q T • Classical.choose (hmon T)) < (lm q).card ∨
          mlCoeff q T • Classical.choose (hmon T) = 0 := by
        intro T hT
        have hTcard : T.card ≤ (lm q).card :=
          card_le_of_termCode_le (termCode_le_termCode_lm hT)
        rcases Nat.eq_zero_or_pos T.card with h0 | hpos
        · right
          rw [(Classical.choose_spec (hmon T)).2.1 h0, smul_zero]
        · left
          have hmem_deg : mlCoeff q T • Classical.choose (hmon T) ∈ PolyLe (ZMod 2) n (T.card - 1) :=
            Submodule.smul_mem _ _ (Classical.choose_spec (hmon T)).1
          have hle := (mem_polyLe_iff_mldeg_le _).mp hmem_deg
          omega
      have hsum_deg : mldeg (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) < (lm q).card ∨
          (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) = 0 := by
        by_cases hs0 : (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) = 0
        · exact Or.inr hs0
        · left
          have hlq_pos : 0 < (lm q).card := by
            by_contra hle0
            have h0 : (lm q).card = 0 := by omega
            apply hs0
            apply Finset.sum_eq_zero
            intro T hT
            have hTcard0 : T.card = 0 := by
              have := card_le_of_termCode_le (termCode_le_termCode_lm hT)
              omega
            rw [(Classical.choose_spec (hmon T)).2.1 hTcard0, smul_zero]
          have hmem : (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) ∈
              PolyLe (ZMod 2) n ((lm q).card - 1) := by
            apply Submodule.sum_mem
            intro T hT
            rcases hdeg_tail T hT with hlt | h0
            · exact (mem_polyLe_iff_mldeg_le _).mpr (by omega)
            · rw [h0]; exact Submodule.zero_mem _
          have hle := (mem_polyLe_iff_mldeg_le _).mp hmem
          omega
      rcases hsum_deg with hlt | h0
      · have hUcard : U.card ≤ mldeg (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) :=
          Finset.le_sup hU
        exact termCode_lt_of_card_lt (lt_of_le_of_lt hUcard hlt)
      · rw [h0] at hU
        simp [mlSupport] at hU
    have hq'_ne : q' ≠ 0 := by
      intro h0
      have h1 : mlCoeff q' (lm q) = 0 := by rw [h0, mlCoeff_zero]
      rw [hcomp_eq, mlCoeff_add] at h1
      have htail0 : mlCoeff (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) (lm q) = 0 := by
        by_contra hne
        have hmem : lm q ∈ mlSupport (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact lt_irrefl _ (htail_lt (lm q) hmem)
      rw [htail0, add_zero] at h1
      have hm := lm_mem_mlSupport hq0
      simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm h1
    rw [lm_eq_iff hq'_ne]
    refine ⟨?_, ?_⟩
    · simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcomp_eq, mlCoeff_add]
      have htail0 : mlCoeff (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) (lm q) = 0 := by
        by_contra hne
        have hmem : lm q ∈ mlSupport (∑ T ∈ mlSupport q, mlCoeff q T • Classical.choose (hmon T)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact lt_irrefl _ (htail_lt (lm q) hmem)
      rw [htail0, add_zero]
      have hm := lm_mem_mlSupport hq0
      simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    · intro U hU
      simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hU
      rw [hcomp_eq, mlCoeff_add] at hU
      by_cases hUq : mlCoeff q U ≠ 0
      · exact termCode_le_termCode_lm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUq⟩)
      · push Not at hUq
        rw [hUq, zero_add] at hU
        exact le_of_lt (htail_lt U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩))

/-- Vanishing ideal `vanishingIdeal V` of `V ⊆ Cube n` inside `FuncSpace (ZMod 2) n`. -/
def vanishingIdeal {n : ℕ} (V : Finset (Cube n)) : Submodule (ZMod 2) (FuncSpace (ZMod 2) n) where
  carrier := {f | ∀ x ∈ V, f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' x _ := rfl
  smul_mem' c f hf x hx := by simp [hf x hx]

/-- Membership characterization for `vanishingIdeal V`. -/
theorem mem_vanishingIdeal {n : ℕ} {V : Finset (Cube n)} {f : FuncSpace (ZMod 2) n} :
    f ∈ vanishingIdeal V ↔ ∀ x ∈ V, f x = 0 := Iff.rfl

/-- `vanishingIdeal` is closed under multiplication by any function in `FuncSpace (ZMod 2) n`. -/
theorem mul_mem_vanishingIdeal {n : ℕ} {V : Finset (Cube n)} {f g : FuncSpace (ZMod 2) n}
    (hf : f ∈ vanishingIdeal V) : f * g ∈ vanishingIdeal V :=
  fun x hx => by simp [hf x hx]

/-- Antitonicity of `vanishingIdeal`: `V₁ ⊆ V₂ → vanishingIdeal V₂ ≤ vanishingIdeal V₁`. -/
theorem vanishingIdeal_anti {n : ℕ} {V₁ V₂ : Finset (Cube n)} (h : V₁ ⊆ V₂) :
    vanishingIdeal V₂ ≤ vanishingIdeal V₁ :=
  fun _ hf x hx => hf x (h hx)

/-- Leading monomials `LM V` of `vanishingIdeal V` (`Finset (Finset (Fin n))`). -/
noncomputable def LM {n : ℕ} (V : Finset (Cube n)) : Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun T => ∃ f ∈ vanishingIdeal V, f ≠ 0 ∧ lm f = T)
    (Classical.decPred _) Finset.univ

/-- Standard monomials `SM V` of `V`: complement of `LM V` in `Finset (Fin n)`. -/
noncomputable def SM {n : ℕ} (V : Finset (Cube n)) : Finset (Finset (Fin n)) :=
  Finset.univ \ LM V

/-- Degree-`d` slice `SM_deg V d = {T ∈ SM V | T.card = d}`. -/
noncomputable def SM_deg {n : ℕ} (V : Finset (Cube n)) (d : ℕ) : Finset (Finset (Fin n)) :=
  (SM V).filter (fun T => T.card = d)

/-- Degree-`d` slice `LM_deg V d = {T ∈ LM V | T.card = d}`. -/
noncomputable def LM_deg {n : ℕ} (V : Finset (Cube n)) (d : ℕ) : Finset (Finset (Fin n)) :=
  (LM V).filter (fun T => T.card = d)

/-- `LM V` is upward-closed under subset inclusion: `T ∈ LM V → T ⊆ U → U ∈ LM V`. -/
theorem mem_LM_of_subset {n : ℕ} {V : Finset (Cube n)} {T U : Finset (Fin n)}
    (hT : T ∈ LM V) (hTU : T ⊆ U) : U ∈ LM V := by
  classical
  simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  rcases hT with ⟨f, hfV, hf0, rfl⟩
  have hdisj : Disjoint (lm f) (U \ lm f) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  obtain ⟨hne, hlm⟩ := lm_mul_monomialFun_of_disjoint hf0 hdisj
  refine ⟨f * monomialFun (ZMod 2) (U \ lm f), mul_mem_vanishingIdeal hfV, hne, ?_⟩
  rw [hlm, Finset.union_sdiff_of_subset hTU]

/-- `SM V` is a dual ideal (downward-closed under subset inclusion): `U ∈ SM V → T ⊆ U → T ∈ SM V`. -/
theorem mem_SM_of_subset {n : ℕ} {V : Finset (Cube n)} {T U : Finset (Fin n)}
    (hU : U ∈ SM V) (hTU : T ⊆ U) : T ∈ SM V := by
  simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hU ⊢
  intro hT
  exact hU (mem_LM_of_subset hT hTU)

/-- Affine Hilbert function `hilbertAffine V d = dim_{𝔽_2}(res_V(PolyLe (ZMod 2) n d))`. -/
noncomputable def hilbertAffine {n : ℕ} (V : Finset (Cube n)) (d : ℕ) : ℕ :=
  Module.finrank (ZMod 2) ↥((PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V))

/-- `hilbertAffine V d ≤ V.card` always holds. -/
theorem hilbertAffine_le_card {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    hilbertAffine V d ≤ V.card := by
  have h := Submodule.finrank_le ((PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V))
  rwa [finrank_resTarget] at h

/-- `hilbertAffine V d` is monotone in `d`. -/
theorem hilbertAffine_mono {n : ℕ} (V : Finset (Cube n)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    hilbertAffine V d₁ ≤ hilbertAffine V d₂ :=
  Submodule.finrank_mono (Submodule.map_mono (polyLe_mono (ZMod 2) hd))

/-- At `d = n`, `hilbertAffine V n = V.card`. -/
theorem hilbertAffine_dim_eq_card {n : ℕ} (V : Finset (Cube n)) :
    hilbertAffine V n = V.card := by
  unfold hilbertAffine
  rw [polyLe_eq_top_of_ge (ZMod 2) (le_refl n), Submodule.map_top,
    LinearMap.range_eq_top.mpr (resMap_surjective (ZMod 2) V), finrank_top, finrank_resTarget]

/-- Existence of a degree `d` achieving `hilbertAffine V d = V.card`. -/
theorem exists_hilbertAffine_eq_card {n : ℕ} (V : Finset (Cube n)) :
    ∃ d : ℕ, hilbertAffine V d = V.card :=
  ⟨n, hilbertAffine_dim_eq_card V⟩

/-- Castelnuovo–Mumford regularity (interpolation degree) `reg V` over `𝔽_2`: minimal `d` such
that `hilbertAffine V d = V.card`. -/
noncomputable def reg {n : ℕ} (V : Finset (Cube n)) : ℕ :=
  @Nat.find (fun d => hilbertAffine V d = V.card) (Classical.decPred _)
    (exists_hilbertAffine_eq_card V)

/-- `hilbertAffine V (reg V) = V.card`. -/
theorem hilbertAffine_reg {n : ℕ} (V : Finset (Cube n)) :
    hilbertAffine V (reg V) = V.card :=
  @Nat.find_spec (fun d => hilbertAffine V d = V.card) (Classical.decPred _)
    (exists_hilbertAffine_eq_card V)

/-- Minimality of `reg V`: for `d < reg V`, `hilbertAffine V d < V.card`. -/
theorem hilbertAffine_lt_of_lt_reg {n : ℕ} {V : Finset (Cube n)} {d : ℕ} (hd : d < reg V) :
    hilbertAffine V d < V.card :=
  lt_of_le_of_ne (hilbertAffine_le_card V d)
    (@Nat.find_min (fun d => hilbertAffine V d = V.card) (Classical.decPred _)
      (exists_hilbertAffine_eq_card V) d hd)

/-- `reg V ≤ d` iff `hilbertAffine V d = V.card`. -/
theorem reg_le_iff {n : ℕ} {V : Finset (Cube n)} {d : ℕ} :
    reg V ≤ d ↔ hilbertAffine V d = V.card := by
  constructor
  · intro hle
    exact le_antisymm (hilbertAffine_le_card V d)
      (by rw [← hilbertAffine_reg V]; exact hilbertAffine_mono V hle)
  · intro heq
    exact @Nat.find_min' (fun d => hilbertAffine V d = V.card) (Classical.decPred _)
      (exists_hilbertAffine_eq_card V) d heq

/-- `reg V ≤ n` always holds. -/
theorem reg_le_dim {n : ℕ} (V : Finset (Cube n)) : reg V ≤ n :=
  reg_le_iff.mpr (hilbertAffine_dim_eq_card V)

/-- `reg ∅ = 0`. -/
@[simp] theorem reg_empty (n : ℕ) : reg (∅ : Finset (Cube n)) = 0 :=
  Nat.eq_zero_of_le_zero (reg_le_iff.mpr (by
    exact le_antisymm (hilbertAffine_le_card ∅ 0) (Nat.zero_le _)))

/-- Interpolation characterization of `reg V ≤ d`: every function `Cube n → ZMod 2` agrees on `V`
with a polynomial in `PolyLe (ZMod 2) n d`. -/
theorem reg_le_iff_interpolates {n : ℕ} {V : Finset (Cube n)} {d : ℕ} :
    reg V ≤ d ↔ ∀ g : FuncSpace (ZMod 2) n, ∃ p ∈ PolyLe (ZMod 2) n d, ∀ x ∈ V, p x = g x := by
  rw [reg_le_iff]
  constructor
  · intro heq g
    have htop : (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_resTarget]; exact heq)
    have hmem : resMap (ZMod 2) V g ∈ (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V) := by
      rw [htop]; trivial
    rcases Submodule.mem_map.mp hmem with ⟨p, hp, hpeq⟩
    refine ⟨p, hp, fun x hx => ?_⟩
    exact congrFun hpeq ⟨x, hx⟩
  · intro hsurj
    unfold hilbertAffine
    have htop : (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let g : FuncSpace (ZMod 2) n := fun x => if hx : x ∈ V then y ⟨x, hx⟩ else 0
      obtain ⟨p, hp, hpagree⟩ := hsurj g
      refine Submodule.mem_map.mpr ⟨p, hp, ?_⟩
      funext ⟨x, hx⟩
      simp [resMap, hpagree x hx, g, hx]
    rw [htop, finrank_top, finrank_resTarget]

/-- Witnessing non-interpolability below `reg V`: if `d < reg V`, there exists `h : FuncSpace (ZMod 2) n`
not equal on `V` to any `q ∈ PolyLe (ZMod 2) n d`. -/
theorem exists_not_interpolated_of_lt_reg {n : ℕ} {V : Finset (Cube n)} {d : ℕ}
    (hd : d < reg V) :
    ∃ h : FuncSpace (ZMod 2) n, ∀ q ∈ PolyLe (ZMod 2) n d, ∃ x ∈ V, h x ≠ q x := by
  by_contra hall
  push Not at hall
  have hle : reg V ≤ d := reg_le_iff_interpolates.mpr fun g => by
    obtain ⟨q, hq, heq⟩ := hall g
    exact ⟨q, hq, fun x hx => (heq x hx).symm⟩
  omega

-- Subspace of standard monomials of degree ≤ d.
private noncomputable def smPoly {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    Submodule (ZMod 2) (FuncSpace (ZMod 2) n) :=
  Submodule.span (ZMod 2)
    (Set.range (fun T : {T : Finset (Fin n) // T ∈ SM V ∧ T.card ≤ d} =>
      monomialFun (ZMod 2) T.1))

-- Standard monomial span is disjoint from the vanishing ideal.
private theorem smPoly_disjoint_vanishingIdeal {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    Disjoint (smPoly V d) (vanishingIdeal V) := by
  classical
  rw [Submodule.disjoint_def]
  intro p hp_sm hp_V
  have hcoeff_sm : ∀ U : Finset (Fin n), U ∉ SM V → mlCoeff p U = 0 := by
    intro U hU
    clear hp_V
    induction hp_sm using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨T, hTSM, _⟩, rfl⟩
      rw [mlCoeff_monomialFun]
      split_ifs with hEq
      · exact absurd (hEq ▸ hTSM) hU
      · rfl
    | zero => simp
    | add x y _ _ ihx ihy => rw [mlCoeff_add, ihx, ihy, add_zero]
    | smul a x _ ihx => rw [mlCoeff_smul, ihx, mul_zero]
  by_contra hp0
  have hlm_sm : lm p ∈ SM V := by
    by_contra hnot
    have hm := lm_mem_mlSupport hp0
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm (hcoeff_sm _ hnot)
  have hlm_lm : lm p ∈ LM V := by
    simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp_V, hp0, rfl⟩
  simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hlm_sm
  exact hlm_sm hlm_lm

-- Every polynomial of degree ≤ d decomposes as smPoly + vanishingIdeal ∩ PolyLe.
private theorem polyLe_le_smPoly_sup_vanishing {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    PolyLe (ZMod 2) n d ≤ smPoly V d ⊔ (PolyLe (ZMod 2) n d ⊓ vanishingIdeal V) := by
  classical
  intro f hf
  have hbound : ∀ k : ℕ, ∀ g ∈ PolyLe (ZMod 2) n d,
      (g = 0 ∨ termCode (lm g) < k) →
      g ∈ smPoly V d ⊔ (PolyLe (ZMod 2) n d ⊓ vanishingIdeal V) := by
    intro k
    induction k with
    | zero =>
      intro g _ hk
      rcases hk with rfl | hlt
      · exact Submodule.zero_mem _
      · exact absurd hlt (Nat.not_lt_zero _)
    | succ k ih =>
      intro g hg hk
      rcases hk with rfl | hlt
      · exact Submodule.zero_mem _
      · by_cases hg0 : g = 0
        · subst hg0; exact Submodule.zero_mem _
        · have hdeg_g : (lm g).card ≤ d := by
            rw [card_lm_eq_mldeg]
            exact (mem_polyLe_iff_mldeg_le g).mp hg
          by_cases hlm_in : lm g ∈ LM V
          · simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hlm_in
            rcases hlm_in with ⟨h, hhV, hh0, hlm_h⟩
            have hdeg_h : h ∈ PolyLe (ZMod 2) n d := by
              rw [mem_polyLe_iff_mldeg_le, ← card_lm_eq_mldeg, hlm_h]
              exact hdeg_g
            have hsum_mem : g + h ∈ PolyLe (ZMod 2) n d := Submodule.add_mem _ hg hdeg_h
            have hlt_gh : g + h = 0 ∨ termCode (lm (g + h)) < k := by
              by_cases h0 : g + h = 0
              · exact Or.inl h0
              · right
                have hlt' := termCode_lm_add_lt hg0 hh0 hlm_h.symm h0
                omega
            have hrec := ih (g + h) hsum_mem hlt_gh
            have hsplit : g = (g + h) + h := by
              funext x
              simp only [Pi.add_apply]
              rw [add_assoc, zmod2_add_self, add_zero]
            rw [hsplit]
            exact Submodule.add_mem _ hrec (Submodule.mem_sup_right ⟨hdeg_h, hhV⟩)
          · have hsm : lm g ∈ SM V := by simp [SM, hlm_in]
            have hmon : monomialFun (ZMod 2) (lm g) ∈ smPoly V d :=
              Submodule.subset_span ⟨⟨lm g, hsm, hdeg_g⟩, rfl⟩
            have hmon_le : monomialFun (ZMod 2) (lm g) ∈ PolyLe (ZMod 2) n d :=
              monomialFun_mem_polyLe (ZMod 2) hdeg_g
            have hsum_mem : g + monomialFun (ZMod 2) (lm g) ∈ PolyLe (ZMod 2) n d :=
              Submodule.add_mem _ hg hmon_le
            have hne_mon : monomialFun (ZMod 2) (lm g) ≠ 0 := by
              intro h0
              have := congrFun h0 (indicatorVec (lm g))
              simp [monomialFun_indicatorVec] at this
            have hlt_gm : g + monomialFun (ZMod 2) (lm g) = 0 ∨
                termCode (lm (g + monomialFun (ZMod 2) (lm g))) < k := by
              by_cases h0 : g + monomialFun (ZMod 2) (lm g) = 0
              · exact Or.inl h0
              · right
                have hlt' := termCode_lm_add_lt hg0 hne_mon (lm_monomialFun (lm g)).symm h0
                omega
            have hrec := ih (g + monomialFun (ZMod 2) (lm g)) hsum_mem hlt_gm
            have hsplit : g = (g + monomialFun (ZMod 2) (lm g)) + monomialFun (ZMod 2) (lm g) := by
              funext x
              simp only [Pi.add_apply]
              rw [add_assoc, zmod2_add_self, add_zero]
            rw [hsplit]
            exact Submodule.add_mem _ hrec (Submodule.mem_sup_left hmon)
  exact hbound (termCode (lm f) + 1) f hf (Or.inr (Nat.lt_succ_self _))

/-- **`Lemma 1(a)` (Hilbert Function via Standard Monomials):**
`h^a(V, d) = ∑_{i=0}^d |SM(V, i)|`. -/
theorem lemma1_hilbertAffine_eq_sum_SM_deg {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    hilbertAffine V d = ∑ i ∈ Finset.range (d + 1), (SM_deg V i).card := by
  have hmap_eq : (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V) =
      (smPoly V d).map (resMap (ZMod 2) V) := by
    apply le_antisymm
    · intro y hy
      rcases Submodule.mem_map.mp hy with ⟨f, hf, rfl⟩
      rcases Submodule.mem_sup.mp (polyLe_le_smPoly_sup_vanishing V d hf) with
        ⟨s, hs, v, ⟨_, hv⟩, rfl⟩
      refine Submodule.mem_map.mpr ⟨s, hs, ?_⟩
      funext ⟨x, hx⟩
      simp [resMap, hv x hx]
    · apply Submodule.map_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨T, _, hTd⟩, rfl⟩
      exact monomialFun_mem_polyLe (ZMod 2) hTd
  have hinj : Function.Injective ((resMap (ZMod 2) V).domRestrict (smPoly V d)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨s, hs⟩ hker
    have hsV : s ∈ vanishingIdeal V := by
      intro x hx
      have h0 := congrFun (LinearMap.mem_ker.mp hker) ⟨x, hx⟩
      exact h0
    have hs0 : s = 0 :=
      (Submodule.disjoint_def.mp (smPoly_disjoint_vanishingIdeal V d)) s hs hsV
    exact Subtype.ext hs0
  have hrange : LinearMap.range ((resMap (ZMod 2) V).domRestrict (smPoly V d)) =
      (smPoly V d).map (resMap (ZMod 2) V) := by
    ext y
    simp [Submodule.mem_map]
  have hfin : hilbertAffine V d = Module.finrank (ZMod 2) (smPoly V d) := by
    unfold hilbertAffine
    rw [hmap_eq, ← hrange]
    exact LinearMap.finrank_range_of_inj hinj
  have hli : LinearIndependent (ZMod 2)
      (fun T : {T : Finset (Fin n) // T ∈ SM V ∧ T.card ≤ d} => monomialFun (ZMod 2) T.1) :=
    (monomialFun_linearIndependent (ZMod 2) n).comp Subtype.val Subtype.val_injective
  have hcard_sm : Module.finrank (ZMod 2) (smPoly V d) =
      ((SM V).filter (fun T => T.card ≤ d)).card := by
    rw [smPoly, finrank_span_eq_card hli, Fintype.card_subtype]
    congr 1
    ext T
    simp
  have hpart : ((SM V).filter (fun T => T.card ≤ d)) =
      (Finset.range (d + 1)).biUnion (fun i => SM_deg V i) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, SM_deg]
    constructor
    · rintro ⟨hT, hle⟩
      exact ⟨T.card, Nat.lt_succ_of_le hle, hT, rfl⟩
    · rintro ⟨i, hi, hT, rfl⟩
      exact ⟨hT, Nat.lt_succ_iff.mp hi⟩
  rw [hfin, hcard_sm, hpart, Finset.card_biUnion]
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro T hi hj
  simp only [SM_deg, Finset.mem_filter] at hi hj
  exact hij (hi.2.symm.trans hj.2)

/-- Direct cardinality form of `Lemma 1(a)`: `hilbertAffine V d = |{T ∈ SM V | T.card ≤ d}|`. -/
theorem hilbertAffine_eq_card_SM_filter {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    hilbertAffine V d = ((SM V).filter (fun T => T.card ≤ d)).card := by
  rw [lemma1_hilbertAffine_eq_sum_SM_deg]
  have hpart : ((SM V).filter (fun T => T.card ≤ d)) =
      (Finset.range (d + 1)).biUnion (fun i => SM_deg V i) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, SM_deg]
    exact ⟨fun ⟨hT, hle⟩ => ⟨T.card, Nat.lt_succ_of_le hle, hT, rfl⟩,
      fun ⟨i, hi, hT, heq⟩ => ⟨hT, heq ▸ Nat.lt_succ_iff.mp hi⟩⟩
  rw [hpart, Finset.card_biUnion]
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro T hi hj
  simp only [SM_deg, Finset.mem_filter] at hi hj
  exact hij (hi.2.symm.trans hj.2)

/-- **`Lemma 1(c)` (Standard Monomial Count):** `|SM V| = |V|`. -/
theorem lemma1_card_SM_eq_card {n : ℕ} (V : Finset (Cube n)) :
    (SM V).card = V.card := by
  have h := hilbertAffine_eq_card_SM_filter V n
  rw [hilbertAffine_dim_eq_card] at h
  have hfilt : (SM V).filter (fun T => T.card ≤ n) = SM V := by
    ext T
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    simpa using Finset.card_le_univ T
  rw [hfilt] at h
  exact h.symm

/-- **`Lemma 1(b)` (Regularity via Maximum Standard Monomial Degree):**
`reg V = (SM V).sup Finset.card` (for all `V : Finset (Cube n)`, including `reg ∅ = 0`). -/
theorem lemma1_reg_eq_sup_SM {n : ℕ} (V : Finset (Cube n)) :
    reg V = (SM V).sup Finset.card := by
  apply le_antisymm
  · rw [reg_le_iff, hilbertAffine_eq_card_SM_filter, ← lemma1_card_SM_eq_card V]
    congr 1
    ext T
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hT => Finset.le_sup hT
  · apply Finset.sup_le
    intro T hT
    by_contra hgt
    have hlt : reg V < T.card := lt_of_not_ge hgt
    have hsub : (SM V).filter (fun U => U.card ≤ reg V) ⊂ SM V := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨T, hT, ?_⟩
      simp [not_le_of_gt hlt]
    have hcard_lt := Finset.card_lt_card hsub
    rw [← hilbertAffine_eq_card_SM_filter, hilbertAffine_reg, lemma1_card_SM_eq_card] at hcard_lt
    exact lt_irrefl _ hcard_lt

/-- **`Lemma 1(e)` (Antitonicity of Leading Monomials):** `V₁ ⊆ V₂ → LM V₂ ⊆ LM V₁`. -/
theorem lemma1_LM_anti {n : ℕ} {V₁ V₂ : Finset (Cube n)} (h : V₁ ⊆ V₂) :
    LM V₂ ⊆ LM V₁ := by
  classical
  intro T hT
  simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  rcases hT with ⟨f, hfV₂, hf0, hlm⟩
  exact ⟨f, vanishingIdeal_anti h hfV₂, hf0, hlm⟩

/-- **`Lemma 1(d)` (Monotonicity of Standard Monomials):** `V₁ ⊆ V₂ → SM V₁ ⊆ SM V₂`. -/
theorem lemma1_SM_mono {n : ℕ} {V₁ V₂ : Finset (Cube n)} (h : V₁ ⊆ V₂) :
    SM V₁ ⊆ SM V₂ := by
  intro T hT
  simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hT ⊢
  intro hT2
  exact hT (lemma1_LM_anti h hT2)

/-- Regularity is monotone in `V`: `V₁ ⊆ V₂ → reg V₁ ≤ reg V₂`. -/
theorem reg_mono {n : ℕ} {V₁ V₂ : Finset (Cube n)} (h : V₁ ⊆ V₂) :
    reg V₁ ≤ reg V₂ := by
  rw [lemma1_reg_eq_sup_SM, lemma1_reg_eq_sup_SM]
  exact Finset.sup_mono (lemma1_SM_mono h)

/-- Minimum multilinear degree `aMinDeg W` of a nonzero function in `vanishingIdeal W` (`0` if `W = univ`). -/
noncomputable def aMinDeg {n : ℕ} (W : Finset (Cube n)) : ℕ :=
  letI := Classical.propDecidable
  if h : ∃ g ∈ vanishingIdeal W, g ≠ 0 then
    @Nat.find (fun d => ∃ g ∈ vanishingIdeal W, g ≠ 0 ∧ mldeg g ≤ d) (Classical.decPred _)
      (let ⟨g, hgW, hg0⟩ := h; ⟨mldeg g, g, hgW, hg0, le_refl _⟩)
  else 0

/-- Whenever `W ≠ Finset.univ`, there exists a nonzero function in `vanishingIdeal W`. -/
theorem exists_nonzero_vanishingIdeal_of_ne_univ {n : ℕ} {W : Finset (Cube n)}
    (hW : W ≠ Finset.univ) : ∃ g ∈ vanishingIdeal W, g ≠ 0 := by
  have hne : Wᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hW
    ext x
    have hx := Finset.notMem_empty x
    rw [← hemp, Finset.mem_compl] at hx
    simpa using hx
  rcases hne with ⟨x₀, hx₀⟩
  refine ⟨fun x => if x = x₀ then 1 else 0, ?_, ?_⟩
  · intro x hx
    have hne' : x ≠ x₀ := fun h => (Finset.mem_compl.mp hx₀) (h ▸ hx)
    simp [hne']
  · intro h0
    have := congrFun h0 x₀
    simp at this

/-- Lower bound characterization of `aMinDeg W`: for `W ≠ univ`, `aMinDeg W ≤ d` iff some nonzero
`g ∈ vanishingIdeal W` has `mldeg g ≤ d`. -/
theorem aMinDeg_le_iff {n : ℕ} {W : Finset (Cube n)} (hW : W ≠ Finset.univ) (d : ℕ) :
    aMinDeg W ≤ d ↔ ∃ g ∈ vanishingIdeal W, g ≠ 0 ∧ mldeg g ≤ d := by
  have _hex := exists_nonzero_vanishingIdeal_of_ne_univ hW
  unfold aMinDeg
  split_ifs
  constructor
  · intro hle
    rcases @Nat.find_spec (fun k => ∃ g ∈ vanishingIdeal W, g ≠ 0 ∧ mldeg g ≤ k)
        (Classical.decPred _) _ with ⟨g, hgW, hg0, hgdeg⟩
    exact ⟨g, hgW, hg0, le_trans hgdeg hle⟩
  · intro ⟨g, hgW, hg0, hgdeg⟩
    exact @Nat.find_min' (fun k => ∃ g ∈ vanishingIdeal W, g ≠ 0 ∧ mldeg g ≤ k)
      (Classical.decPred _) _ d ⟨g, hgW, hg0, hgdeg⟩

/-- Every nonzero `g ∈ vanishingIdeal W` satisfies `aMinDeg W ≤ mldeg g`. -/
theorem aMinDeg_le_mldeg {n : ℕ} {W : Finset (Cube n)} {g : FuncSpace (ZMod 2) n}
    (hgW : g ∈ vanishingIdeal W) (hg0 : g ≠ 0) :
    aMinDeg W ≤ mldeg g := by
  have hW : W ≠ Finset.univ := by
    intro huniv
    apply hg0
    funext x
    exact hgW x (huniv ▸ Finset.mem_univ x)
  exact (aMinDeg_le_iff hW (mldeg g)).mpr ⟨g, hgW, hg0, le_refl _⟩

/-- Whenever `W ≠ univ`, `aMinDeg W ≤ n`. -/
theorem aMinDeg_le_dim {n : ℕ} {W : Finset (Cube n)} (hW : W ≠ Finset.univ) :
    aMinDeg W ≤ n := by
  obtain ⟨g, hgW, hg0⟩ := exists_nonzero_vanishingIdeal_of_ne_univ hW
  exact le_trans (aMinDeg_le_mldeg hgW hg0) (mldeg_le_dim g)

/-! ## Section 3: `0`-BB `𝔽_2`-Möbius Duality (`Lemma 2`), Inclusion Matrix (`Lemma 3`), & `Theorem 4` -/

/-- The `𝔽_2` inner product `⟨f, g⟩ = ∑_{x ∈ Cube n} f(x) g(x) (mod 2)`. -/
def f2Inner {n : ℕ} (f g : FuncSpace (ZMod 2) n) : ZMod 2 :=
  ∑ x : Cube n, f x * g x

/-- Additivity of `f2Inner` in the first argument. -/
theorem f2Inner_add_left {n : ℕ} (f₁ f₂ g : FuncSpace (ZMod 2) n) :
    f2Inner (f₁ + f₂) g = f2Inner f₁ g + f2Inner f₂ g := by
  simp only [f2Inner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar compatibility of `f2Inner` in the first argument. -/
theorem f2Inner_smul_left {n : ℕ} (c : ZMod 2) (f g : FuncSpace (ZMod 2) n) :
    f2Inner (c • f) g = c * f2Inner f g := by
  simp only [f2Inner, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Inner product of two multilinear monomials over `𝔽_2`: `⟨x_A, x_B⟩ = 1` iff `A ∪ B = univ`. -/
theorem f2Inner_monomialFun {n : ℕ} (A B : Finset (Fin n)) :
    f2Inner (monomialFun (ZMod 2) A) (monomialFun (ZMod 2) B) =
      if A ∪ B = Finset.univ then 1 else 0 := by
  unfold f2Inner
  have hmul : ∀ x : Cube n,
      monomialFun (ZMod 2) A x * monomialFun (ZMod 2) B x =
        monomialFun (ZMod 2) (A ∪ B) x := by
    intro x
    exact congrFun (monomialFun_mul (ZMod 2) A B) x
  simp_rw [hmul, monomialFun_eq_ite]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun x : Cube n => ∀ i ∈ A ∪ B, x i = true)).card =
      2 ^ (A ∪ B)ᶜ.card := by
    let eqv : {x : Cube n // ∀ i ∈ A ∪ B, x i = true} ≃ (↥((A ∪ B)ᶜ) → Bool) :=
      { toFun := fun x i => x.1 i.1
        invFun := fun f => ⟨fun i => if hi : i ∈ A ∪ B then true else f ⟨i, Finset.mem_compl.mpr hi⟩,
          fun i hi => by simp [hi]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ A ∪ B
          · simp [hi, hx i hi]
          · simp [hi]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          have hni : i ∉ A ∪ B := Finset.mem_compl.mp hi
          simp [hni] }
    have hcard_eq : (Finset.univ.filter (fun x : Cube n => ∀ i ∈ A ∪ B, x i = true)).card =
        Fintype.card {x : Cube n // ∀ i ∈ A ∪ B, x i = true} := by
      rw [Fintype.card_subtype]
    rw [hcard_eq, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hcard, zmod2_two_pow_eq_ite]
  have hiff : (A ∪ B)ᶜ.card = 0 ↔ A ∪ B = Finset.univ := by
    rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff]
  by_cases hu : A ∪ B = Finset.univ
  · have h0 : (A ∪ B)ᶜ.card = 0 := hiff.mpr hu
    rw [show (if (A ∪ B)ᶜ.card = 0 then (1 : ZMod 2) else 0) = 1 by simp only [h0, ↓reduceIte],
      show (if A ∪ B = Finset.univ then (1 : ZMod 2) else 0) = 1 by simp only [hu, ↓reduceIte]]
  · have hne0 : (A ∪ B)ᶜ.card ≠ 0 := mt hiff.mp hu
    rw [show (if (A ∪ B)ᶜ.card = 0 then (1 : ZMod 2) else 0) = 0 by simp only [hne0, ↓reduceIte],
      show (if A ∪ B = Finset.univ then (1 : ZMod 2) else 0) = 0 by simp only [hu, ↓reduceIte]]

/-- Pairing `⟨x_A, g⟩` evaluates to `∑_{S ⊆ A} mlCoeff g (Aᶜ ∪ S)` in `ZMod 2`. -/
theorem f2Inner_monomialFun_eq_sum {n : ℕ} (A : Finset (Fin n)) (g : FuncSpace (ZMod 2) n) :
    f2Inner (monomialFun (ZMod 2) A) g = ∑ T ∈ A.powerset, mlCoeff g (Tᶜ) := by
  conv_lhs => rw [← sum_mlCoeff_smul_monomialFun g]
  have hadd : ∀ s : Finset (Finset (Fin n)),
      f2Inner (monomialFun (ZMod 2) A) (∑ B ∈ s, mlCoeff g B • monomialFun (ZMod 2) B) =
        ∑ B ∈ s, mlCoeff g B * f2Inner (monomialFun (ZMod 2) A) (monomialFun (ZMod 2) B) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [f2Inner]
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb, f2Inner, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib] at ih ⊢
      congr 1
      simp_rw [← mul_assoc, mul_comm (monomialFun (ZMod 2) A _) (mlCoeff g b), mul_assoc,
        ← Finset.mul_sum]
  rw [hadd Finset.univ]
  simp_rw [f2Inner_monomialFun]
  have hfilt : (∑ B : Finset (Fin n),
      mlCoeff g B * (if A ∪ B = Finset.univ then (1 : ZMod 2) else 0)) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => A ∪ B = Finset.univ), mlCoeff g B := by
    have hite : (∑ B : Finset (Fin n),
        mlCoeff g B * (if A ∪ B = Finset.univ then (1 : ZMod 2) else 0)) =
        ∑ B : Finset (Fin n), if A ∪ B = Finset.univ then mlCoeff g B else 0 := by
      refine Finset.sum_congr rfl fun B _ => ?_
      split_ifs <;> simp
    rw [hite, Finset.sum_filter]
  rw [hfilt]
  apply Finset.sum_bij (fun B _ => Bᶜ)
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rw [Finset.mem_powerset]
    intro i hi
    have hmem : i ∈ A ∪ B := hB ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp hmem with hA | hB'
    · exact hA
    · exact absurd hB' (Finset.mem_compl.mp hi)
  · intro B₁ _ B₂ _ hEq
    exact compl_injective hEq
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨Tᶜ, ?_, compl_compl T⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext i
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    by_cases hi : i ∈ T
    · exact Or.inl (hT hi)
    · exact Or.inr hi
  · intro B _
    rw [compl_compl]

/-- **Self-Contained `𝔽_2`-Möbius Orthogonality:** For `d < n`, a function `g : FuncSpace (ZMod 2) n`
is `f2Inner`-orthogonal to `PolyLe (ZMod 2) n d` iff `mldeg g ≤ n - d - 1`. -/
theorem f2Inner_ortho_polyLe_iff {n d : ℕ} (hd : d < n) (g : FuncSpace (ZMod 2) n) :
    (∀ p ∈ PolyLe (ZMod 2) n d, f2Inner p g = 0) ↔ mldeg g ≤ n - d - 1 := by
  have h1 : (∀ p ∈ PolyLe (ZMod 2) n d, f2Inner p g = 0) ↔
      (∀ A : Finset (Fin n), A.card ≤ d → f2Inner (monomialFun (ZMod 2) A) g = 0) := by
    constructor
    · intro h A hA
      exact h _ (monomialFun_mem_polyLe (ZMod 2) hA)
    · intro h A hA
      induction hA using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨⟨T, hT⟩, rfl⟩
        exact h T hT
      | zero => simp [f2Inner]
      | add x y _ _ ihx ihy => rw [f2Inner_add_left, ihx, ihy, add_zero]
      | smul a x _ ihx => rw [f2Inner_smul_left, ihx, mul_zero]
  rw [h1]
  have h2 : (∀ A : Finset (Fin n), A.card ≤ d → f2Inner (monomialFun (ZMod 2) A) g = 0) ↔
      (∀ A : Finset (Fin n), A.card ≤ d → mlCoeff g Aᶜ = 0) := by
    constructor
    · intro h A hA
      induction hcard : A.card using Nat.strong_induction_on generalizing A with
      | _ m ih =>
        have hsum := h A (hcard ▸ hA)
        rw [f2Inner_monomialFun_eq_sum] at hsum
        have hrest : ∀ T ∈ A.powerset, T ≠ A → mlCoeff g Tᶜ = 0 := by
          intro T hTA hne
          have hsub : T ⊆ A := Finset.mem_powerset.mp hTA
          have hlt : T.card < m := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          exact ih T.card hlt T (le_trans (le_of_lt hlt) (hcard ▸ hA)) rfl
        rw [Finset.sum_eq_single A hrest (by simp)] at hsum
        exact hsum
    · intro h A hA
      rw [f2Inner_monomialFun_eq_sum]
      apply Finset.sum_eq_zero
      intro T hT
      exact h T (le_trans (Finset.card_le_card (Finset.mem_powerset.mp hT)) hA)
  rw [h2]
  constructor
  · intro h
    rw [mldeg, Finset.sup_le_iff]
    intro B hB
    simp only [mlSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    by_contra hgt
    have hB_ge : n - d ≤ B.card := by omega
    have hAc : Bᶜ.card ≤ d := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have h0 := h Bᶜ hAc
    rw [compl_compl] at h0
    exact hB h0
  · intro hdeg A hA
    by_contra hnz
    have hmem : Aᶜ ∈ mlSupport g := by simp [mlSupport, hnz]
    have hcard : Aᶜ.card ≤ (mlSupport g).sup Finset.card := Finset.le_sup (f := Finset.card) hmem
    rw [← mldeg, Finset.card_compl, Fintype.card_fin] at hcard
    have := le_trans hcard hdeg
    omega

/-- **`Lemma 2` (`[Fel07], [PR08]` discharged via `0`-BB `𝔽_2`-Möbius Duality):**
For every nonempty algebraic set `V ⊆ Cube n`, `aMinDeg Vᶜ + reg V = n`. -/
theorem lemma2_a_add_reg_eq {n : ℕ} {V : Finset (Cube n)} (hV : V.Nonempty) :
    aMinDeg Vᶜ + reg V = n := by
  have hVc_ne : Vᶜ ≠ Finset.univ := by
    intro h
    rcases hV with ⟨x, hx⟩
    have hx' : x ∈ Vᶜ := h ▸ Finset.mem_univ x
    exact (Finset.mem_compl.mp hx') hx
  have hlt_iff : ∀ d : ℕ, d < n → (hilbertAffine V d < V.card ↔ aMinDeg Vᶜ ≤ n - d - 1) := by
    intro d hd
    have hdual : hilbertAffine V d < V.card ↔
        ∃ g : FuncSpace (ZMod 2) n, g ≠ 0 ∧ g ∈ vanishingIdeal Vᶜ ∧
          ∀ p ∈ PolyLe (ZMod 2) n d, f2Inner p g = 0 := by
      let W : Submodule (ZMod 2) (V → ZMod 2) := (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V)
      have hW_lt : hilbertAffine V d < V.card ↔ W < ⊤ := by
        show Module.finrank (ZMod 2) W < V.card ↔ W < ⊤
        rw [← finrank_resTarget (ZMod 2) V]
        constructor
        · intro hlt
          exact lt_top_iff_ne_top.mpr fun htop => by
            rw [htop, finrank_top] at hlt
            exact lt_irrefl _ hlt
        · intro hlt
          exact Submodule.finrank_lt (ne_of_lt hlt)
      rw [hW_lt]
      constructor
      · intro hlt
        have hne_top : W ≠ ⊤ := ne_of_lt hlt
        have hdual_ex : ∃ h : V → ZMod 2, h ≠ 0 ∧ ∀ w ∈ W, ∑ x : V, w x * h x = 0 := by
          let φ : (V → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
            { toFun := fun h =>
                { toFun := fun w => ∑ x : V, w.1 x * h x
                  map_add' := fun w₁ w₂ => by
                    simp [add_mul, Finset.sum_add_distrib]
                  map_smul' := fun c w => by
                    simp [mul_assoc, Finset.mul_sum] }
              map_add' := fun h₁ h₂ => by
                ext w
                simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c h => by
                ext w
                simp [mul_left_comm, Finset.mul_sum] }
          have hfin_dom : Module.finrank (ZMod 2) (V → ZMod 2) = V.card := finrank_resTarget (ZMod 2) V
          have hfin_cod : Module.finrank (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) W :=
            Subspace.dual_finrank_eq
          have hlt_fin : Module.finrank (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) <
              Module.finrank (ZMod 2) (V → ZMod 2) := by
            rw [hfin_cod, hfin_dom, ← finrank_resTarget (ZMod 2) V]
            exact Submodule.finrank_lt (ne_of_lt hlt)
          have hnot_inj : ¬ Function.Injective φ := fun hinj => by
            have := LinearMap.finrank_le_finrank_of_injective hinj
            omega
          rw [injective_iff_map_eq_zero] at hnot_inj
          push Not at hnot_inj
          rcases hnot_inj with ⟨h, hh, hne0⟩
          refine ⟨h, hne0, fun w hw => ?_⟩
          have h0 := LinearMap.congr_fun hh ⟨w, hw⟩
          exact h0
        rcases hdual_ex with ⟨h, hh0, hhortho⟩
        let g : FuncSpace (ZMod 2) n := fun x => if hx : x ∈ V then h ⟨x, hx⟩ else 0
        refine ⟨g, ?_, ?_, ?_⟩
        · intro hg0
          apply hh0
          funext ⟨x, hx⟩
          have := congrFun hg0 x
          simpa [g, hx] using this
        · intro x hx
          have hxV : x ∉ V := Finset.mem_compl.mp hx
          simp [g, hxV]
        · intro p hp
          have hsum : f2Inner p g = ∑ x : V, (resMap (ZMod 2) V p) x * h x := by
            unfold f2Inner
            have h1 : (∑ x : Cube n, p x * g x) = ∑ x ∈ V, p x * g x := by
              rw [← Finset.sum_subset (Finset.subset_univ V)]
              intro x _ hx
              simp [g, hx]
            rw [h1, ← Finset.sum_coe_sort V]
            refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
            simp [resMap, g, hx]
          rw [hsum]
          exact hhortho _ (Submodule.mem_map_of_mem hp)
      · rintro ⟨g, hg0, hgVc, hortho⟩
        apply lt_of_le_of_ne (le_top : W ≤ ⊤)
        intro htop
        have hmem : (fun x : V => g x.1) ∈ W := by rw [htop]; trivial
        rcases Submodule.mem_map.mp hmem with ⟨p, hp, hpeq⟩
        have h0 := hortho p hp
        have hsum : f2Inner p g = ∑ x : Cube n, g x * g x := by
          unfold f2Inner
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ V
          · have hpx : p x = g x := congrFun hpeq ⟨x, hx⟩
            rw [hpx]
          · have hgx0 : g x = 0 := hgVc x (Finset.mem_compl.mpr hx)
            simp [hgx0]
        have hnorm : (∑ x : Cube n, g x * g x) = ∑ x : Cube n, g x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases zmod2_eq_zero_or_one (g x) with h | h <;> simp [h]
        have hex : ∃ x₀ : Cube n, g x₀ ≠ 0 := by
          by_contra hnone
          push Not at hnone
          exact hg0 (funext hnone)
        rcases hex with ⟨x₀, hx₀⟩
        have hgx0 : g x₀ = 1 := by
          rcases zmod2_eq_zero_or_one (g x₀) with h | h
          · exact absurd h hx₀
          · exact h
        have hmul_zero : ∀ x : Cube n, g x * (if x = x₀ then 1 else 0) = if x = x₀ then g x₀ else 0 := by
          intro x; split_ifs with h <;> simp [h]
        -- Even simpler: test `p_0 = (x ↦ if x = x₀ then 1 else 0)` which is in `PolyLe n n = ⊤`,
        -- wait: `hsum` only holds for `p ∈ PolyLe n d`, wait: `∑ x, g x * g x` could be 0 if |supp g| is even!
        -- Good catch! To get contradiction from `W = ⊤`, pick `q` matching `1_{x₀}` on `V`!
        -- Since `W = ⊤`, `1_{x₀}|_V ∈ W`, so `∃ q ∈ PolyLe d, ∀ x ∈ V, q x = (if x = x₀ then 1 else 0)`.
        -- Wait: x₀ ∈ V since g x₀ = 1 and g vanishes on Vᶜ!
        exfalso
        have hx₀V : x₀ ∈ V := by
          by_contra hnx
          exact hx₀ (hgVc x₀ (Finset.mem_compl.mpr hnx))
        let delta : V → ZMod 2 := fun y => if y.1 = x₀ then 1 else 0
        have hdelta : delta ∈ W := by rw [htop]; trivial
        rcases Submodule.mem_map.mp hdelta with ⟨q, hq, hqeq⟩
        have hq0 := hortho q hq
        have hcalc : f2Inner q g = g x₀ := by
          unfold f2Inner
          have hV : (∑ x : Cube n, q x * g x) = ∑ x ∈ V, q x * g x := by
            rw [← Finset.sum_subset (Finset.subset_univ V)]
            intro x _ hx
            simp [hgVc x (Finset.mem_compl.mpr hx)]
          rw [hV]
          have hterm : ∀ x ∈ V, q x * g x = if x = x₀ then g x₀ else 0 := by
            intro x hx
            have hqx : q x = delta ⟨x, hx⟩ := congrFun hqeq ⟨x, hx⟩
            rw [hqx]
            simp only [delta]
            split_ifs with h
            · rw [h, one_mul]
            · rw [zero_mul]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hx₀V]
        rw [hcalc, hgx0] at hq0
        exact one_ne_zero hq0
    rw [hdual]
    constructor
    · rintro ⟨g, hg0, hgVc, hortho⟩
      rw [aMinDeg_le_iff hVc_ne]
      exact ⟨g, hgVc, hg0, (f2Inner_ortho_polyLe_iff hd g).mp hortho⟩
    · intro ha
      rw [aMinDeg_le_iff hVc_ne] at ha
      rcases ha with ⟨g, hgVc, hg0, hgdeg⟩
      exact ⟨g, hg0, hgVc, (f2Inner_ortho_polyLe_iff hd g).mpr hgdeg⟩
  have hle_n : aMinDeg Vᶜ ≤ n := aMinDeg_le_dim hVc_ne
  have hreg_le_n : reg V ≤ n := reg_le_dim V
  have h1 : n - reg V ≤ aMinDeg Vᶜ := by
    by_cases hrn : reg V = n
    · rw [hrn, Nat.sub_self]; exact Nat.zero_le _
    · have hrlt : reg V < n := lt_of_le_of_ne hreg_le_n hrn
      have hnot_lt : ¬ hilbertAffine V (reg V) < V.card := by
        rw [hilbertAffine_reg]; exact lt_irrefl _
      rw [hlt_iff (reg V) hrlt] at hnot_lt
      omega
  have h2 : aMinDeg Vᶜ ≤ n - reg V := by
    rcases Nat.eq_zero_or_pos (reg V) with hr0 | hrpos
    · rw [hr0, Nat.sub_zero]
      exact hle_n
    · have hlt : reg V - 1 < reg V := Nat.sub_lt hrpos (by decide)
      have hlt_n : reg V - 1 < n := lt_of_lt_of_le hlt hreg_le_n
      have hhil := hilbertAffine_lt_of_lt_reg hlt
      rw [hlt_iff (reg V - 1) hlt_n] at hhil
      omega
  omega

/-- Inclusion matrix `M(V, ([n] choose ≤ d))` over `𝔽_2` (`ZMod 2`): entry `(x, T)` is `1` iff
`T ⊆ supportBool x` (i.e. `monomialFun (ZMod 2) T x`). -/
def inclusionMatrix {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    Matrix V {T : Finset (Fin n) // T.card ≤ d} (ZMod 2) :=
  Matrix.of fun x T => monomialFun (ZMod 2) T.1 x.1

/-- Entry characterization of `inclusionMatrix`: `inclusionMatrix V d x T = 1` iff `T ⊆ supportBool x`,
else `0`. -/
theorem inclusionMatrix_apply {n : ℕ} (V : Finset (Cube n)) (d : ℕ)
    (x : V) (T : {T : Finset (Fin n) // T.card ≤ d}) :
    inclusionMatrix V d x T = if T.1 ⊆ supportBool x.1 then 1 else 0 := by
  simp only [inclusionMatrix, Matrix.of_apply]
  have hx : x.1 = indicatorVec (supportBool x.1) := (indicatorVec_supportBool x.1).symm
  conv_lhs => rw [hx]
  exact monomialFun_indicatorVec (ZMod 2) T.1 (supportBool x.1)

/-- **`Lemma 3` (`hilbertAffine V d = rank_{𝔽_2} M(V, ([n] choose ≤ d))`):** -/
theorem lemma3_hilbert_eq_rank_inclusion {n : ℕ} (V : Finset (Cube n)) (d : ℕ) :
    hilbertAffine V d = Matrix.rank (inclusionMatrix V d) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  unfold hilbertAffine
  have hsub : (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) V) =
      Submodule.span (ZMod 2) (Set.range (inclusionMatrix V d).col) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨T, hT⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      apply Submodule.subset_span
      refine ⟨⟨T, hT⟩, ?_⟩
      funext x
      rfl
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨T, hT⟩, rfl⟩
      refine Submodule.mem_map.mpr ⟨monomialFun (ZMod 2) T, monomialFun_mem_polyLe (ZMod 2) hT, ?_⟩
      funext x
      rfl
  rw [hsub]

/-- **Repaired `Theorem 4` (Inclusion-Matrix Characterization of Regularity `r : ℕ`):**
A set `C ⊆ Cube n` has `reg C = r` iff `r : ℕ` is the smallest natural number (`r ≥ 0`) such that
`rank_{𝔽_2} M(C, ([n] choose ≤ r)) = |C|`. (Corrects the paper's `"smallest positive integer"`
erratum, which fails for every singleton `|C| = 1` where `reg C = 0`.) -/
theorem thm4_reg_iff_inclusion_rank {n : ℕ} (C : Finset (Cube n)) (r : ℕ) :
    reg C = r ↔ Matrix.rank (inclusionMatrix C r) = C.card ∧
      ∀ k : ℕ, k < r → Matrix.rank (inclusionMatrix C k) < C.card := by
  simp_rw [← lemma3_hilbert_eq_rank_inclusion]
  constructor
  · rintro rfl
    exact ⟨hilbertAffine_reg C, fun k hk => hilbertAffine_lt_of_lt_reg hk⟩
  · rintro ⟨hr, hmin⟩
    apply le_antisymm
    · exact reg_le_iff.mpr hr
    · by_contra hlt
      have hlt' : reg C < r := lt_of_not_ge hlt
      exact (ne_of_lt (hmin (reg C) hlt')) (hilbertAffine_reg C)

/-- Exact positivity boundary for `Theorem 4`: for nonempty `C`, `1 ≤ reg C ↔ 2 ≤ C.card`, so
`r ≥ 1` holds iff `C` is not a singleton. -/
theorem thm4_reg_pos_iff_two_le_card {n : ℕ} {C : Finset (Cube n)} (hC : C.Nonempty) :
    1 ≤ reg C ↔ 2 ≤ C.card := by
  have h0 : hilbertAffine C 0 = 1 := by
    unfold hilbertAffine
    have hpoly0 : PolyLe (ZMod 2) n 0 = Submodule.span (ZMod 2) {(1 : FuncSpace (ZMod 2) n)} := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨⟨T, hT⟩, rfl⟩
        have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
        subst hT0
        exact Submodule.subset_span (by simp [monomialFun_empty])
      · apply Submodule.span_le.mpr
        rintro _ rfl
        exact one_mem_polyLe (ZMod 2) n 0
    have hmap0 : (PolyLe (ZMod 2) n 0).map (resMap (ZMod 2) C) =
        Submodule.span (ZMod 2) {(1 : C → ZMod 2)} := by
      rw [hpoly0, Submodule.map_span, Set.image_singleton]
      ext y
      simp [resMap]
      rfl
    rw [hmap0, finrank_span_singleton]
    intro h10
    rcases hC with ⟨x, hx⟩
    have := congrFun h10 ⟨x, hx⟩
    exact one_ne_zero this
  have hpos := Finset.card_pos.mpr hC
  constructor
  · intro h1
    have hlt : hilbertAffine C 0 < C.card := hilbertAffine_lt_of_lt_reg h1
    omega
  · intro h2
    by_contra h0lt
    have hr0 : reg C = 0 := by omega
    have heq := hilbertAffine_reg C
    rw [hr0, h0] at heq
    omega

/-- Explicit singleton counterexample to the paper's `"positive integer"` wording in `Theorem 4`:
for `C = {x₀} ⊆ Cube n`, `|C| = 1`, `rank_{𝔽_2} M(C, ≤ 0) = 1 = |C|`, and `reg C = 0`. -/
theorem thm4_singleton_counterexample {n : ℕ} (x₀ : Cube n) :
    ({x₀} : Finset (Cube n)).card = 1 ∧
    Matrix.rank (inclusionMatrix ({x₀} : Finset (Cube n)) 0) = 1 ∧
    reg ({x₀} : Finset (Cube n)) = 0 := by
  have hcard : ({x₀} : Finset (Cube n)).card = 1 := Finset.card_singleton x₀
  have hreg : reg ({x₀} : Finset (Cube n)) = 0 := by
    by_contra hne
    have hpos : 1 ≤ reg ({x₀} : Finset (Cube n)) := Nat.pos_of_ne_zero hne
    have h2 := (thm4_reg_pos_iff_two_le_card (Finset.singleton_nonempty x₀)).mp hpos
    omega
  refine ⟨hcard, ?_, hreg⟩
  have h := (thm4_reg_iff_inclusion_rank ({x₀} : Finset (Cube n)) 0).mp hreg
  simpa [hcard] using h.1

/-! ## Section 4: Odd-Sum Upper Bound, Transport, Product Regularity, & `δ`-Versatility -/

/-- Full-row-rank criterion for bounding regularity (`Lemma 14` helper): if every nonempty subset
`T ⊆ V` admits a multilinear monomial `x_α` of degree `≤ D` with odd evaluation sum on `T`, then
`reg V ≤ D`. -/
theorem reg_le_of_exists_odd_sum_monomial {n D : ℕ} (V : Finset (Cube n))
    (hodd : ∀ T : Finset (Cube n), T ⊆ V → T.Nonempty →
      ∃ α : Finset (Fin n), α.card ≤ D ∧ ∑ x ∈ T, monomialFun (ZMod 2) α x = 1) :
    reg V ≤ D := by
  rw [reg_le_iff, lemma3_hilbert_eq_rank_inclusion, Matrix.rank_eq_finrank_span_row]
  have hli : LinearIndependent (ZMod 2) (inclusionMatrix V D).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci0
    let T : Finset (Cube n) := V.filter (fun x => ∃ hx : x ∈ V, c ⟨x, hx⟩ ≠ 0)
    have hTV : T ⊆ V := Finset.filter_subset _ _
    have hTne : T.Nonempty := ⟨i.1, Finset.mem_filter.mpr ⟨i.2, i.2, hci0⟩⟩
    obtain ⟨α, hαD, hsum1⟩ := hodd T hTV hTne
    have hcol0 := congrFun hc ⟨α, hαD⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, inclusionMatrix, Matrix.of_apply,
      smul_eq_mul, Pi.zero_apply] at hcol0
    have hmatch : (∑ x : V, c x * monomialFun (ZMod 2) α x.1) =
        ∑ x ∈ T, monomialFun (ZMod 2) α x := by
      have h1' : (∑ x : V, c x * monomialFun (ZMod 2) α x.1) =
          ∑ x : V, if c x ≠ 0 then monomialFun (ZMod 2) α x.1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with h
        · rcases zmod2_eq_zero_or_one (c x) with h0 | h1
          · exact absurd h0 h
          · rw [h1, one_mul]
        · simp [not_not.mp h]
      rw [h1', ← Finset.sum_filter]
      apply Finset.sum_bij (fun (x : V) _ => x.1)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.2, x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ hEq
        exact Subtype.ext hEq
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyV, ⟨_, hcy⟩⟩
        exact ⟨⟨y, hyV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩, rfl⟩
      · intro _ _; rfl
    rw [hmatch, hsum1] at hcol0
    exact one_ne_zero hcol0
  have hcard_eq := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  dsimp [Set.finrank] at hcard_eq
  rw [Fintype.card_coe] at hcard_eq
  exact hcard_eq

/-- Pull back a Boolean vector along an equivalence `e : Fin m ≃ Fin n`. -/
def reindexCube {m n : ℕ} (e : Fin m ≃ Fin n) (x : Cube n) : Cube m :=
  fun i => x (e i)

/-- `reindexCube e` is a bijection `Cube n ≃ Cube m`. -/
def reindexCubeEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : Cube n ≃ Cube m where
  toFun := reindexCube e
  invFun := reindexCube e.symm
  left_inv x := by funext i; simp [reindexCube]
  right_inv x := by funext i; simp [reindexCube]

/-- Reindexing coordinates preserves `PolyLe` membership and degree. -/
theorem reindexCube_polyLe {m n d : ℕ} (e : Fin m ≃ Fin n) {p : FuncSpace (ZMod 2) m}
    (hp : p ∈ PolyLe (ZMod 2) m d) :
    (fun x : Cube n => p (reindexCube e x)) ∈ PolyLe (ZMod 2) n d := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨T, hT⟩, rfl⟩
    have hEq : (fun y : Cube n => monomialFun (ZMod 2) T (reindexCube e y)) =
        monomialFun (ZMod 2) (T.map e.toEmbedding) := by
      funext y
      simp only [monomialFun, reindexCube, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [hEq]
    exact monomialFun_mem_polyLe (ZMod 2) (by simpa [Finset.card_map] using hT)
  | zero =>
    have h0 : (fun x : Cube n => (0 : FuncSpace (ZMod 2) m) (reindexCube e x)) = 0 := rfl
    rw [h0]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    have hadd : (fun z : Cube n => (x + y) (reindexCube e z)) =
        (fun z => x (reindexCube e z)) + (fun z => y (reindexCube e z)) := rfl
    rw [hadd]
    exact Submodule.add_mem _ ihx ihy
  | smul a x _ ihx =>
    have hsm : (fun z : Cube n => (a • x) (reindexCube e z)) =
        a • (fun z => x (reindexCube e z)) := rfl
    rw [hsm]
    exact Submodule.smul_mem _ a ihx

/-- Regularity is invariant under coordinate bijection `e : Fin m ≃ Fin n`. -/
theorem reg_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (V : Finset (Cube n)) :
    reg (V.image (reindexCube e)) = reg V := by
  apply le_antisymm <;> rw [reg_le_iff_interpolates]
  · intro g
    let g' : FuncSpace (ZMod 2) n := fun y => g (reindexCube e y)
    obtain ⟨p, hp, hpagree⟩ := reg_le_iff_interpolates.mp (le_refl (reg V)) g'
    refine ⟨fun x => p (reindexCube e.symm x), reindexCube_polyLe e.symm hp, ?_⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyV, rfl⟩
    have hinv : reindexCube e.symm (reindexCube e y) = y :=
      (reindexCubeEquiv e).left_inv y
    dsimp only
    rw [hinv, hpagree y hyV]
  · intro g
    let g' : FuncSpace (ZMod 2) m := fun x => g (reindexCube e.symm x)
    obtain ⟨p, hp, hpagree⟩ :=
      reg_le_iff_interpolates.mp (le_refl (reg (V.image (reindexCube e)))) g'
    refine ⟨fun y => p (reindexCube e y), reindexCube_polyLe e hp, ?_⟩
    intro y hy
    have hmem : reindexCube e y ∈ V.image (reindexCube e) := Finset.mem_image_of_mem _ hy
    have hres := hpagree (reindexCube e y) hmem
    have hinv : reindexCube e.symm (reindexCube e y) = y :=
      (reindexCubeEquiv e).left_inv y
    simpa [g', hinv] using hres

/-- Split a Boolean cube `Cube (n₁ + n₂)` into `Cube n₁ × Cube n₂`. -/
def splitCube {n₁ n₂ : ℕ} (x : Cube (n₁ + n₂)) : Cube n₁ × Cube n₂ :=
  (fun i => x (Fin.castAdd n₂ i), fun j => x (Fin.natAdd n₁ j))

/-- Combine `(x₁, x₂) ∈ Cube n₁ × Cube n₂` into `Cube (n₁ + n₂)`. -/
def joinCube {n₁ n₂ : ℕ} (x₁ : Cube n₁) (x₂ : Cube n₂) : Cube (n₁ + n₂) :=
  Fin.addCases x₁ x₂

/-- `joinCube` and `splitCube` are inverses. -/
theorem joinCube_splitCube {n₁ n₂ : ℕ} (x : Cube (n₁ + n₂)) :
    joinCube (splitCube x).1 (splitCube x).2 = x := by
  funext k
  refine Fin.addCases ?_ ?_ k <;> intro i <;> simp [joinCube, splitCube]

/-- `splitCube` of `joinCube` recovers the pair `(x₁, x₂)`. -/
theorem splitCube_joinCube {n₁ n₂ : ℕ} (x₁ : Cube n₁) (x₂ : Cube n₂) :
    splitCube (joinCube x₁ x₂) = (x₁, x₂) := by
  ext i <;> simp [splitCube, joinCube]

/-- Product algebraic set `prodSet V₁ V₂ ⊆ Cube (n₁ + n₂)` corresponding to `V₁ × V₂`. -/
def prodSet {n₁ n₂ : ℕ} (V₁ : Finset (Cube n₁)) (V₂ : Finset (Cube n₂)) :
    Finset (Cube (n₁ + n₂)) :=
  (V₁ ×ˢ V₂).image (fun p => joinCube p.1 p.2)

/-- Lifting a polynomial on `Cube n₁` to `Cube (n₁ + n₂)` preserves `PolyLe` degree. -/
theorem liftLeft_polyLe {n₁ n₂ d : ℕ} {p : FuncSpace (ZMod 2) n₁}
    (hp : p ∈ PolyLe (ZMod 2) n₁ d) :
    (fun x : Cube (n₁ + n₂) => p (splitCube x).1) ∈ PolyLe (ZMod 2) (n₁ + n₂) d := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨T, hT⟩, rfl⟩
    have hEq : (fun y : Cube (n₁ + n₂) => monomialFun (ZMod 2) T (splitCube y).1) =
        monomialFun (ZMod 2) (T.map (Fin.castAddEmb n₂)) := by
      funext y
      simp [monomialFun, splitCube, Finset.prod_map]
    rw [hEq]
    exact monomialFun_mem_polyLe (ZMod 2) (by simpa [Finset.card_map] using hT)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul a _ _ ihx => exact Submodule.smul_mem _ a ihx

/-- Lifting a polynomial on `Cube n₂` to `Cube (n₁ + n₂)` preserves `PolyLe` degree. -/
theorem liftRight_polyLe {n₁ n₂ d : ℕ} {p : FuncSpace (ZMod 2) n₂}
    (hp : p ∈ PolyLe (ZMod 2) n₂ d) :
    (fun x : Cube (n₁ + n₂) => p (splitCube x).2) ∈ PolyLe (ZMod 2) (n₁ + n₂) d := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨T, hT⟩, rfl⟩
    have hEq : (fun y : Cube (n₁ + n₂) => monomialFun (ZMod 2) T (splitCube y).2) =
        monomialFun (ZMod 2) (T.map (Fin.natAddEmb n₁)) := by
      funext y
      simp [monomialFun, splitCube, Finset.prod_map]
    rw [hEq]
    exact monomialFun_mem_polyLe (ZMod 2) (by simpa [Finset.card_map] using hT)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul a _ _ ihx => exact Submodule.smul_mem _ a ihx

/-- Subadditivity of regularity under Cartesian product (`Lemma 14` product step):
`reg (prodSet V₁ V₂) ≤ reg V₁ + reg V₂`. -/
theorem reg_prodSet_le {n₁ n₂ : ℕ} (V₁ : Finset (Cube n₁)) (V₂ : Finset (Cube n₂)) :
    reg (prodSet V₁ V₂) ≤ reg V₁ + reg V₂ := by
  rw [reg_le_iff_interpolates]
  intro g
  have hdelta : ∀ y : Cube n₂, ∃ δ ∈ PolyLe (ZMod 2) n₂ (reg V₂),
      ∀ z ∈ V₂, δ z = if z = y then 1 else 0 :=
    fun y => reg_le_iff_interpolates.mp (le_refl (reg V₂)) (fun z => if z = y then 1 else 0)
  have hslice : ∀ y : Cube n₂, ∃ p ∈ PolyLe (ZMod 2) n₁ (reg V₁),
      ∀ x ∈ V₁, p x = g (joinCube x y) :=
    fun y => reg_le_iff_interpolates.mp (le_refl (reg V₁)) (fun x => g (joinCube x y))
  let interp : FuncSpace (ZMod 2) (n₁ + n₂) :=
    ∑ y ∈ V₂, (fun z => Classical.choose (hslice y) (splitCube z).1) *
      (fun z => Classical.choose (hdelta y) (splitCube z).2)
  refine ⟨interp, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro y _
    exact polyLe_mul_mem (ZMod 2)
      (liftLeft_polyLe (Classical.choose_spec (hslice y)).1)
      (liftRight_polyLe (Classical.choose_spec (hdelta y)).1)
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x₀, y₀⟩, hxy, rfl⟩
    rw [Finset.mem_product] at hxy
    rcases hxy with ⟨hx₀, hy₀⟩
    simp only [interp, Finset.sum_apply, Pi.mul_apply, splitCube_joinCube]
    have hterm : ∀ y ∈ V₂,
        Classical.choose (hslice y) x₀ * Classical.choose (hdelta y) y₀ =
          if y = y₀ then g (joinCube x₀ y₀) else 0 := by
      intro y _
      have hd := (Classical.choose_spec (hdelta y)).2 y₀ hy₀
      by_cases hEq : y = y₀
      · subst hEq
        simp [hd, (Classical.choose_spec (hslice y)).2 x₀ hx₀]
      · have hne' : y₀ ≠ y := Ne.symm hEq
        simp [hd, hEq, hne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hy₀]

/-- `Definition 1` (Versatile total Boolean functions): `f : FuncSpace (ZMod 2) n` is versatile
if every `g` can be written `g = u * f + v` with `deg(u), deg(v) ≤ n / 2`. -/
def IsVersatile {n : ℕ} (f : FuncSpace (ZMod 2) n) : Prop :=
  ∀ g : FuncSpace (ZMod 2) n, ∃ u ∈ PolyLe (ZMod 2) n (n / 2),
    ∃ v ∈ PolyLe (ZMod 2) n (n / 2), ∀ x : Cube n, g x = u x * f x + v x

/-- **`Lemma 4` (Regularity Characterization of Versatility):**
`f` is versatile iff `reg (f⁻¹(0)) ≤ n / 2` and `reg (f⁻¹(1)) ≤ n / 2`
(fixing the paper's `L374` `u = u₀ + v₀, v = u₀` swap). -/
theorem lemma4_versatile_iff_reg {n : ℕ} (f : FuncSpace (ZMod 2) n) :
    IsVersatile f ↔
      reg (Finset.univ.filter (fun x : Cube n => f x = 0)) ≤ n / 2 ∧
      reg (Finset.univ.filter (fun x : Cube n => f x = 1)) ≤ n / 2 := by
  let U₀ := Finset.univ.filter (fun x : Cube n => f x = 0)
  let U₁ := Finset.univ.filter (fun x : Cube n => f x = 1)
  constructor
  · intro hv
    refine ⟨reg_le_iff_interpolates.mpr ?_, reg_le_iff_interpolates.mpr ?_⟩
    · intro g
      obtain ⟨u, _, v, hvdeg, hEq⟩ := hv g
      refine ⟨v, hvdeg, fun x hx => ?_⟩
      have hx0 : f x = 0 := (Finset.mem_filter.mp hx).2
      have hgx := hEq x
      rw [hx0, mul_zero, zero_add] at hgx
      exact hgx.symm
    · intro g
      obtain ⟨u, hudeg, v, hvdeg, hEq⟩ := hv g
      refine ⟨u + v, Submodule.add_mem _ hudeg hvdeg, fun x hx => ?_⟩
      have hx1 : f x = 1 := (Finset.mem_filter.mp hx).2
      have hgx := hEq x
      rw [hx1, mul_one] at hgx
      exact hgx.symm
  · rintro ⟨h0, h1⟩ g
    obtain ⟨u₀, hu₀deg, hu₀⟩ := reg_le_iff_interpolates.mp h0 g
    obtain ⟨v₀, hv₀deg, hv₀⟩ := reg_le_iff_interpolates.mp h1 g
    refine ⟨u₀ + v₀, Submodule.add_mem _ hu₀deg hv₀deg, u₀, hu₀deg, fun x => ?_⟩
    rcases zmod2_eq_zero_or_one (f x) with hx0 | hx1
    · have hmem : x ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
      rw [hx0, mul_zero, zero_add, hu₀ x hmem]
    · have hmem : x ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
      rw [hx1, mul_one, Pi.add_apply]
      calc g x = v₀ x := (hv₀ x hmem).symm
        _ = (u₀ x + u₀ x) + v₀ x := by rw [zmod2_add_self, zero_add]
        _ = u₀ x + v₀ x + u₀ x := by ring

/-- `Definition 2` (`δ`-Versatile functions on a subset `U ⊆ Cube n`):
`reg (U₀) + δ ≤ reg U` and `reg (U₁) + δ ≤ reg U` where `U_b = {x ∈ U | f x = b}`. -/
def IsDeltaVersatile {n : ℕ} (U : Finset (Cube n)) (f : FuncSpace (ZMod 2) n) (δ : ℕ) : Prop :=
  reg (U.filter (fun x => f x = 0)) + δ ≤ reg U ∧
  reg (U.filter (fun x => f x = 1)) + δ ≤ reg U

/-- **`Lemma 6` (Degree Lower Bound from `δ`-Versatility):**
If `f` is `δ`-versatile on `U`, no `g ∈ PolyLe (ZMod 2) n d` with `d < δ` agrees with `f`
everywhere on `U`. -/
theorem lemma6_versatile_no_low_deg {n δ d : ℕ} {U : Finset (Cube n)} {f : FuncSpace (ZMod 2) n}
    (hv : IsDeltaVersatile U f δ) (hd : d < δ)
    (g : FuncSpace (ZMod 2) n) (hg : g ∈ PolyLe (ZMod 2) n d) :
    ¬ ∀ x ∈ U, g x = f x := by
  intro hagree
  have h1 : 1 ≤ reg U := by
    have := hv.1
    omega
  have hlt : reg U - 1 < reg U := by omega
  obtain ⟨h, hh⟩ := exists_not_interpolated_of_lt_reg hlt
  have h0le : reg (U.filter (fun x => f x = 0)) ≤ reg U - δ := by
    have := hv.1; omega
  have h1le : reg (U.filter (fun x => f x = 1)) ≤ reg U - δ := by
    have := hv.2; omega
  obtain ⟨u, hudeg, hu⟩ := reg_le_iff_interpolates.mp h0le h
  obtain ⟨v, hvdeg, hv'⟩ := reg_le_iff_interpolates.mp h1le h
  let q : FuncSpace (ZMod 2) n := u * (g + 1) + v * g
  have hqdeg : q ∈ PolyLe (ZMod 2) n (reg U - δ + d) := by
    apply Submodule.add_mem
    · apply polyLe_mul_mem (ZMod 2) hudeg
      exact Submodule.add_mem _ hg (one_mem_polyLe (ZMod 2) n d)
    · exact polyLe_mul_mem (ZMod 2) hvdeg hg
  have hqdeg' : q ∈ PolyLe (ZMod 2) n (reg U - 1) := by
    have hle' : reg U - δ + d ≤ reg U - 1 := by
      have := hv.1; omega
    exact polyLe_mono (ZMod 2) hle' hqdeg
  obtain ⟨x, hxU, hneq⟩ := hh q hqdeg'
  apply hneq
  have hfx := hagree x hxU
  simp only [q, Pi.add_apply, Pi.mul_apply, Pi.one_apply, hfx]
  rcases zmod2_eq_zero_or_one (f x) with hx0 | hx1
  · have hm : x ∈ U.filter (fun y => f y = 0) := Finset.mem_filter.mpr ⟨hxU, hx0⟩
    rw [hx0, zero_add, mul_one, mul_zero, add_zero, hu x hm]
  · have hm : x ∈ U.filter (fun y => f y = 1) := Finset.mem_filter.mpr ⟨hxU, hx1⟩
    rw [hx1, zmod2_add_self, mul_zero, zero_add, mul_one, hv' x hm]

/-- `MvPolynomial` version of `Lemma 6`: no `g : MvPolynomial (Fin n) (ZMod 2)` with
`g.totalDegree < δ` agrees with `f` everywhere on `U`. -/
theorem lemma6_versatile_no_low_deg_mvPoly {n δ : ℕ} {U : Finset (Cube n)}
    {f : FuncSpace (ZMod 2) n} (hv : IsDeltaVersatile U f δ)
    (g : MvPolynomial (Fin n) (ZMod 2)) (hd : g.totalDegree < δ) :
    ¬ ∀ x ∈ U, mvEvalBool g x = f x :=
  lemma6_versatile_no_low_deg hv hd (mvEvalBool g) (mvEvalBool_mem_polyLe g)

/-- Indicator function `indFun U x = if x ∈ U then 1 else 0` (`r_U` in the paper). -/
def indFun {n : ℕ} (U : Finset (Cube n)) : FuncSpace (ZMod 2) n :=
  fun x => if x ∈ U then 1 else 0

/-- `indFun U` vanishes on `Uᶜ`. -/
theorem indFun_mem_vanishingIdeal_compl {n : ℕ} (U : Finset (Cube n)) :
    indFun U ∈ vanishingIdeal Uᶜ :=
  fun x hx => by simp [indFun, Finset.mem_compl.mp hx]

/-- `indFun U ≠ 0` iff `U.Nonempty`. -/
theorem indFun_ne_zero_iff {n : ℕ} (U : Finset (Cube n)) :
    indFun U ≠ 0 ↔ U.Nonempty := by
  constructor
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext x
    simp [indFun, hemp]
  · rintro ⟨x, hx⟩ h0
    have := congrFun h0 x
    simp [indFun, hx] at this

/-- Critical algebraic set: `U` is nonempty and `a(Uᶜ) = deg(r_U)` (equivalently
`mldeg (indFun U) + reg U = n`). -/
def IsCritical {n : ℕ} (U : Finset (Cube n)) : Prop :=
  U.Nonempty ∧ aMinDeg Uᶜ = mldeg (indFun U)

/-- Alternative characterization of `IsCritical U`: `U.Nonempty ∧ mldeg (indFun U) + reg U = n`. -/
theorem isCritical_iff_mldeg_add_reg {n : ℕ} (U : Finset (Cube n)) :
    IsCritical U ↔ U.Nonempty ∧ mldeg (indFun U) + reg U = n := by
  constructor
  · rintro ⟨hU, ha⟩
    refine ⟨hU, ?_⟩
    rw [← ha]
    exact lemma2_a_add_reg_eq hU
  · rintro ⟨hU, hsum⟩
    refine ⟨hU, ?_⟩
    have h2 := lemma2_a_add_reg_eq hU
    omega

/-- **`Lemma 7` (One-Sided Vanishing Rigidity on Critical Sets):**
If `U` is critical and `f` is `δ`-versatile on `U`, then any `q ∈ PolyLe (ZMod 2) n d` with
`d < δ` vanishes on `U₀` iff it vanishes on `U₁`. -/
theorem lemma7_versatile_one_sided_vanish {n δ d : ℕ} {U : Finset (Cube n)}
    {f : FuncSpace (ZMod 2) n} (hcrit : IsCritical U) (hv : IsDeltaVersatile U f δ)
    (hd : d < δ) {q : FuncSpace (ZMod 2) n} (hq : q ∈ PolyLe (ZMod 2) n d) :
    q ∈ vanishingIdeal (U.filter (fun x => f x = 0)) ↔
      q ∈ vanishingIdeal (U.filter (fun x => f x = 1)) := by
  have hhalf : ∀ b₀ b₁ : ZMod 2, b₀ ≠ b₁ →
      reg (U.filter (fun x => f x = b₁)) + δ ≤ reg U →
      q ∈ vanishingIdeal (U.filter (fun x => f x = b₀)) →
      q ∈ vanishingIdeal (U.filter (fun x => f x = b₁)) := by
    intro b₀ b₁ hne hreg1 hq0 x hx1
    by_contra hqx
    have hqx1 : q x = 1 := by
      rcases zmod2_eq_zero_or_one (q x) with h0 | h1
      · exact absurd h0 hqx
      · exact h1
    let Y : Finset (Cube n) := U.filter (fun y => q y = 1)
    have hxU : x ∈ U := (Finset.mem_filter.mp hx1).1
    have hYne : Y.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxU, hqx1⟩⟩
    have hYU1 : Y ⊆ U.filter (fun y => f y = b₁) := by
      intro y hy
      have hyU := (Finset.mem_filter.mp hy).1
      have hqy : q y = 1 := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨hyU, ?_⟩
      rcases zmod2_eq_zero_or_one (f y) with hf0 | hf1
      · rcases zmod2_eq_zero_or_one b₀ with hb0 | hb0 <;>
          rcases zmod2_eq_zero_or_one b₁ with hb1 | hb1
        · exact absurd (hb0.trans hb1.symm) hne
        · have hy0 : y ∈ U.filter (fun z => f z = b₀) :=
            Finset.mem_filter.mpr ⟨hyU, hf0.trans hb0.symm⟩
          have := hq0 y hy0
          rw [hqy] at this
          exact absurd this one_ne_zero
        · exact hf0.trans hb1.symm
        · exact absurd (hb0.trans hb1.symm) hne
      · rcases zmod2_eq_zero_or_one b₀ with hb0 | hb0 <;>
          rcases zmod2_eq_zero_or_one b₁ with hb1 | hb1
        · exact absurd (hb0.trans hb1.symm) hne
        · exact hf1.trans hb1.symm
        · have hy0 : y ∈ U.filter (fun z => f z = b₀) :=
            Finset.mem_filter.mpr ⟨hyU, hf1.trans hb0.symm⟩
          have := hq0 y hy0
          rw [hqy] at this
          exact absurd this one_ne_zero
        · exact absurd (hb0.trans hb1.symm) hne
    let t : FuncSpace (ZMod 2) n := indFun U * q
    have ht_Y : t = indFun Y := by
      funext y
      simp only [t, Pi.mul_apply, indFun, Y, Finset.mem_filter]
      by_cases hyU : y ∈ U <;> by_cases hqy : q y = 1
      · simp [hyU, hqy]
      · have hqy0 : q y = 0 := by
          rcases zmod2_eq_zero_or_one (q y) with h0 | h1
          · exact h0
          · exact absurd h1 hqy
        simp [hyU, hqy0]
      · simp [hyU]
      · simp [hyU]
    have haY : aMinDeg Yᶜ ≤ mldeg (indFun U) + d := by
      have ht_van : t ∈ vanishingIdeal Yᶜ := by
        rw [ht_Y]; exact indFun_mem_vanishingIdeal_compl Y
      have ht_ne : t ≠ 0 := by
        rw [ht_Y, indFun_ne_zero_iff]; exact hYne
      calc aMinDeg Yᶜ ≤ mldeg t := aMinDeg_le_mldeg ht_van ht_ne
        _ ≤ mldeg (indFun U) + mldeg q := mldeg_mul_le _ _
        _ ≤ mldeg (indFun U) + d := Nat.add_le_add_left ((mem_polyLe_iff_mldeg_le q).mp hq) _
    have h2Y := lemma2_a_add_reg_eq hYne
    have h2U := (isCritical_iff_mldeg_add_reg U).mp hcrit
    have hregY_le : reg Y ≤ reg (U.filter (fun y => f y = b₁)) := reg_mono hYU1
    omega
  exact ⟨hhalf 0 1 zero_ne_one hv.2, hhalf 1 0 one_ne_zero hv.1⟩

/-- `MvPolynomial` version of `Lemma 7`. -/
theorem lemma7_versatile_one_sided_vanish_mvPoly {n δ : ℕ} {U : Finset (Cube n)}
    {f : FuncSpace (ZMod 2) n} (hcrit : IsCritical U) (hv : IsDeltaVersatile U f δ)
    (q : MvPolynomial (Fin n) (ZMod 2)) (hd : q.totalDegree < δ) :
    mvEvalBool q ∈ vanishingIdeal (U.filter (fun x => f x = 0)) ↔
      mvEvalBool q ∈ vanishingIdeal (U.filter (fun x => f x = 1)) :=
  lemma7_versatile_one_sided_vanish hcrit hv hd (mvEvalBool_mem_polyLe q)

/-- **`Lemma 8` (Standard Monomial Invariance on Intersections with Low-Degree Unions):**
If `U` is critical, `f` is `δ`-versatile on `U`, `d < δ`, and `g₁, ..., g_k` satisfy `deg(g_i) < d`,
letting `G = ⋃ i, {x | g_i x = 0}`, we have `SM (U ∩ G, j) = SM (U₀ ∩ G, j) = SM (U₁ ∩ G, j)`
for all `j ≤ δ - d`. -/
theorem lemma8_versatile_inter_union_sm_eq {n δ d j k : ℕ} {U : Finset (Cube n)}
    {f : FuncSpace (ZMod 2) n} (hcrit : IsCritical U) (hv : IsDeltaVersatile U f δ)
    (hd : d < δ) (g : Fin k → FuncSpace (ZMod 2) n)
    (hg : ∀ i : Fin k, ∃ di < d, g i ∈ PolyLe (ZMod 2) n di) (hj : j ≤ δ - d) :
    let G : Finset (Cube n) := Finset.univ.filter (fun x => ∃ i : Fin k, g i x = 0)
    let U₀ := U.filter (fun x => f x = 0)
    let U₁ := U.filter (fun x => f x = 1)
    SM_deg (U ∩ G) j = SM_deg (U₀ ∩ G) j ∧ SM_deg (U ∩ G) j = SM_deg (U₁ ∩ G) j := by
  classical
  intro G U₀ U₁
  have hsub_side : ∀ (b₀ b₁ : ZMod 2), b₀ ≠ b₁ →
      reg (U.filter (fun x => f x = b₁)) + δ ≤ reg U →
      SM_deg (U ∩ G) j = SM_deg ((U.filter (fun x => f x = b₀)) ∩ G) j := by
    intro b₀ b₁ hne hreg1
    let Ub₀ := U.filter (fun x => f x = b₀)
    let Ub₁ := U.filter (fun x => f x = b₁)
    have hUb₀_sub : Ub₀ ∩ G ⊆ U ∩ G := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1,
        (Finset.mem_inter.mp hx).2⟩
    have hsm_sub : SM_deg (Ub₀ ∩ G) j ⊆ SM_deg (U ∩ G) j :=
      Finset.filter_subset_filter _ (lemma1_SM_mono hUb₀_sub)
    apply Finset.Subset.antisymm _ hsm_sub
    intro T hT
    simp only [SM_deg, Finset.mem_filter] at hT ⊢
    refine ⟨?_, hT.2⟩
    by_contra hnot_sm
    have hT_lm : T ∈ LM (Ub₀ ∩ G) := by
      simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hnot_sm
      exact not_not.mp hnot_sm
    simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hT_lm
    rcases hT_lm with ⟨q, hqUb₀, hq0, hlm_q⟩
    have hqdeg : mldeg q = j := by rw [← card_lm_eq_mldeg, hlm_q, hT.2]
    have hq_not_UG : q ∉ vanishingIdeal (U ∩ G) := by
      intro hqUG
      have hT_lmU : T ∈ LM (U ∩ G) := by
        simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨q, hqUG, hq0, hlm_q⟩
      have hsm := hT.1
      simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hsm
      exact hsm hT_lmU
    have hq_not_Ub₁G : q ∉ vanishingIdeal (Ub₁ ∩ G) := by
      intro hqUb₁
      apply hq_not_UG
      intro x hx
      rw [Finset.mem_inter] at hx
      rcases zmod2_eq_zero_or_one (f x) with hf0 | hf1
      · rcases zmod2_eq_zero_or_one b₀ with hb0 | hb0 <;>
          rcases zmod2_eq_zero_or_one b₁ with hb1 | hb1
        · exact absurd (hb0.trans hb1.symm) hne
        · exact hqUb₀ x (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1, hf0.trans hb0.symm⟩, hx.2⟩)
        · exact hqUb₁ x (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1, hf0.trans hb1.symm⟩, hx.2⟩)
        · exact absurd (hb0.trans hb1.symm) hne
      · rcases zmod2_eq_zero_or_one b₀ with hb0 | hb0 <;>
          rcases zmod2_eq_zero_or_one b₁ with hb1 | hb1
        · exact absurd (hb0.trans hb1.symm) hne
        · exact hqUb₁ x (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1, hf1.trans hb1.symm⟩, hx.2⟩)
        · exact hqUb₀ x (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1, hf1.trans hb0.symm⟩, hx.2⟩)
        · exact absurd (hb0.trans hb1.symm) hne
    have hex_i : ∃ x ∈ Ub₁, ∃ i : Fin k, g i x = 0 ∧ q x ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hq_not_Ub₁G
      intro x hx
      rw [Finset.mem_inter] at hx
      rcases (Finset.mem_filter.mp hx.2).2 with ⟨i, hgi⟩
      by_contra hqx
      exact hqx (hnone x hx.1 i hgi)
    rcases hex_i with ⟨x₀, hx₀Ub₁, i, hgi0, hqx₀⟩
    have hqx₀1 : q x₀ = 1 := by
      rcases zmod2_eq_zero_or_one (q x₀) with h0 | h1
      · exact absurd h0 hqx₀
      · exact h1
    let Y : Finset (Cube n) := U.filter (fun y => q y = 1 ∧ g i y = 0)
    have hx₀U : x₀ ∈ U := (Finset.mem_filter.mp hx₀Ub₁).1
    have hYne : Y.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀U, hqx₀1, hgi0⟩⟩
    have hY_sub : Y ⊆ Ub₁ := by
      intro y hy
      have hyU := (Finset.mem_filter.mp hy).1
      have hqy := (Finset.mem_filter.mp hy).2.1
      have hgiy := (Finset.mem_filter.mp hy).2.2
      refine Finset.mem_filter.mpr ⟨hyU, ?_⟩
      by_contra hfb₁
      have hfb₀ : f y = b₀ := by
        rcases zmod2_eq_zero_or_one (f y) with h0 | h1 <;>
          rcases zmod2_eq_zero_or_one b₀ with hb0 | hb0 <;>
          rcases zmod2_eq_zero_or_one b₁ with hb1 | hb1 <;>
          simp_all
      have hyG : y ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨i, hgiy⟩⟩
      have hyUb₀G : y ∈ Ub₀ ∩ G := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hyU, hfb₀⟩, hyG⟩
      have hq0y := hqUb₀ y hyUb₀G
      rw [hqy] at hq0y
      exact one_ne_zero hq0y
    let t : FuncSpace (ZMod 2) n := indFun U * q * (g i + 1)
    have ht_Y : t = indFun Y := by
      funext y
      simp only [t, Pi.mul_apply, Pi.add_apply, Pi.one_apply, indFun, Y, Finset.mem_filter]
      by_cases hyU : y ∈ U <;> by_cases hqy : q y = 1 <;> by_cases hgiy : g i y = 0
      · simp [hyU, hqy, hgiy]
      · have hg1 : g i y = 1 := by
          rcases zmod2_eq_zero_or_one (g i y) with h0 | h1
          · exact absurd h0 hgiy
          · exact h1
        simp [hyU, hqy, hg1, zmod2_add_self]
      · have hq0y : q y = 0 := by
          rcases zmod2_eq_zero_or_one (q y) with h0 | h1
          · exact h0
          · exact absurd h1 hqy
        simp [hyU, hq0y]
      · have hq0y : q y = 0 := by
          rcases zmod2_eq_zero_or_one (q y) with h0 | h1
          · exact h0
          · exact absurd h1 hqy
        simp [hyU, hq0y]
      · simp [hyU]
      · simp [hyU]
      · simp [hyU]
      · simp [hyU]
    rcases hg i with ⟨di, hdi, hgi_poly⟩
    have hgi1_deg : mldeg (g i + 1) ≤ di := by
      rw [← mem_polyLe_iff_mldeg_le]
      exact Submodule.add_mem _ hgi_poly (one_mem_polyLe (ZMod 2) n di)
    have ht_deg : mldeg t ≤ mldeg (indFun U) + j + di := by
      calc mldeg t = mldeg ((indFun U * q) * (g i + 1)) := rfl
        _ ≤ mldeg (indFun U * q) + mldeg (g i + 1) := mldeg_mul_le _ _
        _ ≤ (mldeg (indFun U) + mldeg q) + mldeg (g i + 1) :=
            Nat.add_le_add_right (mldeg_mul_le _ _) _
        _ ≤ (mldeg (indFun U) + j) + di :=
            Nat.add_le_add (Nat.add_le_add_left (le_of_eq hqdeg) _) hgi1_deg
    have haY : aMinDeg Yᶜ ≤ mldeg (indFun U) + j + di := by
      have ht_van : t ∈ vanishingIdeal Yᶜ := by
        rw [ht_Y]; exact indFun_mem_vanishingIdeal_compl Y
      have ht_ne : t ≠ 0 := by
        rw [ht_Y, indFun_ne_zero_iff]; exact hYne
      exact le_trans (aMinDeg_le_mldeg ht_van ht_ne) ht_deg
    have h2Y := lemma2_a_add_reg_eq hYne
    have h2U := (isCritical_iff_mldeg_add_reg U).mp hcrit
    have hregY := reg_mono hY_sub
    have hreg1' : reg Ub₁ + δ ≤ reg U := hreg1
    omega
  exact ⟨hsub_side 0 1 zero_ne_one hv.2, hsub_side 1 0 one_ne_zero hv.1⟩

end PNP.Remscrim16HilbertRegCore
