/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Symmetric Boolean Functions, Paturi Jump Complexity, and Minsky–Papert Symmetrization

This module establishes the Boolean-cube and polynomial foundation for Ramamohan Paturi's
characterization of the approximate polynomial degree of symmetric Boolean functions
(*STOC 1992*, pp. 468–474, `doi:10.1145/129712.129758`):

1. **Symmetric Boolean Functions (`IsSymmetric`, `evalSym`, `symProfile`):**
   - Represents `n`-bit Boolean inputs `x : Fin n → Bool` with Hamming weight
     `hammingWeight x` and `{0, 1}`-valued real embedding `boolVec x`.
   - Proves permutation invariance of Hamming weight (`hammingWeight_comp_perm`) and the
     canonical profile bijection (`isSymmetric_iff_exists_evalSym`, `evalSym_symProfile`).
   - Defines standard symmetric Boolean functions (`orBoolFn`, `andBoolFn`,
     `thresholdBoolFn`, `exactBoolFn`, `majorityBoolFn`, `parityBoolFn`).
2. **Paturi Jump Complexity (`jumpRadius`, `paturiGamma`):**
   - Formalizes Paturi's jump distance from the endpoints `m(f) = jumpRadius g n`
     (maximum over jumping indices `k < n` of `min (k + 1) (n - k)`) and Paturi's
     jump distance from the midpoint `Γ(f) = paturiGamma g n` (minimum of `|2k - n + 1|`).
   - Proves the exact identity `2 * jumpRadius g n + paturiGamma g n = n + 1` for every
     non-constant profile, constancy on the middle band `[m, n - m]`, and exact values
     on all benchmark families.
3. **Minsky–Papert (1969) Exact Symmetrization (`minsky_papert_symmetrization`):**
   - Multilinearizes any `MvPolynomial (Fin n) ℝ` on `{0, 1}^n` without increasing total
     degree (`multilinearize_eval_boolVec`, `multilinearize_totalDegree_le`).
   - Averages over `Equiv.Perm (Fin n)` to extract an explicit univariate polynomial
     `symmetrizeUni p` of degree at most `p.totalDegree` matching the symmetrized
     polynomial at every `x : Fin n → Bool` (`minsky_papert_symmetrization`).
   - Proves the converse lifting (`univariate_to_sym_multivariate_approx`) and exact
     equality `approxDeg (evalSym g) ε = univariateApproxDeg g n ε`
     (`approxDeg_eq_univariateApproxDeg`).
4. **Exact Degree `n` & PTF Sign-Degree Definitions:**
   - Proves the `n`-th forward-difference vanishing lemma (`forwardDiff_poly_zero`) and
     uses it uniformly to prove `exactDeg = n` for `OR_n`, `AND_n`, `Th^n_k` (`1 ≤ k ≤ n`),
     `EXACT_k^n` (`k ≤ n`), and `PARITY_n` (`1 ≤ n`).
   - Defines sign-representing (threshold) degree `ptfDeg` and proves `ptfDeg ≤ 1` for
     `Th^n_k` and `ptfDeg ≤ 2` for `EXACT_k^n`.
-/

namespace PNP.PaturiSymApprox

open scoped BigOperators
open Finset

/-! ## Section 1: Boolean Cube, Hamming Weight, and Symmetric Functions -/

/-- Embedding of a Boolean vector `x : Fin n → Bool` into `{0, 1}^n ⊆ ℝ^n`. -/
def boolVec {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

/-- Every coordinate of `boolVec x` is `0` or `1`. -/
theorem boolVec_eq_zero_or_one {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    boolVec x i = 0 ∨ boolVec x i = 1 := by
  unfold boolVec
  cases x i <;> simp

/-- A power `k ≥ 1` of a `{0, 1}`-coordinate equals the coordinate itself. -/
theorem boolVec_pow_succ {n : ℕ} (x : Fin n → Bool) (i : Fin n) (k : ℕ) :
    (boolVec x i) ^ (k + 1) = boolVec x i := by
  rcases boolVec_eq_zero_or_one x i with h | h <;> simp [h]

/-- Hamming weight `|x|` of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- Hamming weight never exceeds the dimension `n`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Sum of `{0, 1}`-coordinates of `boolVec x` equals `hammingWeight x`. -/
theorem sum_boolVec {n : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, boolVec x i = (hammingWeight x : ℝ) := by
  unfold boolVec hammingWeight
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]

/-- Permuting coordinates preserves `hammingWeight`. -/
theorem hammingWeight_comp_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    hammingWeight (x ∘ π) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi
  · intro i₁ _ i₂ _ h
    exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, by simp⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] using hj

/-- Canonical weight-`k` Boolean word with `true` on the first `k` coordinates. -/
def stdWord (n k : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < k)

/-- The Hamming weight of `stdWord n k` equals `min k n`. -/
theorem hammingWeight_stdWord (n k : ℕ) : hammingWeight (stdWord n k) = min k n := by
  unfold hammingWeight stdWord
  have hsub : (Finset.univ.filter fun i : Fin n => decide (i.val < k) = true) =
      (Finset.range (min k n)).attach.image
        (fun m => ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) (Nat.min_le_right k n)⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi
      exact ⟨i.val, lt_min hi i.isLt, Fin.ext rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact (lt_min_iff.mp hm).1
  rw [hsub, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (Fin.ext_iff.mp hab)

/-- For `k ≤ n`, `stdWord n k` has exact Hamming weight `k`. -/
theorem hammingWeight_stdWord_of_le {n k : ℕ} (hk : k ≤ n) :
    hammingWeight (stdWord n k) = k := by
  rw [hammingWeight_stdWord, min_eq_left hk]

/-- Every Boolean word `x` is a coordinate permutation of `stdWord n (hammingWeight x)`. -/
theorem exists_perm_stdWord {n : ℕ} (x : Fin n → Bool) :
    ∃ π : Equiv.Perm (Fin n), x ∘ π = stdWord n (hammingWeight x) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  let T : Finset (Fin n) := Finset.univ.filter fun i => stdWord n (hammingWeight x) i = true
  have hST : S.card = T.card := by
    change hammingWeight x = hammingWeight (stdWord n (hammingWeight x))
    rw [hammingWeight_stdWord_of_le (hammingWeight_le x)]
  have hSTc : Sᶜ.card = Tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hST]
  let e₁ : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ S} := Finset.equivOfCardEq hST.symm
  let e₂ : {i : Fin n // i ∈ Tᶜ} ≃ {i : Fin n // i ∈ Sᶜ} := Finset.equivOfCardEq hSTc.symm
  let splitT : Fin n ≃ {i : Fin n // i ∈ T} ⊕ {i : Fin n // i ∈ Tᶜ} :=
    { toFun := fun i => if h : i ∈ T then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, by simp [h]⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun i => by by_cases h : i ∈ T <;> simp [h]
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [ha]
        · have hb' : b ∉ T := by simpa using hb
          simp [hb'] }
  let splitS : Fin n ≃ {i : Fin n // i ∈ S} ⊕ {i : Fin n // i ∈ Sᶜ} :=
    { toFun := fun i => if h : i ∈ S then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, by simp [h]⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [ha]
        · have hb' : b ∉ S := by simpa using hb
          simp [hb'] }
  let π : Equiv.Perm (Fin n) := (splitT.trans (Equiv.sumCongr e₁ e₂)).trans splitS.symm
  refine ⟨π, funext fun i => ?_⟩
  simp only [Function.comp_apply, π, Equiv.trans_apply, Equiv.sumCongr_apply]
  by_cases hi : i ∈ T
  · have hmemS : (e₁ ⟨i, hi⟩).1 ∈ S := (e₁ ⟨i, hi⟩).2
    have hxi : x (e₁ ⟨i, hi⟩).1 = true := (Finset.mem_filter.mp hmemS).2
    have hti : stdWord n (hammingWeight x) i = true := (Finset.mem_filter.mp hi).2
    simp only [splitT, splitS, hi, ↓reduceDIte, Equiv.coe_fn_symm_mk, Sum.map_inl,
      Equiv.coe_fn_mk, hti]
    exact hxi
  · have hic : i ∈ Tᶜ := by simpa using hi
    have hmemSc : (e₂ ⟨i, hic⟩).1 ∈ Sᶜ := (e₂ ⟨i, hic⟩).2
    have hnotS : (e₂ ⟨i, hic⟩).1 ∉ S := by simpa [S] using hmemSc
    have hxi : x (e₂ ⟨i, hic⟩).1 = false := by
      rw [Bool.eq_false_iff]
      intro ht
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    have hti : stdWord n (hammingWeight x) i = false := by
      rw [Bool.eq_false_iff]
      intro ht
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    simp only [splitT, splitS, hi, ↓reduceDIte, Equiv.coe_fn_symm_mk, Sum.map_inr,
      Equiv.coe_fn_mk, hti]
    exact hxi

/-- A Boolean function `f : (Fin n → Bool) → Bool` is symmetric if it is invariant under
all coordinate permutations `π : Equiv.Perm (Fin n)`. -/
def IsSymmetric {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Bool), f (x ∘ π) = f x

/-- Evaluation of a univariate Hamming-weight profile `g : ℕ → Bool` on `Fin n → Bool`. -/
def evalSym {n : ℕ} (g : ℕ → Bool) (x : Fin n → Bool) : Bool :=
  g (hammingWeight x)

/-- Canonical Hamming-weight profile extracted from a Boolean function `f`. -/
def symProfile {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Bool :=
  f (stdWord n k)

/-- Every `evalSym g` function is symmetric. -/
theorem evalSym_isSymmetric {n : ℕ} (g : ℕ → Bool) : IsSymmetric (evalSym g (n := n)) := by
  intro π x
  simp only [evalSym, hammingWeight_comp_perm]

/-- A symmetric Boolean function agrees everywhere with `evalSym (symProfile f)`. -/
theorem evalSym_symProfile {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsSymmetric f) :
    ∀ x : Fin n → Bool, f x = evalSym (symProfile f) x := by
  intro x
  obtain ⟨π, hπ⟩ := exists_perm_stdWord x
  calc
    f x = f (x ∘ π) := (hf π x).symm
    _ = f (stdWord n (hammingWeight x)) := by rw [hπ]
    _ = evalSym (symProfile f) x := rfl

/-- Characterization of symmetry: `f` is symmetric iff `f = evalSym g` for some `g`. -/
theorem isSymmetric_iff_exists_evalSym {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSymmetric f ↔ ∃ g : ℕ → Bool, ∀ x : Fin n → Bool, f x = evalSym g x :=
  ⟨fun hf => ⟨symProfile f, evalSym_symProfile hf⟩, fun ⟨g, hg⟩ π x => by
    rw [hg, hg, evalSym, evalSym, hammingWeight_comp_perm]⟩

/-- Symmetric `OR_n` profile (`0 < k`). -/
def orProfile : ℕ → Bool := fun k => decide (0 < k)

/-- Symmetric `AND_n` profile (`n ≤ k`). -/
def andProfile (n : ℕ) : ℕ → Bool := fun k => decide (n ≤ k)

/-- Symmetric `Th^n_t` threshold profile (`t ≤ k`). -/
def thresholdProfile (t : ℕ) : ℕ → Bool := fun k => decide (t ≤ k)

/-- Symmetric `EXACT_t^n` profile (`k = t`). -/
def exactProfile (t : ℕ) : ℕ → Bool := fun k => decide (k = t)

/-- Symmetric `MAJ_n` profile (`n / 2 < k`). -/
def majorityProfile (n : ℕ) : ℕ → Bool := fun k => decide (n / 2 < k)

/-- Symmetric `PARITY_n` profile (`k % 2 = 1`). -/
def parityProfile : ℕ → Bool := fun k => decide (k % 2 = 1)

/-- Boolean-cube `OR_n` function. -/
def orBoolFn (n : ℕ) : (Fin n → Bool) → Bool := evalSym orProfile

/-- Boolean-cube `AND_n` function. -/
def andBoolFn (n : ℕ) : (Fin n → Bool) → Bool := evalSym (andProfile n)

/-- Boolean-cube `Th^n_t` threshold function. -/
def thresholdBoolFn (n t : ℕ) : (Fin n → Bool) → Bool := evalSym (thresholdProfile t)

/-- Boolean-cube `EXACT_t^n` function. -/
def exactBoolFn (n t : ℕ) : (Fin n → Bool) → Bool := evalSym (exactProfile t)

/-- Boolean-cube `MAJ_n` function. -/
def majorityBoolFn (n : ℕ) : (Fin n → Bool) → Bool := evalSym (majorityProfile n)

/-- Boolean-cube `PARITY_n` function. -/
def parityBoolFn (n : ℕ) : (Fin n → Bool) → Bool := evalSym parityProfile

/-- Pointwise evaluation of `orBoolFn`. -/
theorem orBoolFn_eq_any {n : ℕ} (x : Fin n → Bool) :
    orBoolFn n x = decide (∃ i : Fin n, x i = true) := by
  unfold orBoolFn evalSym orProfile hammingWeight
  rw [decide_eq_decide, Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [Finset.mem_univ, true_and]

/-- Pointwise evaluation of `andBoolFn`. -/
theorem andBoolFn_eq_all {n : ℕ} (x : Fin n → Bool) :
    andBoolFn n x = decide (∀ i : Fin n, x i = true) := by
  unfold andBoolFn evalSym andProfile hammingWeight
  have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  rw [decide_eq_decide]
  constructor <;> intro h
  · have heq : (Finset.univ.filter fun i : Fin n => x i = true).card =
        (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.le_antisymm hle h
    have hsub := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) heq.symm.le
    intro i
    have hi : i ∈ Finset.univ.filter fun j : Fin n => x j = true := by
      rw [hsub]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · have hfilt : (Finset.univ.filter fun i : Fin n => x i = true) = Finset.univ := by
      ext i
      simp [h i]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Paturi Jump Complexity `m(f)` and `Γ(f)` -/

/-- A profile `g` has a jump at index `k < n` if `g k ≠ g (k + 1)`. -/
def HasJump (g : ℕ → Bool) (n k : ℕ) : Prop :=
  k < n ∧ g k ≠ g (k + 1)

/-- Endpoint distance `min (k + 1) (n - k)` of a jump between `k` and `k + 1`. -/
def jumpMargin (n k : ℕ) : ℕ :=
  min (k + 1) (n - k)

/-- Paturi's `m(f)` jump radius: maximum over jumping indices `k < n` of `min (k + 1) (n - k)`,
or `0` when `g` is constant on `{0, ..., n}`. -/
def jumpRadius (g : ℕ → Bool) (n : ℕ) : ℕ :=
  (Finset.range n).sup fun k => if g k != g (k + 1) then jumpMargin n k else 0

/-- Paturi's `Γ(f)` midpoint distance: minimum over jumping indices `k < n` of `|2k - n + 1|`,
or `n + 1` when `g` is constant on `{0, ..., n}`. -/
def paturiGamma (g : ℕ → Bool) (n : ℕ) : ℕ :=
  (Finset.range n).fold min (n + 1)
    fun k => if g k != g (k + 1) then Int.natAbs (2 * (k : ℤ) - n + 1) else n + 1

/-- Exact arithmetic identity tying `jumpMargin n k` to `|2k - n + 1|`. -/
theorem two_mul_jumpMargin_add {n k : ℕ} (hk : k < n) :
    2 * jumpMargin n k + Int.natAbs (2 * (k : ℤ) - n + 1) = n + 1 := by
  unfold jumpMargin
  omega

/-- `jumpMargin n k` is at least `1` and at most `(n + 1) / 2` for `k < n`. -/
theorem jumpMargin_bounds {n k : ℕ} (hk : k < n) :
    1 ≤ jumpMargin n k ∧ jumpMargin n k ≤ (n + 1) / 2 := by
  unfold jumpMargin
  omega

/-- `jumpRadius g n` never exceeds `(n + 1) / 2`. -/
theorem jumpRadius_le_half_succ (g : ℕ → Bool) (n : ℕ) : jumpRadius g n ≤ (n + 1) / 2 := by
  unfold jumpRadius
  refine Finset.sup_le fun k hk => ?_
  split_ifs
  · exact (jumpMargin_bounds (Finset.mem_range.mp hk)).2
  · exact Nat.zero_le _

/-- `jumpRadius g n ≤ n`. -/
theorem jumpRadius_le (g : ℕ → Bool) (n : ℕ) : jumpRadius g n ≤ n := by
  have h := jumpRadius_le_half_succ g n
  omega

/-- Any jumping index `k < n` contributes `jumpMargin n k ≤ jumpRadius g n`. -/
theorem jumpMargin_le_jumpRadius {g : ℕ → Bool} {n k : ℕ} (hjump : HasJump g n k) :
    jumpMargin n k ≤ jumpRadius g n := by
  unfold jumpRadius
  have hk : k ∈ Finset.range n := Finset.mem_range.mpr hjump.1
  have hne : (g k != g (k + 1)) = true := bne_iff_ne.mpr hjump.2
  have hle := Finset.le_sup (f := fun j => if g j != g (j + 1) then jumpMargin n j else 0) hk
  simpa [hne] using hle

/-- `0 < jumpRadius g n` iff `g` has at least one jump on `{0, ..., n}`. -/
theorem jumpRadius_pos_iff_nonconst (g : ℕ → Bool) (n : ℕ) :
    0 < jumpRadius g n ↔ ∃ k, HasJump g n k := by
  constructor
  · intro hpos
    unfold jumpRadius at hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∀ k ∈ Finset.range n,
        (if g k != g (k + 1) then jumpMargin n k else 0) ≤ 0 := by
      intro k hk
      have hne : g k = g (k + 1) := by
        by_contra hc
        exact hnone k ⟨Finset.mem_range.mp hk, hc⟩
      simp [hne]
    have hle := Finset.sup_le hzero
    omega
  · rintro ⟨k, hk⟩
    exact lt_of_lt_of_le (jumpMargin_bounds hk.1).1 (jumpMargin_le_jumpRadius hk)

/-- When `0 < jumpRadius g n`, some jumping index attains `jumpRadius g n`. -/
theorem exists_jump_eq_jumpRadius {g : ℕ → Bool} {n : ℕ} (hpos : 0 < jumpRadius g n) :
    ∃ k, HasJump g n k ∧ jumpMargin n k = jumpRadius g n := by
  unfold jumpRadius at hpos ⊢
  have hne : (Finset.range n).Nonempty := by
    obtain ⟨k, hk⟩ := (jumpRadius_pos_iff_nonconst g n).mp hpos
    exact ⟨k, Finset.mem_range.mpr hk.1⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range n) hne
    (fun j => if g j != g (j + 1) then jumpMargin n j else 0)
  by_cases hjk : g k != g (k + 1)
  · refine ⟨k, ⟨Finset.mem_range.mp hk, bne_iff_ne.mp hjk⟩, ?_⟩
    simpa [hjk] using hmax.symm
  · have hzero : jumpRadius g n = 0 := by
      unfold jumpRadius
      rw [hmax]
      simp [hjk]
    unfold jumpRadius at hzero
    omega

private theorem fold_min_le_of_mem {α : Type*} [DecidableEq α] (s : Finset α) (b : ℕ)
    (f : α → ℕ) {a : α} (ha : a ∈ s) : s.fold min b f ≤ f a := by
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert x s hxs ih =>
      rw [Finset.fold_insert hxs]
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hmem)

/-- Paturi's duality identity `2 * jumpRadius g n + paturiGamma g n = n + 1` for non-constant
profiles. -/
theorem two_mul_jumpRadius_add_paturiGamma {g : ℕ → Bool} {n : ℕ} (h : ∃ k, HasJump g n k) :
    2 * jumpRadius g n + paturiGamma g n = n + 1 := by
  have hpos : 0 < jumpRadius g n := (jumpRadius_pos_iff_nonconst g n).mpr h
  obtain ⟨k₀, hk₀, hmax⟩ := exists_jump_eq_jumpRadius hpos
  let fMin : ℕ → ℕ := fun k =>
    if g k != g (k + 1) then Int.natAbs (2 * (k : ℤ) - n + 1) else n + 1
  have hgamma_le : paturiGamma g n ≤ Int.natAbs (2 * (k₀ : ℤ) - n + 1) := by
    unfold paturiGamma
    have hmem : k₀ ∈ Finset.range n := Finset.mem_range.mpr hk₀.1
    have hfold : (Finset.range n).fold min (n + 1) fMin ≤ fMin k₀ :=
      fold_min_le_of_mem (Finset.range n) (n + 1) fMin hmem
    have hf : fMin k₀ = Int.natAbs (2 * (k₀ : ℤ) - n + 1) := by
      simp [fMin, hk₀.2]
    exact hfold.trans_eq hf
  have hgamma_ge : n + 1 - 2 * jumpRadius g n ≤ paturiGamma g n := by
    unfold paturiGamma
    rw [Finset.le_fold_min]
    refine ⟨Nat.sub_le _ _, fun k hk => ?_⟩
    by_cases hjk : g k != g (k + 1)
    · have hite : (if g k != g (k + 1) then Int.natAbs (2 * (k : ℤ) - n + 1) else n + 1) =
          Int.natAbs (2 * (k : ℤ) - n + 1) := by simp [hjk]
      rw [hite]
      have hjk' : HasJump g n k := ⟨Finset.mem_range.mp hk, bne_iff_ne.mp hjk⟩
      have hjm := jumpMargin_le_jumpRadius hjk'
      have hid := two_mul_jumpMargin_add (Finset.mem_range.mp hk)
      omega
    · have hite : (if g k != g (k + 1) then Int.natAbs (2 * (k : ℤ) - n + 1) else n + 1) =
          n + 1 := by simp [hjk]
      rw [hite]
      exact Nat.sub_le _ _
  have hid₀ := two_mul_jumpMargin_add hk₀.1
  rw [hmax] at hid₀
  omega

/-- On the middle band `[jumpRadius g n, n - jumpRadius g n]`, the profile `g` is constant. -/
theorem const_on_middle_of_jumpRadius (g : ℕ → Bool) (n : ℕ) :
    ∀ j, jumpRadius g n ≤ j → j ≤ n - jumpRadius g n → g j = g (jumpRadius g n) := by
  intro j hjlo hjhi
  have hdiff : ∀ t, jumpRadius g n ≤ t → t < n - jumpRadius g n → g t = g (t + 1) := by
    intro t htlo hthi
    by_contra hne
    have hjump : HasJump g n t := ⟨by omega, hne⟩
    have hle := jumpMargin_le_jumpRadius hjump
    unfold jumpMargin at hle
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjlo
  subst hd
  induction d with
  | zero => rfl
  | succ d ih =>
      have hlt : jumpRadius g n + d < n - jumpRadius g n := by omega
      have h1 := ih (by omega) hlt.le
      have h2 := hdiff (jumpRadius g n + d) (by omega) hlt
      rw [← h1, h2, Nat.add_assoc]

/-- `jumpRadius` of `orProfile` is `1` for `n ≥ 1`. -/
theorem jumpRadius_or {n : ℕ} (hn : 1 ≤ n) : jumpRadius orProfile n = 1 := by
  apply le_antisymm
  · unfold jumpRadius
    refine Finset.sup_le fun k hk => ?_
    cases k with
    | zero =>
        simp [orProfile, jumpMargin]
    | succ k =>
        simp [orProfile]
  · have hle := jumpMargin_le_jumpRadius (g := orProfile) ⟨hn, by decide⟩
    unfold jumpMargin at hle
    omega

/-- `jumpRadius` of `andProfile n` is `1` for `n ≥ 1`. -/
theorem jumpRadius_and {n : ℕ} (hn : 1 ≤ n) : jumpRadius (andProfile n) n = 1 := by
  apply le_antisymm
  · unfold jumpRadius
    refine Finset.sup_le fun k hk => ?_
    have hklt : k < n := Finset.mem_range.mp hk
    by_cases hkn : k + 1 = n
    · have hne : (andProfile n k != andProfile n (k + 1)) = true := by
        simp [andProfile, show ¬(n ≤ k) by omega, hkn]
      simp only [hne, ↓reduceIte, jumpMargin]
      omega
    · have hne : (andProfile n k != andProfile n (k + 1)) = false := by
        simp [andProfile, show ¬(n ≤ k) by omega, show ¬(n ≤ k + 1) by omega]
      simp [hne]
  · have hjump : HasJump (andProfile n) n (n - 1) := by
      refine ⟨by omega, ?_⟩
      simp [andProfile, show ¬(n ≤ n - 1) by omega, show n ≤ n - 1 + 1 by omega]
    have hle := jumpMargin_le_jumpRadius hjump
    unfold jumpMargin at hle
    have h1 : min (n - 1 + 1) (n - (n - 1)) = 1 := by omega
    rwa [h1] at hle

/-- `jumpRadius` of `thresholdProfile t` for `1 ≤ t ≤ n` equals `min t (n - t + 1)`. -/
theorem jumpRadius_threshold {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    jumpRadius (thresholdProfile t) n = min t (n - t + 1) := by
  apply le_antisymm
  · unfold jumpRadius
    refine Finset.sup_le fun k hk => ?_
    have hklt : k < n := Finset.mem_range.mp hk
    by_cases hkt : k + 1 = t
    · have hne : (thresholdProfile t k != thresholdProfile t (k + 1)) = true := by
        simp [thresholdProfile, show ¬(t ≤ k) by omega, hkt]
      simp only [hne, ↓reduceIte, jumpMargin]
      omega
    · have hne : (thresholdProfile t k != thresholdProfile t (k + 1)) = false := by
        unfold thresholdProfile
        by_cases hk_ge : t ≤ k
        · have hk1_ge : t ≤ k + 1 := by omega
          simp [hk_ge, hk1_ge]
        · have hk1_lt : ¬(t ≤ k + 1) := by omega
          simp [hk_ge, hk1_lt]
      simp [hne]
  · have hjump : HasJump (thresholdProfile t) n (t - 1) := by
      refine ⟨by omega, ?_⟩
      simp [thresholdProfile, show ¬(t ≤ t - 1) by omega, show t ≤ t - 1 + 1 by omega]
    have hle := jumpMargin_le_jumpRadius hjump
    unfold jumpMargin at hle
    omega

/-- `jumpRadius` of `exactProfile t` for `1 ≤ t ≤ n - 1` satisfies
`min t (n - t) ≤ jumpRadius ≤ min t (n - t) + 1`. -/
theorem jumpRadius_exact_bounds {n t : ℕ} (ht1 : 1 ≤ t) (htn : t + 1 ≤ n) :
    min t (n - t) ≤ jumpRadius (exactProfile t) n ∧
      jumpRadius (exactProfile t) n ≤ min t (n - t) + 1 := by
  constructor
  · have hjump : HasJump (exactProfile t) n (t - 1) := by
      refine ⟨by omega, ?_⟩
      simp [exactProfile, show t - 1 ≠ t by omega, show t - 1 + 1 = t by omega]
    have hle := jumpMargin_le_jumpRadius hjump
    unfold jumpMargin at hle
    omega
  · unfold jumpRadius
    refine Finset.sup_le fun k hk => ?_
    by_cases h1 : k + 1 = t
    · simp only [exactProfile, h1, show k ≠ t by omega, decide_false, decide_true,
        Bool.false_bne, ↓reduceIte, jumpMargin]
      omega
    · by_cases h2 : k = t
      · simp only [exactProfile, h2, show t + 1 ≠ t by omega, decide_true, decide_false,
          Bool.true_bne, jumpMargin]
        split_ifs <;> omega
      · simp [exactProfile, h1, h2]

/-- `jumpRadius` of `majorityProfile n` equals `(n + 1) / 2` for `n ≥ 1`. -/
theorem jumpRadius_majority {n : ℕ} (hn : 1 ≤ n) :
    jumpRadius (majorityProfile n) n = (n + 1) / 2 := by
  apply le_antisymm (jumpRadius_le_half_succ _ _)
  have hjump : HasJump (majorityProfile n) n (n / 2) := by
    refine ⟨by omega, ?_⟩
    simp only [majorityProfile, ne_eq, decide_eq_decide]
    omega
  have hle := jumpMargin_le_jumpRadius hjump
  unfold jumpMargin at hle
  omega

/-- `jumpRadius` of `parityProfile` equals `(n + 1) / 2` for `n ≥ 1`. -/
theorem jumpRadius_parity {n : ℕ} (hn : 1 ≤ n) :
    jumpRadius parityProfile n = (n + 1) / 2 := by
  apply le_antisymm (jumpRadius_le_half_succ _ _)
  have hjump : HasJump parityProfile n (n / 2) := by
    refine ⟨by omega, ?_⟩
    simp only [parityProfile, ne_eq, decide_eq_decide]
    omega
  have hle := jumpMargin_le_jumpRadius hjump
  unfold jumpMargin at hle
  omega

/-! ## Section 3: Approximate Degree, Exact Degree, and Minsky–Papert Symmetrization -/

/-- A multivariate real polynomial `p` `ε`-approximates `f : (Fin n → Bool) → Bool`
on `{0, 1}^n` if `|p(x) - f(x)| ≤ ε` at every `x`. -/
def ApproxPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (f : (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x : Fin n → Bool, |MvPolynomial.eval (boolVec x) p - if f x then 1 else 0| ≤ ε

/-- A univariate real polynomial `q` `ε`-approximates a symmetric profile `g` on `{0, ..., n}`. -/
def UnivariateApproxPoly (q : Polynomial ℝ) (g : ℕ → Bool) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ k ≤ n, |q.eval (k : ℝ) - if g k then 1 else 0| ≤ ε

/-- Existence of an `ε`-approximating multivariate polynomial of total degree `≤ d`. -/
def HasApproxDeg {n : ℕ} (f : (Fin n → Bool) → Bool) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ ApproxPoly p f ε

/-- Existence of an `ε`-approximating univariate polynomial of degree `≤ d`. -/
def HasUnivariateApproxDeg (g : ℕ → Bool) (n : ℕ) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ UnivariateApproxPoly q g n ε

/-- Minimum `ε`-approximate multivariate polynomial degree of `f`. -/
noncomputable def approxDeg {n : ℕ} (f : (Fin n → Bool) → Bool) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | HasApproxDeg f ε d}

/-- Minimum `ε`-approximate univariate polynomial degree of `g` on `{0, ..., n}`. -/
noncomputable def univariateApproxDeg (g : ℕ → Bool) (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | HasUnivariateApproxDeg g n ε d}

/-- Exact multilinear representation degree `approxDeg f 0`. -/
noncomputable def exactDeg {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  approxDeg f 0

/-- Exact polynomial threshold (sign-representing) predicate: `p(x) > 0` iff `f(x) = true`
and `p(x) < 0` iff `f(x) = false`. -/
def SignReps {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    if f x then 0 < MvPolynomial.eval (boolVec x) p else MvPolynomial.eval (boolVec x) p < 0

/-- Existence of a sign-representing polynomial of total degree `≤ d`. -/
def HasPTFDeg {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ SignReps p f

/-- Minimum polynomial threshold (sign-representing) degree of `f`. -/
noncomputable def ptfDeg {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | HasPTFDeg f d}

/-- Squarefree projection of a monomial exponent vector `s : Fin n →₀ ℕ`. -/
noncomputable def multilinearizeMonom {n : ℕ} (s : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  s.support.sum fun i => Finsupp.single i 1

/-- Value of `multilinearizeMonom s` at coordinate `i` is `1` if `s i ≠ 0` and `0` otherwise. -/
theorem multilinearizeMonom_apply {n : ℕ} (s : Fin n →₀ ℕ) (i : Fin n) :
    multilinearizeMonom s i = if i ∈ s.support then 1 else 0 := by
  classical
  unfold multilinearizeMonom
  rw [Finsupp.finsetSum_apply]
  by_cases hi : i ∈ s.support
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hni
      exact absurd hi hni
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]

/-- Every coordinate of `multilinearizeMonom s` is at most `1`. -/
theorem multilinearizeMonom_le_one {n : ℕ} (s : Fin n →₀ ℕ) (i : Fin n) :
    multilinearizeMonom s i ≤ 1 := by
  rw [multilinearizeMonom_apply]
  split_ifs <;> omega

/-- The support of `multilinearizeMonom s` coincides with `s.support`. -/
theorem multilinearizeMonom_support {n : ℕ} (s : Fin n →₀ ℕ) :
    (multilinearizeMonom s).support = s.support := by
  ext i
  rw [Finsupp.mem_support_iff, multilinearizeMonom_apply]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

/-- Sum of exponents of `multilinearizeMonom s` is `s.support.card`, hence `≤ s.sum`. -/
theorem multilinearizeMonom_sum_le {n : ℕ} (s : Fin n →₀ ℕ) :
    (multilinearizeMonom s).sum (fun _ e => e) ≤ s.sum (fun _ e => e) := by
  rw [Finsupp.sum, Finsupp.sum, multilinearizeMonom_support]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [multilinearizeMonom_apply]
  simp only [hi, ↓reduceIte]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)

/-- Replacing each monomial by its squarefree projection preserves evaluation on `{0, 1}^n`. -/
theorem eval_monomial_multilinearizeMonom {n : ℕ} (x : Fin n → Bool) (s : Fin n →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval (boolVec x) (MvPolynomial.monomial (multilinearizeMonom s) c) =
      MvPolynomial.eval (boolVec x) (MvPolynomial.monomial s c) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, multilinearizeMonom_support]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [multilinearizeMonom_apply]
  simp only [hi, ↓reduceIte, pow_one]
  have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk, boolVec_pow_succ]

/-- Multilinearization operator on `MvPolynomial (Fin n) ℝ`, replacing every `X_i^e` (`e ≥ 1`)
by `X_i`. -/
noncomputable def multilinearize {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial (multilinearizeMonom s) (p.coeff s)

/-- `multilinearize p` evaluates identically to `p` on every Boolean vector `x : Fin n → Bool`. -/
theorem multilinearize_eval_boolVec {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) :
    MvPolynomial.eval (boolVec x) (multilinearize p) = MvPolynomial.eval (boolVec x) p := by
  unfold multilinearize
  rw [map_sum]
  calc
    ∑ s ∈ p.support,
        MvPolynomial.eval (boolVec x) (MvPolynomial.monomial (multilinearizeMonom s) (p.coeff s))
      = ∑ s ∈ p.support, MvPolynomial.eval (boolVec x) (MvPolynomial.monomial s (p.coeff s)) :=
        Finset.sum_congr rfl fun s _ => eval_monomial_multilinearizeMonom x s (p.coeff s)
    _ = MvPolynomial.eval (boolVec x) (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) :=
        (map_sum _ _ _).symm
    _ = MvPolynomial.eval (boolVec x) p := by rw [← MvPolynomial.as_sum]

/-- Multilinearization never increases `totalDegree`. -/
theorem multilinearize_totalDegree_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (multilinearize p).totalDegree ≤ p.totalDegree := by
  unfold multilinearize
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  exact (multilinearizeMonom_sum_le s).trans (MvPolynomial.le_totalDegree hs)

/-- Every exponent vector in `(multilinearize p).support` is `{0, 1}`-valued. -/
theorem multilinearize_support_le_one {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {s : Fin n →₀ ℕ} (hs : s ∈ (multilinearize p).support) (i : Fin n) : s i ≤ 1 := by
  unfold multilinearize at hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  by_contra hgt
  have hzero : ∀ t ∈ p.support,
      (MvPolynomial.monomial (multilinearizeMonom t) (p.coeff t)).coeff s = 0 := by
    intro t _
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hle := multilinearizeMonom_le_one t i
      rw [heq] at hle
      omega
    · rfl
  exact hs (Finset.sum_eq_zero hzero)

/-- Falling factorial polynomial `∏_{r < j} (X - r)` in `ℝ[X]`. -/
noncomputable def fallingPoly (j : ℕ) : Polynomial ℝ :=
  ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℝ))

/-- `fallingPoly j` has `natDegree ≤ j`. -/
theorem natDegree_fallingPoly_le (j : ℕ) : (fallingPoly j).natDegree ≤ j := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
      unfold fallingPoly at ih ⊢
      rw [Finset.prod_range_succ]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.X - Polynomial.C (j : ℝ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_X_sub_C (j : ℝ)).le
      omega

/-- At every natural number `k : ℕ`, `fallingPoly j` evaluates to `(k.descFactorial j : ℝ)`. -/
theorem fallingPoly_eval_nat (j k : ℕ) :
    (fallingPoly j).eval (k : ℝ) = (Nat.descFactorial k j : ℝ) := by
  unfold fallingPoly
  rw [Polynomial.eval_prod]
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hjk : j ≤ k
      · rw [Nat.cast_sub hjk]
        ring
      · have hkj : k < j := Nat.lt_of_not_ge hjk
        have hzero : Nat.descFactorial k j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hkj
        simp [hzero]

/-- Exact permutation-averaging identity on `{0, 1}^n` for a `{0, 1}`-exponent monomial. -/
private theorem sum_perm_eval_monomial_zero_one {n : ℕ} (s : Fin n →₀ ℕ)
    (hs : ∀ i, s i ≤ 1) (x : Fin n → Bool) :
    ∑ π : Equiv.Perm (Fin n),
        MvPolynomial.eval (boolVec (x ∘ π)) (MvPolynomial.monomial s (1 : ℝ)) =
      ((Nat.descFactorial (hammingWeight x) s.support.card *
        (n - s.support.card).factorial : ℕ) : ℝ) := by
  classical
  let S : Finset (Fin n) := s.support
  let K : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i = true
  have hterm : ∀ π : Equiv.Perm (Fin n),
      MvPolynomial.eval (boolVec (x ∘ π)) (MvPolynomial.monomial s (1 : ℝ)) =
        if ∀ i ∈ S, π i ∈ K then (1 : ℝ) else 0 := by
    intro π
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    have hprod : (∏ i ∈ s.support, boolVec (x ∘ π) i ^ s i) =
        ∏ i ∈ S, (if π i ∈ K then (1 : ℝ) else 0) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hsi : s i = 1 := by
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle := hs i
        omega
      rw [hsi, pow_one]
      simp only [boolVec, Function.comp_apply, K, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hprod, Finset.prod_boole]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun π _ => hterm π]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let Good := {π : Equiv.Perm (Fin n) // ∀ i ∈ S, π i ∈ K}
  have hcard_good : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i ∈ S, π i ∈ K).card =
      Fintype.card Good := by
    rw [Fintype.card_subtype]
  rw [hcard_good]
  let Fibers := Σ f : {i : Fin n // i ∈ S} ↪ {y : Fin n // y ∈ K}, Equiv.Perm {i : Fin n // i ∉ S}
  have heqv : Good ≃ Fibers := by
    have extPerm : ∀ f : {i : Fin n // i ∈ S} ↪ {y : Fin n // y ∈ K},
        {π : Equiv.Perm (Fin n) // ∀ i : {i : Fin n // i ∈ S}, π i.1 = (f i).1} := by
      intro f
      let A : Finset (Fin n) := S
      let B : Finset (Fin n) := Finset.univ.image (fun i : {i : Fin n // i ∈ S} => (f i).1)
      have hAB : A.card = B.card := by
        rw [Finset.card_image_of_injective]
        · simp [A]
        · intro a b hab
          exact f.injective (Subtype.ext hab)
      have hABc : Aᶜ.card = Bᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hAB]
      let eC : {i : Fin n // i ∈ Aᶜ} ≃ {y : Fin n // y ∈ Bᶜ} := Finset.equivOfCardEq hABc
      let splitA : Fin n ≃ {i : Fin n // i ∈ S} ⊕ {i : Fin n // i ∈ Aᶜ} :=
        { toFun := fun i => if h : i ∈ S then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, by simp [A, h]⟩
          invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
          left_inv := fun i => by by_cases h : i ∈ S <;> simp [h]
          right_inv := fun u => by
            rcases u with ⟨a, ha⟩ | ⟨b, hb⟩
            · simp [ha]
            · have hb' : b ∉ S := by simpa [A] using hb
              simp [hb'] }
      let eB : {i : Fin n // i ∈ S} ≃ {y : Fin n // y ∈ B} :=
        { toFun := fun i => ⟨(f i).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          invFun := fun y => Classical.choose (Finset.mem_image.mp y.2)
          left_inv := fun i => by
            have hspec := Classical.choose_spec
              (Finset.mem_image.mp (Finset.mem_image_of_mem
                (fun j : {j : Fin n // j ∈ S} => (f j).1) (Finset.mem_univ i)))
            exact f.injective (Subtype.ext hspec.2)
          right_inv := fun y => by
            have hspec := Classical.choose_spec (Finset.mem_image.mp y.2)
            exact Subtype.ext hspec.2 }
      let splitB : Fin n ≃ {y : Fin n // y ∈ B} ⊕ {y : Fin n // y ∈ Bᶜ} :=
        { toFun := fun y => if h : y ∈ B then Sum.inl ⟨y, h⟩ else Sum.inr ⟨y, by simp [h]⟩
          invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
          left_inv := fun y => by by_cases h : y ∈ B <;> simp [h]
          right_inv := fun u => by
            rcases u with ⟨a, ha⟩ | ⟨b, hb⟩
            · simp [ha]
            · have hb' : b ∉ B := by simpa using hb
              simp [hb'] }
      refine ⟨(splitA.trans (Equiv.sumCongr eB eC)).trans splitB.symm, fun i => ?_⟩
      simp only [splitA, splitB, Equiv.trans_apply, Equiv.sumCongr_apply, i.2, ↓reduceDIte,
        Equiv.coe_fn_symm_mk, Sum.map_inl, Equiv.coe_fn_mk, eB]
    let toF : Good → Fibers := fun π =>
      let f : {i : Fin n // i ∈ S} ↪ {y : Fin n // y ∈ K} :=
        ⟨fun i => ⟨π.1 i.1, π.2 i.1 i.2⟩, fun a b hab =>
          Subtype.ext (π.1.injective (congrArg Subtype.val hab))⟩
      let π₀ := (extPerm f).1
      let σ : Equiv.Perm {i : Fin n // i ∉ S} :=
        { toFun := fun i => ⟨(π₀.symm (π.1 i.1)), fun hmem => by
            have hfix : π₀ (π₀.symm (π.1 i.1)) = (f ⟨_, hmem⟩).1 :=
              (extPerm f).2 ⟨_, hmem⟩
            rw [Equiv.apply_symm_apply] at hfix
            have hfa : (f ⟨π₀.symm (π.1 i.1), hmem⟩).1 = π.1 (π₀.symm (π.1 i.1)) := rfl
            rw [hfa] at hfix
            exact i.2 ((π.1.injective hfix) ▸ hmem)⟩
          invFun := fun j => ⟨(π.1.symm (π₀ j.1)), fun hmem => by
            have h0 : π₀ (π.1.symm (π₀ j.1)) = (f ⟨(π.1.symm (π₀ j.1)), hmem⟩).1 :=
              (extPerm f).2 ⟨(π.1.symm (π₀ j.1)), hmem⟩
            have hfa : (f ⟨(π.1.symm (π₀ j.1)), hmem⟩).1 = π.1 (π.1.symm (π₀ j.1)) := rfl
            rw [hfa, Equiv.apply_symm_apply] at h0
            exact j.2 ((π₀.injective h0) ▸ hmem)⟩
          left_inv := fun i => Subtype.ext (by simp)
          right_inv := fun j => Subtype.ext (by simp) }
      ⟨f, σ⟩
    let ofF : Fibers → Good := fun ⟨f, σ⟩ =>
      let π₀ := (extPerm f).1
      let τ : Equiv.Perm (Fin n) :=
        { toFun := fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else π₀ (σ ⟨i, h⟩).1
          invFun := fun y => if h : (π₀.symm y) ∈ S then π₀.symm y else (σ.symm ⟨π₀.symm y, h⟩).1
          left_inv := fun i => by
            dsimp only
            by_cases h : i ∈ S
            · have h0 : π₀ i = (f ⟨i, h⟩).1 := (extPerm f).2 ⟨i, h⟩
              simp only [h, ↓reduceDIte, ← h0, Equiv.symm_apply_apply]
            · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
              have hnot : (σ ⟨i, h⟩).1 ∉ S := (σ ⟨i, h⟩).2
              simp only [hnot, ↓reduceDIte, Equiv.symm_apply_apply, Subtype.coe_eta]
          right_inv := fun y => by
            dsimp only
            by_cases h : (π₀.symm y) ∈ S
            · have h0 : π₀ (π₀.symm y) = (f ⟨π₀.symm y, h⟩).1 := (extPerm f).2 ⟨π₀.symm y, h⟩
              simp only [h, ↓reduceDIte]
              rw [← h0, Equiv.apply_symm_apply]
            · simp only [h, ↓reduceDIte]
              have hnot : (σ.symm ⟨π₀.symm y, h⟩).1 ∉ S := (σ.symm ⟨π₀.symm y, h⟩).2
              simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
      ⟨τ, fun i hi => by
        simp only [τ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact (f ⟨i, hi⟩).2⟩
    refine ⟨toF, ofF, ?_, ?_⟩
    · intro π
      ext i
      dsimp only [toF, ofF, Equiv.coe_fn_mk]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte]
        rfl
      · simp only [hi, ↓reduceDIte]
        simp
    · rintro ⟨f, σ⟩
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · ext i
        simp [toF, ofF]
      · ext i
        simp only [toF, ofF, Equiv.coe_fn_mk, i.2, ↓reduceDIte]
        have hfeq : (⟨fun i => ⟨if h : i.1 ∈ S then (f ⟨i.1, h⟩).1 else
            (extPerm f).1 (σ ⟨i.1, h⟩).1, by simp [i.2]⟩, by
            intro a b hab
            apply Subtype.ext
            simp only [a.2, b.2, ↓reduceDIte, Subtype.mk.injEq] at hab
            exact Subtype.ext_iff.mp (f.injective (Subtype.ext hab))⟩ :
            {i : Fin n // i ∈ S} ↪ {y : Fin n // y ∈ K}) = f := by
          ext a
          simp
        rw [hfeq]
        simp
  rw [Fintype.card_congr heqv, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_embedding_eq, Fintype.card_perm]
  simp only [Fintype.card_coe]
  have hcS : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    let eC : {i : Fin n // i ∉ S} ≃ ↥Sᶜ :=
      { toFun := fun i => ⟨i.1, Finset.mem_compl.mpr i.2⟩
        invFun := fun i => ⟨i.1, Finset.mem_compl.mp i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eC, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [hcS]
  rfl

/-- Multivariate coordinate-permutation average of `p : MvPolynomial (Fin n) ℝ`. -/
noncomputable def symmetrizeMv {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ((Nat.factorial n : ℝ))⁻¹ • ∑ π : Equiv.Perm (Fin n), MvPolynomial.rename π p

/-- Explicit univariate polynomial extracted by Minsky–Papert symmetrization of `p`. -/
noncomputable def symmetrizeUni {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Polynomial ℝ :=
  ∑ s ∈ (multilinearize p).support,
    Polynomial.C (((multilinearize p).coeff s) *
      ((Nat.factorial (n - s.support.card) : ℝ) / (Nat.factorial n : ℝ))) *
      fallingPoly s.support.card

/-- **Minsky–Papert Exact Symmetrization (`minsky_papert_symmetrization`):**
1. `(symmetrizeUni p).natDegree ≤ p.totalDegree`.
2. On `{0, 1}^n`, `symmetrizeMv p` agrees pointwise with `(symmetrizeUni p).eval (hammingWeight x)`.
3. Any `ε`-approximation of a symmetric function `evalSym g` by `p` yields an
   `ε`-approximation of `g` on `{0, ..., n}` by `symmetrizeUni p` of degree `≤ p.totalDegree`. -/
theorem minsky_papert_symmetrization {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (symmetrizeUni p).natDegree ≤ p.totalDegree ∧
    (∀ x : Fin n → Bool,
      MvPolynomial.eval (boolVec x) (symmetrizeMv p) =
        (symmetrizeUni p).eval (hammingWeight x : ℝ)) ∧
    (∀ (g : ℕ → Bool) (ε : ℝ), ApproxPoly p (evalSym g) ε →
      UnivariateApproxPoly (symmetrizeUni p) g n ε) := by
  have hdeg : (symmetrizeUni p).natDegree ≤ p.totalDegree := by
    unfold symmetrizeUni
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_fallingPoly_le _).trans ?_)
    have hcard : s.support.card ≤ (multilinearize p).totalDegree := by
      have hle := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum] at hle
      refine le_trans ?_ hle
      calc
        s.support.card = ∑ _ ∈ s.support, 1 := by simp
        _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i hi =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact hcard.trans (multilinearize_totalDegree_le p)
  have heval : ∀ x : Fin n → Bool,
      MvPolynomial.eval (boolVec x) (symmetrizeMv p) =
        (symmetrizeUni p).eval (hammingWeight x : ℝ) := by
    intro x
    unfold symmetrizeMv symmetrizeUni
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum,
      Polynomial.eval_finsetSum]
    have hperm_ml : ∀ π : Equiv.Perm (Fin n),
        MvPolynomial.eval (boolVec x) (MvPolynomial.rename π p) =
          MvPolynomial.eval (boolVec (x ∘ π)) (multilinearize p) := by
      intro π
      rw [MvPolynomial.eval_rename]
      have hvec : boolVec x ∘ π = boolVec (x ∘ π) := rfl
      rw [hvec, ← multilinearize_eval_boolVec p (x ∘ π)]
    have hsum_eq : ∑ π : Equiv.Perm (Fin n),
          MvPolynomial.eval (boolVec x) (MvPolynomial.rename π p) =
        ∑ s ∈ (multilinearize p).support,
          (multilinearize p).coeff s *
            ((Nat.descFactorial (hammingWeight x) s.support.card *
              (n - s.support.card).factorial : ℕ) : ℝ) := by
      calc
        ∑ π : Equiv.Perm (Fin n), MvPolynomial.eval (boolVec x) (MvPolynomial.rename π p)
          = ∑ π : Equiv.Perm (Fin n), MvPolynomial.eval (boolVec (x ∘ π)) (multilinearize p) :=
            Finset.sum_congr rfl fun π _ => hperm_ml π
        _ = ∑ π : Equiv.Perm (Fin n), ∑ s ∈ (multilinearize p).support,
              (multilinearize p).coeff s *
                MvPolynomial.eval (boolVec (x ∘ π)) (MvPolynomial.monomial s (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun π _ => ?_
            conv_lhs => rw [MvPolynomial.as_sum (p := multilinearize p)]
            rw [map_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
        _ = ∑ s ∈ (multilinearize p).support, (multilinearize p).coeff s *
              ∑ π : Equiv.Perm (Fin n),
                MvPolynomial.eval (boolVec (x ∘ π)) (MvPolynomial.monomial s (1 : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ s ∈ (multilinearize p).support, (multilinearize p).coeff s *
              ((Nat.descFactorial (hammingWeight x) s.support.card *
                (n - s.support.card).factorial : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [sum_perm_eval_monomial_zero_one s (multilinearize_support_le_one p hs) x]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, fallingPoly_eval_nat, Nat.cast_mul]
    ring
  refine ⟨hdeg, heval, fun g ε happrox => ?_⟩
  intro k hk
  let x : Fin n → Bool := stdWord n k
  have hwt : hammingWeight x = k := hammingWeight_stdWord_of_le hk
  have hev := heval x
  rw [hwt] at hev
  rw [← hev]
  unfold symmetrizeMv
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := hfac_pos.ne'
  have hconst_sum : (Nat.factorial n : ℝ)⁻¹ *
      ∑ _π : Equiv.Perm (Fin n), (if g k then (1 : ℝ) else 0) =
        if g k then (1 : ℝ) else 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_perm, ← mul_assoc,
      inv_mul_cancel₀ hfac_ne, one_mul]
  calc
    |(Nat.factorial n : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), MvPolynomial.eval (boolVec x) (MvPolynomial.rename π p) -
        if g k then (1 : ℝ) else 0|
      = |(Nat.factorial n : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n),
            (MvPolynomial.eval (boolVec (x ∘ π)) p - if g k then (1 : ℝ) else 0)| := by
        congr 1
        conv_lhs => rhs; rw [← hconst_sum]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [MvPolynomial.eval_rename]
        rfl
    _ = (Nat.factorial n : ℝ)⁻¹ *
          |∑ π : Equiv.Perm (Fin n),
            (MvPolynomial.eval (boolVec (x ∘ π)) p - if g k then (1 : ℝ) else 0)| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hfac_pos.le)]
    _ ≤ (Nat.factorial n : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n),
            |MvPolynomial.eval (boolVec (x ∘ π)) p - if g k then (1 : ℝ) else 0| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin n), ε := by
        gcongr with π _
        have hperm_wt : hammingWeight (x ∘ π) = k := by
          rw [hammingWeight_comp_perm, hwt]
        have hfx := happrox (x ∘ π)
        simpa only [evalSym, hperm_wt] using hfx
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_perm, ← mul_assoc,
          inv_mul_cancel₀ hfac_ne, one_mul]

/-- Lifts a univariate polynomial `q : ℝ[X]` into a symmetric `n`-variate polynomial
`q(X_0 + ... + X_{n-1})`. -/
noncomputable def liftUniPoly (n : ℕ) (q : Polynomial ℝ) : MvPolynomial (Fin n) ℝ :=
  q.eval₂ MvPolynomial.C (∑ i : Fin n, MvPolynomial.X i)

/-- **Univariate-to-Multivariate Lift (`univariate_to_sym_multivariate_approx`):**
`liftUniPoly n q` has `totalDegree ≤ q.natDegree`, evaluates to `q(hammingWeight x)` on
`boolVec x`, and turns any univariate `ε`-approximator of `g` on `{0, ..., n}` into a
multivariate `ε`-approximator of `evalSym g`. -/
theorem univariate_to_sym_multivariate_approx (n : ℕ) (q : Polynomial ℝ) :
    (liftUniPoly n q).totalDegree ≤ q.natDegree ∧
    (∀ x : Fin n → Bool,
      MvPolynomial.eval (boolVec x) (liftUniPoly n q) = q.eval (hammingWeight x : ℝ)) ∧
    (∀ (g : ℕ → Bool) (ε : ℝ), UnivariateApproxPoly q g n ε →
      ApproxPoly (liftUniPoly n q) (evalSym g) ε) := by
  let S : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.X i
  have hSdeg : S.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    simp
  have hdeg : (liftUniPoly n q).totalDegree ≤ q.natDegree := by
    unfold liftUniPoly
    rw [Polynomial.eval₂_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow S j).trans ?_
    have hjlt : j < q.natDegree + 1 := Finset.mem_range.mp hj
    calc
      j * S.totalDegree ≤ j * 1 := Nat.mul_le_mul_left j hSdeg
      _ = j := Nat.mul_one j
      _ ≤ q.natDegree := Nat.lt_succ_iff.mp hjlt
  have heval : ∀ x : Fin n → Bool,
      MvPolynomial.eval (boolVec x) (liftUniPoly n q) = q.eval (hammingWeight x : ℝ) := by
    intro x
    unfold liftUniPoly
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_pow, map_sum]
    have hsumx : (∑ i : Fin n, MvPolynomial.eval (boolVec x) (MvPolynomial.X i)) =
        (hammingWeight x : ℝ) := by
      simp_rw [MvPolynomial.eval_X, sum_boolVec]
    rw [hsumx]
  refine ⟨hdeg, heval, fun g ε hq x => ?_⟩
  rw [heval x]
  exact hq (hammingWeight x) (hammingWeight_le x)

/-- Exact Lagrange interpolant of a profile `g : ℕ → Bool` on `{0, ..., n}`. -/
noncomputable def exactSymPoly (g : ℕ → Bool) (n : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range (n + 1)) (Nat.cast : ℕ → ℝ)
    (fun k => if g k then (1 : ℝ) else 0)

/-- `exactSymPoly g n` has `natDegree ≤ n` and equals `g` on `{0, ..., n}`. -/
theorem exactSymPoly_spec (g : ℕ → Bool) (n : ℕ) :
    (exactSymPoly g n).natDegree ≤ n ∧ UnivariateApproxPoly (exactSymPoly g n) g n 0 := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) (Finset.range (n + 1)) :=
    Nat.cast_injective.injOn
  have hdeg_le := Lagrange.degree_interpolate_le
    (fun k => if g k then (1 : ℝ) else 0) hinj
  have hnatdeg : (exactSymPoly g n).natDegree ≤ n := by
    have hcard : (Finset.range (n + 1)).card - 1 = n := by simp
    rw [hcard] at hdeg_le
    exact Polynomial.natDegree_le_of_degree_le hdeg_le
  refine ⟨hnatdeg, fun k hk => ?_⟩
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hev := Lagrange.eval_interpolate_at_node (fun j => if g j then (1 : ℝ) else 0) hinj hmem
  change (exactSymPoly g n).eval (k : ℝ) = _ at hev
  rw [hev, sub_self, abs_zero]

/-- Exact multilinear interpolant on `{0, 1}^n` for any (not necessarily symmetric) Boolean
function `f : (Fin n → Bool) → Bool`. -/
noncomputable def exactMultilinearPoly {n : ℕ} (f : (Fin n → Bool) → Bool) :
    MvPolynomial (Fin n) ℝ :=
  ∑ a : Fin n → Bool,
    MvPolynomial.C (if f a then (1 : ℝ) else 0) *
      ∏ i : Fin n, (if a i then MvPolynomial.X i else 1 - MvPolynomial.X i)

/-- Every Boolean function `f : (Fin n → Bool) → Bool` has an exact (`ε = 0`) multilinear
polynomial representation of total degree `≤ n`. -/
theorem exactMultilinearPoly_spec {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (exactMultilinearPoly f).totalDegree ≤ n ∧ ApproxPoly (exactMultilinearPoly f) f 0 := by
  have hdeg : (exactMultilinearPoly f).totalDegree ≤ n := by
    unfold exactMultilinearPoly
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ i : Fin n, (if a i then MvPolynomial.X i else (1 : MvPolynomial (Fin n) ℝ) -
          MvPolynomial.X i).totalDegree
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
          cases a i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine (MvPolynomial.totalDegree_sub _ _).trans ?_
            simp
          · simp
      _ = n := by simp
  refine ⟨hdeg, fun x => ?_⟩
  unfold exactMultilinearPoly
  rw [map_sum]
  have hind : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec x)
          (MvPolynomial.C (if f a then (1 : ℝ) else 0) *
            ∏ i : Fin n, (if a i then MvPolynomial.X i else 1 - MvPolynomial.X i)) =
        if a = x then (if f a then (1 : ℝ) else 0) else 0 := by
    intro a
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte]
      have hprod1 : (∏ i : Fin n, MvPolynomial.eval (boolVec a)
          (if a i then MvPolynomial.X i else 1 - MvPolynomial.X i)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        cases hai : a i <;> simp [boolVec, hai]
      rw [hprod1, mul_one]
    · simp only [hax, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hax (funext hall)
      have hzero : MvPolynomial.eval (boolVec x)
          (if a i then MvPolynomial.X i else 1 - MvPolynomial.X i) = 0 := by
        cases hai : a i <;> cases hxi : x i
        · exact absurd (hai.trans hxi.symm) hi
        · simp [boolVec, hxi]
        · simp [boolVec, hxi]
        · exact absurd (hai.trans hxi.symm) hi
      have hprod0 : (∏ j : Fin n, MvPolynomial.eval (boolVec x)
          (if a j then MvPolynomial.X j else 1 - MvPolynomial.X j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hprod0, mul_zero]
  simp_rw [hind]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp

/-- Monotonicity of `ApproxPoly` in the error tolerance `ε`. -/
theorem ApproxPoly.mono {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {f : (Fin n → Bool) → Bool}
    {ε₁ ε₂ : ℝ} (h : ApproxPoly p f ε₁) (hε : ε₁ ≤ ε₂) : ApproxPoly p f ε₂ :=
  fun x => (h x).trans hε

/-- Monotonicity of `UnivariateApproxPoly` in the error tolerance `ε`. -/
theorem UnivariateApproxPoly.mono {q : Polynomial ℝ} {g : ℕ → Bool} {n : ℕ}
    {ε₁ ε₂ : ℝ} (h : UnivariateApproxPoly q g n ε₁) (hε : ε₁ ≤ ε₂) :
    UnivariateApproxPoly q g n ε₂ :=
  fun k hk => (h k hk).trans hε

/-- Every Boolean function `f` satisfies `HasApproxDeg f ε n` for any `ε ≥ 0`, hence
`approxDeg f ε ≤ n`. -/
theorem approxDeg_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    HasApproxDeg f ε n ∧ approxDeg f ε ≤ n := by
  have hspec := exactMultilinearPoly_spec f
  have hhas : HasApproxDeg f ε n := ⟨exactMultilinearPoly f, hspec.1, hspec.2.mono hε⟩
  exact ⟨hhas, Nat.sInf_le hhas⟩

/-- Every profile `g` satisfies `HasUnivariateApproxDeg g n ε n` for any `ε ≥ 0`, hence
`univariateApproxDeg g n ε ≤ n`. -/
theorem univariateApproxDeg_le_n (g : ℕ → Bool) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    HasUnivariateApproxDeg g n ε n ∧ univariateApproxDeg g n ε ≤ n := by
  have hspec := exactSymPoly_spec g n
  have hhas : HasUnivariateApproxDeg g n ε n := ⟨exactSymPoly g n, hspec.1, hspec.2.mono hε⟩
  exact ⟨hhas, Nat.sInf_le hhas⟩

/-- **Exact Minsky–Papert Degree Equivalence (`approxDeg_eq_univariateApproxDeg`):**
For every profile `g : ℕ → Bool`, dimension `n : ℕ`, and error `ε ≥ 0`, the `ε`-approximate
multivariate polynomial degree of `evalSym g` equals its `ε`-approximate univariate degree on
`{0, ..., n}`. -/
theorem approxDeg_eq_univariateApproxDeg (g : ℕ → Bool) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    approxDeg (evalSym g (n := n)) ε = univariateApproxDeg g n ε := by
  apply le_antisymm
  · obtain ⟨hnonempty, _⟩ := univariateApproxDeg_le_n g n hε
    have hmem : HasUnivariateApproxDeg g n ε (univariateApproxDeg g n ε) :=
      Nat.sInf_mem (⟨n, hnonempty⟩ : {d | HasUnivariateApproxDeg g n ε d}.Nonempty)
    obtain ⟨q, hqdeg, hqapp⟩ := hmem
    have hspec := univariate_to_sym_multivariate_approx n q
    exact Nat.sInf_le ⟨liftUniPoly n q, hspec.1.trans hqdeg, hspec.2.2 g ε hqapp⟩
  · obtain ⟨hnonempty, _⟩ := approxDeg_le_n (evalSym g (n := n)) hε
    have hmem : HasApproxDeg (evalSym g (n := n)) ε (approxDeg (evalSym g (n := n)) ε) :=
      Nat.sInf_mem (⟨n, hnonempty⟩ : {d | HasApproxDeg (evalSym g (n := n)) ε d}.Nonempty)
    obtain ⟨p, hpdeg, hpapp⟩ := hmem
    have hspec := minsky_papert_symmetrization p
    exact Nat.sInf_le ⟨symmetrizeUni p, hspec.1.trans hpdeg, hspec.2.2 g ε hpapp⟩

/-- An `ε`-approximator of `evalSym g` of degree `d` yields a univariate `ε`-approximator
of `g` on `{0, ..., n}` of degree `≤ d`. -/
theorem exists_univariate_of_approxDeg_le {g : ℕ → Bool} {n d : ℕ} {ε : ℝ}
    (h : HasApproxDeg (evalSym g (n := n)) ε d) :
    HasUnivariateApproxDeg g n ε d := by
  obtain ⟨p, hpdeg, hpapp⟩ := h
  obtain ⟨hdeg, _, huni⟩ := minsky_papert_symmetrization p
  exact ⟨symmetrizeUni p, hdeg.trans hpdeg, huni g ε hpapp⟩

/-- A univariate `ε`-approximator of `g` on `{0, ..., n}` of degree `≤ d` lifts to an
`ε`-approximator of `evalSym g` of degree `≤ d`. -/
theorem approxDeg_le_of_univariate {g : ℕ → Bool} {n d : ℕ} {ε : ℝ}
    (h : HasUnivariateApproxDeg g n ε d) :
    HasApproxDeg (evalSym g (n := n)) ε d ∧ approxDeg (evalSym g (n := n)) ε ≤ d := by
  obtain ⟨q, hqdeg, hqapp⟩ := h
  obtain ⟨hdeg, _, hmv⟩ := univariate_to_sym_multivariate_approx n q
  have hhas : HasApproxDeg (evalSym g (n := n)) ε d := ⟨liftUniPoly n q, hdeg.trans hqdeg, hmv g ε hqapp⟩
  exact ⟨hhas, Nat.sInf_le hhas⟩

/-! ## Section 4: Exact Degree `n` via Forward Differences & Threshold (`PTF`) Degree -/

/-- One forward-difference step `(Δ q)(X) = q(X + 1) - q(X)` on `ℝ[X]`. -/
noncomputable def forwardDiffStep (q : Polynomial ℝ) : Polynomial ℝ :=
  q.comp (Polynomial.X + 1) - q

/-- `forwardDiffStep` vanishes on constant polynomials. -/
theorem forwardDiffStep_C (c : ℝ) : forwardDiffStep (Polynomial.C c) = 0 := by
  simp [forwardDiffStep]

/-- `forwardDiffStep` strictly decreases `natDegree` whenever `1 ≤ q.natDegree`. -/
theorem natDegree_forwardDiffStep_lt {q : Polynomial ℝ} (hq : 1 ≤ q.natDegree) :
    (forwardDiffStep q).natDegree < q.natDegree := by
  unfold forwardDiffStep
  have hlin : (Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hcomp_deg : (q.comp (Polynomial.X + 1)).natDegree = q.natDegree := by
    rw [Polynomial.natDegree_comp, hlin, mul_one]
  have hlc : (q.comp (Polynomial.X + 1)).leadingCoeff = q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by omega)]
    have hlc1 : (Polynomial.X + (1 : Polynomial ℝ)).leadingCoeff = 1 :=
      (by simpa using Polynomial.monic_X_add_C (1 : ℝ) : (Polynomial.X + (1 : Polynomial ℝ)).Monic).leadingCoeff
    rw [hlc1, one_pow, mul_one]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hq
    omega
  have hc0 : q.comp (Polynomial.X + 1) ≠ 0 := by
    intro h
    have hnd := congrArg Polynomial.natDegree h
    rw [hcomp_deg, Polynomial.natDegree_zero] at hnd
    omega
  have hdeg_eq : (q.comp (Polynomial.X + 1)).degree = q.degree := by
    rw [Polynomial.degree_eq_natDegree hc0, Polynomial.degree_eq_natDegree hq0, hcomp_deg]
  have hlt := Polynomial.degree_sub_lt_left hdeg_eq hc0 hlc
  rw [hdeg_eq, Polynomial.degree_eq_natDegree hq0] at hlt
  by_cases hsub0 : q.comp (Polynomial.X + 1) - q = 0
  · rw [hsub0, Polynomial.natDegree_zero]
    omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hsub0).mpr hlt

/-- Iterating `forwardDiffStep` `n` times kills every polynomial of degree `< n`. -/
theorem forwardDiffStep_iterate_eq_zero {n : ℕ} {q : Polynomial ℝ} (hq : q.natDegree < n) :
    forwardDiffStep^[n] q = 0 := by
  induction n generalizing q with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      rcases eq_or_ne q.natDegree 0 with h0 | hpos
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, forwardDiffStep_C]
        have hz : forwardDiffStep 0 = 0 := by simp [forwardDiffStep]
        clear h0 hq ih
        induction n with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply, hz, ihk]
      · have h1 : 1 ≤ q.natDegree := Nat.pos_of_ne_zero hpos
        have hlt := natDegree_forwardDiffStep_lt h1
        exact ih (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hq))

/-- Closed-form binomial expansion of `(forwardDiffStep^[n] q).eval t`. -/
theorem forwardDiffStep_iterate_eval (n : ℕ) (q : Polynomial ℝ) (t : ℝ) :
    (forwardDiffStep^[n] q).eval t =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * q.eval (t + j) := by
  induction n generalizing q t with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih (forwardDiffStep q) t]
      have hev_step : ∀ u : ℝ, (forwardDiffStep q).eval u = q.eval (u + 1) - q.eval u := by
        intro u
        simp [forwardDiffStep]
      simp_rw [hev_step]
      have hsplit1 : ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (q.eval (t + ↑j + 1) - q.eval (t + ↑j)) =
          (∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * q.eval (t + 1 + ↑j)) -
          (∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * q.eval (t + ↑j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show t + ↑j + 1 = t + 1 + ↑j by ring]
        ring
      rw [hsplit1, Finset.sum_range_succ, Finset.sum_range_succ' _ n]
      have hnorm : ∀ k : ℕ, t + 1 + (k : ℝ) = t + ((k + 1 : ℕ) : ℝ) := fun k => by
        push_cast; ring
      simp_rw [hnorm]
      simp only [Nat.cast_zero, add_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, Nat.sub_self, pow_zero, Nat.choose_self, one_mul]
      rw [Finset.sum_range_succ, Finset.sum_range_succ' _ n]
      have hbot : (-1 : ℝ) ^ (n + 1 - 0) * ((n + 1).choose 0 : ℝ) * q.eval (t + ((0 : ℕ) : ℝ)) =
          (-1 : ℝ) ^ (n + 1) * q.eval t := by
        simp
      have htop : (-1 : ℝ) ^ (n + 1 - (n + 1)) * ((n + 1).choose (n + 1) : ℝ) *
          q.eval (t + ((n + 1 : ℕ) : ℝ)) = q.eval (t + ((n + 1 : ℕ) : ℝ)) := by
        simp
      rw [hbot, htop]
      have hmid : (∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * q.eval (t + ((k + 1 : ℕ) : ℝ))) -
          (∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℝ) * q.eval (t + ((k + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) *
              q.eval (t + ((k + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < n := Finset.mem_range.mp hk
        have hexp : n + 1 - (k + 1) = n - k := by omega
        have hexp2 : n - k = (n - (k + 1)) + 1 := by omega
        have hpas : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
          norm_cast
        rw [hexp, hpas, hexp2, pow_succ]
        ring
      have hneg : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by simp [pow_succ]
      rw [hneg]
      linarith

/-- **Forward-Difference Vanishing Lemma (`forwardDiff_poly_zero`):**
For every polynomial `q : ℝ[X]` of degree `< n`, the alternating binomial sum
`∑_{j ≤ n} (-1)^{n - j} C(n, j) q(j)` is `0`. -/
theorem forwardDiff_poly_zero {n : ℕ} {q : Polynomial ℝ} (hq : q.natDegree < n) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * q.eval (j : ℝ) = 0 := by
  have h := forwardDiffStep_iterate_eval n q 0
  rw [forwardDiffStep_iterate_eq_zero hq, Polynomial.eval_zero] at h
  simpa using h.symm

/-- Exact alternating binomial sum for `1_{k ≤ j}` (`1 ≤ k ≤ n`): telescopes to
`(-1)^{n - k} C(n - 1, k - 1)`. -/
private theorem sum_alternating_choose_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (if k ≤ j then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le hkn
  rw [hn']
  have hsplit : ∑ j ∈ Finset.range (1 + m + n' + 1),
      (-1 : ℝ) ^ (1 + m + n' - j) * ((1 + m + n').choose j : ℝ) *
        (if 1 + m ≤ j then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.Ico (1 + m) (1 + m + n' + 1),
        (-1 : ℝ) ^ (1 + m + n' - j) * ((1 + m + n').choose j : ℝ) := by
    have hite : ∀ j, (-1 : ℝ) ^ (1 + m + n' - j) * ((1 + m + n').choose j : ℝ) *
        (if 1 + m ≤ j then (1 : ℝ) else 0) =
        if 1 + m ≤ j then (-1 : ℝ) ^ (1 + m + n' - j) * ((1 + m + n').choose j : ℝ) else 0 := by
      intro j
      split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit]
  let N := m + n'
  have hN : 1 + m + n' = N + 1 := by omega
  rw [hN]
  let F : ℕ → ℝ := fun j =>
    if 1 ≤ j then (-1 : ℝ) ^ (N + 1 - j) * (N.choose (j - 1) : ℝ) else 0
  have htel_general : ∀ a b : ℕ, a ≤ b →
      ∑ j ∈ Finset.Ico a b, (F j - F (j + 1)) = F a - F b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    subst hd
    induction d with
    | zero => simp
    | succ d ih =>
        rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
          ih (by omega)]
        ring
  have hterm' : ∀ j ∈ Finset.Ico (1 + m) (N + 2),
      (-1 : ℝ) ^ (N + 1 - j) * ((N + 1).choose j : ℝ) = F j - F (j + 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1.trans' (by omega)
    have hjle : j ≤ N + 1 := by
      have := (Finset.mem_Ico.mp hj).2
      omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
    have hpas : ((N + 1).choose (1 + j') : ℝ) = (N.choose j' : ℝ) + (N.choose (1 + j') : ℝ) := by
      norm_cast
      rw [show 1 + j' = j' + 1 by omega, Nat.choose_succ_succ]
    have hj1' : 1 ≤ 1 + j' := by omega
    have hj2' : 1 ≤ 1 + j' + 1 := by omega
    simp only [F, hj1', hj2', ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    rw [hpas]
    by_cases htop : 1 + j' = N + 1
    · have hcz : N.choose (1 + j') = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz]
      simp [htop]
    · have hexp : N + 1 - (1 + j') = (N + 1 - (1 + j' + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  have hIco : N + 1 + 1 = N + 2 := by omega
  rw [hIco]
  rw [Finset.sum_congr rfl hterm', htel_general (1 + m) (N + 2) (by omega)]
  have hFn : F (N + 2) = 0 := by
    have hcz : N.choose (N + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [F, show 1 ≤ N + 2 by omega, ↓reduceIte]
    rw [show N + 2 - 1 = N + 1 by omega, hcz]
    simp
  rw [hFn, sub_zero]
  simp only [F, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rfl

/-- Alternating binomial sum of a polynomial-approximating profile `g` equals `0` whenever
`univariateApproxDeg g n 0 < n`. Helper giving `exactDeg (evalSym g) = n` from `Δ^n g ≠ 0`. -/
theorem exactDeg_eq_n_of_forwardDiff_ne_zero {g : ℕ → Bool} {n : ℕ}
    (hdiff : ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (if g j then (1 : ℝ) else 0) ≠ 0) :
    exactDeg (evalSym g (n := n)) = n := by
  unfold exactDeg
  rw [approxDeg_eq_univariateApproxDeg g n (le_refl 0)]
  apply le_antisymm (univariateApproxDeg_le_n g n (le_refl 0)).2
  by_contra hlt
  push Not at hlt
  obtain ⟨hnonempty, _⟩ := univariateApproxDeg_le_n g n (le_refl 0)
  have hmem : HasUnivariateApproxDeg g n 0 (univariateApproxDeg g n 0) :=
    Nat.sInf_mem (⟨n, hnonempty⟩ : {d | HasUnivariateApproxDeg g n 0 d}.Nonempty)
  obtain ⟨q, hqdeg, hqapp⟩ := hmem
  have hqexact : ∀ j ≤ n, q.eval (j : ℝ) = if g j then 1 else 0 := fun j hj => by
    have hle := hqapp j hj
    rw [abs_nonpos_iff, sub_eq_zero] at hle
    exact hle
  have hzero := forwardDiff_poly_zero (hqdeg.trans_lt hlt)
  have heq : ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * q.eval (j : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (if g j then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hqexact j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [heq] at hzero
  exact hdiff hzero

/-- Exact degree of `Th^n_t` equals `n` for every `1 ≤ t ≤ n`. -/
theorem exactDeg_threshold {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    exactDeg (thresholdBoolFn n t) = n := by
  apply exactDeg_eq_n_of_forwardDiff_ne_zero
  have hsum := sum_alternating_choose_ge ht1 htn
  have hif : ∀ j, (if thresholdProfile t j then (1 : ℝ) else 0) = if t ≤ j then 1 else 0 := by
    intro j
    simp [thresholdProfile]
  simp_rw [hif, hsum]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

/-- Exact degree of `OR_n` equals `n` for every `1 ≤ n`. -/
theorem exactDeg_or {n : ℕ} (hn : 1 ≤ n) : exactDeg (orBoolFn n) = n := by
  have heq : orBoolFn n = thresholdBoolFn n 1 := by
    ext x
    simp only [orBoolFn, thresholdBoolFn, evalSym, orProfile, thresholdProfile, decide_eq_decide]
    omega
  rw [heq]
  exact exactDeg_threshold le_rfl hn

/-- Exact degree of `AND_n` equals `n` for every `1 ≤ n`. -/
theorem exactDeg_and {n : ℕ} (hn : 1 ≤ n) : exactDeg (andBoolFn n) = n := by
  have heq : andBoolFn n = thresholdBoolFn n n := by
    ext x
    simp [andBoolFn, thresholdBoolFn, evalSym, andProfile, thresholdProfile]
  rw [heq]
  exact exactDeg_threshold hn le_rfl

/-- Exact degree of `EXACT_t^n` equals `n` for every `t ≤ n`. -/
theorem exactDeg_exact {n t : ℕ} (htn : t ≤ n) : exactDeg (exactBoolFn n t) = n := by
  apply exactDeg_eq_n_of_forwardDiff_ne_zero
  have hif : ∀ j, (if exactProfile t j then (1 : ℝ) else 0) = if j = t then (1 : ℝ) else 0 := by
    intro j
    simp [exactProfile]
  simp_rw [hif]
  have hsingle : ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (if j = t then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ (n - t) * (n.choose t : ℝ) := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hjt
      simp [hjt]
    · intro hnt
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le htn)) hnt
  rw [hsingle]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.choose_pos htn).ne')

/-- Exact degree of `PARITY_n` equals `n` for every `1 ≤ n`. -/
theorem exactDeg_parity {n : ℕ} (hn : 1 ≤ n) : exactDeg (parityBoolFn n) = n := by
  apply exactDeg_eq_n_of_forwardDiff_ne_zero
  have hval : ∀ j : ℕ, (if parityProfile j then (1 : ℝ) else 0) = (1 - (-1 : ℝ) ^ j) / 2 := by
    intro j
    unfold parityProfile
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · rw [hj]
      have hev : Even j := Nat.even_iff.mpr hj
      simp [hev.neg_one_pow]
    · rw [hj]
      have hod : Odd j := Nat.odd_iff.mpr hj
      simp [hod.neg_one_pow]
  simp_rw [hval]
  have hsum_alt : ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) = 0 := by
    have h0 := forwardDiff_poly_zero (n := n) (q := 1) (by simpa using (by omega : 0 < n))
    simpa using h0
  have hsum_pow : ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ n * (2 : ℝ) ^ n := by
    have hcongr : ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (-1 : ℝ) ^ j =
        (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (-1 : ℝ) ^ j
          = ((-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ j) * (n.choose j : ℝ) := by ring
        _ = (-1 : ℝ) ^ ((n - j) + j) * (n.choose j : ℝ) := by rw [← pow_add]
        _ = (-1 : ℝ) ^ n * (n.choose j : ℝ) := by rw [Nat.sub_add_cancel hjle]
    rw [hcongr]
    congr 1
    norm_cast
    exact Nat.sum_range_choose n
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * ((1 - (-1 : ℝ) ^ j) / 2) =
      (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) -
       ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (-1 : ℝ) ^ j) / 2 := by
    rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, hsum_alt, hsum_pow, zero_sub]
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num)))) (by norm_num)

/-- Every threshold function `Th^n_t` has polynomial threshold (sign-representing) degree `≤ 1`. -/
theorem ptfDeg_threshold_le_one (n t : ℕ) :
    HasPTFDeg (thresholdBoolFn n t) 1 ∧ ptfDeg (thresholdBoolFn n t) ≤ 1 := by
  let q : Polynomial ℝ := Polynomial.X - Polynomial.C ((t : ℝ) - 1 / 2)
  have hqdeg : q.natDegree ≤ 1 := by
    dsimp only [q]
    exact (Polynomial.natDegree_X_sub_C _).le
  obtain ⟨hpdeg, hpeval, _⟩ := univariate_to_sym_multivariate_approx n q
  have hsign : SignReps (liftUniPoly n q) (thresholdBoolFn n t) := by
    intro x
    rw [hpeval x]
    dsimp only [q, thresholdBoolFn, evalSym, thresholdProfile]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases ht : t ≤ hammingWeight x
    · simp only [ht, decide_true, ↓reduceIte]
      have hle : (t : ℝ) ≤ (hammingWeight x : ℝ) := Nat.cast_le.mpr ht
      linarith
    · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt : hammingWeight x + 1 ≤ t := by omega
      have hle : (hammingWeight x : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hlt
      linarith
  have hhas : HasPTFDeg (thresholdBoolFn n t) 1 := ⟨liftUniPoly n q, hpdeg.trans hqdeg, hsign⟩
  exact ⟨hhas, Nat.sInf_le hhas⟩

/-- Non-constant threshold functions (`1 ≤ t ≤ n`) have exact PTF degree `1`. -/
theorem ptfDeg_threshold_eq_one {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ptfDeg (thresholdBoolFn n t) = 1 := by
  apply le_antisymm (ptfDeg_threshold_le_one n t).2
  by_contra hlt
  have h0 : ptfDeg (thresholdBoolFn n t) = 0 := by omega
  have hmem : HasPTFDeg (thresholdBoolFn n t) 0 := by
    rw [← h0]
    exact Nat.sInf_mem (⟨1, (ptfDeg_threshold_le_one n t).1⟩ : {d | HasPTFDeg (thresholdBoolFn n t) d}.Nonempty)
  obtain ⟨p, hpdeg, hpsign⟩ := hmem
  have hpdeg0 : p.totalDegree = 0 := Nat.le_zero.mp hpdeg
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hpdeg0
  have htrue := hpsign (stdWord n t)
  have hfalse := hpsign (stdWord n (t - 1))
  have ht_eval : thresholdBoolFn n t (stdWord n t) = true := by
    simp [thresholdBoolFn, evalSym, thresholdProfile, hammingWeight_stdWord_of_le htn]
  have hf_eval : thresholdBoolFn n t (stdWord n (t - 1)) = false := by
    have h1 : t - 1 ≤ n := by omega
    simp only [thresholdBoolFn, evalSym, thresholdProfile, hammingWeight_stdWord_of_le h1,
      decide_eq_false_iff_not]
    omega
  rw [hpdeg0] at htrue hfalse
  simp only [ht_eval, hf_eval, ↓reduceIte, Bool.false_eq_true, MvPolynomial.eval_C] at htrue hfalse
  linarith

/-- Every `EXACT_t^n` function has polynomial threshold (sign-representing) degree `≤ 2`. -/
theorem ptfDeg_exact_le_two (n t : ℕ) :
    HasPTFDeg (exactBoolFn n t) 2 ∧ ptfDeg (exactBoolFn n t) ≤ 2 := by
  let q : Polynomial ℝ := Polynomial.C (1 / 4 : ℝ) - (Polynomial.X - Polynomial.C (t : ℝ)) ^ 2
  have hqdeg : q.natDegree ≤ 2 := by
    dsimp only [q]
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
    refine (Polynomial.natDegree_pow_le).trans ?_
    simpa using Nat.mul_le_mul_left 2 (Polynomial.natDegree_X_sub_C (t : ℝ)).le
  obtain ⟨hpdeg, hpeval, _⟩ := univariate_to_sym_multivariate_approx n q
  have hsign : SignReps (liftUniPoly n q) (exactBoolFn n t) := by
    intro x
    rw [hpeval x]
    dsimp only [q, exactBoolFn, evalSym, exactProfile]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases ht : hammingWeight x = t
    · simp only [ht, decide_true, ↓reduceIte]
      norm_num
    · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne : (hammingWeight x : ℤ) ≠ (t : ℤ) := by omega
      have h1 : (1 : ℤ) ≤ |((hammingWeight x : ℤ) - (t : ℤ))| :=
        Int.one_le_abs (sub_ne_zero.mpr hne)
      have h1r : (1 : ℝ) ≤ |((hammingWeight x : ℝ) - (t : ℝ))| := by
        exact_mod_cast h1
      have hsq : (1 : ℝ) ≤ ((hammingWeight x : ℝ) - t) ^ 2 := by
        calc
          (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ |((hammingWeight x : ℝ) - t)| ^ 2 := pow_le_pow_left₀ (by norm_num) h1r 2
          _ = ((hammingWeight x : ℝ) - t) ^ 2 := sq_abs _
      linarith
  have hhas : HasPTFDeg (exactBoolFn n t) 2 := ⟨liftUniPoly n q, hpdeg.trans hqdeg, hsign⟩
  exact ⟨hhas, Nat.sInf_le hhas⟩

/-- Majority `MAJ_n` (`1 ≤ n`) has exact PTF degree `1`. -/
theorem ptfDeg_majority_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ptfDeg (majorityBoolFn n) = 1 := by
  have heq : majorityBoolFn n = thresholdBoolFn n (n / 2 + 1) := by
    ext x
    simp only [majorityBoolFn, thresholdBoolFn, evalSym, majorityProfile, thresholdProfile,
      decide_eq_decide]
    omega
  rw [heq]
  exact ptfDeg_threshold_eq_one (by omega) (by omega)

end PNP.PaturiSymApprox

