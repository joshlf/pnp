/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.MZ13RegularPTFAndInvarianceCore

/-!
# Critical-Index & Decision-Tree Regularity Lemma (`MZ13DecisionTreeRegularityCore`)

This module formalizes the critical-index structure theorem for halfspaces (Servedio 2007;
Diakonikolas–Servedio–Tan–Wan 2010; Meka–Zuckerman 2013, *SIAM J. Comput.* 42(3):1275–1301,
`doi:10.1137/100811623`) and its degree-`d` decision-tree regularity extension for multilinear
polynomials:

1. **Decreasing-Magnitude Sorting, Critical Index, & Geometric Tail Decay (`Section 1`):**
   - `SortedAbsDesc`, `sortAbsDescPerm`, `tailSqNorm`, `TailRegular`, `criticalIndex`, and
     `criticalIndexOf`.
   - Exact geometric tail decay before the critical index (`tailSqNorm_geometric_decay`:
     `tailSqNorm v b ≤ (1 - τ^2)^(b - a) * tailSqNorm v a`) and elementary dyadic decay without
     transcendentals (`one_sub_pow_le_inv_two_pow`).
2. **Erdős–Littlewood–Offord Anti-Concentration via Sperner's Theorem (`Section 2`):**
   - Unconditional proof of Erdős's Littlewood–Offord bound (`littlewood_offord_anticonc`:
     if `∀ j : Fin r, B ≤ |v j|` with `B > 0` and `r ≥ 1`, then
     `Pr_U[|∑ v_j x_j - θ| ≤ B / 2] ≤ 1 / √r`) from Mathlib's `IsAntichain.sperner` and M1's
     `binom_div_two_pow_le_inv_sqrt`, plus prefix averaging (`littlewood_offord_prefix_anticonc`).
3. **Critical-Index Dichotomy & Head-Dominance Theorem for Halfspaces (`Section 3`):**
   - Coordinate-subset restriction `restrictHalfspace` preserving `τ`-regularity when fixing the
     top `κ = criticalIndexOf h.w τ` heaviest coordinates (`restrictHalfspace_regular_of_criticalIndex`).
   - Explicit cutoff `criticalCutoff τ ε = O(1 / ε^2 + (1 / τ^2) * log(1 / (τ^2 * ε)))` and
     unconditional determination / fooling when `criticalCutoff τ ε ≤ criticalIndexOf h.w τ`
     (`halfspace_large_criticalIndex_determined`, `halfspace_large_criticalIndex_fooled`),
     unified in `halfspace_critical_index_regularity_dichotomy`.
4. **Degree-`d` Multilinear Polynomial Restriction & DSTW Decision-Tree Regularity (`Section 4`):**
   - Exact coordinate restriction `MultilinearPoly.restrictCoord`, evaluation correctness, and the
     exact expected total-influence drop identity:
     `((p.restrictCoord i true).totalInfluence + (p.restrictCoord i false).totalInfluence) / 2 =
       p.totalInfluence - p.influence i`.
   - Adaptive regularity decision tree `RegTree n` (`buildRegTree`) proving exponential decay of
     expected irregular-leaf total influence and variance (`buildRegTree_irreg_totalInfluence_le`,
     `buildRegTree_irreg_variance_le`) and the three-way regular / low-variance / small-exception
     classification (`poly_dstw_regularity_tree`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MZ13DecisionTreeRegularityCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.MZ13RegularPTFAndInvarianceCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Decreasing-Magnitude Sorting, Critical Index, & Geometric Tail Decay -/

section CriticalIndex

/-- A real weight vector `v : Fin n → ℝ` is sorted in nonincreasing order of magnitude `|v i|`. -/
def SortedAbsDesc {n : Nat} (v : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i ≤ j → |v j| ≤ |v i|

/-- Canonical permutation sorting `w : Fin n → ℝ` into nonincreasing magnitude order `|w (σ i)|`. -/
noncomputable def sortAbsDescPerm {n : Nat} (w : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n => -|w i|)

/-- Composing `w` with `sortAbsDescPerm w` produces a `SortedAbsDesc` weight vector. -/
theorem sortedAbsDesc_comp_sortAbsDescPerm {n : Nat} (w : Fin n → ℝ) :
    SortedAbsDesc (w ∘ sortAbsDescPerm w) := by
  intro i j hij
  have hmono : Monotone ((fun k : Fin n => -|w k|) ∘ sortAbsDescPerm w) :=
    Tuple.monotone_sort (fun k : Fin n => -|w k|)
  have h := hmono hij
  dsimp only [Function.comp_apply] at h ⊢
  linarith

/-- Squared `L2` tail energy `∑_{i ≥ k} v_i^2` after the first `k` coordinates. -/
def tailSqNorm {n : Nat} (v : Fin n → ℝ) (k : Nat) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), (v i) ^ 2

/-- Tail squared norm is always nonnegative. -/
theorem tailSqNorm_nonneg {n : Nat} (v : Fin n → ℝ) (k : Nat) : 0 ≤ tailSqNorm v k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `tailSqNorm v 0` equals the full squared norm `∑_i v_i^2`. -/
@[simp] theorem tailSqNorm_zero {n : Nat} (v : Fin n → ℝ) :
    tailSqNorm v 0 = ∑ i : Fin n, (v i) ^ 2 := by
  unfold tailSqNorm
  have hall : Finset.univ.filter (fun i : Fin n => 0 ≤ i.1) = Finset.univ := by ext i; simp
  rw [hall]

/-- `tailSqNorm v k` vanishes whenever `n ≤ k`. -/
theorem tailSqNorm_eq_zero_of_ge {n : Nat} (v : Fin n → ℝ) {k : Nat} (hk : n ≤ k) :
    tailSqNorm v k = 0 := by
  unfold tailSqNorm
  have hempty : Finset.univ.filter (fun i : Fin n => k ≤ i.1) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.sum_empty]

/-- Splitting off index `k < n` from `tailSqNorm v k`. -/
theorem tailSqNorm_step {n : Nat} (v : Fin n → ℝ) {k : Nat} (hk : k < n) :
    tailSqNorm v k = (v ⟨k, hk⟩) ^ 2 + tailSqNorm v (k + 1) := by
  unfold tailSqNorm
  have hset : Finset.univ.filter (fun i : Fin n => k ≤ i.1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnin : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1) := by simp
  rw [hset, Finset.sum_insert hnin]

/-- Monotonicity of `tailSqNorm` in `k`: larger `k` yields smaller or equal tail norm. -/
theorem tailSqNorm_antitone {n : Nat} (v : Fin n → ℝ) {a b : Nat} (hab : a ≤ b) :
    tailSqNorm v b ≤ tailSqNorm v a := by
  unfold tailSqNorm
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hab (Finset.mem_filter.mp hi).2⟩

/-- Predicate stating that the tail `{i : Fin n | k ≤ i.1}` of `v` is `τ`-regular. -/
def TailRegular {n : Nat} (v : Fin n → ℝ) (k : Nat) (τ : ℝ) : Prop :=
  ∀ i : Fin n, k ≤ i.1 → (v i) ^ 2 ≤ τ ^ 2 * tailSqNorm v k

/-- Every vector is vacuously `TailRegular` at `k = n` (empty tail). -/
theorem tailRegular_n {n : Nat} (v : Fin n → ℝ) (τ : ℝ) : TailRegular v n τ := by
  intro i hi
  omega

/-- Every vector admits some `k ≤ n` where `TailRegular v k τ` holds. -/
theorem exists_tailRegular {n : Nat} (v : Fin n → ℝ) (τ : ℝ) :
    ∃ k : Nat, TailRegular v k τ :=
  ⟨n, tailRegular_n v τ⟩

/-- The **critical index** `κ(v, τ)` of a weight vector `v`: the least `k` such that the tail
`{i | k ≤ i.1}` is `τ`-regular. -/
noncomputable def criticalIndex {n : Nat} (v : Fin n → ℝ) (τ : ℝ) : Nat :=
  letI := Classical.decPred (fun k : Nat => TailRegular v k τ)
  Nat.find (exists_tailRegular v τ)

/-- `criticalIndex v τ ≤ n`. -/
theorem criticalIndex_le_n {n : Nat} (v : Fin n → ℝ) (τ : ℝ) :
    criticalIndex v τ ≤ n := by
  unfold criticalIndex
  let _ := Classical.decPred (fun k : Nat => TailRegular v k τ)
  exact Nat.find_min' (exists_tailRegular v τ) (tailRegular_n v τ)

/-- The tail starting at `criticalIndex v τ` is `τ`-regular. -/
theorem criticalIndex_spec {n : Nat} (v : Fin n → ℝ) (τ : ℝ) :
    TailRegular v (criticalIndex v τ) τ := by
  unfold criticalIndex
  let _ := Classical.decPred (fun k : Nat => TailRegular v k τ)
  exact Nat.find_spec (exists_tailRegular v τ)

/-- Every `k < criticalIndex v τ` fails `TailRegular v k τ`. -/
theorem not_tailRegular_of_lt_criticalIndex {n : Nat} (v : Fin n → ℝ) (τ : ℝ) {k : Nat}
    (hk : k < criticalIndex v τ) : ¬ TailRegular v k τ := by
  unfold criticalIndex at hk
  let _ := Classical.decPred (fun k : Nat => TailRegular v k τ)
  exact Nat.find_min (exists_tailRegular v τ) hk

/-- Critical index of an arbitrary (unsorted) weight vector `w : Fin n → ℝ`, computed after
sorting coordinates in decreasing order of `|w i|`. -/
noncomputable def criticalIndexOf {n : Nat} (w : Fin n → ℝ) (τ : ℝ) : Nat :=
  criticalIndex (w ∘ sortAbsDescPerm w) τ

/-- `criticalIndexOf w τ ≤ n`. -/
theorem criticalIndexOf_le_n {n : Nat} (w : Fin n → ℝ) (τ : ℝ) :
    criticalIndexOf w τ ≤ n :=
  criticalIndex_le_n _ τ

/-- Before the critical index of a `SortedAbsDesc` vector, the leading tail weight strictly
exceeds `τ * √(tailSqNorm v k)`, forcing a `(1 - τ^2)` multiplicative drop in tail energy. -/
theorem head_sq_gt_and_tail_drop {n : Nat} {v : Fin n → ℝ} (hsort : SortedAbsDesc v) {τ : ℝ}
    {k : Nat} (hk : k < criticalIndex v τ) :
    ∃ hkn : k < n,
      τ ^ 2 * tailSqNorm v k < (v ⟨k, hkn⟩) ^ 2 ∧
      tailSqNorm v (k + 1) ≤ (1 - τ ^ 2) * tailSqNorm v k := by
  have hkn : k < n := lt_of_lt_of_le hk (criticalIndex_le_n v τ)
  refine ⟨hkn, ?_, ?_⟩
  · have hnot := not_tailRegular_of_lt_criticalIndex v τ hk
    unfold TailRegular at hnot
    push Not at hnot
    obtain ⟨i, hik, hgt⟩ := hnot
    have hle : (v i) ^ 2 ≤ (v ⟨k, hkn⟩) ^ 2 := by
      have habs : |v i| ≤ |v ⟨k, hkn⟩| := hsort ⟨k, hkn⟩ i (Fin.le_def.mpr hik)
      rw [← sq_abs (v i), ← sq_abs (v ⟨k, hkn⟩)]
      exact sq_le_sq' (by linarith [abs_nonneg (v i), abs_nonneg (v ⟨k, hkn⟩)]) habs
    linarith
  · have hnot := not_tailRegular_of_lt_criticalIndex v τ hk
    unfold TailRegular at hnot
    push Not at hnot
    obtain ⟨i, hik, hgt⟩ := hnot
    have hle : (v i) ^ 2 ≤ (v ⟨k, hkn⟩) ^ 2 := by
      have habs : |v i| ≤ |v ⟨k, hkn⟩| := hsort ⟨k, hkn⟩ i (Fin.le_def.mpr hik)
      rw [← sq_abs (v i), ← sq_abs (v ⟨k, hkn⟩)]
      exact sq_le_sq' (by linarith [abs_nonneg (v i), abs_nonneg (v ⟨k, hkn⟩)]) habs
    have hstep := tailSqNorm_step v hkn
    linarith

/-- **Geometric Tail Decay before the Critical Index:**
For any `SortedAbsDesc` vector `v`, `0 < τ ≤ 1`, and `a ≤ b ≤ criticalIndex v τ`:
`tailSqNorm v b ≤ (1 - τ^2)^(b - a) * tailSqNorm v a`. -/
theorem tailSqNorm_geometric_decay {n : Nat} {v : Fin n → ℝ} (hsort : SortedAbsDesc v)
    {τ : ℝ} (hτ1 : τ ^ 2 ≤ 1) {a b : Nat} (hab : a ≤ b) (hb : b ≤ criticalIndex v τ) :
    tailSqNorm v b ≤ (1 - τ ^ 2) ^ (b - a) * tailSqNorm v a := by
  have haux : ∀ d : Nat, a + d ≤ criticalIndex v τ →
      tailSqNorm v (a + d) ≤ (1 - τ ^ 2) ^ d * tailSqNorm v a := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hd
        have hlt : a + d < criticalIndex v τ := by omega
        obtain ⟨_, _, hdrop⟩ := head_sq_gt_and_tail_drop hsort hlt
        have hih := ih (by omega)
        have hnn : 0 ≤ 1 - τ ^ 2 := sub_nonneg.mpr hτ1
        calc
          tailSqNorm v (a + (d + 1)) = tailSqNorm v ((a + d) + 1) := by rw [Nat.add_assoc]
          _ ≤ (1 - τ ^ 2) * tailSqNorm v (a + d) := hdrop
          _ ≤ (1 - τ ^ 2) * ((1 - τ ^ 2) ^ d * tailSqNorm v a) :=
              mul_le_mul_of_nonneg_left hih hnn
          _ = (1 - τ ^ 2) ^ (d + 1) * tailSqNorm v a := by rw [pow_succ']; ring
  have h := haux (b - a) (by omega)
  rwa [Nat.add_sub_of_le hab] at h

/-- Elementary Bernoulli inequality on `[0, ∞)`: `1 + k * x ≤ (1 + x)^k` for `0 ≤ x`. -/
theorem one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) (k : Nat) :
    1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      nlinarith

/-- Elementary decay without `exp`: if `0 < x ≤ 1`, then `(1 - x) ^ ⌈1 / x⌉ ≤ 1 / 2`. -/
theorem one_sub_pow_ceil_inv_le_half {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - x) ^ (Nat.ceil (1 / x)) ≤ 1 / 2 := by
  set m := Nat.ceil (1 / x)
  have hm : 1 / x ≤ (m : ℝ) := Nat.le_ceil (1 / x)
  have hmx : 1 ≤ (m : ℝ) * x := (div_le_iff₀ hx0).mp hm
  have hbern : 2 ≤ (1 + x) ^ m := by
    have := one_add_mul_le_pow (le_of_lt hx0) m
    linarith
  have hprod : (1 - x) ^ m * (1 + x) ^ m ≤ 1 := by
    rw [← mul_pow]
    have h1 : (1 - x) * (1 + x) = 1 - x ^ 2 := by ring
    rw [h1]
    have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hle : 1 - x ^ 2 ≤ 1 := by nlinarith
    exact pow_le_one₀ hnn hle
  have hpos : 0 < (1 + x) ^ m := by positivity
  have hnn_lhs : 0 ≤ (1 - x) ^ m := pow_nonneg (sub_nonneg.mpr hx1) m
  nlinarith

/-- Iterated elementary dyadic decay: for `0 < x ≤ 1` and any `s : Nat`,
`(1 - x) ^ (s * ⌈1 / x⌉) ≤ (1 / 2) ^ s`. -/
theorem one_sub_pow_le_inv_two_pow {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (s : Nat) :
    (1 - x) ^ (s * Nat.ceil (1 / x)) ≤ (1 / 2 : ℝ) ^ s := by
  rw [Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx1) _)
    (one_sub_pow_ceil_inv_le_half hx0 hx1) s

end CriticalIndex

/-! ## Section 2: Erdős–Littlewood–Offord Anti-Concentration via Sperner's Theorem -/

section LittlewoodOfford

/-- **Erdős's Littlewood–Offord Anti-Concentration Theorem:**
For `r ≥ 1`, weights `v : Fin r → ℝ` with `∀ j, B ≤ |v j|` (`B > 0`), and any target `θ : ℝ`:
`Pr_{x ~ U_r}[|∑_j v_j pm(x_j) - θ| ≤ B / 2] ≤ 1 / √r`. -/
theorem littlewood_offord_anticonc {r : Nat} (hr : 1 ≤ r) (v : Fin r → ℝ) {B : ℝ} (hB : 0 < B)
    (hv : ∀ j : Fin r, B ≤ |v j|) (θ : ℝ) :
    letI := Classical.decPred (fun x : Fin r → Bool => |∑ j : Fin r, v j * pm (x j) - θ| ≤ B / 2)
    probEventR (unifDist (Fin r → Bool))
      (fun x => decide (|∑ j : Fin r, v j * pm (x j) - θ| ≤ B / 2)) ≤ 1 / Real.sqrt r := by
  let P : (Fin r → Bool) → Prop := fun x => |∑ j : Fin r, v j * pm (x j) - θ| ≤ B / 2
  let _ : DecidablePred P := Classical.decPred P
  let w : Fin r → ℝ := fun j => |v j|
  let flipSign : (Fin r → Bool) ≃ (Fin r → Bool) :=
    { toFun := fun x j => if 0 ≤ v j then x j else !(x j)
      invFun := fun x j => if 0 ≤ v j then x j else !(x j)
      left_inv := fun x => by funext j; by_cases h : 0 ≤ v j <;> simp [h]
      right_inv := fun x => by funext j; by_cases h : 0 ≤ v j <;> simp [h] }
  have hflip_sum : ∀ x : Fin r → Bool,
      (∑ j : Fin r, v j * pm (flipSign x j)) = ∑ j : Fin r, w j * pm (x j) := by
    intro x
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [flipSign, w, Equiv.coe_fn_mk]
    by_cases h : 0 ≤ v j
    · simp only [h, ↓reduceIte, abs_of_nonneg h]
    · simp only [h, ↓reduceIte, abs_of_neg (lt_of_not_ge h)]
      cases x j <;> simp [pm]
  let toSet : (Fin r → Bool) ≃ Finset (Fin r) :=
    { toFun := fun x => Finset.univ.filter (fun j => x j = true)
      invFun := fun S j => decide (j ∈ S)
      left_inv := fun x => by funext j; simp
      right_inv := fun S => by ext j; simp }
  let Lset : Finset (Fin r) → ℝ := fun S => ∑ j : Fin r, w j * pm (toSet.symm S j)
  let 𝒜 : Finset (Finset (Fin r)) :=
    Finset.univ.filter (fun S : Finset (Fin r) => |Lset S - θ| ≤ B / 2)
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe 𝒜) := by
    intro S hS T hT hne hsub
    have hS_in : |Lset S - θ| ≤ B / 2 := (Finset.mem_filter.mp hS).2
    have hT_in : |Lset T - θ| ≤ B / 2 := (Finset.mem_filter.mp hT).2
    have hstrict : (T \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.Subset.antisymm hsub hempty)
    obtain ⟨j₀, hj₀⟩ := hstrict
    have hdiff_eq : Lset T - Lset S = ∑ j ∈ T \ S, 2 * w j := by
      dsimp only [Lset]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin r,
          w j * pm (toSet.symm T j) - w j * pm (toSet.symm S j) =
            if j ∈ T \ S then 2 * w j else 0 := by
        intro j
        by_cases hjS : j ∈ S
        · have hjT : j ∈ T := hsub hjS
          have hnin : j ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 hjS
          simp [toSet, hjS, hjT, hnin]
        · by_cases hjT : j ∈ T
          · have hin : j ∈ T \ S := Finset.mem_sdiff.mpr ⟨hjT, hjS⟩
            simp only [toSet, Equiv.coe_fn_symm_mk, decide_eq_true hjT, decide_eq_false hjS,
              hin, ↓reduceIte]
            norm_num [pm]; ring
          · have hnin : j ∉ T \ S := fun h => hjT (Finset.mem_sdiff.mp h).1
            simp [toSet, hjS, hjT, hnin]
      simp_rw [hterm, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun j : Fin r => j ∈ T \ S) = T \ S := by ext j; simp
      rw [hf]
    have hge_2B : 2 * B ≤ Lset T - Lset S := by
      rw [hdiff_eq]
      calc
        2 * B ≤ 2 * w j₀ := by dsimp only [w]; linarith [hv j₀]
        _ ≤ ∑ j ∈ T \ S, 2 * w j :=
            Finset.single_le_sum (f := fun j => 2 * w j) (fun j _ => by dsimp only [w]; linarith [hv j]) hj₀
    have hle_B : Lset T - Lset S ≤ B := by
      have h1 := (abs_le.mp hS_in).1
      have h2 := (abs_le.mp hT_in).2
      linarith
    linarith
  have hsperner : 𝒜.card ≤ Nat.choose r (r / 2) := by
    have h := hanti.sperner
    simpa [Fintype.card_fin] using h
  rw [probEventR_eq_expectR, expectR_unifDist]
  have hcard_cube : (Fintype.card (Fin r → Bool) : ℝ) = (2 : ℝ) ^ r := by
    simp [Fintype.card_pi]
  rw [hcard_cube]
  have hsum_eq :
      (∑ x : Fin r → Bool, if decide (P x) = true then (1 : ℝ) else 0) = (𝒜.card : ℝ) := by
    rw [← Equiv.sum_comp flipSign]
    rw [← Equiv.sum_comp toSet.symm]
    have hterm : ∀ S : Finset (Fin r),
        (if decide (P (flipSign (toSet.symm S))) = true then (1 : ℝ) else 0) =
          if S ∈ 𝒜 then 1 else 0 := by
      intro S
      have hiff : P (flipSign (toSet.symm S)) ↔ S ∈ 𝒜 := by
        dsimp only [P, 𝒜, Lset]
        rw [hflip_sum (toSet.symm S)]
        simp
      by_cases h : S ∈ 𝒜
      · rw [decide_eq_true (hiff.mpr h), ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
          ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      · rw [decide_eq_false (mt hiff.mp h),
          ite_eq_right_iff.mpr (fun hn => absurd hn Bool.false_ne_true),
          ite_eq_right_iff.mpr (fun hn => absurd hn h)]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hf : Finset.univ.filter (fun S : Finset (Fin r) => S ∈ 𝒜) = 𝒜 := by ext S; simp
    rw [hf]
  rw [hsum_eq]
  calc
    (𝒜.card : ℝ) / (2 : ℝ) ^ r ≤ (Nat.choose r (r / 2) : ℝ) / (2 : ℝ) ^ r :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsperner) (by positivity)
    _ ≤ 1 / Real.sqrt r := binom_div_two_pow_le_inv_sqrt hr (r / 2)

/-- **Prefix-Averaged Littlewood–Offord Anti-Concentration:**
If `1 ≤ r ≤ K` and the first `r` coordinates of `v : Fin K → ℝ` satisfy `B ≤ |v j|` (`B > 0`),
then `Pr_{x ~ U_K}[|∑_{j : Fin K} v_j pm(x_j) - θ| ≤ B / 2] ≤ 1 / √r`. -/
theorem littlewood_offord_prefix_anticonc {r K : Nat} (hr : 1 ≤ r) (hrK : r ≤ K)
    (v : Fin K → ℝ) {B : ℝ} (hB : 0 < B)
    (hv : ∀ j : Fin K, j.1 < r → B ≤ |v j|) (θ : ℝ) :
    letI := Classical.decPred (fun x : Fin K → Bool => |∑ j : Fin K, v j * pm (x j) - θ| ≤ B / 2)
    probEventR (unifDist (Fin K → Bool))
      (fun x => decide (|∑ j : Fin K, v j * pm (x j) - θ| ≤ B / 2)) ≤ 1 / Real.sqrt r := by
  let P : (Fin K → Bool) → Prop := fun x => |∑ j : Fin K, v j * pm (x j) - θ| ≤ B / 2
  let _ : DecidablePred P := Classical.decPred P
  let e : ((Fin r → Bool) × ({j : Fin K // r ≤ j.1} → Bool)) ≃ (Fin K → Bool) :=
    { toFun := fun ⟨a, b⟩ j => if hj : j.1 < r then a ⟨j.1, hj⟩ else b ⟨j, Nat.le_of_not_lt hj⟩
      invFun := fun x => (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hrK⟩, fun j => x j.1)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext j; simp [j.isLt]
        · funext j; simp [Nat.not_lt.mpr j.2]
      right_inv := fun x => by
        funext j; by_cases hj : j.1 < r <;> simp [hj] }
  let v1 : Fin r → ℝ := fun j => v ⟨j.1, lt_of_lt_of_le j.isLt hrK⟩
  have hsplit : ∀ (a : Fin r → Bool) (b : {j : Fin K // r ≤ j.1} → Bool),
      (∑ j : Fin K, v j * pm (e (a, b) j)) =
        (∑ j : Fin r, v1 j * pm (a j)) +
          ∑ j : {j : Fin K // r ≤ j.1}, v j.1 * pm (b j) := by
    intro a b
    have hunion : (Finset.univ : Finset (Fin K)) =
        Finset.univ.filter (fun j : Fin K => j.1 < r) ∪
          Finset.univ.filter (fun j : Fin K => r ≤ j.1) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin K => j.1 < r))
        (Finset.univ.filter (fun j : Fin K => r ≤ j.1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt hrK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun j hj => by
          have hlt : j.1 < r := (Finset.mem_filter.mp hj).2
          simp [e, v1, hlt])
    · refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : Fin K // r ≤ j.1}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => congrArg Subtype.val heq)
        (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun j hj => by
          have hge : r ≤ j.1 := (Finset.mem_filter.mp hj).2
          simp [e, Nat.not_lt.mpr hge])
  rw [probEventR_eq_expectR]
  have hprod_unif :
      expectR (unifDist (Fin K → Bool)) (fun x => if decide (P x) = true then (1 : ℝ) else 0) =
        expectR (unifDist ({j : Fin K // r ≤ j.1} → Bool)) (fun b =>
          expectR (unifDist (Fin r → Bool)) (fun a =>
            if decide (P (e (a, b))) = true then (1 : ℝ) else 0)) := by
    rw [expectR_unifDist]
    have hcard : Fintype.card (Fin K → Bool) =
        Fintype.card (Fin r → Bool) * Fintype.card ({j : Fin K // r ≤ j.1} → Bool) := by
      rw [← Fintype.card_prod, ← Fintype.card_congr e]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, hcard]
    simp_rw [expectR_unifDist]
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    rw [div_div, mul_comm (Fintype.card (Fin r → Bool) : ℝ)]
  rw [hprod_unif]
  have hle_const : ∀ b : {j : Fin K // r ≤ j.1} → Bool,
      expectR (unifDist (Fin r → Bool)) (fun a =>
        if decide (P (e (a, b))) = true then (1 : ℝ) else 0) ≤ 1 / Real.sqrt r := by
    intro b
    let θ' : ℝ := θ - ∑ j : {j : Fin K // r ≤ j.1}, v j.1 * pm (b j)
    let P1 : (Fin r → Bool) → Prop := fun a => |∑ j : Fin r, v1 j * pm (a j) - θ'| ≤ B / 2
    let _ : DecidablePred P1 := Classical.decPred P1
    have hlo := littlewood_offord_anticonc hr v1 hB (fun j => hv _ j.isLt) θ'
    rw [probEventR_eq_expectR] at hlo
    have heq : expectR (unifDist (Fin r → Bool))
        (fun a => if decide (P (e (a, b))) = true then (1 : ℝ) else 0) =
        expectR (unifDist (Fin r → Bool))
          (fun a => if decide (P1 a) = true then (1 : ℝ) else 0) := by
      refine congrArg (expectR _) (funext fun a => ?_)
      have hiff : P (e (a, b)) ↔ P1 a := by
        dsimp only [P, P1, θ']
        rw [hsplit a b]
        have hsub : (∑ j : Fin r, v1 j * pm (a j)) +
            (∑ j : {j : Fin K // r ≤ j.1}, v j.1 * pm (b j)) - θ =
            (∑ j : Fin r, v1 j * pm (a j)) -
              (θ - ∑ j : {j : Fin K // r ≤ j.1}, v j.1 * pm (b j)) := by ring
        rw [hsub]
      by_cases h : P (e (a, b))
      · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
      · rw [decide_eq_false h, decide_eq_false (mt hiff.mpr h)]
    rw [heq]
    exact hlo
  calc
    expectR (unifDist ({j : Fin K // r ≤ j.1} → Bool)) _
        ≤ expectR (unifDist ({j : Fin K // r ≤ j.1} → Bool)) (fun _ => 1 / Real.sqrt r) :=
          expectR_mono _ hle_const
    _ = 1 / Real.sqrt r := expectR_const _ _

end LittlewoodOfford

/-! ## Section 3: Critical-Index Dichotomy & Head-Dominance Theorem for Halfspaces (`d = 1`) -/

section HalfspaceDichotomy

/-- Restricting a halfspace `h` by fixing coordinates in `H` to `a : Fin n → Bool`: zeroes out
weights on `H` and shifts the threshold to `h.θ - ∑_{i ∈ H} h.w i * pm (a i)`. -/
def restrictHalfspace {n : Nat} (h : Halfspace n) (H : Finset (Fin n))
    (a : Fin n → Bool) : Halfspace n where
  w := fun i => if i ∈ H then 0 else h.w i
  θ := h.θ - ∑ i ∈ H, h.w i * pm (a i)

/-- Whenever `x` agrees with `a` on `H`, `(restrictHalfspace h H a).linForm x - θ'` equals
`h.linForm x - h.θ`. -/
theorem restrictHalfspace_linForm_sub {n : Nat} (h : Halfspace n) (H : Finset (Fin n))
    (a x : Fin n → Bool) (hagree : ∀ i ∈ H, x i = a i) :
    (restrictHalfspace h H a).linForm x - (restrictHalfspace h H a).θ = h.linForm x - h.θ := by
  unfold restrictHalfspace Halfspace.linForm
  dsimp only
  have hpart : (Finset.univ : Finset (Fin n)) = H ∪ Finset.univ.filter (fun i => i ∉ H) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em (i ∈ H)
  have hdisj : Disjoint H (Finset.univ.filter (fun i => i ∉ H)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; exact (Finset.mem_filter.mp hi2).2 hi1
  have h1 : (∑ i : Fin n, (if i ∈ H then (0 : ℝ) else h.w i) * pm (x i)) =
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ H), h.w i * pm (x i) := by
    have hite : ∀ i : Fin n, (if i ∈ H then (0 : ℝ) else h.w i) * pm (x i) =
        if i ∉ H then h.w i * pm (x i) else 0 := fun i => by
      by_cases hi : i ∈ H <;> simp [hi]
    simp_rw [hite, ← Finset.sum_filter]
  have h2 : ∑ i : Fin n, h.w i * pm (x i) =
      (∑ i ∈ H, h.w i * pm (a i)) + ∑ i ∈ Finset.univ.filter (fun i => i ∉ H), h.w i * pm (x i) := by
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hagree i hi]
  rw [h1, h2]; ring

/-- Whenever `x` agrees with `a` on `H`, `(restrictHalfspace h H a).eval x = h.eval x`. -/
theorem restrictHalfspace_eval {n : Nat} (h : Halfspace n) (H : Finset (Fin n))
    (a x : Fin n → Bool) (hagree : ∀ i ∈ H, x i = a i) :
    (restrictHalfspace h H a).eval x = h.eval x := by
  unfold Halfspace.eval
  have hiff : (restrictHalfspace h H a).θ ≤ (restrictHalfspace h H a).linForm x ↔
      h.θ ≤ h.linForm x := by
    have heq := restrictHalfspace_linForm_sub h H a x hagree
    constructor <;> intro hle <;> linarith
  by_cases hc : h.θ ≤ h.linForm x
  · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc]
  · rw [decide_eq_false (mt hiff.mp hc), decide_eq_false hc]

/-- The set of the top `k` heaviest coordinates of `w : Fin n → ℝ`. -/
noncomputable def heavyCoords {n : Nat} (w : Fin n → ℝ) (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ((sortAbsDescPerm w).symm i).1 < k)

/-- Cardinality of `heavyCoords w k` equals `min k n`. -/
theorem card_heavyCoords {n : Nat} (w : Fin n → ℝ) (k : Nat) :
    (heavyCoords w k).card = min k n := by
  unfold heavyCoords
  let σ := sortAbsDescPerm w
  have h1 : (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k)).card =
      (Finset.univ.filter (fun j : Fin n => j.1 < k)).card := by
    refine Finset.card_bij (fun i _ => σ.symm i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ heq => σ.symm.injective heq)
      (fun j hj => ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  rw [h1]
  let e : Fin (min k n) ≃ {j : Fin n // j.1 < k} :=
    { toFun := fun r => ⟨⟨r.1, lt_of_lt_of_le r.isLt (min_le_right k n)⟩,
        lt_of_lt_of_le r.isLt (min_le_left k n)⟩
      invFun := fun j => ⟨j.1.1, lt_min j.2 j.1.isLt⟩
      left_inv := fun r => by ext; rfl
      right_inv := fun j => by ext; rfl }
  rw [show (Finset.univ.filter (fun j : Fin n => j.1 < k)).card =
      Fintype.card {j : Fin n // j.1 < k} from (Fintype.card_subtype _).symm,
    ← Fintype.card_congr e, Fintype.card_fin]

/-- Fixing the top `k` heaviest coordinates gives a residual halfspace whose `sqNorm` equals
`tailSqNorm (h.w ∘ sortAbsDescPerm h.w) k`. -/
theorem restrictHalfspace_heavyCoords_sqNorm {n : Nat} (h : Halfspace n) (k : Nat)
    (a : Fin n → Bool) :
    (restrictHalfspace h (heavyCoords h.w k) a).sqNorm =
      tailSqNorm (h.w ∘ sortAbsDescPerm h.w) k := by
  unfold restrictHalfspace Halfspace.sqNorm tailSqNorm heavyCoords
  dsimp only
  set σ := sortAbsDescPerm h.w
  have hite : ∀ i : Fin n, (if (σ.symm i).1 < k then (0 : ℝ) else h.w i) ^ 2 =
      if k ≤ (σ.symm i).1 then (h.w i) ^ 2 else 0 := fun i => by
    by_cases hlt : (σ.symm i).1 < k
    · simp [hlt, show ¬ k ≤ (σ.symm i).1 by omega]
    · simp [hlt, show k ≤ (σ.symm i).1 by omega]
  have hmem : ∀ i : Fin n, (i ∈ Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k)) ↔
      (σ.symm i).1 < k := fun i => by simp
  simp_rw [hmem, hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => σ.symm i)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ heq => σ.symm.injective heq)
    (fun j hj => ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    (fun i _ => by simp [Function.comp_apply])

/-- Fixing the top `κ = criticalIndexOf h.w τ` heaviest coordinates leaves a **`τ`-regular**
residual halfspace for EVERY assignment `a : Fin n → Bool`. -/
theorem restrictHalfspace_regular_of_criticalIndex {n : Nat} (h : Halfspace n) (τ : ℝ)
    (a : Fin n → Bool) :
    IsRegularHalfspace (restrictHalfspace h (heavyCoords h.w (criticalIndexOf h.w τ)) a) τ := by
  intro i
  rw [restrictHalfspace_heavyCoords_sqNorm]
  unfold restrictHalfspace
  dsimp only
  by_cases hi : i ∈ heavyCoords h.w (criticalIndexOf h.w τ)
  · simp only [hi, ↓reduceIte]
    rw [zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg τ) (tailSqNorm_nonneg _ _)
  · simp only [hi, ↓reduceIte]
    have hge : criticalIndexOf h.w τ ≤ ((sortAbsDescPerm h.w).symm i).1 := by
      unfold heavyCoords at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hi
    have hreg := criticalIndex_spec (h.w ∘ sortAbsDescPerm h.w) τ ((sortAbsDescPerm h.w).symm i) hge
    simpa [criticalIndexOf, Function.comp_apply] using hreg

/-- Explicit Servedio/Meka–Zuckerman critical-index cutoff:
`K(τ, ε) = max 1 ⌈16 / ε^2⌉ + Nat.clog 2 (max 1 ⌈16 / (τ^2 * ε)⌉) * ⌈1 / τ^2⌉`,
scaling as `O(1 / ε^2 + (1 / τ^2) * log(1 / (τ^2 * ε)))`. -/
noncomputable def criticalCutoff (τ ε : ℝ) : Nat :=
  let r := max 1 (Nat.ceil (16 / ε ^ 2))
  let s := Nat.clog 2 (max 1 (Nat.ceil (16 / (τ ^ 2 * ε))))
  let step := Nat.ceil (1 / τ ^ 2)
  r + s * step

/-- Predicate expressing that `D : FinDist (Fin n → Bool)` has exact uniform marginal on `H` and
matches the uniform conditional second moment of the linear tail outside `H`. -/
def HeadUnifTailSecondMoment {n : Nat} (D : FinDist (Fin n → Bool)) (H : Finset (Fin n))
    (w : Fin n → ℝ) : Prop :=
  (∀ a : Fin n → Bool,
    probEvent D (fun x => decide (∀ i ∈ H, x i = a i)) = (1 : ℚ) / (2 : ℚ) ^ H.card) ∧
  (∀ a : Fin n → Bool,
    expectR D (fun x => (if decide (∀ i ∈ H, x i = a i) = true then (1 : ℝ) else 0) *
      (∑ i ∈ Finset.univ \ H, w i * pm (x i)) ^ 2) =
    ((2 : ℝ) ^ H.card)⁻¹ * ∑ i ∈ Finset.univ \ H, (w i) ^ 2)

/-- `unifDist (Fin n → Bool)` satisfies `HeadUnifTailSecondMoment` for every `H` and `w`. -/
theorem headUnifTailSecondMoment_unif {n : Nat} (H : Finset (Fin n)) (w : Fin n → ℝ) :
    HeadUnifTailSecondMoment (unifDist (Fin n → Bool)) H w := by
  refine ⟨fun a => kWiseIndep_unif n H.card H le_rfl a, fun a => ?_⟩
  let e : ((H → Bool) × ({i : Fin n // i ∉ H} → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun ⟨xH, xT⟩ i => if hi : i ∈ H then xH ⟨i, hi⟩ else xT ⟨i, hi⟩
      invFun := fun x => (fun i => x i.1, fun i => x i.1)
      left_inv := fun ⟨xH, xT⟩ => by
        apply Prod.ext
        · funext i; simp [i.2]
        · funext i; simp [i.2]
      right_inv := fun x => by funext i; by_cases hi : i ∈ H <;> simp [hi] }
  let aH : H → Bool := fun i => a i.1
  let wT : {i : Fin n // i ∉ H} → ℝ := fun i => w i.1
  have hsumT : ∀ (xH : H → Bool) (xT : {i : Fin n // i ∉ H} → Bool),
      (∑ i ∈ Finset.univ \ H, w i * pm (e (xH, xT) i)) =
        ∑ i : {i : Fin n // i ∉ H}, wT i * pm (xT i) := by
    intro xH xT
    refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_sdiff.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => congrArg Subtype.val heq)
      (fun i _ => ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun i hi => by
        have hnin : i ∉ H := (Finset.mem_sdiff.mp hi).2
        simp [e, wT, hnin])
  rw [expectR_unifDist]
  have hcard : Fintype.card (Fin n → Bool) =
      2 ^ H.card * Fintype.card ({i : Fin n // i ∉ H} → Bool) := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
    simp [Fintype.card_pi]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, hcard]
  have hsingle : ∀ xH : H → Bool,
      (∑ xT : {i : Fin n // i ∉ H} → Bool,
        (if decide (∀ i ∈ H, e (xH, xT) i = a i) = true then (1 : ℝ) else 0) *
          (∑ i ∈ Finset.univ \ H, w i * pm (e (xH, xT) i)) ^ 2) =
      if xH = aH then
        ∑ xT : {i : Fin n // i ∉ H} → Bool, (∑ i : {i : Fin n // i ∉ H}, wT i * pm (xT i)) ^ 2
      else 0 := by
    intro xH
    by_cases hEq : xH = aH
    · subst hEq
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun xT _ => ?_
      have hall : ∀ i ∈ H, e (aH, xT) i = a i := fun i hi => by simp [e, aH, hi]
      rw [decide_eq_true hall, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul, hsumT]
    · simp only [hEq, ↓reduceIte]
      refine Finset.sum_eq_zero fun xT _ => ?_
      have hnot : ¬ ∀ i ∈ H, e (xH, xT) i = a i := by
        intro hall; apply hEq; funext ⟨i, hi⟩
        have := hall i hi; simpa [e, aH, hi] using this
      rw [decide_eq_false hnot, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), zero_mul]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsqT : (∑ xT : {i : Fin n // i ∉ H} → Bool,
      (∑ i : {i : Fin n // i ∉ H}, wT i * pm (xT i)) ^ 2) /
      (Fintype.card ({i : Fin n // i ∉ H} → Bool) : ℝ) = ∑ i ∈ Finset.univ \ H, (w i) ^ 2 := by
    let m := Fintype.card {i : Fin n // i ∉ H}
    let eqv : Fin m ≃ {i : Fin n // i ∉ H} := (Fintype.equivFin _).symm
    let eBool : (Fin m → Bool) ≃ ({i : Fin n // i ∉ H} → Bool) :=
      Equiv.piCongrLeft' (fun _ => Bool) eqv
    have h := expectR_unif_linForm_sq (fun j : Fin m => wT (eqv j))
    rw [expectR_unifDist] at h
    have hsum_eq : (∑ xT : {i : Fin n // i ∉ H} → Bool,
        (∑ i : {i : Fin n // i ∉ H}, wT i * pm (xT i)) ^ 2) =
        ∑ y : Fin m → Bool, (∑ j : Fin m, wT (eqv j) * pm (y j)) ^ 2 := by
      rw [← Equiv.sum_comp eBool]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [← Equiv.sum_comp eqv]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [eBool]
    have hcard_eq : Fintype.card ({i : Fin n // i ∉ H} → Bool) = Fintype.card (Fin m → Bool) :=
      (Fintype.card_congr eBool).symm
    have hw_eq : (∑ j : Fin m, (wT (eqv j)) ^ 2) = ∑ i ∈ Finset.univ \ H, (w i) ^ 2 := by
      rw [Equiv.sum_comp eqv (fun i => (wT i) ^ 2)]
      refine Finset.sum_bij (fun i _ => i.1)
        (fun i _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ heq => Subtype.ext heq)
        (fun i hi => ⟨⟨i, (Finset.mem_sdiff.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hcard_eq, h, hw_eq]
  push_cast
  rw [mul_comm ((2 : ℝ) ^ H.card), ← div_div, hsqT, div_eq_inv_mul]

/-- **Head-Dominance / Determination Theorem for Large Critical Index (`κ ≥ criticalCutoff τ ε`):**
If `h : Halfspace n`, `0 < τ ≤ 1/2`, `0 < ε`, and `K = criticalCutoff τ ε ≤ criticalIndexOf h.w τ`,
then for EVERY distribution `D` satisfying `HeadUnifTailSecondMoment D (heavyCoords h.w K) h.w`,
the head-only threshold `headEval x := decide (h.θ ≤ ∑ i ∈ heavyCoords h.w K, h.w i * pm (x i))`
disagrees with `h.eval x` with probability at most `ε / 2`. -/
theorem halfspace_large_criticalIndex_determined {n : Nat} (h : Halfspace n)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hε : 0 < ε)
    (hκ : criticalCutoff τ ε ≤ criticalIndexOf h.w τ)
    (D : FinDist (Fin n → Bool))
    (hD : HeadUnifTailSecondMoment D (heavyCoords h.w (criticalCutoff τ ε)) h.w) :
    let H := heavyCoords h.w (criticalCutoff τ ε)
    letI := Classical.decPred (fun x : Fin n → Bool => h.θ ≤ ∑ i ∈ H, h.w i * pm (x i))
    probEventR D (fun x => decide (h.eval x ≠ decide (h.θ ≤ ∑ i ∈ H, h.w i * pm (x i)))) ≤
      ε / 2 := by
  let K := criticalCutoff τ ε
  let H := heavyCoords h.w K
  let Phead : (Fin n → Bool) → Prop := fun x => h.θ ≤ ∑ i ∈ H, h.w i * pm (x i)
  let _ : DecidablePred Phead := Classical.decPred Phead
  let σ := sortAbsDescPerm h.w
  let v : Fin n → ℝ := h.w ∘ σ
  have hsort : SortedAbsDesc v := sortedAbsDesc_comp_sortAbsDescPerm h.w
  have hKn : K ≤ n := le_trans hκ (criticalIndex_le_n v τ)
  let r := max 1 (Nat.ceil (16 / ε ^ 2))
  let s := Nat.clog 2 (max 1 (Nat.ceil (16 / (τ ^ 2 * ε))))
  let step := Nat.ceil (1 / τ ^ 2)
  have hK_def : K = r + s * step := rfl
  have hr_pos : 1 ≤ r := le_max_left _ _
  have hκ_v : K ≤ criticalIndex v τ := hκ
  have hr_lt_n : r - 1 < n := by omega
  have hr_lt_crit : r - 1 < criticalIndex v τ := by omega
  obtain ⟨_, hv_gt, _⟩ := head_sq_gt_and_tail_drop hsort hr_lt_crit
  set B : ℝ := |v ⟨r - 1, hr_lt_n⟩|
  have hB_sq : B ^ 2 = (v ⟨r - 1, hr_lt_n⟩) ^ 2 := sq_abs _
  have hτ_sq_pos : 0 < τ ^ 2 := by positivity
  have hτ_sq_le : τ ^ 2 ≤ 1 := by nlinarith
  have htail_eq : ∑ i ∈ Finset.univ \ H, (h.w i) ^ 2 = tailSqNorm v K := by
    have h1 := restrictHalfspace_heavyCoords_sqNorm h K (fun _ => false)
    unfold restrictHalfspace Halfspace.sqNorm at h1
    dsimp only at h1
    rw [← h1]
    have hite : ∀ i : Fin n, (if i ∈ H then (0 : ℝ) else h.w i) ^ 2 =
        if i ∈ Finset.univ \ H then (h.w i) ^ 2 else 0 := fun i => by
      by_cases hi : i ∈ H <;> simp [hi]
    change ∑ i ∈ Finset.univ \ H, (h.w i) ^ 2 = ∑ i : Fin n, (if i ∈ H then (0 : ℝ) else h.w i) ^ 2
    simp_rw [hite]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun i : Fin n => i ∈ Finset.univ \ H) = Finset.univ \ H := by
      ext i; simp
    rw [hf]
  -- Case split on whether `tailSqNorm v K = 0` (exact agreement) or `> 0` (hence `B > 0`).
  by_cases htail0 : tailSqNorm v K = 0
  · have hzero_all : ∀ i ∈ Finset.univ \ H, h.w i = 0 := by
      intro i hi
      have hsum0 : ∑ j ∈ Finset.univ \ H, (h.w j) ^ 2 = 0 := by rw [htail_eq, htail0]
      have hsq0 : (h.w i) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j => (h.w j) ^ 2) (fun _ _ => sq_nonneg _) hi
        linarith [sq_nonneg (h.w i)]
      exact sq_eq_zero_iff.mp hsq0
    have heq_eval : ∀ x : Fin n → Bool, h.eval x = decide (Phead x) := by
      intro x
      have hlin : h.linForm x = ∑ i ∈ H, h.w i * pm (x i) := by
        unfold Halfspace.linForm
        have hpart : (Finset.univ : Finset (Fin n)) = H ∪ (Finset.univ \ H) :=
          (Finset.union_sdiff_of_subset (Finset.subset_univ H)).symm
        conv_lhs => rw [hpart, Finset.sum_union Finset.disjoint_sdiff]
        have hz : ∑ i ∈ Finset.univ \ H, h.w i * pm (x i) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hzero_all i hi, zero_mul]
        rw [hz, add_zero]
      unfold Halfspace.eval
      dsimp only [Phead]
      rw [hlin]
    have hprob0 : probEventR D (fun x => decide (h.eval x ≠ decide (Phead x))) = 0 := by
      rw [probEventR_eq_expectR]
      simp_rw [heq_eval]
      simp [expectR]
    change probEventR D (fun x => decide (h.eval x ≠ decide (Phead x))) ≤ ε / 2
    rw [hprob0]; linarith
  · have htail_pos : 0 < tailSqNorm v K :=
      lt_of_le_of_ne (tailSqNorm_nonneg v K) (Ne.symm htail0)
    have htail_r_pos : 0 < tailSqNorm v (r - 1) :=
      lt_of_lt_of_le htail_pos (tailSqNorm_antitone v (by omega))
    have hB_pos : 0 < B := by
      have hB2_pos : 0 < B ^ 2 := by rw [hB_sq]; exact lt_trans (mul_pos hτ_sq_pos htail_r_pos) hv_gt
      exact lt_of_le_of_ne (abs_nonneg _) (fun heq => by rw [← heq] at hB2_pos; norm_num at hB2_pos)
    -- Bound tail energy relative to `(B / 2)^2`: `tailSqNorm v K / (B / 2)^2 ≤ ε / 4`!
    have htail_div_B : tailSqNorm v K / (B / 2) ^ 2 ≤ ε / 4 := by
      have hdec := tailSqNorm_geometric_decay hsort hτ_sq_le (a := r) (b := K) (by omega) hκ
      have hsub_eq : K - r = s * step := by omega
      rw [hsub_eq] at hdec
      have hpow_le : (1 - τ ^ 2) ^ (s * step) ≤ (1 / 2 : ℝ) ^ s :=
        one_sub_pow_le_inv_two_pow hτ_sq_pos hτ_sq_le s
      have h2s_ge : 16 / (τ ^ 2 * ε) ≤ (2 : ℝ) ^ s := by
        have h1 : max 1 (Nat.ceil (16 / (τ ^ 2 * ε))) ≤ 2 ^ s :=
          Nat.le_pow_clog (by decide : 1 < 2) _
        have h2 : 16 / (τ ^ 2 * ε) ≤ (Nat.ceil (16 / (τ ^ 2 * ε)) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (16 / (τ ^ 2 * ε)) : ℝ) ≤ ((max 1 (Nat.ceil (16 / (τ ^ 2 * ε))) : Nat) : ℝ) := by
          exact_mod_cast le_max_right 1 _
        have h4 : ((max 1 (Nat.ceil (16 / (τ ^ 2 * ε))) : Nat) : ℝ) ≤ (2 : ℝ) ^ s := by
          exact_mod_cast h1
        linarith
      have hhalf_s : (1 / 2 : ℝ) ^ s ≤ τ ^ 2 * ε / 16 := by
        rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
        have hinv : (τ ^ 2 * ε / 16)⁻¹ = 16 / (τ ^ 2 * ε) := by field_simp
        rw [hinv]; exact h2s_ge
      have htail_r_le : tailSqNorm v r ≤ B ^ 2 / τ ^ 2 := by
        rw [le_div_iff₀ hτ_sq_pos, hB_sq]
        have hmono := tailSqNorm_antitone v (a := r - 1) (b := r) (by omega)
        nlinarith [hv_gt]
      have htail_K_le : tailSqNorm v K ≤ (τ ^ 2 * ε / 16) * (B ^ 2 / τ ^ 2) := by
        calc
          tailSqNorm v K ≤ (1 - τ ^ 2) ^ (s * step) * tailSqNorm v r := hdec
          _ ≤ (1 / 2 : ℝ) ^ s * tailSqNorm v r :=
              mul_le_mul_of_nonneg_right hpow_le (tailSqNorm_nonneg v r)
          _ ≤ (τ ^ 2 * ε / 16) * (B ^ 2 / τ ^ 2) :=
              mul_le_mul hhalf_s htail_r_le (tailSqNorm_nonneg v r) (by positivity)
      have hsimp : (τ ^ 2 * ε / 16) * (B ^ 2 / τ ^ 2) = ε / 4 * (B / 2) ^ 2 := by
        have hne : τ ^ 2 ≠ 0 := ne_of_gt hτ_sq_pos
        field_simp; ring
      rw [hsimp] at htail_K_le
      exact (div_le_iff₀ (by positivity)).mpr htail_K_le
    -- Decompose disagreement into: (1) head lies within `B / 2` of `θ`, OR (2) `|tail| ≥ B / 2`!
    let Lhead : (Fin n → Bool) → ℝ := fun x => ∑ i ∈ H, h.w i * pm (x i)
    let Ltail : (Fin n → Bool) → ℝ := fun x => ∑ i ∈ Finset.univ \ H, h.w i * pm (x i)
    have hsplit_lin : ∀ x : Fin n → Bool, h.linForm x = Lhead x + Ltail x := fun x => by
      unfold Halfspace.linForm
      dsimp only [Lhead, Ltail]
      have hpart : (Finset.univ : Finset (Fin n)) = H ∪ (Finset.univ \ H) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ H)).symm
      conv_lhs => rw [hpart, Finset.sum_union Finset.disjoint_sdiff]
    let Ehead : (Fin n → Bool) → Prop := fun x => |Lhead x - h.θ| ≤ B / 2
    let Etail : (Fin n → Bool) → Prop := fun x => B / 2 ≤ |Ltail x|
    let _ : DecidablePred Ehead := Classical.decPred Ehead
    let _ : DecidablePred Etail := Classical.decPred Etail
    have hunion_bound :
        probEventR D (fun x => decide (h.eval x ≠ decide (Phead x))) ≤
          probEventR D (fun x => decide (Ehead x)) + probEventR D (fun x => decide (Etail x)) := by
      rw [probEventR_eq_expectR, probEventR_eq_expectR, probEventR_eq_expectR, ← expectR_add]
      refine expectR_mono D fun x => ?_
      by_cases hdis : h.eval x ≠ decide (Phead x)
      · rw [decide_eq_true hdis, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        by_cases hh : Ehead x
        · rw [decide_eq_true hh, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
          have hnn : (0 : ℝ) ≤ if decide (Etail x) = true then 1 else 0 := by split_ifs <;> norm_num
          linarith
        · have ht : Etail x := by
            by_contra hnt
            dsimp only [Ehead, Etail] at hh hnt
            have h1 : B / 2 < |Lhead x - h.θ| := lt_of_not_ge hh
            have h2 : |Ltail x| < B / 2 := lt_of_not_ge hnt
            have habs_t := abs_lt.mp h2
            apply hdis
            unfold Halfspace.eval
            rw [hsplit_lin x]
            rcases lt_or_ge (Lhead x - h.θ) 0 with hneg | hpos
            · have hl : Lhead x - h.θ < -(B / 2) := by
                rw [abs_of_neg hneg] at h1; linarith
              have hnot1 : ¬ h.θ ≤ Lhead x + Ltail x := by linarith
              have hnot2 : ¬ Phead x := by dsimp only [Phead, Lhead] at *; linarith
              rw [decide_eq_false hnot1, decide_eq_false hnot2]
            · have hl : B / 2 < Lhead x - h.θ := by
                rw [abs_of_nonneg hpos] at h1; linarith
              have hok1 : h.θ ≤ Lhead x + Ltail x := by linarith
              have hok2 : Phead x := by dsimp only [Phead, Lhead] at *; linarith
              rw [decide_eq_true hok1, decide_eq_true hok2]
          rw [decide_eq_true ht, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
          have hnn : (0 : ℝ) ≤ if decide (Ehead x) = true then 1 else 0 := by split_ifs <;> norm_num
          linarith
      · rw [decide_eq_false hdis, ite_eq_right_iff.mpr (fun hn => absurd hn Bool.false_ne_true)]
        have h1 : (0 : ℝ) ≤ if decide (Ehead x) = true then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if decide (Etail x) = true then 1 else 0 := by split_ifs <;> norm_num
        linarith
    -- Bound Part 1: `Pr_D[Ehead] = Pr_U[Ehead] ≤ 1 / √r ≤ ε / 4` via `littlewood_offord_prefix_anticonc`!
    have hhead_le : probEventR D (fun x => decide (Ehead x)) ≤ ε / 4 := by
      have hD_eq_U : probEventR D (fun x => decide (Ehead x)) =
          probEventR (unifDist (Fin n → Bool)) (fun x => decide (Ehead x)) := by
        rw [probEventR_eq_expectR, probEventR_eq_expectR]
        let extA : (H → Bool) → (Fin n → Bool) := fun a i => if hi : i ∈ H then a ⟨i, hi⟩ else false
        have hpart : ∀ (Q : FinDist (Fin n → Bool)),
            (∀ a : Fin n → Bool, probEvent Q (fun x => decide (∀ i ∈ H, x i = a i)) =
              (1 : ℚ) / (2 : ℚ) ^ H.card) →
            expectR Q (fun x => if decide (Ehead x) = true then (1 : ℝ) else 0) =
              ((2 : ℝ) ^ H.card)⁻¹ *
                ∑ a : H → Bool, if decide (Ehead (extA a)) = true then (1 : ℝ) else 0 := by
          intro Q hQ
          unfold expectR
          rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n → Bool)))
            (g := fun x (i : H) => x i.1), Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hfilt : Finset.univ.filter (fun x : Fin n → Bool => (fun i : H => x i.1) = a) =
              Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ H, x i = extA a i) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hx i hi; have := congrFun hx ⟨i, hi⟩; simpa [extA, hi] using this
            · intro hx; funext ⟨i, hi⟩; simpa [extA, hi] using hx i hi
          rw [hfilt]
          have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ H, x i = extA a i),
              (Q.p x : ℝ) * (if decide (Ehead x) = true then (1 : ℝ) else 0) =
                (Q.p x : ℝ) * (if decide (Ehead (extA a)) = true then (1 : ℝ) else 0) := by
            intro x hx
            have hagree := (Finset.mem_filter.mp hx).2
            have hLeq : Lhead x = Lhead (extA a) :=
              Finset.sum_congr rfl fun i hi => by rw [hagree i hi]
            have hE : Ehead x ↔ Ehead (extA a) := by dsimp only [Ehead]; rw [hLeq]
            by_cases h : Ehead (extA a)
            · rw [decide_eq_true (hE.mpr h), decide_eq_true h]
            · rw [decide_eq_false (mt hE.mp h), decide_eq_false h]
          rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
          have hprob : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ H, x i = extA a i),
              (Q.p x : ℝ)) = ((2 : ℝ) ^ H.card)⁻¹ := by
            have hqr : (probEvent Q (fun x => decide (∀ i ∈ H, x i = extA a i)) : ℝ) =
                ((2 : ℝ) ^ H.card)⁻¹ := by
              rw [hQ (extA a)]; push_cast; ring
            rw [← hqr]; unfold probEvent; push_cast
            have hite : ∀ x : Fin n → Bool,
                ((if decide (∀ i ∈ H, x i = extA a i) = true then Q.p x else 0 : ℚ) : ℝ) =
                  if (∀ i ∈ H, x i = extA a i) then (Q.p x : ℝ) else 0 := fun x => by
              by_cases hx : ∀ i ∈ H, x i = extA a i
              · rw [decide_eq_true hx, ite_eq_left_iff.mpr (fun h => absurd rfl h),
                  ite_eq_left_iff.mpr (fun h => absurd hx h)]
              · rw [decide_eq_false hx, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true),
                  ite_eq_right_iff.mpr (fun h => absurd h hx), Rat.cast_zero]
            simp_rw [hite, ← Finset.sum_filter]
          rw [hprob]
        rw [hpart D hD.1, hpart (unifDist (Fin n → Bool)) (kWiseIndep_unif n H.card H le_rfl)]
      rw [hD_eq_U]
      -- Identify `Lhead` under `unifDist (Fin n → Bool)` with the first `K` coordinates of `v = h.w ∘ σ`!
      let vK : Fin K → ℝ := fun j => v ⟨j.1, lt_of_lt_of_le j.isLt hKn⟩
      let PK : (Fin K → Bool) → Prop := fun y => |∑ j : Fin K, vK j * pm (y j) - h.θ| ≤ B / 2
      let _ : DecidablePred PK := Classical.decPred PK
      have hvK : ∀ j : Fin K, j.1 < r → B ≤ |vK j| := by
        intro j hj
        dsimp only [vK, B]
        exact hsort ⟨j.1, lt_of_lt_of_le j.isLt hKn⟩ ⟨r - 1, hr_lt_n⟩
          (Fin.le_def.mpr (show j.1 ≤ r - 1 by omega))
      have hlo := littlewood_offord_prefix_anticonc hr_pos (by omega : r ≤ K) vK hB_pos hvK h.θ
      have hU_eq : probEventR (unifDist (Fin n → Bool)) (fun x => decide (Ehead x)) =
          probEventR (unifDist (Fin K → Bool)) (fun y => decide (PK y)) := by
        let ePerm : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrLeft' (fun _ => Bool) σ
        let eSplit : ((Fin K → Bool) × ({j : Fin n // K ≤ j.1} → Bool)) ≃ (Fin n → Bool) :=
          { toFun := fun ⟨y, z⟩ j => if hj : j.1 < K then y ⟨j.1, hj⟩ else z ⟨j, Nat.le_of_not_lt hj⟩
            invFun := fun x => (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hKn⟩, fun j => x j.1)
            left_inv := fun ⟨y, z⟩ => by
              apply Prod.ext
              · funext j; simp [j.isLt]
              · funext j; simp [Nat.not_lt.mpr j.2]
            right_inv := fun x => by funext j; by_cases hj : j.1 < K <;> simp [hj] }
        have hL_match : ∀ (y : Fin K → Bool) (z : {j : Fin n // K ≤ j.1} → Bool),
            Lhead (ePerm (eSplit (y, z))) = ∑ j : Fin K, vK j * pm (y j) := by
          intro y z
          dsimp only [Lhead, H, heavyCoords]
          refine Finset.sum_bij (fun i hi => ⟨(σ.symm i).1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ heq => σ.symm.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
            (fun j _ => ⟨σ ⟨j.1, lt_of_lt_of_le j.isLt hKn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change (σ.symm (σ ⟨j.1, _⟩)).1 < K
                rw [Equiv.symm_apply_apply]; exact j.isLt⟩,
              by
                apply Fin.ext
                change (σ.symm (σ ⟨j.1, _⟩)).1 = j.1
                rw [Equiv.symm_apply_apply]⟩)
            (fun i hi => by
              have hlt : (σ.symm i).1 < K := (Finset.mem_filter.mp hi).2
              have he1 : ePerm (eSplit (y, z)) i = eSplit (y, z) (σ.symm i) := by
                simp [ePerm]
              rw [he1]
              have he2 : eSplit (y, z) (σ.symm i) = y ⟨(σ.symm i).1, hlt⟩ := by
                simp [eSplit, hlt]
              rw [he2]
              dsimp only [vK, v, Function.comp_apply]
              have hσ : σ ⟨(σ.symm i).1, lt_of_lt_of_le hlt hKn⟩ = i := by simp
              rw [hσ])
        rw [probEventR_eq_expectR, probEventR_eq_expectR, expectR_unifDist, expectR_unifDist]
        have hcard1 : Fintype.card (Fin n → Bool) =
            Fintype.card (Fin K → Bool) * Fintype.card ({j : Fin n // K ≤ j.1} → Bool) := by
          rw [← Fintype.card_prod, ← Fintype.card_congr eSplit]
        rw [← Equiv.sum_comp ePerm, ← Equiv.sum_comp eSplit, Fintype.sum_prod_type, hcard1]
        have hinner : ∀ y : Fin K → Bool,
            (∑ z : {j : Fin n // K ≤ j.1} → Bool,
              if decide (Ehead (ePerm (eSplit (y, z)))) = true then (1 : ℝ) else 0) =
            (Fintype.card ({j : Fin n // K ≤ j.1} → Bool) : ℝ) *
              (if decide (PK y) = true then (1 : ℝ) else 0) := by
          intro y
          have hterm : ∀ z : {j : Fin n // K ≤ j.1} → Bool,
              (if decide (Ehead (ePerm (eSplit (y, z)))) = true then (1 : ℝ) else 0) =
                if decide (PK y) = true then (1 : ℝ) else 0 := fun z => by
            have hiff : Ehead (ePerm (eSplit (y, z))) ↔ PK y := by
              dsimp only [Ehead, PK]; rw [hL_match y z]
            by_cases hc : PK y
            · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc]
            · rw [decide_eq_false (mt hiff.mp hc), decide_eq_false hc]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hinner, ← Finset.mul_sum]
        push_cast
        have hne : (Fintype.card ({j : Fin n // K ≤ j.1} → Bool) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hU_eq]
      refine le_trans hlo ?_
      have hr_ge : 16 / ε ^ 2 ≤ (r : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
      have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr_pos)
      rw [div_le_iff₀ hsqrt_pos]
      have hsq : (1 : ℝ) ^ 2 ≤ (ε / 4 * Real.sqrt r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
        have hmul : 16 ≤ (r : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hr_ge
        nlinarith
      have hnn : 0 ≤ ε / 4 * Real.sqrt r := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      nlinarith
    -- Bound Part 2: `Pr_D[Etail] ≤ 𝔼_D[Ltail^2] / (B/2)^2 = tailSqNorm v K / (B/2)^2 ≤ ε / 4`!
    have htail_le : probEventR D (fun x => decide (Etail x)) ≤ ε / 4 := by
      have hcheb := chebyshev_expectR D Ltail (t := B / 2) (by linarith)
      have hcheb' : probEventR D (fun x => decide (Etail x)) ≤
          expectR D (fun x => (Ltail x) ^ 2) / (B / 2) ^ 2 := by
        convert hcheb using 1
      have hE_tail : expectR D (fun x => (Ltail x) ^ 2) = tailSqNorm v K := by
        rw [← htail_eq]
        let extA : (H → Bool) → (Fin n → Bool) := fun a i => if hi : i ∈ H then a ⟨i, hi⟩ else false
        have hsum_ind : ∀ x : Fin n → Bool,
            (∑ a : H → Bool, if decide (∀ i ∈ H, x i = extA a i) = true then (1 : ℝ) else 0) = 1 := by
          intro x
          let a₀ : H → Bool := fun i => x i.1
          rw [Finset.sum_eq_single a₀]
          · have hall : ∀ i ∈ H, x i = extA a₀ i := fun i hi => by simp [extA, a₀, hi]
            rw [decide_eq_true hall, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          · intro a _ hne
            have hnot : ¬ ∀ i ∈ H, x i = extA a i := by
              intro hall; apply hne; funext ⟨i, hi⟩
              have := hall i hi; simpa [extA, a₀, hi] using this.symm
            rw [decide_eq_false hnot, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true)]
          · intro hm; exact absurd (Finset.mem_univ a₀) hm
        have hdecomp : expectR D (fun x => (Ltail x) ^ 2) =
            ∑ a : H → Bool, expectR D (fun x =>
              (if decide (∀ i ∈ H, x i = extA a i) = true then (1 : ℝ) else 0) * (Ltail x) ^ 2) := by
          rw [← expectR_sum]
          refine congrArg (expectR D) (funext fun x => ?_)
          rw [← Finset.sum_mul, hsum_ind x, one_mul]
        rw [hdecomp]
        have hD2 : ∀ a : H → Bool,
            expectR D (fun x =>
              (if decide (∀ i ∈ H, x i = extA a i) = true then (1 : ℝ) else 0) * (Ltail x) ^ 2) =
            ((2 : ℝ) ^ H.card)⁻¹ * ∑ i ∈ Finset.univ \ H, (h.w i) ^ 2 :=
          fun a => hD.2 (extA a)
        simp_rw [hD2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_coe, nsmul_eq_mul]
        push_cast
        have hne : ((2 : ℝ) ^ H.card) ≠ 0 := by positivity
        field_simp
      rw [hE_tail] at hcheb'
      exact le_trans hcheb' htail_div_B
    linarith

/-- **Large-Critical-Index Fooling Corollary:**
When `criticalCutoff τ ε ≤ criticalIndexOf h.w τ`, ANY distribution `D` satisfying
`HeadUnifTailSecondMoment D (heavyCoords h.w (criticalCutoff τ ε)) h.w` fools `h` to within `ε`! -/
theorem halfspace_large_criticalIndex_fooled {n : Nat} (h : Halfspace n)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hε : 0 < ε)
    (hκ : criticalCutoff τ ε ≤ criticalIndexOf h.w τ)
    (D : FinDist (Fin n → Bool))
    (hD : HeadUnifTailSecondMoment D (heavyCoords h.w (criticalCutoff τ ε)) h.w) :
    |probEventR D h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε := by
  let K := criticalCutoff τ ε
  let H := heavyCoords h.w K
  let Phead : (Fin n → Bool) → Prop := fun x => h.θ ≤ ∑ i ∈ H, h.w i * pm (x i)
  let _ : DecidablePred Phead := Classical.decPred Phead
  have h1 := halfspace_large_criticalIndex_determined h hτ0 hτ1 hε hκ D hD
  have h2 := halfspace_large_criticalIndex_determined h hτ0 hτ1 hε hκ (unifDist (Fin n → Bool))
    (headUnifTailSecondMoment_unif H h.w)
  have hagree : ∀ (Q : FinDist (Fin n → Bool)),
      |probEventR Q h.eval - probEventR Q (fun x => decide (Phead x))| ≤
        probEventR Q (fun x => decide (h.eval x ≠ decide (Phead x))) := by
    intro Q
    rw [probEventR_eq_expectR, probEventR_eq_expectR, probEventR_eq_expectR, ← expectR_sub]
    refine le_trans (abs_expectR_le Q _) (expectR_mono Q fun x => ?_)
    cases h.eval x <;> cases decide (Phead x) <;> norm_num
  have hhead_eq : probEventR D (fun x => decide (Phead x)) =
      probEventR (unifDist (Fin n → Bool)) (fun x => decide (Phead x)) := by
    rw [probEventR_eq_expectR, probEventR_eq_expectR]
    let extA : (H → Bool) → (Fin n → Bool) := fun a i => if hi : i ∈ H then a ⟨i, hi⟩ else false
    have hpart : ∀ (Q : FinDist (Fin n → Bool)),
        (∀ a : Fin n → Bool, probEvent Q (fun x => decide (∀ i ∈ H, x i = a i)) =
          (1 : ℚ) / (2 : ℚ) ^ H.card) →
        expectR Q (fun x => if decide (Phead x) = true then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ H.card)⁻¹ *
            ∑ a : H → Bool, if decide (Phead (extA a)) = true then (1 : ℝ) else 0 := by
      intro Q hQ
      unfold expectR
      rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n → Bool)))
        (g := fun x (i : H) => x i.1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfilt : Finset.univ.filter (fun x : Fin n → Bool => (fun i : H => x i.1) = a) =
          Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ H, x i = extA a i) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx i hi; have := congrFun hx ⟨i, hi⟩; simpa [extA, hi] using this
        · intro hx; funext ⟨i, hi⟩; simpa [extA, hi] using hx i hi
      rw [hfilt]
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ H, x i = extA a i),
          (Q.p x : ℝ) * (if decide (Phead x) = true then (1 : ℝ) else 0) =
            (Q.p x : ℝ) * (if decide (Phead (extA a)) = true then (1 : ℝ) else 0) := by
        intro x hx
        have hagree := (Finset.mem_filter.mp hx).2
        have hLeq : (∑ i ∈ H, h.w i * pm (x i)) = ∑ i ∈ H, h.w i * pm (extA a i) :=
          Finset.sum_congr rfl fun i hi => by rw [hagree i hi]
        have hE : Phead x ↔ Phead (extA a) := by dsimp only [Phead]; rw [hLeq]
        by_cases hc : Phead (extA a)
        · rw [decide_eq_true (hE.mpr hc), decide_eq_true hc]
        · rw [decide_eq_false (mt hE.mp hc), decide_eq_false hc]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
      have hprob : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ H, x i = extA a i),
          (Q.p x : ℝ)) = ((2 : ℝ) ^ H.card)⁻¹ := by
        have hqr : (probEvent Q (fun x => decide (∀ i ∈ H, x i = extA a i)) : ℝ) =
            ((2 : ℝ) ^ H.card)⁻¹ := by
          rw [hQ (extA a)]; push_cast; ring
        rw [← hqr]; unfold probEvent; push_cast
        have hite : ∀ x : Fin n → Bool,
            ((if decide (∀ i ∈ H, x i = extA a i) = true then Q.p x else 0 : ℚ) : ℝ) =
              if (∀ i ∈ H, x i = extA a i) then (Q.p x : ℝ) else 0 := fun x => by
          by_cases hx : ∀ i ∈ H, x i = extA a i
          · rw [decide_eq_true hx, ite_eq_left_iff.mpr (fun h => absurd rfl h),
              ite_eq_left_iff.mpr (fun h => absurd hx h)]
          · rw [decide_eq_false hx, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true),
              ite_eq_right_iff.mpr (fun h => absurd h hx), Rat.cast_zero]
        simp_rw [hite, ← Finset.sum_filter]
      rw [hprob]
    rw [hpart D hD.1, hpart (unifDist (Fin n → Bool)) (kWiseIndep_unif n H.card H le_rfl)]
  have hd1 := le_trans (hagree D) (by convert h1 using 1)
  have hd2 := le_trans (hagree (unifDist (Fin n → Bool))) (by convert h2 using 1)
  have htri : |probEventR D h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤
      |probEventR D h.eval - probEventR D (fun x => decide (Phead x))| +
        |probEventR (unifDist (Fin n → Bool)) h.eval -
          probEventR (unifDist (Fin n → Bool)) (fun x => decide (Phead x))| := by
    rw [← hhead_eq]
    have heq : probEventR D h.eval - probEventR (unifDist (Fin n → Bool)) h.eval =
        (probEventR D h.eval - probEventR D (fun x => decide (Phead x))) -
          (probEventR (unifDist (Fin n → Bool)) h.eval - probEventR D (fun x => decide (Phead x))) := by
      ring
    rw [heq]
    exact abs_sub _ _
  linarith

/-- **Critical-Index Regularity Dichotomy Theorem for Halfspaces (`d = 1`):**
Every halfspace `h : Halfspace n` (with arbitrary real weights and threshold) satisfies EITHER:
(a) Small critical index `κ := criticalIndexOf h.w τ < criticalCutoff τ ε`, where fixing the
    top `κ` heaviest coordinates `heavyCoords h.w κ` leaves a `τ`-regular residual halfspace for
    every assignment `a`; OR
(b) Large critical index `criticalCutoff τ ε ≤ criticalIndexOf h.w τ`, where fixing the top
    `K := criticalCutoff τ ε` coordinates determines `h` up to error `≤ ε / 2` under every
    distribution `D` satisfying `HeadUnifTailSecondMoment D (heavyCoords h.w K) h.w` (hence
    `D` `ε`-fools `h`). -/
theorem halfspace_critical_index_regularity_dichotomy {n : Nat} (h : Halfspace n)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hε : 0 < ε) :
    (criticalIndexOf h.w τ < criticalCutoff τ ε ∧
      (heavyCoords h.w (criticalIndexOf h.w τ)).card ≤ criticalCutoff τ ε ∧
      ∀ a : Fin n → Bool,
        IsRegularHalfspace (restrictHalfspace h (heavyCoords h.w (criticalIndexOf h.w τ)) a) τ) ∨
    (criticalCutoff τ ε ≤ criticalIndexOf h.w τ ∧
      (heavyCoords h.w (criticalCutoff τ ε)).card ≤ criticalCutoff τ ε ∧
      ∀ D : FinDist (Fin n → Bool),
        HeadUnifTailSecondMoment D (heavyCoords h.w (criticalCutoff τ ε)) h.w →
        |probEventR D h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε) := by
  by_cases hlt : criticalIndexOf h.w τ < criticalCutoff τ ε
  · left
    refine ⟨hlt, ?_, restrictHalfspace_regular_of_criticalIndex h τ⟩
    rw [card_heavyCoords]
    exact le_trans (min_le_left _ _) (le_of_lt hlt)
  · right
    have hge : criticalCutoff τ ε ≤ criticalIndexOf h.w τ := Nat.le_of_not_lt hlt
    refine ⟨hge, ?_, fun D hD => halfspace_large_criticalIndex_fooled h hτ0 hτ1 hε hge D hD⟩
    rw [card_heavyCoords]
    exact min_le_left _ _

end HalfspaceDichotomy

/-! ## Section 4: Degree-`d` Multilinear Polynomial Restriction & DSTW Decision-Tree Regularity -/

section DegreeDRegularityTree

/-- Restricts a multilinear polynomial `p : MultilinearPoly n d` by fixing coordinate `i` to
`b : Bool`: for `i ∉ S`, the new coefficient is `c_S + pm b * c_{insert i S}`; for `i ∈ S`, `0`. -/
def restrictCoord {n d : Nat} (p : MultilinearPoly n d)
    (i : Fin n) (b : Bool) : MultilinearPoly n d where
  coeff S := if i ∈ S then 0 else p.coeff S + pm b * p.coeff (insert i S)
  deg_le S hS := by
    split_ifs with hi
    · rfl
    · have h1 : p.coeff S = 0 := p.deg_le S hS
      have h2 : p.coeff (insert i S) = 0 := by
        apply p.deg_le
        rw [Finset.card_insert_of_notMem hi]; omega
      rw [h1, h2]; ring

/-- Exact evaluation identity for single-coordinate restriction:
`(restrictCoord p i b).eval x = p.eval (Function.update x i b)`. -/
theorem restrictCoord_eval {n d : Nat} (p : MultilinearPoly n d)
    (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    (restrictCoord p i b).eval x = p.eval (Function.update x i b) := by
  unfold MultilinearPoly.eval restrictCoord
  dsimp only
  let U0 := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∉ S)
  let U1 := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S)
  have hunion : (Finset.univ : Finset (Finset (Fin n))) = U0 ∪ U1 := by
    ext S; simp only [U0, U1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]; exact (em (i ∈ S)).symm
  have hdisj : Disjoint U0 U1 := by
    rw [Finset.disjoint_left]; intro S h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hlhs : (∑ S : Finset (Fin n),
        (if i ∈ S then 0 else p.coeff S + pm b * p.coeff (insert i S)) * chi S x) =
      ∑ S ∈ U0, (p.coeff S + pm b * p.coeff (insert i S)) * chi S x := by
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    have hzero : ∑ S ∈ U1, (if i ∈ S then 0 else p.coeff S + pm b * p.coeff (insert i S)) * chi S x = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [(Finset.mem_filter.mp hS).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S hS => by simp [(Finset.mem_filter.mp hS).2]
  have hrhs : (∑ S : Finset (Fin n), p.coeff S * chi S (Function.update x i b)) =
      (∑ S ∈ U0, p.coeff S * chi S x) + ∑ S ∈ U0, pm b * p.coeff (insert i S) * chi S x := by
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hnin : i ∉ S := (Finset.mem_filter.mp hS).2
      congr 1; unfold chi
      exact Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ i := fun heq => hnin (heq ▸ hj)
        rw [Function.update_of_ne hne]
    · refine Finset.sum_bij (fun T _ => T.erase i)
        (fun T _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩)
        (fun T₁ hT₁ T₂ hT₂ heq => by
          have h1 : i ∈ T₁ := (Finset.mem_filter.mp hT₁).2
          have h2 : i ∈ T₂ := (Finset.mem_filter.mp hT₂).2
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq])
        (fun S hS => ⟨insert i S,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩,
          Finset.erase_insert (Finset.mem_filter.mp hS).2⟩)
        (fun T hT => by
          have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
          rw [Finset.insert_erase hiT]
          have hchi : chi T (Function.update x i b) = pm b * chi (T.erase i) x := by
            unfold chi
            rw [← Finset.mul_prod_erase T _ hiT, Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hchi]; ring)
  rw [hlhs, hrhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- **Exact Expected Total-Influence Drop Identity:**
Randomly fixing coordinate `i` to `±1` drops the expected total influence by **exactly**
`p.influence i`:
`((restrictCoord p i true).totalInfluence + (restrictCoord p i false).totalInfluence) / 2 =
  p.totalInfluence - p.influence i`. -/
theorem expected_restrictCoord_totalInfluence {n d : Nat}
    (p : MultilinearPoly n d) (i : Fin n) :
    ((restrictCoord p i true).totalInfluence + (restrictCoord p i false).totalInfluence) / 2 =
      p.totalInfluence - p.influence i := by
  rw [MultilinearPoly.totalInfluence_eq_weighted_sum,
    MultilinearPoly.totalInfluence_eq_weighted_sum,
    MultilinearPoly.totalInfluence_eq_weighted_sum]
  let U0 := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∉ S)
  let U1 := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S)
  have hunion : (Finset.univ : Finset (Finset (Fin n))) = U0 ∪ U1 := by
    ext S; simp only [U0, U1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]; exact (em (i ∈ S)).symm
  have hdisj : Disjoint U0 U1 := by
    rw [Finset.disjoint_left]; intro S h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hlhs : ((∑ S : Finset (Fin n), (S.card : ℝ) * ((restrictCoord p i true).coeff S) ^ 2) +
      (∑ S : Finset (Fin n), (S.card : ℝ) * ((restrictCoord p i false).coeff S) ^ 2)) / 2 =
      ∑ S ∈ U0, (S.card : ℝ) * ((p.coeff S) ^ 2 + (p.coeff (insert i S)) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    have hzero : ∑ S ∈ U1, ((S.card : ℝ) * ((restrictCoord p i true).coeff S) ^ 2 +
        (S.card : ℝ) * ((restrictCoord p i false).coeff S) ^ 2) / 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by
        simp [restrictCoord, (Finset.mem_filter.mp hS).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hnin : i ∉ S := (Finset.mem_filter.mp hS).2
    simp only [restrictCoord, hnin, ↓reduceIte]
    norm_num [pm]; ring
  have hrhs : (∑ S : Finset (Fin n), (S.card : ℝ) * (p.coeff S) ^ 2) - p.influence i =
      ∑ S ∈ U0, (S.card : ℝ) * ((p.coeff S) ^ 2 + (p.coeff (insert i S)) ^ 2) := by
    unfold MultilinearPoly.influence
    rw [← Finset.sum_sub_distrib]
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    have h0 : ∑ S ∈ U0, ((S.card : ℝ) * (p.coeff S) ^ 2 - if i ∈ S then (p.coeff S) ^ 2 else 0) =
        ∑ S ∈ U0, (S.card : ℝ) * (p.coeff S) ^ 2 :=
      Finset.sum_congr rfl fun S hS => by simp [(Finset.mem_filter.mp hS).2]
    have h1 : ∑ T ∈ U1, ((T.card : ℝ) * (p.coeff T) ^ 2 - if i ∈ T then (p.coeff T) ^ 2 else 0) =
        ∑ S ∈ U0, (S.card : ℝ) * (p.coeff (insert i S)) ^ 2 := by
      refine Finset.sum_bij (fun T _ => T.erase i)
        (fun T _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩)
        (fun T₁ hT₁ T₂ hT₂ heq => by
          rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq])
        (fun S hS => ⟨insert i S,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩,
          Finset.erase_insert (Finset.mem_filter.mp hS).2⟩)
        (fun T hT => by
          have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
          rw [Finset.insert_erase hiT]
          have hcard : (T.card : ℝ) = ((T.erase i).card : ℝ) + 1 := by
            have := Finset.card_erase_add_one hiT
            exact_mod_cast this.symm
          simp only [hiT, ↓reduceIte, hcard]
          ring)
    rw [h0, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hlhs, hrhs]

/-- Binary decision tree over `Fin n` coordinates for DSTW regularity decompositions. -/
inductive RegTree (n : Nat) where
  -- Leaf node (no further coordinate queries).
  | leaf : RegTree n
  -- Internal node querying coordinate `i`, branching to `tTrue` (`x i = true`) and
  -- `tFalse` (`x i = false`).
  | branch (i : Fin n) (tTrue tFalse : RegTree n) : RegTree n

/-- Maximum query depth of a `RegTree n`. -/
def RegTree.depth {n : Nat} : RegTree n → Nat
  | .leaf => 0
  | .branch _ tT tF => 1 + max tT.depth tF.depth

/-- Residual polynomial reached at the leaf of `t` on input `x : Fin n → Bool`. -/
def RegTree.leafPoly {n d : Nat} : RegTree n → MultilinearPoly n d → (Fin n → Bool) →
    MultilinearPoly n d
  | .leaf, p, _ => p
  | .branch i tT tF, p, x =>
      if x i then tT.leafPoly (restrictCoord p i true) x
      else tF.leafPoly (restrictCoord p i false) x

/-- Every leaf residual polynomial agrees with `p` on the input `x` that reaches that leaf. -/
theorem RegTree.leafPoly_eval {n d : Nat} (t : RegTree n) (p : MultilinearPoly n d)
    (x : Fin n → Bool) : (t.leafPoly p x).eval x = p.eval x := by
  induction t generalizing p with
  | leaf => rfl
  | branch i tT tF ihT ihF =>
      dsimp only [RegTree.leafPoly]
      cases hx : x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hupd : Function.update x i false = x := by
          funext j
          by_cases h : j = i
          · subst h; simp [hx]
          · exact Function.update_of_ne h false x
        rw [ihF, restrictCoord_eval, hupd]
      · simp only [↓reduceIte]
        have hupd : Function.update x i true = x := by
          funext j
          by_cases h : j = i
          · subst h; simp [hx]
          · exact Function.update_of_ne h true x
        rw [ihT, restrictCoord_eval, hupd]

/-- Average of a leaf-polynomial statistic `φ : MultilinearPoly n d → ℝ` across all uniform
root-to-leaf paths of `t` (equivalently, weighted by `2^(-depth(ℓ))` over all leaves `ℓ`). -/
noncomputable def RegTree.leafExpect {n d : Nat} : RegTree n → MultilinearPoly n d →
    (MultilinearPoly n d → ℝ) → ℝ
  | .leaf, p, φ => φ p
  | .branch i tT tF, p, φ =>
      (tT.leafExpect (restrictCoord p i true) φ + tF.leafExpect (restrictCoord p i false) φ) / 2

/-- `RegTree.leafExpect` is monotone in `φ`. -/
theorem RegTree.leafExpect_mono {n d : Nat} (t : RegTree n) (p : MultilinearPoly n d)
    {φ₁ φ₂ : MultilinearPoly n d → ℝ} (h : ∀ q, φ₁ q ≤ φ₂ q) :
    t.leafExpect p φ₁ ≤ t.leafExpect p φ₂ := by
  induction t generalizing p with
  | leaf => exact h p
  | branch i tT tF ihT ihF =>
      dsimp only [RegTree.leafExpect]
      linarith [ihT (restrictCoord p i true), ihF (restrictCoord p i false)]

/-- `RegTree.leafExpect` is linear in scalar multiplication. -/
theorem RegTree.leafExpect_const_mul {n d : Nat} (t : RegTree n) (p : MultilinearPoly n d)
    (c : ℝ) (φ : MultilinearPoly n d → ℝ) :
    t.leafExpect p (fun q => c * φ q) = c * t.leafExpect p φ := by
  induction t generalizing p with
  | leaf => rfl
  | branch i tT tF ihT ihF =>
      dsimp only [RegTree.leafExpect]
      rw [ihT, ihF]; ring

/-- Builds the adaptive DSTW regularity decision tree of depth at most `D`: at each node, if the
current polynomial `p` is `τ`-regular, stop; otherwise branch on a coordinate `i` violating
`p.influence i ≤ τ^2 * p.variance`. -/
noncomputable def buildRegTree {n d : Nat} (τ : ℝ) : Nat → MultilinearPoly n d → RegTree n
  | 0, _ => .leaf
  | D + 1, p =>
      letI := Classical.dec (IsRegularPoly p τ)
      if _ : IsRegularPoly p τ then .leaf
      else
        letI := Classical.dec (∃ i : Fin n, τ ^ 2 * p.variance < p.influence i)
        if hex : ∃ i : Fin n, τ ^ 2 * p.variance < p.influence i then
          let i := hex.choose
          .branch i (buildRegTree τ D (restrictCoord p i true))
            (buildRegTree τ D (restrictCoord p i false))
        else .leaf

/-- `buildRegTree τ D p` has query depth at most `D`. -/
theorem buildRegTree_depth_le {n d : Nat} (τ : ℝ) (D : Nat) (p : MultilinearPoly n d) :
    (buildRegTree τ D p).depth ≤ D := by
  induction D generalizing p with
  | zero => simp [buildRegTree, RegTree.depth]
  | succ D ih =>
      unfold buildRegTree
      split_ifs with h1 h2
      · simp [RegTree.depth]
      · simp only [RegTree.depth]
        have ht := ih (restrictCoord p h2.choose true)
        have hf := ih (restrictCoord p h2.choose false)
        omega
      · simp [RegTree.depth]

/-- **DSTW Expected Irregular-Leaf Total-Influence Decay Theorem:**
For any degree-`d` polynomial (`1 ≤ d`), `0 < τ` with `τ^2 ≤ d`, and any depth `D : Nat`, the
leaf-averaged total influence restricted to non-`τ`-regular leaves of `buildRegTree τ D p` decays
exponentially:
`leafExpect (buildRegTree τ D p) p (fun q => if ¬ IsRegularPoly q τ then q.totalInfluence else 0)
  ≤ (1 - τ^2 / d)^D * p.totalInfluence`. -/
theorem buildRegTree_irreg_totalInfluence_le {n d : Nat} (hd : 1 ≤ d) {τ : ℝ}
    (hτd : τ ^ 2 ≤ (d : ℝ)) (D : Nat) (p : MultilinearPoly n d) :
    letI := Classical.decPred (fun q : MultilinearPoly n d => IsRegularPoly q τ)
    (buildRegTree τ D p).leafExpect p
      (fun q => if IsRegularPoly q τ then (0 : ℝ) else q.totalInfluence) ≤
      (1 - τ ^ 2 / (d : ℝ)) ^ D * p.totalInfluence := by
  let _ : DecidablePred (fun q : MultilinearPoly n d => IsRegularPoly q τ) :=
    Classical.decPred _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hfac_nn : 0 ≤ 1 - τ ^ 2 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]; exact hτd
  induction D generalizing p with
  | zero =>
      simp only [buildRegTree, RegTree.leafExpect, pow_zero, one_mul]
      split_ifs
      · exact p.totalInfluence_nonneg
      · exact le_rfl
  | succ D ih =>
      unfold buildRegTree
      by_cases hreg : IsRegularPoly p τ
      · simp only [hreg, ↓reduceDIte, RegTree.leafExpect, ↓reduceIte]
        exact mul_nonneg (pow_nonneg hfac_nn _) p.totalInfluence_nonneg
      · have hex : ∃ i : Fin n, τ ^ 2 * p.variance < p.influence i := by
          unfold IsRegularPoly at hreg; push Not at hreg; exact hreg
        simp only [hreg, ↓reduceDIte, hex, RegTree.leafExpect]
        set i := hex.choose
        have hi : τ ^ 2 * p.variance < p.influence i := hex.choose_spec
        have hT := ih (restrictCoord p i true)
        have hF := ih (restrictCoord p i false)
        have hdrop := expected_restrictCoord_totalInfluence p i
        have hinf_hi : (τ ^ 2 / (d : ℝ)) * p.totalInfluence ≤ p.influence i := by
          have htot := p.totalInfluence_le_deg_mul_variance
          have hvar : p.totalInfluence / (d : ℝ) ≤ p.variance :=
            (div_le_iff₀ hd_pos).mpr (by linarith)
          have hmul : τ ^ 2 * (p.totalInfluence / (d : ℝ)) ≤ τ ^ 2 * p.variance :=
            mul_le_mul_of_nonneg_left hvar (sq_nonneg τ)
          linarith [show (τ ^ 2 / (d : ℝ)) * p.totalInfluence =
            τ ^ 2 * (p.totalInfluence / (d : ℝ)) by ring]
        calc
          ((buildRegTree τ D (restrictCoord p i true)).leafExpect (restrictCoord p i true) _ +
              (buildRegTree τ D (restrictCoord p i false)).leafExpect (restrictCoord p i false) _) / 2
              ≤ ((1 - τ ^ 2 / (d : ℝ)) ^ D * (restrictCoord p i true).totalInfluence +
                  (1 - τ ^ 2 / (d : ℝ)) ^ D * (restrictCoord p i false).totalInfluence) / 2 := by
                linarith
          _ = (1 - τ ^ 2 / (d : ℝ)) ^ D *
                (((restrictCoord p i true).totalInfluence +
                  (restrictCoord p i false).totalInfluence) / 2) := by ring
          _ = (1 - τ ^ 2 / (d : ℝ)) ^ D * (p.totalInfluence - p.influence i) := by rw [hdrop]
          _ ≤ (1 - τ ^ 2 / (d : ℝ)) ^ D * ((1 - τ ^ 2 / (d : ℝ)) * p.totalInfluence) := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hfac_nn D)
                linarith
          _ = (1 - τ ^ 2 / (d : ℝ)) ^ (D + 1) * p.totalInfluence := by rw [pow_succ]; ring

/-- **DSTW Expected Irregular-Leaf Variance Decay Corollary:**
Since `Var(q) ≤ Inf(q)` and `Inf(p) ≤ d * Var(p)`, the leaf-averaged variance over irregular
leaves of `buildRegTree τ D p` is at most `d * (1 - τ^2 / d)^D * Var(p)`. -/
theorem buildRegTree_irreg_variance_le {n d : Nat} (hd : 1 ≤ d) {τ : ℝ}
    (hτd : τ ^ 2 ≤ (d : ℝ)) (D : Nat) (p : MultilinearPoly n d) :
    letI := Classical.decPred (fun q : MultilinearPoly n d => IsRegularPoly q τ)
    (buildRegTree τ D p).leafExpect p
      (fun q => if IsRegularPoly q τ then (0 : ℝ) else q.variance) ≤
      (d : ℝ) * (1 - τ ^ 2 / (d : ℝ)) ^ D * p.variance := by
  let _ : DecidablePred (fun q : MultilinearPoly n d => IsRegularPoly q τ) :=
    Classical.decPred _
  have h1 : (buildRegTree τ D p).leafExpect p
      (fun q => if IsRegularPoly q τ then (0 : ℝ) else q.variance) ≤
      (buildRegTree τ D p).leafExpect p
        (fun q => if IsRegularPoly q τ then (0 : ℝ) else q.totalInfluence) :=
    (buildRegTree τ D p).leafExpect_mono p fun q => by
      split_ifs
      · exact le_rfl
      · exact q.variance_le_totalInfluence
  have h2 := buildRegTree_irreg_totalInfluence_le hd hτd D p
  have hfac_nn : 0 ≤ (1 - τ ^ 2 / (d : ℝ)) ^ D :=
    pow_nonneg (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hd)).mpr hτd)) D
  calc
    _ ≤ (1 - τ ^ 2 / (d : ℝ)) ^ D * p.totalInfluence := le_trans h1 h2
    _ ≤ (1 - τ ^ 2 / (d : ℝ)) ^ D * ((d : ℝ) * p.variance) :=
        mul_le_mul_of_nonneg_left p.totalInfluence_le_deg_mul_variance hfac_nn
    _ = (d : ℝ) * (1 - τ ^ 2 / (d : ℝ)) ^ D * p.variance := by ring

/-- **Degree-`d` DSTW Regularity-Tree Decomposition (`poly_dstw_regularity_tree`):**
For every `p : MultilinearPoly n d` (`1 ≤ d`, `0 < p.variance`), every `0 < τ ≤ √d`, every
variance-floor `η > 0`, and every failure budget `ε > 0`, choosing explicit depth
`D = Nat.clog 2 (max 1 ⌈d / (η * ε)⌉) * ⌈d / τ^2⌉ = O((d / τ^2) * log(d / (η * ε)))` yields a
decision tree `T = buildRegTree τ D p` of depth `≤ D` whose leaves satisfy:
the leaf-weighted fraction of leaves that are NEITHER `τ`-regular NOR `η`-low-variance
(`q.variance < η * p.variance`) is at most `ε`. -/
theorem poly_dstw_regularity_tree {n d : Nat} (hd : 1 ≤ d) (p : MultilinearPoly n d)
    (hvar : 0 < p.variance) {τ η ε : ℝ} (hτ0 : 0 < τ) (hτd : τ ^ 2 ≤ (d : ℝ))
    (hη : 0 < η) (hε : 0 < ε) :
    let s := Nat.clog 2 (max 1 (Nat.ceil ((d : ℝ) / (η * ε))))
    let D := s * Nat.ceil ((d : ℝ) / τ ^ 2)
    let T := buildRegTree τ D p
    letI := Classical.decPred (fun q : MultilinearPoly n d =>
      ¬ IsRegularPoly q τ ∧ η * p.variance ≤ q.variance)
    T.depth ≤ D ∧
    T.leafExpect p (fun q => if ¬ IsRegularPoly q τ ∧ η * p.variance ≤ q.variance then (1 : ℝ) else 0) ≤
      ε := by
  let s := Nat.clog 2 (max 1 (Nat.ceil ((d : ℝ) / (η * ε))))
  let D := s * Nat.ceil ((d : ℝ) / τ ^ 2)
  let T := buildRegTree τ D p
  let _ : DecidablePred (fun q : MultilinearPoly n d =>
    ¬ IsRegularPoly q τ ∧ η * p.variance ≤ q.variance) := Classical.decPred _
  let _ : DecidablePred (fun q : MultilinearPoly n d => IsRegularPoly q τ) := Classical.decPred _
  refine ⟨buildRegTree_depth_le τ D p, ?_⟩
  have hηv : 0 < η * p.variance := mul_pos hη hvar
  have hmarkov : (η * p.variance) *
      T.leafExpect p (fun q => if ¬ IsRegularPoly q τ ∧ η * p.variance ≤ q.variance then (1 : ℝ) else 0) ≤
      T.leafExpect p (fun q => if IsRegularPoly q τ then (0 : ℝ) else q.variance) := by
    rw [← T.leafExpect_const_mul]
    refine T.leafExpect_mono p fun q => ?_
    by_cases hr : IsRegularPoly q τ
    · simp only [hr, not_true_eq_false, false_and, ↓reduceIte, mul_zero, le_refl]
    · by_cases hv : η * p.variance ≤ q.variance
      · simp only [hr, not_false_eq_true, hv, and_self, ↓reduceIte, mul_one]
      · simp only [hr, not_false_eq_true, hv, and_false, ↓reduceIte, mul_zero]
        exact q.variance_nonneg
  have hdec := buildRegTree_irreg_variance_le hd hτd D p
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hx0 : 0 < τ ^ 2 / (d : ℝ) := by positivity
  have hx1 : τ ^ 2 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hτd
  have hinv_eq : 1 / (τ ^ 2 / (d : ℝ)) = (d : ℝ) / τ ^ 2 := by field_simp
  have hpow : (1 - τ ^ 2 / (d : ℝ)) ^ D ≤ (1 / 2 : ℝ) ^ s := by
    dsimp only [D]
    rw [← hinv_eq]
    exact one_sub_pow_le_inv_two_pow hx0 hx1 s
  have h2s : (d : ℝ) / (η * ε) ≤ (2 : ℝ) ^ s := by
    have h1 : max 1 (Nat.ceil ((d : ℝ) / (η * ε))) ≤ 2 ^ s :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : (d : ℝ) / (η * ε) ≤ (Nat.ceil ((d : ℝ) / (η * ε)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((d : ℝ) / (η * ε)) : ℝ) ≤
        ((max 1 (Nat.ceil ((d : ℝ) / (η * ε))) : Nat) : ℝ) := by
      exact_mod_cast le_max_right 1 _
    have h4 : ((max 1 (Nat.ceil ((d : ℝ) / (η * ε))) : Nat) : ℝ) ≤ (2 : ℝ) ^ s := by
      exact_mod_cast h1
    linarith
  have hhalf_s : (1 / 2 : ℝ) ^ s ≤ η * ε / (d : ℝ) := by
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
    rw [show (η * ε / (d : ℝ))⁻¹ = (d : ℝ) / (η * ε) by field_simp]
    exact h2s
  have hbound : (d : ℝ) * (1 - τ ^ 2 / (d : ℝ)) ^ D * p.variance ≤ (η * p.variance) * ε := by
    have h1 : (d : ℝ) * (1 - τ ^ 2 / (d : ℝ)) ^ D ≤ η * ε := by
      calc
        (d : ℝ) * (1 - τ ^ 2 / (d : ℝ)) ^ D ≤ (d : ℝ) * (1 / 2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hd_pos)
        _ ≤ (d : ℝ) * (η * ε / (d : ℝ)) := mul_le_mul_of_nonneg_left hhalf_s (le_of_lt hd_pos)
        _ = η * ε := by field_simp
    nlinarith [hvar]
  have htot := le_trans hmarkov (le_trans hdec hbound)
  exact le_of_mul_le_mul_left htot hηv

end DegreeDRegularityTree

end PNP.MZ13DecisionTreeRegularityCore
