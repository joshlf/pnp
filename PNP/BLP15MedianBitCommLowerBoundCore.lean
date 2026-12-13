/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.BLP15RoundElimCorrelatedSamplingCore

/-!
# Beame–Liew–Pătraşcu (ICALP 2015) `MedianBit` Communication Lower Bound Core

This module formalizes Section 4 of Paul Beame, Vincent Liew, and Mihai Pătraşcu,
*Finding the Median (Obliviously) with Bounded Space*, ICALP 2015, LNCS 9134,
`https://doi.org/10.1007/978-3-662-47672-7_9`, `https://arxiv.org/abs/1505.00090`:

1. **`MedianBit(n)` & Order Statistics (`Section 1`):**
   - Defines exact `r`-th order statistics `orderStatVal`, `medianVal`, and `medianBit` on
     `Fin n → Fin D` (valid on arbitrary tuples, including duplicates, as well as distinct inputs).
   - Proves permutation invariance (`orderStatVal_perm`, `medianBit_perm`), even-shift invariance
     (`medianBit_shift_even`), consecutive-pair base-case reduction (`medianVal_consec_pairs`), and
     the core–shell median reduction (`medianVal_core_shell`, `medianBit_core_shell`).
2. **Hypergeometric Concentration & Symmetric Middle-Binomial Ratio (`Section 2`):**
   - Proves the Binomial-mode lower bound (`binom_prob_mode_ge`: `Pr[Bin(M, K / M) = K] ≥ 1 / (M + 1)`)
     and deduces hypergeometric prefix-sum concentration (`hypergeom_prefix_tail_le`) directly from
     `Dinur23HellingerAndMissingElementCore.prop1_hoeffding_bool` with zero external measure theory.
   - Proves the symmetric middle-binomial ratio bound (`choose_middle_ratio_le`) for both signs of
     `Δ = a - |x^s| / 2`, along with the explicit cutoff form `(1 + 10 (2 |Δ| + γ) / n) ^ γ` under
     `|Δ| + γ ≤ n / 40`, and the ratio-to-TV lemma (`tvDist_unif_of_ratio_le`).
3. **Recursive Core–Shell Hard Distribution `D^n_{m, n₀}` & Nice Partitions (`Section 3`):**
   - Defines the exact even-preserving discrete schedule `branchFactor`, `stepBound`, `nextSize`,
     `coreSize`, `shellSize`, proving the exact `Nat` tower recurrence `iterNextSize_tower_bound`.
   - Defines the recursive core–shell distribution `hardDist` (with exact shell complement size
     `|y^s| = n - γ - |x^s|`), proves exact error `1 / 2` for `0`-message base-case protocols
     (`baseCase_zeroMsg_err_eq_half`), and proves random balanced-partition niceness concentration
     (`prob_random_partition_nice_ge`).
4. **Inductive Round Elimination (`Lemma 3`) & `MedianBit` Lower Bound (`Theorem 2`, `Section 4`):**
   - Proves `lemma3_alice_step` and `lemma3_bob_step` for arbitrary nice shell splits
     `M / 3 ≤ A_s ≤ 2 M / 3` using `BLP15RoundElimCorrelatedSamplingCore.lemma1_round_elim_{alice,bob}`.
   - Proves `theorem2_det_tower_bound`, `theorem2_rand_tower_bound`, and the double-logarithmic
     round lower bound `theorem2_double_log_bound` (`t ≥ log₂ log_m n - O(1)`).
-/

namespace PNP.BLP15MedianBitCommLowerBoundCore

open PNP.IK10MomentMethodChernoffCore
open PNP.MNSW98RoundEliminationCore
open PNP.BassilySmithShuffleSeparationCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.BLP15RoundElimCorrelatedSamplingCore

/-! ## Section 1: Order Statistics, `MedianBit(n)`, and Core–Shell Reduction -/

section OrderStatistics

/-- Count of coordinates `i : Fin n` with `(x i).val ≤ v`. -/
def countLe {n D : Nat} (x : Fin n → Fin D) (v : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin n => (x i).val ≤ v).card

/-- Count of coordinates `i : Fin n` with `(x i).val < v`. -/
def countLt {n D : Nat} (x : Fin n → Fin D) (v : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin n => (x i).val < v).card

/-- Count of coordinates `i : Fin n` with `(x i).val = v`. -/
def countEq {n D : Nat} (x : Fin n → Fin D) (v : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin n => (x i).val = v).card

/-- Partition identity `countLe x v = countLt x v + countEq x v`. -/
theorem countLe_eq_countLt_add_countEq {n D : Nat} (x : Fin n → Fin D) (v : Nat) :
    countLe x v = countLt x v + countEq x v := by
  unfold countLe countLt countEq
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

/-- Monotonicity of `countLe` in the threshold `v`. -/
theorem countLe_mono {n D : Nat} (x : Fin n → Fin D) {u v : Nat} (huv : u ≤ v) :
    countLe x u ≤ countLe x v :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

/-- Strict-to-weak inequality `countLe x u ≤ countLt x v` whenever `u < v`. -/
theorem countLe_le_countLt {n D : Nat} (x : Fin n → Fin D) {u v : Nat} (huv : u < v) :
    countLe x u ≤ countLt x v :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

/-- At `v = D - 1` (for `D ≥ 1`), every coordinate satisfies `(x i).val ≤ D - 1`, so
`countLe x (D - 1) = n`. -/
theorem countLe_top {n D : Nat} (hD : 1 ≤ D) (x : Fin n → Fin D) :
    countLe x (D - 1) = n := by
  unfold countLe
  have h : (Finset.univ.filter fun i : Fin n => (x i).val ≤ D - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hi := (x i).isLt; omega
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- Permutation invariance of `countLe`. -/
theorem countLe_comp_equiv {n D : Nat} (x : Fin n → Fin D) (σ : Fin n ≃ Fin n) (v : Nat) :
    countLe (fun i => x (σ i)) v = countLe x v := by
  unfold countLe
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro i₁ _ i₂ _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [σ.apply_symm_apply] using hj

/-- Permutation invariance of `countLt`. -/
theorem countLt_comp_equiv {n D : Nat} (x : Fin n → Fin D) (σ : Fin n ≃ Fin n) (v : Nat) :
    countLt (fun i => x (σ i)) v = countLt x v := by
  unfold countLt
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro i₁ _ i₂ _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [σ.apply_symm_apply] using hj

/-- The `0`-indexed `r`-th order statistic (`(r + 1)`-th smallest value) of `x : Fin n → Fin D`,
defined as the smallest `w : Fin D` with `r + 1 ≤ countLe x w.val` (or `0` when `r ≥ n` or
`D = 0`). Works uniformly on both distinct inputs and inputs with duplicates. -/
def orderStatVal {n D : Nat} (x : Fin n → Fin D) (r : Nat) : Nat :=
  let S := Finset.univ.filter fun w : Fin D => r + 1 ≤ countLe x w.val
  if h : S.Nonempty then (S.min' h).val else 0

/-- Exact rank characterization of `orderStatVal`: for `r < n` and `1 ≤ D`, `orderStatVal x r = v`
if and only if `v < D`, `countLt x v ≤ r`, and `r + 1 ≤ countLe x v`. -/
theorem orderStatVal_eq_iff {n D : Nat} (hD : 1 ≤ D) (x : Fin n → Fin D)
    {r : Nat} (hr : r < n) (v : Nat) :
    orderStatVal x r = v ↔ v < D ∧ countLt x v ≤ r ∧ r + 1 ≤ countLe x v := by
  let S : Finset (Fin D) := Finset.univ.filter fun w : Fin D => r + 1 ≤ countLe x w.val
  have hS : S.Nonempty := by
    refine ⟨⟨D - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [countLe_top hD]; omega
  have hdef : orderStatVal x r = (S.min' hS).val := by
    simp only [orderStatVal, S, hS, ↓reduceDIte]
  have hmem_min : r + 1 ≤ countLe x (S.min' hS).val := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hlt_min : countLt x (S.min' hS).val ≤ r := by
    cases hm : (S.min' hS).val with
    | zero =>
        unfold countLt
        have he : (Finset.univ.filter fun i : Fin n => (x i).val < 0) = ∅ := by ext i; simp
        rw [he, Finset.card_empty]; omega
    | succ m =>
        have hlt_eq : countLt x (m + 1) = countLe x m := by
          unfold countLt countLe; congr 1; ext i; simp
        rw [hlt_eq]
        by_contra hge
        have hmem : (⟨m, by have := (S.min' hS).isLt; omega⟩ : Fin D) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        have hval : (S.min' hS).val ≤ m := S.min'_le _ hmem
        omega
  constructor
  · intro heq; rw [← heq, hdef]
    exact ⟨(S.min' hS).isLt, hlt_min, hmem_min⟩
  · rintro ⟨hvD, hlt, hle⟩
    rw [hdef]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have h1 := countLe_le_countLt x hlt'
      omega
    · have hmem : (⟨v, hvD⟩ : Fin D) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hmin := S.min'_le _ hmem
      have hval : (S.min' hS).val ≤ v := hmin
      omega

/-- Every `orderStatVal x r` (for `r < n`, `1 ≤ D`) is strictly less than `D`. -/
theorem orderStatVal_lt {n D : Nat} (hD : 1 ≤ D) (x : Fin n → Fin D) {r : Nat} (hr : r < n) :
    orderStatVal x r < D :=
  ((orderStatVal_eq_iff hD x hr (orderStatVal x r)).mp rfl).1

/-- Permutation invariance of `orderStatVal`. -/
theorem orderStatVal_perm {n D : Nat} (x : Fin n → Fin D) (σ : Fin n ≃ Fin n) (r : Nat) :
    orderStatVal (fun i => x (σ i)) r = orderStatVal x r := by
  unfold orderStatVal
  have hS : (Finset.univ.filter fun w : Fin D => r + 1 ≤ countLe (fun i => x (σ i)) w.val) =
      (Finset.univ.filter fun w : Fin D => r + 1 ≤ countLe x w.val) := by
    ext w; simp [countLe_comp_equiv]
  simp only [hS]

/-- Value of the median of `x : Fin n → Fin (2 * n)` (`(n / 2)`-th smallest element, `0`-indexed
rank `n / 2 - 1` for even `n ≥ 2`). -/
def medianVal (n : Nat) (x : Fin n → Fin (2 * n)) : Nat :=
  orderStatVal x (n / 2 - 1)

/-- Least significant bit of the median of `x : Fin n → Fin (2 * n)` (`MedianBit(n)`). -/
def medianBit (n : Nat) (x : Fin n → Fin (2 * n)) : Bool :=
  medianVal n x % 2 == 1

/-- Permutation invariance of `medianVal`. -/
theorem medianVal_perm (n : Nat) (x : Fin n → Fin (2 * n)) (σ : Fin n ≃ Fin n) :
    medianVal n (fun i => x (σ i)) = medianVal n x :=
  orderStatVal_perm x σ (n / 2 - 1)

/-- Permutation invariance of `medianBit`. -/
theorem medianBit_perm (n : Nat) (x : Fin n → Fin (2 * n)) (σ : Fin n ≃ Fin n) :
    medianBit n (fun i => x (σ i)) = medianBit n x := by
  unfold medianBit; rw [medianVal_perm]

/-- Even-shift invariance: adding an even offset `c` preserves `(v + c) % 2 == 1`. -/
theorem lsb_add_even (v c : Nat) (hc : 2 ∣ c) : ((v + c) % 2 == 1) = (v % 2 == 1) := by
  rcases hc with ⟨q, rfl⟩
  have h : (v + 2 * q) % 2 = v % 2 := by omega
  simp [h]

/-- Base-case consecutive pairing median: if `x i ∈ {2i, 2i + 1}` for all `i : Fin n` (with even
`n ≥ 2`), then `medianVal n x = (x ⟨n / 2 - 1, _⟩).val`. -/
theorem medianVal_consec_pairs {n : Nat} (hn : 2 ≤ n) (x : Fin n → Fin (2 * n))
    (hpair : ∀ i : Fin n, (x i).val = 2 * i.val ∨ (x i).val = 2 * i.val + 1) :
    medianVal n x = (x ⟨n / 2 - 1, by omega⟩).val := by
  unfold medianVal
  rw [orderStatVal_eq_iff (by omega) x (by omega)]
  let idx : Fin n := ⟨n / 2 - 1, by omega⟩
  have hidx_val : idx.val = n / 2 - 1 := rfl
  refine ⟨(x idx).isLt, ?_, ?_⟩
  · have hsub : (Finset.univ.filter fun i : Fin n => (x i).val < (x idx).val) ⊆
        Finset.univ.filter fun i : Fin n => i.val < idx.val := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hne : i = idx
      · subst hne; omega
      · rcases hpair i with h1 | h1 <;> rcases hpair idx with h2 | h2 <;>
          have : i.val ≠ idx.val := fun h => hne (Fin.ext h) <;> omega
    calc countLt x (x idx).val
        ≤ (Finset.univ.filter fun i : Fin n => i.val < idx.val).card := Finset.card_le_card hsub
      _ = n / 2 - 1 := by
          refine (Finset.card_bij
            (fun i hi => (⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n / 2 - 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [idx]; have := j.isLt; omega⟩, rfl⟩)).trans
            (by simp)
  · have hsup : (Finset.univ.filter fun i : Fin n => i.val ≤ idx.val) ⊆
        Finset.univ.filter fun i : Fin n => (x i).val ≤ (x idx).val := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hne : i = idx
      · subst hne; exact le_rfl
      · rcases hpair i with h1 | h1 <;> rcases hpair idx with h2 | h2 <;>
          have : i.val ≠ idx.val := fun h => hne (Fin.ext h) <;> omega
    have hcard : (Finset.univ.filter fun i : Fin n => i.val ≤ idx.val).card = n / 2 := by
      refine (Finset.card_bij
        (fun i hi => (⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n / 2)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [idx]; have := j.isLt; omega⟩, rfl⟩)).trans
        (by simp)
    have hle := Finset.card_le_card hsup
    rw [hcard] at hle
    change n / 2 - 1 + 1 ≤ countLe x (x idx).val
    unfold countLe; omega

/-- **Core–Shell Median Reduction (`BLP15 §4`):**
Suppose `x : Fin n → Fin (2 * n)` (`2 ∣ n`, `n ≥ 2`) splits via a bijection `e` into:
- `M = n - k * n'` shell elements, of which exactly `K_j = n / 2 - (j * n' + n' / 2)` lie strictly
  below `M` and the remaining `M - K_j` lie in `[n + k * n', 2 * n)`, and
- `k` core blocks of even size `n' ≥ 2`, where block `t : Fin k` has shifted values
  `M + 2 * t * n' + sub t u` with `sub t u < 2 * n'`.
Then `medianVal n x = M + 2 * j * n' + medianVal n' (sub j)`, and since `2 ∣ M`,
`medianBit n x = medianBit n' (sub j)`. -/
theorem medianVal_core_shell {n k n' : Nat} (hn : 2 ∣ n) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n')
    (hγ : 2 * (k * n') ≤ n) (x : Fin n → Fin (2 * n))
    (e : (Fin (n - k * n') ⊕ (Fin k × Fin n')) ≃ Fin n)
    (sub : Fin k → Fin n' → Fin (2 * n')) (j : Fin k)
    (hshell_small : (Finset.univ.filter fun u : Fin (n - k * n') =>
        (x (e (Sum.inl u))).val < n - k * n').card = n / 2 - (j.val * n' + n' / 2))
    (hshell_dichot : ∀ u : Fin (n - k * n'),
        (x (e (Sum.inl u))).val < n - k * n' ∨ n + k * n' ≤ (x (e (Sum.inl u))).val)
    (hcore : ∀ (t : Fin k) (u : Fin n'),
        (x (e (Sum.inr (t, u)))).val = (n - k * n') + 2 * t.val * n' + (sub t u).val) :
    medianVal n x = (n - k * n') + 2 * j.val * n' + medianVal n' (sub j) ∧
    medianBit n x = medianBit n' (sub j) := by
  have hnpos : 2 ≤ n := by
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (by intro hk; subst hk; exact Fin.elim0 j)
    have hmul : 2 ≤ k * n' := by nlinarith
    omega
  let off : Nat := (n - k * n') + 2 * j.val * n'
  let mj : Nat := medianVal n' (sub j)
  have hmj_spec := (orderStatVal_eq_iff (by omega) (sub j) (by omega) mj).mp rfl
  have hmj_lt : mj < 2 * n' := hmj_spec.1
  have hmj_clt : countLt (sub j) mj ≤ n' / 2 - 1 := hmj_spec.2.1
  have hmj_cle : n' / 2 ≤ countLe (sub j) mj := by have := hmj_spec.2.2; omega
  have hj_bound : (j.val + 1) * n' ≤ k * n' := Nat.mul_le_mul_right n' j.isLt
  have hj_exp : 2 * j.val * n' + 2 * n' = 2 * ((j.val + 1) * n') := by ring
  have hoff_def : off = (n - k * n') + 2 * j.val * n' := rfl
  have hoff_lt : off + mj < 2 * n := by omega
  have hcount_split : ∀ (P : Nat → Prop) [DecidablePred P],
      (Finset.univ.filter fun i : Fin n => P (x i).val).card =
      (Finset.univ.filter fun u : Fin (n - k * n') => P (x (e (Sum.inl u))).val).card +
      ∑ t : Fin k, (Finset.univ.filter fun u : Fin n' => P (x (e (Sum.inr (t, u)))).val).card := by
    intro P _
    have h1 : (Finset.univ.filter fun i : Fin n => P (x i).val).card =
        (Finset.univ.filter fun q : Fin (n - k * n') ⊕ (Fin k × Fin n') => P (x (e q)).val).card := by
      refine (Finset.card_bij (fun q _ => e q) ?_ ?_ ?_).symm
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro q₁ _ q₂ _ h; exact e.injective h
      · intro i hi
        refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [e.apply_symm_apply] using hi
    rw [h1]
    have hsum : (Finset.univ.filter fun q : Fin (n - k * n') ⊕ (Fin k × Fin n') => P (x (e q)).val).card =
        (Finset.univ.filter fun u : Fin (n - k * n') => P (x (e (Sum.inl u))).val).card +
        (Finset.univ.filter fun tu : Fin k × Fin n' => P (x (e (Sum.inr tu))).val).card := by
      simp only [Finset.card_filter]; exact Fintype.sum_sum_type _
    rw [hsum]; congr 1
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hlt_core : ∀ t : Fin k,
      (Finset.univ.filter fun u : Fin n' => (x (e (Sum.inr (t, u)))).val < off + mj).card =
      if t.val < j.val then n' else if t = j then countLt (sub j) mj else 0 := by
    intro t
    by_cases hlt : t.val < j.val
    · simp only [hlt, ↓reduceIte]
      have hall : (Finset.univ.filter fun u : Fin n' => (x (e (Sum.inr (t, u)))).val < off + mj) =
          Finset.univ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hcore t u]
        have hu := (sub t u).isLt
        have hmul : 2 * (t.val + 1) * n' ≤ 2 * j.val * n' := Nat.mul_le_mul_right n' (by omega)
        have hstep : 2 * t.val * n' + 2 * n' = 2 * (t.val + 1) * n' := by ring
        omega
      rw [hall, Finset.card_univ, Fintype.card_fin]
    · by_cases heq : t = j
      · subst heq; simp only [lt_irrefl, ↓reduceIte]
        unfold countLt; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcore t u]; omega
      · simp only [hlt, heq, ↓reduceIte]
        have hgt : j.val < t.val := by
          have : t.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        have hemp : (Finset.univ.filter fun u : Fin n' => (x (e (Sum.inr (t, u)))).val < off + mj) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          rw [hcore t u]
          have hmul : 2 * (j.val + 1) * n' ≤ 2 * t.val * n' := Nat.mul_le_mul_right n' (by omega)
          have hstep : 2 * j.val * n' + 2 * n' = 2 * (j.val + 1) * n' := by ring
          omega
        rw [hemp, Finset.card_empty]
  have hle_core : ∀ t : Fin k,
      (Finset.univ.filter fun u : Fin n' => (x (e (Sum.inr (t, u)))).val ≤ off + mj).card =
      if t.val < j.val then n' else if t = j then countLe (sub j) mj else 0 := by
    intro t
    by_cases hlt : t.val < j.val
    · simp only [hlt, ↓reduceIte]
      have hall : (Finset.univ.filter fun u : Fin n' => (x (e (Sum.inr (t, u)))).val ≤ off + mj) =
          Finset.univ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hcore t u]
        have hu := (sub t u).isLt
        have hmul : 2 * (t.val + 1) * n' ≤ 2 * j.val * n' := Nat.mul_le_mul_right n' (by omega)
        have hstep : 2 * t.val * n' + 2 * n' = 2 * (t.val + 1) * n' := by ring
        omega
      rw [hall, Finset.card_univ, Fintype.card_fin]
    · by_cases heq : t = j
      · subst heq; simp only [lt_irrefl, ↓reduceIte]
        unfold countLe; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcore t u]; omega
      · simp only [hlt, heq, ↓reduceIte]
        have hgt : j.val < t.val := by
          have : t.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        have hemp : (Finset.univ.filter fun u : Fin n' => (x (e (Sum.inr (t, u)))).val ≤ off + mj) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_le]
          rw [hcore t u]
          have hmul : 2 * (j.val + 1) * n' ≤ 2 * t.val * n' := Nat.mul_le_mul_right n' (by omega)
          have hstep : 2 * j.val * n' + 2 * n' = 2 * (j.val + 1) * n' := by ring
          omega
        rw [hemp, Finset.card_empty]
  have hlt_top : off + mj < n + k * n' := by omega
  have hshell_lt : (Finset.univ.filter fun u : Fin (n - k * n') => (x (e (Sum.inl u))).val < off + mj).card =
      n / 2 - (j.val * n' + n' / 2) := by
    rw [← hshell_small]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hshell_dichot u with hs | hb <;> (constructor <;> intro _ <;> omega)
  have hshell_le : (Finset.univ.filter fun u : Fin (n - k * n') => (x (e (Sum.inl u))).val ≤ off + mj).card =
      n / 2 - (j.val * n' + n' / 2) := by
    rw [← hshell_small]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hshell_dichot u with hs | hb <;> (constructor <;> intro _ <;> omega)
  have hsum_ind : ∀ (c : Nat),
      (∑ t : Fin k, if t.val < j.val then n' else if t = j then c else 0) = j.val * n' + c := by
    intro c
    have hsplit : (∑ t : Fin k, if t.val < j.val then n' else if t = j then c else 0) =
        (∑ t : Fin k, if t.val < j.val then n' else 0) +
        (∑ t : Fin k, if t = j then c else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hlt : t.val < j.val
      · have hne : t ≠ j := fun h => by subst h; omega
        simp [hlt, hne]
      · simp [hlt]
    rw [hsplit]
    have h2 : (∑ t : Fin k, if t = j then c else 0) = c := by simp
    have h1 : (∑ t : Fin k, if t.val < j.val then n' else 0) = j.val * n' := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      refine (Finset.card_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin j.val))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun a _ => ⟨⟨a.val, by have := a.isLt; have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)).trans (by simp)
    rw [h1, h2]
  have hval : medianVal n x = off + mj := by
    unfold medianVal
    rw [orderStatVal_eq_iff (by omega) x (by omega)]
    have hlt_tot : countLt x (off + mj) = (n / 2 - (j.val * n' + n' / 2)) + (j.val * n' + countLt (sub j) mj) := by
      unfold countLt; rw [hcount_split (fun v => v < off + mj), hshell_lt]; simp_rw [hlt_core]; rw [hsum_ind]; rfl
    have hle_tot : countLe x (off + mj) = (n / 2 - (j.val * n' + n' / 2)) + (j.val * n' + countLe (sub j) mj) := by
      unfold countLe; rw [hcount_split (fun v => v ≤ off + mj), hshell_le]; simp_rw [hle_core]; rw [hsum_ind]; rfl
    have hsub_le : j.val * n' + n' / 2 ≤ n / 2 := by
      rcases hn' with ⟨q', rfl⟩
      have hdiv : (2 * q') / 2 = q' := by omega
      have h1 : 2 * (j.val * (2 * q') + q') ≤ 2 * (k * (2 * q')) := by
        calc 2 * (j.val * (2 * q') + q') = (2 * j.val + 1) * (2 * q') := by ring
          _ ≤ (2 * k) * (2 * q') := Nat.mul_le_mul_right (2 * q') (by have := j.isLt; omega)
          _ = 2 * (k * (2 * q')) := by ring
      omega
    refine ⟨hoff_lt, ?_, ?_⟩ <;> omega
  refine ⟨hval, ?_⟩
  unfold medianBit
  rw [hval]
  have heven_off : 2 ∣ off := by
    rcases hn with ⟨qn, rfl⟩; rcases hn' with ⟨qn', rfl⟩
    refine ⟨qn - k * qn' + j.val * (2 * qn'), ?_⟩
    have hmul : k * (2 * qn') = 2 * (k * qn') := by ring
    have hmul2 : 2 * j.val * (2 * qn') = 2 * (j.val * (2 * qn')) := by ring
    omega
  rw [Nat.add_comm]
  exact lsb_add_even mj off heven_off

end OrderStatistics

/-! ## Section 2: Hypergeometric Concentration & Symmetric Middle-Binomial Ratio -/

section HypergeometricAndBinomial

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliProbDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bool where
  p b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

/-- Expectation of `boolInd` under `bernoulliProbDist p` equals `p`. -/
theorem expect_boolInd_bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expect (bernoulliProbDist p hp0 hp1) boolInd = p := by
  unfold expect bernoulliProbDist boolInd
  simp

/-- Hamming weight of a Boolean vector `v : Fin M → Bool`. -/
def hammingWeight {M : Nat} (v : Fin M → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin M => v i = true).card

/-- Sum of `boolInd (v i)` over `i : Fin M` equals `(hammingWeight v : ℝ)`. -/
theorem sum_boolInd_eq_hammingWeight {M : Nat} (v : Fin M → Bool) :
    ∑ i : Fin M, boolInd (v i) = (hammingWeight v : ℝ) := by
  unfold boolInd hammingWeight
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp

/-- Number of Boolean vectors `v : Fin M → Bool` of Hamming weight `K` equals `M.choose K`. -/
theorem card_hammingWeight_eq_choose (M K : Nat) :
    (Finset.univ.filter fun v : Fin M → Bool => hammingWeight v = K).card = M.choose K := by
  let e : (Fin M → Bool) ≃ Finset (Fin M) :=
    { toFun := fun v => Finset.univ.filter fun i => v i = true
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun v => by funext i; cases h : v i <;> simp [h]
      right_inv := fun S => by ext i; simp }
  have h1 : (Finset.univ.filter fun v : Fin M → Bool => hammingWeight v = K).card =
      (Finset.powersetCard K (Finset.univ : Finset (Fin M))).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      have hv' : (e v).card = K := (Finset.mem_filter.mp hv).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv'⟩
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro S hS
      refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hset : (Finset.univ.filter fun i : Fin M => e.symm S i = true) = S := by
        ext i; simp [e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold hammingWeight; rw [hset, hcard]⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Pointwise probability of `v : Fin M → Bool` under `prodSeqProbDist Bool M (fun _ => bern p)`
depends only on `hammingWeight v`: it equals `p ^ (hammingWeight v) * (1 - p) ^ (M - hammingWeight v)`. -/
theorem prodSeq_bernoulli_p {M : Nat} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin M → Bool) :
    (prodSeqProbDist Bool M (fun _ => bernoulliProbDist p hp0 hp1)).p v =
      p ^ (hammingWeight v) * (1 - p) ^ (M - hammingWeight v) := by
  rw [prodSeqProbDist_p_eq_prod]
  let S := Finset.univ.filter fun i : Fin M => v i = true
  have hcompl : Sᶜ.card = M - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [← Finset.prod_mul_prod_compl S (fun i => (bernoulliProbDist p hp0 hp1).p (v i))]
  have hS : ∏ i ∈ S, (bernoulliProbDist p hp0 hp1).p (v i) = p ^ S.card := by
    calc _ = ∏ _i ∈ S, p := Finset.prod_congr rfl fun i hi => by
          have hv := (Finset.mem_filter.mp hi).2; simp [bernoulliProbDist, hv]
      _ = p ^ S.card := Finset.prod_const p
  have hSc : ∏ i ∈ Sᶜ, (bernoulliProbDist p hp0 hp1).p (v i) = (1 - p) ^ (M - S.card) := by
    calc _ = ∏ _i ∈ Sᶜ, (1 - p) := Finset.prod_congr rfl fun i hi => by
          have hv : v i ≠ true := fun ht => (Finset.mem_compl.mp hi)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)
          have hvf : v i = false := Bool.eq_false_iff.mpr hv
          simp [bernoulliProbDist, hvf]
      _ = (1 - p) ^ Sᶜ.card := Finset.prod_const (1 - p)
      _ = (1 - p) ^ (M - S.card) := by rw [hcompl]
  rw [hS, hSc]; rfl

/-- **Binomial-Mode Lower Bound (`0`-BB):**
For `1 ≤ M` and `0 ≤ K ≤ M`, letting `p = K / M`, the Binomial probability mass
`C(M, K) * p ^ K * (1 - p) ^ (M - K)` is the maximum over all `j ≤ M` and is therefore at least
`1 / (M + 1)`. -/
theorem binom_prob_mode_ge {M K : Nat} (hM : 1 ≤ M) (hKM : K ≤ M) :
    ((M : ℝ) + 1)⁻¹ ≤
      (M.choose K : ℝ) * ((K : ℝ) / (M : ℝ)) ^ K * (1 - (K : ℝ) / (M : ℝ)) ^ (M - K) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (K : ℝ) / (M : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg K) hMpos.le
  have h1p : 1 - p = ((M - K : Nat) : ℝ) / (M : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hKM]; field_simp [hMpos.ne']
  have hp1 : 0 ≤ 1 - p := by rw [h1p]; positivity
  let term (j : Nat) : ℝ := (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)
  have hch_eq : ∀ j < M, (M.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (M.choose j : ℝ) * ((M : ℝ) - (j : ℝ)) := by
    intro j hjM
    have hNat : M.choose (j + 1) * (j + 1) = M.choose j * (M - j) := by
      have h := Nat.choose_succ_right_eq M j
      linarith
    have hR : ((M.choose (j + 1) * (j + 1) : Nat) : ℝ) = ((M.choose j * (M - j) : Nat) : ℝ) := by
      exact_mod_cast hNat
    push_cast at hR
    rwa [Nat.cast_sub hjM.le] at hR
  have hstep_up : ∀ j, j + 1 ≤ K → term j ≤ term (j + 1) := by
    intro j hj
    dsimp only [term]
    have hjM : j < M := by omega
    have hch := hch_eq j hjM
    have hpow_p : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow_q : (1 - p) ^ (M - j) = (1 - p) ^ (M - (j + 1)) * (1 - p) := by
      have hsub : M - j = (M - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
    rw [hpow_p, hpow_q]
    have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hM_mul : (M.choose j : ℝ) * p ^ j * ((1 - p) ^ (M - (j + 1)) * (1 - p)) * ((j : ℝ) + 1) ≤
        (M.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (M - (j + 1)) * ((j : ℝ) + 1) := by
      have hL : (M.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (M - (j + 1)) * ((j : ℝ) + 1) =
          (M.choose j : ℝ) * ((M : ℝ) - (j : ℝ)) * p ^ j * (1 - p) ^ (M - (j + 1)) * p := by
        calc _ = ((M.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p ^ j * (1 - p) ^ (M - (j + 1)) * p) := by ring
          _ = ((M.choose j : ℝ) * ((M : ℝ) - (j : ℝ))) * (p ^ j * (1 - p) ^ (M - (j + 1)) * p) := by rw [hch]
          _ = _ := by ring
      rw [hL]
      have hineq : ((j : ℝ) + 1) * (1 - p) ≤ ((M : ℝ) - (j : ℝ)) * p := by
        rw [h1p, Nat.cast_sub hKM]; dsimp only [p]
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hMpos]
        have hjK : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
        nlinarith
      have hnn : 0 ≤ (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - (j + 1)) := by positivity
      calc (M.choose j : ℝ) * p ^ j * ((1 - p) ^ (M - (j + 1)) * (1 - p)) * ((j : ℝ) + 1)
          = ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - (j + 1))) * (((j : ℝ) + 1) * (1 - p)) := by ring
        _ ≤ ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - (j + 1))) * (((M : ℝ) - (j : ℝ)) * p) :=
          mul_le_mul_of_nonneg_left hineq hnn
        _ = _ := by ring
    exact le_of_mul_le_mul_right hM_mul hj1pos
  have hstep_dn : ∀ j, K ≤ j → j < M → term (j + 1) ≤ term j := by
    intro j hj hjM
    dsimp only [term]
    have hch := hch_eq j hjM
    have hpow_p : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow_q : (1 - p) ^ (M - j) = (1 - p) ^ (M - (j + 1)) * (1 - p) := by
      have hsub : M - j = (M - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
    rw [hpow_p, hpow_q]
    have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hM_mul : (M.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (M - (j + 1)) * ((j : ℝ) + 1) ≤
        (M.choose j : ℝ) * p ^ j * ((1 - p) ^ (M - (j + 1)) * (1 - p)) * ((j : ℝ) + 1) := by
      have hL : (M.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (M - (j + 1)) * ((j : ℝ) + 1) =
          (M.choose j : ℝ) * ((M : ℝ) - (j : ℝ)) * p ^ j * (1 - p) ^ (M - (j + 1)) * p := by
        calc _ = ((M.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p ^ j * (1 - p) ^ (M - (j + 1)) * p) := by ring
          _ = ((M.choose j : ℝ) * ((M : ℝ) - (j : ℝ))) * (p ^ j * (1 - p) ^ (M - (j + 1)) * p) := by rw [hch]
          _ = _ := by ring
      rw [hL]
      have hineq : ((M : ℝ) - (j : ℝ)) * p ≤ ((j : ℝ) + 1) * (1 - p) := by
        rw [h1p, Nat.cast_sub hKM]; dsimp only [p]
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hMpos]
        have hKj : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hKM' : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
        nlinarith
      have hnn : 0 ≤ (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - (j + 1)) := by positivity
      calc (M.choose j : ℝ) * ((M : ℝ) - (j : ℝ)) * p ^ j * (1 - p) ^ (M - (j + 1)) * p
          = ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - (j + 1))) * (((M : ℝ) - (j : ℝ)) * p) := by ring
        _ ≤ ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - (j + 1))) * (((j : ℝ) + 1) * (1 - p)) :=
          mul_le_mul_of_nonneg_left hineq hnn
        _ = _ := by ring
    exact le_of_mul_le_mul_right hM_mul hj1pos
  have hmax : ∀ j ∈ Finset.range (M + 1), term j ≤ term K := by
    intro j hj
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_or_gt j K with hle | hgt
    · have hup : ∀ d, j + d ≤ K → term j ≤ term (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
            intro hd
            exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]; exact hup d (by omega)
    · have hdn : ∀ d, K + d ≤ M → term (K + d) ≤ term K := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
            intro hd
            exact le_trans (hstep_dn (K + d) (by omega) (by omega)) (ih (by omega))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
      rw [hd]; exact hdn d (by omega)
  have hsum : ∑ j ∈ Finset.range (M + 1), term j = 1 := by
    have hbin := add_pow p (1 - p) M
    have h1 : (p + (1 - p)) ^ M = 1 := by ring_nf
    rw [h1] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [term]; ring
  have hle_sum : (1 : ℝ) ≤ ((M : ℝ) + 1) * term K := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (M + 1), term j := hsum.symm
      _ ≤ ∑ _j ∈ Finset.range (M + 1), term K := Finset.sum_le_sum hmax
      _ = ((M : ℝ) + 1) * term K := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos]
  linarith

/-- Subtype of Boolean vectors of length `M` and exact Hamming weight `K`. -/
abbrev WeightVec (M K : Nat) := {v : Fin M → Bool // hammingWeight v = K}

/-- Uniform probability distribution over all `C(M, K)` Boolean vectors of Hamming weight `K`. -/
noncomputable def unifWeightDist (M K : Nat) (hKM : K ≤ M) : ProbDist (WeightVec M K) where
  p _ := (M.choose K : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    have hch : 0 < M.choose K := Nat.choose_pos hKM
    have hchR : (0 : ℝ) < (M.choose K : ℝ) := Nat.cast_pos.mpr hch
    have hcard : Fintype.card (WeightVec M K) = M.choose K := by
      rw [Fintype.card_subtype]
      exact card_hammingWeight_eq_choose M K
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_inv_cancel₀ hchR.ne']

/-- **Zero-Black-Box Hypergeometric Prefix-Sum Concentration (`0`-BB):**
For `1 ≤ A_s ≤ M` and `0 ≤ K ≤ M`, under a uniform Hamming-weight-`K` Boolean vector `v` of length
`M`, the weight `a` of its prefix `Fin A_s` concentrates around `(K / M) * A_s` via
`Dinur23.prop1_hoeffding_bool` and `binom_prob_mode_ge`:
`Pr[η ≤ |a - (K / M) * A_s|] ≤ 2 (M + 1) * exp(-η² / (2 A_s))`. -/
theorem hypergeom_prefix_tail_le {M A_s K : Nat} (hA : 1 ≤ A_s) (hAM : A_s ≤ M) (hKM : K ≤ M)
    {η : ℝ} (hη : 0 ≤ η) :
    probEvent (unifWeightDist M K hKM)
      (fun v => η ≤ |(hammingWeight (fun i : Fin A_s => v.1 ⟨i.val, by omega⟩) : ℝ) -
          ((K : ℝ) / (M : ℝ)) * (A_s : ℝ)|) ≤
      2 * ((M : ℝ) + 1) * Real.exp (-η ^ 2 / (2 * (A_s : ℝ))) := by
  classical
  have hM : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (K : ℝ) / (M : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg K) hMpos.le
  have hp1 : p ≤ 1 := (div_le_one hMpos).mpr (Nat.cast_le.mpr hKM)
  let B := bernoulliProbDist p hp0 hp1
  let PM := prodSeqProbDist Bool M (fun _ => B)
  let PA := prodSeqProbDist Bool A_s (fun _ => B)
  let qK : ℝ := (M.choose K : ℝ) * p ^ K * (1 - p) ^ (M - K)
  have hmode : ((M : ℝ) + 1)⁻¹ ≤ qK := binom_prob_mode_ge hM hKM
  have hqKpos : 0 < qK := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hmode
  let pref (v : Fin M → Bool) : Fin A_s → Bool := fun i => v ⟨i.val, by omega⟩
  let E (u : Fin A_s → Bool) : Prop := η ≤ |(hammingWeight u : ℝ) - p * (A_s : ℝ)|
  have hmul_le : qK * probEvent (unifWeightDist M K hKM) (fun v => E (pref v.1)) ≤
      probEvent PM (fun v => E (pref v)) := by
    unfold probEvent unifWeightDist
    dsimp only
    rw [Finset.mul_sum]
    have hchpos : (0 : ℝ) < (M.choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hKM)
    have hL : ∑ v : WeightVec M K, qK * (if E (pref v.1) then (M.choose K : ℝ)⁻¹ else 0) =
        ∑ v : Fin M → Bool, if hammingWeight v = K ∧ E (pref v) then PM.p v else 0 := by
      have hsub : ∑ v : WeightVec M K, qK * (if E (pref v.1) then (M.choose K : ℝ)⁻¹ else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin M → Bool => hammingWeight v = K),
            if E (pref v) then PM.p v else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun v : Fin M → Bool => hammingWeight v = K)
          (fun _ => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
          (fun v => qK * (if E (pref v) then (M.choose K : ℝ)⁻¹ else 0))]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hwt : hammingWeight v = K := (Finset.mem_filter.mp hv).2
        by_cases hE : E (pref v)
        · simp only [hE, ↓reduceIte]
          rw [prodSeq_bernoulli_p p hp0 hp1 v, hwt]
          dsimp only [qK]
          field_simp [hchpos.ne']
        · simp [hE]
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by
        by_cases h1 : hammingWeight v = K <;> by_cases h2 : E (pref v) <;> simp [h1, h2]
    rw [hL]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hE : E (pref v)
    · by_cases hK : hammingWeight v = K <;> simp [hE, hK, PM.nonneg v]
    · simp [hE]
  have hmarg : probEvent PM (fun v => E (pref v)) = probEvent PA E := by
    let e : (Fin M → Bool) ≃ (Fin A_s → Bool) × (Fin (M - A_s) → Bool) :=
      { toFun := fun v => (pref v, fun j => v ⟨A_s + j.val, by have := j.isLt; omega⟩)
        invFun := fun q i => if h : i.val < A_s then q.1 ⟨i.val, h⟩
            else q.2 ⟨i.val - A_s, by have := i.isLt; omega⟩
        left_inv := fun v => by
          funext i; by_cases h : i.val < A_s
          · simp [pref, h]
          · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨u, w⟩ => Prod.ext
          (funext fun i => by simp [pref, i.isLt])
          (funext fun j => by
            have hnot : ¬(A_s + j.val < A_s) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega) }
    have hsplit : ∀ v : Fin M → Bool,
        PM.p v = PA.p (e v).1 * (prodSeqProbDist Bool (M - A_s) (fun _ => B)).p (e v).2 := by
      intro v
      dsimp only [PM, PA, e]
      rw [prodSeqProbDist_p_eq_prod, prodSeqProbDist_p_eq_prod, prodSeqProbDist_p_eq_prod]
      let eIdx : Fin M ≃ Fin A_s ⊕ Fin (M - A_s) :=
        { toFun := fun i => if h : i.val < A_s then Sum.inl ⟨i.val, h⟩
              else Sum.inr ⟨i.val - A_s, by have := i.isLt; omega⟩
          invFun := fun s => match s with
            | Sum.inl a => ⟨a.val, by have := a.isLt; omega⟩
            | Sum.inr b => ⟨A_s + b.val, by have := b.isLt; omega⟩
          left_inv := fun i => by
            by_cases h : i.val < A_s
            · simp [h]
            · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
          right_inv := fun s => by
            cases s with
            | inl a => simp [a.isLt]
            | inr b =>
                have hnot : ¬(A_s + b.val < A_s) := by omega
                simp [hnot] }
      rw [Fintype.prod_equiv eIdx (fun i => B.p (v i))
        (fun s => match s with
          | Sum.inl a => B.p (v ⟨a.val, by have := a.isLt; omega⟩)
          | Sum.inr b => B.p (v ⟨A_s + b.val, by have := b.isLt; omega⟩))
        (fun i => by
          simp only [eIdx, Equiv.coe_fn_mk]
          by_cases h : i.val < A_s
          · simp [h]
          · simp only [h, ↓reduceDIte]; congr 2; apply Fin.ext; dsimp only; omega)]
      exact Fintype.prod_sum_type _
    unfold probEvent
    rw [Fintype.sum_equiv e (fun v => if E (pref v) then PM.p v else 0)
      (fun q => if E q.1 then PA.p q.1 * (prodSeqProbDist Bool (M - A_s) (fun _ => B)).p q.2 else 0)
      (fun v => by
        have hpv := hsplit v
        dsimp only [e] at hpv ⊢
        by_cases hE : E (pref v) <;> simp [hE, hpv])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hE : E u
    · simp only [hE, ↓reduceIte, ← Finset.mul_sum, (prodSeqProbDist Bool (M - A_s) (fun _ => B)).sum_one, mul_one]
    · simp [hE]
  have hhoef : probEvent PA E ≤ 2 * Real.exp (-η ^ 2 / (2 * (A_s : ℝ))) := by
    have hh := prop1_hoeffding_bool (α := Bool) hA (fun _ => B) (fun _ b => b) hη
    have heq : probEvent PA E =
        probEvent PA (fun u => η ≤ |∑ i : Fin A_s, (boolInd (u i) - expect B boolInd)|) := by
      unfold probEvent; refine Finset.sum_congr rfl fun u _ => ?_
      have hsum : ∑ i : Fin A_s, (boolInd (u i) - expect B boolInd) =
          (hammingWeight u : ℝ) - p * (A_s : ℝ) := by
        rw [Finset.sum_sub_distrib, sum_boolInd_eq_hammingWeight,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          expect_boolInd_bernoulli p hp0 hp1]
        ring
      simp [E, hsum]
    rw [heq]; exact hh
  have h1 : ((M : ℝ) + 1)⁻¹ * probEvent (unifWeightDist M K hKM) (fun v => E (pref v.1)) ≤
      2 * Real.exp (-η ^ 2 / (2 * (A_s : ℝ))) := by
    have hnn : 0 ≤ probEvent (unifWeightDist M K hKM) (fun v => E (pref v.1)) := by
      unfold probEvent
      exact Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact (unifWeightDist M K hKM).nonneg v
        · exact le_rfl
    calc _ ≤ qK * probEvent (unifWeightDist M K hKM) (fun v => E (pref v.1)) :=
          mul_le_mul_of_nonneg_right hmode hnn
      _ ≤ probEvent PM (fun v => E (pref v)) := hmul_le
      _ = probEvent PA E := hmarg
      _ ≤ 2 * Real.exp (-η ^ 2 / (2 * (A_s : ℝ))) := hhoef
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  calc probEvent (unifWeightDist M K hKM) (fun v => E (pref v.1))
      = ((M : ℝ) + 1) * (((M : ℝ) + 1)⁻¹ * probEvent (unifWeightDist M K hKM) (fun v => E (pref v.1))) := by
        field_simp [hM1pos.ne']
    _ ≤ ((M : ℝ) + 1) * (2 * Real.exp (-η ^ 2 / (2 * (A_s : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 hM1pos.le
    _ = 2 * ((M : ℝ) + 1) * Real.exp (-η ^ 2 / (2 * (A_s : ℝ))) := by ring

/-- One-step symmetric middle-binomial ratio bound with explicit denominator floor `D > 0`:
if `D ≤ r + 1`, `D ≤ M - r`, and both `|r - M / 2| ≤ R` and `|(r + 1) - M / 2| ≤ R`, then both
`C(M, r + 1) ≤ (1 + 2 R / D) * C(M, r)` and `C(M, r) ≤ (1 + 2 R / D) * C(M, r + 1)`. -/
theorem choose_middle_step_le {M r : Nat} {R D : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hr_lo : D ≤ (r : ℝ) + 1) (hr_hi : D ≤ (M : ℝ) - (r : ℝ))
    (hr1 : |(r : ℝ) - (M : ℝ) / 2| ≤ R) (hr2 : |((r : ℝ) + 1) - (M : ℝ) / 2| ≤ R) :
    (M.choose (r + 1) : ℝ) ≤ (1 + 2 * R / D) * (M.choose r : ℝ) ∧
    (M.choose r : ℝ) ≤ (1 + 2 * R / D) * (M.choose (r + 1) : ℝ) := by
  have hrM : r < M := by
    have : (r : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  have hch : (M.choose (r + 1) : ℝ) * ((r : ℝ) + 1) = (M.choose r : ℝ) * ((M : ℝ) - (r : ℝ)) := by
    have hNat : M.choose (r + 1) * (r + 1) = M.choose r * (M - r) := by
      have h := Nat.choose_succ_right_eq M r; linarith
    have hR' : ((M.choose (r + 1) * (r + 1) : Nat) : ℝ) = ((M.choose r * (M - r) : Nat) : ℝ) := by
      exact_mod_cast hNat
    push_cast at hR'
    rwa [Nat.cast_sub hrM.le] at hR'
  have hdiff_abs : |((M : ℝ) - (r : ℝ)) - ((r : ℝ) + 1)| ≤ 2 * R := by
    have h1 := abs_le.mp hr1
    have h2 := abs_le.mp hr2
    rw [abs_le]; constructor <;> linarith
  have hdiff := abs_le.mp hdiff_abs
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hmr_pos : (0 : ℝ) < (M : ℝ) - (r : ℝ) := by linarith
  constructor
  · have hstep : (M : ℝ) - (r : ℝ) ≤ (1 + 2 * R / D) * ((r : ℝ) + 1) := by
      have h1 : 2 * R ≤ (2 * R / D) * ((r : ℝ) + 1) := by
        calc 2 * R = (2 * R / D) * D := by field_simp [hD.ne']
          _ ≤ (2 * R / D) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hr_lo (by positivity)
      linarith
    have hmul : (M.choose (r + 1) : ℝ) * ((r : ℝ) + 1) ≤
        ((1 + 2 * R / D) * (M.choose r : ℝ)) * ((r : ℝ) + 1) := by
      calc _ = (M.choose r : ℝ) * ((M : ℝ) - (r : ℝ)) := hch
        _ ≤ (M.choose r : ℝ) * ((1 + 2 * R / D) * ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmul hr1_pos
  · have hstep : (r : ℝ) + 1 ≤ (1 + 2 * R / D) * ((M : ℝ) - (r : ℝ)) := by
      have h1 : 2 * R ≤ (2 * R / D) * ((M : ℝ) - (r : ℝ)) := by
        calc 2 * R = (2 * R / D) * D := by field_simp [hD.ne']
          _ ≤ (2 * R / D) * ((M : ℝ) - (r : ℝ)) := mul_le_mul_of_nonneg_left hr_hi (by positivity)
      linarith
    have hmul : (M.choose r : ℝ) * ((M : ℝ) - (r : ℝ)) ≤
        ((1 + 2 * R / D) * (M.choose (r + 1) : ℝ)) * ((M : ℝ) - (r : ℝ)) := by
      calc _ = (M.choose (r + 1) : ℝ) * ((r : ℝ) + 1) := hch.symm
        _ ≤ (M.choose (r + 1) : ℝ) * ((1 + 2 * R / D) * ((M : ℝ) - (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmul hmr_pos

/-- **Symmetric Middle-Binomial Ratio with Floor `D` (`[BLP15-E2]`):**
For any `r₁, r₂ : Nat` with `|(r₁ : ℝ) - M / 2| ≤ R` and `|(r₂ : ℝ) - M / 2| ≤ R` where `0 ≤ R`
and `0 < D ≤ M / 2 - R`, we have `C(M, r₁) ≤ (1 + 2 R / D) ^ |r₁ - r₂| * C(M, r₂)` symmetrically
for both signs of `r₁ - M / 2` and `r₂ - M / 2`. -/
theorem choose_middle_ratio_floor_le {M r₁ r₂ : Nat} {R D : ℝ}
    (hR0 : 0 ≤ R) (hD0 : 0 < D) (hDM : D ≤ (M : ℝ) / 2 - R)
    (h1 : |(r₁ : ℝ) - (M : ℝ) / 2| ≤ R) (h2 : |(r₂ : ℝ) - (M : ℝ) / 2| ≤ R) :
    (M.choose r₁ : ℝ) ≤ (1 + 2 * R / D) ^ (max r₁ r₂ - min r₁ r₂) * (M.choose r₂ : ℝ) := by
  have hbase_nn : 0 ≤ 1 + 2 * R / D := by positivity
  have hchain : ∀ (a d : Nat), |(a : ℝ) - (M : ℝ) / 2| ≤ R → |((a + d : Nat) : ℝ) - (M : ℝ) / 2| ≤ R →
      (M.choose (a + d) : ℝ) ≤ (1 + 2 * R / D) ^ d * (M.choose a : ℝ) ∧
      (M.choose a : ℝ) ≤ (1 + 2 * R / D) ^ d * (M.choose (a + d) : ℝ) := by
    intro a d
    induction d with
    | zero => intro _ _; simp
    | succ d ih =>
        intro ha had
        have ha_b := abs_le.mp ha
        have had_b := abs_le.mp had
        have hmid : |((a + d : Nat) : ℝ) - (M : ℝ) / 2| ≤ R := by
          push_cast at had_b ⊢; rw [abs_le]; constructor <;> linarith
        have hstep := choose_middle_step_le (M := M) (r := a + d) hR0 hD0
          (by push_cast at hmid ⊢; linarith [(abs_le.mp hmid).1])
          (by push_cast at had_b ⊢; linarith)
          hmid (by push_cast at had ⊢; simpa [add_assoc] using had)
        obtain ⟨ih1, ih2⟩ := ih ha hmid
        rw [pow_succ']
        constructor
        · calc (M.choose (a + (d + 1)) : ℝ)
              = (M.choose ((a + d) + 1) : ℝ) := by ring_nf
            _ ≤ (1 + 2 * R / D) * (M.choose (a + d) : ℝ) := hstep.1
            _ ≤ (1 + 2 * R / D) * ((1 + 2 * R / D) ^ d * (M.choose a : ℝ)) :=
              mul_le_mul_of_nonneg_left ih1 hbase_nn
            _ = _ := by ring
        · calc (M.choose a : ℝ)
              ≤ (1 + 2 * R / D) ^ d * (M.choose (a + d) : ℝ) := ih2
            _ ≤ (1 + 2 * R / D) ^ d * ((1 + 2 * R / D) * (M.choose ((a + d) + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep.2 (pow_nonneg hbase_nn d)
            _ = _ := by rw [Nat.add_assoc]; ring
  rcases le_total r₁ r₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd : max r₁ (r₁ + d) - min r₁ (r₁ + d) = d := by omega
    rw [hd]; exact (hchain r₁ d h1 h2).2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd : max (r₂ + d) r₂ - min (r₂ + d) r₂ = d := by omega
    rw [hd]; exact (hchain r₂ d h2 h1).1

/-- Quarter-window specialization of `choose_middle_ratio_floor_le`: for `M ≥ 4` and `0 ≤ R ≤ M / 4`,
`C(M, r₁) ≤ (1 + 8 R / M) ^ |r₁ - r₂| * C(M, r₂)`. -/
theorem choose_middle_ratio_le {M r₁ r₂ : Nat} (hM : 4 ≤ M) {R : ℝ}
    (hR0 : 0 ≤ R) (hRM : R ≤ (M : ℝ) / 4)
    (h1 : |(r₁ : ℝ) - (M : ℝ) / 2| ≤ R) (h2 : |(r₂ : ℝ) - (M : ℝ) / 2| ≤ R) :
    (M.choose r₁ : ℝ) ≤ (1 + 8 * R / (M : ℝ)) ^ (max r₁ r₂ - min r₁ r₂) * (M.choose r₂ : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h := choose_middle_ratio_floor_le (D := (M : ℝ) / 4) hR0 (by positivity) (by linarith) h1 h2
  have heq : 2 * R / ((M : ℝ) / 4) = 8 * R / (M : ℝ) := by field_simp [hMpos.ne']; ring
  rwa [heq] at h

/-- Explicit BLP15 `§4` cutoff corollary (`[BLP15-E2]`): under `|Δ| + γ ≤ n / 40` and `B_s ≥ n / 4`,
two middle binomial coefficients `C(B_s, b₁)` and `C(B_s, b₂)` within `|b_i - B_s / 2| ≤ |Δ| + γ / 2`
and `|b₁ - b₂| ≤ γ` satisfy `C(B_s, b₁) ≤ (1 + 10 * (2 * |Δ| + γ) / n) ^ γ * C(B_s, b₂)`. -/
theorem choose_middle_ratio_blp15_cutoff {n B_s b₁ b₂ γ : Nat} {Δ : ℝ}
    (hn : 40 ≤ n) (hB : (n : ℝ) / 4 ≤ (B_s : ℝ))
    (hcut : |Δ| + (γ : ℝ) ≤ (n : ℝ) / 40)
    (hb1 : |(b₁ : ℝ) - (B_s : ℝ) / 2| ≤ |Δ| + (γ : ℝ) / 2)
    (hb2 : |(b₂ : ℝ) - (B_s : ℝ) / 2| ≤ |Δ| + (γ : ℝ) / 2)
    (hdist : max b₁ b₂ - min b₁ b₂ ≤ γ) :
    (B_s.choose b₁ : ℝ) ≤ (1 + 10 * (2 * |Δ| + (γ : ℝ)) / (n : ℝ)) ^ γ * (B_s.choose b₂ : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  set R : ℝ := |Δ| + (γ : ℝ) / 2
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hDM : (n : ℝ) / 10 ≤ (B_s : ℝ) / 2 - R := by dsimp only [R]; linarith
  have hmain := choose_middle_ratio_floor_le (D := (n : ℝ) / 10) hR0 (by positivity) hDM hb1 hb2
  have heq : 2 * R / ((n : ℝ) / 10) = 10 * (2 * |Δ| + (γ : ℝ)) / (n : ℝ) := by
    dsimp only [R]; field_simp [hnpos.ne']
  rw [heq] at hmain
  have h1le : 1 ≤ 1 + 10 * (2 * |Δ| + (γ : ℝ)) / (n : ℝ) := by
    linarith [show 0 ≤ 10 * (2 * |Δ| + (γ : ℝ)) / (n : ℝ) by positivity]
  exact le_trans hmain
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1le hdist) (Nat.cast_nonneg _))

/-- Elementary exponential upper bound: for `0 ≤ u ≤ 1 / 2`, `Real.exp u ≤ 1 + 2 * u`. -/
theorem exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ hpos hneg
  have h2 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  exact le_trans hinv h2

/-- Ratio-to-total-variation lemma: if a probability distribution `P` on `Fin k` satisfies
`P.p j₁ ≤ (1 + ε) * P.p j₂` for all `j₁, j₂ : Fin k` (with `0 ≤ ε`), then
`tvDist P.p (unifProbDist (Fin k)).p ≤ ε`. -/
theorem tvDist_unif_of_ratio_le {k : Nat} [NeZero k] (P : ProbDist (Fin k)) {ε : ℝ} (hε : 0 ≤ ε)
    (hrat : ∀ j₁ j₂ : Fin k, P.p j₁ ≤ (1 + ε) * P.p j₂) :
    tvDist P.p (unifProbDist (Fin k)).p ≤ ε := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hub : ∀ j : Fin k, P.p j ≤ (1 + ε) * (k : ℝ)⁻¹ := by
    intro j
    have hsum : ∑ _j₂ : Fin k, P.p j ≤ ∑ j₂ : Fin k, (1 + ε) * P.p j₂ :=
      Finset.sum_le_sum fun j₂ _ => hrat j j₂
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, P.sum_one, mul_one] at hsum
    have h := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hkpos.le)
    calc P.p j = (k : ℝ) * P.p j * (k : ℝ)⁻¹ := by field_simp [hkpos.ne']
      _ ≤ (1 + ε) * (k : ℝ)⁻¹ := h
  have hlb : ∀ j : Fin k, (k : ℝ)⁻¹ ≤ (1 + ε) * P.p j := by
    intro j
    have hsum : ∑ j₁ : Fin k, P.p j₁ ≤ ∑ _j₁ : Fin k, (1 + ε) * P.p j :=
      Finset.sum_le_sum fun j₁ _ => hrat j₁ j
    rw [P.sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hkpos.le)
    calc (k : ℝ)⁻¹ = (k : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (k : ℝ)⁻¹ * ((k : ℝ) * ((1 + ε) * P.p j)) := h
      _ = (1 + ε) * P.p j := by field_simp [hkpos.ne']
  unfold tvDist unifProbDist; dsimp only; rw [Fintype.card_fin]
  have hterm : ∀ j : Fin k, |P.p j - (k : ℝ)⁻¹| ≤ ε * (k : ℝ)⁻¹ + ε * P.p j := by
    intro j; rw [abs_le]; constructor
    · linarith [hlb j, mul_nonneg hε (inv_nonneg.mpr hkpos.le)]
    · linarith [hub j, mul_nonneg hε (P.nonneg j)]
  calc (1 / 2 : ℝ) * ∑ j : Fin k, |P.p j - (k : ℝ)⁻¹|
      ≤ (1 / 2 : ℝ) * ∑ j : Fin k, (ε * (k : ℝ)⁻¹ + ε * P.p j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by norm_num)
    _ = (1 / 2 : ℝ) * (ε * (∑ _j : Fin k, (k : ℝ)⁻¹) + ε * ∑ j : Fin k, P.p j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ε := by rw [sum_fin_inv_card k, P.sum_one]; ring

end HypergeometricAndBinomial

/-! ## Section 3: Discrete Schedule, Recursive Core–Shell Distribution, and Niceness -/

section CoreShellSchedule

/-- Branching factor `k(m, L) = max 2 (200 * m * L ^ 2)` for BLP15 `§4` round elimination. -/
def branchFactor (m L : Nat) : Nat :=
  max 2 (200 * m * L ^ 2)

/-- `branchFactor m L` is always at least `2` (hence nonzero). -/
instance instNeZeroBranchFactor (m L : Nat) : NeZero (branchFactor m L) :=
  ⟨by unfold branchFactor; omega⟩

/-- Exact integer recursion denominator `B(m, L) = 4096 * branchFactor m L * L ^ 2`. -/
def stepBound (m L : Nat) : Nat :=
  4096 * branchFactor m L * L ^ 2

/-- Next even subproblem size `n' = 2 * ⌊√n / B(m, L)⌋`. -/
def nextSize (m L n : Nat) : Nat :=
  2 * (Nat.sqrt n / stepBound m L)

/-- Core size `γ = k(m, L) * nextSize m L n`. -/
def coreSize (m L n : Nat) : Nat :=
  branchFactor m L * nextSize m L n

/-- Shell size `M = n - coreSize m L n`. -/
def shellSize (m L n : Nat) : Nat :=
  n - coreSize m L n

/-- Iterated subproblem size after `r` steps of `nextSize m L`. -/
def iterNextSize (m L : Nat) : Nat → Nat → Nat
  | 0, n => n
  | r + 1, n => iterNextSize m L r (nextSize m L n)

/-- `nextSize` is always even. -/
theorem nextSize_even (m L n : Nat) : 2 ∣ nextSize m L n :=
  ⟨Nat.sqrt n / stepBound m L, rfl⟩

/-- `coreSize` is always even. -/
theorem coreSize_even (m L n : Nat) : 2 ∣ coreSize m L n := by
  refine ⟨branchFactor m L * (Nat.sqrt n / stepBound m L), ?_⟩
  unfold coreSize nextSize; ring

/-- `shellSize` is even whenever `n` is even. -/
theorem shellSize_even (m L n : Nat) (hn : 2 ∣ n) : 2 ∣ shellSize m L n := by
  rcases hn with ⟨q, rfl⟩
  rcases coreSize_even m L (2 * q) with ⟨c, hc⟩
  refine ⟨q - c, ?_⟩
  unfold shellSize; omega

/-- When `stepBound m L ≤ Nat.sqrt n`, `nextSize m L n ≥ 2`. -/
theorem nextSize_ge_two {m L n : Nat} (hL : 4 ≤ L) (hact : stepBound m L ≤ Nat.sqrt n) :
    2 ≤ nextSize m L n := by
  have hBpos : 0 < stepBound m L := by
    unfold stepBound branchFactor
    have hk : 2 ≤ max 2 (200 * m * L ^ 2) := le_max_left _ _
    have hL2 : 16 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hq : 1 ≤ Nat.sqrt n / stepBound m L := Nat.div_pos hact hBpos
  unfold nextSize; omega

/-- Exact discrete upper bound on `coreSize`: `coreSize m L n * (2048 * L ^ 2) ≤ Nat.sqrt n`. -/
theorem coreSize_mul_le_sqrt (m L n : Nat) :
    coreSize m L n * (2048 * L ^ 2) ≤ Nat.sqrt n := by
  unfold coreSize nextSize
  have hmul : branchFactor m L * (2 * (Nat.sqrt n / stepBound m L)) * (2048 * L ^ 2) =
      stepBound m L * (Nat.sqrt n / stepBound m L) := by
    unfold stepBound; ring
  rw [hmul]
  exact Nat.mul_div_le (Nat.sqrt n) (stepBound m L)

/-- Under `4 ≤ L`, `coreSize m L n ≤ n / 1024` and `2 * coreSize m L n ≤ n`. -/
theorem coreSize_le_small_frac {m L n : Nat} (hL : 4 ≤ L) :
    1024 * coreSize m L n ≤ n ∧ 2 * coreSize m L n ≤ n := by
  have h1 := coreSize_mul_le_sqrt m L n
  have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have hL2 : 16 ≤ L ^ 2 := by nlinarith
  have h2 : 1024 * coreSize m L n ≤ coreSize m L n * (2048 * L ^ 2) := by
    calc 1024 * coreSize m L n = coreSize m L n * 1024 := Nat.mul_comm _ _
      _ ≤ coreSize m L n * (2048 * L ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
  omega

/-- Exact one-step discrete square recurrence: when `stepBound m L ≤ Nat.sqrt n` (`4 ≤ L`),
`n < (nextSize m L n * stepBound m L) ^ 2`. -/
theorem nextSize_sq_bound {m L n : Nat} (hL : 4 ≤ L) (hact : stepBound m L ≤ Nat.sqrt n) :
    n < (nextSize m L n * stepBound m L) ^ 2 := by
  have hBpos : 0 < stepBound m L := by
    unfold stepBound branchFactor
    have hk : 2 ≤ max 2 (200 * m * L ^ 2) := le_max_left _ _
    have hL2 : 16 ≤ L ^ 2 := by nlinarith
    nlinarith
  let q := Nat.sqrt n / stepBound m L
  have hq : 1 ≤ q := Nat.div_pos hact hBpos
  have hdiv : Nat.sqrt n < (q + 1) * stepBound m L := by
    have h : Nat.sqrt n < q * stepBound m L + stepBound m L := Nat.lt_div_mul_add hBpos
    have h1 : q * stepBound m L + stepBound m L = (q + 1) * stepBound m L := by ring
    omega
  have h2q : q + 1 ≤ 2 * q := by omega
  have hgt : Nat.sqrt n < nextSize m L n * stepBound m L := by
    unfold nextSize
    exact lt_of_lt_of_le hdiv (Nat.mul_le_mul_right _ h2q)
  have hlt_sq : n < (Nat.sqrt n + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt n; rw [sq]; exact h
  exact lt_of_lt_of_le hlt_sq (Nat.pow_le_pow_left hgt 2)

/-- Exact `Nat` exponential-tower bound for `iterNextSize`: if every step `i < r` satisfies
`stepBound m L ≤ Nat.sqrt (iterNextSize m L i n)`, then
`n ≤ (iterNextSize m L r n) ^ (2 ^ r) * (stepBound m L) ^ (2 * (2 ^ r - 1))`. -/
theorem iterNextSize_tower_bound {m L : Nat} (hL : 4 ≤ L) :
    ∀ (r n : Nat), (∀ i < r, stepBound m L ≤ Nat.sqrt (iterNextSize m L i n)) →
      n ≤ (iterNextSize m L r n) ^ (2 ^ r) * (stepBound m L) ^ (2 * (2 ^ r - 1))
  | 0, n, _ => by simp [iterNextSize]
  | r + 1, n, hact => by
      have h0 : stepBound m L ≤ Nat.sqrt n := hact 0 (Nat.zero_lt_succ r)
      have hstep : n ≤ (nextSize m L n * stepBound m L) ^ 2 := (nextSize_sq_bound hL h0).le
      have hsub : ∀ i < r, stepBound m L ≤ Nat.sqrt (iterNextSize m L i (nextSize m L n)) :=
        fun i hi => hact (i + 1) (Nat.succ_lt_succ hi)
      have ih := iterNextSize_tower_bound hL r (nextSize m L n) hsub
      have hpow_ge : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hexp : 2 * (2 ^ r - 1) * 2 + 2 = 2 * (2 ^ (r + 1) - 1) := by
        rw [Nat.pow_succ]; omega
      calc n ≤ (nextSize m L n) ^ 2 * (stepBound m L) ^ 2 := by
              rwa [Nat.mul_pow] at hstep
        _ ≤ ((iterNextSize m L r (nextSize m L n)) ^ (2 ^ r) *
              (stepBound m L) ^ (2 * (2 ^ r - 1))) ^ 2 * (stepBound m L) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ih 2)
        _ = (iterNextSize m L (r + 1) n) ^ (2 ^ (r + 1)) *
              (stepBound m L) ^ (2 * (2 ^ (r + 1) - 1)) := by
              dsimp only [iterNextSize]
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, mul_assoc, ← Nat.pow_add, hexp]
              rw [Nat.pow_succ]

/-- If `(stepBound m L) ^ (2 ^ (t + 1)) ≤ n` (`4 ≤ L`, `2 ∣ n`), then every recursion level `r < t`
is active (`stepBound m L ≤ Nat.sqrt (iterNextSize m L r n)`), and every `r ≤ t` satisfies
`2 ∣ iterNextSize m L r n` and `2 ≤ iterNextSize m L r n`. -/
theorem iterNextSize_active_of_ge {m L t n : Nat} (hL : 4 ≤ L) (hn : 2 ∣ n)
    (hge : (stepBound m L) ^ (2 ^ (t + 1)) ≤ n) :
    (∀ r < t, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n)) ∧
    (∀ r ≤ t, 2 ∣ iterNextSize m L r n ∧ 2 ≤ iterNextSize m L r n) := by
  have hB2 : 2 ≤ stepBound m L := by
    unfold stepBound branchFactor
    have hk : 2 ≤ max 2 (200 * m * L ^ 2) := le_max_left _ _
    have hL2 : 16 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hact : ∀ r < t, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
        intro hrt
        have hprev : ∀ i < r, stepBound m L ≤ Nat.sqrt (iterNextSize m L i n) :=
          fun i hi => ih i hi (lt_trans hi hrt)
        have htow := iterNextSize_tower_bound hL r n hprev
        by_contra hlt
        push Not at hlt
        have hsr_lt : iterNextSize m L r n < (stepBound m L) ^ 2 := by
          have h1 : iterNextSize m L r n < (Nat.sqrt (iterNextSize m L r n) + 1) ^ 2 := by
            have := Nat.lt_succ_sqrt (iterNextSize m L r n); rw [sq]; exact this
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hlt 2)
        have hpow_lt : (iterNextSize m L r n) ^ (2 ^ r) < ((stepBound m L) ^ 2) ^ (2 ^ r) :=
          Nat.pow_lt_pow_left hsr_lt (Nat.ne_of_gt (Nat.two_pow_pos r))
        have hBpow_pos : 0 < (stepBound m L) ^ (2 * (2 ^ r - 1)) := Nat.pow_pos (by omega)
        have hmul_lt : n < ((stepBound m L) ^ 2) ^ (2 ^ r) * (stepBound m L) ^ (2 * (2 ^ r - 1)) :=
          lt_of_le_of_lt htow (Nat.mul_lt_mul_of_pos_right hpow_lt hBpow_pos)
        rw [← Nat.pow_mul, ← Nat.pow_add] at hmul_lt
        have hexp_le : 2 * 2 ^ r + 2 * (2 ^ r - 1) ≤ 2 ^ (t + 1) := by
          have h1 : 2 ^ r * 2 ≤ 2 ^ t := by
            have : r + 1 ≤ t := hrt
            calc 2 ^ r * 2 = 2 ^ (r + 1) := (Nat.pow_succ 2 r).symm
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) this
          have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
          have h3 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          omega
        have hmono : (stepBound m L) ^ (2 * 2 ^ r + 2 * (2 ^ r - 1)) ≤ (stepBound m L) ^ (2 ^ (t + 1)) :=
          Nat.pow_le_pow_right (by omega) hexp_le
        omega
  refine ⟨hact, ?_⟩
  intro r hrt
  cases r with
  | zero =>
      refine ⟨hn, ?_⟩
      have h1 : 2 ≤ (stepBound m L) ^ (2 ^ (t + 1)) :=
        le_trans hB2 (Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos (t + 1))) _)
      exact le_trans h1 hge
  | succ r' =>
      have hprev : stepBound m L ≤ Nat.sqrt (iterNextSize m L r' n) := hact r' (by omega)
      have hstep_eq : ∀ s a, iterNextSize m L (s + 1) a = nextSize m L (iterNextSize m L s a) := by
        intro s
        induction s with
        | zero => intro a; rfl
        | succ s ih => intro a; exact ih (nextSize m L a)
      rw [hstep_eq r' n]
      exact ⟨nextSize_even m L _, nextSize_ge_two hL hprev⟩

/-- `branchFactor m L` strictly satisfies the `Lemma 1` message-length hypothesis
`m₁ < (1 / (4 L))² * k / (8 ln 2)` for every `m₁ ≤ m` and `4 ≤ L`. -/
theorem branchFactor_round_elim_cond {m m₁ L : Nat} (hL : 4 ≤ L) (hm₁ : m₁ ≤ m) :
    (m₁ : ℝ) < (1 / (4 * (L : ℝ))) ^ 2 * (branchFactor m L : ℝ) / (8 * Real.log 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hk_ge : (200 * m * L ^ 2 : ℝ) ≤ (branchFactor m L : ℝ) := by
    exact_mod_cast le_max_right 2 (200 * m * L ^ 2)
  have hk_pos : (0 : ℝ) < (branchFactor m L : ℝ) := by
    have : 2 ≤ branchFactor m L := le_max_left 2 _
    exact_mod_cast (by omega : 0 < branchFactor m L)
  have hm₁_le : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₁
  rw [lt_div_iff₀ (by positivity)]
  by_cases hm0 : m = 0
  · subst hm0
    have hm₁0 : m₁ = 0 := by omega
    subst hm₁0; simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hL2pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    calc (m₁ : ℝ) * (8 * Real.log 2)
        ≤ (m : ℝ) * (8 * Real.log 2) := mul_le_mul_of_nonneg_right hm₁_le (by positivity)
      _ < (m : ℝ) * 8 := mul_lt_mul_of_pos_left (by linarith) hmpos
      _ < (1 / (4 * (L : ℝ))) ^ 2 * (200 * (m : ℝ) * (L : ℝ) ^ 2) := by
          have heq : (1 / (4 * (L : ℝ))) ^ 2 * (200 * (m : ℝ) * (L : ℝ) ^ 2) = (25 / 2 : ℝ) * (m : ℝ) := by
            field_simp [hLpos.ne']; ring
          rw [heq]; linarith
      _ ≤ (1 / (4 * (L : ℝ))) ^ 2 * (branchFactor m L : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ge (by positivity)

/-- Target count of small shell elements for core subproblem `j`:
`K_j = n / 2 - (j * n' + n' / 2)`. -/
def shellTarget (n n' j : Nat) : Nat :=
  n / 2 - (j * n' + n' / 2)

/-- Deterministic recovery of the unique active core index `j : Fin k` from total small shell
weight `w = wt(x^s) + wt(y^s)`. -/
def shellIdxOf (n k n' : Nat) [NeZero k] (w : Nat) : Fin k :=
  ⟨min (k - 1) ((n / 2 - w) / n'), by have := NeZero.pos k; omega⟩

/-- Exact inversion: `shellIdxOf n k n' (shellTarget n n' j.val) = j` whenever `2 ∣ n`, `2 ∣ n'`,
`2 ≤ n'`, and `2 * (k * n') ≤ n`. -/
theorem shellIdxOf_shellTarget {n k n' : Nat} [NeZero k]
    (hn : 2 ∣ n) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n') (hγ : 2 * (k * n') ≤ n) (j : Fin k) :
    shellIdxOf n k n' (shellTarget n n' j.val) = j := by
  rcases hn with ⟨qn, rfl⟩; rcases hn' with ⟨qn', rfl⟩
  have hqn' : 1 ≤ qn' := by omega
  have hjlt : j.val < k := j.isLt
  have hle : j.val * (2 * qn') + qn' ≤ qn := by
    have h1 : (j.val + 1) * (2 * qn') ≤ k * (2 * qn') := Nat.mul_le_mul_right _ hjlt
    have h2 : j.val * (2 * qn') + 2 * qn' = (j.val + 1) * (2 * qn') := by ring
    omega
  have hsub : (2 * qn) / 2 - shellTarget (2 * qn) (2 * qn') j.val = j.val * (2 * qn') + qn' := by
    unfold shellTarget; omega
  apply Fin.ext; unfold shellIdxOf; dsimp only
  rw [hsub]
  have hdiv : (j.val * (2 * qn') + qn') / (2 * qn') = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * qn'),
      Nat.div_eq_of_lt (by omega : qn' < 2 * qn'), zero_add]
  rw [hdiv]; omega

/-- Injectivity of `shellTarget n n'` on `Fin k`. -/
theorem shellTarget_injective {n k n' : Nat} [NeZero k]
    (hn : 2 ∣ n) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n') (hγ : 2 * (k * n') ≤ n) :
    Function.Injective (fun j : Fin k => shellTarget n n' j.val) := by
  intro j₁ j₂ h
  dsimp only at h
  have h1 := shellIdxOf_shellTarget hn hn' hn'pos hγ j₁
  have h2 := shellIdxOf_shellTarget hn hn' hn'pos hγ j₂
  rw [← h1, ← h2, h]

/-- `shellTarget n n' j` lies within `γ / 2` of `M / 2` (where `γ = k * n'` and `M = n - γ`),
and satisfies `shellTarget n n' j ≤ M`. -/
theorem shellTarget_bounds {n k n' : Nat} (hn : 2 ∣ n) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n')
    (hγ : 2 * (k * n') ≤ n) (j : Fin k) :
    shellTarget n n' j.val ≤ n - k * n' ∧
    |(shellTarget n n' j.val : ℝ) - ((n - k * n' : Nat) : ℝ) / 2| ≤ ((k * n' : Nat) : ℝ) / 2 := by
  rcases hn with ⟨qn, rfl⟩; rcases hn' with ⟨qn', rfl⟩
  have hjlt : j.val + 1 ≤ k := j.isLt
  have hmul_le : (j.val + 1) * (2 * qn') ≤ k * (2 * qn') := Nat.mul_le_mul_right _ hjlt
  have hmul_exp : j.val * (2 * qn') + 2 * qn' = (j.val + 1) * (2 * qn') := by ring
  have hst : shellTarget (2 * qn) (2 * qn') j.val = qn - (j.val * (2 * qn') + qn') := by
    unfold shellTarget; omega
  refine ⟨by omega, ?_⟩
  rw [hst]
  have hsub1 : j.val * (2 * qn') + qn' ≤ qn := by omega
  have hsub2 : k * (2 * qn') ≤ 2 * qn := by omega
  rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2]
  push_cast
  have hmul_R : ((j.val : ℝ) + 1) * (2 * (qn' : ℝ)) ≤ (k : ℝ) * (2 * (qn' : ℝ)) := by
    exact_mod_cast hmul_le
  have hqn'_R : (1 : ℝ) ≤ (qn' : ℝ) := by exact_mod_cast (by omega : 1 ≤ qn')
  rw [abs_le]; constructor <;> nlinarith

/-- Sum of `1` over `(u, v) : (Fin A_s → Bool) × (Fin B_s → Bool)` with `wt u + wt v = K`
equals `(A_s + B_s).choose K`. -/
theorem card_split_hammingWeight (A_s B_s K : Nat) :
    (Finset.univ.filter fun uv : (Fin A_s → Bool) × (Fin B_s → Bool) =>
      hammingWeight uv.1 + hammingWeight uv.2 = K).card = (A_s + B_s).choose K := by
  classical
  let e : ((Fin A_s → Bool) × (Fin B_s → Bool)) ≃ (Fin (A_s + B_s) → Bool) :=
    { toFun := fun uv i => if h : i.val < A_s then uv.1 ⟨i.val, h⟩
        else uv.2 ⟨i.val - A_s, by have := i.isLt; omega⟩
      invFun := fun w => (fun a => w ⟨a.val, by have := a.isLt; omega⟩,
        fun b => w ⟨A_s + b.val, by have := b.isLt; omega⟩)
      left_inv := fun ⟨u, v⟩ => Prod.ext
        (funext fun a => by simp [a.isLt])
        (funext fun b => by
          have hnot : ¬(A_s + b.val < A_s) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega)
      right_inv := fun w => by
        funext i; by_cases h : i.val < A_s
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  have hwt : ∀ uv : (Fin A_s → Bool) × (Fin B_s → Bool),
      hammingWeight (e uv) = hammingWeight uv.1 + hammingWeight uv.2 := by
    intro ⟨u, v⟩
    unfold hammingWeight
    simp only [Finset.card_filter]
    have hadd := Fin.sum_univ_add (fun i : Fin (A_s + B_s) => if e (u, v) i = true then (1 : Nat) else 0)
    rw [hadd]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [e, Fin.castAdd, a.isLt]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hnot : ¬(A_s + b.val < A_s) := by omega
      simp [e, Fin.natAdd, hnot]
  rw [← card_hammingWeight_eq_choose (A_s + B_s) K]
  refine Finset.card_bij (fun uv _ => e uv) ?_ ?_ ?_
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    rw [hwt uv, huv]
  · intro _ _ _ _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h1 := hwt (e.symm w)
    rw [e.apply_symm_apply] at h1
    omega

/-- Generic one-level core–shell game function over an arbitrary base problem `f : X → Y → Bool`:
Alice holds `(u, xs)` and Bob holds `(v, ys)`; the shell weight `wt u + wt v` selects the active
coordinate `j = shellIdxOf n k n' (wt u + wt v)`, and they compute `f (xs j) (ys j)`. -/
def coreShellGameFn {X Y : Type} (n k n' A_s B_s : Nat) [NeZero k] (f : X → Y → Bool) :
    ((Fin A_s → Bool) × (Fin k → X)) → ((Fin B_s → Bool) × (Fin k → Y)) → Bool :=
  fun ax by_ =>
    let j := shellIdxOf n k n' (hammingWeight ax.1 + hammingWeight by_.1)
    f (ax.2 j) (by_.2 j)

/-- Generic one-level core–shell input distribution with arbitrary shell split `A_s + B_s = n - k * n'`
(explicitly repairing BLP15's `|y^s| = n - |x^s|` typo to `B_s = n - γ - A_s`): draws `k` independent
core pairs `(xs_t, ys_t) ∼ D`, independently picks `j ∼ unif(Fin k)`, and picks `(u, v)` uniformly
among all shell bitvectors of total Hamming weight `shellTarget n n' j`. -/
noncomputable def coreShellGameDist {X Y : Type} [Fintype X] [Fintype Y]
    (n k n' A_s B_s : Nat) [NeZero k]
    (hn : 2 ∣ n) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n') (hγ : 2 * (k * n') ≤ n)
    (hM : A_s + B_s = n - k * n') (D : ProbDist (X × Y)) :
    ProbDist (((Fin A_s → Bool) × (Fin k → X)) × ((Fin B_s → Bool) × (Fin k → Y))) where
  p q := (∏ t : Fin k, D.p (q.1.2 t, q.2.2 t)) *
    ∑ j : Fin k, (k : ℝ)⁻¹ *
      (if hammingWeight q.1.1 + hammingWeight q.2.1 = shellTarget n n' j.val then
        ((A_s + B_s).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0)
  nonneg q := by
    refine mul_nonneg (Finset.prod_nonneg fun t _ => D.nonneg _) ?_
    refine Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) ?_
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  sum_one := by
    let e : (((Fin A_s → Bool) × (Fin k → X)) × ((Fin B_s → Bool) × (Fin k → Y))) ≃
        (((Fin A_s → Bool) × (Fin B_s → Bool)) × (Fin k → X × Y)) :=
      { toFun := fun q => ((q.1.1, q.2.1), fun t => (q.1.2 t, q.2.2 t))
        invFun := fun r => ((r.1.1, fun t => (r.2 t).1), (r.1.2, fun t => (r.2 t).2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have heq := Fintype.sum_equiv e
      (fun q => (∏ t : Fin k, D.p (q.1.2 t, q.2.2 t)) *
        ∑ j : Fin k, (k : ℝ)⁻¹ *
          (if hammingWeight q.1.1 + hammingWeight q.2.1 = shellTarget n n' j.val then
            ((A_s + B_s).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0))
      (fun r => (∏ t : Fin k, D.p (r.2 t)) *
        ∑ j : Fin k, (k : ℝ)⁻¹ *
          (if hammingWeight r.1.1 + hammingWeight r.1.2 = shellTarget n n' j.val then
            ((A_s + B_s).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0))
      (fun _ => rfl)
    rw [heq, Fintype.sum_prod_type]
    have hcore_sum : ∑ xy : Fin k → X × Y, ∏ t : Fin k, D.p (xy t) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (p : X × Y) => D.p p)]
      simp [D.sum_one]
    have hpull : ∀ uv : (Fin A_s → Bool) × (Fin B_s → Bool),
        ∑ xy : Fin k → X × Y, (∏ t : Fin k, D.p (xy t)) *
          (∑ j : Fin k, (k : ℝ)⁻¹ *
            (if hammingWeight uv.1 + hammingWeight uv.2 = shellTarget n n' j.val then
              ((A_s + B_s).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0)) =
        ∑ j : Fin k, (k : ℝ)⁻¹ *
          (if hammingWeight uv.1 + hammingWeight uv.2 = shellTarget n n' j.val then
            ((A_s + B_s).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0) := fun uv => by
      rw [← Finset.sum_mul, hcore_sum, one_mul]
    simp_rw [hpull]
    rw [Finset.sum_comm]
    have hper_j : ∀ j : Fin k,
        ∑ uv : (Fin A_s → Bool) × (Fin B_s → Bool), (k : ℝ)⁻¹ *
          (if hammingWeight uv.1 + hammingWeight uv.2 = shellTarget n n' j.val then
            ((A_s + B_s).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0) = (k : ℝ)⁻¹ := by
      intro j
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_split_hammingWeight]
      have hle : shellTarget n n' j.val ≤ A_s + B_s := by
        rw [hM]; exact (shellTarget_bounds hn hn' hn'pos hγ j).1
      have hpos : (0 : ℝ) < ((A_s + B_s).choose (shellTarget n n' j.val) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hle)
      rw [mul_inv_cancel₀ hpos.ne', mul_one]
    simp_rw [hper_j]
    exact sum_fin_inv_card k

/-- **Random Balanced-Partition Niceness Concentration (`BLP15 §4`, p. 6):**
Given `s ≤ n` shells `S : Fin s → Finset (Fin n)` each of size `M_r = (S r).card ≥ 256 * L ^ 2`
(with `4 ≤ L`, `2 ∣ n`, `2 ≤ n`, `n ≤ 2 ^ L`), under a uniform balanced partition
`v ∼ unifWeightDist n (n / 2)` of the `n` pairs between Alice and Bob, the probability that any
shell violates `M_r / 3 ≤ |v ∩ S_r| ≤ 2 * M_r / 3` is at most `1 / (8 * L)`. -/
theorem prob_random_partition_nice_ge {n L s : Nat} (hL : 4 ≤ L) (hn : 2 ∣ n) (hnpos : 2 ≤ n)
    (hnL : n ≤ 2 ^ L) (hs : s ≤ n) (S : Fin s → Finset (Fin n))
    (hScard : ∀ r : Fin s, 256 * L ^ 2 ≤ (S r).card) :
    probEvent (unifWeightDist n (n / 2) (Nat.div_le_self n 2))
      (fun v => ∃ r : Fin s,
        let a := ((S r).filter fun i => v.1 i = true).card
        ¬((S r).card / 3 ≤ a ∧ a ≤ 2 * (S r).card / 3)) ≤
      1 / (8 * (L : ℝ)) := by
  classical
  have hsingle : ∀ r : Fin s,
      probEvent (unifWeightDist n (n / 2) (Nat.div_le_self n 2))
        (fun v =>
          let a := ((S r).filter fun i => v.1 i = true).card
          ¬((S r).card / 3 ≤ a ∧ a ≤ 2 * (S r).card / 3)) ≤
      2 * ((n : ℝ) + 1) * Real.exp (-((S r).card : ℝ) / 72) := by
    intro r
    set M_r := (S r).card
    have hMr_ge : 256 * L ^ 2 ≤ M_r := hScard r
    have hMr_pos : 1 ≤ M_r := by
      have : 16 ≤ L ^ 2 := by nlinarith
      omega
    have hMr_le : M_r ≤ n := by
      calc M_r ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hcard_compl : (S r)ᶜ.card = n - M_r := by rw [Finset.card_compl, Fintype.card_fin]
    let eS : Fin M_r ≃ {i : Fin n // i ∈ S r} := (Fintype.equivFinOfCardEq (by simp [M_r])).symm
    let eC : Fin (n - M_r) ≃ {i : Fin n // i ∈ (S r)ᶜ} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_compl)).symm
    let σ : Fin n ≃ Fin n :=
      { toFun := fun i =>
          if h : i.val < M_r then (eS ⟨i.val, h⟩).1
          else (eC ⟨i.val - M_r, by have := i.isLt; omega⟩).1
        invFun := fun j =>
          if h : j ∈ S r then ⟨(eS.symm ⟨j, h⟩).val, by have := (eS.symm ⟨j, h⟩).isLt; omega⟩
          else ⟨M_r + (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).val, by
            have := (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).isLt; omega⟩
        left_inv := fun i => by
          by_cases h : i.val < M_r
          · have hm : (eS ⟨i.val, h⟩).1 ∈ S r := (eS ⟨i.val, h⟩).2
            simp only [h, ↓reduceDIte, hm]
            have h1 : eS.symm ⟨(eS ⟨i.val, h⟩).1, hm⟩ = ⟨i.val, h⟩ := by
              rw [Subtype.eta]; exact eS.symm_apply_apply _
            apply Fin.ext; dsimp only; rw [h1]
          · have hnot : (eC ⟨i.val - M_r, by have := i.isLt; omega⟩).1 ∉ S r :=
              Finset.mem_compl.mp (eC ⟨i.val - M_r, by have := i.isLt; omega⟩).2
            simp only [h, ↓reduceDIte, hnot]
            have h1 : eC.symm ⟨(eC ⟨i.val - M_r, by have := i.isLt; omega⟩).1,
                Finset.mem_compl.mpr hnot⟩ = ⟨i.val - M_r, by have := i.isLt; omega⟩ := by
              rw [Subtype.eta]; exact eC.symm_apply_apply _
            apply Fin.ext; dsimp only; rw [h1]; dsimp only; omega
        right_inv := fun j => by
          by_cases h : j ∈ S r
          · have hlt : (eS.symm ⟨j, h⟩).val < M_r := (eS.symm ⟨j, h⟩).isLt
            simp only [h, ↓reduceDIte, hlt, Fin.eta, Equiv.apply_symm_apply]
          · have hnot : ¬(M_r + (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).val < M_r) := by omega
            simp only [h, ↓reduceDIte, hnot]
            have hfin : (⟨M_r + (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).val - M_r, by
                have := (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).isLt; omega⟩ : Fin (n - M_r)) =
                eC.symm ⟨j, Finset.mem_compl.mpr h⟩ := by apply Fin.ext; dsimp only; omega
            rw [hfin, Equiv.apply_symm_apply] }
    have hwt_perm : ∀ (τ : Fin n ≃ Fin n) (w : Fin n → Bool), hammingWeight (fun i => w (τ i)) = hammingWeight w := by
      intro τ w; unfold hammingWeight
      refine Finset.card_bij (fun i _ => τ i) (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => τ.injective h) (fun j hj => ⟨τ.symm j, by simpa [τ.apply_symm_apply] using hj,
          τ.apply_symm_apply j⟩)
    let eW : WeightVec n (n / 2) ≃ WeightVec n (n / 2) :=
      { toFun := fun v => ⟨fun i => v.1 (σ i), (hwt_perm σ v.1).trans v.2⟩
        invFun := fun v => ⟨fun j => v.1 (σ.symm j), (hwt_perm σ.symm v.1).trans v.2⟩
        left_inv := fun _ => Subtype.ext (funext fun _ => by simp)
        right_inv := fun _ => Subtype.ext (funext fun _ => by simp) }
    have hcard_eq : ∀ v : WeightVec n (n / 2),
        ((S r).filter fun j => v.1 j = true).card =
        hammingWeight (fun i : Fin M_r => (eW v).1 ⟨i.val, by have := i.isLt; omega⟩) := by
      intro v; unfold hammingWeight
      refine (Finset.card_bij (fun i _ => (eS i).1) ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨(eS i).2, ?_⟩
        simpa [eW, σ, i.isLt] using hi
      · intro i₁ _ i₂ _ h; exact eS.injective (Subtype.ext h)
      · intro j hj
        obtain ⟨hjS, hjv⟩ := Finset.mem_filter.mp hj
        refine ⟨eS.symm ⟨j, hjS⟩, ?_, congrArg Subtype.val (eS.apply_symm_apply ⟨j, hjS⟩)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : (eS.symm ⟨j, hjS⟩).val < M_r := (eS.symm ⟨j, hjS⟩).isLt
        simpa [eW, σ, hlt, Fin.eta] using hjv
    have htail := hypergeom_prefix_tail_le (M := n) (A_s := M_r) (K := n / 2)
      hMr_pos hMr_le (Nat.div_le_self n 2) (η := (M_r : ℝ) / 6) (by positivity)
    have hhalf : ((n / 2 : Nat) : ℝ) / (n : ℝ) = 1 / 2 := by
      rcases hn with ⟨q, rfl⟩
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hdiv : (2 * q) / 2 = q := by omega
      rw [hdiv]; push_cast; field_simp [hqpos.ne']
    have hexp_eq : -((M_r : ℝ) / 6) ^ 2 / (2 * (M_r : ℝ)) = -(M_r : ℝ) / 72 := by
      have hMpos : (0 : ℝ) < (M_r : ℝ) := by positivity
      field_simp [hMpos.ne']; ring
    rw [hhalf, hexp_eq] at htail
    have hreidx : probEvent (unifWeightDist n (n / 2) (Nat.div_le_self n 2))
          (fun v =>
            let a := ((S r).filter fun i => v.1 i = true).card
            ¬(M_r / 3 ≤ a ∧ a ≤ 2 * M_r / 3)) ≤
        probEvent (unifWeightDist n (n / 2) (Nat.div_le_self n 2))
          (fun v => (M_r : ℝ) / 6 ≤
            |(hammingWeight (fun i : Fin M_r => v.1 ⟨i.val, by have := i.isLt; omega⟩) : ℝ) -
              (1 / 2 : ℝ) * (M_r : ℝ)|) := by
      unfold probEvent
      rw [Fintype.sum_equiv eW
        (fun v => if ¬(M_r / 3 ≤ ((S r).filter fun i => v.1 i = true).card ∧
            ((S r).filter fun i => v.1 i = true).card ≤ 2 * M_r / 3)
          then (unifWeightDist n (n / 2) (Nat.div_le_self n 2)).p v else 0)
        (fun w => if ¬(M_r / 3 ≤ hammingWeight (fun i : Fin M_r => w.1 ⟨i.val, by have := i.isLt; omega⟩) ∧
            hammingWeight (fun i : Fin M_r => w.1 ⟨i.val, by have := i.isLt; omega⟩) ≤ 2 * M_r / 3)
          then (unifWeightDist n (n / 2) (Nat.div_le_self n 2)).p w else 0)
        (fun v => by simp only [hcard_eq v]; rfl)]
      refine Finset.sum_le_sum fun w _ => ?_
      let a := hammingWeight (fun i : Fin M_r => w.1 ⟨i.val, by have := i.isLt; omega⟩)
      by_cases hbad : ¬(M_r / 3 ≤ a ∧ a ≤ 2 * M_r / 3)
      · have hdev : (M_r : ℝ) / 6 ≤ |(a : ℝ) - 1 / 2 * (M_r : ℝ)| := by
          have h1 : 3 * a < M_r ∨ 2 * M_r < 3 * a := by omega
          rcases h1 with hlo | hhi
          · have hloR : 3 * (a : ℝ) < (M_r : ℝ) := by exact_mod_cast hlo
            rw [le_abs]; right; linarith
          · have hhiR : 2 * (M_r : ℝ) < 3 * (a : ℝ) := by exact_mod_cast hhi
            rw [le_abs]; left; linarith
        change (if ¬(M_r / 3 ≤ a ∧ a ≤ 2 * M_r / 3) then _ else 0) ≤
          (if (M_r : ℝ) / 6 ≤ |(a : ℝ) - 1 / 2 * (M_r : ℝ)| then _ else 0)
        simp only [hbad, hdev, ↓reduceIte]; exact le_rfl
      · have hnot : ¬¬(M_r / 3 ≤ a ∧ a ≤ 2 * M_r / 3) := hbad
        change (if ¬(M_r / 3 ≤ a ∧ a ≤ 2 * M_r / 3) then _ else 0) ≤ _
        rw [show (if ¬(M_r / 3 ≤ a ∧ a ≤ 2 * M_r / 3) then
            (unifWeightDist n (n / 2) (Nat.div_le_self n 2)).p w else 0) = 0 from
            ite_eq_right_iff.mpr fun hc => absurd hc hnot]
        by_cases h2 : (M_r : ℝ) / 6 ≤ |(a : ℝ) - 1 / 2 * (M_r : ℝ)|
        · rw [ite_eq_left_iff.mpr fun hc => absurd h2 hc]
          exact (unifWeightDist n (n / 2) (Nat.div_le_self n 2)).nonneg w
        · rw [ite_eq_right_iff.mpr fun hc => absurd hc h2]
    exact le_trans hreidx htail
  have hunion : probEvent (unifWeightDist n (n / 2) (Nat.div_le_self n 2))
        (fun v => ∃ r : Fin s,
          let a := ((S r).filter fun i => v.1 i = true).card
          ¬((S r).card / 3 ≤ a ∧ a ≤ 2 * (S r).card / 3)) ≤
      ∑ r : Fin s, probEvent (unifWeightDist n (n / 2) (Nat.div_le_self n 2))
        (fun v =>
          let a := ((S r).filter fun i => v.1 i = true).card
          ¬((S r).card / 3 ≤ a ∧ a ≤ 2 * (S r).card / 3)) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    let term (r : Fin s) : ℝ :=
      if ¬((S r).card / 3 ≤ ((S r).filter fun i => v.1 i = true).card ∧
          ((S r).filter fun i => v.1 i = true).card ≤ 2 * (S r).card / 3)
      then (unifWeightDist n (n / 2) (Nat.div_le_self n 2)).p v else 0
    have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin s)), 0 ≤ term r := fun r _ => by
      dsimp only [term]; split_ifs
      · exact le_refl (0 : ℝ)
      · exact (unifWeightDist n (n / 2) (Nat.div_le_self n 2)).nonneg v
    by_cases h : ∃ r : Fin s, ¬((S r).card / 3 ≤ ((S r).filter fun i => v.1 i = true).card ∧
        ((S r).filter fun i => v.1 i = true).card ≤ 2 * (S r).card / 3)
    · obtain ⟨r₀, hr₀⟩ := h
      have hl : (if ∃ r : Fin s, ¬((S r).card / 3 ≤ ((S r).filter fun i => v.1 i = true).card ∧
          ((S r).filter fun i => v.1 i = true).card ≤ 2 * (S r).card / 3)
          then (unifWeightDist n (n / 2) (Nat.div_le_self n 2)).p v else 0) = term r₀ := by
        dsimp only [term]; rw [ite_eq_left_iff.mpr fun hc => absurd ⟨r₀, hr₀⟩ hc,
          ite_eq_left_iff.mpr fun hc => absurd hr₀ hc]
      change (if ∃ r : Fin s, _ then _ else 0) ≤ ∑ r : Fin s, term r
      rw [hl]; exact Finset.single_le_sum hterm_nn (Finset.mem_univ r₀)
    · change (if ∃ r : Fin s, _ then _ else 0) ≤ ∑ r : Fin s, term r
      rw [ite_eq_right_iff.mpr fun hc => absurd hc h]; exact Finset.sum_nonneg hterm_nn
  have hexp_term : ∀ r : Fin s, 2 * ((n : ℝ) + 1) * Real.exp (-((S r).card : ℝ) / 72) ≤
      2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (4 * L))⁻¹ := by
    intro r
    have hge_4L : (4 * L : ℝ) ≤ ((S r).card : ℝ) / 72 := by
      have h1 : 256 * L ^ 2 ≤ (S r).card := hScard r
      have h2 : 72 * (4 * L) ≤ 256 * L ^ 2 := by nlinarith
      have h3 : (72 * (4 * L) : ℝ) ≤ ((S r).card : ℝ) := by exact_mod_cast le_trans h2 h1
      linarith
    have h2e : (2 : ℝ) ^ (4 * L) ≤ Real.exp (4 * (L : ℝ)) := by
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (4 * L) ≤ (Real.exp 1) ^ (4 * L) := pow_le_pow_left₀ (by norm_num) h2le _
        _ = Real.exp ((4 * L : Nat) * (1 : ℝ)) := (Real.exp_nat_mul 1 (4 * L)).symm
        _ = Real.exp (4 * (L : ℝ)) := by push_cast; ring_nf
    have hinv : Real.exp (-((S r).card : ℝ) / 72) ≤ ((2 : ℝ) ^ (4 * L))⁻¹ := by
      calc Real.exp (-((S r).card : ℝ) / 72) ≤ Real.exp (-(4 * (L : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (4 * (L : ℝ)))⁻¹ := Real.exp_neg _
        _ ≤ ((2 : ℝ) ^ (4 * L))⁻¹ := inv_anti₀ (by positivity) h2e
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hfinal : (s : ℝ) * (2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (4 * L))⁻¹) ≤ 1 / (8 * (L : ℝ)) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have h2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnL
    have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ L := le_trans (by exact_mod_cast hs) h2L
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ L := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.one_le_two_pow
      linarith
    have h32L : 32 * (L : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ L := by
      have h2L_ge : 16 ≤ 2 ^ L := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hL)
      have h2L_lin : 2 * L ≤ 2 ^ L := by
        have h1 : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by conv_lhs => rw [show L = (L - 1) + 1 by omega]; rw [Nat.pow_succ']
        omega
      exact_mod_cast (show 32 * L ≤ 2 ^ L * 2 ^ L from by
        calc 32 * L = 16 * (2 * L) := by ring
          _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul h2L_ge h2L_lin)
    have hpow4 : (2 : ℝ) ^ (4 * L) = ((2 : ℝ) ^ L * (2 : ℝ) ^ L) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) := by
      rw [show 4 * L = (L + L) + (L + L) by omega, pow_add, pow_add]
    have hnum : (s : ℝ) * (2 * ((n : ℝ) + 1)) * (8 * (L : ℝ)) ≤
        ((2 : ℝ) ^ L * (2 : ℝ) ^ L) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) := by
      have h1 : (s : ℝ) * (2 * ((n : ℝ) + 1)) ≤ 4 * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) := by
        calc (s : ℝ) * (2 * ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ L * (2 * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hs_le (by positivity)
          _ ≤ (2 : ℝ) ^ L * (2 * (2 * (2 : ℝ) ^ L)) := by nlinarith
          _ = 4 * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) := by ring
      calc (s : ℝ) * (2 * ((n : ℝ) + 1)) * (8 * (L : ℝ))
          ≤ (4 * ((2 : ℝ) ^ L * (2 : ℝ) ^ L)) * (8 * (L : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((2 : ℝ) ^ L * (2 : ℝ) ^ L) * (32 * (L : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ L) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) := mul_le_mul_of_nonneg_left h32L (by positivity)
    rw [hpow4]
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ L * (2 : ℝ) ^ L) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) := by positivity
    calc (s : ℝ) * (2 * ((n : ℝ) + 1) * (((2 : ℝ) ^ L * (2 : ℝ) ^ L) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L))⁻¹)
        = ((s : ℝ) * (2 * ((n : ℝ) + 1))) / (((2 : ℝ) ^ L * (2 : ℝ) ^ L) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L)) := by ring
      _ ≤ 1 / (8 * (L : ℝ)) := by rw [div_le_div_iff₀ hden_pos (by positivity)]; linarith
  calc _ ≤ ∑ r : Fin s, probEvent (unifWeightDist n (n / 2) (Nat.div_le_self n 2)) _ := hunion
    _ ≤ ∑ r : Fin s, 2 * ((n : ℝ) + 1) * Real.exp (-((S r).card : ℝ) / 72) := Finset.sum_le_sum fun r _ => hsingle r
    _ ≤ ∑ _r : Fin s, 2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (4 * L))⁻¹ := Finset.sum_le_sum fun r _ => hexp_term r
    _ = (s : ℝ) * (2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (4 * L))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 1 / (8 * (L : ℝ)) := hfinal

end CoreShellSchedule

/-! ## Section 4: Inductive Round Elimination (`Lemma 3`) & `Theorem 2` Lower Bound -/

section Lemma3AndTheorem2

/-- Pull back a `RoundCommProtocol X' Y' Z s ms` along deterministic input maps `gA : X → X'` and
`gB : Y → Y'`, preserving speaker order and every message length. -/
def comapRoundComm {X Y X' Y' Z : Type} (gA : X → X') (gB : Y → Y') :
    {s : Speaker} → {ms : List Nat} → RoundCommProtocol X' Y' Z s ms → RoundCommProtocol X Y Z s ms
  | _, _, .leaf s out => .leaf s out
  | _, _, .aliceSend m ms msg cont => .aliceSend m ms (fun x => msg (gA x)) (fun b => comapRoundComm gA gB (cont b))
  | _, _, .bobSend m ms msg cont => .bobSend m ms (fun y => msg (gB y)) (fun b => comapRoundComm gA gB (cont b))

/-- `comapRoundComm` preserves evaluation identically on all inputs. -/
theorem comapRoundComm_eval {X Y X' Y' Z : Type} (gA : X → X') (gB : Y → Y')
    {s : Speaker} {ms : List Nat} (π : RoundCommProtocol X' Y' Z s ms) (x : X) (y : Y) :
    (comapRoundComm gA gB π).eval x y = π.eval (gA x) (gB y) := by
  induction π with
  | leaf _ _ => rfl
  | aliceSend _ _ msg cont ih => exact ih (msg (gA x))
  | bobSend _ _ msg cont ih => exact ih (msg (gB y))

/-- Trivial zero-information `RoundCommProtocol` outputting `false` for any speaker and budget list. -/
def trivialRoundComm {X Y : Type} : (s : Speaker) → (ms : List Nat) → RoundCommProtocol X Y Bool s ms
  | s, [] => .leaf s false
  | .alice, m :: ms => .aliceSend m ms (fun _ => ⟨0, Nat.two_pow_pos m⟩) (fun _ => trivialRoundComm .bob ms)
  | .bob, m :: ms => .bobSend m ms (fun _ => ⟨0, Nat.two_pow_pos m⟩) (fun _ => trivialRoundComm .alice ms)

/-- Any `RoundCommProtocol` has distributional error at most `1`. -/
theorem roundComm_distErr_le_one {X Y : Type} [Fintype X] [Fintype Y]
    {s : Speaker} {ms : List Nat} (π : RoundCommProtocol X Y Bool s ms)
    (f : X → Y → Bool) (D : ProbDist (X × Y)) : π.distErr f D ≤ 1 := by
  unfold RoundCommProtocol.distErr expect
  calc ∑ p : X × Y, D.p p * (if π.eval p.1 p.2 = f p.1 p.2 then 0 else 1)
      ≤ ∑ p : X × Y, D.p p * 1 := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (D.nonneg p)
    _ = 1 := by simp [D.sum_one]

/-- Any `RoundCommProtocol` has nonnegative distributional error. -/
theorem roundComm_distErr_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    {s : Speaker} {ms : List Nat} (π : RoundCommProtocol X Y Bool s ms)
    (f : X → Y → Bool) (D : ProbDist (X × Y)) : 0 ≤ π.distErr f D := by
  unfold RoundCommProtocol.distErr expect
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (D.nonneg p) (by dsimp only; split_ifs <;> norm_num)

/-- Nice-prefix event `GoodU` for Stage 1 of BLP15 `Lemma 3`:
`|wt u - A_s / 2| ≤ √(8 L A_s) + γ`. -/
def isGoodPrefix (A_s L γ : Nat) (u : Fin A_s → Bool) : Prop :=
  |(hammingWeight u : ℝ) - (A_s : ℝ) / 2| ≤ Real.sqrt (8 * (L : ℝ) * (A_s : ℝ)) + (γ : ℝ)

open scoped Classical in
/-- Stage-1 shell concentration for `Lemma 3`: under a uniform weight-`K_j` shell split into
`A_s + B_s = M = n - γ`, the bad-prefix probability `Pr[¬isGoodPrefix A_s L γ u]` is at most
`1 / (8 * L)` whenever `4 ≤ L`, `n ≤ 2 ^ L`, `2 ∣ n`, `2 ∣ n'`, `2 ≤ n'`, `2 * γ ≤ n`, and
`1 ≤ A_s`. -/
theorem coreShell_bad_prefix_le_per_j {n k n' A_s B_s L : Nat} [NeZero k]
    (hL : 4 ≤ L) (hn : 2 ∣ n) (hnL : n ≤ 2 ^ L) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n')
    (hγ : 2 * (k * n') ≤ n) (hM : A_s + B_s = n - k * n') (hA : 1 ≤ A_s) (j : Fin k) :
    let K := shellTarget n n' j.val
    let hKM : K ≤ A_s + B_s := by rw [hM]; exact (shellTarget_bounds hn hn' hn'pos hγ j).1
    probEvent (unifWeightDist (A_s + B_s) K hKM)
      (fun v => ¬isGoodPrefix A_s L (k * n') (fun i : Fin A_s => v.1 ⟨i.val, by have := i.isLt; omega⟩)) ≤
      1 / (8 * (L : ℝ)) := by
  classical
  dsimp only
  set K := shellTarget n n' j.val
  have hKM : K ≤ A_s + B_s := by rw [hM]; exact (shellTarget_bounds hn hn' hn'pos hγ j).1
  have hA_le : A_s ≤ A_s + B_s := Nat.le_add_right A_s B_s
  have hMpos : (0 : ℝ) < ((A_s + B_s : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < A_s + B_s)
  have hApos : (0 : ℝ) < (A_s : ℝ) := by positivity
  set η : ℝ := Real.sqrt (8 * (L : ℝ) * (A_s : ℝ))
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have htail := hypergeom_prefix_tail_le (M := A_s + B_s) (A_s := A_s) (K := K) hA hA_le hKM hη
  have hexp_eq : -η ^ 2 / (2 * (A_s : ℝ)) = -(4 * (L : ℝ)) := by
    have hsq : η ^ 2 = 8 * (L : ℝ) * (A_s : ℝ) := Real.sq_sqrt (by positivity)
    rw [hsq]; field_simp [hApos.ne']; ring
  rw [hexp_eq] at htail
  have hsub : probEvent (unifWeightDist (A_s + B_s) K hKM)
        (fun v => ¬isGoodPrefix A_s L (k * n') (fun i : Fin A_s => v.1 ⟨i.val, by have := i.isLt; omega⟩)) ≤
      probEvent (unifWeightDist (A_s + B_s) K hKM)
        (fun v => η ≤ |(hammingWeight (fun i : Fin A_s => v.1 ⟨i.val, by have := i.isLt; omega⟩) : ℝ) -
            ((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ)|) := by
    unfold probEvent
    refine Finset.sum_le_sum fun v _ => ?_
    set u : Fin A_s → Bool := fun i => v.1 ⟨i.val, by have := i.isLt; omega⟩
    by_cases hbad : ¬isGoodPrefix A_s L (k * n') u
    · have hgt : η + ((k * n' : Nat) : ℝ) < |(hammingWeight u : ℝ) - (A_s : ℝ) / 2| := by
        unfold isGoodPrefix at hbad; push Not at hbad; exact hbad
      have hK_dev : |(K : ℝ) - ((A_s + B_s : Nat) : ℝ) / 2| ≤ ((k * n' : Nat) : ℝ) / 2 := by
        have hb := (shellTarget_bounds hn hn' hn'pos hγ j).2
        rwa [← hM] at hb
      have hmean_diff : |((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ) - (A_s : ℝ) / 2| ≤
          ((k * n' : Nat) : ℝ) := by
        have hfac : ((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ) - (A_s : ℝ) / 2 =
            ((K : ℝ) - ((A_s + B_s : Nat) : ℝ) / 2) * ((A_s : ℝ) / ((A_s + B_s : Nat) : ℝ)) := by
          field_simp [hMpos.ne']
        have hnn : 0 ≤ (A_s : ℝ) / ((A_s + B_s : Nat) : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [hfac, abs_mul, abs_of_nonneg hnn]
        have hfrac : (A_s : ℝ) / ((A_s + B_s : Nat) : ℝ) ≤ 1 :=
          (div_le_one hMpos).mpr (by exact_mod_cast hA_le)
        calc |(K : ℝ) - ((A_s + B_s : Nat) : ℝ) / 2| * ((A_s : ℝ) / ((A_s + B_s : Nat) : ℝ))
            ≤ (((k * n' : Nat) : ℝ) / 2) * 1 :=
              mul_le_mul hK_dev hfrac hnn (by positivity)
          _ ≤ ((k * n' : Nat) : ℝ) := by linarith [show (0 : ℝ) ≤ ((k * n' : Nat) : ℝ) by positivity]
      have htri : η ≤ |(hammingWeight u : ℝ) - ((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ)| := by
        have ht := abs_sub_le ((hammingWeight u : ℝ) - (A_s : ℝ) / 2)
          (((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ) - (A_s : ℝ) / 2) 0
        have hrew : ((hammingWeight u : ℝ) - (A_s : ℝ) / 2) -
            (((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ) - (A_s : ℝ) / 2) =
            (hammingWeight u : ℝ) - ((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ) := by ring
        rw [sub_zero, sub_zero, hrew] at ht
        linarith
      change (if ¬isGoodPrefix A_s L (k * n') u then _ else 0) ≤
        (if η ≤ |(hammingWeight u : ℝ) - ((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ)| then _ else 0)
      rw [ite_eq_left_iff.mpr fun hc => absurd hbad hc, ite_eq_left_iff.mpr fun hc => absurd htri hc]
    · change (if ¬isGoodPrefix A_s L (k * n') u then _ else 0) ≤ _
      rw [ite_eq_right_iff.mpr fun hc => absurd hc hbad]
      by_cases h2 : η ≤ |(hammingWeight u : ℝ) - ((K : ℝ) / ((A_s + B_s : Nat) : ℝ)) * (A_s : ℝ)|
      · rw [ite_eq_left_iff.mpr fun hc => absurd h2 hc]
        exact (unifWeightDist (A_s + B_s) K hKM).nonneg v
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h2]
  have h2e : (2 : ℝ) ^ (4 * L) ≤ Real.exp (4 * (L : ℝ)) := by
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (4 * L) ≤ (Real.exp 1) ^ (4 * L) := pow_le_pow_left₀ (by norm_num) h2le _
      _ = Real.exp ((4 * L : Nat) * (1 : ℝ)) := (Real.exp_nat_mul 1 (4 * L)).symm
      _ = Real.exp (4 * (L : ℝ)) := by push_cast; ring_nf
  have hM_le_n : ((A_s + B_s : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : A_s + B_s ≤ n)
  have h2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnL
  have h1_le_2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.one_le_two_pow
  have h32L : 32 * (L : ℝ) ≤ (2 : ℝ) ^ (3 * L) := by
    have h2L_ge : 16 ≤ 2 ^ L := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hL)
    have hL_le : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have h2L_le : 2 ≤ 2 ^ L := by omega
    have hnat : 32 * L ≤ 2 ^ (3 * L) := by
      have hp : 2 ^ (3 * L) = 2 ^ L * 2 ^ L * 2 ^ L := by
        have : 3 * L = L + L + L := by omega
        rw [this, pow_add, pow_add]
      rw [hp]
      calc 32 * L = 16 * 2 * L := by ring
        _ ≤ 2 ^ L * 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.mul_le_mul h2L_ge h2L_le) hL_le
    exact_mod_cast hnat
  have hbound : 2 * (((A_s + B_s : Nat) : ℝ) + 1) * Real.exp (-(4 * (L : ℝ))) ≤ 1 / (8 * (L : ℝ)) := by
    have hinv : Real.exp (-(4 * (L : ℝ))) ≤ ((2 : ℝ) ^ (4 * L))⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h2e
    have hpow4 : (2 : ℝ) ^ (4 * L) = (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) := by
      have : 4 * L = L + 3 * L := by omega
      rw [this, pow_add]
    calc 2 * (((A_s + B_s : Nat) : ℝ) + 1) * Real.exp (-(4 * (L : ℝ)))
        ≤ 2 * (2 * (2 : ℝ) ^ L) * ((2 : ℝ) ^ (4 * L))⁻¹ := by
          refine mul_le_mul ?_ hinv (Real.exp_nonneg _) (by positivity)
          linarith
      _ = (4 * (2 : ℝ) ^ L) / ((2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L)) := by rw [hpow4]; ring
      _ ≤ 1 / (8 * (L : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 4 * (2 : ℝ) ^ L * (8 * (L : ℝ)) = (2 : ℝ) ^ L * (32 * (L : ℝ)) := by ring
            _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) := mul_le_mul_of_nonneg_left h32L (by positivity)
            _ = 1 * ((2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L)) := by ring
  exact le_trans (le_trans hsub htail) hbound

/-- Real-analytic exponential product helper for `coreShell_posterior_ratio_le`: isolates
`(1 + 8 R_B / B_s)^γ * (1 + 4 γ / M)^γ ≤ 1 + 1 / (8 L)` from dependent `Nat` definitions. -/
theorem coreShell_exp_factor_le {γ : Nat} {R_B B_r M_r n_r L_r : ℝ}
    (hL4 : 4 ≤ L_r) (hnpos : 0 < n_r) (hBpos : 0 < B_r) (hMpos : 0 < M_r)
    (hRB_nn : 0 ≤ R_B) (hB_ge : n_r / 4 ≤ B_r) (hM_ge : n_r / 2 ≤ M_r)
    (hγ_div : (γ : ℝ) ≤ Real.sqrt n_r / (2048 * L_r ^ 2))
    (hRB_bd : R_B ≤ 3 * L_r * Real.sqrt n_r + 2 * (γ : ℝ)) :
    (1 + 8 * R_B / B_r) ^ γ * (1 + 8 * ((γ : ℝ) / 2) / M_r) ^ γ ≤ 1 + 1 / (8 * L_r) := by
  have hLpos : 0 < L_r := by linarith
  have hsqrt_pos : 0 < Real.sqrt n_r := Real.sqrt_pos.mpr hnpos
  have hsq_n : Real.sqrt n_r * Real.sqrt n_r = n_r := Real.mul_self_sqrt hnpos.le
  have h1_nn : 0 ≤ 1 + 8 * R_B / B_r := by positivity
  have h2_nn : 0 ≤ 1 + 8 * ((γ : ℝ) / 2) / M_r := by positivity
  have h1 : (1 + 8 * R_B / B_r) ^ γ ≤ Real.exp ((γ : ℝ) * (8 * R_B / B_r)) := by
    calc _ ≤ (Real.exp (8 * R_B / B_r)) ^ γ :=
          pow_le_pow_left₀ h1_nn (by linarith [Real.add_one_le_exp (8 * R_B / B_r)]) γ
      _ = Real.exp ((γ : ℝ) * (8 * R_B / B_r)) := (Real.exp_nat_mul _ γ).symm
  have h2 : (1 + 8 * ((γ : ℝ) / 2) / M_r) ^ γ ≤ Real.exp ((γ : ℝ) * (8 * ((γ : ℝ) / 2) / M_r)) := by
    calc _ ≤ (Real.exp (8 * ((γ : ℝ) / 2) / M_r)) ^ γ :=
          pow_le_pow_left₀ h2_nn (by linarith [Real.add_one_le_exp (8 * ((γ : ℝ) / 2) / M_r)]) γ
      _ = Real.exp ((γ : ℝ) * (8 * ((γ : ℝ) / 2) / M_r)) := (Real.exp_nat_mul _ γ).symm
  have hexp_le : (γ : ℝ) * (8 * R_B / B_r) + (γ : ℝ) * (8 * ((γ : ℝ) / 2) / M_r) ≤ 1 / (16 * L_r) := by
    have hγ_sq : (γ : ℝ) ^ 2 ≤ n_r / (2048 * L_r ^ 2) ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg γ) hγ_div 2
      rwa [div_pow, Real.sq_sqrt hnpos.le] at h
    have hterm1 : (γ : ℝ) * (8 * R_B / B_r) ≤ 32 * (γ : ℝ) * R_B / n_r := by
      rw [show (γ : ℝ) * (8 * R_B / B_r) = 8 * (γ : ℝ) * R_B / B_r by ring, div_le_div_iff₀ hBpos hnpos,
        show 8 * (γ : ℝ) * R_B * n_r = 32 * (γ : ℝ) * R_B * (n_r / 4) by ring]
      exact mul_le_mul_of_nonneg_left hB_ge (by positivity)
    have hterm2 : (γ : ℝ) * (8 * ((γ : ℝ) / 2) / M_r) ≤ 8 * (γ : ℝ) ^ 2 / n_r := by
      rw [show (γ : ℝ) * (8 * ((γ : ℝ) / 2) / M_r) = 4 * (γ : ℝ) ^ 2 / M_r by ring, div_le_div_iff₀ hMpos hnpos,
        show 4 * (γ : ℝ) ^ 2 * n_r = 8 * (γ : ℝ) ^ 2 * (n_r / 2) by ring]
      exact mul_le_mul_of_nonneg_left hM_ge (by positivity)
    have hA1 : 32 * (γ : ℝ) * (3 * L_r * Real.sqrt n_r) ≤ 96 * n_r / (2048 * L_r) := by
      have hγs : (γ : ℝ) * Real.sqrt n_r ≤ n_r / (2048 * L_r ^ 2) := by
        calc _ ≤ (Real.sqrt n_r / (2048 * L_r ^ 2)) * Real.sqrt n_r :=
              mul_le_mul_of_nonneg_right hγ_div hsqrt_pos.le
          _ = n_r / (2048 * L_r ^ 2) := by rw [div_mul_eq_mul_div, hsq_n]
      calc _ = 96 * L_r * ((γ : ℝ) * Real.sqrt n_r) := by ring
        _ ≤ 96 * L_r * (n_r / (2048 * L_r ^ 2)) := mul_le_mul_of_nonneg_left hγs (by positivity)
        _ = 96 * n_r / (2048 * L_r) := by field_simp [hLpos.ne']
    have hA2 : 72 * (γ : ℝ) ^ 2 ≤ n_r / (1000 * L_r) := by
      have hL2 : 16 ≤ L_r ^ 2 := by nlinarith
      have hL4_pow : 16 * L_r ^ 2 ≤ (L_r ^ 2) ^ 2 := by nlinarith
      have hden_ge : 72 * (1000 * L_r) ≤ (2048 * L_r ^ 2) ^ 2 := by nlinarith
      calc _ ≤ 72 * (n_r / (2048 * L_r ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hγ_sq (by norm_num)
        _ = 72 * n_r / (2048 * L_r ^ 2) ^ 2 := by ring
        _ ≤ n_r / (1000 * L_r) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity),
              show 72 * n_r * (1000 * L_r) = n_r * (72 * (1000 * L_r)) by ring]
            exact mul_le_mul_of_nonneg_left hden_ge hnpos.le
    have hsum_num : 96 * n_r / (2048 * L_r) + n_r / (1000 * L_r) ≤ n_r / (16 * L_r) := by
      have hc : (96 / 2048 + 1 / 1000 : ℝ) ≤ 1 / 16 := by norm_num
      rw [show 96 * n_r / (2048 * L_r) + n_r / (1000 * L_r) = (96 / 2048 + 1 / 1000 : ℝ) * (n_r / L_r) by
            field_simp [hLpos.ne'],
          show n_r / (16 * L_r) = (1 / 16 : ℝ) * (n_r / L_r) by field_simp [hLpos.ne']]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hcomb : 32 * (γ : ℝ) * R_B + 8 * (γ : ℝ) ^ 2 ≤ n_r / (16 * L_r) := by
      have hRBm : 32 * (γ : ℝ) * R_B ≤ 32 * (γ : ℝ) * (3 * L_r * Real.sqrt n_r + 2 * (γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hRB_bd (by positivity)
      linarith
    calc _ ≤ 32 * (γ : ℝ) * R_B / n_r + 8 * (γ : ℝ) ^ 2 / n_r := add_le_add hterm1 hterm2
      _ = (32 * (γ : ℝ) * R_B + 8 * (γ : ℝ) ^ 2) / n_r := by ring
      _ ≤ (n_r / (16 * L_r)) / n_r := div_le_div_of_nonneg_right hcomb hnpos.le
      _ = 1 / (16 * L_r) := by field_simp [hnpos.ne', hLpos.ne']
  calc _ ≤ Real.exp ((γ : ℝ) * (8 * R_B / B_r)) * Real.exp ((γ : ℝ) * (8 * ((γ : ℝ) / 2) / M_r)) :=
        mul_le_mul h1 h2 (pow_nonneg h2_nn γ) (Real.exp_nonneg _)
    _ = Real.exp ((γ : ℝ) * (8 * R_B / B_r) + (γ : ℝ) * (8 * ((γ : ℝ) / 2) / M_r)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (1 / (16 * L_r)) := Real.exp_le_exp.mpr hexp_le
    _ ≤ 1 + 2 * (1 / (16 * L_r)) := exp_le_one_add_two_mul (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    _ = 1 + 1 / (8 * L_r) := by ring

/-- Stage-2 Bayes posterior uniformity (`[BLP15-E2]`): for any nice shell split
`A_s + B_s = shellSize m L n` with `M / 3 ≤ A_s`, `M / 3 ≤ B_s`, and any `u : Fin A_s → Bool`
satisfying `isGoodPrefix A_s L (coreSize m L n) u`, letting `a = hammingWeight u`, every
`j : Fin (branchFactor m L)` has `a ≤ K_j ≤ a + B_s` (so `B_s.choose (K_j - a) > 0`), and the
exact Bayes likelihood weights `W j = C(B_s, K_j - a) / C(M, K_j)` satisfy
`W j₁ ≤ (1 + 1 / (8 * L)) * W j₂` for all `j₁, j₂`. -/
theorem coreShell_posterior_ratio_le {m L n A_s B_s : Nat}
    (hL : 4 ≤ L) (hn : 2 ∣ n) (hact : stepBound m L ≤ Nat.sqrt n)
    (hM : A_s + B_s = shellSize m L n)
    (_hA_lo : shellSize m L n / 3 ≤ A_s) (hB_lo : shellSize m L n / 3 ≤ B_s)
    (u : Fin A_s → Bool) (hu : isGoodPrefix A_s L (coreSize m L n) u) :
    let k := branchFactor m L
    let n' := nextSize m L n
    let M := A_s + B_s
    let a := hammingWeight u
    (∀ j : Fin k, a ≤ shellTarget n n' j.val ∧ shellTarget n n' j.val - a ≤ B_s) ∧
    (∀ j₁ j₂ : Fin k,
      (B_s.choose (shellTarget n n' j₁.val - a) : ℝ) / (M.choose (shellTarget n n' j₁.val) : ℝ) ≤
        (1 + 1 / (8 * (L : ℝ))) *
          ((B_s.choose (shellTarget n n' j₂.val - a) : ℝ) / (M.choose (shellTarget n n' j₂.val) : ℝ))) := by
  dsimp only
  set k := branchFactor m L
  set n' := nextSize m L n
  set γ := coreSize m L n
  set M := A_s + B_s
  set a := hammingWeight u
  have hM_def : M = A_s + B_s := rfl
  have hM_sub : M = n - k * n' := hM
  have hγ_def : γ = k * n' := rfl
  have hB_lo' : M / 3 ≤ B_s := by rwa [← hM] at hB_lo
  have hn' : 2 ∣ n' := nextSize_even m L n
  have hn'pos : 2 ≤ n' := nextSize_ge_two hL hact
  have hγ_small := coreSize_le_small_frac (m := m) (L := L) (n := n) hL
  have hγ_half : 2 * (k * n') ≤ n := hγ_small.2
  have hk_ge2 : 2 ≤ k := le_max_left 2 _
  have hB_ge : 8192 * L ^ 2 ≤ Nat.sqrt n := by
    have h1 : 8192 * L ^ 2 ≤ stepBound m L := by
      unfold stepBound; change 8192 * L ^ 2 ≤ 4096 * k * L ^ 2
      calc 8192 * L ^ 2 = 4096 * 2 * L ^ 2 := by ring
        _ ≤ 4096 * k * L ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 hk_ge2)
    omega
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hnat : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
    have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnat
    calc (Nat.sqrt n : ℝ) = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
  have hsqrt_ge_R : 8192 * (L : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) :=
    le_trans (by exact_mod_cast hB_ge) hsqrt_le
  have hn_ge1000 : 1000 ≤ n := by
    have hsq : 8192 * 16 ≤ Nat.sqrt n := le_trans (Nat.mul_le_mul_left 8192 (by nlinarith)) hB_ge
    exact le_trans (by omega : 1000 ≤ Nat.sqrt n) (Nat.sqrt_le_self n)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1024 : 1024 * γ ≤ n := hγ_small.1
  have hM_ge_34n : 3 * (n : ℝ) / 4 ≤ (M : ℝ) := by
    have h3 : 3 * n ≤ 4 * M := by omega
    have h3R : 3 * (n : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h3
    linarith
  have hB_ge_n4 : (n : ℝ) / 4 ≤ (B_s : ℝ) := by
    have hB_nat : n ≤ 4 * B_s := by omega
    have hBR : (n : ℝ) ≤ 4 * (B_s : ℝ) := by exact_mod_cast hB_nat
    linarith
  have hB4 : 4 ≤ B_s := by omega
  have hM4 : 4 ≤ M := by omega
  have hγ_le_sqrt : (γ : ℝ) * (2048 * (L : ℝ) ^ 2) ≤ Real.sqrt (n : ℝ) :=
    le_trans (by exact_mod_cast coreSize_mul_le_sqrt m L n) hsqrt_le
  have hγ_le_div : (γ : ℝ) ≤ Real.sqrt (n : ℝ) / (2048 * (L : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; exact hγ_le_sqrt
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
  set Δ : ℝ := (a : ℝ) - (A_s : ℝ) / 2
  have hA_le_n : (A_s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : A_s ≤ n)
  have hΔ_le : |Δ| ≤ 3 * (L : ℝ) * Real.sqrt (n : ℝ) + (γ : ℝ) := by
    have h1 : |Δ| ≤ Real.sqrt (8 * (L : ℝ) * (A_s : ℝ)) + (γ : ℝ) := hu
    have h2 : Real.sqrt (8 * (L : ℝ) * (A_s : ℝ)) ≤ 3 * (L : ℝ) * Real.sqrt (n : ℝ) := by
      have hsq : 8 * (L : ℝ) * (A_s : ℝ) ≤ (3 * (L : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
        have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hA_nn : (0 : ℝ) ≤ (A_s : ℝ) := Nat.cast_nonneg _
        have h89 : 8 * (L : ℝ) ≤ 9 * (L : ℝ) ^ 2 := by nlinarith
        calc 8 * (L : ℝ) * (A_s : ℝ) ≤ (9 * (L : ℝ) ^ 2) * (n : ℝ) :=
              mul_le_mul h89 hA_le_n hA_nn (by positivity)
          _ = (3 * (L : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hnpos.le]; ring
      calc Real.sqrt (8 * (L : ℝ) * (A_s : ℝ))
          ≤ Real.sqrt ((3 * (L : ℝ) * Real.sqrt (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 * (L : ℝ) * Real.sqrt (n : ℝ) := Real.sqrt_sq (by positivity)
    linarith
  set R_B : ℝ := |Δ| + (γ : ℝ) / 2
  have hRB_nn : 0 ≤ R_B := add_nonneg (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hRB_le_small : R_B ≤ (n : ℝ) / 100 := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h1 : 3 * (L : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
      have hmul : 3000 * (L : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        have hstep : 3000 * (L : ℝ) ≤ 8192 * (L : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (le_trans hstep hsqrt_ge_R) hsqrt_pos.le
      rw [hsq_n] at hmul; linarith
    have h2 : (γ : ℝ) ≤ (n : ℝ) / 1024 := by
      have h1024R : (1024 : ℝ) * (γ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1024
      linarith
    dsimp only [R_B]; linarith
  have hRB_le_B4 : R_B ≤ (B_s : ℝ) / 4 := by linarith
  have hbounds : ∀ j : Fin k, a ≤ shellTarget n n' j.val ∧ shellTarget n n' j.val - a ≤ B_s := by
    intro j
    have hKj := (shellTarget_bounds hn hn' hn'pos hγ_half j).2
    rw [← hM_sub] at hKj
    have hγ_R : ((k * n' : Nat) : ℝ) = (γ : ℝ) := rfl
    rw [hγ_R] at hKj
    have hKj_b := abs_le.mp hKj
    have hΔ1 : -|Δ| ≤ (a : ℝ) - (A_s : ℝ) / 2 := neg_abs_le _
    have hΔ2 : (a : ℝ) - (A_s : ℝ) / 2 ≤ |Δ| := le_abs_self _
    have hRB_eq : R_B = |Δ| + (γ : ℝ) / 2 := rfl
    have hM_eq : (M : ℝ) = (A_s : ℝ) + (B_s : ℝ) := by exact_mod_cast hM_def
    have hB_pos : (0 : ℝ) < (B_s : ℝ) := by exact_mod_cast (by omega : 0 < B_s)
    have hlo : (0 : ℝ) ≤ (shellTarget n n' j.val : ℝ) - (a : ℝ) := by linarith
    have hhi : (shellTarget n n' j.val : ℝ) - (a : ℝ) ≤ (B_s : ℝ) := by linarith
    have hle1 : a ≤ shellTarget n n' j.val := by exact_mod_cast (by linarith : (a : ℝ) ≤ (shellTarget n n' j.val : ℝ))
    have hle2 : shellTarget n n' j.val - a ≤ B_s := by
      have : ((shellTarget n n' j.val - a : Nat) : ℝ) ≤ (B_s : ℝ) := by rw [Nat.cast_sub hle1]; exact hhi
      exact_mod_cast this
    exact ⟨hle1, hle2⟩
  refine ⟨hbounds, ?_⟩
  intro j₁ j₂
  set K₁ := shellTarget n n' j₁.val
  set K₂ := shellTarget n n' j₂.val
  have hK₁_dev : |(K₁ : ℝ) - (M : ℝ) / 2| ≤ (γ : ℝ) / 2 := by
    have h := (shellTarget_bounds hn hn' hn'pos hγ_half j₁).2; rwa [← hM_sub] at h
  have hK₂_dev : |(K₂ : ℝ) - (M : ℝ) / 2| ≤ (γ : ℝ) / 2 := by
    have h := (shellTarget_bounds hn hn' hn'pos hγ_half j₂).2; rwa [← hM_sub] at h
  have hb₁_dev : |((K₁ - a : Nat) : ℝ) - (B_s : ℝ) / 2| ≤ R_B := by
    rw [Nat.cast_sub (hbounds j₁).1]
    have hM_eq : (M : ℝ) = (A_s : ℝ) + (B_s : ℝ) := by exact_mod_cast hM_def
    have hrew : (K₁ : ℝ) - (a : ℝ) - (B_s : ℝ) / 2 = ((K₁ : ℝ) - (M : ℝ) / 2) - Δ := by dsimp only [Δ]; linarith
    rw [hrew]; dsimp only [R_B]
    have h1 := abs_le.mp hK₁_dev; have h2 := abs_le.mp (le_rfl : |Δ| ≤ |Δ|)
    rw [abs_le]; constructor <;> linarith
  have hb₂_dev : |((K₂ - a : Nat) : ℝ) - (B_s : ℝ) / 2| ≤ R_B := by
    rw [Nat.cast_sub (hbounds j₂).1]
    have hM_eq : (M : ℝ) = (A_s : ℝ) + (B_s : ℝ) := by exact_mod_cast hM_def
    have hrew : (K₂ : ℝ) - (a : ℝ) - (B_s : ℝ) / 2 = ((K₂ : ℝ) - (M : ℝ) / 2) - Δ := by dsimp only [Δ]; linarith
    rw [hrew]; dsimp only [R_B]
    have h1 := abs_le.mp hK₂_dev; have h2 := abs_le.mp (le_rfl : |Δ| ≤ |Δ|)
    rw [abs_le]; constructor <;> linarith
  have hdist_K : max K₁ K₂ - min K₁ K₂ ≤ γ := by
    have h1 := abs_le.mp hK₁_dev; have h2 := abs_le.mp hK₂_dev
    have hR : ((max K₁ K₂ - min K₁ K₂ : Nat) : ℝ) ≤ (γ : ℝ) := by
      rw [Nat.cast_sub (min_le_max)]; push_cast
      rcases le_total K₁ K₂ with hle | hle
      · rw [max_eq_right (by exact_mod_cast hle), min_eq_left (by exact_mod_cast hle)]; linarith
      · rw [max_eq_left (by exact_mod_cast hle), min_eq_right (by exact_mod_cast hle)]; linarith
    exact_mod_cast hR
  have hdist_b : max (K₁ - a) (K₂ - a) - min (K₁ - a) (K₂ - a) ≤ γ := by
    have h1 := (hbounds j₁).1; have h2 := (hbounds j₂).1; omega
  have hnum := choose_middle_ratio_le hB4 hRB_nn hRB_le_B4 hb₁_dev hb₂_dev
  have hγ_le_M4 : (γ : ℝ) / 2 ≤ (M : ℝ) / 4 := by
    have h1024R : (1024 : ℝ) * (γ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1024
    linarith
  have hden := choose_middle_ratio_le hM4 (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hγ_le_M4 hK₂_dev hK₁_dev
  have hB_pos : (0 : ℝ) < (B_s : ℝ) := by exact_mod_cast (by omega : 0 < B_s)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1le_B : 1 ≤ 1 + 8 * R_B / (B_s : ℝ) := by
    have : 0 ≤ 8 * R_B / (B_s : ℝ) := div_nonneg (mul_nonneg (by norm_num) hRB_nn) hB_pos.le
    linarith
  have h1le_M : 1 ≤ 1 + 8 * ((γ : ℝ) / 2) / (M : ℝ) := by
    have : 0 ≤ 8 * ((γ : ℝ) / 2) / (M : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by norm_num))) hM_pos.le
    linarith
  have hnum' : (B_s.choose (K₁ - a) : ℝ) ≤ (1 + 8 * R_B / (B_s : ℝ)) ^ γ * (B_s.choose (K₂ - a) : ℝ) :=
    le_trans hnum (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1le_B hdist_b) (Nat.cast_nonneg _))
  have hden' : (M.choose K₂ : ℝ) ≤ (1 + 8 * ((γ : ℝ) / 2) / (M : ℝ)) ^ γ * (M.choose K₁ : ℝ) := by
    have hdist_sym : max K₂ K₁ - min K₂ K₁ ≤ γ := by rw [max_comm, min_comm]; exact hdist_K
    exact le_trans hden (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1le_M hdist_sym) (Nat.cast_nonneg _))
  have hexp_prod : (1 + 8 * R_B / (B_s : ℝ)) ^ γ * (1 + 8 * ((γ : ℝ) / 2) / (M : ℝ)) ^ γ ≤
      1 + 1 / (8 * (L : ℝ)) :=
    coreShell_exp_factor_le (by exact_mod_cast hL) hnpos hB_pos hM_pos hRB_nn hB_ge_n4
      (by linarith) hγ_le_div (by dsimp only [R_B]; linarith)
  have hK₁_pos : (0 : ℝ) < (M.choose K₁ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by rw [hM_sub]; exact (shellTarget_bounds hn hn' hn'pos hγ_half j₁).1))
  have hK₂_pos : (0 : ℝ) < (M.choose K₂ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by rw [hM_sub]; exact (shellTarget_bounds hn hn' hn'pos hγ_half j₂).1))
  rw [div_le_iff₀ hK₁_pos]
  have hprod_ineq : (B_s.choose (K₁ - a) : ℝ) * (M.choose K₂ : ℝ) ≤
      (1 + 1 / (8 * (L : ℝ))) * ((B_s.choose (K₂ - a) : ℝ) * (M.choose K₁ : ℝ)) := by
    have hpowB_nn : 0 ≤ (1 + 8 * R_B / (B_s : ℝ)) ^ γ := pow_nonneg (by linarith) γ
    calc (B_s.choose (K₁ - a) : ℝ) * (M.choose K₂ : ℝ)
        ≤ ((1 + 8 * R_B / (B_s : ℝ)) ^ γ * (B_s.choose (K₂ - a) : ℝ)) *
          ((1 + 8 * ((γ : ℝ) / 2) / (M : ℝ)) ^ γ * (M.choose K₁ : ℝ)) :=
          mul_le_mul hnum' hden' (Nat.cast_nonneg _) (mul_nonneg hpowB_nn (Nat.cast_nonneg _))
      _ = ((1 + 8 * R_B / (B_s : ℝ)) ^ γ * (1 + 8 * ((γ : ℝ) / 2) / (M : ℝ)) ^ γ) *
          ((B_s.choose (K₂ - a) : ℝ) * (M.choose K₁ : ℝ)) := by ring
      _ ≤ (1 + 1 / (8 * (L : ℝ))) * ((B_s.choose (K₂ - a) : ℝ) * (M.choose K₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_prod (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hdiv := (le_div_iff₀ hK₂_pos).mpr hprod_ineq
  calc (B_s.choose (K₁ - a) : ℝ) ≤
        (1 + 1 / (8 * (L : ℝ))) * ((B_s.choose (K₂ - a) : ℝ) * (M.choose K₁ : ℝ)) / (M.choose K₂ : ℝ) := hdiv
    _ = (1 + 1 / (8 * (L : ℝ))) * ((B_s.choose (K₂ - a) : ℝ) / (M.choose K₂ : ℝ)) * (M.choose K₁ : ℝ) := by ring

/-- **BLP15 Lemma 3 (Alice-First Core–Shell Message Elimination, Arbitrary Nice Shell Split):**
Given `4 ≤ L`, `2 ∣ n`, `n ≤ 2 ^ L`, `stepBound m L ≤ Nat.sqrt n`, ANY nice shell split
`A_s + B_s = shellSize m L n` with `M / 3 ≤ A_s` and `M / 3 ≤ B_s` (note `B_s = n - γ - A_s`),
and a deterministic Alice-first protocol `π` for `coreShellGameFn f` under `coreShellGameDist D`
with first message `m₁ ≤ m` and error `≤ ε`, there exists a deterministic Bob-first protocol `π'`
for `f` under `D` with remaining messages `ms` and error `≤ ε + 1 / L`. -/
theorem lemma3_coreShell_alice {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {m L n A_s B_s m₁ : Nat} {ms : List Nat}
    (hL : 4 ≤ L) (hn : 2 ∣ n) (hnL : n ≤ 2 ^ L) (hact : stepBound m L ≤ Nat.sqrt n)
    (hM : A_s + B_s = shellSize m L n)
    (hA_lo : shellSize m L n / 3 ≤ A_s) (hB_lo : shellSize m L n / 3 ≤ B_s)
    (hm₁ : m₁ ≤ m) (hlast : ∀ hne : ms ≠ [], 1 ≤ ms.getLast hne)
    (f : X → Y → Bool) (D : ProbDist (X × Y))
    (π : RoundCommProtocol ((Fin A_s → Bool) × (Fin (branchFactor m L) → X))
      ((Fin B_s → Bool) × (Fin (branchFactor m L) → Y)) Bool .alice (m₁ :: ms))
    {ε : ℝ}
    (hπ : π.distErr (coreShellGameFn n (branchFactor m L) (nextSize m L n) A_s B_s f)
      (coreShellGameDist n (branchFactor m L) (nextSize m L n) A_s B_s
        hn (nextSize_even m L n) (nextSize_ge_two hL hact)
        (coreSize_le_small_frac hL).2 hM D) ≤ ε) :
    ∃ π' : RoundCommProtocol X Y Bool .bob ms, π'.distErr f D ≤ ε + 1 / (L : ℝ) := by
  classical
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  by_cases hε_big : 1 - 1 / (L : ℝ) ≤ ε
  · refine ⟨trivialRoundComm .bob ms, ?_⟩
    exact le_trans (roundComm_distErr_le_one (trivialRoundComm .bob ms) f D) (by linarith)
  push Not at hε_big
  let k := branchFactor m L
  let n' := nextSize m L n
  let γ := coreSize m L n
  let M := A_s + B_s
  have hn' : 2 ∣ n' := nextSize_even m L n
  have hn'pos : 2 ≤ n' := nextSize_ge_two hL hact
  have hγ_half : 2 * (k * n') ≤ n := (coreSize_le_small_frac hL).2
  have hA1 : 1 ≤ A_s := by
    have h1 : 8192 * 16 ≤ stepBound m L := by
      have hk2 : 2 ≤ k := le_max_left 2 _
      have hL2 : 16 ≤ L ^ 2 := by nlinarith
      unfold stepBound; change 8192 * 16 ≤ 4096 * k * L ^ 2; nlinarith
    have hn_ge : 1000 ≤ n := le_trans (by omega) (Nat.sqrt_le_self n)
    have h1024 := (coreSize_le_small_frac (m := m) (L := L) (n := n) hL).1
    unfold shellSize at hA_lo; omega
  -- Helper: weight `W u j = k⁻¹ * C(B_s, K_j - wt u) / C(M, K_j)` and exact conditional error `e_j u j`.
  let K (j : Fin k) : Nat := shellTarget n n' j.val
  have hK_le_M : ∀ j : Fin k, K j ≤ M := fun j => by
    dsimp only [K, M]; rw [hM]; exact (shellTarget_bounds hn hn' hn'pos hγ_half j).1
  let W (u : Fin A_s → Bool) (j : Fin k) : ℝ :=
    (k : ℝ)⁻¹ * (((Finset.univ.filter fun v : Fin B_s → Bool =>
      hammingWeight u + hammingWeight v = K j).card : ℝ) * ((M.choose (K j) : ℝ)⁻¹))
  let pU (u : Fin A_s → Bool) : ℝ := ∑ j : Fin k, W u j
  -- Exact decomposition of `π.distErr` over `(u, j, v, xs, ys)`.
  let sliceErr (u : Fin A_s → Bool) (j : Fin k) (v : Fin B_s → Bool) : ℝ :=
    ∑ xs : Fin k → X, ∑ ys : Fin k → Y, (∏ t : Fin k, D.p (xs t, ys t)) *
      (if π.eval (u, xs) (v, ys) = f (xs j) (ys j) then 0 else 1)
  have hslice_nn : ∀ u j v, 0 ≤ sliceErr u j v := fun u j v =>
    Finset.sum_nonneg fun xs _ => Finset.sum_nonneg fun ys _ =>
      mul_nonneg (Finset.prod_nonneg fun t _ => D.nonneg _) (by split_ifs <;> norm_num)
  have hslice_le1 : ∀ u j v, sliceErr u j v ≤ 1 := fun u j v => by
    calc sliceErr u j v ≤ ∑ xs : Fin k → X, ∑ ys : Fin k → Y, (∏ t : Fin k, D.p (xs t, ys t)) * 1 :=
          Finset.sum_le_sum fun xs _ => Finset.sum_le_sum fun ys _ =>
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (Finset.prod_nonneg fun t _ => D.nonneg _)
      _ = 1 := by
          simp_rw [mul_one]
          let eXY : ((Fin k → X) × (Fin k → Y)) ≃ (Fin k → X × Y) :=
            { toFun := fun p t => (p.1 t, p.2 t)
              invFun := fun xy => (fun t => (xy t).1, fun t => (xy t).2)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
          rw [← Fintype.sum_prod_type (f := fun p : (Fin k → X) × (Fin k → Y) => ∏ t : Fin k, D.p (p.1 t, p.2 t))]
          refine (Fintype.sum_equiv eXY _ (fun xy => ∏ t : Fin k, D.p (xy t)) (fun _ => rfl)).trans ?_
          rw [← Fintype.prod_sum (fun (_ : Fin k) (p : X × Y) => D.p p)]
          simp [D.sum_one]
  have herr_decomp : π.distErr (coreShellGameFn n k n' A_s B_s f)
        (coreShellGameDist n k n' A_s B_s hn hn' hn'pos hγ_half hM D) =
      ∑ u : Fin A_s → Bool, ∑ j : Fin k, (k : ℝ)⁻¹ * ((M.choose (K j) : ℝ)⁻¹ *
        ∑ v ∈ Finset.univ.filter (fun v : Fin B_s → Bool => hammingWeight u + hammingWeight v = K j),
          sliceErr u j v) := by
    unfold RoundCommProtocol.distErr expect coreShellGameDist coreShellGameFn
    dsimp only
    let eAll : (((Fin A_s → Bool) × (Fin k → X)) × ((Fin B_s → Bool) × (Fin k → Y))) ≃
        ((Fin A_s → Bool) × (Fin B_s → Bool)) × ((Fin k → X) × (Fin k → Y)) :=
      { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        invFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    refine (Fintype.sum_equiv eAll _ (fun r =>
      (∏ t : Fin k, D.p (r.2.1 t, r.2.2 t)) *
        (∑ j : Fin k, (k : ℝ)⁻¹ *
          (if hammingWeight r.1.1 + hammingWeight r.1.2 = K j then (M.choose (K j) : ℝ)⁻¹ else 0)) *
        (if π.eval (r.1.1, r.2.1) (r.1.2, r.2.2) =
            f (r.2.1 (shellIdxOf n k n' (hammingWeight r.1.1 + hammingWeight r.1.2)))
              (r.2.2 (shellIdxOf n k n' (hammingWeight r.1.1 + hammingWeight r.1.2)))
         then 0 else 1)) (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ∑ v : Fin B_s → Bool, ∑ xsys : (Fin k → X) × (Fin k → Y), _
        = ∑ v : Fin B_s → Bool, ∑ j : Fin k,
            (if hammingWeight u + hammingWeight v = K j then
              (k : ℝ)⁻¹ * ((M.choose (K j) : ℝ)⁻¹ * sliceErr u j v) else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have h1 : ∀ xsys : (Fin k → X) × (Fin k → Y),
              (∏ t : Fin k, D.p (xsys.1 t, xsys.2 t)) *
                (∑ j : Fin k, (k : ℝ)⁻¹ *
                  (if hammingWeight u + hammingWeight v = K j then (M.choose (K j) : ℝ)⁻¹ else 0)) *
                (if π.eval (u, xsys.1) (v, xsys.2) =
                    f (xsys.1 (shellIdxOf n k n' (hammingWeight u + hammingWeight v)))
                      (xsys.2 (shellIdxOf n k n' (hammingWeight u + hammingWeight v)))
                 then 0 else 1) =
              ∑ j : Fin k,
                if hammingWeight u + hammingWeight v = K j then
                  (k : ℝ)⁻¹ * ((M.choose (K j) : ℝ)⁻¹ *
                    ((∏ t : Fin k, D.p (xsys.1 t, xsys.2 t)) *
                      (if π.eval (u, xsys.1) (v, xsys.2) = f (xsys.1 j) (xsys.2 j) then 0 else 1)))
                else 0 := by
            intro xsys
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hEq : hammingWeight u + hammingWeight v = K j
            · simp only [hEq, ↓reduceIte]
              rw [shellIdxOf_shellTarget hn hn' hn'pos hγ_half j]; ring
            · simp [hEq]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hEq : hammingWeight u + hammingWeight v = K j
          · dsimp only [sliceErr]; simp only [hEq, ↓reduceIte, ← Finset.mul_sum, Fintype.sum_prod_type]
          · simp [hEq]
      _ = ∑ j : Fin k, ∑ v : Fin B_s → Bool,
            (if hammingWeight u + hammingWeight v = K j then
              (k : ℝ)⁻¹ * ((M.choose (K j) : ℝ)⁻¹ * sliceErr u j v) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Stage 1: `∑ u with ¬GoodU u, pU u ≤ 1 / (8 * L)` and `∑ u, pU u = 1`.
  have hpU_sum : ∑ u : Fin A_s → Bool, pU u = 1 := by
    dsimp only [pU, W]; rw [Finset.sum_comm]
    have hper : ∀ j : Fin k, ∑ u : Fin A_s → Bool,
        (k : ℝ)⁻¹ * (((Finset.univ.filter fun v : Fin B_s → Bool =>
          hammingWeight u + hammingWeight v = K j).card : ℝ) * (M.choose (K j) : ℝ)⁻¹) = (k : ℝ)⁻¹ := by
      intro j
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hcard : ∑ u : Fin A_s → Bool, ((Finset.univ.filter fun v : Fin B_s → Bool =>
          hammingWeight u + hammingWeight v = K j).card : ℝ) = (M.choose (K j) : ℝ) := by
        rw [← Nat.cast_sum]
        have hnat : ∑ u : Fin A_s → Bool, (Finset.univ.filter fun v : Fin B_s → Bool =>
            hammingWeight u + hammingWeight v = K j).card = M.choose (K j) := by
          rw [← card_split_hammingWeight A_s B_s (K j)]
          simp only [Finset.card_filter, Fintype.sum_prod_type]
        exact_mod_cast hnat
      rw [hcard]
      have hpos : (0 : ℝ) < (M.choose (K j) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hK_le_M j))
      rw [mul_inv_cancel₀ hpos.ne', mul_one]
    simp_rw [hper]; exact sum_fin_inv_card k
  have hbad_sum : ∑ u : Fin A_s → Bool, (if ¬isGoodPrefix A_s L γ u then pU u else 0) ≤
      1 / (8 * (L : ℝ)) := by
    have hsplit : ∑ u : Fin A_s → Bool, (if ¬isGoodPrefix A_s L γ u then pU u else 0) =
        ∑ j : Fin k, (k : ℝ)⁻¹ * probEvent (unifWeightDist M (K j) (hK_le_M j))
          (fun w => ¬isGoodPrefix A_s L γ (fun i : Fin A_s => w.1 ⟨i.val, by have := i.isLt; omega⟩)) := by
      have h1 : ∀ u : Fin A_s → Bool, (if ¬isGoodPrefix A_s L γ u then pU u else 0) =
          ∑ j : Fin k, if ¬isGoodPrefix A_s L γ u then W u j else 0 := fun u => by
        by_cases h : ¬isGoodPrefix A_s L γ u <;> simp [h, pU]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmatch : ∑ u : Fin A_s → Bool, (if ¬isGoodPrefix A_s L γ u then
            ((Finset.univ.filter fun v : Fin B_s → Bool =>
              hammingWeight u + hammingWeight v = K j).card : ℝ) * (M.choose (K j) : ℝ)⁻¹ else 0) =
          probEvent (unifWeightDist M (K j) (hK_le_M j))
            (fun w => ¬isGoodPrefix A_s L γ (fun i : Fin A_s => w.1 ⟨i.val, by have := i.isLt; omega⟩)) := by
        unfold probEvent unifWeightDist; dsimp only
        rw [← Finset.sum_subtype (Finset.univ.filter fun w : Fin M → Bool => hammingWeight w = K j)
          (fun _ => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
          (fun w => if ¬isGoodPrefix A_s L γ (fun i : Fin A_s => w ⟨i.val, by have := i.isLt; omega⟩)
            then (M.choose (K j) : ℝ)⁻¹ else 0)]
        rw [Finset.sum_filter]
        let eSplit : (Fin M → Bool) ≃ ((Fin A_s → Bool) × (Fin B_s → Bool)) :=
          { toFun := fun w => (fun a => w ⟨a.val, by have := a.isLt; omega⟩,
              fun b => w ⟨A_s + b.val, by have := b.isLt; omega⟩)
            invFun := fun uv i => if h : i.val < A_s then uv.1 ⟨i.val, h⟩
              else uv.2 ⟨i.val - A_s, by have := i.isLt; omega⟩
            left_inv := fun w => by
              funext i; by_cases h : i.val < A_s
              · simp [h]
              · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun ⟨u, v⟩ => Prod.ext
              (funext fun a => by simp [a.isLt])
              (funext fun b => by
                have hnot : ¬(A_s + b.val < A_s) := by omega
                simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega) }
        have hwt_split : ∀ w : Fin M → Bool,
            hammingWeight w = hammingWeight (eSplit w).1 + hammingWeight (eSplit w).2 := by
          intro w
          unfold hammingWeight
          simp only [Finset.card_filter]
          have hadd := Fin.sum_univ_add (fun i : Fin (A_s + B_s) => if w i = true then (1 : Nat) else 0)
          rw [hadd]
          congr 1
        symm
        rw [Fintype.sum_equiv eSplit _ (fun uv =>
          if hammingWeight uv.1 + hammingWeight uv.2 = K j then
            if ¬isGoodPrefix A_s L γ uv.1 then (M.choose (K j) : ℝ)⁻¹ else 0
          else 0) (fun w => by rw [hwt_split w]; rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hbad : ¬isGoodPrefix A_s L γ u
        · rw [ite_eq_left_iff.mpr fun h => absurd hbad h]
          simp_rw [ite_eq_left_iff.mpr fun h => absurd hbad h]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hbad]
          simp_rw [ite_eq_right_iff.mpr fun h => absurd h hbad]
          simp
      rw [← hmatch, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by by_cases h : ¬isGoodPrefix A_s L γ u <;> simp [h, W]
    rw [hsplit]
    calc ∑ j : Fin k, (k : ℝ)⁻¹ * probEvent (unifWeightDist M (K j) (hK_le_M j)) _
        ≤ ∑ _j : Fin k, (k : ℝ)⁻¹ * (1 / (8 * (L : ℝ))) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (coreShell_bad_prefix_le_per_j hL hn hnL hn' hn'pos hγ_half hM hA1 j)
            (inv_nonneg.mpr (Nat.cast_nonneg k))
      _ = 1 / (8 * (L : ℝ)) := by rw [← Finset.sum_mul, sum_fin_inv_card k, one_mul]
  let uErr (u : Fin A_s → Bool) : ℝ :=
    ∑ j : Fin k, (k : ℝ)⁻¹ * ((M.choose (K j) : ℝ)⁻¹ *
      ∑ v ∈ Finset.univ.filter (fun v : Fin B_s → Bool => hammingWeight u + hammingWeight v = K j),
        sliceErr u j v)
  have huErr_sum : ∑ u : Fin A_s → Bool, uErr u ≤ ε := by
    dsimp only [uErr]; rw [← herr_decomp]; dsimp only [k, n', γ, M]; exact hπ
  have huErr_nn : ∀ u, 0 ≤ uErr u := fun u =>
    Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun v _ => hslice_nn u j v))
  have hexists_u₀ : ∃ u₀ : Fin A_s → Bool,
      isGoodPrefix A_s L γ u₀ ∧ uErr u₀ ≤ (ε + 1 / (8 * (L : ℝ))) * pU u₀ := by
    by_contra hall; push Not at hall
    have hgood_sum : (1 - 1 / (8 * (L : ℝ))) ≤
        ∑ u : Fin A_s → Bool, if isGoodPrefix A_s L γ u then pU u else 0 := by
      have htot : (∑ u : Fin A_s → Bool, if isGoodPrefix A_s L γ u then pU u else 0) +
          (∑ u : Fin A_s → Bool, if ¬isGoodPrefix A_s L γ u then pU u else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hpU_sum]
        refine Finset.sum_congr rfl fun u _ => by by_cases h : isGoodPrefix A_s L γ u <;> simp [h]
      linarith
    have hstrict : (ε + 1 / (8 * (L : ℝ))) * (1 - 1 / (8 * (L : ℝ))) <
        ∑ u : Fin A_s → Bool, uErr u := by
      have hpos_good : 0 < ∑ u : Fin A_s → Bool, if isGoodPrefix A_s L γ u then pU u else 0 := by
        have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have : (1 / (8 * (L : ℝ))) ≤ 1 / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hlt_good : ∑ u : Fin A_s → Bool, (if isGoodPrefix A_s L γ u then (ε + 1 / (8 * (L : ℝ))) * pU u else 0) <
          ∑ u : Fin A_s → Bool, if isGoodPrefix A_s L γ u then uErr u else 0 := by
        have hne_good : ∃ u : Fin A_s → Bool, isGoodPrefix A_s L γ u := by
          by_contra hnone; push Not at hnone
          have h0 : ∑ u : Fin A_s → Bool, (if isGoodPrefix A_s L γ u then pU u else 0) = 0 :=
            Finset.sum_eq_zero fun u _ => by simp [hnone u]
          linarith
        obtain ⟨u₁, hu₁⟩ := hne_good
        exact Finset.sum_lt_sum
          (fun u _ => by
            by_cases h : isGoodPrefix A_s L γ u
            · simp only [h, ↓reduceIte]; exact (hall u h).le
            · simp [h])
          ⟨u₁, Finset.mem_univ u₁, by simp only [hu₁, ↓reduceIte]; exact hall u₁ hu₁⟩
      have hgood_le_tot : ∑ u : Fin A_s → Bool, (if isGoodPrefix A_s L γ u then uErr u else 0) ≤
          ∑ u : Fin A_s → Bool, uErr u := Finset.sum_le_sum fun u _ => by
        by_cases h : isGoodPrefix A_s L γ u <;> simp [h, huErr_nn u]
      have hε_nn : 0 ≤ ε := le_trans (Finset.sum_nonneg fun u _ => huErr_nn u) huErr_sum
      calc (ε + 1 / (8 * (L : ℝ))) * (1 - 1 / (8 * (L : ℝ)))
          ≤ (ε + 1 / (8 * (L : ℝ))) * ∑ u : Fin A_s → Bool, if isGoodPrefix A_s L γ u then pU u else 0 :=
            mul_le_mul_of_nonneg_left hgood_sum (by positivity)
        _ = ∑ u : Fin A_s → Bool, if isGoodPrefix A_s L γ u then (ε + 1 / (8 * (L : ℝ))) * pU u else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by by_cases h : isGoodPrefix A_s L γ u <;> simp [h]
        _ < ∑ u : Fin A_s → Bool, if isGoodPrefix A_s L γ u then uErr u else 0 := hlt_good
        _ ≤ ∑ u : Fin A_s → Bool, uErr u := hgood_le_tot
    have hquad : ε ≤ (ε + 1 / (8 * (L : ℝ))) * (1 - 1 / (8 * (L : ℝ))) := by
      have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have h1 : 1 / (8 * (L : ℝ)) < 1 - ε := by
        have : 1 / (8 * (L : ℝ)) ≤ 1 / (L : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hLpos]; linarith
        linarith
      nlinarith [show (0 : ℝ) < 1 / (8 * (L : ℝ)) by positivity]
    linarith
  obtain ⟨u₀, hu₀_good, hu₀_err⟩ := hexists_u₀
  -- Stage 2: Bayes posterior `postJ` on `Fin k` given `u₀` has `TV(postJ, unif) ≤ 1 / (8 * L)`.
  obtain ⟨hb_u₀, hrat_u₀⟩ := coreShell_posterior_ratio_le hL hn hact hM hA_lo hB_lo u₀ hu₀_good
  set a₀ := hammingWeight u₀
  have ha₀ : hammingWeight u₀ = a₀ := rfl
  have hfib_card : ∀ j : Fin k,
      (Finset.univ.filter fun v : Fin B_s → Bool => hammingWeight u₀ + hammingWeight v = K j).card =
        B_s.choose (K j - a₀) := by
    intro j
    rw [← card_hammingWeight_eq_choose B_s (K j - a₀)]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have haK : hammingWeight u₀ ≤ shellTarget n n' j.val := (hb_u₀ j).1
    dsimp only [a₀, K]; omega
  have hW_eq : ∀ j : Fin k, W u₀ j =
      (k : ℝ)⁻¹ * ((B_s.choose (K j - a₀) : ℝ) / (M.choose (K j) : ℝ)) := fun j => by
    dsimp only [W]; rw [hfib_card j, div_eq_mul_inv]
  have hW_pos : ∀ j : Fin k, 0 < W u₀ j := fun j => by
    rw [hW_eq j]
    have h1 : (0 : ℝ) < (B_s.choose (K j - a₀) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hb_u₀ j).2)
    have h2 : (0 : ℝ) < (M.choose (K j) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hK_le_M j))
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    exact mul_pos (inv_pos.mpr hkpos) (div_pos h1 h2)
  have hpU_pos : 0 < pU u₀ := by
    dsimp only [pU]
    exact Finset.sum_pos (fun j _ => hW_pos j) ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
  let postJ : ProbDist (Fin k) :=
    { p := fun j => W u₀ j / pU u₀
      nonneg := fun j => div_nonneg (hW_pos j).le hpU_pos.le
      sum_one := by rw [← Finset.sum_div]; exact div_self hpU_pos.ne' }
  have hpost_tv : tvDist postJ.p (unifProbDist (Fin k)).p ≤ 1 / (8 * (L : ℝ)) := by
    refine tvDist_unif_of_ratio_le postJ (div_nonneg zero_le_one (mul_nonneg (by norm_num) hLpos.le)) fun j₁ j₂ => ?_
    dsimp only [postJ]
    rw [hW_eq j₁, hW_eq j₂]
    have hr := hrat_u₀ j₁ j₂
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    calc (k : ℝ)⁻¹ * ((B_s.choose (K j₁ - a₀) : ℝ) / (M.choose (K j₁) : ℝ)) / pU u₀
        = ((k : ℝ)⁻¹ / pU u₀) * ((B_s.choose (K j₁ - a₀) : ℝ) / (M.choose (K j₁) : ℝ)) := by ring
      _ ≤ ((k : ℝ)⁻¹ / pU u₀) * ((1 + 1 / (8 * (L : ℝ))) *
            ((B_s.choose (K j₂ - a₀) : ℝ) / (M.choose (K j₂) : ℝ))) :=
          mul_le_mul_of_nonneg_left hr (div_nonneg (inv_nonneg.mpr hkpos.le) hpU_pos.le)
      _ = (1 + 1 / (8 * (L : ℝ))) *
            ((k : ℝ)⁻¹ * ((B_s.choose (K j₂ - a₀) : ℝ) / (M.choose (K j₂) : ℝ)) / pU u₀) := by ring
  -- Average error over `v ∼ unifWeightDist B_s (K j - a₀)` for each `j`, then replace `postJ` by `unif`.
  let avgJ (j : Fin k) : ℝ :=
    expect (unifWeightDist B_s (K j - a₀) (hb_u₀ j).2) (fun v => sliceErr u₀ j v.1)
  have havgJ_01 : ∀ j : Fin k, 0 ≤ avgJ j ∧ avgJ j ≤ 1 := fun j => by
    dsimp only [avgJ]; unfold expect; constructor
    · exact Finset.sum_nonneg fun v _ => mul_nonneg ((unifWeightDist _ _ _).nonneg v) (hslice_nn u₀ j v.1)
    · calc ∑ v : WeightVec B_s (K j - a₀), (unifWeightDist _ _ _).p v * sliceErr u₀ j v.1
          ≤ ∑ v : WeightVec B_s (K j - a₀), (unifWeightDist _ _ _).p v * 1 :=
            Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hslice_le1 u₀ j v.1) ((unifWeightDist _ _ _).nonneg v)
        _ = 1 := by simp [(unifWeightDist _ _ _).sum_one]
  have huErr_eq_post : expect postJ avgJ = uErr u₀ / pU u₀ := by
    unfold expect; dsimp only [postJ, uErr]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch_pos : (0 : ℝ) < (B_s.choose (K j - a₀) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hb_u₀ j).2)
    have hsum_v : ∑ v : WeightVec B_s (K j - a₀), (B_s.choose (K j - a₀) : ℝ)⁻¹ * sliceErr u₀ j v.1 =
        (B_s.choose (K j - a₀) : ℝ)⁻¹ *
          ∑ v ∈ Finset.univ.filter (fun v : Fin B_s → Bool => hammingWeight u₀ + hammingWeight v = K j),
            sliceErr u₀ j v := by
      rw [← Finset.mul_sum]; congr 1
      rw [← Finset.sum_subtype (Finset.univ.filter fun v : Fin B_s → Bool => hammingWeight v = K j - a₀)
        (fun _ => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
        (fun v => sliceErr u₀ j v)]
      congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have haK : hammingWeight u₀ ≤ shellTarget n n' j.val := (hb_u₀ j).1
      dsimp only [a₀, K]; omega
    dsimp only [avgJ]; unfold expect unifWeightDist; dsimp only
    rw [hsum_v, hW_eq j]
    field_simp [hch_pos.ne', hpU_pos.ne']
  have hunif_err : ∑ j : Fin k, (k : ℝ)⁻¹ * avgJ j ≤ ε + 1 / (4 * (L : ℝ)) := by
    have hpost_le : expect postJ avgJ ≤ ε + 1 / (8 * (L : ℝ)) := by
      rw [huErr_eq_post, div_le_iff₀ hpU_pos]; exact hu₀_err
    have htv_diff : ∑ j : Fin k, (k : ℝ)⁻¹ * avgJ j - expect postJ avgJ ≤ 1 / (8 * (L : ℝ)) := by
      have hrew : ∑ j : Fin k, (k : ℝ)⁻¹ * avgJ j - expect postJ avgJ =
          ∑ j : Fin k, ((unifProbDist (Fin k)).p j - postJ.p j) * avgJ j := by
        unfold expect unifProbDist; dsimp only; rw [Fintype.card_fin, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      calc _ ≤ tvDist (unifProbDist (Fin k)).p postJ.p :=
            sum_mul_sub_le_tvDist (probDist_isDist _) (probDist_isDist _) avgJ
              (fun j => (havgJ_01 j).1) (fun j => (havgJ_01 j).2)
        _ = tvDist postJ.p (unifProbDist (Fin k)).p := tvDist_comm _ _
        _ ≤ 1 / (8 * (L : ℝ)) := hpost_tv
    have h84 : 1 / (8 * (L : ℝ)) + 1 / (8 * (L : ℝ)) = 1 / (4 * (L : ℝ)) := by ring
    linarith
  -- Fix Bob's deterministic shell table `gB : Fin k → (Fin B_s → Bool)` via `funTableProbDist`.
  let μB : ProbDist (Fin k → Fin B_s → Bool) :=
    funTableProbDist (fun j => mapProbDist Subtype.val (unifWeightDist B_s (K j - a₀) (hb_u₀ j).2))
  have hexpect_table : expect μB (fun gB => ∑ j : Fin k, (k : ℝ)⁻¹ * sliceErr u₀ j (gB j)) =
      ∑ j : Fin k, (k : ℝ)⁻¹ * avgJ j := by
    have hswap : expect μB (fun gB => ∑ j : Fin k, (k : ℝ)⁻¹ * sliceErr u₀ j (gB j)) =
        ∑ j : Fin k, (k : ℝ)⁻¹ * expect μB (fun gB => sliceErr u₀ j (gB j)) := by
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun gB _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [expect_funTableProbDist_eval]; unfold expect mapProbDist; dsimp only [avgJ]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single w.1]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  obtain ⟨gB₀, hgB₀⟩ := exists_le_of_weighted_sum_le (probDist_isDist μB)
    (show ∑ gB : Fin k → Fin B_s → Bool, μB.p gB * (∑ j : Fin k, (k : ℝ)⁻¹ * sliceErr u₀ j (gB j)) ≤
        ε + 1 / (4 * (L : ℝ)) by unfold expect at hexpect_table; rw [hexpect_table]; exact hunif_err)
  let π_block : RoundCommProtocol (Fin k → X) ((Fin k → Y) × Fin k) Bool .alice (m₁ :: ms) :=
    comapRoundComm (fun xs => (u₀, xs)) (fun yj => (gB₀ yj.2, yj.1)) π
  have hblock_err : π_block.distErr (blockGameFn f k) (blockGameDist D k) ≤ ε + 1 / (4 * (L : ℝ)) := by
    have heq : π_block.distErr (blockGameFn f k) (blockGameDist D k) =
        ∑ j : Fin k, (k : ℝ)⁻¹ * sliceErr u₀ j (gB₀ j) := by
      unfold RoundCommProtocol.distErr expect blockGameDist blockGameFn; dsimp only [sliceErr]
      rw [Fintype.sum_prod_type]
      calc ∑ xs : Fin k → X, ∑ yj : (Fin k → Y) × Fin k, _
          = ∑ xs : Fin k → X, ∑ ys : Fin k → Y, ∑ j : Fin k,
              (∏ t : Fin k, D.p (xs t, ys t)) * (k : ℝ)⁻¹ *
                (if π.eval (u₀, xs) (gB₀ j, ys) = f (xs j) (ys j) then 0 else 1) :=
            Finset.sum_congr rfl fun xs _ => by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun ys _ => Finset.sum_congr rfl fun j _ => by rw [comapRoundComm_eval]
        _ = ∑ xs : Fin k → X, ∑ j : Fin k, ∑ ys : Fin k → Y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin k, ∑ xs : Fin k → X, ∑ ys : Fin k → Y, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xs _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ys _ => by ring
    rw [heq]; exact hgB₀
  obtain ⟨π', hπ'⟩ := lemma1_round_elim_alice f D k m₁ ms hlast π_block
    (δ := 1 / (4 * (L : ℝ))) (by positivity) (branchFactor_round_elim_cond hL hm₁) hblock_err
  have h41 : 1 / (4 * (L : ℝ)) + 1 / (4 * (L : ℝ)) ≤ 1 / (L : ℝ) := by
    have hL1 : 0 < 1 / (L : ℝ) := by positivity
    have hring : 1 / (4 * (L : ℝ)) + 1 / (4 * (L : ℝ)) = (1 / 2) * (1 / (L : ℝ)) := by ring
    linarith
  exact ⟨π', by linarith⟩

/-- **BLP15 Lemma 3 (Bob-First Core–Shell Message Elimination, Arbitrary Nice Shell Split):**
Symmetric dual of `lemma3_coreShell_alice` via `RoundCommProtocol.swap`. -/
theorem lemma3_coreShell_bob {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {m L n A_s B_s m₁ : Nat} {ms : List Nat}
    (hL : 4 ≤ L) (hn : 2 ∣ n) (hnL : n ≤ 2 ^ L) (hact : stepBound m L ≤ Nat.sqrt n)
    (hM : A_s + B_s = shellSize m L n)
    (hA_lo : shellSize m L n / 3 ≤ A_s) (hB_lo : shellSize m L n / 3 ≤ B_s)
    (hm₁ : m₁ ≤ m) (hlast : ∀ hne : ms ≠ [], 1 ≤ ms.getLast hne)
    (f : X → Y → Bool) (D : ProbDist (X × Y))
    (π : RoundCommProtocol ((Fin A_s → Bool) × (Fin (branchFactor m L) → X))
      ((Fin B_s → Bool) × (Fin (branchFactor m L) → Y)) Bool .bob (m₁ :: ms))
    {ε : ℝ}
    (hπ : π.distErr (coreShellGameFn n (branchFactor m L) (nextSize m L n) A_s B_s f)
      (coreShellGameDist n (branchFactor m L) (nextSize m L n) A_s B_s
        hn (nextSize_even m L n) (nextSize_ge_two hL hact)
        (coreSize_le_small_frac hL).2 hM D) ≤ ε) :
    ∃ π' : RoundCommProtocol X Y Bool .alice ms, π'.distErr f D ≤ ε + 1 / (L : ℝ) := by
  have hM' : B_s + A_s = shellSize m L n := by omega
  let πs : RoundCommProtocol ((Fin B_s → Bool) × (Fin (branchFactor m L) → Y))
      ((Fin A_s → Bool) × (Fin (branchFactor m L) → X)) Bool .alice (m₁ :: ms) := π.swap
  have hswap_err : πs.distErr (coreShellGameFn n (branchFactor m L) (nextSize m L n) B_s A_s (fun y x => f x y))
      (coreShellGameDist n (branchFactor m L) (nextSize m L n) B_s A_s
        hn (nextSize_even m L n) (nextSize_ge_two hL hact)
        (coreSize_le_small_frac hL).2 hM' (swapProbDist D)) =
      π.distErr (coreShellGameFn n (branchFactor m L) (nextSize m L n) A_s B_s f)
        (coreShellGameDist n (branchFactor m L) (nextSize m L n) A_s B_s
          hn (nextSize_even m L n) (nextSize_ge_two hL hact)
          (coreSize_le_small_frac hL).2 hM D) := by
    unfold RoundCommProtocol.distErr expect coreShellGameDist coreShellGameFn swapProbDist
    dsimp only
    let e := Equiv.prodComm ((Fin B_s → Bool) × (Fin (branchFactor m L) → Y))
      ((Fin A_s → Bool) × (Fin (branchFactor m L) → X))
    refine Fintype.sum_equiv e _ _ fun ⟨by_, ax⟩ => ?_
    simp only [e, Equiv.prodComm, Equiv.coe_fn_mk, Prod.swap]
    have hev : πs.eval by_ ax = π.eval ax by_ := π.swap_eval ax by_
    rw [hev, Nat.add_comm (hammingWeight by_.1), Nat.add_comm B_s A_s]
  obtain ⟨π', hπ'⟩ := lemma3_coreShell_alice hL hn hnL hact hM' hB_lo hA_lo hm₁ hlast
    (fun y x => f x y) (swapProbDist D) πs (hswap_err ▸ hπ)
  let π's : RoundCommProtocol X Y Bool .alice ms := π'.swap
  refine ⟨π's, ?_⟩
  have hback : π's.distErr f D = π'.distErr (fun y x => f x y) (swapProbDist D) := by
    unfold RoundCommProtocol.distErr expect swapProbDist; dsimp only
    refine Fintype.sum_equiv (Equiv.prodComm X Y) _ _ fun ⟨x, y⟩ => ?_
    simp only [Equiv.prodComm, Equiv.coe_fn_mk, Prod.swap]
    rw [show π's.eval x y = π'.eval y x from π'.swap_eval y x]; rfl
  rw [hback]; exact hπ'

/-- Recursive input half-type `HardHalf m L d n` for depth-`d` instances of BLP15's hard distribution
`D^n_{m, n₀}` with balanced 50/50 shell splits at every level. -/
abbrev HardHalf (m L : Nat) : Nat → Nat → Type
  | 0, n => Fin (n / 2) → Bool
  | d + 1, n => (Fin (shellSize m L n / 2) → Bool) ×
      (Fin (branchFactor m L) → HardHalf m L d (nextSize m L n))

-- `Fintype` instance for `HardHalf m L d n`.
noncomputable instance instFintypeHardHalf (m L : Nat) : ∀ d n, Fintype (HardHalf m L d n)
  | 0, n => by unfold HardHalf; infer_instance
  | d + 1, n => by unfold HardHalf; haveI := instFintypeHardHalf m L d (nextSize m L n); infer_instance

/-- `DecidableEq` instance for `HardHalf m L d n`. -/
instance instDecidableEqHardHalf (m L : Nat) : ∀ d n, DecidableEq (HardHalf m L d n)
  | 0, n => by unfold HardHalf; infer_instance
  | d + 1, n => by unfold HardHalf; haveI := instDecidableEqHardHalf m L d (nextSize m L n); infer_instance

/-- `Nonempty` instance for `HardHalf m L d n`. -/
instance instNonemptyHardHalf (m L : Nat) : ∀ d n, Nonempty (HardHalf m L d n)
  | 0, _n => ⟨fun _ => false⟩
  | d + 1, n => letI := instNonemptyHardHalf m L d (nextSize m L n); ⟨(fun _ => false, fun _ => Classical.arbitrary _)⟩

/-- Recursive target bit `hardMedianBit m L d n` on `HardHalf m L d n`: at `d = 0` it outputs
Alice's `(n / 2 - 1)`-th consecutive-pair LSB; at `d + 1` it delegates via `coreShellGameFn`. -/
def hardMedianBit (m L : Nat) : ∀ d n, HardHalf m L d n → HardHalf m L d n → Bool
  | 0, n, x, _ => if h : 0 < n / 2 then x ⟨n / 2 - 1, by omega⟩ else false
  | d + 1, n, x, y =>
      coreShellGameFn n (branchFactor m L) (nextSize m L n)
        (shellSize m L n / 2) (shellSize m L n / 2)
        (hardMedianBit m L d (nextSize m L n)) x y

/-- Recursive hard distribution `hardDist m L d n` (`D^n_{m, n₀}` at depth `d`): uniform i.i.d.
consecutive-pair coin flips at `d = 0`, and `coreShellGameDist` at `d + 1`. -/
noncomputable def hardDist (m L : Nat) (hL : 4 ≤ L) :
    ∀ (d n : Nat), (∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n)) →
      2 ∣ n → ProbDist (HardHalf m L d n × HardHalf m L d n)
  | 0, n, _, _ => unifProbDist (HardHalf m L 0 n × HardHalf m L 0 n)
  | d + 1, n, hact, hn =>
      have h0 : stepBound m L ≤ Nat.sqrt n := hact 0 (Nat.zero_lt_succ d)
      have hsub : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r (nextSize m L n)) :=
        fun r hr => hact (r + 1) (Nat.succ_lt_succ hr)
      have hM : shellSize m L n / 2 + shellSize m L n / 2 = shellSize m L n := by
        rcases shellSize_even m L n hn with ⟨q, hq⟩; omega
      coreShellGameDist n (branchFactor m L) (nextSize m L n)
        (shellSize m L n / 2) (shellSize m L n / 2)
        hn (nextSize_even m L n) (nextSize_ge_two hL h0)
        (coreSize_le_small_frac hL).2 hM
        (hardDist m L hL d (nextSize m L n) hsub (nextSize_even m L n))

/-- Base-case exact error `1 / 2`: any `0`-message protocol (`ms = []`) for `hardMedianBit m L 0 n`
under `hardDist m L hL 0 n` (even `n ≥ 2`) has distributional error literally equal to `1 / 2`. -/
theorem baseCase_zeroMsg_err_eq_half {m L n : Nat} (hL : 4 ≤ L) (hn : 2 ∣ n) (hnpos : 2 ≤ n)
    (hact : ∀ r < 0, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n))
    (s : Speaker) (out : Bool) :
    (RoundCommProtocol.leaf s out).distErr (hardMedianBit m L 0 n)
      (hardDist m L hL 0 n hact hn) = 1 / 2 := by
  have hpos : 0 < n / 2 := by omega
  let idx : Fin (n / 2) := ⟨n / 2 - 1, by omega⟩
  let flip : (HardHalf m L 0 n × HardHalf m L 0 n) ≃ (HardHalf m L 0 n × HardHalf m L 0 n) :=
    { toFun := fun xy => (fun i => if i = idx then !xy.1 i else xy.1 i, xy.2)
      invFun := fun xy => (fun i => if i = idx then !xy.1 i else xy.1 i, xy.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext (funext fun i => by by_cases h : i = idx <;> simp [h]) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (funext fun i => by by_cases h : i = idx <;> simp [h]) rfl }
  have hsum_eq : (RoundCommProtocol.leaf s out).distErr (hardMedianBit m L 0 n)
        (hardDist m L hL 0 n hact hn) +
      (RoundCommProtocol.leaf s out).distErr (hardMedianBit m L 0 n)
        (hardDist m L hL 0 n hact hn) = 1 := by
    unfold RoundCommProtocol.distErr expect hardDist unifProbDist RoundCommProtocol.eval; dsimp only
    conv_rhs => rw [← (unifProbDist (HardHalf m L 0 n × HardHalf m L 0 n)).sum_one]
    unfold unifProbDist; dsimp only
    let w : ℝ := (Fintype.card (HardHalf m L 0 n × HardHalf m L 0 n) : ℝ)⁻¹
    calc (∑ p : HardHalf m L 0 n × HardHalf m L 0 n, w * (if out = hardMedianBit m L 0 n p.1 p.2 then (0 : ℝ) else 1)) +
          (∑ p : HardHalf m L 0 n × HardHalf m L 0 n, w * (if out = hardMedianBit m L 0 n p.1 p.2 then (0 : ℝ) else 1))
        = (∑ p, w * (if out = hardMedianBit m L 0 n (flip p).1 (flip p).2 then (0 : ℝ) else 1)) + (∑ p, _) :=
          congrArg (· + _) (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
      _ = ∑ p, (w * (if out = hardMedianBit m L 0 n (flip p).1 (flip p).2 then (0 : ℝ) else 1) +
            w * (if out = hardMedianBit m L 0 n p.1 p.2 then (0 : ℝ) else 1)) := Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl fun p _ => by
          have hcomp : (if out = hardMedianBit m L 0 n (flip p).1 (flip p).2 then (0 : ℝ) else 1) +
              (if out = hardMedianBit m L 0 n p.1 p.2 then (0 : ℝ) else 1) = 1 := by
            simp only [hardMedianBit, hpos, ↓reduceDIte, flip, Equiv.coe_fn_mk]
            have hidx : (⟨n / 2 - 1, by omega⟩ : Fin (n / 2)) = idx := rfl
            rw [hidx]; simp only [↓reduceIte]; cases p.1 idx <;> cases out <;> norm_num
          rw [← mul_add, hcomp, mul_one]
  linarith

/-- Inductive message elimination on `hardDist m L ms.length n`: any deterministic protocol `π`
with message schedule `ms` (every `m_i ≤ m`, last message `≥ 1` when `ms ≠ []`) and error `≤ ε`
under `hardDist m L hL ms.length n` satisfies `1 / 2 ≤ ε + ms.length / L`. -/
theorem theorem2_fixed_depth_err_ge {m L : Nat} (hL : 4 ≤ L) :
    ∀ (ms : List Nat) (s : Speaker) (n : Nat) (hn : 2 ∣ n), 2 ≤ n → n ≤ 2 ^ L →
      ∀ (hact : ∀ r < ms.length, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n)),
      (∀ m_i ∈ ms, m_i ≤ m) → (∀ hne : ms ≠ [], 1 ≤ ms.getLast hne) →
      ∀ (π : RoundCommProtocol (HardHalf m L ms.length n) (HardHalf m L ms.length n) Bool s ms)
      {ε : ℝ},
      π.distErr (hardMedianBit m L ms.length n) (hardDist m L hL ms.length n hact hn) ≤ ε →
      (1 / 2 : ℝ) ≤ ε + (ms.length : ℝ) / (L : ℝ)
  | [], s, n, hn, hnpos, _, hact, _, _, π, ε, hπ => by
      cases π with
      | leaf _ out =>
          have hhalf := baseCase_zeroMsg_err_eq_half hL hn hnpos hact s out
          simp only [List.length_nil, Nat.cast_zero, zero_div, add_zero] at hπ ⊢
          linarith
  | m₁ :: rest, s, n, hn, _, hnL, hact, hm, hlast, π, ε, hπ => by
      have h0 : stepBound m L ≤ Nat.sqrt n := hact 0 (Nat.zero_lt_succ rest.length)
      have hsub : ∀ r < rest.length, stepBound m L ≤ Nat.sqrt (iterNextSize m L r (nextSize m L n)) :=
        fun r hr => hact (r + 1) (Nat.succ_lt_succ hr)
      have hn' : 2 ∣ nextSize m L n := nextSize_even m L n
      have hn'pos : 2 ≤ nextSize m L n := nextSize_ge_two hL h0
      have hn'L : nextSize m L n ≤ 2 ^ L := le_trans (by
        have hk2 : 2 ≤ branchFactor m L := le_max_left 2 _
        have hc := (coreSize_le_small_frac (m := m) (L := L) (n := n) hL).2; unfold coreSize at hc
        have : nextSize m L n ≤ branchFactor m L * nextSize m L n := Nat.le_mul_of_pos_left _ (by omega)
        omega) hnL
      have hM : shellSize m L n / 2 + shellSize m L n / 2 = shellSize m L n := by
        rcases shellSize_even m L n hn with ⟨q, hq⟩; omega
      have hhalf_lo : shellSize m L n / 3 ≤ shellSize m L n / 2 := Nat.div_le_div_left (by decide) (by decide)
      have hm₁ : m₁ ≤ m := hm m₁ List.mem_cons_self
      have hm_rest : ∀ m_i ∈ rest, m_i ≤ m := fun m_i hmem => hm m_i (List.mem_cons_of_mem _ hmem)
      have hlast_rest : ∀ hne : rest ≠ [], 1 ≤ rest.getLast hne := fun hne => by
        have h := hlast (List.cons_ne_nil m₁ rest); rwa [List.getLast_cons hne] at h
      have hL_split : ((rest.length : ℝ) + 1) / (L : ℝ) = 1 / (L : ℝ) + (rest.length : ℝ) / (L : ℝ) := by ring
      cases s with
      | alice =>
          obtain ⟨π', hπ'⟩ := lemma3_coreShell_alice hL hn hnL h0 hM hhalf_lo hhalf_lo hm₁ hlast_rest
            (hardMedianBit m L rest.length (nextSize m L n))
            (hardDist m L hL rest.length (nextSize m L n) hsub hn') π hπ
          have ih := theorem2_fixed_depth_err_ge hL rest .bob (nextSize m L n) hn' hn'pos hn'L
            hsub hm_rest hlast_rest π' hπ'
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
      | bob =>
          obtain ⟨π', hπ'⟩ := lemma3_coreShell_bob hL hn hnL h0 hM hhalf_lo hhalf_lo hm₁ hlast_rest
            (hardMedianBit m L rest.length (nextSize m L n))
            (hardDist m L hL rest.length (nextSize m L n) hsub hn') π hπ
          have ih := theorem2_fixed_depth_err_ge hL rest .alice (nextSize m L n) hn' hn'pos hn'L
            hsub hm_rest hlast_rest π' hπ'
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith

/-- Combine Alice's `n / 2` inputs and Bob's `n / 2` inputs into a length-`n` input tuple. -/
def joinBalanced (n : Nat) (hn : 2 ∣ n)
    (xA xB : Fin (n / 2) → Fin (2 * n)) : Fin n → Fin (2 * n) :=
  fun i => if h : i.val < n / 2 then xA ⟨i.val, h⟩
    else xB ⟨i.val - n / 2, by rcases hn with ⟨q, rfl⟩; have := i.isLt; omega⟩

/-- Balanced-partition `MedianBit(n)` two-party communication problem on `(Fin (n/2) → Fin (2n))²`. -/
def balancedMedianBit (n : Nat) (hn : 2 ∣ n)
    (xA xB : Fin (n / 2) → Fin (2 * n)) : Bool :=
  medianBit n (joinBalanced n hn xA xB)

/-- Helper bound for core block quotient indexing: if `2 ∣ n`, `2 ∣ n'`, `2 ≤ n'`, `2 * (k * n') ≤ n`,
`(n - k * n') / 2 ≤ idx`, and `idx < n / 2`, then `(idx - (n - k * n') / 2) / (n' / 2) < k`. -/
theorem coreBlockDiv_lt {n k n' idx : Nat} (hn : 2 ∣ n) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n')
    (hγ : 2 * (k * n') ≤ n) (hlo : (n - k * n') / 2 ≤ idx) (hidx : idx < n / 2) :
    (idx - (n - k * n') / 2) / (n' / 2) < k := by
  rcases hn with ⟨qn, rfl⟩; rcases hn' with ⟨qn', rfl⟩
  have h1 : k * (2 * qn') = 2 * (k * qn') := by ring
  have hrem : idx - (2 * qn - k * (2 * qn')) / 2 < k * qn' := by omega
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * qn' / 2)]
  have : k * (2 * qn' / 2) = k * qn' := by congr 1; omega
  omega

/-- Recursive numeric value of Alice's embedding `hardEmbedA` (proof-free for fast kernel reduction). -/
def hardEmbedAVal (m L : Nat) : ∀ (d n : Nat), HardHalf m L d n → Fin (n / 2) → Nat
  | 0, _, x, i => 2 * i.val + (if x i then 1 else 0)
  | d + 1, n, x, i =>
      let M := shellSize m L n
      let n' := nextSize m L n
      let k := branchFactor m L
      if h : i.val < M / 2 then
        if x.1 ⟨i.val, h⟩ then i.val else 2 * n - 1 - i.val
      else
        let rem := i.val - M / 2
        if ht : rem / (n' / 2) < k then
          if hr : rem % (n' / 2) < n' / 2 then
            M + 2 * (rem / (n' / 2)) * n' + hardEmbedAVal m L d n' (x.2 ⟨rem / (n' / 2), ht⟩) ⟨rem % (n' / 2), hr⟩
          else 0
        else 0

/-- Recursive numeric value of Bob's embedding `hardEmbedB` (proof-free for fast kernel reduction). -/
def hardEmbedBVal (m L : Nat) : ∀ (d n : Nat), HardHalf m L d n → Fin (n / 2) → Nat
  | 0, n, y, i => 2 * (n / 2 + i.val) + (if y i then 1 else 0)
  | d + 1, n, y, i =>
      let M := shellSize m L n
      let n' := nextSize m L n
      let k := branchFactor m L
      if h : i.val < M / 2 then
        if y.1 ⟨i.val, h⟩ then M / 2 + i.val else 2 * n - 1 - (M / 2 + i.val)
      else
        let rem := i.val - M / 2
        if ht : rem / (n' / 2) < k then
          if hr : rem % (n' / 2) < n' / 2 then
            M + 2 * (rem / (n' / 2)) * n' + hardEmbedBVal m L d n' (y.2 ⟨rem / (n' / 2), ht⟩) ⟨rem % (n' / 2), hr⟩
          else 0
        else 0

/-- Upper bound `hardEmbedAVal < 2 * n` proved inductively as a `Prop` theorem. -/
theorem hardEmbedAVal_lt (m L : Nat) : ∀ (d n : Nat)
    (_hact : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n))
    (_hn : 2 ∣ n) (_hL : 4 ≤ L) (x : HardHalf m L d n) (i : Fin (n / 2)),
    hardEmbedAVal m L d n x i < 2 * n
  | 0, n, _, hn, _, x, i => by
      dsimp only [hardEmbedAVal]; rcases hn with ⟨q, rfl⟩; have := i.isLt; cases x i <;> simp <;> omega
  | d + 1, n, hact, _hn, hL, x, i => by
      dsimp only [hardEmbedAVal]
      have hsub : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r (nextSize m L n)) :=
        fun r hr => hact (r + 1) (Nat.succ_lt_succ hr)
      have hγ : 2 * (branchFactor m L * nextSize m L n) ≤ n := (coreSize_le_small_frac hL).2
      have hM_def : shellSize m L n = n - branchFactor m L * nextSize m L n := rfl
      by_cases h : i.val < shellSize m L n / 2
      · simp only [h, ↓reduceDIte]; cases x.1 ⟨i.val, h⟩ <;> simp <;> omega
      · simp only [h, ↓reduceDIte]
        by_cases ht : (i.val - shellSize m L n / 2) / (nextSize m L n / 2) < branchFactor m L
        · by_cases hr : (i.val - shellSize m L n / 2) % (nextSize m L n / 2) < nextSize m L n / 2
          · simp only [ht, hr, ↓reduceDIte]
            have hv := hardEmbedAVal_lt m L d (nextSize m L n) hsub (nextSize_even m L n) hL (x.2 ⟨_, ht⟩) ⟨_, hr⟩
            have htb : 2 * (((i.val - shellSize m L n / 2) / (nextSize m L n / 2) + 1) * nextSize m L n) ≤
                2 * (branchFactor m L * nextSize m L n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht)
            have hte : 2 * ((i.val - shellSize m L n / 2) / (nextSize m L n / 2)) * nextSize m L n +
                2 * nextSize m L n = 2 * (((i.val - shellSize m L n / 2) / (nextSize m L n / 2) + 1) *
                nextSize m L n) := by ring
            omega
          · simp only [ht, hr, ↓reduceDIte]; have := i.isLt; omega
        · simp only [ht, ↓reduceDIte]; have := i.isLt; omega

/-- Upper bound `hardEmbedBVal < 2 * n` proved inductively as a `Prop` theorem. -/
theorem hardEmbedBVal_lt (m L : Nat) : ∀ (d n : Nat)
    (_hact : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n))
    (_hn : 2 ∣ n) (_hL : 4 ≤ L) (y : HardHalf m L d n) (i : Fin (n / 2)),
    hardEmbedBVal m L d n y i < 2 * n
  | 0, n, _, hn, _, y, i => by
      dsimp only [hardEmbedBVal]; rcases hn with ⟨q, rfl⟩; have := i.isLt; cases y i <;> simp <;> omega
  | d + 1, n, hact, _hn, hL, y, i => by
      dsimp only [hardEmbedBVal]
      have hsub : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r (nextSize m L n)) :=
        fun r hr => hact (r + 1) (Nat.succ_lt_succ hr)
      have hγ : 2 * (branchFactor m L * nextSize m L n) ≤ n := (coreSize_le_small_frac hL).2
      have hM_def : shellSize m L n = n - branchFactor m L * nextSize m L n := rfl
      by_cases h : i.val < shellSize m L n / 2
      · simp only [h, ↓reduceDIte]; cases y.1 ⟨i.val, h⟩ <;> simp <;> omega
      · simp only [h, ↓reduceDIte]
        by_cases ht : (i.val - shellSize m L n / 2) / (nextSize m L n / 2) < branchFactor m L
        · by_cases hr : (i.val - shellSize m L n / 2) % (nextSize m L n / 2) < nextSize m L n / 2
          · simp only [ht, hr, ↓reduceDIte]
            have hv := hardEmbedBVal_lt m L d (nextSize m L n) hsub (nextSize_even m L n) hL (y.2 ⟨_, ht⟩) ⟨_, hr⟩
            have htb : 2 * (((i.val - shellSize m L n / 2) / (nextSize m L n / 2) + 1) * nextSize m L n) ≤
                2 * (branchFactor m L * nextSize m L n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht)
            have hte : 2 * ((i.val - shellSize m L n / 2) / (nextSize m L n / 2)) * nextSize m L n +
                2 * nextSize m L n = 2 * (((i.val - shellSize m L n / 2) / (nextSize m L n / 2) + 1) *
                nextSize m L n) := by ring
            omega
          · simp only [ht, hr, ↓reduceDIte]; have := i.isLt; omega
        · simp only [ht, ↓reduceDIte]; have := i.isLt; omega

/-- Recursive deterministic Alice embedding `hardEmbedA : HardHalf m L d n → (Fin (n/2) → Fin (2n))`. -/
def hardEmbedA (m L d n : Nat) (hact : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n))
    (hn : 2 ∣ n) (hL : 4 ≤ L) (x : HardHalf m L d n) (i : Fin (n / 2)) : Fin (2 * n) :=
  ⟨hardEmbedAVal m L d n x i, hardEmbedAVal_lt m L d n hact hn hL x i⟩

/-- Recursive deterministic Bob embedding `hardEmbedB : HardHalf m L d n → (Fin (n/2) → Fin (2n))`. -/
def hardEmbedB (m L d n : Nat) (hact : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n))
    (hn : 2 ∣ n) (hL : 4 ≤ L) (y : HardHalf m L d n) (i : Fin (n / 2)) : Fin (2 * n) :=
  ⟨hardEmbedBVal m L d n y i, hardEmbedBVal_lt m L d n hact hn hL y i⟩

/-- Every pair `(x, y)` of `HardHalf m L d n` embeds into a **strictly distinct** (`Injective`)
input tuple `Fin n → Fin (2 * n)`. -/
theorem hardEmbed_injective (m L : Nat) : ∀ (d n : Nat)
    (hact : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n))
    (hn : 2 ∣ n) (hL : 4 ≤ L) (x y : HardHalf m L d n),
    Function.Injective (joinBalanced n hn (hardEmbedA m L d n hact hn hL x)
      (hardEmbedB m L d n hact hn hL y))
  | 0, n, _, hn, _, x, y, i₁, i₂, heq => by
      have hval := congrArg Fin.val heq
      dsimp only [joinBalanced, hardEmbedA, hardEmbedB, hardEmbedAVal, hardEmbedBVal] at hval
      by_cases h1 : i₁.val < n / 2 <;> by_cases h2 : i₂.val < n / 2
      · simp only [h1, h2, ↓reduceDIte] at hval
        apply Fin.ext
        cases hx1 : x ⟨i₁.val, h1⟩ <;> cases hx2 : x ⟨i₂.val, h2⟩ <;>
          simp only [hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hval <;> omega
      · simp only [h1, h2, ↓reduceDIte] at hval
        cases hx1 : x ⟨i₁.val, h1⟩ <;>
          cases hy2 : y ⟨i₂.val - n / 2, by rcases hn with ⟨q, rfl⟩; have := i₂.isLt; omega⟩ <;>
          simp only [hx1, hy2, Bool.false_eq_true, ↓reduceIte] at hval <;> omega
      · simp only [h1, h2, ↓reduceDIte] at hval
        cases hy1 : y ⟨i₁.val - n / 2, by rcases hn with ⟨q, rfl⟩; have := i₁.isLt; omega⟩ <;>
          cases hx2 : x ⟨i₂.val, h2⟩ <;>
          simp only [hy1, hx2, Bool.false_eq_true, ↓reduceIte] at hval <;> omega
      · simp only [h1, h2, ↓reduceDIte] at hval
        apply Fin.ext
        cases hy1 : y ⟨i₁.val - n / 2, by rcases hn with ⟨q, rfl⟩; have := i₁.isLt; omega⟩ <;>
          cases hy2 : y ⟨i₂.val - n / 2, by rcases hn with ⟨q, rfl⟩; have := i₂.isLt; omega⟩ <;>
          simp only [hy1, hy2, Bool.false_eq_true, ↓reduceIte] at hval <;> omega
  | d + 1, n, hact, hn, hL, x, y, i₁, i₂, heq => by
      have h0 : stepBound m L ≤ Nat.sqrt n := hact 0 (Nat.zero_lt_succ d)
      have hsub : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r (nextSize m L n)) :=
        fun r hr => hact (r + 1) (Nat.succ_lt_succ hr)
      have hn' : 2 ∣ nextSize m L n := nextSize_even m L n
      have hn'pos : 2 ≤ nextSize m L n := nextSize_ge_two hL h0
      have hγ : 2 * (branchFactor m L * nextSize m L n) ≤ n := (coreSize_le_small_frac hL).2
      have hM_ev : 2 ∣ shellSize m L n := shellSize_even m L n hn
      let M := shellSize m L n; let n' := nextSize m L n; let k := branchFactor m L
      have hM_def : M = n - k * n' := rfl
      let xFull := joinBalanced n hn (hardEmbedA m L (d + 1) n hact hn hL x) (hardEmbedB m L (d + 1) n hact hn hL y)
      have hval := congrArg Fin.val heq
      dsimp only [joinBalanced, hardEmbedA, hardEmbedB, hardEmbedAVal, hardEmbedBVal] at hval
      have hband : ∀ (i : Fin n),
          (∃ hi : i.val < n / 2, i.val < M / 2 ∧
            ((xFull i).val < M / 2 ∨ 2 * n - M / 2 ≤ (xFull i).val)) ∨
          (∃ hi : ¬(i.val < n / 2), i.val - n / 2 < M / 2 ∧
            ((M / 2 ≤ (xFull i).val ∧ (xFull i).val < M) ∨
             (n + k * n' ≤ (xFull i).val ∧ (xFull i).val < 2 * n - M / 2))) ∨
          (M ≤ (xFull i).val ∧ (xFull i).val < n + k * n') := by
        intro i
        by_cases hi : i.val < n / 2
        · by_cases hs : i.val < shellSize m L n / 2
          · left; refine ⟨hi, hs, ?_⟩
            dsimp only [xFull, joinBalanced, hardEmbedA, hardEmbedAVal, M]
            simp only [hi, hs, ↓reduceDIte]; have ⟨qM, hqM⟩ := hM_ev
            cases x.1 ⟨i.val, hs⟩ <;> simp <;> omega
          · right; right
            dsimp only [xFull, joinBalanced, hardEmbedA, hardEmbedAVal, M, n', k]
            simp only [hi, hs, ↓reduceDIte]
            let rem := i.val - shellSize m L n / 2
            have ht_lt : rem / (nextSize m L n / 2) < branchFactor m L :=
              coreBlockDiv_lt hn hn' hn'pos hγ (by exact Nat.le_of_not_lt hs) hi
            have hr_lt : rem % (nextSize m L n / 2) < nextSize m L n / 2 := Nat.mod_lt _ (by omega)
            simp only [rem, ht_lt, hr_lt, ↓reduceDIte]
            have hv_lt : hardEmbedAVal m L d (nextSize m L n) (x.2 ⟨rem / (nextSize m L n / 2), ht_lt⟩)
                ⟨rem % (nextSize m L n / 2), hr_lt⟩ < 2 * nextSize m L n :=
              hardEmbedAVal_lt m L d (nextSize m L n) hsub hn' hL _ _
            have htb : (rem / (nextSize m L n / 2) + 1) * nextSize m L n ≤ branchFactor m L * nextSize m L n :=
              Nat.mul_le_mul_right (nextSize m L n) ht_lt
            have hte : 2 * (rem / (nextSize m L n / 2)) * nextSize m L n + 2 * nextSize m L n =
                2 * ((rem / (nextSize m L n / 2) + 1) * nextSize m L n) := by ring
            have hM_s : shellSize m L n = n - branchFactor m L * nextSize m L n := rfl
            dsimp only [rem] at hv_lt htb hte; omega
        · by_cases hs : i.val - n / 2 < shellSize m L n / 2
          · right; left; refine ⟨hi, hs, ?_⟩
            dsimp only [xFull, joinBalanced, hardEmbedB, hardEmbedBVal, M, n', k]
            simp only [hi, hs, ↓reduceDIte]; have ⟨qM, hqM⟩ := hM_ev
            have hM_s : shellSize m L n = n - branchFactor m L * nextSize m L n := rfl
            cases y.1 ⟨i.val - n / 2, hs⟩ <;> simp <;> omega
          · right; right
            dsimp only [xFull, joinBalanced, hardEmbedB, hardEmbedBVal, M, n', k]
            simp only [hi, hs, ↓reduceDIte]
            let rem := i.val - n / 2 - shellSize m L n / 2
            have hsub_lt : i.val - n / 2 < n / 2 := by have ⟨qn, hqn⟩ := hn; have := i.isLt; omega
            have ht_lt : rem / (nextSize m L n / 2) < branchFactor m L :=
              coreBlockDiv_lt hn hn' hn'pos hγ (by exact Nat.le_of_not_lt hs) hsub_lt
            have hr_lt : rem % (nextSize m L n / 2) < nextSize m L n / 2 := Nat.mod_lt _ (by omega)
            simp only [rem, ht_lt, hr_lt, ↓reduceDIte]
            have hv_lt : hardEmbedBVal m L d (nextSize m L n) (y.2 ⟨rem / (nextSize m L n / 2), ht_lt⟩)
                ⟨rem % (nextSize m L n / 2), hr_lt⟩ < 2 * nextSize m L n :=
              hardEmbedBVal_lt m L d (nextSize m L n) hsub hn' hL _ _
            have htb : (rem / (nextSize m L n / 2) + 1) * nextSize m L n ≤ branchFactor m L * nextSize m L n :=
              Nat.mul_le_mul_right (nextSize m L n) ht_lt
            have hte : 2 * (rem / (nextSize m L n / 2)) * nextSize m L n + 2 * nextSize m L n =
                2 * ((rem / (nextSize m L n / 2) + 1) * nextSize m L n) := by ring
            have hM_s : shellSize m L n = n - branchFactor m L * nextSize m L n := rfl
            dsimp only [rem] at hv_lt htb hte; omega
      have hb1 := hband i₁; have hb2 := hband i₂
      have heq' : xFull i₁ = xFull i₂ := heq
      rw [heq'] at hb1
      have ⟨qM, hqM⟩ := hM_ev
      rcases hb1 with ⟨hi1, hs1, hr1⟩ | ⟨hi1, hs1, hr1⟩ | ⟨hc1_lo, hc1_hi⟩ <;>
        rcases hb2 with ⟨hi2, hs2, hr2⟩ | ⟨hi2, hs2, hr2⟩ | ⟨hc2_lo, hc2_hi⟩
      · clear hband hr1 hr2
        have hs1' : i₁.val < shellSize m L n / 2 := hs1; have hs2' : i₂.val < shellSize m L n / 2 := hs2
        simp only [hi1, hi2, hs1', hs2', ↓reduceDIte] at hval; apply Fin.ext
        cases hx1 : x.1 ⟨i₁.val, hs1'⟩ <;> cases hx2 : x.1 ⟨i₂.val, hs2'⟩ <;>
          simp only [hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hval <;> omega
      · omega
      · omega
      · omega
      · clear hband hr1 hr2
        have hs1' : i₁.val - n / 2 < shellSize m L n / 2 := hs1
        have hs2' : i₂.val - n / 2 < shellSize m L n / 2 := hs2
        simp only [hi1, hi2, hs1', hs2', ↓reduceDIte] at hval; apply Fin.ext
        cases hy1 : y.1 ⟨i₁.val - n / 2, hs1'⟩ <;> cases hy2 : y.1 ⟨i₂.val - n / 2, hs2'⟩ <;>
          simp only [hy1, hy2, Bool.false_eq_true, ↓reduceIte] at hval <;> omega
      · omega
      · omega
      · omega
      · have hcore_not_shell : ∀ (i : Fin n), M ≤ (xFull i).val → (xFull i).val < n + k * n' →
            (if h : i.val < n / 2 then ¬(i.val < shellSize m L n / 2) else ¬(i.val - n / 2 < shellSize m L n / 2)) := by
          intro i hlo hhi
          have hM_s : shellSize m L n = n - branchFactor m L * nextSize m L n := rfl
          dsimp only [xFull, joinBalanced, hardEmbedA, hardEmbedB, hardEmbedAVal, hardEmbedBVal, M, n', k] at hlo hhi
          by_cases hi : i.val < n / 2
          · simp only [hi, ↓reduceDIte] at hlo hhi ⊢
            intro hs; simp only [hs, ↓reduceDIte] at hlo hhi
            cases hx : x.1 ⟨i.val, hs⟩ <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at hlo hhi <;> omega
          · simp only [hi, ↓reduceDIte] at hlo hhi ⊢
            intro hs; simp only [hs, ↓reduceDIte] at hlo hhi
            cases hy : y.1 ⟨i.val - n / 2, hs⟩ <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] at hlo hhi <;> omega
        have hns1 := hcore_not_shell i₁ (by rwa [heq']) (by rwa [heq'])
        have hns2 := hcore_not_shell i₂ hc2_lo hc2_hi
        have hcore_map : ∀ (i : Fin n)
            (hns : if h : i.val < n / 2 then ¬(i.val < shellSize m L n / 2)
              else ¬(i.val - n / 2 < shellSize m L n / 2)),
            ∃ (t : Fin k) (idx' : Fin n'),
              (xFull i).val = M + 2 * t.val * n' + (joinBalanced n' hn'
                  (hardEmbedA m L d n' hsub hn' hL (x.2 t))
                  (hardEmbedB m L d n' hsub hn' hL (y.2 t)) idx').val ∧
              (if i.val < n / 2 then i.val = M / 2 + t.val * (n' / 2) + idx'.val ∧ idx'.val < n' / 2
               else i.val = n / 2 + M / 2 + t.val * (n' / 2) + (idx'.val - n' / 2) ∧ n' / 2 ≤ idx'.val) := by
          intro i hns
          by_cases hi : i.val < n / 2
          · simp only [hi, ↓reduceDIte] at hns
            let rem := i.val - shellSize m L n / 2
            have ht_lt : rem / (nextSize m L n / 2) < branchFactor m L :=
              coreBlockDiv_lt hn hn' hn'pos hγ (Nat.le_of_not_lt hns) hi
            have hr_lt : rem % (nextSize m L n / 2) < nextSize m L n / 2 := Nat.mod_lt rem (by omega)
            let t : Fin k := ⟨rem / (nextSize m L n / 2), ht_lt⟩
            let idx' : Fin n' := ⟨rem % (nextSize m L n / 2), by omega⟩
            refine ⟨t, idx', ?_, ?_⟩
            · dsimp only [xFull, joinBalanced, hardEmbedA, hardEmbedAVal, M, n', k, t, idx']
              simp only [hi, hns, rem, ht_lt, hr_lt, ↓reduceDIte]
            · simp only [hi, ↓reduceIte]
              have hdiv := Nat.div_add_mod rem (nextSize m L n / 2)
              refine ⟨by
                dsimp only [t, idx', M, n']
                have : rem / (nextSize m L n / 2) * (nextSize m L n / 2) =
                    (nextSize m L n / 2) * (rem / (nextSize m L n / 2)) := Nat.mul_comm _ _
                omega, hr_lt⟩
          · simp only [hi, ↓reduceDIte] at hns
            let rem := i.val - n / 2 - shellSize m L n / 2
            have hsub_lt : i.val - n / 2 < n / 2 := by have ⟨qn, hqn⟩ := hn; have := i.isLt; omega
            have ht_lt : rem / (nextSize m L n / 2) < branchFactor m L :=
              coreBlockDiv_lt hn hn' hn'pos hγ (Nat.le_of_not_lt hns) hsub_lt
            have hr_lt : rem % (nextSize m L n / 2) < nextSize m L n / 2 := Nat.mod_lt rem (by omega)
            let t : Fin k := ⟨rem / (nextSize m L n / 2), ht_lt⟩
            let idx' : Fin n' := ⟨nextSize m L n / 2 + rem % (nextSize m L n / 2),
              by have ⟨qn', hqn'⟩ := hn'; omega⟩
            refine ⟨t, idx', ?_, ?_⟩
            · dsimp only [xFull, joinBalanced, hardEmbedB, hardEmbedBVal, M, n', k, t, idx']
              have hnot : ¬(nextSize m L n / 2 + rem % (nextSize m L n / 2) < nextSize m L n / 2) := by omega
              simp only [hi, hns, hnot, rem, ht_lt, hr_lt, ↓reduceDIte]
              have hsub_idx : (⟨nextSize m L n / 2 + rem % (nextSize m L n / 2) - nextSize m L n / 2, by
                  have ⟨qn', hqn'⟩ := hn'; omega⟩ : Fin (nextSize m L n / 2)) =
                  ⟨rem % (nextSize m L n / 2), hr_lt⟩ := by apply Fin.ext; dsimp only; omega
              rw [hsub_idx]
            · simp only [hi, ↓reduceIte]
              have hdiv := Nat.div_add_mod rem (nextSize m L n / 2)
              refine ⟨by
                dsimp only [t, idx', M, n']
                have : rem / (nextSize m L n / 2) * (nextSize m L n / 2) =
                    (nextSize m L n / 2) * (rem / (nextSize m L n / 2)) := Nat.mul_comm _ _
                omega, by dsimp only [idx', n']; omega⟩
        obtain ⟨t₁, idx₁, hm1, hp1⟩ := hcore_map i₁ hns1
        obtain ⟨t₂, idx₂, hm2, hp2⟩ := hcore_map i₂ hns2
        have hval_eq : M + 2 * t₁.val * n' + (joinBalanced n' hn'
              (hardEmbedA m L d n' hsub hn' hL (x.2 t₁))
              (hardEmbedB m L d n' hsub hn' hL (y.2 t₁)) idx₁).val =
            M + 2 * t₂.val * n' + (joinBalanced n' hn'
              (hardEmbedA m L d n' hsub hn' hL (x.2 t₂))
              (hardEmbedB m L d n' hsub hn' hL (y.2 t₂)) idx₂).val := by rw [← hm1, ← hm2, heq']
        have hv1 := (joinBalanced n' hn' (hardEmbedA m L d n' hsub hn' hL (x.2 t₁))
          (hardEmbedB m L d n' hsub hn' hL (y.2 t₁)) idx₁).isLt
        have hv2 := (joinBalanced n' hn' (hardEmbedA m L d n' hsub hn' hL (x.2 t₂))
          (hardEmbedB m L d n' hsub hn' hL (y.2 t₂)) idx₂).isLt
        have ht_eq : t₁ = t₂ := by
          apply Fin.ext; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : 2 * (t₁.val + 1) * n' ≤ 2 * t₂.val * n' := Nat.mul_le_mul_right n' (by omega)
            have h2 : 2 * t₁.val * n' + 2 * n' = 2 * (t₁.val + 1) * n' := by ring
            omega
          · have h1 : 2 * (t₂.val + 1) * n' ≤ 2 * t₁.val * n' := Nat.mul_le_mul_right n' (by omega)
            have h2 : 2 * t₂.val * n' + 2 * n' = 2 * (t₂.val + 1) * n' := by ring
            omega
        subst ht_eq
        have hidx_eq : idx₁ = idx₂ :=
          hardEmbed_injective m L d n' hsub hn' hL (x.2 t₁) (y.2 t₁) (Fin.ext (by omega))
        subst hidx_eq
        apply Fin.ext
        by_cases h1 : i₁.val < n / 2 <;> by_cases h2 : i₂.val < n / 2 <;>
          simp only [h1, h2, ↓reduceIte] at hp1 hp2 <;> omega

/-- Explicit coordinate bijection `(Fin (n - k * n') ⊕ (Fin k × Fin n')) ≃ Fin n` matching the
balanced Alice/Bob shell-then-core layout of `joinBalanced` / `hardEmbedA` / `hardEmbedB`. -/
def coreShellEquiv {n k n' : Nat} (hn : 2 ∣ n) (hn' : 2 ∣ n') (hn'pos : 2 ≤ n')
    (hγ : 2 * (k * n') ≤ n) : (Fin (n - k * n') ⊕ (Fin k × Fin n')) ≃ Fin n :=
  let M := n - k * n'
  let qn := n / 2
  let qn' := n' / 2
  let qM := M / 2
  have hqn : n = 2 * qn := by rcases hn with ⟨q, rfl⟩; omega
  have hqn' : n' = 2 * qn' := by rcases hn' with ⟨q, rfl⟩; omega
  have h1 : k * (2 * qn') = 2 * (k * qn') := by ring
  have hM_def : M = n - k * n' := rfl
  have hqM : M = 2 * qM := by rw [hqn, hqn'] at hM_def hγ; omega
  have hq_rel : qM + k * qn' = qn := by rw [hqn, hqn'] at hM_def hγ; omega
  { toFun := fun s => match s with
      | Sum.inl w =>
          if h : w.val < M / 2 then ⟨w.val, by omega⟩
          else ⟨n / 2 + (w.val - M / 2), by have := w.isLt; omega⟩
      | Sum.inr (t, idx') =>
          if h : idx'.val < n' / 2 then ⟨M / 2 + t.val * (n' / 2) + idx'.val, by
            have h1 : (t.val + 1) * qn' ≤ k * qn' := Nat.mul_le_mul_right qn' t.isLt
            have h2 : t.val * qn' + qn' = (t.val + 1) * qn' := by ring
            have h3 : n' / 2 = qn' := by omega
            rw [h3]; omega⟩
          else ⟨n / 2 + M / 2 + t.val * (n' / 2) + (idx'.val - n' / 2), by
            have h1 : (t.val + 1) * qn' ≤ k * qn' := Nat.mul_le_mul_right qn' t.isLt
            have h2 : t.val * qn' + qn' = (t.val + 1) * qn' := by ring
            have h3 : n' / 2 = qn' := by omega
            have hi' := idx'.isLt; rw [h3]; omega⟩
    invFun := fun i =>
      if hi : i.val < n / 2 then
        if hs : i.val < M / 2 then Sum.inl ⟨i.val, by omega⟩
        else
          let rem := i.val - M / 2
          Sum.inr (⟨rem / (n' / 2), coreBlockDiv_lt hn hn' hn'pos hγ (by omega) hi⟩,
            ⟨rem % (n' / 2), by have := Nat.mod_lt rem (by omega : 0 < n' / 2); omega⟩)
      else
        if hs : i.val - n / 2 < M / 2 then Sum.inl ⟨M / 2 + (i.val - n / 2), by omega⟩
        else
          let rem := i.val - n / 2 - M / 2
          Sum.inr (⟨rem / (n' / 2), coreBlockDiv_lt hn hn' hn'pos hγ (by omega) (by have := i.isLt; omega)⟩,
            ⟨n' / 2 + rem % (n' / 2), by have := Nat.mod_lt rem (by omega : 0 < n' / 2); omega⟩)
    left_inv := fun s => by
      cases s with
      | inl w =>
          by_cases hw : w.val < M / 2
          · simp only [hw, ↓reduceDIte]
            have hlt : w.val < n / 2 := by omega
            simp only [hlt, ↓reduceDIte]
          · simp only [hw, ↓reduceDIte]
            have hnot : ¬(n / 2 + (w.val - M / 2) < n / 2) := by omega
            have hs : n / 2 + (w.val - M / 2) - n / 2 < M / 2 := by have := w.isLt; omega
            simp only [hnot, hs, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      | inr tu =>
          rcases tu with ⟨t, idx'⟩
          by_cases hidx : idx'.val < n' / 2
          · simp only [hidx, ↓reduceDIte]
            have hlt : M / 2 + t.val * (n' / 2) + idx'.val < n / 2 := by
              have h1 : (t.val + 1) * qn' ≤ k * qn' := Nat.mul_le_mul_right qn' t.isLt
              have h2 : t.val * qn' + qn' = (t.val + 1) * qn' := by ring
              have h3 : n' / 2 = qn' := by omega
              rw [h3]; omega
            have hns : ¬(M / 2 + t.val * (n' / 2) + idx'.val < M / 2) := by omega
            simp only [hlt, hns, ↓reduceDIte]; congr 1; refine Prod.ext ?_ ?_
            · apply Fin.ext; dsimp only
              have hrem : M / 2 + t.val * (n' / 2) + idx'.val - M / 2 = t.val * (n' / 2) + idx'.val := by omega
              rw [hrem, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < n' / 2),
                Nat.div_eq_of_lt hidx, zero_add]
            · apply Fin.ext; dsimp only
              have hrem : M / 2 + t.val * (n' / 2) + idx'.val - M / 2 = t.val * (n' / 2) + idx'.val := by omega
              rw [hrem, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx]
          · simp only [hidx, ↓reduceDIte]
            have hnot : ¬(n / 2 + M / 2 + t.val * (n' / 2) + (idx'.val - n' / 2) < n / 2) := by omega
            have hns : ¬(n / 2 + M / 2 + t.val * (n' / 2) + (idx'.val - n' / 2) - n / 2 < M / 2) := by omega
            simp only [hnot, hns, ↓reduceDIte]; congr 1; refine Prod.ext ?_ ?_
            · apply Fin.ext; dsimp only
              have hrem : n / 2 + M / 2 + t.val * (n' / 2) + (idx'.val - n' / 2) - n / 2 - M / 2 =
                  t.val * (n' / 2) + (idx'.val - n' / 2) := by omega
              have hlt' : idx'.val - n' / 2 < n' / 2 := by have := idx'.isLt; omega
              rw [hrem, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < n' / 2),
                Nat.div_eq_of_lt hlt', zero_add]
            · apply Fin.ext; dsimp only
              have hrem : n / 2 + M / 2 + t.val * (n' / 2) + (idx'.val - n' / 2) - n / 2 - M / 2 =
                  t.val * (n' / 2) + (idx'.val - n' / 2) := by omega
              have hlt' : idx'.val - n' / 2 < n' / 2 := by have := idx'.isLt; omega
              rw [hrem, Nat.add_comm (t.val * (n' / 2)), Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hlt']; omega
    right_inv := fun i => by
      by_cases hi : i.val < n / 2
      · by_cases hs : i.val < M / 2
        · simp only [hi, hs, ↓reduceDIte]
        · simp only [hi, hs, ↓reduceDIte]
          have hlt' : (i.val - M / 2) % (n' / 2) < n' / 2 := Nat.mod_lt _ (by omega)
          simp only [hlt', ↓reduceDIte]; apply Fin.ext; dsimp only
          have hdiv := Nat.div_add_mod (i.val - M / 2) (n' / 2)
          have hcomm : (i.val - M / 2) / (n' / 2) * (n' / 2) = (n' / 2) * ((i.val - M / 2) / (n' / 2)) :=
            Nat.mul_comm _ _
          omega
      · by_cases hs : i.val - n / 2 < M / 2
        · simp only [hi, hs, ↓reduceDIte]
          have hnot : ¬(M / 2 + (i.val - n / 2) < M / 2) := by omega
          simp only [hnot, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
        · simp only [hi, hs, ↓reduceDIte]
          have hnot : ¬(n' / 2 + (i.val - n / 2 - M / 2) % (n' / 2) < n' / 2) := by omega
          simp only [hnot, ↓reduceDIte]; apply Fin.ext; dsimp only
          have hdiv := Nat.div_add_mod (i.val - n / 2 - M / 2) (n' / 2)
          have hcomm : (i.val - n / 2 - M / 2) / (n' / 2) * (n' / 2) =
              (n' / 2) * ((i.val - n / 2 - M / 2) / (n' / 2)) := Nat.mul_comm _ _
          omega }

/-- Support agreement: on every pair `(x, y)` with nonzero mass under `hardDist m L hL d n`,
`balancedMedianBit n hn (hardEmbedA x) (hardEmbedB y) = hardMedianBit m L d n x y`. -/
theorem balancedMedianBit_hardEmbed_eq (m L : Nat) : ∀ (d n : Nat)
    (hact : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n))
    (hn : 2 ∣ n) (_hnpos : 2 ≤ n) (hL : 4 ≤ L) (x y : HardHalf m L d n),
    0 < (hardDist m L hL d n hact hn).p (x, y) →
    balancedMedianBit n hn (hardEmbedA m L d n hact hn hL x) (hardEmbedB m L d n hact hn hL y) =
      hardMedianBit m L d n x y
  | 0, n, hact, hn, hnpos, hL, x, y, _ => by
      unfold balancedMedianBit medianBit
      have hpair : ∀ i : Fin n,
          (joinBalanced n hn (hardEmbedA m L 0 n hact hn hL x)
            (hardEmbedB m L 0 n hact hn hL y) i).val = 2 * i.val ∨
          (joinBalanced n hn (hardEmbedA m L 0 n hact hn hL x)
            (hardEmbedB m L 0 n hact hn hL y) i).val = 2 * i.val + 1 := by
        intro i; dsimp only [joinBalanced, hardEmbedA, hardEmbedB, hardEmbedAVal, hardEmbedBVal]
        by_cases hi : i.val < n / 2
        · simp only [hi, ↓reduceDIte]; cases x ⟨i.val, hi⟩ <;> simp
        · simp only [hi, ↓reduceDIte]
          cases y ⟨i.val - n / 2, by rcases hn with ⟨q, rfl⟩; have := i.isLt; omega⟩ <;> simp <;> omega
      rw [medianVal_consec_pairs hnpos _ hpair]
      dsimp only [joinBalanced, hardEmbedA, hardEmbedAVal, hardMedianBit]
      have hlt : n / 2 - 1 < n / 2 := by omega
      have hpos : 0 < n / 2 := by omega
      simp only [hlt, hpos, ↓reduceDIte]
      cases x ⟨n / 2 - 1, hlt⟩ <;> simp
  | d + 1, n, hact, hn, _hnpos, hL, x, y, hpos => by
      classical
      have h0 : stepBound m L ≤ Nat.sqrt n := hact 0 (Nat.zero_lt_succ d)
      have hsub : ∀ r < d, stepBound m L ≤ Nat.sqrt (iterNextSize m L r (nextSize m L n)) :=
        fun r hr => hact (r + 1) (Nat.succ_lt_succ hr)
      have hn' : 2 ∣ nextSize m L n := nextSize_even m L n
      have hn'pos : 2 ≤ nextSize m L n := nextSize_ge_two hL h0
      have hγ : 2 * (branchFactor m L * nextSize m L n) ≤ n := (coreSize_le_small_frac hL).2
      have hM_ev : 2 ∣ shellSize m L n := shellSize_even m L n hn
      let M := shellSize m L n; let n' := nextSize m L n; let k := branchFactor m L
      have hM_eq : M = n - k * n' := rfl
      have hpos_unfold : 0 < (∏ t : Fin k, (hardDist m L hL d n' hsub hn').p (x.2 t, y.2 t)) *
          ∑ j : Fin k, (k : ℝ)⁻¹ *
            (if hammingWeight x.1 + hammingWeight y.1 = shellTarget n n' j.val then
              ((M / 2 + M / 2).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0) := hpos
      have hprod_pos : 0 < ∏ t : Fin k, (hardDist m L hL d n' hsub hn').p (x.2 t, y.2 t) := by
        by_contra hle; push Not at hle
        have h0' : ∏ t : Fin k, (hardDist m L hL d n' hsub hn').p (x.2 t, y.2 t) = 0 :=
          le_antisymm hle (Finset.prod_nonneg fun t _ => (hardDist m L hL d n' hsub hn').nonneg _)
        rw [h0', zero_mul] at hpos_unfold; linarith
      have hex_j : ∃ j : Fin k, hammingWeight x.1 + hammingWeight y.1 = shellTarget n n' j.val := by
        by_contra hnone; push Not at hnone
        have h0' : ∑ j : Fin k, (k : ℝ)⁻¹ * (if hammingWeight x.1 + hammingWeight y.1 = shellTarget n n' j.val then
            ((M / 2 + M / 2).choose (shellTarget n n' j.val) : ℝ)⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hnone j]
        rw [h0', mul_zero] at hpos_unfold; linarith
      obtain ⟨j, hj⟩ := hex_j
      have hsub_pos : 0 < (hardDist m L hL d n' hsub hn').p (x.2 j, y.2 j) := by
        by_contra hle; push Not at hle
        have h0' : (hardDist m L hL d n' hsub hn').p (x.2 j, y.2 j) = 0 :=
          le_antisymm hle ((hardDist m L hL d n' hsub hn').nonneg _)
        have hp0 : ∏ t : Fin k, (hardDist m L hL d n' hsub hn').p (x.2 t, y.2 t) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) h0'
        linarith
      have ⟨qM, hqM⟩ := hM_ev; have ⟨qn, hqn⟩ := hn; have ⟨qn', hqn'⟩ := hn'
      have hq_rel : qM + k * qn' = qn := by
        have h1 : k * (2 * qn') = 2 * (k * qn') := by ring
        have h2 : 2 * qM = 2 * qn - k * (2 * qn') := by rw [← hqM, ← hqn, ← hqn']; exact hM_eq
        have h3 : 2 * (k * (2 * qn')) ≤ 2 * qn := by rw [← hqn, ← hqn']; exact hγ
        omega
      let e := coreShellEquiv hn hn' hn'pos hγ
      have he_inl_lt : ∀ (w : Fin (n - k * n')) (_hw : w.val < shellSize m L n / 2),
          (e (Sum.inl w)).val = w.val := fun w hw => by
        dsimp only [e, coreShellEquiv, Equiv.coe_fn_mk]
        simp only [show w.val < (n - branchFactor m L * nextSize m L n) / 2 from hw, ↓reduceDIte]
      have he_inl_ge : ∀ (w : Fin (n - k * n')) (_hw : ¬(w.val < shellSize m L n / 2)),
          (e (Sum.inl w)).val = n / 2 + (w.val - shellSize m L n / 2) := fun w hw => by
        dsimp only [e, coreShellEquiv, Equiv.coe_fn_mk]
        simp only [show ¬(w.val < (n - branchFactor m L * nextSize m L n) / 2) from hw, ↓reduceDIte]; rfl
      have he_inr_lt : ∀ (t : Fin k) (idx' : Fin n') (_hidx : idx'.val < nextSize m L n / 2),
          (e (Sum.inr (t, idx'))).val = shellSize m L n / 2 + t.val * (nextSize m L n / 2) + idx'.val := by
        intro t idx' hidx; dsimp only [e, coreShellEquiv, Equiv.coe_fn_mk]
        simp only [hidx, ↓reduceDIte]; rfl
      have he_inr_ge : ∀ (t : Fin k) (idx' : Fin n') (_hidx : ¬(idx'.val < nextSize m L n / 2)),
          (e (Sum.inr (t, idx'))).val =
            n / 2 + shellSize m L n / 2 + t.val * (nextSize m L n / 2) + (idx'.val - nextSize m L n / 2) := by
        intro t idx' hidx; dsimp only [e, coreShellEquiv, Equiv.coe_fn_mk]
        simp only [hidx, ↓reduceDIte]; rfl
      let xFull := joinBalanced n hn (hardEmbedA m L (d + 1) n hact hn hL x) (hardEmbedB m L (d + 1) n hact hn hL y)
      let sub (t : Fin k) : Fin n' → Fin (2 * n') :=
        joinBalanced n' hn' (hardEmbedA m L d n' hsub hn' hL (x.2 t)) (hardEmbedB m L d n' hsub hn' hL (y.2 t))
      have hxFull_lt : ∀ (i : Fin n) (hi : i.val < shellSize m L n / 2),
          (xFull i).val = if x.1 ⟨i.val, hi⟩ then i.val else 2 * n - 1 - i.val := fun i hi => by
        have hlt : i.val < n / 2 := by omega
        dsimp only [xFull, joinBalanced, hardEmbedA, hardEmbedAVal]; simp only [hlt, hi, ↓reduceDIte]
      have hxFull_Bshell : ∀ (i : Fin n) (hnot : ¬(i.val < n / 2)) (hs : i.val - n / 2 < shellSize m L n / 2),
          (xFull i).val = if y.1 ⟨i.val - n / 2, hs⟩ then shellSize m L n / 2 + (i.val - n / 2)
            else 2 * n - 1 - (shellSize m L n / 2 + (i.val - n / 2)) := fun i hnot hs => by
        dsimp only [xFull, joinBalanced, hardEmbedB, hardEmbedBVal]; simp only [hnot, hs, ↓reduceDIte]
      have hshell_small : (Finset.univ.filter fun w : Fin (n - k * n') =>
          (xFull (e (Sum.inl w))).val < n - k * n').card = n / 2 - (j.val * n' + n' / 2) := by
        have hj' : hammingWeight x.1 + hammingWeight y.1 = n / 2 - (j.val * n' + n' / 2) := hj
        rw [← hj']
        let eW : Fin (n - k * n') ≃ Fin (M / 2) ⊕ Fin (M / 2) :=
          { toFun := fun w => if h : w.val < M / 2 then Sum.inl ⟨w.val, h⟩
              else Sum.inr ⟨w.val - M / 2, by have := w.isLt; omega⟩
            invFun := fun s => match s with
              | Sum.inl a => ⟨a.val, by have := a.isLt; omega⟩
              | Sum.inr b => ⟨M / 2 + b.val, by have := b.isLt; omega⟩
            left_inv := fun w => by
              by_cases h : w.val < M / 2 <;> simp [h]; apply Fin.ext; dsimp only; omega
            right_inv := fun s => by
              cases s with
              | inl a => simp [a.isLt]
              | inr b => have hnot : ¬(M / 2 + b.val < M / 2) := by omega
                         simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
        have hc : (Finset.univ.filter fun w : Fin (n - k * n') => (xFull (e (Sum.inl w))).val < n - k * n').card =
            (Finset.univ.filter fun s : Fin (M / 2) ⊕ Fin (M / 2) =>
              match s with | Sum.inl a => x.1 a = true | Sum.inr b => y.1 b = true).card := by
          refine Finset.card_bij (fun w _ => eW w) ?_ (fun _ _ _ _ h => eW.injective h) ?_
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            simp only [eW, Equiv.coe_fn_mk]
            by_cases h : w.val < shellSize m L n / 2
            · have hM : w.val < M / 2 := h; simp only [hM, ↓reduceDIte]
              have hval := he_inl_lt w h
              have hi : (e (Sum.inl w)).val < shellSize m L n / 2 := by rw [hval]; exact h
              rw [hxFull_lt _ hi] at hw
              have hfin : (⟨(e (Sum.inl w)).val, hi⟩ : Fin (shellSize m L n / 2)) = ⟨w.val, h⟩ := Fin.ext hval
              rw [hfin] at hw
              cases hu' : x.1 ⟨w.val, h⟩
              · rw [hu'] at hw; simp at hw; omega
              · rfl
            · have hM : ¬(w.val < M / 2) := h; simp only [hM, ↓reduceDIte]
              have hval := he_inl_ge w h
              have hnot : ¬((e (Sum.inl w)).val < n / 2) := by rw [hval]; omega
              have hs : (e (Sum.inl w)).val - n / 2 < shellSize m L n / 2 := by rw [hval]; have := w.isLt; omega
              rw [hxFull_Bshell _ hnot hs] at hw
              have hfin : (⟨(e (Sum.inl w)).val - n / 2, hs⟩ : Fin (shellSize m L n / 2)) =
                  ⟨w.val - shellSize m L n / 2, by have := w.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hfin] at hw
              cases hv' : y.1 ⟨w.val - shellSize m L n / 2, by have := w.isLt; omega⟩
              · rw [hv'] at hw; simp at hw; omega
              · rfl
          · intro s hs
            refine ⟨eW.symm s, ?_, eW.apply_symm_apply s⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            cases s with
            | inl a =>
                have ha : (eW.symm (Sum.inl a)).val = a.val := rfl
                have hlt : (eW.symm (Sum.inl a)).val < shellSize m L n / 2 := by rw [ha]; exact a.isLt
                have hval := he_inl_lt _ hlt
                have hi : (e (Sum.inl (eW.symm (Sum.inl a)))).val < shellSize m L n / 2 := by rw [hval]; exact hlt
                rw [hxFull_lt _ hi]
                have hfin : (⟨(e (Sum.inl (eW.symm (Sum.inl a)))).val, hi⟩ : Fin (shellSize m L n / 2)) = a :=
                  Fin.ext (by rw [hval, ha])
                rw [hfin, hs]; simp only [↓reduceIte]; have := a.isLt; omega
            | inr b =>
                have hb : (eW.symm (Sum.inr b)).val = shellSize m L n / 2 + b.val := rfl
                have hnot1 : ¬((eW.symm (Sum.inr b)).val < shellSize m L n / 2) := by rw [hb]; omega
                have hval := he_inl_ge _ hnot1
                have hnot2 : ¬((e (Sum.inl (eW.symm (Sum.inr b)))).val < n / 2) := by rw [hval]; omega
                have hs' : (e (Sum.inl (eW.symm (Sum.inr b)))).val - n / 2 < shellSize m L n / 2 := by
                  rw [hval, hb]; have := b.isLt; omega
                rw [hxFull_Bshell _ hnot2 hs']
                have hfin : (⟨(e (Sum.inl (eW.symm (Sum.inr b)))).val - n / 2, hs'⟩ : Fin (shellSize m L n / 2)) = b :=
                  Fin.ext (by dsimp only; omega)
                rw [hfin, hs]; simp only [↓reduceIte]; have := b.isLt; omega
        rw [hc]; unfold hammingWeight; simp only [Finset.card_filter]
        convert Fintype.sum_sum_type (fun s : Fin (M / 2) ⊕ Fin (M / 2) =>
          if (match s with | Sum.inl a => x.1 a = true | Sum.inr b => y.1 b = true) then (1 : Nat) else 0)
      have hshell_dichot : ∀ w : Fin (n - k * n'),
          (xFull (e (Sum.inl w))).val < n - k * n' ∨ n + k * n' ≤ (xFull (e (Sum.inl w))).val := by
        intro w
        by_cases h : w.val < shellSize m L n / 2
        · have hval := he_inl_lt w h
          have hi : (e (Sum.inl w)).val < shellSize m L n / 2 := by rw [hval]; exact h
          rw [hxFull_lt _ hi]; cases x.1 ⟨(e (Sum.inl w)).val, hi⟩ <;> simp <;> omega
        · have hval := he_inl_ge w h
          have hnot : ¬((e (Sum.inl w)).val < n / 2) := by rw [hval]; omega
          have hs : (e (Sum.inl w)).val - n / 2 < shellSize m L n / 2 := by rw [hval]; have := w.isLt; omega
          rw [hxFull_Bshell _ hnot hs]; cases y.1 ⟨(e (Sum.inl w)).val - n / 2, hs⟩ <;> simp <;> omega
      have hcore : ∀ (t : Fin k) (idx' : Fin n'),
          (xFull (e (Sum.inr (t, idx')))).val = (n - k * n') + 2 * t.val * n' + (sub t idx').val := by
        intro t idx'
        by_cases hidx : idx'.val < nextSize m L n / 2
        · have hval := he_inr_lt t idx' hidx
          have hlt : (e (Sum.inr (t, idx'))).val < n / 2 := by
            have h1 : (t.val + 1) * qn' ≤ k * qn' := Nat.mul_le_mul_right qn' t.isLt
            have h2 : t.val * qn' + qn' = (t.val + 1) * qn' := by ring
            have h3 : nextSize m L n / 2 = qn' := by omega
            rw [hval, h3]; omega
          have hns : ¬((e (Sum.inr (t, idx'))).val < shellSize m L n / 2) := by rw [hval]; omega
          have hrem : (e (Sum.inr (t, idx'))).val - shellSize m L n / 2 =
              t.val * (nextSize m L n / 2) + idx'.val := by rw [hval]; omega
          have hdiv : ((e (Sum.inr (t, idx'))).val - shellSize m L n / 2) / (nextSize m L n / 2) = t.val := by
            rw [hrem, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < nextSize m L n / 2),
              Nat.div_eq_of_lt hidx, zero_add]
          have hmod : ((e (Sum.inr (t, idx'))).val - shellSize m L n / 2) % (nextSize m L n / 2) = idx'.val := by
            rw [hrem, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx]
          have ht_lt : ((e (Sum.inr (t, idx'))).val - shellSize m L n / 2) / (nextSize m L n / 2) <
              branchFactor m L := hdiv ▸ t.isLt
          have hr_lt : ((e (Sum.inr (t, idx'))).val - shellSize m L n / 2) % (nextSize m L n / 2) <
              nextSize m L n / 2 := hmod ▸ hidx
          dsimp only [xFull, sub, joinBalanced, hardEmbedA, hardEmbedAVal]
          simp only [hlt, hns, ht_lt, hr_lt, ↓reduceDIte]
          have hsub_eq : hardEmbedAVal m L d (nextSize m L n) (x.2 ⟨_, ht_lt⟩) ⟨_, hr_lt⟩ =
              hardEmbedAVal m L d (nextSize m L n) (x.2 t) ⟨idx'.val, hidx⟩ := by
            congr 1; · exact congrArg x.2 (Fin.ext hdiv)
            · exact Fin.ext hmod
          have hidx' : idx'.val < n' / 2 := hidx; simp only [hidx', ↓reduceDIte]
          rw [hsub_eq]; exact congrArg (fun z => shellSize m L n + 2 * z * nextSize m L n + _) hdiv
        · have hval := he_inr_ge t idx' hidx
          have hnot : ¬((e (Sum.inr (t, idx'))).val < n / 2) := by rw [hval]; omega
          have hns : ¬((e (Sum.inr (t, idx'))).val - n / 2 < shellSize m L n / 2) := by rw [hval]; omega
          have hrem : (e (Sum.inr (t, idx'))).val - n / 2 - shellSize m L n / 2 =
              t.val * (nextSize m L n / 2) + (idx'.val - nextSize m L n / 2) := by rw [hval]; omega
          have hlt' : idx'.val - nextSize m L n / 2 < nextSize m L n / 2 := by have := idx'.isLt; omega
          have hdiv : ((e (Sum.inr (t, idx'))).val - n / 2 - shellSize m L n / 2) / (nextSize m L n / 2) = t.val := by
            rw [hrem, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < nextSize m L n / 2),
              Nat.div_eq_of_lt hlt', zero_add]
          have hmod : ((e (Sum.inr (t, idx'))).val - n / 2 - shellSize m L n / 2) % (nextSize m L n / 2) =
              idx'.val - nextSize m L n / 2 := by
            rw [hrem, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt']
          have ht_lt : ((e (Sum.inr (t, idx'))).val - n / 2 - shellSize m L n / 2) / (nextSize m L n / 2) <
              branchFactor m L := hdiv ▸ t.isLt
          have hr_lt : ((e (Sum.inr (t, idx'))).val - n / 2 - shellSize m L n / 2) % (nextSize m L n / 2) <
              nextSize m L n / 2 := hmod ▸ hlt'
          dsimp only [xFull, sub, joinBalanced, hardEmbedB, hardEmbedBVal]
          simp only [hnot, hns, ht_lt, hr_lt, ↓reduceDIte]
          have hsub_eq : hardEmbedBVal m L d (nextSize m L n) (y.2 ⟨_, ht_lt⟩) ⟨_, hr_lt⟩ =
              hardEmbedBVal m L d (nextSize m L n) (y.2 t) ⟨idx'.val - nextSize m L n / 2, hlt'⟩ := by
            congr 1; · exact congrArg y.2 (Fin.ext hdiv)
            · exact Fin.ext hmod
          have hidx' : ¬(idx'.val < n' / 2) := hidx; simp only [hidx', ↓reduceDIte]
          rw [hsub_eq]; exact congrArg (fun z => shellSize m L n + 2 * z * nextSize m L n + _) hdiv
      have hcs := (medianVal_core_shell hn hn' hn'pos hγ xFull e sub j hshell_small hshell_dichot hcore).2
      have hih := balancedMedianBit_hardEmbed_eq m L d n' hsub hn' hn'pos hL (x.2 j) (y.2 j) hsub_pos
      change medianBit n xFull = hardMedianBit m L d n'
        (x.2 (shellIdxOf n k n' (hammingWeight x.1 + hammingWeight y.1)))
        (y.2 (shellIdxOf n k n' (hammingWeight x.1 + hammingWeight y.1)))
      rw [hj, shellIdxOf_shellTarget hn hn' hn'pos hγ j]; exact hcs.trans hih

/-- **BLP15 Theorem 2 (Deterministic Exponential-Tower Bound):**
If a deterministic two-party communication protocol `π` with message schedule `ms` (each `m_i ≤ m`,
last message `≥ 1` when `ms ≠ []`) computes `balancedMedianBit n hn` on all **distinct** inputs
(or even with distributional error `≤ ε` on the embedded hard distribution `hardDist`) with
`4 ≤ L`, `n ≤ 2 ^ L`, and `(ms.length : ℝ) / L < 1 / 2 - ε`, then
`n < (stepBound m L) ^ (2 ^ (ms.length + 1))`. -/
theorem theorem2_det_tower_bound {m L n : Nat} {s : Speaker} {ms : List Nat}
    (hL : 4 ≤ L) (hn : 2 ∣ n) (hnL : n ≤ 2 ^ L)
    (hm : ∀ m_i ∈ ms, m_i ≤ m) (hlast : ∀ hne : ms ≠ [], 1 ≤ ms.getLast hne)
    (π : RoundCommProtocol (Fin (n / 2) → Fin (2 * n)) (Fin (n / 2) → Fin (2 * n)) Bool s ms)
    {ε : ℝ} (hε : (ms.length : ℝ) / (L : ℝ) < 1 / 2 - ε)
    (hcorr : ∀ (hact : ∀ r < ms.length, stepBound m L ≤ Nat.sqrt (iterNextSize m L r n)),
      (comapRoundComm (hardEmbedA m L ms.length n hact hn hL) (hardEmbedB m L ms.length n hact hn hL) π).distErr
        (fun x y => balancedMedianBit n hn
          (hardEmbedA m L ms.length n hact hn hL x) (hardEmbedB m L ms.length n hact hn hL y))
        (hardDist m L hL ms.length n hact hn) ≤ ε) :
    n < (stepBound m L) ^ (2 ^ (ms.length + 1)) := by
  by_contra hge; push Not at hge
  obtain ⟨hact, hsz⟩ := iterNextSize_active_of_ge hL hn hge
  have hnpos : 2 ≤ n := (hsz 0 (Nat.zero_le _)).2
  let πh := comapRoundComm (hardEmbedA m L ms.length n hact hn hL) (hardEmbedB m L ms.length n hact hn hL) π
  have herr_eq : πh.distErr (hardMedianBit m L ms.length n) (hardDist m L hL ms.length n hact hn) =
      πh.distErr (fun x y => balancedMedianBit n hn (hardEmbedA m L ms.length n hact hn hL x)
          (hardEmbedB m L ms.length n hact hn hL y)) (hardDist m L hL ms.length n hact hn) := by
    unfold RoundCommProtocol.distErr expect
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hp : 0 < (hardDist m L hL ms.length n hact hn).p xy
    · dsimp only; simp only [balancedMedianBit_hardEmbed_eq m L ms.length n hact hn hnpos hL xy.1 xy.2 hp]
    · have hp0 : (hardDist m L hL ms.length n hact hn).p xy = 0 :=
        le_antisymm (le_of_not_gt hp) ((hardDist m L hL ms.length n hact hn).nonneg xy)
      simp [hp0]
  have hlb := theorem2_fixed_depth_err_ge hL ms s n hn hnpos hnL hact hm hlast πh (ε := ε)
    (by rw [herr_eq]; exact hcorr hact)
  linarith

/-- Corollary of `theorem2_det_tower_bound` for exact (error `0`) protocols computing
`balancedMedianBit n hn` on all distinct inputs (used directly by BLP15 `Theorem 6`). -/
theorem theorem2_exact_distinct_tower_bound {m L n : Nat} {s : Speaker} {ms : List Nat}
    (hL : 4 ≤ L) (hn : 2 ∣ n) (hnL : n ≤ 2 ^ L)
    (hm : ∀ m_i ∈ ms, m_i ≤ m) (hlast : ∀ hne : ms ≠ [], 1 ≤ ms.getLast hne)
    (htL : 2 * ms.length < L)
    (π : RoundCommProtocol (Fin (n / 2) → Fin (2 * n)) (Fin (n / 2) → Fin (2 * n)) Bool s ms)
    (hcorr : ∀ xA xB : Fin (n / 2) → Fin (2 * n),
      Function.Injective (joinBalanced n hn xA xB) →
      π.eval xA xB = balancedMedianBit n hn xA xB) :
    n < (stepBound m L) ^ (2 ^ (ms.length + 1)) := by
  have hε : (ms.length : ℝ) / (L : ℝ) < 1 / 2 - 0 := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have htLR : 2 * (ms.length : ℝ) < (L : ℝ) := by exact_mod_cast htL
    rw [sub_zero, div_lt_iff₀ hLpos]; linarith
  refine theorem2_det_tower_bound hL hn hnL hm hlast π hε fun hact => ?_
  unfold RoundCommProtocol.distErr expect
  have h0 : ∀ xy : HardHalf m L ms.length n × HardHalf m L ms.length n,
      (hardDist m L hL ms.length n hact hn).p xy *
        (if (comapRoundComm (hardEmbedA m L ms.length n hact hn hL)
              (hardEmbedB m L ms.length n hact hn hL) π).eval xy.1 xy.2 =
            balancedMedianBit n hn (hardEmbedA m L ms.length n hact hn hL xy.1)
              (hardEmbedB m L ms.length n hact hn hL xy.2) then (0 : ℝ) else 1) = 0 := fun xy => by
    rw [comapRoundComm_eval, hcorr _ _ (hardEmbed_injective m L ms.length n hact hn hL xy.1 xy.2)]; simp
  simp [h0]

/-- **BLP15 Theorem 2 (Public-Coin Randomized Bound via Yao Minimax):**
Any public-coin randomized `RoundCommProtocol` (`RandRoundCommProtocol`) with message schedule `ms`
(each `m_i ≤ m`, last `≥ 1` when `ms ≠ []`) computing `balancedMedianBit n hn` with worst-case
error `≤ ε` on all distinct inputs (with `4 ≤ L`, `n ≤ 2 ^ L`, `ms.length / L < 1 / 2 - ε`) must
satisfy `n < (stepBound m L) ^ (2 ^ (ms.length + 1))`. -/
theorem theorem2_rand_tower_bound {m L n : Nat} {s : Speaker} {ms : List Nat}
    (hL : 4 ≤ L) (hn : 2 ∣ n) (hnL : n ≤ 2 ^ L)
    (hm : ∀ m_i ∈ ms, m_i ≤ m) (hlast : ∀ hne : ms ≠ [], 1 ≤ ms.getLast hne)
    (R : RandRoundCommProtocol (Fin (n / 2) → Fin (2 * n)) (Fin (n / 2) → Fin (2 * n)) Bool s ms)
    {ε : ℝ} (hε : (ms.length : ℝ) / (L : ℝ) < 1 / 2 - ε)
    (hcorr : ∀ xA xB : Fin (n / 2) → Fin (2 * n),
      Function.Injective (joinBalanced n hn xA xB) →
      R.expect (fun π => if π.eval xA xB = balancedMedianBit n hn xA xB then 0 else 1) ≤ ε) :
    n < (stepBound m L) ^ (2 ^ (ms.length + 1)) := by
  by_contra hge; push Not at hge
  obtain ⟨hact, hsz⟩ := iterNextSize_active_of_ge hL hn hge
  have hnpos : 2 ≤ n := (hsz 0 (Nat.zero_le _)).2
  let gA := hardEmbedA m L ms.length n hact hn hL; let gB := hardEmbedB m L ms.length n hact hn hL
  let R' : RandRoundCommProtocol (HardHalf m L ms.length n) (HardHalf m L ms.length n) Bool s ms :=
    { entries := R.entries.map fun e => (e.1, comapRoundComm gA gB e.2)
      nonneg := fun e he => by obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; exact R.nonneg e₀ he₀
      sum_one := by
        have hfst : List.map Prod.fst (R.entries.map fun e => (e.1, comapRoundComm gA gB e.2)) =
            R.entries.map Prod.fst := by rw [List.map_map]; rfl
        rw [hfst]; exact R.sum_one }
  have hR'_err : ∀ x y : HardHalf m L ms.length n,
      R'.expect (fun π => if π.eval x y = balancedMedianBit n hn (gA x) (gB y) then 0 else 1) ≤ ε := fun x y => by
    have h := hcorr (gA x) (gB y) (hardEmbed_injective m L ms.length n hact hn hL x y)
    convert h using 1
    unfold PNP.RandomizedQueryAndCommCore.FinDist.expect; dsimp only [R']; rw [List.map_map]
    congr 1; exact List.map_congr_left fun e _ => by simp [Function.comp, comapRoundComm_eval]
  obtain ⟨π₀, hπ₀⟩ := (roundComm_yao_minimax s ms
    (fun x y => balancedMedianBit n hn (gA x) (gB y)) ε).mp ⟨R', hR'_err⟩
    (hardDist m L hL ms.length n hact hn)
  have herr_eq : π₀.distErr (hardMedianBit m L ms.length n) (hardDist m L hL ms.length n hact hn) =
      π₀.distErr (fun x y => balancedMedianBit n hn (gA x) (gB y)) (hardDist m L hL ms.length n hact hn) := by
    unfold RoundCommProtocol.distErr expect
    refine Finset.sum_congr rfl fun xy _ => ?_
    dsimp only [gA, gB]
    by_cases hp : 0 < (hardDist m L hL ms.length n hact hn).p xy
    · simp only [balancedMedianBit_hardEmbed_eq m L ms.length n hact hn hnpos hL xy.1 xy.2 hp]
    · have hp0 : (hardDist m L hL ms.length n hact hn).p xy = 0 :=
        le_antisymm (le_of_not_gt hp) ((hardDist m L hL ms.length n hact hn).nonneg xy)
      simp [hp0]
  have hlb := theorem2_fixed_depth_err_ge hL ms s n hn hnpos hnL hact hm hlast π₀ (ε := ε)
    (by rw [herr_eq]; exact hπ₀)
  linarith

/-- **BLP15 Theorem 2 (Double-Logarithmic Round Lower Bound `t ≥ log₂ log_m n - 5`):**
From `n < (stepBound m L) ^ (2 ^ (t + 1))` with `4 ≤ L ≤ m` and `2 ≤ n` (so `stepBound m L ≤ m ^ 15`),
taking logarithms base `m` and base `2` yields `Real.logb 2 (Real.logb m n) - 5 ≤ t`. -/
theorem theorem2_double_log_bound {m L n t : Nat}
    (hL : 4 ≤ L) (hLm : L ≤ m) (hn2 : 2 ≤ n)
    (htow : n < (stepBound m L) ^ (2 ^ (t + 1))) :
    Real.logb 2 (Real.logb (m : ℝ) (n : ℝ)) - 5 ≤ (t : ℝ) := by
  have hm4 : 4 ≤ m := le_trans hL hLm
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogm_pos : 0 < Real.logb (m : ℝ) (n : ℝ) := Real.logb_pos hm_gt1 (by exact_mod_cast (by omega : 1 < n))
  have hB_le_pow : stepBound m L ≤ m ^ 15 := by
    unfold stepBound branchFactor
    have hk : max 2 (200 * m * L ^ 2) ≤ 200 * m * m ^ 2 :=
      max_le (by nlinarith [Nat.pow_le_pow_left hm4 2]) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLm 2))
    have hconst : 4096 * 200 ≤ m ^ 10 := le_trans (by decide : 4096 * 200 ≤ 4 ^ 10) (Nat.pow_le_pow_left hm4 10)
    calc 4096 * max 2 (200 * m * L ^ 2) * L ^ 2
        ≤ 4096 * (200 * m * m ^ 2) * m ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hk) (Nat.pow_le_pow_left hLm 2)
      _ = (4096 * 200) * m ^ 5 := by ring
      _ ≤ m ^ 10 * m ^ 5 := Nat.mul_le_mul_right _ hconst
      _ = m ^ 15 := by ring
  have hn_lt_pow : (n : ℝ) < (m : ℝ) ^ (15 * 2 ^ (t + 1)) := by
    have h1 : n < (m ^ 15) ^ (2 ^ (t + 1)) := lt_of_lt_of_le htow (Nat.pow_le_pow_left hB_le_pow _)
    rw [← Nat.pow_mul] at h1; exact_mod_cast h1
  have hlog_lt : Real.logb (m : ℝ) (n : ℝ) < (15 * 2 ^ (t + 1) : ℝ) := by
    calc _ < Real.logb (m : ℝ) ((m : ℝ) ^ (15 * 2 ^ (t + 1))) := Real.logb_lt_logb hm_gt1 hn_pos hn_lt_pow
      _ = ((15 * 2 ^ (t + 1) : Nat) : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hm_gt1, mul_one]
      _ = 15 * 2 ^ (t + 1) := by push_cast; rfl
  have h15_le : (15 * 2 ^ (t + 1) : ℝ) ≤ (2 : ℝ) ^ (t + 5) := by
    have h2 : 16 * 2 ^ (t + 1) = 2 ^ (t + 5) := by rw [show t + 5 = (t + 1) + 4 by omega, pow_add]; norm_num; ring
    exact_mod_cast (show 15 * 2 ^ (t + 1) ≤ 2 ^ (t + 5) by omega)
  have hlog2_le : Real.logb 2 (Real.logb (m : ℝ) (n : ℝ)) ≤ ((t + 5 : Nat) : ℝ) :=
    le_trans (Real.logb_le_logb_of_le (by norm_num) hlogm_pos (le_trans hlog_lt.le h15_le))
      (by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one])
  push_cast at hlog2_le; linarith

end Lemma3AndTheorem2

end PNP.BLP15MedianBitCommLowerBoundCore
