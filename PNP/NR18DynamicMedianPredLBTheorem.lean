/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.NR18AlonBoppanaFlowerCore
import PNP.NR18NonAdaptiveCellProbeCore
import PNP.PD06InformationTransferTreeCore

/-!
# Adaptive Dynamic Lower Bounds & BST Upper Bound (`NR18` Sections 4, 5, and Appendix A)

This module proves the three flagship adaptive/non-adaptive separations and matching upper bound
from Natarajan Ramamoorthy and Rao (*CCC 2018*, `doi:10.4230/LIPIcs.CCC.2018.27`;
*ECCC TR17-040*, Sections 4, 5, and Appendix A) with zero direct `import Mathlib.*` dependencies:

1. **Section 1 — Dynamic Median Lower Bound (`Section 4`, `Claims 15–17`, `Theorem 2`):**
   - `ChronoLayout` partitioning a `t_ins`-flower's petals into `L`, alternating gray/black blocks
     `A_0, ..., A_{b-1}`, and `R` with `b = 4 * w * t_ins` and `a = ⌊p / (3 * b * (b + 1))⌋`.
   - `nr18_claim15_chronogram_core_determines`, `nr18_claim16_chronogram_prefix_sum_determined`,
     and `nr18_claim17_chronogram_entropy_step` with explicit `j ∈ Fin b` conditioning and
     repaired cardinality-sum decoding.
   - `nr18_theorem2_chrono_expected_lb` and `nr18_theorem2_median_lb` proving
     `t_med ≥ Ω(n ^ (1 / (t_ins + 1)) / (w ^ 2 * t_ins ^ 2))`.
2. **Section 2 — Predecessor Search Lower Bound (`Section 5`, `Lemma 18`, `Theorem 3`):**
   - Both the repaired even-`a` `a`-element block with `≥ a / 2` error indicator and the
     `(a + 1)`-element block with `(a / 2 + 1) * ∑ Z_i ≤ t_ins * a` disjoint cell accounting,
     plus `a ≥ 32` even threshold and `O(1)`-overhead `Z`-subset encoding (`nr18_lemma18_*`,
     `nr18_theorem3_nonadapt_pred_lb`).
3. **Section 3 — Balanced Binary Search Tree Upper Bound (`Appendix A`, `Theorem 19`):**
   - Explicit `bstDS h` over universe `Fin (2 ^ h)` with word size `w = h`, non-adaptive
     `insert`, `delete`, and `pred` in `4 * h + 1` cells, adaptive `min` and `median` in
     `≤ 2 * h + 2` probes, and full `CorrectSetDS (bstDS h)` proof (`nr18_theorem19_bst_ub`).
-/

set_option autoImplicit false

namespace PNP.NR18DynamicMedianPredLBTheorem

open scoped BigOperators
open Real
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.NR18AlonBoppanaFlowerCore
open PNP.NR18NonAdaptiveCellProbeCore
open PNP.PD06InformationTransferTreeCore

/-! ## Section 1: Adaptive Median Lower Bound with Non-Adaptive Insertions (`Theorem 2`) -/

section Theorem2MedianChronogram

/-- Index of the `k`-th lower padding element in `Fin p`. -/
def chronoLowIdx (p : ℕ) (k : Fin (p / 3)) : Fin p :=
  ⟨k.val, by have := k.isLt; omega⟩

/-- Index of the `(ℓ, i)`-th gray element (`ℓ : Fin b`, `i : Fin a`) inside `A_ℓ ⊆ Fin p`. -/
def chronoGrayIdx (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ : Fin b) (i : Fin a) : Fin p :=
  ⟨p / 3 + ℓ.val * (a + a * b) + i.val, by
    have hℓ : ℓ.val + 1 ≤ b := ℓ.isLt
    have hi : i.val < a := i.isLt
    have h1 : ℓ.val * (a + a * b) + i.val < (ℓ.val + 1) * (a + a * b) := by
      rw [add_mul, one_mul]
      omega
    have h2 : (ℓ.val + 1) * (a + a * b) ≤ b * (a + a * b) :=
      Nat.mul_le_mul_right _ hℓ
    have h3 : b * (a + a * b) = a * b * (b + 1) := by ring
    omega⟩

/-- Index of the `(ℓ, r)`-th black (`T`) element (`ℓ : Fin b`, `r : Fin (a * b)`) in `A_ℓ ⊆ Fin p`. -/
def chronoBlackIdx (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ : Fin b) (r : Fin (a * b)) : Fin p :=
  ⟨p / 3 + ℓ.val * (a + a * b) + a + r.val, by
    have hℓ : ℓ.val + 1 ≤ b := ℓ.isLt
    have hr : r.val < a * b := r.isLt
    have h1 : ℓ.val * (a + a * b) + a + r.val < (ℓ.val + 1) * (a + a * b) := by
      rw [add_mul, one_mul]
      omega
    have h2 : (ℓ.val + 1) * (a + a * b) ≤ b * (a + a * b) :=
      Nat.mul_le_mul_right _ hℓ
    have h3 : b * (a + a * b) = a * b * (b + 1) := by ring
    omega⟩

/-- Index of the `k`-th upper padding element in `Fin p`. -/
def chronoHighIdx (p : ℕ) (k : Fin (p / 3)) : Fin p :=
  ⟨2 * (p / 3) + k.val, by have := k.isLt; omega⟩

/-- Ordering between lower padding and gray elements. -/
theorem chronoLowIdx_lt_grayIdx (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (k : Fin (p / 3)) (ℓ : Fin b) (i : Fin a) :
    chronoLowIdx p k < chronoGrayIdx a b p hfit ℓ i := by
  change k.val < p / 3 + ℓ.val * (a + a * b) + i.val
  have := k.isLt
  omega

/-- Ordering between lower padding and black elements. -/
theorem chronoLowIdx_lt_blackIdx (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (k : Fin (p / 3)) (ℓ : Fin b) (r : Fin (a * b)) :
    chronoLowIdx p k < chronoBlackIdx a b p hfit ℓ r := by
  change k.val < p / 3 + ℓ.val * (a + a * b) + a + r.val
  have := k.isLt
  omega

/-- Ordering between gray elements and upper padding. -/
theorem chronoGrayIdx_lt_highIdx (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ : Fin b) (i : Fin a) (k : Fin (p / 3)) :
    chronoGrayIdx a b p hfit ℓ i < chronoHighIdx p k := by
  change p / 3 + ℓ.val * (a + a * b) + i.val < 2 * (p / 3) + k.val
  have hℓ : ℓ.val + 1 ≤ b := ℓ.isLt
  have hi : i.val < a := i.isLt
  have h1 : ℓ.val * (a + a * b) + i.val < (ℓ.val + 1) * (a + a * b) := by
    rw [add_mul, one_mul]; omega
  have h2 : (ℓ.val + 1) * (a + a * b) ≤ b * (a + a * b) := Nat.mul_le_mul_right _ hℓ
  have h3 : b * (a + a * b) = a * b * (b + 1) := by ring
  omega

/-- Ordering between black elements and upper padding. -/
theorem chronoBlackIdx_lt_highIdx (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ : Fin b) (r : Fin (a * b)) (k : Fin (p / 3)) :
    chronoBlackIdx a b p hfit ℓ r < chronoHighIdx p k := by
  change p / 3 + ℓ.val * (a + a * b) + a + r.val < 2 * (p / 3) + k.val
  have hℓ : ℓ.val + 1 ≤ b := ℓ.isLt
  have hr : r.val < a * b := r.isLt
  have h1 : ℓ.val * (a + a * b) + a + r.val < (ℓ.val + 1) * (a + a * b) := by
    rw [add_mul, one_mul]; omega
  have h2 : (ℓ.val + 1) * (a + a * b) ≤ b * (a + a * b) := Nat.mul_le_mul_right _ hℓ
  have h3 : b * (a + a * b) = a * b * (b + 1) := by ring
  omega

/-- Ordering between gray elements and black elements in `Fin p`. -/
theorem chronoGrayIdx_lt_blackIdx_iff (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ₁ ℓ₂ : Fin b) (i : Fin a) (r : Fin (a * b)) :
    chronoGrayIdx a b p hfit ℓ₁ i < chronoBlackIdx a b p hfit ℓ₂ r ↔ ℓ₁.val ≤ ℓ₂.val := by
  change p / 3 + ℓ₁.val * (a + a * b) + i.val < p / 3 + ℓ₂.val * (a + a * b) + a + r.val ↔
    ℓ₁.val ≤ ℓ₂.val
  have hi : i.val < a := i.isLt
  have hr : r.val < a * b := r.isLt
  constructor
  · intro hlt
    by_contra hgt
    have hle : ℓ₂.val + 1 ≤ ℓ₁.val := by omega
    have hmul : (ℓ₂.val + 1) * (a + a * b) ≤ ℓ₁.val * (a + a * b) :=
      Nat.mul_le_mul_right _ hle
    rw [add_mul, one_mul] at hmul
    omega
  · intro hle
    have hmul : ℓ₁.val * (a + a * b) ≤ ℓ₂.val * (a + a * b) := Nat.mul_le_mul_right _ hle
    omega

/-- Ordering between two black elements in `Fin p`. -/
theorem chronoBlackIdx_lt_iff (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ₁ ℓ₂ : Fin b) (r₁ r₂ : Fin (a * b)) :
    chronoBlackIdx a b p hfit ℓ₁ r₁ < chronoBlackIdx a b p hfit ℓ₂ r₂ ↔
      ℓ₁.val < ℓ₂.val ∨ (ℓ₁.val = ℓ₂.val ∧ r₁.val < r₂.val) := by
  change p / 3 + ℓ₁.val * (a + a * b) + a + r₁.val <
      p / 3 + ℓ₂.val * (a + a * b) + a + r₂.val ↔
    ℓ₁.val < ℓ₂.val ∨ (ℓ₁.val = ℓ₂.val ∧ r₁.val < r₂.val)
  have hr₁ : r₁.val < a * b := r₁.isLt
  have hr₂ : r₂.val < a * b := r₂.isLt
  constructor
  · intro hlt
    rcases lt_trichotomy ℓ₁.val ℓ₂.val with h | h | h
    · exact Or.inl h
    · right; refine ⟨h, ?_⟩; rw [h] at hlt; omega
    · exfalso
      have hmul : (ℓ₂.val + 1) * (a + a * b) ≤ ℓ₁.val * (a + a * b) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at hmul
      omega
  · rintro (hlt | ⟨heq, hlt⟩)
    · have hmul : (ℓ₁.val + 1) * (a + a * b) ≤ ℓ₂.val * (a + a * b) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at hmul
      omega
    · rw [heq]; omega

/-- Ordering between two gray elements in `Fin p`. -/
theorem chronoGrayIdx_lt_iff (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ₁ ℓ₂ : Fin b) (i₁ i₂ : Fin a) :
    chronoGrayIdx a b p hfit ℓ₁ i₁ < chronoGrayIdx a b p hfit ℓ₂ i₂ ↔
      ℓ₁.val < ℓ₂.val ∨ (ℓ₁.val = ℓ₂.val ∧ i₁.val < i₂.val) := by
  change p / 3 + ℓ₁.val * (a + a * b) + i₁.val < p / 3 + ℓ₂.val * (a + a * b) + i₂.val ↔
    ℓ₁.val < ℓ₂.val ∨ (ℓ₁.val = ℓ₂.val ∧ i₁.val < i₂.val)
  have hi₁ : i₁.val < a := i₁.isLt
  have hi₂ : i₂.val < a := i₂.isLt
  constructor
  · intro hlt
    rcases lt_trichotomy ℓ₁.val ℓ₂.val with h | h | h
    · exact Or.inl h
    · right; refine ⟨h, ?_⟩; rw [h] at hlt; omega
    · exfalso
      have hmul : (ℓ₂.val + 1) * (a + a * b) ≤ ℓ₁.val * (a + a * b) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at hmul
      omega
  · rintro (hlt | ⟨heq, hlt⟩)
    · have hmul : (ℓ₁.val + 1) * (a + a * b) ≤ ℓ₂.val * (a + a * b) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at hmul
      omega
    · rw [heq]; omega

/-- All gray indices are pairwise distinct from all black indices. -/
theorem chronoGrayIdx_ne_blackIdx (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (ℓ₁ ℓ₂ : Fin b) (i : Fin a) (r : Fin (a * b)) :
    chronoGrayIdx a b p hfit ℓ₁ i ≠ chronoBlackIdx a b p hfit ℓ₂ r := by
  by_cases hle : ℓ₁.val ≤ ℓ₂.val
  · exact ne_of_lt ((chronoGrayIdx_lt_blackIdx_iff a b p hfit ℓ₁ ℓ₂ i r).mpr hle)
  · intro heq
    have hval : (chronoGrayIdx a b p hfit ℓ₁ i).val = (chronoBlackIdx a b p hfit ℓ₂ r).val :=
      congrArg Fin.val heq
    change p / 3 + ℓ₁.val * (a + a * b) + i.val = p / 3 + ℓ₂.val * (a + a * b) + a + r.val at hval
    have hm : (ℓ₂.val + 1) * (a + a * b) ≤ ℓ₁.val * (a + a * b) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at hm
    have hr : r.val < a * b := r.isLt
    omega

/-- Injectivity of `chronoBlackIdx` in `(ℓ, r)`. -/
theorem chronoBlackIdx_inj (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3) :
    Function.Injective (fun p' : Fin b × Fin (a * b) => chronoBlackIdx a b p hfit p'.1 p'.2) := by
  rintro ⟨ℓ₁, r₁⟩ ⟨ℓ₂, r₂⟩ heq
  dsimp only at heq
  have h1 : ¬ chronoBlackIdx a b p hfit ℓ₁ r₁ < chronoBlackIdx a b p hfit ℓ₂ r₂ := by
    rw [heq]; exact lt_irrefl _
  have h2 : ¬ chronoBlackIdx a b p hfit ℓ₂ r₂ < chronoBlackIdx a b p hfit ℓ₁ r₁ := by
    rw [heq]; exact lt_irrefl _
  rw [chronoBlackIdx_lt_iff] at h1 h2
  have hℓ : ℓ₁.val = ℓ₂.val := by omega
  have hr : r₁.val = r₂.val := by omega
  exact Prod.ext (Fin.ext hℓ) (Fin.ext hr)

/-- Injectivity of `chronoGrayIdx` in `(ℓ, i)`. -/
theorem chronoGrayIdx_inj (a b p : ℕ) (hfit : a * b * (b + 1) ≤ p / 3) :
    Function.Injective (fun p' : Fin b × Fin a => chronoGrayIdx a b p hfit p'.1 p'.2) := by
  rintro ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩ heq
  dsimp only at heq
  have h1 : ¬ chronoGrayIdx a b p hfit ℓ₁ i₁ < chronoGrayIdx a b p hfit ℓ₂ i₂ := by
    rw [heq]; exact lt_irrefl _
  have h2 : ¬ chronoGrayIdx a b p hfit ℓ₂ i₂ < chronoGrayIdx a b p hfit ℓ₁ i₁ := by
    rw [heq]; exact lt_irrefl _
  rw [chronoGrayIdx_lt_iff] at h1 h2
  have hℓ : ℓ₁.val = ℓ₂.val := by omega
  have hi : i₁.val = i₂.val := by omega
  exact Prod.ext (Fin.ext hℓ) (Fin.ext hi)

/-- List of all black (`T`) elements in the chronogram. -/
def chronoBlackList {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) : List (Fin n) :=
  (List.finRange b).flatMap fun ℓ =>
    (List.finRange (a * b)).map fun r => petals (chronoBlackIdx a b p hfit ℓ r)

/-- List of selected gray elements for row `i` given `row : Fin b → Bool`. -/
def chronoGrayRowList {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (i : Fin a) (row : Fin b → Bool) : List (Fin n) :=
  (List.finRange b).filterMap fun ℓ =>
    if row ℓ then some (petals (chronoGrayIdx a b p hfit ℓ i)) else none

/-- Phase 1 insertion list for rows `< upto` (after `T`). -/
def chronoPhase1PrefixOps {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (upto : ℕ) (ω₁ : Fin a → Fin b → Bool) : List (SetOp n) :=
  insertListOps (chronoBlackList petals hfit) ++
    ((List.finRange a).take upto).flatMap fun i' =>
      insertListOps (chronoGrayRowList petals hfit i' (ω₁ i'))

/-- Phase 1 insertion list for rows `> i`. -/
def chronoPhase1SuffixOps {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (i : Fin a) (ω₁ : Fin a → Fin b → Bool) : List (SetOp n) :=
  ((List.finRange a).drop (i.val + 1)).flatMap fun i' =>
    insertListOps (chronoGrayRowList petals hfit i' (ω₁ i'))

/-- Full Phase 1 insertion list (`T`, then `S_0, ..., S_{a-1}`). -/
def chronoPhase1Ops {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (ω₁ : Fin a → Fin b → Bool) : List (SetOp n) :=
  insertListOps (chronoBlackList petals hfit) ++
    (List.finRange a).flatMap fun i' =>
      insertListOps (chronoGrayRowList petals hfit i' (ω₁ i'))

/-- List `flatMap` congruence over elements actually in the list. -/
theorem flatMap_congr_mem {α β : Type*} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.flatMap_cons]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Split a sum over `Fin a` into term `i` plus the sum over `{k : Fin a // k ≠ i}`. -/
theorem sum_fin_split_at {a : ℕ} (i : Fin a) (f : Fin a → ℕ) :
    (∑ k : Fin a, f k) = f i + ∑ k : {k : Fin a // k ≠ i}, f k.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.sum_bij (fun k _ => k.1)
    (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
    (fun k₁ _ k₂ _ h => Subtype.ext h)
    (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Phase 1 decomposes into `prefix i ++ S_i ++ suffix i`. -/
theorem chronoPhase1Ops_split {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (i : Fin a) (ω₁ : Fin a → Fin b → Bool) :
    chronoPhase1Ops petals hfit ω₁ =
      (chronoPhase1PrefixOps petals hfit i.val ω₁ ++
        insertListOps (chronoGrayRowList petals hfit i (ω₁ i))) ++
        chronoPhase1SuffixOps petals hfit i ω₁ := by
  unfold chronoPhase1Ops chronoPhase1PrefixOps chronoPhase1SuffixOps
  rw [List.append_assoc, List.append_assoc]
  congr 1
  have hsplit : List.finRange a =
      (List.finRange a).take i.val ++ i :: (List.finRange a).drop (i.val + 1) := by
    have hi_len : i.val < (List.finRange a).length := by simp [i.isLt]
    have h1 := (List.take_append_drop i.val (List.finRange a)).symm
    have hdrop : (List.finRange a).drop i.val = i :: (List.finRange a).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hi_len]
      simp
    rwa [hdrop] at h1
  conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_cons]

/-- Exact Phase 1 subset `U(ω₁) = T ∪ S(ω₁)` in `Finset (Fin n)`. -/
noncomputable def chronoPhase1Set {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (ω₁ : Fin a → Fin b → Bool) : Finset (Fin n) :=
  let T : Finset (Fin n) := (Finset.univ : Finset (Fin b × Fin (a * b))).image
    fun pr => petals (chronoBlackIdx a b p hfit pr.1 pr.2)
  let G : Finset (Fin n) :=
    ((Finset.univ : Finset (Fin b × Fin a)).filter fun ℓi => ω₁ ℓi.2 ℓi.1 = true).image
      fun ℓi => petals (chronoGrayIdx a b p hfit ℓi.1 ℓi.2)
  T ∪ G

/-- Reference execution of `chronoPhase1Ops` yields `chronoPhase1Set`. -/
theorem runSetOps_chronoPhase1Ops {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (ω₁ : Fin a → Fin b → Bool) :
    (runSetOps (∅ : Finset (Fin n)) (chronoPhase1Ops petals hfit ω₁)).1 =
      chronoPhase1Set petals hfit ω₁ := by
  unfold chronoPhase1Ops chronoPhase1Set
  rw [runSetOps_append]
  dsimp only
  rw [runSetOps_insertListOps, Finset.empty_union]
  have hfold : ∀ (rows : List (Fin a)) (U : Finset (Fin n)),
      (runSetOps U (rows.flatMap fun i' => insertListOps (chronoGrayRowList petals hfit i' (ω₁ i')))).1 =
        U ∪ (rows.toFinset.biUnion fun i' =>
          ((Finset.univ.filter fun ℓ : Fin b => ω₁ i' ℓ = true).image
            fun ℓ => petals (chronoGrayIdx a b p hfit ℓ i'))) := by
    intro rows
    induction rows with
    | nil =>
        intro U
        simp [runSetOps]
    | cons r rest ih =>
        intro U
        rw [List.flatMap_cons, runSetOps_append, ih, runSetOps_insertListOps]
        ext x
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_biUnion, Finset.mem_insert,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        unfold chronoGrayRowList
        simp only [List.mem_filterMap, List.mem_finRange, true_and]
        constructor
        · rintro ((hxU | ⟨ℓ, hℓ⟩) | ⟨r', hr', ℓ, hℓ, rfl⟩)
          · exact Or.inl hxU
          · split_ifs at hℓ with hrow
            exact Or.inr ⟨r, Or.inl rfl, ℓ, hrow, by simpa using hℓ⟩
          · exact Or.inr ⟨r', Or.inr hr', ℓ, hℓ, rfl⟩
        · rintro (hxU | ⟨r', rfl | hr', ℓ, hrow, rfl⟩)
          · exact Or.inl (Or.inl hxU)
          · left; right; exact ⟨ℓ, by simp [hrow]⟩
          · exact Or.inr ⟨r', hr', ℓ, hrow, rfl⟩
  rw [hfold]
  ext x
  simp only [Finset.mem_union, List.mem_toFinset, chronoBlackList, List.mem_flatMap,
    List.mem_finRange, List.mem_map, true_and, Finset.mem_image, Finset.mem_univ,
    Finset.mem_biUnion, Finset.mem_filter, Prod.exists, List.toFinset_finRange]
  constructor
  · rintro (⟨ℓ, r, rfl⟩ | ⟨i, ℓ, hrow, rfl⟩)
    · exact Or.inl ⟨ℓ, r, rfl⟩
    · exact Or.inr ⟨ℓ, i, hrow, rfl⟩
  · rintro (⟨ℓ, r, rfl⟩ | ⟨ℓ, i, hrow, rfl⟩)
    · exact Or.inl ⟨ℓ, r, rfl⟩
    · exact Or.inr ⟨i, ℓ, hrow, rfl⟩

/-- Number of selected gray bits up through block `j` (`∑_{ℓ ≤ j} ∑_{i} ω₁ i ℓ`). -/
def chronoPrefixGrayCount {a b : ℕ} (ω₁ : Fin a → Fin b → Bool) (j : Fin b) : ℕ :=
  ∑ ℓ : Fin b, if ℓ.val ≤ j.val then ∑ i : Fin a, (if ω₁ i ℓ then 1 else 0) else 0

/-- Total number of elements in `chronoPhase1Set` (depends only on `∑_i |S_i|`). -/
theorem chronoPhase1Set_card {n a b p : ℕ} (petals : Fin p → Fin n)
    (hmono : StrictMono petals) (hfit : a * b * (b + 1) ≤ p / 3) (ω₁ : Fin a → Fin b → Bool) :
    (chronoPhase1Set petals hfit ω₁).card =
      b * (a * b) + ∑ i : Fin a, ∑ ℓ : Fin b, (if ω₁ i ℓ then 1 else 0) := by
  unfold chronoPhase1Set
  let T := (Finset.univ : Finset (Fin b × Fin (a * b))).image
    fun pr => petals (chronoBlackIdx a b p hfit pr.1 pr.2)
  let G := ((Finset.univ : Finset (Fin b × Fin a)).filter fun ℓi => ω₁ ℓi.2 ℓi.1 = true).image
    fun ℓi => petals (chronoGrayIdx a b p hfit ℓi.1 ℓi.2)
  have hdisj : Disjoint T G := by
    rw [Finset.disjoint_left]
    intro x hxT hxG
    rcases Finset.mem_image.mp hxT with ⟨⟨ℓ₁, r₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hxG with ⟨⟨ℓ₂, i₂⟩, _, heq⟩
    dsimp only at heq
    exact chronoGrayIdx_ne_blackIdx a b p hfit ℓ₂ ℓ₁ i₂ r₁ (hmono.injective heq)
  have hTcard : T.card = b * (a * b) := by
    dsimp only [T]
    have hinj : Function.Injective (fun pr : Fin b × Fin (a * b) =>
        petals (chronoBlackIdx a b p hfit pr.1 pr.2)) :=
      fun p₁ p₂ heq => chronoBlackIdx_inj a b p hfit (hmono.injective heq)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hGcard : G.card = ∑ i : Fin a, ∑ ℓ : Fin b, (if ω₁ i ℓ then 1 else 0) := by
    dsimp only [G]
    have hinj : Function.Injective (fun ℓi : Fin b × Fin a =>
        petals (chronoGrayIdx a b p hfit ℓi.1 ℓi.2)) :=
      fun p₁ p₂ heq => chronoGrayIdx_inj a b p hfit (hmono.injective heq)
    rw [Finset.card_image_of_injective _ hinj]
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
  rw [Finset.card_union_of_disjoint hdisj, hTcard, hGcard]

/-- Cardinality of `chronoPhase1Set` never exceeds `p / 3` (since `a * b * (b + 1) ≤ p / 3`). -/
theorem chronoPhase1Set_card_le {n a b p : ℕ} (petals : Fin p → Fin n)
    (hmono : StrictMono petals) (hfit : a * b * (b + 1) ≤ p / 3) (ω₁ : Fin a → Fin b → Bool) :
    (chronoPhase1Set petals hfit ω₁).card ≤ p / 3 := by
  rw [chronoPhase1Set_card petals hmono hfit ω₁]
  have hG : (∑ i : Fin a, ∑ ℓ : Fin b, if ω₁ i ℓ then 1 else 0) ≤ a * b := by
    calc
      (∑ i : Fin a, ∑ ℓ : Fin b, if ω₁ i ℓ then 1 else 0)
          ≤ ∑ _i : Fin a, ∑ _ℓ : Fin b, 1 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ℓ _ => ?_
            split_ifs <;> omega
      _ = a * b := by simp
  have hsum : b * (a * b) + a * b = a * b * (b + 1) := by ring
  omega

/-- Number of elements of `chronoPhase1Set` strictly smaller than `petals (chronoBlackIdx ... j r)`. -/
theorem rankIn_chronoPhase1Set_black {n a b p : ℕ} (petals : Fin p → Fin n)
    (hmono : StrictMono petals) (hfit : a * b * (b + 1) ≤ p / 3)
    (ω₁ : Fin a → Fin b → Bool) (j : Fin b) (r : Fin (a * b)) :
    rankIn (chronoPhase1Set petals hfit ω₁) (petals (chronoBlackIdx a b p hfit j r)) =
      j.val * (a * b) + chronoPrefixGrayCount ω₁ j + r.val := by
  unfold rankIn chronoPhase1Set
  let e := petals (chronoBlackIdx a b p hfit j r)
  let T := (Finset.univ : Finset (Fin b × Fin (a * b))).image
    fun pr => petals (chronoBlackIdx a b p hfit pr.1 pr.2)
  let G := ((Finset.univ : Finset (Fin b × Fin a)).filter fun ℓi => ω₁ ℓi.2 ℓi.1 = true).image
    fun ℓi => petals (chronoGrayIdx a b p hfit ℓi.1 ℓi.2)
  have hdisj : Disjoint (T.filter (· < e)) (G.filter (· < e)) := by
    rw [Finset.disjoint_left]
    intro x hxT hxG
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hxT).1 with ⟨⟨ℓ₁, r₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hxG).1 with ⟨⟨ℓ₂, i₂⟩, _, heq⟩
    dsimp only at heq
    exact chronoGrayIdx_ne_blackIdx a b p hfit ℓ₂ ℓ₁ i₂ r₁ (hmono.injective heq)
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hTlt : (T.filter (· < e)).card = j.val * (a * b) + r.val := by
    have hdom : ((Finset.univ : Finset (Fin b × Fin (a * b))).filter fun pr =>
        pr.1.val < j.val ∨ (pr.1.val = j.val ∧ pr.2.val < r.val)).card =
        j.val * (a * b) + r.val := by
      have heq_f : ((Finset.univ : Finset (Fin b × Fin (a * b))).filter fun pr =>
          pr.1.val < j.val ∨ (pr.1.val = j.val ∧ pr.2.val < r.val)) =
          ((Finset.univ.filter fun ℓ : Fin b => ℓ.val < j.val) ×ˢ Finset.univ) ∪
          ({j} ×ˢ (Finset.univ.filter fun r' : Fin (a * b) => r'.val < r.val)) := by
        ext ⟨ℓ, r'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton]
        constructor
        · rintro (hlt | ⟨hℓj, hrj⟩)
          · exact Or.inl ⟨hlt, trivial⟩
          · exact Or.inr ⟨Fin.ext hℓj, hrj⟩
        · rintro (⟨hlt, _⟩ | ⟨rfl, hrj⟩)
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, hrj⟩
      have hdisj2 : Disjoint ((Finset.univ.filter fun ℓ : Fin b => ℓ.val < j.val) ×ˢ Finset.univ)
          ({j} ×ˢ (Finset.univ.filter fun r' : Fin (a * b) => r'.val < r.val)) := by
        rw [Finset.disjoint_left]
        rintro ⟨ℓ, r'⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at h1 h2
        rw [h2.1] at h1
        omega
      rw [heq_f, Finset.card_union_of_disjoint hdisj2, Finset.card_product, Finset.card_product,
        Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fin]
      have hc1 : (Finset.univ.filter fun ℓ : Fin b => ℓ.val < j.val).card = j.val := by
        conv_rhs => rw [← Finset.card_range j.val]
        refine Finset.card_bij (fun (ℓ : Fin b) _ => ℓ.val)
          (fun ℓ hℓ => Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2)
          (fun ℓ₁ _ ℓ₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      have hc2 : (Finset.univ.filter fun r' : Fin (a * b) => r'.val < r.val).card = r.val := by
        conv_rhs => rw [← Finset.card_range r.val]
        refine Finset.card_bij (fun (r' : Fin (a * b)) _ => r'.val)
          (fun r' hr' => Finset.mem_range.mpr (Finset.mem_filter.mp hr').2)
          (fun r₁ _ r₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) r.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hc1, hc2]
    rw [← hdom]
    symm
    refine Finset.card_bij
      (s := (Finset.univ : Finset (Fin b × Fin (a * b))).filter fun pr =>
        pr.1.val < j.val ∨ (pr.1.val = j.val ∧ pr.2.val < r.val))
      (t := T.filter (· < e))
      (fun (pr : Fin b × Fin (a * b)) _ => petals (chronoBlackIdx a b p hfit pr.1 pr.2))
      ?_ ?_ ?_
    · intro pr hpr
      have hlt := (Finset.mem_filter.mp hpr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨pr, Finset.mem_univ _, rfl⟩, ?_⟩
      exact hmono ((chronoBlackIdx_lt_iff a b p hfit pr.1 j pr.2 r).mpr hlt)
    · intro p₁ _ p₂ _ heq
      exact chronoBlackIdx_inj a b p hfit (hmono.injective heq)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxT, hxe⟩
      dsimp only [T] at hxT
      rcases Finset.mem_image.mp hxT with ⟨pr, _, rfl⟩
      have hlt := (chronoBlackIdx_lt_iff a b p hfit pr.1 j pr.2 r).mp (hmono.lt_iff_lt.mp hxe)
      exact ⟨pr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  have hGlt : (G.filter (· < e)).card = chronoPrefixGrayCount ω₁ j := by
    have hdom : ((Finset.univ : Finset (Fin b × Fin a)).filter fun ℓi =>
        ω₁ ℓi.2 ℓi.1 = true ∧ ℓi.1.val ≤ j.val).card = chronoPrefixGrayCount ω₁ j := by
      unfold chronoPrefixGrayCount
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hle : ℓ.val ≤ j.val
      · simp only [hle, ↓reduceIte, and_true]
      · simp [hle]
    rw [← hdom]
    symm
    refine Finset.card_bij
      (s := (Finset.univ : Finset (Fin b × Fin a)).filter fun ℓi =>
        ω₁ ℓi.2 ℓi.1 = true ∧ ℓi.1.val ≤ j.val)
      (t := G.filter (· < e))
      (fun (ℓi : Fin b × Fin a) _ => petals (chronoGrayIdx a b p hfit ℓi.1 ℓi.2))
      ?_ ?_ ?_
    · intro ℓi hℓi
      have hmem := (Finset.mem_filter.mp hℓi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ℓi,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1⟩, rfl⟩, ?_⟩
      exact hmono ((chronoGrayIdx_lt_blackIdx_iff a b p hfit ℓi.1 j ℓi.2 r).mpr hmem.2)
    · intro p₁ _ p₂ _ heq
      exact chronoGrayIdx_inj a b p hfit (hmono.injective heq)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxG, hxe⟩
      dsimp only [G] at hxG
      rcases Finset.mem_image.mp hxG with ⟨ℓi, hℓi, rfl⟩
      have hrow := (Finset.mem_filter.mp hℓi).2
      have hle := (chronoGrayIdx_lt_blackIdx_iff a b p hfit ℓi.1 j ℓi.2 r).mp
        (hmono.lt_iff_lt.mp hxe)
      exact ⟨ℓi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow, hle⟩, rfl⟩
  rw [hTlt, hGlt]
  omega

/-- Target `0`-indexed rank `k₀ = a - 1 + j * (a + a * b)` for block `j : Fin b`. -/
def chronoTargetRank (a b : ℕ) (j : Fin b) : ℕ :=
  (a - 1) + j.val * (a + a * b)

/-- `chronoTargetRank a b j < (chronoPhase1Set ...).card` holds for EVERY `ω₁` when `1 ≤ a`. -/
theorem chronoTargetRank_lt_card {n a b p : ℕ} (ha : 1 ≤ a) (petals : Fin p → Fin n)
    (hmono : StrictMono petals) (hfit : a * b * (b + 1) ≤ p / 3)
    (ω₁ : Fin a → Fin b → Bool) (j : Fin b) :
    chronoTargetRank a b j < (chronoPhase1Set petals hfit ω₁).card := by
  rw [chronoPhase1Set_card petals hmono hfit ω₁]
  unfold chronoTargetRank
  have hj : j.val + 1 ≤ b := j.isLt
  have h1 : (a - 1) + j.val * (a + a * b) < b * (a * b) := by
    have hja : (j.val + 1) * a = j.val * a + a := by ring
    have hba : (j.val + 1) * a ≤ b * a := Nat.mul_le_mul_right a hj
    have hjb : j.val * (a + a * b) = j.val * a + j.val * (a * b) := by ring
    have hba2 : (j.val + 1) * (a * b) ≤ b * (a * b) := Nat.mul_le_mul_right (a * b) hj
    have hba2_eq : (j.val + 1) * (a * b) = j.val * (a * b) + a * b := by ring
    have hcomm : b * a = a * b := by ring
    omega
  omega

/-- Explicit decoder mapping `(e, j)` to `chronoPrefixGrayCount ω₁ j` (`NR18 Claim 16`). -/
def decodePrefixGrayCount {n a b p : ℕ} (petals : Fin p → Fin n)
    (hfit : a * b * (b + 1) ≤ p / 3) (e : Option (Fin n)) (j : Fin b) : ℕ :=
  match (List.finRange (a * b)).find?
      fun r => decide (some (petals (chronoBlackIdx a b p hfit j r)) = e) with
  | some r => (j.val + 1) * a - 1 - r.val
  | none => (j.val + 1) * a

/-- **NR18 Claim 16 (`nr18_claim16_chronogram_prefix_sum_determined`):**
For `1 ≤ a`, `setKth (chronoPhase1Set petals hfit ω₁) (chronoTargetRank a b j)` and `j` determine
`chronoPrefixGrayCount ω₁ j` (`∑_{ℓ ≤ j} ∑_i ω₁ i ℓ`), covering both the `T ∩ A_j` case and the
boundary case where all gray elements up through block `j` are present. -/
theorem nr18_claim16_chronogram_prefix_sum_determined {n a b p : ℕ} (ha : 1 ≤ a)
    (petals : Fin p → Fin n) (hmono : StrictMono petals) (hfit : a * b * (b + 1) ≤ p / 3)
    (ω₁ : Fin a → Fin b → Bool) (j : Fin b) :
    decodePrefixGrayCount petals hfit
      (setKth (chronoPhase1Set petals hfit ω₁) (chronoTargetRank a b j)) j =
      chronoPrefixGrayCount ω₁ j := by
  unfold decodePrefixGrayCount
  have hG_le : chronoPrefixGrayCount ω₁ j ≤ (j.val + 1) * a := by
    unfold chronoPrefixGrayCount
    calc
      ∑ ℓ : Fin b, (if ℓ.val ≤ j.val then ∑ i : Fin a, (if ω₁ i ℓ then 1 else 0) else 0)
          ≤ ∑ ℓ : Fin b, (if ℓ.val ≤ j.val then a else 0) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            split_ifs
            · calc
                ∑ i : Fin a, (if ω₁ i ℓ then 1 else 0) ≤ ∑ _i : Fin a, 1 :=
                  Finset.sum_le_sum fun i _ => by split_ifs <;> omega
                _ = a := by simp
            · exact le_rfl
      _ = (Finset.univ.filter fun ℓ : Fin b => ℓ.val ≤ j.val).card * a := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = (j.val + 1) * a := by
            congr 1
            rw [← Finset.card_range (j.val + 1)]
            refine Finset.card_bij (fun (ℓ : Fin b) _ => ℓ.val)
              (fun ℓ hℓ => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hℓ).2; omega))
              (fun ℓ₁ _ ℓ₂ _ h => Fin.ext h)
              (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; have := j.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ j.val by
                  have := Finset.mem_range.mp hk; omega⟩,
                rfl⟩)
  cases hfind : (List.finRange (a * b)).find?
      fun r => decide (some (petals (chronoBlackIdx a b p hfit j r)) =
        setKth (chronoPhase1Set petals hfit ω₁) (chronoTargetRank a b j)) with
  | some r =>
      dsimp only
      have hsat := List.find?_some (p := fun r =>
        decide (some (petals (chronoBlackIdx a b p hfit j r)) =
          setKth (chronoPhase1Set petals hfit ω₁) (chronoTargetRank a b j))) hfind
      have heq : setKth (chronoPhase1Set petals hfit ω₁) (chronoTargetRank a b j) =
          some (petals (chronoBlackIdx a b p hfit j r)) := (of_decide_eq_true hsat).symm
      have hrank := ((setKth_eq_some_iff _ _ _).mp heq).2
      rw [rankIn_chronoPhase1Set_black petals hmono hfit ω₁ j r] at hrank
      unfold chronoTargetRank at hrank
      have hmul : j.val * (a + a * b) = j.val * a + j.val * (a * b) := by ring
      have hja : (j.val + 1) * a = j.val * a + a := by ring
      omega
  | none =>
      by_contra hne
      dsimp only at hne
      have hlt : chronoPrefixGrayCount ω₁ j < (j.val + 1) * a := Nat.lt_of_le_of_ne hG_le (Ne.symm hne)
      have hr_lt : (j.val + 1) * a - 1 - chronoPrefixGrayCount ω₁ j < a * b := by
        have hj : j.val + 1 ≤ b := j.isLt
        have h1 : (j.val + 1) * a ≤ b * a := Nat.mul_le_mul_right _ hj
        have hcomm : b * a = a * b := by ring
        omega
      let r : Fin (a * b) := ⟨(j.val + 1) * a - 1 - chronoPrefixGrayCount ω₁ j, hr_lt⟩
      have hmemU : petals (chronoBlackIdx a b p hfit j r) ∈ chronoPhase1Set petals hfit ω₁ := by
        unfold chronoPhase1Set
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, r), Finset.mem_univ _, rfl⟩)
      have hrank : rankIn (chronoPhase1Set petals hfit ω₁) (petals (chronoBlackIdx a b p hfit j r)) =
          chronoTargetRank a b j := by
        rw [rankIn_chronoPhase1Set_black petals hmono hfit ω₁ j r]
        unfold chronoTargetRank
        dsimp only [r]
        have hmul : j.val * (a + a * b) = j.val * a + j.val * (a * b) := by ring
        have hja : (j.val + 1) * a = j.val * a + a := by ring
        omega
      have heq : setKth (chronoPhase1Set petals hfit ω₁) (chronoTargetRank a b j) =
          some (petals (chronoBlackIdx a b p hfit j r)) :=
        (setKth_eq_some_iff _ _ _).mpr ⟨hmemU, hrank⟩
      have hff := List.find?_eq_none.mp hfind r (List.mem_finRange r)
      simp [heq] at hff

/-- Prefix gray indicator mask `S_i^{<j} : Fin b → Option Bool` keeping bits strictly before `j`. -/
def prefixRowMask {b : ℕ} (row : Fin b → Bool) (j : Fin b) : Fin b → Option Bool :=
  fun ℓ => if ℓ.val < j.val then some (row ℓ) else none

/-- Phase 2(a) padding operations inserted into `L` or `R` after Phase 1. -/
def chronoPhase2PadOps {n p : ℕ} (petals : Fin p → Fin n)
    (uCard k0 : ℕ) : List (SetOp n) :=
  let lCount := if 2 * k0 < uCard then uCard - 1 - 2 * k0 else 0
  let rCount := if 2 * k0 < uCard then 0 else 2 * k0 + 1 - uCard
  let lElts := ((List.finRange (p / 3)).take lCount).map (fun k => petals (chronoLowIdx p k))
  let rElts := ((List.finRange (p / 3)).take rCount).map (fun k => petals (chronoHighIdx p k))
  insertListOps lElts ++ insertListOps rElts

/-- Executing `chronoPhase2PadOps` from `chronoPhase1Set` returns `setKth (chronoPhase1Set) k0`
upon `.median`. -/
theorem setMedian_after_chronoPhase2PadOps {n a b p : ℕ} (ha : 1 ≤ a) (petals : Fin p → Fin n)
    (hmono : StrictMono petals) (hfit : a * b * (b + 1) ≤ p / 3)
    (ω₁ : Fin a → Fin b → Bool) (j : Fin b) :
    let U := chronoPhase1Set petals hfit ω₁
    let k0 := chronoTargetRank a b j
    let r2 := runSetOps U (chronoPhase2PadOps petals U.card k0)
    setMedian r2.1 = setKth U k0 := by
  intro U k0 r2
  have hk0 : k0 < U.card := chronoTargetRank_lt_card ha petals hmono hfit ω₁ j
  have hU_le : U.card ≤ p / 3 := chronoPhase1Set_card_le petals hmono hfit ω₁
  let lCount := if 2 * k0 < U.card then U.card - 1 - 2 * k0 else 0
  let rCount := if 2 * k0 < U.card then 0 else 2 * k0 + 1 - U.card
  let lElts := ((List.finRange (p / 3)).take lCount).map (fun k => petals (chronoLowIdx p k))
  let rElts := ((List.finRange (p / 3)).take rCount).map (fun k => petals (chronoHighIdx p k))
  have hr2_eq : r2.1 = (lElts.toFinset ∪ U ∪ rElts.toFinset) := by
    dsimp only [r2, chronoPhase2PadOps]
    change (runSetOps U (insertListOps lElts ++ insertListOps rElts)).1 = _
    rw [runSetOps_append, runSetOps_insertListOps, runSetOps_insertListOps]
    ext x
    simp only [Finset.mem_union]
    tauto
  rw [hr2_eq]
  have hl_le : lCount ≤ p / 3 := by dsimp only [lCount]; split_ifs <;> omega
  have hr_le : rCount ≤ p / 3 := by dsimp only [rCount]; split_ifs <;> omega
  have hlCard : lElts.toFinset.card = lCount := by
    have hnd : lElts.Nodup := by
      refine (((List.nodup_finRange (p / 3)).sublist (List.take_sublist _ _))).map ?_
      intro k₁ k₂ heq
      have h0 : chronoLowIdx p k₁ = chronoLowIdx p k₂ := hmono.injective heq
      exact Fin.ext (show k₁.val = k₂.val from congrArg (Fin.val : Fin p → ℕ) h0)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_take, List.length_finRange]
    omega
  have hrCard : rElts.toFinset.card = rCount := by
    have hnd : rElts.Nodup := by
      refine (((List.nodup_finRange (p / 3)).sublist (List.take_sublist _ _))).map ?_
      intro k₁ k₂ heq
      have h0 : chronoHighIdx p k₁ = chronoHighIdx p k₂ := hmono.injective heq
      have hval : (2 * (p / 3) + k₁.val : ℕ) = 2 * (p / 3) + k₂.val :=
        congrArg (Fin.val : Fin p → ℕ) h0
      exact Fin.ext (by omega)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_take, List.length_finRange]
    omega
  have hLU : ∀ x ∈ lElts.toFinset, ∀ y ∈ U, x < y := by
    intro x hx y hy
    rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨k, _, rfl⟩
    rcases Finset.mem_union.mp hy with hyT | hyG
    · rcases Finset.mem_image.mp hyT with ⟨⟨ℓ, r⟩, _, rfl⟩
      exact hmono (chronoLowIdx_lt_blackIdx a b p hfit k ℓ r)
    · rcases Finset.mem_image.mp hyG with ⟨⟨ℓ, i⟩, _, rfl⟩
      exact hmono (chronoLowIdx_lt_grayIdx a b p hfit k ℓ i)
  have hUR : ∀ y ∈ U, ∀ z ∈ rElts.toFinset, y < z := by
    intro y hy z hz
    rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨k, _, rfl⟩
    rcases Finset.mem_union.mp hy with hyT | hyG
    · rcases Finset.mem_image.mp hyT with ⟨⟨ℓ, r⟩, _, rfl⟩
      exact hmono (chronoBlackIdx_lt_highIdx a b p hfit ℓ r k)
    · rcases Finset.mem_image.mp hyG with ⟨⟨ℓ, i⟩, _, rfl⟩
      exact hmono (chronoGrayIdx_lt_highIdx a b p hfit ℓ i k)
  exact setMedian_sandwich_kth U lElts.toFinset rElts.toFinset k0 hk0 hLU hUR hlCard hrCard

/-- Cell bucket belonging to `S_i` in the chronogram (`⋃_ℓ X_ins (grayIdx ℓ i) \ C`). -/
def chronoCellBucket {n a b p : ℕ} (X_ins : Fin n → Finset ℕ) (petals : Fin p → Fin n)
    (C : Finset ℕ) (hfit : a * b * (b + 1) ≤ p / 3) (i : Fin a) : Finset ℕ :=
  (Finset.univ.biUnion fun ℓ : Fin b => X_ins (petals (chronoGrayIdx a b p hfit ℓ i))) \ C

/-- Distinct coordinates `i₁ ≠ i₂` have pairwise disjoint chronogram cell buckets `S_{i₁}, S_{i₂}`. -/
theorem chronoCellBucket_disjoint {n a b p : ℕ} (X_ins : Fin n → Finset ℕ)
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_ins (petals idx₁) ∩ X_ins (petals idx₂) ⊆ C)
    {i₁ i₂ : Fin a} (hne : i₁ ≠ i₂) :
    Disjoint (chronoCellBucket X_ins petals C hfit i₁)
      (chronoCellBucket X_ins petals C hfit i₂) := by
  rw [Finset.disjoint_left]
  intro addr h1 h2
  rcases Finset.mem_sdiff.mp h1 with ⟨h1U, hnotC⟩
  rcases Finset.mem_sdiff.mp h2 with ⟨h2U, _⟩
  rcases Finset.mem_biUnion.mp h1U with ⟨ℓ₁, _, ha1⟩
  rcases Finset.mem_biUnion.mp h2U with ⟨ℓ₂, _, ha2⟩
  have hidx_ne : chronoGrayIdx a b p hfit ℓ₁ i₁ ≠ chronoGrayIdx a b p hfit ℓ₂ i₂ := by
    intro heq
    have hp := @chronoGrayIdx_inj a b p hfit (ℓ₁, i₁) (ℓ₂, i₂) heq
    exact hne (congrArg (Prod.snd : Fin b × Fin a → Fin a) hp)
  exact hnotC (hinter _ _ hidx_ne (Finset.mem_inter.mpr ⟨ha1, ha2⟩))

/-- Replace `i`-th row of `ω₁` with constant `false` (used when building `S_{-i}` reconstruction). -/
def zeroRow {a b : ℕ} (i : Fin a) (s_mi : {k : Fin a // k ≠ i} → Fin b → Bool) :
    Fin a → Fin b → Bool :=
  fun k => if h : k = i then (fun _ => false) else s_mi ⟨k, h⟩

/-- Reconstructed Phase 2 memory from `(S_{-i}, C_i, |S_i|, j)` without knowing `S_i`. -/
def simChronoPhase2Mem {n w a b p : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (i : Fin a) (s_mi : {k : Fin a // k ≠ i} → Fin b → Bool)
    (c_i : ↥C → Fin (2 ^ w)) (card_si : Fin (b + 1)) (j : Fin b) : Mem w :=
  let ω_base := zeroRow i s_mi
  let m_pre := (runOps ds (chronoPhase1PrefixOps petals hfit i.val ω_base) ds.initMem).2
  let m_core : Mem w := fun addr => if h : addr ∈ C then c_i ⟨addr, h⟩ else m_pre addr
  let m_p1 := (runOps ds (chronoPhase1SuffixOps petals hfit i ω_base) m_core).2
  let uCard := b * (a * b) + card_si.val +
    ∑ k : {k : Fin a // k ≠ i}, ∑ ℓ : Fin b, (if s_mi k ℓ then 1 else 0)
  (runOps ds (chronoPhase2PadOps petals uCard (chronoTargetRank a b j)) m_p1).2

/-- Real Phase 2 memory at sample `ω = (ω₁, j)`. -/
def realChronoPhase2Mem {n w a b p : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) (hfit : a * b * (b + 1) ≤ p / 3)
    (ω₁ : Fin a → Fin b → Bool) (j : Fin b) : Mem w :=
  let m_p1 := (runOps ds (chronoPhase1Ops petals hfit ω₁) ds.initMem).2
  let uCard := b * (a * b) + ∑ k : Fin a, ∑ ℓ : Fin b, (if ω₁ k ℓ then 1 else 0)
  (runOps ds (chronoPhase2PadOps petals uCard (chronoTargetRank a b j)) m_p1).2

/-- **NR18 Claim 15 (`nr18_claim15_chronogram_core_determines`):**
`simChronoPhase2Mem` (depending only on `(S_{-i}, C_i, |S_i|, j)`) agrees with
`realChronoPhase2Mem` on every cell outside `chronoCellBucket i`. -/
theorem nr18_claim15_chronogram_core_determines {n w a b p : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (X_ins : Fin n → Finset ℕ) (hins : ∀ y, TreeAccessesOnly (X_ins y) (ds.prog (.insert y)))
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_ins (petals idx₁) ∩ X_ins (petals idx₂) ⊆ C)
    (i : Fin a) (ω₁ : Fin a → Fin b → Bool) (j : Fin b) :
    let s_mi : {k : Fin a // k ≠ i} → Fin b → Bool := fun k => ω₁ k.1
    let m_upto := (runOps ds (chronoPhase1PrefixOps petals hfit i.val ω₁ ++
      insertListOps (chronoGrayRowList petals hfit i (ω₁ i))) ds.initMem).2
    let c_i : ↥C → Fin (2 ^ w) := fun c => m_upto c.1
    let card_si : Fin (b + 1) :=
      ⟨∑ ℓ : Fin b, (if ω₁ i ℓ then 1 else 0), by
        calc
          (∑ ℓ : Fin b, if ω₁ i ℓ then 1 else 0) ≤ ∑ _ℓ : Fin b, 1 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = b := by simp
          _ < b + 1 := Nat.lt_succ_self b⟩
    ∀ addr, addr ∉ chronoCellBucket X_ins petals C hfit i →
      simChronoPhase2Mem ds petals C hfit i s_mi c_i card_si j addr =
        realChronoPhase2Mem ds petals hfit ω₁ j addr := by
  intro s_mi m_upto c_i card_si addr hnotB
  let ω_base := zeroRow i s_mi
  have hpre_ops_eq : chronoPhase1PrefixOps petals hfit i.val ω_base =
      chronoPhase1PrefixOps petals hfit i.val ω₁ := by
    unfold chronoPhase1PrefixOps
    congr 1
    apply flatMap_congr_mem
    intro k hk
    have hsplit : List.finRange a =
        (List.finRange a).take i.val ++ i :: (List.finRange a).drop (i.val + 1) := by
      have hi_len : i.val < (List.finRange a).length := by simp [i.isLt]
      have h1 := (List.take_append_drop i.val (List.finRange a)).symm
      have hdrop : (List.finRange a).drop i.val = i :: (List.finRange a).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi_len]
        simp
      rwa [hdrop] at h1
    have hnd := List.nodup_finRange a
    rw [hsplit] at hnd
    have hnot : i ∉ (List.finRange a).take i.val :=
      fun ht => List.disjoint_of_nodup_append hnd ht List.mem_cons_self
    have hne : k ≠ i := fun heq => hnot (heq ▸ hk)
    simp [ω_base, zeroRow, hne, s_mi]
  have hsuf_ops_eq : chronoPhase1SuffixOps petals hfit i ω_base =
      chronoPhase1SuffixOps petals hfit i ω₁ := by
    unfold chronoPhase1SuffixOps
    apply flatMap_congr_mem
    intro k hk
    have hsplit : List.finRange a =
        (List.finRange a).take i.val ++ i :: (List.finRange a).drop (i.val + 1) := by
      have hi_len : i.val < (List.finRange a).length := by simp [i.isLt]
      have h1 := (List.take_append_drop i.val (List.finRange a)).symm
      have hdrop : (List.finRange a).drop i.val = i :: (List.finRange a).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi_len]
        simp
      rwa [hdrop] at h1
    have hnd := List.nodup_finRange a
    rw [hsplit] at hnd
    have hnot : i ∉ (List.finRange a).drop (i.val + 1) :=
      (List.nodup_cons.mp (List.Nodup.of_append_right hnd)).1
    have hne : k ≠ i := fun heq => hnot (heq ▸ hk)
    simp [ω_base, zeroRow, hne, s_mi]
  have hsum_eq : card_si.val +
      (∑ k : {k : Fin a // k ≠ i}, ∑ ℓ : Fin b, if s_mi k ℓ then 1 else 0) =
      ∑ k : Fin a, ∑ ℓ : Fin b, if ω₁ k ℓ then 1 else 0 := by
    have hsp := sum_fin_split_at i (fun k => ∑ ℓ : Fin b, if ω₁ k ℓ then 1 else 0)
    dsimp only [card_si, s_mi]
    omega
  let U_after : Finset ℕ := C ∪ Finset.univ.biUnion fun p_idx : Fin p =>
    if (∃ k : Fin a, ∃ (_ : k ≠ i), ∃ ℓ : Fin b, p_idx = chronoGrayIdx a b p hfit ℓ k) ∨
       (∃ q : Fin (p / 3), p_idx = chronoLowIdx p q ∨ p_idx = chronoHighIdx p q)
    then X_ins (petals p_idx) else ∅
  have hU_disj : ∀ addr ∈ U_after, addr ∉ chronoCellBucket X_ins petals C hfit i := by
    intro addr haU haB
    rcases Finset.mem_sdiff.mp haB with ⟨haBi, haNotC⟩
    rcases Finset.mem_union.mp haU with haC | haB'
    · exact haNotC haC
    · rcases Finset.mem_biUnion.mp haB' with ⟨p_idx, _, haX⟩
      split_ifs at haX with hcond
      · rcases Finset.mem_biUnion.mp haBi with ⟨ℓ₀, _, haX0⟩
        have hne_idx : p_idx ≠ chronoGrayIdx a b p hfit ℓ₀ i := by
          intro heq
          rcases hcond with ⟨k, hkne, ℓ, rfl⟩ | ⟨q, rfl | rfl⟩
          · exact hkne (congrArg (Prod.snd : Fin b × Fin a → Fin a)
              (@chronoGrayIdx_inj a b p hfit (ℓ, k) (ℓ₀, i) heq))
          · have hlt := chronoLowIdx_lt_grayIdx a b p hfit q ℓ₀ i
            rw [heq] at hlt; exact lt_irrefl _ hlt
          · have hlt := chronoGrayIdx_lt_highIdx a b p hfit ℓ₀ i q
            rw [heq] at hlt; exact lt_irrefl _ hlt
        exact haNotC ((hinter _ _ hne_idx) (Finset.mem_inter.mpr ⟨haX, haX0⟩))
      · exact Finset.notMem_empty addr haX
  have hm_pre_eq : (runOps ds (chronoPhase1PrefixOps petals hfit i.val ω_base) ds.initMem).2 =
      (runOps ds (chronoPhase1PrefixOps petals hfit i.val ω₁) ds.initMem).2 := by
    rw [hpre_ops_eq]
  let m_pre := (runOps ds (chronoPhase1PrefixOps petals hfit i.val ω₁) ds.initMem).2
  let m_core : Mem w := fun a => if h : a ∈ C then c_i ⟨a, h⟩ else m_pre a
  have hgray_ops : ∀ op ∈ insertListOps (chronoGrayRowList petals hfit i (ω₁ i)),
      TreeAccessesOnly (C ∪ chronoCellBucket X_ins petals C hfit i) (ds.prog op) := by
    intro op hop
    rcases List.mem_map.mp hop with ⟨y, hy, rfl⟩
    unfold chronoGrayRowList at hy
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hy
    rcases hy with ⟨ℓ, hℓ⟩
    split_ifs at hℓ
    · have hy_eq : y = petals (chronoGrayIdx a b p hfit ℓ i) := by simpa using hℓ.symm
      subst hy_eq
      refine (hins _).mono ?_
      intro a ha
      by_cases haC : a ∈ C
      · exact Finset.mem_union_left _ haC
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, ha⟩, haC⟩)
  have hupto_eq : m_upto = (runOps ds (insertListOps (chronoGrayRowList petals hfit i (ω₁ i))) m_pre).2 := by
    dsimp only [m_upto, m_pre]
    rw [runOps_append]
  have hm_core_agree : ∀ a ∈ U_after, m_core a = m_upto a := by
    intro a haU
    by_cases haC : a ∈ C
    · simp [m_core, haC, c_i]
    · have hnotB : a ∉ chronoCellBucket X_ins petals C hfit i := hU_disj a haU
      have hnotCB : a ∉ C ∪ chronoCellBucket X_ins petals C hfit i :=
        fun h => (Finset.mem_union.mp h).elim haC hnotB
      have hpres := (runOps_agree_of_subset ds _ _ _ Finset.Subset.rfl hgray_ops
        (fun (_ : ℕ) _ => rfl :
          ∀ x ∈ C ∪ chronoCellBucket X_ins petals C hfit i, m_pre x = m_pre x)).2.2.1 a hnotCB
      rw [hupto_eq, hpres]
      simp [m_core, haC]
  have hsuf_ops : ∀ op ∈ chronoPhase1SuffixOps petals hfit i ω₁,
      TreeAccessesOnly U_after (ds.prog op) := by
    intro op hop
    unfold chronoPhase1SuffixOps at hop
    rcases List.mem_flatMap.mp hop with ⟨k, hk, hop'⟩
    have hsplit : List.finRange a =
        (List.finRange a).take i.val ++ i :: (List.finRange a).drop (i.val + 1) := by
      have hi_len : i.val < (List.finRange a).length := by simp [i.isLt]
      have h1 := (List.take_append_drop i.val (List.finRange a)).symm
      have hdrop : (List.finRange a).drop i.val = i :: (List.finRange a).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi_len]
        simp
      rwa [hdrop] at h1
    have hnd := List.nodup_finRange a
    rw [hsplit] at hnd
    have hnot : i ∉ (List.finRange a).drop (i.val + 1) :=
      (List.nodup_cons.mp (List.Nodup.of_append_right hnd)).1
    have hne : k ≠ i := fun heq => hnot (heq ▸ hk)
    rcases List.mem_map.mp hop' with ⟨y, hy, rfl⟩
    unfold chronoGrayRowList at hy
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hy
    rcases hy with ⟨ℓ, hℓ⟩
    split_ifs at hℓ
    · have hy_eq : y = petals (chronoGrayIdx a b p hfit ℓ k) := by simpa using hℓ.symm
      subst hy_eq
      refine (hins _).mono ?_
      intro addr ha
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨chronoGrayIdx a b p hfit ℓ k, Finset.mem_univ _, ?_⟩)
      split_ifs with hcond
      · exact ha
      · exact absurd (Or.inl ⟨k, hne, ℓ, rfl⟩) hcond
  have hpad_ops : ∀ op ∈ chronoPhase2PadOps petals
      (b * (a * b) + ∑ k : Fin a, ∑ ℓ : Fin b, if ω₁ k ℓ then 1 else 0) (chronoTargetRank a b j),
      TreeAccessesOnly U_after (ds.prog op) := by
    intro op hop
    unfold chronoPhase2PadOps at hop
    dsimp only [insertListOps] at hop
    rw [List.mem_append] at hop
    rcases hop with hL | hR
    · rcases List.mem_map.mp hL with ⟨y, hy, rfl⟩
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      refine (hins _).mono ?_
      intro addr ha
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨chronoLowIdx p q, Finset.mem_univ _, ?_⟩)
      split_ifs with hcond
      · exact ha
      · exact absurd (Or.inr ⟨q, Or.inl rfl⟩) hcond
    · rcases List.mem_map.mp hR with ⟨y, hy, rfl⟩
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      refine (hins _).mono ?_
      intro addr ha
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨chronoHighIdx p q, Finset.mem_univ _, ?_⟩)
      split_ifs with hcond
      · exact ha
      · exact absurd (Or.inr ⟨q, Or.inr rfl⟩) hcond
  let restOps := chronoPhase1SuffixOps petals hfit i ω₁ ++
    chronoPhase2PadOps petals
      (b * (a * b) + ∑ k : Fin a, ∑ ℓ : Fin b, if ω₁ k ℓ then 1 else 0) (chronoTargetRank a b j)
  have hrest_ops : ∀ op ∈ restOps, TreeAccessesOnly U_after (ds.prog op) := by
    intro op hop
    rcases List.mem_append.mp hop with h1 | h2
    · exact hsuf_ops op h1
    · exact hpad_ops op h2
  obtain ⟨_, hm_rest_agree, hm_rest_out1, hm_rest_out2⟩ :=
    runOps_agree_of_subset ds restOps U_after U_after Finset.Subset.rfl hrest_ops hm_core_agree
  have hsim_eq : simChronoPhase2Mem ds petals C hfit i s_mi c_i card_si j =
      (runOps ds restOps m_core).2 := by
    unfold simChronoPhase2Mem
    dsimp only
    rw [hm_pre_eq, hsuf_ops_eq]
    have hsum_eq' : b * (a * b) + card_si.val +
        ∑ k : {k : Fin a // k ≠ i}, ∑ ℓ : Fin b, (if s_mi k ℓ then 1 else 0) =
        b * (a * b) + ∑ k : Fin a, ∑ ℓ : Fin b, (if ω₁ k ℓ then 1 else 0) := by omega
    rw [hsum_eq']
    dsimp only [restOps]
    rw [runOps_append]
  have hreal_eq : realChronoPhase2Mem ds petals hfit ω₁ j = (runOps ds restOps m_upto).2 := by
    unfold realChronoPhase2Mem
    dsimp only
    rw [chronoPhase1Ops_split petals hfit i ω₁]
    have hr1 := runOps_append ds
      (chronoPhase1PrefixOps petals hfit i.val ω₁ ++
        insertListOps (chronoGrayRowList petals hfit i (ω₁ i)))
      (chronoPhase1SuffixOps petals hfit i ω₁) ds.initMem
    have hr2 := runOps_append ds (chronoPhase1SuffixOps petals hfit i ω₁)
      (chronoPhase2PadOps petals
        (b * (a * b) + ∑ k : Fin a, ∑ ℓ : Fin b, if ω₁ k ℓ then 1 else 0)
        (chronoTargetRank a b j))
      m_upto
    dsimp only [restOps, m_upto] at hr2 ⊢
    rw [hr1]
    exact (congrArg Prod.snd hr2).symm
  rw [hsim_eq, hreal_eq]
  by_cases haU : addr ∈ U_after
  · exact hm_rest_agree addr haU
  · rw [hm_rest_out1 addr haU, hm_rest_out2 addr haU]
    have hnot_cb : addr ∉ C ∪ chronoCellBucket X_ins petals C hfit i := by
      intro h
      rcases Finset.mem_union.mp h with hC | hB
      · exact haU (Finset.mem_union_left _ hC)
      · exact hnotB hB
    have hnotC : addr ∉ C := fun h => hnot_cb (Finset.mem_union_left _ h)
    have hpres := (runOps_agree_of_subset ds _ _ _ Finset.Subset.rfl hgray_ops
      (fun (_ : ℕ) _ => rfl :
        ∀ x ∈ C ∪ chronoCellBucket X_ins petals C hfit i, m_pre x = m_pre x)).2.2.1 addr hnot_cb
    rw [hupto_eq, hpres]
    simp [m_core, hnotC]

/-- Auxiliary conditioning projection identity for `chronogramDist`: conditioning on the uniform
coordinate `ω.2 = j` leaves the marginal distribution of any Phase-1 function `g ω.1` unchanged. -/
theorem chronogramDist_condOn_snd_map_fst {a b : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (hb : 0 < b) (j : Fin b) (hj : 0 < ((chronogramDist a b hb).map Prod.snd).prob j)
    (g : (Fin a → Fin b → Bool) → γ) :
    ((chronogramDist a b hb).condOn Prod.snd j hj).map (fun ω => g ω.1) =
      (chronogramDist a b hb).map (fun ω => g ω.1) := by
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let : DecidableEq (Fin a → Fin b → Bool) := Fintype.decidablePiFintype
  have hm_eq : ((chronogramDist a b hb).map Prod.snd).prob j = (b : ℝ)⁻¹ := by
    unfold FinDist.map chronogramDist FinDist.uniform
    dsimp only
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hfilter : (∑ ω : (Fin a → Fin b → Bool) × Fin b,
        if ω.2 = j then (↑(Fintype.card (Fin a → Fin b → Bool) * b))⁻¹ else 0) =
        (Fintype.card (Fin a → Fin b → Bool) : ℝ) *
          ((Fintype.card (Fin a → Fin b → Bool) : ℝ) * (b : ℝ))⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun ω : (Fin a → Fin b → Bool) × Fin b => ω.2 = j).card =
          Fintype.card (Fin a → Fin b → Bool) := by
        refine Finset.card_bij (fun ω _ => ω.1) (fun _ _ => Finset.mem_univ _)
          (fun ⟨f₁, j₁⟩ h₁ ⟨f₂, j₂⟩ h₂ heq => by
            dsimp only at heq
            have hj1 := (Finset.mem_filter.mp h₁).2
            have hj2 := (Finset.mem_filter.mp h₂).2
            exact Prod.ext heq (hj1.trans hj2.symm))
          (fun f _ => ⟨(f, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [hcard, Nat.cast_mul]
    rw [hfilter]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin a → Fin b → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    field_simp [ne_of_gt hcard_pos, ne_of_gt hb_pos]
  ext z
  unfold FinDist.map FinDist.condOn
  dsimp only
  rw [hm_eq]
  unfold chronogramDist FinDist.uniform
  dsimp only
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have h1 : (∑ ω : (Fin a → Fin b → Bool) × Fin b,
      if g ω.1 = z then
        if ω.2 = j then ((↑(Fintype.card (Fin a → Fin b → Bool) * b) : ℝ)⁻¹) / (b : ℝ)⁻¹ else 0
      else 0) =
      ∑ f : Fin a → Fin b → Bool,
        if g f = z then (↑(Fintype.card (Fin a → Fin b → Bool) * b) : ℝ)⁻¹ * (b : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hgf : g f = z
    · simp only [hgf, ↓reduceIte]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte, div_inv_eq_mul]
    · simp [hgf]
  have h2 : (∑ ω : (Fin a → Fin b → Bool) × Fin b,
      if g ω.1 = z then (↑(Fintype.card (Fin a → Fin b → Bool) * b) : ℝ)⁻¹ else 0) =
      ∑ f : Fin a → Fin b → Bool,
        if g f = z then (↑(Fintype.card (Fin a → Fin b → Bool) * b) : ℝ)⁻¹ * (b : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hgf : g f = z
    · simp [hgf, nsmul_eq_mul, mul_comm]
    · simp [hgf]
  rw [h1, h2]

/-- Conditional entropy invariance between `chronogramDist` and `chronogramDist.condOn Prod.snd j`
for variables depending only on `ω.1`. -/
theorem condEntropy_chronogram_condOn_snd {a b : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (hb : 0 < b) (j : Fin b) (hj : 0 < ((chronogramDist a b hb).map Prod.snd).prob j)
    (A : (Fin a → Fin b → Bool) → α) (B : (Fin a → Fin b → Bool) → β) :
    condEntropy ((chronogramDist a b hb).condOn Prod.snd j hj) (fun ω => A ω.1) (fun ω => B ω.1) =
      condEntropy (chronogramDist a b hb) (fun ω => A ω.1) (fun ω => B ω.1) := by
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
  unfold entropy
  rw [chronogramDist_condOn_snd_map_fst hb j hj (fun f => (A f, B f)),
    chronogramDist_condOn_snd_map_fst hb j hj B]

/-- Total probability of an event equals the uniform average over `j : Fin b` of its conditional
probabilities given `ω.2 = j` in `chronogramDist a b hb`. -/
theorem probEvent_chronogram_eq_avg {a b : ℕ} (hb : 0 < b)
    (P : (Fin a → Fin b → Bool) × Fin b → Bool) :
    (chronogramDist a b hb).probEvent (fun ω => P ω = true) =
      ((b : ℝ)⁻¹) * ∑ j : Fin b,
        ∑ ω : (Fin a → Fin b → Bool) × Fin b,
          if ω.2 = j ∧ P ω = true then (chronogramDist a b hb).prob ω * (b : ℝ) else 0 := by
  let μ := chronogramDist a b hb
  change μ.probEvent (fun ω => P ω = true) = _
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (∑ j : Fin b, ∑ ω : (Fin a → Fin b → Bool) × Fin b,
      if ω.2 = j ∧ P ω = true then μ.prob ω * (b : ℝ) else 0) =
      ∑ ω : (Fin a → Fin b → Bool) × Fin b, (if P ω = true then μ.prob ω * (b : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : P ω = true
    · simp only [hP, and_true, Finset.sum_ite_eq Finset.univ ω.2, Finset.mem_univ, ↓reduceIte]
    · simp [hP]
  rw [hsum]
  have hmul : ∑ ω : (Fin a → Fin b → Bool) × Fin b, (if P ω = true then μ.prob ω * (b : ℝ) else 0) =
      (b : ℝ) * μ.probEvent (fun ω => P ω = true) := by
    unfold FinDist.probEvent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  rw [hmul]
  field_simp [hb_ne]

/-- **NR18 Claim 17 (`nr18_claim17_chronogram_entropy_step`):**
For every coordinate `i : Fin a` and Phase-2 block `j : Fin b`,
`H[S_i^j | S_i^{<j}, S_{-i}, C_i, |S_i|] ≤ Pr[E_i = true | ω.2 = j]`. -/
theorem nr18_claim17_chronogram_entropy_step {n w a b p : ℕ}
    (ha : 1 ≤ a) (hb : 0 < b)
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (X_ins : Fin n → Finset ℕ) (hins : ∀ y, TreeAccessesOnly (X_ins y) (ds.prog (.insert y)))
    (petals : Fin p → Fin n) (hmono : StrictMono petals)
    (C : Finset ℕ) (hfit : a * b * (b + 1) ≤ p / 3)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_ins (petals idx₁) ∩ X_ins (petals idx₂) ⊆ C)
    (i : Fin a) (j : Fin b) :
    letI : DecidableEq (Fin a → Fin b → Bool) := Fintype.decidablePiFintype
    letI : DecidableEq ({k : Fin a // k ≠ i} → Fin b → Bool) := Fintype.decidablePiFintype
    let μ := chronogramDist a b hb
    let Smi : (Fin a → Fin b → Bool) → ({k : Fin a // k ≠ i} → Fin b → Bool) :=
      fun f k => f k.1
    let Ci : (Fin a → Fin b → Bool) → (↥C → Fin (2 ^ w)) := fun f c =>
      (runOps ds (chronoPhase1PrefixOps petals hfit i.val f ++
        insertListOps (chronoGrayRowList petals hfit i (f i))) ds.initMem).2 c.1
    let cardSi : (Fin a → Fin b → Bool) → Fin (b + 1) := fun f =>
      ⟨∑ ℓ : Fin b, (if f i ℓ then 1 else 0), by
        calc
          (∑ ℓ : Fin b, if f i ℓ then 1 else 0) ≤ ∑ _ℓ : Fin b, 1 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = b := by simp
          _ < b + 1 := Nat.lt_succ_self b⟩
    let condVar : (Fin a → Fin b → Bool) →
        ((Fin b → Option Bool) × ({k : Fin a // k ≠ i} → Fin b → Bool) ×
          (↥C → Fin (2 ^ w)) × Fin (b + 1)) :=
      fun f => (prefixRowMask (f i) j, Smi f, Ci f, cardSi f)
    let Ei : (Fin a → Fin b → Bool) × Fin b → Bool := fun ω =>
      treeTouches (chronoCellBucket X_ins petals C hfit i) (ds.prog .median)
        (realChronoPhase2Mem ds petals hfit ω.1 ω.2)
    condEntropy μ (fun ω => ω.1 i j) (fun ω => condVar ω.1) ≤
      ∑ ω : (Fin a → Fin b → Bool) × Fin b,
        if ω.2 = j ∧ Ei ω = true then μ.prob ω * (b : ℝ) else 0 := by
  let _ : DecidableEq (Fin a → Fin b → Bool) := Fintype.decidablePiFintype
  let _ : DecidableEq ({k : Fin a // k ≠ i} → Fin b → Bool) := Fintype.decidablePiFintype
  let _ : DecidableEq (↥C → Fin (2 ^ w)) := Fintype.decidablePiFintype
  let _ : DecidableEq (Fin b → Option Bool) := Fintype.decidablePiFintype
  intro μ Smi Ci cardSi condVar Ei
  have hj_pos : 0 < (μ.map Prod.snd).prob j := by
    have hm : (μ.map Prod.snd).prob j = (b : ℝ)⁻¹ := by
      let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
      unfold μ FinDist.map chronogramDist FinDist.uniform
      dsimp only
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun ω : (Fin a → Fin b → Bool) × Fin b => ω.2 = j).card =
          Fintype.card (Fin a → Fin b → Bool) := by
        refine Finset.card_bij (fun ω _ => ω.1) (fun _ _ => Finset.mem_univ _)
          (fun ⟨f₁, j₁⟩ h₁ ⟨f₂, j₂⟩ h₂ heq => Prod.ext heq
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
          (fun f _ => ⟨(f, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [hcard, Nat.cast_mul]
      have hcp : (0 : ℝ) < (Fintype.card (Fin a → Fin b → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      field_simp [ne_of_gt hcp, ne_of_gt hbp]
    rw [hm]
    exact inv_pos.mpr (Nat.cast_pos.mpr hb)
  let μ_j := μ.condOn Prod.snd j hj_pos
  have hce_eq : condEntropy μ (fun ω => ω.1 i j) (fun ω => condVar ω.1) =
      condEntropy μ_j (fun ω => ω.1 i j) (fun ω => condVar ω.1) :=
    (condEntropy_chronogram_condOn_snd hb j hj_pos (fun f => f i j) condVar).symm
  rw [hce_eq]
  let g_E : ((Fin b → Option Bool) × ({k : Fin a // k ≠ i} → Fin b → Bool) ×
      (↥C → Fin (2 ^ w)) × Fin (b + 1)) → Bool := fun y =>
    treeTouches (chronoCellBucket X_ins petals C hfit i) (ds.prog .median)
      (simChronoPhase2Mem ds petals C hfit i y.2.1 y.2.2.1 y.2.2.2 j)
  let g_X : ((Fin b → Option Bool) × ({k : Fin a // k ≠ i} → Fin b → Bool) ×
      (↥C → Fin (2 ^ w)) × Fin (b + 1)) → Bool := fun y =>
    let ans := (evalTree (ds.prog .median)
      (simChronoPhase2Mem ds petals C hfit i y.2.1 y.2.2.1 y.2.2.2 j)).1
    let tot := decodePrefixGrayCount petals hfit ans j
    let other := ∑ k : {k : Fin a // k ≠ i},
      ∑ ℓ : Fin b, if ℓ.val ≤ j.val then (if y.2.1 k ℓ then 1 else 0) else 0
    let prev := ∑ ℓ : Fin b, if ℓ.val < j.val then
      match y.1 ℓ with | some true => 1 | _ => 0 else 0
    decide (tot = other + prev + 1)
  have hdet_E : ∀ ω, 0 < μ_j.prob ω → Ei ω = g_E (condVar ω.1) := by
    intro ω hω
    have hω2 : ω.2 = j := by
      unfold μ_j FinDist.condOn at hω
      dsimp only at hω
      split_ifs at hω with h
      · exact h
      · exact absurd hω (lt_irrefl _)
    unfold Ei g_E
    dsimp only [condVar]
    rw [hω2]
    refine treeTouches_eq_of_agree_outside _ _ ?_
    intro addr hnotB
    exact (nr18_claim15_chronogram_core_determines ds X_ins hins petals C hfit hinter
      i ω.1 j addr hnotB).symm
  have hdet_X : ∀ ω, 0 < μ_j.prob ω → Ei ω = false → ω.1 i j = g_X (condVar ω.1) := by
    intro ω hω hEfalse
    have hω2 : ω.2 = j := by
      unfold μ_j FinDist.condOn at hω
      dsimp only at hω
      split_ifs at hω with h
      · exact h
      · exact absurd hω (lt_irrefl _)
    have hagree : ∀ addr, addr ∉ chronoCellBucket X_ins petals C hfit i →
        simChronoPhase2Mem ds petals C hfit i (Smi ω.1) (Ci ω.1) (cardSi ω.1) j addr =
          realChronoPhase2Mem ds petals hfit ω.1 j addr :=
      fun addr hnotB =>
        nr18_claim15_chronogram_core_determines ds X_ins hins petals C hfit hinter
          i ω.1 j addr hnotB
    have hnt_sim : treeTouches (chronoCellBucket X_ins petals C hfit i) (ds.prog .median)
        (simChronoPhase2Mem ds petals C hfit i (Smi ω.1) (Ci ω.1) (cardSi ω.1) j) = false := by
      have htteq := treeTouches_eq_of_agree_outside
        (chronoCellBucket X_ins petals C hfit i) (ds.prog .median) hagree
      rw [htteq]
      unfold Ei at hEfalse
      rwa [hω2] at hEfalse
    have hans_eq :
        (evalTree (ds.prog .median)
          (simChronoPhase2Mem ds petals C hfit i (Smi ω.1) (Ci ω.1) (cardSi ω.1) j)).1 =
        (evalTree (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 j)).1 :=
      (evalTree_eq_of_not_touches
        (chronoCellBucket X_ins petals C hfit i) (ds.prog .median) hagree hnt_sim).1
    have hreal_ans : (evalTree (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 j)).1 =
        setKth (chronoPhase1Set petals hfit ω.1) (chronoTargetRank a b j) := by
      let uCard := b * (a * b) + ∑ k : Fin a, ∑ ℓ : Fin b, if ω.1 k ℓ then 1 else 0
      have huCard : uCard = (chronoPhase1Set petals hfit ω.1).card :=
        (chronoPhase1Set_card petals hmono hfit ω.1).symm
      let pad := chronoPhase2PadOps petals uCard (chronoTargetRank a b j)
      have hev := hcorr.eval_after (chronoPhase1Ops petals hfit ω.1 ++ pad) .median
      have hrun_mem : (runOps ds (chronoPhase1Ops petals hfit ω.1 ++ pad) ds.initMem).2 =
          realChronoPhase2Mem ds petals hfit ω.1 j := by
        rw [runOps_append]
        rfl
      rw [hrun_mem, runSetOps_append] at hev
      dsimp only [evalSetOp] at hev
      rw [runSetOps_chronoPhase1Ops] at hev
      rw [hev]
      have hsand := setMedian_after_chronoPhase2PadOps ha petals hmono hfit ω.1 j
      dsimp only at hsand
      rw [← huCard] at hsand
      exact hsand
    have hdec := nr18_claim16_chronogram_prefix_sum_determined ha petals hmono hfit ω.1 j
    rw [← hreal_ans, ← hans_eq] at hdec
    have hprefix_split : chronoPrefixGrayCount ω.1 j =
        (∑ k : {k : Fin a // k ≠ i}, ∑ ℓ : Fin b,
          if ℓ.val ≤ j.val then (if Smi ω.1 k ℓ then 1 else 0) else 0) +
        (∑ ℓ : Fin b, if ℓ.val < j.val then
          match prefixRowMask (ω.1 i) j ℓ with | some true => 1 | _ => 0 else 0) +
        (if ω.1 i j then 1 else 0) := by
      unfold chronoPrefixGrayCount Smi prefixRowMask
      have hsplit_a : ∀ ℓ : Fin b,
          (∑ k : Fin a, if ω.1 k ℓ then 1 else 0) =
            (if ω.1 i ℓ then 1 else 0) +
            ∑ k : {k : Fin a // k ≠ i}, if ω.1 k.1 ℓ then 1 else 0 :=
        fun ℓ => sum_fin_split_at i (fun k => if ω.1 k ℓ then 1 else 0)
      have houter : (∑ ℓ : Fin b, if ℓ.val ≤ j.val then
          ∑ k : Fin a, (if ω.1 k ℓ then 1 else 0) else 0) =
          (∑ ℓ : Fin b, if ℓ.val ≤ j.val then (if ω.1 i ℓ then 1 else 0) else 0) +
          (∑ k : {k : Fin a // k ≠ i}, ∑ ℓ : Fin b,
            if ℓ.val ≤ j.val then (if ω.1 k.1 ℓ then 1 else 0) else 0) := by
        simp_rw [hsplit_a]
        have : ∀ ℓ : Fin b,
            (if ℓ.val ≤ j.val then (if ω.1 i ℓ then 1 else 0) +
              ∑ k : {k : Fin a // k ≠ i}, if ω.1 k.1 ℓ then 1 else 0 else 0) =
            (if ℓ.val ≤ j.val then (if ω.1 i ℓ then 1 else 0) else 0) +
            (if ℓ.val ≤ j.val then ∑ k : {k : Fin a // k ≠ i}, if ω.1 k.1 ℓ then 1 else 0 else 0) := by
          intro ℓ; split_ifs <;> omega
        simp_rw [this, Finset.sum_add_distrib]
        congr 1
        have hmove : ∀ ℓ : Fin b,
            (if ℓ.val ≤ j.val then ∑ k : {k : Fin a // k ≠ i}, if ω.1 k.1 ℓ then 1 else 0 else 0) =
            ∑ k : {k : Fin a // k ≠ i}, if ℓ.val ≤ j.val then (if ω.1 k.1 ℓ then 1 else 0) else 0 := by
          intro ℓ; by_cases hle : ℓ.val ≤ j.val <;> simp [hle]
        simp_rw [hmove]
        exact Finset.sum_comm
      rw [houter]
      have hi_split : (∑ ℓ : Fin b, if ℓ.val ≤ j.val then (if ω.1 i ℓ then 1 else 0) else 0) =
          (∑ ℓ : Fin b, if ℓ.val < j.val then
            match (if ℓ.val < j.val then some (ω.1 i ℓ) else none) with
            | some true => 1 | _ => 0 else 0) +
          (if ω.1 i j then 1 else 0) := by
        have hb1 : (∑ ℓ : Fin b, if ℓ.val ≤ j.val then (if ω.1 i ℓ then 1 else 0) else 0) =
            (∑ ℓ : Fin b, if ℓ.val < j.val then (if ω.1 i ℓ then 1 else 0) else 0) +
            (if ω.1 i j then 1 else 0) := by
          have h1 : ∀ ℓ : Fin b,
              (if ℓ.val ≤ j.val then (if ω.1 i ℓ then 1 else 0) else 0) =
              (if ℓ.val < j.val then (if ω.1 i ℓ then 1 else 0) else 0) +
              (if ℓ = j then (if ω.1 i j then 1 else 0) else 0) := by
            intro ℓ
            by_cases hlt : ℓ.val < j.val
            · have hle : ℓ.val ≤ j.val := le_of_lt hlt
              have hne : ℓ ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
              simp [hlt, hle, hne]
            · by_cases heq : ℓ = j
              · subst heq; simp
              · have hgt : ¬ ℓ.val ≤ j.val := fun hle => heq (Fin.ext (by omega))
                simp [hlt, heq, hgt]
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
          simp only [Finset.mem_univ, ite_true]
        rw [hb1]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        by_cases hlt : ℓ.val < j.val
        · simp only [hlt, ↓reduceIte]
          cases ω.1 i ℓ <;> rfl
        · simp [hlt]
      rw [hi_split]
      omega
    unfold g_X
    dsimp only [condVar]
    rw [hdec, hprefix_split]
    cases ω.1 i j <;> simp
  have hle_prob := condEntropy_le_prob_of_det_on_false μ_j (fun ω => ω.1 i j)
    (fun ω => condVar ω.1) Ei ⟨g_E, hdet_E⟩ ⟨g_X, hdet_X⟩
  refine le_trans hle_prob ?_
  unfold FinDist.probEvent μ_j FinDist.condOn
  dsimp only
  have hm : (μ.map Prod.snd).prob j = (b : ℝ)⁻¹ := by
    let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
    unfold μ FinDist.map chronogramDist FinDist.uniform
    dsimp only
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun ω : (Fin a → Fin b → Bool) × Fin b => ω.2 = j).card =
        Fintype.card (Fin a → Fin b → Bool) := by
      refine Finset.card_bij (fun ω _ => ω.1) (fun _ _ => Finset.mem_univ _)
        (fun ⟨f₁, j₁⟩ h₁ ⟨f₂, j₂⟩ h₂ heq => Prod.ext heq
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
        (fun f _ => ⟨(f, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hcard, Nat.cast_mul]
    have hcp : (0 : ℝ) < (Fintype.card (Fin a → Fin b → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    field_simp [ne_of_gt hcp, ne_of_gt hbp]
  refine le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)
  by_cases h2 : ω.2 = j <;> by_cases hE : Ei ω = true <;> simp [h2, hE, hm, div_inv_eq_mul]

/-- **NR18 Theorem 2 (Expected Chronogram Lower Bound):**
Given a `t_ins`-flower `(petals, C)` with `p` petals, `b ≥ 4 * w * t_ins` (`w * t_ins ≥ 1`), and
`a * b * (b + 1) ≤ p / 3`, the expected number of probes made by `.median` on `chronogramDist a b`
is at least `a / 6` (and at least `a / 4` whenever `2 ≤ w * t_ins`). -/
theorem nr18_theorem2_chrono_expected_lb {n w t_ins a b p : ℕ}
    (ha : 1 ≤ a) (hwt : 1 ≤ w * t_ins) (hb4 : 4 * (w * t_ins) ≤ b)
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (X_ins : Fin n → Finset ℕ)
    (hins : ∀ i, (X_ins i).card ≤ t_ins ∧ TreeAccessesOnly (X_ins i) (ds.prog (.insert i)))
    (petals : Fin p → Fin n) (C : Finset ℕ)
    (hmono : StrictMono petals) (hcore_card : C.card ≤ t_ins)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_ins (petals idx₁) ∩ X_ins (petals idx₂) ⊆ C)
    (hfit : a * b * (b + 1) ≤ p / 3) :
    let μ := chronogramDist a b (by omega)
    let expProbes := ∑ ω : (Fin a → Fin b → Bool) × Fin b,
      μ.prob ω * (treeProbes (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2) : ℝ)
    (a : ℝ) / 6 ≤ expProbes ∧ (2 ≤ w * t_ins → (a : ℝ) / 4 ≤ expProbes) := by
  let _ : DecidableEq (Fin a → Fin b → Bool) := Fintype.decidablePiFintype
  let _ : DecidableEq (↥C → Fin (2 ^ w)) := Fintype.decidablePiFintype
  intro μ expProbes
  have hb_pos_nat : 0 < b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos_nat
  let Ei : Fin a → (Fin a → Fin b → Bool) × Fin b → Bool := fun i ω =>
    treeTouches (chronoCellBucket X_ins petals C hfit i) (ds.prog .median)
      (realChronoPhase2Mem ds petals hfit ω.1 ω.2)
  have hsum_Ei : (∑ i : Fin a, μ.probEvent (fun ω => Ei i ω = true)) ≤ expProbes := by
    have hpt : ∀ ω : (Fin a → Fin b → Bool) × Fin b,
        (∑ i : Fin a, if Ei i ω = true then μ.prob ω else 0) ≤
          μ.prob ω * (treeProbes (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2) : ℝ) := by
      intro ω
      have hcnt : (∑ i : Fin a, if Ei i ω = true then (1 : ℝ) else 0) ≤
          (treeProbes (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2) : ℝ) := by
        exact_mod_cast sum_treeTouches_disjoint_le_probes
          (chronoCellBucket X_ins petals C hfit)
          (fun i₁ i₂ hne => chronoCellBucket_disjoint X_ins petals C hfit hinter hne)
          (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2)
      calc
        (∑ i : Fin a, if Ei i ω = true then μ.prob ω else 0)
            = ∑ i : Fin a, μ.prob ω * (if Ei i ω = true then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ = μ.prob ω * ∑ i : Fin a, (if Ei i ω = true then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
        _ ≤ μ.prob ω * (treeProbes (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2) : ℝ) :=
              mul_le_mul_of_nonneg_left hcnt (μ.nonneg ω)
    calc
      ∑ i : Fin a, μ.probEvent (fun ω => Ei i ω = true)
          = ∑ i : Fin a, ∑ ω : (Fin a → Fin b → Bool) × Fin b,
              if Ei i ω = true then μ.prob ω else 0 := rfl
      _ = ∑ ω : (Fin a → Fin b → Bool) × Fin b, ∑ i : Fin a,
              if Ei i ω = true then μ.prob ω else 0 := Finset.sum_comm
      _ ≤ expProbes := Finset.sum_le_sum fun ω _ => hpt ω
  have hcoord_lb : ∀ i : Fin a,
      1 - (((w * t_ins : ℕ) : ℝ) + log2 ((b : ℝ) + 1)) / (b : ℝ) ≤
        μ.probEvent (fun ω => Ei i ω = true) := by
    intro i
    let _ : DecidableEq ({k : Fin a // k ≠ i} → Fin b → Bool) := Fintype.decidablePiFintype
    let Smi : (Fin a → Fin b → Bool) → ({k : Fin a // k ≠ i} → Fin b → Bool) :=
      fun f k => f k.1
    let Ci : (Fin a → Fin b → Bool) → (↥C → Fin (2 ^ w)) := fun f c =>
      (runOps ds (chronoPhase1PrefixOps petals hfit i.val f ++
        insertListOps (chronoGrayRowList petals hfit i (f i))) ds.initMem).2 c.1
    let cardSi : (Fin a → Fin b → Bool) → Fin (b + 1) := fun f =>
      ⟨∑ ℓ : Fin b, (if f i ℓ then 1 else 0), by
        calc
          (∑ ℓ : Fin b, if f i ℓ then 1 else 0) ≤ ∑ _ℓ : Fin b, 1 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = b := by simp
          _ < b + 1 := Nat.lt_succ_self b⟩
    have havg : (b : ℝ)⁻¹ *
        condEntropy μ (fun ω => ω.1 i) (fun ω => (Smi ω.1, (Ci ω.1, cardSi ω.1))) ≤
        μ.probEvent (fun ω => Ei i ω = true) := by
      have hchain := condEntropy_pi_chain_rule b μ (fun ω => ω.1 i)
        (fun ω => (Smi ω.1, (Ci ω.1, cardSi ω.1)))
      have hstep_le : ∀ j : Fin b,
          condEntropy μ (fun ω => ω.1 i j)
            (fun ω => ((Smi ω.1, (Ci ω.1, cardSi ω.1)), prefixMask j.val (ω.1 i))) ≤
          ∑ ω : (Fin a → Fin b → Bool) × Fin b,
            if ω.2 = j ∧ Ei i ω = true then μ.prob ω * (b : ℝ) else 0 := by
        intro j
        have hswap_step :
            condEntropy μ (fun ω => ω.1 i j)
              (fun ω => ((Smi ω.1, (Ci ω.1, cardSi ω.1)), prefixMask j.val (ω.1 i))) =
            condEntropy μ (fun ω => ω.1 i j)
              (fun ω => (prefixRowMask (ω.1 i) j, Smi ω.1, Ci ω.1, cardSi ω.1)) :=
          condEntropy_comp_equiv_right μ (fun ω => ω.1 i j)
            (fun ω => (prefixRowMask (ω.1 i) j, Smi ω.1, Ci ω.1, cardSi ω.1))
            (Equiv.prodComm _ _)
        rw [hswap_step]
        exact nr18_claim17_chronogram_entropy_step ha hb_pos_nat ds hcorr X_ins (fun y => (hins y).2)
          petals hmono C hfit hinter i j
      have hsum_chain :
          condEntropy μ (fun ω => ω.1 i) (fun ω => (Smi ω.1, (Ci ω.1, cardSi ω.1))) ≤
          ∑ j : Fin b, ∑ ω : (Fin a → Fin b → Bool) × Fin b,
            if ω.2 = j ∧ Ei i ω = true then μ.prob ω * (b : ℝ) else 0 := by
        rw [hchain]
        exact Finset.sum_le_sum fun j _ => hstep_le j
      rw [probEvent_chronogram_eq_avg hb_pos_nat (Ei i)]
      exact mul_le_mul_of_nonneg_left hsum_chain (inv_nonneg.mpr (le_of_lt hb_pos))
    have hsub := condEntropy_pair_ge_sub μ (fun ω => ω.1 i)
      (fun ω => (Ci ω.1, cardSi ω.1)) (fun ω => Smi ω.1)
    have hswap : condEntropy μ (fun ω => ω.1 i) (fun ω => (Smi ω.1, (Ci ω.1, cardSi ω.1))) =
        condEntropy μ (fun ω => ω.1 i) (fun ω => ((Ci ω.1, cardSi ω.1), Smi ω.1)) :=
      condEntropy_comp_equiv_right μ (fun ω => ω.1 i)
        (fun ω => ((Ci ω.1, cardSi ω.1), Smi ω.1)) (Equiv.prodComm _ _)
    have hcoord := condEntropy_chronogram_coord hb_pos_nat i
    have hent_pair : entropy μ (fun ω => (Ci ω.1, cardSi ω.1)) ≤
        ((w * t_ins : ℕ) : ℝ) + log2 ((b : ℝ) + 1) := by
      have hlog_Ci : entropy μ (fun ω => Ci ω.1) ≤ ((w * t_ins : ℕ) : ℝ) := by
        have hle := entropy_le_log2_card μ (fun ω => Ci ω.1) Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _)
        have hcardC : (Finset.univ : Finset (↥C → Fin (2 ^ w))).card = 2 ^ (w * C.card) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
        have hcardC_le : ((2 ^ (w * C.card) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (w * t_ins) := by
          have : 2 ^ (w * C.card) ≤ 2 ^ (w * t_ins) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hcore_card)
          exact_mod_cast this
        have hlogC_le : log2 ((Finset.univ : Finset (↥C → Fin (2 ^ w))).card : ℝ) ≤
            ((w * t_ins : ℕ) : ℝ) := by
          rw [hcardC]
          have h1 := log2_le_log2 (by positivity) hcardC_le
          rw [show (2 : ℝ) ^ (w * t_ins) = (2 : ℝ) ^ ((w * t_ins : ℕ) : ℤ) by norm_cast,
            log2_two_zpow] at h1
          simpa using h1
        exact le_trans hle hlogC_le
      have hlog_card : entropy μ (fun ω => cardSi ω.1) ≤ log2 ((b : ℝ) + 1) := by
        have hle := entropy_le_log2_card μ (fun ω => cardSi ω.1) Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _)
        have hcard_b : ((Finset.univ : Finset (Fin (b + 1))).card : ℝ) = (b : ℝ) + 1 := by
          simp
        rwa [hcard_b] at hle
      have hsub_ent : entropy μ (fun ω => (Ci ω.1, cardSi ω.1)) ≤
          entropy μ (fun ω => Ci ω.1) + entropy μ (fun ω => cardSi ω.1) := by
        have hpair := condEntropy_eq_entropy_pair_sub μ (fun ω => cardSi ω.1) (fun ω => Ci ω.1)
        have hce_le : condEntropy μ (fun ω => cardSi ω.1) (fun ω => Ci ω.1) ≤
            entropy μ (fun ω => cardSi ω.1) := condEntropy_le_entropy μ _ _
        have heq_comm : entropy μ (fun ω => (Ci ω.1, cardSi ω.1)) =
            entropy μ (fun ω => (cardSi ω.1, Ci ω.1)) :=
          (entropy_comp_equiv μ (fun ω => (Ci ω.1, cardSi ω.1)) (Equiv.prodComm _ _)).symm
        linarith
      linarith
    have hdiv_ge : 1 - (((w * t_ins : ℕ) : ℝ) + log2 ((b : ℝ) + 1)) / (b : ℝ) ≤
        (b : ℝ)⁻¹ * condEntropy μ (fun ω => ω.1 i) (fun ω => (Smi ω.1, (Ci ω.1, cardSi ω.1))) := by
      have hdiff_ge : (b : ℝ) - (((w * t_ins : ℕ) : ℝ) + log2 ((b : ℝ) + 1)) ≤
          condEntropy μ (fun ω => ω.1 i) (fun ω => (Smi ω.1, (Ci ω.1, cardSi ω.1))) := by
        rw [hswap]
        linarith
      calc
        1 - (((w * t_ins : ℕ) : ℝ) + log2 ((b : ℝ) + 1)) / (b : ℝ)
            = (b : ℝ)⁻¹ * ((b : ℝ) - (((w * t_ins : ℕ) : ℝ) + log2 ((b : ℝ) + 1))) := by
              field_simp [ne_of_gt hb_pos]
        _ ≤ (b : ℝ)⁻¹ * condEntropy μ (fun ω => ω.1 i) (fun ω => (Smi ω.1, (Ci ω.1, cardSi ω.1))) :=
              mul_le_mul_of_nonneg_left hdiff_ge (inv_nonneg.mpr (le_of_lt hb_pos))
    exact le_trans hdiv_ge havg
  constructor
  · have h6 := median_b_four_threshold_sixth hwt hb4
    have ha_le : (a : ℝ) / 6 ≤ ∑ i : Fin a, μ.probEvent (fun ω => Ei i ω = true) := by
      calc
        (a : ℝ) / 6 = ∑ _i : Fin a, (1 / 6 : ℝ) := by simp; ring
        _ ≤ ∑ i : Fin a, μ.probEvent (fun ω => Ei i ω = true) :=
            Finset.sum_le_sum fun i _ => le_trans h6 (hcoord_lb i)
    exact le_trans ha_le hsum_Ei
  · intro hwt2
    have h4 := median_b_four_threshold_quarter hwt2 hb4
    have ha_le : (a : ℝ) / 4 ≤ ∑ i : Fin a, μ.probEvent (fun ω => Ei i ω = true) := by
      calc
        (a : ℝ) / 4 = ∑ _i : Fin a, (1 / 4 : ℝ) := by simp; ring
        _ ≤ ∑ i : Fin a, μ.probEvent (fun ω => Ei i ω = true) :=
            Finset.sum_le_sum fun i _ => le_trans h4 (hcoord_lb i)
    exact le_trans ha_le hsum_Ei

/-- Any correct set-maintenance data structure over `Fin n` (`n ≥ 2`) with non-adaptive
insertions in time `t_ins` requires `1 ≤ t_ins`. -/
theorem CorrectSetDS.one_le_insert_of_two_le_nonadapt {n w t_ins : ℕ}
    {ds : CellProbeDS (SetOp n) (Option (Fin n)) w} (hcorr : CorrectSetDS ds)
    (hins : NonAdaptInserts ds t_ins) (hn : 2 ≤ n) : 1 ≤ t_ins := by
  by_contra h0
  have ht0 : t_ins = 0 := by omega
  subst ht0
  rcases hins with ⟨X_ins, hX_ins⟩
  have hX0 : ∀ i : Fin n, X_ins i = ∅ := fun i =>
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hX_ins i).1)
  have h0_lt : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  have hm0 : (evalTree (ds.prog (.insert ⟨0, h0_lt⟩)) ds.initMem).2 = ds.initMem := by
    funext a
    exact (evalTree_agree_of_subset (hX_ins _).2 Finset.Subset.rfl (fun _ _ => rfl)).2.2.1 a
      (by rw [hX0]; simp)
  have hm1 : (evalTree (ds.prog (.insert ⟨1, h1_lt⟩)) ds.initMem).2 = ds.initMem := by
    funext a
    exact (evalTree_agree_of_subset (hX_ins _).2 Finset.Subset.rfl (fun _ _ => rfl)).2.2.1 a
      (by rw [hX0]; simp)
  have hev0 := hcorr.eval_after [.insert ⟨0, h0_lt⟩] .median
  have hev1 := hcorr.eval_after [.insert ⟨1, h1_lt⟩] .median
  have hr0 : (runOps ds [.insert ⟨0, h0_lt⟩] ds.initMem).2 = ds.initMem := by
    simpa [runOps] using hm0
  have hr1 : (runOps ds [.insert ⟨1, h1_lt⟩] ds.initMem).2 = ds.initMem := by
    simpa [runOps] using hm1
  rw [hr0] at hev0
  rw [hr1] at hev1
  have hs0 : (runSetOps (∅ : Finset (Fin n)) [.insert ⟨0, h0_lt⟩]).1 = {⟨0, h0_lt⟩} := by
    simp [runSetOps, evalSetOp]
  have hs1 : (runSetOps (∅ : Finset (Fin n)) [.insert ⟨1, h1_lt⟩]).1 = {⟨1, h1_lt⟩} := by
    simp [runSetOps, evalSetOp]
  rw [hs0] at hev0
  rw [hs1] at hev1
  have hm_s0 : setMedian ({⟨0, h0_lt⟩} : Finset (Fin n)) = some ⟨0, h0_lt⟩ :=
    (setMedian_eq_some_iff _ _).mpr ⟨Finset.mem_singleton_self _, by
      unfold rankIn; simp⟩
  have hm_s1 : setMedian ({⟨1, h1_lt⟩} : Finset (Fin n)) = some ⟨1, h1_lt⟩ :=
    (setMedian_eq_some_iff _ _).mpr ⟨Finset.mem_singleton_self _, by
      unfold rankIn; simp⟩
  dsimp only [evalSetOp] at hev0 hev1
  rw [hm_s0] at hev0
  rw [hm_s1] at hev1
  have hval : (0 : ℕ) = 1 := congrArg Fin.val (Option.some.inj (hev0.symm.trans hev1))
  exact absurd hval (by decide)

/-- Any correct set-maintenance data structure over `Fin n` (`n ≥ 2`) with median probe bound
`t_med` requires `1 ≤ t_med`. -/
theorem CorrectSetDS.one_le_median_of_two_le {n w t_med : ℕ}
    {ds : CellProbeDS (SetOp n) (Option (Fin n)) w} (hcorr : CorrectSetDS ds)
    (hmed : MedianTimeLe ds t_med) (hn : 2 ≤ n) : 1 ≤ t_med := by
  by_contra h0
  have ht0 : t_med = 0 := by omega
  subst ht0
  have hdone : ∃ ans : Option (Fin n), ∀ m : Mem w, (evalTree (ds.prog .median) m).1 = ans := by
    cases htr : ds.prog .median with
    | done ans => exact ⟨ans, fun _ => rfl⟩
    | read addr next =>
        exfalso
        have hp := hmed ds.initMem
        rw [htr, treeProbes, treeTrace, List.length_cons] at hp
        omega
    | write addr val next =>
        exfalso
        have hp := hmed ds.initMem
        rw [htr, treeProbes, treeTrace, List.length_cons] at hp
        omega
  rcases hdone with ⟨ans, hans⟩
  have h0_lt : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  have hev0 := hcorr.eval_after [.insert ⟨0, h0_lt⟩] .median
  have hev1 := hcorr.eval_after [.insert ⟨1, h1_lt⟩] .median
  rw [hans, show (runSetOps (∅ : Finset (Fin n)) [.insert ⟨0, h0_lt⟩]).1 = {⟨0, h0_lt⟩} by
    simp [runSetOps, evalSetOp]] at hev0
  rw [hans, show (runSetOps (∅ : Finset (Fin n)) [.insert ⟨1, h1_lt⟩]).1 = {⟨1, h1_lt⟩} by
    simp [runSetOps, evalSetOp]] at hev1
  have hm_s0 : setMedian ({⟨0, h0_lt⟩} : Finset (Fin n)) = some ⟨0, h0_lt⟩ :=
    (setMedian_eq_some_iff _ _).mpr ⟨Finset.mem_singleton_self _, by unfold rankIn; simp⟩
  have hm_s1 : setMedian ({⟨1, h1_lt⟩} : Finset (Fin n)) = some ⟨1, h1_lt⟩ :=
    (setMedian_eq_some_iff _ _).mpr ⟨Finset.mem_singleton_self _, by unfold rankIn; simp⟩
  dsimp only [evalSetOp] at hev0 hev1
  rw [hm_s0] at hev0
  rw [hm_s1] at hev1
  have hval : (0 : ℕ) = 1 := congrArg Fin.val (Option.some.inj (hev0.symm.trans hev1))
  exact absurd hval (by decide)

/-- **NR18 Theorem 2 (Polynomial Form — Adaptive Median, Non-Adaptive Insertions):**
For every correct dynamic set data structure over `Fin n` (`n ≥ 2`) with non-adaptive insertions
in time `t_ins` and median query time `t_med`, `1 ≤ w`, `1 ≤ t_ins`, `1 ≤ t_med`, and
`n ≤ (672 * w ^ 2 * t_ins ^ 2 * t_med) ^ (t_ins + 1)`. -/
theorem nr18_theorem2_median_poly_lb {n w t_ins t_med : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : NonAdaptInserts ds t_ins) (hmed : MedianTimeLe ds t_med) (hn : 2 ≤ n) :
    1 ≤ w ∧ 1 ≤ t_ins ∧ 1 ≤ t_med ∧
      n ≤ (672 * w ^ 2 * t_ins ^ 2 * t_med) ^ (t_ins + 1) := by
  have hw1 : 1 ≤ w := hcorr.one_le_word_of_two_le hn
  have hins1 : 1 ≤ t_ins := CorrectSetDS.one_le_insert_of_two_le_nonadapt hcorr hins hn
  have hmed1 : 1 ≤ t_med := CorrectSetDS.one_le_median_of_two_le hcorr hmed hn
  refine ⟨hw1, hins1, hmed1, ?_⟩
  rcases hins with ⟨X_ins, hX_ins⟩
  let b := 4 * (w * t_ins)
  let a := 6 * t_med + 1
  let p := 3 * (a * b * (b + 1))
  have hwt1 : 1 ≤ w * t_ins := Nat.mul_pos hw1 hins1
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hb4 : 4 ≤ b := by dsimp only [b]; omega
  have hfit : a * b * (b + 1) ≤ p / 3 := by dsimp only [p]; omega
  have hn_le_p : n ≤ (p - 1) ^ (t_ins + 1) := by
    by_contra hgt
    have hn_gt : (p - 1) ^ (t_ins + 1) < n := Nat.lt_of_not_ge hgt
    obtain ⟨petals, C, hmono, hcore_card, _, hinter⟩ :=
      nr18_lemma9_flower_lemma t_ins p n X_ins (fun i => (hX_ins i).1) hn_gt
    have hchron := nr18_theorem2_chrono_expected_lb ha1 hwt1 le_rfl ds hcorr X_ins hX_ins
      petals C hmono hcore_card hinter hfit
    let μ := chronogramDist a b (by omega)
    have hexp_le : (∑ ω : (Fin a → Fin b → Bool) × Fin b,
        μ.prob ω * (treeProbes (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2) : ℝ)) ≤
        (t_med : ℝ) := by
      have hpt : ∀ ω : (Fin a → Fin b → Bool) × Fin b,
          μ.prob ω * (treeProbes (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2) : ℝ) ≤
            μ.prob ω * (t_med : ℝ) := fun ω =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmed _) (μ.nonneg ω)
      calc
        ∑ ω, μ.prob ω * (treeProbes (ds.prog .median) (realChronoPhase2Mem ds petals hfit ω.1 ω.2) : ℝ)
            ≤ ∑ ω, μ.prob ω * (t_med : ℝ) := Finset.sum_le_sum fun ω _ => hpt ω
        _ = (∑ ω, μ.prob ω) * (t_med : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = 1 * (t_med : ℝ) := by rw [μ.sum_one]
        _ = (t_med : ℝ) := one_mul _
    have hcontr : (a : ℝ) / 6 ≤ (t_med : ℝ) := le_trans hchron.1 hexp_le
    have ha_real : (a : ℝ) = 6 * (t_med : ℝ) + 1 := by dsimp only [a]; push_cast; ring
    linarith
  have hp_le : p - 1 ≤ 672 * w ^ 2 * t_ins ^ 2 * t_med := by
    have ha_le : a ≤ 7 * t_med := by dsimp only [a]; omega
    have hb1_le : b + 1 ≤ 2 * b := by omega
    calc
      p - 1 ≤ p := Nat.sub_le p 1
      _ = 3 * a * b * (b + 1) := by dsimp only [p]; ring
      _ ≤ 3 * (7 * t_med) * b * (2 * b) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 ha_le)) hb1_le
      _ = 672 * w ^ 2 * t_ins ^ 2 * t_med := by dsimp only [b]; ring
  exact le_trans hn_le_p (Nat.pow_le_pow_left hp_le _)

/-- **NR18 Theorem 2 (Adaptive Median Lower Bound):**
`t_med ≥ (1 / 672) * n ^ (1 / (t_ins + 1)) / (w ^ 2 * t_ins ^ 2)` for every correct dynamic
set data structure over `Fin n` (`n ≥ 2`) with non-adaptive insertions in time `t_ins`. -/
theorem nr18_theorem2_median_lb {n w t_ins t_med : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : NonAdaptInserts ds t_ins) (hmed : MedianTimeLe ds t_med) (hn : 2 ≤ n) :
    ((n : ℝ) ^ (1 / ((t_ins : ℝ) + 1))) / (672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2) ≤ (t_med : ℝ) := by
  obtain ⟨hw1, hins1, hmed1, hpoly⟩ := nr18_theorem2_median_poly_lb ds hcorr hins hmed hn
  have hreal : (n : ℝ) ≤ (672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2 * (t_med : ℝ)) ^ (t_ins + 1) := by
    exact_mod_cast hpoly
  have hden_pos : 0 < 672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2 := by positivity
  have hprod_pos : 0 < 672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2 * (t_med : ℝ) := by positivity
  have hpow : (n : ℝ) ^ (1 / ((t_ins : ℝ) + 1)) ≤ 672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2 * (t_med : ℝ) := by
    have hexp : ((t_ins + 1 : ℕ) : ℝ) * (1 / ((t_ins : ℝ) + 1)) = 1 := by
      push_cast
      exact mul_one_div_cancel (by positivity)
    have hrhs_eq : ((672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2 * (t_med : ℝ)) ^ ((t_ins + 1 : ℕ) : ℝ)) ^
        (1 / ((t_ins : ℝ) + 1)) = 672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2 * (t_med : ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hprod_pos), hexp, Real.rpow_one]
    have hrhs_pow : (n : ℝ) ≤ (672 * (w : ℝ) ^ 2 * (t_ins : ℝ) ^ 2 * (t_med : ℝ)) ^ ((t_ins + 1 : ℕ) : ℝ) := by
      rwa [Real.rpow_natCast]
    have hle := Real.rpow_le_rpow (by positivity) hrhs_pow (by positivity : 0 ≤ 1 / ((t_ins : ℝ) + 1))
    rwa [hrhs_eq] at hle
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

end Theorem2MedianChronogram

/-! ## Section 2: Adaptive Insert / Non-Adaptive Predecessor LB (`Theorem 3`, `Lemma 18`) -/

section Theorem3PredLB

/-- Any correct set-maintenance data structure over `Fin n` (`n ≥ 2`) with non-adaptive
predecessor queries in time `t_pred` requires `1 ≤ t_pred`. -/
theorem CorrectSetDS.one_le_pred_of_two_le {n w t_pred : ℕ}
    {ds : CellProbeDS (SetOp n) (Option (Fin n)) w} (hcorr : CorrectSetDS ds)
    (hpred : NonAdaptPreds ds t_pred) (hn : 2 ≤ n) : 1 ≤ t_pred := by
  by_contra h0
  have ht0 : t_pred = 0 := by omega
  subst ht0
  rcases hpred with ⟨X_pred, hX_pred⟩
  have h1_lt : 1 < n := by omega
  have h0_lt : 0 < n := by omega
  let q : Fin n := ⟨1, h1_lt⟩
  have hXq : X_pred q = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hX_pred q).1)
  have hconst : ∀ m : Mem w,
      (evalTree (ds.prog (.pred q)) m).1 = (evalTree (ds.prog (.pred q)) ds.initMem).1 := by
    intro m
    refine (evalTree_agree_of_subset (hX_pred q).2 Finset.Subset.rfl ?_).1
    intro a ha
    rw [hXq] at ha
    exact False.elim (Finset.notMem_empty a ha)
  have hev0 := CorrectSetDS.eval_after hcorr [.insert ⟨0, h0_lt⟩] (.pred q)
  have hev1 := CorrectSetDS.eval_after hcorr [.insert ⟨1, h1_lt⟩] (.pred q)
  rw [hconst] at hev0 hev1
  have hs0 : (runSetOps (∅ : Finset (Fin n)) [.insert ⟨0, h0_lt⟩]).1 = {⟨0, h0_lt⟩} := by
    simp [runSetOps, evalSetOp]
  have hs1 : (runSetOps (∅ : Finset (Fin n)) [.insert ⟨1, h1_lt⟩]).1 = {⟨1, h1_lt⟩} := by
    simp [runSetOps, evalSetOp]
  rw [hs0] at hev0
  rw [hs1] at hev1
  dsimp only [evalSetOp] at hev0 hev1
  have hp0 : setPred ({⟨0, h0_lt⟩} : Finset (Fin n)) q = some ⟨0, h0_lt⟩ := by
    rw [setPred_eq_some_iff]
    refine ⟨Finset.mem_singleton_self _, Fin.mk_le_mk.mpr (by omega), ?_⟩
    intro y hy _
    rw [Finset.mem_singleton.mp hy]
  have hp1 : setPred ({⟨1, h1_lt⟩} : Finset (Fin n)) q = some ⟨1, h1_lt⟩ := by
    rw [setPred_eq_some_iff]
    refine ⟨Finset.mem_singleton_self _, le_rfl, ?_⟩
    intro y hy _
    rw [Finset.mem_singleton.mp hy]
  rw [hp0] at hev0
  rw [hp1] at hev1
  have hval : (0 : ℕ) = 1 := congrArg Fin.val (Option.some.inj (hev0.symm.trans hev1))
  exact absurd hval (by decide)

/-- Element index `i * (s + 1)` inside block `i : Fin a` with `s` queries per block. -/
def predBlockElemIdx (a s p : ℕ) (hfit : a * (s + 1) ≤ p) (i : Fin a) : Fin p :=
  ⟨i.val * (s + 1), by
    have hi : i.val + 1 ≤ a := i.isLt
    have hmul : (i.val + 1) * (s + 1) ≤ a * (s + 1) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at hmul
    omega⟩

/-- `r`-th query index `i * (s + 1) + r + 1` inside block `i : Fin a`. -/
def predBlockQIdx (a s p : ℕ) (hfit : a * (s + 1) ≤ p) (i : Fin a) (r : Fin s) : Fin p :=
  ⟨i.val * (s + 1) + r.val + 1, by
    have hi : i.val + 1 ≤ a := i.isLt
    have hr : r.val < s := r.isLt
    have hmul : (i.val + 1) * (s + 1) ≤ a * (s + 1) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at hmul
    omega⟩

/-- Ordering: `predBlockElemIdx < predBlockQIdx` inside the same or larger block. -/
theorem predBlockElemIdx_lt_predBlockQIdx (a s p : ℕ) (hfit : a * (s + 1) ≤ p)
    {i k : Fin a} (r : Fin s) (hik : i.val ≤ k.val) :
    predBlockElemIdx a s p hfit i < predBlockQIdx a s p hfit k r := by
  change i.val * (s + 1) < k.val * (s + 1) + r.val + 1
  have hmul : i.val * (s + 1) ≤ k.val * (s + 1) := Nat.mul_le_mul_right _ hik
  omega

/-- Ordering: `predBlockQIdx` in block `i` is strictly less than `predBlockElemIdx` in block `k > i`. -/
theorem predBlockQIdx_lt_predBlockElemIdx (a s p : ℕ) (hfit : a * (s + 1) ≤ p)
    {i k : Fin a} (r : Fin s) (hik : i.val < k.val) :
    predBlockQIdx a s p hfit i r < predBlockElemIdx a s p hfit k := by
  change i.val * (s + 1) + r.val + 1 < k.val * (s + 1)
  have hr : r.val < s := r.isLt
  have hmul : (i.val + 1) * (s + 1) ≤ k.val * (s + 1) := Nat.mul_le_mul_right _ hik
  rw [add_mul, one_mul] at hmul
  omega

/-- Injectivity of `predBlockElemIdx` in `i`. -/
theorem predBlockElemIdx_inj (a s p : ℕ) (hfit : a * (s + 1) ≤ p) :
    Function.Injective (predBlockElemIdx a s p hfit) := by
  intro i₁ i₂ heq
  have hval : i₁.val * (s + 1) = i₂.val * (s + 1) := congrArg (Fin.val : Fin p → ℕ) heq
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos s) hval)

/-- Injectivity of `(i, r) ↦ predBlockQIdx a s p hfit i r`. -/
theorem predBlockQIdx_inj (a s p : ℕ) (hfit : a * (s + 1) ≤ p) :
    Function.Injective (fun ir : Fin a × Fin s => predBlockQIdx a s p hfit ir.1 ir.2) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
  have hval : i₁.val * (s + 1) + r₁.val + 1 = i₂.val * (s + 1) + r₂.val + 1 :=
    congrArg (Fin.val : Fin p → ℕ) heq
  have hr₁ : r₁.val < s := r₁.isLt
  have hr₂ : r₂.val < s := r₂.isLt
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm : (i₁.val + 1) * (s + 1) ≤ i₂.val * (s + 1) := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at hm
      omega
    · have hm : (i₂.val + 1) * (s + 1) ≤ i₁.val * (s + 1) := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at hm
      omega
  rw [hi] at hval
  have hr_eq : r₁.val = r₂.val := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hr_eq)

/-- Core-only predecessor evaluation `Pred_0(core, q)`. -/
def predOnCore {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (C : Finset ℕ) (core : ↥C → Fin (2 ^ w)) (q : Fin n) : Option (Fin n) :=
  (evalTree (ds.prog (.pred q))
    (fun addr => if h : addr ∈ C then core ⟨addr, h⟩ else ds.initMem addr)).1

/-- Number of block-`i` query indices `r : Fin s` where `predOnCore` agrees with `some (E_i)`. -/
def predMatchCount {n w a s p : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * (s + 1) ≤ p)
    (core : ↥C → Fin (2 ^ w)) (i : Fin a) : ℕ :=
  ∑ r : Fin s,
    if predOnCore ds C core (petals (predBlockQIdx a s p hfit i r)) =
        some (petals (predBlockElemIdx a s p hfit i))
    then 1 else 0

/-- Number of block-`i` query indices `r : Fin s` where `decide (predOnCore = some E_i) ≠ decide (i ∈ S)`. -/
def predErrCount {n w a s p : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * (s + 1) ≤ p)
    (S : Finset (Fin a)) (core : ↥C → Fin (2 ^ w)) (i : Fin a) : ℕ :=
  ∑ r : Fin s,
    if decide (predOnCore ds C core (petals (predBlockQIdx a s p hfit i r)) =
        some (petals (predBlockElemIdx a s p hfit i))) ≠ decide (i ∈ S)
    then 1 else 0

/-- Sum of `predErrCount` and `predMatchCount`: for `i ∈ S`, `match = s - err`; for `i ∉ S`, `match = err`. -/
theorem predMatchCount_add_predErrCount {n w a s p : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * (s + 1) ≤ p)
    (S : Finset (Fin a)) (core : ↥C → Fin (2 ^ w)) (i : Fin a) :
    (i ∈ S → predMatchCount ds petals C hfit core i + predErrCount ds petals C hfit S core i = s) ∧
    (i ∉ S → predMatchCount ds petals C hfit core i = predErrCount ds petals C hfit S core i) := by
  unfold predMatchCount predErrCount
  constructor
  · intro hi
    rw [← Finset.sum_add_distrib]
    calc
      ∑ r : Fin s,
          ((if predOnCore ds C core (petals (predBlockQIdx a s p hfit i r)) =
              some (petals (predBlockElemIdx a s p hfit i)) then 1 else 0) +
           (if decide (predOnCore ds C core (petals (predBlockQIdx a s p hfit i r)) =
              some (petals (predBlockElemIdx a s p hfit i))) ≠ decide (i ∈ S) then 1 else 0))
          = ∑ _r : Fin s, 1 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hm : predOnCore ds C core (petals (predBlockQIdx a s p hfit i r)) =
                some (petals (predBlockElemIdx a s p hfit i))
            · simp [hm, hi]
            · simp [hm, hi]
      _ = s := by simp
  · intro hni
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hm : predOnCore ds C core (petals (predBlockQIdx a s p hfit i r)) =
        some (petals (predBlockElemIdx a s p hfit i))
    · simp [hm, hni]
    · simp [hm, hni]

/-- Total core-vs-true error count over all blocks `i : Fin a` is at most `a * t_ins`,
proved via disjointness of `(X_pred (Q_{i, r}) \ C)` against the set of cells written by `S`'s insertions. -/
theorem predErrCount_sum_le {n w t_ins t_pred a s p : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : InsertTimeLe ds t_ins)
    (X_pred : Fin n → Finset ℕ)
    (hpred : ∀ x, (X_pred x).card ≤ t_pred ∧ TreeAccessesOnly (X_pred x) (ds.prog (.pred x)))
    (petals : Fin p → Fin n) (C : Finset ℕ) (hmono : StrictMono petals)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_pred (petals idx₁) ∩ X_pred (petals idx₂) ⊆ C)
    (hfit : a * (s + 1) ≤ p) (S : Finset (Fin a)) :
    let E : Fin a → Fin n := fun i => petals (predBlockElemIdx a s p hfit i)
    let ops : List (SetOp n) := insertListOps (S.toList.map E)
    let m_real := (runOps ds ops ds.initMem).2
    let core : ↥C → Fin (2 ^ w) := fun c => m_real c.1
    (∑ i : Fin a, predErrCount ds petals C hfit S core i) ≤ a * t_ins := by
  intro E ops m_real core
  let W : Finset ℕ := opsWriteSet ds ops ds.initMem
  have hW_card : W.card ≤ a * t_ins := by
    have hbd : ∀ op ∈ ops, ∀ m', treeProbes (ds.prog op) m' ≤ t_ins := by
      intro op hop m'
      dsimp only [ops, insertListOps] at hop
      rcases List.mem_map.mp hop with ⟨y, _, rfl⟩
      exact hins y m'
    have hc := opsWriteSet_card_le ds t_ins ops hbd ds.initMem
    have hlen : ops.length ≤ a := by
      dsimp only [ops, insertListOps]
      rw [List.length_map, List.length_map, Finset.length_toList]
      calc
        S.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ S
        _ = a := Finset.card_fin a
    exact le_trans hc (Nat.mul_le_mul_right t_ins hlen)
  let m_core : Mem w := fun addr => if h : addr ∈ C then core ⟨addr, h⟩ else ds.initMem addr
  let badPred : Fin a × Fin s → Bool := fun ir =>
    decide (decide (predOnCore ds C core (petals (predBlockQIdx a s p hfit ir.1 ir.2)) =
        some (E ir.1)) ≠ decide (ir.1 ∈ S))
  let Bad := (Finset.univ : Finset (Fin a × Fin s)).filter fun ir => badPred ir = true
  have hsum_eq : (∑ i : Fin a, predErrCount ds petals C hfit S core i) = Bad.card := by
    unfold predErrCount
    dsimp only [Bad, badPred]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    simp [E]
  let hitSet : Fin a × Fin s → Finset ℕ := fun ir =>
    W ∩ (X_pred (petals (predBlockQIdx a s p hfit ir.1 ir.2)) \ C)
  have hhit_ne : ∀ ir ∈ Bad, (hitSet ir).Nonempty := by
    intro ir hir
    have hir_bad := of_decide_eq_true (Finset.mem_filter.mp hir).2
    have hreal_set : (runSetOps (∅ : Finset (Fin n)) ops).1 = S.image E := by
      dsimp only [ops]
      rw [runSetOps_insertListOps, Finset.empty_union]
      ext x
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_image]
    have htrue : (evalTree (ds.prog (.pred (petals (predBlockQIdx a s p hfit ir.1 ir.2))))
        m_real).1 = some (E ir.1) ↔ ir.1 ∈ S := by
      have hev := CorrectSetDS.eval_after hcorr ops (.pred (petals (predBlockQIdx a s p hfit ir.1 ir.2)))
      rw [hreal_set] at hev
      dsimp only [evalSetOp] at hev
      change (evalTree (ds.prog (.pred (petals (predBlockQIdx a s p hfit ir.1 ir.2)))) m_real).1 =
        setPred (S.image E) (petals (predBlockQIdx a s p hfit ir.1 ir.2)) at hev
      rw [hev, setPred_eq_some_iff]
      constructor
      · rintro ⟨hmem, _, _⟩
        rcases Finset.mem_image.mp hmem with ⟨k, hk, heqk⟩
        have hEk : k = ir.1 := predBlockElemIdx_inj a s p hfit (hmono.injective heqk)
        rwa [← hEk]
      · intro hirS
        refine ⟨Finset.mem_image.mpr ⟨ir.1, hirS, rfl⟩, ?_, ?_⟩
        · exact le_of_lt (hmono (predBlockElemIdx_lt_predBlockQIdx a s p hfit ir.2 le_rfl))
        · intro y hy hyQ
          rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          by_contra hlt
          have hEk : E ir.1 < E k := lt_of_not_ge hlt
          have hk_gt : ir.1.val < k.val := by
            have hidx := hmono.lt_iff_lt.mp hEk
            change ir.1.val * (s + 1) < k.val * (s + 1) at hidx
            by_contra hle
            have hm := Nat.mul_le_mul_right (s + 1) (not_lt.mp hle)
            omega
          have hgt : petals (predBlockQIdx a s p hfit ir.1 ir.2) < E k :=
            hmono (predBlockQIdx_lt_predBlockElemIdx a s p hfit ir.2 hk_gt)
          exact lt_irrefl _ (lt_of_lt_of_le hgt hyQ)
    have hdiff : (evalTree (ds.prog (.pred (petals (predBlockQIdx a s p hfit ir.1 ir.2))))
          m_core).1 ≠
        (evalTree (ds.prog (.pred (petals (predBlockQIdx a s p hfit ir.1 ir.2))))
          m_real).1 := by
      intro heq
      have hdec_eq : decide (predOnCore ds C core
          (petals (predBlockQIdx a s p hfit ir.1 ir.2)) = some (E ir.1)) =
          decide (ir.1 ∈ S) := by
        unfold predOnCore; rw [decide_eq_decide]
        change (evalTree (ds.prog (.pred (petals (predBlockQIdx a s p hfit ir.1 ir.2))))
          m_core).1 = some (E ir.1) ↔ ir.1 ∈ S
        rw [heq]; exact htrue
      exact absurd hdec_eq hir_bad
    by_contra hempty
    have hagree : ∀ addr ∈ X_pred (petals (predBlockQIdx a s p hfit ir.1 ir.2)),
        m_core addr = m_real addr := by
      intro addr haX
      by_cases haC : addr ∈ C
      · simp [m_core, haC, core]
      · have hnotW : addr ∉ W := fun haW =>
          hempty ⟨addr, Finset.mem_inter.mpr ⟨haW, Finset.mem_sdiff.mpr ⟨haX, haC⟩⟩⟩
        have hm0 : m_core addr = ds.initMem addr := by simp [m_core, haC]
        rw [hm0]; exact (runOps_mem_eq_of_notMem_opsWriteSet ds ops ds.initMem hnotW).symm
    exact hdiff ((evalTree_agree_of_subset (hpred _).2 Finset.Subset.rfl hagree).1)
  have hhit_disj : Set.PairwiseDisjoint (Bad : Set (Fin a × Fin s)) hitSet := by
    refine fun p₁ _ p₂ _ hpne => Finset.disjoint_left.mpr fun addr h1 h2 => ?_
    rcases Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2 with ⟨ha1, haNotC⟩
    rcases Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2 with ⟨ha2, _⟩
    have hqne : predBlockQIdx a s p hfit p₁.1 p₁.2 ≠ predBlockQIdx a s p hfit p₂.1 p₂.2 :=
      fun heq => hpne (predBlockQIdx_inj a s p hfit heq)
    exact haNotC (hinter _ _ hqne (Finset.mem_inter.mpr ⟨ha1, ha2⟩))
  have hsubW : Bad.biUnion hitSet ⊆ W := fun _ h =>
    (Finset.mem_inter.mp (Finset.mem_biUnion.mp h).choose_spec.2).1
  calc
    (∑ i : Fin a, predErrCount ds petals C hfit S core i) = Bad.card := hsum_eq
    _ = ∑ _ir ∈ Bad, 1 := by simp
    _ ≤ ∑ ir ∈ Bad, (hitSet ir).card :=
          Finset.sum_le_sum fun ir hir => Finset.card_pos.mpr (hhit_ne ir hir)
    _ = (Bad.biUnion hitSet).card := (Finset.card_biUnion hhit_disj).symm
    _ ≤ W.card := Finset.card_le_card hsubW
    _ ≤ a * t_ins := hW_card

/-- Exception index set `Z_even(S) := {i : Fin a | a / 2 ≤ predErrCount ... i}` for even `a`-block
(`NR18 Lemma 18`, `[NR18-E0/E2]`: `≥ a / 2` guarantees zero ambiguity at ties). -/
def predBadSetEven {n w a p : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * (a + 1) ≤ p)
    (S : Finset (Fin a)) (core : ↥C → Fin (2 ^ w)) : Finset (Fin a) :=
  Finset.univ.filter fun i : Fin a =>
    a / 2 ≤ predErrCount ds petals C hfit S core i

/-- Exception index set `Z_odd(S) := {i : Fin a | a / 2 + 1 ≤ predErrCount ... i}` for `(a + 1)`-block
(`NR18 Lemma 18`, `[NR18-E0/E2]` odd-sized block alternative). -/
def predBadSetOdd {n w a p : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) (C : Finset ℕ) (hfit : a * (a + 2) ≤ p)
    (S : Finset (Fin a)) (core : ↥C → Fin (2 ^ w)) : Finset (Fin a) :=
  Finset.univ.filter fun i : Fin a =>
    a / 2 + 1 ≤ predErrCount ds petals C hfit S core i

/-- **NR18 Lemma 18 (`nr18_lemma18_pred_a_block`, `[NR18-E0/E2]` even `a`-block):**
For even `a ≥ 2`, `p ≥ a * (a + 1)`, let `Z = predBadSetEven ...`:
1. `Z.card ≤ 2 * t_ins` (via `(a / 2) * Z.card ≤ a * t_ins`);
2. For every `i ∉ Z`, `i ∈ S ↔ a / 2 < predMatchCount ... core i` (strict gap `≥ a/2 + 1` vs `≤ a/2 - 1`). -/
theorem nr18_lemma18_pred_a_block {n w t_ins t_pred a p : ℕ}
    (ha : 2 ≤ a) (ha_even : a % 2 = 0)
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : InsertTimeLe ds t_ins)
    (X_pred : Fin n → Finset ℕ)
    (hpred : ∀ x, (X_pred x).card ≤ t_pred ∧ TreeAccessesOnly (X_pred x) (ds.prog (.pred x)))
    (petals : Fin p → Fin n) (C : Finset ℕ) (hmono : StrictMono petals)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_pred (petals idx₁) ∩ X_pred (petals idx₂) ⊆ C)
    (hfit : a * (a + 1) ≤ p) (S : Finset (Fin a)) :
    let E : Fin a → Fin n := fun i => petals (predBlockElemIdx a a p hfit i)
    let m_real := (runOps ds (insertListOps (S.toList.map E)) ds.initMem).2
    let core : ↥C → Fin (2 ^ w) := fun c => m_real c.1
    let Z := predBadSetEven ds petals C hfit S core
    Z.card ≤ 2 * t_ins ∧
      ∀ i : Fin a, i ∉ Z →
        (i ∈ S ↔ a / 2 < predMatchCount ds petals C hfit core i) := by
  intro E m_real core Z
  have hsum := predErrCount_sum_le ds hcorr hins X_pred hpred petals C hmono hinter hfit S
  have ha_eq : a = 2 * (a / 2) := by omega
  have hhalf_pos : 0 < a / 2 := by omega
  have hZ_mul : (a / 2) * Z.card ≤ a * t_ins := by
    calc
      (a / 2) * Z.card = ∑ _i ∈ Z, a / 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ Z, predErrCount ds petals C hfit S core i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin a, predErrCount ds petals C hfit S core i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ Z)
      _ ≤ a * t_ins := hsum
  have hZ_le : Z.card ≤ 2 * t_ins := by
    have h1 : (a / 2) * Z.card ≤ (a / 2) * (2 * t_ins) := by
      have ha2 : 2 * (a / 2) = a := ha_eq.symm
      calc
        (a / 2) * Z.card ≤ a * t_ins := hZ_mul
        _ = 2 * (a / 2) * t_ins := by rw [ha2]
        _ = (a / 2) * (2 * t_ins) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hhalf_pos
  refine ⟨hZ_le, fun i hiZ => ?_⟩
  have herr_lt : predErrCount ds petals C hfit S core i < a / 2 :=
    not_le.mp fun hge => hiZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  have hpm := predMatchCount_add_predErrCount ds petals C hfit S core i
  exact ⟨fun hiS => by have := hpm.1 hiS; omega,
         fun hgt => by_contra fun hniS => by have := hpm.2 hniS; omega⟩

/-- **NR18 Lemma 18 (`nr18_lemma18_pred_odd_block`, `[NR18-E0/E2]` `(a + 1)`-block):**
For even `a ≥ 2`, `p ≥ a * (a + 2)`, let `Z' = predBadSetOdd ...`:
1. `(a / 2 + 1) * Z'.card ≤ a * t_ins` (hence `Z'.card ≤ 2 * t_ins`);
2. For every `i ∉ Z'`, `i ∈ S ↔ a / 2 + 1 ≤ predMatchCount ... core i`. -/
theorem nr18_lemma18_pred_odd_block {n w t_ins t_pred a p : ℕ}
    (ha : 2 ≤ a) (ha_even : a % 2 = 0)
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : InsertTimeLe ds t_ins)
    (X_pred : Fin n → Finset ℕ)
    (hpred : ∀ x, (X_pred x).card ≤ t_pred ∧ TreeAccessesOnly (X_pred x) (ds.prog (.pred x)))
    (petals : Fin p → Fin n) (C : Finset ℕ) (hmono : StrictMono petals)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_pred (petals idx₁) ∩ X_pred (petals idx₂) ⊆ C)
    (hfit : a * (a + 2) ≤ p) (S : Finset (Fin a)) :
    let E : Fin a → Fin n := fun i => petals (predBlockElemIdx a (a + 1) p hfit i)
    let m_real := (runOps ds (insertListOps (S.toList.map E)) ds.initMem).2
    let core : ↥C → Fin (2 ^ w) := fun c => m_real c.1
    let Z' := predBadSetOdd ds petals C hfit S core
    (a / 2 + 1) * Z'.card ≤ a * t_ins ∧ Z'.card ≤ 2 * t_ins ∧
      ∀ i : Fin a, i ∉ Z' →
        (i ∈ S ↔ a / 2 + 1 ≤ predMatchCount ds petals C hfit core i) := by
  intro E m_real core Z'
  have hsum := predErrCount_sum_le ds hcorr hins X_pred hpred petals C hmono hinter hfit S
  have ha_eq : a = 2 * (a / 2) := by omega
  have hZ_mul : (a / 2 + 1) * Z'.card ≤ a * t_ins := by
    calc
      (a / 2 + 1) * Z'.card = ∑ _i ∈ Z', (a / 2 + 1) := by simp [mul_comm]
      _ ≤ ∑ i ∈ Z', predErrCount ds petals C hfit S core i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin a, predErrCount ds petals C hfit S core i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ Z')
      _ ≤ a * t_ins := hsum
  have hZ_le : Z'.card ≤ 2 * t_ins := by
    have h1 : (a / 2) * Z'.card ≤ (a / 2) * (2 * t_ins) := by
      have ha2 : 2 * (a / 2) = a := ha_eq.symm
      calc
        (a / 2) * Z'.card ≤ (a / 2 + 1) * Z'.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ a * t_ins := hZ_mul
        _ = 2 * (a / 2) * t_ins := by rw [ha2]
        _ = (a / 2) * (2 * t_ins) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < a / 2)
  refine ⟨hZ_mul, hZ_le, fun i hiZ => ?_⟩
  have herr_le : predErrCount ds petals C hfit S core i ≤ a / 2 :=
    Nat.lt_succ_iff.mp (not_le.mp fun hgt => hiZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
  have hpm := predMatchCount_add_predErrCount ds petals C hfit S core i
  exact ⟨fun hiS => by have := hpm.1 hiS; omega,
         fun hge => by_contra fun hniS => by have := hpm.2 hniS; omega⟩

/-- **NR18 Theorem 3 Block-Encoding Step (`nr18_theorem3_block_encoding_bound`):**
Given a `t_pred`-flower `(petals, C)` on `X_pred` with `a ≥ 32` even and `a * (a + 1) ≤ p`,
either `a / 4 ≤ w * t_pred` or `a / (4 * (log₂ a + 1)) ≤ t_ins`, proved via `Prop 7`
(`nr18_prop7_sum_choose_mul_two_pow_le`) and `pred_a_thirtytwo_threshold`. -/
theorem nr18_theorem3_block_encoding_bound {n w t_ins t_pred a p : ℕ}
    (ha32 : 32 ≤ a) (ha_even : a % 2 = 0) (_hw1 : 1 ≤ w) (_hpred1 : 1 ≤ t_pred)
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : InsertTimeLe ds t_ins)
    (X_pred : Fin n → Finset ℕ)
    (hpred : ∀ x, (X_pred x).card ≤ t_pred ∧ TreeAccessesOnly (X_pred x) (ds.prog (.pred x)))
    (petals : Fin p → Fin n) (C : Finset ℕ) (hmono : StrictMono petals) (hcore_card : C.card ≤ t_pred)
    (hinter : ∀ idx₁ idx₂ : Fin p, idx₁ ≠ idx₂ → X_pred (petals idx₁) ∩ X_pred (petals idx₂) ⊆ C)
    (hfit : a * (a + 1) ≤ p) :
    (a : ℝ) / 4 ≤ ((w * t_pred : ℕ) : ℝ) ∨
      (a : ℝ) / (4 * (log2 (a : ℝ) + 1)) ≤ (t_ins : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlog_pos : 0 < log2 (a : ℝ) + 1 := by
    have hlog_nn : 0 ≤ log2 (a : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
    linarith
  by_cases h2t : a < 2 * t_ins
  · right
    have hlt_real : (a : ℝ) < 2 * (t_ins : ℝ) := by exact_mod_cast h2t
    have h1 : (a : ℝ) / 4 ≤ (t_ins : ℝ) := by linarith
    have h2 : (a : ℝ) / (4 * (log2 (a : ℝ) + 1)) ≤ (a : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have h1le : 1 ≤ log2 (a : ℝ) + 1 := by linarith [log2_nonneg ha1]
      nlinarith
    exact le_trans h2 h1
  · have hzm : 2 * t_ins ≤ a := not_lt.mp h2t
    let z_max := 2 * t_ins
    let encPairs : Finset (Finset (Fin a) × Finset (Fin a)) :=
      (Finset.range (z_max + 1)).biUnion fun z =>
        ((Finset.univ : Finset (Fin a)).powersetCard z).biUnion fun Z =>
          Z.powerset.image fun T => (Z, T)
    let encTable : Finset ((↥C → Fin (2 ^ w)) × (Finset (Fin a) × Finset (Fin a))) :=
      Finset.univ ×ˢ encPairs
    let E : Fin a → Fin n := fun i => petals (predBlockElemIdx a a p hfit i)
    let coreOf : Finset (Fin a) → (↥C → Fin (2 ^ w)) := fun S c =>
      (runOps ds (insertListOps (S.toList.map E)) ds.initMem).2 c.1
    let zOf : Finset (Fin a) → Finset (Fin a) := fun S =>
      predBadSetEven ds petals C hfit S (coreOf S)
    let enc : Finset (Fin a) → (↥C → Fin (2 ^ w)) × (Finset (Fin a) × Finset (Fin a)) :=
      fun S => (coreOf S, (zOf S, S ∩ zOf S))
    let dec : (↥C → Fin (2 ^ w)) × (Finset (Fin a) × Finset (Fin a)) → Finset (Fin a) :=
      fun code =>
        let core := code.1
        let Z := code.2.1
        let TinZ := code.2.2
        Finset.univ.filter fun i : Fin a =>
          if i ∈ Z then i ∈ TinZ else a / 2 < predMatchCount ds petals C hfit core i
    have hdec : ∀ S : Finset (Fin a), dec (enc S) = S := by
      intro S
      have hl18 := (nr18_lemma18_pred_a_block (by omega) ha_even ds hcorr hins X_pred hpred
        petals C hmono hinter hfit S).2
      ext i
      simp only [dec, enc, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hiZ : i ∈ zOf S
      · simp [hiZ, Finset.mem_inter]
      · simp only [hiZ, ↓reduceIte]
        exact (hl18 i hiZ).symm
    have henc_inj : Function.Injective enc := by
      intro S₁ S₂ heq
      have h := congrArg dec heq
      rwa [hdec S₁, hdec S₂] at h
    have henc_mem : ∀ S ∈ (Finset.univ : Finset (Finset (Fin a))), enc S ∈ encTable := by
      intro S _
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      have hZc : (zOf S).card ≤ 2 * t_ins :=
        (nr18_lemma18_pred_a_block (by omega) ha_even ds hcorr hins X_pred hpred
          petals C hmono hinter hfit S).1
      refine Finset.mem_biUnion.mpr ⟨(zOf S).card,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hZc le_rfl)), ?_⟩
      refine Finset.mem_biUnion.mpr
        ⟨zOf S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr
        ⟨S ∩ zOf S, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩
    have hcard_subsets : (2 ^ a : ℕ) ≤ encTable.card := by
      have h1 : (Finset.univ : Finset (Finset (Fin a))).card ≤ encTable.card :=
        Finset.card_le_card_of_injOn enc (fun S hS => henc_mem S hS) (fun S₁ _ S₂ _ h => henc_inj h)
      have h2 : (Finset.univ : Finset (Finset (Fin a))).card = 2 ^ a := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      rwa [h2] at h1
    have hencPairs_card : encPairs.card ≤ (a + 1) * (2 * a) ^ z_max := by
      have h1 : encPairs.card ≤ ∑ z ∈ Finset.range (z_max + 1),
          ((Finset.univ : Finset (Fin a)).powersetCard z).card * 2 ^ z := by
        calc
          encPairs.card ≤ ∑ z ∈ Finset.range (z_max + 1),
              (((Finset.univ : Finset (Fin a)).powersetCard z).biUnion fun Z =>
                Z.powerset.image fun T => (Z, T)).card := Finset.card_biUnion_le
          _ ≤ ∑ z ∈ Finset.range (z_max + 1),
              (((Finset.univ : Finset (Fin a)).powersetCard z).card * 2 ^ z) := by
              refine Finset.sum_le_sum fun z _ => ?_
              calc
                (((Finset.univ : Finset (Fin a)).powersetCard z).biUnion fun Z =>
                    Z.powerset.image fun T => (Z, T)).card
                    ≤ ∑ Z ∈ (Finset.univ : Finset (Fin a)).powersetCard z,
                        (Z.powerset.image fun T => (Z, T)).card := Finset.card_biUnion_le
                _ ≤ ∑ _Z ∈ (Finset.univ : Finset (Fin a)).powersetCard z, 2 ^ z := by
                    refine Finset.sum_le_sum fun Z hZ => ?_
                    have hZc : Z.card = z := (Finset.mem_powersetCard.mp hZ).2
                    exact le_trans Finset.card_image_le
                      (by rw [Finset.card_powerset, hZc])
                _ = ((Finset.univ : Finset (Fin a)).powersetCard z).card * 2 ^ z := by
                    simp
      have h2 : (∑ z ∈ Finset.range (z_max + 1),
          ((Finset.univ : Finset (Fin a)).powersetCard z).card * 2 ^ z) =
          ∑ z ∈ Finset.range (z_max + 1), Nat.choose a z * 2 ^ z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.card_powersetCard, Finset.card_fin]
      rw [h2] at h1
      exact le_trans h1 (nr18_prop7_sum_choose_mul_two_pow_le (by omega) hzm)
    have hencTable_card : encTable.card ≤ 2 ^ (w * t_pred) * ((a + 1) * (2 * a) ^ z_max) := by
      have hC_card : (Finset.univ : Finset (↥C → Fin (2 ^ w))).card ≤ 2 ^ (w * t_pred) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hcore_card)
      dsimp only [encTable]
      rw [Finset.card_product]
      exact Nat.mul_le_mul hC_card hencPairs_card
    have hpow_le : 2 ^ a ≤ 2 ^ (w * t_pred) * ((a + 1) * (2 * a) ^ (2 * t_ins)) :=
      le_trans hcard_subsets hencTable_card
    have hreal_le : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (w * t_pred) *
        (((a : ℝ) + 1) * (2 * (a : ℝ)) ^ (2 * t_ins)) := by
      exact_mod_cast hpow_le
    have hlog_ineq : (a : ℝ) ≤ ((w * t_pred : ℕ) : ℝ) + log2 ((a : ℝ) + 1) +
        (2 * (t_ins : ℝ)) * (log2 (a : ℝ) + 1) := by
      have hlog := log2_le_log2 (by positivity) hreal_le
      rw [show (2 : ℝ) ^ a = (2 : ℝ) ^ (a : ℤ) by norm_cast, log2_two_zpow,
        log2_mul (by positivity) (by positivity),
        show (2 : ℝ) ^ (w * t_pred) = (2 : ℝ) ^ ((w * t_pred : ℕ) : ℤ) by norm_cast,
        log2_two_zpow, log2_mul (by positivity) (by positivity), log2_pow,
        log2_mul (by norm_num) (ne_of_gt ha_pos), log2_two] at hlog
      push_cast at hlog
      have hwt_cast : ((w * t_pred : ℕ) : ℝ) = (w : ℝ) * (t_pred : ℝ) := by push_cast; rfl
      linarith
    have hthresh := (pred_a_thirtytwo_threshold ha32).1
    by_cases hpred_ok : (a : ℝ) / 4 ≤ ((w * t_pred : ℕ) : ℝ)
    · exact Or.inl hpred_ok
    · right
      have hpred_lt : ((w * t_pred : ℕ) : ℝ) < (a : ℝ) / 4 := lt_of_not_ge hpred_ok
      have hprod : (a : ℝ) / 2 ≤ (2 * (t_ins : ℝ)) * (log2 (a : ℝ) + 1) := by linarith
      have hdiv : (a : ℝ) / 4 ≤ (t_ins : ℝ) * (log2 (a : ℝ) + 1) := by linarith
      exact (div_le_iff₀ (by positivity : 0 < 4 * (log2 (a : ℝ) + 1))).mpr (by linarith)

/-- Constructive search returning the largest `k ≤ bound` with `(2 * k * (2 * k + 1)) ^ (t + 1) < n`. -/
def maxPredEvenHalf (n t_pred : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if (2 * (k + 1) * (2 * (k + 1) + 1)) ^ (t_pred + 1) < n then k + 1
      else maxPredEvenHalf n t_pred k

/-- Helper: `maxPredEvenHalf n t_pred B` is at most `B` and satisfies the strict lower bound
whenever `k > 0`. -/
theorem maxPredEvenHalf_spec (n t_pred : ℕ) :
    ∀ B : ℕ,
      maxPredEvenHalf n t_pred B ≤ B ∧
      (∀ m ≤ B, 0 < m → (2 * m * (2 * m + 1)) ^ (t_pred + 1) < n →
        1 ≤ maxPredEvenHalf n t_pred B ∧
        m ≤ maxPredEvenHalf n t_pred B ∧
        (2 * maxPredEvenHalf n t_pred B * (2 * maxPredEvenHalf n t_pred B + 1)) ^ (t_pred + 1) < n ∧
        (maxPredEvenHalf n t_pred B < B →
          n ≤ (2 * (maxPredEvenHalf n t_pred B + 1) *
            (2 * (maxPredEvenHalf n t_pred B + 1) + 1)) ^ (t_pred + 1))) := by
  intro B
  induction B with
  | zero =>
      refine ⟨le_rfl, ?_⟩
      intro m hm hpos _
      omega
  | succ B ih =>
      unfold maxPredEvenHalf
      split_ifs with hlt
      · refine ⟨le_rfl, ?_⟩
        intro m hm _ _
        refine ⟨by omega, hm, hlt, ?_⟩
        intro hbad
        omega
      · refine ⟨Nat.le_succ_of_le ih.1, ?_⟩
        intro m hm hm_pos hmlt
        have hmB : m ≤ B := by
          rcases Nat.eq_or_lt_of_le hm with rfl | hltm
          · exact absurd hmlt hlt
          · omega
        obtain ⟨h1, hm_le, hlt_res, hnext⟩ := ih.2 m hmB hm_pos hmlt
        refine ⟨h1, hm_le, hlt_res, ?_⟩
        intro _
        rcases Nat.eq_or_lt_of_le ih.1 with heq | hltB
        · rw [heq]
          exact not_lt.mp hlt
        · exact hnext hltB

/-- **NR18 Theorem 3 (Adaptive Insertions + Non-Adaptive Predecessor Lower Bound):**
For every correct dynamic set data structure over `Fin n` (`n ≥ 4`) with adaptive insertions in
worst-case time `t_ins` and non-adaptive predecessor queries in time `t_pred`:
either `t_pred ≥ log₂ n / (6 * (log₂ log₂ n + log₂ (1056 * w)))` OR
`t_ins ≥ n ^ (1 / (2 * (t_pred + 1))) / (12 * log₂ n)`. -/
theorem nr18_theorem3_nonadapt_pred_lb {n w t_ins t_pred : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : InsertTimeLe ds t_ins) (hpred : NonAdaptPreds ds t_pred) (hn : 4 ≤ n) :
    log2 (n : ℝ) / (6 * (log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ))) ≤ (t_pred : ℝ) ∨
      (n : ℝ) ^ (1 / (2 * ((t_pred : ℝ) + 1))) / (12 * log2 (n : ℝ)) ≤ (t_ins : ℝ) := by
  have hw1 : 1 ≤ w := hcorr.one_le_word_of_two_le (by omega)
  have hpred1 : 1 ≤ t_pred := CorrectSetDS.one_le_pred_of_two_le hcorr hpred (by omega)
  rcases hpred with ⟨X_pred, hX_pred⟩
  have hden1056_pos : 0 < log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4 : log2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, log2_two_zpow]; norm_num
    have hlc1 : 1 < log2 (n : ℝ) := by linarith [log2_le_log2 (by norm_num) hn4]
    have hl1 : 0 < log2 (log2 (n : ℝ)) := by unfold log2; exact div_pos (Real.log_pos hlc1) log_two_pos
    have hl2 : 0 ≤ log2 ((1056 * w : ℕ) : ℝ) :=
      log2_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ 1056 * w))
    linarith
  by_cases hn_small : n ≤ (32 * 33) ^ (t_pred + 1)
  · left
    have hpoly : n ≤ ((2 * t_pred + 1) * (1056 * w)) ^ (2 * t_pred + 1) := by
      have hbase : 32 * 33 ≤ (2 * t_pred + 1) * (1056 * w) := by
        have h1 : 32 * 33 = 1056 := by decide
        rw [h1]
        have h2 : 1 ≤ (2 * t_pred + 1) * w := Nat.mul_pos (by omega) hw1
        calc
          1056 ≤ 1056 * ((2 * t_pred + 1) * w) := Nat.le_mul_of_pos_right 1056 h2
          _ = (2 * t_pred + 1) * (1056 * w) := by ring
      have hexp : t_pred + 1 ≤ 2 * t_pred + 1 := by omega
      calc
        n ≤ (32 * 33) ^ (t_pred + 1) := hn_small
        _ ≤ ((2 * t_pred + 1) * (1056 * w)) ^ (t_pred + 1) := Nat.pow_le_pow_left hbase _
        _ ≤ ((2 * t_pred + 1) * (1056 * w)) ^ (2 * t_pred + 1) := Nat.pow_le_pow_right (by omega) hexp
    have hlog_3 := nr18_flower_poly_to_log_lb hn hw1 hpred1 (by decide : 2 ≤ 1056) hpoly
    have hdiv_le : log2 (n : ℝ) / (6 * (log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ))) ≤
        log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ))) := by
      have hn_pos : 0 < log2 (n : ℝ) := by
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog4 : log2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, log2_two_zpow]; norm_num
        linarith [log2_le_log2 (by norm_num) hn4]
      exact div_le_div_of_nonneg_left (le_of_lt hn_pos) (by linarith) (by linarith)
    exact le_trans hdiv_le hlog_3
  · have hn_gt16 : (32 * 33) ^ (t_pred + 1) < n := Nat.lt_of_not_ge hn_small
    have h16_le_n : 16 ≤ n := by
      have : 16 ≤ (32 * 33) ^ (t_pred + 1) :=
        le_trans (by decide : 16 ≤ 32 * 33) (Nat.le_self_pow (by omega) _)
      omega
    have hspec := (maxPredEvenHalf_spec n t_pred n).2 16 h16_le_n (by decide) hn_gt16
    let k := maxPredEvenHalf n t_pred n
    have hk_le_n : k ≤ n := (maxPredEvenHalf_spec n t_pred n).1
    have hk16 : 16 ≤ k := hspec.2.1
    have hlt_n : (2 * k * (2 * k + 1)) ^ (t_pred + 1) < n := hspec.2.2.1
    have hk_lt_n : k < n := by
      by_contra hge
      have hn_le_k : n ≤ k := not_lt.mp hge
      have h1 : n ≤ (2 * k * (2 * k + 1)) ^ (t_pred + 1) := by
        calc
          n ≤ k := hn_le_k
          _ ≤ 2 * k * (2 * k + 1) := by nlinarith
          _ ≤ (2 * k * (2 * k + 1)) ^ (t_pred + 1) := Nat.le_self_pow (by omega) _
      omega
    have hn_le_next : n ≤ (2 * (k + 1) * (2 * (k + 1) + 1)) ^ (t_pred + 1) := hspec.2.2.2 hk_lt_n
    let a := 2 * k
    let p := a * (a + 1)
    have ha32 : 32 ≤ a := by dsimp only [a]; omega
    have ha_even : a % 2 = 0 := by dsimp only [a]; omega
    have hp_gt : (p - 1) ^ (t_pred + 1) < n := by
      have : p - 1 ≤ 2 * k * (2 * k + 1) := by dsimp only [p, a]; omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_left this _) hlt_n
    obtain ⟨petals, C, hmono, hcore_card, _, hinter⟩ :=
      nr18_lemma9_flower_lemma t_pred p n X_pred (fun x => (hX_pred x).1) hp_gt
    have hblk := nr18_theorem3_block_encoding_bound ha32 ha_even hw1 hpred1 ds hcorr hins
      X_pred hX_pred petals C hmono hcore_card hinter le_rfl
    have hn_le_2a : n ≤ (2 * a) ^ (2 * (t_pred + 1)) := by
      have ha_next : 2 * (k + 1) * (2 * (k + 1) + 1) ≤ (2 * a) ^ 2 := by
        have hmul_next : 2 * (k + 1) * (2 * (k + 1) + 1) = (a + 2) * (a + 3) := by
          dsimp only [a]; ring
        rw [hmul_next]; nlinarith
      calc
        n ≤ (2 * (k + 1) * (2 * (k + 1) + 1)) ^ (t_pred + 1) := hn_le_next
        _ ≤ ((2 * a) ^ 2) ^ (t_pred + 1) := Nat.pow_le_pow_left ha_next _
        _ = (2 * a) ^ (2 * (t_pred + 1)) := by rw [← pow_mul]
    rcases hblk with hpred_bound | hins_bound
    · left
      let T := 2 * t_pred
      have hT1 : 1 ≤ T := by dsimp only [T]; omega
      have hna : n ≤ ((2 * T + 1) * (4 * w)) ^ (2 * T + 1) := by
        have ha_w : a ≤ 4 * (w * t_pred) := by
          have hr : (a : ℝ) ≤ 4 * ((w * t_pred : ℕ) : ℝ) := by linarith
          exact_mod_cast hr
        have hbase : 2 * a ≤ (2 * T + 1) * (4 * w) := by
          have hT_eq : (2 * T + 1) * (4 * w) = 16 * (w * t_pred) + 4 * w := by dsimp only [T]; ring
          rw [hT_eq]; omega
        have hexp : 2 * (t_pred + 1) ≤ 2 * T + 1 := by dsimp only [T]; omega
        calc n ≤ (2 * a) ^ (2 * (t_pred + 1)) := hn_le_2a
          _ ≤ ((2 * T + 1) * (4 * w)) ^ (2 * (t_pred + 1)) := Nat.pow_le_pow_left hbase _
          _ ≤ ((2 * T + 1) * (4 * w)) ^ (2 * T + 1) := Nat.pow_le_pow_right (by nlinarith) hexp
      have hlog_T := nr18_flower_poly_to_log_lb hn hw1 hT1 (by decide : 2 ≤ 4) hna
      have hlog_4_1056 : log2 ((4 * w : ℕ) : ℝ) ≤ log2 ((1056 * w : ℕ) : ℝ) :=
        log2_le_log2 (by exact_mod_cast (by omega : 0 < 4 * w))
          (by exact_mod_cast (by omega : 4 * w ≤ 1056 * w))
      have hden4_pos : 0 < log2 (log2 (n : ℝ)) + log2 ((4 * w : ℕ) : ℝ) := by
        have hlog4 : log2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, log2_two_zpow]; norm_num
        have hlc1 : 1 < log2 (n : ℝ) := by linarith [log2_le_log2 (by norm_num) (by exact_mod_cast hn : (4 : ℝ) ≤ n)]
        have hl1 : 0 < log2 (log2 (n : ℝ)) := by unfold log2; exact div_pos (Real.log_pos hlc1) log_two_pos
        linarith [log2_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * w) : (1 : ℝ) ≤ (4 * w : ℕ))]
      have hnum_nn : 0 ≤ log2 (n : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hdiv_1056 : log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ))) ≤
          log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((4 * w : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left hnum_nn (by linarith) (by linarith)
      have hdiv_T : log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ))) ≤
          (2 : ℝ) * (t_pred : ℝ) := by
        have hT_cast : ((T : ℕ) : ℝ) = 2 * (t_pred : ℝ) := by dsimp only [T]; push_cast; ring
        linarith
      have hhalf : log2 (n : ℝ) / (6 * (log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ))) =
          (log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((1056 * w : ℕ) : ℝ)))) / 2 := by
        field_simp [ne_of_gt hden1056_pos]; ring
      linarith
    · right
      have ha_ge_pow : (n : ℝ) ^ (1 / (2 * ((t_pred : ℝ) + 1))) / 2 ≤ (a : ℝ) := by
        have hreal : (n : ℝ) ≤ (2 * (a : ℝ)) ^ (2 * (t_pred + 1)) := by exact_mod_cast hn_le_2a
        have h2a_pos : (0 : ℝ) < 2 * (a : ℝ) := by exact_mod_cast (by omega : 0 < 2 * a)
        have hrpow : (n : ℝ) ≤ (2 * (a : ℝ)) ^ ((2 * (t_pred + 1) : ℕ) : ℝ) := by rwa [Real.rpow_natCast]
        have hpow := Real.rpow_le_rpow (by positivity) hrpow (by positivity : 0 ≤ 1 / (2 * ((t_pred : ℝ) + 1)))
        have hexp_eq : ((2 * (t_pred + 1) : ℕ) : ℝ) * (1 / (2 * ((t_pred : ℝ) + 1))) = 1 := by
          push_cast
          exact mul_one_div_cancel (by positivity)
        rw [← Real.rpow_mul (le_of_lt h2a_pos), hexp_eq, Real.rpow_one] at hpow; linarith
      have ha_lt_n : a < n := by
        have : a ≤ p := by dsimp only [p]; nlinarith
        have hp_lt_n : p < n := by
          have : p ≤ 2 * k * (2 * k + 1) := by dsimp only [p, a]; rfl
          exact lt_of_le_of_lt (le_trans this (Nat.le_self_pow (by omega) _)) hlt_n
        omega
      have hlog_n2 : 2 ≤ log2 (n : ℝ) := by
        have hlog4 : log2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, log2_two_zpow]; norm_num
        linarith [log2_le_log2 (by norm_num) (by exact_mod_cast hn : (4 : ℝ) ≤ n)]
      have hlog_a_le : log2 (a : ℝ) + 1 ≤ (3 / 2 : ℝ) * log2 (n : ℝ) := by
        have hle := log2_le_log2 (by exact_mod_cast (by omega : 0 < a) : (0 : ℝ) < a)
          (by exact_mod_cast le_of_lt ha_lt_n : (a : ℝ) ≤ n)
        linarith
      have hlog_a_pos : 0 < log2 (a : ℝ) + 1 := by
        linarith [log2_nonneg (by exact_mod_cast (by omega : 1 ≤ a) : (1 : ℝ) ≤ (a : ℝ))]
      have h12_eq : (n : ℝ) ^ (1 / (2 * ((t_pred : ℝ) + 1))) / (12 * log2 (n : ℝ)) ≤
          (a : ℝ) / (4 * (log2 (a : ℝ) + 1)) := by
        have hnum_nn : 0 ≤ (n : ℝ) ^ (1 / (2 * ((t_pred : ℝ) + 1))) := by positivity
        calc (n : ℝ) ^ (1 / (2 * ((t_pred : ℝ) + 1))) / (12 * log2 (n : ℝ))
              = ((n : ℝ) ^ (1 / (2 * ((t_pred : ℝ) + 1))) / 2) / (6 * log2 (n : ℝ)) := by ring
          _ ≤ (a : ℝ) / (6 * log2 (n : ℝ)) := div_le_div_of_nonneg_right ha_ge_pow (by linarith)
          _ ≤ (a : ℝ) / (4 * (log2 (a : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      exact le_trans h12_eq hins_bound

end Theorem3PredLB

/-! ## Section 3: Balanced Binary Search Tree Upper Bound (`Theorem 19`) -/

section Theorem19BSTUpperBound

/-- Binary tree node along the root-to-leaf path to `x : Fin (2 ^ h)` at depth `d ≤ h`.
At `d = 0`, `bstAncNode h 0 x = 1` (root); at `d = h`, `bstAncNode h h x = 2 ^ h + x.val` (leaf). -/
def bstAncNode (h d : ℕ) (x : Fin (2 ^ h)) : ℕ :=
  2 ^ d + x.val / 2 ^ (h - d)

/-- Root node invariant at `d = 0`. -/
theorem bstAncNode_zero (h : ℕ) (x : Fin (2 ^ h)) : bstAncNode h 0 x = 1 := by
  unfold bstAncNode
  have hx : x.val < 2 ^ h := x.isLt
  rw [Nat.sub_zero, pow_zero, Nat.div_eq_of_lt hx]

/-- Leaf node invariant at `d = h`. -/
theorem bstAncNode_self (h : ℕ) (x : Fin (2 ^ h)) : bstAncNode h h x = 2 ^ h + x.val := by
  unfold bstAncNode
  rw [Nat.sub_self, pow_zero, Nat.div_one]

/-- Range bound: `2 ^ d ≤ bstAncNode h d x < 2 ^ (d + 1)` whenever `d ≤ h`. -/
theorem bstAncNode_range {h d : ℕ} (hd : d ≤ h) (x : Fin (2 ^ h)) :
    2 ^ d ≤ bstAncNode h d x ∧ bstAncNode h d x < 2 ^ (d + 1) := by
  unfold bstAncNode
  have hmul : 2 ^ h = 2 ^ d * 2 ^ (h - d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  have hx : x.val < 2 ^ d * 2 ^ (h - d) := by
    rw [← hmul]; exact x.isLt
  have hq : x.val / 2 ^ (h - d) < 2 ^ d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [hpow2]; exact Nat.add_lt_add_left hq _

/-- Strict bound `1 ≤ bstAncNode h d x < 2 ^ h` for every internal depth `d < h`. -/
theorem bstAncNode_internal_lt {h d : ℕ} (hd : d < h) (x : Fin (2 ^ h)) :
    1 ≤ bstAncNode h d x ∧ bstAncNode h d x < 2 ^ h := by
  have hr := bstAncNode_range (le_of_lt hd) x
  have := Nat.one_le_pow d 2 (by decide); have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd; omega

/-- One-level recurrence: `bstAncNode h (d + 1) x = 2 * bstAncNode h d x + bit(d)`. -/
theorem bstAncNode_step {h d : ℕ} (hd : d < h) (x : Fin (2 ^ h)) :
    bstAncNode h (d + 1) x = 2 * bstAncNode h d x + (x.val / 2 ^ (h - 1 - d)) % 2 := by
  unfold bstAncNode
  have hpow : 2 ^ (h - d) = 2 ^ (h - 1 - d) * 2 := by
    rw [← pow_succ, show h - 1 - d + 1 = h - d by omega]
  have hdiv : x.val / 2 ^ (h - d) = (x.val / 2 ^ (h - 1 - d)) / 2 := by
    rw [hpow, Nat.div_div_eq_div_mul]
  have hdiv_mod := Nat.div_add_mod (x.val / 2 ^ (h - 1 - d)) 2
  rw [show h - (d + 1) = h - 1 - d by omega, hdiv, pow_succ']; omega

/-- Parent node identity `bstAncNode h (d + 1) x / 2 = bstAncNode h d x` for `d < h`. -/
theorem bstAncNode_div_two {h d : ℕ} (hd : d < h) (x : Fin (2 ^ h)) :
    bstAncNode h (d + 1) x / 2 = bstAncNode h d x := by
  rw [bstAncNode_step hd x]; have := Nat.mod_lt (x.val / 2 ^ (h - 1 - d)) Nat.two_pos; omega

/-- Ancestor equality at `d + 1` entails ancestor equality at `d`. -/
theorem bstAncNode_eq_parent_of_eq_child {h d : ℕ} (hd : d < h)
    {x y : Fin (2 ^ h)} (heq : bstAncNode h (d + 1) x = bstAncNode h (d + 1) y) :
    bstAncNode h d x = bstAncNode h d y := by
  have h1 := congrArg (· / 2) heq; rwa [bstAncNode_div_two hd x, bstAncNode_div_two hd y] at h1

/-- Key ordering invariant: every element in the left child of node `v` is strictly less than
every element in the right child of node `v`. -/
theorem bstAncNode_left_lt_right {h d v : ℕ} (_hd : d < h) {y z : Fin (2 ^ h)}
    (hy : bstAncNode h (d + 1) y = 2 * v) (hz : bstAncNode h (d + 1) z = 2 * v + 1) :
    y < z := by
  have hq : y.val / 2 ^ (h - (d + 1)) < z.val / 2 ^ (h - (d + 1)) := by
    unfold bstAncNode at hy hz; omega
  exact Fin.lt_def.mpr (Nat.lt_of_div_lt_div hq)

/-- Exact leaf characterization: at `d = h`, `bstAncNode h h y = 2 ^ h + x.val ↔ y = x`. -/
theorem bstAncNode_self_eq_iff (h : ℕ) (x y : Fin (2 ^ h)) :
    bstAncNode h h y = 2 ^ h + x.val ↔ y = x := by
  rw [bstAncNode_self]; exact ⟨fun heq => Fin.ext (by omega), fun heq => by subst heq; rfl⟩

/-- Partition of `Finset (Fin (2 ^ h))` under internal node `v` (`d < h`):
`filter (anc d = v) = filter (anc (d + 1) = 2 * v) ∪ filter (anc (d + 1) = 2 * v + 1)` (disjoint). -/
theorem bstSubtree_split {h d v : ℕ} (hd : d < h) (S : Finset (Fin (2 ^ h))) :
    S.filter (fun y => bstAncNode h d y = v) =
      S.filter (fun y => bstAncNode h (d + 1) y = 2 * v) ∪
      S.filter (fun y => bstAncNode h (d + 1) y = 2 * v + 1) := by
  ext y; simp only [Finset.mem_filter, Finset.mem_union]
  have hstep := bstAncNode_step hd y; have hmod := Nat.mod_lt (y.val / 2 ^ (h - 1 - d)) Nat.two_pos
  constructor
  · rintro ⟨hyS, hyv⟩; rw [hyv] at hstep
    by_cases hm0 : (y.val / 2 ^ (h - 1 - d)) % 2 = 0
    · rw [hm0] at hstep; exact Or.inl ⟨hyS, hstep⟩
    · have hm1 : (y.val / 2 ^ (h - 1 - d)) % 2 = 1 := by omega
      rw [hm1] at hstep; exact Or.inr ⟨hyS, hstep⟩
  · rintro (⟨hyS, hy0⟩ | ⟨hyS, hy1⟩)
    · exact ⟨hyS, by rw [← bstAncNode_div_two hd y, hy0]; omega⟩
    · exact ⟨hyS, by rw [← bstAncNode_div_two hd y, hy1]; omega⟩

/-- Disjointness of left and right child subtree filters. -/
theorem bstSubtree_disjoint (h d v : ℕ) (S : Finset (Fin (2 ^ h))) :
    Disjoint (S.filter fun y => bstAncNode h (d + 1) y = 2 * v)
      (S.filter fun y => bstAncNode h (d + 1) y = 2 * v + 1) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega

/-- Subtree filter cardinality bound: `|(S.filter (bstAncNode h d · = v))| ≤ 2 ^ (h - d)`. -/
theorem bstSubtree_card_le {h d v : ℕ} (hd : d ≤ h) (S : Finset (Fin (2 ^ h))) :
    (S.filter fun y : Fin (2 ^ h) => bstAncNode h d y = v).card ≤ 2 ^ (h - d) := by
  refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) ?_
  by_cases hv : v < 2 ^ d
  · have he : (Finset.univ : Finset (Fin (2 ^ h))).filter (fun y => bstAncNode h d y = v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y _ heq => by have := (bstAncNode_range hd y).1; omega
    rw [he, Finset.card_empty]; exact Nat.zero_le _
  · let offset := v - 2 ^ d
    rw [← Finset.card_range (2 ^ (h - d))]
    refine Finset.card_le_card_of_injOn (fun y : Fin (2 ^ h) => y.val - offset * 2 ^ (h - d))
      (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ heq => ?_)
    · have hey : bstAncNode h d y = v := (Finset.mem_filter.mp hy).2
      have hq : y.val / 2 ^ (h - d) = offset := by unfold bstAncNode at hey; omega
      have hdm := Nat.div_add_mod y.val (2 ^ (h - d))
      have hmod := Nat.mod_lt y.val (by positivity : 0 < 2 ^ (h - d))
      have hm_eq : offset * 2 ^ (h - d) + y.val % 2 ^ (h - d) = y.val := by rw [← hq]; linarith
      have hsub_eq : y.val - offset * 2 ^ (h - d) = y.val % 2 ^ (h - d) := by omega
      dsimp only; rw [hsub_eq]; exact Finset.mem_range.mpr hmod
    · have hey₁ : bstAncNode h d y₁ = v := (Finset.mem_filter.mp hy₁).2
      have hey₂ : bstAncNode h d y₂ = v := (Finset.mem_filter.mp hy₂).2
      have hq₁ : y₁.val / 2 ^ (h - d) = offset := by unfold bstAncNode at hey₁; omega
      have hq₂ : y₂.val / 2 ^ (h - d) = offset := by unfold bstAncNode at hey₂; omega
      have := hq₁ ▸ mul_comm _ (2 ^ (h - d)) ▸ Nat.mul_div_le y₁.val (2 ^ (h - d))
      have := hq₂ ▸ mul_comm _ (2 ^ (h - d)) ▸ Nat.mul_div_le y₂.val (2 ^ (h - d))
      dsimp only at heq; exact Fin.ext (by omega)

/-- Fixed tuple of `4 * h + 1` memory cell addresses accessed along the root-to-leaf path for `x`. -/
def bstPathAddrs (h : ℕ) (x : Fin (2 ^ h)) : Fin (4 * h + 1) → ℕ := fun idx =>
  if idx.val < 4 * h then 4 * bstAncNode h (idx.val / 4) x + idx.val % 4 else 4 * (2 ^ h + x.val)

/-- Clean evaluation of `bstPathAddrs` at internal slots `4 * d + r` (`d < h`, `r < 4`) and leaf `4 * h`. -/
theorem bstPathAddrs_slot (h : ℕ) (x : Fin (2 ^ h)) :
    (∀ (d r : ℕ) (hd : d < h) (hr : r < 4),
      bstPathAddrs h x ⟨4 * d + r, by omega⟩ = 4 * bstAncNode h d x + r) ∧
    bstPathAddrs h x ⟨4 * h, by omega⟩ = 4 * (2 ^ h + x.val) := by
  refine ⟨fun d r hd hr => ?_, by unfold bstPathAddrs; simp⟩
  unfold bstPathAddrs
  have hlt : 4 * d + r < 4 * h := by omega
  simp only [hlt, ↓reduceIte, show (4 * d + r) / 4 = d by omega, show (4 * d + r) % 4 = r by omega]

/-- Correct leaf bound for `h ≥ 1` (`1 < 2 ^ h`). -/
theorem two_pow_pos_of_one_le {h : ℕ} (hh : 1 ≤ h) : 1 < 2 ^ h := by
  have := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hh); omega

/-- Clean leaf constructor for `bstUpdateFold` without `0 < h` runtime branch ambiguity. -/
def bstUpdateRun (h : ℕ) (hh : 1 ≤ h) (isIns : Bool) (x : Fin (2 ^ h))
    (vals : Fin (4 * h + 1) → Fin (2 ^ h)) :
    (rem : ℕ) → ℕ × ℕ × (Fin (4 * h + 1) → Fin (2 ^ h))
  | 0 =>
      let leafVal : Fin (2 ^ h) := ⟨if isIns then 1 else 0, by
        split_ifs
        · exact two_pow_pos_of_one_le hh
        · exact Nat.two_pow_pos h⟩
      (if isIns then 1 else 0, if isIns then x.val else 0,
        Function.update vals ⟨4 * h, Nat.lt_succ_self _⟩ leafVal)
  | k + 1 =>
      let res := bstUpdateRun h hh isIns x vals k
      let c := res.1
      let mx := res.2.1
      let vec := res.2.2
      if hlt : k < h then
        let d := h - 1 - k
        let i0 : Fin (4 * h + 1) := ⟨4 * d, by omega⟩
        let i1 : Fin (4 * h + 1) := ⟨4 * d + 1, by omega⟩
        let i2 : Fin (4 * h + 1) := ⟨4 * d + 2, by omega⟩
        let i3 : Fin (4 * h + 1) := ⟨4 * d + 3, by omega⟩
        let c' : Fin (2 ^ h) := ⟨c % (2 ^ h), Nat.mod_lt _ (Nat.two_pow_pos h)⟩
        let mx' : Fin (2 ^ h) := ⟨mx % (2 ^ h), Nat.mod_lt _ (Nat.two_pow_pos h)⟩
        if (x.val / 2 ^ k) % 2 = 1 then
          let lc := (vec i0).val
          let lmx := (vec i2).val
          let vec1 := Function.update vec i1 c'
          let vec2 := Function.update vec1 i3 mx'
          (lc + c, if 0 < c then mx else if 0 < lc then lmx else 0, vec2)
        else
          let rc := (vec i1).val
          let rmx := (vec i3).val
          let vec1 := Function.update vec i0 c'
          let vec2 := Function.update vec1 i2 mx'
          (c + rc, if 0 < rc then rmx else if 0 < c then mx else 0, vec2)
      else res

/-- Non-adaptive `insert` / `delete` operation on `bstDS h` (`4 * h + 1` fixed cells). -/
def bstUpdateOp (h : ℕ) (hh : 1 ≤ h) (isIns : Bool) (x : Fin (2 ^ h)) :
    NonAdaptOp h (Option (Fin (2 ^ h))) (4 * h + 1) where
  addrs := bstPathAddrs h x
  eval vals := (none, (bstUpdateRun h hh isIns x vals h).2.2)

/-- Recursive scan from `d - 1` down to `0` finding deepest left-branch sibling ancestor with `lc > 0`. -/
def bstPredScan (h : ℕ) (x : Fin (2 ^ h)) (vals : Fin (4 * h + 1) → Fin (2 ^ h)) :
    ℕ → Option (Fin (2 ^ h))
  | 0 => none
  | d + 1 =>
      if hlt : d < h then
        if (x.val / 2 ^ (h - 1 - d)) % 2 = 1 ∧ 0 < (vals ⟨4 * d, by omega⟩).val then
          some (vals ⟨4 * d + 2, by omega⟩)
        else
          bstPredScan h x vals d
      else
        bstPredScan h x vals d

/-- Non-adaptive `pred x` operation on `bstDS h` (`4 * h + 1` fixed cells). -/
def bstPredOp (h : ℕ) (x : Fin (2 ^ h)) :
    NonAdaptOp h (Option (Fin (2 ^ h))) (4 * h + 1) where
  addrs := bstPathAddrs h x
  eval vals :=
    (if (vals ⟨4 * h, Nat.lt_succ_self _⟩).val = 1 then some x
     else bstPredScan h x vals h, vals)

/-- Adaptive `k`-th order statistic decision tree on `bstDS h`, probing `1` cell per level (`rem` probes). -/
def bstKthAux (h : ℕ) : ℕ → ℕ → ℕ → ProbeTree h (Option (Fin (2 ^ h)))
  | 0, v, _ =>
      if hlt : v - 2 ^ h < 2 ^ h then .done (some ⟨v - 2 ^ h, hlt⟩) else .done none
  | rem + 1, v, k =>
      .read (4 * v + 0) fun lc =>
        if k < lc.val then bstKthAux h rem (2 * v) k
        else bstKthAux h rem (2 * v + 1) (k - lc.val)

/-- Adaptive `.min` tree (`0`th element when nonempty, `≤ h + 2` probes). -/
def bstMinTree (h : ℕ) : ProbeTree h (Option (Fin (2 ^ h))) :=
  .read 4 fun lc =>
    .read 5 fun rc =>
      if lc.val + rc.val = 0 then .done none
      else bstKthAux h h 1 0

/-- Adaptive `.median` tree (`(|S| - 1) / 2`th element when nonempty, `≤ h + 2` probes). -/
def bstMedianTree (h : ℕ) : ProbeTree h (Option (Fin (2 ^ h))) :=
  .read 4 fun lc =>
    .read 5 fun rc =>
      if lc.val + rc.val = 0 then .done none
      else bstKthAux h h 1 ((lc.val + rc.val - 1) / 2)

/-- Explicit balanced BST cell-probe data structure (`NR18 Appendix A, Theorem 19`) over universe
`Fin (2 ^ h)` with word size `w = h`. -/
def bstDS (h : ℕ) (hh : 1 ≤ h) : CellProbeDS (SetOp (2 ^ h)) (Option (Fin (2 ^ h))) h where
  initMem _ := ⟨0, Nat.two_pow_pos h⟩
  prog
    | .insert x => (bstUpdateOp h hh true x).toProbeTree
    | .delete x => (bstUpdateOp h hh false x).toProbeTree
    | .pred x => (bstPredOp h x).toProbeTree
    | .min => bstMinTree h
    | .median => bstMedianTree h

/-- Memory invariant `BSTInv h m S` for `bstDS h`:
1. Every leaf stores `1` iff `x ∈ S`, `0` otherwise.
2. Every internal node `v ∈ [2^d, 2^(d+1) - 1]` (`d < h`) stores exact `leftCount`, `rightCount`,
   `leftMax` (when `left` nonempty), and `rightMax` (when `right` nonempty). -/
def BSTInv (h : ℕ) (m : Mem h) (S : Finset (Fin (2 ^ h))) : Prop :=
  (∀ x : Fin (2 ^ h), (m (4 * (2 ^ h + x.val))).val = if x ∈ S then 1 else 0) ∧
  ∀ (d v : ℕ), d < h → 2 ^ d ≤ v → v < 2 ^ (d + 1) →
    let SL := S.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v
    let SR := S.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v + 1
    (m (4 * v + 0)).val = SL.card ∧
    (m (4 * v + 1)).val = SR.card ∧
    (∀ hL : SL.Nonempty, (m (4 * v + 2)).val = (SL.max' hL).val) ∧
    (∀ hR : SR.Nonempty, (m (4 * v + 3)).val = (SR.max' hR).val)

/-- Initial all-zero memory satisfies `BSTInv h (bstDS h hh).initMem ∅`. -/
theorem bstInv_init (h : ℕ) (hh : 1 ≤ h) : BSTInv h (bstDS h hh).initMem ∅ := by
  constructor
  · intro x; simp [bstDS]
  · intro d v _ _ _
    simp [bstDS]

/-- Exact probe bound `treeProbes (bstKthAux h rem v k) m = rem`. -/
theorem bstKthAux_probes (h rem v k : ℕ) (m : Mem h) :
    treeProbes (bstKthAux h rem v k) m = rem := by
  induction rem generalizing v k m with
  | zero =>
      unfold bstKthAux
      split_ifs <;> simp [treeProbes, treeTrace]
  | succ rem' ih =>
      unfold bstKthAux treeProbes
      simp only [treeTrace, List.length_cons]
      split_ifs
      · exact congrArg Nat.succ (ih (2 * v) k m)
      · exact congrArg Nat.succ (ih (2 * v + 1) (k - (m (4 * v + 0)).val) m)

/-- Both `.min` and `.median` on `bstDS h hh` make at most `h + 2 ≤ 2 * h + 2` cell probes. -/
theorem bstDS_min_median_probes (h : ℕ) (hh : 1 ≤ h) (m : Mem h) :
    treeProbes ((bstDS h hh).prog .min) m ≤ h + 2 ∧
    treeProbes ((bstDS h hh).prog .median) m ≤ h + 2 := by
  constructor
  · change treeProbes (bstMinTree h) m ≤ h + 2
    unfold bstMinTree treeProbes; simp only [treeTrace, List.length_cons]
    split_ifs
    · simp [treeTrace]
    · have hp := bstKthAux_probes h h 1 0 m
      change (treeTrace (bstKthAux h h 1 0) m).length = h at hp; omega
  · change treeProbes (bstMedianTree h) m ≤ h + 2
    unfold bstMedianTree treeProbes; simp only [treeTrace, List.length_cons]
    split_ifs
    · simp [treeTrace]
    · have hp := bstKthAux_probes h h 1 (((m 4).val + (m 5).val - 1) / 2) m
      change (treeTrace (bstKthAux h h 1 _ ) m).length = h at hp; omega

/-- Exact `setKth` evaluation of `bstKthAux h rem v k` whenever `v ∈ [2^d, 2^(d+1) - 1]`,
`rem = h - d`, and `k < (S.filter (bstAncNode h d · = v)).card`. -/
theorem bstKthAux_eval_eq_setKth {h : ℕ} (S : Finset (Fin (2 ^ h))) (m : Mem h)
    (hinv : BSTInv h m S) :
    ∀ (rem d v k : ℕ), rem + d = h → 2 ^ d ≤ v → v < 2 ^ (d + 1) →
      k < (S.filter fun y : Fin (2 ^ h) => bstAncNode h d y = v).card →
      (evalTree (bstKthAux h rem v k) m).1 =
        setKth (S.filter fun y : Fin (2 ^ h) => bstAncNode h d y = v) k := by
  intro rem; induction rem with
  | zero =>
      intro d v k hsum hv1 hv2 hk
      have hd : d = h := by omega
      subst d
      have hv_lt : v - 2 ^ h < 2 ^ h := by rw [pow_succ'] at hv2; omega
      let x : Fin (2 ^ h) := ⟨v - 2 ^ h, hv_lt⟩
      have hfilt : (S.filter fun y : Fin (2 ^ h) => bstAncNode h h y = v) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨_, hy⟩ => by rw [bstAncNode_self] at hy; exact Fin.ext (by dsimp [x]; omega), ?_⟩
        intro rfl; by_contra hnot
        have hempty : S.filter (fun y : Fin (2 ^ h) => bstAncNode h h y = v) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun z hzS hz => by
            have hzx : z = x := by rw [bstAncNode_self] at hz; exact Fin.ext (by dsimp [x]; omega)
            rw [hzx] at hzS; exact hnot ⟨hzS, by rw [bstAncNode_self]; dsimp [x]; omega⟩
        rw [hempty, Finset.card_empty] at hk; omega
      rw [hfilt, Finset.card_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      unfold bstKthAux; simp only [hv_lt, ↓reduceDIte, evalTree]; rw [hfilt]; symm
      exact (setKth_eq_some_iff _ 0 x).mpr ⟨Finset.mem_singleton_self x, by unfold rankIn; simp⟩
  | succ rem' ih =>
      intro d v k hsum hv1 hv2 hk
      have hd : d < h := by omega
      have hnode := hinv.2 d v hd hv1 hv2
      let SL := S.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v
      let SR := S.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v + 1
      have hsplit : S.filter (fun y : Fin (2 ^ h) => bstAncNode h d y = v) = SL ∪ SR :=
        bstSubtree_split hd S
      have hk_u : k < (SL ∪ SR).card := by rwa [← hsplit]
      have hLR : ∀ y ∈ SL, ∀ z ∈ SR, y < z := fun y hy z hz =>
        bstAncNode_left_lt_right hd (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
      have hsp := setKth_disj_union SL SR hLR k hk_u
      unfold bstKthAux; simp only [evalTree]; rw [hnode.1]
      by_cases hkl : k < SL.card
      · have hv1' : 2 ^ (d + 1) ≤ 2 * v := by rw [pow_succ']; omega
        have hv2' : 2 * v < 2 ^ (d + 1 + 1) := by rw [pow_succ']; omega
        have hif : (if k < SL.card then bstKthAux h rem' (2 * v) k
            else bstKthAux h rem' (2 * v + 1) (k - SL.card)) = bstKthAux h rem' (2 * v) k :=
          ite_eq_left_iff.mpr fun hc => False.elim (hc hkl)
        rw [hif, ih (d + 1) (2 * v) k (by omega) hv1' hv2' hkl, hsplit, hsp.1 hkl]
      · have hk_ge : SL.card ≤ k := not_lt.mp hkl
        have hcard : (SL ∪ SR).card = SL.card + SR.card :=
          Finset.card_union_of_disjoint (bstSubtree_disjoint h d v S)
        have hk_sr : k - SL.card < SR.card := by omega
        have hv1' : 2 ^ (d + 1) ≤ 2 * v + 1 := by rw [pow_succ']; omega
        have hv2' : 2 * v + 1 < 2 ^ (d + 1 + 1) := by rw [pow_succ']; omega
        have hif : (if k < SL.card then bstKthAux h rem' (2 * v) k
            else bstKthAux h rem' (2 * v + 1) (k - SL.card)) =
            bstKthAux h rem' (2 * v + 1) (k - SL.card) :=
          ite_eq_right_iff.mpr fun hc => False.elim (hkl hc)
        rw [hif, ih (d + 1) (2 * v + 1) (k - SL.card) (by omega) hv1' hv2' hk_sr,
          hsplit, hsp.2 hk_ge]

/-- Read-only preservation of `bstKthAux` memory state. -/
theorem bstKthAux_mem (h rem v k : ℕ) (m : Mem h) :
    (evalTree (bstKthAux h rem v k) m).2 = m := by
  induction rem generalizing v k m with
  | zero => unfold bstKthAux; split_ifs <;> rfl
  | succ rem' ih =>
      unfold bstKthAux; dsimp only [evalTree]; split_ifs
      · exact ih (2 * v) k m
      · exact ih (2 * v + 1) (k - (m (4 * v + 0)).val) m

/-- Root left/right decomposition under `BSTInv h m S` for `1 ≤ h`. -/
theorem bstRoot_counts {h : ℕ} (hh : 1 ≤ h) {S : Finset (Fin (2 ^ h))} {m : Mem h}
    (hinv : BSTInv h m S) :
    (S.filter fun y : Fin (2 ^ h) => bstAncNode h 0 y = 1) = S ∧
    S.card = (m 4).val + (m 5).val := by
  have hroot : (S.filter fun y : Fin (2 ^ h) => bstAncNode h 0 y = 1) = S := by
    ext y; simp [bstAncNode_zero h y]
  have hsplit := bstSubtree_split (d := 0) (v := 1) (by omega) S; rw [hroot] at hsplit
  have hnode := hinv.2 0 1 (by omega) (by simp) (by simp)
  have hcard : S.card = (S.filter fun y => bstAncNode h 1 y = 2).card +
      (S.filter fun y => bstAncNode h 1 y = 3).card := by
    conv_lhs => rw [hsplit]
    exact Finset.card_union_of_disjoint (bstSubtree_disjoint h 0 1 S)
  exact ⟨hroot, by rw [hnode.1, hnode.2.1, ← hcard]⟩

/-- Exact `.min` correctness (answer and memory preservation) of `bstMinTree h` under `BSTInv h m S`. -/
theorem bstMinTree_eval_eq_setMin {h : ℕ} (hh : 1 ≤ h) {S : Finset (Fin (2 ^ h))} {m : Mem h}
    (hinv : BSTInv h m S) :
    (evalTree (bstMinTree h) m).1 = setMin S ∧ (evalTree (bstMinTree h) m).2 = m := by
  have hrc := bstRoot_counts hh hinv; unfold bstMinTree; simp only [evalTree]
  refine ⟨?_, ?_⟩
  · rw [← hrc.2]; by_cases hS : S.card = 0
    · simp only [hS, ↓reduceIte, evalTree]; rw [Finset.card_eq_zero.mp hS]
      symm; exact (setMin_eq_none_iff ∅).mpr rfl
    · have hk0 : 0 < (S.filter fun y => bstAncNode h 0 y = 1).card := by rw [hrc.1]; omega
      simp only [hS, ↓reduceIte]
      rw [bstKthAux_eval_eq_setKth S m hinv h 0 1 0 (by omega) (by simp) (by simp) hk0,
        hrc.1, setKth_zero_eq_setMin S]
  · split_ifs
    · rfl
    · exact bstKthAux_mem h h 1 0 m

/-- Exact `.median` correctness (answer and memory preservation) of `bstMedianTree h` under `BSTInv`. -/
theorem bstMedianTree_eval_eq_setMedian {h : ℕ} (hh : 1 ≤ h) {S : Finset (Fin (2 ^ h))}
    {m : Mem h} (hinv : BSTInv h m S) :
    (evalTree (bstMedianTree h) m).1 = setMedian S ∧ (evalTree (bstMedianTree h) m).2 = m := by
  have hrc := bstRoot_counts hh hinv; unfold bstMedianTree setMedian; simp only [evalTree]
  refine ⟨?_, ?_⟩
  · rw [← hrc.2]; by_cases hS : S.card = 0
    · simp only [hS, ↓reduceIte, evalTree]; rw [Finset.card_eq_zero.mp hS]; simp [setKth]
    · have hk0 : (S.card - 1) / 2 < (S.filter fun y => bstAncNode h 0 y = 1).card := by
        rw [hrc.1]; omega
      simp only [hS, ↓reduceIte]
      rw [bstKthAux_eval_eq_setKth S m hinv h 0 1 ((S.card - 1) / 2)
        (by omega) (by simp) (by simp) hk0, hrc.1]
  · split_ifs
    · rfl
    · exact bstKthAux_mem h h 1 (((m 4).val + (m 5).val - 1) / 2) m

/-- Case decomposition for `bstPathAddrs h x j` into an internal `(d, r)` slot (`d < h`, `r < 4`)
or the leaf address `4 * (2 ^ h + x.val)`. -/
theorem bstPathAddrs_cases (h : ℕ) (x : Fin (2 ^ h)) (j : Fin (4 * h + 1)) :
    (∃ d r : ℕ, d < h ∧ r < 4 ∧ j.val = 4 * d + r ∧
      bstPathAddrs h x j = 4 * bstAncNode h d x + r) ∨
    (j.val = 4 * h ∧ bstPathAddrs h x j = 4 * (2 ^ h + x.val)) := by
  have hslot := bstPathAddrs_slot h x
  have hj_lt1 : j.val < 4 * h + 1 := j.isLt
  by_cases hj : j.val < 4 * h
  · have hdm := Nat.div_add_mod j.val 4
    have hmod : j.val % 4 < 4 := Nat.mod_lt _ (by decide)
    left; refine ⟨j.val / 4, j.val % 4, by omega, hmod, hdm.symm, ?_⟩
    have hjeq : j = ⟨4 * (j.val / 4) + j.val % 4, by omega⟩ := Fin.ext hdm.symm
    conv_lhs => rw [hjeq]; exact hslot.1 (j.val / 4) (j.val % 4) (by omega) hmod
  · right; have hj_val : j.val = 4 * h := by omega
    refine ⟨hj_val, ?_⟩
    have hjeq : j = ⟨4 * h, Nat.lt_succ_self _⟩ := Fin.ext hj_val
    rw [hjeq, hslot.2]

/-- Injectivity of `bstPathAddrs h x` across internal nodes and leaf. -/
theorem bstPathAddrs_inj (h : ℕ) (x : Fin (2 ^ h)) : Function.Injective (bstPathAddrs h x) := by
  intro i₁ i₂ heq
  rcases bstPathAddrs_cases h x i₁ with ⟨d₁, r₁, hd1, hr1, hj1, he1⟩ | ⟨hj1, he1⟩ <;>
    rcases bstPathAddrs_cases h x i₂ with ⟨d₂, r₂, hd2, hr2, hj2, he2⟩ | ⟨hj2, he2⟩
  · rw [he1, he2] at heq
    have hrg1 := bstAncNode_range (le_of_lt hd1) x
    have hrg2 := bstAncNode_range (le_of_lt hd2) x
    have hd_eq : d₁ = d₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt; omega
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt; omega
    exact Fin.ext (by omega)
  · rw [he1, he2] at heq
    have hlt := (bstAncNode_internal_lt hd1 x).2; omega
  · rw [he1, he2] at heq
    have hlt := (bstAncNode_internal_lt hd2 x).2; omega
  · exact Fin.ext (by omega)

/-- Ordered-union maximum helper: if `A < B` pointwise and `B` is nonempty, `(A ∪ B).max' = B.max'`. -/
theorem finset_max_union_right_of_lt {n : ℕ} (A B : Finset (Fin n))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) (hB : B.Nonempty) (hAB_ne : (A ∪ B).Nonempty) :
    (A ∪ B).max' hAB_ne = B.max' hB := by
  apply le_antisymm
  · apply Finset.max'_le
    intro z hz
    rcases Finset.mem_union.mp hz with hzA | hzB
    · exact le_of_lt (hAB z hzA _ (Finset.max'_mem B hB))
    · exact Finset.le_max' B z hzB
  · exact Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.max'_mem B hB))

/-- Proof-irrelevant `Finset.max'` congruence along set equality `A = B`. -/
theorem finset_max_congr {α : Type*} [LinearOrder α] {A B : Finset α}
    (heq : A = B) (hA : A.Nonempty) (hB : B.Nonempty) : A.max' hA = B.max' hB := by
  subst heq; rfl

/-- Dependent `if` congruence for optional `Finset.max'` along `A = B`. -/
theorem finset_max_dite_congr {α : Type*} [LinearOrder α] {A B : Finset α} (heq : A = B) :
    (if hA : A.Nonempty then some (A.max' hA) else none) =
      (if hB : B.Nonempty then some (B.max' hB) else none) := by
  subst heq; rfl

/-- Exact `.pred x` correctness and read-only memory preservation of `bstPredOp h x`. -/
theorem bstPredOp_eval_eq_setPred {h : ℕ} (_hh : 1 ≤ h) {S : Finset (Fin (2 ^ h))}
    {m : Mem h} (hinv : BSTInv h m S) (x : Fin (2 ^ h)) :
    (evalTree (bstPredOp h x).toProbeTree m).1 = setPred S x ∧
    (evalTree (bstPredOp h x).toProbeTree m).2 = m := by
  have hev := NonAdaptOp.toProbeTree_eval_of_inj (bstPredOp h x) (bstPathAddrs_inj h x) m
  constructor
  · rw [hev.1]; unfold bstPredOp; dsimp only; have hslot := bstPathAddrs_slot h x
    have hleaf_eq : m (bstPathAddrs h x ⟨4 * h, Nat.lt_succ_self _⟩) = m (4 * (2 ^ h + x.val)) := by
      rw [hslot.2]
    simp only [hleaf_eq, hinv.1 x]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]; symm
      exact (setPred_eq_some_iff S x x).mpr ⟨hxS, le_rfl, fun _ _ hyx => hyx⟩
    · simp only [hxS, ↓reduceIte, show ((0 : ℕ) = 1) ↔ False by decide]
      have hscan : ∀ (d : ℕ), d ≤ h →
          let P := S.filter fun y : Fin (2 ^ h) => bstAncNode h d y ≠ bstAncNode h d x ∧ y < x
          bstPredScan h x (fun j => m (bstPathAddrs h x j)) d =
            if hne : P.Nonempty then some (P.max' hne) else none := by
        intro d; induction d with
        | zero =>
            intro _; have hempty : (S.filter fun y : Fin (2 ^ h) =>
                bstAncNode h 0 y ≠ bstAncNode h 0 x ∧ y < x) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun y _ hne =>
                absurd (bstAncNode_zero h y ▸ (bstAncNode_zero h x).symm) hne.1
            simp [bstPredScan, hempty]
        | succ d ih =>
            intro hdh; have hd : d < h := by omega
            have ihd := ih (le_of_lt hd); dsimp only at ihd ⊢; unfold bstPredScan; simp only [hd, ↓reduceDIte]
            let v := bstAncNode h d x; have hv_rng := bstAncNode_range (le_of_lt hd) x
            have hnode := hinv.2 d v hd hv_rng.1 hv_rng.2
            have hidx0 : m (bstPathAddrs h x ⟨4 * d, by omega⟩) = m (4 * v + 0) :=
              congrArg m (hslot.1 d 0 hd (by decide))
            have hidx2 : m (bstPathAddrs h x ⟨4 * d + 2, by omega⟩) = m (4 * v + 2) :=
              congrArg m (hslot.1 d 2 hd (by decide))
            let P_d := S.filter fun y : Fin (2 ^ h) => bstAncNode h d y ≠ v ∧ y < x
            let P_d1 := S.filter fun y : Fin (2 ^ h) =>
              bstAncNode h (d + 1) y ≠ bstAncNode h (d + 1) x ∧ y < x
            let SL := S.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v
            have hstep_x := bstAncNode_step hd x
            have hbit_lt : (x.val / 2 ^ (h - 1 - d)) % 2 < 2 := Nat.mod_lt _ (by decide)
            by_cases hgoR : (x.val / 2 ^ (h - 1 - d)) % 2 = 1
            · have hR_eq : bstAncNode h (d + 1) x = 2 * v + 1 := by dsimp [v]; omega
              have hP_union : P_d1 = P_d ∪ SL := by
                ext y; simp only [P_d1, P_d, SL, Finset.mem_filter, Finset.mem_union]
                constructor
                · rintro ⟨hyS, hne1, hyx⟩
                  by_cases hne0 : bstAncNode h d y = v
                  · right; have hy_step := bstAncNode_step hd y; rw [hne0] at hy_step
                    have hbm : (y.val / 2 ^ (h - 1 - d)) % 2 < 2 := Nat.mod_lt _ (by decide)
                    by_cases hm0 : (y.val / 2 ^ (h - 1 - d)) % 2 = 0
                    · rw [hm0] at hy_step; exact ⟨hyS, hy_step⟩
                    · have hm1 : (y.val / 2 ^ (h - 1 - d)) % 2 = 1 := by omega
                      rw [hm1] at hy_step; exact absurd (hy_step.trans hR_eq.symm) hne1
                  · exact Or.inl ⟨hyS, hne0, hyx⟩
                · rintro (⟨hyS, hne0, hyx⟩ | ⟨hyS, hyL⟩)
                  · exact ⟨hyS, fun hpar => hne0 (bstAncNode_eq_parent_of_eq_child hd hpar), hyx⟩
                  · exact ⟨hyS, by rw [hyL, hR_eq]; omega, bstAncNode_left_lt_right hd hyL hR_eq⟩
              have hPd_lt_SL : ∀ z ∈ P_d, ∀ y ∈ SL, z < y := fun z hz y hy => by
                rcases Finset.mem_filter.mp hz with ⟨_, hne0, hzx⟩
                have hyd : bstAncNode h d y = v := by
                  rw [← bstAncNode_div_two hd y, (Finset.mem_filter.mp hy).2]; omega
                have hdiv_le := Nat.div_le_div_right (a := z.val) (b := x.val) (c := 2 ^ (h - d))
                  (le_of_lt (Fin.lt_def.mp hzx))
                have hdiv_ne : z.val / 2 ^ (h - d) ≠ x.val / 2 ^ (h - d) := fun heq =>
                  hne0 (show bstAncNode h d z = v by dsimp only [v]; unfold bstAncNode; rw [heq])
                have hydiv : y.val / 2 ^ (h - d) = x.val / 2 ^ (h - d) :=
                  Nat.add_left_cancel (show 2 ^ d + y.val / 2 ^ (h - d) = 2 ^ d + x.val / 2 ^ (h - d) from hyd)
                exact Fin.lt_def.mpr (Nat.lt_of_div_lt_div
                  (show z.val / 2 ^ (h - d) < y.val / 2 ^ (h - d) by omega))
              rw [hidx0, hnode.1]
              by_cases hSL : 0 < SL.card
              · have hSL_ne : SL.Nonempty := Finset.card_pos.mp hSL
                have hP1_ne : P_d1.Nonempty := ⟨SL.max' hSL_ne, hP_union ▸
                  Finset.mem_union_right _ (Finset.max'_mem SL hSL_ne)⟩
                have hSL' : 0 < (S.filter fun y => bstAncNode h (d + 1) y = 2 * v).card := hSL
                rw [ite_eq_left_iff.mpr (fun hc => absurd ⟨hgoR, hSL'⟩ hc), hidx2]
                change some (m (4 * v + 2)) = _
                split_ifs with h1
                · refine congrArg some (Fin.ext ?_)
                  rw [hnode.2.2.1 hSL_ne]; exact congrArg Fin.val ((finset_max_congr hP_union h1
                    (hP_union ▸ h1)).trans (finset_max_union_right_of_lt P_d SL hPd_lt_SL hSL_ne
                    (hP_union ▸ h1))).symm
                · exact absurd hP1_ne h1
              · have hSL0 : SL = ∅ := Finset.card_eq_zero.mp (by omega)
                have hPeq : P_d1 = P_d := by rw [hP_union, hSL0, Finset.union_empty]
                have hSL' : ¬ 0 < (S.filter fun y => bstAncNode h (d + 1) y = 2 * v).card := hSL
                rw [ite_eq_right_iff.mpr (fun hc => absurd hc.2 hSL'), ihd]
                exact finset_max_dite_congr hPeq.symm
            · have hm0 : (x.val / 2 ^ (h - 1 - d)) % 2 = 0 := by omega
              have hL_eq : bstAncNode h (d + 1) x = 2 * v := by dsimp [v]; omega
              have hPeq : P_d1 = P_d := by
                ext y; simp only [P_d1, P_d, Finset.mem_filter]
                refine ⟨fun ⟨hyS, hne1, hyx⟩ => ⟨hyS, fun hpar => ?_, hyx⟩,
                  fun ⟨hyS, hne0, hyx⟩ => ⟨hyS, fun hch => hne0 (bstAncNode_eq_parent_of_eq_child hd hch), hyx⟩⟩
                have hy_step := bstAncNode_step hd y; rw [hpar] at hy_step
                have hbm : (y.val / 2 ^ (h - 1 - d)) % 2 < 2 := Nat.mod_lt _ (by decide)
                by_cases hm : (y.val / 2 ^ (h - 1 - d)) % 2 = 0
                · rw [hm] at hy_step; exact hne1 (hy_step.trans hL_eq.symm)
                · have hm1 : (y.val / 2 ^ (h - 1 - d)) % 2 = 1 := by omega
                  rw [hm1] at hy_step; exact lt_asymm hyx (bstAncNode_left_lt_right hd hL_eq hy_step)
              rw [ite_eq_right_iff.mpr (fun hc => absurd hc.1 hgoR), ihd]
              exact finset_max_dite_congr hPeq.symm
      have hscan_h := hscan h le_rfl; dsimp only at hscan_h; rw [hscan_h]
      have hfilt_eq : (S.filter fun y : Fin (2 ^ h) =>
          bstAncNode h h y ≠ bstAncNode h h x ∧ y < x) = S.filter (· ≤ x) := by
        ext y; simp only [Finset.mem_filter, bstAncNode_self]
        refine ⟨fun ⟨hyS, _, hyx⟩ => ⟨hyS, le_of_lt hyx⟩, fun ⟨hyS, hyx⟩ => ?_⟩
        have hne : y ≠ x := fun hxy => hxS (hxy ▸ hyS)
        exact ⟨hyS, fun heq => hne (Fin.ext (by omega)), lt_of_le_of_ne hyx hne⟩
      unfold setPred; rw [hfilt_eq]
  · funext a
    by_cases ha : a ∈ Finset.univ.image (bstPathAddrs h x)
    · rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩; exact hev.2.1 j
    · exact hev.2.2 a ha

/-- Updating two distinct slots `i₁, i₂` leaves every index `idx` with `idx.val ≠ i₁.val` and
`idx.val ≠ i₂.val` unchanged. -/
theorem finUpdate_two_of_val_ne {N : ℕ} {α : Type*} (f : Fin N → α) {i₁ i₂ idx : Fin N}
    {v₁ v₂ : α} (h1 : idx.val ≠ i₁.val) (h2 : idx.val ≠ i₂.val) :
    Function.update (Function.update f i₁ v₁) i₂ v₂ idx = f idx := by
  rw [Function.update_of_ne (fun h => h2 (congrArg Fin.val h)),
    Function.update_of_ne (fun h => h1 (congrArg Fin.val h))]

/-- Unmodified child filter under `insert x` / `erase x` whenever `x` misses `target`. -/
theorem bstChild_filter_eq_of_ne {h d target : ℕ} (isIns : Bool) (x : Fin (2 ^ h))
    (S : Finset (Fin (2 ^ h))) (hne : bstAncNode h (d + 1) x ≠ target) :
    ((if isIns then insert x S else S.erase x).filter fun y => bstAncNode h (d + 1) y = target) =
      S.filter fun y => bstAncNode h (d + 1) y = target := by
  ext y; simp only [Finset.mem_filter, and_congr_left_iff]; intro hy
  have hyx : y ≠ x := fun hxy => hne (hxy ▸ hy)
  cases isIns <;> simp [hyx]

/-- Maximum identity for internal node `v = bstAncNode h d x` from its child counts and maxima. -/
theorem bstNode_parent_max_eq {h d : ℕ} (hd : d < h) (x : Fin (2 ^ h))
    (S : Finset (Fin (2 ^ h))) (rmax lmax : ℕ)
    (hL_eq : ∀ hL : (S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x).Nonempty,
      lmax = ((S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x).max' hL).val)
    (hR_eq : ∀ hR : (S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x + 1).Nonempty,
      rmax = ((S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x + 1).max' hR).val)
    (hne : (S.filter fun y => bstAncNode h d y = bstAncNode h d x).Nonempty) :
    (if 0 < (S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x + 1).card then rmax
     else if 0 < (S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x).card then lmax
     else 0) = ((S.filter fun y => bstAncNode h d y = bstAncNode h d x).max' hne).val := by
  let SL := S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x
  let SR := S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x + 1
  have hsplit := bstSubtree_split (v := bstAncNode h d x) hd S
  have hLR : ∀ y ∈ SL, ∀ z ∈ SR, y < z := fun y hy z hz =>
    bstAncNode_left_lt_right hd (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
  by_cases hR : SR.Nonempty
  · rw [ite_eq_left_iff.mpr (fun hc => absurd (Finset.card_pos.mpr hR) hc), hR_eq hR]
    exact congrArg Fin.val ((finset_max_congr hsplit hne (hsplit ▸ hne)).trans
      (finset_max_union_right_of_lt SL SR hLR hR (hsplit ▸ hne))).symm
  · have hR0 : SR = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    have hSR0 : (S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x + 1) = ∅ := hR0
    have hP_eq : (S.filter fun y => bstAncNode h d y = bstAncNode h d x) = SL := by
      rw [hsplit]; dsimp only [SL]; rw [hSR0, Finset.union_empty]
    have hL : SL.Nonempty := hP_eq ▸ hne
    have hnegR : ¬ 0 < (S.filter fun y => bstAncNode h (d + 1) y = 2 * bstAncNode h d x + 1).card := by
      rw [hSR0]; simp
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnegR),
      ite_eq_left_iff.mpr (fun hc => absurd (Finset.card_pos.mpr hL) hc), hL_eq hL]
    exact congrArg Fin.val (finset_max_congr hP_eq hne hL).symm

/-- `BSTInv h` is preserved under both `.insert x` and `.delete x` via `bstUpdateRun`. -/
theorem bstUpdateRun_preserves_bstInv {h : ℕ} (hh : 1 ≤ h) (isIns : Bool)
    (x : Fin (2 ^ h)) {S : Finset (Fin (2 ^ h))} {m : Mem h} (hinv : BSTInv h m S) :
    let m' := (evalTree (bstUpdateOp h hh isIns x).toProbeTree m).2
    let S' := if isIns then insert x S else S.erase x
    BSTInv h m' S' := by
  intro m' S'
  have hev := NonAdaptOp.toProbeTree_eval_of_inj (bstUpdateOp h hh isIns x) (bstPathAddrs_inj h x) m
  let vals : Fin (4 * h + 1) → Fin (2 ^ h) := fun j => m (bstPathAddrs h x j)
  have hslot := bstPathAddrs_slot h x
  have f2 : ∀ {i₁ i₂ idx : Fin (4 * h + 1)} {v₁ v₂ : Fin (2 ^ h)} {g : Fin (4 * h + 1) → Fin (2 ^ h)},
      idx.val ≠ i₁.val → idx.val ≠ i₂.val →
      (Function.update (Function.update g i₁ v₁) i₂ v₂ idx).val = (g idx).val :=
    fun h1 h2 => congrArg Fin.val (finUpdate_two_of_val_ne _ h1 h2)
  have hrun_spec : ∀ k : ℕ, k ≤ h →
      let d := h - k
      let subS := S'.filter fun y : Fin (2 ^ h) => bstAncNode h d y = bstAncNode h d x
      let res := bstUpdateRun h hh isIns x vals k
      res.1 = subS.card ∧
      (∀ hne : subS.Nonempty, res.2.1 = (subS.max' hne).val) ∧
      (res.2.2 ⟨4 * h, Nat.lt_succ_self _⟩).val = (if x ∈ S' then 1 else 0) ∧
      (∀ (d' r : ℕ) (hd' : d' < h) (hr : r < 4) (_hlt : d' < h - k),
        res.2.2 ⟨4 * d' + r, by omega⟩ = vals ⟨4 * d' + r, by omega⟩) ∧
      (∀ (d' : ℕ) (_hle : h - k ≤ d') (hd' : d' < h),
        let v := bstAncNode h d' x
        let SL' := S'.filter fun y : Fin (2 ^ h) => bstAncNode h (d' + 1) y = 2 * v
        let SR' := S'.filter fun y : Fin (2 ^ h) => bstAncNode h (d' + 1) y = 2 * v + 1
        (res.2.2 ⟨4 * d', by omega⟩).val = SL'.card ∧
        (res.2.2 ⟨4 * d' + 1, by omega⟩).val = SR'.card ∧
        (∀ hL : SL'.Nonempty, (res.2.2 ⟨4 * d' + 2, by omega⟩).val = (SL'.max' hL).val) ∧
        (∀ hR : SR'.Nonempty, (res.2.2 ⟨4 * d' + 3, by omega⟩).val = (SR'.max' hR).val)) := by
    intro k; induction k with
    | zero =>
        intro _; unfold bstUpdateRun; simp only [Nat.sub_zero, Function.update_self]
        have hxmem : x ∈ S' ↔ isIns = true := by dsimp [S']; cases isIns <;> simp
        have hsub : (S'.filter fun y : Fin (2 ^ h) => bstAncNode h h y = bstAncNode h h x) =
            if isIns then {x} else ∅ := by
          ext y; simp only [Finset.mem_filter, bstAncNode_self]
          cases hI : isIns
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
            intro hyS' heq; have hyx : y = x := Fin.ext (by omega)
            rw [hyx] at hyS'; exact (by simp [S', hI] : x ∉ S') hyS'
          · simp only [↓reduceIte, Finset.mem_singleton]
            refine ⟨fun ⟨_, heq⟩ => Fin.ext (by omega), fun hy => by subst hy; exact ⟨hxmem.mpr hI, rfl⟩⟩
        refine ⟨by rw [hsub]; cases isIns <;> simp, fun hne => ?_,
          by cases isIns <;> simp [hxmem],
          fun d' r hd' hr _ => Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _,
          fun _ hle hd' => by omega⟩
        cases hI : isIns
        · simp only [hI, Bool.false_eq_true, ↓reduceIte] at hsub
          rw [hsub] at hne; exact absurd hne Finset.not_nonempty_empty
        · have hsub_t : (S'.filter fun y : Fin (2 ^ h) =>
              bstAncNode h h y = bstAncNode h h x) = {x} := by
            rw [hsub, ite_eq_left_iff.mpr (by simp [hI])]
          have hmax := (finset_max_congr hsub_t hne (Finset.singleton_nonempty x)).trans
            (Finset.max'_singleton x)
          rw [hmax]; simp
    | succ k ih =>
        intro hk1; have hk : k < h := by omega
        have ihk := ih (le_of_lt hk); dsimp only at ihk ⊢; unfold bstUpdateRun; simp only [hk, ↓reduceDIte]
        let d := h - 1 - k
        have hd_def : d = h - 1 - k := rfl
        have hd_eq : h - (k + 1) = d := by omega
        have hd1_eq : h - k = d + 1 := by omega
        rw [hd1_eq] at ihk; have hd_lt : d < h := by omega
        have hv_rng := bstAncNode_range (le_of_lt hd_lt) x
        have hnode_old := hinv.2 d (bstAncNode h d x) hd_lt hv_rng.1 hv_rng.2
        let v := bstAncNode h d x
        let SL' := S'.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v
        let SR' := S'.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v + 1
        have hcard_split' : (S'.filter fun y => bstAncNode h d y = v).card = SL'.card + SR'.card := by
          rw [bstSubtree_split hd_lt S']; exact Finset.card_union_of_disjoint (bstSubtree_disjoint h d v S')
        have hp_lt : 2 ^ (h - (d + 1)) < 2 ^ h := by
          have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : h - (d + 1) ≤ h - 1)
          have hhh := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : h - 1 < h); omega
        have hSL_lt : SL'.card < 2 ^ h := lt_of_le_of_lt (bstSubtree_card_le (by omega) S') hp_lt
        have hSR_lt : SR'.card < 2 ^ h := lt_of_le_of_lt (bstSubtree_card_le (by omega) S') hp_lt
        have hstep_x := bstAncNode_step hd_lt x
        have hk_sub : h - 1 - d = k := by omega
        rw [hk_sub] at hstep_x
        have hbit_lt : (x.val / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases hgoR : (x.val / 2 ^ k) % 2 = 1
        · have hxR : bstAncNode h (d + 1) x = 2 * v + 1 := by dsimp [v]; omega
          have hSL_same : SL' = S.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v :=
            bstChild_filter_eq_of_ne isIns x S (by rw [hxR]; omega)
          have hsub_sr : (S'.filter fun y : Fin (2 ^ h) =>
              bstAncNode h (d + 1) y = bstAncNode h (d + 1) x) = SR' := by
            ext y; simp [SR', hxR]
          have hc_eq : (bstUpdateRun h hh isIns x vals k).1 = SR'.card := by
            rw [ihk.1, hsub_sr]
          have hmx_eq : ∀ hR : SR'.Nonempty,
              (bstUpdateRun h hh isIns x vals k).2.1 = (SR'.max' hR).val := fun hR => by
            have hne := hsub_sr.symm ▸ hR
            exact (ihk.2.1 hne).trans (congrArg Fin.val (finset_max_congr hsub_sr hne hR))
          have hvec0 : ((bstUpdateRun h hh isIns x vals k).2.2 ⟨4 * d, by omega⟩).val = SL'.card := by
            have h0eq : (⟨4 * d, by omega⟩ : Fin (4 * h + 1)) = ⟨4 * d + 0, by omega⟩ := rfl
            rw [h0eq, ihk.2.2.2.1 d 0 hd_lt (by decide) (by omega)]
            dsimp only [vals]; rw [hslot.1 d 0 hd_lt (by decide), add_zero, hSL_same]; exact hnode_old.1
          have hvec2 : ∀ hL : SL'.Nonempty,
              ((bstUpdateRun h hh isIns x vals k).2.2 ⟨4 * d + 2, by omega⟩).val = (SL'.max' hL).val := by
            intro hL; rw [ihk.2.2.2.1 d 2 hd_lt (by decide) (by omega)]
            dsimp only [vals]; rw [hslot.1 d 2 hd_lt (by decide)]
            have hL0 : (S.filter fun y => bstAncNode h (d + 1) y = 2 * v).Nonempty := hSL_same ▸ hL
            exact (hnode_old.2.2.1 hL0).trans (congrArg Fin.val (finset_max_congr hSL_same hL hL0).symm)
          simp only [hgoR, ↓reduceIte, hd_eq]
          refine ⟨by rw [hcard_split', hvec0, hc_eq],
            fun hne => by rw [hvec0, hc_eq]; exact bstNode_parent_max_eq hd_lt x S' _ _ hvec2 hmx_eq hne,
            (f2 (by dsimp only; omega) (by dsimp only; omega)).trans ihk.2.2.1,
            fun d' r hd' hr hlt' => (finUpdate_two_of_val_ne _ (by dsimp only; omega)
              (by dsimp only; omega)).trans (ihk.2.2.2.1 d' r hd' hr (by omega)),
            fun d' hle' hd' => ?_⟩
          rcases Nat.eq_or_lt_of_le hle' with rfl | hgt'
          · refine ⟨(f2 (by dsimp only; omega) (by dsimp only; omega)).trans hvec0, ?_,
              fun hL => (f2 (by dsimp only; omega) (by dsimp only; omega)).trans (hvec2 hL), ?_⟩
            · rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega), Function.update_self]
              dsimp only; rw [hc_eq, Nat.mod_eq_of_lt hSR_lt]
            · intro hR; rw [Function.update_self]
              dsimp only; rw [hmx_eq hR, Nat.mod_eq_of_lt (SR'.max' hR).isLt]
          · have ih_d := ihk.2.2.2.2 d' (by omega) hd'
            exact ⟨(f2 (by dsimp only; omega) (by dsimp only; omega)).trans ih_d.1,
              (f2 (by dsimp only; omega) (by dsimp only; omega)).trans ih_d.2.1,
              fun hL => (f2 (by dsimp only; omega) (by dsimp only; omega)).trans (ih_d.2.2.1 hL),
              fun hR => (f2 (by dsimp only; omega) (by dsimp only; omega)).trans (ih_d.2.2.2 hR)⟩
        · have hm0 : (x.val / 2 ^ k) % 2 = 0 := by omega
          have hxL : bstAncNode h (d + 1) x = 2 * v := by dsimp [v]; omega
          have hSR_same : SR' = S.filter fun y : Fin (2 ^ h) => bstAncNode h (d + 1) y = 2 * v + 1 :=
            bstChild_filter_eq_of_ne isIns x S (by rw [hxL]; omega)
          have hsub_sl : (S'.filter fun y : Fin (2 ^ h) =>
              bstAncNode h (d + 1) y = bstAncNode h (d + 1) x) = SL' := by
            ext y; simp [SL', hxL]
          have hc_eq : (bstUpdateRun h hh isIns x vals k).1 = SL'.card := by
            rw [ihk.1, hsub_sl]
          have hmx_eq : ∀ hL : SL'.Nonempty,
              (bstUpdateRun h hh isIns x vals k).2.1 = (SL'.max' hL).val := fun hL => by
            have hne := hsub_sl.symm ▸ hL
            exact (ihk.2.1 hne).trans (congrArg Fin.val (finset_max_congr hsub_sl hne hL))
          have hvec1 : ((bstUpdateRun h hh isIns x vals k).2.2 ⟨4 * d + 1, by omega⟩).val = SR'.card := by
            rw [ihk.2.2.2.1 d 1 hd_lt (by decide) (by omega)]
            dsimp only [vals]; rw [hslot.1 d 1 hd_lt (by decide), hSR_same]; exact hnode_old.2.1
          have hvec3 : ∀ hR : SR'.Nonempty,
              ((bstUpdateRun h hh isIns x vals k).2.2 ⟨4 * d + 3, by omega⟩).val = (SR'.max' hR).val := by
            intro hR; rw [ihk.2.2.2.1 d 3 hd_lt (by decide) (by omega)]
            dsimp only [vals]; rw [hslot.1 d 3 hd_lt (by decide)]
            have hR0 : (S.filter fun y => bstAncNode h (d + 1) y = 2 * v + 1).Nonempty := hSR_same ▸ hR
            exact (hnode_old.2.2.2 hR0).trans (congrArg Fin.val (finset_max_congr hSR_same hR hR0).symm)
          simp only [hgoR, ↓reduceIte, hd_eq]
          refine ⟨by rw [hcard_split', hc_eq, hvec1],
            fun hne => by rw [hvec1, hc_eq]; exact bstNode_parent_max_eq hd_lt x S' _ _ hmx_eq hvec3 hne,
            (f2 (by dsimp only; omega) (by dsimp only; omega)).trans ihk.2.2.1,
            fun d' r hd' hr hlt' => (finUpdate_two_of_val_ne _ (by dsimp only; omega)
              (by dsimp only; omega)).trans (ihk.2.2.2.1 d' r hd' hr (by omega)),
            fun d' hle' hd' => ?_⟩
          rcases Nat.eq_or_lt_of_le hle' with rfl | hgt'
          · refine ⟨?_, (f2 (by dsimp only; omega) (by dsimp only; omega)).trans hvec1, ?_,
              fun hR => (f2 (by dsimp only; omega) (by dsimp only; omega)).trans (hvec3 hR)⟩
            · rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega), Function.update_self]
              dsimp only; rw [hc_eq, Nat.mod_eq_of_lt hSL_lt]
            · intro hL; rw [Function.update_self]
              dsimp only; rw [hmx_eq hL, Nat.mod_eq_of_lt (SL'.max' hL).isLt]
          · have ih_d := ihk.2.2.2.2 d' (by omega) hd'
            exact ⟨(f2 (by dsimp only; omega) (by dsimp only; omega)).trans ih_d.1,
              (f2 (by dsimp only; omega) (by dsimp only; omega)).trans ih_d.2.1,
              fun hL => (f2 (by dsimp only; omega) (by dsimp only; omega)).trans (ih_d.2.2.1 hL),
              fun hR => (f2 (by dsimp only; omega) (by dsimp only; omega)).trans (ih_d.2.2.2 hR)⟩
  have hspec := hrun_spec h le_rfl; rw [Nat.sub_self] at hspec
  have hev_cell : ∀ j : Fin (4 * h + 1),
      m' (bstPathAddrs h x j) = (bstUpdateRun h hh isIns x vals h).2.2 j := hev.2.1
  have hm'_slot : ∀ d r (hd : d < h) (hr : r < 4),
      m' (4 * bstAncNode h d x + r) = (bstUpdateRun h hh isIns x vals h).2.2 ⟨4 * d + r, by omega⟩ :=
    fun d r hd hr => by rw [← hslot.1 d r hd hr]; exact hev_cell ⟨4 * d + r, by omega⟩
  have hm'_out : ∀ a ∉ Finset.univ.image (bstPathAddrs h x), m' a = m a := hev.2.2
  constructor
  · intro y
    by_cases hyx : y = x
    · subst hyx; rw [← hslot.2, hev_cell ⟨4 * h, Nat.lt_succ_self _⟩]; exact hspec.2.2.1
    · have hnot : 4 * (2 ^ h + y.val) ∉ Finset.univ.image (bstPathAddrs h x) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        rcases bstPathAddrs_cases h x j with ⟨d', r', hd', hr', _, hjeq⟩ | ⟨_, hjeq⟩
        · rw [hjeq] at hj; have := (bstAncNode_internal_lt hd' x).2; omega
        · rw [hjeq] at hj; exact hyx (Fin.ext (by omega))
      rw [hm'_out _ hnot, hinv.1 y]; dsimp [S']; cases isIns <;> simp [hyx]
  · intro d v hd hv1 hv2
    by_cases hv_on : v = bstAncNode h d x
    · subst hv_on; have hnd := hspec.2.2.2.2 d (Nat.zero_le d) hd
      exact ⟨by rw [hm'_slot d 0 hd (by decide)]; exact hnd.1,
             by rw [hm'_slot d 1 hd (by decide)]; exact hnd.2.1,
             fun hL => by rw [hm'_slot d 2 hd (by decide)]; exact hnd.2.2.1 hL,
             fun hR => by rw [hm'_slot d 3 hd (by decide)]; exact hnd.2.2.2 hR⟩
    · have hx_notL : bstAncNode h (d + 1) x ≠ 2 * v := fun hc =>
        hv_on (by have := bstAncNode_div_two hd x; rw [hc] at this; omega)
      have hx_notR : bstAncNode h (d + 1) x ≠ 2 * v + 1 := fun hc =>
        hv_on (by have := bstAncNode_div_two hd x; rw [hc] at this; omega)
      have hSL_eq := bstChild_filter_eq_of_ne isIns x S hx_notL
      have hSR_eq := bstChild_filter_eq_of_ne isIns x S hx_notR
      have hnot_cell : ∀ r < 4, 4 * v + r ∉ Finset.univ.image (bstPathAddrs h x) := by
        intro r hr hmem; rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        rcases bstPathAddrs_cases h x j with ⟨d', r', hd', hr', _, hjeq⟩ | ⟨_, hjeq⟩
        · rw [hjeq] at hj; have hv_anc : v = bstAncNode h d' x := by omega
          have hrg' := bstAncNode_range (le_of_lt hd') x
          have hd_eq : d = d' := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt; omega
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt; omega
          exact hv_on (by rwa [hd_eq])
        · rw [hjeq] at hj; have h2h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd; omega
      have hnode := hinv.2 d v hd hv1 hv2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hm'_out _ (hnot_cell 0 (by decide)), hSL_eq]; exact hnode.1
      · rw [hm'_out _ (hnot_cell 1 (by decide)), hSR_eq]; exact hnode.2.1
      · intro hL; rw [hm'_out _ (hnot_cell 2 (by decide))]
        have hL0 : (S.filter fun y => bstAncNode h (d + 1) y = 2 * v).Nonempty := hSL_eq ▸ hL
        exact (hnode.2.2.1 hL0).trans (congrArg Fin.val (finset_max_congr hSL_eq hL hL0).symm)
      · intro hR; rw [hm'_out _ (hnot_cell 3 (by decide))]
        have hR0 : (S.filter fun y => bstAncNode h (d + 1) y = 2 * v + 1).Nonempty := hSR_eq ▸ hR
        exact (hnode.2.2.2 hR0).trans (congrArg Fin.val (finset_max_congr hSR_eq hR hR0).symm)

/-- Exact `CorrectSetDS (bstDS h hh)` correctness theorem over all finite operation sequences. -/
theorem bstDS_correct (h : ℕ) (hh : 1 ≤ h) : CorrectSetDS (bstDS h hh) := by
  have hgen : ∀ (ops : List (SetOp (2 ^ h))) (S : Finset (Fin (2 ^ h))) (m : Mem h),
      BSTInv h m S →
      (runOps (bstDS h hh) ops m).1 = (runSetOps S ops).2 ∧
      BSTInv h (runOps (bstDS h hh) ops m).2 (runSetOps S ops).1 := by
    intro ops; induction ops with
    | nil => intro S m hinv; exact ⟨rfl, hinv⟩
    | cons op rest ih =>
        intro S m hinv; cases op with
        | insert x =>
            have ha := (NonAdaptOp.toProbeTree_eval_of_inj (bstUpdateOp h hh true x)
              (bstPathAddrs_inj h x) m).1
            have ihr := ih (insert x S) (evalTree ((bstDS h hh).prog (.insert x)) m).2
              (bstUpdateRun_preserves_bstInv hh true x hinv)
            refine ⟨?_, ihr.2⟩
            rw [show (runOps (bstDS h hh) (.insert x :: rest) m).1 =
              (evalTree (bstUpdateOp h hh true x).toProbeTree m).1 ::
              (runOps (bstDS h hh) rest (evalTree ((bstDS h hh).prog (.insert x)) m).2).1 from rfl,
              ha, ihr.1]; rfl
        | delete x =>
            have ha := (NonAdaptOp.toProbeTree_eval_of_inj (bstUpdateOp h hh false x)
              (bstPathAddrs_inj h x) m).1
            have ihr := ih (S.erase x) (evalTree ((bstDS h hh).prog (.delete x)) m).2
              (bstUpdateRun_preserves_bstInv hh false x hinv)
            refine ⟨?_, ihr.2⟩
            rw [show (runOps (bstDS h hh) (.delete x :: rest) m).1 =
              (evalTree (bstUpdateOp h hh false x).toProbeTree m).1 ::
              (runOps (bstDS h hh) rest (evalTree ((bstDS h hh).prog (.delete x)) m).2).1 from rfl,
              ha, ihr.1]; rfl
        | min =>
            have hm := bstMinTree_eval_eq_setMin hh hinv; have ihr := ih S m hinv
            have hp : (bstDS h hh).prog .min = bstMinTree h := rfl
            refine ⟨by dsimp only [runOps, runSetOps, evalSetOp]; rw [hp, hm.1, hm.2, ihr.1],
              by dsimp only [runOps, runSetOps, evalSetOp]; rw [hp, hm.2]; exact ihr.2⟩
        | median =>
            have hm := bstMedianTree_eval_eq_setMedian hh hinv; have ihr := ih S m hinv
            have hp : (bstDS h hh).prog .median = bstMedianTree h := rfl
            refine ⟨by dsimp only [runOps, runSetOps, evalSetOp]; rw [hp, hm.1, hm.2, ihr.1],
              by dsimp only [runOps, runSetOps, evalSetOp]; rw [hp, hm.2]; exact ihr.2⟩
        | pred x =>
            have hm := bstPredOp_eval_eq_setPred hh hinv x; have ihr := ih S m hinv
            have hp : (bstDS h hh).prog (.pred x) = (bstPredOp h x).toProbeTree := rfl
            refine ⟨by dsimp only [runOps, runSetOps, evalSetOp]; rw [hp, hm.1, hm.2, ihr.1],
              by dsimp only [runOps, runSetOps, evalSetOp]; rw [hp, hm.2]; exact ihr.2⟩
  intro ops; exact (hgen ops ∅ (bstDS h hh).initMem (bstInv_init h hh)).1

/-- **NR18 Theorem 19 (Balanced BST Upper Bound, `Appendix A`):**
For every height `h ≥ 1` (`n = 2 ^ h`, word size `w = h`), `bstDS h hh` is a correct dynamic set
data structure supporting non-adaptive `insert`, `delete`, and `pred` in `4 * h + 1` fixed cells
(`O(log n)`), and adaptive `min` and `median` in at most `h + 2 ≤ 2 * h + 2` cell probes. -/
theorem nr18_theorem19_bst_ub (h : ℕ) (hh : 1 ≤ h) :
    CorrectSetDS (bstDS h hh) ∧
    NonAdaptInserts (bstDS h hh) (4 * h + 1) ∧
    NonAdaptDeletes (bstDS h hh) (4 * h + 1) ∧
    NonAdaptPreds (bstDS h hh) (4 * h + 1) ∧
    MedianTimeLe (bstDS h hh) (2 * h + 2) ∧
    (∀ m : Mem h, treeProbes ((bstDS h hh).prog .min) m ≤ 2 * h + 2) :=
  ⟨bstDS_correct h hh,
   ⟨fun x => Finset.univ.image (bstPathAddrs h x),
     fun x => ⟨le_trans Finset.card_image_le (by simp), (bstUpdateOp h hh true x).toProbeTree_accessesOnly⟩⟩,
   ⟨fun x => Finset.univ.image (bstPathAddrs h x),
     fun x => ⟨le_trans Finset.card_image_le (by simp), (bstUpdateOp h hh false x).toProbeTree_accessesOnly⟩⟩,
   ⟨fun x => Finset.univ.image (bstPathAddrs h x),
     fun x => ⟨le_trans Finset.card_image_le (by simp), (bstPredOp h x).toProbeTree_accessesOnly⟩⟩,
   fun m => le_trans (bstDS_min_median_probes h hh m).2 (by omega),
   fun m => le_trans (bstDS_min_median_probes h hh m).1 (by omega)⟩

end Theorem19BSTUpperBound

end PNP.NR18DynamicMedianPredLBTheorem
