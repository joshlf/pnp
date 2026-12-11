/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DPR24NearestNeighborCore

/-!
# `k`-Nearest Neighbors and Order-Statistic Representations (`kNN` / `kSTAT`) (DPR24)

This module formalizes Section 4 and Appendices A.4–A.7 of DiCicco, Podolskii, and Reichman,
*"Nearest Neighbor Complexity and Boolean Circuits"* (ECCC `TR24-025`, 2024; `arXiv:2402.06740`,
`doi:10.48550/arXiv.2402.06740`):

1. **`k`-NN Models, `Theorem 3`, and `Corollary 5`:**
   - Defines `KNNRep`, `KNNRatRep`, and `KHNNRep` with DPR24 Definition 3 semantics (unique `k`-NN
     neighborhood `A` with `|A ∩ P| ≥ |A ∩ N|`).
   - Proves `thm3_kNN_to_mpptf` and `thm3_kHNN_to_mpptf` (`C(m, k)`-term `MPPTF`), plus
     `cor5_kNN_to_nn` (`NNRep (n + 1)` with `C(m, k)` anchors) and `cor5_kHNN_to_hnn`
     (`HNNRep` with `C(m, k)` anchors and explicit `O(k n^2)` dimension).
2. **`Lemma 6`, `Theorem 4`, and `Theorem 5` (`kSTAT` & `kSTAT_single`):**
   - Defines ordered-list order statistics via self-contained insertion sort `sortIntList` and
     proves `lemma6_order_stat` for **both** odd `k = 2t - 1` (`A_(t) < B_(t)`) and even
     `k = 2t` (`A_(t) < B_(t+1)`, fixing DPR24's odd-only `Lemma 6` formula).
   - Proves `thm5_kstat_iff_kstat_single` and `thm4_kNN_closure_iff_kstat` /
     `thm4_kHNN_closure_poly_iff_kstat` (including tie-free `(n + 1)`-dim `KNNRatRep` realization
     with `HasCommonDenomBound` and subfunction `KHNNRep.ComputesOnSub` characterization).
-/

set_option autoImplicit false

namespace PNP.DPR24KNearestNeighborsAndOrderStats

open scoped BigOperators
open PNP.DPR24NearestNeighborCore
/-! ## Section 1: `k`-Nearest Neighbors (`KNNRep`, `KNNRatRep`, `KHNNRep`), `Theorem 3`, `Corollary 5` -/

/-- Real-valued `k`-Nearest Neighbor (`kNN`) representation (`DPR24 Def 3`). -/
structure KNNRep (n : ℕ) where
  -- Positive anchor points in `ℝ^n`.
  pos : List (Fin n → ℝ)
  -- Negative anchor points in `ℝ^n`.
  neg : List (Fin n → ℝ)
  -- Positive and negative anchor lists are disjoint.
  disjoint : ∀ p ∈ pos, p ∉ neg

/-- Total number of anchors `|P| + |N|` in a `KNNRep`. -/
def KNNRep.size {n : ℕ} (r : KNNRep n) : ℕ := r.pos.length + r.neg.length

/-- Anchor index type `Fin r.pos.length ⊕ Fin r.neg.length` for a `KNNRep`. -/
abbrev KNNRep.Idx {n : ℕ} (r : KNNRep n) : Type := Fin r.pos.length ⊕ Fin r.neg.length

/-- Anchor vector lookup for `s : r.Idx`. -/
def KNNRep.anchor {n : ℕ} (r : KNNRep n) : r.Idx → Fin n → ℝ
  | Sum.inl i => r.pos[i]
  | Sum.inr j => r.neg[j]

/-- Polarity bit of an index `s : Fin m₁ ⊕ Fin m₂` (`true` for positive, `false` for negative). -/
def idxIsPos {m₁ m₂ : ℕ} : Fin m₁ ⊕ Fin m₂ → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- Number of positive anchors in an index subset `A`. -/
def posCount {m₁ m₂ : ℕ} (A : Finset (Fin m₁ ⊕ Fin m₂)) : ℕ :=
  (A.filter (fun s => idxIsPos s = true)).card

/-- Number of negative anchors in an index subset `A`. -/
def negCount {m₁ m₂ : ℕ} (A : Finset (Fin m₁ ⊕ Fin m₂)) : ℕ :=
  (A.filter (fun s => idxIsPos s = false)).card

/-- Exact `k`-nearest-neighbor computation predicate (`DPR24 Def 3`): every input `x` has a
unique `k`-closest anchor subset `A` (`Δ(x, a) < Δ(x, b)` across the boundary) and `f x` holds
iff `|A ∩ P| ≥ |A ∩ N|`. -/
def KNNRep.Computes {n : ℕ} (r : KNNRep n) (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    ∃ A : Finset r.Idx,
      A.card = k ∧
      (∀ a ∈ A, ∀ b ∉ A, sqDist x (r.anchor a) < sqDist x (r.anchor b)) ∧
      f x = decide (negCount A ≤ posCount A)

/-- Rational-valued `k`-Nearest Neighbor (`kNN`) representation over `ℚ^n`. -/
structure KNNRatRep (n : ℕ) where
  -- Positive rational anchors in `ℚ^n`.
  pos : List (Fin n → ℚ)
  -- Negative rational anchors in `ℚ^n`.
  neg : List (Fin n → ℚ)
  -- Positive and negative anchor lists are disjoint.
  disjoint : ∀ p ∈ pos, p ∉ neg

/-- Total number of anchors `|P| + |N|` in a `KNNRatRep`. -/
def KNNRatRep.size {n : ℕ} (r : KNNRatRep n) : ℕ := r.pos.length + r.neg.length

/-- Anchor index type `Fin r.pos.length ⊕ Fin r.neg.length` for a `KNNRatRep`. -/
abbrev KNNRatRep.Idx {n : ℕ} (r : KNNRatRep n) : Type := Fin r.pos.length ⊕ Fin r.neg.length

/-- Anchor vector lookup for `s : r.Idx`. -/
def KNNRatRep.anchor {n : ℕ} (r : KNNRatRep n) : r.Idx → Fin n → ℚ
  | Sum.inl i => r.pos[i]
  | Sum.inr j => r.neg[j]

/-- Exact `k`-nearest-neighbor computation predicate over `ℚ^n`. -/
def KNNRatRep.Computes {n : ℕ} (r : KNNRatRep n) (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    ∃ A : Finset r.Idx,
      A.card = k ∧
      (∀ a ∈ A, ∀ b ∉ A, sqDistBoolRat x (r.anchor a) < sqDistBoolRat x (r.anchor b)) ∧
      f x = decide (negCount A ≤ posCount A)

/-- Fixed-precision common denominator `D` and numerator magnitude `M` bound for `KNNRatRep`. -/
def KNNRatRep.HasCommonDenomBound {n : ℕ} (r : KNNRatRep n) (D M : ℕ) : Prop :=
  0 < D ∧ ∀ p ∈ r.pos ++ r.neg, ∀ i : Fin n, ∃ num : ℤ, num.natAbs ≤ M ∧ p i = (num : ℚ) / (D : ℚ)

/-- Lift a rational `KNNRatRep` to a real `KNNRep`. -/
noncomputable def KNNRatRep.toKNNRep {n : ℕ} (r : KNNRatRep n) : KNNRep n where
  pos := r.pos.map (fun p i => (p i : ℝ))
  neg := r.neg.map (fun q i => (q i : ℝ))
  disjoint := by
    intro p hp hq
    simp only [List.mem_map] at hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, hqp⟩
    have hEq : p₀ = q₀ := funext (fun i => Rat.cast_injective (congrFun hqp i).symm)
    subst hEq
    exact r.disjoint p₀ hp₀ hq₀

/-- Lifting `KNNRatRep` to `KNNRep` preserves anchor count. -/
lemma KNNRatRep.toKNNRep_size {n : ℕ} (r : KNNRatRep n) : r.toKNNRep.size = r.size := by
  simp [KNNRep.size, KNNRatRep.size, KNNRatRep.toKNNRep]

private lemma map_posCount_negCount {m₁ m₂ m₁' m₂' : ℕ} (h1 : m₁ = m₁') (h2 : m₂ = m₂')
    (A : Finset (Fin m₁ ⊕ Fin m₂)) :
    let e : (Fin m₁ ⊕ Fin m₂) ≃ (Fin m₁' ⊕ Fin m₂') :=
      Equiv.sumCongr (Fin.castOrderIso h1).toEquiv (Fin.castOrderIso h2).toEquiv
    posCount (A.map e.toEmbedding) = posCount A ∧
    negCount (A.map e.toEmbedding) = negCount A := by
  intro e
  have hpart : ∀ b : Bool,
      ((A.map e.toEmbedding).filter (fun s => idxIsPos s = b)).card =
        (A.filter (fun s => idxIsPos s = b)).card := fun b => by
    have himg : (A.filter (fun s => idxIsPos s = b)).map e.toEmbedding =
        (A.map e.toEmbedding).filter (fun s => idxIsPos s = b) := by
      ext s; simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]; constructor
      · rintro ⟨a₀, ⟨ha₀, hb⟩, rfl⟩; refine ⟨⟨a₀, ha₀, rfl⟩, ?_⟩; cases a₀ <;> exact hb
      · rintro ⟨⟨a₀, ha₀, rfl⟩, hb⟩; refine ⟨a₀, ⟨ha₀, ?_⟩, rfl⟩; cases a₀ <;> exact hb
    rw [← himg, Finset.card_map]
  exact ⟨hpart true, hpart false⟩

private lemma map_getElem_fin {α β : Type} (f : α → β) (l : List α)
    (j : Fin (l.map f).length) (i : Fin l.length) (h : j.val = i.val) :
    (l.map f)[j] = f (l[i]) := by
  change (l.map f)[j.val] = f (l[i.val])
  simp [h]

/-- Lifting `KNNRatRep` to `KNNRep` preserves `Computes k f`. -/
lemma KNNRatRep.toKNNRep_computes {n : ℕ} {r : KNNRatRep n} {k : ℕ} {f : (Fin n → Bool) → Bool}
    (hr : r.Computes k f) : r.toKNNRep.Computes k f := by
  intro x
  obtain ⟨A, hcard, hgap, hval⟩ := hr x
  have h1 : r.pos.length = r.toKNNRep.pos.length := by simp [KNNRatRep.toKNNRep]
  have h2 : r.neg.length = r.toKNNRep.neg.length := by simp [KNNRatRep.toKNNRep]
  let e : r.Idx ≃ r.toKNNRep.Idx :=
    Equiv.sumCongr (Fin.castOrderIso h1).toEquiv (Fin.castOrderIso h2).toEquiv
  refine ⟨A.map e.toEmbedding, by simp [hcard], ?_, ?_⟩
  · intro a ha b hb
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at ha hb
    rcases ha with ⟨a₀, ha₀, rfl⟩
    have hb₀ : e.symm b ∉ A := fun h => hb ⟨e.symm b, h, e.apply_symm_apply b⟩
    have hlt := hgap a₀ ha₀ (e.symm b) hb₀
    have ha_anc : r.toKNNRep.anchor (e a₀) = fun idx => (r.anchor a₀ idx : ℝ) := by
      rcases a₀ with i | j <;> ext idx
      · exact congrFun (map_getElem_fin _ r.pos (Fin.cast h1 i) i rfl) idx
      · exact congrFun (map_getElem_fin _ r.neg (Fin.cast h2 j) j rfl) idx
    have hb_anc : r.toKNNRep.anchor b = fun idx => (r.anchor (e.symm b) idx : ℝ) := by
      rcases b with i | j <;> ext idx
      · exact congrFun (map_getElem_fin _ r.pos i (Fin.cast h1.symm i) rfl) idx
      · exact congrFun (map_getElem_fin _ r.neg j (Fin.cast h2.symm j) rfl) idx
    rw [ha_anc, hb_anc, ← sqDistBoolRat_cast_real, ← sqDistBoolRat_cast_real]
    exact_mod_cast hlt
  · rw [hval]
    obtain ⟨hp, hn⟩ := map_posCount_negCount h1 h2 A
    rw [← hp, ← hn]

/-- Boolean Hamming `k`-Nearest Neighbor (`kHNN`) representation (`DPR24 Def 3`). -/
structure KHNNRep (n : ℕ) where
  -- Positive Boolean anchors in `{0, 1}^n`.
  pos : List (Fin n → Bool)
  -- Negative Boolean anchors in `{0, 1}^n`.
  neg : List (Fin n → Bool)
  -- Positive and negative anchor lists are disjoint.
  disjoint : ∀ p ∈ pos, p ∉ neg

/-- Total number of anchors `|P| + |N|` in a `KHNNRep`. -/
def KHNNRep.size {n : ℕ} (r : KHNNRep n) : ℕ := r.pos.length + r.neg.length

/-- Anchor index type `Fin r.pos.length ⊕ Fin r.neg.length` for a `KHNNRep`. -/
abbrev KHNNRep.Idx {n : ℕ} (r : KHNNRep n) : Type := Fin r.pos.length ⊕ Fin r.neg.length

/-- Boolean anchor lookup for `s : r.Idx`. -/
def KHNNRep.anchor {n : ℕ} (r : KHNNRep n) : r.Idx → Fin n → Bool
  | Sum.inl i => r.pos[i]
  | Sum.inr j => r.neg[j]

/-- Exact `k`-nearest-neighbor computation predicate over `{0, 1}^n`. -/
def KHNNRep.Computes {n : ℕ} (r : KHNNRep n) (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    ∃ A : Finset r.Idx,
      A.card = k ∧
      (∀ a ∈ A, ∀ b ∉ A, hammingDist x (r.anchor a) < hammingDist x (r.anchor b)) ∧
      f x = decide (negCount A ≤ posCount A)

/-- Embed a `KHNNRep` into `KNNRep` via `boolToReal`. -/
noncomputable def KHNNRep.toKNNRep {n : ℕ} (r : KHNNRep n) : KNNRep n where
  pos := r.pos.map (fun p i => boolToReal (p i))
  neg := r.neg.map (fun q i => boolToReal (q i))
  disjoint := by
    intro p hp hq
    simp only [List.mem_map] at hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, hqp⟩
    have hEq : p₀ = q₀ := funext (fun i => by
      have hi := congrFun hqp i
      cases hp0 : p₀ i <;> cases hq0 : q₀ i <;> simp [hp0, hq0, boolToReal] at hi ⊢)
    subst hEq
    exact r.disjoint p₀ hp₀ hq₀

/-- Lifting `KHNNRep` to `KNNRep` preserves size. -/
lemma KHNNRep.toKNNRep_size {n : ℕ} (r : KHNNRep n) : r.toKNNRep.size = r.size := by
  simp [KNNRep.size, KHNNRep.size, KHNNRep.toKNNRep]

/-- Lifting `KHNNRep` to `KNNRep` preserves `Computes k f`. -/
lemma KHNNRep.toKNNRep_computes {n : ℕ} {r : KHNNRep n} {k : ℕ} {f : (Fin n → Bool) → Bool}
    (hr : r.Computes k f) : r.toKNNRep.Computes k f := by
  intro x
  obtain ⟨A, hcard, hgap, hval⟩ := hr x
  have h1 : r.pos.length = r.toKNNRep.pos.length := by simp [KHNNRep.toKNNRep]
  have h2 : r.neg.length = r.toKNNRep.neg.length := by simp [KHNNRep.toKNNRep]
  let e : r.Idx ≃ r.toKNNRep.Idx :=
    Equiv.sumCongr (Fin.castOrderIso h1).toEquiv (Fin.castOrderIso h2).toEquiv
  refine ⟨A.map e.toEmbedding, by simp [hcard], ?_, ?_⟩
  · intro a ha b hb
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at ha hb
    rcases ha with ⟨a₀, ha₀, rfl⟩
    have hb₀ : e.symm b ∉ A := fun h => hb ⟨e.symm b, h, e.apply_symm_apply b⟩
    have hlt := hgap a₀ ha₀ (e.symm b) hb₀
    have ha_anc : r.toKNNRep.anchor (e a₀) = fun idx => boolToReal (r.anchor a₀ idx) := by
      rcases a₀ with i | j <;> ext idx
      · exact congrFun (map_getElem_fin _ r.pos (Fin.cast h1 i) i rfl) idx
      · exact congrFun (map_getElem_fin _ r.neg (Fin.cast h2 j) j rfl) idx
    have hb_anc : r.toKNNRep.anchor b = fun idx => boolToReal (r.anchor (e.symm b) idx) := by
      rcases b with i | j <;> ext idx
      · exact congrFun (map_getElem_fin _ r.pos i (Fin.cast h1.symm i) rfl) idx
      · exact congrFun (map_getElem_fin _ r.neg j (Fin.cast h2.symm j) rfl) idx
    rw [ha_anc, hb_anc, sqDist_bool_eq_hammingDist, sqDist_bool_eq_hammingDist]
    exact_mod_cast hlt
  · rw [hval]
    obtain ⟨hp, hn⟩ := map_posCount_negCount h1 h2 A
    rw [← hp, ← hn]

private lemma subset_sum_strict_gap {α : Type} [DecidableEq α] (f : α → ℝ)
    (A B : Finset α) (hcard : A.card = B.card) (hne : B ≠ A)
    (hgap : ∀ a ∈ A, ∀ b ∉ A, f a < f b) :
    ∑ a ∈ A, f a < ∑ b ∈ B, f b := by
  have hdiff_card : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  have hBne : (B \ A).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
    exact hne (Finset.eq_of_subset_of_card_le hEmp hcard.le)
  have hAne : (A \ B).Nonempty := Finset.card_pos.mp (by rw [hdiff_card]; exact Finset.card_pos.mpr hBne)
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image (A \ B) f hAne
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image (B \ A) f hBne
  have hlt_ab : f a₀ < f b₀ :=
    hgap a₀ (Finset.mem_sdiff.mp ha₀).1 b₀ (Finset.mem_sdiff.mp hb₀).2
  have hsumA : ∑ a ∈ A \ B, f a ≤ ((A \ B).card : ℝ) * f a₀ := calc
    ∑ a ∈ A \ B, f a ≤ ∑ _a ∈ A \ B, f a₀ := Finset.sum_le_sum (fun a ha => hmax a ha)
    _ = ((A \ B).card : ℝ) * f a₀ := by simp [Finset.sum_const]
  have hsumB : ((B \ A).card : ℝ) * f b₀ ≤ ∑ b ∈ B \ A, f b := calc
    ((B \ A).card : ℝ) * f b₀ = ∑ _b ∈ B \ A, f b₀ := by simp [Finset.sum_const]
    _ ≤ ∑ b ∈ B \ A, f b := Finset.sum_le_sum (fun b hb => hmin b hb)
  have hpos_card : (0 : ℝ) < ((A \ B).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hdiff_lt : ∑ a ∈ A \ B, f a < ∑ b ∈ B \ A, f b := by
    rw [← hdiff_card] at hsumB
    linarith [mul_lt_mul_of_pos_left hlt_ab hpos_card]
  have hsplitA : ∑ a ∈ A, f a = (∑ a ∈ A \ B, f a) + ∑ a ∈ A ∩ B, f a := by
    have hu := Finset.sum_union (Finset.disjoint_sdiff_inter A B) (f := f)
    rwa [Finset.sdiff_union_inter] at hu
  have hsplitB : ∑ b ∈ B, f b = (∑ b ∈ B \ A, f b) + ∑ b ∈ B ∩ A, f b := by
    have hu := Finset.sum_union (Finset.disjoint_sdiff_inter B A) (f := f)
    rwa [Finset.sdiff_union_inter] at hu
  rw [hsplitA, hsplitB, Finset.inter_comm B A]
  linarith

private def sumIntAffineForms {n : ℕ} {α : Type} (s : Finset α) (g : α → IntAffineForm n) :
    IntAffineForm n where
  weights := fun i => ∑ a ∈ s, (g a).weights i
  const := ∑ a ∈ s, (g a).const

private lemma sumIntAffineForms_eval {n : ℕ} {α : Type} (s : Finset α) (g : α → IntAffineForm n)
    (x : Fin n → Bool) :
    (sumIntAffineForms s g).eval x = ∑ a ∈ s, (g a).eval x := by
  unfold sumIntAffineForms IntAffineForm.eval
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]

private lemma thm3_mpptf_of_evals {n k m pLen nLen : ℕ}
    (formOfSubset : Finset (Fin pLen ⊕ Fin nLen) → IntAffineForm n)
    (hsz : pLen + nLen = m) (f : (Fin n → Bool) → Bool)
    (hcomp : ∀ x : Fin n → Bool, ∃ A : Finset (Fin pLen ⊕ Fin nLen), A.card = k ∧
      f x = decide (negCount A ≤ posCount A) ∧
      ∀ B : Finset (Fin pLen ⊕ Fin nLen), B.card = k → B ≠ A →
        (formOfSubset A).eval x < (formOfSubset B).eval x) :
    ∃ M : MPPTF n, M.termCount = Nat.choose m k ∧
      (∀ L ∈ M.left ++ M.right, ∃ A : Finset (Fin pLen ⊕ Fin nLen),
        A.card = k ∧ formOfSubset A = L) ∧
      M.Computes f := by
  classical
  let allSubsets : List (Finset (Fin pLen ⊕ Fin nLen)) :=
    ((Finset.univ : Finset (Fin pLen ⊕ Fin nLen)).powersetCard k).toList
  have hlen_all : allSubsets.length = Nat.choose m k := by
    simp [allSubsets, Finset.length_toList, Finset.card_powersetCard, Fintype.card_sum, hsz]
  let leftSubs := allSubsets.filter (fun A => decide (negCount A ≤ posCount A))
  let rightSubs := allSubsets.filter (fun A => decide (posCount A < negCount A))
  let M : MPPTF n := { left := leftSubs.map formOfSubset, right := rightSubs.map formOfSubset }
  have hpart_len : leftSubs.length + rightSubs.length = allSubsets.length := by
    have hinv : ∀ ls : List (Finset (Fin pLen ⊕ Fin nLen)),
        (ls.filter (fun A => decide (negCount A ≤ posCount A))).length +
          (ls.filter (fun A => decide (posCount A < negCount A))).length = ls.length := by
      intro ls; induction ls with
      | nil => simp
      | cons a tl ih =>
        by_cases ha : negCount a ≤ posCount a
        · simp [ha, Nat.not_lt_of_le ha]; omega
        · have ha2 : posCount a < negCount a := Nat.lt_of_not_le ha
          simp [ha, ha2]; omega
    exact hinv allSubsets
  refine ⟨M, by simp only [M, MPPTF.termCount, List.length_map, hpart_len, hlen_all], ?_, fun x => ?_⟩
  · intro L hL; simp only [M, List.mem_append, List.mem_map, leftSubs, rightSubs, List.mem_filter] at hL
    rcases hL with ⟨A, ⟨hA, _⟩, rfl⟩ | ⟨A, ⟨hA, _⟩, rfl⟩
    · exact ⟨A, (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hA)).2, rfl⟩
    · exact ⟨A, (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hA)).2, rfl⟩
  · obtain ⟨A, hAc, hval, hlt_sub⟩ := hcomp x
    have hA_all : A ∈ allSubsets := by simp [allSubsets, Finset.mem_powersetCard, hAc]
    cases hfx : f x
    · have hneg : posCount A < negCount A :=
        Nat.lt_of_not_le (of_decide_eq_false (hfx ▸ hval.symm))
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨formOfSubset A, ?_, ?_⟩
      · simp only [M, List.mem_map, rightSubs, List.mem_filter]
        exact ⟨A, ⟨hA_all, decide_eq_true hneg⟩, rfl⟩
      · intro L hL; simp only [M, List.mem_map, leftSubs, List.mem_filter] at hL
        rcases hL with ⟨B, ⟨hB_all, hBpos⟩, rfl⟩
        have hBc : B.card = k := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hB_all)).2
        have hB_le : negCount B ≤ posCount B := of_decide_eq_true hBpos
        exact hlt_sub B hBc (fun heq => by subst heq; omega)
    · have hpos : negCount A ≤ posCount A := of_decide_eq_true (hfx ▸ hval.symm)
      simp only [↓reduceIte]
      refine ⟨formOfSubset A, ?_, ?_⟩
      · simp only [M, List.mem_map, leftSubs, List.mem_filter]
        exact ⟨A, ⟨hA_all, decide_eq_true hpos⟩, rfl⟩
      · intro R hR; simp only [M, List.mem_map, rightSubs, List.mem_filter] at hR
        rcases hR with ⟨B, ⟨hB_all, hBneg⟩, rfl⟩
        have hBc : B.card = k := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hB_all)).2
        have hB_lt : posCount B < negCount B := of_decide_eq_true hBneg
        exact le_of_lt (hlt_sub B hBc (fun heq => by subst heq; omega))

/-- `Theorem 3` (`kNN ⊆ MPPTF`): any `m`-anchor `kNN` representation compiles to an
`MPPTF n` with `C(m, k)` terms. -/
theorem thm3_kNN_to_mpptf {n k : ℕ} (r : KNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes k f) :
    ∃ M : MPPTF n, M.termCount = Nat.choose r.size k ∧ M.Computes f := by
  classical
  let allSubsets : Finset (Finset r.Idx) := (Finset.univ : Finset r.Idx).powersetCard k
  let realSubsetEval (x : Fin n → Bool) (A : Finset r.Idx) : ℝ :=
    ∑ s ∈ A, (realFormOfAnchor (r.anchor s)).eval x
  have hsq_rel : ∀ x A, ∑ s ∈ A, sqDist x (r.anchor s) =
      (A.card : ℝ) * (∑ i : Fin n, boolToReal (x i)) + realSubsetEval x A := fun x A => by
    calc ∑ s ∈ A, sqDist x (r.anchor s)
        = ∑ s ∈ A, ((∑ i : Fin n, boolToReal (x i)) + (realFormOfAnchor (r.anchor s)).eval x) :=
          Finset.sum_congr rfl (fun s _ => sqDist_eq_boolWeight_add_realForm x (r.anchor s))
      _ = (A.card : ℝ) * (∑ i : Fin n, boolToReal (x i)) + realSubsetEval x A := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  let S : Finset ℝ := (Finset.univ : Finset (Fin n → Bool)).biUnion fun x =>
    allSubsets.biUnion fun A => allSubsets.image fun B => realSubsetEval x B - realSubsetEval x A
  let Spos := S.filter (fun z => 0 < z)
  obtain ⟨δ, hδpos, hδmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, 0 < z → δ ≤ z := by
    by_cases hne : Spos.Nonempty
    · exact ⟨Spos.min' hne, (Finset.mem_filter.mp (Finset.min'_mem Spos hne)).2,
        fun z hz hzp => Finset.min'_le Spos z (Finset.mem_filter.mpr ⟨hz, hzp⟩)⟩
    · exact ⟨1, zero_lt_one, fun z hz hzp => absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzp⟩⟩ hne⟩
  obtain ⟨D, hDgt⟩ := exists_nat_gt ((2 * (k * ((n : ℝ) + 1) + 1)) / δ)
  let D' := max D 1
  have hD'_delta : 2 * (k * ((n : ℝ) + 1) + 1) < (D' : ℝ) * δ := by
    have h1 : (2 * (k * ((n : ℝ) + 1) + 1)) / δ < (D' : ℝ) :=
      lt_of_lt_of_le hDgt (by exact_mod_cast le_max_left D 1)
    have h2 := mul_lt_mul_of_pos_right h1 hδpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h2
  let formOfSubset : Finset r.Idx → IntAffineForm n :=
    fun A => sumIntAffineForms A (fun s => roundAnchorForm D' (r.anchor s))
  have herr : ∀ (x : Fin n → Bool) (A : Finset r.Idx), A.card = k →
      0 ≤ (D' : ℝ) * realSubsetEval x A - ((formOfSubset A).eval x : ℝ) ∧
      (D' : ℝ) * realSubsetEval x A - ((formOfSubset A).eval x : ℝ) ≤ (k : ℝ) * ((n : ℝ) + 1) := by
    intro x A hcard
    have hev : ((formOfSubset A).eval x : ℝ) = ∑ s ∈ A, ((roundAnchorForm D' (r.anchor s)).eval x : ℝ) := by
      unfold formOfSubset; rw [sumIntAffineForms_eval]; push_cast; rfl
    have hdiff_sum : (D' : ℝ) * realSubsetEval x A - ((formOfSubset A).eval x : ℝ) =
        ∑ s ∈ A, ((D' : ℝ) * (realFormOfAnchor (r.anchor s)).eval x -
          ((roundAnchorForm D' (r.anchor s)).eval x : ℝ)) := by
      rw [hev, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hdiff_sum]
    exact ⟨Finset.sum_nonneg (fun s _ => (roundAnchorForm_error D' (r.anchor s) x).1), calc
      ∑ s ∈ A, _ ≤ ∑ _s ∈ A, ((n : ℝ) + 1) :=
        Finset.sum_le_sum (fun s _ => (roundAnchorForm_error D' (r.anchor s) x).2.le)
      _ = (k : ℝ) * ((n : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]⟩
  obtain ⟨M, hlen, _, hcomp⟩ := thm3_mpptf_of_evals formOfSubset (rfl : r.pos.length + r.neg.length = r.size) f
    (fun x => by
      obtain ⟨A, hAc, hgap, hval⟩ := hr x
      refine ⟨A, hAc, hval, fun B hBc hne => ?_⟩
      have hlt_sq := subset_sum_strict_gap (fun s => sqDist x (r.anchor s)) A B (hAc.trans hBc.symm) hne hgap
      rw [hsq_rel x A, hsq_rel x B, hAc, hBc] at hlt_sq
      have hδ_le := hδmin _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, Finset.mem_image.mpr
          ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩, rfl⟩⟩⟩) (by linarith)
      have hEA := herr x A hAc; have hEB := herr x B hBc
      exact_mod_cast (show ((formOfSubset A).eval x : ℝ) < ((formOfSubset B).eval x : ℝ) by
        nlinarith [hEA.1, hEA.2, hEB.1, hEB.2, hD'_delta, hδ_le]))
  exact ⟨M, hlen, hcomp⟩

private def hnnFormOfIdx {n : ℕ} (r : KHNNRep n) (s : r.Idx) : IntAffineForm n where
  weights := fun i => if r.anchor s i then -1 else 1
  const := (hammingWeight (r.anchor s) : ℤ)

private lemma hnnFormOfIdx_eval {n : ℕ} (r : KHNNRep n) (s : r.Idx) (x : Fin n → Bool) :
    (hnnFormOfIdx r s).eval x = (hammingDist x (r.anchor s) : ℤ) := by
  unfold IntAffineForm.eval hnnFormOfIdx hammingWeight hammingDist
  push_cast; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => by cases x i <;> cases r.anchor s i <;> simp [boolToInt, boolToNat])

/-- `Theorem 3` (`kHNN ⊆ MPPTF(poly)`): any `m`-anchor `KHNNRep n` compiles to an
`MPPTF n` with `C(m, k)` terms and weights bounded by `k * max n 1`. -/
theorem thm3_kHNN_to_mpptf {n k : ℕ} (r : KHNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes k f) :
    ∃ M : MPPTF n, M.termCount = Nat.choose r.size k ∧
      M.WeightBoundedBy ((k * max n 1 : ℕ) : ℤ) ∧ M.Computes f := by
  classical
  let formOfSubset : Finset r.Idx → IntAffineForm n := fun A => sumIntAffineForms A (hnnFormOfIdx r)
  obtain ⟨M, hlen, hforms, hcomp⟩ := thm3_mpptf_of_evals formOfSubset (rfl : r.pos.length + r.neg.length = r.size) f
    (fun x => by
      obtain ⟨A, hAc, hgap, hval⟩ := hr x
      refine ⟨A, hAc, hval, fun B hBc hne => ?_⟩
      have hlt_r := subset_sum_strict_gap (fun s => (hammingDist x (r.anchor s) : ℝ)) A B
        (hAc.trans hBc.symm) hne (fun a ha b hb => by exact_mod_cast hgap a ha b hb)
      have hev : ∀ C : Finset r.Idx, ((formOfSubset C).eval x : ℝ) =
          ∑ s ∈ C, (hammingDist x (r.anchor s) : ℝ) := fun C => by
        unfold formOfSubset; rw [sumIntAffineForms_eval]; push_cast
        exact Finset.sum_congr rfl (fun s _ => by exact_mod_cast hnnFormOfIdx_eval r s x)
      exact_mod_cast (by linarith [hlt_r, hev A, hev B] :
        ((formOfSubset A).eval x : ℝ) < ((formOfSubset B).eval x : ℝ)))
  refine ⟨M, hlen, fun L hL => ?_, hcomp⟩
  obtain ⟨A, hAc, rfl⟩ := hforms L hL
  refine ⟨fun i => ?_, ?_⟩
  · change |∑ s ∈ A, (hnnFormOfIdx r s).weights i| ≤ _
    calc |∑ s ∈ A, (hnnFormOfIdx r s).weights i|
        ≤ ∑ s ∈ A, |(hnnFormOfIdx r s).weights i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ A, (1 : ℤ) := Finset.sum_le_sum (fun s _ => by
          cases hanc : r.anchor s i <;> simp [hnnFormOfIdx, hanc])
      _ = (k : ℤ) := by simp [hAc]
      _ ≤ ((k * max n 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right k (le_max_right n 1)
  · change |∑ s ∈ A, (hnnFormOfIdx r s).const| ≤ _
    calc |∑ s ∈ A, (hnnFormOfIdx r s).const|
        ≤ ∑ s ∈ A, |(hnnFormOfIdx r s).const| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ A, (n : ℤ) := Finset.sum_le_sum (fun s _ => by
          simp only [hnnFormOfIdx]; rw [abs_of_nonneg (Int.natCast_nonneg _)]
          exact_mod_cast hammingWeight_le_dim (r.anchor s))
      _ = (k : ℤ) * (n : ℤ) := by simp [Finset.sum_const, hAc]
      _ ≤ ((k * max n 1 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left k (le_max_left n 1)

/-- `Corollary 5` (`kNN ⊆ NN`): any `m`-anchor `KNNRep n` yields a `C(m, k)`-anchor
`NNRep (n + 1)` computing `f` as its `x_n = false` subfunction. -/
theorem cor5_kNN_to_nn {n k : ℕ} (r : KNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes k f) :
    ∃ (rNN : NNRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
      rNN.size = Nat.choose r.size k ∧ rNN.Computes g ∧ IsSubfunction f g := by
  obtain ⟨M, hterm, hM⟩ := thm3_kNN_to_mpptf r f hr
  obtain ⟨rNN, g, hsz, hg, hsub⟩ := lemma5_mpptf_to_nn M f hM
  exact ⟨rNN, g, hsz.trans hterm, hg, ⟨appendFalseSubst n, hsub⟩⟩

/-- `Corollary 5` (`kHNN ⊆ HNN`): any `m`-anchor `KHNNRep n` yields a `C(m, k)`-anchor
`HNNRep (6 n W + 4 W + 1)` (`W = k * max n 1`) computing `f` as a subfunction. -/
theorem cor5_kHNN_to_hnn {n k : ℕ} (r : KHNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes k f) :
    let W := k * max n 1
    let dim := 6 * n * W + 4 * W + 1
    ∃ (rHNN : HNNRep dim) (g : (Fin dim → Bool) → Bool),
      rHNN.size = Nat.choose r.size k ∧ rHNN.Computes g ∧ IsSubfunction f g := by
  obtain ⟨M, hterm, hW, hM⟩ := thm3_kHNN_to_mpptf r f hr
  obtain ⟨rHNN, g, v, hsz, hg, hv⟩ := lemma5_mpptf_to_hnn_of_bound M f hW hM
  exact ⟨rHNN, g, hsz.trans hterm, hg, ⟨v, hv⟩⟩

/-! ## Section 2: Order Statistics (`kSTAT` / `kSTAT_single`), `Lemma 6`, `Theorem 4`, `Theorem 5` -/

/-- Insert an integer into a non-decreasing integer list. -/
def insertInt (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: tl => if a ≤ b then a :: b :: tl else b :: insertInt a tl

/-- Sort a list of integers into non-decreasing order. -/
def sortIntList : List ℤ → List ℤ
  | [] => []
  | a :: tl => insertInt a (sortIntList tl)

private lemma insertInt_length (a : ℤ) (l : List ℤ) : (insertInt a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b tl ih => unfold insertInt; split_ifs <;> simp [ih]

/-- Length of `sortIntList ls` equals `ls.length`. -/
lemma sortIntList_length (ls : List ℤ) : (sortIntList ls).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons a tl ih => simp [sortIntList, insertInt_length, ih]

private lemma insertInt_countP (p : ℤ → Bool) (a : ℤ) (l : List ℤ) :
    (insertInt a l).countP p = (if p a then 1 else 0) + l.countP p := by
  induction l with
  | nil => simp [insertInt]
  | cons b tl ih =>
    by_cases hab : a ≤ b
    · simp only [insertInt, hab, ↓reduceIte, List.countP_cons]; omega
    · simp only [insertInt, hab, ↓reduceIte, List.countP_cons, ih]; omega

/-- `sortIntList ls` preserves `countP p` for any predicate `p`. -/
lemma sortIntList_countP (p : ℤ → Bool) (ls : List ℤ) :
    (sortIntList ls).countP p = ls.countP p := by
  induction ls with
  | nil => rfl
  | cons a tl ih => simp [sortIntList, insertInt_countP, ih, List.countP_cons]; omega

private lemma insertInt_perm (a : ℤ) (l : List ℤ) : (insertInt a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b tl ih =>
    unfold insertInt; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b tl)

/-- `sortIntList ls` is a permutation of `ls`. -/
lemma sortIntList_perm (ls : List ℤ) : (sortIntList ls).Perm ls := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons a tl ih => exact (insertInt_perm a (sortIntList tl)).trans (ih.cons a)

private lemma mem_insertInt {a x : ℤ} {l : List ℤ} : x ∈ insertInt a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertInt]
  | cons b tl ih =>
    unfold insertInt; split_ifs
    · simp [List.mem_cons]
    · simp [List.mem_cons, ih]; tauto

private lemma insertInt_pairwise {a : ℤ} {l : List ℤ} (h : l.Pairwise (· ≤ ·)) :
    (insertInt a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertInt]
  | cons b tl ih =>
    unfold insertInt
    obtain ⟨hb, htl⟩ := List.pairwise_cons.mp h
    split_ifs with hab
    · exact List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hab; exact le_trans hab (hb x hx'), h⟩
    · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
      exact List.pairwise_cons.mpr ⟨fun x hx => by
        rw [mem_insertInt] at hx
        rcases hx with rfl | hx'; exact hba; exact hb x hx', ih htl⟩

/-- `sortIntList ls` is sorted non-decreasingly (`List.Pairwise (· ≤ ·)`). -/
lemma sortIntList_pairwise (ls : List ℤ) : (sortIntList ls).Pairwise (· ≤ ·) := by
  induction ls with
  | nil => simp [sortIntList]
  | cons a tl ih => exact insertInt_pairwise ih

private lemma sorted_countP_lt_cutoff (τ : ℤ) (s : List ℤ) (hs : s.Pairwise (· ≤ ·)) :
    let c := s.countP (fun z => decide (z < τ))
    (∀ (i : ℕ) (hi : i < s.length), i < c → s[i] < τ) ∧
    (∀ (i : ℕ) (hi : i < s.length), c ≤ i → τ ≤ s[i]) := by
  induction s with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨ha, htl⟩ := List.pairwise_cons.mp hs
    obtain ⟨ih_lt, ih_ge⟩ := ih htl
    by_cases hlt : a < τ
    · have hc : (a :: tl).countP (fun z => decide (z < τ)) =
          1 + tl.countP (fun z => decide (z < τ)) := by
        simp [hlt]; omega
      rw [hc]
      refine ⟨fun i hi hic => ?_, fun i hi hci => ?_⟩
      · cases i with
        | zero => simpa using hlt
        | succ j => exact ih_lt j (Nat.lt_of_succ_lt_succ hi) (by omega)
      · cases i with
        | zero => omega
        | succ j => exact ih_ge j (Nat.lt_of_succ_lt_succ hi) (by omega)
    · have hge : τ ≤ a := le_of_not_gt hlt
      have h0 : tl.countP (fun z => decide (z < τ)) = 0 :=
        List.countP_eq_zero.mpr (fun b hb => by simp [not_lt_of_ge (le_trans hge (ha b hb))])
      have hc : (a :: tl).countP (fun z => decide (z < τ)) = 0 := by
        simp [hlt, h0]
      rw [hc]
      refine ⟨fun i _ hic => by omega, fun i hi _ => ?_⟩
      cases i with
      | zero => simpa using hge
      | succ j => exact le_trans hge (ha _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))

private lemma countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map (fun a => (f a).countP p)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.countP_append, ih]

/-- `countP P` on `List.finRange m` equals the filtered cardinality on `Finset.univ`. -/
lemma countP_finRange_eq_card_filter {m : ℕ} (P : Fin m → Bool) :
    (List.finRange m).countP P = ((Finset.univ : Finset (Fin m)).filter (fun i => P i = true)).card := by
  rw [Finset.card_filter, Fin.sum_univ_def]
  induction (List.finRange m) with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases P a <;> (simp [Nat.add_comm]; try omega)

private lemma countP_finRange_lt (c m : ℕ) (hc : c ≤ m) :
    (List.finRange m).countP (fun j : Fin m => decide (j.val < c)) = c := by
  rw [countP_finRange_eq_card_filter]
  have heq : ((Finset.univ : Finset (Fin m)).filter (fun j => decide (j.val < c) = true)).image Fin.val =
      Finset.range c := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_range]
    exact ⟨fun ⟨j, hj, hjk⟩ => by subst hjk; exact hj, fun hk => ⟨⟨k, lt_of_lt_of_le hk hc⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h), heq, Finset.card_range]

/-- The `1`-based `k`-th smallest integer in `ls` (via `sortIntList`). -/
def kthStatInt (ls : List ℤ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ ls.length) : ℤ :=
  (sortIntList ls)[k - 1]'(by rw [sortIntList_length]; omega)

private lemma kthStatInt_le_of_count_gt {k : ℕ} (ls : List ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ ls.length)
    (τ : ℤ) (hlt : ls.countP (fun z => decide (z < τ)) < k) :
    τ ≤ kthStatInt ls k hk1 hk2 := by
  have hcut := sorted_countP_lt_cutoff τ (sortIntList ls) (sortIntList_pairwise ls)
  rw [sortIntList_countP] at hcut
  exact hcut.2 (k - 1) (by rw [sortIntList_length]; omega) (by omega)

private lemma kthStatInt_lt_of_count_ge {k : ℕ} (ls : List ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ ls.length)
    (τ : ℤ) (hge : k ≤ ls.countP (fun z => decide (z < τ))) :
    kthStatInt ls k hk1 hk2 < τ := by
  have hcut := sorted_countP_lt_cutoff τ (sortIntList ls) (sortIntList_pairwise ls)
  rw [sortIntList_countP] at hcut
  exact hcut.1 (k - 1) (by rw [sortIntList_length]; omega) (by omega)

private lemma lemma6_strict_of_gap {mA mB k : ℕ} (valsA : Fin mA → ℤ) (valsB : Fin mB → ℤ)
    (S : Finset (Fin mA ⊕ Fin mB)) (hk_pos : 1 ≤ k) (hScard : S.card = k)
    (hSgap : ∀ a ∈ S, ∀ b ∉ S, Sum.elim valsA valsB a < Sum.elim valsA valsB b) :
    let lA := (List.finRange mA).map valsA
    let lB := (List.finRange mB).map valsB
    (∀ t : ℕ, k = 2 * t - 1 → (ht1 : 1 ≤ t) → ∀ (htA : t ≤ lA.length) (htB : t ≤ lB.length),
      kthStatInt lA t ht1 htA ≠ kthStatInt lB t ht1 htB ∧
      decide (negCount S ≤ posCount S) = decide (kthStatInt lA t ht1 htA < kthStatInt lB t ht1 htB)) ∧
    (∀ t : ℕ, k = 2 * t → (ht1 : 1 ≤ t) → ∀ (htA : t ≤ lA.length) (htB : t + 1 ≤ lB.length),
      kthStatInt lA t ht1 htA ≠ kthStatInt lB (t + 1) (by omega) htB ∧
      decide (negCount S ≤ posCount S) =
        decide (kthStatInt lA t ht1 htA < kthStatInt lB (t + 1) (by omega) htB)) := by
  intro lA lB
  have hk_le : k ≤ mA + mB := by have h1 := Finset.card_le_univ S; simp [hScard] at h1; exact h1
  have hcomp_ne : k < mA + mB → ((Finset.univ : Finset (Fin mA ⊕ Fin mB)) \ S).Nonempty := fun hlt => by
    rw [Finset.nonempty_iff_ne_empty]; intro hEmp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
    rw [hScard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; omega
  have huniv_ne : (Finset.univ : Finset (Fin mA ⊕ Fin mB)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
  let τ : ℤ :=
    if hlt : k < mA + mB then
      Sum.elim valsA valsB (Classical.choose
        (Finset.exists_min_image (Finset.univ \ S) (Sum.elim valsA valsB) (hcomp_ne hlt)))
    else 1 + (Finset.univ : Finset (Fin mA ⊕ Fin mB)).sup' huniv_ne (Sum.elim valsA valsB)
  have hbelow : ∀ a ∈ S, Sum.elim valsA valsB a < τ := fun a ha => by
    dsimp [τ]; split_ifs with hlt
    · have hb := (Classical.choose_spec
        (Finset.exists_min_image (Finset.univ \ S) (Sum.elim valsA valsB) (hcomp_ne hlt))).1
      exact hSgap a ha _ (Finset.mem_sdiff.mp hb).2
    · linarith [Finset.le_sup' (Sum.elim valsA valsB) (Finset.mem_univ a)]
  have habove : ∀ b ∉ S, τ ≤ Sum.elim valsA valsB b := fun b hb => by
    by_cases hlt : k < mA + mB
    · dsimp [τ]; simp only [hlt, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.exists_min_image (Finset.univ \ S)
        (Sum.elim valsA valsB) (hcomp_ne hlt))).2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
    · exfalso
      have hfull := Finset.eq_univ_of_card S (by
        rw [hScard, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
      exact hb (hfull ▸ Finset.mem_univ b)
  have hsum_counts : posCount S + negCount S = k := by
    unfold posCount negCount
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun s _ hp hn => by
      cases s <;> simp [idxIsPos] at hp hn), ← hScard]
    congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hs : idxIsPos s <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
  have hpos_count : lA.countP (fun z => decide (z < τ)) = posCount S := by
    dsimp [lA]; rw [List.countP_map]; simp only [Function.comp_def]
    rw [countP_finRange_eq_card_filter]; simp only [decide_eq_true_eq]
    unfold posCount
    refine Finset.card_bij (fun i _ => Sum.inl i) (fun i hi => Finset.mem_filter.mpr ⟨by
      by_contra hnot; have h1 := habove (Sum.inl i) hnot; dsimp [Sum.elim] at h1
      linarith [(Finset.mem_filter.mp hi).2], by simp [idxIsPos]⟩) (fun _ _ _ _ h => Sum.inl.inj h)
      fun s hs => by
        rcases Finset.mem_filter.mp hs with ⟨hsS, hsp⟩
        cases s with
        | inl i => exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbelow _ hsS⟩, rfl⟩
        | inr j => simp [idxIsPos] at hsp
  have hneg_count : lB.countP (fun z => decide (z < τ)) = negCount S := by
    dsimp [lB]; rw [List.countP_map]; simp only [Function.comp_def]
    rw [countP_finRange_eq_card_filter]; simp only [decide_eq_true_eq]
    unfold negCount
    refine Finset.card_bij (fun j _ => Sum.inr j) (fun j hj => Finset.mem_filter.mpr ⟨by
      by_contra hnot; have h1 := habove (Sum.inr j) hnot; dsimp [Sum.elim] at h1
      linarith [(Finset.mem_filter.mp hj).2], by simp [idxIsPos]⟩) (fun _ _ _ _ h => Sum.inr.inj h)
      fun s hs => by
        rcases Finset.mem_filter.mp hs with ⟨hsS, hsn⟩
        cases s with
        | inl i => simp [idxIsPos] at hsn
        | inr j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbelow _ hsS⟩, rfl⟩
  have hstep : ∀ {t kB : ℕ} (ht1 : 1 ≤ t) (hkB1 : 1 ≤ kB) (htA : t ≤ lA.length) (hkB : kB ≤ lB.length),
      (negCount S ≤ posCount S → t ≤ posCount S) → (posCount S < negCount S → posCount S ≤ t - 1) →
      (t ≤ posCount S → negCount S ≤ kB - 1) → (posCount S ≤ t - 1 → kB ≤ negCount S) →
      kthStatInt lA t ht1 htA ≠ kthStatInt lB kB hkB1 hkB ∧
      decide (negCount S ≤ posCount S) = decide (kthStatInt lA t ht1 htA < kthStatInt lB kB hkB1 hkB) := by
    intro t kB ht1 hkB1 htA hkB hpos_if hneg_if hfwd hbwd
    by_cases hnp : negCount S ≤ posCount S
    · have hpos_ge : t ≤ posCount S := hpos_if hnp
      have hneg_lt : negCount S ≤ kB - 1 := hfwd hpos_ge
      have hlt := lt_of_lt_of_le (kthStatInt_lt_of_count_ge lA ht1 htA τ (by rw [hpos_count]; exact hpos_ge))
        (kthStatInt_le_of_count_gt lB hkB1 hkB τ (by rw [hneg_count]; omega))
      exact ⟨hlt.ne, by simp [hnp, hlt]⟩
    · have hpos_le : posCount S ≤ t - 1 := hneg_if (Nat.lt_of_not_le hnp)
      have hneg_ge : kB ≤ negCount S := hbwd hpos_le
      have hlt := lt_of_lt_of_le (kthStatInt_lt_of_count_ge lB hkB1 hkB τ (by rw [hneg_count]; exact hneg_ge))
        (kthStatInt_le_of_count_gt lA ht1 htA τ (by rw [hpos_count]; omega))
      exact ⟨hlt.ne', by simp [hnp, not_lt_of_gt hlt]⟩
  exact ⟨fun t hk ht1 htA htB => hstep ht1 ht1 htA htB (by omega) (by omega) (by omega) (by omega),
    fun t hk ht1 htA htB => hstep ht1 (by omega) htA htB (by omega) (by omega) (by omega) (by omega)⟩

/-- `Lemma 6` (odd and even `k` repaired): given disjoint indexed lists `valsA : Fin mA → ℤ`
and `valsB : Fin mB → ℤ` with unique `k`-smallest index subset `S` (`∀ a ∈ S, ∀ b ∉ S, val a < val b`),
- when `k = 2 * t - 1` (`1 ≤ t`, `t ≤ mA`, `t ≤ mB`): `|A ∩ S| ≥ |B ∩ S| ↔ A_(t) < B_(t)`;
- when `k = 2 * t` (`1 ≤ t`, `t ≤ mA`, `t + 1 ≤ mB`): `|A ∩ S| ≥ |B ∩ S| ↔ A_(t) < B_(t + 1)`. -/
theorem lemma6_order_stat {mA mB k : ℕ} (valsA : Fin mA → ℤ) (valsB : Fin mB → ℤ)
    (S : Finset (Fin mA ⊕ Fin mB)) (hk_pos : 1 ≤ k) (hScard : S.card = k)
    (hSgap : ∀ a ∈ S, ∀ b ∉ S,
      Sum.elim valsA valsB a < Sum.elim valsA valsB b) :
    let lA := (List.finRange mA).map valsA
    let lB := (List.finRange mB).map valsB
    (∀ t : ℕ, k = 2 * t - 1 → (ht1 : 1 ≤ t) → ∀ (htA : t ≤ lA.length) (htB : t ≤ lB.length),
      (negCount S ≤ posCount S) ↔
        kthStatInt lA t ht1 htA < kthStatInt lB t ht1 htB) ∧
    (∀ t : ℕ, k = 2 * t → (ht1 : 1 ≤ t) → ∀ (htA : t ≤ lA.length) (htB : t + 1 ≤ lB.length),
      (negCount S ≤ posCount S) ↔
        kthStatInt lA t ht1 htA < kthStatInt lB (t + 1) (by omega) htB) := by
  have hs := lemma6_strict_of_gap valsA valsB S hk_pos hScard hSgap
  exact ⟨fun t hk ht1 htA htB => by simpa [decide_eq_decide] using (hs.1 t hk ht1 htA htB).2,
    fun t hk ht1 htA htB => by simpa [decide_eq_decide] using (hs.2 t hk ht1 htA htB).2⟩

/-- Two-sided `k`-order-statistic representation (`kSTAT`, `DPR24 Def 12`). -/
structure KStatRep (n : ℕ) where
  -- Left-hand affine linear forms `{L_1, ..., L_{ℓ_1}}`.
  left : List (IntAffineForm n)
  -- Right-hand affine linear forms `{R_1, ..., R_{ℓ_2}}`.
  right : List (IntAffineForm n)

/-- Total number of affine forms `ℓ_1 + ℓ_2` in a `KStatRep`. -/
def KStatRep.termCount {n : ℕ} (r : KStatRep n) : ℕ := r.left.length + r.right.length

/-- Weight-and-constant magnitude bound for a `KStatRep`. -/
def KStatRep.WeightBoundedBy {n : ℕ} (r : KStatRep n) (W : ℤ) : Prop :=
  ∀ L ∈ r.left ++ r.right, L.BoundedBy W

/-- Computation predicate `f x = 1 ↔ L_(kl)(x) < R_(kr)(x)` (`DPR24 Eq. (3)`), requiring
strict separation between the two order statistics on every input. -/
def KStatRep.Computes {n : ℕ} (r : KStatRep n) (kl kr : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (hkl1 : 1 ≤ kl) (hkl2 : kl ≤ r.left.length) (hkr1 : 1 ≤ kr) (hkr2 : kr ≤ r.right.length),
    ∀ x : Fin n → Bool,
      let vL := kthStatInt (r.left.map (fun L => L.eval x)) kl hkl1 (by simp [hkl2])
      let vR := kthStatInt (r.right.map (fun R => R.eval x)) kr hkr1 (by simp [hkr2])
      vL ≠ vR ∧ f x = decide (vL < vR)

/-- Single-list labeled `k`-order-statistic representation (`kSTAT_single`, `DPR24 Thm 5`). -/
structure KStatSingleRep (n : ℕ) where
  -- Pairs `(L_i, label_i)` of integral affine forms with Boolean output labels.
  forms : List (IntAffineForm n × Bool)

/-- Number of labeled forms in a `KStatSingleRep`. -/
def KStatSingleRep.termCount {n : ℕ} (r : KStatSingleRep n) : ℕ := r.forms.length

/-- Weight-and-constant magnitude bound for a `KStatSingleRep`. -/
def KStatSingleRep.WeightBoundedBy {n : ℕ} (r : KStatSingleRep n) (W : ℤ) : Prop :=
  ∀ p ∈ r.forms, p.1.BoundedBy W

/-- Computation predicate (`DPR24 Eq. (4)`): on every input `x`, there is a unique `k`-th
smallest value `v` attained by some `i₀` whose label matches `f x`. -/
def KStatSingleRep.Computes {n : ℕ} (r : KStatSingleRep n) (k : ℕ)
    (f : (Fin n → Bool) → Bool) : Prop :=
  1 ≤ k ∧ k ≤ r.forms.length ∧
    ∀ x : Fin n → Bool,
      ∃ i₀ : Fin r.forms.length,
        (r.forms.countP (fun p => decide (p.1.eval x < r.forms[i₀].1.eval x))) = k - 1 ∧
        (r.forms.countP (fun p => decide (p.1.eval x = r.forms[i₀].1.eval x))) = 1 ∧
        r.forms[i₀].2 = f x

/-- Scale an `IntAffineForm` by `D` and add shift `c`. -/
def scaleShiftForm {n : ℕ} (D : ℤ) (c : ℤ) (L : IntAffineForm n) : IntAffineForm n where
  weights := fun i => D * L.weights i
  const := D * L.const + c

/-- Evaluation of `scaleShiftForm` is `D * L.eval x + c`. -/
@[simp] lemma eval_scaleShiftForm {n : ℕ} (D c : ℤ) (L : IntAffineForm n)
    (x : Fin n → Bool) : (scaleShiftForm D c L).eval x = D * L.eval x + c := by
  unfold IntAffineForm.eval scaleShiftForm
  dsimp only
  rw [mul_add, Finset.mul_sum]
  have hsum : (∑ i : Fin n, D * (L.weights i * boolToInt (x i))) =
      ∑ i : Fin n, D * L.weights i * boolToInt (x i) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum]; ring

/-- Magnitude bound for `scaleShiftForm`. -/
lemma boundedBy_scaleShiftForm {n : ℕ} {D : ℕ} {c : ℤ} {L : IntAffineForm n} {W : ℤ}
    (hL : L.BoundedBy W) : (scaleShiftForm D c L).BoundedBy ((D : ℤ) * W + |c|) := by
  rcases hL with ⟨hw, hc⟩
  constructor
  · intro i
    calc |(D : ℤ) * L.weights i| = (D : ℤ) * |L.weights i| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D)]
      _ ≤ (D : ℤ) * W := mul_le_mul_of_nonneg_left (hw i) (Int.natCast_nonneg D)
      _ ≤ (D : ℤ) * W + |c| := le_add_of_nonneg_right (abs_nonneg c)
  · calc |(D : ℤ) * L.const + c| ≤ |(D : ℤ) * L.const| + |c| := abs_add_le _ _
      _ = (D : ℤ) * |L.const| + |c| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D)]
      _ ≤ (D : ℤ) * W + |c| := add_le_add (mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg D)) le_rfl

private lemma scaleShift_lt_iff {M : ℕ} {w z : ℤ} {c₁ c₂ : ℕ}
    (hc₁ : c₁ < M) (hc₂ : c₂ < M) :
    ((M : ℤ) * w + c₁ < (M : ℤ) * z + c₂ ↔ w < z ∨ (w = z ∧ c₁ < c₂)) := by
  have hc1' : (c₁ : ℤ) < M := by exact_mod_cast hc₁
  have hc2' : (0 : ℤ) ≤ c₂ := Int.natCast_nonneg _
  have hc10 : (0 : ℤ) ≤ c₁ := Int.natCast_nonneg _
  have hc2M : (c₂ : ℤ) < M := by exact_mod_cast hc₂
  constructor
  · intro hlt
    rcases lt_trichotomy w z with hwz | rfl | hzw
    · exact Or.inl hwz
    · exact Or.inr ⟨rfl, by exact_mod_cast (by omega : (c₁ : ℤ) < c₂)⟩
    · have hle : (M : ℤ) * (z + 1) ≤ (M : ℤ) * w :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg M)
      have hexp : (M : ℤ) * z + M ≤ (M : ℤ) * w := by linarith
      omega
  · rintro (hwz | ⟨rfl, hc⟩)
    · have hle : (M : ℤ) * (w + 1) ≤ (M : ℤ) * z :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg M)
      have hexp : (M : ℤ) * w + M ≤ (M : ℤ) * z := by linarith
      omega
    · linarith [show (c₁ : ℤ) < c₂ from by exact_mod_cast hc]

private lemma scaleShift_eq_iff {M : ℕ} {w z : ℤ} {c₁ c₂ : ℕ}
    (hc₁ : c₁ < M) (hc₂ : c₂ < M) :
    ((M : ℤ) * w + c₁ = (M : ℤ) * z + c₂ ↔ w = z ∧ c₁ = c₂) := by
  constructor
  · intro hEq
    rcases lt_trichotomy w z with hw | rfl | hz
    · have := (scaleShift_lt_iff hc₁ hc₂).mpr (Or.inl hw); omega
    · exact ⟨rfl, by exact_mod_cast (by omega : (c₁ : ℤ) = c₂)⟩
    · have := (scaleShift_lt_iff hc₂ hc₁).mpr (Or.inl hz); omega
  · rintro ⟨rfl, rfl⟩; rfl

private lemma scaleShift_all_distinct_order {u v : ℤ} {D : ℕ} {i j : ℕ}
    (hi : i < D) (_hj : j < D) :
    (u < v → (D : ℤ) * u + i < (D : ℤ) * v + j) ∧
    (u = v → i ≠ j → (D : ℤ) * u + i ≠ (D : ℤ) * v + j) := by
  constructor
  · intro huv
    have : (D : ℤ) * u + (D : ℤ) ≤ (D : ℤ) * v := by nlinarith
    have hi_lt : (i : ℤ) < (D : ℤ) := by exact_mod_cast hi
    have hj_nn : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    linarith
  · intro huv hne; subst huv; intro hEq; apply hne; exact_mod_cast (by linarith : (i : ℤ) = j)

/-- Pull back a `KStatRep` along a variable substitution `v`. -/
def KStatRep.subst {n n' : ℕ} (r : KStatRep n') (v : Fin n' → SubstCoord n) : KStatRep n where
  left := r.left.map (fun L => L.subst v)
  right := r.right.map (fun R => R.subst v)

/-- Substitution preserves `KStatRep` term count. -/
lemma KStatRep.subst_termCount {n n' : ℕ} (r : KStatRep n') (v : Fin n' → SubstCoord n) :
    (r.subst v).termCount = r.termCount := by
  simp [KStatRep.subst, KStatRep.termCount]

/-- Substitution preserves computation of any subfunction `f x = g (evalSubst v x)`. -/
lemma KStatRep.subst_computes {n n' kl kr : ℕ} {r : KStatRep n'} {g : (Fin n' → Bool) → Bool}
    {f : (Fin n → Bool) → Bool} {v : Fin n' → SubstCoord n}
    (hr : r.Computes kl kr g) (hv : ∀ x, f x = g (evalSubst v x)) :
    (r.subst v).Computes kl kr f := by
  rcases hr with ⟨hkl1, hkl2, hkr1, hkr2, hspec⟩
  refine ⟨hkl1, by simpa [KStatRep.subst] using hkl2, hkr1, by simpa [KStatRep.subst] using hkr2,
    fun x => ?_⟩
  have hx := hspec (evalSubst v x)
  have hL : (r.subst v).left.map (fun L => L.eval x) = r.left.map (fun L => L.eval (evalSubst v x)) := by
    simp [KStatRep.subst, List.map_map, Function.comp_def, IntAffineForm.eval_subst]
  have hR : (r.subst v).right.map (fun R => R.eval x) = r.right.map (fun R => R.eval (evalSubst v x)) := by
    simp [KStatRep.subst, List.map_map, Function.comp_def, IntAffineForm.eval_subst]
  dsimp only at hx ⊢
  simp_rw [hL, hR, ← hv x] at hx ⊢
  exact hx

/-- Weight bound for substituted `KStatRep`. -/
lemma KStatRep.subst_weightBoundedBy {n n' : ℕ} {r : KStatRep n'} {W : ℤ}
    (v : Fin n' → SubstCoord n) (hr : r.WeightBoundedBy W) (hW : 0 ≤ W) :
    (r.subst v).WeightBoundedBy ((n' + 1 : ℤ) * W) := by
  intro L hL
  simp only [KStatRep.subst, List.mem_append, List.mem_map] at hL
  rcases hL with ⟨L₀, hL₀, rfl⟩ | ⟨R₀, hR₀, rfl⟩
  · exact IntAffineForm.subst_boundedBy v (hr L₀ (List.mem_append_left _ hL₀)) hW
  · exact IntAffineForm.subst_boundedBy v (hr R₀ (List.mem_append_right _ hR₀)) hW

private def tieBreakKStat {n : ℕ} (r : KStatRep n) : KStatRep n :=
  let D := r.termCount + 1
  { left := (List.finRange r.left.length).map (fun i => scaleShiftForm D i.val r.left[i])
    right := (List.finRange r.right.length).map
      (fun j => scaleShiftForm D (r.left.length + j.val : ℕ) r.right[j]) }

private lemma tieBreakKStat_lengths {n : ℕ} (r : KStatRep n) :
    (tieBreakKStat r).left.length = r.left.length ∧
    (tieBreakKStat r).right.length = r.right.length ∧
    (tieBreakKStat r).termCount = r.termCount := by
  simp [tieBreakKStat, KStatRep.termCount]

/-- Make any `KStatRep` pairwise strictly distinct on all inputs by scaling by `D = l₁ + l₂ + 1`
and adding unique shifts `0, ..., l₁ + l₂ - 1`, preserving `Computes kl kr f` and polynomial
weight bounds. -/
private lemma kstat_tie_break {n kl kr : ℕ} (r : KStatRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes kl kr f) :
    let m := r.termCount
    let D := m + 1
    let r' := tieBreakKStat r
    r'.termCount = m ∧
    (∀ W : ℤ, r.WeightBoundedBy W → r'.WeightBoundedBy ((D : ℤ) * W + (m : ℤ))) ∧
    r'.Computes kl kr f ∧
    (∀ x : Fin n → Bool, ((r'.left ++ r'.right).map (fun L => L.eval x)).Nodup) := by
  intro m D r'
  rcases hr with ⟨hkl1, hkl2, hkr1, hkr2, hspec⟩
  have hterm : r'.termCount = m := (tieBreakKStat_lengths r).2.2
  refine ⟨hterm, ?_, ?_, ?_⟩
  · intro W hW L hL
    have hsc : ∀ (c0 : ℕ) (L0 : IntAffineForm n), c0 ≤ m → L0 ∈ r.left ++ r.right →
        (scaleShiftForm (D : ℤ) (c0 : ℤ) L0).BoundedBy ((D : ℤ) * W + (m : ℤ)) := fun c0 L0 hc0 hmem =>
      (boundedBy_scaleShiftForm (D := D) (c := (c0 : ℤ)) (hW L0 hmem)).mono (by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact add_le_add le_rfl (Int.ofNat_le.mpr hc0))
    simp only [r', tieBreakKStat, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hL
    rcases hL with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hsc i.val _ (le_trans i.isLt.le (Nat.le_add_right _ _)) (List.mem_append_left _ (List.getElem_mem i.isLt))
    · exact hsc (r.left.length + j.val) _ (by have := j.isLt; dsimp [m, KStatRep.termCount]; omega)
        (List.mem_append_right _ (List.getElem_mem j.isLt))
  · refine ⟨hkl1, by simpa [r', tieBreakKStat] using hkl2, hkr1, by simpa [r', tieBreakKStat] using hkr2, fun x => ?_⟩
    have hx := hspec x
    let vL0 := kthStatInt (r.left.map (fun L => L.eval x)) kl hkl1 (by simp [hkl2])
    let vR0 := kthStatInt (r.right.map (fun R => R.eval x)) kr hkr1 (by simp [hkr2])
    have hside_rel : ∀ (xs : List (IntAffineForm n)) (off : ℕ), xs.length + off ≤ m → ∀ τ : ℤ,
        ((List.finRange xs.length).map (fun j =>
          (scaleShiftForm (D : ℤ) ((off + j.val : ℕ) : ℤ) xs[j]).eval x)).countP
            (fun z => decide (z < (D : ℤ) * τ)) =
          (xs.map (fun L => L.eval x)).countP (fun z => decide (z < τ)) := by
      intro xs off hoff τ
      have hfin : xs.map (fun L => L.eval x) = (List.finRange xs.length).map (fun j => xs[j].eval x) := by
        rw [List.ext_getElem_iff]; simp
      rw [hfin, List.countP_map, List.countP_map]; congr 1; ext j
      have hj : ((off + j.val : ℕ) : ℤ) < D := by
        exact_mod_cast (show off + j.val < D by have := j.isLt; dsimp [D]; omega)
      have hj0 : (0 : ℤ) ≤ ((off + j.val : ℕ) : ℤ) := Int.natCast_nonneg _
      simp only [Function.comp_def, eval_scaleShiftForm, decide_eq_decide]
      exact ⟨fun hlt => by by_contra hge; have := le_of_not_gt hge; nlinarith,
        fun hlt => by nlinarith [show xs[j].eval x + 1 ≤ τ from hlt]⟩
    have hL_rel : ∀ τ : ℤ,
        (r'.left.map (fun L => L.eval x)).countP (fun z => decide (z < (D : ℤ) * τ)) =
          (r.left.map (fun L => L.eval x)).countP (fun z => decide (z < τ)) := fun τ => by
      have hrl : r'.left.map (fun L => L.eval x) = (List.finRange r.left.length).map (fun j =>
          (scaleShiftForm (D : ℤ) ((0 + j.val : ℕ) : ℤ) r.left[j]).eval x) := by
        dsimp only [r', tieBreakKStat]; rw [List.map_map]
        exact List.map_congr_left fun j _ => by dsimp only [D, m, KStatRep.termCount]; rw [Nat.zero_add]; rfl
      rw [hrl]; exact hside_rel r.left 0 (by dsimp [m, KStatRep.termCount]; omega) τ
    have hR_rel : ∀ τ : ℤ,
        (r'.right.map (fun R => R.eval x)).countP (fun z => decide (z < (D : ℤ) * τ)) =
          (r.right.map (fun R => R.eval x)).countP (fun z => decide (z < τ)) := fun τ => by
      have hrr : r'.right.map (fun R => R.eval x) = (List.finRange r.right.length).map (fun j =>
          (scaleShiftForm (D : ℤ) ((r.left.length + j.val : ℕ) : ℤ) r.right[j]).eval x) := by
        dsimp only [r', tieBreakKStat]; rw [List.map_map]
        exact List.map_congr_left fun j _ => by dsimp only [D, m, KStatRep.termCount]; rfl
      rw [hrr]; exact hside_rel r.right r.left.length (by dsimp [m, KStatRep.termCount]; omega) τ
    have hk_bound : ∀ {k0 : ℕ} (ls ls' : List ℤ) (h1 : 1 ≤ k0) (h2 : k0 ≤ ls.length) (h2' : k0 ≤ ls'.length),
        (∀ τ : ℤ, ls'.countP (fun z => decide (z < (D : ℤ) * τ)) = ls.countP (fun z => decide (z < τ))) →
        (D : ℤ) * kthStatInt ls k0 h1 h2 ≤ kthStatInt ls' k0 h1 h2' ∧
        kthStatInt ls' k0 h1 h2' < (D : ℤ) * kthStatInt ls k0 h1 h2 + D := by
      intro k0 ls ls' h1 h2 h2' hcnt
      let v0 := kthStatInt ls k0 h1 h2
      have hcut := sorted_countP_lt_cutoff v0 (sortIntList ls) (sortIntList_pairwise ls)
      have hcut1 := sorted_countP_lt_cutoff (v0 + 1) (sortIntList ls) (sortIntList_pairwise ls)
      have hcut' := sorted_countP_lt_cutoff ((D : ℤ) * v0) (sortIntList ls') (sortIntList_pairwise ls')
      have hcut1' := sorted_countP_lt_cutoff ((D : ℤ) * (v0 + 1)) (sortIntList ls') (sortIntList_pairwise ls')
      rw [sortIntList_countP] at hcut hcut1 hcut' hcut1'
      have hlen1 : k0 - 1 < (sortIntList ls).length := by rw [sortIntList_length]; omega
      have hlen2 : k0 - 1 < (sortIntList ls').length := by rw [sortIntList_length]; omega
      have hcnt_lt : ls.countP (fun z => decide (z < v0)) ≤ k0 - 1 := by
        by_contra hgt
        have hlt := hcut.1 (k0 - 1) hlen1 (by omega)
        dsimp only [v0, kthStatInt] at hlt
        exact lt_irrefl _ hlt
      have hcnt_lt1 : k0 ≤ ls.countP (fun z => decide (z < v0 + 1)) := by
        by_contra hle
        have hge := hcut1.2 (k0 - 1) hlen1 (by omega)
        dsimp only [v0, kthStatInt] at hge
        omega
      exact ⟨by rw [← hcnt v0] at hcnt_lt; exact hcut'.2 (k0 - 1) hlen2 hcnt_lt,
        by rw [← hcnt (v0 + 1)] at hcnt_lt1
           have hlt1 := hcut1'.1 (k0 - 1) hlen2 (by omega)
           have heqD : (D : ℤ) * (v0 + 1) = (D : ℤ) * v0 + D := by ring
           change kthStatInt ls' k0 h1 h2' < (D : ℤ) * (v0 + 1) at hlt1
           linarith⟩
    have hbL := hk_bound (r.left.map (fun L => L.eval x)) (r'.left.map (fun L => L.eval x))
      hkl1 (by simp [hkl2]) (by simp [r', tieBreakKStat, hkl2]) hL_rel
    have hbR := hk_bound (r.right.map (fun R => R.eval x)) (r'.right.map (fun R => R.eval x))
      hkr1 (by simp [hkr2]) (by simp [r', tieBreakKStat, hkr2]) hR_rel
    rcases hx with ⟨hne0, hfx_eq⟩
    dsimp only [vL0, vR0] at hne0 hfx_eq ⊢
    rcases lt_trichotomy vL0 vR0 with hlt | heq | hgt
    · have hlt' : kthStatInt (r'.left.map (fun L => L.eval x)) kl hkl1 (by simp [r', tieBreakKStat, hkl2]) <
          kthStatInt (r'.right.map (fun R => R.eval x)) kr hkr1 (by simp [r', tieBreakKStat, hkr2]) := by
        nlinarith [hbL.2, hbR.1, show vL0 + 1 ≤ vR0 from hlt]
      dsimp only [vL0, vR0] at hlt
      simp only [hlt, decide_true] at hfx_eq
      exact ⟨hlt'.ne, by simp [hlt', hfx_eq]⟩
    · exact absurd heq hne0
    · have hgt' : kthStatInt (r'.right.map (fun R => R.eval x)) kr hkr1 (by simp [r', tieBreakKStat, hkr2]) <
          kthStatInt (r'.left.map (fun L => L.eval x)) kl hkl1 (by simp [r', tieBreakKStat, hkl2]) := by
        nlinarith [hbL.1, hbR.2, show vR0 + 1 ≤ vL0 from hgt]
      dsimp only [vL0, vR0] at hgt
      simp only [not_lt_of_gt hgt, decide_false] at hfx_eq
      exact ⟨hgt'.ne', by simp [not_lt_of_gt hgt', hfx_eq]⟩
  · intro x
    let rawVal (idx : Fin m) : ℤ :=
      if h : idx.val < r.left.length then r.left[idx.val].eval x
      else (r.right[idx.val - r.left.length]'(by
        have := idx.isLt; dsimp [m, KStatRep.termCount] at this; omega)).eval x
    let valsList := (List.finRange m).map (fun idx : Fin m => (D : ℤ) * rawVal idx + idx.val)
    have heq_list : (r'.left ++ r'.right).map (fun L => L.eval x) = valsList := by
      rw [List.ext_getElem_iff]
      constructor
      · simp [r', tieBreakKStat, valsList, m, KStatRep.termCount]
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_append, r', tieBreakKStat, List.length_map,
          List.length_finRange, List.getElem_finRange, Fin.cast_mk, valsList]
        split_ifs with hlt
        · simp only [rawVal, hlt, ↓reduceDIte, eval_scaleShiftForm, Fin.getElem_fin]
          dsimp [D, m, KStatRep.termCount]
        · have hge : r.left.length ≤ k := by simp at hlt; exact hlt
          have hadd : r.left.length + (k - r.left.length) = k := Nat.add_sub_of_le hge
          simp only [rawVal, hlt, ↓reduceDIte, eval_scaleShiftForm, Fin.getElem_fin, hadd, D]
          rfl
    rw [heq_list, List.nodup_iff_injective_getElem]
    intro i j hEq
    ext
    by_contra hne
    have hi_len : i.val < valsList.length := i.isLt
    have hj_len : j.val < valsList.length := j.isLt
    have hlen_v : valsList.length = m := by simp [valsList]
    have h1 := scaleShift_all_distinct_order (u := rawVal ⟨i.val, by omega⟩)
      (v := rawVal ⟨j.val, by omega⟩) (D := D) (i := i.val) (j := j.val) (by omega) (by omega)
    have h2 := scaleShift_all_distinct_order (u := rawVal ⟨j.val, by omega⟩)
      (v := rawVal ⟨i.val, by omega⟩) (D := D) (i := j.val) (j := i.val) (by omega) (by omega)
    have hval_eq : (D : ℤ) * rawVal ⟨i.val, by omega⟩ + i.val =
        (D : ℤ) * rawVal ⟨j.val, by omega⟩ + j.val := by
      simpa [valsList] using hEq
    rcases lt_trichotomy (rawVal ⟨i.val, by omega⟩) (rawVal ⟨j.val, by omega⟩) with hlt | heq | hgt
    · exact absurd hval_eq (h1.1 hlt).ne
    · exact h1.2 heq hne hval_eq
    · exact absurd hval_eq.symm (h2.1 hgt).ne

private lemma thm5_count_lt_hit {K M step a : ℕ} (hstep_pos : 1 ≤ step) (ha : a < K)
    (hs₀ : step * a < M) (hstep : ∀ j : Fin K, step * j.val < M) (z₀ w : ℤ) :
    (List.finRange K).countP (fun j : Fin K =>
      decide ((M : ℤ) * w + ((step * j.val : ℕ) : ℤ) <
        (M : ℤ) * z₀ + ((step * a : ℕ) : ℤ))) =
      if w < z₀ then K else if w = z₀ then a else 0 := by
  rw [countP_finRange_eq_card_filter]
  by_cases hlt : w < z₀
  · simp only [hlt, ↓reduceIte]
    have hsub : Finset.univ.filter (fun j : Fin K =>
        decide ((M : ℤ) * w + ((step * j.val : ℕ) : ℤ) <
          (M : ℤ) * z₀ + ((step * a : ℕ) : ℤ)) = true) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, iff_true]
      exact (scaleShift_lt_iff (hstep j) hs₀).mpr (Or.inl hlt)
    rw [hsub, Finset.card_univ, Fintype.card_fin]
  · by_cases heq : w = z₀
    · simp only [heq, lt_irrefl, ↓reduceIte]
      have heq_f : Finset.univ.filter (fun j : Fin K =>
          decide ((M : ℤ) * z₀ + ((step * j.val : ℕ) : ℤ) <
            (M : ℤ) * z₀ + ((step * a : ℕ) : ℤ)) = true) =
          Finset.univ.filter (fun j : Fin K => decide (j.val < a) = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        rw [scaleShift_lt_iff (hstep j) hs₀]
        simp only [lt_irrefl, true_and, false_or]
        exact ⟨fun h => Nat.lt_of_mul_lt_mul_left h,
          fun h => Nat.mul_lt_mul_of_pos_left h hstep_pos⟩
      rw [heq_f, ← countP_finRange_eq_card_filter, countP_finRange_lt a K ha.le]
    · simp only [hlt, heq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      simp only [decide_eq_true_eq]
      rw [scaleShift_lt_iff (hstep j) hs₀]
      simp [hlt, heq]

private lemma thm5_count_lt_ne {K M step s₀ : ℕ} (hs₀ : s₀ < M)
    (hstep : ∀ j : Fin K, step * j.val < M) {z₀ w : ℤ} (hne : w ≠ z₀) :
    (List.finRange K).countP (fun j : Fin K =>
      decide ((M : ℤ) * w + ((step * j.val : ℕ) : ℤ) < (M : ℤ) * z₀ + (s₀ : ℤ))) =
      if w < z₀ then K else 0 := by
  rw [countP_finRange_eq_card_filter]
  by_cases hlt : w < z₀
  · simp only [hlt, ↓reduceIte]
    have hsub : Finset.univ.filter (fun j : Fin K =>
        decide ((M : ℤ) * w + ((step * j.val : ℕ) : ℤ) < (M : ℤ) * z₀ + (s₀ : ℤ)) = true) =
        Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, iff_true]
      exact (scaleShift_lt_iff (hstep j) hs₀).mpr (Or.inl hlt)
    rw [hsub, Finset.card_univ, Fintype.card_fin]
  · simp only [hlt, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; simp only [decide_eq_true_eq]
    rw [scaleShift_lt_iff (hstep j) hs₀]
    simp [hlt, hne]

private lemma thm5_count_eq_hit {K M step a : ℕ} (hstep_pos : 1 ≤ step) (ha : a < K)
    (hs₀ : step * a < M) (hstep : ∀ j : Fin K, step * j.val < M) (z₀ w : ℤ) :
    (List.finRange K).countP (fun j : Fin K =>
      decide ((M : ℤ) * w + ((step * j.val : ℕ) : ℤ) =
        (M : ℤ) * z₀ + ((step * a : ℕ) : ℤ))) =
      if w = z₀ then 1 else 0 := by
  rw [countP_finRange_eq_card_filter]
  by_cases heq : w = z₀
  · simp only [heq, ↓reduceIte]
    have hsing : Finset.univ.filter (fun j : Fin K =>
        decide ((M : ℤ) * z₀ + ((step * j.val : ℕ) : ℤ) =
          (M : ℤ) * z₀ + ((step * a : ℕ) : ℤ)) = true) = {⟨a, ha⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, Fin.ext_iff]
      rw [scaleShift_eq_iff (hstep j) hs₀]
      simp only [true_and]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hstep_pos h, fun h => by rw [h]⟩
    rw [hsing, Finset.card_singleton]
  · simp only [heq, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; simp only [decide_eq_true_eq]
    rw [scaleShift_eq_iff (hstep j) hs₀]
    simp [heq]

private lemma thm5_count_eq_ne {K M step s₀ : ℕ} (hs₀ : s₀ < M)
    (hstep : ∀ j : Fin K, step * j.val < M) {z₀ w : ℤ} (hne : w ≠ z₀) :
    (List.finRange K).countP (fun j : Fin K =>
      decide ((M : ℤ) * w + ((step * j.val : ℕ) : ℤ) = (M : ℤ) * z₀ + (s₀ : ℤ))) = 0 := by
  rw [List.countP_eq_zero]
  intro j _; simp only [decide_eq_true_eq]
  rw [scaleShift_eq_iff (hstep j) hs₀]
  simp [hne]

private lemma thm5_forward {n kl kr W : ℕ} {f : (Fin n → Bool) → Bool}
    (r : KStatRep n) (hW : r.WeightBoundedBy (W : ℤ)) (hr : r.Computes kl kr f) :
    let m := r.termCount
    let W' := (m + 1) * W + m
    ∃ (rs : KStatSingleRep n) (k : ℕ),
      rs.termCount ≤ m * (m + 1) ∧
      rs.WeightBoundedBy ((m * (m + 1) : ℕ) * (W' : ℤ) + (m * (m + 1) : ℤ)) ∧
      rs.Computes k f := by
    intro m W'
    let D := m + 1
    let r' := tieBreakKStat r
    obtain ⟨hterm', hW', hr', hnodup⟩ := kstat_tie_break r f hr
    rcases hr' with ⟨hkl1, hkl2, hkr1, hkr2, hspec'⟩
    change kl ≤ r'.left.length at hkl2
    change kr ≤ r'.right.length at hkr2
    change ∀ x : Fin n → Bool, ((r'.left ++ r'.right).map (fun L => L.eval x)).Nodup at hnodup
    have hrl_eq : r'.left.length = r.left.length := (tieBreakKStat_lengths r).1
    have hrr_eq : r'.right.length = r.right.length := (tieBreakKStat_lengths r).2.1
    have hlen_sum : r'.left.length + r'.right.length = m := by
      rw [hrl_eq, hrr_eq]; rfl
    have hm_pos : 1 ≤ m := by rw [← hlen_sum]; omega
    let M : ℕ := m * (m + 1)
    let leftPairs : List (IntAffineForm n × Bool) :=
      r'.left.flatMap (fun L => (List.finRange m).map (fun j =>
        (scaleShiftForm M ((m + 1) * j.val : ℕ) L, decide (kl ≤ j.val))))
    let rightPairs : List (IntAffineForm n × Bool) :=
      r'.right.flatMap (fun R => (List.finRange (m + 1)).map (fun j =>
        (scaleShiftForm M (m * j.val : ℕ) R, decide (kl ≤ j.val))))
    let rs : KStatSingleRep n := { forms := leftPairs ++ rightPairs }
    let k_out : ℕ := (kl + kr - 1) * (m + 1) + 1
    have hlen_rs : rs.termCount = r'.left.length * m + r'.right.length * (m + 1) := by
      simp [rs, KStatSingleRep.termCount, leftPairs, rightPairs, List.length_flatMap,
        List.map_const', List.sum_replicate, smul_eq_mul]
    have hlen_le : rs.termCount ≤ m * (m + 1) := by
      rw [hlen_rs]
      calc r'.left.length * m + r'.right.length * (m + 1)
          ≤ r'.left.length * (m + 1) + r'.right.length * (m + 1) := by gcongr; omega
        _ = m * (m + 1) := by rw [← add_mul, hlen_sum]
    have hk_out_pos : 1 ≤ k_out := by dsimp [k_out]; omega
    have hk_out_le : k_out ≤ rs.termCount := by
      rw [hlen_rs]
      have h1 : kl + kr - 1 ≤ m - 1 := by rw [← hlen_sum]; omega
      have hr1 : 1 ≤ r'.right.length := le_trans hkr1 hkr2
      have hmul : (kl + kr - 1) * (m + 1) + 1 ≤ (m - 1) * (m + 1) + 1 := by gcongr
      have hlow : (m - 1) * (m + 1) + 1 ≤ r'.left.length * m + r'.right.length * (m + 1) := by
        zify [hm_pos]
        have hsum_z : (r'.left.length : ℤ) + r'.right.length = m := by exact_mod_cast hlen_sum
        have hr_z : (1 : ℤ) ≤ r'.right.length := by exact_mod_cast hr1
        nlinarith
      exact hmul.trans hlow
    have hW_rs : rs.WeightBoundedBy ((m * (m + 1) : ℕ) * (W' : ℤ) + (m * (m + 1) : ℤ)) := by
      have hW'1 := hW' (W : ℤ) hW
      have hbnd : ∀ (c0 : ℕ) (L0 : IntAffineForm n), c0 ≤ M → L0 ∈ r'.left ++ r'.right →
          (scaleShiftForm M (c0 : ℤ) L0).BoundedBy ((m * (m + 1) : ℕ) * (W' : ℤ) + (m * (m + 1) : ℤ)) :=
        fun c0 L0 hc0 hmem => by
          have hb := boundedBy_scaleShiftForm (D := M) (c := (c0 : ℤ)) (hW'1 L0 hmem)
          refine hb.mono (add_le_add ?_ (by
            rw [abs_of_nonneg (Int.natCast_nonneg c0)]; exact_mod_cast hc0))
          dsimp [M, W', m]; exact le_rfl
      intro p hp
      simp only [rs, leftPairs, rightPairs, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hp
      rcases hp with ⟨L, hL, j, rfl⟩ | ⟨R, hR, j, rfl⟩
      · exact hbnd ((m + 1) * j.val) L (by
          have := Nat.mul_lt_mul_of_pos_left j.isLt (Nat.succ_pos m); dsimp [M]; nlinarith)
          (List.mem_append_left _ hL)
      · exact hbnd (m * j.val) R (by
          have := Nat.mul_lt_mul_of_pos_left j.isLt hm_pos; dsimp [M]; omega)
          (List.mem_append_right _ hR)
    refine ⟨rs, k_out, hlen_le, hW_rs, hk_out_pos, hk_out_le, fun x => ?_⟩
    · have hx_nodup := hnodup x
      obtain ⟨_, hfx_eq⟩ := hspec' x
      let lL := r'.left.map (fun L => L.eval x)
      let lR := r'.right.map (fun R => R.eval x)
      let vL := kthStatInt lL kl hkl1 (by simp [lL, hkl2])
      let vR := kthStatInt lR kr hkr1 (by simp [lR, hkr2])
      let lAll := lL ++ lR
      have hkr_sum_pos : 1 ≤ kl + kr - 1 := by omega
      have hkr_sum_le : kl + kr ≤ lAll.length := by
        simp only [lAll, List.length_append, lL, lR, List.length_map]; omega
      let z₀ := kthStatInt lAll (kl + kr) (by omega) hkr_sum_le
      have hz₀_mem : z₀ ∈ lAll := (sortIntList_perm lAll).mem_iff.mp (List.getElem_mem _)
      rw [List.map_append] at hx_nodup
      have hL_nodup : lL.Nodup := (List.nodup_append.mp hx_nodup).1
      have hR_nodup : lR.Nodup := (List.nodup_append.mp hx_nodup).2.1
      have hLR_disj : ∀ z ∈ lL, z ∉ lR :=
        fun z hzl hzr => (List.nodup_append.mp hx_nodup).2.2 z hzl z hzr rfl
      let a : ℕ := lL.countP (fun z => decide (z < z₀))
      let b : ℕ := lR.countP (fun z => decide (z < z₀))
      have hab_sum : a + b = kl + kr - 1 := by
        have hcut := sorted_countP_lt_cutoff z₀ (sortIntList lAll) (sortIntList_pairwise lAll)
        have hlen_s : kl + kr - 1 < (sortIntList lAll).length := by rw [sortIntList_length]; omega
        have hinj := List.nodup_iff_injective_getElem.mp ((sortIntList_perm lAll).nodup_iff.mpr hx_nodup)
        have hle_cnt : (sortIntList lAll).countP (fun w => decide (w < z₀)) ≤ kl + kr - 1 := by
          by_contra hgt; exact lt_irrefl _ (hcut.1 (kl + kr - 1) hlen_s (by omega))
        have hge_cnt : kl + kr - 1 ≤ (sortIntList lAll).countP (fun w => decide (w < z₀)) := by
          by_contra hlt
          have hlt2 := hcut.2 (kl + kr - 2) (by omega) (by omega)
          have hmono := (List.pairwise_iff_getElem.mp (sortIntList_pairwise lAll))
            (kl + kr - 2) (kl + kr - 1) (by omega) hlen_s (by omega)
          have hne_z : (sortIntList lAll)[kl + kr - 2]'(by omega) ≠ z₀ := fun heq => by
            have := congrArg Fin.val (@hinj ⟨kl + kr - 2, by omega⟩ ⟨kl + kr - 1, hlen_s⟩ heq)
            dsimp at this; omega
          dsimp only [z₀, kthStatInt] at hlt2 hne_z; omega
        have htotal : lAll.countP (fun w => decide (w < z₀)) = a + b := by simp [lAll, a, b, List.countP_append]
        rw [sortIntList_countP, htotal] at hle_cnt hge_cnt; omega
      have ha_lt_m : a < m := by
        have := List.countP_le_length (p := fun z => decide (z < z₀)) (l := lL)
        have : 1 ≤ lR.length := by simp [lR]; omega
        have : lL.length + lR.length = m := by simp [lL, lR, hlen_sum]
        omega
      have ha_ge_kl_iff : kl ≤ a ↔ f x = true := by
        have hcutL := sorted_countP_lt_cutoff z₀ (sortIntList lL) (sortIntList_pairwise lL)
        have hcutR := sorted_countP_lt_cutoff z₀ (sortIntList lR) (sortIntList_pairwise lR)
        rw [sortIntList_countP] at hcutL hcutR
        have hlenL : kl - 1 < (sortIntList lL).length := by rw [sortIntList_length]; simp [lL]; omega
        have hlenR : kr - 1 < (sortIntList lR).length := by rw [sortIntList_length]; simp [lR]; omega
        change (∀ i hi, i < a → _) ∧ (∀ i hi, a ≤ i → _) at hcutL
        change (∀ i hi, i < b → _) ∧ (∀ i hi, b ≤ i → _) at hcutR
        rw [hfx_eq, decide_eq_true_eq]
        constructor
        · intro hkla
          have h1 : vL < z₀ := hcutL.1 (kl - 1) hlenL (by omega)
          have h2 : z₀ ≤ vR := hcutR.2 (kr - 1) hlenR (by omega)
          linarith
        · intro hvlt
          by_contra hnot
          have h1 : z₀ ≤ vL := hcutL.2 (kl - 1) hlenL (by omega)
          have h2 : vR < z₀ := hcutR.1 (kr - 1) hlenR (by omega)
          linarith
      have hstepL : ∀ j : Fin m, (m + 1) * j.val < M := fun j => by
        rw [Nat.mul_comm (m + 1) j.val]; exact Nat.mul_lt_mul_of_pos_right j.isLt (Nat.succ_pos m)
      have hstepR : ∀ j : Fin (m + 1), m * j.val < M := fun j => Nat.mul_lt_mul_of_pos_left j.isLt hm_pos
      have hcount_L : ∀ P : ℤ → Bool,
          leftPairs.countP (fun p => P (p.1.eval x)) =
            (r'.left.map (fun L => (List.finRange m).countP (fun j : Fin m =>
              P ((M : ℤ) * L.eval x + (((m + 1) * j.val : ℕ) : ℤ))))).sum := fun P => by
        simp [leftPairs, countP_flatMap, List.countP_map, Function.comp_def, eval_scaleShiftForm]
      have hcount_R : ∀ P : ℤ → Bool,
          rightPairs.countP (fun p => P (p.1.eval x)) =
            (r'.right.map (fun R => (List.finRange (m + 1)).countP (fun j : Fin (m + 1) =>
              P ((M : ℤ) * R.eval x + ((m * j.val : ℕ) : ℤ))))).sum := fun P => by
        simp [rightPairs, countP_flatMap, List.countP_map, Function.comp_def, eval_scaleShiftForm]
      have hlist_sum_split : ∀ (ls : List ℤ) (w_lt w_eq : ℕ), ls.Nodup →
          (ls.map (fun w => if w < z₀ then w_lt else if w = z₀ then w_eq else 0)).sum =
            ls.countP (fun w => decide (w < z₀)) * w_lt + (if z₀ ∈ ls then w_eq else 0) := by
        intro ls w_lt w_eq hnd; induction ls with
        | nil => simp
        | cons w tl ih =>
          obtain ⟨hw_notin, htl⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.sum_cons, ih htl, List.countP_cons]; simp only [List.mem_cons]
          rcases lt_trichotomy w z₀ with hlt | rfl | hgt
          · simp only [hlt, ↓reduceIte, decide_true, hlt.ne.symm, false_or]; split_ifs <;> ring
          · simp [hw_notin]; ring
          · simp [not_lt_of_gt hgt, hgt.ne', hgt.ne]
      have hbranch : ∀ (i₀ : Fin rs.forms.length) (s₀ : ℕ), s₀ < M →
          (rs.forms[i₀.val]).1.eval x = (M : ℤ) * z₀ + s₀ → (rs.forms[i₀.val]).2 = f x →
          (z₀ ∈ lL → s₀ = (m + 1) * a) → (z₀ ∈ lR → s₀ = m * a) →
          rs.forms.countP (fun p => decide (p.1.eval x < (rs.forms[i₀.val]).1.eval x)) = k_out - 1 ∧
          rs.forms.countP (fun p => decide (p.1.eval x = (rs.forms[i₀.val]).1.eval x)) = 1 := by
        intro i₀ s₀ hs₀ hval_i₀ _ hLhit hRhit
        have hmem_lr : z₀ ∈ lL ∨ z₀ ∈ lR := by simpa [lAll, List.mem_append] using hz₀_mem
        constructor
        · rw [show rs.forms.countP (fun p => decide (p.1.eval x < (rs.forms[i₀.val]).1.eval x)) =
              leftPairs.countP (fun p => decide (p.1.eval x < (M : ℤ) * z₀ + s₀)) +
              rightPairs.countP (fun p => decide (p.1.eval x < (M : ℤ) * z₀ + s₀)) from by
            simp only [rs, List.countP_append, hval_i₀],
            hcount_L (fun z => decide (z < (M : ℤ) * z₀ + s₀)),
            hcount_R (fun z => decide (z < (M : ℤ) * z₀ + s₀))]
          have hLmap : r'.left.map (fun L => (List.finRange m).countP (fun j : Fin m =>
              decide ((M : ℤ) * L.eval x + (((m + 1) * j.val : ℕ) : ℤ) < (M : ℤ) * z₀ + s₀))) =
              lL.map (fun w => if w < z₀ then m else if w = z₀ then a else 0) := by
            rw [show lL = r'.left.map (fun L => L.eval x) from rfl, List.map_map]
            exact List.map_congr_left fun L hL => by
              by_cases heq : L.eval x = z₀
              · rw [heq, hLhit (by simp [lL]; exact ⟨L, hL, heq⟩)]
                simpa [heq] using thm5_count_lt_hit (Nat.succ_pos m) ha_lt_m
                  (hLhit (by simp [lL]; exact ⟨L, hL, heq⟩) ▸ hs₀) hstepL z₀ z₀
              · simpa [heq] using thm5_count_lt_ne hs₀ hstepL heq
          have hRmap : r'.right.map (fun R => (List.finRange (m + 1)).countP (fun j : Fin (m + 1) =>
              decide ((M : ℤ) * R.eval x + ((m * j.val : ℕ) : ℤ) < (M : ℤ) * z₀ + s₀))) =
              lR.map (fun w => if w < z₀ then m + 1 else if w = z₀ then a else 0) := by
            rw [show lR = r'.right.map (fun R => R.eval x) from rfl, List.map_map]
            exact List.map_congr_left fun R hR => by
              by_cases heq : R.eval x = z₀
              · rw [heq, hRhit (by simp [lR]; exact ⟨R, hR, heq⟩)]
                simpa [heq] using thm5_count_lt_hit hm_pos (Nat.lt_succ_of_lt ha_lt_m)
                  (hRhit (by simp [lR]; exact ⟨R, hR, heq⟩) ▸ hs₀) hstepR z₀ z₀
              · simpa [heq] using thm5_count_lt_ne hs₀ hstepR heq
          rw [hLmap, hRmap, hlist_sum_split lL m a hL_nodup, hlist_sum_split lR (m + 1) a hR_nodup]
          rcases hmem_lr with hL | hR
          · simp only [hL, hLR_disj z₀ hL, ↓reduceIte, add_zero]
            change a * m + a + b * (m + 1) = k_out - 1; dsimp [k_out]
            calc a * m + a + b * (m + 1) = (a + b) * (m + 1) := by ring
              _ = (kl + kr - 1) * (m + 1) := by rw [hab_sum]
              _ = (kl + kr - 1) * (m + 1) + 1 - 1 := by omega
          · simp only [show z₀ ∉ lL from fun hL => hLR_disj z₀ hL hR, hR, ↓reduceIte, add_zero]
            change a * m + (b * (m + 1) + a) = k_out - 1; dsimp [k_out]
            calc a * m + (b * (m + 1) + a) = (a + b) * (m + 1) := by ring
              _ = (kl + kr - 1) * (m + 1) := by rw [hab_sum]
              _ = (kl + kr - 1) * (m + 1) + 1 - 1 := by omega
        · rw [show rs.forms.countP (fun p => decide (p.1.eval x = (rs.forms[i₀.val]).1.eval x)) =
              leftPairs.countP (fun p => decide (p.1.eval x = (M : ℤ) * z₀ + s₀)) +
              rightPairs.countP (fun p => decide (p.1.eval x = (M : ℤ) * z₀ + s₀)) from by
            simp only [rs, List.countP_append, hval_i₀],
            hcount_L (fun z => decide (z = (M : ℤ) * z₀ + s₀)),
            hcount_R (fun z => decide (z = (M : ℤ) * z₀ + s₀))]
          have hLmap : r'.left.map (fun L => (List.finRange m).countP (fun j : Fin m =>
              decide ((M : ℤ) * L.eval x + (((m + 1) * j.val : ℕ) : ℤ) = (M : ℤ) * z₀ + s₀))) =
              lL.map (fun w => if w < z₀ then 0 else if w = z₀ then 1 else 0) := by
            rw [show lL = r'.left.map (fun L => L.eval x) from rfl, List.map_map]
            exact List.map_congr_left fun L hL => by
              by_cases heq : L.eval x = z₀
              · rw [heq, hLhit (by simp [lL]; exact ⟨L, hL, heq⟩)]
                simpa [heq] using thm5_count_eq_hit (Nat.succ_pos m) ha_lt_m
                  (hLhit (by simp [lL]; exact ⟨L, hL, heq⟩) ▸ hs₀) hstepL z₀ z₀
              · dsimp only [Function.comp_def]; rw [thm5_count_eq_ne hs₀ hstepL heq]
                by_cases hlt : L.eval x < z₀ <;> simp [hlt, heq]
          have hRmap : r'.right.map (fun R => (List.finRange (m + 1)).countP (fun j : Fin (m + 1) =>
              decide ((M : ℤ) * R.eval x + ((m * j.val : ℕ) : ℤ) = (M : ℤ) * z₀ + s₀))) =
              lR.map (fun w => if w < z₀ then 0 else if w = z₀ then 1 else 0) := by
            rw [show lR = r'.right.map (fun R => R.eval x) from rfl, List.map_map]
            exact List.map_congr_left fun R hR => by
              by_cases heq : R.eval x = z₀
              · rw [heq, hRhit (by simp [lR]; exact ⟨R, hR, heq⟩)]
                simpa [heq] using thm5_count_eq_hit hm_pos (Nat.lt_succ_of_lt ha_lt_m)
                  (hRhit (by simp [lR]; exact ⟨R, hR, heq⟩) ▸ hs₀) hstepR z₀ z₀
              · dsimp only [Function.comp_def]; rw [thm5_count_eq_ne hs₀ hstepR heq]
                by_cases hlt : R.eval x < z₀ <;> simp [hlt, heq]
          rw [hLmap, hRmap, hlist_sum_split lL 0 1 hL_nodup, hlist_sum_split lR 0 1 hR_nodup]
          rcases hmem_lr with hL | hR
          · simp [hL, hLR_disj z₀ hL]
          · simp [hR, show z₀ ∉ lL from fun hL => hLR_disj z₀ hL hR]
      have h_go : ∀ (pr : IntAffineForm n × Bool) (s₀ : ℕ),
          pr ∈ rs.forms → pr.1.eval x = (M : ℤ) * z₀ + s₀ → pr.2 = decide (kl ≤ a) →
          s₀ < M → (z₀ ∈ lL → s₀ = (m + 1) * a) → (z₀ ∈ lR → s₀ = m * a) →
          ∃ i₀ : Fin rs.forms.length,
            rs.forms.countP (fun p => decide (p.1.eval x < (rs.forms[i₀.val]).1.eval x)) = k_out - 1 ∧
            rs.forms.countP (fun p => decide (p.1.eval x = (rs.forms[i₀.val]).1.eval x)) = 1 ∧
            (rs.forms[i₀.val]).2 = f x := fun pr s₀ hmem hev hpr2 hs₀ hLhit hRhit => by
        obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hmem
        have hlab_i : (rs.forms[(⟨i₀, hi₀_lt⟩ : Fin rs.forms.length)]).2 = f x := by
          rw [show (rs.forms[(⟨i₀, hi₀_lt⟩ : Fin rs.forms.length)]).2 = (rs.forms[i₀]).2 from rfl,
            hi₀_eq, hpr2, Bool.eq_iff_iff, decide_eq_true_eq]; exact ha_ge_kl_iff
        have hb := hbranch ⟨i₀, hi₀_lt⟩ s₀ hs₀ (by simp [hi₀_eq, hev]) hlab_i hLhit hRhit
        exact ⟨⟨i₀, hi₀_lt⟩, hb.1, hb.2, hlab_i⟩
      simp only [lAll, List.mem_append, lL, lR, List.mem_map] at hz₀_mem
      rcases hz₀_mem with ⟨L₀, hL₀, hL₀_eq⟩ | ⟨R₀, hR₀, hR₀_eq⟩
      · refine h_go (scaleShiftForm M ((m + 1) * a : ℕ) L₀, decide (kl ≤ a)) ((m + 1) * a) ?_
          (by simp [hL₀_eq]) rfl (hstepL ⟨a, ha_lt_m⟩) (fun _ => rfl)
          (fun hR => absurd hR (hLR_disj z₀ (by simp [lL]; exact ⟨L₀, hL₀, hL₀_eq⟩)))
        simp only [rs, leftPairs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact Or.inl ⟨L₀, hL₀, ⟨a, ha_lt_m⟩, rfl⟩
      · refine h_go (scaleShiftForm M (m * a : ℕ) R₀, decide (kl ≤ a)) (m * a) ?_
          (by simp [hR₀_eq]) rfl (hstepR ⟨a, Nat.lt_succ_of_lt ha_lt_m⟩)
          (fun hL => absurd (by simp [lR]; exact ⟨R₀, hR₀, hR₀_eq⟩) (hLR_disj z₀ hL)) (fun _ => rfl)
        simp only [rs, rightPairs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨R₀, hR₀, ⟨a, Nat.lt_succ_of_lt ha_lt_m⟩, rfl⟩

/-- Backward direction of `Theorem 5`: compiles `KStatSingleRep` into balanced `KStatRep`. -/
theorem thm5_backward_count_lt {p k : ℕ} (hk1 : 1 ≤ k) (vals : Fin p → ℤ)
    (hit : Fin p → Bool) (i₀ : Fin p)
    (hlt_cnt : (List.finRange p).countP (fun j => decide (vals j < vals i₀)) = k - 1)
    (heq_uniq : ∀ j : Fin p, vals j = vals i₀ → j = i₀) :
    let D := 2 * p
    let u_hi : ℤ := (D : ℤ) * vals i₀ + ((2 * i₀.val + 1 : ℕ) : ℤ)
    (List.finRange p).countP (fun j => decide ((D : ℤ) * vals j +
      ((if hit j then 2 * j.val else 2 * j.val + 1 : ℕ) : ℤ) < u_hi)) =
      if hit i₀ then k else k - 1 := by
  intro D u_hi
  have hi₀_lt : 2 * i₀.val + 1 < D := by have := i₀.isLt; dsimp [D]; omega
  have hsplit : (List.finRange p).countP (fun j => decide ((D : ℤ) * vals j +
      ((if hit j then 2 * j.val else 2 * j.val + 1 : ℕ) : ℤ) < u_hi)) =
      ((Finset.univ : Finset (Fin p)).filter (fun j =>
        decide (vals j < vals i₀ ∨ (j = i₀ ∧ hit i₀ = true)) = true)).card := by
    rw [countP_finRange_eq_card_filter]
    refine congrArg Finset.card (Finset.ext fun j => ?_)
    have hj_lt : 2 * j.val + 1 < D := by have := j.isLt; dsimp [D]; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rcases lt_trichotomy (vals j) (vals i₀) with hlt | heq | hgt
    · have h1 := (scaleShift_all_distinct_order (D := D) hj_lt hi₀_lt).1 hlt
      have h2 := (scaleShift_all_distinct_order (D := D) (by omega) hi₀_lt).1 hlt
      constructor
      · intro _; exact Or.inl hlt
      · intro _; cases hh : hit j <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          push_cast [u_hi] at * <;> linarith
    · have hj0 := heq_uniq j heq
      subst hj0
      dsimp [u_hi]
      cases hhit : hit j <;> (simp; try omega)
    · have h1 := (scaleShift_all_distinct_order (D := D) hi₀_lt (by omega)).1 hgt
      have h2 := (scaleShift_all_distinct_order (D := D) hi₀_lt hj_lt).1 hgt
      have hne : j ≠ i₀ := fun he => by subst he; exact hgt.ne rfl
      constructor
      · intro hbad
        exfalso
        cases hh : hit j <;>
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at hbad <;>
          push_cast [u_hi] at * <;> linarith
      · rintro (hlt | ⟨hji, _⟩)
        · exact absurd hlt (not_lt_of_gt hgt)
        · exact absurd hji hne
  rw [hsplit]
  have hlt_card : ((Finset.univ : Finset (Fin p)).filter
      (fun j : Fin p => decide (vals j < vals i₀) = true)).card = k - 1 := by
    rw [← hlt_cnt, countP_finRange_eq_card_filter]
  cases hhit : hit i₀
  · simp only [Bool.false_eq_true, and_false, or_false]; exact hlt_card
  · have hins : (Finset.univ.filter (fun j : Fin p =>
        decide (vals j < vals i₀ ∨ (j = i₀ ∧ true = true)) = true)) =
        insert i₀ (Finset.univ.filter (fun j : Fin p => decide (vals j < vals i₀) = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_insert]
      tauto
    rw [hins, Finset.card_insert_of_notMem (by simp), hlt_card]
    simp only [↓reduceIte]; omega

/-- Backward direction of `Theorem 5`: compiles `KStatSingleRep` into balanced `KStatRep`. -/
theorem thm5_backward {n k W : ℕ} {f : (Fin n → Bool) → Bool}
    (r : KStatSingleRep n) (hW : r.WeightBoundedBy (W : ℤ)) (hr : r.Computes k f) :
    let p := r.termCount
    ∃ (rk : KStatRep n),
      rk.termCount = 2 * p ∧
      rk.WeightBoundedBy ((2 * p : ℤ) * (W : ℤ) + (2 * p : ℤ)) ∧
      rk.Computes k k f := by
    intro p
    rcases hr with ⟨hk1, hk2, hspec⟩
    let D := 2 * r.forms.length
    let leftList : List (IntAffineForm n) :=
      (List.finRange r.forms.length).map (fun i =>
        let pr := r.forms[i]
        scaleShiftForm D (if pr.2 then (2 * i.val : ℕ) else (2 * i.val + 1 : ℕ)) pr.1)
    let rightList : List (IntAffineForm n) :=
      (List.finRange r.forms.length).map (fun i =>
        let pr := r.forms[i]
        scaleShiftForm D (if pr.2 then (2 * i.val + 1 : ℕ) else (2 * i.val : ℕ)) pr.1)
    let rk : KStatRep n := { left := leftList, right := rightList }
    refine ⟨rk, by simp [rk, KStatRep.termCount, leftList, rightList, p, KStatSingleRep.termCount]; ring,
      ?_, hk1, by simpa [rk, leftList] using hk2, hk1, by simpa [rk, rightList] using hk2, fun x => ?_⟩
    · intro L hL
      simp only [rk, leftList, rightList, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hL
      have hD : (D : ℤ) = 2 * (p : ℤ) := rfl
      rcases hL with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine (boundedBy_scaleShiftForm (D := D) (hW (r.forms[i]) (List.getElem_mem i.isLt))).mono ?_
        rw [abs_of_nonneg (by split_ifs <;> positivity), hD]
        exact add_le_add le_rfl (by
          have := i.isLt; change i.val < p at this; split_ifs <;> exact_mod_cast (by omega : _ ≤ 2 * p))
      · refine (boundedBy_scaleShiftForm (D := D) (hW (r.forms[i]) (List.getElem_mem i.isLt))).mono ?_
        rw [abs_of_nonneg (by split_ifs <;> positivity), hD]
        exact add_le_add le_rfl (by
          have := i.isLt; change i.val < p at this; split_ifs <;> exact_mod_cast (by omega : _ ≤ 2 * p))
    · obtain ⟨i₀, hcnt_lt, hcnt_eq, hlab⟩ := hspec x
      let vals : Fin r.forms.length → ℤ := fun j => (r.forms[j]).1.eval x
      let u_hi : ℤ := (D : ℤ) * vals i₀ + ((2 * i₀.val + 1 : ℕ) : ℤ)
      have hfin_r : r.forms = (List.finRange r.forms.length).map (fun j => r.forms[j]) := by
        rw [List.ext_getElem_iff]; simp
      have h_no_other_eq : ∀ j : Fin r.forms.length, vals j = vals i₀ → j = i₀ := fun j hj => by
        by_contra hne
        have hge2 : 2 ≤ r.forms.countP (fun pr => decide (pr.1.eval x = vals i₀)) := by
          rw [hfin_r, List.countP_map, countP_finRange_eq_card_filter, ← Finset.card_pair (Ne.symm hne)]
          refine Finset.card_le_card fun k hk => ?_
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true rfl⟩
          · rw [Finset.mem_singleton.mp hk']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hj⟩
        exact absurd (hge2.trans_eq (by simpa [vals] using hcnt_eq)) (by decide)
      have hcnt_lt' : (List.finRange r.forms.length).countP (fun j => decide (vals j < vals i₀)) = k - 1 := by
        have hm := congrArg (List.countP (fun pr : IntAffineForm n × Bool => decide (pr.1.eval x < vals i₀))) hfin_r
        rw [List.countP_map] at hm; exact hm.symm.trans hcnt_lt
      have hcnt_L_hi : (leftList.map (fun L => L.eval x)).countP (fun z => decide (z < u_hi)) =
          if f x then k else k - 1 := by
        have h1 := thm5_backward_count_lt hk1 vals (fun j => (r.forms[j]).2) i₀ hcnt_lt' h_no_other_eq
        have hfin : leftList.map (fun L => L.eval x) =
            (List.finRange r.forms.length).map (fun j => (D : ℤ) * vals j +
              ((if (r.forms[j]).2 then 2 * j.val else 2 * j.val + 1 : ℕ) : ℤ)) := by
          simp [leftList, vals, List.map_map, Function.comp_def, eval_scaleShiftForm]
        rw [hfin, List.countP_map]
        simpa only [Function.comp_def, hlab] using h1
      have hcnt_R_hi : (rightList.map (fun R => R.eval x)).countP (fun z => decide (z < u_hi)) =
          if f x then k - 1 else k := by
        have h1 := thm5_backward_count_lt hk1 vals (fun j => !(r.forms[j]).2) i₀ hcnt_lt' h_no_other_eq
        have hfin : rightList.map (fun R => R.eval x) =
            (List.finRange r.forms.length).map (fun j => (D : ℤ) * vals j +
              ((if !(r.forms[j]).2 then 2 * j.val else 2 * j.val + 1 : ℕ) : ℤ)) := by
          simp only [rightList, vals, List.map_map, Function.comp_def, eval_scaleShiftForm]
          refine List.map_congr_left (fun j _ => by cases (r.forms[j]).2 <;> rfl)
        rw [hfin, List.countP_map]
        have hnot : (!(r.forms[i₀]).2) = (!(f x)) := congrArg Bool.not hlab
        change (List.finRange r.forms.length).countP (fun j => decide ((D : ℤ) * vals j +
          ((if !(r.forms[j]).2 then 2 * j.val else 2 * j.val + 1 : ℕ) : ℤ) < u_hi)) = _
        rw [h1, hnot]; cases f x <;> rfl
      have hcutL_hi := sorted_countP_lt_cutoff u_hi (sortIntList (leftList.map (fun L => L.eval x)))
        (sortIntList_pairwise _)
      have hcutR_hi := sorted_countP_lt_cutoff u_hi (sortIntList (rightList.map (fun R => R.eval x)))
        (sortIntList_pairwise _)
      rw [sortIntList_countP, hcnt_L_hi] at hcutL_hi
      rw [sortIntList_countP, hcnt_R_hi] at hcutR_hi
      have hlenL : k - 1 < (sortIntList (leftList.map (fun L => L.eval x))).length := by
        rw [sortIntList_length]; simp [leftList]; omega
      have hlenR : k - 1 < (sortIntList (rightList.map (fun R => R.eval x))).length := by
        rw [sortIntList_length]; simp [rightList]; omega
      have hkL : k ≤ (rk.left.map (fun L => L.eval x)).length := by simp [rk, leftList]; omega
      have hkR : k ≤ (rk.right.map (fun R => R.eval x)).length := by simp [rk, rightList]; omega
      cases hfx : f x
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hcutL_hi hcutR_hi
        have hL_ge : u_hi ≤ (sortIntList (leftList.map (fun L => L.eval x)))[k - 1]'hlenL :=
          hcutL_hi.2 (k - 1) hlenL (le_rfl)
        have hR_lt : (sortIntList (rightList.map (fun R => R.eval x)))[k - 1]'hlenR < u_hi :=
          hcutR_hi.1 (k - 1) hlenR (by omega)
        change _ ≤ kthStatInt (rk.left.map (fun L => L.eval x)) k hk1 hkL at hL_ge
        change kthStatInt (rk.right.map (fun R => R.eval x)) k hk1 hkR < u_hi at hR_lt
        exact ⟨by linarith, by simp [not_lt_of_gt (lt_of_lt_of_le hR_lt hL_ge)]⟩
      · simp only [hfx, ↓reduceIte] at hcutL_hi hcutR_hi
        have hL_lt : (sortIntList (leftList.map (fun L => L.eval x)))[k - 1]'hlenL < u_hi :=
          hcutL_hi.1 (k - 1) hlenL (by omega)
        have hR_ge : u_hi ≤ (sortIntList (rightList.map (fun R => R.eval x)))[k - 1]'hlenR :=
          hcutR_hi.2 (k - 1) hlenR (le_rfl)
        change kthStatInt (rk.left.map (fun L => L.eval x)) k hk1 hkL < u_hi at hL_lt
        change u_hi ≤ kthStatInt (rk.right.map (fun R => R.eval x)) k hk1 hkR at hR_ge
        exact ⟨by linarith, by simp [lt_of_lt_of_le hL_lt hR_ge]⟩

/-- `Theorem 5` (`kSTAT = kSTAT_single`): two-sided `KStatRep` and single-list `KStatSingleRep`
are constructively equivalent up to polynomial size and weight factors. -/
theorem thm5_kstat_iff_kstat_single {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∀ {kl kr W : ℕ} (r : KStatRep n), r.WeightBoundedBy (W : ℤ) → r.Computes kl kr f →
      let m := r.termCount
      let W' := (m + 1) * W + m
      ∃ (rs : KStatSingleRep n) (k : ℕ),
        rs.termCount ≤ m * (m + 1) ∧
        rs.WeightBoundedBy ((m * (m + 1) : ℕ) * (W' : ℤ) + (m * (m + 1) : ℤ)) ∧
        rs.Computes k f) ∧
    (∀ {k W : ℕ} (r : KStatSingleRep n), r.WeightBoundedBy (W : ℤ) → r.Computes k f →
      let p := r.termCount
      ∃ (rk : KStatRep n),
        rk.termCount = 2 * p ∧
        rk.WeightBoundedBy ((2 * p : ℤ) * (W : ℤ) + (2 * p : ℤ)) ∧
        rk.Computes k k f) :=
  ⟨fun r hW hr => thm5_forward r hW hr, fun r hW hr => thm5_backward r hW hr⟩


/-! ## Section 2B: `Theorem 4` (`kNN_closure = kSTAT` and `kHNN_closure = kSTAT_poly`) -/

/-- Constant integral affine form `x ↦ c`. -/
def constIntForm (n : ℕ) (c : ℤ) : IntAffineForm n where
  weights := fun _ => 0
  const := c

/-- Constant affine form evaluates to `c` on every input. -/
@[simp] lemma eval_constIntForm (n : ℕ) (c : ℤ) (x : Fin n → Bool) :
    (constIntForm n c).eval x = c := by
  simp [constIntForm, IntAffineForm.eval]

/-- Weight bound `|c|` for constant integer affine form `constIntForm n c`. -/
lemma boundedBy_constIntForm (n : ℕ) (c : ℤ) : (constIntForm n c).BoundedBy |c| :=
  ⟨fun _ => by simp [constIntForm], le_rfl⟩

private lemma sortIntList_replicate_append (p : ℕ) (c : ℤ) (ls : List ℤ)
    (hle : ∀ z ∈ ls, c ≤ z) :
    sortIntList (List.replicate p c ++ ls) = List.replicate p c ++ sortIntList ls := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, sortIntList, ih]
    have hmem : ∀ z ∈ List.replicate p c ++ sortIntList ls, c ≤ z := by
      intro z hz; rw [List.mem_append, List.mem_replicate, (sortIntList_perm ls).mem_iff] at hz
      rcases hz with ⟨_, rfl⟩ | hz; exact le_rfl; exact hle z hz
    cases p with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      cases hs : sortIntList ls with
      | nil => simp [insertInt]
      | cons b tl =>
        have hcb : c ≤ b := hle b ((sortIntList_perm ls).mem_iff.mp (by rw [hs]; simp))
        simp [insertInt, hcb]
    | succ q => simp [List.replicate_succ, insertInt]

private lemma kthStatInt_replicate_min (p k : ℕ) (c : ℤ) (ls : List ℤ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ ls.length) (hle : ∀ z ∈ ls, c ≤ z) :
    kthStatInt (List.replicate p c ++ ls) (p + k) (by omega)
      (by simp [List.length_append, List.length_replicate]; omega) = kthStatInt ls k hk1 hk2 := by
  unfold kthStatInt
  have h1 := sortIntList_replicate_append p c ls hle
  have hlen : p + k - 1 = p + (k - 1) := by omega
  simp_rw [h1]
  have hlt : k - 1 < (sortIntList ls).length := by rw [sortIntList_length]; omega
  rw [show ((List.replicate p c ++ sortIntList ls)[p + k - 1]'_) =
      (List.replicate p c ++ sortIntList ls)[p + (k - 1)]'(by simp [hlt]) from by simp_rw [hlen],
    List.getElem_append_right (by simp)]
  simp

private lemma kthStatInt_eq_of_eq {ls₁ ls₂ : List ℤ} {k₁ k₂ : ℕ}
    (hls : ls₁ = ls₂) (hk : k₁ = k₂)
    (h1₁ : 1 ≤ k₁) (h2₁ : k₁ ≤ ls₁.length) (h1₂ : 1 ≤ k₂) (h2₂ : k₂ ≤ ls₂.length) :
    kthStatInt ls₁ k₁ h1₁ h2₁ = kthStatInt ls₂ k₂ h1₂ h2₂ := by
  subst hls hk; rfl

private lemma kstat_balance {n kl kr W : ℕ} {f : (Fin n → Bool) → Bool} (r : KStatRep n)
    (hW : r.WeightBoundedBy (W : ℤ)) (hr : r.Computes kl kr f) :
    let t := max kl kr
    let Wb := max (W : ℤ) ((W : ℤ) * ((n : ℤ) + 1) + 1)
    ∃ rb : KStatRep n, rb.termCount ≤ 2 * r.termCount ∧ rb.WeightBoundedBy Wb ∧ rb.Computes t t f := by
  intro t Wb
  rcases hr with ⟨hkl1, hkl2, hkr1, hkr2, hspec⟩
  let Cmin : ℤ := -((W : ℤ) * ((n : ℤ) + 1) + 1)
  let cForm := constIntForm n Cmin
  have hc_lt : ∀ L ∈ r.left ++ r.right, ∀ x : Fin n → Bool, Cmin < L.eval x := fun L hL x => by
    have h1 := (abs_le.mp (IntAffineForm.eval_abs_le (hW L hL) x)).1; dsimp [Cmin]; linarith
  have hc_bnd : cForm.BoundedBy Wb := (boundedBy_constIntForm n Cmin).mono (by
    have : Cmin < 0 := by dsimp [Cmin]; nlinarith [Int.natCast_nonneg W, Int.natCast_nonneg n]
    rw [abs_of_neg this]; exact le_trans (by dsimp [Cmin]; linarith) (le_max_right _ _))
  let padL := List.replicate (t - kl) cForm; let padR := List.replicate (t - kr) cForm
  let rb : KStatRep n := { left := padL ++ r.left, right := padR ++ r.right }
  refine ⟨rb, by simp [rb, KStatRep.termCount, padL, padR, t]; omega, fun L hL => ?_,
    by dsimp [t]; omega, by simp [rb, padL]; omega, by dsimp [t]; omega, by simp [rb, padR]; omega, fun x => ?_⟩
  · simp only [rb, List.mem_append, padL, padR, List.mem_replicate] at hL
    rcases hL with (⟨_, rfl⟩ | h1) | (⟨_, rfl⟩ | h2)
    · exact hc_bnd
    · exact (hW L (List.mem_append_left _ h1)).mono (le_max_left _ _)
    · exact hc_bnd
    · exact (hW L (List.mem_append_right _ h2)).mono (le_max_left _ _)
  · have hstatSide : ∀ (ls : List (IntAffineForm n)) (k0 : ℕ) (hk01 : 1 ≤ k0) (hk02 : k0 ≤ ls.length)
        (hle : ∀ L ∈ ls, Cmin < L.eval x) (hk_t : k0 ≤ t),
        kthStatInt ((List.replicate (t - k0) cForm ++ ls).map (fun L => L.eval x)) t
          (by dsimp [t]; omega) (by simp; omega) =
          kthStatInt (ls.map (fun L => L.eval x)) k0 hk01 (by simp [hk02]) := fun ls k0 hk01 hk02 hle hk_t =>
      (kthStatInt_eq_of_eq (by simp [cForm]) (by omega) _ _ _ _).trans
        (kthStatInt_replicate_min (t - k0) k0 Cmin _ hk01 (by simp [hk02]) (fun z hz => by
          simp only [List.mem_map] at hz; rcases hz with ⟨L, hL, rfl⟩; exact le_of_lt (hle L hL)))
    have hstatL := hstatSide r.left kl hkl1 hkl2 (fun L hL => hc_lt L (List.mem_append_left _ hL) x) (le_max_left _ _)
    have hstatR :=
      hstatSide r.right kr hkr1 hkr2 (fun R hR => hc_lt R (List.mem_append_right _ hR) x) (le_max_right _ _)
    have hx := hspec x; dsimp only; simp_rw [rb, padL, padR, hstatL, hstatR]; exact hx

private lemma kstat_of_sub_gap {n n' mL mR k : ℕ} (hk : 1 ≤ k) (v : Fin n' → SubstCoord n)
    (formsL : Fin mL → IntAffineForm n') (formsR : Fin mR → IntAffineForm n') (C_far : ℤ)
    (hfar : ∀ x : Fin n → Bool,
      (∀ i : Fin mL, (formsL i).eval (evalSubst v x) < C_far) ∧
      (∀ j : Fin mR, (formsR j).eval (evalSubst v x) < C_far))
    (f : (Fin n → Bool) → Bool)
    (hr : ∀ x : Fin n → Bool, ∃ A : Finset (Fin mL ⊕ Fin mR), A.card = k ∧
      (∀ a ∈ A, ∀ b ∉ A, Sum.elim (fun i => (formsL i).eval (evalSubst v x))
        (fun j => (formsR j).eval (evalSubst v x)) a <
        Sum.elim (fun i => (formsL i).eval (evalSubst v x))
          (fun j => (formsR j).eval (evalSubst v x)) b) ∧
      f x = decide (negCount A ≤ posCount A)) :
    let t := if k % 2 = 1 then (k + 1) / 2 else k / 2
    let kr_tgt := if k % 2 = 1 then t else t + 1
    let cForm := constIntForm n' C_far
    let Lforms := (List.finRange mL).map formsL ++ List.replicate (t - mL) cForm
    let Rforms := (List.finRange mR).map formsR ++ List.replicate (kr_tgt - mR) cForm
    let rk : KStatRep n := ({ left := Lforms, right := Rforms } : KStatRep n').subst v
    rk.termCount ≤ mL + mR + k + 1 ∧ rk.Computes t kr_tgt f ∧
    ∀ L ∈ rk.left ++ rk.right, ∃ L₀, L = L₀.subst v ∧
      ((∃ i, L₀ = formsL i) ∨ (∃ j, L₀ = formsR j) ∨ L₀ = cForm) := by
  intro t kr_tgt cForm Lforms Rforms rk
  have hterm : rk.termCount ≤ mL + mR + k + 1 := by
    rw [KStatRep.subst_termCount]
    have hlen_l : ({ left := Lforms, right := Rforms } : KStatRep n').termCount =
        (mL + (t - mL)) + (mR + (kr_tgt - mR)) := by simp [KStatRep.termCount, Lforms, Rforms]
    rw [hlen_l]; dsimp [t, kr_tgt]; split_ifs <;> omega
  have ht1 : 1 ≤ t := by dsimp [t]; split_ifs <;> omega
  have htL : t ≤ rk.left.length := by simp [rk, KStatRep.subst, Lforms]; omega
  have hkr1 : 1 ≤ kr_tgt := by dsimp [kr_tgt]; split_ifs <;> omega
  have htR : kr_tgt ≤ rk.right.length := by simp [rk, KStatRep.subst, Rforms]; omega
  refine ⟨hterm, ⟨ht1, htL, hkr1, htR, fun x => ?_⟩, fun L hL => ?_⟩
  · obtain ⟨A, hAcard, hAgap, hAval⟩ := hr x
    let valsA : Fin Lforms.length → ℤ := fun i => (Lforms[i].subst v).eval x
    let valsB : Fin Rforms.length → ℤ := fun j => (Rforms[j].subst v).eval x
    let embL : Fin mL → Fin Lforms.length := Fin.castLE (by simp [Lforms])
    let embR : Fin mR → Fin Rforms.length := Fin.castLE (by simp [Rforms])
    let emb : (Fin mL ⊕ Fin mR) ↪ (Fin Lforms.length ⊕ Fin Rforms.length) :=
      ⟨Sum.elim (fun i => Sum.inl (embL i)) (fun j => Sum.inr (embR j)), fun u₁ u₂ h => by
        rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
        · exact congrArg Sum.inl (Fin.ext (congrArg (Fin.val : Fin Lforms.length → ℕ) (Sum.inl.inj h)))
        · simp at h
        · simp at h
        · exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val : Fin Rforms.length → ℕ) (Sum.inr.inj h)))⟩
    let S' : Finset (Fin Lforms.length ⊕ Fin Rforms.length) := A.map emb
    have hval_emb : ∀ u : Fin mL ⊕ Fin mR, Sum.elim valsA valsB (emb u) =
        Sum.elim (fun i => (formsL i).eval (evalSubst v x))
          (fun j => (formsR j).eval (evalSubst v x)) u := fun u => by
      cases u with
      | inl i =>
        change valsA (embL i) = (formsL i).eval (evalSubst v x)
        dsimp only [valsA]; rw [IntAffineForm.eval_subst]
        have hmem : Lforms[embL i] = formsL i := by
          change Lforms[(embL i).val] = formsL i
          dsimp only [Lforms]; rw [List.getElem_append_left (by simp [embL]), List.getElem_map, List.getElem_finRange]
          exact congrArg formsL (Fin.ext rfl)
        rw [hmem]
      | inr j =>
        change valsB (embR j) = (formsR j).eval (evalSubst v x)
        dsimp only [valsB]; rw [IntAffineForm.eval_subst]
        have hmem : Rforms[embR j] = formsR j := by
          change Rforms[(embR j).val] = formsR j
          dsimp only [Rforms]; rw [List.getElem_append_left (by simp [embR]), List.getElem_map, List.getElem_finRange]
          exact congrArg formsR (Fin.ext rfl)
        rw [hmem]
    have hS'gap : ∀ a ∈ S', ∀ b ∉ S', Sum.elim valsA valsB a < Sum.elim valsA valsB b := by
      intro a ha b hb; simp only [S', Finset.mem_map] at ha; rcases ha with ⟨a₀, ha₀, rfl⟩
      rw [hval_emb a₀]
      rcases b with i | j
      · by_cases hi : i.val < mL
        · have heq : emb (Sum.inl ⟨i.val, hi⟩) = Sum.inl i := congrArg Sum.inl (Fin.ext rfl)
          rw [← heq, hval_emb]; exact hAgap a₀ ha₀ _ (fun h => hb (heq ▸ Finset.mem_map_of_mem _ h))
        · have heval : valsA i = C_far := by
            dsimp [valsA, Lforms]
            rw [List.getElem_append_right (by simp; omega), IntAffineForm.eval_subst]; simp [cForm]
          change Sum.elim _ _ a₀ < valsA i; rw [heval]; cases a₀ <;> [exact (hfar x).1 _; exact (hfar x).2 _]
      · by_cases hj : j.val < mR
        · have heq : emb (Sum.inr ⟨j.val, hj⟩) = Sum.inr j := congrArg Sum.inr (Fin.ext rfl)
          rw [← heq, hval_emb]; exact hAgap a₀ ha₀ _ (fun h => hb (heq ▸ Finset.mem_map_of_mem _ h))
        · have heval : valsB j = C_far := by
            dsimp [valsB, Rforms]
            rw [List.getElem_append_right (by simp; omega), IntAffineForm.eval_subst]; simp [cForm]
          change Sum.elim _ _ a₀ < valsB j; rw [heval]; cases a₀ <;> [exact (hfar x).1 _; exact (hfar x).2 _]
    have hstrict := lemma6_strict_of_gap valsA valsB S' hk (by simp [S', hAcard]) hS'gap
    have hlA : (List.finRange Lforms.length).map valsA = rk.left.map (fun L => L.eval x) := by
      rw [List.ext_getElem_iff]; simp [rk, KStatRep.subst, valsA]
    have hlB : (List.finRange Rforms.length).map valsB = rk.right.map (fun R => R.eval x) := by
      rw [List.ext_getElem_iff]; simp [rk, KStatRep.subst, valsB]
    have hside_cnt : ∀ flag : Bool,
        (S'.filter (fun s => idxIsPos s = flag)).card = (A.filter (fun u => idxIsPos u = flag)).card := fun flag => by
      have hsub : S'.filter (fun s => idxIsPos s = flag) = (A.filter (fun u => idxIsPos u = flag)).map emb := by
        ext s; simp only [S', Finset.mem_filter, Finset.mem_map]; constructor
        · rintro ⟨⟨u, hu, rfl⟩, h⟩; refine ⟨u, ⟨hu, ?_⟩, rfl⟩
          cases u <;> exact h
        · rintro ⟨u, ⟨hu, h⟩, rfl⟩; refine ⟨⟨u, hu, rfl⟩, ?_⟩
          cases u <;> exact h
      rw [hsub, Finset.card_map]
    rw [hAval, show posCount A = posCount S' from (hside_cnt true).symm,
      show negCount A = negCount S' from (hside_cnt false).symm]
    by_cases hpar : k % 2 = 1
    · have hres := hstrict.1 t (by dsimp [t]; simp [hpar]; omega) ht1
        (by simpa [hlA] using htL) (by simpa [hlB, kr_tgt, hpar] using htR)
      simp only [hlA, hlB] at hres; simpa [kr_tgt, hpar] using hres
    · have hres := hstrict.2 t (by dsimp [t]; simp [hpar]; omega) ht1
        (by simpa [hlA] using htL) (by simpa [hlB, kr_tgt, hpar] using htR)
      simp only [hlA, hlB] at hres; simpa [kr_tgt, hpar] using hres
  · simp only [rk, KStatRep.subst, Lforms, Rforms, List.mem_append, List.mem_map, List.mem_finRange,
      List.mem_replicate] at hL
    rcases hL with ⟨L₀, (⟨i, _, rfl⟩ | ⟨_, rfl⟩), rfl⟩ | ⟨R₀, (⟨j, _, rfl⟩ | ⟨_, rfl⟩), rfl⟩
    · exact ⟨_, rfl, Or.inl ⟨i, rfl⟩⟩
    · exact ⟨_, rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨_, rfl, Or.inr (Or.inl ⟨j, rfl⟩)⟩
    · exact ⟨_, rfl, Or.inr (Or.inr rfl)⟩

private lemma kstat_cutSet_props {n t : ℕ} (r : KStatRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes t t f)
    (hnodup : ∀ x : Fin n → Bool, ((r.left ++ r.right).map (fun L => L.eval x)).Nodup)
    (x : Fin n → Bool) :
    ∃ A₀ : Finset (Fin r.left.length ⊕ Fin r.right.length),
      A₀.card = 2 * t - 1 ∧
      (∀ a ∈ A₀, ∀ c ∉ A₀,
        (Sum.elim (fun i => r.left[i].eval x) (fun j => r.right[j].eval x)) a <
        (Sum.elim (fun i => r.left[i].eval x) (fun j => r.right[j].eval x)) c) ∧
      f x = decide (negCount A₀ ≤ posCount A₀) := by
  rcases hr with ⟨ht1, htL, _, htR, hspec⟩
  let allForms := r.left ++ r.right
  let s := sortIntList (allForms.map (fun L => L.eval x))
  have hnd_s : s.Nodup := (sortIntList_perm _).nodup_iff.mpr (hnodup x)
  have hlen_c : 2 * t - 1 < s.length := by
    rw [sortIntList_length, List.length_map]; simp only [allForms, List.length_append]; omega
  let cutVal : ℤ := s[2 * t - 1]'hlen_c
  let formAt : (Fin r.left.length ⊕ Fin r.right.length) → IntAffineForm n :=
    Sum.elim (fun i => r.left[i]) (fun j => r.right[j])
  let A₀ : Finset (Fin r.left.length ⊕ Fin r.right.length) :=
    Finset.univ.filter (fun u => (formAt u).eval x < cutVal)
  have hcnt_s : s.countP (fun z => decide (z < cutVal)) = 2 * t - 1 := by
    have hcut := sorted_countP_lt_cutoff cutVal s (sortIntList_pairwise _)
    have hinj := List.nodup_iff_injective_getElem.mp hnd_s
    have hle : s.countP (fun z => decide (z < cutVal)) ≤ 2 * t - 1 := by
      by_contra hgt; exact lt_irrefl _ (hcut.1 (2 * t - 1) hlen_c (by omega))
    have hge : 2 * t - 1 ≤ s.countP (fun z => decide (z < cutVal)) := by
      cases h2t : 2 * t - 1
      · exact Nat.zero_le _
      · rename_i k'; by_contra hlt
        have h1 := hcut.2 k' (by omega) (by omega)
        have hk'_ab : k' < 2 * t - 1 := by omega
        have hk'_len : k' < (sortIntList (allForms.map (fun L => L.eval x))).length :=
          lt_trans hk'_ab (by simpa [s] using hlen_c)
        have hmono := (List.pairwise_iff_getElem.mp (sortIntList_pairwise _))
          k' (2 * t - 1) hk'_len (by simpa [s] using hlen_c) hk'_ab
        have hneq : s[k']'(by omega) ≠ s[2 * t - 1]'hlen_c := fun heq => by
          have h_eq_nat : k' = 2 * t - 1 :=
            congrArg Fin.val (@hinj ⟨k', by omega⟩ ⟨2 * t - 1, hlen_c⟩ heq)
          omega
        have hlt_cut : s[k']'(by omega) ≤ s[2 * t - 1]'hlen_c := hmono
        have hge_cut : s[2 * t - 1]'hlen_c ≤ s[k']'(by omega) := by simpa [cutVal] using h1
        exact absurd (le_antisymm hlt_cut hge_cut) hneq
    omega
  have hcard_A : A₀.card = 2 * t - 1 := by
    have hfin : allForms.map (fun L => L.eval x) =
        ((List.finRange r.left.length).map (fun i => r.left[i].eval x)) ++
          ((List.finRange r.right.length).map (fun j => r.right[j].eval x)) := by
      simp only [allForms, List.map_append]; congr 1 <;> rw [List.ext_getElem_iff] <;> simp
    have hpart : A₀ =
        ((Finset.univ.filter (fun i : Fin r.left.length => r.left[i].eval x < cutVal)).map
          ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩) ∪
        ((Finset.univ.filter (fun j : Fin r.right.length => r.right[j].eval x < cutVal)).map
          ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩) := by
      ext u; cases u with
      | inl i =>
        simp only [A₀, formAt, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl,
          Finset.mem_union, Finset.mem_map]
        constructor
        · intro h; exact Or.inl ⟨i, h, rfl⟩
        · rintro (⟨i', hi', heq⟩ | ⟨j', _, heq⟩)
          · change Sum.inl i' = Sum.inl i at heq; cases heq; exact hi'
          · change Sum.inr j' = Sum.inl i at heq; cases heq
      | inr j =>
        simp only [A₀, formAt, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr,
          Finset.mem_union, Finset.mem_map]
        constructor
        · intro h; exact Or.inr ⟨j, h, rfl⟩
        · rintro (⟨i', _, heq⟩ | ⟨j', hj', heq⟩)
          · change Sum.inl i' = Sum.inr j at heq; cases heq
          · change Sum.inr j' = Sum.inr j at heq; cases heq; exact hj'
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun u hu hv => by
      simp only [Finset.mem_map] at hu hv
      rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, h⟩; cases h)),
      Finset.card_map, Finset.card_map]
    have h1 := congrArg (List.countP (fun z => decide (z < cutVal))) hfin
    rw [← sortIntList_countP (fun z => decide (z < cutVal)) (allForms.map (fun L => L.eval x)),
      List.countP_append, List.countP_map, List.countP_map] at h1
    simp only [Function.comp_def] at h1
    rw [countP_finRange_eq_card_filter, countP_finRange_eq_card_filter] at h1
    simp only [decide_eq_true_eq] at h1
    exact h1.symm.trans hcnt_s
  have hgap_A : ∀ a ∈ A₀, ∀ c ∉ A₀,
      (Sum.elim (fun i => r.left[i].eval x) (fun j => r.right[j].eval x)) a <
      (Sum.elim (fun i => r.left[i].eval x) (fun j => r.right[j].eval x)) c := fun a ha c hc => by
    simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
    cases a <;> cases c <;> simp [formAt] at ha hc ⊢ <;> omega
  have h6 := lemma6_order_stat (fun i => r.left[i].eval x) (fun j => r.right[j].eval x)
    A₀ (by omega) hcard_A hgap_A
  have hlL : (List.finRange r.left.length).map (fun i => r.left[i].eval x) =
      r.left.map (fun L => L.eval x) := by rw [List.ext_getElem_iff]; simp
  have hlR : (List.finRange r.right.length).map (fun j => r.right[j].eval x) =
      r.right.map (fun R => R.eval x) := by rw [List.ext_getElem_iff]; simp
  have hiff := h6.1 t (by omega) ht1 (by simp [htL]) (by simp [htR])
  simp only [hlL, hlR] at hiff
  refine ⟨A₀, hcard_A, hgap_A, ?_⟩
  rw [(hspec x).2, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact hiff.symm

/-- `Theorem 4` (`kNN_closure = kSTAT`): a Boolean function is a subfunction of a `KNNRep n'`
(`1 ≤ k`, `m` anchors) iff it has an `O(m)`-term `KStatRep n`; backward realization uses an
`(n + 1)`-dimensional tie-free rational `KNNRatRep (n + 1)` with common-denominator bound. -/
theorem thm4_kNN_closure_iff_kstat {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∀ {n' k : ℕ} (r : KNNRep n') (g : (Fin n' → Bool) → Bool),
        1 ≤ k → r.Computes k g → IsSubfunction f g →
        ∃ (rk : KStatRep n) (kl kr : ℕ), rk.termCount ≤ r.size + k + 1 ∧ rk.Computes kl kr f) ∧
    (∀ {kl kr W : ℕ} (r : KStatRep n), r.WeightBoundedBy (W : ℤ) → r.Computes kl kr f →
        let m := 2 * r.termCount
        let Wb := Int.toNat (max (W : ℤ) ((W : ℤ) * ((n : ℤ) + 1) + 1))
        let W' := (m + 1) * Wb + m
        let T₀ := n * (2 * W' + 1) ^ 2 + 4 * (2 * W' + 1)
        let T := 4 * T₀ + 4
        let d := 32 * (2 * T + 1)
        ∃ (rNN : KNNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
          rNN.size ≤ m ∧ rNN.HasCommonDenomBound (2 * d) (d * (2 * T + 1) + 1) ∧
          rNN.Computes (2 * max kl kr - 1) g ∧ IsSubfunction f g) := by
  classical
  constructor
  · intro n' k r g hk hr ⟨v, hv⟩
    let S : Finset ℝ :=
      (Finset.univ : Finset (Fin n' → Bool)).biUnion fun x =>
        (Finset.univ : Finset r.Idx).biUnion fun a =>
          (Finset.univ : Finset r.Idx).image fun b =>
            (realFormOfAnchor (r.anchor b)).eval x - (realFormOfAnchor (r.anchor a)).eval x
    let Spos := S.filter (fun z => 0 < z)
    obtain ⟨δ, hδpos, hδmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, 0 < z → δ ≤ z := by
      by_cases hne : Spos.Nonempty
      · exact ⟨Spos.min' hne, (Finset.mem_filter.mp (Finset.min'_mem Spos hne)).2,
          fun z hz hzp => Finset.min'_le Spos z (Finset.mem_filter.mpr ⟨hz, hzp⟩)⟩
      · exact ⟨1, zero_lt_one, fun z hz hzp => absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzp⟩⟩ hne⟩
    obtain ⟨D, hDgt⟩ := exists_nat_gt ((2 * ((n' : ℝ) + 1)) / δ)
    let D' := max D 1
    have hD'_delta : 2 * ((n' : ℝ) + 1) < (D' : ℝ) * δ := by
      have h1 : (2 * ((n' : ℝ) + 1)) / δ < (D' : ℝ) :=
        lt_of_lt_of_le hDgt (by dsimp [D']; exact_mod_cast le_max_left D 1)
      have h2 := mul_lt_mul_of_pos_right h1 hδpos; rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h2
    let formsL : Fin r.pos.length → IntAffineForm n' := fun i => roundAnchorForm D' (r.anchor (Sum.inl i))
    let formsR : Fin r.neg.length → IntAffineForm n' := fun j => roundAnchorForm D' (r.anchor (Sum.inr j))
    let maxForms := (Finset.univ : Finset (Fin n' → Bool)).biUnion fun x =>
      (Finset.univ : Finset r.Idx).image fun s => (roundAnchorForm D' (r.anchor s)).eval x
    let C_far : ℤ := if hne : maxForms.Nonempty then 1 + maxForms.max' hne else 1
    have hround_lt : ∀ {x : Fin n' → Bool} {a b : r.Idx},
        sqDist x (r.anchor a) < sqDist x (r.anchor b) →
        (roundAnchorForm D' (r.anchor a)).eval x < (roundAnchorForm D' (r.anchor b)).eval x := by
      intro x a b hlt
      have h1 := sqDist_eq_boolWeight_add_realForm x (r.anchor a)
      have h2 := sqDist_eq_boolWeight_add_realForm x (r.anchor b)
      change _ = _ + (realFormOfAnchor (r.anchor a)).eval x at h1
      change _ = _ + (realFormOfAnchor (r.anchor b)).eval x at h2
      have hgap := hδmin _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩⟩) (by linarith)
      have ha := roundAnchorForm_error D' (r.anchor a) x
      have hb := roundAnchorForm_error D' (r.anchor b) x
      exact_mod_cast (by nlinarith [ha.1, ha.2, hb.1, hb.2, hD'_delta, hgap] :
        ((roundAnchorForm D' (r.anchor a)).eval x : ℝ) < ((roundAnchorForm D' (r.anchor b)).eval x : ℝ))
    have hlt_cfar : ∀ (s : r.Idx) (y : Fin n' → Bool), (roundAnchorForm D' (r.anchor s)).eval y < C_far := fun s y => by
      have hm : (roundAnchorForm D' (r.anchor s)).eval y ∈ maxForms := by
        simp only [maxForms, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
        exact ⟨y, s, rfl⟩
      have hne : maxForms.Nonempty := ⟨_, hm⟩
      dsimp [C_far]; simp only [hne, ↓reduceDIte]; linarith [Finset.le_max' maxForms _ hm]
    have hsub := kstat_of_sub_gap hk v formsL formsR C_far
      (fun x => ⟨fun i => hlt_cfar (Sum.inl i) (evalSubst v x), fun j => hlt_cfar (Sum.inr j) (evalSubst v x)⟩) f
      (fun x => by
        obtain ⟨A, hAc, hAg, hAv⟩ := hr (evalSubst v x)
        refine ⟨A, hAc, fun a ha b hb => ?_, by rw [hv x, hAv]⟩
        have hlt := hround_lt (hAg a ha b hb)
        cases a <;> cases b <;> exact hlt)
    exact ⟨_, _, _, le_trans hsub.1 (by simp [KNNRep.size]), hsub.2.1⟩
  · intro kl kr W r hW hr m Wb W' T₀ T d
    obtain ⟨rb, hterm_b, hWb, hrb⟩ := kstat_balance r hW hr
    have hWb_nat : rb.WeightBoundedBy (Wb : ℤ) :=
      (Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg W) (le_max_left _ _))) ▸ hWb
    obtain ⟨hterm_t, hWt, hrt, hnodup⟩ := kstat_tie_break rb f hrb
    let r' := tieBreakKStat rb
    have hW' : r'.WeightBoundedBy (W' : ℤ) := fun L hL =>
      (hWt (Wb : ℤ) hWb_nat L hL).mono (by
        have hle : (rb.termCount : ℤ) ≤ m := by exact_mod_cast hterm_b
        push_cast [W']; nlinarith [Int.natCast_nonneg Wb])
    let posList := r'.left.map (nnAnchorQ n W' false)
    let negList := r'.right.map (nnAnchorQ n W' true)
    have hdisj : ∀ p ∈ posList, p ∉ negList := by
      intro p hp hq; simp only [posList, negList, List.mem_map] at hp hq
      rcases hp with ⟨L, hL, rfl⟩; rcases hq with ⟨R, hR, heq⟩
      have hnd := hnodup (allFalseVec n); rw [List.map_append] at hnd
      have hne := (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem hL) _ (List.mem_map_of_mem hR)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := nnAnchorQ_lt_of_eval_lt (hW' L (List.mem_append_left _ hL))
          (hW' R (List.mem_append_right _ hR)) false true (allFalseVec n) false hlt
        rw [heq] at h1; exact lt_irrefl _ h1
      · have h1 := nnAnchorQ_lt_of_eval_lt (hW' R (List.mem_append_right _ hR))
          (hW' L (List.mem_append_left _ hL)) true false (allFalseVec n) false hgt
        rw [heq] at h1; exact lt_irrefl _ h1
    let rep : KNNRatRep (n + 1) := ⟨posList, negList, hdisj⟩
    have h1 : r'.left.length = posList.length := by simp [posList]
    have h2 : r'.right.length = negList.length := by simp [negList]
    let eIdx : (Fin r'.left.length ⊕ Fin r'.right.length) ≃ rep.Idx :=
      Equiv.sumCongr (Fin.castOrderIso h1).toEquiv (Fin.castOrderIso h2).toEquiv
    let g : (Fin (n + 1) → Bool) → Bool := fun y =>
      decide (negCount (Classical.choose (kstat_cutSet_props r' f hrt hnodup (Fin.init y))) ≤
        posCount (Classical.choose (kstat_cutSet_props r' f hrt hnodup (Fin.init y))))
    have hrep_sz : rep.size ≤ m := by
      have hr'_len : r'.left.length + r'.right.length ≤ m := by
        dsimp [m]; simpa [KStatRep.termCount] using hterm_t.trans_le hterm_b
      simpa [rep, KNNRatRep.size, posList, negList] using hr'_len
    refine ⟨rep, g, hrep_sz,
      ⟨by dsimp [d]; positivity, fun p hp i => ?_⟩, fun y => ?_, ⟨appendFalseSubst n, fun x => ?_⟩⟩
    · simp only [rep, posList, negList, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨L, hL, rfl⟩ | ⟨R, hR, rfl⟩
      · exact nnAnchorQ_denom_bound (hW' L (List.mem_append_left _ hL)) false i
      · exact nnAnchorQ_denom_bound (hW' R (List.mem_append_right _ hR)) true i
    · have hy_split : ∃ (x : Fin n → Bool) (b : Bool), y = Fin.snoc x b :=
        ⟨Fin.init y, y (Fin.last n), (Fin.snoc_init_self y).symm⟩
      rcases hy_split with ⟨x, b, rfl⟩
      let A₀ := Classical.choose (kstat_cutSet_props r' f hrt hnodup x)
      obtain ⟨hcard_A, hgap_A, _⟩ := Classical.choose_spec (kstat_cutSet_props r' f hrt hnodup x)
      refine ⟨A₀.map eIdx.toEmbedding, by rw [Finset.card_map]; exact hcard_A, ?_, ?_⟩
      · intro a ha c hc
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at ha hc
        rcases ha with ⟨a₀, ha₀, rfl⟩
        have hc₀ : eIdx.symm c ∉ A₀ := fun h => hc ⟨eIdx.symm c, h, eIdx.apply_symm_apply c⟩
        have hlt := hgap_A a₀ ha₀ (eIdx.symm c) hc₀
        rw [← eIdx.apply_symm_apply c]
        let ancForm : Fin r'.left.length ⊕ Fin r'.right.length → Bool × IntAffineForm n :=
          fun | Sum.inl i => (false, r'.left[i]) | Sum.inr j => (true, r'.right[j])
        have hanc_eq : ∀ u, rep.anchor (eIdx u) = nnAnchorQ n W' (ancForm u).1 (ancForm u).2 := by
          rintro (i | j)
          · exact map_getElem_fin (nnAnchorQ n W' false) r'.left (Fin.cast h1 i) i rfl
          · exact map_getElem_fin (nnAnchorQ n W' true) r'.right (Fin.cast h2 j) j rfl
        have hanc_b : ∀ u, (ancForm u).2 ∈ r'.left ++ r'.right := by
          rintro (i | j) <;> simp [ancForm, List.getElem_mem]
        rw [hanc_eq a₀, hanc_eq (eIdx.symm c)]
        have hev_anc : ∀ u, Sum.elim (fun i => r'.left[i].eval x) (fun j => r'.right[j].eval x) u =
            (ancForm u).2.eval x := by rintro (i | j) <;> rfl
        have hlt' : (ancForm a₀).2.eval x < (ancForm (eIdx.symm c)).2.eval x := by
          rw [← hev_anc a₀, ← hev_anc (eIdx.symm c)]; exact hlt
        exact nnAnchorQ_lt_of_eval_lt (hW' _ (hanc_b a₀)) (hW' _ (hanc_b (eIdx.symm c)))
          (ancForm a₀).1 (ancForm (eIdx.symm c)).1 x b hlt'
      · simp only [g, Fin.init_snoc]; obtain ⟨hp, hn⟩ := map_posCount_negCount h1 h2 A₀; rw [← hp, ← hn]
    · rw [evalSubst_appendFalse]; simp only [g, Fin.init_snoc]
      exact (Classical.choose_spec (kstat_cutSet_props r' f hrt hnodup x)).2.2

/-- On-manifold `kHNN` subfunction predicate (`evalSubst v x` avoids same-side Hamming parity ties
that unweighted Boolean hypercubes cannot eliminate globally off-manifold when `|P| ≥ 3`). -/
def KHNNRep.ComputesOnSub {n n' : ℕ} (r : KHNNRep n') (k : ℕ) (v : Fin n' → SubstCoord n)
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    ∃ A : Finset r.Idx,
      A.card = k ∧
      (∀ a ∈ A, ∀ b ∉ A,
        hammingDist (evalSubst v x) (r.anchor a) < hammingDist (evalSubst v x) (r.anchor b)) ∧
      f x = decide (negCount A ≤ posCount A)

/-- `KHNNRep.Computes` with `IsSubfunction` immediately implies `KHNNRep.ComputesOnSub`. -/
lemma KHNNRep.computesOnSub_of_computes {n n' k : ℕ} {r : KHNNRep n'}
    {g : (Fin n' → Bool) → Bool} {f : (Fin n → Bool) → Bool}
    (hr : r.Computes k g) {v : Fin n' → SubstCoord n}
    (hv : ∀ x, f x = g (evalSubst v x)) :
    r.ComputesOnSub k v f := fun x => by rw [hv x]; exact hr (evalSubst v x)

/-- `Theorem 4` (`kHNN_closure = kSTAT_poly`): polynomial-weight equivalence between `KHNNRep`
subfunctions (`KHNNRep.Computes` / `KHNNRep.ComputesOnSub`) and `KStatRep n` with polynomial weights. -/
theorem thm4_kHNN_closure_poly_iff_kstat {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∀ {n' k : ℕ} (r : KHNNRep n') (v : Fin n' → SubstCoord n),
        1 ≤ k → r.ComputesOnSub k v f →
        ∃ (rk : KStatRep n) (kl kr : ℕ),
          rk.termCount ≤ r.size + k + 1 ∧ rk.WeightBoundedBy (((n' : ℤ) + 1) ^ 2) ∧
          rk.Computes kl kr f) ∧
    (∀ {kl kr W : ℕ} (r : KStatRep n), r.WeightBoundedBy (W : ℤ) → r.Computes kl kr f →
        let m := 2 * r.termCount
        let Wb := Int.toNat (max (W : ℤ) ((W : ℤ) * ((n : ℤ) + 1) + 1))
        let W' := (m + 1) * Wb + m
        let dim := 6 * n * W' + 4 * W' + 1
        ∃ (rHNN : KHNNRep dim) (v : Fin dim → SubstCoord n),
          rHNN.size ≤ m ∧ rHNN.ComputesOnSub (2 * max kl kr - 1) v f) := by
  constructor
  · intro n' k r v hk hr
    let formsL : Fin r.pos.length → IntAffineForm n' := fun i => hnnFormOfIdx r (Sum.inl i)
    let formsR : Fin r.neg.length → IntAffineForm n' := fun j => hnnFormOfIdx r (Sum.inr j)
    have hh_bnd : ∀ (s : r.Idx) (x : Fin n → Bool), (hnnFormOfIdx r s).eval (evalSubst v x) < (n' : ℤ) + 1 :=
      fun s x => by
        rw [hnnFormOfIdx_eval]; exact_mod_cast Nat.lt_succ_of_le (by
          unfold hammingDist
          calc ∑ _k : Fin n', _ ≤ ∑ _k : Fin n', 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
            _ = n' := by simp)
    have hsub := kstat_of_sub_gap hk v formsL formsR (n' + 1 : ℤ)
      (fun x => ⟨fun i => hh_bnd (Sum.inl i) x, fun j => hh_bnd (Sum.inr j) x⟩) f (fun x => by
      obtain ⟨A, hAc, hAg, hAv⟩ := hr x
      refine ⟨A, hAc, fun a ha b hb => ?_, hAv⟩
      have hlt : (hammingDist (evalSubst v x) (r.anchor a) : ℤ) <
          (hammingDist (evalSubst v x) (r.anchor b) : ℤ) := by exact_mod_cast hAg a ha b hb
      cases a <;> cases b <;> dsimp [formsL, formsR, Sum.elim] <;>
        simp_rw [hnnFormOfIdx_eval] <;> exact hlt)
    have hidx : ∀ s : r.Idx, (hnnFormOfIdx r s).BoundedBy ((n' : ℤ) + 1) := fun s =>
      ⟨fun i => by have h1 : (1 : ℤ) ≤ (n' : ℤ) + 1 := by linarith [Int.natCast_nonneg n']
                   cases hb : r.anchor s i <;> simp [hnnFormOfIdx, hb, h1], by
        simp only [hnnFormOfIdx]; rw [abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast le_trans (hammingWeight_le_dim (r.anchor s)) (Nat.le_succ _)⟩
    refine ⟨_, _, _, le_trans hsub.1 (by simp [KHNNRep.size]), fun L hL => ?_, hsub.2.1⟩
    have hpow : (((n' : ℤ) + 1) * ((n' : ℤ) + 1)) = ((n' : ℤ) + 1) ^ 2 := by ring
    have hc : (constIntForm n' (n' + 1 : ℤ)).BoundedBy ((n' : ℤ) + 1) :=
      (boundedBy_constIntForm n' (n' + 1 : ℤ)).mono (by rw [abs_of_nonneg (by positivity)])
    rcases hsub.2.2 L hL with ⟨L₀, rfl, (⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl)⟩
    · exact (IntAffineForm.subst_boundedBy v (hidx (Sum.inl i)) (by positivity)).mono (le_of_eq hpow)
    · exact (IntAffineForm.subst_boundedBy v (hidx (Sum.inr j)) (by positivity)).mono (le_of_eq hpow)
    · exact (IntAffineForm.subst_boundedBy v hc (by positivity)).mono (le_of_eq hpow)
  · intro kl kr W r hW hr m Wb W' dim
    obtain ⟨rb, hterm_b, hWb, hrb⟩ := kstat_balance r hW hr
    have hWb_nat : rb.WeightBoundedBy (Wb : ℤ) :=
      (Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg W) (le_max_left _ _))) ▸ hWb
    obtain ⟨hterm_t, hWt, hrt, hnodup⟩ := kstat_tie_break rb f hrb
    let r' := tieBreakKStat rb
    have hW' : r'.WeightBoundedBy (W' : ℤ) := fun L hL =>
      (hWt (Wb : ℤ) hWb_nat L hL).mono (by
        have hle : (rb.termCount : ℤ) ≤ m := by exact_mod_cast hterm_b
        push_cast [W']; nlinarith [Int.natCast_nonneg Wb])
    let posList := r'.left.map (hnnAnchorH n W' false)
    let negList := r'.right.map (hnnAnchorH n W' true)
    have hdisj : ∀ p ∈ posList, p ∉ negList := by
      intro p hp hq; simp only [posList, negList, List.mem_map] at hp hq
      rcases hp with ⟨L, hL, rfl⟩; rcases hq with ⟨R, hR, heq⟩
      have hp := hnnAnchorH_parity_diff (hW' L (List.mem_append_left _ hL))
        (hW' R (List.mem_append_right _ hR))
      rw [heq] at hp; exact hp rfl
    let rHNN : KHNNRep dim := ⟨posList, negList, hdisj⟩
    have h1 : r'.left.length = posList.length := by simp [posList]
    have h2 : r'.right.length = negList.length := by simp [negList]
    let eIdx : (Fin r'.left.length ⊕ Fin r'.right.length) ≃ rHNN.Idx :=
      Equiv.sumCongr (Fin.castOrderIso h1).toEquiv (Fin.castOrderIso h2).toEquiv
    have hrhnn_sz : rHNN.size ≤ m := by
      have hr'_len : r'.left.length + r'.right.length ≤ m := by
        dsimp [m]; simpa [KStatRep.termCount] using hterm_t.trans_le hterm_b
      simpa [rHNN, KHNNRep.size, posList, negList] using hr'_len
    refine ⟨rHNN, hnnSubstCoord n W', hrhnn_sz, fun x => ?_⟩
    obtain ⟨A₀, hcard_A, hgap_A, hfx⟩ := kstat_cutSet_props r' f hrt hnodup x
    refine ⟨A₀.map eIdx.toEmbedding, by rw [Finset.card_map]; exact hcard_A, ?_, ?_⟩
    · intro a ha c hc
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at ha hc
      rcases ha with ⟨a₀, ha₀, rfl⟩
      have hc₀ : eIdx.symm c ∉ A₀ := fun h => hc ⟨eIdx.symm c, h, eIdx.apply_symm_apply c⟩
      have hlt := hgap_A a₀ ha₀ (eIdx.symm c) hc₀
      rw [← eIdx.apply_symm_apply c]
      let ancForm : Fin r'.left.length ⊕ Fin r'.right.length → Bool × IntAffineForm n :=
        fun | Sum.inl i => (false, r'.left[i]) | Sum.inr j => (true, r'.right[j])
      have hanc_eq : ∀ u, rHNN.anchor (eIdx u) = hnnAnchorH n W' (ancForm u).1 (ancForm u).2 := by
        rintro (i | j)
        · exact map_getElem_fin (hnnAnchorH n W' false) r'.left (Fin.cast h1 i) i rfl
        · exact map_getElem_fin (hnnAnchorH n W' true) r'.right (Fin.cast h2 j) j rfl
      have hanc_b : ∀ u, (ancForm u).2 ∈ r'.left ++ r'.right := by
        rintro (i | j) <;> simp [ancForm, List.getElem_mem]
      rw [hanc_eq a₀, hanc_eq (eIdx.symm c)]
      have hd1 := hnnAnchorH_dist_eval (hW' _ (hanc_b a₀)) (ancForm a₀).1 x
      have hd2 := hnnAnchorH_dist_eval (hW' _ (hanc_b (eIdx.symm c))) (ancForm (eIdx.symm c)).1 x
      have htie : tieBreakCoeff (ancForm a₀).1 ((ancForm a₀).2.eval x) <
          tieBreakCoeff (ancForm (eIdx.symm c)).1 ((ancForm (eIdx.symm c)).2.eval x) := by
        have hlt' : (ancForm a₀).2.eval x < (ancForm (eIdx.symm c)).2.eval x := by
          cases a₀ <;> cases hcs : eIdx.symm c <;> simp only [ancForm] <;> simpa [hcs] using hlt
        unfold tieBreakCoeff; cases (ancForm a₀).1 <;> cases (ancForm (eIdx.symm c)).1 <;> omega
      exact_mod_cast (by linarith :
        (hammingDist (evalSubst (hnnSubstCoord n W') x)
          (hnnAnchorH n W' (ancForm a₀).1 (ancForm a₀).2) : ℤ) <
        (hammingDist (evalSubst (hnnSubstCoord n W') x)
          (hnnAnchorH n W' (ancForm (eIdx.symm c)).1 (ancForm (eIdx.symm c)).2) : ℤ))
    · rw [hfx]; obtain ⟨hp, hn⟩ := map_posCount_negCount h1 h2 A₀; rw [← hp, ← hn]



end PNP.DPR24KNearestNeighborsAndOrderStats
