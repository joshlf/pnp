/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MVS25UCFGModelAndParseSplitCore

/-!
# Mengel-Vinall-Smeeth (2025) Set Perspective, Block Parity Discrepancy, and Theorem 17

This module formalizes Section 4.1 and Section 4.2 of Stefan Mengel and Harry Vinall-Smeeth,
*A Lower Bound on Unambiguous Context Free Grammars via Communication Complexity* (PODS 2025,
`arXiv:2412.03199`, `doi:10.1145/3725225`), purely via finite `Finset` counting and integer
Cauchy-Schwarz inequalities (purely discrete integer algebra, no continuous analysis):

1. **Set Perspective and Lemma 15 (`Section 1`):**
   - Bijection `wordToSet` / `setToWord` between length-`(2 * n)` binary words and subsets of
     `Fin (2 * n)`, identifying `mvsLang n` with `mvsSetLang n`.
   - Ordered partitions (`IsOrderedPartition`), balanced partitions (`IsBalancedPartition`),
     ordered set rectangles (`IsSetRect`), and exact translation of balanced word rectangles and
     disjoint covers (`lemma15_wordRect_to_setRect`, `wordCover_to_setCover`).
2. **Block Space `L_set`, Parity Partition `(A, B)`, and Lemma 18 (`Section 2`):**
   - For `n = 4 * m`, constructs `blockSpace m`, `setA m` (odd intersection count), and `setB m`
     (even intersection count) via pairs `(f, g) : (Fin m -> Fin 4) x (Fin m -> Fin 4)`.
   - Proves `lemma18_part1` (`|blockSpace m| = 2^(4 * m)`), `|setB m \ mvsSetLang (4 * m)| = 12^m`,
     `|setB m| - |setA m| = 8^m`, exact discrepancy `|A cap L_n| - |B cap L_n| = 12^m - 8^m`, and
     the audited `m >= 4` threshold `2^(7 * m) < (12^m - 8^m)^2` (`[MVS25-E2]`), plus explicit
     negative controls for `m in {1, 2, 3}`.
3. **Pure-Integer Discrepancy Bound (`Lemma 19`, `Corollary 20`, and `Theorem 17`, `Section 3`):**
   - Proves single-coordinate sign orthogonality on `Fin 4` and general block-sign Cauchy-Schwarz
     `|blockDiscrep S0 T0| <= 2^(3 * k)` over `Int`.
   - Instantiates `lemma19_half_partition_discrep` for `[0, 4 * m)`-rectangles,
     `cor20_block_split_discrep` for arbitrary block-splitting partitions, and
     `theorem17_fixed_partition_cover_lb` (`2^m < ell^2` for `m >= 4`).
-/

set_option autoImplicit false

namespace PNP.MVS25UCFGSetDiscrepancyCore

open scoped Classical
open PNP.MVS25UCFGModelAndParseSplitCore

/-! ## Section 1: Set Perspective, Ordered Partitions, and Lemma 15 -/

/-- Encode a binary word `w` as the subset of indices in `Fin (2 * n)` where `w` holds `true`. -/
def wordToSet (n : ℕ) (w : List Bool) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun p : Fin (2 * n) => w[p.val]? = some true

/-- Decode a subset `U` of `Fin (2 * n)` back to its indicator word of length `2 * n`. -/
def setToWord (n : ℕ) (U : Finset (Fin (2 * n))) : List Bool :=
  List.ofFn fun p : Fin (2 * n) => decide (p ∈ U)

/-- `setToWord n U` always has length `2 * n`. -/
@[simp] theorem setToWord_length (n : ℕ) (U : Finset (Fin (2 * n))) :
    (setToWord n U).length = 2 * n := by
  simp [setToWord]

/-- Element lookup into `setToWord n U`. -/
theorem setToWord_getElem? (n : ℕ) (U : Finset (Fin (2 * n))) (p : Fin (2 * n)) :
    (setToWord n U)[p.val]? = some (decide (p ∈ U)) := by
  simp [setToWord, p.isLt]

/-- `wordToSet n` is a left inverse to `setToWord n`. -/
@[simp] theorem wordToSet_setToWord (n : ℕ) (U : Finset (Fin (2 * n))) :
    wordToSet n (setToWord n U) = U := by
  ext p
  simp [wordToSet, setToWord]

/-- `setToWord n` is a left inverse to `wordToSet n` on words of length `2 * n`. -/
theorem setToWord_wordToSet {n : ℕ} {w : List Bool} (hw : w.length = 2 * n) :
    setToWord n (wordToSet n w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp only [setToWord, List.getElem_ofFn, wordToSet, Finset.mem_filter, Finset.mem_univ,
      true_and, List.getElem?_eq_getElem h2, Option.some.injEq]
    cases w[i] <;> rfl

/-- `setToWord n` is injective on `Finset (Fin (2 * n))`. -/
theorem setToWord_injective (n : ℕ) : Function.Injective (setToWord n) := by
  intro U₁ U₂ h
  have := congrArg (wordToSet n) h
  simpa using this

/-- The set-perspective target language `L_n` on `Fin (2 * n)`: subsets `U` containing at least
one matched pair `(x_i, y_i) = (i, i + n)`. -/
def mvsSetLang (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  Finset.univ.filter fun U =>
    ∃ i : Fin n, (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ U ∧
      (⟨i.val + n, by omega⟩ : Fin (2 * n)) ∈ U

/-- Exact correspondence `U in mvsSetLang n <-> setToWord n U in mvsLang n`. -/
theorem mem_mvsSetLang_iff_setToWord (n : ℕ) (U : Finset (Fin (2 * n))) :
    U ∈ mvsSetLang n ↔ setToWord n U ∈ mvsLang n := by
  rw [mvsSetLang, Finset.mem_filter]
  change (U ∈ Finset.univ ∧ ∃ i : Fin n, (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ U ∧
      (⟨i.val + n, by omega⟩ : Fin (2 * n)) ∈ U) ↔
    (setToWord n U).length = 2 * n ∧
      ∃ i : Fin n, (setToWord n U)[i.val]? = some true ∧
        (setToWord n U)[i.val + n]? = some true
  simp only [Finset.mem_univ, true_and, setToWord_length]
  constructor
  · rintro ⟨i, hx, hy⟩
    refine ⟨i, ?_, ?_⟩
    · rw [setToWord_getElem? n U ⟨i.val, by omega⟩]; simp [hx]
    · rw [setToWord_getElem? n U ⟨i.val + n, by omega⟩]; simp [hy]
  · rintro ⟨i, hx, hy⟩
    refine ⟨i, ?_, ?_⟩
    · rw [setToWord_getElem? n U ⟨i.val, by omega⟩] at hx
      simpa using hx
    · rw [setToWord_getElem? n U ⟨i.val + n, by omega⟩] at hy
      simpa using hy

/-- For every `n >= 1`, `mvsSetLang n` is nonempty (`Finset.univ in mvsSetLang n`). -/
theorem mvsSetLang_nonempty {n : ℕ} (hn : 1 ≤ n) : (mvsSetLang n).Nonempty := by
  refine ⟨Finset.univ, ?_⟩
  simp only [mvsSetLang, Finset.mem_filter, Finset.mem_univ, true_and, and_self]
  exact ⟨⟨0, by omega⟩, trivial⟩

/-- Contiguous half-open interval `[a, b)` inside `Fin (2 * n)`. -/
def intervalSet (n a b : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun p : Fin (2 * n) => a ≤ p.val ∧ p.val < b

/-- Membership in `intervalSet n a b`. -/
@[simp] theorem mem_intervalSet {n a b : ℕ} {p : Fin (2 * n)} :
    p ∈ intervalSet n a b ↔ a ≤ p.val ∧ p.val < b := by
  simp [intervalSet]

/-- Cardinality of `intervalSet n a b` when `a <= b <= 2 * n`. -/
theorem intervalSet_card {n a b : ℕ} (_hab : a ≤ b) (hb : b ≤ 2 * n) :
    (intervalSet n a b).card = b - a := by
  have hbij : (intervalSet n a b).card = (Finset.Ico a b).card := by
    refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
    · intro p hp
      rw [mem_intervalSet] at hp
      exact Finset.mem_Ico.mpr hp
    · intro p₁ _ p₂ _ h
      exact Fin.ext h
    · intro k hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, by omega⟩, mem_intervalSet.mpr ⟨hlo, hhi⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- A two-part partition `(P0, P1)` of `Fin (2 * n)`. -/
def IsPartition (n : ℕ) (P0 P1 : Finset (Fin (2 * n))) : Prop :=
  Disjoint P0 P1 ∧ P0 ∪ P1 = Finset.univ

/-- In a partition `(P0, P1)` of `Fin (2 * n)`, `P0.card + P1.card = 2 * n`. -/
theorem IsPartition.card_add {n : ℕ} {P0 P1 : Finset (Fin (2 * n))} (h : IsPartition n P0 P1) :
    P0.card + P1.card = 2 * n := by
  rw [← Finset.card_union_of_disjoint h.1, h.2, Finset.card_univ, Fintype.card_fin]

/-- Symmetry of `IsPartition`. -/
theorem IsPartition.symm {n : ℕ} {P0 P1 : Finset (Fin (2 * n))} (h : IsPartition n P0 P1) :
    IsPartition n P1 P0 :=
  ⟨h.1.symm, by rw [Finset.union_comm, h.2]⟩

/-- Every element of `Fin (2 * n)` lies in `P1` iff it does not lie in `P0`. -/
theorem IsPartition.mem_right_iff {n : ℕ} {P0 P1 : Finset (Fin (2 * n))}
    (h : IsPartition n P0 P1) (p : Fin (2 * n)) :
    p ∈ P1 ↔ p ∉ P0 := by
  constructor
  · intro hp1 hp0
    exact Finset.disjoint_left.mp h.1 hp0 hp1
  · intro hnot
    have hun : p ∈ P0 ∪ P1 := by rw [h.2]; exact Finset.mem_univ p
    rcases Finset.mem_union.mp hun with h0 | h1
    · exact absurd h0 hnot
    · exact h1

/-- An ordered partition (MVS25 Definition 13): one of `P0, P1` is an interval `[a, b)`. -/
def IsOrderedPartition (n : ℕ) (P0 P1 : Finset (Fin (2 * n))) : Prop :=
  IsPartition n P0 P1 ∧
  ∃ a b : ℕ, a ≤ b ∧ b ≤ 2 * n ∧ (P0 = intervalSet n a b ∨ P1 = intervalSet n a b)

/-- Symmetry of `IsOrderedPartition`. -/
theorem IsOrderedPartition.symm {n : ℕ} {P0 P1 : Finset (Fin (2 * n))}
    (h : IsOrderedPartition n P0 P1) : IsOrderedPartition n P1 P0 := by
  obtain ⟨hp, a, b, hab, hb, hor⟩ := h
  exact ⟨hp.symm, a, b, hab, hb, hor.symm⟩

/-- A balanced partition (MVS25 Definition 13): `2n / 3 <= |P0|, |P1| <= 4n / 3`, stated in
exact integer form `2 * n <= 3 * P0.card` and `3 * P0.card <= 4 * n`. -/
def IsBalancedPartition (n : ℕ) (P0 P1 : Finset (Fin (2 * n))) : Prop :=
  IsPartition n P0 P1 ∧ 2 * n ≤ 3 * P0.card ∧ 3 * P0.card ≤ 4 * n

/-- Symmetry of `IsBalancedPartition`. -/
theorem IsBalancedPartition.symm {n : ℕ} {P0 P1 : Finset (Fin (2 * n))}
    (h : IsBalancedPartition n P0 P1) : IsBalancedPartition n P1 P0 := by
  have hsum := h.1.card_add
  have hlo := h.2.1
  have hhi := h.2.2
  exact ⟨h.1.symm, by omega, by omega⟩

/-- A `(P0, P1)`-set rectangle (MVS25 Definition 14): `R` factors along `(P0, P1)` via projections
`U cap P0 in S` and `U cap P1 in T`. -/
def IsSetRect (n : ℕ) (P0 P1 : Finset (Fin (2 * n)))
    (R : Finset (Finset (Fin (2 * n)))) : Prop :=
  ∃ S T : Finset (Finset (Fin (2 * n))),
    (∀ U ∈ S, U ⊆ P0) ∧ (∀ V ∈ T, V ⊆ P1) ∧
    ∀ U : Finset (Fin (2 * n)), U ∈ R ↔ U ∩ P0 ∈ S ∧ U ∩ P1 ∈ T

/-- Symmetry of `IsSetRect` under swapping `P0` and `P1`. -/
theorem IsSetRect.symm {n : ℕ} {P0 P1 : Finset (Fin (2 * n))}
    {R : Finset (Finset (Fin (2 * n)))} (h : IsSetRect n P0 P1 R) :
    IsSetRect n P1 P0 R := by
  obtain ⟨S, T, hS, hT, hR⟩ := h
  exact ⟨T, S, hT, hS, fun U => (hR U).trans and_comm⟩

/-- A balanced ordered set rectangle over `Fin (2 * n)`. -/
def IsBalancedOrderedSetRect (n : ℕ) (R : Finset (Finset (Fin (2 * n)))) : Prop :=
  ∃ P0 P1, IsOrderedPartition n P0 P1 ∧ IsBalancedPartition n P0 P1 ∧ IsSetRect n P0 P1 R

/-- A disjoint cover of `mvsSetLang n` by a list `Rs` of set rectangles. -/
def IsDisjointSetCover (n : ℕ) (Rs : List (Finset (Finset (Fin (2 * n))))) : Prop :=
  (∀ U, U ∈ mvsSetLang n ↔ ∃ R ∈ Rs, U ∈ R) ∧
  (∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j])

/-- **Lemma 15 (Word Rectangle to Set Rectangle):** If `R` is a word rectangle of word length
`2 * n` with slice parameters `(n1, n2, n3)`, then its set-perspective encoding is an
`[n1, n1 + n2)`-set rectangle; if `R` is balanced, then the partition is balanced. -/
theorem lemma15_wordRect_to_setRect {n n₁ n₂ n₃ : ℕ} {R : Language Bool}
    (hR : IsWordRectWith (2 * n) n₁ n₂ n₃ R) :
    let Rset : Finset (Finset (Fin (2 * n))) := Finset.univ.filter fun U => setToWord n U ∈ R
    let P0 := intervalSet n n₁ (n₁ + n₂)
    let P1 := Finset.univ \ P0
    IsOrderedPartition n P0 P1 ∧
    IsSetRect n P0 P1 Rset ∧
    (2 * n ≤ 3 * n₂ → 3 * n₂ ≤ 4 * n → IsBalancedPartition n P0 P1) := by
  obtain ⟨hsum, L₁, L₂, _, _, hmem⟩ := hR
  dsimp only
  set Rset : Finset (Finset (Fin (2 * n))) := Finset.univ.filter fun U => setToWord n U ∈ R
  set P0 := intervalSet n n₁ (n₁ + n₂)
  set P1 := Finset.univ \ P0
  have hpart : IsPartition n P0 P1 := by
    refine ⟨Finset.disjoint_sdiff, ?_⟩
    ext p; simp [P1]
  have hord : IsOrderedPartition n P0 P1 :=
    ⟨hpart, n₁, n₁ + n₂, by omega, by omega, Or.inl rfl⟩
  -- Key slice-invariance helpers for `setToWord n U`.
  have hmid : ∀ U : Finset (Fin (2 * n)),
      ((setToWord n U).drop n₁).take n₂ = ((setToWord n (U ∩ P0)).drop n₁).take n₂ := by
    intro U
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      have hk : k < n₂ := by
        simp only [List.length_take, List.length_drop, setToWord_length] at h1; omega
      simp only [List.getElem_take, List.getElem_drop, setToWord, List.getElem_ofFn,
        Finset.mem_inter, P0, mem_intervalSet]
      have hin : n₁ ≤ n₁ + k ∧ n₁ + k < n₁ + n₂ := ⟨by omega, by omega⟩
      simp [hin]
  have hout : ∀ U : Finset (Fin (2 * n)),
      (setToWord n U).take n₁ ++ (setToWord n U).drop (n₁ + n₂) =
        (setToWord n (U ∩ P1)).take n₁ ++ (setToWord n (U ∩ P1)).drop (n₁ + n₂) := by
    intro U
    congr 1
    · apply List.ext_getElem
      · simp
      · intro k h1 h2
        have hk : k < n₁ := by simp only [List.length_take, setToWord_length] at h1; omega
        simp only [List.getElem_take, setToWord, List.getElem_ofFn, Finset.mem_inter, P1,
          Finset.mem_sdiff, Finset.mem_univ, true_and, P0, mem_intervalSet]
        have hnot : ¬ (n₁ ≤ k ∧ k < n₁ + n₂) := by omega
        simp [hnot]
    · apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_drop, setToWord, List.getElem_ofFn, Finset.mem_inter, P1,
          Finset.mem_sdiff, Finset.mem_univ, true_and, P0, mem_intervalSet]
        simp
  let S : Finset (Finset (Fin (2 * n))) :=
    P0.powerset.filter fun V => ((setToWord n V).drop n₁).take n₂ ∈ L₂
  let T : Finset (Finset (Fin (2 * n))) :=
    P1.powerset.filter fun W =>
      (setToWord n W).take n₁ ++ (setToWord n W).drop (n₁ + n₂) ∈ L₁
  have hrect : IsSetRect n P0 P1 Rset := by
    refine ⟨S, T, fun U hU => Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1,
      fun V hV => Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1, ?_⟩
    intro U
    simp only [Rset, S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.inter_subset_right, hmem, setToWord_length]
    rw [← hmid U, ← hout U, and_comm]
  refine ⟨hord, hrect, fun hlo hhi => ?_⟩
  have hcard : P0.card = n₂ := by
    rw [intervalSet_card (by omega) (by omega)]
    omega
  exact ⟨hpart, hcard ▸ hlo, hcard ▸ hhi⟩

/-- Translate any disjoint cover of `mvsLang n` by balanced word rectangles into an equal-length
disjoint cover of `mvsSetLang n` by balanced ordered set rectangles. -/
theorem wordCover_to_setCover {n : ℕ} {Rs : List (Language Bool)}
    (hbal : ∀ R ∈ Rs, IsBalancedWordRect (2 * n) R)
    (hcov : ∀ w : List Bool, w ∈ mvsLang n ↔ ∃ R ∈ Rs, w ∈ R)
    (hdisj : ∀ i j : Fin Rs.length, i ≠ j → ∀ w : List Bool, ¬ (w ∈ Rs[i] ∧ w ∈ Rs[j])) :
    ∃ Rs_set : List (Finset (Finset (Fin (2 * n)))),
      Rs_set.length = Rs.length ∧
      (∀ R ∈ Rs_set, IsBalancedOrderedSetRect n R) ∧
      IsDisjointSetCover n Rs_set := by
  let enc : Language Bool → Finset (Finset (Fin (2 * n))) :=
    fun R => Finset.univ.filter fun U => setToWord n U ∈ R
  refine ⟨Rs.map enc, List.length_map .., ?_, ?_, ?_⟩
  · intro Rset hRset
    rw [List.mem_map] at hRset
    obtain ⟨R, hR, rfl⟩ := hRset
    obtain ⟨n₁, n₂, n₃, hrect, hlo, hhi⟩ := hbal R hR
    obtain ⟨hord, hsr, hbp⟩ := lemma15_wordRect_to_setRect hrect
    exact ⟨intervalSet n n₁ (n₁ + n₂), Finset.univ \ intervalSet n n₁ (n₁ + n₂),
      hord, hbp hlo (by omega), hsr⟩
  · intro U
    rw [mem_mvsSetLang_iff_setToWord, hcov]
    constructor
    · rintro ⟨R, hR, hw⟩
      exact ⟨enc R, List.mem_map.mpr ⟨R, hR, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ U, hw⟩⟩
    · rintro ⟨Rset, hRset, hU⟩
      rw [List.mem_map] at hRset
      obtain ⟨R, hR, rfl⟩ := hRset
      exact ⟨R, hR, (Finset.mem_filter.mp hU).2⟩
  · intro i j hne
    rw [Finset.disjoint_left]
    intro U hUi hUj
    have hi : i.val < Rs.length := by simpa using i.isLt
    have hj : j.val < Rs.length := by simpa using j.isLt
    have hne' : (⟨i.val, hi⟩ : Fin Rs.length) ≠ ⟨j.val, hj⟩ :=
      fun h => hne (Fin.ext (congrArg (Fin.val : Fin Rs.length → ℕ) h))
    have h1 : setToWord n U ∈ Rs[i.val]'hi := by
      have hUi' : U ∈ enc (Rs[i.val]'hi) := by simpa [List.getElem_map] using hUi
      exact (Finset.mem_filter.mp hUi').2
    have h2 : setToWord n U ∈ Rs[j.val]'hj := by
      have hUj' : U ∈ enc (Rs[j.val]'hj) := by simpa [List.getElem_map] using hUj
      exact (Finset.mem_filter.mp hUj').2
    exact hdisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne' (setToWord n U) ⟨h1, h2⟩

/-! ## Section 2: Block Space `L_set`, Parity Partition `(A, B)`, and Lemma 18 (`MVS25-E2`) -/

/-- Index of the `r`-th element (`r in Fin 4`) inside the `j`-th `X`-block (`j in Fin m`). -/
def xIdx (m : ℕ) (j : Fin m) (r : Fin 4) : Fin (2 * (4 * m)) :=
  ⟨4 * j.val + r.val, by omega⟩

/-- Index of the `r`-th element (`r in Fin 4`) inside the `j`-th `Y`-block (`j in Fin m`). -/
def yIdx (m : ℕ) (j : Fin m) (r : Fin 4) : Fin (2 * (4 * m)) :=
  ⟨4 * m + 4 * j.val + r.val, by omega⟩

/-- Subset of `Fin (2 * (4 * m))` selecting `xIdx m j (f j)` and `yIdx m j (g j)` in each block. -/
def toBlockSet (m : ℕ) (f g : Fin m → Fin 4) : Finset (Fin (2 * (4 * m))) :=
  (Finset.univ.image fun j : Fin m => xIdx m j (f j)) ∪
    (Finset.univ.image fun j : Fin m => yIdx m j (g j))

/-- Membership characterization for `xIdx m j r` in `toBlockSet m f g`. -/
theorem xIdx_mem_toBlockSet {m : ℕ} {f g : Fin m → Fin 4} {j : Fin m} {r : Fin 4} :
    xIdx m j r ∈ toBlockSet m f g ↔ f j = r := by
  simp only [toBlockSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j', hj'⟩ | ⟨j', hj'⟩)
    · have hv := congrArg Fin.val hj'
      simp only [xIdx] at hv
      have hjeq : j' = j := Fin.ext (by omega)
      subst hjeq
      exact Fin.ext (by omega)
    · have hv := congrArg Fin.val hj'
      simp only [xIdx, yIdx] at hv
      omega
  · intro h
    left
    exact ⟨j, by rw [h]⟩

/-- Membership characterization for `yIdx m j r` in `toBlockSet m f g`. -/
theorem yIdx_mem_toBlockSet {m : ℕ} {f g : Fin m → Fin 4} {j : Fin m} {r : Fin 4} :
    yIdx m j r ∈ toBlockSet m f g ↔ g j = r := by
  simp only [toBlockSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j', hj'⟩ | ⟨j', hj'⟩)
    · have hv := congrArg Fin.val hj'
      simp only [xIdx, yIdx] at hv
      omega
    · have hv := congrArg Fin.val hj'
      simp only [yIdx] at hv
      have hjeq : j' = j := Fin.ext (by omega)
      subst hjeq
      exact Fin.ext (by omega)
  · intro h
    right
    exact ⟨j, by rw [h]⟩

/-- `toBlockSet m` is injective on pairs `(f, g) : (Fin m -> Fin 4) x (Fin m -> Fin 4)`. -/
theorem toBlockSet_injective (m : ℕ) :
    Function.Injective (fun p : (Fin m → Fin 4) × (Fin m → Fin 4) => toBlockSet m p.1 p.2) := by
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ h
  dsimp only at h
  apply Prod.ext <;> funext j
  · have hmem : xIdx m j (f₁ j) ∈ toBlockSet m f₂ g₂ := by
      rw [← h]; exact xIdx_mem_toBlockSet.mpr rfl
    exact (xIdx_mem_toBlockSet.mp hmem).symm
  · have hmem : yIdx m j (g₁ j) ∈ toBlockSet m f₂ g₂ := by
      rw [← h]; exact yIdx_mem_toBlockSet.mpr rfl
    exact (yIdx_mem_toBlockSet.mp hmem).symm

/-- Number of blocks `j in Fin k` where `f j = g j`. -/
def matchCount {k : ℕ} (f g : Fin k → Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin k => f j = g j).card

/-- `toBlockSet m f g` lies in `mvsSetLang (4 * m)` iff `f j = g j` for some block `j`. -/
theorem toBlockSet_mem_mvsSetLang_iff {m : ℕ} {f g : Fin m → Fin 4} :
    toBlockSet m f g ∈ mvsSetLang (4 * m) ↔ ∃ j : Fin m, f j = g j := by
  simp only [mvsSetLang, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hx, hy⟩
    let j : Fin m := ⟨i.val / 4, by omega⟩
    let r : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
    have hx' : xIdx m j r ∈ toBlockSet m f g := by
      convert hx using 1; exact Fin.ext (by simp [xIdx, j, r]; omega)
    have hy' : yIdx m j r ∈ toBlockSet m f g := by
      convert hy using 1; exact Fin.ext (by simp [yIdx, j, r]; omega)
    exact ⟨j, (xIdx_mem_toBlockSet.mp hx').trans (yIdx_mem_toBlockSet.mp hy').symm⟩
  · rintro ⟨j, hfg⟩
    refine ⟨⟨4 * j.val + (f j).val, by omega⟩, ?_, ?_⟩
    · exact xIdx_mem_toBlockSet.mpr rfl
    · have hy : yIdx m j (f j) ∈ toBlockSet m f g := yIdx_mem_toBlockSet.mpr hfg.symm
      convert hy using 1
      exact Fin.ext (by simp [yIdx]; omega)

/-- The block-sampled universe `L` (MVS25 Section 4.2): all subsets containing exactly one
element from each of the `2 * m` length-4 blocks. -/
def blockSpace (m : ℕ) : Finset (Finset (Fin (2 * (4 * m)))) :=
  Finset.univ.image fun p : (Fin m → Fin 4) × (Fin m → Fin 4) => toBlockSet m p.1 p.2

/-- Odd-intersection subset `A` of `blockSpace m`. -/
def setA (m : ℕ) : Finset (Finset (Fin (2 * (4 * m)))) :=
  (Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
      Odd (matchCount p.1 p.2)).image
    fun p => toBlockSet m p.1 p.2

/-- Even-intersection subset `B = blockSpace m \ setA m`. -/
def setB (m : ℕ) : Finset (Finset (Fin (2 * (4 * m)))) :=
  (Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
      Even (matchCount p.1 p.2)).image
    fun p => toBlockSet m p.1 p.2

/-- Membership in `setA m` on `toBlockSet m f g`. -/
theorem toBlockSet_mem_setA_iff {m : ℕ} {f g : Fin m → Fin 4} :
    toBlockSet m f g ∈ setA m ↔ Odd (matchCount f g) := by
  simp only [setA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f', g'⟩, hodd, heq⟩
    have hinj : ((f', g') : (Fin m → Fin 4) × (Fin m → Fin 4)) = (f, g) :=
      toBlockSet_injective m heq
    cases hinj
    exact hodd
  · intro hodd
    exact ⟨(f, g), hodd, rfl⟩

/-- Membership in `setB m` on `toBlockSet m f g`. -/
theorem toBlockSet_mem_setB_iff {m : ℕ} {f g : Fin m → Fin 4} :
    toBlockSet m f g ∈ setB m ↔ Even (matchCount f g) := by
  simp only [setB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f', g'⟩, hev, heq⟩
    have hinj : ((f', g') : (Fin m → Fin 4) × (Fin m → Fin 4)) = (f, g) :=
      toBlockSet_injective m heq
    cases hinj
    exact hev
  · intro hev
    exact ⟨(f, g), hev, rfl⟩

/-- Every element of `setA m` lies in `mvsSetLang (4 * m)` (since an odd match count is `>= 1`). -/
theorem setA_subset_mvsSetLang (m : ℕ) : setA m ⊆ mvsSetLang (4 * m) := by
  intro U hU
  simp only [setA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hU
  obtain ⟨⟨f, g⟩, hodd, rfl⟩ := hU
  rw [toBlockSet_mem_mvsSetLang_iff]
  have hpos : 0 < (Finset.univ.filter fun j : Fin m => f j = g j).card := by
    rcases hodd with ⟨k, hk⟩
    change (Finset.univ.filter fun j : Fin m => f j = g j).card = 2 * k + 1 at hk
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- `setA m` and `setB m` are disjoint. -/
theorem disjoint_setA_setB (m : ℕ) : Disjoint (setA m) (setB m) := by
  rw [Finset.disjoint_left]
  intro U hA hB
  simp only [setA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨⟨f, g⟩, hodd, rfl⟩ := hA
  have hev : Even (matchCount f g) := toBlockSet_mem_setB_iff.mp hB
  exact (Nat.not_odd_iff_even.mpr hev) hodd

/-- **Lemma 18(1):** `|blockSpace m| = 2^(4 * m)`. -/
theorem lemma18_part1 (m : ℕ) : (blockSpace m).card = 2 ^ (4 * m) := by
  unfold blockSpace
  rw [Finset.card_image_of_injective _ (toBlockSet_injective m), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 : 4 ^ m * 4 ^ m = (2 ^ 4) ^ m := by
    calc 4 ^ m * 4 ^ m = (4 * 4) ^ m := (Nat.mul_pow 4 4 m).symm
      _ = (2 ^ 4) ^ m := by norm_num
  rw [h1, ← Nat.pow_mul]

/-- Single-coordinate parity sign `coordSign a b` (`-1` on match `a = b`, `+1` otherwise). -/
def coordSign (a b : Fin 4) : ℤ :=
  if a = b then -1 else 1

/-- Total parity sign `blockSign f g = prod_j coordSign (f j) (g j)`. -/
def blockSign {k : ℕ} (f g : Fin k → Fin 4) : ℤ :=
  ∏ j : Fin k, coordSign (f j) (g j)

/-- `blockSign f g` evaluates to `-1` when `matchCount f g` is odd and `+1` when even. -/
theorem blockSign_eq_ite {k : ℕ} (f g : Fin k → Fin 4) :
    blockSign f g = if Odd (matchCount f g) then (-1 : ℤ) else 1 := by
  unfold blockSign matchCount coordSign
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  by_cases hodd : Odd (Finset.univ.filter fun j : Fin k => f j = g j).card
  · simp only [hodd, ↓reduceIte, hodd.neg_one_pow]
  · simp only [hodd, ↓reduceIte, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]

/-- Exact count `|setB m \ mvsSetLang (4 * m)| = 12^m`. -/
theorem setB_sdiff_mvsSetLang_card (m : ℕ) :
    (setB m \ mvsSetLang (4 * m)).card = 12 ^ m := by
  let neqPairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hneq_card : neqPairs.card = 12 := by decide
  have hbij : (setB m \ mvsSetLang (4 * m)).card =
      Fintype.card (Fin m → { q : Fin 4 × Fin 4 // q ∈ neqPairs }) := by
    refine Finset.card_bij
      (fun U hU => fun j : Fin m =>
        let p := Classical.choose (Finset.mem_image.mp (Finset.mem_sdiff.mp hU).1)
        ⟨(p.1 j, p.2 j), by
          have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_sdiff.mp hU).1)
          have hnotL := (Finset.mem_sdiff.mp hU).2
          rw [← hspec.2, toBlockSet_mem_mvsSetLang_iff] at hnotL
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfg => hnotL ⟨j, hfg⟩⟩⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro U₁ hU₁ U₂ hU₂ hEq
      have hs₁ := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_sdiff.mp hU₁).1)
      have hs₂ := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_sdiff.mp hU₂).1)
      set p₁ := Classical.choose (Finset.mem_image.mp (Finset.mem_sdiff.mp hU₁).1)
      set p₂ := Classical.choose (Finset.mem_image.mp (Finset.mem_sdiff.mp hU₂).1)
      have hp : p₁ = p₂ := by
        apply Prod.ext <;> funext j
        · exact congrArg (fun fn => (fn j).1.1) hEq
        · exact congrArg (fun fn => (fn j).1.2) hEq
      rw [← hs₁.2, ← hs₂.2, hp]
    · intro fn _
      let f : Fin m → Fin 4 := fun j => (fn j).1.1
      let g : Fin m → Fin 4 := fun j => (fn j).1.2
      have hne : ∀ j : Fin m, f j ≠ g j := fun j => (Finset.mem_filter.mp (fn j).2).2
      have hmc : matchCount f g = 0 := by
        unfold matchCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun j _ => hne j
      have hU_mem : toBlockSet m f g ∈ setB m \ mvsSetLang (4 * m) := by
        rw [Finset.mem_sdiff, toBlockSet_mem_setB_iff, toBlockSet_mem_mvsSetLang_iff, hmc]
        exact ⟨⟨0, rfl⟩, fun ⟨j, hj⟩ => hne j hj⟩
      refine ⟨toBlockSet m f g, hU_mem, ?_⟩
      funext j
      apply Subtype.ext
      apply Prod.ext
      · have hs := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_sdiff.mp hU_mem).1)
        have hinj : Classical.choose (Finset.mem_image.mp (Finset.mem_sdiff.mp hU_mem).1) = (f, g) :=
          toBlockSet_injective m hs.2
        exact congrArg (fun p => p.1 j) hinj
      · have hs := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_sdiff.mp hU_mem).1)
        have hinj : Classical.choose (Finset.mem_image.mp (Finset.mem_sdiff.mp hU_mem).1) = (f, g) :=
          toBlockSet_injective m hs.2
        exact congrArg (fun p => p.2 j) hinj
  rw [hbij, Fintype.card_fun, Fintype.card_coe, hneq_card, Fintype.card_fin]

/-- Exact signed imbalance `|setB m| - |setA m| = 8^m = 2^(3 * m)` via `Fintype.prod_sum`. -/
theorem setB_sub_setA_int (m : ℕ) :
    ((setB m).card : ℤ) - ((setA m).card : ℤ) = (8 : ℤ) ^ m := by
  have hA : (setA m).card =
      (Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
        Odd (matchCount p.1 p.2)).card :=
    Finset.card_image_of_injective _ (toBlockSet_injective m)
  have hB : (setB m).card =
      (Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
        Even (matchCount p.1 p.2)).card :=
    Finset.card_image_of_injective _ (toBlockSet_injective m)
  have hsum_eq :
      (∑ p : (Fin m → Fin 4) × (Fin m → Fin 4), blockSign p.1 p.2) =
        ((setB m).card : ℤ) - ((setA m).card : ℤ) := by
    have hsplit :
        (∑ p : (Fin m → Fin 4) × (Fin m → Fin 4),
          if Odd (matchCount p.1 p.2) then (-1 : ℤ) else 1) =
        ((Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
            Even (matchCount p.1 p.2)).card : ℤ) -
          ((Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
            Odd (matchCount p.1 p.2)).card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hcomp :
          (Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
            ¬ Odd (matchCount p.1 p.2)) =
          Finset.univ.filter fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
            Even (matchCount p.1 p.2) := by
        ext p; simp [Nat.not_odd_iff_even]
      rw [hcomp]
      simp only [nsmul_eq_mul, mul_neg, mul_one]
      ring
    calc ∑ p : (Fin m → Fin 4) × (Fin m → Fin 4), blockSign p.1 p.2
        = ∑ p : (Fin m → Fin 4) × (Fin m → Fin 4),
            if Odd (matchCount p.1 p.2) then (-1 : ℤ) else 1 := by
          refine Finset.sum_congr rfl fun p _ => blockSign_eq_ite p.1 p.2
      _ = _ := hsplit
      _ = ((setB m).card : ℤ) - ((setA m).card : ℤ) := by rw [hA, hB]
  rw [← hsum_eq]
  -- Reindex `(Fin m -> Fin 4) x (Fin m -> Fin 4)` as `Fin m -> Fin 4 x Fin 4` and apply `prod_sum`.
  let e : ((Fin m → Fin 4) × (Fin m → Fin 4)) ≃ (Fin m → Fin 4 × Fin 4) :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun h => (fun j => (h j).1, fun j => (h j).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hreindex :
      (∑ p : (Fin m → Fin 4) × (Fin m → Fin 4), blockSign p.1 p.2) =
        ∑ h : Fin m → Fin 4 × Fin 4, ∏ j : Fin m, coordSign (h j).1 (h j).2 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hreindex, ← Fintype.prod_sum (fun (_ : Fin m) (q : Fin 4 × Fin 4) => coordSign q.1 q.2)]
  have hcoord : (∑ q : Fin 4 × Fin 4, coordSign q.1 q.2) = (8 : ℤ) := by decide
  simp [hcoord]

/-- Exact language-restricted discrepancy identity:
`|setA m cap mvsSetLang (4 * m)| - |setB m cap mvsSetLang (4 * m)| = 12^m - 8^m`. -/
theorem mvsSetLang_discrep_exact (m : ℕ) :
    ((setA m ∩ mvsSetLang (4 * m)).card : ℤ) - ((setB m ∩ mvsSetLang (4 * m)).card : ℤ) =
      (12 : ℤ) ^ m - (8 : ℤ) ^ m := by
  have hA_eq : setA m ∩ mvsSetLang (4 * m) = setA m :=
    Finset.inter_eq_left.mpr (setA_subset_mvsSetLang m)
  have hB_split : (setB m ∩ mvsSetLang (4 * m)).card + (setB m \ mvsSetLang (4 * m)).card =
      (setB m).card :=
    Finset.card_inter_add_card_sdiff (setB m) (mvsSetLang (4 * m))
  have hB_sdiff := setB_sdiff_mvsSetLang_card m
  have hBA := setB_sub_setA_int m
  rw [hA_eq]
  have hB_int :
      ((setB m ∩ mvsSetLang (4 * m)).card : ℤ) + (12 : ℤ) ^ m = ((setB m).card : ℤ) := by
    exact_mod_cast (hB_sdiff ▸ hB_split)
  linarith

/-- **[MVS25-E2] Lemma 18(2) Exact Threshold (`m >= 4`):**
`2^(7 * m) < (12^m - 8^m)^2` for every `m >= 4` (equivalent to `12^m - 8^m > 2^(7m / 2)`). -/
theorem lemma18_part2_ineq {m : ℕ} (hm : 4 ≤ m) :
    2 ^ (7 * m) < (12 ^ m - 8 ^ m) ^ 2 := by
  have hbase : ∀ k : ℕ, 4 ≤ k → 8 ^ k < (3 ^ k - 2 ^ k) ^ 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk4 : k = 3
        · subst hk4; decide
        · have ih' := ih (by omega)
          have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
          have hstep : 3 * (3 ^ k - 2 ^ k) ≤ 3 ^ (k + 1) - 2 ^ (k + 1) := by
            have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
            have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
          calc 8 ^ (k + 1) = 8 * 8 ^ k := by ring
            _ < 9 * (3 ^ k - 2 ^ k) ^ 2 := by omega
            _ = (3 * (3 ^ k - 2 ^ k)) ^ 2 := by ring
            _ ≤ (3 ^ (k + 1) - 2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hstep 2
  have h1 := hbase m hm
  have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
  have hfac : 12 ^ m - 8 ^ m = 4 ^ m * (3 ^ m - 2 ^ m) := by
    rw [Nat.mul_sub_left_distrib, ← Nat.mul_pow, ← Nat.mul_pow]
  have hpow7 : 2 ^ (7 * m) = (4 ^ m) ^ 2 * 8 ^ m := by
    calc 2 ^ (7 * m) = (2 ^ 7) ^ m := by rw [Nat.pow_mul]
      _ = ((4 ^ 2) * 8) ^ m := by norm_num
      _ = (4 ^ 2) ^ m * 8 ^ m := Nat.mul_pow _ _ _
      _ = (4 ^ m) ^ 2 * 8 ^ m := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 m]
  rw [hfac, mul_pow, hpow7]
  exact Nat.mul_lt_mul_of_pos_left h1 (by positivity)

/-- **[MVS25-E2] Negative Controls (`NC10`):** `Lemma 18(2)` fails for `m in {1, 2, 3}`, proving
the `m >= 4` (`n >= 16`) guard is sharp. -/
theorem lemma18_part2_neg_controls :
    (12 ^ 1 - 8 ^ 1) ^ 2 ≤ 2 ^ (7 * 1) ∧
    (12 ^ 2 - 8 ^ 2) ^ 2 ≤ 2 ^ (7 * 2) ∧
    (12 ^ 3 - 8 ^ 3) ^ 2 ≤ 2 ^ (7 * 3) := by
  decide

/-! ## Section 3: Pure-Integer Discrepancy (`Lemma 19`, `Corollary 20`, and `Theorem 17`) -/

/-- Single-coordinate orthogonality of `coordSign` over `Fin 4`: `sum_x chi(x, a) chi(x, b)` is
`4` when `a = b` and `0` when `a != b`. -/
theorem coordSign_orthog (a b : Fin 4) :
    (∑ x : Fin 4, coordSign x a * coordSign x b) = if a = b then (4 : ℤ) else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Product-space orthogonality of `blockSign` over `Fin k -> Fin 4`. -/
theorem blockSign_orthog {k : ℕ} (g g' : Fin k → Fin 4) :
    (∑ f : Fin k → Fin 4, blockSign f g * blockSign f g') =
      if g = g' then (4 : ℤ) ^ k else 0 := by
  have hprod : ∀ f : Fin k → Fin 4,
      blockSign f g * blockSign f g' = ∏ j : Fin k, (coordSign (f j) (g j) * coordSign (f j) (g' j)) := by
    intro f
    simp only [blockSign, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin k) (x : Fin 4) => coordSign x (g j) * coordSign x (g' j))]
  simp_rw [coordSign_orthog]
  by_cases hgg : g = g'
  · subst hgg
    simp
  · simp only [hgg, ↓reduceIte]
    have hex : ∃ j : Fin k, g j ≠ g' j := by
      by_contra hall
      apply hgg
      funext j
      by_contra hne
      exact hall ⟨j, hne⟩
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Core integer discrepancy sum over a combinatorial product `S0 x T0 subseteq (Fin k -> Fin 4)^2`. -/
def blockDiscrep {k : ℕ} (S₀ T₀ : Finset (Fin k → Fin 4)) : ℤ :=
  ∑ f ∈ S₀, ∑ g ∈ T₀, blockSign f g

/-- **Generalized Integer Discrepancy Bound (Core of Lemma 19 & Corollary 20):**
For every `k : Nat` and any `S0, T0 subseteq (Fin k -> Fin 4)`,
`|blockDiscrep S0 T0| <= 2^(3 * k)` (proved purely in `Int` via Cauchy-Schwarz). -/
theorem abs_blockDiscrep_le {k : ℕ} (S₀ T₀ : Finset (Fin k → Fin 4)) :
    |blockDiscrep S₀ T₀| ≤ (2 : ℤ) ^ (3 * k) := by
  have hsq : (blockDiscrep S₀ T₀) ^ 2 ≤ ((2 : ℤ) ^ (3 * k)) ^ 2 := by
    have hcs :
        (∑ f ∈ S₀, (∑ g ∈ T₀, blockSign f g)) ^ 2 ≤
          (S₀.card : ℤ) * ∑ f ∈ S₀, (∑ g ∈ T₀, blockSign f g) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hS0 : (S₀.card : ℤ) ≤ (4 : ℤ) ^ k := by
      have hc : S₀.card ≤ 4 ^ k := by
        calc S₀.card ≤ Fintype.card (Fin k → Fin 4) := Finset.card_le_univ S₀
          _ = 4 ^ k := by simp
      exact_mod_cast hc
    have hT0 : (T₀.card : ℤ) ≤ (4 : ℤ) ^ k := by
      have hc : T₀.card ≤ 4 ^ k := by
        calc T₀.card ≤ Fintype.card (Fin k → Fin 4) := Finset.card_le_univ T₀
          _ = 4 ^ k := by simp
      exact_mod_cast hc
    have hsum_nonneg : 0 ≤ ∑ f ∈ S₀, (∑ g ∈ T₀, blockSign f g) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_le_univ :
        (∑ f ∈ S₀, (∑ g ∈ T₀, blockSign f g) ^ 2) ≤
          ∑ f : Fin k → Fin 4, (∑ g ∈ T₀, blockSign f g) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hexpand :
        (∑ f : Fin k → Fin 4, (∑ g ∈ T₀, blockSign f g) ^ 2) =
          (T₀.card : ℤ) * (4 : ℤ) ^ k := by
      have h1 : ∀ f : Fin k → Fin 4,
          (∑ g ∈ T₀, blockSign f g) ^ 2 =
            ∑ g ∈ T₀, ∑ g' ∈ T₀, blockSign f g * blockSign f g' := by
        intro f
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans ∑ g ∈ T₀, ∑ g' ∈ T₀, ∑ f : Fin k → Fin 4, blockSign f g * blockSign f g'
      · refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
      · simp_rw [blockSign_orthog]
        have hdiag : ∀ g ∈ T₀, (∑ g' ∈ T₀, if g = g' then (4 : ℤ) ^ k else 0) = (4 : ℤ) ^ k := by
          intro g hg
          simp [hg]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
    have hpow : (4 : ℤ) ^ k * ((4 : ℤ) ^ k * (4 : ℤ) ^ k) = ((2 : ℤ) ^ (3 * k)) ^ 2 := by
      have h4 : (4 : ℤ) ^ k = (2 : ℤ) ^ (2 * k) := by
        rw [pow_mul]; norm_num
      rw [h4, ← pow_add, ← pow_add, ← pow_mul]
      congr 1; omega
    calc (blockDiscrep S₀ T₀) ^ 2
        ≤ (S₀.card : ℤ) * ∑ f ∈ S₀, (∑ g ∈ T₀, blockSign f g) ^ 2 := hcs
      _ ≤ (4 : ℤ) ^ k * ∑ f ∈ S₀, (∑ g ∈ T₀, blockSign f g) ^ 2 :=
            mul_le_mul_of_nonneg_right hS0 hsum_nonneg
      _ ≤ (4 : ℤ) ^ k * ∑ f : Fin k → Fin 4, (∑ g ∈ T₀, blockSign f g) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_le_univ (by positivity)
      _ = (4 : ℤ) ^ k * ((T₀.card : ℤ) * (4 : ℤ) ^ k) := by rw [hexpand]
      _ ≤ (4 : ℤ) ^ k * ((4 : ℤ) ^ k * (4 : ℤ) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT0 (by positivity)) (by positivity)
      _ = ((2 : ℤ) ^ (3 * k)) ^ 2 := hpow
  have habs_sq : |blockDiscrep S₀ T₀| ^ 2 ≤ ((2 : ℤ) ^ (3 * k)) ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (blockDiscrep S₀ T₀), pow_nonneg (show (0 : ℤ) ≤ 2 by norm_num) (3 * k)]

/-- Express `|R cap B| - |R cap A|` as a signed sum of `blockSign` over `(f, g)` with
`toBlockSet m f g in R`. -/
theorem rect_setB_sub_setA_eq_sum {m : ℕ} (R : Finset (Finset (Fin (2 * (4 * m))))) :
    ((R ∩ setB m).card : ℤ) - ((R ∩ setA m).card : ℤ) =
      ∑ p ∈ Finset.univ.filter (fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
        toBlockSet m p.1 p.2 ∈ R), blockSign p.1 p.2 := by
  let P_R : Finset ((Fin m → Fin 4) × (Fin m → Fin 4)) :=
    Finset.univ.filter fun p => toBlockSet m p.1 p.2 ∈ R
  have hA : (R ∩ setA m).card = (P_R.filter fun p => Odd (matchCount p.1 p.2)).card := by
    have himg : R ∩ setA m =
        (P_R.filter fun p => Odd (matchCount p.1 p.2)).image (fun p => toBlockSet m p.1 p.2) := by
      ext U
      simp only [Finset.mem_inter, setA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, P_R]
      constructor
      · rintro ⟨hUR, p, hodd, rfl⟩
        exact ⟨p, ⟨hUR, hodd⟩, rfl⟩
      · rintro ⟨p, ⟨hUR, hodd⟩, rfl⟩
        exact ⟨hUR, p, hodd, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (toBlockSet_injective m)]
  have hB : (R ∩ setB m).card = (P_R.filter fun p => Even (matchCount p.1 p.2)).card := by
    have himg : R ∩ setB m =
        (P_R.filter fun p => Even (matchCount p.1 p.2)).image (fun p => toBlockSet m p.1 p.2) := by
      ext U
      simp only [Finset.mem_inter, setB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, P_R]
      constructor
      · rintro ⟨hUR, p, hev, rfl⟩
        exact ⟨p, ⟨hUR, hev⟩, rfl⟩
      · rintro ⟨p, ⟨hUR, hev⟩, rfl⟩
        exact ⟨hUR, p, hev, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (toBlockSet_injective m)]
  rw [hA, hB]
  calc ((P_R.filter fun p => Even (matchCount p.1 p.2)).card : ℤ) -
        ((P_R.filter fun p => Odd (matchCount p.1 p.2)).card : ℤ)
      = ∑ p ∈ P_R, if Odd (matchCount p.1 p.2) then (-1 : ℤ) else 1 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have hcomp : (P_R.filter fun p => ¬ Odd (matchCount p.1 p.2)) =
            P_R.filter fun p => Even (matchCount p.1 p.2) := by
          ext p; simp [Nat.not_odd_iff_even]
        rw [hcomp]
        simp only [nsmul_eq_mul, mul_neg, mul_one]
        ring
    _ = ∑ p ∈ P_R, blockSign p.1 p.2 :=
        Finset.sum_congr rfl fun p _ => (blockSign_eq_ite p.1 p.2).symm

/-- A partition `(P0, P1)` of `Fin (2 * (4 * m))` is block-splitting if every block `j in Fin m`
places its `X`-block and `Y`-block wholly on opposite sides of `(P0, P1)`. -/
def IsBlockSplitting (m : ℕ) (P0 P1 : Finset (Fin (2 * (4 * m)))) : Prop :=
  IsPartition (4 * m) P0 P1 ∧
  ∀ j : Fin m,
    ((∀ r : Fin 4, xIdx m j r ∈ P0) ∧ (∀ r : Fin 4, yIdx m j r ∈ P1)) ∨
    ((∀ r : Fin 4, xIdx m j r ∈ P1) ∧ (∀ r : Fin 4, yIdx m j r ∈ P0))

/-- **Generalized Corollary 20 (Block-Splitting Rectangle Discrepancy):**
For ANY block-splitting partition `(P0, P1)` of `Fin (2 * (4 * m))` and any `(P0, P1)`-set
rectangle `R`, `||R cap A| - |R cap B|| <= 2^(3 * m)`. -/
theorem cor20_block_split_discrep {m : ℕ} {P0 P1 : Finset (Fin (2 * (4 * m)))}
    (hsplit : IsBlockSplitting m P0 P1) {R : Finset (Finset (Fin (2 * (4 * m))))}
    (hR : IsSetRect (4 * m) P0 P1 R) :
    |((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)| ≤ (2 : ℤ) ^ (3 * m) := by
  obtain ⟨S, T, _, _, hRmem⟩ := hR
  -- Define orientation `xIn0 j := (xIdx m j 0 in P0)` and reindex `(f, g)` into `(a, b)` where
  -- `a j` is the choice on the `P0`-side and `b j` is the choice on the `P1`-side.
  let xIn0 : Fin m → Bool := fun j => decide (xIdx m j 0 ∈ P0)
  have hxIn0_spec : ∀ j : Fin m,
      (xIn0 j = true → (∀ r, xIdx m j r ∈ P0) ∧ (∀ r, yIdx m j r ∈ P1)) ∧
      (xIn0 j = false → (∀ r, xIdx m j r ∈ P1) ∧ (∀ r, yIdx m j r ∈ P0)) := by
    intro j
    rcases hsplit.2 j with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
    · have ht : xIn0 j = true := by simp [xIn0, hx0 0]
      exact ⟨fun _ => ⟨hx0, hy1⟩, (fun h => by rw [ht] at h; cases h)⟩
    · have hf : xIn0 j = false := by
        simp only [xIn0, decide_eq_false_iff_not]
        exact fun h0 => Finset.disjoint_left.mp hsplit.1.1 h0 (hx1 0)
      exact ⟨(fun h => by rw [hf] at h; cases h), fun _ => ⟨hx1, hy0⟩⟩
  let toP0Set : (Fin m → Fin 4) → Finset (Fin (2 * (4 * m))) := fun a =>
    Finset.univ.image fun j : Fin m => if xIn0 j then xIdx m j (a j) else yIdx m j (a j)
  let toP1Set : (Fin m → Fin 4) → Finset (Fin (2 * (4 * m))) := fun b =>
    Finset.univ.image fun j : Fin m => if xIn0 j then yIdx m j (b j) else xIdx m j (b j)
  let swapPair : ((Fin m → Fin 4) × (Fin m → Fin 4)) ≃ ((Fin m → Fin 4) × (Fin m → Fin 4)) :=
    { toFun := fun p =>
        (fun j => if xIn0 j then p.1 j else p.2 j,
         fun j => if xIn0 j then p.2 j else p.1 j)
      invFun := fun q =>
        (fun j => if xIn0 j then q.1 j else q.2 j,
         fun j => if xIn0 j then q.2 j else q.1 j)
      left_inv := fun ⟨f, g⟩ => by
        apply Prod.ext <;> funext j <;> dsimp only <;> cases xIn0 j <;> simp
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext <;> funext j <;> dsimp only <;> cases xIn0 j <;> simp }
  have hinter0 : ∀ q : (Fin m → Fin 4) × (Fin m → Fin 4),
      toBlockSet m (swapPair.symm q).1 (swapPair.symm q).2 ∩ P0 = toP0Set q.1 := by
    rintro ⟨a, b⟩
    ext p
    simp only [Finset.mem_inter, toBlockSet, toP0Set, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, swapPair, Equiv.coe_fn_symm_mk]
    constructor
    · rintro ⟨⟨j, rfl⟩ | ⟨j, rfl⟩, hp0⟩
      · refine ⟨j, ?_⟩
        cases hx : xIn0 j
        · exfalso
          exact Finset.disjoint_left.mp hsplit.1.1 hp0 (((hxIn0_spec j).2 hx).1 _)
        · simp
      · refine ⟨j, ?_⟩
        cases hx : xIn0 j
        · simp
        · exfalso
          exact Finset.disjoint_left.mp hsplit.1.1 hp0 (((hxIn0_spec j).1 hx).2 _)
    · rintro ⟨j, rfl⟩
      cases hx : xIn0 j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr ⟨j, by simp only [hx, Bool.false_eq_true, ↓reduceIte]⟩,
          ((hxIn0_spec j).2 hx).2 _⟩
      · simp only [↓reduceIte]
        exact ⟨Or.inl ⟨j, by simp only [hx, ↓reduceIte]⟩, ((hxIn0_spec j).1 hx).1 _⟩
  have hinter1 : ∀ q : (Fin m → Fin 4) × (Fin m → Fin 4),
      toBlockSet m (swapPair.symm q).1 (swapPair.symm q).2 ∩ P1 = toP1Set q.2 := by
    rintro ⟨a, b⟩
    ext p
    simp only [Finset.mem_inter, toBlockSet, toP1Set, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, swapPair, Equiv.coe_fn_symm_mk]
    constructor
    · rintro ⟨⟨j, rfl⟩ | ⟨j, rfl⟩, hp1⟩
      · refine ⟨j, ?_⟩
        cases hx : xIn0 j
        · simp
        · exfalso
          exact Finset.disjoint_left.mp hsplit.1.1 (((hxIn0_spec j).1 hx).1 _) hp1
      · refine ⟨j, ?_⟩
        cases hx : xIn0 j
        · exfalso
          exact Finset.disjoint_left.mp hsplit.1.1 (((hxIn0_spec j).2 hx).2 _) hp1
        · simp
    · rintro ⟨j, rfl⟩
      cases hx : xIn0 j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inl ⟨j, by simp only [hx, Bool.false_eq_true, ↓reduceIte]⟩,
          ((hxIn0_spec j).2 hx).1 _⟩
      · simp only [↓reduceIte]
        exact ⟨Or.inr ⟨j, by simp only [hx, ↓reduceIte]⟩, ((hxIn0_spec j).1 hx).2 _⟩
  let S₀ : Finset (Fin m → Fin 4) := Finset.univ.filter fun a => toP0Set a ∈ S
  let T₀ : Finset (Fin m → Fin 4) := Finset.univ.filter fun b => toP1Set b ∈ T
  have hsign : ∀ q : (Fin m → Fin 4) × (Fin m → Fin 4),
      blockSign (swapPair.symm q).1 (swapPair.symm q).2 = blockSign q.1 q.2 := by
    rintro ⟨a, b⟩
    unfold blockSign coordSign
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [swapPair]
    by_cases hx : xIn0 j = true
    · simp [hx]
    · simp [hx, eq_comm]
  have hrew : ((R ∩ setB m).card : ℤ) - ((R ∩ setA m).card : ℤ) = blockDiscrep S₀ T₀ := by
    rw [rect_setB_sub_setA_eq_sum]
    have hsum1 :
        (∑ p ∈ Finset.univ.filter (fun p : (Fin m → Fin 4) × (Fin m → Fin 4) =>
            toBlockSet m p.1 p.2 ∈ R), blockSign p.1 p.2) =
        ∑ p : (Fin m → Fin 4) × (Fin m → Fin 4),
          (if toBlockSet m p.1 p.2 ∈ R then blockSign p.1 p.2 else (0 : ℤ)) := by
      rw [Finset.sum_filter]
    rw [hsum1]
    have heq2 := Fintype.sum_equiv swapPair.symm
      (fun q => if toBlockSet m (swapPair.symm q).1 (swapPair.symm q).2 ∈ R then
        blockSign (swapPair.symm q).1 (swapPair.symm q).2 else (0 : ℤ))
      (fun p => if toBlockSet m p.1 p.2 ∈ R then blockSign p.1 p.2 else (0 : ℤ))
      (fun _ => rfl)
    rw [← heq2]
    have hmem_simp : ∀ q : (Fin m → Fin 4) × (Fin m → Fin 4),
        (toBlockSet m (swapPair.symm q).1 (swapPair.symm q).2 ∈ R) ↔ (q.1 ∈ S₀ ∧ q.2 ∈ T₀) := by
      intro q
      rw [hRmem, hinter0 q, hinter1 q]
      simp [S₀, T₀]
    calc (∑ q : (Fin m → Fin 4) × (Fin m → Fin 4),
            if toBlockSet m (swapPair.symm q).1 (swapPair.symm q).2 ∈ R then
              blockSign (swapPair.symm q).1 (swapPair.symm q).2 else (0 : ℤ))
        = ∑ q : (Fin m → Fin 4) × (Fin m → Fin 4),
            if q.1 ∈ S₀ ∧ q.2 ∈ T₀ then blockSign q.1 q.2 else (0 : ℤ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [if_congr (hmem_simp q) rfl rfl, hsign q]
      _ = ∑ q ∈ S₀ ×ˢ T₀, blockSign q.1 q.2 := by
          rw [← Finset.sum_filter]
          congr 1; ext q; simp
      _ = blockDiscrep S₀ T₀ := by
          unfold blockDiscrep
          exact Finset.sum_product S₀ T₀ (fun q => blockSign q.1 q.2)
  rw [abs_sub_comm, hrew]
  exact abs_blockDiscrep_le S₀ T₀

/-- **Lemma 19:** Every `[0, 4 * m)`-set rectangle `R` over `Fin (2 * (4 * m))` satisfies
`||R cap A| - |R cap B|| <= 2^(3 * m)`. -/
theorem lemma19_half_partition_discrep {m : ℕ} {R : Finset (Finset (Fin (2 * (4 * m))))}
    (hR : IsSetRect (4 * m) (intervalSet (4 * m) 0 (4 * m))
      (Finset.univ \ intervalSet (4 * m) 0 (4 * m)) R) :
    |((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)| ≤ (2 : ℤ) ^ (3 * m) := by
  have hsplit : IsBlockSplitting m (intervalSet (4 * m) 0 (4 * m))
      (Finset.univ \ intervalSet (4 * m) 0 (4 * m)) := by
    refine ⟨⟨Finset.disjoint_sdiff, by ext p; simp⟩, fun j => Or.inl ⟨?_, ?_⟩⟩
    · intro r; simp [xIdx]; omega
    · intro r; simp [yIdx]; omega
  exact cor20_block_split_discrep hsplit hR

/-- **Corollary 20 (Neat Half-Interval Partition):** Every `[4 * a, 4 * a + 4 * m)`-set rectangle
`R` (`a <= m`) satisfies `||R cap A| - |R cap B|| <= 2^(3 * m)`. -/
theorem cor20_neat_half_interval_discrep {m a : ℕ} (ha : a ≤ m)
    {R : Finset (Finset (Fin (2 * (4 * m))))}
    (hR : IsSetRect (4 * m) (intervalSet (4 * m) (4 * a) (4 * a + 4 * m))
      (Finset.univ \ intervalSet (4 * m) (4 * a) (4 * a + 4 * m)) R) :
    |((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)| ≤ (2 : ℤ) ^ (3 * m) := by
  have hsplit : IsBlockSplitting m (intervalSet (4 * m) (4 * a) (4 * a + 4 * m))
      (Finset.univ \ intervalSet (4 * m) (4 * a) (4 * a + 4 * m)) := by
    refine ⟨⟨Finset.disjoint_sdiff, by ext p; simp⟩, fun j => ?_⟩
    by_cases hj : a ≤ j.val
    · left
      refine ⟨fun r => ?_, fun r => ?_⟩
      · simp [xIdx]; omega
      · simp [yIdx]; omega
    · right
      refine ⟨fun r => ?_, fun r => ?_⟩
      · simp [xIdx]; omega
      · simp [yIdx]; omega
  exact cor20_block_split_discrep hsplit hR

/-- Additive telescoping of `|S cap R_i|` across a pairwise-disjoint list cover `Rs` of `L`. -/
theorem disjoint_cover_inter_card_sum {α : Type} [DecidableEq α]
    (L S : Finset α) (Rs : List (Finset α))
    (hcov : ∀ x, x ∈ L ↔ ∃ R ∈ Rs, x ∈ R)
    (hdisj : ∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j]) :
    (S ∩ L).card = ∑ i : Fin Rs.length, (Rs[i] ∩ S).card := by
  have hun : S ∩ L = Finset.univ.biUnion fun i : Fin Rs.length => Rs[i] ∩ S := by
    ext x
    simp only [Finset.mem_inter, hcov, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxS, R, hR, hxR⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hR
      exact ⟨i, hxR, hxS⟩
    · rintro ⟨i, hxR, hxS⟩
      exact ⟨hxS, Rs[i], List.getElem_mem .., hxR⟩
  rw [hun, Finset.card_biUnion]
  intro i _ j _ hne
  exact Finset.disjoint_left.mpr fun x hxi hxj =>
    Finset.disjoint_left.mp (hdisj i j hne) (Finset.mem_inter.mp hxi).1 (Finset.mem_inter.mp hxj).1

/-- **Theorem 17 (Fixed `[0, 4 * m)`-Partition Disjoint Rectangle Cover Lower Bound):**
For every `m >= 4`, any disjoint cover of `mvsSetLang (4 * m)` by `[0, 4 * m)`-set rectangles
has size `ell` satisfying `2^m < ell^2` (exact integer form of `ell > 2^(m / 2)`). -/
theorem theorem17_fixed_partition_cover_lb {m : ℕ} (hm : 4 ≤ m)
    {Rs : List (Finset (Finset (Fin (2 * (4 * m)))))}
    (hcov : IsDisjointSetCover (4 * m) Rs)
    (hrect : ∀ R ∈ Rs, IsSetRect (4 * m) (intervalSet (4 * m) 0 (4 * m))
      (Finset.univ \ intervalSet (4 * m) 0 (4 * m)) R) :
    2 ^ m < Rs.length ^ 2 := by
  have hA := disjoint_cover_inter_card_sum (mvsSetLang (4 * m)) (setA m) Rs hcov.1 hcov.2
  have hB := disjoint_cover_inter_card_sum (mvsSetLang (4 * m)) (setB m) Rs hcov.1 hcov.2
  have hdisc_eq :
      (12 : ℤ) ^ m - (8 : ℤ) ^ m =
        ∑ i : Fin Rs.length, (((Rs[i] ∩ setA m).card : ℤ) - ((Rs[i] ∩ setB m).card : ℤ)) := by
    rw [← mvsSetLang_discrep_exact m, hA, hB]
    simp only [Nat.cast_sum, Finset.sum_sub_distrib]
  have hupper : (12 : ℤ) ^ m - (8 : ℤ) ^ m ≤ (Rs.length : ℤ) * (2 : ℤ) ^ (3 * m) := by
    rw [hdisc_eq]
    calc ∑ i : Fin Rs.length, (((Rs[i] ∩ setA m).card : ℤ) - ((Rs[i] ∩ setB m).card : ℤ))
        ≤ ∑ i : Fin Rs.length, |((Rs[i] ∩ setA m).card : ℤ) - ((Rs[i] ∩ setB m).card : ℤ)| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : Fin Rs.length, (2 : ℤ) ^ (3 * m) :=
          Finset.sum_le_sum fun i _ => lemma19_half_partition_discrep (hrect _ (List.getElem_mem ..))
      _ = (Rs.length : ℤ) * (2 : ℤ) ^ (3 * m) := by simp
  have hnat_le : 12 ^ m - 8 ^ m ≤ Rs.length * 2 ^ (3 * m) := by
    have h812 : 8 ^ m ≤ 12 ^ m := Nat.pow_le_pow_left (by omega) m
    have h1 : ((12 ^ m - 8 ^ m : ℕ) : ℤ) = (12 : ℤ) ^ m - (8 : ℤ) ^ m := by
      rw [Nat.cast_sub h812]; push_cast; rfl
    have h2 : ((Rs.length * 2 ^ (3 * m) : ℕ) : ℤ) = (Rs.length : ℤ) * (2 : ℤ) ^ (3 * m) := by
      push_cast; rfl
    exact_mod_cast (h1.trans_le (hupper.trans_eq h2.symm))
  have hsq : 2 ^ (7 * m) < (Rs.length * 2 ^ (3 * m)) ^ 2 :=
    Nat.lt_of_lt_of_le (lemma18_part2_ineq hm) (Nat.pow_le_pow_left hnat_le 2)
  have hrhs : (Rs.length * 2 ^ (3 * m)) ^ 2 = Rs.length ^ 2 * 2 ^ (6 * m) := by
    rw [mul_pow, ← Nat.pow_mul]
    congr 2; omega
  have hlhs : 2 ^ (7 * m) = 2 ^ m * 2 ^ (6 * m) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hlhs, hrhs] at hsq
  exact Nat.lt_of_mul_lt_mul_right hsq

end PNP.MVS25UCFGSetDiscrepancyCore
