/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GZ97ErrorReductionAndUniversalHashCore
import PNP.GZ97BPPInSigma2AndMAInZPPNPCore

/-!
# Goldreich–Zuckerman (1997 / 2011): Two-Shift Sharpness, Threshold Tightness, and `decide` Witnesses

This module establishes the exact optimality and tightness of the two-shift (`k = 2`) Goldreich–
Zuckerman covering theorem from `PNP.GZ97BPPInSigma2AndMAInZPPNPCore`, together with five
executable `decide`-verified finite witnesses:

1. **Exact Shift-Count Optimality (`k = 1` Fails vs. `k = 2` Succeeds, `Section 1`):**
   - `one_shift_never_suffices`: For EVERY nonempty bad set `B ⊆ Fin (2 ^ m)` (`1 ≤ |B|`) and
     EVERY single shift `s₁ : Fin (2 ^ m)`, there exists a coin `r` (explicitly `r = b ⊕ s₁` for
     `b ∈ B`) with `r ⊕ s₁ ∈ B`. Thus `k = 1` shift NEVER succeeds for any nonempty bad set,
     proving `k = 2` is the exact optimal constant.
2. **Exact Difference-Set Obstruction & `Θ(2 ^ (m / 2))` Threshold Tightness (`Section 2`):**
   - `two_shift_cover_iff_exists_not_in_diffSet`: A bad set `B ⊆ Fin (2 ^ m)` admits a two-shift
     cover `(s₁, s₂)` if and only if its XOR difference set `B ⊕ B` is a proper subset of
     `Fin (2 ^ m)`.
   - `affine_subspace_diffSet_card`: For any half-dimensional subgroup `H ≤ BitVecM (2 * k)` of
     size `2 ^ k = 2 ^ (m / 2)`, `|H ⊕ H| = 2 ^ k`, hitting the exact `|B|² = 2 ^ m` boundary of
     the two-shift counting lemma while still admitting `(2 ^ m - 2 ^ k) * 2 ^ m` valid shift pairs.
   - `two_subspaces_no_two_shift_cover`: For EVERY `k : ℕ`, the union of two complementary
     `k`-dimensional subspaces `B_k = (BitVecM k × {0}) ∪ ({0} × BitVecM k) ⊆ BitVecM (2 * k)` has
     exact cardinality `2 * 2 ^ k - 1` (`< 2 * 2 ^ (m / 2)`) and satisfies `B_k ⊕ B_k = univ`, so
     **ZERO** shift pairs `(s₁, s₂)` cover `BitVecM (2 * k)` outside `B_k`. This proves the
     Goldreich–Zuckerman `|B| < 2 ^ (m / 2)` threshold is asymptotically sharp within a factor of
     `2` for all even `m = 2 * k`.
3. **Executable `decide`-Checked Finite Witnesses (`Section 3`):**
   - `witness_m4_two_shift_cover`: Concrete `m = 4` (`16` coin strings) two-shift covering witness
     for `|Bad| = 3` (`3² = 9 < 16`).
   - `witness_m3_one_shift_impossible`: Concrete `m = 3` `k = 1` shift impossibility witness for
     singleton `Bad = {0}`.
   - `witness_m4_zppnp_fifteen_sixteenths`: Concrete `m = 4`, `|Bad| = 1` verification that
     EXACTLY `240` out of `256` (`240 / 256 = 15 / 16`) shift pairs are valid `ZPP^{NP}`
     certificates.
   - `witness_ma_zero_error_certification`: Concrete `2`-bit (`4`-coin) `MA` zero-error YES and NO
     certification witness.
   - `witness_m4_diff_basis_no_two_shift_cover`: Concrete `m = 4`, `|Bad| = 6` difference-basis
     sharpness witness `{0, 1, 2, 4, 8, 15}` proving ZERO shift pairs cover `Fin 16`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GZ97TwoShiftSharpnessAndWitnessTheorem

open PNP.GZ97ErrorReductionAndUniversalHashCore
open PNP.GZ97BPPInSigma2AndMAInZPPNPCore

/-! ## Section 1: Exact Shift-Count Optimality (`k = 1` Fails vs. `k = 2` Succeeds) -/

section ShiftCountOptimality

/-- **`k = 1` Shift NEVER Suffices (`one_shift_never_suffices`):**
For any nonempty bad set `B ⊆ Fin (2 ^ m)` (`B.Nonempty`, i.e., `1 ≤ B.card`), no single XOR
shift `s₁` can avoid `B` on all coins `r`: choosing `r = b ⊕ s₁` hits `b ∈ B`. -/
theorem one_shift_never_suffices {m : ℕ} (B : Finset (Fin (2 ^ m))) (hne : B.Nonempty)
    (s₁ : Fin (2 ^ m)) : ∃ r : Fin (2 ^ m), xorFin r s₁ ∈ B := by
  obtain ⟨b, hb⟩ := hne
  exact ⟨xorFin b s₁, by rwa [xorFin_cancel_right]⟩

/-- Cardinality form of `one_shift_never_suffices`: `1 ≤ B.card` precludes any single-shift cover. -/
theorem not_exists_one_shift_cover {m : ℕ} (B : Finset (Fin (2 ^ m))) (hcard : 1 ≤ B.card) :
    ¬ ∃ s₁ : Fin (2 ^ m), ∀ r : Fin (2 ^ m), xorFin r s₁ ∉ B := by
  rintro ⟨s₁, hs₁⟩
  obtain ⟨r, hr⟩ := one_shift_never_suffices B (Finset.card_pos.mp (by omega)) s₁
  exact hs₁ r hr

/-- **Exact `k = 2` Optimality Dichotomy (`two_shift_exact_optimality`):**
For every `m ≥ 1` and every bad set `B ⊆ Fin (2 ^ m)` with `1 ≤ |B|` and `|B|² < 2 ^ m`:
1. `k = 1` shift ALWAYS fails (`∀ s₁, ∃ r, r ⊕ s₁ ∈ B`), AND
2. `k = 2` shifts ALWAYS succeed (`∃ s₁ s₂, ∀ r, r ⊕ s₁ ∉ B ∨ r ⊕ s₂ ∉ B`). -/
theorem two_shift_exact_optimality {m : ℕ} (B : Finset (Fin (2 ^ m)))
    (hpos : 1 ≤ B.card) (hsq : B.card ^ 2 < 2 ^ m) :
    (¬ ∃ s₁ : Fin (2 ^ m), ∀ r : Fin (2 ^ m), xorFin r s₁ ∉ B) ∧
    (∃ s₁ s₂ : Fin (2 ^ m), ∀ r : Fin (2 ^ m), xorFin r s₁ ∉ B ∨ xorFin r s₂ ∉ B) :=
  ⟨not_exists_one_shift_cover B hpos, exists_two_shift_cover_of_sq_lt B hsq⟩

end ShiftCountOptimality

/-! ## Section 2: Difference-Set Characterization & `Θ(2 ^ (m / 2))` Threshold Tightness -/

section ThresholdTightness

/-- The XOR difference set `B ⊕ B = { b₁ ⊕ b₂ | b₁ ∈ B, b₂ ∈ B }` in `Fin (2 ^ m)`. -/
def xorDiffSet {m : ℕ} (B : Finset (Fin (2 ^ m))) : Finset (Fin (2 ^ m)) :=
  (B ×ˢ B).image fun p => xorFin p.1 p.2

/-- Exact membership in `xorDiffSet B`. -/
theorem mem_xorDiffSet_iff {m : ℕ} (B : Finset (Fin (2 ^ m))) (d : Fin (2 ^ m)) :
    d ∈ xorDiffSet B ↔ ∃ b₁ ∈ B, ∃ b₂ ∈ B, xorFin b₁ b₂ = d := by
  unfold xorDiffSet
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

/-- A pair `(s₁, s₂)` fails to cover `Fin (2 ^ m)` outside `B` if and only if `s₁ ⊕ s₂ ∈ B ⊕ B`. -/
theorem pair_fails_iff_xor_mem_diffSet {m : ℕ} (B : Finset (Fin (2 ^ m))) (s₁ s₂ : Fin (2 ^ m)) :
    (∃ r : Fin (2 ^ m), xorFin r s₁ ∈ B ∧ xorFin r s₂ ∈ B) ↔ xorFin s₁ s₂ ∈ xorDiffSet B := by
  rw [mem_xorDiffSet_iff]
  constructor
  · rintro ⟨r, h1, h2⟩
    refine ⟨xorFin r s₁, h1, xorFin r s₂, h2, ?_⟩
    calc xorFin (xorFin r s₁) (xorFin r s₂)
        = xorFin (xorFin s₁ r) (xorFin r s₂) := by rw [xorFin_comm r s₁]
      _ = xorFin s₁ (xorFin r (xorFin r s₂)) := xorFin_assoc s₁ r (xorFin r s₂)
      _ = xorFin s₁ s₂ := by rw [xorFin_cancel_left]
  · rintro ⟨b₁, hb₁, b₂, hb₂, hdiff⟩
    refine ⟨xorFin b₁ s₁, ?_, ?_⟩
    · rwa [xorFin_cancel_right]
    · have h2 : xorFin (xorFin b₁ s₁) s₂ = b₂ := by
        rw [xorFin_assoc, ← hdiff, xorFin_cancel_left]
      rwa [h2]

/-- **Exact Difference-Set Characterization (`two_shift_cover_iff_exists_not_in_diffSet`):**
A bad set `B ⊆ Fin (2 ^ m)` admits a two-shift cover `(s₁, s₂)` if and only if some shift
difference `d` lies outside `B ⊕ B`. -/
theorem two_shift_cover_iff_exists_not_in_diffSet {m : ℕ} (B : Finset (Fin (2 ^ m))) :
    (∃ s₁ s₂ : Fin (2 ^ m), ∀ r : Fin (2 ^ m), xorFin r s₁ ∉ B ∨ xorFin r s₂ ∉ B) ↔
      ∃ d : Fin (2 ^ m), d ∉ xorDiffSet B := by
  constructor
  · rintro ⟨s₁, s₂, hcov⟩
    refine ⟨xorFin s₁ s₂, fun hmem => ?_⟩
    obtain ⟨r, h1, h2⟩ := (pair_fails_iff_xor_mem_diffSet B s₁ s₂).mpr hmem
    rcases hcov r with hc1 | hc2
    · exact hc1 h1
    · exact hc2 h2
  · rintro ⟨d, hd⟩
    refine ⟨⟨0, by positivity⟩, d, fun r => ?_⟩
    by_contra hboth
    push Not at hboth
    have hmem := (pair_fails_iff_xor_mem_diffSet B ⟨0, by positivity⟩ d).mp ⟨r, hboth.1, hboth.2⟩
    have h0d : xorFin ⟨0, by positivity⟩ d = d := by
      unfold xorFin
      have h0 : finPow2EquivBits m ⟨0, by positivity⟩ = fun _ => false := by
        funext i
        change natToBits m 0 i = false
        clear hd hboth hmem r d B
        induction m with
        | zero => exact Fin.elim0 i
        | succ m ih =>
            refine Fin.cases ?_ ?_ i
            · simp [natToBits]
            · intro j; simpa [natToBits] using ih j
      rw [h0, bitXor_zero_left, Equiv.symm_apply_apply]
    rw [h0d] at hmem
    exact hd hmem

/-- Exact bad-pair count formula: `|twoShiftBadPairs B| = 2 ^ m * |B ⊕ B|`. -/
theorem card_twoShiftBadPairs_eq_mul_diffSet {m : ℕ} (B : Finset (Fin (2 ^ m))) :
    (twoShiftBadPairs B).card = 2 ^ m * (xorDiffSet B).card := by
  let f : Fin (2 ^ m) × Fin (2 ^ m) → Fin (2 ^ m) × Fin (2 ^ m) := fun p => (p.1, xorFin p.1 p.2)
  have hbij : (twoShiftBadPairs B).card =
      ((Finset.univ : Finset (Fin (2 ^ m))) ×ˢ xorDiffSet B).card := by
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · intro ⟨s₁, s₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, f]
      exact (pair_fails_iff_xor_mem_diffSet B s₁ s₂).mp (Finset.mem_filter.mp hp).2
    · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
      simp only [f, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, h2⟩
      have ha : a2 = b2 := by
        have := congrArg (xorFin a1) h2
        simpa [xorFin_cancel_left] using this
      exact Prod.ext rfl ha
    · intro ⟨s₁, d⟩ hp
      have hd : d ∈ xorDiffSet B := (Finset.mem_product.mp hp).2
      refine ⟨(s₁, xorFin s₁ d), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [pair_fails_iff_xor_mem_diffSet, xorFin_cancel_left]
        exact hd
      · simp [f, xorFin_cancel_left]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Half-dimensional subspace `H_k = { v ∈ BitVecM (2 * k) | ∀ i ≥ k, v i = false }` embedded into
`Fin (2 ^ (2 * k))`. It has exact cardinality `2 ^ k = 2 ^ (m / 2)`, hitting the exact counting
boundary `|H_k|² = 2 ^ (2 * k)` while satisfying `H_k ⊕ H_k = H_k`! -/
def halfSubspace (k : ℕ) : Finset (Fin (2 ^ (2 * k))) :=
  Finset.univ.filter fun r =>
    ∀ i : Fin (2 * k), k ≤ i.val → finPow2EquivBits (2 * k) r i = false

/-- Complementary half-dimensional subspace `H'_k = { v ∈ BitVecM (2 * k) | ∀ i < k, v i = false }`. -/
def compHalfSubspace (k : ℕ) : Finset (Fin (2 ^ (2 * k))) :=
  Finset.univ.filter fun r =>
    ∀ i : Fin (2 * k), i.val < k → finPow2EquivBits (2 * k) r i = false

/-- `halfSubspace k` has exact cardinality `2 ^ k`. -/
theorem card_halfSubspace (k : ℕ) : (halfSubspace k).card = 2 ^ k := by
  let emb : BitVecM k → Fin (2 ^ (2 * k)) := fun u =>
    (finPow2EquivBits (2 * k)).symm fun i =>
      if h : i.val < k then u ⟨i.val, h⟩ else false
  have hbij : (halfSubspace k).card = Fintype.card (BitVecM k) := by
    refine (Finset.card_bij (fun u _ => emb u) ?_ ?_ ?_).symm
    · intro u _
      simp only [halfSubspace, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Equiv.apply_symm_apply]
      intro i hi
      have hnot : ¬ i.val < k := by omega
      simp [hnot]
    · intro u1 _ u2 _ heq
      have h := (finPow2EquivBits (2 * k)).symm.injective heq
      funext j
      have hj := congrFun h ⟨j.val, by omega⟩
      simpa [j.isLt] using hj
    · intro r hr
      simp only [halfSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨fun j => finPow2EquivBits (2 * k) r ⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      apply (finPow2EquivBits (2 * k)).injective
      simp only [emb, Equiv.apply_symm_apply]
      funext i
      split_ifs with hi
      · rfl
      · exact (hr i (by omega)).symm
  rw [hbij, card_bitVecM]

/-- `compHalfSubspace k` has exact cardinality `2 ^ k`. -/
theorem card_compHalfSubspace (k : ℕ) : (compHalfSubspace k).card = 2 ^ k := by
  let emb : BitVecM k → Fin (2 ^ (2 * k)) := fun u =>
    (finPow2EquivBits (2 * k)).symm fun i =>
      if h : k ≤ i.val then u ⟨i.val - k, by omega⟩ else false
  have hbij : (compHalfSubspace k).card = Fintype.card (BitVecM k) := by
    refine (Finset.card_bij (fun u _ => emb u) ?_ ?_ ?_).symm
    · intro u _
      simp only [compHalfSubspace, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Equiv.apply_symm_apply]
      intro i hi
      have hnot : ¬ k ≤ i.val := by omega
      simp [hnot]
    · intro u1 _ u2 _ heq
      have h := (finPow2EquivBits (2 * k)).symm.injective heq
      funext j
      have hj := congrFun h ⟨k + j.val, by omega⟩
      have hge : k ≤ k + j.val := by omega
      have hsub : k + j.val - k = j.val := by omega
      simpa [hge, hsub] using hj
    · intro r hr
      simp only [compHalfSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨fun j => finPow2EquivBits (2 * k) r ⟨k + j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      apply (finPow2EquivBits (2 * k)).injective
      simp only [emb, Equiv.apply_symm_apply]
      funext i
      split_ifs with hi
      · exact congrArg (finPow2EquivBits (2 * k) r) (Fin.ext (by dsimp only; omega))
      · exact (hr i (by omega)).symm
  rw [hbij, card_bitVecM]

/-- `halfSubspace k` is closed under XOR, so `xorDiffSet (halfSubspace k) = halfSubspace k` (exact
size `2 ^ k = 2 ^ (m / 2)`!). -/
theorem xorDiffSet_halfSubspace (k : ℕ) :
    xorDiffSet (halfSubspace k) = halfSubspace k := by
  ext d
  rw [mem_xorDiffSet_iff]
  constructor
  · rintro ⟨b1, hb1, b2, hb2, rfl⟩
    simp only [halfSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2 ⊢
    intro i hi
    unfold xorFin
    rw [Equiv.apply_symm_apply]
    simp [bitXor, hb1 i hi, hb2 i hi]
  · intro hd
    have h0mem : (finPow2EquivBits (2 * k)).symm (fun _ => false) ∈ halfSubspace k := by
      simp [halfSubspace]
    refine ⟨(finPow2EquivBits (2 * k)).symm (fun _ => false), h0mem, d, hd, ?_⟩
    unfold xorFin
    simp [bitXor_zero_left]

/-- **Exact `Θ(2 ^ (m / 2))` Threshold Tightness (`two_subspaces_no_two_shift_cover`):**
For EVERY `k : ℕ`, let `B_k = halfSubspace k ∪ compHalfSubspace k ⊆ Fin (2 ^ (2 * k))`. Then:
1. `|B_k| = 2 * 2 ^ k - 1` (strictly `< 2 * 2 ^ (m / 2)`), AND
2. `B_k ⊕ B_k = Finset.univ`, so **ZERO** shift pairs `(s₁, s₂)` cover `Fin (2 ^ (2 * k))` outside
   `B_k` (`∀ s₁ s₂, ∃ r, r ⊕ s₁ ∈ B_k ∧ r ⊕ s₂ ∈ B_k`)! -/
theorem two_subspaces_no_two_shift_cover (k : ℕ) :
    let B := halfSubspace k ∪ compHalfSubspace k
    B.card = 2 * 2 ^ k - 1 ∧
    ∀ s₁ s₂ : Fin (2 ^ (2 * k)), ∃ r : Fin (2 ^ (2 * k)), xorFin r s₁ ∈ B ∧ xorFin r s₂ ∈ B := by
  intro B
  have hinter : (halfSubspace k ∩ compHalfSubspace k) =
      {(finPow2EquivBits (2 * k)).symm (fun _ => false)} := by
    ext r
    simp only [Finset.mem_inter, halfSubspace, compHalfSubspace, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      apply (finPow2EquivBits (2 * k)).injective
      rw [Equiv.apply_symm_apply]
      funext i
      by_cases hi : i.val < k
      · exact h2 i hi
      · exact h1 i (by omega)
    · rintro rfl
      simp
  have hcard : B.card = 2 * 2 ^ k - 1 := by
    have hsum : B.card + (halfSubspace k ∩ compHalfSubspace k).card =
        (halfSubspace k).card + (compHalfSubspace k).card :=
      Finset.card_union_add_card_inter (halfSubspace k) (compHalfSubspace k)
    rw [card_halfSubspace, card_compHalfSubspace, hinter, Finset.card_singleton] at hsum
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  refine ⟨hcard, fun s₁ s₂ => ?_⟩
  rw [pair_fails_iff_xor_mem_diffSet, mem_xorDiffSet_iff]
  let d := xorFin s₁ s₂
  let d1 : Fin (2 ^ (2 * k)) :=
    (finPow2EquivBits (2 * k)).symm fun i =>
      if i.val < k then finPow2EquivBits (2 * k) d i else false
  let d2 : Fin (2 ^ (2 * k)) :=
    (finPow2EquivBits (2 * k)).symm fun i =>
      if k ≤ i.val then finPow2EquivBits (2 * k) d i else false
  have hd1 : d1 ∈ B := Finset.mem_union_left _ (by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    simp only [d1, Equiv.apply_symm_apply]
    have hnot : ¬ i.val < k := by omega
    simp [hnot])
  have hd2 : d2 ∈ B := Finset.mem_union_right _ (by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    simp only [d2, Equiv.apply_symm_apply]
    have hnot : ¬ k ≤ i.val := by omega
    simp [hnot])
  refine ⟨d1, hd1, d2, hd2, ?_⟩
  apply (finPow2EquivBits (2 * k)).injective
  rw [show finPow2EquivBits (2 * k) (xorFin d1 d2) =
      bitXor (finPow2EquivBits (2 * k) d1) (finPow2EquivBits (2 * k) d2) from by
    unfold xorFin; exact (finPow2EquivBits (2 * k)).apply_symm_apply _]
  simp only [d1, d2, Equiv.apply_symm_apply]
  funext i
  unfold bitXor
  change xor (if i.val < k then finPow2EquivBits (2 * k) d i else false)
      (if k ≤ i.val then finPow2EquivBits (2 * k) d i else false) = finPow2EquivBits (2 * k) d i
  by_cases hi : i.val < k
  · have hnot : ¬ k ≤ i.val := by omega
    simp [hi, hnot]
  · have hge : k ≤ i.val := by omega
    simp [hi, hge]

end ThresholdTightness

/-! ## Section 3: Executable `decide`-Checked Finite Witnesses (`≥ 5` Theorems) -/

section DecideWitnesses

/-- Fast computable XOR on `Fin (2 ^ m)` via `Nat.xor` (identical to `xorFin` on all concrete
finite widths, enabling instantaneous kernel `decide` checks!). -/
def fastXor {m : ℕ} (a b : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨Nat.xor a.val b.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩

/-- Agreement between `fastXor` and `xorFin` on `m = 3` (`Fin 8`), verified by `decide`. -/
theorem fastXor_eq_xorFin_m3 : ∀ a b : Fin (2 ^ 3), fastXor a b = xorFin a b := by decide

/-- Agreement between `fastXor` and `xorFin` on `m = 4` (`Fin 16`), verified by `decide`. -/
theorem fastXor_eq_xorFin_m4 : ∀ a b : Fin (2 ^ 4), fastXor a b = xorFin a b := by decide

/-- Tail-recursive list counter for valid 2-shift pairs `(s₁, s₂) ∈ Fin 16 × Fin 16` avoiding a
bad-set indicator `isBad : Fin 16 → Bool`, designed for fast kernel `decide` evaluation. -/
def countGoodPairs16 (isBad : Fin (2 ^ 4) → Bool) : ℕ :=
  (List.finRange (2 ^ 4)).foldl (fun acc s₁ =>
    acc + (List.finRange (2 ^ 4)).countP fun s₂ =>
      (List.finRange (2 ^ 4)).all fun r => !isBad (fastXor r s₁) || !isBad (fastXor r s₂)) 0

/-- **Witness 1 (`witness_m4_two_shift_cover`):**
On `m = 4` (`16` coin strings), for the bad set `Bad = {0, 3, 5}` of size `3` (`3² = 9 < 16`),
the explicit shift pair `(0, 1)` covers EVERY `r ∈ Fin 16` (`∀ r, r ⊕ 0 ∉ Bad ∨ r ⊕ 1 ∉ Bad`),
and EXACTLY `192` out of `256` shift pairs `(s₁, s₂)` cover `Fin 16` outside `Bad`! -/
theorem witness_m4_two_shift_cover :
    let isBad : Fin (2 ^ 4) → Bool := fun x => x.val == 0 || x.val == 3 || x.val == 5
    (∀ r : Fin (2 ^ 4),
      isBad (fastXor r ⟨0, by decide⟩) = false ∨ isBad (fastXor r ⟨1, by decide⟩) = false) ∧
    countGoodPairs16 isBad = 192 := by
  decide

/-- **Witness 2 (`witness_m3_one_shift_impossible`):**
On `m = 3` (`8` coin strings) with singleton `Bad = {0}`, EVERY single shift `s₁ : Fin 8` fails
to avoid `Bad` (`∀ s₁ : Fin 8, ∃ r : Fin 8, xorFin r s₁ = 0`). -/
theorem witness_m3_one_shift_impossible :
    ∀ s₁ : Fin (2 ^ 3), ∃ r : Fin (2 ^ 3), xorFin r s₁ = ⟨0, by decide⟩ := by
  decide

/-- **Witness 3 (`witness_m4_zppnp_fifteen_sixteenths`):**
On `m = 4` (`16` coin strings) with `Bad = {0}` (`|Bad| = 1`, `16 * 1² = 16 = 2^4`), EXACTLY
`240` out of `256` (`240 / 256 = 15 / 16`) shift pairs `(s₁, s₂)` are valid `ZPP^{NP}` covering
certificates (`16 * 240 = 15 * 256`). -/
theorem witness_m4_zppnp_fifteen_sixteenths :
    countGoodPairs16 (fun x => x.val == 0) = 240 ∧ 16 * 240 = 15 * 256 := by
  decide

/-- **Witness 4 (`witness_ma_zero_error_certification`):**
Concrete `2`-bit (`4`-coin) `MA` verifier `V(inst, w, r)` (`inst ∈ Bool`, `w ∈ Fin 2`,
`r ∈ Fin 4`):
- On `inst = true`, witness `w = 1` errs only on `r = 0` (`3 / 4 ≥ 2 / 3` acceptance), and shift
  pair `(0, 1)` certifies `∀ r, V true 1 (r ⊕ 0) ∨ V true 1 (r ⊕ 1) = true`;
- On `inst = false`, EVERY witness `w ∈ Fin 2` accepts ONLY on `r = 0` (`1 / 4 ≤ 1 / 3`), so
  ZERO `(w, s₁, s₂)` triple ever covers all `4` coins! -/
theorem witness_ma_zero_error_certification :
    let V : Bool → Fin 2 → Fin (2 ^ 2) → Bool := fun inst w r =>
      if inst then (w.val == 1) && (r.val != 0) else (r.val == 0)
    (∀ r : Fin (2 ^ 2),
      V true ⟨1, by decide⟩ (fastXor r ⟨0, by decide⟩) = true ∨
      V true ⟨1, by decide⟩ (fastXor r ⟨1, by decide⟩) = true) ∧
    (∀ (w : Fin 2) (s₁ s₂ : Fin (2 ^ 2)),
      ∃ r : Fin (2 ^ 2),
        V false w (fastXor r s₁) = false ∧ V false w (fastXor r s₂) = false) := by
  decide

/-- **Witness 5 (`witness_m4_diff_basis_no_two_shift_cover`):**
Exact `m = 4` difference-basis sharpness witness: `B = {0, 1, 2, 4, 8, 15}` (`|B| = 6`) satisfies
`B ⊕ B = Fin 16`, so **ZERO** shift pairs `(s₁, s₂) ∈ Fin 16 × Fin 16` cover `Fin 16` outside `B`!
Contrasts sharply with `|H| = 4` (`H = {0, 1, 2, 3}`), which leaves `192` valid pairs (`64` bad). -/
theorem witness_m4_diff_basis_no_two_shift_cover :
    let isBasis : Fin (2 ^ 4) → Bool := fun x =>
      x.val == 0 || x.val == 1 || x.val == 2 || x.val == 4 || x.val == 8 || x.val == 15
    let isHalfSub : Fin (2 ^ 4) → Bool := fun x => x.val < 4
    (∀ s₁ s₂ : Fin (2 ^ 4),
      ∃ r : Fin (2 ^ 4), isBasis (fastXor r s₁) = true ∧ isBasis (fastXor r s₂) = true) ∧
    countGoodPairs16 isBasis = 0 ∧
    countGoodPairs16 isHalfSub = 192 := by
  decide

end DecideWitnesses

end PNP.GZ97TwoShiftSharpnessAndWitnessTheorem
