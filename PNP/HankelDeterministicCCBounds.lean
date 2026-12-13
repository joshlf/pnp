/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Basic
import PNP.HankelDeterministicCCCore
import PNP.HankelPeriodicExpansionCore

/-!
# Hankel Row-Column Bounds, Symmetric One-Way Communication, & Subword Counts (`AJL03` §§3–4)

This module formalizes the remaining theorems of Section 3 (`Theorems 2–3`, tightness family)
and all of Section 4 (`Theorem 4`, `Corollary 5`, `Theorem 5`) of Jan Arpe, Andreas Jakoby, and
Maciej Liśkiewicz, *"One-Way Communication Complexity of Symmetric Boolean Functions"*
(ECCC TR03-083, `https://eccc.weizmann.ac.il/report/2003/083/`):

1. **Row-Column Equality & Lower Bound (`Theorem 2` `[AJL03-E2]`, `Theorem 3` `[AJL03-E3]`):**
   - Proves **Theorem 2** (`thm2_numRows_eq_numCols_of_lt`): for `m ≤ n + 1` and Hankel `H` with
     `#row(H) < m + 1`, `#row(H) = #col(H)`, explicitly splitting on `#col(H) < n + 1` vs.
     `#col(H) = n + 1` (`[AJL03-E2]`), and exhibits `ajl03_e2_cor4_boundary_witness`.
   - Proves **Theorem 3** (`thm3_numCols_ge_of_full_rows`): for `m ≤ n` and Hankel `H` with
     `#row(H) = m + 1`, `#col(H) ≥ m + 1`, using the `[AJL03-E3]` direct `m₀', m₁', λ'`
     periodicity contradiction on `H'` in Case 2b (`ajl03_e3_full_rows_no_coincidences`).
   - Constructs the exact `(x + y) mod r` Hankel tightness family (`hankelModMat`) attaining
     `#row = m + 1` and `#col = r` for all `r ∈ [m + 1..n + 1]`.
2. **One-Way Communication Applications (`Theorem 4`, `Corollary 5`, `Theorem 5`):**
   - Proves **Theorem 4** (`thm4_hankel_oneWay`): for `m ≤ n` and Hankel `f : [m] × [n] → Alph`,
     `S^{A → B}(f) ≤ S^{B → A}(f)` and equality holds whenever `S^{A → B}(f) < m + 1`.
   - Defines `hammingWeight`, `prefixOnes`, `IsSymmetricTwoParty`, proves permutation invariance
     implies `IsSymmetricTwoParty` (`isSymmetricTwoParty_of_perm_invariant`), and deduces
     **Corollary 5** (`cor5_symmetric_bool_oneWay`) for symmetric Boolean functions.
   - Proves **Theorem 5** (`thm5_subword_count`): for any word `w`, `m ≤ ⌈|w|/2⌉`, and
     `n = |w| - m + 1`, `N_w(n) ≤ N_w(m)` and `N_w(n) < m → N_w(n) = N_w(m)`.
-/

set_option autoImplicit false

namespace PNP.HankelDeterministicCCBounds

open PNP.HankelDeterministicCCCore (Mat commMat rowVec rowEq rowEq_refl rowEq_symm
  rowEq_iff_rowVec_eq numRows numCols numCols_pos numRows_le numCols_le numRows_eq_card_image
  numRows_eq_succ_iff numRows_lt_iff_exists_rowEq numRows_eq_of_rowEq_equiv
  numCols_eq_of_colEq_equiv OneWayAliceProto OneWayBobProto HasOneWayAliceSize
  HasOneWayBobSize oneWayAliceSize oneWayBobSize oneWayAliceSize_spec oneWayAliceSize_le
  oneWayBobSize_eq_swap fact1_oneWayAliceSize_eq_numRows fact1_oneWayBobSize_eq_numCols
  hasOneWayAliceSize_iff_numRows_le hasOneWayBobSize_iff_numCols_le)
open PNP.HankelPeriodicExpansionCore (IsHankel hankelFn hankelFn_eq_of_add isHankel_transpose
  IsPeriodicOn isPeriodicOn_mul hankelM0 hankelM1 hankelLam thm1_hankel_periodicity
  cor3_numRows_eq cor4_numCols_le_numRows lemma4_hankel_expansion)

/-! ## Section 1: `Theorem 2` (`[AJL03-E2]`), `Theorem 3` (`[AJL03-E3]`), & `(x + y) mod r` Family -/

section RowColumnBounds

/-- **Theorem 2 (`thm2_numRows_eq_numCols_of_lt`, enforcing `[AJL03-E2]`):**
Let `m ≤ n + 1` and `H : Mat m n Alph` be Hankel with `#row(H) < m + 1`. Then `#row(H) = #col(H)`.
Explicitly separates `#col(H) < n + 1` (expanded `H̃ᵀ` via `Lemma 4` and `Corollary 4`) from the
`#col(H) = n + 1` boundary case (`m = n + 1`, where `Corollary 4` directly forces `#row(H) = n + 1`). -/
theorem thm2_numRows_eq_numCols_of_lt {m n : Nat} {Alph : Type} [DecidableEq Alph]
    {H : Mat m n Alph} (hm : m ≤ n + 1) (hH : IsHankel H) (hrow : numRows H < m + 1) :
    numRows H = numCols H := by
  have hcol_le_row : numCols H ≤ numRows H := cor4_numCols_le_numRows hm hH hrow
  by_cases hcol_lt : numCols H < n + 1
  · obtain ⟨m', Htilde, hm'_ge, hHtilde, hrow_tilde, hcol_tilde⟩ :=
      lemma4_hankel_expansion hH hrow
    have hrowT_lt : numRows Htilde.transpose < n + 1 := by
      change numCols Htilde < n + 1
      rw [hcol_tilde]
      exact hcol_lt
    have hcor4T := cor4_numCols_le_numRows (by omega : n ≤ m' + 1)
      (isHankel_transpose hHtilde) hrowT_lt
    have hrow_le_col : numRows H ≤ numCols H := by
      calc numRows H = numRows Htilde := hrow_tilde.symm
        _ = numCols Htilde.transpose := rfl
        _ ≤ numRows Htilde.transpose := hcor4T
        _ = numCols Htilde := rfl
        _ = numCols H := hcol_tilde
    omega
  · have hcol_max : numCols H ≤ n + 1 := numCols_le H
    omega

/-- **`[AJL03-E2]` Boundary Witness:** For `m = 1, n = 0` and `H = (0, 0)ᵀ : Mat 1 0 Bool`,
`m ≤ n + 1` and `#row(H) = 1 < 2`, yet `#col(H) = 1 = n + 1`. Hence every expansion `H̃` of `H`
has `#row(H̃ᵀ) = n + 1`, violating `Corollary 4`'s precondition on `H̃ᵀ`, while `#row(H) = #col(H)`
still holds directly via the `[AJL03-E2]` boundary branch. -/
theorem ajl03_e2_cor4_boundary_witness :
    let H : Mat 1 0 Bool := fun _ _ => false
    1 ≤ 0 + 1 ∧ IsHankel H ∧ numRows H < 1 + 1 ∧ numCols H = 0 + 1 ∧ ¬ (numCols H < 0 + 1) ∧
      (∀ (m' : Nat) (Htilde : Mat m' 0 Bool),
        numCols Htilde = numCols H → ¬ (numRows Htilde.transpose < 0 + 1)) ∧
      numRows H = numCols H := by
  refine ⟨by decide, fun _ _ _ _ _ => rfl, by decide, by decide, by decide, ?_, by decide⟩
  intro m' Htilde _hcol hlt
  change numCols Htilde < 1 at hlt
  have hpos : 1 ≤ numCols Htilde := numCols_pos Htilde
  omega

private theorem numCols_dropLast_of_exists_eq {m n' : Nat} {Alph : Type} [DecidableEq Alph]
    {H : Mat m (n' + 1) Alph}
    (hex : ∃ j0 : Fin (n' + 1),
      rowEq H.transpose ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩ ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩) :
    let H' : Mat m n' Alph := fun i j => H i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    numCols H = numCols H' := by
  intro H'
  obtain ⟨j0, hj0⟩ := hex
  let ψ : Fin (n' + 2) → Fin (n' + 1) := fun j =>
    if hj : j.val < n' + 1 then ⟨j.val, hj⟩ else j0
  have hsurj : Function.Surjective ψ := fun j =>
    ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, by
      dsimp only [ψ]
      split_ifs with h
      · rfl
      · exact absurd j.isLt h⟩
  refine numCols_eq_of_colEq_equiv H' H ψ hsurj fun a b => ?_
  have hcol_a : rowEq H.transpose a ⟨(ψ a).val, Nat.lt_succ_of_lt (ψ a).isLt⟩ := by
    by_cases ha : a.val < n' + 1
    · have hψ : ψ a = ⟨a.val, ha⟩ := by
        dsimp only [ψ]
        split_ifs with h
        · rfl
        · exact absurd ha h
      rw [hψ]
      exact rowEq_refl H.transpose _
    · have ha_eq : a = ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩ := by
        apply Fin.ext
        dsimp
        have := a.isLt
        omega
      have hψ : ψ a = j0 := by
        dsimp only [ψ]
        split_ifs with h
        · exact absurd h ha
        · rfl
      rw [hψ, ha_eq]
      exact hj0
  have hcol_b : rowEq H.transpose b ⟨(ψ b).val, Nat.lt_succ_of_lt (ψ b).isLt⟩ := by
    by_cases hb : b.val < n' + 1
    · have hψ : ψ b = ⟨b.val, hb⟩ := by
        dsimp only [ψ]
        split_ifs with h
        · rfl
        · exact absurd hb h
      rw [hψ]
      exact rowEq_refl H.transpose _
    · have hb_eq : b = ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩ := by
        apply Fin.ext
        dsimp
        have := b.isLt
        omega
      have hψ : ψ b = j0 := by
        dsimp only [ψ]
        split_ifs with h
        · exact absurd h hb
        · rfl
      rw [hψ, hb_eq]
      exact hj0
  constructor
  · intro hab i
    have h1 := (hcol_a i).symm
    have h2 := hab i
    have h3 := hcol_b i
    exact h1.trans (h2.trans h3)
  · intro hab i
    have h1 := hcol_a i
    have h2 := hab i
    have h3 := (hcol_b i).symm
    exact h1.trans (h2.trans h3)

private theorem numCols_dropLast_of_distinct {m n' : Nat} {Alph : Type} [DecidableEq Alph]
    {H : Mat m (n' + 1) Alph}
    (hdist : ∀ j0 : Fin (n' + 1),
      ¬ rowEq H.transpose ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩ ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩) :
    let H' : Mat m n' Alph := fun i j => H i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    numCols H = numCols H' + 1 := by
  intro H'
  let jLast : Fin (n' + 2) := ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩
  have hvec_eq : ∀ j : Fin (n' + 1),
      rowVec H'.transpose j = rowVec H.transpose ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun _ => rfl
  have himg : Finset.univ.image (rowVec H.transpose) =
      insert (rowVec H.transpose jLast) (Finset.univ.image (rowVec H'.transpose)) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_insert, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < n' + 1
      · right; exact ⟨⟨j.val, hj⟩, rfl⟩
      · left
        have hj_eq : j = jLast := by
          apply Fin.ext
          dsimp [jLast]
          have := j.isLt
          omega
        rw [hj_eq]
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨jLast, rfl⟩
      · exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, rfl⟩
  have hnotmem : rowVec H.transpose jLast ∉ Finset.univ.image (rowVec H'.transpose) := by
    intro hm
    obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hm
    exact hdist j0 ((rowEq_iff_rowVec_eq H.transpose _ _).mpr hj0.symm)
  rw [numCols, numRows_eq_card_image, himg, Finset.card_insert_of_notMem hnotmem]
  rw [numCols, numRows_eq_card_image]

private theorem thm3_aux {m : Nat} {Alph : Type} [DecidableEq Alph] :
    ∀ (k : Nat) (H : Mat m (m + k) Alph),
      IsHankel H → numRows H = m + 1 → m + 1 ≤ numCols H
  | 0, H, hH, hrow => by
      have hsym : H.transpose = H := by
        ext j i
        exact hH i j j i (Nat.add_comm _ _)
      rw [numCols, hsym, hrow]
  | k + 1, H, hH, hrow => by
      let n' := m + k
      let H' : Mat m n' Alph := fun i j => H i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hH' : IsHankel H' := fun i₁ i₂ j₁ j₂ hadd => hH _ _ _ _ hadd
      have hfn : ∀ z ≤ m + n', hankelFn H' z = hankelFn H z := by
        intro z hz
        by_cases hzn : z ≤ n'
        · have h1 := hankelFn_eq_of_add hH' ⟨0, Nat.zero_lt_succ m⟩ ⟨z, Nat.lt_succ_of_le hzn⟩
          have h2 := hankelFn_eq_of_add hH ⟨0, Nat.zero_lt_succ m⟩ ⟨z, by omega⟩
          simpa [H'] using h1.symm.trans h2
        · have h1 := hankelFn_eq_of_add hH' ⟨z - n', by omega⟩ ⟨n', Nat.lt_succ_self n'⟩
          have h2 := hankelFn_eq_of_add hH ⟨z - n', by omega⟩ ⟨n', by omega⟩
          have hsum : z - n' + n' = z := by omega
          rw [hsum] at h1 h2
          exact h1.symm.trans (h2.trans rfl)
      by_cases hex : ∃ j0 : Fin (n' + 1),
          rowEq H.transpose ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩ ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩
      · have hcol_eq : numCols H = numCols H' := numCols_dropLast_of_exists_eq hex
        obtain ⟨j0, hj0⟩ := hex
        have hrow' : numRows H' = m + 1 := by
          rw [numRows_eq_succ_iff]
          intro i₁ i₂ hij
          refine (numRows_eq_succ_iff H).mp hrow i₁ i₂ fun y => ?_
          by_cases hy : y.val < n' + 1
          · exact hij ⟨y.val, hy⟩
          · have hy_eq : y = ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩ := by
              apply Fin.ext
              dsimp
              have := y.isLt
              omega
            rw [hy_eq]
            have hmid' : H i₁ ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ =
                H i₂ ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ := hij j0
            exact (hj0 i₁).trans (hmid'.trans (hj0 i₂).symm)
        rw [hcol_eq]
        exact thm3_aux k H' hH' hrow'
      · have hdist : ∀ j0 : Fin (n' + 1),
            ¬ rowEq H.transpose ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩
              ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ := fun j0 h => hex ⟨j0, h⟩
        have hcol_succ : numCols H = numCols H' + 1 := numCols_dropLast_of_distinct hdist
        by_cases hrow'_eq : numRows H' = m + 1
        · have ih := thm3_aux k H' hH' hrow'_eq
          omega
        · have hrow'_le : numRows H' ≤ m + 1 := numRows_le H'
          have hrow'_lt : numRows H' < m + 1 := by omega
          have hnot_lt : ¬ numRows H' < m := by
            intro hlt
            obtain ⟨hlam1, _, hm0_le, hm1_le, hm01, hlam_sub, hper, _⟩ :=
              thm1_hankel_periodicity (by omega : m ≤ n' + 1) hH' hrow'_lt
            have hcor3 := cor3_numRows_eq (by omega : m ≤ n' + 1) hH' hrow'_lt
            let m0' := hankelM0 H'
            let m1' := hankelM1 H'
            let lam' := hankelLam H'
            have hlt_m1' : m0' + lam' < m1' := by
              change hankelM0 H' + hankelLam H' < hankelM1 H'
              omega
            let r0 : Fin (m + 1) := ⟨m0', by omega⟩
            let r1 : Fin (m + 1) := ⟨m0' + lam', by omega⟩
            have heq_r01 : rowEq H r0 r1 := by
              intro y
              rw [hankelFn_eq_of_add hH, hankelFn_eq_of_add hH]
              dsimp only [r0, r1]
              have hy := y.isLt
              have h1 := hfn (m0' + y.val) (by omega)
              have h2 := hfn (m0' + lam' + y.val) (by omega)
              rw [← h1, ← h2]
              have hstep := hper.2.2 (m0' + y.val) (by omega) (by dsimp [m0', lam']; omega)
              have harith : m0' + y.val + lam' = m0' + lam' + y.val := by omega
              rw [← harith]
              exact hstep
            have hr_eq := (numRows_eq_succ_iff H).mp hrow r0 r1 heq_r01
            have hval_eq := congrArg Fin.val hr_eq
            dsimp only [r0, r1] at hval_eq
            omega
          have hrow'_m : numRows H' = m := by omega
          have hthm2 := thm2_numRows_eq_numCols_of_lt (by omega : m ≤ n' + 1) hH' hrow'_lt
          rw [hcol_succ, ← hthm2, hrow'_m]

/-- **Theorem 3 (`thm3_numCols_ge_of_full_rows`, enforcing `[AJL03-E3]`):**
Let `m ≤ n` and `H : Mat m n Alph` be Hankel with `#row(H) = m + 1`. Then `#col(H) ≥ m + 1`.
Uses the direct `[AJL03-E3]` `m₀', m₁', λ'` periodicity contradiction on `H'` in Case 2b without
invoking undefined coincidence indices on `H`. -/
theorem thm3_numCols_ge_of_full_rows {m n : Nat} {Alph : Type} [DecidableEq Alph]
    {H : Mat m n Alph} (hm : m ≤ n) (hH : IsHankel H) (hrow : numRows H = m + 1) :
    m + 1 ≤ numCols H := by
  have hk : ∃ k, n = m + k := ⟨n - m, by omega⟩
  obtain ⟨k, rfl⟩ := hk
  exact thm3_aux k H hH hrow

/-- **`[AJL03-E3]` Guard Witness:** When `#row(H) = m + 1`, the coincidence set
`{(i, j) | i < j ∧ i ∼_H j}` is strictly empty, so `m₀, m₁, λ` cannot be extracted from `H`. -/
theorem ajl03_e3_full_rows_no_coincidences {m n : Nat} {Alph : Type} [DecidableEq Alph]
    {H : Mat m n Alph} (hrow : numRows H = m + 1) :
    ∀ i j : Fin (m + 1), i.val < j.val → ¬ rowEq H i j := by
  intro i j hij heq
  have := (numRows_eq_succ_iff H).mp hrow i j heq
  subst this
  omega

/-- The `(x + y) mod r` Hankel tightness matrix from `AJL03` p. 9:
`hankelModMat m n r hr i j = ⟨(i + j) % r, _⟩ : Fin r`. -/
def hankelModMat (m n r : Nat) (hr : 0 < r) : Mat m n (Fin r) :=
  fun i j => ⟨(i.val + j.val) % r, Nat.mod_lt _ hr⟩

/-- `hankelModMat m n r hr` is Hankel. -/
theorem isHankel_hankelModMat (m n r : Nat) (hr : 0 < r) :
    IsHankel (hankelModMat m n r hr) := by
  intro i₁ i₂ j₁ j₂ hadd
  simp only [hankelModMat, hadd]

/-- **Tightness of `Theorem 3` (`ajl03_mod_tightness_family`):**
For `m ≤ n` and every `r ∈ [m + 1..n + 1]`, `hankelModMat m n r` is Hankel with
`#row(H) = m + 1` and `#col(H) = r`. -/
theorem ajl03_mod_tightness_family {m n r : Nat} (_hm : m ≤ n) (hr1 : m + 1 ≤ r) (hr2 : r ≤ n + 1) :
    let H := hankelModMat m n r (by omega)
    IsHankel H ∧ numRows H = m + 1 ∧ numCols H = r := by
  intro H
  refine ⟨isHankel_hankelModMat m n r (by omega), ?_, ?_⟩
  · rw [numRows_eq_succ_iff]
    intro i₁ i₂ heq
    have h0 := congrArg Fin.val (heq ⟨0, Nat.zero_lt_succ n⟩)
    dsimp only [H, hankelModMat] at h0
    simp only [Nat.add_zero] at h0
    have hlt1 : i₁.val < r := by have := i₁.isLt; omega
    have hlt2 : i₂.val < r := by have := i₂.isLt; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h0
    exact Fin.ext h0
  · let modCol : Mat (r - 1) 0 (Fin r) := fun k _ => ⟨k.val, by omega⟩
    let ψ : Fin (n + 1) → Fin ((r - 1) + 1) := fun j => ⟨j.val % r, by
      have := Nat.mod_lt j.val (by omega : 0 < r)
      omega⟩
    have hsurj : Function.Surjective ψ := fun k => by
      refine ⟨⟨k.val, by have := k.isLt; omega⟩, Fin.ext ?_⟩
      dsimp only [ψ]
      exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
    have hcol : numCols H = numRows modCol := by
      rw [numCols]
      refine numRows_eq_of_rowEq_equiv modCol H.transpose ψ hsurj fun j₁ j₂ => ?_
      constructor
      · intro h _
        have h0 := congrArg Fin.val (h ⟨0, Nat.zero_lt_succ m⟩)
        dsimp only [Mat.transpose, H, hankelModMat] at h0
        simp only [Nat.zero_add] at h0
        exact Fin.ext h0
      · intro h i
        have hk := congrArg Fin.val (h ⟨0, Nat.zero_lt_succ 0⟩)
        dsimp only [modCol, ψ] at hk
        apply Fin.ext
        dsimp only [Mat.transpose, H, hankelModMat]
        rw [Nat.add_mod i.val j₁.val, Nat.add_mod i.val j₂.val, hk]
    have hmod_rows : numRows modCol = (r - 1) + 1 := by
      rw [numRows_eq_succ_iff]
      intro k₁ k₂ h
      have hk := congrArg Fin.val (h ⟨0, Nat.zero_lt_succ 0⟩)
      dsimp only [modCol] at hk
      exact Fin.ext hk
    rw [hcol, hmod_rows]
    omega

end RowColumnBounds

/-! ## Section 2: `Theorem 4`, Symmetric Boolean Functions (`Corollary 5`), & `Theorem 5` -/

section Applications

/-- **Theorem 4 (`thm4_hankel_oneWay`):**
Let `m ≤ n` and `f : Fin (m + 1) → Fin (n + 1) → Alph` have a Hankel communication matrix
`IsHankel (commMat f)`. Then:
(a) `S^{A → B}(f) ≤ S^{B → A}(f)` (and `⌈log₂ S^{A → B}(f)⌉ ≤ ⌈log₂ S^{B → A}(f)⌉`).
(b) If `S^{A → B}(f) < m + 1`, then `S^{A → B}(f) = S^{B → A}(f)` (and `⌈log₂⌉` equality). -/
theorem thm4_hankel_oneWay {m n : Nat} {Alph : Type} [DecidableEq Alph]
    {f : Fin (m + 1) → Fin (n + 1) → Alph} (hm : m ≤ n) (hH : IsHankel (commMat f)) :
    oneWayAliceSize f ≤ oneWayBobSize f ∧
      Nat.clog 2 (oneWayAliceSize f) ≤ Nat.clog 2 (oneWayBobSize f) ∧
      (oneWayAliceSize f < m + 1 →
        oneWayAliceSize f = oneWayBobSize f ∧
        Nat.clog 2 (oneWayAliceSize f) = Nat.clog 2 (oneWayBobSize f)) := by
  rw [fact1_oneWayAliceSize_eq_numRows, fact1_oneWayBobSize_eq_numCols]
  have hle : numRows (commMat f) ≤ numCols (commMat f) := by
    by_cases hlt : numRows (commMat f) < m + 1
    · exact le_of_eq (thm2_numRows_eq_numCols_of_lt (by omega) hH hlt)
    · have hmax := numRows_le (commMat f)
      have hfull : numRows (commMat f) = m + 1 := by omega
      rw [hfull]
      exact thm3_numCols_ge_of_full_rows hm hH hfull
  refine ⟨hle, Nat.clog_mono_right 2 hle, fun hlt => ?_⟩
  have heq := thm2_numRows_eq_numCols_of_lt (by omega) hH hlt
  exact ⟨heq, congrArg (Nat.clog 2) heq⟩

/-- Hamming weight (number of `true` bits) of a Boolean vector `x : Fin k → Bool`. -/
def hammingWeight {k : Nat} (x : Fin k → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin k => x i = true)).card

/-- `hammingWeight x ≤ k` for every `x : Fin k → Bool`. -/
theorem hammingWeight_le {k : Nat} (x : Fin k → Bool) : hammingWeight x ≤ k := by
  unfold hammingWeight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Canonical vector `(1, ..., 1, 0, ..., 0)` of length `m` with exactly `k` leading `true` bits. -/
def prefixOnes (k : Nat) {m : Nat} (_hk : k ≤ m) : Fin m → Bool :=
  fun i => decide (i.val < k)

/-- `hammingWeight (prefixOnes k hk) = k`. -/
theorem hammingWeight_prefixOnes (k : Nat) {m : Nat} (hk : k ≤ m) :
    hammingWeight (prefixOnes k hk) = k := by
  unfold hammingWeight prefixOnes
  let S := Finset.univ.filter (fun i : Fin m => decide (i.val < k) = true)
  let g : Fin k → Fin m := fun j => ⟨j.val, by omega⟩
  have himg : S = Finset.univ.image g := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, Finset.mem_image, decide_eq_true_eq, true_and]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  have hinj : Function.Injective g := fun a b h => by
    have hv := congrArg Fin.val h
    dsimp only [g] at hv
    exact Fin.ext hv
  change S.card = k
  rw [himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]

/-- A two-party Boolean function `F : (Fin m → Bool) → (Fin n → Bool) → Bool` is **symmetric**
if its value depends solely on the total Hamming weight `hammingWeight x + hammingWeight y`. -/
def IsSymmetricTwoParty {m n : Nat} (F : (Fin m → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ (x x' : Fin m → Bool) (y y' : Fin n → Bool),
    hammingWeight x + hammingWeight y = hammingWeight x' + hammingWeight y' → F x y = F x' y'

private theorem hammingWeight_append {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) :
    hammingWeight (Fin.append x y) = hammingWeight x + hammingWeight y := by
  unfold hammingWeight
  let S := Finset.univ.filter (fun i : Fin (m + n) => Fin.append x y i = true)
  let S1 := Finset.univ.filter (fun i : Fin m => x i = true)
  let S2 := Finset.univ.filter (fun j : Fin n => y j = true)
  let f1 : Fin m → Fin (m + n) := Fin.castAdd n
  let f2 : Fin n → Fin (m + n) := Fin.natAdd m
  have hunion : S = S1.image f1 ∪ S2.image f2 := by
    ext i
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hi
      by_cases hm : i.val < m
      · left
        refine ⟨⟨i.val, hm⟩, ?_, Fin.ext rfl⟩
        have hcast : Fin.castAdd n ⟨i.val, hm⟩ = i := Fin.ext rfl
        rw [← hcast] at hi
        rw [Fin.append_left] at hi
        exact hi
      · right
        refine ⟨⟨i.val - m, by omega⟩, ?_, Fin.ext (by dsimp [f2]; omega)⟩
        have hnat : Fin.natAdd m ⟨i.val - m, by omega⟩ = i := Fin.ext (by dsimp; omega)
        rw [← hnat] at hi
        rw [Fin.append_right] at hi
        exact hi
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · dsimp only [f1]
        rw [Fin.append_left]
        exact ha
      · dsimp only [f2]
        rw [Fin.append_right]
        exact hb
  have hdisj : Disjoint (S1.image f1) (S2.image f2) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2
    have hv := congrArg Fin.val h
    dsimp [f1, f2] at hv
    omega
  have hinj1 : Function.Injective f1 := Fin.castAdd_injective m n
  have hinj2 : Function.Injective f2 := fun a b h => by
    have hv := congrArg Fin.val h
    dsimp [f2] at hv
    exact Fin.ext (by omega)
  change S.card = S1.card + S2.card
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective S1 hinj1, Finset.card_image_of_injective S2 hinj2]

/-- Every permutation-invariant Boolean function `G : (Fin (m + n) → Bool) → Bool` induces a
`IsSymmetricTwoParty` function `fun x y => G (Fin.append x y)`. -/
theorem isSymmetricTwoParty_of_perm_invariant {m n : Nat}
    (G : (Fin (m + n) → Bool) → Bool)
    (hperm : ∀ (σ : Equiv.Perm (Fin (m + n))) (z : Fin (m + n) → Bool), G (z ∘ σ) = G z) :
    IsSymmetricTwoParty (fun x y => G (Fin.append x y)) := by
  classical
  intro x x' y y' hsum
  let u := Fin.append x y
  let v := Fin.append x' y'
  have hw : hammingWeight u = hammingWeight v := by
    simpa [u, v, hammingWeight_append] using hsum
  let Tu := {i : Fin (m + n) // u i = true}
  let Tv := {i : Fin (m + n) // v i = true}
  let Fu := {i : Fin (m + n) // u i ≠ true}
  let Fv := {i : Fin (m + n) // v i ≠ true}
  have hcardT : Fintype.card Tu = Fintype.card Tv := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun i => u i = true)) (fun _ => by simp),
      Fintype.card_of_subtype (Finset.univ.filter (fun i => v i = true)) (fun _ => by simp)]
    exact hw
  have hcardF : Fintype.card Fu = Fintype.card Fv := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin (m + n) => u i = true)
    have h2 := Fintype.card_subtype_compl (fun i : Fin (m + n) => v i = true)
    change Fintype.card Fu = Fintype.card (Fin (m + n)) - Fintype.card Tu at h1
    change Fintype.card Fv = Fintype.card (Fin (m + n)) - Fintype.card Tv at h2
    omega
  obtain ⟨eT⟩ := Fintype.card_eq.mp hcardT
  obtain ⟨eF⟩ := Fintype.card_eq.mp hcardF
  let σ : Equiv.Perm (Fin (m + n)) :=
    (Equiv.sumCompl (fun i => v i = true)).symm.trans
      ((Equiv.sumCongr eT.symm eF.symm).trans (Equiv.sumCompl (fun i => u i = true)))
  have huv : u ∘ σ = v := by
    funext i
    dsimp only [Function.comp_def, σ, Equiv.trans_apply]
    by_cases hi : v i = true
    · have hsum_eq : (Equiv.sumCompl (fun j => v j = true)).symm i = Sum.inl ⟨i, hi⟩ :=
        Equiv.sumCompl_symm_apply_of_pos (p := fun j => v j = true) hi
      rw [hsum_eq]
      simp only [Equiv.sumCongr_apply, Sum.map_inl]
      change u (eT.symm ⟨i, hi⟩).val = v i
      rw [(eT.symm ⟨i, hi⟩).property, hi]
    · have hsum_eq : (Equiv.sumCompl (fun j => v j = true)).symm i = Sum.inr ⟨i, hi⟩ :=
        Equiv.sumCompl_symm_apply_of_neg (p := fun j => v j = true) hi
      rw [hsum_eq]
      simp only [Equiv.sumCongr_apply, Sum.map_inr]
      change u (eF.symm ⟨i, hi⟩).val = v i
      have hfu := Bool.eq_false_iff.mpr (eF.symm ⟨i, hi⟩).property
      have hfv := Bool.eq_false_iff.mpr hi
      rw [hfu, hfv]
  dsimp only
  change G u = G v
  rw [← huv]
  exact (hperm σ u).symm

/-- Integer weight function `f : [m] × [n] → Bool` associated to a symmetric Boolean function `F`. -/
def symAssocFn {m n : Nat} (F : (Fin m → Bool) → (Fin n → Bool) → Bool) :
    Fin (m + 1) → Fin (n + 1) → Bool :=
  fun x y => F (prefixOnes x.val (Nat.le_of_lt_succ x.isLt))
    (prefixOnes y.val (Nat.le_of_lt_succ y.isLt))

/-- The communication matrix of `symAssocFn F` is Hankel whenever `F` is symmetric. -/
theorem isHankel_symAssocFn {m n : Nat} {F : (Fin m → Bool) → (Fin n → Bool) → Bool}
    (hF : IsSymmetricTwoParty F) : IsHankel (commMat (symAssocFn F)) := by
  intro i₁ i₂ j₁ j₂ hadd
  dsimp only [commMat, symAssocFn]
  apply hF
  rw [hammingWeight_prefixOnes, hammingWeight_prefixOnes,
    hammingWeight_prefixOnes, hammingWeight_prefixOnes]
  exact hadd

private theorem oneWayAliceSize_symAssocFn {m n : Nat}
    {F : (Fin m → Bool) → (Fin n → Bool) → Bool} (hF : IsSymmetricTwoParty F) :
    oneWayAliceSize F = oneWayAliceSize (symAssocFn F) := by
  apply le_antisymm
  · obtain ⟨P, hle, hcomp⟩ := oneWayAliceSize_spec (symAssocFn F)
    refine oneWayAliceSize_le ⟨⟨P.msgCap, P.hPos,
      fun x => P.send ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩,
      fun c y => P.decode c ⟨hammingWeight y, Nat.lt_succ_of_le (hammingWeight_le y)⟩⟩, hle, ?_⟩
    intro x y
    change P.eval ⟨hammingWeight x, _⟩ ⟨hammingWeight y, _⟩ = F x y
    rw [hcomp]
    dsimp only [symAssocFn]
    apply hF
    rw [hammingWeight_prefixOnes, hammingWeight_prefixOnes]
  · obtain ⟨P, hle, hcomp⟩ := oneWayAliceSize_spec F
    refine oneWayAliceSize_le ⟨⟨P.msgCap, P.hPos,
      fun x => P.send (prefixOnes x.val (Nat.le_of_lt_succ x.isLt)),
      fun c y => P.decode c (prefixOnes y.val (Nat.le_of_lt_succ y.isLt))⟩, hle, ?_⟩
    intro x y
    exact hcomp (prefixOnes x.val _) (prefixOnes y.val _)

/-- **Corollary 5 (`cor5_symmetric_bool_oneWay`):**
Let `m ≤ n` and `F : (Fin m → Bool) → (Fin n → Bool) → Bool` be a symmetric Boolean function.
Then:
(a) `S^{A → B}(F) ≤ S^{B → A}(F)` (and `⌈log₂ S^{A → B}(F)⌉ ≤ ⌈log₂ S^{B → A}(F)⌉`).
(b) If `S^{A → B}(F) < m + 1`, then `S^{A → B}(F) = S^{B → A}(F)` (and `⌈log₂⌉` equality). -/
theorem cor5_symmetric_bool_oneWay {m n : Nat} {F : (Fin m → Bool) → (Fin n → Bool) → Bool}
    (hm : m ≤ n) (hF : IsSymmetricTwoParty F) :
    oneWayAliceSize F ≤ oneWayBobSize F ∧
      Nat.clog 2 (oneWayAliceSize F) ≤ Nat.clog 2 (oneWayBobSize F) ∧
      (oneWayAliceSize F < m + 1 →
        oneWayAliceSize F = oneWayBobSize F ∧
        Nat.clog 2 (oneWayAliceSize F) = Nat.clog 2 (oneWayBobSize F)) := by
  have hF_swap : IsSymmetricTwoParty (fun y x => F x y) := fun y y' x x' hsum =>
    hF x x' y y' (by omega)
  have hA : oneWayAliceSize F = oneWayAliceSize (symAssocFn F) :=
    oneWayAliceSize_symAssocFn hF
  have hB : oneWayBobSize F = oneWayBobSize (symAssocFn F) := by
    rw [oneWayBobSize_eq_swap, oneWayBobSize_eq_swap, oneWayAliceSize_symAssocFn hF_swap]
    rfl
  rw [hA, hB]
  exact thm4_hankel_oneWay hm (isHankel_symAssocFn hF)

/-- Deduplicated list of distinct contiguous subwords of length `k` in `w : List Alph`. -/
def subwordsOfLen {Alph : Type} [DecidableEq Alph] (w : List Alph) (k : Nat) : List (List Alph) :=
  if k ≤ w.length then
    ((List.range (w.length + 1 - k)).map (fun i => (w.drop i).take k)).dedup
  else []

/-- Number `N_w(k)` of distinct contiguous subwords of `w` of length `k`. -/
def numSubwords {Alph : Type} [DecidableEq Alph] (w : List Alph) (k : Nat) : Nat :=
  (subwordsOfLen w k).length

/-- Every contiguous subword of `w` of length `k` lies in `subwordsOfLen w k`, and conversely. -/
theorem mem_subwordsOfLen_iff {Alph : Type} [DecidableEq Alph] (w : List Alph) (k : Nat)
    (s : List Alph) :
    s ∈ subwordsOfLen w k ↔ ∃ i : Nat, i + k ≤ w.length ∧ (w.drop i).take k = s := by
  unfold subwordsOfLen
  by_cases hk : k ≤ w.length
  · simp only [hk, ↓reduceIte, List.mem_dedup, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
  · simp only [hk, ↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and]
    intro i hi
    omega

/-- **Theorem 5 (`thm5_subword_count`):**
For any string `w : List Alph`, any `m ≤ ⌈|w|/2⌉` (`m ≤ (w.length + 1) / 2`), and
`n = |w| - m + 1`, we have:
- `N_w(n) ≤ m` and `N_w(n) ≤ N_w(m)`, and
- if `N_w(n) < m`, then `N_w(n) = N_w(m)`. -/
theorem thm5_subword_count {Alph : Type} [DecidableEq Alph] (w : List Alph) (m : Nat)
    (hm : m ≤ (w.length + 1) / 2) :
    let n := w.length - m + 1
    numSubwords w n ≤ m ∧ numSubwords w n ≤ numSubwords w m ∧
      (numSubwords w n < m → numSubwords w n = numSubwords w m) := by
  intro n
  cases m with
  | zero =>
      have hn : n = w.length + 1 := by
        dsimp only [n]
        omega
      have h0 : numSubwords w 0 = 1 := by
        unfold numSubwords
        rw [← List.toFinset_card_of_nodup (by
          unfold subwordsOfLen
          split_ifs
          · exact List.nodup_dedup _
          · exact List.nodup_nil)]
        have hsing : (subwordsOfLen w 0).toFinset = {[]} := by
          ext s
          rw [List.mem_toFinset, mem_subwordsOfLen_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨i, hi, rfl⟩
            simp
          · rintro rfl
            exact ⟨0, Nat.zero_le _, by simp⟩
        rw [hsing, Finset.card_singleton]
      have hn0 : numSubwords w n = 0 := by
        have hgt : ¬ n ≤ w.length := by omega
        unfold numSubwords subwordsOfLen
        simp [hgt]
      rw [hn0, h0]
      exact ⟨Nat.le_refl 0, Nat.zero_le 1, fun h => absurd h (Nat.not_lt_zero 0)⟩
  | succ m' =>
      have hw_pos : 1 ≤ w.length := by omega
      have hm_le_n : m' + 1 ≤ n := by dsimp [n]; omega
      have hn_pos : 1 ≤ n := by omega
      let n' := n - 1
      have hm'_le_n' : m' ≤ n' := by dsimp [n']; omega
      have hlen_sum : m' + n' + 1 = w.length := by dsimp [n', n]; omega
      let H : Mat m' n' Alph := fun i j => w[i.val + j.val]'(by
        have := i.isLt; have := j.isLt; omega)
      have hH : IsHankel H := by
        intro i₁ i₂ j₁ j₂ hadd
        simp only [H, hadd]
      have hrow_sub : ∀ i : Fin (m' + 1),
          rowVec H i = (w.drop i.val).take (n' + 1) := by
        intro i
        let rv := rowVec H i
        let sw := (w.drop i.val).take (n' + 1)
        change rv = sw
        apply List.ext_getElem
        · have hi := i.isLt
          simp only [rv, sw, rowVec, List.length_ofFn, List.length_take, List.length_drop]
          omega
        · intro k hk1 hk2
          have hk : k < n' + 1 := by
            simpa [rv, rowVec] using hk1
          have h1 : rv[k]'hk1 = H i ⟨k, hk⟩ := by
            dsimp only [rv, rowVec]
            exact List.getElem_ofFn hk1
          have h2 : sw[k]'hk2 = w[i.val + k]'(by have := i.isLt; omega) := by
            dsimp only [sw]
            rw [List.getElem_take, List.getElem_drop]
          rw [h1, h2]
      have hcol_sub : ∀ j : Fin (n' + 1),
          rowVec H.transpose j = (w.drop j.val).take (m' + 1) := by
        intro j
        let cv := rowVec H.transpose j
        let sw := (w.drop j.val).take (m' + 1)
        change cv = sw
        apply List.ext_getElem
        · have hj := j.isLt
          simp only [cv, sw, rowVec, List.length_ofFn, List.length_take, List.length_drop]
          omega
        · intro k hk1 hk2
          have hk : k < m' + 1 := by
            simpa [cv, rowVec] using hk1
          have h1 : cv[k]'hk1 = H.transpose j ⟨k, hk⟩ := by
            dsimp only [cv, rowVec]
            exact List.getElem_ofFn hk1
          have h2 : sw[k]'hk2 = w[j.val + k]'(by have := j.isLt; omega) := by
            dsimp only [sw]
            rw [List.getElem_take, List.getElem_drop]
          rw [h1, h2]
          dsimp only [Mat.transpose, H]
          congr 1
          omega
      have hnum_row : numRows H = numSubwords w n := by
        rw [numRows_eq_card_image]
        unfold numSubwords
        rw [← List.toFinset_card_of_nodup (by
          unfold subwordsOfLen
          split_ifs
          · exact List.nodup_dedup _
          · exact List.nodup_nil)]
        congr 1
        ext s
        rw [Finset.mem_image, List.mem_toFinset, mem_subwordsOfLen_iff]
        have hn_eq : n' + 1 = n := by dsimp [n']; omega
        constructor
        · rintro ⟨i, _, rfl⟩
          refine ⟨i.val, by have := i.isLt; omega, ?_⟩
          rw [hrow_sub i, hn_eq]
        · rintro ⟨i, hi, rfl⟩
          have hi_lt : i < m' + 1 := by omega
          refine ⟨⟨i, hi_lt⟩, Finset.mem_univ _, ?_⟩
          rw [hrow_sub ⟨i, hi_lt⟩, hn_eq]
      have hnum_col : numCols H = numSubwords w (m' + 1) := by
        rw [numCols, numRows_eq_card_image]
        unfold numSubwords
        rw [← List.toFinset_card_of_nodup (by
          unfold subwordsOfLen
          split_ifs
          · exact List.nodup_dedup _
          · exact List.nodup_nil)]
        congr 1
        ext s
        rw [Finset.mem_image, List.mem_toFinset, mem_subwordsOfLen_iff]
        constructor
        · rintro ⟨j, _, rfl⟩
          refine ⟨j.val, by have := j.isLt; omega, ?_⟩
          exact (hcol_sub j).symm
        · rintro ⟨j, hj, rfl⟩
          have hj_lt : j < n' + 1 := by omega
          refine ⟨⟨j, hj_lt⟩, Finset.mem_univ _, ?_⟩
          exact hcol_sub ⟨j, hj_lt⟩
      have hmax : numSubwords w n ≤ m' + 1 := by
        rw [← hnum_row]
        exact numRows_le H
      have hle_nm : numSubwords w n ≤ numSubwords w (m' + 1) := by
        rw [← hnum_row, ← hnum_col]
        by_cases hlt : numRows H < m' + 1
        · exact le_of_eq (thm2_numRows_eq_numCols_of_lt (by omega) hH hlt)
        · have hfull : numRows H = m' + 1 := by have := numRows_le H; omega
          rw [hfull]
          exact thm3_numCols_ge_of_full_rows hm'_le_n' hH hfull
      refine ⟨hmax, hle_nm, fun hlt => ?_⟩
      rw [← hnum_row, ← hnum_col]
      rw [← hnum_row] at hlt
      exact thm2_numRows_eq_numCols_of_lt (by omega) hH hlt

end Applications

end PNP.HankelDeterministicCCBounds
