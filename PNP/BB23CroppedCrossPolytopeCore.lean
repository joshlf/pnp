/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BB23ParametricAndDisjointConstructionsCore

/-!
# Cropped Cross-Polytope & Exponential Non-Inheritance (`Q'_n` and `hom(Q'_{n-1})`)

This module builds the cropped cross-polytope family of Steffen Borgwardt and Matthias Brugger,
*Circuits in extended formulations*, *Discrete Optimization* **54** (2024), 100825
(`doi:10.1016/j.disopt.2024.100825`, `arXiv:2208.05467v2`), §3.2 (`Lemma 8` and the exponential
gap ingredient of `Theorem 2`), purely over `ℚ` and `ℕ`:

- `qPrimePoly n` (`δ = 3 / 4`, `n ≥ 2`) with `4 * n * (n - 1)` vertices (`qPrimeVertices_spec`)
  and `2 ^ n` infeasible sign-vector basic solutions (`qPrimeSys_sign_isBasicSol_and_infeasible`).
- Homogenization `homPoly (qPrimeSys d) = homQPrimeLM d '' orthantCone (4 * d * (d - 1))`
  (`d ≥ 2`), where all `2 ^ d` sign-vector circuits fail inheritance from the vertex orthant
  (`homQPrime_circuits_noninherited`).
-/

set_option autoImplicit false

namespace PNP.BB23CroppedCrossPolytopeCore

open scoped Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore
open PNP.BB23NonInheritanceConstructionsCore
open PNP.BB23ParametricAndDisjointConstructionsCore

section ManyNonInheritedCircuits

/-! ### Section 2: `Q'_n`, `Lemma 8`, and Homogenization Non-Inheritance -/

/-- Alternating `{ -1, 1 }^n` sign vector corresponding to `b : Fin n → Bool`. -/
def qPrimeSign {n : ℕ} (b : Fin n → Bool) : Fin n → ℚ :=
  fun i => if b i then 1 else -1

private theorem qPrimeSign_inj {n : ℕ} :
    Function.Injective (qPrimeSign (n := n)) := by
  intro b1 b2 h
  ext i
  have hi := congrFun h i
  simp only [qPrimeSign] at hi
  cases hb1 : b1 i <;> cases hb2 : b2 i <;> simp_all <;> norm_num at hi

private noncomputable def signBitsEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])

private theorem qIdx_lt {n : ℕ} (i : Fin n) : i.val < n + n + 2 ^ n :=
  lt_of_lt_of_le i.isLt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem qIdx_mid {n : ℕ} (i : Fin n) : n + i.val < n + n + 2 ^ n :=
  lt_of_lt_of_le (Nat.add_lt_add_left i.isLt n) (Nat.le_add_right _ _)

private theorem qIdx_sign {n : ℕ} (k : Fin (2 ^ n)) : n + n + k.val < n + n + 2 ^ n :=
  Nat.add_lt_add_left k.isLt _

private noncomputable def qPrimeRow (n : ℕ) (r : Fin (n + n + 2 ^ n)) : Fin n → ℚ :=
  if hr : r.val < n then stdBasis ⟨r.val, hr⟩
  else if _hr2 : r.val < n + n then -stdBasis ⟨r.val - n, by omega⟩
  else qPrimeSign ((signBitsEquiv n).symm ⟨r.val - (n + n),
    Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt _hr2) r.isLt⟩)

/-- Minimal H-representation of the cropped cross-polytope `Q'_n = Q_n ∩ [-3/4, 3/4]^n`. -/
noncomputable def qPrimeSys (n : ℕ) : LinSys 0 (n + n + 2 ^ n) n where
  A := 0
  b := 0
  B := Matrix.of (qPrimeRow n)
  d := fun r => if r.val < n + n then (3 / 4 : ℚ) else 1

/-- Cropped cross-polytope `Q'_n = {x ∈ ℚ^n | (∀ i, |x i| ≤ 3/4) ∧ ∑ i, |x i| ≤ 1}`. -/
def qPrimePoly (n : ℕ) : Set (Fin n → ℚ) :=
  {x | (∀ i : Fin n, |x i| ≤ (3 / 4 : ℚ)) ∧ (∑ i : Fin n, |x i|) ≤ 1}

private theorem qPrimeSys_row_lt (n : ℕ) (i : Fin n) (x : Fin n → ℚ) :
    ((qPrimeSys n).B *ᵥ x) ⟨i.val, qIdx_lt i⟩ = x i ∧
      (qPrimeSys n).d ⟨i.val, qIdx_lt i⟩ = (3 / 4 : ℚ) := by
  refine ⟨?_, by dsimp [qPrimeSys]; rw [ite_eq_left (by omega)]⟩
  change qPrimeRow n ⟨i.val, qIdx_lt i⟩ ⬝ᵥ x = x i
  dsimp only [qPrimeRow]; rw [dite_eq_left i.isLt, stdBasis_dotProduct]

private theorem qPrimeSys_row_mid (n : ℕ) (i : Fin n) (x : Fin n → ℚ) :
    ((qPrimeSys n).B *ᵥ x) ⟨n + i.val, qIdx_mid i⟩ = -x i ∧
      (qPrimeSys n).d ⟨n + i.val, qIdx_mid i⟩ = (3 / 4 : ℚ) := by
  have h1 : ¬ (n + i.val < n) := by omega
  have h2 : n + i.val < n + n := by omega
  refine ⟨?_, by dsimp [qPrimeSys]; rw [ite_eq_left h2]⟩
  change qPrimeRow n ⟨n + i.val, qIdx_mid i⟩ ⬝ᵥ x = -x i
  have heq : (⟨n + i.val - n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
  dsimp only [qPrimeRow]
  rw [dite_eq_right h1, dite_eq_left h2, heq, neg_dotProduct, stdBasis_dotProduct]

private theorem qPrimeSys_row_sign (n : ℕ) (b : Fin n → Bool) (x : Fin n → ℚ) :
    ((qPrimeSys n).B *ᵥ x) ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩ =
        qPrimeSign b ⬝ᵥ x ∧
      (qPrimeSys n).d ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩ = 1 := by
  have h1 : ¬ (n + n + (signBitsEquiv n b).val < n) := by omega
  have h2 : ¬ (n + n + (signBitsEquiv n b).val < n + n) := by omega
  refine ⟨?_, by dsimp [qPrimeSys]; rw [ite_eq_right h2]⟩
  change qPrimeRow n ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩ ⬝ᵥ x =
    qPrimeSign b ⬝ᵥ x
  have heq : (⟨n + n + (signBitsEquiv n b).val - (n + n),
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
        (qIdx_sign (signBitsEquiv n b))⟩ : Fin (2 ^ n)) = signBitsEquiv n b :=
    Fin.ext (by simp)
  dsimp only [qPrimeRow]
  rw [dite_eq_right h1, dite_eq_right h2, heq, (signBitsEquiv n).symm_apply_apply]

private theorem qPrimeSign_dot_le_sum_abs {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℚ) :
    qPrimeSign b ⬝ᵥ x ≤ ∑ i : Fin n, |x i| := by
  refine Finset.sum_le_sum fun i _ => ?_
  change qPrimeSign b i * x i ≤ |x i|
  by_cases hbi : b i = true
  · simp [qPrimeSign, hbi, le_abs_self]
  · simp [qPrimeSign, hbi, neg_le_abs]

private theorem qPrimeSign_decide_dot_eq_sum_abs {n : ℕ} (x : Fin n → ℚ) :
    qPrimeSign (fun i => decide (0 ≤ x i)) ⬝ᵥ x = ∑ i : Fin n, |x i| := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hxi : 0 ≤ x i
  · simp [qPrimeSign, hxi, abs_of_nonneg hxi]
  · simp [qPrimeSign, hxi, abs_of_neg (lt_of_not_ge hxi)]

/-- `(qPrimeSys n).poly` equals `qPrimePoly n`. -/
theorem qPrimeSys_poly (n : ℕ) : (qPrimeSys n).poly = qPrimePoly n := by
  ext x
  simp only [LinSys.poly, qPrimePoly, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx⟩
    refine ⟨fun i => abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · have h := hx ⟨n + i.val, qIdx_mid i⟩
      rw [(qPrimeSys_row_mid n i x).1, (qPrimeSys_row_mid n i x).2] at h; linarith
    · have h := hx ⟨i.val, qIdx_lt i⟩
      rw [(qPrimeSys_row_lt n i x).1, (qPrimeSys_row_lt n i x).2] at h; exact h
    · let b : Fin n → Bool := fun i => decide (0 ≤ x i)
      have h := hx ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩
      rw [(qPrimeSys_row_sign n b x).1, (qPrimeSys_row_sign n b x).2,
        qPrimeSign_decide_dot_eq_sum_abs x] at h
      exact h
  · rintro ⟨habs, hsum⟩
    refine ⟨funext fun r => r.elim0, fun r => ?_⟩
    by_cases hr : r.val < n
    · have hreq : r = ⟨r.val, qIdx_lt ⟨r.val, hr⟩⟩ := rfl
      rw [hreq, (qPrimeSys_row_lt n ⟨r.val, hr⟩ x).1, (qPrimeSys_row_lt n ⟨r.val, hr⟩ x).2]
      exact (abs_le.mp (habs ⟨r.val, hr⟩)).2
    · by_cases hr2 : r.val < n + n
      · let i : Fin n := ⟨r.val - n, by omega⟩
        have hreq : r = ⟨n + i.val, qIdx_mid i⟩ := Fin.ext (by simp [i]; omega)
        rw [hreq, (qPrimeSys_row_mid n i x).1, (qPrimeSys_row_mid n i x).2]
        linarith [(abs_le.mp (habs i)).1]
      · let k : Fin (2 ^ n) := ⟨r.val - (n + n),
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr2) r.isLt⟩
        let b : Fin n → Bool := (signBitsEquiv n).symm k
        have hk : (signBitsEquiv n b).val = r.val - (n + n) := by
          have : signBitsEquiv n b = k := (signBitsEquiv n).apply_symm_apply k
          rw [this]
        have hreq : r = ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩ :=
          Fin.ext (by simp [hk]; omega)
        rw [hreq, (qPrimeSys_row_sign n b x).1, (qPrimeSys_row_sign n b x).2]
        exact (qPrimeSign_dot_le_sum_abs b x).trans hsum

/-- `qPrimePoly n` is rational, bounded, and nonempty. -/
theorem qPrimePoly_props (n : ℕ) :
    IsRationalPolyhedron (qPrimePoly n) ∧ IsBounded (qPrimePoly n) ∧ (qPrimePoly n).Nonempty := by
  refine ⟨qPrimeSys_poly n ▸ (qPrimeSys n).isRationalPolyhedron,
    ⟨1, fun x hx i => le_trans (hx.1 i) (by norm_num)⟩,
    ⟨0, fun i => by simp; norm_num, by simp⟩⟩

/-- `qPrimeSys n` is pointed. -/
theorem qPrimeSys_isPointed (n : ℕ) : IsPointed (qPrimeSys n) := by
  intro y _ hyB
  ext i
  have h := congrFun hyB ⟨i.val, qIdx_lt i⟩
  rw [(qPrimeSys_row_lt n i y).1] at h
  exact h

/-- `qPrimeSys n` is a minimal description of `qPrimePoly n` with full affine dimension `n`
(`n ≥ 2`). -/
theorem qPrimeSys_isMinimalDesc {n : ℕ} (hn : 2 ≤ n) :
    IsMinimalDesc (qPrimePoly n) (qPrimeSys n) ∧ affDir (qPrimePoly n) = ⊤ ∧
      affDim (qPrimePoly n) = n := by
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2n : (2 : ℚ) ≤ n := by exact_mod_cast hn
  let w : Fin (n + n + 2 ^ n) → Fin n → ℚ := fun r =>
    if hr : r.val < n then (3 / 4 : ℚ) • stdBasis ⟨r.val, hr⟩
    else if hr2 : r.val < n + n then -(3 / 4 : ℚ) • stdBasis ⟨r.val - n, by omega⟩
    else (1 / (n : ℚ)) • qPrimeSign ((signBitsEquiv n).symm ⟨r.val - (n + n),
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr2) r.isLt⟩)
  have hxstar : ∀ r : Fin (n + n + 2 ^ n), ((qPrimeSys n).B *ᵥ 0) r < (qPrimeSys n).d r := by
    intro r
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    dsimp [qPrimeSys]; split_ifs <;> norm_num
  have hw_eval : ∀ r : Fin (n + n + 2 ^ n),
      ((qPrimeSys n).B *ᵥ w r) r = (qPrimeSys n).d r ∧
      ∀ s : Fin (n + n + 2 ^ n), s ≠ r → ((qPrimeSys n).B *ᵥ w r) s < (qPrimeSys n).d s := by
    intro r
    by_cases hr : r.val < n
    · let i : Fin n := ⟨r.val, hr⟩
      have hwr : w r = (3 / 4 : ℚ) • stdBasis i := by dsimp [w]; rw [dite_eq_left hr]
      have hreq : r = ⟨i.val, qIdx_lt i⟩ := rfl
      refine ⟨by rw [hwr, hreq, (qPrimeSys_row_lt n i _).1, (qPrimeSys_row_lt n i 0).2]; simp [stdBasis_apply],
        fun s hs => ?_⟩
      rw [hwr]
      by_cases hs1 : s.val < n
      · let j : Fin n := ⟨s.val, hs1⟩
        have hseq : s = ⟨j.val, qIdx_lt j⟩ := rfl
        have hij : j ≠ i := fun h => hs (Fin.ext (congrArg (fun x : Fin n => x.val) h))
        rw [hseq, (qPrimeSys_row_lt n j _).1, (qPrimeSys_row_lt n j 0).2]
        simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply, ite_eq_right hij, mul_zero]; norm_num
      · by_cases hs2 : s.val < n + n
        · let j : Fin n := ⟨s.val - n, by omega⟩
          have hseq : s = ⟨n + j.val, qIdx_mid j⟩ := Fin.ext (by simp [j]; omega)
          rw [hseq, (qPrimeSys_row_mid n j _).1, (qPrimeSys_row_mid n j 0).2]
          simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]; split_ifs <;> norm_num
        · let k : Fin (2 ^ n) := ⟨s.val - (n + n),
            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs2) s.isLt⟩
          let b := (signBitsEquiv n).symm k
          have hk : (signBitsEquiv n b).val = s.val - (n + n) := by
            have := (signBitsEquiv n).apply_symm_apply k; rw [this]
          have hseq : s = ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩ :=
            Fin.ext (by simp [hk]; omega)
          rw [hseq, (qPrimeSys_row_sign n b _).1, (qPrimeSys_row_sign n b 0).2,
            dotProduct_smul, dotProduct_stdBasis, smul_eq_mul]
          simp only [qPrimeSign]; split_ifs <;> norm_num
    · by_cases hr2 : r.val < n + n
      · let i : Fin n := ⟨r.val - n, by omega⟩
        have hwr : w r = -(3 / 4 : ℚ) • stdBasis i := by
          dsimp [w]; rw [dite_eq_right hr, dite_eq_left hr2]
        have hreq : r = ⟨n + i.val, qIdx_mid i⟩ := Fin.ext (by simp [i]; omega)
        refine ⟨by
            rw [hwr, hreq, (qPrimeSys_row_mid n i _).1, (qPrimeSys_row_mid n i 0).2]
            simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte, mul_one, neg_neg],
          fun s hs => ?_⟩
        rw [hwr]
        by_cases hs1 : s.val < n
        · let j : Fin n := ⟨s.val, hs1⟩
          have hseq : s = ⟨j.val, qIdx_lt j⟩ := rfl
          rw [hseq, (qPrimeSys_row_lt n j _).1, (qPrimeSys_row_lt n j 0).2]
          simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]; split_ifs <;> norm_num
        · by_cases hs2 : s.val < n + n
          · let j : Fin n := ⟨s.val - n, by omega⟩
            have hseq : s = ⟨n + j.val, qIdx_mid j⟩ := Fin.ext (by simp [j]; omega)
            have hij : j ≠ i := fun h => hs (Fin.ext (by have := congrArg Fin.val h; simp [i, j] at this; omega))
            rw [hseq, (qPrimeSys_row_mid n j _).1, (qPrimeSys_row_mid n j 0).2]
            simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply, ite_eq_right hij,
              mul_zero, neg_zero]; norm_num
          · let k : Fin (2 ^ n) := ⟨s.val - (n + n),
              Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs2) s.isLt⟩
            let b := (signBitsEquiv n).symm k
            have hk : (signBitsEquiv n b).val = s.val - (n + n) := by
              have := (signBitsEquiv n).apply_symm_apply k; rw [this]
            have hseq : s = ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩ :=
              Fin.ext (by simp [hk]; omega)
            rw [hseq, (qPrimeSys_row_sign n b _).1, (qPrimeSys_row_sign n b 0).2,
              dotProduct_smul, dotProduct_stdBasis, smul_eq_mul]
            simp only [qPrimeSign]; split_ifs <;> norm_num
      · let kr : Fin (2 ^ n) := ⟨r.val - (n + n),
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr2) r.isLt⟩
        let b := (signBitsEquiv n).symm kr
        have hb_eq : (signBitsEquiv n b).val = r.val - (n + n) := by
          have := (signBitsEquiv n).apply_symm_apply kr; rw [this]
        have hwr : w r = (1 / (n : ℚ)) • qPrimeSign b := by
          dsimp [w]; rw [dite_eq_right hr, dite_eq_right hr2]
        have hreq : r = ⟨n + n + (signBitsEquiv n b).val, qIdx_sign (signBitsEquiv n b)⟩ :=
          Fin.ext (by simp [hb_eq]; omega)
        have hself : qPrimeSign b ⬝ᵥ qPrimeSign b = (n : ℚ) := by
          trans ∑ _i : Fin n, (1 : ℚ)
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [qPrimeSign]; split_ifs <;> ring
          · simp
        refine ⟨?_, fun s hs => ?_⟩
        · rw [hwr, hreq, (qPrimeSys_row_sign n b _).1, (qPrimeSys_row_sign n b 0).2,
            dotProduct_smul, hself, smul_eq_mul]
          field_simp [ne_of_gt hn_pos]
        · rw [hwr]
          have h1n_pos : 0 < (1 : ℚ) / n := by positivity
          have h1n_lt : (1 : ℚ) / n < 3 / 4 := by
            rw [div_lt_div_iff₀ hn_pos (by norm_num)]; linarith
          by_cases hs1 : s.val < n
          · let j : Fin n := ⟨s.val, hs1⟩
            have hseq : s = ⟨j.val, qIdx_lt j⟩ := rfl
            rw [hseq, (qPrimeSys_row_lt n j _).1, (qPrimeSys_row_lt n j 0).2]
            simp only [Pi.smul_apply, smul_eq_mul, qPrimeSign]
            split_ifs <;> simp only [mul_one, mul_neg_one] <;> linarith
          · by_cases hs2 : s.val < n + n
            · let j : Fin n := ⟨s.val - n, by omega⟩
              have hseq : s = ⟨n + j.val, qIdx_mid j⟩ := Fin.ext (by simp [j]; omega)
              rw [hseq, (qPrimeSys_row_mid n j _).1, (qPrimeSys_row_mid n j 0).2]
              simp only [Pi.smul_apply, smul_eq_mul, qPrimeSign]
              split_ifs <;> simp only [mul_one, mul_neg_one, neg_neg] <;> linarith
            · let ks : Fin (2 ^ n) := ⟨s.val - (n + n),
                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs2) s.isLt⟩
              let b' := (signBitsEquiv n).symm ks
              have hb'_eq : (signBitsEquiv n b').val = s.val - (n + n) := by
                have := (signBitsEquiv n).apply_symm_apply ks; rw [this]
              have hseq : s = ⟨n + n + (signBitsEquiv n b').val, qIdx_sign (signBitsEquiv n b')⟩ :=
                Fin.ext (by simp [hb'_eq]; omega)
              have hne_b : b' ≠ b := by
                intro hbb'
                apply hs; ext
                have h := congrArg (fun u => (signBitsEquiv n u).val) hbb'
                rw [hb'_eq, hb_eq] at h; omega
              obtain ⟨k, hkb⟩ : ∃ k : Fin n, b' k ≠ b k := by
                by_contra hno; push Not at hno; exact hne_b (funext hno)
              rw [hseq, (qPrimeSys_row_sign n b' _).1, (qPrimeSys_row_sign n b' 0).2,
                dotProduct_smul, smul_eq_mul]
              have hsum_le : qPrimeSign b' ⬝ᵥ qPrimeSign b ≤ (n : ℚ) - 2 := by
                change (∑ i : Fin n, qPrimeSign b' i * qPrimeSign b i) ≤ (n : ℚ) - 2
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
                have hk_neg : qPrimeSign b' k * qPrimeSign b k = -1 := by
                  simp only [qPrimeSign]
                  by_cases hb1 : b' k = true <;> by_cases hb2 : b k = true
                  · exfalso; exact hkb (by rw [hb1, hb2])
                  · simp [hb1, hb2]
                  · simp [hb1, hb2]
                  · exfalso; exact hkb (by simp [hb1, hb2])
                have hrest : (∑ i ∈ Finset.univ.erase k, qPrimeSign b' i * qPrimeSign b i) ≤
                    (Finset.univ.erase k).card := by
                  calc (∑ i ∈ Finset.univ.erase k, qPrimeSign b' i * qPrimeSign b i)
                      ≤ ∑ _i ∈ Finset.univ.erase k, (1 : ℚ) := by
                        refine Finset.sum_le_sum fun i _ => ?_
                        simp only [qPrimeSign]; split_ifs <;> norm_num
                    _ = ((Finset.univ.erase k).card : ℚ) := by simp
                have hcard : ((Finset.univ.erase k).card : ℚ) = (n : ℚ) - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
                  have hn1 : 1 ≤ n := by omega
                  rw [Nat.cast_sub hn1]; simp
                linarith
              have hmul_le : (1 : ℚ) / n * (qPrimeSign b' ⬝ᵥ qPrimeSign b) ≤ (1 : ℚ) / n * ((n : ℚ) - 2) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
              have hlt1 : (1 : ℚ) / n * ((n : ℚ) - 2) < 1 := by
                rw [one_div, inv_mul_lt_iff₀ hn_pos]; linarith
              linarith
  have h := isMinimalDesc_of_fullDim_strict_witness (qPrimeSys n) 0 hxstar w hw_eval
  rwa [qPrimeSys_poly] at h

/-- Vertex template `(±3/4) e_a + (±1/4) e_b` (`a ≠ b`) of `qPrimePoly n`. -/
def qPrimeVertex {n : ℕ} (a b : Fin n) (sa sb : Bool) : Fin n → ℚ :=
  (if sa then (3 / 4 : ℚ) else -3 / 4) • stdBasis a +
    (if sb then (1 / 4 : ℚ) else -1 / 4) • stdBasis b

private theorem qPrimeVertex_mem {n : ℕ} {a b : Fin n} (hab : a ≠ b) (sa sb : Bool) :
    qPrimeVertex a b sa sb ∈ qPrimePoly n := by
  have heval : ∀ i : Fin n, |qPrimeVertex a b sa sb i| =
      if i = a then (3 / 4 : ℚ) else if i = b then (1 / 4 : ℚ) else 0 := fun i => by
    simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    by_cases hia : i = a
    · subst hia
      simp only [eq_self, ↓reduceIte, ite_eq_right hab, mul_one, mul_zero, add_zero]
      cases sa <;> norm_num
    · by_cases hib : i = b
      · subst hib
        simp only [eq_self, ↓reduceIte, ite_eq_right hia, mul_zero, mul_one, zero_add]
        cases sb <;> norm_num
      · simp only [ite_eq_right hia, ite_eq_right hib, mul_zero, add_zero, abs_zero]
  refine ⟨fun i => by rw [heval i]; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => heval i,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : (∑ i ∈ (Finset.univ.erase a).erase b,
      if i = a then (3 / 4 : ℚ) else if i = b then (1 / 4 : ℚ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
        ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl, hrest]; norm_num

private theorem qPrimeVertex_inj {n : ℕ} {a1 b1 a2 b2 : Fin n} (h1 : a1 ≠ b1) (h2 : a2 ≠ b2)
    {sa1 sb1 sa2 sb2 : Bool} (heq : qPrimeVertex a1 b1 sa1 sb1 = qPrimeVertex a2 b2 sa2 sb2) :
    a1 = a2 ∧ b1 = b2 ∧ sa1 = sa2 ∧ sb1 = sb2 := by
  have heval1 : ∀ (a b : Fin n) (sa sb : Bool) (i : Fin n), a ≠ b →
      |qPrimeVertex a b sa sb i| = if i = a then (3 / 4 : ℚ) else if i = b then 1 / 4 else 0 :=
    fun a b sa sb i hab => by
      simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
      by_cases hia : i = a
      · subst hia
        simp only [eq_self, ↓reduceIte, ite_eq_right hab, mul_one, mul_zero, add_zero]
        cases sa <;> norm_num
      · by_cases hib : i = b
        · subst hib
          simp only [eq_self, ↓reduceIte, ite_eq_right hia, mul_zero, mul_one, zero_add]
          cases sb <;> norm_num
        · simp only [ite_eq_right hia, ite_eq_right hib, mul_zero, add_zero, abs_zero]
  have ha : a1 = a2 := by
    have h := congrArg abs (congrFun heq a1)
    rw [heval1 a1 b1 sa1 sb1 a1 h1, heval1 a2 b2 sa2 sb2 a1 h2] at h
    by_contra hne
    simp [hne] at h; split_ifs at h <;> norm_num at h
  subst ha
  have hb : b1 = b2 := by
    have h := congrArg abs (congrFun heq b1)
    rw [heval1 a1 b1 sa1 sb1 b1 h1, heval1 a1 b2 sa2 sb2 b1 h2] at h
    by_contra hne
    simp [h1.symm, hne] at h
  subst hb
  have hsa : sa1 = sa2 := by
    have h := congrFun heq a1
    simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
      eq_self, ↓reduceIte, ite_eq_right h1, mul_one, mul_zero, add_zero] at h
    cases sa1 <;> cases sa2 <;> norm_num at h <;> rfl
  have hsb : sb1 = sb2 := by
    have h := congrFun heq b1
    simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
      eq_self, ↓reduceIte, ite_eq_right h1.symm, mul_zero, mul_one, zero_add] at h
    cases sb1 <;> cases sb2 <;> norm_num at h <;> rfl
  exact ⟨rfl, rfl, hsa, hsb⟩

/-- **BB23 Lemma 8 (Vertices):** The vertices of `qPrimePoly n` (`n ≥ 2`) are precisely the
`4 * n * (n - 1)` vectors `qPrimeVertex a b sa sb` (`a ≠ b`). -/
theorem qPrimePoly_isVertex_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℚ) :
    IsVertex (qPrimePoly n) v ↔
      ∃ a b : Fin n, a ≠ b ∧ ∃ sa sb : Bool, v = qPrimeVertex a b sa sb := by
  constructor
  · intro hv
    have hvP := hv.1
    have h_at_most_one : ∀ a b : Fin n, a ≠ b → |v a| = 3 / 4 → |v b| < 3 / 4 := by
      intro a b hab ha
      have hle : |v a| + |v b| ≤ ∑ i : Fin n, |v i| := by
        rw [← Finset.add_sum_erase _ (fun i => |v i|) (Finset.mem_univ a)]
        linarith [Finset.single_le_sum (fun i _ => abs_nonneg (v i))
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      exact lt_of_le_of_ne (hvP.1 b) fun hb => by linarith [hvP.2]
    have hsum1 : (∑ i : Fin n, |v i|) = 1 := by
      by_contra hne
      have hlt : (∑ i : Fin n, |v i|) < 1 := lt_of_le_of_ne hvP.2 hne
      obtain ⟨j, hj⟩ : ∃ j : Fin n, |v j| < 3 / 4 := by
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
        by_cases h0 : |v i0| = 3 / 4
        · exact ⟨i1, h_at_most_one i0 i1 hne01 h0⟩
        · exact ⟨i0, lt_of_le_of_ne (hvP.1 i0) h0⟩
      let eps : ℚ := min (3 / 4 - |v j|) (1 - ∑ i : Fin n, |v i|) / 2
      have heps : 0 < eps := by
        have h1 : 0 < min (3 / 4 - |v j|) (1 - ∑ i : Fin n, |v i|) :=
          lt_min (sub_pos.mpr hj) (sub_pos.mpr hlt)
        dsimp [eps]; linarith
      have hmem_pm : ∀ s : ℚ, |s| = eps → v + s • stdBasis j ∈ qPrimePoly n := by
        intro s hs
        have htri : ∀ i : Fin n, |v i + s * stdBasis j i| ≤
            |v i| + (if i = j then eps else 0) := fun i => by
          rw [stdBasis_apply]; by_cases hij : i = j
          · subst hij; simp only [mul_one, ↓reduceIte]; exact (abs_add_le _ _).trans_eq (by rw [hs])
          · simp [hij]
        refine ⟨fun i => ?_, ?_⟩
        · have hi := htri i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte] at hi
            dsimp [eps] at hi
            linarith [min_le_left (3 / 4 - |v i|) (1 - ∑ k : Fin n, |v k|)]
          · simp only [hij, ↓reduceIte, add_zero] at hi; exact hi.trans (hvP.1 i)
        · calc (∑ i : Fin n, |(v + s • stdBasis j) i|)
              ≤ ∑ i : Fin n, (|v i| + if i = j then eps else 0) :=
                Finset.sum_le_sum fun i _ => htri i
            _ = (∑ i : Fin n, |v i|) + eps := by rw [Finset.sum_add_distrib]; simp
            _ ≤ 1 := by
                dsimp [eps]; linarith [min_le_right (3 / 4 - |v j|) (1 - ∑ k : Fin n, |v k|)]
      have hpm : v + eps • stdBasis j ∈ qPrimePoly n ∧
          v - eps • stdBasis j ∈ qPrimePoly n :=
        ⟨hmem_pm eps (abs_of_pos heps), by
          simpa [sub_eq_add_neg, neg_smul] using hmem_pm (-eps) (by rw [abs_neg, abs_of_pos heps])⟩
      have hd0 := vertex_no_midpoint_step hv hpm.1 hpm.2
      exact absurd ((smul_eq_zero.mp hd0).resolve_left heps.ne') (stdBasis_ne_zero j)
    have h_abs_pair_step : ∀ a b : Fin n, a ≠ b → 0 < |v a| → |v a| < 3 / 4 →
        0 < |v b| → |v b| < 3 / 4 → False := by
      intro a b hab ha_pos ha_lt hb_pos hb_lt
      let sa : ℚ := if 0 ≤ v a then 1 else -1
      let sb : ℚ := if 0 ≤ v b then 1 else -1
      let m1 := min |v a| |v b|
      let m2 := min (3 / 4 - |v a|) (3 / 4 - |v b|)
      let eps := min m1 m2 / 2
      have heps_pos : 0 < eps := by
        have hm1 : 0 < m1 := lt_min ha_pos hb_pos
        have hm2 : 0 < m2 := lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr hb_lt)
        dsimp [eps]; linarith [lt_min hm1 hm2]
      have hm1_le : eps ≤ |v a| ∧ eps ≤ |v b| := by
        dsimp [eps, m1]
        exact ⟨by linarith [min_le_left m1 m2, min_le_left |v a| |v b|],
          by linarith [min_le_left m1 m2, min_le_right |v a| |v b|]⟩
      have hm2_le : eps ≤ 3 / 4 - |v a| ∧ eps ≤ 3 / 4 - |v b| := by
        dsimp [eps, m2]
        exact ⟨by linarith [min_le_right m1 m2, min_le_left (3 / 4 - |v a|) (3 / 4 - |v b|)],
          by linarith [min_le_right m1 m2, min_le_right (3 / 4 - |v a|) (3 / 4 - |v b|)]⟩
      have hcoord_abs : ∀ (t : Fin n) (sg δ : ℚ), (sg = 1 ∨ sg = -1) →
          (0 ≤ v t ↔ sg = 1) → |δ| ≤ |v t| → |v t + δ * sg| = |v t| + δ := by
        intro t sg δ hsg hiff hdl
        rcases hsg with rfl | rfl
        · have h0 : 0 ≤ v t := hiff.mpr rfl
          rw [mul_one]
          rw [abs_of_nonneg h0] at hdl ⊢
          rw [abs_of_nonneg (by linarith [(abs_le.mp hdl).1])]
        · have h0 : v t < 0 := lt_of_not_ge fun h => by have := hiff.mp h; norm_num at this
          rw [mul_neg_one]
          rw [abs_of_neg h0] at hdl ⊢
          rw [abs_of_nonpos (by linarith [(abs_le.mp hdl).1])]; ring
      let d := sa • stdBasis a - sb • stdBasis b
      have hmem_pm : ∀ t : ℚ, |t| = eps → v + t • d ∈ qPrimePoly n := by
        intro t ht
        have ha_eq : |(v + t • d) a| = |v a| + t := by
          have ha' : (v + t • d) a = v a + t * sa := by
            simp [d, stdBasis_apply, hab]
          rw [ha']
          exact hcoord_abs a sa t (by dsimp [sa]; split_ifs <;> simp)
            (by dsimp [sa]; split_ifs with h0 <;> simp [h0]; norm_num)
            (by rw [ht]; exact hm1_le.1)
        have hb_eq : |(v + t • d) b| = |v b| - t := by
          have hb' : (v + t • d) b = v b + (-t) * sb := by
            simp [d, stdBasis_apply, hab.symm]
          rw [hb']
          have h := hcoord_abs b sb (-t) (by dsimp [sb]; split_ifs <;> simp)
            (by dsimp [sb]; split_ifs with h0 <;> simp [h0]; norm_num)
            (by rw [abs_neg, ht]; exact hm1_le.2)
          linarith
        have hot : ∀ i : Fin n, i ≠ a → i ≠ b → |(v + t • d) i| = |v i| := by
          intro i hia hib
          simp [d, stdBasis_apply, hia, hib]
        refine ⟨fun i => ?_, ?_⟩
        · by_cases hia : i = a
          · subst hia; rw [ha_eq]; linarith [(abs_le.mp (le_of_eq ht)).2, hm2_le.1]
          · by_cases hib : i = b
            · subst hib; rw [hb_eq]; linarith [(abs_le.mp (le_of_eq ht)).1, hm2_le.2]
            · rw [hot i hia hib]; exact hvP.1 i
        · have hsum_v : (∑ i : Fin n, |v i|) = |v a| + |v b| +
              ∑ i ∈ (Finset.univ.erase a).erase b, |v i| := by
            rw [← Finset.add_sum_erase _ (fun i => |v i|) (Finset.mem_univ a),
              ← Finset.add_sum_erase _ (fun i => |v i|)
                (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
            ring
          have hsum_x : (∑ i : Fin n, |(v + t • d) i|) = |(v + t • d) a| + |(v + t • d) b| +
              ∑ i ∈ (Finset.univ.erase a).erase b, |(v + t • d) i| := by
            rw [← Finset.add_sum_erase _ (fun i => |(v + t • d) i|) (Finset.mem_univ a),
              ← Finset.add_sum_erase _ (fun i => |(v + t • d) i|)
                (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
            ring
          have hrest : (∑ i ∈ (Finset.univ.erase a).erase b, |(v + t • d) i|) =
              ∑ i ∈ (Finset.univ.erase a).erase b, |v i| := by
            refine Finset.sum_congr rfl fun i hi => hot i
              (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              (Finset.mem_erase.mp hi).1
          rw [hsum_x, ha_eq, hb_eq, hrest]
          linarith [hsum_v, hsum1]
      have hd0 := vertex_no_midpoint_step hv (hmem_pm eps (abs_of_pos heps_pos)) (by
        simpa [sub_eq_add_neg, neg_smul] using hmem_pm (-eps) (by rw [abs_neg, abs_of_pos heps_pos]))
      have hd_zero := (smul_eq_zero.mp hd0).resolve_left heps_pos.ne'
      have hda := congrFun hd_zero a
      simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, eq_self, ↓reduceIte,
        ite_eq_right hab, mul_one, mul_zero, sub_zero] at hda
      dsimp [sa] at hda; split_ifs at hda <;> norm_num at hda
    obtain ⟨a, ha⟩ : ∃ a : Fin n, |v a| = 3 / 4 := by
      by_contra hno; push Not at hno
      have hall_lt : ∀ i : Fin n, |v i| < 3 / 4 := fun i => lt_of_le_of_ne (hvP.1 i) (hno i)
      obtain ⟨a, ha_nz⟩ : ∃ a : Fin n, v a ≠ 0 := by
        by_contra h0; push Not at h0
        have : (∑ i : Fin n, |v i|) = 0 := Finset.sum_eq_zero fun i _ => by simp [h0 i]
        linarith [hsum1]
      have hrem : 1 / 4 < ∑ i ∈ Finset.univ.erase a, |v i| := by
        rw [← Finset.add_sum_erase _ (fun i => |v i|) (Finset.mem_univ a)] at hsum1
        linarith [hall_lt a]
      obtain ⟨b, hb_mem, hb_nz⟩ : ∃ b ∈ Finset.univ.erase a, v b ≠ 0 := by
        by_contra h0; push Not at h0
        have : (∑ i ∈ Finset.univ.erase a, |v i|) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [h0 i hi]
        linarith [hrem]
      exact h_abs_pair_step a b (Finset.mem_erase.mp hb_mem).1.symm
        (abs_pos.mpr ha_nz) (hall_lt a) (abs_pos.mpr hb_nz) (hall_lt b)
    have hrem_sum : (∑ i ∈ Finset.univ.erase a, |v i|) = 1 / 4 := by
      rw [← Finset.add_sum_erase _ (fun i => |v i|) (Finset.mem_univ a)] at hsum1
      linarith
    have hrem_le : ∀ i : Fin n, i ≠ a → |v i| ≤ 1 / 4 := fun i hia => by
      have := Finset.single_le_sum (fun j _ => abs_nonneg (v j))
        (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩)
      linarith
    obtain ⟨b, hba, hb_eq⟩ : ∃ b : Fin n, b ≠ a ∧ |v b| = 1 / 4 := by
      obtain ⟨b, hb_mem, hb_nz⟩ : ∃ b ∈ Finset.univ.erase a, v b ≠ 0 := by
        by_contra h0; push Not at h0
        have : (∑ i ∈ Finset.univ.erase a, |v i|) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [h0 i hi]
        linarith
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      have hrest0 : ∀ c : Fin n, c ≠ a → c ≠ b → v c = 0 := fun c hca hcb => by
        by_contra hcnz
        exact h_abs_pair_step b c hcb.symm (abs_pos.mpr hb_nz)
          (by linarith [hrem_le b hba]) (abs_pos.mpr hcnz) (by linarith [hrem_le c hca])
      have hb_abs : |v b| = 1 / 4 := by
        have hsum_er := hrem_sum
        rw [← Finset.add_sum_erase _ (fun i => |v i|) hb_mem] at hsum_er
        have hz : (∑ c ∈ (Finset.univ.erase a).erase b, |v c|) = 0 :=
          Finset.sum_eq_zero fun c hc => by
            simp [hrest0 c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
              (Finset.mem_erase.mp hc).1]
        linarith
      exact ⟨b, hba, hb_abs⟩
    have hzero_rest : ∀ i : Fin n, i ≠ a → i ≠ b → v i = 0 := fun i hia hib => by
      have hsum_er := hrem_sum
      rw [← Finset.add_sum_erase _ (fun j => |v j|)
        (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)] at hsum_er
      have hz : (∑ j ∈ (Finset.univ.erase a).erase b, |v j|) = 0 := by linarith
      have hi_in : i ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩
      have hi0 : |v i| ≤ 0 := by
        have := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) hi_in
        linarith
      exact abs_nonpos_iff.mp hi0
    refine ⟨a, b, hba.symm, decide (0 ≤ v a), decide (0 ≤ v b), ?_⟩
    ext i
    simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    by_cases hia : i = a
    · subst hia
      simp only [eq_self, ↓reduceIte, ite_eq_right hba.symm, mul_one, mul_zero, add_zero]
      by_cases h0 : 0 ≤ v i
      · rw [decide_eq_true h0]; rw [abs_of_nonneg h0] at ha; simp [ha]
      · rw [abs_of_neg (lt_of_not_ge h0)] at ha; simp [h0]; linarith
    · by_cases hib : i = b
      · subst hib
        simp only [eq_self, ↓reduceIte, ite_eq_right hia, mul_zero, mul_one, zero_add]
        by_cases h0 : 0 ≤ v i
        · rw [decide_eq_true h0]; rw [abs_of_nonneg h0] at hb_eq; simp [hb_eq]
        · rw [abs_of_neg (lt_of_not_ge h0)] at hb_eq; simp [h0]; linarith
      · simp [hia, hib, hzero_rest i hia hib]
  · rintro ⟨a, b, hab, sa, sb, rfl⟩
    refine ⟨qPrimeVertex_mem hab sa sb, Set.singleton_subset_iff.mpr (qPrimeVertex_mem hab sa sb),
      Or.inr ⟨(if sa then (3 : ℚ) else -3) • stdBasis a + (if sb then (1 : ℚ) else -1) • stdBasis b,
        5 / 2, fun x hx => ?_, ?_⟩⟩
    · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, stdBasis_dotProduct, stdBasis_dotProduct,
        smul_eq_mul, smul_eq_mul]
      have h1 : (if sa then (3 : ℚ) else -3) * x a ≤ 3 * |x a| := by
        split_ifs <;> linarith [le_abs_self (x a), neg_le_abs (x a)]
      have h2 : (if sb then (1 : ℚ) else -1) * x b ≤ |x b| := by
        split_ifs <;> linarith [le_abs_self (x b), neg_le_abs (x b)]
      have h3 : |x a| + |x b| ≤ 1 := by
        have hle : |x a| + |x b| ≤ ∑ i : Fin n, |x i| := by
          rw [← Finset.add_sum_erase _ (fun i => |x i|) (Finset.mem_univ a)]
          linarith [Finset.single_le_sum (fun i _ => abs_nonneg (x i))
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        exact hle.trans hx.2
      linarith [hx.1 a]
    · ext x
      simp only [Set.mem_singleton_iff, Set.mem_sep_iff]
      constructor
      · intro h; subst h
        refine ⟨qPrimeVertex_mem hab sa sb, ?_⟩
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, stdBasis_dotProduct,
          stdBasis_dotProduct, smul_eq_mul, smul_eq_mul]
        simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
          eq_self, ↓reduceIte, ite_eq_right hab, ite_eq_right hab.symm, mul_one, mul_zero,
          add_zero, zero_add]
        cases sa <;> cases sb <;> norm_num
      · rintro ⟨hx, hcx⟩
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, stdBasis_dotProduct,
          stdBasis_dotProduct, smul_eq_mul, smul_eq_mul] at hcx
        have h1 : (if sa then (3 : ℚ) else -3) * x a ≤ 3 * |x a| := by
          split_ifs <;> linarith [le_abs_self (x a), neg_le_abs (x a)]
        have h2 : (if sb then (1 : ℚ) else -1) * x b ≤ |x b| := by
          split_ifs <;> linarith [le_abs_self (x b), neg_le_abs (x b)]
        have h3 : |x a| + |x b| + ∑ i ∈ (Finset.univ.erase a).erase b, |x i| ≤ 1 := by
          have hx2 := hx.2
          rw [← Finset.add_sum_erase _ (fun i => |x i|) (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun i => |x i|)
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)] at hx2
          linarith
        have hsum_nonneg : 0 ≤ ∑ i ∈ (Finset.univ.erase a).erase b, |x i| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hxa_abs : |x a| = 3 / 4 := by linarith [hx.1 a]
        have hxb_abs : |x b| = 1 / 4 := by linarith [hx.1 a]
        have hrest0 : (∑ i ∈ (Finset.univ.erase a).erase b, |x i|) = 0 := by linarith [hx.1 a]
        have hxa : x a = if sa then 3 / 4 else -3 / 4 := by
          have h1eq : (if sa then (3 : ℚ) else -3) * x a = 3 * |x a| := by linarith [hx.1 a]
          rw [hxa_abs] at h1eq
          cases sa <;> simp at h1eq ⊢ <;> linarith
        have hxb : x b = if sb then 1 / 4 else -1 / 4 := by
          have h2eq : (if sb then (1 : ℚ) else -1) * x b = |x b| := by linarith [hx.1 a]
          rw [hxb_abs] at h2eq
          cases sb <;> simp at h2eq ⊢ <;> linarith
        ext i
        simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        by_cases hia : i = a
        · subst hia; simp [hab, hxa]
        · by_cases hib : i = b
          · subst hib; simp [hia, hxb]
          · have hi_in : i ∈ (Finset.univ.erase a).erase b :=
              Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩
            have hi0 : |x i| ≤ 0 := by
              have := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) hi_in
              linarith
            simp [hia, hib, abs_nonpos_iff.mp hi0]

private noncomputable def qPrimeVertEquiv (n : ℕ) :
    (Σ a : Fin n, {b : Fin n // b ≠ a} × Bool × Bool) ≃ Fin (4 * n * (n - 1)) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Fintype.card_fin, Fintype.card_bool,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring)

/-- Canonical indexing of all `4 * n * (n - 1)` vertices of `qPrimePoly n`. -/
noncomputable def qPrimeVertAt (n : ℕ) (k : Fin (4 * n * (n - 1))) : Fin n → ℚ :=
  let p := (qPrimeVertEquiv n).symm k
  qPrimeVertex p.1 p.2.1.1 p.2.2.1 p.2.2.2

/-- Exact `Finset` of vertices of `qPrimePoly n` (`n ≥ 2`), of cardinality `4 * n * (n - 1)`. -/
noncomputable def qPrimeVertices (n : ℕ) : Finset (Fin n → ℚ) :=
  Finset.univ.image (qPrimeVertAt n)

/-- **BB23 Lemma 8 (Vertex Count):** For `n ≥ 2`, `qPrimePoly n` has `4 * n * (n - 1)` vertices. -/
theorem qPrimeVertices_spec {n : ℕ} (hn : 2 ≤ n) :
    (∀ v : Fin n → ℚ, v ∈ qPrimeVertices n ↔ IsVertex (qPrimePoly n) v) ∧
      (qPrimeVertices n).card = 4 * n * (n - 1) := by
  have hinj : Function.Injective (qPrimeVertAt n) := by
    intro k1 k2 heq
    apply (qPrimeVertEquiv n).symm.injective
    rcases h1 : (qPrimeVertEquiv n).symm k1 with ⟨a1, ⟨b1, hb1⟩, sa1, sb1⟩
    rcases h2 : (qPrimeVertEquiv n).symm k2 with ⟨a2, ⟨b2, hb2⟩, sa2, sb2⟩
    have hq1 : qPrimeVertAt n k1 = qPrimeVertex a1 b1 sa1 sb1 := by
      dsimp [qPrimeVertAt]; rw [h1]
    have hq2 : qPrimeVertAt n k2 = qPrimeVertex a2 b2 sa2 sb2 := by
      dsimp [qPrimeVertAt]; rw [h2]
    rw [hq1, hq2] at heq
    rcases qPrimeVertex_inj hb1.symm hb2.symm heq with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  refine ⟨fun v => ?_, ?_⟩
  · simp only [qPrimeVertices, Finset.mem_image, Finset.mem_univ, true_and,
      qPrimePoly_isVertex_iff hn]
    constructor
    · rintro ⟨k, rfl⟩
      let p := (qPrimeVertEquiv n).symm k
      exact ⟨p.1, p.2.1.1, p.2.1.2.symm, p.2.2.1, p.2.2.2, rfl⟩
    · rintro ⟨a, b, hab, sa, sb, rfl⟩
      refine ⟨qPrimeVertEquiv n ⟨a, ⟨b, hab.symm⟩, sa, sb⟩, ?_⟩
      change qPrimeVertex _ _ _ _ = _
      dsimp [qPrimeVertAt]
      rw [(qPrimeVertEquiv n).symm_apply_apply]
  · dsimp only [qPrimeVertices]; rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- **BB23 Lemma 8 (Basic Solutions):** Every `±3/4` sign vector `(3/4) • qPrimeSign b` is an
infeasible basic solution of `qPrimeSys n` (`n ≥ 2`). -/
theorem qPrimeSys_sign_isBasicSol_and_infeasible {n : ℕ} (hn : 2 ≤ n) (b : Fin n → Bool) :
    IsBasicSol (qPrimeSys n) ((3 / 4 : ℚ) • qPrimeSign b) ∧
      (3 / 4 : ℚ) • qPrimeSign b ∉ qPrimePoly n := by
  refine ⟨⟨funext fun r => r.elim0, fun y _ hyB => ?_⟩, fun hmem => ?_⟩
  · ext i
    by_cases hbi : b i = true
    · have ht := hyB ⟨i.val, qIdx_lt i⟩
      rw [(qPrimeSys_row_lt n i _).1, (qPrimeSys_row_lt n i 0).2] at ht
      have htight : ((3 / 4 : ℚ) • qPrimeSign b) i = 3 / 4 := by simp [qPrimeSign, hbi]
      rw [(qPrimeSys_row_lt n i y).1] at ht
      exact ht htight
    · have ht := hyB ⟨n + i.val, qIdx_mid i⟩
      rw [(qPrimeSys_row_mid n i _).1, (qPrimeSys_row_mid n i 0).2] at ht
      have htight : -((3 / 4 : ℚ) • qPrimeSign b) i = 3 / 4 := by simp [qPrimeSign, hbi]
      rw [(qPrimeSys_row_mid n i y).1] at ht
      exact neg_eq_zero.mp (ht htight)
  · have hsum : (∑ i : Fin n, |((3 / 4 : ℚ) • qPrimeSign b) i|) = (n : ℚ) * (3 / 4) := by
      trans ∑ _i : Fin n, (3 / 4 : ℚ)
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, qPrimeSign]; split_ifs <;> norm_num
      · simp
    have h2n : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith [hmem.2]

private theorem qPrimePoly_sub_convexHull_half {d : ℕ} (hd : 2 ≤ d) :
    ∀ k : ℕ, ∀ u : Fin d → ℚ, (∀ i : Fin d, |u i| ≤ 1 / 2) → (∑ i : Fin d, |u i|) = 1 →
      2 * (Finset.univ.filter fun i : Fin d => u i ≠ 0).card +
        (if ∃ i : Fin d, |u i| = 1 / 2 then 0 else 1) ≤ k →
      u ∈ convexHull ℚ (qPrimeVertices d : Set (Fin d → ℚ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu_le hu_sum hk
    let H := convexHull ℚ (qPrimeVertices d : Set (Fin d → ℚ))
    have hPair_mem : ∀ a b : Fin d, a ≠ b → ∀ sa sb : Bool,
        (1 / 2 : ℚ) • ((if sa then (1 : ℚ) else -1) • stdBasis a +
          (if sb then (1 : ℚ) else -1) • stdBasis b) ∈ H := by
      intro a b hab sa sb
      have haV : qPrimeVertex a b sa sb ∈ H :=
        subset_convexHull ℚ _ (((qPrimeVertices_spec hd).1 _).mpr
          ((qPrimePoly_isVertex_iff hd _).mpr ⟨a, b, hab, sa, sb, rfl⟩))
      have hbV : qPrimeVertex b a sb sa ∈ H :=
        subset_convexHull ℚ _ (((qPrimeVertices_spec hd).1 _).mpr
          ((qPrimePoly_isVertex_iff hd _).mpr ⟨b, a, hab.symm, sb, sa, rfl⟩))
      have heq : (1 / 2 : ℚ) • ((if sa then (1 : ℚ) else -1) • stdBasis a +
            (if sb then (1 : ℚ) else -1) • stdBasis b) =
          (1 / 2 : ℚ) • qPrimeVertex a b sa sb + (1 / 2 : ℚ) • qPrimeVertex b a sb sa := by
        ext i; simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        by_cases hia : i = a <;> by_cases hib : i = b <;> cases sa <;> cases sb <;>
          simp_all <;> ring
      rw [heq]
      exact (convex_convexHull ℚ _) haV hbV (by norm_num) (by norm_num) (by norm_num)
    let suppU := Finset.univ.filter fun i : Fin d => u i ≠ 0
    have hcoord_step : ∀ (a b : Fin d) (t : ℚ), a ≠ b → 0 < t → t ≤ 2 * min |u a| |u b| →
        t < 1 → let sa := decide (0 ≤ u a); let sb := decide (0 ≤ u b)
        let v := (1 / 2 : ℚ) • ((if sa then (1 : ℚ) else -1) • stdBasis a +
          (if sb then (1 : ℚ) else -1) • stdBasis b)
        ∃ u' : Fin d → ℚ,
          (u = t • v + (1 - t) • u') ∧
          ((∑ i : Fin d, |u' i|) = 1) ∧
          (∀ i : Fin d, i ≠ a → i ≠ b → u' i = (1 - t)⁻¹ * u i) ∧
          (|u' a| = (1 - t)⁻¹ * (|u a| - t / 2)) ∧
          (|u' b| = (1 - t)⁻¹ * (|u b| - t / 2)) := by
      intro a b t hab ht_pos ht_le ht_lt1 sa sb v
      let u' := (1 - t)⁻¹ • (u - t • v)
      refine ⟨u', ?_⟩
      have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hu_eq : u = t • v + (1 - t) • u' := by
        dsimp only [u']; rw [smul_inv_smul₀ h1mt.ne']; abel
      have hva : v a = (1 / 2 : ℚ) * (if sa then 1 else -1) := by
        dsimp only [v]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte,
          ite_eq_right hab, mul_one, mul_zero, add_zero]
      have hvb : v b = (1 / 2 : ℚ) * (if sb then 1 else -1) := by
        dsimp only [v]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte,
          ite_eq_right hab.symm, mul_one, mul_zero, zero_add]
      have hsgn : ∀ (x : ℚ), (t / 2 : ℚ) ≤ |x| →
          |x - t * ((1 / 2 : ℚ) * (if decide (0 ≤ x) then 1 else -1))| = |x| - t / 2 := by
        intro x hx
        by_cases hx0 : 0 ≤ x
        · simp only [hx0, decide_true, ↓reduceIte, mul_one]
          rw [abs_of_nonneg hx0] at hx
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hx0]; ring
        · simp only [hx0, decide_false, Bool.false_eq_true, ↓reduceIte, mul_neg_one]
          have hxneg : x < 0 := lt_of_not_ge hx0
          rw [abs_of_neg hxneg] at hx
          rw [abs_of_nonpos (by linarith), abs_of_neg hxneg]; ring
      have hua_eq : |u' a| = (1 - t)⁻¹ * (|u a| - t / 2) := by
        have h : u' a = (1 - t)⁻¹ * (u a - t * v a) := rfl
        rw [h, abs_mul, abs_of_pos (inv_pos.mpr h1mt), hva]
        rw [hsgn (u a) (by linarith [ht_le, min_le_left |u a| |u b|])]
      have hub_eq : |u' b| = (1 - t)⁻¹ * (|u b| - t / 2) := by
        have h : u' b = (1 - t)⁻¹ * (u b - t * v b) := rfl
        rw [h, abs_mul, abs_of_pos (inv_pos.mpr h1mt), hvb]
        rw [hsgn (u b) (by linarith [ht_le, min_le_right |u a| |u b|])]
      have hot_eq : ∀ i : Fin d, i ≠ a → i ≠ b → u' i = (1 - t)⁻¹ * u i := by
        intro i hia hib
        have hvi : v i = 0 := by
          dsimp only [v]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis_apply,
            ite_eq_right hia, ite_eq_right hib, mul_zero, add_zero]
        change (1 - t)⁻¹ * (u i - t * v i) = _; rw [hvi, mul_zero, sub_zero]
      have hsum_u' : (∑ i : Fin d, |u' i|) = 1 := by
        rw [← Finset.add_sum_erase _ (fun i => |u' i|) (Finset.mem_univ a),
          ← Finset.add_sum_erase _ (fun i => |u' i|)
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        have hsum_u : (∑ i : Fin d, |u i|) = |u a| + |u b| +
            ∑ i ∈ (Finset.univ.erase a).erase b, |u i| := by
          rw [← Finset.add_sum_erase _ (fun i => |u i|) (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun i => |u i|)
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          ring
        have hrest : (∑ i ∈ (Finset.univ.erase a).erase b, |u' i|) =
            (1 - t)⁻¹ * ∑ i ∈ (Finset.univ.erase a).erase b, |u i| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hot_eq i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            (Finset.mem_erase.mp hi).1, abs_mul, abs_of_pos (inv_pos.mpr h1mt)]
        rw [hua_eq, hub_eq, hrest]
        have hrem : (∑ i ∈ (Finset.univ.erase a).erase b, |u i|) = 1 - |u a| - |u b| := by linarith
        rw [hrem]
        field_simp [h1mt.ne']; ring
      exact ⟨hu_eq, hsum_u', hot_eq, hua_eq, hub_eq⟩
    by_cases hhalf : ∃ a : Fin d, |u a| = 1 / 2
    · rcases hhalf with ⟨a, ha⟩
      have hrem : (∑ i ∈ Finset.univ.erase a, |u i|) = 1 / 2 := by
        rw [← Finset.add_sum_erase _ (fun i => |u i|) (Finset.mem_univ a)] at hu_sum; linarith
      obtain ⟨b, hb_mem, hb_nz⟩ : ∃ b ∈ Finset.univ.erase a, u b ≠ 0 := by
        by_contra h0; push Not at h0
        have : (∑ i ∈ Finset.univ.erase a, |u i|) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [h0 i hi]
        linarith
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      by_cases hbh : |u b| = 1 / 2
      · have hrest0 : ∀ i : Fin d, i ≠ a → i ≠ b → u i = 0 := fun i hia hib => by
          rw [← Finset.add_sum_erase _ (fun j => |u j|) hb_mem] at hrem
          have hzero : (∑ j ∈ (Finset.univ.erase a).erase b, |u j|) = 0 := by linarith
          have hi_in : i ∈ (Finset.univ.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩
          exact abs_nonpos_iff.mp ((Finset.single_le_sum (fun j _ => abs_nonneg (u j)) hi_in).trans
            hzero.le)
        have hueq : u = (1 / 2 : ℚ) • ((if decide (0 ≤ u a) then (1 : ℚ) else -1) • stdBasis a +
            (if decide (0 ≤ u b) then (1 : ℚ) else -1) • stdBasis b) := by
          ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis_apply]
          by_cases hia : i = a
          · subst hia; simp [hba.symm]
            by_cases h0 : 0 ≤ u i
            · simp [h0]; linarith [abs_of_nonneg h0]
            · simp [h0]; rw [abs_of_neg (lt_of_not_ge h0)] at ha; linarith
          · by_cases hib : i = b
            · subst hib; simp [hia]
              by_cases h0 : 0 ≤ u i
              · simp [h0]; linarith [abs_of_nonneg h0]
              · simp [h0]; rw [abs_of_neg (lt_of_not_ge h0)] at hbh; linarith
            · simp [hia, hib, hrest0 i hia hib]
        rw [hueq]; exact hPair_mem a b hba.symm _ _
      · have hb_lt : |u b| < 1 / 2 := lt_of_le_of_ne (hu_le b) hbh
        have hb_pos : 0 < |u b| := abs_pos.mpr hb_nz
        let t := 2 * |u b|
        have ht_le : t ≤ 2 * min |u a| |u b| := by
          dsimp only [t]; rw [ha]
          exact mul_le_mul_of_nonneg_left (le_min (hu_le b) le_rfl) (by norm_num)
        have hstep := hcoord_step a b t hba.symm (by dsimp [t]; linarith) ht_le
          (by dsimp [t]; linarith)
        rcases hstep with ⟨u', hu_eq, hsum_u', hot_eq, hua_eq, hub_eq⟩
        have hu'_le : ∀ i : Fin d, |u' i| ≤ 1 / 2 := fun i => by
          have h1mt : 0 < 1 - t := by dsimp [t]; linarith
          by_cases hia : i = a
          · subst hia; change |u' i| ≤ 1 / 2; rw [hua_eq, ha]; dsimp [t]
            have h1mt' : 1 - 2 * |u b| ≠ 0 := by linarith
            calc (1 - 2 * |u b|)⁻¹ * (1 / 2 - 2 * |u b| / 2) = 1 / 2 := by
                  field_simp [h1mt']
              _ ≤ 1 / 2 := le_rfl
          · by_cases hib : i = b
            · subst hib; change |u' i| ≤ 1 / 2; rw [hub_eq]; dsimp [t]; simp
            · change |u' i| ≤ 1 / 2; rw [hot_eq i hia hib, abs_mul, abs_of_pos (inv_pos.mpr h1mt)]
              have hi_le : |u i| ≤ 1 / 2 - |u b| := by
                have hmem_e : i ∈ (Finset.univ.erase a).erase b :=
                  Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩
                have := Finset.single_le_sum (fun j _ => abs_nonneg (u j)) hmem_e
                rw [← Finset.add_sum_erase _ (fun j => |u j|) hb_mem] at hrem
                linarith
              have h1mt' : 1 - 2 * |u b| ≠ 0 := by linarith
              calc (1 - t)⁻¹ * |u i| ≤ (1 - t)⁻¹ * (1 / 2 - |u b|) :=
                    mul_le_mul_of_nonneg_left hi_le (inv_pos.mpr h1mt).le
                _ = 1 / 2 := by dsimp [t]; field_simp [h1mt']
        have hu'_b0 : u' b = 0 := by
          rw [← abs_eq_zero, hub_eq]; dsimp [t]; ring
        have hsub : (Finset.univ.filter fun i : Fin d => u' i ≠ 0) ⊂ suppU := by
          refine ⟨fun i hi => ?_, fun hsup => ?_⟩
          · rw [Finset.mem_filter] at hi ⊢
            refine ⟨Finset.mem_univ i, fun hui => hi.2 ?_⟩
            by_cases hia : i = a
            · subst hia; exfalso
              rw [hui, abs_zero] at ha; norm_num at ha
            · by_cases hib : i = b
              · subst hib; exact hu'_b0
              · rw [hot_eq i hia hib, hui, mul_zero]
          · have hb_in : b ∈ suppU := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_nz⟩
            have := Finset.mem_filter.mp (hsup hb_in)
            exact this.2 hu'_b0
        have hcard_lt : (Finset.univ.filter fun i : Fin d => u' i ≠ 0).card < suppU.card :=
          Finset.card_lt_card hsub
        have hif_u0 : (if ∃ i : Fin d, |u i| = 1 / 2 then 0 else 1) = 0 :=
          ite_eq_left ⟨a, ha⟩
        have hk' : 2 * (Finset.univ.filter fun i : Fin d => u' i ≠ 0).card +
            (if ∃ i : Fin d, |u' i| = 1 / 2 then 0 else 1) < k := by
          dsimp only [suppU] at hcard_lt
          rw [hif_u0, add_zero] at hk
          have : (if ∃ i : Fin d, |u' i| = 1 / 2 then 0 else 1) ≤ 1 := by split_ifs <;> omega
          omega
        have hu'_mem := ih _ hk' u' hu'_le hsum_u' le_rfl
        rw [hu_eq]
        exact (convex_convexHull ℚ _) (hPair_mem a b hba.symm _ _) hu'_mem
          (by dsimp [t]; linarith) (by dsimp [t]; linarith) (by ring)
    · have hall_lt : ∀ i : Fin d, |u i| < 1 / 2 := fun i =>
        lt_of_le_of_ne (hu_le i) fun h => hhalf ⟨i, h⟩
      obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have ha_pos : 0 < |u a| := by
        by_contra h0; have : |u a| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        have : (∑ i : Fin d, |u i|) = 0 := Finset.sum_eq_zero fun i _ =>
          le_antisymm (by linarith [ha_max i (Finset.mem_univ i)]) (abs_nonneg _)
        linarith
      have hrem_a : 1 / 2 < ∑ i ∈ Finset.univ.erase a, |u i| := by
        rw [← Finset.add_sum_erase _ (fun i => |u i|) (Finset.mem_univ a)] at hu_sum
        linarith [hall_lt a]
      have her_ne : (Finset.univ.erase a).Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hrem_a; linarith
      obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image (Finset.univ.erase a) (fun i => |u i|) her_ne
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      have hb_pos : 0 < |u b| := by
        by_contra h0; have : |u b| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        have : (∑ i ∈ Finset.univ.erase a, |u i|) = 0 := Finset.sum_eq_zero fun i hi =>
          le_antisymm (by linarith [hb_max i hi]) (abs_nonneg _)
        linarith
      let S3 := (Finset.univ.erase a).erase b
      have hrem_ab : 0 < ∑ i ∈ S3, |u i| := by
        rw [← Finset.add_sum_erase _ (fun i => |u i|) hb_mem] at hrem_a
        linarith [hall_lt b]
      have hS3_ne : S3.Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hrem_ab; linarith
      obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image S3 (fun i => |u i|) hS3_ne
      have hc_pos : 0 < |u c| := by
        by_contra h0; have : |u c| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        have : (∑ i ∈ S3, |u i|) = 0 := Finset.sum_eq_zero fun i hi =>
          le_antisymm (by linarith [hc_max i hi]) (abs_nonneg _)
        linarith
      have hc_le_b : |u c| ≤ |u b| := hb_max c (Finset.mem_erase.mp hc_mem).2
      have hb_le_a : |u b| ≤ |u a| := ha_max b (Finset.mem_univ b)
      let t := min (2 * |u b|) (1 - 2 * |u c|)
      have ht_pos : 0 < t := by dsimp [t]; exact lt_min (by linarith) (by linarith [hall_lt c])
      have ht_le : t ≤ 2 * min |u a| |u b| := by
        dsimp [t]; rw [min_eq_right hb_le_a]; exact min_le_left _ _
      have ht_lt1 : t < 1 := by
        dsimp [t]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hall_lt b])
      have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hstep := hcoord_step a b t hba.symm ht_pos ht_le ht_lt1
      rcases hstep with ⟨u', hu_eq, hsum_u', hot_eq, hua_eq, hub_eq⟩
      have h2mc_le : 2 * |u c| ≤ 1 - t := by
        dsimp [t]; linarith [min_le_right (2 * |u b|) (1 - 2 * |u c|)]
      have hu'_le : ∀ i : Fin d, |u' i| ≤ 1 / 2 := fun i => by
        by_cases hia : i = a
        · subst hia; rw [hua_eq, inv_mul_le_iff₀ h1mt]
          linarith [hall_lt i]
        · by_cases hib : i = b
          · subst hib; rw [hub_eq, inv_mul_le_iff₀ h1mt]
            linarith [hall_lt i]
          · rw [hot_eq i hia hib, abs_mul, abs_of_pos (inv_pos.mpr h1mt), inv_mul_le_iff₀ h1mt]
            have hi_in : i ∈ S3 := Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩
            linarith [hc_max i hi_in, h2mc_le]
      have hsupp_sub : (Finset.univ.filter fun i : Fin d => u' i ≠ 0) ⊆ suppU := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ i, fun hui => hi.2 ?_⟩
        by_cases hia : i = a
        · subst hia; exfalso; rw [hui, abs_zero] at ha_pos; exact absurd ha_pos (lt_irrefl _)
        · by_cases hib : i = b
          · subst hib; exfalso; rw [hui, abs_zero] at hb_pos; exact absurd hb_pos (lt_irrefl _)
          · rw [hot_eq i hia hib, hui, mul_zero]
      have hsupp_le : (Finset.univ.filter fun i : Fin d => u' i ≠ 0).card ≤ suppU.card :=
        Finset.card_le_card hsupp_sub
      have hno_half : (if ∃ i : Fin d, |u i| = 1 / 2 then 0 else 1) = 1 :=
        ite_eq_right hhalf
      have hk_lt : 2 * (Finset.univ.filter fun i : Fin d => u' i ≠ 0).card +
          (if ∃ i : Fin d, |u' i| = 1 / 2 then 0 else 1) < k := by
        by_cases ht_b : t = 2 * |u b|
        · have hu'_b0 : u' b = 0 := by rw [← abs_eq_zero, hub_eq, ht_b]; ring
          have hlt_c : (Finset.univ.filter fun i : Fin d => u' i ≠ 0).card < suppU.card := by
            refine Finset.card_lt_card ⟨hsupp_sub, fun hsup => ?_⟩
            have hb_in : b ∈ suppU := Finset.mem_filter.mpr ⟨Finset.mem_univ b, abs_pos.mp hb_pos⟩
            exact (Finset.mem_filter.mp (hsup hb_in)).2 hu'_b0
          dsimp only [suppU] at hlt_c
          have : (if ∃ i : Fin d, |u' i| = 1 / 2 then 0 else 1) ≤ 1 := by split_ifs <;> omega
          omega
        · have ht_c : t = 1 - 2 * |u c| := by
            rcases min_choice (2 * |u b|) (1 - 2 * |u c|) with h | h
            · exact absurd h ht_b
            · exact h
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
          have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
          have hu'c : |u' c| = 1 / 2 := by
            rw [hot_eq c hca hcb, abs_mul, abs_of_pos (inv_pos.mpr h1mt), ht_c]
            have hden : 1 - (1 - 2 * |u c|) ≠ 0 := by linarith
            field_simp [hden]; ring
          have hif0 : (if ∃ i : Fin d, |u' i| = 1 / 2 then 0 else 1) = 0 := ite_eq_left ⟨c, hu'c⟩
          dsimp only [suppU] at hsupp_le
          rw [hno_half] at hk; rw [hif0]; omega
      have hu'_mem := ih _ hk_lt u' hu'_le hsum_u' le_rfl
      rw [hu_eq]
      exact (convex_convexHull ℚ _) (hPair_mem a b hba.symm _ _) hu'_mem ht_pos.le h1mt.le (by ring)

private theorem qPrimePoly_sub_convexHull {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℚ)
    (hy : y ∈ qPrimePoly d) :
    y ∈ convexHull ℚ (qPrimeVertices d : Set (Fin d → ℚ)) := by
  let H := convexHull ℚ (qPrimeVertices d : Set (Fin d → ℚ))
  have hAxis_mem : ∀ (a : Fin d) (sa : Bool),
      ((if sa then (3 / 4 : ℚ) else -3 / 4) • stdBasis a) ∈ H := by
    intro a sa
    have hex : ∃ b : Fin d, b ≠ a := by
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      by_cases ha0 : a = i0
      · exact ⟨i1, fun h => by subst ha0; simp [i0, i1, Fin.ext_iff] at h⟩
      · exact ⟨i0, fun h => ha0 h.symm⟩
    rcases hex with ⟨b, hba⟩
    have hv1 : qPrimeVertex a b sa true ∈ H :=
      subset_convexHull ℚ _ (((qPrimeVertices_spec hd).1 _).mpr
        ((qPrimePoly_isVertex_iff hd _).mpr ⟨a, b, hba.symm, sa, true, rfl⟩))
    have hv2 : qPrimeVertex a b sa false ∈ H :=
      subset_convexHull ℚ _ (((qPrimeVertices_spec hd).1 _).mpr
        ((qPrimePoly_isVertex_iff hd _).mpr ⟨a, b, hba.symm, sa, false, rfl⟩))
    have heq : (if sa then (3 / 4 : ℚ) else -3 / 4) • stdBasis a =
        (1 / 2 : ℚ) • qPrimeVertex a b sa true + (1 / 2 : ℚ) • qPrimeVertex a b sa false := by
      ext i; simp only [qPrimeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
      by_cases hia : i = a <;> by_cases hib : i = b <;> cases sa <;> simp_all <;> ring
    rw [heq]; exact (convex_convexHull ℚ _) hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
  have hZero_mem : (0 : Fin d → ℚ) ∈ H := by
    let i0 : Fin d := ⟨0, by omega⟩
    have heq : (0 : Fin d → ℚ) =
        (1 / 2 : ℚ) • ((3 / 4 : ℚ) • stdBasis i0) + (1 / 2 : ℚ) • ((-3 / 4 : ℚ) • stdBasis i0) := by
      ext i; simp; ring
    rw [heq]
    exact (convex_convexHull ℚ _) (hAxis_mem i0 true) (hAxis_mem i0 false)
      (by norm_num) (by norm_num) (by norm_num)
  by_cases hy0 : y = 0
  · rw [hy0]; exact hZero_mem
  · let s := ∑ i : Fin d, |y i|
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s ≤ 0 := not_lt.mp h0
      apply hy0; ext i
      have := Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
      exact abs_nonpos_iff.mp (by linarith)
    obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let r := max s ((4 / 3 : ℚ) * |y a|)
    have hr_pos : 0 < r := lt_of_lt_of_le hs_pos (le_max_left _ _)
    have hr_le1 : r ≤ 1 := max_le hy.2 (by linarith [hy.1 a])
    let w := r⁻¹ • y
    have hy_eq : y = r • w + (1 - r) • 0 := by
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, smul_zero, add_zero]
    suffices hw_mem : w ∈ H by
      rw [hy_eq]; exact (convex_convexHull ℚ _) hw_mem hZero_mem hr_pos.le (sub_nonneg.mpr hr_le1) (by ring)
    have hw_le : ∀ i : Fin d, |w i| ≤ 3 / 4 := fun i => by
      change |r⁻¹ * y i| ≤ 3 / 4
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_le_iff₀ hr_pos]
      have : (4 / 3 : ℚ) * |y i| ≤ r := (mul_le_mul_of_nonneg_left (ha_max i (Finset.mem_univ i))
        (by norm_num)).trans (le_max_right _ _)
      linarith
    have hw_sum : (∑ i : Fin d, |w i|) ≤ 1 := by
      have : (∑ i : Fin d, |w i|) = r⁻¹ * s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        change |r⁻¹ * y i| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      rw [this, inv_mul_le_iff₀ hr_pos, mul_one]; exact le_max_left _ _
    have hw_norm_case : |w a| = 3 / 4 ∨ (∑ i : Fin d, |w i|) = 1 := by
      rcases le_total s ((4 / 3 : ℚ) * |y a|) with hle | hle
      · left
        have hr_eq : r = (4 / 3 : ℚ) * |y a| := max_eq_right hle
        have hya_pos : 0 < |y a| := by linarith
        change |r⁻¹ * y a| = 3 / 4
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos), hr_eq]
        field_simp [hya_pos.ne']
      · right
        have hr_eq : r = s := max_eq_left hle
        rw [Finset.sum_congr rfl fun i _ => show |w i| = r⁻¹ * |y i| by
          change |r⁻¹ * y i| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]]
        rw [← Finset.mul_sum, hr_eq, inv_mul_cancel₀ hs_pos.ne']
    have hcase34 : ∀ (a0 : Fin d) (z : Fin d → ℚ), z ∈ qPrimePoly d → |z a0| = 3 / 4 → z ∈ H := by
      intro a0 z hz hza0
      let sa := decide (0 ≤ z a0)
      let σ := ∑ i ∈ Finset.univ.erase a0, |z i|
      have hσ_le : σ ≤ 1 / 4 := by
        have h := hz.2
        rw [← Finset.add_sum_erase _ (fun i => |z i|) (Finset.mem_univ a0)] at h
        linarith
      have hσ_nn : 0 ≤ σ := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hz_eq : z = (1 - 4 * σ) • ((if sa then (3 / 4 : ℚ) else -3 / 4) • stdBasis a0) +
          ∑ i ∈ Finset.univ.erase a0, (4 * |z i|) •
            qPrimeVertex a0 i sa (decide (0 ≤ z i)) := by
        ext j
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, qPrimeVertex,
          stdBasis_apply]
        by_cases hja : j = a0
        · subst hja
          simp only [↓reduceIte, mul_one]
          have hsum_j : (∑ i ∈ Finset.univ.erase j, 4 * |z i| *
              ((if sa then (3 / 4 : ℚ) else -3 / 4) + (if decide (0 ≤ z i) then 1 / 4 else -1 / 4) *
                (if j = i then 1 else 0))) =
              4 * σ * (if sa then 3 / 4 else -3 / 4) := by
            have h1 : ∀ i ∈ Finset.univ.erase j,
                4 * |z i| * ((if sa then (3 / 4 : ℚ) else -3 / 4) +
                  (if decide (0 ≤ z i) then 1 / 4 else -1 / 4) * (if j = i then 1 else 0)) =
                (4 * |z i|) * (if sa then 3 / 4 else -3 / 4) := fun i hi => by
              rw [ite_eq_right (Finset.mem_erase.mp hi).1.symm, mul_zero, add_zero]
            rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hsum_j]
          have hza_val : z j = if sa then 3 / 4 else -3 / 4 := by
            by_cases h0 : 0 ≤ z j
            · simp [sa, h0]; rw [abs_of_nonneg h0] at hza0; exact hza0
            · simp [sa, h0]; rw [abs_of_neg (lt_of_not_ge h0)] at hza0; linarith
          rw [hza_val]; ring
        · have hj_in : j ∈ Finset.univ.erase a0 := Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩
          rw [ite_eq_right hja, mul_zero, mul_zero, zero_add]
          rw [Finset.sum_eq_single j]
          · simp only [eq_self, ↓reduceIte, mul_one]
            by_cases h0 : 0 ≤ z j
            · simp [h0]; rw [abs_of_nonneg h0]; ring
            · simp [h0]; rw [abs_of_neg (lt_of_not_ge h0)]; ring
          · intro i _ hij
            simp only [ite_eq_right hij.symm, mul_zero, add_zero]
          · intro hj_n; exact absurd hj_in hj_n
      have hsum_v : (∑ i ∈ Finset.univ.erase a0, (4 * |z i|) •
          qPrimeVertex a0 i sa (decide (0 ≤ z i))) =
          (4 * σ) • (if hσ0 : σ = 0 then 0 else
            (4 * σ)⁻¹ • ∑ i ∈ Finset.univ.erase a0, (4 * |z i|) •
              qPrimeVertex a0 i sa (decide (0 ≤ z i))) := by
        by_cases hσ0 : σ = 0
        · rw [dite_eq_left hσ0, hσ0, mul_zero, zero_smul]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hzi0 : |z i| ≤ 0 :=
            (Finset.single_le_sum (fun k _ => abs_nonneg (z k)) hi).trans hσ0.le
          rw [abs_nonpos_iff.mp hzi0, abs_zero, mul_zero, zero_smul]
        · rw [dite_eq_right hσ0, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      rw [hz_eq, hsum_v]
      by_cases hσ0 : σ = 0
      · rw [dite_eq_left hσ0, hσ0, mul_zero, zero_smul, add_zero, sub_zero, one_smul]
        exact hAxis_mem a0 sa
      · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
        rw [dite_eq_right hσ0]
        have havg_mem : ((4 * σ)⁻¹ • ∑ i ∈ Finset.univ.erase a0, (4 * |z i|) •
            qPrimeVertex a0 i sa (decide (0 ≤ z i))) ∈ H := by
          have hcm : (Finset.univ.erase a0).centerMass (fun i => 4 * |z i|)
              (fun i => qPrimeVertex a0 i sa (decide (0 ≤ z i))) ∈ H :=
            Finset.centerMass_mem_convexHull _
              (fun _ _ => by positivity)
              (by rw [← Finset.mul_sum]; positivity)
              (fun i hi => ((qPrimeVertices_spec hd).1 _).mpr
                ((qPrimePoly_isVertex_iff hd _).mpr
                  ⟨a0, i, (Finset.mem_erase.mp hi).1.symm, sa, decide (0 ≤ z i), rfl⟩))
          have hσ_val : ∑ i ∈ Finset.univ.erase a0, 4 * |z i| = 4 * σ := by rw [← Finset.mul_sum]
          simpa only [Finset.centerMass, hσ_val] using hcm
        exact (convex_convexHull ℚ _) (hAxis_mem a0 sa) havg_mem (by linarith) (by positivity)
          (by ring)
    rcases hw_norm_case with hwa34 | hwsum1
    · exact hcase34 a w ⟨hw_le, hw_sum⟩ hwa34
    · by_cases hwa_half : |w a| ≤ 1 / 2
      · have hw_all_half : ∀ i : Fin d, |w i| ≤ 1 / 2 := fun i => by
          have := ha_max i (Finset.mem_univ i)
          have hwa_eq : |w a| = r⁻¹ * |y a| := by
            change |r⁻¹ * y a| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
          have hwi_eq : |w i| = r⁻¹ * |y i| := by
            change |r⁻¹ * y i| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
          rw [hwi_eq]; exact (mul_le_mul_of_nonneg_left this (inv_pos.mpr hr_pos).le).trans
            (hwa_eq ▸ hwa_half)
        exact qPrimePoly_sub_convexHull_half hd _ w hw_all_half hwsum1 le_rfl
      · by_cases hwa_eq34 : |w a| = 3 / 4
        · exact hcase34 a w ⟨hw_le, hw_sum⟩ hwa_eq34
        · have hwa_gt : 1 / 2 < |w a| := lt_of_not_ge hwa_half
          have hwa_lt : |w a| < 3 / 4 := lt_of_le_of_ne (hw_le a) hwa_eq34
          let sa := decide (0 ≤ w a)
          let σ := ∑ i ∈ Finset.univ.erase a, |w i|
          have hσ_eq : σ = 1 - |w a| := by
            rw [← Finset.add_sum_erase _ (fun i => |w i|) (Finset.mem_univ a)] at hwsum1
            linarith
          have hσ_pos : 0 < σ := by linarith
          let vhi := σ⁻¹ • ∑ i ∈ Finset.univ.erase a, |w i| •
            qPrimeVertex a i sa (decide (0 ≤ w i))
          have hvhi_mem : vhi ∈ H := by
            have hcm : (Finset.univ.erase a).centerMass (fun i => |w i|)
                (fun i => qPrimeVertex a i sa (decide (0 ≤ w i))) ∈ H :=
              Finset.centerMass_mem_convexHull _
                (fun _ _ => abs_nonneg _) hσ_pos
                (fun i hi => ((qPrimeVertices_spec hd).1 _).mpr
                  ((qPrimePoly_isVertex_iff hd _).mpr
                    ⟨a, i, (Finset.mem_erase.mp hi).1.symm, sa, decide (0 ≤ w i), rfl⟩))
            simpa only [vhi, Finset.centerMass] using hcm
          let p := 4 * |w a| - 2
          have hp_pos : 0 < p := by linarith
          have hp_lt1 : p < 1 := by linarith
          have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
          let u := (1 - p)⁻¹ • (w - p • vhi)
          have hw_split : w = p • vhi + (1 - p) • u := by
            dsimp [u]; rw [smul_inv_smul₀ h1mp_pos.ne']; abel
          have hvhi_a : vhi a = if sa then 3 / 4 else -3 / 4 := by
            simp only [vhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, qPrimeVertex,
              Pi.add_apply, stdBasis_apply, ↓reduceIte, mul_one]
            have h1 : ∀ i ∈ Finset.univ.erase a,
                |w i| * ((if sa then (3 / 4 : ℚ) else -3 / 4) +
                  (if decide (0 ≤ w i) then 1 / 4 else -1 / 4) * (if a = i then 1 else 0)) =
                |w i| * (if sa then 3 / 4 else -3 / 4) := fun i hi => by
              rw [ite_eq_right (Finset.mem_erase.mp hi).1.symm, mul_zero, add_zero]
            rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hσ_pos.ne',
              one_mul]
          have hvhi_ot : ∀ i : Fin d, i ≠ a → vhi i = (1 / (4 * σ)) * w i := by
            intro i hia
            have hi_in : i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩
            simp only [vhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, qPrimeVertex,
              Pi.add_apply, stdBasis_apply, ite_eq_right hia, mul_zero, zero_add]
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, mul_one]
              have hwi_eq : |w i| * (if decide (0 ≤ w i) then (1 / 4 : ℚ) else -1 / 4) =
                  (1 / 4 : ℚ) * w i := by
                by_cases h0 : 0 ≤ w i
                · simp [h0, abs_of_nonneg h0]; ring
                · simp [h0, abs_of_neg (lt_of_not_ge h0)]; ring
              rw [hwi_eq]; field_simp [hσ_pos.ne']
            · intro j _ hji; simp [hji.symm]
            · intro hin; exact absurd hi_in hin
          have hua_abs : |u a| = 1 / 2 := by
            have hua' : u a = (1 - p)⁻¹ * (w a - p * vhi a) := rfl
            rw [hua', abs_mul, abs_of_pos (inv_pos.mpr h1mp_pos), hvhi_a]
            have heq : w a - p * (if sa then (3 / 4 : ℚ) else -3 / 4) =
                (if sa then (1 / 2 : ℚ) else -1 / 2) * (1 - p) := by
              by_cases h0 : 0 ≤ w a
              · have hwa : |w a| = w a := abs_of_nonneg h0
                simp [sa, h0]; dsimp [p]; rw [hwa]; ring
              · have hwa : |w a| = -w a := abs_of_neg (lt_of_not_ge h0)
                simp [sa, h0]; dsimp [p]; rw [hwa]; ring
            rw [heq, abs_mul, abs_of_pos h1mp_pos]
            have hs_abs : |if sa then (1 / 2 : ℚ) else -1 / 2| = 1 / 2 := by split_ifs <;> norm_num
            rw [hs_abs]; field_simp [h1mp_pos.ne']
          have hu_ot_factor : 0 ≤ 1 - p / (4 * σ) := by
            rw [sub_nonneg, div_le_one (by positivity)]; dsimp [p]; linarith
          have hu_ot_abs : ∀ i : Fin d, i ≠ a →
              |u i| = (1 - p)⁻¹ * (1 - p / (4 * σ)) * |w i| := by
            intro i hia
            have hui' : u i = (1 - p)⁻¹ * (w i - p * vhi i) := rfl
            rw [hui', hvhi_ot i hia]
            have hfac : w i - p * (1 / (4 * σ) * w i) = (1 - p / (4 * σ)) * w i := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr h1mp_pos),
              abs_of_nonneg hu_ot_factor, mul_assoc]
          have hu_rem : (∑ i ∈ Finset.univ.erase a, |u i|) = 1 / 2 := by
            have h1 : (∑ i ∈ Finset.univ.erase a, |u i|) =
                ((1 - p)⁻¹ * (1 - p / (4 * σ))) * σ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i hi => hu_ot_abs i (Finset.mem_erase.mp hi).1
            rw [h1]
            have hcalc : (1 - p / (4 * σ)) * σ = σ - p / 4 := by field_simp [hσ_pos.ne']
            rw [mul_assoc, hcalc]
            have hcalc2 : σ - p / 4 = (1 - p) / 2 := by rw [hσ_eq]; dsimp [p]; ring
            rw [hcalc2]; field_simp [h1mp_pos.ne']
          have hu_sum : (∑ i : Fin d, |u i|) = 1 := by
            rw [← Finset.add_sum_erase _ (fun i => |u i|) (Finset.mem_univ a), hua_abs, hu_rem]
            norm_num
          have hu_le : ∀ i : Fin d, |u i| ≤ 1 / 2 := fun i => by
            by_cases hia : i = a
            · subst hia; exact hua_abs.le
            · have := Finset.single_le_sum (fun j _ => abs_nonneg (u j))
                (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩)
              linarith
          have hu_mem := qPrimePoly_sub_convexHull_half hd _ u hu_le hu_sum le_rfl
          rw [hw_split]
          exact (convex_convexHull ℚ _) hvhi_mem hu_mem hp_pos.le h1mp_pos.le (by ring)

/-- Linear projection `ℚ^{4 * d * (d - 1)} →ₗ ℚ^{d + 1}` mapping the nonnegative orthant onto
`homPoly (qPrimeSys d)` (used for BB23 Theorem 2). -/
noncomputable def homQPrimeLM (d : ℕ) : (Fin (4 * d * (d - 1)) → ℚ) →ₗ[ℚ] (Fin (d + 1) → ℚ) where
  toFun lam := ∑ k : Fin (4 * d * (d - 1)), lam k • consVec 1 (qPrimeVertAt d k)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- `homQPrimeLM d '' orthantCone (4 * d * (d - 1)) = homPoly (qPrimeSys d)` for `d ≥ 2`. -/
theorem homQPrime_image_orthant_eq {d : ℕ} (hd : 2 ≤ d) :
    homQPrimeLM d '' orthantCone (4 * d * (d - 1)) = homPoly (qPrimeSys d) := by
  ext z
  simp only [Set.mem_image, orthantCone]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    have hvert : ∀ k : Fin (4 * d * (d - 1)), consVec 1 (qPrimeVertAt d k) ∈ homPoly (qPrimeSys d) :=
      fun k => by
        have hkP : qPrimeVertAt d k ∈ (qPrimeSys d).poly := by
          rw [qPrimeSys_poly]
          exact (((qPrimeVertices_spec hd).1 _).mp
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).1
        refine ⟨by simp, funext fun r => r.elim0, fun i => ?_⟩
        simpa using hkP.2 i
    refine ⟨?_, funext fun r => r.elim0, fun i => ?_⟩
    · simp only [homQPrimeLM, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, consVec, Fin.cons_zero, mul_one]
      exact Finset.sum_nonneg fun k _ => hlam k
    · have hcomb : ∀ k : Fin (4 * d * (d - 1)),
          ((qPrimeSys d).B *ᵥ (lam k • qPrimeVertAt d k)) i ≤
            (lam k * consVec 1 (qPrimeVertAt d k) 0) * (qPrimeSys d).d i := fun k => by
        have htv : tailVec (consVec 1 (qPrimeVertAt d k)) = qPrimeVertAt d k := by
          ext j; simp [tailVec, consVec]
        have hk_ineq : ((qPrimeSys d).B *ᵥ qPrimeVertAt d k) i ≤ (qPrimeSys d).d i := by
          have h := (hvert k).2.2 i
          rw [htv] at h
          simpa [consVec] using h
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        simp only [consVec, Fin.cons_zero, mul_one]
        exact mul_le_mul_of_nonneg_left hk_ineq (hlam k)
      have htail : tailVec (homQPrimeLM d lam) =
          ∑ k : Fin (4 * d * (d - 1)), lam k • qPrimeVertAt d k := by
        ext j
        change (∑ k, lam k • consVec 1 (qPrimeVertAt d k)) j.succ = _
        simp [consVec]
      have h0 : homQPrimeLM d lam 0 = ∑ k : Fin (4 * d * (d - 1)), lam k := by
        change (∑ k, lam k • consVec 1 (qPrimeVertAt d k)) 0 = _
        simp [consVec]
      rw [htail, h0, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := hcomb k
      simpa [consVec] using hk
  · intro hz
    by_cases hz0 : z 0 = 0
    · have hzx : tailVec z = 0 := by
        ext i
        have h1 := hz.2.2 ⟨i.val, qIdx_lt i⟩
        have h2 := hz.2.2 ⟨d + i.val, qIdx_mid i⟩
        rw [(qPrimeSys_row_lt d i _).1, (qPrimeSys_row_lt d i 0).2, hz0, zero_mul] at h1
        rw [(qPrimeSys_row_mid d i _).1, (qPrimeSys_row_mid d i 0).2, hz0, zero_mul] at h2
        change tailVec z i = 0; linarith
      have hz_eq0 : z = 0 := by ext k; induction k using Fin.cases with
        | zero => exact hz0
        | succ i => exact congrFun hzx i
      exact ⟨0, fun _ => le_rfl, by rw [map_zero, hz_eq0]⟩
    · have hz_pos : 0 < z 0 := lt_of_le_of_ne hz.1 (Ne.symm hz0)
      let y := (z 0)⁻¹ • tailVec z
      have hy_mem : y ∈ qPrimePoly d := by
        rw [← qPrimeSys_poly]
        refine ⟨funext fun r => r.elim0, fun r => ?_⟩
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hz_pos]
        linarith [hz.2.2 r]
      have hy_cvx := qPrimePoly_sub_convexHull hd y hy_mem
      have hset : (qPrimeVertices d : Set (Fin d → ℚ)) = Set.range (qPrimeVertAt d) := by
        simp [qPrimeVertices, Finset.coe_image]
      rw [hset, convexHull_range_eq_exists_affineCombination] at hy_cvx
      rcases hy_cvx with ⟨s, w, hw_nn, hw_sum, hweq⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hweq
      let lam : Fin (4 * d * (d - 1)) → ℚ := fun k => if k ∈ s then z 0 * w k else 0
      refine ⟨lam, fun k => by
        dsimp [lam]; split_ifs with hk
        · exact mul_nonneg hz_pos.le (hw_nn k hk)
        · exact le_rfl, ?_⟩
      have hsum_lam : ∑ k : Fin (4 * d * (d - 1)), lam k • consVec 1 (qPrimeVertAt d k) =
          z 0 • ∑ k ∈ s, w k • consVec 1 (qPrimeVertAt d k) := by
        have hzero : ∀ k ∉ s, lam k • consVec 1 (qPrimeVertAt d k) = 0 := fun k hk => by
          dsimp [lam]; rw [ite_eq_right hk, zero_smul]
        rw [← Finset.sum_subset (Finset.subset_univ s) fun k _ hk => hzero k hk, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        dsimp [lam]; rw [ite_eq_left hk, mul_smul]
      change (∑ k, lam k • consVec 1 (qPrimeVertAt d k)) = z
      rw [hsum_lam]
      ext m
      rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      induction m using Fin.cases with
      | zero =>
        simp only [Pi.smul_apply, smul_eq_mul, consVec, Fin.cons_zero, mul_one, hw_sum]
      | succ j =>
        have hyj : (∑ k ∈ s, w k * qPrimeVertAt d k j) = y j := by
          have := congrFun hweq j
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        simp only [Pi.smul_apply, smul_eq_mul, consVec, Fin.cons_succ, hyj]
        change z 0 * ((z 0)⁻¹ * tailVec z j) = z j.succ
        rw [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]; rfl

/-- **BB23 Theorem 2 Core Non-Inheritance (`hom(Q'_d)`):** For every `d ≥ 2` (so ambient
dimension `n = d + 1 ≥ 3`), every sign vector lifts to a circuit
`consVec 1 ((3/4) • qPrimeSign b) ∈ C(homPoly (qPrimeSys d))` that is not inherited from the
vertex-orthant extension `orthantCone (4 * d * (d - 1))` under `homQPrimeLM d`. -/
theorem homQPrime_circuits_noninherited {d : ℕ} (hd : 2 ≤ d) :
    (homPoly (qPrimeSys d)).Nonempty ∧
    IsPointed (homSys (qPrimeSys d)) ∧
    affDim (homPoly (qPrimeSys d)) = d + 1 ∧
    homQPrimeLM d '' orthantCone (4 * d * (d - 1)) = homPoly (qPrimeSys d) ∧
    (∀ b : Fin d → Bool,
      IsPolyCircuit (homPoly (qPrimeSys d)) (consVec 1 ((3 / 4 : ℚ) • qPrimeSign b)) ∧
      consVec 1 ((3 / 4 : ℚ) • qPrimeSign b) ∉
        homQPrimeLM d '' {g | IsPolyCircuit (orthantCone (4 * d * (d - 1))) g}) := by
  have hneQ : (qPrimePoly d).Nonempty := (qPrimePoly_props d).2.2
  have hptQ : IsPointed (qPrimeSys d) := qPrimeSys_isPointed d
  have hminQ := qPrimeSys_isMinimalDesc hd
  have hhom_dim : affDim (homPoly (qPrimeSys d)) = d + 1 := by
    refine le_antisymm (affDim_le _) ?_
    have h0 : (0 : Fin (d + 1) → ℚ) ∈ homPoly (qPrimeSys d) := ⟨le_rfl, funext fun r => r.elim0,
      fun i => by simp⟩
    have hc1 : consVec 1 (0 : Fin d → ℚ) ∈ homPoly (qPrimeSys d) := by
      have h0_mem : (0 : Fin d → ℚ) ∈ (qPrimeSys d).poly := by
        rw [qPrimeSys_poly]; exact ⟨fun i => by simp; norm_num, by simp⟩
      exact ⟨by simp, funext fun r => r.elim0, fun i => by simpa using h0_mem.2 i⟩
    have hstd0 : stdBasis (0 : Fin (d + 1)) ∈ affDir (homPoly (qPrimeSys d)) := by
      have hc0 : consVec 1 (0 : Fin d → ℚ) = stdBasis 0 := by
        ext k; induction k using Fin.cases with
        | zero => simp [consVec, stdBasis_apply]
        | succ i => simp [consVec, stdBasis_apply]
      rw [← hc0]
      exact Submodule.subset_span ⟨consVec 1 0, hc1, 0, h0, (sub_zero _).symm⟩
    have hstd_succ : ∀ i : Fin d, stdBasis i.succ ∈ affDir (homPoly (qPrimeSys d)) := by
      intro i
      have hi_mem : (3 / 4 : ℚ) • stdBasis i ∈ (qPrimeSys d).poly := by
        rw [qPrimeSys_poly]
        refine ⟨fun j => by simp [stdBasis_apply]; split_ifs <;> norm_num, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp [stdBasis_apply]; norm_num
        · intro j _ hji; simp [stdBasis_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hci : consVec 1 ((3 / 4 : ℚ) • stdBasis i) ∈ homPoly (qPrimeSys d) :=
        ⟨by simp, funext fun r => r.elim0, fun r => by simpa using hi_mem.2 r⟩
      have hdiff : consVec 1 ((3 / 4 : ℚ) • stdBasis i) - consVec 1 (0 : Fin d → ℚ) =
          (3 / 4 : ℚ) • stdBasis i.succ := by
        ext k; induction k using Fin.cases with
        | zero => simp [consVec, stdBasis_apply, (Fin.succ_ne_zero i).symm]
        | succ j => simp [consVec, stdBasis_apply]
      have hin := Submodule.smul_mem (affDir (homPoly (qPrimeSys d))) (4 / 3 : ℚ)
        (Submodule.subset_span ⟨_, hci, _, hc1, rfl⟩)
      rw [hdiff, smul_smul, show (4 / 3 : ℚ) * (3 / 4) = 1 by norm_num, one_smul] at hin
      exact hin
    have htop : affDir (homPoly (qPrimeSys d)) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_eq : v = ∑ k : Fin (d + 1), v k • stdBasis k := by
        ext j; simp [Finset.sum_apply, stdBasis_apply]
      rw [hv_eq]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      induction k using Fin.cases with
      | zero => exact hstd0
      | succ i => exact hstd_succ i
    unfold affDim; rw [htop, finrank_top, Module.finrank_fin_fun]
  refine ⟨⟨0, ⟨le_rfl, funext fun r => r.elim0, fun i => by simp⟩⟩,
    (homSys_isPointed_iff (qPrimeSys d)).mpr hptQ, hhom_dim, homQPrime_image_orthant_eq hd, fun b => ?_⟩
  have hbas := qPrimeSys_sign_isBasicSol_and_infeasible hd b
  refine ⟨lemma7_minimal_basicSols_in_hom_circuits hminQ.1 hneQ hbas.1, ?_⟩
  rintro ⟨g, hgC, hge⟩
  rcases (orthantCone_circuits _ g).mp hgC with ⟨k, c, hc0, rfl⟩
  rw [map_smul] at hge
  have hk_eval : homQPrimeLM d (stdBasis k) = consVec 1 (qPrimeVertAt d k) := by
    ext m
    simp only [homQPrimeLM, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, stdBasis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [hk_eval] at hge
  have h0 : c = 1 := by
    have := congrFun hge 0
    simpa [consVec] using this
  subst h0
  rw [one_smul] at hge
  have htail : qPrimeVertAt d k = (3 / 4 : ℚ) • qPrimeSign b := by
    ext i
    have := congrFun hge i.succ
    simpa [consVec] using this
  have hvert_mem : qPrimeVertAt d k ∈ qPrimePoly d :=
    (((qPrimeVertices_spec hd).1 _).mp
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).1
  rw [htail] at hvert_mem
  exact hbas.2 hvert_mem

end ManyNonInheritedCircuits

end PNP.BB23CroppedCrossPolytopeCore
