/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
import PNP.SV21ProbDegreeAndSensitivityORCore

/-!
# Cramer Rational Encoding, Random-Function Counting, and Pseudoaddressing Reduction (SV21)
Formalizes Appendix A (`Lemma 21`, `Lemma 17`) and Section 3.2 (`Theorem 13`, `(r, t)`-pseudoaddressing,
`Claim 19`, and `Claim 20`) of Srikanth Srinivasan and S. Venkitesh, *"On the Probabilistic
Degree of an `n`-variate Boolean Function"*, *APPROX/RANDOM 2021*, LIPIcs Vol. 207, pp. 42:1–42:18
(`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.42`; `arXiv:2107.03171v1`,
`https://doi.org/10.48550/arXiv.2107.03171`).
-/
set_option autoImplicit false
namespace PNP.SV21CramerCountingAndPseudoAddrCore
open scoped BigOperators
open Finset Matrix PNP.FiniteSearch PNP.BBCMWQuantumQueryPolyCore PNP.BBCMWBlockSensitivityDegreeCore
open PNP.SpectralSensitivityAdv1EquivCore PNP.DeterministicQueryLiftingCore
open PNP.ABKRT21ApproxDegQuarticAndReadOnceCore PNP.SV21ProbDegreeAndSensitivityORCore

/-! ## Section 1: `Lemma 21` (Cramer + Leibniz `|det| ≤ q! ≤ 2^{q^2}`) & Fixed-Length Bit Encoding -/
/-- Factorial upper bound `q! ≤ 2 ^ (q ^ 2)` for all `q : ℕ`. -/
theorem factorial_le_two_pow_sq (q : ℕ) : q.factorial ≤ 2 ^ (q ^ 2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Nat.factorial_succ]; exact (Nat.mul_le_mul Nat.lt_two_pow_self.le ih).trans
      ((Nat.pow_add 2 (q + 1) (q ^ 2)).symm.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith)))
private theorem int_unit_abs_eq_one (u : ℤˣ) : |(u : ℤ)| = 1 := by
  have hm : (u : ℤ).natAbs * ((u⁻¹ : ℤˣ) : ℤ).natAbs = 1 := by
    rw [← Int.natAbs_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  rw [Int.abs_eq_natAbs, Nat.eq_one_of_mul_eq_one_right hm]; rfl
private theorem prod_int_le_one {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs1 := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    nlinarith [h0 a (mem_insert_self a s), h1 a (mem_insert_self a s),
      Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)]
/-- Leibniz determinant bound: every `r × r` integer matrix with entries in `[-1, 1]` has `|det M| ≤ r!`. -/
theorem abs_det_int01_le_factorial {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (r.factorial : ℤ) := by
  rw [Matrix.det_apply']
  have hcard : ∑ _σ : Equiv.Perm (Fin r), (1 : ℤ) = (r.factorial : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; simp
  rw [← hcard]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  simp only [Int.cast_id]; rw [abs_mul, int_unit_abs_eq_one (Equiv.Perm.sign σ), one_mul, Finset.abs_prod]
  exact prod_int_le_one univ _ (fun _ _ => abs_nonneg _) fun i _ => hM (σ i) i
private theorem map_intCast_det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
  simpa using (RingHom.map_det (Int.castRingHom ℝ) M).symm
/-- Gaussian column-pivot row extraction: any `p × r` real matrix with trivial kernel has an `r × r`
row-submatrix with trivial kernel. -/
theorem exists_submatrix_mulVec_inj : ∀ {p r : ℕ} (M : Matrix (Fin p) (Fin r) ℝ),
    (∀ v : Fin r → ℝ, M *ᵥ v = 0 → v = 0) →
    ∃ R : Fin r → Fin p, ∀ v : Fin r → ℝ, (M.submatrix R id) *ᵥ v = 0 → v = 0
  | _, 0, _, _ => ⟨Fin.elim0, fun v _ => funext fun j => Fin.elim0 j⟩
  | p, r + 1, M, hinj => by
    let e : Fin (r + 1) → ℝ := fun j => if j = Fin.last r then 1 else 0
    have he_ne : e ≠ 0 := fun h => by have := congrFun h (Fin.last r); norm_num [e] at this
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p, (M *ᵥ e) i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact he_ne (hinj e (funext hall))
    let c : ℝ := M i₀ (Fin.last r); have hc : c ≠ 0 := by simpa [Matrix.mulVec, dotProduct, e, c] using hi₀
    let M' : Matrix (Fin p) (Fin r) ℝ := fun i j => M i j.castSucc - (M i (Fin.last r) / c) * M i₀ j.castSucc
    have hM'_apply : ∀ (i : Fin p) (u : Fin r → ℝ), (M' *ᵥ u) i = (∑ j : Fin r, M i j.castSucc * u j) -
        (M i (Fin.last r) / c) * ∑ j : Fin r, M i₀ j.castSucc * u j := fun i u => by
      simp only [Matrix.mulVec, dotProduct, M', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have hinj' : ∀ u : Fin r → ℝ, M' *ᵥ u = 0 → u = 0 := fun u hu => by
      let v : Fin (r + 1) → ℝ := Fin.snoc u (-(∑ j : Fin r, M i₀ j.castSucc * u j) / c)
      have hMv : M *ᵥ v = 0 := funext fun i => by
        have hui : (M' *ᵥ u) i = 0 := congrFun hu i; rw [hM'_apply] at hui
        change (∑ j : Fin (r + 1), M i j * v j) = 0
        rw [Fin.sum_univ_castSucc]; dsimp only [v]; rw [Fin.snoc_last]; simp_rw [Fin.snoc_castSucc]
        have : M i (Fin.last r) * (-(∑ j : Fin r, M i₀ j.castSucc * u j) / c) =
            -(M i (Fin.last r) / c * ∑ j : Fin r, M i₀ j.castSucc * u j) := by ring
        linarith
      ext j; simpa [v] using congrFun (hinj v hMv) j.castSucc
    obtain ⟨R', hR'⟩ := exists_submatrix_mulVec_inj M' hinj'; refine ⟨Fin.snoc R' i₀, fun w hw => ?_⟩
    have hlast : (∑ j : Fin r, M i₀ j.castSucc * w j.castSucc) + c * w (Fin.last r) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, c] using congrFun hw (Fin.last r)
    have hprev : (M'.submatrix R' id) *ᵥ (fun j : Fin r => w j.castSucc) = 0 := funext fun k => by
      have hk : (∑ j : Fin r, M (R' k) j.castSucc * w j.castSucc) + M (R' k) (Fin.last r) * w (Fin.last r) = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] using congrFun hw k.castSucc
      change (M' *ᵥ fun j : Fin r => w j.castSucc) (R' k) = 0
      rw [hM'_apply, show ∑ j : Fin r, M i₀ j.castSucc * w j.castSucc = -(c * w (Fin.last r)) by linarith]
      have : (M (R' k) (Fin.last r) / c) * -(c * w (Fin.last r)) =
          -(M (R' k) (Fin.last r) * w (Fin.last r)) := by field_simp [hc]
      linarith
    have hw_init : ∀ j : Fin r, w j.castSucc = 0 := fun j => congrFun (hR' _ hprev) j
    have hc0 : c * w (Fin.last r) = 0 := by simpa [hw_init] using hlast
    ext j; exact Fin.lastCases ((mul_eq_zero.mp hc0).resolve_left hc) hw_init j
/-- **`Lemma 21` (`SV21` Appendix A — Cramer Rational Solution):** real solvability of `{0,1}` linear
system `A x = b` implies rational solvability `x_j = num_j / den` with `1 ≤ den ≤ q!`, `|num_j| ≤ q!`. -/
theorem sv21_lem21_cramer_01 {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℤ) (b : Fin p → ℤ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hsol : ∃ x : Fin q → ℝ, (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ (den : ℕ) (num : Fin q → ℤ), 1 ≤ den ∧ den ≤ q.factorial ∧ (∀ j, |num j| ≤ (q.factorial : ℤ)) ∧
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j => (num j : ℝ) / (den : ℝ)) = fun i => (b i : ℝ) := by
  classical
  let AR : Matrix (Fin p) (Fin q) ℝ := A.map (Int.cast : ℤ → ℝ); let bR : Fin p → ℝ := fun i => (b i : ℝ)
  have hex : ∃ k : ℕ, ∃ x : Fin q → ℝ, AR *ᵥ x = bR ∧ (univ.filter fun j => x j ≠ 0).card = k := by
    obtain ⟨x₀, hx₀⟩ := hsol; exact ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨x, hx_eq, hCr⟩ := Nat.find_spec hex
  let C : Finset (Fin q) := univ.filter fun j => x j ≠ 0; let r : ℕ := C.card; let eC : Fin r ≃ C := C.equivFin.symm
  let M : Matrix (Fin p) (Fin r) ℝ := fun i l => AR i (eC l).1
  have hsum_C : ∀ (i : Fin p) (y : Fin q → ℝ), (∀ j ∉ C, y j = 0) →
      (AR *ᵥ y) i = ∑ l : Fin r, AR i (eC l).1 * y (eC l).1 := fun i y hy => by
    simp only [Matrix.mulVec, dotProduct]
    have h0 : ∑ j ∈ univ.filter (fun j : Fin q => j ∉ C), AR i j * y j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hy j (Finset.mem_filter.mp hj).2, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin q => j ∈ C), h0, add_zero,
      show univ.filter (fun j : Fin q => j ∈ C) = C by ext j; simp, ← Finset.sum_attach C, ← Finset.univ_eq_attach]
    exact (Equiv.sum_comp eC fun c : C => AR i c.1 * y c.1).symm
  have hMinj : ∀ v : Fin r → ℝ, M *ᵥ v = 0 → v = 0 := fun v hv => by
    by_contra hne
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin r, v l₀ ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
    let j₀ : Fin q := (eC l₀).1; let t : ℝ := x j₀ / v l₀
    let vExt : Fin q → ℝ := fun j => if h : j ∈ C then v (eC.symm ⟨j, h⟩) else 0
    let x' : Fin q → ℝ := fun j => x j - t * vExt j
    have hvExt_mul : AR *ᵥ vExt = M *ᵥ v := funext fun i => by
      rw [hsum_C i vExt fun j hj => dite_eq_right hj]; exact Finset.sum_congr rfl fun l _ => by simp [vExt, M]
    have hx'_sol : AR *ᵥ x' = bR := by
      change AR *ᵥ (x - t • vExt) = bR
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx_eq, hvExt_mul, hv, smul_zero, sub_zero]
    have hsub : (univ.filter fun j => x' j ≠ 0) ⊆ C.erase j₀ := fun j hj => by
      have hx'j : x' j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hjC : j ∈ C := by_contra fun hnc => hx'j <| by
        have hx0 : x j = 0 := not_not.mp fun h => hnc (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
        simp [x', vExt, hx0, hnc]
      refine Finset.mem_erase.mpr ⟨fun hjj => hx'j ?_, hjC⟩
      subst hjj; dsimp only [x', vExt]; rw [dite_eq_left (eC l₀).2, eC.symm_apply_apply l₀]; dsimp only [t]
      field_simp [hl₀]; ring
    have hlt : (univ.filter fun j => x' j ≠ 0).card < Nat.find hex := (Finset.card_le_card hsub).trans_lt <| by
      rw [Finset.card_erase_of_mem (eC l₀).2, ← hCr]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨j₀, (eC l₀).2⟩) (by decide)
    exact Nat.find_min hex hlt ⟨x', hx'_sol, rfl⟩
  obtain ⟨R, hB_inj⟩ := exists_submatrix_mulVec_inj M hMinj
  let BZ : Matrix (Fin r) (Fin r) ℤ := fun k l => A (R k) (eC l).1; let bZ : Fin r → ℤ := fun k => b (R k)
  let BR : Matrix (Fin r) (Fin r) ℝ := M.submatrix R id; have hBR_eq : BR = BZ.map (Int.cast : ℤ → ℝ) := rfl
  have hBZ_det_ne : BZ.det ≠ 0 := fun h0 => by
    have hBR0 : BR.det = 0 := by rw [hBR_eq, map_intCast_det, h0]; simp
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBR0; exact hv_ne (hB_inj v hv0)
  have hBZ_abs : ∀ k l, |BZ k l| ≤ 1 := fun k l => by rcases hA (R k) (eC l).1 with h | h <;> simp [BZ, h]
  have hr_le_q : r ≤ q := (Finset.card_le_univ C).trans_eq (Fintype.card_fin q)
  have hdet_le : |BZ.det| ≤ (q.factorial : ℤ) :=
    (abs_det_int01_le_factorial BZ hBZ_abs).trans (by exact_mod_cast Nat.factorial_le hr_le_q)
  let xC : Fin r → ℝ := fun l => x (eC l).1
  have hBR_xC : BR *ᵥ xC = fun k => (bZ k : ℝ) := funext fun k => by
    have hk := congrFun hx_eq (R k)
    rwa [hsum_C (R k) x fun j hj => not_not.mp fun h => hj (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)] at hk
  let cr : Fin r → ℤ := BZ.cramer bZ; have hcramer_Z : BZ *ᵥ cr = BZ.det • bZ := Matrix.mulVec_cramer BZ bZ
  have hBR_cramer : BR *ᵥ (fun l => (cr l : ℝ) / (BZ.det : ℝ)) = fun k => (bZ k : ℝ) := funext fun k => by
    have hkR : ∑ l : Fin r, (BZ k l : ℝ) * (cr l : ℝ) = (BZ.det : ℝ) * (bZ k : ℝ) := by
      exact_mod_cast (by simpa [Matrix.mulVec, dotProduct] using congrFun hcramer_Z k :
        ∑ l : Fin r, BZ k l * cr l = BZ.det * bZ k)
    simp only [Matrix.mulVec, dotProduct, hBR_eq, Matrix.map_apply]
    rw [show ∑ l : Fin r, (BZ k l : ℝ) * ((cr l : ℝ) / (BZ.det : ℝ)) =
        (∑ l : Fin r, (BZ k l : ℝ) * (cr l : ℝ)) / (BZ.det : ℝ) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring,
      hkR, mul_div_cancel_left₀ _ (by exact_mod_cast hBZ_det_ne)]
  have hxC_eq : xC = fun l => (cr l : ℝ) / (BZ.det : ℝ) :=
    sub_eq_zero.mp (hB_inj _ (by rw [Matrix.mulVec_sub, hBR_xC, hBR_cramer, sub_self]))
  let den : ℕ := BZ.det.natAbs; let sgn : ℤ := if 0 ≤ BZ.det then 1 else -1
  let num : Fin q → ℤ := fun j => if h : j ∈ C then sgn * cr (eC.symm ⟨j, h⟩) else 0
  have hsgn_det : sgn * BZ.det = (den : ℤ) := by
    dsimp only [sgn, den]; by_cases h0 : 0 ≤ BZ.det
    · rw [ite_eq_left h0, one_mul, Int.natAbs_of_nonneg h0]
    · rw [ite_eq_right h0, neg_one_mul, ← abs_of_neg (lt_of_not_ge h0), Int.abs_eq_natAbs]
  have hnum_le : ∀ j : Fin q, |num j| ≤ (q.factorial : ℤ) := fun j => by
    dsimp only [num]; by_cases hj : j ∈ C
    · rw [dite_eq_left hj, abs_mul, show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, one_mul]
      dsimp only [cr]; rw [Matrix.cramer_apply]
      refine (abs_det_int01_le_factorial _ fun k l => ?_).trans (by exact_mod_cast Nat.factorial_le hr_le_q)
      by_cases hl : l = eC.symm ⟨j, hj⟩
      · subst hl; simp only [Matrix.updateCol_self]; rcases hb (R k) with h | h <;> simp [bZ, h]
      · simp only [Matrix.updateCol_ne hl]; exact hBZ_abs k l
    · rw [dite_eq_right hj, abs_zero]; positivity
  have hsol_eq : (fun j : Fin q => (num j : ℝ) / (den : ℝ)) = x := funext fun j => by
    dsimp only [num]; by_cases hj : j ∈ C
    · rw [dite_eq_left hj]
      have hxj : x j = (cr (eC.symm ⟨j, hj⟩) : ℝ) / (BZ.det : ℝ) := by
        simpa [xC, eC.apply_symm_apply ⟨j, hj⟩] using congrFun hxC_eq (eC.symm ⟨j, hj⟩)
      have hdenR : (den : ℝ) = (sgn : ℝ) * (BZ.det : ℝ) := by exact_mod_cast hsgn_det.symm
      rw [hxj, hdenR, Int.cast_mul, mul_div_mul_left _ _ (by dsimp only [sgn]; split_ifs <;> norm_num)]
    · rw [dite_eq_right hj, show x j = 0 from not_not.mp fun h => hj (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)]; simp
  refine ⟨den, num, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hBZ_det_ne), ?_, hnum_le, hsol_eq ▸ hx_eq⟩
  exact_mod_cast (Int.abs_eq_natAbs BZ.det).symm.trans_le hdet_le
/-- Bounded integer Cramer box: `den ∈ [1, 2^{q^2}]` and `num_j ∈ [-q!, q!]` stored as `Fin` indices. -/
abbrev CramerBox (q : ℕ) := Fin (2 ^ (q ^ 2)) × (Fin q → Fin (2 ^ (q ^ 2 + 2)))
/-- Fixed-length `L`-bit encoding (`Fin L → Bool`) of `CramerBox q` whenever `q^2 + q * (q^2 + 2) ≤ L`. -/
noncomputable def encodeCramerBox (q L : ℕ) (t : CramerBox q) : Fin L → Bool :=
  fun k => Nat.testBit (Fintype.equivFin (CramerBox q) t).val k.val
/-- `encodeCramerBox q L` is injective whenever `q^2 + q * (q^2 + 2) ≤ L`. -/
theorem encodeCramerBox_injective {q L : ℕ} (hL : q ^ 2 + q * (q ^ 2 + 2) ≤ L) :
    Function.Injective (encodeCramerBox q L) := fun t₁ t₂ h => by
  have hcard : Fintype.card (CramerBox q) = 2 ^ (q ^ 2 + q * (q ^ 2 + 2)) := by
    simp only [CramerBox, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]; congr 1; ring
  have hlt : ∀ t : CramerBox q, (Fintype.equivFin (CramerBox q) t).val < 2 ^ L := fun t =>
    (Fintype.equivFin (CramerBox q) t).2.trans_le (hcard ▸ Nat.pow_le_pow_right (by decide) hL)
  refine (Fintype.equivFin (CramerBox q)).injective (Fin.ext (Nat.eq_of_testBit_eq fun k => ?_))
  by_cases hk : k < L
  · exact congrFun h ⟨k, hk⟩
  · have hpow : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)
    rw [Nat.testBit_lt_two_pow ((hlt t₁).trans_le hpow), Nat.testBit_lt_two_pow ((hlt t₂).trans_le hpow)]

/-! ## Section 2: `Appendix A` / `Lemma 17` (`[SV21-E4]` Repaired, Pure-`ℕ` `11^{10} < 32 · 10^9`) -/
/-- Number of multilinear monomials in `m` variables of degree `≤ d` is at most `(m + 1) ^ d`. -/
theorem card_lowDegMonomials_le (m d : ℕ) :
    (univ.filter fun S : Finset (Fin m) => S.card ≤ d).card ≤ (m + 1) ^ d := by
  classical
  let Sub := { S : Finset (Fin m) // S.card ≤ d }
  let g : Sub → (Fin d → Option (Fin m)) := fun S k => S.1.toList[k.val]?
  have hmem : ∀ (S : Sub) (x : Fin m), x ∈ S.1 ↔ ∃ k : Fin d, g S k = some x := fun S x =>
    ⟨fun hx => by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
      refine ⟨⟨i, hi.trans_le (by simpa using S.2)⟩, ?_⟩
      change S.1.toList[i]? = some x; rw [List.getElem?_eq_getElem hi, hget],
     fun ⟨_, hk⟩ => by
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hk; exact Finset.mem_toList.mp (List.getElem_mem hi)⟩
  have hle := Fintype.card_le_of_injective g fun S₁ S₂ h =>
    Subtype.ext (Finset.ext fun x => (hmem S₁ x).trans (by simp_rw [h]; exact (hmem S₂ x).symm))
  rw [Fintype.card_subtype] at hle; simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using hle
/-- Exact pure-`ℕ` constant check `11 ^ 10 < 32 * 10 ^ 9` (`25,937,424,601 < 32,000,000,000`). -/
theorem eleven_pow_ten_lt_32_mul_ten_pow_nine : 11 ^ 10 < 32 * 10 ^ 9 := by norm_num
/-- `[SV21-E4]` Refutation witnesses for Appendix A (`10 q^3 ≤ m^{4d}` at `m = 1, 2, d = 1` and `M = 33`). -/
theorem sv21_e4_appA_refutations :
    ¬ (10 * 2 ^ 3 ≤ 1 ^ (4 * 1)) ∧ ¬ (10 * 3 ^ 3 ≤ 2 ^ (4 * 1)) ∧ ¬ ((1 / 2 : ℝ) ^ (33 / 10 : ℕ) < 1 / 10) := by
  norm_num
/-- Pure-`ℕ` binomial tail inequality (zero real binary entropy): `(∑_{j ≤ M/10} C(M, j))^{10} < 2^{5M}`. -/
theorem binom_tail_one_tenth_pow10_lt {M : ℕ} (hM : 1 ≤ M) :
    (∑ j ∈ Finset.range (M / 10 + 1), M.choose j) ^ 10 < 2 ^ (5 * M) := by
  let k := M / 10; have hkM : 10 * k ≤ M := Nat.mul_div_le M 10
  have h11 : 10 ^ (M - k) * ∑ j ∈ Finset.range (k + 1), M.choose j ≤ 11 ^ M := by
    rw [Finset.mul_sum, show 11 = 1 + 10 from rfl, add_pow 1 10 M]
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp only [one_pow, one_mul]
    exact Nat.mul_le_mul_right (M.choose j) (Nat.pow_le_pow_right (by decide : 0 < 10) (show M - k ≤ M - j by omega))
  have hpow10 : 10 ^ (9 * M) * (∑ j ∈ Finset.range (k + 1), M.choose j) ^ 10 ≤ (11 ^ 10) ^ M := by
    calc 10 ^ (9 * M) * (∑ j ∈ Finset.range (k + 1), M.choose j) ^ 10
        ≤ 10 ^ (10 * (M - k)) * (∑ j ∈ Finset.range (k + 1), M.choose j) ^ 10 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
      _ = (10 ^ (M - k) * ∑ j ∈ Finset.range (k + 1), M.choose j) ^ 10 := by
          rw [mul_pow, ← pow_mul, mul_comm 10 (M - k)]
      _ ≤ (11 ^ 10) ^ M := (Nat.pow_le_pow_left h11 10).trans_eq (by rw [← pow_mul, mul_comm M 10, pow_mul])
  have hlt32 : (11 ^ 10) ^ M < 10 ^ (9 * M) * 2 ^ (5 * M) :=
    (Nat.pow_lt_pow_left eleven_pow_ten_lt_32_mul_ten_pow_nine (by omega)).trans_eq
      (by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, mul_pow, ← pow_mul, ← pow_mul, mul_comm])
  exact Nat.lt_of_mul_lt_mul_left (hpow10.trans_lt hlt32)
/-- **`Lemma 17` (`SV21` Appendix A, `[SV21-E4]` Repaired):** for `X ⊆ {0, 1}^m` with
`X.card ≥ max 14 (100 * (m + 1) ^ (3 * d))`, `< 2^{|X|} / 10` functions `X → Bool` have `pdeg_{1/10} ≤ d`. -/
theorem sv21_lem17_random_fn_count {m d : ℕ} (X : Finset (Assignment m))
    (hM : max 14 (100 * (m + 1) ^ (3 * d)) ≤ X.card) :
    10 * (univ.filter fun h : X → Bool =>
      ∃ g : Assignment m → Bool, (∀ x : X, g x.1 = h x) ∧ pdegEps g (1 / 10) ≤ d).card < 2 ^ X.card := by
  classical
  let M := X.card; let k := M / 10
  have hM14 : 14 ≤ M := (le_max_left _ _).trans hM
  have hM100 : 100 * (m + 1) ^ (3 * d) ≤ M := (le_max_right _ _).trans hM
  let Mon : Finset (Finset (Fin m)) := univ.filter fun S : Finset (Fin m) => S.card ≤ d
  let q := Mon.card; let eMon : Fin q ≃ Mon := Mon.equivFin.symm
  have hq_pos : 1 ≤ q := Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hbit_le : q ^ 2 + q * (q ^ 2 + 2) ≤ k := by
    have h4 : q ^ 2 + q * (q ^ 2 + 2) ≤ 10 * q ^ 3 := by nlinarith
    have hq3 : q ^ 3 ≤ (m + 1) ^ (3 * d) :=
      (Nat.pow_le_pow_left (card_lowDegMonomials_le m d) 3).trans_eq (by rw [← pow_mul, mul_comm d 3])
    have : 100 * q ^ 3 ≤ M := (Nat.mul_le_mul_left 100 hq3).trans hM100; omega
  let evalBox : CramerBox q → Assignment m → Bool := fun t x =>
    decide ((∑ j : Fin q, (((t.2 j).val : ℤ) - (q.factorial : ℤ) : ℝ) /
      ((t.1.val + 1 : ℕ) : ℝ) * mono ℝ (eMon j).1 x) = 1)
  let decodeCode : (Fin k → Bool) → CramerBox q := fun c =>
    if h : ∃ t : CramerBox q, encodeCramerBox q k t = c then Classical.choose h
    else ⟨⟨0, Nat.two_pow_pos _⟩, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩
  have hdecode : ∀ t : CramerBox q, decodeCode (encodeCramerBox q k t) = t := fun t => by
    have hex : ∃ t', encodeCramerBox q k t' = encodeCramerBox q k t := ⟨t, rfl⟩
    dsimp only [decodeCode]; rw [dite_eq_left hex]; exact encodeCramerBox_injective hbit_le (Classical.choose_spec hex)
  let Wit := { E : Finset X // E.card ≤ k } × (Fin k → Bool) × (Fin k → Bool)
  let recon : Wit → (X → Bool) := fun ⟨⟨E, hE⟩, c, ev⟩ x =>
    if hx : x ∈ E then ev ⟨(E.equivFin ⟨x, hx⟩).val, lt_of_lt_of_le (E.equivFin ⟨x, hx⟩).2 hE⟩
    else evalBox (decodeCode c) x.1
  let Bad : Finset (X → Bool) := univ.filter fun h : X → Bool =>
    ∃ g : Assignment m → Bool, (∀ x : X, g x.1 = h x) ∧ pdegEps g (1 / 10) ≤ d
  have hBad_sub : Bad ⊆ univ.image recon := fun h hh => by
    obtain ⟨g, hgh, hpdeg⟩ := (Finset.mem_filter.mp hh).2
    obtain ⟨P, hPd, hPcomp⟩ := hasProbDeg_pdegEps g (ε := 1 / 10) (by norm_num)
    have hPdeg : P.degBound ≤ d := hPd.trans hpdeg
    let badCnt : Fin P.supp → ℕ := fun ω => (X.filter fun x => (P.poly ω).eval x ≠ bitVal ℝ (g x)).card
    have hsum_bad : ∑ ω : Fin P.supp, P.weight ω * (badCnt ω : ℝ) ≤ (M : ℝ) / 10 := by
      have hswap : ∑ ω : Fin P.supp, P.weight ω * (badCnt ω : ℝ) = ∑ x ∈ X, P.errProb g x := by
        simp only [badCnt, ProbPoly.errProb]
        simp_rw [show ∀ ω, ((X.filter fun x => (P.poly ω).eval x ≠ bitVal ℝ (g x)).card : ℝ) =
            ∑ x ∈ X, if (P.poly ω).eval x ≠ bitVal ℝ (g x) then (1 : ℝ) else 0 from
          fun ω => by rw [Finset.card_filter]; push_cast; rfl, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [hswap]; exact (Finset.sum_le_sum fun x _ => hPcomp x).trans (by simp [M, div_eq_mul_inv])
    obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Fin P.supp, badCnt ω₀ ≤ k := by
      by_contra hall; push Not at hall
      have h10 : (M : ℝ) + 1 ≤ 10 * ∑ ω : Fin P.supp, P.weight ω * (badCnt ω : ℝ) := by
        rw [Finset.mul_sum]
        have := Finset.sum_le_sum fun ω (_ : ω ∈ univ) => (show P.weight ω * ((M : ℝ) + 1) ≤
            10 * (P.weight ω * (badCnt ω : ℝ)) by
          have hk1 := hall ω
          have hM1R : (M : ℝ) + 1 ≤ 10 * (badCnt ω : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 10 * badCnt ω)
          nlinarith [P.weight_nonneg ω])
        rwa [← Finset.sum_mul, P.sum_weight, one_mul] at this
      linarith
    let E : Finset X := univ.filter fun x : X => (P.poly ω₀).eval x.1 ≠ bitVal ℝ (g x.1)
    have hE_card : E.card ≤ k := (Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩) (fun _ _ _ _ h => Subtype.ext h)
      fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩).trans_le hω₀
    let X' : Finset X := univ \ E; let eX' : Fin X'.card ≃ X' := X'.equivFin.symm
    let A : Matrix (Fin X'.card) (Fin q) ℤ := fun i j => if ∀ u ∈ (eMon j).1, (eX' i).1.1 u = true then 1 else 0
    let b : Fin X'.card → ℤ := fun i => if g (eX' i).1.1 then 1 else 0
    have hmono01 : ∀ (S : Finset (Fin m)) (x : Assignment m),
        mono ℝ S x = ((if ∀ u ∈ S, x u = true then (1 : ℤ) else 0 : ℤ) : ℝ) := fun S x => by
      by_cases hall : ∀ u ∈ S, x u = true
      · rw [ite_eq_left hall, Int.cast_one]; exact Finset.prod_eq_one fun u hu => by simp [bitVal, hall u hu]
      · rw [ite_eq_right hall, Int.cast_zero]; push Not at hall; obtain ⟨u, huS, hux⟩ := hall
        exact Finset.prod_eq_zero huS (by simp [bitVal, Bool.eq_false_iff.mpr hux])
    have hsol : ∃ xsol : Fin q → ℝ, (A.map (Int.cast : ℤ → ℝ)) *ᵥ xsol = fun i => (b i : ℝ) := by
      refine ⟨fun j => (P.poly ω₀).coeff (eMon j).1, funext fun i => ?_⟩
      have hx' : (P.poly ω₀).eval (eX' i).1.1 = bitVal ℝ (g (eX' i).1.1) :=
        not_not.mp fun hc => (Finset.mem_sdiff.mp (eX' i).2).2 (Finset.mem_filter.mpr ⟨mem_univ _, hc⟩)
      have hb_eq : (b i : ℝ) = bitVal ℝ (g (eX' i).1.1) := by dsimp only [b]; cases g (eX' i).1.1 <;> simp [bitVal]
      rw [hb_eq, ← hx']; unfold MLPoly.eval MLPoly.evalR
      have hhi : ∑ S ∈ univ.filter (fun S : Finset (Fin m) => ¬ S.card ≤ d),
          (P.poly ω₀).coeff S * ∏ u ∈ S, bitVal ℝ ((eX' i).1.1 u) = 0 := Finset.sum_eq_zero fun S hS => by
        rw [MLPoly.degLe_mono (P.deg_le ω₀) hPdeg S (Nat.lt_of_not_le (Finset.mem_filter.mp hS).2), zero_mul]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset (Fin m) => S.card ≤ d), hhi, add_zero]
      change _ = ∑ S ∈ Mon, (P.poly ω₀).coeff S * mono ℝ S (eX' i).1.1
      rw [← Finset.sum_attach Mon, ← Finset.univ_eq_attach,
        ← Equiv.sum_comp eMon (fun S : Mon => (P.poly ω₀).coeff S.1 * mono ℝ S.1 (eX' i).1.1)]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [A]; rw [hmono01]; ring
    obtain ⟨den, num, hden1, hden_le, hnum_le, hArat⟩ :=
      sv21_lem21_cramer_01 A b (fun i j => by dsimp only [A]; split_ifs <;> simp)
        (fun i => by dsimp only [b]; split_ifs <;> simp) hsol
    have hfq : q.factorial ≤ 2 ^ (q ^ 2) := factorial_le_two_pow_sq q
    have hnum_nonneg : ∀ j, 0 ≤ num j + (q.factorial : ℤ) := fun j => by have := (abs_le.mp (hnum_le j)).1; omega
    have hnum_lt : ∀ j, (num j + (q.factorial : ℤ)).toNat < 2 ^ (q ^ 2 + 2) := fun j => by
      have h1 : num j + (q.factorial : ℤ) ≤ 2 * (q.factorial : ℤ) := by have := (abs_le.mp (hnum_le j)).2; omega
      have h2 : (2 * (q.factorial : ℤ)).toNat < 2 ^ (q ^ 2 + 2) := by
        rw [show (2 * (q.factorial : ℤ)).toNat = 2 * q.factorial by omega, pow_add]; norm_num; omega
      exact (Int.toNat_le_toNat h1).trans_lt h2
    let tBox : CramerBox q := ⟨⟨den - 1, by omega⟩, fun j => ⟨(num j + (q.factorial : ℤ)).toNat, hnum_lt j⟩⟩
    let ev : Fin k → Bool := fun idx => if hlt : idx.val < E.card then h (E.equivFin.symm ⟨idx.val, hlt⟩).1 else false
    refine Finset.mem_image.mpr ⟨⟨⟨E, hE_card⟩, encodeCramerBox q k tBox, ev⟩, mem_univ _, funext fun x => ?_⟩
    dsimp only [recon]; by_cases hxE : x ∈ E
    · rw [dite_eq_left hxE]; dsimp only [ev]; have hlt : (E.equivFin ⟨x, hxE⟩).val < E.card := (E.equivFin ⟨x, hxE⟩).2
      rw [dite_eq_left hlt, show E.equivFin.symm ⟨(E.equivFin ⟨x, hxE⟩).val, hlt⟩ = ⟨x, hxE⟩ from
        E.equivFin.symm_apply_apply ⟨x, hxE⟩]
    · rw [dite_eq_right hxE, hdecode tBox]; dsimp only [evalBox, tBox]
      have hxX' : x ∈ X' := Finset.mem_sdiff.mpr ⟨mem_univ _, hxE⟩
      let i₀ : Fin X'.card := eX'.symm ⟨x, hxX'⟩; have hi₀ : eX' i₀ = ⟨x, hxX'⟩ := eX'.apply_symm_apply ⟨x, hxX'⟩
      have hrow : ∑ j : Fin q, mono ℝ (eMon j).1 x.1 * ((num j : ℝ) / (den : ℝ)) = (b i₀ : ℝ) := by
        have hr0 := congrFun hArat i₀; simp only [Matrix.mulVec, dotProduct] at hr0; rw [← hr0]
        refine Finset.sum_congr rfl fun j _ => ?_
        change mono ℝ (eMon j).1 x.1 * _ = ((A i₀ j : ℤ) : ℝ) * _; rw [hmono01]; dsimp only [A]; rw [hi₀]
      have hden_eq : ((den - 1 + 1 : ℕ) : ℝ) = (den : ℝ) := by exact_mod_cast (show den - 1 + 1 = den by omega)
      have hval : (∑ j : Fin q, (((((num j + (q.factorial : ℤ)).toNat : ℤ) - (q.factorial : ℤ) : ℝ) /
          ((den - 1 + 1 : ℕ) : ℝ)) * mono ℝ (eMon j).1 x.1)) = (b i₀ : ℝ) := by
        rw [hden_eq, ← hrow]; refine Finset.sum_congr rfl fun j _ => ?_
        have hto := Int.toNat_of_nonneg (hnum_nonneg j)
        have hz : ((((num j + (q.factorial : ℤ)).toNat : ℤ) : ℝ) - ((q.factorial : ℤ) : ℝ)) = (num j : ℝ) := by
          exact_mod_cast (by omega : ((num j + (q.factorial : ℤ)).toNat : ℤ) - (q.factorial : ℤ) = num j)
        rw [hz]; ring
      have hbg : decide ((b i₀ : ℝ) = 1) = g x.1 := by
        have hb_i0 : b i₀ = if g x.1 then 1 else 0 := by dsimp only [b]; rw [hi₀]
        rw [hb_i0]; cases g x.1 <;> simp
      rw [hval, hbg, hgh x]
  have hBad_le : Bad.card ≤ Fintype.card Wit :=
    (Finset.card_le_card hBad_sub).trans (Finset.card_image_le.trans (by simp))
  have hcard_E : Fintype.card { E : Finset X // E.card ≤ k } = ∑ j ∈ Finset.range (k + 1), M.choose j := by
    rw [Fintype.card_subtype]
    have hbi : (univ.filter fun E : Finset X => E.card ≤ k) =
        (Finset.range (k + 1)).biUnion (fun j => (univ : Finset X).powersetCard j) := by
      ext E; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun h => ⟨E.card, Nat.lt_succ_of_le h, subset_univ _, rfl⟩,
        fun ⟨_, hj, _, hc⟩ => hc ▸ Nat.lt_succ_iff.mp hj⟩
    rw [hbi, Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun E hi hj =>
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2))]
    exact Finset.sum_congr rfl fun j _ => by simp [Finset.card_powersetCard, M]
  have hWit_card : Fintype.card Wit = (∑ j ∈ Finset.range (k + 1), M.choose j) * 2 ^ (2 * k) := by
    simp only [Wit, Fintype.card_prod, hcard_E, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add, two_mul]
  have h10_pow : (10 * Bad.card) ^ 10 < (2 ^ M) ^ 10 := by
    have h1 : Bad.card ^ 10 < 2 ^ (7 * M) := by
      calc Bad.card ^ 10 ≤ ((∑ j ∈ Finset.range (k + 1), M.choose j) * 2 ^ (2 * k)) ^ 10 :=
            Nat.pow_le_pow_left (hBad_le.trans_eq hWit_card) 10
        _ = (∑ j ∈ Finset.range (k + 1), M.choose j) ^ 10 * 2 ^ (20 * k) := by
            rw [mul_pow, ← pow_mul, show 2 * k * 10 = 20 * k by ring]
        _ < 2 ^ (5 * M) * 2 ^ (2 * M) := Nat.mul_lt_mul_of_lt_of_le
            (binom_tail_one_tenth_pow10_lt (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
        _ = 2 ^ (7 * M) := by rw [← pow_add]; congr 1; ring
    have h10 : 10 ^ 10 < 2 ^ (3 * M) :=
      (by norm_num : 10 ^ 10 < 2 ^ 42).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    calc (10 * Bad.card) ^ 10 = 10 ^ 10 * Bad.card ^ 10 := mul_pow 10 Bad.card 10
      _ < 2 ^ (3 * M) * 2 ^ (7 * M) := Nat.mul_lt_mul_of_lt_of_le h10 h1.le (Nat.two_pow_pos _)
      _ = (2 ^ M) ^ 10 := by rw [← pow_add, ← pow_mul]; congr 1; omega
  by_contra hge; push Not at hge; exact Nat.lt_irrefl _ ((Nat.pow_le_pow_left hge 10).trans_lt h10_pow)

/-! ## Section 3: `Theorem 13`, Caro–Wei, `(r, t)`-Pseudoaddressing, and `Claims 19–20` -/
/-- **`Theorem 13` (`SV21` Section 2 — `D(f) ≤ s(f)^6`):** `HasDTDepth f (maxSens f ^ 6)`. -/
theorem sv21_thm13_hasDTDepth_maxSens_pow6 {n : ℕ} (f : Assignment n → Bool) : HasDTDepth f (maxSens f ^ 6) := by
  have h1 := huang_exactDeg_le_spectralSens_sq f; have h2 := spectralSens_le_maxSens f
  have hsq : (exactDeg f : ℝ) ≤ ((maxSens f ^ 2 : ℕ) : ℝ) := by
    push_cast; have hm := mul_self_le_mul_self (spectralSens_nonneg f) h2; rw [← sq, ← sq] at hm; exact h1.trans hm
  have hdeg : exactDeg f ≤ maxSens f ^ 2 := by exact_mod_cast hsq
  have hbs : bs f ≤ maxSens f ^ 4 := (bs_le_exactDeg_sq f).trans ((Nat.pow_le_pow_left hdeg 2).trans_eq (by ring))
  obtain ⟨T, hTd, hTf⟩ := midrijanis_hasDTDepth_bs_mul_exactDeg f
  exact ⟨T, hTd.trans ((Nat.mul_le_mul hbs hdeg).trans_eq (by ring)), hTf⟩
/-- **Caro–Wei Theorem:** every finite symmetric irreflexive graph admits `I ⊆ S` with `∑ 1/(deg_S + 1) ≤ |I|`. -/
theorem caro_wei_indep_set {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (hsym : ∀ u v, adj u v → adj v u) :
    ∀ S : Finset V, ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
      ∑ u ∈ S, (1 : ℝ) / (((S.filter (adj u)).card : ℝ) + 1) ≤ (I.card : ℝ) := by
  intro S; induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hS : S.Nonempty
    · let degS : V → ℕ := fun u => (S.filter (adj u)).card
      obtain ⟨v, hvS, hdv⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image degS) (hS.image degS))
      have hmin : ∀ u ∈ S, degS v ≤ degS u := fun u hu => hdv.trans_le (Finset.min'_le _ _ (mem_image_of_mem degS hu))
      let Nv : Finset V := insert v (S.filter (adj v)); let S' : Finset V := S \ Nv
      have hNv_sub : Nv ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, Finset.filter_subset _ _⟩
      have hNv_card : Nv.card = degS v + 1 := Finset.card_insert_of_notMem fun h => hirr v (mem_filter.mp h).2
      have hS'_lt : S'.card < k := hn ▸ Finset.card_lt_card ⟨Finset.sdiff_subset,
        fun hsub => (Finset.mem_sdiff.mp (hsub hvS)).2 (Finset.mem_insert_self v _)⟩
      obtain ⟨I', hI'sub, hI'ind, hI'sum⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, hI'sub.trans Finset.sdiff_subset⟩,
        fun x hx y hy hxy => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hirr _ hxy
        · exact (mem_sdiff.mp (hI'sub hy')).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (hI'sub hy')).1, hxy⟩))
        · exact (mem_sdiff.mp (hI'sub hx')).2
            (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (hI'sub hx')).1, hsym x y hxy⟩))
        · exact hI'ind x hx' y hy' hxy
      · rw [Finset.card_insert_of_notMem fun hvI' => (mem_sdiff.mp (hI'sub hvI')).2 (mem_insert_self v _)]; push_cast
        have hsplit : (∑ u ∈ S, (1 : ℝ) / ((degS u : ℝ) + 1)) =
            (∑ u ∈ Nv, (1 : ℝ) / ((degS u : ℝ) + 1)) + ∑ u ∈ S', (1 : ℝ) / ((degS u : ℝ) + 1) := by
          conv_lhs => rw [← Finset.union_sdiff_of_subset hNv_sub]; exact Finset.sum_union Finset.disjoint_sdiff
        change (∑ u ∈ S, (1 : ℝ) / ((degS u : ℝ) + 1)) ≤ (I'.card : ℝ) + 1
        rw [hsplit, add_comm (I'.card : ℝ) 1]; refine add_le_add ?_ ((Finset.sum_le_sum fun u _ => ?_).trans hI'sum)
        · refine (Finset.sum_le_sum fun u hu => one_div_le_one_div_of_le (a := (degS v : ℝ) + 1) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (hmin u (hNv_sub hu)) 1)).trans_eq ?_
          rw [Finset.sum_const, hNv_card, nsmul_eq_mul]; push_cast
          exact mul_one_div_cancel (a := (degS v : ℝ) + 1) (by positivity)
        · have hsub_deg : (S'.filter (adj u)).card ≤ degS u :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          exact one_div_le_one_div_of_le (a := ((S'.filter (adj u)).card : ℝ) + 1) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hsub_deg 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
/-- Turán / Caro–Wei average-degree corollary: `∑ v, deg(v) ≤ n * D` implies `(D + 1) * |Z'| ≥ n`. -/
theorem indep_set_of_sum_deg_le {n D : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (hsym : ∀ u v, adj u v → adj v u)
    (hsum : ∑ v : Fin n, (univ.filter (adj v)).card ≤ n * D) :
    ∃ Z' : Finset (Fin n), (∀ u ∈ Z', ∀ v ∈ Z', ¬ adj u v) ∧ n ≤ (D + 1) * Z'.card := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  · obtain ⟨Z', -, hZ'ind, hZ'cw⟩ := caro_wei_indep_set adj hirr hsym univ; refine ⟨Z', hZ'ind, ?_⟩
    let f : Fin n → ℝ := fun v => Real.sqrt (((univ.filter (adj v)).card : ℝ) + 1)
    let g : Fin n → ℝ := fun v => 1 / Real.sqrt (((univ.filter (adj v)).card : ℝ) + 1)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) f g
    have hfg : ∑ v : Fin n, f v * g v = (n : ℝ) := by
      simp [show ∀ v : Fin n, f v * g v = 1 from fun v => mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by positivity))]
    have hf2 : ∑ v : Fin n, f v ^ 2 ≤ (n : ℝ) * ((D : ℝ) + 1) := by
      simp_rw [show ∀ v : Fin n, f v ^ 2 = ((univ.filter (adj v)).card : ℝ) + 1 from
        fun v => Real.sq_sqrt (by positivity), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsumR : (∑ v : Fin n, ((univ.filter (adj v)).card : ℝ)) ≤ (n : ℝ) * (D : ℝ) := by exact_mod_cast hsum
      linarith
    have hg2 : ∑ v : Fin n, g v ^ 2 ≤ (Z'.card : ℝ) := by
      simp_rw [show ∀ v : Fin n, g v ^ 2 = (1 : ℝ) / (((univ.filter (adj v)).card : ℝ) + 1) from fun v => by
        dsimp only [g]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]]; exact hZ'cw
    rw [hfg] at hcs
    have hprod := hcs.trans (mul_le_mul hf2 hg2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    exact_mod_cast (show (n : ℝ) ≤ ((D : ℝ) + 1) * (Z'.card : ℝ) by nlinarith)
/-- `[SV21-E2]` Refutation witness (`d = 2` on `Fin 9`): `|P_i| = 4` yields symmetrized degree `8 = 4d > 2d`. -/
theorem sv21_e2_claim19_avg_deg_refutation :
    let P : Fin 9 → Finset (Fin 9) := fun i =>
      univ.image fun δ : Fin 4 => ⟨(i.val + δ.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
    let adj : Fin 9 → Fin 9 → Prop := fun i j => i ≠ j ∧ (j ∈ P i ∨ i ∈ P j)
    (∀ i : Fin 9, (P i).card = 4 ∧ i ∉ P i) ∧
    (∑ i : Fin 9, (univ.filter fun j => i ≠ j ∧ (j ∈ P i ∨ i ∈ P j)).card = 72) ∧
    (∀ I : Finset (Fin 9), (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) → 8 * I.card < 9) := by
  intro P adj; have hall_adj : ∀ u v : Fin 9, u ≠ v → adj u v := by decide
  refine ⟨by decide, by decide, fun I hI => ?_⟩
  have : I.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by_contra fun huv => hI u hu v hv (hall_adj u v huv)
  omega
/-- Root-to-leaf query path traced by `T` on input `x`. -/
def dtPath {n : ℕ} : QueryDT n Bool → Assignment n → List (Fin n × Bool)
  | .leaf _, _ => [] | .branch q k, x => (q, x q) :: dtPath (k (x q)) x
/-- Syntactic validity of a root-to-leaf path `p` in `T` terminating at leaf value `out`. -/
inductive IsValidDTPath {n : ℕ} : QueryDT n Bool → List (Fin n × Bool) → Bool → Prop
  | leaf (v : Bool) : IsValidDTPath (.leaf v) [] v
  | branch (q : Fin n) (k : Bool → QueryDT n Bool) (b : Bool) (p : List (Fin n × Bool)) (out : Bool) :
      IsValidDTPath (k b) p out → IsValidDTPath (.branch q k) ((q, b) :: p) out
private theorem dtPath_isValid {n : ℕ} (T : QueryDT n Bool) (x : Assignment n) :
    IsValidDTPath T (dtPath T x) (T.eval x) := by
  induction T with | leaf v => exact .leaf v | branch q k ih => exact .branch q k (x q) _ _ (ih (x q))
private theorem eval_eq_of_validDTPath {n : ℕ} {T : QueryDT n Bool} {p : List (Fin n × Bool)} {out : Bool}
    (h : IsValidDTPath T p out) {x : Assignment n} (hx : ∀ qb ∈ p, x qb.1 = qb.2) : T.eval x = out := by
  induction h with
  | leaf _ => rfl
  | branch q k b p out _ ih =>
    simp only [PNP.QueryTFNP.QueryDT.eval, hx (q, b) List.mem_cons_self]
    exact ih fun qb hqb => hx qb (List.mem_cons_of_mem _ hqb)
private theorem validDTPath_length_le {n : ℕ} {T : QueryDT n Bool} {p : List (Fin n × Bool)} {out : Bool}
    (h : IsValidDTPath T p out) : p.length ≤ dtDepth T := by
  induction h with
  | leaf _ => simp [dtDepth]
  | branch q k b p out _ ih =>
    simp only [List.length_cons, dtDepth]
    cases b <;> [exact Nat.succ_le_succ (ih.trans (Nat.le_max_left _ _));
      exact Nat.succ_le_succ (ih.trans (Nat.le_max_right _ _))]
private def mapVarsDT {n m : ℕ} (ν : Fin n → Fin m) : QueryDT n Bool → QueryDT m Bool
  | .leaf v => .leaf v | .branch q k => .branch (ν q) fun b => mapVarsDT ν (k b)
private theorem mapVarsDT_eval {n m : ℕ} (ν : Fin n → Fin m) (T : QueryDT n Bool) (y : Assignment m) :
    (mapVarsDT ν T).eval y = T.eval (fun i => y (ν i)) := by
  induction T with | leaf _ => rfl | branch q k ih => exact ih (y (ν q))
private theorem mapVarsDT_validPath {n m : ℕ} (ν : Fin n → Fin m) {T : QueryDT n Bool}
    {p : List (Fin n × Bool)} {out : Bool} (h : IsValidDTPath T p out) :
    IsValidDTPath (mapVarsDT ν T) (p.map fun qb => (ν qb.1, qb.2)) out := by
  induction h with | leaf v => exact .leaf v | branch q k b p out _ ih => exact .branch (ν q) _ b _ out ih
private def dedupDT {n : ℕ} (seen : Fin n → Option Bool) : QueryDT n Bool → QueryDT n Bool
  | .leaf v => .leaf v
  | .branch q k => match seen q with
    | some b => dedupDT seen (k b) | none => .branch q fun b => dedupDT (Function.update seen q (some b)) (k b)
private theorem dedupDT_depth_le {n : ℕ} (T : QueryDT n Bool) : ∀ seen : Fin n → Option Bool,
    dtDepth (dedupDT seen T) ≤ dtDepth T := by
  induction T with
  | leaf _ => intro _; exact le_rfl
  | branch q k ih =>
    intro seen; unfold dedupDT; cases seen q with
    | some b =>
      dsimp only [dtDepth]; cases b <;> [exact (ih false seen).trans ((Nat.le_max_left _ _).trans (Nat.le_succ _));
        exact (ih true seen).trans ((Nat.le_max_right _ _).trans (Nat.le_succ _))]
    | none => dsimp only [dtDepth]; exact Nat.succ_le_succ (max_le_max (ih false _) (ih true _))
private theorem dedupDT_eval {n : ℕ} (T : QueryDT n Bool) : ∀ (seen : Fin n → Option Bool) (x : Assignment n),
    (∀ i b, seen i = some b → x i = b) → (dedupDT seen T).eval x = T.eval x := by
  induction T with
  | leaf _ => intro _ _ _; rfl
  | branch q k ih =>
    intro seen x hseen; unfold dedupDT; cases h : seen q with
    | some b => rw [ih b seen x hseen]; simp [PNP.QueryTFNP.QueryDT.eval, hseen q b h]
    | none =>
      dsimp only [PNP.QueryTFNP.QueryDT.eval]; refine ih (x q) _ x fun i b hib => ?_
      by_cases hiq : i = q
      · subst hiq; rw [Function.update_self] at hib; exact Option.some.inj hib
      · rw [Function.update_of_ne hiq] at hib; exact hseen i b hib
private theorem dtPath_dedupDT_mem {n : ℕ} (T : QueryDT n Bool) : ∀ (seen : Fin n → Option Bool)
    (x : Assignment n) {qb : Fin n × Bool}, qb ∈ dtPath (dedupDT seen T) x → seen qb.1 = none ∧ qb.2 = x qb.1 := by
  induction T with
  | leaf _ => intro _ _ _ h; simp [dedupDT, dtPath] at h
  | branch q k ih =>
    intro seen x qb h; unfold dedupDT at h; cases hs : seen q with
    | some b => rw [hs] at h; exact ih b seen x h
    | none =>
      rw [hs] at h; simp only [dtPath, List.mem_cons] at h; rcases h with rfl | htail
      · exact ⟨hs, rfl⟩
      · obtain ⟨hnone, hval⟩ := ih (x q) (Function.update seen q (some (x q))) x htail
        have hne : qb.1 ≠ q := fun heq => by subst heq; rw [Function.update_self] at hnone; cases hnone
        rw [Function.update_of_ne hne] at hnone; exact ⟨hnone, hval⟩
/-- Witness bundle for `(P1)`–`(P2)` on addressed coordinate `j : Fin t` in `T`. -/
structure PseudoAddrPathWitness {r t : ℕ} (T : QueryDT (r + t) Bool) (j : Fin t) where
  -- Shared prefix, 0-output suffix, 1-output suffix, and 0-branch bit at `z_j`.
  pref : List (Fin (r + t) × Bool)
  suf0 : List (Fin (r + t) × Bool)
  suf1 : List (Fin (r + t) × Bool)
  b0 : Bool
  valid0 : IsValidDTPath T (pref ++ (Fin.natAdd r j, b0) :: suf0) false
  valid1 : IsValidDTPath T (pref ++ (Fin.natAdd r j, !b0) :: suf1) true
  onlyY : ∀ qb ∈ pref ++ suf0 ++ suf1, ∃ k : Fin r, qb.1 = Fin.castAdd t k
  consistent : ∀ qb₁ ∈ pref ++ suf0 ++ suf1, ∀ qb₂ ∈ pref ++ suf0 ++ suf1, qb₁.1 = qb₂.1 → qb₁.2 = qb₂.2
/-- `(r, t)`-Pseudoaddressing Boolean function (`SV21` Section 3.2, conditions `(P1)` and `(P2)`). -/
def IsPseudoAddressing (r t : ℕ) (g : Assignment (r + t) → Bool) : Prop :=
  ∃ T : QueryDT (r + t) Bool, (∀ w, T.eval w = g w) ∧ ∀ j : Fin t, Nonempty (PseudoAddrPathWitness T j)
private structure DivergeWitness {n : ℕ} (Tf : QueryDT n Bool) (a : Assignment n) (i : Fin n) where
  pref : List (Fin n × Bool)
  suf0 : List (Fin n × Bool)
  suf1 : List (Fin n × Bool)
  b0 : Bool
  valid0 : IsValidDTPath Tf (pref ++ (i, b0) :: suf0) false
  valid1 : IsValidDTPath Tf (pref ++ (i, !b0) :: suf1) true
  clean : ∀ qb ∈ pref ++ suf0 ++ suf1, qb.1 ≠ i ∧ qb.2 = a qb.1
  len0 : pref.length + 1 + suf0.length ≤ dtDepth Tf
  len1 : pref.length + 1 + suf1.length ≤ dtDepth Tf
private theorem branch_dtDepth_ge {n : ℕ} (q : Fin n) (f : Bool → QueryDT n Bool) (b : Bool) :
    dtDepth (f b) + 1 ≤ dtDepth (.branch q f) := by
  dsimp only [dtDepth]; cases b <;> [exact Nat.succ_le_succ (Nat.le_max_left _ _);
    exact Nat.succ_le_succ (Nat.le_max_right _ _)]
private theorem extract_diverge_paths {n : ℕ} (T : QueryDT n Bool) : ∀ (seen : Fin n → Option Bool)
    (a : Assignment n) (i : Fin n), (dedupDT seen T).eval a ≠ (dedupDT seen T).eval (flipBit a i) →
    Nonempty (DivergeWitness (dedupDT seen T) a i) := by
  induction T with
  | leaf _ => intro _ _ _ hne; exact (hne rfl).elim
  | branch q k ih =>
    intro seen a i hne; unfold dedupDT at hne ⊢; cases hs : seen q with
    | some b => rw [hs] at hne; exact ih b seen a i hne
    | none =>
      rw [hs] at hne; let fn : Bool → QueryDT n Bool := fun b => dedupDT (Function.update seen q (some b)) (k b)
      by_cases hqi : q = i
      · subst hqi
        let x₀ : Assignment n := if (fn (a q)).eval a = false then a else flipBit a q
        let x₁ : Assignment n := if (fn (a q)).eval a = false then flipBit a q else a; let b0 : Bool := x₀ q
        have hne' : (fn (a q)).eval a ≠ (fn (!a q)).eval (flipBit a q) := by
          simpa [PNP.QueryTFNP.QueryDT.eval, flipBit_self, fn] using hne
        have h01 : (fn b0).eval x₀ = false ∧ (fn (!b0)).eval x₁ = true ∧ (∀ u ≠ q, x₀ u = a u ∧ x₁ u = a u) := by
          dsimp only [x₀, x₁, b0]; cases hfa : (fn (a q)).eval a
          · rw [hfa] at hne'; exact ⟨by simpa using hfa, by simpa using Bool.eq_true_of_not_eq_false hne'.symm,
              fun u hu => ⟨rfl, flipBit_ne_coord a hu⟩⟩
          · rw [hfa] at hne'; have hff : (fn (!a q)).eval (flipBit a q) = false := Bool.eq_false_iff.mpr hne'.symm
            exact ⟨by simpa [flipBit_self] using hff, by simpa [flipBit_self, Bool.not_not] using hfa,
              fun u hu => ⟨flipBit_ne_coord a hu, rfl⟩⟩
        have hcl : ∀ (b : Bool) (y : Assignment n), (∀ u ≠ q, y u = a u) →
            ∀ qb ∈ dtPath (fn b) y, qb.1 ≠ q ∧ qb.2 = a qb.1 := fun b y hy qb hqb => by
          obtain ⟨hnone, hval⟩ := dtPath_dedupDT_mem (k b) _ y hqb
          have hne_q : qb.1 ≠ q := fun heq => by subst heq; rw [Function.update_self] at hnone; cases hnone
          exact ⟨hne_q, hval.trans (hy qb.1 hne_q)⟩
        exact ⟨{
          pref := [], suf0 := dtPath (fn b0) x₀, suf1 := dtPath (fn (!b0)) x₁, b0 := b0
          valid0 := by simpa using IsValidDTPath.branch q fn b0 _ false (h01.1 ▸ dtPath_isValid (fn b0) x₀)
          valid1 := by simpa using IsValidDTPath.branch q fn (!b0) _ true (h01.2.1 ▸ dtPath_isValid (fn (!b0)) x₁)
          clean := fun qb hqb => by
            simp only [List.nil_append, List.mem_append] at hqb
            exact hqb.elim (hcl b0 x₀ (fun u hu => (h01.2.2 u hu).1) qb)
              (hcl (!b0) x₁ (fun u hu => (h01.2.2 u hu).2) qb)
          len0 := by
            dsimp only [List.length_nil, zero_add]
            have h1 := validDTPath_length_le (dtPath_isValid (fn b0) x₀); have h2 := branch_dtDepth_ge q fn b0
            dsimp only [fn] at h1 h2 ⊢; omega
          len1 := by
            dsimp only [List.length_nil, zero_add]
            have h1 := validDTPath_length_le (dtPath_isValid (fn (!b0)) x₁); have h2 := branch_dtDepth_ge q fn (!b0)
            dsimp only [fn] at h1 h2 ⊢; omega }⟩
      · have hne_sub : (fn (a q)).eval a ≠ (fn (a q)).eval (flipBit a i) := by
          simpa [PNP.QueryTFNP.QueryDT.eval, flipBit_ne_coord a hqi, fn] using hne
        obtain ⟨w⟩ := ih (a q) _ a i hne_sub; have hd_le := branch_dtDepth_ge q fn (a q); dsimp only [fn] at hd_le
        exact ⟨{
          pref := (q, a q) :: w.pref, suf0 := w.suf0, suf1 := w.suf1, b0 := w.b0
          valid0 := .branch q fn (a q) _ false w.valid0, valid1 := .branch q fn (a q) _ true w.valid1
          clean := fun qb hqb => by
            simp only [List.cons_append, List.mem_cons] at hqb; exact hqb.elim (fun h => h ▸ ⟨hqi, rfl⟩) (w.clean qb)
          len0 := by have := w.len0; simp only [List.length_cons]; omega
          len1 := by have := w.len1; simp only [List.length_cons]; omega }⟩
/-- **`Claim 19` (`SV21` Section 3.2, `[SV21-E2]` Repaired):** truly `n`-variate `f` of DT depth `d ≥ 1`
has `|P_i| ≤ 2d - 2`, `(4d - 3)|Z'| ≥ n`, and `r = 10 d^2`, `5 d t > n` with `f ∘ ν` `(r, t)`-pseudoaddressing. -/
theorem sv21_claim19_pseudoAddressing_of_dtDepth {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {f : Assignment n → Bool} (hf : TrulyNVariate f) (hdt : HasDTDepth f d) :
    ∃ (t : ℕ) (Z' : Finset (Fin n)) (P : Fin n → Finset (Fin n)) (ν : Fin n → Fin (10 * d ^ 2 + t)),
      (∀ i, (P i).card ≤ 2 * d - 2 ∧ i ∉ P i) ∧ n ≤ (4 * d - 3) * Z'.card ∧ 4 * Z'.card ≤ 5 * t ∧ n < 5 * d * t ∧
      IsPseudoAddressing (10 * d ^ 2) t (fun w => f (fun i => w (ν i))) := by
  classical
  obtain ⟨T₀, hT₀d, hT₀f⟩ := hdt; let Tf : QueryDT n Bool := dedupDT (fun _ => none) T₀
  have hTfd : dtDepth Tf ≤ d := (dedupDT_depth_le T₀ _).trans hT₀d
  have hTff : ∀ x, Tf.eval x = f x := fun x =>
    (dedupDT_eval T₀ (fun _ => none) x fun _ _ h => by simp at h).trans (hT₀f x)
  have hex_i : ∀ i : Fin n, ∃ a : Assignment n, Nonempty (DivergeWitness Tf a i) := fun i => by
    obtain ⟨a, ha⟩ := hf i; exact ⟨a, extract_diverge_paths T₀ _ a i (by rw [hTff, hTff]; exact ha.symm)⟩
  choose aWit hWit using hex_i
  let wit : ∀ i : Fin n, DivergeWitness Tf (aWit i) i := fun i => Classical.choice (hWit i)
  let allNodes : Fin n → List (Fin n × Bool) := fun i => (wit i).pref ++ (wit i).suf0 ++ (wit i).suf1
  let P : Fin n → Finset (Fin n) := fun i => ((allNodes i).map Prod.fst).toFinset
  have hP_prop : ∀ i : Fin n, (P i).card ≤ 2 * d - 2 ∧ i ∉ P i := fun i => by
    have hl0 := (wit i).len0.trans hTfd; have hl1 := (wit i).len1.trans hTfd
    refine ⟨(List.toFinset_card_le _).trans (by
      dsimp only [allNodes]; simp only [List.length_map, List.length_append]; omega), fun hi => ?_⟩
    obtain ⟨qb, hqb, hfst⟩ := List.mem_map.mp (List.mem_toFinset.mp hi); exact ((wit i).clean qb hqb).1 hfst
  let adj : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ (j ∈ P i ∨ i ∈ P j)
  have hsum_deg : ∑ i : Fin n, (univ.filter (adj i)).card ≤ n * (4 * d - 4) := by
    have h1 : ∑ i : Fin n, (univ.filter (adj i)).card ≤
        ∑ i : Fin n, ((P i).card + (univ.filter fun j => i ∈ P j).card) := Finset.sum_le_sum fun i _ => by
      have hsub : univ.filter (adj i) ⊆ P i ∪ univ.filter (fun j => i ∈ P j) := fun j hj =>
        ((Finset.mem_filter.mp hj).2.2).elim (Finset.mem_union_left _) fun h2 =>
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, h2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hswap : ∑ i : Fin n, (univ.filter fun j => i ∈ P j).card = ∑ j : Fin n, (P j).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter]; congr 1; ext i; simp
    rw [Finset.sum_add_distrib, hswap] at h1
    have hPsum : ∑ i : Fin n, (P i).card ≤ n * (2 * d - 2) :=
      (Finset.sum_le_sum fun i _ => (hP_prop i).1).trans (by simp)
    have : 2 * (2 * d - 2) = 4 * d - 4 := by omega
    nlinarith
  obtain ⟨Z', hZ'ind, hZ'card⟩ := indep_set_of_sum_deg_le adj (fun _ h => h.1 rfl)
    (fun _ _ ⟨hne, hor⟩ => ⟨hne.symm, hor.symm⟩) hsum_deg
  rw [show 4 * d - 4 + 1 = 4 * d - 3 by omega] at hZ'card
  have hZ'pos : 1 ≤ Z'.card := by
    by_contra h0; have hz : Z'.card = 0 := by omega
    rw [hz, mul_zero] at hZ'card; omega
  let r : ℕ := 10 * d ^ 2; let U : Finset (Fin n) := univ \ Z'; have hr_pos : 0 < r := by positivity
  have hPU : ∀ i ∈ Z', P i ⊆ U := fun i hi j hj => Finset.mem_sdiff.mpr ⟨mem_univ _, fun hjZ =>
    hZ'ind i hi j hjZ ⟨fun h => (hP_prop i).2 (h ▸ hj), Or.inl hj⟩⟩
  let Ω := U → Fin r
  let isGood : Ω → Fin n → Prop := fun ν' i =>
    ∀ u ∈ P i, ∀ v ∈ P i, ∀ (hu : u ∈ U) (hv : v ∈ U), ν' ⟨u, hu⟩ = ν' ⟨v, hv⟩ → u = v
  have hbad_bound : ∀ i ∈ Z', 5 * (univ.filter fun ν' : Ω => ¬ isGood ν' i).card ≤ Fintype.card Ω := fun i hi => by
    let pairs : Finset (Fin n × Fin n) := (P i ×ˢ P i).filter fun p => p.1 < p.2
    have hpairs_2d : pairs.card ≤ 2 * d ^ 2 := by
      let pairsR : Finset (Fin n × Fin n) := (P i ×ˢ P i).filter fun p => p.2 < p.1
      have hdisj : Disjoint pairs pairsR := Finset.disjoint_left.mpr fun p h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsub : pairs ∪ pairsR ⊆ P i ×ˢ P i :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have heq : pairsR.card = pairs.card := Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.2, h1.1⟩, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        fun p hp => by
          have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact ⟨(p.2, p.1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.2, h1.1⟩, (Finset.mem_filter.mp hp).2⟩, rfl⟩
      have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
      rw [heq, Finset.card_product] at hle
      have hsq : (P i).card ^ 2 ≤ 4 * d ^ 2 := (Nat.pow_le_pow_left (hP_prop i).1 2).trans
        ((Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans_eq (by ring))
      nlinarith
    have hbad_sub : (univ.filter fun ν' : Ω => ¬ isGood ν' i) ⊆
        pairs.biUnion (fun p => if hp : p ∈ pairs then
          univ.filter (fun ν' : Ω => ν' ⟨p.1, hPU i hi (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩ =
            ν' ⟨p.2, hPU i hi (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩) else ∅) := fun ν' hν' => by
      have ⟨u, huP, v, hvP, huU, hvU, heq, hne⟩ :
          ∃ u ∈ P i, ∃ v ∈ P i, ∃ (hu : u ∈ U) (hv : v ∈ U), ν' ⟨u, hu⟩ = ν' ⟨v, hv⟩ ∧ u ≠ v := by
        simpa [isGood] using (Finset.mem_filter.mp hν').2
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · have hp : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huP, hvP⟩, hlt⟩
        exact Finset.mem_biUnion.mpr ⟨(u, v), hp, by simp [hp, heq]⟩
      · exact (hne rfl).elim
      · have hp : (v, u) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvP, huP⟩, hgt⟩
        exact Finset.mem_biUnion.mpr ⟨(v, u), hp, by simp [hp, heq.symm]⟩
    have hbi_le : r * (univ.filter fun ν' : Ω => ¬ isGood ν' i).card ≤ pairs.card * Fintype.card Ω := by
      refine (Nat.mul_le_mul_left r ((Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le)).trans ?_
      rw [Finset.mul_sum]
      refine le_of_eq ((Finset.sum_congr rfl (g := fun _ => Fintype.card Ω) fun p hp => ?_).trans (by simp))
      rw [dite_eq_left hp]
      let u1 : U := ⟨p.1, hPU i hi (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩
      let u2 : U := ⟨p.2, hPU i hi (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩
      have hu_ne : u1 ≠ u2 := fun h => ne_of_lt (Finset.mem_filter.mp hp).2 (congrArg Subtype.val h)
      let eBij : Fin r × { ν' : Ω // ν' u1 = ν' u2 } ≃ Ω :=
        { toFun := fun ⟨c, ν'⟩ => Function.update ν'.1 u1 c
          invFun := fun ν' => ⟨ν' u1, ⟨Function.update ν' u1 (ν' u2),
            by rw [Function.update_self, Function.update_of_ne hu_ne.symm]⟩⟩
          left_inv := fun ⟨c, ⟨ν', hν'⟩⟩ => Prod.ext (Function.update_self u1 c ν')
            (Subtype.ext <| funext fun u => by
              by_cases hu : u = u1
              · subst hu; simp [Function.update_of_ne hu_ne.symm, hν']
              · simp [Function.update_of_ne hu])
          right_inv := fun ν' => funext fun u => by by_cases hu : u = u1 <;> [subst hu; skip] <;> simp [*] }
      have hce := Fintype.card_congr eBij
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hce; exact hce
    have h5 : 5 * pairs.card ≤ r := by dsimp only [r]; omega
    have hmul : r * (5 * (univ.filter fun ν' : Ω => ¬ isGood ν' i).card) ≤ r * Fintype.card Ω := by
      calc r * (5 * (univ.filter fun ν' : Ω => ¬ isGood ν' i).card)
          = 5 * (r * (univ.filter fun ν' : Ω => ¬ isGood ν' i).card) := by ring
        _ ≤ 5 * (pairs.card * Fintype.card Ω) := Nat.mul_le_mul_left 5 hbi_le
        _ = (5 * pairs.card) * Fintype.card Ω := by ring
        _ ≤ r * Fintype.card Ω := Nat.mul_le_mul_right _ h5
    exact Nat.le_of_mul_le_mul_left hmul hr_pos
  have hOmega_pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hr_pos⟩⟩
  obtain ⟨ν', hν'⟩ : ∃ ν' : Ω, 5 * (Z'.filter fun i => ¬ isGood ν' i).card ≤ Z'.card := by
    by_contra hall; push Not at hall
    have hsum1 : Fintype.card Ω * (Z'.card + 1) ≤ 5 * ∑ ν' : Ω, (Z'.filter fun i => ¬ isGood ν' i).card := by
      rw [Finset.mul_sum, ← Finset.card_univ]
      exact (by simp : (univ : Finset Ω).card * (Z'.card + 1) = ∑ _ν' : Ω, (Z'.card + 1)).trans_le
        (Finset.sum_le_sum fun ν' _ => hall ν')
    have hswap : ∑ ν' : Ω, (Z'.filter fun i => ¬ isGood ν' i).card =
        ∑ i ∈ Z', (univ.filter fun ν' : Ω => ¬ isGood ν' i).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hsum2 : 5 * ∑ i ∈ Z', (univ.filter fun ν' : Ω => ¬ isGood ν' i).card ≤ Z'.card * Fintype.card Ω := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun i hi => hbad_bound i hi).trans (by simp)
    rw [hswap] at hsum1; nlinarith
  let G : Finset (Fin n) := Z'.filter fun i => isGood ν' i; let t : ℕ := G.card
  have hpart : G.card + (Z'.filter fun i => ¬ isGood ν' i).card = Z'.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext x; by_cases h : isGood ν' x <;> simp [h]
  have h5t : 4 * Z'.card ≤ 5 * t := by dsimp only [t]; omega
  have h5dt : n < 5 * d * t := by
    have h1 : 4 * d * Z'.card ≤ 5 * d * t := by nlinarith
    have h2 : (4 * d - 3) * Z'.card + 3 * Z'.card = 4 * d * Z'.card := by
      have : 4 * d - 3 + 3 = 4 * d := by omega
      nlinarith
    omega
  let eG : Fin t ≃ G := G.equivFin.symm
  let ν : Fin n → Fin (r + t) := fun i =>
    if hiU : i ∈ U then Fin.castAdd t (ν' ⟨i, hiU⟩)
    else if hiG : i ∈ G then Fin.natAdd r (eG.symm ⟨i, hiG⟩) else Fin.castAdd t ⟨0, hr_pos⟩
  refine ⟨t, Z', P, ν, hP_prop, hZ'card, h5t, h5dt, mapVarsDT ν Tf,
    fun w => (mapVarsDT_eval ν Tf w).trans (hTff _), fun j => ?_⟩
  let i : Fin n := (eG j).1; have hiG : i ∈ G := (eG j).2
  have hiZ' : i ∈ Z' := (Finset.mem_filter.mp hiG).1; have hiGood : isGood ν' i := (Finset.mem_filter.mp hiG).2
  have hν_i : ν i = Fin.natAdd r j := by
    have hnotU : i ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hiZ'
    dsimp only [ν]; rw [dite_eq_right hnotU, dite_eq_left hiG]
    exact congrArg (Fin.natAdd r) ((Equiv.symm_apply_eq eG).mpr rfl)
  let mapL : List (Fin n × Bool) → List (Fin (r + t) × Bool) := List.map fun qb => (ν qb.1, qb.2)
  have hmap_all : mapL (wit i).pref ++ mapL (wit i).suf0 ++ mapL (wit i).suf1 = mapL (allNodes i) := by
    simp [mapL, allNodes, List.map_append]
  exact ⟨{
    pref := mapL (wit i).pref, suf0 := mapL (wit i).suf0, suf1 := mapL (wit i).suf1, b0 := (wit i).b0
    valid0 := by simpa [mapL, List.map_append, hν_i] using mapVarsDT_validPath ν (wit i).valid0
    valid1 := by simpa [mapL, List.map_append, hν_i] using mapVarsDT_validPath ν (wit i).valid1
    onlyY := fun qb hqb => by
      rw [hmap_all] at hqb; obtain ⟨qb₀, hqb₀, rfl⟩ := List.mem_map.mp hqb
      have huU : qb₀.1 ∈ U := hPU i hiZ' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨qb₀, hqb₀, rfl⟩))
      exact ⟨ν' ⟨qb₀.1, huU⟩, by dsimp only [ν]; rw [dite_eq_left huU]⟩
    consistent := fun qb₁ h₁ qb₂ h₂ heq_fst => by
      rw [hmap_all] at h₁ h₂
      obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp h₁; obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp h₂
      have hP1 : u₁.1 ∈ P i := List.mem_toFinset.mpr (List.mem_map.mpr ⟨u₁, hu₁, rfl⟩)
      have hP2 : u₂.1 ∈ P i := List.mem_toFinset.mpr (List.mem_map.mpr ⟨u₂, hu₂, rfl⟩)
      have hU1 : u₁.1 ∈ U := hPU i hiZ' hP1; have hU2 : u₂.1 ∈ U := hPU i hiZ' hP2
      dsimp only [ν] at heq_fst; rw [dite_eq_left hU1, dite_eq_left hU2] at heq_fst
      have hu_eq : u₁.1 = u₂.1 := hiGood u₁.1 hP1 u₂.1 hP2 hU1 hU2 (Fin.ext (by simpa using congrArg Fin.val heq_fst))
      rw [((wit i).clean u₁ hu₁).2, ((wit i).clean u₂ hu₂).2, hu_eq] }⟩
/-- Join an addressing assignment `y : Assignment r` and addressed assignment `z : Assignment t`. -/
def joinYZ {r t : ℕ} (y : Assignment r) (z : Assignment t) : Assignment (r + t) := Fin.addCases y z
/-- **`Claim 20` (`SV21` Section 3.2, `[SV21-E3]` Exact `|X| = t` Uniqueness + Lower Bound):**
every `(r, t)`-pseudoaddressing `g` admits `X ⊆ {0, 1}^r` of exact size `X.card = t` with
`Assignment t ≃ (X → Bool)`, and `t ≥ max 14 (100 (r + 1)^{3d}) ⇒ d < pdeg_{1/10}(g) ≤ 41 pdeg(g)`. -/
theorem sv21_claim20_pseudoAddressing_pdeg_lower {r t : ℕ} {g : Assignment (r + t) → Bool}
    (hg : IsPseudoAddressing r t g) :
    (∃ X : Finset (Assignment r), X.card = t ∧
      ∃ Φ : Assignment t ≃ (X → Bool), ∀ (z : Assignment t) (x : X), Φ z x = g (joinYZ x.1 z)) ∧
    ∀ d : ℕ, max 14 (100 * (r + 1) ^ (3 * d)) ≤ t → d < pdegEps g (1 / 10) ∧ d < 41 * pdeg g := by
  classical
  obtain ⟨T, hTg, hpaths⟩ := hg; let w : ∀ j : Fin t, PseudoAddrPathWitness T j := fun j => Classical.choice (hpaths j)
  let allW : ∀ j : Fin t, List (Fin (r + t) × Bool) := fun j => (w j).pref ++ (w j).suf0 ++ (w j).suf1
  let a : Fin t → Assignment r := fun j k =>
    if h : ∃ b : Bool, (Fin.castAdd t k, b) ∈ allW j then Classical.choose h else false
  have ha_eval : ∀ (j : Fin t) (z : Assignment t), g (joinYZ (a j) z) = decide (z j ≠ (w j).b0) := fun j z => by
    rw [← hTg]
    have hY_ok : ∀ qb ∈ allW j, joinYZ (a j) z qb.1 = qb.2 := fun qb hqb => by
      obtain ⟨k, hk⟩ := (w j).onlyY qb hqb; have hex : ∃ b : Bool, (Fin.castAdd t k, b) ∈ allW j := ⟨qb.2, hk ▸ hqb⟩
      have heq_b : Classical.choose hex = qb.2 := (w j).consistent _ (Classical.choose_spec hex) qb hqb hk.symm
      rw [hk]; simp only [joinYZ, Fin.addCases_left, a, dite_eq_left hex, heq_b]
    by_cases hzj : z j = (w j).b0
    · rw [decide_eq_false (not_not.mpr hzj)]; refine eval_eq_of_validDTPath (w j).valid0 fun qb hqb => ?_
      simp only [List.mem_append, List.mem_cons] at hqb; rcases hqb with hp | rfl | h0
      · exact hY_ok qb (by dsimp only [allW]; simp [hp])
      · simp [joinYZ, hzj]
      · exact hY_ok qb (by dsimp only [allW]; simp [h0])
    · rw [decide_eq_true hzj]; have hnot : z j = !(w j).b0 := by cases h1 : z j <;> cases h2 : (w j).b0 <;> simp_all
      refine eval_eq_of_validDTPath (w j).valid1 fun qb hqb => ?_
      simp only [List.mem_append, List.mem_cons] at hqb; rcases hqb with hp | rfl | h1
      · exact hY_ok qb (by dsimp only [allW]; simp [hp])
      · simp [joinYZ, hnot]
      · exact hY_ok qb (by dsimp only [allW]; simp [h1])
  have ha_inj : Function.Injective a := fun j₁ j₂ heq => by
    by_contra hne; let z₁ : Assignment t := fun _ => (w j₁).b0
    let z₂ : Assignment t := Function.update z₁ j₁ (!(w j₁).b0)
    have hg1 : g (joinYZ (a j₁) z₁) ≠ g (joinYZ (a j₁) z₂) := by rw [ha_eval, ha_eval]; simp [z₁, z₂]
    have hg2 : g (joinYZ (a j₂) z₁) = g (joinYZ (a j₂) z₂) := by
      rw [ha_eval, ha_eval]; simp [z₂, Function.update_of_ne (Ne.symm hne)]
    exact hg1 (by rwa [heq])
  let X : Finset (Assignment r) := univ.image a
  have hXcard : X.card = t := by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  let eX : Fin t ≃ X := Equiv.ofBijective (fun j => ⟨a j, Finset.mem_image_of_mem a (mem_univ j)⟩)
    ⟨fun j₁ j₂ h => ha_inj (congrArg Subtype.val h), fun x => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp x.2; exact ⟨j, Subtype.ext hj⟩⟩
  let Φ : Assignment t ≃ (X → Bool) :=
    { toFun := fun z x => g (joinYZ x.1 z)
      invFun := fun h j => if h (eX j) then !(w j).b0 else (w j).b0
      left_inv := fun z => funext fun j => by
        dsimp only; simp only [show g (joinYZ (eX j).1 z) = decide (z j ≠ (w j).b0) from ha_eval j z]
        cases z j <;> cases (w j).b0 <;> simp
      right_inv := fun h => funext fun x => by
        let j := eX.symm x; have hj : eX j = x := eX.apply_symm_apply x; rw [← hj]; change g (joinYZ (a j) _) = h (eX j)
        rw [ha_eval]; cases hh : h (eX j) <;> cases hb : (w j).b0 <;> simp [hh, hb] }
  refine ⟨⟨X, hXcard, Φ, fun _ _ => rfl⟩, fun d ht => ?_⟩
  have hlt17 := sv21_lem17_random_fn_count X (hXcard.symm ▸ ht)
  have hcard_univ : (univ : Finset (X → Bool)).card = 2 ^ X.card := by simp
  have hlt_all : (univ.filter fun h : X → Bool =>
      ∃ f : Assignment r → Bool, (∀ x : X, f x.1 = h x) ∧ pdegEps f (1 / 10) ≤ d).card <
      (univ : Finset (X → Bool)).card := by omega
  obtain ⟨h₀, -, hh₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_all
  let z₀ : Assignment t := Φ.symm h₀; let f₀ : Assignment r → Bool := fun y => g (joinYZ y z₀)
  have hf₀_gt : d < pdegEps f₀ (1 / 10) := by
    by_contra hle; push Not at hle
    exact hh₀_not (Finset.mem_filter.mpr ⟨mem_univ _, f₀, fun x => congrFun (Φ.apply_symm_apply h₀) x, hle⟩)
  let σ : Fin (r + t) → Sum (Fin r) Bool := Fin.addCases (fun k => .inl k) (fun j => .inr (z₀ j))
  have hf₀_eq : f₀ = fun y : Assignment r => g (fun i => match σ i with | .inl k => y k | .inr b => b) :=
    funext fun y => congrArg g (funext fun i =>
      Fin.addCases (fun k => by simp [joinYZ, σ]) (fun j => by simp [joinYZ, σ]) i)
  have hd_lt10 : d < pdegEps g (1 / 10) :=
    lt_of_lt_of_le hf₀_gt (hf₀_eq ▸ sv21_fact9_2_restrict g σ (by norm_num))
  exact ⟨hd_lt10, lt_of_lt_of_le hd_lt10 (sv21_fact9_3_one_tenth_le_41_pdeg g)⟩
end PNP.SV21CramerCountingAndPseudoAddrCore
