/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import PNP.SSS09UpperTriangDepth2PITCore
import PNP.NisanWigdersonDetPermDepth3LB

/-!
# Depth-2 Matrix Impossibility Theorems (`U_2(F)` & Degree-Restricted `M_2(F)`) — Saha–Saptharishi–Saxena (2009)

This module formalizes the unconditional lower bounds and impossibility theorems of Chandan Saha,
Ramprasad Saptharishi, and Nitin Saxena, *The Power of Depth 2 Circuits over Algebras*, FSTTCS 2009
(`doi:10.4230/LIPIcs.FSTTCS.2009.2333`) / `arXiv:0904.2058v1` (`doi:10.48550/arXiv.0904.2058`) /
ECCC TR09-036, over **every** field `[Field F]` (including characteristic `2`):

1. **`Theorem 1.8` (`FSTTCS Theorem 7`, Repaired with `[SSS09-E4]`):** Every entry of every depth-2
   `U_2(F)` circuit is linear modulo a proper ideal `(l₁, l₂)` of two affine linear forms, handling
   vanishing diagonal entries (`d_k = 0`) and proportional-ideal collisions (`1 ∈ (p, l)`).
2. **`r`-Robustness, Char-Free Polarization Rank, Companion-Matrix `Lemma 4.4`, & `Corollary 4.1`:**
   Proves `bilinear_restrict_finrank_ge`, `(m - 1)`-robustness of `Q_{2m}`, the char-free
   companion-matrix proof that every non-vanishing `weightedPermPoly n w` (`n ≥ 2`, hence `detPoly`
   and `permPoly`) is `(n - 1)`-robust, and the unified origin-shift theorem
   `not_modTwoLinearIsLinear_of_isRobust2`, yielding unconditional `U_2(F)` impossibility for
   `Q_{2m}` (`m ≥ 3`, incl. `Q_6`), `detPoly F n`, and `permPoly F n` (`n ≥ 3`).
3. **`FSTTCS Lemma 17` (`[SSS09-E5a]`), `Theorem 4.3` (`[SSS09-E5b]`), & `M_2(F)` Corollaries:**
   Normal-form lemma with the explicit `c₁ = 0` column-swap branch, robustness-drop lemma, and full
   strong-induction impossibility proving NO degree-restricted depth-2 `M_2(F)` circuit computes any
   `5`-robust polynomial (`d ≥ 2`), including `Q_{12}`, `detPoly F n`, and `permPoly F n` (`n ≥ 6`).
-/

namespace PNP.SSS09Depth2MatrixImpossibilityTheorem

open Matrix MvPolynomial
open PNP.KS07Depth3 PNP.SSS09UpperTriangDepth2PITCore
open PNP.AlgebraicNaturalProofsCore PNP.MultilinearFormulaAndLogProdCore
open PNP.NisanWigdersonDetPermDepth3LB

/-! ## Section 1: `Theorem 1.8` (`U_2(F)` Linearization Mod Two Forms) & `[SSS09-E4]` -/

/-- **Linear Modulo Two Affine Linear Forms (`Theorem 1.8` / `FSTTCS Theorem 7`):**
There exist affine linear forms `l₁, l₂, lM` such that `1 ∉ Ideal.span {l₁, l₂}` and
`f - lM ∈ Ideal.span {l₁, l₂}`. -/
def ModTwoLinearIsLinear {F : Type} [CommRing F] {n : Nat} (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ l₁ l₂ lM : LinForm F n,
    (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({l₁.toPoly, l₂.toPoly} : Set (MvPolynomial (Fin n) F)) ∧
    f - lM.toPoly ∈ Ideal.span ({l₁.toPoly, l₂.toPoly} : Set (MvPolynomial (Fin n) F))

private def lfAdd {F : Type} [CommRing F] {n : Nat} (a b : LinForm F n) : LinForm F n :=
  { coeffs := fun j => a.coeffs j + b.coeffs j, const := a.const + b.const }
private def lfHomog {F : Type} [CommRing F] {n : Nat} (h : Fin n → F) : LinForm F n := { coeffs := h, const := 0 }
private def linMat2 {F : Type} {n : Nat} (a b c d : LinForm F n) : LinearMat2 F n :=
  ⟨fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)⟩
private theorem lfAdd_toPoly {F : Type} [CommRing F] {n : Nat} (a b : LinForm F n) :
    (lfAdd a b).toPoly = a.toPoly + b.toPoly := by
  unfold lfAdd LinForm.toPoly; simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
private theorem linForm_toPoly_of_coeffs_zero {F : Type} [CommRing F] {n : Nat} {l : LinForm F n}
    (h : l.coeffs = 0) : l.toPoly = C l.const := by unfold LinForm.toPoly; simp [h]
private theorem exists_ne_zero_of_fun_ne_zero {α β : Type*} [Zero β] {f : α → β} (hf : f ≠ 0) :
    ∃ a, f a ≠ 0 := by by_contra h; push Not at h; exact hf (funext h)
private theorem span_singleton_le_pair {R : Type*} [CommRing R] (a b : R) :
    Ideal.span ({a} : Set R) ≤ Ideal.span ({a, b} : Set R) :=
  Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))
private theorem map_eq_zero_of_mem_span {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {T : Set R} {p : R} (hf : ∀ g ∈ T, f g = 0) (hp : p ∈ Ideal.span T) : f p = 0 :=
  RingHom.mem_ker.mp ((Ideal.span_le.mpr fun g hg => RingHom.mem_ker.mpr (hf g hg)) hp)
private theorem map_eq_zero_of_mem_pair {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a b p : R} (ha : f a = 0) (hb : f b = 0) (hp : p ∈ Ideal.span ({a, b} : Set R)) : f p = 0 :=
  map_eq_zero_of_mem_span f (fun _ hg => by
    rcases Set.mem_insert_iff.mp hg with rfl | h2; exact ha; rw [Set.mem_singleton_iff.mp h2]; exact hb) hp

/-- Any set `S` of polynomials sharing a common zero `x : Fin n → F` generates a proper ideal. -/
theorem not_one_mem_span_of_eval_zero {F : Type} [Field F] {n : Nat}
    (S : Set (MvPolynomial (Fin n) F)) (x : Fin n → F) (hx : ∀ g ∈ S, eval x g = 0) :
    (1 : MvPolynomial (Fin n) F) ∉ Ideal.span S := fun h1 => by
  have h0 := map_eq_zero_of_mem_span (eval x) hx h1; simp at h0

private theorem linForm_exists_zero_of_coeffs_ne_zero {F : Type} [Field F] {n : Nat}
    (l : LinForm F n) (hne : l.coeffs ≠ 0) : ∃ x : Fin n → F, eval x l.toPoly = 0 := by
  classical
  rcases exists_ne_zero_of_fun_ne_zero hne with ⟨j₀, hj₀⟩
  refine ⟨fun v => if v = j₀ then -(l.coeffs j₀)⁻¹ * l.const else 0, ?_⟩
  unfold LinForm.toPoly
  simp only [map_add, map_sum, map_mul, eval_C, eval_X, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hj₀]; ring
private theorem elim_two_indep {F : Type} [Field F] {n : Nat} (l₁ l₂ : LinForm F n)
    (j₀ j₁ : Fin n) (hj₀ : l₁.coeffs j₀ ≠ 0)
    (hr : (lfAdd l₂ (scaleLinForm (-(l₂.coeffs j₀ * (l₁.coeffs j₀)⁻¹)) l₁)).coeffs j₁ ≠ 0) :
    ∃ x : Fin n → F, eval x l₁.toPoly = 0 ∧ eval x l₂.toPoly = 0 := by
  classical
  let c : F := l₂.coeffs j₀ * (l₁.coeffs j₀)⁻¹; let r : LinForm F n := lfAdd l₂ (scaleLinForm (-c) l₁)
  have hr_poly : r.toPoly = l₂.toPoly - C c * l₁.toPoly := by rw [lfAdd_toPoly, toPoly_scaleLinForm, map_neg]; ring
  have hr_j0 : r.coeffs j₀ = 0 := by
    change l₂.coeffs j₀ + (-c) * l₁.coeffs j₀ = 0; simp only [c]; field_simp [hj₀]; ring
  have hne : j₁ ≠ j₀ := fun h => by subst h; exact hr hr_j0
  let x₁ : F := -(r.coeffs j₁)⁻¹ * r.const; let x₀ : F := -(l₁.coeffs j₀)⁻¹ * (l₁.coeffs j₁ * x₁ + l₁.const)
  let x : Fin n → F := fun v => if v = j₀ then x₀ else if v = j₁ then x₁ else 0
  have heval_x : ∀ l : LinForm F n, eval x l.toPoly = l.coeffs j₀ * x₀ + l.coeffs j₁ * x₁ + l.const := fun l => by
    unfold LinForm.toPoly; simp only [map_add, map_sum, map_mul, eval_C, eval_X]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩)]
    have hrest : ∑ v ∈ (Finset.univ.erase j₀).erase j₁, l.coeffs v * x v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        simp [x, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1]
    rw [hrest, add_zero, show x j₀ = x₀ by simp [x], show x j₁ = x₁ by simp [x, hne]]
  have hr' : r.coeffs j₁ ≠ 0 := hr
  have hl1 : eval x l₁.toPoly = 0 := by
    rw [heval_x]; dsimp only [x₀]; rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hj₀]; ring
  have hr0 : eval x r.toPoly = 0 := by
    rw [heval_x, hr_j0, zero_mul, zero_add]; dsimp only [x₁]; rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hr']; ring
  have hl2 : eval x l₂.toPoly = 0 := by
    have h := congrArg (eval x) hr_poly; rw [hr0, map_sub, map_mul, hl1, mul_zero, sub_zero] at h; exact h.symm
  exact ⟨x, hl1, hl2⟩
private theorem const_eq_zero_of_not_one_mem {F : Type} [Field F] {n : Nat} {I : Ideal (MvPolynomial (Fin n) F)}
    (h1 : (1 : MvPolynomial (Fin n) F) ∉ I) {l : LinForm F n} (hc : l.coeffs = 0) (hm : l.toPoly ∈ I) :
    l.const = 0 := by
  by_contra hnz; apply h1
  rw [show (1 : MvPolynomial (Fin n) F) = C l.const⁻¹ * l.toPoly by
    rw [linForm_toPoly_of_coeffs_zero hc, ← map_mul, inv_mul_cancel₀ hnz, map_one]]
  exact Ideal.mul_mem_left _ _ hm

/-- **Exact Common-Zero Criterion for Two Affine Linear Forms (`[SSS09-E4]`):**
Over **every** `[Field F]`, `1 ∉ Ideal.span {l₁, l₂}` iff `l₁` and `l₂` share a common root. -/
theorem not_one_mem_span_pair_iff_exists_common_zero {F : Type} [Field F] {n : Nat} (l₁ l₂ : LinForm F n) :
    (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({l₁.toPoly, l₂.toPoly} : Set _) ↔
      ∃ x : Fin n → F, eval x l₁.toPoly = 0 ∧ eval x l₂.toPoly = 0 := by
  refine ⟨fun hnot => ?_, fun ⟨x, h1, h2⟩ h1m => by
    have h0 := map_eq_zero_of_mem_pair (eval x) h1 h2 h1m; simp at h0⟩
  have hm1 : l₁.toPoly ∈ Ideal.span ({l₁.toPoly, l₂.toPoly} : Set _) := Ideal.subset_span (Or.inl rfl)
  have hm2 : l₂.toPoly ∈ Ideal.span ({l₁.toPoly, l₂.toPoly} : Set _) := Ideal.subset_span (Or.inr rfl)
  by_cases h1c : l₁.coeffs = 0
  · have h1p : l₁.toPoly = 0 := by
      rw [linForm_toPoly_of_coeffs_zero h1c, const_eq_zero_of_not_one_mem hnot h1c hm1, map_zero]
    by_cases h2c : l₂.coeffs = 0
    · exact ⟨0, by simp [h1p], by simp [linForm_toPoly_of_coeffs_zero h2c, const_eq_zero_of_not_one_mem hnot h2c hm2]⟩
    · rcases linForm_exists_zero_of_coeffs_ne_zero l₂ h2c with ⟨x, hx⟩; exact ⟨x, by simp [h1p], hx⟩
  · rcases exists_ne_zero_of_fun_ne_zero h1c with ⟨j₀, hj₀⟩
    let c : F := l₂.coeffs j₀ * (l₁.coeffs j₀)⁻¹; let r : LinForm F n := lfAdd l₂ (scaleLinForm (-c) l₁)
    have hr_poly : r.toPoly = l₂.toPoly - C c * l₁.toPoly := by rw [lfAdd_toPoly, toPoly_scaleLinForm, map_neg]; ring
    by_cases hrc : r.coeffs = 0
    · have hl2 : l₂.toPoly = C c * l₁.toPoly := sub_eq_zero.mp (hr_poly.symm.trans (by
        rw [linForm_toPoly_of_coeffs_zero hrc, const_eq_zero_of_not_one_mem hnot hrc
          (by rw [hr_poly]; exact Ideal.sub_mem _ hm2 (Ideal.mul_mem_left _ _ hm1)), map_zero]))
      rcases linForm_exists_zero_of_coeffs_ne_zero l₁ h1c with ⟨x, hx⟩
      exact ⟨x, hx, by rw [hl2, map_mul, hx, mul_zero]⟩
    · rcases exists_ne_zero_of_fun_ne_zero hrc with ⟨j₁, hj₁⟩; exact elim_two_indep l₁ l₂ j₀ j₁ hj₀ hj₁

/-- **Proportional-Ideal Reduction (`linForm_const_mod_of_one_mem_span`, `[SSS09-E4]`):**
If `1 ∉ (p)` yet `1 ∈ (p, l)`, then `l` is congruent to a scalar constant `C γ` modulo `(p)`. -/
theorem linForm_const_mod_of_one_mem_span {F : Type} [Field F] {n : Nat} (p l : LinForm F n)
    (hp : (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({p.toPoly} : Set _))
    (h1 : (1 : MvPolynomial (Fin n) F) ∈ Ideal.span ({p.toPoly, l.toPoly} : Set _)) :
    ∃ γ : F, l.toPoly - C γ ∈ Ideal.span ({p.toPoly} : Set _) := by
  by_cases hpc : p.coeffs = 0
  · have hp0 : p.toPoly = 0 := by
      rw [linForm_toPoly_of_coeffs_zero hpc, const_eq_zero_of_not_one_mem hp hpc (Ideal.subset_span rfl), map_zero]
    have hlc : l.coeffs = 0 := by
      by_contra hnz; rcases linForm_exists_zero_of_coeffs_ne_zero l hnz with ⟨x, hx⟩
      exact (not_one_mem_span_pair_iff_exists_common_zero p l).mpr ⟨x, by simp [hp0], hx⟩ h1
    exact ⟨l.const, by rw [linForm_toPoly_of_coeffs_zero hlc, sub_self]; exact Ideal.zero_mem _⟩
  · rcases exists_ne_zero_of_fun_ne_zero hpc with ⟨j₀, hj₀⟩
    let c : F := l.coeffs j₀ * (p.coeffs j₀)⁻¹; let r : LinForm F n := lfAdd l (scaleLinForm (-c) p)
    have hr_poly : r.toPoly = l.toPoly - C c * p.toPoly := by rw [lfAdd_toPoly, toPoly_scaleLinForm, map_neg]; ring
    have hrc : r.coeffs = 0 := by
      by_contra hnz; rcases exists_ne_zero_of_fun_ne_zero hnz with ⟨j₁, hj₁⟩
      exact (not_one_mem_span_pair_iff_exists_common_zero p l).mpr (elim_two_indep p l j₀ j₁ hj₀ hj₁) h1
    refine ⟨r.const, ?_⟩
    rw [show l.toPoly - C r.const = C c * p.toPoly by rw [← linForm_toPoly_of_coeffs_zero hrc, hr_poly]; ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

private theorem evalU2_00 {F : Type} [CommRing F] {n : Nat} (D : Depth2U2Circuit F n) :
    evalU2 D 0 0 = (D.map fun M => M.l1.toPoly).prod := by rw [(u2_evalU2_entries D).1]; rfl
private theorem evalU2_10 {F : Type} [CommRing F] {n : Nat} (D : Depth2U2Circuit F n) :
    evalU2 D 1 0 = 0 := by rw [(u2_evalU2_entries D).1]; rfl
private theorem evalU2_11 {F : Type} [CommRing F] {n : Nat} (D : Depth2U2Circuit F n) :
    evalU2 D 1 1 = (D.map fun M => M.l3.toPoly).prod := by rw [(u2_evalU2_entries D).1]; rfl
private theorem prod_const_linForms {F : Type} [CommRing F] {n : Nat} (ls : List (LinForm F n))
    (hall : ∀ l ∈ ls, l.coeffs = 0) : (ls.map LinForm.toPoly).prod = C (ls.map LinForm.const).prod := by
  induction ls with
  | nil => simp
  | cons l tl ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [linForm_toPoly_of_coeffs_zero (hall l (by simp)), ih (fun l' hl' => hall l' (by simp [hl']))]
private theorem evalU2_00_const {F : Type} [CommRing F] {n : Nat} (pref : Depth2U2Circuit F n)
    (hpref : ∀ N ∈ pref, N.l1.coeffs = 0) : evalU2 pref 0 0 = C (pref.map fun N => N.l1.const).prod := by
  rw [evalU2_00]; simpa [List.map_map, Function.comp_def] using
    prod_const_linForms (pref.map UpperTriangLinearMat2.l1)
      (fun l hl => by rcases List.mem_map.mp hl with ⟨N, hN, rfl⟩; exact hpref N hN)
private theorem not_one_mem_zero_pair {F : Type} [Field F] {n : Nat} :
    (1 : MvPolynomial (Fin n) F) ∉
      Ideal.span ({(constLinForm n (0 : F)).toPoly, (constLinForm n (0 : F)).toPoly} : Set _) :=
  not_one_mem_span_of_eval_zero _ 0 fun g hg => by
    rcases Set.mem_insert_iff.mp hg with rfl | h2; simp; rw [Set.mem_singleton_iff.mp h2]; simp
private theorem prod_const_mod_span {F : Type} [Field F] {n : Nat} (p : LinForm F n)
    (hp : (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({p.toPoly} : Set _)) (ls : List (LinForm F n))
    (hL : ∀ l ∈ ls, (1 : MvPolynomial (Fin n) F) ∈ Ideal.span ({p.toPoly, l.toPoly} : Set _)) :
    ∃ β : F, (ls.map LinForm.toPoly).prod - C β ∈ Ideal.span ({p.toPoly} : Set _) := by
  induction ls with
  | nil => exact ⟨1, by simp⟩
  | cons l tl ih =>
      rcases linForm_const_mod_of_one_mem_span p l hp (hL l (by simp)) with ⟨γ, hγ⟩
      rcases ih (fun l' hl' => hL l' (by simp [hl'])) with ⟨β', hβ'⟩; refine ⟨γ * β', ?_⟩
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [show l.toPoly * (tl.map LinForm.toPoly).prod - C γ * C β' =
          (l.toPoly - C γ) * (tl.map LinForm.toPoly).prod + C γ * ((tl.map LinForm.toPoly).prod - C β') by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hγ) (Ideal.mul_mem_left _ _ hβ')
private theorem prod_linForms_modTwoLinearIsLinear {F : Type} [Field F] {n : Nat}
    (ls : List (LinForm F n)) : ModTwoLinearIsLinear (ls.map LinForm.toPoly).prod := by
  by_cases hall : ∀ l ∈ ls, l.coeffs = 0
  · exact ⟨constLinForm n 0, constLinForm n 0, constLinForm n (ls.map LinForm.const).prod,
      not_one_mem_zero_pair, by simp [prod_const_linForms ls hall]⟩
  · push Not at hall; rcases hall with ⟨l, hl, hne⟩; rcases linForm_exists_zero_of_coeffs_ne_zero l hne with ⟨x, hx⟩
    refine ⟨l, constLinForm n 0, constLinForm n 0, not_one_mem_span_of_eval_zero _ x fun g hg => by
      rcases Set.mem_insert_iff.mp hg with rfl | h2; exact hx; rw [Set.mem_singleton_iff.mp h2]; simp, ?_⟩
    rw [toPoly_constLinForm, map_zero, sub_zero]
    rcases List.dvd_prod (List.mem_map_of_mem (f := LinForm.toPoly) hl) with ⟨q, hq⟩
    rw [hq, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
private theorem evalU2_scalarPrefix_linear_mod_two {F : Type} [Field F] {n : Nat} (p : LinForm F n)
    (hp : (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({p.toPoly} : Set _))
    (pref : Depth2U2Circuit F n) (hpref : ∀ M ∈ pref, M.l1.coeffs = 0) :
    ∀ (mAcc : LinForm F n) (β : F), ∃ q m : LinForm F n,
      (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({p.toPoly, q.toPoly} : Set _) ∧
      mAcc.toPoly + C β * evalU2 pref 0 1 - m.toPoly ∈ Ideal.span ({p.toPoly, q.toPoly} : Set _) := by
  induction pref using List.reverseRecOn with
  | nil =>
      intro mAcc β; refine ⟨constLinForm n 0, mAcc, fun h1 => hp ?_, ?_⟩
      · have heq : Ideal.span ({p.toPoly, (constLinForm n (0 : F)).toPoly} : Set _) =
            Ideal.span ({p.toPoly} : Set _) := by
          rw [toPoly_constLinForm, map_zero]; exact le_antisymm
            (Ideal.span_le.mpr fun g hg => by
              rcases Set.mem_insert_iff.mp hg with rfl | h2
              · exact Ideal.subset_span rfl
              · rw [Set.mem_singleton_iff.mp h2]; exact Ideal.zero_mem _) (span_singleton_le_pair _ _)
        exact heq ▸ h1
      · have h01 : evalU2 ([] : Depth2U2Circuit F n) 0 1 = 0 := by simp [evalU2]
        rw [h01, mul_zero, add_zero, sub_self]; exact Ideal.zero_mem _
  | append_singleton pref M ih =>
      intro mAcc β; have hpref' : ∀ N ∈ pref, N.l1.coeffs = 0 := fun N hN => hpref N (by simp [hN])
      have h00 := evalU2_00_const pref hpref'; set d : F := (pref.map fun N => N.l1.const).prod
      have hstep : evalU2 (pref ++ [M]) 0 1 = C d * M.l2.toPoly + M.l3.toPoly * evalU2 pref 0 1 := by
        rw [evalU2_append, Matrix.mul_apply, Fin.sum_univ_two, h00, show evalU2 [M] = M.toPolyMat by simp [evalU2]]
        simp only [UpperTriangLinearMat2.toPolyMat, mat2_01, mat2_11]; ring
      let mNext : LinForm F n := lfAdd mAcc (scaleLinForm (β * d) M.l2)
      by_cases h1 : (1 : MvPolynomial (Fin n) F) ∈ Ideal.span ({p.toPoly, M.l3.toPoly} : Set _)
      · rcases linForm_const_mod_of_one_mem_span p M.l3 hp h1 with ⟨γ, hγ⟩
        rcases ih hpref' mNext (β * γ) with ⟨q, m, hnot, hmem⟩; refine ⟨q, m, hnot, ?_⟩
        have hdm : (mAcc.toPoly + C β * evalU2 (pref ++ [M]) 0 1 - m.toPoly) -
            (mNext.toPoly + C (β * γ) * evalU2 pref 0 1 - m.toPoly) ∈ Ideal.span ({p.toPoly, q.toPoly} : Set _) := by
          rw [show (mAcc.toPoly + C β * evalU2 (pref ++ [M]) 0 1 - m.toPoly) -
              (mNext.toPoly + C (β * γ) * evalU2 pref 0 1 - m.toPoly) =
              (C β * evalU2 pref 0 1) * (M.l3.toPoly - C γ) by
            rw [hstep]; simp only [mNext, lfAdd_toPoly, toPoly_scaleLinForm, map_mul]; ring]
          exact Ideal.mul_mem_left _ _ (span_singleton_le_pair _ _ hγ)
        simpa only [sub_add_cancel] using Ideal.add_mem _ hdm hmem
      · refine ⟨M.l3, mNext, h1, ?_⟩
        rw [show mAcc.toPoly + C β * evalU2 (pref ++ [M]) 0 1 - mNext.toPoly = (C β * evalU2 pref 0 1) * M.l3.toPoly by
          rw [hstep]; simp only [mNext, lfAdd_toPoly, toPoly_scaleLinForm, map_mul]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
private theorem split_first_nonconst_l1 {F : Type} [CommRing F] {n : Nat} (D : Depth2U2Circuit F n) :
    (∀ M ∈ D, M.l1.coeffs = 0) ∨ ∃ (pref : Depth2U2Circuit F n) (M : UpperTriangLinearMat2 F n)
      (suff : Depth2U2Circuit F n), D = pref ++ [M] ++ suff ∧ (∀ N ∈ pref, N.l1.coeffs = 0) ∧ M.l1.coeffs ≠ 0 := by
  induction D with
  | nil => exact Or.inl (by simp)
  | cons M tl ih =>
      by_cases hM : M.l1.coeffs = 0
      · rcases ih with hall | ⟨pref, M', suff, rfl, hp, hne⟩
        · exact Or.inl fun N hN => by rcases List.mem_cons.mp hN with rfl | htl; exact hM; exact hall N htl
        · exact Or.inr ⟨M :: pref, M', suff, by simp, fun N hN => by
            rcases List.mem_cons.mp hN with rfl | htl; exact hM; exact hp N htl, hne⟩
      · exact Or.inr ⟨[], M, tl, by simp, by simp, hM⟩

/-- **`Theorem 1.8` (`FSTTCS Theorem 7`, Repaired with `[SSS09-E4]` `d_k = 0` & Proportional-Ideal
Guards):** Over **every** `[Field F]`, EVERY entry `(i, j)` of EVERY depth-2 `U_2(F)` circuit `D`
satisfies `ModTwoLinearIsLinear (evalU2 D i j)`. -/
theorem theorem1_8_u2_entries_linear_mod_two {F : Type} [Field F] {n : Nat}
    (D : Depth2U2Circuit F n) (i j : Fin 2) : ModTwoLinearIsLinear (evalU2 D i j) := by
  fin_cases i <;> fin_cases j <;> dsimp only
  · change ModTwoLinearIsLinear (evalU2 D 0 0); rw [evalU2_00]
    simpa [List.map_map, Function.comp_def] using prod_linForms_modTwoLinearIsLinear (D.map UpperTriangLinearMat2.l1)
  · change ModTwoLinearIsLinear (evalU2 D 0 1)
    rcases split_first_nonconst_l1 D with hall | ⟨pref, M, suff, rfl, hpref, hMa⟩
    · have hp0 : (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({(constLinForm n (0 : F)).toPoly} : Set _) :=
        not_one_mem_span_of_eval_zero _ 0 fun g hg => by rw [Set.mem_singleton_iff.mp hg]; simp
      rcases evalU2_scalarPrefix_linear_mod_two (constLinForm n 0) hp0 D hall (constLinForm n 0) 1
        with ⟨q, m, hnot, hmem⟩
      exact ⟨constLinForm n 0, q, m, hnot, by simpa using hmem⟩
    · rcases linForm_exists_zero_of_coeffs_ne_zero M.l1 hMa with ⟨xM, hxM⟩
      have hpM : (1 : MvPolynomial (Fin n) F) ∉ Ideal.span ({M.l1.toPoly} : Set _) :=
        not_one_mem_span_of_eval_zero _ xM fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact hxM
      have h00 := evalU2_00_const pref hpref; set d : F := (pref.map fun N => N.l1.const).prod
      have hdecomp : evalU2 (pref ++ [M] ++ suff) 0 1 =
          C d * M.l1.toPoly * evalU2 suff 0 1 +
            (C d * M.l2.toPoly + M.l3.toPoly * evalU2 pref 0 1) * evalU2 suff 1 1 := by
        rw [evalU2_append, evalU2_append, Matrix.mul_apply, Fin.sum_univ_two]
        have hM : evalU2 [M] = M.toPolyMat := by simp [evalU2]
        have h1 : (evalU2 pref * evalU2 [M]) 0 0 = C d * M.l1.toPoly := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, h00, hM]; simp [UpperTriangLinearMat2.toPolyMat]
        have h2 : (evalU2 pref * evalU2 [M]) 0 1 = C d * M.l2.toPoly + M.l3.toPoly * evalU2 pref 0 1 := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, h00, hM]; simp [UpperTriangLinearMat2.toPolyMat, mul_comm]
        rw [h1, h2]
      by_cases hL : ∀ N ∈ suff, (1 : MvPolynomial (Fin n) F) ∈ Ideal.span ({M.l1.toPoly, N.l3.toPoly} : Set _)
      · have hL_const : ∃ β : F, evalU2 suff 1 1 - C β ∈ Ideal.span ({M.l1.toPoly} : Set _) := by
          rw [evalU2_11]; simpa [List.map_map, Function.comp_def] using
            prod_const_mod_span M.l1 hpM (suff.map UpperTriangLinearMat2.l3)
              (fun l hl => by rcases List.mem_map.mp hl with ⟨N, hN, rfl⟩; exact hL N hN)
        rcases hL_const with ⟨β, hβ⟩; let mNext : LinForm F n := scaleLinForm (β * d) M.l2
        have hrem : evalU2 (pref ++ [M] ++ suff) 0 1 - (mNext.toPoly + C β * M.l3.toPoly * evalU2 pref 0 1) ∈
            Ideal.span ({M.l1.toPoly} : Set _) := by
          rw [show evalU2 (pref ++ [M] ++ suff) 0 1 - (mNext.toPoly + C β * M.l3.toPoly * evalU2 pref 0 1) =
              (C d * evalU2 suff 0 1) * M.l1.toPoly +
              (C d * M.l2.toPoly + M.l3.toPoly * evalU2 pref 0 1) * (evalU2 suff 1 1 - C β) by
            rw [hdecomp]; simp only [mNext, toPoly_scaleLinForm, map_mul]; ring]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) (Ideal.mul_mem_left _ _ hβ)
        by_cases hMd : (1 : MvPolynomial (Fin n) F) ∈ Ideal.span ({M.l1.toPoly, M.l3.toPoly} : Set _)
        · rcases linForm_const_mod_of_one_mem_span M.l1 M.l3 hpM hMd with ⟨γ, hγ⟩
          rcases evalU2_scalarPrefix_linear_mod_two M.l1 hpM pref hpref mNext (β * γ) with ⟨q, m, hnot, hmem⟩
          refine ⟨M.l1, q, m, hnot, ?_⟩
          have hsum := Ideal.add_mem _ (Ideal.add_mem _ (span_singleton_le_pair M.l1.toPoly q.toPoly hrem)
            (Ideal.mul_mem_left _ (C β * evalU2 pref 0 1) (span_singleton_le_pair M.l1.toPoly q.toPoly hγ))) hmem
          have heq : (evalU2 (pref ++ [M] ++ suff) 0 1 - (mNext.toPoly + C β * M.l3.toPoly * evalU2 pref 0 1) +
              C β * evalU2 pref 0 1 * (M.l3.toPoly - C γ)) + (mNext.toPoly + C (β * γ) * evalU2 pref 0 1 - m.toPoly) =
              evalU2 (pref ++ [M] ++ suff) 0 1 - m.toPoly := by rw [map_mul]; ring
          rwa [heq] at hsum
        · refine ⟨M.l1, M.l3, mNext, hMd, ?_⟩
          have hsum := Ideal.add_mem _ (span_singleton_le_pair M.l1.toPoly M.l3.toPoly hrem)
            (Ideal.mul_mem_left _ (C β * evalU2 pref 0 1) (Ideal.subset_span (Or.inr rfl)))
          have heq : evalU2 (pref ++ [M] ++ suff) 0 1 - (mNext.toPoly + C β * M.l3.toPoly * evalU2 pref 0 1) +
              C β * evalU2 pref 0 1 * M.l3.toPoly = evalU2 (pref ++ [M] ++ suff) 0 1 - mNext.toPoly := by ring
          rwa [heq] at hsum
      · push Not at hL; rcases hL with ⟨N, hN, hnot⟩
        refine ⟨M.l1, N.l3, constLinForm n 0, hnot, ?_⟩; rw [toPoly_constLinForm, map_zero, sub_zero, hdecomp]
        have hNdvd : evalU2 suff 1 1 ∈ Ideal.span ({M.l1.toPoly, N.l3.toPoly} : Set _) := by
          rw [evalU2_11]; rcases List.dvd_prod
            (List.mem_map_of_mem (f := fun Q : UpperTriangLinearMat2 F n => Q.l3.toPoly) hN) with ⟨q, hq⟩
          rw [hq, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
        exact Ideal.add_mem _
          (by rw [show C d * M.l1.toPoly * evalU2 suff 0 1 = (C d * evalU2 suff 0 1) * M.l1.toPoly by ring]
              exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
          (Ideal.mul_mem_left _ _ hNdvd)
  · change ModTwoLinearIsLinear (evalU2 D 1 0); rw [evalU2_10]
    exact ⟨constLinForm n 0, constLinForm n 0, constLinForm n 0, not_one_mem_zero_pair, by simp⟩
  · change ModTwoLinearIsLinear (evalU2 D 1 1); rw [evalU2_11]
    simpa [List.map_map, Function.comp_def] using prod_linForms_modTwoLinearIsLinear (D.map UpperTriangLinearMat2.l3)

/-- **`[SSS09-E4]` Explicit `d_k = 0` Witness (`sss09_e4_dk_zero_witness`):**
In `[[0, X₀], [0, X₁]] * [[X₂, X₃], [0, X₄]]`, `d_2 = 0` vanishes yet `(0, 1) = X₀ X₄`. -/
theorem sss09_e4_dk_zero_witness (F : Type) [Field F] :
    let D : Depth2U2Circuit F 5 :=
      [⟨constLinForm 5 0, monoLinForm 0 1, monoLinForm 1 1⟩,
       ⟨monoLinForm 2 1, monoLinForm 3 1, monoLinForm 4 1⟩]
    evalU2 D 0 0 = 0 ∧ evalU2 D 0 1 = X 0 * X 4 ∧ ModTwoLinearIsLinear (evalU2 D 0 1) := by
  intro D; refine ⟨by rw [evalU2_00]; simp [D], ?_, theorem1_8_u2_entries_linear_mod_two D 0 1⟩
  simp [D, evalU2, UpperTriangLinearMat2.toPolyMat, mat2_mul]

/-! ## Section 2: `r`-Robustness, Char-Free Polarization Rank, `Lemma 4.4`, & `Corollary 4.1` -/

/-- Homogeneous linear form `∑_{j : Fin n} h_j X_j` over `F`. -/
abbrev HomogLinPoly (F : Type) (n : Nat) := Fin n → F

/-- Formal degree-`1` homogeneous polynomial `∑_{j : Fin n} C (h j) * X j`. -/
noncomputable def HomogLinPoly.toPoly {F : Type} [CommRing F] {n : Nat} (h : HomogLinPoly F n) :
    MvPolynomial (Fin n) F := ∑ j : Fin n, C (h j) * X j

private theorem homogLinPoly_isHomogeneous {F : Type} [CommRing F] {n : Nat} (h : HomogLinPoly F n) :
    h.toPoly.IsHomogeneous 1 := by
  unfold HomogLinPoly.toPoly; refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (isHomogeneous_C _ (h j)).mul (isHomogeneous_X F j)
private theorem linForm_split_const_homog {F : Type} [CommRing F] {n : Nat} (l : LinForm F n) :
    l.toPoly = HomogLinPoly.toPoly l.coeffs + C l.const := rfl
private theorem lfHomog_toPoly {F : Type} [CommRing F] {n : Nat} (h : HomogLinPoly F n) :
    (lfHomog h).toPoly = h.toPoly := by simp [lfHomog, LinForm.toPoly, HomogLinPoly.toPoly]
private theorem homogLinPoly_toPoly_eq_zero_iff {F : Type} [CommRing F] {n : Nat} (h : HomogLinPoly F n) :
    h.toPoly = 0 ↔ h = 0 := by
  refine ⟨fun h0 => funext fun j => ?_, fun h0 => by simp [HomogLinPoly.toPoly, h0]⟩
  have h1 := LinForm.coeff_single_toPoly (lfHomog h) j
  rw [lfHomog_toPoly, h0, AddMonoidAlgebra.coeff_zero] at h1; exact h1.symm
private theorem homogLinPoly_smul {F : Type} [CommRing F] {n : Nat} (c : F) (a : HomogLinPoly F n) :
    HomogLinPoly.toPoly (c • a) = C c * a.toPoly := by
  unfold HomogLinPoly.toPoly; simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
private theorem mat2_eq_vec {R : Type*} (a b c d : R) : mat2 a b c d = !![a, b; c, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem mat2_map {R S : Type*} (f : R → S) (a b c d : R) :
    (mat2 a b c d).map f = mat2 (f a) (f b) (f c) (f d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem mat2_congr {R : Type*} {a b c d a' b' c' d' : R}
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') : mat2 a b c d = mat2 a' b' c' d' := by
  subst h1 h2 h3 h4; rfl
private theorem toPolyMat_eq_mat2 {F : Type} [CommSemiring F] {n : Nat} (M : LinearMat2 F n) :
    M.toPolyMat = mat2 (M.entry 0 0).toPoly (M.entry 0 1).toPoly (M.entry 1 0).toPoly (M.entry 1 1).toPoly := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **`r`-Robustness (`Definition 4.2` / `FSTTCS Definition 15`):**
A degree-`d` homogeneous polynomial `f` is `r`-robust if `f ≠ 0` and `f` does NOT belong to any
ideal generated by `r` homogeneous linear forms. -/
def IsRobust {F : Type} [CommRing F] {n : Nat} (r d : Nat) (f : MvPolynomial (Fin n) F) : Prop :=
  f.IsHomogeneous d ∧ f ≠ 0 ∧
  ∀ hs : Fin r → HomogLinPoly F n, f ∉ Ideal.span (Set.range fun i : Fin r => (hs i).toPoly)

/-- Monotonicity of `IsRobust` in `r`: `r₂`-robustness implies `r₁`-robustness for `r₁ ≤ r₂`. -/
theorem IsRobust.mono {F : Type} [CommRing F] {n : Nat} {r₁ r₂ d : Nat} {f : MvPolynomial (Fin n) F}
    (h : IsRobust r₂ d f) (hle : r₁ ≤ r₂) : IsRobust r₁ d f := by
  refine ⟨h.1, h.2.1, fun hs hmem => ?_⟩
  let hs' : Fin r₂ → HomogLinPoly F n := fun i => if hi : i.val < r₁ then hs ⟨i.val, hi⟩ else 0
  exact h.2.2 hs' (Ideal.span_mono (s := Set.range fun i : Fin r₁ => (hs i).toPoly) (by
    rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, by simp [hs', i.isLt]⟩) hmem)

/-- **`[SSS09-E5b]` Robustness Drop (`IsRobust.of_sub_lin_mul`):**
Subtracting `h * g` (for homogeneous linear `h` and degree-`(d - 1)` `g`) drops robustness by `≤ 1`. -/
theorem IsRobust.of_sub_lin_mul {F : Type} [CommRing F] {n : Nat} {r d : Nat} (hd : 1 ≤ d)
    {f g : MvPolynomial (Fin n) F} (hf : IsRobust (r + 1) d f) (h : HomogLinPoly F n)
    (hg : g.IsHomogeneous (d - 1)) : IsRobust r d (f - h.toPoly * g) :=
  ⟨hf.1.sub (by rw [show d = 1 + (d - 1) by omega]; exact (homogLinPoly_isHomogeneous h).mul hg),
   fun h0 => hf.2.2 (fun _ => h) (sub_eq_zero.mp h0 ▸ Ideal.mul_mem_right g _ (Ideal.subset_span ⟨0, rfl⟩)),
   fun hs hmem => by
     let hs' : Fin (r + 1) → HomogLinPoly F n := Fin.snoc hs h
     have hsub := Ideal.span_mono (s := Set.range fun i : Fin r => (hs i).toPoly)
       (t := Set.range fun i : Fin (r + 1) => (hs' i).toPoly)
       (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp [hs']⟩) hmem
     have hh : h.toPoly ∈ Ideal.span (Set.range fun i : Fin (r + 1) => (hs' i).toPoly) :=
       Ideal.subset_span ⟨Fin.last r, by simp [hs']⟩
     exact hf.2.2 hs' (by simpa only [sub_add_cancel] using Ideal.add_mem _ hsub (Ideal.mul_mem_right g _ hh))⟩

private theorem homogComponent_homog1_mul {F : Type} [CommRing F] {n : Nat} (k : Nat)
    (h : HomogLinPoly F n) (g : MvPolynomial (Fin n) F) :
    homogeneousComponent (k + 1) (h.toPoly * g) = h.toPoly * homogeneousComponent k g := by
  apply MvPolynomial.ext; intro e; rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  have hdeg_add : ∀ p ∈ Finset.antidiagonal e, e.degree = p.1.degree + p.2.degree := fun p hp => by
    rw [← Finset.mem_antidiagonal.mp hp, Finsupp.degree_eq_weight_one, map_add]
  by_cases he : e.degree = k + 1
  · simp only [he, ↓reduceIte]; refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hhp : h.toPoly.coeff p.1 = 0
    · rw [hhp, zero_mul, zero_mul]
    · have hp1 : p.1.degree = 1 := by rw [Finsupp.degree_eq_weight_one]; exact (homogLinPoly_isHomogeneous h) hhp
      have hp2 : p.2.degree = k := by have := hdeg_add p hp; omega
      rw [coeff_homogeneousComponent]; simp only [hp2, ↓reduceIte]
  · simp only [he, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun p hp => ?_
    rw [coeff_homogeneousComponent]; split_ifs with hp2
    · by_cases hhp : h.toPoly.coeff p.1 = 0; · rw [hhp, zero_mul]
      · exfalso
        have hp1 : p.1.degree = 1 := by rw [Finsupp.degree_eq_weight_one]; exact (homogLinPoly_isHomogeneous h) hhp
        have := hdeg_add p hp; omega
    · rw [mul_zero]

private theorem homogComponent_linForm_mul_succ {F : Type} [CommRing F] {n d : Nat} (l : LinForm F n)
    {g : MvPolynomial (Fin n) F} (hg : g.totalDegree ≤ d) :
    homogeneousComponent (d + 1) (l.toPoly * g) = HomogLinPoly.toPoly l.coeffs * homogeneousComponent d g := by
  rw [linForm_split_const_homog, add_mul, map_add, homogComponent_homog1_mul,
    homogeneousComponent_eq_zero (d + 1) _ ((totalDegree_mul _ _).trans_lt (by simp; omega)), add_zero]
private theorem homogComponent_linForm_mul_same {F : Type} [CommRing F] {n d : Nat} (hd : 1 ≤ d)
    (l : LinForm F n) (g : MvPolynomial (Fin n) F) :
    homogeneousComponent d (l.toPoly * g) =
      HomogLinPoly.toPoly l.coeffs * homogeneousComponent (d - 1) g + C l.const * homogeneousComponent d g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [linForm_split_const_homog, add_mul, map_add, homogComponent_homog1_mul, homogeneousComponent_C_mul]; rfl
private theorem aeval_shift_linForm {F : Type} [CommRing F] {n : Nat} (x₀ : Fin n → F) (l : LinForm F n) :
    aeval (fun v => X v + C (x₀ v)) l.toPoly =
      ({ coeffs := l.coeffs, const := eval x₀ l.toPoly } : LinForm F n).toPoly := by
  unfold LinForm.toPoly
  rw [map_add, map_sum, aeval_C, algebraMap_eq, eval_add, eval_C, map_add, map_sum]
  simp only [map_mul, aeval_C, algebraMap_eq, aeval_X, eval_C, eval_X, mul_add, Finset.sum_add_distrib]
  simp only [← C.map_mul, ← map_sum]; ring
private theorem shift_monomial_top {F : Type} [CommRing F] {n : Nat} (x₀ : Fin n → F) :
    ∀ (k : Nat) (e : Fin n →₀ ℕ), e.degree = k →
      (aeval (fun v => X v + C (x₀ v)) (monomial e (1 : F))).totalDegree ≤ k ∧
      homogeneousComponent k (aeval (fun v => X v + C (x₀ v)) (monomial e (1 : F))) = monomial e 1 := by
  intro k; induction k with
  | zero =>
      intro e he
      have he0 : e = 0 := Finsupp.ext fun v => by_contra fun hv => by
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
        have hle : e v ≤ e.sum fun _ c => c :=
          Finset.single_le_sum (f := fun x => e x) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hv)
        have hdeg : e.degree = e.sum fun _ c => c := by
          rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]; simp [Finsupp.sum]
        omega
      subst he0; simp
  | succ k ih =>
      intro e he; have he_nz : e ≠ 0 := fun h0 => by subst h0; simp at he
      rcases exists_ne_zero_of_fun_ne_zero (f := fun v => e v) (fun h0 => he_nz (Finsupp.ext (congrFun h0)))
        with ⟨v, hv⟩
      let e' : Fin n →₀ ℕ := e - Finsupp.single v 1
      have he_eq : e = Finsupp.single v 1 + e' := Finsupp.ext fun u => by
        simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases huv : v = u
        · subst huv; simp; omega
        · simp [huv]
      have he'_deg : e'.degree = k := by
        have hadd : e.degree = (Finsupp.single v 1).degree + e'.degree := by
          rw [Finsupp.degree_eq_weight_one, he_eq, map_add]
        have hs1 : (Finsupp.single v 1).degree = 1 := by simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
        omega
      rcases ih e' he'_deg with ⟨hdeg', hhom'⟩
      let lv : LinForm F n := { coeffs := fun u => if u = v then 1 else 0, const := x₀ v }
      have hlv : lv.toPoly = X v + C (x₀ v) := by
        unfold lv LinForm.toPoly; simp [apply_ite (C : F →+* MvPolynomial (Fin n) F), ite_mul]
      have hlv_coeffs : HomogLinPoly.toPoly lv.coeffs = X v := by
        unfold lv HomogLinPoly.toPoly; simp [apply_ite (C : F →+* MvPolynomial (Fin n) F), ite_mul]
      rw [show monomial e (1 : F) = X v * monomial e' 1 by rw [he_eq, MvPolynomial.X, monomial_mul_monomial, mul_one],
        map_mul, aeval_X, ← hlv]
      refine ⟨(totalDegree_mul _ _).trans ((add_le_add lv.totalDegree_toPoly_le hdeg').trans (by omega)), ?_⟩
      rw [homogComponent_linForm_mul_succ lv hdeg', hlv_coeffs, hhom']

/-- **Unified `2`-Robustness Obstruction to `ModTwoLinearIsLinear` (`not_modTwoLinearIsLinear_of_isRobust2`):**
Over **every** `[Field F]`, no `2`-robust homogeneous polynomial `f` of degree `d ≥ 2` is linear
modulo any proper ideal `(l₁, l₂)` of two affine linear forms (via origin shift to a common root
`x₀` and extraction of `homogeneousComponent d`). -/
theorem not_modTwoLinearIsLinear_of_isRobust2 {F : Type} [Field F] {n d : Nat} (hd : 2 ≤ d)
    {f : MvPolynomial (Fin n) F} (hrob : IsRobust 2 d f) : ¬ModTwoLinearIsLinear f := by
  rintro ⟨l₁, l₂, lM, hnot1, hmem⟩
  rcases (not_one_mem_span_pair_iff_exists_common_zero l₁ l₂).mp hnot1 with ⟨x₀, hx1, hx2⟩
  let σ := aeval (R := F) (fun v : Fin n => X v + C (x₀ v))
  rcases Ideal.mem_span_pair.mp hmem with ⟨a, b, hab⟩
  have hσ_eq : σ f - σ lM.toPoly =
      σ a * HomogLinPoly.toPoly l₁.coeffs + σ b * HomogLinPoly.toPoly l₂.coeffs := by
    have h := congrArg σ hab; rw [map_add, map_mul, map_mul, map_sub] at h
    have hl1 : σ l₁.toPoly = HomogLinPoly.toPoly l₁.coeffs := by
      rw [show σ l₁.toPoly = _ from aeval_shift_linForm x₀ l₁, hx1]; simp [LinForm.toPoly, HomogLinPoly.toPoly]
    have hl2 : σ l₂.toPoly = HomogLinPoly.toPoly l₂.coeffs := by
      rw [show σ l₂.toPoly = _ from aeval_shift_linForm x₀ l₂, hx2]; simp [LinForm.toPoly, HomogLinPoly.toPoly]
    rw [hl1, hl2] at h; exact h.symm
  have hσf : homogeneousComponent d (σ f) = f := by
    conv_lhs => rw [as_sum f]
    rw [map_sum, map_sum]; conv_rhs => rw [as_sum f]
    refine Finset.sum_congr rfl fun e he => ?_
    have hed : e.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hrob.1 (mem_support_iff.mp he)
    rw [show monomial e (f.coeff e) = C (f.coeff e) * monomial e 1 by rw [C_mul_monomial, mul_one],
      map_mul, aeval_C, algebraMap_eq, homogeneousComponent_C_mul, (shift_monomial_top x₀ d e hed).2]
  have hσlM : homogeneousComponent d (σ lM.toPoly) = 0 := by
    apply homogeneousComponent_eq_zero
    have hdeg := ({ coeffs := lM.coeffs, const := eval x₀ lM.toPoly } : LinForm F n).totalDegree_toPoly_le
    change (aeval (fun v : Fin n => X v + C (x₀ v)) lM.toPoly).totalDegree < d
    rw [aeval_shift_linForm]; omega
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hcomp := congrArg (homogeneousComponent (k + 1)) hσ_eq
  rw [map_sub, hσf, hσlM, sub_zero, map_add, mul_comm (σ a), mul_comm (σ b),
    homogComponent_homog1_mul, homogComponent_homog1_mul] at hcomp
  apply hrob.2.2 ![l₁.coeffs, l₂.coeffs]; rw [hcomp]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩))

/-- **Characteristic-Free Bilinear Restriction Rank Inequality (`bilinear_restrict_finrank_ge`):**
For every `[Field F]`, finite-dimensional `V`, `B : V →ₗ[F] Module.Dual F V`, and `W ≤ V`,
`rank(B) ≤ rank(B|_W) + 2 · (dim V - dim W)`. -/
theorem bilinear_restrict_finrank_ge {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (B : V →ₗ[F] Module.Dual F V) (W : Submodule F V) :
    Module.finrank F (LinearMap.range B) ≤
      Module.finrank F (LinearMap.range ((W.subtype.dualMap.comp B).comp W.subtype)) +
      2 * (Module.finrank F V - Module.finrank F W) := by
  let B₁ := B.comp W.subtype; let π := W.subtype.dualMap; let B₂ := π.comp B₁
  let g : LinearMap.ker B₂ →ₗ[F] Module.Dual F V := B₁.comp (LinearMap.ker B₂).subtype
  have hker1 : Module.finrank F (LinearMap.ker B₁) ≤ Module.finrank F (LinearMap.ker B) :=
    LinearMap.finrank_le_finrank_of_injective (f := ⟨⟨fun x => ⟨(x.1 : V), x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker B → V) h))
  have hrg_fin : Module.finrank F (LinearMap.range g) ≤ Module.finrank F (LinearMap.ker π) :=
    Submodule.finrank_mono fun _ ⟨w, hw⟩ => hw ▸ LinearMap.mem_ker.mpr w.2
  have hker_g : Module.finrank F (LinearMap.ker g) ≤ Module.finrank F (LinearMap.ker B₁) :=
    LinearMap.finrank_le_finrank_of_injective (f := ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker B₁ → W) h))
  have hπ_surj : Function.Surjective π := by
    rcases LinearMap.exists_leftInverse_of_injective W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
      with ⟨p, hp⟩
    intro φ; refine ⟨φ.comp p, ?_⟩; ext w; change φ (p (W.subtype w)) = φ w
    rw [show p (W.subtype w) = w from congrFun (congrArg DFunLike.coe hp) w]
  have hrnB := LinearMap.finrank_range_add_finrank_ker B; have hrnB1 := LinearMap.finrank_range_add_finrank_ker B₁
  have hrnB2 := LinearMap.finrank_range_add_finrank_ker B₂; have hrng := LinearMap.finrank_range_add_finrank_ker g
  have hrnπ := LinearMap.finrank_range_add_finrank_ker π; have hWle := Submodule.finrank_le W
  rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hrnπ
  change Module.finrank F (LinearMap.range B) ≤
    Module.finrank F (LinearMap.range B₂) + 2 * (Module.finrank F V - Module.finrank F W); omega

/-- The `2m`-variable symplectic/hyperbolic quadratic form `Q_{2m} = ∑_{i < m} X_{2i} X_{2i+1}`. -/
noncomputable def q2mPoly (F : Type) [CommSemiring F] (m : Nat) : MvPolynomial (Fin (2 * m)) F :=
  ∑ i : Fin m, X ⟨2 * i.val, by omega⟩ * X ⟨2 * i.val + 1, by omega⟩

private def q2mBilinFun (F : Type) [CommRing F] (m : Nat) (u v : Fin (2 * m) → F) : F :=
  ∑ i : Fin m, (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ +
    u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)

/-- Characteristic-free polarization bilinear map `B_{Q_{2m}}(u, v)`. -/
def q2mBilin (F : Type) [CommRing F] (m : Nat) :
    (Fin (2 * m) → F) →ₗ[F] Module.Dual F (Fin (2 * m) → F) where
  toFun u :=
    { toFun := q2mBilinFun F m u
      map_add' := fun _ _ => by
        simp only [q2mBilinFun, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun _ _ => by
        simp only [q2mBilinFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  map_add' u₁ u₂ := LinearMap.ext fun v => by
    change q2mBilinFun F m (u₁ + u₂) v = q2mBilinFun F m u₁ v + q2mBilinFun F m u₂ v
    simp only [q2mBilinFun, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c u := LinearMap.ext fun v => by
    change q2mBilinFun F m (c • u) v = c * q2mBilinFun F m u v
    simp only [q2mBilinFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem q2mPoly_polarize {F : Type} [CommRing F] (m : Nat) (x₀ u v : Fin (2 * m) → F) :
    eval (x₀ + u + v) (q2mPoly F m) - eval (x₀ + u) (q2mPoly F m) -
      eval (x₀ + v) (q2mPoly F m) + eval x₀ (q2mPoly F m) = q2mBilin F m u v := by
  change _ = q2mBilinFun F m u v; unfold q2mPoly q2mBilinFun
  simp only [map_sum, map_mul, eval_X, Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
private theorem q2mBilin_finrank_range (F : Type) [Field F] (m : Nat) :
    Module.finrank F (LinearMap.range (q2mBilin F m)) = 2 * m := by
  have hker : LinearMap.ker (q2mBilin F m) = ⊥ := by
    rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]; ext k
    let i : Fin m := ⟨k.val / 2, by omega⟩
    let pt : Fin (2 * m) := ⟨if k.val % 2 = 0 then 2 * i.val + 1 else 2 * i.val, by split_ifs <;> omega⟩
    have hv : q2mBilinFun F m u (fun j => if j = pt then 1 else 0) = 0 := by
      change q2mBilin F m u (fun j => if j = pt then 1 else 0) = 0; rw [LinearMap.mem_ker.mp hu]; rfl
    unfold q2mBilinFun at hv
    rw [Finset.sum_eq_single i (fun i' _ hi' => by
      have h1 : (⟨2 * i'.val + 1, by omega⟩ : Fin (2 * m)) ≠ pt := fun h => hi' (by
        ext; have := congrArg Fin.val h; dsimp [pt] at this; split_ifs at this <;> omega)
      have h2 : (⟨2 * i'.val, by omega⟩ : Fin (2 * m)) ≠ pt := fun h => hi' (by
        ext; have := congrArg Fin.val h; dsimp [pt] at this; split_ifs at this <;> omega)
      simp [h1, h2]) (fun h => absurd (Finset.mem_univ i) h)] at hv
    by_cases heven : k.val % 2 = 0
    · have hp1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = pt := by ext; simp [pt, heven]
      have hp0 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ pt := fun h => by
        have := congrArg Fin.val h; simp [pt, heven] at this
      simp only [hp1, hp0, ↓reduceIte, mul_one, mul_zero, add_zero] at hv
      rwa [show (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = k by ext; dsimp [i]; omega] at hv
    · have hp0 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = pt := by ext; simp [pt, heven]
      have hp1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ pt := fun h => by
        have := congrArg Fin.val h; simp [pt, heven] at this
      simp only [hp0, hp1, ↓reduceIte, mul_one, mul_zero, zero_add] at hv
      rwa [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = k by ext; dsimp [i]; omega] at hv
  have hrn := LinearMap.finrank_range_add_finrank_ker (q2mBilin F m)
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn; exact hrn

/-- **`Q_{2m}` is `(m - 1)`-Robust over Every `[Field F]` (`q2mPoly_isRobust`, incl. `Q_6`, `Q_{12}`):**
Derived char-free from `bilinear_restrict_finrank_ge`. -/
theorem q2mPoly_isRobust (F : Type) [Field F] {m : Nat} (hm : 1 ≤ m) : IsRobust (m - 1) 2 (q2mPoly F m) := by
  have hhom : (q2mPoly F m).IsHomogeneous 2 := by
    unfold q2mPoly; exact IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X F _).mul (isHomogeneous_X F _)
  have hnotmem : ∀ hs : Fin (m - 1) → HomogLinPoly F (2 * m),
      q2mPoly F m ∉ Ideal.span (Set.range fun i => (hs i).toPoly) := fun hs hmem => by
    let L : (Fin (2 * m) → F) →ₗ[F] (Fin (m - 1) → F) :=
      { toFun := fun u i => ∑ j : Fin (2 * m), hs i j * u j
        map_add' := fun _ _ => by ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    let W := LinearMap.ker L
    have hcodim : Module.finrank F (Fin (2 * m) → F) - Module.finrank F W ≤ m - 1 := by
      have hrn : Module.finrank F (LinearMap.range L) + Module.finrank F W = Module.finrank F (Fin (2 * m) → F) :=
        LinearMap.finrank_range_add_finrank_ker L
      have hrng : Module.finrank F (LinearMap.range L) ≤ m - 1 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
      omega
    have hvan : ∀ w ∈ W, eval w (q2mPoly F m) = 0 := fun w hw =>
      map_eq_zero_of_mem_span (eval w) (by
        rintro _ ⟨i, rfl⟩; unfold HomogLinPoly.toPoly; simp only [map_sum, map_mul, eval_C, eval_X]
        exact congrFun (LinearMap.mem_ker.mp hw) i) hmem
    have hB0 : ((W.subtype.dualMap.comp (q2mBilin F m)).comp W.subtype) = 0 := by
      ext ⟨u, hu⟩ ⟨v, hv⟩; change q2mBilin F m u v = 0
      rw [← q2mPoly_polarize m 0 u v, zero_add, zero_add,
        hvan (u + v) (W.add_mem hu hv), hvan u hu, hvan v hv, hvan 0 W.zero_mem]; ring
    have hrank := bilinear_restrict_finrank_ge (q2mBilin F m) W
    rw [q2mBilin_finrank_range, hB0, LinearMap.range_zero, finrank_bot, zero_add] at hrank; omega
  exact ⟨hhom, fun h0 => hnotmem (fun _ => 0) (by rw [h0]; exact Ideal.zero_mem _), hnotmem⟩

private theorem mod_add_sub_cancel {n a b : Nat} (ha : a < n) (hb : b < n) : ((a + b) % n + n - a) % n = b := by
  by_cases hlt : a + b < n
  · rw [Nat.mod_eq_of_lt hlt, show a + b + n - a = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have h1 : (a + b) % n = a + b - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + b - n + n - a = b by omega, Nat.mod_eq_of_lt hb]
private theorem mod_sub_add_cancel {n a b : Nat} (ha : a < n) (hb : b < n) : (a + (b + n - a) % n) % n = b := by
  by_cases hle : a ≤ b
  · have h1 : (b + n - a) % n = b - a := by
      rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b + n - a < n), show a + (b + n - a) = b + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- **`Lemma 4.4` (Characteristic-Free Companion-Matrix `(n - 1)`-Robustness of `weightedPermPoly`):**
Over **every** `[Field F]` (including characteristic `2`), `2 ≤ n`, and every non-vanishing weight
`w : Equiv.Perm (Fin n) → F`, `weightedPermPoly n w` is `(n - 1)`-robust. -/
theorem lemma4_4_weightedPermPoly_isRobust {F : Type} [Field F] {n : Nat} (hn : 2 ≤ n)
    (w : Equiv.Perm (Fin n) → F) (hw : ∀ σ, w σ ≠ 0) : IsRobust (n - 1) n (weightedPermPoly n w) := by
  classical
  have hn0 : 0 < n := by omega
  have hhom : (weightedPermPoly n w).IsHomogeneous n := by
    unfold weightedPermPoly; refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have hprod := IsHomogeneous.prod (Finset.univ : Finset (Fin n))
      (fun i : Fin n => (X (flatMatIdx i (σ i)) : MvPolynomial (Fin (n * n)) F))
      (fun _ => 1) fun i _ => isHomogeneous_X F _
    simpa using (isHomogeneous_C _ (w σ)).mul hprod
  have hnotmem : ∀ hs : Fin (n - 1) → HomogLinPoly F (n * n),
      weightedPermPoly n w ∉ Ideal.span (Set.range fun k => (hs k).toPoly) := fun hs hmem => by
    let jOf (i c : Fin n) : Fin n := ⟨(c.val + n - i.val) % n, Nat.mod_lt _ hn0⟩
    let polyOf (coeff : Fin n → Fin n → F) (j : Fin n) : Polynomial F :=
      ∑ p : Fin n, Polynomial.monomial p.val (coeff j p)
    let Mpoly (coeff : Fin n → Fin n → F) (v : Fin (n * n)) : Polynomial F :=
      let i := flatMatRow v; let c := flatMatCol v; let j := jOf i c
      polyOf coeff j * (if i.val + j.val < n then 1 else Polynomial.X)
    have hMpoly_deg : ∀ coeff v, (Mpoly coeff v).natDegree ≤ n := fun coeff v => by
      dsimp only [Mpoly]; refine Polynomial.natDegree_mul_le.trans ?_
      have hd : (polyOf coeff (jOf (flatMatRow v) (flatMatCol v))).natDegree ≤ n - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ => (Polynomial.natDegree_monomial_le _).trans (by omega)
      split_ifs <;> simp [Polynomial.natDegree_X] <;> omega
    let L : (Fin n → Fin n → F) →ₗ[F] (Fin (n - 1) → Fin (n + 1) → F) :=
      { toFun := fun coeff k m => (∑ v : Fin (n * n), Polynomial.C (hs k v) * Mpoly coeff v).coeff m.val
        map_add' := fun c₁ c₂ => by
          ext k m; have hadd : ∀ j, polyOf (c₁ + c₂) j = polyOf c₁ j + polyOf c₂ j := fun j => by
            simp only [polyOf, Pi.add_apply, map_add, Finset.sum_add_distrib]
          simp only [Pi.add_apply, Mpoly, hadd, add_mul, mul_add, Finset.sum_add_distrib, Polynomial.coeff_add]
        map_smul' := fun r c => by
          ext k m; have hsmul : ∀ j, polyOf (r • c) j = Polynomial.C r * polyOf c j := fun j => by
            simp only [polyOf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by rw [Polynomial.C_mul_monomial]
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Mpoly, hsmul]
          rw [show (∑ v : Fin (n * n), Polynomial.C (hs k v) * (Polynomial.C r *
              polyOf c (jOf (flatMatRow v) (flatMatCol v)) *
              if (flatMatRow v).val + (jOf (flatMatRow v) (flatMatCol v)).val < n then 1 else Polynomial.X)) =
              Polynomial.C r * ∑ v : Fin (n * n), Polynomial.C (hs k v) * Mpoly c v by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [Mpoly]; ring,
            Polynomial.coeff_C_mul] }
    have hker_pos : 0 < Module.finrank F (LinearMap.ker L) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hdom : Module.finrank F (Fin n → Fin n → F) = n * n := by rw [Module.finrank_pi_fintype]; simp
      have hrng : Module.finrank F (LinearMap.range L) ≤ (n - 1) * (n + 1) :=
        (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi_fintype]; simp)
      have hlt : (n - 1) * (n + 1) < n * n := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rw [Nat.add_sub_cancel]; nlinarith
      rw [hdom] at hrn; omega
    have : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos hker_pos
    obtain ⟨⟨coeff, hcoeff_ker⟩, hcoeff_nz⟩ := exists_ne (0 : LinearMap.ker L)
    have hcoeff_ne0 : coeff ≠ 0 := fun h0 => hcoeff_nz (Subtype.ext h0)
    have haeval_h : ∀ k : Fin (n - 1), aeval (Mpoly coeff) (hs k).toPoly = 0 := fun k => by
      unfold HomogLinPoly.toPoly; simp only [map_sum, map_mul, aeval_C, Polynomial.algebraMap_eq, aeval_X]; ext m
      by_cases hm : m < n + 1
      · exact congrFun (congrFun (LinearMap.mem_ker.mp hcoeff_ker) k) ⟨m, hm⟩
      · rw [Polynomial.coeff_zero]; apply Polynomial.coeff_eq_zero_of_natDegree_lt
        exact (Polynomial.natDegree_sum_le_of_forall_le _ _ fun v _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (hMpoly_deg coeff v)).trans_lt (by omega)
    have hP0 : aeval (Mpoly coeff) (weightedPermPoly n w) = 0 :=
      map_eq_zero_of_mem_span (aeval (Mpoly coeff)).toRingHom (by rintro _ ⟨k, rfl⟩; exact haeval_h k) hmem
    let S : Finset (Fin n) := Finset.univ.filter fun j => polyOf coeff j ≠ 0
    have hS_ne : S.Nonempty := by
      have hex : ∃ j p, coeff j p ≠ 0 := by
        by_contra h; push Not at h; exact hcoeff_ne0 (funext fun j => funext fun p => h j p)
      rcases hex with ⟨j, p, hjp⟩; refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 => hjp ?_⟩⟩
      have hc := congrArg (fun P : Polynomial F => P.coeff p.val) h0
      simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single p (fun p' _ hp' => by simp [Fin.val_ne_of_ne hp'])
        (fun h => absurd (Finset.mem_univ p) h)] at hc; simpa using hc
    let wt (j : Fin n) : Nat := n * (polyOf coeff j).natDegree + j.val
    obtain ⟨jStar, hjStar_mem, hjStar_max⟩ := S.exists_max_image wt hS_ne
    have hjStar_nz : polyOf coeff jStar ≠ 0 := (Finset.mem_filter.mp hjStar_mem).2
    have hwt_inj : ∀ j₁ j₂ : Fin n, wt j₁ = wt j₂ → j₁ = j₂ := fun j₁ j₂ heq => by
      have hmod := congrArg (· % n) heq; dsimp only [wt] at hmod
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
      exact Fin.ext hmod
    let σStar : Equiv.Perm (Fin n) :=
      { toFun := fun i => ⟨(i.val + jStar.val) % n, Nat.mod_lt _ hn0⟩
        invFun := fun c => ⟨(c.val + n - jStar.val) % n, Nat.mod_lt _ hn0⟩
        left_inv := fun i => Fin.ext (by dsimp; rw [add_comm i.val]; exact mod_add_sub_cancel jStar.isLt i.isLt)
        right_inv := fun c => Fin.ext (by
          dsimp; rw [add_comm _ jStar.val]; exact mod_sub_add_cancel jStar.isLt c.isLt) }
    have hjOf_σStar : ∀ i : Fin n, jOf i (σStar i) = jStar := fun i => Fin.ext (mod_add_sub_cancel i.isLt jStar.isLt)
    have hwrap : ∀ σ : Equiv.Perm (Fin n),
        n * (∑ i : Fin n, if i.val + (jOf i (σ i)).val < n then 0 else 1) = ∑ i : Fin n, (jOf i (σ i)).val :=
      fun σ => by
        have hterm : ∀ i : Fin n, i.val + (jOf i (σ i)).val =
            (σ i).val + n * (if i.val + (jOf i (σ i)).val < n then 0 else 1) := fun i => by
          generalize hj : (jOf i (σ i)).val = jv
          have hjv : jv = if i.val ≤ (σ i).val then (σ i).val - i.val else (σ i).val + n - i.val := by
            rw [← hj]; dsimp only [jOf]; split_ifs with hle
            · rw [show (σ i).val + n - i.val = ((σ i).val - i.val) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            · exact Nat.mod_eq_of_lt (by omega)
          split_ifs at hjv ⊢ <;> omega
        have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ => hterm i
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Equiv.sum_comp σ (fun x : Fin n => x.val)] at hsum; omega
    let T (σ : Equiv.Perm (Fin n)) : Polynomial F :=
      Polynomial.C (w σ) * ∏ i : Fin n, Mpoly coeff (flatMatIdx i (σ i))
    have hT_deg : ∀ σ : Equiv.Perm (Fin n), (∀ i, polyOf coeff (jOf i (σ i)) ≠ 0) →
        T σ ≠ 0 ∧ n * (T σ).natDegree = ∑ i : Fin n, wt (jOf i (σ i)) := fun σ hall => by
      have hfac : ∀ i, Mpoly coeff (flatMatIdx i (σ i)) ≠ 0 ∧ (Mpoly coeff (flatMatIdx i (σ i))).natDegree =
          (polyOf coeff (jOf i (σ i))).natDegree + (if i.val + (jOf i (σ i)).val < n then 0 else 1) := fun i => by
        dsimp only [Mpoly]; rw [flatMatRow_flatMatIdx, flatMatCol_flatMatIdx]; split_ifs
        · exact ⟨by simpa using hall i, by simp⟩
        · exact ⟨mul_ne_zero (hall i) Polynomial.X_ne_zero,
            by rw [Polynomial.natDegree_mul (hall i) Polynomial.X_ne_zero, Polynomial.natDegree_X]⟩
      refine ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr (hw σ)) (Finset.prod_ne_zero_iff.mpr fun i _ => (hfac i).1), ?_⟩
      rw [Polynomial.natDegree_C_mul (hw σ), Polynomial.natDegree_prod _ _ fun i _ => (hfac i).1]
      have hsum : (∑ i : Fin n, (Mpoly coeff (flatMatIdx i (σ i))).natDegree) =
          (∑ i : Fin n, (polyOf coeff (jOf i (σ i))).natDegree) +
            (∑ i : Fin n, if i.val + (jOf i (σ i)).val < n then 0 else 1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hfac i).2
      rw [hsum, mul_add, hwrap σ, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hTstar : T σStar ≠ 0 ∧ (T σStar).natDegree = wt jStar := by
      rcases hT_deg σStar (fun i => by rw [hjOf_σStar i]; exact hjStar_nz) with ⟨hnz, hmuln⟩
      refine ⟨hnz, Nat.eq_of_mul_eq_mul_left hn0 ?_⟩
      simpa [hjOf_σStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hmuln
    have hT_lt : ∀ σ : Equiv.Perm (Fin n), σ ≠ σStar → (T σ).coeff (wt jStar) = 0 := fun σ hne => by
      by_cases hall : ∀ i : Fin n, polyOf coeff (jOf i (σ i)) ≠ 0
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hex_ne : ∃ i₀ : Fin n, jOf i₀ (σ i₀) ≠ jStar := by
          by_contra hallEq; push Not at hallEq; apply hne; ext i
          have h1 : (σ i).val = (i.val + (jOf i (σ i)).val) % n := (mod_sub_add_cancel i.isLt (σ i).isLt).symm
          rw [h1, hallEq i]; rfl
        rcases hex_ne with ⟨i₀, hi₀⟩
        have hle_all : ∀ i ∈ (Finset.univ : Finset (Fin n)), wt (jOf i (σ i)) ≤ wt jStar :=
          fun i _ => hjStar_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i⟩)
        have hsum_lt := Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ i₀,
          lt_of_le_of_ne (hle_all i₀ (Finset.mem_univ i₀)) fun heq => hi₀ (hwt_inj _ _ heq)⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← (hT_deg σ hall).2] at hsum_lt
        exact Nat.lt_of_mul_lt_mul_left hsum_lt
      · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
        rw [show T σ = 0 by
          unfold T; rw [Finset.prod_eq_zero (Finset.mem_univ i₀), mul_zero]
          dsimp only [Mpoly]; rw [flatMatRow_flatMatIdx, flatMatCol_flatMatIdx, hi₀, zero_mul], Polynomial.coeff_zero]
    have hP_coeff : (aeval (Mpoly coeff) (weightedPermPoly n w)).coeff (wt jStar) = (T σStar).coeff (wt jStar) := by
      unfold weightedPermPoly
      simp only [map_sum, map_mul, aeval_C, Polynomial.algebraMap_eq, aeval_X, map_prod, Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_single σStar (fun σ _ hne => hT_lt σ hne) (fun h => absurd (Finset.mem_univ σStar) h)
    have hlc : (T σStar).coeff (wt jStar) ≠ 0 := by rw [← hTstar.2]; exact Polynomial.leadingCoeff_ne_zero.mpr hTstar.1
    rw [hP0, Polynomial.coeff_zero] at hP_coeff; exact hlc hP_coeff.symm
  exact ⟨hhom, fun h0 => hnotmem (fun _ => 0) (by rw [h0]; exact Ideal.zero_mem _), hnotmem⟩

/-- **`Lemma 4.4` Specialization (`detPoly` & `permPoly` are `(n - 1)`-Robust over Every `[Field F]`):**
For every `[Field F]` (including characteristic `2`) and `2 ≤ n`, both `detPoly F n` and
`permPoly F n` are `(n - 1)`-robust. -/
theorem lemma4_4_det_perm_isRobust (F : Type) [Field F] {n : Nat} (hn : 2 ≤ n) :
    IsRobust (n - 1) n (detPoly F n) ∧ IsRobust (n - 1) n (permPoly F n) :=
  ⟨by rw [← weightedPermPoly_sign]; exact lemma4_4_weightedPermPoly_isRobust hn _ fun σ => by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
   by rw [← weightedPermPoly_one]; exact lemma4_4_weightedPermPoly_isRobust hn _ fun _ => one_ne_zero⟩

/-- **`Corollary 4.1` for `Q_{2m}` (`m ≥ 3`, incl. `Q_6 = X₀X₁ + X₂X₃ + X₄X₅`):**
Over **every** `[Field F]` (including characteristic `2`), `Q_{2m}` (`m ≥ 3`) is NOT linear modulo
any proper ideal `(l₁, l₂)` and hence cannot be computed by ANY depth-2 `U_2(F)` circuit. -/
theorem corollary4_1_q2m_u2_impossibility (F : Type) [Field F] {m : Nat} (hm : 3 ≤ m) :
    ¬ModTwoLinearIsLinear (q2mPoly F m) ∧
    ∀ (D : Depth2U2Circuit F (2 * m)) (i j : Fin 2), evalU2 D i j ≠ q2mPoly F m := by
  have hnot := not_modTwoLinearIsLinear_of_isRobust2 (by omega)
    ((q2mPoly_isRobust F (m := m) (by omega)).mono (by omega : 2 ≤ m - 1))
  exact ⟨hnot, fun D i j heq => hnot (heq ▸ theorem1_8_u2_entries_linear_mod_two D i j)⟩

/-- **Unconditional `Corollary 4.1` for Every Non-Vanishing `weightedPermPoly n w` (`n ≥ 3`):**
Over **every** `[Field F]` and `3 ≤ n`, `weightedPermPoly n w` (`∀ σ, w σ ≠ 0`) is NOT linear
modulo any proper ideal `(l₁, l₂)`. -/
theorem corollary4_1_weightedPermPoly_not_modTwoLinearIsLinear {F : Type} [Field F] {n : Nat}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n) → F) (hw : ∀ σ, w σ ≠ 0) :
    ¬ModTwoLinearIsLinear (weightedPermPoly n w) :=
  not_modTwoLinearIsLinear_of_isRobust2 (by omega)
    ((lemma4_4_weightedPermPoly_isRobust (by omega) w hw).mono (by omega : 2 ≤ n - 1))

/-- **`Corollary 4.1` for `detPoly F n` & `permPoly F n` (`3 ≤ n`):**
Over **every** `[Field F]` (including characteristic `2`) and `3 ≤ n`, neither `detPoly F n` nor
`permPoly F n` can be computed by ANY depth-2 `U_2(F)` circuit. -/
theorem corollary4_1_det_perm_u2_impossibility (F : Type) [Field F] {n : Nat} (hn : 3 ≤ n) :
    ¬ModTwoLinearIsLinear (detPoly F n) ∧ ¬ModTwoLinearIsLinear (permPoly F n) ∧
    (∀ (D : Depth2U2Circuit F (n * n)) (i j : Fin 2), evalU2 D i j ≠ detPoly F n) ∧
    (∀ (D : Depth2U2Circuit F (n * n)) (i j : Fin 2), evalU2 D i j ≠ permPoly F n) := by
  have hdet := not_modTwoLinearIsLinear_of_isRobust2 (by omega)
    ((lemma4_4_det_perm_isRobust F (n := n) (by omega)).1.mono (by omega : 2 ≤ n - 1))
  have hperm := not_modTwoLinearIsLinear_of_isRobust2 (by omega)
    ((lemma4_4_det_perm_isRobust F (n := n) (by omega)).2.mono (by omega : 2 ≤ n - 1))
  exact ⟨hdet, hperm, fun D i j heq => hdet (heq ▸ theorem1_8_u2_entries_linear_mod_two D i j),
    fun D i j heq => hperm (heq ▸ theorem1_8_u2_entries_linear_mod_two D i j)⟩

/-! ## Section 3: `FSTTCS Lemma 17` (`[SSS09-E5a]`), `Theorem 4.3` (`[SSS09-E5b]`), & `M_2(F)` Corollaries -/

private theorem linIndep_homog_mul_add_eq_zero_dvd {F : Type} [Field F] {n : Nat}
    (u v : HomogLinPoly F n) (huv : ∀ c : F, u ≠ c • v) (hvu : ∀ c : F, v ≠ c • u)
    {p q : MvPolynomial (Fin n) F} (heq : v.toPoly * p + u.toPoly * q = 0) : u.toPoly ∣ p := by
  have hu_nz : u ≠ 0 := fun h0 => huv 0 (by simp [h0])
  rcases exists_ne_zero_of_fun_ne_zero hu_nz with ⟨i₀, hi₀⟩
  have hu_prime : Prime u.toPoly := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (by simpa [lfHomog_toPoly] using (lfHomog u).irreducible_toPoly i₀ hi₀)
  rcases hu_prime.dvd_or_dvd (⟨-q, by linear_combination heq⟩ : u.toPoly ∣ v.toPoly * p) with ⟨r, hr⟩ | hp
  · exfalso; have hv_nz : v ≠ 0 := fun h0 => hvu 0 (by simp [h0])
    rcases exists_ne_zero_of_fun_ne_zero hv_nz with ⟨i₁, hi₁⟩
    have hv1 : v.toPoly.totalDegree = 1 := by simpa [lfHomog_toPoly] using (lfHomog v).totalDegree_toPoly_eq_one i₁ hi₁
    have hu1 : u.toPoly.totalDegree = 1 := by simpa [lfHomog_toPoly] using (lfHomog u).totalDegree_toPoly_eq_one i₀ hi₀
    have hdeg_eq : v.toPoly.totalDegree = u.toPoly.totalDegree + r.totalDegree := by
      rw [hr, totalDegree_mul_of_isDomain (mt (homogLinPoly_toPoly_eq_zero_iff _).mp hu_nz)
        (fun h0 => (mt (homogLinPoly_toPoly_eq_zero_iff _).mp hv_nz) (by simp [hr, h0]))]
    set c : F := r.coeff 0; have hrC : r = C c := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    exact hvu c (sub_eq_zero.mp ((homogLinPoly_toPoly_eq_zero_iff (v - c • u)).mp (by
      rw [show HomogLinPoly.toPoly (v - c • u) = v.toPoly - (c • u).toPoly by
        unfold HomogLinPoly.toPoly; simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib],
        hr, hrC, mul_comm, homogLinPoly_smul c u, sub_self])))
  · exact hp
private theorem homog_top_lin_comb {F : Type} [CommRing F] {n d : Nat} {f g₁ g₂ : MvPolynomial (Fin n) F}
    {l₁ l₂ : LinForm F n} (hf : f.totalDegree ≤ d) (hg1 : g₁.totalDegree ≤ d) (hg2 : g₂.totalDegree ≤ d)
    (heq : f = l₁.toPoly * g₁ + l₂.toPoly * g₂) :
    HomogLinPoly.toPoly l₁.coeffs * homogeneousComponent d g₁ +
      HomogLinPoly.toPoly l₂.coeffs * homogeneousComponent d g₂ = 0 := by
  have h0 := congrArg (homogeneousComponent (d + 1)) heq
  rw [homogeneousComponent_eq_zero (d + 1) _ (by omega : f.totalDegree < d + 1), map_add,
    homogComponent_linForm_mul_succ _ hg1, homogComponent_linForm_mul_succ _ hg2] at h0; exact h0.symm
private theorem map_C_mul_eq_one {F : Type} [CommRing F] {n : Nat} {A B : Matrix (Fin 2) (Fin 2) F} (hAB : A * B = 1) :
    A.map (C : F →+* MvPolynomial (Fin n) F) * B.map C = 1 := by
  rw [← Matrix.map_mul, hAB, Matrix.map_one C (map_zero C) (map_one C)]
private theorem lin_const_add_homog {F : Type} [CommRing F] {n : Nat} (c : F) (h : HomogLinPoly F n) :
    C c + h.toPoly = (⟨h, c⟩ : LinForm F n).toPoly := by simp [LinForm.toPoly, HomogLinPoly.toPoly, add_comm]
private theorem const_mul_add_lin_top_zero {F : Type} [CommRing F] {n d : Nat} {f g₁ g₂ : MvPolynomial (Fin n) F}
    {c₁ c₂ : F} {h : HomogLinPoly F n} (hf : f.totalDegree ≤ d) (hg1 : g₁.totalDegree ≤ d) (hg2 : g₂.totalDegree ≤ d)
    (heq : f = C c₁ * g₁ + (C c₂ + h.toPoly) * g₂) : h.toPoly * homogeneousComponent d g₂ = 0 := by
  have h0 := homog_top_lin_comb (l₁ := constLinForm n c₁) (l₂ := ⟨h, c₂⟩) hf hg1 hg2 (by
    simpa [toPoly_constLinForm, ← lin_const_add_homog] using heq)
  simpa [constLinForm, HomogLinPoly.toPoly] using h0

/-- **`FSTTCS Lemma 17` (`[SSS09-E5a]` Repaired with Column-Swap Branch):**
If `M` is a `2 × 2` linear matrix with `[f₁, f₂]ᵀ = M · [g₁, g₂]ᵀ`, `deg ≤ d` (`1 ≤ d`), and
`[f₁]_d` is `4`-robust, then there exists invertible `A ∈ GL_2(F)` (`A * B = B * A = 1`) such that
`M * A = [[1, h₂], [c₃, c₄ + h₄]]`. -/
theorem fsttcs_lemma17_normal_form {F : Type} [Field F] {n d : Nat} (hd : 1 ≤ d)
    (M : LinearMat2 F n) (f₁ f₂ g₁ g₂ : MvPolynomial (Fin n) F)
    (hf1_deg : f₁.totalDegree ≤ d) (hf2_deg : f₂.totalDegree ≤ d)
    (hg1_deg : g₁.totalDegree ≤ d) (hg2_deg : g₂.totalDegree ≤ d)
    (heq1 : f₁ = (M.entry 0 0).toPoly * g₁ + (M.entry 0 1).toPoly * g₂)
    (heq2 : f₂ = (M.entry 1 0).toPoly * g₁ + (M.entry 1 1).toPoly * g₂)
    (hrob : IsRobust 4 d (homogeneousComponent d f₁)) :
    ∃ (A B : Matrix (Fin 2) (Fin 2) F) (h₂ h₄ : HomogLinPoly F n) (c₃ c₄ : F),
      A * B = 1 ∧ B * A = 1 ∧ M.toPolyMat * A.map C = !![1, h₂.toPoly; C c₃, C c₄ + h₄.toPoly] := by
  set G₁ := homogeneousComponent d g₁; set G₂ := homogeneousComponent d g₂
  have htop1 : HomogLinPoly.toPoly (M.entry 0 0).coeffs * G₁ + HomogLinPoly.toPoly (M.entry 0 1).coeffs * G₂ = 0 :=
    homog_top_lin_comb hf1_deg hg1_deg hg2_deg heq1
  have htop2 : HomogLinPoly.toPoly (M.entry 1 0).coeffs * G₁ + HomogLinPoly.toPoly (M.entry 1 1).coeffs * G₂ = 0 :=
    homog_top_lin_comb hf2_deg hg1_deg hg2_deg heq2
  have hf1_d : homogeneousComponent d f₁ =
      C (M.entry 0 0).const * G₁ + C (M.entry 0 1).const * G₂ +
        HomogLinPoly.toPoly (M.entry 0 0).coeffs * homogeneousComponent (d - 1) g₁ +
        HomogLinPoly.toPoly (M.entry 0 1).coeffs * homogeneousComponent (d - 1) g₂ := by
    have h := congrArg (homogeneousComponent d) heq1
    rw [map_add, homogComponent_linForm_mul_same hd, homogComponent_linForm_mul_same hd] at h; rw [h]; ring
  have hG_nz : G₁ ≠ 0 ∨ G₂ ≠ 0 := by
    by_contra hboth; push Not at hboth; rcases hboth with ⟨hG1, hG2⟩
    apply hrob.2.2 ![(M.entry 0 0).coeffs, (M.entry 0 1).coeffs, 0, 0]
    rw [hf1_d, hG1, hG2, mul_zero, mul_zero, add_zero, zero_add]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩))
  have hprop : ∀ (u v : HomogLinPoly F n), u.toPoly * G₁ + v.toPoly * G₂ = 0 →
      (∃ c : F, u = c • v) ∨ (∃ c : F, v = c • u) := fun u v huv => by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2⟩
    rcases linIndep_homog_mul_add_eq_zero_dvd v u h2 h1 huv with ⟨q₁, hq₁⟩
    rcases linIndep_homog_mul_add_eq_zero_dvd u v h1 h2 (by rw [add_comm]; exact huv) with ⟨q₂, hq₂⟩
    apply hrob.2.2 ![(M.entry 0 0).coeffs, (M.entry 0 1).coeffs, u, v]; rw [hf1_d, hq₁, hq₂]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))) (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩))
    · rw [show C (M.entry 0 0).const * (v.toPoly * q₁) = (C (M.entry 0 0).const * q₁) * v.toPoly by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨3, rfl⟩)
    · rw [show C (M.entry 0 1).const * (u.toPoly * q₂) = (C (M.entry 0 1).const * q₂) * u.toPoly by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩)
  have hcol0 : ∃ (P Q : Matrix (Fin 2) (Fin 2) F) (c₁ c₂ c₃ c₄ : F) (h₂ h₄ : HomogLinPoly F n),
      P * Q = 1 ∧ Q * P = 1 ∧ M.toPolyMat * P.map C = mat2 (C c₁) (C c₂ + h₂.toPoly) (C c₃) (C c₄ + h₄.toPoly) := by
    by_cases hG1 : G₁ = 0
    · have hG2 : G₂ ≠ 0 := hG_nz.resolve_left (not_not.mpr hG1); rw [hG1, mul_zero, zero_add] at htop1 htop2
      have h01 := (homogLinPoly_toPoly_eq_zero_iff _).mp ((mul_eq_zero.mp htop1).resolve_right hG2)
      have h11 := (homogLinPoly_toPoly_eq_zero_iff _).mp ((mul_eq_zero.mp htop2).resolve_right hG2)
      refine ⟨mat2 0 1 1 0, mat2 0 1 1 0, (M.entry 0 1).const, (M.entry 0 0).const, (M.entry 1 1).const,
        (M.entry 1 0).const, (M.entry 0 0).coeffs, (M.entry 1 0).coeffs,
        by rw [mat2_mul, mat2_one]; simp, by rw [mat2_mul, mat2_one]; simp, ?_⟩
      rw [toPolyMat_eq_mat2, mat2_map, mat2_mul]
      apply mat2_congr <;> simp [linForm_split_const_homog, h01, h11, HomogLinPoly.toPoly, add_comm]
    · have hratio : ∀ (u v : HomogLinPoly F n), u.toPoly * G₁ + v.toPoly * G₂ = 0 → ∃ α : F, u = α • v :=
        fun u v huv => by
          rcases hprop u v huv with ⟨α, hα⟩ | ⟨β, hβ⟩
          · exact ⟨α, hα⟩
          · by_cases hβ0 : β = 0
            · subst hβ0; have hv0 : v = 0 := by simpa using hβ
              have hu0 := (homogLinPoly_toPoly_eq_zero_iff _).mp
                ((mul_eq_zero.mp (by simpa [hv0, HomogLinPoly.toPoly] using huv)).resolve_right hG1)
              exact ⟨0, by simp [hu0, hv0]⟩
            · exact ⟨β⁻¹, by rw [hβ, smul_smul, inv_mul_cancel₀ hβ0, one_smul]⟩
      rcases hratio (M.entry 0 0).coeffs (M.entry 0 1).coeffs htop1 with ⟨α₁, hα₁⟩
      rcases hratio (M.entry 1 0).coeffs (M.entry 1 1).coeffs htop2 with ⟨α₂, hα₂⟩
      have hsame : ∃ α : F, (M.entry 0 0).coeffs = α • (M.entry 0 1).coeffs ∧
          (M.entry 1 0).coeffs = α • (M.entry 1 1).coeffs := by
        by_cases h01 : (M.entry 0 1).coeffs = 0; · exact ⟨α₂, by simp [hα₁, h01], hα₂⟩
        by_cases h11 : (M.entry 1 1).coeffs = 0; · exact ⟨α₁, hα₁, by simp [hα₂, h11]⟩
        have hrel : ∀ {u v : HomogLinPoly F n} {α : F}, u = α • v → v ≠ 0 → u.toPoly * G₁ + v.toPoly * G₂ = 0 →
            C α * G₁ + G₂ = 0 := fun {u v α} huv hv htop => (mul_eq_zero.mp (by
              rw [huv, homogLinPoly_smul] at htop
              calc v.toPoly * (C α * G₁ + G₂) = _ := by ring
                _ = 0 := htop)).resolve_left (mt (homogLinPoly_toPoly_eq_zero_iff _).mp hv)
        have hsub : C (α₁ - α₂) * G₁ = 0 := by
          rw [map_sub, sub_mul]; linear_combination hrel hα₁ h01 htop1 - hrel hα₂ h11 htop2
        have hαeq : α₁ = α₂ := sub_eq_zero.mp
          (C_injective (Fin n) F (((mul_eq_zero.mp hsub).resolve_right hG1).trans (map_zero C).symm))
        exact ⟨α₁, hα₁, hαeq ▸ hα₂⟩
      rcases hsame with ⟨α, hα1, hα2⟩
      refine ⟨mat2 1 0 (-α) 1, mat2 1 0 α 1, (M.entry 0 0).const - α * (M.entry 0 1).const, (M.entry 0 1).const,
        (M.entry 1 0).const - α * (M.entry 1 1).const, (M.entry 1 1).const, (M.entry 0 1).coeffs, (M.entry 1 1).coeffs,
        by rw [mat2_mul, mat2_one]; simp, by rw [mat2_mul, mat2_one]; simp, ?_⟩
      rw [toPolyMat_eq_mat2, mat2_map, mat2_mul]
      simp only [linForm_split_const_homog, hα1, hα2, homogLinPoly_smul, map_one, map_zero, map_neg, map_sub, map_mul]
      apply mat2_congr <;> ring
  rcases hcol0 with ⟨P, Q, c₁, c₂, c₃, c₄, h₂, h₄, hPQ, hQP, hMP⟩
  let g' : Fin 2 → MvPolynomial (Fin n) F := Q.map C *ᵥ ![g₁, g₂]
  have hg'_deg : ∀ i, (g' i).totalDegree ≤ d := fun i => by
    simp only [g', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp [hg1_deg]))
      ((totalDegree_mul _ _).trans (by simp [hg2_deg])))
  have hvec : ![f₁, f₂] = (M.toPolyMat * P.map C) *ᵥ g' := by
    simp only [g', Matrix.mulVec_mulVec, Matrix.mul_assoc, map_C_mul_eq_one hPQ, Matrix.mul_one]
    ext i; fin_cases i <;> simp [heq1, heq2, LinearMat2.toPolyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hMP] at hvec
  have hf1' : f₁ = C c₁ * g' 0 + (C c₂ + h₂.toPoly) * g' 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 0
  have hf2' : f₂ = C c₃ * g' 0 + (C c₄ + h₄.toPoly) * g' 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 1
  by_cases hc₁ : c₁ = 0
  · subst hc₁; have hf1'' : f₁ = (C c₂ + h₂.toPoly) * g' 1 := by simpa using hf1'
    have hG2'_nz : homogeneousComponent d (g' 1) ≠ 0 := fun hG20 => by
      have hf1d := congrArg (homogeneousComponent d) hf1''
      rw [lin_const_add_homog, homogComponent_linForm_mul_same hd, hG20, mul_zero, add_zero] at hf1d
      apply hrob.2.2 ![h₂, 0, 0, 0]; rw [hf1d]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
    have hh2_0 : h₂ = 0 := (homogLinPoly_toPoly_eq_zero_iff _).mp
      ((mul_eq_zero.mp (const_mul_add_lin_top_zero hf1_deg (hg'_deg 0) (hg'_deg 1) hf1')).resolve_right hG2'_nz)
    have hh4_0 : h₄ = 0 := (homogLinPoly_toPoly_eq_zero_iff _).mp
      ((mul_eq_zero.mp (const_mul_add_lin_top_zero hf2_deg (hg'_deg 0) (hg'_deg 1) hf2')).resolve_right hG2'_nz)
    have hc2_nz : c₂ ≠ 0 := fun hc2 => by
      subst hc2; simp only [hh2_0, HomogLinPoly.toPoly, Pi.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_mul] at hf1''; exact hrob.2.1 (by rw [hf1'', map_zero])
    let R := mat2 (0 : F) 1 c₂⁻¹ 0; let Rinv := mat2 (0 : F) c₂ 1 0
    refine ⟨P * R, Rinv * Q, 0, 0, c₄ * c₂⁻¹, c₃,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, show R * Rinv = 1 by rw [mat2_mul, mat2_one]; simp [hc2_nz],
        Matrix.one_mul, hPQ],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul,
        show Rinv * R = 1 by rw [mat2_mul, mat2_one]; simp [hc2_nz]], ?_⟩
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hMP, mat2_map, mat2_mul, ← mat2_eq_vec]
    simp only [hh2_0, hh4_0, HomogLinPoly.toPoly, Pi.zero_apply, map_zero, map_one, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, mul_one, ← C.map_mul, mul_inv_cancel₀ hc2_nz]
  · let R := mat2 c₁⁻¹ (-c₂ * c₁⁻¹) 0 1; let Rinv := mat2 c₁ c₂ 0 1
    refine ⟨P * R, Rinv * Q, h₂, h₄, c₃ * c₁⁻¹, c₄ - c₃ * c₂ * c₁⁻¹,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, show R * Rinv = 1 by
          rw [mat2_mul, mat2_one]; apply mat2_congr <;> (try field_simp [hc₁]) <;> ring, Matrix.one_mul, hPQ],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul, show Rinv * R = 1 by
          rw [mat2_mul, mat2_one]; apply mat2_congr <;> (try field_simp [hc₁]) <;> ring], ?_⟩
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hMP, mat2_map, mat2_mul, ← mat2_eq_vec]; apply mat2_congr
    · simp only [map_zero, mul_zero, add_zero, ← C.map_mul, mul_inv_cancel₀ hc₁, map_one]
    · simp only [map_one, mul_one, map_neg, map_mul]
      rw [show C c₁ * (-C c₂ * C c₁⁻¹) = -C c₂ by
        rw [← mul_assoc, mul_neg, mul_comm (C c₁), neg_mul, mul_assoc, ← C.map_mul,
          mul_inv_cancel₀ hc₁, map_one, mul_one]]; ring
    · simp only [map_zero, mul_zero, add_zero, map_mul]
    · simp only [map_one, mul_one, map_sub, map_neg, map_mul]; ring

/-- **`[SSS09-E5a, E5b]` Falsification Witnesses (`sss09_e5_colswap_and_robdrop_witnesses`):**
(a) At `c₁ = 0` with `M = [[0, 2], [3, 5]]`, column-swap gives `[[1, 0], [5/2, 3]]`;
(b) For `f = X₀² + X₀ X₁`, `[f]_2 ≠ [X₀²]_2`. -/
theorem sss09_e5_colswap_and_robdrop_witnesses :
    ((!![0, 2; 3, 5] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; (2 : ℚ)⁻¹, 0] = !![1, 0; (5 : ℚ) / 2, 3]) ∧
    (homogeneousComponent 2 (X (0 : Fin 2) * X 0 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠
      homogeneousComponent 2 (X (0 : Fin 2) * X 0 : MvPolynomial (Fin 2) ℚ)) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num, fun heq => ?_⟩
  have h1 : (X (0 : Fin 2) * X 0 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 :=
    (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 0)
  rw [homogeneousComponent_eq_self (h1.add ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1))),
    homogeneousComponent_eq_self h1] at heq
  have hv := congrArg (eval (fun _ : Fin 2 => (1 : ℚ))) heq; simp at hv

/-- **Degree-Restricted Depth-2 `M_2(F)` Circuit (`Definition 1.9` / `FSTTCS Definition 8`):**
Every suffix product `M_k ··· M_t` (`k : Nat`) has all entries of total degree `≤ d`. -/
def HasSuffixDegLE {F : Type} [CommRing F] {n : Nat} (d : Nat) (D : Depth2Mat2Circuit F n) : Prop :=
  ∀ (k : Nat) (i j : Fin 2), (evalM2 (D.drop k) i j).totalDegree ≤ d

private structure DegRestrictedRep (F : Type) [CommRing F] (n d : Nat) where
  v : Fin 2 → LinForm F n
  mid : Depth2Mat2Circuit F n
  w : Fin 2 → LinForm F n
  top_deg : (∑ i : Fin 2, (v i).toPoly * (evalM2 mid *ᵥ fun j => (w j).toPoly) i).totalDegree ≤ d
  suff_deg : ∀ (k : Nat) (i : Fin 2), ((evalM2 (mid.drop k) *ᵥ fun j => (w j).toPoly) i).totalDegree ≤ d
private noncomputable def DegRestrictedRep.eval {F : Type} [CommRing F] {n d : Nat}
    (R : DegRestrictedRep F n d) : MvPolynomial (Fin n) F :=
  ∑ i : Fin 2, (R.v i).toPoly * (evalM2 R.mid *ᵥ fun j => (R.w j).toPoly) i
private def scalarMatMulLin {F : Type} [CommRing F] {n : Nat} (B : Matrix (Fin 2) (Fin 2) F)
    (M : LinearMat2 F n) : LinearMat2 F n :=
  ⟨fun i j => lfAdd (scaleLinForm (B i 0) (M.entry 0 j)) (scaleLinForm (B i 1) (M.entry 1 j))⟩
private theorem scalarMatMulLin_toPolyMat {F : Type} [CommRing F] {n : Nat}
    (B : Matrix (Fin 2) (Fin 2) F) (M : LinearMat2 F n) : (scalarMatMulLin B M).toPolyMat = B.map C * M.toPolyMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [scalarMatMulLin, LinearMat2.toPolyMat, lfAdd_toPoly, toPoly_scaleLinForm, Matrix.mul_apply, Fin.sum_univ_two]
private def scalarMatMulVec {F : Type} [CommRing F] {n : Nat} (B : Matrix (Fin 2) (Fin 2) F)
    (w : Fin 2 → LinForm F n) : Fin 2 → LinForm F n :=
  fun i => lfAdd (scaleLinForm (B i 0) (w 0)) (scaleLinForm (B i 1) (w 1))
private theorem scalarMatMulVec_toPoly {F : Type} [CommRing F] {n : Nat}
    (B : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → LinForm F n) :
    (fun i => (scalarMatMulVec B w i).toPoly) = B.map C *ᵥ (fun j => (w j).toPoly) := by
  ext i; fin_cases i <;>
    simp [scalarMatMulVec, lfAdd_toPoly, toPoly_scaleLinForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem deg_mulVec_scalar_le {F : Type} [CommRing F] {n d : Nat}
    (B : Matrix (Fin 2) (Fin 2) F) (u : Fin 2 → MvPolynomial (Fin n) F)
    (hu : ∀ i, (u i).totalDegree ≤ d) (i : Fin 2) : ((B.map C *ᵥ u) i).totalDegree ≤ d := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp [hu 0]))
    ((totalDegree_mul _ _).trans (by simp [hu 1])))
private theorem evalM2_cons_eq {F : Type} [CommRing F] {n : Nat} (M : LinearMat2 F n)
    (tl : Depth2Mat2Circuit F n) : evalM2 (M :: tl) = M.toPolyMat * evalM2 tl := by unfold evalM2; simp
private theorem drop_append_mid_gt {α : Type*} (pre : List α) (x : α) (tl : List α) {k : Nat}
    (hk : ¬ k ≤ pre.length) : ((pre ++ [x]) ++ tl).drop k = tl.drop (k - (pre.length + 1)) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega : (pre ++ [x]).length ≤ k), List.nil_append]; simp
private theorem evalM2_drop_replace_tail {F : Type} [CommRing F] {n : Nat}
    (pre s₁ s₂ : Depth2Mat2Circuit F n) (w₁ w₂ : Fin 2 → LinForm F n)
    (htail : evalM2 s₁ *ᵥ (fun j => (w₁ j).toPoly) = evalM2 s₂ *ᵥ (fun j => (w₂ j).toPoly))
    {k : Nat} (hk : k ≤ pre.length) :
    evalM2 ((pre ++ s₁).drop k) *ᵥ (fun j => (w₁ j).toPoly) =
      evalM2 ((pre ++ s₂).drop k) *ᵥ (fun j => (w₂ j).toPoly) := by
  rw [List.drop_append_of_le_length hk, List.drop_append_of_le_length hk, evalM2_append, evalM2_append,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, htail]
private theorem no_degRestrictedRep_of_robust5 {F : Type} [Field F] {n d : Nat} (hd : 2 ≤ d)
    {f : MvPolynomial (Fin n) F} (hrob5 : IsRobust 5 d (homogeneousComponent d f)) :
    ∀ R : DegRestrictedRep F n d, R.eval ≠ f := by
  have hmain : ∀ L : Nat, ∀ R : DegRestrictedRep F n d, R.mid.length = L → R.eval ≠ f := by
    intro L; refine Nat.strong_induction_on L fun L ih R hL hRf => ?_
    cases hmid : R.mid with
    | nil =>
        have hf_eq : f = (R.v 0).toPoly * (R.w 0).toPoly + (R.v 1).toPoly * (R.w 1).toPoly := by
          rw [← hRf]; unfold DegRestrictedRep.eval; rw [hmid]; simp [evalM2, Fin.sum_univ_two]
        by_cases hd2 : d = 2
        · subst hd2; apply hrob5.2.2 ![(R.v 0).coeffs, (R.v 1).coeffs, 0, 0, 0]
          rw [hf_eq, map_add, homogComponent_linForm_mul_succ _ (R.w 0).totalDegree_toPoly_le,
            homogComponent_linForm_mul_succ _ (R.w 1).totalDegree_toPoly_le]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩))
        · have hfdeg : f.totalDegree ≤ 2 := by
            rw [hf_eq]; exact (totalDegree_add _ _).trans (max_le
              ((totalDegree_mul _ _).trans (add_le_add (R.v 0).totalDegree_toPoly_le (R.w 0).totalDegree_toPoly_le))
              ((totalDegree_mul _ _).trans (add_le_add (R.v 1).totalDegree_toPoly_le (R.w 1).totalDegree_toPoly_le)))
          exact hrob5.2.1 (homogeneousComponent_eq_zero d _ (by omega))
    | cons M₀ rest =>
        let s₀ := evalM2 R.mid *ᵥ fun j => (R.w j).toPoly
        let Mv : LinearMat2 F n := linMat2 (R.v 0) (R.v 1) (constLinForm n 0) (constLinForm n 0)
        have hs₀_deg : ∀ i, (s₀ i).totalDegree ≤ d := fun i => by simpa [s₀] using R.suff_deg 0 i
        have hf_deg : f.totalDegree ≤ d := hRf ▸ R.top_deg
        have heq1 : f = (Mv.entry 0 0).toPoly * s₀ 0 + (Mv.entry 0 1).toPoly * s₀ 1 := by
          rw [← hRf]; unfold DegRestrictedRep.eval; simp [Mv, linMat2, s₀, Fin.sum_univ_two]
        rcases fsttcs_lemma17_normal_form (by omega : 1 ≤ d) Mv f 0 (s₀ 0) (s₀ 1)
          hf_deg (by simp) (hs₀_deg 0) (hs₀_deg 1) heq1 (by simp [Mv, linMat2])
          (hrob5.mono (by omega)) with ⟨A₀, B₀, h₀, _, _, _, hAB₀, _, hMvA⟩
        let M₀' := scalarMatMulLin B₀ M₀; let s₀' := evalM2 (M₀' :: rest) *ᵥ fun j => (R.w j).toPoly
        have hs₀'_eq : s₀' = B₀.map C *ᵥ s₀ := by
          simp only [s₀', M₀', s₀, hmid, evalM2_cons_eq, scalarMatMulLin_toPolyMat, Matrix.mul_assoc,
            Matrix.mulVec_mulVec]
        have hf_split : f = s₀' 0 + h₀.toPoly * s₀' 1 := by
          have h0 : ![f, (0 : MvPolynomial (Fin n) F)] = (Mv.toPolyMat * A₀.map C) *ᵥ s₀' := by
            rw [hs₀'_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, map_C_mul_eq_one hAB₀, Matrix.mul_one]
            ext i; fin_cases i <;> simp [heq1, Mv, linMat2, LinearMat2.toPolyMat, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two]
          rw [hMvA] at h0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 0
        have hs₀'_deg : ∀ i, (s₀' i).totalDegree ≤ d := fun i => hs₀'_eq ▸ deg_mulVec_scalar_le B₀ s₀ hs₀_deg i
        have hh₀_nz : h₀ ≠ 0 := fun hh0 => by
          let vNew : Fin 2 → LinForm F n := ![M₀'.entry 0 0, M₀'.entry 0 1]
          have heval : (∑ i : Fin 2, (vNew i).toPoly * (evalM2 rest *ᵥ fun j => (R.w j).toPoly) i) = f := by
            rw [hf_split, hh0, show HomogLinPoly.toPoly (0 : HomogLinPoly F n) = 0 by simp [HomogLinPoly.toPoly],
              zero_mul, add_zero]
            simp only [s₀', evalM2_cons_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              vNew, LinearMat2.toPolyMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ih rest.length (by rw [← hL, hmid]; simp)
            ⟨vNew, rest, R.w, heval.symm ▸ hf_deg, fun k i => by simpa [hmid] using R.suff_deg (k + 1) i⟩ rfl heval
        have hs01_top : homogeneousComponent d (s₀' 1) = 0 := by
          have hmul_deg : (h₀.toPoly * s₀' 1).totalDegree ≤ d := by
            rw [eq_sub_of_add_eq' hf_split.symm]; exact (totalDegree_sub _ _).trans (max_le hf_deg (hs₀'_deg 0))
          have h0 := homogeneousComponent_eq_zero (d + 1) _ (by omega : (h₀.toPoly * s₀' 1).totalDegree < d + 1)
          rw [homogComponent_homog1_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left (mt (homogLinPoly_toPoly_eq_zero_iff _).mp hh₀_nz)
        have hs00_rob4 : IsRobust 4 d (homogeneousComponent d (s₀' 0)) := by
          have h := congrArg (homogeneousComponent d) hf_split
          rw [map_add, ← lfHomog_toPoly h₀, homogComponent_linForm_mul_same (by omega : 1 ≤ d)] at h
          simp only [lfHomog, map_zero, zero_mul, add_zero] at h
          rw [eq_sub_of_add_eq h.symm]
          exact hrob5.of_sub_lin_mul (by omega : 1 ≤ d) h₀ (homogeneousComponent_isHomogeneous _ _)
        have hprop_loop : ∀ (k : Nat) (suff pref : Depth2Mat2Circuit F n) (wCur : Fin 2 → LinForm F n),
            suff.length = k → pref.length + suff.length = L →
            (∀ k i, ((evalM2 (suff.drop k) *ᵥ fun j => (wCur j).toPoly) i).totalDegree ≤ d) →
            (∀ k i, ((evalM2 ((pref ++ suff).drop k) *ᵥ fun j => (wCur j).toPoly) i).totalDegree ≤ d) →
            (∑ i : Fin 2, ((if i = 0 then constLinForm n 1 else lfHomog h₀) : LinForm F n).toPoly *
              (evalM2 (pref ++ suff) *ᵥ fun j => (wCur j).toPoly) i) = f →
            (pref = [] ∨ ∃ (pre0 : Depth2Mat2Circuit F n) (Mlast : LinearMat2 F n),
              pref = pre0 ++ [Mlast] ∧ (Mlast.entry 0 0).coeffs = 0 ∧ (Mlast.entry 1 0).coeffs = 0) →
            IsRobust 4 d (homogeneousComponent d ((evalM2 suff *ᵥ fun j => (wCur j).toPoly) 0)) →
            homogeneousComponent d ((evalM2 suff *ᵥ fun j => (wCur j).toPoly) 1) = 0 → False := fun k => by
          induction k with
          | zero =>
              intro suff _ wCur hsk _ _ _ _ _ hrobW _
              rcases List.eq_nil_of_length_eq_zero hsk with rfl; have hw0_deg := (wCur 0).totalDegree_toPoly_le
              exact hrobW.2.1 (by
                simp only [evalM2, List.map_nil, List.prod_nil, Matrix.one_mulVec]
                exact homogeneousComponent_eq_zero d _ (by omega))
          | succ k ihS =>
              intro suff pref wCur hsk hlen hsuff_all hps_all heval_f hpref_form hrob_cur htop2_cur
              cases suff with
              | nil => simp at hsk
              | cons M tail =>
              have htail_len : tail.length = k := by simpa using hsk
              let fVec := evalM2 (M :: tail) *ᵥ fun j => (wCur j).toPoly
              let gVec := evalM2 tail *ᵥ fun j => (wCur j).toPoly
              have hf_d : ∀ i, (fVec i).totalDegree ≤ d := fun i => by simpa [fVec] using hsuff_all 0 i
              have hg_deg : ∀ i, (gVec i).totalDegree ≤ d := fun i => by simpa [gVec] using hsuff_all 1 i
              have hfVec_eq : fVec = M.toPolyMat *ᵥ gVec := by
                simp only [fVec, gVec, evalM2_cons_eq, Matrix.mulVec_mulVec]
              rcases fsttcs_lemma17_normal_form (by omega : 1 ≤ d) M (fVec 0) (fVec 1) (gVec 0) (gVec 1)
                (hf_d 0) (hf_d 1) (hg_deg 0) (hg_deg 1)
                (by simp [hfVec_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, LinearMat2.toPolyMat])
                (by simp [hfVec_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, LinearMat2.toPolyMat])
                hrob_cur with ⟨A, B, h₂, h₄, c₃, c₄, hAB, _, hMA⟩
              let Mnorm : LinearMat2 F n := linMat2 (constLinForm n 1) (lfHomog h₂) (constLinForm n c₃) ⟨h₄, c₄⟩
              have hMnorm_mat : Mnorm.toPolyMat = !![1, h₂.toPoly; C c₃, C c₄ + h₄.toPoly] := by
                rw [toPolyMat_eq_mat2, ← mat2_eq_vec]
                refine mat2_congr (by simp [Mnorm, linMat2]) (by simp [Mnorm, linMat2, lfHomog_toPoly])
                  (by simp [Mnorm, linMat2]) (by simp [Mnorm, linMat2, linForm_split_const_homog, add_comm])
              have hpushB : ∃ (tail' : Depth2Mat2Circuit F n) (w' : Fin 2 → LinForm F n),
                  tail'.length = tail.length ∧ (evalM2 tail' *ᵥ fun j => (w' j).toPoly) = B.map C *ᵥ gVec ∧
                  (∀ k i, ((evalM2 (tail'.drop k) *ᵥ fun j => (w' j).toPoly) i).totalDegree ≤ d) := by
                cases htail : tail with
                | nil =>
                    exact ⟨[], scalarMatMulVec B wCur, rfl, by simp [gVec, htail, evalM2, scalarMatMulVec_toPoly],
                      fun _ _ => by simp only [List.drop_nil, evalM2, List.map_nil, List.prod_nil, Matrix.one_mulVec]
                                    exact (LinForm.totalDegree_toPoly_le _).trans (by omega)⟩
                | cons M₁ tl₁ =>
                    have heq' : (evalM2 (scalarMatMulLin B M₁ :: tl₁) *ᵥ fun j => (wCur j).toPoly) =
                        B.map C *ᵥ gVec := by
                      simp [gVec, htail, evalM2_cons_eq, scalarMatMulLin_toPolyMat, Matrix.mul_assoc,
                        Matrix.mulVec_mulVec]
                    refine ⟨scalarMatMulLin B M₁ :: tl₁, wCur, rfl, heq', fun k i => ?_⟩
                    cases k with
                    | zero => rw [List.drop_zero, heq']; exact deg_mulVec_scalar_le B gVec hg_deg i
                    | succ k' => simpa [htail] using hsuff_all (k' + 2) i
              rcases hpushB with ⟨tail', w', htail'_len, hg'_eq, htail'_deg⟩
              let gVec' := evalM2 tail' *ᵥ fun j => (w' j).toPoly
              have hg'_deg : ∀ i, (gVec' i).totalDegree ≤ d := fun i => by simpa [gVec'] using htail'_deg 0 i
              have hfVec_norm : fVec = Mnorm.toPolyMat *ᵥ gVec' := by
                rw [hfVec_eq, hMnorm_mat, ← hMA, show gVec' = B.map C *ᵥ gVec from hg'_eq]
                symm; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, map_C_mul_eq_one hAB, Matrix.mul_one]
              have hf0_eq : fVec 0 = gVec' 0 + h₂.toPoly * gVec' 1 := by
                simpa [hMnorm_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfVec_norm 0
              have hf1_eq : fVec 1 = C c₃ * gVec' 0 + (C c₄ + h₄.toPoly) * gVec' 1 := by
                simpa [hMnorm_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfVec_norm 1
              have hh₄_nz : h₄ ≠ 0 := fun hh4 => by
                have hMnorm_c : Mnorm.toPolyMat = mat2 1 h₂.toPoly (C c₃) (C c₄) := by
                  rw [hMnorm_mat, hh4, ← mat2_eq_vec]; simp [HomogLinPoly.toPoly]
                rcases hpref_form with rfl | ⟨pre0, Mlast, rfl, hMla0, hMla1⟩
                · let vNew : Fin 2 → LinForm F n :=
                    ![lfAdd (constLinForm n 1) (scaleLinForm c₃ (lfHomog h₀)),
                      lfAdd (lfHomog h₂) (scaleLinForm c₄ (lfHomog h₀))]
                  have hev : (∑ i : Fin 2, (vNew i).toPoly * gVec' i) = f := by
                    rw [← heval_f]; simp only [List.nil_append, Fin.sum_univ_two, ↓reduceIte,
                      show (1 : Fin 2) ≠ 0 by decide, toPoly_constLinForm, lfHomog_toPoly, lfAdd_toPoly,
                      toPoly_scaleLinForm, map_one, one_mul, vNew, Matrix.cons_val_zero, Matrix.cons_val_one]
                    change (1 + C c₃ * h₀.toPoly) * gVec' 0 + (h₂.toPoly + C c₄ * h₀.toPoly) * gVec' 1 =
                      fVec 0 + h₀.toPoly * fVec 1
                    rw [hf0_eq, hf1_eq, hh4]; simp [HomogLinPoly.toPoly]; ring
                  exact ih tail'.length (by simp [htail'_len] at hlen ⊢; omega)
                    ⟨vNew, tail', w',
                      by change (∑ i : Fin 2, (vNew i).toPoly * gVec' i).totalDegree ≤ d; rw [hev]; exact hf_deg,
                      htail'_deg⟩ rfl hev
                · let Mmerge : LinearMat2 F n := linMat2
                    (lfAdd (constLinForm n (Mlast.entry 0 0).const) (scaleLinForm c₃ (Mlast.entry 0 1)))
                    (lfAdd (scaleLinForm (Mlast.entry 0 0).const (lfHomog h₂)) (scaleLinForm c₄ (Mlast.entry 0 1)))
                    (lfAdd (constLinForm n (Mlast.entry 1 0).const) (scaleLinForm c₃ (Mlast.entry 1 1)))
                    (lfAdd (scaleLinForm (Mlast.entry 1 0).const (lfHomog h₂)) (scaleLinForm c₄ (Mlast.entry 1 1)))
                  have hMmerge_mat : Mmerge.toPolyMat = Mlast.toPolyMat * Mnorm.toPolyMat := by
                    rw [toPolyMat_eq_mat2 Mmerge, toPolyMat_eq_mat2 Mlast, hMnorm_c, mat2_mul]
                    simp only [Mmerge, linMat2, lfAdd_toPoly, toPoly_constLinForm, toPoly_scaleLinForm, lfHomog_toPoly,
                      linForm_toPoly_of_coeffs_zero hMla0, linForm_toPoly_of_coeffs_zero hMla1, ↓reduceIte,
                      show (1 : Fin 2) ≠ 0 by decide]
                    apply mat2_congr <;> ring
                  have hms_vec : ∀ k ≤ pre0.length,
                      (evalM2 (((pre0 ++ [Mmerge]) ++ tail').drop k) *ᵥ fun j => (w' j).toPoly) =
                        evalM2 (((pre0 ++ [Mlast]) ++ (M :: tail)).drop k) *ᵥ fun j => (wCur j).toPoly := fun k hk => by
                    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                      evalM2_drop_replace_tail pre0 (Mmerge :: tail') (Mlast :: M :: tail) w' wCur (by
                        rw [evalM2_cons_eq, evalM2_cons_eq, hMmerge_mat, Matrix.mul_assoc,
                          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                        exact congrArg (Mlast.toPolyMat *ᵥ ·) hfVec_norm.symm) hk
                  have h0 := hms_vec 0 (Nat.zero_le _); simp only [List.drop_zero] at h0
                  exact ih (pre0 ++ [Mmerge] ++ tail').length
                    (by simp only [List.length_append, List.length_cons, htail'_len] at hlen ⊢; omega)
                    ⟨fun i => if i = 0 then constLinForm n 1 else lfHomog h₀, pre0 ++ [Mmerge] ++ tail', w',
                      by rw [h0, heval_f]; exact hf_deg, fun k i => by
                        by_cases hk : k ≤ pre0.length
                        · rw [hms_vec k hk]; exact hps_all k i
                        · rw [drop_append_mid_gt pre0 Mmerge tail' hk]; exact htail'_deg _ i⟩
                    rfl (by unfold DegRestrictedRep.eval; dsimp only; rw [h0, heval_f])
              have hg2'_top : homogeneousComponent d (gVec' 1) = 0 :=
                (mul_eq_zero.mp (const_mul_add_lin_top_zero (hf_d 1) (hg'_deg 0) (hg'_deg 1) hf1_eq)).resolve_left
                  (mt (homogLinPoly_toPoly_eq_zero_iff _).mp hh₄_nz)
              have hrel_d : C c₃ * homogeneousComponent d (gVec' 0) +
                  h₄.toPoly * homogeneousComponent (d - 1) (gVec' 1) = 0 := by
                have h0 := congrArg (homogeneousComponent d) hf1_eq
                rw [htop2_cur, map_add, show C c₃ * gVec' 0 = (constLinForm n c₃).toPoly * gVec' 0 by simp,
                  homogComponent_linForm_mul_same (by omega : 1 ≤ d), lin_const_add_homog,
                  homogComponent_linForm_mul_same (by omega : 1 ≤ d), hg2'_top, mul_zero, add_zero] at h0
                simpa [constLinForm, HomogLinPoly.toPoly] using h0.symm
              have hf0d : homogeneousComponent d (fVec 0) =
                  homogeneousComponent d (gVec' 0) + h₂.toPoly * homogeneousComponent (d - 1) (gVec' 1) := by
                have h := congrArg (homogeneousComponent d) hf0_eq
                rw [map_add, ← lfHomog_toPoly h₂, homogComponent_linForm_mul_same (by omega : 1 ≤ d)] at h
                simpa [lfHomog] using h
              have hc₃_zero : c₃ = 0 := by
                by_contra hnz
                have hg1d : homogeneousComponent d (gVec' 0) =
                    (-(C c₃⁻¹ * homogeneousComponent (d - 1) (gVec' 1))) * h₄.toPoly := by
                  have h1 : C c₃⁻¹ * (C c₃ * homogeneousComponent d (gVec' 0)) =
                      C c₃⁻¹ * -(h₄.toPoly * homogeneousComponent (d - 1) (gVec' 1)) :=
                    congrArg (C c₃⁻¹ * ·) (eq_neg_of_add_eq_zero_left hrel_d)
                  rw [← mul_assoc, ← C.map_mul, inv_mul_cancel₀ hnz, map_one, one_mul] at h1; rw [h1]; ring
                apply hrob_cur.2.2 ![h₂, h₄, 0, 0]; rw [hf0d, hg1d]
                exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
                  (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
              have hg2'_d1 : homogeneousComponent (d - 1) (gVec' 1) = 0 := by
                rw [hc₃_zero, map_zero, zero_mul, zero_add] at hrel_d
                exact (mul_eq_zero.mp hrel_d).resolve_left (mt (homogLinPoly_toPoly_eq_zero_iff _).mp hh₄_nz)
              have hpref_shift : ∀ k ≤ pref.length,
                  (evalM2 (((pref ++ [Mnorm]) ++ tail').drop k) *ᵥ fun j => (w' j).toPoly) =
                    evalM2 ((pref ++ (M :: tail)).drop k) *ᵥ fun j => (wCur j).toPoly := fun k hk => by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                  evalM2_drop_replace_tail pref (Mnorm :: tail') (M :: tail) w' wCur
                    (by rw [evalM2_cons_eq, ← Matrix.mulVec_mulVec]; exact hfVec_norm.symm) hk
              refine ihS tail' (pref ++ [Mnorm]) w' (htail'_len.trans htail_len)
                (by simp [htail'_len] at hlen ⊢; omega) htail'_deg
                (fun k i => by
                  by_cases hk : k ≤ pref.length
                  · rw [hpref_shift k hk]; exact hps_all k i
                  · rw [drop_append_mid_gt pref Mnorm tail' hk]; exact htail'_deg _ i)
                (by have h0 := hpref_shift 0 (Nat.zero_le _); simp only [List.drop_zero] at h0; rw [h0, heval_f])
                (Or.inr ⟨pref, Mnorm, rfl, by simp [Mnorm, linMat2, constLinForm]; rfl,
                  by simp [Mnorm, linMat2, constLinForm]; rfl⟩)
                ((by rw [hf0d, hg2'_d1, mul_zero, add_zero] :
                    homogeneousComponent d (fVec 0) = homogeneousComponent d (gVec' 0)) ▸ hrob_cur)
                hg2'_top
        have hsd : ∀ k i, ((evalM2 ((M₀' :: rest).drop k) *ᵥ fun j => (R.w j).toPoly) i).totalDegree ≤ d :=
          fun k i => by
            cases k with | zero => simpa using hs₀'_deg i | succ k' => simpa [hmid] using R.suff_deg (k' + 1) i
        exact hprop_loop (M₀' :: rest).length (M₀' :: rest) [] R.w rfl (by simp [← hL, hmid]) hsd hsd
          (by simp only [List.nil_append, Fin.sum_univ_two, ↓reduceIte,
                show (1 : Fin 2) ≠ 0 by decide, toPoly_constLinForm, lfHomog_toPoly, map_one, one_mul]
              exact hf_split.symm) (Or.inl rfl) hs00_rob4 hs01_top
  exact fun R => hmain R.mid.length R rfl

/-- **`Theorem 4.3` (`FSTTCS Theorem 16`, Unconditional Degree-Restricted `M_2(F)` Impossibility):**
Over **every** `[Field F]` and `2 ≤ d`, NO degree-restricted depth-2 `M_2(F)` circuit `D`
(`HasSuffixDegLE d D`) of ANY length can compute a polynomial `f` whose degree-`d` homogeneous part
`[f]_d` is `5`-robust. -/
theorem theorem4_3_robust5_impossibility {F : Type} [Field F] {n d : Nat} (hd : 2 ≤ d)
    {f : MvPolynomial (Fin n) F} (hrob5 : IsRobust 5 d (homogeneousComponent d f))
    (D : Depth2Mat2Circuit F n) (hdeg : HasSuffixDegLE d D) (i j : Fin 2) : evalM2 D i j ≠ f := by
  intro hDf; cases D with
  | nil =>
      have hfdeg : f.totalDegree = 0 := by
        rw [← hDf]; simp only [evalM2, List.map_nil, List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
      exact hrob5.2.1 (homogeneousComponent_eq_zero d _ (by omega))
  | cons M₀ tl =>
      cases htl : tl using List.reverseRecOn with
      | nil =>
          have hfdeg : f.totalDegree ≤ 1 := by
            rw [← hDf, htl, show evalM2 [M₀] i j = (M₀.entry i j).toPoly by simp [evalM2, LinearMat2.toPolyMat]]
            exact LinForm.totalDegree_toPoly_le _
          exact hrob5.2.1 (homogeneousComponent_eq_zero d _ (by omega))
      | append_singleton mid Mlast =>
          let v : Fin 2 → LinForm F n := fun t => M₀.entry i t
          let w : Fin 2 → LinForm F n := fun t => Mlast.entry t j
          have hsuff : ∀ (k : Nat) (hk : k ≤ mid.length) (r : Fin 2),
              (evalM2 (mid.drop k) *ᵥ fun t => (w t).toPoly) r =
                evalM2 ((M₀ :: (mid ++ [Mlast])).drop (k + 1)) r j := fun k hk r => by
            simp only [List.drop_succ_cons]
            rw [List.drop_append_of_le_length hk, evalM2_append, show evalM2 [Mlast] = Mlast.toPolyMat by simp [evalM2]]
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, w, LinearMat2.toPolyMat, Matrix.of_apply]
          have hev : (∑ t : Fin 2, (v t).toPoly * (evalM2 mid *ᵥ fun s => (w s).toPoly) t) =
              evalM2 (M₀ :: (mid ++ [Mlast])) i j := by
            have h0 : ∀ r, (evalM2 mid *ᵥ fun s => (w s).toPoly) r = evalM2 (mid ++ [Mlast]) r j := fun r => by
              simpa only [List.drop_zero, List.drop_succ_cons] using hsuff 0 (Nat.zero_le _) r
            simp only [h0, evalM2_cons_eq, Matrix.mul_apply, v, LinearMat2.toPolyMat, Matrix.of_apply]
          exact no_degRestrictedRep_of_robust5 hd hrob5 ⟨v, mid, w, by rw [hev, ← htl]; exact hdeg 0 i j, fun k r => by
            by_cases hk : k ≤ mid.length
            · rw [hsuff k hk r, ← htl]; exact hdeg (k + 1) r j
            · rw [List.drop_eq_nil_of_le (by omega : mid.length ≤ k)]
              simp only [evalM2, List.map_nil, List.prod_nil, Matrix.one_mulVec]
              exact (LinForm.totalDegree_toPoly_le _).trans (by omega)⟩
            (by unfold DegRestrictedRep.eval; dsimp only; rw [hev, ← htl, hDf])

/-- **Unconditional `Theorem 4.3` Corollaries (`Q_{12}`, `detPoly F n`, `permPoly F n`, `n ≥ 6`):**
Over **every** `[Field F]` (including characteristic `2`), NO degree-restricted depth-2 `M_2(F)`
circuit of ANY length can compute `Q_{12}`, `detPoly F n`, or `permPoly F n` (`6 ≤ n`). -/
theorem theorem4_3_q12_det_perm_m2_impossibility (F : Type) [Field F] {n : Nat} (hn : 6 ≤ n) :
    (∀ (D : Depth2Mat2Circuit F 12), HasSuffixDegLE 2 D → ∀ i j : Fin 2, evalM2 D i j ≠ q2mPoly F 6) ∧
    (∀ (D : Depth2Mat2Circuit F (n * n)), HasSuffixDegLE n D → ∀ i j : Fin 2, evalM2 D i j ≠ detPoly F n) ∧
    (∀ (D : Depth2Mat2Circuit F (n * n)), HasSuffixDegLE n D → ∀ i j : Fin 2, evalM2 D i j ≠ permPoly F n) := by
  have mk : ∀ {m d} {f : MvPolynomial (Fin m) F}, 2 ≤ d → IsRobust 5 d f →
      ∀ (D : Depth2Mat2Circuit F m), HasSuffixDegLE d D → ∀ i j : Fin 2, evalM2 D i j ≠ f :=
    fun hd hr => theorem4_3_robust5_impossibility hd (by rwa [homogeneousComponent_eq_self hr.1])
  exact ⟨mk (by omega) (q2mPoly_isRobust F (m := 6) (by omega)),
    mk (by omega) ((lemma4_4_det_perm_isRobust F (n := n) (by omega)).1.mono (by omega)),
    mk (by omega) ((lemma4_4_det_perm_isRobust F (n := n) (by omega)).2.mono (by omega))⟩

end PNP.SSS09Depth2MatrixImpossibilityTheorem
