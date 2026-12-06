/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGM23HigherOrderMDSSingletonCore
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear-Field Plain Reed–Solomon List-Decoding Capacity (`GZ23` & `AGL24`)

This module formalizes the polynomial-field and linear-field list-decoding capacity theorems for
randomly punctured plain Reed–Solomon codes:
- Guo–Zhang (*FOCS '23*, `doi:10.1109/focs57990.2023.00019`): quadratic field size
  `q = O_{L, ε}(n^2)` via reduced intersection matrices (`RIM`).
- Alrabiah–Guruswami–Li (*STOC '24*, `doi:10.1145/3618260.3649634`): linear field size
  `q ≥ n + k · 2^{10 L / ε}` via online matrix sequences (`GetMatrixSequence`), type banks, and
  certificate union bounds (`GetCertificate`).

## Attribution & Mandatory Guardrails

- Credits `https://github.com/google-deepmind/formal-papers` (`ListDecodingCapacity.lean`) and
  Chen–Zhang (*STOC '25*, `doi:10.1145/3717823.3718114`).
- Explicitly enforces randomized puncturing: existential good puncturings `α : Fin n ↪ F` exist
  with positive probability, while explicit deterministic `q = poly(n)` Reed–Solomon capacity
  remains strictly open and is separated from the proved randomized bounds via a concrete
  `𝔽₁₃` `[0..5]` failure witness (`L ≥ 4` at radius `3`) vs. `𝔽₂₉` `[1, 2, 4, 10, 12, 20]` (`L ≤ 3`).
-/

set_option autoImplicit false

namespace PNP.AGL24LinearFieldRSListDecodingTheorem

open PNP.Lovett18GMMDS PNP.BGM23HigherOrderMDSSingletonCore PNP.STV01ReedSolomonListDecodingCore
open scoped Matrix Polynomial

/-! ## Section 1: Plain Reed–Solomon Codes, Scaled Vandermonde Duality, & Agreement Hypergraphs -/

section PlainRSDuality

variable {F : Type*} [Field F]

/-- Plain `[n, k']` Reed–Solomon evaluation code at points `α : Fin n → F`, defined as the column
space of `(vandermondeRect k' α)ᵀ` (evaluations of polynomials of degree `< k'`). -/
def rsEvalCode (k' : ℕ) {n : ℕ} (α : Fin n → F) : Submodule F (Fin n → F) :=
  LinearMap.range (vandermondeRect k' α)ᵀ.mulVecLin

/-- Polynomial degree bound `deg p < k'` (or `p = 0` when `k' = 0`). -/
def PolyLt (k' : ℕ) (p : F[X]) : Prop := (k' = 0 ∧ p = 0) ∨ (0 < k' ∧ p.natDegree < k')

private theorem poly_eq_sum_lt {k' : ℕ} {p : F[X]} (hp : PolyLt k' p) :
    p = ∑ i : Fin k', Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1 := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨_, hdeg⟩
  · simp
  · ext d
    rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hd : d < k'
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro i _ hne
        simp [show d ≠ i.1 from fun h => hne (Fin.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ (⟨d, hd⟩ : Fin k')) hnot
    · have h0 : p.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]; symm
      exact Finset.sum_eq_zero fun i _ => by simp [show d ≠ i.1 from fun h => hd (h ▸ i.isLt)]

/-- Entrywise formula for `(vandermondeRect k' α)ᵀ *ᵥ u` as a degree-`< k'` polynomial evaluation. -/
theorem vandermondeTranspose_mulVec_apply {k' n : ℕ} (α : Fin n → F) (u : Fin k' → F) (j : Fin n) :
    ((vandermondeRect k' α)ᵀ *ᵥ u) j = (∑ i : Fin k', Polynomial.C (u i) * Polynomial.X ^ i.1).eval (α j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vandermondeRect_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem natDegree_finset_sum_lt_of_lt {ι : Type*} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hk : 0 < k) (hf : ∀ i ∈ s, (f i).natDegree < k) :
    (∑ i ∈ s, f i).natDegree < k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hk
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Characterization of `rsEvalCode k' α` codewords as evaluations of polynomials with `PolyLt k'`. -/
theorem mem_rsEvalCode_iff {k' n : ℕ} (α : Fin n → F) (w : Fin n → F) :
    w ∈ rsEvalCode k' α ↔ ∃ p : F[X], PolyLt k' p ∧ ∀ j : Fin n, w j = p.eval (α j) := by
  constructor
  · rintro ⟨u, rfl⟩
    let p : F[X] := ∑ i : Fin k', Polynomial.C (u i) * Polynomial.X ^ i.1
    refine ⟨p, ?_, fun j => ?_⟩
    · by_cases hk0 : k' = 0
      · subst hk0; exact Or.inl ⟨rfl, by simp [p]⟩
      · refine Or.inr ⟨Nat.pos_of_ne_zero hk0, ?_⟩
        exact natDegree_finset_sum_lt_of_lt Finset.univ _ (Nat.pos_of_ne_zero hk0) fun i _ =>
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (u i) i.1) i.isLt
    · rw [Matrix.mulVecLin_apply, vandermondeTranspose_mulVec_apply]
  · rintro ⟨p, hp, hweq⟩
    refine ⟨fun i : Fin k' => p.coeff i.1, funext fun j => ?_⟩
    rw [Matrix.mulVecLin_apply, vandermondeTranspose_mulVec_apply, ← poly_eq_sum_lt hp, hweq j]

/-- Full column rank of the transposed `k' × n` Vandermonde matrix when `k' ≤ n` and `α` is injective. -/
theorem vandermondeTranspose_ker_eq_bot {k' n : ℕ} (hk' : k' ≤ n) {α : Fin n → F} (hα : Function.Injective α) :
    LinearMap.ker (vandermondeRect k' α)ᵀ.mulVecLin = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]; intro u hu
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
  let p : F[X] := ∑ i : Fin k', Polynomial.C (u i) * Polynomial.X ^ i.1
  by_cases hk0 : k' = 0
  · subst hk0; ext i; exact Fin.elim0 i
  · have hp_deg : p.natDegree < k' := natDegree_finset_sum_lt_of_lt Finset.univ _ (Nat.pos_of_ne_zero hk0) fun i _ =>
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (u i) i.1) i.isLt
    have hp_zero : p = 0 := by
      by_contra hne
      have hroots : (Finset.univ : Finset (Fin n)).image α ⊆ p.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        have h0 := congrFun hu j
        rw [vandermondeTranspose_mulVec_apply] at h0; exact h0
      have hcard := calc n
          = (Finset.univ : Finset (Fin n)).card := by simp
        _ = ((Finset.univ : Finset (Fin n)).image α).card := (Finset.card_image_of_injective _ hα).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
        _ ≤ p.natDegree := Polynomial.card_roots' p
      omega
    ext i
    have hc := congrArg (fun q : F[X] => q.coeff i.1) hp_zero
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
      at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro r _ hne; simp [show i.1 ≠ r.1 from fun h => hne (Fin.ext h.symm)]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Dimension formula `Module.finrank F (rsEvalCode k' α) = k'` for `k' ≤ n` and injective `α`. -/
theorem finrank_rsEvalCode_of_injective {k' n : ℕ} (hk' : k' ≤ n) {α : Fin n → F} (hα : Function.Injective α) :
    Module.finrank F (rsEvalCode k' α) = k' := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (vandermondeRect k' α)ᵀ.mulVecLin
  rw [vandermondeTranspose_ker_eq_bot hk' hα, finrank_bot, add_zero, Module.finrank_fin_fun] at hrank; exact hrank

/-- Nonzero Lagrange interpolation scaling weights `(∏_{r ≠ j} (α j - α r))⁻¹`. -/
noncomputable def lagrangeWeight {n : ℕ} (α : Fin n → F) (j : Fin n) : F := (∏ r ∈ Finset.univ.erase j, (α j - α r))⁻¹

/-- Nonvanishing of Lagrange interpolation weights for injective evaluation points. -/
theorem lagrangeWeight_ne_zero {n : ℕ} {α : Fin n → F} (hα : Function.Injective α) (j : Fin n) :
    lagrangeWeight α j ≠ 0 := by
  intro h0; rw [lagrangeWeight, inv_eq_zero, Finset.prod_eq_zero_iff] at h0
  rcases h0 with ⟨r, hr, hsub⟩
  exact (Finset.mem_erase.mp hr).1 (hα (sub_eq_zero.mp hsub)).symm

private theorem coeff_natDegree_prod_X_sub {n : ℕ} (_hn : 1 ≤ n) (α : Fin n → F) (j : Fin n) :
    (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))).natDegree = n - 1 ∧
      (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))).coeff (n - 1) = 1 := by
  have hmonic : (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (α r)
  have hdeg : (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))).natDegree = n - 1 := by
    have hcard : (Finset.univ.erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hprod := Polynomial.natDegree_prod_of_monic
      (s := Finset.univ.erase j) (f := fun r => Polynomial.X - Polynomial.C (α r))
      fun r _ => Polynomial.monic_X_sub_C (α r)
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hcard] at hprod; exact hprod
  refine ⟨hdeg, ?_⟩
  rw [← hdeg]; exact hmonic.coeff_natDegree

/-- **Plain RS = Dual Scaled-Vandermonde Identity:** for `k' ≤ n` and injective `α : Fin n → F`,
`rsEvalCode k' α = dualCode (vandermondeRect (n - k') α * Matrix.diagonal (lagrangeWeight α))`. -/
theorem rsEvalCode_eq_dualCode_vandermonde_diagonal {k' n : ℕ} (hk' : k' ≤ n) {α : Fin n → F}
    (hα : Function.Injective α) :
    rsEvalCode k' α = dualCode (vandermondeRect (n - k') α * Matrix.diagonal (lagrangeWeight α)) := by
  classical
  let G := vandermondeRect (n - k') α * Matrix.diagonal (lagrangeWeight α)
  have hGMDS : IsMDSMatrix G := by
    refine ⟨by omega, fun emb => ?_⟩
    have hsub : G.submatrix id emb = (vandermondeRect (n - k') α).submatrix id emb *
          Matrix.diagonal (fun t => lagrangeWeight α (emb t)) := by
      ext i t; simp [G, Matrix.mul_diagonal]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ((isMDSMatrix_vandermondeRect_of_injective (by omega) hα).2 emb) ?_
    exact Finset.prod_ne_zero_iff.mpr fun t _ => lagrangeWeight_ne_zero hα (emb t)
  have hle : rsEvalCode k' α ≤ dualCode G := by
    intro w hw; rw [mem_rsEvalCode_iff] at hw
    rcases hw with ⟨p, hp, hweq⟩
    change G *ᵥ w = 0; ext i
    simp only [Matrix.mulVec, dotProduct, G, Matrix.mul_diagonal, vandermondeRect_apply, Pi.zero_apply]
    rcases hp with ⟨rfl, rfl⟩ | ⟨hkpos, hdeg⟩
    · simp [hweq]
    · have hi : i.1 < n - k' := i.isLt
      have hn1 : 1 ≤ n := by omega
      let Q : F[X] := p * Polynomial.X ^ i.1
      have hQdeg : Q.natDegree ≤ n - 2 := by
        have hxp : (Polynomial.X ^ i.1 : F[X]).natDegree = i.1 := Polynomial.natDegree_X_pow _
        have h1 : Q.natDegree ≤ p.natDegree + (Polynomial.X ^ i.1 : F[X]).natDegree := Polynomial.natDegree_mul_le
        omega
      let L : Fin n → F[X] := fun j => Polynomial.C (lagrangeWeight α j) *
          ∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))
      have hprod_eval : ∀ j m : Fin n, (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))).eval (α m) =
            ∏ r ∈ Finset.univ.erase j, (α m - α r) := fun j m => by
        rw [← Polynomial.coe_evalRingHom, map_prod]
        refine Finset.prod_congr rfl fun r _ => by simp
      have hLself : ∀ j : Fin n, (L j).eval (α j) = 1 := fun j => by
        dsimp only [L]; rw [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval j j, lagrangeWeight]
        exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun r hr =>
          sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (hα h).symm)
      have hLne : ∀ j m : Fin n, m ≠ j → (L j).eval (α m) = 0 := fun j m hmj => by
        dsimp only [L]; rw [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval j m,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (sub_self _), mul_zero]
      let R : F[X] := ∑ j : Fin n, Polynomial.C (Q.eval (α j)) * L j
      have hQR_eval : ∀ m : Fin n, (Q - R).eval (α m) = 0 := fun m => by
        simp only [R, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_eq_single m]
        · rw [hLself m, mul_one, sub_self]
        · intro j _ hjm; rw [hLne j m hjm.symm, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ m) hnot
      have hQR_deg : (Q - R).natDegree < n := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le Q R) (max_lt (by omega) ?_)
        refine natDegree_finset_sum_lt_of_lt Finset.univ _ hn1 fun j _ => ?_
        have hLdeg : (L j).natDegree ≤ n - 1 := (Polynomial.natDegree_mul_le).trans (by
            rw [Polynomial.natDegree_C, zero_add, (coeff_natDegree_prod_X_sub hn1 α j).1])
        have hterm : (Polynomial.C (Q.eval (α j)) * L j).natDegree ≤ n - 1 :=
          (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, zero_add]; exact hLdeg)
        omega
      have hQR_zero : Q - R = 0 := by
        by_contra hne
        have hsub : (Finset.univ : Finset (Fin n)).image α ⊆ (Q - R).roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]; exact hQR_eval m
        have hcard := calc n
            = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
          _ = ((Finset.univ : Finset (Fin n)).image α).card := (Finset.card_image_of_injective _ hα).symm
          _ ≤ (Q - R).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (Q - R).roots.card := Multiset.toFinset_card_le _
          _ ≤ (Q - R).natDegree := Polynomial.card_roots' _
        omega
      have hcoeff := congrArg (fun q : F[X] => q.coeff (n - 1)) (sub_eq_zero.mp hQR_zero)
      have hQc : Q.coeff (n - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQc] at hcoeff; simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, L,
        (coeff_natDegree_prod_X_sub hn1 α _).2, mul_one, Q, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X] at hcoeff
      calc ∑ j : Fin n, α j ^ i.1 * lagrangeWeight α j * w j
          = ∑ j : Fin n, p.eval (α j) * α j ^ i.1 * lagrangeWeight α j :=
              Finset.sum_congr rfl fun j _ => by rw [← hweq j]; ring
        _ = 0 := hcoeff.symm
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [finrank_rsEvalCode_of_injective hk' hα, finrank_dualCode_of_isMDSMatrix (by omega) hGMDS]
  omega

/-- Right column scaling by everywhere-nonzero weights preserves `colSpan`. -/
theorem colSpan_mul_diagonal_right {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (u : Fin n → F)
    (hu : ∀ j, u j ≠ 0) (A : Finset (Fin n)) :
    colSpan (G * Matrix.diagonal u) A = colSpan G A := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    have hcol : colVec (G * Matrix.diagonal u) j = u j • colVec G j := by
      ext i; simp [colVec, Matrix.mul_diagonal, mul_comm]
    change (fun k : A => colVec (G * Matrix.diagonal u) k.1) ⟨j, hj⟩ ∈ colSpan G A
    dsimp only; rw [hcol]
    exact Submodule.smul_mem _ (u j) (mem_colSpan_colVec G hj)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    have hcol : colVec G j = (u j)⁻¹ • colVec (G * Matrix.diagonal u) j := by
      ext i; dsimp only [colVec, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.mul_diagonal]; field_simp [hu j]
    change (fun k : A => colVec G k.1) ⟨j, hj⟩ ∈ colSpan (G * Matrix.diagonal u) A
    dsimp only; rw [hcol]
    exact Submodule.smul_mem _ (u j)⁻¹ (mem_colSpan_colVec (G * Matrix.diagonal u) hj)

/-- Right column scaling preserves higher-order MDS status `IsMDSOrder L`. -/
theorem isMDSOrder_mul_diagonal_right {L k n : ℕ} {G : Matrix (Fin k) (Fin n) F} (u : Fin n → F) (hu : ∀ j, u j ≠ 0) :
    IsMDSOrder L (G * Matrix.diagonal u) ↔ IsMDSOrder L G := by
  have hmds : IsMDSMatrix (G * Matrix.diagonal u) ↔ IsMDSMatrix G := by
    refine ⟨fun h => ⟨h.1, fun emb => ?_⟩, fun h => ⟨h.1, fun emb => ?_⟩⟩
    · have hdet := h.2 emb
      have hsub : (G * Matrix.diagonal u).submatrix id emb =
          G.submatrix id emb * Matrix.diagonal (fun t => u (emb t)) := by
        ext i t; simp [Matrix.mul_diagonal]
      rw [hsub, Matrix.det_mul, mul_ne_zero_iff] at hdet; exact hdet.1
    · have hsub : (G * Matrix.diagonal u).submatrix id emb =
          G.submatrix id emb * Matrix.diagonal (fun t => u (emb t)) := by
        ext i t; simp [Matrix.mul_diagonal]
      rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (h.2 emb) (Finset.prod_ne_zero_iff.mpr fun t _ => hu (emb t))
  constructor
  · intro h
    refine ⟨h.1, hmds.mp h.2.1, fun A hA => ?_⟩
    have hsp : (⨅ j : Fin L, colSpan G (A j)) = ⨅ j : Fin L, colSpan (G * Matrix.diagonal u) (A j) :=
      iInf_congr fun j => (colSpan_mul_diagonal_right G u hu (A j)).symm
    rw [hsp]; exact h.2.2 A hA
  · intro h
    refine ⟨h.1, hmds.mpr h.2.1, fun A hA => ?_⟩
    have hsp : (⨅ j : Fin L, colSpan (G * Matrix.diagonal u) (A j)) = ⨅ j : Fin L, colSpan G (A j) :=
      iInf_congr fun j => colSpan_mul_diagonal_right G u hu (A j)
    rw [hsp]; exact h.2.2 A hA

/-- **Vandermonde `MDS(L + 1)` ⇔ Plain RS `LD-MDS(≤ L)`:** for any `1 ≤ L`, `k' ≤ n`, and
injective evaluation points `α`, the `(n - k') × n` Vandermonde matrix is `IsMDSOrder (L + 1)`
iff the plain Reed–Solomon code `rsEvalCode k' α` is `IsLDMDSLe L`. -/
theorem isMDSOrder_vandermonde_iff_rs_isLDMDSLe [DecidableEq F] {L k' n : ℕ}
    (hL : 1 ≤ L) (hk' : k' ≤ n) {α : Fin n → F} (hα : Function.Injective α) :
    IsMDSOrder (L + 1) (vandermondeRect (n - k') α) ↔ IsLDMDSLe L (rsEvalCode k' α) := by
  rw [rsEvalCode_eq_dualCode_vandermonde_diagonal hk' hα]
  have hmds := isMDSMatrix_vandermondeRect_of_injective (k := n - k') (by omega) hα
  have hmdsu : IsMDSMatrix (vandermondeRect (n - k') α * Matrix.diagonal (lagrangeWeight α)) := by
    have hiff := (isMDSOrder_mul_diagonal_right (L := 1) (G := vandermondeRect (n - k') α)
      (lagrangeWeight α) (lagrangeWeight_ne_zero hα))
    rw [isMDSOrder_one_iff (by omega), isMDSOrder_one_iff (by omega)] at hiff
    exact hiff.mpr hmds
  rw [← isMDSOrder_succ_iff_dual_isLDMDSLe (by omega) hL hmdsu]
  exact (isMDSOrder_mul_diagonal_right (lagrangeWeight α) (lagrangeWeight_ne_zero hα)).symm

/-- `L = 1` deterministic plain Reed–Solomon list-decodability at half the minimum distance
`(1 / 2) * (n - k')` for *every* injective `α : Fin n → F` (`n ≥ k'`). -/
theorem rs_one_list_decodable_deterministic [DecidableEq F] {k' n r : ℕ} (hk' : k' ≤ n)
    {α : Fin n → F} (hα : Function.Injective α)
    (hr : 2 * r ≤ n - k') (y : Fin n → F) (S : Finset (Fin n → F))
    (hS : ∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ r) :
    S.card ≤ 1 := by
  have hmds := isMDSMatrix_vandermondeRect_of_injective (k := n - k') (by omega) hα
  rw [← isMDSOrder_two_iff (by omega)] at hmds
  rw [isMDSOrder_vandermonde_iff_rs_isLDMDSLe (by omega) hk' hα] at hmds
  exact generalized_singleton_list_size_bound (by omega) hmds
    (by simpa [finrank_rsEvalCode_of_injective hk' hα] using hr) y S hS

end PlainRSDuality

/-! ## Section 1B: Agreement Hypergraphs & Weak Partition Connectivity -/

section AgreementHypergraphs

/-- Agreement hypergraph on `t` vertices (candidate codewords) and `n` hyperedges (coordinates):
`H j` is the subset of candidate codewords agreeing with `y` at coordinate `j`. -/
abbrev AgreementHypergraph (t n : ℕ) : Type := Fin n → Finset (Fin t)

/-- Total hypergraph edge weight `∑_j max(|H j| - 1, 0)` (equal to `(H j).card - 1` in `ℕ`). -/
def hgWeight {t n : ℕ} (H : AgreementHypergraph t n) : ℕ := ∑ j : Fin n, ((H j).card - 1)

/-- Parts of partition `P : FinPart t` intersecting a hyperedge `e : Finset (Fin t)`. -/
def hitParts {t : ℕ} (P : FinPart t) (e : Finset (Fin t)) : Finset (Finset (Fin t)) :=
  P.1.filter fun p => (p ∩ e).Nonempty

/-- Weak `K`-partition-connectivity (`AGL24` Definition 2.2): for every partition `P` of `Fin t`
into `≥ 2` parts, `∑_j (hitParts P (H j)).card - 1 ≥ (P.1.card - 1) * K`. -/
def IsWeaklyPartitionConnected {t n : ℕ} (K : ℕ) (H : AgreementHypergraph t n) : Prop :=
  ∀ P : FinPart t, 2 ≤ P.1.card → (P.1.card - 1) * K ≤ ∑ j : Fin n, ((hitParts P (H j)).card - 1)

/-- Induced hypergraph on a vertex subset `I : Finset (Fin t)` (reindexed via `e : Fin I.card ≃ I`). -/
def induceHypergraph {t n : ℕ} {I : Finset (Fin t)} (e : Fin I.card ≃ I)
    (H : AgreementHypergraph t n) : AgreementHypergraph I.card n :=
  fun j => Finset.univ.filter fun u : Fin I.card => (e u).1 ∈ H j

private theorem induceHypergraph_card {t n : ℕ} {I : Finset (Fin t)} (e : Fin I.card ≃ I)
    (H : AgreementHypergraph t n) (j : Fin n) :
    (induceHypergraph e H j).card = (I ∩ H j).card := by
  have hinj : Function.Injective (fun u : Fin I.card => (e u).1) := fun a b h => e.injective (Subtype.ext h)
  have him : (induceHypergraph e H j).image (fun u => (e u).1) = I ∩ H j := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      induceHypergraph]
    refine ⟨fun ⟨u, hu, hx⟩ => hx ▸ ⟨(e u).2, hu⟩, fun ⟨hxI, hxH⟩ => ?_⟩
    exact ⟨e.symm ⟨x, hxI⟩, by simpa using hxH, congrArg Subtype.val (e.apply_symm_apply ⟨x, hxI⟩)⟩
  rw [← him, Finset.card_image_of_injective _ hinj]

/-- Exact telescoping identity splitting `(e.card - 1)` across parts of `P : FinPart t`. -/
theorem hyperedge_partition_split {t : ℕ} (P : FinPart t) (e : Finset (Fin t)) :
    e.card - 1 = ((hitParts P e).card - 1) + ∑ p ∈ P.1, ((p ∩ e).card - 1) := by
  classical
  by_cases he : e = ∅
  · subst he
    have hhit : hitParts P ∅ = ∅ := by ext p; simp [hitParts]
    simp [hhit]
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨p₀, hp₀, hxp₀⟩ := mem_part_exists_of_finPart P x₀
    have hhit_ne : (hitParts P e).Nonempty :=
      ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, ⟨x₀, Finset.mem_inter.mpr ⟨hxp₀, hx₀⟩⟩⟩⟩
    have h1 : 1 ≤ (hitParts P e).card := Finset.Nonempty.card_pos hhit_ne
    have hdisj : (P.1 : Set (Finset (Fin t))).PairwiseDisjoint fun p => p ∩ e := fun p hp q hq hne =>
      Finset.disjoint_left.mpr fun x hxp hxq => Finset.disjoint_left.mp (P.2.2.1 p hp q hq hne)
          (Finset.mem_inter.mp hxp).1 (Finset.mem_inter.mp hxq).1
    have hbi : P.1.biUnion (fun p => p ∩ e) = e := by
      ext x; simp only [Finset.mem_biUnion]
      refine ⟨fun ⟨p, _, hx⟩ => (Finset.mem_inter.mp hx).2, fun hxe => ?_⟩
      obtain ⟨p, hp, hxp⟩ := mem_part_exists_of_finPart P x
      exact ⟨p, hp, Finset.mem_inter.mpr ⟨hxp, hxe⟩⟩
    have hsum_e : ∑ p ∈ P.1, (p ∩ e).card = e.card := by
      have hc := Finset.card_biUnion hdisj
      rw [hbi] at hc; exact hc.symm
    have hsplit : ∑ p ∈ P.1, ((p ∩ e).card - 1) = ∑ p ∈ hitParts P e, ((p ∩ e).card - 1) := by
      have hsub_hit : hitParts P e ⊆ P.1 := Finset.filter_subset (fun p => (p ∩ e).Nonempty) P.1
      rw [← Finset.union_sdiff_of_subset hsub_hit, Finset.sum_union disjoint_sdiff_self_right]
      have hrest : ∑ p ∈ P.1 \ hitParts P e, ((p ∩ e).card - 1) = 0 := Finset.sum_eq_zero fun p hp => by
          have h0 : ¬ (p ∩ e).Nonempty := fun hne =>
            (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hne⟩)
          rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty]; rfl
      rw [hrest, add_zero]
    have hhit_card : ∀ p ∈ hitParts P e, 1 ≤ (p ∩ e).card := fun p hp =>
      Finset.Nonempty.card_pos (Finset.mem_filter.mp hp).2
    have hsum_pos : ∑ p ∈ hitParts P e, ((p ∩ e).card - 1) + (hitParts P e).card = e.card := by
      have hsub_hit : hitParts P e ⊆ P.1 := Finset.filter_subset (fun p => (p ∩ e).Nonempty) P.1
      calc ∑ p ∈ hitParts P e, ((p ∩ e).card - 1) + (hitParts P e).card
          = ∑ p ∈ hitParts P e, (((p ∩ e).card - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ p ∈ hitParts P e, (p ∩ e).card := Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hhit_card p hp)
        _ = ∑ p ∈ P.1, (p ∩ e).card := by
            refine Finset.sum_subset hsub_hit fun p hp hnh => ?_
            have h0 : ¬ (p ∩ e).Nonempty := fun hne => hnh (Finset.mem_filter.mpr ⟨hp, hne⟩)
            rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty]
        _ = e.card := hsum_e
    have he1 : 1 ≤ e.card := Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
    rw [hsplit]; omega

/-- Reindexing vertex sets along a bijection `eqv : Fin t₁ ≃ Fin t₂` preserves weak
`K`-partition-connectivity. -/
private theorem weakly_pc_of_equiv {t₁ t₂ n K : ℕ} (eqv : Fin t₁ ≃ Fin t₂)
    {H₁ : AgreementHypergraph t₁ n} {H₂ : AgreementHypergraph t₂ n}
    (hH_eq : ∀ j x, x ∈ H₁ j ↔ eqv x ∈ H₂ j) (hpc : IsWeaklyPartitionConnected K H₁) :
    IsWeaklyPartitionConnected K H₂ := by
  classical
  intro P hP
  let mapQ : Finset (Fin t₂) → Finset (Fin t₁) := fun p => p.image eqv.symm
  have hinj : Function.Injective mapQ := Finset.image_injective eqv.symm.injective
  let Q : FinPart t₁ := ⟨P.1.image mapQ, by
    refine ⟨fun q hq => ?_, fun q₁ hq₁ q₂ hq₂ hne => ?_, ?_⟩
    · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      obtain ⟨x, hx⟩ := P.2.1 p hp
      exact ⟨eqv.symm x, Finset.mem_image_of_mem _ hx⟩
    · rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
      have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ => by
        rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, hx12⟩
        exact Finset.disjoint_left.mp (P.2.2.1 p₁ hp₁ p₂ hp₂ hpne) hx₁
          ((eqv.symm.injective hx12.symm) ▸ hx₂)
    · ext u; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨p, hp, hxp⟩ := mem_part_exists_of_finPart P (eqv u)
      exact ⟨mapQ p, ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨eqv u, hxp, eqv.symm_apply_apply u⟩⟩⟩
  have hQcard : Q.1.card = P.1.card := Finset.card_image_of_injective _ hinj
  have hspec := hpc Q (by rw [hQcard]; exact hP)
  rw [hQcard] at hspec; refine hspec.trans (Finset.sum_le_sum fun j _ => ?_)
  have him : hitParts Q (H₁ j) = (hitParts P (H₂ j)).image mapQ := by
    ext q; rw [Finset.mem_image]
    constructor
    · intro hq
      rw [hitParts, Finset.mem_filter] at hq
      rcases Finset.mem_image.mp hq.1 with ⟨p, hp, rfl⟩
      obtain ⟨u, hu⟩ := hq.2
      rcases Finset.mem_inter.mp hu with ⟨huq, huH⟩
      rcases Finset.mem_image.mp huq with ⟨x, hxp, rfl⟩
      refine ⟨p, ?_, rfl⟩
      rw [hitParts, Finset.mem_filter]; refine ⟨hp, ⟨x, Finset.mem_inter.mpr ⟨hxp, ?_⟩⟩⟩
      simpa [eqv.apply_symm_apply] using (hH_eq j (eqv.symm x)).mp huH
    · rintro ⟨p, hp, rfl⟩
      rw [hitParts, Finset.mem_filter] at hp ⊢
      obtain ⟨x, hx⟩ := hp.2
      rcases Finset.mem_inter.mp hx with ⟨hxp, hxH⟩
      exact ⟨Finset.mem_image_of_mem _ hp.1, ⟨eqv.symm x, Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ hxp, (hH_eq j (eqv.symm x)).mpr (by simpa [eqv.apply_symm_apply] using hxH)⟩⟩⟩
  rw [him, Finset.card_image_of_injective _ hinj]

/-- **Partition Extraction Lemma (`AGL24` Lemma 2.7 / `GZ23`):** every hypergraph `H` on `t ≥ 2`
vertices with `hgWeight H ≥ (t - 1) * K` restricts on some vertex subset `I ⊆ Fin t` (`2 ≤ I.card`)
to a weakly `K`-partition-connected hypergraph. -/
theorem partition_extraction :
    ∀ (t n K : ℕ), 2 ≤ t → ∀ (H : AgreementHypergraph t n), (t - 1) * K ≤ hgWeight H →
      ∃ (I : Finset (Fin t)) (e : Fin I.card ≃ I),
        2 ≤ I.card ∧ IsWeaklyPartitionConnected K (induceHypergraph e H) := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro n K ht H hwt
      by_cases hpc : IsWeaklyPartitionConnected K H
      · let e : Fin (Finset.univ : Finset (Fin t)).card ≃ (Finset.univ : Finset (Fin t)) :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        let e0 : Fin t ≃ (Finset.univ : Finset (Fin t)) :=
          ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun x => x.1, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
        let eqv : Fin t ≃ Fin (Finset.univ : Finset (Fin t)).card := e0.trans e.symm
        refine ⟨Finset.univ, e, by simpa using ht, weakly_pc_of_equiv eqv (fun j x => ?_) hpc⟩
        simp only [induceHypergraph, Finset.mem_filter, Finset.mem_univ, true_and, eqv, Equiv.trans_apply]
        change x ∈ H j ↔ (e (e.symm ⟨x, Finset.mem_univ x⟩)).1 ∈ H j; rw [e.apply_symm_apply]
      · simp only [IsWeaklyPartitionConnected, not_forall, not_le] at hpc
        obtain ⟨P, hP2, hPlt⟩ := hpc
        have hsum_split : hgWeight H = (∑ j : Fin n, ((hitParts P (H j)).card - 1)) +
              ∑ p ∈ P.1, ∑ j : Fin n, ((p ∩ H j).card - 1) := by
          simp only [hgWeight]; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => hyperedge_partition_split P (H j)
        have hsum_p_cards : ∑ p ∈ P.1, p.card = t := by
          have hdisj : (P.1 : Set (Finset (Fin t))).PairwiseDisjoint id := fun p hp q hq hne => P.2.2.1 p hp q hq hne
          have hc := Finset.card_biUnion hdisj
          have hbi : P.1.biUnion id = Finset.univ := P.2.2.2
          rw [hbi, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm
        have hsum_p_sub : ∑ p ∈ P.1, (p.card - 1) * K = (t - P.1.card) * K := by
          have hge1 : ∀ p ∈ P.1, 1 ≤ p.card := fun p hp => Finset.Nonempty.card_pos (P.2.1 p hp)
          rw [← Finset.sum_mul]; refine congrArg (· * K) ?_
          have hle_pt : P.1.card ≤ t := by
            calc P.1.card = ∑ _ ∈ P.1, 1 := by simp
              _ ≤ ∑ p ∈ P.1, p.card := Finset.sum_le_sum fun p hp => hge1 p hp
              _ = t := hsum_p_cards
          have hadd : ∑ p ∈ P.1, (p.card - 1) + P.1.card = t := by
            calc ∑ p ∈ P.1, (p.card - 1) + P.1.card
                = ∑ p ∈ P.1, ((p.card - 1) + 1) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
              _ = ∑ p ∈ P.1, p.card := Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hge1 p hp)
              _ = t := hsum_p_cards
          omega
        have hex_p : ∃ p ∈ P.1, (p.card - 1) * K ≤ ∑ j : Fin n, ((p ∩ H j).card - 1) ∧ 2 ≤ p.card := by
          by_contra hnone; push Not at hnone
          have hle_all : ∀ p ∈ P.1, ∑ j : Fin n, ((p ∩ H j).card - 1) ≤ (p.card - 1) * K := fun p hp => by
            by_cases hp2 : 2 ≤ p.card
            · by_contra hlt; push Not at hlt
              exact absurd hp2 (not_le.mpr (hnone p hp hlt.le))
            · have hp1 : p.card = 1 := by
                have := Finset.Nonempty.card_pos (P.2.1 p hp); omega
              have hzero : ∀ j : Fin n, (p ∩ H j).card - 1 = 0 := fun j => by
                have := Finset.card_le_card (Finset.inter_subset_left (s₁ := p) (s₂ := H j))
                omega
              simp only [hzero, Finset.sum_const_zero, hp1]; simp
          have hcomb := add_lt_add_of_lt_of_le hPlt (Finset.sum_le_sum fun p hp => hle_all p hp)
          rw [← hsum_split, hsum_p_sub] at hcomb
          have hp_le : P.1.card ≤ t := finPart_card_le P
          have htot : (P.1.card - 1) * K + (t - P.1.card) * K = (t - 1) * K := by
            rw [← add_mul]; exact congrArg (· * K) (by omega)
          rw [htot] at hcomb; omega
        obtain ⟨p, hp, hp_wt, hp2⟩ := hex_p
        have hp_lt_t : p.card < t := by
          have hother : (P.1.erase p).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hp]; omega
          obtain ⟨q, hq⟩ := hother
          have hqne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
          have hq1 : 1 ≤ q.card := Finset.Nonempty.card_pos (P.2.1 q (Finset.mem_of_mem_erase hq))
          have hdisj := P.2.2.1 p hp q (Finset.mem_of_mem_erase hq) hqne
          have hle := Finset.card_le_univ (p ∪ q)
          rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle; omega
        let ep : Fin p.card ≃ p := (Fintype.equivFinOfCardEq (Fintype.card_coe p)).symm
        let Hp := induceHypergraph ep H
        have hHp_wt : (p.card - 1) * K ≤ hgWeight Hp := by
          refine hp_wt.trans_eq ?_
          exact Finset.sum_congr rfl fun j _ => by rw [induceHypergraph_card ep H j]
        obtain ⟨I', e', hI'2, hI'pc⟩ := ih p.card hp_lt_t n K hp2 Hp hHp_wt
        let I : Finset (Fin t) := I'.image fun u => (ep u).1
        have he_inj : Function.Injective (fun u : Fin p.card => (ep u).1) := fun a b h => ep.injective (Subtype.ext h)
        have hI_card : I.card = I'.card := Finset.card_image_of_injective _ he_inj
        let equivI : I' ≃ I :=
          { toFun := fun ⟨u, hu⟩ => ⟨(ep u).1, Finset.mem_image_of_mem _ hu⟩
            invFun := fun ⟨x, hx⟩ => ⟨(Finset.mem_image.mp hx).choose, (Finset.mem_image.mp hx).choose_spec.1⟩
            left_inv := fun ⟨u, hu⟩ => by
              apply Subtype.ext
              exact he_inj (Finset.mem_image.mp
                (Finset.mem_image_of_mem (fun v : Fin p.card => (ep v).1) hu)).choose_spec.2
            right_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              exact (Finset.mem_image.mp hx).choose_spec.2 }
        let eI : Fin I.card ≃ I := (Fin.castOrderIso hI_card).toEquiv.trans (e'.trans equivI)
        refine ⟨I, eI, by omega, weakly_pc_of_equiv (Fin.castOrderIso hI_card).toEquiv.symm (fun j v => ?_) hI'pc⟩
        simp only [induceHypergraph, Hp, Finset.mem_filter, Finset.mem_univ, true_and]
        have hc : eI ((Fin.castOrderIso hI_card).toEquiv.symm v) = equivI (e' v) := by
          dsimp only [eI, Equiv.trans_apply]
          exact congrArg (equivI ∘ e') ((Fin.castOrderIso hI_card).apply_symm_apply v)
        rw [hc]; rfl

/-- Deleting at most `s` coordinates from a weakly `(K + s)`-partition-connected hypergraph
preserves weak `K`-partition-connectivity. -/
theorem weakly_pc_delete {t n K s : ℕ} {H : AgreementHypergraph t n}
    (hH : IsWeaklyPartitionConnected (K + s) H) (D : Finset (Fin n)) (hD : D.card ≤ s) :
    IsWeaklyPartitionConnected K (fun j => if j ∈ D then ∅ else H j) := by
  intro P hP; dsimp only
  have h1 := hH P hP
  have hA : ∑ j : Fin n, ((hitParts P (H j)).card - 1) = ∑ j ∈ D, ((hitParts P (H j)).card - 1) +
        ∑ j ∈ Finset.univ \ D, ((hitParts P (H j)).card - 1) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
  have hB : ∑ j : Fin n, ((hitParts P (if j ∈ D then ∅ else H j)).card - 1) =
      ∑ j ∈ Finset.univ \ D, ((hitParts P (H j)).card - 1) := by
    have hsplit : ∑ j : Fin n, ((hitParts P (if j ∈ D then ∅ else H j)).card - 1) =
        ∑ j ∈ D, ((hitParts P (if j ∈ D then ∅ else H j)).card - 1) +
          ∑ j ∈ Finset.univ \ D, ((hitParts P (if j ∈ D then ∅ else H j)).card - 1) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
    have hzero : ∑ j ∈ D, ((hitParts P (if j ∈ D then ∅ else H j)).card - 1) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hj, hitParts]
    have hsame : ∑ j ∈ Finset.univ \ D, ((hitParts P (if j ∈ D then ∅ else H j)).card - 1) =
        ∑ j ∈ Finset.univ \ D, ((hitParts P (H j)).card - 1) :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
    rw [hsplit, hzero, zero_add, hsame]
  have hdel_le : ∑ j ∈ D, ((hitParts P (H j)).card - 1) ≤ (P.1.card - 1) * s := by
    calc ∑ j ∈ D, ((hitParts P (H j)).card - 1)
        ≤ ∑ _ ∈ D, (P.1.card - 1) := Finset.sum_le_sum fun j _ =>
            Nat.sub_le_sub_right (Finset.card_le_card (Finset.filter_subset _ P.1)) 1
      _ = D.card * (P.1.card - 1) := by simp
      _ = (P.1.card - 1) * D.card := Nat.mul_comm _ _
      _ ≤ (P.1.card - 1) * s := Nat.mul_le_mul_left _ hD
  have hmul : (P.1.card - 1) * (K + s) = (P.1.card - 1) * K + (P.1.card - 1) * s := Nat.mul_add _ _ _
  omega

/-- Converting weak `k'`-partition-connectivity on active hyperedges `S' := {j | 2 ≤ (H j).card}`
to `genericInterDim (S'.card - k') A_{S'} = 0` (`AGL24` Appendix A / `BGM23` bridge). -/
theorem weakly_pc_implies_genericInterDim_zero {t n k' : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected k' H) :
    let S' := (Finset.univ : Finset (Fin n)).filter fun j => 2 ≤ (H j).card
    let eS : Fin S'.card ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
    let A : Fin t → Finset (Fin S'.card) := fun r => Finset.univ.filter fun u => r ∉ H (eS u).1
    k' ≤ S'.card ∧ (∀ r, (A r).card ≤ S'.card - k') ∧ genericInterDim (S'.card - k') A = 0 := by
  intro S' eS A
  have hactive : ∀ P : FinPart t,
      ∑ j : Fin n, ((hitParts P (H j)).card - 1) = ∑ j ∈ S', ((hitParts P (H j)).card - 1) := by
    intro P; rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S'), Finset.sum_union disjoint_sdiff_self_right]
    have hrest : ∑ j ∈ Finset.univ \ S', ((hitParts P (H j)).card - 1) = 0 := Finset.sum_eq_zero fun j hj => by
        have hlt : (H j).card ≤ 1 := by
          have hmem := (Finset.mem_sdiff.mp hj).2
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hmem; omega
        have hcard1 : (hitParts P (H j)).card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => by
          obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp hp₁).2
          obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp hp₂).2
          have hx12 : x₁ = x₂ := Finset.card_le_one.mp hlt _
            (Finset.mem_inter.mp hx₁).2 _ (Finset.mem_inter.mp hx₂).2
          exact eq_part_of_mem_finPart P (Finset.mem_filter.mp hp₁).1
            (Finset.mem_filter.mp hp₂).1 (Finset.mem_inter.mp hx₁).1
            (hx12 ▸ (Finset.mem_inter.mp hx₂).1)
        omega
    rw [hrest, add_zero]
  have hk_le_S : k' ≤ S'.card := by
    have hdisc := hH (discreteFinPart t) (by
      simp only [discreteFinPart]; rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        Finset.card_univ, Fintype.card_fin]; exact ht)
    have hcd : (discreteFinPart t).1.card = t := by
      simp only [discreteFinPart]; rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        Finset.card_univ, Fintype.card_fin]
    rw [hcd, hactive] at hdisc
    have hle : ∑ j ∈ S', ((hitParts (discreteFinPart t) (H j)).card - 1) ≤ S'.card * (t - 1) := by
      calc ∑ j ∈ S', ((hitParts (discreteFinPart t) (H j)).card - 1)
          ≤ ∑ _ ∈ S', (t - 1) := Finset.sum_le_sum fun j _ =>
              Nat.sub_le_sub_right ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hcd])) 1
        _ = S'.card * (t - 1) := by simp
    have hle2 : (t - 1) * k' ≤ (t - 1) * S'.card := by rw [Nat.mul_comm (t - 1) S'.card]; omega
    exact Nat.le_of_mul_le_mul_left hle2 (by omega)
  have hhit_S : ∀ P : FinPart t, ∑ j ∈ S', (hitParts P (H j)).card =
        ∑ q ∈ P.1, (S'.card - (interFinset A q).card) := by
    intro P
    have hswap : ∑ j ∈ S', (hitParts P (H j)).card = ∑ q ∈ P.1, (S'.filter fun j => (q ∩ H j).Nonempty).card := by
      simp only [hitParts, Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap]; refine Finset.sum_congr rfl fun q _ => ?_
    have hcomp : (Finset.univ : Finset (Fin S'.card)) \ interFinset A q =
        Finset.univ.filter fun u : Fin S'.card => (q ∩ H (eS u).1).Nonempty := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_interFinset, A, Finset.mem_filter,
        not_forall, Classical.not_not]
      exact ⟨fun ⟨r, hrq, hrH⟩ => ⟨r, Finset.mem_inter.mpr ⟨hrq, hrH⟩⟩,
        fun ⟨r, hr⟩ => ⟨r, (Finset.mem_inter.mp hr).1, (Finset.mem_inter.mp hr).2⟩⟩
    have him : (Finset.univ.filter fun u : Fin S'.card => (q ∩ H (eS u).1).Nonempty).image
        (fun u => (eS u).1) = S'.filter fun j => (q ∩ H j).Nonempty := by
      ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u, hu, hx⟩ => hx ▸ ⟨(eS u).2, hu⟩, fun ⟨hjS, hne⟩ => ?_⟩
      exact ⟨eS.symm ⟨j, hjS⟩, by simpa using hne, congrArg Subtype.val (eS.apply_symm_apply ⟨j, hjS⟩)⟩
    have hinj : Function.Injective (fun u : Fin S'.card => (eS u).1) := fun a b h => eS.injective (Subtype.ext h)
    have hcard_sdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin S'.card)) (interFinset A q)
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      at hcard_sdiff
    rw [← him, Finset.card_image_of_injective _ hinj, ← hcomp]; omega
  have hsum_hit : ∀ P : FinPart t, ∑ j ∈ S', ((hitParts P (H j)).card - 1) + S'.card =
        ∑ q ∈ P.1, (S'.card - (interFinset A q).card) := fun P => by
    have hpos_hit : ∀ j ∈ S', 1 ≤ (hitParts P (H j)).card := fun j hj => by
      have hge2 := (Finset.mem_filter.mp hj).2
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H j).card)
      obtain ⟨q, hq, hxq⟩ := mem_part_exists_of_finPart P x
      exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, ⟨x, Finset.mem_inter.mpr ⟨hxq, hx⟩⟩⟩⟩
    calc ∑ j ∈ S', ((hitParts P (H j)).card - 1) + S'.card
        = ∑ j ∈ S', (((hitParts P (H j)).card - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ j ∈ S', (hitParts P (H j)).card := Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hpos_hit j hj)
      _ = ∑ q ∈ P.1, (S'.card - (interFinset A q).card) := hhit_S P
  have hA_card : ∀ r : Fin t, (A r).card ≤ S'.card - k' := fun r => by
    let P2 : Finset (Finset (Fin t)) := {{r}, Finset.univ.erase r}
    have hne_er : (Finset.univ.erase r).Nonempty := by
      have hcard := Finset.card_erase_of_mem (Finset.mem_univ r)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      exact Finset.card_pos.mp (by omega)
    have hP2 : (∀ q ∈ P2, q.Nonempty) ∧ (∀ q₁ ∈ P2, ∀ q₂ ∈ P2, q₁ ≠ q₂ → Disjoint q₁ q₂) ∧
        P2.biUnion id = Finset.univ := by
      refine ⟨fun q hq => ?_, fun q₁ hq₁ q₂ hq₂ hne => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact ⟨r, Finset.mem_singleton_self r⟩
        · rw [Finset.mem_singleton.mp hq']; exact hne_er
      · rcases Finset.mem_insert.mp hq₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hq₂ with rfl | h2
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.mp h2]; exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
        · rw [Finset.mem_singleton.mp h1]; exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)
        · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact absurd rfl hne
      · ext x; simp only [P2, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
          Finset.mem_univ, iff_true]
        by_cases hxr : x = r
        · subst hxr; exact ⟨{x}, Or.inl rfl, Finset.mem_singleton_self x⟩
        · exact ⟨Finset.univ.erase r, Or.inr rfl, Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩⟩
    have hnot_in : ({r} : Finset (Fin t)) ∉ ({Finset.univ.erase r} : Finset (Finset (Fin t))) := by
      intro hmem
      have heq := Finset.mem_singleton.mp hmem
      let s : Fin t := ⟨(r.1 + 1) % t, Nat.mod_lt _ (by omega)⟩
      have hsr : s ≠ r := fun h => by
        have hv := congrArg Fin.val h
        dsimp [s] at hv
        have : r.1 < t := r.isLt
        rcases Nat.lt_or_ge (r.1 + 1) t with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have heq' : r.1 + 1 = t := by omega
          rw [heq', Nat.mod_self] at hv; omega
      have hs1 : s ∈ ({r} : Finset (Fin t)) := by rw [heq]; exact Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩
      exact hsr (Finset.mem_singleton.mp hs1)
    have hP2_card : P2.card = 2 := by
      change (insert ({r} : Finset (Fin t)) ({Finset.univ.erase r} : Finset (Finset (Fin t)))).card = 2
      rw [Finset.card_insert_of_notMem hnot_in, Finset.card_singleton]
    have hspec := hH ⟨P2, hP2⟩ (by change 2 ≤ P2.card; omega)
    rw [hactive, show (⟨P2, hP2⟩ : FinPart t).1.card = 2 from hP2_card] at hspec
    have hsub_eq := hsum_hit ⟨P2, hP2⟩
    have hsum2 : ∑ q ∈ P2, (S'.card - (interFinset A q).card) =
        (S'.card - (A r).card) + (S'.card - (interFinset A (Finset.univ.erase r)).card) := by
      change ∑ q ∈ insert ({r} : Finset (Fin t)) ({Finset.univ.erase r} : Finset (Finset (Fin t))), _ = _
      rw [Finset.sum_insert hnot_in, Finset.sum_singleton, interFinset_singleton]
    rw [hsum2] at hsub_eq
    have hA_le_S : (A r).card ≤ S'.card := by
      have := Finset.card_le_univ (A r); simpa [Fintype.card_fin] using this
    have hle2 : (interFinset A (Finset.univ.erase r)).card ≤ S'.card := by
      have := Finset.card_le_univ (interFinset A (Finset.univ.erase r))
      simpa [Fintype.card_fin] using this
    omega
  refine ⟨hk_le_S, hA_card, ?_⟩
  have hscore_le0 : ∀ P : FinPart t, partitionScore (S'.card - k') A P ≤ 0 := fun P => by
    by_cases hP1 : P.1.card = 1
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hP1
      have hqu : q = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by
        have hx : x ∈ P.1.biUnion id := by rw [P.2.2.2]; exact Finset.mem_univ x
        rw [hq, Finset.mem_biUnion] at hx
        rcases hx with ⟨p, hp, hxp⟩
        rwa [Finset.mem_singleton.mp hp] at hxp
      have hinter_empty : interFinset A Finset.univ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        have hge2 := (Finset.mem_filter.mp (eS u).2).2
        obtain ⟨r, hrH⟩ := Finset.card_pos.mp (by omega : 0 < (H (eS u).1).card)
        have hmem := mem_interFinset.mp hu r (Finset.mem_univ r)
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; exact hmem hrH
      simp only [partitionScore, hq, Finset.card_singleton, Finset.sum_singleton, hqu,
        hinter_empty, Finset.card_empty, Nat.cast_zero]
      norm_num
    · have hP2 : 2 ≤ P.1.card := by
        obtain ⟨p₀, hp₀, _⟩ := mem_part_exists_of_finPart P ⟨0, by omega⟩
        have := Finset.card_pos.mpr ⟨p₀, hp₀⟩
        omega
      have hspec := hH P hP2
      rw [hactive] at hspec
      have hsub_eq := hsum_hit P
      have hsum_A : ∑ q ∈ P.1, ((interFinset A q).card : ℤ) =
          (P.1.card : ℤ) * (S'.card : ℤ) - ∑ j ∈ S', (((hitParts P (H j)).card - 1 : ℕ) : ℤ) -
            (S'.card : ℤ) := by
        have hle_sum : ∀ q ∈ P.1, (interFinset A q).card ≤ S'.card := fun q _ => by
          have := Finset.card_le_univ (interFinset A q); simpa [Fintype.card_fin] using this
        have hz0 : ∑ q ∈ P.1, (S'.card - (interFinset A q).card) =
            ∑ j ∈ S', ((hitParts P (H j)).card - 1) + S'.card := hsub_eq.symm
        have hz1 : ∑ q ∈ P.1, ((S'.card : ℤ) - ((interFinset A q).card : ℤ)) =
            ∑ j ∈ S', (((hitParts P (H j)).card - 1 : ℕ) : ℤ) + (S'.card : ℤ) := by
          have hL : ∑ q ∈ P.1, ((S'.card : ℤ) - ((interFinset A q).card : ℤ)) =
              ((∑ q ∈ P.1, (S'.card - (interFinset A q).card) : ℕ) : ℤ) := by
            rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun q hq => (Nat.cast_sub (hle_sum q hq)).symm
          rw [hL, hz0, Nat.cast_add, Nat.cast_sum]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hz1; omega
      simp only [partitionScore]; rw [hsum_A]
      zify [hk_le_S, show 1 ≤ P.1.card by omega] at hspec ⊢
      nlinarith
  obtain ⟨P0, hP0⟩ := exists_tight_finPart_of_genericInterDim (S'.card - k') A
  have hle := hscore_le0 P0
  rw [hP0] at hle; omega

end AgreementHypergraphs

/-! ## Section 2: Reduced Intersection Matrix (`RIM_H`), Full Rank over `RatFunc`, & Minor Degree -/

section ReducedIntersectionMatrix

/-- Row index `(j, r)` of the Reduced Intersection Matrix `RIM_H`: `H j` is nonempty and
`r ∈ H j` differs from the minimum element `r₀ = (H j).min' hne`. -/
abbrev RimRow {t n : ℕ} (H : AgreementHypergraph t n) : Type :=
  { jr : Fin n × Fin t // ∃ hne : (H jr.1).Nonempty, jr.2 ∈ H jr.1 ∧ jr.2 ≠ (H jr.1).min' hne }

/-- Canonical root vertex `(H j).min'` for a `RimRow H`. -/
def rimRoot {t n : ℕ} {H : AgreementHypergraph t n} (rw : RimRow H) : Fin t := (H rw.1.1).min' (Classical.choose rw.2)

private theorem rimRow_coord_card {t n : ℕ} (H : AgreementHypergraph t n) (l : Fin n) :
    (Finset.univ.filter fun rw : RimRow H => rw.1.1 = l).card = (H l).card - 1 := by
  classical
  by_cases hne : (H l).Nonempty
  · let r₀ := (H l).min' hne
    let S := (H l).erase r₀
    have hcard : S.card = (H l).card - 1 := by rw [Finset.card_erase_of_mem (Finset.min'_mem (H l) hne)]
    rw [← hcard]; refine Finset.card_bij (fun rw _ => rw.1.2) (fun rw hrw => ?_) ?_ ?_
    · rw [Finset.mem_filter] at hrw
      obtain ⟨hne', hmem, hne_min⟩ := rw.2
      have hlj : rw.1.1 = l := hrw.2
      subst hlj; exact Finset.mem_erase.mpr ⟨hne_min, hmem⟩
    · rintro ⟨⟨j₁, r₁⟩, h₁⟩ hr₁ ⟨⟨j₂, r₂⟩, h₂⟩ hr₂ hreq
      rw [Finset.mem_filter] at hr₁ hr₂; simp only at hr₁ hr₂ hreq
      exact Subtype.ext (Prod.ext (hr₁.2.trans hr₂.2.symm) hreq)
    · intro r hr
      rcases Finset.mem_erase.mp hr with ⟨hrne, hrm⟩
      refine ⟨⟨(l, r), ⟨hne, hrm, hrne⟩⟩, ?_, rfl⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
  · have hemp : H l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hfilt : (Finset.univ.filter fun rw : RimRow H => rw.1.1 = l) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro rw hrw
      rw [Finset.mem_filter] at hrw
      obtain ⟨hne', _, _⟩ := rw.2
      rw [hrw.2] at hne'; exact hne hne'
    rw [hfilt, hemp, Finset.card_empty, Finset.card_empty]

/-- Entries of the Reduced Intersection Matrix `RIM_H(x)` over any commutative ring `R`. -/
def rimMatrix {R : Type*} [CommRing R] {t n : ℕ} (H : AgreementHypergraph t n) (k' : ℕ)
    (x : Fin n → R) : Matrix (RimRow H) (Fin (t - 1) × Fin k') R := fun rw sd =>
    (if sd.1.1 + 1 = rw.1.2.1 then x rw.1.1 ^ sd.2.1 else 0) -
      (if sd.1.1 + 1 = (rimRoot rw).1 then x rw.1.1 ^ sd.2.1 else 0)

/-- Symbolic multivariate polynomial Reduced Intersection Matrix over `MvPolynomial (Fin n) F`. -/
noncomputable def rimPolyMatrix (F : Type*) [Field F] {t n : ℕ} (H : AgreementHypergraph t n)
    (k' : ℕ) : Matrix (RimRow H) (Fin (t - 1) × Fin k') (MvPolynomial (Fin n) F) := rimMatrix H k' MvPolynomial.X

private theorem map_rimPolyMatrix {F R : Type*} [Field F] [CommRing R] (φ : F →+* R)
    {t n : ℕ} (H : AgreementHypergraph t n) (k' : ℕ) (β : Fin n → R) :
    (rimPolyMatrix F H k').map (MvPolynomial.eval₂Hom φ β) = rimMatrix H k' β := by
  ext rw sd; dsimp only [Matrix.map_apply, rimPolyMatrix, rimMatrix]
  rw [map_sub]; simp only [MvPolynomial.coe_eval₂Hom]
  congr 1 <;>
  · split_ifs <;> simp

/-- Evaluate the `(r)`-th polynomial block of `g : Fin (t - 1) × Fin k' → R` at `a : R`, taking
the canonical gauge normalization `g_0 = 0`. -/
def rimBlockEval {R : Type*} [CommRing R] {t k' : ℕ} (g : Fin (t - 1) × Fin k' → R) (r : Fin t) (a : R) : R :=
  if hr : r.1 = 0 then 0 else ∑ d : Fin k', g (⟨r.1 - 1, by omega⟩, d) * a ^ d.1

/-- Action of `rimMatrix H k' x` as coordinatewise differences of block evaluations. -/
theorem rimMatrix_mulVec_apply {R : Type*} [CommRing R] {t n k' : ℕ}
    (H : AgreementHypergraph t n) (x : Fin n → R) (g : Fin (t - 1) × Fin k' → R)
    (rw : RimRow H) :
    (rimMatrix H k' x *ᵥ g) rw = rimBlockEval g rw.1.2 (x rw.1.1) - rimBlockEval g (rimRoot rw) (x rw.1.1) := by
  simp only [Matrix.mulVec, dotProduct, rimMatrix, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have hsum : ∀ r : Fin t, (∑ s : Fin (t - 1), ∑ d : Fin k',
        (if s.1 + 1 = r.1 then x rw.1.1 ^ d.1 else 0) * g (s, d)) = rimBlockEval g r (x rw.1.1) := fun r => by
    by_cases hr0 : r.1 = 0
    · simp only [rimBlockEval, hr0, ↓reduceDIte]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun d _ => by
        have hne : s.1 + 1 ≠ 0 := Nat.succ_ne_zero s.1
        simp only [hne, ↓reduceIte, zero_mul]
    · have hrpos : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0
      let s₀ : Fin (t - 1) := ⟨r.1 - 1, by omega⟩
      simp only [rimBlockEval, hr0, ↓reduceDIte]; rw [Finset.sum_eq_single s₀]
      · refine Finset.sum_congr rfl fun d _ => ?_
        have heq : s₀.1 + 1 = r.1 := by simp [s₀]; omega
        rw [show (if s₀.1 + 1 = r.1 then x rw.1.1 ^ d.1 else 0) = x rw.1.1 ^ d.1 from by split_ifs; rfl]
        dsimp only [s₀]; exact mul_comm _ _
      · intro s _ hne
        exact Finset.sum_eq_zero fun d _ => by
          have hs : s.1 + 1 ≠ r.1 := fun h => hne (Fin.ext (by simp [s₀]; omega))
          simp [hs]
      · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
  rw [hsum rw.1.2, hsum (rimRoot rw)]

/-- If `t` distinct degree-`< k'` codewords realize `H` at evaluation points `α`, then `rimMatrix`
has a nontrivial kernel (`rank < (t - 1) * k'`). -/
theorem rimMatrix_ker_ne_bot_of_realization {F : Type*} [Field F] {t n k' : ℕ}
    (ht : 2 ≤ t) (H : AgreementHypergraph t n) (α : Fin n → F)
    (f : Fin t → Fin k' → F) (hf_inj : Function.Injective f) (y : Fin n → F)
    (hreal : ∀ j : Fin n, ∀ r ∈ H j, (∑ d : Fin k', f r d * α j ^ d.1) = y j) :
    ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' α *ᵥ g = 0 := by
  let g : Fin (t - 1) × Fin k' → F := fun sd => f ⟨sd.1.1 + 1, by omega⟩ sd.2 - f ⟨0, by omega⟩ sd.2
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h10 : (⟨1, by omega⟩ : Fin t) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
    apply h10
    apply hf_inj
    ext d
    have h0 := congrFun hg0 (⟨0, by omega⟩, d)
    simp only [g, Pi.zero_apply, zero_add] at h0; exact sub_eq_zero.mp h0
  refine ⟨g, hg_ne, funext fun rw => ?_⟩
  rw [rimMatrix_mulVec_apply, Pi.zero_apply]
  have heval : ∀ r : Fin t, rimBlockEval g r (α rw.1.1) =
        (∑ d : Fin k', f r d * α rw.1.1 ^ d.1) - (∑ d : Fin k', f ⟨0, by omega⟩ d * α rw.1.1 ^ d.1) := by
    intro r
    by_cases hr0 : r.1 = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr']; simp [rimBlockEval]
    · simp only [rimBlockEval, hr0, ↓reduceDIte, g, sub_mul, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      have hfeq : f ⟨(⟨r.1 - 1, by omega⟩ : Fin (t - 1)).1 + 1, by
          have : r.1 < t := r.isLt; omega⟩ = f r := congrArg f (Fin.ext (by dsimp; omega))
      rw [hfeq]
  rw [heval rw.1.2, heval (rimRoot rw)]
  obtain ⟨hne, hr_mem, _⟩ := rw.2
  have hroot_mem : rimRoot rw ∈ H rw.1.1 := Finset.min'_mem (H rw.1.1) hne
  rw [hreal rw.1.1 rw.1.2 hr_mem, hreal rw.1.1 (rimRoot rw) hroot_mem, sub_self]

private theorem ratFunc_infinite (F : Type*) [Field F] : Infinite (RatFunc F) := by
  refine Infinite.of_injective (fun m : ℕ => algebraMap F[X] (RatFunc F) (Polynomial.X ^ m)) ?_
  intro a b hab
  have hpoly : (Polynomial.X ^ a : F[X]) = Polynomial.X ^ b := IsFractionRing.injective F[X] (RatFunc F) hab
  have hdeg := congrArg Polynomial.natDegree hpoly
  simpa using hdeg

private theorem exists_finset_card_disjoint (K : Type*) [DecidableEq K] [Infinite K] (m : ℕ) (avoid : Finset K) :
    ∃ U : Finset K, Disjoint avoid U ∧ U.card = m := by
  induction m with
  | zero => exact ⟨∅, Finset.disjoint_empty_right avoid, rfl⟩
  | succ m ih =>
      obtain ⟨U, hdisj, hcard⟩ := ih
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (avoid ∪ U)
      have hxA : x ∉ avoid := fun h => hx (Finset.mem_union_left U h)
      have hxU : x ∉ U := fun h => hx (Finset.mem_union_right avoid h)
      refine ⟨insert x U, Finset.disjoint_insert_right.mpr ⟨hxA, hdisj⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hxU, hcard]

/-- **Full Column Rank of `RIM_H` over Infinite Fields (`AGL24` Theorem 2.9):** over any infinite
field `K`, every weakly `k'`-partition-connected hypergraph `H` (`t ≥ 2`) admits an injective
point assignment `β : Fin n → K` such that `ker (rimMatrix H k' β) = ⊥`. -/
theorem rimMatrix_ker_bot_of_weakly_pc_infinite (K : Type*) [Field K] [DecidableEq K] [Infinite K]
    {t n k' : ℕ} (ht : 2 ≤ t) {H : AgreementHypergraph t n}
    (hH : IsWeaklyPartitionConnected k' H) :
    ∃ β : Fin n → K, Function.Injective β ∧ ∀ g : Fin (t - 1) × Fin k' → K, rimMatrix H k' β *ᵥ g = 0 → g = 0 := by
  classical
  let S' := (Finset.univ : Finset (Fin n)).filter fun j => 2 ≤ (H j).card
  let eS : Fin S'.card ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  let A : Fin t → Finset (Fin S'.card) := fun r => Finset.univ.filter fun u => r ∉ H (eS u).1
  obtain ⟨hk_le_S, hA_card, hdim0⟩ := weakly_pc_implies_genericInterDim_zero ht hH
  dsimp only [S', eS, A] at hk_le_S hA_card hdim0 ⊢; change k' ≤ S'.card at hk_le_S
  change ∀ r : Fin t, (A r).card ≤ S'.card - k' at hA_card; change genericInterDim (S'.card - k') A = 0 at hdim0
  let k := S'.card - k'
  have hkk' : k' = S'.card - k := by omega
  have hex_full_inj : ∀ αS : Fin S'.card → K, Function.Injective αS →
      ∃ β : Fin n → K, Function.Injective β ∧ ∀ u : Fin S'.card, β (eS u).1 = αS u := by
    intro αS hαS
    let used := (Finset.univ : Finset (Fin S'.card)).image αS
    let rest := (Finset.univ : Finset (Fin n)) \ S'
    obtain ⟨U, hUdisj, hUcard⟩ := exists_finset_card_disjoint K rest.card used
    let er : Fin rest.card ≃ rest := (Fintype.equivFinOfCardEq (Fintype.card_coe rest)).symm
    let eU : Fin rest.card ≃ U := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hUcard])).symm
    let β : Fin n → K := fun j => if hj : j ∈ S' then αS (eS.symm ⟨j, hj⟩)
      else (eU (er.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)).1
    refine ⟨β, fun a b hab => ?_, fun u => ?_⟩
    · by_cases ha : a ∈ S' <;> by_cases hb : b ∈ S'
      · simp only [β, ha, hb, ↓reduceDIte] at hab
        have heq := eS.symm.injective (hαS hab)
        exact congrArg Subtype.val heq
      · simp only [β, ha, hb, ↓reduceDIte] at hab
        have hmem_used : αS (eS.symm ⟨a, ha⟩) ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hmem_U := (eU (er.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩)).2
        rw [hab] at hmem_used; exact absurd hmem_used (Finset.disjoint_right.mp hUdisj hmem_U)
      · simp only [β, ha, hb, ↓reduceDIte] at hab
        have hmem_used : αS (eS.symm ⟨b, hb⟩) ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hmem_U := (eU (er.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩)).2
        rw [← hab] at hmem_used; exact absurd hmem_used (Finset.disjoint_right.mp hUdisj hmem_U)
      · simp only [β, ha, hb, ↓reduceDIte] at hab
        have heq := er.symm.injective (eU.injective (Subtype.ext hab))
        exact congrArg Subtype.val heq
    · simp only [β, (eS u).2, ↓reduceDIte]
      congr 1; exact eS.symm_apply_apply u
  have hg_from_S : ∀ (β : Fin n → K) (hβ : Function.Injective β) (g : Fin (t - 1) × Fin k' → K),
      (∀ s : Fin (t - 1), ∀ u : Fin S'.card, (∑ d : Fin k', g (s, d) * β (eS u).1 ^ d.1) = 0) → g = 0 := by
    intro β hβ g hz; ext ⟨s, d⟩
    by_cases hk0 : k' = 0
    · subst hk0; exact Fin.elim0 d
    · let p : K[X] := ∑ d' : Fin k', Polynomial.C (g (s, d')) * Polynomial.X ^ d'.1
      have hp_deg : p.natDegree < k' :=
        natDegree_finset_sum_lt_of_lt Finset.univ _ (Nat.pos_of_ne_zero hk0) fun d' _ =>
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) d'.isLt
      have hp_zero : p = 0 := by
        by_contra hne
        let img := S'.image β
        have himg_sub : img ⊆ p.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
          let u := eS.symm ⟨j, hj⟩
          have hj_eq : (eS u).1 = j := congrArg Subtype.val (eS.apply_symm_apply ⟨j, hj⟩)
          have hzu := hz s u
          rw [hj_eq] at hzu
          have hev : p.eval (β j) = ∑ d' : Fin k', g (s, d') * β j ^ d'.1 := by
            dsimp only [p]; rw [Polynomial.eval_finsetSum]
            refine Finset.sum_congr rfl fun d' _ => ?_
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          exact hev.trans hzu
        have hcard := calc k'
            ≤ S'.card := hk_le_S
          _ = img.card := (Finset.card_image_of_injective _ hβ).symm
          _ ≤ p.roots.toFinset.card := Finset.card_le_card himg_sub
          _ ≤ p.roots.card := Multiset.toFinset_card_le _
          _ ≤ p.natDegree := Polynomial.card_roots' p
        omega
      have hc := congrArg (fun q : K[X] => q.coeff d.1) hp_zero
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single d] at hc
      · simpa using hc
      · intro d' _ hne; simp [show d.1 ≠ d'.1 from fun h => hne (Fin.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ d) hnot
  have hS_ne : ∀ u : Fin S'.card, (H (eS u).1).Nonempty := fun u =>
    Finset.card_pos.mp (by have := (Finset.mem_filter.mp (eS u).2).2; omega)
  have hy_agree : ∀ (β : Fin n → K) (g : Fin (t - 1) × Fin k' → K), rimMatrix H k' β *ᵥ g = 0 →
      ∀ u : Fin S'.card, ∀ r ∈ H (eS u).1, rimBlockEval g r (β (eS u).1) =
          rimBlockEval g ((H (eS u).1).min' (hS_ne u)) (β (eS u).1) := by
    intro β g hmul u r hr
    let r₀ := (H (eS u).1).min' (hS_ne u)
    by_cases hrr₀ : r = r₀
    · rw [hrr₀]
    · let rw : RimRow H := ⟨((eS u).1, r), ⟨hS_ne u, hr, hrr₀⟩⟩
      have h0 := congrFun hmul rw
      rw [rimMatrix_mulVec_apply, Pi.zero_apply, sub_eq_zero] at h0; exact h0
  by_cases hkpos : 1 ≤ k
  · obtain ⟨αS, hαS_inj, _, hαS_MDS⟩ := exists_vandermonde_isGZP_and_isMDSOrder_infinite K (by omega : 1 ≤ t) hkpos
        (by omega : k ≤ S'.card)
    obtain ⟨β, hβ_inj, hβ_eq⟩ := hex_full_inj αS hαS_inj
    refine ⟨β, hβ_inj, fun g hmul => ?_⟩
    let G := vandermondeRect k αS * Matrix.diagonal (lagrangeWeight αS)
    have hGMDS : IsMDSMatrix G := by
      refine ⟨by omega, fun emb => ?_⟩
      have hsub : G.submatrix id emb = (vandermondeRect k αS).submatrix id emb *
            Matrix.diagonal (fun q => lagrangeWeight αS (emb q)) := by
        ext i q; simp [G, Matrix.mul_diagonal]
      rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero ((isMDSMatrix_vandermondeRect_of_injective (by omega) hαS_inj).2 emb)
        (Finset.prod_ne_zero_iff.mpr fun q _ => lagrangeWeight_ne_zero hαS_inj (emb q))
    have hGMDS_ord : IsMDSOrder t G :=
      (isMDSOrder_mul_diagonal_right (lagrangeWeight αS) (lagrangeWeight_ne_zero hαS_inj)).mpr
        hαS_MDS
    have hdual_eq : rsEvalCode k' αS = dualCode G := rsEvalCode_eq_dualCode_vandermonde_diagonal hk_le_S hαS_inj
    let yS : Fin S'.card → K := fun u => rimBlockEval g ((H (eS u).1).min' (hS_ne u)) (αS u)
    let v : Fin t → Fin S'.card → K := fun r u => yS u - rimBlockEval g r (αS u)
    have hv_supp : ∀ r : Fin t, ∀ u : Fin S'.card, v r u ≠ 0 → u ∈ A r := fun r u hne => by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ u, fun hrH => hne ?_⟩
      have hag := hy_agree β g hmul u r hrH
      rw [hβ_eq u] at hag; simp [v, yS, hag]
    have hblock_in_rs : ∀ r : Fin t, (fun u => rimBlockEval g r (αS u)) ∈ rsEvalCode k' αS := by
      intro r; rw [mem_rsEvalCode_iff]
      by_cases hr0 : r.1 = 0
      · refine ⟨0, ?_, fun u => by simp [rimBlockEval, hr0]⟩
        by_cases hk0 : k' = 0
        · exact Or.inl ⟨hk0, rfl⟩
        · exact Or.inr ⟨Nat.pos_of_ne_zero hk0, by simp [Nat.pos_of_ne_zero hk0]⟩
      · let s : Fin (t - 1) := ⟨r.1 - 1, by omega⟩
        let p : K[X] := ∑ d : Fin k', Polynomial.C (g (s, d)) * Polynomial.X ^ d.1
        refine ⟨p, ?_, fun u => ?_⟩
        · by_cases hk0 : k' = 0
          · subst hk0; exact Or.inl ⟨rfl, by simp [p]⟩
          · refine Or.inr ⟨Nat.pos_of_ne_zero hk0, ?_⟩
            exact natDegree_finset_sum_lt_of_lt Finset.univ _ (Nat.pos_of_ne_zero hk0) fun d _ =>
              lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) d.isLt
        · simp only [rimBlockEval, hr0, ↓reduceDIte, p, Polynomial.eval_finsetSum,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rfl
    have hGv : ∀ r : Fin t, G *ᵥ v r = G *ᵥ yS := fun r => by
      have hdual : (fun u => rimBlockEval g r (αS u)) ∈ dualCode G := by rw [← hdual_eq]; exact hblock_in_rs r
      have hker : G *ᵥ (fun u => rimBlockEval g r (αS u)) = 0 := LinearMap.mem_ker.mp hdual
      change G *ᵥ (yS - fun u => rimBlockEval g r (αS u)) = G *ᵥ yS; rw [Matrix.mulVec_sub, hker, sub_zero]
    have hs_mem : G *ᵥ yS ∈ ⨅ r : Fin t, colSpan G (A r) := by
      rw [Submodule.mem_iInf]; intro r
      rw [mem_colSpan_iff_exists_mulVec]; exact ⟨v r, hv_supp r, hGv r⟩
    have hs_zero : G *ᵥ yS = 0 := by
      have hbot := (isMDSOrder_iff_null_intersection (by omega : k ≤ S'.card) hGMDS).mp
        hGMDS_ord A hA_card hdim0
      rw [hbot] at hs_mem; exact (Submodule.mem_bot K).mp hs_mem
    have hvanish : ∀ (r : Fin t) (w : Fin S'.card → K),
        w ∈ rsEvalCode k' αS → (∀ u, u ∉ A r → w u = 0) → w = 0 := fun r w hwin hwu0 => by
      rw [mem_rsEvalCode_iff] at hwin
      rcases hwin with ⟨p, hp, hpe⟩
      by_cases hk0 : k' = 0
      · have hp0 : p = 0 := by rcases hp with ⟨_, rfl⟩ | ⟨hpos, _⟩ <;> [rfl; omega]
        ext u; simp [hpe u, hp0]
      · have hp_deg : p.natDegree < k' := by rcases hp with ⟨h0, _⟩ | ⟨_, hd⟩ <;> [omega; exact hd]
        have hpz : p = 0 := by
          by_contra hpne
          have hsub_roots : ((Finset.univ : Finset (Fin S'.card)) \ A r).image αS ⊆
              p.roots.toFinset := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr (by
              rw [Polynomial.IsRoot, ← hpe u]; exact hwu0 u (Finset.mem_sdiff.mp hu).2))
          have hc1 : (Finset.univ \ A r).card ≥ k' := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            have := hA_card r; omega
          have hc2 := calc k'
              ≤ (Finset.univ \ A r).card := hc1
            _ = (((Finset.univ : Finset (Fin S'.card)) \ A r).image αS).card :=
                (Finset.card_image_of_injective _ hαS_inj).symm
            _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub_roots
            _ ≤ p.roots.card := Multiset.toFinset_card_le _
            _ ≤ p.natDegree := Polynomial.card_roots' _
          omega
        ext u; simp [hpe u, hpz]
    have hy_eq0 : yS = 0 := hvanish ⟨0, by omega⟩ yS (by rw [hdual_eq]; exact hs_zero) fun u hu => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      have hag := hy_agree β g hmul u ⟨0, by omega⟩ hu
      rw [hβ_eq u, show rimBlockEval g ⟨0, by omega⟩ (αS u) = 0 from by simp [rimBlockEval]] at hag
      exact hag.symm
    have hvr0 : ∀ r : Fin t, v r = 0 := fun r =>
      hvanish r (v r) (by rw [hdual_eq]; change G *ᵥ v r = 0; exact (hGv r).trans hs_zero) fun u hu => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
        have hag := hy_agree β g hmul u r hu
        rw [hβ_eq u] at hag; simp [v, yS, hag]
    refine hg_from_S β hβ_inj g fun s u => ?_
    have hvs := congrFun (hvr0 ⟨s.1 + 1, by omega⟩) u
    have hyu : yS u = 0 := congrFun hy_eq0 u
    simp only [v, hyu, zero_sub, neg_eq_zero, Pi.zero_apply] at hvs; rw [hβ_eq u]
    dsimp only [rimBlockEval] at hvs; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] at hvs
    convert hvs using 2 with d _
    have hseq : (⟨s.1 + 1 - 1, by omega⟩ : Fin (t - 1)) = s := Fin.ext (by simp)
    rw [hseq, mul_comm]
  · have hk0 : k = 0 := by omega
    have hSk' : S'.card = k' := by omega
    obtain ⟨U, _, hUcard⟩ := exists_finset_card_disjoint K S'.card ∅
    let eU : Fin S'.card ≃ U := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hUcard])).symm
    let αS : Fin S'.card → K := fun u => (eU u).1
    have hαS_inj : Function.Injective αS := fun a b h => eU.injective (Subtype.ext h)
    obtain ⟨β, hβ_inj, hβ_eq⟩ := hex_full_inj αS hαS_inj
    refine ⟨β, hβ_inj, fun g hmul => ?_⟩
    have hall_in : ∀ r : Fin t, ∀ u : Fin S'.card, r ∈ H (eS u).1 := fun r u => by
      by_contra hnr
      have huA : u ∈ A r := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnr⟩
      have hc := Finset.card_pos.mpr ⟨u, huA⟩
      have hle := hA_card r
      omega
    refine hg_from_S β hβ_inj g fun s u => ?_
    have h1 := hy_agree β g hmul u ⟨s.1 + 1, by omega⟩ (hall_in ⟨s.1 + 1, by omega⟩ u)
    have h0 := hy_agree β g hmul u ⟨0, by omega⟩ (hall_in ⟨0, by omega⟩ u)
    have heq := h1.trans h0.symm
    rw [show rimBlockEval g ⟨0, by omega⟩ (β (eS u).1) = 0 from by simp [rimBlockEval]] at heq
    dsimp only [rimBlockEval] at heq; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] at heq
    convert heq using 2 with d _
    have hseq : (⟨s.1 + 1 - 1, by omega⟩ : Fin (t - 1)) = s := Fin.ext (by simp)
    rw [hseq, mul_comm]

private theorem exists_linearIndep_row_submatrix_aux {K R C : Type*} [Field K]
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {A : Matrix R C K} (hspan : Submodule.span K (Set.range A.row) = ⊤) :
    ∀ (m : ℕ), m ≤ Fintype.card C → ∃ f : Fin m → R, LinearIndependent K (fun i : Fin m => A.row (f i)) := by
  intro m hm
  induction m with
  | zero => refine ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
      obtain ⟨f, hf⟩ := ih (by omega)
      have hex_not : ∃ r : R, A.row r ∉ Submodule.span K (Set.range fun i : Fin m => A.row (f i)) := by
        by_contra hnone; push Not at hnone
        have htop_le : (⊤ : Submodule K (C → K)) ≤ Submodule.span K (Set.range fun i : Fin m => A.row (f i)) := by
          rw [← hspan, Submodule.span_le]; rintro _ ⟨r, rfl⟩
          exact hnone r
        have hfr1 : Fintype.card C ≤ m := by
          calc Fintype.card C
              = Module.finrank K (⊤ : Submodule K (C → K)) := by
                  rw [finrank_top, Module.finrank_fintype_fun_eq_card K]
            _ ≤ Module.finrank K (Submodule.span K (Set.range fun i : Fin m => A.row (f i))) :=
                Submodule.finrank_mono htop_le
            _ = Fintype.card (Fin m) := finrank_span_eq_card hf
            _ = m := Fintype.card_fin m
        omega
      obtain ⟨r, hr⟩ := hex_not
      refine ⟨Fin.snoc f r, ?_⟩
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : (∑ i : Fin m, c i.castSucc • A.row (f i)) + c (Fin.last m) • A.row r = 0 := by
        simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hc
      have hlast0 : c (Fin.last m) = 0 := by
        by_contra hnz
        have hmem : A.row r ∈ Submodule.span K (Set.range fun i : Fin m => A.row (f i)) := by
          have heq : c (Fin.last m) • A.row r = - ∑ i : Fin m, c i.castSucc • A.row (f i) :=
            eq_neg_of_add_eq_zero_right hc'
          have h1 : A.row r = (-(c (Fin.last m))⁻¹) • ∑ i : Fin m, c i.castSucc • A.row (f i) := by
            calc A.row r
                = (c (Fin.last m))⁻¹ • (c (Fin.last m) • A.row r) := (inv_smul_smul₀ hnz (A.row r)).symm
              _ = (c (Fin.last m))⁻¹ • (- ∑ i : Fin m, c i.castSucc • A.row (f i)) := congrArg _ heq
              _ = (-(c (Fin.last m))⁻¹) • ∑ i : Fin m, c i.castSucc • A.row (f i) := by rw [smul_neg, neg_smul]
          rw [h1]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        exact hr hmem
      rw [hlast0, zero_smul, add_zero] at hc'
      have hprev := (Fintype.linearIndependent_iff.mp hf) (fun i => c i.castSucc) hc'
      intro i; refine Fin.lastCases hlast0 (fun j => hprev j) i

/-- Full column rank over a field `K` (`∀ v, A *ᵥ v = 0 → v = 0`) yields a square `C × C`
row-submatrix with nonzero determinant. -/
theorem exists_nonsingular_submatrix_of_ker_bot {K R C : Type*} [Field K]
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {A : Matrix R C K} (hker : ∀ v : C → K, A *ᵥ v = 0 → v = 0) :
    ∃ rowSel : C → R, Function.Injective rowSel ∧ (A.submatrix rowSel id).det ≠ 0 := by
  have hker_lin : LinearMap.ker A.mulVecLin = ⊥ := Matrix.ker_mulVecLin_eq_bot_iff.mpr hker
  have hrank : A.rank = Fintype.card C := by
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hker_lin, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card K] at hr; exact hr
  have hspan : Submodule.span K (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fintype_fun_eq_card K]
  obtain ⟨f, hf_li⟩ := exists_linearIndep_row_submatrix_aux hspan (Fintype.card C) le_rfl
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let rowSel : C → R := fun c => f (eC c)
  have hrow_li : LinearIndependent K (A.submatrix rowSel id).row := by
    have hcomp := hf_li.comp eC eC.injective
    have hrow_eq : (A.submatrix rowSel id).row = (fun i => A.row (f i)) ∘ eC := by ext c j; rfl
    rw [hrow_eq]; exact hcomp
  have hinj : Function.Injective rowSel := fun a b hab => by
    let vab : C → K := Pi.single a (1 : K) - Pi.single b (1 : K)
    have h0 : ∑ i : C, vab i • (A.submatrix rowSel id).row i = 0 := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vab, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.row, Matrix.submatrix_apply, hab, sub_self, Pi.zero_apply]
    have heq := (Fintype.linearIndependent_iff.mp hrow_li vab h0) a
    by_contra hne
    simp [vab, Ne.symm hne] at heq
  refine ⟨rowSel, hinj, ?_⟩
  let B : Matrix C C K := A.submatrix rowSel id
  have hvec_inj : Function.Injective B.vecMul := Matrix.vecMul_injective_iff.mpr hrow_li
  have hBT_ker : LinearMap.ker Bᵀ.mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]; intro v hv
    apply hvec_inj
    change v ᵥ* B = (0 : C → K) ᵥ* B; rw [← Matrix.mulVec_transpose, hv, Matrix.zero_vecMul]
  have hinjBT : Function.Injective Bᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hBT_ker
  have hbij : Function.Bijective Bᵀ.mulVecLin :=
    ⟨hinjBT, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinjBT⟩
  let equivBT := LinearEquiv.ofBijective Bᵀ.mulVecLin hbij
  let W : Matrix C C K := Matrix.of fun i j => (equivBT.symm (Pi.single j (1 : K))) i
  have hmul : Bᵀ * W = 1 := by
    ext i j
    have hcol : (Bᵀ * W) i j = (Bᵀ.mulVecLin (equivBT.symm (Pi.single j (1 : K)))) i := by
      simp only [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, W, Matrix.of_apply]
    have hinv : (Bᵀ.mulVecLin (equivBT.symm (Pi.single j (1 : K)))) i = (Pi.single j (1 : K) : C → K) i :=
      congrFun (equivBT.apply_symm_apply (Pi.single j (1 : K))) i
    rw [hcol, hinv]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, Pi.single_eq_of_ne hij]
  have hdet_mul := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at hdet_mul; exact left_ne_zero_of_mul_eq_one hdet_mul

/-- **Symbolic `RIM_H` Nonsingular Minor Existence (`AGL24` Theorem 2.9):** for any field `F`
and weakly `k'`-partition-connected hypergraph `H` (`t ≥ 2`), there exists an injective row
selection `rowSel : Fin (t - 1) × Fin k' → RimRow H` whose determinant in `MvPolynomial (Fin n) F`
is nonzero. -/
theorem rimPolyMatrix_exists_nonsingular_submatrix (F : Type*) [Field F] {t n k' : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected k' H) :
    ∃ rowSel : Fin (t - 1) × Fin k' → RimRow H,
      Function.Injective rowSel ∧ ((rimPolyMatrix F H k').submatrix rowSel id).det ≠ 0 := by
  classical
  have : Infinite (RatFunc F) := ratFunc_infinite F
  obtain ⟨β, _, hker⟩ := rimMatrix_ker_bot_of_weakly_pc_infinite (RatFunc F) ht hH
  obtain ⟨rowSel, hinj, hdet_ne⟩ := exists_nonsingular_submatrix_of_ker_bot hker
  refine ⟨rowSel, hinj, fun hzero => hdet_ne ?_⟩
  let φ : MvPolynomial (Fin n) F →+* RatFunc F := MvPolynomial.eval₂Hom RatFunc.C β
  have hmap : φ.mapMatrix ((rimPolyMatrix F H k').submatrix rowSel id) = (rimMatrix H k' β).submatrix rowSel id := by
    ext a b
    have h1 := congrFun (congrFun (map_rimPolyMatrix RatFunc.C H k' β) (rowSel a)) b
    simpa [φ] using h1
  rw [← hmap, ← RingHom.map_det φ, hzero, map_zero]

/-- Degree bound per variable on any `((t - 1) * k') × ((t - 1) * k')` minor of `rimPolyMatrix`:
every coordinate `l : Fin n` has `degreeOf l ≤ ((H l).card - 1) * (k' - 1) ≤ (t - 1) * k'`. -/
theorem rimSubmatrix_det_degreeOf_le (F : Type*) [Field F] {t n k' : ℕ}
    {H : AgreementHypergraph t n} (rowSel : Fin (t - 1) × Fin k' → RimRow H)
    (hinj : Function.Injective rowSel) (l : Fin n) :
    ((rimPolyMatrix F H k').submatrix rowSel id).det.degreeOf l ≤ ((H l).card - 1) * (k' - 1) := by
  classical
  let A := (rimPolyMatrix F H k').submatrix rowSel id
  rw [Matrix.det_apply]; refine (MvPolynomial.degreeOf_sum_le l _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le l _ _).trans ?_)
  have hterm : ∀ sd : Fin (t - 1) × Fin k',
      (A (σ sd) sd).degreeOf l ≤ if (rowSel (σ sd)).1.1 = l then k' - 1 else 0 := fun sd => by
    let rw := rowSel (σ sd)
    have hbranch : ∀ P : Prop, ∀ [Decidable P],
        (if P then (MvPolynomial.X rw.1.1 : MvPolynomial (Fin n) F) ^ sd.2.1 else 0).degreeOf l ≤
          if rw.1.1 = l then k' - 1 else 0 := fun P _ => by
      by_cases hP : P
      · simp only [hP, ↓reduceIte]
        by_cases hjl : rw.1.1 = l
        · simp only [hjl, ↓reduceIte]
          exact (MvPolynomial.degreeOf_pow_le l _ _).trans (by rw [MvPolynomial.degreeOf_X_self, mul_one]; omega)
        · simp only [hjl, ↓reduceIte]
          exact (MvPolynomial.degreeOf_pow_le l _ _).trans (by
            rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hjl), mul_zero])
      · simp only [hP, ↓reduceIte, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
    dsimp only [A, Matrix.submatrix_apply, id_eq, rimPolyMatrix, rimMatrix]
    exact (MvPolynomial.degreeOf_sub_le l _ _).trans
      (max_le (hbranch (sd.1.1 + 1 = (rowSel (σ sd)).1.2.1))
        (hbranch (sd.1.1 + 1 = (rimRoot (rowSel (σ sd))).1)))
  calc ∑ sd : Fin (t - 1) × Fin k', (A (σ sd) sd).degreeOf l
      ≤ ∑ sd : Fin (t - 1) × Fin k', (if (rowSel (σ sd)).1.1 = l then k' - 1 else 0) :=
          Finset.sum_le_sum fun sd _ => hterm sd
    _ = ∑ sd : Fin (t - 1) × Fin k', (if (rowSel sd).1.1 = l then k' - 1 else 0) :=
          Equiv.sum_comp σ (fun sd => if (rowSel sd).1.1 = l then k' - 1 else 0)
    _ = ∑ sd : Fin (t - 1) × Fin k', (if (rowSel sd).1.1 = l then 1 else 0) * (k' - 1) :=
          Finset.sum_congr rfl fun sd _ => by split_ifs <;> simp
    _ = (Finset.univ.filter fun sd : Fin (t - 1) × Fin k' => (rowSel sd).1.1 = l).card * (k' - 1) := by
          rw [← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]
    _ ≤ (Finset.univ.filter fun rw : RimRow H => rw.1.1 = l).card * (k' - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          have him : (Finset.univ.filter fun sd : Fin (t - 1) × Fin k' => (rowSel sd).1.1 = l).image
              rowSel ⊆ Finset.univ.filter fun rw : RimRow H => rw.1.1 = l := by
            intro rw hrw
            rcases Finset.mem_image.mp hrw with ⟨sd, hsd, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsd).2⟩
          rw [← Finset.card_image_of_injective _ hinj]; exact Finset.card_le_card him
    _ = ((H l).card - 1) * (k' - 1) := by rw [rimRow_coord_card H l]

end ReducedIntersectionMatrix

/-! ## Section 3: Partial Evaluation, Online Matrix Sequence (`GetMatrixSequence`), `GZ23` & `AGL24` -/

section PartialEvaluationAndCounting

open MvPolynomial

/-- Partial evaluation of `P : MvPolynomial (Fin n) F` substituting `X i ↦ α i` on coordinates
`i.1 < m` while leaving `X i` symbolic for `m ≤ i.1`. -/
noncomputable def partialEval {F : Type*} [CommRing F] {n : ℕ} (m : ℕ) (α : Fin n → F) :
    MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F := MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin n =>
    if i.1 < m then MvPolynomial.C (α i) else MvPolynomial.X i

/-- Single-coordinate substitution `X c ↦ C x` on `MvPolynomial (Fin n) F`. -/
noncomputable def substituteCoord {F : Type*} [CommRing F] {n : ℕ} (c : Fin n) (x : F) :
    MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F := MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin n =>
    if i = c then MvPolynomial.C x else MvPolynomial.X i

private theorem partialEval_zero {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) (P : MvPolynomial (Fin n) F) :
    partialEval 0 α P = P := by
  have hid : partialEval 0 α = RingHom.id (MvPolynomial (Fin n) F) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [partialEval]) fun i => ?_
    simp [partialEval]
  exact DFunLike.congr_fun hid P

private theorem partialEval_ge_eq_C_eval {F : Type*} [CommRing F] {n m : ℕ} (hm : n ≤ m)
    (α : Fin n → F) (P : MvPolynomial (Fin n) F) :
    partialEval m α P = MvPolynomial.C (MvPolynomial.eval α P) := by
  have heq : partialEval m α = (MvPolynomial.C : F →+* MvPolynomial (Fin n) F).comp (MvPolynomial.eval α) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [partialEval]) fun i => ?_
    have hi : i.1 < m := lt_of_lt_of_le i.isLt hm
    simp [partialEval, hi]
  exact DFunLike.congr_fun heq P

private theorem partialEval_congr {F : Type*} [CommRing F] {n m : ℕ} {α β : Fin n → F}
    (h : ∀ i : Fin n, i.1 < m → α i = β i) (P : MvPolynomial (Fin n) F) :
    partialEval m α P = partialEval m β P := by
  have heq : partialEval m α = partialEval m β := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [partialEval]) fun i => ?_
    simp only [partialEval, MvPolynomial.eval₂Hom_X']; split_ifs with him
    · rw [h i him]
    · rfl
  exact DFunLike.congr_fun heq P

private theorem partialEval_succ_eq {F : Type*} [CommRing F] {n : ℕ} (c : Fin n)
    (α : Fin n → F) (P : MvPolynomial (Fin n) F) :
    partialEval (c.1 + 1) α P = substituteCoord c (α c) (partialEval c.1 α P) := by
  have heq : partialEval (c.1 + 1) α = (substituteCoord c (α c)).comp (partialEval c.1 α) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [partialEval, substituteCoord]) fun i => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, partialEval, substituteCoord, MvPolynomial.eval₂Hom_X']
    by_cases hlt : i.1 < c.1
    · have hlt1 : i.1 < c.1 + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heqc : i = c
      · subst heqc
        have hlt1 : i.1 < i.1 + 1 := Nat.lt_succ_self _
        simp [hlt1]
      · have hne_val : i.1 ≠ c.1 := fun hv => heqc (Fin.ext hv)
        have hlt1 : ¬ i.1 < c.1 + 1 := by omega
        simp [hlt, hlt1, heqc]
  exact DFunLike.congr_fun heq P

private theorem partialEval_ne_zero_of_succ_ne_zero {F : Type*} [CommRing F] {n m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (α : Fin n → F) {P : MvPolynomial (Fin n) F}
    (hne : partialEval m₂ α P ≠ 0) : partialEval m₁ α P ≠ 0 := by
  intro h0
  let φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F := MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin n =>
      if i.1 < m₂ then MvPolynomial.C (α i) else MvPolynomial.X i
  have hcomp : partialEval m₂ α = φ.comp (partialEval m₁ α) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [partialEval, φ]) fun i => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, partialEval, φ, MvPolynomial.eval₂Hom_X']
    by_cases h1 : i.1 < m₁
    · have h2 : i.1 < m₂ := lt_of_lt_of_le h1 hle
      simp [h1, h2]
    · simp [h1]
  have h20 : partialEval m₂ α P = 0 := by rw [hcomp]; simp [h0]
  exact hne h20

private theorem partialEval_rename_swap {F : Type*} [CommRing F] {n : ℕ} {i b : Fin n} (m : ℕ)
    (him : m ≤ i.1) (hbm : m ≤ b.1) (α : Fin n → F) (P : MvPolynomial (Fin n) F) :
    partialEval m α (MvPolynomial.rename (Equiv.swap i b) P) =
      MvPolynomial.rename (Equiv.swap i b) (partialEval m α P) := by
  have heq : (partialEval m α).comp (MvPolynomial.rename (Equiv.swap i b)).toRingHom =
      (MvPolynomial.rename (Equiv.swap i b)).toRingHom.comp (partialEval m α) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [partialEval]) fun j => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_X, partialEval, MvPolynomial.eval₂Hom_X']
    by_cases hj : j = i
    · subst hj
      have h1 : ¬ j.1 < m := by omega
      have h2 : ¬ b.1 < m := by omega
      simp only [h1, h2, ↓reduceIte, MvPolynomial.rename_X, Equiv.swap_apply_left]
    · by_cases hjb : j = b
      · subst hjb
        have h1 : ¬ i.1 < m := by omega
        have h2 : ¬ j.1 < m := by omega
        simp only [h1, h2, ↓reduceIte, MvPolynomial.rename_X, Equiv.swap_apply_right]
      · have hsw : Equiv.swap i b j = j := Equiv.swap_apply_of_ne_of_ne hj hjb
        rw [hsw]
        split_ifs <;> simp [hsw]
  exact DFunLike.congr_fun heq P

private theorem mvpoly_eq_sum_monomial {F : Type*} [CommRing F] [DecidableEq F] {σ : Type*}
    [DecidableEq σ] (P : MvPolynomial σ F) :
    P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := by
  ext d; rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ P.support
  · simp [Finset.sum_ite_eq', hd]
  · simp [Finset.sum_ite_eq', hd, MvPolynomial.notMem_support_iff.mp hd]

private theorem degreeOf_eval₂Hom_C_le {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (f : σ → MvPolynomial σ F) (c : σ)
    (hf : ∀ j : σ, (f j).degreeOf c ≤ if j = c then 1 else 0) (P : MvPolynomial σ F) :
    (MvPolynomial.eval₂Hom MvPolynomial.C f P).degreeOf c ≤ P.degreeOf c := by
  classical
  conv_lhs => rw [mvpoly_eq_sum_monomial P]
  rw [map_sum]; refine (MvPolynomial.degreeOf_sum_le c _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le c _ _).trans ?_
  calc ∑ j ∈ m.support, ((MvPolynomial.eval₂Hom MvPolynomial.C f (MvPolynomial.X j ^ m j)).degreeOf c)
      = ∑ j ∈ m.support, ((f j ^ m j).degreeOf c) := Finset.sum_congr rfl fun j _ => by simp
    _ ≤ ∑ j ∈ m.support, m j * (f j).degreeOf c := Finset.sum_le_sum fun j _ => MvPolynomial.degreeOf_pow_le c _ _
    _ ≤ ∑ j ∈ m.support, (if j = c then m c else 0) := Finset.sum_le_sum fun j _ => by
            by_cases hjc : j = c
            · subst hjc
              have hfj : (f j).degreeOf j ≤ 1 := by simpa using hf j
              simpa using Nat.mul_le_mul_left (m j) hfj
            · have hfj := hf j; simp [hjc] at hfj
              simp [hjc, hfj]
    _ ≤ m c := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> omega
    _ ≤ P.degreeOf c := MvPolynomial.monomial_le_degreeOf c hm

private theorem partialEval_degreeOf_le {F : Type*} [Field F] {n : ℕ} (m : ℕ) (α : Fin n → F)
    (c : Fin n) (P : MvPolynomial (Fin n) F) :
    (partialEval m α P).degreeOf c ≤ P.degreeOf c := by
  refine degreeOf_eval₂Hom_C_le _ c (fun j => ?_) P
  by_cases hj : j.1 < m
  · simp [hj, MvPolynomial.degreeOf_C]
  · simp only [hj, ↓reduceIte]
    by_cases hjc : j = c
    · subst hjc; simp [MvPolynomial.degreeOf_X_self]
    · simp [MvPolynomial.degreeOf_X_of_ne (Ne.symm hjc), hjc]

private theorem substituteCoord_eq_self_of_degreeOf_zero {F : Type*} [Field F] {n : ℕ} (c : Fin n)
    (x : F) {Q : MvPolynomial (Fin n) F} (h0 : Q.degreeOf c = 0) :
    substituteCoord c x Q = Q := by
  classical
  conv_lhs => rw [mvpoly_eq_sum_monomial Q]
  conv_rhs => rw [mvpoly_eq_sum_monomial Q]
  rw [map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]; congr 1
  · simp [substituteCoord]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hmc : m c = 0 := by have := MvPolynomial.monomial_le_degreeOf c hm; omega
    have hne : j ≠ c := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj hmc
    simp [substituteCoord, hne]

private def toOptionEquiv {n : ℕ} (c : Fin n) : Fin n ≃ Option {i : Fin n // i ≠ c} where
  toFun := fun i => if h : i = c then none else some ⟨i, h⟩
  invFun := fun o => o.elim c Subtype.val
  left_inv := fun i => by
    dsimp only; split_ifs with h
    · exact h.symm
    · rfl
  right_inv := fun o => by
    cases o with
    | none => simp
    | some j =>
        dsimp only [Option.elim]
        have hj : j.1 ≠ c := j.2
        simp [hj]

private theorem degreeOf_toOptionEquiv_none {F : Type*} [CommRing F] {n : ℕ} (c : Fin n)
    (Q : MvPolynomial (Fin n) F) :
    (MvPolynomial.rename (toOptionEquiv c) Q).degreeOf none = Q.degreeOf c := by
  classical
  rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_rename_of_injective (toOptionEquiv c).injective,
    show (none : Option {i : Fin n // i ≠ c}) = toOptionEquiv c c from by simp [toOptionEquiv],
    Multiset.count_map_eq_count' _ _ (toOptionEquiv c).injective, ← MvPolynomial.degreeOf_def]

private theorem card_filter_substituteCoord_eq_zero_le {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (S : Finset F) (c : Fin n) {Q : MvPolynomial (Fin n) F} (hQ : Q ≠ 0) :
    (S.filter fun x => substituteCoord c x Q = 0).card ≤ Q.degreeOf c := by
  classical
  let σ := {i : Fin n // i ≠ c}
  let e := toOptionEquiv c
  let p : Polynomial (MvPolynomial σ F) := MvPolynomial.optionEquivLeft F σ (MvPolynomial.rename e Q)
  have hp_ne : p ≠ 0 := by
    intro hp0; apply hQ
    have hren : MvPolynomial.rename e Q = 0 := (MvPolynomial.optionEquivLeft F σ).injective
      (by simpa [p] using hp0)
    exact (MvPolynomial.renameEquiv F e).injective (by simpa using hren)
  have hp_deg : p.natDegree = Q.degreeOf c := by
    dsimp only [p]; rw [MvPolynomial.natDegree_optionEquivLeft, degreeOf_toOptionEquiv_none c Q]
  let elimZero (x : F) : MvPolynomial (Option σ) F →+* MvPolynomial σ F :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun o : Option σ => o.elim (MvPolynomial.C x) MvPolynomial.X
  have heval_eq : ∀ (x : F) (R : MvPolynomial (Option σ) F),
      (MvPolynomial.optionEquivLeft F σ R).eval (MvPolynomial.C x) = elimZero x R := fun x R => by
    let f : MvPolynomial (Option σ) F →+* MvPolynomial σ F :=
      (Polynomial.evalRingHom (MvPolynomial.C x)).comp (MvPolynomial.optionEquivLeft F σ).toRingHom
    have hfg : f = elimZero x := by
      refine MvPolynomial.ringHom_ext (fun r => by simp [f, elimZero, MvPolynomial.optionEquivLeft_C]) fun o => ?_
      cases o with
      | none => simp [f, elimZero, MvPolynomial.optionEquivLeft_X_none]
      | some j => simp [f, elimZero, MvPolynomial.optionEquivLeft_X_some]
    exact DFunLike.congr_fun hfg R
  have helim_sub : ∀ (x : F) (R : MvPolynomial (Fin n) F),
      elimZero x (MvPolynomial.rename e (substituteCoord c x R)) =
        elimZero x (MvPolynomial.rename e R) := fun x R => by
    let f1 : MvPolynomial (Fin n) F →+* MvPolynomial σ F :=
      (elimZero x).comp ((MvPolynomial.rename e).toRingHom.comp (substituteCoord c x))
    let f2 : MvPolynomial (Fin n) F →+* MvPolynomial σ F := (elimZero x).comp (MvPolynomial.rename e).toRingHom
    have h12 : f1 = f2 := by
      refine MvPolynomial.ringHom_ext (fun r => by simp [f1, f2, substituteCoord, elimZero])
        fun i => ?_
      simp only [f1, f2, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, substituteCoord, MvPolynomial.eval₂Hom_X', MvPolynomial.rename_X]
      by_cases hic : i = c
      · subst hic
        simp [e, toOptionEquiv, elimZero]
      · simp [e, toOptionEquiv, hic, elimZero]
    exact DFunLike.congr_fun h12 R
  have himg_sub : (S.filter fun x => substituteCoord c x Q = 0).image
      (MvPolynomial.C : F → MvPolynomial σ F) ⊆ p.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx0 : substituteCoord c x Q = 0 := (Finset.mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot,
      heval_eq x (MvPolynomial.rename e Q), ← helim_sub x Q, hx0, map_zero, map_zero]
  have hCinj : Function.Injective (MvPolynomial.C : F → MvPolynomial σ F) := MvPolynomial.C_injective σ F
  calc (S.filter fun x => substituteCoord c x Q = 0).card
      = ((S.filter fun x => substituteCoord c x Q = 0).image
          (MvPolynomial.C : F → MvPolynomial σ F)).card := (Finset.card_image_of_injective _ hCinj).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _
    _ = Q.degreeOf c := hp_deg

section PrefixExtensionCounting

private def restrictEmbPrefix {α : Type*} {m n : ℕ} (hle : m ≤ n) (β : Fin n ↪ α) : Fin m ↪ α :=
  ⟨fun i => β ⟨i.1, lt_of_lt_of_le i.isLt hle⟩, fun _ _ h => Fin.ext (Fin.mk.inj (β.injective h))⟩

private def embInit {α : Type*} {m : ℕ} (β : Fin (m + 1) ↪ α) : Fin m ↪ α :=
  ⟨fun i => β i.castSucc, fun _ _ h => Fin.castSucc_injective m (β.injective h)⟩

private theorem embInit_restrict {α : Type*} {m n : ℕ} (hm : m < n) (β : Fin n ↪ α) :
    embInit (restrictEmbPrefix hm β) = restrictEmbPrefix hm.le β := rfl

private theorem card_emb_fiber_subset_le {F : Type*} [DecidableEq F] {S : Finset F} {m : ℕ}
    (β : Fin m ↪ ↥S) (T : Finset ↥S) :
    (Finset.univ.filter fun β' : Fin (m + 1) ↪ ↥S =>
      embInit β' = β ∧ β' ⟨m, Nat.lt_succ_self m⟩ ∈ T).card ≤ T.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun β' => β' ⟨m, Nat.lt_succ_self m⟩)
    (fun β' hβ' => (Finset.mem_filter.mp hβ').2.2) ?_
  intro β₁ hβ₁ β₂ hβ₂ heq
  have hi1 := (Finset.mem_filter.mp hβ₁).2.1
  have hi2 := (Finset.mem_filter.mp hβ₂).2.1
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · exact congrArg Subtype.val heq
  · have h1 : β₁ j.castSucc = β j := congrFun (congrArg DFunLike.coe hi1) j
    have h2 : β₂ j.castSucc = β j := congrFun (congrArg DFunLike.coe hi2) j
    exact congrArg Subtype.val (h1.trans h2.symm)

private theorem card_emb_fiber_all_le {F : Type*} [DecidableEq F] {S : Finset F} {m : ℕ} (β : Fin m ↪ ↥S) :
    (Finset.univ.filter fun β' : Fin (m + 1) ↪ ↥S => embInit β' = β).card ≤ S.card - m := by
  classical
  let used := (Finset.univ : Finset (Fin m)).image β
  let T := (Finset.univ : Finset ↥S) \ used
  have hsub : Finset.univ.filter (fun β' : Fin (m + 1) ↪ ↥S => embInit β' = β) ⊆
      Finset.univ.filter (fun β' : Fin (m + 1) ↪ ↥S => embInit β' = β ∧ β' ⟨m, Nat.lt_succ_self m⟩ ∈ T) := by
    intro β' hβ'; rw [Finset.mem_filter] at hβ' ⊢
    refine ⟨hβ'.1, hβ'.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hj' : β' j.castSucc = β j := congrFun (congrArg DFunLike.coe hβ'.2) j
    have hfin := β'.injective (hj'.trans hj)
    have hv := congrArg Fin.val hfin
    dsimp at hv
    have := j.isLt
    omega
  have hTcard : T.card = S.card - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
      Finset.card_image_of_injective _ β.injective, Finset.card_univ, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans ((card_emb_fiber_subset_le β T).trans hTcard.le)

/-- **Sequential Prefix-Extension Root Bound (`AGL24` Lemma 3.11):** for a fixed active set of
coordinates `active : Finset (Fin n)` and root sets `BadRoot m hm β` of size `≤ d`, the fraction
of bad embeddings `Fin n ↪ ↥S` is at most `(d / (|S| - n)) ^ active.card`. -/
theorem prefixExtension_card_bound {F : Type*} [DecidableEq F] {n d : ℕ} (S : Finset F)
    (hnS : n ≤ S.card) (active : Finset (Fin n))
    (BadRoot : ∀ (m : ℕ), m < n → (Fin m ↪ ↥S) → Finset ↥S)
    (hBad : ∀ (m : ℕ) (hm : m < n) (β : Fin m ↪ ↥S), (BadRoot m hm β).card ≤ d) :
    (Finset.univ.filter fun β : Fin n ↪ ↥S => ∀ (m : ℕ) (hm : m < n), ⟨m, hm⟩ ∈ active →
        β ⟨m, hm⟩ ∈ BadRoot m hm (restrictEmbPrefix hm.le β)).card * (S.card - n) ^ active.card ≤
      S.card.descFactorial n * d ^ active.card := by
  classical
  let countActive (m : ℕ) : ℕ := (active.filter fun c : Fin n => c.1 < m).card
  let PrefSet (m : ℕ) (hm : m ≤ n) : Finset (Fin m ↪ ↥S) := Finset.univ.filter fun β : Fin m ↪ ↥S =>
      ∀ (j : ℕ) (hj : j < m), ⟨j, lt_of_lt_of_le hj hm⟩ ∈ active →
        β ⟨j, hj⟩ ∈ BadRoot j (lt_of_lt_of_le hj hm) (restrictEmbPrefix hj.le β)
  have haux : ∀ (m : ℕ) (hm : m ≤ n), (PrefSet m hm).card * (S.card - n) ^ countActive m ≤
        S.card.descFactorial m * d ^ countActive m := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hc0 : countActive 0 = 0 := by simp [countActive]
        have hle1 : (PrefSet 0 hm).card ≤ 1 := (Finset.card_le_univ _).trans (by
            rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_zero])
        simpa [hc0] using hle1
    | succ m ih =>
        intro hm1
        have hm : m < n := by omega
        have hm_le : m ≤ n := hm.le
        have h_prev := ih hm_le
        have hsplit : PrefSet (m + 1) hm1 = (PrefSet m hm_le).biUnion fun β => if ⟨m, hm⟩ ∈ active then
                Finset.univ.filter fun β' : Fin (m + 1) ↪ ↥S =>
                  embInit β' = β ∧ β' ⟨m, Nat.lt_succ_self m⟩ ∈ BadRoot m hm β
              else
                Finset.univ.filter fun β' : Fin (m + 1) ↪ ↥S => embInit β' = β := by
          ext β'
          by_cases hact : ⟨m, hm⟩ ∈ active
          · simp only [hact, ↓reduceIte, PrefSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun hβ' => ⟨embInit β', fun j hj => hβ' j (by omega), rfl, hβ' m (Nat.lt_succ_self m) hact⟩,
              fun ⟨β, hβ, heq, hbad⟩ j hj hja => ?_⟩
            subst heq
            by_cases hjm : j = m
            · subst hjm; exact hbad
            · exact hβ j (by omega) hja
          · simp only [hact, ↓reduceIte, PrefSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun hβ' => ⟨embInit β', fun j hj => hβ' j (by omega), rfl⟩, fun ⟨β, hβ, heq⟩ j hj hja => ?_⟩
            subst heq
            have hjm : j ≠ m := fun h => hact (by subst h; exact hja)
            exact hβ j (by omega) hja
        have hcard_next : (PrefSet (m + 1) hm1).card ≤
            (if ⟨m, hm⟩ ∈ active then d else S.card - m) * (PrefSet m hm_le).card := by
          have hf : (PrefSet (m + 1) hm1).card ≤
              ∑ _β ∈ PrefSet m hm_le, (if ⟨m, hm⟩ ∈ active then d else S.card - m) := by
            rw [hsplit]; refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun β _ => ?_)
            split_ifs with hact
            · exact (card_emb_fiber_subset_le β (BadRoot m hm β)).trans (hBad m hm β)
            · exact card_emb_fiber_all_le β
          exact hf.trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
        by_cases hact : ⟨m, hm⟩ ∈ active
        · have hca : countActive (m + 1) = countActive m + 1 := by
            have heq : active.filter (fun c : Fin n => c.1 < m + 1) =
                insert ⟨m, hm⟩ (active.filter (fun c : Fin n => c.1 < m)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
              constructor
              · rintro ⟨hc, hlt⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heqm
                · exact Or.inr ⟨hc, hlt'⟩
                · exact Or.inl heqm
              · rintro (heqm | ⟨hc, hlt'⟩)
                · exact ⟨by convert hact using 1; exact Fin.ext heqm, by omega⟩
                · exact ⟨hc, by omega⟩
            have hnm : (⟨m, hm⟩ : Fin n) ∉ active.filter (fun c : Fin n => c.1 < m) := by simp [Finset.mem_filter]
            simp only [countActive, heq, Finset.card_insert_of_notMem hnm]
          simp only [hact, ↓reduceIte] at hcard_next; rw [hca, Nat.descFactorial_succ, pow_succ, pow_succ]
          calc (PrefSet (m + 1) hm1).card * ((S.card - n) ^ countActive m * (S.card - n))
              ≤ (d * (PrefSet m hm_le).card) * ((S.card - n) ^ countActive m * (S.card - n)) :=
                  Nat.mul_le_mul_right _ hcard_next
            _ = d * (S.card - n) * ((PrefSet m hm_le).card * (S.card - n) ^ countActive m) := by ring
            _ ≤ d * (S.card - m) * (S.card.descFactorial m * d ^ countActive m) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) h_prev
            _ = (S.card - m) * S.card.descFactorial m * (d ^ countActive m * d) := by ring
        · have hca : countActive (m + 1) = countActive m := by
            dsimp only [countActive]; congr 1
            ext c; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hmem, hcm⟩ => ⟨hmem, ?_⟩, fun ⟨hmem, hcm⟩ => ⟨hmem, by omega⟩⟩
            by_contra hge
            have hceq : (⟨m, hm⟩ : Fin n) = c := Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hge) hcm).symm
            exact hact (hceq ▸ hmem)
          simp only [hact, ↓reduceIte] at hcard_next; rw [hca, Nat.descFactorial_succ]
          calc (PrefSet (m + 1) hm1).card * (S.card - n) ^ countActive m
              ≤ ((S.card - m) * (PrefSet m hm_le).card) * (S.card - n) ^ countActive m :=
                  Nat.mul_le_mul_right _ hcard_next
            _ = (S.card - m) * ((PrefSet m hm_le).card * (S.card - n) ^ countActive m) := by ring
            _ ≤ (S.card - m) * (S.card.descFactorial m * d ^ countActive m) := Nat.mul_le_mul_left _ h_prev
            _ = (S.card - m) * S.card.descFactorial m * d ^ countActive m := by ring
  have hfin := haux n le_rfl
  have hc_all : countActive n = active.card := by simp [countActive]
  have hpre_eq : PrefSet n le_rfl = Finset.univ.filter fun β : Fin n ↪ ↥S =>
      ∀ (m : ℕ) (hm : m < n), ⟨m, hm⟩ ∈ active → β ⟨m, hm⟩ ∈ BadRoot m hm (restrictEmbPrefix hm.le β) := by
    ext β; simp [PrefSet]
  rw [hc_all, hpre_eq] at hfin; exact hfin

end PrefixExtensionCounting

private theorem card_subtype_filter_substituteCoord_eq_zero_le {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (S : Finset F) (c : Fin n) {Q : MvPolynomial (Fin n) F} (hQ : Q ≠ 0) :
    (Finset.univ.filter fun x : ↥S => substituteCoord c x.1 Q = 0).card ≤ Q.degreeOf c := by
  classical
  have hle : (Finset.univ.filter fun x : ↥S => substituteCoord c x.1 Q = 0).card ≤
      (S.filter fun y => substituteCoord c y Q = 0).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) fun a _ b _ h => Subtype.ext h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact ⟨x.2, hx⟩
  exact hle.trans (card_filter_substituteCoord_eq_zero_le S c hQ)

private noncomputable def extendPrefixToFin {F : Type*} [CommRing F] {S : Finset F}
    (n m : ℕ) (γ : Fin m ↪ ↥S) : Fin n → F := fun j => if hj : j.1 < m then (γ ⟨j.1, hj⟩).1 else 0

private theorem partialEval_extendPrefixToFin {F : Type*} [CommRing F] {S : Finset F}
    {n m : ℕ} (hm : m < n) (β : Fin n ↪ ↥S) (P : MvPolynomial (Fin n) F) :
    partialEval m (fun j => (β j).1) P = partialEval m (extendPrefixToFin n m (restrictEmbPrefix hm.le β)) P :=
  partialEval_congr (fun i hi => by
    dsimp [extendPrefixToFin]; simp only [hi, ↓reduceDIte]
    exact congrArg (fun x => (β x).1) (Fin.ext rfl)) P

/-- First coordinate `c : Fin n` at which `partialEval (c.1 + 1) α P = 0` when
`P ≠ 0` and `eval α P = 0`, chosen as the minimum such index in `Fin n`. -/
noncomputable def firstZeroCoord {F : Type*} [CommRing F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (α : Fin n → F) : Option (Fin n) := by
  classical
  let s := Finset.univ.filter fun c : Fin n => partialEval (c.1 + 1) α P = 0
  exact if hs : s.Nonempty then some (s.min' hs) else none

private theorem firstZeroCoord_eq_some_of_eval_eq_zero {F : Type*} [CommRing F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P ≠ 0) {α : Fin n → F}
    (h0 : MvPolynomial.eval α P = 0) :
    ∃ c : Fin n, firstZeroCoord P α = some c ∧ partialEval c.1 α P ≠ 0 ∧ partialEval (c.1 + 1) α P = 0 ∧
      ∀ j : Fin n, j < c → partialEval (j.1 + 1) α P ≠ 0 := by
  classical
  let s := Finset.univ.filter fun c : Fin n => partialEval (c.1 + 1) α P = 0
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hα0 : α = Fin.elim0 := funext fun x => Fin.elim0 x
    subst hα0
    have heq : ∀ Q : MvPolynomial (Fin 0) F,
        (MvPolynomial.isEmptyAlgEquiv F (Fin 0)) Q = MvPolynomial.eval Fin.elim0 Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X _ i _ => exact Fin.elim0 i
    have hP0 : P = 0 := (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).injective (by rw [heq P, h0, map_zero])
    exact hP hP0
  let c₀ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one⟩
  have hc₀ : c₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, by
    rw [partialEval_ge_eq_C_eval (by dsimp [c₀]; omega), h0, map_zero]⟩
  have hs : s.Nonempty := ⟨c₀, hc₀⟩
  let c := s.min' hs
  have hc_eq : firstZeroCoord P α = some c := by simp [firstZeroCoord, hs, s, c]
  have hc_mem : partialEval (c.1 + 1) α P = 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hlt_nz : ∀ j : Fin n, j < c → partialEval (j.1 + 1) α P ≠ 0 := fun j hj heq =>
    not_le_of_gt hj (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩))
  refine ⟨c, hc_eq, ?_, hc_mem, hlt_nz⟩
  by_cases hc0 : c.1 = 0
  · rw [hc0, partialEval_zero]; exact hP
  · let prev : Fin n := ⟨c.1 - 1, by omega⟩
    have hc1 : 1 ≤ c.1 := Nat.pos_of_ne_zero hc0
    have hnz := hlt_nz prev (Fin.mk_lt_mk.mpr (Nat.sub_lt hc1 zero_lt_one))
    have hval : prev.1 + 1 = c.1 := Nat.sub_add_cancel hc1
    rwa [hval] at hnz

/-- Generic sequential prefix-extension root bound for a polynomial family indexed by certificates
in `Certs` with distinct active coordinates `coordOf p : Fin r → Fin n`. -/
private theorem bad_poly_family_count_le {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {n r d bound : ℕ} (S : Finset F) (hnS : n ≤ S.card)
    (Certs : Finset ι) (hCerts_le : Certs.card ≤ bound)
    (coordOf : ι → Fin r → Fin n) (hcoord_inj : ∀ p ∈ Certs, Function.Injective (coordOf p))
    (polyOf : ι → Fin r → MvPolynomial (Fin n) F)
    (hpoly_deg : ∀ p ∈ Certs, ∀ j c, (polyOf p j).degreeOf c ≤ d)
    (certOf : (Fin n → F) → Option ι) (BadPred : (Fin n → F) → Prop)
    [DecidablePred fun β : Fin n ↪ ↥S => BadPred (fun j => (β j).1)]
    (hcomplete : ∀ β : Fin n ↪ ↥S, BadPred (fun j => (β j).1) → ∃ p ∈ Certs, certOf (fun j => (β j).1) = some p ∧
        ∀ j : Fin r, partialEval (coordOf p j).1 (fun q => (β q).1) (polyOf p j) ≠ 0 ∧
            partialEval ((coordOf p j).1 + 1) (fun q => (β q).1) (polyOf p j) = 0) :
    (Finset.univ.filter fun β : Fin n ↪ ↥S => BadPred (fun j => (β j).1)).card * (S.card - n) ^ r ≤
      bound * d ^ r * S.card.descFactorial n := by
  classical
  have hper : ∀ p ∈ Certs, (Finset.univ.filter fun β : Fin n ↪ ↥S =>
        BadPred (fun j => (β j).1) ∧ certOf (fun j => (β j).1) = some p).card * (S.card - n) ^ r ≤
        S.card.descFactorial n * d ^ r := by
    intro p hp
    let active : Finset (Fin n) := Finset.univ.image (coordOf p)
    have hact_card : active.card = r := by
      rw [Finset.card_image_of_injective _ (hcoord_inj p hp), Finset.card_univ, Fintype.card_fin]
    let BadRoot (m : ℕ) (hm : m < n) (γ : Fin m ↪ ↥S) : Finset ↥S := if hmem : ⟨m, hm⟩ ∈ active then
        let j : Fin r := (Finset.mem_image.mp hmem).choose
        let Q := partialEval m (extendPrefixToFin n m γ) (polyOf p j)
        if hQ : Q ≠ 0 then Finset.univ.filter fun x : ↥S => substituteCoord ⟨m, hm⟩ x.1 Q = 0
        else ∅
      else ∅
    have hBad : ∀ (m : ℕ) (hm : m < n) (γ : Fin m ↪ ↥S), (BadRoot m hm γ).card ≤ d := fun m hm γ => by
      dsimp only [BadRoot]; split_ifs with hmem hQ
      · exact (card_subtype_filter_substituteCoord_eq_zero_le S ⟨m, hm⟩ hQ).trans
          ((partialEval_degreeOf_le m _ ⟨m, hm⟩ _).trans (hpoly_deg p hp _ ⟨m, hm⟩))
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hsub : Finset.univ.filter (fun β : Fin n ↪ ↥S =>
          BadPred (fun j => (β j).1) ∧ certOf (fun j => (β j).1) = some p) ⊆
        Finset.univ.filter fun β : Fin n ↪ ↥S => ∀ (m : ℕ) (hm : m < n), ⟨m, hm⟩ ∈ active →
            β ⟨m, hm⟩ ∈ BadRoot m hm (restrictEmbPrefix hm.le β) := by
      intro β hβ; rw [Finset.mem_filter] at hβ ⊢
      refine ⟨Finset.mem_univ _, fun m hm hmem => ?_⟩
      obtain ⟨p', _, hp'_eq, hp'_ev⟩ := hcomplete β hβ.2.1
      have hpp : p' = p := Option.some.inj (hp'_eq.symm.trans hβ.2.2)
      subst hpp
      let j₀ : Fin r := (Finset.mem_image.mp hmem).choose
      have hj₀_eq : coordOf p' j₀ = ⟨m, hm⟩ := (Finset.mem_image.mp hmem).choose_spec.2
      have hj₀_ev := hp'_ev j₀
      rw [hj₀_eq] at hj₀_ev; dsimp only at hj₀_ev
      let P_j := polyOf p' j₀
      have hQeq : partialEval m (extendPrefixToFin n m (restrictEmbPrefix hm.le β)) P_j =
          partialEval m (fun q => (β q).1) P_j := (partialEval_extendPrefixToFin hm β P_j).symm
      have hQnz : partialEval m (extendPrefixToFin n m (restrictEmbPrefix hm.le β)) P_j ≠ 0 := by
        rw [hQeq]; exact hj₀_ev.1
      have hsub_eq := partialEval_succ_eq (⟨m, hm⟩ : Fin n) (fun q => (β q).1) P_j
      dsimp only at hsub_eq
      have hroot : substituteCoord ⟨m, hm⟩ (β ⟨m, hm⟩).1
          (partialEval m (extendPrefixToFin n m (restrictEmbPrefix hm.le β)) P_j) = 0 := by
        rw [hQeq, ← hsub_eq]; exact hj₀_ev.2
      dsimp only [BadRoot]; split_ifs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot⟩
    have hpb := prefixExtension_card_bound S hnS active BadRoot hBad
    rw [hact_card] at hpb; exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans hpb
  have hcover : Finset.univ.filter (fun β : Fin n ↪ ↥S => BadPred (fun j => (β j).1)) ⊆
      Certs.biUnion fun p => Finset.univ.filter fun β : Fin n ↪ ↥S =>
          BadPred (fun j => (β j).1) ∧ certOf (fun j => (β j).1) = some p := fun β hβ => by
    rw [Finset.mem_filter] at hβ
    obtain ⟨p, hpC, hp_eq, _⟩ := hcomplete β hβ.2
    exact Finset.mem_biUnion.mpr ⟨p, hpC, Finset.mem_filter.mpr ⟨hβ.1, hβ.2, hp_eq⟩⟩
  calc (Finset.univ.filter fun β : Fin n ↪ ↥S => BadPred (fun j => (β j).1)).card *
          (S.card - n) ^ r
      ≤ (Certs.biUnion fun p => _).card * (S.card - n) ^ r := Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
    _ ≤ (∑ p ∈ Certs, (Finset.univ.filter fun β : Fin n ↪ ↥S =>
          BadPred (fun j => (β j).1) ∧ certOf (fun j => (β j).1) = some p).card) * (S.card - n) ^ r :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ Certs, _ * (S.card - n) ^ r := Finset.sum_mul _ _ _
    _ ≤ ∑ _p ∈ Certs, S.card.descFactorial n * d ^ r := Finset.sum_le_sum fun p hp => hper p hp
    _ = Certs.card * (S.card.descFactorial n * d ^ r) := by simp
    _ ≤ bound * (S.card.descFactorial n * d ^ r) := Nat.mul_le_mul_right _ hCerts_le
    _ = bound * d ^ r * S.card.descFactorial n := by ring

/-- Single-polynomial Schwartz–Zippel bound on injective tuples `Fin n ↪ ↥S`: if `P ≠ 0`
has `degreeOf c ≤ d` for every coordinate `c`, then at most `n * d / (|S| - n)` fraction
of embeddings vanish on `P`. -/
theorem bad_minor_count_le {F : Type*} [Field F] [DecidableEq F] {n d : ℕ} (S : Finset F)
    (hnS : n ≤ S.card) {P : MvPolynomial (Fin n) F} (hP : P ≠ 0)
    (hdeg : ∀ c : Fin n, P.degreeOf c ≤ d) :
    (Finset.univ.filter fun β : Fin n ↪ ↥S => MvPolynomial.eval (fun j => (β j).1) P = 0).card * (S.card - n) ≤
      n * d * S.card.descFactorial n := by
  have h := bad_poly_family_count_le (F := F) (ι := Fin n) (n := n) (r := 1) (d := d)
    (bound := n) S hnS (Finset.univ : Finset (Fin n)) (by simp)
    (fun (c : Fin n) (_ : Fin 1) => c) (fun _ _ a b _ => Subsingleton.elim a b)
    (fun (_ : Fin n) (_ : Fin 1) => P) (fun _ _ _ c => hdeg c) (firstZeroCoord P)
    (fun α => MvPolynomial.eval α P = 0) (fun β hev => by
      obtain ⟨c, hc, hne, heq, _⟩ := firstZeroCoord_eq_some_of_eval_eq_zero hP hev
      exact ⟨c, Finset.mem_univ c, hc, fun _ => ⟨hne, heq⟩⟩)
  simpa only [pow_one] using h

end PartialEvaluationAndCounting

/-! ## Section 3B: Online Matrix Sequence (`GetMatrixSequence`), Type Banks & `GetCertificate` -/

section AGL24OnlineAlgorithm

open MvPolynomial

/-- Set of coordinates appearing in the row selection `rowSel`. -/
def coordsOf {t n k' : ℕ} {H : AgreementHypergraph t n} (rowSel : Fin (t - 1) × Fin k' → RimRow H) : Finset (Fin n) :=
  Finset.univ.image fun sd => (rowSel sd).1.1

private theorem rimSubmatrix_det_degreeOf_eq_zero_of_notMem (F : Type*) [Field F] {t n k' : ℕ}
    {H : AgreementHypergraph t n} (rowSel : Fin (t - 1) × Fin k' → RimRow H)
    {l : Fin n} (hl : l ∉ coordsOf rowSel) :
    ((rimPolyMatrix F H k').submatrix rowSel id).det.degreeOf l = 0 := by
  classical
  let A := (rimPolyMatrix F H k').submatrix rowSel id
  rw [Matrix.det_apply]
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le l _ _).trans (Finset.sup_le fun σ _ => ?_))
  rw [Units.smul_def, zsmul_eq_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le l _ _).trans ?_)
  exact Nat.le_of_eq (Finset.sum_eq_zero fun sd _ => by
    have hne : (rowSel (σ sd)).1.1 ≠ l := fun h => hl (Finset.mem_image.mpr ⟨σ sd, Finset.mem_univ _, h⟩)
    dsimp only [A, Matrix.submatrix_apply, id_eq, rimPolyMatrix, rimMatrix]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sub_le l _ _).trans (max_le ?_ ?_)) <;>
    · split_ifs
      · exact (MvPolynomial.degreeOf_pow_le l _ _).trans (by
          rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hne), mul_zero])
      · simp)

private theorem minor_eval_eq_zero_of_ker_ne_bot {F : Type*} [Field F] {t n k' : ℕ}
    {H : AgreementHypergraph t n} (α : Fin n → F)
    (hker : ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' α *ᵥ g = 0)
    (rowSel : Fin (t - 1) × Fin k' → RimRow H) :
    MvPolynomial.eval α ((rimPolyMatrix F H k').submatrix rowSel id).det = 0 := by
  obtain ⟨g, hg_ne, hmul⟩ := hker
  let B : Matrix (Fin (t - 1) × Fin k') (Fin (t - 1) × Fin k') F := (rimMatrix H k' α).submatrix rowSel id
  have hBmul : B *ᵥ g = 0 := by ext sd; exact congrFun hmul (rowSel sd)
  have hBdet : B.det = 0 := by
    by_contra hdet
    have hg0 : g = 0 := by
      have hinv := congrArg (fun v => B⁻¹ *ᵥ v) hBmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
    exact hg_ne hg0
  have hmap : (MvPolynomial.eval α).mapMatrix ((rimPolyMatrix F H k').submatrix rowSel id) = B := by
    ext a b; rw [show B a b = (rimMatrix H k' α) (rowSel a) b from rfl]
    simpa using congrFun (congrFun (map_rimPolyMatrix (RingHom.id F) H k' α) (rowSel a)) b
  rw [← hBdet, ← hmap, RingHom.map_det]

private theorem firstZeroCoord_mem_coordsOf {F : Type*} [Field F] {t n k' : ℕ}
    {H : AgreementHypergraph t n} (rowSel : Fin (t - 1) × Fin k' → RimRow H)
    {α : Fin n → F} {i : Fin n}
    (hne : partialEval i.1 α ((rimPolyMatrix F H k').submatrix rowSel id).det ≠ 0)
    (heq : partialEval (i.1 + 1) α ((rimPolyMatrix F H k').submatrix rowSel id).det = 0) :
    i ∈ coordsOf rowSel := by
  by_contra hnot
  let P := ((rimPolyMatrix F H k').submatrix rowSel id).det
  have hple : (partialEval i.1 α P).degreeOf i = 0 := Nat.eq_zero_of_le_zero
    ((partialEval_degreeOf_le i.1 α i P).trans (le_of_eq (rimSubmatrix_det_degreeOf_eq_zero_of_notMem F rowSel hnot)))
  have hsub := substituteCoord_eq_self_of_degreeOf_zero i (α i) hple
  rw [← partialEval_succ_eq i α P, heq] at hsub; exact hne hsub.symm

/-- Largest `min S.card k` elements of `S : Finset (Fin n)`: elements with fewer than `k`
strictly larger elements in `S`. -/
def topK {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : Finset (Fin n) := S.filter fun x => (S.filter fun y => x < y).card < k

private theorem topK_subset {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : topK S k ⊆ S := Finset.filter_subset _ _

private theorem topK_card_le {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : (topK S k).card ≤ k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hemp : topK S 0 = ∅ := by ext x; simp [topK]
    simp [hemp]
  · by_cases hne : (topK S k).Nonempty
    · let b₀ := (topK S k).min' hne
      have hb₀_mem : b₀ ∈ topK S k := Finset.min'_mem _ hne
      have hb₀_lt : (S.filter fun y => b₀ < y).card < k := (Finset.mem_filter.mp hb₀_mem).2
      have hsub : (topK S k).erase b₀ ⊆ S.filter fun y => b₀ < y := fun y hy => by
        have hy_top := (Finset.mem_erase.mp hy).2
        have hne_y : y ≠ b₀ := (Finset.mem_erase.mp hy).1
        have hy_ge : b₀ ≤ y := Finset.min'_le _ y hy_top
        exact Finset.mem_filter.mpr ⟨(topK_subset S k) hy_top, lt_of_le_of_ne hy_ge hne_y.symm⟩
      have hce : ((topK S k).erase b₀).card = (topK S k).card - 1 := Finset.card_erase_of_mem hb₀_mem
      have hc1 := (Finset.card_le_card hsub).trans_lt hb₀_lt
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le k

private theorem topK_lt_of_sdiff {n : ℕ} {S : Finset (Fin n)} {k : ℕ} {x b : Fin n}
    (hx : x ∈ S \ topK S k) (hb : b ∈ topK S k) : x < b := by
  by_contra hnot
  have hle : b ≤ x := not_lt.mp hnot
  have hxS := (Finset.mem_sdiff.mp hx).1
  have hxnot := (Finset.mem_sdiff.mp hx).2
  have hxk : k ≤ (S.filter fun y => x < y).card := by
    by_contra hlt; exact hxnot (Finset.mem_filter.mpr ⟨hxS, not_le.mp hlt⟩)
  have hsub : S.filter (fun y => x < y) ⊆ S.filter (fun y => b < y) := fun y hy => by
    rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_of_le_of_lt hle hy.2⟩
  have hb_lt := (Finset.mem_filter.mp hb).2
  have hcontra := (hxk.trans (Finset.card_le_card hsub)).trans_lt hb_lt
  omega

private theorem topK_card_eq_of_sdiff_nonempty {n : ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hdiff : (S \ topK S k).Nonempty) : (topK S k).card = k := by
  let x₀ := (S \ topK S k).max' hdiff
  have hx₀ := Finset.max'_mem _ hdiff
  have hx₀S := (Finset.mem_sdiff.mp hx₀).1
  have hx₀_not := (Finset.mem_sdiff.mp hx₀).2
  have hxk : k ≤ (S.filter fun y => x₀ < y).card := by
    by_contra hlt; exact hx₀_not (Finset.mem_filter.mpr ⟨hx₀S, not_le.mp hlt⟩)
  have hsub : S.filter (fun y => x₀ < y) ⊆ topK S k := fun y hy => by
    by_contra hy_not
    have hy_diff : y ∈ S \ topK S k := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1, hy_not⟩
    have hy_le : y ≤ x₀ := Finset.le_max' _ y hy_diff
    exact not_le_of_gt (Finset.mem_filter.mp hy).2 hy_le
  exact le_antisymm (topK_card_le S k) (hxk.trans (Finset.card_le_card hsub))

/-- Bank construction for `AGL24` `GetMatrixSequence`: for each hyperedge type `τ : Finset (Fin t)`,
collect the largest `⌊r / 2 ^ t⌋` available coordinates of type `τ` outside `hist`. -/
def buildBank {t n : ℕ} (H : AgreementHypergraph t n) (hist : Finset (Fin n)) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.biUnion fun τ : Finset (Fin t) => topK ((Finset.univ \ hist).filter fun j => H j = τ) (r / 2 ^ t)

private theorem buildBank_subset_sdiff {t n : ℕ} (H : AgreementHypergraph t n) (hist : Finset (Fin n))
    (r : ℕ) : buildBank H hist r ⊆ Finset.univ \ hist := by
  intro b hb
  rcases Finset.mem_biUnion.mp hb with ⟨τ, _, hbτ⟩
  exact (Finset.mem_filter.mp ((topK_subset _ _) hbτ)).1

private theorem buildBank_card_le {t n : ℕ} (H : AgreementHypergraph t n) (hist : Finset (Fin n))
    (r : ℕ) : (buildBank H hist r).card ≤ r := by
  calc (buildBank H hist r).card
      ≤ ∑ _τ : Finset (Fin t), (r / 2 ^ t) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun τ _ => topK_card_le _ _)
    _ = 2 ^ t * (r / 2 ^ t) := by simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin]
    _ ≤ r := Nat.mul_div_le r (2 ^ t)

private theorem buildBank_filter_type {t n : ℕ} (H : AgreementHypergraph t n) (hist : Finset (Fin n))
    (r : ℕ) (τ : Finset (Fin t)) :
    (buildBank H hist r).filter (fun b => H b = τ) =
      topK ((Finset.univ \ hist).filter fun j => H j = τ) (r / 2 ^ t) := by
  ext b; simp only [buildBank, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨τ', hbτ'⟩, hHb⟩
    have hHb' := (Finset.mem_filter.mp ((topK_subset _ _) hbτ')).2
    have hτ : τ' = τ := hHb'.symm.trans hHb
    subst hτ; exact hbτ'
  · intro hb
    exact ⟨⟨τ, hb⟩, (Finset.mem_filter.mp ((topK_subset _ _) hb)).2⟩

private theorem buildBank_lt_of_notMem {t n : ℕ} (H : AgreementHypergraph t n) (hist : Finset (Fin n))
    (r : ℕ) {j b : Fin n} (hj_not_hist : j ∉ hist) (hj_not_bank : j ∉ buildBank H hist r)
    (hb_bank : b ∈ buildBank H hist r) (hH_eq : H b = H j) : j < b := by
  let S := (Finset.univ \ hist).filter fun x => H x = H j
  have hb_top : b ∈ topK S (r / 2 ^ t) := by
    rw [← buildBank_filter_type H hist r (H j)]; exact Finset.mem_filter.mpr ⟨hb_bank, hH_eq⟩
  have hj_sdiff : j ∈ S \ topK S (r / 2 ^ t) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ j, hj_not_hist⟩, rfl⟩, fun hj_top => hj_not_bank ?_⟩
    rw [← buildBank_filter_type H hist r (H j)] at hj_top; exact (Finset.mem_filter.mp hj_top).1
  exact topK_lt_of_sdiff hj_sdiff hb_top

private theorem buildBank_type_full_of_outside {t n : ℕ} (H : AgreementHypergraph t n)
    (hist : Finset (Fin n)) (r : ℕ) {j : Fin n} (hj_not_hist : j ∉ hist)
    (hj_not_bank : j ∉ buildBank H hist r) :
    ((buildBank H hist r).filter fun b => H b = H j).card = r / 2 ^ t := by
  let S := (Finset.univ \ hist).filter fun x => H x = H j
  have hj_sdiff : j ∈ S \ topK S (r / 2 ^ t) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ j, hj_not_hist⟩, rfl⟩, fun hj_top => hj_not_bank ?_⟩
    rw [← buildBank_filter_type H hist r (H j)] at hj_top; exact (Finset.mem_filter.mp hj_top).1
  rw [buildBank_filter_type H hist r (H j)]; exact topK_card_eq_of_sdiff_nonempty ⟨j, hj_sdiff⟩

private noncomputable def liftRowSel {t n k' : ℕ} {H : AgreementHypergraph t n}
    (D : Finset (Fin n)) (rowSel₀ : Fin (t - 1) × Fin k' → RimRow (fun j => if j ∈ D then ∅ else H j)) :
    Fin (t - 1) × Fin k' → RimRow H := fun sd => let rw := rowSel₀ sd
  let hnot : rw.1.1 ∉ D := fun hmem => by obtain ⟨hne, _⟩ := rw.2; simp [hmem] at hne
  ⟨rw.1, by
    obtain ⟨hne, hm, hnmin⟩ := rw.2
    have hHeq : (if rw.1.1 ∈ D then ∅ else H rw.1.1) = H rw.1.1 := by simp [hnot]
    exact ⟨by rwa [← hHeq], by rwa [← hHeq], by convert hnmin using 2; simp [hnot]⟩⟩

private theorem liftRowSel_spec {F : Type*} [Field F] {t n k' : ℕ} {H : AgreementHypergraph t n} (D : Finset (Fin n))
    (rowSel₀ : Fin (t - 1) × Fin k' → RimRow (fun j => if j ∈ D then ∅ else H j)) (hinj₀ : Function.Injective rowSel₀)
    (hdet₀ : ((rimPolyMatrix F (fun j => if j ∈ D then ∅ else H j) k').submatrix rowSel₀ id).det ≠ 0) :
    Function.Injective (liftRowSel D rowSel₀) ∧ ((rimPolyMatrix F H k').submatrix (liftRowSel D rowSel₀) id).det ≠ 0 ∧
      Disjoint D (coordsOf (liftRowSel D rowSel₀)) := by
  refine ⟨fun a b hab => hinj₀ (Subtype.ext (congrArg (fun r => r.1) hab)), ?_, ?_⟩
  · have hmat : (rimPolyMatrix F H k').submatrix (liftRowSel D rowSel₀) id =
        (rimPolyMatrix F (fun j => if j ∈ D then ∅ else H j) k').submatrix rowSel₀ id := by
      ext sd₁ sd₂; dsimp only [Matrix.submatrix_apply, id_eq, rimPolyMatrix, rimMatrix]
      have hnot : (rowSel₀ sd₁).1.1 ∉ D := fun hmem => by
        obtain ⟨hne, _⟩ := (rowSel₀ sd₁).2; simp [hmem] at hne
      have hrt : rimRoot (liftRowSel D rowSel₀ sd₁) = rimRoot (rowSel₀ sd₁) := by
        simp only [rimRoot, liftRowSel, hnot, ↓reduceIte]
      rw [hrt]; rfl
    rw [hmat]; exact hdet₀
  · rw [Finset.disjoint_left]
    intro j hj hjc
    rcases Finset.mem_image.mp hjc with ⟨sd, _, hsd⟩
    dsimp only [liftRowSel] at hsd
    obtain ⟨hne, _⟩ := (rowSel₀ sd).2
    rw [hsd] at hne; simp [hj] at hne

private noncomputable def swapRowSel {t n k' : ℕ} {H : AgreementHypergraph t n}
    (rowSel : Fin (t - 1) × Fin k' → RimRow H) (i b₀ : Fin n) (hH_eq : H b₀ = H i) :
    Fin (t - 1) × Fin k' → RimRow H := fun sd => let rw := rowSel sd
  if h : rw.1.1 = i then
    ⟨(b₀, rw.1.2), by
      obtain ⟨hne, hm, hnmin⟩ := rw.2
      have hH_rw : H b₀ = H rw.1.1 := hH_eq.trans (congrArg H h.symm)
      refine ⟨by rwa [hH_rw], by rwa [hH_rw], ?_⟩
      simpa [hH_rw] using hnmin⟩
  else rw

private theorem finset_min'_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (heq : s₁ = s₂) :
    s₁.min' h₁ = s₂.min' h₂ := by
  subst heq; rfl

private theorem swapRowSel_spec {F : Type*} [Field F] {t n k' : ℕ} {H : AgreementHypergraph t n}
    (rowSel : Fin (t - 1) × Fin k' → RimRow H) (hinj : Function.Injective rowSel)
    (i b₀ : Fin n) (hH_eq : H b₀ = H i) (hb₀_not : b₀ ∉ coordsOf rowSel) :
    Function.Injective (swapRowSel rowSel i b₀ hH_eq) ∧
      ((rimPolyMatrix F H k').submatrix (swapRowSel rowSel i b₀ hH_eq) id).det = MvPolynomial.rename (Equiv.swap i b₀)
          ((rimPolyMatrix F H k').submatrix rowSel id).det ∧
      coordsOf (swapRowSel rowSel i b₀ hH_eq) ⊆ insert b₀ (coordsOf rowSel \ {i}) := by
  refine ⟨fun sd₁ sd₂ heq => ?_, ?_, ?_⟩
  · dsimp only [swapRowSel] at heq
    split_ifs at heq with h1 h2 h2
    · have h12 : (rowSel sd₁).1.2 = (rowSel sd₂).1.2 := by
        simpa using congrArg (fun r : RimRow H => r.1.2) heq
      exact hinj (Subtype.ext (Prod.ext (h1.trans h2.symm) h12))
    · have h21 : (rowSel sd₂).1.1 = b₀ := by
        simpa using (congrArg (fun r : RimRow H => r.1.1) heq).symm
      exact absurd (Finset.mem_image.mpr ⟨sd₂, Finset.mem_univ _, h21⟩) hb₀_not
    · have h11 : (rowSel sd₁).1.1 = b₀ := by
        simpa using congrArg (fun r : RimRow H => r.1.1) heq
      exact absurd (Finset.mem_image.mpr ⟨sd₁, Finset.mem_univ _, h11⟩) hb₀_not
    · exact hinj heq
  · have hmat : (rimPolyMatrix F H k').submatrix (swapRowSel rowSel i b₀ hH_eq) id =
        (MvPolynomial.rename (Equiv.swap i b₀)).toRingHom.mapMatrix
          ((rimPolyMatrix F H k').submatrix rowSel id) := by
      ext sd₁ sd₂; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Matrix.submatrix_apply, id_eq, rimPolyMatrix, rimMatrix]
      by_cases h1 : (rowSel sd₁).1.1 = i
      · have hrt : rimRoot (swapRowSel rowSel i b₀ hH_eq sd₁) = rimRoot (rowSel sd₁) := by
          simp only [rimRoot, swapRowSel, h1, ↓reduceDIte]; exact finset_min'_congr _ _ hH_eq
        rw [hrt]; simp only [swapRowSel, h1, ↓reduceDIte, map_sub,
          apply_ite (MvPolynomial.rename (Equiv.swap i b₀)), map_zero, map_pow,
          MvPolynomial.rename_X, Equiv.swap_apply_left]
      · have hne_b : (rowSel sd₁).1.1 ≠ b₀ := fun hb => hb₀_not (Finset.mem_image.mpr ⟨sd₁, Finset.mem_univ _, hb⟩)
        have hsw : Equiv.swap i b₀ (rowSel sd₁).1.1 = (rowSel sd₁).1.1 := Equiv.swap_apply_of_ne_of_ne h1 hne_b
        simp only [swapRowSel, h1, ↓reduceDIte, map_sub,
          apply_ite (MvPolynomial.rename (Equiv.swap i b₀)), map_zero, map_pow, MvPolynomial.rename_X, hsw]
    rw [hmat, ← RingHom.map_det, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨sd, _, rfl⟩
    dsimp only [swapRowSel]; split_ifs with h1
    · exact Finset.mem_insert_self b₀ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_singleton.not.mpr h1⟩)

/-- State maintained by `AGL24` Algorithm 1 (`GetMatrixSequence`) along a prefix `cert`. -/
structure SeqState (F : Type*) [Field F] {t n : ℕ} (H : AgreementHypergraph t n)
    (k' r : ℕ) where
  hist : Finset (Fin n)
  hist_le : hist.card ≤ r
  bank : Finset (Fin n)
  bank_le : bank.card ≤ r
  bankUsed : Finset (Fin n)
  used_sub : bankUsed ⊆ bank
  disj_unused_hist : Disjoint (bank \ bankUsed) hist
  epochStart : ℕ
  epoch_eq : epochStart + bankUsed.card = hist.card
  refreshes : ℕ
  refreshes_bound : refreshes * (r / 2 ^ t + 1) ≤ epochStart
  rowSel : Fin (t - 1) × Fin k' → RimRow H
  hinj : Function.Injective rowSel
  hdet : ((rimPolyMatrix F H k').submatrix rowSel id).det ≠ 0
  disj_hist_coords : Disjoint hist (coordsOf rowSel)
  disj_unused_coords : Disjoint (bank \ bankUsed) (coordsOf rowSel)
  unused_gt_coords : ∀ j ∈ coordsOf rowSel, ∀ b ∈ bank \ bankUsed, H b = H j → j < b
  type_full_if_used : ∀ j ∈ coordsOf rowSel, (bank.filter fun b => H b = H j).card = r / 2 ^ t

private theorem seqState_refreshes_lt {F : Type*} [Field F] {t n : ℕ}
    {H : AgreementHypergraph t n} {k' r : ℕ} (st : SeqState F H k' r) : st.refreshes < 2 ^ t := by
  by_contra hge
  have hle : 2 ^ t ≤ st.refreshes := not_lt.mp hge
  have h1 := st.refreshes_bound; have h2 := st.epoch_eq; have h3 := st.hist_le
  have hdiv : r < (r / 2 ^ t + 1) * 2 ^ t := by
    have hm := Nat.mod_lt r (by positivity : 0 < 2 ^ t); have hd := Nat.div_add_mod r (2 ^ t)
    rw [add_mul, one_mul, mul_comm (2 ^ t)] at *; omega
  have hmul : (r / 2 ^ t + 1) * 2 ^ t ≤ st.refreshes * (r / 2 ^ t + 1) := by
    rw [mul_comm st.refreshes]; exact Nat.mul_le_mul_left _ hle
  omega

section
open Classical
private noncomputable def mkFreshSeqState (F : Type*) [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (hist : Finset (Fin n)) (hhist : hist.card ≤ r) (refreshes : ℕ)
    (href : refreshes * (r / 2 ^ t + 1) ≤ hist.card) : SeqState F H k' r := let bank := buildBank H hist r
  let D := hist ∪ bank
  have hbk : bank.card ≤ r := buildBank_card_le H hist r
  have hD : D.card ≤ 2 * r := (Finset.card_union_le hist bank).trans (by omega)
  let spec := rimPolyMatrix_exists_nonsingular_submatrix F ht (weakly_pc_delete hH D hD)
  let rowSel := liftRowSel D (Classical.choose spec)
  have hl := liftRowSel_spec (F := F) D (Classical.choose spec)
    (Classical.choose_spec spec).1 (Classical.choose_spec spec).2
  { hist := hist, hist_le := hhist, bank := bank, bank_le := hbk, bankUsed := ∅, used_sub := Finset.empty_subset _,
    disj_unused_hist := by
      rw [Finset.sdiff_empty]; exact Finset.disjoint_left.mpr fun b hb =>
        (Finset.mem_sdiff.mp (buildBank_subset_sdiff H hist r hb)).2, epochStart := hist.card, epoch_eq := by simp,
    refreshes := refreshes, refreshes_bound := href, rowSel := rowSel, hinj := hl.1, hdet := hl.2.1,
    disj_hist_coords := Finset.disjoint_of_subset_left Finset.subset_union_left hl.2.2, disj_unused_coords := by
      rw [Finset.sdiff_empty]; exact Finset.disjoint_of_subset_left Finset.subset_union_right hl.2.2,
    unused_gt_coords := fun j hj b hb hHb => by
      rw [Finset.sdiff_empty] at hb
      have hjD : j ∉ D := Finset.disjoint_right.mp hl.2.2 hj
      exact buildBank_lt_of_notMem H hist r
        (fun h => hjD (Finset.mem_union_left _ h)) (fun h => hjD (Finset.mem_union_right _ h)) hb hHb,
    type_full_if_used := fun j hj => by
      have hjD : j ∉ D := Finset.disjoint_right.mp hl.2.2 hj
      exact buildBank_type_full_of_outside H hist r
        (fun h => hjD (Finset.mem_union_left _ h)) (fun h => hjD (Finset.mem_union_right _ h)) }

private theorem mkFreshSeqState_refreshes (F : Type*) [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (hist : Finset (Fin n)) (hhist : hist.card ≤ r) (refreshes : ℕ)
    (href : refreshes * (r / 2 ^ t + 1) ≤ hist.card) :
    (mkFreshSeqState F ht hH hist hhist refreshes href).refreshes = refreshes := rfl

/-- Initial online `GetMatrixSequence` state with empty history and empty used bank. -/
noncomputable def initSeqState (F : Type*) [Field F] {t n : ℕ} (ht : 2 ≤ t)
    (H : AgreementHypergraph t n) (k' r : ℕ) (hH : IsWeaklyPartitionConnected (k' + 2 * r) H) :
    SeqState F H k' r := mkFreshSeqState F ht hH ∅ (Nat.zero_le r) 0 (by simp)

/-- Single online step of `AGL24` Algorithm 1 (`GetMatrixSequence`): returns `(nextState, isRefresh)`. -/
noncomputable def stepSeqState {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (st : SeqState F H k' r) (i : Fin n) : SeqState F H k' r × Bool :=
  if hcond : i ∈ coordsOf st.rowSel ∧ i ∉ st.hist ∧ st.hist.card < r then
    let avail := (st.bank \ st.bankUsed).filter fun b => H b = H i
    let hist' := insert i st.hist
    have hhist'_le : hist'.card ≤ r := by rw [Finset.card_insert_of_notMem hcond.2.1]; omega
    have hhist'_eq : hist'.card = st.hist.card + 1 := Finset.card_insert_of_notMem hcond.2.1
    if hav : avail.Nonempty then
      let b₀ := avail.min' hav
      have hb₀_mem : b₀ ∈ avail := Finset.min'_mem avail hav
      have hb₀_sdiff : b₀ ∈ st.bank \ st.bankUsed := (Finset.mem_filter.mp hb₀_mem).1
      have hHb₀ : H b₀ = H i := (Finset.mem_filter.mp hb₀_mem).2
      have hb₀_not_coords : b₀ ∉ coordsOf st.rowSel := Finset.disjoint_left.mp st.disj_unused_coords hb₀_sdiff
      have hsw := swapRowSel_spec (F := F) st.rowSel st.hinj i b₀ hHb₀ hb₀_not_coords
      let rowSel' := swapRowSel st.rowSel i b₀ hHb₀
      have hdet' : ((rimPolyMatrix F H k').submatrix rowSel' id).det ≠ 0 := by
        rw [hsw.2.1]; intro h0
        exact st.hdet ((MvPolynomial.renameEquiv F (Equiv.swap i b₀)).injective (by simpa using h0))
      have hb₀_not_used : b₀ ∉ st.bankUsed := (Finset.mem_sdiff.mp hb₀_sdiff).2
      have hib₀ : i < b₀ := st.unused_gt_coords i hcond.1 b₀ hb₀_sdiff hHb₀
      have hb₀_not_hist : b₀ ∉ st.hist := Finset.disjoint_left.mp st.disj_unused_hist hb₀_sdiff
      ( { hist := hist', hist_le := hhist'_le, bank := st.bank, bank_le := st.bank_le,
          bankUsed := insert b₀ st.bankUsed,
          used_sub := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hb₀_sdiff).1, st.used_sub⟩,
          disj_unused_hist := by
            rw [Finset.disjoint_left]; intro c hc_sdiff hc_h
            have hc_old : c ∈ st.bank \ st.bankUsed := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hc_sdiff).1,
                fun h => (Finset.mem_sdiff.mp hc_sdiff).2 (Finset.mem_insert_of_mem h)⟩
            rcases Finset.mem_insert.mp hc_h with rfl | hch
            · exact Finset.disjoint_left.mp st.disj_unused_coords hc_old hcond.1
            · exact Finset.disjoint_left.mp st.disj_unused_hist hc_old hch, epochStart := st.epochStart,
          epoch_eq := by
            rw [Finset.card_insert_of_notMem hb₀_not_used, hhist'_eq]
            have := st.epoch_eq; omega, refreshes := st.refreshes, refreshes_bound := st.refreshes_bound,
          rowSel := rowSel', hinj := hsw.1, hdet := hdet', disj_hist_coords := by
            rw [Finset.disjoint_left]; intro c hc hcc
            rcases Finset.mem_insert.mp (hsw.2.2 hcc) with rfl | hc_sdiff
            · rcases Finset.mem_insert.mp hc with hcb | hch
              · exact hib₀.ne' hcb
              · exact hb₀_not_hist hch
            · rcases Finset.mem_insert.mp hc with hci | hch
              · exact (Finset.mem_sdiff.mp hc_sdiff).2 (Finset.mem_singleton.mpr hci)
              · exact Finset.disjoint_left.mp st.disj_hist_coords hch
                  (Finset.mem_sdiff.mp hc_sdiff).1, disj_unused_coords := by
            rw [Finset.disjoint_left]; intro c hc hcc
            have hc_b : c ∈ st.bank := (Finset.mem_sdiff.mp hc).1
            have hc_nu : c ∉ insert b₀ st.bankUsed := (Finset.mem_sdiff.mp hc).2
            rcases Finset.mem_insert.mp (hsw.2.2 hcc) with rfl | hc_sdiff
            · exact hc_nu (Finset.mem_insert_self _ _)
            · exact Finset.disjoint_left.mp st.disj_unused_coords
                (Finset.mem_sdiff.mpr ⟨hc_b, fun h => hc_nu (Finset.mem_insert_of_mem h)⟩)
                (Finset.mem_sdiff.mp hc_sdiff).1, unused_gt_coords := fun j hj b hb hHb => by
            have hb_sdiff : b ∈ st.bank \ st.bankUsed := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hb).1, fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem h)⟩
            rcases Finset.mem_insert.mp (hsw.2.2 hj) with rfl | hj_sdiff
            · exact lt_of_le_of_ne
                (Finset.min'_le avail b (Finset.mem_filter.mpr ⟨hb_sdiff, hHb.trans hHb₀⟩))
                (fun (h : b₀ = b) => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert.mpr (Or.inl h.symm)))
            · exact st.unused_gt_coords j (Finset.mem_sdiff.mp hj_sdiff).1 b hb_sdiff hHb,
          type_full_if_used := fun j hj => by
            rcases Finset.mem_insert.mp (hsw.2.2 hj) with rfl | hj_sdiff
            · simp_rw [hHb₀]; exact st.type_full_if_used i hcond.1
            · exact st.type_full_if_used j (Finset.mem_sdiff.mp hj_sdiff).1 }, false )
    else
      have hall_used : st.bank.filter (fun b => H b = H i) ⊆ st.bankUsed := fun b hb => by
        by_contra hbu
        exact hav ⟨b, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hb).1, hbu⟩, (Finset.mem_filter.mp hb).2⟩⟩
      have hr2t : r / 2 ^ t ≤ st.bankUsed.card := by
        rw [← st.type_full_if_used i hcond.1]; exact Finset.card_le_card hall_used
      ( mkFreshSeqState F ht hH hist' hhist'_le (st.refreshes + 1) (by
          rw [Nat.add_mul, Nat.one_mul, hhist'_eq]
          have := st.refreshes_bound; have := st.epoch_eq; omega), true )
  else (st, false)
end

/-- Online matrix sequence (`AGL24` Algorithm 1): replays prefix `pref` to produce the current
state, plus refreshes count. -/
noncomputable def getMatrixSequence (F : Type*) [Field F] {t n : ℕ} (ht : 2 ≤ t)
    (H : AgreementHypergraph t n) (k' r : ℕ) (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (pref : List (Fin n)) : SeqState F H k' r :=
  pref.foldl (fun st i => (stepSeqState ht hH st i).1) (initSeqState F ht H k' r hH)

/-- Step invariant updating `hist`, monotonicity of `refreshes`, and row-swap determinant relation. -/
theorem seqState_step_hist_and_refresh {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (st : SeqState F H k' r) (i : Fin n)
    (hi_coords : i ∈ coordsOf st.rowSel) (hi_hist : i ∉ st.hist) (hlt : st.hist.card < r) :
    let res := stepSeqState ht hH st i
    res.1.hist = insert i st.hist ∧ res.1.hist.card = st.hist.card + 1 ∧ st.refreshes ≤ res.1.refreshes ∧
      (res.2 = false → res.1.refreshes = st.refreshes ∧ ∃ b₀ : Fin n, H b₀ = H i ∧
          i < b₀ ∧ i ∉ coordsOf res.1.rowSel ∧ ((rimPolyMatrix F H k').submatrix res.1.rowSel id).det =
            MvPolynomial.rename (Equiv.swap i b₀)
              ((rimPolyMatrix F H k').submatrix st.rowSel id).det) := by
  classical
  have hcond : i ∈ coordsOf st.rowSel ∧ i ∉ st.hist ∧ st.hist.card < r := ⟨hi_coords, hi_hist, hlt⟩
  dsimp only [stepSeqState]; split_ifs with hav
  · let avail := (st.bank \ st.bankUsed).filter fun b => H b = H i
    have hav' : avail.Nonempty := hav
    let b₀ := avail.min' hav'
    have hb₀_mem : b₀ ∈ avail := Finset.min'_mem avail hav'
    have hb₀_sdiff : b₀ ∈ st.bank \ st.bankUsed := (Finset.mem_filter.mp hb₀_mem).1
    have hHb₀ : H b₀ = H i := (Finset.mem_filter.mp hb₀_mem).2
    have hb₀_not_coords : b₀ ∉ coordsOf st.rowSel := Finset.disjoint_left.mp st.disj_unused_coords hb₀_sdiff
    have hsw := swapRowSel_spec (F := F) st.rowSel st.hinj i b₀ hHb₀ hb₀_not_coords
    have hib₀ : i < b₀ := st.unused_gt_coords i hi_coords b₀ hb₀_sdiff hHb₀
    refine ⟨rfl, Finset.card_insert_of_notMem hi_hist, le_rfl, fun _ => ⟨rfl, b₀, hHb₀, hib₀, ?_, ?_⟩⟩
    · intro hi_in
      rcases Finset.mem_insert.mp (hsw.2.2 hi_in) with hEq | hSdiff
      · exact hib₀.ne hEq
      · exact (Finset.mem_sdiff.mp hSdiff).2 (Finset.mem_singleton_self i)
    · exact hsw.2.1
  · exact ⟨rfl, Finset.card_insert_of_notMem hi_hist, Nat.le_succ _, fun h => by cases h⟩

private theorem stepSeqState_refresh_true {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (st : SeqState F H k' r) (i : Fin n)
    (h : (stepSeqState ht hH st i).2 = true) :
    st.refreshes + 1 ≤ (stepSeqState ht hH st i).1.refreshes := by
  classical
  dsimp only [stepSeqState] at h ⊢; split_ifs at h ⊢
  exact le_rfl

/-- `AGL24` Algorithm 2 (`GetCertificate`): given an evaluation map `α : Fin n → F`, generates a
length-`m` certificate pairing each failing coordinate `i_ℓ` with its epoch index `e_ℓ < 2^t`. -/
noncomputable def getCertificate {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (α : Fin n → F) :
    (m : ℕ) → SeqState F H k' r → Option (Fin m → Fin n × Fin (2 ^ t))
  | 0, _ => some Fin.elim0
  | m + 1, st =>
      let P := ((rimPolyMatrix F H k').submatrix st.rowSel id).det
      (firstZeroCoord P α).bind fun i => let st' := (stepSeqState ht hH st i).1
        (getCertificate ht hH α m st').map fun tail => Fin.cons (i, ⟨st.refreshes, seqState_refreshes_lt st⟩) tail

/-- Completeness and strict epoch/coordinate validity of `AGL24` `getCertificate`. -/
theorem getCertificate_complete_and_valid {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + 2 * r) H)
    (α : Fin n → F) (hker : ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' α *ᵥ g = 0) :
    ∀ (m : ℕ) (st : SeqState F H k' r), m + st.hist.card ≤ r → ∃ out : Fin m → Fin n × Fin (2 ^ t),
        getCertificate ht hH α m st = some out ∧
        Function.Injective (fun j => (out j).1) ∧ (∀ j, (out j).1 ∉ st.hist) ∧
        Monotone (fun j => (out j).2) ∧ (∀ j, st.refreshes ≤ (out j).2.1) ∧ (∀ (j : Fin m) (hj : j.1 + 1 < m),
          (out j).2 = (out ⟨j.1 + 1, hj⟩).2 → (out j).1 < (out ⟨j.1 + 1, hj⟩).1) ∧ (∀ j : Fin m,
          let pref := (List.finRange j.1).map fun q => (out ⟨q.1, q.isLt.trans j.isLt⟩).1
          let st_j := pref.foldl (fun s c => (stepSeqState ht hH s c).1) st
          let P_j := ((rimPolyMatrix F H k').submatrix st_j.rowSel id).det
          firstZeroCoord P_j α = some (out j).1 ∧
            partialEval (out j).1.1 α P_j ≠ 0 ∧ partialEval ((out j).1.1 + 1) α P_j = 0) := by
  intro m
  induction m with
  | zero =>
      intro st _
      exact ⟨Fin.elim0, rfl, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ m ih =>
      intro st hm_le
      let P := ((rimPolyMatrix F H k').submatrix st.rowSel id).det
      have hev0 : MvPolynomial.eval α P = 0 := minor_eval_eq_zero_of_ker_ne_bot α hker st.rowSel
      obtain ⟨i, hi_fzc, hi_ne, hi_eq, _⟩ := firstZeroCoord_eq_some_of_eval_eq_zero st.hdet hev0
      have hi_coords : i ∈ coordsOf st.rowSel := firstZeroCoord_mem_coordsOf st.rowSel hi_ne hi_eq
      have hi_not_hist : i ∉ st.hist := Finset.disjoint_right.mp st.disj_hist_coords hi_coords
      have hst_lt : st.hist.card < r := by omega
      have hstep := seqState_step_hist_and_refresh ht hH st i hi_coords hi_not_hist hst_lt
      let st' := (stepSeqState ht hH st i).1
      have hm_le' : m + st'.hist.card ≤ r := by rw [hstep.2.1]; omega
      obtain ⟨tail, htail_eq, htail_inj, htail_hist, htail_mono, htail_ref, htail_lt, htail_eval⟩ := ih st' hm_le'
      let out : Fin (m + 1) → Fin n × Fin (2 ^ t) := Fin.cons (i, ⟨st.refreshes, seqState_refreshes_lt st⟩) tail
      have hout_eq : getCertificate ht hH α (m + 1) st = some out := by
        simp only [getCertificate, hi_fzc, Option.bind_some, st', htail_eq, Option.map_some, out]
      have hout_inj : Function.Injective (fun j => (out j).1) := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
              simp only [out, Fin.cons_zero, Fin.cons_succ] at hab
              have hmem : (tail b').1 ∈ st'.hist := by rw [← hab, hstep.1]; exact Finset.mem_insert_self i _
              exact absurd hmem (htail_hist b')
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
              simp only [out, Fin.cons_zero, Fin.cons_succ] at hab
              have hmem : (tail a').1 ∈ st'.hist := by rw [hab, hstep.1]; exact Finset.mem_insert_self i _
              exact absurd hmem (htail_hist a')
          | succ b' => exact congrArg Fin.succ (htail_inj hab)
      have hout_hist : ∀ j, (out j).1 ∉ st.hist := fun j => Fin.cases hi_not_hist
          (fun j' hmem => htail_hist j' (by rw [hstep.1]; exact Finset.mem_insert_of_mem hmem)) j
      have hout_mono : Monotone (fun j => (out j).2) := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact le_rfl
          | succ b' => exact hstep.2.2.1.trans (htail_ref b')
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact absurd hab (Nat.not_le_of_gt (Fin.succ_pos a'))
          | succ b' => exact htail_mono (Fin.succ_le_succ_iff.mp hab)
      have hout_ref : ∀ j, st.refreshes ≤ (out j).2.1 := fun j =>
        Fin.cases (le_refl _) (fun j' => hstep.2.2.1.trans (htail_ref j')) j
      have hout_lt : ∀ (j : Fin (m + 1)) (hj : j.1 + 1 < m + 1),
          (out j).2 = (out ⟨j.1 + 1, hj⟩).2 → (out j).1 < (out ⟨j.1 + 1, hj⟩).1 := by
        intro j hj heq_ep
        cases j using Fin.cases with
        | zero =>
            have hmpos : 0 < m := by omega
            have h0_eq : (⟨(0 : Fin (m + 1)).1 + 1, hj⟩ : Fin (m + 1)) = Fin.succ ⟨0, hmpos⟩ := Fin.ext rfl
            rw [h0_eq] at heq_ep ⊢; simp only [out, Fin.cons_zero, Fin.cons_succ] at heq_ep ⊢
            have hep_val : st.refreshes = (tail ⟨0, hmpos⟩).2.1 := congrArg Fin.val heq_ep
            have hfalse : (stepSeqState ht hH st i).2 = false := by
              cases hb : (stepSeqState ht hH st i).2
              · rfl
              · have href_le : st.refreshes + 1 ≤ st'.refreshes := stepSeqState_refresh_true ht hH st i hb
                have := htail_ref ⟨0, hmpos⟩; omega
            obtain ⟨_, b₀, _, hib₀, hi_not_c', hren⟩ := hstep.2.2.2 hfalse
            have hnext_ev := htail_eval ⟨0, hmpos⟩
            simp only [List.finRange_zero, List.map_nil, List.foldl_nil] at hnext_ev
            let i' := (tail ⟨0, hmpos⟩).1
            let P' := ((rimPolyMatrix F H k').submatrix st'.rowSel id).det
            have hnz_P' : partialEval (i.1 + 1) α P' ≠ 0 := by
              have hdeg0' : P'.degreeOf i = 0 := rimSubmatrix_det_degreeOf_eq_zero_of_notMem F st'.rowSel hi_not_c'
              have hple' : (partialEval i.1 α P').degreeOf i = 0 :=
                Nat.eq_zero_of_le_zero ((partialEval_degreeOf_le i.1 α i P').trans (le_of_eq hdeg0'))
              rw [partialEval_succ_eq i α P', substituteCoord_eq_self_of_degreeOf_zero i (α i) hple']
              dsimp [P']; rw [hren, partialEval_rename_swap i.1 le_rfl hib₀.le α P]
              intro h0; exact hi_ne ((MvPolynomial.renameEquiv F (Equiv.swap i b₀)).injective (by simpa using h0))
            by_contra hle_ii'
            rcases eq_or_lt_of_le (not_lt.mp hle_ii') with hieq | hilt
            · rw [← hieq] at hnz_P'; exact hnz_P' hnext_ev.2.2
            · have hle_m : i'.1 + 1 ≤ i.1 + 1 := Nat.le_succ_of_le (Fin.lt_def.mp hilt)
              have h0 : partialEval (i'.1 + 1) α P' ≠ 0 := partialEval_ne_zero_of_succ_ne_zero hle_m α hnz_P'
              dsimp only [P', i'] at h0; exact h0 hnext_ev.2.2
        | succ j' =>
            have hj' : j'.1 + 1 < m := Nat.lt_of_succ_lt_succ hj
            have hsucc_eq : (⟨(Fin.succ j').1 + 1, hj⟩ : Fin (m + 1)) = Fin.succ ⟨j'.1 + 1, hj'⟩ := Fin.ext rfl
            rw [hsucc_eq] at heq_ep ⊢; exact htail_lt j' hj' heq_ep
      have hout_eval : ∀ j : Fin (m + 1),
          let pref := (List.finRange j.1).map fun q => (out ⟨q.1, q.isLt.trans j.isLt⟩).1
          let st_j := pref.foldl (fun s c => (stepSeqState ht hH s c).1) st
          let P_j := ((rimPolyMatrix F H k').submatrix st_j.rowSel id).det
          firstZeroCoord P_j α = some (out j).1 ∧
            partialEval (out j).1.1 α P_j ≠ 0 ∧ partialEval ((out j).1.1 + 1) α P_j = 0 := by
        intro j
        cases j using Fin.cases with
        | zero => simp [out, hi_fzc, hi_ne, hi_eq]
        | succ j' =>
            have hp_eq : ((List.finRange (Fin.succ j').1).map
                  fun q => (out ⟨q.1, q.isLt.trans (Fin.succ j').isLt⟩).1) =
                i :: ((List.finRange j'.1).map fun q => (tail ⟨q.1, q.isLt.trans j'.isLt⟩).1) := by
              change ((List.finRange (j'.1 + 1)).map
                  fun q : Fin (j'.1 + 1) => (out ⟨q.1, q.isLt.trans (Fin.succ j').isLt⟩).1) = _
              rw [List.finRange_succ, List.map_cons, List.map_map]
              exact congrArg₂ (· :: ·) rfl (List.map_congr_left fun q _ => rfl)
            dsimp only; rw [hp_eq, List.foldl_cons]
            exact htail_eval j'
      exact ⟨out, hout_eq, hout_inj, hout_hist, hout_mono, hout_ref, hout_lt, hout_eval⟩

/-- Union bound `(n choose r) * (2 ^ t) ^ r` on valid `AGL24` online certificates. -/
theorem card_agl24_certificates_le (t n r : ℕ) :
    (Finset.univ.filter fun p : (Fin r → Fin n) × (Fin r → Fin (2 ^ t)) => Function.Injective p.1 ∧ Monotone p.2 ∧
        ∀ (j : Fin r) (hj : j.1 + 1 < r), p.2 j = p.2 ⟨j.1 + 1, hj⟩ → p.1 j < p.1 ⟨j.1 + 1, hj⟩).card ≤
      Nat.choose n r * (2 ^ t) ^ r := by
  classical
  let V := Finset.univ.filter fun p : (Fin r → Fin n) × (Fin r → Fin (2 ^ t)) =>
    Function.Injective p.1 ∧ Monotone p.2 ∧ ∀ (j : Fin r) (hj : j.1 + 1 < r),
        p.2 j = p.2 ⟨j.1 + 1, hj⟩ → p.1 j < p.1 ⟨j.1 + 1, hj⟩
  let Target := ((Finset.univ : Finset (Fin n)).powersetCard r).product
    (Finset.univ : Finset (Fin r → Fin (2 ^ t)))
  have hTcard : Target.card = Nat.choose n r * (2 ^ t) ^ r := by
    simp [Target, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin]
  let encode (p : (Fin r → Fin n) × (Fin r → Fin (2 ^ t))) (hp : p ∈ V) :
      Finset (Fin n) × (Fin r → Fin (2 ^ t)) := let T := Finset.univ.image p.1
    have hT : T.card = r := by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hp).2.1, Finset.card_univ, Fintype.card_fin]
    let emb := T.orderEmbOfFin hT
    (T, fun k => p.2 (Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hT k)).choose)
  have henc_mem : ∀ p (hp : p ∈ V), encode p hp ∈ Target := fun p hp => by
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_univ _⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hp).2.1, Finset.card_univ, Fintype.card_fin]
  have henc_inj : ∀ p₁ (hp₁ : p₁ ∈ V) p₂ (hp₂ : p₂ ∈ V),
      encode p₁ hp₁ = encode p₂ hp₂ → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq => by
    have hT_eq : Finset.univ.image p₁.1 = Finset.univ.image p₂.1 := congrArg Prod.fst heq
    have h1spec := (Finset.mem_filter.mp hp₁).2
    have h2spec := (Finset.mem_filter.mp hp₂).2
    have hcol_agree : ∀ j₁ j₂ : Fin r, p₁.1 j₁ = p₂.1 j₂ → p₁.2 j₁ = p₂.2 j₂ := fun j₁ j₂ hj => by
      let T₁ := Finset.univ.image p₁.1
      have hT₁ : T₁.card = r := by rw [Finset.card_image_of_injective _ h1spec.1, Finset.card_univ, Fintype.card_fin]
      let T₂ := Finset.univ.image p₂.1
      have hT₂ : T₂.card = r := by rw [Finset.card_image_of_injective _ h2spec.1, Finset.card_univ, Fintype.card_fin]
      have hx₁ : p₁.1 j₁ ∈ T₁ := Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
      let iso₁ := T₁.orderIsoOfFin hT₁
      let k : Fin r := iso₁.symm ⟨p₁.1 j₁, hx₁⟩
      have hk1 : T₁.orderEmbOfFin hT₁ k = p₁.1 j₁ := congrArg Subtype.val (iso₁.apply_symm_apply ⟨p₁.1 j₁, hx₁⟩)
      have hfk := congrFun (congrArg Prod.snd heq) k
      have hk2 : T₂.orderEmbOfFin hT₂ k = p₁.1 j₁ := by
        have hcongr : ∀ (A B : Finset (Fin n)) (hA : A.card = r) (hB : B.card = r),
            A = B → A.orderEmbOfFin hA = B.orderEmbOfFin hB := fun A B hA hB h => by subst h; rfl
        exact (congrFun (congrArg DFunLike.coe (hcongr T₂ T₁ hT₂ hT₁ hT_eq.symm)) k).trans hk1
      have hc1 : (Finset.mem_image.mp (Finset.orderEmbOfFin_mem T₁ hT₁ k)).choose = j₁ :=
        h1spec.1 ((Finset.mem_image.mp (Finset.orderEmbOfFin_mem T₁ hT₁ k)).choose_spec.2.trans hk1)
      have hc2 : (Finset.mem_image.mp (Finset.orderEmbOfFin_mem T₂ hT₂ k)).choose = j₂ :=
        h2spec.1 (((Finset.mem_image.mp (Finset.orderEmbOfFin_mem T₂ hT₂ k)).choose_spec.2.trans hk2).trans hj)
      dsimp only [encode] at hfk; rwa [hc1, hc2] at hfk
    have hinc : ∀ (p : (Fin r → Fin n) × (Fin r → Fin (2 ^ t))),
        (∀ (j : Fin r) (hj : j.1 + 1 < r), p.2 j = p.2 ⟨j.1 + 1, hj⟩ → p.1 j < p.1 ⟨j.1 + 1, hj⟩) →
        Monotone p.2 → ∀ a b : Fin r, a < b → p.2 a = p.2 b → p.1 a < p.1 b := by
      intro p hp_lt hp_mono a b hab hep
      obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
      induction d generalizing a b with
      | zero => omega
      | succ d ih =>
          have ha1 : a.1 + 1 < r := by have hb_lt := b.isLt; omega
          have heq_a1 : p.2 a = p.2 ⟨a.1 + 1, ha1⟩ := le_antisymm
            (hp_mono (Fin.mk_le_mk.mpr (by omega))) (hep ▸ hp_mono (Fin.mk_le_mk.mpr (by omega)))
          have hlt1 := hp_lt a ha1 heq_a1
          by_cases hd0 : d = 0
          · subst hd0; convert hlt1 using 2; exact Fin.ext (by omega)
          · exact lt_trans hlt1 (ih ⟨a.1 + 1, ha1⟩ b (Fin.mk_lt_mk.mpr (by omega))
              (heq_a1.symm.trans hep) (by show b.1 = a.1 + 1 + d; omega))
    have hinc1 := hinc p₁ h1spec.2.2 h1spec.2.1
    have hinc2 := hinc p₂ h2spec.2.2 h2spec.2.1
    have hprefix : ∀ m : ℕ, ∀ hm : m < r, p₁.1 ⟨m, hm⟩ = p₂.1 ⟨m, hm⟩ ∧ p₁.2 ⟨m, hm⟩ = p₂.2 ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
          intro hm
          have hpre_eq : ∀ (q : ℕ) (hq : q < m),
              p₁.1 ⟨q, lt_trans hq hm⟩ = p₂.1 ⟨q, lt_trans hq hm⟩ := fun q hq => (ih q hq (lt_trans hq hm)).1
          obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin r, p₁.1 ⟨m, hm⟩ = p₂.1 j₂ := by
            have hmem : p₁.1 ⟨m, hm⟩ ∈ Finset.univ.image p₂.1 := by
              rw [← hT_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rcases Finset.mem_image.mp hmem with ⟨j₂, _, hj₂⟩; exact ⟨j₂, hj₂.symm⟩
          obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin r, p₂.1 ⟨m, hm⟩ = p₁.1 j₁ := by
            have hmem : p₂.1 ⟨m, hm⟩ ∈ Finset.univ.image p₁.1 := by
              rw [hT_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rcases Finset.mem_image.mp hmem with ⟨j₁, _, hj₁⟩; exact ⟨j₁, hj₁.symm⟩
          have hj₂_ge : m ≤ j₂.1 := by
            by_contra hlt; push Not at hlt
            have hv := congrArg Fin.val (h1spec.1 (hj₂.trans (hpre_eq j₂.1 hlt).symm))
            dsimp at hv; have := j₂.isLt; omega
          have hj₁_ge : m ≤ j₁.1 := by
            by_contra hlt; push Not at hlt
            have hv := congrArg Fin.val (h2spec.1 (hj₁.trans (hpre_eq j₁.1 hlt)))
            dsimp at hv; have := j₁.isLt; omega
          have hep_eq : p₁.2 ⟨m, hm⟩ = p₂.2 ⟨m, hm⟩ := by
            have h1 := hcol_agree ⟨m, hm⟩ j₂ hj₂
            have h2 := hcol_agree j₁ ⟨m, hm⟩ hj₁.symm
            have hm1 : p₁.2 ⟨m, hm⟩ ≤ p₁.2 j₁ := h1spec.2.1 (Fin.mk_le_mk.mpr hj₁_ge)
            have hm2 : p₂.2 ⟨m, hm⟩ ≤ p₂.2 j₂ := h2spec.2.1 (Fin.mk_le_mk.mpr hj₂_ge)
            omega
          refine ⟨?_, hep_eq⟩
          have hj₁_ep : p₁.2 ⟨m, hm⟩ = p₁.2 j₁ := hep_eq.trans (hcol_agree j₁ ⟨m, hm⟩ hj₁.symm).symm
          have hj₂_ep : p₂.2 ⟨m, hm⟩ = p₂.2 j₂ := hep_eq.symm.trans (hcol_agree ⟨m, hm⟩ j₂ hj₂)
          rcases Nat.eq_or_lt_of_le hj₁_ge with hj1eq | hj1lt
          · exact (congrArg p₁.1 (Fin.ext hj1eq)).trans hj₁.symm
          · rcases Nat.eq_or_lt_of_le hj₂_ge with hj2eq | hj2lt
            · exact hj₂.trans (congrArg p₂.1 (Fin.ext hj2eq.symm))
            · have ha := hinc1 ⟨m, hm⟩ j₁ (Fin.mk_lt_mk.mpr hj1lt) hj₁_ep
              have hb := hinc2 ⟨m, hm⟩ j₂ (Fin.mk_lt_mk.mpr hj2lt) hj₂_ep
              rw [← hj₁] at ha; rw [← hj₂] at hb
              exact absurd (lt_trans ha hb) (lt_irrefl _)
    exact Prod.ext (funext fun j => (hprefix j.1 j.isLt).1) (funext fun j => (hprefix j.1 j.isLt).2)
  have hle := Finset.card_le_card_of_injOn
    (fun x => if hx : x ∈ V then encode x hx else (∅, fun _ => ⟨0, Nat.pow_pos (by omega)⟩)) (fun x hx => by
      simp only [Finset.mem_coe] at hx ⊢; split_ifs with h
      · exact henc_mem x h
      · exact absurd hx h)
    (fun x hx y hy hxy => by
      simp only [Finset.mem_coe] at hx hy; simp only [hx, hy, ↓reduceDIte] at hxy
      exact henc_inj x hx y hy hxy)
  exact hle.trans hTcard.le

section
open Classical
/-- **`AGL24` Bad-Embedding Bound (`Proposition 3.4` + `Lemma 3.11` + `Corollary 3.12`):**
for any weakly `(k' + 2 * r)`-partition-connected hypergraph `H` (`2 ≤ t`) and `S : Finset F`
with `n ≤ S.card`, the embeddings `β : Fin n ↪ ↥S` with `ker (rimMatrix H k' β) ≠ ⊥` satisfy
`bad.card * (S.card - n) ^ r ≤ Nat.choose n r * (2 ^ t) ^ r * ((t - 1) * (k' - 1)) ^ r * |Fin n ↪ ↥S|`. -/
theorem agl24_rim_bad_count_le {F : Type*} [Field F] [DecidableEq F] {t n k' r : ℕ} (ht : 2 ≤ t)
    (S : Finset F) (hnS : n ≤ S.card) {H : AgreementHypergraph t n}
    (hH : IsWeaklyPartitionConnected (k' + 2 * r) H) :
    (Finset.univ.filter fun β : Fin n ↪ ↥S =>
      ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' (fun j => (β j).1) *ᵥ g = 0).card * (S.card - n) ^ r ≤
      Nat.choose n r * (2 ^ t) ^ r * ((t - 1) * (k' - 1)) ^ r * S.card.descFactorial n := by
  classical
  let ValidCerts := Finset.univ.filter fun p : (Fin r → Fin n) × (Fin r → Fin (2 ^ t)) =>
    Function.Injective p.1 ∧ Monotone p.2 ∧ ∀ (j : Fin r) (hj : j.1 + 1 < r),
        p.2 j = p.2 ⟨j.1 + 1, hj⟩ → p.1 j < p.1 ⟨j.1 + 1, hj⟩
  let stFor (p : (Fin r → Fin n) × (Fin r → Fin (2 ^ t))) (j : Fin r) : SeqState F H k' r :=
    getMatrixSequence F ht H k' r hH ((List.finRange j.1).map fun q => p.1 ⟨q.1, q.isLt.trans j.isLt⟩)
  refine bad_poly_family_count_le S hnS ValidCerts (card_agl24_certificates_le t n r)
    Prod.fst (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun p j => ((rimPolyMatrix F H k').submatrix (stFor p j).rowSel id).det)
    (fun p _ j c => (rimSubmatrix_det_degreeOf_le F _ (stFor p j).hinj c).trans
      (Nat.mul_le_mul_right _ (by have := Finset.card_le_univ (H c); rw [Fintype.card_fin] at this; omega)))
    (fun α => (getCertificate ht hH α r (initSeqState F ht H k' r hH)).map fun out =>
      (fun j => (out j).1, fun j => (out j).2))
    (fun α => ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' α *ᵥ g = 0) (fun β hker => ?_)
  obtain ⟨out, hout_eq, hout_inj, _, hout_mono, _, hout_lt, hout_eval⟩ :=
    getCertificate_complete_and_valid ht hH (fun j => (β j).1) hker r
      (initSeqState F ht H k' r hH) (by simp [initSeqState, mkFreshSeqState])
  let p : (Fin r → Fin n) × (Fin r → Fin (2 ^ t)) := (fun j => (out j).1, fun j => (out j).2)
  have hpV : p ∈ ValidCerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout_inj, hout_mono, hout_lt⟩
  exact ⟨p, hpV, by simp [p, hout_eq], fun j => ⟨(hout_eval j).2.1, (hout_eval j).2.2⟩⟩
end

/-- `GZ23` Option-II certificate step: deletes the already seen prefix `pref` directly from
a weakly `(k' + r)`-partition-connected hypergraph without a type bank. -/
noncomputable def gz23StepRowSel {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + r) H)
    (D : Finset (Fin n)) (hD : D.card ≤ r) : Fin (t - 1) × Fin k' → RimRow H :=
  liftRowSel D (Classical.choose (rimPolyMatrix_exists_nonsingular_submatrix F ht (weakly_pc_delete hH D hD)))

private theorem gz23StepRowSel_congr {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + r) H)
    {D₁ D₂ : Finset (Fin n)} (hD₁ : D₁.card ≤ r) (hD₂ : D₂.card ≤ r) (heq : D₁ = D₂) :
    gz23StepRowSel (F := F) ht hH D₁ hD₁ = gz23StepRowSel (F := F) ht hH D₂ hD₂ := by
  subst heq; rfl

/-- Correctness of `gz23StepRowSel`: injective, nonzero minor determinant, disjoint from `D`. -/
theorem gz23StepRowSel_spec {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + r) H)
    (D : Finset (Fin n)) (hD : D.card ≤ r) :
    Function.Injective (gz23StepRowSel (F := F) ht hH D hD) ∧
      ((rimPolyMatrix F H k').submatrix (gz23StepRowSel (F := F) ht hH D hD) id).det ≠ 0 ∧
      Disjoint D (coordsOf (gz23StepRowSel (F := F) ht hH D hD)) := by
  let spec := rimPolyMatrix_exists_nonsingular_submatrix F ht (weakly_pc_delete hH D hD)
  have hspec := Classical.choose_spec spec
  exact liftRowSel_spec (F := F) D (Classical.choose spec) hspec.1 hspec.2

/-- Recursive `GZ23` certificate extractor of length `m` starting from deleted prefix `D`. -/
noncomputable def gz23GetCertificate {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + r) H)
    (α : Fin n → F) :
    (m : ℕ) → (D : Finset (Fin n)) → m + D.card ≤ r → Option (Fin m → Fin n)
  | 0, _, _ => some Fin.elim0
  | m + 1, D, hm =>
      let rowSel := gz23StepRowSel (F := F) ht hH D (by omega)
      let P := ((rimPolyMatrix F H k').submatrix rowSel id).det
      (firstZeroCoord P α).bind fun i => if hiD : i ∉ D then
          (gz23GetCertificate ht hH α m (insert i D) (by
            rw [Finset.card_insert_of_notMem hiD]; omega)).map fun tail => Fin.cons i tail
        else none

/-- Completeness and partial-evaluation validity of `GZ23` recursive certificates. -/
theorem gz23GetCertificate_complete {F : Type*} [Field F] {t n k' r : ℕ} (ht : 2 ≤ t)
    {H : AgreementHypergraph t n} (hH : IsWeaklyPartitionConnected (k' + r) H)
    (α : Fin n → F) (hker : ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' α *ᵥ g = 0) :
    ∀ (m : ℕ) (D : Finset (Fin n)) (hm : m + D.card ≤ r), ∃ out : Fin m → Fin n,
        gz23GetCertificate ht hH α m D hm = some out ∧ Function.Injective out ∧ (∀ j, out j ∉ D) ∧
        ∀ j : Fin m, let D_j : Finset (Fin n) := D ∪ (Finset.univ.filter fun q : Fin m => q < j).image out
          have hDj : D_j.card ≤ r := (Finset.card_union_le _ _).trans (by
              have hc : ((Finset.univ.filter fun q : Fin m => q < j).image out).card ≤ j.1 :=
                Finset.card_image_le.trans (by
                  have him : (Finset.univ.filter fun q : Fin m => q < j).image Fin.val ⊆
                      Finset.range j.1 := fun x hx => by
                    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
                    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hq).2)
                  rw [← Finset.card_image_of_injective _ Fin.val_injective]
                  exact (Finset.card_le_card him).trans_eq (Finset.card_range j.1))
              omega)
          let rowSel := gz23StepRowSel (F := F) ht hH D_j hDj
          let P_j := ((rimPolyMatrix F H k').submatrix rowSel id).det
          partialEval (out j).1 α P_j ≠ 0 ∧ partialEval ((out j).1 + 1) α P_j = 0 := by
  intro m
  induction m with
  | zero =>
      intro D hm
      exact ⟨Fin.elim0, rfl, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ m ih =>
      intro D hm
      have hD : D.card ≤ r := by omega
      let rowSel := gz23StepRowSel (F := F) ht hH D hD
      let P := ((rimPolyMatrix F H k').submatrix rowSel id).det
      have hspec := gz23StepRowSel_spec (F := F) ht hH D hD
      have hev0 : MvPolynomial.eval α P = 0 := minor_eval_eq_zero_of_ker_ne_bot α hker rowSel
      obtain ⟨i, hi_fzc, hi_ne, hi_eq, _⟩ := firstZeroCoord_eq_some_of_eval_eq_zero hspec.2.1 hev0
      have hi_coords : i ∈ coordsOf rowSel := firstZeroCoord_mem_coordsOf rowSel hi_ne hi_eq
      have hiD : i ∉ D := Finset.disjoint_right.mp hspec.2.2 hi_coords
      have hm' : m + (insert i D).card ≤ r := by rw [Finset.card_insert_of_notMem hiD]; omega
      obtain ⟨tail, htail_eq, htail_inj, htail_not, htail_ev⟩ := ih (insert i D) hm'
      refine ⟨Fin.cons i tail, ?_, ?_, ?_, ?_⟩
      · dsimp only [gz23GetCertificate]
        rw [hi_fzc, Option.bind_some]; split_ifs
        rw [htail_eq, Option.map_some]
      · intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
              simp only [Fin.cons_zero, Fin.cons_succ] at hab
              have hmem : tail b' ∈ insert i D := by rw [← hab]; exact Finset.mem_insert_self i D
              exact absurd hmem (htail_not b')
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
              simp only [Fin.cons_zero, Fin.cons_succ] at hab
              have hmem : tail a' ∈ insert i D := by rw [hab]; exact Finset.mem_insert_self i D
              exact absurd hmem (htail_not a')
          | succ b' => exact congrArg Fin.succ (htail_inj hab)
      · exact Fin.cases hiD (fun j' h => htail_not j' (Finset.mem_insert_of_mem h))
      · intro j
        cases j using Fin.cases with
        | zero =>
            simp only [Fin.cons_zero]
            have hDj_eq : D ∪ (Finset.univ.filter fun q : Fin (m + 1) => q < 0).image (Fin.cons i tail) = D := by
              ext x; simp
            rw [gz23StepRowSel_congr ht hH _ hD hDj_eq]; exact ⟨hi_ne, hi_eq⟩
        | succ j' =>
            have hDj_eq : D ∪ (Finset.univ.filter fun q : Fin (m + 1) => q < Fin.succ j').image
                (Fin.cons i tail) = insert i D ∪ (Finset.univ.filter fun q : Fin m => q < j').image tail := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro (hxD | ⟨q, hq, hqx⟩)
                · exact Or.inl (Or.inr hxD)
                · cases q using Fin.cases with
                  | zero => exact Or.inl (Or.inl hqx.symm)
                  | succ q' => exact Or.inr ⟨q', Fin.succ_lt_succ_iff.mp hq, hqx⟩
              · rintro ((rfl | hxD) | ⟨q', hq', hqx⟩)
                · exact Or.inr ⟨0, Fin.succ_pos j', rfl⟩
                · exact Or.inl hxD
                · exact Or.inr ⟨Fin.succ q', Fin.succ_lt_succ_iff.mpr hq', hqx⟩
            have hev := htail_ev j'
            dsimp only at hev ⊢
            rw [gz23StepRowSel_congr ht hH _ _ hDj_eq]; exact hev

section
open Classical
/-- **`GZ23` Bad-Embedding Bound (`n^r` tuples):** under `IsWeaklyPartitionConnected (k' + r) H`,
`bad.card * (S.card - n) ^ r ≤ n ^ r * ((t - 1) * (k' - 1)) ^ r * |Fin n ↪ ↥S|`. -/
theorem gz23_rim_bad_count_le {F : Type*} [Field F] [DecidableEq F] {t n k' r : ℕ} (ht : 2 ≤ t)
    (S : Finset F) (hnS : n ≤ S.card) {H : AgreementHypergraph t n}
    (hH : IsWeaklyPartitionConnected (k' + r) H) :
    (Finset.univ.filter fun β : Fin n ↪ ↥S =>
      ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' (fun j => (β j).1) *ᵥ g = 0).card * (S.card - n) ^ r ≤
      n ^ r * ((t - 1) * (k' - 1)) ^ r * S.card.descFactorial n := by
  classical
  let Injs := Finset.univ.filter fun p : Fin r → Fin n => Function.Injective p
  have hInjs_le : Injs.card ≤ n ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_fin])
  let rowSelFor (p : Fin r → Fin n) (j : Fin r) : Fin (t - 1) × Fin k' → RimRow H :=
    let D_j := ∅ ∪ (Finset.univ.filter fun q : Fin r => q < j).image p
    have hDj : D_j.card ≤ r := by
      dsimp only [D_j]; rw [Finset.empty_union]
      exact Finset.card_image_le.trans (by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun q : Fin r => q < j))
    gz23StepRowSel (F := F) ht hH D_j hDj
  refine bad_poly_family_count_le S hnS Injs hInjs_le
    (fun p => p) (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p j => ((rimPolyMatrix F H k').submatrix (rowSelFor p j) id).det)
    (fun p _ j c => (rimSubmatrix_det_degreeOf_le F _
      (gz23StepRowSel_spec (F := F) ht hH _ _).1 c).trans
      (Nat.mul_le_mul_right _ (by have := Finset.card_le_univ (H c); rw [Fintype.card_fin] at this; omega)))
    (fun α => gz23GetCertificate ht hH α r ∅ (by simp))
    (fun α => ∃ g : Fin (t - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H k' α *ᵥ g = 0) (fun β hker => ?_)
  obtain ⟨out, hout_eq, hout_inj, _, hout_ev⟩ :=
    gz23GetCertificate_complete ht hH (fun j => (β j).1) hker r ∅ (by simp)
  exact ⟨out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout_inj⟩, hout_eq, hout_ev⟩
end

end AGL24OnlineAlgorithm

/-! ## Section 3C: `GZ23` Quadratic-Field & `AGL24` Linear-Field List-Decoding Capacity -/

section MainCapacityTheorems

private theorem choose_le_two_pow : ∀ n r : ℕ, Nat.choose n r ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by simp; exact Nat.one_le_pow (n + 1) 2 (by omega)
  | n + 1, r + 1 =>
      by
      rw [Nat.choose_succ_succ, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (choose_le_two_pow n r) (choose_le_two_pow n (r + 1))

private theorem nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by omega
  | n + 1 =>
      by
      have ih := nat_le_two_pow n
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem nat_add_one_le_two_pow : ∀ L : ℕ, 2 ≤ L → L + 1 ≤ 2 ^ L
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | L + 3, _ =>
      by
      have ih := nat_add_one_le_two_pow (L + 2) (by omega)
      have hp : 1 ≤ 2 ^ (L + 2) := Nat.one_le_pow (L + 2) 2 (by omega)
      rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem realization_yields_weakly_pc {F : Type*} [Field F] [DecidableEq F]
    {L k' n rad s : ℕ} (hL : 1 ≤ L) (hk' : k' ≤ n)
    {α : Fin n → F} (_hα : Function.Injective α)
    (hSlack : (L + 1) * rad ≤ L * (n - k' - s)) (hs_le : k' + s ≤ n)
    (y : Fin n → F) (S : Finset (Fin n → F))
    (hS : ∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) (hgt : ¬ S.card ≤ L) :
    ∃ (t' : ℕ), 2 ≤ t' ∧ t' ≤ L + 1 ∧ ∃ H' : AgreementHypergraph t' n, IsWeaklyPartitionConnected (k' + s) H' ∧
        ∃ g : Fin (t' - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H' k' α *ᵥ g = 0 := by
  classical
  have hL1 : L + 1 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hL1
  let eT : Fin (L + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hTcard])).symm
  let c : Fin (L + 1) → Fin n → F := fun r => (eT r).1
  have hc_inj : Function.Injective c := fun a b h => eT.injective (Subtype.ext h)
  have hpoly : ∀ r : Fin (L + 1), ∃ p : F[X], PolyLt k' p ∧ ∀ j : Fin n, c r j = p.eval (α j) :=
    fun r => (mem_rsEvalCode_iff α (c r)).mp (hS (c r) (hTS (eT r).2)).1
  choose p hp_lt hp_ev using hpoly
  let f : Fin (L + 1) → Fin k' → F := fun r d => (p r).coeff d.1
  have hf_inj : Function.Injective f := fun a b hab => hc_inj (funext fun j => by
    rw [hp_ev a j, hp_ev b j]
    have hpeq : p a = p b := by
      rw [poly_eq_sum_lt (hp_lt a), poly_eq_sum_lt (hp_lt b)]
      exact Finset.sum_congr rfl fun d _ => by
        have habd := congrFun hab d; dsimp [f] at habd; rw [habd]
    rw [hpeq])
  have hf_sum : ∀ r : Fin (L + 1), ∀ j : Fin n, (∑ d : Fin k', f r d * α j ^ d.1) = c r j := fun r j => by
    rw [hp_ev r j, poly_eq_sum_lt (hp_lt r), Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun d _ => by simp [f]
  let H : AgreementHypergraph (L + 1) n := fun j => Finset.univ.filter fun r : Fin (L + 1) =>
    (∑ d : Fin k', f r d * α j ^ d.1) = y j
  have hswap_cnt : (∑ j : Fin n, (H j).card) = ∑ r : Fin (L + 1), (n - hammingDist y (c r)) := by
    have h1 : (∑ j : Fin n, (H j).card) = ∑ j : Fin n, ∑ r : Fin (L + 1),
        if c r j = y j then 1 else 0 := Finset.sum_congr rfl fun j _ => by
      dsimp [H]; simp_rw [hf_sum]; rw [Finset.card_filter]
    have h2 : (∑ r : Fin (L + 1), (n - hammingDist y (c r))) =
        ∑ r : Fin (L + 1), ∑ j : Fin n, if c r j = y j then 1 else 0 := Finset.sum_congr rfl fun r _ => by
        let A := Finset.univ.filter fun j : Fin n => c r j = y j
        let B := Finset.univ.filter fun j : Fin n => y j ≠ c r j
        have hd : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB =>
          (Finset.mem_filter.mp hjB).2 (Finset.mem_filter.mp hjA).2.symm
        have hu : A ∪ B = Finset.univ := by
          ext j; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro ((eq_or_ne (c r j) (y j)).imp id Ne.symm)
        have hsum_ab := Finset.card_union_of_disjoint hd
        rw [hu, Finset.card_univ, Fintype.card_fin] at hsum_ab
        have hB : B.card = hammingDist y (c r) := rfl
        have hA : A.card = ∑ j : Fin n, if c r j = y j then 1 else 0 := by dsimp [A]; rw [Finset.card_filter]
        omega
    rw [h1, h2, Finset.sum_comm]
  have hagree_ge : (L + 1) * (n - rad) ≤ ∑ j : Fin n, (H j).card := by
    rw [hswap_cnt]
    calc (L + 1) * (n - rad) = ∑ _r : Fin (L + 1), (n - rad) := by simp
      _ ≤ ∑ r : Fin (L + 1), (n - hammingDist y (c r)) := Finset.sum_le_sum fun r _ => by
          have := (hS (c r) (hTS (eT r).2)).2; omega
  have hwt_int : ((L * (k' + s) : ℕ) : ℤ) ≤ (hgWeight H : ℤ) := by
    have hge : ∀ j : Fin n, ((H j).card : ℤ) - 1 ≤ (((H j).card - 1 : ℕ) : ℤ) := fun j => by
      cases (H j).card <;> simp
    have hsum1 : ∑ j : Fin n, ((H j).card : ℤ) - (n : ℤ) ≤ (hgWeight H : ℤ) := by
      calc ∑ j : Fin n, ((H j).card : ℤ) - (n : ℤ)
          = ∑ j : Fin n, (((H j).card : ℤ) - 1) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ j : Fin n, (((H j).card - 1 : ℕ) : ℤ) := Finset.sum_le_sum fun j _ => hge j
        _ = (hgWeight H : ℤ) := by simp [hgWeight, Nat.cast_sum]
    have hag_z : ((L + 1 : ℤ) * ((n : ℤ) - (rad : ℤ))) ≤ ∑ j : Fin n, ((H j).card : ℤ) := by
      by_cases hrad : rad ≤ n
      · have hag' : (((L + 1) * (n - rad) : ℕ) : ℤ) ≤ ∑ j : Fin n, ((H j).card : ℤ) := by
          rw [← Nat.cast_sum]; exact_mod_cast hagree_ge
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hrad] at hag'
      · have hn1 : ((L + 1 : ℤ) * ((n : ℤ) - (rad : ℤ))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        exact hn1.trans (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
    have hsl_z : ((L + 1 : ℤ) * (rad : ℤ)) ≤ (L : ℤ) * ((n : ℤ) - (k' : ℤ) - (s : ℤ)) := by
      have hcast : (((L + 1) * rad : ℕ) : ℤ) ≤ ((L * (n - k' - s) : ℕ) : ℤ) := by exact_mod_cast hSlack
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        Nat.cast_sub (by omega : s ≤ n - k'), Nat.cast_sub hk'] at hcast
      linarith
    have hfin : (L : ℤ) * ((k' : ℤ) + (s : ℤ)) ≤ (L + 1 : ℤ) * ((n : ℤ) - (rad : ℤ)) - (n : ℤ) := by nlinarith
    push_cast at hfin ⊢; omega
  have hwt : ((L + 1) - 1) * (k' + s) ≤ hgWeight H := by rw [Nat.add_sub_cancel]; exact_mod_cast hwt_int
  obtain ⟨I, e, hI2, hIpc⟩ := partition_extraction (L + 1) n (k' + s) (by omega) H hwt
  let H' := induceHypergraph e H
  have hI_le : I.card ≤ L + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ I
  let f' : Fin I.card → Fin k' → F := fun u => f (e u).1
  have hf'_inj : Function.Injective f' := fun a b h => e.injective (Subtype.ext (hf_inj h))
  have hreal' : ∀ j : Fin n, ∀ u ∈ H' j, (∑ d : Fin k', f' u d * α j ^ d.1) = y j :=
    fun j u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
  obtain ⟨g, hg_ne, hg_mul⟩ := rimMatrix_ker_ne_bot_of_realization hI2 H' α f' hf'_inj y hreal'
  exact ⟨I.card, hI2, hI_le, H', hIpc, g, hg_ne, hg_mul⟩

private theorem rs_one_branch (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k' n rad : ℕ} (hkn : k' ≤ n) (hnq : n ≤ Fintype.card F) {ε : ℚ} (hε0 : 0 < ε)
    (hrad : (rad : ℚ) ≤ ((1 : ℚ) / ((1 : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ))) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ 1 := by
  classical
  have hcard : 0 < Fintype.card (Fin n ↪ ↥(Finset.univ : Finset F)) := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Finset.card_univ]
    exact Nat.descFactorial_pos.mpr (by simpa [Fintype.card_fin] using hnq)
  obtain ⟨β⟩ := Fintype.card_pos_iff.mp hcard
  refine ⟨fun j => (β j).1, fun a b h => β.injective (Subtype.ext h), fun y S hS => ?_⟩
  have h2r : 2 * rad ≤ n - k' := by
    have hp : (0 : ℚ) < (1 : ℚ) + 1 := by norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ hp] at hrad
    have hn0 : (0 : ℚ) ≤ ε * (n : ℚ) := mul_nonneg hε0.le (Nat.cast_nonneg n)
    exact_mod_cast (show ((2 * rad : ℕ) : ℚ) ≤ ((n - k' : ℕ) : ℚ) by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hkn]; linarith)
  exact rs_one_list_decodable_deterministic hkn (fun a b h => β.injective (Subtype.ext h)) h2r y S hS

open Classical in
private theorem exists_rs_of_rim_prefactor (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {L k' n rad s r C : ℕ} (hL2 : 2 ≤ L) (hkn : k' ≤ n) (hnq : n ≤ Fintype.card F)
    {ε : ℚ} (hrad : (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)))
    (hs_le_en : (s : ℚ) ≤ ε * (n : ℚ)) (hs_le : k' + s ≤ n) (_hr_pos : 0 < r)
    (hper : ∀ t' ∈ Finset.Ico 2 (L + 2), ∀ H' : AgreementHypergraph t' n, IsWeaklyPartitionConnected (k' + s) H' →
      (Finset.univ.filter fun β : Fin n ↪ ↥(Finset.univ : Finset F) => ∃ g : Fin (t' - 1) × Fin k' → F, g ≠ 0 ∧
          rimMatrix H' k' (fun j => (β j).1) *ᵥ g = 0).card * (Fintype.card F - n) ^ r ≤
        C * (Fintype.card F).descFactorial n)
    (hcoef : L * 2 ^ ((L + 1) * n) * C < (Fintype.card F - n) ^ r) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L := by
  classical
  let q := Fintype.card F; let qn := q - n
  have hqn_r_pos : 0 < qn ^ r := Nat.lt_of_le_of_lt (Nat.zero_le _) hcoef
  have hSlack : (L + 1) * rad ≤ L * (n - k' - s) := by
    have hp : (0 : ℚ) < (L : ℚ) + 1 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hp] at hrad
    exact_mod_cast (show (((L + 1) * rad : ℕ) : ℚ) ≤ ((L * (n - k' - s) : ℕ) : ℚ) by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        Nat.cast_sub (by omega : s ≤ n - k'), Nat.cast_sub hkn]; nlinarith)
  let BadAt (t' : ℕ) := (Finset.univ.filter fun H' : AgreementHypergraph t' n =>
      IsWeaklyPartitionConnected (k' + s) H').biUnion fun H' =>
    Finset.univ.filter fun β : Fin n ↪ ↥(Finset.univ : Finset F) =>
      ∃ g : Fin (t' - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H' k' (fun j => (β j).1) *ᵥ g = 0
  have hBadAt : ∀ t' ∈ Finset.Ico 2 (L + 2), (BadAt t').card * L < q.descFactorial n := fun t' ht' => by
    have ht'L : t' ≤ L + 1 := by have := (Finset.mem_Ico.mp ht').2; omega
    let Hs := Finset.univ.filter fun H' : AgreementHypergraph t' n => IsWeaklyPartitionConnected (k' + s) H'
    have hHs : Hs.card ≤ 2 ^ ((L + 1) * n) := by
      calc Hs.card ≤ Fintype.card (AgreementHypergraph t' n) := Finset.card_le_univ _
        _ = 2 ^ (t' * n) := by
            dsimp [AgreementHypergraph]; simp_rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul]
        _ ≤ 2 ^ ((L + 1) * n) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n ht'L)
    have hbi : (BadAt t').card * qn ^ r ≤ 2 ^ ((L + 1) * n) * C * q.descFactorial n := by
      calc (BadAt t').card * qn ^ r
          ≤ (∑ H' ∈ Hs, (Finset.univ.filter fun β : Fin n ↪ ↥(Finset.univ : Finset F) =>
              ∃ g : Fin (t' - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H' k' (fun j => (β j).1) *ᵥ g = 0).card) * qn ^ r :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ H' ∈ Hs, _ * qn ^ r := Finset.sum_mul _ _ _
        _ ≤ ∑ _H' ∈ Hs, C * q.descFactorial n :=
              Finset.sum_le_sum fun H' hH' => hper t' ht' H' (Finset.mem_filter.mp hH').2
        _ = Hs.card * (C * q.descFactorial n) := by simp
        _ ≤ 2 ^ ((L + 1) * n) * (C * q.descFactorial n) := Nat.mul_le_mul_right _ hHs
        _ = 2 ^ ((L + 1) * n) * C * q.descFactorial n := by ring
    have hmul : ((BadAt t').card * L) * qn ^ r < q.descFactorial n * qn ^ r := by
      calc ((BadAt t').card * L) * qn ^ r = L * ((BadAt t').card * qn ^ r) := by ring
        _ ≤ L * (2 ^ ((L + 1) * n) * C * q.descFactorial n) := Nat.mul_le_mul_left L hbi
        _ = (L * 2 ^ ((L + 1) * n) * C) * q.descFactorial n := by ring
        _ < qn ^ r * q.descFactorial n := Nat.mul_lt_mul_of_pos_right hcoef (Nat.descFactorial_pos.mpr hnq)
        _ = q.descFactorial n * qn ^ r := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  let Bad := (Finset.Ico 2 (L + 2)).biUnion BadAt
  have hsum_lt : Bad.card * L < L * q.descFactorial n := by
    calc Bad.card * L ≤ (∑ t' ∈ Finset.Ico 2 (L + 2), (BadAt t').card) * L :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ t' ∈ Finset.Ico 2 (L + 2), (BadAt t').card * L := Finset.sum_mul _ _ _
      _ < ∑ _t' ∈ Finset.Ico 2 (L + 2), q.descFactorial n :=
            Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ hBadAt
      _ = L * q.descFactorial n := by
            have hIco : (Finset.Ico 2 (L + 2)).card = L := by rw [Nat.card_Ico]; omega
            rw [Finset.sum_const, hIco, nsmul_eq_mul, Nat.cast_id]
  have hBad_lt : Bad.card < (Finset.univ : Finset (Fin n ↪ ↥(Finset.univ : Finset F))).card := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Finset.card_univ, Fintype.card_fin]
    have hmul' : L * Bad.card < L * q.descFactorial n := by linarith
    exact Nat.lt_of_mul_lt_mul_left hmul'
  obtain ⟨β, hβ⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bad)]; omega)
  let α : Fin n → F := fun j => (β j).1
  have hα_inj : Function.Injective α := fun a b h => β.injective (Subtype.ext h)
  refine ⟨α, hα_inj, fun y S hS => ?_⟩
  by_contra hgt
  obtain ⟨t', ht'2, ht'L, H', hH'pc, g, hg_ne, hg_mul⟩ :=
    realization_yields_weakly_pc (by omega : 1 ≤ L) hkn hα_inj hSlack hs_le y S hS hgt
  exact (Finset.mem_sdiff.mp hβ).2 (Finset.mem_biUnion.mpr ⟨t', Finset.mem_Ico.mpr ⟨ht'2, by omega⟩,
    Finset.mem_biUnion.mpr ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'pc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_ne, hg_mul⟩⟩⟩)

open Classical in
private theorem exists_rs_small_regime (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {L k' n rad : ℕ} (hL2 : 2 ≤ L) (hkn : k' ≤ n) (hnq : n ≤ Fintype.card F) {ε : ℚ} (hε0 : 0 < ε)
    (hrad : (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)))
    (hcoef : L * 2 ^ ((L + 1) * n) * (n * ((L + 1) * (k' - 1))) < Fintype.card F - n) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L := by
  refine exists_rs_of_rim_prefactor (r := 1) (C := n * ((L + 1) * (k' - 1)))
    F hL2 hkn hnq hrad (by positivity) (by omega) zero_lt_one ?_ (by simpa [pow_one] using hcoef)
  intro t' ht' H' hH'
  have ht'2 : 2 ≤ t' := (Finset.mem_Ico.mp ht').1
  have ht'L : t' ≤ L + 1 := by have := (Finset.mem_Ico.mp ht').2; omega
  obtain ⟨rowSel, hinj, hdet⟩ := rimPolyMatrix_exists_nonsingular_submatrix F ht'2 hH'
  let P := ((rimPolyMatrix F H' k').submatrix rowSel id).det
  have hdeg : ∀ c : Fin n, P.degreeOf c ≤ (L + 1) * (k' - 1) := fun c =>
    (rimSubmatrix_det_degreeOf_le F rowSel hinj c).trans
      (Nat.mul_le_mul_right _ (by have := Finset.card_le_univ (H' c); rw [Fintype.card_fin] at this; omega))
  have hsub : (Finset.univ.filter fun β : Fin n ↪ ↥(Finset.univ : Finset F) =>
        ∃ g : Fin (t' - 1) × Fin k' → F, g ≠ 0 ∧ rimMatrix H' k' (fun j => (β j).1) *ᵥ g = 0) ⊆
      Finset.univ.filter fun β : Fin n ↪ ↥(Finset.univ : Finset F) =>
        MvPolynomial.eval (fun j => (β j).1) P = 0 := fun β hβ => by
    rw [Finset.mem_filter] at hβ ⊢; exact ⟨hβ.1, minor_eval_eq_zero_of_ker_ne_bot _ hβ.2 rowSel⟩
  have hb := bad_minor_count_le (Finset.univ : Finset F) (by simpa using hnq) hdet hdeg
  rw [Finset.card_univ] at hb; simpa only [pow_one] using (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans hb

/-- **`GZ23` Quadratic-Field List-Decoding Capacity Theorem (*FOCS '23*):** over any finite
field `F` with `|F| ≥ n + L · k' · n · 2^{⌊3 (L + 1) / ε⌋ + 3}`, there exists an injective
evaluation map `α : Fin n → F` whose plain `[n, k']` Reed–Solomon evaluation code is
`((L / (L + 1)) · (1 - R - ε), L)` list-decodable. Note `k' ≤ n` makes the bound `O_{L, ε}(n²)`. -/
theorem gz23_poly_field_randomized_rs_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {L k' n rad : ℕ} (hL : 1 ≤ L) (hk' : 1 ≤ k') (hkn : k' ≤ n) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrad : (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)))
    (hq : n + L * k' * n * 2 ^ (Nat.floor (3 * ((L : ℚ) + 1) / ε) + 3) ≤ Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L := by
  let q := Fintype.card F; have hnq : n ≤ q := by omega
  by_cases hL1 : L = 1
  · subst hL1; exact rs_one_branch F hkn hnq hε0 (by simpa using hrad)
  · have hL2 : 2 ≤ L := by omega
    have hn1 : 1 ≤ n := by omega
    let M := Nat.floor (3 * ((L : ℚ) + 1) / ε) + 3; let qn := q - n
    have hqn_ge : L * k' * n * 2 ^ M ≤ qn := by dsimp [qn, M]; omega
    have hrad_neg : 0 ≤ (n : ℚ) - (k' : ℚ) - ε * (n : ℚ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hrad
      have hLpos : (0 : ℚ) < L := by positivity
      exact (mul_nonneg_iff_of_pos_left hLpos).mp (by nlinarith)
    by_cases hsmall : ε * (n : ℚ) < 2
    · refine exists_rs_small_regime F hL2 hkn hnq hε0 hrad ?_
      have hexp : (L + 1) * n + L ≤ M := by
        have h1 : ((L : ℚ) + 1) * (ε * (n : ℚ)) < ((L : ℚ) + 1) * 2 := mul_lt_mul_of_pos_left hsmall (by positivity)
        have h2 : (L : ℚ) * ε ≤ (L : ℚ) := mul_le_of_le_one_right (by positivity) hε1
        have hq1 : (((L + 1) * n + L : ℕ) : ℚ) * ε < 3 * ((L : ℚ) + 1) := by
          have hr : (((L + 1) * n + L : ℕ) : ℚ) * ε = (L : ℚ) * ε + ((L : ℚ) + 1) * (ε * (n : ℚ)) := by
            push_cast; ring
          rw [hr]; linarith
        exact (Nat.le_floor ((lt_div_iff₀ hε0).mpr hq1).le).trans (Nat.le_add_right _ 3)
      have hpM : 0 < 2 ^ M := Nat.pow_pos (by omega)
      calc L * 2 ^ ((L + 1) * n) * (n * ((L + 1) * (k' - 1)))
          ≤ L * 2 ^ ((L + 1) * n) * (n * (2 ^ L * (k' - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_right _ (nat_add_one_le_two_pow L hL2)))
        _ = L * (k' - 1) * n * (2 ^ L * 2 ^ ((L + 1) * n)) := by ring
        _ ≤ L * (k' - 1) * n * 2 ^ M := by
              rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        _ < L * k' * n * 2 ^ M := Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hk' zero_lt_one) (by omega)) hn1) hpM
        _ ≤ qn := hqn_ge
    · have hlarge : 2 ≤ ε * (n : ℚ) := not_lt.mp hsmall
      obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = Nat.floor (ε * (n : ℚ)) := ⟨_, rfl⟩
      have hr2 : 2 ≤ r := hr_def ▸ Nat.le_floor hlarge
      have hr_le : (r : ℚ) ≤ ε * (n : ℚ) := hr_def ▸ Nat.floor_le (by positivity)
      have hs_le : k' + r ≤ n := by exact_mod_cast (show ((k' + r : ℕ) : ℚ) ≤ (n : ℚ) by push_cast; linarith)
      refine exists_rs_of_rim_prefactor (r := r) (C := n ^ r * (L * (k' - 1)) ^ r)
        F hL2 hkn hnq hrad hr_le hs_le (by omega) (fun t' ht' H' hH' => ?_) ?_
      · have ht'2 : 2 ≤ t' := (Finset.mem_Ico.mp ht').1
        have ht'L : t' ≤ L + 1 := by have := (Finset.mem_Ico.mp ht').2; omega
        have hb := gz23_rim_bad_count_le ht'2 (Finset.univ : Finset F) (by simpa using hnq) hH'
        rw [Finset.card_univ] at hb
        refine le_trans (Nat.mul_le_mul_right ((Fintype.card F - n) ^ r) (Finset.card_le_card ?_)) (hb.trans ?_)
        · intro β hβ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢; exact hβ
        · exact Nat.mul_le_mul_right ((Fintype.card F).descFactorial n)
            (Nat.mul_le_mul_left (n ^ r) (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : t' - 1 ≤ L)) r))
      · have hexp : L + (L + 1) * n ≤ M * r := by
          have hf1 : ε * (n : ℚ) < (r : ℚ) + 1 := hr_def ▸ Nat.lt_floor_add_one _
          have hf2' : 3 * ((L : ℚ) + 1) < (M : ℚ) * ε := (div_lt_iff₀ hε0).mp (by
            have hlt := Nat.lt_floor_add_one (3 * ((L : ℚ) + 1) / ε); dsimp [M]; push_cast; linarith)
          have hqA1 : (L : ℚ) * ε ≤ (L : ℚ) := mul_le_of_le_one_right (by positivity) hε1
          have hqA2 : ((L : ℚ) + 1) * (ε * (n : ℚ)) < ((L : ℚ) + 1) * ((r : ℚ) + 1) :=
            mul_lt_mul_of_pos_left hf1 (by positivity)
          have hqA3 : (L : ℚ) + ((L : ℚ) + 1) * ((r : ℚ) + 1) < 3 * ((L : ℚ) + 1) * (r : ℚ) := by
            have hL2q : (2 : ℚ) ≤ L := Nat.ofNat_le_cast.mpr hL2
            have hr2q : (2 : ℚ) ≤ r := Nat.ofNat_le_cast.mpr hr2
            nlinarith
          have hqA : ((L + (L + 1) * n : ℕ) : ℚ) * ε < 3 * ((L : ℚ) + 1) * (r : ℚ) := by
            have hr : ((L + (L + 1) * n : ℕ) : ℚ) * ε = (L : ℚ) * ε + ((L : ℚ) + 1) * (ε * (n : ℚ)) := by
              push_cast; ring
            rw [hr]; linarith
          have hqB : 3 * ((L : ℚ) + 1) * (r : ℚ) < ((M * r : ℕ) : ℚ) * ε := by
            have := mul_lt_mul_of_pos_right hf2' (by positivity : (0 : ℚ) < r); push_cast; linarith
          exact le_of_lt (by exact_mod_cast lt_of_mul_lt_mul_right (hqA.trans hqB) hε0.le)
        have hpos_pre : 0 < (2 ^ M) ^ r * n ^ r * L ^ r := by positivity
        calc L * 2 ^ ((L + 1) * n) * (n ^ r * (L * (k' - 1)) ^ r)
            ≤ 2 ^ L * 2 ^ ((L + 1) * n) * (n ^ r * (L ^ r * (k' - 1) ^ r)) := by
                rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nat_le_two_pow L))
          _ = 2 ^ (L + (L + 1) * n) * n ^ r * L ^ r * (k' - 1) ^ r := by rw [pow_add]; ring
          _ ≤ (2 ^ M) ^ r * n ^ r * L ^ r * (k' - 1) ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hexp)))
          _ < (2 ^ M) ^ r * n ^ r * L ^ r * k' ^ r :=
                Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.sub_lt hk' zero_lt_one) (by omega)) hpos_pre
          _ = (L * k' * n * 2 ^ M) ^ r := by repeat rw [← mul_pow]; ring_nf
          _ ≤ qn ^ r := Nat.pow_le_pow_left hqn_ge r

/-- **`AGL24` Linear-Field List-Decoding Capacity Theorem (*STOC '24*):** over any finite field
`F` with linear field size `|F| ≥ n + k' · 2^{⌊10 · L / ε⌋}`, there exists an injective
evaluation map `α : Fin n → F` whose plain `[n, k']` Reed–Solomon evaluation code is
`((L / (L + 1)) · (1 - R - ε), L)` list-decodable. -/
theorem agl24_linear_field_randomized_rs_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {L k' n rad : ℕ} (hL : 1 ≤ L) (hk' : 1 ≤ k') (hkn : k' ≤ n) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrad : (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)))
    (hq : n + k' * 2 ^ (Nat.floor (10 * (L : ℚ) / ε)) ≤ Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L := by
  let q := Fintype.card F; have hnq : n ≤ q := by omega
  by_cases hL1 : L = 1
  · subst hL1; exact rs_one_branch F hkn hnq hε0 (by simpa using hrad)
  · have hL2 : 2 ≤ L := by omega
    let E := Nat.floor (10 * (L : ℚ) / ε); let qn := q - n
    have hqn_ge : k' * 2 ^ E ≤ qn := by dsimp [qn, E]; omega
    have hrad_neg : 0 ≤ (n : ℚ) - (k' : ℚ) - ε * (n : ℚ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hrad
      have hLpos : (0 : ℚ) < L := by positivity
      exact (mul_nonneg_iff_of_pos_left hLpos).mp (by nlinarith)
    by_cases hsmall : ε * (n : ℚ) < 4
    · refine exists_rs_small_regime F hL2 hkn hnq hε0 hrad ?_
      have hexp : 2 * L + (L + 2) * n ≤ E := by
        have h1 : ((L : ℚ) + 2) * (ε * (n : ℚ)) < ((L : ℚ) + 2) * 4 := mul_lt_mul_of_pos_left hsmall (by positivity)
        have h2 : 2 * (L : ℚ) * ε ≤ 2 * (L : ℚ) := mul_le_of_le_one_right (by positivity) hε1
        have hL2q : (2 : ℚ) ≤ L := by exact_mod_cast hL2
        have hq1 : (((2 * L + (L + 2) * n : ℕ) : ℚ)) * ε < 10 * (L : ℚ) := by
          have hr : (((2 * L + (L + 2) * n : ℕ) : ℚ)) * ε =
              2 * (L : ℚ) * ε + ((L : ℚ) + 2) * (ε * (n : ℚ)) := by push_cast; ring
          rw [hr]; linarith
        exact Nat.le_floor ((lt_div_iff₀ hε0).mpr hq1).le
      calc L * 2 ^ ((L + 1) * n) * (n * ((L + 1) * (k' - 1)))
          ≤ 2 ^ L * 2 ^ ((L + 1) * n) * (2 ^ n * (2 ^ L * (k' - 1))) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (nat_le_two_pow L))
                (Nat.mul_le_mul (nat_le_two_pow n) (Nat.mul_le_mul_right _ (nat_add_one_le_two_pow L hL2)))
        _ = (k' - 1) * 2 ^ (2 * L + (L + 2) * n) := by
              rw [show 2 * L + (L + 2) * n = L + ((L + 1) * n + (n + L)) by ring]; repeat rw [pow_add]; ring
        _ ≤ (k' - 1) * 2 ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
        _ < k' * 2 ^ E := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hk' zero_lt_one) (Nat.pow_pos (by omega))
        _ ≤ qn := hqn_ge
    · have hlarge : 4 ≤ ε * (n : ℚ) := not_lt.mp hsmall
      obtain ⟨sf, hsf_def⟩ : ∃ sf : ℕ, sf = Nat.floor (ε * (n : ℚ)) := ⟨_, rfl⟩
      have hsf4 : 4 ≤ sf := hsf_def ▸ Nat.le_floor hlarge; let r := sf / 2; have hr2 : 2 ≤ r := by omega
      have hs_floor_le : 2 * (r : ℚ) ≤ (sf : ℚ) := by exact_mod_cast Nat.mul_div_le sf 2
      have hsf_le : (sf : ℚ) ≤ ε * (n : ℚ) := hsf_def ▸ Nat.floor_le (by positivity)
      have hs_le : k' + 2 * r ≤ n := by exact_mod_cast (show ((k' + 2 * r : ℕ) : ℚ) ≤ (n : ℚ) by push_cast; linarith)
      refine exists_rs_of_rim_prefactor (r := r) (C := Nat.choose n r * (2 ^ (L + 1)) ^ r * (L * (k' - 1)) ^ r)
        F hL2 hkn hnq hrad (by push_cast; exact hs_floor_le.trans hsf_le) hs_le (by omega) (fun t' ht' H' hH' => ?_) ?_
      · have ht'2 : 2 ≤ t' := (Finset.mem_Ico.mp ht').1
        have ht'L : t' ≤ L + 1 := by have := (Finset.mem_Ico.mp ht').2; omega
        have hb := agl24_rim_bad_count_le ht'2 (Finset.univ : Finset F) (by simpa using hnq) hH'
        rw [Finset.card_univ] at hb
        refine le_trans (Nat.mul_le_mul_right ((Fintype.card F - n) ^ r) (Finset.card_le_card ?_)) (hb.trans ?_)
        · intro β hβ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢; exact hβ
        · exact Nat.mul_le_mul_right ((Fintype.card F).descFactorial n)
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) ht'L) r))
              (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : t' - 1 ≤ L)) r))
      · let B := L + (L + 2) * n + (2 * L + 1) * r
        have hexp : B ≤ E * r := by
          have hf1 : ε * (n : ℚ) < (sf : ℚ) + 1 := hsf_def ▸ Nat.lt_floor_add_one _
          have hsf_2r : (sf : ℚ) ≤ 2 * (r : ℚ) + 1 := by
            have hsf_nat : sf ≤ 2 * r + 1 := by omega
            have h := (show (sf : ℚ) ≤ ((2 * r + 1 : ℕ) : ℚ) from by exact_mod_cast hsf_nat)
            push_cast at h; exact h
          have hf2' : 10 * (L : ℚ) < ((E : ℚ) + 1) * ε := (div_lt_iff₀ hε0).mp (Nat.lt_floor_add_one _)
          have hqA1 : ((L : ℚ) + (2 * (L : ℚ) + 2) * (r : ℚ)) * ε ≤ (L : ℚ) + (2 * (L : ℚ) + 2) * (r : ℚ) :=
            mul_le_of_le_one_right (by positivity) hε1
          have hqA2 : ((L : ℚ) + 2) * (ε * (n : ℚ)) < ((L : ℚ) + 2) * (2 * (r : ℚ) + 2) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
          have hqA3 : (3 * (L : ℚ) + 4) + (4 * (L : ℚ) + 6) * (r : ℚ) < 10 * (L : ℚ) * (r : ℚ) := by
            have hL2q : (2 : ℚ) ≤ L := Nat.ofNat_le_cast.mpr hL2
            have hr2q : (2 : ℚ) ≤ r := Nat.ofNat_le_cast.mpr hr2
            nlinarith
          have hqA : ((B + r : ℕ) : ℚ) * ε < 10 * (L : ℚ) * (r : ℚ) := by
            have h1 : ((B + r : ℕ) : ℚ) * ε =
                ((L : ℚ) + (2 * (L : ℚ) + 2) * (r : ℚ)) * ε + ((L : ℚ) + 2) * (ε * (n : ℚ)) := by
              dsimp [B]; push_cast; ring
            rw [h1]; linarith
          have hqB : 10 * (L : ℚ) * (r : ℚ) < ((E * r + r : ℕ) : ℚ) * ε := by
            have := mul_lt_mul_of_pos_right hf2' (by positivity : (0 : ℚ) < r); push_cast; linarith
          have hlt : B + r < E * r + r := by exact_mod_cast lt_of_mul_lt_mul_right (hqA.trans hqB) hε0.le
          omega
        calc L * 2 ^ ((L + 1) * n) * (Nat.choose n r * (2 ^ (L + 1)) ^ r * (L * (k' - 1)) ^ r)
            ≤ 2 ^ L * 2 ^ ((L + 1) * n) * (2 ^ n * 2 ^ ((L + 1) * r) * ((2 ^ L) ^ r * (k' - 1) ^ r)) := by
                rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (nat_le_two_pow L))
                  (Nat.mul_le_mul (Nat.mul_le_mul_right _ (choose_le_two_pow n r))
                    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (nat_le_two_pow L) r)))
          _ = 2 ^ B * (k' - 1) ^ r := by
                dsimp [B]; rw [show L + (L + 2) * n + (2 * L + 1) * r =
                  L + ((L + 1) * n + (n + ((L + 1) * r + L * r))) by ring]; repeat rw [pow_add]; rw [← pow_mul]; ring
          _ ≤ (2 ^ E) ^ r * (k' - 1) ^ r :=
                Nat.mul_le_mul_right _ (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hexp)
          _ < (2 ^ E) ^ r * k' ^ r := Nat.mul_lt_mul_of_pos_left
                (Nat.pow_lt_pow_left (Nat.sub_lt hk' zero_lt_one) (by omega)) (by positivity)
          _ = (k' * 2 ^ E) ^ r := by rw [← mul_pow]; ring_nf
          _ ≤ qn ^ r := Nat.pow_le_pow_left hqn_ge r

end MainCapacityTheorems

/-! ## Section 4: Concrete `𝔽₁₃`/`𝔽₂₉` Puncturing Witnesses & Open Deterministic Guard -/

section ConcreteWitnessesAndGuards

private theorem linearPoly_mem_rsEvalCode {F : Type*} [Field F] {n : ℕ} (α : Fin n → F)
    (a b : F) : (fun j : Fin n => a + b * α j) ∈ rsEvalCode 2 α := ⟨![a, b], funext fun j => by
    rw [Matrix.mulVecLin_apply, vandermondeTranspose_mulVec_apply]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, pow_zero, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]⟩

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Sequential evaluation points `[0, 1, 2, 3, 4, 5]` over `𝔽₁₃`. -/
def alpha13Seq : Fin 6 → ZMod 13 := ![0, 1, 2, 3, 4, 5]

/-- Injectivity of the sequential evaluation vector `[0, 1, 2, 3, 4, 5]` over `𝔽₁₃`. -/
theorem alpha13Seq_injective : Function.Injective alpha13Seq := by decide

/-- Received word `y₁₃ = (1, 5, 7, 0, 0, 0)` over `𝔽₁₃`. -/
def y13Seq : Fin 6 → ZMod 13 := ![1, 5, 7, 0, 0, 0]

private def c13_0 : Fin 6 → ZMod 13 := ![0, 0, 0, 0, 0, 0]
private def c13_1 : Fin 6 → ZMod 13 := ![1, 5, 9, 0, 4, 8]
private def c13_2 : Fin 6 → ZMod 13 := ![1, 4, 7, 10, 0, 3]
private def c13_3 : Fin 6 → ZMod 13 := ![3, 5, 7, 9, 11, 0]

/-- Negative-control `decide` witness over `𝔽₁₃`: sequential evaluation points `[0..5]` do NOT
achieve list size `≤ 3` for `[6, 2]` plain RS at radius `3` (`y₁₃ = (1, 5, 7, 0, 0, 0)` has `4`
distinct RS codewords `0`, `1 + 4x`, `1 + 3x`, `3 + 2x` within Hamming distance `3`). -/
theorem f13_sequential_rs_list_decoding_failure :
    Function.Injective alpha13Seq ∧ ∃ S : Finset (Fin 6 → ZMod 13), S.card = 4 ∧
        ∀ c ∈ S, c ∈ rsEvalCode 2 alpha13Seq ∧ hammingDist y13Seq c ≤ 3 := by
  have hne0 : ∀ {c₁ c₂ : Fin 6 → ZMod 13}, c₁ 0 ≠ c₂ 0 → c₁ ≠ c₂ := fun h heq => h (congrFun heq 0)
  have h12 : c13_1 ≠ c13_2 := fun h => (by decide : c13_1 1 ≠ c13_2 1) (congrFun h 1)
  have mk : ∀ (c : Fin 6 → ZMod 13) (a b : ZMod 13), (∀ j, c j = a + b * alpha13Seq j) →
      c ∈ rsEvalCode 2 alpha13Seq := fun c a b h => by
    rw [show c = fun j => a + b * alpha13Seq j from funext h]; exact linearPoly_mem_rsEvalCode alpha13Seq a b
  refine ⟨alpha13Seq_injective, {c13_0, c13_1, c13_2, c13_3}, ?_, ?_⟩
  · have h01 := hne0 (by decide : c13_0 0 ≠ c13_1 0); have h02 := hne0 (by decide : c13_0 0 ≠ c13_2 0)
    have h03 := hne0 (by decide : c13_0 0 ≠ c13_3 0); have h13 := hne0 (by decide : c13_1 0 ≠ c13_3 0)
    have h23 := hne0 (by decide : c13_2 0 ≠ c13_3 0)
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]), Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · have hm0 := mk c13_0 0 0 (by decide); have hm1 := mk c13_1 1 4 (by decide)
    have hm2 := mk c13_2 1 3 (by decide); have hm3 := mk c13_3 3 2 (by decide)
    intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by simp only [hammingDist]; decide⟩

/-- Carefully punctured evaluation points `[1, 2, 4, 10, 12, 20]` over `𝔽₂₉` avoiding every
6-point affine Pasch configuration. -/
def alpha29Punctured : Fin 6 → ZMod 29 := ![1, 2, 4, 10, 12, 20]

/-- Injectivity of the Pasch-free punctured evaluation vector `[1, 2, 4, 10, 12, 20]` over `𝔽₂₉`. -/
theorem alpha29Punctured_injective : Function.Injective alpha29Punctured := by decide

private def noPaschTuple29 : Bool := (List.finRange 6).all fun i01 =>
  ((List.finRange 6).erase i01).all fun i02 => (((List.finRange 6).erase i01).erase i02).all fun i03 =>
  ((((List.finRange 6).erase i01).erase i02).erase i03).all fun i12 =>
  (((((List.finRange 6).erase i01).erase i02).erase i03).erase i12).all fun i13 =>
  ((((((List.finRange 6).erase i01).erase i02).erase i03).erase i12).erase i13).all fun i23 => !(decide
      ((alpha29Punctured i12 - alpha29Punctured i01) * (alpha29Punctured i23 - alpha29Punctured i02) *
          (alpha29Punctured i13 - alpha29Punctured i03) = (alpha29Punctured i12 - alpha29Punctured i02) *
          (alpha29Punctured i23 - alpha29Punctured i03) * (alpha29Punctured i13 - alpha29Punctured i01)))

private theorem noPaschTuple29_eq_true : noPaschTuple29 = true := by decide

/-- Positive `𝔽₂₉` higher-order `LD-MDS(≤ 3)` witness: punctured `[1, 2, 4, 10, 12, 20]` rules out
every Pasch four-line incidence and therefore satisfies `IsLDMDSLe 3` for `[6, 2]` plain RS. -/
theorem f29_punctured_isLDMDSLe : IsLDMDSLe 3 (rsEvalCode 2 alpha29Punctured) := by
  classical
  intro m hm2 hm4 y c hc_inj hc_mem
  rw [finrank_rsEvalCode_of_injective (by omega : 2 ≤ 6) alpha29Punctured_injective]
  by_contra hnot
  have hsum_le : ∑ j : Fin m, hammingDist y (c j) ≤ 4 * (m - 1) := by omega
  let A : Fin m → Finset (Fin 6) := fun j => Finset.univ.filter fun x => c j x = y x
  have hcard_add : ∀ j, (A j).card + hammingDist y (c j) = 6 := fun j => by
    have hhd : hammingDist y (c j) = (Finset.univ.filter fun x : Fin 6 => ¬ (c j x = y x)).card := by
      simp only [hammingDist]; congr 1; ext x; simp [eq_comm]
    rw [hhd]; simpa [A, Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 6))) (fun x => c j x = y x)
  have hsum_A : 2 * m + 4 ≤ ∑ j : Fin m, (A j).card := by
    have htot : ∑ j : Fin m, ((A j).card + hammingDist y (c j)) = 6 * m := by
      simp [hcard_add, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib] at htot; omega
  have hlin : ∀ j : Fin m, ∃ a b : ZMod 29, ∀ x : Fin 6, c j x = a + b * alpha29Punctured x := fun j => by
      obtain ⟨p, hp, hpeq⟩ := (mem_rsEvalCode_iff alpha29Punctured (c j)).mp (hc_mem j)
      let q : (ZMod 29)[X] := ∑ i : Fin 2, Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1
      have hpq : p = q := poly_eq_sum_lt hp
      refine ⟨p.coeff 0, p.coeff 1, fun x => ?_⟩
      rw [hpeq x, hpq]; simp [q, Fin.sum_univ_two]
  choose a b hab using hlin
  have hinter_le1 : ∀ {j₁ j₂ : Fin m}, j₁ ≠ j₂ → (A j₁ ∩ A j₂).card ≤ 1 := fun {j₁ j₂} hne => by
    refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
    by_contra hxne
    have hx₁' : c j₁ x₁ = c j₂ x₁ := ((Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).2).2).symm
    have hx₂' : c j₁ x₂ = c j₂ x₂ := ((Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).2).2).symm
    rw [hab j₁ x₁, hab j₂ x₁] at hx₁'; rw [hab j₁ x₂, hab j₂ x₂] at hx₂'
    have hdiff : (b j₁ - b j₂) * (alpha29Punctured x₁ - alpha29Punctured x₂) = 0 := by
      calc (b j₁ - b j₂) * (alpha29Punctured x₁ - alpha29Punctured x₂)
          = (a j₁ + b j₁ * alpha29Punctured x₁ - (a j₂ + b j₂ * alpha29Punctured x₁)) -
              (a j₁ + b j₁ * alpha29Punctured x₂ - (a j₂ + b j₂ * alpha29Punctured x₂)) := by ring
        _ = 0 := by rw [hx₁', hx₂', sub_self, sub_self, sub_self]
    have hαne : alpha29Punctured x₁ - alpha29Punctured x₂ ≠ 0 := sub_ne_zero.mpr (alpha29Punctured_injective.ne hxne)
    have hbeq : b j₁ = b j₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hαne)
    have haeq : a j₁ = a j₂ := by rw [hbeq] at hx₁'; exact add_right_cancel hx₁'
    exact hc_inj.ne hne (funext fun x => by rw [hab j₁ x, hab j₂ x, haeq, hbeq])
  let N : Fin 6 → ℕ := fun x => (Finset.univ.filter fun j : Fin m => c j x = y x).card
  have hN_le : ∀ x : Fin 6, N x ≤ m := fun x => (Finset.card_filter_le _ _).trans_eq (by simp)
  have hsum_N : ∑ x : Fin 6, N x = ∑ j : Fin m, (A j).card := by
    simp only [N, A, Finset.card_filter]; exact Finset.sum_comm
  let P : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m)).offDiag
  have hdouble : ∑ x : Fin 6, (N x * N x - N x) = ∑ p ∈ P, (A p.1 ∩ A p.2).card := by
    have hl : ∑ x : Fin 6, (N x * N x - N x) =
        ∑ x : Fin 6, ∑ p ∈ P, (if c p.1 x = y x ∧ c p.2 x = y x then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      let Sx := Finset.univ.filter fun j : Fin m => c j x = y x
      have hcard : Sx.offDiag.card = N x * N x - N x := Sx.offDiag_card
      have hfilt : Sx.offDiag = P.filter fun p => c p.1 x = y x ∧ c p.2 x = y x := by
        ext ⟨j₁, j₂⟩; simp [Sx, P, and_comm, and_left_comm]
      rw [← hcard, hfilt, Finset.card_filter]
    have hr : ∑ p ∈ P, (A p.1 ∩ A p.2).card =
        ∑ p ∈ P, ∑ x : Fin 6, (if c p.1 x = y x ∧ c p.2 x = y x then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hint : A p.1 ∩ A p.2 = Finset.univ.filter fun x : Fin 6 => c p.1 x = y x ∧ c p.2 x = y x := by
        ext x; simp [A]
      rw [hint, Finset.card_filter]
    rw [hl, Finset.sum_comm, ← hr]
  have hP_card : P.card = m * m - m := by simp [P, Finset.offDiag_card]
  have hdouble_le : ∑ x : Fin 6, (N x * N x - N x) ≤ m * m - m := by
    rw [hdouble, ← hP_card]
    calc ∑ p ∈ P, (A p.1 ∩ A p.2).card
        ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum fun p hp => hinter_le1 (Finset.mem_offDiag.mp hp).2.2
      _ = P.card := by simp
  have hpt : ∀ x : Fin 6, 2 * N x ≤ 2 + (N x * N x - N x) := fun x => by
    have hx4 : N x ≤ 4 := (hN_le x).trans hm4
    interval_cases (N x) <;> decide
  have hbound_chain : 4 * m + 8 ≤ ∑ x : Fin 6, (2 * N x) ∧
      ∑ x : Fin 6, (2 * N x) ≤ ∑ x : Fin 6, (2 + (N x * N x - N x)) ∧
      ∑ x : Fin 6, (2 + (N x * N x - N x)) ≤ 12 + (m * m - m) := by
    refine ⟨?_, Finset.sum_le_sum fun x _ => hpt x, ?_⟩
    · rw [← Finset.mul_sum, hsum_N]; omega
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_two]; omega
  have hm_eq4 : m = 4 := by
    have hb1 := hbound_chain.1; have hb2 := hbound_chain.2.1; have hb3 := hbound_chain.2.2
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl <;> omega
  subst hm_eq4
  have hP_eq : ∑ p ∈ P, (A p.1 ∩ A p.2).card = ∑ _p ∈ P, 1 := by
    have hp1 : ∑ _p ∈ P, 1 = 12 := by simp [hP_card]
    have hge12 : 12 ≤ ∑ p ∈ P, (A p.1 ∩ A p.2).card := by
      rw [← hdouble]
      have : 24 ≤ 12 + ∑ x : Fin 6, (N x * N x - N x) := by
        have hb1 := hbound_chain.1; have hb2 := hbound_chain.2.1
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb2; omega
      omega
    have hle : ∑ p ∈ P, (A p.1 ∩ A p.2).card ≤ ∑ _p ∈ P, 1 :=
      Finset.sum_le_sum fun p hp => hinter_le1 (Finset.mem_offDiag.mp hp).2.2
    exact le_antisymm hle (by omega)
  have hcard_one : ∀ {j₁ j₂ : Fin 4}, j₁ ≠ j₂ → (A j₁ ∩ A j₂).card = 1 := fun {j₁ j₂} hne => by
    have hpP : (j₁, j₂) ∈ P := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
    by_contra hne1
    have hlt1 : (A j₁ ∩ A j₂).card < 1 := lt_of_le_of_ne (hinter_le1 hne) hne1
    have hstr : ∑ p ∈ P, (A p.1 ∩ A p.2).card < ∑ _p ∈ P, 1 :=
      Finset.sum_lt_sum (fun p hp => hinter_le1 (Finset.mem_offDiag.mp hp).2.2) ⟨(j₁, j₂), hpP, hlt1⟩
    omega
  have hpt_eq : ∀ x : Fin 6, 2 * N x = 2 + (N x * N x - N x) := fun x => by
    by_contra hne
    have hstr : ∑ y : Fin 6, (2 * N y) < ∑ y : Fin 6, (2 + (N y * N y - N y)) :=
      Finset.sum_lt_sum (fun y _ => hpt y) ⟨x, Finset.mem_univ x, lt_of_le_of_ne (hpt x) hne⟩
    omega
  have hN_le2 : ∀ x : Fin 6, N x ≤ 2 := fun x => by
    have hx4 : N x ≤ 4 := (hN_le x).trans (le_refl 4); have he := hpt_eq x; interval_cases (N x) <;> omega
  let interPt : ∀ {j₁ j₂ : Fin 4}, j₁ ≠ j₂ → Fin 6 := fun {j₁ j₂} hne =>
    Classical.choose (Finset.card_eq_one.mp (hcard_one hne))
  have hinter_mem : ∀ {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂),
      c j₁ (interPt hne) = y (interPt hne) ∧ c j₂ (interPt hne) = y (interPt hne) := fun {j₁ j₂} hne => by
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp (hcard_one hne))
    have hx : interPt hne ∈ A j₁ ∩ A j₂ := by rw [hspec]; exact Finset.mem_singleton_self _
    exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2⟩
  have hne_pair : ∀ {a₁ b₁ a₂ b₂ : Fin 4} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂),
      ({a₁, b₁} : Finset (Fin 4)) ≠ {a₂, b₂} → interPt h₁ ≠ interPt h₂ := fun {a₁ b₁ a₂ b₂} h₁ h₂ hpair heq => by
    let x := interPt h₁; have hmem1 := hinter_mem h₁; have hmem2 := heq ▸ hinter_mem h₂
    let Sx := Finset.univ.filter fun j : Fin 4 => c j x = y x
    have hsub : ({a₁, b₁} : Finset (Fin 4)) ∪ {a₂, b₂} ⊆ Sx := by
      intro j hj; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with (rfl | rfl) | (rfl | rfl)
      · exact hmem1.1
      · exact hmem1.2
      · exact hmem2.1
      · exact hmem2.2
    have hc1 : ({a₁, b₁} : Finset (Fin 4)).card = 2 := Finset.card_pair h₁
    have hc2 : ({a₂, b₂} : Finset (Fin 4)).card = 2 := Finset.card_pair h₂
    have hu_gt : 3 ≤ (({a₁, b₁} : Finset (Fin 4)) ∪ {a₂, b₂}).card := by
      by_contra hle2
      have heq1 : ({a₁, b₁} : Finset (Fin 4)) = {a₁, b₁} ∪ {a₂, b₂} :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have heq2 : ({a₂, b₂} : Finset (Fin 4)) = {a₁, b₁} ∪ {a₂, b₂} :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hpair (heq1.trans heq2.symm)
    have : 3 ≤ N x := hu_gt.trans (Finset.card_le_card hsub); have := hN_le2 x; omega
  let i01 := interPt (by decide : (0 : Fin 4) ≠ 1); let i02 := interPt (by decide : (0 : Fin 4) ≠ 2)
  let i03 := interPt (by decide : (0 : Fin 4) ≠ 3); let i12 := interPt (by decide : (1 : Fin 4) ≠ 2)
  let i13 := interPt (by decide : (1 : Fin 4) ≠ 3); let i23 := interPt (by decide : (2 : Fin 4) ≠ 3)
  have eq_pt : ∀ {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂),
      a j₁ - a j₂ = -(b j₁ - b j₂) * alpha29Punctured (interPt hne) := fun {j₁ j₂} hne => by
    have hm := hinter_mem hne; have hce : c j₁ (interPt hne) = c j₂ (interPt hne) := hm.1.trans hm.2.symm
    rw [hab j₁, hab j₂] at hce; linear_combination hce
  have hb_ne : ∀ {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂), b j₁ - b j₂ ≠ 0 := fun {j₁ j₂} hne h0 => by
    have ha0 : a j₁ - a j₂ = 0 := by rw [eq_pt hne, h0, neg_zero, zero_mul]
    exact hc_inj.ne hne (funext fun x => by
      rw [hab j₁ x, hab j₂ x, sub_eq_zero.mp ha0, sub_eq_zero.mp h0])
  have tri : ∀ {j₁ j₂ j₃ : Fin 4} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃),
      (b j₁ - b j₂) * (alpha29Punctured (interPt h23) - alpha29Punctured (interPt h12)) =
      (b j₁ - b j₃) * (alpha29Punctured (interPt h23) - alpha29Punctured (interPt h13)) := fun h12 h13 h23 => by
    have e12 := eq_pt h12; have e13 := eq_pt h13; have e23 := eq_pt h23; linear_combination -e12 - e23 + e13
  have t1 := tri (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)
  have t2 := tri (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 3)
  have t3 := tri (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 3)
  have hmul : ((b 0 - b 1) * (b 0 - b 2) * (b 0 - b 3)) * ((alpha29Punctured i12 - alpha29Punctured i01) *
        (alpha29Punctured i23 - alpha29Punctured i02) * (alpha29Punctured i13 - alpha29Punctured i03)) =
      ((b 0 - b 1) * (b 0 - b 2) * (b 0 - b 3)) * ((alpha29Punctured i12 - alpha29Punctured i02) *
        (alpha29Punctured i23 - alpha29Punctured i03) * (alpha29Punctured i13 - alpha29Punctured i01)) := by
    have p1 : (b 0 - b 1) * (b 0 - b 2) * (b 0 - b 3) * ((alpha29Punctured i12 - alpha29Punctured i01) *
        (alpha29Punctured i23 - alpha29Punctured i02) * (alpha29Punctured i13 - alpha29Punctured i03)) =
      ((b 0 - b 1) * (alpha29Punctured i12 - alpha29Punctured i01)) * ((b 0 - b 2) *
        (alpha29Punctured i23 - alpha29Punctured i02)) *
        ((b 0 - b 3) * (alpha29Punctured i13 - alpha29Punctured i03)) := by ring
    have p2 : ((b 0 - b 2) * (alpha29Punctured i12 - alpha29Punctured i02)) * ((b 0 - b 3) *
        (alpha29Punctured i23 - alpha29Punctured i03)) *
        ((b 0 - b 1) * (alpha29Punctured i13 - alpha29Punctured i01)) =
      (b 0 - b 1) * (b 0 - b 2) * (b 0 - b 3) * ((alpha29Punctured i12 - alpha29Punctured i02) *
        (alpha29Punctured i23 - alpha29Punctured i03) * (alpha29Punctured i13 - alpha29Punctured i01)) := by ring
    rw [p1, t1, t2, t3.symm, p2]
  have hpasch := mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (hb_ne (by decide)) (hb_ne (by decide))) (hb_ne (by decide))) hmul
  have er : ∀ {x y : Fin 6} {l : List (Fin 6)},
      x ∈ l → x ≠ y → x ∈ l.erase y := fun hx hne => (List.mem_erase_of_ne hne).mpr hx
  have h1 := List.all_eq_true.mp noPaschTuple29_eq_true i01 (List.mem_finRange i01)
  have h2 := List.all_eq_true.mp h1 i02 (er (List.mem_finRange _) (hne_pair (by decide) (by decide) (by decide)))
  have h3 := List.all_eq_true.mp h2 i03 (er (er (List.mem_finRange _)
    (hne_pair (by decide) (by decide) (by decide))) (hne_pair (by decide) (by decide) (by decide)))
  have h4 := List.all_eq_true.mp h3 i12 (er (er (er (List.mem_finRange _)
    (hne_pair (by decide) (by decide) (by decide))) (hne_pair (by decide) (by decide) (by decide)))
    (hne_pair (by decide) (by decide) (by decide)))
  have h5 := List.all_eq_true.mp h4 i13 (er (er (er (er (List.mem_finRange _)
    (hne_pair (by decide) (by decide) (by decide))) (hne_pair (by decide) (by decide) (by decide)))
    (hne_pair (by decide) (by decide) (by decide))) (hne_pair (by decide) (by decide) (by decide)))
  have h6 := List.all_eq_true.mp h5 i23 (er (er (er (er (er (List.mem_finRange _)
    (hne_pair (by decide) (by decide) (by decide))) (hne_pair (by decide) (by decide) (by decide)))
    (hne_pair (by decide) (by decide) (by decide))) (hne_pair (by decide) (by decide) (by decide)))
    (hne_pair (by decide) (by decide) (by decide)))
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h6; exact h6 hpasch

/-- Positive `𝔽₂₉` punctured witness: `[6, 2]` plain RS over `[1, 2, 4, 10, 12, 20]` achieves
radius-`3` list size `≤ 3` for every received word `y : Fin 6 → ZMod 29`. -/
theorem f29_punctured_rs_list_decoding_bound (y : Fin 6 → ZMod 29) (S : Finset (Fin 6 → ZMod 29))
    (hS : ∀ c ∈ S, c ∈ rsEvalCode 2 alpha29Punctured ∧ hammingDist y c ≤ 3) : S.card ≤ 3 :=
  generalized_singleton_list_size_bound (by omega : 1 ≤ 3) f29_punctured_isLDMDSLe
    (by rw [finrank_rsEvalCode_of_injective (by omega : 2 ≤ 6) alpha29Punctured_injective]) y S hS

/-- **Open Explicit Deterministic Polynomial-Field RS Capacity Specification:**
does there exist an explicit deterministic family achieving `((L / (L + 1)) · (1 - R - ε), L)`
plain Reed–Solomon list-decoding capacity over polynomial-size fields `q ≤ C · n ^ d`?
Kept strictly open (`GZ23`/`AGL24` prove only randomized existential puncturing, and sequential
evaluation points already fail `[6, 2]` RS at radius `3` over `𝔽₁₃`). -/
def ExplicitDeterministicPolyFieldRSCapacityOpen (L : ℕ) (ε : ℚ) (deg C : ℕ)
    (pickAlpha : ∀ {n : ℕ} (p : ℕ) [Fact (Nat.Prime p)], Fin n → ZMod p) : Prop :=
  ∀ {k' n p : ℕ} [Fact (Nat.Prime p)], 1 ≤ k' → k' ≤ n → n ≤ p → p ≤ C * n ^ deg →
    Function.Injective (pickAlpha (n := n) p) ∧ ∀ {rad : ℕ},
        (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)) →
        ∀ (y : Fin n → ZMod p) (S : Finset (Fin n → ZMod p)),
          (∀ c ∈ S, c ∈ rsEvalCode k' (pickAlpha (n := n) p) ∧ hammingDist y c ≤ rad) → S.card ≤ L

/-- **Randomized Puncturing Guard Theorem:** combines `AGL24` linear-field randomized capacity,
`GZ23` quadratic-field randomized capacity, the concrete `𝔽₂₉` punctured positive witness, and the
explicit falsification (`𝔽₁₃` sequential `[0..5]`) showing mere injectivity of evaluation points
never suffices for radius-`3` `[6, 2]` list-decoding capacity. -/
theorem randomized_puncturing_does_not_derandomize_explicit_rs :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {L k' n rad : ℕ}, 1 ≤ L → 1 ≤ k' → k' ≤ n →
      ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 → (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)) →
      n + k' * 2 ^ (Nat.floor (10 * (L : ℚ) / ε)) ≤ Fintype.card F → ∃ α : Fin n → F, Function.Injective α ∧
        ∀ (y : Fin n → F) (S : Finset (Fin n → F)), (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) →
          S.card ≤ L) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {L k' n rad : ℕ}, 1 ≤ L → 1 ≤ k' → k' ≤ n →
      ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 → (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)) →
      n + L * k' * n * 2 ^ (Nat.floor (3 * ((L : ℚ) + 1) / ε) + 3) ≤ Fintype.card F →
      ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L) ∧
    (∀ (y : Fin 6 → ZMod 29) (S : Finset (Fin 6 → ZMod 29)),
      (∀ c ∈ S, c ∈ rsEvalCode 2 alpha29Punctured ∧ hammingDist y c ≤ 3) → S.card ≤ 3) ∧
    ¬ (∀ (α : Fin 6 → ZMod 13), Function.Injective α → ∀ (y : Fin 6 → ZMod 13) (S : Finset (Fin 6 → ZMod 13)),
        (∀ c ∈ S, c ∈ rsEvalCode 2 α ∧ hammingDist y c ≤ 3) → S.card ≤ 3) := by
  refine ⟨@agl24_linear_field_randomized_rs_bound, @gz23_poly_field_randomized_rs_bound,
    f29_punctured_rs_list_decoding_bound, fun hAll => ?_⟩
  obtain ⟨hinj, S, hcard4, hS⟩ := f13_sequential_rs_list_decoding_failure
  have := hAll alpha13Seq hinj y13Seq S hS; omega

end ConcreteWitnessesAndGuards

end PNP.AGL24LinearFieldRSListDecodingTheorem

