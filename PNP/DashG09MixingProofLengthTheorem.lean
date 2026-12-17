/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DashG09MixingRankAndMIRProofCore
import PNP.DashG09MixingSeparationAndBasisCore
import PNP.DashG09MixingViolationAndMIRProofsCore
import PNP.DashG09MixingBoundsAndProofLengthCore

/-!
# Quadratic MIR Cutting-Plane Proofs for Mixing Inequalities (`Section 5`, Dash & Günlük 2009)

This module completes Section 5 of Sanjeeb Dash and Oktay Günlük,
*"On Mixing Inequalities: Rank, Closure, and Cutting-Plane Proofs"*, *SIAM J. Optim.*
**20**(2):1090–1109 (2009), `doi:10.1137/080735473` (Optimization Online `2008/09/2084`), strictly
over `ℚ`, `ℤ`, and `ℕ`:

1. **Quadratic MIR Cutting-Plane Proofs (`Theorem 5.1`):**
   - `theorem5_1_mix1_mirProof`: derives `mix1SetIneq b Finset.univ` from
     `baseIneqs (mixingMat n) (mixingRhs b)` in exact length `n * (n + 1) / 2` (`n` singleton MIR
     steps followed by `n * (n - 1) / 2` lifted tail steps, each using `n - j + 2` 1-indexed
     terms at `ineq(i, j)`).
   - `theorem5_1_mix2_mirProof`: derives `mix2SetIneq b Finset.univ` in exact length
     `n * (n - 1) / 2` directly from row `n` of `baseIneqs` without using `s ≥ 0`.
2. **Simulation & Quadratic Encoding Bound (`Corollary 5.2`):**
   - `IsMixingStep`, `IsMixingProof`, `corollary5_2_mir_simulates_mixing`, and
     `corollary5_2_quad_bound`: compiles any `L`-step mixing proof with term counts `tᵢ` into
     a weakened MIR cutting-plane proof of length at most `∑ tᵢ * (tᵢ + 1) / 2`, yielding
     `(terms.sum) * (terms.sum + 1) ≥ 2 * L_mir`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.DashD21LatticeSplitClosuresCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.DashG09MixingSeparationAndBasisCore
open PNP.DashG09MixingViolationAndMIRProofsCore
open PNP.DashG09MixingBoundsAndProofLengthCore

namespace PNP.DashG09MixingProofLengthTheorem

section Section5Proofs

private theorem sum_range_inv_diff (p : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range p, (f k - f (k + 1)) = f 0 - f p := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, ih]; ring

private theorem liftSurrogate_mixSetIneq_sub {m n t m' : ℕ} (ht : 0 < t)
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ)
    (emb : Fin m' ↪ Fin t) (hemb : StrictMono emb) (isType2 : Bool)
    (T : Finset (Fin m')) (hT : T.Nonempty) :
    let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ rhs)
    let b' : Fin m' → ℚ := fun u => β (emb u)
    let S : Finset (Fin t) := T.image emb
    let hS : S.Nonempty := Finset.Nonempty.image hT emb
    liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb
        (if isType2 then mix2SetIneq b' T hT else mix1SetIneq b' T hT) =
      mixSubGenIneq ht M rhs Λ isType2 S hS := by
  intro β b' S hS
  have hmax_S : S.max' hS = emb (T.max' hT) := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun k hk => ?_
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      exact hemb.monotone (Finset.le_max' _ u hu)
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem _ hT))
  have hinj : Function.Injective emb := hemb.injective
  have hcoeff_eq : ∀ u : Fin m',
      (if isType2 then mix2SetZCoeff b' T hT u else mix1SetZCoeff b' T u) =
      (if emb u ∈ S then
        let below := S.filter (· < emb u)
        if hne : below.Nonempty then β (emb u) - β (below.max' hne)
        else if isType2 then β (emb u) + 1 - β (S.max' hS) else β (emb u)
       else 0) := by
    intro u
    by_cases huT : u ∈ T
    · have huS : emb u ∈ S := Finset.mem_image_of_mem _ huT
      have hfil_img : S.filter (· < emb u) = (T.filter (· < u)).image emb := by
        ext k; simp only [Finset.mem_filter, S, Finset.mem_image]
        constructor
        · rintro ⟨⟨v, hvT, hv⟩, h⟩; exact ⟨v, ⟨hvT, hemb.lt_iff_lt.mp (hv ▸ h)⟩, hv⟩
        · rintro ⟨v, ⟨hvT, h⟩, rfl⟩; exact ⟨⟨v, hvT, rfl⟩, hemb h⟩
      by_cases hne : (T.filter (· < u)).Nonempty
      · have hneS : (S.filter (· < emb u)).Nonempty := by
          rw [hfil_img]; exact Finset.Nonempty.image hne emb
        have hmax_below : (S.filter (· < emb u)).max' hneS =
            emb ((T.filter (· < u)).max' hne) := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun k hk => ?_
            rw [hfil_img, Finset.mem_image] at hk; rcases hk with ⟨v, hv, rfl⟩
            exact hemb.monotone (Finset.le_max' _ v hv)
          · exact Finset.le_max' _ _ (by
              rw [hfil_img]; exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hne))
        cases isType2 <;> simp [mix1SetZCoeff, mix2SetZCoeff, huT, huS, hne, hneS, hmax_below, b']
      · have hneS : ¬ (S.filter (· < emb u)).Nonempty := by
          rw [hfil_img]; exact fun h => hne (Finset.Nonempty.of_image h)
        cases isType2 <;> simp [mix1SetZCoeff, mix2SetZCoeff, huT, huS, hne, hneS, hmax_S, b']
    · have huS : emb u ∉ S := by
        intro h; rcases Finset.mem_image.mp h with ⟨v, hvT, hv⟩
        exact huT (hinj hv ▸ hvT)
      cases isType2 <;> simp [mix1SetZCoeff, mix2SetZCoeff, huT, huS]
  have hsum_lift_vec : ∀ (c : Fin m' → ℚ) (g : Fin t → ℚ) (hg : ∀ u, c u = g (emb u))
      (hzero : ∀ k ∉ S, g k = 0),
      (∑ u : Fin m', c u • (Mᵀ *ᵥ Λ (emb u))) = ∑ k : Fin t, g k • (Mᵀ *ᵥ Λ k) := by
    intro c g hg hzero
    have hs1 : (∑ k ∈ S, g k • (Mᵀ *ᵥ Λ k)) = ∑ k : Fin t, g k • (Mᵀ *ᵥ Λ k) :=
      Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by rw [hzero k hk, zero_smul]
    rw [← hs1, show S = T.image emb from rfl, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hs2 : (∑ u ∈ T, g (emb u) • (Mᵀ *ᵥ Λ (emb u))) =
        ∑ u : Fin m', g (emb u) • (Mᵀ *ᵥ Λ (emb u)) :=
      Finset.sum_subset (Finset.subset_univ T) fun u _ hu => by
        have huS : emb u ∉ S := fun h => by
          rcases Finset.mem_image.mp h with ⟨v, hvT, hv⟩; exact hu (hinj hv ▸ hvT)
        rw [hzero (emb u) huS, zero_smul]
    have hrew : (∑ u : Fin m', c u • (Mᵀ *ᵥ Λ (emb u))) =
        ∑ u : Fin m', g (emb u) • (Mᵀ *ᵥ Λ (emb u)) :=
      Finset.sum_congr rfl fun u _ => by rw [hg u]
    rw [hrew, ← hs2]
  have hsum_lift_rat : ∀ (c : Fin m' → ℚ) (g : Fin t → ℚ) (hg : ∀ u, c u = g (emb u))
      (hzero : ∀ k ∉ S, g k = 0),
      (∑ u : Fin m', c u * ((⌈Λ (emb u) ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
        ∑ k : Fin t, g k * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) := by
    intro c g hg hzero
    have hs1 : (∑ k ∈ S, g k * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
        ∑ k : Fin t, g k * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) :=
      Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by rw [hzero k hk, zero_mul]
    rw [← hs1, show S = T.image emb from rfl, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hs2 : (∑ u ∈ T, g (emb u) * ((⌈Λ (emb u) ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
        ∑ u : Fin m', g (emb u) * ((⌈Λ (emb u) ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) :=
      Finset.sum_subset (Finset.subset_univ T) fun u _ hu => by
        have huS : emb u ∉ S := fun h => by
          rcases Finset.mem_image.mp h with ⟨v, hvT, hv⟩; exact hu (hinj hv ▸ hvT)
        rw [hzero (emb u) huS, zero_mul]
    have hrew : (∑ u : Fin m', c u * ((⌈Λ (emb u) ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
        ∑ u : Fin m', g (emb u) * ((⌈Λ (emb u) ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun u _ => by rw [hg u]
    rw [hrew, ← hs2]
  let g : Fin t → ℚ := fun k =>
    if k ∈ S then
      let below := S.filter (· < k)
      if hne : below.Nonempty then β k - β (below.max' hne)
      else if isType2 then β k + 1 - β (S.max' hS) else β k
    else 0
  have hg_zero : ∀ k ∉ S, g k = 0 := fun k hk => by simp [g, hk]
  cases isType2
  · dsimp only [liftSurrogateGeIneq, mixSubGenIneq, mix1SetIneq]
    rw [GeIneq.mk.injEq]
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul, one_mul, Bool.false_eq_true, ↓reduceIte]
    refine ⟨congrArg _ (hsum_lift_vec _ g (fun u => by simpa [g] using hcoeff_eq u) hg_zero),
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp only [b', β, hmax_S]) rfl)
        (hsum_lift_rat _ g (fun u => by simpa [g] using hcoeff_eq u) hg_zero)⟩
  · dsimp only [liftSurrogateGeIneq, mixSubGenIneq, mix2SetIneq]
    rw [GeIneq.mk.injEq]
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul, one_mul, ↓reduceIte]
    refine ⟨congrArg _ (hsum_lift_vec _ g (fun u => by simpa [g] using hcoeff_eq u) hg_zero),
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp only [b', β, hmax_S]) rfl)
        (hsum_lift_rat _ g (fun u => by simpa [g] using hcoeff_eq u) hg_zero)⟩

private theorem liftSurrogate_mix1SetIneq_sub {m n t m' : ℕ} (ht : 0 < t)
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ)
    (emb : Fin m' ↪ Fin t) (hemb : StrictMono emb) (T : Finset (Fin m')) (hT : T.Nonempty) :
    let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ rhs)
    let b' : Fin m' → ℚ := fun u => β (emb u)
    let S : Finset (Fin t) := T.image emb
    let hS : S.Nonempty := Finset.Nonempty.image hT emb
    liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb (mix1SetIneq b' T hT) =
      mixSubGenIneq ht M rhs Λ false S hS := by
  simpa using liftSurrogate_mixSetIneq_sub ht M rhs Λ emb hemb false T hT

private theorem liftSurrogate_mix2SetIneq_sub {m n t m' : ℕ} (ht : 0 < t)
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ)
    (emb : Fin m' ↪ Fin t) (hemb : StrictMono emb) (T : Finset (Fin m')) (hT : T.Nonempty) :
    let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ rhs)
    let b' : Fin m' → ℚ := fun u => β (emb u)
    let S : Finset (Fin t) := T.image emb
    let hS : S.Nonempty := Finset.Nonempty.image hT emb
    liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb (mix2SetIneq b' T hT) =
      mixSubGenIneq ht M rhs Λ true S hS := by
  simpa using liftSurrogate_mixSetIneq_sub ht M rhs Λ emb hemb true T hT

private theorem mixStep_col_of_scale {m' R : ℕ} (hm' : 2 ≤ m') (hR : 2 ≤ R)
    (ineqs : Fin R → GeIneq (m' + 1)) (μ : Fin R → ℚ) (d c₀ : ℚ)
    (target : GeIneq (m' + 1)) (hd_pos : 0 < d) (hc₀_pos : 0 < c₀)
    (hmu_nn : ∀ r : Fin R, r.val < R - 1 → 0 ≤ μ r)
    (hmu_last : μ ⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = -1)
    (hlast0 : (ineqs ⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩).coeff 0 = 1)
    (htarg0 : target.coeff 0 = 1)
    (hlast_i0 : (ineqs ⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩).coeff
      (⟨0, by omega⟩ : Fin m').succ = 0)
    (htarg_i0 : target.coeff (⟨0, by omega⟩ : Fin m').succ = c₀)
    (hdiff_i1 : target.coeff (⟨1, by omega⟩ : Fin m').succ -
      (ineqs ⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩).coeff
        (⟨1, by omega⟩ : Fin m').succ = -c₀)
    (heq_u2 : ∀ u : Fin m', 2 ≤ u.val →
      target.coeff u.succ = (ineqs ⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩).coeff u.succ)
    (hscale : scaleGeIneq d (mirIneq (Matrix.of fun r => (ineqs r).coeff)
      (fun r => (ineqs r).rhs) (fun r => μ r / d)) = target)
    (hcol_i0 : ((Matrix.of fun r => (ineqs r).coeff)ᵀ *ᵥ μ) (⟨0, by omega⟩ : Fin m').succ = d) :
    (Matrix.of fun r => (ineqs r).coeff)ᵀ *ᵥ (fun r => μ r / d) =
      Fin.cons 0 (fun u : Fin m' =>
        if u = ⟨0, by omega⟩ then 1 else if u = ⟨1, by omega⟩ then -1 else 0) := by
  let i₀ : Fin m' := ⟨0, by omega⟩
  let i₁ : Fin m' := ⟨1, by omega⟩
  let rLast : Fin R := ⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  let M : Matrix (Fin R) (Fin (m' + 1)) ℚ := Matrix.of fun r => (ineqs r).coeff
  let rhs : Fin R → ℚ := fun r => (ineqs r).rhs
  let lam : Fin R → ℚ := fun r => μ r / d
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hnegPos : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      fun r => if r.val = R - 1 then d⁻¹ else 0 := by
    ext r
    rcases Nat.lt_trichotomy r.val (R - 1) with hlt | heq | hgt
    · have hlam_nn : 0 ≤ lam r := div_nonneg (hmu_nn r hlt) hd_pos.le
      simp [DashG09MixingRankAndMIRProofCore.posPart, show r.val ≠ R - 1 by omega,
        max_eq_right (by linarith : -lam r ≤ 0)]
    · have hr_eq : r = rLast := Fin.ext heq
      have hlam_r : lam r = -d⁻¹ := by dsimp only [lam]; rw [hr_eq, hmu_last]; ring
      rw [hlam_r]
      simp [DashG09MixingRankAndMIRProofCore.posPart, heq, max_eq_left (inv_nonneg.mpr hd_pos.le)]
    · exact False.elim (by have := r.isLt; omega)
  have hM_negPos : Mᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      d⁻¹ • (ineqs rLast).coeff := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun r _ => by rw [congrFun hnegPos r], Finset.sum_eq_single rLast]
    · simp only [rLast, ↓reduceIte]; ring
    · intro r _ hrn; simp [show r.val ≠ R - 1 from fun h => hrn (Fin.ext h)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hlam_i0 : (Mᵀ *ᵥ lam) i₀.succ = 1 := by
    have hlam_eq : lam = d⁻¹ • μ := by ext r; simp [lam, div_eq_inv_mul]
    rw [hlam_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hcol_i0, inv_mul_cancel₀ hd_ne]
  have hcoeff_c : ∀ c : Fin (m' + 1),
      d * ((d⁻¹ • (ineqs rLast).coeff) c + mirBeta (lam ⬝ᵥ rhs) * (Mᵀ *ᵥ lam) c) =
        target.coeff c := by
    intro c
    have hc := congrFun (congrArg GeIneq.coeff hscale) c
    dsimp only [scaleGeIneq, mirIneq] at hc
    rw [hM_negPos] at hc
    exact hc
  have hdβ : d * mirBeta (lam ⬝ᵥ rhs) = c₀ := by
    have hc := hcoeff_c i₀.succ
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    rw [hlast_i0, hlam_i0, htarg_i0] at hc
    linarith
  change Mᵀ *ᵥ lam = Fin.cons 0 (fun u : Fin m' =>
    if u = i₀ then 1 else if u = i₁ then -1 else 0)
  ext c
  cases c using Fin.cases with
  | zero =>
    have hc := hcoeff_c 0
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    rw [hlast0, htarg0] at hc
    have hmul0 : (d * mirBeta (lam ⬝ᵥ rhs)) * (Mᵀ *ᵥ lam) 0 = 0 := by
      calc (d * mirBeta (lam ⬝ᵥ rhs)) * (Mᵀ *ᵥ lam) 0
          = d * (d⁻¹ * 1 + mirBeta (lam ⬝ᵥ rhs) * (Mᵀ *ᵥ lam) 0) - 1 := by
            field_simp [hd_ne]; ring
        _ = 1 - 1 := by rw [hc]
        _ = 0 := sub_self 1
    rw [hdβ] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left hc₀_pos.ne'
  | succ u =>
    simp only [Fin.cons_succ]
    by_cases hu0 : u = i₀
    · subst hu0; simp only [↓reduceIte]; exact hlam_i0
    · have hc := hcoeff_c u.succ
      simp only [Pi.smul_apply, smul_eq_mul] at hc
      have hdiff_mul : (d * mirBeta (lam ⬝ᵥ rhs)) * (Mᵀ *ᵥ lam) u.succ =
          target.coeff u.succ - (ineqs rLast).coeff u.succ := by
        calc (d * mirBeta (lam ⬝ᵥ rhs)) * (Mᵀ *ᵥ lam) u.succ
            = d * (d⁻¹ * (ineqs rLast).coeff u.succ + mirBeta (lam ⬝ᵥ rhs) * (Mᵀ *ᵥ lam) u.succ) -
              (ineqs rLast).coeff u.succ := by field_simp [hd_ne]; ring
          _ = _ := by rw [hc]
      by_cases hu1 : u = i₁
      · subst hu1
        rw [hdiff_i1, hdβ] at hdiff_mul
        have hres : c₀ * (Mᵀ *ᵥ lam) i₁.succ = c₀ * (-1) := by linarith
        have heq : (Mᵀ *ᵥ lam) i₁.succ = -1 := mul_left_cancel₀ hc₀_pos.ne' hres
        simp only [hu0, ↓reduceIte, heq]
      · have hu2 : 2 ≤ u.val := by
          have := Fin.ext_iff.not.mp hu0
          have := Fin.ext_iff.not.mp hu1
          dsimp [i₀, i₁] at *; omega
        rw [heq_u2 u hu2, sub_self, hdβ] at hdiff_mul
        have h0u := (mul_eq_zero.mp hdiff_mul).resolve_left hc₀_pos.ne'
        simp only [hu0, hu1, ↓reduceIte]
        exact h0u

private theorem finset_max'_insert_eq {α : Type*} [LinearOrder α] {a : α} {S T : Finset α}
    (hT : T.Nonempty) (hS : S.Nonempty) (hST : S = insert a T) (hle : ∃ b ∈ T, a ≤ b) :
    S.max' hS = T.max' hT := by
  subst hST
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun q hq => ?_
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · rcases hle with ⟨b, hbT, hab⟩; exact le_trans hab (Finset.le_max' T b hbT)
    · exact Finset.le_max' T q hqT
  · exact Finset.max'_subset hT (Finset.subset_insert a T)

private theorem mix1Step_col {m' : ℕ} (hm' : 2 ≤ m') {b' : Fin m' → ℚ}
    (hb_pos : ∀ j, 0 < b' j) (hb_le1 : ∀ j, b' j ≤ 1) (hb_mono : StrictMono b') :
    let i₀ : Fin m' := ⟨0, by omega⟩
    let i₁ : Fin m' := ⟨1, by omega⟩
    let d : ℚ := b' i₁
    let μ := mix1AppendixMu hm' b'
    (0 ≤ μ ⟨0, by omega⟩) ∧
    ((Matrix.of fun r => (mix1StepIneq b' hm' r).coeff)ᵀ *ᵥ (fun r => μ r / d) =
      Fin.cons 0 (fun u : Fin m' =>
        if u = i₀ then 1 else if u = i₁ then -1 else 0)) := by
  intro i₀ i₁ d μ
  have hb0_lt1 : b' i₀ < 1 := lt_of_lt_of_le (hb_mono (Fin.mk_lt_mk.mpr (by omega))) (hb_le1 i₁)
  have h1b0_pos : 0 < 1 - b' i₀ := sub_pos.mpr hb0_lt1
  have hb10_pos : 0 < b' i₁ - b' i₀ := sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hmu0_nn : 0 ≤ μ ⟨0, by omega⟩ := div_nonneg hb10_pos.le h1b0_pos.le
  refine ⟨hmu0_nn, ?_⟩
  let iLast : Fin m' := ⟨m' - 1, by omega⟩
  have hbL0_pos : 0 < b' iLast - b' i₀ := sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hmu_nn : ∀ r : Fin (m' + 1), r.val < m' → 0 ≤ μ r := fun r hr => by
    dsimp only [μ, mix1AppendixMu]
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceIte]; exact hmu0_nn
    · by_cases h1 : r.val = 1
      · simp only [h1, ↓reduceIte]
        have hfrac : 1 / (1 - b' i₀) ≤ 1 / (b' iLast - b' i₀) :=
          one_div_le_one_div_of_le hbL0_pos (by linarith [hb_le1 iLast])
        exact mul_nonneg hb10_pos.le (by linarith)
      · simp only [h0, h1, hr, ↓reduceIte, ↓reduceDIte]
        have hp : 0 < b' ⟨r.val - 1, by omega⟩ - b' i₀ :=
          sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
        have hfrac : 1 / (b' ⟨r.val, hr⟩ - b' i₀) ≤ 1 / (b' ⟨r.val - 1, by omega⟩ - b' i₀) :=
          one_div_le_one_div_of_le hp (sub_le_sub_right (hb_mono (Fin.mk_lt_mk.mpr (by omega))).le _)
        exact mul_nonneg hb10_pos.le (by linarith)
  have hmu_sum_lt : (∑ r : Fin (m' + 1), if r.val < m' then μ r else 0) = 1 := by
    have hsplit : (∑ r : Fin (m' + 1), if r.val < m' then μ r else 0) =
        μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ +
          ∑ r : Fin (m' + 1), if 2 ≤ r.val ∧ r.val < m' then μ r else 0 := by
      have hfn : ∀ r : Fin (m' + 1), (if r.val < m' then μ r else 0) =
          (if r = ⟨0, by omega⟩ then μ r else 0) + (if r = ⟨1, by omega⟩ then μ r else 0) +
            (if 2 ≤ r.val ∧ r.val < m' then μ r else 0) := fun r => by
        have := r.isLt
        by_cases h0 : r = ⟨0, by omega⟩
        · have h0v : r.val = 0 := congrArg Fin.val h0
          simp [h0, show (0 : ℕ) < m' by omega]
        · by_cases h1 : r = ⟨1, by omega⟩
          · simp [h1, show (1 : ℕ) < m' by omega]
          · have h0v : r.val ≠ 0 := fun h => h0 (Fin.ext h)
            have h1v : r.val ≠ 1 := fun h => h1 (Fin.ext h)
            have hr0 : r ≠ 0 := fun h => h0 (Fin.ext (congrArg Fin.val h))
            by_cases hm : r.val < m' <;> simp [h1, hr0, hm, show 2 ≤ r.val by omega]
      simp_rw [hfn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    have htail : (∑ r : Fin (m' + 1), if 2 ≤ r.val ∧ r.val < m' then μ r else 0) =
        1 - (b' i₁ - b' i₀) / (b' iLast - b' i₀) := by
      let f : ℕ → ℚ := fun k =>
        if hk : k + 1 < m' then (b' i₁ - b' i₀) / (b' ⟨k + 1, hk⟩ - b' i₀) else 0
      have hbij : (∑ r : Fin (m' + 1), if 2 ≤ r.val ∧ r.val < m' then μ r else 0) =
          ∑ k ∈ Finset.range (m' - 2), (f k - f (k + 1)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ => r.val - 2)
          (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun a ha b hb h => Fin.ext (by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2; omega))
          (fun k hk => ⟨⟨k + 2, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨by change 2 ≤ k + 2; omega,
               by have := Finset.mem_range.mp hk; change k + 2 < m'; omega⟩⟩,
            by change k + 2 - 2 = k; omega⟩)
          (fun r hr => by
            have hr' := (Finset.mem_filter.mp hr).2
            dsimp only [μ, mix1AppendixMu]
            simp only [show r.val ≠ 0 by omega, show r.val ≠ 1 by omega, hr'.2,
              ↓reduceIte, ↓reduceDIte]
            simp only [f, show r.val - 2 + 1 < m' by omega, show r.val - 2 + 1 + 1 < m' by omega,
              ↓reduceDIte]
            have h1 : (⟨r.val - 1, by omega⟩ : Fin m') = ⟨r.val - 2 + 1, by omega⟩ :=
              Fin.ext (by change r.val - 1 = r.val - 2 + 1; omega)
            have h2 : (⟨r.val, hr'.2⟩ : Fin m') = ⟨r.val - 2 + 1 + 1, by omega⟩ :=
              Fin.ext (by change r.val = r.val - 2 + 1 + 1; omega)
            rw [h1, h2]; ring)
      rw [hbij, sum_range_inv_diff]
      have hf0 : f 0 = 1 := by
        simp only [f, show 0 + 1 < m' by omega, ↓reduceDIte,
          show (⟨0 + 1, _⟩ : Fin m') = i₁ from rfl]
        exact div_self hb10_pos.ne'
      have hfl : f (m' - 2) = (b' i₁ - b' i₀) / (b' iLast - b' i₀) := by
        simp only [f, show m' - 2 + 1 < m' by omega, ↓reduceDIte]
        have hi : (⟨m' - 2 + 1, by omega⟩ : Fin m') = iLast :=
          Fin.ext (by dsimp only [iLast]; omega)
        rw [hi]
      rw [hf0, hfl]
    have h01 : μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ = (b' i₁ - b' i₀) / (b' iLast - b' i₀) := by
      dsimp only [μ, mix1AppendixMu]
      simp only [↓reduceIte, one_ne_zero]
      dsimp only [i₀, i₁, iLast] at h1b0_pos hbL0_pos ⊢
      field_simp [h1b0_pos.ne', hbL0_pos.ne']; ring
    rw [hsplit, h01, htail]; ring
  have hcol_i0 : ((Matrix.of fun r => (mix1StepIneq b' hm' r).coeff)ᵀ *ᵥ μ) i₀.succ = d := by
    have hcoeff_z0 : ∀ r : Fin (m' + 1), (mix1StepIneq b' hm' r).coeff i₀.succ =
        if r.val = 0 then 1 else if r.val < m' then b' i₀ else 0 := by
      intro r
      by_cases h0 : r.val = 0
      · simp only [mix1StepIneq, h0, ↓reduceDIte, Fin.cons_succ, ↓reduceIte, i₀]
      · by_cases h1 : r.val = 1
        · have hfil : ({⟨0, by omega⟩} : Finset (Fin m')).filter (· < i₀) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl hq; exact lt_irrefl _ hq
          have hmem0 : i₀ ∈ ({⟨0, by omega⟩} : Finset (Fin m')) := Finset.mem_singleton.mpr rfl
          have hnot_fil : ¬ (({⟨0, by omega⟩} : Finset (Fin m')).filter (· < i₀)).Nonempty := by
            rw [hfil]; exact Finset.not_nonempty_empty
          simp only [mix1StepIneq, h1, show (1 : ℕ) < m' by omega, Nat.one_ne_zero,
            ↓reduceDIte, ↓reduceIte, mix1SetIneq, mix1SetZCoeff, Fin.cons_succ, hmem0, hnot_fil]
        · by_cases hlt : r.val < m'
          · let S := insert (⟨0, by omega⟩ : Fin m') (Finset.univ.filter fun j : Fin m' => r.val ≤ j.val)
            have hfil : S.filter (· < i₀) = ∅ := by
              ext q; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty,
                iff_false, not_and]; rintro (rfl | ⟨_, h⟩) hq; exact lt_irrefl _ hq; change q.val < 0 at hq; omega
            have hmem0 : i₀ ∈ insert (⟨0, by omega⟩ : Fin m')
                (Finset.univ.filter fun j : Fin m' => r.val ≤ j.val) := Finset.mem_insert_self _ _
            have hnot_fil : ¬ ((insert (⟨0, by omega⟩ : Fin m')
                (Finset.univ.filter fun j : Fin m' => r.val ≤ j.val)).filter (· < i₀)).Nonempty := by
              change ¬ (S.filter (· < i₀)).Nonempty; rw [hfil]; exact Finset.not_nonempty_empty
            simp only [mix1StepIneq, h0, h1, hlt, ↓reduceDIte, ↓reduceIte, mix1SetIneq,
              mix1SetZCoeff, Fin.cons_succ, hmem0, hnot_fil]
          · have hnot0 : i₀ ∉ Finset.univ.filter (fun j : Fin m' => 1 ≤ j.val) := by
              simp [i₀]
            simp only [mix1StepIneq, h0, h1, hlt, ↓reduceDIte, ↓reduceIte, mix1SetIneq,
              mix1SetZCoeff, Fin.cons_succ, hnot0]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    have hpt : ∀ r : Fin (m' + 1), (mix1StepIneq b' hm' r).coeff i₀.succ * μ r =
        (if r = ⟨0, by omega⟩ then (1 - b' i₀) * μ r else 0) +
          b' i₀ * (if r.val < m' then μ r else 0) := by
      intro r
      rw [hcoeff_z0 r]
      by_cases h0 : r = ⟨0, by omega⟩
      · subst h0
        have hlt : (⟨0, by omega⟩ : Fin (m' + 1)).val < m' := by show 0 < m'; omega
        simp only [hlt, ↓reduceIte]; ring
      · have h0v : r.val ≠ 0 := fun h => h0 (Fin.ext h)
        by_cases hlt : r.val < m'
        · simp only [h0v, h0, hlt, ↓reduceIte]; ring
        · simp only [h0v, h0, hlt, ↓reduceIte]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ← Finset.mul_sum,
      hmu_sum_lt]
    simp only [↓reduceIte]
    dsimp only [μ, mix1AppendixMu]
    simp only [↓reduceIte]
    dsimp only [i₀] at h1b0_pos ⊢
    field_simp [h1b0_pos.ne']; ring
  let Tset : Finset (Fin m') := Finset.univ.filter fun j : Fin m' => 1 ≤ j.val
  have hTne : Tset.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₁]⟩⟩
  have hlast_eq : (mix1StepIneq b' hm' ⟨m' + 1 - 1, by omega⟩).coeff =
      (mix1SetIneq b' Tset hTne).coeff := by
    have hr : (⟨m' + 1 - 1, by omega⟩ : Fin (m' + 1)) = ⟨m', by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel m' 1)
    rw [hr]
    simp [mix1StepIneq, show m' ≠ 0 by omega, show m' ≠ 1 by omega, Tset]
  have hfil_u1 : (Finset.univ : Finset (Fin m')).filter (· < i₁) = {i₀} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.lt_def, i₀, i₁]
    constructor <;> intro h <;> omega
  have hfil_t1 : Tset.filter (· < i₁) = ∅ := by
    ext q; simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]; intro h1 hlt; change 1 ≤ q.val at h1; change q.val < 1 at hlt; omega
  have hfil0 : (Finset.univ : Finset (Fin m')).filter (· < i₀) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; intro hq; change q.val < 0 at hq; omega
  have hlast0 : (mix1StepIneq b' hm' ⟨m' + 1 - 1, by omega⟩).coeff 0 = 1 := by
    rw [hlast_eq]; rfl
  have hlast_i0 : (mix1StepIneq b' hm' ⟨m' + 1 - 1, by omega⟩).coeff
      (⟨0, by omega⟩ : Fin m').succ = 0 := by
    rw [hlast_eq]
    have hnot : (⟨0, by omega⟩ : Fin m') ∉ Tset := by simp [Tset]
    simp only [mix1SetIneq, mix1SetZCoeff, Fin.cons_succ, hnot, ↓reduceIte]
  have htarg_i0 : (mix1SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff
      (⟨0, by omega⟩ : Fin m').succ = b' i₀ := by
    change (mix1SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff i₀.succ = b' i₀
    have hnot_fil : ¬ ((Finset.univ : Finset (Fin m')).filter (· < i₀)).Nonempty := by
      rw [hfil0]; exact Finset.not_nonempty_empty
    simp only [mix1SetIneq, mix1SetZCoeff, Fin.cons_succ, Finset.mem_univ, ↓reduceIte,
      hnot_fil, ↓reduceDIte]
  have hdiff_i1 : (mix1SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff
        (⟨1, by omega⟩ : Fin m').succ -
      (mix1StepIneq b' hm' ⟨m' + 1 - 1, by omega⟩).coeff
        (⟨1, by omega⟩ : Fin m').succ = -(b' i₀) := by
    rw [hlast_eq]
    change (mix1SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff i₁.succ -
      (mix1SetIneq b' Tset hTne).coeff i₁.succ = -(b' i₀)
    have hne1 : ((Finset.univ : Finset (Fin m')).filter (· < i₁)).Nonempty :=
      ⟨i₀, by rw [hfil_u1]; exact Finset.mem_singleton_self i₀⟩
    have hnot_t1 : ¬ (Tset.filter (· < i₁)).Nonempty := by
      rw [hfil_t1]; exact Finset.not_nonempty_empty
    have hmem_t1 : i₁ ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    simp only [mix1SetIneq, mix1SetZCoeff, Fin.cons_succ, Finset.mem_univ, ↓reduceIte,
      hmem_t1, hne1, hnot_t1, ↓reduceDIte]
    have hmx1 : ((Finset.univ : Finset (Fin m')).filter (· < i₁)).max' hne1 = i₀ := by
      simp [hfil_u1]
    rw [hmx1]; ring
  have heq_u2 : ∀ u : Fin m', 2 ≤ u.val →
      (mix1SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff u.succ =
      (mix1StepIneq b' hm' ⟨m' + 1 - 1, by omega⟩).coeff u.succ := by
    intro u hu2
    rw [hlast_eq]
    have hfil_eq : (Finset.univ : Finset (Fin m')).filter (· < u) =
        insert i₀ (Tset.filter (· < u)) := by
      ext q; simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]
      constructor
      · intro hlt; by_cases hq0 : q.val = 0; exact Or.inl hq0; exact Or.inr ⟨by omega, hlt⟩
      · rintro (hq0 | ⟨_, hlt⟩)
        · change q.val < u.val; omega
        · exact hlt
    have hne_t : (Tset.filter (· < u)).Nonempty :=
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        Fin.mk_lt_mk.mpr (by omega)⟩⟩
    have hne_u : ((Finset.univ : Finset (Fin m')).filter (· < u)).Nonempty :=
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩⟩
    have hmx_eq : ((Finset.univ : Finset (Fin m')).filter (· < u)).max' hne_u =
        (Tset.filter (· < u)).max' hne_t :=
      finset_max'_insert_eq hne_t hne_u hfil_eq
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
          Fin.mk_lt_mk.mpr (by omega)⟩, Fin.mk_le_mk.mpr (by omega)⟩
    have hmem_tu : u ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    simp only [mix1SetIneq, mix1SetZCoeff, Fin.cons_succ, Finset.mem_univ, hmem_tu, ↓reduceIte]
    split_ifs
    rw [hmx_eq]
  refine mixStep_col_of_scale hm' (by omega : 2 ≤ m' + 1) (mix1StepIneq b' hm') μ d (b' i₀)
    (mix1SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩) (hb_pos i₁) (hb_pos i₀) hmu_nn
    (by simp [μ, mix1AppendixMu, show m' ≠ 0 by omega, show m' ≠ 1 by omega])
    hlast0 rfl hlast_i0 htarg_i0 hdiff_i1 heq_u2
    (mix1_appendix_mir_derivation hm' hb_pos hb_le1 hb_mono).2 hcol_i0

private theorem mix2Step_col {m' : ℕ} (hm' : 2 ≤ m') {b' : Fin m' → ℚ}
    (hb_pos : ∀ j, 0 < b' j) (hb_le1 : ∀ j, b' j ≤ 1) (hb_mono : StrictMono b') :
    let i₀ : Fin m' := ⟨0, by omega⟩
    let i₁ : Fin m' := ⟨1, by omega⟩
    let iLast : Fin m' := ⟨m' - 1, by omega⟩
    let d : ℚ := b' i₁ + 1 - b' iLast
    let μ := mix2Mu hm' b'
    (0 ≤ μ ⟨0, by omega⟩) ∧
    ((Matrix.of fun r => (mix2StepIneq b' hm' r).coeff)ᵀ *ᵥ (fun r => μ r / d) =
      Fin.cons 0 (fun u : Fin m' =>
        if u = i₀ then 1 else if u = i₁ then -1 else 0)) := by
  intro i₀ i₁ iLast d μ
  have hbL0_pos : 0 < b' iLast - b' i₀ := sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hb10_pos : 0 < b' i₁ - b' i₀ := sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hmu0_nn : 0 ≤ μ ⟨0, by omega⟩ := div_nonneg hb10_pos.le hbL0_pos.le
  refine ⟨hmu0_nn, ?_⟩
  have hd_pos : 0 < d := by dsimp only [d]; linarith [hb_pos i₁, hb_le1 iLast]
  have hmu_nn : ∀ r : Fin m', r.val < m' - 1 → 0 ≤ μ r := fun r hr => by
    dsimp only [μ, mix2Mu]
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceIte]; exact hmu0_nn
    · simp only [h0, hr, ↓reduceIte, ↓reduceDIte]
      have hp : 0 < b' ⟨r.val, by omega⟩ - b' i₀ :=
        sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
      have hfrac : 1 / (b' ⟨r.val + 1, by omega⟩ - b' i₀) ≤ 1 / (b' ⟨r.val, by omega⟩ - b' i₀) :=
        one_div_le_one_div_of_le hp (sub_le_sub_right (hb_mono (Fin.mk_lt_mk.mpr (by omega))).le _)
      exact mul_nonneg hb10_pos.le (by linarith)
  have hmu_sum_lt : (∑ r : Fin m', if r.val < m' - 1 then μ r else 0) = 1 := by
    have hsplit : (∑ r : Fin m', if r.val < m' - 1 then μ r else 0) =
        μ ⟨0, by omega⟩ + ∑ r : Fin m', if 1 ≤ r.val ∧ r.val < m' - 1 then μ r else 0 := by
      have hfn : ∀ r : Fin m', (if r.val < m' - 1 then μ r else 0) =
          (if r = ⟨0, by omega⟩ then μ r else 0) +
            (if 1 ≤ r.val ∧ r.val < m' - 1 then μ r else 0) := fun r => by
        by_cases h0 : r = ⟨0, by omega⟩
        · simp [h0, show (0 : ℕ) < m' - 1 by omega]
        · have h0v : r.val ≠ 0 := fun h => h0 (Fin.ext h)
          by_cases hlt : r.val < m' - 1 <;> simp [h0, hlt, show 1 ≤ r.val by omega]
      simp_rw [hfn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    have htail : (∑ r : Fin m', if 1 ≤ r.val ∧ r.val < m' - 1 then μ r else 0) =
        1 - (b' i₁ - b' i₀) / (b' iLast - b' i₀) := by
      let f : ℕ → ℚ := fun k =>
        if hk : k + 1 < m' then (b' i₁ - b' i₀) / (b' ⟨k + 1, hk⟩ - b' i₀) else 0
      have hbij : (∑ r : Fin m', if 1 ≤ r.val ∧ r.val < m' - 1 then μ r else 0) =
          ∑ k ∈ Finset.range (m' - 2), (f k - f (k + 1)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ => r.val - 1)
          (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun a ha b hb h => Fin.ext (by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2; omega))
          (fun k hk => ⟨⟨k + 1, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨by change 1 ≤ k + 1; omega,
               by have := Finset.mem_range.mp hk; change k + 1 < m' - 1; omega⟩⟩,
            by change k + 1 - 1 = k; omega⟩)
          (fun r hr => by
            have hr' := (Finset.mem_filter.mp hr).2
            dsimp only [μ, mix2Mu]
            simp only [show r.val ≠ 0 by omega, hr'.2, ↓reduceIte, ↓reduceDIte]
            simp only [f, show r.val - 1 + 1 < m' by omega, show r.val - 1 + 1 + 1 < m' by omega,
              ↓reduceDIte]
            have h1 : (⟨r.val, by omega⟩ : Fin m') = ⟨r.val - 1 + 1, by omega⟩ :=
              Fin.ext (by change r.val = r.val - 1 + 1; omega)
            have h2 : (⟨r.val + 1, by omega⟩ : Fin m') = ⟨r.val - 1 + 1 + 1, by omega⟩ :=
              Fin.ext (by change r.val + 1 = r.val - 1 + 1 + 1; omega)
            rw [h1, h2]; ring)
      rw [hbij, sum_range_inv_diff]
      have hf0 : f 0 = 1 := by
        simp only [f, show 0 + 1 < m' by omega, ↓reduceDIte,
          show (⟨0 + 1, _⟩ : Fin m') = i₁ from rfl]
        exact div_self hb10_pos.ne'
      have hfl : f (m' - 2) = (b' i₁ - b' i₀) / (b' iLast - b' i₀) := by
        simp only [f, show m' - 2 + 1 < m' by omega, ↓reduceDIte]
        have hi : (⟨m' - 2 + 1, by omega⟩ : Fin m') = iLast :=
          Fin.ext (by dsimp only [iLast]; omega)
        rw [hi]
      rw [hf0, hfl]
    have h0 : μ ⟨0, by omega⟩ = (b' i₁ - b' i₀) / (b' iLast - b' i₀) := by
      dsimp only [μ, mix2Mu]
      simp only [↓reduceIte]; rfl
    rw [hsplit, h0, htail]; ring
  have hmax_all : ∀ (S : Finset (Fin m')) (hS : S.Nonempty), iLast ∈ S → S.max' hS = iLast := by
    intro S hS hmem
    exact le_antisymm (Finset.max'_le _ _ _ fun q _ => show q.val ≤ m' - 1 by have := q.isLt; omega)
      (Finset.le_max' _ _ hmem)
  have hcol_i0 : ((Matrix.of fun r => (mix2StepIneq b' hm' r).coeff)ᵀ *ᵥ μ) i₀.succ = d := by
    have hcoeff_z0 : ∀ r : Fin m', (mix2StepIneq b' hm' r).coeff i₀.succ =
        if r.val = 0 then 1 else if r.val < m' - 1 then b' i₀ + 1 - b' iLast else 0 := by
      intro r
      by_cases h0 : r.val = 0
      · simp only [mix2StepIneq, h0, ↓reduceIte, Fin.cons_succ, i₀]
      · by_cases hlt : r.val < m' - 1
        · let S := insert (⟨0, by omega⟩ : Fin m') (Finset.univ.filter fun j : Fin m' => r.val + 1 ≤ j.val)
          have hfil : S.filter (· < i₀) = ∅ := by
            ext q; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty,
              iff_false, not_and]; rintro (rfl | ⟨_, h⟩) hq; exact lt_irrefl _ hq; change q.val < 0 at hq; omega
          have hmaxS : S.max' ⟨i₀, Finset.mem_insert_self _ _⟩ = iLast :=
            hmax_all S _ (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change r.val + 1 ≤ m' - 1; omega⟩))
          have hmem0 : i₀ ∈ S := Finset.mem_insert_self _ _
          have hnot_fil : ¬ (S.filter (· < i₀)).Nonempty := by
            rw [hfil]; exact Finset.not_nonempty_empty
          simp only [mix2StepIneq, h0, hlt, ↓reduceIte, mix2SetIneq, mix2SetZCoeff, Fin.cons_succ]
          change (if i₀ ∈ S then
              if hne : (S.filter (· < i₀)).Nonempty then b' i₀ - b' ((S.filter (· < i₀)).max' hne)
              else b' i₀ + 1 - b' (S.max' ⟨i₀, hmem0⟩) else 0) = b' i₀ + 1 - b' iLast
          simp only [hmem0, ↓reduceIte, hnot_fil, ↓reduceDIte, hmaxS]
        · have hnot0 : i₀ ∉ Finset.univ.filter (fun j : Fin m' => 1 ≤ j.val) := by simp [i₀]
          simp only [mix2StepIneq, h0, hlt, ↓reduceIte, mix2SetIneq, mix2SetZCoeff, Fin.cons_succ,
            hnot0]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    have hpt : ∀ r : Fin m', (mix2StepIneq b' hm' r).coeff i₀.succ * μ r =
        (if r = ⟨0, by omega⟩ then (b' iLast - b' i₀) * μ r else 0) +
          (b' i₀ + 1 - b' iLast) * (if r.val < m' - 1 then μ r else 0) := by
      intro r
      rw [hcoeff_z0 r]
      by_cases h0 : r = ⟨0, by omega⟩
      · subst h0
        have hlt : (⟨0, by omega⟩ : Fin m').val < m' - 1 := by show 0 < m' - 1; omega
        simp only [hlt, ↓reduceIte]; ring
      · have h0v : r.val ≠ 0 := fun h => h0 (Fin.ext h)
        by_cases hlt : r.val < m' - 1
        · simp only [h0v, h0, hlt, ↓reduceIte]; ring
        · simp only [h0v, h0, hlt, ↓reduceIte]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ← Finset.mul_sum,
      hmu_sum_lt]
    simp only [↓reduceIte]
    dsimp only [μ, mix2Mu]
    simp only [↓reduceIte]
    dsimp only [i₀, i₁, iLast, d] at hbL0_pos ⊢
    field_simp [hbL0_pos.ne']; ring
  let Tset : Finset (Fin m') := Finset.univ.filter fun j : Fin m' => 1 ≤ j.val
  have hTne : Tset.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₁]⟩⟩
  have hlast_eq : (mix2StepIneq b' hm' ⟨m' - 1, by omega⟩).coeff =
      (mix2SetIneq b' Tset hTne).coeff := by
    have hr : (⟨m' - 1, by omega⟩ : Fin m') = iLast := rfl
    rw [hr]
    simp [mix2StepIneq, show iLast.val ≠ 0 by change m' - 1 ≠ 0; omega,
      show ¬ (iLast.val < m' - 1) by change ¬ (m' - 1 < m' - 1); omega, Tset]
  have hmax_univ : (Finset.univ : Finset (Fin m')).max' ⟨i₀, Finset.mem_univ _⟩ = iLast :=
    hmax_all _ _ (Finset.mem_univ _)
  have hmax_T : Tset.max' hTne = iLast :=
    hmax_all _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 1 ≤ m' - 1; omega⟩)
  have hfil_u1 : (Finset.univ : Finset (Fin m')).filter (· < i₁) = {i₀} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.lt_def, i₀, i₁]
    constructor <;> intro h <;> omega
  have hfil_t1 : Tset.filter (· < i₁) = ∅ := by
    ext q; simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]; intro h1 hlt; change 1 ≤ q.val at h1; change q.val < 1 at hlt; omega
  have hfil0 : (Finset.univ : Finset (Fin m')).filter (· < i₀) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; intro hq; change q.val < 0 at hq; omega
  have hdβ_pos : 0 < b' i₀ + 1 - b' iLast := by linarith [hb_pos i₀, hb_le1 iLast]
  have hlast0 : (mix2StepIneq b' hm' ⟨m' - 1, by omega⟩).coeff 0 = 1 := by
    rw [hlast_eq]; rfl
  have hlast_i0 : (mix2StepIneq b' hm' ⟨m' - 1, by omega⟩).coeff
      (⟨0, by omega⟩ : Fin m').succ = 0 := by
    rw [hlast_eq]
    have hnot : (⟨0, by omega⟩ : Fin m') ∉ Tset := by simp [Tset]
    simp only [mix2SetIneq, mix2SetZCoeff, Fin.cons_succ, hnot, ↓reduceIte]
  have htarg_i0 : (mix2SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff
      (⟨0, by omega⟩ : Fin m').succ = b' i₀ + 1 - b' iLast := by
    change (mix2SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff i₀.succ = b' i₀ + 1 - b' iLast
    have hnot_fil : ¬ ((Finset.univ : Finset (Fin m')).filter (· < i₀)).Nonempty := by
      rw [hfil0]; exact Finset.not_nonempty_empty
    simp only [mix2SetIneq, mix2SetZCoeff, Fin.cons_succ, Finset.mem_univ, ↓reduceIte,
      hnot_fil, ↓reduceDIte, hmax_univ]
  have hdiff_i1 : (mix2SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff
        (⟨1, by omega⟩ : Fin m').succ -
      (mix2StepIneq b' hm' ⟨m' - 1, by omega⟩).coeff
        (⟨1, by omega⟩ : Fin m').succ = -(b' i₀ + 1 - b' iLast) := by
    rw [hlast_eq]
    change (mix2SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff i₁.succ -
      (mix2SetIneq b' Tset hTne).coeff i₁.succ = -(b' i₀ + 1 - b' iLast)
    have hne1 : ((Finset.univ : Finset (Fin m')).filter (· < i₁)).Nonempty :=
      ⟨i₀, by rw [hfil_u1]; exact Finset.mem_singleton_self i₀⟩
    have hnot_t1 : ¬ (Tset.filter (· < i₁)).Nonempty := by
      rw [hfil_t1]; exact Finset.not_nonempty_empty
    have hmem_t1 : i₁ ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    simp only [mix2SetIneq, mix2SetZCoeff, Fin.cons_succ, Finset.mem_univ, ↓reduceIte,
      hmem_t1, hne1, hnot_t1, ↓reduceDIte, hmax_T]
    have hmx1 : ((Finset.univ : Finset (Fin m')).filter (· < i₁)).max' hne1 = i₀ := by
      simp [hfil_u1]
    rw [hmx1]; ring
  have heq_u2 : ∀ u : Fin m', 2 ≤ u.val →
      (mix2SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩).coeff u.succ =
      (mix2StepIneq b' hm' ⟨m' - 1, by omega⟩).coeff u.succ := by
    intro u hu2
    rw [hlast_eq]
    have hfil_eq : (Finset.univ : Finset (Fin m')).filter (· < u) =
        insert i₀ (Tset.filter (· < u)) := by
      ext q; simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]
      constructor
      · intro hlt; by_cases hq0 : q.val = 0; exact Or.inl hq0; exact Or.inr ⟨by omega, hlt⟩
      · rintro (hq0 | ⟨_, hlt⟩)
        · change q.val < u.val; omega
        · exact hlt
    have hne_t : (Tset.filter (· < u)).Nonempty :=
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        Fin.mk_lt_mk.mpr (by omega)⟩⟩
    have hne_u : ((Finset.univ : Finset (Fin m')).filter (· < u)).Nonempty :=
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩⟩
    have hmx_eq : ((Finset.univ : Finset (Fin m')).filter (· < u)).max' hne_u =
        (Tset.filter (· < u)).max' hne_t :=
      finset_max'_insert_eq hne_t hne_u hfil_eq
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
          Fin.mk_lt_mk.mpr (by omega)⟩, Fin.mk_le_mk.mpr (by omega)⟩
    have hmem_tu : u ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    simp only [mix2SetIneq, mix2SetZCoeff, Fin.cons_succ, Finset.mem_univ, hmem_tu, ↓reduceIte]
    split_ifs
    rw [hmx_eq]
  refine mixStep_col_of_scale hm' hm' (mix2StepIneq b' hm') μ d (b' i₀ + 1 - b' iLast)
    (mix2SetIneq b' Finset.univ ⟨i₀, Finset.mem_univ _⟩) hd_pos hdβ_pos hmu_nn
    (by simp [μ, mix2Mu, show m' - 1 ≠ 0 by omega])
    hlast0 rfl hlast_i0 htarg_i0 hdiff_i1 heq_u2
    (mix2_mir_derivation hm' hb_pos hb_le1 hb_mono).2 hcol_i0

private theorem sum_prefix_fin {α : Type*} [AddCommMonoid α] {k m : ℕ} (hk : k ≤ m)
    (g : Fin k → α) (f : Fin m → α) (hf : ∀ j : Fin k, f ⟨j.val, by omega⟩ = g j)
    (f0 : Fin m → ℚ) (hf0 : ∀ r : Fin m, ¬ r.val < k → f0 r = 0)
    (smulF : ℚ → α → α) (hzero : ∀ x, smulF 0 x = 0) :
    (∑ r : Fin m, smulF (f0 r) (f r)) =
      ∑ j : Fin k, smulF (f0 ⟨j.val, by omega⟩) (g j) := by
  let S : Finset (Fin m) := Finset.univ.filter fun r => r.val < k
  have hsub : (∑ r ∈ S, smulF (f0 r) (f r)) = ∑ r : Fin m, smulF (f0 r) (f r) :=
    Finset.sum_subset (Finset.subset_univ S) fun r _ hr => by
      have hnot : ¬ r.val < k := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hf0 r hnot, hzero]
  rw [← hsub]
  refine (Finset.sum_bij (fun (j : Fin k) _ => (⟨j.val, by omega⟩ : Fin m))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun a _ b _ h => Fin.ext (by simpa using h))
    (fun r hr => ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ => by rw [hf j])).symm

private theorem prefix_mir_eq {n : ℕ} {base avail : List (GeIneq n)}
    (hle : base.length ≤ avail.length)
    (hpref : ∀ j : Fin base.length, avail[j.val] = base[j.val])
    (v : Fin base.length → ℚ) :
    let v' : Fin avail.length → ℚ := fun r => if hr : r.val < base.length then v ⟨r.val, hr⟩ else 0
    (geIneqListMat avail)ᵀ *ᵥ v' = (geIneqListMat base)ᵀ *ᵥ v ∧
    v' ⬝ᵥ geIneqListRhs avail = v ⬝ᵥ geIneqListRhs base ∧
    (geIneqListMat avail)ᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-v' r)) =
      (geIneqListMat base)ᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-v r)) ∧
    (fun r => DashG09MixingRankAndMIRProofCore.posPart (-v' r)) ⬝ᵥ geIneqListRhs avail =
      (fun r => DashG09MixingRankAndMIRProofCore.posPart (-v r)) ⬝ᵥ geIneqListRhs base := by
  intro v'
  have hv'_eq : ∀ j : Fin base.length, v' ⟨j.val, by omega⟩ = v j := fun j => by
    simp [v', j.isLt]
  have hv'_zero : ∀ r : Fin avail.length, ¬ r.val < base.length → v' r = 0 := fun r hr => by
    simp [v', hr]
  have hneg_zero : ∀ r : Fin avail.length, ¬ r.val < base.length →
      DashG09MixingRankAndMIRProofCore.posPart (-v' r) = 0 := fun r hr => by
    simp [v', hr, DashG09MixingRankAndMIRProofCore.posPart]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, geIneqListMat, Matrix.of_apply]
    simpa only [hv'_eq] using sum_prefix_fin hle (fun j : Fin base.length => base[j.val].coeff i)
      (fun r : Fin avail.length => avail[r.val].coeff i) (fun j => by rw [hpref j]) v' hv'_zero
      (fun a b => b * a) (fun _ => mul_zero _)
  · simpa only [hv'_eq, geIneqListRhs, dotProduct] using sum_prefix_fin hle
      (fun j : Fin base.length => base[j.val].rhs) (fun r : Fin avail.length => avail[r.val].rhs)
      (fun j => by rw [hpref j]) v' hv'_zero (fun a b => a * b) (fun _ => zero_mul _)
  · ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, geIneqListMat, Matrix.of_apply]
    simpa only [hv'_eq] using sum_prefix_fin hle (fun j : Fin base.length => base[j.val].coeff i)
      (fun r : Fin avail.length => avail[r.val].coeff i) (fun j => by rw [hpref j])
      (fun r => DashG09MixingRankAndMIRProofCore.posPart (-v' r)) hneg_zero
      (fun a b => b * a) (fun _ => mul_zero _)
  · simpa only [hv'_eq, geIneqListRhs, dotProduct] using sum_prefix_fin hle
      (fun j : Fin base.length => base[j.val].rhs) (fun r : Fin avail.length => avail[r.val].rhs)
      (fun j => by rw [hpref j])
      (fun r => DashG09MixingRankAndMIRProofCore.posPart (-v' r)) hneg_zero
      (fun a b => a * b) (fun _ => zero_mul _)

private theorem isMIRStep_of_prefix {n : ℕ} {I : Finset (Fin n)} {base avail : List (GeIneq n)}
    {ineq : GeIneq n} (hle : base.length ≤ avail.length)
    (hpref : ∀ j : Fin base.length, avail[j.val] = base[j.val])
    (hstep : IsMIRStep I base ineq) : IsMIRStep I avail ineq := by
  rcases hstep with ⟨c, lam, hc, hlam, rfl⟩
  let lam' : Fin avail.length → ℚ := fun r =>
    if hr : r.val < base.length then lam ⟨r.val, hr⟩ else 0
  obtain ⟨hmat_lam, hrhs_lam, hmat_neg, hrhs_neg⟩ := prefix_mir_eq hle hpref lam
  refine ⟨c, lam', hc,
    ⟨fun i hi => hmat_lam ▸ hlam.1 i hi, fun i hi => hmat_lam ▸ hlam.2 i hi⟩, ?_⟩
  dsimp only [scaleGeIneq, mirIneq]
  rw [GeIneq.mk.injEq]
  refine ⟨?_, ?_⟩
  · dsimp only [lam']; rw [hmat_lam, hmat_neg, hrhs_lam]
  · dsimp only [lam']; rw [hrhs_lam, hrhs_neg]

private theorem isMIRWeakStep_absorb {n : ℕ} {I : Finset (Fin n)}
    {base avail : List (GeIneq n)} {mid ineq : GeIneq n}
    (hle : base.length ≤ avail.length)
    (hpref : ∀ j : Fin base.length, avail[j.val] = base[j.val])
    (hmid : IsMIRStep I avail mid)
    (u' : Fin base.length → ℚ) (c' : ℚ) (hu'_nn : ∀ j, 0 ≤ u' j) (hc' : 0 < c')
    (hcoeff : ineq.coeff = (geIneqListMat base)ᵀ *ᵥ u' + c' • mid.coeff)
    (hrhs : ineq.rhs ≤ u' ⬝ᵥ geIneqListRhs base + c' * mid.rhs) :
    IsMIRWeakStep I avail ineq := by
  rcases hmid with ⟨c₀, lam₀, hc₀, hlam₀, rfl⟩
  let u_pad : Fin avail.length → ℚ := fun r =>
    if hr : r.val < base.length then u' ⟨r.val, hr⟩ else 0
  obtain ⟨hmat_u, hrhs_u, _, _⟩ := prefix_mir_eq hle hpref u'
  refine ⟨u_pad, c' * c₀, lam₀, fun r => by
      dsimp only [u_pad]; split_ifs with hr; exact hu'_nn _; exact le_refl 0,
    mul_pos hc' hc₀, hlam₀, ?_, ?_⟩
  · rw [hcoeff, hmat_u]; simp [scaleGeIneq, mul_smul]
  · rw [hrhs_u]
    dsimp only [scaleGeIneq] at hrhs
    linarith [mul_assoc c' c₀ (mirIneq (geIneqListMat avail) (geIneqListRhs avail) lam₀).rhs]

private def mixTailItem {m n t : ℕ} (ht : 0 < t) (M : Matrix (Fin m) (Fin n) ℚ)
    (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (isType2 : Bool) (p : ℕ × ℕ) : GeIneq n :=
  if h : p.1 < p.2 ∧ p.2 < t then
    mixSubGenIneq ht M rhs Λ isType2 (mixTailSub t p.1 p.2)
      ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  else ⟨0, 0⟩

private def mixTailSeqGen {m n t : ℕ} (ht : 0 < t) (M : Matrix (Fin m) (Fin n) ℚ)
    (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (isType2 : Bool) : List (GeIneq n) :=
  (pairList t).map (mixTailItem ht M rhs Λ isType2)

private theorem mixTailSeqGen_length {m n t : ℕ} (ht : 0 < t) (M : Matrix (Fin m) (Fin n) ℚ)
    (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (isType2 : Bool) :
    (mixTailSeqGen ht M rhs Λ isType2).length = t * (t - 1) / 2 := by
  simp [mixTailSeqGen, pairList_length]

private theorem tailEmb_map_single0 {t i j : ℕ} (hi : i < j) (hj : j < t) :
    ({⟨0, by omega⟩} : Finset (Fin (t - j + 1))).image (tailEmb t i j hi hj) = {⟨i, by omega⟩} := by
  ext k; simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]
  rw [tailEmb_apply]; simp [Fin.ext_iff, eq_comm]

private theorem tailEmb_map_ge {t i j : ℕ} (hi : i < j) (hj : j < t) (r : ℕ)
    (hr2 : 2 ≤ r) (hrm : r < t - j + 1) :
    (insert (⟨0, by omega⟩ : Fin (t - j + 1))
      (Finset.univ.filter fun u : Fin (t - j + 1) => r ≤ u.val)).image (tailEmb t i j hi hj) =
      mixTailSub t i (j + r - 1) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    mixTailSub]
  constructor
  · rintro ⟨u, hu | hru, rfl⟩
    · rw [hu, tailEmb_apply]; simp
    · rw [tailEmb_apply]
      have hu0 : u.val ≠ 0 := by omega
      simp only [hu0, ↓reduceIte]; right; omega
  · rintro (hki | hkj)
    · refine ⟨⟨0, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
      rw [tailEmb_apply]; simp [hki]
    · have hklt := k.isLt
      refine ⟨⟨k.val - j + 1, by omega⟩, Or.inr (by change r ≤ k.val - j + 1; omega), Fin.ext ?_⟩
      rw [tailEmb_apply]
      have hne : k.val - j + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]; change j + (k.val - j + 1) - 1 = k.val; omega

private theorem tailEmb_map_tail {t i j : ℕ} (hi : i < j) (hj : j < t) :
    (Finset.univ.filter fun u : Fin (t - j + 1) => 1 ≤ u.val).image (tailEmb t i j hi hj) =
      if j + 1 < t then mixTailSub t j (j + 1) else {⟨t - 1, by omega⟩} := by
  by_cases hj1 : j + 1 < t
  · simp only [hj1, ↓reduceIte]
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mixTailSub]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [tailEmb_apply]
      have hu0 : u.val ≠ 0 := by omega
      simp only [hu0, ↓reduceIte]
      have hle : j ≤ j + u.val - 1 := by omega
      by_cases heq : j + u.val - 1 = j
      · left; exact heq
      · right; omega
    · intro hk
      have hk_ge : j ≤ k.val := by rcases hk with h | h <;> omega
      have hk_lt := k.isLt
      refine ⟨⟨k.val - j + 1, by omega⟩, by change 1 ≤ k.val - j + 1; omega, Fin.ext ?_⟩
      rw [tailEmb_apply]
      have hne : k.val - j + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]; change j + (k.val - j + 1) - 1 = k.val; omega
  · have hjn : j = t - 1 := by omega
    simp only [hj1, ↓reduceIte]
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [tailEmb_apply]
      have hu0 : u.val ≠ 0 := by omega
      have hu1 : u.val = 1 := by have := u.isLt; omega
      simp only [hu0, ↓reduceIte]; ext; change j + u.val - 1 = t - 1; omega
    · rintro rfl
      refine ⟨⟨1, by omega⟩, by simp, Fin.ext ?_⟩
      rw [tailEmb_apply]; simp [hjn]

private theorem mixSubGenIneq_sub_proof_irrel {m n t : ℕ} (ht : 0 < t)
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ)
    (isType2 : Bool) {S₁ S₂ : Finset (Fin t)} (hS : S₁ = S₂)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    mixSubGenIneq ht M rhs Λ isType2 S₁ h₁ = mixSubGenIneq ht M rhs Λ isType2 S₂ h₂ := by
  subst hS; rfl

private theorem mixSubGenIneq_ht_irrel {m n t : ℕ} {ht₁ ht₂ : 0 < t}
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ)
    (isType2 : Bool) (S : Finset (Fin t)) (hS : S.Nonempty) :
    mixSubGenIneq ht₁ M rhs Λ isType2 S hS = mixSubGenIneq ht₂ M rhs Λ isType2 S hS := rfl

private theorem mix1SetIneq_sub_proof_irrel {n : ℕ} (b : Fin n → ℚ)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    mix1SetIneq b S₁ h₁ = mix1SetIneq b S₂ h₂ := by
  subst hS; rfl

private theorem mix2SetIneq_sub_proof_irrel {n : ℕ} (b : Fin n → ℚ)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    mix2SetIneq b S₁ h₁ = mix2SetIneq b S₂ h₂ := by
  subst hS; rfl

private theorem mixTailSeqGen_last {m n t : ℕ} (ht2 : 2 ≤ t) (ht : 0 < t)
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (isType2 : Bool) :
    let seq := mixTailSeqGen ht M rhs Λ isType2
    let hpos : 0 < seq.length := by
      rw [mixTailSeqGen_length]; exact pairList_length_pos ht2 |>.trans_eq (pairList_length t)
    seq[seq.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
      mixSubGenIneq ht M rhs Λ isType2 Finset.univ ⟨⟨0, ht⟩, Finset.mem_univ _⟩ := by
  intro seq hpos
  have hget : seq[seq.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
      mixTailItem ht M rhs Λ isType2
        ((pairList t)[(pairList t).length - 1]'(Nat.sub_lt (pairList_length_pos ht2)
          Nat.zero_lt_one)) := by
    dsimp only [seq, mixTailSeqGen]
    simp only [List.length_map, List.getElem_map]
  rw [hget, pairList_last ht2]
  have hcond : (0 : ℕ) < 1 ∧ 1 < t := ⟨Nat.zero_lt_one, ht2⟩
  dsimp only [mixTailItem]
  split_ifs
  have huniv : mixTailSub t 0 1 = Finset.univ := by
    ext k; simp only [mixTailSub, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  exact mixSubGenIneq_sub_proof_irrel _ _ _ _ _ huniv _ _

private theorem add_add_one_lt_of_lt_sub {t p r m' : ℕ} (hm' : m' - 1 = t - p)
    (hr : r + 1 < m' - 1) : p + r + 1 < t := by
  have h : r + 1 < t - p := lt_of_lt_of_eq hr hm'
  have h2 := Nat.lt_sub_iff_add_lt.mp h
  rw [Nat.add_assoc, Nat.add_comm p (r + 1)]
  exact h2

private theorem mixTailSeqGen_isMIRProof {m n t : ℕ} (ht2 : 2 ≤ t) {I : Finset (Fin n)}
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ)
    (ht : 0 < t) (hΛ : IsMixingMatrix I M rhs Λ) (isType2 : Bool) (avail₀ : List (GeIneq n))
    (hm_le : m ≤ avail₀.length) (hM_base : ∀ j : Fin m, avail₀[j.val] = ⟨M j, rhs j⟩)
    (hinit : if isType2 then
        (∃ idxLast : Fin avail₀.length, m ≤ idxLast.val ∧ avail₀[idxLast.val] =
          mixSubGenIneq ht M rhs Λ true {⟨t - 1, by omega⟩} (Finset.singleton_nonempty _)) ∨
        (∀ (i : ℕ) (hi : i < t - 1),
          IsMIRStep I avail₀ (mixSubGenIneq ht M rhs Λ true (mixTailSub t i (t - 1))
            ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩))
      else
        ∃ idxS : Fin t ↪ Fin avail₀.length, (∀ k : Fin t, m ≤ (idxS k).val) ∧
          ∀ k : Fin t, avail₀[(idxS k).val] =
            mixSubGenIneq ht M rhs Λ false {k} (Finset.singleton_nonempty k)) :
    IsMIRProof I avail₀ (mixTailSeqGen ht M rhs Λ isType2) := by
  let seq := mixTailSeqGen ht M rhs Λ isType2
  have hseq_len : seq.length = (pairList t).length := by simp [seq, mixTailSeqGen]
  intro k hk
  have hk_seq : k < seq.length := hk
  have hk_pair : k < (pairList t).length := hseq_len ▸ hk
  let p := (pairList t)[k]
  obtain ⟨hip, hjp, hprev⟩ := pairList_spec hk_pair
  change p.1 < p.2 at hip
  change p.2 < t at hjp
  have hseq_k : seq[k] = mixSubGenIneq ht M rhs Λ isType2 (mixTailSub t p.1 p.2)
      ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ := by
    have hget_m : (List.map (mixTailItem ht M rhs Λ isType2) (pairList t))[k]'(by
        rw [List.length_map]; exact hk_pair) =
        mixTailItem ht M rhs Λ isType2 (pairList t)[k] :=
      List.getElem_map _
    change (List.map (mixTailItem ht M rhs Λ isType2) (pairList t))[k]'(by
        rw [List.length_map]; exact hk_pair) = _
    rw [hget_m]
    dsimp only [mixTailItem]
    split_ifs with hc
    · exact mixSubGenIneq_sub_proof_irrel ht M rhs Λ isType2 rfl _ _
    · exact False.elim (hc ⟨hip, hjp⟩)
  let m' := t - p.2 + 1
  have hm' : 2 ≤ m' := by dsimp only [m']; omega
  have hm'_sub : m' - 1 = t - p.2 := by dsimp only [m']; omega
  let emb : Fin m' ↪ Fin t := tailEmb t p.1 p.2 hip hjp
  have hemb : StrictMono emb := tailEmb_strictMono hip hjp
  let β : Fin t → ℚ := fun q => mirBeta (Λ q ⬝ᵥ rhs)
  let b' : Fin m' → ℚ := fun u => β (emb u)
  have hb'_pos : ∀ u, 0 < b' u := fun u => mirBeta_pos _
  have hb'_le1 : ∀ u, b' u ≤ 1 := fun u => mirBeta_le_one _
  have hb'_mono : StrictMono b' := fun a b hab => hΛ.2.2 (hemb hab)
  let L := avail₀ ++ seq.take k
  have hmL : m ≤ L.length := by simp [L]; omega
  have hL_base : ∀ j : Fin m, L[j.val] = ⟨M j, rhs j⟩ := fun j => by
    have hj_lt : j.val < avail₀.length := by omega
    rw [List.getElem_append_left hj_lt]; exact hM_base j
  have htail_entry : ∀ (i' j' : ℕ) (hi' : i' < j') (hj' : j' < t) (k' : ℕ)
      (hk' : k' < k) (heq : (pairList t)[k']'(lt_trans hk' hk_pair) = (i', j')),
      L[(avail₀.length + k')]'(by
        have h1 : (seq.take k).length = k := by simp [List.length_take, hk_seq.le]
        simp [L, h1, hk']) =
        mixSubGenIneq ht M rhs Λ isType2 (mixTailSub t i' j')
          ⟨⟨i', by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ := by
    intro i' j' hi' hj' k' hk' heq
    have hltL : avail₀.length ≤ avail₀.length + k' := Nat.le_add_right _ _
    rw [List.getElem_append_right hltL]
    simp only [Nat.add_sub_cancel_left, List.getElem_take]
    have hget_m : (List.map (mixTailItem ht M rhs Λ isType2) (pairList t))[k']'(by
        rw [List.length_map]; exact lt_trans hk' hk_pair) =
        mixTailItem ht M rhs Λ isType2 (pairList t)[k'] :=
      List.getElem_map _
    change (List.map (mixTailItem ht M rhs Λ isType2) (pairList t))[k']'(by
        rw [List.length_map]; exact lt_trans hk' hk_pair) = _
    rw [hget_m]
    dsimp only [mixTailItem]
    split_ifs with hc
    · exact mixSubGenIneq_sub_proof_irrel ht M rhs Λ isType2 (by rw [heq]) _ _
    · exfalso; rw [heq] at hc; exact hc ⟨hi', hj'⟩
  have hL_len : L.length = avail₀.length + k := by simp [L, List.length_take, hk_seq.le]
  have hTarget : seq[k] = liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb
      (if isType2 then mix2SetIneq b' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        else mix1SetIneq b' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) := by
    have himg : mixTailSub t p.1 p.2 = Finset.univ.image emb := (tailEmb_image hip hjp).symm
    have hne_u : (Finset.univ : Finset (Fin m')).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsub : mixSubGenIneq ht M rhs Λ isType2 (mixTailSub t p.1 p.2)
          ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ =
        mixSubGenIneq ht M rhs Λ isType2 (Finset.univ.image emb)
          (Finset.Nonempty.image hne_u emb) :=
      mixSubGenIneq_sub_proof_irrel ht M rhs Λ isType2 himg _ _
    rw [hseq_k, hsub]
    cases isType2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (liftSurrogate_mix1SetIneq_sub ht M rhs Λ emb hemb Finset.univ hne_u).symm
    · simp only [↓reduceIte]
      exact (liftSurrogate_mix2SetIneq_sub ht M rhs Λ emb hemb Finset.univ hne_u).symm
  have find_pair : ∀ (i' j' : ℕ), i' < j' → j' < t → p.2 < j' →
      ∃ (k' : ℕ) (hk' : k' < k), (pairList t)[k']'(lt_trans hk' hk_pair) = (i', j') :=
    fun i' j' hi' hj' hgt => hprev i' j' hi' hj' hgt
  cases isType2
  · simp only [Bool.false_eq_true, ↓reduceIte] at hinit hTarget ⊢
    rcases hinit with ⟨idxS, hidxS_ge, hidxS⟩
    let R := m' + 1
    let ineqs := mix1StepIneq b' hm'
    let μ := mix1AppendixMu hm' b'
    let d := b' ⟨1, by omega⟩
    obtain ⟨hmu0_nn, hcol⟩ := mix1Step_col hm' hb'_pos hb'_le1 hb'_mono
    let idxFun : Fin m' → Fin L.length := fun r =>
      if hr0 : r.val = 0 then ⟨(idxS ⟨p.1, by omega⟩).val, by rw [hL_len]; omega⟩
      else if hr_lt : r.val + 1 < m' then
        let k' := Classical.choose (find_pair p.1 (p.2 + r.val)
          (by omega) (by dsimp only [m'] at hr_lt; omega) (by omega))
        ⟨avail₀.length + k', by
          have hk' := (Classical.choose_spec (find_pair p.1 (p.2 + r.val)
            (by omega) (by dsimp only [m'] at hr_lt; omega) (by omega))).1
          rw [hL_len]; omega⟩
      else if hj_lt : p.2 + 1 < t then
        let k' := Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj_lt (by omega))
        ⟨avail₀.length + k', by
          have hk' := (Classical.choose_spec (find_pair p.2 (p.2 + 1)
            (by omega) hj_lt (by omega))).1
          rw [hL_len]; omega⟩
      else ⟨(idxS ⟨t - 1, by omega⟩).val, by rw [hL_len]; omega⟩
    have hidx_inj : Function.Injective idxFun := by
      intro a b hab
      have hval := congrArg Fin.val hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · ext; omega
      · exfalso
        by_cases hbl : b.val + 1 < m'
        · simp only [idxFun, ha0, hb0, hbl, ↓reduceDIte] at hval; omega
        · by_cases hj : p.2 + 1 < t
          · simp only [idxFun, ha0, hb0, hbl, hj, ↓reduceDIte] at hval; omega
          · simp only [idxFun, ha0, hb0, hbl, hj, ↓reduceDIte] at hval
            have heq := idxS.injective (Fin.ext hval)
            have h1 := congrArg Fin.val heq; simp at h1; omega
      · exfalso
        by_cases hal : a.val + 1 < m'
        · simp only [idxFun, ha0, hb0, hal, ↓reduceDIte] at hval; omega
        · by_cases hj : p.2 + 1 < t
          · simp only [idxFun, ha0, hb0, hal, hj, ↓reduceDIte] at hval; omega
          · simp only [idxFun, ha0, hb0, hal, hj, ↓reduceDIte] at hval
            have heq := idxS.injective (Fin.ext hval)
            have h1 := congrArg Fin.val heq; simp at h1; omega
      · by_cases hal : a.val + 1 < m' <;> by_cases hbl : b.val + 1 < m'
        · simp only [idxFun, ha0, hb0, hal, hbl, ↓reduceDIte] at hval
          have hk_eq : Classical.choose (find_pair p.1 (p.2 + a.val) (by omega)
                (by dsimp only [m'] at hal; omega) (by omega)) =
              Classical.choose (find_pair p.1 (p.2 + b.val) (by omega)
                (by dsimp only [m'] at hbl; omega) (by omega)) := by omega
          have ha_sp := (Classical.choose_spec
            (find_pair p.1 (p.2 + a.val) (by omega) (by dsimp only [m'] at hal; omega) (by omega))).2
          have hb_sp := (Classical.choose_spec
            (find_pair p.1 (p.2 + b.val) (by omega) (by dsimp only [m'] at hbl; omega) (by omega))).2
          have hpeq : (p.1, p.2 + a.val) = (p.1, p.2 + b.val) := by
            rw [← ha_sp]; simp_rw [hk_eq]; exact hb_sp
          ext; exact Nat.add_left_cancel (congrArg Prod.snd hpeq)
        · exfalso
          by_cases hj : p.2 + 1 < t
          · simp only [idxFun, ha0, hb0, hal, hbl, hj, ↓reduceDIte] at hval
            have hk_eq : Classical.choose (find_pair p.1 (p.2 + a.val) (by omega)
                  (by dsimp only [m'] at hal; omega) (by omega)) =
                Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj (by omega)) := by omega
            have ha_sp := (Classical.choose_spec
              (find_pair p.1 (p.2 + a.val) (by omega) (by dsimp only [m'] at hal; omega) (by omega))).2
            have hb_sp := (Classical.choose_spec (find_pair p.2 (p.2 + 1) (by omega) hj (by omega))).2
            have hpeq : (p.1, p.2 + a.val) = (p.2, p.2 + 1) := by
              rw [← ha_sp]; simp_rw [hk_eq]; exact hb_sp
            have := congrArg Prod.fst hpeq; omega
          · simp only [idxFun, ha0, hb0, hal, hbl, hj, ↓reduceDIte] at hval; omega
        · exfalso
          by_cases hj : p.2 + 1 < t
          · simp only [idxFun, ha0, hb0, hal, hbl, hj, ↓reduceDIte] at hval
            have hk_eq : Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj (by omega)) =
                Classical.choose (find_pair p.1 (p.2 + b.val) (by omega)
                  (by dsimp only [m'] at hbl; omega) (by omega)) := by omega
            have ha_sp := (Classical.choose_spec (find_pair p.2 (p.2 + 1) (by omega) hj (by omega))).2
            have hb_sp := (Classical.choose_spec
              (find_pair p.1 (p.2 + b.val) (by omega) (by dsimp only [m'] at hbl; omega) (by omega))).2
            have hpeq : (p.2, p.2 + 1) = (p.1, p.2 + b.val) := by
              rw [← ha_sp]; simp_rw [hk_eq]; exact hb_sp
            have := congrArg Prod.fst hpeq; omega
          · simp only [idxFun, ha0, hb0, hal, hbl, hj, ↓reduceDIte] at hval; omega
        · ext; have := a.isLt; have := b.isLt; omega
    let idx : Fin (R - 1) ↪ Fin L.length :=
      ⟨fun r => idxFun ⟨r.val, by omega⟩, fun a b h => by
        have h1 := hidx_inj h; ext; exact congrArg Fin.val h1⟩
    have hidx_ge : ∀ r : Fin (R - 1), m ≤ (idx r).val := by
      intro r
      change m ≤ (idxFun ⟨r.val, by omega⟩).val
      dsimp only [idxFun]
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceDIte]
        exact hidxS_ge ⟨p.1, by omega⟩
      · by_cases hr_lt : r.val + 1 < m'
        · simp only [hr0, hr_lt, ↓reduceDIte]
          exact le_trans hm_le (Nat.le_add_right _ _)
        · by_cases hj_lt : p.2 + 1 < t
          · simp only [hr0, hr_lt, hj_lt, ↓reduceDIte]
            exact le_trans hm_le (Nat.le_add_right _ _)
          · simp only [hr0, hr_lt, hj_lt, ↓reduceDIte]
            exact hidxS_ge ⟨t - 1, by omega⟩
    have hidx_eq : ∀ r : Fin (R - 1),
        L[(idx r).val] = liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb
          (ineqs ⟨r.val + 1, by omega⟩) := by
      intro r
      dsimp only [ineqs]
      by_cases hr0 : r.val = 0
      · have hidx_r : idx r = ⟨(idxS ⟨p.1, by omega⟩).val, by rw [hL_len]; omega⟩ := by
          apply Fin.ext; change (idxFun ⟨r.val, by omega⟩).val = _; simp [idxFun, hr0]
        have hi_lt : (idxS ⟨p.1, by omega⟩).val < avail₀.length := (idxS ⟨p.1, by omega⟩).isLt
        simp_rw [hidx_r]
        rw [List.getElem_append_left hi_lt, hidxS ⟨p.1, by omega⟩]
        have hr1_eq : r.val + 1 = 1 := by omega
        simp only [mix1StepIneq, hr1_eq, Nat.one_ne_zero, ↓reduceDIte]
        rw [liftSurrogate_mix1SetIneq_sub ht M rhs Λ emb hemb ({⟨0, by omega⟩} : Finset (Fin m'))
          (Finset.singleton_nonempty _)]
        exact mixSubGenIneq_sub_proof_irrel ht M rhs Λ false (tailEmb_map_single0 hip hjp).symm _ _
      · by_cases hr_lt : r.val + 1 < m'
        · have hlt_t : p.2 + r.val < t := by dsimp only [m'] at hr_lt; omega
          have hsp := Classical.choose_spec (find_pair p.1 (p.2 + r.val) (by omega) hlt_t (by omega))
          let k' := Classical.choose (find_pair p.1 (p.2 + r.val) (by omega) hlt_t (by omega))
          have hidx_r : idx r = ⟨avail₀.length + k', by rw [hL_len]; exact Nat.add_lt_add_left hsp.1 _⟩ := by
            apply Fin.ext; change (idxFun ⟨r.val, by omega⟩).val = _
            simp only [idxFun, hr0, hr_lt, ↓reduceDIte]; rfl
          simp_rw [hidx_r]
          rw [htail_entry p.1 (p.2 + r.val) (by omega) hlt_t k' hsp.1 hsp.2]
          simp only [mix1StepIneq, show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 1 by omega,
            hr_lt, ↓reduceDIte]
          rw [liftSurrogate_mix1SetIneq_sub ht M rhs Λ emb hemb _ (Finset.insert_nonempty _ _)]
          refine mixSubGenIneq_sub_proof_irrel ht M rhs Λ false ?_ _ _
          have heq_map := tailEmb_map_ge hip hjp (r.val + 1) (by omega) hr_lt
          have hidx_rw : p.2 + (r.val + 1) - 1 = p.2 + r.val := by omega
          rw [hidx_rw] at heq_map
          exact heq_map.symm
        · by_cases hj_lt : p.2 + 1 < t
          · have hsp := Classical.choose_spec (find_pair p.2 (p.2 + 1) (by omega) hj_lt (by omega))
            let k' := Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj_lt (by omega))
            have hidx_r : idx r = ⟨avail₀.length + k', by rw [hL_len]; exact Nat.add_lt_add_left hsp.1 _⟩ := by
              apply Fin.ext; change (idxFun ⟨r.val, by omega⟩).val = _
              simp only [idxFun, hr0, hr_lt, hj_lt, ↓reduceDIte]; rfl
            simp_rw [hidx_r]
            rw [htail_entry p.2 (p.2 + 1) (by omega) hj_lt k' hsp.1 hsp.2]
            simp only [mix1StepIneq, show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 1 by omega,
              hr_lt, ↓reduceDIte]
            rw [liftSurrogate_mix1SetIneq_sub ht M rhs Λ emb hemb
              (Finset.univ.filter fun j : Fin m' => 1 ≤ j.val)
              ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩]
            refine mixSubGenIneq_sub_proof_irrel ht M rhs Λ false ?_ _ _
            have hmap := tailEmb_map_tail hip hjp
            simp only [hj_lt, ↓reduceIte] at hmap
            exact hmap.symm
          · have hi_lt : (idxS ⟨t - 1, by omega⟩).val < avail₀.length := (idxS ⟨t - 1, by omega⟩).isLt
            have hidx_r : idx r = ⟨(idxS ⟨t - 1, by omega⟩).val, by rw [hL_len]; omega⟩ := by
              apply Fin.ext; change (idxFun ⟨r.val, by omega⟩).val = _
              simp only [idxFun, hr0, hr_lt, hj_lt, ↓reduceDIte]
            simp_rw [hidx_r]
            rw [List.getElem_append_left hi_lt, hidxS ⟨t - 1, by omega⟩]
            simp only [mix1StepIneq, show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 1 by omega,
              hr_lt, ↓reduceDIte]
            rw [liftSurrogate_mix1SetIneq_sub ht M rhs Λ emb hemb
              (Finset.univ.filter fun j : Fin m' => 1 ≤ j.val)
              ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩]
            refine mixSubGenIneq_sub_proof_irrel ht M rhs Λ false ?_ _ _
            have hmap := tailEmb_map_tail hip hjp
            simp only [hj_lt, ↓reduceIte] at hmap
            exact hmap.symm
    have h0_eq : ineqs ⟨0, by omega⟩ =
        ⟨Fin.cons 1 (fun u => if u = ⟨0, by omega⟩ then 1 else 0),
          mirBeta (Λ (emb ⟨0, by omega⟩) ⬝ᵥ rhs)⟩ := by simp [ineqs, mix1StepIneq, b', β]
    have hc0 : ∀ r : Fin R, (ineqs r).coeff 0 = 1 := fun r => by
      dsimp only [ineqs, mix1StepIneq]; split_ifs <;> rfl
    have hstep := lift_mirIneq_surrogate ht hm' (by omega : 2 ≤ R) M rhs Λ hΛ emb ineqs μ d
      (hb'_pos _) h0_eq hc0 hmu0_nn hcol L hmL hL_base idx hidx_ge hidx_eq
    have hmir_eq := (mix1_appendix_mir_derivation hm' hb'_pos hb'_le1 hb'_mono).2
    dsimp only [d, μ, ineqs] at hstep
    rw [hmir_eq] at hstep
    rw [hTarget]; exact hstep
  · simp only [↓reduceIte] at hinit hTarget ⊢
    by_cases huse_2t : (¬ p.2 + 1 < t) ∧
        (∀ (i : ℕ) (hi : i < t - 1),
          IsMIRStep I avail₀ (mixSubGenIneq ht M rhs Λ true (mixTailSub t i (t - 1))
            ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩))
    · have hp2_eq : p.2 = t - 1 := by omega
      have hstep0 := huse_2t.2 p.1 (by omega)
      have hsub_eq : mixTailSub t p.1 p.2 = mixTailSub t p.1 (t - 1) := by rw [hp2_eq]
      have hineq_eq : seq[k] = mixSubGenIneq ht M rhs Λ true (mixTailSub t p.1 (t - 1))
          ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ := by
        rw [hseq_k]
        exact mixSubGenIneq_sub_proof_irrel ht M rhs Λ true hsub_eq _ _
      rw [hineq_eq]
      exact isMIRStep_of_prefix (by simp) (fun j => List.getElem_append_left j.isLt) hstep0
    · have hlast_opt : p.2 + 1 < t ∨
          ∃ idxLast : Fin avail₀.length, m ≤ idxLast.val ∧
            avail₀[idxLast.val] =
              mixSubGenIneq ht M rhs Λ true {⟨t - 1, by omega⟩} (Finset.singleton_nonempty _) := by
        by_cases hj : p.2 + 1 < t
        · exact Or.inl hj
        · rcases hinit with hleft | hright
          · exact Or.inr hleft
          · exact False.elim (huse_2t ⟨hj, hright⟩)
      let ineqs := mix2StepIneq b' hm'
      let μ := mix2Mu hm' b'
      let d := b' ⟨1, by omega⟩ + 1 - b' ⟨m' - 1, by omega⟩
      obtain ⟨hmu0_nn, hcol⟩ := mix2Step_col hm' hb'_pos hb'_le1 hb'_mono
      let idxFun : Fin (m' - 1) → Fin L.length := fun r =>
        if hr_lt : r.val + 1 < m' - 1 then
          let k' := Classical.choose (find_pair p.1 (p.2 + r.val + 1)
            (by omega) (add_add_one_lt_of_lt_sub hm'_sub hr_lt) (by omega))
          ⟨avail₀.length + k', by
            have hk' := (Classical.choose_spec (find_pair p.1 (p.2 + r.val + 1)
              (by omega) (add_add_one_lt_of_lt_sub hm'_sub hr_lt) (by omega))).1
            rw [hL_len]; omega⟩
        else if hj_lt : p.2 + 1 < t then
          let k' := Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj_lt (by omega))
          ⟨avail₀.length + k', by
            have hk' := (Classical.choose_spec (find_pair p.2 (p.2 + 1)
              (by omega) hj_lt (by omega))).1
            rw [hL_len]; omega⟩
        else
          let hex := Or.resolve_left hlast_opt hj_lt
          ⟨(Classical.choose hex).val, by rw [hL_len]; omega⟩
      have hidx_inj : Function.Injective idxFun := by
        intro a b hab
        have hval := congrArg Fin.val hab
        by_cases hal : a.val + 1 < m' - 1 <;> by_cases hbl : b.val + 1 < m' - 1
        · simp only [idxFun, hal, hbl, ↓reduceDIte] at hval
          have hk_eq : Classical.choose (find_pair p.1 (p.2 + a.val + 1) (by omega)
                (add_add_one_lt_of_lt_sub hm'_sub hal) (by omega)) =
              Classical.choose (find_pair p.1 (p.2 + b.val + 1) (by omega)
                (add_add_one_lt_of_lt_sub hm'_sub hbl) (by omega)) := by omega
          have ha_sp := (Classical.choose_spec (find_pair p.1 (p.2 + a.val + 1) (by omega)
            (add_add_one_lt_of_lt_sub hm'_sub hal) (by omega))).2
          have hb_sp := (Classical.choose_spec (find_pair p.1 (p.2 + b.val + 1) (by omega)
            (add_add_one_lt_of_lt_sub hm'_sub hbl) (by omega))).2
          have hpeq : (p.1, p.2 + a.val + 1) = (p.1, p.2 + b.val + 1) := by
            rw [← ha_sp]; simp_rw [hk_eq]; exact hb_sp
          have hsnd := congrArg Prod.snd hpeq
          ext; omega
        · exfalso
          by_cases hj : p.2 + 1 < t
          · simp only [idxFun, hal, hbl, hj, ↓reduceDIte] at hval
            have hk_eq : Classical.choose (find_pair p.1 (p.2 + a.val + 1) (by omega)
                  (add_add_one_lt_of_lt_sub hm'_sub hal) (by omega)) =
                Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj (by omega)) := by omega
            have ha_sp := (Classical.choose_spec (find_pair p.1 (p.2 + a.val + 1) (by omega)
              (add_add_one_lt_of_lt_sub hm'_sub hal) (by omega))).2
            have hb_sp := (Classical.choose_spec (find_pair p.2 (p.2 + 1) (by omega) hj (by omega))).2
            have hpeq : (p.1, p.2 + a.val + 1) = (p.2, p.2 + 1) := by
              rw [← ha_sp]; simp_rw [hk_eq]; exact hb_sp
            have := congrArg Prod.fst hpeq; omega
          · simp only [idxFun, hal, hbl, hj, ↓reduceDIte] at hval
            have hspec := Classical.choose_spec (Or.resolve_left hlast_opt hj)
            omega
        · exfalso
          by_cases hj : p.2 + 1 < t
          · simp only [idxFun, hal, hbl, hj, ↓reduceDIte] at hval
            have hk_eq : Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj (by omega)) =
                Classical.choose (find_pair p.1 (p.2 + b.val + 1) (by omega)
                  (add_add_one_lt_of_lt_sub hm'_sub hbl) (by omega)) := by omega
            have ha_sp := (Classical.choose_spec (find_pair p.2 (p.2 + 1) (by omega) hj (by omega))).2
            have hb_sp := (Classical.choose_spec (find_pair p.1 (p.2 + b.val + 1) (by omega)
              (add_add_one_lt_of_lt_sub hm'_sub hbl) (by omega))).2
            have hpeq : (p.2, p.2 + 1) = (p.1, p.2 + b.val + 1) := by
              rw [← ha_sp]; simp_rw [hk_eq]; exact hb_sp
            have := congrArg Prod.fst hpeq; omega
          · simp only [idxFun, hal, hbl, hj, ↓reduceDIte] at hval
            have hspec := Classical.choose_spec (Or.resolve_left hlast_opt hj)
            omega
        · ext; have := a.isLt; have := b.isLt; omega
      let idx : Fin (m' - 1) ↪ Fin L.length := ⟨idxFun, hidx_inj⟩
      have hidx_ge : ∀ r : Fin (m' - 1), m ≤ (idx r).val := by
        intro r; change m ≤ (idxFun r).val
        by_cases hr_lt : r.val + 1 < m' - 1
        · simp only [idxFun, hr_lt, ↓reduceDIte]; exact le_trans hm_le (Nat.le_add_right _ _)
        · by_cases hj_lt : p.2 + 1 < t
          · simp only [idxFun, hr_lt, hj_lt, ↓reduceDIte]; exact le_trans hm_le (Nat.le_add_right _ _)
          · simp only [idxFun, hr_lt, hj_lt, ↓reduceDIte]
            exact (Classical.choose_spec (Or.resolve_left hlast_opt hj_lt)).1
      have hidx_eq : ∀ r : Fin (m' - 1),
          L[(idx r).val] = liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb
            (ineqs ⟨r.val + 1, by omega⟩) := by
        intro r
        dsimp only [ineqs]
        by_cases hr_lt : r.val + 1 < m' - 1
        · have hlt_t : p.2 + r.val + 1 < t := add_add_one_lt_of_lt_sub hm'_sub hr_lt
          have hsp := Classical.choose_spec (find_pair p.1 (p.2 + r.val + 1) (by omega) hlt_t (by omega))
          let k' := Classical.choose (find_pair p.1 (p.2 + r.val + 1) (by omega) hlt_t (by omega))
          have hidx_r : idx r = ⟨avail₀.length + k', by rw [hL_len]; exact Nat.add_lt_add_left hsp.1 _⟩ := by
            apply Fin.ext; change (idxFun r).val = _; simp only [idxFun, hr_lt, ↓reduceDIte]; rfl
          simp_rw [hidx_r]
          rw [htail_entry p.1 (p.2 + r.val + 1) (by omega) hlt_t k' hsp.1 hsp.2]
          simp only [mix2StepIneq, show r.val + 1 ≠ 0 by omega, hr_lt, ↓reduceIte]
          rw [liftSurrogate_mix2SetIneq_sub ht M rhs Λ emb hemb _ (Finset.insert_nonempty _ _)]
          refine mixSubGenIneq_sub_proof_irrel ht M rhs Λ true ?_ _ _
          have heq_map := tailEmb_map_ge hip hjp (r.val + 1 + 1) (by omega) (by omega)
          have hidx_rw : p.2 + (r.val + 1 + 1) - 1 = p.2 + r.val + 1 := by omega
          rw [hidx_rw] at heq_map
          exact heq_map.symm
        · by_cases hj_lt : p.2 + 1 < t
          · have hsp := Classical.choose_spec (find_pair p.2 (p.2 + 1) (by omega) hj_lt (by omega))
            let k' := Classical.choose (find_pair p.2 (p.2 + 1) (by omega) hj_lt (by omega))
            have hidx_r : idx r = ⟨avail₀.length + k', by rw [hL_len]; exact Nat.add_lt_add_left hsp.1 _⟩ := by
              apply Fin.ext; change (idxFun r).val = _; simp only [idxFun, hr_lt, hj_lt, ↓reduceDIte]; rfl
            simp_rw [hidx_r]
            rw [htail_entry p.2 (p.2 + 1) (by omega) hj_lt k' hsp.1 hsp.2]
            simp only [mix2StepIneq, show r.val + 1 ≠ 0 by omega, hr_lt, ↓reduceIte]
            rw [liftSurrogate_mix2SetIneq_sub ht M rhs Λ emb hemb
              (Finset.univ.filter fun j : Fin m' => 1 ≤ j.val)
              ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩]
            refine mixSubGenIneq_sub_proof_irrel ht M rhs Λ true ?_ _ _
            have hmap := tailEmb_map_tail hip hjp
            simp only [hj_lt, ↓reduceIte] at hmap
            exact hmap.symm
          · have hspec := Classical.choose_spec (Or.resolve_left hlast_opt hj_lt)
            let idxLast := Classical.choose (Or.resolve_left hlast_opt hj_lt)
            have hidx_r : idx r = ⟨idxLast.val, by rw [hL_len]; omega⟩ := by
              apply Fin.ext; change (idxFun r).val = _
              simp only [idxFun, hr_lt, hj_lt, ↓reduceDIte]; rfl
            simp_rw [hidx_r]
            rw [List.getElem_append_left idxLast.isLt, hspec.2]
            simp only [mix2StepIneq, show r.val + 1 ≠ 0 by omega, hr_lt, ↓reduceIte]
            rw [liftSurrogate_mix2SetIneq_sub ht M rhs Λ emb hemb
              (Finset.univ.filter fun j : Fin m' => 1 ≤ j.val)
              ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩]
            refine mixSubGenIneq_sub_proof_irrel ht M rhs Λ true ?_ _ _
            have hmap := tailEmb_map_tail hip hjp
            simp only [hj_lt, ↓reduceIte] at hmap
            exact hmap.symm
      have h0_eq : ineqs ⟨0, by omega⟩ =
          ⟨Fin.cons 1 (fun u => if u = ⟨0, by omega⟩ then 1 else 0),
            mirBeta (Λ (emb ⟨0, by omega⟩) ⬝ᵥ rhs)⟩ := by simp [ineqs, mix2StepIneq, b', β]
      have hc0 : ∀ r : Fin m', (ineqs r).coeff 0 = 1 := fun r => by
        dsimp only [ineqs, mix2StepIneq]; split_ifs <;> rfl
      have hd_pos : 0 < d := by
        dsimp only [d]; linarith [hb'_pos ⟨1, by omega⟩, hb'_le1 ⟨m' - 1, by omega⟩]
      have hstep := lift_mirIneq_surrogate ht hm' hm' M rhs Λ hΛ emb ineqs μ d
        hd_pos h0_eq hc0 hmu0_nn hcol L hmL hL_base idx hidx_ge hidx_eq
      have hmir_eq := (mix2_mir_derivation hm' hb'_pos hb'_le1 hb'_mono).2
      dsimp only [d, μ, ineqs] at hstep
      rw [hmir_eq] at hstep
      rw [hTarget]
      exact (congrArg (fun g => IsMIRStep I _ (liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb g))
        (mix2SetIneq_sub_proof_irrel b' rfl _ _)).mpr hstep

private theorem isMixingMatrix_mixingMat {n : ℕ} (hn : 0 < n) {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    IsMixingMatrix (mixingIntVars n) (mixingMat n) (mixingRhs b)
      (fun k => Fin.cons (-1) (fun j => if j = k then 1 else 0)) := by
  refine ⟨hn, fun k => ?_, fun i j hij => ?_⟩
  · refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · cases c using Fin.cases with
      | zero => exact False.elim ((mem_mixingIntVars.mp hc) rfl)
      | succ r =>
        refine ⟨if r = k then 1 else 0, ?_⟩
        have hcol : (mixingMat n)ᵀ *ᵥ (Fin.cons (-1) (fun j => if j = k then 1 else 0)) =
            Fin.cons 0 (fun j => if j = k then 1 else 0) := by
          ext d
          cases d using Fin.cases with
          | zero =>
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
              Fin.sum_univ_succ]
          | succ r' =>
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
              Fin.sum_univ_succ, Fin.succ_ne_zero]
        rw [hcol]; by_cases hr : r = k <;> simp [hr]
    · have hc0 : c = 0 := by by_contra hne; exact hc (mem_mixingIntVars.mpr hne)
      subst hc0
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Fin.sum_univ_succ]
  · have hdot : ∀ r : Fin n,
        (Fin.cons (-1 : ℚ) (fun j => if j = r then 1 else 0)) ⬝ᵥ mixingRhs b = b r := fun r => by
      simp [mixingRhs, dotProduct, Fin.sum_univ_succ]
    have hbeta : ∀ r : Fin n,
        mirBeta ((Fin.cons (-1 : ℚ) (fun j => if j = r then 1 else 0)) ⬝ᵥ mixingRhs b) = b r :=
      fun r => by rw [hdot r]; exact (mirBeta_eq_of_sub_int (hb_pos r) (hb_le1 r) (sub_zero (b r))).2
    dsimp only; rw [hbeta i, hbeta j]; exact hb_mono hij

private theorem mixSub_univ_eq {m n t : ℕ} (ht : 0 < t) (M : Matrix (Fin m) (Fin n) ℚ)
    (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (isType2 : Bool) :
    mixSubGenIneq ht M rhs Λ isType2 Finset.univ ⟨⟨0, ht⟩, Finset.mem_univ _⟩ =
      if isType2 then mix2GenIneq ht M rhs Λ else mix1GenIneq ht M rhs Λ := by
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ rhs)
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  have hmax : (Finset.univ : Finset (Fin t)).max' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ = tLast :=
    le_antisymm (Finset.max'_le _ _ _ fun k _ => show k.val ≤ t - 1 by omega)
      (Finset.le_max' _ _ (Finset.mem_univ _))
  have hpred : ∀ k : Fin t,
      (if k.val = 0 then (if isType2 then β k + 1 - β tLast else β k)
        else β k - β ⟨k.val - 1, by omega⟩) =
      (if hne : ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty then
         β k - β (((Finset.univ : Finset (Fin t)).filter (· < k)).max' hne)
       else if isType2 then β k + 1 - β tLast else β k) := by
    intro k
    by_cases hk0 : k.val = 0
    · have hfil : (Finset.univ : Finset (Fin t)).filter (· < k) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro hq; change q.val < k.val at hq; omega
      have hnot : ¬ ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty := by
        rw [hfil]; exact Finset.not_nonempty_empty
      simp only [hk0, hnot, ↓reduceIte, ↓reduceDIte]
    · have hmem : (⟨k.val - 1, by omega⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)).filter (· < k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩
      have hne : ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty := ⟨_, hmem⟩
      have hmx : ((Finset.univ : Finset (Fin t)).filter (· < k)).max' hne =
          ⟨k.val - 1, by omega⟩ :=
        le_antisymm (Finset.max'_le _ _ _ fun q hq => by
          have : q < k := (Finset.mem_filter.mp hq).2; change q.val ≤ k.val - 1; omega)
          (Finset.le_max' _ _ hmem)
      simp only [hk0, hne, ↓reduceIte, ↓reduceDIte, hmx]
  dsimp only [β] at hpred
  cases isType2
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpred
    dsimp only [mixSubGenIneq, mix1GenIneq, Bool.false_eq_true, ↓reduceIte]
    rw [GeIneq.mk.injEq]
    simp only [hmax, Finset.mem_univ, ↓reduceIte, Bool.false_eq_true]
    refine ⟨congrArg _ (Finset.sum_congr rfl fun k _ => by rw [← hpred k]),
      congrArg _ (Finset.sum_congr rfl fun k _ => by rw [← hpred k])⟩
  · simp only [↓reduceIte] at hpred
    dsimp only [mixSubGenIneq, mix2GenIneq, ↓reduceIte]
    rw [GeIneq.mk.injEq]
    simp only [hmax, Finset.mem_univ, ↓reduceIte]
    refine ⟨congrArg _ (Finset.sum_congr rfl fun k _ => by rw [← hpred k]),
      congrArg _ (Finset.sum_congr rfl fun k _ => by rw [← hpred k])⟩

private theorem nat_tri_sum (t : ℕ) (ht : 1 ≤ t) :
    t + t * (t - 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨m, rfl⟩
  rcases (Nat.even_mul_succ_self m).two_dvd with ⟨q, hq⟩
  have h1 : (m + 1) * m = 2 * q := by simpa [mul_comm] using hq
  have h2 : (m + 1) * (m + 2) = 2 * (m + 1 + q) := by linarith
  change (m + 1) + (m + 1) * m / 2 = (m + 1) * (m + 2) / 2
  rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

/-- **Theorem 5.1 (`DashG09`, Type I):** For `n ≥ 1` and `0 < b₀ < ... < b_{n-1} ≤ 1`,
`mix1SetIneq b Finset.univ` has a pure MIR cutting-plane proof from `baseIneqs (mixingMat n) (mixingRhs b)`
of exact length `n * (n + 1) / 2` (using `n` singleton MIR steps plus `n * (n - 1) / 2` tail steps
with `n - j + 2` 1-indexed terms at `ineq(i, j)`). -/
theorem theorem5_1_mix1_mirProof {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    ∃ proof : List (GeIneq (n + 1)),
      proof.length = n * (n + 1) / 2 ∧
      IsMIRProof (mixingIntVars n) (baseIneqs (mixingMat n) (mixingRhs b)) proof ∧
      ∃ hne : 0 < proof.length,
        proof[proof.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) =
          mix1SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ := by
  let base := baseIneqs (mixingMat n) (mixingRhs b)
  let Λ_mix : Fin n → Fin (n + 1) → ℚ := fun k => Fin.cons (-1) (fun j => if j = k then 1 else 0)
  have hΛ : IsMixingMatrix (mixingIntVars n) (mixingMat n) (mixingRhs b) Λ_mix :=
    isMixingMatrix_mixingMat hn hb_pos hb_le1 hb_mono
  have ht_n : 0 < n := hΛ.1
  let singletons : List (GeIneq (n + 1)) :=
    (List.finRange n).map fun k => mix1SetIneq b {k} (Finset.singleton_nonempty k)
  let tailSeq := mixTailSeqGen ht_n (mixingMat n) (mixingRhs b) Λ_mix false
  let proof := singletons ++ tailSeq
  have hlen_s : singletons.length = n := by simp [singletons]
  have hlen_t : tailSeq.length = n * (n - 1) / 2 := mixTailSeqGen_length _ _ _ _ _
  have hlen_p : proof.length = n * (n + 1) / 2 := by
    rw [List.length_append, hlen_s, hlen_t]; exact nat_tri_sum n hn
  have hblen : base.length = n + 1 := by simp [base, baseIneqs]
  have hbase_get : ∀ j : Fin base.length,
      base[j.val] = ⟨mixingMat n ⟨j.val, by omega⟩, mixingRhs b ⟨j.val, by omega⟩⟩ := fun j => by
    simp only [base, baseIneqs, List.getElem_map, List.getElem_finRange]
    exact congrArg₂ GeIneq.mk (by ext c; rfl) rfl
  have hsingle_proof : ∀ (k : ℕ) (hk : k < singletons.length),
      IsMIRStep (mixingIntVars n) (base ++ singletons.take k) singletons[k] := by
    intro k hk
    have hkn : k < n := by omega
    have hsk : singletons[k] = mix1SetIneq b {⟨k, hkn⟩} (Finset.singleton_nonempty _) := by
      simp [singletons]
    rw [hsk]
    refine isMIRStep_of_prefix (base := base) (by simp) (fun j => List.getElem_append_left j.isLt) ?_
    let lam : Fin base.length → ℚ := fun r =>
      if r.val = 0 then -1 else if r.val = k + 1 then 1 else 0
    let lam0 : Fin (n + 1) → ℚ := Fin.cons (-1 : ℚ) fun j : Fin n => if j = ⟨k, hkn⟩ then 1 else 0
    have hlam_eq : ∀ r : Fin (n + 1), lam ⟨r.val, by omega⟩ = lam0 r := fun r => by
      cases r using Fin.cases with
      | zero => simp [lam, lam0]
      | succ j =>
        dsimp only [lam, lam0]
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.cons_succ]
        by_cases hj : j = ⟨k, hkn⟩
        · subst hj; simp
        · have hjv : j.val ≠ k := fun h => hj (Fin.ext h)
          simp only [hj, ↓reduceIte, show j.val + 1 ≠ k + 1 by omega]
    have hbase_mat : ∀ (r : Fin (n + 1)) (c : Fin (n + 1)),
        geIneqListMat base ⟨r.val, by omega⟩ c = mixingMat n r c := fun r c => by
      simp only [geIneqListMat, base, baseIneqs, List.getElem_map, List.getElem_finRange]
      exact congrFun (congrArg (mixingMat n) (Fin.ext rfl)) c
    have hbase_rhs : ∀ r : Fin (n + 1),
        geIneqListRhs base ⟨r.val, by omega⟩ = mixingRhs b r := fun r => by
      simp only [geIneqListRhs, base, baseIneqs, List.getElem_map, List.getElem_finRange]
      exact congrArg (mixingRhs b) (Fin.ext rfl)
    have hbij_sum : ∀ {α : Type} [AddCommMonoid α] (F : Fin (n + 1) → α)
        (G : Fin base.length → α) (hFG : ∀ r : Fin (n + 1), G ⟨r.val, by omega⟩ = F r),
        (∑ r : Fin base.length, G r) = ∑ r : Fin (n + 1), F r := fun F G hFG =>
      Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using h))
        (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun r _ => by simpa [Fin.eta] using hFG ⟨r.val, by omega⟩)
    have hM_mul : (geIneqListMat base)ᵀ *ᵥ lam = (mixingMat n)ᵀ *ᵥ lam0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact hbij_sum (fun r => mixingMat n r i * lam0 r)
        (fun r => geIneqListMat base r i * lam r) fun r => by rw [hbase_mat r i, hlam_eq r]
    have hlam_mult : IsMirMultiplier (mixingIntVars n) (geIneqListMat base) lam := by
      have hm := hΛ.2.1 ⟨k, hkn⟩
      exact ⟨fun i hi => by rw [hM_mul]; exact hm.1 i hi,
        fun i hi => by rw [hM_mul]; exact hm.2 i hi⟩
    refine ⟨1, lam, one_pos, hlam_mult, ?_⟩
    rw [← mix1_singleton_eq_mirIneq b hb_pos hb_le1 ⟨k, hkn⟩]
    dsimp only [scaleGeIneq, mirIneq]
    have hlam_dot : lam ⬝ᵥ geIneqListRhs base = lam0 ⬝ᵥ mixingRhs b := by
      simp only [dotProduct]
      exact hbij_sum (fun r => lam0 r * mixingRhs b r)
        (fun r => lam r * geIneqListRhs base r) fun r => by rw [hbase_rhs r, hlam_eq r]
    have hneg_mul : (geIneqListMat base)ᵀ *ᵥ
          (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
        (mixingMat n)ᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r)) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact hbij_sum
        (fun r => mixingMat n r i * DashG09MixingRankAndMIRProofCore.posPart (-lam0 r))
        (fun r => geIneqListMat base r i * DashG09MixingRankAndMIRProofCore.posPart (-lam r))
        fun r => by rw [hbase_mat r i, hlam_eq r]
    have hneg_dot : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) ⬝ᵥ
          geIneqListRhs base =
        (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r)) ⬝ᵥ mixingRhs b := by
      simp only [dotProduct]
      exact hbij_sum
        (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r) * mixingRhs b r)
        (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r) * geIneqListRhs base r)
        fun r => by rw [hbase_rhs r, hlam_eq r]
    rw [GeIneq.mk.injEq]
    simp only [one_smul, one_mul, hM_mul, hlam_dot, hneg_mul, hneg_dot]
    dsimp only [lam0]
    exact ⟨rfl, rfl⟩
  have hproof : IsMIRProof (mixingIntVars n) base proof := by
    intro k hk
    by_cases hks : k < singletons.length
    · rw [List.take_append_of_le_length hks.le, List.getElem_append_left hks]
      exact hsingle_proof k hks
    · have hkt : k - singletons.length < tailSeq.length := by
        have := hk; simp [proof] at this; omega
      have htake : base ++ proof.take k = (base ++ singletons) ++ tailSeq.take (k - singletons.length) := by
        rw [List.take_append, List.take_of_length_le (by omega), List.append_assoc]
      rw [htake, List.getElem_append_right (by omega)]
      have hn2 : 2 ≤ n := by
        by_contra hn1
        have h1 : n = 1 := by omega
        subst h1; simp [tailSeq, mixTailSeqGen_length] at hkt
      let emb : Fin n ↪ Fin (base ++ singletons).length :=
        ⟨fun r => ⟨base.length + r.val, by simp [hlen_s]⟩, fun a b h => by
          ext; have h1 := congrArg Fin.val h; exact Nat.add_left_cancel h1⟩
      have htail := mixTailSeqGen_isMIRProof hn2 (mixingMat n) (mixingRhs b) Λ_mix ht_n hΛ false
        (base ++ singletons) (by simp; omega)
        (fun j => by
          have hj_lt : j.val < base.length := by rw [hblen]; exact j.isLt
          rw [List.getElem_append_left hj_lt]
          exact hbase_get ⟨j.val, hj_lt⟩)
        ⟨emb, fun r => by
            dsimp only [emb]
            exact le_trans (le_of_eq hblen.symm) (Nat.le_add_right base.length r.val), fun r => by
          have hemb_v : (emb r).val = base.length + r.val := rfl
          simp_rw [hemb_v]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, singletons, List.getElem_map, List.getElem_finRange]
          dsimp only [Λ_mix]
          rw [mixSub_mixingMat_eq ht_n hb_pos hb_le1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact mix1SetIneq_sub_proof_irrel b rfl _ _⟩
      exact htail (k - singletons.length) hkt
  have hpos_p : 0 < proof.length := by rw [hlen_p]; exact Nat.div_pos (by nlinarith) (by decide)
  refine ⟨proof, hlen_p, hproof, hpos_p, ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hlast : proof[proof.length - 1]'(Nat.sub_lt hpos_p Nat.zero_lt_one) = singletons[0] := by
      simp only [proof, tailSeq, mixTailSeqGen, pairList]; rfl
    rw [hlast]
    simp only [singletons]
    have hs : ({⟨0, hn⟩} : Finset (Fin 1)) = Finset.univ := by ext q; simp [Fin.eq_zero q]
    exact mix1SetIneq_sub_proof_irrel b hs _ _
  · have hn2 : 2 ≤ n := by omega
    have hpos_t : 0 < tailSeq.length := by
      rw [hlen_t]; exact pairList_length_pos hn2 |>.trans_eq (pairList_length n)
    have hlast : proof[proof.length - 1]'(Nat.sub_lt hpos_p Nat.zero_lt_one) =
        tailSeq[tailSeq.length - 1]'(Nat.sub_lt hpos_t Nat.zero_lt_one) := by
      have hge : singletons.length ≤ proof.length - 1 := by rw [List.length_append]; omega
      rw [List.getElem_append_right hge]; congr 1; simp [proof]; omega
    rw [hlast]
    dsimp only [tailSeq]
    rw [mixTailSeqGen_last hn2 ht_n (mixingMat n) (mixingRhs b) Λ_mix false]
    have hsub := mixSub_mixingMat_eq ht_n hb_pos hb_le1 Finset.univ ⟨⟨0, ht_n⟩, Finset.mem_univ _⟩ false
    dsimp only at hsub
    dsimp only [Λ_mix]
    rw [hsub]
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem mix2_pair_last_isMIRStep {n : ℕ} (hn2 : 2 ≤ n) {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b)
    (i : ℕ) (hi : i < n - 1) :
    IsMIRStep (mixingIntVars n) (baseIneqs (mixingMat n) (mixingRhs b))
      (mix2SetIneq b (mixTailSub n i (n - 1))
        ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩) := by
  let base := baseIneqs (mixingMat n) (mixingRhs b)
  have hblen : base.length = n + 1 := by simp [base, baseIneqs]
  let iFin : Fin n := ⟨i, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hi_lt : iFin < iLast := Fin.mk_lt_mk.mpr hi
  let lam : Fin base.length → ℚ := fun r =>
    if r.val = n then 1 else if r.val = i + 1 then -1 else 0
  let lam0 : Fin (n + 1) → ℚ := fun r =>
    if r.val = n then 1 else if r.val = i + 1 then -1 else 0
  have hlam_eq : ∀ r : Fin (n + 1), lam ⟨r.val, by omega⟩ = lam0 r := fun _ => rfl
  have hbase_mat : ∀ (r : Fin (n + 1)) (c : Fin (n + 1)),
      geIneqListMat base ⟨r.val, by omega⟩ c = mixingMat n r c := fun r c => by
    simp only [geIneqListMat, base, baseIneqs, List.getElem_map, List.getElem_finRange]
    exact congrFun (congrArg (mixingMat n) (Fin.ext rfl)) c
  have hbase_rhs : ∀ r : Fin (n + 1),
      geIneqListRhs base ⟨r.val, by omega⟩ = mixingRhs b r := fun r => by
    simp only [geIneqListRhs, base, baseIneqs, List.getElem_map, List.getElem_finRange]
    exact congrArg (mixingRhs b) (Fin.ext rfl)
  have hbij_sum : ∀ {α : Type} [AddCommMonoid α] (F : Fin (n + 1) → α)
      (G : Fin base.length → α) (hFG : ∀ r : Fin (n + 1), G ⟨r.val, by omega⟩ = F r),
      (∑ r : Fin base.length, G r) = ∑ r : Fin (n + 1), F r := fun F G hFG =>
    Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using h))
      (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ => by simpa [Fin.eta] using hFG ⟨r.val, by omega⟩)
  have hlam0_mat : (mixingMat n)ᵀ *ᵥ lam0 =
      Fin.cons 0 (fun j : Fin n => if j = iLast then 1 else if j = iFin then -1 else 0) := by
    ext c
    cases c using Fin.cases with
    | zero =>
      dsimp only [mixingMat]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cons_zero, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, true_or, ↓reduceIte]
      have h0 : lam0 0 = 0 := by simp [lam0, show (0 : ℕ) ≠ n by omega]
      have hsum_succ : (∑ j : Fin n, lam0 j.succ) = lam0 iLast.succ + lam0 iFin.succ := by
        have hfn : ∀ j : Fin n, lam0 j.succ =
            (if j = iLast then lam0 j.succ else 0) +
              (if j = iFin then lam0 j.succ else 0) := fun j => by
          by_cases hL : j = iLast
          · have hLF : iLast ≠ iFin := ne_of_gt hi_lt
            simp only [hL, hLF, ↓reduceIte, add_zero]
          · by_cases hF : j = iFin
            · have hLF : iLast ≠ iFin := ne_of_gt hi_lt
              simp only [hF, hLF.symm, ↓reduceIte, zero_add]
            · have hjv1 : j.succ.val ≠ n := by
                intro h; exact hL (Fin.ext (by dsimp [iLast]; simp at h; omega))
              have hjv2 : j.succ.val ≠ i + 1 := by
                intro h; exact hF (Fin.ext (by dsimp [iFin]; simp at h; omega))
              simp only [hL, hF, ↓reduceIte, add_zero, lam0, hjv1, hjv2]
        rw [Finset.sum_congr rfl fun j _ => hfn j, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hm_eq : (1 : ℚ) * lam0 0 + ∑ x : Fin n, (1 : ℚ) * lam0 x.succ =
          lam0 0 + ∑ j : Fin n, lam0 j.succ := by simp
      rw [hm_eq, h0, zero_add, hsum_succ]
      simp [lam0, iLast, iFin, show n - 1 + 1 = n by omega, show i + 1 ≠ n by omega]
    | succ j =>
      dsimp only [mixingMat]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cons_succ, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
        eq_false (Fin.succ_ne_zero j), false_or, Fin.succ_inj, ↓reduceIte, zero_mul, zero_add]
      have hjv : (∑ x : Fin n, (if j = x then (1 : ℚ) else 0) * lam0 x.succ) =
          lam0 j.succ := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hx; exact False.elim (hx (Finset.mem_univ _))
      rw [hjv]
      dsimp only [lam0]
      simp only [Fin.val_succ]
      have hiLv : iLast.val + 1 = n := by dsimp [iLast]; omega
      have hiFv : iFin.val + 1 = i + 1 := rfl
      by_cases hL : j = iLast
      · simp only [hL, hiLv, ↓reduceIte]
      · have hjv1 : j.val + 1 ≠ n := fun h => hL (Fin.ext (by dsimp [iLast]; omega))
        by_cases hF : j = iFin
        · have hLF : iLast ≠ iFin := ne_of_gt hi_lt
          simp only [hF, hiFv, show i + 1 ≠ n by omega, hLF.symm, ↓reduceIte]
        · have hjv2 : j.val + 1 ≠ i + 1 := fun h => hF (Fin.ext (by dsimp [iFin]; omega))
          simp only [hjv1, hjv2, hL, hF, ↓reduceIte]
  have hlam_dot0 : lam0 ⬝ᵥ mixingRhs b = b iLast - b iFin := by
    simp [dotProduct, mixingRhs, Fin.sum_univ_succ]
    have hfn : ∀ j : Fin n, lam0 j.succ * b j =
        (if j = iLast then b j else 0) + (if j = iFin then -b j else 0) := fun j => by
      dsimp only [lam0]; simp only [Fin.val_succ]
      have hiLv : iLast.val + 1 = n := by dsimp [iLast]; omega
      have hiFv : iFin.val + 1 = i + 1 := rfl
      have hLF : iLast ≠ iFin := ne_of_gt hi_lt
      by_cases hL : j = iLast
      · simp only [hL, hiLv, hLF, ↓reduceIte, one_mul, add_zero]
      · have hjv1 : j.val + 1 ≠ n := fun h => hL (Fin.ext (by dsimp [iLast]; omega))
        by_cases hF : j = iFin
        · simp only [hF, hiFv, show i + 1 ≠ n by omega, hLF.symm, ↓reduceIte, neg_mul,
            one_mul, zero_add]
        · have hjv2 : j.val + 1 ≠ i + 1 := fun h => hF (Fin.ext (by dsimp [iFin]; omega))
          simp only [hjv1, hjv2, hL, hF, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun j _ => hfn j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have hceil : ⌈lam0 ⬝ᵥ mixingRhs b⌉ = 1 := by
    rw [hlam_dot0, Int.ceil_eq_iff]
    refine ⟨by push_cast; linarith [hb_mono hi_lt], by push_cast; linarith [hb_pos iFin, hb_le1 iLast]⟩
  have hbeta : mirBeta (lam0 ⬝ᵥ mixingRhs b) = b iLast - b iFin := by
    dsimp only [mirBeta]; rw [hceil, hlam_dot0]; push_cast; ring
  have hpos_eq : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r)) =
      fun r => if r.val = i + 1 then 1 else 0 := by
    ext r; dsimp only [lam0, DashG09MixingRankAndMIRProofCore.posPart]
    by_cases hn : r.val = n
    · have hni : n ≠ i + 1 := by omega
      simp [hn, hni]
    · by_cases hi1 : r.val = i + 1
      · have hni : i + 1 ≠ n := by omega
        simp [hi1, hni]
      · simp [hn, hi1]
  have hpos_mat : (mixingMat n)ᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r)) =
      Fin.cons 1 (fun j : Fin n => if j = iFin then 1 else 0) := by
    rw [hpos_eq]
    ext c
    cases c using Fin.cases with
    | zero =>
      have hcard : (Finset.univ.filter fun x : Fin n => x.val = i) = {iFin} := by
        ext x; simp [Fin.ext_iff, iFin]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Fin.sum_univ_succ,
        hcard]
    | succ j =>
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Fin.sum_univ_succ,
        Fin.succ_ne_zero]
      rw [Finset.sum_eq_single j]
      · by_cases hj : j = iFin
        · subst hj; simp [iFin]
        · have hjv : j.val ≠ i := fun h => hj (Fin.ext h)
          simp [hj, hjv]
      · intro x _ hx; simp [hx.symm]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
  have hpos_dot : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r)) ⬝ᵥ mixingRhs b =
      b iFin := by
    rw [hpos_eq]
    simp [dotProduct, mixingRhs, Fin.sum_univ_succ]
    rw [Finset.sum_eq_single iFin]
    · simp [iFin]
    · intro j _ hj
      have hjv : j.val ≠ i := fun h => hj (Fin.ext h)
      simp [hjv]
    · intro hx; exact False.elim (hx (Finset.mem_univ _))
  have hM_mul : (geIneqListMat base)ᵀ *ᵥ lam = (mixingMat n)ᵀ *ᵥ lam0 := by
    ext c; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact hbij_sum (fun r => mixingMat n r c * lam0 r)
      (fun r => geIneqListMat base r c * lam r) fun r => by rw [hbase_mat r c, hlam_eq r]
  have hlam_dot : lam ⬝ᵥ geIneqListRhs base = lam0 ⬝ᵥ mixingRhs b := by
    simp only [dotProduct]
    exact hbij_sum (fun r => lam0 r * mixingRhs b r)
      (fun r => lam r * geIneqListRhs base r) fun r => by rw [hbase_rhs r, hlam_eq r]
  have hneg_mul : (geIneqListMat base)ᵀ *ᵥ
        (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      (mixingMat n)ᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r)) := by
    ext c; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact hbij_sum
      (fun r => mixingMat n r c * DashG09MixingRankAndMIRProofCore.posPart (-lam0 r))
      (fun r => geIneqListMat base r c * DashG09MixingRankAndMIRProofCore.posPart (-lam r))
      fun r => by rw [hbase_mat r c, hlam_eq r]
  have hneg_dot : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) ⬝ᵥ
        geIneqListRhs base =
      (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r)) ⬝ᵥ mixingRhs b := by
    simp only [dotProduct]
    exact hbij_sum
      (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam0 r) * mixingRhs b r)
      (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r) * geIneqListRhs base r)
      fun r => by rw [hbase_rhs r, hlam_eq r]
  have hmult : IsMirMultiplier (mixingIntVars n) (geIneqListMat base) lam := by
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [hM_mul, hlam0_mat]
      cases c using Fin.cases with
      | zero => exact False.elim ((mem_mixingIntVars.mp hc) rfl)
      | succ j =>
        simp only [Fin.cons_succ]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    · have hc0 : c = 0 := by by_contra hne; exact hc (mem_mixingIntVars.mpr hne)
      subst hc0; rw [hM_mul, hlam0_mat]; simp
  have hmax : (mixTailSub n i (n - 1)).max'
      ⟨iFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ = iLast := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun q _ =>
        Fin.mk_le_mk.mpr (by have := q.isLt; change q.val ≤ n - 1; omega)
    · exact Finset.le_max' (mixTailSub n i (n - 1)) iLast
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (le_refl _)⟩)
  dsimp only [base] at hM_mul hlam_dot hneg_mul hneg_dot
  refine ⟨1, lam, one_pos, hmult, ?_⟩
  rw [GeIneq.mk.injEq]
  refine ⟨?_, ?_⟩
  · dsimp only [scaleGeIneq, mirIneq]
    simp only [one_smul, hM_mul, hneg_mul, hlam_dot, hpos_mat, hlam0_mat, hbeta]
    ext c
    cases c using Fin.cases with
    | zero => simp [mix2SetIneq]
    | succ j =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, mix2SetIneq,
        mix2SetZCoeff]
      by_cases hjL : j = iLast
      · have hmem : iLast ∈ mixTailSub n i (n - 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (le_refl _)⟩
        have hne : ((mixTailSub n i (n - 1)).filter (· < iLast)).Nonempty :=
          ⟨iFin, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, hi_lt⟩⟩
        have hmx : ((mixTailSub n i (n - 1)).filter (· < iLast)).max' hne = iFin := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun q hq => ?_
            have hq' := Finset.mem_filter.mp hq
            have hqS := (Finset.mem_filter.mp hq'.1).2
            rcases hqS with hqi | hqn
            · exact Fin.mk_le_mk.mpr (by omega)
            · have : q.val < iLast.val := hq'.2; dsimp [iLast] at this; omega
          · exact Finset.le_max' ((mixTailSub n i (n - 1)).filter (· < iLast)) iFin
              (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ iFin, Or.inl rfl⟩, hi_lt⟩)
        subst hjL
        simp [show iLast ≠ iFin from ne_of_gt hi_lt, hmem, hne, hmx]
      · by_cases hjF : j = iFin
        · subst hjF
          have hmem : iFin ∈ mixTailSub n i (n - 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          have hfil : (mixTailSub n i (n - 1)).filter (· < iFin) = ∅ := by
            ext q; simp only [mixTailSub, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            rintro (hqi | hqn) hq
            · change q.val < iFin.val at hq; dsimp [iFin] at hq; omega
            · change q.val < iFin.val at hq; dsimp [iFin] at hq; omega
          have hnot_fil : ¬ ((mixTailSub n i (n - 1)).filter (· < iFin)).Nonempty := by
            rw [hfil]; exact Finset.not_nonempty_empty
          simp only [hmem, ↓reduceIte, hnot_fil, ↓reduceDIte, hmax, hjL]
          ring
        · have hnot : j ∉ mixTailSub n i (n - 1) := by
            intro hm; rcases (Finset.mem_filter.mp hm).2 with hqi | hqn
            · exact hjF (Fin.ext (by dsimp [iFin]; exact hqi))
            · exact hjL (Fin.ext (by dsimp [iLast]; have := j.isLt; omega))
          simp [hjL, hjF, hnot]
  · dsimp only [scaleGeIneq, mirIneq]
    simp only [one_mul, hneg_dot, hlam_dot, hpos_dot, hbeta, hceil, mix2SetIneq, hmax]
    push_cast; ring

/-- **Theorem 5.1 (`DashG09`, Type II):** For `n ≥ 1` and `0 < b₀ < ... < b_{n-1} ≤ 1`,
`mix2SetIneq b Finset.univ` has a pure MIR cutting-plane proof from `baseIneqs (mixingMat n) (mixingRhs b)`
of exact length `n * (n - 1) / 2` (starting directly from row `n` of `baseIneqs`, without using
`s ≥ 0` or any singleton cuts). -/
theorem theorem5_1_mix2_mirProof {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    ∃ proof : List (GeIneq (n + 1)),
      proof.length = n * (n - 1) / 2 ∧
      IsMIRProof (mixingIntVars n) (baseIneqs (mixingMat n) (mixingRhs b)) proof ∧
      (∀ (x : Fin (n + 1) → ℚ),
        (∀ g ∈ baseIneqs (mixingMat n) (mixingRhs b) ++ proof, g.Satisfies x) →
        (mix2SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩).Satisfies x) ∧
      (2 ≤ n → ∃ hne : 0 < proof.length,
        proof[proof.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) =
          mix2SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩) := by
  let base := baseIneqs (mixingMat n) (mixingRhs b)
  let Λ_mix : Fin n → Fin (n + 1) → ℚ := fun k => Fin.cons (-1) (fun j => if j = k then 1 else 0)
  have hΛ : IsMixingMatrix (mixingIntVars n) (mixingMat n) (mixingRhs b) Λ_mix :=
    isMixingMatrix_mixingMat hn hb_pos hb_le1 hb_mono
  have ht_n : 0 < n := hΛ.1
  let proof := mixTailSeqGen ht_n (mixingMat n) (mixingRhs b) Λ_mix true
  have hlen : proof.length = n * (n - 1) / 2 := mixTailSeqGen_length _ _ _ _ _
  have hbase_row : ∀ k : Fin n, base[k.val + 1]'(by simp [base, baseIneqs]) =
      mix2SetIneq b {k} (Finset.singleton_nonempty k) := by
    intro k
    simp only [base, baseIneqs, List.getElem_map, List.getElem_finRange, mix2SetIneq]
    rw [GeIneq.mk.injEq]
    refine ⟨funext fun c => ?_, ?_⟩
    · cases c using Fin.cases with
      | zero => simp [mixingMat]
      | succ j =>
        simp only [mixingMat, Matrix.of_apply, Fin.succ_ne_zero, false_or,
          Fin.succ_inj, Fin.cons_succ]
        by_cases hj : j = k
        · subst hj
          have hfil : ({j} : Finset (Fin n)).filter (· < j) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl hq; exact lt_irrefl _ hq
          simp [mix2SetZCoeff, hfil]
        · simp [mix2SetZCoeff, hj]
    · simp [mixingRhs]
  have hproof : IsMIRProof (mixingIntVars n) base proof := by
    by_cases hn1 : n = 1
    · subst hn1; intro k hk; simp [proof, mixTailSeqGen, pairList] at hk
    · have hn2 : 2 ≤ n := by omega
      exact mixTailSeqGen_isMIRProof hn2 (mixingMat n) (mixingRhs b) Λ_mix ht_n hΛ true base
        (by simp [base, baseIneqs])
        (fun j => by
          simp only [base, baseIneqs, List.getElem_map, List.getElem_finRange]
          exact congrArg₂ GeIneq.mk (by ext c; rfl) rfl)
        (Or.inr fun i hi => by
          have hsub := mixSub_mixingMat_eq ht_n hb_pos hb_le1 (mixTailSub n i (n - 1))
            ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ true
          dsimp only at hsub
          dsimp only [Λ_mix]
          rw [hsub]
          simp only [↓reduceIte]
          dsimp only [base]
          exact mix2_pair_last_isMIRStep hn2 hb_pos hb_le1 hb_mono i hi)
  refine ⟨proof, hlen, hproof, ?_, fun hn2 => ?_⟩
  · intro x hx
    by_cases hn1 : n = 1
    · subst hn1
      have hmem : mix2SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ∈ base ++ proof := by
        have h1 : base[1]'(by simp [base, baseIneqs]) =
            mix2SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ := by
          rw [hbase_row ⟨0, hn⟩]
          have hs : ({⟨0, hn⟩} : Finset (Fin 1)) = Finset.univ := by ext q; simp [Fin.eq_zero q]
          exact mix2SetIneq_sub_proof_irrel b hs _ _
        rw [← h1]
        exact List.mem_append_left proof (List.getElem_mem _)
      exact hx _ hmem
    · have hn2 : 2 ≤ n := by omega
      have hpos : 0 < proof.length := by
        rw [hlen]; exact pairList_length_pos hn2 |>.trans_eq (pairList_length n)
      have hlast : proof[proof.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
          mix2SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ := by
        dsimp only [proof]
        rw [mixTailSeqGen_last hn2 ht_n (mixingMat n) (mixingRhs b) Λ_mix true]
        have hsub := mixSub_mixingMat_eq ht_n hb_pos hb_le1 Finset.univ ⟨⟨0, ht_n⟩, Finset.mem_univ _⟩ true
        dsimp only at hsub
        dsimp only [Λ_mix]
        rw [hsub]
        simp only [↓reduceIte]
      rw [← hlast]
      exact hx _ (List.mem_append_right base (List.getElem_mem _))
  · refine ⟨by rw [hlen]; exact pairList_length_pos hn2 |>.trans_eq (pairList_length n), ?_⟩
    dsimp only [proof]
    rw [mixTailSeqGen_last hn2 ht_n (mixingMat n) (mixingRhs b) Λ_mix true]
    have hsub := mixSub_mixingMat_eq ht_n hb_pos hb_le1 Finset.univ ⟨⟨0, ht_n⟩, Finset.mem_univ _⟩ true
    dsimp only at hsub
    dsimp only [Λ_mix]
    rw [hsub]
    simp only [↓reduceIte]

/-- Single step of a mixing cutting-plane proof with exact term count `t`: derives `ineq` from
`avail` by forming a Type I or Type II mixing inequality with `t` rows (`IsMixingMatrix`) plus
optional nonnegative conic slack `u ≥ 0` on `avail` and positive scaling `c > 0`. -/
def IsMixingStep {n : ℕ} (I : Finset (Fin n)) (avail : List (GeIneq n))
    (t : ℕ) (ineq : GeIneq n) : Prop :=
  ∃ (ht : 0 < t) (u : Fin avail.length → ℚ) (c : ℚ) (Λ : Fin t → Fin avail.length → ℚ)
    (isType2 : Bool),
    (∀ j, 0 ≤ u j) ∧ 0 < c ∧
    IsMixingMatrix I (geIneqListMat avail) (geIneqListRhs avail) Λ ∧
    let mixCut := if isType2 then mix2GenIneq ht (geIneqListMat avail) (geIneqListRhs avail) Λ
      else mix1GenIneq ht (geIneqListMat avail) (geIneqListRhs avail) Λ
    ineq.coeff = (geIneqListMat avail)ᵀ *ᵥ u + c • mixCut.coeff ∧
    ineq.rhs ≤ u ⬝ᵥ geIneqListRhs avail + c * mixCut.rhs

/-- A mixing cutting-plane proof `steps` from `base` with per-step term counts `terms`. -/
def IsMixingProof {n : ℕ} (I : Finset (Fin n)) (base steps : List (GeIneq n))
    (terms : List ℕ) : Prop :=
  steps.length = terms.length ∧
  ∀ (k : ℕ) (hk : k < steps.length),
    IsMixingStep I (base ++ steps.take k) (terms.getD k 0) steps[k]

private theorem reindex_isMixingStep {n t : ℕ} {I : Finset (Fin n)}
    {L₁ L₂ : List (GeIneq n)} {ineq : GeIneq n}
    (emb : Fin L₁.length ↪ Fin L₂.length)
    (heq : ∀ r : Fin L₁.length, L₂[(emb r).val] = L₁[r.val])
    (hstep : IsMixingStep I L₁ t ineq) : IsMixingStep I L₂ t ineq := by
  classical
  rcases hstep with ⟨ht, u, c, Λ, isType2, hu_nn, hc_pos, hΛ, hcoeff, hrhs⟩
  let push : (Fin L₁.length → ℚ) → (Fin L₂.length → ℚ) := fun v q =>
    if h : ∃ r : Fin L₁.length, emb r = q then v (Classical.choose h) else 0
  have hpush_emb : ∀ (v : Fin L₁.length → ℚ) (r : Fin L₁.length), push v (emb r) = v r := by
    intro v r
    have hex : ∃ r', emb r' = emb r := ⟨r, rfl⟩
    dsimp only [push]
    simp only [hex, ↓reduceDIte]
    exact congrArg v (emb.injective (Classical.choose_spec hex))
  have hpush_mat : ∀ (v : Fin L₁.length → ℚ),
      (geIneqListMat L₂)ᵀ *ᵥ push v = (geIneqListMat L₁)ᵀ *ᵥ v := by
    intro v; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, geIneqListMat, Matrix.of_apply]
    let S : Finset (Fin L₂.length) := Finset.univ.image emb
    have hrest : ∀ q ∈ Finset.univ, q ∉ S → L₂[q.val].coeff i * push v q = 0 := by
      intro q _ hq
      have hno : ¬ ∃ r : Fin L₁.length, emb r = q := fun ⟨r, hr⟩ =>
        hq (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
      simp [push, hno]
    rw [← Finset.sum_subset (Finset.subset_univ S) hrest,
      Finset.sum_image (fun a _ b _ h => emb.injective h)]
    exact Finset.sum_congr rfl fun r _ => by rw [heq r, hpush_emb]
  have hpush_dot : ∀ (v : Fin L₁.length → ℚ),
      push v ⬝ᵥ geIneqListRhs L₂ = v ⬝ᵥ geIneqListRhs L₁ := by
    intro v; simp only [dotProduct, geIneqListRhs]
    let S : Finset (Fin L₂.length) := Finset.univ.image emb
    have hrest : ∀ q ∈ Finset.univ, q ∉ S → push v q * L₂[q.val].rhs = 0 := by
      intro q _ hq
      have hno : ¬ ∃ r : Fin L₁.length, emb r = q := fun ⟨r, hr⟩ =>
        hq (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
      simp [push, hno]
    rw [← Finset.sum_subset (Finset.subset_univ S) hrest,
      Finset.sum_image (fun a _ b _ h => emb.injective h)]
    exact Finset.sum_congr rfl fun r _ => by rw [heq r, hpush_emb]
  let u₂ := push u
  let Λ₂ : Fin t → Fin L₂.length → ℚ := fun k => push (Λ k)
  have hu₂_nn : ∀ q, 0 ≤ u₂ q := fun q => by
    dsimp only [u₂, push]; split_ifs; exact hu_nn _; exact le_refl 0
  have hΛ₂ : IsMixingMatrix I (geIneqListMat L₂) (geIneqListRhs L₂) Λ₂ := by
    refine ⟨hΛ.1, fun k => ?_, fun a b hab => ?_⟩
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hpush_mat]; exact (hΛ.2.1 k).1 i hi
      · rw [hpush_mat]; exact (hΛ.2.1 k).2 i hi
    · dsimp only [Λ₂]; simp_rw [hpush_dot]; exact hΛ.2.2 hab
  have hδ_push : mixingDelta ht Λ₂ = push (mixingDelta ht Λ) := by
    ext q
    by_cases hex : ∃ r : Fin L₁.length, emb r = q
    · rcases hex with ⟨r, rfl⟩
      rw [hpush_emb]
      dsimp only [mixingDelta, Λ₂]
      exact congrArg (Finset.univ.sup' _) (funext fun k => by rw [hpush_emb])
    · have hno : ¬ ∃ r : Fin L₁.length, emb r = q := hex
      have hΛ0 : ∀ k : Fin t, Λ₂ k q = 0 := fun k => by simp [Λ₂, push, hno]
      have hd2 : mixingDelta ht Λ₂ q = 0 := le_antisymm
        (Finset.sup'_le _ _ fun k _ => by simp [hΛ0 k, DashG09MixingRankAndMIRProofCore.posPart])
        (le_trans (by simp [hΛ0 ⟨0, ht⟩, DashG09MixingRankAndMIRProofCore.posPart])
          (Finset.le_sup' _ (Finset.mem_univ ⟨0, ht⟩)))
      have hp0 : push (mixingDelta ht Λ) q = 0 := by simp [push, hno]
      rw [hd2, hp0]
  have hδ₂ : (geIneqListMat L₂)ᵀ *ᵥ mixingDelta ht Λ₂ =
      (geIneqListMat L₁)ᵀ *ᵥ mixingDelta ht Λ := by rw [hδ_push, hpush_mat]
  have hδ₂_dot : mixingDelta ht Λ₂ ⬝ᵥ geIneqListRhs L₂ =
      mixingDelta ht Λ ⬝ᵥ geIneqListRhs L₁ := by rw [hδ_push, hpush_dot]
  have hmix_eq : (if isType2 then mix2GenIneq ht (geIneqListMat L₂) (geIneqListRhs L₂) Λ₂
        else mix1GenIneq ht (geIneqListMat L₂) (geIneqListRhs L₂) Λ₂) =
      (if isType2 then mix2GenIneq ht (geIneqListMat L₁) (geIneqListRhs L₁) Λ
        else mix1GenIneq ht (geIneqListMat L₁) (geIneqListRhs L₁) Λ) := by
    cases isType2
    · simp only [Bool.false_eq_true, ↓reduceIte, mix1GenIneq, GeIneq.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [hδ₂]; dsimp only [Λ₂]; simp_rw [hpush_mat, hpush_dot]
      · rw [hδ₂_dot]; dsimp only [Λ₂]; simp_rw [hpush_dot]
    · simp only [↓reduceIte, mix2GenIneq, GeIneq.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [hδ₂]; dsimp only [Λ₂]; simp_rw [hpush_mat, hpush_dot]
      · rw [hδ₂_dot]; dsimp only [Λ₂]; simp_rw [hpush_dot]
  refine ⟨ht, u₂, c, Λ₂, isType2, hu₂_nn, hc_pos, hΛ₂, ?_, ?_⟩
  · rw [hmix_eq, hpush_mat]; exact hcoeff
  · rw [hmix_eq, hpush_dot]; exact hrhs

private theorem isMIRWeakProof_replace_last {n : ℕ} {I : Finset (Fin n)}
    (avail rawSeq : List (GeIneq n)) {mid ineq : GeIneq n}
    (hraw_pos : 0 < rawSeq.length)
    (hraw_proof : IsMIRWeakProof I avail rawSeq)
    (hraw_last : IsMIRStep I (avail ++ rawSeq.take (rawSeq.length - 1)) mid)
    (u' : Fin avail.length → ℚ) (c' : ℚ) (hu'_nn : ∀ j, 0 ≤ u' j) (hc' : 0 < c')
    (hcoeff : ineq.coeff = (geIneqListMat avail)ᵀ *ᵥ u' + c' • mid.coeff)
    (hrhs : ineq.rhs ≤ u' ⬝ᵥ geIneqListRhs avail + c' * mid.rhs) :
    let sim := rawSeq.take (rawSeq.length - 1) ++ [ineq]
    ∃ hpos : 0 < sim.length, sim.length = rawSeq.length ∧
    IsMIRWeakProof I avail sim ∧
    sim[sim.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = ineq := by
  intro sim
  have hsim_len : sim.length = rawSeq.length := by simp [sim, List.length_take]; omega
  refine ⟨by rw [hsim_len]; exact hraw_pos, hsim_len, fun k hk => ?_, ?_⟩
  · rw [hsim_len] at hk
    by_cases hkl : k < rawSeq.length - 1
    · have htake : sim.take k = rawSeq.take k := by
        simp only [sim]; rw [List.take_append_of_le_length (by simp [List.length_take]; omega),
          List.take_take, min_eq_left hkl.le]
      have hget : sim[k] = rawSeq[k] := by
        simp only [sim]; rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
      rw [htake, hget]; exact hraw_proof k (by omega)
    · have hkeq : k = rawSeq.length - 1 := by omega
      subst hkeq
      have htake : sim.take (rawSeq.length - 1) = rawSeq.take (rawSeq.length - 1) := by
        dsimp only [sim]
        rw [List.take_append_of_le_length (by simp [List.length_take]),
          List.take_take, min_eq_left (le_refl _)]
      have hget : sim[rawSeq.length - 1] = ineq := by
        simp only [sim]; rw [List.getElem_append_right (by simp [List.length_take])]
        simp [List.length_take]
      rw [htake, hget]
      exact isMIRWeakStep_absorb (by simp [List.length_take])
        (fun j => List.getElem_append_left j.isLt) hraw_last u' c' hu'_nn hc' hcoeff hrhs
  · simp only [sim]
    have hlen1 : (rawSeq.take (rawSeq.length - 1)).length = rawSeq.length - 1 := by
      simp [List.length_take]
    rw [List.getElem_append_right (by rw [hsim_len, hlen1])]
    simp [hlen1]

private theorem simulate_single_mixingStep {n t : ℕ} {I : Finset (Fin n)}
    (avail : List (GeIneq n)) {ineq : GeIneq n} (hstep : IsMixingStep I avail t ineq) :
    ∃ (sim : List (GeIneq n)) (hpos : 0 < sim.length),
      sim.length ≤ t * (t + 1) / 2 ∧
      IsMIRWeakProof I avail sim ∧
      sim[sim.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = ineq := by
  rcases hstep with ⟨ht, u', c', Λ, isType2, hu'_nn, hc'_pos, hΛ, hcoeff, hrhs⟩
  let M := geIneqListMat avail
  let rhs := geIneqListRhs avail
  let δ := mixingDelta ht Λ
  have hzero_mult : IsMirMultiplier I M 0 := isMirMultiplier_zero I M
  have hmir0 : mirIneq M rhs 0 = ⟨0, 0⟩ := by
    have hzero : (fun j : Fin avail.length =>
        DashG09MixingRankAndMIRProofCore.posPart (-(0 : Fin avail.length → ℚ) j)) = 0 :=
      funext fun _ => by simp [DashG09MixingRankAndMIRProofCore.posPart]
    dsimp only [mirIneq]; rw [GeIneq.mk.injEq, hzero, Matrix.mulVec_zero, zero_dotProduct]
    simp [mirBeta]
  have hsub_single_t2 : ∀ k : Fin t,
      let g := mixSubGenIneq ht M rhs Λ true {k} (Finset.singleton_nonempty k)
      (g.coeff = Mᵀ *ᵥ (δ + Λ k) ∧ g.rhs = (δ + Λ k) ⬝ᵥ rhs) := by
    intro k
    have hmax : ({k} : Finset (Fin t)).max' (Finset.singleton_nonempty k) = k :=
      Finset.max'_singleton k
    have hfil : ({k} : Finset (Fin t)).filter (· < k) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro rfl; exact lt_irrefl _
    have hnot_fil : ¬ (({k} : Finset (Fin t)).filter (· < k)).Nonempty := by
      rw [hfil]; exact Finset.not_nonempty_empty
    dsimp only [mixSubGenIneq]
    have hsum_v : (∑ r : Fin t, (if r ∈ ({k} : Finset (Fin t)) then
        let below := ({k} : Finset (Fin t)).filter (· < r)
        if hne : below.Nonempty then mirBeta (Λ r ⬝ᵥ rhs) - mirBeta (Λ (below.max' hne) ⬝ᵥ rhs)
        else mirBeta (Λ r ⬝ᵥ rhs) + 1 - mirBeta (Λ (({k} : Finset (Fin t)).max' (Finset.singleton_nonempty k)) ⬝ᵥ rhs)
        else 0) • (Mᵀ *ᵥ Λ r)) = Mᵀ *ᵥ Λ k := by
      rw [Finset.sum_eq_single k]
      · simp only [Finset.mem_singleton, ↓reduceIte, hnot_fil, ↓reduceDIte, hmax,
          add_sub_cancel_left, one_smul]
      · intro r _ hr; simp [hr]
      · intro hn; exact False.elim (hn (Finset.mem_univ _))
    have hsum_r : (∑ r : Fin t, (if r ∈ ({k} : Finset (Fin t)) then
        let below := ({k} : Finset (Fin t)).filter (· < r)
        if hne : below.Nonempty then mirBeta (Λ r ⬝ᵥ rhs) - mirBeta (Λ (below.max' hne) ⬝ᵥ rhs)
        else mirBeta (Λ r ⬝ᵥ rhs) + 1 - mirBeta (Λ (({k} : Finset (Fin t)).max' (Finset.singleton_nonempty k)) ⬝ᵥ rhs)
        else 0) * ((⌈Λ r ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) = ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) := by
      rw [Finset.sum_eq_single k]
      · simp only [Finset.mem_singleton, ↓reduceIte, hnot_fil, ↓reduceDIte, hmax,
          add_sub_cancel_left, one_mul]
      · intro r _ hr; simp [hr]
      · intro hn; exact False.elim (hn (Finset.mem_univ _))
    refine ⟨by simp only [↓reduceIte]; rw [hsum_v, Matrix.mulVec_add], ?_⟩
    simp only [↓reduceIte]
    rw [hsum_r]; simp only [hmax]
    have hdot_add : (δ + Λ k) ⬝ᵥ rhs = δ ⬝ᵥ rhs + Λ k ⬝ᵥ rhs := by
      simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hdot_add]; dsimp only [δ, mirBeta]; ring
  have hsub_single_t1 : ∀ k : Fin t,
      let g := mixSubGenIneq ht M rhs Λ false {k} (Finset.singleton_nonempty k)
      let u := fun j => δ j - DashG09MixingRankAndMIRProofCore.posPart (-Λ k j)
      (∀ j, 0 ≤ u j) ∧
      g.coeff = Mᵀ *ᵥ u + 1 • (mirIneq M rhs (Λ k)).coeff ∧
      g.rhs = u ⬝ᵥ rhs + 1 * (mirIneq M rhs (Λ k)).rhs := by
    intro k g u
    have hu_nn : ∀ j, 0 ≤ u j := fun j => sub_nonneg.mpr
      (Finset.le_sup' (fun r => DashG09MixingRankAndMIRProofCore.posPart (-Λ r j)) (Finset.mem_univ k))
    have hmax : ({k} : Finset (Fin t)).max' (Finset.singleton_nonempty k) = k :=
      Finset.max'_singleton k
    have hfil : ({k} : Finset (Fin t)).filter (· < k) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro rfl; exact lt_irrefl _
    dsimp only [g, mixSubGenIneq, mirIneq]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, one_mul]
    have hsum_v : (∑ r : Fin t, (if r ∈ ({k} : Finset (Fin t)) then
        let below := ({k} : Finset (Fin t)).filter (· < r)
        if hne : below.Nonempty then mirBeta (Λ r ⬝ᵥ rhs) - mirBeta (Λ (below.max' hne) ⬝ᵥ rhs)
        else mirBeta (Λ r ⬝ᵥ rhs)
        else 0) • (Mᵀ *ᵥ Λ r)) = mirBeta (Λ k ⬝ᵥ rhs) • (Mᵀ *ᵥ Λ k) := by
      rw [Finset.sum_eq_single k]
      · simp [hfil]
      · intro r _ hr; simp [hr]
      · intro hn; exact False.elim (hn (Finset.mem_univ _))
    have hsum_r : (∑ r : Fin t, (if r ∈ ({k} : Finset (Fin t)) then
        let below := ({k} : Finset (Fin t)).filter (· < r)
        if hne : below.Nonempty then mirBeta (Λ r ⬝ᵥ rhs) - mirBeta (Λ (below.max' hne) ⬝ᵥ rhs)
        else mirBeta (Λ r ⬝ᵥ rhs)
        else 0) * ((⌈Λ r ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
        mirBeta (Λ k ⬝ᵥ rhs) * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) := by
      rw [Finset.sum_eq_single k]
      · simp [hfil]
      · intro r _ hr; simp [hr]
      · intro hn; exact False.elim (hn (Finset.mem_univ _))
    refine ⟨hu_nn, ?_, ?_⟩
    · rw [hsum_v]; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, u]
      have h1 : (∑ j : Fin avail.length, M j i * (δ j - DashG09MixingRankAndMIRProofCore.posPart (-Λ k j))) +
          ∑ j : Fin avail.length, M j i * DashG09MixingRankAndMIRProofCore.posPart (-Λ k j) =
          ∑ j : Fin avail.length, M j i * δ j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    · rw [hsum_r, hmax]
      have h1 : u ⬝ᵥ rhs + (fun j => DashG09MixingRankAndMIRProofCore.posPart (-Λ k j)) ⬝ᵥ rhs =
          δ ⬝ᵥ rhs := by
        simp only [dotProduct, u, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hδ : mixingDelta ht Λ = δ := rfl
      rw [hδ, ← h1]; push_cast; ring
  have hδ_nn : ∀ (k : Fin t) (j : Fin avail.length), 0 ≤ (δ + Λ k) j := fun k j => by
    have h1 := DashG09MixingRankAndMIRProofCore.le_posPart (-Λ k j)
    have h2 : DashG09MixingRankAndMIRProofCore.posPart (-Λ k j) ≤ δ j :=
      Finset.le_sup' (fun r => DashG09MixingRankAndMIRProofCore.posPart (-Λ r j)) (Finset.mem_univ k)
    change 0 ≤ δ j + Λ k j; linarith
  cases isType2
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcoeff hrhs
    by_cases ht1 : t = 1
    · subst ht1
      have hk0 : mixSubGenIneq ht M rhs Λ false {⟨0, ht⟩} (Finset.singleton_nonempty _) =
          mix1GenIneq ht M rhs Λ := by
        have huniv : ({⟨0, ht⟩} : Finset (Fin 1)) = Finset.univ := by ext q; simp [Fin.eq_zero q]
        rw [mixSubGenIneq_sub_proof_irrel ht M rhs Λ false huniv _ ⟨⟨0, ht⟩, Finset.mem_univ _⟩,
          mixSub_univ_eq]; rfl
      obtain ⟨hu_nn, hgc, hgr⟩ := hsub_single_t1 ⟨0, ht⟩
      rw [hk0] at hgc hgr
      refine ⟨[ineq], by simp, by simp, fun k hk => ?_, rfl⟩
      have hk0' : k = 0 := by simp at hk; exact hk
      subst hk0'
      simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
      let u0 := fun j => δ j - DashG09MixingRankAndMIRProofCore.posPart (-Λ ⟨0, ht⟩ j)
      refine ⟨u' + c' • u0, c', Λ ⟨0, ht⟩, fun j => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (hu'_nn j) (mul_nonneg hc'_pos.le (hu_nn j)),
        hc'_pos, hΛ.2.1 ⟨0, ht⟩, ?_, ?_⟩
      · dsimp only [M, u0] at hgc ⊢
        rw [hcoeff, hgc, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, one_smul, add_assoc]
      · have hdot_u : (u' + c' • u0) ⬝ᵥ rhs = u' ⬝ᵥ rhs + c' * (u0 ⬝ᵥ rhs) := by
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
        calc ineq.rhs ≤ u' ⬝ᵥ rhs + c' * (mix1GenIneq ht M rhs Λ).rhs := hrhs
          _ = u' ⬝ᵥ rhs + c' * (u0 ⬝ᵥ rhs + 1 * (mirIneq M rhs (Λ ⟨0, ht⟩)).rhs) := by rw [hgr]
          _ = (u' + c' • u0) ⬝ᵥ rhs + c' * (mirIneq M rhs (Λ ⟨0, ht⟩)).rhs := by
            rw [hdot_u]; ring
    · have ht2 : 2 ≤ t := by omega
      let singletons : List (GeIneq n) :=
        (List.finRange t).map fun k => mixSubGenIneq ht M rhs Λ false {k} (Finset.singleton_nonempty k)
      let tailSeq := mixTailSeqGen ht M rhs Λ false
      let rawSeq := singletons ++ tailSeq
      have hraw_pos : 0 < rawSeq.length := by simp [rawSeq, singletons]; omega
      have hlen_raw : rawSeq.length = t * (t + 1) / 2 := by
        simp only [rawSeq, singletons, tailSeq, List.length_append, List.length_map,
          List.length_finRange, mixTailSeqGen_length]
        exact nat_tri_sum t (by omega)
      let embS : Fin t ↪ Fin (avail ++ singletons).length :=
        ⟨fun r => ⟨avail.length + r.val, by simp [singletons]⟩, fun a b h => by
          ext; have h1 := congrArg Fin.val h; exact Nat.add_left_cancel h1⟩
      have htail := mixTailSeqGen_isMIRProof ht2 M rhs Λ ht hΛ false (avail ++ singletons)
        (by simp)
        (fun j => by
          rw [List.getElem_append_left j.isLt]
          exact congrArg₂ GeIneq.mk (by ext c; rfl) rfl)
        ⟨embS, fun r => Nat.le_add_right _ _, fun r => by
          have hemb_v : (embS r).val = avail.length + r.val := rfl
          simp_rw [hemb_v]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, singletons, List.getElem_map, List.getElem_finRange]
          exact mixSubGenIneq_sub_proof_irrel ht M rhs Λ false rfl _ _⟩
      have hraw_proof : IsMIRWeakProof I avail rawSeq := by
        intro k hk
        by_cases hks : k < singletons.length
        · rw [List.take_append_of_le_length hks.le, List.getElem_append_left hks]
          have hkt : k < t := by simpa [singletons] using hks
          have hsk : singletons[k] =
              mixSubGenIneq ht M rhs Λ false {⟨k, hkt⟩} (Finset.singleton_nonempty _) := by
            simp [singletons]
          rw [hsk]
          obtain ⟨hu_nn, hgc, hgr⟩ := hsub_single_t1 ⟨k, hkt⟩
          let avail_k := avail ++ singletons.take k
          have hle_k : avail.length ≤ avail_k.length := by simp [avail_k]
          have hpref_k : ∀ j : Fin avail.length, avail_k[j.val] = avail[j.val] :=
            fun j => List.getElem_append_left j.isLt
          let u := fun j => δ j - DashG09MixingRankAndMIRProofCore.posPart (-Λ ⟨k, hkt⟩ j)
          let u_pad : Fin avail_k.length → ℚ := fun r =>
            if hr : r.val < avail.length then u ⟨r.val, hr⟩ else 0
          let lam_pad : Fin avail_k.length → ℚ := fun r =>
            if hr : r.val < avail.length then Λ ⟨k, hkt⟩ ⟨r.val, hr⟩ else 0
          obtain ⟨hmat_u, hrhs_u, _, _⟩ := prefix_mir_eq hle_k hpref_k u
          obtain ⟨hmat_lam, hrhs_lam, hmat_neg, hrhs_neg⟩ := prefix_mir_eq hle_k hpref_k (Λ ⟨k, hkt⟩)
          have hmir_eq : mirIneq (geIneqListMat avail_k) (geIneqListRhs avail_k) lam_pad =
              mirIneq M rhs (Λ ⟨k, hkt⟩) := by
            dsimp only [mirIneq]; rw [hmat_lam, hrhs_lam, hmat_neg, hrhs_neg]
          refine ⟨u_pad, 1, lam_pad, fun r => by
              dsimp only [u_pad]; split_ifs; exact hu_nn _; exact le_refl 0,
            one_pos,
            ⟨fun i hi => by rw [hmat_lam]; exact (hΛ.2.1 ⟨k, hkt⟩).1 i hi,
             fun i hi => by rw [hmat_lam]; exact (hΛ.2.1 ⟨k, hkt⟩).2 i hi⟩,
            by rw [hmir_eq, hmat_u]; exact hgc, by rw [hmir_eq, hrhs_u]; exact le_of_eq hgr⟩
        · have hkt : k - singletons.length < tailSeq.length := by
            have := hk; simp only [rawSeq, List.length_append] at this; omega
          have htake : avail ++ rawSeq.take k =
              (avail ++ singletons) ++ tailSeq.take (k - singletons.length) := by
            rw [List.take_append, List.take_of_length_le (by omega), List.append_assoc]
          rw [htake, List.getElem_append_right (by omega)]
          exact (htail (k - singletons.length) hkt).toWeak
      have hraw_last : IsMIRStep I (avail ++ rawSeq.take (rawSeq.length - 1))
          (mix1GenIneq ht M rhs Λ) := by
        have hk_last : rawSeq.length - 1 - singletons.length < tailSeq.length := by
          have : singletons.length + tailSeq.length = rawSeq.length := by simp [rawSeq]
          have : 0 < tailSeq.length := by
            rw [mixTailSeqGen_length]; exact pairList_length_pos ht2 |>.trans_eq (pairList_length t)
          omega
        have hge : singletons.length ≤ rawSeq.length - 1 := by
          have : singletons.length + tailSeq.length = rawSeq.length := by simp [rawSeq]
          have : 0 < tailSeq.length := by
            rw [mixTailSeqGen_length]; exact pairList_length_pos ht2 |>.trans_eq (pairList_length t)
          omega
        have htake : avail ++ rawSeq.take (rawSeq.length - 1) =
            (avail ++ singletons) ++ tailSeq.take (rawSeq.length - 1 - singletons.length) := by
          rw [List.take_append, List.take_of_length_le hge, List.append_assoc]
        have htail_last : tailSeq.length - 1 = rawSeq.length - 1 - singletons.length := by
          simp only [rawSeq, List.length_append]; omega
        have hstep_last := htail (rawSeq.length - 1 - singletons.length) hk_last
        have hlast_eq : tailSeq[rawSeq.length - 1 - singletons.length]'hk_last =
            mix1GenIneq ht M rhs Λ := by
          simp_rw [← htail_last]; dsimp only [tailSeq]
          rw [mixTailSeqGen_last ht2 ht M rhs Λ false, mixSub_univ_eq]; rfl
        rw [htake]; rw [hlast_eq] at hstep_last; exact hstep_last
      obtain ⟨hpos, hlen, hp, hlast⟩ := isMIRWeakProof_replace_last avail rawSeq hraw_pos
        hraw_proof hraw_last u' c' hu'_nn hc'_pos hcoeff hrhs
      exact ⟨_, hpos, by rw [hlen, hlen_raw], hp, hlast⟩
  · simp only [↓reduceIte] at hcoeff hrhs
    by_cases ht1 : t = 1
    · subst ht1
      have hk0 : mixSubGenIneq ht M rhs Λ true {⟨0, ht⟩} (Finset.singleton_nonempty _) =
          mix2GenIneq ht M rhs Λ := by
        have huniv : ({⟨0, ht⟩} : Finset (Fin 1)) = Finset.univ := by ext q; simp [Fin.eq_zero q]
        rw [mixSubGenIneq_sub_proof_irrel ht M rhs Λ true huniv _ ⟨⟨0, ht⟩, Finset.mem_univ _⟩,
          mixSub_univ_eq]; rfl
      obtain ⟨hgc, hgr⟩ := hsub_single_t2 ⟨0, ht⟩
      rw [hk0] at hgc hgr
      refine ⟨[ineq], by simp, by simp, fun k hk => ?_, rfl⟩
      have hk0' : k = 0 := by simp at hk; exact hk
      subst hk0'
      simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
      refine ⟨u' + c' • (δ + Λ ⟨0, ht⟩), 1, 0, fun j => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (hu'_nn j) (mul_nonneg hc'_pos.le (hδ_nn ⟨0, ht⟩ j)),
        one_pos, hzero_mult, ?_, ?_⟩
      · dsimp only [M] at hgc ⊢
        rw [hmir0, one_smul, add_zero, hcoeff, hgc]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
      · dsimp only [rhs] at hgr ⊢
        rw [hmir0, mul_zero, add_zero]
        have hdot_u : (u' + c' • (δ + Λ ⟨0, ht⟩)) ⬝ᵥ rhs =
            u' ⬝ᵥ rhs + c' * ((δ + Λ ⟨0, ht⟩) ⬝ᵥ rhs) := by
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
        calc ineq.rhs ≤ u' ⬝ᵥ rhs + c' * (mix2GenIneq ht M rhs Λ).rhs := hrhs
          _ = u' ⬝ᵥ rhs + c' * ((δ + Λ ⟨0, ht⟩) ⬝ᵥ rhs) := by rw [hgr]
          _ = (u' + c' • (δ + Λ ⟨0, ht⟩)) ⬝ᵥ rhs := hdot_u.symm
    · have ht2 : 2 ≤ t := by omega
      let tLast : Fin t := ⟨t - 1, by omega⟩
      let headIneq := mixSubGenIneq ht M rhs Λ true {tLast} (Finset.singleton_nonempty tLast)
      let tailSeq := mixTailSeqGen ht M rhs Λ true
      let rawSeq := headIneq :: tailSeq
      have hraw_pos : 0 < rawSeq.length := by simp [rawSeq]
      have hlen_raw : rawSeq.length ≤ t * (t + 1) / 2 := by
        have hmul : 2 + t * (t - 1) ≤ t * (t + 1) := by
          rcases Nat.exists_eq_add_of_le ht2 with ⟨q, rfl⟩
          have ht_sub : (2 + q) - 1 = q + 1 := by omega
          rw [ht_sub]; nlinarith
        have h1 : 1 + t * (t - 1) / 2 ≤ t * (t + 1) / 2 := by omega
        dsimp only [rawSeq, tailSeq]
        rw [List.length_cons, mixTailSeqGen_length, add_comm]
        exact h1
      have htail := mixTailSeqGen_isMIRProof ht2 M rhs Λ ht hΛ true (avail ++ [headIneq])
        (by simp)
        (fun j => by
          rw [List.getElem_append_left j.isLt]
          exact congrArg₂ GeIneq.mk (by ext c; rfl) rfl)
        (Or.inl ⟨⟨avail.length, by simp⟩, le_rfl, by
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self]; rfl⟩)
      have hraw_proof : IsMIRWeakProof I avail rawSeq := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨hgc, hgr⟩ := hsub_single_t2 tLast
          simp only [List.take_zero, List.append_nil]
          refine ⟨δ + Λ tLast, 1, 0, hδ_nn tLast, one_pos, hzero_mult, ?_, ?_⟩
          · dsimp only [M] at hgc ⊢
            rw [hmir0, one_smul, add_zero]
            exact hgc
          · dsimp only [rhs] at hgr ⊢
            rw [hmir0, mul_zero, add_zero]
            exact le_of_eq hgr
        · have hkt : k - 1 < tailSeq.length := by have := hk; simp [rawSeq] at this; omega
          rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨q, rfl⟩
          have htake : avail ++ rawSeq.take (q + 1) = (avail ++ [headIneq]) ++ tailSeq.take q := by
            simp only [rawSeq, List.take_succ_cons]
            rw [show headIneq :: tailSeq.take q = [headIneq] ++ tailSeq.take q from rfl,
              ← List.append_assoc]
          have hget : rawSeq[q + 1] = tailSeq[q] := by simp [rawSeq]
          have hsub_eq : q + 1 - 1 = q := Nat.add_sub_cancel q 1
          rw [htake, hget]
          exact (htail q (hsub_eq ▸ hkt)).toWeak
      have hraw_last : IsMIRStep I (avail ++ rawSeq.take (rawSeq.length - 1))
          (mix2GenIneq ht M rhs Λ) := by
        have hpos_t : 0 < tailSeq.length := by
          rw [mixTailSeqGen_length]; exact pairList_length_pos ht2 |>.trans_eq (pairList_length t)
        have hlen_sub : rawSeq.length - 1 = 1 + (tailSeq.length - 1) := by simp [rawSeq]; omega
        have htake : avail ++ rawSeq.take (rawSeq.length - 1) =
            (avail ++ [headIneq]) ++ tailSeq.take (tailSeq.length - 1) := by
          have hcons : headIneq :: tailSeq.take (tailSeq.length - 1) =
              [headIneq] ++ tailSeq.take (tailSeq.length - 1) := rfl
          dsimp only [rawSeq]
          rw [hlen_sub, add_comm 1, List.take_succ_cons, hcons, ← List.append_assoc]
        have hstep_last := htail (tailSeq.length - 1) (Nat.sub_lt hpos_t Nat.zero_lt_one)
        have hlast_eq : tailSeq[tailSeq.length - 1]'(Nat.sub_lt hpos_t Nat.zero_lt_one) =
            mix2GenIneq ht M rhs Λ := by
          dsimp only [tailSeq]; rw [mixTailSeqGen_last ht2 ht M rhs Λ true, mixSub_univ_eq]; rfl
        rw [htake]; rw [hlast_eq] at hstep_last; exact hstep_last
      obtain ⟨hpos, hlen, hp, hlast⟩ := isMIRWeakProof_replace_last avail rawSeq hraw_pos
        hraw_proof hraw_last u' c' hu'_nn hc'_pos hcoeff hrhs
      exact ⟨_, hpos, by rw [hlen]; exact hlen_raw, hp, hlast⟩

private theorem isMIRWeakProof_append {n : ℕ} {I : Finset (Fin n)}
    {base p₁ p₂ : List (GeIneq n)}
    (hp₁ : IsMIRWeakProof I base p₁) (hp₂ : IsMIRWeakProof I (base ++ p₁) p₂) :
    IsMIRWeakProof I base (p₁ ++ p₂) := by
  intro k hk
  by_cases hk1 : k < p₁.length
  · rw [List.take_append_of_le_length hk1.le, List.getElem_append_left hk1]
    exact hp₁ k hk1
  · have hk2 : k - p₁.length < p₂.length := by rw [List.length_append] at hk; omega
    rw [List.take_append, List.take_of_length_le (by omega), ← List.append_assoc,
      List.getElem_append_right (by omega)]
    exact hp₂ (k - p₁.length) hk2

/-- **Corollary 5.2 (Simulation, `DashG09` §5):** Any mixing cutting-plane proof `steps` with
per-step term counts `terms` from `base` can be simulated by a weakened MIR cutting-plane proof
`mirProof` of length at most `∑ tᵢ * (tᵢ + 1) / 2` containing every inequality of `steps` (and
preserving the final inequality whenever `steps ≠ []`). -/
theorem corollary5_2_mir_simulates_mixing {n : ℕ} {I : Finset (Fin n)}
    {base steps : List (GeIneq n)} {terms : List ℕ}
    (hproof : IsMixingProof I base steps terms) :
    ∃ mirProof : List (GeIneq n),
      IsMIRWeakProof I base mirProof ∧
      mirProof.length ≤ (terms.map fun t => t * (t + 1) / 2).sum ∧
      (∀ g ∈ steps, g ∈ mirProof) ∧
      (steps ≠ [] → mirProof.getLast? = steps.getLast?) := by
  have hprefix_ind : ∀ (m : ℕ) (hm : m ≤ steps.length),
      ∃ (mirProof : List (GeIneq n)) (pos : Fin m ↪ Fin mirProof.length),
        IsMIRWeakProof I base mirProof ∧
        mirProof.length ≤ ((terms.take m).map fun t => t * (t + 1) / 2).sum ∧
        (∀ j : Fin m, mirProof[(pos j).val] = steps[j.val]) ∧
        (∀ hm_pos : 0 < m, mirProof.getLast? = some (steps[m - 1]'(by omega))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[], ⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun k hk => by simp at hk, by simp,
        fun j => Fin.elim0 j, fun h0 => by omega⟩
    | succ k ih =>
      intro hk_le
      have hk_lt : k < steps.length := by omega
      obtain ⟨mir₀, pos₀, hmir₀, hlen₀, hpos₀, _⟩ := ih (by omega)
      let L₁ := base ++ steps.take k
      let L₂ := base ++ mir₀
      have hlen_L1 : L₁.length = base.length + k := by simp [L₁, List.length_take, hk_lt.le]
      let embFun : Fin L₁.length → Fin L₂.length := fun r =>
        if hr : r.val < base.length then ⟨r.val, by simp [L₂]; omega⟩
        else ⟨base.length + (pos₀ ⟨r.val - base.length, by omega⟩).val, by simp [L₂]⟩
      have hemb_inj : Function.Injective embFun := by
        intro a b hab
        have hval := congrArg Fin.val hab
        by_cases ha : a.val < base.length <;> by_cases hb : b.val < base.length
        · simp only [embFun, ha, hb, ↓reduceDIte] at hval; ext; exact hval
        · simp only [embFun, ha, hb, ↓reduceDIte] at hval; omega
        · simp only [embFun, ha, hb, ↓reduceDIte] at hval; omega
        · simp only [embFun, ha, hb, ↓reduceDIte] at hval
          have heq : pos₀ ⟨a.val - base.length, by omega⟩ =
              pos₀ ⟨b.val - base.length, by omega⟩ := Fin.ext (by omega)
          have hsub := congrArg Fin.val (pos₀.injective heq)
          dsimp at hsub; ext; omega
      let emb : Fin L₁.length ↪ Fin L₂.length := ⟨embFun, hemb_inj⟩
      have heq_emb : ∀ r : Fin L₁.length, L₂[(emb r).val] = L₁[r.val] := fun r => by
        change L₂[(embFun r).val] = L₁[r.val]
        dsimp only [embFun]
        by_cases hr : r.val < base.length
        · simp only [hr, ↓reduceDIte]
          rw [List.getElem_append_left hr, List.getElem_append_left hr]
        · simp only [hr, ↓reduceDIte]
          have hsub : base.length + (pos₀ ⟨r.val - base.length, by omega⟩).val - base.length =
              (pos₀ ⟨r.val - base.length, by omega⟩).val := Nat.add_sub_cancel_left _ _
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [hsub, hpos₀]
          rw [List.getElem_append_right (by omega), List.getElem_take]
      have hstep_L2 : IsMixingStep I L₂ (terms.getD k 0) steps[k] :=
        reindex_isMixingStep emb heq_emb (hproof.2 k hk_lt)
      have hterm_eq : terms.getD k 0 = terms[k]'(by rw [← hproof.1]; exact hk_lt) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← hproof.1]; exact hk_lt)]
      rw [hterm_eq] at hstep_L2
      obtain ⟨sim, hsim_pos, hsim_le, hsim_proof, hsim_last⟩ :=
        simulate_single_mixingStep L₂ hstep_L2
      let mir₁ := mir₀ ++ sim
      let pos₁Fun : Fin (k + 1) → Fin mir₁.length := fun j =>
        if hj : j.val < k then ⟨(pos₀ ⟨j.val, hj⟩).val, by simp [mir₁]; omega⟩
        else ⟨mir₀.length + (sim.length - 1), by simp [mir₁]; omega⟩
      have hpos₁_inj : Function.Injective pos₁Fun := by
        intro a b hab
        have hval := congrArg Fin.val hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k
        · simp only [pos₁Fun, ha, hb, ↓reduceDIte] at hval
          have heq := congrArg Fin.val (pos₀.injective (Fin.ext hval))
          dsimp at heq; ext; exact heq
        · simp only [pos₁Fun, ha, hb, ↓reduceDIte] at hval
          have hlt := (pos₀ ⟨a.val, ha⟩).isLt; omega
        · simp only [pos₁Fun, ha, hb, ↓reduceDIte] at hval
          have hlt := (pos₀ ⟨b.val, hb⟩).isLt; omega
        · have ha_lt := a.isLt; have hb_lt := b.isLt; ext; omega
      let pos₁ : Fin (k + 1) ↪ Fin mir₁.length := ⟨pos₁Fun, hpos₁_inj⟩
      have hpos₁ : ∀ j : Fin (k + 1), mir₁[(pos₁ j).val] = steps[j.val] := fun j => by
        change mir₁[(pos₁Fun j).val] = steps[j.val]
        dsimp only [pos₁Fun]
        by_cases hj : j.val < k
        · simp only [hj, ↓reduceDIte]
          rw [List.getElem_append_left (pos₀ ⟨j.val, hj⟩).isLt, hpos₀ ⟨j.val, hj⟩]
        · simp only [hj, ↓reduceDIte]
          have hsub : mir₀.length + (sim.length - 1) - mir₀.length = sim.length - 1 :=
            Nat.add_sub_cancel_left _ _
          have hjk : j.val = k := by have := j.isLt; omega
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [hsub, hsim_last, hjk]
      have htake_terms : ((terms.take (k + 1)).map fun t => t * (t + 1) / 2).sum =
          ((terms.take k).map fun t => t * (t + 1) / 2).sum +
            terms[k]'(by rw [← hproof.1]; exact hk_lt) *
              (terms[k]'(by rw [← hproof.1]; exact hk_lt) + 1) / 2 := by
        have hk_t : k < terms.length := by rw [← hproof.1]; exact hk_lt
        rw [List.take_add_one, List.getElem?_eq_getElem hk_t, Option.toList_some,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      refine ⟨mir₁, pos₁, isMIRWeakProof_append hmir₀ hsim_proof, ?_, hpos₁, fun _ => ?_⟩
      · rw [List.length_append, htake_terms]; omega
      · dsimp only [mir₁]
        rw [List.getLast?_append, show sim.getLast? = some steps[k] from by
          rw [List.getLast?_eq_getElem?]
          have hlen_ne : sim.length - 1 < sim.length := Nat.sub_lt hsim_pos Nat.zero_lt_one
          rw [List.getElem?_eq_getElem hlen_ne, hsim_last]]
        simp
  obtain ⟨mirProof, pos, hmir, hlen, hpos, hlast⟩ := hprefix_ind steps.length (le_refl _)
  rw [hproof.1, List.take_length] at hlen
  refine ⟨mirProof, hmir, hlen, fun g hg => ?_, fun hne => ?_⟩
  · rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
    rw [← hpos ⟨k, hk⟩]
    exact List.getElem_mem _
  · have hpos_s : 0 < steps.length := List.length_pos_iff_ne_nil.mpr hne
    rw [hlast hpos_s, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt hpos_s Nat.zero_lt_one)]

private theorem sum_mul_succ_le_sum_mul_succ (l : List ℕ) :
    (l.map fun t => t * (t + 1)).sum ≤ l.sum * (l.sum + 1) := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have hexp : (t + ts.sum) * (t + ts.sum + 1) =
        t * (t + 1) + ts.sum * (ts.sum + 1) + 2 * t * ts.sum := by ring
    have hnn : 0 ≤ 2 * t * ts.sum := Nat.zero_le _
    nlinarith

private theorem two_mul_sum_tri (l : List ℕ) :
    2 * (l.map fun t => t * (t + 1) / 2).sum = (l.map fun t => t * (t + 1)).sum := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases (Nat.even_mul_succ_self t).two_dvd with ⟨q, hq⟩
    have h1 : t * (t + 1) / 2 = q := by rw [hq, Nat.mul_div_right q (by decide)]
    rw [mul_add, ih, h1, ← hq]

/-- **Corollary 5.2 (Quadratic Encoding Lower Bound, `DashG09` §5):** If every weakened MIR
cutting-plane proof deriving `target` from `base` has length at least `L_mir`, then any mixing
cutting-plane proof deriving `target` from `base` with term counts `terms` satisfies
`(terms.sum) * (terms.sum + 1) ≥ 2 * L_mir`. -/
theorem corollary5_2_quad_bound {n L_mir : ℕ} {I : Finset (Fin n)}
    {base steps : List (GeIneq n)} {terms : List ℕ} {target : GeIneq n}
    (hproof : IsMixingProof I base steps terms) (htarget : target ∈ steps)
    (hlb : ∀ mirProof : List (GeIneq n),
      IsMIRWeakProof I base mirProof → target ∈ mirProof → L_mir ≤ mirProof.length) :
    2 * L_mir ≤ terms.sum * (terms.sum + 1) := by
  obtain ⟨mirProof, hmir, hlen, hmem, _⟩ := corollary5_2_mir_simulates_mixing hproof
  have h1 : L_mir ≤ mirProof.length := hlb mirProof hmir (hmem target htarget)
  have h2 := two_mul_sum_tri terms
  have h3 := sum_mul_succ_le_sum_mul_succ terms
  omega

end Section5Proofs

end PNP.DashG09MixingProofLengthTheorem
