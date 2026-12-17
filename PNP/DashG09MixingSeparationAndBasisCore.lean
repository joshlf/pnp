/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DashG09MixingRankAndMIRProofCore
import PNP.RationalPolyhedronBitSizeCore

/-!
# Mixing Inequality Rank, Separation Bounds, and Basis Denominators (Dash & Günlük 2009)

This module develops Sections 2, 3, and 4.1–4.2 (first half) of Sanjeeb Dash and Oktay Günlük,
*"On Mixing Inequalities: Rank, Closure, and Cutting-Plane Proofs"*, *SIAM J. Optim.*
**20**(2):1090–1109 (2009), `doi:10.1137/080735473` (Optimization Online `2008/09/2084`):

1. **MIR Rank of Mixing Inequalities (`Section 2`):**
   - `mix1SetIneq_valid_on_iterSplitClosure` (`Theorem 2.1`) and `mix1_appendix_mir_derivation`.
   - `mix1_two_term_not_valid_on_mirClosure` (`Theorem 2.2`).
   - `mix2_two_term_eq_mirIneq` (`Lemma 2.3`), `mix2SetIneq_valid_on_iterSplitClosure_relaxed`
     (`Theorem 2.4`), and `mix2_mir_derivation`.
2. **Violation Bounds & Exact Separation MIPs (`Section 3`):**
   - `Lemma 3.1`, `Corollary 3.2`, `Lemma 3.3` (`Mix-Sep-I`), and `Lemma 3.4` (`Mix-Sep-II`).
3. **Pure-Integer Mixing Closure (`Section 4.1`) & Basis Denominators (`Section 4.2`):**
   - `Lemma 4.1`, `Lemma 4.2`, `Corollary 4.3`, `Theorem 4.4`, and `Corollary 4.5`.
-/

namespace PNP.DashG09MixingSeparationAndBasisCore

open Matrix
open PNP.DashD21LatticeSplitClosuresCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.RationalPolyhedronBitSizeCore

section MixingRank

private theorem sum_pair_eq {α : Type*} [DecidableEq α] [Fintype α] (a b : α) (hab : a ≠ b)
    (f : α → ℚ) (hzero : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c : α, f c = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a) f hb_mem]
  have h0 : ∑ c ∈ (Finset.univ.erase a).erase b, f c = 0 :=
    Finset.sum_eq_zero fun c hc => hzero c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      (Finset.mem_erase.mp hc).1
  rw [h0, add_zero]

private theorem sum_pair_eq_sub {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (f : α → ℚ) (hzero : ∀ c ∈ s, c ≠ a → c ≠ b → f c = 0) :
    ∑ c ∈ s, f c = f a + f b := by
  rw [← Finset.add_sum_erase s f ha]
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase (s.erase a) f hb']
  have h0 : ∑ c ∈ (s.erase a).erase b, f c = 0 :=
    Finset.sum_eq_zero fun c hc => hzero c
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hc))
      (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1
  rw [h0, add_zero]

/-- Convexity helper: `iterClosure (mixedSplitClosure I) k P` is convex whenever `P` is convex. -/
theorem convex_iterMixedSplitClosure {n : ℕ} (I : Finset (Fin n)) (P : Set (Fin n → ℚ))
    (hP : Convex ℚ P) : ∀ k : ℕ, Convex ℚ (iterClosure (mixedSplitClosure I) k P)
  | 0 => hP
  | _ + 1 => convex_mixedSplitClosure I _

/-- Subset decay: `iterClosure (mixedSplitClosure I) (k + 1) P ⊆ iterClosure (mixedSplitClosure I) k P`
when `P` is convex. -/
theorem iterMixedSplitClosure_succ_subset {n : ℕ} (I : Finset (Fin n)) (P : Set (Fin n → ℚ))
    (hP : Convex ℚ P) (k : ℕ) :
    iterClosure (mixedSplitClosure I) (k + 1) P ⊆ iterClosure (mixedSplitClosure I) k P :=
  mixedSplitClosure_subset_self I (convex_iterMixedSplitClosure I P hP k)

/-- General subset monotonicity for `iterClosure (mixedSplitClosure I)` when `P` is convex. -/
theorem iterMixedSplitClosure_antitone {n : ℕ} (I : Finset (Fin n)) (P : Set (Fin n → ℚ))
    (hP : Convex ℚ P) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    iterClosure (mixedSplitClosure I) k₂ P ⊆ iterClosure (mixedSplitClosure I) k₁ P := by
  induction hk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact Set.Subset.trans (iterMixedSplitClosure_succ_subset I P hP _) ih

private theorem convex_geIneq_satisfies {n : ℕ} (ineq : GeIneq n) :
    Convex ℚ {x : Fin n → ℚ | ineq.Satisfies x} := by
  have heq : {x : Fin n → ℚ | ineq.Satisfies x} =
      gePoly (Matrix.of fun _ : Fin 1 => ineq.coeff) (fun _ => ineq.rhs) := by
    ext x
    simp only [gePoly, GeIneq.Satisfies, Set.mem_ofPred_eq, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    exact ⟨fun h _ => h, fun h => h 0⟩
  rw [heq]
  exact PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
    (gePoly_isRationalPolyhedron _ _)

/-- Convexity preserves satisfaction of any `GeIneq n` over `mixedSplitClosure`. -/
theorem geIneq_valid_on_mixedSplitClosure_of_branches {n : ℕ} {I : Finset (Fin n)}
    {P : Set (Fin n → ℚ)} {ineq : GeIneq n} {π : Fin n → ℤ} (hπ : ∀ i ∉ I, π i = 0)
    (π₀ : ℤ)
    (hleft : ∀ y ∈ P, intDot π y ≤ (π₀ : ℚ) → ineq.Satisfies y)
    (hright : ∀ y ∈ P, ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π y → ineq.Satisfies y) :
    ∀ x ∈ mixedSplitClosure I P, ineq.Satisfies x := by
  intro x hx
  have hx' : x ∈ mixedSplitDisjunction P π π₀ :=
    (Set.mem_iInter.mp ((Set.mem_iInter.mp ((Set.mem_iInter.mp hx) π)) hπ)) π₀
  refine convexHull_min ?_ (convex_geIneq_satisfies ineq) hx'
  rintro y ⟨hyP, hle | hge⟩
  · exact hleft y hyP hle
  · exact hright y hyP hge

private theorem eq_zero_of_not_mem_mixingIntVars {n : ℕ} {c : Fin (n + 1)}
    (hc : c ∉ mixingIntVars n) : c = 0 := by
  by_contra hne
  exact hc (mem_mixingIntVars.mpr hne)

/-- Single-term `mix1SetIneq b {i}` equals the elementary `mirIneq` on `mixingSetLP b`. -/
theorem mix1_singleton_eq_mirIneq {n : ℕ} (b : Fin n → ℚ) (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (i : Fin n) :
    mirIneq (mixingMat n) (mixingRhs b) (Fin.cons (-1) (fun j => if j = i then 1 else 0)) =
      mix1SetIneq b {i} (Finset.singleton_nonempty i) := by
  let lam : Fin (n + 1) → ℚ := Fin.cons (-1) (fun j => if j = i then 1 else 0)
  have hdot : lam ⬝ᵥ mixingRhs b = b i := by
    simp only [lam, mixingRhs, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp
  have hsub := mirBeta_eq_of_sub_int (hb_pos i) (hb_le1 i) (sub_zero (b i))
  have hbeta : mirBeta (lam ⬝ᵥ mixingRhs b) = b i := hdot ▸ hsub.2
  have hceil : ⌈lam ⬝ᵥ mixingRhs b⌉ = 1 := hdot ▸ hsub.1
  have hnegPos : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      Fin.cons 1 (fun _ => 0) := by
    ext r
    cases r using Fin.cases with
    | zero => simp [lam, DashG09MixingRankAndMIRProofCore.posPart]
    | succ j => by_cases hj : j = i <;> simp [lam, hj, DashG09MixingRankAndMIRProofCore.posPart]
  rw [GeIneq.mk.injEq]
  refine ⟨funext fun c => ?_, ?_⟩
  · have hcoeff_neg : (mixingMat n)ᵀ *ᵥ (Fin.cons 1 fun _ => (0 : ℚ)) =
        Fin.cons 1 (fun _ => 0) := by
      ext d
      cases d using Fin.cases with
      | zero =>
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
          Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero,
          Fin.cases_succ, ↓reduceIte, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
      | succ k =>
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
          Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero,
          Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
    have hcoeff_lam : (mixingMat n)ᵀ *ᵥ lam = Fin.cons 0 (fun j => if j = i then 1 else 0) := by
      ext d
      cases d using Fin.cases with
      | zero =>
        simp only [lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
          Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero,
          Fin.cases_succ, true_or]
        simp
      | succ k =>
        simp only [lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
          Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero,
          Fin.cases_succ, Fin.succ_ne_zero, false_or, Fin.succ_inj]
        simp
    dsimp only [mirIneq, mix1SetIneq]
    change (((mixingMat n)ᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) +
        mirBeta (lam ⬝ᵥ mixingRhs b) • ((mixingMat n)ᵀ *ᵥ lam)) c) =
      ((@Fin.cons n (fun _ => ℚ) 1 (mix1SetZCoeff b {i})) c)
    rw [hbeta, hnegPos, hcoeff_neg, hcoeff_lam]
    cases c using Fin.cases with
    | zero => simp
    | succ k =>
      by_cases hk : k = i
      · subst hk
        have hfil : ({k} : Finset (Fin n)).filter (· < k) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]; rintro rfl; exact lt_irrefl r
        simp [mix1SetZCoeff, hfil]
      · simp [mix1SetZCoeff, hk]
  · dsimp only [mirIneq, mix1SetIneq]
    change mirBeta (lam ⬝ᵥ mixingRhs b) * (⌈lam ⬝ᵥ mixingRhs b⌉ : ℚ) +
        (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) ⬝ᵥ mixingRhs b =
      b (Finset.max' {i} (Finset.singleton_nonempty i))
    rw [hbeta, hceil, hnegPos, Finset.max'_singleton]
    have hdot_zero : (Fin.cons (1 : ℚ) (fun _ => 0)) ⬝ᵥ mixingRhs b = 0 := by
      simp [mixingRhs, dotProduct, Fin.sum_univ_succ]
    simp [hdot_zero]

/-- Helper: single-term `lam = Fin.cons (-1) (fun j => if j = i then 1 else 0)` lies in `Γ` for
`mixingMat n`. -/
private theorem mix1_singleton_isMirMultiplier {n : ℕ} (i : Fin n) :
    IsMirMultiplier (mixingIntVars n) (mixingMat n)
      (Fin.cons (-1) (fun j => if j = i then 1 else 0)) := by
  have hcol0 : ((mixingMat n)ᵀ *ᵥ Fin.cons (-1) (fun j => if j = i then 1 else 0)) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, ↓reduceIte,
      true_or, one_mul, Finset.sum_ite_eq', Finset.mem_univ]
    ring
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · cases c using Fin.cases with
    | zero => exact False.elim ((mem_mixingIntVars.mp hc) rfl)
    | succ k =>
      refine ⟨if k = i then 1 else 0, ?_⟩
      by_cases hk : k = i
      · subst hk
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
          Fin.sum_univ_succ, Fin.succ_ne_zero]
      · simp [hk, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat,
          Fin.sum_univ_succ, Fin.succ_ne_zero]
  · rw [eq_zero_of_not_mem_mixingIntVars hc, hcol0]

/-- Algebraic helper comparing `mix1SetZCoeff b I'` with `I'.erase i₀` when `i₀ = I'.min'`,
`i₁ = (I'.erase i₀).min'`. -/
private theorem mix1SetZCoeff_erase_min {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) (i₀ : Fin n) (hi₀_eq : i₀ = I'.min' hI')
    (hI1 : (I'.erase i₀).Nonempty) (i₁ : Fin n) (hi₁_eq : i₁ = (I'.erase i₀).min' hI1) :
    let I1 := I'.erase i₀
    mix1SetZCoeff b I' i₀ = b i₀ ∧
    mix1SetZCoeff b I' i₁ = b i₁ - b i₀ ∧
    mix1SetZCoeff b I1 i₀ = 0 ∧
    mix1SetZCoeff b I1 i₁ = b i₁ ∧
    (∀ r : Fin n, r ≠ i₀ → r ≠ i₁ → mix1SetZCoeff b I' r = mix1SetZCoeff b I1 r) := by
  intro I1
  have hi₀_mem : i₀ ∈ I' := hi₀_eq ▸ Finset.min'_mem I' hI'
  have hi₁_mem1 : i₁ ∈ I1 := hi₁_eq ▸ Finset.min'_mem I1 hI1
  have hi₁_mem : i₁ ∈ I' := Finset.erase_subset _ _ hi₁_mem1
  have hi₀_ne_i₁ : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁_mem1).1.symm
  have hi₀_lt_i₁ : i₀ < i₁ :=
    lt_of_le_of_ne (hi₀_eq ▸ Finset.min'_le I' i₁ hi₁_mem) hi₀_ne_i₁
  have hfil₀ : I'.filter (· < i₀) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hq hlt
    exact absurd hlt (not_lt_of_ge (hi₀_eq ▸ Finset.min'_le I' q hq))
  have hfil₁ : I'.filter (· < i₁) = {i₀} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hq1⟩
      by_contra hne
      have hqI1 : q ∈ I1 := Finset.mem_erase.mpr ⟨hne, hq⟩
      have hle : i₁ ≤ q := hi₁_eq ▸ Finset.min'_le I1 q hqI1
      exact not_lt_of_ge hle hq1
    · rintro rfl; exact ⟨hi₀_mem, hi₀_lt_i₁⟩
  have hfil₁' : I1.filter (· < i₁) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hq hlt
    exact absurd hlt (not_lt_of_ge (hi₁_eq ▸ Finset.min'_le I1 q hq))
  refine ⟨?_, ?_, ?_, ?_, fun r hr₀ hr₁ => ?_⟩
  · simp [mix1SetZCoeff, hi₀_mem, hfil₀]
  · simp [mix1SetZCoeff, hi₁_mem, hfil₁]
  · simp [mix1SetZCoeff, Finset.notMem_erase i₀ I', I1]
  · simp [mix1SetZCoeff, hi₁_mem1, hfil₁']
  · have hr1 : r ∈ I1 ↔ r ∈ I' := Finset.mem_erase.trans (and_iff_right hr₀)
    by_cases hrI : r ∈ I'
    · have hrI1 : r ∈ I1 := hr1.mpr hrI
      have hi₁_lt_r : i₁ < r := lt_of_le_of_ne (hi₁_eq ▸ Finset.min'_le I1 r hrI1) hr₁.symm
      have hne1 : (I1.filter (· < r)).Nonempty :=
        ⟨i₁, Finset.mem_filter.mpr ⟨hi₁_mem1, hi₁_lt_r⟩⟩
      have hne : (I'.filter (· < r)).Nonempty :=
        ⟨i₁, Finset.mem_filter.mpr ⟨hi₁_mem, hi₁_lt_r⟩⟩
      have hmax_eq : (I'.filter (· < r)).max' hne = (I1.filter (· < r)).max' hne1 := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun q hq => ?_
          rcases Finset.mem_filter.mp hq with ⟨hqI, hqr⟩
          by_cases hq₀ : q = i₀
          · subst hq₀
            exact le_trans hi₀_lt_i₁.le
              (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hi₁_mem1, hi₁_lt_r⟩))
          · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq₀, hqI⟩, hqr⟩)
        · refine Finset.max'_le _ _ _ fun q hq => ?_
          rcases Finset.mem_filter.mp hq with ⟨hqI1, hqr⟩
          exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hqI1, hqr⟩)
      simp only [mix1SetZCoeff, hrI, hrI1, ↓reduceIte, hne, hne1, ↓reduceDIte, hmax_eq]
    · have hrI1 : r ∉ I1 := fun h => hrI (hr1.mp h)
      simp [mix1SetZCoeff, hrI, hrI1]

/-- Helper comparing `mix1SetZCoeff b I'` with the tail subset `S = insert i₀ (I'.filter (t ≤ ·))`
when `i₀ < t` and both `i₀, t ∈ I'`. -/
private theorem mix1SetZCoeff_tail_eq {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n))
    (i₀ t : Fin n) (hi₀ : i₀ ∈ I') (ht : t ∈ I') (hi₀_lt : i₀ < t) :
    let S := insert i₀ (I'.filter (t ≤ ·))
    mix1SetZCoeff b S i₀ = b i₀ ∧
    mix1SetZCoeff b S t = b t - b i₀ ∧
    (∀ r : Fin n, t < r → mix1SetZCoeff b S r = mix1SetZCoeff b I' r) ∧
    (∀ r : Fin n, r < t → r ≠ i₀ → mix1SetZCoeff b S r = 0) := by
  intro S
  have hi₀_S : i₀ ∈ S := Finset.mem_insert_self _ _
  have ht_S : t ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, le_refl t⟩)
  have hS_sub : S ⊆ I' := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqf
    · exact hi₀
    · exact (Finset.mem_filter.mp hqf).1
  refine ⟨?_, ?_, fun r hr => ?_, fun r hr hne => ?_⟩
  · have hfil : S.filter (· < i₀) = ∅ := by
      ext q; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false,
        not_and]
      rintro (rfl | ⟨_, hqt⟩) hq
      · exact lt_irrefl _ hq
      · exact not_lt_of_ge (le_trans hi₀_lt.le hqt) hq
    simp [mix1SetZCoeff, hi₀_S, hfil]
  · have hfil : S.filter (· < t) = {i₀} := by
      ext q
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, hqt⟩, hq⟩
        · rfl
        · exact False.elim (not_le_of_gt hq hqt)
      · rintro rfl; exact ⟨Or.inl rfl, hi₀_lt⟩
    simp [mix1SetZCoeff, ht_S, hfil]
  · have hrS : r ∈ S ↔ r ∈ I' := by
      simp only [S, Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun h => h.elim (fun heq => by rw [heq]; exact hi₀) (fun h => h.1),
        fun h => Or.inr ⟨h, hr.le⟩⟩
    by_cases hrI : r ∈ I'
    · have hrS' : r ∈ S := hrS.mpr hrI
      have hneS : (S.filter (· < r)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht_S, hr⟩⟩
      have hneI : (I'.filter (· < r)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hr⟩⟩
      have hmax_eq : (S.filter (· < r)).max' hneS = (I'.filter (· < r)).max' hneI := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun q hq =>
            Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hS_sub (Finset.mem_filter.mp hq).1,
              (Finset.mem_filter.mp hq).2⟩)
        · refine Finset.max'_le _ _ _ fun q hq => ?_
          rcases Finset.mem_filter.mp hq with ⟨hqI, hqr⟩
          by_cases hqt : t ≤ q
          · exact Finset.le_max' _ _ (Finset.mem_filter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hqI, hqt⟩), hqr⟩)
          · exact le_trans (le_of_not_ge hqt)
              (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ht_S, hr⟩))
      simp only [mix1SetZCoeff, hrI, hrS', ↓reduceIte, hneS, hneI, ↓reduceDIte, hmax_eq]
    · have hrS' : r ∉ S := fun h => hrI (hrS.mp h)
      simp [mix1SetZCoeff, hrI, hrS']
  · have hrS : r ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_filter, not_or, not_and]
      exact ⟨hne, fun _ htr => not_lt_of_ge htr hr⟩
    simp [mix1SetZCoeff, hrS]

private theorem sum_mix1SetZCoeff_le {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) {t : Fin n} (ht : t ∈ I') :
    ∑ r ∈ Finset.univ.filter (· ≤ t), mix1SetZCoeff b I' r = b t := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (· ≤ t) (mix1SetZCoeff b I')
  have hnot : (Finset.univ.filter fun r : Fin n => ¬ r ≤ t) = Finset.univ.filter (t < ·) := by
    ext r; simp [not_le]
  rw [hnot, sum_mix1SetZCoeff_gt b I' hI' ht, sum_mix1SetZCoeff b I' hI'] at hpart
  linarith

private theorem sum_mix1SetZCoeff_Ioc {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) (i₀ : Fin n) (hi₀_eq : i₀ = I'.min' hI') {t : Fin n}
    (ht : t ∈ I') (hi₀_lt : i₀ < t) :
    ∑ r ∈ Finset.univ.filter (fun r => i₀ < r ∧ r ≤ t), mix1SetZCoeff b I' r = b t - b i₀ := by
  have hi₀_mem : i₀ ∈ I' := hi₀_eq ▸ Finset.min'_mem I' hI'
  have hbelow0 : I'.filter (· < i₀) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hq hlt
    exact absurd hlt (not_lt_of_ge (hi₀_eq ▸ Finset.min'_le I' q hq))
  have hc0 : mix1SetZCoeff b I' i₀ = b i₀ := by simp [mix1SetZCoeff, hi₀_mem, hbelow0]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≤ t))
    (· ≤ i₀) (mix1SetZCoeff b I')
  have hle_eq : (Finset.univ.filter (· ≤ t)).filter (· ≤ i₀) = Finset.univ.filter (· ≤ i₀) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨le_trans h hi₀_lt.le, h⟩⟩
  have hgt_eq : (Finset.univ.filter (· ≤ t)).filter (fun r => ¬ r ≤ i₀) =
      Finset.univ.filter (fun r => i₀ < r ∧ r ≤ t) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hsum_le0 : ∑ r ∈ Finset.univ.filter (· ≤ i₀), mix1SetZCoeff b I' r = b i₀ := by
    rw [Finset.sum_eq_single i₀]
    · exact hc0
    · intro r hr hne
      have hrlt : r < i₀ := lt_of_le_of_ne (Finset.mem_filter.mp hr).2 hne
      have hrnot : r ∉ I' := fun h => not_lt_of_ge (hi₀_eq ▸ Finset.min'_le I' r h) hrlt
      simp [mix1SetZCoeff, hrnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩))
  rw [hle_eq, hgt_eq, hsum_le0, sum_mix1SetZCoeff_le b I' hI' ht] at hpart
  linarith

/-- Helper: substituting the tail subset `S = insert i₀ (I'.filter (t ≤ ·))` when `y t ≤ y r` on
`(i₀, t]` gives a smaller `mix1SetZCoeff` linear combination over `y`. -/
private theorem mix1_tail_sum_ge {n : ℕ} (b : Fin n → ℚ) (hb_pos : ∀ j, 0 < b j)
    (hb_mono : StrictMono b) (I' : Finset (Fin n)) (hI' : I'.Nonempty) (i₀ : Fin n)
    (hi₀_eq : i₀ = I'.min' hI') {t : Fin n} (ht : t ∈ I') (hi₀_lt : i₀ < t) (y : Fin (n + 1) → ℚ)
    (hge_y : ∀ r ∈ I', i₀ < r → r ≤ t → y t.succ ≤ y r.succ) :
    let S := insert i₀ (I'.filter (t ≤ ·))
    ∑ r : Fin n, mix1SetZCoeff b S r * y r.succ ≤
      ∑ r : Fin n, mix1SetZCoeff b I' r * y r.succ := by
  intro S
  have hi₀_mem : i₀ ∈ I' := hi₀_eq ▸ Finset.min'_mem I' hI'
  obtain ⟨hs0, hst, hs_gt, hs_lt⟩ := mix1SetZCoeff_tail_eq b I' i₀ t hi₀_mem ht hi₀_lt
  have hbelow0 : I'.filter (· < i₀) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hq hlt
    exact absurd hlt (not_lt_of_ge (hi₀_eq ▸ Finset.min'_le I' q hq))
  have hc0 : mix1SetZCoeff b I' i₀ = b i₀ := by simp [mix1SetZCoeff, hi₀_mem, hbelow0]
  have hpart_I : ∑ r : Fin n, mix1SetZCoeff b I' r * y r.succ =
      b i₀ * y i₀.succ +
        (∑ r ∈ Finset.univ.filter (fun r => i₀ < r ∧ r ≤ t), mix1SetZCoeff b I' r * y r.succ) +
        ∑ r ∈ Finset.univ.filter (t < ·), mix1SetZCoeff b I' r * y r.succ := by
    have p1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ≤ t)
      (fun r => mix1SetZCoeff b I' r * y r.succ)
    have hnot1 : (Finset.univ.filter fun r : Fin n => ¬ r ≤ t) = Finset.univ.filter (t < ·) := by
      ext r; simp [not_le]
    have p2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≤ t)) (· ≤ i₀)
      (fun r => mix1SetZCoeff b I' r * y r.succ)
    have hle_eq : (Finset.univ.filter (· ≤ t)).filter (· ≤ i₀) = Finset.univ.filter (· ≤ i₀) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨le_trans h hi₀_lt.le, h⟩⟩
    have hgt_eq : (Finset.univ.filter (· ≤ t)).filter (fun r => ¬ r ≤ i₀) =
        Finset.univ.filter (fun r => i₀ < r ∧ r ≤ t) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have hle0 : ∑ r ∈ Finset.univ.filter (· ≤ i₀), mix1SetZCoeff b I' r * y r.succ =
        b i₀ * y i₀.succ := by
      rw [Finset.sum_eq_single i₀]
      · rw [hc0]
      · intro r hr hne
        have hrlt : r < i₀ := lt_of_le_of_ne (Finset.mem_filter.mp hr).2 hne
        have hrnot : r ∉ I' := fun h => not_lt_of_ge (hi₀_eq ▸ Finset.min'_le I' r h) hrlt
        simp [mix1SetZCoeff, hrnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩))
    rw [hnot1] at p1; rw [hle_eq, hgt_eq, hle0] at p2; linarith
  have hpart_S : ∑ r : Fin n, mix1SetZCoeff b S r * y r.succ =
      b i₀ * y i₀.succ + (b t - b i₀) * y t.succ +
        ∑ r ∈ Finset.univ.filter (t < ·), mix1SetZCoeff b I' r * y r.succ := by
    have p1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ≤ t)
      (fun r => mix1SetZCoeff b S r * y r.succ)
    have hnot1 : (Finset.univ.filter fun r : Fin n => ¬ r ≤ t) = Finset.univ.filter (t < ·) := by
      ext r; simp [not_le]
    have hgt_S : ∑ r ∈ Finset.univ.filter (t < ·), mix1SetZCoeff b S r * y r.succ =
        ∑ r ∈ Finset.univ.filter (t < ·), mix1SetZCoeff b I' r * y r.succ :=
      Finset.sum_congr rfl fun r hr => by rw [hs_gt r (Finset.mem_filter.mp hr).2]
    have hle_S : ∑ r ∈ Finset.univ.filter (· ≤ t), mix1SetZCoeff b S r * y r.succ =
        b i₀ * y i₀.succ + (b t - b i₀) * y t.succ := by
      rw [sum_pair_eq_sub (Finset.univ.filter (· ≤ t)) i₀ t (ne_of_lt hi₀_lt)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt.le⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩)]
      · rw [hs0, hst]
      · intro r hr hne0 hnet
        have hlt : r < t := lt_of_le_of_ne (Finset.mem_filter.mp hr).2 hnet
        rw [hs_lt r hlt hne0, zero_mul]
    rw [hnot1, hgt_S, hle_S] at p1; linarith
  have hmid : (b t - b i₀) * y t.succ ≤
      ∑ r ∈ Finset.univ.filter (fun r => i₀ < r ∧ r ≤ t), mix1SetZCoeff b I' r * y r.succ := by
    have h1 : (b t - b i₀) * y t.succ =
        ∑ r ∈ Finset.univ.filter (fun r => i₀ < r ∧ r ≤ t), mix1SetZCoeff b I' r * y t.succ := by
      rw [← Finset.sum_mul, sum_mix1SetZCoeff_Ioc b I' hI' i₀ hi₀_eq ht hi₀_lt]
    rw [h1]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := Finset.mem_filter.mp hr
    by_cases hrI : r ∈ I'
    · exact mul_le_mul_of_nonneg_left (hge_y r hrI hr'.2.1 hr'.2.2)
        (mix1SetZCoeff_nonneg hb_pos hb_mono I' r)
    · simp [mix1SetZCoeff, hrI]
  linarith

/-- **Theorem 2.1 (`DashG09`, §2.1):** For `0 < b₀ < ... < b_{n-1} ≤ 1`, any `|I'|`-term
Type I mixing inequality `mix1SetIneq b I' hI'` is valid on the `|I'|`-th mixed-integer split
closure of `mixingSetLP b` (so its split/MIR rank is at most `|I'|`). -/
theorem mix1SetIneq_valid_on_iterSplitClosure {n : ℕ} {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    ∀ (k : ℕ) (I' : Finset (Fin n)) (hI' : I'.Nonempty), I'.card = k →
      ∀ x ∈ iterClosure (mixedSplitClosure (mixingIntVars n)) k (mixingSetLP b),
        (mix1SetIneq b I' hI').Satisfies x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro I' hI' hcard x hx
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have : k = 0 := by omega
      subst this
      exact False.elim (Finset.Nonempty.ne_empty hI' (Finset.card_eq_zero.mp hcard))
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      have hx' : x ∈ mixedSplitClosure (mixingIntVars n) (mixingSetLP b) := hx
      have hmir : x ∈ mirClosure (mixingIntVars n) (mixingMat n) (mixingRhs b) := by
        rw [← gePoly_mixingMat_eq] at hx'
        exact mixedSplitClosure_subset_mirClosure _ _ _ hx'
      rw [← mix1_singleton_eq_mirIneq b hb_pos hb_le1 i]
      exact hmir.2 _ (mix1_singleton_isMirMultiplier i)
    · have hsub_iter : iterClosure (mixedSplitClosure (mixingIntVars n)) k (mixingSetLP b) =
          mixedSplitClosure (mixingIntVars n)
            (iterClosure (mixedSplitClosure (mixingIntVars n)) (k - 1) (mixingSetLP b)) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rfl
      rw [hsub_iter] at hx
      let i₀ := I'.min' hI'
      have hi₀_mem : i₀ ∈ I' := Finset.min'_mem I' hI'
      let I1 := I'.erase i₀
      have hI1 : I1.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀_mem, hcard]; omega)
      let i₁ := I1.min' hI1
      have hi₁_mem1 : i₁ ∈ I1 := Finset.min'_mem I1 hI1
      have hi₁_mem : i₁ ∈ I' := Finset.erase_subset _ _ hi₁_mem1
      have hi₀_ne_i₁ : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁_mem1).1.symm
      have hi₀_lt_i₁ : i₀ < i₁ := lt_of_le_of_ne (Finset.min'_le I' i₁ hi₁_mem) hi₀_ne_i₁
      let π : Fin (n + 1) → ℤ := fun c =>
        if c = i₁.succ then 1 else if c = i₀.succ then -1 else 0
      have hπ : ∀ c ∉ mixingIntVars n, π c = 0 := by
        intro c hc
        rw [eq_zero_of_not_mem_mixingIntVars hc]
        simp [π, (Fin.succ_ne_zero _).symm]
      have hdot_eval : ∀ y : Fin (n + 1) → ℚ, (intDot π y : ℚ) = y i₁.succ - y i₀.succ := by
        intro y
        simp only [intDot, π]
        have hne_succ : i₁.succ ≠ i₀.succ := fun h => hi₀_ne_i₁ (Fin.succ_injective _ h).symm
        rw [sum_pair_eq i₁.succ i₀.succ hne_succ _ (fun c hc1 hc0 => by simp [hc1, hc0])]
        simp [hne_succ.symm]; ring
      refine geIneq_valid_on_mixedSplitClosure_of_branches hπ 0 (fun y hy hle => ?_)
        (fun y hy hge => ?_) x hx
      · have hy_ge : y i₁.succ ≤ y i₀.succ := by push_cast at hle; linarith [hdot_eval y]
        have hI1_card : I1.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hi₀_mem
        have hI1_eq : I1.card = k - 1 := by rw [Finset.card_erase_of_mem hi₀_mem, hcard]
        have hy_I1 := ih I1.card hI1_card I1 hI1 rfl y (hI1_eq ▸ hy)
        have hmax_eq : I1.max' hI1 = I'.max' hI' := by
          apply le_antisymm
          · exact Finset.max'_le _ _ _ fun q hq => Finset.le_max' _ _ (Finset.erase_subset _ _ hq)
          · have hm_mem : I'.max' hI' ∈ I' := Finset.max'_mem I' hI'
            have hm_ne : I'.max' hI' ≠ i₀ :=
              ne_of_gt (lt_of_lt_of_le hi₀_lt_i₁ (Finset.le_max' I' i₁ hi₁_mem))
            exact Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hm_ne, hm_mem⟩)
        obtain ⟨hc0, hc1, h10, h11, hrest⟩ :=
          mix1SetZCoeff_erase_min b I' hI' i₀ rfl hI1 i₁ rfl
        have hdiff : (mix1SetIneq b I' hI').coeff ⬝ᵥ y - (mix1SetIneq b I1 hI1).coeff ⬝ᵥ y =
            b i₀ * (y i₀.succ - y i₁.succ) := by
          simp only [mix1SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have hsum_diff : (∑ r : Fin n, mix1SetZCoeff b I' r * y r.succ) -
              ∑ r : Fin n, mix1SetZCoeff b I1 r * y r.succ =
              ∑ r : Fin n, (mix1SetZCoeff b I' r - mix1SetZCoeff b I1 r) * y r.succ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ => by ring
          have hpair : ∑ r : Fin n, (mix1SetZCoeff b I' r - mix1SetZCoeff b I1 r) * y r.succ =
              (mix1SetZCoeff b I' i₀ - mix1SetZCoeff b I1 i₀) * y i₀.succ +
              (mix1SetZCoeff b I' i₁ - mix1SetZCoeff b I1 i₁) * y i₁.succ :=
            sum_pair_eq i₀ i₁ hi₀_ne_i₁ _ fun r hr0 hr1 => by
              rw [hrest r hr0 hr1, sub_self, zero_mul]
          rw [hc0, hc1, h10, h11] at hpair
          linarith
        change (mix1SetIneq b I1 hI1).rhs ≤ (mix1SetIneq b I1 hI1).coeff ⬝ᵥ y at hy_I1
        change (mix1SetIneq b I' hI').rhs ≤ (mix1SetIneq b I' hI').coeff ⬝ᵥ y
        dsimp only [mix1SetIneq] at hdiff hy_I1 ⊢
        rw [hmax_eq] at hy_I1
        have hmul : 0 ≤ b i₀ * (y i₀.succ - y i₁.succ) :=
          mul_nonneg (hb_pos i₀).le (by linarith)
        linarith
      · have hy_succ : y i₀.succ + 1 ≤ y i₁.succ := by push_cast at hge; linarith [hdot_eval y]
        have hy_LP : y ∈ mixingSetLP b :=
          iterMixedSplitClosure_antitone (mixingIntVars n) (mixingSetLP b)
            (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
              (mixingSetLP_isRationalPolyhedron b)) (Nat.zero_le (k - 1)) hy
        let drops := I'.filter fun t => i₁ < t ∧ y t.succ < y i₁.succ
        by_cases hdrops : drops.Nonempty
        · let t := drops.min' hdrops
          have ht_drop : t ∈ drops := Finset.min'_mem drops hdrops
          have ht_I' : t ∈ I' := (Finset.mem_filter.mp ht_drop).1
          have hi₁_lt_t : i₁ < t := (Finset.mem_filter.mp ht_drop).2.1
          have ht_lt_y : y t.succ < y i₁.succ := (Finset.mem_filter.mp ht_drop).2.2
          have hi₀_lt_t : i₀ < t := lt_trans hi₀_lt_i₁ hi₁_lt_t
          let S := insert i₀ (I'.filter (t ≤ ·))
          have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_insert_self _ _⟩
          have hS_sub : S ⊆ I' := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hqf
            · exact hi₀_mem
            · exact (Finset.mem_filter.mp hqf).1
          have hi₁_not_S : i₁ ∉ S := by
            simp only [S, Finset.mem_insert, Finset.mem_filter, not_or, not_and]
            exact ⟨hi₀_ne_i₁.symm, fun _ hle => not_lt_of_ge hle hi₁_lt_t⟩
          have hS_card : S.card < k := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hS_sub, fun heq => hi₁_not_S (heq ▸ hi₁_mem)⟩)
          have hS_le : S.card ≤ k - 1 := by omega
          have hy_S_mem : y ∈ iterClosure (mixedSplitClosure (mixingIntVars n)) S.card (mixingSetLP b) :=
            iterMixedSplitClosure_antitone (mixingIntVars n) (mixingSetLP b)
              (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
                (mixingSetLP_isRationalPolyhedron b)) hS_le hy
          have hy_S := ih S.card hS_card S hS_ne rfl y hy_S_mem
          have hmax_S : S.max' hS_ne = I'.max' hI' := by
            apply le_antisymm
            · exact Finset.max'_le _ _ _ fun q hq => Finset.le_max' _ _ (hS_sub hq)
            · have hm_mem : I'.max' hI' ∈ I' := Finset.max'_mem I' hI'
              exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨hm_mem, Finset.le_max' I' t ht_I'⟩))
          have hge_y : ∀ r ∈ I', i₀ < r → r ≤ t → y t.succ ≤ y r.succ := by
            intro r hrI hr0 hrt
            rcases eq_or_lt_of_le hrt with rfl | hlt_t
            · exact le_refl _
            · by_cases hr1 : r = i₁
              · rw [hr1]; exact ht_lt_y.le
              · have hi₁_lt_r : i₁ < r := by
                  by_contra hle
                  have hr_lt_i₁ : r < i₁ := lt_of_le_of_ne (le_of_not_gt hle) hr1
                  have hrI1 : r ∈ I1 := Finset.mem_erase.mpr ⟨(ne_of_lt hr0).symm, hrI⟩
                  exact not_lt_of_ge (Finset.min'_le I1 r hrI1) hr_lt_i₁
                have hr_not_drop : r ∉ drops := fun h =>
                  not_lt_of_ge (Finset.min'_le drops r h) hlt_t
                simp only [drops, Finset.mem_filter, not_and, not_lt] at hr_not_drop
                exact le_trans ht_lt_y.le (hr_not_drop hrI hi₁_lt_r)
          have hsum_le := mix1_tail_sum_ge b hb_pos hb_mono I' hI' i₀ rfl ht_I' hi₀_lt_t y hge_y
          change (mix1SetIneq b S hS_ne).rhs ≤ (mix1SetIneq b S hS_ne).coeff ⬝ᵥ y at hy_S
          change (mix1SetIneq b I' hI').rhs ≤ (mix1SetIneq b I' hI').coeff ⬝ᵥ y
          simp only [mix1SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            hmax_S] at hy_S ⊢
          linarith
        · have hy_all : ∀ r ∈ I', i₀ < r → y i₀.succ + 1 ≤ y r.succ := by
            intro r hrI hr0
            by_cases hr1 : r = i₁
            · rw [hr1]; exact hy_succ
            · have hi₁_lt_r : i₁ < r := by
                by_contra hle
                have hr_lt_i₁ : r < i₁ := lt_of_le_of_ne (le_of_not_gt hle) hr1
                have hrI1 : r ∈ I1 := Finset.mem_erase.mpr ⟨(ne_of_lt hr0).symm, hrI⟩
                exact not_lt_of_ge (Finset.min'_le I1 r hrI1) hr_lt_i₁
              have hr_not_drop : r ∉ drops := fun h => hdrops ⟨r, h⟩
              simp only [drops, Finset.mem_filter, not_and, not_lt] at hr_not_drop
              exact le_trans hy_succ (hr_not_drop hrI hi₁_lt_r)
          have hy_s0 : 0 ≤ y 0 := hy_LP.1
          have hy_row0 : b i₀ ≤ y 0 + y i₀.succ := hy_LP.2 i₀
          have hy_single : (mix1SetIneq b {i₀} (Finset.singleton_nonempty i₀)).Satisfies y := by
            have hy1 : y ∈ iterClosure (mixedSplitClosure (mixingIntVars n)) 1 (mixingSetLP b) :=
              iterMixedSplitClosure_antitone (mixingIntVars n) (mixingSetLP b)
                (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
                  (mixingSetLP_isRationalPolyhedron b)) (by omega : 1 ≤ k - 1) hy
            exact ih 1 (by omega) {i₀} (Finset.singleton_nonempty i₀) (Finset.card_singleton i₀) y hy1
          have hy_mir0 : b i₀ ≤ y 0 + b i₀ * y i₀.succ := by
            change (mix1SetIneq b {i₀} _).rhs ≤ (mix1SetIneq b {i₀} _).coeff ⬝ᵥ y at hy_single
            have hfil0 : ({i₀} : Finset (Fin n)).filter (· < i₀) = ∅ := by
              ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro rfl; exact lt_irrefl _
            have hmax0 : ({i₀} : Finset (Fin n)).max' (Finset.singleton_nonempty i₀) = i₀ :=
              Finset.max'_singleton i₀
            simp only [mix1SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
              one_mul, hmax0] at hy_single
            have hsum_single : ∑ r : Fin n, mix1SetZCoeff b {i₀} r * y r.succ =
                b i₀ * y i₀.succ := by
              rw [Finset.sum_eq_single i₀]
              · simp [mix1SetZCoeff, hfil0]
              · intro r _ hne; simp [mix1SetZCoeff, hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
            rw [hsum_single] at hy_single
            exact hy_single
          have hbelow0 : I'.filter (· < i₀) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hq hlt
            exact absurd hlt (not_lt_of_ge (Finset.min'_le I' q hq))
          have hc0 : mix1SetZCoeff b I' i₀ = b i₀ := by simp [mix1SetZCoeff, hi₀_mem, hbelow0]
          have htail_ge : (b (I'.max' hI') - b i₀) * (y i₀.succ + 1) ≤
              ∑ r ∈ Finset.univ.filter (i₀ < ·), mix1SetZCoeff b I' r * y r.succ := by
            have hsum_gt_eq := sum_mix1SetZCoeff_gt b I' hI' hi₀_mem
            have h1 : (b (I'.max' hI') - b i₀) * (y i₀.succ + 1) =
                ∑ r ∈ Finset.univ.filter (i₀ < ·), mix1SetZCoeff b I' r * (y i₀.succ + 1) := by
              rw [← Finset.sum_mul, hsum_gt_eq]
            rw [h1]
            refine Finset.sum_le_sum fun r hr => ?_
            by_cases hrI : r ∈ I'
            · exact mul_le_mul_of_nonneg_left (hy_all r hrI (Finset.mem_filter.mp hr).2)
                (mix1SetZCoeff_nonneg hb_pos hb_mono I' r)
            · simp [mix1SetZCoeff, hrI]
          have hsum_all : ∑ r : Fin n, mix1SetZCoeff b I' r * y r.succ =
              b i₀ * y i₀.succ +
                ∑ r ∈ Finset.univ.filter (i₀ < ·), mix1SetZCoeff b I' r * y r.succ := by
            have p1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ≤ i₀)
              (fun r => mix1SetZCoeff b I' r * y r.succ)
            have hnot : (Finset.univ.filter fun r : Fin n => ¬ r ≤ i₀) =
                Finset.univ.filter (i₀ < ·) := by ext r; simp [not_le]
            have hle0 : ∑ r ∈ Finset.univ.filter (· ≤ i₀), mix1SetZCoeff b I' r * y r.succ =
                b i₀ * y i₀.succ := by
              rw [Finset.sum_eq_single i₀]
              · rw [hc0]
              · intro r hr hne
                have hrlt : r < i₀ := lt_of_le_of_ne (Finset.mem_filter.mp hr).2 hne
                have hrnot : r ∉ I' := fun h => not_lt_of_ge (Finset.min'_le I' r h) hrlt
                simp [mix1SetZCoeff, hrnot]
              · intro hnot'; exact False.elim (hnot' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩))
            rw [hnot, hle0] at p1; linarith
          change (mix1SetIneq b I' hI').rhs ≤ (mix1SetIneq b I' hI').coeff ⬝ᵥ y
          simp only [mix1SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            one_mul]
          rw [hsum_all]
          rcases le_or_gt (y i₀.succ) 0 with hy0 | hy0
          · have hmul_le : y i₀.succ ≤ b (I'.max' hI') * y i₀.succ := by
              have : 0 ≤ (1 - b (I'.max' hI')) * (-y i₀.succ) :=
                mul_nonneg (by linarith [hb_le1 (I'.max' hI')]) (by linarith)
              linarith
            linarith
          · have hbi_le : b i₀ ≤ b (I'.max' hI') := by
              rcases eq_or_lt_of_le (Finset.le_max' I' i₀ hi₀_mem) with heq | hlt
              · rw [heq]
              · exact (hb_mono hlt).le
            have hmul_le : b i₀ * y i₀.succ ≤ b (I'.max' hI') * y i₀.succ :=
              mul_le_mul_of_nonneg_right hbi_le hy0.le
            linarith

/-- Shared telescoping sum over `k ∈ [2, p]` (`1 ≤ p < n`) used by both Type I Appendix
multipliers (`Theorem 2.1`) and Type II multipliers (`Theorem 2.4`). -/
private theorem mix_tail_telescoping_sum {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ)
    (hb_mono : StrictMono b) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let step : ℕ → ℚ := fun k =>
      if hk : 2 ≤ k ∧ k < n then
        (b i₁ - b i₀) * (1 / (b ⟨k - 1, by omega⟩ - b i₀) - 1 / (b ⟨k, hk.2⟩ - b i₀))
      else 0
    ∀ (p : ℕ), 1 ≤ p → ∀ (hpn : p < n),
      (∑ k ∈ Finset.range (p + 1), step k) =
        1 - (b i₁ - b i₀) / (b ⟨p, hpn⟩ - b i₀) := by
  intro i₀ i₁ step p hp1 hpn
  have h10_ne : b i₁ - b i₀ ≠ 0 := ne_of_gt (sub_pos.mpr (hb_mono (by simp [i₀, i₁])))
  induction p, hp1 using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : step 0 = 0 := by simp [step]
    have h1 : step 1 = 0 := by simp [step]
    have heq : (⟨1, hpn⟩ : Fin n) = i₁ := rfl
    rw [h0, h1, zero_add, heq, div_self h10_ne, sub_self]
  | succ q hq1 ihq =>
    have hqn : q < n := by omega
    rw [Finset.sum_range_succ, ihq hqn]
    have hstep : step (q + 1) =
        (b i₁ - b i₀) * (1 / (b ⟨q, hqn⟩ - b i₀) - 1 / (b ⟨q + 1, hpn⟩ - b i₀)) := by
      dsimp only [step]
      have hcond : 2 ≤ q + 1 ∧ q + 1 < n := ⟨by omega, hpn⟩
      simp only [hcond]
      rfl
    have hd1 : b ⟨q, hqn⟩ - b i₀ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega))))
    have hd2 : b ⟨q + 1, hpn⟩ - b i₀ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega))))
    rw [hstep]; field_simp; ring

/-- **Theorem 2.2 (`DashG09`, §2.1):** For `0 < b₀ < b₁ < 1/2`, the two-term Type I mixing
inequality `s + b₀ z₀ + (b₁ - b₀) z₁ ≥ b₁` is violated by a point in the elementary MIR closure
of `mixingSetLP ![b₀, b₁]` (so its rank is strictly greater than `1`, hence `2`). -/
theorem mix1_two_term_not_valid_on_mirClosure {b₀ b₁ : ℚ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁)
    (hb₁ : b₁ < 1 / 2) :
    ∃ x ∈ mirClosure (mixingIntVars 2) (mixingMat 2) (mixingRhs ![b₀, b₁]),
      ¬ (mix1SetIneq ![b₀, b₁] Finset.univ ⟨0, Finset.mem_univ _⟩).Satisfies x := by
  let b : Fin 2 → ℚ := ![b₀, b₁]
  let δ : ℚ := (1 / 2 - b₁) / 3
  let z₀ : ℚ := 1 - 2 * δ
  let z₁ : ℚ := 1 - δ
  let s : ℚ := (max (2 * b₀ * δ) (b₁ * δ) + (b₀ + b₁) * δ) / 2
  let x : Fin 3 → ℚ := Fin.cons s ![z₀, z₁]
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hmax_lt : max (2 * b₀ * δ) (b₁ * δ) < (b₀ + b₁) * δ := by
    rw [max_lt_iff]
    constructor <;> nlinarith
  have hs_pos : 0 < s := by
    have h1 : 0 < 2 * b₀ * δ := mul_pos (mul_pos two_pos hb₀) hδ
    have h2 : 0 < (b₀ + b₁) * δ := mul_pos (by linarith) hδ
    dsimp only [s]; linarith [le_max_left (2 * b₀ * δ) (b₁ * δ)]
  have hs_gt_max : max (2 * b₀ * δ) (b₁ * δ) < s := by dsimp only [s]; linarith
  have hs_lt_sum : s < (b₀ + b₁) * δ := by dsimp only [s]; linarith
  have hv₁ : 1 / 2 < s + z₀ - b₀ := by dsimp only [z₀, δ]; linarith
  have hv₂ : 1 / 2 < s + z₁ - b₁ := by dsimp only [z₁, δ]; linarith
  have hxLP : x ∈ gePoly (mixingMat 2) (mixingRhs b) := by
    rw [gePoly_mixingMat_eq]
    refine ⟨hs_pos.le, fun k => ?_⟩
    fin_cases k <;> simp [Fin.isValue, x, b, z₀, z₁] <;> linarith
  refine ⟨x, ⟨hxLP, fun lam hlam => ?_⟩, ?_⟩
  · by_contra hviol
    obtain ⟨_, hbeta_lt1, _, _, hsum_lt⟩ :=
      mirIneq_violated_bounds (mixingMat 2) (mixingRhs b) lam hxLP hviol
    have hcol : ∀ d : Fin 3, ((mixingMat 2)ᵀ *ᵥ lam) d =
        if d = 0 then lam 0 + lam 1 + lam 2 else if d = 1 then lam 1 else lam 2 := by
      intro d
      fin_cases d
      · dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Matrix.of_apply]
        simp [Fin.sum_univ_succ]; ring
      · dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Matrix.of_apply]
        simp [Fin.sum_univ_succ]
      · dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Matrix.of_apply]
        simp [Fin.sum_univ_succ]
    have hlam0 : lam 0 = -(lam 1 + lam 2) := by
      have h0 : 0 ∉ mixingIntVars 2 := fun h => (mem_mixingIntVars.mp h) rfl
      have := hlam.2 0 h0
      rw [hcol 0] at this
      simp only [↓reduceIte] at this
      linarith
    rcases hlam.1 1 (mem_mixingIntVars.mpr (by decide)) with ⟨k₁, hk₁⟩
    rcases hlam.1 2 (mem_mixingIntVars.mpr (by decide)) with ⟨k₂, hk₂⟩
    rw [hcol 1] at hk₁; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hk₁
    rw [hcol 2] at hk₂; simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte] at hk₂
    have hslack_val : ∑ j : Fin 3, |lam j| * (((mixingMat 2) *ᵥ x) j - mixingRhs b j) =
        |lam 0| * s + |lam 1| * (s + z₀ - b₀) + |lam 2| * (s + z₁ - b₁) := by
      dsimp only [Matrix.mulVec, dotProduct, mixingMat, mixingRhs, Matrix.of_apply, x, b]
      simp [Fin.sum_univ_succ, Fin.isValue]; ring
    rw [hslack_val] at hsum_lt
    have hhalf : (1 / 2 : ℚ) * (|lam 1| + |lam 2|) ≤
        |lam 0| * s + |lam 1| * (s + z₀ - b₀) + |lam 2| * (s + z₁ - b₁) := by
      have h0 : 0 ≤ |lam 0| * s := mul_nonneg (abs_nonneg _) hs_pos.le
      have h1 : (1 / 2) * |lam 1| ≤ |lam 1| * (s + z₀ - b₀) := by
        linarith [mul_le_mul_of_nonneg_left hv₁.le (abs_nonneg (lam 1))]
      have h2 : (1 / 2) * |lam 2| ≤ |lam 2| * (s + z₁ - b₁) := by
        linarith [mul_le_mul_of_nonneg_left hv₂.le (abs_nonneg (lam 2))]
      linarith
    have habs_lt : k₁.natAbs + k₂.natAbs < 2 := by
      have hq : ((k₁.natAbs + k₂.natAbs : ℕ) : ℚ) < 2 := by
        have h1 : (k₁.natAbs : ℚ) = |lam 1| := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, hk₁]; push_cast; rfl
        have h2 : (k₂.natAbs : ℚ) = |lam 2| := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, hk₂]; push_cast; rfl
        push_cast; linarith
      exact_mod_cast hq
    have hcases : (k₁ = 0 ∧ k₂ = 0) ∨ (k₁ = 1 ∧ k₂ = 0) ∨ (k₁ = -1 ∧ k₂ = 0) ∨
        (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 0 ∧ k₂ = -1) := by
      omega
    have hsatisf_10 : (mirIneq (mixingMat 2) (mixingRhs b) ![-1, 1, 0]).Satisfies x := by
      have hb_pos' : ∀ j : Fin 2, 0 < b j := fun j => by
        fin_cases j <;> simp [b] <;> linarith
      have hb_le1' : ∀ j : Fin 2, b j ≤ 1 := fun j => by
        fin_cases j <;> simp [b] <;> linarith
      have heq := mix1_singleton_eq_mirIneq b hb_pos' hb_le1' 0
      have hlam_eq : Fin.cons (-1 : ℚ) (fun j : Fin 2 => if j = 0 then 1 else 0) = ![-1, 1, 0] := by
        ext r; fin_cases r <;> rfl
      rw [hlam_eq] at heq
      rw [heq]
      change (mix1SetIneq b {0} _).rhs ≤ (mix1SetIneq b {0} _).coeff ⬝ᵥ x
      simp only [mix1SetIneq, Finset.max'_singleton, dotProduct, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, one_mul]
      simp [mix1SetZCoeff, x, b, z₀]
      linarith [le_max_left (2 * b₀ * δ) (b₁ * δ)]
    have hsatisf_01 : (mirIneq (mixingMat 2) (mixingRhs b) ![-1, 0, 1]).Satisfies x := by
      have hb_pos' : ∀ j : Fin 2, 0 < b j := fun j => by
        fin_cases j <;> simp [b] <;> linarith
      have hb_le1' : ∀ j : Fin 2, b j ≤ 1 := fun j => by
        fin_cases j <;> simp [b] <;> linarith
      have heq := mix1_singleton_eq_mirIneq b hb_pos' hb_le1' 1
      have hlam_eq : Fin.cons (-1 : ℚ) (fun j : Fin 2 => if j = 1 then 1 else 0) = ![-1, 0, 1] := by
        ext r; fin_cases r <;> rfl
      rw [hlam_eq] at heq
      rw [heq]
      change (mix1SetIneq b {1} _).rhs ≤ (mix1SetIneq b {1} _).coeff ⬝ᵥ x
      simp only [mix1SetIneq, Finset.max'_singleton, dotProduct, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, one_mul]
      have h1_eval : mix1SetZCoeff b {1} 1 = b₁ := by
        unfold mix1SetZCoeff
        simp [b]
      have h0_eval : mix1SetZCoeff b {1} 0 = 0 := by simp [mix1SetZCoeff]
      simp [Fin.isValue, h0_eval, h1_eval, x, z₁, b]
      linarith [le_max_right (2 * b₀ * δ) (b₁ * δ)]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (try simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at hk₁ hk₂)
    · have h0 : lam = 0 := by
        ext r; fin_cases r
        · simp [Fin.isValue]; linarith [hlam0, hk₁, hk₂]
        · simp [Fin.isValue]; exact hk₁
        · simp [Fin.isValue]; exact hk₂
      rw [h0, zero_dotProduct, (mirBeta_eq_one_iff 0).mpr ⟨0, by simp⟩] at hbeta_lt1
      exact lt_irrefl 1 hbeta_lt1
    · have heq : lam = ![-1, 1, 0] := by
        ext r; fin_cases r
        · simp [Fin.isValue]; linarith [hlam0, hk₁, hk₂]
        · simp [Fin.isValue]; exact hk₁
        · simp [Fin.isValue]; exact hk₂
      exact hviol (heq ▸ hsatisf_10)
    · have heq : lam = -![-1, 1, 0] := by
        ext r; fin_cases r
        · simp [Fin.isValue]; linarith [hlam0, hk₁, hk₂]
        · simp [Fin.isValue]; exact hk₁
        · simp [Fin.isValue]; exact hk₂
      rw [heq, mirIneq_neg_equiv (mixingMat 2) (mixingRhs b) _ hxLP] at hviol
      exact hviol hsatisf_10
    · have heq : lam = ![-1, 0, 1] := by
        ext r; fin_cases r
        · simp [Fin.isValue]; linarith [hlam0, hk₁, hk₂]
        · simp [Fin.isValue]; exact hk₁
        · simp [Fin.isValue]; exact hk₂
      exact hviol (heq ▸ hsatisf_01)
    · have heq : lam = -![-1, 0, 1] := by
        ext r; fin_cases r
        · simp [Fin.isValue]; linarith [hlam0, hk₁, hk₂]
        · simp [Fin.isValue]; exact hk₁
        · simp [Fin.isValue]; exact hk₂
      rw [heq, mirIneq_neg_equiv (mixingMat 2) (mixingRhs b) _ hxLP] at hviol
      exact hviol hsatisf_01
  · change ¬ ((mix1SetIneq b Finset.univ _).rhs ≤ (mix1SetIneq b Finset.univ _).coeff ⬝ᵥ x)
    have hmax : (Finset.univ : Finset (Fin 2)).max' ⟨0, Finset.mem_univ _⟩ = 1 := by decide
    have hc0 : mix1SetZCoeff b Finset.univ 0 = b₀ := by
      unfold mix1SetZCoeff; simp [b]
    have hc1 : mix1SetZCoeff b Finset.univ 1 = b₁ - b₀ := by
      have hne1 : ((Finset.univ : Finset (Fin 2)).filter (· < 1)).Nonempty := ⟨0, by decide⟩
      have hmx1 : ((Finset.univ : Finset (Fin 2)).filter (· < 1)).max' hne1 = 0 := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ (by decide)
        · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      unfold mix1SetZCoeff
      simp only [Finset.mem_univ, ↓reduceIte, hne1, ↓reduceDIte, hmx1, b, Matrix.cons_val_one,
        Matrix.cons_val_zero]
    simp only [mix1SetIneq, hmax, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      one_mul]
    rw [hc0, show (Fin.succ 0 : Fin 2) = 1 from rfl, hc1]
    simp [Fin.isValue, x, b, z₀, z₁]; linarith

/-- **Lemma 2.3 (`DashG09`, §2.2):** The two-term Type II mixing inequality `mix2SetIneq ![b₀, b₁]`
is a single-step MIR inequality for `T = mixingSetLP ![b₀, b₁]`, generated by `lam = ![0, -1, 1]`
(never using the nonnegativity constraint `s ≥ 0`). -/
theorem mix2_two_term_eq_mirIneq {b₀ b₁ : ℚ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁) (hb₁ : b₁ ≤ 1) :
    let b : Fin 2 → ℚ := ![b₀, b₁]
    IsMirMultiplier (mixingIntVars 2) (mixingMat 2) ![0, -1, 1] ∧
    mirIneq (mixingMat 2) (mixingRhs b) ![0, -1, 1] =
      mix2SetIneq b Finset.univ ⟨0, Finset.mem_univ _⟩ := by
  intro b
  let lam : Fin 3 → ℚ := ![0, -1, 1]
  have hcol : (mixingMat 2)ᵀ *ᵥ lam = ![0, -1, 1] := by
    ext d; fin_cases d <;>
      (dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Matrix.of_apply, lam]
       simp [Fin.sum_univ_succ, Fin.eq_zero, Fin.isValue])
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ?_⟩
  · fin_cases c
    · exact False.elim ((mem_mixingIntVars.mp hc) rfl)
    · exact ⟨-1, by rw [hcol]; simp⟩
    · exact ⟨1, by rw [hcol]; simp⟩
  · rw [eq_zero_of_not_mem_mixingIntVars hc, hcol]; simp
  · have hdot : lam ⬝ᵥ mixingRhs b = b₁ - b₀ := by
      dsimp only [lam, mixingRhs, b, dotProduct]
      simp [Fin.sum_univ_succ, Fin.isValue]; ring
    have hsub := mirBeta_eq_of_sub_int (show 0 < b₁ - b₀ by linarith) (show b₁ - b₀ ≤ 1 by linarith)
      (sub_zero (b₁ - b₀))
    have hbeta : mirBeta (lam ⬝ᵥ mixingRhs b) = b₁ - b₀ := hdot ▸ hsub.2
    have hceil : ⌈lam ⬝ᵥ mixingRhs b⌉ = 1 := hdot ▸ hsub.1
    have hnegPos : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) = ![0, 1, 0] := by
      ext r; fin_cases r <;> simp [lam, DashG09MixingRankAndMIRProofCore.posPart]
    have hcol_neg : (mixingMat 2)ᵀ *ᵥ ![0, 1, 0] = ![1, 1, 0] := by
      ext d; fin_cases d <;>
        (dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Matrix.of_apply]
         simp [Fin.sum_univ_succ, Fin.isValue])
    have hmax : (Finset.univ : Finset (Fin 2)).max' ⟨0, Finset.mem_univ _⟩ = 1 := by decide
    have hc0 : mix2SetZCoeff b Finset.univ ⟨0, Finset.mem_univ _⟩ 0 = b₀ + 1 - b₁ := by
      simp [mix2SetZCoeff, hmax, b]
    have hc1 : mix2SetZCoeff b Finset.univ ⟨0, Finset.mem_univ _⟩ 1 = b₁ - b₀ := by
      have hne1 : ((Finset.univ : Finset (Fin 2)).filter (· < 1)).Nonempty := ⟨0, by decide⟩
      have hmx1 : ((Finset.univ : Finset (Fin 2)).filter (· < 1)).max' hne1 = 0 := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ (by decide)
        · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      unfold mix2SetZCoeff
      simp only [Finset.mem_univ, ↓reduceIte, hne1, ↓reduceDIte, hmx1, b, Matrix.cons_val_one,
        Matrix.cons_val_zero]
    rw [GeIneq.mk.injEq]
    refine ⟨funext fun c => ?_, ?_⟩
    · dsimp only [mirIneq, mix2SetIneq]
      change (((mixingMat 2)ᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-![0, -1, 1] r)) +
          mirBeta (![0, -1, 1] ⬝ᵥ mixingRhs b) • ((mixingMat 2)ᵀ *ᵥ ![0, -1, 1])) c) =
        ((@Fin.cons 2 (fun _ => ℚ) 1 (mix2SetZCoeff b Finset.univ ⟨0, Finset.mem_univ _⟩)) c)
      rw [show (![0, -1, 1] : Fin 3 → ℚ) = lam from rfl, hbeta, hnegPos, hcol_neg, hcol]
      cases c using Fin.cases with
      | zero => simp [Fin.isValue]
      | succ k =>
        fin_cases k
        · simp [hc0]; ring
        · rw [Fin.cons_succ, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hc1]; simp [Fin.isValue]
    · dsimp only [mirIneq, mix2SetIneq]
      rw [show (![0, -1, 1] : Fin 3 → ℚ) = lam from rfl, hbeta, hceil, hnegPos, hmax]
      dsimp only [mixingRhs, b, dotProduct]
      simp [Fin.sum_univ_succ, Fin.isValue]

/-- Relaxed mixing LP without `s ≥ 0`: `S_R = {x | ∀ k, b k ≤ x 0 + x k.succ}`. -/
def mixingSetLP_relaxed {n : ℕ} (b : Fin n → ℚ) : Set (Fin (n + 1) → ℚ) :=
  {x | ∀ k : Fin n, b k ≤ x 0 + x k.succ}

/-- `mixingSetLP_relaxed b` is a rational polyhedron (and hence convex). -/
theorem mixingSetLP_relaxed_isRationalPolyhedron {n : ℕ} (b : Fin n → ℚ) :
    IsRationalPolyhedron (mixingSetLP_relaxed b) := by
  refine ⟨n, Matrix.of (fun k c => if c = 0 ∨ c = k.succ then -1 else 0), -b, ?_⟩
  ext x
  simp only [mixingSetLP_relaxed, Set.mem_ofPred_eq]
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have hk := h k
    change (∑ c : Fin (n + 1), (if c = 0 ∨ c = k.succ then (-1 : ℚ) else 0) * x c) ≤ -b k
    have hsum : (∑ c : Fin (n + 1), (if c = 0 ∨ c = k.succ then (-1 : ℚ) else 0) * x c) =
        -(x 0 + x k.succ) := by
      rw [sum_pair_eq 0 k.succ (Fin.succ_ne_zero k).symm _ (fun c hc0 hck => by simp [hc0, hck])]
      simp; ring
    rw [hsum]; linarith
  · have hk : (∑ c : Fin (n + 1), (if c = 0 ∨ c = k.succ then (-1 : ℚ) else 0) * x c) ≤
        -b k := h k
    have hsum : (∑ c : Fin (n + 1), (if c = 0 ∨ c = k.succ then (-1 : ℚ) else 0) * x c) =
        -(x 0 + x k.succ) := by
      rw [sum_pair_eq 0 k.succ (Fin.succ_ne_zero k).symm _ (fun c hc0 hck => by simp [hc0, hck])]
      simp; ring
    rw [hsum] at hk; linarith

/-- **Theorem 2.4 (`DashG09`, §2.2):** For `0 < b₀ < ... < b_{n-1} ≤ 1`, any `|I'|`-term
Type II mixing inequality `mix2SetIneq b I' hI'` is valid on the `(|I'| - 1)`-th mixed-integer
split closure of `mixingSetLP_relaxed b` (hence has rank at most `|I'| - 1`). -/
theorem mix2SetIneq_valid_on_iterSplitClosure_relaxed {n : ℕ} {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    ∀ (k : ℕ) (I' : Finset (Fin n)) (hI' : I'.Nonempty), I'.card = k →
      ∀ x ∈ iterClosure (mixedSplitClosure (mixingIntVars n)) (k - 1) (mixingSetLP_relaxed b),
        (mix2SetIneq b I' hI').Satisfies x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro I' hI' hcard x hx
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have : k = 0 := by omega
      subst this
      exact False.elim (Finset.Nonempty.ne_empty hI' (Finset.card_eq_zero.mp hcard))
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      have hx_row : b i ≤ x 0 + x i.succ := hx i
      have hfil : ({i} : Finset (Fin n)).filter (· < i) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]; rintro rfl; exact lt_irrefl q
      change (mix2SetIneq b {i} _).rhs ≤ (mix2SetIneq b {i} _).coeff ⬝ᵥ x
      simp only [mix2SetIneq, Finset.max'_singleton, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, one_mul]
      have hsum : ∑ r : Fin n, mix2SetZCoeff b {i} (Finset.singleton_nonempty i) r * x r.succ =
          x i.succ := by
        rw [Finset.sum_eq_single i]
        · simp [mix2SetZCoeff, hfil]
        · intro r _ hne; simp [mix2SetZCoeff, hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hsum]; exact hx_row
    · have hk1 : k - 1 = (k - 2) + 1 := by omega
      have hsub_iter : iterClosure (mixedSplitClosure (mixingIntVars n)) (k - 1)
            (mixingSetLP_relaxed b) =
          mixedSplitClosure (mixingIntVars n)
            (iterClosure (mixedSplitClosure (mixingIntVars n)) (k - 2) (mixingSetLP_relaxed b)) := by
        rw [hk1]; rfl
      rw [hsub_iter] at hx
      let i₀ := I'.min' hI'
      have hi₀_mem : i₀ ∈ I' := Finset.min'_mem I' hI'
      let I1 := I'.erase i₀
      have hI1 : I1.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀_mem, hcard]; omega)
      let i₁ := I1.min' hI1
      have hi₁_mem1 : i₁ ∈ I1 := Finset.min'_mem I1 hI1
      have hi₁_mem : i₁ ∈ I' := Finset.erase_subset _ _ hi₁_mem1
      have hi₀_ne_i₁ : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁_mem1).1.symm
      have hi₀_lt_i₁ : i₀ < i₁ := lt_of_le_of_ne (Finset.min'_le I' i₁ hi₁_mem) hi₀_ne_i₁
      let π : Fin (n + 1) → ℤ := fun c =>
        if c = i₁.succ then 1 else if c = i₀.succ then -1 else 0
      have hπ : ∀ c ∉ mixingIntVars n, π c = 0 := by
        intro c hc; rw [eq_zero_of_not_mem_mixingIntVars hc]; simp [π, (Fin.succ_ne_zero _).symm]
      have hdot_eval : ∀ y : Fin (n + 1) → ℚ, (intDot π y : ℚ) = y i₁.succ - y i₀.succ := by
        intro y; simp only [intDot, π]
        have hne_succ : i₁.succ ≠ i₀.succ := fun h => hi₀_ne_i₁ (Fin.succ_injective _ h).symm
        rw [sum_pair_eq i₁.succ i₀.succ hne_succ _ (fun c hc1 hc0 => by simp [hc1, hc0])]
        simp [hne_succ.symm]; ring
      have hbelow0 : I'.filter (· < i₀) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hq hlt; exact absurd hlt (not_lt_of_ge (Finset.min'_le I' q hq))
      refine geIneq_valid_on_mixedSplitClosure_of_branches hπ 0 (fun y hy hle => ?_)
        (fun y hy hge => ?_) x hx
      · have hy_ge : y i₁.succ ≤ y i₀.succ := by push_cast at hle; linarith [hdot_eval y]
        have hI1_card : I1.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hi₀_mem
        have hI1_eq : I1.card - 1 = k - 2 := by rw [Finset.card_erase_of_mem hi₀_mem, hcard]; omega
        have hy_I1 := ih I1.card hI1_card I1 hI1 rfl y (hI1_eq ▸ hy)
        have hmax_eq : I1.max' hI1 = I'.max' hI' := by
          apply le_antisymm
          · exact Finset.max'_le _ _ _ fun q hq => Finset.le_max' _ _ (Finset.erase_subset _ _ hq)
          · have hm_mem : I'.max' hI' ∈ I' := Finset.max'_mem I' hI'
            have hm_ne : I'.max' hI' ≠ i₀ :=
              ne_of_gt (lt_of_lt_of_le hi₀_lt_i₁ (Finset.le_max' I' i₁ hi₁_mem))
            exact Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hm_ne, hm_mem⟩)
        obtain ⟨_, hc1, _, _, hrest⟩ := mix1SetZCoeff_erase_min b I' hI' i₀ rfl hI1 i₁ rfl
        have h2c0 : mix2SetZCoeff b I' hI' i₀ = b i₀ + 1 - b (I'.max' hI') := by
          simp [mix2SetZCoeff, hi₀_mem, hbelow0]
        have h2c1 : mix2SetZCoeff b I' hI' i₁ = b i₁ - b i₀ := by
          rw [mix2SetZCoeff_eq_mix1_of_lt b I' hI' hi₀_mem hi₀_lt_i₁, hc1]
        have h2_10 : mix2SetZCoeff b I1 hI1 i₀ = 0 := by simp [mix2SetZCoeff, Finset.notMem_erase i₀ I', I1]
        have h2_11 : mix2SetZCoeff b I1 hI1 i₁ = b i₁ + 1 - b (I'.max' hI') := by
          have hfil : I1.filter (· < i₁) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hq hlt; exact absurd hlt (not_lt_of_ge (Finset.min'_le I1 q hq))
          simp [mix2SetZCoeff, hi₁_mem1, hfil, hmax_eq]
        have hdiff : (mix2SetIneq b I' hI').coeff ⬝ᵥ y - (mix2SetIneq b I1 hI1).coeff ⬝ᵥ y =
            (b i₀ + 1 - b (I'.max' hI')) * (y i₀.succ - y i₁.succ) := by
          simp only [mix2SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have hsum_diff : (∑ r : Fin n, mix2SetZCoeff b I' hI' r * y r.succ) -
              ∑ r : Fin n, mix2SetZCoeff b I1 hI1 r * y r.succ =
              ∑ r : Fin n, (mix2SetZCoeff b I' hI' r - mix2SetZCoeff b I1 hI1 r) * y r.succ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ => by ring
          have hpair : ∑ r : Fin n, (mix2SetZCoeff b I' hI' r - mix2SetZCoeff b I1 hI1 r) * y r.succ =
              (mix2SetZCoeff b I' hI' i₀ - mix2SetZCoeff b I1 hI1 i₀) * y i₀.succ +
              (mix2SetZCoeff b I' hI' i₁ - mix2SetZCoeff b I1 hI1 i₁) * y i₁.succ := by
            refine sum_pair_eq i₀ i₁ hi₀_ne_i₁ _ fun r hr0 hr1 => ?_
            by_cases hr_lt : r < i₀
            · have hrn1 : r ∉ I' := fun h => not_lt_of_ge (Finset.min'_le I' r h) hr_lt
              have hrn2 : r ∉ I1 := fun h => hrn1 (Finset.erase_subset _ _ h)
              simp [mix2SetZCoeff, hrn1, hrn2]
            · have hr0' : i₀ < r := lt_of_le_of_ne (le_of_not_gt hr_lt) hr0.symm
              rcases lt_or_gt_of_ne hr1.symm with hlt1 | hlt1
              · rw [mix2SetZCoeff_eq_mix1_of_lt b I' hI' hi₀_mem hr0',
                  mix2SetZCoeff_eq_mix1_of_lt b I1 hI1 hi₁_mem1 hlt1, hrest r hr0 hr1, sub_self, zero_mul]
              · have hrn2 : r ∉ I1 := fun h => not_lt_of_ge (Finset.min'_le I1 r h) hlt1
                have hrn1 : r ∉ I' := fun h => hrn2 (Finset.mem_erase.mpr ⟨hr0, h⟩)
                simp [mix2SetZCoeff, hrn1, hrn2]
          rw [h2c0, h2c1, h2_10, h2_11] at hpair
          linarith
        change (mix2SetIneq b I1 hI1).rhs ≤ (mix2SetIneq b I1 hI1).coeff ⬝ᵥ y at hy_I1
        change (mix2SetIneq b I' hI').rhs ≤ (mix2SetIneq b I' hI').coeff ⬝ᵥ y
        dsimp only [mix2SetIneq] at hdiff
        simp only [mix2SetIneq, hmax_eq] at hy_I1 ⊢
        have hmul : 0 ≤ (b i₀ + 1 - b (I'.max' hI')) * (y i₀.succ - y i₁.succ) :=
          mul_nonneg (by linarith [hb_pos i₀, hb_le1 (I'.max' hI')]) (by linarith)
        linarith
      · have hy_succ : y i₀.succ + 1 ≤ y i₁.succ := by push_cast at hge; linarith [hdot_eval y]
        have hy_LP : y ∈ mixingSetLP_relaxed b :=
          iterMixedSplitClosure_antitone (mixingIntVars n) (mixingSetLP_relaxed b)
            (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
              (mixingSetLP_relaxed_isRationalPolyhedron b)) (Nat.zero_le (k - 2)) hy
        let drops := I'.filter fun t => i₁ < t ∧ y t.succ < y i₁.succ
        by_cases hdrops : drops.Nonempty
        · let t := drops.min' hdrops
          have ht_drop : t ∈ drops := Finset.min'_mem drops hdrops
          have ht_I' : t ∈ I' := (Finset.mem_filter.mp ht_drop).1
          have hi₁_lt_t : i₁ < t := (Finset.mem_filter.mp ht_drop).2.1
          have ht_lt_y : y t.succ < y i₁.succ := (Finset.mem_filter.mp ht_drop).2.2
          have hi₀_lt_t : i₀ < t := lt_trans hi₀_lt_i₁ hi₁_lt_t
          let S := insert i₀ (I'.filter (t ≤ ·))
          have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_insert_self _ _⟩
          have hS_sub : S ⊆ I' := fun q hq => (Finset.mem_insert.mp hq).elim
            (fun h => h ▸ hi₀_mem) (fun h => (Finset.mem_filter.mp h).1)
          have hi₁_not_S : i₁ ∉ S := by
            simp only [S, Finset.mem_insert, Finset.mem_filter, not_or, not_and]
            exact ⟨hi₀_ne_i₁.symm, fun _ hle => not_lt_of_ge hle hi₁_lt_t⟩
          have hS_card : S.card < k := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hS_sub, fun heq => hi₁_not_S (heq ▸ hi₁_mem)⟩)
          have hS_le : S.card - 1 ≤ k - 2 := by omega
          have hy_S_mem : y ∈ iterClosure (mixedSplitClosure (mixingIntVars n)) (S.card - 1)
              (mixingSetLP_relaxed b) :=
            iterMixedSplitClosure_antitone (mixingIntVars n) (mixingSetLP_relaxed b)
              (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
                (mixingSetLP_relaxed_isRationalPolyhedron b)) hS_le hy
          have hy_S := ih S.card hS_card S hS_ne rfl y hy_S_mem
          have hmax_S : S.max' hS_ne = I'.max' hI' := by
            apply le_antisymm
            · exact Finset.max'_le _ _ _ fun q hq => Finset.le_max' _ _ (hS_sub hq)
            · have hm_mem : I'.max' hI' ∈ I' := Finset.max'_mem I' hI'
              exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨hm_mem, Finset.le_max' I' t ht_I'⟩))
          have hge_y : ∀ r ∈ I', i₀ < r → r ≤ t → y t.succ ≤ y r.succ := by
            intro r hrI hr0 hrt
            rcases eq_or_lt_of_le hrt with rfl | hlt_t
            · exact le_refl _
            · by_cases hr1 : r = i₁
              · rw [hr1]; exact ht_lt_y.le
              · have hi₁_lt_r : i₁ < r := by
                  by_contra hle
                  have hr_lt_i₁ : r < i₁ := lt_of_le_of_ne (le_of_not_gt hle) hr1
                  have hrI1 : r ∈ I1 := Finset.mem_erase.mpr ⟨(ne_of_lt hr0).symm, hrI⟩
                  exact not_lt_of_ge (Finset.min'_le I1 r hrI1) hr_lt_i₁
                have hr_not_drop : r ∉ drops := fun h =>
                  not_lt_of_ge (Finset.min'_le drops r h) hlt_t
                simp only [drops, Finset.mem_filter, not_and, not_lt] at hr_not_drop
                exact le_trans ht_lt_y.le (hr_not_drop hrI hi₁_lt_r)
          have htail := mix1_tail_sum_ge b hb_pos hb_mono I' hI' i₀ rfl ht_I' hi₀_lt_t y hge_y
          have h2eq1 : ∀ (T : Finset (Fin n)) (hT : T.Nonempty) (hi₀T : i₀ ∈ T)
              (hmin : ∀ q ∈ T, i₀ ≤ q),
              ∑ r : Fin n, mix2SetZCoeff b T hT r * y r.succ =
                (1 - b (T.max' hT)) * y i₀.succ + ∑ r : Fin n, mix1SetZCoeff b T r * y r.succ := by
            intro T hT hi₀T hmin
            have hT0 : T.filter (· < i₀) = ∅ := by
              ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hq hlt; exact absurd hlt (not_lt_of_ge (hmin q hq))
            have hdiff : ∀ r : Fin n, mix2SetZCoeff b T hT r * y r.succ =
                mix1SetZCoeff b T r * y r.succ +
                (if r = i₀ then (1 - b (T.max' hT)) * y i₀.succ else 0) := by
              intro r
              by_cases hri : r = i₀
              · subst hri; simp [mix2SetZCoeff, mix1SetZCoeff, hi₀T, hT0]; ring
              · simp only [hri, ↓reduceIte, add_zero]
                by_cases hrT : r ∈ T
                · have hne : (T.filter (· < r)).Nonempty :=
                    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀T, lt_of_le_of_ne (hmin r hrT) (Ne.symm hri)⟩⟩
                  simp [mix2SetZCoeff, mix1SetZCoeff, hrT, hne]
                · simp [mix2SetZCoeff, mix1SetZCoeff, hrT]
            rw [Finset.sum_congr rfl fun r _ => hdiff r, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp [Finset.mem_univ]
            ring
          have hS_min : ∀ q ∈ S, i₀ ≤ q := fun q hq => (Finset.mem_insert.mp hq).elim
            (fun h => h ▸ le_refl _) (fun h => le_trans hi₀_lt_t.le (Finset.mem_filter.mp h).2)
          change (mix2SetIneq b S hS_ne).rhs ≤ (mix2SetIneq b S hS_ne).coeff ⬝ᵥ y at hy_S
          change (mix2SetIneq b I' hI').rhs ≤ (mix2SetIneq b I' hI').coeff ⬝ᵥ y
          simp only [mix2SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            one_mul] at hy_S ⊢
          rw [h2eq1 I' hI' hi₀_mem (fun q hq => Finset.min'_le I' q hq),
            h2eq1 S hS_ne (Finset.mem_insert_self _ _) hS_min, hmax_S] at *
          linarith
        · have hy_all : ∀ r ∈ I', i₀ < r → y i₀.succ + 1 ≤ y r.succ := by
            intro r hrI hr0
            by_cases hr1 : r = i₁
            · rw [hr1]; exact hy_succ
            · have hi₁_lt_r : i₁ < r := by
                by_contra hle
                have hr_lt_i₁ : r < i₁ := lt_of_le_of_ne (le_of_not_gt hle) hr1
                have hrI1 : r ∈ I1 := Finset.mem_erase.mpr ⟨(ne_of_lt hr0).symm, hrI⟩
                exact not_lt_of_ge (Finset.min'_le I1 r hrI1) hr_lt_i₁
              have hr_not_drop : r ∉ drops := fun h => hdrops ⟨r, h⟩
              simp only [drops, Finset.mem_filter, not_and, not_lt] at hr_not_drop
              exact le_trans hy_succ (hr_not_drop hrI hi₁_lt_r)
          have hy_row0 : b i₀ ≤ y 0 + y i₀.succ := hy_LP i₀
          have hc0 : mix2SetZCoeff b I' hI' i₀ = b i₀ + 1 - b (I'.max' hI') := by
            simp [mix2SetZCoeff, hi₀_mem, hbelow0]
          have htail_ge : (b (I'.max' hI') - b i₀) * (y i₀.succ + 1) ≤
              ∑ r ∈ Finset.univ.filter (i₀ < ·), mix2SetZCoeff b I' hI' r * y r.succ := by
            have hsum_gt_eq : ∑ r ∈ Finset.univ.filter (i₀ < ·), mix2SetZCoeff b I' hI' r =
                b (I'.max' hI') - b i₀ := by
              rw [← sum_mix1SetZCoeff_gt b I' hI' hi₀_mem]
              refine Finset.sum_congr rfl fun r hr => ?_
              exact mix2SetZCoeff_eq_mix1_of_lt b I' hI' hi₀_mem (Finset.mem_filter.mp hr).2
            have h1 : (b (I'.max' hI') - b i₀) * (y i₀.succ + 1) =
                ∑ r ∈ Finset.univ.filter (i₀ < ·), mix2SetZCoeff b I' hI' r * (y i₀.succ + 1) := by
              rw [← Finset.sum_mul, hsum_gt_eq]
            rw [h1]
            refine Finset.sum_le_sum fun r hr => ?_
            by_cases hrI : r ∈ I'
            · exact mul_le_mul_of_nonneg_left (hy_all r hrI (Finset.mem_filter.mp hr).2)
                (mix2SetZCoeff_nonneg hb_pos hb_le1 hb_mono I' hI' r)
            · simp [mix2SetZCoeff, hrI]
          have hsum_all : ∑ r : Fin n, mix2SetZCoeff b I' hI' r * y r.succ =
              (b i₀ + 1 - b (I'.max' hI')) * y i₀.succ +
                ∑ r ∈ Finset.univ.filter (i₀ < ·), mix2SetZCoeff b I' hI' r * y r.succ := by
            have p1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ≤ i₀)
              (fun r => mix2SetZCoeff b I' hI' r * y r.succ)
            have hnot : (Finset.univ.filter fun r : Fin n => ¬ r ≤ i₀) =
                Finset.univ.filter (i₀ < ·) := by ext r; simp [not_le]
            have hle0 : ∑ r ∈ Finset.univ.filter (· ≤ i₀), mix2SetZCoeff b I' hI' r * y r.succ =
                (b i₀ + 1 - b (I'.max' hI')) * y i₀.succ := by
              rw [Finset.sum_eq_single i₀]
              · rw [hc0]
              · intro r hr hne
                have hrlt : r < i₀ := lt_of_le_of_ne (Finset.mem_filter.mp hr).2 hne
                have hrnot : r ∉ I' := fun h => not_lt_of_ge (Finset.min'_le I' r h) hrlt
                simp [mix2SetZCoeff, hrnot]
              · intro hnot'; exact False.elim (hnot' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩))
            rw [hnot, hle0] at p1; linarith
          change (mix2SetIneq b I' hI').rhs ≤ (mix2SetIneq b I' hI').coeff ⬝ᵥ y
          simp only [mix2SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            one_mul]
          rw [hsum_all]
          linarith

end MixingRank

end PNP.DashG09MixingSeparationAndBasisCore
