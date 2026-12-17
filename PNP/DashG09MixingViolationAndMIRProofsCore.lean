/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DashG09MixingRankAndMIRProofCore
import PNP.DashG09MixingSeparationAndBasisCore
import PNP.RationalPolyhedronBitSizeCore

/-!
# Mixing Inequality MIR Derivations, Separation, & Proof Complexity (Dash & Günlük 2009)

This module formalizes the Appendix / Section 2.2 MIR multiplier derivations, Section 3
violation bounds and quadratic separation programs (`Mix-Sep-I` / `Mix-Sep-II`), and Section 5
cutting-plane proof length bounds of Sanjeeb Dash and Oktay Günlük, *"On Mixing Inequalities:
Rank, Closure, and Cutting-Plane Proofs"*, *SIAM J. Optim.* **20**(2):1090–1109 (2009),
`doi:10.1137/080735473` (Optimization Online `2008/09/2084`), strictly over `ℚ`, `ℤ`, and `ℕ`:

1. **Explicit MIR Multiplier Derivations (`Appendix` & `Section 2.2`):**
   - `mix1_appendix_mir_derivation` and `mix2_mir_derivation` derive `mix1_{0..n-1}` and
     `mix2_{0..n-1}` via explicit telescoping multipliers.
2. **Violation Bounds & Separation (`Section 3`):**
   - `lemma3_1_mix1_violation_le`, `lemma3_1_mix2_violation_le`, tightness witnesses
     `lemma3_1_mix1_tight` and `lemma3_1_mix2_tight`, and `corollary3_2_mix1_violation_le`,
     `corollary3_2_mix2_violation_le`.
   - `MixSepSol`, `lemma3_3_mixSepI_equiv`, and `lemma3_4_mixSepII_equiv` (including the
     `β₀ = 0` cyclic shift).
3. **Quadratic MIR Cutting-Plane Proofs (`Section 5`):**
   - `theorem5_1_mix1_mirProof` (`n * (n + 1) / 2` steps) and `theorem5_1_mix2_mirProof`
     (`n * (n - 1) / 2` steps, using `n - j + 2` 1-indexed terms at `ineq(i, j)`).
   - `corollary5_2_mir_simulates_mixing`: parametric `O(∑ tᵢ²)` MIR simulation of mixing proofs.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.DashD21LatticeSplitClosuresCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.DashG09MixingSeparationAndBasisCore
open PNP.RationalPolyhedronBitSizeCore

namespace PNP.DashG09MixingViolationAndMIRProofsCore

/-! ## Section 1: Inequality List Helpers & Explicit Appendix / §2.2 MIR Derivations -/

section MirDerivations

/-- Matrix of coefficients for a list of `GeIneq n` inequalities. -/
def geIneqListMat {n : ℕ} (L : List (GeIneq n)) : Matrix (Fin L.length) (Fin n) ℚ :=
  Matrix.of fun r => L[r.val].coeff

/-- Vector of right-hand sides for a list of `GeIneq n` inequalities. -/
def geIneqListRhs {n : ℕ} (L : List (GeIneq n)) : Fin L.length → ℚ :=
  fun r => L[r.val].rhs

/-- Positive scalar multiple `c • ineq` (`c * coeff ⬝ x ≥ c * rhs`) of a `GeIneq`. -/
def scaleGeIneq {n : ℕ} (c : ℚ) (ineq : GeIneq n) : GeIneq n :=
  ⟨c • ineq.coeff, c * ineq.rhs⟩

/-- Scaling a `GeIneq` by a positive rational preserves satisfaction identically. -/
theorem scaleGeIneq_satisfies {n : ℕ} {c : ℚ} (hc : 0 < c) (ineq : GeIneq n)
    (x : Fin n → ℚ) : (scaleGeIneq c ineq).Satisfies x ↔ ineq.Satisfies x := by
  change c * ineq.rhs ≤ (c • ineq.coeff) ⬝ᵥ x ↔ ineq.rhs ≤ ineq.coeff ⬝ᵥ x
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_iff_right₀ hc

/-- Violation `rhs - coeff ⬝ᵥ x` of a `GeIneq n` at `x`. -/
def violGeIneq {n : ℕ} (ineq : GeIneq n) (x : Fin n → ℚ) : ℚ :=
  ineq.rhs - ineq.coeff ⬝ᵥ x

/-- A `GeIneq` is satisfied at `x` iff its violation is nonpositive. -/
theorem satisfies_iff_violGeIneq_nonpos {n : ℕ} (ineq : GeIneq n) (x : Fin n → ℚ) :
    ineq.Satisfies x ↔ violGeIneq ineq x ≤ 0 := by
  change ineq.rhs ≤ ineq.coeff ⬝ᵥ x ↔ ineq.rhs - ineq.coeff ⬝ᵥ x ≤ 0
  constructor <;> intro h <;> linarith

/-- Base inequality list `A_j ⬝ x ≥ b_j` for a matrix-vector pair `(A, b)`. -/
def baseIneqs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : List (GeIneq n) :=
  (List.finRange m).map fun j => ⟨A j, b j⟩

/-- `gePoly (geIneqListMat (baseIneqs A b)) (geIneqListRhs (baseIneqs A b)) = gePoly A b`. -/
theorem gePoly_baseIneqs_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    gePoly (geIneqListMat (baseIneqs A b)) (geIneqListRhs (baseIneqs A b)) = gePoly A b := by
  ext x
  have hlen : (baseIneqs A b).length = m := by simp [baseIneqs]
  have hget : ∀ (k : ℕ) (hk : k < (baseIneqs A b).length),
      (baseIneqs A b)[k] = ⟨A ⟨k, by omega⟩, b ⟨k, by omega⟩⟩ := by
    intro k hk; simp [baseIneqs]
  constructor
  · intro hx j
    have hj := hx ⟨j.val, by omega⟩
    simp only [geIneqListMat, geIneqListRhs, Matrix.mulVec, dotProduct, Matrix.of_apply] at hj
    rw [hget j.val (by omega)] at hj
    exact hj
  · intro hx r
    have hr := hx ⟨r.val, by omega⟩
    simp only [geIneqListMat, geIneqListRhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hget r.val r.isLt]
    exact hr

private theorem fin_sum_val_eq_sum_range {R : ℕ} (g : ℕ → ℚ) :
    (∑ r : Fin R, g r.val) = ∑ k ∈ Finset.range R, g k :=
  Finset.sum_bij (fun r _ => r.val) (fun r _ => Finset.mem_range.mpr r.isLt)
    (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

private theorem mix_tail_telescoping {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ)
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
      simp only [hcond]; rfl
    have hd1 : b ⟨q, hqn⟩ - b i₀ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega))))
    have hd2 : b ⟨q + 1, hpn⟩ - b i₀ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega))))
    rw [hstep]; field_simp; ring

/-- Evaluates `mix1SetIneq` / `mix2SetIneq` coefficients on tail subsets `{0, k..n-1}`,
`{1..n-1}`, and `Finset.univ` for `2 ≤ n`. -/
private theorem mixStep_tail_coeffs {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
    (∀ (k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n),
      let S := insert i₀ (Finset.univ.filter fun j : Fin n => k ≤ j.val)
      have hSne : S.Nonempty := ⟨i₀, Finset.mem_insert_self _ _⟩
      (mix1SetIneq b S hSne).rhs = b iLast ∧ (mix2SetIneq b S hSne).rhs = b iLast ∧
      (∀ j : Fin n, mix1SetZCoeff b S j =
        if j = i₀ then b i₀ else if j.val < k then 0
        else if j.val = k then b j - b i₀ else b j - b ⟨j.val - 1, by omega⟩) ∧
      (∀ j : Fin n, mix2SetZCoeff b S hSne j =
        if j = i₀ then b i₀ + 1 - b iLast else if j.val < k then 0
        else if j.val = k then b j - b i₀ else b j - b ⟨j.val - 1, by omega⟩)) ∧
    (let T := Finset.univ.filter fun j : Fin n => 1 ≤ j.val
     have hTne : T.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₁]⟩⟩
     (mix1SetIneq b T hTne).rhs = b iLast ∧ (mix2SetIneq b T hTne).rhs = b iLast ∧
     (∀ j : Fin n, mix1SetZCoeff b T j =
       if j = i₀ then 0 else if j = i₁ then b i₁ else b j - b ⟨j.val - 1, by omega⟩) ∧
     (∀ j : Fin n, mix2SetZCoeff b T hTne j =
       if j = i₀ then 0 else if j = i₁ then b i₁ + 1 - b iLast
       else b j - b ⟨j.val - 1, by omega⟩)) ∧
    ((mix1SetIneq b Finset.univ huniv).rhs = b iLast ∧
     (mix2SetIneq b Finset.univ huniv).rhs = b iLast ∧
     (∀ j : Fin n, mix1SetZCoeff b Finset.univ j =
       if j = i₀ then b i₀
       else b j - b ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) ∧
     (∀ j : Fin n, mix2SetZCoeff b Finset.univ huniv j =
       if j = i₀ then b i₀ + 1 - b iLast
       else b j - b ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)) := by
  intro i₀ i₁ iLast huniv
  refine ⟨?_, ?_, ?_⟩
  · intro k hk2 hkn S hSne
    have hmax : S.max' hSne = iLast := le_antisymm
      (Finset.max'_le _ _ _ fun q _ => show q.val ≤ n - 1 by have := q.isLt; omega)
      (Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k ≤ n - 1; omega⟩)))
    have h0 : S.filter (· < i₀) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hq; change q.val < 0 at hq; omega
    have hi0S : i₀ ∈ S := Finset.mem_insert_self _ _
    have hrest : ∀ j : Fin n, j ≠ i₀ →
        (j.val < k → j ∉ S) ∧
        (j.val = k → j ∈ S ∧ S.filter (· < j) = {i₀}) ∧
        (k < j.val → j ∈ S ∧ ∃ hne : (S.filter (· < j)).Nonempty,
          (S.filter (· < j)).max' hne = ⟨j.val - 1, by have := j.isLt; omega⟩) := by
      intro j hj0
      have hjn := j.isLt
      refine ⟨fun hjlt => ?_, fun hjeq => ?_, fun hklt => ?_⟩
      · simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_le]; exact ⟨hj0, hjlt⟩
      · refine ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), ?_⟩
        ext q; simp only [Finset.mem_filter, S, Finset.mem_insert, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨hq, hqj⟩ => hq.elim id (fun hq' => by
          exfalso; have : q.val < j.val := hqj; omega),
          fun hq => ⟨Or.inl hq, Fin.lt_def.mpr (by rw [hq]; change 0 < j.val; omega)⟩⟩
      · have hjS : j ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hp : (⟨j.val - 1, by omega⟩ : Fin n) ∈ S.filter (· < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k ≤ j.val - 1; omega⟩),
            Fin.lt_def.mpr (by change j.val - 1 < j.val; omega)⟩
        refine ⟨hjS, ⟨_, hp⟩, le_antisymm (Finset.max'_le _ _ _ fun q hq => by
          have : q.val < j.val := (Finset.mem_filter.mp hq).2; change q.val ≤ j.val - 1; omega)
          (Finset.le_max' _ _ hp)⟩
    refine ⟨by simp [mix1SetIneq, hmax], by simp [mix2SetIneq, hmax], fun j => ?_, fun j => ?_⟩
    · by_cases hj0 : j = i₀
      · subst hj0; simp [mix1SetZCoeff, hi0S, h0]
      · obtain ⟨h1, h2, h3⟩ := hrest j hj0
        by_cases hjlt : j.val < k
        · simp [hj0, hjlt, mix1SetZCoeff, h1 hjlt]
        · by_cases hjeq : j.val = k
          · obtain ⟨hjS, hfil⟩ := h2 hjeq
            simp [hj0, hjeq, mix1SetZCoeff, hjS, hfil]
          · obtain ⟨hjS, hne, hmx⟩ := h3 (by omega)
            simp [hj0, hjlt, hjeq, mix1SetZCoeff, hjS, hne, hmx]
    · by_cases hj0 : j = i₀
      · subst hj0; simp [mix2SetZCoeff, hi0S, h0, hmax]
      · obtain ⟨h1, h2, h3⟩ := hrest j hj0
        by_cases hjlt : j.val < k
        · simp [hj0, hjlt, mix2SetZCoeff, h1 hjlt]
        · by_cases hjeq : j.val = k
          · obtain ⟨hjS, hfil⟩ := h2 hjeq
            simp [hj0, hjeq, mix2SetZCoeff, hjS, hfil]
          · obtain ⟨hjS, hne, hmx⟩ := h3 (by omega)
            simp [hj0, hjlt, hjeq, mix2SetZCoeff, hjS, hne, hmx]
  · intro T hTne
    have hmax : T.max' hTne = iLast := le_antisymm
      (Finset.max'_le _ _ _ fun q _ => show q.val ≤ n - 1 by have := q.isLt; omega)
      (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 1 ≤ n - 1; omega⟩))
    have h0 : i₀ ∉ T := by simp [T, i₀]
    have h1_fil : T.filter (· < i₁) = ∅ := by
      ext q; simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro _ hq; change q.val < 1 at hq; omega
    have hi1_mem : i₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₁]⟩
    have h2_mem : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ →
        j ∈ T ∧ ∃ hne : (T.filter (· < j)).Nonempty,
          (T.filter (· < j)).max' hne = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
      intro j hj0 hj1
      have hjn := j.isLt
      have hj2 : 2 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        omega
      have hp : (⟨j.val - 1, by omega⟩ : Fin n) ∈ T.filter (· < j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by change 1 ≤ j.val - 1; omega⟩,
          Fin.lt_def.mpr (by change j.val - 1 < j.val; omega)⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ⟨_, hp⟩, le_antisymm
        (Finset.max'_le _ _ _ fun q hq => by
          have : q.val < j.val := (Finset.mem_filter.mp hq).2; change q.val ≤ j.val - 1; omega)
        (Finset.le_max' _ _ hp)⟩
    refine ⟨by simp [mix1SetIneq, hmax], by simp [mix2SetIneq, hmax], fun j => ?_, fun j => ?_⟩
    · by_cases hj0 : j = i₀
      · subst hj0; simp [mix1SetZCoeff, h0]
      · by_cases hj1 : j = i₁
        · subst hj1; simp [mix1SetZCoeff, hi1_mem, h1_fil, hj0]
        · obtain ⟨hjT, hne, hmx⟩ := h2_mem j hj0 hj1
          simp [mix1SetZCoeff, hj0, hj1, hjT, hne, hmx]
    · by_cases hj0 : j = i₀
      · subst hj0; simp [mix2SetZCoeff, h0]
      · by_cases hj1 : j = i₁
        · subst hj1; simp [mix2SetZCoeff, hi1_mem, h1_fil, hmax, hj0]
        · obtain ⟨hjT, hne, hmx⟩ := h2_mem j hj0 hj1
          simp [mix2SetZCoeff, hj0, hj1, hjT, hne, hmx]
  · have hmax : (Finset.univ : Finset (Fin n)).max' huniv = iLast :=
      le_antisymm (Finset.max'_le _ _ _ fun q _ => show q.val ≤ n - 1 by have := q.isLt; omega)
        (Finset.le_max' _ _ (Finset.mem_univ _))
    have hfil0 : (Finset.univ : Finset (Fin n)).filter (· < i₀) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; intro hq; change q.val < 0 at hq; omega
    have hfil_succ : ∀ j : Fin n, j ≠ i₀ →
        ∃ hjne : ((Finset.univ : Finset (Fin n)).filter (· < j)).Nonempty,
          ((Finset.univ : Finset (Fin n)).filter (· < j)).max' hjne =
            ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
      intro j hj0
      have hjn := j.isLt
      have hjpos : 0 < j.val := by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · exact False.elim (hj0 (Fin.ext h))
        · exact h
      have hp : (⟨j.val - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter (· < j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by change j.val - 1 < j.val; omega)⟩
      exact ⟨⟨_, hp⟩, le_antisymm
        (Finset.max'_le _ _ _ fun q hq => by
          have : q.val < j.val := (Finset.mem_filter.mp hq).2; change q.val ≤ j.val - 1; omega)
        (Finset.le_max' _ _ hp)⟩
    refine ⟨by simp [mix1SetIneq, hmax], by simp [mix2SetIneq, hmax], fun j => ?_, fun j => ?_⟩
    · by_cases hj0 : j = i₀
      · subst hj0; simp [mix1SetZCoeff, hfil0]
      · obtain ⟨hjne, hmx⟩ := hfil_succ j hj0
        simp [mix1SetZCoeff, hj0, hjne, hmx]
    · by_cases hj0 : j = i₀
      · subst hj0; simp [mix2SetZCoeff, hfil0, hmax]
      · obtain ⟨hjne, hmx⟩ := hfil_succ j hj0
        simp [mix2SetZCoeff, hj0, hjne, hmx]

/-- Shared algebraic verification for Type I Appendix and Section 2.2 telescoping MIR derivations. -/
private theorem mix_shared_telescoping_core {n R : ℕ} (hn : 2 ≤ n) (hR : 2 ≤ R)
    {b : Fin n → ℚ} (ineqs : Fin R → GeIneq (n + 1)) (μ : Fin R → ℚ) (c₁ : ℚ)
    (hs_one : ∀ r : Fin R, (ineqs r).coeff 0 = 1)
    (hmu_sum_lt : ∑ r ∈ Finset.univ.filter (fun r : Fin R => r.val < R - 1), μ r = 1)
    (hmu_last : μ ⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = -1)
    (hz0_col : ∑ r : Fin R, (ineqs r).coeff (⟨0, by omega⟩ : Fin n).succ * μ r = c₁)
    (hz1_col : ∑ r : Fin R, (ineqs r).coeff (⟨1, by omega⟩ : Fin n).succ * μ r = -c₁)
    (hzj_col : ∀ j : Fin n, 2 ≤ j.val →
      ∑ r : Fin R, (ineqs r).coeff j.succ * μ r = 0)
    (hrhs_dot : ∑ r : Fin R, μ r * (ineqs r).rhs = -(b ⟨1, by omega⟩ - b ⟨0, by omega⟩)) :
    let M : Matrix (Fin R) (Fin (n + 1)) ℚ := Matrix.of fun r => (ineqs r).coeff
    let rhs : Fin R → ℚ := fun r => (ineqs r).rhs
    let lam : Fin R → ℚ := fun r => μ r / c₁
    c₁ ≠ 0 →
    (Mᵀ *ᵥ lam = Fin.cons 0 (fun j : Fin n =>
      if j = ⟨0, by omega⟩ then 1 else if j = ⟨1, by omega⟩ then -1 else 0)) ∧
    lam ⬝ᵥ rhs = -(b ⟨1, by omega⟩ - b ⟨0, by omega⟩) / c₁ := by
  intro M rhs lam hc1_ne
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hcol_mu : Mᵀ *ᵥ μ = Fin.cons 0 (fun j : Fin n =>
      if j = i₀ then c₁ else if j = i₁ then -c₁ else 0) := by
    ext d
    cases d using Fin.cases with
    | zero =>
      change ∑ r : Fin R, (ineqs r).coeff 0 * μ r = 0
      simp_rw [hs_one, one_mul]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin R))
        (fun r : Fin R => r.val < R - 1) μ
      have hnot : Finset.univ.filter (fun r : Fin R => ¬ r.val < R - 1) =
          {⟨R - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Finset.mem_singleton, Fin.ext_iff]; have := r.isLt; omega
      rw [← hpart, hnot, Finset.sum_singleton, hmu_sum_lt, hmu_last]; ring
    | succ j =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.cons_succ]
      by_cases hj0 : j = i₀
      · subst hj0; simpa [i₀] using hz0_col
      · by_cases hj1 : j = i₁
        · subst hj1; simpa [hj0, i₁] using hz1_col
        · have hjn := j.isLt
          have hj2 : 2 ≤ j.val := by
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            omega
          simp [hj0, hj1, hzj_col j hj2]
  have hlam_eq : lam = c₁⁻¹ • μ := by ext r; simp [lam, div_eq_inv_mul]
  have hcol_lam : Mᵀ *ᵥ lam = Fin.cons 0 (fun j : Fin n =>
      if j = i₀ then 1 else if j = i₁ then -1 else 0) := by
    rw [hlam_eq, Matrix.mulVec_smul, hcol_mu]
    ext d
    cases d using Fin.cases with
    | zero => simp
    | succ j =>
      by_cases hj0 : j = i₀ <;> by_cases hj1 : j = i₁ <;>
        simp [hj0, hj1, inv_mul_cancel₀ hc1_ne]
  refine ⟨hcol_lam, ?_⟩
  have hrhs' : μ ⬝ᵥ rhs = -(b ⟨1, by omega⟩ - b ⟨0, by omega⟩) := hrhs_dot
  rw [hlam_eq, smul_dotProduct, smul_eq_mul, hrhs']; ring

/-- Shared `IsMirMultiplier` witness once `Mᵀ *ᵥ lam` has unit jump at `(z₀, z₁)`. -/
private theorem isMirMultiplier_unitJump {n R : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin R) (Fin (n + 1)) ℚ} {lam : Fin R → ℚ}
    (hcol : Mᵀ *ᵥ lam = Fin.cons 0 (fun j : Fin n =>
      if j = ⟨0, by omega⟩ then 1 else if j = ⟨1, by omega⟩ then -1 else 0)) :
    IsMirMultiplier (mixingIntVars n) M lam := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi10 : i₁ ≠ i₀ := by simp [Fin.ext_iff, i₁, i₀]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · cases c using Fin.cases with
    | zero => exact False.elim ((mem_mixingIntVars.mp hc) rfl)
    | succ j =>
      rw [hcol]
      by_cases hj0 : j = i₀
      · refine ⟨1, ?_⟩; simp only [Fin.cons_succ]; rw [hj0]; dsimp only [i₀]; simp
      · by_cases hj1 : j = i₁
        · refine ⟨-1, ?_⟩; simp only [Fin.cons_succ]; rw [hj1]; dsimp only [i₀, i₁]
          simp [show (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff]]
        · refine ⟨0, ?_⟩; simp only [Fin.cons_succ]; simp [hj0, hj1, i₀, i₁]
  · have hc0 : c = 0 := by by_contra hne; exact hc (mem_mixingIntVars.mpr hne)
    subst hc0; rw [hcol]; simp

/-- The `n + 1` inequalities `(M₀ .. M_n)` used in the Appendix MIR derivation of
`mix1SetIneq b Finset.univ`: `s + z₀ ≥ b₀`, `s + b₀ z₀ ≥ b₀`, `mix1_{0, k..n-1}`, and
`mix1_{1..n-1}`. -/
def mix1StepIneq {n : ℕ} (b : Fin n → ℚ) (hn : 2 ≤ n) (r : Fin (n + 1)) : GeIneq (n + 1) :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  if h0 : r.val = 0 then ⟨Fin.cons 1 (fun j => if j = i₀ then 1 else 0), b i₀⟩
  else if h1 : r.val = 1 then mix1SetIneq b {i₀} (Finset.singleton_nonempty i₀)
  else if hlt : r.val < n then
    mix1SetIneq b (insert i₀ (Finset.univ.filter fun j : Fin n => r.val ≤ j.val))
      ⟨i₀, Finset.mem_insert_self _ _⟩
  else
    mix1SetIneq b (Finset.univ.filter fun j : Fin n => 1 ≤ j.val)
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₁]⟩⟩

/-- Appendix telescoping weights `μ₀ .. μ_n` before dividing by `b₁`. -/
def mix1AppendixMu {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ) (r : Fin (n + 1)) : ℚ :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  if r.val = 0 then (b i₁ - b i₀) / (1 - b i₀)
  else if r.val = 1 then (b i₁ - b i₀) * (1 / (b iLast - b i₀) - 1 / (1 - b i₀))
  else if hlt : r.val < n then
    (b i₁ - b i₀) * (1 / (b ⟨r.val - 1, by omega⟩ - b i₀) - 1 / (b ⟨r.val, hlt⟩ - b i₀))
  else -1

private theorem mix1StepIneq_eval {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ) (r : Fin (n + 1)) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let iLast : Fin n := ⟨n - 1, by omega⟩
    (mix1StepIneq b hn r).coeff 0 = 1 ∧
    (mix1StepIneq b hn r).rhs = (if r.val = 0 ∨ r.val = 1 then b i₀ else b iLast) ∧
    (mix1StepIneq b hn r).coeff i₀.succ =
      (if r.val = 0 then 1 else if r.val < n then b i₀ else 0) ∧
    (mix1StepIneq b hn r).coeff i₁.succ = (if r.val = n then b i₁ else 0) ∧
    (∀ j : Fin n, 2 ≤ j.val → (mix1StepIneq b hn r).coeff j.succ =
      if r.val = j.val then b j - b i₀
      else if (2 ≤ r.val ∧ r.val < j.val) ∨ r.val = n then
        b j - b ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      else 0) := by
  intro i₀ i₁ iLast
  have hrlt_succ := r.isLt
  obtain ⟨htail, hlast, _⟩ := mixStep_tail_coeffs hn b
  have h1_zcoeff : ∀ j : Fin n,
      mix1SetZCoeff b {i₀} j = if j = i₀ then b i₀ else 0 := by
    intro j
    have hfil : ({i₀} : Finset (Fin n)).filter (· < i₀) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro rfl; exact lt_irrefl _
    by_cases hj : j = i₀ <;> simp [mix1SetZCoeff, hj, hfil]
  refine ⟨by dsimp only [mix1StepIneq]; split_ifs <;> rfl, ?_, ?_, ?_, ?_⟩
  · by_cases hr0 : r.val = 0
    · simp [mix1StepIneq, hr0, i₀]
    · by_cases hr1 : r.val = 1
      · simp [mix1StepIneq, mix1SetIneq, Finset.max'_singleton, hr1, i₀]
      · by_cases hrlt : r.val < n
        · obtain ⟨h1, _, _, _⟩ := htail r.val (by omega) hrlt
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte]
          rw [h1]; simp [iLast]
        · obtain ⟨h1, _, _, _⟩ := hlast
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte]
          rw [h1]; simp [iLast]
  · by_cases hr0 : r.val = 0
    · simp only [mix1StepIneq, hr0, ↓reduceDIte, Fin.cons_succ]; dsimp only [i₀]; simp
    · by_cases hr1 : r.val = 1
      · simp only [mix1StepIneq, hr1, ↓reduceDIte, one_ne_zero, mix1SetIneq, Fin.cons_succ,
          ↓reduceIte, show (1 : ℕ) < n by omega]
        rw [h1_zcoeff]; simp [i₀]
      · by_cases hrlt : r.val < n
        · obtain ⟨_, _, hc1, _⟩ := htail r.val (by omega) hrlt
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte, mix1SetIneq, Fin.cons_succ]
          rw [hc1 ⟨0, by omega⟩]; simp [i₀]
        · obtain ⟨_, _, hc1, _⟩ := hlast
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte, mix1SetIneq, Fin.cons_succ]
          rw [hc1 ⟨0, by omega⟩]; simp
  · have hi10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    by_cases hr0 : r.val = 0
    · simp only [mix1StepIneq, hr0, ↓reduceDIte, Fin.cons_succ]
      dsimp only [i₀, i₁]; simp [hi10, show (0 : ℕ) ≠ n by omega]
    · by_cases hr1 : r.val = 1
      · simp only [mix1StepIneq, hr1, ↓reduceDIte, one_ne_zero, mix1SetIneq, Fin.cons_succ]
        rw [h1_zcoeff]; dsimp only [i₀, i₁]; simp [hi10, show (1 : ℕ) ≠ n by omega]
      · by_cases hrlt : r.val < n
        · obtain ⟨_, _, hc1, _⟩ := htail r.val (by omega) hrlt
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte, mix1SetIneq, Fin.cons_succ]
          rw [hc1 ⟨1, by omega⟩]
          have h1lt : (⟨1, by omega⟩ : Fin n).val < r.val := by change 1 < r.val; omega
          simp [hi10, h1lt, show r.val ≠ n by omega]
        · obtain ⟨_, _, hc1, _⟩ := hlast
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte, mix1SetIneq, Fin.cons_succ]
          rw [hc1 ⟨1, by omega⟩]; simp [hi10, show r.val = n by omega, i₁]
  · intro j hj2
    have hjn := j.isLt
    have hj0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    have hj1 : j ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    by_cases hr0 : r.val = 0
    · simp only [mix1StepIneq, hr0, ↓reduceDIte, Fin.cons_succ]
      dsimp only [i₀]; simp [hj0, show (0 : ℕ) ≠ j.val by omega, show (0 : ℕ) ≠ n by omega]
    · by_cases hr1 : r.val = 1
      · simp only [mix1StepIneq, hr1, ↓reduceDIte, one_ne_zero, mix1SetIneq, Fin.cons_succ]
        rw [h1_zcoeff]; dsimp only [i₀]
        simp [hj0, show (1 : ℕ) ≠ j.val by omega, show (1 : ℕ) ≠ n by omega]
      · by_cases hrlt : r.val < n
        · obtain ⟨_, _, hc1, _⟩ := htail r.val (by omega) hrlt
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte, mix1SetIneq, Fin.cons_succ]
          rw [hc1 j]; simp only [hj0, ↓reduceIte, i₀]
          by_cases hlt : j.val < r.val
          · have h1 : r.val ≠ j.val := by omega
            have h2 : ¬ ((2 ≤ r.val ∧ r.val < j.val) ∨ r.val = n) := by omega
            simp only [hlt, ↓reduceIte, h1, h2]
          · by_cases heq : j.val = r.val
            · simp only [heq, lt_irrefl, ↓reduceIte]
            · have h1 : r.val ≠ j.val := by omega
              have h2 : (2 ≤ r.val ∧ r.val < j.val) ∨ r.val = n := Or.inl ⟨by omega, by omega⟩
              simp only [hlt, heq, h1, h2, ↓reduceIte]
        · obtain ⟨_, _, hc1, _⟩ := hlast
          simp only [mix1StepIneq, hr0, hr1, hrlt, ↓reduceDIte, mix1SetIneq, Fin.cons_succ]
          rw [hc1 j]
          have hnr : r.val = n := by omega
          simp [hj0, hj1, hnr, show n ≠ j.val by omega]

/-- **Appendix MIR Derivation (`DashG09`, Appendix):** For `n ≥ 2` and `0 < b₀ < ... < b_{n-1} ≤ 1`,
`mix1SetIneq b Finset.univ` is a positive scaling (`b₁ • mirIneq`) of a single MIR inequality
derived from `mix1StepIneq b hn`. -/
theorem mix1_appendix_mir_derivation {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    let i₁ : Fin n := ⟨1, by omega⟩
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun r => (mix1StepIneq b hn r).coeff
    let rhs : Fin (n + 1) → ℚ := fun r => (mix1StepIneq b hn r).rhs
    let lam : Fin (n + 1) → ℚ := fun r => mix1AppendixMu hn b r / b i₁
    IsMirMultiplier (mixingIntVars n) M lam ∧
    scaleGeIneq (b i₁) (mirIneq M rhs lam) =
      mix1SetIneq b Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ := by
  intro i₁ M rhs lam
  let i₀ : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let μ := mix1AppendixMu hn b
  let muAt : ℕ → ℚ := fun k => if hk : k < n + 1 then μ ⟨k, hk⟩ else 0
  have hmuAt : ∀ r : Fin (n + 1), μ r = muAt r.val := fun r => by
    simp only [muAt, r.isLt, ↓reduceDIte]
  have hb0_lt1 : b i₀ < 1 := lt_of_lt_of_le (hb_mono (Fin.mk_lt_mk.mpr (by omega))) (hb_le1 i₁)
  have h1b0 : 1 - b i₀ ≠ 0 := by linarith
  have hbL0_pos : 0 < b iLast - b i₀ := sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hb1_pos : 0 < b i₁ := hb_pos i₁
  have hb1_ne : b i₁ ≠ 0 := hb1_pos.ne'
  have hmu0_eq : muAt 0 = (b i₁ - b i₀) / (1 - b i₀) := by
    simp [muAt, μ, mix1AppendixMu, i₀, i₁]
  have hmu1_eq : muAt 1 = (b i₁ - b i₀) * (1 / (b iLast - b i₀) - 1 / (1 - b i₀)) := by
    have hmu1 : muAt 1 = μ ⟨1, by omega⟩ := by simp only [muAt, show 1 < n + 1 by omega, ↓reduceDIte]
    simp [hmu1, μ, mix1AppendixMu, one_ne_zero, i₀, i₁, iLast]
  have hmun_eq : muAt n = -1 := by
    simp [muAt, μ, mix1AppendixMu, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hmu_tail : ∀ (p : ℕ), 1 ≤ p → ∀ (hpn : p < n),
      (∑ k ∈ Finset.range (p + 1), if 2 ≤ k then muAt k else 0) =
        1 - (b i₁ - b i₀) / (b ⟨p, hpn⟩ - b i₀) := by
    intro p hp1 hpn
    rw [← mix_tail_telescoping hn b hb_mono p hp1 hpn]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < p + 1 := Finset.mem_range.mp hk
    by_cases hk2 : 2 ≤ k
    · have hkn : k < n := by omega
      have hmuk : muAt k = μ ⟨k, by omega⟩ := by
        simp only [muAt, show k < n + 1 by omega, ↓reduceDIte]
      simp [hmuk, μ, mix1AppendixMu, show k ≠ 0 by omega, show k ≠ 1 by omega, hk2, hkn]
    · simp [hk2]
  have hmu_sum_init : muAt 0 + muAt 1 = (b i₁ - b i₀) / (b iLast - b i₀) := by
    rw [hmu0_eq, hmu1_eq]; field_simp [h1b0, hbL0_pos.ne']; ring
  have hmu_sum_lt : ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val < n), μ r = 1 := by
    have hflt : (∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val < n), μ r) =
        ∑ r : Fin (n + 1), if r.val < n then muAt r.val else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => hmuAt r
    rw [hflt, fin_sum_val_eq_sum_range (fun k => if k < n then muAt k else 0)]
    have hn1 : n + 1 = ((n - 1) + 1) + 1 := by omega
    rw [hn1, Finset.sum_range_succ]
    simp only [show ¬ ((n - 1) + 1 < n) by omega, ↓reduceIte, add_zero]
    have hfn : ∀ k ∈ Finset.range ((n - 1) + 1),
        (if k < n then muAt k else 0) =
        (if k = 0 then muAt 0 else 0) + (if k = 1 then muAt 1 else 0) +
          (if 2 ≤ k then muAt k else 0) := fun k hk => by
      have hklt : k < n := by have := Finset.mem_range.mp hk; omega
      by_cases h0 : k = 0
      · subst h0; simp [hklt]
      · by_cases h1 : k = 1
        · subst h1; simp [hklt]
        · simp [hklt, show 2 ≤ k by omega, h0, h1]
    rw [Finset.sum_congr rfl hfn, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show (0 : ℕ) < (n - 1) + 1 by omega,
      show (1 : ℕ) < (n - 1) + 1 by omega, ↓reduceIte]
    rw [hmu_sum_init, hmu_tail (n - 1) (by omega) (by omega)]
    ring
  have hs_one : ∀ r : Fin (n + 1), (mix1StepIneq b hn r).coeff 0 = 1 :=
    fun r => (mix1StepIneq_eval hn b r).1
  have hz0_col : ∑ r : Fin (n + 1), (mix1StepIneq b hn r).coeff i₀.succ * μ r = b i₁ := by
    have h1 : (∑ r : Fin (n + 1), (mix1StepIneq b hn r).coeff i₀.succ * μ r) =
        ∑ r : Fin (n + 1), ((if r.val = 0 then (1 - b i₀) * muAt r.val else 0) +
          (if r.val < n then b i₀ * muAt r.val else 0)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(mix1StepIneq_eval hn b r).2.2.1, hmuAt r]
      by_cases h0 : r.val = 0
      · rw [h0]; simp [show (0 : ℕ) < n by omega, i₀]; ring
      · by_cases hlt : r.val < n <;> simp [h0, hlt, i₀]
    rw [h1, Finset.sum_add_distrib,
      fin_sum_val_eq_sum_range (fun k => if k = 0 then (1 - b i₀) * muAt k else 0),
      Finset.sum_ite_eq']
    simp only [Finset.mem_range, show (0 : ℕ) < n + 1 by omega, ↓reduceIte]
    have h2 : ∑ r : Fin (n + 1), (if r.val < n then b i₀ * muAt r.val else 0) =
        b i₀ * ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val < n), μ r := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [hmuAt r]
    rw [h2, hmu_sum_lt, hmu0_eq]; field_simp [h1b0]; ring
  have hz1_col : ∑ r : Fin (n + 1), (mix1StepIneq b hn r).coeff i₁.succ * μ r = -b i₁ := by
    rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · rw [(mix1StepIneq_eval hn b _).2.2.2.1]; simp only [↓reduceIte]; rw [hmuAt, hmun_eq]; ring
    · intro r _ hrn
      have hrne : r.val ≠ n := fun h => hrn (Fin.ext h)
      rw [(mix1StepIneq_eval hn b r).2.2.2.1]; simp only [hrne, ↓reduceIte, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hzj_col : ∀ j : Fin n, 2 ≤ j.val →
      ∑ r : Fin (n + 1), (mix1StepIneq b hn r).coeff j.succ * μ r = 0 := by
    intro j hj2
    have hjn := j.isLt
    have h1 : (∑ r : Fin (n + 1), (mix1StepIneq b hn r).coeff j.succ * μ r) =
        ∑ r : Fin (n + 1),
          ((if r.val = j.val then (b j - b i₀) * muAt r.val else 0) +
           (if r.val = n then (b j - b ⟨j.val - 1, by omega⟩) * muAt r.val else 0) +
           (if 2 ≤ r.val ∧ r.val < j.val then
             (b j - b ⟨j.val - 1, by omega⟩) * muAt r.val else 0)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(mix1StepIneq_eval hn b r).2.2.2.2 j hj2, hmuAt r]
      dsimp only [i₀]
      split_ifs <;> try omega
      all_goals ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      fin_sum_val_eq_sum_range (fun k => if k = j.val then (b j - b i₀) * muAt k else 0),
      fin_sum_val_eq_sum_range (fun k => if k = n then (b j - b ⟨j.val - 1, by omega⟩) * muAt k else 0),
      fin_sum_val_eq_sum_range (fun k => if 2 ≤ k ∧ k < j.val then (b j - b ⟨j.val - 1, by omega⟩) * muAt k else 0),
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show j.val < n + 1 by omega, show n < n + 1 by omega, ↓reduceIte]
    have hsub : ∑ k ∈ Finset.range (n + 1),
        (if 2 ≤ k ∧ k < j.val then (b j - b ⟨j.val - 1, by omega⟩) * muAt k else 0) =
        (b j - b ⟨j.val - 1, by omega⟩) *
          ∑ k ∈ Finset.range j.val, if 2 ≤ k then muAt k else 0 := by
      rw [Finset.mul_sum, show n + 1 = j.val + (n + 1 - j.val) by omega, Finset.sum_range_add]
      have hzero : ∑ x ∈ Finset.range (n + 1 - j.val),
          (if 2 ≤ j.val + x ∧ j.val + x < j.val then
            (b j - b ⟨j.val - 1, by omega⟩) * muAt (j.val + x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj := Finset.mem_range.mp hk
      by_cases hk2 : 2 ≤ k <;> simp [hkj, hk2]
    rw [hsub, hmun_eq]
    have htele := hmu_tail (j.val - 1) (by omega) (by omega)
    have hjm1 : j.val = (j.val - 1) + 1 := by omega
    rw [← hjm1] at htele
    rw [htele]
    have hmuj : muAt j.val =
        (b i₁ - b i₀) * (1 / (b ⟨j.val - 1, by omega⟩ - b i₀) - 1 / (b j - b i₀)) := by
      have hmuk : muAt j.val = μ ⟨j.val, by omega⟩ := by
        simp only [muAt, show j.val < n + 1 by omega, ↓reduceDIte]
      simp [hmuk, μ, mix1AppendixMu, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hjn, i₀, i₁]
    have hd1 : b ⟨j.val - 1, by omega⟩ - b ⟨0, by omega⟩ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega))))
    have hd2 : b j - b ⟨0, by omega⟩ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.lt_def.mpr (by change 0 < j.val; omega))))
    rw [hmuj]; dsimp only [i₀, i₁]; field_simp [hd1, hd2]; ring
  have hrhs_dot : ∑ r : Fin (n + 1), μ r * rhs r = -(b i₁ - b i₀) := by
    have h1 : (∑ r : Fin (n + 1), μ r * rhs r) =
        ∑ r : Fin (n + 1),
          ((if r.val = 0 then muAt r.val * b i₀ else 0) +
           (if r.val = 1 then muAt r.val * b i₀ else 0) +
           (if r.val = n then muAt r.val * b iLast else 0) +
           (if 2 ≤ r.val ∧ r.val < n then muAt r.val * b iLast else 0)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [rhs]; rw [(mix1StepIneq_eval hn b r).2.1, hmuAt r]
      have := r.isLt
      split_ifs <;> try omega
      all_goals ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      fin_sum_val_eq_sum_range (fun k => if k = 0 then muAt k * b i₀ else 0),
      fin_sum_val_eq_sum_range (fun k => if k = 1 then muAt k * b i₀ else 0),
      fin_sum_val_eq_sum_range (fun k => if k = n then muAt k * b iLast else 0),
      fin_sum_val_eq_sum_range (fun k => if 2 ≤ k ∧ k < n then muAt k * b iLast else 0),
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show (0 : ℕ) < n + 1 by omega, show (1 : ℕ) < n + 1 by omega,
      show n < n + 1 by omega, ↓reduceIte]
    have hmid : ∑ k ∈ Finset.range (n + 1), (if 2 ≤ k ∧ k < n then muAt k * b iLast else 0) =
        (∑ k ∈ Finset.range ((n - 1) + 1), if 2 ≤ k then muAt k else 0) * b iLast := by
      have hn_eq : n + 1 = ((n - 1) + 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_succ]
      simp only [show ¬ (2 ≤ (n - 1) + 1 ∧ (n - 1) + 1 < n) by omega, ↓reduceIte, add_zero,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := by have := Finset.mem_range.mp hk; omega
      by_cases hk2 : 2 ≤ k <;> simp [hk2, hkn]
    rw [hmid, hmu_tail (n - 1) (by omega) (by omega), hmun_eq]
    have hbL0_ne' : b ⟨n - 1, by omega⟩ - b ⟨0, by omega⟩ ≠ 0 := hbL0_pos.ne'
    have hlhs : muAt 0 * b i₀ + muAt 1 * b i₀ = (muAt 0 + muAt 1) * b i₀ := by ring
    rw [hlhs, hmu_sum_init]; dsimp only [i₀, i₁, iLast]; field_simp [hbL0_ne']; ring
  have hcore := mix_shared_telescoping_core hn (by omega : 2 ≤ n + 1) (mix1StepIneq b hn) μ
    (b i₁) hs_one hmu_sum_lt (by simp [μ, mix1AppendixMu, show n ≠ 0 by omega, show n ≠ 1 by omega])
    hz0_col hz1_col hzj_col hrhs_dot hb1_ne
  refine ⟨isMirMultiplier_unitJump hn hcore.1, ?_⟩
  have hb1_ne' : b ⟨1, by omega⟩ ≠ 0 := hb1_ne
  have hsub := mirBeta_eq_of_sub_int (b := lam ⬝ᵥ rhs) (β := b i₀ / b i₁) (θ := -1)
    (div_pos (hb_pos i₀) hb1_pos)
    ((div_le_one hb1_pos).mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega))).le)
    (by rw [hcore.2]; push_cast; dsimp only [i₀, i₁]; field_simp [hb1_ne']; ring)
  have hbeta : mirBeta (lam ⬝ᵥ rhs) = b i₀ / b i₁ := hsub.2
  have hceil : ⌈lam ⬝ᵥ rhs⌉ = 0 := hsub.1
  have hmu_nn : ∀ r : Fin (n + 1), r.val < n → 0 ≤ μ r := fun r hr => by
    dsimp only [μ, mix1AppendixMu]
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceIte]
      exact div_nonneg (by linarith [hb_mono (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)]) (by linarith)
    · by_cases h1 : r.val = 1
      · simp only [h1, ↓reduceIte]
        have hfrac : 1 / (1 - b i₀) ≤ 1 / (b iLast - b i₀) :=
          one_div_le_one_div_of_le hbL0_pos (by linarith [hb_le1 iLast])
        exact mul_nonneg (by linarith [hb_mono (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)]) (by linarith)
      · simp only [h0, h1, hr, ↓reduceIte, ↓reduceDIte]
        have hp : 0 < b ⟨r.val - 1, by omega⟩ - b i₀ :=
          sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
        have hfrac : 1 / (b ⟨r.val, hr⟩ - b i₀) ≤ 1 / (b ⟨r.val - 1, by omega⟩ - b i₀) :=
          one_div_le_one_div_of_le hp (sub_le_sub_right (hb_mono (Fin.mk_lt_mk.mpr (by omega))).le _)
        exact mul_nonneg (by linarith [hb_mono (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)]) (by linarith)
  have hnegPos : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      fun r => if r.val = n then (b i₁)⁻¹ else 0 := by
    ext r
    rcases Nat.lt_trichotomy r.val n with hlt | heq | hgt
    · have hlam_nn : 0 ≤ lam r := div_nonneg (hmu_nn r hlt) hb1_pos.le
      simp [DashG09MixingRankAndMIRProofCore.posPart, show r.val ≠ n by omega,
        max_eq_right (by linarith : -lam r ≤ 0)]
    · have hr_eq : r = ⟨n, by omega⟩ := Fin.ext heq
      have hmun : mix1AppendixMu hn b ⟨n, by omega⟩ = -1 := by
        simp [mix1AppendixMu, show n ≠ 0 by omega, show n ≠ 1 by omega]
      have hlam_r : lam r = -(b i₁)⁻¹ := by
        dsimp only [lam]; rw [hr_eq, hmun]; ring
      rw [hlam_r]
      simp [DashG09MixingRankAndMIRProofCore.posPart, heq, max_eq_left (inv_nonneg.mpr hb1_pos.le)]
    · exact False.elim (by have := r.isLt; omega)
  have hnegPos_dot : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) ⬝ᵥ rhs =
      (b i₁)⁻¹ * b iLast := by
    rw [dotProduct, Finset.sum_congr rfl fun r _ => by rw [congrFun hnegPos r],
      Finset.sum_eq_single ⟨n, by omega⟩]
    · simp only [↓reduceIte, rhs]; rw [(mix1StepIneq_eval hn b ⟨n, by omega⟩).2.1]
      simp [show n ≠ 0 by omega, show n ≠ 1 by omega, iLast]
    · intro r _ hrn; simp [show r.val ≠ n from fun h => hrn (Fin.ext h)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hnegPos_mul : Mᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      (b i₁)⁻¹ • (mix1StepIneq b hn ⟨n, by omega⟩).coeff := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun r _ => by rw [congrFun hnegPos r],
      Finset.sum_eq_single ⟨n, by omega⟩]
    · simp [mul_comm]
    · intro r _ hrn; simp [show r.val ≠ n from fun h => hrn (Fin.ext h)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  obtain ⟨_, _, hr1_u, _, hc1_u, _⟩ := mixStep_tail_coeffs hn b
  rw [GeIneq.mk.injEq]
  refine ⟨funext fun c => ?_, ?_⟩
  · dsimp only [scaleGeIneq, mirIneq, mix1SetIneq]
    change (b i₁ * ((Mᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) +
        mirBeta (lam ⬝ᵥ rhs) • (Mᵀ *ᵥ lam)) c)) = _
    rw [hnegPos_mul, hbeta, hcore.1]
    cases c using Fin.cases with
    | zero =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero]
      rw [(mix1StepIneq_eval hn b ⟨n, by omega⟩).1]; simp [hb1_ne]
    | succ j =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
      rw [hc1_u j]
      by_cases hj0 : j = i₀
      · subst hj0; rw [(mix1StepIneq_eval hn b ⟨n, by omega⟩).2.2.1]
        dsimp only [i₀, i₁]
        simp [show n ≠ 0 by omega]; field_simp [hb1_ne']
      · by_cases hj1 : j = i₁
        · subst hj1; rw [(mix1StepIneq_eval hn b ⟨n, by omega⟩).2.2.2.1]
          dsimp only [i₀, i₁]
          simp [Fin.ext_iff, one_ne_zero]; field_simp [hb1_ne']; ring
        · have hjn := j.isLt
          have hj2 : 2 ≤ j.val := by
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            omega
          rw [(mix1StepIneq_eval hn b ⟨n, by omega⟩).2.2.2.2 j hj2]
          dsimp only [i₀, i₁] at hj0 hj1 ⊢
          simp [hj0, hj1, show n ≠ j.val by omega, hb1_ne']
  · dsimp only [scaleGeIneq, mirIneq]; rw [hr1_u, hbeta, hceil, hnegPos_dot]
    dsimp only [i₀, i₁, iLast]; field_simp [hb1_ne']; ring

/-- The `n` inequalities `(M'₀, M'₂ .. M'_n)` used in the Section 2.2 MIR derivation of
`mix2SetIneq b Finset.univ`. -/
def mix2StepIneq {n : ℕ} (b : Fin n → ℚ) (hn : 2 ≤ n) (r : Fin n) : GeIneq (n + 1) :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  if r.val = 0 then ⟨Fin.cons 1 (fun j => if j = i₀ then 1 else 0), b i₀⟩
  else if r.val < n - 1 then
    mix2SetIneq b (insert i₀ (Finset.univ.filter fun j : Fin n => r.val + 1 ≤ j.val))
      ⟨i₀, Finset.mem_insert_self _ _⟩
  else
    mix2SetIneq b (Finset.univ.filter fun j : Fin n => 1 ≤ j.val)
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₁]⟩⟩

/-- Section 2.2 telescoping weights `μ'₀, μ'₂ .. μ'_n` before dividing by `b₁ + 1 - b_{n-1}`. -/
def mix2Mu {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ) (r : Fin n) : ℚ :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  if r.val = 0 then (b i₁ - b i₀) / (b iLast - b i₀)
  else if hlt : r.val < n - 1 then
    (b i₁ - b i₀) * (1 / (b ⟨r.val, by omega⟩ - b i₀) - 1 / (b ⟨r.val + 1, by omega⟩ - b i₀))
  else -1

private theorem mix2StepIneq_eval {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ) (r : Fin n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let d : ℚ := b i₁ + 1 - b iLast
    (mix2StepIneq b hn r).coeff 0 = 1 ∧
    (mix2StepIneq b hn r).rhs = (if r.val = 0 then b i₀ else b iLast) ∧
    (mix2StepIneq b hn r).coeff i₀.succ =
      (if r.val = 0 then 1 else if r.val < n - 1 then b i₀ + 1 - b iLast else 0) ∧
    (mix2StepIneq b hn r).coeff i₁.succ = (if r.val = n - 1 then d else 0) ∧
    (∀ j : Fin n, 2 ≤ j.val → (mix2StepIneq b hn r).coeff j.succ =
      if r.val = j.val - 1 then b j - b i₀
      else if (1 ≤ r.val ∧ r.val < j.val - 1) ∨ r.val = n - 1 then
        b j - b ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      else 0) := by
  intro i₀ i₁ iLast d
  have hrlt_n := r.isLt
  obtain ⟨htail, hlast, _⟩ := mixStep_tail_coeffs hn b
  refine ⟨by dsimp only [mix2StepIneq]; split_ifs <;> rfl, ?_, ?_, ?_, ?_⟩
  · by_cases hr0 : r.val = 0
    · simp [mix2StepIneq, hr0, i₀]
    · by_cases hrlt : r.val < n - 1
      · obtain ⟨_, h2, _, _⟩ := htail (r.val + 1) (by omega) (by omega)
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte]; exact h2
      · obtain ⟨_, h2, _, _⟩ := hlast
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte]; exact h2
  · by_cases hr0 : r.val = 0
    · simp only [mix2StepIneq, hr0, ↓reduceIte, Fin.cons_succ]; dsimp only [i₀]; simp
    · by_cases hrlt : r.val < n - 1
      · obtain ⟨_, _, _, hc2⟩ := htail (r.val + 1) (by omega) (by omega)
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte, mix2SetIneq, Fin.cons_succ]
        rw [hc2 ⟨0, by omega⟩]; simp [i₀, iLast]
      · obtain ⟨_, _, _, hc2⟩ := hlast
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte, mix2SetIneq, Fin.cons_succ]
        rw [hc2 ⟨0, by omega⟩]; simp
  · have hi10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    by_cases hr0 : r.val = 0
    · simp only [mix2StepIneq, hr0, ↓reduceIte, Fin.cons_succ]
      dsimp only [i₀, i₁]; simp [hi10, show (0 : ℕ) ≠ n - 1 by omega]
    · by_cases hrlt : r.val < n - 1
      · obtain ⟨_, _, _, hc2⟩ := htail (r.val + 1) (by omega) (by omega)
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte, mix2SetIneq, Fin.cons_succ]
        rw [hc2 ⟨1, by omega⟩]
        have h1lt : (⟨1, by omega⟩ : Fin n).val < r.val + 1 := by change 1 < r.val + 1; omega
        simp [hi10, h1lt, show r.val ≠ n - 1 by omega]
      · obtain ⟨_, _, _, hc2⟩ := hlast
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte, mix2SetIneq, Fin.cons_succ]
        rw [hc2 ⟨1, by omega⟩]; simp [hi10, show r.val = n - 1 by omega, i₁, iLast, d]
  · intro j hj2
    have hjn := j.isLt
    have hj0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    have hj1 : j ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    by_cases hr0 : r.val = 0
    · simp only [mix2StepIneq, hr0, ↓reduceIte, Fin.cons_succ]
      dsimp only [i₀]; simp [hj0, show (0 : ℕ) ≠ j.val - 1 by omega, show (0 : ℕ) ≠ n - 1 by omega]
    · by_cases hrlt : r.val < n - 1
      · obtain ⟨_, _, _, hc2⟩ := htail (r.val + 1) (by omega) (by omega)
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte, mix2SetIneq, Fin.cons_succ]
        rw [hc2 j]; simp only [hj0, ↓reduceIte, i₀]
        by_cases hlt : j.val < r.val + 1
        · have h1 : r.val ≠ j.val - 1 := by omega
          have h2 : ¬ ((1 ≤ r.val ∧ r.val < j.val - 1) ∨ r.val = n - 1) := by omega
          simp only [hlt, ↓reduceIte, h1, h2]
        · by_cases heq : j.val = r.val + 1
          · simp only [heq, Nat.add_sub_cancel, lt_irrefl, ↓reduceIte]
          · have h1 : r.val ≠ j.val - 1 := by omega
            have h2 : (1 ≤ r.val ∧ r.val < j.val - 1) ∨ r.val = n - 1 := Or.inl ⟨by omega, by omega⟩
            simp only [hlt, heq, h1, h2, ↓reduceIte]
      · obtain ⟨_, _, _, hc2⟩ := hlast
        simp only [mix2StepIneq, hr0, hrlt, ↓reduceIte, mix2SetIneq, Fin.cons_succ]
        rw [hc2 j]
        have hnr : r.val = n - 1 := by omega
        simp [hj0, hj1, hnr, show n - 1 ≠ j.val - 1 by omega]

/-- **Section 2.2 MIR Derivation (`DashG09`, Theorem 2.4):** For `n ≥ 2` and
`0 < b₀ < ... < b_{n-1} ≤ 1`, `mix2SetIneq b Finset.univ` is a positive scaling
(`(b₁ + 1 - b_{n-1}) • mirIneq`) of a single MIR inequality derived from `mix2StepIneq b hn`. -/
theorem mix2_mir_derivation {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    let i₁ : Fin n := ⟨1, by omega⟩
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let d : ℚ := b i₁ + 1 - b iLast
    let M : Matrix (Fin n) (Fin (n + 1)) ℚ := Matrix.of fun r => (mix2StepIneq b hn r).coeff
    let rhs : Fin n → ℚ := fun r => (mix2StepIneq b hn r).rhs
    let lam : Fin n → ℚ := fun r => mix2Mu hn b r / d
    IsMirMultiplier (mixingIntVars n) M lam ∧
    scaleGeIneq d (mirIneq M rhs lam) =
      mix2SetIneq b Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ := by
  intro i₁ iLast d M rhs lam
  let i₀ : Fin n := ⟨0, by omega⟩
  let μ := mix2Mu hn b
  let muAt : ℕ → ℚ := fun k => if hk : k < n then μ ⟨k, hk⟩ else 0
  have hmuAt : ∀ r : Fin n, μ r = muAt r.val := fun r => by
    simp only [muAt, r.isLt, ↓reduceDIte]
  have hbL0_pos : 0 < b iLast - b i₀ := sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hd_pos : 0 < d := by dsimp [d]; linarith [hb_pos i₁, hb_le1 iLast]
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hmu0_eq : muAt 0 = (b i₁ - b i₀) / (b iLast - b i₀) := by
    have hmu0 : muAt 0 = μ ⟨0, by omega⟩ := by simp only [muAt, show (0 : ℕ) < n by omega, ↓reduceDIte]
    simp [hmu0, μ, mix2Mu, i₀, i₁, iLast]
  have hmun_eq : muAt (n - 1) = -1 := by
    simp [muAt, μ, mix2Mu, show n - 1 < n by omega, show n - 1 ≠ 0 by omega]
  have hmu_tail : ∀ (p : ℕ), 1 ≤ p → ∀ (hpn : p < n),
      (∑ k ∈ Finset.range p, if 1 ≤ k then muAt k else 0) =
        1 - (b i₁ - b i₀) / (b ⟨p, hpn⟩ - b i₀) := by
    intro p hp1 hpn
    by_cases hp1_eq : p = 1
    · subst hp1_eq
      have hne10 : b i₁ - b i₀ ≠ 0 :=
        ne_of_gt (sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)))
      simp [div_self hne10, show (⟨1, hpn⟩ : Fin n) = i₁ from rfl]
    · rw [← mix_tail_telescoping hn b hb_mono p hp1 hpn]
      have hp_eq : p = (p - 1) + 1 := by omega
      have h1 : p + 1 = ((p - 1) + 1) + 1 := by omega
      conv_lhs => rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range hp_eq,
        Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, add_zero]
      conv_rhs => rw [show Finset.range (p + 1) = Finset.range (((p - 1) + 1) + 1) from
        congrArg Finset.range h1, Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, false_and, ↓reduceDIte, add_zero]
      rw [Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ (0 + 1 : ℕ)) by omega, false_and, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < p - 1 := Finset.mem_range.mp hk
      have hk1 : 1 ≤ k + 1 := by omega
      have hkltn : k + 1 < n - 1 := by omega
      have hk2 : 2 ≤ k + 1 + 1 ∧ k + 1 + 1 < n := ⟨by omega, by omega⟩
      have hmuk1 : muAt (k + 1) = μ ⟨k + 1, by omega⟩ := by
        simp only [muAt, show k + 1 < n by omega, ↓reduceDIte]
      simp [hmuk1, μ, mix2Mu, hk1, hkltn, hk2]
  have hmu_sum_lt : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < n - 1), μ r = 1 := by
    have hflt : (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < n - 1), μ r) =
        ∑ r : Fin n, if r.val < n - 1 then muAt r.val else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => hmuAt r
    rw [hflt, fin_sum_val_eq_sum_range (fun k => if k < n - 1 then muAt k else 0)]
    rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range (by omega),
      Finset.sum_range_succ]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    have hfn : ∀ k ∈ Finset.range (n - 1),
        (if k < n - 1 then muAt k else 0) =
        (if k = 0 then muAt 0 else 0) + (if 1 ≤ k then muAt k else 0) := fun k hk => by
      have hklt : k < n - 1 := Finset.mem_range.mp hk
      by_cases h0 : k = 0
      · subst h0; simp [hklt]
      · simp [hklt, show 1 ≤ k by omega, h0]
    rw [Finset.sum_congr rfl hfn, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_range, show (0 : ℕ) < n - 1 by omega, ↓reduceIte]
    rw [hmu0_eq, hmu_tail (n - 1) (by omega) (by omega)]
    ring
  have hs_one : ∀ r : Fin n, (mix2StepIneq b hn r).coeff 0 = 1 :=
    fun r => (mix2StepIneq_eval hn b r).1
  have hz0_col : ∑ r : Fin n, (mix2StepIneq b hn r).coeff i₀.succ * μ r = d := by
    have h1 : (∑ r : Fin n, (mix2StepIneq b hn r).coeff i₀.succ * μ r) =
        ∑ r : Fin n, ((if r.val = 0 then (b iLast - b i₀) * muAt r.val else 0) +
          (if r.val < n - 1 then (b i₀ + 1 - b iLast) * muAt r.val else 0)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(mix2StepIneq_eval hn b r).2.2.1, hmuAt r]
      by_cases h0 : r.val = 0
      · rw [h0]; simp [show (0 : ℕ) < n - 1 by omega, i₀, iLast]; ring
      · by_cases hlt : r.val < n - 1 <;> simp [h0, hlt, i₀, iLast]
    rw [h1, Finset.sum_add_distrib,
      fin_sum_val_eq_sum_range (fun k => if k = 0 then (b iLast - b i₀) * muAt k else 0),
      Finset.sum_ite_eq']
    simp only [Finset.mem_range, show (0 : ℕ) < n by omega, ↓reduceIte]
    have h2 : ∑ r : Fin n, (if r.val < n - 1 then (b i₀ + 1 - b iLast) * muAt r.val else 0) =
        (b i₀ + 1 - b iLast) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < n - 1), μ r := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [hmuAt r]
    rw [h2, hmu_sum_lt, hmu0_eq]; dsimp [d]; field_simp [hbL0_pos.ne']; ring
  have hz1_col : ∑ r : Fin n, (mix2StepIneq b hn r).coeff i₁.succ * μ r = -d := by
    rw [Finset.sum_eq_single iLast]
    · rw [(mix2StepIneq_eval hn b iLast).2.2.2.1]
      simp only [show iLast.val = n - 1 from rfl, ↓reduceIte, hmuAt, hmun_eq]; ring
    · intro r _ hrn
      have hrne : r.val ≠ n - 1 := fun h => hrn (Fin.ext h)
      rw [(mix2StepIneq_eval hn b r).2.2.2.1]; simp only [hrne, ↓reduceIte, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hzj_col : ∀ j : Fin n, 2 ≤ j.val →
      ∑ r : Fin n, (mix2StepIneq b hn r).coeff j.succ * μ r = 0 := by
    intro j hj2
    have hjn := j.isLt
    have h1 : (∑ r : Fin n, (mix2StepIneq b hn r).coeff j.succ * μ r) =
        ∑ r : Fin n,
          ((if r.val = j.val - 1 then (b j - b i₀) * muAt r.val else 0) +
           (if r.val = n - 1 then (b j - b ⟨j.val - 1, by omega⟩) * muAt r.val else 0) +
           (if 1 ≤ r.val ∧ r.val < j.val - 1 then
             (b j - b ⟨j.val - 1, by omega⟩) * muAt r.val else 0)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(mix2StepIneq_eval hn b r).2.2.2.2 j hj2, hmuAt r]
      dsimp only [i₀]
      split_ifs <;> try omega
      all_goals ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      fin_sum_val_eq_sum_range (fun k => if k = j.val - 1 then (b j - b i₀) * muAt k else 0),
      fin_sum_val_eq_sum_range (fun k => if k = n - 1 then (b j - b ⟨j.val - 1, by omega⟩) * muAt k else 0),
      fin_sum_val_eq_sum_range (fun k => if 1 ≤ k ∧ k < j.val - 1 then (b j - b ⟨j.val - 1, by omega⟩) * muAt k else 0),
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show j.val - 1 < n by omega, show n - 1 < n by omega, ↓reduceIte]
    have hsub : ∑ k ∈ Finset.range n,
        (if 1 ≤ k ∧ k < j.val - 1 then (b j - b ⟨j.val - 1, by omega⟩) * muAt k else 0) =
        (b j - b ⟨j.val - 1, by omega⟩) *
          ∑ k ∈ Finset.range (j.val - 1), if 1 ≤ k then muAt k else 0 := by
      rw [Finset.mul_sum,
        show Finset.range n = Finset.range ((j.val - 1) + (n - (j.val - 1))) from
          congrArg Finset.range (by omega), Finset.sum_range_add]
      have hzero : ∑ x ∈ Finset.range (n - (j.val - 1)),
          (if 1 ≤ (j.val - 1) + x ∧ (j.val - 1) + x < j.val - 1 then
            (b j - b ⟨j.val - 1, by omega⟩) * muAt ((j.val - 1) + x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj := Finset.mem_range.mp hk
      by_cases hk1 : 1 ≤ k <;> simp [hkj, hk1]
    rw [hsub, hmun_eq, hmu_tail (j.val - 1) (by omega) (by omega)]
    have hmuj : muAt (j.val - 1) =
        (b i₁ - b i₀) * (1 / (b ⟨j.val - 1, by omega⟩ - b i₀) - 1 / (b j - b i₀)) := by
      have heq_j : (⟨(j.val - 1) + 1, by omega⟩ : Fin n) = j :=
        Fin.ext (by change (j.val - 1) + 1 = j.val; omega)
      have hmuk : muAt (j.val - 1) = μ ⟨j.val - 1, by omega⟩ := by
        simp only [muAt, show j.val - 1 < n by omega, ↓reduceDIte]
      simp [hmuk, μ, mix2Mu, show j.val - 1 ≠ 0 by omega, show j.val - 1 < n - 1 by omega,
        heq_j, i₀, i₁]
    have hd1 : b ⟨j.val - 1, by omega⟩ - b ⟨0, by omega⟩ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega))))
    have hd2 : b j - b ⟨0, by omega⟩ ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hb_mono (Fin.lt_def.mpr (by change 0 < j.val; omega))))
    rw [hmuj]; dsimp only [i₀, i₁]; field_simp [hd1, hd2]; ring
  have hrhs_dot : ∑ r : Fin n, μ r * rhs r = -(b i₁ - b i₀) := by
    have h1 : (∑ r : Fin n, μ r * rhs r) =
        ∑ r : Fin n,
          ((if r.val = 0 then muAt r.val * b i₀ else 0) +
           (if r.val = n - 1 then muAt r.val * b iLast else 0) +
           (if 1 ≤ r.val ∧ r.val < n - 1 then muAt r.val * b iLast else 0)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [rhs]; rw [(mix2StepIneq_eval hn b r).2.1, hmuAt r]
      have := r.isLt
      split_ifs <;> try omega
      all_goals ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      fin_sum_val_eq_sum_range (fun k => if k = 0 then muAt k * b i₀ else 0),
      fin_sum_val_eq_sum_range (fun k => if k = n - 1 then muAt k * b iLast else 0),
      fin_sum_val_eq_sum_range (fun k => if 1 ≤ k ∧ k < n - 1 then muAt k * b iLast else 0),
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show (0 : ℕ) < n by omega, show n - 1 < n by omega, ↓reduceIte]
    have hmid : ∑ k ∈ Finset.range n, (if 1 ≤ k ∧ k < n - 1 then muAt k * b iLast else 0) =
        (∑ k ∈ Finset.range (n - 1), if 1 ≤ k then muAt k else 0) * b iLast := by
      rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range (by omega),
        Finset.sum_range_succ]
      simp only [show ¬ (1 ≤ n - 1 ∧ n - 1 < n - 1) by omega, ↓reduceIte, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n - 1 := Finset.mem_range.mp hk
      by_cases hk1 : 1 ≤ k <;> simp [hk1, hkn]
    have hbL0_ne' : b ⟨n - 1, by omega⟩ - b ⟨0, by omega⟩ ≠ 0 := hbL0_pos.ne'
    rw [hmid, hmu_tail (n - 1) (by omega) (by omega), hmun_eq, hmu0_eq]
    dsimp only [i₀, i₁, iLast]; field_simp [hbL0_ne']; ring
  have hcore := mix_shared_telescoping_core hn hn (mix2StepIneq b hn) μ
    d hs_one hmu_sum_lt (by simp [μ, mix2Mu, show n - 1 ≠ 0 by omega])
    hz0_col hz1_col hzj_col hrhs_dot hd_ne
  refine ⟨isMirMultiplier_unitJump hn hcore.1, ?_⟩
  have hd_ne' : b ⟨1, by omega⟩ + 1 - b ⟨n - 1, by omega⟩ ≠ 0 := by
    dsimp only [d, i₁, iLast] at hd_ne; exact hd_ne
  have hratio_pos : 0 < (b i₀ + 1 - b iLast) / d :=
    div_pos (by linarith [hb_pos i₀, hb_le1 iLast]) hd_pos
  have hratio_lt1 : (b i₀ + 1 - b iLast) / d < 1 :=
    (div_lt_one hd_pos).mpr (by dsimp [d]; linarith [hb_mono (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)])
  have hsub := mirBeta_eq_of_sub_int (b := lam ⬝ᵥ rhs) (β := (b i₀ + 1 - b iLast) / d)
    (θ := -1) hratio_pos hratio_lt1.le
    (by rw [hcore.2]; push_cast; dsimp only [d, i₀, i₁, iLast]; field_simp [hd_ne']; ring)
  have hbeta : mirBeta (lam ⬝ᵥ rhs) = (b i₀ + 1 - b iLast) / d := hsub.2
  have hceil : ⌈lam ⬝ᵥ rhs⌉ = 0 := hsub.1
  have hmu_nn : ∀ r : Fin n, r.val < n - 1 → 0 ≤ μ r := fun r hr => by
    dsimp only [μ, mix2Mu]
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceIte]
      exact div_nonneg (by linarith [hb_mono (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)]) hbL0_pos.le
    · simp only [h0, hr, ↓reduceIte, ↓reduceDIte]
      have hp : 0 < b ⟨r.val, by omega⟩ - b i₀ :=
        sub_pos.mpr (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
      have hfrac : 1 / (b ⟨r.val + 1, by omega⟩ - b i₀) ≤ 1 / (b ⟨r.val, by omega⟩ - b i₀) :=
        one_div_le_one_div_of_le hp (sub_le_sub_right (hb_mono (Fin.mk_lt_mk.mpr (by omega))).le _)
      exact mul_nonneg (by linarith [hb_mono (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)]) (by linarith)
  have hnegPos : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      fun r => if r.val = n - 1 then d⁻¹ else 0 := by
    ext r
    rcases Nat.lt_trichotomy r.val (n - 1) with hlt | heq | hgt
    · have hlam_nn : 0 ≤ lam r := div_nonneg (hmu_nn r hlt) hd_pos.le
      simp [DashG09MixingRankAndMIRProofCore.posPart, show r.val ≠ n - 1 by omega,
        max_eq_right (by linarith : -lam r ≤ 0)]
    · have hr_eq : r = iLast := Fin.ext heq
      have hmun : mix2Mu hn b iLast = -1 := by
        simp [mix2Mu, iLast, show n - 1 ≠ 0 by omega]
      have hlam_r : lam r = -d⁻¹ := by
        dsimp only [lam]; rw [hr_eq, hmun]; ring
      rw [hlam_r]
      simp [DashG09MixingRankAndMIRProofCore.posPart, heq, max_eq_left (inv_nonneg.mpr hd_pos.le)]
    · exact False.elim (by have := r.isLt; omega)
  have hnegPos_dot : (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) ⬝ᵥ rhs =
      d⁻¹ * b iLast := by
    rw [dotProduct, Finset.sum_congr rfl fun r _ => by rw [congrFun hnegPos r],
      Finset.sum_eq_single iLast]
    · simp only [show iLast.val = n - 1 from rfl, ↓reduceIte, rhs]
      rw [(mix2StepIneq_eval hn b iLast).2.1]
      simp [show iLast.val ≠ 0 by change n - 1 ≠ 0; omega, iLast]
    · intro r _ hrn; simp [show r.val ≠ n - 1 from fun h => hrn (Fin.ext h)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hnegPos_mul : Mᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) =
      d⁻¹ • (mix2StepIneq b hn iLast).coeff := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun r _ => by rw [congrFun hnegPos r], Finset.sum_eq_single iLast]
    · simp [show iLast.val = n - 1 from rfl, mul_comm]
    · intro r _ hrn; simp [show r.val ≠ n - 1 from fun h => hrn (Fin.ext h)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  obtain ⟨_, _, _, hr2_u, _, hc2_u⟩ := mixStep_tail_coeffs hn b
  rw [GeIneq.mk.injEq]
  refine ⟨funext fun c => ?_, ?_⟩
  · dsimp only [scaleGeIneq, mirIneq, mix2SetIneq]
    change (d * ((Mᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam r)) +
        mirBeta (lam ⬝ᵥ rhs) • (Mᵀ *ᵥ lam)) c)) = _
    rw [hnegPos_mul, hbeta, hcore.1]
    cases c using Fin.cases with
    | zero =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero]
      rw [(mix2StepIneq_eval hn b iLast).1]; simp [hd_ne]
    | succ j =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
      rw [hc2_u j]
      by_cases hj0 : j = i₀
      · subst hj0; rw [(mix2StepIneq_eval hn b iLast).2.2.1]
        dsimp only [d, i₀, i₁, iLast]
        simp [show n - 1 ≠ 0 by omega]; field_simp [hd_ne']
      · by_cases hj1 : j = i₁
        · subst hj1; rw [(mix2StepIneq_eval hn b iLast).2.2.2.1]
          dsimp only [d, i₀, i₁, iLast]
          simp [Fin.ext_iff, one_ne_zero]; field_simp [hd_ne']; ring
        · have hjn := j.isLt
          have hj2 : 2 ≤ j.val := by
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            omega
          rw [(mix2StepIneq_eval hn b iLast).2.2.2.2 j hj2]
          dsimp only [d, i₀, i₁, iLast] at hj0 hj1 ⊢
          simp [hj0, hj1, show n - 1 ≠ j.val - 1 by omega, hd_ne']
  · dsimp only [scaleGeIneq, mirIneq]; rw [hr2_u, hbeta, hceil, hnegPos_dot]
    dsimp only [d, i₀, i₁, iLast]; field_simp [hd_ne']; ring

end MirDerivations

end PNP.DashG09MixingViolationAndMIRProofsCore
