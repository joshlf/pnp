/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DashG09MixingRankAndMIRProofCore
import PNP.DashG09MixingSeparationAndBasisCore
import PNP.DashG09MixingBoundsAndProofLengthCore
import PNP.RationalPolyhedronBitSizeCore

/-!
# Mixed Split Closure Equivalence, Pure-Integer Mixing Closure, and LP Vertex Bases

This module formalizes the bridge between elementary MIR closures and mixed-integer split
closures, together with the pure-integer polyhedrality theorem and constructive LP vertex
extraction needed for mixed-integer mixing closures in Sanjeeb Dash and Oktay Günlük,
*"On Mixing Inequalities: Rank, Closure, and Cutting-Plane Proofs"*,
*SIAM Journal on Optimization* **20**(2):1090–1109 (2009), `doi:10.1137/080735473`
(Optimization Online `2008/09/2084`):

1. **Nemhauser–Wolsey Split Equivalence (`Section 4.2`):**
   - `valid_on_mirClosure_of_split_valid`: every linear inequality valid on both sides of a
     mixed-integer split disjunction of a rational polyhedron `{x | b ≤ A *ᵥ x}` is valid on
     `mirClosure I A b`.
   - `conv_union_split_branches_eq_vrep` & `mixedSplitDisjunction_isRationalPolyhedron`: explicit
     `V`-representation and rational polyhedrality of every single split disjunction of a rational
     polyhedron, without requiring boundedness.
   - `mirClosure_eq_mixedSplitClosure`: `mirClosure I A b = mixedSplitClosure I (gePoly A b)`.
   - `mix1_two_term_not_valid_on_mixedSplitClosure` & `theorem2_2_mix1_twoTerm_splitRank_two`:
     transfers the rank-2 Type I mixing lower bound directly to `mixedSplitClosure`.
2. **Pure-Integer Type I Mixing Closure (`Section 4.1`):**
   - `lemma4_1_pureInt_bounded_lam`: every violated Type I mixing inequality for a pure-integer
     polyhedron reduces without loss of violation to a mixing matrix `Λ` with `-1 < Λ k j < 1`.
   - `lemma4_2_pureInt_term_bound`: strict monotonicity pruning of consecutive surrogate values
     (for all `0 ≤ k < t - 1`) yields a violated Type I inequality with at most
     `(2 * m * Δ + 1) ^ (n + 1)` terms, valid including `Δ = 0`.
   - `corollary4_3_pureInt_type1Closure_isRationalPolyhedron`: polyhedrality of the Type I mixing
     closure `type1MixingClosure Finset.univ (intMatToRat A) (intVecToRat b)` for pure-integer
     polyhedra.
3. **Constructive Simplex-Vertex Extraction:**
   - `exists_lp_vertex_basis` & `exists_lp_eq_ineq_vertex_basis`: constructive extraction of a
     nonsingular square active basis matrix from any feasible bounded pointed LP with equality and
     inequality constraints.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Pointwise
open PNP.RationalPolyhedronBitSizeCore
open PNP.DashD21LatticeSplitClosuresCore
open PNP.FaenzaK08ExtendedFormulationCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.DashG09MixingSeparationAndBasisCore
open PNP.DashG09MixingViolationAndMIRProofsCore
open PNP.DashG09MixingBoundsAndProofLengthCore

namespace PNP.DashG09MixingSplitAndPureClosureCore

/-! ## Section 1: Elementary MIR Closure Equals Mixed Split Closure -/

section SplitClosureEquiv

/-- Infeasible branch certificate for `gePoly A b ∩ {π ⬝ᵥ x ≤ π₀} = ∅` when `gePoly A b ≠ ∅`. -/
private theorem exists_farkas_empty_le_branch {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (π : Fin n → ℚ) (π₀ : ℚ) (hne : ∃ x0, x0 ∈ gePoly A b)
    (hempty : ∀ x ∈ gePoly A b, ¬ (π ⬝ᵥ x ≤ π₀)) :
    ∃ lam : Fin m → ℚ, (∀ j, 0 ≤ lam j) ∧ Aᵀ *ᵥ lam = π ∧ π₀ < lam ⬝ᵥ b := by
  let M : Matrix (Fin (m + 2)) (Fin (n + 1)) ℚ :=
    Matrix.of fun r =>
      Fin.cases (Fin.cons (-1 : ℚ) 0)
        (fun r' => Fin.cases (Fin.cons (-π₀) π) (fun j => Fin.cons (b j) (-A j)) r') r
  let c' : Fin (n + 1) → ℚ := Fin.cons (1 : ℚ) 0
  have himp : ∀ z : Fin (n + 1) → ℚ, M *ᵥ z ≤ 0 → c' ⬝ᵥ z ≤ 0 := by
    intro z hz
    have ht : 0 ≤ z 0 := by
      have h0 := hz 0
      dsimp only [Pi.zero_apply] at h0
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, neg_one_mul] at h0
      linarith
    have hc' : c' ⬝ᵥ z = z 0 := by
      simp [c', dotProduct, Fin.sum_univ_succ]
    rw [hc']
    by_contra hpos
    push Not at hpos
    let x : Fin n → ℚ := (z 0)⁻¹ • tailVec z
    have hxP : x ∈ gePoly A b := by
      intro j
      have hj := hz j.succ.succ
      dsimp only [Pi.zero_apply] at hj
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, neg_mul] at hj
      have hdot : (∑ i : Fin n, -(A j i * z i.succ)) = -(A j ⬝ᵥ tailVec z) := by
        simp [dotProduct, tailVec, ← Finset.sum_neg_distrib]
      rw [hdot] at hj
      have hinv : 0 < (z 0)⁻¹ := inv_pos.mpr hpos
      have hAxj : (A *ᵥ x) j = (z 0)⁻¹ * (A j ⬝ᵥ tailVec z) := by
        simp only [x, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, tailVec,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hAxj]
      have hmul : (z 0)⁻¹ * (b j * z 0) ≤ (z 0)⁻¹ * (A j ⬝ᵥ tailVec z) :=
        mul_le_mul_of_nonneg_left (by linarith) hinv.le
      have hcancel : (z 0)⁻¹ * (b j * z 0) = b j := by field_simp [ne_of_gt hpos]
      linarith
    have hxle : π ⬝ᵥ x ≤ π₀ := by
      have hpi := hz (Fin.succ 0)
      dsimp only [Pi.zero_apply] at hpi
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
        Fin.cases_zero, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hpi
      have hdot : ∑ i : Fin n, π i * z i.succ = π ⬝ᵥ tailVec z := rfl
      rw [hdot] at hpi
      have hinv : 0 < (z 0)⁻¹ := inv_pos.mpr hpos
      have hpx : π ⬝ᵥ x = (z 0)⁻¹ * (π ⬝ᵥ tailVec z) := by
        rw [dotProduct_smul, smul_eq_mul]
      rw [hpx]
      have hmul : (z 0)⁻¹ * (π ⬝ᵥ tailVec z) ≤ (z 0)⁻¹ * (π₀ * z 0) :=
        mul_le_mul_of_nonneg_left (by linarith) hinv.le
      have hcancel : (z 0)⁻¹ * (π₀ * z 0) = π₀ := by field_simp [ne_of_gt hpos]
      linarith
    exact hempty x hxP hxle
  obtain ⟨y, hy, hMy⟩ := (farkas_homogeneous_iff M c').mp himp
  let y0 : ℚ := y 0
  let alpha : ℚ := y (Fin.succ 0)
  let w : Fin m → ℚ := fun j => y j.succ.succ
  have hAtw : Aᵀ *ᵥ w = alpha • π := by
    ext i
    have hi := congrFun hMy i.succ
    dsimp only [c', Fin.cons_succ, Pi.zero_apply] at hi
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.cons_succ, Pi.zero_apply,
      zero_mul, zero_add, Pi.neg_apply] at hi
    have hsum_neg : ∑ j : Fin m, -A j i * y j.succ.succ = -((Aᵀ *ᵥ w) i) := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, w, ← Finset.sum_neg_distrib]
    have halpha : alpha * π i = π i * y (Fin.succ 0) := by ring
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have ht_eq : -y0 + w ⬝ᵥ b - alpha * π₀ = 1 := by
    have h0 := congrFun hMy 0
    simp only [M, c', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero] at h0
    have hwb : ∑ j : Fin m, b j * y j.succ.succ = w ⬝ᵥ b := by
      simp only [dotProduct, w]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith
  have hwb_gt : alpha * π₀ < w ⬝ᵥ b := by
    have hy0 : 0 ≤ y0 := hy 0
    linarith
  have halpha_pos : 0 < alpha := by
    rcases eq_or_lt_of_le (hy (Fin.succ 0)) with h0 | hpos
    · exfalso
      have ha0 : alpha = 0 := h0.symm
      rw [ha0, zero_smul] at hAtw
      rw [ha0, zero_mul] at hwb_gt
      rcases hne with ⟨x0, hx0⟩
      have h0x : (Aᵀ *ᵥ w) ⬝ᵥ x0 = 0 := by rw [hAtw, zero_dotProduct]
      rw [transpose_mulVec_dot] at h0x
      have hle : w ⬝ᵥ b ≤ w ⬝ᵥ (A *ᵥ x0) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx0 j) (hy j.succ.succ)
      linarith
    · exact hpos
  refine ⟨alpha⁻¹ • w, fun j => mul_nonneg (inv_nonneg.mpr halpha_pos.le) (hy j.succ.succ),
    ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hAtw, smul_smul, inv_mul_cancel₀ halpha_pos.ne', one_smul]
  · rw [smul_dotProduct, smul_eq_mul]
    have hmul : alpha⁻¹ * (alpha * π₀) < alpha⁻¹ * (w ⬝ᵥ b) :=
      mul_lt_mul_of_pos_left hwb_gt (inv_pos.mpr halpha_pos)
    have hcancel : alpha⁻¹ * (alpha * π₀) = π₀ := by field_simp [halpha_pos.ne']
    linarith

/-- Shared affine Farkas certificate on `gePoly A b ∩ {g ⬝ᵥ x ≤ rhs₀}`. -/
private theorem farkas_ge_split_branch {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (g : Fin n → ℚ) (rhs₀ : ℚ) (c : Fin n → ℚ) (d : ℚ)
    (hne : ∃ x0 ∈ gePoly A b, g ⬝ᵥ x0 ≤ rhs₀)
    (hvalid : ∀ x ∈ gePoly A b, g ⬝ᵥ x ≤ rhs₀ → d ≤ c ⬝ᵥ x) :
    ∃ (alpha : ℚ) (u : Fin m → ℚ),
      0 ≤ alpha ∧ (∀ j, 0 ≤ u j) ∧ Aᵀ *ᵥ u - alpha • g = c ∧
      d ≤ u ⬝ᵥ b - alpha * rhs₀ := by
  let A' : Matrix (Fin (m + 1)) (Fin n) ℚ := Matrix.of fun r => Fin.cases g (fun j => -A j) r
  let b' : Fin (m + 1) → ℚ := Fin.cases rhs₀ (fun j => -b j)
  have hne' : ∃ x0, A' *ᵥ x0 ≤ b' := by
    rcases hne with ⟨x0, hx0P, hx0S⟩
    refine ⟨x0, fun r => Fin.cases ?_ ?_ r⟩
    · simpa [A', b', Matrix.mulVec] using hx0S
    · intro j
      have := hx0P j
      simp only [A', b', Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
        Pi.neg_apply, neg_mul]
      rw [Finset.sum_neg_distrib]
      exact neg_le_neg (by simpa [Matrix.mulVec, dotProduct] using this)
  have himp' : ∀ y, A' *ᵥ y ≤ b' → (-c) ⬝ᵥ y ≤ -d := by
    intro y hy
    have hyP : y ∈ gePoly A b := fun j => by
      have := hy j.succ
      simp only [A', b', Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
        Pi.neg_apply, neg_mul] at this
      rw [Finset.sum_neg_distrib] at this
      change -(A j ⬝ᵥ y) ≤ -b j at this
      change b j ≤ A j ⬝ᵥ y
      linarith
    have hyS : g ⬝ᵥ y ≤ rhs₀ := by simpa [A', b', Matrix.mulVec] using hy 0
    rw [neg_dotProduct]
    linarith [hvalid y hyP hyS]
  obtain ⟨w, hw_nn, hw_eq, hw_b⟩ := (farkas_affine_iff A' b' (-c) (-d) hne').mp himp'
  let alpha : ℚ := w 0
  let u : Fin m → ℚ := fun j => w j.succ
  refine ⟨alpha, u, hw_nn 0, fun j => hw_nn j.succ, ?_, ?_⟩
  · ext i
    have hi := congrFun hw_eq i
    simp only [A', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Pi.neg_apply, neg_mul] at hi
    have hsum : ∑ j : Fin m, -(A j i * w j.succ) = -((Aᵀ *ᵥ u) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, u, ← Finset.sum_neg_distrib]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · simp only [dotProduct, Fin.sum_univ_succ, b', Fin.cases_zero, Fin.cases_succ] at hw_b
    have hsum : ∑ j : Fin m, w j.succ * (-b j) = -(u ⬝ᵥ b) := by
      simp [dotProduct, u, ← Finset.sum_neg_distrib]
    linarith

/-- **Nemhauser–Wolsey (1990) Equivalence:** every inequality `c ⬝ᵥ x ≥ d` valid on both branches
`{x ∈ gePoly A b | intDot π x ≤ π₀}` and `{x ∈ gePoly A b | π₀ + 1 ≤ intDot π x}` of a rational
polyhedron (with `π i = 0` for `i ∉ I`) is valid on `mirClosure I A b`. -/
theorem valid_on_mirClosure_of_split_valid {m n : ℕ} {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (π : Fin n → ℤ)
    (hπ : ∀ i ∉ I, π i = 0) (π₀ : ℤ) (c : Fin n → ℚ) (d : ℚ)
    (h1 : ∀ x ∈ gePoly A b, intDot π x ≤ (π₀ : ℚ) → d ≤ c ⬝ᵥ x)
    (h2 : ∀ x ∈ gePoly A b, ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x → d ≤ c ⬝ᵥ x) :
    ∀ x ∈ mirClosure I A b, d ≤ c ⬝ᵥ x := by
  let πq : Fin n → ℚ := fun i => (π i : ℚ)
  have hpiq_dot : ∀ y, πq ⬝ᵥ y = intDot π y := fun _ => rfl
  intro x ⟨hxP, hxMIR⟩
  by_cases hne1 : ∃ x1 ∈ gePoly A b, intDot π x1 ≤ (π₀ : ℚ)
  · by_cases hne2 : ∃ x2 ∈ gePoly A b, ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x2
    · obtain ⟨alpha1, u1, ha1_nn, hu1_nn, hu1_eq, hu1_b⟩ :=
        farkas_ge_split_branch A b πq (π₀ : ℚ) c d hne1 h1
      have hne2' : ∃ x2 ∈ gePoly A b, (-πq) ⬝ᵥ x2 ≤ -((π₀ + 1 : ℤ) : ℚ) := by
        rcases hne2 with ⟨x2, hx2P, hx2S⟩
        exact ⟨x2, hx2P, by rw [neg_dotProduct, hpiq_dot]; linarith⟩
      obtain ⟨alpha2, u2, ha2_nn, hu2_nn, hu2_eq_raw, hu2_b_raw⟩ :=
        farkas_ge_split_branch A b (-πq) (-((π₀ + 1 : ℤ) : ℚ)) c d hne2'
          (fun y hyP hyS => h2 y hyP (by rw [neg_dotProduct, hpiq_dot] at hyS; linarith))
      have hu2_eq : Aᵀ *ᵥ u2 + alpha2 • πq = c := by
        simpa [smul_neg, sub_neg_eq_add] using hu2_eq_raw
      have hu2_b : d ≤ u2 ⬝ᵥ b + alpha2 * ((π₀ + 1 : ℤ) : ℚ) := by linarith
      rcases eq_or_lt_of_le ha1_nn with ha1_0 | ha1_pos
      · have hceq : Aᵀ *ᵥ u1 = c := by simpa [← ha1_0] using hu1_eq
        have hdb : d ≤ u1 ⬝ᵥ b := by simpa [← ha1_0] using hu1_b
        have hsum : u1 ⬝ᵥ b ≤ u1 ⬝ᵥ (A *ᵥ x) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxP j) (hu1_nn j)
        rw [← hceq, transpose_mulVec_dot]
        linarith
      rcases eq_or_lt_of_le ha2_nn with ha2_0 | ha2_pos
      · have hceq : Aᵀ *ᵥ u2 = c := by simpa [← ha2_0] using hu2_eq
        have hdb : d ≤ u2 ⬝ᵥ b := by simpa [← ha2_0] using hu2_b
        have hsum : u2 ⬝ᵥ b ≤ u2 ⬝ᵥ (A *ᵥ x) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxP j) (hu2_nn j)
        rw [← hceq, transpose_mulVec_dot]
        linarith
      have hsum_pos : 0 < alpha1 + alpha2 := by linarith
      let lam : Fin m → ℚ := (alpha1 + alpha2)⁻¹ • (u1 - u2)
      have hAtlam : Aᵀ *ᵥ lam = πq := by
        have hsub : Aᵀ *ᵥ (u1 - u2) = (alpha1 + alpha2) • πq := by
          rw [Matrix.mulVec_sub]
          ext i
          have h1i := congrFun hu1_eq i
          have h2i := congrFun hu2_eq i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1i h2i ⊢
          linarith
        rw [Matrix.mulVec_smul, hsub, smul_smul, inv_mul_cancel₀ hsum_pos.ne', one_smul]
      have hlam_mult : IsMirMultiplier I A lam := by
        refine ⟨fun i _ => ⟨π i, by rw [hAtlam]⟩, fun i hi => by
          rw [hAtlam]; dsimp [πq]; exact_mod_cast hπ i hi⟩
      let δ1 : ℚ := u1 ⬝ᵥ b - alpha1 * (π₀ : ℚ) - d
      let δ2 : ℚ := u2 ⬝ᵥ b + alpha2 * ((π₀ + 1 : ℤ) : ℚ) - d
      have hδ1 : 0 ≤ δ1 := by dsimp [δ1]; linarith
      have hδ2 : 0 ≤ δ2 := by dsimp [δ2]; linarith
      have hcxd1 : c ⬝ᵥ x - d =
          u1 ⬝ᵥ (A *ᵥ x - b) - alpha1 * (intDot π x - (π₀ : ℚ)) + δ1 := by
        have hcx : c ⬝ᵥ x = u1 ⬝ᵥ (A *ᵥ x) - alpha1 * intDot π x := by
          rw [← hu1_eq, sub_dotProduct, smul_dotProduct, smul_eq_mul, transpose_mulVec_dot, hpiq_dot]
        have hux : u1 ⬝ᵥ (A *ᵥ x - b) = u1 ⬝ᵥ (A *ᵥ x) - u1 ⬝ᵥ b := by
          simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        dsimp [δ1]; linarith
      have hcxd2 : c ⬝ᵥ x - d =
          u2 ⬝ᵥ (A *ᵥ x - b) + alpha2 * (intDot π x - ((π₀ + 1 : ℤ) : ℚ)) + δ2 := by
        have hcx : c ⬝ᵥ x = u2 ⬝ᵥ (A *ᵥ x) + alpha2 * intDot π x := by
          rw [← hu2_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, transpose_mulVec_dot, hpiq_dot]
        have hux : u2 ⬝ᵥ (A *ᵥ x - b) = u2 ⬝ᵥ (A *ᵥ x) - u2 ⬝ᵥ b := by
          simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        dsimp [δ2]; linarith
      have hlamb : lam ⬝ᵥ b = (π₀ : ℚ) + (alpha2 + δ1 - δ2) / (alpha1 + alpha2) := by
        rw [smul_dotProduct, smul_eq_mul]
        have hsubb : (u1 - u2) ⬝ᵥ b = u1 ⬝ᵥ b - u2 ⬝ᵥ b := by
          simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [hsubb]
        have h12 : u1 ⬝ᵥ b - u2 ⬝ᵥ b =
            (alpha1 + alpha2) * (π₀ : ℚ) + (alpha2 + δ1 - δ2) := by
          dsimp [δ1, δ2]; push_cast; ring
        rw [h12]; field_simp [hsum_pos.ne']
      have hlam_Ax : lam ⬝ᵥ (A *ᵥ x - b) = intDot π x - lam ⬝ᵥ b := by
        have h1 : lam ⬝ᵥ (A *ᵥ x - b) = lam ⬝ᵥ (A *ᵥ x) - lam ⬝ᵥ b := by
          simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [h1, ← transpose_mulVec_dot, hAtlam, hpiq_dot]
      rcases le_or_gt (lam ⬝ᵥ b) (π₀ : ℚ) with hle0 | hgt0
      · have hcomb_nn : 0 ≤ (u1 - alpha1 • lam) ⬝ᵥ (A *ᵥ x - b) := by
          refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sub_nonneg.mpr (hxP j))
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lam]
          have hpos' : 0 ≤ alpha1 + alpha2 := hsum_pos.le
          have hnum : 0 ≤ alpha2 * u1 j + alpha1 * u2 j :=
            add_nonneg (mul_nonneg ha2_pos.le (hu1_nn j)) (mul_nonneg ha1_pos.le (hu2_nn j))
          have heq : u1 j - alpha1 * ((alpha1 + alpha2)⁻¹ * (u1 j - u2 j)) =
              (alpha1 + alpha2)⁻¹ * (alpha2 * u1 j + alpha1 * u2 j) := by
            field_simp [hsum_pos.ne']; ring
          rw [heq]; exact mul_nonneg (inv_nonneg.mpr hpos') hnum
        have hdot_split : (u1 - alpha1 • lam) ⬝ᵥ (A *ᵥ x - b) =
            u1 ⬝ᵥ (A *ᵥ x - b) - alpha1 * (lam ⬝ᵥ (A *ᵥ x - b)) := by
          simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
            mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hdot_split, hlam_Ax] at hcomb_nn
        have hgap : 0 ≤ alpha1 * ((π₀ : ℚ) - lam ⬝ᵥ b) := mul_nonneg ha1_pos.le (by linarith)
        linarith
      rcases le_or_gt ((π₀ + 1 : ℤ) : ℚ) (lam ⬝ᵥ b) with hge1 | hlt1
      · have hcomb_nn : 0 ≤ (u2 + alpha2 • lam) ⬝ᵥ (A *ᵥ x - b) := by
          refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sub_nonneg.mpr (hxP j))
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lam]
          have hpos' : 0 ≤ alpha1 + alpha2 := hsum_pos.le
          have hnum : 0 ≤ alpha1 * u2 j + alpha2 * u1 j :=
            add_nonneg (mul_nonneg ha1_pos.le (hu2_nn j)) (mul_nonneg ha2_pos.le (hu1_nn j))
          have heq : u2 j + alpha2 * ((alpha1 + alpha2)⁻¹ * (u1 j - u2 j)) =
              (alpha1 + alpha2)⁻¹ * (alpha1 * u2 j + alpha2 * u1 j) := by
            field_simp [hsum_pos.ne']; ring
          rw [heq]; exact mul_nonneg (inv_nonneg.mpr hpos') hnum
        have hdot_split : (u2 + alpha2 • lam) ⬝ᵥ (A *ᵥ x - b) =
            u2 ⬝ᵥ (A *ᵥ x - b) + alpha2 * (lam ⬝ᵥ (A *ᵥ x - b)) := by
          simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hdot_split, hlam_Ax] at hcomb_nn
        have hgap : 0 ≤ alpha2 * (lam ⬝ᵥ b - ((π₀ + 1 : ℤ) : ℚ)) :=
          mul_nonneg ha2_pos.le (by linarith)
        linarith
      · let β : ℚ := (alpha2 + δ1 - δ2) / (alpha1 + alpha2)
        have hβ_pos : 0 < β := by
          have : lam ⬝ᵥ b - (π₀ : ℚ) = β := by rw [hlamb]; ring
          linarith
        have hβ_lt1 : β < 1 := by
          have : lam ⬝ᵥ b - (π₀ : ℚ) = β := by rw [hlamb]; ring
          push_cast at hlt1; linarith
        have hceil_beta :=
          mirBeta_eq_of_sub_int (b := lam ⬝ᵥ b) (θ := π₀) hβ_pos hβ_lt1.le (by rw [hlamb]; ring)
        have hmirx := hxMIR lam hlam_mult
        change (mirIneq A b lam).rhs ≤ (mirIneq A b lam).coeff ⬝ᵥ x at hmirx
        rcases le_total δ2 δ1 with hδ | hδ
        · have hsl := mirIneq_slack_eq A b lam x
          rw [hceil_beta.1, hceil_beta.2, hAtlam, hpiq_dot] at hsl
          have hM_nn : 0 ≤ (∑ j : Fin m,
              DashG09MixingRankAndMIRProofCore.posPart (-lam j) * ((A *ᵥ x) j - b j)) +
              β * (intDot π x - ((π₀ + 1 : ℤ) : ℚ)) := by linarith
          let κ : ℚ := alpha2 / β
          have hκ_pos : 0 < κ := div_pos ha2_pos hβ_pos
          have hfac_le : κ * (alpha1 + alpha2)⁻¹ ≤ 1 := by
            have hβ_ge : alpha2 / (alpha1 + alpha2) ≤ β := by
              dsimp [β]; exact div_le_div_of_nonneg_right (by linarith) hsum_pos.le
            have hmul := mul_le_mul_of_nonneg_left hβ_ge hκ_pos.le
            have hcancel1 : κ * β = alpha2 := div_mul_cancel₀ _ hβ_pos.ne'
            have h1' : κ * (alpha2 / (alpha1 + alpha2)) ≤ κ * β := hmul
            rw [hcancel1] at h1'
            have h2' : κ * (alpha2 / (alpha1 + alpha2)) = alpha2 * (κ * (alpha1 + alpha2)⁻¹) := by
              ring
            rw [h2'] at h1'
            exact le_of_mul_le_mul_left (by linarith) ha2_pos
          have hw_nn : 0 ≤ ∑ j : Fin m,
              (u2 j - κ * DashG09MixingRankAndMIRProofCore.posPart (-lam j)) *
                ((A *ᵥ x) j - b j) := by
            refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sub_nonneg.mpr (hxP j))
            have hpos_le :
                DashG09MixingRankAndMIRProofCore.posPart (-lam j) ≤ (alpha1 + alpha2)⁻¹ * u2 j := by
              refine DashG09MixingRankAndMIRProofCore.posPart_le_of_le ?_
                (mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hu2_nn j))
              have hlamj : -lam j = (alpha1 + alpha2)⁻¹ * (u2 j - u1 j) := by
                simp only [lam, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
              rw [hlamj]
              exact mul_le_mul_of_nonneg_left (by linarith [hu1_nn j]) (inv_nonneg.mpr hsum_pos.le)
            have hmul := mul_le_mul_of_nonneg_left hpos_le hκ_pos.le
            have hmul2 : κ * ((alpha1 + alpha2)⁻¹ * u2 j) ≤ 1 * u2 j := by
              have : κ * ((alpha1 + alpha2)⁻¹ * u2 j) = (κ * (alpha1 + alpha2)⁻¹) * u2 j := by ring
              rw [this]; exact mul_le_mul_of_nonneg_right hfac_le (hu2_nn j)
            linarith
          have hid : c ⬝ᵥ x - d =
              (∑ j : Fin m, (u2 j - κ * DashG09MixingRankAndMIRProofCore.posPart (-lam j)) *
                ((A *ᵥ x) j - b j)) +
              κ * ((∑ j : Fin m,
                DashG09MixingRankAndMIRProofCore.posPart (-lam j) * ((A *ᵥ x) j - b j)) +
                β * (intDot π x - ((π₀ + 1 : ℤ) : ℚ))) + δ2 := by
            have hκβ : κ * β = alpha2 := div_mul_cancel₀ _ hβ_pos.ne'
            have hsum_split : ∑ j : Fin m,
                (u2 j - κ * DashG09MixingRankAndMIRProofCore.posPart (-lam j)) *
                  ((A *ᵥ x) j - b j) =
                u2 ⬝ᵥ (A *ᵥ x - b) - κ * ∑ j : Fin m,
                  DashG09MixingRankAndMIRProofCore.posPart (-lam j) * ((A *ᵥ x) j - b j) := by
              simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
                ← Finset.mul_sum, mul_assoc]
            rw [hsum_split]
            calc c ⬝ᵥ x - d
                = u2 ⬝ᵥ (A *ᵥ x - b) + alpha2 * (intDot π x - ((π₀ + 1 : ℤ) : ℚ)) + δ2 := hcxd2
              _ = u2 ⬝ᵥ (A *ᵥ x - b) + (κ * β) * (intDot π x - ((π₀ + 1 : ℤ) : ℚ)) + δ2 := by
                  rw [hκβ]
              _ = _ := by ring
          have hκM : 0 ≤ κ * ((∑ j : Fin m,
              DashG09MixingRankAndMIRProofCore.posPart (-lam j) * ((A *ᵥ x) j - b j)) +
              β * (intDot π x - ((π₀ + 1 : ℤ) : ℚ))) := mul_nonneg hκ_pos.le hM_nn
          linarith
        · have hsl := mirIneq_slack_eq_pos A b lam x
          rw [hceil_beta.1, hceil_beta.2, hAtlam, hpiq_dot] at hsl
          have hM_nn : 0 ≤ (∑ j : Fin m,
              DashG09MixingRankAndMIRProofCore.posPart (lam j) * ((A *ᵥ x) j - b j)) -
              (1 - β) * (intDot π x - ((π₀ : ℤ) : ℚ)) := by
            push_cast at hsl ⊢; linarith
          have h1β_pos : 0 < 1 - β := by linarith
          let κ : ℚ := alpha1 / (1 - β)
          have hκ_pos : 0 < κ := div_pos ha1_pos h1β_pos
          have hfac_le : κ * (alpha1 + alpha2)⁻¹ ≤ 1 := by
            have h1β_ge : alpha1 / (alpha1 + alpha2) ≤ 1 - β := by
              have h1β_eq : 1 - β = (alpha1 + δ2 - δ1) / (alpha1 + alpha2) := by
                dsimp [β]; field_simp [hsum_pos.ne']; ring
              rw [h1β_eq]; exact div_le_div_of_nonneg_right (by linarith) hsum_pos.le
            have hmul := mul_le_mul_of_nonneg_left h1β_ge hκ_pos.le
            have hcancel1 : κ * (1 - β) = alpha1 := div_mul_cancel₀ _ h1β_pos.ne'
            have h1' : κ * (alpha1 / (alpha1 + alpha2)) ≤ κ * (1 - β) := hmul
            rw [hcancel1] at h1'
            have h2' : κ * (alpha1 / (alpha1 + alpha2)) = alpha1 * (κ * (alpha1 + alpha2)⁻¹) := by
              ring
            rw [h2'] at h1'
            exact le_of_mul_le_mul_left (by linarith) ha1_pos
          have hw_nn : 0 ≤ ∑ j : Fin m,
              (u1 j - κ * DashG09MixingRankAndMIRProofCore.posPart (lam j)) *
                ((A *ᵥ x) j - b j) := by
            refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sub_nonneg.mpr (hxP j))
            have hpos_le :
                DashG09MixingRankAndMIRProofCore.posPart (lam j) ≤ (alpha1 + alpha2)⁻¹ * u1 j := by
              refine DashG09MixingRankAndMIRProofCore.posPart_le_of_le ?_
                (mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hu1_nn j))
              have hlamj : lam j = (alpha1 + alpha2)⁻¹ * (u1 j - u2 j) := rfl
              rw [hlamj]
              exact mul_le_mul_of_nonneg_left (by linarith [hu2_nn j]) (inv_nonneg.mpr hsum_pos.le)
            have hmul := mul_le_mul_of_nonneg_left hpos_le hκ_pos.le
            have hmul2 : κ * ((alpha1 + alpha2)⁻¹ * u1 j) ≤ 1 * u1 j := by
              have : κ * ((alpha1 + alpha2)⁻¹ * u1 j) = (κ * (alpha1 + alpha2)⁻¹) * u1 j := by ring
              rw [this]; exact mul_le_mul_of_nonneg_right hfac_le (hu1_nn j)
            linarith
          have hid : c ⬝ᵥ x - d =
              (∑ j : Fin m, (u1 j - κ * DashG09MixingRankAndMIRProofCore.posPart (lam j)) *
                ((A *ᵥ x) j - b j)) +
              κ * ((∑ j : Fin m,
                DashG09MixingRankAndMIRProofCore.posPart (lam j) * ((A *ᵥ x) j - b j)) -
                (1 - β) * (intDot π x - (π₀ : ℚ))) + δ1 := by
            have hκ1β : κ * (1 - β) = alpha1 := div_mul_cancel₀ _ h1β_pos.ne'
            have hsum_split : ∑ j : Fin m,
                (u1 j - κ * DashG09MixingRankAndMIRProofCore.posPart (lam j)) *
                  ((A *ᵥ x) j - b j) =
                u1 ⬝ᵥ (A *ᵥ x - b) - κ * ∑ j : Fin m,
                  DashG09MixingRankAndMIRProofCore.posPart (lam j) * ((A *ᵥ x) j - b j) := by
              simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
                ← Finset.mul_sum, mul_assoc]
            rw [hsum_split]
            calc c ⬝ᵥ x - d
                = u1 ⬝ᵥ (A *ᵥ x - b) - alpha1 * (intDot π x - (π₀ : ℚ)) + δ1 := hcxd1
              _ = u1 ⬝ᵥ (A *ᵥ x - b) - (κ * (1 - β)) * (intDot π x - (π₀ : ℚ)) + δ1 := by
                  rw [hκ1β]
              _ = _ := by ring
          have hκM : 0 ≤ κ * ((∑ j : Fin m,
              DashG09MixingRankAndMIRProofCore.posPart (lam j) * ((A *ᵥ x) j - b j)) -
              (1 - β) * (intDot π x - (π₀ : ℚ))) := mul_nonneg hκ_pos.le hM_nn
          linarith
    · push Not at hne2
      obtain ⟨lam, hlam_nn, hAtlam, hlamb_gt⟩ :=
        exists_farkas_empty_le_branch A b (-πq) (-((π₀ + 1 : ℤ) : ℚ)) ⟨x, hxP⟩
          (fun y hy => by rw [neg_dotProduct, hpiq_dot]; linarith [hne2 y hy])
      let u : Fin m → ℚ := -lam
      have hAtu : Aᵀ *ᵥ u = πq := by rw [Matrix.mulVec_neg, hAtlam, neg_neg]
      have hu_mult : IsMirMultiplier I A u :=
        ⟨fun i _ => ⟨π i, by rw [hAtu]⟩, fun i hi => by
          rw [hAtu]; dsimp [πq]; exact_mod_cast hπ i hi⟩
      have hu_b_lt : u ⬝ᵥ b < ((π₀ + 1 : ℤ) : ℚ) := by rw [neg_dotProduct]; linarith
      rcases le_or_gt (u ⬝ᵥ b) (π₀ : ℚ) with hle0 | hgt0
      · have hle_x : intDot π x ≤ (π₀ : ℚ) := by
          have h1' : lam ⬝ᵥ b ≤ lam ⬝ᵥ (A *ᵥ x) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxP j) (hlam_nn j)
          rw [← transpose_mulVec_dot, hAtlam, neg_dotProduct, hpiq_dot] at h1'
          rw [neg_dotProduct] at hle0
          linarith
        exact h1 x hxP hle_x
      · have hmir := hxMIR u hu_mult
        change (mirIneq A b u).rhs ≤ (mirIneq A b u).coeff ⬝ᵥ x at hmir
        let β := u ⬝ᵥ b - (π₀ : ℚ)
        have hβ_pos : 0 < β := by dsimp [β]; linarith
        have hβ_lt1 : β < 1 := by dsimp [β]; push_cast at hu_b_lt; linarith
        have hcb := mirBeta_eq_of_sub_int hβ_pos hβ_lt1.le rfl
        have hsl := mirIneq_slack_eq_pos A b u x
        rw [hcb.1, hcb.2, hAtu, hpiq_dot] at hsl
        have hpos0 : ∀ j, DashG09MixingRankAndMIRProofCore.posPart (u j) = 0 := fun j =>
          max_eq_right (by change -lam j ≤ 0; linarith [hlam_nn j])
        have hsum0 : ∑ j : Fin m,
            DashG09MixingRankAndMIRProofCore.posPart (u j) * ((A *ᵥ x) j - b j) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hpos0 j, zero_mul]
        rw [hsum0, zero_sub] at hsl
        have h1β_pos : 0 < 1 - β := by linarith
        have hle_x : intDot π x ≤ (π₀ : ℚ) := by
          have hneg_prod : 0 ≤ -(1 - β) * (intDot π x - (π₀ : ℚ)) := by
            push_cast at hsl ⊢; linarith
          have hnonpos : (1 - β) * (intDot π x - (π₀ : ℚ)) ≤ 0 := by linarith
          have hdiff : intDot π x - (π₀ : ℚ) ≤ 0 := by nlinarith
          linarith
        exact h1 x hxP hle_x
  · push Not at hne1
    obtain ⟨lam, hlam_nn, hAtlam, hlamb_gt⟩ :=
      exists_farkas_empty_le_branch A b πq (π₀ : ℚ) ⟨x, hxP⟩
        (fun y hy => by rw [hpiq_dot]; exact not_le_of_gt (hne1 y hy))
    have hlam_mult : IsMirMultiplier I A lam :=
      ⟨fun i _ => ⟨π i, by rw [hAtlam]⟩, fun i hi => by
        rw [hAtlam]; dsimp [πq]; exact_mod_cast hπ i hi⟩
    have hmir := hxMIR lam hlam_mult
    change (mirIneq A b lam).rhs ≤ (mirIneq A b lam).coeff ⬝ᵥ x at hmir
    have hpos_neg : ∀ j, DashG09MixingRankAndMIRProofCore.posPart (-lam j) = 0 := fun j =>
      max_eq_right (by linarith [hlam_nn j])
    rcases le_or_gt ((π₀ + 1 : ℤ) : ℚ) (lam ⬝ᵥ b) with hge1 | hlt1
    · have hge_x : ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x := by
        have h1' : lam ⬝ᵥ b ≤ lam ⬝ᵥ (A *ᵥ x) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxP j) (hlam_nn j)
        rw [← transpose_mulVec_dot, hAtlam, hpiq_dot] at h1'
        linarith
      exact h2 x hxP hge_x
    · let β := lam ⬝ᵥ b - (π₀ : ℚ)
      have hβ_pos : 0 < β := by dsimp [β]; linarith
      have hβ_lt1 : β < 1 := by dsimp [β]; push_cast at hlt1; linarith
      have hcb := mirBeta_eq_of_sub_int hβ_pos hβ_lt1.le rfl
      have hsl := mirIneq_slack_eq A b lam x
      rw [hcb.1, hcb.2, hAtlam, hpiq_dot] at hsl
      have hsum0 : ∑ j : Fin m,
          DashG09MixingRankAndMIRProofCore.posPart (-lam j) * ((A *ᵥ x) j - b j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hpos_neg j, zero_mul]
      rw [hsum0, zero_add] at hsl
      have hge_x : ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x := by
        have hprod : 0 ≤ β * (intDot π x - ((π₀ + 1 : ℤ) : ℚ)) := by linarith
        have hdiff := (mul_nonneg_iff.mp hprod).elim (fun h => h.2) (fun h => by linarith)
        linarith
      exact h2 x hxP hge_x

/-- Translating any point in `mixedSplitDisjunction (gePoly A b) π π₀` by a recession direction
`d` satisfying `0 ≤ (A *ᵥ d) j` for all `j` remains inside the split disjunction. -/
private theorem add_recession_mem_mixedSplitDisjunction {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (π : Fin n → ℤ) (π₀ : ℤ)
    {w d : Fin n → ℚ} (hw : w ∈ mixedSplitDisjunction (gePoly A b) π π₀)
    (hd : ∀ j : Fin m, 0 ≤ (A *ᵥ d) j) :
    w + d ∈ mixedSplitDisjunction (gePoly A b) π π₀ := by
  let S := mixedSplitDisjunction (gePoly A b) π π₀
  let T : Set (Fin n → ℚ) := {u | u + d ∈ S}
  have hT_conv : Convex ℚ T := by
    intro u hu v hv a b0 ha hb0 hab
    change (a • u + b0 • v) + d ∈ S
    have heq : (a • u + b0 • v) + d = a • (u + d) + b0 • (v + d) := by
      calc (a • u + b0 • v) + d = (a • u + b0 • v) + (a + b0) • d := by rw [hab, one_smul]
        _ = _ := by module
    rw [heq]
    exact convex_convexHull ℚ _ hu hv ha hb0 hab
  have hbase : {y ∈ gePoly A b | intDot π y ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π y} ⊆
      T := by
    rintro y ⟨hyP, hySplit⟩
    change y + d ∈ S
    have hydP : y + d ∈ gePoly A b := fun j => by
      have h1 : b j ≤ (A *ᵥ y) j := hyP j
      have h2 : 0 ≤ (A *ᵥ d) j := hd j
      rw [Matrix.mulVec_add, Pi.add_apply]
      linarith
    have hgeP : ∀ t : ℚ, 0 ≤ t → y + t • d ∈ gePoly A b := fun t ht j => by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hyP j, mul_nonneg ht (hd j)]
    rcases le_or_gt (intDot π (y + d)) (π₀ : ℚ) with hle0 | hgt0
    · exact subset_convexHull ℚ _ (Set.mem_sep hydP (Or.inl hle0))
    rcases le_or_gt ((π₀ + 1 : ℤ) : ℚ) (intDot π (y + d)) with hge1 | hlt1
    · exact subset_convexHull ℚ _ (Set.mem_sep hydP (Or.inr hge1))
    have hpid : intDot π (y + d) = intDot π y + intDot π d := by
      simp only [intDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hpid_t : ∀ t : ℚ, intDot π (y + t • d) = intDot π y + t * intDot π d := fun t => by
      simp only [intDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg (intDot π y + ·) ?_
      exact Finset.sum_congr rfl fun i _ => by ring
    rcases hySplit with hy_le | hy_ge
    · have hpos_d : 0 < intDot π d := by linarith
      let t₀ : ℚ := (((π₀ + 1 : ℤ) : ℚ) - intDot π y) / intDot π d
      have ht₀_gt1 : 1 < t₀ := by
        dsimp [t₀]; rw [lt_div_iff₀ hpos_d]; linarith
      have ht₀_pos : 0 < t₀ := lt_trans zero_lt_one ht₀_gt1
      have hy_end : y + t₀ • d ∈
          {z ∈ gePoly A b | intDot π z ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π z} := by
        refine Set.mem_sep (hgeP t₀ ht₀_pos.le) (Or.inr ?_)
        rw [hpid_t]
        have hcancel : t₀ * intDot π d = ((π₀ + 1 : ℤ) : ℚ) - intDot π y := by
          dsimp [t₀]; field_simp [hpos_d.ne']
        linarith
      have hcomb : y + d = (1 - t₀⁻¹) • y + t₀⁻¹ • (y + t₀ • d) := by
        have hne : t₀ ≠ 0 := ht₀_pos.ne'
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hne]; ring
      have ha : 0 ≤ 1 - t₀⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht₀_gt1.le)
      have hb : 0 ≤ t₀⁻¹ := inv_nonneg.mpr ht₀_pos.le
      rw [hcomb]
      exact convex_convexHull ℚ _ (subset_convexHull ℚ _ (Set.mem_sep hyP (Or.inl hy_le)))
        (subset_convexHull ℚ _ hy_end) ha hb (by ring)
    · have hneg_d : intDot π d < 0 := by linarith
      have hpid_ne : intDot π d ≠ 0 := hneg_d.ne
      let nd : ℚ := -intDot π d
      have hnd_pos : 0 < nd := by dsimp [nd]; linarith
      let t₀ : ℚ := (intDot π y - (π₀ : ℚ)) / nd
      have ht₀_gt1 : 1 < t₀ := by
        dsimp [t₀, nd]; rw [lt_div_iff₀ hnd_pos]; linarith
      have ht₀_pos : 0 < t₀ := lt_trans zero_lt_one ht₀_gt1
      have hy_end : y + t₀ • d ∈
          {z ∈ gePoly A b | intDot π z ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π z} := by
        refine Set.mem_sep (hgeP t₀ ht₀_pos.le) (Or.inl ?_)
        rw [hpid_t]
        have hcancel : t₀ * intDot π d = -(intDot π y - (π₀ : ℚ)) := by
          dsimp [t₀, nd]; field_simp [hnd_pos.ne', hpid_ne]
        linarith
      have hcomb : y + d = (1 - t₀⁻¹) • y + t₀⁻¹ • (y + t₀ • d) := by
        have hne : t₀ ≠ 0 := ht₀_pos.ne'
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hne]; ring
      have ha : 0 ≤ 1 - t₀⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht₀_gt1.le)
      have hb : 0 ≤ t₀⁻¹ := inv_nonneg.mpr ht₀_pos.le
      rw [hcomb]
      exact convex_convexHull ℚ _ (subset_convexHull ℚ _ (Set.mem_sep hyP (Or.inr hy_ge)))
        (subset_convexHull ℚ _ hy_end) ha hb (by ring)
  exact convexHull_min hbase hT_conv hw

/-- Every single split disjunction `mixedSplitDisjunction (gePoly A b) π π₀` with both branches
nonempty admits an explicit `V`-representation `conv(X) + cone(R)`. -/
theorem conv_union_split_branches_eq_vrep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (π : Fin n → ℤ) (π₀ : ℤ)
    (hne1 : ∃ x1 ∈ gePoly A b, intDot π x1 ≤ (π₀ : ℚ))
    (hne2 : ∃ x2 ∈ gePoly A b, ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x2) :
    ∃ (k l : ℕ) (X : Fin k → Fin n → ℚ) (R : Fin l → Fin n → ℚ),
      0 < k ∧
      mixedSplitDisjunction (gePoly A b) π π₀ =
        convexHull ℚ (Set.range X) + (PointedCone.hull ℚ (Set.range R) : Set (Fin n → ℚ)) ∧
      (∀ i : Fin k, X i ∈ gePoly A b ∧
        (intDot π (X i) ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π (X i))) ∧
      (∀ j : Fin l, ∀ r : Fin m, 0 ≤ (A *ᵥ R j) r) := by
  let πq : Fin n → ℚ := fun i => (π i : ℚ)
  let A1 : Matrix (Fin (m + 1)) (Fin n) ℚ := Matrix.of fun r => Fin.cases πq (fun j => -A j) r
  let b1 : Fin (m + 1) → ℚ := Fin.cases (π₀ : ℚ) (fun j => -b j)
  let A2 : Matrix (Fin (m + 1)) (Fin n) ℚ := Matrix.of fun r => Fin.cases (-πq) (fun j => -A j) r
  let b2 : Fin (m + 1) → ℚ := Fin.cases (-((π₀ + 1 : ℤ) : ℚ)) (fun j => -b j)
  let φ1 : ℕ := ∑ i : Fin (m + 1), ineqBitSize (A1 i) (b1 i)
  let φ2 : ℕ := ∑ i : Fin (m + 1), ineqBitSize (A2 i) (b2 i)
  have hφ1 : ∀ i, ineqBitSize (A1 i) (b1 i) ≤ φ1 := fun i =>
    Finset.single_le_sum (f := fun r => ineqBitSize (A1 r) (b1 r))
      (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
  have hφ2 : ∀ i, ineqBitSize (A2 i) (b2 i) ≤ φ2 := fun i =>
    Finset.single_le_sum (f := fun r => ineqBitSize (A2 r) (b2 r))
      (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨k1, l1, x1, y1, hP1, _, _, hy1_ray⟩ :=
    polyhedron_hrep_to_vrep_bounded (Nat.succ_pos m) A1 b1 φ1 hφ1
  obtain ⟨k2, l2, x2, y2, hP2, _, _, hy2_ray⟩ :=
    polyhedron_hrep_to_vrep_bounded (Nat.succ_pos m) A2 b2 φ2 hφ2
  have hA1_0 : ∀ z : Fin n → ℚ, (A1 *ᵥ z) 0 = intDot π z := fun _ => rfl
  have hP1_eq : {z : Fin n → ℚ | A1 *ᵥ z ≤ b1} =
      {z ∈ gePoly A b | intDot π z ≤ (π₀ : ℚ)} := by
    ext z
    simp only [Set.mem_ofPred_eq, gePoly]
    constructor
    · intro hz
      refine ⟨fun j => ?_, ?_⟩
      · have := hz j.succ
        simp only [A1, b1, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
          Pi.neg_apply, neg_mul] at this
        rw [Finset.sum_neg_distrib] at this
        change -(A j ⬝ᵥ z) ≤ -b j at this
        change b j ≤ A j ⬝ᵥ z
        linarith
      · rw [← hA1_0 z]; exact hz 0
    · rintro ⟨hzP, hzS⟩ r
      refine Fin.cases ?_ (fun j => ?_) r
      · rw [hA1_0 z]; exact hzS
      · simp only [A1, b1, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
          Pi.neg_apply, neg_mul]
        rw [Finset.sum_neg_distrib]
        exact neg_le_neg (by simpa [Matrix.mulVec, dotProduct] using hzP j)
  have hP2_eq : {z : Fin n → ℚ | A2 *ᵥ z ≤ b2} =
      {z ∈ gePoly A b | ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π z} := by
    ext z
    simp only [Set.mem_ofPred_eq, gePoly]
    constructor
    · intro hz
      refine ⟨fun j => ?_, ?_⟩
      · have := hz j.succ
        simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
          Pi.neg_apply, neg_mul] at this
        rw [Finset.sum_neg_distrib] at this
        change -(A j ⬝ᵥ z) ≤ -b j at this
        change b j ≤ A j ⬝ᵥ z
        linarith
      · have h0 := hz 0
        simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
          Pi.neg_apply, neg_mul] at h0
        rw [Finset.sum_neg_distrib] at h0
        change -intDot π z ≤ -((π₀ + 1 : ℤ) : ℚ) at h0
        linarith
    · rintro ⟨hzP, hzS⟩ r
      refine Fin.cases ?_ (fun j => ?_) r
      · simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
          Pi.neg_apply, neg_mul]
        rw [Finset.sum_neg_distrib]
        change -intDot π z ≤ -((π₀ + 1 : ℤ) : ℚ)
        linarith
      · simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
          Pi.neg_apply, neg_mul]
        rw [Finset.sum_neg_distrib]
        exact neg_le_neg (by simpa [Matrix.mulVec, dotProduct] using hzP j)
  have hk1_pos : 0 < k1 := by
    by_contra hk0
    have hk0' : k1 = 0 := by omega
    subst hk0'
    rcases hne1 with ⟨z0, hz0⟩
    have hz0' : z0 ∈ {z : Fin n → ℚ | A1 *ᵥ z ≤ b1} := hP1_eq ▸ hz0
    rw [hP1] at hz0'
    simp [Set.range_eq_empty] at hz0'
  have hk2_pos : 0 < k2 := by
    by_contra hk0
    have hk0' : k2 = 0 := by omega
    subst hk0'
    rcases hne2 with ⟨z0, hz0⟩
    have hz0' : z0 ∈ {z : Fin n → ℚ | A2 *ᵥ z ≤ b2} := hP2_eq ▸ hz0
    rw [hP2] at hz0'
    simp [Set.range_eq_empty] at hz0'
  let X : Fin (k1 + k2) → Fin n → ℚ := Fin.addCases x1 x2
  let R : Fin (l1 + l2) → Fin n → ℚ :=
    Fin.addCases (fun j => intVecToRat (y1 j)) (fun j => intVecToRat (y2 j))
  have hX_mem : ∀ i : Fin (k1 + k2), X i ∈ gePoly A b ∧
      (intDot π (X i) ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π (X i)) := by
    intro i
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · have hx1_mem : x1 i1 ∈ convexHull ℚ (Set.range x1) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y1 j)) : Set (Fin n → ℚ)) :=
        ⟨x1 i1, subset_convexHull ℚ _ ⟨i1, rfl⟩, 0, Submodule.zero_mem _, add_zero _⟩
      rw [← hP1, hP1_eq] at hx1_mem
      simpa [X] using And.intro hx1_mem.1 (Or.inl hx1_mem.2)
    · have hx2_mem : x2 i2 ∈ convexHull ℚ (Set.range x2) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y2 j)) : Set (Fin n → ℚ)) :=
        ⟨x2 i2, subset_convexHull ℚ _ ⟨i2, rfl⟩, 0, Submodule.zero_mem _, add_zero _⟩
      rw [← hP2, hP2_eq] at hx2_mem
      simpa [X] using And.intro hx2_mem.1 (Or.inr hx2_mem.2)
  have hR_ray : ∀ j : Fin (l1 + l2), ∀ r : Fin m, 0 ≤ (A *ᵥ R j) r := by
    intro j r
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
    · have h1 := hy1_ray j1 r.succ
      simp only [A1, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ, Pi.neg_apply,
        neg_mul, Pi.zero_apply] at h1
      rw [Finset.sum_neg_distrib] at h1
      change -(A r ⬝ᵥ intVecToRat (y1 j1)) ≤ 0 at h1
      have hR1 : R (Fin.castAdd l2 j1) = intVecToRat (y1 j1) := by simp [R]
      rw [hR1]; change 0 ≤ A r ⬝ᵥ intVecToRat (y1 j1); linarith
    · have h2 := hy2_ray j2 r.succ
      simp only [A2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ, Pi.neg_apply,
        neg_mul, Pi.zero_apply] at h2
      rw [Finset.sum_neg_distrib] at h2
      change -(A r ⬝ᵥ intVecToRat (y2 j2)) ≤ 0 at h2
      have hR2 : R (Fin.natAdd l1 j2) = intVecToRat (y2 j2) := by simp [R]
      rw [hR2]; change 0 ≤ A r ⬝ᵥ intVecToRat (y2 j2); linarith
  have hQ_eq : mixedSplitDisjunction (gePoly A b) π π₀ =
      convexHull ℚ (Set.range X) + (PointedCone.hull ℚ (Set.range R) : Set (Fin n → ℚ)) := by
    let Q : Set (Fin n → ℚ) :=
      convexHull ℚ (Set.range X) + (PointedCone.hull ℚ (Set.range R) : Set (Fin n → ℚ))
    have hQ_conv : Convex ℚ Q :=
      (convex_convexHull ℚ _).add (PointedCone.hull ℚ (Set.range R)).convex
    have h_sub_Q : {z ∈ gePoly A b |
        intDot π z ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π z} ⊆ Q := by
      rintro z ⟨hzP, hzS⟩
      rcases hzS with hz1 | hz2
      · have hz1' : z ∈ {w : Fin n → ℚ | A1 *ᵥ w ≤ b1} := hP1_eq ▸ ⟨hzP, hz1⟩
        rw [hP1] at hz1'
        rcases hz1' with ⟨u, hu, v, hv, rfl⟩
        refine ⟨u, convexHull_mono ?_ hu, v, ?_, rfl⟩
        · rintro _ ⟨i1, rfl⟩; exact ⟨Fin.castAdd k2 i1, by simp [X]⟩
        · exact Submodule.span_mono (by
            rintro _ ⟨j1, rfl⟩; exact ⟨Fin.castAdd l2 j1, by simp [R]⟩) hv
      · have hz2' : z ∈ {w : Fin n → ℚ | A2 *ᵥ w ≤ b2} := hP2_eq ▸ ⟨hzP, hz2⟩
        rw [hP2] at hz2'
        rcases hz2' with ⟨u, hu, v, hv, rfl⟩
        refine ⟨u, convexHull_mono ?_ hu, v, ?_, rfl⟩
        · rintro _ ⟨i2, rfl⟩; exact ⟨Fin.natAdd k1 i2, by simp [X]⟩
        · exact Submodule.span_mono (by
            rintro _ ⟨j2, rfl⟩; exact ⟨Fin.natAdd l1 j2, by simp [R]⟩) hv
    refine Set.Subset.antisymm (convexHull_min h_sub_Q hQ_conv) ?_
    rintro z ⟨u, hu, v, hv, rfl⟩
    have hu_mem : u ∈ mixedSplitDisjunction (gePoly A b) π π₀ :=
      convexHull_mono (by rintro _ ⟨i, rfl⟩; exact hX_mem i) hu
    have hv_ray : ∀ r : Fin m, 0 ≤ (A *ᵥ v) r := by
      change v ∈ PointedCone.hull ℚ (Set.range R) at hv
      rw [PointedCone.mem_hull_set] at hv
      rcases hv with ⟨c, hsupp, hnn, rfl⟩
      intro r
      rw [Finsupp.sum]
      change 0 ≤ A r ⬝ᵥ ∑ w ∈ c.support, c w • w
      rw [dotProduct_sum]
      refine Finset.sum_nonneg fun w hw => ?_
      rw [dotProduct_smul, smul_eq_mul]
      rcases hsupp hw with ⟨j, rfl⟩
      exact mul_nonneg (hnn _) (hR_ray j r)
    exact add_recession_mem_mixedSplitDisjunction A b π π₀ hu_mem hv_ray
  exact ⟨k1 + k2, l1 + l2, X, R, by omega, hQ_eq, hX_mem, hR_ray⟩

/-- Every single mixed split disjunction of a rational polyhedron `gePoly A b` is a rational
polyhedron over `ℚ`. -/
theorem mixedSplitDisjunction_isRationalPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (π : Fin n → ℤ) (π₀ : ℤ) :
    IsRationalPolyhedron (mixedSplitDisjunction (gePoly A b) π π₀) := by
  by_cases hne1 : ∃ x1 ∈ gePoly A b, intDot π x1 ≤ (π₀ : ℚ)
  · by_cases hne2 : ∃ x2 ∈ gePoly A b, ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x2
    · obtain ⟨k, l, X, R, _, hQ_eq, _, _⟩ :=
        conv_union_split_branches_eq_vrep A b π π₀ hne1 hne2
      rw [hQ_eq]
      let ψ : ℕ := n + ∑ i : Fin k, vecBitSize (X i) + ∑ j : Fin l, vecBitSize (R j)
      have hnψ : n ≤ ψ := by omega
      have hX : ∀ i : Fin k, vecBitSize (X i) ≤ ψ := fun i => by
        have hle := Finset.single_le_sum (f := fun r => vecBitSize (X r))
          (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hR : ∀ j : Fin l, vecBitSize (R j) ≤ ψ := fun j => by
        have hle := Finset.single_le_sum (f := fun r => vecBitSize (R r))
          (fun r _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      exact (schrijver_vrep_to_hrep_bitSize_bound X R ψ hnψ hX hR).1
    · push Not at hne2
      let πq : Fin n → ℚ := fun i => (π i : ℚ)
      let A1 : Matrix (Fin (m + 1)) (Fin n) ℚ := Matrix.of fun r => Fin.cases πq (fun j => -A j) r
      let b1 : Fin (m + 1) → ℚ := Fin.cases (π₀ : ℚ) (fun j => -b j)
      have hA1_0 : ∀ z : Fin n → ℚ, (A1 *ᵥ z) 0 = intDot π z := fun _ => rfl
      have heq : mixedSplitDisjunction (gePoly A b) π π₀ = {z : Fin n → ℚ | A1 *ᵥ z ≤ b1} := by
        have hset : {z ∈ gePoly A b |
            intDot π z ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π z} =
            {z : Fin n → ℚ | A1 *ᵥ z ≤ b1} := by
          ext z
          simp only [Set.mem_ofPred_eq, gePoly]
          constructor
          · rintro ⟨hzP, hz1 | hz2⟩
            · refine Fin.cases ?_ (fun j => ?_)
              · rw [hA1_0 z]; exact hz1
              · simp only [A1, b1, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
                  Pi.neg_apply, neg_mul]
                rw [Finset.sum_neg_distrib]
                exact neg_le_neg (by simpa [Matrix.mulVec, dotProduct] using hzP j)
            · exact False.elim (not_le_of_gt (hne2 z hzP) hz2)
          · intro hz
            refine ⟨fun j => ?_, Or.inl ?_⟩
            · have := hz j.succ
              simp only [A1, b1, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
                Pi.neg_apply, neg_mul] at this
              rw [Finset.sum_neg_distrib] at this
              change -(A j ⬝ᵥ z) ≤ -b j at this
              change b j ≤ A j ⬝ᵥ z
              linarith
            · rw [← hA1_0 z]; exact hz 0
        unfold mixedSplitDisjunction
        rw [hset]
        exact (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
          ⟨m + 1, A1, b1, rfl⟩).convexHull_eq
      exact ⟨m + 1, A1, b1, heq⟩
  · push Not at hne1
    by_cases hne2 : ∃ x2 ∈ gePoly A b, ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x2
    · let πq : Fin n → ℚ := fun i => (π i : ℚ)
      let A2 : Matrix (Fin (m + 1)) (Fin n) ℚ :=
        Matrix.of fun r => Fin.cases (-πq) (fun j => -A j) r
      let b2 : Fin (m + 1) → ℚ := Fin.cases (-((π₀ + 1 : ℤ) : ℚ)) (fun j => -b j)
      have heq : mixedSplitDisjunction (gePoly A b) π π₀ = {z : Fin n → ℚ | A2 *ᵥ z ≤ b2} := by
        have hset : {z ∈ gePoly A b |
            intDot π z ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π z} =
            {z : Fin n → ℚ | A2 *ᵥ z ≤ b2} := by
          ext z
          simp only [Set.mem_ofPred_eq, gePoly]
          constructor
          · rintro ⟨hzP, hz1 | hz2⟩
            · exact False.elim (not_le_of_gt (hne1 z hzP) hz1)
            · refine Fin.cases ?_ (fun j => ?_)
              · simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
                  Pi.neg_apply, neg_mul]
                rw [Finset.sum_neg_distrib]
                change -intDot π z ≤ -((π₀ + 1 : ℤ) : ℚ)
                linarith
              · simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
                  Pi.neg_apply, neg_mul]
                rw [Finset.sum_neg_distrib]
                exact neg_le_neg (by simpa [Matrix.mulVec, dotProduct] using hzP j)
          · intro hz
            refine ⟨fun j => ?_, Or.inr ?_⟩
            · have := hz j.succ
              simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
                Pi.neg_apply, neg_mul] at this
              rw [Finset.sum_neg_distrib] at this
              change -(A j ⬝ᵥ z) ≤ -b j at this
              change b j ≤ A j ⬝ᵥ z
              linarith
            · have h0 := hz 0
              simp only [A2, b2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
                Pi.neg_apply, neg_mul] at h0
              rw [Finset.sum_neg_distrib] at h0
              change -intDot π z ≤ -((π₀ + 1 : ℤ) : ℚ) at h0
              linarith
        unfold mixedSplitDisjunction
        rw [hset]
        exact (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
          ⟨m + 1, A2, b2, rfl⟩).convexHull_eq
      exact ⟨m + 1, A2, b2, heq⟩
    · push Not at hne2
      have hset : {z ∈ gePoly A b |
          intDot π z ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hzP, hz1 | hz2⟩
        · exact not_le_of_gt (hne1 z hzP) hz1
        · exact not_le_of_gt (hne2 z hzP) hz2
      refine ⟨1, 0, fun _ => -1, ?_⟩
      unfold mixedSplitDisjunction
      rw [hset, convexHull_empty]
      ext z
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, Matrix.zero_mulVec]
      constructor
      · intro h; exact False.elim h
      · intro h
        have h0 := h 0
        dsimp only [Pi.zero_apply] at h0
        linarith

/-- **Section 4.2 Equivalence (`DashG09`):** On every rational polyhedron `gePoly A b`, the
elementary MIR closure `mirClosure I A b` equals the mixed elementary split closure
`mixedSplitClosure I (gePoly A b)`. -/
theorem mirClosure_eq_mixedSplitClosure {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    mirClosure I A b = mixedSplitClosure I (gePoly A b) := by
  refine Set.Subset.antisymm ?_ (mixedSplitClosure_subset_mirClosure I A b)
  intro x hxMIR
  simp only [mixedSplitClosure, Set.mem_iInter]
  intro π hπ π₀
  obtain ⟨m', A', b', hpoly⟩ := mixedSplitDisjunction_isRationalPolyhedron A b π π₀
  rw [hpoly]
  intro r
  have hrow_valid : ∀ y ∈ gePoly A b,
      (intDot π y ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π y) →
      -(b' r) ≤ (-A' r) ⬝ᵥ y := by
    intro y hyP hySplit
    have hy_mem : y ∈ mixedSplitDisjunction (gePoly A b) π π₀ :=
      subset_convexHull ℚ _ ⟨hyP, hySplit⟩
    rw [hpoly] at hy_mem
    have hyr : (A' *ᵥ y) r ≤ b' r := hy_mem r
    rw [neg_dotProduct]
    change A' r ⬝ᵥ y ≤ b' r at hyr
    linarith
  have hx_row := valid_on_mirClosure_of_split_valid A b π hπ π₀ (-A' r) (-(b' r))
    (fun y hyP hy1 => hrow_valid y hyP (Or.inl hy1))
    (fun y hyP hy2 => hrow_valid y hyP (Or.inr hy2))
    x hxMIR
  rw [neg_dotProduct] at hx_row
  change A' r ⬝ᵥ x ≤ b' r
  linarith

/-- Specialization of `mirClosure_eq_mixedSplitClosure` to pure-integer systems (`I = Finset.univ`),
bridging to `PNP.DashD21LatticeSplitClosuresCore.splitClosure`. -/
theorem mirClosure_univ_eq_splitClosure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    mirClosure (Finset.univ : Finset (Fin n)) A b = splitClosure (gePoly A b) := by
  rw [mirClosure_eq_mixedSplitClosure, mixedSplitClosure_univ_eq]

/-- **`Theorem 2.2` (`DashG09`) Transfer to Mixed Split Closure:** for `0 < b₀ < b₁ < 1 / 2`, the
two-term Type I mixing inequality `s + b₀ z₀ + (b₁ - b₀) z₁ ≥ b₁` is violated by a point in
`mixedSplitClosure (mixingIntVars 2) (mixingSetLP ![b₀, b₁])`. -/
theorem mix1_two_term_not_valid_on_mixedSplitClosure {b₀ b₁ : ℚ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁)
    (hb₁ : b₁ < 1 / 2) :
    ∃ x ∈ mixedSplitClosure (mixingIntVars 2) (mixingSetLP ![b₀, b₁]),
      ¬ (mix1SetIneq ![b₀, b₁] Finset.univ ⟨0, Finset.mem_univ _⟩).Satisfies x := by
  obtain ⟨x, hxMIR, hxNot⟩ := mix1_two_term_not_valid_on_mirClosure hb₀ hb₀₁ hb₁
  rw [mirClosure_eq_mixedSplitClosure, gePoly_mixingMat_eq] at hxMIR
  exact ⟨x, hxMIR, hxNot⟩

/-- Rank-2 witness theorem for `Theorem 2.2` (`DashG09`) on iterated mixed split closures:
`mix1SetIneq` fails on the first mixed split closure yet holds on the second. -/
theorem theorem2_2_mix1_twoTerm_splitRank_two {b₀ b₁ : ℚ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁)
    (hb₁ : b₁ < 1 / 2) :
    (∃ x ∈ mixedSplitClosure (mixingIntVars 2) (mixingSetLP ![b₀, b₁]),
      ¬ (mix1SetIneq ![b₀, b₁] Finset.univ ⟨0, Finset.mem_univ _⟩).Satisfies x) ∧
    (∀ x ∈ iterClosure (mixedSplitClosure (mixingIntVars 2)) 2 (mixingSetLP ![b₀, b₁]),
      (mix1SetIneq ![b₀, b₁] Finset.univ ⟨0, Finset.mem_univ _⟩).Satisfies x) :=
  ⟨mix1_two_term_not_valid_on_mixedSplitClosure hb₀ hb₀₁ hb₁,
    fun x hx => mix1SetIneq_valid_on_iterSplitClosure
      (fun j => by fin_cases j; exact hb₀; exact lt_trans hb₀ hb₀₁)
      (fun j => by fin_cases j <;> dsimp <;> linarith)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
      2 Finset.univ ⟨0, Finset.mem_univ _⟩ (by simp) x hx⟩

end SplitClosureEquiv

/-! ## Section 2: Pure-Integer Mixing Closure (`Section 4.1`) -/

section PureIntegerMixingClosure

/-- Lift an integer matrix `A : Matrix (Fin m) (Fin n) ℤ` into `ℚ`. -/
def intMatToRat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => (A i j : ℚ)

/-- Coordinatewise specification of `intMatToRat`. -/
@[simp]
theorem intMatToRat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    intMatToRat A i j = (A i j : ℚ) := rfl

/-- Elementary Type I mixing closure `clo₁(P_I)` of `gePoly A b` with respect to `I`. -/
def type1MixingClosure {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Set (Fin n → ℚ) :=
  {x ∈ gePoly A b | ∀ (t : ℕ) (ht : 0 < t) (Λ : Fin t → Fin m → ℚ),
    IsMixingMatrix I A b Λ → (mix1GenIneq ht A b Λ).Satisfies x}

/-- Elementary Type II mixing closure `clo₂(P_I)` of `gePoly A b` with respect to `I`. -/
def type2MixingClosure {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Set (Fin n → ℚ) :=
  {x ∈ gePoly A b | ∀ (t : ℕ) (ht : 0 < t) (Λ : Fin t → Fin m → ℚ),
    IsMixingMatrix I A b Λ → (mix2GenIneq ht A b Λ).Satisfies x}

/-- Full elementary mixing closure `clo(P_I) = clo₁(P_I) ∩ clo₂(P_I)` of `gePoly A b`. -/
def mixingClosure {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Set (Fin n → ℚ) :=
  {x ∈ gePoly A b | ∀ (t : ℕ) (ht : 0 < t) (Λ : Fin t → Fin m → ℚ),
    IsMixingMatrix I A b Λ →
      (mix1GenIneq ht A b Λ).Satisfies x ∧ (mix2GenIneq ht A b Λ).Satisfies x}

/-- `mixingClosure I A b` equals `type1MixingClosure I A b ∩ type2MixingClosure I A b`. -/
theorem mixingClosure_eq_inter {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    mixingClosure I A b = type1MixingClosure I A b ∩ type2MixingClosure I A b := by
  ext x
  simp only [mixingClosure, type1MixingClosure, type2MixingClosure, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxP, hxAll⟩
    exact ⟨⟨hxP, fun t ht Λ hΛ => (hxAll t ht Λ hΛ).1⟩,
      ⟨hxP, fun t ht Λ hΛ => (hxAll t ht Λ hΛ).2⟩⟩
  · rintro ⟨⟨hxP, hx1⟩, ⟨_, hx2⟩⟩
    exact ⟨hxP, fun t ht Λ hΛ => ⟨hx1 t ht Λ hΛ, hx2 t ht Λ hΛ⟩⟩

/-- Positive violation characterization: `0 < violGeIneq ineq x ↔ ¬ ineq.Satisfies x`. -/
theorem violGeIneq_pos_iff {n : ℕ} (ineq : GeIneq n) (x : Fin n → ℚ) :
    0 < violGeIneq ineq x ↔ ¬ ineq.Satisfies x := by
  rw [satisfies_iff_violGeIneq_nonpos]; constructor <;> intro h <;> linarith

/-- Algebraic expansion of `violGeIneq (mix1GenIneq ht A b Λ) x`. -/
theorem violGeIneq_mix1GenIneq_eq {m n t : ℕ} (ht : 0 < t)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (x : Fin n → ℚ) :
    violGeIneq (mix1GenIneq ht A b Λ) x =
      mirBeta (Λ ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ ⬝ᵥ b) -
      mixingDelta ht Λ ⬝ᵥ (A *ᵥ x - b) -
      ∑ k : Fin t, (if k.val = 0 then mirBeta (Λ k ⬝ᵥ b)
        else mirBeta (Λ k ⬝ᵥ b) - mirBeta (Λ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
        ((Aᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by
  let δ := mixingDelta ht Λ
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
  let mCoeff (k : Fin t) : ℚ :=
    if k.val = 0 then β k else β k - β ⟨k.val - 1, by omega⟩
  have hdelta_dot : (Aᵀ *ᵥ δ) ⬝ᵥ x - δ ⬝ᵥ b = δ ⬝ᵥ (A *ᵥ x - b) := by
    rw [transpose_mulVec_dot]
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hsum_dot : (∑ k : Fin t, mCoeff k • (Aᵀ *ᵥ Λ k)) ⬝ᵥ x -
      ∑ k : Fin t, mCoeff k * ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) =
      ∑ k : Fin t, mCoeff k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by
    rw [sum_dotProduct]
    have hsub : ∀ k : Fin t, (mCoeff k • (Aᵀ *ᵥ Λ k)) ⬝ᵥ x = mCoeff k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x) :=
      fun k => by rw [smul_dotProduct, smul_eq_mul]
    calc (∑ k : Fin t, (mCoeff k • (Aᵀ *ᵥ Λ k)) ⬝ᵥ x) -
          ∑ k : Fin t, mCoeff k * ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)
        = (∑ k : Fin t, mCoeff k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x)) -
            ∑ k : Fin t, mCoeff k * ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) := by
          congr 1; exact Finset.sum_congr rfl fun k _ => hsub k
      _ = ∑ k : Fin t, (mCoeff k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x) -
            mCoeff k * ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ k : Fin t, mCoeff k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by
          refine Finset.sum_congr rfl fun k _ => by ring
  unfold violGeIneq mix1GenIneq
  dsimp only
  rw [add_dotProduct]
  linarith

/-- Telescoping sum of Type I mixing step coefficients `β_k - β_{k-1}`. -/
private theorem sum_mix1_step_coeffs {t : ℕ} (ht : 0 < t) (β : Fin t → ℚ) :
    ∑ k : Fin t, (if k.val = 0 then β k else β k - β ⟨k.val - 1, by omega⟩) =
      β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero 0 ht)
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hm : 0 < m + 1 := Nat.succ_pos m
      rw [Fin.sum_univ_castSucc]
      let β' : Fin (m + 1) → ℚ := fun k => β k.castSucc
      have ih' := ih hm β'
      have hpre : ∑ k : Fin (m + 1),
          (if k.castSucc.val = 0 then β k.castSucc
            else β k.castSucc - β ⟨k.castSucc.val - 1, by omega⟩) = β ⟨m, by omega⟩ := by
        simpa [β'] using ih'
      rw [hpre]
      have hlast : (Fin.last (m + 1)).val = m + 1 := rfl
      simp only [hlast, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have heq1 : (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := rfl
      have heq2 : Fin.last (m + 1) = ⟨m + 1, Nat.lt_succ_self _⟩ := rfl
      rw [heq1, heq2]
      ring

/-- Helper: integer matrix-transpose multiplication preserves integrality. -/
private theorem intMatToRat_transpose_mulVec_int {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) (i : Fin n) :
    ((intMatToRat A)ᵀ *ᵥ intVecToRat c) i = ((∑ j : Fin m, A j i * c j : ℤ) : ℚ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, intMatToRat_apply, intVecToRat,
    Int.cast_sum, Int.cast_mul]

/-- Helper: integer dot product equals cast of integer sum. -/
private theorem intVecToRat_dotProduct_int {m : ℕ} (c b : Fin m → ℤ) :
    intVecToRat c ⬝ᵥ intVecToRat b = ((∑ j : Fin m, c j * b j : ℤ) : ℚ) := by
  simp only [dotProduct, intVecToRat, Int.cast_sum, Int.cast_mul]

/-- **`Lemma 4.1` (`DashG09`, §4.1):** For a pure-integer system `intMatToRat A *ᵥ x ≥ intVecToRat b`,
any Type I mixing inequality generated by `Λ` is dominated in violation at `x ∈ gePoly` by one
generated by a mixing matrix `Λ'` satisfying `-1 < Λ' k j < 1` everywhere. -/
theorem lemma4_1_pureInt_bounded_lam {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) {x : Fin n → ℚ} (hx : x ∈ gePoly (intMatToRat A) (intVecToRat b))
    (Λ : Fin t → Fin m → ℚ)
    (hΛ : IsMixingMatrix Finset.univ (intMatToRat A) (intVecToRat b) Λ) :
    ∃ Λ' : Fin t → Fin m → ℚ,
      IsMixingMatrix Finset.univ (intMatToRat A) (intVecToRat b) Λ' ∧
      (∀ k : Fin t, ∀ j : Fin m, -1 < Λ' k j ∧ Λ' k j < 1) ∧
      violGeIneq (mix1GenIneq ht (intMatToRat A) (intVecToRat b) Λ) x ≤
        violGeIneq (mix1GenIneq ht (intMatToRat A) (intVecToRat b) Λ') x := by
  let Aq := intMatToRat A
  let bq := intVecToRat b
  let δ := mixingDelta ht Λ
  let c : Fin m → ℤ := fun j => ⌊δ j⌋
  let Λ₁ : Fin t → Fin m → ℚ := fun k j => Λ k j + (c j : ℚ)
  have hδ_nn : ∀ j : Fin m, 0 ≤ δ j := fun j => by
    have h0 : (⟨0, ht⟩ : Fin t) ∈ Finset.univ := Finset.mem_univ _
    exact le_trans (DashG09MixingRankAndMIRProofCore.posPart_nonneg _)
      (Finset.le_sup' (f := fun k => DashG09MixingRankAndMIRProofCore.posPart (-Λ k j)) h0)
  have hc_nn : ∀ j : Fin m, 0 ≤ c j := fun j => Int.floor_nonneg.mpr (hδ_nn j)
  have hΛ₁_gt : ∀ k j, -1 < Λ₁ k j := fun k j => by
    have hk : DashG09MixingRankAndMIRProofCore.posPart (-Λ k j) ≤ δ j :=
      Finset.le_sup' (f := fun r => DashG09MixingRankAndMIRProofCore.posPart (-Λ r j))
        (Finset.mem_univ k)
    have hle : -Λ k j ≤ δ j := le_trans (DashG09MixingRankAndMIRProofCore.le_posPart _) hk
    have hfrac : δ j - (c j : ℚ) < 1 := by
      simpa [c, Int.self_sub_fract] using Int.fract_lt_one (δ j)
    dsimp [Λ₁]
    linarith
  have hΛ₁_beta : ∀ k : Fin t, mirBeta (Λ₁ k ⬝ᵥ bq) = mirBeta (Λ k ⬝ᵥ bq) := fun k => by
    have hdot : Λ₁ k ⬝ᵥ bq = Λ k ⬝ᵥ bq + intVecToRat c ⬝ᵥ bq := by
      simp only [dotProduct, Λ₁, add_mul, Finset.sum_add_distrib, intVecToRat]
    rw [hdot, intVecToRat_dotProduct_int]
    exact mirBeta_add_int _ _
  have hΛ₁_mix : IsMixingMatrix Finset.univ Aq bq Λ₁ := by
    refine ⟨ht, fun k => ?_, ?_⟩
    · refine ⟨fun i _ => ?_, fun i hi => False.elim (hi (Finset.mem_univ i))⟩
      obtain ⟨z, hz⟩ := (hΛ.2.1 k).1 i (Finset.mem_univ i)
      refine ⟨z + ∑ j : Fin m, A j i * c j, ?_⟩
      have hvec : Λ₁ k = Λ k + intVecToRat c := rfl
      rw [hvec, Matrix.mulVec_add, Pi.add_apply, hz, intMatToRat_transpose_mulVec_int,
        Int.cast_add]
    · intro k1 k2 hk
      dsimp only
      rw [hΛ₁_beta k1, hΛ₁_beta k2]
      exact hΛ.2.2 hk
  have hδ₁_le : ∀ j : Fin m, mixingDelta ht Λ₁ j ≤ δ j - (c j : ℚ) := fun j => by
    refine Finset.sup'_le _ _ fun k _ => ?_
    refine DashG09MixingRankAndMIRProofCore.posPart_le_of_le ?_ ?_
    · have hk : DashG09MixingRankAndMIRProofCore.posPart (-Λ k j) ≤ δ j :=
        Finset.le_sup' (f := fun r => DashG09MixingRankAndMIRProofCore.posPart (-Λ r j))
          (Finset.mem_univ k)
      have hle : -Λ k j ≤ δ j := le_trans (DashG09MixingRankAndMIRProofCore.le_posPart _) hk
      dsimp [Λ₁]; linarith
    · exact sub_nonneg.mpr (Int.floor_le (δ j))
  let vhat : Fin m → ℚ := Aq *ᵥ x - bq
  have hvhat_nn : ∀ j : Fin m, 0 ≤ vhat j := fun j => sub_nonneg.mpr (hx j)
  have hviol₁ : violGeIneq (mix1GenIneq ht Aq bq Λ) x ≤
      violGeIneq (mix1GenIneq ht Aq bq Λ₁) x := by
    rw [violGeIneq_mix1GenIneq_eq, violGeIneq_mix1GenIneq_eq]
    have hbeta_eq : ∀ k, mirBeta (Λ₁ k ⬝ᵥ bq) = mirBeta (Λ k ⬝ᵥ bq) := hΛ₁_beta
    simp only [hbeta_eq]
    have hz₁ : ∀ k : Fin t,
        (Aqᵀ *ᵥ Λ₁ k) ⬝ᵥ x - ((⌈Λ₁ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ) =
        ((Aqᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) +
          intVecToRat c ⬝ᵥ vhat := by
      intro k
      have hvec : Λ₁ k = Λ k + intVecToRat c := rfl
      have hAt : (Aqᵀ *ᵥ Λ₁ k) ⬝ᵥ x = (Aqᵀ *ᵥ Λ k) ⬝ᵥ x + intVecToRat c ⬝ᵥ (Aq *ᵥ x) := by
        rw [hvec, Matrix.mulVec_add, add_dotProduct, transpose_mulVec_dot, transpose_mulVec_dot]
      have hdotb : Λ₁ k ⬝ᵥ bq = Λ k ⬝ᵥ bq + ((∑ j : Fin m, c j * b j : ℤ) : ℚ) := by
        have h1 : Λ₁ k ⬝ᵥ bq = Λ k ⬝ᵥ bq + intVecToRat c ⬝ᵥ bq := by
          simp only [dotProduct, Λ₁, add_mul, Finset.sum_add_distrib, intVecToRat]
        rw [h1, intVecToRat_dotProduct_int]
      have hceil : ⌈Λ₁ k ⬝ᵥ bq⌉ = ⌈Λ k ⬝ᵥ bq⌉ + ∑ j : Fin m, c j * b j := by
        rw [hdotb, Int.ceil_add_intCast]
      have hcv : intVecToRat c ⬝ᵥ vhat =
          intVecToRat c ⬝ᵥ (Aq *ᵥ x) - ((∑ j : Fin m, c j * b j : ℤ) : ℚ) := by
        rw [← intVecToRat_dotProduct_int c b]
        simp only [vhat, bq, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hAt, hceil, hcv]
      push_cast; ring
    let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ bq)
    let mCoeff (k : Fin t) : ℚ :=
      if k.val = 0 then β k else β k - β ⟨k.val - 1, by omega⟩
    have hsum₁ : ∑ k : Fin t, mCoeff k *
          ((Aqᵀ *ᵥ Λ₁ k) ⬝ᵥ x - ((⌈Λ₁ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) =
        (∑ k : Fin t, mCoeff k * ((Aqᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ))) +
          β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ * (intVecToRat c ⬝ᵥ vhat) := by
      have h1 : ∑ k : Fin t, mCoeff k *
            ((Aqᵀ *ᵥ Λ₁ k) ⬝ᵥ x - ((⌈Λ₁ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) =
          ∑ k : Fin t, (mCoeff k * ((Aqᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) +
            mCoeff k * (intVecToRat c ⬝ᵥ vhat)) :=
        Finset.sum_congr rfl fun k _ => by rw [hz₁ k]; ring
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mix1_step_coeffs ht β]
    rw [hsum₁]
    have hdel_gap : mixingDelta ht Λ₁ ⬝ᵥ vhat ≤ δ ⬝ᵥ vhat - intVecToRat c ⬝ᵥ vhat := by
      have h2 : δ ⬝ᵥ vhat - intVecToRat c ⬝ᵥ vhat =
          ∑ j : Fin m, (δ j - (c j : ℚ)) * vhat j := by
        simp only [dotProduct, intVecToRat, sub_mul, Finset.sum_sub_distrib]
      rw [h2]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ₁_le j) (hvhat_nn j)
    have hbt_le : β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ ≤ 1 := mirBeta_le_one _
    have hcv_nn : 0 ≤ intVecToRat c ⬝ᵥ vhat := Finset.sum_nonneg fun j _ =>
      mul_nonneg (Int.cast_nonneg (hc_nn j)) (hvhat_nn j)
    have hmul_le : β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ * (intVecToRat c ⬝ᵥ vhat) ≤
        intVecToRat c ⬝ᵥ vhat := by
      simpa using mul_le_mul_of_nonneg_right hbt_le hcv_nn
    linarith
  let d : Fin t → Fin m → ℤ := fun k j => max 0 ⌊Λ₁ k j⌋
  let Λ₂ : Fin t → Fin m → ℚ := fun k j => Λ₁ k j - (d k j : ℚ)
  have hd_nn : ∀ k j, 0 ≤ d k j := fun k j => le_max_left 0 _
  have hΛ₂_bounds : ∀ k j, -1 < Λ₂ k j ∧ Λ₂ k j < 1 := fun k j => by
    rcases lt_or_ge (Λ₁ k j) 1 with hlt | hge
    · have hfl_lt : ⌊Λ₁ k j⌋ < 1 := Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hfl : ⌊Λ₁ k j⌋ ≤ 0 := by omega
      have hd0 : d k j = 0 := max_eq_left hfl
      refine ⟨?_, ?_⟩
      · simp [Λ₂, hd0, hΛ₁_gt k j]
      · simp [Λ₂, hd0, hlt]
    · have hfl_nn : 0 ≤ ⌊Λ₁ k j⌋ := Int.floor_nonneg.mpr (by linarith)
      have hdeq : d k j = ⌊Λ₁ k j⌋ := max_eq_right hfl_nn
      refine ⟨?_, ?_⟩
      · have : 0 ≤ Λ₂ k j := by
          dsimp [Λ₂]; rw [hdeq]; exact sub_nonneg.mpr (Int.floor_le _)
        linarith
      · dsimp [Λ₂]; rw [hdeq]
        simpa [Int.self_sub_fract] using Int.fract_lt_one (Λ₁ k j)
  have hΛ₂_beta : ∀ k : Fin t, mirBeta (Λ₂ k ⬝ᵥ bq) = mirBeta (Λ₁ k ⬝ᵥ bq) := fun k => by
    have hdot : Λ₂ k ⬝ᵥ bq = Λ₁ k ⬝ᵥ bq + intVecToRat (fun j => -d k j) ⬝ᵥ bq := by
      simp only [dotProduct, Λ₂, intVecToRat, Int.cast_neg, neg_mul, sub_eq_add_neg, add_mul,
        Finset.sum_add_distrib]
    rw [hdot, intVecToRat_dotProduct_int]
    exact mirBeta_add_int _ _
  have hΛ₂_mix : IsMixingMatrix Finset.univ Aq bq Λ₂ := by
    refine ⟨ht, fun k => ?_, ?_⟩
    · refine ⟨fun i _ => ?_, fun i hi => False.elim (hi (Finset.mem_univ i))⟩
      obtain ⟨z, hz⟩ := (hΛ₁_mix.2.1 k).1 i (Finset.mem_univ i)
      refine ⟨z + ∑ j : Fin m, A j i * (-d k j), ?_⟩
      have hvec : Λ₂ k = Λ₁ k + intVecToRat (fun j => -d k j) := by
        ext j; simp [Λ₂, intVecToRat, sub_eq_add_neg]
      rw [hvec, Matrix.mulVec_add, Pi.add_apply, hz, intMatToRat_transpose_mulVec_int,
        Int.cast_add]
    · intro k1 k2 hk
      dsimp only
      rw [hΛ₂_beta k1, hΛ₂_beta k2]
      exact hΛ₁_mix.2.2 hk
  have hδ₂_eq : mixingDelta ht Λ₂ = mixingDelta ht Λ₁ := by
    ext j
    unfold mixingDelta
    congr 1 with k
    rcases lt_or_ge (Λ₁ k j) 1 with hlt | hge
    · have hfl_lt : ⌊Λ₁ k j⌋ < 1 := Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hfl : ⌊Λ₁ k j⌋ ≤ 0 := by omega
      have hd0 : d k j = 0 := max_eq_left hfl
      dsimp only [Λ₂]
      rw [hd0, Int.cast_zero, sub_zero]
    · have hfl_nn : 0 ≤ ⌊Λ₁ k j⌋ := Int.floor_nonneg.mpr (by linarith)
      have h1 : 0 ≤ Λ₁ k j := by linarith
      have hdeq : d k j = ⌊Λ₁ k j⌋ := max_eq_right hfl_nn
      have h2 : 0 ≤ Λ₂ k j := by
        dsimp [Λ₂]; rw [hdeq]; exact sub_nonneg.mpr (Int.floor_le _)
      have hp1 : DashG09MixingRankAndMIRProofCore.posPart (-Λ₁ k j) = 0 :=
        max_eq_right (by linarith)
      have hp2 : DashG09MixingRankAndMIRProofCore.posPart (-Λ₂ k j) = 0 :=
        max_eq_right (by linarith)
      rw [hp1, hp2]
  have hviol₂ : violGeIneq (mix1GenIneq ht Aq bq Λ₁) x ≤
      violGeIneq (mix1GenIneq ht Aq bq Λ₂) x := by
    rw [violGeIneq_mix1GenIneq_eq, violGeIneq_mix1GenIneq_eq, hδ₂_eq]
    have hbeta_eq : ∀ k, mirBeta (Λ₂ k ⬝ᵥ bq) = mirBeta (Λ₁ k ⬝ᵥ bq) := hΛ₂_beta
    simp only [hbeta_eq]
    have hz₂ : ∀ k : Fin t,
        (Aqᵀ *ᵥ Λ₂ k) ⬝ᵥ x - ((⌈Λ₂ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ) ≤
        (Aqᵀ *ᵥ Λ₁ k) ⬝ᵥ x - ((⌈Λ₁ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ) := by
      intro k
      have hvec : Λ₂ k = Λ₁ k - intVecToRat (d k) := rfl
      have hAt : (Aqᵀ *ᵥ Λ₂ k) ⬝ᵥ x = (Aqᵀ *ᵥ Λ₁ k) ⬝ᵥ x - intVecToRat (d k) ⬝ᵥ (Aq *ᵥ x) := by
        rw [hvec, Matrix.mulVec_sub, sub_dotProduct, transpose_mulVec_dot, transpose_mulVec_dot]
      have hdotb : Λ₂ k ⬝ᵥ bq = Λ₁ k ⬝ᵥ bq + ((∑ j : Fin m, (-d k j) * b j : ℤ) : ℚ) := by
        have h1 : Λ₂ k ⬝ᵥ bq = Λ₁ k ⬝ᵥ bq + intVecToRat (fun j => -d k j) ⬝ᵥ bq := by
          simp only [dotProduct, Λ₂, intVecToRat, Int.cast_neg, neg_mul, sub_eq_add_neg, add_mul,
            Finset.sum_add_distrib]
        rw [h1, intVecToRat_dotProduct_int]
      have hceil : ⌈Λ₂ k ⬝ᵥ bq⌉ - 1 = (⌈Λ₁ k ⬝ᵥ bq⌉ - 1) - ∑ j : Fin m, d k j * b j := by
        have h1 : ⌈Λ₂ k ⬝ᵥ bq⌉ = ⌈Λ₁ k ⬝ᵥ bq⌉ + ∑ j : Fin m, (-d k j) * b j := by
          rw [hdotb, Int.ceil_add_intCast]
        have hsum_neg : (∑ j : Fin m, (-d k j) * b j : ℤ) = -(∑ j : Fin m, d k j * b j) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
        rw [h1, hsum_neg]; omega
      have hdiff : intVecToRat (d k) ⬝ᵥ (Aq *ᵥ x) -
          ((∑ j : Fin m, d k j * b j : ℤ) : ℚ) = intVecToRat (d k) ⬝ᵥ vhat := by
        rw [← intVecToRat_dotProduct_int (d k) b]
        simp only [vhat, bq, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hdv_nn : 0 ≤ intVecToRat (d k) ⬝ᵥ vhat := Finset.sum_nonneg fun j _ =>
        mul_nonneg (Int.cast_nonneg (hd_nn k j)) (hvhat_nn j)
      rw [hAt, hceil, Int.cast_sub]
      linarith
    have hsum_le : ∑ k : Fin t,
          (if k.val = 0 then mirBeta (Λ₁ k ⬝ᵥ bq)
            else mirBeta (Λ₁ k ⬝ᵥ bq) - mirBeta (Λ₁ ⟨k.val - 1, by omega⟩ ⬝ᵥ bq)) *
            ((Aqᵀ *ᵥ Λ₂ k) ⬝ᵥ x - ((⌈Λ₂ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) ≤
        ∑ k : Fin t,
          (if k.val = 0 then mirBeta (Λ₁ k ⬝ᵥ bq)
            else mirBeta (Λ₁ k ⬝ᵥ bq) - mirBeta (Λ₁ ⟨k.val - 1, by omega⟩ ⬝ᵥ bq)) *
            ((Aqᵀ *ᵥ Λ₁ k) ⬝ᵥ x - ((⌈Λ₁ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hz₂ k) ?_
      split_ifs with hk0
      · exact (mirBeta_pos _).le
      · have hlt : (⟨k.val - 1, by omega⟩ : Fin t) < k := by
          change k.val - 1 < k.val; omega
        exact sub_nonneg.mpr (hΛ₁_mix.2.2 hlt).le
    linarith
  exact ⟨Λ₂, hΛ₂_mix, hΛ₂_bounds, le_trans hviol₁ hviol₂⟩

/-- Maximum absolute value of any entry of `[A | b]` for integer `(A, b)`. -/
def pureIntMaxAbs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : ℕ :=
  (Finset.univ.sup fun p : Fin m × Fin n => (A p.1 p.2).natAbs) ⊔
  (Finset.univ.sup fun j : Fin m => (b j).natAbs)

/-- Every matrix entry has `natAbs ≤ pureIntMaxAbs A b`. -/
theorem natAbs_entry_le_pureIntMaxAbs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (j : Fin m) (i : Fin n) : (A j i).natAbs ≤ pureIntMaxAbs A b :=
  le_sup_of_le_left
    (Finset.le_sup (f := fun p : Fin m × Fin n => (A p.1 p.2).natAbs) (Finset.mem_univ (j, i)))

/-- Every right-hand side entry has `natAbs ≤ pureIntMaxAbs A b`. -/
theorem natAbs_rhs_le_pureIntMaxAbs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (j : Fin m) : (b j).natAbs ≤ pureIntMaxAbs A b :=
  le_sup_of_le_right (Finset.le_sup (f := fun r : Fin m => (b r).natAbs) (Finset.mem_univ j))

/-- Bounded integer multiplier box helper extracted from `IsMixingMatrix` with `-1 < Λ < 1`. -/
private theorem extract_bounded_alpha_theta {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (Λ : Fin t → Fin m → ℚ)
    (hΛ : IsMixingMatrix Finset.univ (intMatToRat A) (intVecToRat b) Λ)
    (hbd : ∀ k : Fin t, ∀ j : Fin m, -1 < Λ k j ∧ Λ k j < 1) :
    let Δ := pureIntMaxAbs A b
    let Mbound : ℤ := (m : ℤ) * (Δ : ℤ)
    let Iα := Finset.Icc (-Mbound) Mbound
    let Iθ := Finset.Icc (-Mbound - 1) (Mbound - 1)
    ∃ (α : Fin t → Fin n → Iα) (θ : Fin t → Iθ),
      (∀ k i, ((intMatToRat A)ᵀ *ᵥ Λ k) i = ((α k i).1 : ℚ)) ∧
      (∀ k, ⌈Λ k ⬝ᵥ intVecToRat b⌉ - 1 = (θ k).1) := by
  let Δ := pureIntMaxAbs A b
  let Mbound : ℤ := (m : ℤ) * (Δ : ℤ)
  let Iα : Finset ℤ := Finset.Icc (-Mbound) Mbound
  let Iθ : Finset ℤ := Finset.Icc (-Mbound - 1) (Mbound - 1)
  choose α_fun hα_eq using fun (k : Fin t) (i : Fin n) =>
    (hΛ.2.1 k).1 i (Finset.mem_univ i)
  have hα_mem : ∀ k i, α_fun k i ∈ Iα := fun k i => by
    have hq_le : |(α_fun k i : ℚ)| ≤ (Mbound : ℚ) := by
      rw [← hα_eq k i]
      have hdot : ((intMatToRat A)ᵀ *ᵥ Λ k) i = ∑ j : Fin m, (A j i : ℚ) * Λ k j := by
        simp [Matrix.mulVec, dotProduct]
      rw [hdot]
      calc |∑ j : Fin m, (A j i : ℚ) * Λ k j|
          ≤ ∑ j : Fin m, |(A j i : ℚ) * Λ k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (Δ : ℚ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have hA1 : |(A j i : ℚ)| ≤ (Δ : ℚ) := by
              have hnat : (A j i).natAbs ≤ Δ := natAbs_entry_le_pureIntMaxAbs A b j i
              have hcast : ((A j i).natAbs : ℚ) ≤ (Δ : ℚ) := Nat.cast_le.mpr hnat
              simpa [Int.cast_abs] using hcast
            have hL1 : |Λ k j| ≤ 1 := (abs_lt.mpr (hbd k j)).le
            calc |(A j i : ℚ)| * |Λ k j| ≤ (Δ : ℚ) * 1 :=
                  mul_le_mul hA1 hL1 (abs_nonneg _) (Nat.cast_nonneg _)
              _ = (Δ : ℚ) := mul_one _
        _ = (Mbound : ℚ) := by simp [Mbound]
    have hq_cast : ((|α_fun k i| : ℤ) : ℚ) ≤ (Mbound : ℚ) := by
      simpa [Int.cast_abs] using hq_le
    have hZ : |α_fun k i| ≤ Mbound := by exact_mod_cast hq_cast
    exact Finset.mem_Icc.mpr (abs_le.mp hZ)
  let θ_fun (k : Fin t) : ℤ := ⌈Λ k ⬝ᵥ intVecToRat b⌉ - 1
  have hθ_mem : ∀ k, θ_fun k ∈ Iθ := fun k => by
    have hq_le : |Λ k ⬝ᵥ intVecToRat b| ≤ (Mbound : ℚ) := by
      have hdot : Λ k ⬝ᵥ intVecToRat b = ∑ j : Fin m, Λ k j * (b j : ℚ) := rfl
      rw [hdot]
      calc |∑ j : Fin m, Λ k j * (b j : ℚ)|
          ≤ ∑ j : Fin m, |Λ k j * (b j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (Δ : ℚ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have hb1 : |(b j : ℚ)| ≤ (Δ : ℚ) := by
              have hnat : (b j).natAbs ≤ Δ := natAbs_rhs_le_pureIntMaxAbs A b j
              have hcast : ((b j).natAbs : ℚ) ≤ (Δ : ℚ) := Nat.cast_le.mpr hnat
              simpa [Int.cast_abs] using hcast
            have hL1 : |Λ k j| ≤ 1 := (abs_lt.mpr (hbd k j)).le
            calc |Λ k j| * |(b j : ℚ)| ≤ 1 * (Δ : ℚ) :=
                  mul_le_mul hL1 hb1 (abs_nonneg _) zero_le_one
              _ = (Δ : ℚ) := one_mul _
        _ = (Mbound : ℚ) := by simp [Mbound]
    have hlo : -Mbound - 1 ≤ θ_fun k := by
      have hceil_ge : -Mbound ≤ ⌈Λ k ⬝ᵥ intVecToRat b⌉ := Int.le_ceil_iff.mpr (by
        have h1 : (-Mbound : ℚ) ≤ Λ k ⬝ᵥ intVecToRat b := (abs_le.mp hq_le).1
        push_cast; linarith)
      dsimp [θ_fun]; omega
    have hhi : θ_fun k ≤ Mbound - 1 := by
      have : Λ k ⬝ᵥ intVecToRat b ≤ (Mbound : ℚ) := (abs_le.mp hq_le).2
      have hceil_le : ⌈Λ k ⬝ᵥ intVecToRat b⌉ ≤ Mbound := Int.ceil_le.mpr (by exact_mod_cast this)
      dsimp [θ_fun]; omega
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  exact ⟨fun k i => ⟨α_fun k i, hα_mem k i⟩, fun k => ⟨θ_fun k, hθ_mem k⟩,
    fun k i => hα_eq k i, fun _ => rfl⟩

/-- Drop index `k` (`k + 1 < t`) from a length-`t` sequence, yielding a length-`t - 1` sequence. -/
private def dropSeq {t : ℕ} {α : Type*} (k : ℕ) (f : Fin t → α) : Fin (t - 1) → α :=
  fun j => if j.val < k then f ⟨j.val, by omega⟩ else f ⟨j.val + 1, by omega⟩

/-- Telescoping drop-row sum identity valid for ALL `0 ≤ k < t - 1` (both `k = 0` and `k > 0`). -/
private theorem sum_mix_dropSeq {t : ℕ} (k : ℕ) (hk : k + 1 < t) (β z : Fin t → ℚ) :
    (∑ j : Fin (t - 1),
      (if j.val = 0 then dropSeq k β j
        else dropSeq k β j - dropSeq k β ⟨j.val - 1, by omega⟩) * dropSeq k z j) +
      (if k = 0 then β ⟨0, by omega⟩ else β ⟨k, by omega⟩ - β ⟨k - 1, by omega⟩) *
        (z ⟨k, by omega⟩ - z ⟨k + 1, hk⟩) =
    ∑ j : Fin t,
      (if j.val = 0 then β j else β j - β ⟨j.val - 1, by omega⟩) * z j := by
  let f' (j : Fin (t - 1)) : ℚ :=
    (if j.val = 0 then dropSeq k β j
      else dropSeq k β j - dropSeq k β ⟨j.val - 1, by omega⟩) * dropSeq k z j
  let f (j : Fin t) : ℚ :=
    (if j.val = 0 then β j else β j - β ⟨j.val - 1, by omega⟩) * z j
  let extra : ℚ :=
    (if k = 0 then β ⟨0, by omega⟩ else β ⟨k, by omega⟩ - β ⟨k - 1, by omega⟩) *
      (z ⟨k, by omega⟩ - z ⟨k + 1, hk⟩)
  change (∑ j : Fin (t - 1), f' j) + extra = ∑ j : Fin t, f j
  let j_drop : Fin (t - 1) := ⟨k, by omega⟩
  let j0 : Fin t := ⟨k, by omega⟩
  let j1 : Fin t := ⟨k + 1, hk⟩
  have hne01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have hS1 : ∑ j : Fin (t - 1), f' j =
      f' j_drop + ∑ j ∈ Finset.univ.erase j_drop, f' j := by
    rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ j_drop)]
  have hS2 : ∑ j : Fin t, f j =
      f j0 + f j1 + ∑ j ∈ (Finset.univ.erase j0).erase j1, f j := by
    have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
      Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j0),
      ← Finset.add_sum_erase (Finset.univ.erase j0) f hj1_mem, add_assoc]
  have hrest : ∑ j ∈ Finset.univ.erase j_drop, f' j =
      ∑ j ∈ (Finset.univ.erase j0).erase j1, f j := by
    refine Finset.sum_bij
      (fun j _ => if j.val < k then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)
      (fun j hj => ?_)
      (fun a ha b hb hab => ?_)
      (fun b hb => ?_)
      (fun j hj => ?_)
    · have hne : j ≠ j_drop := (Finset.mem_erase.mp hj).1
      have hne_val : j.val ≠ k := fun h => hne (Fin.ext h)
      rw [Finset.mem_erase, Finset.mem_erase]
      split_ifs with hlt
      · exact ⟨by simp [j1, Fin.ext_iff]; omega, by simp [j0, Fin.ext_iff]; omega,
          Finset.mem_univ _⟩
      · exact ⟨by simp [j1, Fin.ext_iff]; omega, by simp [j0, Fin.ext_iff]; omega,
          Finset.mem_univ _⟩
    · have ha_ne : a.val ≠ k := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have hb_ne : b.val ≠ k := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      split_ifs at hab with h1 h2
      · exact Fin.ext (by simpa using congrArg Fin.val hab)
      · exact False.elim (by have := congrArg Fin.val hab; dsimp at this; omega)
      · exact False.elim (by have := congrArg Fin.val hab; dsimp at this; omega)
      · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    · have hb1v : b.val ≠ k + 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hb0v : b.val ≠ k := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
      by_cases hlt : b.val < k
      · refine ⟨⟨b.val, by omega⟩, Finset.mem_erase.mpr
          ⟨by simp [j_drop, Fin.ext_iff]; omega, Finset.mem_univ _⟩, ?_⟩
        simp [hlt]
      · have hb_ge : k + 2 ≤ b.val := by omega
        have hge : ¬ b.val - 1 < k := by omega
        refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_erase.mpr
          ⟨by simp [j_drop, Fin.ext_iff]; omega, Finset.mem_univ _⟩, ?_⟩
        simp only [hge, ↓reduceIte]
        exact Fin.ext (by dsimp only; omega)
    · have hj' : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      dsimp only [f', f, dropSeq]
      by_cases hlt : j.val < k <;> by_cases hj0 : j.val = 0
      · have h0k : 0 < k := by omega
        simp only [hj0, h0k, ↓reduceIte]
      · have hprev : j.val - 1 < k := by omega
        have h2 : (⟨(⟨j.val, by omega⟩ : Fin t).val - 1, by omega⟩ : Fin t) =
            ⟨j.val - 1, by omega⟩ := Fin.ext rfl
        simp [hlt, hj0, hprev, h2]
      · exfalso; omega
      · have hprev : ¬ j.val - 1 < k := by omega
        have hsub : j.val - 1 + 1 = j.val := by omega
        simp [hlt, hj0, hprev, hsub]
  have hhead : f' j_drop + extra = f j0 + f j1 := by
    dsimp only [f', f, extra, dropSeq, j_drop, j0, j1]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      ring
    · have h0 : ¬ (k < k) := Nat.lt_irrefl k
      have h1 : k - 1 < k := by omega
      have h2 : k + 1 ≠ 0 := by omega
      simp only [hk0, ↓reduceIte, h0, h1, h2, Nat.add_sub_cancel]
      ring
  rw [hS1, hS2, hrest]
  linarith

/-- **`Lemma 4.2` (`DashG09`, §4.1, bounded at `Δ = 0` with `0 ≤ k < t - 1` pruning):** Any Type I
mixing inequality violated by `x ∈ gePoly (intMatToRat A) (intVecToRat b)` for an integer system
`(A, b)` is dominated by a violated Type I mixing inequality with `-1 < Λ' < 1` and at most
`(2 * m * pureIntMaxAbs A b + 1) ^ (n + 1)` terms. -/
theorem lemma4_2_pureInt_term_bound {m n t : ℕ} (ht : 0 < t)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {x : Fin n → ℚ}
    (hx : x ∈ gePoly (intMatToRat A) (intVecToRat b))
    (Λ : Fin t → Fin m → ℚ)
    (hΛ : IsMixingMatrix Finset.univ (intMatToRat A) (intVecToRat b) Λ)
    (hviol : ¬ (mix1GenIneq ht (intMatToRat A) (intVecToRat b) Λ).Satisfies x) :
    let Δ := pureIntMaxAbs A b
    let tStar := (2 * m * Δ + 1) ^ (n + 1)
    ∃ (t' : ℕ) (ht' : 0 < t') (Λ' : Fin t' → Fin m → ℚ),
      IsMixingMatrix Finset.univ (intMatToRat A) (intVecToRat b) Λ' ∧
      t' ≤ tStar ∧
      (∀ k : Fin t', ∀ j : Fin m, -1 < Λ' k j ∧ Λ' k j < 1) ∧
      ¬ (mix1GenIneq ht' (intMatToRat A) (intVecToRat b) Λ').Satisfies x := by
  let Aq := intMatToRat A
  let bq := intVecToRat b
  let Δ := pureIntMaxAbs A b
  let tStar := (2 * m * Δ + 1) ^ (n + 1)
  obtain ⟨Λ₀, hΛ₀_mix, hΛ₀_bd, hΛ₀_viol⟩ := lemma4_1_pureInt_bounded_lam ht A b hx Λ hΛ
  have hviol₀ : 0 < violGeIneq (mix1GenIneq ht Aq bq Λ₀) x := by
    have hv : 0 < violGeIneq (mix1GenIneq ht Aq bq Λ) x := (violGeIneq_pos_iff _ _).mpr hviol
    exact lt_of_lt_of_le hv hΛ₀_viol
  have hprune : ∀ s : ℕ, ∀ hs : 0 < s, ∀ M : Fin s → Fin m → ℚ,
      IsMixingMatrix Finset.univ Aq bq M →
      (∀ k j, -1 < M k j ∧ M k j < 1) →
      0 < violGeIneq (mix1GenIneq hs Aq bq M) x →
      ∃ (t' : ℕ) (ht' : 0 < t') (Λ' : Fin t' → Fin m → ℚ),
        IsMixingMatrix Finset.univ Aq bq Λ' ∧
        (∀ k j, -1 < Λ' k j ∧ Λ' k j < 1) ∧
        0 < violGeIneq (mix1GenIneq ht' Aq bq Λ') x ∧
        StrictMono (fun k => (Aqᵀ *ᵥ Λ' k) ⬝ᵥ x - ((⌈Λ' k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs M hM_mix hM_bd hM_viol
      let z : Fin s → ℚ := fun k => (Aqᵀ *ᵥ M k) ⬝ᵥ x - ((⌈M k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)
      by_cases hdrop : ∃ k : ℕ, ∃ hk : k + 1 < s, z ⟨k + 1, hk⟩ ≤ z ⟨k, by omega⟩
      · rcases hdrop with ⟨k, hk, hzk⟩
        have hs2 : 2 ≤ s := by omega
        have hs1 : 0 < s - 1 := by omega
        let M' : Fin (s - 1) → Fin m → ℚ := dropSeq k M
        have hM'_mix : IsMixingMatrix Finset.univ Aq bq M' := by
          refine ⟨hs1, fun j => ?_, fun j1 j2 hj => ?_⟩
          · dsimp [M', dropSeq]
            split_ifs <;> exact hM_mix.2.1 _
          · dsimp [M', dropSeq]
            split_ifs with h1 h2
            · exact hM_mix.2.2 (Fin.mk_lt_mk.mpr hj)
            · exact hM_mix.2.2 (Fin.mk_lt_mk.mpr (by omega))
            · exfalso; have hj' : j1.val < j2.val := hj; omega
            · exact hM_mix.2.2 (Fin.mk_lt_mk.mpr (by have hj' : j1.val < j2.val := hj; omega))
        have hM'_bd : ∀ j i, -1 < M' j i ∧ M' j i < 1 := fun j i => by
          dsimp [M', dropSeq]; split_ifs <;> exact hM_bd _ _
        have hdel_le : ∀ i : Fin m, mixingDelta hs1 M' i ≤ mixingDelta hs M i := fun i => by
          refine Finset.sup'_le _ _ fun j _ => ?_
          dsimp [M', dropSeq]
          split_ifs <;>
            exact Finset.le_sup' (f := fun r => DashG09MixingRankAndMIRProofCore.posPart (-M r i))
              (Finset.mem_univ _)
        have hM'_viol : violGeIneq (mix1GenIneq hs Aq bq M) x ≤
            violGeIneq (mix1GenIneq hs1 Aq bq M') x := by
          rw [violGeIneq_mix1GenIneq_eq, violGeIneq_mix1GenIneq_eq]
          let β : Fin s → ℚ := fun j => mirBeta (M j ⬝ᵥ bq)
          have hβ' : (fun j => mirBeta (M' j ⬝ᵥ bq)) = dropSeq k β := by
            ext j; dsimp [M', dropSeq, β]; split_ifs <;> rfl
          have hz' : (fun j => (Aqᵀ *ᵥ M' j) ⬝ᵥ x - ((⌈M' j ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)) =
              dropSeq k z := by
            ext j; dsimp [M', dropSeq, z]; split_ifs <;> rfl
          have hlast : mirBeta (M' ⟨(s - 1) - 1, Nat.sub_lt hs1 Nat.zero_lt_one⟩ ⬝ᵥ bq) =
              mirBeta (M ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ ⬝ᵥ bq) := by
            have hge : ¬ ((s - 1) - 1 < k) := by omega
            have hidx : (⟨((s - 1) - 1) + 1, by omega⟩ : Fin s) =
                ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
            dsimp [M', dropSeq]
            simp [hge, hidx]
          have hdel_dot : mixingDelta hs1 M' ⬝ᵥ (Aq *ᵥ x - bq) ≤
              mixingDelta hs M ⬝ᵥ (Aq *ᵥ x - bq) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hdel_le i) (sub_nonneg.mpr (hx i))
          have hsum_id := sum_mix_dropSeq k hk β z
          have hsum_id' : (∑ j : Fin (s - 1),
                (if j.val = 0 then mirBeta (M' j ⬝ᵥ bq)
                  else mirBeta (M' j ⬝ᵥ bq) - mirBeta (M' ⟨j.val - 1, by omega⟩ ⬝ᵥ bq)) *
                  ((Aqᵀ *ᵥ M' j) ⬝ᵥ x - ((⌈M' j ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ))) +
                (if k = 0 then β ⟨0, by omega⟩ else β ⟨k, by omega⟩ - β ⟨k - 1, by omega⟩) *
                  (z ⟨k, by omega⟩ - z ⟨k + 1, hk⟩) =
              ∑ j : Fin s,
                (if j.val = 0 then β j else β j - β ⟨j.val - 1, by omega⟩) * z j := by
            have h1 : (fun j : Fin (s - 1) =>
                  (if j.val = 0 then mirBeta (M' j ⬝ᵥ bq)
                    else mirBeta (M' j ⬝ᵥ bq) - mirBeta (M' ⟨j.val - 1, by omega⟩ ⬝ᵥ bq)) *
                    ((Aqᵀ *ᵥ M' j) ⬝ᵥ x - ((⌈M' j ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ))) =
                fun j : Fin (s - 1) =>
                  (if j.val = 0 then dropSeq k β j
                    else dropSeq k β j - dropSeq k β ⟨j.val - 1, by omega⟩) * dropSeq k z j := by
              ext j
              have hbj : mirBeta (M' j ⬝ᵥ bq) = dropSeq k β j := congrFun hβ' j
              have hzj : (Aqᵀ *ᵥ M' j) ⬝ᵥ x - ((⌈M' j ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ) =
                  dropSeq k z j := congrFun hz' j
              by_cases hj0 : j.val = 0
              · simp only [hj0, ↓reduceIte]; rw [hbj, hzj]
              · have hbj1 : mirBeta (M' ⟨j.val - 1, by omega⟩ ⬝ᵥ bq) =
                    dropSeq k β ⟨j.val - 1, by omega⟩ := congrFun hβ' ⟨j.val - 1, by omega⟩
                simp only [hj0, ↓reduceIte]; rw [hbj, hbj1, hzj]
            rw [h1]; exact hsum_id
          have hextra_nn : 0 ≤
              (if k = 0 then β ⟨0, by omega⟩ else β ⟨k, by omega⟩ - β ⟨k - 1, by omega⟩) *
                (z ⟨k, by omega⟩ - z ⟨k + 1, hk⟩) := by
            refine mul_nonneg ?_ (sub_nonneg.mpr hzk)
            split_ifs
            · exact (mirBeta_pos _).le
            · have hlt : (⟨k - 1, by omega⟩ : Fin s) < ⟨k, by omega⟩ := by
                change k - 1 < k; omega
              exact sub_nonneg.mpr (hM_mix.2.2 hlt).le
          linarith [hlast, hdel_dot, hsum_id', hextra_nn]
        exact ih (s - 1) (by omega) hs1 M' hM'_mix hM'_bd (lt_of_lt_of_le hM_viol hM'_viol)
      · push Not at hdrop
        cases s with
        | zero => exact absurd hs (lt_irrefl 0)
        | succ s' =>
          have hstrict : StrictMono z :=
            Fin.strictMono_iff_lt_succ.mpr fun j => hdrop j.val (by omega)
          exact ⟨s' + 1, hs, M, hM_mix, hM_bd, hM_viol, hstrict⟩
  obtain ⟨t', ht', Λ', hΛ'_mix, hΛ'_bd, hΛ'_viol, hz_mono⟩ :=
    hprune t ht Λ₀ hΛ₀_mix hΛ₀_bd hviol₀
  obtain ⟨αBox, θBox, hα_eq, hθ_eq⟩ := extract_bounded_alpha_theta A b Λ' hΛ'_mix hΛ'_bd
  let Mbound : ℤ := (m : ℤ) * (Δ : ℤ)
  let Iα : Finset ℤ := Finset.Icc (-Mbound) Mbound
  let Iθ : Finset ℤ := Finset.Icc (-Mbound - 1) (Mbound - 1)
  have hcard_α : Fintype.card Iα = 2 * m * Δ + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    have heq : Mbound + 1 - (-Mbound) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by
      dsimp [Mbound]; ring
    rw [heq]; exact Int.toNat_natCast _
  have hcard_θ : Fintype.card Iθ = 2 * m * Δ + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    have heq : (Mbound - 1) + 1 - (-Mbound - 1) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by
      dsimp [Mbound]; ring
    rw [heq]; exact Int.toNat_natCast _
  let f : Fin t' → (Fin n → Iα) × Iθ := fun k => (αBox k, θBox k)
  have hf_inj : Function.Injective f := by
    intro k1 k2 heq
    have hα_same : ∀ i, (αBox k1 i).1 = (αBox k2 i).1 := fun i =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst heq) i)
    have hθ_same : (θBox k1).1 = (θBox k2).1 := congrArg Subtype.val (congrArg Prod.snd heq)
    have hz_eq : (Aqᵀ *ᵥ Λ' k1) ⬝ᵥ x - ((⌈Λ' k1 ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ) =
        (Aqᵀ *ᵥ Λ' k2) ⬝ᵥ x - ((⌈Λ' k2 ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ) := by
      have hAt_eq : Aqᵀ *ᵥ Λ' k1 = Aqᵀ *ᵥ Λ' k2 := by
        ext i; rw [hα_eq k1 i, hα_eq k2 i, hα_same i]
      have hθ_eq' : ⌈Λ' k1 ⬝ᵥ bq⌉ - 1 = ⌈Λ' k2 ⬝ᵥ bq⌉ - 1 := by
        rw [hθ_eq k1, hθ_eq k2, hθ_same]
      rw [hAt_eq, hθ_eq']
    exact hz_mono.injective hz_eq
  have ht'_le : t' ≤ tStar := by
    have hcard := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      hcard_α, hcard_θ] at hcard
    simpa [tStar, pow_succ] using hcard
  exact ⟨t', ht', Λ', hΛ'_mix, ht'_le, hΛ'_bd, (violGeIneq_pos_iff _ _).mp hΛ'_viol⟩

/-- Bounded polytope vertex extraction: any pointed bounded polyhedron `{v | M *ᵥ v ≤ rhs}`
whose recession cone is trivial (`∀ v, M *ᵥ v ≤ 0 → v = 0`) equals `convexHull ℚ (Set.range V)`
for a finite family of vertices `V : Fin k → Fin d → ℚ`. -/
theorem polytope_hrep_to_convexHull_vertices {q d : ℕ} (hq : 0 < q)
    (M : Matrix (Fin q) (Fin d) ℚ) (rhs : Fin q → ℚ)
    (hbdd : ∀ v : Fin d → ℚ, M *ᵥ v ≤ 0 → v = 0) :
    ∃ (k : ℕ) (V : Fin k → Fin d → ℚ),
      {v : Fin d → ℚ | M *ᵥ v ≤ rhs} = convexHull ℚ (Set.range V) := by
  let φ : ℕ := ∑ r : Fin q, ineqBitSize (M r) (rhs r)
  have hφ : ∀ r : Fin q, ineqBitSize (M r) (rhs r) ≤ φ := fun r =>
    Finset.single_le_sum (f := fun s => ineqBitSize (M s) (rhs s))
      (fun s _ => Nat.zero_le _) (Finset.mem_univ r)
  obtain ⟨k, l, V, Y, hV, _, _, hy_ray⟩ := polyhedron_hrep_to_vrep_bounded hq M rhs φ hφ
  have hY_zero : ∀ j : Fin l, intVecToRat (Y j) = 0 := fun j => hbdd _ (hy_ray j)
  have hcone_zero : (PointedCone.hull ℚ (Set.range fun j => intVecToRat (Y j)) : Set (Fin d → ℚ)) =
      {(0 : Fin d → ℚ)} := by
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hv
      change v ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (Y j)) at hv
      rw [PointedCone.mem_hull_set] at hv
      rcases hv with ⟨c, hsupp, _, rfl⟩
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun w hw => ?_
      rcases hsupp hw with ⟨j, rfl⟩
      dsimp only
      rw [hY_zero j, smul_zero]
    · intro hv; subst hv; exact Submodule.zero_mem _
  refine ⟨k, V, ?_⟩
  rw [hV, hcone_zero]
  ext z
  simp

/-- Helper indexing for `(Λ, δ) ∈ ℝ^{t*m + m}` without universe-polymorphic `Fin.addCases`. -/
private def lamCoeffVec {t m : ℕ} (k : Fin t) (f : Fin m → ℚ) (p : Fin (t * m + m)) : ℚ :=
  if h : p.val < t * m then
    let kj := finProdFinEquiv.symm ⟨p.val, h⟩
    if kj.1 = k then f kj.2 else 0
  else 0

private def pureLamIdx {t m : ℕ} (k : Fin t) (j : Fin m) : Fin (t * m + m) :=
  Fin.castAdd m (finProdFinEquiv (k, j))

private def pureDelIdx (t : ℕ) {m : ℕ} (j : Fin m) : Fin (t * m + m) :=
  Fin.natAdd (t * m) j

private def pureGetLam {t m : ℕ} (v : Fin (t * m + m) → ℚ) (k : Fin t) (j : Fin m) : ℚ :=
  v (pureLamIdx k j)

private def pureGetDel (t : ℕ) {m : ℕ} (v : Fin (t * m + m) → ℚ) (j : Fin m) : ℚ :=
  v (pureDelIdx t j)

private lemma lamCoeffVec_dotProduct {t m : ℕ} (v : Fin (t * m + m) → ℚ) (k : Fin t)
    (f : Fin m → ℚ) : lamCoeffVec k f ⬝ᵥ v = f ⬝ᵥ pureGetLam v k := by
  rw [dotProduct, Fin.sum_univ_add]
  have hright : (∑ j : Fin m, lamCoeffVec k f (Fin.natAdd (t * m) j) *
      v (Fin.natAdd (t * m) j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [lamCoeffVec]
  rw [hright, add_zero]
  have hleft : ∑ km : Fin (t * m), lamCoeffVec k f (Fin.castAdd m km) *
        v (Fin.castAdd m km) =
      ∑ p : Fin t × Fin m, (if p.1 = k then f p.2 else 0) * v (pureLamIdx p.1 p.2) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun km => by
      have hlt : (Fin.castAdd m km).val < t * m := km.isLt
      have hcast : (⟨(Fin.castAdd m km).val, hlt⟩ : Fin (t * m)) = km := Fin.ext rfl
      have hinv : finProdFinEquiv (finProdFinEquiv.symm km) = km :=
        finProdFinEquiv.apply_symm_apply km
      dsimp only [lamCoeffVec, pureLamIdx]
      simp only [hlt, ↓reduceDIte, hcast, Prod.mk.eta, hinv]
  rw [hleft, Fintype.sum_prod_type]
  have hk_sum : ∑ k' : Fin t, ∑ j : Fin m,
      (if k' = k then f j else 0) * v (pureLamIdx k' j) =
      ∑ j : Fin m, f j * v (pureLamIdx k j) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
  rw [hk_sum]; rfl

private def pureIntBoxIneqs {m n t : ℕ} (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) : List (LinIneq (t * m + m)) :=
  ((List.finRange t).flatMap fun k => (List.finRange n).flatMap fun i =>
    let rowVec := lamCoeffVec k (fun j => Aq j i)
    [⟨rowVec, (α k i : ℚ)⟩, ⟨-rowVec, -(α k i : ℚ)⟩]) ++
  ((List.finRange t).flatMap fun k =>
    let bVec := lamCoeffVec k bq
    [⟨bVec, (θ k : ℚ) + 1⟩, ⟨-bVec, -(θ k : ℚ)⟩]) ++
  ((List.finRange (t - 1)).map fun k =>
    let k0 : Fin t := ⟨k.val, by omega⟩
    let k1 : Fin t := ⟨k.val + 1, by omega⟩
    let diffVec := lamCoeffVec k0 bq - lamCoeffVec k1 bq
    ⟨diffVec, (θ k0 : ℚ) - (θ k1 : ℚ)⟩) ++
  ((List.finRange m).flatMap fun j =>
    let dj : Fin (t * m + m) → ℚ := Pi.single (pureDelIdx t j) 1
    [⟨-dj, 0⟩, ⟨dj, 1⟩]) ++
  ((List.finRange t).flatMap fun k => (List.finRange m).flatMap fun j =>
    let lkj : Fin (t * m + m) → ℚ := Pi.single (pureLamIdx k j) 1
    let sumVec : Fin (t * m + m) → ℚ :=
      -(Pi.single (pureLamIdx k j) 1 + Pi.single (pureDelIdx t j) 1)
    [⟨lkj, 1⟩, ⟨-lkj, 1⟩, ⟨sumVec, 0⟩])

private lemma pureIntBoxIneqs_length_pos {m n t : ℕ} (hm : 0 < m)
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) :
    0 < (pureIntBoxIneqs Aq bq α θ).length := by
  have hmem : (⟨-Pi.single (pureDelIdx t ⟨0, hm⟩) (1 : ℚ), 0⟩ : LinIneq (t * m + m)) ∈
      pureIntBoxIneqs Aq bq α θ :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⟨0, hm⟩, List.mem_finRange _, by simp⟩))
  cases h : pureIntBoxIneqs Aq bq α θ with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp

private lemma mem_pureIntBoxIneqs_iff {m n t : ℕ}
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (v : Fin (t * m + m) → ℚ) :
    (∀ ineq ∈ pureIntBoxIneqs Aq bq α θ, ineq.coeff ⬝ᵥ v ≤ ineq.rhs) ↔
    ((∀ k i, (Aqᵀ *ᵥ pureGetLam v k) i = (α k i : ℚ)) ∧
     (∀ k, 0 ≤ pureGetLam v k ⬝ᵥ bq - (θ k : ℚ) ∧
       pureGetLam v k ⬝ᵥ bq - (θ k : ℚ) ≤ 1) ∧
     (∀ k : Fin (t - 1),
       pureGetLam v ⟨k.val, by omega⟩ ⬝ᵥ bq - (θ ⟨k.val, by omega⟩ : ℚ) ≤
       pureGetLam v ⟨k.val + 1, by omega⟩ ⬝ᵥ bq - (θ ⟨k.val + 1, by omega⟩ : ℚ)) ∧
     (∀ j, 0 ≤ pureGetDel t v j ∧ pureGetDel t v j ≤ 1) ∧
     (∀ k j, -1 ≤ pureGetLam v k j ∧ pureGetLam v k j ≤ 1 ∧
       -pureGetLam v k j ≤ pureGetDel t v j)) := by
  have hdot_sing_del : ∀ j : Fin m,
      (Pi.single (pureDelIdx t j) (1 : ℚ) : Fin (t * m + m) → ℚ) ⬝ᵥ v = pureGetDel t v j := by
    intro j; simp [dotProduct, Pi.single_apply, pureGetDel]
  have hdot_sing_lam : ∀ (k : Fin t) (j : Fin m),
      (Pi.single (pureLamIdx k j) (1 : ℚ) : Fin (t * m + m) → ℚ) ⬝ᵥ v = pureGetLam v k j := by
    intro k j; simp [dotProduct, Pi.single_apply, pureGetLam]
  have hdot_At : ∀ (k : Fin t) (i : Fin n),
      lamCoeffVec k (fun j => Aq j i) ⬝ᵥ v = (Aqᵀ *ᵥ pureGetLam v k) i := fun k i => by
    rw [lamCoeffVec_dotProduct v k (fun j => Aq j i)]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hdot_b : ∀ k : Fin t, lamCoeffVec k bq ⬝ᵥ v = pureGetLam v k ⬝ᵥ bq := fun k => by
    rw [lamCoeffVec_dotProduct v k bq, dotProduct_comm]
  simp only [pureIntBoxIneqs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨fun k i => ?_, fun k => ?_, fun k => ?_, fun j => ?_, fun k j => ?_⟩
    · have h1 := h _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, trivial, i, trivial, Or.inl rfl⟩))))
      have h2 := h _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, trivial, i, trivial, Or.inr rfl⟩))))
      dsimp only at h1 h2
      rw [hdot_At k i] at h1
      rw [neg_dotProduct, hdot_At k i] at h2
      linarith
    · have h1 := h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, trivial, Or.inl rfl⟩))))
      have h2 := h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, trivial, Or.inr rfl⟩))))
      dsimp only at h1 h2
      rw [hdot_b k] at h1
      rw [neg_dotProduct, hdot_b k] at h2
      exact ⟨by linarith, by linarith⟩
    · have h1 := h _ (Or.inl (Or.inl (Or.inr ⟨k, trivial, rfl⟩)))
      let k0 : Fin t := ⟨k.val, by omega⟩
      let k1 : Fin t := ⟨k.val + 1, by omega⟩
      dsimp only at h1
      rw [sub_dotProduct, hdot_b k0, hdot_b k1] at h1
      linarith
    · have h1 := h _ (Or.inl (Or.inr ⟨j, trivial, Or.inl rfl⟩))
      have h2 := h _ (Or.inl (Or.inr ⟨j, trivial, Or.inr rfl⟩))
      dsimp only at h1 h2
      rw [neg_dotProduct, hdot_sing_del j] at h1
      rw [hdot_sing_del j] at h2
      exact ⟨by linarith, h2⟩
    · have h1 := h _ (Or.inr ⟨k, trivial, j, trivial, Or.inl rfl⟩)
      have h2 := h _ (Or.inr ⟨k, trivial, j, trivial, Or.inr (Or.inl rfl)⟩)
      have h3 := h _ (Or.inr ⟨k, trivial, j, trivial, Or.inr (Or.inr rfl)⟩)
      dsimp only at h1 h2 h3
      rw [hdot_sing_lam k j] at h1
      rw [neg_dotProduct, hdot_sing_lam k j] at h2
      rw [neg_dotProduct, add_dotProduct, hdot_sing_lam k j, hdot_sing_del j] at h3
      exact ⟨by linarith, h1, by linarith⟩
  · rintro ⟨hAt, hβ, hmono, hdel, hlam⟩ ineq hineq
    rcases hineq with (((⟨k, _, i, _, rfl | rfl⟩ | ⟨k, _, rfl | rfl⟩) | ⟨k, _, rfl⟩) |
        ⟨j, _, rfl | rfl⟩) | ⟨k, _, j, _, rfl | rfl | rfl⟩
    · dsimp only; rw [hdot_At k i, hAt k i]
    · dsimp only; rw [neg_dotProduct, hdot_At k i, hAt k i]
    · dsimp only; rw [hdot_b k]; linarith [(hβ k).2]
    · dsimp only; rw [neg_dotProduct, hdot_b k]; linarith [(hβ k).1]
    · let k0 : Fin t := ⟨k.val, by omega⟩
      let k1 : Fin t := ⟨k.val + 1, by omega⟩
      dsimp only; rw [sub_dotProduct, hdot_b k0, hdot_b k1]; linarith [hmono k]
    · dsimp only; rw [neg_dotProduct, hdot_sing_del j]; linarith [(hdel j).1]
    · dsimp only; rw [hdot_sing_del j]; exact (hdel j).2
    · dsimp only; rw [hdot_sing_lam k j]; exact (hlam k j).2.1
    · dsimp only; rw [neg_dotProduct, hdot_sing_lam k j]; linarith [(hlam k j).1]
    · dsimp only; rw [neg_dotProduct, add_dotProduct, hdot_sing_lam k j, hdot_sing_del j]
      linarith [(hlam k j).2.2]

private lemma pureIntBoxIneqs_hom_ray_zero {m n t : ℕ}
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (v : Fin (t * m + m) → ℚ)
    (hv : (Matrix.of fun r : Fin (pureIntBoxIneqs Aq bq α θ).length =>
        (pureIntBoxIneqs Aq bq α θ)[r.val].coeff) *ᵥ v ≤ 0) :
    v = 0 := by
  have hv_box : ∀ g ∈ pureIntBoxIneqs Aq bq α θ, g.coeff ⬝ᵥ v ≤ 0 := fun g hg => by
    obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hg
    simpa [Matrix.mulVec] using hv ⟨idx, hi⟩
  ext qIdx
  by_cases hlt : qIdx.val < t * m
  · let kj := finProdFinEquiv.symm ⟨qIdx.val, hlt⟩
    have h1 := hv_box ⟨Pi.single (pureLamIdx kj.1 kj.2) 1, 1⟩
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨kj.1, List.mem_finRange _, List.mem_flatMap.mpr
          ⟨kj.2, List.mem_finRange _, by simp⟩⟩))
    have h2 := hv_box ⟨-Pi.single (pureLamIdx kj.1 kj.2) 1, 1⟩
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨kj.1, List.mem_finRange _, List.mem_flatMap.mpr
          ⟨kj.2, List.mem_finRange _, by simp⟩⟩))
    have hdot1 : (Pi.single (pureLamIdx kj.1 kj.2) (1 : ℚ) : Fin (t * m + m) → ℚ) ⬝ᵥ v =
        v (pureLamIdx kj.1 kj.2) := by simp [dotProduct, Pi.single_apply]
    rw [neg_dotProduct] at h2
    rw [hdot1] at h1 h2
    have hl : pureLamIdx kj.1 kj.2 = qIdx := by
      apply Fin.ext
      dsimp [pureLamIdx, kj]
      have := finProdFinEquiv.apply_symm_apply ⟨qIdx.val, hlt⟩
      simpa using congrArg Fin.val this
    rw [hl] at h1 h2
    simp only [Pi.zero_apply]
    linarith
  · let j : Fin m := ⟨qIdx.val - t * m, by omega⟩
    have h1 := hv_box ⟨-Pi.single (pureDelIdx t j) 1, 0⟩
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩)))
    have h2 := hv_box ⟨Pi.single (pureDelIdx t j) 1, 1⟩
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩)))
    have hdot1 : (Pi.single (pureDelIdx t j) (1 : ℚ) : Fin (t * m + m) → ℚ) ⬝ᵥ v =
        v (pureDelIdx t j) := by simp [dotProduct, Pi.single_apply]
    rw [neg_dotProduct] at h1
    rw [hdot1] at h1 h2
    have hd : pureDelIdx t j = qIdx := Fin.ext (by dsimp [pureDelIdx, j]; omega)
    rw [hd] at h1 h2
    simp only [Pi.zero_apply]
    linarith

private def pureMkVertexIneq {m n t : ℕ} (ht : 0 < t)
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (v : Fin (t * m + m) → ℚ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) : LinIneq n :=
  let βv (k : Fin t) : ℚ := pureGetLam v k ⬝ᵥ bq - (θ k : ℚ)
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  let mCoeff (k : Fin t) : ℚ :=
    if k.val = 0 then βv k else βv k - βv ⟨k.val - 1, by omega⟩
  ⟨-(Aqᵀ *ᵥ pureGetDel t v + ∑ k : Fin t, mCoeff k • fun i => (α k i : ℚ)),
    -(βv tLast + pureGetDel t v ⬝ᵥ bq + ∑ k : Fin t, mCoeff k * (θ k : ℚ))⟩

private def pureObjFn {m n t : ℕ} (ht : 0 < t)
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ)
    (x : Fin n → ℚ) (v : Fin (t * m + m) → ℚ) : ℚ :=
  let βv (k : Fin t) : ℚ := pureGetLam v k ⬝ᵥ bq - (θ k : ℚ)
  let z_val (k : Fin t) : ℚ := (fun i => (α k i : ℚ)) ⬝ᵥ x - (θ k : ℚ)
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  let k0 : Fin t := ⟨0, ht⟩
  βv tLast - pureGetDel t v ⬝ᵥ (Aq *ᵥ x - bq) - βv k0 * z_val k0 -
    ∑ k : Fin t, if k.val = 0 then 0 else (βv k - βv ⟨k.val - 1, by omega⟩) * z_val k

private lemma pure_sum_step_split {t : ℕ} (ht : 0 < t) (βv f : Fin t → ℚ) :
    (∑ k : Fin t, (if k.val = 0 then βv k else βv k - βv ⟨k.val - 1, by omega⟩) * f k) =
      βv ⟨0, ht⟩ * f ⟨0, ht⟩ + ∑ k : Fin t,
        if k.val = 0 then 0 else (βv k - βv ⟨k.val - 1, by omega⟩) * f k := by
  let k0 : Fin t := ⟨0, ht⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
  have hk0_term : (if k0.val = 0 then βv k0 else βv k0 - βv ⟨k0.val - 1, by omega⟩) * f k0 =
      βv k0 * f k0 := by simp [k0]
  rw [hk0_term]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun k : Fin t => if k.val = 0 then 0 else (βv k - βv ⟨k.val - 1, by omega⟩) * f k)
    (Finset.mem_univ k0)]
  simp only [k0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
  simp [hk']

private lemma pureMkVertexIneq_eval_eq {m n t : ℕ} (ht : 0 < t)
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (v : Fin (t * m + m) → ℚ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ)
    (x : Fin n → ℚ) :
    (pureMkVertexIneq ht Aq bq v α θ).coeff ⬝ᵥ x - (pureMkVertexIneq ht Aq bq v α θ).rhs =
      pureObjFn ht Aq bq α θ x v := by
  let βv (k : Fin t) : ℚ := pureGetLam v k ⬝ᵥ bq - (θ k : ℚ)
  let z_val (k : Fin t) : ℚ := (fun i => (α k i : ℚ)) ⬝ᵥ x - (θ k : ℚ)
  have hdel_d : pureGetDel t v ⬝ᵥ (Aq *ᵥ x - bq) =
      (Aqᵀ *ᵥ pureGetDel t v) ⬝ᵥ x - pureGetDel t v ⬝ᵥ bq := by
    rw [transpose_mulVec_dot]
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hsum_split :
      (∑ k : Fin t, (if k.val = 0 then βv k else βv k - βv ⟨k.val - 1, by omega⟩) •
          fun i => (α k i : ℚ)) ⬝ᵥ x -
        ∑ k : Fin t, (if k.val = 0 then βv k else βv k - βv ⟨k.val - 1, by omega⟩) * (θ k : ℚ) =
      βv ⟨0, ht⟩ * z_val ⟨0, ht⟩ + ∑ k : Fin t,
        if k.val = 0 then 0 else (βv k - βv ⟨k.val - 1, by omega⟩) * z_val k := by
    rw [sum_dotProduct, ← pure_sum_step_split ht βv z_val, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    dsimp only [z_val]
    ring
  unfold pureMkVertexIneq pureObjFn
  dsimp only
  rw [neg_dotProduct, add_dotProduct]
  linarith [hdel_d, hsum_split]

private lemma pureObjFn_eq_mix1Obj {m n t : ℕ} (ht : 0 < t)
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (v : Fin (t * m + m) → ℚ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ)
    (x : Fin n → ℚ) (hAt : ∀ k i, (Aqᵀ *ᵥ pureGetLam v k) i = (α k i : ℚ)) :
    pureObjFn ht Aq bq α θ x v =
      ({ lam := pureGetLam v
         alpha := α
         theta := θ
         z := fun k => (Aqᵀ *ᵥ pureGetLam v k) ⬝ᵥ x - (θ k : ℚ)
         beta := fun k => pureGetLam v k ⬝ᵥ bq - (θ k : ℚ)
         delta := pureGetDel t v } : MixSepSol m n t).mix1Obj ht Aq bq x := by
  have hz : ∀ k : Fin t, (Aqᵀ *ᵥ pureGetLam v k) ⬝ᵥ x - (θ k : ℚ) =
      (fun i => (α k i : ℚ)) ⬝ᵥ x - (θ k : ℚ) := fun k => by
    simp only [dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hAt k i]
  unfold pureObjFn MixSepSol.mix1Obj
  simp only [hz]

private lemma pureObjFn_convex_nonpos {m n t : ℕ} (ht : 0 < t)
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (x : Fin n → ℚ) :
    Convex ℚ {v : Fin (t * m + m) → ℚ | pureObjFn ht Aq bq α θ x v ≤ 0} := by
  intro v1 hv1 v2 hv2 a b0 ha hb0 hab
  change pureObjFn ht Aq bq α θ x (a • v1 + b0 • v2) ≤ 0
  let z_val (k : Fin t) : ℚ := (fun i => (α k i : ℚ)) ⬝ᵥ x - (θ k : ℚ)
  have hlam_lin : ∀ k, pureGetLam (a • v1 + b0 • v2) k =
      a • pureGetLam v1 k + b0 • pureGetLam v2 k := fun k => by ext j; simp [pureGetLam]
  have hdel_lin : pureGetDel t (a • v1 + b0 • v2) =
      a • pureGetDel t v1 + b0 • pureGetDel t v2 := by ext j; simp [pureGetDel]
  have hβ_lin : ∀ k, (pureGetLam (a • v1 + b0 • v2) k ⬝ᵥ bq - (θ k : ℚ)) =
      a * (pureGetLam v1 k ⬝ᵥ bq - (θ k : ℚ)) +
      b0 * (pureGetLam v2 k ⬝ᵥ bq - (θ k : ℚ)) := fun k => by
    rw [hlam_lin k, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    calc a * (pureGetLam v1 k ⬝ᵥ bq) + b0 * (pureGetLam v2 k ⬝ᵥ bq) - (θ k : ℚ)
        = a * (pureGetLam v1 k ⬝ᵥ bq) + b0 * (pureGetLam v2 k ⬝ᵥ bq) -
            (a + b0) * (θ k : ℚ) := by rw [hab, one_mul]
      _ = _ := by ring
  have hdv_lin : pureGetDel t (a • v1 + b0 • v2) ⬝ᵥ (Aq *ᵥ x - bq) =
      a * (pureGetDel t v1 ⬝ᵥ (Aq *ᵥ x - bq)) +
      b0 * (pureGetDel t v2 ⬝ᵥ (Aq *ᵥ x - bq)) := by
    rw [hdel_lin, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hsum_lin : ∑ k : Fin t, (if k.val = 0 then (0 : ℚ) else
        ((a * (pureGetLam v1 k ⬝ᵥ bq - (θ k : ℚ)) +
          b0 * (pureGetLam v2 k ⬝ᵥ bq - (θ k : ℚ))) -
         (a * (pureGetLam v1 ⟨k.val - 1, by omega⟩ ⬝ᵥ bq -
            (θ ⟨k.val - 1, by omega⟩ : ℚ)) +
          b0 * (pureGetLam v2 ⟨k.val - 1, by omega⟩ ⬝ᵥ bq -
            (θ ⟨k.val - 1, by omega⟩ : ℚ)))) * z_val k) =
      a * ∑ k : Fin t, (if k.val = 0 then 0 else
        ((pureGetLam v1 k ⬝ᵥ bq - (θ k : ℚ)) -
         (pureGetLam v1 ⟨k.val - 1, by omega⟩ ⬝ᵥ bq -
            (θ ⟨k.val - 1, by omega⟩ : ℚ))) * z_val k) +
      b0 * ∑ k : Fin t, (if k.val = 0 then 0 else
        ((pureGetLam v2 k ⬝ᵥ bq - (θ k : ℚ)) -
         (pureGetLam v2 ⟨k.val - 1, by omega⟩ ⬝ᵥ bq -
            (θ ⟨k.val - 1, by omega⟩ : ℚ))) * z_val k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have haff : pureObjFn ht Aq bq α θ x (a • v1 + b0 • v2) =
      a * pureObjFn ht Aq bq α θ x v1 + b0 * pureObjFn ht Aq bq α θ x v2 := by
    unfold pureObjFn
    simp only [hβ_lin, hdv_lin]
    rw [hsum_lin]
    ring
  rw [haff]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hv1) (mul_nonpos_of_nonneg_of_nonpos hb0 hv2)

private lemma pureIntParam_vertex_ineqs {m n t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) :
    ∃ L_p : List (LinIneq n),
      (∀ x ∈ type1MixingClosure Finset.univ Aq bq, ∀ g ∈ L_p, g.coeff ⬝ᵥ x ≤ g.rhs) ∧
      (∀ x ∈ gePoly Aq bq, (∀ g ∈ L_p, g.coeff ⬝ᵥ x ≤ g.rhs) →
        ∀ (Λ : Fin t → Fin m → ℚ),
          IsMixingMatrix Finset.univ Aq bq Λ →
          (∀ k j, -1 < Λ k j ∧ Λ k j < 1) →
          (∀ k i, (Aqᵀ *ᵥ Λ k) i = (α k i : ℚ)) →
          (∀ k, ⌈Λ k ⬝ᵥ bq⌉ - 1 = θ k) →
          (mix1GenIneq ht Aq bq Λ).Satisfies x) := by
  let Lbox := pureIntBoxIneqs Aq bq α θ
  let Mbox : Matrix (Fin Lbox.length) (Fin (t * m + m)) ℚ :=
    Matrix.of fun r => Lbox[r.val].coeff
  let rbox : Fin Lbox.length → ℚ := fun r => Lbox[r.val].rhs
  obtain ⟨kv, V, hV⟩ := polytope_hrep_to_convexHull_vertices
    (pureIntBoxIneqs_length_pos hm Aq bq α θ) Mbox rbox
    (pureIntBoxIneqs_hom_ray_zero Aq bq α θ)
  let L_p : List (LinIneq n) := (List.finRange kv).map fun vi =>
    pureMkVertexIneq ht Aq bq (V vi) α θ
  refine ⟨L_p, ?_, ?_⟩
  · rintro x ⟨hxP, hxMix⟩ g hg
    simp only [L_p, List.mem_map, List.mem_finRange] at hg
    rcases hg with ⟨vi, _, rfl⟩
    have hV_mem : V vi ∈ {v : Fin (t * m + m) → ℚ | Mbox *ᵥ v ≤ rbox} := by
      rw [hV]; exact subset_convexHull ℚ _ ⟨vi, rfl⟩
    have hV_box : ∀ ineq ∈ Lbox, ineq.coeff ⬝ᵥ V vi ≤ ineq.rhs := fun ineq hineq => by
      obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hineq
      simpa [Mbox, rbox, Matrix.mulVec] using hV_mem ⟨idx, hi⟩
    obtain ⟨hAt, hβ, hmono, hdel, hlam⟩ := (mem_pureIntBoxIneqs_iff Aq bq α θ (V vi)).mp hV_box
    let sol : MixSepSol m n t :=
      { lam := pureGetLam (V vi)
        alpha := α
        theta := θ
        z := fun k => (Aqᵀ *ᵥ pureGetLam (V vi) k) ⬝ᵥ x - (θ k : ℚ)
        beta := fun k => pureGetLam (V vi) k ⬝ᵥ bq - (θ k : ℚ)
        delta := pureGetDel t (V vi) }
    have hbeta_mono : Monotone sol.beta := by
      cases t with
      | zero => exact absurd ht (lt_irrefl 0)
      | succ t' => exact Fin.monotone_iff_le_succ.mpr fun k => hmono ⟨k.val, by omega⟩
    have hfeas : IsMixSepFeas Finset.univ Aq bq x sol :=
      ⟨hAt, fun _ i hi => False.elim (hi (Finset.mem_univ i)), fun _ => rfl, fun _ => rfl,
        hbeta_mono, hβ, fun j => (hdel j).1, fun k j => (hlam k j).2.2⟩
    obtain ⟨t', Λ', hΛ'_mix, _, hobj⟩ := (lemma3_3_mixSepI_equiv ht Aq bq hxP).2 sol hfeas
    have hsat := hxMix t' hΛ'_mix.1 Λ' hΛ'_mix
    have hviol_nonpos : violGeIneq (mix1GenIneq hΛ'_mix.1 Aq bq Λ') x ≤ 0 := by
      unfold violGeIneq; change (mix1GenIneq hΛ'_mix.1 Aq bq Λ').rhs ≤ _ at hsat; linarith
    have hmix_nonpos : sol.mix1Obj ht Aq bq x ≤ 0 := le_trans hobj hviol_nonpos
    have heq_v := pureObjFn_eq_mix1Obj ht Aq bq (V vi) α θ x hAt
    have heval := pureMkVertexIneq_eval_eq ht Aq bq (V vi) α θ x
    linarith
  · intro x hxP hxLp Λ hΛ hbd hα_eq hθ_eq
    by_contra hnot
    let v' : Fin (t * m + m) → ℚ := fun p =>
      if h : p.val < t * m then
        let kj := finProdFinEquiv.symm ⟨p.val, h⟩
        Λ kj.1 kj.2
      else mixingDelta ht Λ ⟨p.val - t * m, by omega⟩
    have hv'_lam : pureGetLam v' = Λ := by
      ext k j
      have hlt : (pureLamIdx k j).val < t * m := (finProdFinEquiv (k, j)).isLt
      have hcast : (⟨(pureLamIdx k j).val, hlt⟩ : Fin (t * m)) = finProdFinEquiv (k, j) :=
        Fin.ext rfl
      dsimp only [pureGetLam, v']
      simp only [hlt, ↓reduceDIte, hcast, Equiv.symm_apply_apply]
    have hv'_del : pureGetDel t v' = mixingDelta ht Λ := by
      ext j
      have hge : ¬ (t * m + j.val < t * m) := by omega
      dsimp only [pureGetDel, v', pureDelIdx]
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    have hv'_box : ∀ g ∈ Lbox, g.coeff ⬝ᵥ v' ≤ g.rhs := by
      refine (mem_pureIntBoxIneqs_iff Aq bq α θ v').mpr ?_
      rw [hv'_lam, hv'_del]
      have hβ_eq : ∀ k, Λ k ⬝ᵥ bq - (θ k : ℚ) = mirBeta (Λ k ⬝ᵥ bq) := fun k => by
        rw [← hθ_eq k]; rfl
      simp only [hβ_eq]
      refine ⟨hα_eq, fun k => ⟨(mirBeta_pos _).le, mirBeta_le_one _⟩, fun k => ?_,
        fun j => ?_, fun k j => ?_⟩
      · change mirBeta (Λ ⟨k.val, by omega⟩ ⬝ᵥ bq) ≤ mirBeta (Λ ⟨k.val + 1, by omega⟩ ⬝ᵥ bq)
        exact (hΛ.2.2 (show (⟨k.val, by omega⟩ : Fin t) < ⟨k.val + 1, by omega⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).le
      · refine ⟨le_trans (DashG09MixingRankAndMIRProofCore.posPart_nonneg _)
          (Finset.le_sup' (f := fun k => DashG09MixingRankAndMIRProofCore.posPart (-Λ k j))
            (Finset.mem_univ ⟨0, ht⟩)), Finset.sup'_le _ _ fun k _ => ?_⟩
        exact DashG09MixingRankAndMIRProofCore.posPart_le_of_le (by linarith [(hbd k j).1])
          zero_le_one
      · exact ⟨(hbd k j).1.le, (hbd k j).2.le,
          le_trans (DashG09MixingRankAndMIRProofCore.le_posPart (-Λ k j))
            (Finset.le_sup' (f := fun r => DashG09MixingRankAndMIRProofCore.posPart (-Λ r j))
              (Finset.mem_univ k))⟩
    have hv'_mem : v' ∈ convexHull ℚ (Set.range V) := by
      rw [← hV]
      intro r; simpa [Mbox, rbox, Matrix.mulVec] using hv'_box Lbox[r.val] (List.getElem_mem _)
    have hobj_pos : 0 < pureObjFn ht Aq bq α θ x v' := by
      have hv := (violGeIneq_pos_iff _ _).mpr hnot
      have hβ : ∀ k, pureGetLam v' k ⬝ᵥ bq - (θ k : ℚ) = mirBeta (Λ k ⬝ᵥ bq) := fun k => by
        rw [hv'_lam, ← hθ_eq k]; rfl
      have hz : ∀ k, (fun i => (α k i : ℚ)) ⬝ᵥ x - (θ k : ℚ) =
          (Aqᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ) := fun k => by
        rw [← hθ_eq k]; simp only [dotProduct]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hα_eq k i]
      let zq (k : Fin t) := (Aqᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ bq⌉ - 1 : ℤ) : ℚ)
      let βq (k : Fin t) := mirBeta (Λ k ⬝ᵥ bq)
      have hobj_eq : pureObjFn ht Aq bq α θ x v' = violGeIneq (mix1GenIneq ht Aq bq Λ) x := by
        rw [violGeIneq_mix1GenIneq_eq]
        unfold pureObjFn
        dsimp only
        rw [hv'_del]
        simp only [hβ, hz]
        have hsum := pure_sum_step_split ht βq zq
        dsimp only [βq, zq] at hsum
        linarith [hsum]
      linarith
    have hvert_nonpos : Set.range V ⊆ {v | pureObjFn ht Aq bq α θ x v ≤ 0} := by
      rintro _ ⟨vi, rfl⟩
      change pureObjFn ht Aq bq α θ x (V vi) ≤ 0
      have hmem : pureMkVertexIneq ht Aq bq (V vi) α θ ∈ L_p :=
        List.mem_map.mpr ⟨vi, List.mem_finRange vi, rfl⟩
      have hle := hxLp _ hmem
      have heval := pureMkVertexIneq_eval_eq ht Aq bq (V vi) α θ x
      linarith
    have hconv_le : pureObjFn ht Aq bq α θ x v' ≤ 0 :=
      convexHull_min hvert_nonpos (pureObjFn_convex_nonpos ht Aq bq α θ x) hv'_mem
    linarith

/-- **`Corollary 4.3` (`DashG09`, §4.1):** For every pure-integer system `A *ᵥ x ≥ b`, the Type I
elementary mixing closure `type1MixingClosure Finset.univ (intMatToRat A) (intVecToRat b)` is a
rational polyhedron. -/
theorem corollary4_3_pureInt_type1Closure_isRationalPolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    IsRationalPolyhedron (type1MixingClosure Finset.univ (intMatToRat A) (intVecToRat b)) := by
  classical
  let Aq := intMatToRat A
  let bq := intVecToRat b
  by_cases hm : m = 0
  · subst hm
    have heq : type1MixingClosure Finset.univ Aq bq =
        {x : Fin n → ℚ | (0 : Matrix (Fin 1) (Fin n) ℚ) *ᵥ x ≤ fun _ => 0} := by
      ext x
      simp only [type1MixingClosure, Set.mem_ofPred_eq, Matrix.zero_mulVec]
      constructor
      · intro _ _; simp
      · intro _
        refine ⟨fun j => Fin.elim0 j, fun t ht Λ hΛ => ?_⟩
        have ht1 : t = 1 := by
          by_contra hne
          have h2 : 1 < t := by omega
          have hlt := hΛ.2.2 (show (⟨0, ht⟩ : Fin t) < ⟨1, h2⟩ from Fin.mk_lt_mk.mpr zero_lt_one)
          have hb0 : Λ ⟨0, ht⟩ ⬝ᵥ bq = 0 := by simp [dotProduct]
          have hb1 : Λ ⟨1, h2⟩ ⬝ᵥ bq = 0 := by simp [dotProduct]
          dsimp only at hlt
          rw [hb0, hb1] at hlt
          exact lt_irrefl _ hlt
        subst ht1
        simp only [GeIneq.Satisfies, mix1GenIneq, dotProduct, Finset.univ_eq_empty,
          Finset.sum_empty, Fin.sum_univ_one]
        simp [mirBeta]
    exact ⟨1, 0, fun _ => 0, heq⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  by_cases hne : ∃ x₀ : Fin n → ℚ, x₀ ∈ gePoly Aq bq
  · let Δ := pureIntMaxAbs A b
    let tStar := (2 * m * Δ + 1) ^ (n + 1)
    let Mbound : ℤ := (m : ℤ) * (Δ : ℤ)
    let Iα : Finset ℤ := Finset.Icc (-Mbound) Mbound
    let Iθ : Finset ℤ := Finset.Icc (-Mbound - 1) (Mbound - 1)
    let baseList : List (LinIneq n) :=
      (List.finRange m).map fun j => ⟨-Aq j, -bq j⟩
    let ParamType : Type :=
      Σ (t0 : Fin tStar), (Fin (t0.val + 1) → Fin n → Iα) × (Fin (t0.val + 1) → Iθ)
    choose L_p hL_p using fun p : ParamType =>
      pureIntParam_vertex_ineqs hm_pos (Nat.succ_pos p.1.val) Aq bq
        (fun k i => (p.2.1 k i).1) (fun k => (p.2.2 k).1)
    let allIneqs : List (LinIneq n) :=
      baseList ++ (Finset.univ : Finset ParamType).toList.flatMap L_p
    have heq : type1MixingClosure Finset.univ Aq bq =
        {x : Fin n → ℚ | ∀ ineq ∈ allIneqs, ineq.coeff ⬝ᵥ x ≤ ineq.rhs} := by
      ext x
      simp only [type1MixingClosure, Set.mem_ofPred_eq]
      constructor
      · intro hx g hg
        rcases List.mem_append.mp hg with hbase | hgen
        · simp only [baseList, List.mem_map, List.mem_finRange] at hbase
          rcases hbase with ⟨j, _, rfl⟩
          rw [neg_dotProduct]
          change -(Aq j ⬝ᵥ x) ≤ -bq j
          exact neg_le_neg (hx.1 j)
        · rcases List.mem_flatMap.mp hgen with ⟨p, _, hgp⟩
          exact (hL_p p).1 x hx g hgp
      · intro hxAll
        have hxP : x ∈ gePoly Aq bq := fun j => by
          have hj := hxAll ⟨-Aq j, -bq j⟩ (List.mem_append_left _
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
          rw [neg_dotProduct] at hj
          change -(Aq j ⬝ᵥ x) ≤ -bq j at hj
          change bq j ≤ Aq j ⬝ᵥ x
          linarith
        refine ⟨hxP, fun t ht Λ hΛ => ?_⟩
        by_contra hnot
        obtain ⟨t', ht', Λ', hΛ'_mix, ht'_le, hΛ'_bd, hviol'⟩ :=
          lemma4_2_pureInt_term_bound ht A b hxP Λ hΛ hnot
        obtain ⟨u, rfl⟩ : ∃ u : ℕ, t' = u + 1 := ⟨t' - 1, by omega⟩
        obtain ⟨αBox, θBox, hα_eq, hθ_eq⟩ := extract_bounded_alpha_theta A b Λ' hΛ'_mix hΛ'_bd
        let t0 : Fin tStar := ⟨u, by dsimp only [tStar, Δ] at ht'_le ⊢; omega⟩
        let p : ParamType := ⟨t0, (αBox, θBox)⟩
        have hp_mem : ∀ g ∈ L_p p, g.coeff ⬝ᵥ x ≤ g.rhs := fun g hg =>
          hxAll g (List.mem_append_right baseList
            (List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), hg⟩))
        exact hviol' ((hL_p p).2 x hxP hp_mem Λ' hΛ'_mix hΛ'_bd hα_eq hθ_eq)
    rw [heq]
    exact isRationalPolyhedron_of_list allIneqs
  · push Not at hne
    refine ⟨1, 0, fun _ => -1, ?_⟩
    have hempty : type1MixingClosure Finset.univ Aq bq = ∅ := by
      ext x
      simp only [type1MixingClosure, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxP, _⟩
      exact hne x hxP
    rw [hempty]
    ext x
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, Matrix.zero_mulVec]
    constructor
    · intro h; exact False.elim h
    · intro h
      have h0 := h 0
      dsimp only [Pi.zero_apply] at h0
      linarith

end PureIntegerMixingClosure

/-! ## Section 3: Constructive Simplex-Vertex Extraction -/

section LPVertexBasis

/-- Active-row kernel of `M *ᵥ X ≤ rhs` at `X`. -/
private def activeKer {q p : ℕ} (M : Matrix (Fin q) (Fin p) ℚ) (rhs : Fin q → ℚ)
    (X : Fin p → ℚ) : Submodule ℚ (Fin p → ℚ) where
  carrier := {d : Fin p → ℚ | ∀ i : Fin q, (M *ᵥ X) i = rhs i → (M *ᵥ d) i = 0}
  zero_mem' := fun i _ => by simp
  add_mem' := fun ha hb i hi => by
    rw [Matrix.mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := fun c _ ha i hi => by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha i hi, mul_zero]

/-- **Constructive LP Simplex-Vertex Theorem:** Given any feasible point `X₀` of a pointed
polyhedron `{X | M *ᵥ X ≤ rhs}` (`∀ d, M *ᵥ d = 0 → d = 0`) on which `c ⬝ᵥ X` is bounded above,
there exists a basic feasible solution `X` (`c ⬝ᵥ X₀ ≤ c ⬝ᵥ X`) supported on `p` linearly
independent active constraints `rows : Fin p ↪ Fin q`. -/
theorem exists_lp_vertex_basis {q p : ℕ} (M : Matrix (Fin q) (Fin p) ℚ)
    (rhs : Fin q → ℚ) (c : Fin p → ℚ) (X₀ : Fin p → ℚ)
    (hX₀ : M *ᵥ X₀ ≤ rhs)
    (hker : ∀ d : Fin p → ℚ, M *ᵥ d = 0 → d = 0)
    (hbound : ∃ UB : ℚ, ∀ X : Fin p → ℚ, M *ᵥ X ≤ rhs → c ⬝ᵥ X ≤ UB) :
    ∃ (X : Fin p → ℚ) (rows : Fin p ↪ Fin q),
      M *ᵥ X ≤ rhs ∧
      c ⬝ᵥ X₀ ≤ c ⬝ᵥ X ∧
      (∀ k : Fin p, (M *ᵥ X) (rows k) = rhs (rows k)) ∧
      (M.submatrix rows id).det ≠ 0 := by
  classical
  have hind : ∀ (k : ℕ) (X : Fin p → ℚ),
      M *ᵥ X ≤ rhs → c ⬝ᵥ X₀ ≤ c ⬝ᵥ X →
      Module.finrank ℚ (activeKer M rhs X) = k →
      ∃ (X' : Fin p → ℚ) (rows : Fin p ↪ Fin q),
        M *ᵥ X' ≤ rhs ∧
        c ⬝ᵥ X₀ ≤ c ⬝ᵥ X' ∧
        (∀ k' : Fin p, (M *ᵥ X') (rows k') = rhs (rows k')) ∧
        (M.submatrix rows id).det ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro X hX hcX hrank
      rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk_pos
      · subst h0
        let S : Finset (Fin q) := Finset.univ.filter fun i => (M *ᵥ X) i = rhs i
        let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let A_act : Matrix (Fin S.card) (Fin p) ℚ := M.submatrix (fun r => (e r).1) id
        have hker_eq : LinearMap.ker A_act.mulVecLin = activeKer M rhs X := by
          ext d
          dsimp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, activeKer, Submodule.mem_mk,
            Set.mem_ofPred_eq]
          constructor
          · intro h i hi
            have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            let r : Fin S.card := e.symm ⟨i, hiS⟩
            have hr := congrFun h r
            have her : (e r).1 = i := congrArg Subtype.val (Equiv.apply_symm_apply e ⟨i, hiS⟩)
            simpa [A_act, her, Matrix.mulVec] using hr
          · intro h
            ext r
            exact h (e r).1 (Finset.mem_filter.mp (e r).2).2
        obtain ⟨r, rows_r, cols_r, hr_le, hdet_rc, _, hrank_sum⟩ :=
          exists_nonsingular_rank_submatrix A_act
        rw [hker_eq, hrank] at hrank_sum
        have hr_eq : r = p := by omega
        subst hr_eq
        let rows : Fin r ↪ Fin q :=
          ⟨fun i => (e (rows_r i)).1, fun a b hab =>
            rows_r.injective (e.injective (Subtype.ext hab))⟩
        have hrows_act : ∀ j : Fin r, (M *ᵥ X) (rows j) = rhs (rows j) := fun j =>
          (Finset.mem_filter.mp (e (rows_r j)).2).2
        have hcols_bij : Function.Bijective cols_r :=
          (Fintype.bijective_iff_injective_and_card cols_r).mpr ⟨cols_r.injective, by simp⟩
        let σ : Equiv.Perm (Fin r) := Equiv.ofBijective cols_r hcols_bij
        have hsub_eq : (M.submatrix rows id).submatrix id σ = A_act.submatrix rows_r cols_r := by
          ext i j; rfl
        have hdet_perm : ((M.submatrix rows id).submatrix id σ).det =
            (Equiv.Perm.sign σ : ℚ) * (M.submatrix rows id).det := by
          rw [Matrix.det_permute']
        have hdet_ne : (M.submatrix rows id).det ≠ 0 := by
          intro hzero
          rw [hsub_eq, hzero, mul_zero] at hdet_perm
          exact hdet_rc hdet_perm
        exact ⟨X, rows, hX, hcX, hrows_act, hdet_ne⟩
      · have hne_bot : activeKer M rhs X ≠ ⊥ := by
          intro hbot
          have : Module.finrank ℚ (activeKer M rhs X) = 0 := by rw [hbot, finrank_bot]
          omega
        obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hdir : ∃ d : Fin p → ℚ, d ∈ activeKer M rhs X ∧ 0 ≤ c ⬝ᵥ d ∧
            ∃ i₀ : Fin q, 0 < (M *ᵥ d) i₀ := by
          by_cases hpos : 0 < c ⬝ᵥ d₀
          · refine ⟨d₀, hd₀_mem, hpos.le, ?_⟩
            by_contra hnone
            push Not at hnone
            obtain ⟨UB, hUB⟩ := hbound
            let tStep : ℚ := (UB - c ⬝ᵥ X + 1) / (c ⬝ᵥ d₀)
            have htStep_nn : 0 ≤ tStep := div_nonneg (by linarith [hUB X hX]) hpos.le
            have hfeas : M *ᵥ (X + tStep • d₀) ≤ rhs := fun i => by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linarith [hX i, mul_nonpos_of_nonneg_of_nonpos htStep_nn (hnone i)]
            have hlt : UB < c ⬝ᵥ (X + tStep • d₀) := by
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
              have hcancel : tStep * (c ⬝ᵥ d₀) = UB - c ⬝ᵥ X + 1 := by
                dsimp [tStep]; field_simp [hpos.ne']
              linarith
            exact absurd (hUB _ hfeas) (not_le_of_gt hlt)
          · by_cases hneg : c ⬝ᵥ d₀ < 0
            · let d₁ : Fin p → ℚ := -d₀
              have hc1 : 0 < c ⬝ᵥ d₁ := by dsimp [d₁]; rw [dotProduct_neg]; linarith
              refine ⟨d₁, (activeKer M rhs X).neg_mem hd₀_mem, hc1.le, ?_⟩
              by_contra hnone
              push Not at hnone
              obtain ⟨UB, hUB⟩ := hbound
              let tStep : ℚ := (UB - c ⬝ᵥ X + 1) / (c ⬝ᵥ d₁)
              have htStep_nn : 0 ≤ tStep := div_nonneg (by linarith [hUB X hX]) hc1.le
              have hfeas : M *ᵥ (X + tStep • d₁) ≤ rhs := fun i => by
                rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linarith [hX i, mul_nonpos_of_nonneg_of_nonpos htStep_nn (hnone i)]
              have hlt : UB < c ⬝ᵥ (X + tStep • d₁) := by
                rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
                have hcancel : tStep * (c ⬝ᵥ d₁) = UB - c ⬝ᵥ X + 1 := by
                  dsimp [tStep]; field_simp [hc1.ne']
                linarith
              exact absurd (hUB _ hfeas) (not_le_of_gt hlt)
            · have hc0 : c ⬝ᵥ d₀ = 0 := by linarith
              have hMd_ne : M *ᵥ d₀ ≠ 0 := fun hz => hd₀_ne (hker d₀ hz)
              by_cases h1 : ∃ i₀, 0 < (M *ᵥ d₀) i₀
              · exact ⟨d₀, hd₀_mem, by linarith, h1⟩
              · push Not at h1
                have h2 : ∃ i₀, (M *ᵥ d₀) i₀ < 0 := by
                  by_contra hall
                  push Not at hall
                  exact hMd_ne (funext fun i => le_antisymm (h1 i) (hall i))
                rcases h2 with ⟨i₀, hi₀⟩
                refine ⟨-d₀, (activeKer M rhs X).neg_mem hd₀_mem, by rw [dotProduct_neg, hc0, neg_zero],
                  i₀, by rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith⟩
        rcases hdir with ⟨d, hd_mem, hcd_nn, ⟨i₀, hi₀_pos⟩⟩
        let posSet : Finset (Fin q) := Finset.univ.filter fun i => 0 < (M *ᵥ d) i
        have hpos_ne : posSet.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩⟩
        let ratio (i : Fin q) : ℚ := (rhs i - (M *ᵥ X) i) / (M *ᵥ d) i
        obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image posSet ratio hpos_ne
        have hiStar_pos : 0 < (M *ᵥ d) iStar := (Finset.mem_filter.mp hiStar_mem).2
        have hnot_act : (M *ᵥ X) iStar ≠ rhs iStar := fun heq =>
          absurd (hd_mem iStar heq) hiStar_pos.ne'
        have hlt_act : (M *ᵥ X) iStar < rhs iStar := lt_of_le_of_ne (hX iStar) hnot_act
        let α : ℚ := ratio iStar
        have hα_pos : 0 < α := div_pos (sub_pos.mpr hlt_act) hiStar_pos
        let X' : Fin p → ℚ := X + α • d
        have hX'_feas : M *ᵥ X' ≤ rhs := fun i => by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hdi : 0 < (M *ᵥ d) i
          · have hi_mem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
            have hle : α ≤ (rhs i - (M *ᵥ X) i) / (M *ᵥ d) i := hiStar_min i hi_mem
            have hmul : α * (M *ᵥ d) i ≤ rhs i - (M *ᵥ X) i := (le_div_iff₀ hdi).mp hle
            linarith
          · push Not at hdi
            have hmul : α * (M *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hdi
            linarith [hX i]
        have hcX' : c ⬝ᵥ X₀ ≤ c ⬝ᵥ X' := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          linarith [mul_nonneg hα_pos.le hcd_nn]
        have hX'_act_star : (M *ᵥ X') iStar = rhs iStar := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hcancel : α * (M *ᵥ d) iStar = rhs iStar - (M *ᵥ X) iStar := by
            dsimp [α, ratio]; field_simp [hiStar_pos.ne']
          linarith
        have hker_lt : activeKer M rhs X' < activeKer M rhs X := by
          refine lt_of_le_of_ne (fun z hz i hi => ?_) ?_
          · have hXi' : (M *ᵥ X') i = rhs i := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                hd_mem i hi, mul_zero, add_zero, hi]
            exact hz i hXi'
          · intro heq
            have hd_in' : d ∈ activeKer M rhs X' := by rw [heq]; exact hd_mem
            have hz0 := hd_in' iStar hX'_act_star
            linarith
        have hrank_lt : Module.finrank ℚ (activeKer M rhs X') < k := by
          rw [← hrank]
          exact Submodule.finrank_lt_finrank_of_lt hker_lt
        exact ih (Module.finrank ℚ (activeKer M rhs X')) hrank_lt X' hX'_feas hcX' rfl
  exact hind (Module.finrank ℚ (activeKer M rhs X₀)) X₀ hX₀ (le_refl _) rfl

/-- **Mixed Equality-and-Inequality LP Simplex-Vertex Theorem:** Extracts a basic feasible
solution `X` (`c ⬝ᵥ X₀ ≤ c ⬝ᵥ X`) from `{X | E *ᵥ X = bE ∧ L *ᵥ X ≤ bL}` (assuming trivial
joint kernel and upper bounded objective), returning injective active equality rows `rowsE`
and tight inequality rows `rowsL` whose stacked `p × p` matrix has nonzero determinant. -/
theorem exists_lp_eq_ineq_vertex_basis {qE qL p : ℕ} (E : Matrix (Fin qE) (Fin p) ℚ)
    (bE : Fin qE → ℚ) (L : Matrix (Fin qL) (Fin p) ℚ) (bL : Fin qL → ℚ)
    (c : Fin p → ℚ) (X₀ : Fin p → ℚ)
    (hE₀ : E *ᵥ X₀ = bE) (hL₀ : L *ᵥ X₀ ≤ bL)
    (hker : ∀ d : Fin p → ℚ, E *ᵥ d = 0 → L *ᵥ d = 0 → d = 0)
    (hbound : ∃ UB : ℚ, ∀ X : Fin p → ℚ, E *ᵥ X = bE → L *ᵥ X ≤ bL → c ⬝ᵥ X ≤ UB) :
    ∃ (X : Fin p → ℚ) (kE kL : ℕ) (hk : kE + kL = p)
      (rowsE : Fin kE ↪ Fin qE) (rowsL : Fin kL ↪ Fin qL),
      E *ᵥ X = bE ∧
      L *ᵥ X ≤ bL ∧
      c ⬝ᵥ X₀ ≤ c ⬝ᵥ X ∧
      (∀ j : Fin kL, (L *ᵥ X) (rowsL j) = bL (rowsL j)) ∧
      (Matrix.of (fun r : Fin p =>
        (finCongr hk.symm r).addCases (fun i => E (rowsE i)) (fun j => L (rowsL j)))).det ≠ 0 := by
  classical
  let q := qE + (qE + qL)
  let M : Matrix (Fin q) (Fin p) ℚ :=
    Matrix.of fun r =>
      Fin.addCases (fun i => E i) (fun r' => Fin.addCases (fun i => -E i) (fun j => L j) r') r
  let rhs : Fin q → ℚ :=
    Fin.addCases bE (Fin.addCases (-bE) bL)
  have hM_equiv : ∀ X : Fin p → ℚ, M *ᵥ X ≤ rhs ↔ (E *ᵥ X = bE ∧ L *ᵥ X ≤ bL) := by
    intro X
    constructor
    · intro hM
      refine ⟨funext fun i => le_antisymm ?_ ?_, fun j => ?_⟩
      · have h1 := hM (Fin.castAdd (qE + qL) i)
        simpa [M, rhs, Matrix.mulVec] using h1
      · have h2 := hM (Fin.natAdd qE (Fin.castAdd qL i))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right,
          Fin.addCases_left, Pi.neg_apply, neg_mul] at h2
        rw [Finset.sum_neg_distrib] at h2
        change -(E i ⬝ᵥ X) ≤ -bE i at h2
        change bE i ≤ E i ⬝ᵥ X
        linarith
      · have h3 := hM (Fin.natAdd qE (Fin.natAdd qE j))
        simpa [M, rhs, Matrix.mulVec] using h3
    · rintro ⟨hE, hL⟩ r
      refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun j => ?_) r') r
      · have hi := congrFun hE i; simpa [M, rhs, Matrix.mulVec] using hi.le
      · have hi := congrFun hE i
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right,
          Fin.addCases_left, Pi.neg_apply, neg_mul]
        rw [Finset.sum_neg_distrib]
        change -(E *ᵥ X) i ≤ -bE i; rw [hi]
      · simpa [M, rhs, Matrix.mulVec] using hL j
  have hkerM : ∀ d : Fin p → ℚ, M *ᵥ d = 0 → d = 0 := by
    intro d hd
    have hE0 : E *ᵥ d = 0 := funext fun i => by
      have := congrFun hd (Fin.castAdd (qE + qL) i)
      simpa [M, Matrix.mulVec] using this
    have hL0 : L *ᵥ d = 0 := funext fun j => by
      have := congrFun hd (Fin.natAdd qE (Fin.natAdd qE j))
      simpa [M, Matrix.mulVec] using this
    exact hker d hE0 hL0
  have hboundM : ∃ UB : ℚ, ∀ X : Fin p → ℚ, M *ᵥ X ≤ rhs → c ⬝ᵥ X ≤ UB := by
    obtain ⟨UB, hUB⟩ := hbound
    exact ⟨UB, fun X hX => let h := (hM_equiv X).mp hX; hUB X h.1 h.2⟩
  obtain ⟨X, rows, hMX, hcX, hrows_act, hdet⟩ :=
    exists_lp_vertex_basis M rhs c X₀ ((hM_equiv X₀).mpr ⟨hE₀, hL₀⟩) hkerM hboundM
  obtain ⟨hEX, hLX⟩ := (hM_equiv X).mp hMX
  let signVec : Fin p → ℚ := fun k =>
    if qE ≤ (rows k).val ∧ (rows k).val < qE + qE then -1 else 1
  let Bclean : Matrix (Fin p) (Fin p) ℚ := Matrix.diagonal signVec * M.submatrix rows id
  have hBclean_det : Bclean.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => ?_) hdet
    dsimp [signVec]; split_ifs <;> norm_num
  let mapIdx (r : Fin q) : Fin qE ⊕ Fin qL :=
    Fin.addCases (fun i => Sum.inl i)
      (fun r' => Fin.addCases (fun i => Sum.inl i) (fun j => Sum.inr j) r') r
  have hBclean_row : ∀ k : Fin p, Bclean k =
      match mapIdx (rows k) with
      | Sum.inl i => E i
      | Sum.inr j => L j := fun k => by
    ext col
    have hmul : Bclean k col = signVec k * M (rows k) col := by
      simp [Bclean, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hmul]
    have hrk_cases : ∀ r : Fin q,
        (if qE ≤ r.val ∧ r.val < qE + qE then (-1 : ℚ) else 1) * M r col =
        (match mapIdx r with | Sum.inl i => E i | Sum.inr j => L j) col := fun r => by
      refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun j => ?_) r') r
      · split_ifs with hcond
        · exfalso; simp at hcond; omega
        · simp [M, mapIdx]
      · split_ifs with hcond
        · simp [M, mapIdx]
        · exfalso; simp at hcond
      · split_ifs with hcond
        · exfalso; simp at hcond
        · simp [M, mapIdx]
    exact hrk_cases (rows k)
  have hmap_inj : Function.Injective (fun k => mapIdx (rows k)) := by
    intro k1 k2 heq
    by_contra hne
    have hrow_eq : Bclean k1 = Bclean k2 := by
      dsimp only at heq
      rw [hBclean_row k1, hBclean_row k2, heq]
    exact hBclean_det (Matrix.det_zero_of_row_eq hne hrow_eq)
  let SE : Finset (Fin p) := Finset.univ.filter fun k => (mapIdx (rows k)).isLeft
  let SL : Finset (Fin p) := Finset.univ.filter fun k => ¬ (mapIdx (rows k)).isLeft
  have hk_sum : SE.card + SL.card = p := by
    have hcompl : SL = SEᶜ := by ext k; simp [SE, SL]
    rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]
  let eE : Fin SE.card ≃ SE := (Fintype.equivFinOfCardEq (Fintype.card_coe SE)).symm
  let eL : Fin SL.card ≃ SL := (Fintype.equivFinOfCardEq (Fintype.card_coe SL)).symm
  have hgetE : ∀ i : Fin SE.card, ∃ idx : Fin qE, mapIdx (rows (eE i).1) = Sum.inl idx := fun i => by
    have hl := (Finset.mem_filter.mp (eE i).2).2
    cases h : mapIdx (rows (eE i).1) with
    | inl idx => exact ⟨idx, rfl⟩
    | inr val => rw [h] at hl; exact False.elim (Bool.noConfusion hl)
  have hgetL : ∀ j : Fin SL.card, ∃ idx : Fin qL, mapIdx (rows (eL j).1) = Sum.inr idx := fun j => by
    have hl := (Finset.mem_filter.mp (eL j).2).2
    cases h : mapIdx (rows (eL j).1) with
    | inr idx => exact ⟨idx, rfl⟩
    | inl val => rw [h] at hl; exact False.elim (hl rfl)
  let getE (i : Fin SE.card) : Fin qE := Classical.choose (hgetE i)
  let getL (j : Fin SL.card) : Fin qL := Classical.choose (hgetL j)
  have hgetE_spec : ∀ i, mapIdx (rows (eE i).1) = Sum.inl (getE i) :=
    fun i => Classical.choose_spec (hgetE i)
  have hgetL_spec : ∀ j, mapIdx (rows (eL j).1) = Sum.inr (getL j) :=
    fun j => Classical.choose_spec (hgetL j)
  let rowsE : Fin SE.card ↪ Fin qE :=
    ⟨getE, fun a b hab => eE.injective (Subtype.ext (hmap_inj (by
      dsimp only; rw [hgetE_spec a, hgetE_spec b, hab])))⟩
  let rowsL : Fin SL.card ↪ Fin qL :=
    ⟨getL, fun a b hab => eL.injective (Subtype.ext (hmap_inj (by
      dsimp only; rw [hgetL_spec a, hgetL_spec b, hab])))⟩
  let σAux : Fin (SE.card + SL.card) ≃ Fin p :=
    Equiv.ofBijective
      (Fin.addCases (fun i => (eE i).1) (fun j => (eL j).1))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro a b hab
        revert hab
        refine Fin.addCases (fun a1 => Fin.addCases (fun b1 => fun hab => ?_) (fun b2 => fun hab => ?_) b)
          (fun a2 => Fin.addCases (fun b1 => fun hab => ?_) (fun b2 => fun hab => ?_) b) a
        · simp only [Fin.addCases_left] at hab
          exact congrArg (Fin.castAdd SL.card) (eE.injective (Subtype.ext hab))
        · exfalso
          have h1 := (Finset.mem_filter.mp (eE a1).2).2
          have h2 := (Finset.mem_filter.mp (eL b2).2).2
          simp only [Fin.addCases_left, Fin.addCases_right] at hab
          rw [hab] at h1; exact h2 h1
        · exfalso
          have h1 := (Finset.mem_filter.mp (eL a2).2).2
          have h2 := (Finset.mem_filter.mp (eE b1).2).2
          simp only [Fin.addCases_left, Fin.addCases_right] at hab
          rw [hab] at h1; exact h1 h2
        · simp only [Fin.addCases_right] at hab
          exact congrArg (Fin.natAdd SE.card) (eL.injective (Subtype.ext hab)), by simp [hk_sum]⟩)
  let σ : Equiv.Perm (Fin p) := (finCongr hk_sum.symm).trans σAux
  have hL_act : ∀ j : Fin SL.card, (L *ᵥ X) (rowsL j) = bL (rowsL j) := fun j => by
    have hact := hrows_act (eL j).1
    have hmap := hgetL_spec j
    have hnot : (rows (eL j).1) = Fin.natAdd qE (Fin.natAdd qE (rowsL j)) := by
      let r := rows (eL j).1
      change r = Fin.natAdd qE (Fin.natAdd qE (getL j))
      have hmap' : mapIdx r = Sum.inr (getL j) := hmap
      revert hmap'
      refine Fin.addCases (fun i h => ?_)
        (fun r' => Fin.addCases (fun i h => ?_) (fun idx h => ?_) r') r
      · simp [mapIdx] at h
      · simp [mapIdx] at h
      · simp only [mapIdx, Fin.addCases_right, Sum.inr.injEq] at h
        rw [h]
    rw [hnot] at hact
    simpa [M, rhs, Matrix.mulVec] using hact
  have hfinal_det : (Matrix.of (fun r : Fin p =>
      (finCongr hk_sum.symm r).addCases (fun i => E (rowsE i)) (fun j => L (rowsL j)))).det ≠ 0 := by
    have hmat : Matrix.of (fun r : Fin p =>
        (finCongr hk_sum.symm r).addCases (fun i => E (rowsE i)) (fun j => L (rowsL j))) =
        Bclean.submatrix σ id := by
      ext r c
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      have hσ_eq : σ r = Fin.addCases (fun i => (eE i).1) (fun j => (eL j).1)
          (finCongr hk_sum.symm r) := rfl
      rw [hσ_eq]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) (finCongr hk_sum.symm r)
      · have h1 := hBclean_row (eE i).1
        rw [hgetE_spec i] at h1
        dsimp only [rowsE]
        simp only [Fin.addCases_left]
        exact (congrFun h1 c).symm
      · have h1 := hBclean_row (eL j).1
        rw [hgetL_spec j] at h1
        dsimp only [rowsL]
        simp only [Fin.addCases_right]
        exact (congrFun h1 c).symm
    rw [hmat, Matrix.det_permute σ Bclean]
    refine mul_ne_zero ?_ hBclean_det
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  exact ⟨X, SE.card, SL.card, hk_sum, rowsE, rowsL, hEX, hLX, hcX, hL_act, hfinal_det⟩

end LPVertexBasis

end PNP.DashG09MixingSplitAndPureClosureCore
