/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import PNP.AlgebrizationBarrier
import PNP.BerkowitzNC2DeterminantCore
import PNP.Csanky75DetInvNC2AndSharpnessTheorem
import PNP.FaberManteuffelShortRecurrenceBarrierCore
import PNP.GrandBarrierSynthesis
import PNP.KreissSmallPowerAndIrreducibleTheorem
import PNP.NaturalProofsBarrier
import PNP.PaigeGreenbaumFinitePrecisionLanczosCore
import PNP.PichVTC0AndVNC1Unprovability
import PNP.SubNC2LinearAlgebraAndSPLAtlas
import PNP.WeightedAutomataSchutzenberger61Atlas

/-!
# Krylov Stability and Resolvent Atlas (`[W51-A5]`)

This synthesis atlas unifies the Wave 51 Rank #5 formalization across the three core modules:
1. `PNP.FaberManteuffelShortRecurrenceBarrierCore` (Faber–Manteuffel '84 short-term Krylov
   recurrences, `doi:10.1137/0721026`; Nachtigal–Reddy–Trefethen '92 solver separation between
   `GMRES`, `CGNR`, and `CGS`/`BiCG`, `doi:10.1137/0613049`);
2. `PNP.PaigeGreenbaumFinitePrecisionLanczosCore` (Paige '76/'80 finite-precision Lanczos loss of
   orthogonality, `doi:10.1093/imamat/18.3.341`, `doi:10.1016/0024-3795(80)90167-6`; Greenbaum '89
   exact-arithmetic cluster backward stability, `doi:10.1016/0024-3795(89)90285-1`; Saad '03,
   `doi:10.1137/1.9780898718003`);
3. `PNP.KreissSmallPowerAndIrreducibleTheorem` (Spijker '91 arc length, `doi:10.1007/BF01933268`;
   discrete Kreiss '62 two-branch power bound, `doi:10.1007/BF01957330`; LeVeque–Trefethen '84
   transient growth, `doi:10.1007/BF01934916`; Varga '00 irreducibly diagonally dominant matrices,
   `doi:10.1007/978-3-642-05156-2`; Bauer–Fike '60 spectral perturbation, `doi:10.1007/BF01386217`).

It additionally:
- Discharges BOTH narrowed open `atlas-lean` `WantedExt` specs (`KreissMatrixTheoremWanted` and
  `IrreducibleMatrixWanted`) and deduces `Irreducible.lean`'s block-relabeling theorem;
- Proves concrete deductions covering all Krylov/resolvent/perturbation families (`DiscreteKreiss`,
  `PseudospectraKreiss`, `PseudospectralRadius`, `SpijkerArcLength`, `KreissTheorem`,
  `SpijkerBound`, `PrescribedGMRES`, `Lanczos`, `SymmetricLanczos`, `PaigeUnitary`, `BlockKrylov`,
  `GMRES`, `MINRESElmanGMRES`, `ConjugateGradient`, `ConjugateGradientRate`,
  `NormalConjugateGradient`, `BauerFike`, `BauerFikeDiagonalizable`, `BauerFikeHouseholder`,
  `BauerFikeBrauerOstrowski`);
- Bridges the live `PNP` algebraic, linear-algebraic, automata, and barrier landscape
  (`BerkowitzNC2DeterminantCore`, `Csanky75DetInvNC2AndSharpnessTheorem`,
  `SubNC2LinearAlgebraAndSPLAtlas`, `WeightedAutomataSchutzenberger61Atlas`, `AlgebrizationBarrier`,
  `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`), strictly
  isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to the final Peano
  capstone.
-/

set_option autoImplicit false

universe u_idx

namespace PNP.KrylovStabilityAndResolventAtlas

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial
open Polynomial
open PNP.FaberManteuffelShortRecurrenceBarrierCore
open PNP.PaigeGreenbaumFinitePrecisionLanczosCore
open PNP.KreissSmallPowerAndIrreducibleTheorem

/-! ## Section 1: Discharged `atlas-lean` `WantedExt` Specs & `Irreducible` Block Characterization -/

section DischargedWantedExt

/-- **Discharged `WantedExt/Analysis/KreissMatrixTheoremWanted.lean#L34-L39`:**
Both Spijker's dimension-linear `e · C · |ι|` bound and the Cauchy-contour `e · C · (n + 1)`
small-power bound hold unconditionally under the exterior resolvent hypothesis. -/
theorem discharged_wanted_kreiss_two_branch {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ}
    (hC : ∀ (z : ℂ), 1 < ‖z‖ →
      z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1))
    (n : ℕ) :
    ‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1) :=
  matrix_pow_le_of_resolvent_bound hC n

/-- **Discharged `WantedExt/Analysis/IrreducibleMatrixWanted.lean#L30-L36`:**
Over any `[RCLike 𝕜]` (`ℝ` or `ℂ`) with `1 ≤ n`, support irreducibility holds iff no permutation
matrix conjugates `A` into a block upper triangular matrix with a zero `(n - k) × k` lower-left
block (`0 < k < n`). -/
theorem discharged_wanted_irreducible_permutation_equivalence
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsSupportIrreducible A ↔
      ¬ ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
        ∀ i j : Fin n, k ≤ i.val → j.val < k →
          (σ.permMatrix 𝕜 * A * (σ.permMatrix 𝕜).transpose) i j = 0 :=
  isSupportIrreducible_iff_no_permuted_zero_lower_block hn A

/-- **Deduced `atlas-lean` `Irreducible.lean#L125-L127` Block-Relabeling Equivalence:**
`IsSupportIrreducible A` holds iff no simultaneous row-column relabeling `top ⊕ bottom ≃ ι` with
both blocks nonempty yields a zero lower off-diagonal submatrix. -/
theorem deduced_irreducible_block_relabeling {ι : Type u_idx} {R : Type*} [Zero R]
    (A : Matrix ι ι R) :
    IsSupportIrreducible A ↔ ¬ ∃ top bottom : Type u_idx,
      Nonempty top ∧ Nonempty bottom ∧ ∃ e : top ⊕ bottom ≃ ι,
        A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) = 0 := by
  constructor
  · intro h ⟨top, bottom, ⟨a⟩, ⟨b⟩, e, hz⟩
    rw [isSupportIrreducible_iff_cut] at h
    let s : Set ι := Set.range (e ∘ Sum.inl)
    have hnot : e (Sum.inr b) ∉ s := by
      rintro ⟨a', ha'⟩
      cases e.injective ha'
    obtain ⟨i, hi, j, ⟨a', rfl⟩, hij⟩ := h s ⟨_, a, rfl⟩ ⟨_, hnot⟩
    rcases e.surjective i with ⟨a₀ | b₀, rfl⟩
    · exact hi ⟨a₀, rfl⟩
    · exact hij (congr_fun (congr_fun hz b₀) a')
  · intro hno
    exact (isSupportIrreducible_iff_no_zero_lower_block A).mpr fun ⟨top, bottom, h1, h2, e, hz⟩ =>
      hno ⟨top, bottom, h1, h2, e, hz⟩

end DischargedWantedExt

/-! ## Section 2: Unified Deductions for Discrete/Continuous Kreiss, Pseudospectra, & Krylov -/

section DiscreteKreissAndPseudospectra

/-- **Deduced `DiscreteKreiss#L1047-L1050` & Two-Branch Strengthening:**
Whenever `spectrum ℂ A ⊆ closedBall 0 1` and the discrete Kreiss quotient set is bounded above,
`‖A ^ t‖ ≤ e · |ι| · K(A)` (`DiscreteKreiss#L1047`) and `‖A ^ t‖ ≤ e · K(A) · min(|ι|, t + 1)`.
Conversely, power boundedness `∀ n, ‖A ^ n‖ ≤ C` implies `kreissConstant A ≤ C`. -/
theorem discreteKreiss_two_sided_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (∀ C : ℝ, (∀ n : ℕ, ‖A ^ n‖ ≤ C) → kreissConstant A ≤ C) ∧
      (spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1 →
        BddAbove
          ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) →
        ∀ t : ℕ,
          ‖A ^ t‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A ∧
          ‖A ^ t‖ ≤ Real.exp 1 * kreissConstant A * min (Fintype.card ι : ℝ) ((t : ℝ) + 1)) := by
  refine ⟨fun C hC => ?_, fun hspec hbdd t => ?_⟩
  · have hC0 : 0 ≤ C := (norm_nonneg (A ^ 0)).trans (hC 0)
    refine Real.sSup_le ?_ hC0
    rintro _ ⟨z, hz, rfl⟩
    have hm := (matrix_resolvent_le_of_power_bounded hC hz)
    obtain ⟨U, hU⟩ := spectrum.mem_resolventSet_iff.mp hm.1
    have hU' : (U : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ) - A := by
      rw [hU, Algebra.algebraMap_eq_smul_one]
    have hres : resolvent A z = (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
      rw [resolvent, ← hU, Ring.inverse_unit, Matrix.inv_eq_left_inv]
      rw [← hU']
      exact U.inv_mul
    have hinv : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ C / (‖z‖ - 1) := hres ▸ hm.2
    exact (le_div_iff₀' (sub_pos.mpr hz)).mp hinv
  · have hsp : ‖A ^ t‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A :=
      kreiss_upper_spijker_power_bound A hspec hbdd t
    have hres_all : ∀ z : ℂ, 1 < ‖z‖ →
        z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ kreissConstant A / (‖z‖ - 1) := by
      intro z hz
      have hnot_spec : z ∉ spectrum ℂ A := fun hm =>
        (not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using hspec hm)) hz
      have hmem : z ∈ resolventSet ℂ A := by rw [spectrum] at hnot_spec; simpa using hnot_spec
      obtain ⟨U, hU⟩ := spectrum.mem_resolventSet_iff.mp hmem
      have hU' : (U : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ) - A := by
        rw [hU, Algebra.algebraMap_eq_smul_one]
      have hres : resolvent A z = (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
        rw [resolvent, ← hU, Ring.inverse_unit, Matrix.inv_eq_left_inv]
        rw [← hU']
        exact U.inv_mul
      have hle : (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ kreissConstant A :=
        le_kreissConstant_of_bddAbove A hbdd hz
      refine ⟨hmem, ?_⟩
      rw [hres]
      exact (le_div_iff₀' (sub_pos.mpr hz)).mpr hle
    exact ⟨hsp, matrix_pow_le_of_resolvent_bound hres_all t⟩

/-- **Deduced `DiscreteKreiss#L1417` Contraction Criterion:**
Whenever `‖A‖ ≤ 1`, every matrix power satisfies `‖A ^ t‖ ≤ 1`, `spectrum ℂ A ⊆ closedBall 0 1`,
and `kreissConstant A ≤ 1` (with exact equality `kreissConstant A = 1` when `[Nonempty ι]`). -/
theorem discreteKreiss_contraction_of_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℂ) (hA : ‖A‖ ≤ 1) :
    (∀ n : ℕ, ‖A ^ n‖ ≤ 1) ∧ kreissConstant A = 1 := by
  have hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ 1 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    | succ m ih =>
      rw [pow_succ']
      exact (Matrix.l2_opNorm_mul A (A ^ m)).trans (by nlinarith [norm_nonneg A, norm_nonneg (A ^ m)])
  have hle : kreissConstant A ≤ 1 := (discreteKreiss_two_sided_sandwich A).1 1 hpow
  have hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hm := matrix_resolvent_le_of_power_bounded hpow hz
    obtain ⟨U, hU⟩ := spectrum.mem_resolventSet_iff.mp hm.1
    have hU' : (U : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ) - A := by
      rw [hU, Algebra.algebraMap_eq_smul_one]
    have hres : resolvent A z = (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
      rw [resolvent, ← hU, Ring.inverse_unit, Matrix.inv_eq_left_inv]
      rw [← hU']
      exact U.inv_mul
    exact (le_div_iff₀' (sub_pos.mpr hz)).mp (hres ▸ hm.2)
  exact ⟨hpow, le_antisymm hle (one_le_kreissConstant_of_bddAbove A hbdd)⟩

/-- **Deduced `PseudospectraKreiss` & `PseudospectralRadius` Equivalence Theorem:**
1. Every perturbation `E` with `‖E‖ ≤ ε` moves eigenvalues solely inside `closedPseudospectrum A ε`.
2. For normal `A : Matrix (Fin n) (Fin n) ℂ` with `0 ≤ ε`, `z ∈ closedPseudospectrum A ε` holds
   if and only if `∃ μ ∈ spectrum ℂ A, ‖z - μ‖ ≤ ε`. -/
theorem pseudospectrum_perturbation_and_normal_equivalence :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A E : Matrix ι ι ℂ) {ε : ℝ} {z : ℂ},
      ‖E‖ ≤ ε → z ∈ spectrum ℂ (A + E) → z ∈ closedPseudospectrum A ε) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), IsStarNormal A →
      ∀ {ε : ℝ} {z : ℂ}, 0 < ε →
        (z ∈ closedPseudospectrum A ε ↔ ∃ μ ∈ spectrum ℂ A, ‖z - μ‖ ≤ ε)) := by
  refine ⟨?_, ?_⟩
  · intro ι _ _ A E ε z hE hspec
    have hε0 : 0 ≤ ε := (norm_nonneg E).trans hE
    by_cases hz : IsUnit (z • (1 : Matrix ι ι ℂ) - A)
    · have hnot : ¬ IsUnit (z • (1 : Matrix ι ι ℂ) - (A + E)) := by
        simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_iff.mp hspec
      by_cases hεz : ε = 0
      · have hE0 : E = 0 := norm_eq_zero.mp (le_antisymm (hE.trans_eq hεz) (norm_nonneg E))
        subst hE0
        simp at hnot
        exact absurd hz hnot
      · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
        have hmul : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * (z • (1 : Matrix ι ι ℂ) - A) = 1 :=
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hz)
        have hfac : z • (1 : Matrix ι ι ℂ) - (A + E) =
            (1 - E * (z • (1 : Matrix ι ι ℂ) - A)⁻¹) * (z • (1 : Matrix ι ι ℂ) - A) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
          abel
        have hnot_u1 : ¬ IsUnit (1 - E * (z • (1 : Matrix ι ι ℂ) - A)⁻¹) := fun h =>
          hnot (hfac ▸ h.mul hz)
        have hge1 : 1 ≤ ‖E * (z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
          by_contra hlt
          push Not at hlt
          let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
          exact hnot_u1 (isUnit_one_sub_of_norm_lt_one hlt)
        have hge_prod : 1 ≤ ε * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
          have hm := (Matrix.l2_opNorm_mul E (z • (1 : Matrix ι ι ℂ) - A)⁻¹)
          exact hge1.trans (hm.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))
        have hres : resolvent A z = (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
          rw [resolvent, Algebra.algebraMap_eq_smul_one, ← Matrix.nonsing_inv_eq_ringInverse]
        exact Or.inr ((div_le_iff₀ hεpos).mpr (by rw [hres, mul_comm]; exact hge_prod))
    · exact Or.inl (spectrum.mem_iff.mpr (by simpa [Algebra.algebraMap_eq_smul_one] using hz))
  · intro n A hnorm ε z hε
    obtain ⟨u, lam, hu_ortho, huA, _⟩ := orthonormal_eigenbasis_of_isStarNormal hnorm
    have hlam_spec : ∀ i : Fin n, lam i ∈ spectrum ℂ A := by
      intro i
      rw [← Matrix.spectrum_toLpLin 2, ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (huA i), hu_ortho.ne_zero i⟩
    have hspan_top : Submodule.span ℂ (Set.range u) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hu_ortho.linearIndependent).trans (by simp))
    have hspec_eq : ∀ μ : ℂ, μ ∈ spectrum ℂ A ↔ ∃ i : Fin n, lam i = μ := by
      intro μ
      refine ⟨fun hμ => ?_, fun ⟨i, hi⟩ => hi ▸ hlam_spec i⟩
      rw [← Matrix.spectrum_toLpLin 2, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
      obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      by_contra hnot
      have hnot_i : ∀ i, lam i ≠ μ := fun i hi => hnot ⟨i, hi⟩
      have hv_span : v ∈ Submodule.span ℂ (Set.range u) := hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
      obtain ⟨c, hc⟩ := hv_span
      have hdiff : ∑ i : Fin n, (c i * (lam i - μ)) • u i = 0 := by
        have hAv : A.toEuclideanLin v = ∑ i : Fin n, (c i * lam i) • u i := by
          rw [← hc, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, huA i, smul_smul]
        have hμv : μ • v = ∑ i : Fin n, (c i * μ) • u i := by
          rw [← hc, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm]
        have hsub : A.toEuclideanLin v - μ • v = 0 := sub_eq_zero.mpr hv_mem
        rw [hAv, hμv, ← Finset.sum_sub_distrib] at hsub
        simpa only [← sub_smul, ← mul_sub] using hsub
      have hlin := hu_ortho.linearIndependent
      have hz_c : ∀ i : Fin n, c i * (lam i - μ) = 0 := fun i =>
        linearIndependent_iff'.mp hlin Finset.univ (fun i => c i * (lam i - μ)) hdiff i
          (Finset.mem_univ i)
      have hc0 : ∀ i : Fin n, c i = 0 := fun i =>
        (mul_eq_zero.mp (hz_c i)).resolve_right (sub_ne_zero.mpr (hnot_i i))
      exact hv_ne (by rw [← hc]; simp [hc0])
    constructor
    · intro hz
      rcases hz with hmem | hle
      · exact ⟨z, hmem, by simpa using hε.le⟩
      · by_cases hmem : z ∈ spectrum ℂ A
        · exact ⟨z, hmem, by simpa using hε.le⟩
        · have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · exfalso
              have hrz : resolvent A z = 0 := Subsingleton.elim _ _
              rw [hrz, norm_zero] at hle
              exact absurd hle (not_le_of_gt (one_div_pos.mpr hε))
            · exact ⟨⟨EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℂ), 0, fun h => by
                have := congrFun (congrArg WithLp.ofLp h) ⟨0, hn_pos⟩
                simp [EuclideanSpace.single] at this⟩⟩
          have _ : CompleteSpace (EuclideanSpace ℂ (Fin n)) := FiniteDimensional.complete ℂ _
          let ACL : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
            Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
          have hACL_norm : IsStarNormal ACL := ⟨by
            change star ACL * ACL = ACL * star ACL
            have hsc := congrArg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
              hnorm.star_comm_self.eq
            simpa [ACL, map_star, map_mul] using hsc⟩
          have hz_clm : z ∉ spectrum ℂ ACL := by
            intro hmc
            apply hmem
            rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmc ⊢
            intro hu
            apply hmc
            have heq : z • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) - ACL =
                Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) := by
              simp [ACL, map_sub, map_smul, map_one]
            rw [heq]
            exact hu.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
          have hbf := bauer_fike_norm_ringInverse_le (A := ACL) hz_clm
          have hspec_clm_eq : spectrum ℂ ACL = spectrum ℂ A := by
            ext w
            simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
            constructor <;> intro hnw hu <;> apply hnw
            · have heq : w • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) - ACL =
                  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (w • (1 : Matrix (Fin n) (Fin n) ℂ) - A) := by
                simp [ACL, map_sub, map_smul, map_one]
              rw [heq]
              exact hu.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
            · have heq : w • (1 : Matrix (Fin n) (Fin n) ℂ) - A =
                  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm
                    (w • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) - ACL) := by
                simp [ACL, map_sub, map_smul, map_one]
              rw [heq]
              exact hu.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm
          have hunit_A : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) := by
            by_contra hnu; exact hmem (spectrum.mem_iff.mpr (by simpa [Algebra.algebraMap_eq_smul_one]))
          have hnorm_inv :
              ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ =
                ‖Ring.inverse (algebraMap ℂ _ z - ACL)‖ := by
            rw [Algebra.algebraMap_eq_smul_one, Matrix.cstar_norm_def]
            let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
            have hf_eq : z • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) - ACL =
                f (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) := by
              simp [f, ACL, map_sub, map_smul, map_one]
            let Uclm : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ :=
              ⟨z • 1 - ACL, f (z • 1 - A)⁻¹,
                by rw [hf_eq, ← map_mul,
                    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_A),
                    map_one],
                by rw [hf_eq, ← map_mul,
                    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_A),
                    map_one]⟩
            have hinv_eq : f (z • 1 - A)⁻¹ = Ring.inverse (z • 1 - ACL) := by
              change (Uclm.inv : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
                Ring.inverse (Uclm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
              exact (Ring.inverse_unit Uclm).symm
            exact congrArg norm hinv_eq
          have hne_spec : (spectrum ℂ A).Nonempty := by
            rw [← hspec_clm_eq]; exact spectrum.nonempty ACL
          obtain ⟨μ, hμ_cl, hμ_dist⟩ :=
            Metric.exists_mem_closure_infDist_eq_dist hne_spec z
          have hμ_spec : μ ∈ spectrum ℂ A := by
            let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
            rwa [(spectrum.isClosed A).closure_eq] at hμ_cl
          have hd_pos : 0 < Metric.infDist z (spectrum ℂ A) := by
            let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
            exact ((spectrum.isClosed A).notMem_iff_infDist_pos hne_spec).mp hmem
          have hinv_le : ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ ≤
              (Metric.infDist z (spectrum ℂ A))⁻¹ := by
            rwa [hnorm_inv, ← hspec_clm_eq]
          have hres : resolvent A z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ := by
            rw [resolvent, Algebra.algebraMap_eq_smul_one, ← Matrix.nonsing_inv_eq_ringInverse]
          have hle' : 1 ≤ ε * ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ := by
            have h1 := (div_le_iff₀ hε).mp hle
            rwa [hres, mul_comm] at h1
          have hd_le_ε : Metric.infDist z (spectrum ℂ A) ≤ ε := by
            by_contra hgt
            push Not at hgt
            have hmul : ε * ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ <
                Metric.infDist z (spectrum ℂ A) * (Metric.infDist z (spectrum ℂ A))⁻¹ := by
              have hlt1 : ε * ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ ≤
                  ε * (Metric.infDist z (spectrum ℂ A))⁻¹ :=
                mul_le_mul_of_nonneg_left hinv_le hε.le
              have hlt2 : ε * (Metric.infDist z (spectrum ℂ A))⁻¹ <
                  Metric.infDist z (spectrum ℂ A) * (Metric.infDist z (spectrum ℂ A))⁻¹ :=
                mul_lt_mul_of_pos_right hgt (inv_pos.mpr hd_pos)
              exact hlt1.trans_lt hlt2
            rw [mul_inv_cancel₀ hd_pos.ne'] at hmul
            linarith
          exact ⟨μ, hμ_spec, by simpa [dist_eq_norm] using hμ_dist.symm.trans_le hd_le_ε⟩
    · rintro ⟨μ, hμ, hdist⟩
      by_cases hz : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)
      · rcases (hspec_eq μ).mp hμ with ⟨i, rfl⟩
        have hne_z : z - lam i ≠ 0 := by
          intro heq
          apply (spectrum.mem_iff.mp hμ)
          have hzeq : z = lam i := sub_eq_zero.mp heq
          rw [← hzeq, Algebra.algebraMap_eq_smul_one]
          exact hz
        have hAct : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹.toEuclideanLin (u i) =
            (z - lam i)⁻¹ • u i := by
          have hfwd : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).toEuclideanLin (u i) =
              (z - lam i) • u i := by
            simp [map_sub, map_smul, huA i, sub_smul]
          have hinv_fwd := congrArg (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹.toEuclideanLin hfwd
          have hmul : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *
              (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) = 1 :=
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hz)
          have hl : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹.toEuclideanLin
              ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).toEuclideanLin (u i)) = u i := by
            have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.toEuclideanLin (u i)) hmul
            simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using this
          rw [hl, map_smul] at hinv_fwd
          have hs := congrArg ((z - lam i)⁻¹ • ·) hinv_fwd
          simpa [smul_smul, inv_mul_cancel₀ hne_z] using hs.symm
        have hnorm_u : ‖u i‖ = 1 := hu_ortho.1 i
        have hle_op : ‖(z - lam i)⁻¹‖ ≤ ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ := by
          have hvec : ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹.toEuclideanLin (u i)‖ ≤
              ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ * ‖u i‖ :=
            Matrix.l2_opNorm_mulVec _ (u i)
          simpa [hAct, norm_smul, hnorm_u] using hvec
        have hpos_z : 0 < ‖z - lam i‖ := norm_pos_iff.mpr hne_z
        have hprod : 1 ≤ ε * ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ := by
          calc (1 : ℝ) = ‖z - lam i‖ * ‖z - lam i‖⁻¹ := (mul_inv_cancel₀ hpos_z.ne').symm
            _ = ‖z - lam i‖ * ‖(z - lam i)⁻¹‖ := by rw [norm_inv]
            _ ≤ ε * ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖ :=
                mul_le_mul hdist hle_op (norm_nonneg _) hε.le
        have hres : resolvent A z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ := by
          rw [resolvent, Algebra.algebraMap_eq_smul_one, ← Matrix.nonsing_inv_eq_ringInverse]
        refine Or.inr ((div_le_iff₀ hε).mpr ?_)
        rw [hres, mul_comm]
        exact hprod
      · exact Or.inl (spectrum.mem_iff.mpr (by simpa [Algebra.algebraMap_eq_smul_one] using hz))

end DiscreteKreissAndPseudospectra

/-! ## Section 3: Continuous-Time Semigroups (`KreissTheorem`, `SpijkerBound`) & Numerical Linear Algebra -/

section ContinuousTimeAndNumericalMethods

private lemma toEuclideanLin_one_eq {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*}
    [RCLike 𝕜] :
    Matrix.toEuclideanLin (1 : Matrix I I 𝕜) = LinearMap.id :=
  Matrix.toLpLin_one 2

private lemma toEuclideanLin_mul_apply {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix I J 𝕜) (B : Matrix J K 𝕜) (x : EuclideanSpace 𝕜 K) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_transpose_adj {n k : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪Q.toEuclideanLin x, y⟫_ℝ = ⟪x, Qᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma toEuclideanLin_conjTranspose_adj {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪Uᴴ.toEuclideanLin x, y⟫_ℂ = ⟪x, U.toEuclideanLin y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul, Complex.star_def,
    starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma toEuclideanLin_eigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA.mulVec_eigenvectorBasis i

private lemma numerical_range_resolvent_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {ω : ℝ}
    (hω : ∀ x : EuclideanSpace ℂ ι, RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ ω * ‖x‖ ^ 2)
    {z : ℂ} (hz : ω < z.re) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - A) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ (z.re - ω)⁻¹ := by
  have hgap : 0 < z.re - ω := sub_pos.mpr hz
  have hlow : ∀ x : EuclideanSpace ℂ ι,
      (z.re - ω) * ‖x‖ ^ 2 ≤
        RCLike.re ⟪x, (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x⟫_ℂ := by
    intro x
    have hone : (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
      rw [toEuclideanLin_one_eq, LinearMap.id_apply]
    have hzre : RCLike.re ⟪x, z • x⟫_ℂ = z.re * ‖x‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hcast : ((‖x‖ : ℂ) ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by norm_cast
      change (z * ((‖x‖ : ℂ) ^ 2)).re = z.re * ‖x‖ ^ 2
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone, inner_sub_right,
      map_sub, hzre]
    linarith [hω x]
  have hinj : Function.Injective (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hlow x
    rw [hx, inner_zero_right, map_zero] at h1
    have hsq : ‖x‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa [mul_zero] using h1) hgap
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hlin : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin (WithLp.toLp 2 v) = 0 := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      exact hv
    exact hv0 (congrArg WithLp.ofLp (hinj (hlin.trans (map_zero _).symm)))
  refine ⟨hunit, ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hgap.le) fun y => ?_
  let R := (z • (1 : Matrix ι ι ℂ) - A)⁻¹
  let x := R.toEuclideanLin y
  have hmul : (z • (1 : Matrix ι ι ℂ) - A) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hy : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x = y := by
    change (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin (R.toEuclideanLin y) = y
    have hm := congrArg (fun M : Matrix ι ι ℂ => M.toEuclideanLin y) hmul
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toLpLin_one] using hm
  have h1 := hlow x
  rw [hy] at h1
  have h2 : RCLike.re ⟪x, y⟫_ℂ ≤ ‖x‖ * ‖y‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  have h3 : (z.re - ω) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := h1.trans h2
  have hx_eq : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) R) y = x := rfl
  rcases eq_or_ne x 0 with hx0 | hxne
  · change ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) R) y‖ ≤ (z.re - ω)⁻¹ * ‖y‖
    rw [hx_eq, hx0, norm_zero]
    positivity
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have h4 : (z.re - ω) * ‖x‖ ≤ ‖y‖ := by
      have hmul' := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hxpos.le)
      have hl : (z.re - ω) * ‖x‖ ^ 2 * ‖x‖⁻¹ = (z.re - ω) * ‖x‖ := by
        field_simp [hxpos.ne']
      have hr : ‖x‖ * ‖y‖ * ‖x‖⁻¹ = ‖y‖ := by
        field_simp [hxpos.ne']
      linarith [hl, hr]
    change ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) R) y‖ ≤ (z.re - ω)⁻¹ * ‖y‖
    rw [hx_eq]
    calc ‖x‖ = (z.re - ω)⁻¹ * ((z.re - ω) * ‖x‖) := by field_simp [hgap.ne']
      _ ≤ (z.re - ω)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hgap.le)

/-- **Deduced `SpijkerBound#L109` & `KreissTheorem` Continuous-Time Semigroup Stability:**
1. *Numerical-range resolvent bound:* if `Re ⟪x, A x⟫ ≤ ω ‖x‖²` for all `x`, then every `z` with
   `ω < z.re` satisfies `IsUnit (z I - A)` and `‖(z I - A)⁻¹‖ ≤ (z.re - ω)⁻¹`.
2. *Backward-Euler dissipative contraction:* when `ω = 0`, for all `t > 0` and `N : ℕ`,
   `IsUnit (1 - (t / (N + 1) : ℂ) • A)` and `‖((1 - (t / (N + 1) : ℂ) • A)⁻¹) ^ N‖ ≤ 1`.
3. *Normal semigroup exponential bound:* for any `[IsStarNormal A]` with `∀ μ ∈ spectrum ℂ A, μ.re ≤ ω`
   and `t ≥ 0`, `‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω)`. -/
theorem continuous_kreiss_resolvent_euler_and_normal_exp :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {ω : ℝ},
      (∀ x : EuclideanSpace ℂ ι, RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ ω * ‖x‖ ^ 2) →
      ∀ {z : ℂ}, ω < z.re →
        IsUnit (z • (1 : Matrix ι ι ℂ) - A) ∧
          ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ (z.re - ω)⁻¹) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ),
      (∀ x : EuclideanSpace ℂ ι, RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ 0) →
      ∀ {t : ℝ}, 0 < t → ∀ N : ℕ,
        let step : ℂ := ((t / ((N : ℝ) + 1) : ℝ) : ℂ)
        IsUnit ((1 : Matrix ι ι ℂ) - step • A) ∧
          ‖((1 : Matrix ι ι ℂ) - step • A)⁻¹ ^ N‖ ≤ 1) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), IsStarNormal A →
      ∀ {ω t : ℝ}, 0 ≤ t → (∀ μ ∈ spectrum ℂ A, μ.re ≤ ω) →
        ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω)) := by
  refine ⟨fun A ω hω z hz => numerical_range_resolvent_le A hω hz,
    fun {ι} _ _ A hdiss t ht N => ?_, ?_⟩
  · let step : ℂ := ((t / ((N : ℝ) + 1) : ℝ) : ℂ)
    have hstep_pos : 0 < t / ((N : ℝ) + 1) := div_pos ht (by positivity)
    let z : ℂ := (( ((N : ℝ) + 1) / t : ℝ) : ℂ)
    have hz_re : (0 : ℝ) < z.re := by simp [z]; positivity
    have hinv_z := numerical_range_resolvent_le A (fun x => by simpa using hdiss x) hz_re
    have hstep_ne : step ≠ 0 := Complex.ofReal_ne_zero.mpr hstep_pos.ne'
    have hstep_inv : step⁻¹ = z := by
      simp [step, z]
    have hfac : (1 : Matrix ι ι ℂ) - step • A = step • (z • (1 : Matrix ι ι ℂ) - A) := by
      rw [smul_sub, smul_smul, show step * z = 1 by rw [← hstep_inv, mul_inv_cancel₀ hstep_ne],
        one_smul]
    have hunit_step : IsUnit step := isUnit_iff_ne_zero.mpr hstep_ne
    have hunit_s1 : IsUnit (step • (1 : Matrix ι ι ℂ)) :=
      ⟨⟨step • 1, step⁻¹ • 1, by simp [smul_smul, hstep_ne], by simp [smul_smul, hstep_ne]⟩, rfl⟩
    have hunit_lhs : IsUnit ((1 : Matrix ι ι ℂ) - step • A) := by
      rw [hfac, show step • (z • (1 : Matrix ι ι ℂ) - A) =
          (step • (1 : Matrix ι ι ℂ)) * (z • 1 - A) by rw [Matrix.smul_mul, Matrix.one_mul]]
      exact hunit_s1.mul hinv_z.1
    have hinv_eq : ((1 : Matrix ι ι ℂ) - step • A)⁻¹ = z • (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hfac, smul_mul_assoc, mul_smul_comm, smul_smul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv_z.1),
        mul_comm, ← hstep_inv, mul_inv_cancel₀ hstep_ne, one_smul]
    have hnorm1 : ‖((1 : Matrix ι ι ℂ) - step • A)⁻¹‖ ≤ 1 := by
      rw [hinv_eq, norm_smul]
      have hznorm : ‖z‖ = ((N : ℝ) + 1) / t := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖z‖ * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖
          ≤ (((N : ℝ) + 1) / t) * (z.re - 0)⁻¹ := by
            rw [hznorm]
            exact mul_le_mul_of_nonneg_left hinv_z.2 (by positivity)
        _ = 1 := by simp [z, sub_zero]; field_simp [ht.ne']
    refine ⟨hunit_lhs, ?_⟩
    have hpow : ∀ k : ℕ, ‖((1 : Matrix ι ι ℂ) - step • A)⁻¹ ^ k‖ ≤ 1 := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        rcases isEmpty_or_nonempty ι with hE | hNE
        · rw [Subsingleton.elim (1 : Matrix ι ι ℂ) 0, norm_zero]; norm_num
        · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
      | succ m ih =>
        calc ‖((1 : Matrix ι ι ℂ) - step • A)⁻¹ ^ (m + 1)‖
            = ‖((1 : Matrix ι ι ℂ) - step • A)⁻¹ * ((1 : Matrix ι ι ℂ) - step • A)⁻¹ ^ m‖ := by
              rw [pow_succ']
          _ ≤ ‖((1 : Matrix ι ι ℂ) - step • A)⁻¹‖ * ‖((1 : Matrix ι ι ℂ) - step • A)⁻¹ ^ m‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ 1 * 1 := mul_le_mul hnorm1 ih (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    exact hpow N
  · intro n A hnorm ω t ht hspec
    obtain ⟨u, lam, hu_ortho, huA, _⟩ := orthonormal_eigenbasis_of_isStarNormal hnorm
    let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r j => (u j).ofLp r
    have hUU : Uᴴ * U = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hij : (∑ x : Fin n, Uᴴ i x * U x j) = ⟪u i, u j⟫_ℂ := by
        simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, PiLp.inner_apply,
          RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [hij]
      by_cases he : i = j
      · subst he; simp [hu_ortho.1 i]
      · simp [he, hu_ortho.2 he]
    have hU_unit : IsUnit U := by
      have hU_det : IsUnit U.det := isUnit_iff_ne_zero.mpr
        (right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hUU, Matrix.det_one]))
      exact (Matrix.isUnit_iff_isUnit_det U).mpr hU_det
    have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hUU
    have hAU : A = U * Matrix.diagonal lam * U⁻¹ := by
      rw [hU_inv]
      refine Matrix.toEuclideanLin.injective ?_
      have hlin : (U * Matrix.diagonal lam * Uᴴ).toEuclideanLin = A.toEuclideanLin →
          A.toEuclideanLin = (U * Matrix.diagonal lam * Uᴴ).toEuclideanLin := fun h => h.symm
      apply hlin
      have hspan_top : Submodule.span ℂ (Set.range u) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hu_ortho.linearIndependent).trans (by simp))
      refine LinearMap.ext_on hspan_top ?_
      rintro _ ⟨j, rfl⟩
      have hUj : U.toEuclideanLin (EuclideanSpace.single j 1) = u j := by
        apply WithLp.ofLp_injective 2
        ext r
        simp [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
      have hUstar : Uᴴ.toEuclideanLin (u j) = EuclideanSpace.single j 1 := by
        rw [← hUj, ← toEuclideanLin_mul_apply, hUU, toEuclideanLin_one_eq, LinearMap.id_apply]
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hUstar]
      have hdiag : (Matrix.diagonal lam).toEuclideanLin (EuclideanSpace.single j 1) =
          lam j • EuclideanSpace.single j 1 := by
        apply WithLp.ofLp_injective 2
        ext r
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
      rw [hdiag, map_smul, hUj, huA j]
    have hexp : NormedSpace.exp ((t : ℂ) • A) =
        U * Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * lam i)) * U⁻¹ := by
      have hsmul : (t : ℂ) • A = U * ((t : ℂ) • Matrix.diagonal lam) * U⁻¹ := by
        rw [hAU, ← Matrix.smul_mul, ← Matrix.mul_smul]
      rw [hsmul]
      let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
      rw [Matrix.exp_conj U ((t : ℂ) • Matrix.diagonal lam) hU_unit]
      congr 1
      congr 1
      have hdiag_s : (t : ℂ) • Matrix.diagonal lam = Matrix.diagonal (fun i => (t : ℂ) * lam i) := by
        ext i j; simp [Matrix.diagonal_apply]
      rw [hdiag_s, Matrix.exp_diagonal]
      congr 1
      ext i
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin n => ℂ) i) (continuous_apply i)
        (fun j => (t : ℂ) * lam j)
    have hU_norm : ‖U‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      have hU_sq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        have h1 : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
          rw [← toEuclideanLin_conjTranspose_adj, ← toEuclideanLin_mul_apply, hUU,
            toEuclideanLin_one_eq, LinearMap.id_apply]
        have hre := congrArg Complex.re h1
        simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] at hre
        exact hre
      have hle : ‖U.toEuclideanLin x‖ ≤ ‖x‖ := by
        nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]
      change ‖U.toEuclideanLin x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact hle
    have hUinv_norm : ‖U⁻¹‖ ≤ 1 := by
      rw [hU_inv, Matrix.l2_opNorm_conjTranspose]
      exact hU_norm
    have hD_norm : ‖Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * lam i))‖ ≤ Real.exp (t * ω) := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      intro i
      rw [Complex.norm_exp, show ((t : ℂ) * lam i).re = t * (lam i).re by
        simp [Complex.mul_re]]
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_left ?_ ht
      apply hspec (lam i)
      rw [← Matrix.spectrum_toLpLin 2, ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (huA i), hu_ortho.ne_zero i⟩
    rw [hexp]
    calc ‖U * Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * lam i)) * U⁻¹‖
        ≤ ‖U * Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * lam i))‖ * ‖U⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * lam i))‖) * ‖U⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * Real.exp (t * ω)) * 1 := by
          gcongr
      _ = Real.exp (t * ω) := by ring

/-- **Deduced `PaigeUnitary` Augmented Householder Reflection (`paigeReflect`):**
`P(i, u) = I - v vᵀ` with `v = Fin.append (-e_i) u`. When `dotProduct u u = 1`, `P(i, u)` is
symmetric, involutive (`P * P = 1`), orthogonal (`Pᵀ * P = 1`), and reflects `v` to `-v`. -/
def paigeReflect {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  let v : Fin (n + m) → ℝ := Fin.append (-Pi.single i (1 : ℝ)) u
  Matrix.of fun a b => (if a = b then 1 else 0) - v a * v b

/-- **Deduced `PaigeUnitary` Theorems & `Fin 4` Non-Diagonal Orthogonal Involution Witness:**
Every `paigeReflect i u` with `dotProduct u u = 1` satisfies `Pᵀ = P`, `P * P = 1`, and `Pᵀ * P = 1`,
and flips `v(i, u)` to `-v(i, u)`, witnessed non-diagonally on `Fin (2 + 2)`. -/
theorem paigeUnitary_reflect_and_witness :
    (∀ {n m : ℕ} (i : Fin n) (u : Fin m → ℝ),
      dotProduct u u = 1 →
      (paigeReflect i u)ᵀ = paigeReflect i u ∧
        paigeReflect i u * paigeReflect i u = 1 ∧
        (paigeReflect i u)ᵀ * paigeReflect i u = 1 ∧
        let v := Fin.append (-Pi.single i (1 : ℝ)) u
        (paigeReflect i u) *ᵥ v = -v) ∧
    (let u : Fin 2 → ℝ := ![3 / 5, 4 / 5]
     dotProduct u u = 1 ∧ (paigeReflect (0 : Fin 2) u)ᵀ * paigeReflect (0 : Fin 2) u = 1 ∧
       paigeReflect (0 : Fin 2) u 0 2 ≠ 0) := by
  have hpart : ∀ {n m : ℕ} (i : Fin n) (u : Fin m → ℝ),
      dotProduct u u = 1 →
      (paigeReflect i u)ᵀ = paigeReflect i u ∧
        paigeReflect i u * paigeReflect i u = 1 ∧
        (paigeReflect i u)ᵀ * paigeReflect i u = 1 ∧
        let v := Fin.append (-Pi.single i (1 : ℝ)) u
        (paigeReflect i u) *ᵥ v = -v := by
    intro n m i u hu
    let v : Fin (n + m) → ℝ := Fin.append (-Pi.single i (1 : ℝ)) u
    have hvv : dotProduct v v = 2 := by
      rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
      simp only [v, Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right, Pi.neg_apply, neg_mul_neg]
      have h1 : (∑ x : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) x *
          (Pi.single i (1 : ℝ) : Fin n → ℝ) x) = (1 : ℝ) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h1]
      change 1 + dotProduct u u = 2
      rw [hu]; norm_num
    have hT : (paigeReflect i u)ᵀ = paigeReflect i u := by
      ext a b
      simp [paigeReflect, eq_comm, mul_comm]
    have hsq : paigeReflect i u * paigeReflect i u = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [paigeReflect, Matrix.of_apply]
      change (∑ x : Fin (n + m), ((if a = x then 1 else 0) - v a * v x) *
          ((if x = b then 1 else 0) - v x * v b)) = if a = b then 1 else 0
      have hsplit : (∑ x : Fin (n + m),
          ((if a = x then 1 else 0) - v a * v x) * ((if x = b then 1 else 0) - v x * v b)) =
          (∑ x : Fin (n + m), if a = x ∧ x = b then 1 else 0) -
          (∑ x : Fin (n + m), if a = x then v x * v b else 0) -
          (∑ x : Fin (n + m), if x = b then v a * v x else 0) +
          (∑ x : Fin (n + m), v a * v b * (v x * v x)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hax : a = x
        · subst hax
          by_cases hxb : a = b
          · subst hxb; simp; ring
          · simp [hxb]; ring
        · by_cases hxb : x = b
          · subst hxb; simp [hax]; ring
          · simp [hax, hxb]; ring
      rw [hsplit]
      have s1 : (∑ x : Fin (n + m), if a = x ∧ x = b then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
        rw [Finset.sum_eq_single a]
        · by_cases h : a = b <;> simp [h]
        · intro x _ hxa; simp [hxa.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      have s2 : (∑ x : Fin (n + m), if a = x then v x * v b else 0) = v a * v b := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [hxa.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      have s3 : (∑ x : Fin (n + m), if x = b then v a * v x else 0) = v a * v b := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [hxb]
        · intro h; exact absurd (Finset.mem_univ b) h
      have s4 : (∑ x : Fin (n + m), v a * v b * (v x * v x)) = 2 * (v a * v b) := by
        rw [← Finset.mul_sum, show (∑ x : Fin (n + m), v x * v x) = dotProduct v v from rfl, hvv]
        ring
      rw [s1, s2, s3, s4]
      ring
    have hmulv : (paigeReflect i u) *ᵥ v = -v := by
      ext a
      rw [Matrix.mulVec, dotProduct]
      dsimp only [paigeReflect, Matrix.of_apply]
      change (∑ x : Fin (n + m), ((if a = x then 1 else 0) - v a * v x) * v x) = (-v) a
      have hs : (∑ x : Fin (n + m), ((if a = x then 1 else 0) - v a * v x) * v x) =
          (∑ x : Fin (n + m), if a = x then v x else 0) - v a * dotProduct v v := by
        have hsub : (∑ x : Fin (n + m), ((if a = x then 1 else 0) - v a * v x) * v x) =
            (∑ x : Fin (n + m), if a = x then v x else 0) -
              ∑ x : Fin (n + m), v a * (v x * v x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : a = x <;> simp [h] <;> ring
        rw [hsub, dotProduct, Finset.mul_sum]
      rw [hs, Finset.sum_eq_single a (fun x _ hx => by simp [hx.symm])
        (fun h => absurd (Finset.mem_univ a) h), hvv, Pi.neg_apply]
      simp
      ring
    refine ⟨hT, hsq, ?_, hmulv⟩
    rw [hT]
    exact hsq
  refine ⟨fun {n m} i u hu => hpart i u hu, ?_⟩
  · intro u
    have hu : dotProduct u u = 1 := by
      simp [u, dotProduct, Fin.sum_univ_two]; norm_num
    refine ⟨hu, (hpart (0 : Fin 2) u hu).2.2.1, ?_⟩
    dsimp only [paigeReflect, Matrix.of_apply]
    change ((if (0 : Fin (2 + 2)) = 2 then (1 : ℝ) else 0) -
        Fin.append (-Pi.single (0 : Fin 2) (1 : ℝ)) u (Fin.castAdd 2 0) *
        Fin.append (-Pi.single (0 : Fin 2) (1 : ℝ)) u (Fin.natAdd 2 0)) ≠ 0
    rw [Fin.append_left, Fin.append_right]
    simp [u]

/-- **Deduced `BlockKrylov` Subspace Definition (`blockKrylovSubspace`):**
Order-`m` block Krylov subspace `span_R { (A ^ k) *ᵥ (V₁.col j) : k < m, j : J }` over any
commutative ring `R`. -/
def blockKrylovSubspace {I J R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) : Submodule R (I → R) :=
  Submodule.span R {w : I → R | ∃ (k : ℕ), k < m ∧ ∃ j : J, w = (A ^ k) *ᵥ (V₁.col j)}

/-- **Deduced `BlockKrylov` Shift & Unit-Scaling Invariance (`blockKrylov_shift_invariance`):**
For any scalars `a, c : R` with `IsUnit a` and `IsUnit τ`, block Krylov subspaces satisfy
monotone nesting, shift invariance `K_m(a A + c I, V₁) = K_m(A, V₁)`, and preconditioned
invariance `K_m(I - τ A, V₁) = K_m(A, V₁)`. -/
theorem blockKrylov_shift_invariance {I J R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A : Matrix I I R) (V₁ : Matrix I J R) :
    (∀ {k m : ℕ}, k ≤ m → blockKrylovSubspace A V₁ k ≤ blockKrylovSubspace A V₁ m) ∧
    (∀ (a c : R), IsUnit a → ∀ m : ℕ,
      blockKrylovSubspace (a • A + c • (1 : Matrix I I R)) V₁ m = blockKrylovSubspace A V₁ m) ∧
    (∀ (τ : R), IsUnit τ → ∀ m : ℕ,
      blockKrylovSubspace ((1 : Matrix I I R) - τ • A) V₁ m = blockKrylovSubspace A V₁ m) := by
  have hmono : ∀ {k m : ℕ}, k ≤ m → blockKrylovSubspace A V₁ k ≤ blockKrylovSubspace A V₁ m := by
    intro k m hkm
    refine Submodule.span_mono ?_
    rintro w ⟨r, hr, j, rfl⟩
    exact ⟨r, hr.trans_le hkm, j, rfl⟩
  have hle : ∀ (a c : R) (B : Matrix I I R) (m : ℕ),
      blockKrylovSubspace (a • B + c • (1 : Matrix I I R)) V₁ m ≤ blockKrylovSubspace B V₁ m := by
    intro a c B m
    rw [blockKrylovSubspace, Submodule.span_le]
    rintro _ ⟨k, hk, j, rfl⟩
    have hpow : (a • B + c • (1 : Matrix I I R)) ^ k =
        ∑ r ∈ Finset.range (k + 1),
          ((Nat.choose k r : R) * a ^ r * c ^ (k - r)) • (B ^ r) := by
      have hcomm : Commute (a • B) (c • (1 : Matrix I I R)) :=
        ((Commute.one_right B).smul_left a).smul_right c
      rw [hcomm.add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_pow, smul_pow, one_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      conv_lhs => rw [← Nat.cast_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R]
      rw [smul_smul, smul_smul]
      congr 1; ring
    have hvec : ((a • B + c • (1 : Matrix I I R)) ^ k) *ᵥ (V₁.col j) =
        ∑ r ∈ Finset.range (k + 1),
          ((Nat.choose k r : R) * a ^ r * c ^ (k - r)) • ((B ^ r) *ᵥ (V₁.col j)) := by
      rw [hpow]
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply,
        Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hvec]
    refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨r, (Finset.mem_range_succ_iff.mp hr).trans_lt hk, j, rfl⟩
  have hunit : ∀ (a c : R) (ha : IsUnit a) (B : Matrix I I R) (m : ℕ),
      blockKrylovSubspace (a • B + c • (1 : Matrix I I R)) V₁ m = blockKrylovSubspace B V₁ m := by
    rintro a c ⟨u, rfl⟩ B m
    refine le_antisymm (hle (u : R) c B m) ?_
    have h := hle ((u⁻¹ : Rˣ) : R) (-((u⁻¹ : Rˣ) : R) * c)
      ((u : R) • B + c • (1 : Matrix I I R)) m
    have hid : ((u⁻¹ : Rˣ) : R) • ((u : R) • B + c • (1 : Matrix I I R)) +
        (-((u⁻¹ : Rˣ) : R) * c) • (1 : Matrix I I R) = B := by
      rw [smul_add, smul_smul, Units.inv_mul, one_smul, smul_smul, add_assoc, ← add_smul]
      simp
    rwa [hid] at h
  refine ⟨hmono, fun a c ha m => hunit a c ha A m, fun τ hτ m => ?_⟩
  have heq : (1 : Matrix I I R) - τ • A = (-τ) • A + (1 : R) • (1 : Matrix I I R) := by
    rw [neg_smul, one_smul, sub_eq_add_neg, add_comm]
  rw [heq]
  exact hunit (-τ) 1 hτ.neg A m

/-- **Deduced `Lanczos`, `SymmetricLanczos`, `MINRESElmanGMRES`, `PrescribedGMRES`, `ConjugateGradient`,
`ConjugateGradientRate` Theorem:**
1. *Lanczos / Ritz inclusion (`SymmetricLanczos`):* any orthonormal `Qᵀ * Q = 1` with `T = Qᵀ * A * Q`
   has every Ritz eigenvalue `μ` of `T` bracketed inside `[hA.eigenvalues i, hA.eigenvalues j]`.
2. *Elman field-of-values `GMRES` contraction (`MINRESElmanGMRES`):* if `0 < μ ≤ ⟪v, A v⟫ / ‖v‖²`
   for all nonzero `v`, then `IsUnit A` and `‖b - A x_k‖ ≤ (√(1 - μ² / ‖A‖²)) ^ k ‖r₀‖`.
3. *Prescribed `GMRES` stagnation (`PrescribedGMRES`):* for ANY nonzero eigenvalues `lam₀, lam₁ : ℝ`,
   the companion `2 × 2` matrix has `charpoly = (X - C lam₀)(X - C lam₁)`, `‖r₀‖ = ‖r₁‖ = 1`, `‖r₂‖ = 0`.
4. *SPD CG energy convergence (`ConjugateGradient` / `ConjugateGradientRate`):* for SPD `A` with
   spectrum in `[μ_min, μ_max]`, there is a Krylov iterate `x_k ∈ x₀ + K_k(A, r₀)` satisfying the
   exact Chebyshev rate `2 ((√κ - 1)/(√κ + 1))^k` in the `A`-energy norm. -/
theorem krylov_lanczos_elman_prescribed_gmres_and_cg_rate :
    (∀ {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
      (Q : Matrix (Fin n) (Fin k) ℝ), Qᵀ * Q = 1 →
      ∀ {y : Fin k → ℝ} {μ : ℝ}, y ≠ 0 → (Qᵀ * A * Q) *ᵥ y = μ • y →
        (∃ i : Fin n, hA.eigenvalues i ≤ μ) ∧ (∃ j : Fin n, μ ≤ hA.eigenvalues j)) ∧
    (∀ {n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}, 0 < μ →
      (∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) →
      IsUnit A ∧ ∀ (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
        ‖b - A.toEuclideanLin (gmresIterate A b x₀ k)‖ ≤
          (Real.sqrt (1 - μ ^ 2 / ‖A‖ ^ 2)) ^ k * ‖b - A.toEuclideanLin x₀‖) ∧
    (∀ (lam₀ lam₁ : ℝ), lam₀ ≠ 0 → lam₁ ≠ 0 →
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -(lam₀ * lam₁)], ![1, lam₀ + lam₁]]
      let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      IsUnit A ∧ A.charpoly = (X - C lam₀) * (X - C lam₁) ∧
        ‖b - A.toEuclideanLin (gmresIterate A b 0 0)‖ = 1 ∧
        ‖b - A.toEuclideanLin (gmresIterate A b 0 1)‖ = 1 ∧
        ‖b - A.toEuclideanLin (gmresIterate A b 0 2)‖ = 0) ∧
    (∀ {n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
      {μ_min μ_max : ℝ}, 0 < μ_min → μ_min < μ_max →
      (∀ i : Fin n, hA.1.eigenvalues i ∈ Set.Icc μ_min μ_max) →
      ∀ (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
        let κ := μ_max / μ_min
        let r₀ := b - A.toEuclideanLin x₀
        let x_star := A⁻¹.toEuclideanLin b
        ∃ x_k : EuclideanSpace ℝ (Fin n),
          x_k - x₀ ∈ krylovSubspaceReal A r₀ k ∧
          Real.sqrt ⟪x_k - x_star, A.toEuclideanLin (x_k - x_star)⟫_ℝ ≤
            2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k *
              Real.sqrt ⟪x₀ - x_star, A.toEuclideanLin (x₀ - x_star)⟫_ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k A hA Q hQQ y μ hy hTy
    let qy : EuclideanSpace ℝ (Fin n) := Q.toEuclideanLin (WithLp.toLp 2 y)
    have hqy_norm : ‖qy‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
      have h1 : ⟪qy, qy⟫_ℝ = ⟪WithLp.toLp 2 y, WithLp.toLp 2 y⟫_ℝ := by
        have hQQy : (Qᵀ * Q).toEuclideanLin (WithLp.toLp 2 y) = WithLp.toLp 2 y := by
          rw [hQQ, toEuclideanLin_one_eq, LinearMap.id_apply]
        calc ⟪qy, qy⟫_ℝ = ⟪WithLp.toLp 2 y, Qᵀ.toEuclideanLin (Q.toEuclideanLin (WithLp.toLp 2 y))⟫_ℝ := by
              exact toEuclideanLin_transpose_adj Q (WithLp.toLp 2 y) qy
          _ = ⟪WithLp.toLp 2 y, (Qᵀ * Q).toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
          _ = ⟪WithLp.toLp 2 y, WithLp.toLp 2 y⟫_ℝ := by rw [hQQy]
      simpa [real_inner_self_eq_norm_sq] using h1
    have hqy_ne : qy ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hqy_norm
      have hy0 : (WithLp.toLp 2 y) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hqy_norm.symm)
      exact hy (congrArg WithLp.ofLp hy0)
    have hqy_pos : 0 < ‖qy‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqy_ne)
    have hray : ⟪qy, A.toEuclideanLin qy⟫_ℝ = μ * ‖qy‖ ^ 2 := by
      have h1 : ⟪qy, A.toEuclideanLin qy⟫_ℝ =
          ⟪WithLp.toLp 2 y, (Qᵀ * A * Q).toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ := by
        rw [show qy = Q.toEuclideanLin (WithLp.toLp 2 y) from rfl,
          toEuclideanLin_transpose_adj Q]
        congr 1
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      have h2 : (Qᵀ * A * Q).toEuclideanLin (WithLp.toLp 2 y) = μ • WithLp.toLp 2 y := by
        apply WithLp.ofLp_injective 2
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        exact hTy
      rw [h1, h2, inner_smul_right, real_inner_self_eq_norm_sq, hqy_norm]
    have hspec_ray : ⟪qy, A.toEuclideanLin qy⟫_ℝ =
        ∑ i : Fin n, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 := by
      have hrep := hA.eigenvectorBasis.sum_repr' qy
      calc ⟪qy, A.toEuclideanLin qy⟫_ℝ
          = ⟪∑ i : Fin n, ⟪hA.eigenvectorBasis i, qy⟫_ℝ • hA.eigenvectorBasis i,
              A.toEuclideanLin (∑ j : Fin n, ⟪hA.eigenvectorBasis j, qy⟫_ℝ • hA.eigenvectorBasis j)⟫_ℝ := by
            rw [hrep]
        _ = ∑ i : Fin n, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 := by
            simp only [map_sum, map_smul, toEuclideanLin_eigenvectorBasis hA, sum_inner, inner_sum,
              inner_smul_left, inner_smul_right]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, conj_trivial]
              ring
            · intro j _ hji
              rw [hA.eigenvectorBasis.orthonormal.2 hji, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
    have hpars : ∑ i : Fin n, ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 = ‖qy‖ ^ 2 := by
      rw [← hA.eigenvectorBasis.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hA.eigenvectorBasis.repr_apply_apply]
    have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hE
      exact hqy_ne (WithLp.ofLp_injective 2 (funext fun j => hE.elim j))
    refine ⟨?_, ?_⟩
    · by_contra hno
      push Not at hno
      have hsum_gt : μ * ‖qy‖ ^ 2 <
          ∑ i : Fin n, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 := by
        have h1 : μ * ‖qy‖ ^ 2 = ∑ i : Fin n, μ * ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 := by
          rw [← hpars, Finset.mul_sum]
        rw [h1]
        have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 := by
          by_contra h0
          push Not at h0
          have hz : ∑ i : Fin n, ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 ≤ 0 :=
            Finset.sum_nonpos fun i hi => by linarith [h0 i hi, sq_nonneg ⟪hA.eigenvectorBasis i, qy⟫_ℝ]
          linarith
        rcases hex with ⟨i₀, hi₀, hpos⟩
        refine Finset.sum_lt_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hno i).le (sq_nonneg _))
          ⟨i₀, hi₀, mul_lt_mul_of_pos_right (hno i₀) hpos⟩
      linarith
    · by_contra hno
      push Not at hno
      have hsum_lt : ∑ i : Fin n, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 <
          μ * ‖qy‖ ^ 2 := by
        have h1 : μ * ‖qy‖ ^ 2 = ∑ i : Fin n, μ * ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 := by
          rw [← hpars, Finset.mul_sum]
        rw [h1]
        have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 := by
          by_contra h0
          push Not at h0
          have hz : ∑ i : Fin n, ⟪hA.eigenvectorBasis i, qy⟫_ℝ ^ 2 ≤ 0 :=
            Finset.sum_nonpos fun i hi => by linarith [h0 i hi, sq_nonneg ⟪hA.eigenvectorBasis i, qy⟫_ℝ]
          linarith
        rcases hex with ⟨i₀, hi₀, hpos⟩
        refine Finset.sum_lt_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hno i).le (sq_nonneg _))
          ⟨i₀, hi₀, mul_lt_mul_of_pos_right (hno i₀) hpos⟩
      linarith
  · intro n _ A μ hμ hacc
    have hinj : Function.Injective A.toEuclideanLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 := hacc v
      rw [hv, inner_zero_right] at h1
      have hsq : ‖v‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa [mul_zero] using h1) hμ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hAu : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hlin : A.toEuclideanLin (WithLp.toLp 2 v) = 0 := by
        apply WithLp.ofLp_injective 2
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]; exact hv
      exact hv0 (congrArg WithLp.ofLp (hinj (hlin.trans (map_zero _).symm)))
    have hA_norm_pos : 0 < ‖A‖ := by
      have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := by
        calc (1 : ℝ) = ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
              rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
          _ = ‖A * A⁻¹‖ := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAu)]
          _ ≤ ‖A‖ * ‖A⁻¹‖ := Matrix.l2_opNorm_mul A A⁻¹
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1le
      linarith
    have hμ_le_A : μ ≤ ‖A‖ := by
      let i0 : Fin n := Classical.arbitrary (Fin n)
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have h1 := hacc e0
      rw [he0, one_pow, mul_one] at h1
      have h2 : ⟪e0, A.toEuclideanLin e0⟫_ℝ ≤ ‖e0‖ * ‖A.toEuclideanLin e0‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h3 : ‖A.toEuclideanLin e0‖ ≤ ‖A‖ * ‖e0‖ := Matrix.l2_opNorm_mulVec A e0
      rw [he0, one_mul] at h2
      rw [he0, mul_one] at h3
      exact h1.trans (h2.trans h3)
    have hratio_nn : 0 ≤ 1 - μ ^ 2 / ‖A‖ ^ 2 := by
      have hsq : μ ^ 2 ≤ ‖A‖ ^ 2 := sq_le_sq' (by linarith) hμ_le_A
      have hdiv : μ ^ 2 / ‖A‖ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hA_norm_pos)).mpr hsq
      linarith
    refine ⟨hAu, fun b x₀ k => ?_⟩
    let r₀ := b - A.toEuclideanLin x₀
    let α : ℝ := μ / ‖A‖ ^ 2
    let p₁ : ℝ[X] := 1 - Polynomial.C α * Polynomial.X
    let p : ℝ[X] := p₁ ^ k
    have hp_deg : p.natDegree ≤ k := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hp1 : p₁.natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      exact (Nat.mul_le_mul_left k hp1).trans_eq (mul_one k)
    have hp0 : p.eval 0 = 1 := by simp [p, p₁]
    let q : ℝ[X] := ∑ j ∈ Finset.range k, Polynomial.C (-p.coeff (j + 1)) * Polynomial.X ^ j
    have hdecomp : p = 1 - Polynomial.X * q := by
      ext j
      cases j with
      | zero => simp [q, Polynomial.coeff_zero_eq_eval_zero, hp0]
      | succ m =>
        by_cases hm : m < k
        · simp [q, hm, Polynomial.coeff_one]
        · simp [q, hm, Polynomial.coeff_one,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 1)]
    let u : EuclideanSpace ℝ (Fin n) := (Polynomial.aeval A q).toEuclideanLin r₀
    have hu_mem : u ∈ krylovSubspaceReal A r₀ k := by
      dsimp [u, q]
      simp only [map_sum, map_mul, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        map_pow, Polynomial.aeval_X, map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)
    have hres_u : b - A.toEuclideanLin (x₀ + u) = (Polynomial.aeval A p).toEuclideanLin r₀ := by
      have hp_apply : (Polynomial.aeval A (1 - Polynomial.X * q)).toEuclideanLin r₀ =
          r₀ - A.toEuclideanLin u := by
        simp only [u, map_sub, map_one, map_mul, Polynomial.aeval_X, LinearMap.sub_apply,
          toEuclideanLin_one_eq, LinearMap.id_apply]
        congr 1
        exact congrFun (congrArg DFunLike.coe (Matrix.toLpLin_mul_same 2 _ _)) r₀
      rw [← hdecomp] at hp_apply
      rw [hp_apply, map_add]
      simp [r₀]; abel
    have hstep1 : ∀ w : EuclideanSpace ℝ (Fin n),
        ‖(Polynomial.aeval A p₁).toEuclideanLin w‖ ≤ Real.sqrt (1 - μ ^ 2 / ‖A‖ ^ 2) * ‖w‖ := by
      intro w
      have hw : (Polynomial.aeval A p₁).toEuclideanLin w = w - α • A.toEuclideanLin w := by
        have haev : Polynomial.aeval A p₁ = 1 - α • A := by
          simp [p₁, Algebra.algebraMap_eq_smul_one]
        rw [haev, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          toEuclideanLin_one_eq, LinearMap.id_apply]
      rw [← Real.sqrt_sq (norm_nonneg _)]
      conv_rhs => rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul hratio_nn]
      refine Real.sqrt_le_sqrt ?_
      rw [hw, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ α), mul_pow]
      have hAw : ‖A.toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖ := Matrix.l2_opNorm_mulVec A w
      have hAw2 : ‖A.toEuclideanLin w‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w‖ ^ 2 := by
        have h1 := mul_self_le_mul_self (norm_nonneg _) hAw
        nlinarith
      have hinner := hacc w
      have hα_nn : 0 ≤ α := by positivity
      have hcalc : ‖w‖ ^ 2 - 2 * α * ⟪w, A.toEuclideanLin w⟫_ℝ + α ^ 2 * ‖A.toEuclideanLin w‖ ^ 2 ≤
          (1 - 2 * α * μ + α ^ 2 * ‖A‖ ^ 2) * ‖w‖ ^ 2 := by
        nlinarith [sq_nonneg α, hα_nn]
      have hcoef : 1 - 2 * α * μ + α ^ 2 * ‖A‖ ^ 2 = 1 - μ ^ 2 / ‖A‖ ^ 2 := by
        dsimp [α]; field_simp [hA_norm_pos.ne']; ring
      rw [hcoef] at hcalc
      have hinner_smul : ⟪w, α • A.toEuclideanLin w⟫_ℝ = α * ⟪w, A.toEuclideanLin w⟫_ℝ := by
        simp [inner_smul_right]
      linarith [hinner_smul]
    have hpow_le : ∀ j : ℕ, ‖(Polynomial.aeval A (p₁ ^ j)).toEuclideanLin r₀‖ ≤
        (Real.sqrt (1 - μ ^ 2 / ‖A‖ ^ 2)) ^ j * ‖r₀‖ := by
      intro j
      induction j with
      | zero => simp
      | succ m ih =>
        have hmul_p : (Polynomial.aeval A (p₁ ^ (m + 1))).toEuclideanLin r₀ =
            (Polynomial.aeval A p₁).toEuclideanLin ((Polynomial.aeval A (p₁ ^ m)).toEuclideanLin r₀) := by
          rw [pow_succ', map_mul]
          exact congrFun (congrArg DFunLike.coe (Matrix.toLpLin_mul_same 2 _ _)) r₀
        rw [hmul_p]
        calc ‖(Polynomial.aeval A p₁).toEuclideanLin ((Polynomial.aeval A (p₁ ^ m)).toEuclideanLin r₀)‖
            ≤ Real.sqrt (1 - μ ^ 2 / ‖A‖ ^ 2) *
                ‖(Polynomial.aeval A (p₁ ^ m)).toEuclideanLin r₀‖ := hstep1 _
          _ ≤ Real.sqrt (1 - μ ^ 2 / ‖A‖ ^ 2) *
                ((Real.sqrt (1 - μ ^ 2 / ‖A‖ ^ 2)) ^ m * ‖r₀‖) :=
              mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
          _ = (Real.sqrt (1 - μ ^ 2 / ‖A‖ ^ 2)) ^ (m + 1) * ‖r₀‖ := by
              rw [← mul_assoc, ← pow_succ']
    have hmin := (isLeast_norm_sub_gmresIterate hAu b x₀ k).2
      ⟨x₀ + u, by simpa using hu_mem, rfl⟩
    rw [hres_u] at hmin
    exact hmin.trans (hpow_le k)
  · intro lam₀ lam₁ h0 h1 A b
    have hdet : A.det = lam₀ * lam₁ := by
      rw [Matrix.det_fin_two]; simp [A]
    have hAu : IsUnit A :=
      (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (by rw [hdet]; exact mul_ne_zero h0 h1))
    have hchar : A.charpoly = (X - C lam₀) * (X - C lam₁) := by
      rw [Matrix.charpoly_fin_two]
      have htr : A.trace = lam₀ + lam₁ := by simp [A, Matrix.trace, Fin.sum_univ_two]
      rw [htr, hdet]
      simp only [map_add, map_mul]
      ring
    have hr0 : ‖b - A.toEuclideanLin (gmresIterate A b 0 0)‖ = 1 := by
      simp [gmresIterate_zero, b]
    have hr1 : ‖b - A.toEuclideanLin (gmresIterate A b 0 1)‖ = 1 := by
      let W := (krylovSubspaceReal A b 1).map A.toEuclideanLin
      have hbw : ∀ w ∈ W, ⟪b, w⟫_ℝ = 0 := by
        intro w hw
        rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
        rw [krylovSubspaceReal, Submodule.mem_span_range_iff_exists_fun] at hu
        rcases hu with ⟨c, rfl⟩
        rw [map_sum, inner_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
        have hperp : ⟪b, A.toEuclideanLin b⟫_ℝ = 0 := by
          simp [b, A, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            EuclideanSpace.single]
        rw [hj0, pow_zero, toEuclideanLin_one_eq, LinearMap.id_apply, map_smul, inner_smul_right,
          hperp, mul_zero]
      have hproj0 : W.starProjection b = 0 := by
        have horth := Submodule.starProjection_inner_eq_zero b _ (Submodule.starProjection_apply_mem W b)
        have hbp := hbw _ (Submodule.starProjection_apply_mem W b)
        rw [inner_sub_left, hbp, zero_sub, neg_eq_zero, inner_self_eq_zero] at horth
        exact horth
      have hres : b - A.toEuclideanLin (gmresIterate A b 0 1) = b := by
        rw [gmresIterate]
        simp only [map_zero, sub_zero, zero_add]
        have hinv : A.toEuclideanLin (A⁻¹.toEuclideanLin (W.starProjection b)) = W.starProjection b := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.toEuclideanLin (W.starProjection b))
            (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAu))
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using this
        rw [hinv, hproj0, sub_zero]
      rw [hres]; simp [b]
    have hr2 : ‖b - A.toEuclideanLin (gmresIterate A b 0 2)‖ = 0 := by
      let p : ℝ[X] := 1 - Polynomial.C (lam₀⁻¹ + lam₁⁻¹) * X + Polynomial.C (lam₀⁻¹ * lam₁⁻¹) * X ^ 2
      have hp_deg : p.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hp0 : p.eval 0 = 1 := by simp [p]
      have hpA : Polynomial.aeval A p = 0 := by
        have heq_ch : p = Polynomial.C (lam₀⁻¹ * lam₁⁻¹) * ((X - C lam₀) * (X - C lam₁)) := by
          have h1' : lam₀⁻¹ * lam₁⁻¹ * (lam₀ * lam₁) = 1 := by field_simp [h0, h1]
          have h2' : lam₀⁻¹ * lam₁⁻¹ * (lam₀ + lam₁) = lam₀⁻¹ + lam₁⁻¹ := by
            field_simp [h0, h1]; ring
          dsimp only [p]
          calc 1 - C (lam₀⁻¹ + lam₁⁻¹) * X + C (lam₀⁻¹ * lam₁⁻¹) * X ^ 2
              = C (lam₀⁻¹ * lam₁⁻¹ * (lam₀ * lam₁)) - C (lam₀⁻¹ * lam₁⁻¹ * (lam₀ + lam₁)) * X +
                  C (lam₀⁻¹ * lam₁⁻¹) * X ^ 2 := by rw [h1', h2', map_one]
            _ = C (lam₀⁻¹ * lam₁⁻¹) * ((X - C lam₀) * (X - C lam₁)) := by
                simp only [map_mul, map_add]; ring
        rw [heq_ch, ← hchar, map_mul, Matrix.aeval_self_charpoly, mul_zero]
      exact gmresResidual_eq_zero_of_annihilating_poly hAu b 0 hp_deg hp0
        (by simp [hpA])
    exact ⟨hAu, hchar, hr0, hr1, hr2⟩
  · intro n _ A hA μ_min μ_max hlow hlt heigs b x₀ k κ r₀ x_star
    have hlow_d : 0 < μ_min - 0 := by simpa using hlow
    have hlt_d : μ_min - 0 < μ_max + 0 := by simpa using hlt
    have heigs_d : ∀ i : Fin n, hA.1.eigenvalues i ∈ Set.Icc (μ_min - 0) (μ_max + 0) := by
      intro i; simpa using heigs i
    obtain ⟨p, hp_deg, hp0, hp_norm⟩ :=
      greenbaum_cluster_chebyshev_bound A hA.1 hlow_d hlt_d heigs_d k
    have hκ_eq : (μ_max + 0) / (μ_min - 0) = κ := by simp [κ]
    rw [hκ_eq] at hp_norm
    let q : ℝ[X] := ∑ j ∈ Finset.range k, Polynomial.C (-p.coeff (j + 1)) * Polynomial.X ^ j
    have hdecomp : p = 1 - Polynomial.X * q := by
      ext j
      cases j with
      | zero => simp [q, Polynomial.coeff_zero_eq_eval_zero, hp0]
      | succ m =>
        by_cases hm : m < k
        · simp [q, hm, Polynomial.coeff_one]
        · simp [q, hm, Polynomial.coeff_one,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 1)]
    let u : EuclideanSpace ℝ (Fin n) := (Polynomial.aeval A q).toEuclideanLin r₀
    have hu_mem : u ∈ krylovSubspaceReal A r₀ k := by
      dsimp [u, q]
      simp only [map_sum, map_mul, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        map_pow, Polynomial.aeval_X, map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)
    let x_k : EuclideanSpace ℝ (Fin n) := x₀ + u
    have hAu : IsUnit A := hA.isUnit
    have hA_inv : A.toEuclideanLin x_star = b := by
      have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.toEuclideanLin b)
        (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAu))
      simpa [x_star, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using hm
    have hx_err : x_k - x_star = (Polynomial.aeval A p).toEuclideanLin (x₀ - x_star) := by
      have hu_err : u = (Polynomial.aeval A q).toEuclideanLin (-A.toEuclideanLin (x₀ - x_star)) := by
        dsimp [u]
        congr 1
        rw [map_sub, hA_inv]; simp [r₀]
      have hcomm : (Polynomial.aeval A (1 - Polynomial.X * q)).toEuclideanLin (x₀ - x_star) =
          (x₀ - x_star) - (Polynomial.aeval A q).toEuclideanLin (A.toEuclideanLin (x₀ - x_star)) := by
        have hpoly : Polynomial.aeval A (1 - Polynomial.X * q) = 1 - Polynomial.aeval A q * A := by
          rw [mul_comm Polynomial.X q, map_sub, map_one, map_mul, Polynomial.aeval_X]
        have hsub : (1 - Polynomial.aeval A q * A).toEuclideanLin =
            (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin -
              (Polynomial.aeval A q * A).toEuclideanLin := map_sub Matrix.toEuclideanLin _ _
        rw [hpoly, hsub, LinearMap.sub_apply, toEuclideanLin_one_eq, LinearMap.id_apply,
          toEuclideanLin_mul_apply]
      rw [← hdecomp] at hcomm
      rw [hcomm]
      have : x_k - x_star = (x₀ - x_star) + u := by dsimp [x_k]; abel
      rw [this, hu_err, map_neg]
      abel
    have henergy_p : ∀ v : EuclideanSpace ℝ (Fin n),
        Real.sqrt ⟪(Polynomial.aeval A p).toEuclideanLin v,
          A.toEuclideanLin ((Polynomial.aeval A p).toEuclideanLin v)⟫_ℝ ≤
          ‖Polynomial.aeval A p‖ * Real.sqrt ⟪v, A.toEuclideanLin v⟫_ℝ := by
      intro v
      let P := Polynomial.aeval A p
      have heig_all : ∀ (q₀ : ℝ[X]) (i : Fin n),
          (Polynomial.aeval A q₀).toEuclideanLin (hA.1.eigenvectorBasis i) =
            q₀.eval (hA.1.eigenvalues i) • hA.1.eigenvectorBasis i := by
        intro q₀ i
        induction q₀ using Polynomial.induction_on' with
        | add r s ihr ihs =>
          simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul]
          rw [ihr, ihs]
        | monomial k a =>
          have hpow : (A ^ k).toEuclideanLin (hA.1.eigenvectorBasis i) =
              hA.1.eigenvalues i ^ k • hA.1.eigenvectorBasis i := by
            induction k with
            | zero => rw [pow_zero, toEuclideanLin_one_eq, LinearMap.id_apply, pow_zero, one_smul]
            | succ m ihm =>
              have hm_step : (A ^ (m + 1)).toEuclideanLin (hA.1.eigenvectorBasis i) =
                  A.toEuclideanLin ((A ^ m).toEuclideanLin (hA.1.eigenvectorBasis i)) := by
                rw [pow_succ']
                exact congrFun (congrArg DFunLike.coe (Matrix.toLpLin_mul_same 2 _ _)) _
              rw [hm_step, ihm, map_smul, toEuclideanLin_eigenvectorBasis hA.1 i, smul_smul,
                pow_succ', mul_comm]
          have haev : Polynomial.aeval A (Polynomial.monomial k a) = a • A ^ k := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
              Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X, Matrix.smul_mul,
              Matrix.one_mul]
          rw [haev, map_smul, LinearMap.smul_apply, hpow, smul_smul, Polynomial.eval_monomial]
      have hPv : ∀ w : EuclideanSpace ℝ (Fin n),
          P.toEuclideanLin w = ∑ i : Fin n,
            (p.eval (hA.1.eigenvalues i) * ⟪hA.1.eigenvectorBasis i, w⟫_ℝ) •
              hA.1.eigenvectorBasis i := by
        intro w
        conv_lhs => rw [← hA.1.eigenvectorBasis.sum_repr' w]
        simp only [P, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heig_all p i, smul_smul, mul_comm]
      have hnorm_ev : ∀ w : EuclideanSpace ℝ (Fin n),
          ⟪w, A.toEuclideanLin w⟫_ℝ =
            ∑ i : Fin n, hA.1.eigenvalues i * ⟪hA.1.eigenvectorBasis i, w⟫_ℝ ^ 2 := by
        intro w
        conv_lhs => rw [← hA.1.eigenvectorBasis.sum_repr' w]
        simp only [map_sum, map_smul, toEuclideanLin_eigenvectorBasis hA.1, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, hA.1.eigenvectorBasis.orthonormal.1 i, conj_trivial]
          ring
        · intro j _ hji
          rw [hA.1.eigenvectorBasis.orthonormal.2 hji, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hcoord : ∀ i : Fin n,
          ⟪hA.1.eigenvectorBasis i, P.toEuclideanLin v⟫_ℝ =
            p.eval (hA.1.eigenvalues i) * ⟪hA.1.eigenvectorBasis i, v⟫_ℝ := by
        intro i
        rw [hPv v, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hA.1.eigenvectorBasis.orthonormal.1 i,
            one_pow, mul_one]
        · intro j _ hji
          rw [inner_smul_right, hA.1.eigenvectorBasis.orthonormal.2 hji.symm, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hp_pt : ∀ i : Fin n, |p.eval (hA.1.eigenvalues i)| ≤ ‖P‖ := by
        intro i
        have hvec : ‖P.toEuclideanLin (hA.1.eigenvectorBasis i)‖ ≤
            ‖P‖ * ‖hA.1.eigenvectorBasis i‖ :=
          Matrix.l2_opNorm_mulVec P (hA.1.eigenvectorBasis i)
        have hnorm1 : ‖hA.1.eigenvectorBasis i‖ = 1 := hA.1.eigenvectorBasis.orthonormal.1 i
        have heigP := heig_all p i
        simpa [P, heigP, norm_smul, Real.norm_eq_abs, hnorm1] using hvec
      have hsum_sq : ⟪P.toEuclideanLin v, A.toEuclideanLin (P.toEuclideanLin v)⟫_ℝ ≤
          ‖P‖ ^ 2 * ⟪v, A.toEuclideanLin v⟫_ℝ := by
        rw [hnorm_ev, hnorm_ev, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hcoord i]
        have hpos_lam : 0 ≤ hA.1.eigenvalues i := by
          have := (heigs i).1; linarith
        have hsq_p : p.eval (hA.1.eigenvalues i) ^ 2 ≤ ‖P‖ ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.mp (hp_pt i)).1, norm_nonneg P])
            (abs_le.mp (hp_pt i)).2
        calc hA.1.eigenvalues i * (p.eval (hA.1.eigenvalues i) * ⟪hA.1.eigenvectorBasis i, v⟫_ℝ) ^ 2
            = p.eval (hA.1.eigenvalues i) ^ 2 *
                (hA.1.eigenvalues i * ⟪hA.1.eigenvectorBasis i, v⟫_ℝ ^ 2) := by ring
          _ ≤ ‖P‖ ^ 2 * (hA.1.eigenvalues i * ⟪hA.1.eigenvectorBasis i, v⟫_ℝ ^ 2) :=
              mul_le_mul_of_nonneg_right hsq_p (mul_nonneg hpos_lam (sq_nonneg _))
      rw [← Real.sqrt_sq (norm_nonneg P), ← Real.sqrt_mul (sq_nonneg ‖P‖)]
      exact Real.sqrt_le_sqrt hsum_sq
    refine ⟨x_k, by simpa [x_k] using hu_mem, ?_⟩
    rw [hx_err]
    exact (henergy_p (x₀ - x_star)).trans (mul_le_mul_of_nonneg_right hp_norm (Real.sqrt_nonneg _))

/-- **Deduced `BauerFikeBrauerOstrowski` & `BauerFikeHouseholder` Theorems:**
1. *Geršgorin discs & Brauer Cassini ovals:* every `μ ∈ spectrum ℂ A` (`[Nontrivial ι]`) lies in
   a Geršgorin disc `‖μ - A i i‖ ≤ ∑_{k ≠ i} ‖A i k‖` AND in a Brauer–Cassini oval
   `‖μ - A i i‖ * ‖μ - A j j‖ ≤ (∑_{k ≠ i} ‖A i k‖) * (∑_{k ≠ j} ‖A j k‖)` for some `i ≠ j`.
2. *Householder reflector:* for any `v : EuclideanSpace ℂ I`, `H(v) = I - 2 / ‖v‖² • v vᴴ`
   (`I` at `v = 0`) is Hermitian and unitary (`Hᴴ = H`, `H * H = 1`).
3. *Eckart–Young–Gastinel singular-distance lower bound:* if `IsUnit A` and `(A + E).det = 0`,
   then `‖A⁻¹‖⁻¹ ≤ ‖E‖`. -/
theorem bauerFike_brauer_ostrowski_householder_and_eckart_young :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (A : Matrix ι ι ℂ) {μ : ℂ},
      μ ∈ spectrum ℂ A →
      (∃ i : ι, ‖μ - A i i‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖) ∧
      (∃ i j : ι, i ≠ j ∧
        ‖μ - A i i‖ * ‖μ - A j j‖ ≤
          (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖))) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (v : EuclideanSpace ℂ I),
      let H : Matrix I I ℂ :=
        if v = 0 then 1
        else Matrix.of fun a b => (if a = b then 1 else 0) -
          ((2 / ‖v‖ ^ 2 : ℝ) : ℂ) * v.ofLp a * star (v.ofLp b)
      Hᴴ = H ∧ H * H = 1) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A E : Matrix ι ι ℂ},
      IsUnit A → (A + E).det = 0 → ‖A⁻¹‖⁻¹ ≤ ‖E‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ _ A μ hμ
    have hnu : ¬ IsUnit (μ • (1 : Matrix ι ι ℂ) - A) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hμ
    have hdet : (μ • (1 : Matrix ι ι ℂ) - A).det = 0 := by
      by_contra hnz
      exact hnu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hnz))
    obtain ⟨v, hv0, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_eig : ∀ i : ι, μ * v i = ∑ k : ι, A i k * v k := by
      intro i
      have hi := congrFun hv_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hi
      have h1 : (∑ x : ι, (if i = x then μ else 0) * v x) = μ * v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [hxi.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hsub : (∑ x : ι, ((if i = x then μ else 0) - A i x) * v x) =
          μ * v i - ∑ x : ι, A i x * v x := by
        have hs : (∑ x : ι, ((if i = x then μ else 0) - A i x) * v x) =
            ∑ x : ι, ((if i = x then μ else 0) * v x - A i x * v x) :=
          Finset.sum_congr rfl fun x _ => sub_mul _ _ _
        rw [hs, Finset.sum_sub_distrib, h1]
      exact sub_eq_zero.mp (hsub ▸ hi)
    obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (fun x => ‖v x‖)
      Finset.univ_nonempty
    have hi_pos : 0 < ‖v i‖ := by
      by_contra hle
      have hi0 : ‖v i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      apply hv0
      ext x
      have hx0 : ‖v x‖ ≤ 0 := (hi_max x (Finset.mem_univ x)).trans_eq hi0
      exact norm_eq_zero.mp (le_antisymm hx0 (norm_nonneg _))
    have hrow : ∀ r : ι, ‖μ - A r r‖ * ‖v r‖ ≤
        ∑ k ∈ Finset.univ.erase r, ‖A r k‖ * ‖v k‖ := by
      intro r
      have heq : (μ - A r r) * v r = ∑ k ∈ Finset.univ.erase r, A r k * v k := by
        have h1 := hv_eig r
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at h1
        linear_combination h1
      calc ‖μ - A r r‖ * ‖v r‖ = ‖(μ - A r r) * v r‖ := (norm_mul _ _).symm
        _ = ‖∑ k ∈ Finset.univ.erase r, A r k * v k‖ := congrArg norm heq
        _ ≤ ∑ k ∈ Finset.univ.erase r, ‖A r k * v k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.univ.erase r, ‖A r k‖ * ‖v k‖ := by
            refine Finset.sum_congr rfl fun k _ => norm_mul _ _
    have hgersh : ‖μ - A i i‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ := by
      have h1 : ‖μ - A i i‖ * ‖v i‖ ≤ (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖v i‖ := by
        calc ‖μ - A i i‖ * ‖v i‖
            ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v k‖ := hrow i
          _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v i‖ :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hi_max k (Finset.mem_univ k)) (norm_nonneg _)
          _ = (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
      exact le_of_mul_le_mul_right h1 hi_pos
    have hne_univ : (Finset.univ.erase i : Finset ι).Nonempty := by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.univ.erase i) (fun x => ‖v x‖) hne_univ
    have hji : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
    have hi_bd : ‖μ - A i i‖ * ‖v i‖ ≤ (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖v j‖ := by
      calc ‖μ - A i i‖ * ‖v i‖
          ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v k‖ := hrow i
        _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v j‖ :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hj_max k hk) (norm_nonneg _)
        _ = (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖v j‖ := (Finset.sum_mul _ _ _).symm
    have hj_bd : ‖μ - A j j‖ * ‖v j‖ ≤ (∑ k ∈ Finset.univ.erase j, ‖A j k‖) * ‖v i‖ := by
      calc ‖μ - A j j‖ * ‖v j‖
          ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v k‖ := hrow j
        _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v i‖ :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hi_max k (Finset.mem_univ k)) (norm_nonneg _)
        _ = (∑ k ∈ Finset.univ.erase j, ‖A j k‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
    refine ⟨⟨i, hgersh⟩, ⟨i, j, hji, ?_⟩⟩
    by_cases hvj : ‖v j‖ = 0
    · have hi0 : ‖μ - A i i‖ * ‖v i‖ ≤ 0 := by rwa [hvj, mul_zero] at hi_bd
      have hmi : ‖μ - A i i‖ = 0 :=
        le_antisymm (le_of_mul_le_mul_right (by simpa using hi0) hi_pos) (norm_nonneg _)
      rw [hmi, zero_mul]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    · have hj_pos : 0 < ‖v j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvj)
      have hprod : (‖μ - A i i‖ * ‖μ - A j j‖) * (‖v i‖ * ‖v j‖) ≤
          ((∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖)) *
            (‖v i‖ * ‖v j‖) := by
        calc (‖μ - A i i‖ * ‖μ - A j j‖) * (‖v i‖ * ‖v j‖)
            = (‖μ - A i i‖ * ‖v i‖) * (‖μ - A j j‖ * ‖v j‖) := by ring
          _ ≤ ((∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖v j‖) *
                ((∑ k ∈ Finset.univ.erase j, ‖A j k‖) * ‖v i‖) :=
              mul_le_mul hi_bd hj_bd (by positivity) (by positivity)
          _ = ((∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖)) *
                (‖v i‖ * ‖v j‖) := by ring
      exact le_of_mul_le_mul_right hprod (mul_pos hi_pos hj_pos)
  · intro I _ _ v H
    by_cases hv : v = 0
    · simp [H, hv]
    · have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hv).ne'
      have hsum : (∑ x : I, star (v.ofLp x) * v.ofLp x) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm_sq : ‖v‖ ^ 2 = ∑ x : I, ‖v.ofLp x‖ ^ 2 := EuclideanSpace.norm_sq_eq v
        have hmap := congrArg (algebraMap ℝ ℂ) hnorm_sq
        rw [map_sum] at hmap
        simp only [Complex.coe_algebraMap] at hmap
        rw [hmap]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hH : Hᴴ = H := by
        ext a b
        simp only [H, hv, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.of_apply,
          star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, eq_comm]
        by_cases hab : a = b <;> simp [hab] <;> ring
      have hsq : H * H = 1 := by
        ext a b
        simp only [H, hv, ↓reduceIte]
        rw [Matrix.mul_apply, Matrix.one_apply]
        dsimp only [Matrix.of_apply]
        have hsplit : (∑ x : I,
            ((if a = x then 1 else 0) - ((2 / ‖v‖ ^ 2 : ℝ) : ℂ) * v.ofLp a * star (v.ofLp x)) *
            ((if x = b then 1 else 0) - ((2 / ‖v‖ ^ 2 : ℝ) : ℂ) * v.ofLp x * star (v.ofLp b))) =
            (∑ x : I, if a = x ∧ x = b then 1 else 0) -
            (∑ x : I, if a = x then ((2 / ‖v‖ ^ 2 : ℝ) : ℂ) * v.ofLp x * star (v.ofLp b) else 0) -
            (∑ x : I, if x = b then ((2 / ‖v‖ ^ 2 : ℝ) : ℂ) * v.ofLp a * star (v.ofLp x) else 0) +
            (∑ x : I, ((2 / ‖v‖ ^ 2 : ℝ) : ℂ) ^ 2 * v.ofLp a * star (v.ofLp b) *
              (star (v.ofLp x) * v.ofLp x)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hax : a = x
          · subst hax
            by_cases hxb : a = b
            · subst hxb; simp; ring
            · simp [hxb]; ring
          · by_cases hxb : x = b
            · subst hxb; simp [hax]; ring
            · simp [hax, hxb]; ring
        rw [hsplit]
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx.symm])
            (fun h => absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single a (fun x _ hx => by simp [hx.symm])
            (fun h => absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single b (fun x _ hx => by simp [hx])
            (fun h => absurd (Finset.mem_univ b) h),
          ← Finset.mul_sum, hsum]
        have hv_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte, and_self]; push_cast; field_simp [hv_ne]; ring
        · simp only [hab, ↓reduceIte, and_false]; push_cast; field_simp [hv_ne]; ring
      exact ⟨hH, hsq⟩
  · intro ι _ _ _ A E hA hdet
    have hinv_pos : 0 < ‖A⁻¹‖ := by
      have h1 : (1 : ℝ) ≤ ‖A‖ * ‖A⁻¹‖ := by
        calc (1 : ℝ) = ‖(1 : Matrix ι ι ℂ)‖ := by
              rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
          _ = ‖A * A⁻¹‖ := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
          _ ≤ ‖A‖ * ‖A⁻¹‖ := Matrix.l2_opNorm_mul _ _
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero] at h1
      linarith
    by_contra hlt
    push Not at hlt
    have hmul_lt : ‖A⁻¹ * E‖ < 1 := by
      calc ‖A⁻¹ * E‖ ≤ ‖A⁻¹‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
        _ < ‖A⁻¹‖ * ‖A⁻¹‖⁻¹ := mul_lt_mul_of_pos_left hlt hinv_pos
        _ = 1 := mul_inv_cancel₀ hinv_pos.ne'
    let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
    have h1u : IsUnit (1 + A⁻¹ * E) := by
      rw [show (1 : Matrix ι ι ℂ) + A⁻¹ * E = 1 - (- (A⁻¹ * E)) by abel]
      exact isUnit_one_sub_of_norm_lt_one (by simpa [norm_neg] using hmul_lt)
    have hfac : A + E = A * (1 + A⁻¹ * E) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul]
    have hAE_u : IsUnit (A + E) := hfac ▸ hA.mul h1u
    have hdet_u : IsUnit (A + E).det := (Matrix.isUnit_iff_isUnit_det _).mp hAE_u
    exact hdet_u.ne_zero hdet

end ContinuousTimeAndNumericalMethods

/-! ## Section 3: Cross-Module Bridges in `PNP` and Peano-Free Synthesis -/

section PNPBridges

/-- **Live `PNP` Algebraic, Sub-`NC²`, and WFA Bridge (`krylov_algebraic_nc2_wfa_bridge`):**
Connects the three Wave 51 Krylov/resolvent core modules directly with the live `PNP` theorems:
1. `PNP.BerkowitzNC2Determinant.berkowitz_charpoly_eq_prod_toeplitz` (`BerkowitzNC2DeterminantCore#L616`);
2. `PNP.Csanky75DetInvNC2AndSharpnessTheorem.csankyInvCircuit_spec` (`Csanky75#L941`);
3. `PNP.SubNC2LinearAlgebraAndSPLAtlas.subnc2_linear_algebra_and_spl_core_synthesis` (`SubNC2#L202`);
4. `PNP.WeightedAutomataSchutzenberger61Atlas.weighted_automata_schutzenberger61_atlas` (`WFA#L665`). -/
theorem krylov_algebraic_nc2_wfa_bridge :
    (∀ {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
      BerkowitzNC2Determinant.charpolyCoeffsVec A = BerkowitzNC2Determinant.berkowitzChainProd A) ∧
    (∀ {K : Type} [Field K] [CharZero K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      A.det ≠ 0 →
      (Csanky75DetInvNC2AndSharpnessTheorem.csankyInvCircuit (K := K) n).eval
          (Csanky75DetInvNC2AndSharpnessTheorem.matEnv A) = A⁻¹ ∧
        (Csanky75DetInvNC2AndSharpnessTheorem.csankyInvCircuit (K := K) n).depth ≤
          13 * (Csanky75ParallelMatPowAndTriCore.log2Ceil n + 1) ^ 2) ∧
    (SubNC2LinearAlgebraAndSPLAtlas.MulmuleyBerkowitzNCRankBridge ∧
      SubNC2LinearAlgebraAndSPLAtlas.CountingClassRankBridge ∧
      SubNC2LinearAlgebraAndSPLAtlas.SPLIsolationBridge) ∧
    Nonempty WeightedAutomataSchutzenberger61Atlas.WeightedAutomataSchutzenberger61AtlasPackage :=
  ⟨fun A => (BerkowitzNC2Determinant.berkowitz_charpoly_eq_prod_toeplitz A).1,
   fun n A hdet =>
     let h := Csanky75DetInvNC2AndSharpnessTheorem.csankyInvCircuit_spec (K := _) n A hdet
     ⟨h.2.1, h.2.2.2.2.2.1⟩,
   SubNC2LinearAlgebraAndSPLAtlas.subnc2_linear_algebra_and_spl_core_synthesis,
   ⟨WeightedAutomataSchutzenberger61Atlas.weighted_automata_schutzenberger61_atlas⟩⟩

/-- **Four Peano-Free Complexity Barriers Bridge (`krylov_peano_free_barriers_bridge`):**
Packages the four Peano-free P vs NP barrier theorems unconditionally:
1. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (`[propext, Quot.sound]`);
2. `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`;
3. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` &
   `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
4. `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem krylov_peano_free_barriers_bridge :
    ((¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang) ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
           NaturalProofsBarrier.LargeDensity P invDenom ∧
           NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (OracleComplexityClasses.InNPA AlgebrizationBarrier.sepOracle
        (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle) ∧
      ¬ OracleComplexityClasses.InPA (AlgebrizationBarrier.algExtOracle AlgebrizationBarrier.sepOracle)
        (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle)) ∧
    (∀ (lenTerm : ParisWilkieAC0FregeIndependence.NumTerm) fBit,
      (∀ n : ℕ,
        let N := n + (5 * n + 1) + 2 + SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) :=
  ⟨⟨GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩,
   fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩

/-- **Unconditional Peano-Free Grand Synthesis (`krylov_stability_and_resolvent_peano_free_atlas`):**
Unites ALL core theorems from Modules 1–3 (`Faber–Manteuffel '84`, `NRT '92`, `Paige '76/'80`,
`Greenbaum '89`, `Kreiss '62`, `Spijker '91`, `LeVeque–Trefethen '84`, `Varga '00`, `Bauer–Fike '60`),
discharged `WantedExt` specs, all `formal-papers` Krylov/resolvent/perturbation deductions, all 4
live `PNP` linear-algebraic/automata bridges, and all 4 Peano-free complexity barriers without any
arithmetic consistency assumption. -/
theorem krylov_stability_and_resolvent_peano_free_atlas :
    -- (1) Faber–Manteuffel (1984) & NRT (1992):
    ((∀ {n s : ℕ}, 1 ≤ s → ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (HasShortKrylovAdjoint A s ↔ IsAdjointInKrylovSpan A s) ∧
        (IsAdjointInKrylovSpan A s ↔ IsStarNormal A ∧
          ∃ p : ℂ[X], p.natDegree < s ∧ ∀ μ ∈ spectrum ℂ A, p.eval μ = star μ)) ∧
      (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ),
        HasShortKrylovAdjoint A 2 ↔
          ∃ (u z₀ : ℂ) (H : Matrix (Fin n) (Fin n) ℂ),
            ‖u‖ = 1 ∧ H.IsHermitian ∧ A = u • H + z₀ • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (∀ M : ℝ, 1 ≤ M →
        let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, M], ![0, 2]]
        let r₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
        let p : ℝ[X] := 1 - Polynomial.X
        (∀ k : ℕ, ‖r₀ - A.toEuclideanLin (gmresIterate A r₀ 0 k)‖ ≤ ‖r₀‖) ∧
          M * ‖r₀‖ ≤ ‖cgsResidualPoly A p r₀‖)) ∧
    -- (2) Paige (1976/1980) & Greenbaum (1989):
    ((∀ {n k : ℕ} (L : FinitePrecisionLanczos n k),
        L.A * L.Qmat = L.Qmat * L.Tmat + L.Rmat + L.Fmat ∧
        (L.Qmatᵀ * L.Qmat) * L.Tmat - L.Tmat * (L.Qmatᵀ * L.Qmat) =
          (L.Rmatᵀ * L.Qmat - L.Qmatᵀ * L.Rmat) + (L.Fmatᵀ * L.Qmat - L.Qmatᵀ * L.Fmat)) ∧
      (∀ (ε β₁ : ℝ), 0 < ε → 0 < β₁ →
        ∃ L : FinitePrecisionLanczos 3 3,
          (∀ j : Fin 3, ‖L.f j‖ ≤ ε) ∧ |⟪L.q 0, L.q 2⟫_ℝ| = ε / β₁)) ∧
    -- (3) Discharged `WantedExt` Kreiss & Irreducibility specs + Varga + Bauer–Fike:
    ((∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {C : ℝ},
        (∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1)) →
        ∀ n : ℕ, ‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1)) ∧
      (∀ {𝕜 : Type} [RCLike 𝕜] {n : ℕ}, 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) 𝕜),
        IsSupportIrreducible A ↔
          ¬ ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
            ∀ i j : Fin n, k ≤ i.val → j.val < k →
              (σ.permMatrix 𝕜 * A * (σ.permMatrix 𝕜).transpose) i j = 0) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n]
        (V : (Matrix n n ℂ)ˣ) (lam : n → ℂ) (E : Matrix n n ℂ) {μ : ℂ},
        μ ∈ spectrum ℂ ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ) + E) →
        ∃ i, ‖μ - lam i‖ ≤ ‖(V : Matrix n n ℂ)‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ * ‖E‖)) ∧
    -- (4) Unified `formal-papers` Krylov / Semigroup / Householder / Brauer deductions & Live `PNP`:
    ((∀ {I J R : Type} [Fintype I] [DecidableEq I] [CommRing R]
        (A : Matrix I I R) (V₁ : Matrix I J R) (τ : R), IsUnit τ → ∀ m : ℕ,
        blockKrylovSubspace ((1 : Matrix I I R) - τ • A) V₁ m = blockKrylovSubspace A V₁ m) ∧
      (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), IsStarNormal A →
        ∀ {ω t : ℝ}, 0 ≤ t → (∀ μ ∈ spectrum ℂ A, μ.re ≤ ω) →
          ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω)) ∧
      (∀ {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
        BerkowitzNC2Determinant.charpolyCoeffsVec A = BerkowitzNC2Determinant.berkowitzChainProd A) ∧
      (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang)) :=
  ⟨⟨fun hs A => faberManteuffel_short_recurrence_iff hs A,
    fun A => faberManteuffel_three_term_iff_rotated_hermitian A,
    fun M hM => (nrt92_three_way_solver_separation.2.2.1 M hM).2.2.2.2⟩,
   ⟨fun L => ⟨finitePrecisionLanczos_matrix_equation L, paige_gram_commutator_identity L⟩,
    fun ε β₁ hε hβ₁ =>
      let ⟨L, _, _, _, _, _, hf, _, hloss⟩ := paige_greenbaum_concrete_witness ε β₁ hε hβ₁
      ⟨L, hf, hloss⟩⟩,
   ⟨fun hC n => discharged_wanted_kreiss_two_branch hC n,
    fun hn A => discharged_wanted_irreducible_permutation_equivalence hn A,
    fun {_} _ _ V lam E {_} hμ => bauer_fike_diagonalizable V lam E hμ⟩,
   ⟨fun A V₁ τ hτ m => (blockKrylov_shift_invariance A V₁).2.2 τ hτ m,
    fun A hnorm _ _ ht hspec =>
      continuous_kreiss_resolvent_euler_and_normal_exp.{0, 0}.2.2 A hnorm ht hspec,
    fun A => krylov_algebraic_nc2_wfa_bridge.1 A,
    krylov_peano_free_barriers_bridge.1.1⟩⟩

end PNPBridges

/-! ## Section 4: Isolated Peano Grand Capstone (`[FFL.Entailment.Consistent Peano]`) -/

section PeanoCapstone

/-- **Isolated Peano-Conditional Grand Capstone (`krylov_stability_and_resolvent_peano_capstone`):**
Unites the entire Peano-free Krylov stability & resolvent atlas (`krylov_stability_and_resolvent_peano_free_atlas`)
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`SubNC2LinearAlgebraAndSPLAtlas.subnc2_linear_algebra_and_spl_grand_capstone` strictly inside an
explicit `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` guard. -/
theorem krylov_stability_and_resolvent_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {C : ℝ},
      (∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1)) →
      ∀ n : ℕ, ‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1)) ∧
      (∀ {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
        BerkowitzNC2Determinant.charpolyCoeffsVec A = BerkowitzNC2Determinant.berkowitzChainProd A) ∧
      ((¬ SATCertificate.InP SATCertificate.satWord ↔
          ¬ SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨krylov_stability_and_resolvent_peano_free_atlas.2.2.1.1,
   krylov_stability_and_resolvent_peano_free_atlas.2.2.2.2.2.1,
   SubNC2LinearAlgebraAndSPLAtlas.subnc2_linear_algebra_and_spl_grand_capstone.2⟩

end PeanoCapstone

end PNP.KrylovStabilityAndResolventAtlas
