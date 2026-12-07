/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GeneralizedWongCommEdmondsAndGMOWCore
import PNP.BrascampLiebPolytopeOperatorScalingCore
import PNP.DieudonneDegDetAndFracMatroidParityCore
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
import PNP.EGOWDepth3AndDepth4RankBarrier
import PNP.Murota98DiscreteConvexFenchelCore
import PNP.FGT16BipartiteQuasiNCMatchingCore
import PNP.AV18KasteleynPlanarNCMatchingCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Symbolic Matrix Rank, Brascamp–Lieb Scaling, and Dieudonné `degDet` Atlas

This atlas bridges the constructive Edmonds / noncommutative-rank / Brascamp–Lieb / Dieudonné
core modules with the live repository anchors:

1. **Rank-1 Matrix Spaces, Bipartite Matching, & Skew Separation
   (`edmonds_bipartite_to_skew_separation_bridge`):**
   Embeds balanced bipartite graphs (`FGT16BipartiteQuasiNCMatchingCore.BipGraph n`) as rank-1
   spanned matrix tuples `bipartiteEdgeSpace`, proving `IsRankOneSpanned` (`commRank = ncRank` in
   polynomial time `≤ (m + 1) * n ^ 5` via `IKQS '14/'15`, `doi:10.4230/LIPIcs.STACS.2014.397`,
   `doi:10.1016/j.jcss.2015.04.006`), connecting bipartite perfect matchings to full-rank
   permutation matrices alongside partition matroid intersection (`FGT '16` / `GT '17`), and
   contrasting both simultaneous triangularization (`SDIT` over `|F| ≥ n + 1` or `ℚ`, guarded over
   `𝔽₂`) and `3×3` skew-symmetric pencils (`AV '18`, `IQS`, `CGGRT '26`, `DM '17`).
2. **Brascamp–Lieb Polytope, Operator Scaling, & Null-Cone / Mulmuley Barriers
   (`blLift_nullcone_and_scaling_bridge`):**
   Connects the rational weighted Brascamp–Lieb polytope `P_B`, geometric BL `(1+ε)` scaling and
   Barthe reverse BL bounds (`GGOW '17/'18`, `doi:10.1145/3055399.3055458`,
   `doi:10.1007/s00039-018-0434-2`), weak separation, and the non-axis diagonal subspace trap `B'`
   to left–right `SL × SL` semi-invariant null cones (`GIMOWW '20`, `DM '17`) and Mulmuley's
   `NNL` no-succinct-HSOP barrier for 3-tensors.
3. **Symbolic-Rank Tensor Flattening Barriers (`gmow_egow_tensor_flattening_bridge`):**
   Unifies `GMOW '19` (`doi:10.1109/FOCS.2019.00054`) `k > 2` numeric-to-symbolic flattening rank
   collapse (guarded on `[CharZero F] [IsAlgClosed F]`) with `EGOW '20` matrix-flattening rank
   barriers and `AlgebraicNaturalProofs` (`five_barriers_p_vs_np_and_vp_synthesis`).
4. **Dieudonné `degDet`, `L^♮`-Convexity (`Murota '98`), & Fractional Matroid Parity
   (`polyScalingPotLNat_isLNatConvex`, `dieudonne_murota_frac_parity_bridge`):**
   Embeds polynomial-matrix scaling `(p, q) ↦ (p, -q)` as an exact `L^♮`-convex potential
   `polyScalingPotLNat` on `ℤ^{2n}` (`IsLNatConvex.locallyOptimal_iff_globallyOptimal`), linking
   `Hirai '19` / `Hamada–Hirai '21` / `Oki '20/'23` / `HIOS '24` / `Oki–Soma '25`
   (`doi:10.1137/18M1190823`, `doi:10.1137/20M138836X`, `doi:10.4230/LIPIcs.ICALP.2020.89`,
   `doi:10.1016/j.jsc.2022.10.010`, `doi:10.1007/s10107-024-02158-0`, `doi:10.1137/22M1537096`)
   with valuated matroid intersection duality and the `4×4` / `3×3` skew witnesses.
5. **Grand Barrier Synthesis (`symbolicRank_bl_dieudonne_grand_synthesis`):**
   Cross-links Pillars 1–4 into `PNP.GrandBarrierSynthesis`.

**Lean 4 prior-work attribution:**
Operator scaling, BL polytopes, and Dieudonné determinants are formalized cleanly in
`https://github.com/google-deepmind/formal-papers` (`OperatorScaling/*`,
`DirichletBrascampLieb/*`, `DieudonneDeterminant.lean`) and matroid/operator-scaling interfaces in
`https://github.com/cslib-community/cslib-frontier` (`OperatorScaling.lean`, `Matroid/*`). All
constructions here build directly on this repository's `PNP.*` library without `import Mathlib.*`
and without custom postulates.
-/

set_option autoImplicit false

namespace PNP.SymbolicRankBrascampLiebAndDieudonneAtlas

open scoped BigOperators Matrix
open PNP.GeneralizedWongCommEdmondsAndGMOWCore
open PNP.BrascampLiebPolytopeOperatorScalingCore
open PNP.DieudonneDegDetAndFracMatroidParityCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
open PNP.EGOWDepth3AndDepth4RankBarrier
open PNP.Murota98DiscreteConvexFenchelCore
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.AV18KasteleynPlanarNCMatchingCore
open PNP.IdealProofSystem
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.EGOWSimplePolyRankCeilingCore
open PNP.DressWenzel92ValuatedMatroidCore
open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Rank-1 Matrix Spaces, Bipartite Matching, & Skew Separation -/

/-- Canonical rank-1 matrix tuple associated with a balanced bipartite graph `G : BipGraph n`:
slot `idx` encodes edge `(u, v) = finProdFinEquiv.symm idx` as `e_u ⊗ e_v^T` when `G u v = true`,
and `0` otherwise. -/
noncomputable def bipartiteEdgeSpace {n : Nat} (R : Type*) [Semiring R]
    (G : BipGraph n) : MatrixTuple R (n * n) n :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    if G p.1 p.2 then outerMat (Pi.single p.1 (1 : R)) (Pi.single p.2 (1 : R)) else 0

/-- Every bipartite edge matrix tuple `bipartiteEdgeSpace F G` is rank-1 spanned (`IsRankOneSpanned`),
placing bipartite Edmonds / symbolic rank strictly inside the `IKQS` polynomial-time regime. -/
theorem bipartiteEdgeSpace_isRankOneSpanned {F : Type*} [Field F] {n : Nat}
    (G : BipGraph n) : IsRankOneSpanned (bipartiteEdgeSpace F G) := by
  intro idx
  dsimp only [bipartiteEdgeSpace]
  split_ifs
  · exact outerMat_rank_le_one _ _
  · simp

/-- Permutation matrix over `R` corresponding to a bipartite perfect matching `M : BipPM n`. -/
def bipPMMatrix {n : Nat} (R : Type*) [Zero R] [One R]
    (M : BipPM n) : Matrix (Fin n) (Fin n) R :=
  fun u v => if M.matchRight u = v then 1 else 0

/-- Whenever `M.inGraph G = true`, its permutation matrix `bipPMMatrix F M` belongs to
`InMatrixSpan (bipartiteEdgeSpace F G)`. -/
theorem bipPMMatrix_inMatrixSpan {F : Type*} [Field F] {n : Nat} {G : BipGraph n}
    {M : BipPM n} (hM : M.inGraph G = true) :
    InMatrixSpan (bipartiteEdgeSpace F G) (bipPMMatrix F M) := by
  classical
  have hmem := (BipPM.inGraph_iff G M).mp hM
  refine ⟨fun idx =>
    let p := finProdFinEquiv.symm idx
    if M.matchRight p.1 = p.2 then (1 : F) else 0, ?_⟩
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [bipartiteEdgeSpace, Equiv.symm_apply_apply, bipPMMatrix]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single (M.matchRight u)]
    · simp only [↓reduceIte, hmem u, one_mul, outerMat, Matrix.of_apply, Pi.single_apply]
      by_cases hv : M.matchRight u = v
      · simp [hv]
      · simp [hv, Ne.symm hv]
    · intro v' _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hne
    refine Finset.sum_eq_zero fun v' _ => ?_
    by_cases hG : G u' v' = true
    · simp only [hG, ↓reduceIte, outerMat, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      split_ifs with h1 h2 h3
      · subst h2; exact absurd rfl hne
      · rfl
      · rfl
      · rfl
    · simp [hG]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Two-sided inverse identity and unit determinant of `bipPMMatrix R M` over any commutative ring
`R`, witnessed by the swapped inverse matching `⟨M.matchLeft, M.matchRight, ...⟩`. -/
theorem bipPMMatrix_mul_inv_and_det_isUnit {R : Type*} [CommRing R] {n : Nat} (M : BipPM n) :
    let MInv : BipPM n := ⟨M.matchLeft, M.matchRight, M.left_right, M.right_left⟩
    bipPMMatrix R M * bipPMMatrix R MInv = 1 ∧
    bipPMMatrix R MInv * bipPMMatrix R M = 1 ∧
    IsUnit (bipPMMatrix R M).det := by
  intro MInv
  have h1 : bipPMMatrix R M * bipPMMatrix R MInv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, bipPMMatrix, MInv, Matrix.one_apply]
    rw [Finset.sum_eq_single (M.matchRight i)]
    · simp only [↓reduceIte, one_mul, M.right_left]
    · intro k _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : bipPMMatrix R MInv * bipPMMatrix R M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, bipPMMatrix, MInv, Matrix.one_apply]
    rw [Finset.sum_eq_single (M.matchLeft i)]
    · simp only [↓reduceIte, one_mul, M.left_right]
    · intro k _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨h1, h2, ?_⟩
  have hdet : (bipPMMatrix R M).det * (bipPMMatrix R MInv).det = 1 := by
    calc (bipPMMatrix R M).det * (bipPMMatrix R MInv).det
        = (bipPMMatrix R M * bipPMMatrix R MInv).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin n) (Fin n) R).det := by rw [h1]
      _ = 1 := Matrix.det_one
  exact isUnit_iff_exists_inv.mpr ⟨(bipPMMatrix R MInv).det, hdet⟩

/-- Any bipartite perfect matching `M` in `G` certifies both full commutative Edmonds rank
(`(bipPMMatrix F M).det ≠ 0`) and full Fortin–Reutenauer noncommutative rank (`IsFullNCRankFR`) for
`bipartiteEdgeSpace F G`. -/
theorem bipartitePM_implies_fullCommAndNCRank {F : Type*} [Field F] {n : Nat}
    {G : BipGraph n} {M : BipPM n} (hM : M.inGraph G = true) :
    InMatrixSpan (bipartiteEdgeSpace F G) (bipPMMatrix F M) ∧
    (bipPMMatrix F M).det ≠ 0 ∧
    IsFullNCRankFR (bipartiteEdgeSpace F G) := by
  have hspan := bipPMMatrix_inMatrixSpan (F := F) hM
  have hmul := bipPMMatrix_mul_inv_and_det_isUnit (R := F) M
  refine ⟨hspan, hmul.2.2.ne_zero, ?_⟩
  intro V
  let MInv : BipPM n := ⟨M.matchLeft, M.matchRight, M.left_right, M.right_left⟩
  let equivMap : V ≃ₗ[F] Submodule.map (bipPMMatrix F M).mulVecLin V :=
    { toFun := fun v => ⟨(bipPMMatrix F M).mulVec v.1, v.1, v.2, rfl⟩
      invFun := fun y => ⟨(bipPMMatrix F MInv).mulVec y.1, by
        rcases y.2 with ⟨v, hv, hvy⟩
        rw [← hvy]
        change (bipPMMatrix F MInv).mulVec ((bipPMMatrix F M).mulVec v) ∈ V
        rw [Matrix.mulVec_mulVec]
        change (bipPMMatrix F MInv * bipPMMatrix F M).mulVec v ∈ V
        rw [hmul.2.1, Matrix.one_mulVec]
        exact hv⟩
      left_inv := fun v => by
        ext i
        dsimp only
        rw [Matrix.mulVec_mulVec, hmul.2.1, Matrix.one_mulVec]
      right_inv := fun y => by
        ext i
        dsimp only
        rw [Matrix.mulVec_mulVec, hmul.1, Matrix.one_mulVec]
      map_add' := fun a b => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c a => by ext i; simp [Matrix.mulVec_smul] }
  have hle : Submodule.map (bipPMMatrix F M).mulVecLin V ≤
      imageSubspace (bipartiteEdgeSpace F G) V := by
    rintro y ⟨v, hv, rfl⟩
    exact inMatrixSpan_mulVec_mem hspan V hv
  have hdim_eq : Module.finrank F (Submodule.map (bipPMMatrix F M).mulVecLin V) =
      Module.finrank F V := equivMap.finrank_eq.symm
  calc Module.finrank F V
      = Module.finrank F (Submodule.map (bipPMMatrix F M).mulVecLin V) := hdim_eq.symm
    _ ≤ Module.finrank F (imageSubspace (bipartiteEdgeSpace F G) V) :=
        Submodule.finrank_mono hle

/-- **Section 1 Synthesis (`edmonds_bipartite_to_skew_separation_bridge`):**
Connects rank-1 bipartite matrix spaces (`bipartiteEdgeSpace`) and `IKQS` polynomial-time
Edmonds–Rado (`commRank = ncRank`) with partition matroid intersection (`FGT '16` / `GT '17`),
subspace-design `ncRank` (`CGGRT '26` / `AV '18`), simultaneous triangularization (`SDIT` over
`|F| ≥ n + 1` or `ℚ`, guarded at `𝔽₂`), and the non-rank-1 `3×3` skew separation over every field
and characteristic `2, 3`. -/
theorem edmonds_bipartite_to_skew_separation_bridge :
    (∀ (F : Type*) [Field F] {n : Nat} (G : BipGraph n),
      IsRankOneSpanned (bipartiteEdgeSpace F G) ∧
      ((1 ≤ n) → ∃ (M : Matrix (Fin n) (Fin n) F) (V : Submodule F (Fin n → F)),
        InMatrixSpan (bipartiteEdgeSpace F G) M ∧
        IsCShrunk (bipartiteEdgeSpace F G) V (n - M.rank) ∧
        (∀ M' : Matrix (Fin n) (Fin n) F,
          InMatrixSpan (bipartiteEdgeSpace F G) M' → M'.rank ≤ M.rank) ∧
        (∀ (d : Nat) (B : MatrixTuple F (n * n) d),
          (kronPencilEval (bipartiteEdgeSpace F G) B).rank ≤ d * M.rank)) ∧
      (∀ (M : BipPM n), M.inGraph G = true →
        InMatrixSpan (bipartiteEdgeSpace F G) (bipPMMatrix F M) ∧
        (bipPMMatrix F M).det ≠ 0 ∧
        IsFullNCRankFR (bipartiteEdgeSpace F G))) ∧
    (∀ m n : Nat, iqsTotalArithOps m n ≤ (m + 1) * n ^ 5) ∧
    (∀ {n : Nat} (G : BipGraph n) (I : Finset (Fin (n * n)))
      (hG : ∀ idx ∈ I, G ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
        ⟨idx.val % n, by
          have : 0 < n := lt_of_le_of_lt (Nat.zero_le _)
            (Nat.div_lt_of_lt_mul idx.isLt : idx.val / n < n)
          exact Nat.mod_lt _ this⟩ = true),
      (I.card = n ∧
        partitionMatroid (fun idx : Fin (n * n) =>
          ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩) I = true ∧
        partitionMatroid (fun idx : Fin (n * n) => ⟨idx.val % n, by
          have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := idx.isLt; simp [h0] at this)
          exact Nat.mod_lt _ hn⟩) I = true) ↔
      (∃ M : BipPM n, M.inGraph G = true ∧
        ∀ idx : Fin (n * n), idx ∈ I ↔
          M.matchRight ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩ = ⟨idx.val % n, by
            have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := idx.isLt; simp [h0] at this)
            exact Nat.mod_lt _ hn⟩)) ∧
    (∀ {F : Type*} [Field F] {m n : Nat}
      (_hF : Infinite F ∨ ∃ (hFin : Fintype F), n + 1 ≤ @Fintype.card F hFin)
      {A : MatrixSpace F m n} {P Q : Matrix (Fin n) (Fin n) F}
      (_hP : IsUnit P.det) (_hQ : IsUnit Q.det)
      (_hT : ∀ i : Fin m, (P * A i * Q).IsUpperTriangular),
      (∃ M : Matrix (Fin n) (Fin n) F, InMatrixSpan A M ∧ M.det ≠ 0) ↔
        (∀ k : Fin n, ∃ i : Fin m, (P * A i * Q) k k ≠ 0)) ∧
    (IsSimTriangularizable (diagF2FailTuple ℚ) ∧
      ((1 : ℚ) • diagF2FailTuple ℚ 0 + (2 : ℚ) • diagF2FailTuple ℚ 1).det = 6 ∧
      (∀ F : Type*, [Field F] → IsFullNCRankFR (diagF2FailTuple F)) ∧
      (∀ c : Fin 2 → ZMod 2,
        (c 0 • diagF2FailTuple (ZMod 2) 0 + c 1 • diagF2FailTuple (ZMod 2) 1).det = 0)) ∧
    (∀ (F : Type*) [Field F],
      ¬ IsRankOneSpanned (skew3Tuple F) ∧
      (skew3Tuple F 0).rank = 2 ∧
      (∀ M : Matrix (Fin 3) (Fin 3) F, InMatrixSpan (skew3Tuple F) M → M.rank ≤ 2) ∧
      (kronPencilEval (skew3Tuple F) (skew3WitnessB F)).rank = 6) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (∀ x : Fin 3 → R, ((skewPencil3 R).eval x).det = 0) ∧ ¬ HasCommonKernel (skewPencil3 R)) ∧
    (IsCShrunk (iqsWitnessTuple ℚ) (coordPrefixSubspace ℚ 3 2) 1 ∧
      HasShrunkSubspace (iqsWitnessTuple ℚ) ∧
      InSemiInvNullCone (iqsWitnessTuple ℚ) ∧
      (∀ (d : Nat) (B : MatrixTuple ℚ 3 d),
        (kronPencilEval (iqsWitnessTuple ℚ) B).rank ≤ 2 * d)) ∧
    ((¬ BlowupRegularAt (skew3Tuple (ZMod 2)) 1 ∧
        BlowupRegularAt (skew3Tuple (ZMod 2)) 2 ∧
        IsFullNCRankFR (skew3Tuple (ZMod 2))) ∧
      (¬ BlowupRegularAt (skew3Tuple (ZMod 3)) 1 ∧
        BlowupRegularAt (skew3Tuple (ZMod 3)) 2 ∧
        IsFullNCRankFR (skew3Tuple (ZMod 3)))) ∧
    (((allBipPM3.filter (fun M => M.inGraph k33BipGraph)).length = 6 ∧
        altCycleCirc (fun u v => (k33WeightRound1 u v : ℤ)) k33SampleC4 = 2 ∧
        (allBipPM4.filter (fun M => M.inGraph q3BipGraph)).length = 9 ∧
        q3SixC4Cycles.length = 6 ∧
        q3SixC4Cycles.all (fun C =>
          (C.posEdges.all fun e => q3BipGraph e.1 e.2) &&
          (C.negEdges.all fun e => q3BipGraph e.1 e.2) &&
          decide (altCycleCirc q3WeightMod7Int C ≠ 0)) = true ∧
        (let I : Finset (Fin 9) := {0, 4, 8}
         I.card = 3 ∧
         partitionMatroid (fun idx : Fin 9 => (⟨idx.val / 3, by omega⟩ : Fin 3)) I = true ∧
         partitionMatroid (fun idx : Fin 9 => (⟨idx.val % 3, by omega⟩ : Fin 3)) I = true)) ∧
      (k4KasteleynMat.det = 9 ∧
        ∀ s : Fin 512,
          |(k33SignMat s).det| ≤ 4 ∧
          (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) Int) (k33SignMat s)
            (-(k33SignMat s)ᵀ) 0).det ≤ 16)) ∧
    (GT17LinearMatroidIntersectionInterface → FGT16BipartiteMatchingInterface) ∧
    (∀ _h : CGGRT26SubspaceDesignNCRankInterface,
      (∀ x : Fin 3 → ℚ, ((skewPencil3 ℚ).eval x).det = 0) ∧ ¬ HasCommonKernel (skewPencil3 ℚ)) := by
  refine ⟨by
      intro F _ n G
      exact ⟨bipartiteEdgeSpace_isRankOneSpanned G,
        fun hn => ikqs_rankOne_commRank_eq_ncRank hn (bipartiteEdgeSpace F G)
          (bipartiteEdgeSpace_isRankOneSpanned G),
        fun M hM => bipartitePM_implies_fullCommAndNCRank hM⟩,
    ikqs_rankOne_poly_bound,
    by intro n G I hG; exact bipartitePM_as_partition_matroid_intersection G I hG,
    by intro F _ m n hF A P Q hP hQ hT; exact ikqs_simTriang_sdit_iff hF hP hQ hT,
    simTriang_f2_counterexample,
    fun F _ => skew3_not_rankOneSpanned_and_commRank_lt_ncRank F,
    fun R _ _ => skewPencil3_commRank_le_two_yet_ncRank_three R,
    iqsWitnessTuple_shrunk_arbitrary_field ℚ,
    witness_poschar_commRank_lt_ncRank_f2_f3,
    ⟨⟨witness_fgt16_gt17_decide.1,
      witness_fgt16_gt17_decide.2.1,
      witness_fgt16_gt17_decide.2.2.2.2.1,
      witness_fgt16_gt17_decide.2.2.2.2.2.1,
      witness_fgt16_gt17_decide.2.2.2.2.2.2.1,
      witness_fgt16_gt17_decide.2.2.2.2.2.2.2.2⟩,
     witness_av18_matrix_det_gap⟩,
    fun hgt => hgt.bipartite_embeds_in_partition_matroids,
    fun h => h.ncRank_strictly_above_commRank_witness⟩

/-! ## Section 2: Brascamp–Lieb Scaling, Null Cones, & Mulmuley `NNL` Barriers -/

/-- **Section 2 Synthesis (`blLift_nullcone_and_scaling_bridge`):**
Bridges rational Brascamp–Lieb operator scaling (`blLiftTuple`, `blLiftTuple_completelyPos_iff`,
`epsGeometricBL_of_lt_margin_implies_inBLPolytope`, `blLiftTuple_diagonal_shrink`,
`approxGeometricScaling_bl_approx`, `exists_weak_separation_of_not_inBLPolytope`, and
`bl_diag_trap_witness`) with left–right `SL_n × SL_n` semi-invariant null cones (`DM '17`,
`slLeftRight_nullcone_matches`) and `GIMOWW '20` / Mulmuley `NNL` tensor barriers. -/
theorem blLift_nullcone_and_scaling_bridge :
    (∀ {n m : Nat} {d : Fin m → Nat} (datum : BLDatum n m d) (c : Fin m → Nat) {D : Nat}
      (_hD : 0 < D) (_hc_pos : ∀ j : Fin m, 0 < c j) (hsum : ∑ j : Fin m, c j * d j = D * n),
      ((completelyPosOp (blLiftTuple datum c D hsum) 1 = (D : ℚ) • 1 ∧
        completelyPosDual (blLiftTuple datum c D hsum) 1 = (D : ℚ) • 1) ↔
          IsGeometricBL datum (fun j => (c j : ℚ) / (D : ℚ))) ∧
      (IsGeometricBL datum (fun j => (c j : ℚ) / (D : ℚ)) →
        InBLPolytope datum (fun j => (c j : ℚ) / (D : ℚ))) ∧
      (∀ V : Submodule ℚ (Fin n → ℚ),
        Module.finrank ℚ (imageSubspace (blLiftTuple datum c D hsum) (diagLiftSubspace D V)) <
          Module.finrank ℚ (diagLiftSubspace D V) ↔
        ∑ j : Fin m, c j * Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) <
          D * Module.finrank ℚ V) ∧
      (InAbstractNullCone (semiInvariantFamily ℚ _ (D * n)) (blLiftTuple datum c D hsum) ↔
        InSemiInvNullCone (blLiftTuple datum c D hsum))) ∧
    (∀ {n m : Nat} {d : Fin m → Nat} {datum : BLDatum n m d} (c : Fin m → Nat)
      {D : Nat} (_hD : 0 < D) {ε : ℚ},
      IsEpsGeometricBL datum (fun j => (c j : ℚ) / (D : ℚ)) ε →
      2 * ε * (n : ℚ) < (1 + ε) / (D : ℚ) →
      InBLPolytope datum (fun j => (c j : ℚ) / (D : ℚ))) ∧
    (∀ {n m : Nat} {d : Fin m → Nat} {datum : BLDatum n m d} {p : Fin m → ℚ},
      IsBLWeight (n := n) d p → ¬ InBLPolytope datum p →
      Nonempty (BLSeparationCertificate datum p)) ∧
    (IsBLWeight (n := 3) (fun _ => 2) blDiagTrapWeight ∧
      (∀ S : Finset (Fin 3),
        (Module.finrank ℚ (coordSubspace S) : ℚ) ≤
          ∑ j : Fin 3, blDiagTrapWeight j *
            (Module.finrank ℚ
              (Submodule.map (blDiagTrapDatum.B j).mulVecLin (coordSubspace S)) : ℚ)) ∧
      ¬ InBLPolytope blDiagTrapDatum blDiagTrapWeight ∧
      ∃ cert : BLSeparationCertificate blDiagTrapDatum blDiagTrapWeight,
        cert.rhs - ∑ j : Fin 3, cert.normal j * blDiagTrapWeight j = 1) ∧
    (∀ {n m : Nat} {d : Fin m → Nat} {B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ}
      {p : Fin m → ℝ} (gStar gApprox : Matrix (Fin n) (Fin n) ℝ)
      (LStar LApprox : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ),
      IsUnit gStar.det → (∀ j : Fin m, IsUnit (LStar j).det) →
      IsRealGeometricBL (fun j => LStar j * B j * gStar) p →
      ∀ {ε : ℝ}, 0 ≤ ε →
      (1 + ε)⁻¹ * (gStar.det ^ 2 * ∏ j : Fin m, ((LStar j).det ^ 2) ^ (p j)) ≤
        (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j)) →
      (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j)) ≤
        (1 + ε) * (gStar.det ^ 2 * ∏ j : Fin m, ((LStar j).det ^ 2) ^ (p j)) →
      (∀ A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ, (∀ j, (A j).PosDef) →
        ∏ j : Fin m, (A j).det ^ (p j) ≤
          (1 + ε) * (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j)) *
            (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det) ∧
      (∀ A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ, (∀ j, (A j).PosDef) →
        (1 + ε)⁻¹ * (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j))⁻¹ *
            (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹ ≤
          ∏ j : Fin m, (A j).det ^ (p j))) ∧
    ((¬ BlowupRegularAt (skew3Tuple ℚ) 1 ∧
        BlowupRegularAt (skew3Tuple ℚ) (dmMaxBlowupDim 3) ∧
        3 * dmMaxBlowupDim 3 = dmDegreeBound 3 ∧
        dmDegreeBound 3 = 6) ∧
      ((∀ dec : (n : Nat) → Hypergraph3 n → Bool,
          DecidesST3NullCone dec → ∀ (n : Nat) (H : Hypergraph3 n),
            dec n H = true ↔ HasPerfect3DM H) ∧
        (InVNP ℚ (gimowwPfaffianKFamily ℚ) ∧
          (¬ InVP ℚ (permanentFamily ℚ) → ¬ HasSuccinctSLInvariantGenerators ℚ))) ∧
      (∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N,
        c * (3 * n + 1) ^ k < cubicNullConeLowerBound n ∧
        c * (3 * n + 1) ^ k < tensor3NullConeLowerBound n ∧
        (∀ {V R : Type*} [Zero R] (I : Set (V → R)) (degOf : (V → R) → Nat),
          (∃ v : V, ¬ InAbstractNullCone I v ∧
            ∀ f ∈ I, degOf f < cubicNullConeLowerBound n → f v = 0) →
          ¬ HasBoundedDegreeHSOP I degOf (c * (3 * n + 1) ^ k))) ∧
      (∀ {V R : Type*} [Zero R] {I : Set (V → R)} {hs : List (V → R)},
        IsHSOP I hs →
        (∀ pts : List V, IsExplicitHittingSet I pts →
          ∀ h ∈ hs, (∀ v ∈ pts, h v = 0) → ∀ v : V, h v = 0) ∧
        (∀ v : V, (∃ h ∈ hs, h v ≠ 0) → ¬ InAbstractNullCone I v))) := by
  refine ⟨by
      intro n m d datum c D hD hc_pos hsum
      exact ⟨blLiftTuple_completelyPos_iff datum c hD hc_pos hsum,
        geometricBL_implies_inBLPolytope,
        fun V => blLiftTuple_diagonal_shrink datum c hD hsum V,
        slLeftRight_nullcone_matches _⟩,
    by
      intro n m d datum c D hD ε heps hgap
      exact epsGeometricBL_of_lt_margin_implies_inBLPolytope c hD heps hgap,
    fun hwt hnot => exists_weak_separation_of_not_inBLPolytope hwt hnot,
    bl_diag_trap_witness,
    by
      intro n m d B p gS gA LS LA hgS hLS hgeo ε hε hlow hhigh
      exact approxGeometricScaling_bl_approx gS gA LS LA hgS hLS hgeo hε hlow hhigh,
    ⟨skew3_hits_dm_bound_sharply ℚ,
     gimoww_both_counterexamples_guardrail ℚ,
     mulmuley_nnl_no_poly_degree_hsop_for_tensors,
     fun hhs => mulmuley_nnl_hitting_set_duality hhs⟩⟩

/-! ## Section 3: `GMOW '19` Tensor Flattenings, `EGOW '20` Collapse, & Natural Proofs -/

/-- **Section 3 Synthesis (`gmow_egow_tensor_flattening_bridge`):**
Unifies `GMOW '19` symbolic-rank barriers for `k > 2` flattenings over algebraically closed
characteristic-zero fields (`gmow_k3_d4_barrier`), the `ZMod p` Frobenius evaluation-vs-polynomial
trap (`gmow_posChar_eval_vs_poly_trap`), `EGOW '20` linear-rank limits on 3-tensors
(`linear_rank_cannot_approx_3tensor_rank`, `rankBarriers_honest_open_scope`), and the
algebraic natural-proofs boundary (`five_barriers_p_vs_np_and_vp_synthesis`,
`singleton_diagProd_useful_yet_evades_alg_natural_proof`). -/
theorem gmow_egow_tensor_flattening_bridge :
    (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
      {r n m R_gen : Nat} (_hn : 1 ≤ n) (_hgen : 4 * R_gen * n < n ^ 4)
      (tr : GMOWNumericToSymbolicTransfer F 4 3 r)
      (Φ : KTensorFlattening F 4 n 3 m) (_hnum : IsNumericBoundedKTensorRank Φ r),
      (∀ T : TensorSpace F 4 n, HasTensorRankAtMost (Φ T) (tr.symBound * 81 * n ^ 2)) ∧
      (∃ T_hard : TensorSpace F 4 n, ¬ HasTensorRankAtMost T_hard R_gen)) ∧
    (∀ (p : Nat) [Fact p.Prime],
      (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 ∧
      (∀ x : ZMod p, (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval x = 0)) ∧
    (∀ (F : Type) {I J : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {n c K : Nat} (_hn : 1 ≤ n) (_hgap : 3 * (K * ((6 * n + 2) * c)) * n < n ^ 3)
      (_hF : Infinite F ∨ ∃ (hFin : Fintype F), c + 2 ≤ @Fintype.card F hFin)
      (M : LinearRankMeasure F (TensorSpace F 3 n) I J)
      (_hM : ∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ c),
      ∃ T : TensorSpace F 3 n,
        M.rank T ≤ (6 * n + 2) * c ∧ ¬ HasTensorRankAtMost T (K * ((6 * n + 2) * c))) ∧
    (∀ (F : Type) [Field F] [Infinite F] [DecidableEq F]
      (n d r : Nat) (_hn : 1 ≤ n) (_hr : 1 ≤ r) (_hgap3 : 3 * r * n < n ^ 3),
      (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : LinearRankMeasure F (TensorSpace F 3 n) I J) (c : Nat),
        (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ c) →
        ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * c) ∧
      (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : LinearRankMeasure F (HomogPolySpace F n d) I J) (c : Nat),
        (∀ v : Fin d → (Fin n → F), M.rank (homogProdMultilinear F n d v) ≤ c) →
        ∀ f : HomogPolySpace F n d,
          M.rank f ≤ 2 * c * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s))) ∧
    (∀ {k d p r : Nat} [Fact p.Prime] (_hk : 1 ≤ k) (_hd : 2 * k ≤ d) (_hr : r < 2 ^ k)
      (_hp : 3 ≤ p) {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
      D ≠ 0 → D.totalDegree ≤ p - 2 →
      (∀ P ∈ PNP.AlgebraicNaturalProofs.SetMultilinearSizeClass (ZMod p) k r,
        P ≠ diagProdPoly k (ZMod p)) ∧
      ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
          MvPolynomial.eval c D ≠ 0 →
          polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))) := by
  refine ⟨by
      intro F _ _ _ r n m R_gen hn hgen tr Φ hnum
      exact gmow_k3_d4_barrier hn hgen tr Φ hnum,
    fun p _ => gmow_posChar_eval_vs_poly_trap p,
    by
      intro F I J _ _ _ _ _ n c K hn hgap hF M hM
      exact linear_rank_cannot_approx_3tensor_rank hn hgap hF M hM,
    by
      intro F _ _ _ n d r hn hr hgap3
      exact ⟨(rankBarriers_honest_open_scope F n d r hn hr hgap3).1,
        (rankBarriers_honest_open_scope F n d r hn hr hgap3).2.1⟩,
    by
      intro k d p r _ hk hd hr hp D hD hdeg
      exact PNP.AlgebraicNaturalProofs.singleton_diagProd_useful_yet_evades_alg_natural_proof
        hk hd hr hp hD hdeg⟩

/-! ## Section 4: Dieudonné `degDet`, `L^♮`-Convexity, & Fractional Matroid Parity -/

/-- Left-block projection `p_i = x_i` (`i : Fin n`) of a `(2n)`-variable scaling vector. -/
def polyScalingLeft {n : Nat} (x : Fin (n + n) → Int) : Fin n → Int :=
  fun i => x (Fin.castAdd n i)

/-- Negated right-block projection `q_j = -x_{n + j}` (`j : Fin n`), converting additive
`deg M_{ij} ≤ p_i + q_j` into difference constraints `deg M_{ij} ≤ x_i - x_{n + j}`. -/
def polyScalingRight {n : Nat} (x : Fin (n + n) → Int) : Fin n → Int :=
  fun j => -x (Fin.natAdd n j)

open Classical in
/-- Extended-valued polynomial-matrix scaling objective on `ℤ^{2n}` sending `(p, -q)` to
`scalingPot p q = ∑ p_i + ∑ q_j` when `IsValidPolyScaling M p q` holds, and `⊤` otherwise. -/
noncomputable def polyScalingPotLNat {F : Type*} [CommRing F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) (Polynomial F)) (x : Fin (n + n) → Int) : WithTop Int :=
  if IsValidPolyScaling M (polyScalingLeft x) (polyScalingRight x) then
    (scalingPot (polyScalingLeft x) (polyScalingRight x) : WithTop Int)
  else ⊤

open Classical in
private theorem polyScalingPotLNat_eq_coe {F : Type*} [CommRing F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) (Polynomial F)} {x : Fin (n + n) → Int}
    (hx : IsValidPolyScaling M (polyScalingLeft x) (polyScalingRight x)) :
    polyScalingPotLNat M x =
      (scalingPot (polyScalingLeft x) (polyScalingRight x) : WithTop Int) := by
  dsimp only [polyScalingPotLNat]
  exact ite_eq_left_iff.mpr fun h => absurd hx h

open Classical in
private theorem polyScalingPotLNat_eq_top {F : Type*} [CommRing F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) (Polynomial F)} {x : Fin (n + n) → Int}
    (hx : ¬ IsValidPolyScaling M (polyScalingLeft x) (polyScalingRight x)) :
    polyScalingPotLNat M x = ⊤ := by
  dsimp only [polyScalingPotLNat]
  exact ite_eq_right_iff.mpr fun h => absurd h hx

/-- **`L^♮`-Convexity of Dieudonné / Polynomial-Matrix Scaling (`polyScalingPotLNat_isLNatConvex`):**
Under the sign flip `(p, q) ↦ (p, -q)`, the potential `polyScalingPotLNat M` is unconditionally
`L^♮`-convex (`IsLNatConvex`) on `ℤ^{2n}` for every square polynomial matrix `M`, connecting
`Hirai '19` / `Hamada–Hirai '21` / `Oki '20/'23` scaling algorithms directly to `Murota '98`'s
discrete convex analysis framework. -/
theorem polyScalingPotLNat_isLNatConvex {F : Type*} [CommRing F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) (Polynomial F)) :
    IsLNatConvex (polyScalingPotLNat M) := by
  classical
  intro x y α _hα
  by_cases hx : IsValidPolyScaling M (polyScalingLeft x) (polyScalingRight x)
  · by_cases hy : IsValidPolyScaling M (polyScalingLeft y) (polyScalingRight y)
    · let u : Fin (n + n) → Int := zSup (fun k => x k - α) y
      let v : Fin (n + n) → Int := zInf x (fun k => y k + α)
      have hu : IsValidPolyScaling M (polyScalingLeft u) (polyScalingRight u) := by
        intro i j hij
        have hxij := hx i j hij
        have hyij := hy i j hij
        dsimp only [polyScalingLeft, polyScalingRight] at hxij hyij ⊢
        change ((M i j).natDegree : Int) ≤ u (Fin.castAdd n i) + -u (Fin.natAdd n j)
        have hl1 : x (Fin.castAdd n i) - α ≤ u (Fin.castAdd n i) := le_max_left _ _
        have hl2 : y (Fin.castAdd n i) ≤ u (Fin.castAdd n i) := le_max_right _ _
        rcases max_choice (x (Fin.natAdd n j) - α) (y (Fin.natAdd n j)) with hr | hr
        · have hru : u (Fin.natAdd n j) = x (Fin.natAdd n j) - α := hr
          omega
        · have hru : u (Fin.natAdd n j) = y (Fin.natAdd n j) := hr
          omega
      have hv : IsValidPolyScaling M (polyScalingLeft v) (polyScalingRight v) := by
        intro i j hij
        have hxij := hx i j hij
        have hyij := hy i j hij
        dsimp only [polyScalingLeft, polyScalingRight] at hxij hyij ⊢
        change ((M i j).natDegree : Int) ≤ v (Fin.castAdd n i) + -v (Fin.natAdd n j)
        have hr1 : v (Fin.natAdd n j) ≤ x (Fin.natAdd n j) := min_le_left _ _
        have hr2 : v (Fin.natAdd n j) ≤ y (Fin.natAdd n j) + α := min_le_right _ _
        rcases min_choice (x (Fin.castAdd n i)) (y (Fin.castAdd n i) + α) with hl | hl
        · have hlv : v (Fin.castAdd n i) = x (Fin.castAdd n i) := hl
          omega
        · have hlv : v (Fin.castAdd n i) = y (Fin.castAdd n i) + α := hl
          omega
      have hpot : scalingPot (polyScalingLeft u) (polyScalingRight u) +
          scalingPot (polyScalingLeft v) (polyScalingRight v) =
          scalingPot (polyScalingLeft x) (polyScalingRight x) +
          scalingPot (polyScalingLeft y) (polyScalingRight y) := by
        have hsum_k : ∀ k : Fin (n + n), u k + v k = x k + y k := fun k => by
          change max (x k - α) (y k) + min (x k) (y k + α) = x k + y k
          omega
        have haddL : (∑ i : Fin n, polyScalingLeft u i) + (∑ i : Fin n, polyScalingLeft v i) =
            (∑ i : Fin n, polyScalingLeft x i) + (∑ i : Fin n, polyScalingLeft y i) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => hsum_k (Fin.castAdd n i)
        have haddR : (∑ j : Fin n, polyScalingRight u j) + (∑ j : Fin n, polyScalingRight v j) =
            (∑ j : Fin n, polyScalingRight x j) + (∑ j : Fin n, polyScalingRight y j) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hkj := hsum_k (Fin.natAdd n j)
          dsimp only [polyScalingRight]
          omega
        simp only [scalingPot]
        omega
      change polyScalingPotLNat M u + polyScalingPotLNat M v ≤
        polyScalingPotLNat M x + polyScalingPotLNat M y
      rw [polyScalingPotLNat_eq_coe hu, polyScalingPotLNat_eq_coe hv,
        polyScalingPotLNat_eq_coe hx, polyScalingPotLNat_eq_coe hy,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe, hpot]
    · rw [polyScalingPotLNat_eq_top hy, WithTop.add_top]
      exact le_top
  · rw [polyScalingPotLNat_eq_top hx, WithTop.top_add]
    exact le_top

/-- **Local-Implies-Global & Tight Dual Optimality for `degDet`
(`polyScaling_local_eq_global_degDet`):**
Because `polyScalingPotLNat M` is `L^♮`-convex, Murota's local optimality criterion on `{0,1}`
indicator steps (`IsLocallyLNatMinimal`) yields **global dual optimality** across all polynomial
scalings (`IsGloballyMinimal`), and whenever the leading coefficient matrix `leadCoeffMat` is
nonsingular (`0 ≤ scalingPot`), its objective equals `(M.det).natDegree` exactly. -/
theorem polyScaling_local_eq_global_degDet {F : Type*} [CommRing F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) (Polynomial F)) (x : Fin (n + n) → Int)
    (hloc : IsLocallyLNatMinimal (polyScalingPotLNat M) x) :
    IsGloballyMinimal (polyScalingPotLNat M) x ∧
    (∀ (_hnonneg : 0 ≤ scalingPot (polyScalingLeft x) (polyScalingRight x))
      (_hlead : (leadCoeffMat M (polyScalingLeft x) (polyScalingRight x)).det ≠ 0),
      IsValidPolyScaling M (polyScalingLeft x) (polyScalingRight x) ∧
      M.det ≠ 0 ∧
      ((M.det).natDegree : Int) = scalingPot (polyScalingLeft x) (polyScalingRight x)) := by
  have hglob : IsGloballyMinimal (polyScalingPotLNat M) x :=
    ((polyScalingPotLNat_isLNatConvex M).locallyOptimal_iff_globallyOptimal x).mp hloc
  refine ⟨hglob, fun hnonneg hlead => ?_⟩
  have hval : IsValidPolyScaling M (polyScalingLeft x) (polyScalingRight x) := by
    by_contra hnot
    have htop : polyScalingPotLNat M x = ⊤ := polyScalingPotLNat_eq_top hnot
    exact hglob.1 htop
  exact ⟨hval, tight_dual_scaling_eq_degDet hval hnonneg hlead⟩

/-- **Section 4 Synthesis (`dieudonne_murota_frac_parity_bridge`):**
Assembles the discrete valuation skew field (`ratFuncDVSF`), `L^♮`-convex polynomial scaling and
Murota's valuated matroid intersection / Fenchel duality, unimodular descent & submodularity of
`imageSubspace`, the `4×4` `col-deg = 6 → degDet = 0` skew pencil witness, and `HIOS '24`
fractional linear matroid parity `2ν* = ncRank` duality (`skew3`, `ZMod 2`, and `DM` degree bound
sharpness). -/
theorem dieudonne_murota_frac_parity_bridge :
    (∀ (F : Type*) [Field F] (f : RatFunc F), f ≠ 0 →
      ∃ (k : Int) (u : RatFunc F), (ratFuncDVSF F).val u = (0 : Int) ∧
        f = u * (ratFuncDVSF F).uniformizer ^ k) ∧
    (∀ {F : Type*} [CommRing F] {n : Nat} (M : Matrix (Fin n) (Fin n) (Polynomial F))
      (x : Fin (n + n) → Int),
      IsLNatConvex (polyScalingPotLNat M) ∧
      (IsLocallyLNatMinimal (polyScalingPotLNat M) x ↔
        IsGloballyMinimal (polyScalingPotLNat M) x)) ∧
    (∀ {n : Nat} (M₁ M₂ : ValuatedMatroid n ℤ) {Bstar : Finset (Fin n)} {v1 v2 : ℤ},
      M₁.val Bstar = ↑v1 → M₂.val Bstar = ↑v2 →
      (∀ B : Finset (Fin n), M₁.val B + M₂.val B ≤ M₁.val Bstar + M₂.val Bstar) →
      ∃ p : Fin n → ℤ,
        IsGloballyOptimal (M₁.tilt p) Bstar ∧ IsGloballyOptimal (M₂.tilt (fun i => -p i)) Bstar) ∧
    (∀ {F : Type*} [Field F] {m n : Nat} (A : MatrixSpace F m n) (U W : Submodule F (Fin n → F)),
      Module.finrank F (imageSubspace A (U ⊔ W)) +
        Module.finrank F (imageSubspace A (U ⊓ W)) ≤
      Module.finrank F (imageSubspace A U) + Module.finrank F (imageSubspace A W)) ∧
    (∀ {F : Type*} [CommRing F] {n : Nat} {M : Matrix (Fin n) (Fin n) (Polynomial F)}
      {p q : Fin n → Int} (_hval : IsValidPolyScaling M p q)
      {I J : Finset (Fin n)} (_hlt : J.card < I.card)
      (_hzero : ∀ i ∈ I, ∀ j ∉ J, leadCoeffMat M p q i j = 0),
      let p' : Fin n → Int := fun i => if i ∈ I then p i - 1 else p i
      let q' : Fin n → Int := fun j => if j ∈ J then q j + 1 else q j
      IsValidPolyScaling M p' q' ∧
      scalingPot p' q' + ((I.card - J.card : Nat) : Int) = scalingPot p q ∧
      scalingPot p' q' < scalingPot p q) ∧
    (∀ (R : Type*) [CommRing R] [Nontrivial R],
      (∑ j : Fin 4, Finset.univ.sup (fun i : Fin 4 => (skew4Deg6Pencil R i j).natDegree) = 6) ∧
      (∀ p q : Fin 4 → Int, IsValidPolyScaling (skew4Deg6Pencil R) p q → 4 ≤ scalingPot p q) ∧
      ((skew4CongruenceG R).det = 1) ∧
      (skew4CongruenceG R * skew4Deg6Pencil R * (skew4CongruenceG R)ᵀ =
        (skew4ReducedConst R).map Polynomial.C) ∧
      ((skew4Deg6Pencil R).det = 1 ∧ (skew4Deg6Pencil R).det.natDegree = 0)) ∧
    ((skew4ReducedConst (ZMod 2)).det = 1 ∧
      ∀ t : ZMod 2,
        (!![0, 1, t, 1;
            -1, 0, t ^ 2, t;
            -t, -(t ^ 2), 0, 1;
            -1, -t, -1, 0] : Matrix (Fin 4) (Fin 4) (ZMod 2)).det = 1) ∧
    (∀ {R : Type*} [CommRing R] {A : Matrix (Fin 4) (Fin 4) R},
      IsSkewSymm A → (pfaffian4 A) ^ 2 = A.det) ∧
    (∀ {F : Type*} [Field F] {m n : Nat} (P : LinearParityInstance F m n) {y : Fin m → ℚ},
      IsFracParityMatching P y → ∀ U : Submodule F (Fin n → F),
      2 * (∑ k : Fin m, y k) ≤
        ((n - Module.finrank F U + Module.finrank F (imageSubspace (parityTuple P) U) : Nat) : ℚ)) ∧
    ((∀ R : Type*, [CommRing R] → parityTuple (k3ParityInstance R) = skew3Tuple R) ∧
      ((∀ B : MatrixTuple (ZMod 2) 3 1,
          semiInvariantDet (parityTuple (k3ParityInstance (ZMod 2))) B = 0) ∧
        BlowupRegularAt (parityTuple (k3ParityInstance (ZMod 2))) 2 ∧
        (∀ M : Finset (Fin 3), IsIntegralParityMatching (k3ParityInstance (ZMod 2)) M → M.card ≤ 1) ∧
        IsFracParityMatching (k3ParityInstance (ZMod 2)) ![1 / 2, 1 / 2, 1 / 2] ∧
        (2 * ∑ k : Fin 3, (![(1 / 2 : ℚ), 1 / 2, 1 / 2] k)) = 3 ∧
        skew3BlowupCheckZMod 2 = true)) ∧
    ((∀ x₀ x₁ : Fin 3, -2 ≤ fenchelDemoF x₀ x₁ + fenchelDemoH x₀ x₁) ∧
      (fenchelDemoF ⟨1, by decide⟩ ⟨0, by decide⟩ + fenchelDemoH ⟨1, by decide⟩ ⟨0, by decide⟩ = -2) ∧
      (∀ x₀ x₁ : Fin 3, 3 * (x₀.val : Int) + 1 * (x₁.val : Int) - fenchelDemoF x₀ x₁ ≤ 2) ∧
      (3 * (1 : Int) + 1 * (0 : Int) - fenchelDemoF ⟨1, by decide⟩ ⟨0, by decide⟩ = 2) ∧
      (∀ x₀ x₁ : Fin 3, -3 * (x₀.val : Int) - 1 * (x₁.val : Int) - fenchelDemoH x₀ x₁ ≤ 0) ∧
      (∀ k : Fin 7,
        -(max 0 (2 * ((k.val : Int) - 3) - 1)) -
          (max 0 (-2 * ((k.val : Int) - 3) + 1)) ≤ -1)) := by
  refine ⟨fun F _ f hf => (ratFuncDVSF F).unit_mul_uniformizer_pow hf,
    by
      intro F _ n M x
      exact ⟨polyScalingPotLNat_isLNatConvex M,
        (polyScalingPotLNat_isLNatConvex M).locallyOptimal_iff_globallyOptimal x⟩,
    by
      intro n M₁ M₂ Bstar v1 v2 h1 h2 hmax
      exact valuated_matroid_intersection_duality M₁ M₂ h1 h2 hmax,
    imageSubspace_finrank_submodular,
    by
      intro F _ n M p q hval I J hlt hzero
      exact unimodular_scaling_descent hval hlt hzero,
    fun R _ _ => skew4Deg6_witness R,
    skew4Deg6_eval_zmod2_decide,
    by intro R _ A hskew; exact pfaffian4_sq_eq_det hskew,
    by intro F _ m n P y hy U; exact fracParity_two_mul_le_shrunk P hy U,
    ⟨fun R _ => parityTuple_k3_eq_skew3 R, k3_fracParity_zmod2_witness⟩,
    witness_murota_fenchel_choice_free⟩

/-! ## Section 5: Unified Synthesis Across Complexity Barriers -/

section GrandSynthesis

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Grand Synthesis (`symbolicRank_bl_dieudonne_grand_synthesis`):**
Unites the four algebraic/combinatorial rank & scaling pillars constructed in this atlas
(`edmonds_bipartite_to_skew_separation_bridge`, `blLift_nullcone_and_scaling_bridge`,
`gmow_egow_tensor_flattening_bridge`, `dieudonne_murota_frac_parity_bridge`) with the repository's
global algebraic and Boolean complexity barrier panoramas
(`PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis`,
`PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem symbolicRank_bl_dieudonne_grand_synthesis [Entailment.Consistent Peano] :
    (∀ (F : Type*) [Field F] {n : Nat} (G : BipGraph n) (M : BipPM n),
      M.inGraph G = true →
      IsRankOneSpanned (bipartiteEdgeSpace F G) ∧
      InMatrixSpan (bipartiteEdgeSpace F G) (bipPMMatrix F M) ∧
      (bipPMMatrix F M).det ≠ 0 ∧
      IsFullNCRankFR (bipartiteEdgeSpace F G)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (∀ x : Fin 3 → R, ((skewPencil3 R).eval x).det = 0) ∧
      ¬ HasCommonKernel (skewPencil3 R) ∧
      ¬ BlowupRegularAt (skew3Tuple R) 1 ∧
      BlowupRegularAt (skew3Tuple R) (dmMaxBlowupDim 3)) ∧
    (¬ InBLPolytope blDiagTrapDatum blDiagTrapWeight ∧
      ∃ cert : BLSeparationCertificate blDiagTrapDatum blDiagTrapWeight,
        cert.rhs - ∑ j : Fin 3, cert.normal j * blDiagTrapWeight j = 1) ∧
    (∀ (F : Type) [CommRing F] {n : Nat} (M : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsLNatConvex (polyScalingPotLNat M)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ (L : List Bool → Bool),
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨by
      intro F _ n G M hM
      have hfull := bipartitePM_implies_fullCommAndNCRank (F := F) hM
      exact ⟨bipartiteEdgeSpace_isRankOneSpanned G, hfull.1, hfull.2.1, hfull.2.2⟩,
    by
      intro R _ _
      have hsk := skewPencil3_commRank_le_two_yet_ncRank_three R
      have hdm := skew3_hits_dm_bound_sharply R
      exact ⟨hsk.1, hsk.2, hdm.1, hdm.2.1⟩,
    ⟨bl_diag_trap_witness.2.2.1, bl_diag_trap_witness.2.2.2⟩,
    by intro F _ n M; exact polyScalingPotLNat_isLNatConvex M,
    ⟨hpan.1.1.1, h5.1.1.1, hfour.2.1.1⟩⟩

end GrandSynthesis

end PNP.SymbolicRankBrascampLiebAndDieudonneAtlas
