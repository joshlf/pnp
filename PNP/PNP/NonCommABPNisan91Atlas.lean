/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.BenOrCleveWidth3ABPEquivalence
import PNP.ValiantPermanentAssembly
import PNP.ROABPAndEvalDimensionCore

/-!
# Non-Commutative Algebraic Branching Programs & Nisan (1991) Synthesis Atlas

This atlas integrates our four-module formalization of Noam Nisan's *STOC 1991* theory
(*Lower bounds for non-commutative computation*, pp. 410–418) with the surrounding commutative
algebraic complexity, branching-program, and proof-complexity landscape:

1. **Pillar I — Non-Commutative Formula-to-ABP Compilation & Exact Rank Characterization
   (`PNP.Nisan91NonCommABPCore`, `PNP.Nisan91ExactRankCharCore`):**
   - Free associative algebra `NCPoly F n`, Nisan's `k`-th coefficient matrix `nisanMat f d k`,
     layered `NCABP F n d`, and binary non-commutative formulas `NCFormula F n` with sharp
     homogeneous formula-to-ABP compilation `ncFormula_to_ncABP_of_isHomog` (`size ≤ (d + 1) * s`).
   - Exact rank characterization (`nisan91_exact_rank_characterization`, Theorem 1 of Nisan 1991)
     over **every** field `F`: layerwise lower bound `(nisanMat f d k).rank ≤ B.width k`,
     constructive row-space converse `nisanMinABP F f d` attaining exact width `(nisanMat f d k).rank`,
     and exact identity `minNCABPSize F d f = ∑_{k=0}^d (nisanMat f d k).rank`.

2. **Pillar II — Exponential Lower Bounds & Commutative vs. Non-Commutative Separations
   (`PNP.Nisan91ExpDetPermLowerBoundTheorem`):**
   - Exact palindrome rank `(nisanMat (ncPal F n m) (2 * m) m).rank = n ^ m`, forcing `NCABP`
     size `≥ n ^ m` and `NCFormula` size `≥ n ^ m / (2 * m + 1)`, whereas its commutative image
     equals `(∑_i X_i^2)^m` and is computed by `commPalFormula F n m` of size `O(m · n)`.
   - Exact layer-`k` rank `Nat.choose n k` and exact minimum ABP size `2 ^ n` (matched by the
     explicit subset-DP `NCABP` `subsetDPABP`) for **both** the non-commutative determinant
     `ncDet F n` and non-commutative permanent `ncPerm F n`, yielding unconditional `2^n / (n + 1)`
     non-commutative formula lower bounds over **every** field `F`.

3. **Pillar III — Exact Abelianization Bridges to Valiant's Permanent (`VNP`) & `Matrix.det`
   (`PNP.IdealProofSystemAndValiant`, `PNP.ValiantPermanentAssembly`):**
   - Proves `ncToMvPoly_ncPerm_eq_permanentFamily`: abelianizing `ncPerm R n` yields literally
     `(permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X` (which lies in `VNP` via
     `permanent_in_vnp` and encodes `#SAT` via `valiant_threeCNF_permanentFamily_eq`).
   - Proves `ncToMvPoly_ncDet_eq_matrix_det`: abelianizing `ncDet R n` yields literally
     `Matrix.det` of the generic `n × n` variable matrix, highlighting the stark contrast between
     non-commutative hardness (`2^n` exact ABP size over every field) and commutative tractability
     (Berkowitz / Bird determinant algorithms placing commutative `Det` in `VP`).

4. **Pillar IV — Unified Branching-Program & Algebraic-Chasm Comparison
   (`PNP.ROABPAndEvalDimensionCore`, `PNP.BenOrCleveWidth3ABPEquivalence`,
   `PNP.AlgebraicChasmAndVPBarrierAtlas`):**
   - Pairs Nisan's exact non-commutative layered `NCABP` rank characterization with:
     * commutative `ROABP` evaluation-dimension exponential width lower bounds
       (`roabp_exp_width_lower_bound`, `nisan_roabp_width_ge_evalMatrix_rank`),
     * Ben-Or–Cleve's constant-width-3 characterization of `VF` over arbitrary rings
       (`ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP`), and
     * the commutative `VP` vs. `VNP` chasm and barrier atlas (`vp_ne_vnp_conditional_chasm_suite`,
       `algebraic_chasm_and_vp_vnp_horizon_atlas`).
-/

namespace PNP.NonCommABPNisan91Atlas

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.IdealProofSystem
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.ValiantPermanentSelfReduce (ThreeCNF flatMat satCount3)
open PNP.ValiantPermanentAssembly
open PNP.ROABPAndEvalDimension

/-! ## Section 1: Exact Abelianization Bridges to `permanentFamily` and `Matrix.det` -/

/-- `matVarIdx n r c` agrees definitionally with `IdealProofSystem.matEntryIdx n r c`. -/
theorem matVarIdx_eq_matEntryIdx (n : Nat) (r c : Fin n) :
    matVarIdx n r c = matEntryIdx n r c := rfl

/-- Helper: product over `List.finRange n` equals `∏ i : Fin n, g i`. -/
private theorem list_finRange_prod {M : Type*} [CommMonoid M] (n : Nat) (g : Fin n → M) :
    ((List.finRange n).map g).prod = ∏ i : Fin n, g i := by
  have hof : (List.finRange n).map g = List.ofFn g := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hof]
  clear hof
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

/-- **Exact Abelianization of `ncPerm` (`ncToMvPoly_ncPerm_eq_permanentFamily`):**
Over every commutative ring `R` and every `n : Nat`, the commutative image `ncToMvPoly (ncPerm R n)`
equals `(permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X` identically. -/
theorem ncToMvPoly_ncPerm_eq_permanentFamily (R : Type) [CommRing R] (n : Nat) :
    ncToMvPoly (ncPerm R n) =
      (permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X := by
  classical
  rw [ncPerm, map_sum]
  have hLHS :
      (∑ σ : Equiv.Perm (Fin n), ncToMvPoly (ncMonomial (List.ofFn (permWord n σ)) (1 : R))) =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, (MvPolynomial.X (matEntryIdx n i (σ i)) : MvPolynomial (Fin (n * n)) R) := by
    congr 1; funext σ
    rw [ncToMvPoly_ncMonomial, map_one, one_mul]
    have hmap : (List.ofFn (permWord n σ)).map (MvPolynomial.X (R := R)) =
        (List.finRange n).map (fun i => MvPolynomial.X (matEntryIdx n i (σ i))) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [permWord, matVarIdx_eq_matEntryIdx]
    rw [hmap, list_finRange_prod]
  rw [hLHS]
  change _ = ((allPermFns n).map fun σ =>
    ((List.finRange n).map fun i =>
      (MvPolynomial.X (matEntryIdx n i (σ i)) : MvPolynomial (Fin (n * n)) R)).prod).sum
  have hnodup : (allPermFns n).Nodup := (mem_allPermFns_iff_bijective (n := n) id).2
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    rw [List.mem_toFinset]
    exact (mem_allPermFns_iff_bijective (n := n) (σ : Fin n → Fin n)).1.mpr σ.bijective
  · intro σ₁ _ σ₂ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    rw [List.mem_toFinset] at hf
    have hbij : Function.Bijective f := (mem_allPermFns_iff_bijective (n := n) f).1.mp hf
    exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro σ _
    exact (list_finRange_prod n (fun i =>
      (MvPolynomial.X (matEntryIdx n i (σ i)) : MvPolynomial (Fin (n * n)) R))).symm

/-- Generic `n × n` matrix of commuting variables `MvPolynomial.X (matVarIdx n r c)`. -/
noncomputable def genericVarMatrix (R : Type*) [CommRing R] (n : Nat) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) R) :=
  Matrix.of fun r c => MvPolynomial.X (matVarIdx n r c)

/-- **Exact Abelianization of `ncDet` (`ncToMvPoly_ncDet_eq_matrix_det`):**
Over every commutative ring `R` and every `n : Nat`, the commutative image `ncToMvPoly (ncDet R n)`
equals `(genericVarMatrix R n).det` identically. -/
theorem ncToMvPoly_ncDet_eq_matrix_det (R : Type*) [CommRing R] (n : Nat) :
    ncToMvPoly (ncDet R n) = (genericVarMatrix R n).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply, ncDet, map_sum]
  congr 1; funext σ
  rw [ncToMvPoly_ncMonomial]
  have hmap : (List.ofFn (permWord n σ)).map (MvPolynomial.X (R := R)) =
      (List.finRange n).map (fun i => (genericVarMatrix R n)ᵀ (σ i) i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [permWord, genericVarMatrix]
  rw [hmap, list_finRange_prod]
  have hsign : MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (n * n)) R) := by
    simp
  rw [hsign]
  rw [Units.smul_def, zsmul_eq_mul]

/-! ## Section 2: Master Synthesis — `noncomm_abp_nisan91_atlas` -/

/-- **Non-Commutative ABP & Nisan (1991) Master Synthesis Atlas (`noncomm_abp_nisan91_atlas`):**
Unites all four pillars of the non-commutative algebraic branching program formalization and its
bridges to commutative algebraic complexity in one verified theorem:
1. **Pillar I (Exact Rank Characterization, Nisan 1991 Theorem 1):** over every field `F`, every
   homogeneous degree-`d` polynomial `f : NCPoly F n` satisfies layerwise rank lower bounds,
   admits an exact-width constructive `NCABP`, satisfies
   `minNCABPSize F d f = ∑_{k=0}^d (nisanMat f d k).rank`, and obeys the non-commutative formula
   rank lower bound `∑_k rank(M_k) ≤ (d + 1) * φ.size`.
2. **Pillar II (Exponential Lower Bounds & Commutative/Non-Commutative Separation):**
   - `ncPal F n m` has middle rank `n ^ m`, forcing `≥ n ^ m` `NCABP` size and `≥ n ^ m / (2m+1)`
     `NCFormula` size, while abelianizing to `(∑_i X_i^2)^m` of `O(m · n)` commutative formula size;
   - `ncDet F n` and `ncPerm F n` have exact layer-`k` rank `Nat.choose n k`, exact minimum
     layered `NCABP` size `= 2 ^ n` (matched by `subsetDPABP`), and unconditional `NCFormula`
     lower bound `≥ 2 ^ n / (n + 1)` over **every** field `F`.
3. **Pillar III (Abelianization Bridges to `VNP` Permanent, `#SAT`, and `Matrix.det`):**
   - `ncToMvPoly (ncPerm R n)` equals `(permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X`,
     with `permanentFamily R ∈ VNP` and Valiant's `#SAT` completeness `valiant_threeCNF_permanentFamily_eq`;
   - `ncToMvPoly (ncDet R n)` equals `(genericVarMatrix R n).det`.
4. **Pillar IV (Branching-Program & Algebraic-Chasm Contrast):**
   - Commutative `ROABP` exponential width lower bound (`roabp_exp_width_lower_bound` on `pairEqPoly`),
   - Ben-Or–Cleve constant-width-3 equivalence `VF = 3-Reg SLP = Width3ABP` over arbitrary rings
     (`ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP`), and
   - The commutative `VP` vs. `VNP` conditional chasm suite (`vp_ne_vnp_conditional_chasm_suite`). -/
theorem noncomm_abp_nisan91_atlas :
    -- Pillar I: Nisan (1991) Theorem 1 over every field F
    (∀ (F : Type) [Field F] {n d : Nat} {f : NCPoly F n}, IsHomogNCPoly d f →
      (∀ B : NCABP F n d, B.evalPoly = f →
        (∀ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.width k) ∧
        ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.totalSize) ∧
      (∃ B : NCABP F n d, B.evalPoly = f ∧
        (∀ k : Fin (d + 1), B.width k = (nisanMat f d k.val).rank) ∧
        B.totalSize = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank) ∧
      minNCABPSize F d f = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ∧
      (∀ φ : NCFormula F n, φ.eval = f →
        ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ (d + 1) * φ.size)) ∧
    -- Pillar II: Palindrome separation & exact 2^n Det/Perm lower + upper bounds over every field F
    (∀ (F : Type) [Field F] (n m : Nat),
      (nisanMat (ncPal F n m) (2 * m) m).rank = n ^ m ∧
      (∀ B : NCABP F n (2 * m), B.evalPoly = ncPal F n m →
        n ^ m ≤ B.width ⟨m, by omega⟩ ∧ n ^ m ≤ B.totalSize) ∧
      (∀ φ : NCFormula F n, φ.eval = ncPal F n m → n ^ m ≤ (2 * m + 1) * φ.size) ∧
      ncToMvPoly (ncPal F n m) =
        (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2) ^ m ∧
      (∃ ψ : CommFormula F n,
        ψ.eval = ncToMvPoly (ncPal F n m) ∧ ψ.size ≤ m * (4 * n + 2) + 1)) ∧
    (∀ (F : Type) [Field F] (n : Nat),
      (∀ k : Nat, k ≤ n →
        (nisanMat (ncDet F n) n k).rank = Nat.choose n k ∧
        (nisanMat (ncPerm F n) n k).rank = Nat.choose n k) ∧
      (∀ B : NCABP F (n * n) n, B.evalPoly = ncDet F n → 2 ^ n ≤ B.totalSize) ∧
      (∀ B : NCABP F (n * n) n, B.evalPoly = ncPerm F n → 2 ^ n ≤ B.totalSize) ∧
      (∃ Bdet : NCABP F (n * n) n, Bdet.evalPoly = ncDet F n ∧ Bdet.totalSize = 2 ^ n) ∧
      (∃ Bperm : NCABP F (n * n) n, Bperm.evalPoly = ncPerm F n ∧ Bperm.totalSize = 2 ^ n) ∧
      (minNCABPSize F n (ncDet F n) = 2 ^ n ∧ minNCABPSize F n (ncPerm F n) = 2 ^ n) ∧
      (∀ φ : NCFormula F (n * n), φ.eval = ncDet F n →
        2 ^ n ≤ (n + 1) * φ.size ∧ 2 ^ n / (n + 1) ≤ φ.size) ∧
      (∀ φ : NCFormula F (n * n), φ.eval = ncPerm F n →
        2 ^ n ≤ (n + 1) * φ.size ∧ 2 ^ n / (n + 1) ≤ φ.size)) ∧
    -- Pillar III: Exact abelianization bridges to Valiant's Permanent (VNP, #SAT) & Matrix.det
    ((∀ (R : Type) [CommRing R] (n : Nat),
        ncToMvPoly (ncPerm R n) = (permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X ∧
        ncToMvPoly (ncDet R n) = (genericVarMatrix R n).det) ∧
      (∀ (R : Type) [CommRing R], PNP.IdealProofSystem.InVNP R (permanentFamily R)) ∧
      (∀ {n : Nat} (Φ : ThreeCNF n),
        (permanentFamily ℤ).evalHom (RingHom.id ℤ) (valiantDim n Φ.length)
          (flatMat (valiantMatrix Φ)) =
        4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ))) ∧
    -- Pillar IV: Commutative ROABP, Ben-Or–Cleve width-3 ABP, and VP vs VNP chasm context
    ((∀ (F : Type) [Field F] {m w : Nat} (B : ROABP F (2 * m) w),
        B.order = VarOrder.id (2 * m) →
        (∀ a : Fin (2 * m) → Bool,
          MvPolynomial.eval (boolVec a) (pairEqPoly m F) =
            MvPolynomial.eval (boolVec a) B.toMvPoly) →
        2 ^ m ≤ B.width ∧ 2 ^ m ≤ B.size) ∧
      (∀ (R : Type) [Ring R] (ι : Type) (f : ℕ → (ι → R) → R),
        (PNP.BenOrCleveWidth3ABPEquivalence.HasPolySizeLogDepthFormulas f ↔
          PNP.BenOrCleveWidth3ABPEquivalence.HasPolyLengthThreeRegSLP f) ∧
        (PNP.BenOrCleveWidth3ABPEquivalence.HasPolyLengthThreeRegSLP f ↔
          PNP.BenOrCleveWidth3ABPEquivalence.HasPolyLengthWidth3ABP f)) ∧
      (∀ F : ExplicitUnsatCNFFamily,
        RequiresSuperpolyIPS ℚ F → VNPNotInAlgPolySize ℚ ∧ VPNeVNP ℚ)) := by
  refine ⟨fun F _ _ _ _ hf => nisan91_exact_rank_characterization F hf,
    fun F _ n m => nisan91_pal_comm_vs_noncomm_sep F n m,
    fun F _ n => nisan91_det_perm_exact_abp_lb F n,
    ⟨fun R _ n => ⟨ncToMvPoly_ncPerm_eq_permanentFamily R n, ncToMvPoly_ncDet_eq_matrix_det R n⟩,
     fun R _ => permanent_in_vnp R,
     fun Φ => valiant_threeCNF_permanentFamily_eq Φ⟩,
    ⟨fun _ _ _ _ B hord hagree => roabp_exp_width_lower_bound B hord hagree,
     fun _ _ _ f =>
       PNP.BenOrCleveWidth3ABPEquivalence.ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP f,
     vp_ne_vnp_conditional_chasm_suite.1⟩⟩

end PNP.NonCommABPNisan91Atlas
