/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LovettDiscrepancyAndRankCore
import PNP.LovettLargeMonochromaticRectCore
import PNP.LovettRootRankProtocolTheorem
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.CriticalBlockSensitivityAtlas
import PNP.CommunicationLiftingGrandAtlas
import PNP.RealCommunicationAndDAGProtocolCore
import PNP.PartialDerivMatrixRankBounds

/-!
# Root-of-Rank Communication Atlas: Lovett (2016), Log-Rank Conjecture & Published Bridges

This grand atlas unifies the entire formalization of Shachar Lovett (*J. ACM* 63(1):1–9, 2016,
`doi:10.1145/2724704`; *STOC* 2014, pp. 842–846, `doi:10.1145/2591796.2591799`), *Communication
is Bounded by Root of Rank*, across three core modules and bridges it directly into the
repository's deterministic/real communication lifting and algebraic rank infrastructure:

1. **Core Lovett (2016) Stack (`LovettDiscrepancyAndRankCore`, `LovettLargeMonochromaticRectCore`,
   `LovettRootRankProtocolTheorem`):**
   - **Mehlhorn–Schmidt (1982):** `log₂(matRank M) ≤ D^{cc}(M)` and `matRank M ≤ χ(M)`.
   - **Nisan–Wigderson (1995):** Rank-halving protocols (`2 * ⌈log₂ r⌉ * (φ(r) + ⌈log₂(2r + 2)⌉) + 2`)
     and recursive partitions (`nwPartBound φ r`) for any monotone rectangle-density exponent `φ`.
   - **`L²` Factorization & Half-Space Rounding:** Orthonormal row-space factorization
     `M x y = ⟪u x, v y⟫`, zero-error sparse cleanup (`q ≤ 1/(4r)`), and multivariate Gaussian
     half-space bias reduction yielding unconditional `2^{-lovettRectConst * (Nat.sqrt r + 1)}`
     monochromatic subrectangles.
   - **Unconditional Protocol, Partition, & Cover Upper Bounds:**
     - `D^{cc}(M) ≤ lovettCCConst * (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1)`
       (`O(√r · log r)`).
     - `χ(M), C(M) ≤ 2 ^ (lovettPartConst * (Nat.sqrt r + 1))` (`2^{O(√r)}`).
   - **Benchmark Family Exact Ranks & Communication Bounds:**
     - `eqMatrix n` (`2 ^ n`, `n ≤ D^{cc} ≤ n + 1`),
     - `disjMatrix n` (`2 ^ n`, `n ≤ D^{cc} ≤ n + 1`),
     - `gtMatrix n` (`2 ^ n - 1`, `n - 1 ≤ D^{cc} ≤ n + 1`, and `n ≤ D^{cc}` for `2 ≤ n`),
     - `ipMatrix n` (`signedRank = 2 ^ n`, `matRank = 2 ^ n - 1`, `n - 1 ≤ D^{cc} ≤ n + 1`).
2. **Log-Rank Conjecture & Partition-Number Equivalence (`Section 1`):**
   - Formulates `LogRankConjecture` (`D^{cc}(M) ≤ C * (Nat.clog 2 (r + 2)) ^ k + C`) and
     `LogPartitionRankConjecture` (`log₂ χ(M) ≤ polylog(r)`), proving
     `LogRankConjecture → LogPartitionRankConjecture`.
3. **Published Infrastructure Bridges (`Section 2`):**
   - **Equality & Real Communication (`eqFn_rank_and_realComm_bridge`):** Identifies `eqFn n`
     (`RealCommunicationAndDAGProtocolCore`) with `eqMatrix n`, proving `matRank (eqFn n) = 2 ^ n`
     while `HasRealCommDepth (eqFn n) 2`.
   - **GPW Super-Linear `D^{cc}` vs `log χ` Contrast (`gpw_rank_partition_contrast`):** Pairs
     Lovett's `log₂ χ(M) ≤ O(√r)` with `gpw_deterministic_lifting_grand_atlas`
     (`D^{cc}(F) ≥ Ω(log^{5/4} χ(F))`).
   - **Critical Block Sensitivity & Discrepancy (`criticalBlockSensitivity_and_discrepancy_bridge`):**
     Combines `detComm_discrepancy_method` with `critical_block_sensitivity_gp18_grand_atlas`
     (`ip_rand`, `lindsey`, `det_lifting`).
   - **Kronecker & Factor-Rank Bridge (`matrix_factor_rank_algebra_bridge`):** Connects
     `PartialDerivMatrixRankBounds.{matrix_hasFactorRank_rank, kroneckerMat_rank_le}` with real
     rank algebra and `rowspace_orthonormal_factorization`.
4. **Master Unification (`Section 3`):**
   - `RootOfRankCommunicationLovett16Atlas`, `root_of_rank_communication_lovett16_grand_atlas`, and
     `lovett16_published_bridges`.

## Honest Scope Notes

- **Unconditional Lovett (2016) Results:** Every Lovett bound (`2^{-O(√r)}` monochromatic
  rectangles, `D^{cc}(M) ≤ O(√r · log r)`, `χ(M), C(M) ≤ 2^{O(√r)}`) and every published bridge
  except the `UDisjHard`-conditional field inside `critical_block_sensitivity_gp18_grand_atlas` is
  proved unconditionally using only `[propext, Classical.choice, Quot.sound]`.
- **Gaussian Rounding via Orthonormal Row-Space Factorization:** Rather than routing through John's
  ellipsoid theorem, `lovett_bias_reduction_step` uses `rowspace_orthonormal_factorization` (`L²`
  row/column lengths with Markov pruning) together with `stdGaussian` orthonormal projections; this
  preserves Lovett's exact `2^{-O(√r)}`, `O(√r · log r)`, and `2^{O(√r)}` asymptotics with
  explicit concrete constants (`lovettRectConst = 2500`, `lovettCCConst = 5008`,
  `lovettPartConst = 32554`).
- **Open Problems Stated as Definitions:** `LogRankConjecture` and `LogPartitionRankConjecture`
  (as well as `O(√r)` log-factor removal for deterministic protocols) are formalized as target
  propositions and related via `logRankConjecture_implies_logPartitionRankConjecture`, without
  asserting their resolution.

## References

- Shachar Lovett (2016), *Communication is Bounded by Root of Rank*, *J. ACM* 63(1):1–9,
  `doi:10.1145/2724704`; preliminary version in *STOC 2014*, pp. 842–846,
  `doi:10.1145/2591796.2591799`.
- Kurt Mehlhorn and Erik M. Schmidt (1982), *Las Vegas is better than determinism in VLSI and
  distributed computing*, *STOC 1982*, pp. 330–337.
- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *FOCS 2015* / *SIAM J. Comput.* 47(6):2435–2459.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RootOfRankCommunicationAtlas

open Matrix MeasureTheory ProbabilityTheory
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  HasRectPartition hasCCCost_implies_hasRectPartition)
open PNP.DeterministicLiftingAndPartitionAtlas
open PNP.CriticalBlockSensitivityAtlas
open PNP.CommunicationLiftingGrandAtlas
open PNP.RealCommunicationAndDAGProtocolCore
open PNP.PartialDerivMatrixRankBounds
open PNP.LovettDiscrepancyAndRankCore
open PNP.LovettLargeMonochromaticRectCore
open PNP.LovettRootRankProtocolTheorem

/-! ## Section 1: The Log-Rank Conjecture and Partition-Rank Equivalence -/

/-- **Lovász–Saks Log-Rank Conjecture (`LogRankConjecture`):**
Exists constants `C, k : Nat` such that every Boolean matrix `M : X → Y → Bool` on finite domains
has deterministic communication complexity `HasCCCost M (C * (Nat.clog 2 (matRank M + 2)) ^ k + C)`. -/
def LogRankConjecture : Prop :=
  ∃ C k : Nat, ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
    HasCCCost M (C * (Nat.clog 2 (matRank M + 2)) ^ k + C)

/-- **Partition-Rank Conjecture (`LogPartitionRankConjecture`):**
Exists constants `C, k : Nat` such that every Boolean matrix `M : X → Y → Bool` on finite domains
has a monochromatic rectangle partition of size at most
`2 ^ (C * (Nat.clog 2 (matRank M + 2)) ^ k + C)`. -/
def LogPartitionRankConjecture : Prop :=
  ∃ C k : Nat, ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
    HasRectPartition M (2 ^ (C * (Nat.clog 2 (matRank M + 2)) ^ k + C))

/-- The Log-Rank Conjecture immediately implies the Partition-Rank Conjecture (`χ ≤ 2^{D^{cc}}`). -/
theorem logRankConjecture_implies_logPartitionRankConjecture :
    LogRankConjecture → LogPartitionRankConjecture := by
  rintro ⟨C, k, h⟩
  exact ⟨C, k, fun M => hasCCCost_implies_hasRectPartition (h M)⟩

/-- Conditional + unconditional rank-to-partition profile for arbitrary finite `M`. -/
theorem log_partition_vs_rank_profile {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    (∀ P : MonoRectPartition M, matRank M ≤ P.size) ∧
    HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) ∧
    (LogRankConjecture → ∃ C k : Nat, HasCCCost M (C * (Nat.clog 2 (matRank M + 2)) ^ k + C)) :=
  ⟨fun P => matRank_le_rectPartition_size P,
   lovett_partition_number_upper_bound M,
   fun ⟨C, k, h⟩ => ⟨C, k, h M⟩⟩

/-! ## Section 2: Published Bridges into `PNP` Lifting, Real Protocols & Matrix Rank -/

/-- Exact pointwise agreement between `RealCommunicationAndDAGProtocolCore.eqFn` and
`LovettRootRankProtocolTheorem.eqMatrix`. -/
theorem eqFn_eq_eqMatrix (n : Nat) : eqFn n = eqMatrix n := by
  funext x y
  by_cases h : x = y
  · rw [(eqFn_eq_true_iff x y).mpr h]
    simp [eqMatrix, h]
  · have hf : eqFn n x y = false := Bool.eq_false_iff.mpr fun ht => h ((eqFn_eq_true_iff x y).mp ht)
    simp [eqMatrix, h, hf]

/-- **Equality Rank vs. Real/Deterministic Communication Bridge (`eqFn_rank_and_realComm_bridge`):**
For every string length `n`:
1. `matRank (eqFn n) = 2 ^ n` (full exponential Boolean matrix rank),
2. `HasRealCommDepth (eqFn n) 2` (constant `2`-comparison real communication protocol),
3. Every deterministic protocol computing `eqFn n` costs `≥ n` bits, while `n + 1` bits suffice,
4. `eqFn n` satisfies Lovett's general protocol bound specialized to rank `2 ^ n`. -/
theorem eqFn_rank_and_realComm_bridge (n : Nat) :
    matRank (eqFn n) = 2 ^ n ∧
    HasRealCommDepth (eqFn n) 2 ∧
    (∀ π : DetCommProtocol (Assignment n) (Assignment n) Bool,
      π.ComputesFn (eqFn n) → n ≤ π.ccCost) ∧
    HasCCCost (eqFn n) (n + 1) ∧
    HasCCCost (eqFn n)
      (lovettCCConst * (Nat.sqrt (2 ^ n) + 1) * (Nat.clog 2 (2 ^ n + 2) + 1)) := by
  have heq := eqFn_eq_eqMatrix n
  have hrk : matRank (eqFn n) = 2 ^ n := by rw [heq, eqMatrix_rank_eq n]
  have hreal := (realComm_strictly_stronger_than_detComm.2 n).1
  have hlb := (realComm_strictly_stronger_than_detComm.2 n).2
  have hub : HasCCCost (eqFn n) (n + 1) := by
    rw [heq]; exact (eqMatrix_comm_bounds n).2
  have hlov := lovett_root_rank_upper_bound (eqFn n)
  rw [hrk] at hlov
  exact ⟨hrk, hreal, hlb, hub, hlov⟩

/-- **GPW Rank-vs-Partition Contrast (`gpw_rank_partition_contrast`):**
Unifies Lovett's unconditional `log₂ χ(M) ≤ O(√r)` and `D^{cc}(M) ≤ O(√r · log r)` upper bounds
with the Göös–Pitassi–Watson super-linear `D^{cc}(F) = Ω((log₂ χ(F))^{5/4})` separation from
`PNP.DeterministicLiftingAndPartitionAtlas`. -/
theorem gpw_rank_partition_contrast :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
      HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) ∧
      HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.clog 2 (matRank M + 2) + 1))) ∧
    (∀ C : Nat,
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
        ∃ f : Assignment N → Bool,
          let m := M ^ 5
          ∃ P : MonoRectPartition (PNP.DeterministicQueryLiftingCore.liftedFn f m),
            ∀ π : DetCommProtocol (PNP.TreeCPDensityCore.XDom N m)
                    (PNP.TreeCPDensityCore.YDom N m) Bool,
              π.ComputesFn (PNP.DeterministicQueryLiftingCore.liftedFn f m) →
              (C * (Nat.log 2 P.size + 1)) ^ 5 < π.ccCost ^ 4) :=
  ⟨fun M => ⟨lovett_partition_number_upper_bound M, lovett_root_rank_upper_bound M⟩,
   gpw_deterministic_lifting_grand_atlas.partition_polynomial_separation⟩

/-- **Critical Block Sensitivity & Discrepancy Bridge (`criticalBlockSensitivity_and_discrepancy_bridge`):**
Combines `detComm_discrepancy_method` (`LovettDiscrepancyAndRankCore`), inner-product rank &
Hadamard orthogonality (`ipMatrix_ranks_eq`), and `critical_block_sensitivity_gp18_grand_atlas`
(`CriticalBlockSensitivityAtlas`). -/
theorem criticalBlockSensitivity_and_discrepancy_bridge :
    (∀ {X Y : Type} (M : X → Y → Bool) (D : Nat),
      (∀ (A : Finset X) (B : Finset Y), (rectDiscrepancy M A B).natAbs ≤ D) →
      ∀ (π : DetCommProtocol X Y Bool) (A : Finset X) (B : Finset Y),
        (∑ x ∈ A, ∑ y ∈ B,
          (if M x y then (-1 : Int) else 1) * (if π.eval x y then (-1 : Int) else 1)).natAbs ≤
          2 ^ π.ccCost * D) ∧
    (∀ n : Nat, signedRank (ipMatrix n) = 2 ^ n ∧ matRank (ipMatrix n) = 2 ^ n - 1) ∧
    CriticalBlockSensitivityGP18Atlas :=
  ⟨fun M D hD π A B => detComm_discrepancy_method M D hD π A B,
   ipMatrix_ranks_eq,
   critical_block_sensitivity_gp18_grand_atlas⟩

/-- **Kronecker & Outer-Product Factor-Rank Algebra Bridge (`matrix_factor_rank_algebra_bridge`):**
Unifies field-general outer-product factorization (`matrix_hasFactorRank_rank`) and Kronecker
submultiplicativity (`kroneckerMat_rank_le`) from `PNP.PartialDerivMatrixRankBounds` with
`rowspace_orthonormal_factorization` and `{0, 1}` / `{±1}` rank comparisons over `ℝ`. -/
theorem matrix_factor_rank_algebra_bridge :
    (∀ {α β F : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Field F]
      (A : Matrix α β F), PNP.AlgebraicNaturalProofsCore.HasFactorRank A A.rank) ∧
    (∀ {α₁ α₂ β₁ β₂ F : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
      [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂] [Field F]
      (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F),
      (kroneckerMat A B).rank ≤ A.rank * B.rank) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
      signedRank M ≤ matRank M + 1 ∧ matRank M ≤ signedRank M + 1) ∧
    (∀ {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (M : A → B → ℝ),
      have r := (Matrix.of M).rank
      ∃ (u : A → EuclideanSpace ℝ (Fin r)) (v : B → EuclideanSpace ℝ (Fin r)),
        (∀ x y, inner ℝ (u x) (v y) = M x y) ∧
        (∀ x, ‖u x‖ ^ 2 = (Fintype.card B : ℝ)⁻¹ * ∑ y : B, (M x y) ^ 2) ∧
        (∑ y : B, ‖v y‖ ^ 2 = (Fintype.card B : ℝ) * (r : ℝ))) :=
  ⟨fun A => matrix_hasFactorRank_rank A,
   fun A B => kroneckerMat_rank_le A B,
   fun M => ⟨signedRank_le_matRank_add_one M, matRank_le_signedRank_add_one M⟩,
   fun M => rowspace_orthonormal_factorization M⟩

/-! ## Section 3: Master Root-of-Rank Communication Atlas -/

/-- Bundled grand atlas packaging Lovett's *Communication is Bounded by Root of Rank* (2016)
together with its discrepancy/rank foundations, monochromatic rectangle and protocol/partition/cover
theorems, concrete family benchmarks, Log-Rank Conjecture interface, and published `PNP` lifting
and rank bridges. -/
structure RootOfRankCommunicationLovett16Atlas : Prop where
  -- Mehlhorn–Schmidt matrix rank lower bound on communication cost and partition number.
  mehlhorn_schmidt :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool} {c : Nat},
      HasCCCost M c → matRank M ≤ 2 ^ c ∧ Nat.log 2 (matRank M) ≤ c ∧ Nat.clog 2 (matRank M) ≤ c
  -- Partition size lower bound `matRank M ≤ P.size`.
  rank_le_partition :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool} (P : MonoRectPartition M),
      matRank M ≤ P.size
  -- Block rank-halving of a monochromatic sub-rectangle via rank-nullity.
  block_rank_halving :
    ∀ {X Y : Type*} (M : X → Y → Bool) {A' A : Finset X} {B' B : Finset Y},
      A' ⊆ A → B' ⊆ B → A'.Nonempty → B'.Nonempty → ∀ {v : Bool},
      (∀ x ∈ A', ∀ y ∈ B', M x y = v) →
      subMatRank M A' B + subMatRank M A B' ≤ subMatRank M A B + if v then 1 else 0
  -- General Nisan–Wigderson rank-halving protocol theorem for monotone density exponents `φ`.
  nisan_wigderson_protocol :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (φ : Nat → Nat),
      (∀ a b, a ≤ b → φ a ≤ φ b) →
      (∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
        2 ≤ subMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
          A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
          A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subMatRank M A B))) →
      HasCCCost M (2 * Nat.clog 2 (matRank M) * (φ (matRank M) + Nat.clog 2 (2 * matRank M + 2)) + 2)
  -- Zero-error cleanup for sparse `{0, 1}` submatrices (`q ≤ 1/(4r)`).
  zero_error_cleanup :
    ∀ {X Y : Type*} [DecidableEq X] [DecidableEq Y]
      (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (r : Nat),
      1 ≤ r → subMatRank M A B ≤ r → A.Nonempty → B.Nonempty →
      ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) ≤ A.card * B.card →
      ∃ (A' : Finset X) (B' : Finset Y),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
        A.card * B.card ≤ 4 * A'.card * B'.card ∧
        ∀ x ∈ A', ∀ y ∈ B', M x y = false
  -- Bivariate Gaussian half-space orthogonal lower bound and positive-correlation decay bound.
  gaussian_halfspace_bounds :
    (∀ {r : Nat} (u v : EuclideanSpace ℝ (Fin r)),
      inner ℝ u v = 0 → ∀ {T : ℝ}, 0 ≤ T →
      (gaussianReal 0 1).real (Set.Ici T) ^ 2 ≤
        (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T ∩ halfSpaceGE v T)) ∧
    (∀ {r : Nat} (u v : EuclideanSpace ℝ (Fin r)),
      0 < inner ℝ u v → ∀ {T Δ : ℝ}, 0 < T → 0 ≤ Δ →
      Δ ≤ T * (inner ℝ u v / (‖u‖ * ‖v‖)) →
      (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T ∩ halfSpaceGE v T) ≤
        Real.exp (-T * Δ) * (gaussianReal 0 1).real (Set.Ici T) ^ 2)
  -- Lovett's one-shot bias reduction step (`80x` shrinkage or `≥ 1/19` monochromatic cleanup).
  lovett_bias_reduction :
    ∀ {X Y : Type*} [DecidableEq X] [DecidableEq Y]
      (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (r : Nat),
      1 ≤ r → subMatRank M A B ≤ r → A.Nonempty → B.Nonempty →
      2 * ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card ≤ A.card * B.card →
      A.card * B.card < ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) →
      (∃ (A' : Finset X) (B' : Finset Y),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
        A.card * B.card ≤ 19 * A'.card * B'.card ∧
        ∀ x ∈ A', ∀ y ∈ B', M x y = false) ∨
      (∃ (A' : Finset X) (B' : Finset Y),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
        2 * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card ≤ A'.card * B'.card ∧
        80 * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card * (A.card * B.card) <
          ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (A'.card * B'.card) ∧
        (A.card * B.card : ℝ) ≤ (2 ^ 9 : ℝ) *
          Real.exp (512 * Real.sqrt
            ((((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card : ℝ) /
              ((A.card : ℝ) * (B.card : ℝ)) * (r : ℝ))) *
          ((A'.card : ℝ) * (B'.card : ℝ)))
  -- Lovett's `2^{-O(√r)}` monochromatic rectangle theorem (subrectangle and full-matrix forms).
  lovett_monochromatic_subrectangle :
    ∀ {X Y : Type*} [DecidableEq X] [DecidableEq Y]
      (M : X → Y → Bool) (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
        (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (lovettRectConst * (Nat.sqrt (subMatRank M A B) + 1))
  lovett_monochromatic_rectangle :
    ∀ {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool),
      ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
        A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        Fintype.card X * Fintype.card Y ≤
          A'.card * B'.card * 2 ^ (lovettRectConst * (Nat.sqrt (matRank M) + 1))
  -- Lovett's `O(√r · log r)` deterministic communication protocol bound.
  lovett_protocol_root_rank :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
      HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.clog 2 (matRank M + 2) + 1))
  -- Lovett's `2^{O(√r)}` partition-number and cover-number upper bounds.
  lovett_partition_and_cover_root_rank :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
      HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) ∧
      HasMonoCover M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1)))
  -- Benchmark family exact ranks and tight deterministic bounds (`EQ_n`, `DISJ_n`, `GT_n`, `IP_n`).
  benchmark_families :
    (∀ n : Nat, matRank (eqMatrix n) = 2 ^ n ∧
      (∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
        π.ComputesFn (eqMatrix n) → n ≤ π.ccCost) ∧
      HasCCCost (eqMatrix n) (n + 1)) ∧
    (∀ n : Nat, matRank (disjMatrix n) = 2 ^ n ∧
      (∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
        π.ComputesFn (disjMatrix n) → n ≤ π.ccCost) ∧
      HasCCCost (disjMatrix n) (n + 1)) ∧
    (∀ n : Nat, matRank (gtMatrix n) = 2 ^ n - 1 ∧
      (2 ≤ n → ∀ π : DetCommProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool,
        π.ComputesFn (gtMatrix n) → n ≤ π.ccCost) ∧
      HasCCCost (gtMatrix n) (n + 1)) ∧
    (∀ n : Nat, signedRank (ipMatrix n) = 2 ^ n ∧ matRank (ipMatrix n) = 2 ^ n - 1 ∧
      (2 ≤ n → ∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
        π.ComputesFn (ipMatrix n) → n ≤ π.ccCost) ∧
      HasCCCost (ipMatrix n) (n + 1))
  -- Log-Rank Conjecture implication to Partition-Rank Conjecture.
  logRank_to_partitionRank : LogRankConjecture → LogPartitionRankConjecture
  -- Equality rank and exponential real-vs-deterministic gap.
  eqFn_bridge : ∀ n : Nat,
    matRank (eqFn n) = 2 ^ n ∧
    HasRealCommDepth (eqFn n) 2 ∧
    (∀ π : DetCommProtocol (Assignment n) (Assignment n) Bool,
      π.ComputesFn (eqFn n) → n ≤ π.ccCost)
  -- GPW deterministic lifting & super-linear partition-number atlas.
  gpwAtlas : GPWDeterministicLiftingAtlasPackage
  -- Göös–Pitassi critical block sensitivity & discrepancy atlas.
  criticalBlockAtlas : CriticalBlockSensitivityGP18Atlas
  -- Complete tree-like / DAG-like communication lifting grand atlas.
  communicationAtlas : CommunicationLiftingGrandAtlasPackage

/-- **Root-of-Rank Communication Atlas (`root_of_rank_communication_lovett16_grand_atlas`):**
Master theorem constructing every component of `RootOfRankCommunicationLovett16Atlas`:
Lovett's `2^{-O(√r)}` monochromatic rectangle theorem, `O(√r · log r)` deterministic protocols,
`2^{O(√r)}` partition/cover numbers, benchmark families (`EQ_n`, `DISJ_n`, `GT_n`, `IP_n`), the
Log-Rank Conjecture partition bridge, and published `PNP` lifting and rank bridges. -/
theorem root_of_rank_communication_lovett16_grand_atlas : RootOfRankCommunicationLovett16Atlas where
  mehlhorn_schmidt := fun hcc =>
    ⟨mehlhorn_schmidt_rank_le_two_pow_ccCost hcc,
     mehlhorn_schmidt_log2_rank_le_ccCost hcc,
     mehlhorn_schmidt_clog2_rank_le_ccCost hcc⟩
  rank_le_partition := fun P => matRank_le_rectPartition_size P
  block_rank_halving := by
    intro _ _ M _ _ _ _ hA hB hAne hBne _ hmono
    exact block_rank_halving_of_mono_rect M hA hB hAne hBne hmono
  nisan_wigderson_protocol := fun M φ hφ hRect =>
    nisan_wigderson_protocol_of_rect_density M φ hφ hRect
  zero_error_cleanup := fun M A B r hr hrk hAne hBne hsp =>
    zero_error_cleanup_of_sparse M A B r hr hrk hAne hBne hsp
  gaussian_halfspace_bounds :=
    ⟨by
      intro _ u v horth _ hT
      exact stdGaussian_inter_halfSpace_ortho_ge u v horth hT,
     by
      intro _ u v huv _ _ hT hΔ0 hΔ
      exact stdGaussian_inter_halfSpace_pos_le u v huv hT hΔ0 hΔ⟩
  lovett_bias_reduction := fun M A B r hr hrk hAne hBne hhalf hsp =>
    lovett_bias_reduction_step M A B r hr hrk hAne hBne hhalf hsp
  lovett_monochromatic_subrectangle := fun M A B hAne hBne =>
    lovett_large_monochromatic_subrectangle M A B hAne hBne
  lovett_monochromatic_rectangle := fun M =>
    lovett_large_monochromatic_rectangle M
  lovett_protocol_root_rank := fun M => lovett_root_rank_upper_bound M
  lovett_partition_and_cover_root_rank := fun M =>
    ⟨lovett_partition_number_upper_bound M, lovett_cover_number_upper_bound M⟩
  benchmark_families :=
    ⟨fun n => ⟨eqMatrix_rank_eq n, (eqMatrix_comm_bounds n).1, (eqMatrix_comm_bounds n).2⟩,
     fun n => ⟨disjMatrix_rank_eq n, (disjMatrix_comm_bounds n).1, (disjMatrix_comm_bounds n).2⟩,
     fun n => ⟨gtMatrix_rank_eq n, (gtMatrix_comm_bounds n).2.1, (gtMatrix_comm_bounds n).2.2⟩,
     fun n => ⟨(ipMatrix_ranks_eq n).1, (ipMatrix_ranks_eq n).2,
       (ipMatrix_comm_bounds n).2.1, (ipMatrix_comm_bounds n).2.2⟩⟩
  logRank_to_partitionRank := logRankConjecture_implies_logPartitionRankConjecture
  eqFn_bridge := fun n =>
    ⟨(eqFn_rank_and_realComm_bridge n).1,
     (eqFn_rank_and_realComm_bridge n).2.1,
     (eqFn_rank_and_realComm_bridge n).2.2.1⟩
  gpwAtlas := gpw_deterministic_lifting_grand_atlas
  criticalBlockAtlas := critical_block_sensitivity_gp18_grand_atlas
  communicationAtlas := communication_lifting_grand_atlas

/-- **Published Bridges (`lovett16_published_bridges`):**
Packages the four direct cross-module integrations linking Lovett (2016) to the repository's
published theorems on real protocols, GPW lifting, critical block sensitivity, and multilinear
Kronecker factor rank. -/
theorem lovett16_published_bridges :
    (∀ n : Nat,
      matRank (eqFn n) = 2 ^ n ∧
      HasRealCommDepth (eqFn n) 2 ∧
      (∀ π : DetCommProtocol (Assignment n) (Assignment n) Bool,
        π.ComputesFn (eqFn n) → n ≤ π.ccCost) ∧
      HasCCCost (eqFn n) (n + 1) ∧
      HasCCCost (eqFn n)
        (lovettCCConst * (Nat.sqrt (2 ^ n) + 1) * (Nat.clog 2 (2 ^ n + 2) + 1))) ∧
    GPWDeterministicLiftingAtlasPackage ∧
    CriticalBlockSensitivityGP18Atlas ∧
    CommunicationLiftingGrandAtlasPackage ∧
    (∀ {α β F : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Field F]
      (A : Matrix α β F), PNP.AlgebraicNaturalProofsCore.HasFactorRank A A.rank) ∧
    (∀ {α₁ α₂ β₁ β₂ F : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
      [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂] [Field F]
      (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F),
      (kroneckerMat A B).rank ≤ A.rank * B.rank) :=
  ⟨eqFn_rank_and_realComm_bridge,
   gpw_deterministic_lifting_grand_atlas,
   critical_block_sensitivity_gp18_grand_atlas,
   communication_lifting_grand_atlas,
   fun A => matrix_hasFactorRank_rank A,
   fun A B => kroneckerMat_rank_le A B⟩

end PNP.RootOfRankCommunicationAtlas
