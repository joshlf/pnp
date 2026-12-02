/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FPPRRandomCNFCuttingPlanesLB
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.FGIPRTWStabbingToCuttingPlanesSim

/-!
# Random `Θ(log n)`-CNF Cutting Planes Atlas (Fleming–Pankratov–Pitassi–Robere)

This atlas packages the three Fleming–Pankratov–Pitassi–Robere modules (*J. ACM* **69**(3),
Article 19, 2022, `doi:10.1145/3486680`; *FOCS* 2017, `doi:10.1109/focs.2017.19`) together with
the published Cutting Planes interpolation, random-CNF, stabbing-planes, and monotone-circuit
bridges of `PNP`.

1. **Monotone `UnsatCert` & `CSP-SAT` Duality (`Section 1`, `fppr_unsatCert_duality_suite`):**
   unsatisfiability of a split CNF is equivalent to the existence of a monotone Boolean
   `UnsatCert` separator on clause-indicator vectors, and `CSP-SAT` on the clause hypergraph of a
   `k`-CNF is exactly satisfiability.
2. **Interpolation Engine (`Section 2`, `fppr_interpolation_suite`):** syntactic and semantic
   Cutting Planes refutations of size `S` yield all-binary monotone real `UnsatCert` circuits of
   size `≤ S + 3 * m + 2`, and monotone real gates satisfy a balanced bottleneck step.
3. **Main Theorem & Corollaries (`Section 3`):** the high-probability exponential lower bound
   for syntactic and semantic Cutting Planes with explicit parameters
   `k = 48 * (log₂ n₀ + 2) ∈ [48 log₂ n₀, 50 log₂ n₀]`, `m = 4 * n₀ * 2 ^ k ≤ 2 ^ 99 * n₀ ^ 49`,
   `t = 2 ^ (log₂ n₀ / 8)` with `t ^ 8 ≤ n₀ < 256 * t ^ 8`, size `≥ 2 ^ (t - 1)`; and, through
   the Fleming–Göös–Impagliazzo–Pitassi–Robere–Tan–Wigderson simulation of bounded-coefficient
   Stabbing Planes by Cutting Planes, the size/depth trade-off
   `2 ^ (t - 1) ≤ (S + 2) * (20 * (W * n + n + 2)) ^ (d + 1)` for every Stabbing Planes refutation
   of size `S`, depth `d`, and coefficient bound `W` (`fppr_random_cnf_stabbing_planes_tradeoff`).
4. **Grand Atlas (`Section 4`, `random_cnf_cutting_planes_fppr17_grand_atlas`):** conjoins the
   above with the published Hrubeš–Pudlák interpolation/random-SAT atlas package and the
   Erdős–Rado sunflower lemma underlying the monotone real-circuit lower bound.

## How the Two Routes Fit Together

Hrubeš and Pudlák proved the same Cutting Planes theorem concurrently. Both proofs reduce a
refutation to a monotone real circuit solving an `UnsatCert` problem and then lower-bound such
circuits on random formulas. In this repository the circuit lower bound for typical random
formulas is the sunflower-plucking argument of `PNP.HrubesPudlakRandomCNFCPLB`; the modules
packaged here add the Boolean `UnsatCert` and `CSP-SAT` characterizations, the extraction from
*semantic* Cutting Planes (via the bridge lift `fppr_semCP_bridge_lift`), and the resulting
semantic Cutting Planes and Stabbing Planes consequences.

## Scope

All results are unconditional. The circuit lower bound used for typical formulas is the
Hrubeš–Pudlák sunflower argument rather than FPPR's own monotone `CSP-SAT` lower bound for
expanding hypergraphs, which is not separately mechanized here; the size bound `2 ^ (t - 1)` with
`t = Θ(n ^ (1 / 8))` is the exponent obtained by that route.
-/

namespace PNP.RandomCNFCuttingPlanesFPPRAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.CuttingPlanesRealInterpolationCore
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.StabbingPlanes
open PNP.BranchAndCutSlabGeometryCore
open PNP.FPPRRandomThetaLogNCNFCore
open PNP.FPPRMonotoneRealCircuitInterpolationCore
open PNP.FPPRRandomCNFCuttingPlanesLB

/-! ## Section 1: Monotone `UnsatCert` & `CSP-SAT` Duality -/

/-- **`UnsatCert` & `CSP-SAT` Duality Suite:** for every CNF over `n₀ + n₁` variables,
unsatisfiability is equivalent both to pairwise intersection of half-falsified clause sets and to
the existence of a monotone Boolean `UnsatCert` separator; for every `k`-CNF, `CSP-SAT` of its
clause tables on its clause hypergraph is exactly satisfiability. -/
theorem fppr_unsatCert_duality_suite :
    (∀ (n₀ n₁ : Nat) (cnf : CNF (n₀ + n₁)),
      (cnf.Unsatisfiable ↔
        ∀ (α₀ : Assignment n₀) (α₁ : Assignment n₁),
          (xFalsified cnf α₀ ∩ yFalsified cnf α₁).Nonempty) ∧
      (cnf.Unsatisfiable ↔ ∃ f : Assignment cnf.length → Bool, IsUnsatCertSeparator cnf f)) ∧
    (∀ (n k m : Nat) (F : KCNF n k m),
      cspSat (kcnfScope F) (kcnfTable F) ↔ ∃ α : Assignment n, F.toCNF.eval α = true) :=
  ⟨fun _ _ cnf => ⟨fppr_unsat_iff_split_intersect cnf, fppr_unsat_iff_monotone_sep cnf⟩,
    fun _ _ _ F => cspSat_kcnfTable_iff F⟩

/-! ## Section 2: Interpolation Engine -/

/-- **Interpolation Suite:** every semantic and every syntactic Cutting Planes refutation of a
CNF over `n₀ + n₁` variables yields an all-binary monotone real `UnsatCert` circuit of size
`≤ π.size + 3 * cnf.length + 2` with a monotone Boolean threshold separator, and every monotone
binary real gate separating two finite families satisfies a balanced bottleneck step. -/
theorem fppr_interpolation_suite :
    (∀ (n₀ n₁ : Nat) (cnf : CNF (n₀ + n₁)) (π : SemCPProof cnf),
      ∃ C : MonotoneRealCircuit cnf.length,
        C.size ≤ π.size + 3 * cnf.length + 2 ∧ AllBinaryMRC C ∧
        IsRealUnsatCertificate cnf C ∧
        IsUnsatCertSeparator cnf (fun s => decide ((1 : ℚ) ≤ C.eval s))) ∧
    (∀ (n₀ n₁ : Nat) (cnf : CNF (n₀ + n₁)) (π : CPProof cnf),
      ∃ C : MonotoneRealCircuit cnf.length,
        C.size ≤ π.size + 3 * cnf.length + 2 ∧ AllBinaryMRC C ∧
        IsRealUnsatCertificate cnf C ∧
        IsUnsatCertSeparator cnf (fun s => decide ((1 : ℚ) ≤ C.eval s))) ∧
    (∀ (α : Type) [DecidableEq α] (g : ℚ → ℚ → ℚ)
      (_ : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
      (u v : α → ℚ) (A B : Finset α),
      (∀ x ∈ A, ∀ y ∈ B, g (u y) (v y) < g (u x) (v x)) →
      ∃ A' B' : Finset α, A' ⊆ A ∧ B' ⊆ B ∧ A.card ≤ 2 * A'.card ∧ B.card ≤ 2 * B'.card ∧
        ((∀ x ∈ A', ∀ y ∈ B', u y < u x) ∨ (∀ x ∈ A', ∀ y ∈ B', v y < v x))) :=
  ⟨fun _ _ cnf π => fppr_semCP_to_monoRealCircuit cnf π,
    fun _ _ cnf π => fppr_cp_to_monoRealCircuit cnf π,
    fun _ _ g hg u v A B hsep => monoReal_approx_step g hg u v A B hsep⟩

/-! ## Section 3: Main Theorem & Stabbing Planes Corollary -/

/-- **Random `Θ(log n)`-CNFs vs. Bounded-Coefficient Stabbing Planes
(`fppr_random_cnf_stabbing_planes_tradeoff`):** for every `n₀` with `112 ≤ log₂ n₀` there is an
unsatisfiable `k`-CNF `F` on `n = n₀ + n₀` variables such that every Stabbing Planes refutation
`π` of `F` with query coefficients bounded by `W` satisfies
`2 ^ (t - 1) ≤ (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (spDepth π + 1)`. -/
theorem fppr_random_cnf_stabbing_planes_tradeoff {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    ∃ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
      F.toCNF.Unsatisfiable ∧
      (∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
      (∀ π : SemCPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
      ∀ (π : StabbingPlanesProof F.toCNF) (W : Nat), spQueryMaxCoeff π ≤ W →
        2 ^ (hpParamT n₀ - 1) ≤
          (spProofSize π + 2) * (20 * (W * (n₀ + n₀) + (n₀ + n₀) + 2)) ^ (spDepth π + 1) := by
  obtain ⟨F, hunsat, hcp, hsem⟩ := fppr_exists_hard_unsat_kcnf hln
  refine ⟨F, hunsat, hcp, hsem, fun π W hW => ?_⟩
  obtain ⟨π_cp, _, hsz⟩ := PNP.FGIPRTWStabbingToCuttingPlanesSim.spStar_depth_simulated_by_cp π hW
  exact le_trans (hcp π_cp) hsz

/-- **Main Theorem with Explicit Parameters:** for every `n₀` with `112 ≤ log₂ n₀`, the clause
width `k` is `Θ(log n₀)`, the clause count `m` is polynomial, `t = Θ(n₀ ^ (1 / 8))`, and at
least a `1 - 2 ^ (-L)` fraction of all `m`-clause `k`-CNFs are unsatisfiable with every syntactic
and semantic Cutting Planes refutation of size `≥ 2 ^ (t - 1)`. -/
theorem fppr_main_theorem_explicit {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    (48 * Nat.log2 n₀ ≤ hpParamK n₀ ∧ hpParamK n₀ ≤ 50 * Nat.log2 n₀ ∧
      hpParamM n₀ ≤ 2 ^ 99 * n₀ ^ 49 ∧
      hpParamT n₀ ^ 8 ≤ n₀ ∧ n₀ < 256 * hpParamT n₀ ^ 8) ∧
    2 ^ hpParamL n₀ * (fpprExceptional n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
    ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀), F ∉ fpprExceptional n₀ →
      F.toCNF.Unsatisfiable ∧
      (∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
      (∀ π : SemCPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) := by
  obtain ⟨hk1, hk2, _, hm, ht1, ht2, _⟩ := fppr_param_bounds hln
  obtain ⟨hcount, hhard⟩ := fppr_random_theta_log_n_cp_exp_lb hln
  refine ⟨⟨hk1, hk2, hm, ht1, ht2⟩, hcount, fun F hF => ?_⟩
  obtain ⟨h1, h2, h3, _⟩ := hhard F hF
  exact ⟨h1, h2, h3⟩

/-! ## Section 4: Grand Atlas -/

/-- **Random `Θ(log n)`-CNF Cutting Planes Grand Atlas
(`random_cnf_cutting_planes_fppr17_grand_atlas`):** conjoins
1. the `UnsatCert` / `CSP-SAT` duality suite;
2. the syntactic and semantic monotone real-circuit interpolation suite;
3. the explicit-parameter main theorem for every `n₀` with `112 ≤ log₂ n₀`;
4. the bounded-coefficient Stabbing Planes size/depth trade-off;
5. the published Hrubeš–Pudlák Cutting Planes interpolation and random-SAT atlas package; and
6. the Erdős–Rado sunflower lemma used by the monotone real-circuit lower bound. -/
theorem random_cnf_cutting_planes_fppr17_grand_atlas :
    ((∀ (n₀ n₁ : Nat) (cnf : CNF (n₀ + n₁)),
      (cnf.Unsatisfiable ↔
        ∀ (α₀ : Assignment n₀) (α₁ : Assignment n₁),
          (xFalsified cnf α₀ ∩ yFalsified cnf α₁).Nonempty) ∧
      (cnf.Unsatisfiable ↔ ∃ f : Assignment cnf.length → Bool, IsUnsatCertSeparator cnf f)) ∧
    (∀ (n k m : Nat) (F : KCNF n k m),
      cspSat (kcnfScope F) (kcnfTable F) ↔ ∃ α : Assignment n, F.toCNF.eval α = true)) ∧
    (∀ (n₀ n₁ : Nat) (cnf : CNF (n₀ + n₁)) (π : SemCPProof cnf),
      ∃ C : MonotoneRealCircuit cnf.length,
        C.size ≤ π.size + 3 * cnf.length + 2 ∧ AllBinaryMRC C ∧
        IsRealUnsatCertificate cnf C ∧
        IsUnsatCertSeparator cnf (fun s => decide ((1 : ℚ) ≤ C.eval s))) ∧
    (∀ n₀ : Nat, 112 ≤ Nat.log2 n₀ →
      (48 * Nat.log2 n₀ ≤ hpParamK n₀ ∧ hpParamK n₀ ≤ 50 * Nat.log2 n₀ ∧
        hpParamM n₀ ≤ 2 ^ 99 * n₀ ^ 49 ∧
        hpParamT n₀ ^ 8 ≤ n₀ ∧ n₀ < 256 * hpParamT n₀ ^ 8) ∧
      2 ^ hpParamL n₀ * (fpprExceptional n₀).card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
      ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀), F ∉ fpprExceptional n₀ →
        F.toCNF.Unsatisfiable ∧
        (∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
        (∀ π : SemCPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size)) ∧
    (∀ n₀ : Nat, 112 ≤ Nat.log2 n₀ →
      ∃ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
        F.toCNF.Unsatisfiable ∧
        ∀ (π : StabbingPlanesProof F.toCNF) (W : Nat), spQueryMaxCoeff π ≤ W →
          2 ^ (hpParamT n₀ - 1) ≤
            (spProofSize π + 2) * (20 * (W * (n₀ + n₀) + (n₀ + n₀) + 2)) ^ (spDepth π + 1)) ∧
    PNP.CuttingPlanesRealInterpolationAtlas.CuttingPlanesRealInterpolationAtlasPackage ∧
    (∀ (α : Type) [DecidableEq α] (ℓ p : Nat), 1 ≤ p →
      ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * (p - 1) ^ ℓ < F.card →
        ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧
          PNP.MonotoneKWAndRazborovBarrier.IsSunflower S core) := by
  refine ⟨fppr_unsatCert_duality_suite, fppr_interpolation_suite.1,
    fun _ hln => fppr_main_theorem_explicit hln, fun _ hln => ?_,
    PNP.CuttingPlanesRealInterpolationAtlas.cutting_planes_real_interpolation_and_random_sat_atlas,
    PNP.MonotoneKWAndRazborovBarrier.monotone_kw_razborov_barrier_synthesis.1⟩
  obtain ⟨F, hunsat, _, _, hsp⟩ := fppr_random_cnf_stabbing_planes_tradeoff hln
  exact ⟨F, hunsat, hsp⟩

end PNP.RandomCNFCuttingPlanesFPPRAtlas
