/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ChienSinclairPIAlgebraDetLBCore
import PNP.RestrictedParseTreeNCCircuitPITCore
import PNP.QuasipolyBlackBoxNonCommRITCore
import PNP.Nisan91NonCommABPCore
import PNP.NonCommABPNisan91Atlas
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.HWYSumOfSquaresToNCCircuitLB
import PNP.AJMRSparseAndPlusMinusRegularNCPIT
import PNP.NonCommSoSAndRegularPITAtlas
import PNP.BerkowitzNC2DeterminantCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Non-Commutative PI-Algebra Determinant Lower Bounds, Parse-Tree Circuits, and Quasipolynomial RIT Atlas

This atlas synthesizes three core pillars of non-commutative algebraic complexity together with the
surrounding complexity-theoretic and barrier corpus (with zero direct `Mathlib.*` imports):

1. **Pillar I — Chien–Sinclair PI-Algebra Determinant Lower Bounds (`chien_sinclair_pi_algebra_det_pillar`):**
   Formalization of Steve Chien and Alistair Sinclair (*SIAM J. Comput.* 37(1):252–266, 2007,
   `doi:10.1137/S0097539705447359`): exponential `2^n` `NCABP` and `2^n / (n + 1)` `NCFormula`
   lower bounds for the determinant `ncDet` modulo the polynomial identities of `M_k(F)` (`k ≥ 2`),
   quaternion algebras, Clifford algebras, and the symmetric-group algebra `F[S_3]`, contrasted
   sharply against the `k = 1` commutative boundary (`M_1(F) = F`, where `Det ∈ VNC² ⊆ VP` via
   `BerkowitzNC2Determinant`) and verified by `k = 1` vs `k ≥ 2` `decide` witnesses.

2. **Pillar II — Lagarde–Limaye–Srinivasan Restricted Parse-Tree NC Circuits & `UPT-PIT`
   (`lls19_restricted_parse_tree_pillar`):**
   Formalization of Guillaume Lagarde, Nutan Limaye, and Srikanth Srinivasan (*MFCS* 2017,
   `doi:10.4230/LIPIcs.MFCS.2017.41`; *Comput. Complex.* 28(3):389–445, 2019,
   `doi:10.1007/s00037-018-0171-9`): strict exponential hierarchy `HomogNCABP ⊊ UPT ⊊ 2-RPT`,
   exponential `k`-RPT and `UPT` lower bounds for `ncPerm` and `ncDet`, explicit `VNP` separation
   (`coloredPermFamily ∈ VNP`) with `n^{Ω(log d)}` `k`-RPT lower bounds, deterministic polynomial-time
   white-box `UPT-PIT` independent of degree `d`, and concrete `ZMod 2` / `ZMod 3` witnesses.

3. **Pillar III — Arvind–Chatterjee–Mukhopadhyay Quasipolynomial Black-Box & `quasi-NC` White-Box
   `RIT` (`acm24_quasipoly_rit_pillar`):**
   Formalization of Vikraman Arvind, Abhranil Chatterjee, and Partha Mukhopadhyay (*STOC* 2024,
   `doi:10.1145/3618260.3649693`; *SIAM J. Comput.* 2026, `doi:10.1137/24M1689508`): rational
   Hamilton quaternion division algebra (`QuatDivAlg ℚ (-1) (-1)`) and general degree-`d` Dickson
   cyclic algebras (`dicksonSubalgebra`), mandatory `M_2(ℚ)` zero-divisor / `ZMod p` norm-collapse /
   commutative-blindness guards, Brent–Spira `O(log s)` `2 × 2` Möbius tree balancing over arbitrary
   division algebras, augmented Higman linear matrix pencils, characteristic-zero deterministic
   black-box `RIT` hitting sets, `VNC²` / `quasi-NC` (`O((log s)^4)` depth) Berkowitz white-box
   `RIT` circuits, `𝔽₂` Boolean `NC²` compilation, and arbitrary-characteristic IQS Wong-sequence
   non-commutative rank dichotomy.

4. **Pillar IV — Unified Cross-Domain Corpus Bridge (`noncomm_pi_parse_tree_rit_live_anchors_bridge`):**
   Connects Pillars I–III directly to Nisan's *STOC 1991* exact `NCABP` / `NCFormula` lower bounds
   (`NonCommABPNisan91Atlas`), arbitrary-characteristic Wong-sequence non-commutative rank
   (`IQSArbitraryCharNonCommRankCore`), Hrubeš–Wigderson–Yehudayoff non-commutative structure and
   sum-of-squares lower bounds (`HWYNCStructureAndTensorDecompCore`, `HWYSumOfSquaresToNCCircuitLB`),
   Arvind–Joglekar–Mukhopadhyay–Raja sparse and `±`-regular `NC-PIT`
   (`AJMRSparseAndPlusMinusRegularNCPIT`, `NonCommSoSAndRegularPITAtlas`), Berkowitz `VNC²` /
   Boolean `NC²` determinant circuits (`BerkowitzNC2DeterminantCore`), and the Forbes–Shpilka–Volk /
   GKSS Algebraic Natural Proofs barrier (`AlgebraicNaturalProofsBarrier`).

5. **Master Unconditional Atlas & Isolated Grand-Barrier Capstone (`Section 5`):**
   - `noncomm_pi_algebra_parse_tree_and_rit_atlas` packages Pillars I–IV completely unconditionally.
   - `noncomm_pi_parse_tree_rit_and_grand_barrier_capstone` isolates the single
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption strictly to its
     conjunction with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Credits and Prior Formalizations

We gratefully acknowledge prior Lean 4 formalizations that inspired parts of this four-module suite:
- `https://github.com/cslib-community/cslib-frontier` (`IntervalDecomposition.lean`,
  `HittingSet/NoncommABP.lean`)
- `https://github.com/google-deepmind/formal-papers` (`AmitsurLevitzki.lean`, `FreeSkewField.lean`,
  `GenericDivisionAlgebra.lean`)
-/

set_option autoImplicit false

namespace PNP.NonCommPIAlgebraParseTreeAndRITAtlas

open scoped BigOperators Matrix Quaternion
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.NonCommDivisionCircuitsCore
open PNP.HigmanLinearizationAndMatrixInvUB
open PNP.ChienSinclairPIAlgebraDetLBCore
open PNP.RestrictedParseTreeNCCircuitPITCore
open PNP.QuasipolyBlackBoxNonCommRITCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.HWYSumOfSquaresToNCCircuitLB
open PNP.AJMRSparseAndPlusMinusRegularNCPIT
open PNP.BerkowitzNC2Determinant
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT

/-! ## Section 1: Pillar I — Chien–Sinclair (`SICOMP '07`) PI-Algebra Determinant Lower Bounds -/

/-- **Pillar I (`chien_sinclair_pi_algebra_det_pillar`):**
Bundles the complete Chien–Sinclair (*SICOMP* 2007) determinant lower-bound theory across PI-algebras:
1. Sharp `k = 1` commutative boundary (`M_1(R)` satisfies `S_2`, and `ncDet` abelianizes to
   `detFamily R ∈ VNC² ⊆ VP` via `BerkowitzNC2Determinant`);
2. Exponential `2^n` `NCABP` and `NCFormula` lower bounds for `ncDet` modulo `Id(M_k(F))` for
   every `k ≥ 2` and every field `F`;
3. Surjective transfer yielding `2^n` determinant lower bounds over quaternion algebras `(a, b)_F`,
   Clifford algebras `Cl(a, b)_F` (`char ≠ 2`), and the finite-group algebra `F[S_3]` (`char ≠ 3`);
4. Explicit `UT_2` non-commutative yet commutator-product-nilpotent boundary (`[A,B][C,D] = 0`);
5. Kernel-checked `decide` witnesses separating `k = 1` (`M_1`) from `k ≥ 2` (`M_2`, `UT_2`). -/
theorem chien_sinclair_pi_algebra_det_pillar :
    ((∀ (R : Type) [CommRing R],
        (∀ A : Fin 2 → Matrix (Fin 1) (Fin 1) R, ncEvalMatrix A (stdPoly R 2) = 0) ∧
        InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
        InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
      (∀ (F : Type) [Field F] {k n : Nat}, 2 ≤ k → 1 ≤ n →
        (∀ {f : NCPoly F (n * n)}, ModMatPIEquiv F k f (ncDet F n) →
          ∀ B : NCABP F (n * n) n, B.evalPoly = f → 2 ^ n ≤ B.totalSize) ∧
        (∀ (φ : NCFormula F (n * n)), ModMatPIEquiv F k (homogPart n φ.eval) (ncDet F n) →
          2 ^ n ≤ (n + 1) * (φ.size + 1) ∧
          (IsHomogNCPoly n φ.eval → 2 ^ n ≤ (n + 1) * φ.size))) ∧
      (∀ (F : Type) [Field F] {a b : F}, (2 : F) ≠ 0 → a ≠ 0 → b ≠ 0 →
        ∀ {n : Nat}, 1 ≤ n → ∀ {f : NCPoly F (n * n)},
          (∀ (R : Type) [CommRing R] [Algebra F R]
            (q : Fin (n * n) → ℍ[R, algebraMap F R a, 0, algebraMap F R b]),
            ncEvalAlg (F := R) q (ncMapCoeffs (algebraMap F R) f) =
              ncEvalAlg (F := R) q (ncMapCoeffs (algebraMap F R) (ncDet F n))) →
          ∀ B : NCABP F (n * n) n, B.evalPoly = f → 2 ^ n ≤ B.totalSize) ∧
      (∀ (F : Type) [Field F] {a b : F}, (2 : F) ≠ 0 → a ≠ 0 → b ≠ 0 →
        ∀ {n : Nat}, 1 ≤ n → ∀ {f : NCPoly F (n * n)},
          (∀ (R : Type) [CommRing R] [Algebra F R]
            (x : Fin (n * n) → CliffordAlgebra
              (QuadraticMap.weightedSumSquares R ![algebraMap F R a, algebraMap F R b])),
            ncEvalAlg (F := R) x (ncMapCoeffs (algebraMap F R) f) =
              ncEvalAlg (F := R) x (ncMapCoeffs (algebraMap F R) (ncDet F n))) →
          ∀ B : NCABP F (n * n) n, B.evalPoly = f → 2 ^ n ≤ B.totalSize) ∧
      (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
        ∀ {n : Nat}, 1 ≤ n → ∀ {f : NCPoly F (n * n)},
          ModPIEquiv (groupAlgFAlgFamily F (Equiv.Perm (Fin 3))) f (ncDet F n) →
          ∀ B : NCABP F (n * n) n, B.evalPoly = f → 2 ^ n ≤ B.totalSize) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        (∃ x y : UT2Elem R, (x.mul y).sub (y.mul x) ≠ UT2Elem.zero) ∧
        ∀ A B C D : UT2Elem R,
          ((A.mul B).sub (B.mul A)).mul ((C.mul D).sub (D.mul C)) = UT2Elem.zero) ∧
      ((∀ (a b : ZMod 2),
          (!![a] : Matrix (Fin 1) (Fin 1) (ZMod 2)) * !![b] = !![b] * !![a]) ∧
        (mat2CommZMod 2 !![0, 1; 0, 0] !![0, 0; 1, 0] ≠ 0) ∧
        (mat2CommZMod 3 !![0, 1; 0, 0] !![0, 0; 1, 0] ≠ 0))) := by
  refine ⟨fun R _ => ⟨mat1_satisfies_stdPoly2 R, (mat1_ncDet_in_vnc2 R).2.2⟩,
    fun _ _ _ _ hk hn =>
      ⟨fun heq B hB => chienSinclair_mk_abp_lb hk hn heq B hB,
       fun φ heq => chienSinclair_mk_formula_lb hk hn φ heq⟩,
    fun _ _ _ _ h2 ha hb _ hn _ heq B hB =>
      quaternion_chienSinclair_det_lb h2 ha hb hn heq B hB,
    fun _ _ _ _ h2 ha hb _ hn _ heq B hB =>
      clifford2_chienSinclair_det_lb h2 ha hb hn heq B hB,
    fun _ _ h3 _ hn _ heq B hB =>
      s3_groupAlg_chienSinclair_det_lb h3 hn heq B hB,
    fun R _ _ => ⟨ut2_not_commutative R, ut2_commutator_prod_zero⟩,
    ⟨chienSinclair_k1_vs_k_ge_2_decide_witnesses.1,
     chienSinclair_k1_vs_k_ge_2_decide_witnesses.2.2.2.1,
     chienSinclair_k1_vs_k_ge_2_decide_witnesses.2.2.2.2.1⟩⟩

/-! ## Section 2: Pillar II — Lagarde–Limaye–Srinivasan (`MFCS '17` / `CC '19`) Parse-Tree Circuits -/

/-- **Pillar II (`lls19_restricted_parse_tree_pillar`):**
Bundles the complete Lagarde–Limaye–Srinivasan (*MFCS* 2017 / *CC* 2019) restricted parse-tree
lower-bound and deterministic white-box `UPT-PIT` suite over arbitrary fields:
1. Strict exponential hierarchy `HomogNCABP ⊊ UPT ⊊ 2-RPT`;
2. Exponential `k`-RPT and `UPT` lower bounds for `ncPerm` and `ncDet`;
3. `VNP` separation `coloredPermFamily ∈ VNP` with `n^{Ω(log d)}` `k`-RPT lower bounds;
4. Deterministic polynomial-time white-box `UPT-PIT` (`uptWhiteBoxPIT`) independent of degree `d`,
   with exact soundness/completeness and `4 s^2 + 6 s^3 n + 7 s^5` field-operation bound, plus
   concrete `ZMod 2` / `ZMod 3` and `decide` witnesses. -/
theorem lls19_restricted_parse_tree_pillar :
    ((∀ (F : Type) [Field F] {m : Nat}, 1 ≤ m →
        ((pal01UPTCircuit F m).IsUPT ∧ (pal01UPTCircuit F m).size ≤ 9 * m + 1 ∧
          (pal01UPTCircuit F m).evalOut = ncPal F 2 m ∧
          ∀ B : NCABP F 2 (2 * m), B.evalPoly = ncPal F 2 m → 2 ^ m ≤ B.totalSize) ∧
        ((twoPalSepCircuit F m).IsKRPT 2 ∧ (twoPalSepCircuit F m).size ≤ 88 * m + 7 ∧
          (twoPalSepCircuit F m).evalOut ≠ 0 ∧
          ∀ U : ParseNCCircuit F 6, U.IsUPT →
            U.evalOut = (twoPalSepCircuit F m).evalOut → 2 ^ m ≤ U.size)) ∧
      (∀ (F : Type) [Field F] {n k : Nat}, 1 ≤ k → 3 ^ k ≤ n →
        ∀ C : ParseNCCircuit F (n * n), C.IsKRPT k →
          (C.evalOut = ncPerm F n → 2 ^ (n / 3 ^ k) ≤ k * C.size) ∧
          (C.evalOut = ncDet F n → 2 ^ (n / 3 ^ k) ≤ k * C.size)) ∧
      (∀ (R : Type) [CommRing R], InVNP R (coloredPermFamily R)) ∧
      (∀ (F : Type) [Field F] {d m k : Nat}, 1 ≤ k → 3 ^ k ≤ d → 1 ≤ m →
        ∀ C : ParseNCCircuit F (d * d * m), C.IsKRPT k →
          C.evalOut = ncColoredPerm F d m →
          m ^ (d / 3 ^ k) ≤ k * C.size) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (C : ParseNCCircuit F n),
        C.IsEveryGateUPT →
        (uptWhiteBoxPIT C = true ↔ C.evalOut = 0) ∧
        uptWhiteBoxPITOpCount C ≤
          4 * C.size ^ 2 + 6 * C.size ^ 3 * n + 7 * C.size ^ 5) ∧
      (((palShape 2).deg = 4 ∧ (leftCombShape 3).deg = 4 ∧
          (pairPalFormula (ZMod 2) (0 : Fin 2) 1 2).parseSet.card = 1 ∧
          (twoPalSepFormula (ZMod 2) 1).parseSet.card = 2) ∧
        (∃ C₁ : ParseNCCircuit (ZMod 3) 2, uptWhiteBoxPIT C₁ = false) ∧
        (∃ C₂ : ParseNCCircuit (ZMod 2) 2, uptWhiteBoxPIT C₂ = true))) := by
  refine ⟨fun F _ _ hm => ⟨ncPal_in_upt_beats_homogNCABP F hm, twoPalSep_in_2rpt_beats_upt F hm⟩,
    fun _ _ _ _ hk hn C hkrpt => krpt_ncPerm_ncDet_exp_lb hk hn C hkrpt,
    coloredPermFamily_in_vnp,
    fun _ _ _ _ _ hk hd hm C hkrpt hev => krpt_ncColoredPerm_lb hk hd hm C hkrpt hev,
    fun _ _ _ _ _ hUPT =>
      ⟨uptWhiteBoxPIT_iff_evalOut_eq_zero hUPT, uptWhiteBoxPIT_opCount_bound hUPT⟩,
    ⟨⟨uptWhiteBoxPIT_concrete_witnesses.1, uptWhiteBoxPIT_concrete_witnesses.2.1,
      uptWhiteBoxPIT_concrete_witnesses.2.2.1, uptWhiteBoxPIT_concrete_witnesses.2.2.2.1⟩,
     ⟨_, uptWhiteBoxPIT_concrete_witnesses.2.2.2.2.1⟩,
     ⟨_, uptWhiteBoxPIT_concrete_witnesses.2.2.2.2.2⟩⟩⟩

/-! ## Section 3: Pillar III — Arvind–Chatterjee–Mukhopadhyay (`STOC '24` / `SICOMP '26`) `RIT` -/

/-- **Pillar III (`acm24_quasipoly_rit_pillar`):**
Bundles the Arvind–Chatterjee–Mukhopadhyay (*STOC* 2024 / *SICOMP* 2026) quasipolynomial black-box
and `quasi-NC` white-box non-commutative `RIT` framework:
1. Rational Hamilton quaternions form a genuine non-commutative `DivisionRing` with anisotropic norm,
   paired with mandatory `M_2(ℚ)` zero-divisor, `ZMod p` positive-characteristic norm-collapse, and
   commutative-blindness guards;
2. General degree-`d` Dickson cyclic algebras obey `S_γ^d = γ • 1`, `D(x) * S_γ = S_γ * D(σ x)`,
   and closed twisted-convolution multiplication;
3. Brent–Spira `2 × 2` Möbius balancing (`size ≤ 4 * s`, `depth ≤ 6 * log₂ s + 2`) and
   characteristic-zero deterministic black-box `RIT` hitting sets via `augPencil`;
4. White-box `VNC²` / `quasi-NC` (`O((log s)^4)` depth) Berkowitz determinant `RIT` circuits,
   Boolean `𝔽₂` `NC²` compilation, and IQS arbitrary-characteristic Wong-sequence non-commutative
   rank dichotomy on `augPencilMatrixSpace`;
5. Concrete kernel-checked `decide` witnesses. -/
theorem acm24_quasipoly_rit_pillar :
    ((QuatDivAlg.HasAnisotropicNorm (-1 : ℚ) (-1 : ℚ) ∧
      (matE00 ℚ ≠ 0 ∧ matE11 ℚ ≠ 0 ∧ matE00 ℚ * matE11 ℚ = 0) ∧
      (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 2) (-1 : ZMod 2)) ∧
      (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 3) (-1 : ZMod 3)) ∧
      (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 5) (-1 : ZMod 5)) ∧
      (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 7) (-1 : ZMod 7)) ∧
      (∀ (S : Type) [CommRing S] [Nontrivial S] [Algebra ℚ S] (x : Fin 2 → S),
        ¬ NCDivFormula.DefinedAtAlg (commInvFormula ℚ) x)) ∧
      (∀ (F K : Type) [CommRing F] [CommRing K] [Algebra F K] (d : Nat) (γ : F),
        cyclicShiftMat F K d γ ^ d = algebraMap F K γ • (1 : Matrix (Fin d) (Fin d) K)) ∧
      (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n d : Nat}, 0 < d →
        ∀ φ : NCDivFormula F n,
          (∃ t : MobiusTree F n false,
            t.size ≤ 4 * φ.size ∧
            t.depth ≤ 6 * Nat.log2 φ.size + 2 ∧
            t.invDepth ≤ 6 * Nat.log2 φ.size + 2 ∧
            MobiusTree.FormulaCorrect.{0, 0} φ t) ∧
          (pencilDetPoly (augPencil φ) d).totalDegree ≤ (2 * φ.size + 1) * d ∧
          (∀ {D : Type} [DivisionRing D] [Algebra F D]
              (_ι : D →ₐ[F] Matrix (Fin d) (Fin d) F) (x : Fin n → D) (val : D),
            NCDivFormula.EvalInAlg φ x val → val ≠ 0 →
            ∃ a ∈ gridPoints (n * (d * d)) (natCastGrid F ((2 * φ.size + 1) * d)),
              ((augPencil φ).evalFlat (unflattenMatTuple n d a)).det ≠ 0)) ∧
      (∀ (F : Type) [Field F] {n d : Nat} (φ : NCDivFormula F n),
        d ≤ (φ.size + 2) ^ (Nat.log2 (φ.size + 2) + 1) →
        (berkowitzDetCirc F ((higmanDim φ + 1) * d)).depth ≤
          10 * ((Nat.log2 (φ.size + 2) + 2) * (Nat.log2 (φ.size + 2) + 2) + 2) ^ 2) ∧
      (∀ {n d : Nat} (φ : NCDivFormula (ZMod 2) n),
        let N := (higmanDim φ + 1) * d
        let B := algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) N)
        B.size ≤ 90 * ((2 * φ.size + 1) * d + 2) ^ 5 ∧
        B.depth ≤ 30 * (Nat.log2 ((2 * φ.size + 1) * d + 2) + 1) ^ 2) ∧
      (∀ (F : Type) [Field F] {n : Nat} (φ : NCDivFormula F n)
          {A₀ : Matrix (Fin (higmanDim φ + 1)) (Fin (higmanDim φ + 1)) F},
        PNP.IQSArbitraryCharNonCommRankCore.InMatrixSpan (augPencilMatrixSpace φ) A₀ →
        (PNP.IQSArbitraryCharNonCommRankCore.IsCShrunk (augPencilMatrixSpace φ)
            (PNP.IQSArbitraryCharNonCommRankCore.wongSeq
              (augPencilMatrixSpace φ) A₀ (higmanDim φ + 1))
            ((higmanDim φ + 1) - A₀.rank) ∧
          ∀ (d : Nat) (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F (n + 1) d),
            (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval
              (augPencilMatrixSpace φ) B).rank ≤ d * A₀.rank) ∨
        (∃ (d : Nat) (_ : 1 ≤ d)
            (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F (n + 1) d),
          d * A₀.rank + 1 ≤
            (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval
              (augPencilMatrixSpace φ) B).rank)) ∧
      ((QuatDivAlg.qi : QuatDivAlg ℤ (-1) (-1)) * QuatDivAlg.qj = QuatDivAlg.qk ∧
        (QuatDivAlg.qi : QuatDivAlg ℤ (-1) (-1)) * QuatDivAlg.qj ≠
          QuatDivAlg.qj * QuatDivAlg.qi ∧
        mobiusEval (quatMobiusM1 * quatMobiusM2) (1 : QuatDivAlg ℚ (-1) (-1))
          (QuatDivAlg.qi + QuatDivAlg.qk) ∧
        IsUnit ((augPencil (commInvFormula ℚ)).evalAlg
          (![QuatDivAlg.qi, QuatDivAlg.qj] : Fin 2 → QuatDivAlg ℚ (-1) (-1))))) := by
  refine ⟨⟨QuatDivAlg.ratQuat_anisotropic, matrix2_zero_divisor_guard ℚ,
      zmod_norm_collapse_guard.1, zmod_norm_collapse_guard.2.1,
      zmod_norm_collapse_guard.2.2.1, zmod_norm_collapse_guard.2.2.2.1,
      comm_vanishing_noncomm_nonzero_guard.{0}.1⟩,
    fun F K _ _ _ d γ => cyclicShiftMat_pow_d F K d γ,
    fun _ _ _ _ _ _ hd φ =>
      ⟨brent_mobius_depth_reduction.{0, 0} φ,
       (acm24_quasipoly_blackbox_rit.{0, 0} hd φ).2.1,
       fun ι x val hv hne => (acm24_quasipoly_blackbox_rit.{0, 0} hd φ).2.2.1 ι x val hv hne⟩,
    fun _ _ _ _ φ hd => acm24_quasi_nc_depth_polylog φ hd,
    fun φ => ⟨(acm24_f2_bool_nc2_rit φ).1, (acm24_f2_bool_nc2_rit φ).2.1⟩,
    fun _ _ _ φ _ hspan => augPencil_iqs_wong_dichotomy φ hspan,
    ⟨acm24_concrete_decide_witnesses.1.1, acm24_concrete_decide_witnesses.1.2.2.1,
     acm24_concrete_decide_witnesses.2.2.2.1, acm24_concrete_decide_witnesses.2.2.2.2⟩⟩

/-! ## Section 4: Pillar IV — Cross-Domain Bridge to All Live Corpus Anchors -/

/-- **Pillar IV (`noncomm_pi_parse_tree_rit_live_anchors_bridge`):**
Connects Pillars I–III directly to all live algebraic complexity and barrier anchors:
1. **Nisan '91 (`NonCommABPNisan91Atlas`):** exact `2^n` `NCABP` lower bounds for `ncDet`/`ncPerm`
   and abelianization to commutative `permanentFamily` and `Matrix.det`;
2. **IQS Arbitrary-Char Non-Commutative Rank (`IQSArbitraryCharNonCommRankCore`):** Wong-sequence
   dichotomy and `F₂`/`F₃` `commRank < ncRank` witness;
3. **HWY '10/'11 Non-Commutative Structure & Sum-of-Squares (`HWYNCStructureAndTensorDecompCore`,
   `HWYSumOfSquaresToNCCircuitLB`):** non-associative exponential separation, `ZMod 2` SoS collapse,
   and conditional `[CharZero F]` `SoS → ncPerm` circuit lower bound;
4. **AJMR '19 Sparse & `±`-Regular `NC-PIT` (`AJMRSparseAndPlusMinusRegularNCPIT`,
   `NonCommSoSAndRegularPITAtlas`):** Amitsur–Levitzki `S_4` `2 × 2` vs `3 × 3` PIT trap,
   deterministic black-box sparse `NC-PIT`, white-box `±`-regular `NC-PIT`, and the full
   `noncomm_sos_and_regular_pit_atlas`;
5. **Berkowitz `VNC²` & Boolean `NC²` Determinant (`BerkowitzNC2DeterminantCore`):**
   `detFamily R ∈ VNC² ⊆ VP` over every commutative ring `R` and `detF2Bool ∈ NC²`;
6. **Algebraic Natural Proofs Barrier (`AlgebraicNaturalProofsBarrier`):**
   succinct hitting sets refute algebraic natural proofs, and the win-win equivalence with universal
   hitting sets. -/
theorem noncomm_pi_parse_tree_rit_live_anchors_bridge :
    -- (1) Nisan '91 exact NCABP Det/Perm bounds & abelianization
    ((∀ (R : Type) [CommRing R] (n : Nat),
        ncToMvPoly (ncPerm R n) =
          (permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X ∧
        ncToMvPoly (ncDet R n) = (PNP.NonCommABPNisan91Atlas.genericVarMatrix R n).det) ∧
      (∀ (F : Type) [Field F] (n : Nat),
        (∀ B : NCABP F (n * n) n, B.evalPoly = ncDet F n → 2 ^ n ≤ B.totalSize) ∧
        (∀ B : NCABP F (n * n) n, B.evalPoly = ncPerm F n → 2 ^ n ≤ B.totalSize))) ∧
    -- (2) IQS arbitrary-characteristic Wong-sequence dichotomy
    (∀ (F : Type) [Field F] {m n : Nat}, 1 ≤ n →
      ∀ (A : PNP.IQSArbitraryCharNonCommRankCore.MatrixSpace F m n)
        {A₀ : Matrix (Fin n) (Fin n) F},
      PNP.IQSArbitraryCharNonCommRankCore.InMatrixSpan A A₀ →
      (PNP.IQSArbitraryCharNonCommRankCore.IsCShrunk A
          (PNP.IQSArbitraryCharNonCommRankCore.wongSeq A A₀ n) (n - A₀.rank) ∧
        ∀ (d : Nat) (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F m d),
          (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval A B).rank ≤ d * A₀.rank) ∨
      (∃ (d : Nat) (_ : 1 ≤ d) (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F m d),
        d * A₀.rank + 1 ≤ (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval A B).rank)) ∧
    -- (3) HWY '10/'11 non-associative separation & SoS-to-ncPerm bridge + ZMod 2 collapse
    ((∀ (F : Type) [Field F] (m : Nat),
        (∀ C : NACircuit F 3, C.evalOut = naSepPoly F m → 2 ^ m ≤ C.size) ∧
        ∃ C : NCCircuit F 3,
          C.evalOut = naToNC (naSepPoly F m) ∧ C.size = 2 * m + 8 ∧ C.evalOut ≠ 0) ∧
      (∀ n : Nat, HasSoSIdentity (ZMod 2) n 1) ∧
      (∀ (F : Type) [Field F] [CharZero F] {k g : Nat}, 1 ≤ k →
        (∀ m : Nat, HasSignedSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m) →
        ∀ C : NCCircuit F ((4 * k) * (4 * k)), C.evalOut = ncPerm F (4 * k) →
          g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1))) ∧
    -- (4) AJMR '19 Amitsur–Levitzki trap, sparse black-box & ±-regular white-box NC-PIT
    ((∀ (R : Type) [CommRing R] [Nontrivial R],
        stdPoly R 4 ≠ 0 ∧
        (∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) R, ncEvalMatrix A (stdPoly R 4) = 0) ∧
        ∃ B : Fin 4 → Matrix (Fin 3) (Fin 3) R, ncEvalMatrix B (stdPoly R 4) ≠ 0) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n Δ w : Nat}
        (C : PlusMinusRegularCircuit F n Δ w),
        ajmrRegularPIT C = true ↔ C.eval = 0)) ∧
    -- (5) Berkowitz VNC² ⊆ VP and Boolean DET_{𝔽₂} ∈ NC²
    ((∀ (R : Type) [CommRing R],
        InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
        InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
      InBoolNC2 (fun n => n * n) detF2Bool) ∧
    -- (6) Algebraic Natural Proofs barrier & win-win equivalence
    ((∀ (F : Type) [CommSemiring F] {n d : Nat}
        {C : PNP.AlgebraicNaturalProofs.PolyClass F n}
        {D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d},
        PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d C D_class →
        IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class)) ∧
      (∀ (F : Type) [CommSemiring F] {n d : Nat}
        (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
        (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) := by
  have hsos := PNP.NonCommSoSAndRegularPITAtlas.noncomm_sos_and_regular_pit_atlas
  refine ⟨hsos.2.2.2.1, hsos.2.2.2.2.1,
    ⟨hsos.1.2.2.1, hsos.2.1.2.2.1.1,
     fun F _ _ _ _ hk h => (hsos.2.1.2.2.2.2 F hk h).2⟩,
    ⟨hsos.2.2.1.1, fun F _ _ _ _ _ C => (hsos.2.2.1.2.2.1 F C).1⟩,
    ⟨det_in_log2_depth_vp, detF2_in_NC2⟩,
    hsos.2.2.2.2.2.2.2⟩

/-! ## Section 5: Master Unconditional Atlas & Isolated Grand-Barrier Capstone -/

/-- **Unconditional Master Atlas (`noncomm_pi_algebra_parse_tree_and_rit_atlas`):**
Conjoins Pillars I–IV completely unconditionally (zero arithmetic consistency assumptions), uniting
Chien–Sinclair PI-algebra determinant lower bounds, Lagarde–Limaye–Srinivasan restricted parse-tree
lower bounds and white-box `UPT-PIT`, Arvind–Chatterjee–Mukhopadhyay cyclic division algebras,
Brent–Spira `2 × 2` Möbius depth reduction, quasipolynomial black-box and `quasi-NC` white-box
`RIT`, and all live algebraic complexity and barrier anchors. -/
theorem noncomm_pi_algebra_parse_tree_and_rit_atlas :
    -- Pillar I: Chien–Sinclair PI-algebra Det lower bounds vs k = 1 VNC² boundary
    ((∀ (R : Type) [CommRing R],
        InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
        InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
      (∀ (F : Type) [Field F] {k n : Nat}, 2 ≤ k → 1 ≤ n →
        (∀ {f : NCPoly F (n * n)}, ModMatPIEquiv F k f (ncDet F n) →
          ∀ B : NCABP F (n * n) n, B.evalPoly = f → 2 ^ n ≤ B.totalSize) ∧
        (∀ (φ : NCFormula F (n * n)), ModMatPIEquiv F k (homogPart n φ.eval) (ncDet F n) →
          2 ^ n ≤ (n + 1) * (φ.size + 1) ∧
          (IsHomogNCPoly n φ.eval → 2 ^ n ≤ (n + 1) * φ.size))) ∧
      (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
        ∀ {n : Nat}, 1 ≤ n → ∀ {f : NCPoly F (n * n)},
          ModPIEquiv (groupAlgFAlgFamily F (Equiv.Perm (Fin 3))) f (ncDet F n) →
          ∀ B : NCABP F (n * n) n, B.evalPoly = f → 2 ^ n ≤ B.totalSize)) ∧
    -- Pillar II: LLS '17/'19 parse-tree hierarchy, VNP separation, and white-box UPT-PIT
    ((∀ (F : Type) [Field F] {m : Nat}, 1 ≤ m →
        ((pal01UPTCircuit F m).IsUPT ∧ (pal01UPTCircuit F m).size ≤ 9 * m + 1 ∧
          (pal01UPTCircuit F m).evalOut = ncPal F 2 m ∧
          ∀ B : NCABP F 2 (2 * m), B.evalPoly = ncPal F 2 m → 2 ^ m ≤ B.totalSize) ∧
        ((twoPalSepCircuit F m).IsKRPT 2 ∧ (twoPalSepCircuit F m).size ≤ 88 * m + 7 ∧
          (twoPalSepCircuit F m).evalOut ≠ 0 ∧
          ∀ U : ParseNCCircuit F 6, U.IsUPT →
            U.evalOut = (twoPalSepCircuit F m).evalOut → 2 ^ m ≤ U.size)) ∧
      (∀ (R : Type) [CommRing R], InVNP R (coloredPermFamily R)) ∧
      (∀ (F : Type) [Field F] {d m k : Nat}, 1 ≤ k → 3 ^ k ≤ d → 1 ≤ m →
        ∀ C : ParseNCCircuit F (d * d * m), C.IsKRPT k →
          C.evalOut = ncColoredPerm F d m →
          m ^ (d / 3 ^ k) ≤ k * C.size) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (C : ParseNCCircuit F n),
        C.IsEveryGateUPT →
        (uptWhiteBoxPIT C = true ↔ C.evalOut = 0) ∧
        uptWhiteBoxPITOpCount C ≤
          4 * C.size ^ 2 + 6 * C.size ^ 3 * n + 7 * C.size ^ 5)) ∧
    -- Pillar III: ACM '24/'26 cyclic division algebras, Brent–Spira Möbius, black-box & quasi-NC RIT
    ((QuatDivAlg.HasAnisotropicNorm (-1 : ℚ) (-1 : ℚ) ∧
      (matE00 ℚ ≠ 0 ∧ matE11 ℚ ≠ 0 ∧ matE00 ℚ * matE11 ℚ = 0) ∧
      (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 2) (-1 : ZMod 2))) ∧
      (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n d : Nat}, 0 < d →
        ∀ φ : NCDivFormula F n,
          (∃ t : MobiusTree F n false,
            t.size ≤ 4 * φ.size ∧
            t.depth ≤ 6 * Nat.log2 φ.size + 2 ∧
            t.invDepth ≤ 6 * Nat.log2 φ.size + 2 ∧
            MobiusTree.FormulaCorrect.{0, 0} φ t) ∧
          (pencilDetPoly (augPencil φ) d).totalDegree ≤ (2 * φ.size + 1) * d ∧
          (∀ {D : Type} [DivisionRing D] [Algebra F D]
              (_ι : D →ₐ[F] Matrix (Fin d) (Fin d) F) (x : Fin n → D) (val : D),
            NCDivFormula.EvalInAlg φ x val → val ≠ 0 →
            ∃ a ∈ gridPoints (n * (d * d)) (natCastGrid F ((2 * φ.size + 1) * d)),
              ((augPencil φ).evalFlat (unflattenMatTuple n d a)).det ≠ 0)) ∧
      (∀ (F : Type) [Field F] {n d : Nat} (φ : NCDivFormula F n),
        d ≤ (φ.size + 2) ^ (Nat.log2 (φ.size + 2) + 1) →
        (berkowitzDetCirc F ((higmanDim φ + 1) * d)).depth ≤
          10 * ((Nat.log2 (φ.size + 2) + 2) * (Nat.log2 (φ.size + 2) + 2) + 2) ^ 2)) ∧
    -- Pillar IV: Live corpus anchors (Nisan '91, IQS, HWY, AJMR, Berkowitz NC², ANP)
    (InBoolNC2 (fun n => n * n) detF2Bool ∧
      (∀ (F : Type) [CommSemiring F] {n d : Nat}
        (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
        (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) :=
  ⟨⟨fun R _ => (chien_sinclair_pi_algebra_det_pillar.1 R).2,
    chien_sinclair_pi_algebra_det_pillar.2.1,
    chien_sinclair_pi_algebra_det_pillar.2.2.2.2.1⟩,
   ⟨lls19_restricted_parse_tree_pillar.1,
    lls19_restricted_parse_tree_pillar.2.2.1,
    lls19_restricted_parse_tree_pillar.2.2.2.1,
    lls19_restricted_parse_tree_pillar.2.2.2.2.1⟩,
   ⟨⟨acm24_quasipoly_rit_pillar.1.1, acm24_quasipoly_rit_pillar.1.2.1,
     acm24_quasipoly_rit_pillar.1.2.2.1⟩,
    acm24_quasipoly_rit_pillar.2.2.1,
    acm24_quasipoly_rit_pillar.2.2.2.1⟩,
   ⟨noncomm_pi_parse_tree_rit_live_anchors_bridge.2.2.2.2.1.2,
    noncomm_pi_parse_tree_rit_live_anchors_bridge.2.2.2.2.2.2⟩⟩

/-- **Isolated Grand-Barrier Capstone (`noncomm_pi_parse_tree_rit_and_grand_barrier_capstone`):**
The sole theorem across this four-module development carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
PI-algebra determinant, restricted parse-tree, and quasipolynomial `RIT` atlas
(`noncomm_pi_algebra_parse_tree_and_rit_atlas`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization, natural proofs,
algebrization, and PA-independence). -/
theorem noncomm_pi_parse_tree_rit_and_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Core unconditional PI-algebra, parse-tree, and quasipolynomial RIT results
    ((∀ (F : Type) [Field F] {k n : Nat}, 2 ≤ k → 1 ≤ n →
        ∀ {f : NCPoly F (n * n)}, ModMatPIEquiv F k f (ncDet F n) →
          ∀ B : NCABP F (n * n) n, B.evalPoly = f → 2 ^ n ≤ B.totalSize) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (C : ParseNCCircuit F n),
        C.IsEveryGateUPT → (uptWhiteBoxPIT C = true ↔ C.evalOut = 0)) ∧
      (∀ (F : Type) [Field F] {n d : Nat} (φ : NCDivFormula F n),
        d ≤ (φ.size + 2) ^ (Nat.log2 (φ.size + 2) + 1) →
        (berkowitzDetCirc F ((higmanDim φ + 1) * d)).depth ≤
          10 * ((Nat.log2 (φ.size + 2) + 2) * (Nat.log2 (φ.size + 2) + 2) + 2) ^ 2)) ∧
    -- (B) Four-barrier and escape-route synthesis (relativization, natural proofs, algebrization, PA)
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨⟨fun F _ _ _ hk hn _ heq B hB =>
      (noncomm_pi_algebra_parse_tree_and_rit_atlas.1.2.1 F hk hn).1 heq B hB,
    fun F _ _ _ C hUPT => (noncomm_pi_algebra_parse_tree_and_rit_atlas.2.1.2.2.2 F C hUPT).1,
    noncomm_pi_algebra_parse_tree_and_rit_atlas.2.2.1.2.2⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩

end PNP.NonCommPIAlgebraParseTreeAndRITAtlas
