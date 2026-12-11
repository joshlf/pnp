/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CILM18NonCommPinningAndDivCore
import PNP.CILM18SimpleMonotoneAlignmentCore
import PNP.CILM18AlignedAndMatrixCircuitCore
import PNP.CILM18IteratedLiftingAmplificationTheorem
import PNP.HWYSumOfSquaresToNCCircuitLB
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.CH23NonCommWeightedChainRuleCore
import PNP.MatrixMulTensorRankHK71Atlas
import PNP.AlgebraicNaturalProofsBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# CILM '18 Non-Commutative Hardness Amplification Atlas

This capstone atlas synthesizes the complete zero-black-box Lean 4 formalization of:
- **Marco L. Carmosino, Russell Impagliazzo, Shachar Lovett, & Ivan Mihajlin**,
  *"Hardness Amplification for Non-Commutative Arithmetic Circuits"*,
  *33rd Computational Complexity Conference (CCC 2018)*, LIPIcs Vol. 102, pp. 12:1–12:16,
  `doi:10.4230/LIPIcs.CCC.2018.12` (ECCC `TR18-095`, `https://eccc.weizmann.ac.il/report/2018/095/`),

together with nine algebraic-complexity and barrier anchors in this repository (`HWY11`, `Nisan91`,
`CH23`, `HK71`/Strassen, `AlgebraicNaturalProofsBarrier`, `NaturalProofsBarrier`,
`AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`).

All core CILM '18 algebraic theorems hold over arbitrary commutative semirings, commutative rings,
and fields of every characteristic (`char(F) = 0, 2, 3, 5, p`), without any characteristic-zero
restriction. The single Peano consistency hypothesis
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated to the final
grand-atlas capstone `cilm18_noncomm_hardness_amplification_grand_atlas`.

## Four-Pillar Structure

1. **Pillar I (`cilm18_pillar_I_complete_amplification_suite`):**
   Complete unconditional suite of repaired `CILM '18` theorems (`Lemmas 4, 5, 9, 10, 11, 13, 16`,
   `Theorems 1 & 2` for both Strassen `β = log_2 7` and arbitrary order-preserving bilinear schemes
   `BilinMatMulScheme F b R`, infinitely-often `Theorem 1`), all six exact counterexamples to
   published paper gaps (`[CILM18-E1]` through `[CILM18-E6]`), and the physical clocked `Type 0`
   `BMPolyTimeFn` explicitness preservation theorems (`bmPolyTimeFn_unliftStepWord`,
   `bmPolyTimeFn_unliftIterWord`, `bmPolyTimeFn_iterLiftCoeffOracle`, `natToBitsMSB_xTripleEquiv`).
2. **Pillar II (`cilm18_pillar_II_noncomm_and_matmul_landscape`):**
   Unconditional juxtaposition of CILM '18 threshold amplification with `HWY11` sum-of-squares to
   non-commutative permanent reductions, `Nisan91` exact `2^n` ABP / formula bounds for `det` and
   `perm`, `CH23` homogeneous non-commutative derivative circuits and zero-weight chain-rule
   counterexample, and `HK71`/Strassen `R(⟨2, 2, 2⟩) = 7` tensor-rank atlas.
3. **Pillar III (`cilm18_pillar_III_unconditional_barriers`):**
   Unconditional barrier synthesis pairing CILM '18 amplification with algebraic natural proofs
   (`AlgebraicNaturalProofsBarrier`), Razborov–Rudich Boolean natural proofs and `firstHardTable`
   anti-largeness (`NaturalProofsBarrier`), algebrization (`AlgebrizationBarrier`), and
   `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessed-lower-bound unprovability (`PichVTC0AndVNC1Unprovability`).
4. **Final Grand Atlas (`cilm18_noncomm_hardness_amplification_grand_atlas`):**
   Combines Pillars I–III with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
   `NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat` /
   `pa_cannot_prove_no_contradiction_trigger` under the strictly isolated
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption.
-/

namespace PNP.CILM18NonCommHardnessAmplificationAtlas

open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.HWYSumOfSquaresToNCCircuitLB
open PNP.CILM18NonCommPinningAndDivCore
open PNP.CILM18SimpleMonotoneAlignmentCore
open PNP.CILM18AlignedAndMatrixCircuitCore
open PNP.CILM18IteratedLiftingAmplificationTheorem
open PNP.AlgebraicNaturalProofsCore
open PNP.SelfReduciblePSPACE
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ConstructiveKarpLipton hiding Word

/-- **Pillar I (`cilm18_pillar_I_complete_amplification_suite`):**
Complete unconditional synthesis of all repaired `CILM '18` structural lemmas, amplification
theorems, all six counterexamples `[CILM18-E1]`–`[CILM18-E6]`, and the clocked `Type 0`
`BMPolyTimeFn` explicitness preservation theorems over arbitrary characteristic. -/
theorem cilm18_pillar_I_complete_amplification_suite :
    -- (1) All six counterexamples `[CILM18-E1]` through `[CILM18-E6]`
    ((∀ (F : Type) [Semiring F] [Nontrivial F] {m : Nat} (hm : 0 < m),
        let z0 : Fin m := ⟨0, hm⟩
        let u : NCPoly F (3 * m) := ncConst 1 + ncVar F (yIdx m 0 z0)
        let v : NCPoly F (3 * m) :=
          ncVar F (yIdx m 0 z0) * ncVar F (yIdx m 1 z0) * ncVar F (yIdx m 2 z0)
        deltaPin (.span 0 2) (u * v) ≠ paperLemma9NineWireRHS 0 2 u v) ∧
      (∀ (F : Type) [CommSemiring F] [Nontrivial F] {m : Nat} (hm : 0 < m),
        let j0 : Fin m := ⟨0, hm⟩
        let u : NCPoly F (3 * m) := ncConst 1
        let v : NCPoly F (3 * m) := ncVar F (yIdx m 2 j0)
        lambdaOp hm 2 j0 (u * v) ≠ lambdaOp hm 2 j0 u * v) ∧
      (((3 : ℝ) ^ (-(3 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 2 : ℝ) * 1) ^ (3 ^ 0) = 1 / 3 ∧
          (1 / 3 : ℝ) < (liftVarCount 1 0 : ℝ)) ∧
        ((3 : ℝ) ^ (-(3 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 2 : ℝ) * 1) ^ (3 ^ 1) = 1 ∧
          (1 : ℝ) ≠ (liftVarCount 1 1 : ℝ)) ∧
        ((3 : ℝ) ^ ((2 : Int) - 1 : ℝ) / 2 ≠ (3 : ℝ) ^ ((1 : Int) - 2 : ℝ) / 2)) ∧
      (∀ (F : Type) [CommSemiring F] [Nontrivial F],
        let x0 : NCPoly F 2 := ncVar F 0
        let x1 : NCPoly F 2 := ncVar F 1
        let A : Matrix (Fin 2) (Fin 2) (NCPoly F 2) := !![0, x0; 0, 0]
        let B : Matrix (Fin 2) (Fin 2) (NCPoly F 2) := !![0, 0; x1, 0]
        (A * B) 0 0 ≠ A 0 0 * B 0 0 + B 1 0 * A 0 1) ∧
      (∀ (F : Type) [Semiring F] [Nontrivial F] {m : Nat} (hm : 0 < m),
        let j0 : Fin m := ⟨0, hm⟩
        let u₁ : NCPoly F (3 * m) := ncMonomial [yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0] 1
        let u₂ : NCPoly F (3 * m) := ncMonomial [yIdx m 0 j0] 1
        let v₂ : NCPoly F (3 * m) := ncMonomial [yIdx m 1 j0, yIdx m 2 j0] 1
        gammaBody .nil .nil (u₁ * u₁) ≠ paperLemma10RestrictedRHS .nil .nil u₁ u₁ ∧
        gammaBody .nil .nil (u₂ * v₂) ≠ paperLemma10RestrictedRHS .nil .nil u₂ v₂) ∧
      ((4 : Nat) ≤ 2 * 2 ∧
        ((2 : ℝ) ^ (4 : Nat) < (4 : ℝ) ^ (4 : Nat)) ∧
        ((2 : ℝ) ^ (-(4 : ℝ)) * (4 : ℝ) ^ (4 : Nat) = (2 : ℝ) ^ (4 : Nat)))) ∧
    -- (2) Pinning, monotone alignment, matrix-circuit alignment, and single-step decoding
    --     (`Lemmas 9, 10, 13, 11, 4`)
    ((∀ (F : Type) [Semiring F] {m : Nat} (C : NCCircuit F (3 * m)),
        IsAligned3Poly C.evalOut →
        let P := cilm18_lemma9_general_to_pinned_build C
        P.size ≤ 82 * C.size ∧ P.evalOut = C.evalOut) ∧
      (∀ (F : Type) [CommSemiring F] {m : Nat} (P : PinnedCircuit3 F m),
        IsAligned3Poly P.evalOut →
        let A := cilm18_lemma10_simple_monotone_alignment_build P
        A.size ≤ 16000 * (m + 1) ^ 12 * P.size + 3 ∧
        A.evalOut = P.evalOut ∧
        A.toDecodedCircuit.evalOut = decodePoly3 m P.evalOut) ∧
      (∀ (F : Type) [CommSemiring F] {m : Nat} (hm : 0 < m) (P : PinnedCircuit3 F m),
        IsAligned3Poly P.evalOut →
        let M := cilm18_lemma13_pinned_to_matCircuit_build P
        M.size = P.size + 1 ∧
        M.evalOut ⟨0, hm⟩ ⟨0, hm⟩ = decodePoly3 m P.evalOut) ∧
      (∀ (F : Type) [CommRing F] {m : Nat}, 0 < m → ∀ (P : PinnedCircuit3 F m),
        IsAligned3Poly P.evalOut →
        ∃ A : AlignedCircuit3 F m,
          A.size ≤ 2 + (P.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) ∧
          A.evalOut = P.evalOut ∧
          A.toDecodedCircuit.evalOut = decodePoly3 m P.evalOut) ∧
      (∀ (F : Type) [CommSemiring F] {m : Nat}, 0 < m → ∀ (f : NCPoly F (m ^ 3))
          (C : NCCircuit F (3 * m)),
        C.evalOut = liftPoly3 m f →
        ∃ D : NCCircuit F (m ^ 3),
          D.size ≤ (82 * C.size + 1) * (m * m * (1 + 2 * m)) ∧ D.evalOut = f) ∧
      (∀ (F : Type) [CommRing F] {m : Nat}, 0 < m → ∀ (f : NCPoly F (m ^ 3))
          (C : NCCircuit F (3 * m)),
        C.evalOut = liftPoly3 m f →
        ∃ D : NCCircuit F (m ^ 3),
          D.size ≤ 2 + (82 * C.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) ∧
          ((D.size : ℝ) ≤ 5355 * (C.size : ℝ) * (m : ℝ) ^ (Real.logb 2 7)) ∧
          D.evalOut = f) ∧
      (∀ (F : Type) [CommSemiring F] {m b R : Nat}, 0 < m →
          BilinMatMulScheme F b R → 2 ≤ b → b ^ 2 < R →
        ∀ (f : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m)),
          C.evalOut = liftPoly3 m f →
          ∃ D : NCCircuit F (m ^ 3),
            D.size ≤ 1 + (82 * C.size + 1) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) ∧
            ((D.size : ℝ) ≤ (bilinDecodingConst b R : ℝ) * (C.size : ℝ) *
              (m : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ))) ∧
            D.evalOut = f)) ∧
    -- (3) Iterated lifting (`Lemma 5`), polynomial amplification (`Theorem 1`),
    --     constant-degree exponential amplification (`Theorem 2`), and i.o. `Theorem 1`
    ((∀ (F : Type) [CommRing F] {n : Nat}, 0 < n → ∀ (k : Nat)
          (f : NCPoly F (liftVarCount n k)) (C : NCCircuit F (9 * n)),
        C.evalOut = iterLiftPoly3 n k f →
        ∃ D : NCCircuit F (liftVarCount n k),
          (D.size : ℝ) * (9 * n : ℝ) ^ (Real.logb 2 7 / 2) ≤
            (5355 * (3 : ℝ) ^ (Real.logb 2 7 / 2)) ^ k *
              (liftVarCount n k : ℝ) ^ (Real.logb 2 7 / 2) * (C.size : ℝ) ∧
          D.evalOut = f) ∧
      (∀ (F : Type) [CommRing F] {α ε : ℝ}, 0 < α → 0 < ε →
        ∀ (P : ∀ N : Nat, NCPoly F N) (degP : Nat → Nat),
          (∀ N, IsHomogNCPoly (degP N) (P N)) →
          ∀ {C_d a : ℝ}, 0 ≤ C_d → 0 ≤ a →
            (∀ N : Nat, 1 ≤ N → (degP N : ℝ) ≤ C_d * (N : ℝ) ^ a) →
            ∀ (N₀ : Nat),
              (∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
                α * (N : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ)) →
              ∀ {c : ℝ}, 1 ≤ c →
                ∃ (k : Nat) (degQ : Nat → Nat) (D_Q a_Q : ℝ) (M₀ : Nat),
                  0 ≤ D_Q ∧ 0 ≤ a_Q ∧
                  (∀ m, IsHomogNCPoly (degQ m) (paddedIterLift P k m)) ∧
                  (∀ m, 9 ≤ m → (degQ m : ℝ) ≤ D_Q * (m : ℝ) ^ a_Q) ∧
                  (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedIterLift P k m →
                    (m : ℝ) ^ c ≤ (C.size : ℝ))) ∧
      (∀ (F : Type) [CommSemiring F] {b R : Nat}, BilinMatMulScheme F b R →
        2 ≤ b → b ^ 2 < R →
        ∀ {α ε : ℝ}, 0 < α → 0 < ε →
          ∀ (P : ∀ N : Nat, NCPoly F N) (degP : Nat → Nat),
            (∀ N, IsHomogNCPoly (degP N) (P N)) →
            ∀ {C_d a : ℝ}, 0 ≤ C_d → 0 ≤ a →
              (∀ N : Nat, 1 ≤ N → (degP N : ℝ) ≤ C_d * (N : ℝ) ^ a) →
              ∀ (N₀ : Nat),
                (∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
                  α * (N : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ) / 2 + ε) ≤ (C.size : ℝ)) →
                ∀ {c : ℝ}, 1 ≤ c →
                  ∃ (k : Nat) (degQ : Nat → Nat) (D_Q a_Q : ℝ) (M₀ : Nat),
                    0 ≤ D_Q ∧ 0 ≤ a_Q ∧
                    (∀ m, IsHomogNCPoly (degQ m) (paddedIterLift P k m)) ∧
                    (∀ m, 9 ≤ m → (degQ m : ℝ) ≤ D_Q * (m : ℝ) ^ a_Q) ∧
                    (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedIterLift P k m →
                      (m : ℝ) ^ c ≤ (C.size : ℝ))) ∧
      (∀ (F : Type) [CommRing F] {α ε : ℝ}, 0 < α → 0 < ε →
        ∀ (P : ∀ N : Nat, NCPoly F N) (d₀ : Nat),
          (∀ N, IsHomogNCPoly d₀ (P N)) →
          ∀ (N₀ : Nat),
            (∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
              α * (N : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ)) →
            ∃ (γ δ : ℝ) (degQ : Nat → Nat) (M₀ : Nat),
              0 < γ ∧ 0 < δ ∧
              (∀ m, IsHomogNCPoly (degQ m) (paddedVarDepthLift P γ m)) ∧
              (∀ m, degQ m ≤ d₀ * m) ∧
              (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedVarDepthLift P γ m →
                Real.exp ((m : ℝ) ^ δ) ≤ (C.size : ℝ))) ∧
      (∀ (F : Type) [CommSemiring F] {b R : Nat}, BilinMatMulScheme F b R →
        2 ≤ b → b ^ 2 < R →
        ∀ {α ε : ℝ}, 0 < α → 0 < ε →
          ∀ (P : ∀ N : Nat, NCPoly F N) (d₀ : Nat),
            (∀ N, IsHomogNCPoly d₀ (P N)) →
            ∀ (N₀ : Nat),
              (∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
                α * (N : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ) / 2 + ε) ≤ (C.size : ℝ)) →
              ∃ (γ δ : ℝ) (degQ : Nat → Nat) (M₀ : Nat),
                0 < γ ∧ 0 < δ ∧
                (∀ m, IsHomogNCPoly (degQ m) (paddedVarDepthLift P γ m)) ∧
                (∀ m, degQ m ≤ d₀ * m) ∧
                (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedVarDepthLift P γ m →
                  Real.exp ((m : ℝ) ^ δ) ≤ (C.size : ℝ))) ∧
      (∀ (F : Type) [CommRing F] {α ε : ℝ}, 0 < α → 0 < ε →
        ∀ (P : ∀ N : Nat, NCPoly F N),
          (∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
            ∀ C : NCCircuit F n, C.evalOut = P n →
              α * (n : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ)) →
          ∀ {c : ℝ}, 1 ≤ c →
            ∃ k : Nat, ∀ M₀ : Nat, ∃ m : Nat, M₀ ≤ m ∧
              ∀ C : NCCircuit F m, C.evalOut = paddedIterLift (selectorSumPoly P) k m →
                (m : ℝ) ^ c ≤ (C.size : ℝ))) ∧
    -- (4) Physical clocked `Type 0` `BMPolyTimeFn` explicitness preservation
    ((∀ (b : Nat) (j₀ j₁ j₂ : Fin (2 ^ b)),
        natToBitsMSB (3 * b) (xTripleEquiv (2 ^ b) (j₀, j₁, j₂)).val =
          natToBitsMSB b j₀.val ++ natToBitsMSB b j₁.val ++ natToBitsMSB b j₂.val) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn unliftStepWord ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn unliftIterWord ∧
      (∀ {coeffOracle : List Bool → List Bool},
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn coeffOracle →
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (iterLiftCoeffOracle coeffOracle))) :=
  ⟨⟨fun _ _ _ _ hm => (cilm18_E1_lemma9_nine_wire_counterexample hm).2.2,
    fun _ _ _ _ hm => cilm18_E2_lemma12_constant_left_pinning_counterexample hm,
    cilm18_E3_lemma5_formula_counterexample,
    fun _ _ _ => cilm18_E4_noncomm_swap_counterexample,
    fun _ _ _ _ hm => cilm18_E5_lemma10_omitted_terms_counterexample hm,
    cilm18_E6_appendixA_missing_two_pow_counterexample⟩,
   ⟨fun _ _ _ C hf => cilm18_lemma9_general_to_pinned C hf,
    fun _ _ _ P hf => cilm18_lemma10_simple_monotone_alignment P hf,
    fun _ _ _ hm P hf => cilm18_lemma13_pinned_to_matCircuit hm P hf,
    fun _ _ _ hm P hf => cilm18_lemma11_efficient_alignment_strassen hm P hf,
    fun _ _ _ hm f C hC => cilm18_lemma4_circuit_decoding_naive hm f C hC,
    fun _ _ _ hm f C hC => cilm18_lemma4_circuit_decoding_strassen hm f C hC,
    fun _ _ _ _ _ hm S hb hR f C hC =>
      cilm18_lemma4_circuit_decoding_bilinear hm S hb hR f C hC⟩,
   ⟨fun _ _ _ hn k f C hC => cilm18_lemma5_iterated_lifting_strassen hn k f C hC,
    fun _ _ _ _ hα hε P degP hPh _ _ hCd ha hdegP N₀ hlb _ hc =>
      cilm18_theorem1_poly_amplification_strassen hα hε P degP hPh hCd ha hdegP N₀ hlb hc,
    fun _ _ _ _ S hb hR _ _ hα hε P degP hPh _ _ hCd ha hdegP N₀ hlb _ hc =>
      cilm18_theorem1_poly_amplification_bilinear S hb hR hα hε P degP hPh hCd ha hdegP N₀ hlb hc,
    fun _ _ _ _ hα hε P d₀ hPh N₀ hlb =>
      cilm18_theorem2_const_deg_exp_amplification_strassen hα hε P d₀ hPh N₀ hlb,
    fun _ _ _ _ S hb hR _ _ hα hε P d₀ hPh N₀ hlb =>
      cilm18_theorem2_const_deg_exp_amplification_bilinear S hb hR hα hε P d₀ hPh N₀ hlb,
    fun _ _ _ _ hα hε P hio _ hc =>
      cilm18_theorem1_io_amplification_strassen hα hε P hio hc⟩,
   ⟨natToBitsMSB_xTripleEquiv,
    bmPolyTimeFn_unliftStepWord,
    bmPolyTimeFn_unliftIterWord,
    fun hcoeff => bmPolyTimeFn_iterLiftCoeffOracle hcoeff⟩⟩

/-- **Pillar II (`cilm18_pillar_II_noncomm_and_matmul_landscape`):**
Unconditional non-commutative algebraic-complexity and matrix-multiplication landscape pairing
`HWY11` sum-of-squares reductions, `Nisan91` exact `2^n` ABP/formula lower bounds for `det` and
`perm`, `CH23` homogeneous non-commutative first-derivative circuits and zero-weight chain-rule
counterexample, and `HK71`/Strassen exact tensor rank `R(⟨2, 2, 2⟩) = 7`. -/
theorem cilm18_pillar_II_noncomm_and_matmul_landscape :
    -- (1) `HWY11`: superlinear signed/complex sum-of-squares lower bounds imply exponential `ncPerm` LBs
    (∀ (F : Type) [Field F] [CharZero F] {k g : Nat}, 1 ≤ k →
      ((∀ m, PNP.HWYSumOfSquaresToNCCircuitLB.HasSignedSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m) →
        (∀ C : NCCircuit F 2, C.evalOut = ncSquare F 2 (2 * k) →
          g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)) ∧
        (∀ C : NCCircuit F ((4 * k) * (4 * k)), C.evalOut = ncPerm F (4 * k) →
          g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)))) ∧
    -- (2) `Nisan91`: exact `2^n` non-commutative ABP size and `2^n / (n + 1)` formula LB for `det`/`perm`
    (∀ (F : Type) [Field F] (n : Nat),
      (∀ B : NCABP F (n * n) n, B.evalPoly = ncDet F n → 2 ^ n ≤ B.totalSize) ∧
      (∀ B : NCABP F (n * n) n, B.evalPoly = ncPerm F n → 2 ^ n ≤ B.totalSize) ∧
      (minNCABPSize F n (ncDet F n) = 2 ^ n ∧ minNCABPSize F n (ncPerm F n) = 2 ^ n)) ∧
    -- (3) `CH23`: homogeneous non-commutative first-derivative circuit + zero-weight counterexample
    ((∀ (F : Type) [Field F] {n d : Nat} (C : HomogNCCircuit F n d),
        ∃ (C' : PNP.CH23NonCommWeightedChainRuleCore.NCArithDAG F n) (outs : Fin n → Nat),
          C'.WellFormed = true ∧ C'.IsHomogCircuit ∧
          C'.nonInputSize ≤
            3 * PNP.CH23NonCommWeightedChainRuleCore.NCArithDAG.ncCircuitNonInputSize
              C.toNCCircuit ∧
          C'.nonScalarSize ≤
            2 * PNP.CH23NonCommWeightedChainRuleCore.NCArithDAG.ncCircuitNonScalarSize
              C.toNCCircuit ∧
          PNP.CH23NonCommWeightedChainRuleCore.ComputesFirstDerivs C' C.toNCCircuit.evalOut outs) ∧
      (∀ (F : Type) [Field F],
        let vhat : NCPoly F 2 := ncVar F 0 + 1
        let f' : NCPoly F 3 := ncVar F 0 * ncVar F 2
        PNP.CH23NonCommWeightedChainRuleCore.firstDeriv (1 : Fin 2)
            (PNP.CH23NonCommWeightedChainRuleCore.substVar0 vhat f') ≠
          PNP.CH23NonCommWeightedChainRuleCore.substVar0 vhat
              (PNP.CH23NonCommWeightedChainRuleCore.firstDeriv (2 : Fin 3) f') +
            PNP.CH23NonCommWeightedChainRuleCore.firstDeriv (1 : Fin 2) vhat *
              PNP.CH23NonCommWeightedChainRuleCore.substVar0 vhat
                (PNP.CH23NonCommWeightedChainRuleCore.firstDeriv (0 : Fin 3) f'))) ∧
    -- (4) `HK71` + Strassen (1969): exact `R(⟨2, 2, 2⟩) = 7` over every field and `EGOW` rank
    ((∀ (F : Type) [Field F],
        PNP.HK71BilinearTensorRankCore.bilinearRank
            (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2) = 7 ∧
        ¬ PNP.HK71BilinearTensorRankCore.HasBilinearDecomp
            (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2) 6) ∧
      (∀ (R : Type) [Ring R] (k : Nat) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
        PNP.HK71StrassenRank7UpperCore.strassenPow2 k A B = A * B) ∧
      (∀ (F : Type) [Field F],
        PNP.EGOWSubadditiveRankMeasureCore.HasTensorRankAtMost
          (PNP.MatrixMulTensorRankHK71Atlas.tensor3ToEGOW
            (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2)) 7 ∧
        ¬ PNP.EGOWSubadditiveRankMeasureCore.HasTensorRankAtMost
          (PNP.MatrixMulTensorRankHK71Atlas.tensor3ToEGOW
            (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2)) 6)) :=
  ⟨fun _ _ _ _ _ hk =>
      (PNP.HWYSumOfSquaresToNCCircuitLB.hwy11_sos_superlinear_implies_exp_ncPerm_lb hk).1,
   fun F _ n =>
      let h := PNP.Nisan91ExpDetPermLowerBoundTheorem.nisan91_det_perm_exact_abp_lb F n
      ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩,
   ⟨fun _ _ _ _ C => PNP.CH23NonCommWeightedChainRuleCore.lemma11_homogNCCircuit_firstDeriv C,
    fun F _ => (PNP.CH23NonCommWeightedChainRuleCore.claim12_zero_weight_chain_rule_counterexample F).2.2.2⟩,
   ⟨fun F _ =>
      let h := PNP.MatrixMulTensorRankHK71Atlas.hk71_strassen69_matmul_tensor_rank_grand_atlas.1.1 F
      ⟨h.1, h.2.1⟩,
    PNP.MatrixMulTensorRankHK71Atlas.hk71_strassen69_matmul_tensor_rank_grand_atlas.2.1.2.1,
    fun F _ => PNP.MatrixMulTensorRankHK71Atlas.hk71_matMul_two_by_two_egow_exact_rank F⟩⟩

/-- **Pillar III (`cilm18_pillar_III_unconditional_barriers`):**
Unconditional five-barrier and bounded-arithmetic synthesis (zero Peano consistency hypothesis),
combining `AlgebraicNaturalProofsBarrier`, `NaturalProofsBarrier` (Razborov–Rudich barrier and
`firstHardTable` anti-largeness), `AlgebrizationBarrier`, and `PichVTC0AndVNC1Unprovability`. -/
theorem cilm18_pillar_III_unconditional_barriers :
    -- (1) Algebraic Natural Proofs: win-win dichotomy, succinct hitting-set barrier, and evasion
    ((∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d
          (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D) →
        IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d
          (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D))) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat)
          (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) ∧
    -- (2) Razborov–Rudich Boolean Natural Proofs barrier and `firstHardTable` anti-largeness
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    -- (3) Aaronson–Wigderson Algebrization barrier
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle bstarQBF)
          (qbfOracleSatBool bstarQBF)) ∧
      ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    -- (4) Pich bounded-arithmetic hierarchy `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` & unconditional `V⁰` impossibility
    (((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
        Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
        IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) :=
  ⟨⟨PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis.2.2.2.2.1,
    PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis.2.2.2.2.2.1⟩,
   ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS =>
      let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
      ⟨h.1, h.2.1⟩⟩,
   ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩⟩

/-- **Final Grand Atlas Capstone (`cilm18_noncomm_hardness_amplification_grand_atlas`):**
Master synthesis combining:
- `cilm18_pillar_I_complete_amplification_suite` (all `CILM '18` lemmas, Strassen & bilinear
  `Theorems 1 & 2`, i.o. `Theorem 1`, `[CILM18-E1]`–`[CILM18-E6]`, and clocked `BMPolyTimeFn`),
- `cilm18_pillar_II_noncomm_and_matmul_landscape` (`HWY11`, `Nisan91`, `CH23`, `HK71`/Strassen),
- `cilm18_pillar_III_unconditional_barriers` (Algebraic Natural Proofs, Razborov–Rudich,
  Algebrization, and Pich `V⁰/VTC⁰/VNC¹` bounded arithmetic), and
- `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` together with
  `NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat` and
  `pa_cannot_prove_no_contradiction_trigger` under the strictly isolated Peano consistency
  hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cilm18_noncomm_hardness_amplification_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar I: Complete CILM '18 amplification suite, counterexamples, & clocked explicitness
    ((∀ (F : Type) [CommRing F] {α ε : ℝ}, 0 < α → 0 < ε →
        ∀ (P : ∀ N : Nat, NCPoly F N) (degP : Nat → Nat),
          (∀ N, IsHomogNCPoly (degP N) (P N)) →
          ∀ {C_d a : ℝ}, 0 ≤ C_d → 0 ≤ a →
            (∀ N : Nat, 1 ≤ N → (degP N : ℝ) ≤ C_d * (N : ℝ) ^ a) →
            ∀ (N₀ : Nat),
              (∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
                α * (N : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ)) →
              ∀ {c : ℝ}, 1 ≤ c →
                ∃ (k : Nat) (degQ : Nat → Nat) (D_Q a_Q : ℝ) (M₀ : Nat),
                  0 ≤ D_Q ∧ 0 ≤ a_Q ∧
                  (∀ m, IsHomogNCPoly (degQ m) (paddedIterLift P k m)) ∧
                  (∀ m, 9 ≤ m → (degQ m : ℝ) ≤ D_Q * (m : ℝ) ^ a_Q) ∧
                  (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedIterLift P k m →
                    (m : ℝ) ^ c ≤ (C.size : ℝ))) ∧
      (∀ (F : Type) [CommRing F] {α ε : ℝ}, 0 < α → 0 < ε →
        ∀ (P : ∀ N : Nat, NCPoly F N) (d₀ : Nat),
          (∀ N, IsHomogNCPoly d₀ (P N)) →
          ∀ (N₀ : Nat),
            (∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
              α * (N : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ)) →
            ∃ (γ δ : ℝ) (degQ : Nat → Nat) (M₀ : Nat),
              0 < γ ∧ 0 < δ ∧
              (∀ m, IsHomogNCPoly (degQ m) (paddedVarDepthLift P γ m)) ∧
              (∀ m, degQ m ≤ d₀ * m) ∧
              (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedVarDepthLift P γ m →
                Real.exp ((m : ℝ) ^ δ) ≤ (C.size : ℝ))) ∧
      (∀ {coeffOracle : List Bool → List Bool},
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn coeffOracle →
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (iterLiftCoeffOracle coeffOracle))) ∧
    -- Pillar II: `HWY11`, `Nisan91`, `CH23`, and `HK71`/Strassen non-commutative & matmul landscape
    ((∀ (F : Type) [Field F],
        PNP.HK71BilinearTensorRankCore.bilinearRank
          (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2) = 7) ∧
      (∀ (F : Type) [Field F] (n : Nat),
        minNCABPSize F n (ncDet F n) = 2 ^ n ∧
          minNCABPSize F n (ncPerm F n) = 2 ^ n)) ∧
    -- Pillar III: Unconditional five-barrier & bounded-arithmetic contrast
    ((∀ (F : Type) [CommSemiring F] (n d : Nat)
        (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
        (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
      Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
        ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- Pillar IV: Consistency-gated `PA` unprovability & full 4-barrier grand synthesis
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ HasCircuitOfBitSize
          (evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) :=
  ⟨⟨cilm18_pillar_I_complete_amplification_suite.2.2.1.2.1,
    cilm18_pillar_I_complete_amplification_suite.2.2.1.2.2.2.1,
    cilm18_pillar_I_complete_amplification_suite.2.2.2.2.2.2⟩,
   ⟨fun F _ => (cilm18_pillar_II_noncomm_and_matmul_landscape.2.2.2.1 F).1,
    fun F _ n => (cilm18_pillar_II_noncomm_and_matmul_landscape.2.1 F n).2.2⟩,
   ⟨cilm18_pillar_III_unconditional_barriers.1.2,
    cilm18_pillar_III_unconditional_barriers.2.2.2.1.2.2.2.2.2⟩,
   ⟨PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat.2.2,
    PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.2.2.1,
    ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩⟩

end PNP.CILM18NonCommHardnessAmplificationAtlas
