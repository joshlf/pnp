import PNP.WilliamsPolynomialMethod
import PNP.WilliamsACC0Bridge
import PNP.WilliamsTC0AndNonUniformBarrier
import PNP.SymmetricAlternationKannan
import PNP.ObliviousSymmetricKannan
import PNP.SanthanamMA1LowerBound
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation
import PNP.GrandBarrierSynthesis

/-!
# Cross-Chokepoint Circuit, Quantifier, and Proof-Complexity Synthesis

This module synthesizes twelve specialized lower-bound and barrier modules
(covering the Williams polynomial method / `ACC⁰` / `TC⁰`, symmetric and
oblivious alternation / `MA/1`, `AC⁰` parity and depth-3 `TC⁰` natural-proofs
frontiers, and Resolution / bounded-depth Frege / feasible interpolation)
alongside `GrandBarrierSynthesis` into three structured layers:

1. **Section 1 — Strictly `[propext, Quot.sound]` Unconditional Separation Core
   (`phase2_choice_free_unconditional_separations`):**
   Unites every `Classical.choice`-free unconditional theorem across the
   polynomial-method/`ACC⁰`/`TC⁰`, threshold/natural-proofs, and
   proof-complexity fronts.
2. **Section 2 — Quantifier & Advice Lower-Bound Ladder
   (`phase2_quantifier_and_advice_ladder`,
   `satWord_inPPoly_karp_lipton_to_o2p_and_ma1_core`,
   `satWord_inPPoly_descent_through_o2p_and_ma1`):**
   Chains the complexity descent from uniform `Σ₃^p` and choice-free `Σ₂^p`
   through `S₂^p` and `S₂^p / 1`, oblivious `O₂^p` Karp–Lipton collapse and its
   zero-LEM finite-window dichotomy (`[propext, Quot.sound]`, plus the
   `O₂^p ⊆ P/poly` ceiling), down to Santhanam's `MA/1 ⊄ SIZE(n^k)` lower bound,
   the `MA/0` regime-spoofing obstruction, PRG-based `NP/1` lower bounds and
   choice-free `MA`-to-`NP` derandomization, and advice elimination iff regime
   decidability — together with the chain of conditional implications from
   `InPPoly SATCertificate.satWord`.
3. **Section 3 — Cross-Chokepoint Couplings & Master Panorama
   (`phase2_cross_chokepoint_couplings`,
   `phase1_phase2_choice_free_constructive_core`,
   `phase1_phase2_grand_chokepoint_panorama`):**
   - **Interpolation–PRF Dichotomy (`chokepoint2b_chokepoint3_interpolation_prf_dichotomy`):**
     Compiles `OracleCircuit.Circuit` ↔ `InterpCircuit` (`oracleToInterpCircuit`,
     `tc0ToInterpCircuit`, `interpToOracleCircuit`) and lifts
     `TC0Depth3CommitmentPair` into `CryptoCommitmentPair`, uniting depth-3
     `TC⁰` PRFs, anti-large evasion, `DAGRes` feasible interpolation, and
     cryptographic obstructions to feasible interpolation into a separation
     between `DAGRes` and `TC⁰`-Frege / `Frege` under `TC⁰` cryptography.
   - **Dual `ACC⁰` → Depth-3 `TC⁰` Wall (`symPlus_batch_speedup_blocked_io`,
     `chokepoint1_chokepoint2b_acc0_to_depth3_dual_wall`):**
     Proves constructively (`[propext, Quot.sound]`) that the `TC⁰` batch-evaluation
     state-space barrier falsifies the subexponential speedup hypothesis needed
     by `FasterThanBruteForceCAPP` and `williams_symPlus_implies_nexp_lower_bound`,
     pinpointing the `ACC⁰ → Depth-2 TC⁰ → Depth-3 TC⁰` boundary where both
     Williams's `fastZetaNat` algorithm and Razborov–Rudich natural proofs hit
     simultaneous walls.
   - **Master Panorama (`phase1_phase2_choice_free_constructive_core`,
     `phase1_phase2_grand_chokepoint_panorama`):**
     Composes `GrandBarrierSynthesis` with all separations, quantifier ladders,
     and cross-chokepoint couplings in this module.

**Scope boundary.** This module does NOT claim resolutions of unrelativized
`P ≠ NP`, `NP ⊄ P/poly`, `NEXP ⊄ TC⁰`, or unconditional `Frege` lower bounds;
all results are either unconditional separations in the stated restricted models
or explicitly conditional equivalences and barrier theorems.
-/

namespace PNP.ChokepointFrontierSynthesis

open PNP

/-! ## Section 1: Strictly `[propext, Quot.sound]` Phase-2 Unconditional Separation Core -/

/-- **Choice-Free Phase-2 Unconditional Separation Core (`[propext, Quot.sound]`):**
Unites every `Classical.choice`-free unconditional theorem across Chokepoint 1 (`E8`–`E10`),
Chokepoint 2B (`G8`–`G10`), and Chokepoint 3 (`H8`–`H10`). -/
theorem phase2_choice_free_unconditional_separations :
    -- ═══════════════════════════════════════════════════════════════════════
    -- Chokepoint 1 (`E8`–`E10`): Williams Polynomial Method, ACC^0, and TC^0
    -- ═══════════════════════════════════════════════════════════════════════
    ((∀ (n : Nat) (gs : List PNP.SATCertificate.BGate) (out : Nat)
        (cover : PNP.WilliamsPolynomialMethod.ProjectedBranchCover n gs.length
          (PNP.EasyWitnessWilliamsBridge.inputTaggedFormula n gs out)),
        cover.branchBound * 2 ^ cover.effVars < 2 ^ n →
        PNP.WilliamsPolynomialMethod.evalBranchCover cover.branches =
          PNP.FiniteSearch.sat (PNP.EasyWitnessWilliamsBridge.inputTaggedFormula n gs out) ∧
        PNP.WilliamsPolynomialMethod.evalBranchCoverCount cover.branches < 2 ^ n ∧
        2 ^ n ≤ 2 ^ (n + gs.length) ∧
        2 ^ (n + gs.length) ≤
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList
              (PNP.EasyWitnessWilliamsBridge.inputTaggedFormula n gs out))) ∧
      (∀ (n : Nat) (v : List Bool),
        v.length = 2 ^ n →
        PNP.WilliamsPolynomialMethod.fastZetaF2 n
          (PNP.WilliamsPolynomialMethod.fastZetaF2 n v) = v) ∧
      (∀ (n : Nat) (P : PNP.WilliamsACC0Bridge.IntPTF n),
        (∀ x : PNP.OracleCircuit.Word, x.length = n →
          P.evalMask (PNP.WilliamsPolynomialMethod.wordToMask x) =
            (PNP.WilliamsACC0Bridge.majMajParity n).eval x) →
        n ≤ P.deg) ∧
      (∀ {m : Nat}, 1 ≤ m → ∀ C : PNP.WilliamsACC0Bridge.ACC0Circuit m,
        let b := PNP.WilliamsTC0AndNonUniformBarrier.acc0MaxBoolFanIn C.gates
        let S := PNP.WilliamsTC0AndNonUniformBarrier.acc0MaxModFanIn C.gates
        let d := PNP.WilliamsTC0AndNonUniformBarrier.acc0Depth C.gates
        let B := PNP.WilliamsTC0AndNonUniformBarrier.acc0CompositeBound m b S d
        let Csym := PNP.WilliamsTC0AndNonUniformBarrier.compileACC0Composite m C
        Csym.deg = B.deg ∧
          Csym.weightBound = B.wt ∧
          Csym.terms.length ≤ B.len ∧
          (∀ mask < 2 ^ C.varCount,
            Csym.evalMask mask =
              C.eval (PNP.WilliamsPolynomialMethod.maskToWord C.varCount mask))) ∧
      (∀ {S D_bound splitK M_bound T_compile : Nat → Nat},
        PNP.WilliamsACC0Bridge.AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
        (∃ n₀ : Nat, ∀ n ≥ n₀,
          (S n + PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n +
              D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) →
        Nonempty (PNP.WilliamsTC0AndNonUniformBarrier.FasterThanBruteForceCAPP
          D_bound (PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile))) ∧
      (∀ n s W : Nat,
        ((n ≤ s * PNP.WilliamsTC0AndNonUniformBarrier.floorLog2 (2 * W + 1) →
            2 ^ n ≤ (2 * W + 1) ^ s) ∧
          (1 ≤ W → n ≤ s * PNP.WilliamsTC0AndNonUniformBarrier.ceilLog2 (2 * W + 1) →
            2 ^ n ≤ (2 * (2 * W + 1)) ^ s) ∧
          (n ≤ s → 2 ^ n ≤ 2 ^ s)) ∧
        ((∀ (enc : List Nat → Nat) (K : Nat),
            (∀ t₁ ∈ PNP.WilliamsTC0AndNonUniformBarrier.boundedNatTuples (2 * W + 1) s,
              ∀ t₂ ∈ PNP.WilliamsTC0AndNonUniformBarrier.boundedNatTuples (2 * W + 1) s,
              enc t₁ = enc t₂ → t₁ = t₂) →
            (∀ t ∈ PNP.WilliamsTC0AndNonUniformBarrier.boundedNatTuples (2 * W + 1) s,
              enc t < K) →
            (2 * W + 1) ^ s ≤ K) ∧
          (∀ (encSgn : PNP.OracleCircuit.Word → Nat) (K : Nat),
            (∀ u₁ ∈ PNP.ConstructiveKarpLipton.wordsOfLen s,
              ∀ u₂ ∈ PNP.ConstructiveKarpLipton.wordsOfLen s,
              encSgn u₁ = encSgn u₂ → u₁ = u₂) →
            (∀ u ∈ PNP.ConstructiveKarpLipton.wordsOfLen s, encSgn u < K) →
            2 ^ s ≤ K)) ∧
        (∀ (splitK M_bound T_compile : Nat → Nat),
          2 ^ n ≤ 2 ^ splitK n * M_bound n →
          2 ^ n ≤ PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n) ∧
        ((∀ g : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n,
            (PNP.WilliamsTC0AndNonUniformBarrier.ltfToIntPTF g).deg = 1) ∧
          ((PNP.WilliamsACC0Bridge.majMajParity n).level1.length ≤ n + 1 ∧
            (∀ x : PNP.OracleCircuit.Word, x.length = n →
              (PNP.WilliamsACC0Bridge.majMajParity n).eval x =
                PNP.AC0ParityLowerBound.parityWord x) ∧
            (∀ P : PNP.WilliamsACC0Bridge.IntPTF n,
              (∀ x : PNP.OracleCircuit.Word, x.length = n →
                P.evalMask (PNP.WilliamsPolynomialMethod.wordToMask x) =
                  (PNP.WilliamsACC0Bridge.majMajParity n).eval x) →
              n ≤ P.deg)) ∧
          (PNP.AC0ParityLowerBound.sumChoose n n = 2 ^ n) ∧
          (∀ (M W_b b : Nat), W_b < 2 ^ b → M * (n + b) + (M * W_b + 1) < 2 ^ n →
            ∃ T ∈ PNP.ConstructiveKarpLipton.wordsOfLen (2 ^ n),
              ¬∃ C : PNP.WilliamsACC0Bridge.SymPlusCircuit n,
                C.terms.length ≤ M ∧ C.weightBound ≤ W_b ∧
                  (List.range (2 ^ n)).map C.evalMask = T)) ∧
        (∀ C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n),
          (∀ g ∈ C.gates, g.weightSum ≤ W) →
          (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
            ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
            C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
          2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
            2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)))) ∧
    -- ═══════════════════════════════════════════════════════════════════════
    -- Chokepoint 2B (`G8`–`G10`): AC^0, Depth-2/3 TC^0, and Natural Proofs Evasion
    -- ═══════════════════════════════════════════════════════════════════════
    ((∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
        (∀ n, (C n).WellFormed) →
        (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) →
        (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)) ∧
      (PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
        ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord ∧
        (∀ n, (PNP.ThresholdAndNaturalProofsFrontier.parityTC0Circuit n).WellFormed ∧
          (PNP.ThresholdAndNaturalProofsFrontier.parityTC0Circuit n).depth = 2 ∧
          (PNP.ThresholdAndNaturalProofsFrontier.parityTC0Circuit n).gates.length ≤ 2 * n + 3 ∧
          (PNP.ThresholdAndNaturalProofsFrontier.parityTC0Circuit n).maxAbsWeight ≤ 1 ∧
          ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
            (PNP.ThresholdAndNaturalProofsFrontier.parityTC0Circuit n).eval x =
              PNP.AC0ParityLowerBound.parityWord x)) ∧
      (∀ (n W : Nat) (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
        2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
          2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      (PNP.Depth3TC0AndPRFFrontier.InDepth3TC0
          (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family []) ∧
        PNP.ThresholdAndNaturalProofsFrontier.InTC0
          (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family []) ∧
        ¬ PNP.Depth3TC0AndPRFFrontier.InDepth2PolyWeightTC0
          (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family []) ∧
        (∀ k : PNP.OracleCircuit.Word,
          ¬ PNP.Depth3TC0AndPRFFrontier.InDepth2PolyWeightTC0
            (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family k))) ∧
      (∀ {A k : Nat} {invDenom : Nat → Nat}
        (F : PNP.ThresholdAndNaturalProofsFrontier.TC0PRFEnsemble 3 A k)
        (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)),
          PNP.Depth3TC0AndPRFFrontier.tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k)
        (IsEasy : PNP.NaturalProofsBarrier.TruthTableProperty → Prop),
        (∀ D : PNP.NaturalProofsBarrier.TruthTableProperty, IsEasy D →
          ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
            PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage
              (PNP.Depth3TC0AndPRFFrontier.tc0PRFToPRFEnsemble F hWire) D invDenom n) →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (IsEasy P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P A k)) ∧
      ((∀ A k : Nat,
          PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0
            (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
              PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) A k) ∧
        (∀ n : Nat,
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
              PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, invDenom n < 2 ^ (2 ^ n)) →
          ¬ PNP.NaturalProofsBarrier.LargeDensity
            (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
              PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) invDenom) ∧
        (∀ d : Nat,
          ¬ PNP.NaturalProofsBarrier.LargeDensity
            (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
              PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) (fun n => 2 ^ (n ^ d)))) ∧
      ((PNP.Depth3TC0AndPRFFrontier.SyntacticTC0Property (fun _ C => C.depth ≤ 3) ∧
          ¬ PNP.Depth3TC0AndPRFFrontier.ExtensionalTC0Property (fun _ C => C.depth ≤ 3)) ∧
        (PNP.Depth3TC0AndPRFFrontier.SyntacticTC0Property (fun n C => C.gates.length ≤ 2 * n + 2) ∧
          ¬ PNP.Depth3TC0AndPRFFrontier.ExtensionalTC0Property (fun n C => C.gates.length ≤ 2 * n + 2)) ∧
        (PNP.Depth3TC0AndPRFFrontier.SyntacticSymPlusProperty
            (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1) ∧
          ¬ PNP.Depth3TC0AndPRFFrontier.ExtensionalSymPlusProperty
            (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1)) ∧
        (PNP.Depth3TC0AndPRFFrontier.SyntacticCircuitProperty (fun _ C => C.gates.length ≤ 1) ∧
          ¬ PNP.Depth3TC0AndPRFFrontier.ExtensionalCircuitProperty (fun _ C => C.gates.length ≤ 1)))) ∧
    -- ═══════════════════════════════════════════════════════════════════════
    -- Chokepoint 3 (`H8`–`H10`): Proof Complexity, Interpolation, CP, and KPT
    -- ═══════════════════════════════════════════════════════════════════════
    ((∀ (n : Nat) (t : PNP.PigeonholeTreeResolution.TreeResTree ((n + 1) * n)),
        t.isValid (PNP.PigeonholeTreeResolution.phpCNF n) = true →
        t.rootClause = [] →
        2 ^ n ≤ t.leaves ∧ 2 ^ (n / 2) ≤ t.leaves ∧ 2 ^ n ≤ t.size) ∧
      (∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n} {w : Nat},
        (∀ π' : PNP.DAGResolutionWidthSize.DAGResProof cnf, w ≤ π'.width) →
        ∀ π : PNP.DAGResolutionWidthSize.DAGResProof cnf,
          2 ^ ((w - PNP.DAGResolutionWidthSize.cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∀ (m : Nat) (hm : 2 ≤ m)
        (π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm)),
        2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
      (∀ (m : Nat) (hm : 2 ≤ m),
        ∃ π : PNP.DAGResolutionWidthSize.ParityExtendedResProof
          (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm),
          π.size ≤ 2 * m ^ 4 + 1) ∧
      (∀ {nA nB nZ : Nat}
        (S : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
        (π : PNP.DAGResolutionWidthSize.DAGResProof S.toCNF),
        let I := PNP.BoundedDepthFregeAndInterpolation.extractDAGResInterpolant S π
        I.WellFormed ∧
        I.size ≤ 3 * π.size + 1 ∧
        (∀ z : PNP.FiniteSearch.Assignment nZ,
          (∃ x : PNP.FiniteSearch.Assignment nA, S.evalA x z = true) →
          I.eval z = false) ∧
        (∀ z : PNP.FiniteSearch.Assignment nZ,
          (∃ y : PNP.FiniteSearch.Assignment nB, S.evalB y z = true) →
          I.eval z = true)) ∧
      (∀ {nA nB nZ : Nat}
        (S : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ),
        S.zPosOnlyInA →
        ∀ π : PNP.DAGResolutionWidthSize.DAGResProof S.toCNF,
        let I := PNP.BoundedDepthFregeAndInterpolation.extractMonotoneDAGResInterpolant S π
        I.WellFormed ∧
        I.size ≤ 2 * π.size + 1 ∧
        (∀ z₁ z₂ : PNP.FiniteSearch.Assignment nZ,
          (∀ v, z₁ v = true → z₂ v = true) → I.eval z₁ = true → I.eval z₂ = true) ∧
        (∀ z : PNP.FiniteSearch.Assignment nZ,
          (∃ x : PNP.FiniteSearch.Assignment nA, S.evalA x z = true) →
          I.eval z = true) ∧
        (∀ z : PNP.FiniteSearch.Assignment nZ,
          (∃ y : PNP.FiniteSearch.Assignment nB, S.evalB y z = true) →
          I.eval z = false)) ∧
      (∀ n : Nat,
        (∃ π : PNP.BoundedDepthFregeAndInterpolation.CPProof
            (PNP.PigeonholeTreeResolution.phpCNF n),
          π.size ≤ 3 * (n + 1) ^ 3) ∧
        (∀ t : PNP.PigeonholeTreeResolution.TreeResProof
            (PNP.PigeonholeTreeResolution.phpCNF n),
          2 ^ n ≤ t.tree.size) ∧
        PNP.OptimalProofSystems.unSatWord
          (PNP.SATCertificate.encodeFormula (PNP.PigeonholeTreeResolution.phpFormula n)) = true) ∧
      ((∀ (S : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
          (C : PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair)
          (cRef kRef : Nat),
          (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
            S.size π ≤ cRef * (n + 1) ^ kRef) →
          ¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation S) ∧
        (∀ (P : PNP.BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair)
          (cRef kRef : Nat),
          PNP.BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard P →
          (∀ n : Nat, ∃ π : PNP.BoundedDepthFregeAndInterpolation.FregeProof (P.splitCNF n).toCNF,
            π.size ≤ cRef * (n + 1) ^ kRef) →
          ¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
            PNP.BoundedDepthFregeAndInterpolation.fregeSystem)) ∧
      (∀ (S : PNP.CoNPQuestionsAndKPT.InteractiveStudent) (B : Nat),
        ∃ (R : Nat → Nat → Bool) (T : PNP.KreiselNCI.Transcript → Nat → Nat),
          (∃ w < B + 1, ∀ y : Nat, R w y = true) ∧
          (∃ w : Nat, ∀ y : Nat, R w y = true) ∧
          PNP.CoNPQuestionsAndKPT.runInteractiveStudent S R T B [] = none)) :=
  ⟨⟨PNP.WilliamsPolynomialMethod.projected_cover_breaks_tseitin_wall,
    PNP.WilliamsPolynomialMethod.fastZetaF2_involutive,
    PNP.WilliamsACC0Bridge.parity_ptf_requires_degree_n,
    fun hm C => PNP.WilliamsTC0AndNonUniformBarrier.acc0_to_symPlus_sound hm C,
    fun hBatch hFaster =>
      PNP.WilliamsTC0AndNonUniformBarrier.symPlus_batch_implies_fasterThanBruteForceCAPP
        hBatch hFaster,
    PNP.WilliamsTC0AndNonUniformBarrier.tc0_batch_eval_state_space_barrier⟩,
   ⟨PNP.AC0ParityLowerBound.parity_not_in_AC0,
    PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3,
    PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound,
    PNP.Depth3TC0AndPRFFrontier.depth3_tc0_separates_from_depth2_polyweight_tc0,
    fun F hWire IsEasy hSec P =>
      PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_choice_free
        F hWire IsEasy hSec P,
    PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop_evades_g10b,
    PNP.Depth3TC0AndPRFFrontier.syntactic_circuit_properties_violate_extensionality⟩,
   ⟨PNP.PigeonholeTreeResolution.php_tree_resolution_exp_lower_bound,
    fun hmin π => PNP.DAGResolutionWidthSize.bsw_dag_width_to_size hmin π,
    PNP.DAGResolutionWidthSize.gridTseitin_dag_resolution_lower_bound,
    PNP.DAGResolutionWidthSize.gridTseitin_parity_refutation_linear,
    fun S π => PNP.BoundedDepthFregeAndInterpolation.dagRes_feasible_interpolation S π,
    fun S hposA π =>
      PNP.BoundedDepthFregeAndInterpolation.dagRes_monotone_feasible_interpolation S hposA π,
    PNP.BoundedDepthFregeAndInterpolation.cuttingPlanes_exponentially_separates_from_treeRes_on_php,
    PNP.BoundedDepthFregeAndInterpolation.prf_or_hard_disjoint_pair_blocks_feasible_interpolation,
    PNP.DAGResolutionWidthSize.kpt_unbounded_defeats_any_fixed_round_bound_constructive⟩⟩

/-! ## Section 2: Complete Quantifier & Advice Lower-Bound Ladder (`B2.T` → `B4.C` → `F8` → `F9` → `F10`) -/

/-- Inclusion `InPolyNP L → InPolyS2P L` (`[propext, Quot.sound]`): an NP verifier defines an
`S₂^p` referee that ignores the universal challenger's witness `v`. -/
theorem inPolyNP_implies_inPolyS2P {L : PNP.OracleCircuit.Word → Bool}
    (h : PNP.ObliviousSymmetricKannan.InPolyNP L) :
    PNP.SymmetricAlternationKannan.InPolyS2P L := by
  rcases h with ⟨V, c, k, hV⟩
  refine ⟨fun x u _ => decide (u.length ≤ c * (x.length + 1) ^ k) && V x u, c, k, 0, 0,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨u, huLen, huV⟩ := (hV x).mp hx
    refine ⟨u, huLen, fun _ _ => ?_⟩
    dsimp only; rw [decide_eq_true huLen, huV, Bool.true_and]
  · refine ⟨[], Nat.zero_le _, fun u huLen => ?_⟩
    dsimp only
    cases hVu : V x u with
    | false => rw [Bool.and_false]
    | true => exact False.elim (Bool.false_ne_true (hx ▸ (hV x).mpr ⟨u, huLen, hVu⟩))

/-- Inclusion `InPolyNP L → InPolyMA L` (`[propext, Quot.sound]`): zero-coin degenerate MA. -/
theorem inPolyNP_implies_inPolyMA {L : PNP.OracleCircuit.Word → Bool}
    (h : PNP.ObliviousSymmetricKannan.InPolyNP L) :
    PNP.SanthanamMA1LowerBound.InPolyMA L := by
  rcases h with ⟨V, c, k, hV⟩
  refine ⟨fun x u _ => decide (u.length ≤ c * (x.length + 1) ^ k) && V x u, c, k, 0, 0,
    fun x => ⟨fun hx => ?_, fun hx u huLen => ?_⟩⟩
  · obtain ⟨u, huLen, huV⟩ := (hV x).mp hx
    refine ⟨u, huLen, ?_⟩
    change 2 * 2 ^ 0 ≤ 3 * (([[]] : List PNP.OracleCircuit.Word).filter fun _ =>
      decide (u.length ≤ c * (x.length + 1) ^ k) && V x u).length
    simp only [List.filter_cons, decide_eq_true huLen, huV, Bool.true_and, ite_true,
      List.filter_nil, List.length_cons, List.length_nil]
    exact Nat.le_succ 2
  · have hVu : V x u = false := by
      cases hb : V x u with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (hx ▸ (hV x).mpr ⟨u, huLen, hb⟩))
    change 3 * (([[]] : List PNP.OracleCircuit.Word).filter fun _ =>
      decide (u.length ≤ c * (x.length + 1) ^ k) && V x u).length ≤ 2 ^ 0
    simp only [List.filter_cons, hVu, Bool.and_false, Bool.false_eq_true, ite_false,
      List.filter_nil, List.length_nil]
    exact Nat.zero_le _

private theorem filter_wordsOfLen_take_prefix (a b : Nat) (Q : PNP.OracleCircuit.Word → Bool) :
    ((PNP.ConstructiveKarpLipton.wordsOfLen (a + b)).filter (fun r => Q (r.take a))).length =
      ((PNP.ConstructiveKarpLipton.wordsOfLen a).filter Q).length * 2 ^ b := by
  rw [PNP.SanthanamMA1LowerBound.filter_wordsOfLen_add_sum]
  have hmap : ∀ xs : List PNP.OracleCircuit.Word,
      (∀ u ∈ xs, u.length = a) →
      (xs.map fun u =>
        ((PNP.ConstructiveKarpLipton.wordsOfLen b).filter fun v => Q ((u ++ v).take a)).length).sum =
        (xs.filter Q).length * 2 ^ b := by
    intro xs hxs
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Nat.zero_mul]
    | cons u us ih =>
        have hu : u.length = a := hxs u (List.mem_cons_self)
        have hus : ∀ w ∈ us, w.length = a := fun w hw => hxs w (List.mem_cons_of_mem _ hw)
        have htake : ∀ v : PNP.OracleCircuit.Word, (u ++ v).take a = u := fun v => by
          rw [← hu]; exact List.take_left' rfl
        simp only [List.map_cons, List.sum_cons, htake, ih hus, List.filter_cons]
        cases hQu : Q u
        · simp only [Bool.false_eq_true, ite_false,
            List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true), List.length_nil, Nat.zero_add]
        · simp only [ite_true, List.filter_eq_self.mpr (fun _ _ => rfl),
            PNP.ConstructiveKarpLipton.wordsOfLen_length, List.length_cons, Nat.succ_mul, Nat.add_comm]
  exact hmap (PNP.ConstructiveKarpLipton.wordsOfLen a)
    (fun u hu => (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff a u).mp hu)

/-- `AMSelfCheckSpec` lift for **constant** advice (`a := fun _ => b₀`):
puts `amKannanMerge L₀ L₁` inside zero-advice `InPolyMA`. -/
theorem amSelfCheck_const_lifts_to_MA {L₀ L₁ : PNP.OracleCircuit.Word → Bool}
    (h₀ : PNP.ObliviousSymmetricKannan.InPolyNP L₀)
    {Check : Bool → PNP.OracleCircuit.Word → PNP.OracleCircuit.Word → PNP.OracleCircuit.Word → Bool}
    {b₀ : Bool} {c₁ k₁ c₂ k₂ : Nat}
    (h₁ : PNP.ObliviousSymmetricKannan.AMSelfCheckSpec L₁ Check (fun _ => b₀) c₁ k₁ c₂ k₂) :
    PNP.SanthanamMA1LowerBound.InPolyMA
      (PNP.ObliviousSymmetricKannan.amKannanMerge L₀ L₁) := by
  rcases h₀ with ⟨V₀, c₀, k₀, hV₀⟩
  let cU := max c₀ c₁
  let kU := max k₀ k₁
  let V : PNP.OracleCircuit.Word → PNP.OracleCircuit.Word → PNP.OracleCircuit.Word → Bool :=
    fun x u r =>
      match x with
      | [] => false
      | false :: y => decide (u.length ≤ c₀ * (y.length + 1) ^ k₀) && V₀ y u
      | true :: y =>
          decide (u.length ≤ c₁ * (y.length + 1) ^ k₁) &&
            Check b₀ y u (r.take (c₂ * (y.length + 1) ^ k₂))
  refine ⟨V, cU, kU, c₂, k₂, fun x => ?_⟩
  cases x with
  | nil =>
      refine ⟨fun hF => Bool.false_ne_true hF |>.elim, fun _ u _ => ?_⟩
      change 3 * ((PNP.ConstructiveKarpLipton.wordsOfLen _).filter fun _ => false).length ≤ _
      rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true), List.length_nil, Nat.mul_zero]
      exact Nat.zero_le _
  | cons hd y =>
      have hbound_gen : ∀ {ci ki : Nat} (hci : ci ≤ cU) (hki : ki ≤ kU),
          ci * (y.length + 1) ^ ki ≤ cU * ((hd :: y).length + 1) ^ kU := fun {ci ki} hci hki =>
        Nat.mul_le_mul hci ((Nat.pow_le_pow_left (by rw [List.length_cons]; omega) ki).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hki))
      let mr := c₂ * ((hd :: y).length + 1) ^ k₂
      cases hd with
      | false =>
          dsimp only
          have hbound_u := hbound_gen (Nat.le_max_left c₀ c₁) (Nat.le_max_left k₀ k₁)
          refine ⟨fun hy => ?_, fun hy u _ => ?_⟩
          · obtain ⟨u, huLen, huV⟩ := (hV₀ y).mp hy
            refine ⟨u, huLen.trans hbound_u, ?_⟩
            have hcongr : ∀ r ∈ PNP.ConstructiveKarpLipton.wordsOfLen mr, V (false :: y) u r = true :=
              fun r _ => by dsimp only [V]; rw [decide_eq_true huLen, huV, Bool.true_and]
            change 2 * 2 ^ mr ≤ 3 * ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
                V (false :: y) u r).length
            rw [List.filter_eq_self.mpr hcongr, PNP.ConstructiveKarpLipton.wordsOfLen_length]
            exact Nat.mul_le_mul_right _ (Nat.le_succ 2)
          · have hpred : (decide (u.length ≤ c₀ * (y.length + 1) ^ k₀) && V₀ y u) = false := by
              rcases Nat.lt_or_ge (c₀ * (y.length + 1) ^ k₀) u.length with hgt | hu0
              · rw [decide_eq_false (Nat.not_le_of_gt hgt), Bool.false_and]
              · cases hVb : V₀ y u with
                | false => rw [Bool.and_false]
                | true => exact False.elim (Bool.false_ne_true (hy ▸ (hV₀ y).mpr ⟨u, hu0, hVb⟩))
            change 3 * ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
                V (false :: y) u r).length ≤ 2 ^ mr
            rw [List.filter_eq_nil_iff.mpr (fun _ _ => by dsimp only [V]; rw [hpred]; exact Bool.false_ne_true),
              List.length_nil, Nat.mul_zero]
            exact Nat.zero_le _
      | true =>
          dsimp only
          let mr₁ := c₂ * (y.length + 1) ^ k₂
          have hmr_le : mr₁ ≤ mr :=
            Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by rw [List.length_cons]; omega) k₂)
          have hmr_split : mr₁ + (mr - mr₁) = mr := Nat.add_sub_of_le hmr_le
          have hwords : PNP.ConstructiveKarpLipton.wordsOfLen mr =
              PNP.ConstructiveKarpLipton.wordsOfLen (mr₁ + (mr - mr₁)) :=
            congrArg PNP.ConstructiveKarpLipton.wordsOfLen hmr_split.symm
          have hpow : 2 ^ mr₁ * 2 ^ (mr - mr₁) = 2 ^ mr := by rw [← Nat.pow_add, hmr_split]
          have hbound_u1 := hbound_gen (Nat.le_max_right c₀ c₁) (Nat.le_max_right k₀ k₁)
          have hcount : ∀ {u : PNP.OracleCircuit.Word},
              u.length ≤ c₁ * (y.length + 1) ^ k₁ →
              ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
                V (true :: y) u r).length =
                ((PNP.ConstructiveKarpLipton.wordsOfLen mr₁).filter fun r' =>
                  Check b₀ y u r').length * 2 ^ (mr - mr₁) := fun {u} hu => by
            have hfun : (fun r : PNP.OracleCircuit.Word => V (true :: y) u r) =
                fun r => Check b₀ y u (r.take mr₁) := by
              funext r; dsimp only [V]; rw [decide_eq_true hu, Bool.true_and]
            rw [hfun, hwords]
            exact filter_wordsOfLen_take_prefix mr₁ (mr - mr₁) (fun r' => Check b₀ y u r')
          obtain ⟨hT, hF⟩ := h₁ y
          refine ⟨fun hy => ?_, fun hy u _ => ?_⟩
          · obtain ⟨u, huLen, huCheck⟩ := hT hy
            refine ⟨u, huLen.trans hbound_u1, ?_⟩
            change 2 * 2 ^ mr ≤ 3 * ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
                V (true :: y) u r).length
            rw [hcount huLen, ← hpow, ← Nat.mul_assoc, ← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ huCheck
          · rcases Nat.lt_or_ge (c₁ * (y.length + 1) ^ k₁) u.length with hgt | hu1
            · change 3 * ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
                  V (true :: y) u r).length ≤ 2 ^ mr
              rw [List.filter_eq_nil_iff.mpr (fun _ _ => by
                  dsimp only [V]; rw [decide_eq_false (Nat.not_le_of_gt hgt), Bool.false_and]
                  exact Bool.false_ne_true), List.length_nil, Nat.mul_zero]
              exact Nat.zero_le _
            · change 3 * ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
                  V (true :: y) u r).length ≤ 2 ^ mr
              rw [hcount hu1, ← hpow, ← Nat.mul_assoc]
              exact Nat.mul_le_mul_right _ (hF hy u hu1)

/-- Choice-free derandomization `PolyTimePRGDerandomizesMA → ∀ {L}, InPolyMA L → InPolyNP L`
(`[propext, Quot.sound]`): turns a zero-advice `MA` verifier into an `NP` verifier by
averaging over the PRG seed space. -/
theorem prg_derandomizes_ma_to_np
    (hPRG : PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA)
    {L : PNP.OracleCircuit.Word → Bool} (hMA : PNP.SanthanamMA1LowerBound.InPolyMA L) :
    PNP.ObliviousSymmetricKannan.InPolyNP L := by
  rcases hMA with ⟨V, c₁, k₁, c₂, k₂, hV⟩
  rcases hPRG c₂ k₂ with ⟨G, c_s, k_s, hG⟩
  let V_NP : PNP.OracleCircuit.Word → PNP.OracleCircuit.Word → Bool := fun x u =>
    let ms := c_s * PNP.SanthanamMA1LowerBound.bitLen (x.length + 1) + k_s
    let hits_s := ((PNP.ConstructiveKarpLipton.wordsOfLen ms).filter fun s =>
      V x u (G x.length s)).length
    decide (2 ^ ms ≤ 2 * hits_s)
  refine ⟨V_NP, c₁, k₁, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨u, huLen, huMA⟩ := (hV x).1 hx
    refine ⟨u, huLen, ?_⟩
    let mr := c₂ * (x.length + 1) ^ k₂
    let ms := c_s * PNP.SanthanamMA1LowerBound.bitLen (x.length + 1) + k_s
    let hits_r := ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r => V x u r).length
    let hits_s := ((PNP.ConstructiveKarpLipton.wordsOfLen ms).filter fun s =>
      V x u (G x.length s)).length
    have h4 : 4 * (2 ^ ms * 2 ^ mr) ≤ 6 * hits_r * 2 ^ ms := by
      have h4a : 4 * 2 ^ mr ≤ 6 * hits_r := by dsimp only [mr, hits_r] at huMA ⊢; clear * - huMA; omega
      have h4b := Nat.mul_le_mul_right (2 ^ ms) h4a
      rw [Nat.mul_assoc 4, Nat.mul_comm (2 ^ mr) (2 ^ ms)] at h4b
      exact h4b
    have hupper : 6 * hits_r * 2 ^ ms < 6 * hits_s * 2 ^ mr + 2 ^ ms * 2 ^ mr :=
      (hG x.length (fun r => V x u r)).2
    have hlt1 := lt_of_le_of_lt h4 hupper
    rw [Nat.mul_assoc 6 hits_s (2 ^ mr)] at hlt1
    have hlt : (3 * 2 ^ ms) * 2 ^ mr < (6 * hits_s) * 2 ^ mr := by
      rw [Nat.mul_assoc 3, Nat.mul_assoc 6]; clear * - hlt1; omega
    have hlt' : 3 * 2 ^ ms < 6 * hits_s :=
      Nat.lt_of_not_le fun hge => Nat.not_lt_of_ge (Nat.mul_le_mul_right (2 ^ mr) hge) hlt
    exact decide_eq_true (by clear * - hlt'; omega : 2 ^ ms ≤ 2 * hits_s)
  · rintro ⟨u, huLen, huNP⟩
    cases hLx : L x with
    | true => rfl
    | false =>
        exfalso
        let mr := c₂ * (x.length + 1) ^ k₂
        let ms := c_s * PNP.SanthanamMA1LowerBound.bitLen (x.length + 1) + k_s
        let hits_r := ((PNP.ConstructiveKarpLipton.wordsOfLen mr).filter fun r => V x u r).length
        let hits_s := ((PNP.ConstructiveKarpLipton.wordsOfLen ms).filter fun s =>
          V x u (G x.length s)).length
        have hle2 : 2 ^ ms ≤ 2 * hits_s := of_decide_eq_true huNP
        have huMA := (hV x).2 hLx u huLen
        have h2 : 6 * hits_r * 2 ^ ms ≤ 2 * (2 ^ ms * 2 ^ mr) := by
          have h2a : 6 * hits_r ≤ 2 * 2 ^ mr := by dsimp only [mr, hits_r] at huMA ⊢; clear * - huMA; omega
          have h2b := Nat.mul_le_mul_right (2 ^ ms) h2a
          rw [Nat.mul_assoc 2, Nat.mul_comm (2 ^ mr) (2 ^ ms)] at h2b
          exact h2b
        have hlower := (hG x.length (fun r => V x u r)).1
        have hlt : (6 * hits_s) * 2 ^ mr < (3 * 2 ^ ms) * 2 ^ mr := by
          rw [Nat.mul_assoc 6, Nat.mul_assoc 3]
          dsimp only [ms, mr, hits_r, hits_s] at h2 hlower ⊢
          rw [Nat.mul_assoc 6] at hlower
          clear * - h2 hlower; omega
        have hlt' : 6 * hits_s < 3 * 2 ^ ms :=
          Nat.lt_of_not_le fun hge => Nat.not_lt_of_ge (Nat.mul_le_mul_right (2 ^ mr) hge) hlt
        clear * - hle2 hlt'; omega

/-- **Complete Quantifier & Advice Lower-Bound Ladder:**
Chains `B2.T` (`Σ₃^p`) → `B4.C` (`Σ₂^p`, choice-free) → `F8` (`S₂^p ⊈ SIZE(n^k)` & `S₂^p / 1`) →
`F9` (`O₂^p` Karp–Lipton collapse & zero-`LEM` finite-window dichotomy, `O₂^p ⊆ P/poly` ceiling) →
`F10` (`MA / 1 ⊄ SIZE(n^k)`, `MA / 0` regime-spoofing obstruction, `PRG → NP / 1 ⊄ SIZE(n^k)`,
and `advice_elimination_iff_regime_decidable`). -/
theorem phase2_quantifier_and_advice_ladder :
    -- `B2.T`: Unconditional constructive `Σ₃^p` uniform circuit lower bound
    ((∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      -- `B4.C`: Choice-free constructive single-language `Σ₂^p` i.o. circuit lower bound
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
        ∀ N₀ : Nat,
          let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
          N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) ∧
      -- `F8`: `NP ⊆ S₂^p ⊆ Σ₂^p ∩ Π₂^p`, `S₂^p ⊈ SIZE(n^k)`, finite-window `S₂^p`, and `S₂^p/1`
      ((∀ {L : PNP.OracleCircuit.Word → Bool},
          PNP.ObliviousSymmetricKannan.InPolyNP L →
          PNP.SymmetricAlternationKannan.InPolyS2P L) ∧
        (∀ {L : PNP.OracleCircuit.Word → Bool},
          PNP.SymmetricAlternationKannan.InPolyS2P L →
          PNP.KannanTheorem.InPolySigma2 L ∧ PNP.SymmetricAlternationKannan.InPolyPi2 L) ∧
        (∀ c k : Nat,
          ∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.SymmetricAlternationKannan.InPolyS2P L ∧
            ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
              ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
        (∀ c k N₀ : Nat,
          ∃ L : PNP.OracleCircuit.Word → Bool, ∃ n : Nat,
            N₀ ≤ n ∧ PNP.SymmetricAlternationKannan.InPolyS2P L ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
        (∀ c k : Nat,
          PNP.SymmetricAlternationKannan.InPolyS2P_Advice1
            (PNP.KannanTheorem.singleKannanLang c k) ∧
          ∀ N₀ : Nat,
            have n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
            N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
              ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
                (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
      -- `F9`: `O₂^p ⊆ S₂^p`, Karp–Lipton collapse, dichotomy, zero-`LEM` finite window, `P/poly` ceiling
      ((∀ {L : PNP.OracleCircuit.Word → Bool},
          PNP.ObliviousSymmetricKannan.InPolyO2P L →
          PNP.SymmetricAlternationKannan.InPolyS2P L) ∧
        (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
          PNP.ObliviousSymmetricKannan.InPolyO2P PNP.SATCertificate.satWord ∧
            ∀ c k : Nat,
              PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k)) ∧
        (∀ c k : Nat,
          (∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.SATCertificate.InNP L ∧ ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
          (PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k) ∧
            ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
              ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
                (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
        (∀ c k N₀ : Nat,
          let n₀ := PNP.SymmetricAlternationKannan.windowTargetLen c k N₀
          let S₀ := c * (n₀ + 1) ^ k
          let M₀ := PNP.KannanTheorem.synthMaxLen
            (PNP.KannanTheorem.prefixVarCount S₀) S₀
          (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              PNP.SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
          (PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
            N₀ ≤ n₀ ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ (c * (n₀ + 1) ^ k))) ∧
        ((∀ L : PNP.OracleCircuit.Word → Bool,
            PNP.ObliviousSymmetricKannan.InBM_O2P L →
            PNP.ConstructiveKarpLipton.InPPoly L) ∧
          (∀ L : PNP.OracleCircuit.Word → Bool,
            PNP.ObliviousSymmetricKannan.InBM_O2P_Advice1 L →
            PNP.ConstructiveKarpLipton.InPPoly L) ∧
          (¬ ∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.ObliviousSymmetricKannan.InBM_O2P L ∧
            ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∧
          (¬ ∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.ObliviousSymmetricKannan.InBM_O2P_Advice1 L ∧
            ¬ PNP.ConstructiveKarpLipton.InPPoly L))) ∧
      -- `F10`: Santhanam `MA/1 ⊄ SIZE(n^k)`, `MA/0` spoofing, `PRG → NP/1 ⊄ SIZE(n^k)`, regime guard
      ((∀ c k : Nat,
          let n₀ := PNP.SanthanamMA1LowerBound.santhanamEasyWindowLen c k
          let q₀ := PNP.SanthanamMA1LowerBound.qbfPadLen ((n₀ + 1) ^ (k + 1))
          (PNP.KannanTheorem.hasCircuitBool
              PNP.SanthanamMA1LowerBound.tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = true ∧
            PNP.ObliviousSymmetricKannan.InPolyMA_Advice1
              (PNP.ObliviousSymmetricKannan.amKannanMerge
                PNP.SATCertificate.satWord
                (PNP.SanthanamMA1LowerBound.kannanWindowSlice k n₀)) ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
                (PNP.ObliviousSymmetricKannan.amKannanMerge
                  PNP.SATCertificate.satWord
                  (PNP.SanthanamMA1LowerBound.kannanWindowSlice k n₀))
                (n₀ + 1) (c * (n₀ + 1 + 1) ^ k)) ∨
          (PNP.KannanTheorem.hasCircuitBool
              PNP.SanthanamMA1LowerBound.tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = false ∧
            PNP.ObliviousSymmetricKannan.InPolyMA_Advice1
              (PNP.ObliviousSymmetricKannan.amKannanMerge
                PNP.SATCertificate.satWord
                (PNP.SanthanamMA1LowerBound.santhanamHardSlice k)) ∧
            let Nstar := PNP.SanthanamMA1LowerBound.santhanamHardTargetLen k q₀
            PNP.SanthanamMA1LowerBound.santhanamHardAdvice k (Nstar + 1) = false ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
                (PNP.ObliviousSymmetricKannan.amKannanMerge
                  PNP.SATCertificate.satWord
                  (PNP.SanthanamMA1LowerBound.santhanamHardSlice k))
                (Nstar + 1) (c * (Nstar + 1 + 1) ^ k))) ∧
        (∀ k : Nat,
          ∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
            ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
        (∀ k : Nat,
          (∃ y₁ : PNP.OracleCircuit.Word,
            y₁.length = 2 ^ (k + 7) + 1 ∧
            PNP.SanthanamMA1LowerBound.tvQBF
              (y₁.take (PNP.SanthanamMA1LowerBound.santhanamUnpadLen y₁.length)) = false ∧
            PNP.SanthanamMA1LowerBound.santhanamHardSlice k y₁ = false ∧
            PNP.SanthanamMA1LowerBound.kannanSlice k y₁ = true ∧
            ∀ B : Nat,
              PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
                PNP.SanthanamMA1LowerBound.tvQBF
                (PNP.SanthanamMA1LowerBound.qbfPadLen ((y₁.length + 1) ^ (k + 1))) B →
              ∃ u' : PNP.OracleCircuit.Word, u'.length ≤ B + 1 ∧
                ((PNP.ConstructiveKarpLipton.wordsOfLen
                    (PNP.SanthanamMA1LowerBound.santhanamCoinLen k y₁.length)).filter fun r =>
                  PNP.SanthanamMA1LowerBound.santhanamSwitchZeroVerifier k y₁ u' r).length =
                  2 ^ PNP.SanthanamMA1LowerBound.santhanamCoinLen k y₁.length)) ∧
        (PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
          ∀ k : Nat, ∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.ObliviousSymmetricKannan.InPolyNP_Advice1 L ∧
            ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
        (∀ {V : Bool → PNP.OracleCircuit.Word → PNP.OracleCircuit.Word → Bool}
            {c k : Nat} {L : PNP.OracleCircuit.Word → Bool},
          (PNP.SanthanamMA1LowerBound.AdviceFreeRegimeVerifier V c k L ↔
            ∃ guard : PNP.OracleCircuit.Word → Bool → Bool,
              PNP.SanthanamMA1LowerBound.RegimeGuardSound V c k L guard) ∧
          (∀ {a : Nat → Bool},
            (∃ N₀ b₀, ∀ n ≥ N₀, a n = b₀) →
            (∀ x, L x = true ↔ ∃ w, w.length ≤ c * (x.length + 1) ^ k ∧ V (a x.length) x w = true) →
            PNP.ObliviousSymmetricKannan.InPolyNP L)))) :=
  ⟨PNP.KannanTheorem.b2t_sigma3_circuit_lower_bound,
   PNP.KannanTheorem.constructive_single_kannan_io_theorem,
   ⟨fun h => inPolyNP_implies_inPolyS2P h,
    fun h => PNP.SymmetricAlternationKannan.inPolyS2P_subset_sigma2_inter_pi2 h,
    PNP.SymmetricAlternationKannan.s2p_kannan_circuit_lower_bound,
    PNP.SymmetricAlternationKannan.constructive_s2p_finite_window_dichotomy,
    PNP.SymmetricAlternationKannan.constructive_single_s2p_advice1_kannan_theorem⟩,
   ⟨fun h => PNP.ObliviousSymmetricKannan.inPolyO2P_implies_inPolyS2P h,
    PNP.ObliviousSymmetricKannan.o2p_collapse_under_karp_lipton,
    PNP.ObliviousSymmetricKannan.o2p_vs_np_dichotomy,
    PNP.ObliviousSymmetricKannan.constructive_o2p_finite_window_dichotomy,
    PNP.ObliviousSymmetricKannan.oblivious_witness_implies_ppoly_ceiling⟩,
   ⟨PNP.SanthanamMA1LowerBound.constructive_santhanam_ma_advice1_window_dichotomy,
    PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound,
    fun k => (PNP.SanthanamMA1LowerBound.ma_zero_advice_regime_spoofing_obstruction k).2.2.1,
    PNP.SanthanamMA1LowerBound.prg_lifts_santhanam_to_np_advice1_lower_bound,
    fun {_ _ _ _} =>
      ⟨(PNP.SanthanamMA1LowerBound.advice_elimination_iff_regime_decidable).1,
       (PNP.SanthanamMA1LowerBound.advice_elimination_iff_regime_decidable).2.2.1⟩⟩⟩

/-- **Complete Conditional Descent from `InPPoly SATCertificate.satWord`:**
Traces the full Karp–Lipton / Kannan / Santhanam collapse chain under `InPPoly SATCertificate.satWord`:
1. `satWord` descends from `NP` into `O₂^p ⊆ S₂^p ⊆ Σ₂^p ∩ Π₂^p` AND `MA / 0 ⊆ MA / 1`.
2. `kannanHardLang c k` descends from `Σ₃^p` (`B2.T`) down to `O₂^p ⊆ S₂^p ⊆ Σ₂^p ∩ Π₂^p`
   (and `O₂^p / 1 ⊆ S₂^p / 1`) while preserving its a.e. `¬ HasCircuitOfBitSize` lower bound (`n ≥ 2^(c+k+5)`).
3. `singleKannanLang c k` descends from `S₂^p / 1` (`B4.C` + `F8`) down to `O₂^p / 1`, preserving
   its constructive i.o. window lower bound while hitting the `BM`-level `O₂^p / 1 ⊆ P/poly` ceiling.
4. `amKannanMerge SATCertificate.satWord _` produces explicit finite-window `MA / 1` hard slices
   (`F10`), and if additionally `InPPoly tvQBF` (`PSPACE ⊆ P/poly`), `kannanSlice k` lifts to
   zero-advice `InPolyMA` (and `PolyTimePRGDerandomizesMA` collapses it further to `InPolyNP`). -/
theorem satWord_inPPoly_karp_lipton_to_o2p_and_ma1_core
    (h_sat : PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord) :
    -- (1) `satWord` itself lands inside `O₂^p ⊆ S₂^p ⊆ Σ₂^p ∩ Π₂^p` and `MA/0 ⊆ MA/1`
    ((PNP.ObliviousSymmetricKannan.InPolyO2P PNP.SATCertificate.satWord ∧
        PNP.SymmetricAlternationKannan.InPolyS2P PNP.SATCertificate.satWord ∧
        PNP.KannanTheorem.InPolySigma2 PNP.SATCertificate.satWord ∧
        PNP.SymmetricAlternationKannan.InPolyPi2 PNP.SATCertificate.satWord) ∧
      (PNP.ObliviousSymmetricKannan.InPolyNP PNP.SATCertificate.satWord ∧
        PNP.SanthanamMA1LowerBound.InPolyMA PNP.SATCertificate.satWord ∧
        PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 PNP.SATCertificate.satWord)) ∧
    -- (2) `kannanHardLang c k` collapses from `Σ₃^p` (`B2.T`) to `O₂^p ⊆ S₂^p ⊆ Σ₂^p ∩ Π₂^p`
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
      PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k) ∧
      PNP.ObliviousSymmetricKannan.InPolyO2P_Advice1 (PNP.KannanTheorem.kannanHardLang c k) ∧
      PNP.SymmetricAlternationKannan.InPolyS2P (PNP.KannanTheorem.kannanHardLang c k) ∧
      PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.kannanHardLang c k) ∧
      PNP.SymmetricAlternationKannan.InPolyPi2 (PNP.KannanTheorem.kannanHardLang c k) ∧
      ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    -- (3) `singleKannanLang c k` collapses from `S₂^p/1` (`B4.C`+`F8`) to `O₂^p/1` + `P/poly` wall
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
      PNP.SymmetricAlternationKannan.InPolyS2P_Advice1 (PNP.KannanTheorem.singleKannanLang c k) ∧
      PNP.ObliviousSymmetricKannan.InPolyO2P_Advice1 (PNP.KannanTheorem.singleKannanLang c k) ∧
      (PNP.ObliviousSymmetricKannan.InBM_O2P_Advice1 (PNP.KannanTheorem.singleKannanLang c k) →
        PNP.ConstructiveKarpLipton.InPPoly (PNP.KannanTheorem.singleKannanLang c k) ∧
        PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord) ∧
      ∀ N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) ∧
    -- (4) Santhanam `MA/1` window & `InPPoly tvQBF → InPolyMA` + PRG derandomization to `NP`
    ((∀ c k : Nat,
        let n₀ := PNP.SanthanamMA1LowerBound.santhanamEasyWindowLen c k
        let q₀ := PNP.SanthanamMA1LowerBound.qbfPadLen ((n₀ + 1) ^ (k + 1))
        (PNP.KannanTheorem.hasCircuitBool
            PNP.SanthanamMA1LowerBound.tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = true ∧
          PNP.ObliviousSymmetricKannan.InPolyMA_Advice1
            (PNP.ObliviousSymmetricKannan.amKannanMerge
              PNP.SATCertificate.satWord
              (PNP.SanthanamMA1LowerBound.kannanWindowSlice k n₀)) ∧
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.ObliviousSymmetricKannan.amKannanMerge
                PNP.SATCertificate.satWord
                (PNP.SanthanamMA1LowerBound.kannanWindowSlice k n₀))
              (n₀ + 1) (c * (n₀ + 1 + 1) ^ k)) ∨
        (PNP.KannanTheorem.hasCircuitBool
            PNP.SanthanamMA1LowerBound.tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = false ∧
          PNP.ObliviousSymmetricKannan.InPolyMA_Advice1
            (PNP.ObliviousSymmetricKannan.amKannanMerge
              PNP.SATCertificate.satWord
              (PNP.SanthanamMA1LowerBound.santhanamHardSlice k)) ∧
          let Nstar := PNP.SanthanamMA1LowerBound.santhanamHardTargetLen k q₀
          PNP.SanthanamMA1LowerBound.santhanamHardAdvice k (Nstar + 1) = false ∧
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.ObliviousSymmetricKannan.amKannanMerge
                PNP.SATCertificate.satWord
                (PNP.SanthanamMA1LowerBound.santhanamHardSlice k))
              (Nstar + 1) (c * (Nstar + 1 + 1) ^ k))) ∧
      (PNP.ConstructiveKarpLipton.InPPoly PNP.SanthanamMA1LowerBound.tvQBF →
        ∀ k : Nat,
          PNP.SanthanamMA1LowerBound.InPolyMA
            (PNP.ObliviousSymmetricKannan.amKannanMerge
              PNP.SATCertificate.satWord (PNP.SanthanamMA1LowerBound.kannanSlice k)) ∧
          PNP.ObliviousSymmetricKannan.InPolyMA_Advice1
            (PNP.ObliviousSymmetricKannan.amKannanMerge
              PNP.SATCertificate.satWord (PNP.SanthanamMA1LowerBound.kannanSlice k)) ∧
          (PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
            PNP.ObliviousSymmetricKannan.InPolyNP
              (PNP.ObliviousSymmetricKannan.amKannanMerge
                PNP.SATCertificate.satWord (PNP.SanthanamMA1LowerBound.kannanSlice k))))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · have hO := (PNP.ObliviousSymmetricKannan.o2p_collapse_under_karp_lipton h_sat).1
    have hS := PNP.ObliviousSymmetricKannan.inPolyO2P_implies_inPolyS2P hO
    have ⟨hSig, hPi⟩ := PNP.SymmetricAlternationKannan.inPolyS2P_subset_sigma2_inter_pi2 hS
    exact ⟨hO, hS, hSig, hPi⟩
  · have hNP := PNP.SanthanamMA1LowerBound.satWord_inPolyNP
    have hMA := inPolyNP_implies_inPolyMA hNP
    have hMA1 := PNP.SanthanamMA1LowerBound.inPolyMA_implies_inPolyMA_Advice1 hMA
    exact ⟨hNP, hMA, hMA1⟩
  · intro c k
    have hO := (PNP.ObliviousSymmetricKannan.o2p_collapse_under_karp_lipton h_sat).2 c k
    have hO1 := PNP.ObliviousSymmetricKannan.inPolyO2P_implies_inPolyO2P_Advice1 hO
    have hS := PNP.ObliviousSymmetricKannan.inPolyO2P_implies_inPolyS2P hO
    have ⟨hSig, hPi⟩ := PNP.SymmetricAlternationKannan.inPolyS2P_subset_sigma2_inter_pi2 hS
    exact ⟨(PNP.KannanTheorem.b2t_sigma3_circuit_lower_bound c k).1,
      hO, hO1, hS, hSig, hPi,
      (PNP.ObliviousSymmetricKannan.o2p_kannan_ae_if_satWord_poly c k h_sat).2⟩
  · intro c k
    have hB4 := PNP.KannanTheorem.constructive_single_kannan_io_theorem c k
    have hF8 := (PNP.SymmetricAlternationKannan.constructive_single_s2p_advice1_kannan_theorem c k).1
    have hO1 := PNP.ObliviousSymmetricKannan.singleKannanLang_inPolyO2P_Advice1_of_inPPoly_satWord c k h_sat
    refine ⟨hB4.1, hF8, hO1, fun hBM => ?_, hB4.2⟩
    exact ⟨PNP.ObliviousSymmetricKannan.inBM_O2P_Advice1_implies_inPPoly hBM,
      (PNP.ObliviousSymmetricKannan.singleKannan_o2p_advice1_hits_ppoly_wall c k).1 hBM⟩
  · exact PNP.SanthanamMA1LowerBound.constructive_santhanam_ma_advice1_window_dichotomy
  · intro hQBF k
    obtain ⟨c₁, k₁, hspec⟩ := PNP.SanthanamMA1LowerBound.santhanam_easy_amSelfCheckSpec k hQBF
    have hMA := amSelfCheck_const_lifts_to_MA PNP.SanthanamMA1LowerBound.satWord_inPolyNP hspec
    have hMA1 := PNP.SanthanamMA1LowerBound.inPolyMA_implies_inPolyMA_Advice1 hMA
    exact ⟨hMA, hMA1, fun hPRG => prg_derandomizes_ma_to_np hPRG hMA⟩

/-- Full conditional corollary descending from `InPPoly SATCertificate.satWord` through
`O₂^p`, `O₂^p / 1`, `MA / 1 ⊄ SIZE(n^k)`, and `PRG → NP / 1 ⊄ SIZE(n^k)`. -/
theorem satWord_inPPoly_descent_through_o2p_and_ma1
    (h_sat : PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord) :
    (PNP.ObliviousSymmetricKannan.InPolyO2P PNP.SATCertificate.satWord ∧
      (∀ c k : Nat,
        PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k) ∧
        PNP.ObliviousSymmetricKannan.InPolyO2P_Advice1 (PNP.KannanTheorem.singleKannanLang c k)) ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    ((∀ k : Nat, ∃ L : PNP.OracleCircuit.Word → Bool,
        PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
        ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
      (PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
        ∀ k : Nat, ∃ L : PNP.OracleCircuit.Word → Bool,
          PNP.ObliviousSymmetricKannan.InPolyNP_Advice1 L ∧
          ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k)) := by
  have hcore := satWord_inPPoly_karp_lipton_to_o2p_and_ma1_core h_sat
  exact ⟨⟨hcore.1.1.1,
      fun c k => ⟨(hcore.2.1 c k).2.1, (hcore.2.2.1 c k).2.2.1⟩,
      fun c k n hn => (hcore.2.1 c k).2.2.2.2.2.2 n hn⟩,
    ⟨PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound,
      PNP.SanthanamMA1LowerBound.prg_lifts_santhanam_to_np_advice1_lower_bound⟩⟩

/-! ## Section 3: Cross-Chokepoint Coupling Theorems & Unified Panorama -/

/-! ### Bridge 1: Chokepoint 2B (`TC⁰` / `PRF`) ↔ Chokepoint 3 (`DAGRes` / `Frege` Interpolation) -/

/-- Exact inverse identity linking `Assignment n` (`Fin n → Bool`) and `Word` (`List Bool`)
through `OracleCircuit.lookup` and `List.ofFn`. -/
theorem list_ofFn_lookup_word {w : PNP.OracleCircuit.Word} :
    List.ofFn (fun i : Fin w.length => PNP.OracleCircuit.lookup w i.val) = w := by
  refine List.ext_getElem List.length_ofFn fun i hi hlen => ?_
  rw [List.getElem_ofFn, PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hlen]
  rfl

/-- Compile a single `OracleCircuit.Gate` at known variable bound `n` into an `InterpGate n`. -/
def oracleGateToInterpGate (n : Nat) :
    PNP.OracleCircuit.Gate → PNP.BoundedDepthFregeAndInterpolation.InterpGate n
  | .falsum => .not (.const true)
  | .verum => .not (.const false)
  | .input idx =>
      if h : idx < n then
        .and (.lit ⟨idx, h⟩ true) (.lit ⟨idx, h⟩ true)
      else
        .not (.const true)
  | .neg s => .not (.gate s)
  | .conj l r => .and (.gate l) (.gate r)
  | .oracle _ => .not (.const true)

/-- Compile any `OracleCircuit.Circuit` directly into an `InterpCircuit n`, preserving gate count. -/
def oracleToInterpCircuit (n : Nat) (C : PNP.OracleCircuit.Circuit) :
    PNP.BoundedDepthFregeAndInterpolation.InterpCircuit n :=
  ⟨C.gates.map (oracleGateToInterpGate n), .gate C.output⟩

/-- Translating a valid `OracleCircuit.Gate` (with `vc = n`) produces a valid
`InterpGate n` referencing only wires `< pred`. -/
theorem oracleGateToInterpGate_valid (n vc pred : Nat) (g : PNP.OracleCircuit.Gate)
    (hvc : vc = n) (hv : g.valid vc pred = true) :
    (oracleGateToInterpGate n g).valid pred = true := by
  subst hvc
  cases g with
  | falsum | verum | oracle _ => rfl
  | input idx =>
      have hidx : idx < vc := of_decide_eq_true hv
      dsimp only [oracleGateToInterpGate]
      rw [dite_eq_left_of_eq_true (eq_true hidx)]
      rfl
  | neg s => exact hv
  | conj l r =>
      have hlr : l < pred ∧ r < pred := of_decide_eq_true hv
      exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hlr.1, decide_eq_true hlr.2⟩

/-- `oracleToInterpCircuit n C` is well-formed whenever `C` is well-formed with
`C.varCount = n`. -/
theorem oracleToInterpCircuit_wellFormed {n : Nat} {C : PNP.OracleCircuit.Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) :
    (oracleToInterpCircuit n C).WellFormed := by
  refine ⟨decide_eq_true (by rw [oracleToInterpCircuit, List.length_map]; exact hwf.1), fun i hi => ?_⟩
  have hiC : i < C.gates.length := by rw [oracleToInterpCircuit, List.length_map] at hi; exact hi
  simp only [oracleToInterpCircuit, List.getElem_map]
  exact oracleGateToInterpGate_valid n C.varCount i C.gates[i] hvc (hwf.2 ⟨i, hiC⟩)

private theorem oracleGateToInterpGate_eval {n : Nat}
    (z : PNP.FiniteSearch.Assignment n) (vals : List Bool)
    (g : PNP.OracleCircuit.Gate) :
    (oracleGateToInterpGate n g).eval z vals =
      g.eval PNP.ConstructiveKarpLipton.emptyOracle (List.ofFn z) vals := by
  cases g with
  | falsum | verum => rfl
  | input idx =>
      by_cases h : idx < n
      · dsimp only [oracleGateToInterpGate]
        rw [dite_eq_left_of_eq_true (eq_true h)]
        dsimp only [PNP.BoundedDepthFregeAndInterpolation.InterpGate.eval,
          PNP.BoundedDepthFregeAndInterpolation.InterpWire.eval, PNP.OracleCircuit.Gate.eval,
          PNP.OracleCircuit.lookup]
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h),
          List.getElem_ofFn, Option.getD_some]
        cases z ⟨idx, h⟩ <;> rfl
      · dsimp only [oracleGateToInterpGate]
        rw [dite_eq_right_of_eq_false (eq_false h)]
        dsimp only [PNP.BoundedDepthFregeAndInterpolation.InterpGate.eval,
          PNP.BoundedDepthFregeAndInterpolation.InterpWire.eval, PNP.OracleCircuit.Gate.eval,
          PNP.OracleCircuit.lookup]
        rw [List.getElem?_eq_none (Nat.le_of_not_lt (by rw [List.length_ofFn]; exact h))]
        rfl
  | neg s => rfl
  | conj l r => rfl
  | oracle us => rfl

private theorem evalInterpGates_map_oracle {n : Nat}
    (z : PNP.FiniteSearch.Assignment n)
    (gs : List PNP.OracleCircuit.Gate) (acc : List Bool) :
    PNP.BoundedDepthFregeAndInterpolation.evalInterpGates z
        (gs.map (oracleGateToInterpGate n)) acc =
      PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle (List.ofFn z) gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, PNP.BoundedDepthFregeAndInterpolation.evalInterpGates,
        List.foldl_cons, PNP.OracleCircuit.evalGates]
      rw [oracleGateToInterpGate_eval]
      exact ih _

/-- Semantic preservation of `oracleToInterpCircuit`: on every assignment `z`,
the compiled `InterpCircuit n` agrees with pure (empty-oracle) evaluation of `C`. -/
theorem oracleToInterpCircuit_eval {n : Nat} (C : PNP.OracleCircuit.Circuit)
    (z : PNP.FiniteSearch.Assignment n) :
    (oracleToInterpCircuit n C).eval z = PNP.ConstructiveKarpLipton.evalPure C (List.ofFn z) := by
  unfold PNP.BoundedDepthFregeAndInterpolation.InterpCircuit.eval
    PNP.ConstructiveKarpLipton.evalPure PNP.OracleCircuit.evaluate oracleToInterpCircuit
  rw [evalInterpGates_map_oracle]
  rfl

/-- Compile any well-formed `TC0Circuit` into an `InterpCircuit C.varCount`. -/
def tc0ToInterpCircuit (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit) :
    PNP.BoundedDepthFregeAndInterpolation.InterpCircuit C.varCount :=
  oracleToInterpCircuit C.varCount (PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit C)

/-- Well-formedness and semantic preservation of `tc0ToInterpCircuit` on every
well-formed `TC0Circuit`. -/
theorem tc0ToInterpCircuit_spec (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit)
    (hC : C.WellFormed) :
    (tc0ToInterpCircuit C).WellFormed ∧
      ∀ z : PNP.FiniteSearch.Assignment C.varCount,
        (tc0ToInterpCircuit C).eval z = C.eval (List.ofFn z) := by
  have hspec := PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit_spec C hC
  refine ⟨oracleToInterpCircuit_wellFormed hspec.1 hspec.2.1, fun z => ?_⟩
  rw [tc0ToInterpCircuit, oracleToInterpCircuit_eval]
  exact hspec.2.2.2 (List.ofFn z)

/-- Wire index mapping inside `interpToOracleCircuit`. -/
def interpWireIdx (n : Nat) : PNP.BoundedDepthFregeAndInterpolation.InterpWire n → Nat
  | .const false => 0
  | .const true => 1
  | .lit v true => 2 + 2 * v.val
  | .lit v false => 2 + 2 * v.val + 1
  | .gate idx => 2 + 2 * n + 4 * idx + 3

/-- 4-gate block compiling a single `InterpGate n` inside `OracleCircuit.Circuit`. -/
def interpGateBlock (n base : Nat) :
    PNP.BoundedDepthFregeAndInterpolation.InterpGate n → List PNP.OracleCircuit.Gate
  | .not w =>
      [.neg (interpWireIdx n w), .verum, .verum, .conj base (base + 1)]
  | .and l r =>
      [.verum, .verum, .verum, .conj (interpWireIdx n l) (interpWireIdx n r)]
  | .or l r =>
      [.neg (interpWireIdx n l), .neg (interpWireIdx n r),
       .conj base (base + 1), .neg (base + 2)]

/-- Prefix gates for `interpToOracleCircuit n`: constants `false`/`true`, inputs, and their negations. -/
def interpPrefixGates (n : Nat) : List PNP.OracleCircuit.Gate :=
  [.falsum, .verum] ++
    (List.range n).flatMap fun v => [.input v, .neg (2 + 2 * v)]

/-- Recursively emit consecutive 4-gate `OracleCircuit.Gate` blocks for each
gate in an `InterpCircuit n`, advancing the base wire index by `4` per gate. -/
def interpBodyGatesAux (n base : Nat) :
    List (PNP.BoundedDepthFregeAndInterpolation.InterpGate n) → List PNP.OracleCircuit.Gate
  | [] => []
  | g :: gs => interpGateBlock n base g ++ interpBodyGatesAux n (base + 4) gs

/-- Compile an `InterpCircuit n` back into an `OracleCircuit.Circuit` of bit-size quadratic in
`n + D.size`. Enables transferring `OracleCircuit` / `P/poly` hiding directly to `InterpCircuit`. -/
def interpToOracleCircuit (n : Nat)
    (D : PNP.BoundedDepthFregeAndInterpolation.InterpCircuit n) :
    PNP.OracleCircuit.Circuit :=
  let gs := interpPrefixGates n ++ interpBodyGatesAux n (2 + 2 * n) D.gates ++
    [.conj (interpWireIdx n D.output) (interpWireIdx n D.output)]
  ⟨n, gs, 2 + 2 * n + 4 * D.gates.length⟩

private theorem flatMap_pairs_length :
    ∀ m : Nat,
      ((List.range m).flatMap fun v =>
        [PNP.OracleCircuit.Gate.input v, PNP.OracleCircuit.Gate.neg (2 + 2 * v)]).length = 2 * m
  | 0 => rfl
  | m + 1 => by
      have ih := flatMap_pairs_length m
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih, List.length_cons, List.length_nil]
      omega

private theorem interpPrefixGates_length (n : Nat) :
    (interpPrefixGates n).length = 2 + 2 * n := by
  rw [interpPrefixGates, List.length_append, flatMap_pairs_length n]
  rfl

private theorem interpBodyGatesAux_length {n : Nat} (base : Nat)
    (gs : List (PNP.BoundedDepthFregeAndInterpolation.InterpGate n)) :
    (interpBodyGatesAux n base gs).length = 4 * gs.length := by
  induction gs generalizing base with
  | nil => rfl
  | cons g gs ih =>
      have hblk : (interpGateBlock n base g).length = 4 := by cases g <;> rfl
      rw [interpBodyGatesAux, List.length_append, hblk, ih (base + 4), List.length_cons]
      omega

private theorem interpWireIdx_lt {n bound : Nat}
    (w : PNP.BoundedDepthFregeAndInterpolation.InterpWire n)
    (hw : w.valid bound = true) :
    interpWireIdx n w < 2 + 2 * n + 4 * bound := by
  rcases w with b | ⟨v, sign⟩ | idx
  · cases b <;> dsimp only [interpWireIdx] <;> omega
  · have hv := v.isLt
    cases sign <;> dsimp only [interpWireIdx] <;> omega
  · have hi : idx < bound := of_decide_eq_true hw
    dsimp only [interpWireIdx]
    omega

private theorem flatMap_pairs_getElem?_spec :
    ∀ (m j : Nat) (g : PNP.OracleCircuit.Gate),
      let ps := (List.range m).flatMap fun v =>
        [PNP.OracleCircuit.Gate.input v, PNP.OracleCircuit.Gate.neg (2 + 2 * v)]
      ps[j]? = some g →
      j < 2 * m ∧
      (g = (if j % 2 = 0 then PNP.OracleCircuit.Gate.input (j / 2)
            else PNP.OracleCircuit.Gate.neg (2 + 2 * (j / 2)))) := by
  intro m
  induction m with
  | zero => intro j g ps hg; cases hg
  | succ m ih =>
      intro j g ps hg
      dsimp only [ps] at hg
      have hlen := flatMap_pairs_length m
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hg
      rcases Nat.lt_or_ge j (2 * m) with hlt | hge
      · rw [List.getElem?_append_left (by rw [hlen]; exact hlt)] at hg
        obtain ⟨hjm, hEq⟩ := ih j g hg
        exact ⟨Nat.lt_trans hjm (by rw [Nat.mul_succ]; exact Nat.lt_add_of_pos_right Nat.zero_lt_two), hEq⟩
      · rw [List.getElem?_append_right (by rw [hlen]; exact hge), hlen] at hg
        let pair := [PNP.OracleCircuit.Gate.input m, PNP.OracleCircuit.Gate.neg (2 + 2 * m)]
        rcases Nat.lt_or_ge (j - 2 * m) 2 with h01 | hge2
        · rcases Nat.eq_zero_or_pos (j - 2 * m) with hj0 | hj_pos
          · have hj_eq : j = 2 * m := by clear * - hge hj0; omega
            subst hj_eq; rw [Nat.sub_self] at hg; cases hg
            refine ⟨by rw [Nat.mul_succ]; exact Nat.lt_add_of_pos_right Nat.zero_lt_two, ?_⟩
            rw [Nat.mul_mod_right, Nat.mul_div_right _ Nat.zero_lt_two]; rfl
          · have hj_eq : j = 2 * m + 1 := by clear * - hge h01 hj_pos; omega
            subst hj_eq; rw [Nat.add_sub_cancel_left] at hg; cases hg
            refine ⟨by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (Nat.lt_succ_self 1) _, ?_⟩
            rw [Nat.add_comm (2 * m) 1, Nat.add_mul_mod_self_left,
              Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.zero_add]; rfl
        · have hnone : pair[j - 2 * m]? = none := List.getElem?_eq_none hge2
          change pair[j - 2 * m]? = some g at hg
          rw [hnone] at hg; cases hg

private theorem interpPrefixGates_valid_opt (n i : Nat) (g : PNP.OracleCircuit.Gate) :
    let gs := interpPrefixGates n
    gs[i]? = some g → g.valid n i = true := by
  intro gs hg
  dsimp only [gs] at hg
  by_cases hi0 : i = 0
  · subst hi0; cases hg; rfl
  · by_cases hi1 : i = 1
    · subst hi1; cases hg; rfl
    · have hi2 : 2 ≤ i := by omega
      let ps := (List.range n).flatMap fun v =>
        [PNP.OracleCircuit.Gate.input v, PNP.OracleCircuit.Gate.neg (2 + 2 * v)]
      have htail : ps[i - 2]? = some g := by
        unfold interpPrefixGates at hg
        rw [List.getElem?_append_right (by dsimp only [List.length_cons, List.length_nil]; exact hi2)] at hg
        exact hg
      obtain ⟨_, hEq⟩ := flatMap_pairs_getElem?_spec n (i - 2) g htail
      rw [hEq]
      split
      · exact decide_eq_true (by omega)
      · exact decide_eq_true (by omega)

private theorem interpBodyGatesAux_valid_opt {n : Nat} :
    ∀ (gs : List (PNP.BoundedDepthFregeAndInterpolation.InterpGate n)) (off j : Nat)
      (g : PNP.OracleCircuit.Gate),
      (∀ (m : Nat) (hm : m < gs.length), gs[m].valid (off + m) = true) →
      let outGs := interpBodyGatesAux n (2 + 2 * n + 4 * off) gs
      outGs[j]? = some g →
      g.valid n (2 + 2 * n + 4 * off + j) = true := by
  intro gs
  induction gs with
  | nil => intro off j g _ outGs hg; cases hg
  | cons ig gs ih =>
      intro off j g hgs outGs hg
      dsimp only [outGs, interpBodyGatesAux] at hg
      have hg0 : ig.valid off = true := hgs 0 (Nat.zero_lt_succ _)
      have hblk_len : (interpGateBlock n (2 + 2 * n + 4 * off) ig).length = 4 := by
        cases ig <;> rfl
      rcases Nat.lt_or_ge j 4 with hj4 | hj4
      · rw [List.getElem?_append_left (by rw [hblk_len]; exact hj4)] at hg
        rcases j with _ | _ | _ | _ | _
        · cases ig with
          | not w => cases hg; exact decide_eq_true (interpWireIdx_lt w hg0)
          | and _ _ => cases hg; rfl
          | or l _ => cases hg; exact decide_eq_true (interpWireIdx_lt l (Bool.and_eq_true _ _ |>.mp hg0).1)
        · cases ig with
          | not _ | and _ _ => cases hg; rfl
          | or _ r => cases hg; exact decide_eq_true (Nat.lt_succ_of_lt (interpWireIdx_lt r (Bool.and_eq_true _ _ |>.mp hg0).2))
        · cases ig with
          | not _ | and _ _ => cases hg; rfl
          | or _ _ => cases hg; exact decide_eq_true ⟨Nat.lt_add_of_pos_right Nat.zero_lt_two, Nat.lt_succ_self _⟩
        · cases ig with
          | not _ => cases hg; exact decide_eq_true ⟨by clear * -; omega, by clear * -; omega⟩
          | and l r =>
              cases hg; have hlr := Bool.and_eq_true _ _ |>.mp hg0
              exact decide_eq_true ⟨Nat.lt_of_lt_of_le (interpWireIdx_lt l hlr.1) (Nat.le_add_right _ 3),
                Nat.lt_of_lt_of_le (interpWireIdx_lt r hlr.2) (Nat.le_add_right _ 3)⟩
          | or _ _ => cases hg; exact decide_eq_true (Nat.lt_succ_self _)
        · exact absurd hj4 (Nat.not_lt_of_le (Nat.le_add_left 4 _))
      · rw [List.getElem?_append_right (by rw [hblk_len]; exact hj4), hblk_len] at hg
        rw [show 2 + 2 * n + 4 * off + 4 = 2 + 2 * n + 4 * (off + 1) by omega] at hg
        have hrec := ih (off + 1) (j - 4) g (fun m hm => by
            have := hgs (m + 1) (Nat.succ_lt_succ hm)
            rwa [show off + (m + 1) = off + 1 + m by omega] at this) hg
        rwa [show 2 + 2 * n + 4 * (off + 1) + (j - 4) = 2 + 2 * n + 4 * off + j by omega] at hrec

/-- `interpToOracleCircuit n D` is well-formed whenever `D` is a well-formed
`InterpCircuit n`. -/
theorem interpToOracleCircuit_wellFormed {n : Nat}
    {D : PNP.BoundedDepthFregeAndInterpolation.InterpCircuit n}
    (hD : D.WellFormed) :
    (interpToOracleCircuit n D).WellFormed := by
  rcases hD with ⟨hout, hgates⟩
  have hpre := interpPrefixGates_length n
  have hbody := interpBodyGatesAux_length (2 + 2 * n) D.gates
  have hlen_full : (interpToOracleCircuit n D).gates.length = 2 + 2 * n + 4 * D.gates.length + 1 := by
    dsimp only [interpToOracleCircuit]
    rw [List.length_append, List.length_append, hpre, hbody, List.length_singleton]
  refine ⟨by rw [hlen_full]; dsimp only [interpToOracleCircuit]; omega, fun ⟨k, hk⟩ => ?_⟩
  have hi : k < 2 + 2 * n + 4 * D.gates.length + 1 := hlen_full ▸ hk
  have hopt : (interpToOracleCircuit n D).gates[k]? = some (interpToOracleCircuit n D).gates[k] :=
    List.getElem?_eq_getElem hk
  rcases Nat.lt_or_ge k (2 + 2 * n) with h1 | h1
  · dsimp only [interpToOracleCircuit] at hopt
    rw [List.getElem?_append_left (by rw [List.length_append, hpre, hbody]; omega),
        List.getElem?_append_left (by rw [hpre]; exact h1)] at hopt
    exact interpPrefixGates_valid_opt n k _ hopt
  · rcases Nat.lt_or_ge k (2 + 2 * n + 4 * D.gates.length) with h2 | h2
    · dsimp only [interpToOracleCircuit] at hopt
      rw [List.getElem?_append_left (by rw [List.length_append, hpre, hbody]; exact h2),
          List.getElem?_append_right (by rw [hpre]; exact h1), hpre] at hopt
      have hv := interpBodyGatesAux_valid_opt D.gates 0 (k - (2 + 2 * n))
        (interpToOracleCircuit n D).gates[k]
        (fun m hm => by rw [Nat.zero_add]; exact hgates m hm) hopt
      rwa [show 2 + 2 * n + 4 * 0 + (k - (2 + 2 * n)) = k by omega] at hv
    · have hi0 : k - (interpPrefixGates n ++ interpBodyGatesAux n (2 + 2 * n) D.gates).length = 0 := by
        rw [List.length_append, hpre, hbody]; omega
      dsimp only [interpToOracleCircuit] at hopt
      rw [List.getElem?_append_right (by rw [List.length_append, hpre, hbody]; exact h2), hi0,
        List.getElem?_cons_zero] at hopt
      dsimp only [interpToOracleCircuit]
      rw [← Option.some.inj hopt]
      have hw := interpWireIdx_lt D.output hout
      simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩

private theorem evalGates_prefix_values {n : Nat}
    (z : PNP.FiniteSearch.Assignment n) :
    ∀ (m : Nat) (hm : m ≤ n),
      let vals := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
        (List.ofFn z) (interpPrefixGates m) []
      vals.length = 2 + 2 * m ∧
      PNP.OracleCircuit.lookup vals 0 = false ∧
      PNP.OracleCircuit.lookup vals 1 = true ∧
      ∀ (v : Nat) (hv : v < m),
        PNP.OracleCircuit.lookup vals (2 + 2 * v) = z ⟨v, Nat.lt_of_lt_of_le hv hm⟩ ∧
        PNP.OracleCircuit.lookup vals (2 + 2 * v + 1) = !(z ⟨v, Nat.lt_of_lt_of_le hv hm⟩) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, rfl, rfl, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
  | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      have hsplit : interpPrefixGates (m + 1) =
          interpPrefixGates m ++
            [PNP.OracleCircuit.Gate.input m, PNP.OracleCircuit.Gate.neg (2 + 2 * m)] := by
        dsimp only [interpPrefixGates]
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
      rw [hsplit, PNP.OracleCircuit.evalGates_append]
      set vals := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
        (List.ofFn z) (interpPrefixGates m) []
      have hlen : vals.length = 2 + 2 * m := ih'.1
      have heval2 : PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
          (List.ofFn z)
          [PNP.OracleCircuit.Gate.input m, PNP.OracleCircuit.Gate.neg (2 + 2 * m)] vals =
          vals ++ [z ⟨m, hm⟩, !(z ⟨m, hm⟩)] := by
        dsimp only [PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval, PNP.OracleCircuit.lookup]
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hm), List.getElem_ofFn,
          Option.getD_some, List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, List.append_assoc, List.singleton_append]
      rw [heval2]
      refine ⟨by rw [List.length_append, hlen, List.length_cons, List.length_cons, List.length_nil]; clear * -; omega,
        ?_, ?_, ?_⟩
      · rw [PNP.OracleCircuit.lookup, List.getElem?_append_left (by clear * - hlen; omega)]
        exact ih'.2.1
      · rw [PNP.OracleCircuit.lookup, List.getElem?_append_left (by clear * - hlen; omega)]
        exact ih'.2.2.1
      · intro v hv
        by_cases hvm : v < m
        · have hv' := ih'.2.2.2 v hvm
          exact ⟨by rw [PNP.OracleCircuit.lookup, List.getElem?_append_left (by clear * - hlen hvm; omega)]; exact hv'.1,
            by rw [PNP.OracleCircuit.lookup, List.getElem?_append_left (by clear * - hlen hvm; omega)]; exact hv'.2⟩
        · have hveq : v = m := by clear * - hv hvm; omega
          subst hveq
          refine ⟨?_, ?_⟩ <;>
            rw [PNP.OracleCircuit.lookup, List.getElem?_append_right (by clear * - hlen; omega), hlen]
          · rw [Nat.sub_self]; rfl
          · rw [Nat.add_sub_cancel_left]; rfl

private theorem lookup_append_left {vals tail : List Bool} {idx : Nat} (h : idx < vals.length) :
    PNP.OracleCircuit.lookup (vals ++ tail) idx = PNP.OracleCircuit.lookup vals idx := by
  rw [PNP.OracleCircuit.lookup, PNP.OracleCircuit.lookup, List.getElem?_append_left h]

private theorem interpWire_eval_eq_lookup {n bound : Nat}
    (z : PNP.FiniteSearch.Assignment n)
    (iv : List Bool) (vals : List Bool)
    (_hiv : iv.length = bound)
    (_hlen : 2 + 2 * n + 4 * bound ≤ vals.length)
    (h0 : PNP.OracleCircuit.lookup vals 0 = false)
    (h1 : PNP.OracleCircuit.lookup vals 1 = true)
    (hlit : ∀ v : Fin n,
      PNP.OracleCircuit.lookup vals (2 + 2 * v.val) = z v ∧
      PNP.OracleCircuit.lookup vals (2 + 2 * v.val + 1) = !(z v))
    (hgate : ∀ j : Nat, j < bound →
      PNP.OracleCircuit.lookup vals (2 + 2 * n + 4 * j + 3) = iv.getD j false)
    (w : PNP.BoundedDepthFregeAndInterpolation.InterpWire n) (hw : w.valid bound = true) :
    w.eval z iv = PNP.OracleCircuit.lookup vals (interpWireIdx n w) := by
  rcases w with b | ⟨v, sign⟩ | idx
  · cases b
    · exact h0.symm
    · exact h1.symm
  · have hv := hlit v
    dsimp only [PNP.BoundedDepthFregeAndInterpolation.InterpWire.eval, interpWireIdx]
    cases sign with
    | true => cases hzv : z v <;> exact (hv.1.trans hzv).symm
    | false => cases hzv : z v <;> exact (hv.2.trans (congrArg Bool.not hzv)).symm
  · exact (hgate idx (of_decide_eq_true hw)).symm

private theorem evalGates_bodyAux {n : Nat}
    (z : PNP.FiniteSearch.Assignment n) :
    ∀ (gs : List (PNP.BoundedDepthFregeAndInterpolation.InterpGate n))
      (iv vals : List Bool)
      (hgs : ∀ (m : Nat) (hm : m < gs.length), gs[m].valid (iv.length + m) = true)
      (hlen : vals.length = 2 + 2 * n + 4 * iv.length)
      (h0 : PNP.OracleCircuit.lookup vals 0 = false)
      (h1 : PNP.OracleCircuit.lookup vals 1 = true)
      (hlit : ∀ v : Fin n,
        PNP.OracleCircuit.lookup vals (2 + 2 * v.val) = z v ∧
        PNP.OracleCircuit.lookup vals (2 + 2 * v.val + 1) = !(z v))
      (hgate : ∀ j : Nat, j < iv.length →
        PNP.OracleCircuit.lookup vals (2 + 2 * n + 4 * j + 3) = iv.getD j false),
      let outVals := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
        (List.ofFn z) (interpBodyGatesAux n (2 + 2 * n + 4 * iv.length) gs) vals
      let outIv := PNP.BoundedDepthFregeAndInterpolation.evalInterpGates z gs iv
      outVals.length = 2 + 2 * n + 4 * (iv.length + gs.length) ∧
      PNP.OracleCircuit.lookup outVals 0 = false ∧
      PNP.OracleCircuit.lookup outVals 1 = true ∧
      (∀ v : Fin n,
        PNP.OracleCircuit.lookup outVals (2 + 2 * v.val) = z v ∧
        PNP.OracleCircuit.lookup outVals (2 + 2 * v.val + 1) = !(z v)) ∧
      (∀ j : Nat, j < iv.length + gs.length →
        PNP.OracleCircuit.lookup outVals (2 + 2 * n + 4 * j + 3) = outIv.getD j false) := by
  intro gs
  induction gs with
  | nil => intro iv vals _ hlen h0 h1 hlit hgate; exact ⟨hlen, h0, h1, hlit, hgate⟩
  | cons g gs ih =>
      intro iv vals hgs hlen h0 h1 hlit hgate
      have hg0 : g.valid iv.length = true := hgs 0 (Nat.zero_lt_succ _)
      set base := 2 + 2 * n + 4 * iv.length
      have hgeval : ∃ b0 b1 b2 : Bool,
          PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
            (List.ofFn z) (interpGateBlock n base g) vals =
            vals ++ [b0, b1, b2, g.eval z iv] := by
        have hw_eval := fun w (hw : w.valid iv.length = true) =>
          interpWire_eval_eq_lookup z iv vals rfl (Nat.le_of_eq hlen.symm) h0 h1 hlit hgate w hw
        have hlkp_add : ∀ (t : List Bool) (k : Nat),
            PNP.OracleCircuit.lookup (vals ++ t) (vals.length + k) =
              PNP.OracleCircuit.lookup t k := fun t k => by
          rw [PNP.OracleCircuit.lookup, PNP.OracleCircuit.lookup,
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hlkp_add0 : ∀ (t : List Bool),
            PNP.OracleCircuit.lookup (vals ++ t) vals.length =
              PNP.OracleCircuit.lookup t 0 := fun t => by
          simpa only [Nat.add_zero] using hlkp_add t 0
        cases g with
        | not w =>
            have hwe := hw_eval w hg0
            refine ⟨!(w.eval z iv), true, true, ?_⟩
            dsimp only [interpGateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
              PNP.BoundedDepthFregeAndInterpolation.InterpGate.eval]
            rw [← hwe, ← hlen]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [hlkp_add0, hlkp_add _ 1]
            dsimp only [PNP.OracleCircuit.lookup, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some]
            rw [Bool.and_true]
        | and l r =>
            have hlr := Bool.and_eq_true _ _ |>.mp hg0
            have hle := hw_eval l hlr.1
            have hre := hw_eval r hlr.2
            have hl_lt : interpWireIdx n l < vals.length := by rw [hlen]; exact interpWireIdx_lt l hlr.1
            have hr_lt : interpWireIdx n r < vals.length := by rw [hlen]; exact interpWireIdx_lt r hlr.2
            refine ⟨true, true, true, ?_⟩
            dsimp only [interpGateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
              PNP.BoundedDepthFregeAndInterpolation.InterpGate.eval]
            have h3 : ∀ {w : PNP.BoundedDepthFregeAndInterpolation.InterpWire n},
                interpWireIdx n w < vals.length →
                PNP.OracleCircuit.lookup (((vals ++ [true]) ++ [true]) ++ [true]) (interpWireIdx n w) =
                  PNP.OracleCircuit.lookup vals (interpWireIdx n w) := fun {w} hw => by
              rw [lookup_append_left (by simp only [List.length_append, List.length_singleton]; omega),
                lookup_append_left (by simp only [List.length_append, List.length_singleton]; omega),
                lookup_append_left hw]
            rw [h3 hl_lt, h3 hr_lt, ← hle, ← hre]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
        | or l r =>
            have hlr := Bool.and_eq_true _ _ |>.mp hg0
            have hle := hw_eval l hlr.1
            have hre := hw_eval r hlr.2
            have hr_lt : interpWireIdx n r < vals.length := by rw [hlen]; exact interpWireIdx_lt r hlr.2
            have hv0 : (!PNP.OracleCircuit.lookup vals (interpWireIdx n l)) = !(l.eval z iv) :=
              congrArg Bool.not hle.symm
            have hv1 : (!PNP.OracleCircuit.lookup (vals ++ [!l.eval z iv]) (interpWireIdx n r)) =
                !(r.eval z iv) := by
              rw [lookup_append_left hr_lt, ← hre]
            refine ⟨!(l.eval z iv), !(r.eval z iv), (!(l.eval z iv)) && (!(r.eval z iv)), ?_⟩
            have hdeMorgan : (!((!l.eval z iv) && (!r.eval z iv))) = (l.eval z iv || r.eval z iv) := by
              cases l.eval z iv <;> cases r.eval z iv <;> rfl
            dsimp only [interpGateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
              PNP.BoundedDepthFregeAndInterpolation.InterpGate.eval]
            rw [hv0, hv1, ← hlen]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [hlkp_add0, hlkp_add _ 1, hlkp_add _ 2]
            dsimp only [PNP.OracleCircuit.lookup, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some]
            rw [hdeMorgan]
      rcases hgeval with ⟨b0, b1, b2, hblk⟩
      set vals' := vals ++ [b0, b1, b2, g.eval z iv]
      set iv' := iv ++ [g.eval z iv]
      have hiv'_len : iv'.length = iv.length + 1 := List.length_append ..
      have hlen' : vals'.length = 2 + 2 * n + 4 * iv'.length := by
        rw [List.length_append, hlen, hiv'_len]; dsimp only [List.length_cons, List.length_nil]
        clear * -; omega
      have h0' : PNP.OracleCircuit.lookup vals' 0 = false := by
        rw [← h0]; exact lookup_append_left (by clear * - hlen; omega)
      have h1' : PNP.OracleCircuit.lookup vals' 1 = true := by
        rw [← h1]; exact lookup_append_left (by clear * - hlen; omega)
      have hlit' : ∀ v : Fin n,
          PNP.OracleCircuit.lookup vals' (2 + 2 * v.val) = z v ∧
          PNP.OracleCircuit.lookup vals' (2 + 2 * v.val + 1) = !(z v) := fun v => by
        have hvv := hlit v; have hv := v.isLt
        exact ⟨by rw [← hvv.1]; exact lookup_append_left (by clear * - hlen hv; omega),
          by rw [← hvv.2]; exact lookup_append_left (by clear * - hlen hv; omega)⟩
      have hgate' : ∀ j : Nat, j < iv'.length →
          PNP.OracleCircuit.lookup vals' (2 + 2 * n + 4 * j + 3) = iv'.getD j false := fun j hj => by
        by_cases hjm : j < iv.length
        · rw [lookup_append_left (by clear * - hlen hjm; omega), hgate j hjm,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjm]
        · have hjeq : j = iv.length := by clear * - hj hiv'_len hjm; omega
          subst hjeq
          rw [PNP.OracleCircuit.lookup, List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq hlen) (Nat.le_add_right _ 3)),
            hlen, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
      have hgs' : ∀ (m : Nat) (hm : m < gs.length), gs[m].valid (iv'.length + m) = true := fun m hm => by
        have := hgs (m + 1) (Nat.succ_lt_succ hm)
        rwa [show iv.length + (m + 1) = iv'.length + m by rw [hiv'_len]; clear * -; omega] at this
      have ih_res := ih iv' vals' hgs' hlen' h0' h1' hlit' hgate'
      have heq_base : 2 + 2 * n + 4 * iv'.length = base + 4 := by rw [hiv'_len]; dsimp only [base]; clear * -; omega
      dsimp only [interpBodyGatesAux, PNP.BoundedDepthFregeAndInterpolation.evalInterpGates]
      rw [PNP.OracleCircuit.evalGates_append, hblk, List.foldl_cons]
      have ih_len : (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
          (List.ofFn z) (interpBodyGatesAux n (base + 4) gs) vals').length =
          2 + 2 * n + 4 * (iv.length + (g :: gs).length) := by
        have hlen_res := ih_res.1; rw [heq_base, hiv'_len] at hlen_res; rw [hlen_res, List.length_cons]; clear * -; omega
      refine ⟨ih_len, heq_base ▸ ih_res.2.1, heq_base ▸ ih_res.2.2.1, heq_base ▸ ih_res.2.2.2.1,
        fun j hj => heq_base ▸ ih_res.2.2.2.2 j (by rw [hiv'_len]; rw [List.length_cons] at hj; clear * - hj; omega)⟩

/-- Semantic preservation of `interpToOracleCircuit`: pure evaluation of
`interpToOracleCircuit n D` on `List.ofFn z` equals `D.eval z`. -/
theorem interpToOracleCircuit_eval {n : Nat}
    {D : PNP.BoundedDepthFregeAndInterpolation.InterpCircuit n}
    (hD : D.WellFormed)
    (z : PNP.FiniteSearch.Assignment n) :
    PNP.ConstructiveKarpLipton.evalPure (interpToOracleCircuit n D) (List.ofFn z) = D.eval z := by
  rcases hD with ⟨hout, hgates⟩
  have hpre := evalGates_prefix_values z n (Nat.le_refl n)
  set vals₀ := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
    (List.ofFn z) (interpPrefixGates n) []
  have hbody := evalGates_bodyAux z D.gates [] vals₀
    (fun m hm => by rw [List.length_nil, Nat.zero_add]; exact hgates m hm)
    hpre.1 hpre.2.1 hpre.2.2.1
    (fun v => hpre.2.2.2 v.val v.isLt) (fun j hj => by cases hj)
  set vals₁ := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle
    (List.ofFn z) (interpBodyGatesAux n (2 + 2 * n) D.gates) vals₀
  set iv₁ := PNP.BoundedDepthFregeAndInterpolation.evalInterpGates z D.gates []
  have hlen₁ : vals₁.length = 2 + 2 * n + 4 * D.gates.length := by
    have := hbody.1; rw [List.length_nil, Nat.zero_add] at this; exact this
  have hiv_len : iv₁.length = D.gates.length := by
    have hfold : ∀ (gs : List (PNP.BoundedDepthFregeAndInterpolation.InterpGate n)) (acc : List Bool),
        (PNP.BoundedDepthFregeAndInterpolation.evalInterpGates z gs acc).length =
          acc.length + gs.length := by
      intro gs
      induction gs with
      | nil => intro acc; rfl
      | cons g gs ih =>
          intro acc
          dsimp only [PNP.BoundedDepthFregeAndInterpolation.evalInterpGates] at *
          rw [List.foldl_cons, ih _, List.length_append, List.length_singleton, List.length_cons]
          omega
    have := hfold D.gates []
    rw [List.length_nil, Nat.zero_add] at this
    exact this
  have hout_eval := interpWire_eval_eq_lookup z iv₁ vals₁ hiv_len (by rw [hlen₁])
    hbody.2.1 hbody.2.2.1 hbody.2.2.2.1
    (fun j hj => hbody.2.2.2.2 j (by rw [List.length_nil, Nat.zero_add]; exact hiv_len ▸ hj))
    D.output hout
  unfold PNP.ConstructiveKarpLipton.evalPure PNP.OracleCircuit.evaluate interpToOracleCircuit
    PNP.BoundedDepthFregeAndInterpolation.InterpCircuit.eval
  rw [PNP.OracleCircuit.evalGates_append, PNP.OracleCircuit.evalGates_append]
  have hstep : PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle (List.ofFn z)
      [PNP.OracleCircuit.Gate.conj (interpWireIdx n D.output) (interpWireIdx n D.output)] vals₁ =
      vals₁ ++ [PNP.OracleCircuit.lookup vals₁ (interpWireIdx n D.output)] := by
    dsimp only [PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval]
    rw [Bool.and_self]
  change PNP.OracleCircuit.lookup
      (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle (List.ofFn z)
        [PNP.OracleCircuit.Gate.conj (interpWireIdx n D.output) (interpWireIdx n D.output)] vals₁)
      (2 + 2 * n + 4 * D.gates.length) = D.output.eval z iv₁
  rw [hstep, PNP.OracleCircuit.lookup, List.getElem?_append_right (Nat.le_of_eq hlen₁), hlen₁,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact hout_eval.symm

/-- Boolean predicate identifying non-oracle (`pure`) gates in an
`OracleCircuit.Gate`. -/
def isPureOracleGate : PNP.OracleCircuit.Gate → Bool
  | .oracle _ => false
  | _ => true

private theorem encodeGate_pure_length_le {vc pred : Nat}
    {g : PNP.OracleCircuit.Gate} (hp : isPureOracleGate g = true) (hv : g.valid vc pred = true) :
    (PNP.OracleCircuit.encodeGate g).length ≤ 5 + vc + 2 * pred := by
  cases g with
  | falsum | verum => dsimp only [PNP.OracleCircuit.encodeGate, List.length_cons, List.length_nil]; clear * -; omega
  | input idx =>
      have hi : idx < vc := of_decide_eq_true hv
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil, PNP.OracleCircuit.unary_length]; clear * - hi; omega
  | neg s =>
      have hs : s < pred := of_decide_eq_true hv
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil, PNP.OracleCircuit.unary_length]; clear * - hs; omega
  | conj l r =>
      have hlr : l < pred ∧ r < pred := of_decide_eq_true hv
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil, PNP.OracleCircuit.unary_length]; clear * - hlr; omega
  | oracle _ => cases hp

private theorem encodeGates_pure_length_le_wf (vc off : Nat)
    (gs : List PNP.OracleCircuit.Gate)
    (hpure : ∀ g ∈ gs, isPureOracleGate g = true)
    (hwf : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid vc (off + i) = true) :
    (PNP.OracleCircuit.encodeGates gs).length ≤ gs.length * (5 + vc + 2 * (off + gs.length)) := by
  induction gs generalizing off with
  | nil => simp only [PNP.OracleCircuit.encodeGates, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons g gs ih =>
      have hg_len : (PNP.OracleCircuit.encodeGate g).length ≤
          5 + vc + 2 * (off + (g :: gs).length) := by
        have h1 := encodeGate_pure_length_le (hpure g List.mem_cons_self) (hwf 0 (Nat.zero_lt_succ _))
        rw [List.length_cons]; omega
      have htail := ih (off + 1) (fun g' hg' => hpure g' (List.mem_cons_of_mem _ hg'))
        (fun i hi => by
          have := hwf (i + 1) (Nat.succ_lt_succ hi)
          rwa [show off + (i + 1) = off + 1 + i by omega] at this)
      rw [show off + 1 + gs.length = off + (g :: gs).length by rw [List.length_cons]; omega] at htail
      dsimp only [PNP.OracleCircuit.encodeGates] at htail ⊢
      rw [List.length_cons] at hg_len htail ⊢
      rw [List.flatMap_cons, List.length_append]
      rw [Nat.add_one_mul gs.length (5 + vc + 2 * (off + (gs.length + 1)))]
      omega

private theorem interpPrefixGates_pure (n : Nat) :
    ∀ g ∈ interpPrefixGates n, isPureOracleGate g = true := by
  intro g hg
  simp only [interpPrefixGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hg
  rcases hg with (rfl | rfl) | ⟨v, _, rfl | rfl⟩ <;> rfl

private theorem interpBodyGatesAux_pure {n : Nat} :
    ∀ (gs : List (PNP.BoundedDepthFregeAndInterpolation.InterpGate n)) (base : Nat),
      ∀ g ∈ interpBodyGatesAux n base gs, isPureOracleGate g = true := by
  intro gs
  induction gs with
  | nil => intro base g hg; cases hg
  | cons ig gs ih =>
      intro base g hg
      simp only [interpBodyGatesAux, List.mem_append] at hg
      rcases hg with hg | hg
      · cases ig <;> simp only [interpGateBlock, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
          rcases hg with rfl | rfl | rfl | rfl <;> rfl
      · exact ih (base + 4) g hg

/-- Quadratic encoded bit-size bound for `interpToOracleCircuit n D`: at most
`72 * (n + D.size + 1) ^ 2` bits whenever `D` is well-formed. -/
theorem encode_interpToOracleCircuit_length_le {n : Nat}
    {D : PNP.BoundedDepthFregeAndInterpolation.InterpCircuit n}
    (hD : D.WellFormed) :
    (PNP.OracleCircuit.encode (interpToOracleCircuit n D)).length ≤
      72 * (n + D.size + 1) ^ 2 := by
  have hwf := interpToOracleCircuit_wellFormed hD
  have hlen : (interpToOracleCircuit n D).gates.length = 2 + 2 * n + 4 * D.gates.length + 1 := by
    dsimp only [interpToOracleCircuit]
    rw [List.length_append, List.length_append, interpPrefixGates_length, interpBodyGatesAux_length,
      List.length_singleton]
  have hpure : ∀ g ∈ (interpToOracleCircuit n D).gates, isPureOracleGate g = true := by
    intro g hg
    simp only [interpToOracleCircuit, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | rfl
    · exact interpPrefixGates_pure n g hg
    · exact interpBodyGatesAux_pure D.gates (2 + 2 * n) g hg
    · rfl
  have henc := encodeGates_pure_length_le_wf n 0 (interpToOracleCircuit n D).gates hpure
    (fun i hi => by have := hwf.2 ⟨i, hi⟩; rw [Nat.zero_add]; exact this)
  set M := n + D.size + 1
  have hM1 : 1 ≤ M := by clear * -; omega
  have hL : (interpToOracleCircuit n D).gates.length ≤ 4 * M := by
    dsimp only [M, PNP.BoundedDepthFregeAndInterpolation.InterpCircuit.size] at *
    clear * - hlen; omega
  have h5 : 5 + n + 2 * (0 + (interpToOracleCircuit n D).gates.length) ≤ 13 * M := by
    dsimp only [M, PNP.BoundedDepthFregeAndInterpolation.InterpCircuit.size] at *
    clear * - hlen; omega
  have henc' : (PNP.OracleCircuit.encodeGates (interpToOracleCircuit n D).gates).length ≤
      52 * M ^ 2 := by
    calc (PNP.OracleCircuit.encodeGates (interpToOracleCircuit n D).gates).length
        ≤ (interpToOracleCircuit n D).gates.length *
            (5 + n + 2 * (0 + (interpToOracleCircuit n D).gates.length)) := henc
      _ ≤ 4 * M * (13 * M) := Nat.mul_le_mul hL h5
      _ = 52 * M ^ 2 := by
          rw [Nat.mul_assoc 4, Nat.mul_left_comm M 13 M, ← Nat.mul_assoc 4 13, ← Nat.pow_two]
  have hhdr : (PNP.OracleCircuit.encode (interpToOracleCircuit n D)).length =
      (n + 1) + ((interpToOracleCircuit n D).gates.length + 1) +
        ((2 + 2 * n + 4 * D.gates.length) + 1) +
        (PNP.OracleCircuit.encodeGates (interpToOracleCircuit n D).gates).length := by
    dsimp only [PNP.OracleCircuit.encode, interpToOracleCircuit]
    simp only [List.length_append, PNP.OracleCircuit.unary_length, Nat.add_assoc]
  rw [hhdr]
  have hnM : n + 1 ≤ M := by dsimp only [M]; clear * -; omega
  have hoM : (2 + 2 * n + 4 * D.gates.length) + 1 ≤ 4 * M := by
    dsimp only [M, PNP.BoundedDepthFregeAndInterpolation.InterpCircuit.size]; clear * -; omega
  have hMM : M ≤ M ^ 2 := Nat.le_self_pow (Nat.succ_ne_zero 1) M
  clear * - henc' hL hnM hoM hMM; omega

/-- A commitment pair whose verifiers are explicit **depth-≤-3 `TC⁰` circuits** and whose
computational hiding resists all polynomial-size **`OracleCircuit.Circuit` distinguishers (`P/poly`)**.
Via `tc0ToInterpCircuit` and `interpToOracleCircuit`, it bridges directly to
`CryptoCommitmentPair` in Chokepoint 3 (`H10c`). -/
structure TC0Depth3CommitmentPair where
  randLen0 : Nat → Nat
  randLen1 : Nat → Nat
  tcVerify0 : (n : Nat) → PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit
  tcVerify1 : (n : Nat) → PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit
  wf0 : ∀ n, (tcVerify0 n).WellFormed
  wf1 : ∀ n, (tcVerify1 n).WellFormed
  depth0 : ∀ n, (tcVerify0 n).depth ≤ 3
  depth1 : ∀ n, (tcVerify1 n).depth ≤ 3
  vc0 : ∀ n, (tcVerify0 n).varCount = randLen0 n + n
  vc1 : ∀ n, (tcVerify1 n).varCount = randLen1 n + n
  perfectBinding : ∀ n
    (r₀ : PNP.FiniteSearch.Assignment (randLen0 n))
    (r₁ : PNP.FiniteSearch.Assignment (randLen1 n))
    (z : PNP.FiniteSearch.Assignment n),
    ¬ ((tcVerify0 n).eval (List.ofFn (PNP.BoundedDepthFregeAndInterpolation.concatAssign r₀ z)) = true ∧
       (tcVerify1 n).eval (List.ofFn (PNP.BoundedDepthFregeAndInterpolation.concatAssign r₁ z)) = true)
  oracleHiding : ∀ c k : Nat, ∃ n : Nat, ∀ D : PNP.OracleCircuit.Circuit,
    D.WellFormed → D.varCount = n →
    (∀ (z : PNP.FiniteSearch.Assignment n)
       (r₀ : PNP.FiniteSearch.Assignment (randLen0 n)),
       (tcVerify0 n).eval (List.ofFn (PNP.BoundedDepthFregeAndInterpolation.concatAssign r₀ z)) = true →
       PNP.ConstructiveKarpLipton.evalPure D (List.ofFn z) = false) →
    (∀ (z : PNP.FiniteSearch.Assignment n)
       (r₁ : PNP.FiniteSearch.Assignment (randLen1 n)),
       (tcVerify1 n).eval (List.ofFn (PNP.BoundedDepthFregeAndInterpolation.concatAssign r₁ z)) = true →
       PNP.ConstructiveKarpLipton.evalPure D (List.ofFn z) = true) →
    c * (n + 1) ^ k < (PNP.OracleCircuit.encode D).length

/-- Lift `TC0Depth3CommitmentPair` (`TC⁰` depth ≤ 3 + `OracleCircuit` security) to
`BoundedDepthFregeAndInterpolation.CryptoCommitmentPair`. -/
def TC0Depth3CommitmentPair.toCryptoCommitmentPair
    (C : TC0Depth3CommitmentPair) :
    PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair where
  randLen0 := C.randLen0
  randLen1 := C.randLen1
  verify0 n := oracleToInterpCircuit (C.randLen0 n + n)
    (PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit (C.tcVerify0 n))
  verify1 n := oracleToInterpCircuit (C.randLen1 n + n)
    (PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit (C.tcVerify1 n))
  wf0 n := by
    have hsp := PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit_spec (C.tcVerify0 n) (C.wf0 n)
    exact oracleToInterpCircuit_wellFormed hsp.1 (hsp.2.1.trans (C.vc0 n))
  wf1 n := by
    have hsp := PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit_spec (C.tcVerify1 n) (C.wf1 n)
    exact oracleToInterpCircuit_wellFormed hsp.1 (hsp.2.1.trans (C.vc1 n))
  perfectBinding n r₀ r₁ z := by
    have h0 := (PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit_spec (C.tcVerify0 n) (C.wf0 n)).2.2.2
      (List.ofFn (PNP.BoundedDepthFregeAndInterpolation.concatAssign r₀ z))
    have h1 := (PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit_spec (C.tcVerify1 n) (C.wf1 n)).2.2.2
      (List.ofFn (PNP.BoundedDepthFregeAndInterpolation.concatAssign r₁ z))
    rw [oracleToInterpCircuit_eval, h0, oracleToInterpCircuit_eval, h1]
    exact C.perfectBinding n r₀ r₁ z
  computationalHiding c k := by
    obtain ⟨n, hn⟩ := C.oracleHiding (72 * (c + 2) ^ 2) (2 * k + 2)
    refine ⟨n, fun D hD hSep0 hSep1 => ?_⟩
    have h0_spec := (PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit_spec (C.tcVerify0 n) (C.wf0 n)).2.2.2
    have h1_spec := (PNP.Depth3TC0AndPRFFrontier.tc0ToOracleCircuit_spec (C.tcVerify1 n) (C.wf1 n)).2.2.2
    have hD_oracle := hn (interpToOracleCircuit n D) (interpToOracleCircuit_wellFormed hD) rfl
      (fun z r₀ htc => by
        rw [interpToOracleCircuit_eval hD z]
        apply hSep0 z r₀
        rw [oracleToInterpCircuit_eval, h0_spec]
        exact htc)
      (fun z r₁ htc => by
        rw [interpToOracleCircuit_eval hD z]
        apply hSep1 z r₁
        rw [oracleToInterpCircuit_eval, h1_spec]
        exact htc)
    have hlen := encode_interpToOracleCircuit_length_le hD
    rcases Nat.lt_or_ge (c * (n + 1) ^ k) D.size with hlt | hle'
    · exact hlt
    · exfalso
      have h1 : n + D.size + 1 ≤ (c + 2) * (n + 1) ^ (k + 1) := by
        have hnp : n + 1 ≤ (n + 1) ^ (k + 1) := by
          have := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left 1 k)
          rwa [Nat.pow_one] at this
        have hdk : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
        have h2 : (n + 1) ^ (k + 1) + c * (n + 1) ^ (k + 1) ≤ (c + 2) * (n + 1) ^ (k + 1) := by
          have h1c : (n + 1) ^ (k + 1) + c * (n + 1) ^ (k + 1) = (1 + c) * (n + 1) ^ (k + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [h1c]
          exact Nat.mul_le_mul_right _ (by omega)
        calc n + D.size + 1
            ≤ n + 1 + c * (n + 1) ^ k := by omega
          _ ≤ (n + 1) ^ (k + 1) + c * (n + 1) ^ (k + 1) :=
              Nat.add_le_add hnp (Nat.mul_le_mul_left c hdk)
          _ ≤ (c + 2) * (n + 1) ^ (k + 1) := h2
      have hsq : (n + D.size + 1) ^ 2 ≤ (c + 2) ^ 2 * (n + 1) ^ (2 * k + 2) := by
        calc (n + D.size + 1) ^ 2
            ≤ ((c + 2) * (n + 1) ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = (c + 2) ^ 2 * (n + 1) ^ (2 * k + 2) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm k 2]
      have hfin : (PNP.OracleCircuit.encode (interpToOracleCircuit n D)).length ≤
          72 * (c + 2) ^ 2 * (n + 1) ^ (2 * k + 2) :=
        Nat.le_trans hlen (Nat.mul_assoc 72 ((c + 2) ^ 2) _ ▸ Nat.mul_le_mul_left 72 hsq)
      exact Nat.not_le_of_gt hD_oracle hfin

/-- **Bridge 1 (Chokepoint 2B ↔ Chokepoint 3 Unified Dichotomy):**
Unites `G10b` (`TC0Depth3PRF`), `G10c` (`firstHardDepth3TC0Prop_evades_g10b`),
`H10a` (`dagRes_feasible_interpolation`), `H10b` (`cuttingPlanes_exponentially_separates_from_treeRes_on_php`),
and `H10c` (`prf_or_hard_disjoint_pair_blocks_feasible_interpolation`) through our explicit
`tc0ToInterpCircuit` + `TC0Depth3CommitmentPair.toCryptoCommitmentPair` bridge, proving a genuine
separation between `DAGRes` and proof systems like `TC⁰`-Frege / `Frege` under `TC⁰` PRFs. -/
theorem chokepoint2b_chokepoint3_interpolation_prf_dichotomy :
    -- (1) Unconditional separation anchor: `dagResSystem` admits quadratic feasible interpolation
    --     (and transfers any `InterpCircuit` lower bound to `dagResSystem`), while anti-large
    --     `firstHardDepth3TC0Prop` evades `G10b` against all depth-3 `TC⁰` (`A*(n+2)^k`)
    ((PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem 3 1 ∧
      PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem ∧
      (∀ (P : PNP.BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair),
        PNP.BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard P →
        ∀ d e : Nat, ∃ n : Nat,
          ∀ π : PNP.BoundedDepthFregeAndInterpolation.dagResSystem.Proof (P.splitCNF n).toCNF,
            d * (n + 1) ^ e < PNP.BoundedDepthFregeAndInterpolation.dagResSystem.size π) ∧
      (∀ A k : Nat,
        PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0
          (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
            PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) A k) ∧
      (∀ d : Nat,
        ¬ PNP.NaturalProofsBarrier.LargeDensity
          (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
            PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) (fun n => 2 ^ (n ^ d)))) ∧
    -- (2) Unified `TC⁰`-Cryptography Dichotomy: under `F : TC0Depth3PRF` + `C : TC0Depth3CommitmentPair`,
    --     (a) `G10b` blocks all constructive large properties useful against depth-3 `TC⁰` (and `d ≥ 3` `TC⁰`),
    --     (b) AND every proof system `S` either requires superpolynomial refutations of the depth-3 `TC⁰`
    --         commitment binding CNF OR fails polynomial feasible interpolation (separating `S` from `DAGRes`),
    --     (c) AND similarly for `fregeSystem` on any `SuperPolyDisjointPairHard P`!
    ((∀ {A k : Nat} {invDenom : Nat → Nat}
        (_F : PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A k invDenom)
        (S : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
        (C : TC0Depth3CommitmentPair),
        (∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P A k)) ∧
        (∀ d : Nat, 3 ≤ d → ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.Depth3TC0AndPRFFrontier.UsefulAgainstTC0 P d A k)) ∧
        ((∀ cRef kRef : Nat, ∃ n : Nat,
            ∀ π : S.Proof (C.toCryptoCommitmentPair.toDisjointPair.splitCNF n).toCNF,
              cRef * (n + 1) ^ kRef < S.size π) ∨
          (¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation S ∧
            PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
              PNP.BoundedDepthFregeAndInterpolation.dagResSystem))) ∧
      (∀ (P : PNP.BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair),
        PNP.BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard P →
        (∀ cRef kRef : Nat, ∃ n : Nat,
          ∀ π : PNP.BoundedDepthFregeAndInterpolation.FregeProof (P.splitCNF n).toCNF,
            cRef * (n + 1) ^ kRef < π.size) ∨
        (¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
            PNP.BoundedDepthFregeAndInterpolation.fregeSystem ∧
          PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
            PNP.BoundedDepthFregeAndInterpolation.dagResSystem)))) := by
  refine ⟨⟨PNP.BoundedDepthFregeAndInterpolation.dagRes_admits_feasible_interpolation,
      ⟨3, 1, PNP.BoundedDepthFregeAndInterpolation.dagRes_admits_feasible_interpolation⟩,
      fun P hHard =>
        (PNP.BoundedDepthFregeAndInterpolation.feasible_interpolation_transfers_circuit_lower_bound
          PNP.BoundedDepthFregeAndInterpolation.dagRes_admits_feasible_interpolation P).2 hHard,
      PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop_evades_g10b.1,
      PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop_evades_g10b.2.2.2⟩,
    ⟨?_, ?_⟩⟩
  · intro A k invDenom F S C
    refine ⟨fun P => (PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf F P).1,
      fun d hd P => (PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf F P).2.1 d hd,
      ?_⟩
    by_cases hPoly : ∃ cRef kRef : Nat, ∀ n : Nat,
        ∃ π : S.Proof (C.toCryptoCommitmentPair.toDisjointPair.splitCNF n).toCNF,
          S.size π ≤ cRef * (n + 1) ^ kRef
    · rcases hPoly with ⟨cRef, kRef, hRef⟩
      exact Or.inr ⟨PNP.BoundedDepthFregeAndInterpolation.prf_or_hard_disjoint_pair_blocks_feasible_interpolation.1
          S C.toCryptoCommitmentPair cRef kRef hRef,
        ⟨3, 1, PNP.BoundedDepthFregeAndInterpolation.dagRes_admits_feasible_interpolation⟩⟩
    · refine Or.inl fun cRef kRef => ?_
      push Not at hPoly
      exact hPoly cRef kRef
  · intro P hHard
    by_cases hPoly : ∃ cRef kRef : Nat, ∀ n : Nat,
        ∃ π : PNP.BoundedDepthFregeAndInterpolation.FregeProof (P.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef
    · rcases hPoly with ⟨cRef, kRef, hRef⟩
      exact Or.inr ⟨PNP.BoundedDepthFregeAndInterpolation.prf_or_hard_disjoint_pair_blocks_feasible_interpolation.2
          P cRef kRef hHard hRef,
        ⟨3, 1, PNP.BoundedDepthFregeAndInterpolation.dagRes_admits_feasible_interpolation⟩⟩
    · refine Or.inl fun cRef kRef => ?_
      push Not at hPoly
      exact hPoly cRef kRef

/-! ### Bridge 2: Chokepoint 1 (`ACC⁰` / `SYM⁺` / `TC⁰` State Space) ↔ Chokepoint 2B (`Depth-2/3 TC⁰` & `PRF`) -/

/-- **Chokepoint 1 Batch-Speedup Blocker (`[propext, Quot.sound]`):**
Once the `SYM⁺` batch size crosses `2 ^ n ≤ 2 ^ (splitK n) * M_bound n` infinitely often
(`tc0_batch_eval_state_space_barrier`), **both** `FasterThanBruteForceCAPP` (`E10b`) and the
subexponential `hFaster` hypothesis feeding `williams_symPlus_implies_nexp_lower_bound` (`E9`) are
formally falsified. -/
theorem symPlus_batch_speedup_blocked_io
    {D_bound splitK M_bound T_compile : Nat → Nat}
    (hCross : ∀ n₀ : Nat, ∃ n ≥ n₀, 2 ^ n ≤ 2 ^ splitK n * M_bound n) :
    (∀ S : Nat → Nat,
      ¬ (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n +
            D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n)) ∧
    (PNP.WilliamsTC0AndNonUniformBarrier.FasterThanBruteForceCAPP D_bound
      (PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile) → False) := by
  constructor
  · intro S ⟨n₀, hn₀⟩
    obtain ⟨n, hn, hcr⟩ := hCross n₀
    have hsat : 2 ^ n ≤ PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n :=
      (PNP.WilliamsTC0AndNonUniformBarrier.tc0_batch_eval_state_space_barrier n 0 0).2.2.1
        splitK M_bound T_compile hcr
    have hlt := hn₀ n hn
    have hpos : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    have hbig : 2 ^ n ≤ (S n + PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n +
        D_bound n + n + 1) * (n + 1) * (n + 1) := by
      calc 2 ^ n
          ≤ PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n := hsat
        _ ≤ S n + PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n +
              D_bound n + n + 1 := by omega
        _ ≤ (S n + PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n +
              D_bound n + n + 1) * ((n + 1) * (n + 1)) := Nat.le_mul_of_pos_right _ hpos
        _ = (S n + PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n +
              D_bound n + n + 1) * (n + 1) * (n + 1) := (Nat.mul_assoc _ _ _).symm
    omega
  · intro capp
    obtain ⟨n₀, hn₀⟩ := capp.time_le_subexp
    obtain ⟨n, hn, hcr⟩ := hCross n₀
    have hsat : 2 ^ n ≤ PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n :=
      (PNP.WilliamsTC0AndNonUniformBarrier.tc0_batch_eval_state_space_barrier n 0 0).2.2.1
        splitK M_bound T_compile hcr
    have hlt := hn₀ n hn
    have hpos : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    have hbig : 2 ^ n ≤
        PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n * (n + 1) * (n + 1) := by
      calc 2 ^ n
          ≤ PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n := hsat
        _ ≤ PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n * ((n + 1) * (n + 1)) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n * (n + 1) * (n + 1) :=
            (Nat.mul_assoc _ _ _).symm
    omega

/-- **Bridge 2 (Chokepoint 1 ↔ Chokepoint 2B Sharp Dual Boundary):**
Formalizes the exact 3-layer transition `ACC⁰ → Depth-2 TC⁰ → Depth-3 TC⁰`:
1. **`ACC⁰`:** `E10a` (`acc0_to_symPlus_sound` + `williams_multiLayer_acc0_implies_nexp_lower_bound`)
   pushes `NEXP` lower bounds through `ACC⁰`, while `PARITY ∉ AC⁰[3]` (`G8`/`G9a`).
2. **`Depth-2 TC⁰`:** `PARITY ∈ TC⁰` already incurs degree-`n` / `2^n` `SYM⁺` PTF explosion (`E9c`),
   while `E10c` + `symPlus_batch_speedup_blocked_io` block `fastZetaNat` once
   `2^n ≤ 2^(splitK n) * M_bound n`; yet `highDiscrepancyProp` still proves exponential
   lower bounds (`IP₂`, `G9b`) against depth-2 bounded-weight `TC⁰`.
3. **`Depth-3 TC⁰`:** `keyedDepth3TC0Family` (`G10a`) and `ip2TC0Depth3Circuit` (`G9b`) break
   depth-2 polyweight `TC⁰` AND `highDiscrepancyProp`; simultaneously, state-space explosion kills
   `FasterThanBruteForceCAPP` while `TC0Depth3PRF` (`G10b`) locks Razborov–Rudich natural proofs out
   of depth-3 `TC⁰`, leaving only anti-large (`firstHardDepth3TC0Prop`) or syntactic properties (`G10c`). -/
theorem chokepoint1_chokepoint2b_acc0_to_depth3_dual_wall (n s W : Nat) :
    -- Layer 1 (`ACC^0`): sound `SYM^+` compilation + Williams multi-layer NEXP route + `PARITY ∉ AC^0[3]`
    ((∀ {m : Nat}, 1 ≤ m → ∀ C : PNP.WilliamsACC0Bridge.ACC0Circuit m,
        let b := PNP.WilliamsTC0AndNonUniformBarrier.acc0MaxBoolFanIn C.gates
        let S := PNP.WilliamsTC0AndNonUniformBarrier.acc0MaxModFanIn C.gates
        let d := PNP.WilliamsTC0AndNonUniformBarrier.acc0Depth C.gates
        let B := PNP.WilliamsTC0AndNonUniformBarrier.acc0CompositeBound m b S d
        let Csym := PNP.WilliamsTC0AndNonUniformBarrier.compileACC0Composite m C
        Csym.deg = B.deg ∧ Csym.weightBound = B.wt ∧ Csym.terms.length ≤ B.len ∧
          (∀ mask < 2 ^ C.varCount,
            Csym.evalMask mask = C.eval (PNP.WilliamsPolynomialMethod.maskToWord C.varCount mask))) ∧
      (∀ (_sys : PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem)
        {p e d_cap b_cap c_S k_S c_D k_D c_acc k_acc c_T k_T : Nat},
        PNP.WilliamsACC0Bridge.IsPrimeNat p → 1 ≤ e →
        ∀ {S D_bound S_acc T_compile : Nat → Nat},
        (∀ k, S k ≤ c_S * (k + 2) ^ k_S) →
        (∀ k, D_bound k ≤ c_D * (k + 2) ^ k_D) →
        (∀ k, S_acc k ≤ c_acc * (k + 2) ^ k_acc) →
        (∀ k, T_compile k ≤ c_T * (k + 2) ^ k_T) →
        (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
          PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
        (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
          PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
        PNP.WilliamsTC0AndNonUniformBarrier.MultiLayerACC0SimSpec
          p e D_bound S_acc d_cap b_cap → False) ∧
      (PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
        ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord)) ∧
    -- Layer 2 (`Depth-2 TC^0`): degree-n parity & state-space wall blocks Williams, while `IP_2` & discrepancy separate Depth-2 `TC^0`
    ((∀ P : PNP.WilliamsACC0Bridge.IntPTF n,
        (∀ x : PNP.OracleCircuit.Word, x.length = n →
          P.evalMask (PNP.WilliamsPolynomialMethod.wordToMask x) =
            (PNP.WilliamsACC0Bridge.majMajParity n).eval x) →
        n ≤ P.deg) ∧
      (n ≤ s * PNP.WilliamsTC0AndNonUniformBarrier.floorLog2 (2 * W + 1) →
        2 ^ n ≤ (2 * W + 1) ^ s) ∧
      (∀ {D_bound splitK M_bound T_compile : Nat → Nat},
        (∀ n₀ : Nat, ∃ k ≥ n₀, 2 ^ k ≤ 2 ^ splitK k * M_bound k) →
        (∀ S : Nat → Nat, ¬ (∃ n₀ : Nat, ∀ k ≥ n₀,
          (S k + PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile k +
              D_bound k + k + 1) * (k + 1) * (k + 1) < 2 ^ k)) ∧
        (PNP.WilliamsTC0AndNonUniformBarrier.FasterThanBruteForceCAPP D_bound
          (PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile) → False)) ∧
      (∀ C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
        2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
          2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      (PNP.NaturalProofsBarrier.LargeDensity
          PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) ∧
        ∀ m : Nat,
          (PNP.ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit (2 * m)).WellFormed ∧
          (PNP.ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit (2 * m)).depth ≤ 3 ∧
          PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (2 * m)
            (PNP.ThresholdAndNaturalProofsFrontier.ip2Table m) = true)) ∧
    -- Layer 3 (`Depth-3 TC^0`): both Williams (`E10c`) & Razborov–Rudich (`G10b`) hit their simultaneous wall
    ((PNP.Depth3TC0AndPRFFrontier.InDepth3TC0
          (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family []) ∧
        ¬ PNP.Depth3TC0AndPRFFrontier.InDepth2PolyWeightTC0
          (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family [])) ∧
      (∀ {A k : Nat} {invDenom : Nat → Nat}
        (_F : PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A k invDenom)
        (P : PNP.NaturalProofsBarrier.TruthTableProperty),
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P A k)) ∧
      (∀ {A k : Nat} {invDenom : Nat → Nat}
        (F : PNP.ThresholdAndNaturalProofsFrontier.TC0PRFEnsemble 3 A k)
        (hWire : ∀ (m : Nat) (seed : Fin (F.seedCount m)),
          PNP.Depth3TC0AndPRFFrontier.tc0WireCount (F.fn m seed) ≤ A * (m + 2) ^ k)
        (IsEasy : PNP.NaturalProofsBarrier.TruthTableProperty → Prop),
        (∀ D : PNP.NaturalProofsBarrier.TruthTableProperty, IsEasy D →
          ¬ ∃ n₀ : Nat, ∀ m ≥ n₀,
            PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage
              (PNP.Depth3TC0AndPRFFrontier.tc0PRFToPRFEnsemble F hWire) D invDenom m) →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (IsEasy P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P A k))) :=
  ⟨⟨fun hm C => PNP.WilliamsTC0AndNonUniformBarrier.acc0_to_symPlus_sound hm C,
    fun sys {_ _ _ _ _ _ _ _ _ _ _ _} hp he {_ _ _ _} hS hD hAcc hT hE hDef sim =>
      PNP.WilliamsTC0AndNonUniformBarrier.williams_multiLayer_acc0_implies_nexp_lower_bound
        sys hp he hS hD hAcc hT hE hDef sim,
    ⟨PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.1,
     PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.2.1⟩⟩,
   ⟨PNP.WilliamsACC0Bridge.parity_ptf_requires_degree_n n,
    (PNP.WilliamsTC0AndNonUniformBarrier.tc0_batch_eval_state_space_barrier n s W).1.1,
    fun {_ _ _ _} hCross => symPlus_batch_speedup_blocked_io hCross,
    PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound n W,
    ⟨PNP.Depth3TC0AndPRFFrontier.depth2_vs_depth3_prf_sharpness.1.1,
     PNP.Depth3TC0AndPRFFrontier.depth2_vs_depth3_prf_sharpness.1.2.2⟩⟩,
   ⟨⟨PNP.Depth3TC0AndPRFFrontier.depth3_tc0_separates_from_depth2_polyweight_tc0.1,
     PNP.Depth3TC0AndPRFFrontier.depth3_tc0_separates_from_depth2_polyweight_tc0.2.2.1⟩,
    fun {_ _ _} F P =>
      (PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf F P).1,
    fun {_ _ _} F hWire IsEasy hSec P =>
      PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_choice_free
        F hWire IsEasy hSec P⟩⟩

/-! ### Bridge 3: Unified Phase-2 Cross-Chokepoint Couplings & Master Phase-1+Phase-2 Panorama -/

/-- Bundles all cross-chokepoint couplings connecting Trunks E, F, G, and H. -/
theorem phase2_cross_chokepoint_couplings (n s W : Nat) :
    -- Coupling A (Chokepoint 2B ↔ Chokepoint 3): `TC⁰` PRFs + commitments vs `DAGRes` interpolation
    ((PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem 3 1 ∧
      (∀ {A k : Nat} {invDenom : Nat → Nat}
        (_F : PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A k invDenom)
        (S : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
        (C : TC0Depth3CommitmentPair),
        (∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P A k)) ∧
        ((∀ cRef kRef : Nat, ∃ m : Nat,
            ∀ π : S.Proof (C.toCryptoCommitmentPair.toDisjointPair.splitCNF m).toCNF,
              cRef * (m + 1) ^ kRef < S.size π) ∨
          (¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation S ∧
            PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
              PNP.BoundedDepthFregeAndInterpolation.dagResSystem)))) ∧
    -- Coupling B (Chokepoint 1 ↔ Chokepoint 2B): `ACC⁰ → Depth-2 TC⁰ → Depth-3 TC⁰` simultaneous dual wall
    (((∀ {m : Nat}, 1 ≤ m → ∀ C : PNP.WilliamsACC0Bridge.ACC0Circuit m,
        let b := PNP.WilliamsTC0AndNonUniformBarrier.acc0MaxBoolFanIn C.gates
        let S := PNP.WilliamsTC0AndNonUniformBarrier.acc0MaxModFanIn C.gates
        let d := PNP.WilliamsTC0AndNonUniformBarrier.acc0Depth C.gates
        let B := PNP.WilliamsTC0AndNonUniformBarrier.acc0CompositeBound m b S d
        let Csym := PNP.WilliamsTC0AndNonUniformBarrier.compileACC0Composite m C
        Csym.deg = B.deg ∧ Csym.terms.length ≤ B.len) ∧
      (∀ {D_bound splitK M_bound T_compile : Nat → Nat},
        (∀ n₀ : Nat, ∃ k ≥ n₀, 2 ^ k ≤ 2 ^ splitK k * M_bound k) →
        (PNP.WilliamsTC0AndNonUniformBarrier.FasterThanBruteForceCAPP D_bound
          (PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile) → False))) ∧
      (n ≤ s * PNP.WilliamsTC0AndNonUniformBarrier.floorLog2 (2 * W + 1) →
        2 ^ n ≤ (2 * W + 1) ^ s) ∧
      (∀ {A k : Nat} {invDenom : Nat → Nat}
        (_F : PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A k invDenom)
        (P : PNP.NaturalProofsBarrier.TruthTableProperty),
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P A k))) ∧
    -- Coupling C (Trunk F Descent): `InPPoly satWord → O₂^p` & `MA/1`
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      PNP.ObliviousSymmetricKannan.InPolyO2P PNP.SATCertificate.satWord ∧
      (∀ c k : Nat,
        PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k) ∧
        PNP.ObliviousSymmetricKannan.InPolyO2P_Advice1 (PNP.KannanTheorem.singleKannanLang c k)) ∧
      (∀ k : Nat, ∃ L : PNP.OracleCircuit.Word → Bool,
        PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
        ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k))) := by
  obtain ⟨⟨b1_fi, _⟩, b1_dic, _⟩ := chokepoint2b_chokepoint3_interpolation_prf_dichotomy
  obtain ⟨⟨b2_acc, _, _⟩, ⟨_, b2_state, b2_blk, _, _⟩, ⟨_, b2_prf, _⟩⟩ :=
    chokepoint1_chokepoint2b_acc0_to_depth3_dual_wall n s W
  refine ⟨⟨b1_fi, fun {A k invDenom} F S C => ⟨(b1_dic F S C).1, (b1_dic F S C).2.2⟩⟩,
    ⟨⟨fun {_} hm C => ⟨(b2_acc hm C).1, (b2_acc hm C).2.2.1⟩,
      fun {_ _ _ _} hCross => (b2_blk hCross).2⟩,
     b2_state,
     fun {A k invDenom} F P => b2_prf F P⟩,
    fun h_sat =>
      let hd := satWord_inPPoly_descent_through_o2p_and_ma1 h_sat
      ⟨hd.1.1, hd.1.2.1, hd.2.1⟩⟩

/-- **Strictly `[propext, Quot.sound]` Phase-1 + Phase-2 Constructive Core:**
Unites Phase-1 constructive separations (`C2.T`, `B1a`, `B2.T`, `B4.C`), the choice-free Phase-2
chokepoint highlights (`E8`–`E10`, `G8`–`G10`, `H8`–`H10`), the choice-free `O₂^p` Karp–Lipton
collapse & finite-window dichotomy, choice-free `MA → NP` PRG derandomization, the Chokepoint-1
CAPP/Williams blocker, and the choice-free `DAGRes` interpolation vs. `CryptoCommitmentPair`
and depth-3 `TC⁰` natural-proofs evasion core. -/
theorem phase1_phase2_choice_free_constructive_core :
    -- 1. Phase-1 `[propext, Quot.sound]` core (`C2.T`, `B1a`, `B2.T`, `B4.C`)
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
        ∀ N₀ : Nat,
          let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
          N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    -- 2. Phase-2 `[propext, Quot.sound]` unconditional chokepoint core (`E8`–`H10`)
    ((∀ (n : Nat) (v : List Bool),
        v.length = 2 ^ n →
        PNP.WilliamsPolynomialMethod.fastZetaF2 n
          (PNP.WilliamsPolynomialMethod.fastZetaF2 n v) = v) ∧
      (PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
        ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord) ∧
      (PNP.Depth3TC0AndPRFFrontier.InDepth3TC0
          (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family []) ∧
        ¬ PNP.Depth3TC0AndPRFFrontier.InDepth2PolyWeightTC0
          (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family [])) ∧
      (∀ (m : Nat) (hm : 2 ≤ m),
        (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
            (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm),
          2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
        (∃ π : PNP.DAGResolutionWidthSize.ParityExtendedResProof
            (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm),
          π.size ≤ 2 * m ^ 4 + 1))) ∧
    -- 3. Choice-free `O₂^p` Karp–Lipton collapse, zero-LEM window dichotomy & `MA → NP` PRG derandomization
    ((PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
        PNP.ObliviousSymmetricKannan.InPolyO2P PNP.SATCertificate.satWord ∧
        PNP.SymmetricAlternationKannan.InPolyS2P PNP.SATCertificate.satWord ∧
        ∀ c k : Nat,
          PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k) ∧
          PNP.SymmetricAlternationKannan.InPolyS2P (PNP.KannanTheorem.kannanHardLang c k) ∧
          PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.kannanHardLang c k) ∧
          PNP.SymmetricAlternationKannan.InPolyPi2 (PNP.KannanTheorem.kannanHardLang c k) ∧
          ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k N₀ : Nat,
        let n₀ := PNP.SymmetricAlternationKannan.windowTargetLen c k N₀
        let S₀ := c * (n₀ + 1) ^ k
        let M₀ := PNP.KannanTheorem.synthMaxLen (PNP.KannanTheorem.prefixVarCount S₀) S₀
        (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            PNP.SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
        (PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          N₀ ≤ n₀ ∧
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ (c * (n₀ + 1) ^ k))) ∧
      (PNP.ObliviousSymmetricKannan.InPolyNP PNP.SATCertificate.satWord ∧
        PNP.SanthanamMA1LowerBound.InPolyMA PNP.SATCertificate.satWord ∧
        PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 PNP.SATCertificate.satWord) ∧
      (PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
        ∀ {L : PNP.OracleCircuit.Word → Bool},
          PNP.SanthanamMA1LowerBound.InPolyMA L →
          PNP.ObliviousSymmetricKannan.InPolyNP L)) ∧
    -- 4. Choice-free cross-chokepoint bridges: E10c blocks CAPP, `DAGRes` FI vs `CryptoCommitmentPair`, `G10c`
    ((∀ {D_bound splitK M_bound T_compile : Nat → Nat},
        (∀ n₀ : Nat, ∃ n ≥ n₀, 2 ^ n ≤ 2 ^ splitK n * M_bound n) →
        PNP.WilliamsTC0AndNonUniformBarrier.FasterThanBruteForceCAPP D_bound
          (PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile) → False) ∧
      (PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation
          PNP.BoundedDepthFregeAndInterpolation.dagResSystem 3 1 ∧
        ∀ (S : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
          (C : PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair)
          (cRef kRef : Nat),
          (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
            S.size π ≤ cRef * (n + 1) ^ kRef) →
          ¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation S) ∧
      (∀ A k : Nat,
        PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0
          (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
            PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) A k)) := by
  have h1 := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  obtain ⟨⟨_, hF2, _, _, _, _⟩, ⟨_, hG9a, _, hG10a, _, hG10c, _⟩, ⟨_, _, hH9_lb, hH9_ub, _, _, _, hH10c, _⟩⟩ :=
    phase2_choice_free_unconditional_separations
  refine ⟨h1, ⟨hF2, ⟨hG9a.1, hG9a.2.1⟩, ⟨hG10a.1, hG10a.2.2.1⟩, fun m hm => ⟨hH9_lb m hm, hH9_ub m hm⟩⟩,
    ⟨fun h_sat => ?_, PNP.ObliviousSymmetricKannan.constructive_o2p_finite_window_dichotomy, ?_,
      fun hPRG => prg_derandomizes_ma_to_np hPRG⟩,
    ⟨fun hCross => (symPlus_batch_speedup_blocked_io hCross).2,
      ⟨PNP.BoundedDepthFregeAndInterpolation.dagRes_admits_feasible_interpolation, hH10c.1⟩,
      hG10c.1⟩⟩
  · have hO_sat := (PNP.ObliviousSymmetricKannan.o2p_collapse_under_karp_lipton h_sat).1
    have hS_sat := PNP.ObliviousSymmetricKannan.inPolyO2P_implies_inPolyS2P hO_sat
    refine ⟨hO_sat, hS_sat, fun c k => ?_⟩
    have hO := (PNP.ObliviousSymmetricKannan.o2p_collapse_under_karp_lipton h_sat).2 c k
    have hS := PNP.ObliviousSymmetricKannan.inPolyO2P_implies_inPolyS2P hO
    have ⟨hSig, hPi⟩ := PNP.SymmetricAlternationKannan.inPolyS2P_subset_sigma2_inter_pi2 hS
    exact ⟨hO, hS, hSig, hPi,
      (PNP.ObliviousSymmetricKannan.o2p_kannan_ae_if_satWord_poly c k h_sat).2⟩
  · have hNP := PNP.SanthanamMA1LowerBound.satWord_inPolyNP
    have hMA := inPolyNP_implies_inPolyMA hNP
    exact ⟨hNP, hMA, PNP.SanthanamMA1LowerBound.inPolyMA_implies_inPolyMA_Advice1 hMA⟩

section MasterPanorama

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Phase-1 + Phase-2 Unified Master Panorama (`CAPSTONE-2`):**
Composes `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and Phase-1 unconditional
separations with `phase2_choice_free_unconditional_separations`,
`phase2_quantifier_and_advice_ladder`, and `phase2_cross_chokepoint_couplings`, cleanly bounding
every proved theorem while leaving Phase-3 open targets (`I12` Heyting refuters, `J12` Ultimate
Karp–Lipton `OM`, `K12` parallel `KPᵗ` & semantic `AC⁰[2]`-Frege/`EF` unprovability) explicit. -/
theorem phase1_phase2_grand_chokepoint_panorama (n s W : Nat)
    [Entailment.Consistent Peano] :
    -- 1. Phase-1 Four Barriers & Escape Routes (`L7`: Relativization, Natural Proofs, Tableau, Williams/Kt)
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.OracleCircuit.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : PNP.OracleCircuit.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    -- 2. Phase-1 `seven_way_not_inP_satWord_equivalence` (`SAT ∉ P` ↔ `GST` ↔ unbounded local defects)
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (∀ w N₀ : Nat, ∃ xs : PNP.OracleCircuit.Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) ∧
    -- 3. Phase-2 Choice-Free Separation Core (`E8`–`E10`, `G8`–`G10`, `H8`–`H10`)
    (∀ (n' : Nat) (gs : List PNP.SATCertificate.BGate) (out : Nat)
      (cover : PNP.WilliamsPolynomialMethod.ProjectedBranchCover n' gs.length
        (PNP.EasyWitnessWilliamsBridge.inputTaggedFormula n' gs out)),
      cover.branchBound * 2 ^ cover.effVars < 2 ^ n' →
      PNP.WilliamsPolynomialMethod.evalBranchCover cover.branches =
        PNP.FiniteSearch.sat (PNP.EasyWitnessWilliamsBridge.inputTaggedFormula n' gs out)) ∧
    (PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
      ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord ∧
      PNP.Depth3TC0AndPRFFrontier.InDepth3TC0
        (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family []) ∧
      ¬ PNP.Depth3TC0AndPRFFrontier.InDepth2PolyWeightTC0
        (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family [])) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm),
        2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
      (∃ π : PNP.DAGResolutionWidthSize.ParityExtendedResProof
          (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm),
        π.size ≤ 2 * m ^ 4 + 1)) ∧
    -- 4. Phase-2 Quantifier & Advice Ladder (`Σ₃^p` → `Σ₂^p` → `S₂^p` → `O₂^p` → `MA/1`)
    ((∀ c k : Nat,
        (∃ L, PNP.SymmetricAlternationKannan.InPolyS2P L ∧
          ∀ N₀, ∃ m ≥ N₀, ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L m (c * (m + 1) ^ k)) ∧
        (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
          PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k) ∧
          PNP.ObliviousSymmetricKannan.InPolyO2P_Advice1 (PNP.KannanTheorem.singleKannanLang c k))) ∧
      (∀ k : Nat, ∃ L : PNP.OracleCircuit.Word → Bool,
        PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
        ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k)) ∧
    -- 5. Phase-2 Cross-Chokepoint Couplings (`Chokepoint 2B ↔ 3`, `Chokepoint 1 ↔ 2B`, `Trunk F`)
    ((PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem 3 1 ∧
      ∀ {A k : Nat} {invDenom : Nat → Nat}
        (_F : PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A k invDenom)
        (S : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
        (C : TC0Depth3CommitmentPair),
        (∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P A k)) ∧
        ((∀ cRef kRef : Nat, ∃ m : Nat,
            ∀ π : S.Proof (C.toCryptoCommitmentPair.toDisjointPair.splitCNF m).toCNF,
              cRef * (m + 1) ^ kRef < S.size π) ∨
          (¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation S ∧
            PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
              PNP.BoundedDepthFregeAndInterpolation.dagResSystem))) ∧
      (∀ {D_bound splitK M_bound T_compile : Nat → Nat},
        (∀ n₀ : Nat, ∃ k ≥ n₀, 2 ^ k ≤ 2 ^ splitK k * M_bound k) →
        PNP.WilliamsTC0AndNonUniformBarrier.FasterThanBruteForceCAPP D_bound
          (PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile) → False) ∧
      (n ≤ s * PNP.WilliamsTC0AndNonUniformBarrier.floorLog2 (2 * W + 1) →
        2 ^ n ≤ (2 * W + 1) ^ s)) := by
  have hL7 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  obtain ⟨⟨hE8, _, _, _, _, _⟩, ⟨_, hG9a, _, hG10a, _, _, _⟩, ⟨_, _, hH9_lb, hH9_ub, _, _, _, _, _⟩⟩ :=
    phase2_choice_free_unconditional_separations
  obtain ⟨_, _, ⟨_, _, hS2P_lb, _, _⟩, _, ⟨_, hMA1_lb, _, _, _⟩⟩ := phase2_quantifier_and_advice_ladder
  obtain ⟨hC1, hC2, hC3⟩ := phase2_cross_chokepoint_couplings n s W
  refine ⟨⟨hL7.1.1, hL7.2.1.1, fun p x m T => hL7.2.2.1.1 p x m T, hL7.2.2.2.1⟩, ?_,
    fun n' gs out cover hB => (hE8 n' gs out cover hB).1,
    ⟨hG9a.1, hG9a.2.1, hG10a.1, hG10a.2.2.1⟩,
    fun m hm => ⟨hH9_lb m hm, hH9_ub m hm⟩,
    ⟨fun c k => ⟨hS2P_lb c k, fun h_sat => (hC3 h_sat).2.1 c k⟩,
     hMA1_lb⟩,
    ⟨⟨hC1.1, fun {A k invDenom} F S C => hC1.2 F S C⟩,
     fun {_ _ _ _} hCross => hC2.1.2 hCross, hC2.2.1⟩⟩
  · exact h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans (h7.2.2.2.2.1.trans h7.2.2.2.2.2))))

end MasterPanorama

end PNP.ChokepointFrontierSynthesis

