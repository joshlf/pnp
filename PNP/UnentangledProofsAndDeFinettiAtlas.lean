/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProductStateSwapTestQMA2Core
import PNP.HarrowMontanaroQMA2EquivTheorem
import PNP.BrandaoHarrowLocalDeFinettiCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.ExpanderSoSLowerBounds
import PNP.QuantumKikuchiPauliNCSosCore
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Unified Atlas: Unentangled Proofs `QMA(k) = QMA(2)`, `ABDFS '09`, & Brandão–Harrow `1`-Way LOCC de Finetti

This atlas module unifies the three core modules of the unentangled-proofs / quantum de Finetti
cluster (`ProductStateSwapTestQMA2Core`, `HarrowMontanaroQMA2EquivTheorem`, and
`BrandaoHarrowLocalDeFinettiCore`) with existing verified `PNP` barrier and entropy modules:

1. **Unconditional Unentangled-Proofs & Quantum de Finetti Synthesis (`Section 1`):**
   - Packages Harrow–Montanaro (*J. ACM* '13, `doi:10.1145/2432622.2432625`) pure-state product
     testing `1 - (11 / 512) (1 - ω(|ψ⟩))`, the mixed-separable `5/8 < 1` trap,
     `QMA(poly(n)) = QMA(2)` + strong exponential `(1 - 2^{-p}, 2^{-p})` amplification,
     `ABDFS '09` (*Theory of Computing* '09, `doi:10.4086/toc.2009.v005a001`) `3-SAT ∈ QMA_{O(√n log n)}(2)`
     reduction + `Ω(2^n)` no-exact-disentangler obstruction (keeping unrelativized `QMA(2) = QMA` **OPEN**),
     and Brandão–Harrow (*Commun. Math. Phys.* '17, `doi:10.1007/s00220-017-2880-3`;
     *Commun. Math. Phys.* '16, `doi:10.1007/s00220-016-2575-1`) `1`-way LOCC `O(√(m log d / k))`
     vs. `CKMR` `O(√(m d^2 / k))` dimension separation and `O(log n)`-`SoS` `QP` simulation.
   - Integrates unconditional `PNP` anchors from `QuantumPinskerSDPEntropyCore`,
     `ExpanderSoSLowerBounds`, `QuantumKikuchiPauliNCSosCore`, `ABNNLTSAndCCNNTGateLowerBoundCore`,
     and `NaturalProofsBarrier` (`razborov_rudich_natural_proofs_barrier`,
     `firstHardTable_useful_yet_anti_large`).
2. **Concrete Executable `decide` & Rational Witnesses (`Section 2`):**
   - Aggregates exact `Int` kernel `decide` and `ℚ` arithmetic witnesses across Modules 1–3 and live
     `QuantumPinskerSDPEntropyCore.decide_witness_qubit_state_and_pinsker` with zero Peano hypothesis.
3. **Final Peano-Conditional Grand-Barrier Capstone (`Section 3`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone theorem `unentangled_proofs_definetti_and_grand_barrier_capstone`, bridging the
     unconditional quantum unentangled-proof / `SoS` / stabilizer / Pinsker synthesis with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`.
-/

set_option autoImplicit false

namespace PNP.UnentangledProofsAndDeFinettiAtlas

open PNP.ProductStateSwapTestQMA2Core
open PNP.HarrowMontanaroQMA2EquivTheorem
open PNP.BrandaoHarrowLocalDeFinettiCore
open PNP.QuantumPinskerSDPEntropyCore
open PNP.ExpanderSoSLowerBounds
open PNP.QuantumKikuchiPauliNCSosCore
open PNP.ABNNLTSAndCCNNTGateLowerBoundCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.ResXorLinearAlgebraCore (allF2Vecs f2Dim)
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

attribute [-instance] PNP.TreeCPDensityCore.instDecEqFinFun

/-! ## Section 1: Unconditional Unentangled-Proofs, de Finetti, & Existing Module Bridges -/

/-- **Unconditional Unentangled-Proofs & Quantum de Finetti Atlas Synthesis:**
Combines all four pillars unconditionally (`0` Peano consistency assumptions):
1. Harrow–Montanaro pure-state product test soundness (`11/512`), mixed-separable `5/8 < 1` trap,
   and `QMA(poly(n)) = QMA(2)` strong amplification.
2. `ABDFS '09` `Ω(2^n)` antisymmetric overlap ceiling (`≤ 1/2`) and finite-dimensional
   no-exact-disentangler impossibility (with unrelativized `QMA(2) = QMA` kept open).
3. Brandão–Harrow `1`-way LOCC `O(√(m log d / k))` vs. `CKMR` `O(√(m d^2 / k))` separation at
   `m = 2, k = 64, d ∈ {8, 16, 64}`, `O(log n)`-`SoS` `QP` scaling, sparse `GF(2)` expander
   `2^{Ω(n)}` `SoS` lower bound (`ExpanderSoSLowerBounds`), and Pauli `ncSoS` soundness
   (`QuantumKikuchiPauliNCSosCore`).
4. Live `QuantumPinskerSDPEntropyCore`, `ABNNLTSAndCCNNTGateLowerBoundCore` stabilizer/magic
   sharpness, and `NaturalProofsBarrier` Razborov–Rudich barrier. -/
theorem unentangled_proofs_and_definetti_unconditional_synthesis :
    -- (1) HM '13 Pure-State Product Test Soundness + Mixed-Separable 5/8 Trap + Strong QMA(2) Amp:
    ((∀ {m d : Nat}, 1 ≤ m → 1 ≤ d → ∀ {ψ : PureState m d}, IsUnitState ψ →
        productTestAcceptPure ψ ≤ 1 - (11 / 512 : ℝ) * (1 - prodOverlap ψ)) ∧
      (let pMix := ratProdTestEval2 basisPairs2 mixedSeparableHalf00Half11DM
       let tMix := ratTrace2 basisPairs2 mixedSeparableHalf00Half11DM
       tMix = 1 ∧ pMix = 5 / 8 ∧ pMix < 1) ∧
      (∀ {k d : Nat}, 1 ≤ k → 1 ≤ d →
        ∀ {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ}, IsQuantumEffect M →
        ∀ {c s g : ℝ}, 0 ≤ s → 0 < g → g ≤ 1 → g ≤ c - s → c ≤ 1 → BestProdAccept M ≤ s →
        ∀ p : Nat, 1 ≤ p → ∃ (R : Nat), 1 ≤ R ∧
          R ≤ Nat.ceil (32 * ((9 + 2 * (p : ℝ)) * Real.log 2) / g ^ 2) + 1 ∧
          ∃ V_amp : Matrix ((Fin (187 * p) → (Fin (R * k) → Fin d)) ×
                            (Fin (187 * p) → (Fin (R * k) → Fin d)))
                           ((Fin (187 * p) → (Fin (R * k) → Fin d)) ×
                            (Fin (187 * p) → (Fin (R * k) → Fin d))) ℂ,
            IsQuantumEffect V_amp ∧
            (∀ {v}, IsUnitProdTuple v → c ≤ effectExpect M (mkProdState v) →
              ∃ Ψ, IsUnitState Ψ ∧ 1 - (1 / 2 : ℝ) ^ p ≤ effectExpect V_amp (prodVec Ψ Ψ)) ∧
            (∀ (ρA ρB : DensityMat (Fin (187 * p) → (Fin (R * k) → Fin d))),
              ((V_amp * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace).re ≤ (1 / 2 : ℝ) ^ p))) ∧
    -- (2) ABDFS '09 Ω(2^n) Antisymmetric Obstruction & No-Exact-Disentangler Impossibility:
    ((∀ (n N : Nat), (Fin N ↪ Fin (2 ^ n)) → N ≤ 2 ^ n) ∧
      (∀ {d : Nat} {v : Fin d × Fin d → ℂ}, IsUnitState v →
        (∀ i j, v (j, i) = -v (i, j)) →
        ∀ {u w : Fin d → ℂ}, IsUnitState u → IsUnitState w → stateOverlap (prodVec u w) v ≤ 1 / 2) ∧
      (∀ {D d r : Nat} (_hd : 2 ≤ d) (E : Fin r → Matrix (Fin d × Fin d) (Fin D) ℂ),
        ∑ i : Fin r, Matrix.conjTranspose (E i) * E i = 1 →
        (∀ ψ, IsUnitState ψ → ∃ (K : Nat) (lam : Fin K → ℝ) (u w : Fin K → (Fin d → ℂ)),
          (∀ k, 0 ≤ lam k) ∧
          ∀ p q, (∑ i, Matrix.mulVec (E i) ψ p * starRingEnd ℂ (Matrix.mulVec (E i) ψ q)) =
            ∑ k, (lam k : ℂ) * (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q))) →
        (∀ α, IsUnitState α → ∃ φ, IsUnitState φ ∧
          ∑ i, stateOverlap (prodVec α α) (Matrix.mulVec (E i) φ) = 1) → False)) ∧
    -- (3) BH '17 1-LOCC vs CKMR Guard + Mutual Info Pinsker + SoS/ncSoS Contrast:
    (((1 < ckmrBound 2 8 64 ∧ bhLOCCBound 2 8 64 < (51 / 100 : ℝ)) ∧
        (1 < ckmrBound 2 16 64 ∧ bhLOCCBound 2 16 64 < (51 / 100 : ℝ)) ∧
        (1 < ckmrBound 2 64 64 ∧ bhLOCCBound 2 64 64 < (51 / 100 : ℝ))) ∧
      (∀ {m d k outCard : Nat}, 1 ≤ k → 1 ≤ d → ∀ (P : LOCCChainProfile m d k outCard),
        ∃ r : Fin k, P.stepMI r ≤ (m : ℝ) * Real.log (d : ℝ) / (k : ℝ) ∧
          (∑ x : Fin outCard, (P.stepPrior r).val x *
            l1Dist
              { val := (P.stepChannel r).prob x
                nonneg := (P.stepChannel r).nonneg x
                sum_one := (P.stepChannel r).row_sum_one x }
              (pushforwardDist (P.stepChannel r) (P.stepPrior r))) ≤ bhLOCCBound m d k) ∧
      (∀ {n_q d_q : Nat} {H_q : PauliAlg n_q} {lam_q : ℚ},
        PauliNCSosCert n_q d_q H_q lam_q → ∀ L_q : PauliPseudoExpectation n_q d_q, L_q.eval H_q ≤ lam_q) ∧
      (∃ C_lb : Nat, 1 ≤ C_lb ∧ ∀ (N : Nat), C_lb ≤ N → ∀ rhs : Fin (2 * N) → Bool,
        (∀ x : Fin N → Bool, f2MatVec (explicitExpanderMat N) x ≠ rhs) →
        (f2LinearSystemCNF (explicitExpanderMat N) rhs).Unsatisfiable ∧
        ∀ π' : SoSProof (f2LinearSystemCNF (explicitExpanderMat N) rhs),
          2 ^ (N / C_lb) ≤ π'.monomialSize)) ∧
    -- (4) Live Quantum Pinsker + Stabilizer/Magic Sharpness + Razborov-Rudich Barrier:
    ((∀ {d : Nat} (E : RMat d) {ρ σ : SpectralState d}, QuantumAbsCont ρ σ →
        (matInner E (matSub ρ.toMatrix σ.toMatrix)) ^ 2 ≤
          2 * matFrobSq E * quantumRelEntropy ρ σ) ∧
      ((∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
          ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz))) ∧
        (∀ {n : Nat}, 0 < n → ∀ {s2Inv : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
          ∀ (st : StabilizedStateBloch n),
            (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
            n ≤ f2Dim (st.gens.map toSympVec) → (1 / 8 : Rat) ≤ magicHamiltonianEnergy s2Inv st)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) := by
  refine ⟨⟨harrow_montanaro_pure_product_test_soundness,
      ⟨mixed_separable_product_test_trap.2.2.2.1,
       mixed_separable_product_test_trap.2.2.2.2.1,
       mixed_separable_product_test_trap.2.2.2.2.2⟩,
      qma_poly_eq_qma2_equivalence⟩,
    ⟨fun n N inj => (abdfs_antisymmetric_pigeonhole_and_qubit_lb n N inj).1,
      antisym_separable_overlap_le_half,
      fun hd E hTP hSep hReach => abdfs_no_exact_disentangler_finite_dim hd E hTP hSep hReach⟩,
    ⟨bh_1locc_vs_ckmr_dimension_separation,
      fun hk hd P => brandao_harrow_1locc_de_finetti_bound hk hd P,
      fun cert L_q => pauliNCSos_sound cert L_q, ?_⟩,
    ⟨quantum_pinsker_effect_bound,
      stabilizer_rref_collapse_vs_ccnn_magic_lb,
      fun F hF P => razborov_rudich_natural_proofs_barrier F hF P⟩⟩
  obtain ⟨C_lb, hC1, hC⟩ := expander_sos_exp_monomial_size_lb
  refine ⟨C_lb, hC1, fun N hN rhs hunsat => ?_⟩
  obtain ⟨hu, hpi⟩ := hC N hN rhs hunsat
  exact ⟨hu, fun π' => (hpi π').1⟩

/-- Unconditional ABDFS '09 sublinear `3-SAT → QMA(2)` parameter reduction bridge and
`ABN '23` `NLTS` + `CCNN23` `T`-gate lower bound pairing. -/
theorem abdfs_qma2_and_nlts_magic_pairing (P : ABDFS3SATSublinearParams)
    {M : Matrix (Fin P.numUnentangledProofs → Fin P.registerDim)
                (Fin P.numUnentangledProofs → Fin P.registerDim) ℂ}
    (hM : IsQuantumEffect M) {c s : ℝ} (hs0 : 0 ≤ s)
    (hgap : P.soundnessGap ≤ c - s) (hc1 : c ≤ 1) (hbest : BestProdAccept M ≤ s)
    {n C D k t : Nat} (hn : 0 < n) (hC : 0 < C) (hk : 1 ≤ k)
    (hdepth_scale : n ≤ C * k ^ (2 * D))
    {s2Inv : Rat} (hs20 : 0 ≤ s2Inv) (hs34 : s2Inv ≤ 3 / 4)
    (st : StabilizedStateBloch n)
    (hnonneg : ∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i))
    (hdim : n - t ≤ f2Dim (st.gens.map toSympVec))
    (hlow : magicHamiltonianEnergy s2Inv st ≤ 1 / 16) :
    IsQuantumEffect (hmTwoMerlinOp (1 - (11 / 512 : ℝ) * P.soundnessGap) M) ∧
    IsSeparableOp (hmTwoMerlinOp (1 - (11 / 512 : ℝ) * P.soundnessGap) M) ∧
    P.twoMerlinTotalQubits = 2 * (P.numUnentangledProofs * Nat.log2 P.registerDim) ∧
    (Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1) ∧ (n : Rat) / 2 ≤ (t : Rat) ∧ 0 < t) := by
  have hab := abdfs_3sat_sublinear_qma2_reduction P hM hs0 hgap hc1 hbest
  have habn := abn_ccnn23_simultaneous_log_depth_and_linear_t hn hC hk hdepth_scale
    hs20 hs34 st hnonneg hdim hlow
  exact ⟨hab.1, hab.2.1, hab.2.2.1, habn⟩

/-! ## Section 2: Unified Kernel `decide` Witness Atlas (Unconditional) -/

/-- **Unified `decide` & Rational Witness Atlas (`unentangled_atlas_concrete_decide_witnesses`):**
Combines concrete finite-dimensional `decide`-checked (`Int`) and exact `ℚ` witnesses across the `Π_{Prod}`
mixed-separable `5/8` trap (`m=2, d∈{2,3}`), `HM '13` `11/1024` & `187`-step amplification arithmetic,
Brandão–Harrow `CKMR` vs. `BH_LOCC` (`d ∈ {8, 16, 64}`) separation, and
`QuantumPinskerSDPEntropyCore.decide_witness_qubit_state_and_pinsker`. -/
theorem unentangled_atlas_concrete_decide_witnesses :
    (intProdTestEval2 basisPairs2 intProd00_2 = 16 ∧
      intTrace2 basisPairs2 intMixedSep_2 = 2 ∧
      intProdTestEval2 basisPairs2 intMixedSep_2 = 10 ∧
      intProdTestEval2 basisPairs2 intMixedSep_2 < 16) ∧
    (ratTrace2 basisPairs2 mixedSeparableHalf00Half11DM = 1 ∧
      ratProdTestEval2 basisPairs2 mixedSeparableHalf00Half11DM = 5 / 8) ∧
    ((11 / 512 : ℚ) * (1 / 2) = 11 / 1024 ∧
      1 - (11 / 1024 : ℚ) + (11 / 1024 : ℚ) * (1 / 4) + (11 / 1024 : ℚ) * (1 / 4) = 2037 / 2048 ∧
      (2 : ℚ) ≤ 1 + 187 * (11 / 2037)) ∧
    ((1 < ratCkmrSq 2 8 64 ∧ ratBhLoccSqUpper 2 3 64 < (51 / 100 : ℚ) ^ 2) ∧
      (1 < ratCkmrSq 2 16 64 ∧ ratBhLoccSqUpper 2 4 64 < (51 / 100 : ℚ) ^ 2) ∧
      (1 < ratCkmrSq 2 64 64 ∧ ratBhLoccSqUpper 2 6 64 < (51 / 100 : ℚ) ^ 2)) ∧
    (intDensityA4 0 1 = intDensityA4 1 0 ∧
      intDensityA4 0 0 + intDensityA4 1 1 = 4 ∧
      intDensityA4 0 0 * intDensityA4 1 1 - intDensityA4 0 1 * intDensityA4 1 0 = 2) := by
  obtain ⟨h1_prod, _, _, _, _, _, _, _, h1_tr, h1_eq, h1_lt⟩ := product_test_concrete_decide_witnesses
  obtain ⟨_, _, _, h2_tr, h2_eq, _⟩ := mixed_separable_product_test_trap
  have h3 := hm_abdfs_concrete_decide_witnesses
  have h4 := bh_vs_ckmr_concrete_decide_witnesses
  have h5 := decide_witness_qubit_state_and_pinsker
  refine ⟨⟨h1_prod, h1_tr, h1_eq, h1_lt⟩,
    ⟨h2_tr, h2_eq⟩,
    ⟨h3.1, h3.2.1, h3.2.2.1⟩,
    ⟨h4.1, h4.2.1, h4.2.2.1⟩,
    ⟨h5.1, h5.2.1, h5.2.2.1⟩⟩

/-! ## Section 3: Final Peano-Conditional Grand-Barrier Capstone (Strictly Isolated) -/

/-- **Grand-Barrier Capstone (`unentangled_proofs_definetti_and_grand_barrier_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
final theorem, linking the unconditional unentangled-proofs / quantum de Finetti / `SoS` /
Pinsker / `NLTS`+magic atlas (`unentangled_proofs_and_definetti_unconditional_synthesis`) with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger` (Gödel II non-collapse). -/
theorem unentangled_proofs_definetti_and_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {m d : Nat}, 1 ≤ m → 1 ≤ d → ∀ {ψ : PureState m d}, IsUnitState ψ →
        productTestAcceptPure ψ ≤ 1 - (11 / 512 : ℝ) * (1 - prodOverlap ψ)) ∧
      (1 < ckmrBound 2 64 64 ∧ bhLOCCBound 2 64 64 < (51 / 100 : ℝ)) ∧
      (∃ C_lb : Nat, 1 ≤ C_lb ∧ ∀ (N : Nat), C_lb ≤ N → ∀ rhs : Fin (2 * N) → Bool,
        (∀ x : Fin N → Bool, f2MatVec (explicitExpanderMat N) x ≠ rhs) →
        (f2LinearSystemCNF (explicitExpanderMat N) rhs).Unsatisfiable ∧
        ∀ π' : SoSProof (f2LinearSystemCNF (explicitExpanderMat N) rhs),
          2 ^ (N / C_lb) ≤ π'.monomialSize)) ∧
    ((∀ K : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedNonCollapsePiSentence)) ∧
    (¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) := by
  have hU := unentangled_proofs_and_definetti_unconditional_synthesis
  have hPA := pa_cannot_prove_no_contradiction_trigger
  have hGB := four_barrier_and_escape_route_synthesis
  exact ⟨⟨hU.1.1, hU.2.2.1.1.2.2, hU.2.2.1.2.2.2⟩,
    ⟨hPA.1, hPA.2.1, hPA.2.2.1, hPA.2.2.2.1⟩,
    ⟨hGB.1.1.2.1, hGB.1.1.2.2.1, hGB.1.1.2.2.2.1, hGB.1.1.2.2.2.2.1⟩⟩

end PNP.UnentangledProofsAndDeFinettiAtlas
