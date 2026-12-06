/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LeftRightCayleySquareComplexCore
import PNP.TensorCodeRobustTestabilityDELMCore
import PNP.QuantumTannerAndLiftedProductQLDPCCore
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore
import PNP.QuantumNaturalProofsAndNLTSAtlas
import PNP.BSWWidthSizeAndExpanderRes
import PNP.ExpanderSoSLowerBounds
import PNP.BoundaryExpanderKCNFCore
import PNP.GrigorievTseitinFourierCosetCore
import PNP.ResXorLinearAlgebraCore
import PNP.RangeAvoidanceAndResXorAtlas
import PNP.GrandBarrierSynthesis

/-!
# Good Locally Testable Codes, Good `qLDPC` Codes, and `NLTS`: Cross-Trunk Atlas

This atlas connects the three cores on left-right Cayley square complexes, tensor-code testability,
and non-abelian lifted-product / quantum Tanner codes
(`PNP.LeftRightCayleySquareComplexCore`, `PNP.TensorCodeRobustTestabilityDELMCore`,
`PNP.QuantumTannerAndLiftedProductQLDPCCore`) with the live repository trunks on `NLTS`, expander
proof complexity, and `GF(2)` linear algebra.

1. **Bridge 1 (`bridge_square_complex_codes_to_abn_nlts`, Peano-free):** the chain complex
   `∂₁ ∘ ∂₂ = 0` and Total No-Conjugacy on `Cay²(D₃; A, B)`, the concrete locally testable CSS family
   `repPairCSS` discharging `PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS`, the
   non-abelian lifted-product commutation and the `[[12, 2, 3]]` code on `D₃`, the
   `ABN '23` depth bound `abn23_nlts_log_depth_lb` from the live core, and its re-derivation from
   low-energy clustering (`abn23_nlts_from_clustering`), together with the
   `PNP.QuantumNaturalProofsAndNLTSAtlas` packaging of `NLTS` and `CCNN23`.
2. **Bridge 2 (`bridge_expander_hardness_beyond_char_two`, Peano-free):** exponential `DAG`-resolution
   size and linear width on expander `𝔽₂` systems (`PNP.BSWWidthSizeAndExpanderRes`), the linear
   `SoS` degree bound `PNP.ExpanderSoSLowerBounds.explicitExpander_sos_degree_lb`, unsatisfiability
   of the mod-`3` expander system (`PNP.BoundaryExpanderKCNFCore`), and Grigoriev's unsatisfiability
   of odd-charge Tseitin systems over every field of characteristic `≠ 2`
   (`PNP.GrigorievTseitinFourierCosetCore`).
3. **Bridge 3 (`bridge_gf2_collapse_and_open_guards`, Peano-free):** the `GF(2)` collapse of every CSS,
   LTC, and `qLDPC` constraint system by RREF (`css_gf2_linear_collapse`,
   `PNP.ResXorLinearAlgebraCore.rref_sols_length`), the `p`-simulation of `DAG`-resolution by
   `Res(⊕)` and linear-size `Res(⊕)` refutations of certified inconsistent linear systems
   (`PNP.RangeAvoidanceAndResXorAtlas`), and the scope guards: two-sided quantum local
   testability would imply the clustering hypothesis (`lowEnergyClustering_of_twoSided`), but no
   result here assumes the `c³`-quantum-LTC statement `C3QLTCStatement` or the Quantum PCP
   conjecture.
4. **Witnesses, Peano-free Core, and Peano-Isolated Capstone:** `decide_good_ltc_qldpc_witnesses`
   bundles the finite certificates, `good_ltc_qldpc_unconditional_core` packages Bridges 1–3 with no
   arithmetic-consistency hypothesis, and only `bridge_grand_barrier_synthesis` and the unified
   capstone `good_ltc_and_qldpc_nlts_atlas` assume
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Honest Scope Boundary

The square-complex chain complex, tensor-code distance and completeness bounds, lifted-product
commutation, clustering-to-depth argument, and RREF counts are proved in general. The finite
witnesses are small (`D₃`, `[4, 1, 4]`, `[[12, 2, 3]]`). The asymptotic theorems of Dinur et al.,
Panteleev–Kalachev, Leverrier–Zémor, and Dinur–Hsieh–Lin–Vidick (constant rate, distance, locality,
and soundness on expanding square complexes, and linear-time decoding) enter only through explicit
hypotheses (`LocalTensorCode.VertexSound`, `LowEnergyClustering`) and are not reproved. The
`c³`-quantum-LTC conjecture, the Quantum PCP conjecture, and `P vs NP` remain open.

## Literature

- Irit Dinur, Shai Evra, Ron Livne, Alexander Lubotzky, and Shahar Mozes, *STOC '22*,
  `doi:10.1145/3519935.3520024`.
- Pavel Panteleev and Gleb Kalachev, *STOC '22*, `doi:10.1145/3519935.3520017`.
- Anthony Leverrier and Gilles Zémor, *FOCS '22*, `doi:10.1109/FOCS54457.2022.00117`.
- Irit Dinur, Min-Hsiu Hsieh, Ting-Chun Lin, and Thomas Vidick, *STOC '23*,
  `doi:10.1145/3564246.3585101`.
- Anurag Anshu, Nikolas P. Breuckmann, and Chinmay Nirkhe, *STOC '23*, `doi:10.1145/3564246.3585114`.
- Eli Ben-Sasson and Madhu Sudan, `doi:10.1002/rsa.20120`; Paul Valiant, `doi:10.1007/11538462_40`.
-/

set_option autoImplicit false

namespace PNP.GoodLTCAndQLDPCNLTSAtlas

open PNP.ResXorLinearAlgebraCore
open PNP.ABNNLTSAndCCNNTGateLowerBoundCore
open PNP.ParhamRobustInfectiousnessMH1Core
open PNP.LeftRightCayleySquareComplexCore
open PNP.TensorCodeRobustTestabilityDELMCore
open PNP.QuantumTannerAndLiftedProductQLDPCCore

/-! ## Section 1: Bridge 1 — Square-Complex Codes to `ABN '23` `NLTS` -/

/-- **Bridge 1 (`bridge_square_complex_codes_to_abn_nlts`, Peano-free):**
1. `∂₁ ∘ ∂₂ = 0` on every left-right Cayley complex, and Total No-Conjugacy on `Cay²(D₃; A, B)`;
2. the concrete family `repPairCSS n` discharges `LocallyTestableCSS` with `κ = 1` for all `n ≥ 1`,
   while the tensor square of `[4, 1, 4]` is not `κ`-robust for `κ > 6/7`;
3. lifted-product commutation over every finite group and the `[[12, 2, 3]]` code on `D₃`;
4. the live `ABN '23` depth bound and its re-derivation from low-energy clustering. -/
theorem bridge_square_complex_codes_to_abn_nlts :
    -- (1) Square complex: chain complex for every group, `TNC` on `D₃`:
    ((∀ {G : Type} [Group G] [DecidableEq G] (sq : List (G × G × G)),
        bdry1List (bdry2Chain sq) = 0) ∧
      TotalNoConjugacy d3A d3B ∧ ¬ TotalNoConjugacy d3A d3A) ∧
    -- (2) Live discharge of `LocallyTestableCSS` and sharpness of naive robustness:
    ((∀ n : Nat, 0 < n → LocallyTestableCSS (repPairCSS n) 1 n) ∧
      (∀ κ : Rat, 6 / 7 < κ → ¬ IsRobustTensor rep4Check rep4Check κ)) ∧
    -- (3) Non-abelian lifted product: commutation for all groups, and the `D₃` code:
    ((∀ {G : Type} [Group G] [Fintype G] {N : Nat} (e : G ≃ Fin N) (α β : G → Bool)
        (r r' : Fin N), f2Dot (twoBlockHX e α β r) (twoBlockHZ e α β r') = false) ∧
      d3Code.checkWeight = 6 ∧ f2Dim (List.ofFn d3Code.hx) = 5 ∧
      f2Dim (List.ofFn d3Code.hz) = 5) ∧
    -- (4) `ABN '23` depth bound (live core) and its clustering-based re-derivation:
    ((∀ {n D k d r : Nat} (μ : ProbF2 n) (G : LightconeGraph n D k),
        RespectsLightcones μ G → ∀ c₁ c₂ : F2Vec n, d ≤ hammingDist c₁ c₂ → 2 * r < d →
        ∀ S₁ S₂ : Finset (F2Vec n),
          (∀ x ∈ S₁, hammingDist x c₁ ≤ r) → (∀ y ∈ S₂, hammingDist y c₂ ≤ r) →
          4 * probEvent μ S₁ * probEvent μ S₂ * ((d - 2 * r : Nat) : Rat) ^ 2 ≤
            (n : Rat) * ((k ^ (2 * D) : Nat) : Rat)) ∧
      (∀ {n mX mZ D k d r : Nat} {C : CSSCode n mX mZ} {κ η : Rat},
        LowEnergyClustering C κ η →
        (∀ c₁ c₂ : F2Vec n, inKer C.hz c₁ = true → inKer C.hz c₂ = true → c₁ ≠ c₂ →
          d ≤ hammingDist c₁ c₂) →
        2 * r < d → ∀ (μ : ProbF2 n) (G : LightconeGraph n D k), RespectsLightcones μ G →
        ∀ {ε α β : Rat}, 0 < ε → 0 < α → α * ε ≤ η → α * ε * (n : Rat) / κ ≤ (r : Rat) →
        expectF2 μ (fun x => (syndromeWeight C.hz x : Rat) / (mZ : Rat)) ≤ ε →
        ∀ c₁ : F2Vec n, inKer C.hz c₁ = true → 0 ≤ β →
        β ≤ probEvent μ (hammingBall c₁ r) →
        probEvent μ (hammingBall c₁ r) ≤ 1 - 1 / α - β →
        4 * β ^ 2 * ((d - 2 * r : Nat) : Rat) ^ 2 ≤ (n : Rat) * ((k ^ (2 * D) : Nat) : Rat)) ∧
      (∀ {n C k D : Nat}, 0 < C → 1 ≤ k → n ≤ C * k ^ (2 * D) →
        Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1))) :=
  ⟨⟨fun sq => bdry1_bdry2_chain_eq_zero sq, d3_tnc, d3_tnc_fails_for_equal_generators⟩,
   ⟨repPairCSS_locallyTestable, valiant_not_robust⟩,
   ⟨fun e α β r r' => twoBlock_css_ortho e α β r r', d3Code_weight_and_rank.1,
    d3Code_weight_and_rank.2.1, d3Code_weight_and_rank.2.2⟩,
   ⟨fun μ G hL c₁ c₂ hdist hr S₁ S₂ h1 h2 =>
      abn23_nlts_log_depth_lb μ G hL c₁ c₂ hdist hr S₁ S₂ h1 h2,
    fun LEC hdist hr μ G hL _ _ _ hε hα hαη hrad henergy c₁ hc₁ hβ hβ₁ hβ₂ =>
      abn23_nlts_from_clustering LEC hdist hr μ G hL hε hα hαη hrad henergy c₁ hc₁ hβ hβ₁ hβ₂,
    fun hC hk hle => abn23_nlts_linear_dist_log2_depth hC hk hle⟩⟩

/-- **Bridge 1b (`bridge_quantum_natural_proofs_nlts_atlas`, Peano-free):** the live
`PNP.QuantumNaturalProofsAndNLTSAtlas` bridge contrasting `GF(2)` RREF stabilizer collapse with the
`ABN '23` and `CCNN23` lower bounds, specialized to the `CSSCode` kernel count and the `CCNN23`
linear `T`-gate bound used alongside the good codes here. -/
theorem bridge_quantum_natural_proofs_nlts_atlas :
    (∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
      ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz))) ∧
    (∀ {n t : Nat}, 0 < n → ∀ {s2Inv ε : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
      ∀ st : StabilizedStateBloch n,
        (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
        n - t ≤ f2Dim (st.gens.map toSympVec) →
        magicHamiltonianEnergy s2Inv st ≤ ε →
        (1 - 8 * ε) * (n : Rat) ≤ (t : Rat)) :=
  ⟨PNP.QuantumNaturalProofsAndNLTSAtlas.quantum_natural_proofs_and_nlts_unconditional_core.2.2.1.2.2,
   PNP.QuantumNaturalProofsAndNLTSAtlas.quantum_natural_proofs_and_nlts_unconditional_core.2.2.1.2.1⟩

/-! ## Section 2: Bridge 2 — Expander Hardness beyond Characteristic Two -/

/-- **Bridge 2 (`bridge_expander_hardness_beyond_char_two`, Peano-free):**
1. linear width and `2^{Ω(n)}` size for `DAG`-resolution on the expander `𝔽₂` system;
2. the linear `SoS` degree lower bound on every unsatisfiable right-hand side;
3. unsatisfiability of the mod-`3` expander system;
4. Grigoriev: odd-charge Tseitin systems have no solutions over any field with `2 ≠ 0`, whereas in
   `ZMod 2` every element is its own negative (the cancellation behind `∂₁ ∘ ∂₂ = 0` and the CSS
   condition). -/
theorem bridge_expander_hardness_beyond_char_two :
    (∀ {n : Nat}, 1208 ≤ n →
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        2 * ((n / 604) / 2 + 1) ≤ π.width) ∧
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size)) ∧
    (∀ (n : Nat), 2416 ≤ n → ∀ (b : Fin (2 * n) → Bool)
      (π : PNP.SumOfSquaresCoreAndDuality.SoSProof
        (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b)),
      n / 604 - 18 < π.degree ∨ n < 12080) ∧
    (∀ n : Nat, (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n).Unsatisfiable) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (G : PNP.DAGResolutionWidthSize.TseitinGraph)
      (χ : Fin G.numV → Bool), PNP.DAGResolutionWidthSize.totalCharge G χ = true →
      ∀ y : Fin G.numE → F,
        ¬ ∀ f ∈ PNP.GrigorievTseitinFourierCosetCore.tseitinFourierSys F G χ,
          MvPolynomial.eval y f = 0) ∧
    (∀ a : ZMod 2, a + a = 0) :=
  ⟨fun hn => PNP.BSWWidthSizeAndExpanderRes.expanderMod2CNF_dagRes_lower_bound hn,
   fun n hn b π => PNP.ExpanderSoSLowerBounds.explicitExpander_sos_degree_lb n hn b π,
   PNP.BoundaryExpanderKCNFCore.expanderMod3CNF_unsat,
   fun _ _ h2 G χ hodd y => PNP.GrigorievTseitinFourierCosetCore.tseitinFourierSys_unsat h2 G χ hodd y,
   PNP.GrigorievTseitinFourierCosetCore.zmod2_add_self⟩

/-! ## Section 3: Bridge 3 — `GF(2)` Collapse and Open-Problem Guards -/

/-- **Bridge 3 (`bridge_gf2_collapse_and_open_guards`, Peano-free):**
1. every CSS (hence every LTC and `qLDPC`) constraint system collapses to RREF linear algebra: exact
   kernel sizes, coset structure of syndromes, and `≤ (m + n)³` elimination cost;
2. RREF solution counts, soundness of `Res(⊕)`, `p`-simulation of `DAG`-resolution by `Res(⊕)`, and
   linear-size `Res(⊕)` refutations of certified inconsistent `𝔽₂` unit systems;
3. scope guard: two-sided quantum local testability implies the clustering hypothesis used in
   Bridge 1, so the route is compatible with, but does not assume, `C3QLTCStatement`. -/
theorem bridge_gf2_collapse_and_open_guards :
    (∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
      ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz)) ∧
      ((allF2Vecs n).filter (inKer C.hx)).length = 2 ^ (n - f2Dim (List.ofFn C.hx)) ∧
      (∀ x y : F2Vec n, inKer C.hz x = true → inKer C.hz y = true →
        inKer C.hz (f2Add x y) = true) ∧
      (∀ x y : F2Vec n, (∀ j, f2Dot (C.hz j) x = f2Dot (C.hz j) y) →
        inKer C.hz (f2Add x y) = true) ∧
      gaussianEliminationOps mZ n ≤ (mZ + n) ^ 3) ∧
    ((∀ {n : Nat} {B : List (Fin n × LinLit n)}, IsRREF B →
        ((allF2Vecs n).filter (fun a => B.all fun pr => pr.2.eval a)).length =
          2 ^ (n - B.length)) ∧
      (∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n}, DAGResXorProof cnf →
        cnf.Unsatisfiable) ∧
      PNP.BussFregePHP.PSimulates dagResXorSystem
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem ∧
      (∀ {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n)
          (ls : List (PNP.PigeonholeTreeResolution.Lit n)), (∀ l ∈ ls, [l] ∈ cnf) →
        isLinTautCert (ls.map fun l => (litToLinLit l).neg)
          (ls.map fun l => (litToLinLit l).neg) = true →
        ∃ π : DAGResXorProof cnf, π.size ≤ 2 * ls.length + 1)) ∧
    (∀ {n mX mZ : Nat} {C : CSSCode n mX mZ} {κ : Rat}, TwoSidedLocallyTestable C κ →
      ∀ η : Rat, LowEnergyClustering C κ η) :=
  ⟨fun C => css_gf2_linear_collapse C,
   ⟨PNP.RangeAvoidanceAndResXorAtlas.bridge_resxor_linear_algebra_core.2.2.1,
    PNP.RangeAvoidanceAndResXorAtlas.bridge_resxor_linear_algebra_core.2.2.2.2.1,
    PNP.RangeAvoidanceAndResXorAtlas.bridge_resxor_linear_algebra_core.2.2.2.2.2,
    PNP.RangeAvoidanceAndResXorAtlas.range_avoidance_and_resxor_three_sharpness_contrasts.2.1.2.2.2⟩,
   fun Q η => lowEnergyClustering_of_twoSided Q η⟩

/-! ## Section 4: Finite Witnesses, Peano-Free Core, and Peano-Isolated Capstone -/

/-- **Finite Witnesses (`decide_good_ltc_qldpc_witnesses`):** non-commutativity of `D₃`, `36`
generating triples spanning `9` geometric squares, the `[4, 1, 4]` tensor non-robustness counts
(`rowDist = colDist = 3`, distance `7` to `J`), and the `[[12, 2, 3]]` code's weight, ranks, and
explicit weight-`3` logical operators. -/
theorem decide_good_ltc_qldpc_witnesses :
    (DihedralGroup.r 1 : D3) * DihedralGroup.sr 0 ≠ DihedralGroup.sr 0 * DihedralGroup.r 1 ∧
    d3Triples.length = 36 ∧
    (rowDist rep4Check valiantMat = 3 ∧ colDist rep4Check valiantMat = 3 ∧
      matDist valiantMat (fun _ _ => true) = 7) ∧
    (d3Code.checkWeight = 6 ∧ f2Dim (List.ofFn d3Code.hx) = 5 ∧
      f2Dim (List.ofFn d3Code.hz) = 5) ∧
    (f2Weight d3LogicalX = 3 ∧ f2Weight d3LogicalZ = 3) :=
  ⟨d3_nonabelian, d3_geometric_square_count.1,
   ⟨valiant_row_col_dist.1, valiant_row_col_dist.2, valiant_tensor_dist_eq.2.2⟩,
   d3Code_weight_and_rank,
   ⟨d3Code_explicit_logicals.2.1, d3Code_explicit_logicals.2.2.2⟩⟩

/-- **Peano-Free Unconditional Core (`good_ltc_qldpc_unconditional_core`):** Bridges 1–3 and the
finite witnesses, with no arithmetic-consistency hypothesis. -/
theorem good_ltc_qldpc_unconditional_core :
    (∀ n : Nat, 0 < n → LocallyTestableCSS (repPairCSS n) 1 n) ∧
    (∀ κ : Rat, 6 / 7 < κ → ¬ IsRobustTensor rep4Check rep4Check κ) ∧
    (∀ {G : Type} [Group G] [Fintype G] {N : Nat} (e : G ≃ Fin N) (α β : G → Bool)
      (r r' : Fin N), f2Dot (twoBlockHX e α β r) (twoBlockHZ e α β r') = false) ∧
    (∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
      ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz))) ∧
    (∀ n : Nat, (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n).Unsatisfiable) ∧
    (∀ {n mX mZ : Nat} {C : CSSCode n mX mZ} {κ : Rat}, TwoSidedLocallyTestable C κ →
      ∀ η : Rat, LowEnergyClustering C κ η) :=
  ⟨bridge_square_complex_codes_to_abn_nlts.2.1.1,
   bridge_square_complex_codes_to_abn_nlts.2.1.2,
   bridge_square_complex_codes_to_abn_nlts.2.2.1.1,
   bridge_quantum_natural_proofs_nlts_atlas.1,
   bridge_expander_hardness_beyond_char_two.2.2.1,
   bridge_gf2_collapse_and_open_guards.2.2⟩

/-- **Bridge 4 (`bridge_grand_barrier_synthesis`, Peano-isolated):** connects the good-code
results to `PNP.GrandBarrierSynthesis` through the live `PNP.QuantumNaturalProofsAndNLTSAtlas`
barrier bridge, isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this
bridge and the final capstone. -/
theorem bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (d3Code.checkWeight = 6 ∧ f2Dim (List.ofFn steaneCode.hz) = 3) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
       (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨d3Code_weight_and_rank.1, steaneCode_concrete_witness.1⟩,
   PNP.QuantumNaturalProofsAndNLTSAtlas.bridge_grand_barrier_synthesis.2⟩

/-- **Unified Capstone (`good_ltc_and_qldpc_nlts_atlas`):** the Peano-free core together with the
grand-barrier bridge; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` appears only
here and in `bridge_grand_barrier_synthesis`.

**Scope boundary:** the asymptotic good-code theorems enter only through explicit hypotheses; the
`c³`-quantum-LTC conjecture, the Quantum PCP conjecture, and `P vs NP` remain open. -/
theorem good_ltc_and_qldpc_nlts_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ n : Nat, 0 < n → LocallyTestableCSS (repPairCSS n) 1 n) ∧
      (∀ κ : Rat, 6 / 7 < κ → ¬ IsRobustTensor rep4Check rep4Check κ) ∧
      (∀ {G : Type} [Group G] [Fintype G] {N : Nat} (e : G ≃ Fin N) (α β : G → Bool)
        (r r' : Fin N), f2Dot (twoBlockHX e α β r) (twoBlockHZ e α β r') = false) ∧
      (∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
        ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz))) ∧
      (∀ n : Nat, (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n).Unsatisfiable) ∧
      (∀ {n mX mZ : Nat} {C : CSSCode n mX mZ} {κ : Rat}, TwoSidedLocallyTestable C κ →
        ∀ η : Rat, LowEnergyClustering C κ η)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
       (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨good_ltc_qldpc_unconditional_core, bridge_grand_barrier_synthesis.2⟩

end PNP.GoodLTCAndQLDPCNLTSAtlas
