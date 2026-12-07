/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AntiHadamardMatrixAndHastad94WeightLB
import PNP.AlonVuAndPodolskiiPTFWeightLB
import PNP.Podolskii13ImprovedPTFWeightLB
import PNP.GoldmannKarpinskiAndTorusDualityCore
import PNP.GHRWeightBoundMurogaCore
import PNP.WeightedVsMajorityThresholdGHR92Atlas
import PNP.BS94ComplexModPolyCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Threshold Weights, `PTF_d` Weights, and Torus Polynomials Atlas

This atlas connects four new cores with five existing modules:

- `PNP.AntiHadamardMatrixAndHastad94WeightLB` (Håstad '94 `2^{Ω(n log n)}` linear threshold weights),
- `PNP.AlonVuAndPodolskiiPTFWeightLB` and `PNP.Podolskii13ImprovedPTFWeightLB` (Alon–Vu '97 and
  Podolskii '09/'13 degree-`d` polynomial threshold weights),
- `PNP.GoldmannKarpinskiAndTorusDualityCore` (Goldmann–Karpinski '98 residue layer, BHLR '19 torus
  polynomials, and the scoped Krishan–Vishwanathan duality),

with `PNP.GHRWeightBoundMurogaCore`, `PNP.WeightedVsMajorityThresholdGHR92Atlas`,
`PNP.BS94ComplexModPolyCore`, `PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis`:

1. **Bridge 1 (depth-1 weights are `2^{Θ(n log n)}`):** Muroga's upper bound
   `ltfMaxWeight ≤ 2^{murogaBitBound n}` meets Håstad's lower bound `2^{hastadWeightExp k}` on
   `2 · 2^k` inputs, which strictly exceeds the `2^{n-1}` comparison bound for `k ≥ 5`.
2. **Bridge 2 (depth 2 removes large weights):** every `LT_1` language lies in `\widehat{LT}_2`,
   comparison has an explicit `2 n² + 1`-gate depth-2 circuit of weight `≤ 96 n + 2`, and the
   Goldmann–Karpinski residue indicator and CRT recovery make the small-weight layer explicit.
3. **Bridge 3 (high degree does not remove large weights):** Podolskii's `GT` bound, the `n^{Ω(n^d)}`
   bound via `hastadMat`, the improved `2^{Ω(2^{2n/5})}` bound, and its degree-padded form.
4. **Bridge 4 (modular and torus representations):** Barrington–Straubing weak `MOD_m`
   representations are exactly torus representations at distance `0`; `AND_n` needs degree `n`
   both as a weak `MOD_p` representation and as a sharp torus approximation; the Razborov–Rudich
   barrier and two choice-free unconditional separations are recorded alongside.
5. **Bridge 5 (four-barrier synthesis):** the only place where
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` appears, together with the grand
   capstone `threshold_weights_torus_grand_capstone`.

## Scope Notes
- Bridges 1–4 and `threshold_weights_torus_unconditional_atlas` assume no consistency hypothesis.
- The torus-polynomial results do not resolve whether `MAJ ∉ ACC⁰`; that question remains open.

## Attribution & References
- Johan Håstad, *SIAM J. Discrete Math.* 7(3):484–492, 1994, `doi:10.1137/S0895480192235878`.
- Noga Alon & Van H. Vu, *J. Combin. Theory Ser. A* 79(1):133–160, 1997,
  `doi:10.1006/jcta.1997.2780`.
- Vladimir V. Podolskii, *Problems Inform. Transmission* 45(1):46–53, 2009,
  `doi:10.1134/S0032946009010062`.
- Vladimir V. Podolskii, *LMCS* 9(2:13):1–17, 2013, `doi:10.2168/LMCS-9(2:13)2013`
  (`arXiv:1204.2652`).
- Mikael Goldmann & Marek Karpinski, *SIAM J. Comput.* 27(5):1238–1255, 1998,
  `doi:10.1137/S0097539794274519`.
- Abhishek Bhrushundi, Kaave Hosseini, Shachar Lovett & Sankeerth Rao, `arXiv:1804.08176`.
- Krishan & Vishwanathan, torus polynomial duality, `arXiv:2607.12346` (symmetric gap only).
- Formalization prior art credited in `PNP.AntiHadamardMatrixAndHastad94WeightLB`:
  `https://github.com/cslib-community/cslib-frontier` (`WeightedThreshold/{KaneWilliamsB,SmallWeights}.lean`)
  and `https://github.com/open-goat/pequalnp-proofs` (`WeightBound.lean`).
-/

namespace PNP.ThresholdWeightsAndTorusAtlas

open PNP.ThresholdAndNaturalProofsFrontier (LTFGate)
open PNP.GHRWeightBoundMurogaCore (BoolVec RealLTF ltfMaxWeight murogaBitBound comparisonFn
  IntThreshCircuit InLT1 InHatLTd InUnweightedMajDepth)
open PNP.AntiHadamardMatrixAndHastad94WeightLB (hastadWeightExp)
open PNP.AlonVuAndPodolskiiPTFWeightLB (IsZeroOneMat PolyExpr IsPTF IsBitVec podolskiiGTFn
  podolskii09Fn ordGT)
open PNP.Podolskii13ImprovedPTFWeightLB (IsPmOneVec padXorFn podolskii13Fn)
open PNP.GoldmannKarpinskiAndTorusDualityCore
open PNP.CompositeModulusPolynomialCore (ZModMLPoly andFin)
open PNP.ModularBoundedArith (MultilinearPoly)
open PNP.BS94ComplexModPolyCore (WeakModPolyRep)

/-! ## Section 1: Unconditional Bridges -/

/-- **Bridge 1 (`PNP.GHRWeightBoundMurogaCore` × Håstad '94 × Alon–Vu '97):** linear threshold
weights are `2^{Θ(n log n)}`: Muroga's upper bound, Håstad's matching lower bound, the weaker
comparison bound, the strict improvement of Håstad's bound over comparison for `k ≥ 5`, and
Alon–Vu's asymmetric `{0, 1}` determinant and inverse-entry upper bounds. -/
theorem bridge_muroga_hastad_depth1_weights :
    (∀ (n : Nat) (g : RealLTF n), ∃ g' : LTFGate n,
      ltfMaxWeight g' ≤ 2 ^ murogaBitBound n ∧ ∀ x : BoolVec n, g'.eval x = g.eval x) ∧
    (∀ k : Nat, 2 ≤ k → ∃ gStar : RealLTF (2 * 2 ^ k),
      ∀ g : LTFGate (2 * 2 ^ k), (∀ z : BoolVec (2 * 2 ^ k), g.eval z = gStar.eval z) →
        2 ^ hastadWeightExp k ≤ ltfMaxWeight g) ∧
    (∀ n : Nat, 1 ≤ n → ∀ g : LTFGate (2 * n), (∀ z : BoolVec (2 * n), g.eval z = comparisonFn n z) →
      2 ^ (n - 1) ≤ ltfMaxWeight g) ∧
    (∀ k : Nat, 5 ≤ k → 2 ^ (2 ^ k - 1) < 2 ^ hastadWeightExp k) ∧
    (∀ {n : Nat} {M : Matrix (Fin n) (Fin n) ℤ}, IsZeroOneMat M →
      (2 ^ n * M.det.natAbs) ^ 2 ≤ (n + 1) ^ (n + 1)) :=
  ⟨fun _ g => PNP.GHRWeightBoundMurogaCore.muroga_weight_bound_two_pow g,
    fun _ hk => PNP.AntiHadamardMatrixAndHastad94WeightLB.hastad94_ltf_weight_lb hk,
    fun _ hn g hg => (PNP.GHRWeightBoundMurogaCore.comparison_ltf_weight_ge g hg).2.1 hn,
    fun _ hk => PNP.AntiHadamardMatrixAndHastad94WeightLB.hastad94_beats_comparison hk,
    fun hM => PNP.AlonVuAndPodolskiiPTFWeightLB.alonVu_01_det_sq_le hM⟩

/-- **Bridge 2 (`PNP.WeightedVsMajorityThresholdGHR92Atlas` × Goldmann–Karpinski '98):** depth two
removes large weights: `LT_1 ⊆ \widehat{LT}_2`, an explicit small-weight depth-2 comparison circuit,
the residue indicator as `2 (n + 1)` small-weight gates, and CRT recovery from distinct primes. -/
theorem bridge_ghr92_gk98_depth2_collapse :
    (∀ L, InLT1 L → InHatLTd 1 L ∧ InUnweightedMajDepth 1 L) ∧
    (∀ n : Nat, 1 ≤ n → ∃ C : IntThreshCircuit (2 * n) 1,
      C.size = 2 * n * n + 1 ∧ C.maxWeight ≤ 96 * n + 2 ∧ ∀ x, C.eval x = comparisonFn n x) ∧
    (∀ {n m r : Nat}, r < m → ∀ (w : Fin n → Nat) (x : Fin n → Bool),
      modResidueIndicatorSum m r w x = if residueSum m w x % m = r then 1 else 0) ∧
    (∀ {T : Nat} (ps : Fin T → Nat), Function.Injective ps → (∀ t, (ps t).Prime) →
      ∀ {a b : ℤ}, (∀ t, a ≡ b [ZMOD (ps t : ℤ)]) → |a - b| < ∏ t, (ps t : ℤ) → a = b) :=
  ⟨PNP.WeightedVsMajorityThresholdGHR92Atlas.weighted_vs_majority_threshold_ghr92_atlas.depth2_collapse_theorems.2.1,
    PNP.WeightedVsMajorityThresholdGHR92Atlas.weighted_vs_majority_threshold_ghr92_atlas.comparison_depth2_witness.1,
    fun hr w x => modResidueIndicatorSum_eq hr w x,
    fun ps hinj hp _ _ hcong hlt => crt_unique_of_distinct_primes ps hinj hp hcong hlt⟩

/-- **Bridge 3 (Podolskii '09/'13 `PTF_d` weights):** large degree does not remove large weights:
the `GT` bound, the `n^{Ω(n^d)}` bound via `hastadMat`, the improved `2^{Ω(2^{2n/5})}` bound, and the
same bound after XOR degree padding by `c` bits. -/
theorem bridge_podolskii_ptf_high_degree_weights :
    (∀ (ks : List Nat), (∀ k ∈ ks, 2 ≤ k ∧ k % 2 = 0) → ∀ (kd : Nat), 2 ≤ kd →
      ∀ {p : PolyExpr (2 * (ks ++ [kd]).sum)}, IsPTF (ks.length + 1) IsBitVec (podolskiiGTFn ks kd) p →
        (2 : ℤ) ^ ((kd - 2) * ks.prod) ≤ (2 : ℤ) ^ (ks.length + 1) * p.weight) ∧
    (∀ (d r : Nat), 1 ≤ d → 6 ≤ r →
      ∀ {p : PolyExpr (2 * (List.replicate (d - 1) (2 ^ r) ++ [2 ^ r + 1]).sum)},
        IsPTF d IsBitVec (podolskii09Fn (List.replicate (d - 1) (2 ^ r)) r) p →
        ((2 ^ r : ℤ)) ^ (2 ^ (r - 2) * (2 ^ r) ^ (d - 1)) ≤ (2 : ℤ) ^ d * p.weight) ∧
    (∀ (d : Nat), 1 ≤ d → ∀ {p : PolyExpr ((List.replicate (d - 1) 5).sum + 2 * 3)},
      IsPTF d IsPmOneVec (podolskii13Fn (List.replicate (d - 1) 5) 3) p →
        (2 : ℤ) ^ (2 ^ (2 * (d - 1))) ≤ (10 : ℤ) ^ d * p.weight) ∧
    (∀ (d₀ c : Nat), 1 ≤ d₀ → ∀ {p : PolyExpr (((List.replicate (d₀ - 1) 5).sum + 2 * 3) + c)},
      IsPTF (d₀ + c) IsPmOneVec (padXorFn (podolskii13Fn (List.replicate (d₀ - 1) 5) 3) c) p →
        (2 : ℤ) ^ (2 ^ (2 * (d₀ - 1))) ≤ (10 : ℤ) ^ d₀ * (2 : ℤ) ^ c * p.weight) :=
  ⟨fun ks hks kd hkd _ hp => PNP.AlonVuAndPodolskiiPTFWeightLB.podolskii13_gt_weight_lb ks hks kd hkd hp,
    fun d r hd hr _ hp => PNP.AlonVuAndPodolskiiPTFWeightLB.podolskii09_n_pow_d_cor d r hd hr hp,
    fun d hd _ hp => PNP.Podolskii13ImprovedPTFWeightLB.podolskii13_exp_2n5_cor d hd hp,
    fun d₀ c hd _ hp => PNP.Podolskii13ImprovedPTFWeightLB.podolskii13_high_deg_cor d₀ c hd hp⟩

/-- **Bridge 4 (`PNP.BS94ComplexModPolyCore`, `PNP.NaturalProofsBarrier`, and the choice-free part of
`PNP.GrandBarrierSynthesis`):** weak `MOD_m` representations are exactly distance-`0` torus
representations; `AND_n` needs degree `n` as a weak `MOD_p` representation and as a torus
approximation with error below `2^{-(n+1)}`, and degree `n` suffices exactly; the Razborov–Rudich
barrier and two unconditional constructive separations hold without consistency assumptions. -/
theorem bridge_bs94_torus_and_barriers :
    (∀ {m n : Nat}, 1 ≤ m → ∀ (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n),
      WeakModPolyRep m n f P ↔ ∀ x, f x = false ↔ torusDist (((P.evalBool x).val : ℝ) / m) = 0) ∧
    (∀ (p : Nat) [Fact p.Prime] (n : Nat) (P : ZModMLPoly p n),
      WeakModPolyRep p n (andFin n) P → P.degree = n) ∧
    (∀ {n d : Nat} {ε : ℝ}, ε < 1 / 2 ^ (n + 1) → ∀ {P : MultilinearPoly ℝ n},
      TorusApprox d ε (andFin n) P → n ≤ d) ∧
    (∀ n : Nat, TorusApprox n 0 (andFin n) (andHalfPoly n)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun hm f P => (PNP.BS94ComplexModPolyCore.weakModPolyRep_iff_complexExpModRep hm f P).trans
      (complexExpModRep_iff_torusDist_zero hm f P),
    fun _ _ n P hP => (PNP.BS94ComplexModPolyCore.bs94_prime_mod_or_and_degree_lb n).2.2.2 P hP,
    fun hε _ hP => kv_and_full_deg_sharpness hε hP,
    kv_and_exact_deg_n,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 2: Concrete Finite Witnesses (`decide`) -/

/-- Håstad's exponent at `k = 5` is `45`, beating the comparison exponent `2^5 - 1 = 31`. -/
theorem witness_hastad_exp_k5 :
    hastadWeightExp 5 = 45 ∧ 2 ^ (2 ^ 5 - 1) < 2 ^ hastadWeightExp 5 := by
  decide

/-- Residue indicator for weights `(1, 2, 4)` modulo `3` with residue `2`. -/
theorem witness_residue_indicator_mod3 :
    modResidueIndicatorSum 3 2 ![1, 2, 4] ![true, false, true] = 1 ∧
      modResidueIndicatorSum 3 2 ![1, 2, 4] ![true, true, false] = 0 := by
  decide

/-- Beigel–Tarui at `k = 3`, `m = 2`: `A_3(2) = 32` and `1 - A_3(3) = -512`, both divisible by
`2^3`. -/
theorem witness_beigelTarui_k3 :
    beigelTaruiEval 3 2 = 32 ∧ 1 - beigelTaruiEval 3 3 = -512 := by
  decide

/-- Binomial null-space identity at `d = 1`: `∑_{w ≤ 2} (-1)^w C(2, w) w^j = 0` for `j ∈ {0, 1}`. -/
theorem witness_sym_binom_d1 :
    ∀ j : Fin 2, ∑ w ∈ Finset.range 3, (-1 : ℤ) ^ w * (Nat.choose 2 w : ℤ) * (w : ℤ) ^ j.val = 0 := by
  decide

/-- Unconditional atlas: Bridges 1–4 together with the concrete witnesses, with no consistency
assumption. -/
theorem threshold_weights_torus_unconditional_atlas :
    -- Depth-1 weights are `2^{Θ(n log n)}` and beat comparison for `k ≥ 5`:
    ((∀ k : Nat, 2 ≤ k → ∃ gStar : RealLTF (2 * 2 ^ k),
        ∀ g : LTFGate (2 * 2 ^ k), (∀ z : BoolVec (2 * 2 ^ k), g.eval z = gStar.eval z) →
          2 ^ hastadWeightExp k ≤ ltfMaxWeight g) ∧
      (∀ k : Nat, 5 ≤ k → 2 ^ (2 ^ k - 1) < 2 ^ hastadWeightExp k)) ∧
    -- Depth 2 removes large weights:
    (∀ L, InLT1 L → InHatLTd 1 L ∧ InUnweightedMajDepth 1 L) ∧
    -- High degree does not:
    (∀ (d : Nat), 1 ≤ d → ∀ {p : PolyExpr ((List.replicate (d - 1) 5).sum + 2 * 3)},
      IsPTF d IsPmOneVec (podolskii13Fn (List.replicate (d - 1) 5) 3) p →
        (2 : ℤ) ^ (2 ^ (2 * (d - 1))) ≤ (10 : ℤ) ^ d * p.weight) ∧
    -- Torus sharpness for `AND_n` and the symmetric counting bound for `MAJ`:
    ((∀ {n d : Nat} {ε : ℝ}, ε < 1 / 2 ^ (n + 1) → ∀ {P : MultilinearPoly ℝ n},
        TorusApprox d ε (andFin n) P → n ≤ d) ∧
      (∀ {n d : Nat} {ε : ℝ} {P : Polynomial ℝ}, SymTorusApprox (2 * n + 1) d ε (majSym n) P →
        16 * (n + 1) * ε ≤ 1 → 2 ^ (n + 1) ≤ (4 * (d + 1) * (n + 1) ^ d + 1) ^ (d + 1))) ∧
    -- Concrete witnesses:
    (hastadWeightExp 5 = 45 ∧ ordGT true 4 = [0, 1, 2, 3] ∧
      modResidueIndicatorSum 3 2 ![1, 2, 4] ![true, false, true] = 1 ∧
      beigelTaruiEval 3 2 = 32 ∧ mobiusAndDual 3 1 ![true, true, true] = 1) :=
  ⟨⟨bridge_muroga_hastad_depth1_weights.2.1, bridge_muroga_hastad_depth1_weights.2.2.2.1⟩,
    bridge_ghr92_gk98_depth2_collapse.1,
    bridge_podolskii_ptf_high_degree_weights.2.2.1,
    ⟨bridge_bs94_torus_and_barriers.2.2.1, fun hP hε => bhlr_sym_maj_to_all_sym_lb hP hε⟩,
    ⟨witness_hastad_exp_k5.1, PNP.Podolskii13ImprovedPTFWeightLB.ordGT_k4_witness.1,
      witness_residue_indicator_mod3.1, witness_beigelTarui_k3.1,
      kv_mobius_and3_dual_witness.1⟩⟩

/-! ## Section 3: Consistency-Conditional Bridge and Grand Capstone -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** the four-barrier synthesis, the only place (with the
grand capstone) where Peano consistency is assumed. -/
theorem bridge_grand_barrier_threshold_weights
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) :=
  ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩

/-- **Grand capstone:** the unconditional atlas together with Bridge 5. -/
theorem threshold_weights_torus_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ k : Nat, 5 ≤ k → 2 ^ (2 ^ k - 1) < 2 ^ hastadWeightExp k) ∧
      (∀ L, InLT1 L → InHatLTd 1 L ∧ InUnweightedMajDepth 1 L) ∧
      (∀ n : Nat, TorusApprox n 0 (andFin n) (andHalfPoly n))) ∧
    PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) :=
  ⟨⟨threshold_weights_torus_unconditional_atlas.1.2, threshold_weights_torus_unconditional_atlas.2.1,
      bridge_bs94_torus_and_barriers.2.2.2.1⟩,
    bridge_grand_barrier_threshold_weights.1⟩

end PNP.ThresholdWeightsAndTorusAtlas
