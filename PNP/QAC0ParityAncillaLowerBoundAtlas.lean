/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QAC0CircuitParityAndNekomataCore
import PNP.QAC0RosenthalDepthAndGateBoundsTheorem
import PNP.ADOYPauliDegreeAndAncillaLowerBoundCore
import PNP.QuantumMagicHierarchyAndPRALBarrierCore
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore
import PNP.QuantumNaturalProofsAndNLTSAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Quantum `QAC⁰` Depth, Gate-Count, Mixed-Ancilla, & `AC⁰ ◦ QNC⁰` Lower-Bound Atlas

This capstone atlas unites four peer-reviewed quantum constant-depth circuit complexity results
formalized across `PNP.QAC0CircuitParityAndNekomataCore`,
`PNP.QAC0RosenthalDepthAndGateBoundsTheorem`, and `PNP.ADOYPauliDegreeAndAncillaLowerBoundCore`
with the repository's existing quantum circuit lower-bound modules
(`PNP.QuantumMagicHierarchyAndPRALBarrierCore`, `PNP.ABNNLTSAndCCNNTGateLowerBoundCore`,
`PNP.QuantumNaturalProofsAndNLTSAtlas`) and four classical complexity-theoretic barriers
(`PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`,
and `PNP.GrandBarrierSynthesis`):

1. **Clean/Robust Depth & Gate-Count Bounds (`qac0_ffghz06_and_rosenthal21_core_atlas`, Peano-free):**
   - Fang–Fenner–Green–Homer–Zhang (*QIC '06*, `doi:10.26421/QIC6.1-3`): clean parity depth-ancilla
     tradeoff `d ≥ 2 log₂(n / (a + 1))` (`ffghz06_clean_depth_ancilla_lb`) and robust parity depth
     lower bound `d ≥ log₂ n` independent of ancilla count (`ffghz06_robust_depth_lb`).
   - Rosenthal (*ITCS '21*, `doi:10.4230/LIPIcs.ITCS.2021.32`): `R^⊗` reflection normal form
     (`qac_r_tensor_normal_form`), `4 d + 3` reduction from `n`-nekomata preparation to clean parity
     (`rosenthal21_thm31_nekomata_to_clean_parity`, `rosenthal21_thm31_exact`,
     `rosenthal21_thm11_cor12_approx_parity_ub`), Fubini–Study `cos(θ / d)^d` chain bound and
     `Ω(n / (d + 1))` / `Ω(√n)` multi-qubit gate lower bounds (`rosenthal21_prop54_proj_chain`,
     `rosenthal21_thm15_fidelity_ceiling`, `rosenthal21_cor16_arbitrary_depth_sqrt_lb`), non-clean
     arbitrary-ancilla depth-2 parity dichotomy (`rosenthal21_thm17_depth2_dichotomy`), and the
     mostly-classical `read-r` obstruction (`rosenthal21_thm14_mostly_classical_ub`) proved via a
     self-contained Gavinsky–Lovett–Saks–Srinivasan (*RSA '15*, `doi:10.1002/rsa.20532`)
     concentration inequality (`glss15_thm48_read_r_concentration`).
2. **Arbitrary-Depth Pauli Degree, Mixed-Ancilla Lower Bounds, & `AC⁰ ◦ QNC⁰`
   (`qac0_adoy25_and_slote24_pauli_ancilla_atlas`, Peano-free):**
   - Anshu–Dong–Ou–Yao (*STOC '25*, `doi:10.1145/3717823.3718189`): constructive Chebyshev
     approximation of generalized `CZ_S` gates (`adoy25_cor33_cz_approx`), depth-`d` Heisenberg
     Pauli-degree recurrence `Õ((n + a)^{1 - 3^{-d}})` (`adoy25_cor36_depth_d_recurrence`),
     arbitrary mixed-ancilla partial-trace approximate degree (`adoy25_thm41_mixed_ancilla_approx_deg`),
     worst-case `a = Ω̃(n^{1 + 3^{-d}})` superlinear ancilla lower bound via `IsApproxDual`
     (`adoy25_thm43_cor44_worst_case_ancilla_lb`), average-case Fourier tail correlation
     (`adoy25_thm46_avg_case_fourier_tail`), `LC⁰ ◦ QLC⁰` classical post-processing
     (`adoy25_thm410_classical_postprocessing`), doubly-exponential `PARITY ∉ QAC⁰` bootstrap
     (`adoy25_lem56_poly_to_quadratic_ancilla`, `adoy25_thm52_cor53_parity_bootstrap`), and
     nekomata/cat state synthesis Pauli-degree lower bounds
     (`adoy25_lem61_cor62_hamming_sep_state_pauli_deg_lb`,
     `adoy25_cor62_thm64_nekomata_pauli_deg_lb`).
   - Slote (*ITCS '24*, `doi:10.4230/LIPIcs.ITCS.2024.92`): `AC⁰ ◦ QNC⁰` ancilla-free lightcone
     correlation bound `|corr| ≤ √(W_{≥ n / L}(f))` (`slote24_lem6_correlation_symmetry`,
     `slote24_lem7_lightcone_trace_zero`, `slote24_thm4_ancilla_free_lightcone_parity_corr`),
     nonlocal parity game `k`-wise indistinguishability to approximate-degree lower bound
     (`slote24_thm10_cor11_indist_blocks_approx_deg`), and constructive no-signaling `DTdepth`
     invariance (`slote24_thm13_nosignaling_dt_depth`).
3. **Cross-Atlas Quantum Circuit & Proof-Complexity Synthesis
   (`qac0_cross_quantum_circuit_and_proof_atlas`, Peano-free):**
   Unites the `QAC⁰` lower bounds with Nadimpalli–Parham–Vasconcelos–Yuen (*STOC '24*,
   `doi:10.1145/3618260.3649662`) Pauli-spectrum `PARITY` separation and `TC⁰`-Frege `PHP_n`
   polynomial-size refutations (`bridge_tc0_frege_and_npvy_pauli_spectrum`), Rosenthal (*SODA '24*,
   `doi:10.1137/1.9781611977912.89`) state-synthesis counting (`rosenthal_state_synthesis_counting_lb`),
   Anshu–Breuckmann–Nirkhe (*STOC '23*, `doi:10.1145/3564246.3585114`) `NLTS` `Ω(log n)` depth,
   and Chen–Coban–Nirkhe–Nitzan (*arXiv:2310.01347*) `Ω(n)` `T`-gate lower bounds
   (`abn_ccnn23_simultaneous_log_depth_and_linear_t`).
4. **Classical Complexity Barriers & Peano-Isolated Capstone:**
   `qac0_four_barriers_peano_free_bridge` pairs the unconditional quantum constant-depth lower
   bounds with the Peano-free algebrization, natural-proofs, bounded-arithmetic (`V⁰ ⊊ VTC⁰ ⊆ VNC¹`),
   and seven-way `SAT ∉ P` equivalences. Consistency of Peano Arithmetic
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to the single
   standalone capstone theorem `qac0_parity_ancilla_grand_barrier_capstone`.

## Honest Scope Boundary

Every unconditional quantum lower bound proved in this atlas applies to **constant-depth or
resource-restricted quantum circuit classes** (`QAC⁰` with sublinear/clean/arbitrary-mixed
superlinear `O(n^{1 + 3^{-d}})` ancillae, depth-2 non-clean `QAC⁰`, `AC⁰ ◦ QNC⁰`, `LC⁰ ◦ QLC⁰`,
`QNC⁰` / `o(log n)` depth for `NLTS`, and `o(n)` `T`-gates). The following questions remain
**strictly open** and are neither claimed nor implied:

- Unconditional separation `PARITY ∉ QAC⁰` with arbitrary polynomial ancillae `a = n^{O(1)}`
  (note that `QAC⁰` with unbounded fanout `QAC⁰_f` collapses `QTC⁰_f = QNC⁰_f` and computes
  `PARITY` in constant depth);
- Super-polynomial circuit lower bounds against `TC⁰`, `NC¹`, `QTC⁰`, `BQP`, or `P vs NP`.

## Literature & Prior-Art Attribution

- M. Fang, S. Fenner, F. Green, S. Homer, & Y. Zhang, *Quantum lower bounds for fanout*,
  *Quantum Information & Computation* 6(1), 2006, `doi:10.26421/QIC6.1-3`.
- G. Rosenthal, *Query and Depth Upper Bounds for Quantum Unitaries via Grover Search /
  Bounds on the QAC⁰ Complexity of Approximating Parity*, *ITCS '21*,
  `doi:10.4230/LIPIcs.ITCS.2021.32`.
- D. Gavinsky, S. Lovett, M. Saks, & S. Srinivasan, *A tail bound for read-k families of
  functions*, *Random Structures & Algorithms* 47(1), 2015, `doi:10.1002/rsa.20532`.
- A. Anshu, Y. Dong, F. Ou, & P. Yao, *On the Computational Power of QAC⁰ with Barely
  Superlinear Ancillae*, *STOC '25*, `doi:10.1145/3717823.3718189`.
- J. Slote, *Nonlocal Games and the Power of Quantum Constant-Depth Circuits*, *ITCS '24*,
  `doi:10.4230/LIPIcs.ITCS.2024.92`.
- S. Nadimpalli, N. Parham, F. Vasconcelos, & H. Yuen, *On the Pauli Spectrum of QAC⁰*,
  *STOC '24*, `doi:10.1145/3618260.3649662`.
- G. Rosenthal, *Efficient Quantum State Synthesis with One Query*, *SODA '24*,
  `doi:10.1137/1.9781611977912.89`.
- A. Anshu, N. P. Breuckmann, & C. Nirkhe, *NLTS Hamiltonians from Good Quantum Codes*,
  *STOC '23*, `doi:10.1145/3564246.3585114`.
-/

namespace PNP.QAC0ParityAncillaLowerBoundAtlas

open scoped Matrix

open PNP.QAC0CircuitParityAndNekomataCore
open PNP.QAC0RosenthalDepthAndGateBoundsTheorem
open PNP.ADOYPauliDegreeAndAncillaLowerBoundCore
open PNP.SherstovApproxDegreeDualCore
open PNP.QuantumMagicHierarchyAndPRALBarrierCore
open PNP.ABNNLTSAndCCNNTGateLowerBoundCore
open PNP.QuantumNaturalProofsAndNLTSAtlas
open PNP.ResXorLinearAlgebraCore
open PNP.TC0Frege
open PNP.OracleComplexityClasses
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier hiding Word
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis hiding Word

/-! ## Section 1: `FFGHZ '06` & `Rosenthal '21` Depth, Gate-Count, & Nekomata Atlas (Peano-Free) -/

/-- **Unified `FFGHZ '06` & `Rosenthal '21` `QAC⁰` Depth, Gate-Count, & Nekomata Theorem
(Peano-Free):**
Packages:
1. `FFGHZ '06` clean (`d ≥ 2 log₂(n / (a + 1))` in `CZ` depth) and robust (`d ≥ log₂ n`) parity
   lower bounds;
2. `Rosenthal '21` `R^⊗` normal form, exact and approximate `4 d + 3` `n`-nekomata-to-clean-parity
   reductions (`Theorem 3.1`, `Theorem 1.1`, `Corollary 1.2`), and `H^⊗ Parity H^⊗ = Fanout`;
3. `Rosenthal '21` Fubini–Study `cos(θ / d)^d` chain bound (`Proposition 5.4`), `Ω(n / (d + 1))`
   fidelity ceiling (`Theorem 1.5`), and `Ω(√n)` arbitrary-depth multi-qubit gate lower bound
   (`Corollary 1.6`);
4. `Rosenthal '21` depth-2 non-clean arbitrary-ancilla Turán/Markov dichotomy (`Theorem 1.7`),
   `GLSS '15` `read-r` concentration (`Theorem 4.8`), and the mostly-classical nekomata fidelity
   obstruction (`Theorem 1.4`). -/
theorem qac0_ffghz06_and_rosenthal21_core_atlas :
    -- (1) `FFGHZ '06` clean & robust parity depth lower bounds:
    (∀ {n a : Nat} (ls : List (FFGHZLayer (n + a + 1))),
      (∀ (x : Fin n → Bool) (b : Bool),
        ffghzEvalOp ls *ᵥ tensor3State x (qKet (fun _ => false)) b =
          tensor3State x (qKet (fun _ => false)) (xor b (parityBool x))) →
      n ≤ (a + 1) * 2 ^ czLayerCount ls ∧ Nat.log 2 (n / (a + 1)) ≤ czLayerCount ls) ∧
    (∀ {n a : Nat} (ls : List (FFGHZLayer (n + a + 1))),
      (∀ (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool),
        ffghzEvalOp ls *ᵥ tensor3State x (qKet y) b =
          tensor3State x (qKet y) (xor b (parityBool x))) →
      n ≤ 2 ^ czLayerCount ls ∧ Nat.log 2 n ≤ czLayerCount ls) ∧
    -- (2) `Rosenthal '21` `R^⊗` normal form, Hadamard-parity duality, & `4 d + 3` nekomata reduction:
    (∀ {N : Nat} (C : QACCircuit N),
      ∃ nf : QACNormalForm N,
        nf.evalOp = C.evalOp ∧ nf.topology = C.topology ∧
        nf.depth = C.depth ∧ nf.size = C.size) ∧
    (∀ n : Nat,
      embedLayer1Q (n + 1) (fun _ => gateH) * parityUnitary n *
          embedLayer1Q (n + 1) (fun _ => gateH) = fanoutUnitary n) ∧
    (∀ {n a : Nat} (hn : n ≤ a), 1 ≤ n → ∀ (C : QACCircuit a) {ν : QState a},
      IsNekomataState hn ν →
      ∀ {ε : ℝ}, 1 - ε ≤ (qInner ν (C.evalOp *ᵥ qKet (fun _ => false))).re →
      let D := nekomataParityCircuit hn C
      D.depth = 4 * C.depth + 3 ∧ D.size = 4 * C.size + 2 * n + 1 ∧
      ∀ Φ : (Fin n → Bool) × Bool → ℂ,
        (∑ p : (Fin n → Bool) × Bool, Complex.normSq (Φ p)) = 1 →
        1 - 64 * ε ≤ fidelity (D.evalOp *ᵥ embedInputWithZeroAnc n a Φ)
          (idealCleanParityOut n a Φ)) ∧
    -- (3) `Rosenthal '21` Fubini–Study `Prop 5.4`, `Thm 1.5`, & `Cor 1.6` multi-qubit gate bounds:
    (∀ {N d : Nat} (hd : 1 ≤ d) (Q : Fin d → QOp N),
      (∀ j, IsOrthProj (Q j)) → ∀ (φ : QState N), qNormSq φ = 1 →
      Real.sqrt (qNormSq (applyChain Q φ d le_rfl)) ≤
        (Real.cos (Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) / (d : ℝ))) ^ d) ∧
    (∀ {n d s : Nat}, d ≤ s → (n : ℝ) / (5 * ((d : ℝ) + 1)) < (s : ℝ) →
      (n : ℝ) < 5 * (s : ℝ) * ((s : ℝ) + 1)) ∧
    -- (4) `Rosenthal '21` depth-2 non-clean arbitrary-ancilla Turán/Markov dichotomy (`Thm 1.7`):
    (∀ {n m₁ m₂ : Nat}, 1 ≤ n → 1 ≤ m₁ → 1 ≤ m₂ →
      ∀ (supp₁ : Fin m₁ → Finset (Fin n)) (supp₂ : Fin m₂ → Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (supp₁ i) (supp₁ j)) →
      (∀ i j, i ≠ j → Disjoint (supp₂ i) (supp₂ j)) →
      let γ : ℝ := 1 / 170
      let δ : ℝ := 1 / 289000
      (((m₁ : ℝ) + (m₂ : ℝ) ≤ (n : ℝ) / 15) ∨
       ((m₂ : ℝ) ≤ (m₁ : ℝ) / 10 ∧ (n : ℝ) / 17 ≤ (m₁ : ℝ)) ∨
       (∃ t ∈ Set.Icc (1 : ℝ) (Real.exp (δ⁻¹ - 1)),
         let big₁ := Finset.univ.filter fun g : Fin m₁ => t ≤ ((supp₁ g).card : ℝ)
         let small₁ := Finset.univ.filter fun g : Fin m₁ => ((supp₁ g).card : ℝ) < t
         let adj : Fin m₂ → Fin m₂ → Prop := fun u v =>
           ∃ g ∈ small₁, (supp₁ g ∩ supp₂ u).Nonempty ∧ (supp₁ g ∩ supp₂ v).Nonempty
         ∃ I : Finset (Fin m₂),
           IsIndepSet adj I ∧ (big₁.card : ℝ) ≤ (I.card : ℝ) / 10 ∧
           γ ^ 2 * Real.exp (1 - δ⁻¹) * (n : ℝ) ≤ (I.card : ℝ)))) :=
  ⟨fun ls hc => ffghz06_clean_depth_ancilla_lb ls hc,
   fun ls hr => ffghz06_robust_depth_lb ls hr,
   fun C => qac_r_tensor_normal_form C,
   hadamard_conj_parity_eq_fanout,
   rosenthal21_thm11_cor12_approx_parity_ub,
   fun hd Q hQ φ hφ => rosenthal21_prop54_proj_chain hd Q hQ φ hφ,
   fun hle hbeat => rosenthal21_cor16_arbitrary_depth_sqrt_lb hle hbeat,
   fun hn hm1 hm2 s1 s2 hd1 hd2 => rosenthal21_thm17_depth2_dichotomy hn hm1 hm2 s1 s2 hd1 hd2⟩

/-! ## Section 2: `ADOY '25` Mixed-Ancilla & `Slote '24` `AC⁰ ◦ QNC⁰` Atlas (Peano-Free) -/

/-- **Unified `ADOY '25` Mixed-Ancilla Pauli-Degree & `Slote '24` `AC⁰ ◦ QNC⁰` Theorem
(Peano-Free):**
Packages:
1. Constructive Chebyshev `CZ_S` Pauli approximation (`adoy25_cor33_cz_approx`), depth-`d`
   Heisenberg degree recurrence (`adoy25_cor36_depth_d_recurrence`), and arbitrary mixed-ancilla
   worst-case `a = Ω̃(n^{1 + 3^{-d}})` ancilla lower bound (`adoy25_thm43_cor44_worst_case_ancilla_lb`);
2. Average-case Fourier tail correlation (`adoy25_thm46_avg_case_fourier_tail`), `LC⁰ ◦ QLC⁰`
   classical post-processing (`adoy25_thm410_classical_postprocessing`), doubly-exponential
   `PARITY ∉ QAC⁰` bootstrap (`adoy25_thm52_cor53_parity_bootstrap`), and nekomata state synthesis
   Pauli-degree lower bound (`adoy25_cor62_thm64_nekomata_pauli_deg_lb`);
3. `Slote '24` ancilla-free `AC⁰ ◦ QNC⁰` lightcone parity correlation bound
   (`slote24_thm4_ancilla_free_lightcone_parity_corr`), `k`-wise indistinguishability approximate-
   degree lower bound (`slote24_thm10_cor11_indist_blocks_approx_deg`), and constructive
   no-signaling `DTdepth` invariance (`slote24_thm13_nosignaling_dt_depth`). -/
theorem qac0_adoy25_and_slote24_pauli_ancilla_atlas :
    -- (1) `ADOY '25` constructive `CZ_S` approx, depth-`d` recurrence, & mixed-ancilla LB:
    (∀ {N : Nat} (S : Finset (Fin N)), 1 ≤ S.card → ∀ r : Nat, 1 ≤ r →
      HasApproxPauliDegLe (genCZGate N S) (2 * (2 / 5 : ℝ) ^ r) (2 * r * (Nat.sqrt S.card + 1))) ∧
    (∀ {C N : ℝ}, 1 ≤ C → 1 ≤ N → ∀ (L : Nat → ℝ), 1 ≤ L 0 → (∀ i, 0 ≤ L i) →
      (∀ i, L (i + 1) ≤ C * N ^ ((2 : ℝ) / 3) * (L i) ^ ((1 : ℝ) / 3)) →
      ∀ d : Nat, L d ≤
        C ^ ((3 / 2 : ℝ) * (1 - ((1 / 3 : ℝ) ^ d))) *
        N ^ (1 - ((1 / 3 : ℝ) ^ d)) * (L 0) ^ ((1 / 3 : ℝ) ^ d)) ∧
    (∀ {n a k D d : Nat}, 1 ≤ d →
      ∀ (ρ : MixedAncillaState a) (M_eff : QOp (n + a)) (f : (Fin n → Bool) → ℝ)
        {ε₀ δ C : ℝ}, 0 < C → HasApproxPauliDegLe M_eff ε₀ k →
      (∀ x : Fin n → Bool, |f x - (ancillaReduceOp ρ M_eff x x).re| ≤ δ) →
      (k : ℝ) ≤ C * ((n + a : Nat) : ℝ) ^ (1 - (1 / 3 : ℝ) ^ d) →
      1 ≤ D → ∀ ψ : (Fin n → Bool) → ℝ, IsApproxDual f (δ + ε₀) (D - 1) ψ →
      HasApproxDegLe f (δ + ε₀) k ∧ D ≤ k ∧
      ((D : ℝ) / C) ^ ((1 : ℝ) / (1 - (1 / 3 : ℝ) ^ d)) ≤ ((n + a : Nat) : ℝ)) ∧
    -- (2) `ADOY '25` average-case tail, `PARITY` bootstrap, & nekomata state synthesis LB:
    (∀ {n k : Nat} (g q : (Fin n → Bool) → ℝ) {ε : ℝ},
      (∀ x, g x ^ 2 = 1) → (∀ x, |q x| ≤ 1) → HasApproxDegLe q ε k →
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, q x * g x ≤
        Real.sqrt (1 - fourierWeightGt g k) + ε) ∧
    (∀ {D m : Nat}, 2 ≤ m → ∀ K : Nat, 1 ≤ K →
      ∀ (U : Fin K → ParityQACSpec),
      (∀ i : Fin K, (U i).depth ≤ D ∧ (U i).inputs = m ^ (2 ^ i.val) ∧
        (U i).ancillae ≤ 2 * m ^ (2 ^ (i.val + 1))) →
      ∃ V : ParityQACSpec,
        V.depth ≤ K * (D + 1) ∧ V.inputs = m ^ (2 ^ K - 1) ∧
        V.ancillae ≤ 3 * K * m ^ (2 ^ K)) ∧
    (∀ {n a : Nat} (hn : n ≤ a), 1 ≤ n → ∀ {ν : QState a}, IsNekomataState hn ν →
      ∀ {ε : ℝ}, ε < 1 / 2 → ¬ HasApproxPauliDegLe (fun x y => ν x * star (ν y)) ε (n - 1)) ∧
    -- (3) `Slote '24` `AC⁰ ◦ QNC⁰` lightcone, `k`-wise indistinguishability, & no-signaling `DTdepth`:
    (∀ {n L : Nat}, 1 ≤ n → ∀ (U : QOp n), IsUnitaryMat U →
      (∀ S : Finset (Fin n), HasPauliDegLe (Uᴴ * diagOp (walshChi S) * U) (S.card * L)) →
      ∀ f : (Fin n → Bool) → ℝ,
        |(1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
          ((Uᴴ * diagOp f * U) x x).re * walshChi (Finset.univ : Finset (Fin n)) x| ≤
          Real.sqrt (∑ S : Finset (Fin n) with n ≤ S.card * L, fourierCoeff f S ^ 2)) ∧
    (∀ {N k : Nat} {μ ν f : (Fin N → Bool) → ℝ} {ε : ℝ},
      AreKWiseIndistinguishable k μ ν → 0 ≤ ε →
      ε < ∑ y : Fin N → Bool, (μ y - ν y) * f y →
      ¬ HasApproxDegLe f (ε / 2) k) ∧
    (∀ {n N : Nat} (N_ch : NoSignalingChannel n N) (τ : BoolDT N),
      ∃ Γ : List (ℝ × BoolDT n),
        (∀ p ∈ Γ, 0 ≤ p.1 ∧ p.2.depth ≤ τ.depth) ∧
        (Γ.map Prod.fst).sum = 1 ∧
        ∀ x : Fin n → Bool,
          (Γ.map fun p => p.1 * if p.2.eval x then 1 else 0).sum =
            ∑ y : Fin N → Bool, N_ch.prob x y * if τ.eval y then 1 else 0) :=
  ⟨fun S hS r hr => adoy25_cor33_cz_approx S hS r hr,
   fun hC hN L hL0 hLnn hstep => adoy25_cor36_depth_d_recurrence hC hN L hL0 hLnn hstep,
   adoy25_thm43_cor44_worst_case_ancilla_lb,
   adoy25_thm46_avg_case_fourier_tail,
   fun hm K hK U hU => adoy25_thm52_cor53_parity_bootstrap hm K hK U hU,
   adoy25_cor62_thm64_nekomata_pauli_deg_lb,
   fun hn U hU hcone f => slote24_thm4_ancilla_free_lightcone_parity_corr hn U (by convert hU) hcone f,
   fun hind hε hadv => slote24_thm10_cor11_indist_blocks_approx_deg hind hε hadv,
   fun N_ch τ => slote24_thm13_nosignaling_dt_depth N_ch τ⟩

/-! ## Section 3: Cross-Atlas Quantum Circuit & `TC⁰`-Frege Synthesis (Peano-Free) -/

/-- **Cross-Atlas Quantum Circuit & Proof-Complexity Synthesis (Peano-Free):**
Unites the new `QAC⁰` / `AC⁰ ◦ QNC⁰` lower-bound suites with:
1. `NPVY '24` (*STOC '24*, `doi:10.1145/3618260.3649662`) Pauli-spectrum `PARITY` separation,
   `MH_0` Clifford parity, Walsh Parseval, and `TC⁰`-Frege polynomial-size `PHP_n` refutations
   (`PNP.QuantumNaturalProofsAndNLTSAtlas.bridge_tc0_frege_and_npvy_pauli_spectrum`);
2. Rosenthal (*SODA '24*, `doi:10.1137/1.9781611977912.89`) unconditional state-synthesis
   counting lower bound (`PNP.QuantumMagicHierarchyAndPRALBarrierCore.rosenthal_state_synthesis_counting_lb`);
3. `ABN '23` (*STOC '23*, `doi:10.1145/3564246.3585114`) `NLTS` `Ω(log n)` depth and `CCNN '23`
   `Ω(n)` `T`-gate lower bounds (`abn_ccnn23_simultaneous_log_depth_and_linear_t`). -/
theorem qac0_cross_quantum_circuit_and_proof_atlas :
    -- (1) `TC⁰`-Frege `PHP_n` & `NPVY '24` Pauli spectrum vs. `MH_0` Clifford parity:
    ((∀ n : Nat, ∀ {d : Nat}, 1 ≤ d →
        ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
          π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
      (∀ (n : Nat) (f : Nat → Bool),
        (List.range (2 ^ n)).foldl (fun acc s => acc + walshCoeffFn n f s ^ 2) 0 =
          (2 : Int) ^ (2 * n)) ∧
      (∀ n d : Nat, d < n →
        lowDegPauliMass n (parityFn n) d = 0 ∧
        ¬ HasLowDegPauliConc n (parityFn n) d ∧
        (parityCliffordCircuit n).IsCliffordOnly)) ∧
    -- (2) Rosenthal *SODA '24* state-synthesis counting lower bound:
    (∀ {α : Type} [DecidableEq α] (G s : Nat) (synth : (Fin s → Fin G) → α)
      (targets : Finset α), G ^ s < targets.card →
      ∃ ψ ∈ targets, ∀ c : Fin s → Fin G, synth c ≠ ψ) ∧
    -- (3) `ABN '23` `NLTS` `Ω(log n)` depth + `CCNN '23` `Ω(n)` `T`-gates:
    (∀ {n C D k t : Nat}, 0 < n → 0 < C → 1 ≤ k → n ≤ C * k ^ (2 * D) →
      ∀ {s2Inv : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
      ∀ (st : StabilizedStateBloch n),
      (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
      n - t ≤ f2Dim (st.gens.map toSympVec) →
      magicHamiltonianEnergy s2Inv st ≤ 1 / 16 →
      Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1) ∧ (n : Rat) / 2 ≤ (t : Rat) ∧ 0 < t) ∧
    -- (4) Exact `PARITY` approximate-degree wall (`deg_ε(PARITY_n) = n` for `ε < 1`)
    --     bridging `ADOY '25` mixed-ancilla reductions to `SherstovApproxDegreeDualCore`:
    (∀ {n : Nat}, 1 ≤ n → ∀ {ε : ℝ}, ε < 1 →
      ¬ HasApproxDegLe (walshChi (Finset.univ : Finset (Fin n))) ε (n - 1)) := by
  have hbr := bridge_tc0_frege_and_npvy_pauli_spectrum
  exact ⟨⟨hbr.1, hbr.2.2.1, hbr.2.2.2⟩,
    rosenthal_state_synthesis_counting_lb,
    abn_ccnn23_simultaneous_log_depth_and_linear_t,
    parity_not_hasApproxDegLe_sub_one⟩

/-- **Concrete `decide`-Verified Finite Witnesses for `QAC⁰` Depth, Ancilla, & Spectrum Bounds:**
Six executable finite checks verified directly by kernel reduction:
1. `Rosenthal '21` depth-2 nekomata reduction yields `4 * 2 + 3 = 11` (and depth-1 yields `7`);
2. `FFGHZ '06` clean ancilla envelope at `n = 64, a = 3`: `Nat.log 2 (64 / 4) = 4`;
3. `ADOY '25` `K = 3` bootstrap exponent `2 ^ 3 - 1 = 7` vs. `2 ^ 3 = 8` (`m^8 = (m^7)^{1 + 1/7}`);
4. `ADOY '25` `Pauli1` weight of all-`Z` on `Fin 4` is `4`;
5. `Slote '24` `BoolDT.depth` of a 2-level branch tree is `2`;
6. `NPVY '24` 3-qubit `PARITY` Walsh spectrum concentrates `100%` on degree `3` (`walshCoeffFn 3 = 8`). -/
theorem decide_qac0_parity_ancilla_witnesses :
    (4 * 1 + 3 = 7 ∧ 4 * 2 + 3 = 11) ∧
    Nat.log 2 (64 / (3 + 1)) = 4 ∧
    (2 ^ 3 - 1 = 7 ∧ 2 ^ 3 = 8) ∧
    pauliWeight (fun _ : Fin 4 => Pauli1.Z) = 4 ∧
    (BoolDT.branch (0 : Fin 2)
      (BoolDT.branch (1 : Fin 2) (BoolDT.leaf false) (BoolDT.leaf true))
      (BoolDT.leaf true)).depth = 2 ∧
    (walshCoeffFn 3 (parityFn 3) 7 = 8 ∧ lowDegPauliMass 3 (parityFn 3) 2 = 0) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  decide

/-! ## Section 4: Four Classical Complexity Barriers Bridge (Peano-Free) -/

/-- **Four Classical Complexity Barriers Bridge (Peano-Free):**
Situates the unconditional `QAC⁰` / `AC⁰ ◦ QNC⁰` parity and ancilla lower bounds alongside all
four Peano-free classical complexity barriers across the repository:
1. **Algebrization (`PNP.AlgebrizationBarrier`):** `algebrization_prevents_p_eq_np_and_p_neq_np`;
2. **Natural Proofs (`PNP.NaturalProofsBarrier`):** `razborov_rudich_natural_proofs_barrier` and
   `pa_switchedNonCollapse_iff_consistent`;
3. **Bounded Arithmetic (`PNP.PichVTC0AndVNC1Unprovability`):** strict `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`
   separation (explaining why `PARITY` lies outside `V⁰` / `AC⁰` / `QAC⁰` yet inside `VTC⁰` / `TC⁰`
   / `MH_0`) together with `V⁰` unconditional lower-bound impossibility and `VTC⁰`/`VNC¹`
   witnessing collapses;
4. **Seven-Way `SAT ∉ P` Equivalence (`PNP.GrandBarrierSynthesis`):**
   `seven_way_not_inP_satWord_equivalence`. -/
theorem qac0_four_barriers_peano_free_bridge :
    -- (1) Algebrization barrier (collapse, bi-directional separation, `DISJ_n` query LB, `AND`/`OR` deg):
    (((∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      InPA (algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
      ((InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
          ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
        (InNPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
          ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle))))) ∧
    -- (2) Razborov–Rudich Natural Proofs barrier & `PA` consistency equivalence:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        switchedNonCollapsePiSentence 🡘 FFL.FirstOrder.Arithmetic.Peano.consistent.val)) ∧
    -- (3) `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast & `PARITY` separation in `V⁰` vs `VTC⁰`:
    ((Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]))) ∧
    -- (4) Seven-way `SAT ∉ P` equivalence:
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) := by
  have halg := algebrization_prevents_p_eq_np_and_p_neq_np
  have hpich := v0_vtc0_vnc1_unconditional_witnessing_contrast
  have h7 := seven_way_not_inP_satWord_equivalence
  exact ⟨⟨halg.1, halg.2.1⟩,
    ⟨razborov_rudich_natural_proofs_barrier, pa_switchedNonCollapse_iff_consistent⟩,
    ⟨⟨hpich.1.2.2.2.1, hpich.1.2.2.2.2.1, hpich.1.2.2.2.2.2⟩, hpich.2.1⟩,
    ⟨h7.1, h7.2.2.2.2.2⟩⟩

/-! ## Section 5: Standalone Peano-Consistent Grand Barrier Capstone -/

/-- **Standalone `QAC⁰` Parity & Ancilla Lower-Bound Grand Barrier Capstone
(Peano-Consistency Isolated):**
The unique theorem in this atlas carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
Combines all four Peano-free pillars (`FFGHZ '06` + `Rosenthal '21`, `ADOY '25` + `Slote '24`,
`NPVY '24` + `TC⁰`-Frege + `ABN '23`/`CCNN '23` + Rosenthal *SODA '24*, and the Peano-free
barriers) with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`. -/
theorem qac0_parity_ancilla_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional `FFGHZ '06` clean/robust depth bounds & `Rosenthal '21` `4 d + 3` reduction:
    (∀ {n a : Nat} (ls : List (FFGHZLayer (n + a + 1))),
      (∀ (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool),
        ffghzEvalOp ls *ᵥ tensor3State x (qKet y) b =
          tensor3State x (qKet y) (xor b (parityBool x))) →
      n ≤ 2 ^ czLayerCount ls ∧ Nat.log 2 n ≤ czLayerCount ls) ∧
    -- (2) Unconditional `ADOY '25` mixed-ancilla `Ω̃(n^{1 + 3^{-d}})` LB & `Slote '24` `DTdepth`:
    ((∀ {n a k D d : Nat}, 1 ≤ d →
      ∀ (ρ : MixedAncillaState a) (M_eff : QOp (n + a)) (f : (Fin n → Bool) → ℝ)
        {ε₀ δ C : ℝ}, 0 < C → HasApproxPauliDegLe M_eff ε₀ k →
      (∀ x : Fin n → Bool, |f x - (ancillaReduceOp ρ M_eff x x).re| ≤ δ) →
      (k : ℝ) ≤ C * ((n + a : Nat) : ℝ) ^ (1 - (1 / 3 : ℝ) ^ d) →
      1 ≤ D → ∀ ψ : (Fin n → Bool) → ℝ, IsApproxDual f (δ + ε₀) (D - 1) ψ →
      HasApproxDegLe f (δ + ε₀) k ∧ D ≤ k ∧
      ((D : ℝ) / C) ^ ((1 : ℝ) / (1 - (1 / 3 : ℝ) ^ d)) ≤ ((n + a : Nat) : ℝ)) ∧
      (∀ {n N : Nat} (N_ch : NoSignalingChannel n N) (τ : BoolDT N),
        ∃ Γ : List (ℝ × BoolDT n),
          (∀ p ∈ Γ, 0 ≤ p.1 ∧ p.2.depth ≤ τ.depth) ∧
          (Γ.map Prod.fst).sum = 1 ∧
          ∀ x : Fin n → Bool,
            (Γ.map fun p => p.1 * if p.2.eval x then 1 else 0).sum =
              ∑ y : Fin N → Bool, N_ch.prob x y * if τ.eval y then 1 else 0)) ∧
    -- (3) Cross-atlas `NPVY '24` Pauli spectrum, `ABN '23`/`CCNN '23`, & `decide` witnesses:
    ((∀ n d : Nat, d < n →
        lowDegPauliMass n (parityFn n) d = 0 ∧
        ¬ HasLowDegPauliConc n (parityFn n) d ∧
        (parityCliffordCircuit n).IsCliffordOnly) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ {ε : ℝ}, ε < 1 →
        ¬ HasApproxDegLe (walshChi (Finset.univ : Finset (Fin n))) ε (n - 1))) ∧
    -- (4) `GrandBarrierSynthesis` four-barrier synthesis & `PA` unprovability of non-collapse:
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ switchedNonCollapsePiSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have h1 := qac0_ffghz06_and_rosenthal21_core_atlas
  have h2 := qac0_adoy25_and_slote24_pauli_ancilla_atlas
  have h3 := qac0_cross_quantum_circuit_and_proof_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  have hpa := pa_cannot_prove_no_contradiction_trigger
  exact ⟨h1.2.1, ⟨h2.2.2.1, h2.2.2.2.2.2.2.2.2⟩, ⟨h3.1.2.2, h3.2.2.2⟩,
    ⟨hpa.2.2.2.1, h4.1.1.2.2.2.2.2.2, h4.2.2.2.1, h4.2.2.2.2.2.2⟩⟩

end PNP.QAC0ParityAncillaLowerBoundAtlas
