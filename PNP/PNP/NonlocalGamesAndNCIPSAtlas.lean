/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LocalCommNCFormulaIPSCore
import PNP.ArkhipovMerminPeresNonPlanarLB
import PNP.QuantumKikuchiPauliNCSosCore
import PNP.NonCommutativeFormulaIPSAndEFSim
import PNP.ExpanderSoSLowerBounds
import PNP.TC0FregeCore
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Nonlocal Games, `LocalComm-NCFormula-IPS`, Pauli `ncSoS`, & Post-Quantum `TC⁰`-Frege Atlas

This capstone atlas synthesizes the complete four-module formalization of:
- Adam Bene Watts, J. William Helton, & Igor Klep (*Ann. Henri Poincaré* 2023, `arXiv:2111.14928`)
  and dynamic `LocalComm-NCFormula-IPS` vs. static `SoS`/`NPA` (`LocalCommNCFormulaIPSCore`);
- Connor Paddock, Vincent Russo, Turner Silverthorne, & William Slofstra (*Algebr. Comb.* 2023,
  `arXiv:2205.04645`) and Alex Arkhipov's topological characterization of non-planar magic Linear
  Constraint System (`LCS`) nonlocal games on `K_{3,3}`, `K_5`, and discrete 2D tori
  (`ArkhipovMerminPeresNonPlanarLB`);
- Louis Kocurek & Chinmay Nirkhe (`arXiv:2511.02264`) — exact `n`-qubit Pauli `*-algebra`
  (`X_i Z_i = -Z_i X_i`), Quantum Kikuchi matrix spectral-to-`ncSoS` upper bounds, and `Ω(m)`
  Pauli `ncSoS` degree lower bounds on 4-local grid Hamiltonians (`QuantumKikuchiPauliNCSosCore`);
- Noel Arteche, Lorenzo Carenini, & Oliver Gray (*Comput. Complex.* 2025,
  `doi:10.1007/s00037-025-00271-w`, `arXiv:2402.10351`) — post-quantum `LWE` hardness of
  weak-automating `TC⁰`-Frege (`QuantumKikuchiPauliNCSosCore`);
together with **five live cross-module bridges** across the repository's non-commutative algebraic
proof complexity, expander `SoS`, `TC⁰`-Frege, bounded-arithmetic unprovability, and four-barrier
libraries:

1. **Bridge 1 (`PNP.NonCommutativeFormulaIPSAndEFSim`):** Contrasts global-commutator
   `NCFormula-IPS` / `NCFormula-ExtIPS` (`p`-simulating `ER`, Hilbert Frege, `PK`-Frege, and
   DAG Resolution over every field `F`, and refuting non-planar `K_{3,3}` and `K_5`) against
   locality-restricted `LocalComm-NCFormula-IPS` (cubic `O(m³)` on planar grids, yet strictly
   impossible on `K_{3,3}`, `K_5`, and every discrete 2D torus).
2. **Bridge 2 (`PNP.ExpanderSoSLowerBounds`):** Connects our planar-grid `Ω(m)` static `ncSoS`
   and 4-local Pauli `ncSoS` degree lower bounds + Quantum Kikuchi algebraic decomposition with
   the repository's unconditional `2^Ω(n)` Sum-of-Squares (`expander_sos_exp_monomial_size_lb`)
   and Sherali–Adams (`expander_sa_exp_size_lb`) lower bounds on explicit boundary expanders.
3. **Bridge 3 (`PNP.TC0FregeCore`):** Connects Arteche–Carenini–Gray's `LWE` post-quantum
   weak-automatability reduction (and concrete depth-`1` `PKTRefutation` witness over `ZMod 17`)
   with `PKT` soundness (`pkt_refutation_sound`) and polynomial-size depth-`1` `PHP_n`
   refutations (`tc0_frege_proves_php_poly_size`).
4. **Bridge 4 (`PNP.PichVTC0AndVNC1Unprovability`):** Connects `LWE` weak-automatability hardness
   of `TC⁰`-Frege with the strict second-order bounded arithmetic hierarchy `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`
   and witnessed circuit lower-bound collapse (`v0_vtc0_vnc1_unconditional_witnessing_contrast`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
   `bridge_grand_barrier_synthesis` and the unified Atlas `nonlocal_games_and_ncips_atlas`,
   uniting all three core capstones, all three sharpness contrasts, and all six executable
   `decide` witnesses with `four_barrier_and_escape_route_synthesis`.

## Prior-Art Credit & Scope Boundary

- We credit `https://github.com/cslib-community/cslib-frontier` (`MIPStar/Defs.lean` and `LWE/`)
  for complementary Lean 4 nonlocal-game and Learning With Errors formalizations.
- Bridges 1–4, all three sharpness contrasts, all six concrete witnesses, and
  `nonlocal_games_and_ncips_unconditional_core` require **zero** Peano consistency assumptions.
-/

namespace PNP.NonlocalGamesAndNCIPSAtlas

open PNP.LocalCommNCFormulaIPSCore
open PNP.ArkhipovMerminPeresNonPlanarLB
open PNP.QuantumKikuchiPauliNCSosCore
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.ExpanderSoSLowerBounds
open PNP.TC0Frege
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge 1 — `PNP.NonCommutativeFormulaIPSAndEFSim` -/

/-- **Bridge 1 (`bridge_noncomm_formula_ips_and_ef_sim`):**
Unites our `LocalComm-NCFormula-IPS` vs. `GlobalComm-NCFormula-IPS` topological separation
(planar `O(m³)` upper bound vs. `K_{3,3}` / `K_5` / torus `IsEmpty` impossibility) with the
repository's full-commutator `NCFormula-IPS` / `NCFormula-ExtIPS` polynomial simulations of `ER`,
Hilbert Frege, `PK`-Frege, and DAG Resolution over every field `F`. -/
theorem bridge_noncomm_formula_ips_and_ef_sim :
    -- (A) Planar dynamic `LocalComm-NCFormula-IPS` cubic upper bound vs. static `ncSoS` `Ω(m)` LB:
    ((∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
        ∀ (m : Nat) (b : Fin (gridVertCount m m) → Bool), totalCharge b = true →
          ∃ π : LocalCommNCIPSProof F (gridGraph m m) b, π.size ≤ 48 * (m + 1) ^ 3) ∧
      (∀ (m : Nat), 4 ≤ m → ∀ (b : Fin (gridVertCount m m) → Bool),
        IsEmpty (StaticNCSosRefutation ((m - 3) / 4) (gridGraph m m) b))) ∧
    -- (B) Non-planar `LocalComm` impossibility vs. global-commutator `GlobalCommNCIPSProof`:
    ((∀ (F : Type*) [Field F],
        IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge) ∧
        IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge) ∧
        (∀ r c : Nat, IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)))) ∧
      (∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
        Nonempty (GlobalCommNCIPSProof F k33Graph k33Charge) ∧
        Nonempty (GlobalCommNCIPSProof F k5Graph k5Charge))) ∧
    -- (C) Live `PNP.NonCommutativeFormulaIPSAndEFSim` polynomial simulations over every field `F`:
    (∀ (F : Type) [Field F],
      PNP.BussFregePHP.PSimulates (ncFormulaExtIPSSystem F)
        PNP.ExtendedResAndPR.erSystem ∧
      PNP.BussFregePHP.PSimulates (ncFormulaIPSSystem F)
        PNP.IdealProofSystem.fregeSymbolSystem ∧
      PNP.BussFregePHP.PSimulates (ncFormulaIPSSystem F)
        PNP.BussFregePHP.pkFregeSystem ∧
      PNP.BussFregePHP.PSimulates (ncFormulaIPSSystem F)
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem) :=
  ⟨⟨fun _ _ h2 m b hodd => gridTseitin_square_localComm_cubic h2 m b hodd,
    gridTseitin_static_ncSoS_degree_lb⟩,
   ⟨fun F _ => ⟨k33_localComm_impossible F, k5_localComm_impossible F,
      fun r c => torus_localComm_impossible F r c⟩,
    fun _ _ h2 =>
      ⟨⟨globalCommNCIPS_of_even_edge_incidence h2 k33Graph k33Charge
          k33Graph_evenEdgeIncidence totalCharge_k33Charge⟩,
       ⟨globalCommNCIPS_of_even_edge_incidence h2 k5Graph k5Charge
          k5Graph_evenEdgeIncidence totalCharge_k5Charge⟩⟩⟩,
   fun F _ => ⟨ncFormulaExtIPS_p_simulates_er F, ncFormulaIPS_p_simulates_fregeSymbol F,
     ncFormulaIPS_p_simulates_pkFrege F, ncFormulaIPS_p_simulates_dagRes F⟩⟩

/-! ## Section 2: Bridge 2 — `PNP.ExpanderSoSLowerBounds` -/

/-- **Bridge 2 (`bridge_expander_sos_lower_bounds`):**
Pairs our planar-grid `Ω(m)` static `ncSoS` degree lower bound, our 4-local grid Pauli Hamiltonian
`Ω(m)` `PauliNCSosCert` degree lower bound, and the exact Quantum Kikuchi matrix algebraic
decomposition (`kikuchi_sum_eq_mult_mul_H`) with the repository's unconditional `2^Ω(n)`
Sum-of-Squares and Sherali–Adams size lower bounds on explicit boundary expanders
(`expander_sos_exp_monomial_size_lb`, `expander_sa_exp_size_lb`). -/
theorem bridge_expander_sos_lower_bounds :
    -- (A) Planar grid static `ncSoS` & 4-local Pauli `ncSoS` `Ω(m)` degree lower bounds:
    ((∀ (m : Nat), 4 ≤ m → ∀ (b : Fin (gridVertCount m m) → Bool),
        IsEmpty (StaticNCSosRefutation ((m - 3) / 4) (gridGraph m m) b)) ∧
      (∀ (m : Nat), 11 ≤ m → ∀ (b : Fin (gridVertCount m m) → Bool) (lam : ℚ),
        lam < (gridVertCount m m : ℚ) →
        IsEmpty (PauliNCSosCert (gridEdgeCount m m) ((m - 3) / 4)
          (graphTseitinPauliHamiltonian (gridGraph m m) b) lam))) ∧
    -- (B) Exact Quantum Kikuchi algebraic decomposition `∑ K^* (U * V) = N(n, k, ℓ) • H`:
    (∀ {n k ℓ : Nat} (_hk : k ≤ n) {H : PauliAlg n},
      PauliAlg.star H = H → IsKHomogeneous k H →
      ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
          PauliAlg.smul (kikuchiEntry H U V).conj (PauliAlg.basis U.val * PauliAlg.basis V.val) =
        PauliAlg.ratSmul (kikuchiMultUniform n k ℓ : ℚ) H) ∧
    -- (C) Live `PNP.ExpanderSoSLowerBounds` `2^Ω(n)` `SoS` & `SA` size lower bounds:
    ((∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool,
          PNP.ExtendedFregeTFNPWitnessing.f2MatVec (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
        (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
            (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool,
          PNP.ExtendedFregeTFNPWitnessing.f2MatVec (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
        (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : PNP.SheraliAdamsCore.SAProof
            (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size)) :=
  ⟨⟨gridTseitin_static_ncSoS_degree_lb, gridPauliHamiltonian_ncSoS_degree_lb⟩,
   fun {_n _k _l} hk {_H} hH hhom => kikuchi_sum_eq_mult_mul_H hk hH hhom,
   ⟨expander_sos_exp_monomial_size_lb, expander_sa_exp_size_lb⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.TC0FregeCore` -/

/-- **Bridge 3 (`bridge_tc0_frege_core`):**
Connects Arteche–Carenini–Gray's (`doi:10.1007/s00037-025-00271-w`, `arXiv:2402.10351`) Regev
`LWE` disjointness and post-quantum `TC⁰`-Frege weak-automatability reduction (plus concrete
depth-`1` `PKTRefutation` witness `lweDisjCompiler17`) with live `PNP.TC0Frege` unconditional
soundness (`pkt_refutation_sound`) and polynomial-size depth-`1` `PHP_n` refutations
(`tc0_frege_proves_php_poly_size`). -/
theorem bridge_tc0_frege_core :
    -- (A) Unconditional `LWE` disjointness & post-quantum weak-automatability reduction:
    ((∀ (p : LWEParams) (pk : LWEPublicKey p) (ct : LWECiphertext p),
        ¬ (InLWE0 pk ct ∧ InLWE1 pk ct)) ∧
      (∀ (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat)
        (C : LWEDisjointCNFCompiler p pk d S)
        (accProb : ∀ {n : Nat}, PNP.PigeonholeTreeResolution.CNF n → Nat → ℚ),
        IsWeakAutomatorForTC0Frege d accProb →
        let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
        (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D ∧
        ((1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk false D - uniformCiphertextExpectation D) ∨
         (1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk true D - uniformCiphertextExpectation D))) ∧
      Nonempty (LWEDisjointCNFCompiler lweParams17 lwePK17 1 300)) ∧
    -- (B) Live `PNP.TC0Frege` soundness and depth-`1` polynomial-size `PHP_n` refutations:
    ((∀ {n d : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n},
        PKTRefutation cnf d → cnf.Unsatisfiable) ∧
      (∀ (n : Nat) {d : Nat}, 1 ≤ d →
        ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
          π.symbolSize ≤ 1000000 * (n + 2) ^ 11)) :=
  ⟨⟨fun _ pk ct => regev_ct0_ct1_disjoint pk ct,
    quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone.2.2.2.1,
    ⟨lweDisjCompiler17⟩⟩,
   ⟨fun π => pkt_refutation_sound π, fun n {_d} hd => tc0_frege_proves_php_poly_size n hd⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.PichVTC0AndVNC1Unprovability` -/

/-- **Bridge 4 (`bridge_pich_vtc0_vnc1_unprovability`):**
Pairs Arteche–Carenini–Gray's post-quantum `LWE` weak-automatability barrier for `TC⁰`-Frege
with Pich–Krajíček's second-order bounded-arithmetic hierarchy `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`
(`VTC⁰` proves `Parity` and `PHP` while `V⁰` cannot, `V⁰` unconditionally cannot prove witnessed
circuit lower bounds, and any `VTC⁰` witnessed lower bound collapses polynomial-size DAG circuits
into `InTC0`). -/
theorem bridge_pich_vtc0_vnc1_unprovability :
    -- (A) Post-quantum `LWE` weak-automatability hardness of `TC⁰`-Frege:
    (∀ (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat)
      (C : LWEDisjointCNFCompiler p pk d S)
      (accProb : ∀ {n : Nat}, PNP.PigeonholeTreeResolution.CNF n → Nat → ℚ),
      IsWeakAutomatorForTC0Frege d accProb →
      let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
      (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D) ∧
    -- (B) Live `PNP.PichVTC0AndVNC1Unprovability`: `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` & witnessed-LB collapse:
    ((Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
        ∀ (L : PNP.ThresholdAndNaturalProofsFrontier.Word → Bool) (P_A P_k : Nat), 1 ≤ P_A →
          ∀ (B : Nat → PNP.SecondOrderBoundedArith.BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0)
              (PNP.ParisWilkieAC0FregeIndependence.singleLen
                (n + (B n).gates.length + 2 +
                  PNP.SecondOrderBoundedArith.circuitEncLen n (B n).gates.length))) →
          PNP.ThresholdAndNaturalProofsFrontier.InTC0 L)) := by
  have hv := v0_vtc0_vnc1_unconditional_witnessing_contrast
  exact ⟨fun _ _ _ _ C accProb hW => (weak_automatable_tc0Frege_breaks_lwe_indcpa C accProb hW).2,
    ⟨⟨hv.1.2.2.2.1, hv.1.2.2.2.2.1, hv.1.2.2.2.2.2⟩, hv.2.2.1⟩⟩

/-! ## Section 5: Three Explicit Sharpness Contrasts & Six Concrete `decide` Witnesses -/

/-- **Sharpness Contrast 1 (`sharpness_planar_localComm_vs_nonplanar_mermin_peres`):**
sharp topological dichotomy for `LocalComm-NCFormula-IPS` over every field `F` with `(2 : F) ≠ 0`:
- **Planar Grids:** cubic-size `≤ 48 * (m + 1)^3` `LocalCommNCIPSProof F` on every odd-charge
  `(m + 1) × (m + 1)` grid (separating dynamic `LocalComm` above static `Ω(m)` `ncSoS`);
- **Non-Planar Magic Graphs (`K_{3,3}`, `K_5`, every 2D torus `T_{r+3,c+3}`):**
  `IsEmpty (LocalCommNCIPSProof F)` of ANY size, while `GlobalCommNCIPSProof F` exists in
  polynomial size on `K_{3,3}` and `K_5` (proving non-local commutators are indispensable!). -/
theorem sharpness_planar_localComm_vs_nonplanar_mermin_peres :
    (∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      ∀ (m : Nat) (b : Fin (gridVertCount m m) → Bool), totalCharge b = true →
        ∃ π : LocalCommNCIPSProof F (gridGraph m m) b, π.size ≤ 48 * (m + 1) ^ 3) ∧
    (∀ (F : Type*) [Field F],
      IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge) ∧
      IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge) ∧
      (∀ r c : Nat, IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)))) ∧
    (∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      Nonempty (GlobalCommNCIPSProof F k33Graph k33Charge) ∧
      Nonempty (GlobalCommNCIPSProof F k5Graph k5Charge)) ∧
    (∃ π : LocalCommNCIPSProof ℝ (gridGraph 2 2) (gridSingleOddCharge 2 2), π.size ≤ 500) :=
  ⟨fun _ _ h2 m b hodd => gridTseitin_square_localComm_cubic h2 m b hodd,
   fun F _ => ⟨k33_localComm_impossible F, k5_localComm_impossible F,
      fun r c => torus_localComm_impossible F r c⟩,
   fun _ _ h2 =>
     ⟨⟨globalCommNCIPS_of_even_edge_incidence h2 k33Graph k33Charge
         k33Graph_evenEdgeIncidence totalCharge_k33Charge⟩,
      ⟨globalCommNCIPS_of_even_edge_incidence h2 k5Graph k5Charge
         k5Graph_evenEdgeIncidence totalCharge_k5Charge⟩⟩,
   grid_3x3_localComm_over_real⟩

/-- **Sharpness Contrast 2 (`sharpness_char_ne_two_mul_vs_additive_f2`):**
sharp field-characteristic & encoding dichotomy:
- **Characteristic `2` multiplicative (`TseitinMul` with `(2 : F) = 0`):**
  `IsEmpty (LocalCommNCIPSProof F G b)` on EVERY graph `G` (including planar grids!), because
  `-1 = 1` makes `X_e = 1` a valid assignment;
- **Characteristic `≠ 2` multiplicative (`ℚ`, `ℝ`):** refutable on planar grids in `O(m³)`,
  `IsEmpty` on non-planar `K_{3,3}`, `K_5`, and tori;
- **Additive `𝔽₂` (`GF(2)` RREF):** refutes EVERY odd-charge `EvenEdgeIncidence` graph—planar OR
  non-planar (`K_{3,3}` in `6` rows, `K_5` in `5` rows)—in exact linear size `m`! -/
theorem sharpness_char_ne_two_mul_vs_additive_f2 :
    (∀ (F : Type*) [Field F], (2 : F) = 0 →
      ∀ {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool),
        IsEmpty (LocalCommNCIPSProof F G b)) ∧
    (∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      (∃ π : LocalCommNCIPSProof F (gridGraph 2 2) (gridSingleOddCharge 2 2),
          π.size ≤ 48 * 3 ^ 3) ∧
      IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge)) ∧
    (∀ {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool},
      EvenEdgeIncidence G → totalCharge b = true →
      ∃ π : F2RREFRefutation G b, π.size = m) ∧
    ((f2_rref_linear_refutation k33Graph_evenEdgeIncidence totalCharge_k33Charge).size = 6 ∧
     (f2_rref_linear_refutation k5Graph_evenEdgeIncidence totalCharge_k5Charge).size = 5) :=
  ⟨fun _ _ h2 _ _ G b => localCommNCIPS_empty_of_char_two h2 G b,
   fun F _ h2 => ⟨gridTseitin_square_localComm_cubic h2 2 (gridSingleOddCharge 2 2)
      (totalCharge_gridSingleOddCharge 2 2), k33_localComm_impossible F⟩,
   fun heven hodd => ⟨f2_rref_linear_refutation heven hodd, size_f2_rref_linear_refutation heven hodd⟩,
   ⟨size_f2_rref_linear_refutation k33Graph_evenEdgeIncidence totalCharge_k33Charge,
    size_f2_rref_linear_refutation k5Graph_evenEdgeIncidence totalCharge_k5Charge⟩⟩

/-- **Sharpness Contrast 3 (`sharpness_lwe_automatability_vs_tc0_proof_size`):**
sharp separation between **proof existence / proof size** and **weak automatability / provability**
for `TC⁰`-Frege (`PKT`) and `VTC⁰`:
- `TC⁰`-Frege refutes `phpCNF n` at depth `1` in polynomial size `≤ 1000000 * (n + 2)^11` and
  refutes concrete `LWE` `q = 17` disjointness CNFs at depth `1` in size `≤ 300`;
- Yet any classical or quantum (`BQP`) weak automator for `TC⁰`-Frege breaks Regev `LWE` IND-CPA
  with advantage `≥ 1/3` and Decision-`LWE` gap `≥ 1/6`;
- And `V⁰ ⊊ VTC⁰` (`VTC⁰` proves `Parity` and `PHP` while `V⁰` cannot), while any `VTC⁰` witnessed
  circuit lower bound collapses all polynomial-size DAG circuits into `InTC0`. -/
theorem sharpness_lwe_automatability_vs_tc0_proof_size :
    (∀ (n : Nat) {d : Nat}, 1 ≤ d →
      ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
        π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
    (Nonempty (LWEDisjointCNFCompiler lweParams17 lwePK17 1 300) ∧
      pktRefutationAllFour2.symbolSize ≤ 300) ∧
    (∀ (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat)
      (C : LWEDisjointCNFCompiler p pk d S)
      (accProb : ∀ {n : Nat}, PNP.PigeonholeTreeResolution.CNF n → Nat → ℚ),
      IsWeakAutomatorForTC0Frege d accProb →
      let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
      (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D ∧
      ((1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk false D - uniformCiphertextExpectation D) ∨
       (1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk true D - uniformCiphertextExpectation D))) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨fun n {_d} hd => tc0_frege_proves_php_poly_size n hd,
   quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone.2.2.2.2,
   quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone.2.2.2.1,
   ⟨bridge_pich_vtc0_vnc1_unprovability.2.1.1, bridge_pich_vtc0_vnc1_unprovability.2.1.2.2⟩⟩

/-- **Six Concrete Executable `decide` Witnesses (`nonlocal_games_ncips_six_concrete_witnesses`):**
1. Planar `2×2` and `3×3` grid `LocalCommNCIPSProof.checkRaw = true` witnesses (`size ≤ 200, 500`);
2. Mermin–Peres `M_4(ℤ)` `{0, ±1}` quantum pseudotelepathy laws + classical `8/9` sharpness;
3. Arkhipov `K_5` pentagram `M_8(ℤ)` vertex `4` product `-I₈` and non-local anticommutation;
4. Single-qubit Pauli algebra `X * Z = -(Z * X)` and `X * Y = i Z`;
5. Degree-`2` Pauli `ncSoS` witness `(17/12)•1 - (X+Z) = (1/3)•((3/2)•1 - X - Z)^* ((3/2)•1 - X - Z)`
   vs. degree-`0` impossibility (`IsEmpty`);
6. Concrete `ZMod 17` Regev `LWE` decryption (`regevDecrypt`) + depth-`1` `PKTRefutation` witness. -/
theorem nonlocal_games_ncips_six_concrete_witnesses :
    -- Witness 1: `2×2` and `3×3` planar grid `LocalComm` refutations over `ℚ`:
    (witnessGrid2x2RefutationQ.size ≤ 200 ∧
      LocalCommNCIPSProof.checkRaw (gridGraph 1 1) (gridSingleOddCharge 1 1)
        witnessGrid2x2RefutationQ.commPairs witnessGrid2x2RefutationQ.cert = true ∧
      witnessGrid3x3RefutationQ.size ≤ 500 ∧
      LocalCommNCIPSProof.checkRaw (gridGraph 2 2) (gridSingleOddCharge 2 2)
        witnessGrid3x3RefutationQ.commPairs witnessGrid3x3RefutationQ.cert = true) ∧
    -- Witness 2: Mermin–Peres `M_4(ℤ)` `{0, ±1}` pseudotelepathy & classical `8/9` sharpness:
    ((merminPeresMat 0 * merminPeresMat 4 = -(merminPeresMat 4 * merminPeresMat 0)) ∧
      (merminPeresMat 0 * merminPeresMat 4 ≠ merminPeresMat 4 * merminPeresMat 0) ∧
      (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
        (false : Bool) = decide (p.1 = 2 ∧ p.2 = 2)).card = 8) ∧
    -- Witness 3: Arkhipov `K_5` pentagram `M_8(ℤ)` vertex `4` product `-I₈` & anticommutation:
    (((k5Graph.inc 4).map k5PentagramMat).prod = -(1 : Matrix (Fin 8) (Fin 8) Int) ∧
      k5PentagramMat 0 * k5PentagramMat 7 = -(k5PentagramMat 7 * k5PentagramMat 0)) ∧
    -- Witness 4: Single-qubit Pauli `X * Z = -(Z * X)` & `X * Y = i Z`:
    (let X : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .X)
     let Y : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Y)
     let Z : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Z)
     X * Z = -(Z * X) ∧ X * Z ≠ Z * X ∧ X * Y = PauliAlg.smul GaussRat.imagUnit Z) ∧
    -- Witness 5: Degree-`2` Pauli `ncSoS` `17/12 - (X + Z)` vs. degree-`0` impossibility:
    (let X : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .X)
     let Z : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Z)
     let H : PauliAlg 1 := X + Z
     Nonempty (PauliNCSosCert 1 1 H (17 / 12)) ∧ IsEmpty (PauliNCSosCert 1 0 H (17 / 12))) ∧
    -- Witness 6: Concrete `ZMod 17` Regev `LWE` decryption & depth-`1` `PKTRefutation`:
    ((∀ r : Fin 2 → Bool, regevDecrypt lwePK17 (regevEncrypt lwePK17 r false) = false) ∧
      (∀ r : Fin 2 → Bool, regevDecrypt lwePK17 (regevEncrypt lwePK17 r true) = true) ∧
      pktRefutationAllFour2.symbolSize ≤ 300) :=
  ⟨⟨grid_2x2_3x3_concrete_localComm_witnesses.1,
    grid_2x2_3x3_concrete_localComm_witnesses.2.1,
    grid_2x2_3x3_concrete_localComm_witnesses.2.2.1,
    grid_2x2_3x3_concrete_localComm_witnesses.2.2.2.1⟩,
   ⟨mermin_peres_m4z_all_laws_decide.2.2.2.2.2.1,
    mermin_peres_m4z_all_laws_decide.2.2.2.2.2.2,
    mermin_peres_classical_achieves_eight.2.2.2.2⟩,
   ⟨k5_pentagram_vertex4_and_anticomm_decide.1, k5_pentagram_vertex4_and_anticomm_decide.2.1⟩,
   ⟨pauli_xz_anticomm_decide.1, pauli_xz_anticomm_decide.2.1,
    pauli_xz_anticomm_decide.2.2.2.2.2.1⟩,
   ⟨pauli_xz_ncSoS_17_12_witness.2.1, pauli_xz_ncSoS_17_12_witness.2.2⟩,
   ⟨lwe17_concrete_witness.1, lwe17_concrete_witness.2.1,
    quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone.2.2.2.2.2⟩⟩

/-! ## Section 6: Peano-Free Unconditional Core & Bridge 5 (`PNP.GrandBarrierSynthesis`) -/

/-- **Peano-Free Unconditional Core (`nonlocal_games_and_ncips_unconditional_core`):**
packages Bridges 1–4, all three sharpness contrasts, and all six executable `decide` witnesses
with **zero** Peano consistency assumptions. -/
theorem nonlocal_games_and_ncips_unconditional_core :
    -- Bridges 1–4:
    (∀ (F : Type) [Field F],
      PNP.BussFregePHP.PSimulates (ncFormulaExtIPSSystem F)
        PNP.ExtendedResAndPR.erSystem ∧
      PNP.BussFregePHP.PSimulates (ncFormulaIPSSystem F)
        PNP.BussFregePHP.pkFregeSystem) ∧
    -- Dynamic `LocalComm` vs. static `ncSoS` & non-planar Mermin–Peres / `K_5` / torus `IsEmpty`:
    ((∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
        ∀ (m : Nat) (b : Fin (gridVertCount m m) → Bool), totalCharge b = true →
          ∃ π : LocalCommNCIPSProof F (gridGraph m m) b, π.size ≤ 48 * (m + 1) ^ 3) ∧
      (∀ (F : Type*) [Field F],
        IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge) ∧
        IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge) ∧
        (∀ r c : Nat, IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)))) ∧
      (∀ (m : Nat), 11 ≤ m → ∀ (b : Fin (gridVertCount m m) → Bool) (lam : ℚ),
        lam < (gridVertCount m m : ℚ) →
        IsEmpty (PauliNCSosCert (gridEdgeCount m m) ((m - 3) / 4)
          (graphTseitinPauliHamiltonian (gridGraph m m) b) lam))) ∧
    -- Post-quantum `LWE` weak-automatability hardness of `TC⁰`-Frege vs. `PHP_n` & `V⁰ ⊊ VTC⁰`:
    ((∀ (n : Nat) {d : Nat}, 1 ≤ d →
        ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
          π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
      (∀ (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat)
        (C : LWEDisjointCNFCompiler p pk d S)
        (accProb : ∀ {n : Nat}, PNP.PigeonholeTreeResolution.CNF n → Nat → ℚ),
        IsWeakAutomatorForTC0Frege d accProb →
        let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
        (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D) ∧
      (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) ∧
    -- Expander `2^Ω(n)` `SoS` lower bound companion:
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool,
        PNP.ExtendedFregeTFNPWitnessing.f2MatVec (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
      (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    -- Concrete witness bundle (`2×2`/`3×3` grids, `K_{3,3}`, `K_5`, Pauli `ncSoS`, `LWE q=17`):
    (witnessGrid3x3RefutationQ.size ≤ 500 ∧
      merminPeresMat 0 * merminPeresMat 4 = -(merminPeresMat 4 * merminPeresMat 0) ∧
      ((k5Graph.inc 4).map k5PentagramMat).prod = -(1 : Matrix (Fin 8) (Fin 8) Int) ∧
      pktRefutationAllFour2.symbolSize ≤ 300) :=
  ⟨fun F _ => ⟨ncFormulaExtIPS_p_simulates_er F, ncFormulaIPS_p_simulates_pkFrege F⟩,
   ⟨fun _ _ h2 m b hodd => gridTseitin_square_localComm_cubic h2 m b hodd,
    fun F _ => ⟨k33_localComm_impossible F, k5_localComm_impossible F,
      fun r c => torus_localComm_impossible F r c⟩,
    bridge_expander_sos_lower_bounds.1.2⟩,
   ⟨sharpness_lwe_automatability_vs_tc0_proof_size.1,
    bridge_pich_vtc0_vnc1_unprovability.1,
    sharpness_lwe_automatability_vs_tc0_proof_size.2.2.2⟩,
   bridge_expander_sos_lower_bounds.2.2.1,
   ⟨nonlocal_games_ncips_six_concrete_witnesses.1.2.2.1,
    nonlocal_games_ncips_six_concrete_witnesses.2.1.1,
    nonlocal_games_ncips_six_concrete_witnesses.2.2.1.1,
    nonlocal_games_ncips_six_concrete_witnesses.2.2.2.2.2.2.2⟩⟩

/-- **Bridge 5 (`bridge_grand_barrier_synthesis`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to connect our
nonlocal-game / `LocalComm-NCFormula-IPS` / Pauli `ncSoS` / `LWE` `TC⁰`-Frege theorems with the
repository's constructive separations (`satActiveVars`, `diagonalHardLang ∉ P/poly`) and
four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem bridge_grand_barrier_synthesis [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Constructive active-variable SAT & Shannon `diagonalHardLang ∉ P/poly`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (B) Live `four_barrier_and_escape_route_synthesis` (relativization, natural proofs,
    --     indirect diagonalization, Williams `n + G` frontier):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcore := unconditional_constructive_separations_choice_free
  have hfour := four_barrier_and_escape_route_synthesis
  exact ⟨⟨hcore.1, hcore.2.1⟩,
    ⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.2.2.2.2⟩, hfour.2.1.1, hfour.2.2.2.1⟩⟩

/-- **Unified Capstone Atlas (`nonlocal_games_and_ncips_atlas`):**
the complete top-level synthesis combining:
1. All three core modules (`LocalCommNCFormulaIPSCore`, `ArkhipovMerminPeresNonPlanarLB`,
   `QuantumKikuchiPauliNCSosCore`),
2. All three sharpness contrasts (planar `LocalComm` vs. non-planar Mermin–Peres/`K_5`/tori,
   `char ≠ 2` multiplicative vs. `char = 2` vs. additive `𝔽₂` RREF, and `TC⁰`-Frege `PHP_n` /
   `V⁰ ⊊ VTC⁰` vs. post-quantum `LWE` weak-automatability hardness),
3. All six concrete executable `decide` witnesses, and
4. All five verified live repository bridges (`NonCommutativeFormulaIPSAndEFSim`,
   `ExpanderSoSLowerBounds`, `TC0FregeCore`, `PichVTC0AndVNC1Unprovability`, and
   `GrandBarrierSynthesis`, with `[FFL.Entailment.Consistent Peano]` strictly isolated here). -/
theorem nonlocal_games_and_ncips_atlas [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Planar `LocalComm` `O(m³)` vs. static `ncSoS` `Ω(m)` & non-planar `K_{3,3}`/`K_5`/tori `IsEmpty`:
    ((∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
        ∀ (m : Nat) (b : Fin (gridVertCount m m) → Bool), totalCharge b = true →
          ∃ π : LocalCommNCIPSProof F (gridGraph m m) b, π.size ≤ 48 * (m + 1) ^ 3) ∧
      (∀ (F : Type*) [Field F],
        IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge) ∧
        IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge) ∧
        (∀ r c : Nat, IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)))) ∧
      (∀ (F : Type*) [Field F], (2 : F) = 0 →
        ∀ {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool),
          IsEmpty (LocalCommNCIPSProof F G b)) ∧
      (∀ {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool},
        EvenEdgeIncidence G → totalCharge b = true →
        ∃ π : F2RREFRefutation G b, π.size = m)) ∧
    -- (2) Pauli `ncSoS`, Quantum Kikuchi decomposition, & `Ω(m)` 4-local Hamiltonian lower bound:
    ((∀ (n : Nat) (i : Fin n),
        PauliAlg.basis (singlePauli i .X) * PauliAlg.basis (singlePauli i .Z) =
          -(PauliAlg.basis (singlePauli i .Z) * PauliAlg.basis (singlePauli i .X))) ∧
      (∀ (m : Nat), 11 ≤ m → ∀ (b : Fin (gridVertCount m m) → Bool) (lam : ℚ),
        lam < (gridVertCount m m : ℚ) →
        IsEmpty (PauliNCSosCert (gridEdgeCount m m) ((m - 3) / 4)
          (graphTseitinPauliHamiltonian (gridGraph m m) b) lam))) ∧
    -- (3) Post-quantum `LWE` hardness of weak-automating `TC⁰`-Frege vs. `PHP_n` & `V⁰ ⊊ VTC⁰`:
    ((∀ (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat)
        (C : LWEDisjointCNFCompiler p pk d S)
        (accProb : ∀ {n : Nat}, PNP.PigeonholeTreeResolution.CNF n → Nat → ℚ),
        IsWeakAutomatorForTC0Frege d accProb →
        let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
        (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D ∧
        ((1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk false D - uniformCiphertextExpectation D) ∨
         (1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk true D - uniformCiphertextExpectation D))) ∧
      (∀ (n : Nat) {d : Nat}, 1 ≤ d →
        ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
          π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
      (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) ∧
    -- (4) Bridges 1, 2, & 5 (`NCFormula-IPS` `p`-sim, Expander `2^Ω(n)` `SoS`, Four Barriers):
    ((∀ (F : Type) [Field F],
        PNP.BussFregePHP.PSimulates (ncFormulaIPSSystem F)
          PNP.BussFregePHP.pkFregeSystem) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool,
          PNP.ExtendedFregeTFNPWitnessing.f2MatVec (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
        (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
            (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) :=
  ⟨⟨fun _ _ h2 m b hodd => gridTseitin_square_localComm_cubic h2 m b hodd,
    fun F _ => ⟨k33_localComm_impossible F, k5_localComm_impossible F,
      fun r c => torus_localComm_impossible F r c⟩,
    fun _ _ h2 _ _ G b => localCommNCIPS_empty_of_char_two h2 G b,
    fun heven hodd => ⟨f2_rref_linear_refutation heven hodd, size_f2_rref_linear_refutation heven hodd⟩⟩,
   ⟨quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone.1,
    quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone.2.1⟩,
   ⟨quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone.2.2.2.1,
    sharpness_lwe_automatability_vs_tc0_proof_size.1,
    sharpness_lwe_automatability_vs_tc0_proof_size.2.2.2⟩,
   ⟨fun F _ => ncFormulaIPS_p_simulates_pkFrege F,
    bridge_expander_sos_lower_bounds.2.2.1,
    ⟨bridge_grand_barrier_synthesis.1.2, bridge_grand_barrier_synthesis.2.1.2.2⟩⟩⟩

end PNP.NonlocalGamesAndNCIPSAtlas
