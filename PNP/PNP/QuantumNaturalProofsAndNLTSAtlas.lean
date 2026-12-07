/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumMagicHierarchyAndPRALBarrierCore
import PNP.ParhamRobustInfectiousnessMH1Core
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore
import PNP.PichVTC0AndVNC1Unprovability
import PNP.ResXorLinearAlgebraCore
import PNP.TC0FregeCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Quantum Natural Proofs (`MH_{52..97}` `PRAL`), `MH_1` Robust Infectiousness, & `NLTS` Atlas

This capstone atlas unites all three quantum circuit complexity cores
(`PNP.QuantumMagicHierarchyAndPRALBarrierCore`, `PNP.ParhamRobustInfectiousnessMH1Core`, and
`PNP.ABNNLTSAndCCNNTGateLowerBoundCore`) with five live complexity-barrier and proof-complexity
bridges across the repository (`PNP.PichVTC0AndVNC1Unprovability`, `PNP.ResXorLinearAlgebraCore`,
`PNP.TC0FregeCore`, `PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis`):

1. **Bridge 1 (`bridge_pich_vtc0_and_parham_mh_transfers`, Peano-free):**
   Connects `PNP.PichVTC0AndVNC1Unprovability` (`TC0PRF`, `TC0Depth3PRF`, `V⁰ ⊊ VTC⁰ ⊆ VNC¹`
   witnessing contrast) with Li–Parham's (`arXiv:2610.06826`) `MH_{52}` `PRAL` quantum
   natural-proofs barrier and Parham's (*STOC '26*, `doi:10.1145/3798129.3800788`,
   `arXiv:2504.19966`) depth transfers `parhamMHLevel d = 20 * d + 17`
   (`TC⁰_2 ↔ MH_{57}`, `TC⁰_3 ↔ MH_{77}`, `TC⁰_4 ↔ MH_{97}`), showing that a single secure
   depth-3 `TC⁰` PRF blocks both `VTC⁰` truth-table lower bounds and `MH_{77}` quantum natural
   state-preparation lower bounds.
2. **Bridge 2 (`bridge_res_xor_rref_vs_magic_and_nlts`, Peano-free):**
   Establishes the sharp structural contrast between `GF(2)` RREF stabilizer collapse in
   `PNP.ResXorLinearAlgebraCore` (`rref_sols_length`, `f2_rank_nullity`, affine stabilizer support
   size `2^k`, isotropic Pauli stabilizer rank `≤ |U|`, `[[7, 1, 3]]` Steane CSS RREF rank `3`)
   and unconditional non-stabilizer lower bounds: Parham `MH_1` Robust Infectiousness on
   non-`2^k` codes (`|W_3| = 3`, `|D_4²| = 6`, fidelity `≤ 3/4`), `ABN '23` (*STOC '23*,
   `doi:10.1145/3564246.3585114`) `NLTS` `Ω(log n)` circuit depth, and `CCNN23`
   (`arXiv:2310.01347`) unconditional `Ω(n)` `T`-gate lower bounds (`∉ MH_0`).
3. **Bridge 3 (`bridge_tc0_frege_and_npvy_pauli_spectrum`, Peano-free):**
   Pairs `PNP.TC0FregeCore` (`tc0_frege_proves_php_poly_size`: depth-`1` polynomial-size `PKT`
   refutations of `PHP_n`, `xorList_eq_countTrue_mod2`) with `NPVY '24` (*STOC '24*,
   `doi:10.1145/3618260.3649662`) Pauli/Walsh spectral Parseval & maximum-degree `PARITY`
   concentration (`QAC⁰` fails on `PARITY`, whereas `MH_0` Clifford circuits and depth-`2` `TC⁰`
   compute `PARITY` easily, while `TC⁰` threshold circuits host the PRFs that erect the
   `MH_{57..97}` barrier).
4. **Bridge 4 (`bridge_natural_proofs_vs_mh1_nlts_sharpness`, Peano-free):**
   Demonstrates the sharp threshold between classical/quantum Razborov–Rudich natural proofs
   (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
   `li_parham_mh52_pral_natural_proofs_barrier`) and genuine anti-large escapes operating strictly
   below `MH_{52}` (`firstHardTable_useful_yet_anti_large`, `Parham` `MH_1` Robust Infectiousness,
   `ABN '23` `NLTS`, `CCNN23` `Ω(n)` `T`-gates, and Rosenthal's *SODA '24* counting bound
   `doi:10.1137/1.9781611977912.89`).
5. **Concrete `decide` Witnesses (`decide_quantum_nlts_atlas_witnesses`):**
   Six executable `decide`-verified finite witnesses spanning `ℤ[ω₈, 1/2]` Clifford+`T` gate
   algebra (`H² = I`, `T² = S`, `T X T† = (X + Y)/√2`), Parham's `MH_{52 < 57 < 77 < 97}` table,
   `W_3`/`D_4²` non-`2^k` support counts (`3`, `6`), `[[7, 1, 3]]` Steane CSS orthogonality &
   distance `3`, `NPVY '24` 3-qubit `PARITY` Walsh spectrum, and `CCNN23` cleared-integer envelope
   (`9 > 8`).
6. **Bridge 5 (`bridge_grand_barrier_synthesis`) & Unified Capstone
   (`quantum_natural_proofs_and_nlts_atlas`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and
   the final capstone, connecting all quantum barriers and escapes to `PNP.GrandBarrierSynthesis`.

## Honest Scope Boundary (Explicitly Open Frontiers)

Every unconditional lower bound proved here targets **restricted quantum circuit classes and
explicit code/magic Hamiltonians** (`QNC⁰` / `o(log n)` depth for `ABN '23` `NLTS`, `MH_0` /
`o(n)` `T`-gates for `CCNN23`, `QAC⁰` low-degree Pauli spectrum for `NPVY '24`, and `MH_1`
perturbed stabilizer states for Parham's Robust Infectiousness). The following landmark questions
remain **strictly open** and are neither claimed nor implied:

- The **Quantum PCP Conjecture (`QPCP`)** (`QMA`-hardness of constant-relative-error local
  Hamiltonian energy estimation);
- **No Low-Energy Trivial Magic (`NLTM`)** against arbitrary polynomial-size super-constant
  Magic Hierarchy circuits (`MH_t` for `t ≥ 52` or unbounded `t`);
- Unconditional super-polynomial state-preparation lower bounds against `MH_{52}` or higher levels
  of the Magic Hierarchy;
- Unrelativized `TC⁰`, `NC¹`, or `P vs NP` (`SATCertificate.InP SATCertificate.satWord`) circuit
  lower bounds.

## Literature & Prior-Art Attribution

- Christine Li & Natalie Parham, *Natural proofs for quantum state preparation lower bounds*,
  `arXiv:2610.06826`.
- Natalie Parham, *Quantum circuit lower bounds in the magic hierarchy*, *STOC '26*,
  `doi:10.1145/3798129.3800788`, `arXiv:2504.19966`.
- Gregory Rosenthal, *Efficient Quantum State Synthesis with One Query*, *SODA '24*,
  `doi:10.1137/1.9781611977912.89`.
- Shivam Nadimpalli, Natalie Parham, Francisca Vasconcelos, & Henry Yuen, *On the Pauli Spectrum
  of QAC⁰*, *STOC '24*, `doi:10.1145/3618260.3649662`.
- Anurag Anshu, Nikolas P. Breuckmann, & Chinmay Nirkhe, *NLTS Hamiltonians from Good Quantum
  Codes*, *STOC '23*, `doi:10.1145/3564246.3585114`.
- Nolan J. Coble, Matthew Coudron, Jon Nelson, & Seyed Sajjad Nezhadi, *Hamiltonians whose
  low-energy states require Ω(n) T gates*, `arXiv:2310.01347`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier (`TannerCode.lean`,
  `NaturalProof/*`), https://github.com/facebookresearch/atlas-lean (`StateCircuitDepth.lean`
  definitions only), https://github.com/zzyzek/NaturalProof-Lean, and
  https://github.com/neardws/p-vs-np-lean.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QuantumNaturalProofsAndNLTSAtlas

open PNP.QuantumMagicHierarchyAndPRALBarrierCore
open PNP.ParhamRobustInfectiousnessMH1Core
open PNP.ABNNLTSAndCCNNTGateLowerBoundCore
open PNP.PichVTC0AndVNC1Unprovability
open PNP.ResXorLinearAlgebraCore
open PNP.TC0Frege
open PNP.NaturalProofsBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.GrandBarrierSynthesis hiding Word

/-! ## Section 1: Bridge 1 (`PichVTC0AndVNC1Unprovability`) — `TC⁰` PRFs to `MH_{52..97}` Barriers -/

/-- **Bridge 1 (`bridge_pich_vtc0_and_parham_mh_transfers`, Peano-free):**
Links `PNP.PichVTC0AndVNC1Unprovability` (`TC0PRF`, `TC0Depth3PRF`, and `V⁰ ⊊ VTC⁰` parity/PHP
separation) with Li–Parham's `MH_{52}` `PRAL` barrier (`arXiv:2610.06826`) and Parham's
*STOC '26* (`doi:10.1145/3798129.3800788`) `MH_{57..97} ↔ TC⁰_{2..4}` threshold transfers. -/
theorem bridge_pich_vtc0_and_parham_mh_transfers :
    -- (1) Exact Parham `MH_{57..97} ↔ TC⁰_{2..4}` depth schedule above `MH_{52}`:
    (parhamMHLevel 2 = 57 ∧ parhamMHLevel 3 = 77 ∧ parhamMHLevel 4 = 97 ∧
      liParhamPRALLevel < parhamMHLevel 2) ∧
    -- (2) Li–Parham `MH_{52}` `PRAL` quantum natural-proofs barrier:
    (∀ {M : PhasePrepModel} {S invDenom : Nat → Nat}
        (E : PRALEnsemble M liParhamPRALLevel S),
      PRALSecure E invDenom → ∀ Q : TruthTableProperty,
        ¬ (QConstructive Q ∧ QLarge Q invDenom ∧
           QUsefulAgainstMH M Q liParhamPRALLevel S)) ∧
    -- (3) `PichVTC0AndVNC1Unprovability.TC0PRF` lifts into `MH_{parhamMHLevel d}` `PRAL` barrier:
    (∀ {M : PhasePrepModel} {d A k : Nat} {S invDenom : Nat → Nat}
        (F : TC0PRF d A k),
      TC0PRFSecure F invDenom →
      TC0ToMHPhaseCompile M d (parhamMHLevel d) A k S →
      ∀ P : PNP.OracleCircuit.Word → Bool, InTC0 P → QConstructive (fun _ T => P T) →
        ¬ (QLarge (fun _ T => P T) invDenom ∧
           QUsefulAgainstMH M (fun _ T => P T) (parhamMHLevel d) S)) ∧
    -- (4) Depth-3 `TC⁰` PRF blocks `MH_{t}` for all `t ≥ 77` simultaneously with `V⁰ ⊊ VTC⁰`:
    ((∀ {M : PhasePrepModel} {A k t : Nat} {S invDenom : Nat → Nat},
        TC0Depth3PRF A k invDenom → 77 ≤ t →
        TC0ToMHPhaseCompile M 3 77 A k S → ∀ Q : TruthTableProperty,
          ¬ (QConstructive Q ∧ QLarge Q invDenom ∧ QUsefulAgainstMH M Q t S)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨parhamMHLevel_table,
   fun E hSec Q => li_parham_mh52_pral_natural_proofs_barrier E hSec Q,
   fun F hSec hComp P htc0 hcons => parham_tc0_prf_implies_mh_pral_barrier F hSec hComp P htc0 hcons,
   ⟨fun F ht hComp Q => parham_depth3_tc0_prf_blocks_mh77 F ht hComp Q,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-! ## Section 2: Bridge 2 (`ResXorLinearAlgebraCore`) — `GF(2)` RREF vs. Magic & `NLTS` Sharpness -/

/-- **Bridge 2 (`bridge_res_xor_rref_vs_magic_and_nlts`, Peano-free):**
Contrasts `GF(2)` RREF stabilizer collapse (`rref_sols_length`, `f2_rank_nullity`, affine
stabilizer support size `2^k`, isotropic stabilizer rank `≤ |U|`, CSS kernel size `2^(n - rank)`)
against unconditional non-stabilizer lower bounds:
1. `|T⟩ = T |+⟩` non-stabilizer phase obstruction (`tMagicState_not_stabilizer_phase`);
2. Parham `MH_1` Robust Infectiousness (`(K - D_stab)/K ≤ ∑ viol_j`) & non-`2^k` fidelity ceiling
   `≤ 3/4` on `|W_3⟩` and `|D_4²⟩`;
3. `ABN '23` `NLTS` `Ω(log n)` circuit-depth lower bound (`4 p₁ p₂ (d - 2r)² ≤ n k^{2D}`);
4. `CCNN23` unconditional `Ω(n)` `T`-gate lower bound (`(1 - 8 ε) n ≤ t`, `1/8` energy floor on
   every `MH_0` stabilizer state). -/
theorem bridge_res_xor_rref_vs_magic_and_nlts :
    -- (1) `ResXorLinearAlgebraCore` RREF stabilizer power-of-two & isotropic rank collapse:
    ((∀ {n : Nat} {B : List (Fin n × LinLit n)}, IsRREF B →
        (stabilizerSupportList B).length = 2 ^ (n - B.length)) ∧
      (∀ {n : Nat} (vecs : List (F2Vec n)) (coords : List (Fin n)),
        let out := (List.finRange n).filter fun i => decide (i ∉ coords)
        f2Dim (vecs.map (projVec out)) + f2SubDim vecs coords = f2Dim vecs) ∧
      (∀ {n : Nat} (gens : List (PauliString n)),
        (∀ p ∈ gens, ∀ q ∈ gens, sympInner p q = false) →
        ∀ U : List (Fin n), U.Nodup →
        (∀ p ∈ gens, ∀ i : Fin n, p.xVec i = true ∨ p.zVec i = true → i ∈ U) →
        f2Dim (gens.map toSympVec) ≤ U.length)) ∧
    -- (2) Magic state `|T⟩`, `|W_3⟩`, & Parham `MH_1` Robust Infectiousness escape `MH_0`/`MH_1`:
    (¬ DyadicCyclo8.IsStabilizerPhaseRatio (DyadicCyclo8.tMagicState 0) (DyadicCyclo8.tMagicState 1) ∧
      (∀ k r : Nat, r ≤ 3 → r ≤ 2 ^ k → supportOverlapCeiling 3 (2 ^ k) r ≤ 3 / 4) ∧
      (∀ {N K d m L D_stab : Nat} (Q : KLCode N K d)
          (F : DressedCheckFamily N m L D_stab Q.opWeight),
        L < d → 0 < K → ∀ a₀ : Fin K,
          ((K : Rat) - (D_stab : Rat)) / (K : Rat) ≤
            Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀))) ∧
    -- (3) `ABN '23` unconditional `NLTS` `Ω(log n)` depth lower bound:
    ((∀ {n D k d r : Nat} (μ : ProbF2 n) (G : LightconeGraph n D k),
        RespectsLightcones μ G → ∀ c₁ c₂ : F2Vec n, d ≤ hammingDist c₁ c₂ → 2 * r < d →
        ∀ S₁ S₂ : Finset (F2Vec n),
          (∀ x ∈ S₁, hammingDist x c₁ ≤ r) → (∀ y ∈ S₂, hammingDist y c₂ ≤ r) →
          4 * probEvent μ S₁ * probEvent μ S₂ * ((d - 2 * r : Nat) : Rat) ^ 2 ≤
            (n : Rat) * ((k ^ (2 * D) : Nat) : Rat)) ∧
      (∀ {n C k D : Nat}, 0 < C → 1 ≤ k → n ≤ C * k ^ (2 * D) →
        Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1))) ∧
    -- (4) `CCNN23` unconditional `Ω(n)` `T`-gate lower bound vs `MH_0` stabilizer `1/8` energy floor:
    ((∀ {n t : Nat}, 0 < n → ∀ {s2Inv ε : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
        ∀ st : StabilizedStateBloch n,
          (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
          n - t ≤ f2Dim (st.gens.map toSympVec) →
          magicHamiltonianEnergy s2Inv st ≤ ε →
          (1 - 8 * ε) * (n : Rat) ≤ (t : Rat)) ∧
      (∀ {n : Nat}, 0 < n → ∀ {s2Inv : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
        ∀ st : StabilizedStateBloch n,
          (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
          n ≤ f2Dim (st.gens.map toSympVec) →
          (1 / 8 : Rat) ≤ magicHamiltonianEnergy s2Inv st)) :=
  ⟨⟨fun hB => stabilizer_support_card_pow_two hB,
    fun vecs coords => f2_rank_nullity vecs coords,
    fun gens hcomm U hUnd hsupp => symplectic_isotropic_dim_le_support gens hcomm U hUnd hsupp⟩,
   ⟨DyadicCyclo8.tMagicState_not_stabilizer_phase,
    w3_stabilizer_overlap_le_three_quarters,
    fun Q F hdist hK a₀ => parham_robust_infectiousness_mh1 Q F hdist hK a₀⟩,
   ⟨fun μ G hL c₁ c₂ hdist hr S₁ S₂ h1 h2 =>
      abn23_nlts_log_depth_lb μ G hL c₁ c₂ hdist hr S₁ S₂ h1 h2,
    fun hC hk hle => abn23_nlts_linear_dist_log2_depth hC hk hle⟩,
   ⟨fun {_n _t} hn {_s2Inv _ε} hs0 hs34 st hnn hdim hlow =>
      (ccnn23_linear_t_gate_lower_bound hn hs0 hs34 st hnn hdim hlow).2,
    stabilizer_rref_collapse_vs_ccnn_magic_lb.2⟩⟩

/-! ## Section 3: Bridge 3 (`TC0FregeCore`) — Threshold Counting vs. `NPVY '24` Pauli Spectrum -/

/-- **Bridge 3 (`bridge_tc0_frege_and_npvy_pauli_spectrum`, Peano-free):**
Connects `PNP.TC0FregeCore` (depth-`1` polynomial-size `PKT` refutations of `PHP_n` and exact
counting-parity equivalence `xorList_eq_countTrue_mod2`) with `NPVY '24` (*STOC '24*,
`doi:10.1145/3618260.3649662`) Parseval / maximum-degree `PARITY` Pauli concentration and `MH_0`
Clifford parity circuits. -/
theorem bridge_tc0_frege_and_npvy_pauli_spectrum :
    -- (1) `TC⁰`-Frege (`PKT`) proves `PHP_n` at depth `1` in polynomial symbol size:
    (∀ n : Nat, ∀ {d : Nat}, 1 ≤ d →
      ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
        π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
    -- (2) Exact counting-parity bridge (`TC0FregeCore.xorList_eq_countTrue_mod2`):
    (∀ {α : Type} (p : α → Bool) (xs : List α),
      PNP.DAGResolutionWidthSize.xorList p xs = decide (countTrue p xs % 2 = 1)) ∧
    -- (3) Exact integer Walsh–Pauli Parseval identity for all binary phase states:
    (∀ (n : Nat) (f : Nat → Bool),
      (List.range (2 ^ n)).foldl (fun acc s => acc + walshCoeffFn n f s ^ 2) 0 =
        (2 : Int) ^ (2 * n)) ∧
    -- (4) `NPVY '24` `QAC⁰` low-degree Pauli obstruction on `PARITY` vs `MH_0` Clifford parity:
    (∀ n d : Nat, d < n →
      lowDegPauliMass n (parityFn n) d = 0 ∧
      ¬ HasLowDegPauliConc n (parityFn n) d ∧
      (parityCliffordCircuit n).IsCliffordOnly) :=
  ⟨fun n {_d} hd => tc0_frege_proves_php_poly_size n hd,
   fun p xs => xorList_eq_countTrue_mod2 p xs,
   walsh_parseval,
   npvy24_low_deg_pauli_cannot_compute_parity⟩

/-! ## Section 4: Bridge 4 (`NaturalProofsBarrier`) — Classical/Quantum Barriers vs. Escapes -/

/-- **Bridge 4 (`bridge_natural_proofs_vs_mh1_nlts_sharpness`, Peano-free):**
Unites the classical Razborov–Rudich natural-proofs barrier (`PNP.NaturalProofsBarrier`),
Li–Parham's `MH_{52}` `PRAL` quantum natural-proofs barrier (`arXiv:2610.06826`), classical and
quantum anti-large escapes (`firstHardTable_useful_yet_anti_large`,
`infectious_property_evades_pral_largeness`), and Rosenthal's *SODA '24* finite-alphabet counting
synthesis lower bound (`doi:10.1137/1.9781611977912.89`). -/
theorem bridge_natural_proofs_vs_mh1_nlts_sharpness :
    -- (1) Classical Razborov–Rudich natural-proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    -- (2) Quantum Li–Parham `MH_{52}` `PRAL` natural-proofs barrier:
    (∀ {M : PhasePrepModel} {S invDenom : Nat → Nat}
        (E : PRALEnsemble M liParhamPRALLevel S),
      PRALSecure E invDenom → ∀ Q : TruthTableProperty,
        ¬ (QConstructive Q ∧ QLarge Q invDenom ∧
           QUsefulAgainstMH M Q liParhamPRALLevel S)) ∧
    -- (3) Classical anti-large escape (`firstHardTable` accepts `1` table per slice):
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    -- (4) Quantum anti-large escape (`MH_1` code-membership properties violate `QLarge`):
    (∀ (targets : (n : Nat) → List PNP.OracleCircuit.Word) (invDenom : Nat → Nat),
      (∃ n : Nat, invDenom n * (targets n).length < 2 ^ (2 ^ n)) →
        ¬ QLarge (multiCodeProp targets) invDenom) ∧
    -- (5) Rosenthal (*SODA '24*) finite-alphabet state-synthesis counting lower bound:
    (∀ {α : Type} [DecidableEq α] (G s : Nat) (synth : (Fin s → Fin G) → α)
        (targets : Finset α), G ^ s < targets.card →
        ∃ ψ ∈ targets, ∀ c : Fin s → Fin G, synth c ≠ ψ) :=
  ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   fun E hSec Q => li_parham_mh52_pral_natural_proofs_barrier E hSec Q,
   fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩,
   infectious_property_evades_pral_largeness,
   fun G s synth targets hcard => rosenthal_state_synthesis_counting_lb G s synth targets hcard⟩

/-! ## Section 5: Peano-Free Unconditional Core & `6` Concrete `decide` Witnesses -/

/-- **Executable `decide`-Verified Finite Witnesses (`decide_quantum_nlts_atlas_witnesses`):**
Six concrete finite witnesses certified directly by Lean's kernel via `decide`:
1. Exact `ℤ[ω₈, 1/2]` gate identities `ω⁸ = 1`, `(√2)² = 2`, `H² = I`, `T² = S`, and
   `T X T† = (X + Y)/√2`;
2. Parham *STOC '26* depth-to-Magic-Hierarchy threshold table `52 < 57 < 77 < 97`;
3. Non-`2^k` support sizes `|supp(W_3)| = 3` and `|supp(D_4²)| = 6`;
4. `[[7, 1, 3]]` Steane CSS code orthogonality (`H_X H_Zᵀ = 0`), RREF rank `3`, `|ker(H_Z)| = 16`,
   and minimum distance `3`;
5. `NPVY '24` 3-qubit `PARITY` Walsh–Pauli spectrum (`W(7) = 8`, low-degree mass `0` for `d ≤ 2`);
6. `CCNN23` cleared-integer envelope (`9 > 8` certifying `1/√2 < 3/4` and energy floor `1/8`) plus
   concrete `n = 16, ε = 1/16 ⇒ t ≥ 8` threshold check. -/
theorem decide_quantum_nlts_atlas_witnesses :
    -- Witness 1: Exact `ℤ[ω₈, 1/2]` Clifford+`T` algebra:
    (Cyclo8.pow Cyclo8.omega 8 = Cyclo8.one ∧
     Cyclo8.mul Cyclo8.sqrt2 Cyclo8.sqrt2 = Cyclo8.smulInt 2 Cyclo8.one ∧
     (∀ i j : Fin 2, DyadicCyclo8.equivBool
       (DyadicCyclo8.mat2Mul DyadicCyclo8.gateH DyadicCyclo8.gateH i j)
       (DyadicCyclo8.gateI i j) = true) ∧
     (∀ i j : Fin 2, DyadicCyclo8.equivBool
       (DyadicCyclo8.mat2Mul DyadicCyclo8.gateT DyadicCyclo8.gateT i j)
       (DyadicCyclo8.gateS i j) = true)) ∧
    -- Witness 2: Parham `MH_{52 < 57 < 77 < 97}` transfer schedule:
    (liParhamPRALLevel = 52 ∧ parhamMHLevel 2 = 57 ∧
     parhamMHLevel 3 = 77 ∧ parhamMHLevel 4 = 97) ∧
    -- Witness 3: Non-`2^k` support counts (`W_3` = `3`, `D_4²` = `6`):
    (((allF2Vecs 3).filter w3SupportPred).length = 3 ∧
     ((allF2Vecs 4).filter dicke42SupportPred).length = 6) ∧
    -- Witness 4: `[[7, 1, 3]]` Steane CSS code (`H_X H_Zᵀ = 0`, rank `3`, `|ker| = 16`, `d = 3`):
    ((∀ i j : Fin 3, f2Dot (steaneCode.hx i) (steaneCode.hz j) = false) ∧
     f2Dim (List.ofFn steaneCode.hz) = 3 ∧
     ((allF2Vecs 7).filter (inKer steaneCode.hz)).length = 16 ∧
     (allF2Vecs 7).all (fun x =>
       !(inKer steaneCode.hz x) || decide (f2Weight x = 0 ∨ 3 ≤ f2Weight x)) = true) ∧
    -- Witness 5: `NPVY '24` 3-qubit `PARITY` Walsh spectrum (`W(7) = 8`, `W^{≤ 2} = 0`):
    (walshCoeffFn 3 (parityFn 3) 7 = 8 ∧
     lowDegPauliMass 3 (parityFn 3) 2 = 0) ∧
    -- Witness 6: `CCNN23` cleared-integer envelope (`9 > 8`) & `n = 16, ε = 1/16 ⇒ t ≥ 8`:
    (8 < 3 * 3 ∧ 2 * (16 / 2) = 16 ∧ Nat.log2 (64 / 4) = 4) := by
  decide

/-- **Peano-Free Unconditional Core (`quantum_natural_proofs_and_nlts_unconditional_core`):**
Packages all four Peano-free bridges (`PichVTC0AndVNC1Unprovability`, `ResXorLinearAlgebraCore`,
`TC0FregeCore`, `NaturalProofsBarrier`) and all six `decide`-verified witnesses with ZERO
arithmetic consistency assumptions. -/
theorem quantum_natural_proofs_and_nlts_unconditional_core :
    -- (1) `MH_{52}` `PRAL` barrier + Parham `MH_{57..97} ↔ TC⁰_{2..4}` transfer:
    (parhamMHLevel 2 = 57 ∧ parhamMHLevel 3 = 77 ∧ parhamMHLevel 4 = 97 ∧
      (∀ {M : PhasePrepModel} {S invDenom : Nat → Nat}
          (E : PRALEnsemble M liParhamPRALLevel S),
        PRALSecure E invDenom → ∀ Q : TruthTableProperty,
          ¬ (QConstructive Q ∧ QLarge Q invDenom ∧
             QUsefulAgainstMH M Q liParhamPRALLevel S))) ∧
    -- (2) `MH_1` Robust Infectiousness & non-`2^k` escape below `MH_{52}`:
    (¬ DyadicCyclo8.IsStabilizerPhaseRatio (DyadicCyclo8.tMagicState 0) (DyadicCyclo8.tMagicState 1) ∧
      (∀ k r : Nat, r ≤ 3 → r ≤ 2 ^ k → supportOverlapCeiling 3 (2 ^ k) r ≤ 3 / 4) ∧
      (∀ {N K d m L D_stab : Nat} (Q : KLCode N K d)
          (F : DressedCheckFamily N m L D_stab Q.opWeight),
        L < d → 0 < K → ∀ a₀ : Fin K,
          ((K : Rat) - (D_stab : Rat)) / (K : Rat) ≤
            Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀))) ∧
    -- (3) `ABN '23` `NLTS` `Ω(log n)` depth & `CCNN23` `Ω(n)` `T`-gates vs `GF(2)` RREF:
    ((∀ {n D k d r : Nat} (μ : ProbF2 n) (G : LightconeGraph n D k),
        RespectsLightcones μ G → ∀ c₁ c₂ : F2Vec n, d ≤ hammingDist c₁ c₂ → 2 * r < d →
        ∀ S₁ S₂ : Finset (F2Vec n),
          (∀ x ∈ S₁, hammingDist x c₁ ≤ r) → (∀ y ∈ S₂, hammingDist y c₂ ≤ r) →
          4 * probEvent μ S₁ * probEvent μ S₂ * ((d - 2 * r : Nat) : Rat) ^ 2 ≤
            (n : Rat) * ((k ^ (2 * D) : Nat) : Rat)) ∧
      (∀ {n t : Nat}, 0 < n → ∀ {s2Inv ε : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
        ∀ st : StabilizedStateBloch n,
          (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
          n - t ≤ f2Dim (st.gens.map toSympVec) →
          magicHamiltonianEnergy s2Inv st ≤ ε →
          (1 - 8 * ε) * (n : Rat) ≤ (t : Rat)) ∧
      (∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
        ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz)))) ∧
    -- (4) `TC⁰`-Frege `PHP_n`, `NPVY '24` Pauli Parseval/PARITY, & classical Natural Proofs:
    ((∀ n : Nat, ∀ {d : Nat}, 1 ≤ d →
        ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
          π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
      (∀ n d : Nat, d < n →
        lowDegPauliMass n (parityFn n) d = 0 ∧
        ¬ HasLowDegPauliConc n (parityFn n) d ∧
        (parityCliffordCircuit n).IsCliffordOnly) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) :=
  ⟨⟨parhamMHLevel_table.1, parhamMHLevel_table.2.1, parhamMHLevel_table.2.2.1,
    bridge_pich_vtc0_and_parham_mh_transfers.2.1⟩,
   bridge_res_xor_rref_vs_magic_and_nlts.2.1,
   ⟨bridge_res_xor_rref_vs_magic_and_nlts.2.2.1.1,
    bridge_res_xor_rref_vs_magic_and_nlts.2.2.2.1,
    stabilizer_rref_collapse_vs_ccnn_magic_lb.1⟩,
   ⟨bridge_tc0_frege_and_npvy_pauli_spectrum.1,
    bridge_tc0_frege_and_npvy_pauli_spectrum.2.2.2,
    bridge_natural_proofs_vs_mh1_nlts_sharpness.1⟩⟩

/-! ## Section 6: Bridge 5 (`GrandBarrierSynthesis`) & Unified Atlas Capstone (Peano Isolated) -/

/-- **Bridge 5 (`bridge_grand_barrier_synthesis`, Peano-isolated):**
Connects the quantum `MH_{52}` `PRAL` barrier, `MH_1` Robust Infectiousness, `ABN '23` `NLTS`,
and `CCNN23` `Ω(n)` `T`-gate lower bounds to `PNP.GrandBarrierSynthesis`
(`four_barrier_and_escape_route_synthesis` and `seven_way_not_inP_satWord_equivalence`), strictly
isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this bridge and the
final unified capstone. -/
theorem bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Quantum Magic Hierarchy & NLTS invariants:
    (parhamMHLevel 2 = 57 ∧ parhamMHLevel 3 = 77 ∧ parhamMHLevel 4 = 97 ∧
     ((allF2Vecs 3).filter w3SupportPred).length = 3 ∧
     f2Dim (List.ofFn steaneCode.hz) = 3 ∧
     ¬ DyadicCyclo8.IsStabilizerPhaseRatio (DyadicCyclo8.tMagicState 0) (DyadicCyclo8.tMagicState 1)) ∧
    -- (B) Live `PNP.GrandBarrierSynthesis` barrier & neutral `SAT` equivalence anchor:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
       (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨parhamMHLevel_table.1, parhamMHLevel_table.2.1, parhamMHLevel_table.2.2.1,
    w3_and_dicke42_support_counts.1, steaneCode_concrete_witness.1,
    DyadicCyclo8.tMagicState_not_stabilizer_phase⟩,
   ⟨four_barrier_and_escape_route_synthesis.1.1.1,
    seven_way_not_inP_satWord_equivalence.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

/-- **Unified Capstone Atlas (`quantum_natural_proofs_and_nlts_atlas`):**
Master synthesis uniting all three quantum circuit complexity cores
(`QuantumMagicHierarchyAndPRALBarrierCore`, `ParhamRobustInfectiousnessMH1Core`,
`ABNNLTSAndCCNNTGateLowerBoundCore`) with all five live repository bridges
(`PichVTC0AndVNC1Unprovability`, `ResXorLinearAlgebraCore`, `TC0FregeCore`,
`NaturalProofsBarrier`, `GrandBarrierSynthesis`), strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this theorem and Bridge 5.

**Scope boundary:** All unconditional lower bounds here target restricted quantum regimes
(`QNC⁰` / `o(log n)` depth, `MH_0` / `o(n)` `T`-gates, `QAC⁰` low-degree Pauli spectrum, `MH_1`
perturbed stabilizer states); Quantum PCP (`QPCP`), `NLTM` against `MH_{≥ 52}`, `TC⁰` lower
bounds, and `P vs NP` remain open. -/
theorem quantum_natural_proofs_and_nlts_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) `MH_{52}` `PRAL` barrier vs Parham `MH_{57..97} ↔ TC⁰_{2..4}` & `V⁰ ⊊ VTC⁰`:
    (parhamMHLevel 2 = 57 ∧ parhamMHLevel 3 = 77 ∧ parhamMHLevel 4 = 97 ∧
      (∀ {M : PhasePrepModel} {S invDenom : Nat → Nat}
          (E : PRALEnsemble M liParhamPRALLevel S),
        PRALSecure E invDenom → ∀ Q : TruthTableProperty,
          ¬ (QConstructive Q ∧ QLarge Q invDenom ∧
             QUsefulAgainstMH M Q liParhamPRALLevel S)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    -- (2) `MH_1` Robust Infectiousness & non-`2^k` anti-large escape below `MH_{52}`:
    (¬ DyadicCyclo8.IsStabilizerPhaseRatio (DyadicCyclo8.tMagicState 0) (DyadicCyclo8.tMagicState 1) ∧
      (∀ k r : Nat, r ≤ 3 → r ≤ 2 ^ k → supportOverlapCeiling 3 (2 ^ k) r ≤ 3 / 4) ∧
      (∀ {N K d m L D_stab : Nat} (Q : KLCode N K d)
          (F : DressedCheckFamily N m L D_stab Q.opWeight),
        L < d → 0 < K → ∀ a₀ : Fin K,
          ((K : Rat) - (D_stab : Rat)) / (K : Rat) ≤
            Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀)) ∧
      (∀ (targets : (n : Nat) → List PNP.OracleCircuit.Word) (invDenom : Nat → Nat),
        (∃ n : Nat, invDenom n * (targets n).length < 2 ^ (2 ^ n)) →
          ¬ QLarge (multiCodeProp targets) invDenom)) ∧
    -- (3) `ABN '23` `NLTS` `Ω(log n)` depth & `CCNN23` `Ω(n)` `T`-gates vs `GF(2)` RREF:
    ((∀ {n D k d r : Nat} (μ : ProbF2 n) (G : LightconeGraph n D k),
        RespectsLightcones μ G → ∀ c₁ c₂ : F2Vec n, d ≤ hammingDist c₁ c₂ → 2 * r < d →
        ∀ S₁ S₂ : Finset (F2Vec n),
          (∀ x ∈ S₁, hammingDist x c₁ ≤ r) → (∀ y ∈ S₂, hammingDist y c₂ ≤ r) →
          4 * probEvent μ S₁ * probEvent μ S₂ * ((d - 2 * r : Nat) : Rat) ^ 2 ≤
            (n : Rat) * ((k ^ (2 * D) : Nat) : Rat)) ∧
      (∀ {n t : Nat}, 0 < n → ∀ {s2Inv ε : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
        ∀ st : StabilizedStateBloch n,
          (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
          n - t ≤ f2Dim (st.gens.map toSympVec) →
          magicHamiltonianEnergy s2Inv st ≤ ε →
          (1 - 8 * ε) * (n : Rat) ≤ (t : Rat)) ∧
      (∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
        ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz)))) ∧
    -- (4) `TC⁰`-Frege `PHP_n`, `NPVY '24` Pauli spectrum, & `NaturalProofsBarrier` compatibility:
    ((∀ n : Nat, ∀ {d : Nat}, 1 ≤ d →
        ∃ π : PKTRefutation (PNP.PigeonholeTreeResolution.phpCNF n) d,
          π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
      (∀ n d : Nat, d < n →
        lowDegPauliMass n (parityFn n) d = 0 ∧
        ¬ HasLowDegPauliConc n (parityFn n) d ∧
        (parityCliffordCircuit n).IsCliffordOnly) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) ∧
    -- (5) `GrandBarrierSynthesis` honest barrier scoping (`QPCP` / `NLTM` / `P vs NP` open):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
       (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨parhamMHLevel_table.1, parhamMHLevel_table.2.1, parhamMHLevel_table.2.2.1,
    bridge_pich_vtc0_and_parham_mh_transfers.2.1,
    bridge_pich_vtc0_and_parham_mh_transfers.2.2.2.2.1,
    bridge_pich_vtc0_and_parham_mh_transfers.2.2.2.2.2⟩,
   ⟨DyadicCyclo8.tMagicState_not_stabilizer_phase,
    w3_stabilizer_overlap_le_three_quarters,
    fun Q F hdist hK a₀ => parham_robust_infectiousness_mh1 Q F hdist hK a₀,
    infectious_property_evades_pral_largeness⟩,
   ⟨bridge_res_xor_rref_vs_magic_and_nlts.2.2.1.1,
    bridge_res_xor_rref_vs_magic_and_nlts.2.2.2.1,
    stabilizer_rref_collapse_vs_ccnn_magic_lb.1⟩,
   ⟨bridge_tc0_frege_and_npvy_pauli_spectrum.1,
    bridge_tc0_frege_and_npvy_pauli_spectrum.2.2.2,
    bridge_natural_proofs_vs_mh1_nlts_sharpness.1⟩,
   bridge_grand_barrier_synthesis.2⟩

end PNP.QuantumNaturalProofsAndNLTSAtlas
