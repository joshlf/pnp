/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McN66DeterministicMullerCore
import PNP.McN66DeterminizationCore
import PNP.McN66OmegaAcceptanceHierarchyTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: McNaughton (1966) Determinization of `ω`-Automata and the Muller–Parity Hierarchy

This capstone atlas assembles the three McNaughton (1966) modules
(`PNP.McN66DeterministicMullerCore`, `PNP.McN66DeterminizationCore`,
`PNP.McN66OmegaAcceptanceHierarchyTheorem`) and connects them through five live cross-module
bridges across the formal-languages, computability, alternation, and complexity-barrier
infrastructure of this repository:

1. **Finite-Word DFAs to `ω`-Regular `DMA`s (`mcn66_finite_automata_omega_power_bridge`):**
   Bridges `PNP.FiniteAutomata`, proving that for any two explicit finite word lists
   `wordsU, wordsV : List (List α)`, the `ω`-concatenation `wordsU · (wordsV)^ω` compiled via
   `FiniteAutomata.compile` is constructively recognized by a deterministic Muller automaton
   (`DMA`), and lifting `FiniteAutomata.diagonalDFA` (`FiniteDiagonal.language run p`) directly
   into `DMA`-recognizable `ω`-languages.
2. **Decidable `DMA` Emptiness & Equivalence vs. Arithmetical Proof Predicates
   (`mcn66_decidable_dma_vs_peano_proof_bridge`):**
   Bridges `PNP.ComputablePeanoProof`, juxtaposing the computable SCC emptiness and equivalence
   deciders `decideDMAEmpty` and `decideDMAEquiv` (with ultimately periodic witness extraction)
   against primitive-recursive Peano proof verification (`primrecPred_proof_peano`,
   `primrecPred_badCode`).
3. **Deterministic Muller/Parity Acceptance vs. CKS Alternating Hierarchy
   (`mcn66_dma_parity_vs_cks_alternation_bridge`):**
   Bridges `PNP.CKSAPTimeEqPSPACETheorem`, placing deterministic Muller/Parity `ω`-automata
   (`DMA = DPA = DRA = DSA = NBW`, `LAR` parity reduction, and finite-state SCC emptiness)
   alongside Chandra–Kozen–Stockmeyer's alternating complexity equivalences (`APTIME = PSPACE`,
   `ALOGSPACE = P`, `APSPACE = EXPTIME`).
4. **Decidable `DMA`/`DPA` Emptiness vs. `PSPACE`-Complete `OracleQBF`
   (`mcn66_dma_vs_self_reducible_qbf_bridge`):**
   Bridges `PNP.SelfReduciblePSPACE`, contrasting computable deterministic `ω`-automaton
   emptiness/equivalence and strict `DBW`/`DCA` separations against `qbfWord_primrec`,
   `bstarQBF_collapsing`, and the impossibility of uniform polynomial-time QBF-collapsing oracle
   solvers (`no_uniform_qbf_collapsing_solver`).
5. **Grand Barrier Synthesis (`mcn66_muller_determinization_grand_atlas`):**
   Bridges `PNP.GrandBarrierSynthesis`, uniting McNaughton's 1966 determinization theorem
   (`NBW = DMA = DPA = DRA = DSA = ω-Regular`), strict `DBW`/`DCA` separations, computable
   emptiness/equivalence with concrete kernel-verified witnesses, and the repository's
   four-barrier synthesis and seven-way `¬ InP satWord` equivalence.

## Prior Art and Honest Scope

- **Prior-art credit:** Formalizations of `ω`-automata, Büchi complementation, and Safra/Muller
  determinization exist in the Isabelle/HOL Archive of Formal Proofs (`Omega_Automata`,
  `Buchi_Complementation`) and in Coq `ω`-automata developments. This development provides a
  self-contained Lean 4 formalization of McNaughton's 1966 theorem (`NBW = DMA`), the full
  five-way equivalence `DMA = DPA = DRA = DSA = NBW` via Latest Appearance Records (`LAR`),
  `ω`-regular `⋃ U_i · V_i^ω` decomposition, decidable SCC-based emptiness and equivalence with
  ultimately periodic witnesses, strict `DBW`/`DCA` separations, and live bridges to the
  repository's finite-automata, arithmetic, alternation, `QBF`, and barrier modules.
- **Honest scope on determinization complexity:** McNaughton's original 1966 construction
  incurs doubly-exponential worst-case state blowup (`2^{2^{O(n)}}`). For the constructive
  `NBW → DMA` direction (`safraDMA` in `PNP.McN66DeterminizationCore`), this formalization uses
  a flat labeled subset-tree construction in the Safra style over the bounded name pool
  `Fin (2 * |Q| + 1)`, avoiding doubly-exponential state blowup while still formalizing the
  `ω`-regular decomposition `L(A) = ⋃ U_i · V_i^ω` alongside it. Similarly, the `LAR` compiler
  `dmaToDPA` incurs the standard `|Q|! · |Q|` factorial blowup in compiling arbitrary Muller
  tables to min-priority parity conditions.

## References

- Robert McNaughton (1966), *Testing and generating infinite sequences by a finite automaton*,
  Information and Control 9(5):521–530 (`doi:10.1016/s0019-9958(66)80013-x`).
- Shmuel Safra (1988), *On the complexity of `ω`-automata*, Proc. 29th IEEE FOCS, pp. 319–327.
- Yuri Gurevich and Leo Harrington (1982), *Trees, automata, and games*, Proc. 14th ACM STOC,
  pp. 60–65.
- Andrzej W. Mostowski (1984), *Regular expressions for infinite trees and a standard form of
  automata*, Computation Theory, LNCS 208, pp. 157–168.
-/

namespace PNP
namespace MullerDeterminizationMcNaughton66Atlas

open McN66DeterministicMullerCore
open McN66DeterminizationCore
open McN66OmegaAcceptanceHierarchyTheorem
open FiniteAutomata
open ComputablePeanoProof
open CKSAPTimeEqPSPACETheorem
open SelfReduciblePSPACE
open GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: `PNP.FiniteAutomata` Finite-Word DFAs to `DMA`-Recognizable `ω`-Languages -/

/-- **Live Bridge 1 (`mcn66_finite_automata_omega_power_bridge`):**
Connects `PNP.FiniteAutomata.compile` and `PNP.FiniteAutomata.diagonalDFA` directly to
McNaughton's `DMA` and `DPA` recognizability:
1. For any two finite word lists `wordsU, wordsV : List (List α)`, the `ω`-language
   `{u ∈ wordsU} · {v ∈ wordsV}^ω` is constructively recognized by a `DMA` and by a `DPA`.
2. For any `FiniteDiagonal.Runs` and parameter `p`, the finite diagonal language
   `FiniteDiagonal.language run p` lifted to `U · U^ω` is `DMA`-recognizable without extra
   regularity hypotheses. -/
theorem mcn66_finite_automata_omega_power_bridge :
    (∀ {α : Type} [DecidableEq α] (wordsU wordsV : List (List α)),
      IsDMARecognizable (omegaCatLang {u | u ∈ wordsU} (omegaPower {v | v ∈ wordsV})) ∧
      IsDPARecognizable (omegaCatLang {u | u ∈ wordsU} (omegaPower {v | v ∈ wordsV}))) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      IsDMARecognizable
        (omegaCatLang {u | PNP.FiniteDiagonal.language run p u = true}
          (omegaPower {v | PNP.FiniteDiagonal.language run p v = true}))) := by
  constructor
  · intro α _ wordsU wordsV
    have hU : (FiniteAutomata.compile wordsU).accepts = {u | u ∈ wordsU} := by
      ext u
      exact FiniteAutomata.compile_accepts wordsU u
    have hV : (FiniteAutomata.compile wordsV).accepts = {v | v ∈ wordsV} := by
      ext v
      exact FiniteAutomata.compile_accepts wordsV v
    have hdma : IsDMARecognizable
        (omegaCatLang {u | u ∈ wordsU} (omegaPower {v | v ∈ wordsV})) := by
      rw [← hU, ← hV]
      classical
      exact dfaCatOmegaPower_to_dma (FiniteAutomata.compile wordsU) (FiniteAutomata.compile wordsV)
    exact ⟨hdma, isDMARecognizable_to_dpa hdma⟩
  · intro run p
    have hD : (FiniteAutomata.diagonalDFA run p).accepts =
        {u | PNP.FiniteDiagonal.language run p u = true} := by
      ext u
      exact FiniteAutomata.diagonalDFA_accepts run p u
    rw [← hD]
    classical
    exact dfaCatOmegaPower_to_dma
      (FiniteAutomata.diagonalDFA run p) (FiniteAutomata.diagonalDFA run p)

/-! ## Bridge 2: Decidable `DMA` Emptiness & Equivalence vs. `PNP.ComputablePeanoProof` -/

/-- **Live Bridge 2 (`mcn66_decidable_dma_vs_peano_proof_bridge`):**
Juxtaposes the decidable `DMA` emptiness and equivalence procedures (`decideDMAEmpty`,
`decideDMAEquiv`, and ultimately periodic witness extraction `dma_nonempty_iff_periodic`)
against primitive-recursive Peano proof verification (`primrecPred_proof_peano`,
`primrecPred_badCode`) from `PNP.ComputablePeanoProof`. -/
theorem mcn66_decidable_dma_vs_peano_proof_bridge :
    (∀ {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q] (A : DMA α Q),
      (decideDMAEmpty A = true ↔ A.accepts = ∅) ∧
      (A.accepts.Nonempty ↔
        ∃ (u c : List α) (hc : 0 < c.length), A.Accepts (omegaConcat u (periodicWord c hc)))) ∧
    (∀ {α Q₁ Q₂ : Type} [Fintype α] [Fintype Q₁] [DecidableEq Q₁]
        [Fintype Q₂] [DecidableEq Q₂] (A₁ : DMA α Q₁) (A₂ : DMA α Q₂),
      decideDMAEquiv A₁ A₂ = true ↔ A₁.accepts = A₂.accepts) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨fun A => ⟨decideDMAEmpty_iff A, dma_nonempty_iff_periodic A⟩,
   fun A₁ A₂ => decideDMAEquiv_iff A₁ A₂,
   ComputablePeanoProof.primrecPred_proof_peano,
   ComputablePeanoProof.primrecPred_badCode⟩

/-! ## Bridge 3: Deterministic Muller/Parity Acceptance vs. `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Live Bridge 3 (`mcn66_dma_parity_vs_cks_alternation_bridge`):**
Connects the deterministic `ω`-automata equivalence hierarchy (`DMA = DPA = DRA = DSA = NBW`)
and finite-memory `LAR` compilation (`dmaToDPA`) with Chandra–Kozen–Stockmeyer's alternating
complexity simulations (`aptime_pspace_simulations`, `pspace_subset_npspace`, `aptime_compl`)
from `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem mcn66_dma_parity_vs_cks_alternation_bridge :
    (∀ {α : Type} (L : OmegaLang α),
      (IsDMARecognizable L ↔ IsDPARecognizable L) ∧
      (IsDMARecognizable L ↔ IsDRARecognizable L) ∧
      (IsDMARecognizable L ↔ IsDSARecognizable L) ∧
      (IsDMARecognizable L ↔ IsNBWRecognizable L) ∧
      (IsDMARecognizable L ↔ IsOmegaRegular L)) ∧
    (∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q),
      (dmaToDPA A).accepts = A.accepts) ∧
    (∀ L : List Bool → Bool, CKSAPTimeEqPSPACETheorem.PSPACE L →
      CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : List Bool → Bool, CKSAPTimeEqPSPACETheorem.APTIME L →
      CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨fun L => mcn66_acceptance_equivalence_and_dpa_dra L,
   fun A => dmaToDPA_accepts A,
   CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-! ## Bridge 4: Deterministic `DMA`/`DPA` Hierarchy vs. `PNP.SelfReduciblePSPACE` -/

/-- **Live Bridge 4 (`mcn66_dma_vs_self_reducible_qbf_bridge`):**
Contrasts McNaughton's deterministic `ω`-automata Boolean algebra and strict `DBW`/`DCA`
separations against `PSPACE`-complete `qbfWord` (`qbfWord_primrec`), the collapsing oracle
`bstarQBF_collapsing`, and the impossibility of uniform polynomial-time QBF-collapsing oracle
solvers (`no_uniform_qbf_collapsing_solver`) from `PNP.SelfReduciblePSPACE`. -/
theorem mcn66_dma_vs_self_reducible_qbf_bridge :
    (∀ {α : Type} {L : OmegaLang α}, IsNBWRecognizable L → IsNBWRecognizable Lᶜ) ∧
    (IsDCARecognizable evAlwaysLang ∧ ¬ IsDBWRecognizable evAlwaysLang) ∧
    (IsDBWRecognizable ioFalseLang ∧ ¬ IsDCARecognizable ioFalseLang) ∧
    (IsDMARecognizable neitherDBWNorDCALang ∧
      ¬ IsDBWRecognizable neitherDBWNorDCALang ∧
      ¬ IsDCARecognizable neitherDBWNorDCALang) ∧
    Primrec SelfReduciblePSPACE.qbfWord ∧
    SelfReduciblePSPACE.QBFCollapsingOracle SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)) :=
  ⟨fun h => nbw_compl h,
   ⟨mcn66_dbw_dca_separation_and_witnesses.1.1, mcn66_dbw_dca_separation_and_witnesses.1.2.2.2⟩,
   ⟨mcn66_dbw_dca_separation_and_witnesses.2.1.1, mcn66_dbw_dca_separation_and_witnesses.2.1.2.2.2⟩,
   mcn66_dbw_dca_separation_and_witnesses.2.2.1,
   SelfReduciblePSPACE.qbfWord_primrec,
   SelfReduciblePSPACE.bstarQBF_collapsing,
   SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: Master Atlas Synthesis with `PNP.GrandBarrierSynthesis` -/

/-- **Live Bridge 5 & Master Atlas (`mcn66_muller_determinization_grand_atlas`):**
Unites all flagship results of the McNaughton (1966) formalization (`NBW = DMA = DPA = DRA = DSA =
ω-Regular`, deterministic complementation, computable SCC emptiness/equivalence with ultimately
periodic witnesses, strict `DBW`/`DCA` separations, and concrete kernel-verified witnesses) with
`PNP.GrandBarrierSynthesis` (`seven_way_not_inP_satWord_equivalence` and
`four_barrier_and_escape_route_synthesis`). -/
theorem mcn66_muller_determinization_grand_atlas [Entailment.Consistent Peano] :
    -- (1) McNaughton (1966) Main Theorem & Five-Way Acceptance Equivalence
    (∀ {α : Type} (L : OmegaLang α),
      (IsDMARecognizable L ↔ IsDPARecognizable L) ∧
      (IsDMARecognizable L ↔ IsDRARecognizable L) ∧
      (IsDMARecognizable L ↔ IsDSARecognizable L) ∧
      (IsDMARecognizable L ↔ IsNBWRecognizable L) ∧
      (IsDMARecognizable L ↔ IsOmegaRegular L)) ∧
    -- (2) Computable `DMA` Emptiness & Equivalence
    ((∀ {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q] (A : DMA α Q),
        decideDMAEmpty A = true ↔ A.accepts = ∅) ∧
      (∀ {α Q₁ Q₂ : Type} [Fintype α] [Fintype Q₁] [DecidableEq Q₁]
          [Fintype Q₂] [DecidableEq Q₂] (A₁ : DMA α Q₁) (A₂ : DMA α Q₂),
        decideDMAEquiv A₁ A₂ = true ↔ A₁.accepts = A₂.accepts)) ∧
    -- (3) Strict `DBW`/`DCA` Separations & Kernel-Verified Concrete Witnesses
    ((IsDCARecognizable evAlwaysLang ∧ ¬ IsDBWRecognizable evAlwaysLang) ∧
      (IsDBWRecognizable ioFalseLang ∧ ¬ IsDCARecognizable ioFalseLang) ∧
      (IsDMARecognizable neitherDBWNorDCALang ∧
        ¬ IsDBWRecognizable neitherDBWNorDCALang ∧
        ¬ IsDCARecognizable neitherDBWNorDCALang) ∧
      (decideDMAEmpty evAlwaysDMA = false ∧
        decideDMAEquiv evAlwaysDMA (dmaCompl ioFalseDMA) = true ∧
        decideDMAEmpty (dmaInter evAlwaysDMA ioFalseDMA) = true ∧
        decideDMAEmpty (dmaCompl (dmaUnion evAlwaysDMA ioFalseDMA)) = true)) ∧
    -- (4) Grand Barrier Synthesis (`¬ InP satWord` equivalence and indirect-diag ceiling)
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have hgrand := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨fun L => mcn66_acceptance_equivalence_and_dpa_dra L,
    ⟨fun A => decideDMAEmpty_iff A, fun A₁ A₂ => decideDMAEquiv_iff A₁ A₂⟩,
    ⟨⟨mcn66_dbw_dca_separation_and_witnesses.1.1,
        mcn66_dbw_dca_separation_and_witnesses.1.2.2.2⟩,
      ⟨mcn66_dbw_dca_separation_and_witnesses.2.1.1,
        mcn66_dbw_dca_separation_and_witnesses.2.1.2.2.2⟩,
      mcn66_dbw_dca_separation_and_witnesses.2.2.1,
      ⟨witness_evAlwaysDMA_nonempty, witness_evAlways_equiv_compl_ioFalse,
        witness_evAlways_inter_ioFalse_empty, witness_evAlways_union_ioFalse_univ⟩⟩,
    ⟨h7.1, hgrand.2.2.1.2.1, hgrand.2.2.1.2.2⟩⟩

end MullerDeterminizationMcNaughton66Atlas
end PNP
