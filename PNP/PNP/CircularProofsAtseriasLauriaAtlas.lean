/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SheraliAdamsToCircularResolution

/-!
# Circular Resolution & Sherali–Adams Grand Atlas (Atserias & Lauria 2019/2023)

This atlas unites all four pillars of Atserias and Lauria's characterization of Circular
Resolution (`CircRes`) — propositional Resolution augmented with symmetric splitting and
flow-balanced directed cycles — bridging directly into the published Sherali–Adams,
Sum-of-Squares, and Resolution hierarchy modules:

1. **Pillar 1 — Flow-Balanced `CircRes` Soundness, `DAGRes`/`TreeRes` Simulation, & Genuine
   Cycles (`pillar1_circRes_flow_soundness_and_res_sim`):**
   - Unconditional soundness of both integer-flow (`CircResProof`, `circRes_sound`,
     `circRes_sound_unSatWord`) and rational-flow (`CircResProofRat`, `circResRat_sound`)
     proof graphs with arbitrary directed cycles.
   - Polynomial simulation of general `DAGRes` (`dagRes_to_circRes`: width `≤ w + 1`,
     size `≤ (2 * w + 3) * S`, polynomial `bitSize`) and `TreeRes` (`treeRes_to_circRes`).
   - Explicit 8-step, width-2, unit-flow genuinely cyclic witness (`circRes_explicit_cyclic_witness`)
     exhibiting a non-trivial directed 2-cycle `⊥ → [¬x₀] → ⊥`.

2. **Pillar 2 — Exact Two-Way Equivalence `CircRes ≡ SA` with Width = Degree Correspondence
   (`pillar2_circRes_sheraliAdams_equivalence`):**
   - **Exact width = degree** between `CircResProof` and junta-axiom `SAJuntaProof`
     (`circRes_to_saJunta`: `degree ≤ π.width` and `termCount ≤ 4 * π.size`;
     `saJunta_to_circRes`: `width ≤ σ.degree` and `size ≤ saJuntaMonomialSize σ`).
   - **Bidirectional simulation with published linear-clause `SheraliAdamsCore.SAProof` and
     `SAProofRat`** (`circRes_to_sheraliAdams`: `degree ≤ π.width + 1`, `termCount ≤ 4 * π.size`,
     polynomial binary size; `sheraliAdams_to_circRes`: `width ≤ π.degree + maxRawClauseLen cnf`,
     `size ≤ saMonomialSize π`; rational-flow liftings `circResRat_to_sheraliAdams` and
     `sheraliAdamsRat_to_circRes`).

3. **Pillar 3 — Unconditional `SA`-to-`CircRes` Width & Size Lower-Bound Transfers
   (`pillar3_sa_to_circRes_lower_bound_transfers`):**
   - General `SAPseudoExpectation` width transfer (`sa_degree_lb_implies_circRes_width_lb`) and
     Atserias–Hakoniemi size-degree transfer (`sa_pseudoExpectation_implies_circRes_size_lb`).
   - Linear `CircRes` width lower bounds on `phpCNF n` (`n ≤ π.width`), Atserias–Maneva CFI
     Graph Isomorphism (`n / 256 ≤ π.width + 1`), and Galesi–Lauria `GT_n` (`(n + 1) / 4 ≤ π.width`).
   - Unconditional `2^Ω(n)` exponential `CircRes` **size** lower bound on explicit expander
     `𝔽₂`-linear systems (`expander_circRes_exp_size_lb`).

4. **Pillar 4 — Exponential `CircRes` vs. `DAGRes` & `TreeSA` Separation on `phpCNF n` &
   Complete Hierarchy Synthesis (`pillar4_circRes_beats_resolution_and_hierarchy`,
   `atserias_lauria_circular_proofs_grand_atlas`):**
   - Direct polynomial-size (`≤ 3 * (n + 1)^4 + 2`), unit-flow, width-`≤ (n + 1)`, genuinely
     cyclic `CircRes` refutation `phpCircResProof n` of standard `phpCNF n` vs. exponential /
     superpolynomial `DAGResProof` lower bounds (`TreeCPCommunicationCore`) and `2^(n - 1)`
     `TreeSAProof` lower bounds (`SheraliAdamsPHPLowerBound`), sitting alongside `SoSAndSheraliAdamsAtlas`.

## References

- Albert Atserias and Massimo Lauria (2019), *Circular (Yet Sound) Proofs in Propositional
  Logic*, Proc. SAT 2019, LNCS 11628, pp. 1–18, doi:10.1007/978-3-030-24258-9_1.
- Albert Atserias and Massimo Lauria (2023), *Circular (Yet Sound) Proofs in Propositional
  Logic*, ACM Trans. Comput. Logic 24(3), Article 20, pp. 1–26, doi:10.1145/3579997.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CircularProofsAtseriasLauriaAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.SoSAndSheraliAdamsAtlas
open PNP.CircularResolutionFlowCore
open PNP.CircularResolutionToSheraliAdams
open PNP.SheraliAdamsToCircularResolution

/-- **Pillar 1 — Flow-Balanced `CircRes` Soundness, `DAGRes`/`TreeRes` Simulation, & Explicit
Cyclic Proof Witness (`pillar1_circRes_flow_soundness_and_res_sim`):**
Bundles unconditional soundness for integer- and rational-flow circular proofs, polynomial-size
width-preserving simulations of general `DAGRes` and `TreeRes`, and the concrete 8-step,
width-2, unit-flow genuinely cyclic refutation of `phpCNF 1`. -/
theorem pillar1_circRes_flow_soundness_and_res_sim :
    (∀ {n : Nat} {cnf : CNF n}, CircResProof cnf →
      cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (∀ {n : Nat} {cnf : CNF n}, CircResProofRat cnf → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      (dagResToCircRes π).width ≤ π.width + 1 ∧
      (dagResToCircRes π).size ≤ (2 * π.width + 3) * π.size ∧
      (dagResToCircRes π).bitSize ≤
        (2 * π.width + 3) * π.size * (2 * π.size + π.width + 3)) ∧
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ π : CircResProof cnf,
        π.width ≤ treeResWidth t.tree + 1 ∧
        π.size ≤ (2 * treeResWidth t.tree + 3) * t.tree.size) ∧
    (∃ π : CircResProof (phpCNF 1),
      π.size = 8 ∧ π.width = 2 ∧ π.totalFlow = 8 ∧
      HasDirectedCycle π.steps ∧ (phpCNF 1).Unsatisfiable) :=
  ⟨fun π => ⟨circRes_sound π, circRes_sound_unSatWord π⟩,
   fun π => circResRat_sound π,
   fun π => dagRes_to_circRes π,
   fun t => treeRes_to_circRes t,
   circRes_explicit_cyclic_witness⟩

/-- **Pillar 2 — Exact Two-Way Equivalence Between Circular Resolution (`CircRes`) and
Sherali–Adams (`SA`) (`pillar2_circRes_sheraliAdams_equivalence`):**
1. **Exact Width = Degree (`CircRes ↔ SAJunta`):** `circResToSAJunta` yields `degree ≤ π.width`
   and `termCount ≤ 4 * π.size`, while `saJuntaToCircRes` yields `width ≤ σ.degree` and
   `size ≤ saJuntaMonomialSize σ`.
2. **Published Linear-Clause `SAProof` Bridge (`CircRes ↔ SAProof`):** `circResToSA` yields
   `degree ≤ π.width + 1`, `termCount ≤ 4 * π.size`, and polynomial binary size; conversely,
   `saToCircRes` yields `width ≤ max π.degree (maxAxCombinedWidth π) ≤ π.degree + maxRawClauseLen cnf`
   and `size ≤ saMonomialSize π`.
3. **Rational-Flow Equivalence (`CircResProofRat ↔ SAProofRat`):** Both directions lift directly
   to positive rational flows and rational Sherali–Adams coefficients. -/
theorem pillar2_circRes_sheraliAdams_equivalence :
    (∀ {n : Nat} {cnf : CNF n} (π : CircResProof cnf),
      (circResToSAJunta π).degree ≤ π.width ∧
      (circResToSAJunta π).termCount ≤ 4 * π.size) ∧
    (∀ {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf),
      (saJuntaToCircRes σ).width ≤ σ.degree ∧
      (saJuntaToCircRes σ).size ≤ saJuntaMonomialSize σ) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : CircResProof cnf),
      (circResToSA π).degree ≤ π.width + 1 ∧
      (circResToSA π).termCount ≤ 4 * π.size ∧
      (circResToSA π).size ≤
        (4 * π.size + 1) * (Nat.log2 (2 * π.totalFlow) + π.width + maxRawClauseLen cnf + 3)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : SAProof cnf),
      (saToCircRes π).width ≤ max π.degree (maxAxCombinedWidth π) ∧
      (saToCircRes π).width ≤ π.degree + maxRawClauseLen cnf ∧
      (saToCircRes π).size ≤ saMonomialSize π) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf),
      ∃ σ : SAProof cnf, σ.degree ≤ π.width + 1 ∧ σ.termCount ≤ 4 * π.size) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : SAProofRat cnf),
      ∃ ρ : CircResProofRat cnf,
        ρ.width ≤ π.degree + maxRawClauseLen cnf ∧
        ρ.size ≤ saMonomialSize (saProofRatToInt π)) :=
  ⟨fun π => ⟨(circRes_to_saJunta π).1, (circRes_to_saJunta π).2.1⟩,
   fun σ => saJunta_to_circRes σ,
   fun π => circRes_to_sheraliAdams π,
   fun π => sheraliAdams_to_circRes π,
   fun π => circResRat_to_sheraliAdams π,
   fun π => sheraliAdamsRat_to_circRes π⟩

/-- **Pillar 3 — Unconditional `SA`-to-`CircRes` Width & Size Lower-Bound Transfers
(`pillar3_sa_to_circRes_lower_bound_transfers`):**
Bundles the general `SAPseudoExpectation` width and Atserias–Hakoniemi size transfers together
with concrete unconditional lower bounds on `phpCNF n`, Atserias–Maneva CFI Graph Isomorphism,
Galesi–Lauria `GT_n`, and explicit expander `𝔽₂`-linear systems (`2^Ω(n)` size LB). -/
theorem pillar3_sa_to_circRes_lower_bound_transfers :
    (∀ {n d : Nat} {cnf : CNF n}, SAPseudoExpectation d cnf →
      ∀ (π : CircResProof cnf), d ≤ π.width) ∧
    (∀ {n d k : Nat} {cnf : CNF n}, 0 < n → SAPseudoExpectation d cnf →
      k + 1 ≤ d → ∀ (π : CircResProof cnf),
      2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ 4 * π.size) ∧
    (∀ (n : Nat) (π : CircResProof (phpCNF n)), n ≤ π.width + 1 ∧ n ≤ π.width) ∧
    (∀ (n : Nat) (hn : 256 ≤ n),
      let G₀ := AtseriasManevaCFISheraliAdamsLowerBound.cfiExpanderGraph0 n (by omega)
      let G₁ := AtseriasManevaCFISheraliAdamsLowerBound.cfiExpanderGraph1 n (by omega)
      ∀ π : CircResProof (AtseriasManevaSAToCountingLogicSandwich.graphIsoCNF G₀ G₁),
        n / 256 ≤ π.width + 1) ∧
    (∀ {n : Nat} (_hn : 2 ≤ n) (π : CircResProof (OrderingPrincipleSeparation.gtCNF n)),
      (n + 1) / 4 ≤ π.width) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool,
        ExtendedFregeTFNPWitnessing.f2MatVec (ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
      (AC02FregeWRPBarrier.f2LinearSystemCNF
        (ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : CircResProof (AC02FregeWRPBarrier.f2LinearSystemCNF
          (ABSRWGenerator.explicitExpanderMat n) b),
        2 ^ (n / C) ≤ 4 * π.size ∧ 2 ^ (n / C) ≤ 4 * π.bitSize) :=
  ⟨fun E π => sa_degree_lb_implies_circRes_width_lb E π,
   fun hn E hk π => sa_pseudoExpectation_implies_circRes_size_lb hn E hk π,
   php_circRes_width_lb,
   cfi_circRes_width_lb,
   fun hn π => gt_circRes_width_lb hn π,
   expander_circRes_exp_size_lb⟩

/-- **Pillar 4 — Exponential `CircRes` vs. `DAGRes` & `TreeSA` Separation on `phpCNF n` &
Polyhedral Proof-Hierarchy Placement (`pillar4_circRes_beats_resolution_and_hierarchy`):**
Unites the polynomial-size cyclic `CircRes` refutation of `phpCNF n` against exponential /
superpolynomial `DAGRes` lower bounds and `2^(n - 1)` `TreeSA` lower bounds, bridged directly
to `SoSAndSheraliAdamsAtlas.php_sa_poly_size` and `dagRes_le_p_sa_le_p_sos`. -/
theorem pillar4_circRes_beats_resolution_and_hierarchy :
    (∀ n : Nat,
      (phpCircResProof n).width ≤ n + 1 ∧
      (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
      (phpCircResProof n).totalFlow = (phpCircResProof n).size ∧
      (1 ≤ n → HasDirectedCycle (phpCircResProof n).steps)) ∧
    (∀ n : Nat,
      ∃ π : SAProof (phpCNF n),
        π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧
        π.size ≤ 64 * (n + 1) ^ 4) ∧
    (∀ (n : Nat), 4 ^ 125 ≤ n → ∀ (π : DAGResProof (phpCNF n)),
      4 ≤ AC0FregePHPLowerBound.natRoot 125 n ∧
      2 ^ (AC0FregePHPLowerBound.natRoot 125 n) ≤
        (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
    (∀ (K C : Nat), ∃ n : Nat, 2 ≤ n ∧
      (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
      ∀ (π : DAGResProof (phpCNF n)), C * (n + 2) ^ K < π.size) ∧
    (∀ (n : Nat) (T : TreeSAProof (phpCNF n)),
      2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) :=
  ⟨circRes_exp_beats_resolution.1,
   php_sa_poly_size,
   circRes_exp_beats_resolution.2.1,
   circRes_exp_beats_resolution.2.2.1,
   circRes_exp_beats_resolution.2.2.2⟩

/-- **Grand Atserias–Lauria (2019/2023) Circular Proofs Synthesis Atlas
(`atserias_lauria_circular_proofs_grand_atlas`):**
Joint master theorem assembling Pillars 1–4 into a single verified characterization of
Circular Resolution (`CircRes`): sound with arbitrary flow-balanced cycles, strictly stronger
than `DAGRes` and `TreeSA` on `phpCNF n`, equivalent to Sherali–Adams with exact width = degree
correspondence, and inheriting unconditional linear width and `2^Ω(n)` size lower bounds. -/
theorem atserias_lauria_circular_proofs_grand_atlas :
    ((∀ {n : Nat} {cnf : CNF n}, CircResProof cnf → cnf.Unsatisfiable) ∧
     (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
       (dagResToCircRes π).width ≤ π.width + 1 ∧
       (dagResToCircRes π).size ≤ (2 * π.width + 3) * π.size) ∧
     (∃ π : CircResProof (phpCNF 1),
       π.size = 8 ∧ π.width = 2 ∧ HasDirectedCycle π.steps)) ∧
    ((∀ {n : Nat} {cnf : CNF n} (π : CircResProof cnf),
       (circResToSAJunta π).degree ≤ π.width ∧
       (circResToSA π).degree ≤ π.width + 1 ∧
       (circResToSA π).termCount ≤ 4 * π.size) ∧
     (∀ {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf),
       (saJuntaToCircRes σ).width ≤ σ.degree ∧
       (saJuntaToCircRes σ).size ≤ saJuntaMonomialSize σ) ∧
     (∀ {n : Nat} {cnf : CNF n} (π : SAProof cnf),
       (saToCircRes π).width ≤ π.degree + maxRawClauseLen cnf ∧
       (saToCircRes π).size ≤ saMonomialSize π)) ∧
    ((∀ (n : Nat) (π : CircResProof (phpCNF n)), n ≤ π.width) ∧
     (∀ (n : Nat) (hn : 256 ≤ n),
       let G₀ := AtseriasManevaCFISheraliAdamsLowerBound.cfiExpanderGraph0 n (by omega)
       let G₁ := AtseriasManevaCFISheraliAdamsLowerBound.cfiExpanderGraph1 n (by omega)
       ∀ π : CircResProof (AtseriasManevaSAToCountingLogicSandwich.graphIsoCNF G₀ G₁),
         n / 256 ≤ π.width + 1) ∧
     (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
       (∀ x : Fin n → Bool,
         ExtendedFregeTFNPWitnessing.f2MatVec (ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
       (AC02FregeWRPBarrier.f2LinearSystemCNF
         (ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
       ∀ π : CircResProof (AC02FregeWRPBarrier.f2LinearSystemCNF
           (ABSRWGenerator.explicitExpanderMat n) b),
         2 ^ (n / C) ≤ 4 * π.size)) ∧
    ((∀ n : Nat,
       (phpCircResProof n).width ≤ n + 1 ∧
       (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
       (1 ≤ n → HasDirectedCycle (phpCircResProof n).steps)) ∧
     (∀ (K C : Nat), ∃ n : Nat, 2 ≤ n ∧
       (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
       ∀ (π : DAGResProof (phpCNF n)), C * (n + 2) ^ K < π.size) ∧
     (∀ (n : Nat) (T : TreeSAProof (phpCNF n)),
       2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size)) :=
  ⟨⟨fun π => circRes_sound π,
    fun π => ⟨(dagRes_to_circRes π).1, (dagRes_to_circRes π).2.1⟩,
    let ⟨π, h1, h2, _, h4, _⟩ := circRes_explicit_cyclic_witness
    ⟨π, h1, h2, h4⟩⟩,
   ⟨fun π => ⟨(circRes_to_saJunta π).1, (circRes_to_sheraliAdams π).1,
      (circRes_to_sheraliAdams π).2.1⟩,
    fun σ => saJunta_to_circRes σ,
    fun π => ⟨(sheraliAdams_to_circRes π).2.1, (sheraliAdams_to_circRes π).2.2⟩⟩,
   ⟨fun n π => (php_circRes_width_lb n π).2,
    cfi_circRes_width_lb,
    let ⟨C, hC, hmain⟩ := expander_circRes_exp_size_lb
    ⟨C, hC, fun n hn b hu =>
      let ⟨h1, h2⟩ := hmain n hn b hu
      ⟨h1, fun π => (h2 π).1⟩⟩⟩,
   ⟨fun n => let h := php_circRes_poly_size n; ⟨h.1, h.2.1, h.2.2.2.2⟩,
    circRes_exp_beats_resolution.2.2.1,
    circRes_exp_beats_resolution.2.2.2⟩⟩

end PNP.CircularProofsAtseriasLauriaAtlas
