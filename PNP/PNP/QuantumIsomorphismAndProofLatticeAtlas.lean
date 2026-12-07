/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PlanarBilabelledIntertwinerCore
import PNP.QuantumPermGroupPlanarIntertwinerCore
import PNP.TreewidthLasserreSharpnessCore
import PNP.RobersonSeppeltLasserreTreewidthCore
import PNP.KRSZNPAHierarchyQuantumIsoCore
import PNP.AMRSSVMerminPeresQuantumIsoCore
import PNP.ArkhipovMerminPeresNonPlanarLB
import PNP.LocalCommNCFormulaIPSCore
import PNP.AtseriasManevaCFISheraliAdamsLowerBound
import PNP.BijectivePebbleGameAndCountingLogicCore
import PNP.ExpanderSoSLowerBounds
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Quantum Graph Isomorphism, Planar `S_n^+` Intertwiners, & the `SA_{3k} ⪰ Lasserre_k ⪰ NPA_k` Atlas

This capstone atlas assembles the peer-reviewed mechanization of quantum graph isomorphism
(`≅_{qc}`), planar `S_n^+` Tannaka–Krein intertwiners, the finite-level Sherali–Adams / Lasserre /
NPA semidefinite programming lattice, and their live bridges to the repository's proof-complexity
and complexity-barrier infrastructure:

1. **Bridge 1 — Mančinska–Roberson Planar `S_n^+` Intertwiners (Peano-free):**
   - `mancinska_roberson_quantum_iso_planar_hom_iff`: commuting-operator quantum isomorphism
     `QuantumIso G H` holds if and only if `G` and `H` share identical homomorphism tensors on all
     closed planar bilabelled diagrams `PlanarBilabelled 0 0` and identical homomorphism counts
     `homCount F G = homCount F H` from every planar-diagram simple graph `F`.
   - Embeds classical `GraphIso` and finite-dimensional `FiniteDimQuantumIso d` into `QuantumIso`,
     alongside the concrete `S_4^+` noncommutative magic-unitary witness.

2. **Bridge 2 — Roberson–Seppelt `SA_{3k} ⪰ Lasserre_k` & Treewidth Sharpness (Peano-free):**
   - Under the repository's `k-OWL` convention (`k-OWL = C^k = SA_k = folklore (k-1)-WL`),
     unites `roberson_seppelt_sa3k_implies_lasserre_k` (`SA_{3k} ⪰ Lasserre_k`),
     `lasserre_k_implies_sa_k` (`Lasserre_k ⪰ SA_k`), Dvořák's bounded-treewidth homomorphism
     preservation (`bijPebble_implies_bounded_tw_hom_eq`), general-`k` `SA_{3k-1}` sharpness
     (`roberson_seppelt_sa3k_minus_one_sharpness`), and unconditional linear `Ω(N)` Lasserre
     SDP lower bounds on explicit CFI expander graphs (`cfi_expander_linear_lasserre_lower_bound`).

3. **Bridge 3 — KRSZ `NPA_k` Lattice, Level-1 Outerplanar Collapse, & `24`-Vertex AMRSSV Separation
   (Peano-free):**
   - Unites `sa3k_implies_npa_k` (`SA_{3k} ⪰ Lasserre_k ⪰ NPA_k`), `npa_monotone`, exact
     Tychonoff + GNS convergence `quantumIso_iff_all_npa`, two-way level-1 outerplanar
     characterization `krsz_npa1_eq_lasserre1_outerplanar` (`NPA_1 = Lasserre_1 = Outerplanar`),
     and the complete `24`-vertex Mermin–Peres / `K_{3,3}` separation
     `amrssv_hierarchy_separation_capstone` (`QuantumIso`, all `NPA_k`, `3-OWL`/`SA_3`, and
     `Lasserre_1`, separated by `hom(K_{3,3}, G_0) = 119,448 ≠ 120,600`, `SA_4`, `Lasserre_2`,
     and `GraphIso`).
   - Preserves `KRSZProblem6_1` (`𝒫_k ≟ ℒ_k ∩ Planar` for `k ≥ 2`) explicitly as **OPEN**.

4. **Bridge 4 — Arkhipov / Mermin–Peres Non-Local Commutators & Expander SoS / SA Lower Bounds
   (Peano-free):**
   - Connects the same Mermin–Peres `M_4(ℤ)` operator solution (`merminPeresOpSolution`) to
     `nonlocal_commutators_indispensable_capstone` (`LocalCommNCIPSProof` empty on `K_{3,3}`,
     `K_5`, and all discrete 2D tori vs. polynomial `GlobalCommNCIPSProof` and `O(m)` `GF(2)`
     RREF) and to unconditional `2^{Ω(n)}` SoS and Sherali–Adams proof-size lower bounds
     (`expander_sos_exp_monomial_size_lb`, `expander_sa_exp_size_lb`).

5. **Bridge 5 — Razborov–Rudich Natural Proofs & Anti-Large Evasion (Peano-free):**
   - Packages the Peano-free Razborov–Rudich barrier (`razborov_rudich_natural_proofs_barrier`)
     together with anti-large usefulness (`firstHardTable_useful_yet_anti_large`).

6. **Kernel `decide` & Choice-Free Witness Bundles + Strictly Peano-Isolated Capstone:**
   - Bundles five concrete kernel-checked `decide` witnesses (`S_4^+`, `(C_6, 2 C_3)`,
     outerplanar diamond vs. `K_4`/`K_{2,3}`, Mermin–Peres `M_4(ℤ)`, and `amrssv_k33_per_vertex`),
     plus a dedicated `Classical.choice`-free (`[propext, Quot.sound]`) witness pairing
     `k5_and_k33_nonplanar_euler_obstruction` with `c6_vs_two_c3_hom_k3_decide`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
     capstone linking Bridges 1–5 with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
     and `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`.

## Scope Boundaries

- `KRSZProblem6_1` (`𝒫_k ≟ ℒ_k ∩ Planar` for `k ≥ 2`) is stated explicitly as an **open problem**
  and is neither proved nor assumed.
- Undecidability of `G ≅_{qc} H` (being `RE`-complete) lies strictly outside finite proof
  complexity lower bounds and is not claimed here.
- Unrelativized `P vs NP` remains open.

## Prior Art & Peer-Reviewed References

- Laura Mančinska and David E. Roberson (2020), *Quantum isomorphism is equivalent to equality
  of homomorphism counts from planar graphs*, *FOCS* 2020 (`doi:10.1109/FOCS46700.2020.00067`).
- David E. Roberson and Tim Seppelt (2024), *Lasserre Hierarchy for Graph Isomorphism and
  Homomorphism Indistinguishability*, *TheoretiCS* 3:20 (`doi:10.46298/theoretics.24.20`).
- Prem Nigam Kar, David E. Roberson, Tim Seppelt, and Peter Zeman (2026), *NPA Hierarchy for
  Quantum Isomorphism and Homomorphism Indistinguishability*, *Quantum* 10:1989
  (`doi:10.22331/q-2026-01-28-1989`).
- Albert Atserias, Laura Mančinska, David E. Roberson, Robert Šámal, Simone Severini, and
  Antonios Varvitsiotis (2019), *Quantum and non-signalling graph isomorphisms*,
  *J. Combin. Theory Ser. B* 136:289–328 (`doi:10.1016/j.jctb.2018.11.002`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MagicSquare.lean`, `FiniteVariable/{CFI,WeisfeilerLeman}.lean`, `TwoProverGame/*`).
-/

namespace PNP.QuantumIsomorphismAndProofLatticeAtlas

open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AtseriasManevaCFISheraliAdamsLowerBound
open PNP.QuantumPermGroupPlanarIntertwinerCore
open PNP.RobersonSeppeltLasserreTreewidthCore
open PNP.KRSZNPAHierarchyQuantumIsoCore
open PNP.LocalCommNCFormulaIPSCore
open PNP.ArkhipovMerminPeresNonPlanarLB
open PNP.ExpanderSoSLowerBounds
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.SheraliAdamsCore (SAProof)
open PNP.SumOfSquaresCoreAndDuality (SoSProof)

/-! ## Bridge 1: Mančinska–Roberson Planar `S_n^+` Intertwiners (Peano-Free) -/

/-- **Bridge 1 (`bridge1_mancinska_roberson_planar_quantum_iso`, Peano-free):**
exact Tannaka–Krein equivalence between commuting-operator quantum graph isomorphism
`QuantumIso G H` and planar homomorphism indistinguishability, together with classical and
finite-dimensional embeddings and the noncommutative `S_4^+` magic-unitary witness. -/
theorem bridge1_mancinska_roberson_planar_quantum_iso :
    (∀ {n : Nat} (G H : SimpleGraphSpec n),
      (QuantumIso G H ↔
        ∀ D : PlanarBilabelled 0 0,
          homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) ∧
      (QuantumIso G H ↔
        ∀ (m : Nat) (F : SimpleGraphSpec m), IsPlanarDiagramGraph F →
          homCount F G = homCount F H)) ∧
    (∀ {n : Nat} {G H : SimpleGraphSpec n}, GraphIso G H → QuantumIso G H) ∧
    (∀ {d n : Nat}, 0 < d → ∀ {G H : SimpleGraphSpec n},
      FiniteDimQuantumIso d G H → QuantumIso G H) ∧
    (s4PlusScaledEntry 0 0 * s4PlusScaledEntry 2 2 ≠
      s4PlusScaledEntry 2 2 * s4PlusScaledEntry 0 0) :=
  ⟨fun G H => mancinska_roberson_quantum_iso_planar_hom_iff G H,
   fun e => graphIso_implies_quantumIso e,
   fun {_ _} hd {_ _} Q => finiteDimQuantumIso_implies_quantumIso hd Q,
   s4_plus_noncommutative_witness_decide.2.2.2.2.2⟩

/-! ## Bridge 2: Roberson–Seppelt `SA_{3k} ⪰ Lasserre_k` & Treewidth Sharpness (Peano-Free) -/

/-- **Bridge 2 (`bridge2_roberson_seppelt_sa3k_lasserre_treewidth`, Peano-free):**
unites `SA_{3k} ⪰ Lasserre_k ⪰ SA_k`, Dvořák's bounded-treewidth homomorphism preservation,
all-`k` `SA_{3k-1}` sharpness (`(3k - 1)-OWL` vs. `Lasserre_k`), and unconditional linear
`Ω(N)` Lasserre SDP lower bounds on explicit non-isomorphic CFI expander graphs. -/
theorem bridge2_roberson_seppelt_sa3k_lasserre_treewidth :
    (∀ {n k : Nat}, 1 ≤ k → ∀ {G H : SimpleGraphSpec n},
      DuplicatorWinsBijPebble G H (3 * k) → Nonempty (LasserreLevelSolution G H k)) ∧
    (∀ {n k : Nat} {G H : SimpleGraphSpec n},
      LasserreLevelSolution G H k → Nonempty (SALevelSolution G H k)) ∧
    (∀ {m n w : Nat} (F : SimpleGraphSpec m) {G H : SimpleGraphSpec n},
      DuplicatorWinsBijPebble G H (w + 1) → HasSimpleTreeWidth F w →
      homCount F G = homCount F H) ∧
    (∀ (k : Nat) (hk : 1 ≤ k),
      DuplicatorWinsBijPebble (fksCliqueGraph0 k hk) (fksCliqueGraph1 k hk) (3 * k - 1) ∧
      Nonempty (SALevelSolution (fksCliqueGraph0 k hk) (fksCliqueGraph1 k hk) (3 * k - 1)) ∧
      IsEmpty (LasserreLevelSolution (fksCliqueGraph0 k hk) (fksCliqueGraph1 k hk) k)) ∧
    (∀ (n : Nat) (hn : 768 ≤ n),
      let G₀ := cfiExpanderGraph0 n (by omega)
      let G₁ := cfiExpanderGraph1 n (by omega)
      let k := n / 768
      1 ≤ k ∧
      0 < cfiNumV (explicitCubicExpander n) ∧
      cfiNumV (explicitCubicExpander n) ≤ 182 * n ∧
      IsEmpty (GraphIso G₀ G₁) ∧
      Nonempty (LasserreLevelSolution G₀ G₁ k)) :=
  ⟨fun {_ _} hk {_ _} hwin => roberson_seppelt_sa3k_implies_lasserre_k hk hwin,
   fun L => lasserre_k_implies_sa_k L,
   fun {_ _ _} F {_ _} hwin htw => bijPebble_implies_bounded_tw_hom_eq F hwin htw,
   roberson_seppelt_sa3k_minus_one_sharpness,
   cfi_expander_linear_lasserre_lower_bound⟩

/-! ## Bridge 3: KRSZ `NPA_k` Lattice, Outerplanar Collapse, & AMRSSV Separation (Peano-Free) -/

/-- Explicit reference to the **OPEN** KRSZ Problem 6.1 (`𝒫_k ≟ ℒ_k ∩ Planar` for `k ≥ 2`),
retained unproved and unassumed at the atlas boundary. -/
abbrev OpenKRSZProblem6_1 : Nat → Prop := KRSZProblem6_1

/-- **Bridge 3 (`bridge3_krsz_npa_outerplanar_and_amrssv_separation`, Peano-free):**
establishes the full finite-level lattice `SA_{3k} ⪰ Lasserre_k ⪰ NPA_k`, exact Tychonoff + GNS
convergence `QuantumIso G H ↔ ∀ k, Nonempty (NPALevelSolution G H k)`, exact level-1 outerplanar
coincidence `NPA_1 = Lasserre_1 = Outerplanar`, and the `24`-vertex AMRSSV `K_{3,3}` separation
(`QuantumIso` + all `NPA_k` + `3-OWL`/`SA_3` + `Lasserre_1`, yet separated by `K_{3,3}`, `SA_4`,
`Lasserre_2`, and `GraphIso`). -/
theorem bridge3_krsz_npa_outerplanar_and_amrssv_separation :
    (∀ {n k : Nat}, 1 ≤ k → ∀ {G H : SimpleGraphSpec n},
      Nonempty (SALevelSolution G H (3 * k)) → Nonempty (NPALevelSolution G H k)) ∧
    (∀ {n k : Nat} {G H : SimpleGraphSpec n},
      LasserreLevelSolution G H k → Nonempty (NPALevelSolution G H k)) ∧
    (∀ {n k₁ k₂ : Nat}, k₁ ≤ k₂ → ∀ {G H : SimpleGraphSpec n},
      NPALevelSolution G H k₂ → Nonempty (NPALevelSolution G H k₁)) ∧
    (∀ {n : Nat} (G H : SimpleGraphSpec n),
      QuantumIso G H ↔ ∀ k : Nat, Nonempty (NPALevelSolution G H k)) ∧
    (∀ {n : Nat} (G H : SimpleGraphSpec n),
      (Nonempty (NPALevelSolution G H 1) ↔ Nonempty (LasserreLevelSolution G H 1)) ∧
      (Nonempty (LasserreLevelSolution G H 1) ↔
        ∀ e : OuterplanarExpr, (outerplanarMat G e).trace = (outerplanarMat H e).trace)) ∧
    (QuantumIso amrssvG0 amrssvG1 ∧
      (∀ k : Nat, Nonempty (NPALevelSolution amrssvG0 amrssvG1 k)) ∧
      DuplicatorWinsBijPebble amrssvG0 amrssvG1 3 ∧
      Nonempty (SALevelSolution amrssvG0 amrssvG1 3) ∧
      Nonempty (LasserreLevelSolution amrssvG0 amrssvG1 1) ∧
      homCount k33SimpleGraph amrssvG0 = 119448 ∧
      homCount k33SimpleGraph amrssvG1 = 120600 ∧
      IsEmpty (SALevelSolution amrssvG0 amrssvG1 4) ∧
      IsEmpty (LasserreLevelSolution amrssvG0 amrssvG1 2) ∧
      IsEmpty (GraphIso amrssvG0 amrssvG1)) :=
  ⟨fun {_ k} hk {G H} hS =>
     sa3k_implies_npa_k hk ((atserias_maneva_sandwich_theorem G H (3 * k)).1.mp hS),
   fun L => ⟨lasserre_implies_npa L⟩,
   fun {_ _ _} hle {_ _} N => ⟨npa_monotone hle N⟩,
   fun G H => quantumIso_iff_all_npa G H,
   fun G H => krsz_npa1_eq_lasserre1_outerplanar G H,
   amrssv_hierarchy_separation_capstone⟩

/-! ## Bridge 4: Arkhipov Non-Local Commutators & Expander SoS / SA Lower Bounds (Peano-Free) -/

/-- **Bridge 4 (`bridge4_arkhipov_nonlocal_commutators_and_expander_sos_sa_lbs`, Peano-free):**
connects the Mermin–Peres / Arkhipov non-planar `LCS` operator obstruction in
`LocalComm-NCFormula-IPS` (over every field `F`, contrasted against `GlobalComm-NCFormula-IPS`
and `O(m)` `GF(2)` RREF) with unconditional `2^{Ω(n)}` Sum-of-Squares and Sherali–Adams
proof-size lower bounds on explicit expander linear systems. -/
theorem bridge4_arkhipov_nonlocal_commutators_and_expander_sos_sa_lbs.{u, v} :
    (∀ (F : Type u) [Field F],
      IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge) ∧
      IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge) ∧
      (∀ r c : Nat, IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)))) ∧
    (∀ (F : Type v) [Field F], (2 : F) ≠ 0 →
      Nonempty (GlobalCommNCIPSProof F k33Graph k33Charge) ∧
      Nonempty (GlobalCommNCIPSProof F k5Graph k5Charge)) ∧
    ((f2_rref_linear_refutation k33Graph_evenEdgeIncidence totalCharge_k33Charge).size = 6 ∧
     (f2_rref_linear_refutation k5Graph_evenEdgeIncidence totalCharge_k5Charge).size = 5) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) :=
  ⟨nonlocal_commutators_indispensable_capstone.{u, v}.1,
   nonlocal_commutators_indispensable_capstone.{u, v}.2.1,
   nonlocal_commutators_indispensable_capstone.{0, 0}.2.2.1,
   expander_sos_exp_monomial_size_lb,
   expander_sa_exp_size_lb⟩

/-! ## Bridge 5: Natural Proofs Barrier & Anti-Large Evasion (Peano-Free) -/

/-- **Bridge 5 (`bridge5_natural_proofs_barrier_and_antilarge_evasion`, Peano-free):**
packages the unconditional Razborov–Rudich Natural Proofs barrier alongside the anti-large
`firstHardTable` evasion witness without any Peano consistency hypothesis. -/
theorem bridge5_natural_proofs_barrier_and_antilarge_evasion :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) :=
  ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   fun S hS =>
     let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩⟩

/-! ## Kernel `decide` & Choice-Free Witness Bundles -/

/-- **Five Kernel `decide` Witnesses (`quantum_iso_npa_kernel_decide_witnesses`):**
combines five concrete, kernel-computed `decide` witnesses spanning `S_4^+` noncommutativity,
`C_6` vs. `C_3 ⊔ C_3` triangle counts (`SA_2` vs. `Lasserre_1`), outerplanar diamond vs. `K_4` /
`K_{2,3}`, Mermin–Peres `M_4(ℤ)` magic-square operator laws, and the per-vertex `K_{3,3}` count
split on the `24`-vertex AMRSSV pair (`4977` vs. `5025`), verified purely inside the kernel. -/
theorem quantum_iso_npa_kernel_decide_witnesses :
    (s4PlusScaledEntry 0 0 * s4PlusScaledEntry 2 2 ≠
      s4PlusScaledEntry 2 2 * s4PlusScaledEntry 0 0) ∧
    (homCount (completeGraph 3) graphC6 = 0 ∧
      homCount (completeGraph 3) graphTwoC3 = 12) ∧
    ((Finset.univ.filter fun p : Fin 4 × Fin 4 => graphDiamond.adj p.1 p.2 = true).card = 10 ∧
     (Finset.univ.filter fun p : Fin 4 × Fin 4 => graphK4.adj p.1 p.2 = true).card = 12 ∧
     (Finset.univ.filter fun p : Fin 5 × Fin 5 => graphK23.adj p.1 p.2 = true).card = 12) ∧
    (merminPeresMat 0 * merminPeresMat 4 = -(merminPeresMat 4 * merminPeresMat 0) ∧
     merminPeresMat 0 * merminPeresMat 4 ≠ merminPeresMat 4 * merminPeresMat 0) ∧
    (perVertexK33 amrssvG0 0 = 4977 ∧ perVertexK33 amrssvG1 0 = 5025) :=
  ⟨s4_plus_noncommutative_witness_decide.2.2.2.2.2,
   c6_vs_two_c3_hom_k3_decide,
   ⟨outerplanar_vs_k4_k23_witness_decide.2.2.1,
    outerplanar_vs_k4_k23_witness_decide.2.2.2.1,
    outerplanar_vs_k4_k23_witness_decide.2.2.2.2.1⟩,
   ⟨mermin_peres_m4z_all_laws_decide.2.2.2.2.2.1,
    mermin_peres_m4z_all_laws_decide.2.2.2.2.2.2⟩,
   amrssv_k33_per_vertex_decide⟩

/-- **Strictly Choice-Free Witness Bundle (`quantum_iso_choice_free_witnesses`):**
combines the Euler non-planarity obstruction for `K_5` and `K_{3,3}` with the `C_6` vs.
`C_3 ⊔ C_3` triangle homomorphism count separation; verified strictly within
`[propext, Quot.sound]` without `Classical.choice`. -/
theorem quantum_iso_choice_free_witnesses :
    ((∀ M : CombinatorialPlanarMap, M.numV = 5 → M.numE ≠ 10) ∧
     (∀ M : CombinatorialPlanarMap, M.numV = 6 → 4 * M.numF ≤ 2 * M.numE → M.numE ≠ 9)) ∧
    (homCount (completeGraph 3) graphC6 = 0 ∧
     homCount (completeGraph 3) graphTwoC3 = 12) :=
  ⟨k5_and_k33_nonplanar_euler_obstruction, c6_vs_two_c3_hom_k3_decide⟩

/-! ## Strictly Peano-Isolated Grand Barrier Capstone -/

section PeanoIsolatedCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- **Strictly Peano-Isolated Grand Barrier Capstone
(`quantum_iso_proof_lattice_grand_barrier_capstone`):**
unites all five Peano-free bridges (Mančinska–Roberson planar `S_n^+`, Roberson–Seppelt
`SA_{3k} ⪰ Lasserre_k`, KRSZ `NPA_k` / outerplanar / `24`-vertex AMRSSV separation, Arkhipov /
expander SoS & SA lower bounds, and Peano-free Natural Proofs) with the Peano-conditional
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`) and
Gödelian non-collapse unprovability (`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`).
The hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly
to this single final theorem. -/
theorem quantum_iso_proof_lattice_grand_barrier_capstone [Entailment.Consistent Peano] :
    (∀ {n : Nat} (G H : SimpleGraphSpec n),
      (QuantumIso G H ↔
        ∀ (m : Nat) (F : SimpleGraphSpec m), IsPlanarDiagramGraph F →
          homCount F G = homCount F H) ∧
      (QuantumIso G H ↔ ∀ k : Nat, Nonempty (NPALevelSolution G H k))) ∧
    (∀ {n k : Nat}, 1 ≤ k → ∀ {G H : SimpleGraphSpec n},
      Nonempty (SALevelSolution G H (3 * k)) → Nonempty (NPALevelSolution G H k)) ∧
    (QuantumIso amrssvG0 amrssvG1 ∧
      Nonempty (SALevelSolution amrssvG0 amrssvG1 3) ∧
      IsEmpty (SALevelSolution amrssvG0 amrssvG1 4) ∧
      IsEmpty (LasserreLevelSolution amrssvG0 amrssvG1 2) ∧
      IsEmpty (GraphIso amrssvG0 amrssvG1)) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) :=
  ⟨fun G H => ⟨(bridge1_mancinska_roberson_planar_quantum_iso.1 G H).2,
     bridge3_krsz_npa_outerplanar_and_amrssv_separation.2.2.2.1 G H⟩,
   bridge3_krsz_npa_outerplanar_and_amrssv_separation.1,
   ⟨amrssv_quantum_iso, amrssv_3owl_sa3_indistinguishable.2,
    amrssv_not_sa4, amrssv_not_lasserre2, amrssv_not_iso⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩

end PeanoIsolatedCapstone

end PNP.QuantumIsomorphismAndProofLatticeAtlas
