/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TW23GraphIsoCPFormulasCore
import PNP.TW23PebbleGameCPUpperCore
import PNP.TW23WLProtectionAndCFICPLowerTheorem
import PNP.SheraliAdamsCountingLogicAtlas
import PNP.CuttingPlanesFixedDivisorCore
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Cutting Planes Width, Weisfeiler–Leman, & Graph Isomorphism Refutation Atlas (TW '23)

This top-level atlas integrates all three core mechanization modules—with zero direct Mathlib
imports—for **Jacobo Torán and Florian Wörz**, *"Cutting Planes Width and the Complexity of Graph
Isomorphism Refutations"* (*SAT 2023*, LIPIcs vol. 271, pp. 26:1–26:19,
`https://doi.org/10.4230/LIPIcs.SAT.2023.26`; *ECCC* TR23-063,
`https://eccc.weizmann.ac.il/report/2023/063/`; *ACM Trans. Comput. Logic* 25(4), Art. 19, 2024,
`https://doi.org/10.1145/3677121`), uniting the proof-complexity (`Cutting Planes` width, rank,
and size) and finite-model-theoretic (`Weisfeiler–Leman`, `C^k`, Hella's bijective pebble game,
and `Sherali–Adams`) characterizations of Graph Isomorphism with the repository's four
meta-mathematical complexity barriers:

1. **Complete TW '23 `CP-Width(GI) = Θ(WL(G, H))` & `Ω(N)` CFI Lower-Bound Suite
   (`tw23_complete_cp_width_wl_suite`, Peano-Free):**
   Unites general Gomory–Chvátal Cutting Planes (`GeneralCPProof`, `rank`, `cutwidth`, `size`),
   `0-1` faithfulness of `Iso(G, H)`, `MIso(G, H)`, and `graphIsoCNF G H`, Lemma 9 (`Iso` from
   `MIso` at rank `0`, width `0`), repaired connectedness-free Lemma 10 (`MIso` from `Iso` at
   rank `≤ 2`, width `≤ 2 * d`), Lemma 28 Chvátal width protection for `P_{G, H}`, Lemma 22
   (Hall deficient biclique-closed set), Theorem 23 & Corollaries 24–25 (simultaneous rank `≤ r`,
   cutwidth `≤ k`, polynomial DAG size `n^{O(k)}` upper bounds), repaired double-counting Lemma 35,
   repaired simultaneous-pebbling Theorem 36, repaired Corollary 37 (`min (k - 2) (k / 2) <
   cutwidth`), Main Theorem 1 (`CP-Width(GI) = Θ(WL(G, H))`), and the unconditional linear `Ω(N)`
   Cutting Planes width lower bound on live unlabeled CFI expanders (`cfiExpanderGraph0 n` vs.
   `cfiExpanderGraph1 n`, `n / 512 < cutwidth` across `MIso`, `Iso`, and `graphIsoCNF` for every
   `n ≥ 1024`). Section 4 of TW '23 (`Tree-CP*` size via external communication-complexity
   black-boxes) is explicitly outside scope.

2. **Four Published-Proof Repairs & Concrete Counterexample Witnesses
   (`tw23_published_proof_repairs_and_concrete_witnesses`, Peano-Free):**
   Packages kernel-checked concrete witnesses for all four published-proof repairs:
   - `[TW23-E1]`: `P_4` (`n = 4, k = 4, p = ∅, v = 1, w = 2, i = 0`) refuting TW '23's unweighted
     Lemma 35 identity (`0 ≠ 1`), paired with `C_6` vs. `2 K_3` (`n = 6, k = 2, p = {(0, 0)}`)
     certifying tightness of `|p| < k - 1` (`(A M_p)_{1,2} = 0 ≠ 1/2 = (M_p B)_{1,2}`).
   - `[TW23-E2]`: `3 K_2` (`n = 6, k = 4, p = {(0,0),(2,2)}, I = {4, 1}`) refuting TW '23's
     Theorem 36 pair-deletion induction step (`1/2 ∉ {0, 1}` and `1/2 ≠ 1`).
   - `[TW23-E3]`: `K_1` (`n = 1, d = 0`) zero-degree witness handled at rank `0`, cutwidth `0`
     without connectedness assumptions in repaired Lemma 10.
   - `[TW23-E4]`: 14-vertex `P_7 ⊔ P_7` vs. `P_6 ⊔ P_8` formal disproof of published TW '23
     Corollary 38 (`∀ k, DuplicatorWinsRounds G H k 3 (emptyConfig 14 k)`, yet `MIso(G, H)` has a
     `rank = 0`, `cutwidth = 0` Farkas refutation — violating `Corollary 38` for every `k ≥ 3` —
     and `Iso(G, H)` has a `rank ≤ 2`, `cutwidth ≤ 4` refutation via repaired Lemma 10).

3. **Peano-Free `SA` / `C^k` / `CPLE⁺` & Four-Barrier Bridge
   (`tw23_peano_free_sa_cple_and_four_barriers_bridge`, Zero Peano Assumption):**
   Connects TW '23 directly to `SheraliAdamsCountingLogicAtlas` (simultaneous unconditional `Ω(N)`
   lower bounds on the same live CFI expander family across `CP-Width`, `SA-Degree`, `DAGRes-Width`,
   `C^k`, and `k-OWL`), `CuttingPlanesFixedDivisorCore` (`cpFixedDiv_sound` and
   `cpProof_simulates_into_cplePlus`), Baker–Gill–Solovay relativization & Aaronson–Wigderson
   algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`)
   & choice-free constructive separations (`unconditional_constructive_separations_choice_free`),
   and unconditional `V⁰` witnessed circuit lower-bound unprovability
   (`PichVTC0AndVNC1Unprovability`).

4. **Isolated Arithmetic-Consistency Capstone
   (`tw23_cutting_planes_width_wl_and_barrier_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the single
   final capstone theorem uniting TW '23 with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References

- Jacobo Torán and Florian Wörz (2023), *Cutting Planes Width and the Complexity of Graph
  Isomorphism Refutations*, SAT 2023, LIPIcs vol. 271, pp. 26:1–26:19
  (`https://doi.org/10.4230/LIPIcs.SAT.2023.26`); ECCC TR23-063
  (`https://eccc.weizmann.ac.il/report/2023/063/`).
- Jacobo Torán and Florian Wörz (2024), *Cutting Planes Width and the Complexity of Graph
  Isomorphism Refutations*, *ACM Trans. Comput. Logic* 25(4), Art. 19
  (`https://doi.org/10.1145/3677121`).
- Albert Atserias and Elitza Maneva (2013), *Sherali–Adams relaxations and indistinguishability
  in counting logics*, SIAM J. Comput. 42(1):112–137 (`https://doi.org/10.1137/120867834`).
- Samuel R. Buss and Peter Clote (1996), *Cutting planes, connectivity, and threshold logic*,
  Archive for Mathematical Logic 35(1):33–62 (`https://doi.org/10.1007/bf01845704`).
-/

set_option autoImplicit false

namespace PNP.TW23CuttingPlanesWidthWLAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.GraphOrderingPrincipleCore
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.CuttingPlanesFixedDivisorCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AtseriasManevaCFISheraliAdamsLowerBound
open PNP.SheraliAdamsCore
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCountingLogicAtlas
open PNP.TW23GraphIsoCPFormulasCore
open PNP.TW23PebbleGameCPUpperCore
open PNP.TW23WLProtectionAndCFICPLowerTheorem
open PNP.HeytingFPBinaryBridge
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Complete TW '23 `CP-Width(GI) = Θ(WL)` & `Ω(N)` CFI Suite (Peano-Free) -/

/-- **Complete TW '23 Cutting Planes Width, Weisfeiler–Leman, & CFI Lower-Bound Suite (Peano-Free):**
Unites every core theorem across Modules 1–3 without any arithmetic-consistency assumption:
1. Soundness and `0-1` faithfulness of `Iso(G, H)`, `MIso(G, H)`, and `graphIsoCNF G H`,
   together with Lemma 9 (`Iso` from `MIso`) and repaired connectedness-free Lemma 10 (`MIso` from
   `Iso` at rank `≤ 2`, cutwidth `≤ 2 * d`);
2. Lemma 22 (Hall deficient biclique-closed set), Theorem 23, and Corollaries 24–25 (simultaneous
   rank `≤ r`, cutwidth `≤ k`, and polynomial DAG size `n^{O(k)}` refutations from Spoiler's
   `k`-pebble / `C^k` / `k-OWL` victory);
3. Repaired double-counting Lemma 35, repaired simultaneous-pebbling Theorem 36, repaired
   Corollary 37, and Main Theorem 1 (`CP-Width(GI) = Θ(WL(G, H))`);
4. Unconditional linear `Ω(N)` Cutting Planes width lower bound on live unlabeled CFI expanders
   (`n / 512 < cutwidth` across `MIso`, `Iso`, and `graphIsoCNF` for every `n ≥ 1024`). -/
theorem tw23_complete_cp_width_wl_suite :
    -- (1) Soundness, 0-1 faithfulness, Lemma 9, & repaired connectedness-free Lemma 10:
    ((∀ {m : Nat} {Axiom : CPLineq m → Prop}, GeneralCPProof Axiom → ∀ a : Assignment m,
        (∀ l, Axiom l → l.eval a = true) → False) ∧
      (∀ {n : Nat} (G H : SimpleGraphSpec n),
        ((∃ a : Assignment (n * n), ∀ l, IsIsoAxiom G H l → l.eval a = true) ↔
          Nonempty (GraphIso G H)) ∧
        ((∃ a : Assignment (n * n), ∀ l, IsMIsoAxiom G H l → l.eval a = true) ↔
          Nonempty (GraphIso G H)) ∧
        ((graphIsoCNF G H).Unsatisfiable ↔ IsEmpty (GraphIso G H))) ∧
      (∀ {n : Nat} (G H : SimpleGraphSpec n) (π : GeneralCPProof (IsIsoAxiom G H)),
        ∃ π' : GeneralCPProof (IsMIsoAxiom G H),
          π'.rank ≤ π.rank ∧ π'.cutwidth ≤ π.cutwidth) ∧
      (∀ {n d : Nat} {G H : SimpleGraphSpec n},
        HasMaxDeg G d → HasMaxDeg H d →
        ∀ π : GeneralCPProof (IsMIsoAxiom G H),
          ∃ π' : GeneralCPProof (IsIsoAxiom G H),
            π'.rank ≤ π.rank + 2 ∧ π'.cutwidth ≤ max π.cutwidth (2 * d))) ∧
    -- (2) Theorem 23 & Corollary 24 simultaneous rank, cutwidth, & n^{O(k)} DAG size upper bounds:
    ((∀ {n k r : Nat} {G H : SimpleGraphSpec n} (cfg : PebbleConfig n k),
        ¬ DuplicatorWinsRounds G H k r cfg →
        ∃ deriv : GeneralCPDeriv (IsIsoAxiom G H) (posClauseLineq (setOfCfg cfg)),
          deriv.rank ≤ r ∧ deriv.cutwidth ≤ k ∧
          deriv.size ≤ (isoAxiomList G H).length + 2 * (n * n + 1) ^ k + 1) ∧
      (∀ {n k r : Nat} {G H : SimpleGraphSpec n} (φ : CountingFormula k),
        φ.IsSentence → φ.qrank ≤ r → evalSentence G φ ≠ evalSentence H φ →
        (∃ π : GeneralCPProof (IsIsoAxiom G H),
          π.rank ≤ r ∧ π.cutwidth ≤ k ∧
          π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
        (∃ π' : GeneralCPProof (IsMIsoAxiom G H),
          π'.rank ≤ r ∧ π'.cutwidth ≤ k))) ∧
    -- (3) Main Theorem 1: CP-Width(GI) = Θ(WL(G, H)) sandwich (Cor. 25 & Repaired Cor. 37):
    (∀ {n k : Nat} (G H : SimpleGraphSpec n),
      (¬ KWLIndistinguishable G H k →
        (∃ π : GeneralCPProof (IsIsoAxiom G H),
          π.cutwidth ≤ k ∧ π.rank ≤ (n * n + 1) ^ k ∧
          π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
        (∃ π' : GeneralCPProof (IsMIsoAxiom G H),
          π'.cutwidth ≤ k ∧ π'.rank ≤ (n * n + 1) ^ k)) ∧
      (2 ≤ k → KWLIndistinguishable G H k →
        (∀ π : GeneralCPProof (IsMIsoAxiom G H), min (k - 2) (k / 2) < π.cutwidth) ∧
        (∀ π : GeneralCPProof (IsIsoAxiom G H), min (k - 2) (k / 2) < π.cutwidth) ∧
        (∀ π : CPProof (graphIsoCNF G H), min (k - 2) (k / 2) < cpProofCutwidth π))) ∧
    -- (4) Unconditional linear Ω(N) Cutting Planes width lower bound on live unlabeled CFI expanders:
    (∀ (n : Nat) (hn : 1024 ≤ n),
      let G₀ := cfiExpanderGraph0 n (by omega)
      let G₁ := cfiExpanderGraph1 n (by omega)
      0 < cfiNumV (explicitCubicExpander n) ∧
      cfiNumV (explicitCubicExpander n) ≤ 182 * n ∧
      cfiNumV (explicitCubicExpander n) ≤ 93184 * (n / 512 + 1) ∧
      IsEmpty (GraphIso G₀ G₁) ∧
      (∀ π : GeneralCPProof (IsMIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
      (∀ π : GeneralCPProof (IsIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
      (∀ π : CPProof (graphIsoCNF G₀ G₁), n / 512 < cpProofCutwidth π)) :=
  ⟨⟨fun π a hsat => π.sound a hsat,
    fun G H => ⟨isoAxioms_sat_iff_iso G H, mIsoAxioms_sat_iff_iso G H,
      graphIsoCNF_unsat_iff_not_iso G H⟩,
    fun _ _ π => isoRefutation_to_mIsoRefutation π,
    fun hG hH π => mIsoRefutation_to_isoRefutation hG hH π⟩,
   ⟨fun cfg hf => tw23_theorem23_pebble_to_cp_deriv cfg hf,
    fun φ hs hq hd => tw23_corollary24_counting_to_cp_refutation φ hs hq hd⟩,
   fun G H => tw23_theorem1_cp_width_theta_wl G H,
   fun n hn => tw23_cfi_expander_linear_cp_width_lower_bound n hn⟩

/-! ## Section 2: Four Published-Proof Repairs & Concrete Counterexample Witnesses (Peano-Free) -/

/-- **Four Published-Proof Repairs & Concrete Counterexample Witnesses (Peano-Free):**
Packages kernel-checked witnesses for all four published-proof defects repaired in this
mechanization:
1. `[TW23-E1]` `P_4` (`0 ≠ 1`) refuting TW '23's unweighted Lemma 35 double-counting step, plus
   `C_6` vs. `2 K_3` (`|p| = k - 1 = 1`, `0 ≠ 1/2`) certifying sharpness of the `|p| < k - 1`
   threshold;
2. `[TW23-E2]` `3 K_2` (`k = 4`, `p = {(0, 0), (2, 2)}`, `I = {4, 1}`) refuting TW '23's
   Theorem 36 pair-deletion induction step (`1/2 ∉ {0, 1}` and `1/2 ≠ 1`);
3. `[TW23-E3]` `K_1` (`d = 0`, `|N(0)| = 0`) zero-degree witness handled at rank `0`, cutwidth `0`
   in repaired connectedness-free Lemma 10;
4. `[TW23-E4]` 14-vertex `P_7 ⊔ P_7` vs. `P_6 ⊔ P_8` formal rank-`0`, cutwidth-`0` Farkas
   disproof of published TW '23 Corollary 38 for every `k ≥ 3` (`r = 3`), together with its
   repaired Lemma 10 lift to a rank-`≤ 2`, cutwidth-`≤ 4` refutation of `Iso`. -/
theorem tw23_published_proof_repairs_and_concrete_witnesses :
    -- (1) [TW23-E1]: P_4 unweighted double-counting refutation & C_6 vs 2 K_3 threshold tightness:
    ((p4Graph.adj 1 0 = true ∧
        (∑ j : Fin 4, tw23Matrix p4Graph p4Graph 4 {(0, 2)} 1 j) = 0 ∧
        (∑ j : Fin 4, tw23Matrix p4Graph p4Graph 4 {(0, 2)} 1 j) ≠ 1) ∧
      (DuplicatorWinsBijPebble c6Graph twoK3Graph 2 ∧
        0 < tw23Zeta c6Graph twoK3Graph 2 {(0, 0)} ∧
        ({(0, 0)} : Finset (Fin 6 × Fin 6)).card = 1 ∧
        ¬ IsFractionalIso c6Graph twoK3Graph (tw23Matrix c6Graph twoK3Graph 2 {(0, 0)}))) ∧
    -- (2) [TW23-E2]: 3 K_2 pair-deletion counterexample to Theorem 36's published induction:
    (let p : Finset (Fin 6 × Fin 6) := {(0, 0), (2, 2)}
      let p4 : Finset (Fin 6 × Fin 6) := {(2, 2), (4, 4)}
      let p5 : Finset (Fin 6 × Fin 6) := {(2, 2), (4, 5)}
      tw23Matrix threeK2Graph threeK2Graph 4 p 1 1 = 1 ∧
      tw23Matrix threeK2Graph threeK2Graph 4 p4 1 0 = 1 / 2 ∧
      tw23Matrix threeK2Graph threeK2Graph 4 p4 1 1 = 1 / 2 ∧
      tw23Matrix threeK2Graph threeK2Graph 4 p5 1 1 = 1 / 2 ∧
      (1 / 2 : ℚ) * tw23Matrix threeK2Graph threeK2Graph 4 p4 1 1 +
        (1 / 2 : ℚ) * tw23Matrix threeK2Graph threeK2Graph 4 p5 1 1 ≠
        tw23Matrix threeK2Graph threeK2Graph 4 p 1 1) ∧
    -- (3) [TW23-E3]: K_1 zero-degree Lemma 10 witness without connectedness:
    ((nbrs k1Graph 0).length = 0 ∧
      HasMaxDeg k1Graph 0 ∧
      ∃ deriv : GeneralCPDeriv (IsIsoAxiom k1Graph k1Graph) (mIsoCommGe k1Graph k1Graph 0 0),
        deriv.rank = 0 ∧ deriv.cutwidth = 0) ∧
    -- (4) [TW23-E4]: Formal rank-0 / width-0 Farkas disproof of published Corollary 38:
    ((∀ k : Nat, DuplicatorWinsRounds p7p7Graph p6p8Graph k 3 (emptyConfig 14 k)) ∧
      (∃ π : GeneralCPProof (IsMIsoAxiom p7p7Graph p6p8Graph),
        π.rank = 0 ∧ π.cutwidth = 0 ∧
        ∀ k : Nat, 3 ≤ k → π.cutwidth ≤ k - 2 ∧ π.rank ≤ 3 / (k - 2)) ∧
      (∃ π' : GeneralCPProof (IsIsoAxiom p7p7Graph p6p8Graph),
        π'.rank ≤ 2 ∧ π'.cutwidth ≤ 4)) :=
  let hc6 := tw23_e1_c6_vs_2k3_tightness
  ⟨⟨tw23_e1_p4_unweighted_identity_refutation,
    ⟨hc6.1, hc6.2.1, hc6.2.2.1, hc6.2.2.2.2.2⟩⟩,
   tw23_e2_threeK2_pair_deletion_refutation,
   tw23_e3_k1_zero_degree_witness,
   tw23_e4_corollary38_formal_disproof⟩

/-! ## Section 3: Peano-Free `SA` / `C^k` / `CPLE⁺` & Four-Barrier Bridge -/

/-- **Peano-Free `SA` / `C^k` / `CPLE⁺` & Four-Barrier Bridge (Zero Peano Assumption):**
Bridges TW '23 Cutting Planes width directly to:
1. Simultaneous unconditional `Ω(N)` lower bounds on the same live unlabeled CFI expander pair
   across `CP-Width`, `SA-Degree`, `DAGRes-Width`, `C^k`, and `k-OWL`
   (`SheraliAdamsCountingLogicAtlas`);
2. Fixed-divisor `CP_q` soundness and `CP ≤_p CPLE⁺` simulation (`CuttingPlanesFixedDivisorCore`);
3. Baker–Gill–Solovay relativization & Aaronson–Wigderson algebrization (`AlgebrizationBarrier`);
4. Razborov–Rudich natural proofs (`NaturalProofsBarrier`) & choice-free constructive separations
   (`unconditional_constructive_separations_choice_free`);
5. Unconditional `V⁰` witnessed circuit lower-bound unprovability (`PichVTC0AndVNC1Unprovability`). -/
theorem tw23_peano_free_sa_cple_and_four_barriers_bridge :
    -- (1) Simultaneous Ω(N) CP-Width + SA-Degree + DAGRes-Width + C^k + k-OWL on live CFI expanders:
    (∀ (n : Nat) (hn : 1024 ≤ n),
      let G₀ := cfiExpanderGraph0 n (by omega)
      let G₁ := cfiExpanderGraph1 n (by omega)
      let k := n / 256
      IsEmpty (GraphIso G₀ G₁) ∧
      (graphIsoCNF G₀ G₁).Unsatisfiable ∧
      CountingLogicEquiv G₀ G₁ k ∧
      KWLIndistinguishable G₀ G₁ k ∧
      (∀ π : GeneralCPProof (IsMIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
      (∀ π : GeneralCPProof (IsIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
      (∀ π : CPProof (graphIsoCNF G₀ G₁), n / 512 < cpProofCutwidth π) ∧
      (∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree) ∧
      (∀ π : DAGResProof (graphIsoCNF G₀ G₁), k - 1 ≤ π.width)) ∧
    -- (2) CuttingPlanesFixedDivisorCore CP_q soundness & CP <=_p CPLE^+ bridge:
    ((∀ {q m : Nat} {cnf : CNF m}, CPFixedDivProof q cnf → cnf.Unsatisfiable) ∧
      (∀ {m : Nat} {cnf : CNF m} (π : CPProof cnf),
        ∃ π' : CPLEPlusProof cnf, π'.size ≤ π.size)) ∧
    -- (3) Relativization & Algebrization barriers (AlgebrizationBarrier, Peano-free):
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
            PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      ((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    -- (4) Razborov–Rudich natural proofs barrier & choice-free constructive separations:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (5) Unconditional V⁰ witnessed circuit lower-bound unprovability (Pich / Krajíček):
    (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] []
        [.bExStr 1 lenTerm
          (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) :=
  let h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  ⟨fun n hn =>
      let hcp := tw23_cfi_expander_linear_cp_width_lower_bound n hn
      let ham := am13_pillar3_cfi_linear_lower_bounds n (by omega)
      ⟨hcp.2.2.2.1, ham.2.2.2.2.1, ham.2.2.2.2.2.2.1, ham.2.2.2.2.2.2.2.1,
       hcp.2.2.2.2.1, hcp.2.2.2.2.2.1, hcp.2.2.2.2.2.2,
       ham.2.2.2.2.2.2.2.2.2.2.2.1, ham.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨fun π => cpFixedDiv_sound π,
    fun π => cpProof_simulates_into_cplePlus π⟩,
   ⟨⟨h3.1.1, h3.1.2.1⟩,
    ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    unconditional_constructive_separations_choice_free.1,
    unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **TW '23 Cutting Planes Width, Weisfeiler–Leman, & Four-Barrier Complexity Capstone
(Isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Isolates the Peano arithmetic consistency assumption exclusively to this single final capstone
theorem, uniting:
1. Headline TW '23 `CP-Width(GI) = Θ(WL(G, H))` characterization, unconditional `Ω(N)` CFI
   Cutting Planes width lower bound, and formal rank-`0`, cutwidth-`0` Farkas disproof of
   published Corollary 38 on `P_7 ⊔ P_7` vs. `P_6 ⊔ P_8`;
2. The repository's four-barrier & escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem tw23_cutting_planes_width_wl_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline TW '23 CP-Width = Θ(WL), Ω(N) CFI lower bound, & Corollary 38 disproof:
    ((∀ {n k : Nat} (G H : SimpleGraphSpec n),
        (¬ KWLIndistinguishable G H k →
          ∃ π : GeneralCPProof (IsIsoAxiom G H),
            π.cutwidth ≤ k ∧ π.rank ≤ (n * n + 1) ^ k ∧
            π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
        (2 ≤ k → KWLIndistinguishable G H k →
          ∀ π : GeneralCPProof (IsMIsoAxiom G H), min (k - 2) (k / 2) < π.cutwidth)) ∧
      (∀ (n : Nat) (hn : 1024 ≤ n),
        let G₀ := cfiExpanderGraph0 n (by omega)
        let G₁ := cfiExpanderGraph1 n (by omega)
        IsEmpty (GraphIso G₀ G₁) ∧
        (∀ π : GeneralCPProof (IsMIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
        (∀ π : GeneralCPProof (IsIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
        (∀ π : CPProof (graphIsoCNF G₀ G₁), n / 512 < cpProofCutwidth π)) ∧
      ((∀ k : Nat, DuplicatorWinsRounds p7p7Graph p6p8Graph k 3 (emptyConfig 14 k)) ∧
        (∃ π : GeneralCPProof (IsMIsoAxiom p7p7Graph p6p8Graph),
          π.rank = 0 ∧ π.cutwidth = 0))) ∧
    -- (2) Four-barrier & escape-route synthesis (isolated Peano consistency):
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat) (w : GrandBarrierSynthesis.Word),
          w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ (p : BinaryMachine.Program) (x : GrandBarrierSynthesis.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  let hb := four_barrier_and_escape_route_synthesis
  let hdis := tw23_e4_corollary38_formal_disproof
  ⟨⟨fun G H =>
      let h1 := tw23_theorem1_cp_width_theta_wl G H
      ⟨fun h => (h1.1 h).1, fun hk hkwl => (h1.2 hk hkwl).1⟩,
    fun n hn =>
      let hcp := tw23_cfi_expander_linear_cp_width_lower_bound n hn
      ⟨hcp.2.2.2.1, hcp.2.2.2.2.1, hcp.2.2.2.2.2.1, hcp.2.2.2.2.2.2⟩,
    ⟨hdis.1, let ⟨π, hr, hw, _⟩ := hdis.2.1; ⟨π, hr, hw⟩⟩⟩,
   ⟨hb.1.1.2.2.2.2.2.2,
    hb.1.2,
    hb.2.1.2,
    hb.2.2.1.1,
    hb.2.2.2.1⟩⟩

end PNP.TW23CuttingPlanesWidthWLAtlas
