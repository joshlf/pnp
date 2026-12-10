/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore
import PNP.SB22HardFamiliesAndTreeQResCore
import PNP.SB22ReductionlessLDQResTheoremCore
import PNP.SB22ReductionlessAndInterleavedSeparationsCore
import PNP.SB22TailOperatorStrategyAndCostCore
import PNP.SB22TailOperatorQBFHierarchyTheorem
import PNP.QBFCapacityQResLowerBounds
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Beyond Q-Resolution Hierarchy & QBF Separation Atlas (SB '22)

This top-level atlas integrates all six core mechanization modules—with zero direct Mathlib
imports—for Agnes Schleitzer and Olaf Beyersdorff (*"Classes of Hard Formulas for QBF Resolution"*,
*25th International Conference on Theory and Applications of Satisfiability Testing (SAT 2022)*,
LIPIcs Vol. 236, Art. 5, pp. 5:1–5:19, `https://doi.org/10.4230/LIPIcs.SAT.2022.5`; journal
version *Journal of Artificial Intelligence Research (JAIR)* 77, 2023, pp. 1369–1411,
`https://doi.org/10.1613/jair.1.14710`), bridging the Figure 1 QBF proof-complexity hierarchy to
the repository's QBF semantic-capacity framework and four meta-mathematical complexity barriers:

1. **Complete SB '22 QBF Separation & Meta-Theorem Suite (`sb22_complete_qbf_separation_suite`,
   Peano-Free):**
   Unites `Lemma 21` (minimal unsatisfiability of `Def. 1` families), repaired `Theorem 12`
   (exponential `QU-Res` / `Q-Res` hardness under `HasDisjointWinningPair`), concrete hard families
   (`EQ`, `IC^{EQ}`, `EC^{EQ}`, `SC^{XOR}`, `SC^{RG}` in `Cor. 24`), `Theorem 27` (total-cost lower
   bounds for `Tree-Q-Res`, `Tree-QU-Res`, and `Tree-Q-EF`), `Theorem 25` & `Cor. 26` / `Cor. 28` /
   `Prop. 29` (reductionless `LD-Q-Res` and treelike reductionless `LD-Q-Res` exponentially
   separating `QU-Res` and `Tree-Q-EF`), `Example 30` & `Prop. 31` (`il SC^{EQ}_n` exponentially
   separating DAG `Q-Res` from `Tree-Q-Res`, `Tree-QU-Res`, and `Tree-Q-EF`), repaired `Theorem 34`
   & `Example 41` (`tl SC^{EQ}_n` and all three minimal singleton target sets `F₁, F₂, F₃`
   exponentially separating `Q-Res` from `QU-Res`), and physical clocked `BinaryMachine`
   polynomial-time (`BMPolyTimeFn`, `Type 0`) generators `genEqFormulaWord`, `genIlSCEQWord`, and
   `genTlSCEQWord` with self-delimiting `decRawPCNFW` round-trip soundness.
2. **Eight Published-Proof Repairs & Concrete Counterexample Witnesses
   (`sb22_published_proof_repairs_and_concrete_witnesses`, Peano-Free):**
   Packages kernel-checked witnesses for `[SB22-E1]` (`IC` unit clauses vs. strict `2`-CNF
   `strictCyclic2CNF`), `[SB22-E2]` (exact `|F_{a,b}| = (2^b)^{2^a} - 2^b` giving `14 ≠ 16` at
   `(2, 1)` and `12 ≠ 16` at `(1, 2)`), `[SB22-E3]` (`Lemma 36(ii)` `k > j₀`-only falsification vs.
   repaired `∀ k ≠ j₀`), `[SB22-E4]` (tautology-guard witness blocking universal-pivot lift in
   `Lemma 38`), `[SB22-E5]` (`avoid3SC2Compose` `qbfCost = 3 < 2^2` refuting unguarded `Theorem 12`),
   `[SB22-E6]` (`ldResolveCompat` self-star witness on `u < x`), `[SB22-E7]` (`gatedIlSCEQ n`
   exponential counterexample `qbfCost ϕ' ≤ n + 1 < 2^n ≤ qbfTotalCost` refuting unguarded
   `Lemma 37` alongside repaired `qbfTargetTotalCost`), and `[P2-SB22-E1]` (`ncDom04PCNF` refuting
   naive `cb = false` top-down extraction vs. post-order literal-inheriting extraction).
3. **Peano-Free QBF Capacity & Four-Barrier Bridge
   (`sb22_peano_free_qbf_capacity_and_four_barriers_bridge`, Zero Peano Assumption):**
   Connects SB '22 directly to `QBFCapacityQResLowerBounds` (`quRes_size_ge_qbfCost` and
   `qRes_size_ge_qbfCost`), Baker–Gill–Solovay relativization and Aaronson–Wigderson algebrization
   (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), choice-free
   constructive separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`),
   and unconditional `V⁰` witnessed circuit lower-bound unprovability
   (`PichVTC0AndVNC1Unprovability`).
4. **Isolated Arithmetic-Consistency Capstone
   (`sb22_beyond_qresolution_hierarchy_and_barrier_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the single
   final capstone theorem.
-/

set_option autoImplicit false

namespace PNP.SB22BeyondQResolutionHierarchyAtlas

open PNP.QBFProofComplexityCore
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds
open PNP.LongDistanceQResCore
open PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore
open PNP.SB22HardFamiliesAndTreeQResCore
open PNP.SB22ReductionlessLDQResTheoremCore
open PNP.SB22ReductionlessAndInterleavedSeparationsCore
open PNP.SB22TailOperatorStrategyAndCostCore
open PNP.SB22TailOperatorQBFHierarchyTheorem
open PNP.HeytingFPBinaryBridge
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Complete SB '22 QBF Separation & Meta-Theorem Suite (Peano-Free) -/

/-- **Complete SB '22 QBF Proof-Complexity Separation & Meta-Theorem Suite (Peano-Free):**
Unites every meta-theorem, concrete separating family across Figure 1 (`Q-Res`, `QU-Res`,
`Tree-Q-Res`, `Tree-QU-Res`, `Tree-Q-EF`, reductionless `LD-Q-Res`, and treelike reductionless
`LD-Q-Res`), and physical clocked `BinaryMachine` (`BMPolyTimeFn`, `Type 0`) generator without any
arithmetic-consistency assumption. -/
theorem sb22_complete_qbf_separation_suite :
    -- (1) Def. 1 minimal unsatisfiability (Lemma 21), repaired Theorem 12, Cor. 24, & Theorem 27:
    ((∀ (steps : List Def1Step), def1StepsValid steps → IsMinUnsatQCNF (def1Build steps)) ∧
      (∀ {n : Nat} (Φ : DisjointGadgetFamily n),
        (∀ i : Fin n, HasDisjointWinningPair (Φ.gadgets i)) →
        ∀ (cs ds : List QClause) (hcs_len : cs.length = n),
          IsCriticalSet cs ds →
          ∀ (varsT : List Nat) (hndT : varsT.Nodup)
            (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
            (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT),
            let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
            evalPCNF Ψ = false ∧ (1 ≤ n → 2 ^ n ≤ qbfCost Ψ) ∧
            (∀ π : QUResProof Ψ, 2 ^ n ≤ π.size) ∧ (∀ π : QResProof Ψ, 2 ^ n ≤ π.size)) ∧
      (∀ (n : Nat) (F : Fin n → (Fin 2 → Bool) → (Fin 1 → Bool))
          (hnc : ∀ i : Fin n, ∃ x₀ x₁ : Fin 2 → Bool, F i x₀ ≠ F i x₁),
        (scRGFormula n F hnc).matrix.length = 4 * n + 1 ∧
        evalPCNF (scRGFormula n F hnc) = false ∧
        (1 ≤ n → 2 ^ n ≤ qbfCost (scRGFormula n F hnc)) ∧
        (∀ π : QUResProof (scRGFormula n F hnc), 2 ^ n ≤ π.size) ∧
        (∀ π : TreeQEFProof (scRGFormula n F hnc), 2 ^ n ≤ π.size)) ∧
      (∀ {Φ : PCNF} (π : TreeQResProof Φ), qbfTotalCost Φ ≤ π.size) ∧
      (∀ {Φ : PCNF} (π : TreeQUResProof Φ), qbfTotalCost Φ ≤ π.size) ∧
      (∀ {Φ : PCNF} (π : TreeQEFProof Φ), qbfTotalCost Φ ≤ π.size)) ∧
    -- (2) Reductionless LD-Q-Res vs QU-Res (Cor. 26) & Tree-Redless LD-Q-Res vs Tree-Q-EF:
    ((∀ (n : Nat) (F : Fin n → (Fin 2 → Bool) → (Fin 1 → Bool))
          (hnc : ∀ i : Fin n, ∃ x₀ x₁ : Fin 2 → Bool, F i x₀ ≠ F i x₁),
        (∃ π : RedlessLDQResProof (eqFormula n), π.size ≤ 5 * n + 1) ∧
        (∀ π : QUResProof (eqFormula n), 2 ^ n ≤ π.size) ∧
        (∃ π : RedlessLDQResProof (scRGFormula n F hnc), π.size ≤ 9 * n + 1) ∧
        (∀ π : QUResProof (scRGFormula n F hnc), 2 ^ n ≤ π.size)) ∧
      (∀ n : Nat,
        (∃ π : TreeRedlessLDQResProof (eqFormula n), π.size ≤ 5 * n + 1) ∧
        (∀ π : TreeQEFProof (eqFormula n), 2 ^ n ≤ π.size) ∧
        (∀ π : TreeQResProof (eqFormula n), 2 ^ n ≤ π.size) ∧
        (∀ π : TreeQUResProof (eqFormula n), 2 ^ n ≤ π.size))) ∧
    -- (3) Interleaved il SC^{EQ}_n DAG Q-Res vs Tree-Q-Res / Tree-QU-Res / Tree-Q-EF (Ex. 30 / Prop. 31):
    (∀ n : Nat,
      (∃ π : QResProof (ilSCEQFormula n), π.size = 7 * n + 1) ∧
      qbfCost (ilSCEQFormula n) ≤ 2 ∧
      qbfTotalCost (ilSCEQFormula n) = 2 ^ n ∧
      (∀ π : TreeQResProof (ilSCEQFormula n), 2 ^ n ≤ π.size) ∧
      (∀ π : TreeQUResProof (ilSCEQFormula n), 2 ^ n ≤ π.size) ∧
      (∀ π : TreeQEFProof (ilSCEQFormula n), 2 ^ n ≤ π.size)) ∧
    -- (4) Tail-extension Q-Res <p QU-Res meta-theorem (Thm. 34) & Example 41 (all 3 singleton targets):
    ((∀ {Φ : PCNF} {F : List QClause} {eVars : List Nat}
          {hlenE : eVars.length = (univVars Φ.qprefix).length}
          {hndE : eVars.Nodup}
          {hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix}
          {hF_sub : ∀ c ∈ F, c ∈ Φ.matrix},
        evalPCNF Φ = false → (π : QResProof Φ) →
        (∀ πQ : QResProof (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub),
          qbfTargetTotalCost Φ F ≤ 2 * πQ.size) ∧
        (∃ πU : QUResProof (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub),
          πU.size ≤ 3 * (univVars Φ.qprefix).length +
            F.length * ((univVars Φ.qprefix).length + 1) + π.size)) ∧
      (∀ Φ : PCNF, qbfTargetTotalCost Φ Φ.matrix = qbfTotalCost Φ) ∧
      (∀ n : Nat,
        IsTargetClauseSet (ilSCEQFormula n) [ilTClause n] ∧
        qbfTargetTotalCost (ilSCEQFormula n) [ilTClause n] = 2 ^ n ∧
        (∀ πQ : QResProof (tlSCEQFormula n), 2 ^ n ≤ 2 * πQ.size) ∧
        (∃ πU : QUResProof (tlSCEQFormula n), πU.size ≤ 11 * n + 2)) ∧
      (∀ (n : Nat), 1 ≤ n →
        let F₂ : List QClause := [ilEqNegClause (n - 1)]
        let F₃ : List QClause := [ilEqPosClause (n - 1)]
        let eVars := (List.range n).map (fun i => 3 * n + i)
        ∃ (hlenE : eVars.length = (univVars (ilSCEQFormula n).qprefix).length)
          (hndE : eVars.Nodup)
          (hdisjE : ∀ e ∈ eVars, e ∉ prefixVars (ilSCEQFormula n).qprefix)
          (hF2 : ∀ c ∈ F₂, c ∈ (ilSCEQFormula n).matrix)
          (hF3 : ∀ c ∈ F₃, c ∈ (ilSCEQFormula n).matrix),
          let ϕ2 := tailQBF (ilSCEQFormula n) F₂ eVars hlenE hndE hdisjE hF2
          let ϕ3 := tailQBF (ilSCEQFormula n) F₃ eVars hlenE hndE hdisjE hF3
          (IsTargetClauseSet (ilSCEQFormula n) F₂ ∧
            2 ^ (n - 1) ≤ qbfTargetTotalCost (ilSCEQFormula n) F₂ ∧
            (∀ πQ : QResProof ϕ2, 2 ^ (n - 1) ≤ 2 * πQ.size) ∧
            (∃ πU : QUResProof ϕ2, πU.size ≤ 11 * n + 2)) ∧
          (IsTargetClauseSet (ilSCEQFormula n) F₃ ∧
            2 ^ (n - 1) ≤ qbfTargetTotalCost (ilSCEQFormula n) F₃ ∧
            (∀ πQ : QResProof ϕ3, 2 ^ (n - 1) ≤ 2 * πQ.size) ∧
            (∃ πU : QUResProof ϕ3, πU.size ≤ 11 * n + 2)))) ∧
    -- (5) Physical clocked BinaryMachine polynomial-time (BMPolyTimeFn, Type 0) family generators:
    ((BMPolyTimeFn genEqFormulaWord ∧
        ∀ w : HeytingRefutationLattice.Word,
          decRawPCNFW (genEqFormulaWord w) =
            some ((eqFormula w.length).qprefix, (eqFormula w.length).matrix)) ∧
      (BMPolyTimeFn genIlSCEQWord ∧
        ∀ w : HeytingRefutationLattice.Word,
          decRawPCNFW (genIlSCEQWord w) =
            some ((ilSCEQFormula w.length).qprefix, (ilSCEQFormula w.length).matrix)) ∧
      (BMPolyTimeFn genTlSCEQWord ∧
        ∀ w : HeytingRefutationLattice.Word,
          decRawPCNFW (genTlSCEQWord w) =
            some ((tlSCEQFormula w.length).qprefix, (tlSCEQFormula w.length).matrix))) := by
  refine ⟨⟨sb22_lemma21_def1_minUnsat,
      fun Φ hdisj cs ds hcs_len hcrit varsT hndT hdisjT hwf =>
        sb22_theorem12_quRes_exp_lower_bound Φ hdisj cs ds hcs_len hcrit varsT hndT hdisjT hwf,
      sb22_corollary24_scRG_quRes_lower_bound,
      fun π => (sb22_theorem27_treeQRes_size_ge_qbfTotalCost π).2.2.2,
      fun π => (sb22_theorem27_treeQURes_size_ge_qbfTotalCost π).2.2.2,
      fun π => (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.2.2⟩,
    ⟨sb22_corollary26_redlessLDQRes_separates_quRes,
      sb22_corollary28_and_proposition29_treeRedless_separates_treeQEF⟩,
    sb22_proposition31_ilSCEQ_separates_dag_vs_tree,
    ⟨fun hfal π => sb22_theorem34_tail_separates_qRes_from_quRes hfal π,
      qbfTargetTotalCost_full_eq_qbfTotalCost,
      sb22_example41_tlSCEQ_canonical,
      fun n hn => ?_⟩,
    ⟨bmPolyTimeFn_genEqFormulaWord,
      bmPolyTimeFn_genIlSCEQWord,
      bmPolyTimeFn_genTlSCEQWord⟩⟩
  have h3 := sb22_example41_all_three_singleton_targets n hn
  exact ⟨_, _, _, _, _, h3⟩

/-! ## Section 2: Eight Published-Proof Repairs & Concrete Counterexample Witnesses -/

/-- **Kernel-Verified Witnesses for All Eight Published-Proof Repairs (`[SB22-E1..E7]` &
`[P2-SB22-E1]`):**
Certifies every formal defect found during zero-black-box mechanization together with its exact
repaired theorem or counterexample family:
1. **`[SB22-E1]`:** `icCritClauses` contains two unit clauses (`i = 1` gives `1 - 2 < 0`), repaired
   by strict `2`-CNF `strictCyclic2CNFEQ m` (`2 ^ (m + 2)` `QU-Res` / `Tree-Q-EF` lower bound);
2. **`[SB22-E2]`:** Exact non-constant function count `|F_{a,b}| = (2^b)^{2^a} - 2^b` (`14 ≠ 16` at
   `(2, 1)`, `12 ≠ 16` at `(1, 2)`, `2` at `(1, 1)`);
3. **`[SB22-E3]`:** `Lemma 36(ii)` `k > j₀`-only assignment falsifies `{u_0, v_0, e_0}` at
   `n = 2, j₀ = 1`, whereas the repaired `∀ k ≠ j₀` assignment satisfies all tail clauses;
4. **`[SB22-E4]`:** Universal-pivot resolution on lifted tail clauses `{u_0, v_0, e_0}` and
   `{¬u_0, ¬v_0, e_0}` is blocked by the non-tautology guard (`isNonTaut c = false`);
5. **`[SB22-E5]`:** `avoid3SC2Compose` satisfies `evalPCNF = false` and `qbfCost = 3 < 2^2 = 4`,
   refuting unguarded `Theorem 12` without `HasDisjointWinningPair`;
6. **`[SB22-E6]`:** `ldResolveCompat` rejects self-star resolution on universal `1 < 2` (`= false`);
7. **`[SB22-E7]`:** `gatedIlSCEQ n` satisfies `IsTargetClauseSet`, `evalPCNF = false`, and
   `2 ^ n ≤ qbfTotalCost`, yet its pooled-tail QBF has `qbfCost ϕ' ≤ n + 1` (exponential
   refutation of unguarded `Lemma 37`, paired with repaired `qbfTargetTotalCost` in
   `sb22_lemma37_repaired`);
8. **`[P2-SB22-E1]`:** `ncDom04PCNF` refutes naive `cb = false` top-down extraction (`evalMatrix =
   true`) while the post-order literal-inheriting extractor wins on all plays (`qbfTotalCost ≤ 3`). -/
theorem sb22_published_proof_repairs_and_concrete_witnesses :
    -- (1) [SB22-E1] IC unit-clause defect & strict 2-CNF cyclic repair:
    ((∀ (n : Nat), 2 ≤ n → ∀ offset : Nat,
        [⟨offset, true⟩] ∈ icCritClauses n offset ∧
        ([⟨offset, true⟩] : QClause).length = 1 ∧
        [⟨offset + (n - 2), false⟩] ∈ icCritClauses n offset ∧
        ([⟨offset + (n - 2), false⟩] : QClause).length = 1) ∧
      (∀ (m : Nat) (hm : 2 ≤ m),
        evalPCNF (strictCyclic2CNFEQ m hm) = false ∧
        2 ^ (m + 2) ≤ qbfCost (strictCyclic2CNFEQ m hm) ∧
        (∀ π : QUResProof (strictCyclic2CNFEQ m hm), 2 ^ (m + 2) ≤ π.size))) ∧
    -- (2) [SB22-E2] Exact |F_{a,b}| formula & concrete counts (14 ≠ 16, 12 ≠ 16, 2):
    ((∀ a b : Nat, (nonConstBoolFns a b).length = (2 ^ b) ^ (2 ^ a) - 2 ^ b) ∧
      (nonConstBoolFns 2 1).length = 14 ∧ (nonConstBoolFns 2 1).length ≠ 16 ∧
      (nonConstBoolFns 1 2).length = 12 ∧ (nonConstBoolFns 1 2).length ≠ 16 ∧
      (nonConstBoolFns 1 1).length = 2) ∧
    -- (3) [SB22-E3] Lemma 36(ii) n = 2 counterexample & repaired assignment:
    (let tail2 := (tailGadgetClauses [0, 1] [4, 5]).map (doubleClause [0, 1] [2, 3]);
      evalMatrix tail2 (fun x => x == 3) = false ∧
      evalMatrix tail2 (fun x => (x == 3) || (x == 4)) = true) ∧
    -- (4) [SB22-E4] Tautology-guard witness blocking universal-pivot lift in Lemma 38:
    (let cL : QClause := [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩];
      let cR : QClause := [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩];
      ∀ c : QClause,
        cL.all (fun l => decide (l = ⟨0, true⟩) || decide (l ∈ c)) = true →
        cR.all (fun l => decide (l = ⟨0, false⟩) || decide (l ∈ c)) = true →
        isNonTaut c = false) ∧
    -- (5) [SB22-E5] avoid3SC2Compose refuting unguarded Theorem 12 (qbfCost = 3 < 2^2):
    (evalPCNF avoid3SC2Compose = false ∧
      qbfCost avoid3SC2Compose = 3 ∧ qbfCost avoid3SC2Compose < 2 ^ 2) ∧
    -- (6) [SB22-E6] LD-Q-Res self-star witness (u = 1 < x = 2):
    (let P : Prefix := [(.exist, 0), (.univ, 1), (.exist, 2)];
      ldResolveCompat P 2 [⟨2, .pos⟩, ⟨1, .star⟩] [⟨2, .neg⟩, ⟨1, .star⟩] = false) ∧
    -- (7) [SB22-E7] gatedIlSCEQ n exponential counterexample to unguarded Lemma 37:
    (∀ n : Nat, 1 ≤ n →
      let Φ := gatedIlSCEQ n
      let F : List QClause := [[⟨0, true⟩]]
      let vVars : List Nat := (List.range n).map (fun i => 3 * n + 1 + i)
      let eVars : List Nat := (List.range n).map (fun i => 4 * n + 1 + i)
      ∃ (hlenV : vVars.length = (univVars Φ.qprefix).length)
        (hlenE : eVars.length = (univVars Φ.qprefix).length)
        (hndV : vVars.Nodup) (hndE : eVars.Nodup)
        (hdisjV : ∀ v ∈ vVars, v ∉ prefixVars Φ.qprefix)
        (hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix)
        (hdisjVE : ∀ v ∈ vVars, v ∉ eVars)
        (hF_sub : ∀ c ∈ F, c ∈ Φ.matrix),
        let ϕ' := pooledTailQBF Φ F vVars eVars hlenV hlenE hndV hndE hdisjV hdisjE hdisjVE hF_sub
        IsTargetClauseSet Φ F ∧ evalPCNF Φ = false ∧
        2 ^ n ≤ qbfTotalCost Φ ∧ qbfCost ϕ' ≤ n + 1) ∧
    -- (8) [P2-SB22-E1] ncDom04PCNF naive cb=false failure vs post-order extractor victory:
    (let eTrue : QAssign := fun v => decide (v = 0);
      let st1 := ncDom04NaiveStep 1 1 (updateAssign (fun _ => false) 0 (eTrue 0)) ncDom04Proof.root;
      let cur2 := updateAssign (updateAssign (fun _ => false) 0 (eTrue 0)) 1 st1.1;
      let st3 := ncDom04NaiveStep 3 3 (updateAssign cur2 2 (eTrue 2)) st1.2;
      let naivePlay := updateAssign (updateAssign cur2 2 (eTrue 2)) 3 st3.1;
      (st1.1 = false ∧ st3.1 = false ∧ evalMatrix ncDom04PCNF.matrix naivePlay = true) ∧
      ((extractTreeQResStrategy (Φ := ncDom04PCNF) ncDom04Proof.root).falsifies ∧
        evalPCNF ncDom04PCNF = false ∧ qbfTotalCost ncDom04PCNF ≤ 3)) := by
  refine ⟨⟨fun n hn off =>
        let h := sb22_e1_ic_has_unit_clauses n hn off
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
      fun m hm =>
        let h := sb22_e1_strictCyclic2CNF_quRes_lower_bound m hm
        ⟨h.1, h.2.1, h.2.2.1⟩⟩,
    ⟨sb22_e2_exact_fab_count, sb22_e2_concrete_counts⟩,
    sb22_e3_lemma36_counterexample,
    sb22_e4_univ_pivot_lift_tautology_blocked,
    sb22_e5_avoid3_theorem12_counterexample,
    sb22_e6_ldResolveCompat_self_star_witness.2.2.2,
    fun n hn => ⟨_, _, _, _, _, _, _, _, sb22_e7_lemma37_exponential_counterexample n hn⟩,
    ⟨sb22_p2_e1_nc_dom_04_witness.1,
      sb22_p2_e1_nc_dom_04_witness.2.2.2⟩⟩

/-! ## Section 3: Peano-Free QBF Capacity & Four-Barrier Bridge -/

/-- **Peano-Free QBF Capacity & Four-Barrier Bridge (Zero Peano Assumption):**
Bridges SB '22 QBF proof-complexity separations directly to:
1. `QBFCapacityQResLowerBounds` (`quRes_size_ge_qbfCost` and `qRes_size_ge_qbfCost`);
2. Baker–Gill–Solovay relativization (`bstar` collapse, `sepOracle` separation) &
   Aaronson–Wigderson algebrization (`algExtOracle` collapse and separation);
3. Razborov–Rudich natural proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`) &
   choice-free constructive separations (`unconditional_constructive_separations_choice_free`);
4. Unconditional `V⁰` witnessed circuit lower-bound unprovability
   (`PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional`). -/
theorem sb22_peano_free_qbf_capacity_and_four_barriers_bridge :
    -- (1) Live QBF semantic-capacity lower bounds for QU-Res and Q-Res:
    ((∀ {Φ : PCNF} (π : QUResProof Φ), qbfCost Φ ≤ π.size) ∧
      (∀ {Φ : PCNF} (π : QResProof Φ), qbfCost Φ ≤ π.size)) ∧
    -- (2) Relativization & Algebrization barriers (AlgebrizationBarrier, Peano-free):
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
    -- (3) Razborov–Rudich natural proofs barrier & choice-free constructive separations:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Unconditional V⁰ witnessed circuit lower-bound unprovability (Pich / Krajíček):
    (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] []
        [.bExStr 1 lenTerm
          (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) :=
  let h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  ⟨⟨fun π => quRes_size_ge_qbfCost π,
    fun π => qRes_size_ge_qbfCost π⟩,
   ⟨⟨h3.1.1, h3.1.2.1⟩,
    ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    unconditional_constructive_separations_choice_free.1,
    unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **SB '22 Beyond Q-Resolution Hierarchy & Four-Barrier Complexity Capstone
(Isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Isolates the Peano arithmetic consistency assumption exclusively to this final capstone theorem,
uniting:
1. Headline SB '22 Figure 1 exponential separations (`Cor. 26` reductionless `LD-Q-Res` vs. `QU-Res`,
   `Prop. 29` treelike reductionless `LD-Q-Res` vs. `Tree-Q-EF`, `Prop. 31` DAG `Q-Res` vs.
   `Tree-Q-EF`, `Ex. 41` tail-extended `Q-Res <ₚ QU-Res`), clocked `BMPolyTimeFn` generators, and
   concrete repair witnesses (`[SB22-E2]`, `[SB22-E5]`, `[SB22-E7]`);
2. The repository's four-barrier & escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem sb22_beyond_qresolution_hierarchy_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline SB '22 Figure 1 separations, clocked generators, & key repair witnesses:
    ((∀ n : Nat,
        (∃ π : TreeRedlessLDQResProof (eqFormula n), π.size ≤ 5 * n + 1) ∧
        (∀ π : QUResProof (eqFormula n), 2 ^ n ≤ π.size) ∧
        (∀ π : TreeQEFProof (eqFormula n), 2 ^ n ≤ π.size)) ∧
      (∀ n : Nat,
        (∃ π : QResProof (ilSCEQFormula n), π.size = 7 * n + 1) ∧
        (∀ π : TreeQEFProof (ilSCEQFormula n), 2 ^ n ≤ π.size)) ∧
      (∀ n : Nat,
        (∀ πQ : QResProof (tlSCEQFormula n), 2 ^ n ≤ 2 * πQ.size) ∧
        (∃ πU : QUResProof (tlSCEQFormula n), πU.size ≤ 11 * n + 2)) ∧
      (BMPolyTimeFn genEqFormulaWord ∧ BMPolyTimeFn genIlSCEQWord ∧ BMPolyTimeFn genTlSCEQWord) ∧
      ((nonConstBoolFns 2 1).length = 14 ∧ (nonConstBoolFns 1 2).length = 12 ∧
        qbfCost avoid3SC2Compose = 3)) ∧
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
  ⟨⟨fun n =>
      ⟨(sb22_corollary28_and_proposition29_treeRedless_separates_treeQEF n).1,
       (sb22_example14_eq_quRes_lower_bound n).2.2.1,
       (sb22_corollary28_and_proposition29_treeRedless_separates_treeQEF n).2.1⟩,
    fun n =>
      ⟨(sb22_proposition31_ilSCEQ_separates_dag_vs_tree n).1,
       (sb22_proposition31_ilSCEQ_separates_dag_vs_tree n).2.2.2.2.2⟩,
    fun n =>
      ⟨(sb22_example41_tlSCEQ_canonical n).2.2.1,
       (sb22_example41_tlSCEQ_canonical n).2.2.2⟩,
    ⟨bmPolyTimeFn_genEqFormulaWord.1,
     bmPolyTimeFn_genIlSCEQWord.1,
     bmPolyTimeFn_genTlSCEQWord.1⟩,
    ⟨sb22_e2_concrete_counts.1,
     sb22_e2_concrete_counts.2.2.1,
     sb22_e5_avoid3_theorem12_counterexample.2.1⟩⟩,
   ⟨hb.1.1.2.2.2.2.2.2,
    hb.1.2,
    hb.2.1.2,
    hb.2.2.1.1,
    hb.2.2.2.1⟩⟩

end PNP.SB22BeyondQResolutionHierarchyAtlas
