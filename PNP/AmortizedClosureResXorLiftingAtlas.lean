/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebrizationBarrier
import PNP.EI25BoundedDepthResXorTseitinLB
import PNP.EI25ClosureAndAmortizedClosureCore
import PNP.EI25MSS15TowerAndKeyLemmaCore
import PNP.EI25OneStiflingResXorLiftingCore
import PNP.EI25TwoStiflingRandomWalkCore
import PNP.GrandBarrierSynthesis
import PNP.NaturalProofsBarrier
import PNP.ParisWilkieAC0FregeIndependence
import PNP.PichVTC0AndVNC1Unprovability
import PNP.ResXorStiflingBoundedDepthLB
import PNP.SelfReduciblePSPACE
import PNP.TreeResXorAndAtlas

/-!
# Amortized Closure & Lifting for Resolution over Parities (`EI '25` Atlas)

This synthesis atlas imports **zero** Mathlib modules directly; it unites the five-module
formalization of Klim Efremenko and Dmitry Itsykson, *Amortized Closure and Its Applications in
Lifting for Resolution over Parities* (*CCC 2025*, LIPIcs Vol. 339, Art. 8, pp. 8:1–8:24,
`doi:10.4230/LIPIcs.CCC.2025.8`; full version ECCC `TR25-039`,
https://eccc.weizmann.ac.il/report/2025/039/), incorporating the inline `2`-stifling random-walk
machinery of Alekseev–Itsykson (*STOC 2025*, `doi:10.1145/3717823.3718150`; ECCC `TR24-128`,
https://eccc.weizmann.ac.il/report/2024/128/) and the iterated Ramanujan `2`-lift expander tower
of Marcus–Spielman–Srivastava (*Ann. of Math.* 2015, `doi:10.4007/annals.2015.182.1.7`), with the
repository's live `Res(⊕)` and four-barrier framework.

## Architectural Map

1. **Core Formalization Across Modules 1–5 (`Section 1`):**
   - **Closure & Amortized Closure (`PNP.EI25ClosureAndAmortizedClosureCore`):**
     Welsh–Rado matroid intersection (`Theorem 17`), binary lexicographic order `⪯`, repaired
     `Lemma 32` (`≤` with strict `2 < 3` witness), `Theorem 18` projection continuity, Plain Closure
     & `Algorithm 14` (`Theorem 9`, `Lemmas 10–16`), Amortized Closure (`Theorem 7`, `Lemmas 19–28`,
     `Theorem 21` `1`-Lipschitz growth, growth-witness `f[\Cl(U)] ∉ U[\Cl(U)]`, and `Example 6`).
   - **`1`-Stifling `TreeRes(⊕)` Lifting (`PNP.EI25OneStiflingResXorLiftingCore`):**
     safe-system affine parameterization, `1`-stifling extension (`Lemmas 33–34`), strict separation
     of `1`-stifling `IP₂` from strongly stifled gadgets (`MAJ₃`, `IND₁`), repaired Berkholz
     width–depth game (`Lemma 35` + `c5XorCNF` forget-coin counterexample), `Res(⊕)` Prover–Delayer
     (`Lemma 36`), `Theorem 37` (`1`-stifling `TreeRes(⊕)` width–size lifting), `pebPyrCNF`
     exponential lower bounds, and supercritical `TreeRes(⊕)` size–rank tradeoffs for all
     `1`-stifling gadgets including `IP₂`.
   - **Iterated `MSS15` `2`-Lift Tower & Key Probability Lemma
     (`PNP.EI25MSS15TowerAndKeyLemmaCore`):**
     explicit iterated `MSS15` `2`-lift Ramanujan expander tower (`d ≥ 15`, `2 √(d - 1) < d / 2`),
     Hermitian Rayleigh spectral-gap bridge, `simpleGraphToTseitinGraph`, and *CCC '25* `Lemma 38` /
     `Claim 39` with explicit UNSAT guard and witness.
   - **`2`-Stifling Random Walk (`PNP.EI25TwoStiflingRandomWalkCore`):**
     minimal chordless directed cycle, inline `TR24-128` `Lemma 4.7` cycle solver, topological
     forced-variable elimination, `Lemma 4.4` step survival, `Lemma 4.3` sand conservation, and
     `EI '25` `Theorem 40` on live `DAGResXorProof`.
   - **Size–Depth Tradeoff & Unconditional Depth-`Ω(m log m)` Tseitin LB
     (`PNP.EI25BoundedDepthResXorTseitinLB`):**
     `Claim 42` good-step union bound, `Theorem 41` general DAG `Res(⊕)` size–depth tradeoff,
     Cheeger giant-component linearly-described Tseitin Delayer with bridge ceiling `c = n`, and
     `Corollary 43` (general spectral expanders + unconditional `MSS15` `Ω(m log m)` depth lower
     bound on polynomial-size `liftCNF maj5 (tseitinCNF TG χ)`).
2. **Live `Res(⊕)` Proof-Complexity Contrast (`Section 2`):**
   - Contrasts `EI '25`'s unconditional `1`-stifling (`IP₂`) `TreeRes(⊕)` lifting and unconditional
     general DAG `Res(⊕)` depth-`Ω(m log m)` lower bound against live `TreeResXorAndAtlas`
     (strongly-stifled `pebMaj3CNF` and `TreeRes(⊕) ⊊ DAGRes(⊕)`) and
     `ResXorStiflingBoundedDepthLB` (regular-only `AI '25` and `SETH`-conditional bounded-depth LB).
3. **Four Peano-Free Complexity-Barrier Bridges & Isolated Peano Capstone (`Sections 3–4`):**
   - Bridges unconditionally to `AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
     isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone `ei25_amortized_closure_resxor_peano_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.AmortizedClosureResXorLiftingAtlas

open scoped BigOperators Matrix
open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.SupercriticalResolutionCore PNP.RazborovSupercriticalSeparations
open PNP.ResXorLinearAlgebraCore PNP.ResXorStiflingBoundedDepthLB PNP.TreeResXorAndAtlas
open PNP.BussFregePHP (PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.TreeCPDensityCore (pebPyrCNF)
open PNP.ExpanderRestrictionAndTseitinCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.MSS15InterlacingRamanujanCore (signedAdjMatrix)
open PNP.EI25ClosureAndAmortizedClosureCore
open PNP.EI25OneStiflingResXorLiftingCore
open PNP.EI25MSS15TowerAndKeyLemmaCore
open PNP.EI25TwoStiflingRandomWalkCore
open PNP.EI25BoundedDepthResXorTseitinLB
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Audited Errata Witnesses & Full-Paper Headline Suite -/

/-- **Audited `EI '25` Errata & Sharpness Witnesses (`ei25_audited_errata_and_witnesses`):**
collects all six formalization repairs verified during mechanization together with `Example 6`:
1. **`[EI25-E1]` (`c5XorCNF` Forget-Coin Bug):** exact `emptyAssign 5` separation between the
   repaired Berkholz game (`Query = 1`, `Forget = 0`) and the printed forget-coin game;
2. **`[EI25-E2]` (Amortized Growth Witness):** `Cl~(U ⊔ {f}) ≠ Cl~(U)` forces `Cl` unchanged and
   `f[\Cl(U)] ∉ U[\Cl(U)]`;
3. **`[EI25-E3]` (`Lemma 32` Strict Inequality `2 < 3`):** explicit `𝔽₂²` counterexample where
   submodularity is strict (`2 < 2 + 2 - 1 = 3`);
4. **`[EI25-E4]` (Reversed Inclusion Fix):** strict growth of `Cl` freezes `Cl~` (`Lemma 28`);
5. **`[EI25-E5]` (UNSAT `Ψ'` Guard Witness):** concrete witness where `Ψ` has zero solutions in
   `solSet Φ π` and `Lemma 38` still holds with `0` hits;
6. **`[P2-EI25-MSS15]` (`d ≥ 15` Ramanujan Spectral Gap):** `2 √(d - 1) < d / 2` for all `d ≥ 15`;
7. **`Example 6` (`m = 3, ℓ = 2`):** plain closure jumps by `2` while amortized closure moves by `≤ 1`. -/
theorem ei25_audited_errata_and_witnesses :
    ((∃ p : TreeResProof c5XorCNF, resWidth p.tree = 2 ∧ resDepth p.tree = 4) ∧
      ResWidthDepthProverWins c5XorCNF 2 4 (emptyAssign 5) ∧
      ¬ BuggyForgetCoinProverWins c5XorCNF 2 4 (emptyAssign 5)) ∧
    (∀ {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)} {f : LinForm m ℓ},
      amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ≠ amortizedClosure U →
        plainClosure (U ⊔ Submodule.span (ZMod 2) {f}) = plainClosure U ∧
        restrictFormLM (plainClosure U) f ∉ restrictSubspace (plainClosure U) U) ∧
    (let e1 : Fin 2 → ZMod 2 := ![1, 0]
     let e2 : Fin 2 → ZMod 2 := ![0, 1]
     let e12 : Fin 2 → ZMod 2 := ![1, 1]
     let W : Fin 3 → Set (Fin 2 → ZMod 2) := ![{e1}, {e2}, {e12}]
     let A' : Finset (Fin 3) := {0}
     let B' : Finset (Fin 3) := {1}
     let ℓ : Fin 3 := 2
     Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∪ B'))) <
       Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ A')) +
       Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ B')) -
       Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∩ B')))) ∧
    (∀ {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)} {f : LinForm m ℓ},
      plainClosure U ⊂ plainClosure (U ⊔ Submodule.span (ZMod 2) {f}) →
        amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) = amortizedClosure U) ∧
    (let Φ : List (LinLit (2 * 2)) := [⟨f2Unit (2 * 2) ⟨0, by decide⟩, false⟩]
     let Ψ : List (LinLit (2 * 2)) := [⟨f2Unit (2 * 2) ⟨0, by decide⟩, true⟩]
     let π : F2Vec (2 * 2) := f2Zero (2 * 2)
     (solSet Φ π).Nonempty ∧ (∀ τ ∈ solSet Φ π, ¬ linSysSat Ψ τ)) ∧
    (∀ {d : Nat}, 15 ≤ d → 2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) / 2) ∧
    (let f1 : LinForm 3 2 := ![0, 0, 0, 0, 0, 1]
     let f2 : LinForm 3 2 := ![0, 1, 0, 0, 0, 0]
     let f3 : LinForm 3 2 := ![0, 0, 0, 1, 1, 0]
     let f4 : LinForm 3 2 := ![0, 0, 1, 0, 0, 0]
     let U3 := Submodule.span (ZMod 2) ({f1, f2, f3} : Set (LinForm 3 2))
     let U4 := Submodule.span (ZMod 2) ({f1, f2, f3, f4} : Set (LinForm 3 2))
     plainClosure U3 = ∅ ∧ plainClosure U4 = ({1, 2} : Finset (Fin 3)) ∧
     amortizedClosure U3 = ({0, 1, 2} : Finset (Fin 3)) ∧
     amortizedClosure U4 = ({0, 1, 2} : Finset (Fin 3))) :=
  ⟨ei25_erratum_e1_forget_coin_counterexample,
   fun h => ei25_amortizedClosure_growth_witness h,
   ei25_lemma32_strict_ineq_witness.2.2.2.2,
   fun h => ei25_lemma28_plain_growth_freezes_amortized h,
   ⟨ei25_erratum_e5_unsat_guard_witness.1, ei25_erratum_e5_unsat_guard_witness.2.1⟩,
   fun hd => two_sqrt_lt_half_deg hd,
   ⟨ei25_example6_plain_jump_vs_amortized_lipschitz.1,
    ei25_example6_plain_jump_vs_amortized_lipschitz.2.1,
    ei25_example6_plain_jump_vs_amortized_lipschitz.2.2.2.2.1,
    ei25_example6_plain_jump_vs_amortized_lipschitz.2.2.2.2.2⟩⟩

/-- **Complete `EI '25` Full-Paper Headline Theorem Suite (`ei25_full_paper_theorem_suite`):**
re-exports the unified `§4.5` `Res(⊕)` theorem panorama covering `Theorem 7` (amortized closure
properties & `1`-Lipschitz `Theorem 21`), strict `1`-stifling dominance (`IP₂`), `Theorem 37`
(`1`-stifling `TreeRes(⊕)` width–size lifting), `pebPyrCNF` & supercritical `TreeRes(⊕)` lower
bounds for `IP₂`, `Theorem 41` (general DAG `Res(⊕)` size–depth tradeoff), `Corollary 43` on
general spectral expanders, and unconditional `Ω(m log m)` depth lower bounds on the iterated
`MSS15` `2`-lift tower. -/
theorem ei25_full_paper_theorem_suite :
    (∀ {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (f : LinForm m ℓ),
      amortizedClosure U ⊆ amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ∧
      (amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) \ amortizedClosure U).card ≤ 1) ∧
    (IsOneStifling ip2 ∧ ¬ IsStronglyStifled ip2 ∧
      IsStronglyStifled maj3 ∧ IsStronglyStifled ind1) ∧
    (∀ {m ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}, IsOneStifling g →
      ∀ (φ : CNF m) (w d : Nat),
        ((¬ ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) →
          ∀ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w →
            2 ^ (d + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
        ((∃ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w ∧ π.leaves ≤ 2 ^ d) →
          ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d)) ∧
    (∀ (h : Nat) (hh : 2 ≤ h) (π : TreeResXorProof (liftCNF ip2 (pebPyrCNF h (by omega)))),
      2 ^ (h - 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    (∀ (q : Nat) (hq : q.Prime), 786 ≤ q →
      let F := supercritCNF 2 q hq.pos
      let N := 2 * supercritK 2 * q
      (liftCNF ip2 F).Unsatisfiable ∧
      ∀ π : TreeResXorProof (liftCNF ip2 F), treeResXorWidth π.tree ≤ 30 →
        2 ^ (N * 4) < 2 ^ (N ^ 2 + 1) ∧ 2 ^ (N ^ 2 + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    (∀ {m ℓ t c : Nat} {g : (Fin ℓ → Bool) → Bool}, IsTwoStifling g →
      ∀ {φ : CNF m} {F_lift : CNF (m * ℓ)},
        (∀ Dcl ∈ F_lift, ∃ C ∈ φ, ∀ τ : F2Vec (m * ℓ),
          C.eval (projGadget g τ) = true → Dcl.eval τ = true) →
        ∀ {A : PartialAssign m → Prop},
          A (emptyAssign m) →
          (∀ ρ' ρ, partialSub ρ' ρ → A ρ → A ρ') →
          (∀ ρ, A ρ → ∀ C ∈ φ, ¬ partialFalsifiesClause ρ C) →
          (∀ ρ : PartialAssign m, A ρ → partialDomSize ρ < t →
            Nonempty (LinearlyDescribedDelayer A ρ (t - partialDomSize ρ) c)) →
          ∀ π : DAGResXorProof F_lift,
            2 ^ c ≤ π.size ∨ t ^ 2 ≤ 4 * c * ℓ * dagResXorDepth π) ∧
    (∀ (k : Nat), 16 ≤ k →
      ∃ (G : SimpleGraphSpec (2 ^ k * (k + k))) (χ : Fin (2 ^ k * (k + k)) → Bool),
        2 * (simpleGraphToTseitinGraph G).numE = k * (2 ^ k * (k + k)) ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).Unsatisfiable ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).length ≤
          (2 ^ k * (k + k)) ^ 6 ∧
        ∀ π : DAGResXorProof (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)),
          2 ^ (2 ^ k * (k + k)) ≤ π.size ∨
            (2 ^ k * (k + k)) * (k / 16) ^ 2 ≤ 20 * dagResXorDepth π) :=
  ⟨fun U f => ei25_theorem21_amortizedClosure_lipschitz U f,
   ei25_strictly_dominates_strong_stifling,
   fun hg φ w d => ei25_theorem37_oneStifling_lifting hg φ w d,
   fun h hh π => ei25_pebPyrCNF_ip2_treeResXor_lb h hh π,
   fun q hq hq786 => ei25_supercritical_ip2_treeResXor_tradeoff q hq hq786,
   fun {_ _ _ _ _} hg {_ _} hlift {_} hAe hAc hAn hD π =>
     ei25_theorem41_dagResXor_size_depth_tradeoff hg hlift hAe hAc hAn hD π,
   fun k hk => ei25_cor43_mss15_unconditional_omega_m_log_m k hk⟩

/-! ## Section 2: Live `§4.5` `Res(⊕)` Proof-Complexity Contrast -/

/-- **Live `Res(⊕)` Proof-Complexity Comparison (`TreeResXorAndAtlas` × `ResXorStiflingBoundedDepthLB` × `EI '25`):**
unites:
1. Prior strongly-stifled `TreeRes(⊕)` exponential lower bound and `TreeRes(⊕) ⊊ DAGRes(⊕)` phase
   transition (`TreeResXorAndAtlas`),
2. Prior regular-only `AI '25` exponential lower bound and `SETH`-conditional bounded-depth
   `Res(⊕)` lower bound (`ResXorStiflingBoundedDepthLB`),
3. `EI '25`'s strict upgrade: unconditional `1`-stifling (`IP₂`) `TreeRes(⊕)` lifting AND
   unconditional general (non-regular) DAG `Res(⊕)` exponential-size / `Ω(m log m)`-depth
   tradeoff on `Tseitin(G) ∘ MAJ₅` over the `MSS15` tower. -/
theorem ei25_resxor_proof_complexity_contrast :
    (PSimulates dagResXorSystem treeResXorSystem ∧
      ¬ PSimulates treeResXorSystem dagResXorSystem ∧
      ¬ PSimulates treeResXorSystem dagResSystem) ∧
    (∀ (h : Nat) (hh : 2 ≤ h) (π : TreeResXorProof (pebMaj3CNF h (by omega))),
      2 ^ (h - 2) ≤ π.leaves ∧ 2 ^ (h - 2) ≤ π.size) ∧
    (SETH → ∀ (d num den : Nat), 0 < num → num < den →
      ∃ k : Nat, BoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
        ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
          ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den) ∧
    (IsOneStifling ip2 ∧ ¬ IsStronglyStifled ip2) ∧
    (∀ (k : Nat), 16 ≤ k →
      ∃ (G : SimpleGraphSpec (2 ^ k * (k + k))) (χ : Fin (2 ^ k * (k + k)) → Bool),
        2 * (simpleGraphToTseitinGraph G).numE = k * (2 ^ k * (k + k)) ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).Unsatisfiable ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).length ≤
          (2 ^ k * (k + k)) ^ 6 ∧
        ∀ π : DAGResXorProof (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)),
          2 ^ (2 ^ k * (k + k)) ≤ π.size ∨
            (2 ^ k * (k + k)) * (k / 16) ^ 2 ≤ 20 * dagResXorDepth π) :=
  ⟨⟨treeResXor_strictly_p_dominated_by_dagResXor.1,
    treeResXor_strictly_p_dominated_by_dagResXor.2.1,
    treeResXor_strictly_p_dominated_by_dagResXor.2.2.1⟩,
   fun h hh π => pebMaj3CNF_treeResXor_exp_lower_bound h hh π,
   fun hSETH d num den hnum hnd =>
     ei25_seth_implies_bounded_depth_resxor_exp_lb hSETH d num den hnum hnd,
   ⟨ip2_isOneStifling, ip2_not_isStronglyStifled⟩,
   fun k hk => ei25_cor43_mss15_unconditional_omega_m_log_m k hk⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs `EI '25`'s `1`-Lipschitz amortized-closure theorem (`Theorem 21`) with Aaronson–Wigderson
algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem ei25_relativization_algebrization_bridge :
    (∀ {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (f : LinForm m ℓ),
      amortizedClosure U ⊆ amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ∧
      (amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) \ amortizedClosure U).card ≤ 1) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) :=
  ⟨fun U f => ei25_theorem21_amortizedClosure_lipschitz U f,
   algebrization_prevents_p_eq_np_and_p_neq_np.1,
   algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs `EI '25`'s `1`-stifling `TreeRes(⊕)` lifting (`Theorem 37`) with the Razborov–Rudich natural
proofs barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem ei25_natural_proofs_bridge :
    (∀ {m ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}, IsOneStifling g →
      ∀ (φ : CNF m) (w d : Nat),
        (¬ ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) →
          ∀ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w →
            2 ^ (d + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun hg φ w d => (ei25_theorem37_oneStifling_lifting hg φ w d).1,
   fun {_ _} F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs `EI '25`'s unconditional `MSS15` depth-`Ω(m log m)` DAG `Res(⊕)` lower bound (`Corollary 43`)
with Pich's unconditional witnessing contrast (`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem ei25_pich_bounded_arithmetic_bridge :
    (∀ (k : Nat), 16 ≤ k →
      ∃ (G : SimpleGraphSpec (2 ^ k * (k + k))) (χ : Fin (2 ^ k * (k + k)) → Bool),
        2 * (simpleGraphToTseitinGraph G).numE = k * (2 ^ k * (k + k)) ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).Unsatisfiable ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).length ≤
          (2 ^ k * (k + k)) ^ 6 ∧
        ∀ π : DAGResXorProof (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)),
          2 ^ (2 ^ k * (k + k)) ≤ π.size ∨
            (2 ^ k * (k + k)) * (k / 16) ^ 2 ≤ 20 * dagResXorDepth π) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun k hk => ei25_cor43_mss15_unconditional_omega_m_log_m k hk,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs `EI '25`'s supercritical `IP₂` `TreeRes(⊕)` size–rank tradeoff with
`unconditional_constructive_separations_choice_free`. -/
theorem ei25_choice_free_constructive_bridge :
    (∀ (q : Nat) (hq : q.Prime), 786 ≤ q →
      let F := supercritCNF 2 q hq.pos
      let N := 2 * supercritK 2 * q
      (liftCNF ip2 F).Unsatisfiable ∧
      ∀ π : TreeResXorProof (liftCNF ip2 F), treeResXorWidth π.tree ≤ 30 →
        2 ^ (N * 4) < 2 ^ (N ^ 2 + 1) ∧ 2 ^ (N ^ 2 + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun q hq hq786 => ei25_supercritical_ip2_treeResXor_tradeoff q hq hq786,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional `EI '25` Amortized-Closure `Res(⊕)` Lifting Atlas
(`ei25_amortized_closure_resxor_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. `1`-Lipschitz amortized closure (`Theorem 21`) & strict `1`-stifling `IP₂` separation;
2. `1`-stifling `TreeRes(⊕)` lifting (`Theorem 37`) & supercritical `IP₂` size–rank tradeoff;
3. Unconditional `Ω(m log m)` depth DAG `Res(⊕)` lower bound on the `MSS15` tower (`Corollary 43`);
4. All four Peano-free complexity-barrier bridges. -/
theorem ei25_amortized_closure_resxor_unconditional_atlas :
    (∀ {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (f : LinForm m ℓ),
      amortizedClosure U ⊆ amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ∧
      (amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) \ amortizedClosure U).card ≤ 1) ∧
    (IsOneStifling ip2 ∧ ¬ IsStronglyStifled ip2) ∧
    (∀ {m ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}, IsOneStifling g →
      ∀ (φ : CNF m) (w d : Nat),
        (¬ ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) →
          ∀ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w →
            2 ^ (d + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    (∀ (k : Nat), 16 ≤ k →
      ∃ (G : SimpleGraphSpec (2 ^ k * (k + k))) (χ : Fin (2 ^ k * (k + k)) → Bool),
        2 * (simpleGraphToTseitinGraph G).numE = k * (2 ^ k * (k + k)) ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).Unsatisfiable ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).length ≤
          (2 ^ k * (k + k)) ^ 6 ∧
        ∀ π : DAGResXorProof (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)),
          2 ^ (2 ^ k * (k + k)) ≤ π.size ∨
            (2 ^ k * (k + k)) * (k / 16) ^ 2 ≤ 20 * dagResXorDepth π) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨ei25_relativization_algebrization_bridge.1,
   ⟨ip2_isOneStifling, ip2_not_isStronglyStifled⟩,
   ei25_natural_proofs_bridge.1,
   ei25_pich_bounded_arithmetic_bridge.1,
   ei25_relativization_algebrization_bridge.2.2,
   ei25_natural_proofs_bridge.2,
   ei25_pich_bounded_arithmetic_bridge.2.2.2.2.2.2,
   ei25_choice_free_constructive_bridge.2⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witnesses -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`ei25_amortized_closure_resxor_peano_grand_barrier_capstone`):**
the *sole* theorem across all six `EI '25` modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
amortized-closure `TreeRes(⊕)` and general DAG `Res(⊕)` lower bounds with the repository's
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem ei25_amortized_closure_resxor_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (f : LinForm m ℓ),
      amortizedClosure U ⊆ amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ∧
      (amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) \ amortizedClosure U).card ≤ 1) ∧
    (∀ {m ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}, IsOneStifling g →
      ∀ (φ : CNF m) (w d : Nat),
        (¬ ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) →
          ∀ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w →
            2 ^ (d + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    (∀ (k : Nat), 16 ≤ k →
      ∃ (G : SimpleGraphSpec (2 ^ k * (k + k))) (χ : Fin (2 ^ k * (k + k)) → Bool),
        2 * (simpleGraphToTseitinGraph G).numE = k * (2 ^ k * (k + k)) ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).Unsatisfiable ∧
        (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)).length ≤
          (2 ^ k * (k + k)) ^ 6 ∧
        ∀ π : DAGResXorProof (liftCNF maj5 (tseitinCNF (simpleGraphToTseitinGraph G) χ)),
          2 ^ (2 ^ k * (k + k)) ≤ π.size ∨
            (2 ^ k * (k + k)) * (k / 16) ^ 2 ≤ 20 * dagResXorDepth π) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := ei25_amortized_closure_resxor_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` witnesses exercising `Type 0` finite-state `IP₂`, `MAJ₅`, `c5XorCNF`, and
the `d = 15` Ramanujan spectral-gap arithmetic (`16 * 14 < 15 ^ 2`, i.e., `2 √14 < 15 / 2`). -/
theorem ei25_decide_witnesses :
    ip2 ![true, true, false, false] = true ∧
    ip2 ![true, true, true, true] = false ∧
    maj5 ![true, true, true, false, false] = true ∧
    maj5 ![true, true, false, false, false] = false ∧
    c5XorCNF.length = 10 ∧
    16 * (15 - 1) < 15 ^ 2 ∧
    (16 / 16) ^ 2 = 1 := by
  decide

end PNP.AmortizedClosureResXorLiftingAtlas
