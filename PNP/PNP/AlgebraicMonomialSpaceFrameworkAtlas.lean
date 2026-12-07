/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BonacinaGalesiMatchingFamiliesCore
import PNP.BonacinaGalesiPHPAndGraphSpaceLB
import PNP.BonacinaGalesiRandomKCNFSpaceLB
import PNP.AlgebraicProofSpaceTradeoffAtlas
import PNP.ResolutionSpaceTimeGrandAtlas
import PNP.PigeonholeVariantsAndTFNPAtlas

/-!
# Grand Atlas: Bonacina–Galesi Algebraic Monomial-Space Framework & Proof-Space Unification

Unified capstone atlas combining the Bonacina–Galesi (*J. ACM* 62(3):23, 2015,
`doi:10.1145/2699438`) and Filmus–Lauria–Mikša–Nordström–Vinyals (*ICALP 2013* / *Theory of
Computing* 2025) algebraic monomial-space framework with pebbling space–size trade-offs
(`PNP.AlgebraicProofSpaceTradeoffAtlas`), Resolution space–time–width complexity
(`PNP.ResolutionSpaceTimeGrandAtlas`), and the four-tier Pigeonhole / `QueryTFNP` hierarchy
(`PNP.PigeonholeVariantsAndTFNPAtlas`):

1. **Pillar 1 (`bg_matching_families_engine_pillar`):**
   - Abstract `IsKFamily` all-field lower-bound engine: `(k + 2) / 4 < pcrMonomialSpace π`
     (`bg_kfamily_pcr_monomial_space_lb`) over every `[Field F]`, with `NSSpaceProof F` and
     `ResSpaceProof` corollaries;
   - Rational `(2 * s, 2 + p / q)`-expander `BGOnlineMatching` and tracked `2`-merge engine
     (`bg_rat_expander_has_online_matching`, `bg_rat_expander_pcr_monomial_space_lb`):
     `(((p * s) / q) + 6) / 8 < pcrMonomialSpace π` over every `[Field F]`.

2. **Pillar 2 (`bg_php_graph_and_fphp_obstruction_pillar`):**
   - Non-pebbling linear all-field `PCR_F` monomial space `(n + 2) / 4 < pcrMonomialSpace π` on
     dense `PHP_n` and `OntoPHP_n` (plus `NS_F` and `Res` corollaries), contrasting sharply with
     `O(1)` (`≤ 4`) Cutting Planes line space and degree-`1` `NS_F` on `ontoFPHPAxioms`;
   - Explicit `10`-CNF expander `GraphPHP` & `GraphOntoPHP` (`n ≥ 320000`) linear all-field
     `PCR_F` monomial space `(n / 320000) / 2 < pcrMonomialSpace π`;
   - Explicit `10`-CNF expander `GraphBijectivePHP` (`n ≥ 6400000`) `Ω(√n)` all-field `PCR_F`
     monomial space and `Ω(n²)` `Res` total space despite constant-degree `NS_F`/`PC_F`;
   - Formalized Filmus–Lauria–Mikša–Nordström–Vinyals obstruction: for every `n ≥ 2` and `k ≥ 4`,
     `fphpCNF n` admits NO `IsKFamily` over the hole coordinate space (`phpCoordSpace`).

3. **Pillar 3 (`bg_random_kcnf_and_res_pcr_separation_pillar`):**
   - Fractional boundary-expander `k`-CNF all-field `PCR_F` monomial space
     (`bg_pcr_kcnf_frac_boundary_expander_monomial_space_lb`);
   - High-probability (`1 - O(1 / n)`) linear `Ω(n)` all-field `PCR_F` / `NS_F` / `Res` space on
     random `k`-CNFs (`k ≥ 4`, density `Δ ≥ 2 ^ k · ln 2`);
   - Sharp `Res` vs. `PCR_F` space separations:
     - Explicit `3`-CNF expander Tseitin (`m ≥ 1208`): `pcrLineSpace ≤ 5` (and degree `≤ 3`,
       linear size) over `𝔽₂`, contrasting with `Ω(m)` `Res` clause space, `Ω(m²)` `Res` total
       space, and `Ω(√m)` all-field `PCR_F` monomial space (including over `𝔽₂`!);
     - Explicit `wideNegClauseCNF n`: `pcrMonomialSpace ≤ 8` and `pcrLineSpace ≤ 4` over every
       `[Field F]`, contrasting with `≥ n` `Res` total literal space.

4. **Pillar 4 (`algebraic_monomial_space_framework_grand_atlas`):**
   - Master unification juxtaposing Pillars 1–3 directly alongside pebbling `NS_F`/`PCR_F`
     degree–space and size–space trade-offs (`algebraic_proof_space_tradeoff_grand_atlas`),
     Bonacina–Galesi–Thapen quadratic `n² / 4` Resolution total space
     (`resolution_space_time_width_grand_atlas`), and the four-tier Pigeonhole / `QueryTFNP`
     atlas (`pigeonhole_variants_proof_and_tfnp_grand_atlas`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PNP.AlgebraicMonomialSpaceFrameworkAtlas

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.AlgebraicProofCore (pcrCNFSystem)
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiPudlakThapenCPSpace
open PNP.AlgebraicPebblingSpaceCore
open PNP.NullstellensatzSpaceDegreeTradeoff
open PNP.PCRSizeSpaceTradeoffAllFields
open PNP.ResolutionSpaceTimeGrandAtlas
open PNP.AlgebraicProofSpaceTradeoffAtlas
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.PigeonholeVariantsAndTFNPAtlas
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ABSRWGenerator
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.BonacinaGalesiMatchingFamiliesCore
open PNP.BonacinaGalesiPHPAndGraphSpaceLB
open PNP.BonacinaGalesiRandomKCNFSpaceLB

/-! ## Pillar 1: Abstract Bonacina–Galesi `IsKFamily` & Rational-Expander Online-Matching Engine -/

/-- **Pillar 1 (`bg_matching_families_engine_pillar`):**
Exports the two characteristic-independent Bonacina–Galesi engines from
`PNP.BonacinaGalesiMatchingFamiliesCore`:
1. Any `IsKFamily S cnf k` enforces `(k + 2) / 4 < pcrMonomialSpace π` over every `[Field F]`,
   `(k + 2) / 4 < nsMonomialSpace π + 6`, and `(k + 2) / 4 < resClauseSpace π + 6`;
2. Any rational `(2 * s, 2 + p / q)`-bipartite expander (`1 ≤ p`, `1 ≤ q`) admits an explicit
   `BGOnlineMatching` of capacity `(p * s) / q` and enforces
   `(((p * s) / q) + 6) / 8 < pcrMonomialSpace π` over every `[Field F]`. -/
theorem bg_matching_families_engine_pillar :
    (∀ (F : Type) [Field F] {n k : Nat} {S : BGCoordSpace n} {cnf : CNF n}
      (_ℋ : IsKFamily S cnf k) (π : PCRSpaceProof F cnf),
      (k + 2) / 4 < pcrMonomialSpace π) ∧
    (∀ (F : Type) [Field F] {n k : Nat} {S : BGCoordSpace n} {cnf : CNF n}
      (_ℋ : IsKFamily S cnf k) (π : NSSpaceProof F cnf),
      (k + 2) / 4 < nsMonomialSpace π + 6) ∧
    (∀ {n k : Nat} {S : BGCoordSpace n} {cnf : CNF n}
      (_ℋ : IsKFamily S cnf k) (π : ResSpaceProof cnf),
      (k + 2) / 4 < resClauseSpace π + 6) ∧
    (∀ {ι : Type} [DecidableEq ι] {m s r p q : Nat} (inc : Fin m → Finset ι),
      1 ≤ p → 1 ≤ q → IsRatBipartiteExpander inc (2 * s) r p q →
      Nonempty (BGOnlineMatching inc ((p * s) / q) r)) ∧
    (∀ (F : Type) [Field F] {n m s p q : Nat} {S : BGCoordSpace n} {cnf : CNF n}
      {inc : Fin m → Finset S.ι},
      1 ≤ p → 1 ≤ q → IsRatBipartiteExpander inc (2 * s) 2 p q →
      ∀ (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop),
      (∀ ci j hj, ∃ x : S.Val j, cov ci j hj x) →
      (∀ c ∈ cnf,
        (∀ ω : BGWorld S, Clause.eval c (S.evalWorld ω) = true) ∨
        ∃ ci : Fin m, ∀ (j : S.ι) (hj : j ∈ inc ci) (ω : BGWorld S),
          cov ci j hj (ω j) → Clause.eval c (S.evalWorld ω) = true) →
      ∀ π : PCRSpaceProof F cnf, (((p * s) / q) + 6) / 8 < pcrMonomialSpace π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ n k S cnf ℋ π
    exact bg_kfamily_pcr_monomial_space_lb ℋ π
  · intro F _ n k S cnf ℋ π
    exact bg_kfamily_ns_monomial_space_lb ℋ π
  · intro n k S cnf ℋ π
    exact bg_kfamily_res_clause_space_lb ℋ π
  · intro ι _ m s r p q inc hp hq hexp
    exact bg_rat_expander_has_online_matching inc hp hq hexp
  · intro F _ n m s p q S cnf inc hp hq hexp cov hcov hcl π
    exact bg_rat_expander_pcr_monomial_space_lb hp hq hexp cov hcov hcl π

/-! ## Pillar 2: Non-Pebbling Linear `PCR_F` Space on `PHP`/`GraphPHP` & FLMNV `FPHP` Obstruction -/

/-- **Pillar 2 (`bg_php_graph_and_fphp_obstruction_pillar`):**
Combines all Pigeonhole Principle space lower bounds, cross-system contrasts, and the formal
Filmus–Lauria–Mikša–Nordström–Vinyals `FPHP` obstruction from
`PNP.BonacinaGalesiPHPAndGraphSpaceLB`:
1. Dense `PHP_n` & `OntoPHP_n`: `(n + 2) / 4 < pcrMonomialSpace π` (plus `NS_F` & `Res` bounds)
   vs. `O(1)` Cutting Planes line space (`≤ 4`), degree-`1` `NS_F` on `ontoFPHPAxioms`,
   `O(n^4)` `PCR_F` on `bijectivePHPCNF n`, and `> n / 2` `PCR_F` degree on `fphpCNFAxioms`;
2. Formal FLMNV obstruction: `∀ n ≥ 2, ∀ k ≥ 4, ¬ Nonempty (IsKFamily (phpCoordSpace n _) (fphpCNF n) k)`;
3. Explicit `10`-CNF expander `GraphPHP` & `GraphOntoPHP` (`n ≥ 320000`): linear
   `(n / 320000) / 2 < pcrMonomialSpace π` over every `[Field F]`, paired with `Ω(√n)` `PCR_F`
   monomial space & `Ω(n²)` `Res` total space on `graphBijectivePHPCNF` (`n ≥ 6400000`). -/
theorem bg_php_graph_and_fphp_obstruction_pillar :
    (∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧
        π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
        cpTraceMaxCoeff [] π_cp.steps ≤ n + 1) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (phpCNF n)),
        (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (ontoPHPCNF n)),
        (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : NSSpaceProof F (ontoPHPCNF n)),
        (n + 2) / 4 < nsMonomialSpace π + 6) ∧
      (∀ π : ResSpaceProof (ontoPHPCNF n),
        (n + 2) / 4 < resClauseSpace π + 6) ∧
      (∀ (F : Type) [Field F],
        (∃ π_ns : NSProof F (ontoFPHPAxioms F (n + 1) n), π_ns.degree ≤ 1) ∧
        (∃ π_pcr : PNP.AlgebraicProofCore.PCRProof F (bijectivePHPCNF n),
          π_pcr.size ≤ 32 * (n + 2) ^ 4)) ∧
      (1 ≤ n → ∀ (F : Type) [Field F] (π : PCRProof F (fphpCNFAxioms F (n + 1) n)),
        n / 2 < π.degree) ∧
      (∀ _hn2 : 2 ≤ n, ∀ k ≥ 4, ¬ Nonempty (IsKFamily (phpCoordSpace n (by omega)) (fphpCNF n) k))) ∧
    (∀ n : Nat, 320000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      cnfWidth (graphPHPCNF G) ≤ 10 ∧
      cnfWidth (graphOntoPHPCNF G) ≤ 10 ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphOntoPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π)) ∧
    (∀ n : Nat, 6400000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphBijectivePHPCNF G)),
        2 * ((n / 160000) / 2 + 1) ≤ 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 10) ∧
      (∀ π : ResSpaceProof (graphBijectivePHPCNF G),
        2 * ((n / 160000) / 2 + 1) - 10 ≤ resClauseSpace π ∧
        (2 * ((n / 160000) / 2 + 1) - 10) ^ 2 / 8 ≤ resTotalSpace π)) := by
  have hc := php_space_degree_cp_contrast
  refine ⟨fun n => ?_, hc.2.1, hc.2.2⟩
  have h1 := hc.1 n
  have hnr := bg_ns_and_res_ontoPHP_space_lb n
  exact ⟨h1.1, h1.2.1, h1.2.2.1, hnr.1, hnr.2, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩

/-! ## Pillar 3: High-Probability Random `k`-CNF Space & Sharp `Res` vs. `PCR_F` Separations -/

/-- **Pillar 3 (`bg_random_kcnf_and_res_pcr_separation_pillar`):**
Combines fractional boundary-expander `k`-CNF space, high-probability linear `Ω(n)` all-field
`PCR_F`/`NS_F`/`Res` space on random `k`-CNFs (`k ≥ 4`, `Δ ≥ 2 ^ k · ln 2`), and the sharp
`Res` vs. `PCR_F` space separations on explicit `3`-CNF expander Tseitin (`pcrLineSpace ≤ 5` over
`𝔽₂` vs. `Ω(m)` `Res` clause space, `Ω(m²)` `Res` total space, and `Ω(√m)` `PCR_F` monomial space)
and `wideNegClauseCNF n` (`pcrMonomialSpace ≤ 8`, `pcrLineSpace ≤ 4` vs. `≥ n` `Res` total space). -/
theorem bg_random_kcnf_and_res_pcr_separation_pillar :
    (∀ (F_field : Type) [Field F_field] {n k m r cNum cDen : Nat} (F : KCNF n k m),
      1 ≤ cDen → 2 * cDen < cNum → IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen →
      ∀ π : PCRSpaceProof F_field F.toCNF,
        ((((cNum - 2 * cDen) * (r / 2)) / cDen) + 6) / 8 < pcrMonomialSpace π) ∧
    (∀ (n k Δ : Nat), 1 ≤ n → 4 ≤ k → (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) →
      (∀ F ∈ goodRandomKCNFsPCRSpace n k Δ,
        F.toCNF.Unsatisfiable ∧
        cnfWidth F.toCNF ≤ k ∧
        IsBoundaryExpander (kcnfMatrix F) (expLinRadius k Δ n) (k - 3) ∧
        (∀ (F_field : Type) [Field F_field] (π : PCRSpaceProof F_field F.toCNF),
          (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < pcrMonomialSpace π) ∧
        (∀ (F_field : Type) [Field F_field] (π : NSSpaceProof F_field F.toCNF),
          (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < nsMonomialSpace π + 6) ∧
        (∀ π : ResSpaceProof F.toCNF,
          (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < resClauseSpace π + 6)) ∧
      (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤
        Fintype.card (KCNF n k (Δ * n)) ∧
      (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card * n ≤
        goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n))) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_line : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          pcrLineSpace π_line ≤ 5) ∧
        (∃ π_deg : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_deg.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_deg ≤ 3) ∧
        (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) ∧
    (∀ n : Nat,
      (∀ (F : Type) [Field F],
        ∃ π : PCRSpaceProof F (wideNegClauseCNF n),
          pcrMonomialSpace π ≤ 8 ∧ pcrLineSpace π ≤ 4) ∧
      (∀ π : ResSpaceProof (wideNegClauseCNF n), n ≤ resTotalSpace π)) := by
  refine ⟨?_, ?_, res_vs_pcr_space_separation_theorem.1, res_vs_pcr_space_separation_theorem.2.1⟩
  · intro F_field _ n k m r cNum cDen F hc hgt hb π
    exact bg_pcr_kcnf_frac_boundary_expander_monomial_space_lb F hc hgt hb π
  · intro n k Δ hn hk hΔ
    exact bg_pcr_random_kcnf_whp_linear_monomial_space_lb hn hk hΔ

/-! ## Pillar 4: Grand Unification Across Algebraic, Pebbling, Resolution, & Pigeonhole Atlases -/

/-- **Grand Algebraic Monomial-Space Framework Atlas
(`algebraic_monomial_space_framework_grand_atlas`):**
Master unification combining:
1. Abstract Bonacina–Galesi `IsKFamily` & rational-expander `BGOnlineMatching` all-field
   monomial-space engines (`bg_matching_families_engine_pillar`);
2. Non-pebbling linear all-field `PCR_F` monomial space on dense `PHP_n`, `OntoPHP_n`, explicit
   `10`-CNF expander `GraphPHP` & `GraphOntoPHP`, `Ω(√n)` on `GraphBijectivePHP`, and the formal
   Filmus–Lauria–Mikša–Nordström–Vinyals `FPHP` `IsKFamily` obstruction
   (`bg_php_graph_and_fphp_obstruction_pillar`);
3. High-probability linear `Ω(n)` all-field `PCR_F` space on random `k`-CNFs (`k ≥ 4`) and sharp
   `Res` vs. `PCR_F` line/monomial/total space separations
   (`bg_random_kcnf_and_res_pcr_separation_pillar`);
4. Pebbling `NS_F`/`PCR_F` degree–space and superlinear size–space trade-offs over every field
   (`algebraic_proof_space_tradeoff_grand_atlas`), Bonacina–Galesi–Thapen quadratic `n² / 4`
   Resolution total space & cross-system space dichotomy
   (`resolution_space_time_width_grand_atlas`), and the four-tier Pigeonhole / `QueryTFNP`
   hierarchy (`pigeonhole_variants_proof_and_tfnp_grand_atlas`). -/
theorem algebraic_monomial_space_framework_grand_atlas :
    -- Pillar 1: Abstract Bonacina-Galesi k-family & rational-expander online-matching engines
    ((∀ (F : Type) [Field F] {n k : Nat} {S : BGCoordSpace n} {cnf : CNF n}
      (_ℋ : IsKFamily S cnf k) (π : PCRSpaceProof F cnf),
      (k + 2) / 4 < pcrMonomialSpace π) ∧
    (∀ {ι : Type} [DecidableEq ι] {m s r p q : Nat} (inc : Fin m → Finset ι),
      1 ≤ p → 1 ≤ q → IsRatBipartiteExpander inc (2 * s) r p q →
      Nonempty (BGOnlineMatching inc ((p * s) / q) r))) ∧
    -- Pillar 2: Non-pebbling linear PHP/OntoPHP/GraphPHP space, GraphBijectivePHP, & FPHP barrier
    ((∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧
        π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
        cpTraceMaxCoeff [] π_cp.steps ≤ n + 1) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (phpCNF n)),
        (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (ontoPHPCNF n)),
        (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∀ _hn2 : 2 ≤ n, ∀ k ≥ 4,
        ¬ Nonempty (IsKFamily (phpCoordSpace n (by omega)) (fphpCNF n) k))) ∧
    (∀ n : Nat, 320000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphOntoPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π))) ∧
    -- Pillar 3: Random k-CNF (k >= 4) whp linear space & Res vs. PCR_F separations
    ((∀ (n k Δ : Nat), 1 ≤ n → 4 ≤ k → (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) →
      (∀ F ∈ goodRandomKCNFsPCRSpace n k Δ,
        F.toCNF.Unsatisfiable ∧
        (∀ (F_field : Type) [Field F_field] (π : PCRSpaceProof F_field F.toCNF),
          (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < pcrMonomialSpace π)) ∧
      (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card * n ≤
        goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n))) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (∃ π_line : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          pcrLineSpace π_line ≤ 5) ∧
        (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) ∧
    (∀ n : Nat,
      (∀ (F : Type) [Field F],
        ∃ π : PCRSpaceProof F (wideNegClauseCNF n),
          pcrMonomialSpace π ≤ 8 ∧ pcrLineSpace π ≤ 4) ∧
      (∀ π : ResSpaceProof (wideNegClauseCNF n), n ≤ resTotalSpace π))) ∧
    -- Pillar 4: Unified pebbling trade-offs, quadratic Res total space, & Pigeonhole/TFNP atlas
    ((∀ (F : Type) [Field F] (B : Nat) (hB : 4 ≤ B),
      let G := csTradeoffDAG B B (B ^ 2) (by omega) (by omega) (Nat.pow_pos (by omega))
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∃ p2 : PCRSpaceProof F (pebXorCNF G),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G), 8 * pcrMonomialSpace π + 6 ≤ B / 2 →
        ((B ^ 2 - 1) / (8 * pcrMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
          2 * π.steps.length)) ∧
    (∀ (n : Nat) (π : ResConfigProof (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] (n : Nat),
      (∃ π : (pcrCNFSystem R).Proof (bijectivePHPCNF n),
        (pcrCNFSystem R).size π ≤ 32 * (n + 2) ^ 4) ∧
      (∃ π : NSProof R (ontoFPHPAxioms R (n + 1) n), π.degree ≤ 1))) := by
  have hp1 := bg_matching_families_engine_pillar
  have hp2 := bg_php_graph_and_fphp_obstruction_pillar
  have hp3 := bg_random_kcnf_and_res_pcr_separation_pillar
  have hpeb := algebraic_proof_space_tradeoff_grand_atlas
  have hres := resolution_space_time_width_grand_atlas
  have hphp := pigeonhole_variants_proof_and_tfnp_grand_atlas
  refine ⟨⟨hp1.1, hp1.2.2.2.1⟩, ?_, ?_, ?_⟩
  · refine ⟨fun n => ?_, fun n hn => ?_⟩
    · have h := hp2.1 n
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2⟩
    · have h := hp2.2.1 n hn
      exact ⟨h.2.2.1, h.2.2.2⟩
  · refine ⟨res_vs_pcr_space_separation_theorem.2.2, fun m hm => ?_, hp3.2.2.2⟩
    obtain ⟨b, _, _, hline, _, hmon, hresLB⟩ := hp3.2.2.1 m hm
    exact ⟨b, hline, hmon, hresLB⟩
  · refine ⟨fun F _ B hB => ?_, fun n π => (hres.2.2.2.2.2.1 n π).1, fun R _ _ n => ?_⟩
    · have ht := hpeb.2.2.1.2.2.2 F B hB
      exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    · have h := hphp.1 R n
      exact ⟨h.1, h.2.2⟩

end PNP.AlgebraicMonomialSpaceFrameworkAtlas
