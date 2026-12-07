/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasOchremiakCSPLowerBounds
import PNP.GalesiThapenPebbleGameCore
import PNP.GrigorievTseitinAlgebraicAtlas
import PNP.PolynomialCalculusDistinctPrimesAtlas
import PNP.CSPProofComplexityDichotomyAtlas

/-!
# Proof Complexity Meets Algebra Atlas (Atserias–Ochremiak 2019)

This module packages the full mechanization of Albert Atserias and Joanna Ochremiak's
universal-algebraic proof-complexity framework (*ACM Trans. Comput. Logic* **20**(1), Article 1,
pp. 1–46, 2019, `doi:10.1145/3265985`; preliminary version *LICS 2017*) across four verified
pillars and links it to the published pebble-game, Tseitin, distinct-prime Polynomial Calculus,
and finite-domain CSP proof-complexity atlases:

1. **Pillar 1 — Universal-Algebraic CSP Reduction Hierarchy & Canonical Encodings
   (`ao_algebraic_csp_reduction_hierarchy_pillar`):**
   - Exact equisatisfiability of the propositional encoding `cspCNF A B` and the polynomial-system
     encoding `cspPolySys R A B` (`cspCNF_sat_iff_hom`, `cspCNF_unsat_iff_not_hom`,
     `cspPolySys_unsat_iff_not_hom`) together with their constant-degree `NS`/`PC` equivalence
     (`cspPolySys_iff_cspCNF_ns_pc`).
   - Homomorphic equivalence (`HomEquiv`), core retractions (`CoreRetract`), primitive-positive
     definitions (`HasPPDef`), finite direct powers (`finitePower`), primitive-positive
     interpretations (`HasPPInterp`), and `pp`-constructibility (`HasPPConstruct`), together with
     polymorphism preservation (`polymorphism_preserves_ppFormula`,
     `polymorphism_preserves_ppDef`) and reflexivity/transitivity of the bounded-width,
     bounded-degree, and bounded-rank proof-complexity reductions (`CNFWidthRed`, `PolyRed`,
     `SARankRed`).
2. **Pillar 2 — Four-System Proof-Complexity Invariance (`ao_four_system_invariance_pillar`):**
   - Invariance of `Resolution` narrow width (`Res`), `Nullstellensatz` degree (`NS_R`),
     `Polynomial Calculus` degree (`PC_R`), and `Sherali–Adams` rank (`SA`) across:
     - homomorphic equivalence (`homEquiv_preserves_{resWidth,nsDeg,pcDeg,saRank}`) and core
       retractions (`coreRetract_preserves_all`);
     - primitive-positive definitions (`ppDef_preserves_{resWidth,polyRed,nsDeg,pcDeg,saRank}`);
     - primitive-positive interpretations (`ppInterp_preserves_{resWidth,polyRed,nsDeg,pcDeg,saRank}`);
     - finite powers (`finitePower_preserves_all`) and full `pp`-constructibility
       (`ppConstruct_preserves_all`);
     - constant-addition elimination on finite cores (`core_endomorphism_inv`,
       `elimConstantsExpand_sat_iff`, `elimConstants_preserves_{resWidth,polyRed,nsDeg,pcDeg,saRank}`).
3. **Pillar 3 — Explicit `pp`-Reductions & Unconditional All-Field `Ω(n)` Lower Bounds
   (`ao_all_field_csp_lower_bounds_pillar`):**
   - Explicit reductions `8-LIN_2 ≤_pp 3-SAT`, `8-LIN_3 ≤_ppInterp 3-SAT`,
     `3-SAT ≤_pp 1-in-3-SAT` (without constants), `3-SAT ≤_pp addConstants NAE-3-SAT`, and
     `3-SAT ≤_ppInterp addConstants K_k` for every `k ≥ 3`.
   - Generic all-field transfer theorems (`allField_lb_of_ppInterp_threeSat`,
     `allField_lb_of_ppInterp_addConst_core`) splitting `(2 : F) ≠ 0` versus
     `(2 : F) = 0 → (3 : F) ≠ 0`.
   - Unconditional field-independent-constant `Ω(n)` lower bounds simultaneously across `Res`
     narrow/standard width, `SA` degree, `NS_F` degree, and `PC_F` degree over **every** field `F`
     for `3-SAT`, `1-in-3-SAT`, `NAE-3-SAT`, and `k-Coloring` (`k ≥ 3`, specializing to
     `3-Coloring`), alongside `LIN_2` / `LIN_3` lower bounds over fields with `char F ≠ p`.
4. **Pillar 4 — Polymorphism-vs.-Proof-System Trichotomy & Published Companions
   (`ao_trichotomy_and_published_companions_pillar`):**
   - Concrete three-tier polymorphism classification (`polymorphism_proof_complexity_trichotomy`):
     majority (`2-SAT`) and semilattice (`Horn-3-SAT`) templates with `O(1)` `Res` width and `SA`
     rank; Maltsev linear templates (`LIN_2`, `LIN_3`) with `O(1)` `PC_{𝔽_p}` degree vs. `Ω(n)`
     `Res`/`SA` and `char F ≠ p` `NS_F`/`PC_F` degree; and non-Taylor `NP`-complete cores
     (`3-SAT`, `1-in-3-SAT`, `NAE-3-SAT`, `k-Coloring` for `k ≥ 3`) with `Ω(n)` lower bounds
     across `Res`, `SA`, `NS_F`, and `PC_F` over every field `F`.
   - Direct integration with `gt_pebble_game_iff_narrow_res` (`PNP.GalesiThapenPebbleGameCore`),
     `grigoriev_tseitin_algebraic_atlas` (`PNP.GrigorievTseitinAlgebraicAtlas`),
     `polynomial_calculus_distinct_primes_atlas` (`PNP.PolynomialCalculusDistinctPrimesAtlas`),
     and `csp_proof_complexity_dichotomy_atlas` (`PNP.CSPProofComplexityDichotomyAtlas`).

## Scope Notes

- The universal-algebraic invariance theorems in Pillar 2 cover **width** (`Res`), **degree**
  (`NS_R`, `PC_R` over any commutative ring `R`), and **rank** (`SA`) for arbitrary finite
  relational templates, and Pillar 3 derives unconditional all-field `Ω(n)` lower bounds purely by
  composing these reductions with the base `LIN_2`/`LIN_3` expander lower bounds.
- Full finite-domain CSP complexity dichotomies (Bulatov 2017 / Zhuk 2020, or Schaefer's full
  Boolean dichotomy over arbitrary clones) are outside this 4-module scope; Pillar 4 instead
  establishes the concrete three-tier polymorphism-vs.-proof-system separation on canonical
  templates.
- General Sum-of-Squares (`SoS`) degree preservation under arbitrary `pp`-interpretations
  (Atserias–Ochremiak 2019, Section 8, requiring semidefinite / real-algebraic lifting beyond
  conical `SA` and ideal `NS`/`PC`) is not proved here; `SoS` exponential lower bounds on the
  base `LIN_2`/`LIN_3` and `1-in-3-SAT` families are linked via
  `csp_proof_complexity_dichotomy_atlas`.

## References

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans.
  Comput. Logic **20**(1), Article 1, pp. 1–46, `doi:10.1145/3265985` (*LICS 2017*).
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. Syst. Sci. **74**(3):323–334.
- Dima Grigoriev (1998/2001), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*
  and *Linear lower bound on degrees of Positivstellensatz calculus proofs for the parity*.
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps between
  degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci. **62**(2).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.ProofComplexityMeetsAlgebraAtlas

open PNP.AtseriasOchremiakCSPReductionCore
open PNP.AtseriasOchremiakProofSimulations
open PNP.AtseriasOchremiakCSPLowerBounds

/-! ## Pillar 1: Universal-Algebraic CSP Reduction Hierarchy & Canonical Encodings -/

/-- **Pillar 1 (`ao_algebraic_csp_reduction_hierarchy_pillar`):**
bundles the canonical `cspCNF` and `cspPolySys` encodings, their equisatisfiability and
constant-degree `NS`/`PC` equivalence, the algebraic preorder laws for `HomEquiv`, `CoreRetract`,
`HasPPDef`, `finitePower`, and `HasPPInterp`, polymorphism invariance under `pp`-definitions, and
reflexivity/transitivity of the bounded-width/degree/rank proof-complexity reductions
(`CNFWidthRed`, `PolyRed`, `SARankRed`). -/
theorem ao_algebraic_csp_reduction_hierarchy_pillar :
    -- Canonical CSP encodings & constant-degree `NS`/`PC` equivalence
    (type_of% @cspCNF_sat_iff_hom) ∧
    (type_of% @cspCNF_unsat_iff_not_hom) ∧
    (type_of% @cspPolySys_unsat_iff_not_hom) ∧
    (type_of% @cspPolySys_iff_cspCNF_ns_pc) ∧
    -- Homomorphic equivalence & core retractions
    (type_of% @homEquiv_refl) ∧
    (type_of% @homEquiv_symm) ∧
    (type_of% @homEquiv_trans) ∧
    (type_of% @homEquiv_cspSat_iff) ∧
    (type_of% @coreRetract_homEquiv) ∧
    -- Algebraic closure of `HasPPDef`, `finitePower`, and `HasPPInterp`
    (∀ {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'},
      HasPPDef B B' → HasPPInterp B B') ∧
    (∀ {σ : RelSig} (B : RelStruct σ), HasPPInterp B B) ∧
    (∀ {σ : RelSig} (B : RelStruct σ) (m : Nat), 0 < m → HasPPInterp B (finitePower B m)) ∧
    (∀ {σ₁ σ₂ σ₃ : RelSig} {B₁ : RelStruct σ₁} {B₂ : RelStruct σ₂} {B₃ : RelStruct σ₃},
      HasPPInterp B₁ B₂ → HasPPInterp B₂ B₃ → HasPPInterp B₁ B₃) ∧
    -- Polymorphism invariance under primitive-positive formulas & definitions
    (type_of% @polymorphism_preserves_ppFormula) ∧
    (type_of% @polymorphism_preserves_ppDef) ∧
    -- Bounded-width / bounded-degree / bounded-rank reduction preorders
    (type_of% @polyRed_refl) ∧
    (type_of% @polyRed_trans) ∧
    (type_of% @cnfWidthRed_refl) ∧
    (type_of% @cnfWidthRed_trans) ∧
    (type_of% @saRankRed_refl) ∧
    (type_of% @saRankRed_trans) :=
  ⟨@cspCNF_sat_iff_hom, @cspCNF_unsat_iff_not_hom, @cspPolySys_unsat_iff_not_hom,
   @cspPolySys_iff_cspCNF_ns_pc, @homEquiv_refl, @homEquiv_symm, @homEquiv_trans,
   @homEquiv_cspSat_iff, @coreRetract_homEquiv,
   fun ⟨D⟩ => ⟨ppDef_to_ppInterp D⟩,
   fun B => ⟨ppInterp_refl B⟩,
   fun B m hm => ⟨finitePower_ppInterp B m hm⟩,
   fun ⟨I₁⟩ ⟨I₂⟩ => ⟨ppInterp_trans I₁ I₂⟩,
   @polymorphism_preserves_ppFormula, @polymorphism_preserves_ppDef,
   @polyRed_refl, @polyRed_trans, @cnfWidthRed_refl, @cnfWidthRed_trans,
   @saRankRed_refl, @saRankRed_trans⟩

/-! ## Pillar 2: Four-System Proof-Complexity Invariance (`Res`, `NS`, `PC`, `SA`) -/

/-- **Pillar 2 (`ao_four_system_invariance_pillar`):**
bundles all Atserias–Ochremiak (2019) invariance theorems across `Res` narrow width, `NS_R` degree,
`PC_R` degree (over any commutative ring `R`), and `SA` rank for homomorphic equivalence, core
retractions, `pp`-definitions, `pp`-interpretations, finite powers, `pp`-constructibility, and
constant-addition elimination on finite cores. -/
theorem ao_four_system_invariance_pillar :
    -- Homomorphic equivalence & core retractions
    (type_of% @homEquiv_preserves_resWidth) ∧
    (type_of% @homEquiv_preserves_nsDeg) ∧
    (type_of% @homEquiv_preserves_pcDeg) ∧
    (type_of% @homEquiv_preserves_saRank) ∧
    (type_of% @coreRetract_preserves_all) ∧
    -- `pp`-Definitions
    (type_of% @ppDefExpand_sat_iff) ∧
    (type_of% @ppDef_preserves_resWidth) ∧
    (type_of% @ppDef_preserves_polyRed) ∧
    (type_of% @ppDef_preserves_nsDeg) ∧
    (type_of% @ppDef_preserves_pcDeg) ∧
    (type_of% @ppDef_preserves_saRank) ∧
    -- `pp`-Interpretations, finite powers, & `pp`-constructibility
    (type_of% @ppInterpExpand_sat_iff) ∧
    (type_of% @ppInterp_preserves_resWidth) ∧
    (type_of% @ppInterp_preserves_polyRed) ∧
    (type_of% @ppInterp_preserves_nsDeg) ∧
    (type_of% @ppInterp_preserves_pcDeg) ∧
    (type_of% @ppInterp_preserves_saRank) ∧
    (type_of% @finitePower_preserves_all) ∧
    (type_of% @ppConstruct_preserves_all) ∧
    -- Constant-addition elimination on finite cores
    (type_of% @core_endomorphism_inv) ∧
    (type_of% @elimConstantsExpand_sat_iff) ∧
    (type_of% @elimConstants_preserves_resWidth) ∧
    (type_of% @elimConstants_preserves_polyRed) ∧
    (type_of% @elimConstants_preserves_nsDeg) ∧
    (type_of% @elimConstants_preserves_pcDeg) ∧
    (type_of% @elimConstants_preserves_saRank) :=
  ⟨@homEquiv_preserves_resWidth, @homEquiv_preserves_nsDeg, @homEquiv_preserves_pcDeg,
   @homEquiv_preserves_saRank, @coreRetract_preserves_all,
   @ppDefExpand_sat_iff, @ppDef_preserves_resWidth, @ppDef_preserves_polyRed,
   @ppDef_preserves_nsDeg, @ppDef_preserves_pcDeg, @ppDef_preserves_saRank,
   @ppInterpExpand_sat_iff, @ppInterp_preserves_resWidth, @ppInterp_preserves_polyRed,
   @ppInterp_preserves_nsDeg, @ppInterp_preserves_pcDeg, @ppInterp_preserves_saRank,
   @finitePower_preserves_all, @ppConstruct_preserves_all,
   @core_endomorphism_inv, @elimConstantsExpand_sat_iff, @elimConstants_preserves_resWidth,
   @elimConstants_preserves_polyRed, @elimConstants_preserves_nsDeg,
   @elimConstants_preserves_pcDeg, @elimConstants_preserves_saRank⟩

/-! ## Pillar 3: Explicit `pp`-Reductions & Unconditional All-Field `Ω(n)` Lower Bounds -/

/-- **Pillar 3 (`ao_all_field_csp_lower_bounds_pillar`):**
bundles all explicit universal-algebraic CSP reductions, the two generic all-field transfer
theorems (`allField_lb_of_ppInterp_threeSat`, `allField_lb_of_ppInterp_addConst_core`), the base
`LIN_2`/`LIN_3` linear lower bounds in `RelStruct` encoding, and the concrete unconditional
all-field `Ω(n)` lower bounds across `Res`, `SA`, `NS_F`, and `PC_F` for `3-SAT`, `1-in-3-SAT`,
`NAE-3-SAT`, `k-Coloring` (`k ≥ 3`), and `3-Coloring`. -/
theorem ao_all_field_csp_lower_bounds_pillar :
    -- Explicit `pp`-definitions & `pp`-interpretations
    HasPPDef threeSatStruct lin2_8Struct ∧
    HasPPInterp threeSatStruct lin3_8Struct ∧
    HasPPDef oneInThreeStruct threeSatStruct ∧
    HasPPDef (addConstants nae3SatStruct) threeSatStruct ∧
    (∀ k : Nat, (hk : 3 ≤ k) → HasPPInterp (addConstants (kColorStruct k hk)) threeSatStruct) ∧
    HasPPInterp (addConstants threeColorStruct) threeSatStruct ∧
    -- Generic all-field lower-bound transfer engines
    (type_of% @allField_lb_of_ppInterp_threeSat) ∧
    (type_of% @allField_lb_of_ppInterp_addConst_core) ∧
    -- Concrete linear `Ω(n)` lower bounds
    (type_of% @lin2_lin3_struct_linear_lb) ∧
    AllFieldLinearLB threeSatStruct ∧
    AllFieldLinearLB oneInThreeStruct ∧
    AllFieldLinearLB nae3SatStruct ∧
    (∀ k : Nat, (hk : 3 ≤ k) → AllFieldLinearLB (kColorStruct k hk)) ∧
    AllFieldLinearLB threeColorStruct :=
  ⟨lin2_8_hasPPDef_threeSat, lin3_8_hasPPInterp_threeSat, threeSat_hasPPDef_oneInThree,
   threeSat_hasPPDef_addConst_nae3Sat, threeSat_hasPPInterp_addConst_kColor,
   threeSat_hasPPInterp_addConst_threeColor,
   @allField_lb_of_ppInterp_threeSat, @allField_lb_of_ppInterp_addConst_core,
   lin2_lin3_struct_linear_lb,
   threeSat_all_field_linear_lb, oneInThree_all_field_linear_lb,
   nae3Sat_all_field_linear_lb, kColor_all_field_linear_lb, threeColor_all_field_linear_lb⟩

/-! ## Pillar 4: Polymorphism-vs.-Proof-System Trichotomy & Published Companions -/

/-- **Pillar 4 (`ao_trichotomy_and_published_companions_pillar`):**
unites the three-tier polymorphism-vs.-proof-system trichotomy (`2-SAT`/Horn vs. `LIN_2`/`LIN_3`
vs. `3-SAT`/`1-in-3`/`NAE-3`/`k-COL`) with the four published companion theorems across pebble
games, Tseitin algebraic lower bounds, distinct-prime Polynomial Calculus gaps, and finite-domain
CSP proof-complexity dichotomies. -/
theorem ao_trichotomy_and_published_companions_pillar :
    (type_of% @polymorphism_proof_complexity_trichotomy) ∧
    (type_of% @PNP.GalesiThapenPebbleGameCore.gt_pebble_game_iff_narrow_res) ∧
    (type_of% @PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas) ∧
    (type_of% @PNP.PolynomialCalculusDistinctPrimesAtlas.polynomial_calculus_distinct_primes_atlas) ∧
    (type_of% @PNP.CSPProofComplexityDichotomyAtlas.csp_proof_complexity_dichotomy_atlas) :=
  ⟨polymorphism_proof_complexity_trichotomy,
   @PNP.GalesiThapenPebbleGameCore.gt_pebble_game_iff_narrow_res,
   PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas,
   PNP.PolynomialCalculusDistinctPrimesAtlas.polynomial_calculus_distinct_primes_atlas,
   PNP.CSPProofComplexityDichotomyAtlas.csp_proof_complexity_dichotomy_atlas⟩

/-! ## Master Capstone Theorem -/

/-- **Proof Complexity Meets Algebra Grand Atlas (`proof_complexity_meets_algebra_atlas`):**
the single top-level conjunction uniting all four pillars of the Atserias–Ochremiak (2019)
mechanization and its published proof-complexity companions:
1. Universal-algebraic CSP reduction hierarchy & canonical encodings
   (`ao_algebraic_csp_reduction_hierarchy_pillar`);
2. Four-system (`Res`, `NS_R`, `PC_R`, `SA`) proof-complexity invariance across homomorphic
   equivalence, core retractions, `pp`-definitions, `pp`-interpretations, finite powers,
   `pp`-constructibility, and core constant elimination (`ao_four_system_invariance_pillar`);
3. Explicit `pp`-reductions and unconditional all-field `Ω(n)` lower bounds for `3-SAT`,
   `1-in-3-SAT`, `NAE-3-SAT`, `k-Coloring` (`k ≥ 3`), and `3-Coloring`
   (`ao_all_field_csp_lower_bounds_pillar`);
4. Polymorphism-vs.-proof-system trichotomy & published pebble-game, Tseitin, distinct-prime
   Polynomial Calculus, and CSP proof-complexity companion atlases
   (`ao_trichotomy_and_published_companions_pillar`). -/
theorem proof_complexity_meets_algebra_atlas :
    (type_of% @ao_algebraic_csp_reduction_hierarchy_pillar) ∧
    (type_of% @ao_four_system_invariance_pillar) ∧
    (type_of% @ao_all_field_csp_lower_bounds_pillar) ∧
    (type_of% @ao_trichotomy_and_published_companions_pillar) :=
  ⟨ao_algebraic_csp_reduction_hierarchy_pillar,
   ao_four_system_invariance_pillar,
   ao_all_field_csp_lower_bounds_pillar,
   ao_trichotomy_and_published_companions_pillar⟩

end PNP.ProofComplexityMeetsAlgebraAtlas
