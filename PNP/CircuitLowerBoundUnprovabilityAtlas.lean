/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovSplitBAAndNaturalProofsBridge
import PNP.NaturalProofsBarrier
import PNP.ProofComplexityGeneratorsCore
import PNP.ProofComplexityGenerators
import PNP.FiniteDomainIncompletenessAtlas

/-!
# Atlas: Unprovability of Circuit Lower Bounds in Bounded Arithmetic (Razborov 1995)

This capstone atlas unifies our mechanization of Alexander A. Razborov, *"Unprovability of Lower
Bounds on Circuit Size in Certain Fragments of Bounded Arithmetic"* (*Izvestiya: Mathematics*
**59**(1):205–227, 1995, `doi:10.1070/IM1995v059n01ABEH000009`) across:

- `PNP.RazborovCircuitLowerBoundFormulaCore` (`CircuitLB(f, s)`, truth-table generator `TT_{n, s}`,
  quantitative `sWPHP` counting, `KPT` / Herbrand Student–Teacher protocols, and `SplitBAProof`
  with unconditional linear-size feasible Craig interpolation),
- `PNP.RazborovPRGToUnprovabilityEngine` (`SmallCircuitPRG`, `HasStrongPRG`, exact bijective
  `2 ^ d * survivors = 2 ^ (2 ^ n)` KPT refuter counting, PRG-breaking engines, and Razborov's
  conditional unprovability theorems across split bounded arithmetic, `PV₁`, `S¹₂`, `IS¹₂`,
  `S¹₂(Π₁ᵇ)`, `T¹₂`, `S²₂`, and `SAT ∉ P/poly`),
- `PNP.RazborovSplitBAAndNaturalProofsBridge` (exact two-way equivalence between split bounded
  arithmetic / `sWPHP`-interpolation and Razborov–Rudich natural proofs, `S²₂(PV)` KPT/GGM bridge,
  and sharp contrast with `AC⁰` and monotone lower bounds),

together with the published metamathematical barrier libraries:

- `PNP.NaturalProofsBarrier` (constructive Razborov–Rudich natural-proofs metatheorem and
  evasion witnesses),
- `PNP.ProofComplexityGeneratorsCore` & `PNP.ProofComplexityGenerators` (`τ`-formulas, `ttGen`,
  Nisan–Wigderson & `dWPHP` generators, and `razborov_krajicek_natural_proofs_vs_ef_ttGen`), and
- `PNP.FiniteDomainIncompletenessAtlas` (Pudlák's 2017 finite-domain incompleteness conjecture web,
  finite consistency towers, and cryptographic / weak-system separations).

## Unconditional vs. Conditional Summary & Honest Scope

1. **Unconditional theorems:**
   - Exact equivalences `CircuitLB n s f ↔ f.length = 2 ^ n ∧ ¬ InTTGenRange n s f ↔
     f.length = 2 ^ n ∧ HardTruthTable n s f ↔ f.length = 2 ^ n ∧ τ(TT_{n, s})_f` (`1 ≤ s`),
     and quantitative Shannon / `sWPHP` counting (`≥ 2^(2^n) - 2^(genInLen n s)` hard tables).
   - Constructive linear-size feasible Craig interpolation for `SplitBAProof`
     (`(extractInterpolant π).size ≤ π.size`) and exact two-way equivalence with `TTFormula`
     natural properties and `sWPHP` interpolants.
   - Exact bijective uniform survivor count `2 ^ d * survivors = 2 ^ (2 ^ n)` for `d`-query
     `KPT` / Herbrand refuter tests, plus syntactic witnessing extraction (`PV₁` KPT Students,
     `S¹₂` `PV₁` refuters, `S¹₂(Π₁ᵇ)` KPT Students, `S²₂` `FP^{NP}` refuters).
   - Unconditional non-existence of `AC⁰` PRFs (`no_ac0_prf_unconditional`) and monotone PRFs
     (`no_monotone_prf_unconditional`), paired with constructive `APC₁` refuters for `PARITY ∉ AC⁰`
     and monotone `CLIQUE`, and monotone vs. non-monotone proof-complexity equivalences.
2. **Conditional theorems (explicit cryptographic hypotheses):**
   - Every unprovability theorem for super-polynomial general circuit lower bounds (in `SplitBA`,
     `PV₁`, `S¹₂`, `IS¹₂`, `S¹₂(Π₁ᵇ)`, `T¹₂`, `S²₂`, and split/naturalizing formalizations of
     `SAT ∉ P/poly`) explicitly assumes a strong pseudorandom generator or pseudorandom function
     family (`HasStrongPRG`, `HasStrongBitSizePRG`, `PRFSecure`, or `DemiSecurePRF`).
3. **Transparent scope boundary:**
   - The unconditional feasible interpolation theorem holds for the explicit split calculus
     `SplitBAProof`; the bounded-arithmetic unprovability theorems for `PV₁`–`S²₂` apply to
     split derivations with dense feasible interpolants and to truth-table lower bounds from large
     feasible premises (or relativized `S¹₂(α)` unconditionally). Unconditional unprovability of
     fixed-function `SAT ∉ P/poly` in unrestricted non-split `S²₂` remains an open problem, and
     nothing here resolves `P` versus `NP`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CircuitLowerBoundUnprovabilityAtlas

open PNP.Razborov95Unprovability
open PNP.NaturalProofsBarrier (TruthTableProperty UsefulAgainstBitSize LargeDensity
  ConstructiveProperty PRFEnsemble PRFSecure razborov_rudich_natural_proofs_barrier
  razborov_rudich_barrier)
open PNP.ProofComplexityGenerators (HardTruthTable tauFormula ttGen
  tau_ttGen_iff_circuit_lower_bound ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P
  razborov_krajicek_natural_proofs_vs_ef_ttGen proof_complexity_generators_synthesis)
open PNP.FiniteDomainIncompletenessAtlas (finite_domain_incompleteness_atlas)

/-! ## Section 1: Formula Core, Truth-Table Generator, and Split Interpolation Tier -/

/-- **Tier 1 Atlas (Unconditional Formula Core & Split Feasible Interpolation):**
bundles the exact `CircuitLB(f, s) ↔ ¬ InTTGenRange ↔ HardTruthTable ↔ τ(TT_{n,s}) ↔ EFProof`
equivalences, quantitative Shannon / `sWPHP` counting, `KPT` / Herbrand Student–Teacher protocols,
and unconditional linear-size Craig interpolation for `SplitBAProof`. -/
theorem razborov95_formula_and_split_interpolation_atlas :
    (type_of% circuitLB_iff_hardTruthTable) ∧
    (type_of% circuitLB_iff_not_in_ttGenRange) ∧
    (type_of% circuitLB_iff_tau_tautology) ∧
    (type_of% circuitLB_iff_ef_refutation) ∧
    (type_of% swphp_ttGen_hard_table_count) ∧
    (type_of% swphp_ttGen_exists_circuitLB) ∧
    (type_of% ttGen_kptWins_extracts_circuitLB) ∧
    (type_of% @splitBAProof_sound) ∧
    (type_of% @extractInterpolant_sound) ∧
    (type_of% @extractInterpolant_size_le) ∧
    (type_of% @splitBA_circuitLB_extracts_useful_interpolant) ∧
    (type_of% splitBA_bitSizeLB_extracts_useful_property) :=
  ⟨circuitLB_iff_hardTruthTable,
   circuitLB_iff_not_in_ttGenRange,
   circuitLB_iff_tau_tautology,
   circuitLB_iff_ef_refutation,
   swphp_ttGen_hard_table_count,
   swphp_ttGen_exists_circuitLB,
   ttGen_kptWins_extracts_circuitLB,
   @splitBAProof_sound,
   @extractInterpolant_sound,
   @extractInterpolant_size_le,
   @splitBA_circuitLB_extracts_useful_interpolant,
   splitBA_bitSizeLB_extracts_useful_property⟩

/-! ## Section 2: PRG-to-Unprovability and `KPT` Student-Breaking Tier -/

/-- **Tier 2 Atlas (PRG-to-Unprovability & `KPT` Student-Breaking Engine):**
bundles `SmallCircuitPRG` range containment in `TT_{n, s}`, the `PRFSecure → HasStrongBitSizePRG`
and Nisan–Wigderson stretching bridges, the exact bijective `2 ^ d * survivors = 2 ^ (2 ^ n)`
refuter counting law, the generator-breaking engines, and Razborov's (1995) main conditional
unprovability theorem across `SplitBA`, `PV₁`, `S¹₂`, `IS¹₂`, `S¹₂(Π₁ᵇ)`, `T¹₂`, `S²₂`, and
`SAT ∉ P/poly`. -/
theorem razborov95_prg_to_unprovability_atlas :
    (type_of% @SmallCircuitPRG.output_in_ttGenRange) ∧
    (type_of% @hasStrongBitSizePRG_of_prfSecure) ∧
    (type_of% @nw_generator_stretching_bridge) ∧
    (type_of% kptCandidateRefuterFormula_size_le) ∧
    (type_of% kptCandidateRefuterFormula_eval) ∧
    (type_of% kptCandidateRefuterTest_exact_survivor_count) ∧
    (type_of% kptCandidateRefuterTest_density_half) ∧
    (type_of% @useful_and_large_breaks_smallCircuitPRG) ∧
    (type_of% @uniform_kpt_student_breaks_prg) ∧
    (type_of% @splitBA_circuitLB_breaks_smallCircuitPRG) ∧
    (type_of% @splitBA_bitSizeLB_breaks_prfEnsemble) ∧
    (type_of% @splitBA_cannot_prove_bitSizeLB_under_prf) ∧
    (type_of% razborov_1995_main_unprovability_theorem) :=
  ⟨@SmallCircuitPRG.output_in_ttGenRange,
   @hasStrongBitSizePRG_of_prfSecure,
   @nw_generator_stretching_bridge,
   kptCandidateRefuterFormula_size_le,
   kptCandidateRefuterFormula_eval,
   kptCandidateRefuterTest_exact_survivor_count,
   kptCandidateRefuterTest_density_half,
   @useful_and_large_breaks_smallCircuitPRG,
   @uniform_kpt_student_breaks_prg,
   @splitBA_circuitLB_breaks_smallCircuitPRG,
   @splitBA_bitSizeLB_breaks_prfEnsemble,
   @splitBA_cannot_prove_bitSizeLB_under_prf,
   razborov_1995_main_unprovability_theorem⟩

/-! ## Section 3: Natural Proofs, Proof-Complexity Generators, and Weak-vs-General Contrast Tier -/

/-- **Tier 3 Atlas (Split BA ↔ Natural Proofs, Generators, and `AC⁰` / Monotone Contrast):**
bundles the exact two-way equivalence between `SplitBAProof` / `sWPHP`-interpolation and
Razborov–Rudich natural properties, `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`ProofComplexityGenerators` (`tau_ttGen_iff_circuit_lower_bound`,
`ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P`, `proof_complexity_generators_synthesis`),
the `AC⁰` / monotone vs. general circuit dichotomy, and the transparent scope bridge. -/
theorem razborov95_natural_proofs_and_contrast_atlas :
    (type_of% @swphpInterpolant_iff_certifies_circuitLB) ∧
    (type_of% @splitBA_bitSize_iff_natural_ttFormula_property) ∧
    (type_of% splitBA_ttGen_iff_swphp_ttFormula_interpolant) ∧
    (type_of% @certified_lb_natural_and_prg_barrier) ∧
    (type_of% weak_vs_general_circuit_lb_dichotomy) ∧
    (type_of% razborov95_syntactic_vs_interface_scope_bridge) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (type_of% @tau_ttGen_iff_circuit_lower_bound) ∧
    (type_of% ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P) ∧
    (type_of% proof_complexity_generators_synthesis) :=
  ⟨@swphpInterpolant_iff_certifies_circuitLB,
   @splitBA_bitSize_iff_natural_ttFormula_property,
   splitBA_ttGen_iff_swphp_ttFormula_interpolant,
   @certified_lb_natural_and_prg_barrier,
   weak_vs_general_circuit_lb_dichotomy,
   razborov95_syntactic_vs_interface_scope_bridge,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   @tau_ttGen_iff_circuit_lower_bound,
   ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P,
   proof_complexity_generators_synthesis⟩

/-! ## Section 4: Grand Capstone Atlas -/

/-- **Grand Circuit Lower-Bound Unprovability Atlas:**
unifies Razborov (1995) (`razborov95_formula_and_split_interpolation_atlas`,
`razborov95_prg_to_unprovability_atlas`, `razborov95_natural_proofs_and_contrast_atlas`) with
Pudlák's (2017) finite-domain incompleteness programme
(`PNP.FiniteDomainIncompletenessAtlas.finite_domain_incompleteness_atlas`), presenting the
complete metamathematical landscape of circuit lower-bound unprovability in bounded arithmetic,
natural proofs, proof complexity generators, and finite consistency. -/
theorem circuit_lower_bound_unprovability_grand_atlas :
    (type_of% razborov95_formula_and_split_interpolation_atlas) ∧
    (type_of% razborov95_prg_to_unprovability_atlas) ∧
    (type_of% razborov95_natural_proofs_and_contrast_atlas) ∧
    (type_of% finite_domain_incompleteness_atlas) :=
  ⟨razborov95_formula_and_split_interpolation_atlas,
   razborov95_prg_to_unprovability_atlas,
   razborov95_natural_proofs_and_contrast_atlas,
   finite_domain_incompleteness_atlas⟩

end PNP.CircuitLowerBoundUnprovabilityAtlas
