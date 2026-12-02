/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FeigenbaumFortnowPHCollapseTheorem
import PNP.WorstToAverageMetaComplexityAtlas
import PNP.InteractiveAndProbabilisticProofAtlas
import PNP.NPInPPolyProvabilityAtlas

/-!
# Random-Self-Reducibility Atlas: Feigenbaum–Fortnow, Non-Adaptive RSR, and PH Barriers

This capstone atlas integrates our complete formalization of Joan Feigenbaum & Lance Fortnow,
*"Random-Self-Reducibility of Complete Sets"*, *SIAM J. Comput.* **22**(5):994–1005 (1993),
`doi:10.1137/0222061` (*Structures* 1991, pp. 124–132, `doi:10.1109/sct.1991.160252`), across
the four-module chain `RandomSelfReducibilityCore` → `FeigenbaumFortnowAMProtocolCore` →
`FeigenbaumFortnowPHCollapseTheorem` → `RandomSelfReducibilityAtlas`, together with the companion
complexity-theoretic atlases in `PNP`:

1. **Non-Adaptive RSR Witnesses & Structural Separations (`Section 1`):**
   * Unconditional `IsUniformMassNonAdaptiveRSR` witness for every `InP` language and for
     `parityWord` (giving unconditional `InBM_AM (fun x => !parityWord x)`).
   * `lengthInvariant_isExactNonAdaptiveRSR` proving that every length-invariant set (including
     arbitrary unary `TALLY ∩ NP` sets) has a `1`-RSR, pinpointing why non-uniform expected-`YES`
     mass advice is intrinsic in the general Feigenbaum–Fortnow theorem whereas uniform-mass RSR
     drops directly into uniform `AM`.
   * Full algebraic and number-theoretic self-reductions: low-degree multivariate polynomials over any
     field (`low_degree_poly_line_rsr`), Lipton's `(n + 1)`-query `#P` permanent (`lipton_permanent_rsr`),
     arithmetized `3-CNF` (`arith_threeCNF_rsr`), additive group linear functionals
     (`linear_fn_zmod_2rsr`), quadratic residuosity (`qr_zmod_prime_2rsr`), and cyclic discrete
     logarithm (`dlog_cyclic_group_1rsr`).
2. **Feigenbaum–Fortnow Protocol, Third/Second-Level Collapse, & Barriers (`Section 2`):**
   * Bounded integer Chebyshev concentration (`chebyshev_bounded_block_tail`), non-uniform
     `AM/poly ∩ coNP/poly` simulation (`feigenbaum_fortnow_rsr_in_AMPoly`,
     `feigenbaum_fortnow_rsr_in_coNPPoly`), and uniform-mass `AM` simulation
     (`feigenbaum_fortnow_uniform_mass_in_AM`).
   * Main collapse theorems (`feigenbaum_fortnow_np_complete_rsr_collapses_ph` at `Σ₃ᵖ = Π₃ᵖ`, and
     `feigenbaum_fortnow_uniform_mass_collapses_ph_sigma2` at `Σ₂ᵖ = Π₂ᵖ`) and their contrapositive
     non-reducibility barriers (`ph_noncollapse_implies_no_np_complete_rsr`,
     `sigma3_ne_pi3_implies_satWord_not_rsr`,
     `ph_sigma2_uncollapsed_implies_no_np_complete_uniform_mass_rsr`).
3. **Adjacent Meta-Complexity & Proof-Complexity Synthesis (`Section 3`) and Grand Atlas (`Section 4`):**
   * Connects Feigenbaum–Fortnow non-adaptive worst-to-worst RSR barriers directly with
     Bogdanov–Trevisan's (2006) smooth non-adaptive black-box worst-to-average-case `coNP/poly`
     barrier, Hirahara's (2018) white-box `GapBMKt` barrier evasion, Boppana–Håstad–Zachos
     `coNP ⊆ AM` collapse, and Cook–Krajíček's (2007) bounded-arithmetic `NP ⊆ P/poly` unprovability
     atlas.

## Scope & Honest Accounting

* **Unconditional vs. conditional:** All protocol constructions, algebraic RSR witnesses, `Σ₃ᵖ` /
  `Σ₂ᵖ` PH-collapse implications, and contrapositive non-reducibility theorems are proved
  unconditionally over the clocked `BinaryMachine` model. No collapse or separation of `PH` or
  `P` vs `NP` is claimed unconditionally.
* **Non-uniform vs. uniform distinction:** General `InNP L ∧ IsNonAdaptiveRSR L k` is proved to
  imply `InCoreAMPoly (fun x => !L x)` and `InCoNPPoly L` (yielding Yap's `Σ₃ᵖ` collapse when
  applied to `NP`-complete sets), matching Theorem 3.1 of Feigenbaum–Fortnow (1993) rather than an
  unsound uniform `AM` claim without computable query mass. Adding `IsUniformMassNonAdaptiveRSR`
  yields uniform `InBM_AM (fun x => !L x)` and BHZ `Σ₂ᵖ` collapse.
-/

set_option autoImplicit false

namespace PNP.RandomSelfReducibilityAtlas

open PNP.ImpagliazzoFiveWorldsCore (InP InNP)
open PNP.RandomSelfReducibilityCore (IsNonAdaptiveRSR IsExactNonAdaptiveRSR IsPolyNonAdaptiveRSR
  IsUniformMassNonAdaptiveRSR inP_isUniformMassNonAdaptiveRSR lengthInvariant_isExactNonAdaptiveRSR
  parityWord parityWord_isUniformMass2RSR low_degree_poly_line_rsr lipton_permanent_rsr
  arith_threeCNF_rsr linear_fn_zmod_2rsr qr_zmod_prime_2rsr dlog_cyclic_group_1rsr)
open PNP.FeigenbaumFortnowAMProtocolCore (chebyshev_bounded_block_tail
  feigenbaum_fortnow_rsr_in_AMPoly feigenbaum_fortnow_rsr_in_coNPPoly
  feigenbaum_fortnow_rsr_in_NPPoly_inter_coNPPoly feigenbaum_fortnow_uniform_mass_in_AM
  feigenbaum_fortnow_uniform_mass_in_PiP2 feigenbaum_fortnow_uniform_mass_in_coNPPoly
  parityWord_neg_in_AM)
open PNP.FeigenbaumFortnowPHCollapseTheorem (IsNPManyOneComplete satWord_isNPManyOneComplete
  inNPPoly_precomp inCoNPPoly_precomp inCoreAMPoly_precomp inBM_Sigma3_iff_inBM_SigmaP3
  inBM_Pi3_iff_inBM_PiP3 feigenbaum_fortnow_poly_rsr_coNP_in_AMPoly
  feigenbaum_fortnow_np_complete_rsr_collapses_ph
  feigenbaum_fortnow_uniform_mass_collapses_ph_sigma2
  ph_noncollapse_implies_no_np_complete_rsr sigma3_ne_pi3_implies_satWord_not_rsr
  ph_sigma2_uncollapsed_implies_no_np_complete_uniform_mass_rsr)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly InCoreAMPoly)
open PNP.MerlinArthurProofSystems (InBM_AM exists_pBounded_maProofSystem_iff_coNP_in_AM
  pBounded_maProofSystem_implies_ph_collapse_sigma2)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP InBM_PH)
open PNP.YapThirdLevelCollapseCore (InBM_Pi3)
open PNP.ClockedAlternationCore (InBM_Sigma3)
open PNP.SATCertificate (satWord)
open PNP.BogdanovTrevisanBlackBoxBarrier (bogdanov_trevisan_bb_implies_coNP_poly
  satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly)
open PNP.WorstToAverageMetaComplexityAtlas (satWord_no_bb_worst_to_avg_unless_ph_collapse
  satWord_no_bb_worst_to_avg_under_ph_noncollapse hirahara_evades_bogdanov_trevisan_non_blackbox
  impagliazzo_bogdanov_trevisan_hirahara_atlas)
open PNP.InteractiveProofAtlas (interactive_and_probabilistic_proof_grand_atlas)
open PNP.NPInPPolyProvabilityAtlas (proof_systems_with_advice_and_hierarchy_atlas
  kpt_maximality_and_advice_collapse_atlas ph_collapses_unprovability_and_duality_atlas
  cook_krajicek_2007_grand_atlas)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Non-Adaptive RSR Witnesses and Algebraic Self-Reductions Atlas -/

/-- **Tier 1 Atlas (Constructive RSR Witnesses & Structural Separations):**
Bundles the complexity-theoretic base witnesses (`InP`, length-invariant sets, `parityWord` in
`IsUniformMassNonAdaptiveRSR` and `!parityWord ∈ AM`), polynomial line interpolation, Lipton's
permanent `(n + 1)`-RSR, arithmetized `3-CNF` RSR, linear group homomorphisms, quadratic
residuosity over `(ZMod p)ˣ`, and cyclic discrete logarithm `1`-RSR. -/
theorem rsr_algebraic_and_structural_witness_atlas :
    (∀ {L : Word → Bool}, InP L → IsUniformMassNonAdaptiveRSR L (fun _ => 1)) ∧
    (∀ {L : Word → Bool},
      (∀ x y : Word, x.length = y.length → L x = L y) → IsExactNonAdaptiveRSR L (fun _ => 1)) ∧
    (IsUniformMassNonAdaptiveRSR parityWord (fun _ => 2) ∧ InBM_AM (fun x => !parityWord x)) ∧
    (type_of% @low_degree_poly_line_rsr) ∧
    (type_of% @lipton_permanent_rsr) ∧
    (type_of% @arith_threeCNF_rsr) ∧
    (type_of% @linear_fn_zmod_2rsr) ∧
    (type_of% @qr_zmod_prime_2rsr) ∧
    (type_of% @dlog_cyclic_group_1rsr) :=
  ⟨fun hL => inP_isUniformMassNonAdaptiveRSR hL,
   fun hinv => lengthInvariant_isExactNonAdaptiveRSR hinv,
   ⟨parityWord_isUniformMass2RSR, parityWord_neg_in_AM⟩,
   @low_degree_poly_line_rsr,
   @lipton_permanent_rsr,
   @arith_threeCNF_rsr,
   @linear_fn_zmod_2rsr,
   @qr_zmod_prime_2rsr,
   @dlog_cyclic_group_1rsr⟩

/-! ## Section 2: Feigenbaum–Fortnow Protocol, PH Collapse, & Contrapositive Barrier Atlas -/

/-- **Tier 2 Atlas (Feigenbaum–Fortnow Protocol, PH Collapse, & Contrapositive Barriers):**
Unites Chebyshev block concentration, the `NP ∩ RSR ⇒ AM/poly ∩ coNP/poly` and `NP ∩ UniformMassRSR
⇒ AM ∩ Π₂ᵖ` containment theorems, `NP`-completeness of `satWord`, full `Σ₃ᵖ` and uniform `Σ₂ᵖ`
Polynomial Hierarchy collapses, and both contrapositive non-reducibility barriers against
`NP`-complete sets and `satWord`. -/
theorem feigenbaum_fortnow_ph_collapse_and_barrier_atlas :
    (type_of% chebyshev_bounded_block_tail) ∧
    (∀ {L : Word → Bool} {k : Nat → Nat}, InNP L → IsNonAdaptiveRSR L k →
      InCoreAMPoly (fun x => !L x) ∧ InCoNPPoly L ∧ InNPPoly L) ∧
    (∀ {L : Word → Bool} {k : Nat → Nat}, InNP L → IsUniformMassNonAdaptiveRSR L k →
      InBM_AM (fun x => !L x) ∧ InBM_PiP 2 (fun x => !L x) ∧ InCoNPPoly L) ∧
    IsNPManyOneComplete satWord ∧
    (∀ {L : Word → Bool}, IsNPManyOneComplete L → IsPolyNonAdaptiveRSR L →
      (∀ K : Word → Bool, InCoNP K → InCoreAMPoly K) ∧
      (∀ K : Word → Bool, InCoNP K → InNPPoly K) ∧
      InCoNPPoly satWord ∧
      (∀ K : Word → Bool, InBM_Pi3 K → InBM_Sigma3 K) ∧
      (∀ K : Word → Bool, InBM_Sigma3 K ↔ InBM_Pi3 K) ∧
      (∀ K : Word → Bool, InBM_PH K → InBM_SigmaP 3 K) ∧
      (∀ (m : Nat) (K : Word → Bool), InBM_PiP m K → InBM_SigmaP 3 K) ∧
      (∀ K : Word → Bool, InBM_SigmaP 3 K ↔ InBM_PiP 3 K)) ∧
    (∀ {L : Word → Bool} {k : Nat → Nat},
      IsNPManyOneComplete L → IsUniformMassNonAdaptiveRSR L k →
      (∀ K : Word → Bool, InCoNP K → InBM_AM K) ∧
      (∀ K : Word → Bool, InBM_PH K → InBM_SigmaP 2 K) ∧
      (∀ (m : Nat) (K : Word → Bool), InBM_PiP m K → InBM_SigmaP 2 K) ∧
      (∀ K : Word → Bool, InBM_SigmaP 2 K ↔ InBM_PiP 2 K) ∧
      ((∀ K : Word → Bool, InCoNP K → InNPPoly K) ∧ InCoNPPoly satWord)) ∧
    (type_of% ph_noncollapse_implies_no_np_complete_rsr) ∧
    (type_of% sigma3_ne_pi3_implies_satWord_not_rsr) ∧
    (type_of% ph_sigma2_uncollapsed_implies_no_np_complete_uniform_mass_rsr) :=
  ⟨chebyshev_bounded_block_tail,
   fun hNP hRSR => ⟨feigenbaum_fortnow_rsr_in_AMPoly hNP hRSR,
     feigenbaum_fortnow_rsr_in_NPPoly_inter_coNPPoly hNP hRSR |>.2,
     feigenbaum_fortnow_rsr_in_NPPoly_inter_coNPPoly hNP hRSR |>.1⟩,
   fun hNP hRSR => ⟨feigenbaum_fortnow_uniform_mass_in_AM hNP hRSR,
     feigenbaum_fortnow_uniform_mass_in_PiP2 hNP hRSR,
     feigenbaum_fortnow_uniform_mass_in_coNPPoly hNP hRSR⟩,
   satWord_isNPManyOneComplete,
   fun hC hRSR => feigenbaum_fortnow_np_complete_rsr_collapses_ph hC hRSR,
   fun hC hRSR => feigenbaum_fortnow_uniform_mass_collapses_ph_sigma2 hC hRSR,
   ph_noncollapse_implies_no_np_complete_rsr,
   sigma3_ne_pi3_implies_satWord_not_rsr,
   ph_sigma2_uncollapsed_implies_no_np_complete_uniform_mass_rsr⟩

/-! ## Section 3: Contrast with Adjacent Meta-Complexity & Proof-Complexity Atlases -/

/-- **Tier 3 Atlas (Black-Box Barriers, Meta-Complexity Evasion, Probabilistic Proofs, & BA):**
Links the Feigenbaum–Fortnow worst-to-worst RSR barrier with Bogdanov–Trevisan's non-adaptive
black-box worst-to-average-case `coNP/poly` barrier, Hirahara's white-box `GapBMKt` evasion,
Boppana–Håstad–Zachos `coNP ⊆ AM` collapse, and Cook–Krajíček's `NP ⊆ P/poly` unprovability
duality across bounded arithmetic. -/
theorem rsr_adjacent_meta_and_proof_complexity_atlas :
    (type_of% @bogdanov_trevisan_bb_implies_coNP_poly) ∧
    (type_of% satWord_no_bb_worst_to_avg_unless_ph_collapse) ∧
    (type_of% satWord_no_bb_worst_to_avg_under_ph_noncollapse) ∧
    (type_of% hirahara_evades_bogdanov_trevisan_non_blackbox) ∧
    (type_of% impagliazzo_bogdanov_trevisan_hirahara_atlas) ∧
    (type_of% exists_pBounded_maProofSystem_iff_coNP_in_AM) ∧
    (type_of% pBounded_maProofSystem_implies_ph_collapse_sigma2) ∧
    (type_of% interactive_and_probabilistic_proof_grand_atlas) ∧
    (type_of% cook_krajicek_2007_grand_atlas) :=
  ⟨@bogdanov_trevisan_bb_implies_coNP_poly,
   satWord_no_bb_worst_to_avg_unless_ph_collapse,
   satWord_no_bb_worst_to_avg_under_ph_noncollapse,
   hirahara_evades_bogdanov_trevisan_non_blackbox,
   impagliazzo_bogdanov_trevisan_hirahara_atlas,
   exists_pBounded_maProofSystem_iff_coNP_in_AM,
   pBounded_maProofSystem_implies_ph_collapse_sigma2,
   interactive_and_probabilistic_proof_grand_atlas,
   cook_krajicek_2007_grand_atlas⟩

/-! ## Section 4: Grand Random-Self-Reducibility Synthesis -/

/-- **Grand Random-Self-Reducibility & Feigenbaum–Fortnow (1993) Atlas:**
Combines constructive non-adaptive random-self-reduction witnesses (Tier 1), the full
Feigenbaum–Fortnow protocol, `Σ₃ᵖ` / `Σ₂ᵖ` PH collapse, and contrapositive barriers (Tier 2),
and the meta-complexity / proof-complexity / bounded-arithmetic synthesis (Tier 3). -/
theorem random_self_reducibility_grand_atlas :
    (type_of% rsr_algebraic_and_structural_witness_atlas) ∧
    (type_of% feigenbaum_fortnow_ph_collapse_and_barrier_atlas) ∧
    (type_of% rsr_adjacent_meta_and_proof_complexity_atlas) :=
  ⟨rsr_algebraic_and_structural_witness_atlas,
   feigenbaum_fortnow_ph_collapse_and_barrier_atlas,
   rsr_adjacent_meta_and_proof_complexity_atlas⟩

end PNP.RandomSelfReducibilityAtlas
