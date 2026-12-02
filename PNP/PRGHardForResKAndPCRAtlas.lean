/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovPRGPCRLowerBound
import PNP.PRGProofComplexityABSRWAtlas
import PNP.Res2BottleneckLowerBoundsAtlas
import PNP.SmallRestrictionSwitchingAtlas
import PNP.DualWeakPHPAndPseudoSurjectivityAtlas

/-!
# Atlas: Generator Tautologies Hard for `k`-DNF Resolution and Polynomial Calculus Resolution

This atlas collects the three modules `PNP.RazborovPRGClosureOperatorCore`,
`PNP.RazborovPRGResKLowerBound`, and `PNP.RazborovPRGPCRLowerBound`, which follow the strategy of
Alexander A. Razborov, *Pseudorandom generators hard for `k`-DNF resolution and polynomial calculus
resolution* (Annals of Mathematics 181(2):415–472, 2015), and connects them to the library's
atlases on generator tautologies, `Res(2)`, small-restriction switching, and the dual weak
pigeonhole principle.

| Statement | Source | Status |
| --- | --- | --- |
| closure operator: extensive, monotone, idempotent | `RazborovPRGClosureOperatorCore` | proved |
| closure size `γ * \|cl(J)\| ≤ \|J\|`, subadditivity | `RazborovPRGClosureOperatorCore` | proved |
| peeling extension outside the closure, `q`-immune predicates | `RazborovPRGClosureOperatorCore` | proved |
| closure strategy, Resolution width `≥ (c + q - d) * (r / 2)` | `RazborovPRGResKLowerBound` | proved |
| XOR-encoded tautology unsatisfiable iff `b` is a non-output | `RazborovPRGResKLowerBound` | proved |
| `Res(k)` size `> 2 ^ (√(n / 1208) - 2)`, explicit, fixed `k` | `RazborovPRGResKLowerBound` | proved |
| `PCR_F` degree `> n / C`, size `≥ 2 ^ (n / C)`, `(2 : F) ≠ 0` | `RazborovPRGPCRLowerBound` | proved |
| one formula family hard for Resolution, `Res(k)`, `PCR_F` | `RazborovPRGPCRLowerBound` | proved |
| `Res(k)` bound for the unencoded `tauCNF G f b` | — | not proved |
| stretch `m ≥ 2 ^ (n ^ ε)` generators of the paper | — | not proved |
| strengthened small-restriction switching lemma | — | not proved |
| `PCR_F` bounds for non-linear predicates | — | not proved |

## Scope

The `Res(k)` and `PCR_F` lower bounds concern the XOR-encoded tautologies `liftedTau G f b K`, in
which every seed bit is the XOR of `K + 1` fresh variables; the encoded formula is unsatisfiable
exactly when `b` is not an output of the underlying generator. The explicit base generator is the
degree-`8` expander generator with `m = 2 * n` outputs, so the encoded formula, with
`n * (K + 1)` variables, does not itself stretch. The switching step uses the small-restriction
switching lemma of Segerlind, Buss, and Impagliazzo as formalized in the library; the paper's
encoding, its strengthened switching lemma, its regime of very large stretch, and its corollaries
for circuit lower bound formulas are not formalized here.
-/

namespace PNP.PRGHardForResKAndPCRAtlas

open PNP.FiniteSearch
open PNP.DAGResolutionWidthSize
open PNP.ABSRWGeneratorTautologyCore
open PNP.RazborovPRGClosureOperatorCore
open PNP.RazborovPRGResKLowerBound
open PNP.RazborovPRGPCRLowerBound

/-! ## Section 1: An Explicit Closure Width Bound -/

/-- **Explicit closure width bound.** For `n ≥ 1208` and any `q`-immune predicates with
`7 ≤ q ≤ 8` (for instance `xorPred 8` or the non-linear `xorAndPred 8`), every DAG-like Resolution
refutation of the generator tautology on the explicit degree-`8` expander `explicitNWGenGraph n`
has width at least `n / 604 / 2`. -/
theorem explicit_tauCNF_closure_width_lb (n : Nat) (hn : 1208 ≤ n) (q : Nat) (hq7 : 7 ≤ q)
    (hq8 : q ≤ 8) (f : Fin (2 * n) → (Fin 8 → Bool) → Bool) (himm : ∀ i, IsKImmunePred (f i) q)
    (b : Fin (2 * n) → Bool) (π : DAGResProof (tauCNF (explicitNWGenGraph n (by omega)) f b)) :
    n / 604 / 2 ≤ π.width := by
  have h := tauCNF_width_ge_half (explicitNWGenGraph_isExpander n (by omega)) (by omega)
    (by omega : q ≤ 8) (by omega : 8 < 2 + q) f himm b π
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) h

/-! ## Section 2: Pillars -/

/-- **Pillar 1 (closure operator).** Bridge from list-based expansion, the explicit expander, the
closure axioms (closed, extensive, monotone, idempotent), absorption of fully covered rows,
robustness outside the closure, the size bound and its subadditivity, and the peeling extension. -/
theorem closure_operator_pillar :
    (type_of% @isExpander_of_hasBoundaryExpansion) ∧
    (type_of% @explicitNWGenGraph_isExpander) ∧
    (type_of% @closure_isClosed) ∧
    (type_of% @subset_colClosure) ∧
    (type_of% @colClosure_mono) ∧
    (type_of% @colClosure_idem) ∧
    (type_of% @mem_closure_of_rowNbr_subset) ∧
    (type_of% @exists_robust_row) ∧
    (type_of% @closure_card_le) ∧
    (type_of% @closure_union_card_le) ∧
    (type_of% @closure_extend) ∧
    (type_of% @small_subsystem_sat) :=
  ⟨@isExpander_of_hasBoundaryExpansion, @explicitNWGenGraph_isExpander, @closure_isClosed,
    @subset_colClosure, @colClosure_mono, @colClosure_idem, @mem_closure_of_rowNbr_subset,
    @exists_robust_row, @closure_card_le, @closure_union_card_le, @closure_extend,
    @small_subsystem_sat⟩

/-- **Pillar 2 (width and `Res(k)`).** The closure width bound in general and on the explicit
expander, the semantics of the XOR encoding, and the general and explicit `Res(k)` lower bounds. -/
theorem width_and_resK_pillar :
    (type_of% @tauCNF_width_ge_of_closure) ∧
    (type_of% @tauCNF_width_ge_half) ∧
    (type_of% @explicit_tauCNF_closure_width_lb) ∧
    (type_of% @liftXorCNF_eval) ∧
    (type_of% @liftedTau_unsat_iff) ∧
    (type_of% @liftedTau_resK_lb) ∧
    (type_of% @explicit_liftedTau_resK_exp_lb) :=
  ⟨@tauCNF_width_ge_of_closure, @tauCNF_width_ge_half, @explicit_tauCNF_closure_width_lb,
    @liftXorCNF_eval, @liftedTau_unsat_iff, @liftedTau_resK_lb, @explicit_liftedTau_resK_exp_lb⟩

/-- **Pillar 3 (`PCR_F` and simultaneous hardness).** Projection onto the base formula, the
characteristic-`≠ 2` degree bound, the explicit `PCR_F` and Resolution bounds, simultaneous
hardness, and the scope facts on characteristic `2` and on the number of encoded variables. -/
theorem pcr_and_simultaneous_pillar :
    (type_of% @liftXor_pcr_project) ∧
    (type_of% @liftXor_dagRes_project) ∧
    (type_of% @liftedTau_xor_pc_pcr_deg_lb) ∧
    (type_of% @explicit_liftedTau_xor_pcr_exp_lb) ∧
    (type_of% @explicit_liftedTau_xor_dagRes_exp_lb) ∧
    (type_of% @explicit_liftedTau_simultaneous_hardness) ∧
    (type_of% @base_xor_pc_f2_const_deg) ∧
    (type_of% @liftedTau_vars_exceed_outputs) :=
  ⟨@liftXor_pcr_project, @liftXor_dagRes_project, @liftedTau_xor_pc_pcr_deg_lb,
    @explicit_liftedTau_xor_pcr_exp_lb, @explicit_liftedTau_xor_dagRes_exp_lb,
    @explicit_liftedTau_simultaneous_hardness, @base_xor_pc_f2_const_deg,
    @liftedTau_vars_exceed_outputs⟩

/-- **Pillar 4 (library bridges).** The atlases on generator tautologies in Resolution and
Polynomial Calculus, on `Res(2)` lower bounds, on small-restriction switching for `Res(k)`, and on
the dual weak pigeonhole principle and pseudo-surjective generators. -/
theorem library_bridges_pillar :
    (type_of% @PNP.PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas) ∧
    (type_of% @PNP.Res2BottleneckLowerBoundsAtlas.res2_bottleneck_lower_bounds_grand_atlas) ∧
    (type_of% @PNP.SmallRestrictionSwitchingAtlas.small_restriction_switching_grand_atlas) ∧
    (type_of%
      @PNP.DualWeakPHPAndPseudoSurjectivityAtlas.dual_weak_php_pseudo_surjectivity_grand_atlas) :=
  ⟨PNP.PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas,
    PNP.Res2BottleneckLowerBoundsAtlas.res2_bottleneck_lower_bounds_grand_atlas,
    PNP.SmallRestrictionSwitchingAtlas.small_restriction_switching_grand_atlas,
    PNP.DualWeakPHPAndPseudoSurjectivityAtlas.dual_weak_php_pseudo_surjectivity_grand_atlas⟩

/-- **Grand atlas.** The closure operator, the width and `Res(k)` lower bounds, the `PCR_F` and
simultaneous-hardness results, and the library bridges. -/
theorem prg_hard_for_resK_and_pcr_grand_atlas :
    (type_of% @closure_operator_pillar) ∧
    (type_of% @width_and_resK_pillar) ∧
    (type_of% @pcr_and_simultaneous_pillar) ∧
    (type_of% @library_bridges_pillar) :=
  ⟨closure_operator_pillar, width_and_resK_pillar, pcr_and_simultaneous_pillar,
    library_bridges_pillar⟩

end PNP.PRGHardForResKAndPCRAtlas
