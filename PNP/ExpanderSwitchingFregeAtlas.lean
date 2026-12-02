/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.PRSTPolylogFregeTseitinLB
import PNP.GridTseitinAC0FregeAtlas
import PNP.ConstantDepthProofHierarchyAtlas
import PNP.SmallRestrictionSwitchingAtlas
import PNP.GrigorievTseitinAlgebraicAtlas

/-!
# Atlas: Edge Restrictions, Switching, and Frege Lower Bounds for Tseitin on Expanders

This module collects the results of `PNP.ExpanderRestrictionAndTseitinCore`,
`PNP.PRSTExpanderSwitchingLemmaCore` and `PNP.PRSTPolylogFregeTseitinLB`, which are organized
around the expander switching lemma paper of Pitassi, Rossman, Servedio and Tan (*STOC 2016*,
`doi:10.1145/2897518.2897637`), and places them next to the published atlases for grid Tseitin
formulas, the constant-depth proof hierarchy, small-restriction switching, and algebraic Tseitin
lower bounds.

## The five pillars of `expander_switching_frege_prst16_grand_atlas`

1. **Restrictions of Tseitin formulas** (`restriction_pillar`): a restricted Tseitin formula is the
   Tseitin formula of the free subgraph with updated charges; the total charge is preserved; cut
   expansion drops by at most the number of fixed edges; shallow decision trees cannot solve the
   Tseitin search problem on expanders.
2. **The switching lemma for random edge restrictions** (`switching_pillar`): the canonical
   decision tree as a walk, Razborov's decoding, the counting bound
   `|bad| · (n - ℓ + 1) ^ s ≤ |R_ℓ| · (8 w ℓ) ^ s`, its `p`-form, and the union bound for families.
3. **The lower bound on explicit expanders** (`lower_bound_pillar`): `prstExpander m` is a
   connected degree-`25` cut expander; depth-`d` Frege refutations of its Tseitin formula, for every
   charge of odd total, need size `2 ^ natRoot (5 ^ (max d 2 + 5)) m / 15361`; at depth
   `Θ(log log n)` they still need size `2 ^ (2 ^ Ω(√log n))`; `AC⁰[2]`-Frege refutes the same
   formulas in polynomial size.
4. **Published bridges** (`published_bridges_pillar`): Ben-Sasson's bounded-depth Frege lower
   bound, the torus lower bound, and the grand atlases for grid Tseitin, the constant-depth proof
   hierarchy, small-restriction switching, and algebraic Tseitin lower bounds.
5. **Depth scaling, honestly compared** (`depth_scaling_pillar`): the proved bound is trivial once
   `2 ^ (5 ^ (max d 2 + 5)) > m`, i.e. beyond depth about `log₅ log₂ m`.

## How the result compares with PRST

PRST prove that Tseitin formulas on every bounded-degree expander with `n` vertices need size
`2 ^ (n ^ Ω(1 / d))` in depth-`d` Frege, which is super-polynomial up to depth `Θ(√log n)`.  The
mechanized result is weaker in three ways:

- it covers one explicit expander family, `prstExpander m`, not every expander;
- its exponent is `1 / (2 · 5 ^ (d + 5))` instead of `Ω(1 / d)`, so it is super-polynomial only up
  to depth `Θ(log log n)` (`depth_scaling_pillar` shows that the bound really does vanish beyond
  that depth);
- the lower bound goes through Ben-Sasson's embedding of the pigeonhole principle and the PHP
  switching lemma.  The edge-restriction switching lemma of `switching_pillar` is the classical
  one for independent random restrictions, not PRST's expander switching lemma; under it almost
  all edges get fixed, so it does not by itself keep an expander alive across depth reductions.
-/

namespace PNP.ExpanderSwitchingFregeAtlas

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.AC0FregePHPLowerBound PNP.AC0FregeTseitinCore
open PNP.ExpanderRestrictionAndTseitinCore PNP.PRSTExpanderSwitchingLemmaCore
open PNP.PRSTPolylogFregeTseitinLB

/-- **Pillar 1: restrictions of Tseitin formulas.** -/
theorem restriction_pillar :
    (type_of% @tseitin_restrict_eq) ∧
    (type_of% @exists_completion) ∧
    (type_of% @totalCharge_restrictCharge) ∧
    (type_of% @restricted_tseitin_unsat) ∧
    (type_of% @expansion_survives_restriction) ∧
    (type_of% @shallow_tree_consistent_with_tseitin) ∧
    (type_of% @restricted_shallow_tree_lb) :=
  ⟨@tseitin_restrict_eq, @exists_completion, @totalCharge_restrictCharge,
    @restricted_tseitin_unsat, @expansion_survives_restriction,
    @shallow_tree_consistent_with_tseitin, @restricted_shallow_tree_lb⟩

/-- **Pillar 2: the switching lemma for random edge restrictions.** -/
theorem switching_pillar :
    (type_of% @walkValue_correct) ∧
    (type_of% @decode_pathEntries) ∧
    (type_of% @decodeBad_encodeBad) ∧
    (type_of% @card_badSet_le) ∧
    (type_of% @prst_switching_lemma) ∧
    (type_of% @prst_switching_lemma_pw) ∧
    (type_of% @prst_multi_switching_lemma) ∧
    (type_of% @PRSTExpanderSwitchingLemmaCore.expander_survives_restriction) :=
  ⟨@walkValue_correct, @decode_pathEntries, @decodeBad_encodeBad, @card_badSet_le,
    @prst_switching_lemma, @prst_switching_lemma_pw, @prst_multi_switching_lemma,
    @PRSTExpanderSwitchingLemmaCore.expander_survives_restriction⟩

/-- **Pillar 3: the lower bound on the explicit expander family.** -/
theorem lower_bound_pillar :
    (type_of% @prstExpander_connected) ∧
    (type_of% @prstExpander_degree_le) ∧
    (type_of% @prstExpander_cutExpansion) ∧
    (type_of% @prst_ac0_frege_tseitin_lb) ∧
    (type_of% @prst_ac0_frege_tseitin_lb_vertices) ∧
    (type_of% @exists_parity_join) ∧
    (type_of% @prst_ac0_frege_tseitin_lb_anyCharge) ∧
    (type_of% @prst_superconstant_depth_lb) ∧
    (type_of% @prst_ac02_vs_ac0Frege_separation) ∧
    (type_of% @prst_dagRes_width_lb) ∧
    (type_of% @prst_shallow_tree_lb) ∧
    (type_of% @prst_restriction_keeps_hardness) ∧
    (type_of% @prst_expander_edge_switching) :=
  ⟨@prstExpander_connected, @prstExpander_degree_le, @prstExpander_cutExpansion,
    @prst_ac0_frege_tseitin_lb, @prst_ac0_frege_tseitin_lb_vertices, @exists_parity_join,
    @prst_ac0_frege_tseitin_lb_anyCharge, @prst_superconstant_depth_lb,
    @prst_ac02_vs_ac0Frege_separation, @prst_dagRes_width_lb, @prst_shallow_tree_lb,
    @prst_restriction_keeps_hardness, @prst_expander_edge_switching⟩

/-- **Pillar 4: published bridges.** -/
theorem published_bridges_pillar :
    (type_of% @PNP.AC0FregeTseitinSeparations.ac0Frege_tseitin_exponential_lower_bound) ∧
    (type_of% @PNP.HastadGridTseitinLowerBound.grid2DTseitin_ac0Frege_lower_bound) ∧
    (type_of% @PNP.GridTseitinAC0FregeAtlas.gridTseitin_ac0Frege_grand_atlas) ∧
    (type_of%
      @PNP.ConstantDepthProofHierarchyAtlas.krajicek_constant_depth_proof_hierarchy_atlas) ∧
    (type_of% @PNP.SmallRestrictionSwitchingAtlas.small_restriction_switching_grand_atlas) ∧
    (type_of% @PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas) :=
  ⟨@PNP.AC0FregeTseitinSeparations.ac0Frege_tseitin_exponential_lower_bound,
    @PNP.HastadGridTseitinLowerBound.grid2DTseitin_ac0Frege_lower_bound,
    @PNP.GridTseitinAC0FregeAtlas.gridTseitin_ac0Frege_grand_atlas,
    @PNP.ConstantDepthProofHierarchyAtlas.krajicek_constant_depth_proof_hierarchy_atlas,
    @PNP.SmallRestrictionSwitchingAtlas.small_restriction_switching_grand_atlas,
    @PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas⟩

/-- **The proved bound vanishes beyond depth `log₅ log₂ m`.**  If `m < 2 ^ E`, then
`natRoot E m ≤ 1`, so the bound `2 ^ natRoot E m` of `prst_ac0_frege_tseitin_lb` is at most `2`.
With `E = 5 ^ (max d 2 + 5)` this happens as soon as `5 ^ (d + 5) > log₂ m`, far below PRST's
depth `Θ(√log n)`. -/
theorem prst_bound_degenerates (E m : Nat) (hE : 1 ≤ E) (hm : m < 2 ^ E) : natRoot E m ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ natRoot E m := by omega
  have h3 : 2 ^ E ≤ natRoot E m ^ E := Nat.pow_le_pow_left h2 E
  have h4 := natRoot_pow_le E m hE
  omega

/-- **Pillar 5: depth scaling of the proved bound.**  At depth `d` the bound
`2 ^ natRoot (5 ^ (max d 2 + 5)) m` becomes trivial (at most `2`) as soon as
`m < 2 ^ (5 ^ (max d 2 + 5))`; and the instance of `prst_superconstant_depth_lb` at depth `d` has
at most `2 ^ (4 E ^ 2 + 2)` vertices for `E = 5 ^ (max d 2 + 5)`. -/
theorem depth_scaling_pillar :
    (∀ d m : Nat, m < 2 ^ (5 ^ (max d 2 + 5)) → 2 ^ natRoot (5 ^ (max d 2 + 5)) m ≤ 2) ∧
    (type_of% @prst_superconstant_depth_lb) := by
  refine ⟨fun d m hm => ?_, @prst_superconstant_depth_lb⟩
  have hE : 1 ≤ 5 ^ (max d 2 + 5) := Nat.one_le_pow _ _ (by omega)
  have h := prst_bound_degenerates _ m hE hm
  calc 2 ^ natRoot (5 ^ (max d 2 + 5)) m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) h
    _ = 2 := rfl

/-- **Grand atlas (`expander_switching_frege_prst16_grand_atlas`):** the conjunction of the five
pillars. -/
theorem expander_switching_frege_prst16_grand_atlas :
    (type_of% @restriction_pillar) ∧
    (type_of% @switching_pillar) ∧
    (type_of% @lower_bound_pillar) ∧
    (type_of% @published_bridges_pillar) ∧
    (type_of% @depth_scaling_pillar) :=
  ⟨restriction_pillar, switching_pillar, lower_bound_pillar, published_bridges_pillar,
    depth_scaling_pillar⟩

end PNP.ExpanderSwitchingFregeAtlas
