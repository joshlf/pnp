/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeficiencyLowerBoundsAndAutarkyDuality
import PNP.ParameterizedProofSystemsCore

/-!
# Autarky, Lean-Kernel, & Clause-Variable Deficiency Resolution Atlas

Packages the results of `PNP.AutarkyAndLeanKernelCore`, `PNP.DeficiencyMUAndTreeResUB`, and
`PNP.DeficiencyLowerBoundsAndAutarkyDuality` into a single kernel-checked statement, and bridges
them to the weight-bounded parameterized refutation setting of
`PNP.ParameterizedProofSystemsCore`. References: Kullmann (2003), *Discrete Applied Mathematics*
130(2):209–249, `doi:10.1016/S0166-218X(02)00406-7`; Aharoni and Linial (1986), *Journal of
Combinatorial Theory, Series A* 43(2):196–204, `doi:10.1016/0097-3165(86)90060-9`; Szeider
(2004), *Journal of Computer and System Sciences* 69(4):656–674,
`doi:10.1016/j.jcss.2004.04.009`.

## Contents

1. **Parameterized Bridge (`Section 1`):** unsatisfiable formulas, and in particular lean
   kernels of unsatisfiable formulas, are weight-`k` unsatisfiable for every `k`
   (`leanKernel_weightBoundedUnsat`), and weight-bounded unsatisfiability of `F` transfers to
   its lean kernel when `F` itself is unsatisfiable.
2. **Grand Atlas (`Section 2`):** `kullmann_autarky_deficiency_resolution_grand_atlas` bundles
   the autarky monoid laws, the unique lean-kernel decomposition and its satisfiability
   characterization, Kullmann's resolution-usability theorem, the Tarsi / Aharoni–Linial
   deficiency theorem with `δ = δ*` for `MU` formulas, matched-formula satisfiability, exact
   lean-kernel proof-size duality, non-increase of deficiency under splitting together with the
   counterexample to strict decrease at non-singular variables, the `2 ^ (|F| - δ + 1)`
   tree-resolution upper bound for `MU` formulas, and the `2 ^ Ω(δ*)` lower bound at linear
   deficiency.

**Scope note.** As recorded in `PNP.DeficiencyMUAndTreeResUB`, the fixed-parameter
`2 ^ O(k) · poly(n)` tree-resolution upper bound for bounded deficiency is not part of this
atlas.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AutarkyAndDeficiencyResolutionAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.AutarkyAndLeanKernelCore
open PNP.DeficiencyMUAndTreeResUB
open PNP.DeficiencyLowerBoundsAndAutarkyDuality
open PNP.ParameterizedProofSystemsCore (WeightBoundedUnsat weightBoundedUnsat_of_unsat)
open PNP.RandomKCNFExpansionConcentrationCore (goodRandomKCNFs)
open PNP.ChvatalSzemerediRandomResLB (randomKCNFDAGThreshold randomKCNFDAGSizeConst)

/-! ## Section 1: Parameterized Bridge -/

/-- The lean kernel of an unsatisfiable formula is unsatisfiable. -/
theorem leanKernel_unsat {n : Nat} {F : CNF n} (h : CNF.Unsatisfiable F) :
    CNF.Unsatisfiable (leanKernel F) := by
  rw [unsatisfiable_iff_not_satisfiable] at h ⊢
  exact fun hs => h ((leanKernel_sat_iff F).mpr hs)

/-- **Weight-Bounded Bridge:** the lean kernel of an unsatisfiable formula is weight-`k`
unsatisfiable for every parameter `k`. -/
theorem leanKernel_weightBoundedUnsat {n : Nat} {F : CNF n} (h : CNF.Unsatisfiable F)
    (k : Nat) : WeightBoundedUnsat (leanKernel F) k :=
  weightBoundedUnsat_of_unsat (leanKernel_unsat h) k

/-- Minimally unsatisfiable formulas are their own lean kernels and are weight-`k`
unsatisfiable for every `k`. -/
theorem isMU_leanKernel_eq_and_weightBoundedUnsat {n : Nat} {F : CNF n} (hmu : IsMU F) :
    leanKernel F = F ∧ ∀ k : Nat, WeightBoundedUnsat F k :=
  ⟨(isLean_iff_leanKernel_eq F).mp (isMU_implies_isLean hmu),
   fun k => weightBoundedUnsat_of_unsat hmu.2.1 k⟩

/-! ## Section 2: Grand Atlas -/

/-- **Kullmann–Aharoni–Linial Autarky & Deficiency Resolution Grand Atlas.** -/
theorem kullmann_autarky_deficiency_resolution_grand_atlas :
    -- (1) Autarky monoid laws.
    (∀ {n : Nat} {F : CNF n} (α β γ : Autarky F),
      (Autarky.id F).comp α = α ∧ α.comp (Autarky.id F) = α ∧
      (α.comp β).comp γ = α.comp (β.comp γ)) ∧
    -- (2) Autarkies preserve satisfiability.
    (∀ {n : Nat} {F : CNF n} {φ : PAssign n}, IsAutarky F φ →
      (Satisfiable F ↔ Satisfiable (reduceCNF φ F))) ∧
    -- (3) Lean kernel: lean, largest, and characterizes satisfiability.
    (∀ {n : Nat} (F : CNF n), IsLean (leanKernel F) ∧
      (∀ F' : CNF n, (∀ c ∈ F', c ∈ F) → IsLean F' → ∀ c ∈ F', c ∈ leanKernel F) ∧
      (Satisfiable F ↔ leanKernel F = [])) ∧
    -- (4) Kullmann's resolution-usability characterization.
    (∀ {n : Nat} (F : CNF n) (c : Clause n), c ∈ leanKernel F ↔ IsResUsable F c) ∧
    -- (5) Tarsi / Aharoni–Linial and `δ = δ*` for `MU` formulas.
    (∀ {n : Nat} {F : CNF n}, IsMU F →
      (1 : Int) ≤ deficiency F ∧ (maxDeficiency F : Int) = deficiency F) ∧
    -- (6) Zero maximum deficiency forces satisfiability.
    (∀ {n : Nat} {F : CNF n}, maxDeficiency F = 0 → Satisfiable F) ∧
    -- (7) Exact lean-kernel duality for tree-resolution size.
    (∀ {n : Nat} (F : CNF n) (s : Nat),
      (∃ p : TreeResProof F, p.tree.size ≤ s) ↔
        (∃ p : TreeResProof (leanKernel F), p.tree.size ≤ s)) ∧
    -- (8) Exact lean-kernel duality for DAG-resolution size.
    (∀ {n : Nat} (F : CNF n) (s : Nat),
      (∃ π : DAGResProof F, π.size ≤ s) ↔ (∃ π : DAGResProof (leanKernel F), π.size ≤ s)) ∧
    -- (9) Deficiency does not increase under splitting.
    (∀ {n : Nat} {F G : CNF n} (x : Fin n) (b : Bool), IsMU F →
      (∀ c ∈ G, c ∈ restrictVar F x b) → deficiency G ≤ deficiency F) ∧
    -- (10) Strict decrease fails for some non-singular variable.
    (∃ (F G : CNF 3) (x : Fin 3),
      IsMU F ∧ posOcc F x = 2 ∧ negOcc F x = 2 ∧ ¬ IsSingular F x ∧
      G = restrictVar F x false ∧ IsMU G ∧ deficiency F = 1 ∧ deficiency G = 1) ∧
    -- (11) Tree-resolution upper bound for `MU` formulas in terms of deficiency.
    (∀ {n : Nat} {F : CNF n}, IsMU F → ∃ p : TreeResProof F,
      p.tree.size + 1 ≤ 2 ^ (F.toFinset.card - (deficiency F).toNat + 1)) ∧
    -- (12) `2 ^ Ω(δ*)` DAG-resolution lower bound at linear deficiency.
    (∀ {n k Δ : Nat}, 3 ≤ k → (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) →
      randomKCNFDAGThreshold k Δ ≤ n → ∀ F ∈ goodRandomKCNFs n k Δ,
        ∀ π : DAGResProof F.toCNF,
          2 ^ ((maxDeficiency F.toCNF / Δ) / randomKCNFDAGSizeConst k Δ) ≤ π.size) := by
  refine ⟨fun α β γ => ⟨Autarky.id_comp α, Autarky.comp_id α, Autarky.comp_assoc α β γ⟩,
    fun h => autarky_preserves_sat h,
    fun F => ⟨leanKernel_isLean F, fun _ hsub hlean => leanKernel_largest hsub hlean,
      sat_iff_leanKernel_empty F⟩,
    fun F c => kullmann_leanKernel_iff_resUsable F c,
    fun hmu => ⟨tarsi_aharoni_linial_mu_deficiency_pos hmu,
      maxDeficiency_eq_deficiency_of_isMU hmu⟩,
    fun h => maxDeficiency_zero_implies_sat h,
    fun F s => treeRes_size_iff_leanKernel F s,
    fun F s => dagRes_size_iff_leanKernel F s,
    fun x b hmu hsub => mu_core_restrict_deficiency_le hmu x b hsub,
    nonsingular_split_no_strict_deficiency_drop,
    fun hmu => mu_treeRes_size_le_deficiency hmu,
    fun hk hΔ hn F hF π => (random_kcnf_deficiency_exp_lb hk hΔ hn F hF).2.2.2.1 π⟩

end PNP.AutarkyAndDeficiencyResolutionAtlas
