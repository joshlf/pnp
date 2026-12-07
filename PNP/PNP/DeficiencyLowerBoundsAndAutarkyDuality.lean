/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeficiencyMUAndTreeResUB
import PNP.ChvatalSzemerediRandomResLB

/-!
# Lean-Kernel Proof-Size Duality & Linear-Deficiency Exponential Resolution Lower Bounds

Combines the autarky theory of `PNP.AutarkyAndLeanKernelCore`, the splitting results of
`PNP.DeficiencyMUAndTreeResUB`, and the Chvátal–Szemerédi / Ben-Sasson–Wigderson random
`k`-CNF lower bounds of `PNP.ChvatalSzemerediRandomResLB`. Background:
Kullmann (2003), *Discrete Applied Mathematics* 130(2):209–249,
`doi:10.1016/S0166-218X(02)00406-7`; Aharoni and Linial (1986), *Journal of Combinatorial Theory,
Series A* 43(2):196–204, `doi:10.1016/0097-3165(86)90060-9`; Szeider (2004), *Journal of Computer
and System Sciences* 69(4):656–674, `doi:10.1016/j.jcss.2004.04.009`.

1. **Sub-Formula Monotonicity (`Section 1`):** refutations of a sub-formula `G ⊆ F` are
   refutations of `F` with identical size and width (`treeResProof_of_subset`,
   `dagResProof_of_subset`).
2. **Exact Lean-Kernel Proof-Size Duality (`Section 2`):** for every bound `s`, `F` has a
   tree-resolution (resp. DAG-resolution) refutation of size `≤ s` iff its lean kernel does
   (`treeRes_size_iff_leanKernel`, `dagRes_size_iff_leanKernel`, `dagRes_width_iff_leanKernel`).
   Removing the autarky part never helps or hurts resolution.
3. **Deficiency versus Formula Size (`Section 3`):** `maxDeficiency F ≤ |F|` and its consequence
   `maxDeficiency_div_le` for `m = Δ · n`-clause formulas.
4. **Linear-Deficiency `2 ^ Ω(δ*)` Lower Bounds (`Section 4`):** every formula in the
   high-probability good event of random `k`-CNFs at density `Δ ≥ 2 ^ k · ln 2` requires
   DAG-resolution size `≥ 2 ^ ((δ*(F) / Δ) / C_sz)` and tree-resolution size
   `≥ 2 ^ ((δ*(F) / Δ) / C_w)` (`random_kcnf_deficiency_exp_lb`), and such formulas exist for all
   large `n` (`exists_random_kcnf_deficiency_exp_lb`). Since `δ*(F) ≤ Δ · n`, this is exponential in
   the maximum deficiency for fixed `(k, Δ)`.
5. **Deficiency Regime Summary (`Section 5`):** `deficiency_regime_summary` packages
   `δ* = 0 ⇒ SAT`, `MU ⇒ δ = δ* ≥ 1`, the `2 ^ (|F| - δ + 1)` tree-resolution upper bound for `MU`
   formulas, and the `2 ^ Ω(δ*)` lower bound at linear deficiency.

**Scope note.** The fixed-parameter `2 ^ O(k) · poly(n)` tree-resolution upper bound for
bounded maximum deficiency is not proved here (see `PNP.DeficiencyMUAndTreeResUB`, `Section 5`),
so the lower bound above is not claimed to match an upper bound in the exponent.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DeficiencyLowerBoundsAndAutarkyDuality

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.AutarkyAndLeanKernelCore
open PNP.DeficiencyMUAndTreeResUB
open PNP.HrubesPudlakRandomCNFCPLB (KCNF KCNF.toCNF KCNF.toCNF_length card_kCNF)
open PNP.RandomKCNFExpansionConcentrationCore (goodRandomKCNFs goodRandomKCNFBadConst)
open PNP.ChvatalSzemerediRandomResLB

/-! ## Section 1: Sub-Formula Monotonicity -/

/-- Tree-resolution validity is monotone under enlarging the clause set. -/
theorem treeRes_isValid_mono {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F) :
    ∀ t : TreeResTree n, t.isValid G = true → t.isValid F = true
  | .leaf c, h => decide_eq_true (hsub c (of_decide_eq_true h))
  | .resolve v c l r, h => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨⟨⟨hl, hr⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
      exact ⟨⟨⟨⟨⟨treeRes_isValid_mono hsub l hl, treeRes_isValid_mono hsub r hr⟩, h1⟩, h2⟩, h3⟩, h4⟩

/-- A tree-resolution refutation of a sub-formula is a refutation of the whole formula. -/
def treeResProof_of_subset {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F)
    (p : TreeResProof G) : TreeResProof F :=
  ⟨p.tree, treeRes_isValid_mono hsub p.tree p.valid, p.root_nil⟩

private theorem dagStep_isValid_mono {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F)
    (prev : List (Clause n)) (s : DAGResStep n) (h : s.isValid G prev = true) :
    s.isValid F prev = true := by
  cases s with
  | axiomClause c => exact decide_eq_true (hsub c (of_decide_eq_true h))
  | weaken _ _ => exact h
  | resolve _ _ _ _ => exact h

/-- DAG-resolution step-sequence validity is monotone under enlarging the clause set. -/
theorem dagStepsValid_mono {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F) :
    ∀ (prev : List (Clause n)) (steps : List (DAGResStep n)),
      dagStepsValid G prev steps = true → dagStepsValid F prev steps = true
  | _, [], _ => rfl
  | prev, s :: ss, h => by
      simp only [dagStepsValid, Bool.and_eq_true] at h ⊢
      exact ⟨dagStep_isValid_mono hsub prev s h.1, dagStepsValid_mono hsub _ ss h.2⟩

/-- A DAG-resolution refutation of a sub-formula is a refutation of the whole formula. -/
def dagResProof_of_subset {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F)
    (π : DAGResProof G) : DAGResProof F :=
  ⟨π.steps, dagStepsValid_mono hsub [] π.steps π.valid, π.nonempty, π.last_nil⟩

/-- `dagResProof_of_subset` preserves size. -/
theorem dagResProof_of_subset_size {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F)
    (π : DAGResProof G) : (dagResProof_of_subset hsub π).size = π.size := rfl

/-- `dagResProof_of_subset` preserves width. -/
theorem dagResProof_of_subset_width {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F)
    (π : DAGResProof G) : (dagResProof_of_subset hsub π).width = π.width := rfl

/-! ## Section 2: Exact Lean-Kernel Proof-Size Duality -/

/-- **Tree-Resolution Lean-Kernel Duality:** `F` has a tree-resolution refutation of size `≤ s`
iff `leanKernel F` does. -/
theorem treeRes_size_iff_leanKernel {n : Nat} (F : CNF n) (s : Nat) :
    (∃ p : TreeResProof F, p.tree.size ≤ s) ↔
      (∃ p : TreeResProof (leanKernel F), p.tree.size ≤ s) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨p', _, hsz⟩ := treeRes_project_to_leanKernel p
    exact ⟨p', le_trans hsz hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨treeResProof_of_subset (leanKernel_subset F) p, hp⟩

/-- **DAG-Resolution Lean-Kernel Size Duality:** `F` has a DAG-resolution refutation of size
`≤ s` iff `leanKernel F` does. -/
theorem dagRes_size_iff_leanKernel {n : Nat} (F : CNF n) (s : Nat) :
    (∃ π : DAGResProof F, π.size ≤ s) ↔ (∃ π : DAGResProof (leanKernel F), π.size ≤ s) := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨π', hsz, _⟩ := dagRes_project_to_leanKernel π
    exact ⟨π', le_trans hsz hπ⟩
  · rintro ⟨π, hπ⟩
    exact ⟨dagResProof_of_subset (leanKernel_subset F) π, hπ⟩

/-- **DAG-Resolution Lean-Kernel Width Duality:** `F` has a DAG-resolution refutation of width
`≤ w` iff `leanKernel F` does. -/
theorem dagRes_width_iff_leanKernel {n : Nat} (F : CNF n) (w : Nat) :
    (∃ π : DAGResProof F, π.width ≤ w) ↔ (∃ π : DAGResProof (leanKernel F), π.width ≤ w) := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨π', _, hw⟩ := dagRes_project_to_leanKernel π
    exact ⟨π', le_trans hw hπ⟩
  · rintro ⟨π, hπ⟩
    exact ⟨dagResProof_of_subset (leanKernel_subset F) π, hπ⟩

/-- Lower bounds transfer to the lean kernel: if every DAG-resolution refutation of `F` has size
`≥ s`, then so does every refutation of `leanKernel F`, and conversely. -/
theorem dagRes_lower_bound_iff_leanKernel {n : Nat} (F : CNF n) (s : Nat) :
    (∀ π : DAGResProof F, s ≤ π.size) ↔ (∀ π : DAGResProof (leanKernel F), s ≤ π.size) := by
  constructor
  · intro h π
    exact h (dagResProof_of_subset (leanKernel_subset F) π)
  · intro h π
    obtain ⟨π', hsz, _⟩ := dagRes_project_to_leanKernel π
    exact le_trans (h π') hsz

/-! ## Section 3: Deficiency versus Formula Size -/

/-- The maximum deficiency is at most the number of clauses (with multiplicity). -/
theorem maxDeficiency_le_length {n : Nat} (F : CNF n) : maxDeficiency F ≤ F.length :=
  le_trans (maxDeficiency_le_card F) (List.toFinset_card_le F)

/-- For a formula with at most `Δ · n` clauses, `maxDeficiency F / Δ ≤ n`. -/
theorem maxDeficiency_div_le {n N Δ : Nat} {F : CNF N} (hlen : F.length ≤ Δ * n) :
    maxDeficiency F / Δ ≤ n := by
  rcases Nat.eq_zero_or_pos Δ with h0 | hpos
  · subst h0
    simp
  · calc maxDeficiency F / Δ ≤ (Δ * n) / Δ :=
          Nat.div_le_div_right (le_trans (maxDeficiency_le_length F) hlen)
      _ = n := Nat.mul_div_cancel_left n hpos

/-! ## Section 4: Linear-Deficiency `2 ^ Ω(δ*)` Lower Bounds -/

/-- **Linear-Deficiency Exponential Resolution Lower Bound:** for every constant `k ≥ 3`,
density `Δ` with `2 ^ k · ln 2 ≤ Δ`, and `n ≥ randomKCNFDAGThreshold k Δ`, every formula `F` in the
good random event is unsatisfiable, has `1 ≤ δ*(F) ≤ Δ · n`, requires DAG-resolution size
`≥ 2 ^ ((δ*(F) / Δ) / randomKCNFDAGSizeConst k Δ)`, and requires tree-resolution size
`≥ 2 ^ ((δ*(F) / Δ) / randomKCNFWidthConst k Δ)`. -/
theorem random_kcnf_deficiency_exp_lb {n k Δ : Nat} (hk : 3 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) (hn : randomKCNFDAGThreshold k Δ ≤ n) :
    ∀ F ∈ goodRandomKCNFs n k Δ,
      F.toCNF.Unsatisfiable ∧
      1 ≤ maxDeficiency F.toCNF ∧ maxDeficiency F.toCNF ≤ Δ * n ∧
      (∀ π : DAGResProof F.toCNF,
        2 ^ ((maxDeficiency F.toCNF / Δ) / randomKCNFDAGSizeConst k Δ) ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF,
        2 ^ ((maxDeficiency F.toCNF / Δ) / randomKCNFWidthConst k Δ) ≤ t.tree.size) := by
  intro F hF
  obtain ⟨hall, _, _⟩ := chvatal_szemeredi_random_kcnf_dagRes_exp_lb hk hΔ hn
  obtain ⟨hunsat, hdag, htree⟩ := hall F hF
  have hlen : F.toCNF.length ≤ Δ * n := by rw [KCNF.toCNF_length]
  have hdiv := maxDeficiency_div_le hlen
  refine ⟨hunsat, unsat_implies_maxDeficiency_pos hunsat,
    le_trans (maxDeficiency_le_length _) hlen, fun π => ?_, fun t => ?_⟩
  · exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right hdiv)) (hdag π).2
  · exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right hdiv)) (htree t).2

/-- **Existence of Linear-Deficiency Hard Formulas:** for every `k ≥ 3`, density `Δ` above the
threshold, and all `n` exceeding both `randomKCNFDAGThreshold k Δ` and the bad-event constant,
there is an `m = Δ · n`-clause `k`-CNF satisfying the conclusions of
`random_kcnf_deficiency_exp_lb`. -/
theorem exists_random_kcnf_deficiency_exp_lb {n k Δ : Nat} (hk : 3 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) (hn : randomKCNFDAGThreshold k Δ ≤ n)
    (hn' : goodRandomKCNFBadConst k Δ < n) :
    ∃ F : KCNF n k (Δ * n),
      F.toCNF.Unsatisfiable ∧
      1 ≤ maxDeficiency F.toCNF ∧ maxDeficiency F.toCNF ≤ Δ * n ∧
      (∀ π : DAGResProof F.toCNF,
        2 ^ ((maxDeficiency F.toCNF / Δ) / randomKCNFDAGSizeConst k Δ) ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF,
        2 ^ ((maxDeficiency F.toCNF / Δ) / randomKCNFWidthConst k Δ) ≤ t.tree.size) := by
  classical
  obtain ⟨_, _, hbad⟩ := chvatal_szemeredi_random_kcnf_dagRes_exp_lb hk hΔ hn
  have hn1 : 1 ≤ n := by omega
  have htot : 0 < Fintype.card (KCNF n k (Δ * n)) := by
    rw [card_kCNF]
    exact Nat.pow_pos (Nat.pow_pos (by omega))
  have hne : (goodRandomKCNFs n k Δ).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sdiff_empty, Finset.card_univ] at hbad
    rw [Nat.mul_comm] at hbad
    have := Nat.le_of_mul_le_mul_right hbad htot
    omega
  obtain ⟨F, hF⟩ := hne
  exact ⟨F, random_kcnf_deficiency_exp_lb hk hΔ hn F hF⟩

/-! ## Section 5: Deficiency Regime Summary -/

/-- **Deficiency Regime Summary:**
1. maximum deficiency `0` forces satisfiability;
2. minimally unsatisfiable formulas satisfy `1 ≤ δ(F) = δ*(F)`;
3. minimally unsatisfiable formulas have tree-resolution refutations with
   `size + 1 ≤ 2 ^ (|F| - δ(F) + 1)`;
4. splitting a minimally unsatisfiable formula never increases deficiency of the resulting
   minimally unsatisfiable cores;
5. at linear deficiency (random `k`-CNFs above the threshold), resolution requires size
   `2 ^ Ω(δ*)`. -/
theorem deficiency_regime_summary :
    (∀ {n : Nat} (F : CNF n), maxDeficiency F = 0 → Satisfiable F) ∧
    (∀ {n : Nat} (F : CNF n), IsMU F →
      (1 : Int) ≤ deficiency F ∧ (maxDeficiency F : Int) = deficiency F) ∧
    (∀ {n : Nat} (F : CNF n), IsMU F → ∃ p : TreeResProof F,
      p.tree.size + 1 ≤ 2 ^ (F.toFinset.card - (deficiency F).toNat + 1)) ∧
    (∀ {n : Nat} (F G : CNF n) (x : Fin n) (b : Bool), IsMU F →
      (∀ c ∈ G, c ∈ restrictVar F x b) → deficiency G ≤ deficiency F) ∧
    (∀ {n k Δ : Nat}, 3 ≤ k → (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) →
      randomKCNFDAGThreshold k Δ ≤ n → ∀ F ∈ goodRandomKCNFs n k Δ,
        ∀ π : DAGResProof F.toCNF,
          2 ^ ((maxDeficiency F.toCNF / Δ) / randomKCNFDAGSizeConst k Δ) ≤ π.size) := by
  refine ⟨fun F h => maxDeficiency_zero_implies_sat h,
    fun F hmu => ⟨tarsi_aharoni_linial_mu_deficiency_pos hmu,
      maxDeficiency_eq_deficiency_of_isMU hmu⟩,
    fun F hmu => mu_treeRes_size_le_deficiency hmu,
    fun F G x b hmu hsub => mu_core_restrict_deficiency_le hmu x b hsub,
    fun hk hΔ hn F hF π => (random_kcnf_deficiency_exp_lb hk hΔ hn F hF).2.2.2.1 π⟩

end PNP.DeficiencyLowerBoundsAndAutarkyDuality
