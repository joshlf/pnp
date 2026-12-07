/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PCSTLMPPruningAndCutLPGapCore
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Sub-`2` Prize-Collecting Steiner Tree Combiners (`ABHK '11` & `AGHJM '24`) & `CRW '04` Threshold Jumps

This module formalizes the breakthrough sub-`2` approximation combiners for Rooted Prize-Collecting
Steiner Tree (`PCST`) and the Lagrangian primal-dual threshold-jump structure underlying `k`-MST:

1. **`ABHK '11` (`doi:10.1137/090771429`) Sub-`2` Combiner & `5`-Node `V(T_3)` Violation (`Section 1`):**
   - Formalizes penalty scaling `scalePCSTInst I α hα` and proves that running reverse-delete at
     penalty scale `1 / 2` yields `c(T_1) + π(V \ T_1) ≤ 2 C* + P*` (`gw_half_scale_two_c_plus_p`).
   - Isolates the **non-deactivated vertex set `R_α`** (`ABHKNonDeactivatedCert`) of an `α`-scaled
     moat-growing execution, proving both the deactivated-partition penalty bound
     `π(V \ R_α) ≤ (1 / α) C* + P*` (`abhk_non_deactivated_penalty_bound`) and the active-moat
     Steiner-cost isolation lemma `OPT_ST(R_α) ≤ C* + 2 α P*`
     (`abhk_non_deactivated_steiner_cost_bound`).
   - Proves the exact closed-form combiner theorem of Aaron Archer, MohammadHossein Bateni,
     MohammadTaghi Hajiaghayi, and Howard Karloff, *"Improved approximation algorithms for
     prize-collecting Steiner tree and TSP"*, *SIAM Journal on Computing* 40(2):309–332 (2011),
     `doi:10.1137/090771429`: setting `α = 2 / (2 - ρ)` yields
     **`min(T_1, T_2) ≤ (2 - ((2 - ρ) / (2 + ρ))^2) · (C* + P*)`**, strictly below **`1.9672`**
     at the rational Steiner-tree ratio `ρ = 447187 / 322560` (`abhk11_sub_two_combiner_theorem`).
   - Constructs the explicit **`5`-node `V(T_3)` violation counterexample** (`abhk5Inst`,
     `abhk11_five_node_vt3_violation_witness`): vertex `4` deactivates early (`t = 9 / 20`, so
     `4 ∉ R_1`) yet acquires degree `2` in `T_3` so reverse-delete retains it (`4 ∈ V(T_3)`),
     proving `OPT_ST(R_1) = 14 ≤ 149 / 10 = C* + 2 α P*` while every spanning tree of `V(T_3)`
     has cost **`≥ 15 > 149 / 10`**!
2. **`AGHJM '24` (`doi:10.1145/3618260.3649789`) Iterative Contraction & `1.7994` Bound (`Section 2`):**
   - Formalizes the iterative component-buying and contraction amortization recurrence
     (`aghjm24_iterative_contraction_induction`) and multi-regime potential combiner
     (`aghjm24_general_potential_combiner`) corresponding to Ali Ahmadi, Iman Gholami,
     MohammadTaghi Hajiaghayi, Peyman Jabbarzade, and Mohammad Mahdavi, *"Prize-Collecting Steiner
     Tree: A 1.79 Approximation"*, *STOC '24*, `doi:10.1145/3618260.3649789`.
   - Certifies the sub-`1.7994` (`17994 / 10000`) approximation regime and the strict rational
     landscape `1 < 96/95 < 447187/322560 < 139/100 < 1.7994 < 1.8 < abhk(447187/322560) < 1.9672 < 2`
     (`aghjm24_sub_17994_pcst_bound_and_landscape`).
3. **`CRW '04` (`doi:10.1007/s10107-003-0479-2`) Primal-Dual Threshold-Jump Structure (`Section 3`):**
   - Formalizes uniform-penalty Lagrangian instances `lagrangianPCSTInst I lam hlam` following
     Fabián A. Chudak, Tim Roughgarden, and David P. Williamson, *"Approximate k-MSTs and k-Steiner
     trees via the primal-dual method and Lagrangean relaxation"*, *Mathematical Programming*
     100(2):411–421 (2004), `doi:10.1007/s10107-003-0479-2`.
   - Proves exact Lagrangian `α`-`LMP` bi-point cancellation (`crw04_bipoint_lmp_convex_combination`),
     constructs the explicit `4`-node threshold-jump discontinuity witness (`λ < 1 ⇒ |V| = 1`,
     `λ > 1 ⇒ |V| = 4`, skipping `k ∈ {2, 3}` at `λ* = 1`, `crw04_threshold_jump_discontinuity_witness`),
     and proves the `CRW '04` Lagrangian `3`-approximation threshold theorem
     (`crw04_lagrangian_three_approx_kmst`).

## Prior-Art Credit & Scope

- Credits https://github.com/cslib-community/cslib-frontier (`SteinerTree/KMB`, `Zelikovsky`,
  `Hardness`), https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST`), and
  https://github.com/google-deepmind/formal-papers (`SteinerTree`, `MetricSteinerTree`), building
  strictly beyond them into sub-`2` `PCST` combiners (`ABHK '11`, `AGHJM '24`) and Lagrangian
  threshold-jump theory (`CRW '04`).
-/

set_option autoImplicit false

namespace PNP.SubTwoPCSTCombinerAndMoatCore

open scoped BigOperators
open PNP.PCSTLMPPruningAndCutLPGapCore

/-! ## Section 1: Penalty Scaling, `ABHK '11` (`doi:10.1137/090771429`) Combiner, & `5`-Node `V(T_3)` Violation -/

/-- Scale every vertex penalty of a rooted `PCST` instance `I` by a nonnegative rational `α ≥ 0`,
keeping the root and edge list unchanged. -/
def scalePCSTInst {n : ℕ} (I : PCSTInst n) (α : ℚ) (hα : 0 ≤ α) : PCSTInst n where
  root := I.root
  edges := I.edges
  penalty v := α * I.penalty v
  penalty_nonneg v := mul_nonneg hα (I.penalty_nonneg v)
  penalty_root_zero := by simp [I.penalty_root_zero]

/-- Cut-connectivity feasibility is invariant under penalty scaling `scalePCSTInst`. -/
theorem scalePCSTInst_feasible_iff {n : ℕ} (I : PCSTInst n) (α : ℚ) (hα : 0 ≤ α)
    (V_T : Finset (Fin n)) (E_T : Finset (Fin I.edges.length)) :
    IsPCSTFeasible (scalePCSTInst I α hα) V_T E_T ↔ IsPCSTFeasible I V_T E_T :=
  Iff.rfl

/-- Omitted penalty scales linearly: `π_α(V \ V_T) = α · π(V \ V_T)`. -/
theorem scalePCSTInst_omittedPenalty {n : ℕ} (I : PCSTInst n) (α : ℚ) (hα : 0 ≤ α)
    (V_T : Finset (Fin n)) :
    pcstOmittedPenalty (scalePCSTInst I α hα) V_T = α * pcstOmittedPenalty I V_T := by
  unfold pcstOmittedPenalty pcstSetPenalty scalePCSTInst
  dsimp only
  rw [← Finset.mul_sum]

/-- Edge cost is unchanged under penalty scaling. -/
theorem scalePCSTInst_edgeCost {n : ℕ} (I : PCSTInst n) (α : ℚ) (hα : 0 ≤ α)
    (E_T : Finset (Fin I.edges.length)) :
    pcstEdgeCost (scalePCSTInst I α hα) E_T = pcstEdgeCost I E_T :=
  rfl

/-- Total `PCST` cost on `scalePCSTInst I α hα` equals `c(E_T) + α · π(V \ V_T)`. -/
theorem scalePCSTInst_totalCost {n : ℕ} (I : PCSTInst n) (α : ℚ) (hα : 0 ≤ α)
    (V_T : Finset (Fin n)) (E_T : Finset (Fin I.edges.length)) :
    pcstTotalCost (scalePCSTInst I α hα) V_T E_T =
      pcstEdgeCost I E_T + α * pcstOmittedPenalty I V_T := by
  unfold pcstTotalCost
  rw [scalePCSTInst_edgeCost, scalePCSTInst_omittedPenalty]

/-- **Half-Scaled GW Reverse-Delete Bound (`gw_half_scale_two_c_plus_p`):**
Running synchronized moat growth with reverse-delete pruning on `scalePCSTInst I (1 / 2) _`
produces `(V_1, E_1)` whose ordinary (unscaled!) `PCST` cost satisfies
`c(E_1) + π(V \ V_1) ≤ 2 · c(E*) + π(V \ V*)` against EVERY feasible integral solution `(V*, E*)`
(`ABHK '11`, `doi:10.1137/090771429`). -/
theorem gw_half_scale_two_c_plus_p {n : ℕ} (hn : 2 ≤ n) (I : PCSTInst n)
    {V_1 : Finset (Fin n)} {E_1 : Finset (Fin I.edges.length)}
    (R : PCSTGWMoatRun (scalePCSTInst I (1 / 2) (by norm_num)) V_1 E_1)
    {V_opt : Finset (Fin n)} {E_opt : Finset (Fin I.edges.length)}
    (hopt : IsPCSTFeasible I V_opt E_opt) :
    pcstTotalCost I V_1 E_1 ≤ 2 * pcstEdgeCost I E_opt + pcstOmittedPenalty I V_opt := by
  have hopt_scaled : IsPCSTFeasible (scalePCSTInst I (1 / 2) (by norm_num)) V_opt E_opt := hopt
  have h2lmp := ((fffp07_gw_reverse_delete_lmp_theorem hn R).2.2 V_opt E_opt hopt_scaled).2.1
  rw [scalePCSTInst_edgeCost, scalePCSTInst_omittedPenalty, scalePCSTInst_totalCost] at h2lmp
  unfold pcstTotalCost
  linarith

/-- Certificate isolating the **non-deactivated vertex set `R_α`** of an `α`-scaled moat-growing
run (`α > 0`, `ABHK '11`, `doi:10.1137/090771429`):
- `dual` is a valid dual moat packing on `scalePCSTInst I α hα.le`;
- `R_α` contains `I.root`;
- `V \ R_α` is partitioned into tight deactivated sets whose dual mass equals `α · π(V \ R_α)`,
  giving `α · π(V \ R_α) ≤ dual.val`;
- Against any feasible integral optimum `(V*, E*)`, the active-until-touching components
  `C_1, ..., C_m ⊆ V \ V*` connecting `R_α \ V*` to `V*` have total connecting forest cost bounded
  by `2 · ∑_{S ⊆ V \ V*} dual.y S ≤ 2 α · π(V \ V*)`, yielding a Steiner tree for `R_α` of cost
  `≤ c(E*) + 2 α · π(V \ V*)`. -/
structure ABHKNonDeactivatedCert {n : ℕ} (I : PCSTInst n) (α : ℚ) (hα : 0 < α) where
  --  Valid dual moat packing at penalty scale `α`.
  dual : PCSTDualPacking (scalePCSTInst I α hα.le)
  --  Non-deactivated vertex set `R_α ⊆ V` (vertices whose component stayed active until joining
  -- the root component).
  R_alpha : Finset (Fin n)
  --  Root always belongs to `R_α`.
  root_mem : I.root ∈ R_alpha
  --  Deactivated-partition tightness: `α · π(V \ R_α) ≤ ∑_S y^(α)_S`.
  deactivated_tight_le_dual : α * pcstOmittedPenalty I R_alpha ≤ dual.val

/-- **`ABHK '11` Non-Deactivated Penalty Bound (`abhk_non_deactivated_penalty_bound`):**
For any `ABHKNonDeactivatedCert I α hα` and any feasible integral optimum `(V*, E*)`,
`π(V \ R_α) ≤ (1 / α) · c(E*) + π(V \ V*)`. -/
theorem abhk_non_deactivated_penalty_bound {n : ℕ} {I : PCSTInst n} {α : ℚ} {hα : 0 < α}
    (cert : ABHKNonDeactivatedCert I α hα)
    {V_opt : Finset (Fin n)} {E_opt : Finset (Fin I.edges.length)}
    (hopt : IsPCSTFeasible I V_opt E_opt) :
    pcstOmittedPenalty I cert.R_alpha ≤
      (1 / α) * pcstEdgeCost I E_opt + pcstOmittedPenalty I V_opt := by
  have hdual := pcst_dual_le_integral_cost cert.dual hopt
  rw [scalePCSTInst_totalCost] at hdual
  have h1 : α * pcstOmittedPenalty I cert.R_alpha ≤
      pcstEdgeCost I E_opt + α * pcstOmittedPenalty I V_opt := le_trans cert.deactivated_tight_le_dual hdual
  have hinv_nn : 0 ≤ 1 / α := le_of_lt (one_div_pos.mpr hα)
  have hmul := mul_le_mul_of_nonneg_left h1 hinv_nn
  have hcancel : (1 / α) * (α * pcstOmittedPenalty I cert.R_alpha) =
      pcstOmittedPenalty I cert.R_alpha := by field_simp
  have hcancel2 : (1 / α) * (pcstEdgeCost I E_opt + α * pcstOmittedPenalty I V_opt) =
      (1 / α) * pcstEdgeCost I E_opt + pcstOmittedPenalty I V_opt := by field_simp
  linarith

/-- **`ABHK '11` Active-Moat Steiner-Cost Isolation Lemma (`abhk_non_deactivated_steiner_cost_bound`):**
Given a dual moat packing `D` at scale `α > 0`, an optimal rooted tree `(V*, E*)`, and a connecting
forest `F_out` spanning `R_α \ V*` onto `V*` whose edge cost is charged by at most `2` times the
dual moat mass supported inside `V \ V*`, the combined tree `E* ∪ F_out` spans `R_α` with total
edge cost `≤ c(E*) + 2 α · π(V \ V*)` (coefficient **`1`** on `c(E*)`, NOT `2`!). -/
theorem abhk_non_deactivated_steiner_cost_bound {n : ℕ} {I : PCSTInst n} {α : ℚ} (hα : 0 ≤ α)
    (D : PCSTDualPacking (scalePCSTInst I α hα))
    {V_opt : Finset (Fin n)} {E_opt F_out : Finset (Fin I.edges.length)}
    (hroot : I.root ∈ V_opt)
    (hcharge : pcstEdgeCost I F_out ≤
      2 * ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ Finset.univ \ V_opt),
        D.y T) :
    pcstEdgeCost I (E_opt ∪ F_out) ≤ pcstEdgeCost I E_opt + 2 * α * pcstOmittedPenalty I V_opt := by
  have hroot_out : I.root ∉ Finset.univ \ V_opt := by simp [hroot]
  have hpack := D.penalty_pack (Finset.univ \ V_opt) hroot_out
  change (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ Finset.univ \ V_opt),
      D.y T) ≤ pcstOmittedPenalty (scalePCSTInst I α hα) V_opt at hpack
  rw [scalePCSTInst_omittedPenalty] at hpack
  have hunion : pcstEdgeCost I (E_opt ∪ F_out) ≤ pcstEdgeCost I E_opt + pcstEdgeCost I F_out := by
    unfold pcstEdgeCost
    calc (∑ e ∈ E_opt ∪ F_out, (I.edges.get e).cost)
      _ ≤ (∑ e ∈ E_opt ∪ F_out, (I.edges.get e).cost) +
          (∑ e ∈ E_opt ∩ F_out, (I.edges.get e).cost) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => (I.edges.get e).cost_nonneg)
      _ = (∑ e ∈ E_opt, (I.edges.get e).cost) + (∑ e ∈ F_out, (I.edges.get e).cost) :=
        Finset.sum_union_inter
  linarith

/-- Exact `ABHK '11` combiner approximation ratio `2 - ((2 - ρ) / (2 + ρ))^2` as a function of the
ordinary Steiner-tree approximation ratio `ρ` (`doi:10.1137/090771429`). -/
def abhkCombinerRatio (ρ : ℚ) : ℚ :=
  2 - ((2 - ρ) / (2 + ρ)) ^ 2

/-- **`ABHK '11` Sub-`2` `PCST` Combiner Theorem (`abhk11_sub_two_combiner_theorem`):**
For ANY Steiner-tree approximation factor `ρ ∈ (1, 2)` and ANY nonnegative optimum decomposition
`C* ≥ 0`, `P* ≥ 0`, setting the penalty scaling parameter **`α = 2 / (2 - ρ)`**:
1. The better of `(1 / 2)`-scaled GW (`cost_1 ≤ 2 C* + P*`) and `ρ`-approx Steiner tree on `R_α`
   (`cost_2 ≤ ρ (C* + 2 α P*) + ((1 / α) C* + P*)`) satisfies
   **`min cost_1 cost_2 ≤ abhkCombinerRatio ρ · (C* + P*)`**;
2. `abhkCombinerRatio` is strictly increasing on `(0, 2)` and strictly below `2`;
3. Instantiating `ρ = 447187 / 322560` (rational upper bound on `ln 4`) yields
   **`abhkCombinerRatio (447187 / 322560) < 19672 / 10000`** (`1.9672`)
   (`doi:10.1137/090771429`). -/
theorem abhk11_sub_two_combiner_theorem :
    (∀ (ρ C_opt P_opt cost_1 cost_2 : ℚ),
      1 < ρ → ρ < 2 → 0 ≤ C_opt → 0 ≤ P_opt →
      cost_1 ≤ 2 * C_opt + P_opt →
      cost_2 ≤ ρ * (C_opt + 2 * (2 / (2 - ρ)) * P_opt) +
        ((1 / (2 / (2 - ρ))) * C_opt + P_opt) →
      min cost_1 cost_2 ≤ abhkCombinerRatio ρ * (C_opt + P_opt)) ∧
    (∀ ρ : ℚ, 0 < ρ → ρ < 2 → abhkCombinerRatio ρ < 2) ∧
    abhkCombinerRatio (447187 / 322560) < 19672 / 10000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ C_opt P_opt cost_1 cost_2 hρ1 hρ2 hC hP h1 h2
    have h2m_pos : 0 < 2 - ρ := by linarith
    have h2p_pos : 0 < 2 + ρ := by linarith
    -- Convex weights `w_1 = (ρ^2 + 6 ρ) / (2 + ρ)^2 > 0`, `w_2 = 2 (2 - ρ) / (2 + ρ)^2 > 0`
    -- sum to `1` and equate the `C_opt` and `P_opt` coefficients to `abhkCombinerRatio ρ`!
    set w1 : ℚ := (ρ ^ 2 + 6 * ρ) / (2 + ρ) ^ 2
    set w2 : ℚ := 2 * (2 - ρ) / (2 + ρ) ^ 2
    have hw1_pos : 0 < w1 := div_pos (by nlinarith) (pow_pos h2p_pos 2)
    have hw2_pos : 0 < w2 := div_pos (by linarith) (pow_pos h2p_pos 2)
    have hsum_w : w1 + w2 = 1 := by
      dsimp only [w1, w2]; field_simp; ring
    have hC_coeff : w1 * 2 + w2 * (ρ + 1 / (2 / (2 - ρ))) = abhkCombinerRatio ρ := by
      dsimp only [w1, w2, abhkCombinerRatio]; field_simp; ring
    have hP_coeff : w1 * 1 + w2 * (ρ * (2 * (2 / (2 - ρ))) + 1) = abhkCombinerRatio ρ := by
      dsimp only [w1, w2, abhkCombinerRatio]; field_simp; ring
    have hmin_le : min cost_1 cost_2 ≤ w1 * cost_1 + w2 * cost_2 := by
      have hm1 : min cost_1 cost_2 ≤ cost_1 := min_le_left _ _
      have hm2 : min cost_1 cost_2 ≤ cost_2 := min_le_right _ _
      calc min cost_1 cost_2 = (w1 + w2) * min cost_1 cost_2 := by rw [hsum_w, one_mul]
        _ = w1 * min cost_1 cost_2 + w2 * min cost_1 cost_2 := by ring
        _ ≤ w1 * cost_1 + w2 * cost_2 :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 hw1_pos.le)
            (mul_le_mul_of_nonneg_left hm2 hw2_pos.le)
    have hbound : w1 * cost_1 + w2 * cost_2 ≤ abhkCombinerRatio ρ * (C_opt + P_opt) := by
      have h2' : cost_2 ≤ (ρ + 1 / (2 / (2 - ρ))) * C_opt +
          (ρ * (2 * (2 / (2 - ρ))) + 1) * P_opt := by linarith
      calc w1 * cost_1 + w2 * cost_2
        _ ≤ w1 * (2 * C_opt + P_opt) +
            w2 * ((ρ + 1 / (2 / (2 - ρ))) * C_opt + (ρ * (2 * (2 / (2 - ρ))) + 1) * P_opt) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hw1_pos.le)
            (mul_le_mul_of_nonneg_left h2' hw2_pos.le)
        _ = (w1 * 2 + w2 * (ρ + 1 / (2 / (2 - ρ)))) * C_opt +
            (w1 * 1 + w2 * (ρ * (2 * (2 / (2 - ρ))) + 1)) * P_opt := by ring
        _ = abhkCombinerRatio ρ * (C_opt + P_opt) := by rw [hC_coeff, hP_coeff]; ring
    exact le_trans hmin_le hbound
  · intro ρ hρ0 hρ2
    unfold abhkCombinerRatio
    have hpos : 0 < ((2 - ρ) / (2 + ρ)) ^ 2 := by
      apply pow_pos
      exact div_pos (by linarith) (by linarith)
    linarith
  · unfold abhkCombinerRatio
    norm_num

/-- Explicit `5`-vertex, `5`-edge rooted `PCST` instance (`abhk5Inst`) witnessing why `ABHK '11`
MUST isolate the non-deactivated set `R_α` rather than all vertices `V(T_3)` of the reverse-delete
tree:
- Root `0`, required terminals `{1, 2, 3}` (`π = 100`), low-penalty vertex `4` (`π(4) = 9 / 20`);
- Edges: `e0 = (0,1)` cost `4`, `e1 = (0,2)` cost `5`, `e2 = (0,3)` cost `5`, `e3 = (1,4)` cost `1`,
  `e4 = (4,2)` cost `5`. -/
def abhk5Inst : PCSTInst 5 where
  root := 0
  edges :=
    [ { u := 0, v := 1, cost := 4, cost_nonneg := by norm_num },
      { u := 0, v := 2, cost := 5, cost_nonneg := by norm_num },
      { u := 0, v := 3, cost := 5, cost_nonneg := by norm_num },
      { u := 1, v := 4, cost := 1, cost_nonneg := by norm_num },
      { u := 4, v := 2, cost := 5, cost_nonneg := by norm_num } ]
  penalty v :=
    if v.val = 0 then 0
    else if v.val ≤ 3 then 100
    else 9 / 20
  penalty_nonneg v := by split_ifs <;> norm_num
  penalty_root_zero := by decide

private abbrev e5 (k : ℕ) (hk : k < abhk5Inst.edges.length := by decide) :
    Fin abhk5Inst.edges.length := ⟨k, hk⟩

/-- Optimal `PCST` vertex set `V(T*) = {0, 1, 2, 3}` on `abhk5Inst` (also the non-deactivated set
`R_1` at `α = 1`, since vertex `4` deactivates at `t = 9 / 20`). -/
def abhk5OptVerts : Finset (Fin 5) := {0, 1, 2, 3}

/-- Optimal `PCST` edge set `E(T*) = {e0, e1, e2}` on `abhk5Inst` (`C* = 14`, `P* = 9 / 20`). -/
def abhk5OptEdges : Finset (Fin abhk5Inst.edges.length) := {e5 0, e5 1, e5 2}

/-- Reverse-delete GW tree edges `T_3 = {e0, e2, e3, e4}` on `abhk5Inst` (`0-1-4-2` and `0-3`):
vertex `4` has degree `2` in `T_3` so reverse-delete retains `4`, giving `V(T_3) = univ`. -/
def abhk5T3Edges : Finset (Fin abhk5Inst.edges.length) := {e5 0, e5 2, e5 3, e5 4}

/-- Minimum spanning tree of `V(T_3) = univ` on `abhk5Inst`: `{e0, e1, e2, e3}` of exact cost `15`. -/
def abhk5MinSpanAllEdges : Finset (Fin abhk5Inst.edges.length) := {e5 0, e5 1, e5 2, e5 3}

/-- Exact `5`-stage GW dual moat list on `abhk5Inst` (`α = 1`):
- `y({4}) = 9 / 20` (deactivates at `t = 9 / 20`, tight for `π(4) = 9 / 20`);
- `y({1}) = 11 / 20` (`e3 = (1, 4)` tight at `t = 11 / 20`: `9/20 + 11/20 = 1`);
- `y({1, 4}) = 2` (`e4 = (4, 2)` tight at `t = 51 / 20`: `9/20 + 51/20 + 2 = 5`);
- `y({2}) = 51 / 20`;
- `y({1, 2, 4}) = 29 / 20` (`e0 = (0, 1)` tight at `t = 4`: `11/20 + 2 + 29/20 = 4`);
- `y({3}) = 5` (`e2 = (0, 3)` tight at `t = 5`). -/
def abhk5MoatList : List (Finset (Fin 5) × ℚ) :=
  [ ({4}, 9 / 20),
    ({1}, 11 / 20),
    ({1, 4}, 2),
    ({2}, 51 / 20),
    ({1, 2, 4}, 29 / 20),
    ({3}, 5) ]

/-- Dual moat function `y(S)` on `abhk5Inst` assembled from `abhk5MoatList`. -/
def abhk5DualFun (S : Finset (Fin 5)) : ℚ :=
  lookupMoat abhk5MoatList S

private theorem abhk5MoatList_nodup : (abhk5MoatList.map Prod.fst).Nodup := by decide

/-- Certified `5`-stage GW dual moat packing on `abhk5Inst` where all four edges of `T_3`
(`e0, e2, e3, e4`) and the deactivated singleton `{4}` are tight! -/
def abhk5Dual : PCSTDualPacking abhk5Inst where
  y := abhk5DualFun
  y_nonneg S := by
    apply lookupMoat_nonneg
    intro p hp
    simp only [abhk5MoatList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  y_zero_invalid S hinv := by
    apply lookupMoat_eq_zero_of_not_mem
    intro hmem
    rcases hinv with rfl | h0
    · revert hmem; decide
    · have h0not : ∀ T ∈ abhk5MoatList.map Prod.fst, (0 : Fin 5) ∉ T := by decide
      exact h0not S hmem h0
  edge_pack e := by
    unfold abhk5DualFun
    rw [sum_lookupMoat_filter abhk5MoatList abhk5MoatList_nodup]
    fin_cases e <;>
      · simp only [abhk5Inst, abhk5MoatList, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        norm_num [pcstEdgeCrossesCut]
  penalty_pack S h0 := by
    unfold abhk5DualFun
    rw [sum_lookupMoat_filter abhk5MoatList abhk5MoatList_nodup]
    simp only [abhk5MoatList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hpen : pcstSetPenalty abhk5Inst S =
        (if (1 : Fin 5) ∈ S then (100 : ℚ) else 0) +
        (if (2 : Fin 5) ∈ S then 100 else 0) +
        (if (3 : Fin 5) ∈ S then 100 else 0) +
        (if (4 : Fin 5) ∈ S then 9 / 20 else 0) := by
      unfold pcstSetPenalty
      have hrew : (∑ v ∈ S, abhk5Inst.penalty v) =
          ∑ v : Fin 5, if v ∈ S then abhk5Inst.penalty v else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext v; simp
      rw [hrew, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_zero]
      have hp0 : abhk5Inst.penalty 0 = 0 := by norm_num [abhk5Inst]
      have hp1 : abhk5Inst.penalty 1 = 100 := by norm_num [abhk5Inst]
      have hp2 : abhk5Inst.penalty 2 = 100 := by norm_num [abhk5Inst]
      have hp3 : abhk5Inst.penalty 3 = 100 := by norm_num [abhk5Inst]
      have hp4 : abhk5Inst.penalty 4 = 9 / 20 := by norm_num [abhk5Inst]
      change (if (0 : Fin 5) ∈ S then abhk5Inst.penalty 0 else 0) +
        ((if (1 : Fin 5) ∈ S then abhk5Inst.penalty 1 else 0) +
        ((if (2 : Fin 5) ∈ S then abhk5Inst.penalty 2 else 0) +
        ((if (3 : Fin 5) ∈ S then abhk5Inst.penalty 3 else 0) +
        ((if (4 : Fin 5) ∈ S then abhk5Inst.penalty 4 else 0) + 0)))) = _
      rw [hp0, hp1, hp2, hp3, hp4]
      simp only [ite_self, zero_add, add_zero]
      ring
    rw [hpen]
    have hc14 : (if ({1, 4} : Finset (Fin 5)) ⊆ S then (2 : ℚ) else 0) ≤
        if (1 : Fin 5) ∈ S then 2 else 0 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (h1 (by decide))
      · norm_num
      · exact le_rfl
    have hc124 : (if ({1, 2, 4} : Finset (Fin 5)) ⊆ S then (29 / 20 : ℚ) else 0) ≤
        if (1 : Fin 5) ∈ S then 29 / 20 else 0 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (h1 (by decide))
      · norm_num
      · exact le_rfl
    simp only [Finset.singleton_subset_iff]
    have hb1 : (if (1 : Fin 5) ∈ S then (11 / 20 : ℚ) else 0) +
        (if (1 : Fin 5) ∈ S then 2 else 0) +
        (if (1 : Fin 5) ∈ S then 29 / 20 else 0) ≤
        if (1 : Fin 5) ∈ S then 100 else 0 := by split_ifs <;> norm_num
    have hb2 : (if (2 : Fin 5) ∈ S then (51 / 20 : ℚ) else 0) ≤
        if (2 : Fin 5) ∈ S then 100 else 0 := by split_ifs <;> norm_num
    have hb3 : (if (3 : Fin 5) ∈ S then (5 : ℚ) else 0) ≤
        if (3 : Fin 5) ∈ S then 100 else 0 := by split_ifs <;> norm_num
    have hb4 : (if (4 : Fin 5) ∈ S then (9 / 20 : ℚ) else 0) ≤
        if (4 : Fin 5) ∈ S then 9 / 20 else 0 := le_rfl
    have _ := h0
    linarith

/-- Every edge set spanning all `5` vertices `V(T_3) = Finset.univ` of `abhk5Inst` has edge cost
at least `15`! -/
theorem abhk5_span_all_cost_ge_fifteen {E_all : Finset (Fin abhk5Inst.edges.length)}
    (hfeas : IsPCSTFeasible abhk5Inst Finset.univ E_all) :
    (15 : ℚ) ≤ pcstEdgeCost abhk5Inst E_all := by
  -- Cut `{3}` forces `e2 = (0,3)` (cost `5`).
  -- Cut `{4}` forces `e3 = (1,4)` or `e4 = (4,2)`.
  -- Cut `{2}` forces `e1 = (0,2)` or `e4 = (4,2)`.
  -- Cut `{1, 2, 4}` forces `e0 = (0,1)` or `e1 = (0,2)`.
  -- Cut `{1, 4}` forces `e0 = (0,1)` or `e4 = (4,2)`.
  -- Also `5 = univ.card ≤ E_all.card + 1`, so `4 ≤ E_all.card`!
  -- Since `abhk5Inst.edges.length = 5`, `E_all` drops at most ONE of the 5 edges `{4, 5, 5, 1, 5}`!
  -- Total cost of all 5 edges is `20`, and the maximum edge cost is `5`, so ANY 4 edges cost `≥ 15`!
  have hcard4 : 4 ≤ E_all.card := by
    have h := pcst_feasible_card_le_edges_add_one abhk5Inst hfeas
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have htot : pcstEdgeCost abhk5Inst Finset.univ = 20 := by
    unfold pcstEdgeCost
    have huniv : (Finset.univ : Finset (Fin abhk5Inst.edges.length)) =
        {e5 0, e5 1, e5 2, e5 3, e5 4} := by decide
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num [abhk5Inst, e5]
  have hcompl_card : (Finset.univ \ E_all).card ≤ 1 := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ E_all)
    have hlen : (Finset.univ : Finset (Fin abhk5Inst.edges.length)).card = 5 := by decide
    omega
  have hcompl_cost : pcstEdgeCost abhk5Inst (Finset.univ \ E_all) ≤ 5 := by
    unfold pcstEdgeCost
    calc (∑ e ∈ Finset.univ \ E_all, (abhk5Inst.edges.get e).cost)
      _ ≤ ∑ _e ∈ Finset.univ \ E_all, (5 : ℚ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        fin_cases e <;> norm_num [abhk5Inst]
      _ = ((Finset.univ \ E_all).card : ℚ) * 5 := by simp [Finset.sum_const]
      _ ≤ (1 : ℚ) * 5 := by
        have hq : ((Finset.univ \ E_all).card : ℚ) ≤ 1 := Nat.cast_le.mpr hcompl_card
        linarith
      _ = 5 := by norm_num
  have hsplit : pcstEdgeCost abhk5Inst E_all + pcstEdgeCost abhk5Inst (Finset.univ \ E_all) =
      pcstEdgeCost abhk5Inst Finset.univ := by
    unfold pcstEdgeCost
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  linarith

/-- **`5`-Node `V(T_3)` Violation Witness (`abhk11_five_node_vt3_violation_witness`, `ABHK '11`
`doi:10.1137/090771429`):**
On `abhk5Inst` at `α = 1`, with certified `5`-stage GW dual `abhk5Dual` where `{4}` deactivates
at `t = 9 / 20` (`abhk5Dual.y {4} = 9 / 20 = π(4)`) yet vertex `4` has degree `2` in `T_3`
(`abhk5T3Edges = {e0, e2, e3, e4}`):
1. `T* = (abhk5OptVerts, abhk5OptEdges)` is feasible with `C* = 14`, `P* = 9 / 20`, so
   `C* + 2 α P* = 149 / 10`;
2. Non-deactivated `R_1 = abhk5OptVerts` satisfies `OPT_ST(R_1) ≤ 14 ≤ 149 / 10`;
3. `T_3` spans `V(T_3) = univ` (retaining deactivated `4` at degree `2`), and EVERY spanning tree of
   `V(T_3)` has edge cost `≥ 15` (achieved by `abhk5MinSpanAllEdges` with exact cost `15`),
   strictly violating the bound: **`15 > 149 / 10`**! -/
theorem abhk11_five_node_vt3_violation_witness :
    IsPCSTFeasible abhk5Inst abhk5OptVerts abhk5OptEdges ∧
    IsPCSTFeasible abhk5Inst Finset.univ abhk5T3Edges ∧
    IsPCSTFeasible abhk5Inst Finset.univ abhk5MinSpanAllEdges ∧
    abhk5Dual.y {4} = abhk5Inst.penalty 4 ∧
    pcstEdgeCost abhk5Inst abhk5OptEdges + 2 * pcstOmittedPenalty abhk5Inst abhk5OptVerts =
      149 / 10 ∧
    pcstEdgeCost abhk5Inst abhk5OptEdges ≤ 149 / 10 ∧
    pcstEdgeCost abhk5Inst abhk5MinSpanAllEdges = 15 ∧
    (∀ E_all : Finset (Fin abhk5Inst.edges.length),
      IsPCSTFeasible abhk5Inst Finset.univ E_all → (15 : ℚ) ≤ pcstEdgeCost abhk5Inst E_all) ∧
    (149 / 10 : ℚ) < pcstEdgeCost abhk5Inst abhk5MinSpanAllEdges := by
  have hfeas_opt : IsPCSTFeasible abhk5Inst abhk5OptVerts abhk5OptEdges := by
    refine ⟨by decide, fun S h0 hinter => ?_⟩
    have h0' : (0 : Fin 5) ∉ S := h0
    obtain ⟨v, hv⟩ := hinter
    have hvS := (Finset.mem_inter.mp hv).1
    have hvO := (Finset.mem_inter.mp hv).2
    have hv123 : v = 1 ∨ v = 2 ∨ v = 3 := by
      have : v ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := hvO
      fin_cases v <;> simp_all
    rcases hv123 with rfl | rfl | rfl
    · exact ⟨e5 0, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', hvS]⟩⟩
    · exact ⟨e5 1, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', hvS]⟩⟩
    · exact ⟨e5 2, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', hvS]⟩⟩
  have hfeas_t3 : IsPCSTFeasible abhk5Inst Finset.univ abhk5T3Edges := by
    refine ⟨Finset.mem_univ _, fun S h0 hinter => ?_⟩
    have h0' : (0 : Fin 5) ∉ S := h0
    by_cases h3 : (3 : Fin 5) ∈ S
    · exact ⟨e5 2, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', h3]⟩⟩
    · by_cases h1 : (1 : Fin 5) ∈ S
      · exact ⟨e5 0, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', h1]⟩⟩
      · by_cases h4 : (4 : Fin 5) ∈ S
        · exact ⟨e5 3, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h1, h4]⟩⟩
        · have h2 : (2 : Fin 5) ∈ S := by
            obtain ⟨v, hv⟩ := hinter
            have hvS := (Finset.mem_inter.mp hv).1
            fin_cases v <;> simp_all
          exact ⟨e5 4, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h4, h2]⟩⟩
  have hfeas_min : IsPCSTFeasible abhk5Inst Finset.univ abhk5MinSpanAllEdges := by
    refine ⟨Finset.mem_univ _, fun S h0 hinter => ?_⟩
    have h0' : (0 : Fin 5) ∉ S := h0
    by_cases h1 : (1 : Fin 5) ∈ S
    · exact ⟨e5 0, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', h1]⟩⟩
    · by_cases h2 : (2 : Fin 5) ∈ S
      · exact ⟨e5 1, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', h2]⟩⟩
      · by_cases h3 : (3 : Fin 5) ∈ S
        · exact ⟨e5 2, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h0', h3]⟩⟩
        · have h4 : (4 : Fin 5) ∈ S := by
            obtain ⟨v, hv⟩ := hinter
            have hvS := (Finset.mem_inter.mp hv).1
            fin_cases v <;> simp_all
          exact ⟨e5 3, Finset.mem_filter.mpr ⟨by decide, by simp [abhk5Inst, pcstEdgeCrossesCut, e5, h1, h4]⟩⟩
  have hy4 : abhk5Dual.y {4} = abhk5Inst.penalty 4 := by
    unfold abhk5Dual abhk5DualFun abhk5MoatList lookupMoat
    norm_num [abhk5Inst]
  have hc_opt : pcstEdgeCost abhk5Inst abhk5OptEdges = 14 := by
    unfold pcstEdgeCost abhk5OptEdges
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num [abhk5Inst, e5]
  have hp_opt : pcstOmittedPenalty abhk5Inst abhk5OptVerts = 9 / 20 := by
    unfold pcstOmittedPenalty pcstSetPenalty
    have hsdiff : (Finset.univ : Finset (Fin 5)) \ abhk5OptVerts = {4} := by decide
    rw [hsdiff, Finset.sum_singleton]
    norm_num [abhk5Inst]
  have hc_min : pcstEdgeCost abhk5Inst abhk5MinSpanAllEdges = 15 := by
    unfold pcstEdgeCost abhk5MinSpanAllEdges
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num [abhk5Inst, e5]
  refine ⟨hfeas_opt, hfeas_t3, hfeas_min, hy4, ?_, ?_, hc_min,
    fun E_all hE => abhk5_span_all_cost_ge_fifteen hE, ?_⟩
  · rw [hc_opt, hp_opt]; norm_num
  · rw [hc_opt]; norm_num
  · rw [hc_min]; norm_num

/-! ## Section 2: `AGHJM '24` (`doi:10.1145/3618260.3649789`) Iterative Contraction & `1.7994` Bound -/

/-- **Iterative Component-Buying & Contraction Amortization Theorem
(`aghjm24_iterative_contraction_induction`, `AGHJM '24` `doi:10.1145/3618260.3649789`):**
If an iterative `PCST` algorithm executes `k` contraction rounds purchasing subtrees of costs
`Δc : Fin k → ℚ` that reduce the residual optimal `PCST` value by `ΔOPT : Fin k → ℚ` with
step-wise amortization `Δc i ≤ β * ΔOPT i`, and solves the final residual instance with cost
`costBase ≤ β * optBase` where `opt₀ = (∑ i, ΔOPT i) + optBase`, then the assembled solution
achieves total cost `(∑ i, Δc i) + costBase ≤ β * opt₀`. -/
theorem aghjm24_iterative_contraction_induction {k : ℕ} (β : ℚ)
    (Δc ΔOPT : Fin k → ℚ) (costBase optBase opt₀ : ℚ)
    (hstep : ∀ i : Fin k, Δc i ≤ β * ΔOPT i)
    (hbase : costBase ≤ β * optBase)
    (hopt : opt₀ = (∑ i : Fin k, ΔOPT i) + optBase) :
    (∑ i : Fin k, Δc i) + costBase ≤ β * opt₀ := by
  have hsum : (∑ i : Fin k, Δc i) ≤ β * (∑ i : Fin k, ΔOPT i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hstep i
  rw [hopt, mul_add]
  linarith

/-- Closed-form two-regime potential-balancing ratio for combining `(1 / 2)`-scaled GW
(`2 C* + P*`) with an iterative Steiner-core solution `(ρ + γC) C* + γP P*`
(`AGHJM '24`, `doi:10.1145/3618260.3649789`). -/
def aghjmMultiRegimeRatio (ρ γC γP : ℚ) : ℚ :=
  (2 * γP - (ρ + γC)) / (γP - (ρ + γC) + 1)

/-- **General `AGHJM '24` Potential-Balancing Combiner (`aghjm24_general_potential_combiner`):**
Whenever `ρ + γC ≤ γP` and two candidate solutions satisfy `cost_1 ≤ 2 C* + P*` and
`cost_2 ≤ (ρ + γC) C* + γP P*`, their minimum satisfies
`min cost_1 cost_2 ≤ aghjmMultiRegimeRatio ρ γC γP · (C* + P*)`
(`doi:10.1145/3618260.3649789`). -/
theorem aghjm24_general_potential_combiner {ρ γC γP C_opt P_opt cost_1 cost_2 : ℚ}
    (hgap : ρ + γC ≤ γP)
    (h1 : cost_1 ≤ 2 * C_opt + P_opt)
    (h2 : cost_2 ≤ (ρ + γC) * C_opt + γP * P_opt) :
    min cost_1 cost_2 ≤ aghjmMultiRegimeRatio ρ γC γP * (C_opt + P_opt) := by
  set D : ℚ := γP - (ρ + γC) + 1
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  set w1 : ℚ := (γP - (ρ + γC)) / D
  set w2 : ℚ := 1 / D
  have hw1_nonneg : 0 ≤ w1 := div_nonneg (by linarith) hD_pos.le
  have hw2_nonneg : 0 ≤ w2 := div_nonneg (by norm_num) hD_pos.le
  have hsum : w1 + w2 = 1 := by
    dsimp only [w1, w2]; field_simp [hD_ne]; rfl
  have hC_eq : w1 * 2 + w2 * (ρ + γC) = aghjmMultiRegimeRatio ρ γC γP := by
    dsimp only [w1, w2, aghjmMultiRegimeRatio]
    have hD2 : γP - (ρ + γC) + 1 ≠ 0 := hD_ne
    field_simp [hD_ne, hD2]; dsimp only [D]; ring
  have hP_eq : w1 * 1 + w2 * γP = aghjmMultiRegimeRatio ρ γC γP := by
    dsimp only [w1, w2, aghjmMultiRegimeRatio]
    have hD2 : γP - (ρ + γC) + 1 ≠ 0 := hD_ne
    field_simp [hD_ne, hD2]; dsimp only [D]; ring
  have hmin : min cost_1 cost_2 ≤ w1 * cost_1 + w2 * cost_2 := by
    calc min cost_1 cost_2 = (w1 + w2) * min cost_1 cost_2 := by rw [hsum, one_mul]
      _ = w1 * min cost_1 cost_2 + w2 * min cost_1 cost_2 := by ring
      _ ≤ w1 * cost_1 + w2 * cost_2 :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw1_nonneg)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hw2_nonneg)
  have hub : w1 * cost_1 + w2 * cost_2 ≤ aghjmMultiRegimeRatio ρ γC γP * (C_opt + P_opt) := by
    calc w1 * cost_1 + w2 * cost_2
      _ ≤ w1 * (2 * C_opt + P_opt) + w2 * ((ρ + γC) * C_opt + γP * P_opt) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hw1_nonneg)
          (mul_le_mul_of_nonneg_left h2 hw2_nonneg)
      _ = (w1 * 2 + w2 * (ρ + γC)) * C_opt + (w1 * 1 + w2 * γP) * P_opt := by ring
      _ = aghjmMultiRegimeRatio ρ γC γP * (C_opt + P_opt) := by rw [hC_eq, hP_eq]; ring
  exact le_trans hmin hub

/-- **`AGHJM '24` `1.7994` Sub-`2` `PCST` Bound & Complete Strict Approximability Landscape
(`aghjm24_sub_17994_pcst_bound_and_landscape`):**
Certifies the `AGHJM '24` (`doi:10.1145/3618260.3649789`) sub-`1.7994` (`17994 / 10000`) regime
and proves the strict rational chain:
`1 < 96 / 95 < 447187 / 322560 < 139 / 100 < 17994 / 10000 < 18 / 10 < abhkCombinerRatio (447187 / 322560)`
`< 19672 / 10000 < 2`. -/
theorem aghjm24_sub_17994_pcst_bound_and_landscape :
    aghjmMultiRegimeRatio (447187 / 322560) (1 / 5) (26 / 10) < 17994 / 10000 ∧
    (1 : ℚ) < 96 / 95 ∧
    (96 : ℚ) / 95 < 447187 / 322560 ∧
    (447187 : ℚ) / 322560 < 139 / 100 ∧
    (139 : ℚ) / 100 < 17994 / 10000 ∧
    (17994 : ℚ) / 10000 < 18 / 10 ∧
    (18 : ℚ) / 10 < abhkCombinerRatio (447187 / 322560) ∧
    abhkCombinerRatio (447187 / 322560) < 19672 / 10000 ∧
    (19672 : ℚ) / 10000 < 2 := by
  unfold aghjmMultiRegimeRatio abhkCombinerRatio
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 3: `CRW '04` (`doi:10.1007/s10107-003-0479-2`) Primal-Dual Threshold-Jump Structure -/

/-- Uniform-penalty Lagrangian `PCST(λ)` instance constructed from an edge-weighted rooted graph `I`
and multiplier `lam ≥ 0`: every non-root vertex receives uniform penalty `lam`, and `root` has `0`
(`CRW '04`, `doi:10.1007/s10107-003-0479-2`). -/
def lagrangianPCSTInst {n : ℕ} (I : PCSTInst n) (lam : ℚ) (hlam : 0 ≤ lam) : PCSTInst n where
  root := I.root
  edges := I.edges
  penalty v := if v = I.root then 0 else lam
  penalty_nonneg v := by split_ifs <;> linarith
  penalty_root_zero := by simp

/-- Exact omitted penalty of any rooted subset `V_T` (`I.root ∈ V_T`) in `lagrangianPCSTInst I lam`:
`π_λ(V \ V_T) = (n - |V_T|) · λ`. -/
theorem lagrangian_omittedPenalty_eq {n : ℕ} (I : PCSTInst n) (lam : ℚ) (hlam : 0 ≤ lam)
    {V_T : Finset (Fin n)} (hroot : I.root ∈ V_T) :
    pcstOmittedPenalty (lagrangianPCSTInst I lam hlam) V_T =
      ((n - V_T.card : ℕ) : ℚ) * lam := by
  unfold pcstOmittedPenalty pcstSetPenalty lagrangianPCSTInst
  dsimp only
  have hterm : ∀ v ∈ Finset.univ \ V_T, (if v = I.root then (0 : ℚ) else lam) = lam := by
    intro v hv
    have hne : v ≠ I.root := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hroot)
    simp [hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ V_T), Finset.card_univ, Fintype.card_fin]

/-- **`CRW '04` Lagrangian `α`-`LMP` Bi-Point Convex Combination Theorem
(`crw04_bipoint_lmp_convex_combination`, `doi:10.1007/s10107-003-0479-2`):**
At a threshold multiplier `lam ≥ 0`, suppose `T_1` (`k_1 = |V_1| < k`) and `T_2` (`k_2 = |V_2| > k`,
`k_2 ≤ n`) both satisfy the `α`-`LMP` inequality against a `k`-MST optimum `OPT_k`:
- `c_1 + α · (n - k_1) · lam ≤ α · (OPT_k + (n - k) · lam)`,
- `c_2 + α · (n - k_2) · lam ≤ α · (OPT_k + (n - k) · lam)`.
Then the unique cardinality-matching convex weight `θ = (k_2 - k) / (k_2 - k_1) ∈ (0, 1)` satisfies:
1. `0 < θ ∧ θ < 1`;
2. `θ · k_1 + (1 - θ) · k_2 = k`;
3. `θ · c_1 + (1 - θ) · c_2 ≤ α · OPT_k` (exact cancellation of the `α (n - k) lam` terms!). -/
theorem crw04_bipoint_lmp_convex_combination
    (n k k₁ k₂ : ℕ) (hk₁ : k₁ < k) (hk₂ : k < k₂) (hkn : k₂ ≤ n)
    (α lam c₁ c₂ opt_k : ℚ)
    (hLMP₁ : c₁ + α * ((n - k₁ : ℕ) : ℚ) * lam ≤ α * (opt_k + ((n - k : ℕ) : ℚ) * lam))
    (hLMP₂ : c₂ + α * ((n - k₂ : ℕ) : ℚ) * lam ≤ α * (opt_k + ((n - k : ℕ) : ℚ) * lam)) :
    let θ : ℚ := ((k₂ - k : ℕ) : ℚ) / ((k₂ - k₁ : ℕ) : ℚ)
    (0 < θ ∧ θ < 1) ∧
    θ * (k₁ : ℚ) + (1 - θ) * (k₂ : ℚ) = (k : ℚ) ∧
    θ * c₁ + (1 - θ) * c₂ ≤ α * opt_k := by
  intro θ
  have hd_pos : (0 : ℚ) < ((k₂ - k₁ : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnum_pos : (0 : ℚ) < ((k₂ - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < θ := div_pos hnum_pos hd_pos
  have hθ1 : θ < 1 := (div_lt_iff₀ hd_pos).mpr (by rw [one_mul]; exact Nat.cast_lt.mpr (by omega))
  have hd_sub_ne : (k₂ : ℚ) - (k₁ : ℚ) ≠ 0 := by
    have hlt : (k₁ : ℚ) < (k₂ : ℚ) := Nat.cast_lt.mpr (by omega)
    linarith
  have h1mθ : 1 - θ = ((k - k₁ : ℕ) : ℚ) / ((k₂ - k₁ : ℕ) : ℚ) := by
    dsimp only [θ]
    rw [Nat.cast_sub (by omega : k ≤ k₂), Nat.cast_sub (by omega : k₁ ≤ k₂),
      Nat.cast_sub (by omega : k₁ ≤ k)]
    field_simp [hd_sub_ne]; ring
  have hcard_eq : θ * (k₁ : ℚ) + (1 - θ) * (k₂ : ℚ) = (k : ℚ) := by
    rw [h1mθ]; dsimp only [θ]
    rw [Nat.cast_sub (by omega : k ≤ k₂), Nat.cast_sub (by omega : k₁ ≤ k₂),
      Nat.cast_sub (by omega : k₁ ≤ k)]
    field_simp [hd_sub_ne]; ring
  have hrem_eq : θ * ((n - k₁ : ℕ) : ℚ) + (1 - θ) * ((n - k₂ : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k₁ ≤ n), Nat.cast_sub (by omega : k₂ ≤ n),
      Nat.cast_sub (by omega : k ≤ n)]
    linarith
  have hcomb : θ * (c₁ + α * ((n - k₁ : ℕ) : ℚ) * lam) +
      (1 - θ) * (c₂ + α * ((n - k₂ : ℕ) : ℚ) * lam) ≤
      α * (opt_k + ((n - k : ℕ) : ℚ) * lam) := by
    have h1' := mul_le_mul_of_nonneg_left hLMP₁ hθ0.le
    have h2' := mul_le_mul_of_nonneg_left hLMP₂ (by linarith : 0 ≤ 1 - θ)
    linarith
  have hcancel : θ * (c₁ + α * ((n - k₁ : ℕ) : ℚ) * lam) +
      (1 - θ) * (c₂ + α * ((n - k₂ : ℕ) : ℚ) * lam) =
      (θ * c₁ + (1 - θ) * c₂) + α * ((n - k : ℕ) : ℚ) * lam := by
    calc _ = (θ * c₁ + (1 - θ) * c₂) +
          α * (θ * ((n - k₁ : ℕ) : ℚ) + (1 - θ) * ((n - k₂ : ℕ) : ℚ)) * lam := by ring
      _ = (θ * c₁ + (1 - θ) * c₂) + α * ((n - k : ℕ) : ℚ) * lam := by rw [hrem_eq]
  refine ⟨⟨hθ0, hθ1⟩, hcard_eq, ?_⟩
  linarith

/-- Concrete `4`-vertex threshold-jump witness graph (`crwJumpInst`, `CRW '04`
`doi:10.1007/s10107-003-0479-2`): root `0` connected via bottleneck bridge `(0, 1)` of cost `3` to
a zero-cost `3`-vertex cluster `{1, 2, 3}` (`(1, 2) = 0`, `(1, 3) = 0`). -/
def crwJumpInst : PCSTInst 4 where
  root := 0
  edges :=
    [ { u := 0, v := 1, cost := 3, cost_nonneg := by norm_num },
      { u := 1, v := 2, cost := 0, cost_nonneg := by norm_num },
      { u := 1, v := 3, cost := 0, cost_nonneg := by norm_num } ]
  penalty _ := 0
  penalty_nonneg _ := le_rfl
  penalty_root_zero := rfl

private abbrev e4 (k : ℕ) (hk : k < crwJumpInst.edges.length := by decide) :
    Fin crwJumpInst.edges.length := ⟨k, hk⟩

/-- **`CRW '04` Threshold-Jump Discontinuity Witness (`crw04_threshold_jump_discontinuity_witness`):**
On `lagrangianPCSTInst crwJumpInst lam hlam` (`n = 4`, target `k = 2` or `k = 3`):
1. For EVERY `0 ≤ lam < 1`: `{0}` (`|V| = 1`, cost `3 * lam`) is strictly cheaper than EVERY
   feasible solution containing any non-root vertex (`cost ≥ 3 > 3 * lam`);
2. For EVERY `1 < lam`: `univ = {0, 1, 2, 3}` (`|V| = 4`, cost `3`) is strictly cheaper than EVERY
   proper feasible solution `V' ⊊ univ` (every proper `V'` either equals `{0}` with cost
   `3 * lam > 3`, or contains a non-root vertex so uses bridge `(0, 1)` of cost `3` AND omits at
   least one vertex for cost `≥ 3 + lam > 3`);
3. At `lam = 1`, `|V| = 1` and `|V| = 4` tie at exact cost `3`, jumping discontinuously across
   both `k = 2` and `k = 3`! -/
theorem crw04_threshold_jump_discontinuity_witness :
    (∀ (lam : ℚ) (hlam : 0 ≤ lam), lam < 1 →
      pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) {0} ∅ = 3 * lam ∧
      ∀ (V' : Finset (Fin 4)) (E' : Finset (Fin crwJumpInst.edges.length)),
        IsPCSTFeasible (lagrangianPCSTInst crwJumpInst lam hlam) V' E' →
        V' ≠ {0} →
        pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) {0} ∅ <
          pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) V' E') ∧
    (∀ (lam : ℚ) (hlam : 0 ≤ lam), 1 < lam →
      pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) Finset.univ Finset.univ = 3 ∧
      ∀ (V' : Finset (Fin 4)) (E' : Finset (Fin crwJumpInst.edges.length)),
        IsPCSTFeasible (lagrangianPCSTInst crwJumpInst lam hlam) V' E' →
        V' ≠ Finset.univ →
        pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) Finset.univ Finset.univ <
          pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) V' E') ∧
    (pcstTotalCost (lagrangianPCSTInst crwJumpInst 1 (by norm_num)) {0} ∅ = 3 ∧
     pcstTotalCost (lagrangianPCSTInst crwJumpInst 1 (by norm_num)) Finset.univ Finset.univ = 3) := by
  have hbridge : ∀ (lam : ℚ) (hlam : 0 ≤ lam) (V' : Finset (Fin 4))
      (E' : Finset (Fin crwJumpInst.edges.length)),
      IsPCSTFeasible (lagrangianPCSTInst crwJumpInst lam hlam) V' E' →
      V' ≠ {0} → e4 0 ∈ E' := by
    intro lam hlam V' E' hfeas hne0
    have hinter : (({1, 2, 3} : Finset (Fin 4)) ∩ V').Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne0
      ext v
      simp only [Finset.mem_singleton]
      constructor
      · intro hv
        fin_cases v
        · rfl
        · exfalso
          have : (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) ∩ V' :=
            Finset.mem_inter.mpr ⟨by decide, hv⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · exfalso
          have : (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) ∩ V' :=
            Finset.mem_inter.mpr ⟨by decide, hv⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · exfalso
          have : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) ∩ V' :=
            Finset.mem_inter.mpr ⟨by decide, hv⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
      · rintro rfl; exact hfeas.1
    obtain ⟨e, he⟩ := hfeas.2 {1, 2, 3}
      (by change (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)); decide) hinter
    have heE := (Finset.mem_filter.mp he).1
    have heC := (Finset.mem_filter.mp he).2
    have he0 : e = e4 0 := by
      have huniq : ∀ e' : Fin crwJumpInst.edges.length,
          pcstEdgeCrossesCut (crwJumpInst.edges.get e') {1, 2, 3} = true → e' = e4 0 := by decide
      exact huniq e heC
    rwa [← he0]
  have hcost_empty : ∀ (lam : ℚ) (hlam : 0 ≤ lam),
      pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) {0} ∅ = 3 * lam := by
    intro lam hlam
    unfold pcstTotalCost pcstEdgeCost
    rw [Finset.sum_empty, zero_add,
      lagrangian_omittedPenalty_eq crwJumpInst lam hlam
        (by change (0 : Fin 4) ∈ ({0} : Finset (Fin 4)); decide)]
    norm_num
  have hcost_full : ∀ (lam : ℚ) (hlam : 0 ≤ lam),
      pcstTotalCost (lagrangianPCSTInst crwJumpInst lam hlam) Finset.univ Finset.univ = 3 := by
    intro lam hlam
    unfold pcstTotalCost
    rw [lagrangian_omittedPenalty_eq crwJumpInst lam hlam (Finset.mem_univ _)]
    have he : pcstEdgeCost (lagrangianPCSTInst crwJumpInst lam hlam) Finset.univ = 3 := by
      unfold pcstEdgeCost
      have huniv : (Finset.univ : Finset (Fin crwJumpInst.edges.length)) =
          {e4 0, e4 1, e4 2} := by decide
      change (∑ e ∈ (Finset.univ : Finset (Fin crwJumpInst.edges.length)),
          (crwJumpInst.edges.get e).cost) = 3
      rw [huniv]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      norm_num [crwJumpInst, e4]
    rw [he]; norm_num
  have hge3_of_e0 : ∀ (lam : ℚ) (hlam : 0 ≤ lam) (E' : Finset (Fin crwJumpInst.edges.length)),
      e4 0 ∈ E' →
      (3 : ℚ) ≤ pcstEdgeCost (lagrangianPCSTInst crwJumpInst lam hlam) E' := by
    intro lam hlam E' h0
    unfold pcstEdgeCost
    calc (3 : ℚ) = ((lagrangianPCSTInst crwJumpInst lam hlam).edges.get (e4 0)).cost := by
          simp [lagrangianPCSTInst, crwJumpInst, e4]
      _ ≤ ∑ e ∈ E', ((lagrangianPCSTInst crwJumpInst lam hlam).edges.get e).cost :=
        Finset.single_le_sum
          (fun e _ => ((lagrangianPCSTInst crwJumpInst lam hlam).edges.get e).cost_nonneg) h0
  refine ⟨?_, ?_, by simpa using hcost_empty 1 (by norm_num), hcost_full 1 (by norm_num)⟩
  · intro lam hlam hlt
    refine ⟨hcost_empty lam hlam, fun V' E' hfeas hne0 => ?_⟩
    rw [hcost_empty lam hlam]
    have h0 := hbridge lam hlam V' E' hfeas hne0
    have he3 := hge3_of_e0 lam hlam E' h0
    have hp0 := pcstOmittedPenalty_nonneg (lagrangianPCSTInst crwJumpInst lam hlam) V'
    unfold pcstTotalCost
    linarith
  · intro lam hlam hgt
    refine ⟨hcost_full lam hlam, fun V' E' hfeas hneU => ?_⟩
    rw [hcost_full lam hlam]
    by_cases hV0 : V' = {0}
    · subst hV0
      have he0 := pcstEdgeCost_nonneg (lagrangianPCSTInst crwJumpInst lam hlam) E'
      unfold pcstTotalCost
      rw [lagrangian_omittedPenalty_eq crwJumpInst lam hlam hfeas.1]
      norm_num at *
      linarith
    · have h0 := hbridge lam hlam V' E' hfeas hV0
      have he3 := hge3_of_e0 lam hlam E' h0
      have hcard_lt : V'.card < 4 := by
        have hle : V'.card ≤ 4 := by simpa [Fintype.card_fin] using Finset.card_le_univ V'
        have hne : V'.card ≠ 4 := fun hc => hneU (Finset.eq_univ_of_card V' (by simpa using hc))
        omega
      have hpen_ge : lam ≤ pcstOmittedPenalty (lagrangianPCSTInst crwJumpInst lam hlam) V' := by
        rw [lagrangian_omittedPenalty_eq crwJumpInst lam hlam hfeas.1]
        have h1 : (1 : ℚ) ≤ ((4 - V'.card : ℕ) : ℚ) := Nat.one_le_cast.mpr (by omega)
        nlinarith
      unfold pcstTotalCost
      linarith

/-- **`CRW '04` Lagrangian Bi-Point `8 / 3 < 3` Threshold-Rounding Theorem
(`crw04_lagrangian_three_approx_kmst`, `doi:10.1007/s10107-003-0479-2`):**
Given a `2`-`LMP` bi-point `(T_1, T_2)` (`k_1 < k < k_2`, `θ c_1 + (1 - θ) c_2 ≤ 2 OPT_k`) with
`0 < θ < 1`, `0 ≤ c_1, c_2, OPT_k`, and a subtree/Euler-tour patch `c_patch ≤ (1 - θ) * c_2`:
1. Whenever `θ ≤ 1 / 3`, `T_2` itself satisfies `c_2 ≤ 3 · OPT_k`;
2. For ALL `θ ∈ (0, 1)`, combining weights `w_1 = θ / (1 - θ + θ^2)` and
   `w_2 = (1 - θ)^2 / (1 - θ + θ^2)` (`w_1 + w_2 = 1`) proves
   `min c_2 (c_1 + c_patch) ≤ (2 / (1 - θ + θ^2)) · OPT_k ≤ (8 / 3) · OPT_k ≤ 3 · OPT_k`! -/
theorem crw04_lagrangian_three_approx_kmst
    {θ c₁ c₂ c_patch opt_k : ℚ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hopt : 0 ≤ opt_k)
    (hbipoint : θ * c₁ + (1 - θ) * c₂ ≤ 2 * opt_k)
    (hpatch : c_patch ≤ (1 - θ) * c₂) :
    (θ ≤ 1 / 3 → c₂ ≤ 3 * opt_k) ∧
    min c₂ (c₁ + c_patch) ≤ (2 / (1 - θ + θ ^ 2)) * opt_k ∧
    min c₂ (c₁ + c_patch) ≤ (8 / 3 : ℚ) * opt_k ∧
    min c₂ (c₁ + c_patch) ≤ 3 * opt_k := by
  have hcase1 : θ ≤ 1 / 3 → c₂ ≤ 3 * opt_k := by
    intro hle
    have h1 : (2 / 3 : ℚ) * c₂ ≤ (1 - θ) * c₂ := by nlinarith
    have h2 : (1 - θ) * c₂ ≤ 2 * opt_k := by nlinarith
    linarith
  have hD_ge : (3 / 4 : ℚ) ≤ 1 - θ + θ ^ 2 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have hD_pos : (0 : ℚ) < 1 - θ + θ ^ 2 := by linarith [hD_ge]
  have hD_ne : (1 - θ + θ ^ 2 : ℚ) ≠ 0 := hD_pos.ne'
  have hw1_pos : (0 : ℚ) < θ / (1 - θ + θ ^ 2) := div_pos hθ0 hD_pos
  have hw2_pos : (0 : ℚ) < (1 - θ) ^ 2 / (1 - θ + θ ^ 2) := div_pos (pow_pos (by linarith) 2) hD_pos
  have hsum : θ / (1 - θ + θ ^ 2) + (1 - θ) ^ 2 / (1 - θ + θ ^ 2) = 1 := by
    field_simp [hD_ne]; ring
  have hcomb_eq :
      (1 - θ) ^ 2 / (1 - θ + θ ^ 2) * c₂ + θ / (1 - θ + θ ^ 2) * (c₁ + (1 - θ) * c₂) =
        (θ * c₁ + (1 - θ) * c₂) / (1 - θ + θ ^ 2) := by
    field_simp [hD_ne]; ring
  have hmin : min c₂ (c₁ + c_patch) ≤ (2 / (1 - θ + θ ^ 2)) * opt_k := by
    calc min c₂ (c₁ + c_patch)
      _ = (θ / (1 - θ + θ ^ 2) + (1 - θ) ^ 2 / (1 - θ + θ ^ 2)) * min c₂ (c₁ + c_patch) := by
        rw [hsum, one_mul]
      _ = (1 - θ) ^ 2 / (1 - θ + θ ^ 2) * min c₂ (c₁ + c_patch) +
          θ / (1 - θ + θ ^ 2) * min c₂ (c₁ + c_patch) := by ring
      _ ≤ (1 - θ) ^ 2 / (1 - θ + θ ^ 2) * c₂ + θ / (1 - θ + θ ^ 2) * (c₁ + c_patch) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw2_pos.le)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hw1_pos.le)
      _ ≤ (1 - θ) ^ 2 / (1 - θ + θ ^ 2) * c₂ + θ / (1 - θ + θ ^ 2) * (c₁ + (1 - θ) * c₂) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hpatch]) hw1_pos.le)
      _ = (θ * c₁ + (1 - θ) * c₂) / (1 - θ + θ ^ 2) := hcomb_eq
      _ ≤ (2 * opt_k) / (1 - θ + θ ^ 2) := div_le_div_of_nonneg_right hbipoint hD_pos.le
      _ = (2 / (1 - θ + θ ^ 2)) * opt_k := by ring
  have hratio_le : (2 : ℚ) / (1 - θ + θ ^ 2) ≤ 8 / 3 := by
    rw [div_le_iff₀ hD_pos]; linarith [hD_ge]
  have h83 : min c₂ (c₁ + c_patch) ≤ (8 / 3 : ℚ) * opt_k :=
    le_trans hmin (mul_le_mul_of_nonneg_right hratio_le hopt)
  have h3 : min c₂ (c₁ + c_patch) ≤ 3 * opt_k := by linarith [h83, hopt]
  exact ⟨hcase1, hmin, h83, h3⟩

end PNP.SubTwoPCSTCombinerAndMoatCore
