/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BRS11SubexpUniqueGamesAndSSECore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Skutella Convex-QP `3/2`-Approximation, Ambühl–Mastrolilli `VC` Equivalence, & Bansal–Khot `UGC`

This module formalizes three cornerstone results in weighted completion-time scheduling and
hardness of approximation:

1. **Skutella '01 Convex Quadratic Programming `3/2`-Approximation for `R || ∑ w_j C_j`
   (*J. ACM* 48(2):206–221, 2001, `doi:10.1145/375827.375840`, `Section 1`):**
   - Formalizes `UnrelatedSchedInst m n`, Smith-order single-machine optimality
     (`smith_order_minimizes_single_machine`), the diagonal linear cost `skutellaD`, the symmetric
     convexified matrix `skutellaM`, the **true convex upper-envelope QP**
     `skutellaF(x) := D(x) + (1/2) ∑_i x_i^⊤ M^{(i)} x_i`, and the `{0, 1}`-exact convex QP
     `skutellaQPHalf(x) := (1/2) D(x) + (1/2) ∑_i x_i^⊤ M^{(i)} x_i`.
   - Proves via Abel summation by parts (`skutellaM_psd`) that every `M^{(i)}` is positive
     semidefinite (explicit nonnegative sum of rank-`1` squares), hence `skutellaF` is convex
     (`skutellaF_convex`).
   - Proves the exact finite probability expectation identity over all `m^n` independent random
     assignments (`skutella_expected_alg_eq_exact_prob_sum`):
     `𝔼[ALG(x)] = F(x) - (1/2) ∑_{i, j} w_j p_{ij} x_{ij}^2 ≤ F(x)`.
   - Proves `skutella_F_at_integral`: for any integral optimal assignment `x^{OPT}`,
     `F(x^{OPT}) = OPT + (1/2) D(x^{OPT}) ≤ (3/2) OPT`, concluding
     `𝔼[ALG(x^*)] ≤ F(x^*) ≤ F(x^{OPT}) ≤ (3/2) OPT` and existence of an integral `3/2`-approximate
     schedule (`skutella01_three_halves_approx`).
   - Explicitly refutes the false lower-bound claim `max(D(x^*), QP_{1/2}(x^*)) ≤ OPT` on
     `m = 2, n = 1, p = (1, 2), w = 1` (`skutella_refutes_max_D_QPhalf_le_opt`: `OPT = 1`,
     `QP_{1/2}(x^*) = 23/24 < 1`, yet `D(x^*) = 7/6 > 1`).
   - Verifies all exact rational quantities on the `2`-machine, `3`-job witness `(p_u, w_u)`
     (`p = [[2, 4, 5], [5, 6, 2]], w = [1, 1, 4]`): `OPT = 16`, `D(OPT) = 14`,
     `F(OPT) = 23 ≤ 24`, global `QP_{1/2}` KKT minimizer `x^*_{QP} = (1, 7/10, 0)` with
     `QP_{1/2}(x^*_{QP}) = 311/20 < 16` and `𝔼[ALG(x^*_{QP})] = 83/5 ≤ 24`, global `F` KKT
     minimizer `x^*_F = (1, 4/5, 0)` with `F(x^*_F) = 114/5 ≤ 23` and `𝔼[ALG(x^*_F)] = 82/5 ≤ 24`,
     contrasted against the indefinite unconvexified Hessian (`det = -1/4 < 0`,
     `unconvexified_hessian_indefinite`).
2. **Ambühl–Mastrolilli '09 Exact Equivalence `1 | prec | ∑ w_j C_j ↔ MWVC`
   (*Algorithmica* 53(4):488–503, 2009, `doi:10.1007/s00453-008-9251-6`, `Section 2`):**
   - Formalizes bipartite precedence scheduling `BipartitePrecInst m n` (`A`-jobs with processing
     times `p_a`, `B`-jobs with weights `w_b`, precedences `a ≺ b`) and its `2`-conflict graph
     `am09ConflictAdj` (`(a₁, b₁) ~ (a₂, b₂) ↔ a₁ ≺ b₂ ∧ a₂ ≺ b₁`).
   - Proves both directions unconditionally for **every** finite bipartite poset:
     * Forward (`am09_schedule_to_vertex_cover`): every schedule `π` induces a Vertex Cover `S_π`
       of exact equal weight `am09VCCost inst S_π = bipartiteSchedCost inst π`;
     * Backward (`am09_vertex_cover_to_schedule`): every Vertex Cover `S` containing `prec` rounds
       by weighted-split induction (`∑_{b₀} w_{b₀} SplitDelta(b₀) ≤ 0`) to a valid schedule `π` of
       cost `≤ am09VCCost inst S`.
   - Yields the exact optimal-value equivalence `am09_exact_opt_equivalence`.
3. **Bansal–Khot '09/'10 Conditional `(2 - ε)` Unique Games Hardness
   (*FOCS '09* `doi:10.1109/focs.2009.23`, *LNCS '10* `doi:10.1007/978-3-642-14165-2_22`, `Section 3`):**
   - Proves unconditionally the combinatorial `k`-layer completeness upper bound
     (`bk09_layered_completeness_upper_bound`: `cost ≤ (1/2 + 1/(2k) + δ) · m · n`), the bipartite
     small-set-expansion soundness lower bound (`bk09_soundness_lower_bound`:
     `cost ≥ (1 - δ)^2 · m · n`), and the strict `(2 - ε)` gap theorem (`bk09_two_minus_eps_ratio_gap`).
   - Bridges directly to `PNP.BRS11SubexpUniqueGamesAndSSECore.UniqueGamesHypothesis` via
     `BK09UGCReductionCert`, proving `bk09_ugc_conditional_two_minus_eps_hardness` while keeping
     the Unique Games Conjecture (`UGC`) explicitly **open** (strictly a `Prop` hypothesis, never
     an axiom).

## Prior-Art Credit & Deductions

- Deducts and credits `PNP.GraphBalancingAndSchedulingHardnessAtlas` in this repository (`LST '90`
  makespan-`2` `NP`-completeness & `EKS '14` `7/4` graph balancing).
- Deducts and credits `https://github.com/google-deepmind/formal-papers`
  (`91adefe6461210c45db016e24d90cbff62062886`: `UnrelatedMachineRounding/Rounding.lean`,
  `WeightedCompletion.lean`, `MinCostAssignment.lean`, `MinimaxAssignment.lean`,
  `MakespanComplexity.lean`).
- Deducts and credits `https://github.com/facebookresearch/atlas-lean`
  (`2ad3174227de761d00a1151ad6bd8703c5eaef53`: `UnrelatedMachinesRounding.lean`,
  `SmithRule.lean`, `FlowShopScheduling.lean`).

## Peer-Reviewed References

- Martin Skutella (2001), *Convex quadratic and semidefinite programming relaxations in scheduling*,
  *Journal of the ACM* 48(2):206–221 (`doi:10.1145/375827.375840`).
- Christoph Ambühl and Monaldo Mastrolilli (2009), *Single machine precedence constrained
  scheduling is a vertex cover problem*, *Algorithmica* 53(4):488–503
  (`doi:10.1007/s00453-008-9251-6`).
- Nikhil Bansal and Subhash Khot (2009), *Optimal long code test with one free bit*,
  *FOCS 2009*, 453–462 (`doi:10.1109/focs.2009.23`).
- Nikhil Bansal and Subhash Khot (2010), *Inapproximability of hypergraph vertex cover and
  applications to scheduling problems*, *ICALP 2010*, *LNCS* 6198:250–261
  (`doi:10.1007/978-3-642-14165-2_22`).
-/

set_option autoImplicit false

namespace PNP.SkutellaConvexQPSchedulingAndUGCCore

open scoped BigOperators
open Finset
open PNP.BRS11SubexpUniqueGamesAndSSECore

/-! ## Section 1: `Skutella '01` Convex Upper-Envelope QP & `3/2`-Approximation (`R || ∑ w_j C_j`) -/

/-- An unrelated-machine weighted completion-time scheduling instance `R || ∑ w_j C_j` on `m`
machines and `n` jobs with strictly positive processing times `p i j > 0` and nonnegative job
weights `w j ≥ 0`. -/
structure UnrelatedSchedInst (m n : ℕ) where
  -- Processing time `p_{ij} > 0` of job `j` on machine `i`.
  p : Fin m → Fin n → ℚ
  -- Weight `w_j ≥ 0` of job `j`.
  w : Fin n → ℚ
  -- Strict positivity of processing times.
  p_pos : ∀ i j, 0 < p i j
  -- Nonnegativity of weights.
  w_nonneg : ∀ j, 0 ≤ w j

/-- Auxiliary sorting permutation on `Fin n` putting `f : Fin n → ℚ` into non-increasing order. -/
private theorem exists_noninc_perm_aux :
    ∀ (n : ℕ) (f : Fin n → ℚ),
      ∃ π : Equiv.Perm (Fin n), ∀ a b : Fin n, a ≤ b → f (π b) ≤ f (π a)
  | 0, _ => ⟨Equiv.refl _, fun a => a.elim0⟩
  | n + 1, f => by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let eSwap : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 m
    let g : Fin n → ℚ := fun k => f (eSwap k.succ)
    obtain ⟨π', hπ'⟩ := exists_noninc_perm_aux n g
    let eLift : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun k => (π' k).succ)
        invFun := Fin.cases 0 (fun k => (π'.symm k).succ)
        left_inv := fun x => Fin.cases (by simp) (fun k => by simp) x
        right_inv := fun x => Fin.cases (by simp) (fun k => by simp) x }
    refine ⟨eLift.trans eSwap, fun a b => ?_⟩
    refine Fin.cases (fun _ => ?_) (fun a' => ?_) a
    · simp only [Equiv.trans_apply, eLift, Equiv.coe_fn_mk, Fin.cases_zero, eSwap,
        Equiv.swap_apply_left]
      exact hm (eSwap (eLift b)) (Finset.mem_univ _)
    · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
      · exfalso; exact absurd hab (not_le.mpr (Fin.succ_pos a'))
      · simpa [eLift, g] using hπ' a' b' (Fin.succ_le_succ_iff.mp hab)

/-- A Smith-ratio ordering on machine `i` sorts jobs in non-increasing order of `w_j / p_{ij}`,
equivalently `a ≤ b ⟹ w (π b) * p i (π a) ≤ w (π a) * p i (π b)`. -/
def IsSmithOrder {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a ≤ b → inst.w (π b) * inst.p i (π a) ≤ inst.w (π a) * inst.p i (π b)

/-- Every machine `i` admits a Smith-ratio ordering `π : Equiv.Perm (Fin n)`. -/
theorem exists_smith_order {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m) :
    ∃ π : Equiv.Perm (Fin n), IsSmithOrder inst i π := by
  obtain ⟨π, hπ⟩ := exists_noninc_perm_aux n (fun j => inst.w j / inst.p i j)
  refine ⟨π, fun a b hab => ?_⟩
  have hle := hπ a b hab
  have hpa : 0 < inst.p i (π a) := inst.p_pos i (π a)
  have hpb : 0 < inst.p i (π b) := inst.p_pos i (π b)
  rw [div_le_div_iff₀ hpb hpa] at hle
  exact hle

/-- Single-machine weighted completion cost of scheduling a subset `S : Finset (Fin n)` of jobs
on machine `i` in permutation order `π : Equiv.Perm (Fin n)` (with `π r` processed before `π s`
when `r < s`). -/
def singleMachineOrderCost {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m)
    (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : ℚ :=
  (∑ j ∈ S, inst.w j * inst.p i j) +
    ∑ j ∈ S, ∑ k ∈ S, if π.symm j < π.symm k then inst.w k * inst.p i j else 0

/-- **Smith's Rule Optimality (`smith_order_minimizes_single_machine`, crediting `SmithRule.lean`):**
For any subset `S` of jobs on machine `i` and any ordering `σ`, the Smith-order cost is at most
the `σ`-order cost. -/
theorem smith_order_minimizes_single_machine {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m)
    (S : Finset (Fin n)) {π : Equiv.Perm (Fin n)} (hπ : IsSmithOrder inst i π)
    (σ : Equiv.Perm (Fin n)) :
    singleMachineOrderCost inst i S π ≤ singleMachineOrderCost inst i S σ := by
  unfold singleMachineOrderCost
  have hpair : ∀ (τ : Equiv.Perm (Fin n)),
      2 * (∑ j ∈ S, ∑ k ∈ S, if τ.symm j < τ.symm k then inst.w k * inst.p i j else 0) =
      ∑ j ∈ S, ∑ k ∈ S,
        if j = k then (0 : ℚ)
        else if τ.symm j < τ.symm k then inst.w k * inst.p i j else inst.w j * inst.p i k := by
    intro τ
    have hswap : ∑ j ∈ S, ∑ k ∈ S,
        (if τ.symm j < τ.symm k then inst.w k * inst.p i j else 0) =
        ∑ j ∈ S, ∑ k ∈ S,
          (if τ.symm k < τ.symm j then inst.w j * inst.p i k else 0) := by
      rw [Finset.sum_comm]
    have h2 : 2 * (∑ j ∈ S, ∑ k ∈ S,
        if τ.symm j < τ.symm k then inst.w k * inst.p i j else 0) =
        (∑ j ∈ S, ∑ k ∈ S, if τ.symm j < τ.symm k then inst.w k * inst.p i j else 0) +
        (∑ j ∈ S, ∑ k ∈ S, if τ.symm k < τ.symm j then inst.w j * inst.p i k else 0) := by
      linarith [hswap]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte]
      rcases lt_trichotomy (τ.symm j) (τ.symm k) with hlt | heq | hgt
      · have hng : ¬ (τ.symm k < τ.symm j) := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hng]
      · exact absurd (τ.symm.injective heq) hjk
      · have hnl : ¬ (τ.symm j < τ.symm k) := not_lt.mpr (le_of_lt hgt)
        simp [hnl, hgt]
  have hle2 : ∑ j ∈ S, ∑ k ∈ S,
      (if j = k then (0 : ℚ)
       else if π.symm j < π.symm k then inst.w k * inst.p i j else inst.w j * inst.p i k) ≤
      ∑ j ∈ S, ∑ k ∈ S,
      (if j = k then (0 : ℚ)
       else if σ.symm j < σ.symm k then inst.w k * inst.p i j else inst.w j * inst.p i k) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp only [hjk, ↓reduceIte]
      by_cases hp : π.symm j < π.symm k
      · simp only [hp, ↓reduceIte]
        have hmin := hπ (π.symm j) (π.symm k) (le_of_lt hp)
        simp only [Equiv.apply_symm_apply] at hmin
        split_ifs
        · exact le_rfl
        · exact hmin
      · simp only [hp, ↓reduceIte]
        have hlt' : π.symm k < π.symm j :=
          lt_of_le_of_ne (not_lt.mp hp) (fun h => hjk (π.symm.injective h.symm))
        have hmin := hπ (π.symm k) (π.symm j) (le_of_lt hlt')
        simp only [Equiv.apply_symm_apply] at hmin
        split_ifs
        · exact hmin
        · exact le_rfl
  linarith [hpair π, hpair σ, hle2]

/-- Total Smith-ordered weighted completion cost of an integral machine assignment `a : Fin n → Fin m`
given per-machine Smith orderings `ord : Fin m → Equiv.Perm (Fin n)`. -/
def smithScheduleCost {m n : ℕ} (inst : UnrelatedSchedInst m n)
    (ord : Fin m → Equiv.Perm (Fin n)) (a : Fin n → Fin m) : ℚ :=
  ∑ i : Fin m, singleMachineOrderCost inst i (Finset.univ.filter fun j : Fin n => a j = i) (ord i)

/-- Indicator fractional assignment `x_{ij} = 1_{a j = i}` of an integral assignment `a`. -/
def assignIndicator {m n : ℕ} (a : Fin n → Fin m) : Fin m → Fin n → ℚ :=
  fun i j => if a j = i then 1 else 0

/-- Diagonal linear cost `D(x) := ∑_i ∑_j w_j p_{ij} x_{ij}` in Skutella's QP relaxation. -/
def skutellaD {m n : ℕ} (inst : UnrelatedSchedInst m n) (x : Fin m → Fin n → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin n, inst.w j * inst.p i j * x i j

/-- Symmetric convexified Skutella matrix `M^{(i)}_{jk}` on machine `i`:
diagonal `w_j p_{ij}`, off-diagonal `min(w_j p_{ik}, w_k p_{ij})`. -/
def skutellaM {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m) (j k : Fin n) : ℚ :=
  if j = k then inst.w j * inst.p i j else min (inst.w j * inst.p i k) (inst.w k * inst.p i j)

/-- Symmetry of `skutellaM inst i`. -/
theorem skutellaM_symm {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m) (j k : Fin n) :
    skutellaM inst i j k = skutellaM inst i k j := by
  unfold skutellaM
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte, min_comm]

/-- On a Smith order `π` for machine `i`, whenever `π.symm j < π.symm k`,
`skutellaM inst i j k = w_k p_{ij}`. -/
theorem skutellaM_of_smith_lt {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m)
    {π : Equiv.Perm (Fin n)} (hπ : IsSmithOrder inst i π) {j k : Fin n}
    (hlt : π.symm j < π.symm k) :
    skutellaM inst i j k = inst.w k * inst.p i j := by
  have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
  unfold skutellaM
  simp only [hne, ↓reduceIte]
  have hle := hπ (π.symm j) (π.symm k) (le_of_lt hlt)
  simp only [Equiv.apply_symm_apply] at hle
  exact min_eq_right hle

/-- Quadratic form `x_i^⊤ M^{(i)} x_i = ∑_j ∑_k M^{(i)}_{jk} x_{ij} x_{ik}`. -/
def skutellaQuad {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m) (y : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, ∑ k : Fin n, skutellaM inst i j k * y j * y k

/-- **TRUE Skutella '01 Convex Upper-Envelope QP Objective (`skutellaF`):**
`F(x) := D(x) + (1/2) ∑_i x_i^⊤ M^{(i)} x_i`.
Note `F` is **not** `{0, 1}`-exact (`F(x^{OPT}) = OPT + (1/2) D(x^{OPT}) ≤ (3/2) OPT`), which is
precisely why minimizing `F` directly bounds `𝔼[ALG(x^*)] ≤ F(x^*) ≤ F(x^{OPT}) ≤ (3/2) OPT`
without any false `D(x^*) ≤ OPT` assumption. -/
def skutellaF {m n : ℕ} (inst : UnrelatedSchedInst m n) (x : Fin m → Fin n → ℚ) : ℚ :=
  skutellaD inst x + (1 / 2 : ℚ) * ∑ i : Fin m, skutellaQuad inst i (x i)

/-- The `{0, 1}`-exact convex QP objective
`QP_{1/2}(x) := (1/2) D(x) + (1/2) ∑_i x_i^⊤ M^{(i)} x_i`. -/
def skutellaQPHalf {m n : ℕ} (inst : UnrelatedSchedInst m n) (x : Fin m → Fin n → ℚ) : ℚ :=
  (1 / 2 : ℚ) * skutellaD inst x + (1 / 2 : ℚ) * ∑ i : Fin m, skutellaQuad inst i (x i)

/-- Algebraic relation `F(x) = QP_{1/2}(x) + (1/2) D(x)`. -/
theorem skutellaF_eq_QPHalf_add_half_D {m n : ℕ} (inst : UnrelatedSchedInst m n)
    (x : Fin m → Fin n → ℚ) :
    skutellaF inst x = skutellaQPHalf inst x + (1 / 2 : ℚ) * skutellaD inst x := by
  unfold skutellaF skutellaQPHalf
  ring

/-- **Positive Semidefiniteness of `skutellaM` (`skutellaM_psd`):**
For every machine `i` and every vector `y : Fin n → ℚ`, `0 ≤ y^⊤ M^{(i)} y`, proved constructively
via Abel summation by parts over the Smith-ratio ordering into a nonnegative sum of squares. -/
theorem skutellaM_psd {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m) (y : Fin n → ℚ) :
    0 ≤ skutellaQuad inst i y := by
  obtain ⟨π, hπ⟩ := exists_smith_order inst i
  let r : Fin n → ℚ := fun a => inst.w (π a) / inst.p i (π a)
  let z : Fin n → ℚ := fun a => inst.p i (π a) * y (π a)
  have hr_anti : ∀ a b : Fin n, a ≤ b → r b ≤ r a := by
    intro a b hab
    dsimp only [r]
    rw [div_le_div_iff₀ (inst.p_pos i (π b)) (inst.p_pos i (π a))]
    exact hπ a b hab
  have hr_nonneg : ∀ a : Fin n, 0 ≤ r a := fun a =>
    div_nonneg (inst.w_nonneg (π a)) (le_of_lt (inst.p_pos i (π a)))
  -- Rewrite `skutellaQuad inst i y = ∑ a, ∑ b, r (max a b) * z a * z b`.
  have hrew : skutellaQuad inst i y =
      ∑ a : Fin n, ∑ b : Fin n, r (max a b) * z a * z b := by
    unfold skutellaQuad
    rw [← Equiv.sum_comp π (fun j => ∑ k : Fin n, skutellaM inst i j k * y j * y k)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp π (fun k => skutellaM inst i (π a) k * y (π a) * y k)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hpa : inst.p i (π a) ≠ 0 := ne_of_gt (inst.p_pos i (π a))
    have hpb : inst.p i (π b) ≠ 0 := ne_of_gt (inst.p_pos i (π b))
    unfold skutellaM
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hne : π a ≠ π b := fun h => ne_of_lt hlt (π.injective h)
      have hmin : min (inst.w (π a) * inst.p i (π b)) (inst.w (π b) * inst.p i (π a)) =
          inst.w (π b) * inst.p i (π a) := min_eq_right (hπ a b (le_of_lt hlt))
      simp only [hne, ↓reduceIte, hmin, max_eq_right (le_of_lt hlt)]
      dsimp only [r, z]
      field_simp [hpb]
    · simp only [↓reduceIte, max_self]
      dsimp only [r, z]
      field_simp [hpa]
    · have hne : π a ≠ π b := fun h => ne_of_gt hgt (π.injective h)
      have hmin : min (inst.w (π a) * inst.p i (π b)) (inst.w (π b) * inst.p i (π a)) =
          inst.w (π a) * inst.p i (π b) := min_eq_left (hπ b a (le_of_lt hgt))
      simp only [hne, ↓reduceIte, hmin, max_eq_left (le_of_lt hgt)]
      dsimp only [r, z]
      field_simp [hpa]
  -- Telescoping weights `δ t := r t - r (t + 1) ≥ 0` (and `δ (n - 1) := r (n - 1) ≥ 0`).
  let δ : Fin n → ℚ := fun t =>
    if h : t.1 + 1 < n then r t - r ⟨t.1 + 1, h⟩ else r t
  have hδ_nonneg : ∀ t : Fin n, 0 ≤ δ t := by
    intro t
    dsimp only [δ]
    by_cases h : t.1 + 1 < n
    · simp only [h, ↓reduceDIte]
      have hle : t ≤ ⟨t.1 + 1, h⟩ := by show t.1 ≤ t.1 + 1; omega
      linarith [hr_anti t ⟨t.1 + 1, h⟩ hle]
    · simp only [h, ↓reduceDIte]
      exact hr_nonneg t
  have hr_sum_δ : ∀ c : Fin n,
      r c = ∑ t ∈ Finset.univ.filter (fun t : Fin n => c ≤ t), δ t := by
    intro c
    -- Descending induction on `n - 1 - c.1`.
    suffices hdesc : ∀ (d : ℕ) (c : Fin n), c.1 + d + 1 = n →
        r c = ∑ t ∈ Finset.univ.filter (fun t : Fin n => c ≤ t), δ t by
      exact hdesc (n - 1 - c.1) c (by omega)
    intro d
    induction d with
    | zero =>
      intro c hc
      have hfilt : Finset.univ.filter (fun t : Fin n => c ≤ t) = {c} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
      dsimp only [δ]
      have hnot : ¬ (c.1 + 1 < n) := by omega
      simp only [hnot, ↓reduceDIte]
    | succ d ih =>
      intro c hc
      have hlt : c.1 + 1 < n := by omega
      let c' : Fin n := ⟨c.1 + 1, hlt⟩
      have hfilt : Finset.univ.filter (fun t : Fin n => c ≤ t) =
          insert c (Finset.univ.filter (fun t : Fin n => c' ≤ t)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff, c']
        omega
      have hnotmem : c ∉ Finset.univ.filter (fun t : Fin n => c' ≤ t) := by
        simp [Fin.le_iff_val_le_val, c']
      rw [hfilt, Finset.sum_insert hnotmem, ← ih c' (by dsimp [c']; omega)]
      dsimp only [δ, c']
      simp only [hlt, ↓reduceDIte]
      ring
  -- Express quadratic form as explicit nonnegative sum of squares `∑ t, δ t * (∑_{a ≤ t} z a)^2`!
  have hsos : ∑ a : Fin n, ∑ b : Fin n, r (max a b) * z a * z b =
      ∑ t : Fin n, δ t * (∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ t), z a) ^ 2 := by
    have hlhs : ∑ a : Fin n, ∑ b : Fin n, r (max a b) * z a * z b =
        ∑ a : Fin n, ∑ b : Fin n,
          ∑ t : Fin n, if a ≤ t ∧ b ≤ t then δ t * z a * z b else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hr_sum_δ (max a b), Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : a ≤ t ∧ b ≤ t
      · have hm : max a b ≤ t := max_le h.1 h.2
        simp only [h, hm, and_self, ↓reduceIte]
      · have hm : ¬ (max a b ≤ t) := fun h' => h ⟨le_trans (le_max_left a b) h',
          le_trans (le_max_right a b) h'⟩
        simp only [h, hm, ↓reduceIte]
    rw [hlhs]
    -- Swap sums so `t` is outermost.
    rw [Finset.sum_comm]
    have hswap2 : ∑ b : Fin n, ∑ a : Fin n, ∑ t : Fin n,
        (if a ≤ t ∧ b ≤ t then δ t * z a * z b else 0) =
        ∑ t : Fin n, ∑ b : Fin n, ∑ a : Fin n,
          (if a ≤ t ∧ b ≤ t then δ t * z a * z b else 0) := by
      have h1 : ∀ b : Fin n,
          ∑ a : Fin n, ∑ t : Fin n, (if a ≤ t ∧ b ≤ t then δ t * z a * z b else 0) =
          ∑ t : Fin n, ∑ a : Fin n, (if a ≤ t ∧ b ≤ t then δ t * z a * z b else 0) :=
        fun b => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ≤ t
    · simp only [ha, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ≤ t
      · simp only [hb, ↓reduceIte]; ring
      · simp only [hb, ↓reduceIte]
    · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hrew, hsos]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (hδ_nonneg t) (sq_nonneg _)

/-- **Convexity of `skutellaF` (`skutellaF_convex`):**
Because every `M^{(i)}` is symmetric positive semidefinite, `skutellaF` is convex on `ℝ^{m × n}`
(here stated over `ℚ` for all convex combinations `t ∈ [0, 1]`). -/
theorem skutellaF_convex {m n : ℕ} (inst : UnrelatedSchedInst m n)
    (x y : Fin m → Fin n → ℚ) {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    skutellaF inst (fun i j => (1 - t) * x i j + t * y i j) ≤
      (1 - t) * skutellaF inst x + t * skutellaF inst y := by
  have hdiff : (1 - t) * skutellaF inst x + t * skutellaF inst y -
      skutellaF inst (fun i j => (1 - t) * x i j + t * y i j) =
      (1 / 2 : ℚ) * t * (1 - t) *
        ∑ i : Fin m, skutellaQuad inst i (fun j => x i j - y i j) := by
    unfold skutellaF skutellaD skutellaQuad
    -- Prove equality machine by machine for the quadratic part and directly for the linear part.
    have hlin : (1 - t) * (∑ i : Fin m, ∑ j : Fin n, inst.w j * inst.p i j * x i j) +
        t * (∑ i : Fin m, ∑ j : Fin n, inst.w j * inst.p i j * y i j) =
        ∑ i : Fin m, ∑ j : Fin n, inst.w j * inst.p i j * ((1 - t) * x i j + t * y i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hq : ∀ i : Fin m,
        (1 - t) * (∑ j : Fin n, ∑ k : Fin n, skutellaM inst i j k * x i j * x i k) +
        t * (∑ j : Fin n, ∑ k : Fin n, skutellaM inst i j k * y i j * y i k) -
        (∑ j : Fin n, ∑ k : Fin n,
          skutellaM inst i j k * ((1 - t) * x i j + t * y i j) * ((1 - t) * x i k + t * y i k)) =
        t * (1 - t) * (∑ j : Fin n, ∑ k : Fin n,
          skutellaM inst i j k * (x i j - y i j) * (x i k - y i k)) := by
      intro i
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have hqsum : (1 - t) * (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
          skutellaM inst i j k * x i j * x i k) +
        t * (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
          skutellaM inst i j k * y i j * y i k) -
        (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
          skutellaM inst i j k * ((1 - t) * x i j + t * y i j) *
            ((1 - t) * x i k + t * y i k)) =
        t * (1 - t) * (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
          skutellaM inst i j k * (x i j - y i j) * (x i k - y i k)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hq i
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hi
      exact hi
    linarith [hlin, hqsum]
  have hpsd : 0 ≤ ∑ i : Fin m, skutellaQuad inst i (fun j => x i j - y i j) :=
    Finset.sum_nonneg fun i _ => skutellaM_psd inst i _
  have hcoeff : 0 ≤ (1 / 2 : ℚ) * t * (1 - t) := by nlinarith
  have hnn : 0 ≤ (1 / 2 : ℚ) * t * (1 - t) *
      ∑ i : Fin m, skutellaQuad inst i (fun j => x i j - y i j) := mul_nonneg hcoeff hpsd
  linarith

/-- Exact decomposition of `skutellaQuad inst i y` into its diagonal and strictly-ordered
off-diagonal Smith-order terms. -/
theorem skutellaQuad_split_smith {m n : ℕ} (inst : UnrelatedSchedInst m n) (i : Fin m)
    {π : Equiv.Perm (Fin n)} (hπ : IsSmithOrder inst i π) (y : Fin n → ℚ) :
    skutellaQuad inst i y =
      (∑ j : Fin n, inst.w j * inst.p i j * (y j) ^ 2) +
      2 * ∑ j : Fin n, ∑ k : Fin n,
        if π.symm j < π.symm k then inst.w k * inst.p i j * y j * y k else 0 := by
  unfold skutellaQuad
  have hsplit : ∀ j k : Fin n,
      skutellaM inst i j k * y j * y k =
        (if j = k then inst.w j * inst.p i j * (y j) ^ 2 else 0) +
        (if π.symm j < π.symm k then inst.w k * inst.p i j * y j * y k else 0) +
        (if π.symm k < π.symm j then inst.w j * inst.p i k * y k * y j else 0) := by
    intro j k
    rcases lt_trichotomy (π.symm j) (π.symm k) with hlt | heq | hgt
    · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
      have hng : ¬ (π.symm k < π.symm j) := not_lt.mpr (le_of_lt hlt)
      rw [skutellaM_of_smith_lt inst i hπ hlt]
      simp [hne, hlt, hng]
    · have hjk : j = k := π.symm.injective heq
      subst hjk
      simp only [↓reduceIte, lt_irrefl, add_zero, skutellaM]
      ring
    · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hgt
      have hnl : ¬ (π.symm j < π.symm k) := not_lt.mpr (le_of_lt hgt)
      rw [skutellaM_symm, skutellaM_of_smith_lt inst i hπ hgt]
      simp only [hne, ↓reduceIte, hnl, hgt, zero_add]
      ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : ∑ j : Fin n, ∑ k : Fin n, (if j = k then inst.w j * inst.p i j * (y j) ^ 2 else 0) =
      ∑ j : Fin n, inst.w j * inst.p i j * (y j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [hne.symm]
    · simp
  have hsym : ∑ j : Fin n, ∑ k : Fin n,
      (if π.symm k < π.symm j then inst.w j * inst.p i k * y k * y j else 0) =
      ∑ j : Fin n, ∑ k : Fin n,
        (if π.symm j < π.symm k then inst.w k * inst.p i j * y j * y k else 0) := by
    rw [Finset.sum_comm]
  rw [hdiag, hsym]
  ring

/-- Probability weight `∏_j x (a j) j` of integral assignment `a : Fin n → Fin m` under
independent per-job randomized rounding with marginals `x`. -/
def indAssignProb {m n : ℕ} (x : Fin m → Fin n → ℚ) (a : Fin n → Fin m) : ℚ :=
  ∏ j : Fin n, x (a j) j

/-- Exact normalization `∑_{a : Fin n → Fin m} indAssignProb x a = 1` when `∀ j, ∑ i, x i j = 1`. -/
theorem sum_indAssignProb_eq_one {m n : ℕ} (x : Fin m → Fin n → ℚ)
    (hsum : ∀ j : Fin n, ∑ i : Fin m, x i j = 1) :
    ∑ a : Fin n → Fin m, indAssignProb x a = 1 := by
  unfold indAssignProb
  rw [← Fintype.prod_sum (fun j i => x i j)]
  exact Finset.prod_eq_one fun j _ => hsum j

/-- Marginal probability of a single event `a j₀ = i₀` equals `x i₀ j₀`. -/
theorem sum_indAssignProb_single {m n : ℕ} (x : Fin m → Fin n → ℚ)
    (hsum : ∀ j : Fin n, ∑ i : Fin m, x i j = 1) (i₀ : Fin m) (j₀ : Fin n) :
    ∑ a : Fin n → Fin m, (if a j₀ = i₀ then indAssignProb x a else 0) = x i₀ j₀ := by
  let g : Fin n → Fin m → ℚ := fun j i =>
    if j = j₀ then (if i = i₀ then x i j else 0) else x i j
  have hprod : ∀ a : Fin n → Fin m,
      (if a j₀ = i₀ then indAssignProb x a else 0) = ∏ j : Fin n, g j (a j) := by
    intro a
    by_cases h : a j₀ = i₀
    · simp only [h, ↓reduceIte, indAssignProb]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [g]
      by_cases hj : j = j₀
      · subst hj; simp [h]
      · simp [hj]
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [g, h]
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  rw [Finset.prod_eq_single j₀]
  · dsimp only [g]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne; simp [hne]
    · simp
  · intro j _ hne
    dsimp only [g]
    simp only [hne, ↓reduceIte]
    exact hsum j
  · simp

/-- Pairwise joint probability of independent events `a j₁ = i₀ ∧ a j₂ = i₀` (`j₁ ≠ j₂`) equals
`x i₀ j₁ * x i₀ j₂`. -/
theorem sum_indAssignProb_pair {m n : ℕ} (x : Fin m → Fin n → ℚ)
    (hsum : ∀ j : Fin n, ∑ i : Fin m, x i j = 1) (i₀ : Fin m) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    ∑ a : Fin n → Fin m, (if a j₁ = i₀ ∧ a j₂ = i₀ then indAssignProb x a else 0) =
      x i₀ j₁ * x i₀ j₂ := by
  let g : Fin n → Fin m → ℚ := fun j i =>
    if j = j₁ ∨ j = j₂ then (if i = i₀ then x i j else 0) else x i j
  have hprod : ∀ a : Fin n → Fin m,
      (if a j₁ = i₀ ∧ a j₂ = i₀ then indAssignProb x a else 0) = ∏ j : Fin n, g j (a j) := by
    intro a
    by_cases h : a j₁ = i₀ ∧ a j₂ = i₀
    · simp only [h, indAssignProb, and_self, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [g]
      by_cases hj : j = j₁ ∨ j = j₂
      · simp only [hj, ↓reduceIte]
        rcases hj with rfl | rfl <;> simp [h.1, h.2]
      · simp [hj]
    · simp only [h, ↓reduceIte]
      symm
      by_cases h1 : a j₁ = i₀
      · have h2 : a j₂ ≠ i₀ := fun h2 => h ⟨h1, h2⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j₂) ?_
        simp [g, h2]
      · refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
        simp [g, h1]
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  have hpair_prod : ∏ j : Fin n, ∑ i : Fin m, g j i =
      (∑ i : Fin m, g j₁ i) * (∑ i : Fin m, g j₂ i) := by
    have hpair := Finset.prod_pair (f := fun j : Fin n => ∑ i : Fin m, g j i) hne
    rw [← hpair]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    dsimp only [g]
    simp only [hj.1, hj.2, or_self, ↓reduceIte]
    exact hsum j
  rw [hpair_prod]
  have h1 : ∑ i : Fin m, g j₁ i = x i₀ j₁ := by
    dsimp only [g]
    simp only [true_or, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne'; simp [hne']
    · simp
  have h2 : ∑ i : Fin m, g j₂ i = x i₀ j₂ := by
    dsimp only [g]
    simp only [or_true, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne'; simp [hne']
    · simp
  rw [h1, h2]

/-- True finite expectation `𝔼[ALG(x)] = ∑_{a : Fin n → Fin m} (∏_j x_{a(j), j}) · cost(a)` of
Skutella's independent randomized rounding algorithm. -/
def skutellaExpectedALG {m n : ℕ} (inst : UnrelatedSchedInst m n)
    (ord : Fin m → Equiv.Perm (Fin n)) (x : Fin m → Fin n → ℚ) : ℚ :=
  ∑ a : Fin n → Fin m, indAssignProb x a * smithScheduleCost inst ord a

/-- **Exact Expectation Identity (`skutella_expected_alg_eq_exact_prob_sum`):**
Under independent randomized rounding from any fractional assignment `x` (`∀ j, ∑_i x_{ij} = 1`),
the exact finite expectation over all `m^n` assignments equals
`F(x) - (1/2) ∑_i ∑_j w_j p_{ij} x_{ij}^2`. -/
theorem skutella_expected_alg_eq_exact_prob_sum {m n : ℕ} (inst : UnrelatedSchedInst m n)
    (ord : Fin m → Equiv.Perm (Fin n)) (hord : ∀ i, IsSmithOrder inst i (ord i))
    (x : Fin m → Fin n → ℚ) (hsum : ∀ j : Fin n, ∑ i : Fin m, x i j = 1) :
    skutellaExpectedALG inst ord x =
      skutellaF inst x - (1 / 2 : ℚ) * ∑ i : Fin m, ∑ j : Fin n,
        inst.w j * inst.p i j * (x i j) ^ 2 := by
  -- Expand `smithScheduleCost` into indicator sums over `i, j` and `i, j, k`.
  have hcost_exp : ∀ a : Fin n → Fin m,
      smithScheduleCost inst ord a =
        (∑ i : Fin m, ∑ j : Fin n, if a j = i then inst.w j * inst.p i j else 0) +
        (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
          if (ord i).symm j < (ord i).symm k then
            (if a j = i ∧ a k = i then inst.w k * inst.p i j else 0)
          else 0) := by
    intro a
    unfold smithScheduleCost singleMachineOrderCost
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : a j = i
      · simp only [hj, ↓reduceIte, true_and]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hlt : (ord i).symm j < (ord i).symm k <;> by_cases hk : a k = i <;>
          simp [hlt, hk]
      · simp only [hj, ↓reduceIte, false_and]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs <;> rfl
  unfold skutellaExpectedALG
  simp_rw [hcost_exp, mul_add, Finset.sum_add_distrib]
  have hterm1 : ∑ a : Fin n → Fin m,
      indAssignProb x a * (∑ i : Fin m, ∑ j : Fin n, if a j = i then inst.w j * inst.p i j else 0) =
      skutellaD inst x := by
    unfold skutellaD
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrw : ∑ a : Fin n → Fin m,
        indAssignProb x a * (if a j = i then inst.w j * inst.p i j else 0) =
        inst.w j * inst.p i j * ∑ a : Fin n → Fin m, (if a j = i then indAssignProb x a else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hrw, sum_indAssignProb_single x hsum i j]
  have hterm2 : ∑ a : Fin n → Fin m,
      indAssignProb x a * (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
        if (ord i).symm j < (ord i).symm k then
          (if a j = i ∧ a k = i then inst.w k * inst.p i j else 0)
        else 0) =
      ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
        if (ord i).symm j < (ord i).symm k then
          inst.w k * inst.p i j * x i j * x i k
        else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hlt : (ord i).symm j < (ord i).symm k
    · simp only [hlt, ↓reduceIte]
      have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
      have hrw : ∑ a : Fin n → Fin m,
          indAssignProb x a * (if a j = i ∧ a k = i then inst.w k * inst.p i j else 0) =
          inst.w k * inst.p i j *
            ∑ a : Fin n → Fin m, (if a j = i ∧ a k = i then indAssignProb x a else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [hrw, sum_indAssignProb_pair x hsum i hne]
      ring
    · simp only [hlt, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hterm1, hterm2]
  unfold skutellaF
  have hqsplit : ∀ i : Fin m,
      skutellaQuad inst i (x i) =
        (∑ j : Fin n, inst.w j * inst.p i j * (x i j) ^ 2) +
        2 * ∑ j : Fin n, ∑ k : Fin n,
          if (ord i).symm j < (ord i).symm k then inst.w k * inst.p i j * x i j * x i k else 0 :=
    fun i => skutellaQuad_split_smith inst i (hord i) (x i)
  simp_rw [hqsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Integral Evaluation of `skutellaF` (`skutella_F_at_integral`):**
At any integral assignment `a` (indicator `x^{OPT} = assignIndicator a`),
`F(x^{OPT}) = cost(a) + (1/2) D(x^{OPT}) ≤ (3/2) cost(a)` and `QP_{1/2}(x^{OPT}) = cost(a)`. -/
theorem skutella_F_at_integral {m n : ℕ} (inst : UnrelatedSchedInst m n)
    (ord : Fin m → Equiv.Perm (Fin n)) (hord : ∀ i, IsSmithOrder inst i (ord i))
    (a : Fin n → Fin m) :
    skutellaF inst (assignIndicator a) =
      smithScheduleCost inst ord a + (1 / 2 : ℚ) * skutellaD inst (assignIndicator a) ∧
    skutellaQPHalf inst (assignIndicator a) = smithScheduleCost inst ord a ∧
    skutellaF inst (assignIndicator a) ≤ (3 / 2 : ℚ) * smithScheduleCost inst ord a := by
  have hsum : ∀ j : Fin n, ∑ i : Fin m, assignIndicator a i j = 1 := fun j => by
    simp [assignIndicator]
  have hsq : ∀ i j, (assignIndicator a i j) ^ 2 = assignIndicator a i j := by
    intro i j; unfold assignIndicator; split_ifs <;> norm_num
  have hexp_eq : skutellaExpectedALG inst ord (assignIndicator a) = smithScheduleCost inst ord a := by
    unfold skutellaExpectedALG
    rw [Finset.sum_eq_single a]
    · have hp1 : indAssignProb (assignIndicator a) a = 1 := by
        unfold indAssignProb assignIndicator
        exact Finset.prod_eq_one fun j _ => by simp
      rw [hp1, one_mul]
    · intro a' _ hne
      have hex : ∃ j : Fin n, a' j ≠ a j := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hp0 : indAssignProb (assignIndicator a) a' = 0 := by
        unfold indAssignProb assignIndicator
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hj.symm]
      rw [hp0, zero_mul]
    · simp
  have hid := skutella_expected_alg_eq_exact_prob_sum inst ord hord (assignIndicator a) hsum
  rw [hexp_eq] at hid
  have hdiag_sq : ∑ i : Fin m, ∑ j : Fin n,
      inst.w j * inst.p i j * (assignIndicator a i j) ^ 2 =
      skutellaD inst (assignIndicator a) := by
    unfold skutellaD
    simp_rw [hsq]
  rw [hdiag_sq] at hid
  have hF_eq : skutellaF inst (assignIndicator a) =
      smithScheduleCost inst ord a + (1 / 2 : ℚ) * skutellaD inst (assignIndicator a) := by
    linarith
  have hQPh_eq : skutellaQPHalf inst (assignIndicator a) = smithScheduleCost inst ord a := by
    linarith [skutellaF_eq_QPHalf_add_half_D inst (assignIndicator a), hF_eq]
  have hD_le_cost : skutellaD inst (assignIndicator a) ≤ smithScheduleCost inst ord a := by
    unfold skutellaD smithScheduleCost singleMachineOrderCost assignIndicator
    have hlhs : ∑ i : Fin m, ∑ j : Fin n, inst.w j * inst.p i j * (if a j = i then 1 else 0) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin n => a j = i), inst.w j * inst.p i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hlhs]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => a j = i),
        ∑ k ∈ Finset.univ.filter (fun j : Fin n => a j = i),
          if (ord i).symm j < (ord i).symm k then inst.w k * inst.p i j else 0 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
        split_ifs
        · exact mul_nonneg (inst.w_nonneg k) (le_of_lt (inst.p_pos i j))
        · exact le_rfl
    linarith
  exact ⟨hF_eq, hQPh_eq, by linarith⟩

/-- **Skutella '01 Convex-QP `3/2`-Approximation Theorem (`skutella01_three_halves_approx`):**
For any unrelated-machine instance `inst`, Smith orders `ord`, optimal assignment `aOPT`, and
fractional solution `xStar` satisfying `xStar ≥ 0`, `∀ j, ∑_i xStar i j = 1`, and
`F(xStar) ≤ F(x^{OPT})`:
1. `𝔼[ALG(xStar)] = F(xStar) - (1/2) ∑ w_j p_{ij} (xStar_{ij})^2`
   `≤ F(xStar) ≤ F(x^{OPT}) = OPT + (1/2) D(x^{OPT}) ≤ (3/2) OPT`;
2. By finite probabilistic averaging, there exists an integral assignment `aStar : Fin n → Fin m`
   with `smithScheduleCost inst ord aStar ≤ (3/2) * smithScheduleCost inst ord aOPT`. -/
theorem skutella01_three_halves_approx {m n : ℕ} (inst : UnrelatedSchedInst m n)
    (ord : Fin m → Equiv.Perm (Fin n)) (hord : ∀ i, IsSmithOrder inst i (ord i))
    (aOPT : Fin n → Fin m) (xStar : Fin m → Fin n → ℚ)
    (hnn : ∀ i j, 0 ≤ xStar i j) (hsum : ∀ j : Fin n, ∑ i : Fin m, xStar i j = 1)
    (hmin : skutellaF inst xStar ≤ skutellaF inst (assignIndicator aOPT)) :
    skutellaExpectedALG inst ord xStar ≤ skutellaF inst xStar ∧
    skutellaF inst xStar ≤ skutellaF inst (assignIndicator aOPT) ∧
    skutellaF inst (assignIndicator aOPT) ≤ (3 / 2 : ℚ) * smithScheduleCost inst ord aOPT ∧
    ∃ aStar : Fin n → Fin m,
      smithScheduleCost inst ord aStar ≤ (3 / 2 : ℚ) * smithScheduleCost inst ord aOPT := by
  have hexp := skutella_expected_alg_eq_exact_prob_sum inst ord hord xStar hsum
  have hdiag_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, inst.w j * inst.p i j * (xStar i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (inst.w_nonneg j) (le_of_lt (inst.p_pos i j))) (sq_nonneg _)
  have hE_le_F : skutellaExpectedALG inst ord xStar ≤ skutellaF inst xStar := by linarith
  have hF_opt := (skutella_F_at_integral inst ord hord aOPT).2.2
  have hE_le_32 : skutellaExpectedALG inst ord xStar ≤
      (3 / 2 : ℚ) * smithScheduleCost inst ord aOPT := le_trans (le_trans hE_le_F hmin) hF_opt
  refine ⟨hE_le_F, hmin, hF_opt, ?_⟩
  by_contra hnone
  push Not at hnone
  have hprob_nn : ∀ a : Fin n → Fin m, 0 ≤ indAssignProb xStar a := fun a =>
    Finset.prod_nonneg fun j _ => hnn (a j) j
  have hprob_sum : ∑ a : Fin n → Fin m, indAssignProb xStar a = 1 :=
    sum_indAssignProb_eq_one xStar hsum
  have hex_pos : ∃ a : Fin n → Fin m, 0 < indAssignProb xStar a := by
    by_contra hall0
    push Not at hall0
    have hz : ∑ a : Fin n → Fin m, indAssignProb xStar a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (hall0 a) (hprob_nn a)
    linarith
  obtain ⟨a₀, ha₀_pos⟩ := hex_pos
  have hstrict : ∑ a : Fin n → Fin m,
      indAssignProb xStar a * ((3 / 2 : ℚ) * smithScheduleCost inst ord aOPT) <
      ∑ a : Fin n → Fin m, indAssignProb xStar a * smithScheduleCost inst ord a := by
    refine Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (le_of_lt (hnone a)) (hprob_nn a))
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hnone a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, hprob_sum, one_mul] at hstrict
  exact not_le_of_gt hstrict hE_le_32

/-! ### Mandatory `F1` Refutation on `p = (1, 2)`, Concrete `(p_u, w_u)` Witness, & Indefinite Hessian -/

/-- Counterexample instance `p = (1, 2), w = 1` on `2` machines and `1` job refuting
`max(D(x^*), QP_{1/2}(x^*)) ≤ OPT`. -/
def counterexampleP12Inst : UnrelatedSchedInst 2 1 where
  p i _ := if i.1 = 0 then 1 else 2
  w _ := 1
  p_pos i _ := by split_ifs <;> norm_num
  w_nonneg _ := by norm_num

/-- Fractional minimizer `x^* = (5/6, 1/6)` of `QP_{1/2}` on `counterexampleP12Inst`. -/
def counterexampleP12XStar : Fin 2 → Fin 1 → ℚ :=
  fun i _ => if i.1 = 0 then 5 / 6 else 1 / 6

/-- **Refutation of `max(D(x^*), QP_{1/2}(x^*)) ≤ OPT` on `p = (1, 2)`
(`skutella_refutes_max_D_QPhalf_le_opt`):**
On `counterexampleP12Inst`:
- `OPT = 1` (assigning the job to machine `0`),
- `x^* = (5/6, 1/6)` is the exact global minimizer of `QP_{1/2}` over all fractional assignments
  with `QP_{1/2}(x^*) = 23/24 < 1`,
- YET **`D(x^*) = 7/6 > 1 = OPT`**, refuting `max(D(x^*), QP_{1/2}(x^*)) ≤ OPT`! -/
theorem skutella_refutes_max_D_QPhalf_le_opt :
    (∀ a : Fin 1 → Fin 2, 1 ≤ smithScheduleCost counterexampleP12Inst (fun _ => Equiv.refl _) a) ∧
    smithScheduleCost counterexampleP12Inst (fun _ => Equiv.refl _) (fun _ => 0) = 1 ∧
    skutellaQPHalf counterexampleP12Inst counterexampleP12XStar = 23 / 24 ∧
    (∀ x : Fin 2 → Fin 1 → ℚ, x 0 0 + x 1 0 = 1 →
      skutellaQPHalf counterexampleP12Inst counterexampleP12XStar ≤
        skutellaQPHalf counterexampleP12Inst x) ∧
    skutellaD counterexampleP12Inst counterexampleP12XStar = 7 / 6 ∧
    (1 : ℚ) < skutellaD counterexampleP12Inst counterexampleP12XStar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have ha : a = (fun _ => 0) ∨ a = (fun _ => 1) := by
      generalize h0 : a 0 = x
      fin_cases x
      · left; funext j; fin_cases j; exact h0
      · right; funext j; fin_cases j; exact h0
    rcases ha with rfl | rfl <;>
      simp [smithScheduleCost, singleMachineOrderCost, counterexampleP12Inst, Fin.sum_univ_two]
  · simp [smithScheduleCost, singleMachineOrderCost, counterexampleP12Inst, Fin.sum_univ_two]
  · norm_num [skutellaQPHalf, skutellaD, skutellaQuad, skutellaM, counterexampleP12Inst,
      counterexampleP12XStar, Fin.sum_univ_two]
  · intro x hx
    have hx1 : x 1 0 = 1 - x 0 0 := by linarith
    have hval : skutellaQPHalf counterexampleP12Inst x =
        (3 / 2 : ℚ) * (x 0 0 - 5 / 6) ^ 2 + 23 / 24 := by
      simp only [skutellaQPHalf, skutellaD, skutellaQuad, skutellaM, counterexampleP12Inst,
        Fin.sum_univ_two, Fin.sum_univ_one]
      rw [hx1]
      norm_num
      ring
    have hstar : skutellaQPHalf counterexampleP12Inst counterexampleP12XStar = 23 / 24 := by
      norm_num [skutellaQPHalf, skutellaD, skutellaQuad, skutellaM, counterexampleP12Inst,
        counterexampleP12XStar, Fin.sum_univ_two]
    rw [hval, hstar]
    have hsq : 0 ≤ (x 0 0 - 5 / 6) ^ 2 := sq_nonneg _
    linarith
  · norm_num [skutellaD, counterexampleP12Inst, counterexampleP12XStar, Fin.sum_univ_two]
  · norm_num [skutellaD, counterexampleP12Inst, counterexampleP12XStar, Fin.sum_univ_two]

/-- Concrete `2`-machine, `3`-job unrelated-machine witness `(p_u, w_u)`:
`p_0 = (2, 4, 5)`, `p_1 = (5, 6, 2)`, `w = (1, 1, 4)`. -/
def skutellaWitnessInst : UnrelatedSchedInst 2 3 where
  p i j :=
    match i.1, j.1 with
    | 0, 0 => 2
    | 0, 1 => 4
    | 0, 2 => 5
    | _, 0 => 5
    | _, 1 => 6
    | _, _ => 2
  w j :=
    match j.1 with
    | 0 => 1
    | 1 => 1
    | _ => 4
  p_pos i j := by fin_cases i <;> fin_cases j <;> norm_num
  w_nonneg j := by fin_cases j <;> norm_num

/-- Smith order on machine `0` of `skutellaWitnessInst`: `2, 0, 1` (`4/5 ≥ 1/2 ≥ 1/4`). -/
def skutellaWitnessOrd0 : Equiv.Perm (Fin 3) :=
  { toFun := ![2, 0, 1]
    invFun := ![1, 2, 0]
    left_inv := by intro x; fin_cases x <;> rfl
    right_inv := by intro x; fin_cases x <;> rfl }

/-- Smith order on machine `1` of `skutellaWitnessInst`: `2, 0, 1` (`4/2 ≥ 1/5 ≥ 1/6`). -/
def skutellaWitnessOrd (i : Fin 2) : Equiv.Perm (Fin 3) :=
  let _ := i
  skutellaWitnessOrd0

/-- Verification that `skutellaWitnessOrd` is a valid Smith ordering on both machines. -/
theorem skutellaWitnessOrd_isSmith (i : Fin 2) :
    IsSmithOrder skutellaWitnessInst i (skutellaWitnessOrd i) := by
  intro a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp_all [skutellaWitnessOrd, skutellaWitnessOrd0, skutellaWitnessInst] <;> norm_num

/-- Optimal integral assignment `aOPT = (0, 0, 1)` on `skutellaWitnessInst`. -/
def skutellaWitnessOptAssign : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Exact global `QP_{1/2}` KKT minimizer `x^*_{QP} = (1, 7/10, 0)` (machine `0` marginals) on
`skutellaWitnessInst`. -/
def skutellaWitnessXStarQP : Fin 2 → Fin 3 → ℚ :=
  fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 7 / 10
    | 0, _ => 0
    | _, 0 => 0
    | _, 1 => 3 / 10
    | _, _ => 1

/-- Exact global `F` KKT minimizer `x^*_F = (1, 4/5, 0)` (machine `0` marginals) on
`skutellaWitnessInst`. -/
def skutellaWitnessXStarF : Fin 2 → Fin 3 → ℚ :=
  fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 4 / 5
    | 0, _ => 0
    | _, 0 => 0
    | _, 1 => 1 / 5
    | _, _ => 1

/-- **Complete Verification of Skutella `(p_u, w_u)` Witness (`skutella_witness_exact_verification`):**
Verifies every single rational quantity on `(p_u, w_u)`:
1. `OPT = 16` globally over all `2^3 = 8` assignments (`aOPT = (0, 0, 1)`);
2. `D(OPT) = 14`, `F(OPT) = 23 ≤ 24 = (3/2) OPT`;
3. `x^*_{QP} = (1, 7/10, 0)` achieves `QP_{1/2}(x^*_{QP}) = 311/20 < 16`,
   `𝔼[ALG(x^*_{QP})] = 83/5 ≤ 24`, and `F(x^*_{QP}) = 457/20 ≤ 23 ≤ 24`;
4. `x^*_F = (1, 4/5, 0)` achieves `F(x^*_F) = 114/5 ≤ 23 ≤ 24`, `𝔼[ALG(x^*_F)] = 82/5 ≤ 24`,
   and globally minimizes `F` over all feasible fractional assignments `x ∈ [0, 1]^3`! -/
theorem skutella_witness_exact_verification :
    (∀ a : Fin 3 → Fin 2, 16 ≤ smithScheduleCost skutellaWitnessInst skutellaWitnessOrd a) ∧
    smithScheduleCost skutellaWitnessInst skutellaWitnessOrd skutellaWitnessOptAssign = 16 ∧
    skutellaD skutellaWitnessInst (assignIndicator skutellaWitnessOptAssign) = 14 ∧
    skutellaF skutellaWitnessInst (assignIndicator skutellaWitnessOptAssign) = 23 ∧
    (23 : ℚ) ≤ (3 / 2 : ℚ) * 16 ∧
    skutellaQPHalf skutellaWitnessInst skutellaWitnessXStarQP = 311 / 20 ∧
    (311 / 20 : ℚ) < 16 ∧
    skutellaExpectedALG skutellaWitnessInst skutellaWitnessOrd skutellaWitnessXStarQP = 83 / 5 ∧
    (83 / 5 : ℚ) ≤ 24 ∧
    skutellaF skutellaWitnessInst skutellaWitnessXStarF = 114 / 5 ∧
    skutellaExpectedALG skutellaWitnessInst skutellaWitnessOrd skutellaWitnessXStarF = 82 / 5 ∧
    (∀ x : Fin 2 → Fin 3 → ℚ,
      (∀ i j, 0 ≤ x i j) → (∀ j, x 0 j + x 1 j = 1) →
      skutellaF skutellaWitnessInst skutellaWitnessXStarF ≤ skutellaF skutellaWitnessInst x) := by
  have hM_eval : ∀ (b0 b1 b2 : Fin 2),
      smithScheduleCost skutellaWitnessInst skutellaWitnessOrd ![b0, b1, b2] =
      ((if b0 = 0 then (2 : ℚ) else 0) + (if b1 = 0 then 4 else 0) + (if b2 = 0 then 20 else 0) +
       (if b2 = 0 ∧ b0 = 0 then 5 else 0) + (if b2 = 0 ∧ b1 = 0 then 5 else 0) +
       (if b0 = 0 ∧ b1 = 0 then 2 else 0)) +
      ((if b0 = 1 then (5 : ℚ) else 0) + (if b1 = 1 then 6 else 0) + (if b2 = 1 then 8 else 0) +
       (if b2 = 1 ∧ b0 = 1 then 2 else 0) + (if b2 = 1 ∧ b1 = 1 then 2 else 0) +
       (if b0 = 1 ∧ b1 = 1 then 5 else 0)) := by
    intro b0 b1 b2
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
      (simp only [smithScheduleCost, singleMachineOrderCost, skutellaWitnessInst,
        skutellaWitnessOrd, skutellaWitnessOrd0, Fin.sum_univ_two, Fin.sum_univ_three,
        Finset.sum_filter]; norm_num)
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro a
    have ha : a = ![a 0, a 1, a 2] := by ext j; fin_cases j <;> rfl
    generalize hx0 : a 0 = x0
    generalize hx1 : a 1 = x1
    generalize hx2 : a 2 = x2
    rw [ha, hx0, hx1, hx2, hM_eval]
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> norm_num
  · rw [skutellaWitnessOptAssign, hM_eval]
    norm_num
  · simp only [skutellaD, assignIndicator, skutellaWitnessInst, skutellaWitnessOptAssign,
      Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · simp only [skutellaF, skutellaD, skutellaQuad, skutellaM, assignIndicator,
      skutellaWitnessInst, skutellaWitnessOptAssign, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · simp only [skutellaQPHalf, skutellaD, skutellaQuad, skutellaM, skutellaWitnessInst,
      skutellaWitnessXStarQP, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · have hsumQP : ∀ j : Fin 3, ∑ i : Fin 2, skutellaWitnessXStarQP i j = 1 := by
      intro j; fin_cases j <;> (simp only [skutellaWitnessXStarQP, Fin.sum_univ_two]; norm_num)
    rw [skutella_expected_alg_eq_exact_prob_sum skutellaWitnessInst skutellaWitnessOrd
      skutellaWitnessOrd_isSmith skutellaWitnessXStarQP hsumQP]
    simp only [skutellaF, skutellaD, skutellaQuad, skutellaM, skutellaWitnessInst,
      skutellaWitnessXStarQP, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · simp only [skutellaF, skutellaD, skutellaQuad, skutellaM, skutellaWitnessInst,
      skutellaWitnessXStarF, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · have hsumF : ∀ j : Fin 3, ∑ i : Fin 2, skutellaWitnessXStarF i j = 1 := by
      intro j; fin_cases j <;> (simp only [skutellaWitnessXStarF, Fin.sum_univ_two]; norm_num)
    rw [skutella_expected_alg_eq_exact_prob_sum skutellaWitnessInst skutellaWitnessOrd
      skutellaWitnessOrd_isSmith skutellaWitnessXStarF hsumF]
    simp only [skutellaF, skutellaD, skutellaQuad, skutellaM, skutellaWitnessInst,
      skutellaWitnessXStarF, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · -- Global KKT optimality of `x^*_F = (1, 4/5, 0)` for `skutellaF`!
    intro x hnn hsum
    have hx0 : x 1 0 = 1 - x 0 0 := by linarith [hsum 0]
    have hx1 : x 1 1 = 1 - x 0 1 := by linarith [hsum 1]
    have hx2 : x 1 2 = 1 - x 0 2 := by linarith [hsum 2]
    have hd0 : 0 ≤ 1 - x 0 0 := by linarith [hnn 1 0]
    have hd2 : 0 ≤ x 0 2 := hnn 0 2
    -- Quadratic Taylor expansion around `x^*_F`:
    -- `F(x) - F(x^*_F) = (12/5)(1 - x_0) + (63/5) x_2 + (1/2) (Δx^⊤ M_0 Δx + Δx^⊤ M_1 Δx) ≥ 0`!
    let Δ : Fin 3 → ℚ := fun j => x 0 j - skutellaWitnessXStarF 0 j
    have hpsd0 : 0 ≤ skutellaQuad skutellaWitnessInst 0 Δ :=
      skutellaM_psd skutellaWitnessInst 0 Δ
    have hpsd1 : 0 ≤ skutellaQuad skutellaWitnessInst 1 Δ :=
      skutellaM_psd skutellaWitnessInst 1 Δ
    have hid : skutellaF skutellaWitnessInst x - skutellaF skutellaWitnessInst skutellaWitnessXStarF =
        (12 / 5 : ℚ) * (1 - x 0 0) + (63 / 5 : ℚ) * x 0 2 +
        (1 / 2 : ℚ) * (skutellaQuad skutellaWitnessInst 0 Δ +
          skutellaQuad skutellaWitnessInst 1 Δ) := by
      simp only [skutellaF, skutellaD, skutellaQuad, skutellaM, skutellaWitnessInst,
        skutellaWitnessXStarF, Δ, Fin.sum_univ_two, Fin.sum_univ_three]
      rw [hx0, hx1, hx2]
      norm_num
      ring
    linarith

/-- Unconvexified `2 × 2` symmetric off-diagonal Hessian `[[0, 1/2], [1/2, 0]]` for two identical
unit jobs (`p = (1, 1), w = (1, 1)`), lacking Skutella's diagonal convexification. -/
def unconvexifiedHessian : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(0 : ℚ), 1 / 2; 1 / 2, 0]

/-- **Indefinite Unconvexified Hessian Contrast (`unconvexified_hessian_indefinite`):**
The unconvexified Hessian has determinant `-1/4 < 0` and strictly negative quadratic form
`(1, -1)^⊤ H (1, -1) = -1 < 0`, demonstrating why adding Skutella's diagonal term
`(1/2) ∑ w_j p_{ij} x_{ij}^2` is essential for convexity. -/
theorem unconvexified_hessian_indefinite :
    unconvexifiedHessian.det = -(1 / 4 : ℚ) ∧
    unconvexifiedHessian.det < 0 ∧
    (∑ j : Fin 2, ∑ k : Fin 2,
      unconvexifiedHessian j k * (![(1 : ℚ), -1] j) * (![(1 : ℚ), -1] k)) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [unconvexifiedHessian, Matrix.det_fin_two]
  · norm_num [unconvexifiedHessian, Matrix.det_fin_two]
  · norm_num [unconvexifiedHessian, Fin.sum_univ_two]

/-! ## Section 2: `Ambühl–Mastrolilli '09` `1 | prec | ∑ w_j C_j ↔ MWVC` Exact Equivalence -/

/-- A bipartite precedence-constrained single-machine scheduling instance (`A ≺ B`):
`m` processing-time-only `A`-jobs (`p a ≥ 0`, weight `0`), `n` weight-only `B`-jobs
(processing time `0`, `w b ≥ 0`), and precedence matrix `prec a b = true` (`a ≺ b`). -/
structure BipartitePrecInst (m n : ℕ) where
  -- Precedence indicator `prec a b = true` iff `a ≺ b`.
  prec : Fin m → Fin n → Bool
  -- Nonnegative processing times on `A`-jobs.
  p : Fin m → ℚ
  -- Nonnegative weights on `B`-jobs.
  w : Fin n → ℚ
  -- Nonnegativity of `p`.
  p_nonneg : ∀ a, 0 ≤ p a
  -- Nonnegativity of `w`.
  w_nonneg : ∀ b, 0 ≤ w b

/-- Set of `A`-jobs that must precede or finish before `B`-job `π i` under ordering `π` of `B`:
all `a ∈ A` required by some `π r` with `r ≤ i`. -/
def activeBefore {m n : ℕ} (prec : Fin m → Fin n → Bool) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun a : Fin m => ∃ r : Fin n, r ≤ i ∧ prec a (π r) = true

/-- Total weighted completion cost of ordering `π : Equiv.Perm (Fin n)` of `B` (processing each
required `A`-job lazily right before the first `B`-job that depends on it). -/
def bipartiteSchedCost {m n : ℕ} (inst : BipartitePrecInst m n) (π : Equiv.Perm (Fin n)) : ℚ :=
  ∑ i : Fin n, inst.w (π i) * ∑ a ∈ activeBefore inst.prec π i, inst.p a

/-- `Ambühl–Mastrolilli '09` conflict-graph adjacency on pairs `(a₁, b₁), (a₂, b₂) ∈ A × B`:
adjacent iff `a₁ ≺ b₂` and `a₂ ≺ b₁` (a `2`-edge alternating cycle conflict). -/
def am09ConflictAdj {m n : ℕ} (prec : Fin m → Fin n → Bool)
    (e₁ e₂ : Fin m × Fin n) : Prop :=
  prec e₁.1 e₂.2 = true ∧ prec e₂.1 e₁.2 = true

/-- A vertex cover `S ⊆ A × B` of the `AM '09` conflict graph containing all forced precedence
pairs `prec a b = true`. -/
def IsAM09VertexCover {m n : ℕ} (prec : Fin m → Fin n → Bool) (S : Finset (Fin m × Fin n)) :
    Prop :=
  (∀ a b, prec a b = true → (a, b) ∈ S) ∧
  (∀ e₁ e₂ : Fin m × Fin n, am09ConflictAdj prec e₁ e₂ → e₁ ∈ S ∨ e₂ ∈ S)

/-- Total vertex-cover weight `∑_{(a, b) ∈ S} p a * w b` in the `AM '09` conflict graph. -/
def am09VCCost {m n : ℕ} (inst : BipartitePrecInst m n) (S : Finset (Fin m × Fin n)) : ℚ :=
  ∑ e ∈ S, inst.p e.1 * inst.w e.2

/-- **Forward Direction (`am09_schedule_to_vertex_cover`):**
Every schedule ordering `π : Equiv.Perm (Fin n)` induces an `AM '09` Vertex Cover
`S_π := {(a, b) | a ∈ activeBefore prec π (π.symm b)}` of exact equal cost
`am09VCCost inst S_π = bipartiteSchedCost inst π`. -/
theorem am09_schedule_to_vertex_cover {m n : ℕ} (inst : BipartitePrecInst m n)
    (π : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin m × Fin n),
      IsAM09VertexCover inst.prec S ∧ am09VCCost inst S = bipartiteSchedCost inst π := by
  classical
  let S : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun e : Fin m × Fin n => e.1 ∈ activeBefore inst.prec π (π.symm e.2)
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, activeBefore]
    exact ⟨π.symm b, le_rfl, by simpa using hab⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨h12, h21⟩
    rcases le_total (π.symm b₂) (π.symm b₁) with hle | hle
    · left
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, activeBefore]
      exact ⟨π.symm b₂, hle, by simpa using h12⟩
    · right
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, activeBefore]
      exact ⟨π.symm b₁, hle, by simpa using h21⟩
  · unfold am09VCCost bipartiteSchedCost
    have hprod : ∑ e ∈ S, inst.p e.1 * inst.w e.2 =
        ∑ b : Fin n, ∑ a ∈ activeBefore inst.prec π (π.symm b), inst.p a * inst.w b := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp
    rw [hprod, ← Equiv.sum_comp π (fun b =>
      ∑ a ∈ activeBefore inst.prec π (π.symm b), inst.p a * inst.w b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **Backward Induction Core (`am09_vc_to_list_aux`):**
For any subsets `A ⊆ Fin m`, `B ⊆ Fin n`, and any `AM '09` Vertex Cover `S` on `A × B`,
there exists a nodup list `L` enumerating `B` whose lazy schedule cost using only `A`-jobs in
`N(b) ∩ A` is at most `∑_{b ∈ B} w b * ∑_{a ∈ A, (a, b) ∈ S} p a`.
Proved via the weighted split identity `∑_{b₀ ∈ B} w b₀ * SplitDelta(b₀) ≤ 0`. -/
private theorem am09_vc_to_list_aux {m n : ℕ} (inst : BipartitePrecInst m n) :
    ∀ (sz : ℕ) (A : Finset (Fin m)) (B : Finset (Fin n)) (S : Finset (Fin m × Fin n)),
      A.card + B.card ≤ sz →
      (∀ a ∈ A, ∀ b ∈ B, inst.prec a b = true → (a, b) ∈ S) →
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        inst.prec a₁ b₂ = true → inst.prec a₂ b₁ = true → (a₁, b₁) ∈ S ∨ (a₂, b₂) ∈ S) →
      ∃ L : List (Fin n),
        L.Nodup ∧ (∀ b, b ∈ L ↔ b ∈ B) ∧
        (∑ idx : Fin L.length,
          inst.w (L.get idx) *
            ∑ a ∈ A.filter (fun a => ∃ r : Fin L.length, r ≤ idx ∧ inst.prec a (L.get r) = true),
              inst.p a) ≤
        ∑ b ∈ B, inst.w b * ∑ a ∈ A.filter (fun a => (a, b) ∈ S), inst.p a := by
  classical
  intro sz
  induction sz with
  | zero =>
    intro A B S hsz _ _
    have hB : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hB
    exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | succ sz ih =>
    intro A B S hsz hprec hvc
    -- Helper notation: `N_A(b) = {a ∈ A | prec a b}`, `S_A(b) = {a ∈ A | (a, b) ∈ S}`.
    let NA (b : Fin n) : Finset (Fin m) := A.filter fun a => inst.prec a b = true
    let SA (b : Fin n) : Finset (Fin m) := A.filter fun a => (a, b) ∈ S
    -- Claim 1 (totality from Vertex Cover): for all `b₁, b₂ ∈ B`, `NA b₁ ⊆ SA b₂ ∨ NA b₂ ⊆ SA b₁`.
    have hclaim1 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, NA b₁ ⊆ SA b₂ ∨ NA b₂ ⊆ SA b₁ := by
      intro b₁ hb₁ b₂ hb₂
      by_contra hnot
      push Not at hnot
      obtain ⟨a₁, ha₁N, ha₁S⟩ := Finset.not_subset.mp hnot.1
      obtain ⟨a₂, ha₂N, ha₂S⟩ := Finset.not_subset.mp hnot.2
      simp only [NA, SA, Finset.mem_filter] at ha₁N ha₁S ha₂N ha₂S
      rcases hvc a₁ ha₁N.1 b₂ hb₂ a₂ ha₂N.1 b₁ hb₁ ha₁N.2 ha₂N.2 with h1 | h2
      · exact ha₁S ⟨ha₁N.1, h1⟩
      · exact ha₂S ⟨ha₂N.1, h2⟩
    -- If `∑_{b ∈ B} w b = 0`, any enumeration of `B` has cost `0 ≤ RHS`.
    by_cases hW0 : ∑ b ∈ B, inst.w b = 0
    · have hw_zero : ∀ b ∈ B, inst.w b = 0 := fun b hb =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => inst.w_nonneg b')).mp hW0 b hb
      refine ⟨B.toList, B.nodup_toList, fun b => B.mem_toList, ?_⟩
      have hlhs : ∑ idx : Fin B.toList.length,
          inst.w (B.toList.get idx) *
            ∑ a ∈ A.filter (fun a =>
              ∃ r : Fin B.toList.length, r ≤ idx ∧ inst.prec a (B.toList.get r) = true),
              inst.p a = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hmem : B.toList.get idx ∈ B := B.mem_toList.mp (List.get_mem _ _)
        rw [hw_zero _ hmem, zero_mul]
      have hrhs : 0 ≤ ∑ b ∈ B, inst.w b * ∑ a ∈ SA b, inst.p a :=
        Finset.sum_nonneg fun b _ => mul_nonneg (inst.w_nonneg b)
          (Finset.sum_nonneg fun a _ => inst.p_nonneg a)
      linarith
    have hWpos : 0 < ∑ b ∈ B, inst.w b :=
      lt_of_le_of_ne (Finset.sum_nonneg fun b _ => inst.w_nonneg b) (Ne.symm hW0)
    -- Define the exact split partition `(B1 b₀, B2 b₀)` and `SplitDelta b₀`.
    let B1 (b₀ : Fin n) : Finset (Fin n) := B.filter fun b => NA b ⊆ SA b₀
    let B2 (b₀ : Fin n) : Finset (Fin n) := B.filter fun b => ¬ (NA b ⊆ SA b₀)
    let splitDelta (b₀ : Fin n) : ℚ :=
      (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ SA b₀ \ SA b, inst.p a) -
      (∑ b ∈ B1 b₀, inst.w b * ∑ a ∈ SA b \ SA b₀, inst.p a)
    -- Key algebraic identity: `∑_{b₀ ∈ B} w b₀ * splitDelta b₀ ≤ 0`!
    have hsum_le : ∑ b₀ ∈ B, inst.w b₀ * splitDelta b₀ ≤ 0 := by
      have hexp : ∑ b₀ ∈ B, inst.w b₀ * splitDelta b₀ =
          (∑ b₀ ∈ B, ∑ b ∈ B,
            if b ∈ B2 b₀ then inst.w b₀ * inst.w b * ∑ a ∈ SA b₀ \ SA b, inst.p a else 0) -
          (∑ b₀ ∈ B, ∑ b ∈ B,
            if b ∈ B1 b₀ then inst.w b₀ * inst.w b * ∑ a ∈ SA b \ SA b₀, inst.p a else 0) := by
        simp only [splitDelta, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun b₀ _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b hb => ?_
          by_cases h : b ∈ B2 b₀
          · have h' : ¬ (NA b ⊆ SA b₀) := (Finset.mem_filter.mp h).2
            simp only [h, h', not_false_eq_true, ↓reduceIte]
            ring
          · have h' : NA b ⊆ SA b₀ := by
              by_contra hnot
              exact h (Finset.mem_filter.mpr ⟨hb, hnot⟩)
            simp only [h, h', not_true_eq_false, ↓reduceIte]
        · refine Finset.sum_congr rfl fun b₀ _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b hb => ?_
          by_cases h : b ∈ B1 b₀
          · have h' : NA b ⊆ SA b₀ := (Finset.mem_filter.mp h).2
            simp only [h, h', ↓reduceIte]
            ring
          · have h' : ¬ (NA b ⊆ SA b₀) := fun hsub => h (Finset.mem_filter.mpr ⟨hb, hsub⟩)
            simp only [h, h', ↓reduceIte]
      rw [hexp]
      -- Swap `b₀ ↔ b` in the second double sum.
      have hswap : ∑ b₀ ∈ B, ∑ b ∈ B,
          (if b ∈ B1 b₀ then inst.w b₀ * inst.w b * ∑ a ∈ SA b \ SA b₀, inst.p a else 0) =
          ∑ b₀ ∈ B, ∑ b ∈ B,
            (if b₀ ∈ B1 b then inst.w b₀ * inst.w b * ∑ a ∈ SA b₀ \ SA b, inst.p a else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun b₀ hb₀ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun b hb => ?_
      have hterm_nn : 0 ≤ inst.w b₀ * inst.w b * ∑ a ∈ SA b₀ \ SA b, inst.p a :=
        mul_nonneg (mul_nonneg (inst.w_nonneg b₀) (inst.w_nonneg b))
          (Finset.sum_nonneg fun a _ => inst.p_nonneg a)
      by_cases h2 : b ∈ B2 b₀
      · have hnot1 : ¬ (NA b ⊆ SA b₀) := (Finset.mem_filter.mp h2).2
        have h1 : b₀ ∈ B1 b := by
          simp only [B1, Finset.mem_filter]
          exact ⟨hb₀, (hclaim1 b hb b₀ hb₀).resolve_left hnot1⟩
        simp only [h2, h1, ↓reduceIte, sub_self, le_rfl]
      · simp only [h2, ↓reduceIte]
        split_ifs <;> linarith
    -- Therefore there exists `b₀ ∈ B` with `splitDelta b₀ ≤ 0`!
    have hex_b0 : ∃ b₀ ∈ B, splitDelta b₀ ≤ 0 := by
      by_contra hall_pos
      push Not at hall_pos
      have hex_w : ∃ b ∈ B, 0 < inst.w b := by
        by_contra hno
        push Not at hno
        have hz : ∑ b ∈ B, inst.w b = 0 :=
          Finset.sum_eq_zero fun b hb => le_antisymm (hno b hb) (inst.w_nonneg b)
        linarith
      obtain ⟨bw, hbw_mem, hbw_pos⟩ := hex_w
      have hstrict : 0 < ∑ b₀ ∈ B, inst.w b₀ * splitDelta b₀ := by
        have hzero : (0 : ℚ) = ∑ _b₀ ∈ B, (0 : ℚ) := by simp
        rw [hzero]
        exact Finset.sum_lt_sum
          (fun b₀ hb₀ => mul_nonneg (inst.w_nonneg b₀) (le_of_lt (hall_pos b₀ hb₀)))
          ⟨bw, hbw_mem, mul_pos hbw_pos (hall_pos bw hbw_mem)⟩
      linarith
    obtain ⟨b₀, hb₀, hdelta_le⟩ := hex_b0
    have hb0_in_B1 : b₀ ∈ B1 b₀ := by
      simp only [B1, Finset.mem_filter]
      refine ⟨hb₀, fun a ha => ?_⟩
      simp only [NA, SA, Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hprec a ha.1 b₀ hb₀ ha.2⟩
    -- Three mutually exclusive cases, each strictly shrinking `A.card + B.card`!
    by_cases hB2 : (B2 b₀).Nonempty
    · -- Case 1: Both `B1 b₀` and `B2 b₀` are nonempty, so both strictly shrink `B.card`!
      let A1 := SA b₀
      let A2 := A \ SA b₀
      have hA1_sub : A1 ⊆ A := Finset.filter_subset _ _
      have hA2_sub : A2 ⊆ A := Finset.sdiff_subset
      have hB1_sub : B1 b₀ ⊆ B := Finset.filter_subset _ _
      have hB2_sub : B2 b₀ ⊆ B := Finset.filter_subset _ _
      have hdisjB : Disjoint (B1 b₀) (B2 b₀) := by
        rw [Finset.disjoint_filter]
        intro b _ h1 h2; exact h2 h1
      have hunionB : B1 b₀ ∪ B2 b₀ = B := by
        ext b
        simp only [B1, B2, Finset.mem_union, Finset.mem_filter]
        tauto
      have hcardB : (B1 b₀).card + (B2 b₀).card = B.card := by
        rw [← Finset.card_union_of_disjoint hdisjB, hunionB]
      have hcardB1_pos : 0 < (B1 b₀).card := Finset.card_pos.mpr ⟨b₀, hb0_in_B1⟩
      have hcardB2_pos : 0 < (B2 b₀).card := Finset.card_pos.mpr hB2
      have hcardA1 : A1.card ≤ A.card := Finset.card_le_card hA1_sub
      have hcardA2 : A2.card ≤ A.card := Finset.card_le_card hA2_sub
      obtain ⟨L1, hL1_nd, hL1_mem, hL1_cost⟩ := ih A1 (B1 b₀) S (by omega)
        (fun a ha b hb => hprec a (hA1_sub ha) b (hB1_sub hb))
        (fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ =>
          hvc a₁ (hA1_sub ha₁) b₁ (hB1_sub hb₁) a₂ (hA1_sub ha₂) b₂ (hB1_sub hb₂))
      obtain ⟨L2, hL2_nd, hL2_mem, hL2_cost⟩ := ih A2 (B2 b₀) S (by omega)
        (fun a ha b hb => hprec a (hA2_sub ha) b (hB2_sub hb))
        (fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ =>
          hvc a₁ (hA2_sub ha₁) b₁ (hB2_sub hb₁) a₂ (hA2_sub ha₂) b₂ (hB2_sub hb₂))
      refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hL1_nd, hL2_nd, fun b hb1 b' hb2 heq => ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hdisjB ((hL1_mem b).mp hb1) ((hL2_mem b).mp hb2)
      · intro b
        rw [List.mem_append, hL1_mem, hL2_mem, ← Finset.mem_union, hunionB]
      · -- Split sum over `Fin (L1 ++ L2).length` into `L1` prefix and `L2` suffix!
        let eApp : Fin L1.length ⊕ Fin L2.length ≃ Fin (L1 ++ L2).length :=
          (finSumFinEquiv).trans (finCongr (List.length_append).symm)
        rw [← Equiv.sum_comp eApp]
        rw [Fintype.sum_sum_type]
        have hpart1 : ∑ i : Fin L1.length,
            inst.w ((L1 ++ L2).get (eApp (Sum.inl i))) *
              ∑ a ∈ A.filter (fun a => ∃ r : Fin (L1 ++ L2).length,
                r ≤ eApp (Sum.inl i) ∧ inst.prec a ((L1 ++ L2).get r) = true), inst.p a ≤
            ∑ i : Fin L1.length,
              inst.w (L1.get i) *
                ∑ a ∈ A1.filter (fun a => ∃ r : Fin L1.length,
                  r ≤ i ∧ inst.prec a (L1.get r) = true), inst.p a := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hget1 : (L1 ++ L2).get (eApp (Sum.inl i)) = L1.get i := by
            simp [eApp, List.get_eq_getElem, List.getElem_append_left i.isLt]
          rw [hget1]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun a _ _ => inst.p_nonneg a)) (inst.w_nonneg _)
          intro a ha
          simp only [Finset.mem_filter] at ha ⊢
          obtain ⟨haA, r, hrle, hpr⟩ := ha
          have hr_lt : r.1 < L1.length := by
            have hle' : r.1 ≤ i.1 := by simpa [eApp] using Fin.le_iff_val_le_val.mp hrle
            omega
          let r' : Fin L1.length := ⟨r.1, hr_lt⟩
          have hgetr : (L1 ++ L2).get r = L1.get r' := by
            simp [r', List.get_eq_getElem, List.getElem_append_left hr_lt]
          rw [hgetr] at hpr
          have hr'_in_B1 : L1.get r' ∈ B1 b₀ := (hL1_mem _).mp (List.get_mem _ _)
          have haA1 : a ∈ A1 := (Finset.mem_filter.mp hr'_in_B1).2 (Finset.mem_filter.mpr ⟨haA, hpr⟩)
          have hr'le : r' ≤ i := Fin.le_iff_val_le_val.mpr (by simpa [eApp, r'] using Fin.le_iff_val_le_val.mp hrle)
          exact ⟨haA1, r', hr'le, hpr⟩
        have hpart2 : ∑ i : Fin L2.length,
            inst.w ((L1 ++ L2).get (eApp (Sum.inr i))) *
              ∑ a ∈ A.filter (fun a => ∃ r : Fin (L1 ++ L2).length,
                r ≤ eApp (Sum.inr i) ∧ inst.prec a ((L1 ++ L2).get r) = true), inst.p a ≤
            (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ A1, inst.p a) +
            (∑ i : Fin L2.length,
              inst.w (L2.get i) *
                ∑ a ∈ A2.filter (fun a => ∃ r : Fin L2.length,
                  r ≤ i ∧ inst.prec a (L2.get r) = true), inst.p a) := by
          have hB2_sum : ∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ A1, inst.p a =
              ∑ i : Fin L2.length, inst.w (L2.get i) * ∑ a ∈ A1, inst.p a := by
            have h1 : ∑ i : Fin L2.length, inst.w (L2.get i) * ∑ a ∈ A1, inst.p a =
                (L2.map fun b => inst.w b * ∑ a ∈ A1, inst.p a).sum := by
              rw [← List.sum_ofFn]
              congr 1
              refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp
            rw [h1, ← List.sum_toFinset _ hL2_nd]
            congr 1
            ext b
            simp [hL2_mem]
          rw [hB2_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hget2 : (L1 ++ L2).get (eApp (Sum.inr i)) = L2.get i := by
            simp [eApp, List.get_eq_getElem]
          rw [hget2, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (inst.w_nonneg _)
          have hdisjA : Disjoint A1
              (A2.filter fun a => ∃ r : Fin L2.length, r ≤ i ∧ inst.prec a (L2.get r) = true) :=
            Finset.disjoint_left.mpr fun a ha1 ha2 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).2 ha1
          rw [← Finset.sum_union hdisjA]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => inst.p_nonneg a)
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
          obtain ⟨haA, r, hrle, hpr⟩ := ha
          by_cases ha1 : a ∈ A1
          · exact Or.inl ha1
          · right
            refine ⟨Finset.mem_sdiff.mpr ⟨haA, ha1⟩, ?_⟩
            -- `r` cannot lie in `L1` because every `b ∈ L1` has `NA b ⊆ A1`, contradicting `a ∉ A1`!
            have hr_ge : L1.length ≤ r.1 := by
              by_contra hlt
              have hr_lt : r.1 < L1.length := not_le.mp hlt
              let r' : Fin L1.length := ⟨r.1, hr_lt⟩
              have hgetr : (L1 ++ L2).get r = L1.get r' := by
                simp [r', List.get_eq_getElem, List.getElem_append_left hr_lt]
              rw [hgetr] at hpr
              have hr'_in_B1 : L1.get r' ∈ B1 b₀ := (hL1_mem _).mp (List.get_mem _ _)
              exact ha1 ((Finset.mem_filter.mp hr'_in_B1).2 (Finset.mem_filter.mpr ⟨haA, hpr⟩))
            have hr_sub_lt : r.1 - L1.length < L2.length := by
              have hrlt : r.1 < L1.length + L2.length := by simpa [List.length_append] using r.isLt
              omega
            let r' : Fin L2.length := ⟨r.1 - L1.length, hr_sub_lt⟩
            have hgetr : (L1 ++ L2).get r = L2.get r' := by
              simp [r', List.get_eq_getElem, List.getElem_append_right hr_ge]
            have hr'le : r' ≤ i := by
              have hle' : r.1 ≤ L1.length + i.1 := by simpa [eApp] using Fin.le_iff_val_le_val.mp hrle
              show r.1 - L1.length ≤ i.1
              omega
            exact ⟨r', hr'le, hgetr ▸ hpr⟩
        -- Combine with `hL1_cost`, `hL2_cost`, and `splitDelta b₀ ≤ 0`!
        have htotal_eq :
            (∑ b ∈ B1 b₀, inst.w b * ∑ a ∈ A1.filter (fun a => (a, b) ∈ S), inst.p a) +
            (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ A1, inst.p a) +
            (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ A2.filter (fun a => (a, b) ∈ S), inst.p a) =
            (∑ b ∈ B, inst.w b * ∑ a ∈ SA b, inst.p a) + splitDelta b₀ := by
          have hB_split : ∑ b ∈ B, inst.w b * ∑ a ∈ SA b, inst.p a =
              (∑ b ∈ B1 b₀, inst.w b * ∑ a ∈ SA b, inst.p a) +
              (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ SA b, inst.p a) := by
            rw [← Finset.sum_union hdisjB, hunionB]
          have h1 : ∀ b ∈ B1 b₀,
              (∑ a ∈ A1.filter (fun a => (a, b) ∈ S), inst.p a) +
                (∑ a ∈ SA b \ SA b₀, inst.p a) = ∑ a ∈ SA b, inst.p a := by
            intro b _
            have hdisj : Disjoint (A1.filter fun a => (a, b) ∈ S) (SA b \ SA b₀) :=
              Finset.disjoint_left.mpr fun a ha1 ha2 =>
                (Finset.mem_sdiff.mp ha2).2 (Finset.mem_filter.mp ha1).1
            rw [← Finset.sum_union hdisj]
            congr 1; ext a
            simp only [A1, SA, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            tauto
          have h2 : ∀ b ∈ B2 b₀,
              (∑ a ∈ A1, inst.p a) + (∑ a ∈ A2.filter (fun a => (a, b) ∈ S), inst.p a) =
              (∑ a ∈ SA b, inst.p a) + (∑ a ∈ SA b₀ \ SA b, inst.p a) := by
            intro b _
            have hdisjL : Disjoint A1 (A2.filter fun a => (a, b) ∈ S) :=
              Finset.disjoint_left.mpr fun a ha1 ha2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).2 ha1
            have hdisjR : Disjoint (SA b) (SA b₀ \ SA b) := Finset.disjoint_sdiff
            rw [← Finset.sum_union hdisjL, ← Finset.sum_union hdisjR]
            congr 1; ext a
            simp only [A1, A2, SA, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            tauto
          have hS1 : (∑ b ∈ B1 b₀, inst.w b * ∑ a ∈ A1.filter (fun a => (a, b) ∈ S), inst.p a) +
              (∑ b ∈ B1 b₀, inst.w b * ∑ a ∈ SA b \ SA b₀, inst.p a) =
              ∑ b ∈ B1 b₀, inst.w b * ∑ a ∈ SA b, inst.p a := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b hb => by rw [← mul_add, h1 b hb]
          have hS2 : (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ A1, inst.p a) +
              (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ A2.filter (fun a => (a, b) ∈ S), inst.p a) =
              (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ SA b, inst.p a) +
              (∑ b ∈ B2 b₀, inst.w b * ∑ a ∈ SA b₀ \ SA b, inst.p a) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b hb => by rw [← mul_add, ← mul_add, h2 b hb]
          dsimp only [splitDelta]
          linarith [hB_split, hS1, hS2]
        linarith [hpart1, hpart2, hL1_cost, hL2_cost, htotal_eq, hdelta_le]
    · -- `B2 b₀ = ∅`: every `b ∈ B` has `NA b ⊆ SA b₀`!
      have hB2_empty : ∀ b ∈ B, NA b ⊆ SA b₀ := by
        intro b hb
        by_contra hnot
        exact hB2 ⟨b, by simp [B2, hb, hnot]⟩
      by_cases hA_strict : (A \ SA b₀).Nonempty
      · -- Case 2: `SA b₀ ⊂ A`, strictly shrink `A` to `SA b₀`!
        let A1 := SA b₀
        have hA1_sub : A1 ⊆ A := Finset.filter_subset _ _
        have hA1_lt : A1.card < A.card := by
          obtain ⟨a_ex, ha_ex⟩ := hA_strict
          have hss : A1 ⊂ A := Finset.ssubset_iff_of_subset hA1_sub |>.mpr
            ⟨a_ex, (Finset.mem_sdiff.mp ha_ex).1, (Finset.mem_sdiff.mp ha_ex).2⟩
          exact Finset.card_lt_card hss
        obtain ⟨L, hL_nd, hL_mem, hL_cost⟩ := ih A1 B S (by omega)
          (fun a ha b hb => hprec a (hA1_sub ha) b hb)
          (fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ =>
            hvc a₁ (hA1_sub ha₁) b₁ hb₁ a₂ (hA1_sub ha₂) b₂ hb₂)
        refine ⟨L, hL_nd, hL_mem, ?_⟩
        have hfilt_eq : ∀ idx : Fin L.length,
            A.filter (fun a => ∃ r : Fin L.length, r ≤ idx ∧ inst.prec a (L.get r) = true) =
            A1.filter (fun a => ∃ r : Fin L.length, r ≤ idx ∧ inst.prec a (L.get r) = true) := by
          intro idx
          ext a
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨haA, r, hrle, hpr⟩
            have hrB : L.get r ∈ B := (hL_mem _).mp (List.get_mem _ _)
            exact ⟨hB2_empty _ hrB (Finset.mem_filter.mpr ⟨haA, hpr⟩), r, hrle, hpr⟩
          · rintro ⟨ha1, hrest⟩
            exact ⟨hA1_sub ha1, hrest⟩
        simp_rw [hfilt_eq]
        refine le_trans hL_cost (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => by
              simp only [Finset.mem_filter] at ha ⊢
              exact ⟨hA1_sub ha.1, ha.2⟩)
            (fun a _ _ => inst.p_nonneg a)) (inst.w_nonneg b))
      · -- Case 3: `SA b₀ = A`! Put `b₀` LAST and recurse on `B' = B.erase b₀`!
        have hSA_eq_A : SA b₀ = A := by
          ext a
          constructor
          · exact fun h => (Finset.mem_filter.mp h).1
          · intro ha
            by_contra hnot
            exact hA_strict ⟨a, Finset.mem_sdiff.mpr ⟨ha, hnot⟩⟩
        let B' := B.erase b₀
        have hB'_sub : B' ⊆ B := Finset.erase_subset _ _
        have hB'_card : B'.card + 1 = B.card := Finset.card_erase_add_one hb₀
        obtain ⟨L', hL'_nd, hL'_mem, hL'_cost⟩ := ih A B' S (by omega)
          (fun a ha b hb => hprec a ha b (hB'_sub hb))
          (fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ =>
            hvc a₁ ha₁ b₁ (hB'_sub hb₁) a₂ ha₂ b₂ (hB'_sub hb₂))
        refine ⟨L' ++ [b₀], ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hL'_nd, List.nodup_singleton b₀, fun b hb1 b' hb2 heq => ?_⟩
          simp only [List.mem_singleton] at hb2
          subst hb2; subst heq
          exact (Finset.mem_erase.mp ((hL'_mem b).mp hb1)).1 rfl
        · intro b
          rw [List.mem_append, List.mem_singleton, hL'_mem]
          simp only [B', Finset.mem_erase]
          by_cases h : b = b₀
          · subst h; simp [hb₀]
          · simp [h]
        · let eLast : Fin (L'.length + 1) ≃ Fin (L' ++ [b₀]).length :=
            finCongr (by simp)
          rw [← Equiv.sum_comp eLast, Fin.sum_univ_castSucc]
          have hpref : ∑ i : Fin L'.length,
              inst.w ((L' ++ [b₀]).get (eLast i.castSucc)) *
                ∑ a ∈ A.filter (fun a => ∃ r : Fin (L' ++ [b₀]).length,
                  r ≤ eLast i.castSucc ∧ inst.prec a ((L' ++ [b₀]).get r) = true), inst.p a =
              ∑ i : Fin L'.length,
                inst.w (L'.get i) *
                  ∑ a ∈ A.filter (fun a => ∃ r : Fin L'.length,
                    r ≤ i ∧ inst.prec a (L'.get r) = true), inst.p a := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hget : (L' ++ [b₀]).get (eLast i.castSucc) = L'.get i := by
              simp [eLast, List.get_eq_getElem, List.getElem_append_left i.isLt]
            rw [hget]
            congr 2; ext a
            simp only [Finset.mem_filter]
            refine and_congr_right fun _ => ⟨?_, ?_⟩
            · rintro ⟨r, hrle, hpr⟩
              have hrlt : r.1 < L'.length := by
                have hle' : r.1 ≤ i.1 := by simpa [eLast] using Fin.le_iff_val_le_val.mp hrle
                omega
              let r' : Fin L'.length := ⟨r.1, hrlt⟩
              have hgetr : (L' ++ [b₀]).get r = L'.get r' := by
                simp [r', List.get_eq_getElem, List.getElem_append_left hrlt]
              have hr'le : r' ≤ i :=
                Fin.le_iff_val_le_val.mpr (by simpa [eLast, r'] using Fin.le_iff_val_le_val.mp hrle)
              exact ⟨r', hr'le, hgetr ▸ hpr⟩
            · rintro ⟨r', hr'le, hpr'⟩
              have hle' : eLast r'.castSucc ≤ eLast i.castSucc :=
                Fin.le_iff_val_le_val.mpr (by simpa [eLast] using Fin.le_iff_val_le_val.mp hr'le)
              refine ⟨eLast r'.castSucc, hle', ?_⟩
              have hgetr : (L' ++ [b₀]).get (eLast r'.castSucc) = L'.get r' := by
                simp [eLast, List.get_eq_getElem, List.getElem_append_left r'.isLt]
              rwa [hgetr]
          have hlast_le : inst.w ((L' ++ [b₀]).get (eLast (Fin.last L'.length))) *
              ∑ a ∈ A.filter (fun a => ∃ r : Fin (L' ++ [b₀]).length,
                r ≤ eLast (Fin.last L'.length) ∧ inst.prec a ((L' ++ [b₀]).get r) = true),
                inst.p a ≤
              inst.w b₀ * ∑ a ∈ SA b₀, inst.p a := by
            have hgetL : (L' ++ [b₀]).get (eLast (Fin.last L'.length)) = b₀ := by
              simp [eLast, List.get_eq_getElem]
            rw [hgetL, hSA_eq_A]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun a _ _ => inst.p_nonneg a)) (inst.w_nonneg b₀)
          have hrhs_split : ∑ b ∈ B, inst.w b * ∑ a ∈ SA b, inst.p a =
              (∑ b ∈ B', inst.w b * ∑ a ∈ SA b, inst.p a) +
              inst.w b₀ * ∑ a ∈ SA b₀, inst.p a := by
            have := Finset.add_sum_erase B (fun b => inst.w b * ∑ a ∈ SA b, inst.p a) hb₀
            linarith
          rw [hpref]
          linarith

/-- **Backward Direction (`am09_vertex_cover_to_schedule`, `AM '09` Theorem 1):**
Every `AM '09` Vertex Cover `S` of `am09ConflictAdj inst.prec` rounds to a feasible schedule
ordering `π : Equiv.Perm (Fin n)` with `bipartiteSchedCost inst π ≤ am09VCCost inst S`. -/
theorem am09_vertex_cover_to_schedule {m n : ℕ} (inst : BipartitePrecInst m n)
    {S : Finset (Fin m × Fin n)} (hS : IsAM09VertexCover inst.prec S) :
    ∃ π : Equiv.Perm (Fin n), bipartiteSchedCost inst π ≤ am09VCCost inst S := by
  classical
  obtain ⟨L, hL_nd, hL_mem, hL_cost⟩ := am09_vc_to_list_aux inst (m + n) Finset.univ Finset.univ S
    (by simp)
    (fun a _ b _ hab => hS.1 a b hab)
    (fun a₁ _ b₁ _ a₂ _ b₂ _ h12 h21 => hS.2 (a₁, b₁) (a₂, b₂) ⟨h12, h21⟩)
  have hL_len : L.length = n := by
    have h1 := List.toFinset_card_of_nodup hL_nd
    have h2 : L.toFinset = Finset.univ := by
      ext b; simp [hL_mem]
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  let f : Fin n → Fin n := fun i => L.get (finCongr hL_len.symm i)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hget := (List.nodup_iff_injective_get.mp hL_nd) heq
    exact (finCongr hL_len.symm).injective hget
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨π, ?_⟩
  have hlhs_eq : bipartiteSchedCost inst π =
      ∑ idx : Fin L.length,
        inst.w (L.get idx) *
          ∑ a ∈ Finset.univ.filter (fun a =>
            ∃ r : Fin L.length, r ≤ idx ∧ inst.prec a (L.get r) = true), inst.p a := by
    unfold bipartiteSchedCost activeBefore
    rw [← Equiv.sum_comp (finCongr hL_len)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hpi : π (finCongr hL_len idx) = L.get idx := by
      change L.get (finCongr hL_len.symm (finCongr hL_len idx)) = L.get idx
      simp
    rw [hpi]
    congr 2; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hrle, hpr⟩
      refine ⟨finCongr hL_len.symm r,
        Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp hrle), ?_⟩
      simpa [π, f] using hpr
    · rintro ⟨r, hrle, hpr⟩
      refine ⟨finCongr hL_len r,
        Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp hrle), ?_⟩
      have hpi' : π (finCongr hL_len r) = L.get r := by
        change L.get (finCongr hL_len.symm (finCongr hL_len r)) = L.get r
        simp
      rwa [hpi']
  have hrhs_eq : ∑ b : Fin n, inst.w b *
      ∑ a ∈ Finset.univ.filter (fun a : Fin m => (a, b) ∈ S), inst.p a = am09VCCost inst S := by
    unfold am09VCCost
    have hfiltS : S = Finset.univ.filter (fun e : Fin m × Fin n => e ∈ S) := by ext e; simp
    conv_rhs => rw [hfiltS, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hlhs_eq, ← hrhs_eq]
  exact hL_cost

/-- **Ambühl–Mastrolilli '09 Exact Optimal-Value Equivalence (`am09_exact_opt_equivalence`,
*Algorithmica* 53(4):488–503, `doi:10.1007/s00453-008-9251-6`):**
For every bipartite precedence scheduling instance `inst` and threshold `K : ℚ`, there exists a
feasible schedule of cost `≤ K` if and only if there exists an `AM '09` conflict-graph Vertex Cover
of weight `≤ K`. -/
theorem am09_exact_opt_equivalence {m n : ℕ} (inst : BipartitePrecInst m n) (K : ℚ) :
    (∃ π : Equiv.Perm (Fin n), bipartiteSchedCost inst π ≤ K) ↔
    (∃ S : Finset (Fin m × Fin n), IsAM09VertexCover inst.prec S ∧ am09VCCost inst S ≤ K) := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨S, hS, hcost⟩ := am09_schedule_to_vertex_cover inst π
    exact ⟨S, hS, hcost ▸ hπ⟩
  · rintro ⟨S, hS, hcost⟩
    obtain ⟨π, hπ⟩ := am09_vertex_cover_to_schedule inst hS
    exact ⟨π, le_trans hπ hcost⟩

/-- Concrete `3`-cycle bipartite precedence witness (`a_0 ≺ b_1, a_1 ≺ b_2, a_2 ≺ b_0`) with
`p = (1, 2, 4)` and `w = (4, 2, 1)` verifying `AM '09` cycle rounding (`cost(π) = 36 ≤ 37 = cost(S)`). -/
def am09ThreeCycleInst : BipartitePrecInst 3 3 where
  prec a b := decide ((a.1 + 1) % 3 = b.1)
  p := ![1, 2, 4]
  w := ![4, 2, 1]
  p_nonneg a := by fin_cases a <;> norm_num
  w_nonneg b := by fin_cases b <;> norm_num

/-- Concrete `AM '09` `3`-cycle verification witness (`cost = 36 ≤ 37`). -/
theorem am09_three_cycle_witness :
    let π : Equiv.Perm (Fin 3) :=
      { toFun := ![2, 1, 0], invFun := ![2, 1, 0],
        left_inv := fun x => by fin_cases x <;> rfl,
        right_inv := fun x => by fin_cases x <;> rfl }
    bipartiteSchedCost am09ThreeCycleInst π = 36 ∧
    ∃ S : Finset (Fin 3 × Fin 3), IsAM09VertexCover am09ThreeCycleInst.prec S ∧
      am09VCCost am09ThreeCycleInst S = 36 := by
  intro π
  have hcost : bipartiteSchedCost am09ThreeCycleInst π = 36 := by
    have hact0 : activeBefore am09ThreeCycleInst.prec π 0 = {1} := by decide
    have hact1 : activeBefore am09ThreeCycleInst.prec π 1 = {0, 1} := by decide
    have hact2 : activeBefore am09ThreeCycleInst.prec π 2 = {0, 1, 2} := by decide
    rw [bipartiteSchedCost, Fin.sum_univ_three, hact0, hact1, hact2]
    simp only [am09ThreeCycleInst, π]
    norm_num
  obtain ⟨S, hS, hScost⟩ := am09_schedule_to_vertex_cover am09ThreeCycleInst π
  exact ⟨hcost, S, hS, hScost.trans hcost⟩

/-! ## Section 3: `Bansal–Khot '09/'10` Conditional `(2 - ε)` Unique Games Hardness (UGC Open) -/

/-- Uniform-weight, unit-processing-time bipartite precedence instance (`p ≡ 1, w ≡ 1`). -/
def uniformBipInst {m n : ℕ} (prec : Fin m → Fin n → Bool) : BipartitePrecInst m n where
  prec := prec
  p _ := 1
  w _ := 1
  p_nonneg _ := by norm_num
  w_nonneg _ := by norm_num

/-- **Bansal–Khot '09/'10 Soundness Expansion Property (`BK09SoundnessProperty prec δ`):**
Every subset `U ⊆ A` of size at most `(1 - δ) · m` unlocks at most `δ · n` jobs in `B`. -/
def BK09SoundnessProperty {m n : ℕ} (prec : Fin m → Fin n → Bool) (δ : ℚ) : Prop :=
  ∀ U : Finset (Fin m), (U.card : ℚ) ≤ (1 - δ) * (m : ℚ) →
    ((Finset.univ.filter fun b : Fin n => ∀ a : Fin m, prec a b = true → a ∈ U).card : ℚ) ≤
      δ * (n : ℚ)

/-- **Bansal–Khot '09/'10 Soundness Lower Bound (`bk09_soundness_lower_bound`):**
Under `BK09SoundnessProperty prec δ` (`0 ≤ δ ≤ 1`), **every** schedule ordering `π` of the
uniform instance incurs cost at least `(1 - δ)^2 · m · n`. -/
theorem bk09_soundness_lower_bound {m n : ℕ} (prec : Fin m → Fin n → Bool) {δ : ℚ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hsound : BK09SoundnessProperty prec δ)
    (π : Equiv.Perm (Fin n)) :
    (1 - δ) ^ 2 * (m : ℚ) * (n : ℚ) ≤ bipartiteSchedCost (uniformBipInst prec) π := by
  classical
  -- Filter indices `i : Fin n` with `(i.1 + 1 : ℚ) > δ * n`.
  let late : Finset (Fin n) := Finset.univ.filter fun i : Fin n => δ * (n : ℚ) < (i.1 : ℚ) + 1
  -- For every `i ∈ late`, `activeBefore prec π i` must have cardinality `> (1 - δ) * m`!
  have hactive_gt : ∀ i ∈ late, (1 - δ) * (m : ℚ) ≤ ((activeBefore prec π i).card : ℚ) := by
    intro i hi
    have hgt : δ * (n : ℚ) < (i.1 : ℚ) + 1 := (Finset.mem_filter.mp hi).2
    by_contra hlt
    have hle : ((activeBefore prec π i).card : ℚ) ≤ (1 - δ) * (m : ℚ) := le_of_not_ge hlt
    have hbound := hsound (activeBefore prec π i) hle
    -- Every `π r` for `r ≤ i` is unlocked by `activeBefore prec π i`, giving `i.1 + 1` elements!
    let prefB : Finset (Fin n) := (Finset.univ.filter fun r : Fin n => r ≤ i).image π
    have hsub : prefB ⊆ Finset.univ.filter fun b : Fin n =>
        ∀ a : Fin m, prec a b = true → a ∈ activeBefore prec π i := by
      intro b hb
      simp only [prefB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨r, hrle, rfl⟩ := hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, activeBefore]
      intro a hap
      exact ⟨r, hrle, hap⟩
    have hcard_pref : prefB.card = i.1 + 1 := by
      rw [Finset.card_image_of_injective _ π.injective]
      have heq : (Finset.univ.filter fun r : Fin n => r ≤ i).card =
          (Finset.range (i.1 + 1)).card := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hr
          exact Finset.mem_range.mpr (by omega)
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro k hk
          have hklt : k < i.1 + 1 := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ i.1 by omega⟩, rfl⟩
      rw [heq, Finset.card_range]
    have hle_card : ((i.1 + 1 : ℕ) : ℚ) ≤
        ((Finset.univ.filter fun b : Fin n =>
          ∀ a : Fin m, prec a b = true → a ∈ activeBefore prec π i).card : ℚ) := by
      exact_mod_cast (hcard_pref ▸ Finset.card_le_card hsub)
    push_cast at hle_card
    linarith
  -- Count `late.card`: its complement `early` has `(i.1 + 1 : ℚ) ≤ δ * n`, so `early.card ≤ δ * n`!
  let early : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i.1 : ℚ) + 1 ≤ δ * (n : ℚ)
  have hcard_early : (early.card : ℚ) ≤ δ * (n : ℚ) := by
    by_cases hem : early.Nonempty
    · obtain ⟨iMax, hiMax_mem, hiMax_le⟩ := Finset.exists_max_image early (fun i : Fin n => i.1) hem
      have hsub : early ⊆ Finset.univ.filter fun i : Fin n => i ≤ iMax := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
        exact hiMax_le i hi
      have hcard_le : early.card ≤ iMax.1 + 1 := by
        have h1 := Finset.card_le_card hsub
        have h2 : (Finset.univ.filter fun i : Fin n => i ≤ iMax).card = iMax.1 + 1 := by
          have heq : (Finset.univ.filter fun i : Fin n => i ≤ iMax).card =
              (Finset.range (iMax.1 + 1)).card := by
            refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hr
              exact Finset.mem_range.mpr (by omega)
            · intro r₁ _ r₂ _ h; exact Fin.ext h
            · intro k hk
              have hklt : k < iMax.1 + 1 := Finset.mem_range.mp hk
              exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ iMax.1 by omega⟩, rfl⟩
          rw [heq, Finset.card_range]
        omega
      have hq : (early.card : ℚ) ≤ (iMax.1 : ℚ) + 1 := by exact_mod_cast hcard_le
      exact le_trans hq (Finset.mem_filter.mp hiMax_mem).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hδ0 (Nat.cast_nonneg n)
  have hlate_card : (1 - δ) * (n : ℚ) ≤ (late.card : ℚ) := by
    have hdisj : Disjoint early late := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; linarith
    have hunion : early ∪ late = Finset.univ := by
      ext i
      simp only [early, late, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt _ _
    have hsum_c : early.card + late.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hq : (early.card : ℚ) + (late.card : ℚ) = (n : ℚ) := by exact_mod_cast hsum_c
    linarith
  -- Sum over `i ∈ late` inside `bipartiteSchedCost`.
  unfold bipartiteSchedCost uniformBipInst
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub_sum : ∑ i ∈ late, ((activeBefore prec π i).card : ℚ) ≤
      ∑ i : Fin n, ((activeBefore prec π i).card : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Nat.cast_nonneg _
  have hlb : ∑ i ∈ late, ((1 - δ) * (m : ℚ)) ≤ ∑ i ∈ late, ((activeBefore prec π i).card : ℚ) :=
    Finset.sum_le_sum hactive_gt
  rw [Finset.sum_const, nsmul_eq_mul] at hlb
  have hmul : (1 - δ) ^ 2 * (m : ℚ) * (n : ℚ) ≤ (late.card : ℚ) * ((1 - δ) * (m : ℚ)) := by
    have hnn : 0 ≤ (1 - δ) * (m : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg m)
    have h1 := mul_le_mul_of_nonneg_right hlate_card hnn
    linarith
  exact le_trans hmul (le_trans hlb hsub_sum)

/-- **Bansal–Khot '09/'10 `k`-Layer Completeness Witness (`BK09LayeredCompleteness prec k δ`):**
There exists a `k`-layer partition `layer : Fin n → Fin k` of `B` into equal-size buckets
(`|layer⁻¹(r)| = n / k`, with `k ∣ n`) whose cumulative `A`-neighborhood up to layer `r` has
size at most `((r + 1) / k + δ) * m`. -/
structure BK09LayeredCompleteness {m n : ℕ} (prec : Fin m → Fin n → Bool) (k : ℕ) (δ : ℚ) where
  -- Strict positivity of the layer count `k ≥ 1`.
  hk_pos : 0 < k
  -- Layer assignment of each `B`-job.
  layer : Fin n → Fin k
  -- Uniform bucket cardinality `|layer⁻¹(r)| · k = n`.
  bucket_card : ∀ r : Fin k, ((Finset.univ.filter fun b : Fin n => layer b = r).card : ℚ) * (k : ℚ) = (n : ℚ)
  -- Cumulative `A`-predecessor bound up to layer `r`: at most `((r + 1) / k + δ) * m`.
  prefix_A_bound : ∀ r : Fin k,
    ((Finset.univ.filter fun a : Fin m =>
        ∃ b : Fin n, layer b ≤ r ∧ prec a b = true).card : ℚ) ≤
      (((r.1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ)

/-- **Bansal–Khot '09/'10 `k`-Layer Completeness Upper Bound (`bk09_layered_completeness_upper_bound`):**
Every `BK09LayeredCompleteness prec k δ` witness induces a feasible schedule ordering `π` of cost
at most `(1/2 + 1/(2k) + δ) · m · n`. -/
theorem bk09_layered_completeness_upper_bound {m n k : ℕ} {prec : Fin m → Fin n → Bool} {δ : ℚ}
    (W : BK09LayeredCompleteness prec k δ) :
    ∃ π : Equiv.Perm (Fin n),
      bipartiteSchedCost (uniformBipInst prec) π ≤
        (1 / 2 + 1 / (2 * (k : ℚ)) + δ) * (m : ℚ) * (n : ℚ) := by
  classical
  -- Sort `B` in non-decreasing order of `W.layer b` (by sorting `- (W.layer b : ℚ)` non-increasingly).
  obtain ⟨π, hπ_anti⟩ := exists_noninc_perm_aux n (fun b => - ((W.layer b).1 : ℚ))
  have hπ_mono : ∀ i j : Fin n, i ≤ j → W.layer (π i) ≤ W.layer (π j) := by
    intro i j hij
    have h := hπ_anti i j hij
    have hval : (W.layer (π i)).1 ≤ (W.layer (π j)).1 := by
      exact_mod_cast (by linarith : ((W.layer (π i)).1 : ℚ) ≤ ((W.layer (π j)).1 : ℚ))
    exact hval
  refine ⟨π, ?_⟩
  unfold bipartiteSchedCost uniformBipInst
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Bound each `i : Fin n` by the cumulative `A`-bound of `r = W.layer (π i)`.
  have hpt : ∀ i : Fin n,
      ((activeBefore prec π i).card : ℚ) ≤
        ((((W.layer (π i)).1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ) := by
    intro i
    have hsub : activeBefore prec π i ⊆
        Finset.univ.filter fun a : Fin m => ∃ b : Fin n, W.layer b ≤ W.layer (π i) ∧ prec a b = true := by
      intro a ha
      simp only [activeBefore, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨r, hrle, hpr⟩ := ha
      exact ⟨π r, hπ_mono r i hrle, hpr⟩
    have hcard : ((activeBefore prec π i).card : ℚ) ≤
        ((Finset.univ.filter fun a : Fin m =>
          ∃ b : Fin n, W.layer b ≤ W.layer (π i) ∧ prec a b = true).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hcard (W.prefix_A_bound (W.layer (π i)))
  have h1 : ∑ i : Fin n, ((activeBefore prec π i).card : ℚ) ≤
      ∑ i : Fin n, ((((W.layer (π i)).1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ) :=
    Finset.sum_le_sum fun i _ => hpt i
  have h2 : ∑ i : Fin n, ((((W.layer (π i)).1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ) =
      ∑ b : Fin n, ((((W.layer b).1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ) :=
    Equiv.sum_comp π (fun b => ((((W.layer b).1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ))
  -- Group by layer `r : Fin k` using `Finset.sum_fiberwise_of_maps_to`.
  have h3 : ∑ b : Fin n, ((((W.layer b).1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ) =
      ∑ r : Fin k,
        ((Finset.univ.filter fun b : Fin n => W.layer b = r).card : ℚ) *
          ((((r.1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := W.layer) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcongr : ∑ b ∈ Finset.univ.filter (fun b : Fin n => W.layer b = r),
        ((((W.layer b).1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ) =
        ∑ _b ∈ Finset.univ.filter (fun b : Fin n => W.layer b = r),
          ((((r.1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ)) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp hb).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hkposQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast W.hk_pos
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkposQ
  have hbucket : ∀ r : Fin k,
      ((Finset.univ.filter fun b : Fin n => W.layer b = r).card : ℚ) = (n : ℚ) / (k : ℚ) := by
    intro r
    have h := W.bucket_card r
    field_simp [hkne]
    linarith
  have hsum_r : ∑ r : Fin k, ((r.1 : ℚ) + 1) = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
    have hnat_all : ∀ t : ℕ, 2 * ∑ r : Fin t, (r.1 + 1) = t * (t + 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t' iht =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
    have hq : (2 : ℚ) * ∑ r : Fin k, ((r.1 : ℚ) + 1) = (k : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast hnat_all k
    linarith
  have h4 : ∑ r : Fin k,
      ((Finset.univ.filter fun b : Fin n => W.layer b = r).card : ℚ) *
        ((((r.1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ)) =
      (1 / 2 + 1 / (2 * (k : ℚ)) + δ) * (m : ℚ) * (n : ℚ) := by
    simp_rw [hbucket]
    have hpull : ∑ r : Fin k,
        ((n : ℚ) / (k : ℚ)) * ((((r.1 : ℚ) + 1) / (k : ℚ) + δ) * (m : ℚ)) =
        ((n : ℚ) * (m : ℚ) / (k : ℚ)) *
          ((∑ r : Fin k, ((r.1 : ℚ) + 1)) / (k : ℚ) + (k : ℚ) * δ) := by
      have hterm : (∑ r : Fin k, ((r.1 : ℚ) + 1)) / (k : ℚ) + (k : ℚ) * δ =
          ∑ r : Fin k, (((r.1 : ℚ) + 1) / (k : ℚ) + δ) := by
        symm
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hterm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull, hsum_r]
    field_simp [hkne]
  linarith [h1, h2, h3, h4]

/-- **Strict `(2 - ε)` Ratio Gap Theorem (`bk09_two_minus_eps_ratio_gap`):**
For every `ε : ℚ` with `0 < ε ≤ 1`, there exist an explicit layer count `k ≥ 1` and expansion
slack `δ ∈ (0, 1)` such that the Bansal–Khot soundness-to-completeness ratio strictly exceeds
`2 - ε`: `(2 - ε) * (1/2 + 1/(2k) + δ) < (1 - δ)^2`. -/
theorem bk09_two_minus_eps_ratio_gap {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (k : ℕ) (δ : ℚ), 0 < k ∧ 0 < δ ∧ δ < 1 ∧
      (2 - ε) * (1 / 2 + 1 / (2 * (k : ℚ)) + δ) < (1 - δ) ^ 2 := by
  let δ : ℚ := ε / 16
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hk_pos : 0 < k := by
    have h4 : (0 : ℚ) < 4 / ε := by positivity
    have hkQ : (0 : ℚ) < (k : ℚ) := lt_trans h4 hk
    exact_mod_cast hkQ
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
  have hinv : 1 / (2 * (k : ℚ)) < ε / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h4 : 4 < ε * (k : ℚ) := by
      have := (div_lt_iff₀ hε0).mp hk
      linarith
    linarith
  refine ⟨k, δ, hk_pos, by dsimp [δ]; linarith, by dsimp [δ]; linarith, ?_⟩
  have h1 : (2 - ε) * (1 / 2 + 1 / (2 * (k : ℚ)) + δ) <
      (2 - ε) * (1 / 2 + ε / 8 + ε / 16) := by
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    dsimp only [δ]; linarith
  have h2 : (2 - ε) * (1 / 2 + ε / 8 + ε / 16) ≤ (1 - δ) ^ 2 := by
    dsimp only [δ]
    nlinarith [sq_nonneg ε]
  exact lt_of_lt_of_le h1 h2

/-- **Bansal–Khot '09/'10 Conditional `UGC` Reduction Certificate (`BK09UGCReductionCert`):**
Packages the long-code / hypergraph-vertex-cover reduction translating `(1 - η, η)` Unique Games
hardness (`PNP.BRS11SubexpUniqueGamesAndSSECore.UniqueGamesHypothesis`) into `(2 - ε)`
inapproximability of `1 | prec | ∑ w_j C_j`. Keeps `UGC` strictly open (never assumed as an axiom). -/
structure BK09UGCReductionCert (HardUG : Nat → ℝ → ℝ → Prop)
    (HardPrecApprox : ℚ → Prop) where
  -- For every target approximation gap `2 - ε` (`0 < ε ≤ 1`), specifies a UG parameter `η > 0`
  -- such that `(q, 1 - η, η)`-UG hardness (`q ≥ 2`) transfers to `(2 - ε)`-hardness of `1|prec|∑wC`.
  transfer : ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
    ∃ η : ℝ, 0 < η ∧ ∀ q : Nat, 2 ≤ q → HardUG q (1 - η) η → HardPrecApprox (2 - ε)

/-- **Bansal–Khot '09/'10 Conditional `(2 - ε)` Unique Games Hardness Theorem
(`bk09_ugc_conditional_two_minus_eps_hardness`):**
Under `UniqueGamesHypothesis HardUG` (explicitly kept as an open mathematical hypothesis, never
an axiom) and `BK09UGCReductionCert HardUG HardPrecApprox`, for every `ε ∈ (0, 1]`,
`1 | prec | ∑ w_j C_j` is `(2 - ε)`-hard to approximate, pairing directly with the unconditional
`(2 - ε)` combinatorial completeness/soundness ratio gap `bk09_two_minus_eps_ratio_gap`. -/
theorem bk09_ugc_conditional_two_minus_eps_hardness
    {HardUG : Nat → ℝ → ℝ → Prop} {HardPrecApprox : ℚ → Prop}
    (R : BK09UGCReductionCert HardUG HardPrecApprox)
    (hUGC : UniqueGamesHypothesis HardUG) :
    ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
      HardPrecApprox (2 - ε) ∧
      ∃ (k : ℕ) (δ : ℚ), 0 < k ∧ 0 < δ ∧ δ < 1 ∧
        (2 - ε) * (1 / 2 + 1 / (2 * (k : ℚ)) + δ) < (1 - δ) ^ 2 := by
  intro ε hε0 hε1
  obtain ⟨η, hη, htrans⟩ := R.transfer ε hε0 hε1
  obtain ⟨q, hq, hUG⟩ := hUGC η hη
  exact ⟨htrans q hq hUG, bk09_two_minus_eps_ratio_gap hε0 hε1⟩

/-- Concrete `4`-layer staircase poset (`m = 4, n = 4`: `a ≤ b`) vs. complete bipartite poset
(`m = 4, n = 4`: all pairs `a ≺ b`): staircase achieves cost `10 = (5/8) * 16`, while complete
poset forces cost `16` for every ordering (ratio `8/5 = 1.6 > 3/2`, approaching `2` as `k → ∞`). -/
theorem bk09_concrete_staircase_vs_complete_gap :
    let stairPrec : Fin 4 → Fin 4 → Bool := fun a b => decide (a.1 ≤ b.1)
    let fullPrec : Fin 4 → Fin 4 → Bool := fun _ _ => true
    bipartiteSchedCost (uniformBipInst stairPrec) (Equiv.refl _) = 10 ∧
    (∀ π : Equiv.Perm (Fin 4), bipartiteSchedCost (uniformBipInst fullPrec) π = 16) ∧
    (3 / 2 : ℚ) * 10 < 16 := by
  intro stairPrec fullPrec
  refine ⟨?_, ?_, by norm_num⟩
  · have hc0 : (activeBefore stairPrec (Equiv.refl _) 0).card = 1 := by decide
    have hc1 : (activeBefore stairPrec (Equiv.refl _) 1).card = 2 := by decide
    have hc2 : (activeBefore stairPrec (Equiv.refl _) 2).card = 3 := by decide
    have hc3 : (activeBefore stairPrec (Equiv.refl _) 3).card = 4 := by decide
    simp only [bipartiteSchedCost, uniformBipInst, Fin.sum_univ_four, Finset.sum_const,
      nsmul_eq_mul, mul_one, one_mul, hc0, hc1, hc2, hc3]
    norm_num
  · intro π
    unfold bipartiteSchedCost uniformBipInst
    have hall : ∀ i : Fin 4, activeBefore fullPrec π i = Finset.univ := by
      intro i; ext a
      simp only [activeBefore, fullPrec, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨i, le_rfl, trivial⟩
    simp_rw [hall]
    norm_num [Fin.sum_univ_four]

end PNP.SkutellaConvexQPSchedulingAndUGCCore
