/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Krajicek97MonotoneFeasInterpCore
import PNP.CanonicalPairsInterpolationBridge
import PNP.BDGMPAC0FregeNonInterpAndNonAutom

/-!
# Krajíček (1997) Exponential Semantic-Proof Lower Bounds & Bounded-Arithmetic Independence

This module formalizes Sections 6–9 of Jan Krajíček,
*Interpolation Theorems, Lower Bounds for Proof Systems, and Independence Results for Bounded
Arithmetic*, *The Journal of Symbolic Logic* 62(2):457–486, 1997 (`doi:10.2307/2275541`),
combining the monotone circuit and monotone formula feasible-interpolation compilers of
`PNP.Krajicek97MonotoneFeasInterpCore` with the published Alon–Boppana monotone `Clique–Coloring`
lower bound (`PNP.AlonBoppanaSunflowerApproxCore`) and published cryptographic non-interpolation
barriers (`PNP.BDGMPAC0FregeNonInterpAndNonAutom`, `PNP.CanonicalPairsInterpolationBridge`,
`PNP.BoundedDepthFregeAndInterpolation`).

## Main Results

1. **Clique–Coloring Monotonicity & Zero-Bit Leaf Resolution (Section 1):**
   * `cliqueColoringSplitCNF_zNegOnlyInB`: shared edge variables occur strictly negatively in the
     coloring half `B` (complementing `cliqueColoringSplitCNF_zPosOnlyInA`).
   * `cliqueColoringSplitCNF_clausesA_posZ_le_one` and
     `cliqueColoring_clausal_zero_bit_leaf_resolver`: every clique clause in `A` contains at most
     one positive edge literal, yielding a `0`-bit monotone Karchmer–Wigderson leaf resolver.
   * `krajicek97_clique_coloring_monotone_lb`: every `MonotoneCircuit (n * n)` separating the
     `SplitPred` halves of `cliqueColoringSplitCNF n (t ^ 2 + 1)` at `n ≥ abVertexThreshold t`
     has size at least `2 ^ t = 2 ^ Ω((n / log² n) ^ (1 / 6))`.

2. **Theorem 1 — Unconditional Exponential & Super-Polynomial Lower Bounds on `Clique–Coloring`
   (Section 2):**
   * `krajicek97_resolution_clique_coloring_exp_lb` &
     `krajicek97_resolution_clique_coloring_superpoly_lb`: `2 ^ t ≤ 2 * π.size` for every DAG
     Resolution refutation.
   * `krajicek97_cpStar_radius_clique_coloring_exp_lb`,
     `krajicek97_cpStar_clique_coloring_exp_lb`, and
     `krajicek97_cpStar_clique_coloring_superpoly_lb`: exponential and super-polynomial lower
     bounds for small-weight Cutting Planes (`CP*`) via Boolean monotone circuits (without needing
     real monotone circuits).
   * `krajicek97_step_comm_semantic_clique_coloring_exp_lb`,
     `krajicek97_general_comm_semantic_clique_coloring_exp_lb`,
     `krajicek97_clausal_comm_semantic_clique_coloring_exp_lb`, and
     `krajicek97_general_comm_semantic_clique_coloring_superpoly_lb`: simultaneous exponential and
     super-polynomial lower bounds ruling out all short low-communication semantic proof systems.
   * `krajicek97_tree_semantic_clique_coloring_depth_lb`: `t < 4 * c * (Nat.log 2 τ.size + 1) + c_ax`
     for every tree-like `c`-bit semantic refutation of `Clique–Coloring`.

3. **Theorem 2 — Bounded-Arithmetic Interpolation & Independence Bridge (Section 3):**
   * `MonotoneDisjointFamily`, `BoundedArithTheory`, and `HasBoundedCommTranslation`: abstract
     propositional translation from provable disjointness in a bounded-arithmetic theory `T` into
     polynomial-size, `O(log N)`-bit semantic proofs (with concrete Resolution and `CP*`
     specializations).
   * `krajicek97_bounded_arith_monotone_independence` and
     `krajicek97_bounded_arith_cannot_prove_clique_coloring`: any theory possessing such a
     translation cannot prove `Clique–Coloring` disjointness (nor any disjoint `NP` family
     requiring super-polynomial monotone circuits).

4. **Theorem 3 — Explicit Contrast with Non-Interpolating Systems (Section 4):**
   * `krajicek97_interpolation_landscape_contrast`: juxtaposes unconditional feasible
     interpolation for Resolution, `CP*`, and low-communication semantic proofs against published
     conditional cryptographic non-interpolation and non-automatability barriers for `AC⁰`-Frege,
     `NC¹`-Frege, Tree-Frege, DAG-Frege, and Frege/Extended Frege.
-/

namespace PNP.Krajicek97SemanticProofLBTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.Krajicek97CommInterpCore
open PNP.Krajicek97MonotoneFeasInterpCore
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing (PolySeparableDisjointPair)
open PNP.FregeTreeAndLogDepth (dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.WeakAutomatabilityAndReflectionCore (WeaklyAutomatable SizeSimulates)
open PNP.CanonicalPairsInterpolationBridge
open PNP.BDGMPAC0FregeNonInterpAndNonAutom
open PNP.BonetPitassiRazFregeBarrier

/-! ## Section 1: `Clique–Coloring` Monotonicity, Leaf Resolution & Alon–Boppana Bridge -/

private theorem isVarZ_splitVarY_false {nA nB nZ : Nat} (j : Fin nB) :
    isVarZ nA nB nZ (splitVarY nA nB nZ j) = false := by
  dsimp only [isVarZ, splitVarY]
  exact decide_eq_false (by omega)

/-- Shared edge variables `z_{u, v}` occur strictly negatively in the coloring half
`(cliqueColoringSplitCNF n k).clausesB` (complementing `cliqueColoringSplitCNF_zPosOnlyInA`). -/
theorem cliqueColoringSplitCNF_zNegOnlyInB (n k : Nat) :
    splitCNF_zNegOnlyInB (cliqueColoringSplitCNF n k) := by
  intro c hc l hl hz
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hl
    rw [isVarZ_splitVarY_false] at hz
    cases hz
  · simp only [ccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    split_ifs at hmem with huv
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> rfl
    · cases hmem

private theorem clausePosZVars_eq_nil_of_no_z {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (h : ∀ l ∈ c, l.var.val < nA + nB) : clausePosZVars c = [] := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      have hl : ¬(nA + nB ≤ l.var.val) := by
        have := h l List.mem_cons_self; omega
      dsimp only [clausePosZVars, List.filterMap]
      simp only [hl, ↓reduceDIte]
      exact ih fun l' hl' => h l' (List.mem_cons_of_mem l hl')

/-- Every clique clause `c ∈ (cliqueColoringSplitCNF n k).clausesA` contains at most one positive
shared edge variable `z_{u, v}` (`0` in `ccClausesA1`/`ccClausesA2`, and `1` in `ccClausesA3`). -/
theorem cliqueColoringSplitCNF_clausesA_posZ_le_one (n k : Nat) :
    ∀ c ∈ (cliqueColoringSplitCNF n k).clausesA, (clausePosZVars c).length ≤ 1 := by
  intro c hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      have hnil : clausePosZVars
          ((List.finRange n).map fun u =>
            ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u), true⟩) = [] := by
        apply clausePosZVars_eq_nil_of_no_z
        intro l hl
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
        dsimp only [splitVarX]; omega
      rw [hnil]; exact Nat.zero_le 1
    · simp only [ccClausesA2, List.mem_flatMap] at h2
      obtain ⟨a, _, b, _, hmem⟩ := h2
      split_ifs at hmem with hab
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
        have hnil : clausePosZVars
            [⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u), false⟩,
             ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k b u), false⟩] = [] := by
          apply clausePosZVars_eq_nil_of_no_z
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> (dsimp only [splitVarX]; omega)
        rw [hnil]; exact Nat.zero_le 1
      · cases hmem
  · simp only [ccClausesA3, List.mem_flatMap] at h3
    obtain ⟨a, _, b, _, hmem1⟩ := h3
    split_ifs at hmem1 with hab
    · simp only [List.mem_flatMap] at hmem1
      obtain ⟨u, _, v, _, hmem2⟩ := hmem1
      split_ifs at hmem2 with huv
      · simp only [List.mem_singleton] at hmem2
        subst hmem2
        dsimp only [clausePosZVars, List.filterMap, splitVarX, splitVarZ]
        have h1 : ¬(k * n + n * (k - 1) ≤ (cliqueSlotVar n k a u).val) := by
          have := (cliqueSlotVar n k a u).isLt; omega
        have h2 : ¬(k * n + n * (k - 1) ≤ (cliqueSlotVar n k b v).val) := by
          have := (cliqueSlotVar n k b v).isLt; omega
        have h3 : k * n + n * (k - 1) ≤ k * n + n * (k - 1) + (edgeVar n u v).val := by omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, List.length_singleton]
        exact Nat.le_refl 1
      · cases hmem2
    · cases hmem1

/-- Every clique axiom clause of `cliqueColoringSplitCNF n k` (`0 < n`) possesses a **`0`-bit**
monotone Karchmer–Wigderson leaf resolver: because at most one positive `z`-literal appears in
each `A`-clause, Alice needs zero communication bits at the leaf. -/
theorem cliqueColoring_clausal_zero_bit_leaf_resolver (n k : Nat) (hn : 0 < n)
    {c : Clause (ccTotalVars n k)} (hc : c ∈ (cliqueColoringSplitCNF n k).clausesA) :
    HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n k)) (clauseSemLine c) 0 := by
  have hle : (clausePosZVars c).length ≤ 1 := cliqueColoringSplitCNF_clausesA_posZ_le_one n k c hc
  have hclog : Nat.clog 2 (clausePosZVars c).length = 0 := by
    have h0 : Nat.clog 2 (clausePosZVars c).length ≤ Nat.clog 2 1 := Nat.clog_mono_right 2 hle
    have h1 : Nat.clog 2 1 = 0 := by decide
    omega
  have hres := splitCNF_clause_hasMonoKWLeafResolver (cliqueColoringSplitCNF n k)
    (cliqueColoringSplitCNF_zPosOnlyInA n k) (Nat.mul_pos hn hn) hc
  rwa [hclog] at hres

/-- Separating the `SplitPred` halves `U_A` and `V_B` of `cliqueColoringSplitCNF n k` implies
graph-level separation `SeparatesCliqueSColoring n k (k - 1)`. -/
theorem separatesCliqueSColoring_of_splitPred_sep {n k : Nat} {I : MonotoneCircuit (n * n)}
    (hU : ∀ p, (splitCNFToPred (cliqueColoringSplitCNF n k)).U p → I.eval p = true)
    (hV : ∀ p, (splitCNFToPred (cliqueColoringSplitCNF n k)).V p → I.eval p = false) :
    SeparatesCliqueSColoring n k (k - 1) I := by
  refine ⟨fun S hS => ?_, fun col => ?_⟩
  · exact hU (cliqueAssign S) (cliqueColoringSplitCNF_evalA_of_clique hS)
  · exact hV (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)

/-- **Sharp Alon–Boppana Monotone Lower Bound on `cliqueColoringSplitCNF`:**
For every `t ≥ 2` and `n ≥ abVertexThreshold t = 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2`, every
`MonotoneCircuit (n * n)` separating the `U_A` and `V_B` halves of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` has size at least `2 ^ t = 2 ^ Ω((n / log² n) ^ (1 / 6))`. -/
theorem krajicek97_clique_coloring_monotone_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n) {I : MonotoneCircuit (n * n)}
    (hU : ∀ p, (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))).U p → I.eval p = true)
    (hV : ∀ p, (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))).V p → I.eval p = false) :
    2 ^ t ≤ I.size := by
  have hsep : SeparatesCliqueSColoring n (t ^ 2 + 1) (t ^ 2) I := by
    have h := separatesCliqueSColoring_of_splitPred_sep hU hV
    simpa [Nat.add_sub_cancel] using h
  exact alon_boppana_clique_coloring_monotone_lb ht hn (Nat.le_refl _) hsep

/-! ## Section 2: Theorem 1 — Exponential & Super-Polynomial Lower Bounds on `Clique–Coloring` -/

/-- **Theorem 1a (Unconditional Exponential Resolution Lower Bound on `Clique–Coloring`):**
For `t ≥ 2` and `n ≥ abVertexThreshold t`, every DAG Resolution refutation `π` of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` satisfies `2 ^ t ≤ 2 * π.size`. -/
theorem krajicek97_resolution_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    (π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 2 * π.size := by
  obtain ⟨_, _, _, _, _, I, _, hsz, hU, hV⟩ :=
    krajicek_dagRes_to_commDAG (cliqueColoringSplitCNF n (t ^ 2 + 1))
      (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π
  exact Nat.le_trans (krajicek97_clique_coloring_monotone_lb ht hn hU hV) hsz

/-- **Theorem 1b (Unconditional Exponential `CP*` Lower Bound by Alice Partial-Sum Radius):**
For `t ≥ 2`, `n ≥ abVertexThreshold t`, and any Cutting Planes refutation `π` of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` with Alice partial-sum radius `R` (`CPAliceRadius π R`),
Krajíček's Boolean monotone circuit compiler yields
`2 ^ t ≤ π.size * (2 * (r + 1) * 2 ^ r + n * n)` where `r = Nat.clog 2 (3 * R + 1)`. -/
theorem krajicek97_cpStar_radius_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (R : Nat)
    (hR : CPAliceRadius (nA := (t ^ 2 + 1) * n) (nB := n * (t ^ 2 + 1 - 1)) (nZ := n * n) π R) :
    2 ^ t ≤ π.size * (2 * (Nat.clog 2 (3 * R + 1) + 1) * 2 ^ Nat.clog 2 (3 * R + 1) + n * n) := by
  obtain ⟨I, _, hsz, hU, hV⟩ :=
    krajicek_cpStar_monotone_circuit_of_radius (cliqueColoringSplitCNF n (t ^ 2 + 1))
      (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π R hR
  exact Nat.le_trans (krajicek97_clique_coloring_monotone_lb ht hn hU hV) hsz

/-- **Theorem 1c (Unconditional Exponential `CP*` Lower Bound by Max Coefficient Weight `W`):**
For `t ≥ 2`, `n ≥ abVertexThreshold t`, and any Cutting Planes refutation `π` of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` whose coefficients all lie in `[-W, W]`,
`2 ^ t ≤ π.size * (2 * (r + 1) * 2 ^ r + n * n)` where `r = Nat.clog 2 (3 * (W * ((t ^ 2 + 1) * n)) + 1)`
(hence `π.size ≥ 2 ^ t / O((W · n · k) · log(W · n · k) + n²)`). -/
theorem krajicek97_cpStar_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (W : Nat)
    (hW : ∀ (k : Nat), k < π.steps.length →
      ∀ v : Fin ((t ^ 2 + 1) * n + n * (t ^ 2 + 1 - 1) + n * n),
        -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
        ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int)) :
    2 ^ t ≤ π.size * (2 * (Nat.clog 2 (3 * (W * ((t ^ 2 + 1) * n)) + 1) + 1) *
      2 ^ Nat.clog 2 (3 * (W * ((t ^ 2 + 1) * n)) + 1) + n * n) := by
  obtain ⟨I, _, hsz, hU, hV⟩ :=
    krajicek_cpStar_monotone_circuit (cliqueColoringSplitCNF n (t ^ 2 + 1))
      (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π W hW
  exact Nat.le_trans (krajicek97_clique_coloring_monotone_lb ht hn hU hV) hsz

/-- **Theorem 1d (Unconditional Exponential Lower Bound for `c`-Bit Step-Communication Semantic
Proofs):** Every `SemanticProof` of `cliqueColoringSplitCNF n (t ^ 2 + 1)` equipped with a
`c`-bit `HasStepCommCost` satisfies `2 ^ t ≤ π.size * 2 ^ c`. -/
theorem krajicek97_step_comm_semantic_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    (π : SemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))) (c : Nat)
    (H : HasStepCommCost π c) :
    2 ^ t ≤ π.size * 2 ^ c := by
  obtain ⟨_, _, _, I, _, hsz, hU, hV⟩ := krajicek_step_comm_semantic_to_monotoneCircuit H
  exact Nat.le_trans (krajicek97_clique_coloring_monotone_lb ht hn hU hV) hsz

/-- **Theorem 1e (Unconditional Exponential Lower Bound for Arbitrary `c`-Bit Semantic Proofs):**
For `t ≥ 2` and `n ≥ abVertexThreshold t`, EVERY DAG semantic refutation `π` of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` whose lines each have deterministic communication cost
`≤ c` and whose `A`-axioms have `c_ax`-bit monotone KW leaf resolvers satisfies
`2 ^ t ≤ (π.size * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax` — simultaneously ruling out every short
low-communication semantic proof system! -/
theorem krajicek97_general_comm_semantic_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    (π : SemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))) (c c_ax : Nat)
    (hcomm : ∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c)
    (hax : ∀ (k : Nat) (hk : k < π.lines.length),
      (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA →
      HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))
        (π.lines[k]'hk) c_ax) :
    2 ^ t ≤ (π.size * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax := by
  obtain ⟨_, _, _, _, I, _, hsz, hU, hV⟩ :=
    krajicek_general_dag_semantic_to_monotoneCircuit π c c_ax hcomm hax
  exact Nat.le_trans (krajicek97_clique_coloring_monotone_lb ht hn hU hV) hsz

/-- **Clausal Specialization (`c_ax = 0`):** If every `axA` leaf of a `c`-bit DAG semantic proof
of `cliqueColoringSplitCNF n (t ^ 2 + 1)` is a clause `clauseSemLine cl` from `clausesA`, then
`2 ^ t ≤ (π.size * 2 ^ c + 1) * 2 ^ (2 * c)` with zero leaf-resolver overhead. -/
theorem krajicek97_clausal_comm_semantic_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    (π : SemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))) (c : Nat)
    (hcomm : ∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c)
    (hcl : ∀ (k : Nat) (hk : k < π.lines.length),
      (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA →
      ∃ cl ∈ (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA, π.lines[k]'hk = clauseSemLine cl) :
    2 ^ t ≤ (π.size * 2 ^ c + 1) * 2 ^ (2 * c) := by
  have hn_pos : 0 < n := by
    have hth : 1 ≤ abVertexThreshold t := by
      dsimp only [abVertexThreshold]
      have hp : 1 ≤ t ^ 6 := Nat.one_le_pow 6 t (by omega)
      have hl : 1 ≤ (Nat.log 2 t + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have h1 : 512 * 1 ≤ 512 * t ^ 6 := Nat.mul_le_mul_left 512 hp
      have h2 : 512 * 1 ≤ 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2 :=
        Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hl)
      omega
    omega
  have hax : ∀ (k : Nat) (hk : k < π.lines.length),
      (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA →
      HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))
        (π.lines[k]'hk) 0 := by
    intro k hk hst
    obtain ⟨cl, hcl_mem, heq⟩ := hcl k hk hst
    rw [heq]
    exact cliqueColoring_clausal_zero_bit_leaf_resolver n (t ^ 2 + 1) hn_pos hcl_mem
  have h := krajicek97_general_comm_semantic_clique_coloring_exp_lb ht hn π c 0 hcomm hax
  simpa only [Nat.max_zero] using h

/-- **Theorem 1f (Tree-Like Semantic Proof Depth/Size Lower Bound on `Clique–Coloring`):**
For `t ≥ 2` and `n ≥ abVertexThreshold t`, every tree-like `c`-bit semantic refutation `τ` of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` with `c_ax`-bit `A`-axiom leaf resolvers satisfies
`t < 4 * c * (Nat.log 2 τ.size + 1) + c_ax` (and hence `2 ^ t < 2 ^ (4 * c + c_ax) * τ.size ^ (4 * c)`
in monotone formula leaves). -/
theorem krajicek97_tree_semantic_clique_coloring_depth_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    (τ : TreeSemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))) (c c_ax : Nat)
    (hcomm : τ.tree.AllLines (fun L => HasCommCost L c))
    (hax : τ.tree.AllAxA (fun L =>
      HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))) L c_ax)) :
    t < 4 * c * (Nat.log 2 τ.size + 1) + c_ax := by
  have hn_pos : 0 < n := by
    dsimp only [abVertexThreshold] at hn
    have hp : 1 ≤ t ^ 6 := Nat.one_le_pow 6 t (by omega)
    have hl : 1 ≤ (Nat.log 2 t + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h1 : 512 ≤ 512 * t ^ 6 := by nlinarith
    have h2 : 512 ≤ 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2 :=
      Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hl)
    omega
  obtain ⟨φ, hdepth, _, hU, hV⟩ :=
    krajicek_tree_semantic_monotone_formula τ c c_ax hcomm hax (Nat.mul_pos hn_pos hn_pos)
  have hU_c : ∀ p, (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))).U p →
      φ.toMonotoneCircuit.eval p = true := fun p hp => by
    rw [MonoFormula.toMonotoneCircuit_eval]; exact hU p hp
  have hV_c : ∀ p, (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))).V p →
      φ.toMonotoneCircuit.eval p = false := fun p hp => by
    rw [MonoFormula.toMonotoneCircuit_eval]; exact hV p hp
  have hlb : 2 ^ t ≤ φ.toMonotoneCircuit.size :=
    krajicek97_clique_coloring_monotone_lb ht hn hU_c hV_c
  have hub : φ.toMonotoneCircuit.size + 1 ≤ 2 ^ φ.depth := φ.toMonotoneCircuit_size_le
  have hpow_lt : 2 ^ t < 2 ^ φ.depth := by omega
  have ht_lt : t < φ.depth := by
    by_contra hge
    have hle : φ.depth ≤ t := Nat.le_of_not_lt hge
    have : 2 ^ φ.depth ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hle
    omega
  exact Nat.lt_of_lt_of_le ht_lt hdepth

/-! ### Super-Polynomial Asymptotic Corollaries -/

private theorem two_pow_clog_le (M : Nat) (hM : 1 ≤ M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
  by_cases h1 : M = 1
  · subst h1; decide
  · have hgt : 1 < M := by omega
    have hpos : 0 < Nat.clog 2 M := Nat.clog_pos (by decide) hgt
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
      Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt
    have heq : 2 ^ Nat.clog 2 M = 2 ^ (Nat.clog 2 M - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ]
    omega

private theorem clog_le_self_two (M : Nat) : Nat.clog 2 M ≤ M := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  exact Nat.le_of_lt (Nat.lt_two_pow_self)

private theorem two_pow_lin_log_le (N k b : Nat) (hN : 1 ≤ N) :
    2 ^ (k * Nat.log 2 N + b) ≤ 2 ^ b * N ^ k := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ (k * Nat.log 2 N)), Nat.mul_comm k (Nat.log 2 N), Nat.pow_mul]
  exact Nat.mul_le_mul_left (2 ^ b)
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)) k)

private theorem t_sq_plus_one_le_abVertexThreshold {t : Nat} (ht : 2 ≤ t) :
    t ^ 2 + 1 ≤ abVertexThreshold t := by
  dsimp only [abVertexThreshold]
  have h1 : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : 1 ≤ (Nat.log 2 t + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have h3 : 2 ≤ t ^ 2 := by nlinarith
  have h4 : 512 * t ^ 2 ≤ 512 * t ^ 6 := Nat.mul_le_mul_left 512 h1
  have h5 : 512 * t ^ 6 ≤ 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2 := Nat.le_mul_of_pos_right _ h2
  omega

/-- **Super-Polynomial Resolution Lower Bound on `Clique–Coloring`:**
For all polynomial parameters `(A, d)`, there exists `t ≥ 2` (`n = abVertexThreshold t`) such that
every DAG Resolution refutation `π` of `cliqueColoringSplitCNF n (t ^ 2 + 1)` has
`A * (n * n + 2) ^ d < π.size`. -/
theorem krajicek97_resolution_clique_coloring_superpoly_lb (A d : Nat) :
    ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        A * (n * n + 2) ^ d < π.size := by
  obtain ⟨t, ht, hAB⟩ := alon_boppana_superpoly_clique_coloring_lb (2 * A) d
  refine ⟨t, ht, fun π => ?_⟩
  let n := abVertexThreshold t
  obtain ⟨_, _, _, _, _, I, _, hsz, hU, hV⟩ :=
    krajicek_dagRes_to_commDAG (cliqueColoringSplitCNF n (t ^ 2 + 1))
      (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π
  have hsep : SeparatesCliqueSColoring n (t ^ 2 + 1) (t ^ 2) I := by
    simpa [Nat.add_sub_cancel] using separatesCliqueSColoring_of_splitPred_sep hU hV
  have hgt : 2 * A * (n * n + 2) ^ d < I.size := hAB I hsep
  have hmul : 2 * (A * (n * n + 2) ^ d) = 2 * A * (n * n + 2) ^ d := by ring
  dsimp only [n] at hgt hmul; omega

/-- **Super-Polynomial `CP*` Lower Bound on `Clique–Coloring`:**
For any polynomial proof-size bound `(A, d)` and any polynomial coefficient-weight bound
`(A_w, d_w)`, there exists `t ≥ 2` (`n = abVertexThreshold t`) such that no Cutting Planes
refutation `π` of `cliqueColoringSplitCNF n (t ^ 2 + 1)` with coefficients bounded by
`W ≤ A_w * (n * n + 2) ^ d_w` can have size `≤ A * (n * n + 2) ^ d`. -/
theorem krajicek97_cpStar_clique_coloring_superpoly_lb (A d A_w d_w : Nat) :
    ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (W : Nat),
        W ≤ A_w * (n * n + 2) ^ d_w →
        (∀ (k : Nat), k < π.steps.length →
          ∀ v : Fin ((t ^ 2 + 1) * n + n * (t ^ 2 + 1 - 1) + n * n),
            -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
            ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int)) →
        A * (n * n + 2) ^ d < π.size := by
  let B : Nat := 4 * (3 * A_w + 2) ^ 2 + 1
  let e : Nat := 2 * (d_w + 1) + 1
  obtain ⟨t, ht, hAB⟩ := alon_boppana_superpoly_clique_coloring_lb (A * B) (d + e)
  refine ⟨t, ht, fun π W hW_le hW => ?_⟩
  let n := abVertexThreshold t
  let N := n * n + 2
  obtain ⟨I, _, hsz, hU, hV⟩ :=
    krajicek_cpStar_monotone_circuit (cliqueColoringSplitCNF n (t ^ 2 + 1))
      (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π W hW
  have hsep : SeparatesCliqueSColoring n (t ^ 2 + 1) (t ^ 2) I := by
    simpa [Nat.add_sub_cancel] using separatesCliqueSColoring_of_splitPred_sep hU hV
  have hgt : A * B * N ^ (d + e) < I.size := hAB I hsep
  have hk_le_n : t ^ 2 + 1 ≤ n := t_sq_plus_one_le_abVertexThreshold ht
  have hkn_le_N : (t ^ 2 + 1) * n ≤ N := by
    have h1 : (t ^ 2 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk_le_n
    dsimp only [N]; omega
  let M := 3 * (W * ((t ^ 2 + 1) * n)) + 1
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have hN_pow_pos : 1 ≤ N ^ (d_w + 1) := Nat.one_le_pow _ _ hN_pos
  have hM_le : M + 1 ≤ (3 * A_w + 2) * N ^ (d_w + 1) := by
    have hprod : W * ((t ^ 2 + 1) * n) ≤ (A_w * N ^ d_w) * N :=
      Nat.mul_le_mul hW_le hkn_le_N
    have hpow : (A_w * N ^ d_w) * N = A_w * N ^ (d_w + 1) := by rw [Nat.pow_succ]; ring
    have h3 : 3 * (W * ((t ^ 2 + 1) * n)) ≤ 3 * A_w * N ^ (d_w + 1) := by
      rw [hpow] at hprod; have := Nat.mul_le_mul_left 3 hprod; linarith
    have h2 : 2 ≤ 2 * N ^ (d_w + 1) := by nlinarith
    dsimp only [M]
    calc 3 * (W * ((t ^ 2 + 1) * n)) + 1 + 1
        ≤ 3 * A_w * N ^ (d_w + 1) + 2 * N ^ (d_w + 1) := by omega
      _ = (3 * A_w + 2) * N ^ (d_w + 1) := by ring
  have hstep_le : 2 * (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M + n * n ≤ B * N ^ e := by
    have hc1 : Nat.clog 2 M + 1 ≤ M + 1 := Nat.add_le_add_right (clog_le_self_two M) 1
    have hc2 : 2 ^ Nat.clog 2 M ≤ 2 * M := two_pow_clog_le M (by dsimp only [M]; omega)
    have hterm1 : 2 * (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M ≤ 4 * (M + 1) ^ 2 := by
      have hmul : (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M ≤ (M + 1) * (2 * M) :=
        Nat.mul_le_mul hc1 hc2
      have hle2 : M ≤ M + 1 := Nat.le_succ M
      nlinarith
    have hsq : (M + 1) ^ 2 ≤ ((3 * A_w + 2) * N ^ (d_w + 1)) ^ 2 :=
      Nat.pow_le_pow_left hM_le 2
    have hsq_eq : ((3 * A_w + 2) * N ^ (d_w + 1)) ^ 2 =
        (3 * A_w + 2) ^ 2 * N ^ (2 * (d_w + 1)) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (d_w + 1) 2]
    have hpow_le : N ^ (2 * (d_w + 1)) ≤ N ^ e :=
      Nat.pow_le_pow_right hN_pos (by dsimp only [e]; omega)
    have hnn_le : n * n ≤ N ^ e := by
      have h1 : n * n ≤ N := by dsimp only [N]; omega
      have h2 : N = N ^ 1 := (Nat.pow_one N).symm
      have h3 : N ^ 1 ≤ N ^ e := Nat.pow_le_pow_right hN_pos (by dsimp only [e]; omega)
      omega
    have hterm1' : 2 * (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M ≤
        4 * (3 * A_w + 2) ^ 2 * N ^ e := by
      calc 2 * (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M
          ≤ 4 * (M + 1) ^ 2 := hterm1
        _ ≤ 4 * ((3 * A_w + 2) ^ 2 * N ^ (2 * (d_w + 1))) := by
            rw [← hsq_eq]; exact Nat.mul_le_mul_left 4 hsq
        _ = 4 * (3 * A_w + 2) ^ 2 * N ^ (2 * (d_w + 1)) := by ring
        _ ≤ 4 * (3 * A_w + 2) ^ 2 * N ^ e := Nat.mul_le_mul_left _ hpow_le
    dsimp only [B]
    calc 2 * (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M + n * n
        ≤ 4 * (3 * A_w + 2) ^ 2 * N ^ e + 1 * N ^ e := by omega
      _ = (4 * (3 * A_w + 2) ^ 2 + 1) * N ^ e := by ring
  by_contra hle
  have hpi_le : π.size ≤ A * N ^ d := Nat.le_of_not_lt hle
  have hI_le : I.size ≤ A * B * N ^ (d + e) := by
    have hmul : (A * N ^ d) * (B * N ^ e) = A * B * N ^ (d + e) := by
      rw [Nat.pow_add]; ring
    calc I.size
        ≤ π.size * (2 * (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M + n * n) := hsz
      _ ≤ (A * N ^ d) * (B * N ^ e) := Nat.mul_le_mul hpi_le hstep_le
      _ = A * B * N ^ (d + e) := hmul
  omega

/-- **Super-Polynomial General `O(log n)`-Bit Semantic Proof Lower Bound on `Clique–Coloring`:**
For any polynomial size parameters `(A, d)` and any logarithmic communication bounds
`c(N) = k_c * log₂(N + 2) + b_c`, `c_ax(N) = k_ax * log₂(N + 2) + b_ax`, there exists `t ≥ 2`
(`n = abVertexThreshold t`) such that every semantic refutation `π` of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` with those communication bounds has
`A * (n * n + 2) ^ d < π.size`. -/
theorem krajicek97_general_comm_semantic_clique_coloring_superpoly_lb
    (A d k_c b_c k_ax b_ax : Nat) :
    ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      let c := k_c * Nat.log 2 (n * n + 2) + b_c
      let c_ax := k_ax * Nat.log 2 (n * n + 2) + b_ax
      ∀ π : SemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))),
        (∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c) →
        (∀ (k : Nat) (hk : k < π.lines.length),
          (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA →
          HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))
            (π.lines[k]'hk) c_ax) →
        A * (n * n + 2) ^ d < π.size := by
  let A_tot : Nat := (A * 2 ^ b_c + 1) * 2 ^ (2 * b_c + b_ax)
  let d_tot : Nat := (d + k_c) + (2 * k_c + k_ax)
  obtain ⟨t, ht, hAB⟩ := alon_boppana_superpoly_clique_coloring_lb A_tot d_tot
  refine ⟨t, ht, fun π hcomm hax => ?_⟩
  let n := abVertexThreshold t
  let N := n * n + 2
  let c := k_c * Nat.log 2 N + b_c
  let c_ax := k_ax * Nat.log 2 N + b_ax
  obtain ⟨_, _, _, _, I, _, hsz, hU, hV⟩ :=
    krajicek_general_dag_semantic_to_monotoneCircuit π c c_ax hcomm hax
  have hsep : SeparatesCliqueSColoring n (t ^ 2 + 1) (t ^ 2) I := by
    simpa [Nat.add_sub_cancel] using separatesCliqueSColoring_of_splitPred_sep hU hV
  have hgt : A_tot * N ^ d_tot < I.size := hAB I hsep
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have h2c : 2 ^ c ≤ 2 ^ b_c * N ^ k_c := two_pow_lin_log_le N k_c b_c hN_pos
  have hmax_le : max (2 * c) c_ax ≤ (2 * k_c + k_ax) * Nat.log 2 N + (2 * b_c + b_ax) := by
    apply Nat.max_le.mpr
    constructor
    · dsimp only [c]; nlinarith
    · dsimp only [c_ax]; nlinarith
  have h2max : 2 ^ max (2 * c) c_ax ≤ 2 ^ (2 * b_c + b_ax) * N ^ (2 * k_c + k_ax) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hmax_le)
      (two_pow_lin_log_le N (2 * k_c + k_ax) (2 * b_c + b_ax) hN_pos)
  by_contra hle
  have hpi_le : π.size ≤ A * N ^ d := Nat.le_of_not_lt hle
  have hpow_ge1 : 1 ≤ N ^ (d + k_c) := Nat.one_le_pow _ _ hN_pos
  have hterm1 : π.size * 2 ^ c + 1 ≤ (A * 2 ^ b_c + 1) * N ^ (d + k_c) := by
    have hmul : π.size * 2 ^ c ≤ (A * N ^ d) * (2 ^ b_c * N ^ k_c) :=
      Nat.mul_le_mul hpi_le h2c
    have heq : (A * N ^ d) * (2 ^ b_c * N ^ k_c) = A * 2 ^ b_c * N ^ (d + k_c) := by
      rw [Nat.pow_add]; ring
    have heq2 : (A * 2 ^ b_c + 1) * N ^ (d + k_c) = A * 2 ^ b_c * N ^ (d + k_c) + N ^ (d + k_c) := by
      ring
    omega
  have hI_le : I.size ≤ A_tot * N ^ d_tot := by
    calc I.size
        ≤ (π.size * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax := hsz
      _ ≤ ((A * 2 ^ b_c + 1) * N ^ (d + k_c)) *
            (2 ^ (2 * b_c + b_ax) * N ^ (2 * k_c + k_ax)) := Nat.mul_le_mul hterm1 h2max
      _ = A_tot * (N ^ (d + k_c) * N ^ (2 * k_c + k_ax)) := by dsimp only [A_tot]; ring
      _ = A_tot * N ^ d_tot := by rw [← Nat.pow_add]
  omega

/-! ## Section 3: Theorem 2 — Bounded-Arithmetic Interpolation & Independence Bridge -/

/-- A parameterized family of monotone split predicates `A_m(p, q) ∧ B_m(p, r)` whose `A`-half
is monotone in the shared bits `p`. -/
structure MonotoneDisjointFamily where
  -- Number of shared Boolean input bits at parameter `m`.
  inputBits : Nat → Nat
  -- Alice's witness type at parameter `m`.
  α : Nat → Type
  -- Bob's witness type at parameter `m`.
  β : Nat → Type
  -- The split predicate `A_m(p, q) ∧ B_m(p, r)` at parameter `m`.
  pred : (m : Nat) → SplitPred (inputBits m) (α m) (β m)
  -- Monotonicity of `A_m` in the shared Boolean assignment `p`.
  mono : ∀ m, (pred m).MonotoneInP

/-- Super-polynomial monotone circuit hardness for a `MonotoneDisjointFamily`: for every
polynomial bound `A * (N + 2) ^ d`, some instance `m` requires monotone circuits of size strictly
greater than `A * (inputBits m + 2) ^ d` to separate `U_A` from `V_B`. -/
def MonotoneDisjointFamily.SuperPolyMonotoneHard (F : MonotoneDisjointFamily) : Prop :=
  ∀ A d : Nat, ∃ m : Nat,
    ∀ C : MonotoneCircuit (F.inputBits m),
      (∀ p, (F.pred m).U p → C.eval p = true) →
      (∀ p, (F.pred m).V p → C.eval p = false) →
      A * (F.inputBits m + 2) ^ d < C.size

/-- The canonical `Clique–Coloring` monotone disjoint family, indexed at parameter `m` by
`t = m + 2`, `n = abVertexThreshold (m + 2)`, and `k = (m + 2) ^ 2 + 1`. -/
def cliqueColoringMonotoneFamily : MonotoneDisjointFamily where
  inputBits m := abVertexThreshold (m + 2) * abVertexThreshold (m + 2)
  α m := Assignment (((m + 2) ^ 2 + 1) * abVertexThreshold (m + 2))
  β m := Assignment (abVertexThreshold (m + 2) * ((m + 2) ^ 2 + 1 - 1))
  pred m := splitCNFToPred (cliqueColoringSplitCNF (abVertexThreshold (m + 2)) ((m + 2) ^ 2 + 1))
  mono _ := splitCNFToPred_monotoneInP (cliqueColoringSplitCNF_zPosOnlyInA _ _)

/-- `cliqueColoringMonotoneFamily` is unconditionally super-polynomially hard for monotone
Boolean circuits (by Alon–Boppana). -/
theorem cliqueColoringMonotoneFamily_superPolyHard :
    cliqueColoringMonotoneFamily.SuperPolyMonotoneHard := by
  intro A d
  obtain ⟨t, ht, hAB⟩ := alon_boppana_superpoly_clique_coloring_lb A d
  refine ⟨t - 2, ?_⟩
  dsimp only [cliqueColoringMonotoneFamily]
  have hteq : t - 2 + 2 = t := Nat.sub_add_cancel ht
  rw [hteq]
  intro C hU hV
  have hsep : SeparatesCliqueSColoring (abVertexThreshold t) (t ^ 2 + 1) (t ^ 2) C := by
    simpa [Nat.add_sub_cancel] using separatesCliqueSColoring_of_splitPred_sep hU hV
  exact hAB C hsep

/-- Abstract first-order bounded-arithmetic theory equipped with a provability predicate. -/
structure BoundedArithTheory where
  -- Sentences of the theory (such as `∀ x, ¬(A(x) ∧ B(x))`).
  Sentence : Type
  -- Provability predicate `T ⊢ φ`.
  Proves : Sentence → Prop

/-- **Krajíček Bounded-Arithmetic Semantic-Proof Translation Interface (Sections 8–9):**
Witnesses that whenever a bounded-arithmetic theory `T` proves `disjSentence` (encoding the
disjointness of family `F`), `T`'s proof translates into polynomial-size, `O(log N)`-bit DAG
semantic refutations of `F.pred m` for every parameter `m`. -/
structure HasBoundedCommTranslation (T : BoundedArithTheory) (F : MonotoneDisjointFamily)
    (disjSentence : T.Sentence) where
  -- Polynomial size multiplier `A_sz` and exponent `d_sz`.
  A_sz : Nat
  -- Polynomial size exponent `d_sz`.
  d_sz : Nat
  -- Logarithmic internal-line communication slope `k_c` and offset `b_c`.
  k_c : Nat
  -- Additive internal-line communication offset `b_c`.
  b_c : Nat
  -- Logarithmic `A`-axiom leaf-resolver slope `k_ax` and offset `b_ax`.
  k_ax : Nat
  -- Additive `A`-axiom leaf-resolver offset `b_ax`.
  b_ax : Nat
  -- Translation from a `T`-proof of `disjSentence` to semantic refutations of `F.pred m`.
  translate : T.Proves disjSentence → ∀ m : Nat,
    let N := F.inputBits m
    let c := k_c * Nat.log 2 (N + 2) + b_c
    let c_ax := k_ax * Nat.log 2 (N + 2) + b_ax
    ∃ π : SemanticProof (F.pred m),
      π.size ≤ A_sz * (N + 2) ^ d_sz ∧
      (∀ (j : Nat) (hj : j < π.lines.length), HasCommCost (π.lines[j]'hj) c) ∧
      (∀ (j : Nat) (hj : j < π.lines.length),
        (π.steps[j]'(π.len_eq.symm ▸ hj)) = .axA →
        HasMonoKWLeafResolver (F.pred m) (π.lines[j]'hj) c_ax)

/-- **Theorem 2a (General Bounded-Arithmetic Monotone Interpolation Independence):**
If a `MonotoneDisjointFamily F` is super-polynomially hard for monotone Boolean circuits
(`F.SuperPolyMonotoneHard`), then NO bounded-arithmetic theory `T` possessing a
polynomial-size, `O(log N)`-bit semantic proof translation (`HasBoundedCommTranslation T F φ`)
can prove `φ` (`¬ T.Proves φ`). -/
theorem krajicek97_bounded_arith_monotone_independence
    (T : BoundedArithTheory) (F : MonotoneDisjointFamily) (φ : T.Sentence)
    (hHard : F.SuperPolyMonotoneHard)
    (hTrans : HasBoundedCommTranslation T F φ) :
    ¬ T.Proves φ := by
  intro hPrv
  let A_tot : Nat := (hTrans.A_sz * 2 ^ hTrans.b_c + 1) * 2 ^ (2 * hTrans.b_c + hTrans.b_ax)
  let d_tot : Nat := (hTrans.d_sz + hTrans.k_c) + (2 * hTrans.k_c + hTrans.k_ax)
  obtain ⟨m, hLB⟩ := hHard A_tot d_tot
  obtain ⟨π, hsz, hcomm, hax⟩ := hTrans.translate hPrv m
  let N := F.inputBits m + 2
  let c := hTrans.k_c * Nat.log 2 N + hTrans.b_c
  let c_ax := hTrans.k_ax * Nat.log 2 N + hTrans.b_ax
  obtain ⟨_, _, _, _, I, _, hIsz, hU, hV⟩ :=
    krajicek_general_dag_semantic_to_monotoneCircuit π c c_ax hcomm hax
  have hgt : A_tot * N ^ d_tot < I.size := hLB I hU hV
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have h2c : 2 ^ c ≤ 2 ^ hTrans.b_c * N ^ hTrans.k_c :=
    two_pow_lin_log_le N hTrans.k_c hTrans.b_c hN_pos
  have hmax_le : max (2 * c) c_ax ≤
      (2 * hTrans.k_c + hTrans.k_ax) * Nat.log 2 N + (2 * hTrans.b_c + hTrans.b_ax) := by
    apply Nat.max_le.mpr
    constructor
    · dsimp only [c]; nlinarith
    · dsimp only [c_ax]; nlinarith
  have h2max : 2 ^ max (2 * c) c_ax ≤
      2 ^ (2 * hTrans.b_c + hTrans.b_ax) * N ^ (2 * hTrans.k_c + hTrans.k_ax) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hmax_le)
      (two_pow_lin_log_le N (2 * hTrans.k_c + hTrans.k_ax)
        (2 * hTrans.b_c + hTrans.b_ax) hN_pos)
  have hpow_ge1 : 1 ≤ N ^ (hTrans.d_sz + hTrans.k_c) := Nat.one_le_pow _ _ hN_pos
  have hterm1 : π.size * 2 ^ c + 1 ≤
      (hTrans.A_sz * 2 ^ hTrans.b_c + 1) * N ^ (hTrans.d_sz + hTrans.k_c) := by
    have hmul : π.size * 2 ^ c ≤
        (hTrans.A_sz * N ^ hTrans.d_sz) * (2 ^ hTrans.b_c * N ^ hTrans.k_c) :=
      Nat.mul_le_mul hsz h2c
    have heq : (hTrans.A_sz * N ^ hTrans.d_sz) * (2 ^ hTrans.b_c * N ^ hTrans.k_c) =
        hTrans.A_sz * 2 ^ hTrans.b_c * N ^ (hTrans.d_sz + hTrans.k_c) := by
      rw [Nat.pow_add]; ring
    have heq2 : (hTrans.A_sz * 2 ^ hTrans.b_c + 1) * N ^ (hTrans.d_sz + hTrans.k_c) =
        hTrans.A_sz * 2 ^ hTrans.b_c * N ^ (hTrans.d_sz + hTrans.k_c) +
        N ^ (hTrans.d_sz + hTrans.k_c) := by ring
    omega
  have hI_le : I.size ≤ A_tot * N ^ d_tot := by
    calc I.size
        ≤ (π.size * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax := hIsz
      _ ≤ ((hTrans.A_sz * 2 ^ hTrans.b_c + 1) * N ^ (hTrans.d_sz + hTrans.k_c)) *
            (2 ^ (2 * hTrans.b_c + hTrans.b_ax) * N ^ (2 * hTrans.k_c + hTrans.k_ax)) :=
          Nat.mul_le_mul hterm1 h2max
      _ = A_tot * (N ^ (hTrans.d_sz + hTrans.k_c) * N ^ (2 * hTrans.k_c + hTrans.k_ax)) := by
          dsimp only [A_tot]; ring
      _ = A_tot * N ^ d_tot := by rw [← Nat.pow_add]
  omega

/-- **Theorem 2b (Unprovability of `Clique–Coloring` in Weak Bounded-Arithmetic Theories):**
Any bounded-arithmetic theory `T` translating provable disjointness of `Clique–Coloring` into
polynomial-size, `O(log N)`-bit semantic proofs cannot prove the `Clique–Coloring` principle. -/
theorem krajicek97_bounded_arith_cannot_prove_clique_coloring
    (T : BoundedArithTheory) (φ : T.Sentence)
    (hTrans : HasBoundedCommTranslation T cliqueColoringMonotoneFamily φ) :
    ¬ T.Proves φ :=
  krajicek97_bounded_arith_monotone_independence T cliqueColoringMonotoneFamily φ
    cliqueColoringMonotoneFamily_superPolyHard hTrans

/-- **Concrete Resolution & `CP*` Bounded-Arithmetic Unprovability Corollaries:**
If `T ⊢ φ` translates either into polynomial-size DAG Resolution refutations OR into
polynomial-size `CP*` refutations with polynomial coefficient weights of `cliqueColoringSplitCNF`,
then unconditionally `¬ T.Proves φ`. -/
theorem krajicek97_bounded_arith_unprovable_from_res_or_cpStar
    (T : BoundedArithTheory) (φ : T.Sentence) :
    ((∃ A d : Nat, T.Proves φ → ∀ t : Nat, 2 ≤ t →
        let n := abVertexThreshold t
        ∃ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          π.size ≤ A * (n * n + 2) ^ d) → ¬ T.Proves φ) ∧
    ((∃ A d A_w d_w : Nat, T.Proves φ → ∀ t : Nat, 2 ≤ t →
        let n := abVertexThreshold t
        ∃ (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (W : Nat),
          π.size ≤ A * (n * n + 2) ^ d ∧
          W ≤ A_w * (n * n + 2) ^ d_w ∧
          (∀ (k : Nat), k < π.steps.length →
            ∀ v : Fin ((t ^ 2 + 1) * n + n * (t ^ 2 + 1 - 1) + n * n),
              -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
              ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int))) → ¬ T.Proves φ) := by
  constructor
  · rintro ⟨A, d, htr⟩ hPrv
    obtain ⟨t, ht, hLB⟩ := krajicek97_resolution_clique_coloring_superpoly_lb A d
    obtain ⟨π, hsz⟩ := htr hPrv t ht
    have hgt := hLB π
    omega
  · rintro ⟨A, d, A_w, d_w, htr⟩ hPrv
    obtain ⟨t, ht, hLB⟩ := krajicek97_cpStar_clique_coloring_superpoly_lb A d A_w d_w
    obtain ⟨π, W, hsz, hW_le, hW⟩ := htr hPrv t ht
    have hgt := hLB π W hW_le hW
    omega

/-! ## Section 4: Theorem 3 — Explicit Contrast with Non-Interpolating Proof Systems -/

/-- **Theorem 3 (Krajíček 1997 Feasible-Interpolation Landscape Contrast):**
Sharply juxtaposes the positive feasible-interpolation regime established in this chain against
published cryptographic non-interpolation barriers for stronger proof systems:
1. **Positive Regime (Unconditional):**
   * DAG Resolution has linear Boolean feasible interpolation (`(c, k) = (3, 1)`).
   * Every `c`-bit DAG semantic proof yields an `O(S · 2 ^ c)`-size monotone Boolean circuit
     interpolant (`krajicek_general_dag_semantic_to_monotoneCircuit`), every `CP*` refutation
     yields a near-linear `O(S · ((W · n_A + 1) · log(W · n_A + 2) + n_Z))`-size monotone
     Boolean circuit interpolant (`krajicek_cpStar_monotone_circuit`), and every tree-like
     `c`-bit semantic proof yields an `O(c · log S + c_ax)`-depth monotone formula interpolant
     (`krajicek_tree_semantic_monotone_formula`).
2. **Negative Regime for `AC⁰`-Frege (BDGMP 2004, Conditional on Subexponential DH):**
   * For every `q ≥ 1`, there exists `d₀ ≥ 1` such that under `DiffieHellmanBitSubexpHard q`,
     for every `d ≥ d₀`, `ac0PKFregeSystem d` lacks polynomial feasible interpolation, weak
     automatability, and circuit automatability (and every system `Q` simulating it lacks weak
     and circuit automatability).
3. **Negative Regime for `NC¹`-Frege, Tree-Frege, and DAG-Frege (Bonet–Pitassi–Raz 2000 /
   Krajíček–Pudlák 1998, Conditional on DH in `P/poly`):**
   * Polynomial feasible interpolation for any `CNFProofSystem S` is equivalent to
     `P/poly`-separability of its canonical disjoint `NP` pair.
   * Under `DiffieHellmanBitHardness`, `logDepthFregeCNFSystem C₁ C₂` lacks polynomial feasible
     interpolation, and none of the canonical pairs for `dagFregeCNFSystem`,
     `treeFregeCNFSystem`, or `logDepthFregeCNFSystem C₁ C₂` are `P/poly`-separable.
4. **General Cryptographic / PRF Barrier for `fregeSystem` and Stronger Systems (`EF`):**
   * Polynomial-size refutations of any `CryptoCommitmentPair` block polynomial feasible
     interpolation for any `CNFProofSystem S`, and polynomial-size Frege refutations of any
     `SuperPolyDisjointPairHard` pair block polynomial feasible interpolation for `fregeSystem`. -/
theorem krajicek97_interpolation_landscape_contrast :
    -- (1) Positive unconditional feasible interpolation: DAG Resolution, `c`-bit semantic proofs,
    -- `CP*`, and tree-like semantic proofs.
    AdmitsFeasibleInterpolation dagResSystem 3 1 ∧
    (∀ {n : Nat} {α β : Type} {P : SplitPred n α β} (π : SemanticProof P) (c c_ax : Nat),
      (∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c) →
      (∀ (k : Nat) (hk : k < π.lines.length),
        (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA → HasMonoKWLeafResolver P (π.lines[k]'hk) c_ax) →
      ∃ I : MonotoneCircuit n, I.WellFormed ∧
        I.size ≤ (π.size * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax ∧
        (∀ p, P.U p → I.eval p = true) ∧ (∀ p, P.V p → I.eval p = false)) ∧
    -- (2) Conditional `AC⁰`-Frege non-interpolation & non-automatability barrier (BDGMP 2004).
    (∀ q : Nat, 1 ≤ q →
      ∃ d₀ : Nat, 1 ≤ d₀ ∧
        (DiffieHellmanBitSubexpHard q →
          ∀ d : Nat, d₀ ≤ d →
            ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
            ¬ WeaklyAutomatable (ac0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
            ∀ Q : CNFProofSystem, SizeSimulates Q (ac0PKFregeSystem d) →
              ¬ WeaklyAutomatable Q ∧ ¬ CircuitAutomatable Q)) ∧
    -- (3) Conditional `NC¹`-Frege / Tree-Frege / DAG-Frege non-interpolation & canonical-pair
    -- non-separability barrier (Bonet–Pitassi–Raz 2000).
    (∀ (S : CNFProofSystem) (P : DisjointNPVerifierPair),
      IsCanonicalPairForCNF S P →
      (AdmitsPolyFeasibleInterpolation S ↔ PolySeparableDisjointPair P)) ∧
    (∃ C₁ C₂ : Nat,
      DiffieHellmanBitHardness →
        ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
    (∃ C₁ C₂ : Nat,
      DiffieHellmanBitHardness →
        (∀ P, IsCanonicalPairForCNF dagFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF treeFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF (logDepthFregeCNFSystem C₁ C₂) P →
          ¬ PolySeparableDisjointPair P)) ∧
    -- (4) General cryptographic commitment / hard disjoint-pair barrier for Frege & stronger
    -- systems (Extended Frege, etc.).
    ((∀ (S : CNFProofSystem) (C : CryptoCommitmentPair) (cRef kRef : Nat),
        (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
          S.size π ≤ cRef * (n + 1) ^ kRef) →
        ¬ AdmitsPolyFeasibleInterpolation S) ∧
     (∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
        SuperPolyDisjointPairHard P →
        (∀ n : Nat, ∃ π : FregeProof (P.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef) →
        ¬ AdmitsPolyFeasibleInterpolation fregeSystem)) := by
  refine ⟨dagRes_admits_feasible_interpolation, ?_, ?_, ?_, ?_, ?_,
    prf_or_hard_disjoint_pair_blocks_feasible_interpolation⟩
  · intro n α β P π c c_ax hcomm hax
    obtain ⟨_, _, _, _, I, hWF, hsz, hU, hV⟩ :=
      krajicek_general_dag_semantic_to_monotoneCircuit π c c_ax hcomm hax
    exact ⟨I, hWF, hsz, hU, hV⟩
  · intro q hq
    exact bdgmp_ac0Frege_not_automatable q hq
  · intro S P hCan
    exact feasible_interpolation_iff_canonicalPair_separable S P hCan
  · obtain ⟨C₁, C₂, _, _, _, _, hnc1⟩ := bonet_pitassi_raz_nc1_frege_non_interpolation_barrier
    exact ⟨C₁, C₂, hnc1⟩
  · obtain ⟨C₁, C₂, hBPR, _, _⟩ := bonet_pitassi_raz_canonicalPair_barrier
    exact ⟨C₁, C₂, hBPR⟩

end PNP.Krajicek97SemanticProofLBTheorem
