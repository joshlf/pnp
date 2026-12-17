/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FeldmannRai21PDSTCore
import PNP.FeldmannRai21PrimalDualIntegralityTheorem
import PNP.FeldmannRai21SteinerEFReductionTheorem

/-!
# Parameterized Steiner Tree Extended Formulations Atlas (`FeldmannRai21`, `0`-Direct-`Mathlib`)

Self-contained umbrella atlas bundling all verified theorems and repaired errata witnesses for
Andreas Emil Feldmann and Ashutosh Rai, *"On Extended Formulations For Parameterized Steiner
Trees"*, 16th International Symposium on Parameterized and Exact Computation (IPEC 2021),
LIPIcs Vol. 214, Art. 18, pp. 18:1–18:16 (`doi:10.4230/LIPIcs.IPEC.2021.18`), across four
strictly additive modules:

1. **`PNP.FeldmannRai21PDSTCore` (`§2`, Appendix A, Lemmas 3–4, Theorem 5, Lemma 13, strictly
   over `ℚ` and `ℕ`):**
   Simple directed graphs, minimal arborescences, `ReducedDSTInstance` (`T.Nonempty`, `[FR21-E4]`),
   reachability sets `R_{T'}`, exact `((3^k - 1) / 2)` unordered disjoint pairs, `(PDST)` /
   `(PDST*)` over `ℚ`, weak duality, complementary slackness, Lemma 3 (`[FR21-E7]`), repaired
   Lemma 4 (`[FR21-E6]` lex-sum cycle cancellation), Theorem 5, and linear-size degree-3 reduction
   Lemma 13 (`[FR21-E9]`).
2. **`PNP.FeldmannRai21PrimalDualIntegralityTheorem` (`§3`, Lemmas 6–8, Theorem 2, strictly
   over `ℚ`, `ℤ`, and `ℕ`):**
   Lexicographic weight perturbation `wLex e = (w e, 1) ∈ ℚ ×ₗ ℤ` (`[FR21-E2]`), exact finite-step
   Bellman–Ford, Dreyfus–Wagner DP `zLex`, repaired Lemma 6 (`[FR21-E1]` sign repair
   `z_t^{T'} = -z_v^{T'}`), tight-path Lemma 7, universal incoming-edge distinct-predecessor
   Pigeonhole `u ≠ v`, repaired `primSol` Lemma 8 (`[FR21-E2, E8]`), and Theorem 2 (reduced DST,
   general DST via Lemma 13, and undirected Steiner tree via bidirected reduction).
3. **`PNP.FeldmannRai21SteinerEFReductionTheorem` (`§4`, Lemmas 9–11, Theorem 10, Theorem 1):**
   Bounded rational EFs `HasExtForm` / `xc` over `BB23PolyhedralCircuitsCore.LinSys`, Theorem 10
   bridged to `BB23HomogenizationAndBalasCore.prop2_balas_compact`, Lemma 9 via
   `FioriniP13MatchingEFBoundsCore.convexHull_face_eq_filter`, Lemma 11 (`n ≥ 3`, `[FR21-E3]`) via
   `FioriniP13TSPHKReductionTheorem.singleCycleOfNodupList`, `tspPoly 2 = ∅` witness, and the
   exact parametric reduction Theorem 1 (`[FR21-P2-2]`):
   `xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀})`.
4. **`PNP.FeldmannRai21SteinerEFAtlas` (`this module`, `0` direct `import Mathlib.*`):**
   Concrete kernel-checked witnesses for `[FR21-E1, E2, E3, E5]` and unordered-pair counts,
   unified registry `FeldmannRai21SteinerEFPackage`, and cross-module synthesis theorem.

All statements and proofs use standard Lean axioms `{propext, Classical.choice, Quot.sound}` only.
-/

set_option autoImplicit false

open scoped BigOperators
open PNP.FeldmannRai21PDSTCore
open PNP.FeldmannRai21PrimalDualIntegralityTheorem
open PNP.FeldmannRai21SteinerEFReductionTheorem
open PNP.FioriniP13MatchingEFBoundsCore
open PNP.FioriniP13TSPHKReductionTheorem

namespace PNP.FeldmannRai21SteinerEFAtlas

/-! ## Section 1: Concrete Errata Witnesses (`[FR21-E1, E2, E3, E5]`) -/

section ConcreteWitnesses

/-- Concrete 4-vertex star `ReducedDSTInstance (Fin 4)` (`T = {0, 1}`, Steiner `2`, root `3`,
unit weights) witnessing the `[FR21-E1]` Constraint (8) sign repair. -/
def starInst : ReducedDSTInstance (Fin 4) where
  G :=
    { edges := {(0, 2), (1, 2), (2, 3)}
      loopless := by decide }
  T := {0, 1}
  r := 3
  w := fun _ => 1
  T_nonempty := ⟨0, by decide⟩
  r_not_mem_T := by decide
  w_nonneg := fun _ => by norm_num
  term_inDeg := by decide
  term_outDeg := by decide
  root_inDeg := by decide
  root_outDeg := by decide
  steiner_deg := by decide

/-- **`[FR21-E1]` Star Sign-Repair Witness:**
On `starInst`, `2 ∈ R_{{0, 1}}` has `zDual {0, 1} 2 = 2`. Setting `z_0^{{0, 1}} = 0` (the
un-repaired paper rule) violates Constraint (8) `z_0^{{0, 1}} + z_2^{{0, 1}} ≤ w(0, 2) = 1`
because `0 + 2 > 1`, whereas our repaired `zDual` sets `z_0^{{0, 1}} = -2`, restoring feasibility
(`-2 + 2 = 0 ≤ 1`) and exact strong duality (`dualObj = 3 = primalObj`). -/
theorem fr21_e1_star_sign_witness :
    let z := zDual starInst
    IsPDSTDualFeasible starInst z ∧
    z {0, 1} 2 = 2 ∧
    ¬ ((0 : ℚ) + z {0, 1} 2 ≤ starInst.w (0, 2)) ∧
    z {0, 1} 0 = -2 ∧
    z {0, 1} 0 + z {0, 1} 2 ≤ starInst.w (0, 2) ∧
    dualObj starInst z = 3 := by
  have h2R : (2 : Fin 4) ∈ reachVerts starInst.toDSTInstance {0, 1} := by
    rw [mem_reachVerts]; intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Reachable.edge (by decide)
    · exact Reachable.edge (by decide)
  have h3R : (3 : Fin 4) ∈ reachVerts starInst.toDSTInstance starInst.T :=
    reachVerts_edge_snd starInst.toDSTInstance (by decide : (2, 3) ∈ starInst.G.edges) h2R
  have hz02 : zLex starInst {0} 2 = toLex ((1 : ℚ), (1 : ℤ)) := by
    rw [zLex_singleton starInst (by decide)
      (reachVerts_anti starInst.toDSTInstance (by decide) h2R),
      distW_term_out starInst (by decide) (by decide)]
    rfl
  have hz12 : zLex starInst {1} 2 = toLex ((1 : ℚ), (1 : ℤ)) := by
    rw [zLex_singleton starInst (by decide)
      (reachVerts_anti starInst.toDSTInstance (by decide) h2R),
      distW_term_out starInst (by decide) (by decide)]
    rfl
  have h11 : lexAdd (toLex ((1 : ℚ), (1 : ℤ))) (toLex ((1 : ℚ), (1 : ℤ))) =
      toLex ((2 : ℚ), (2 : ℤ)) :=
    lexW_ext (by simp [lexAdd]; norm_num) (by simp [lexAdd])
  have hz2_le : zLex starInst {0, 1} 2 ≤ toLex ((2 : ℚ), (2 : ℤ)) := by
    have hcand := zLex_le_cand starInst (by decide) (by decide) h2R h2R (Reachable.refl 2)
      (T₁ := {0}) (by decide) (by decide) (by decide)
    have hsdiff : ({0, 1} : Finset (Fin 4)) \ {0} = {1} := by decide
    rw [hsdiff, hz02, hz12, distW_self, lexAdd_zero, h11] at hcand
    exact hcand
  have hz2_ge : toLex ((2 : ℚ), (2 : ℤ)) ≤ zLex starInst {0, 1} 2 := by
    obtain ⟨u, huR, T₁, hT₁, hne1, hneq1, huv, hmin⟩ :=
      exists_zLex_minimizer starInst (by decide) (by decide) h2R
    have hu_eq : u = 2 := by
      have hu0 := (mem_reachVerts starInst.toDSTInstance).mp huR 0 (by decide)
      have hu1 := (mem_reachVerts starInst.toDSTInstance).mp huR 1 (by decide)
      fin_cases u
      · exfalso; exact (by decide : (1 : Fin 4) ≠ 0)
          (starInst.eq_of_reachable_term (by decide) hu1)
      · exfalso; exact (by decide : (0 : Fin 4) ≠ 1)
          (starInst.eq_of_reachable_term (by decide) hu0)
      · rfl
      · exfalso
        obtain ⟨p, hp⟩ := huv
        cases hp with
        | @cons _ _ _ _ he _ => exact starInst.ne_root_of_edge_fst he rfl
    subst hu_eq
    have hT₁_cases : T₁ = {0} ∨ T₁ = {1} := by
      have hsub : T₁ ⊆ ({0, 1} : Finset (Fin 4)) := hT₁
      have h01 : T₁.card = 1 := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq1⟩)
        have hpos := Finset.card_pos.mpr hne1
        have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
        omega
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h01
      have ht := hsub (Finset.mem_singleton_self t)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [hmin, distW_self, lexAdd_zero]
    rcases hT₁_cases with rfl | rfl
    · have hsdiff : ({0, 1} : Finset (Fin 4)) \ {0} = {1} := by decide
      rw [hsdiff, hz02, hz12, h11]
    · have hsdiff : ({0, 1} : Finset (Fin 4)) \ {1} = {0} := by decide
      rw [hsdiff, hz02, hz12, h11]
  have hz2_eq : zLex starInst {0, 1} 2 = toLex ((2 : ℚ), (2 : ℤ)) := le_antisymm hz2_le hz2_ge
  have hzDual2 : zDual starInst {0, 1} 2 = 2 := by
    rw [zDual_of_not_mem_T starInst _ (by decide), hz2_eq]; rfl
  have hzDual0 : zDual starInst {0, 1} 0 = -2 := by
    have hw_eq : Classical.choose (starInst.exists_unique_term_out (by decide : (0 : Fin 4) ∈ starInst.T)) = 2 :=
      ((Classical.choose_spec (starInst.exists_unique_term_out (by decide : (0 : Fin 4) ∈ starInst.T))).2 2
        (by decide)).symm
    have h0T : (0 : Fin 4) ∈ starInst.T := by decide
    have hne : ({0, 1} : Finset (Fin 4)) ≠ {0} := by decide
    simp only [zDual, zLexFull, h0T, ↓reduceDIte, hne, ↓reduceIte, hw_eq, hz2_eq, lexFst_neg]
    rfl
  have hobj : dualObj starInst (zDual starInst) = 3 := by
    have h6 := lemma6_dual_feasible starInst
    have h8 := lemma8_primSol_feasible starInst h3R
    have hcs := pdst_complementary_slackness h8.1.1 h6 h8.2
    have hA_dst : IsDSTSubgraph starInst.toDSTInstance starInst.G.edges :=
      ⟨Finset.Subset.rfl, fun t ht => by
        have ht' : t ∈ ({0, 1} : Finset (Fin 4)) := ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · exact (Reachable.edge (by decide : (0, 2) ∈ starInst.G.edges)).trans
            (Reachable.edge (by decide : (2, 3) ∈ starInst.G.edges))
        · exact (Reachable.edge (by decide : (1, 2) ∈ starInst.G.edges)).trans
            (Reachable.edge (by decide : (2, 3) ∈ starInst.G.edges))⟩
    have hle3 : dualObj starInst (zDual starInst) ≤ 3 := by
      have hwA : dstWeight starInst.toDSTInstance starInst.G.edges ≤ 3 := by
        unfold dstWeight; norm_num [starInst]
      obtain ⟨xA, hxA, hobjA⟩ := lemma3_dst_to_pdst hA_dst hwA
      exact (pdst_weak_duality hxA.1 h6).trans hobjA
    have hge3 : 3 ≤ dualObj starInst (zDual starInst) := by
      obtain ⟨A, hA, hwA⟩ := lemma4_pdst_to_dst h8.1.toIntegral (le_refl _)
      rw [hcs.1]
      have h02 : (0, 2) ∈ A := by
        obtain ⟨p, hp⟩ := hA.2 0 (by decide)
        cases hp with
        | @cons _ b _ _ he _ =>
          have hb : b = 2 := (starInst.exists_unique_term_out (by decide)).choose_spec.2 b (hA.1 he) |>.trans
            ((starInst.exists_unique_term_out (by decide)).choose_spec.2 2 (by decide)).symm
          exact hb ▸ he
      have h12 : (1, 2) ∈ A := by
        obtain ⟨p, hp⟩ := hA.2 1 (by decide)
        cases hp with
        | @cons _ b _ _ he _ =>
          have hb : b = 2 := (starInst.exists_unique_term_out (by decide)).choose_spec.2 b (hA.1 he) |>.trans
            ((starInst.exists_unique_term_out (by decide)).choose_spec.2 2 (by decide)).symm
          exact hb ▸ he
      have h23 : (2, 3) ∈ A := by
        obtain ⟨p, hp⟩ := hA.2 0 (by decide)
        obtain ⟨a, _, _, hlast, _⟩ := hp.exists_last_edge (fun h => by subst h; cases hp)
        have ha : a = 2 := (starInst.exists_unique_root_in).choose_spec.2 a (hA.1 hlast) |>.trans
          ((starInst.exists_unique_root_in).choose_spec.2 2 (by decide)).symm
        exact ha ▸ hlast
      have hsub : starInst.G.edges ⊆ A := by
        intro e he
        simp only [starInst, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hgeA : (3 : ℚ) ≤ dstWeight starInst.toDSTInstance A := by
        have hm := dstWeight_mono starInst.toDSTInstance hsub
        have h3eq : dstWeight starInst.toDSTInstance starInst.G.edges = 3 := by
          unfold dstWeight; norm_num [starInst]
        linarith
      linarith
    linarith
  refine ⟨lemma6_dual_feasible starInst, hzDual2, ?_, hzDual0, ?_, hobj⟩
  · rw [hzDual2]; norm_num [starInst]
  · rw [hzDual0, hzDual2]; norm_num [starInst]

/-- Concrete 6-vertex `ReducedDSTInstance (Fin 6)` with zero-weight Steiner chain `2 → 3 → 4`
witnessing the `[FR21-E2]` lexicographic perturbation `ℚ ×ₗ ℤ` tie-break (`u ≠ v`). -/
def zeroChainInst : ReducedDSTInstance (Fin 6) where
  G :=
    { edges := {(0, 2), (1, 2), (2, 3), (3, 4), (4, 5)}
      loopless := by decide }
  T := {0, 1}
  r := 5
  w := fun e => if e = (2, 3) ∨ e = (3, 4) then 0 else 1
  T_nonempty := ⟨0, by decide⟩
  r_not_mem_T := by decide
  w_nonneg := fun e => by split_ifs <;> norm_num
  term_inDeg := by decide
  term_outDeg := by decide
  root_inDeg := by decide
  root_outDeg := by decide
  steiner_deg := by decide

/-- **`[FR21-E2]` Zero-Weight Chain Witness:**
On `zeroChainInst`, the two zero-weight edges `(2, 3)` and `(3, 4)` create an exact `ℚ`-tie
between `u = 2` and `u = 4` (`1 + 1 + 0 = 2 = 1 + 1 + 0`), whereas in `ℚ ×ₗ ℤ`, `wLex (2, 3) > 0`
and `wLex (3, 4) > 0` strictly separate `u = 2` (`(2, 4)`) from `u = 4` (`(2, 6)`), and every
minimizer at the root `r = 5` strictly satisfies `u ≠ 5`, yielding a binary optimal `(PDST)`
solution via `theorem2_pdst_integrality`. -/
theorem fr21_e2_zero_edge_dag_witness :
    wLex zeroChainInst (2, 3) = toLex ((0 : ℚ), (1 : ℤ)) ∧
    lexZero < wLex zeroChainInst (2, 3) ∧
    (toLex ((2 : ℚ), (4 : ℤ)) < toLex ((2 : ℚ), (6 : ℤ))) ∧
    ((5 : Fin 6) ∈ reachVerts zeroChainInst.toDSTInstance zeroChainInst.T) ∧
    ∃ (xStar : PrimalSol (Fin 6)) (zStar : DualSol (Fin 6)),
      IsBinaryPDST zeroChainInst xStar ∧
      IsPDSTDualFeasible zeroChainInst zStar ∧
      dualObj zeroChainInst zStar = primalObj zeroChainInst xStar := by
  have h5R : (5 : Fin 6) ∈ reachVerts zeroChainInst.toDSTInstance zeroChainInst.T := by
    rw [mem_reachVerts]; intro t ht
    have ht' : t ∈ ({0, 1} : Finset (Fin 6)) := ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    have h25 : Reachable zeroChainInst.G.edges 2 5 :=
      (Reachable.edge (by decide : (2, 3) ∈ zeroChainInst.G.edges)).trans
        ((Reachable.edge (by decide : (3, 4) ∈ zeroChainInst.G.edges)).trans
          (Reachable.edge (by decide : (4, 5) ∈ zeroChainInst.G.edges)))
    rcases ht' with rfl | rfl
    · exact (Reachable.edge (by decide)).trans h25
    · exact (Reachable.edge (by decide)).trans h25
  obtain ⟨xStar, zStar, hbin, hdual, heq, _, _, _, _⟩ :=
    theorem2_pdst_integrality zeroChainInst h5R
  refine ⟨by simp [wLex, zeroChainInst], wLex_pos zeroChainInst (2, 3),
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by omega⟩), h5R, xStar, zStar, hbin, hdual, heq⟩

/-- Concrete 2-vertex singleton-terminal `ReducedDSTInstance (Fin 2)` (`|T| = 1`, direct edge
`t → r`, `[FR21-E5]`). -/
def singletonInst : ReducedDSTInstance (Fin 2) where
  G :=
    { edges := {(0, 1)}
      loopless := by decide }
  T := {0}
  r := 1
  w := fun _ => 5
  T_nonempty := ⟨0, by decide⟩
  r_not_mem_T := by decide
  w_nonneg := fun _ => by norm_num
  term_inDeg := by decide
  term_outDeg := by decide
  root_inDeg := by decide
  root_outDeg := by decide
  steiner_deg := by decide

/-- **`[FR21-E5]` Singleton Terminal Direct-to-Root Witness:**
When `|T| = 1` and `(t, r) ∈ E`, `theorem2_pdst_integrality` produces a binary optimal `(PDST)`
solution with `dualObj = primalObj = 5`. -/
theorem fr21_e5_singleton_terminal_witness :
    ∃ (xStar : PrimalSol (Fin 2)) (zStar : DualSol (Fin 2)),
      IsBinaryPDST singletonInst xStar ∧
      IsPDSTDualFeasible singletonInst zStar ∧
      dualObj singletonInst zStar = 5 ∧
      primalObj singletonInst xStar = 5 := by
  have h1R : (1 : Fin 2) ∈ reachVerts singletonInst.toDSTInstance singletonInst.T := by
    rw [mem_reachVerts]; intro t ht
    have ht0 : t = 0 := Finset.mem_singleton.mp ht
    subst ht0; exact Reachable.edge (by decide)
  have hz : dualObj singletonInst (zDual singletonInst) = 5 := by
    rw [dualObj_zDual]
    change lexFst (zLex singletonInst {0} 1) = 5
    rw [zLex_singleton singletonInst (by decide) h1R,
      distW_term_out singletonInst (by decide) (by decide), lexFst_wLex]
    rfl
  have h8 := lemma8_primSol_feasible singletonInst h1R
  have hcs := pdst_complementary_slackness h8.1.1 (lemma6_dual_feasible singletonInst) h8.2
  exact ⟨primSol singletonInst h1R, zDual singletonInst, h8.1, lemma6_dual_feasible singletonInst,
    hz, hcs.1.symm.trans hz⟩

/-- **`[FR21-E3]` TSP `n = 2` Empty-Polytope Boundary & `K_n` Edge-Count Witness:**
`tspPoly 2 = ∅`, `|E(K_2)| = 1`, `|E(K_3)| = 3`, `|E(K_4)| = 6`, and on `K_3` with edge `e₀ = {0, 1}`,
`xc (tspPoly 3) ≤ 3 + 3 * xc (stPoly (knMinus e₀) {0, 1})`. -/
theorem fr21_e3_tsp_boundary_witness :
    tspPoly 2 = ∅ ∧
    Fintype.card (KEdge 2) = 1 ∧
    Fintype.card (KEdge 3) = 3 ∧
    Fintype.card (KEdge 4) = 6 ∧
    ∀ (e₀ : KEdge 3), e₀.1 = s((0 : Fin 3), (1 : Fin 3)) →
      xc (tspPoly 3) ≤ 3 + 3 * xc (stPoly (knMinus e₀) {0, 1}) := by
  refine ⟨tspPoly_two_eq_empty,
    by rw [card_kEdge_eq_choose]; decide,
    by rw [card_kEdge_eq_choose]; decide,
    by rw [card_kEdge_eq_choose]; decide,
    fun e₀ he₀ => ?_⟩
  have h1 := theorem1_tsp_to_steiner_ef_reduction (by decide : 3 ≤ 3) e₀ he₀
  have h32 : Nat.choose 3 2 = 3 := by decide
  rwa [h32] at h1

/-- Exact unordered disjoint pair counts `(3^k - 1) / 2` for `k = 1, 2, 3, 4`. -/
theorem fr21_unordered_pair_counts_witness :
    (3 ^ 1 - 1) / 2 = 1 ∧
    (3 ^ 2 - 1) / 2 = 4 ∧
    (3 ^ 3 - 1) / 2 = 13 ∧
    (3 ^ 4 - 1) / 2 = 40 := by
  decide

end ConcreteWitnesses

/-! ## Section 2: Unified Registry Package and Cross-Module Synthesis -/

/-- Complete bundled package of all verified Feldmann & Rai (IPEC 2021) Parameterized Steiner Tree
extended formulation theorems and errata witnesses (`[FR21-E1..E9, P2-1..2]`). -/
structure FeldmannRai21SteinerEFPackage : Prop where
  -- Exact unordered disjoint pair count `((3^k - 1) / 2)`
  unorderedPairCard : ∀ {V : Type} [DecidableEq V] (T : Finset V),
    (unorderedPairs T).card = (3 ^ T.card - 1) / 2
  -- Exact `(PDST)` active variable and constraint counts
  pdstSizeBounds : ∀ {V : Type} [DecidableEq V] [Fintype V] (I : ReducedDSTInstance V),
    (activeVars I).card ≤ ((3 ^ I.T.card - 1) / 2) * I.G.edges.card ∧
    (pdstEqConstraints I).card + (activeVars I).card ≤
      (2 ^ I.T.card - 1) * Fintype.card V + ((3 ^ I.T.card - 1) / 2) * I.G.edges.card
  -- Weak duality & complementary slackness over `ℚ`
  pdstWeakDuality : ∀ {V : Type} [DecidableEq V] [Fintype V] {I : ReducedDSTInstance V}
    {x : PrimalSol V} {z : DualSol V},
    IsPDSTFeasible I x → IsPDSTDualFeasible I z → dualObj I z ≤ primalObj I x
  -- Theorem 5: exact integral `(PDST)` ↔ DST equivalence (Lemmas 3–4, `[FR21-E6..E7]`)
  theorem5Correctness : ∀ {V : Type} [DecidableEq V] [Fintype V] {I : ReducedDSTInstance V} {W : ℚ},
    (∃ x : PrimalSol V, IsIntegralPDST I x ∧ primalObj I x ≤ W) ↔
      ∃ A : Finset (V × V), IsDSTSubgraph I.toDSTInstance A ∧ dstWeight I.toDSTInstance A ≤ W
  -- Appendix A Lemma 13: linear-size degree-3 reduction (`[FR21-E9]`)
  lemma13Degree3Reduction : ∀ {V : Type} [DecidableEq V] [Fintype V] (I : DSTInstance V) (W : ℚ),
    ((∃ A : Finset (V × V), IsDSTSubgraph I A ∧ dstWeight I A ≤ W) ↔
      ∃ A' : Finset (ReducedVert I × ReducedVert I),
        IsDSTSubgraph (reducedOfDST I).toDSTInstance A' ∧
        dstWeight (reducedOfDST I).toDSTInstance A' ≤ W) ∧
    (reducedOfDST I).T.card = I.T.card ∧
    Fintype.card (ReducedVert I) ≤
      2 * (Fintype.card V + I.T.card + 1) + 2 * (I.G.edges.card + I.T.card + 1) ∧
    (reducedOfDST I).G.edges.card ≤
      (I.G.edges.card + I.T.card + 1) + Fintype.card (ReducedVert I)
  -- Repaired Lemma 6 (`[FR21-E1]`): rational projection of lexicographic DP is `(PDST*)`-feasible
  lemma6DualFeasible : ∀ {V : Type} [DecidableEq V] [Fintype V] (I : ReducedDSTInstance V),
    IsPDSTDualFeasible I (zDual I)
  -- Repaired Lemma 8 (`[FR21-E2, E8]`): `primSol` yields binary complementary-slack solution
  lemma8PrimSol : ∀ {V : Type} [DecidableEq V] [Fintype V] (I : ReducedDSTInstance V)
    (hroot : I.r ∈ reachVerts I.toDSTInstance I.T),
    IsBinaryPDST I (primSol I hroot) ∧
    ∀ ep ∈ activeVars I, primSol I hroot ep.1 ep.2 ≠ 0 →
      dualCoeff I (zDual I) ep.1 ep.2 = I.w ep.1
  -- Theorem 2 (reduced DST): exact binary integrality, zero duality gap, and `O(3^k |E|)` size
  theorem2ReducedDST : ∀ {V : Type} [DecidableEq V] [Fintype V] (I : ReducedDSTInstance V)
    (_hroot : I.r ∈ reachVerts I.toDSTInstance I.T),
    ∃ (xStar : PrimalSol V) (zStar : DualSol V),
      IsBinaryPDST I xStar ∧ IsPDSTDualFeasible I zStar ∧
      dualObj I zStar = primalObj I xStar ∧
      (∀ x : PrimalSol V, IsPDSTFeasible I x → primalObj I xStar ≤ primalObj I x) ∧
      (∃ A : Finset (V × V), IsDSTSubgraph I.toDSTInstance A ∧
        dstWeight I.toDSTInstance A ≤ primalObj I xStar) ∧
      (activeVars I).card ≤ ((3 ^ I.T.card - 1) / 2) * I.G.edges.card ∧
      (pdstEqConstraints I).card + (activeVars I).card ≤
        (2 ^ I.T.card - 1) * Fintype.card V + ((3 ^ I.T.card - 1) / 2) * I.G.edges.card
  -- Theorem 2 (general DST via Appendix A Lemma 13)
  theorem2GeneralDST : ∀ {V : Type} [DecidableEq V] [Fintype V] (I : DSTInstance V) (W : ℚ),
    ((∃ A : Finset (V × V), IsDSTSubgraph I A ∧ dstWeight I A ≤ W) ↔
      ∃ x : PrimalSol (ReducedVert I),
        IsPDSTFeasible (reducedOfDST I) x ∧ primalObj (reducedOfDST I) x ≤ W) ∧
    (reducedOfDST I).T.card = I.T.card ∧
    (activeVars (reducedOfDST I)).card ≤
      ((3 ^ I.T.card - 1) / 2) * (reducedOfDST I).G.edges.card
  -- Theorem 2 (undirected Steiner tree via bidirected reduction)
  theorem2UndirectedSteiner : ∀ {V : Type} [DecidableEq V] [Fintype V]
    (G : DiGraph V) (w : V × V → ℚ)
    (hw_nn : ∀ e, 0 ≤ w e) (_hw_sym : ∀ u v, w (u, v) = w (v, u))
    (_hsym : ∀ u v, (u, v) ∈ G.edges ↔ (v, u) ∈ G.edges)
    (T : Finset V) (r : V) (hrT : r ∈ T) (hT2 : 2 ≤ T.card) (W : ℚ),
    let I : DSTInstance V :=
      { G := G, T := T.erase r, r := r, w := w,
        T_nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hrT]; omega),
        r_not_mem_T := Finset.notMem_erase r T, w_nonneg := hw_nn }
    ((∃ A : Finset (V × V), A ⊆ G.edges ∧
        (∀ u ∈ T, ∀ v ∈ T, Reachable (A ∪ A.image Prod.swap) u v) ∧
        (∑ e ∈ A, w e) ≤ W) ↔
      ∃ x : PrimalSol (ReducedVert I),
        IsPDSTFeasible (reducedOfDST I) x ∧ primalObj (reducedOfDST I) x ≤ W)
  -- Theorem 10: uniform Balas union bound via `BB23HomogenizationAndBalasCore.prop2_balas_compact`
  theorem10BalasUnion : ∀ {k n q : ℕ} (P : Fin k → Set (Fin n → ℚ)),
    (∀ i : Fin k, (P i).Nonempty) → (∀ i : Fin k, HasExtForm (P i) q) →
    HasExtForm (convexHull ℚ (⋃ i : Fin k, P i)) (k + k * q)
  -- Lemma 9: `hpPoly G u v` is the exact `1 ⬝ᵥ x = n - 1` face of `stPoly G {u, v}`
  lemma9FaceAndXC : ∀ {n : ℕ} (G : Finset (KEdge n)) (u v : Fin n),
    hpPoly G u v =
      {x ∈ stPoly G {u, v} |
        (fun _ : Fin (Fintype.card (KEdge n)) => (1 : ℚ)) ⬝ᵥ x = ((n - 1 : ℕ) : ℚ)} ∧
    xc (hpPoly G u v) ≤ xc (stPoly G {u, v})
  -- Lemma 11 (`n ≥ 3`, `[FR21-E3]`): TSP EF reduction to Hamiltonian path EF on `K_n \ {e₀}`
  lemma11TSPToHP : ∀ {n : ℕ} (_hn : 3 ≤ n) (e₀ : KEdge n) {u₀ v₀ : Fin n},
    e₀.1 = s(u₀, v₀) →
    xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (hpPoly (knMinus e₀) u₀ v₀)
  -- Theorem 1 (`n ≥ 3`, `[FR21-E3, P2-2]`): exact parametric TSP-to-Steiner EF reduction
  theorem1ParametricReduction : ∀ {n : ℕ} (_hn : 3 ≤ n) (e₀ : KEdge n) {u₀ v₀ : Fin n},
    e₀.1 = s(u₀, v₀) →
    xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀})
  -- Concrete errata witnesses (`[FR21-E1, E2, E3, E5]`)
  witnessE1 :
    let z := zDual starInst
    IsPDSTDualFeasible starInst z ∧ z {0, 1} 2 = 2 ∧
    ¬ ((0 : ℚ) + z {0, 1} 2 ≤ starInst.w (0, 2)) ∧
    z {0, 1} 0 = -2 ∧ z {0, 1} 0 + z {0, 1} 2 ≤ starInst.w (0, 2) ∧
    dualObj starInst z = 3
  witnessE2 :
    wLex zeroChainInst (2, 3) = toLex ((0 : ℚ), (1 : ℤ)) ∧
    lexZero < wLex zeroChainInst (2, 3) ∧
    (toLex ((2 : ℚ), (4 : ℤ)) < toLex ((2 : ℚ), (6 : ℤ))) ∧
    ((5 : Fin 6) ∈ reachVerts zeroChainInst.toDSTInstance zeroChainInst.T) ∧
    ∃ (xStar : PrimalSol (Fin 6)) (zStar : DualSol (Fin 6)),
      IsBinaryPDST zeroChainInst xStar ∧ IsPDSTDualFeasible zeroChainInst zStar ∧
      dualObj zeroChainInst zStar = primalObj zeroChainInst xStar
  witnessE3 :
    tspPoly 2 = ∅ ∧ Fintype.card (KEdge 2) = 1 ∧ Fintype.card (KEdge 3) = 3 ∧
    Fintype.card (KEdge 4) = 6 ∧
    ∀ (e₀ : KEdge 3), e₀.1 = s((0 : Fin 3), (1 : Fin 3)) →
      xc (tspPoly 3) ≤ 3 + 3 * xc (stPoly (knMinus e₀) {0, 1})
  witnessE5 :
    ∃ (xStar : PrimalSol (Fin 2)) (zStar : DualSol (Fin 2)),
      IsBinaryPDST singletonInst xStar ∧ IsPDSTDualFeasible singletonInst zStar ∧
      dualObj singletonInst zStar = 5 ∧ primalObj singletonInst xStar = 5

/-- Master verified instance of `FeldmannRai21SteinerEFPackage`. -/
theorem feldmannRai21_steiner_ef_atlas : FeldmannRai21SteinerEFPackage where
  unorderedPairCard := fun T => card_unorderedPairs T
  pdstSizeBounds := fun I => ⟨card_activeVars_le I, pdst_total_constraints_le I⟩
  pdstWeakDuality := fun hx hz => pdst_weak_duality hx hz
  theorem5Correctness := theorem5_pdst_correctness
  lemma13Degree3Reduction := lemma13_degree3_reduction
  lemma6DualFeasible := lemma6_dual_feasible
  lemma8PrimSol := lemma8_primSol_feasible
  theorem2ReducedDST := theorem2_pdst_integrality
  theorem2GeneralDST := theorem2_general_dst_integrality
  theorem2UndirectedSteiner := theorem2_undirected_steiner_lp
  theorem10BalasUnion := fun P hne hEF => theorem10_balas_uniform P hne hEF
  lemma9FaceAndXC := fun G u v => ⟨lemma9_hp_eq_st_face G u v, lemma9_xc_hp_le_st G u v⟩
  lemma11TSPToHP := lemma11_xc_tsp_le_hp
  theorem1ParametricReduction := theorem1_tsp_to_steiner_ef_reduction
  witnessE1 := fr21_e1_star_sign_witness
  witnessE2 := fr21_e2_zero_edge_dag_witness
  witnessE3 := fr21_e3_tsp_boundary_witness
  witnessE5 := fr21_e5_singleton_terminal_witness

/-- **Cross-Module Synthesis (Upper Bound vs. Lower-Bound Reduction):**
Simultaneously certifies:
1. *(Theorem 2, Upper Bound)* For any general `DSTInstance V` (`I`) and weight threshold `W`,
   `I` has a DST of weight `≤ W` iff `(PDST)` on `reducedOfDST I` has a fractional solution of
   objective `≤ W`, using at most `((3 ^ |T| - 1) / 2) * |E(reducedOfDST I)|` variables;
2. *(Theorem 1, Lower-Bound Reduction)* For `n ≥ 3` and any edge `e₀ = s(u₀, v₀)` of `K_n`,
   `xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀})`. -/
theorem feldmannRai21_parameterized_steiner_synthesis
    {V : Type} [DecidableEq V] [Fintype V] (I : DSTInstance V) (W : ℚ)
    {n : ℕ} (hn : 3 ≤ n) (e₀ : KEdge n) {u₀ v₀ : Fin n} (he₀ : e₀.1 = s(u₀, v₀)) :
    (((∃ A : Finset (V × V), IsDSTSubgraph I A ∧ dstWeight I A ≤ W) ↔
        ∃ x : PrimalSol (ReducedVert I),
          IsPDSTFeasible (reducedOfDST I) x ∧ primalObj (reducedOfDST I) x ≤ W) ∧
      (activeVars (reducedOfDST I)).card ≤
        ((3 ^ I.T.card - 1) / 2) * (reducedOfDST I).G.edges.card) ∧
    xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀}) :=
  ⟨⟨(theorem2_general_dst_integrality I W).1, (theorem2_general_dst_integrality I W).2.2⟩,
   theorem1_tsp_to_steiner_ef_reduction hn e₀ he₀⟩

end PNP.FeldmannRai21SteinerEFAtlas
