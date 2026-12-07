/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthSequentLKCore
import PNP.SipserDepthTautologiesCore
import PNP.SipserDepthPHPUpperBound
import PNP.ResKSwitchingAndSeparations
import PNP.QuasiPolyAC0FregeAndResPolylogWPHP

/-!
# Krajíček (1994) `LK_0 ≡_p DAGRes`, Alternating Sipser Formulas, & `LK_d` Upper Bounds

This module builds on `PNP.BoundedDepthSequentLKCore` and established witness and upper-bound
constructions in `PNP.SipserDepthTautologiesCore`, `PNP.SipserDepthPHPUpperBound`,
`PNP.ResKSwitchingAndSeparations`, and `PNP.QuasiPolyAC0FregeAndResPolylogWPHP` to develop the
upper-bound and structural foundation for Jan Krajíček's constant-depth sequent calculus hierarchy
(*Lower Bounds to the Size of Constant-Depth Propositional Proofs*, J. Symbolic Logic 59(1):73–86,
1994, `doi:10.2307/2275250`).

## Main Components

1. **Section 1 (`LK_0 ≡_p DAGRes`):**
   - `dagRes_to_lk0_poly`: compiles every `DAGResProof cnf` into a depth-`0` `LKRefutation cnf 0`
     emitting exactly `3` `LKStep`s per `DAGResStep` (every sequent of size `≤ 2 * n + 2`),
     proving `lk0_p_simulates_dagRes`.
   - `lk0_to_dagRes_poly`: compiles every `LKRefutation cnf 0` into a `DAGResProof cnf` with
     `δ.size ≤ 2 * π.steps.length ≤ 2 * π.symbolSize`, by classifying depth-`0` formulas into
     Boolean constants or literals and filtering syntactically tautological sequents; proves
     `dagRes_p_simulates_lk0` and `lk0_p_equiv_dagRes`.
2. **Section 2 (Alternating Sipser Formulas in `LKFormula`):**
   - `lkSipser d w topOr`: embeds the alternating depth-`d`, fan-in-`w` Sipser formula into
     `LKFormula (w ^ d)` with exact depth `d`, size `≤ (w + 1) ^ d`, and exact OR/AND semantics.
   - `lkSipser_one_not_depth_zero`: proves directly that for `w ≥ 2`, no depth-`0`
     `LKFormula (w ^ 1)` computes `lkSipser 1 w true` regardless of size.
   - `lkSipserTautology_derivable`: constructs the 2-step `LK_d` derivation of the depth-`d`
     excluded-middle Sipser sequent `⊢ ¬(lkSipser d w true), lkSipser d w true`.
3. **Section 3 (Depth-Stratified Unsatisfiable CNF Families & `LK_d` Upper Bounds):**
   - `resK_to_lk_poly` / `lk_p_simulates_resK`: uniform polynomial `Res(k) ≤_p LK_d` (`d ≥ 1`).
   - `krajicekLevel0CNF m := e3OrdXorCNF m 1`: unsatisfiable 3-CNF family with a constructive
     polynomial-size `LK_1` refutation (`krajicekLevel0CNF_lk1_poly_ub`).
   - `wphpSq_lk1_quasipoly_ub` and `wphp2n_lk4_quasipoly_ub`: quasipolynomial `LK_1` and `LK_4`
     refutations for `WPHP(n², n)` and `WPHP(2n, n)`.
   - `phpCNF_lk_subexp_ub`: depth-`(2K + 1)` subexponential `LK` refutations of `phpCNF n`.
   - `krajicekDepthCNF d N := depthSepCNF d N`: genuine unsatisfiable CNF family with linear
     size/variable bounds and polynomial-size `LK_{sepTargetDepth d}` refutations.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekSipserAndDepthHierarchyCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.BoundedDepthSequentLKCore
open PNP.SipserDepthTautologies
open PNP.SipserDepthPHPUpperBound
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.WeakPigeonholeComposition
open PNP.ParisWilkieWoodsHalvingCompiler
open PNP.TC0Frege
open PNP.BussPudlakLiarGame

/-! ## Section 1: Exact `LK_0 ≡_p DAGRes` Mutual Polynomial Simulation -/

/-! ### Part 1A: `DAGRes → LK_0` (3 Depth-`0` Steps per Resolution Step) -/

/-- Translate a single `DAGResStep` (at step index `k`, so prior step `j` sits at LK trace index
`3 * j + 2`) into exactly `3` depth-`0` `LKStep`s whose third step derives `clauseToLKSequent`. -/
def dagStepToLK0 {n : Nat} (k : Nat) : DAGResStep n → List (LKStep n)
  | .axiomClause c => [.hyp c, .hyp c, .hyp c]
  | .weaken idx c =>
      let S := clauseToLKSequent c
      [.struct (3 * idx + 2) S.lhs S.rhs,
       .struct (3 * idx + 2) S.lhs S.rhs,
       .struct (3 * idx + 2) S.lhs S.rhs]
  | .resolve v iL iR c =>
      let S := clauseToLKSequent c
      [.struct (3 * iL + 2) S.lhs (.var v :: S.rhs),
       .struct (3 * iR + 2) (.var v :: S.lhs) S.rhs,
       .cut (3 * k) (3 * k + 1) (.var v) S.lhs S.rhs]

/-- Translate a list of `DAGResStep`s starting from step index `k` into depth-`0` `LKStep`s. -/
def dagStepsToLK0 {n : Nat} : Nat → List (DAGResStep n) → List (LKStep n)
  | _, [] => []
  | k, s :: ss => dagStepToLK0 k s ++ dagStepsToLK0 (k + 1) ss

private theorem dagStepToLK0_length {n : Nat} (k : Nat) (s : DAGResStep n) :
    (dagStepToLK0 k s).length = 3 := by
  cases s <;> rfl

private theorem dagStepsToLK0_length {n : Nat} (k : Nat) (ss : List (DAGResStep n)) :
    (dagStepsToLK0 k ss).length = 3 * ss.length := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [dagStepsToLK0]
      rw [List.length_append, dagStepToLK0_length, ih, List.length_cons]
      omega

private theorem dagStepToLK0_depth {n : Nat} (k : Nat) (s : DAGResStep n) :
    ∀ t ∈ dagStepToLK0 k s, t.sequent.depth = 0 := by
  cases s with
  | axiomClause c =>
      intro t ht
      simp only [dagStepToLK0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact clauseToLKSequent_depth c
  | weaken idx c =>
      intro t ht
      simp only [dagStepToLK0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact clauseToLKSequent_depth c
  | resolve v iL iR c =>
      intro t ht
      simp only [dagStepToLK0, List.mem_cons, List.not_mem_nil, or_false] at ht
      have hd := clauseToLKSequent_depth c
      have hL : LKFormula.depth.maxDepth (clauseToLKSequent c).lhs = 0 := by
        dsimp only [LKSequent.depth] at hd; omega
      have hR : LKFormula.depth.maxDepth (clauseToLKSequent c).rhs = 0 := by
        dsimp only [LKSequent.depth] at hd; omega
      rcases ht with rfl | rfl | rfl
      · dsimp only [LKStep.sequent, LKSequent.depth, LKFormula.depth.maxDepth, LKFormula.depth]
        rw [hL, hR]; rfl
      · dsimp only [LKStep.sequent, LKSequent.depth, LKFormula.depth.maxDepth, LKFormula.depth]
        rw [hL, hR]; rfl
      · exact hd

private theorem dagStepToLK0_size_le {n : Nat} (k : Nat) (s : DAGResStep n) :
    ∀ t ∈ dagStepToLK0 k s, t.sequent.size ≤ 2 * n + 2 := by
  cases s with
  | axiomClause c =>
      intro t ht
      simp only [dagStepToLK0, List.mem_cons, List.not_mem_nil, or_false] at ht
      have hsz := clauseToLKSequent_size_le c
      rcases ht with rfl | rfl | rfl <;> dsimp only [LKStep.sequent, LKSequent.size] at hsz ⊢ <;> omega
  | weaken idx c =>
      intro t ht
      simp only [dagStepToLK0, List.mem_cons, List.not_mem_nil, or_false] at ht
      have hsz := clauseToLKSequent_size_le c
      rcases ht with rfl | rfl | rfl <;> dsimp only [LKStep.sequent, LKSequent.size] at hsz ⊢ <;> omega
  | resolve v iL iR c =>
      intro t ht
      simp only [dagStepToLK0, List.mem_cons, List.not_mem_nil, or_false] at ht
      have hsz := clauseToLKSequent_size_le c
      rcases ht with rfl | rfl | rfl
      · dsimp only [LKStep.sequent, LKSequent.size, LKFormula.size.sumSize, LKFormula.size]
        dsimp only [LKSequent.size] at hsz
        omega
      · dsimp only [LKStep.sequent, LKSequent.size, LKFormula.size.sumSize, LKFormula.size]
        dsimp only [LKSequent.size] at hsz
        omega
      · dsimp only [LKStep.sequent]
        exact Nat.le_trans hsz (by omega)

private theorem clauseToLKSequent_subset_of_clause_subset {n : Nat} {c₀ c : Clause n}
    (hsub : ∀ lt ∈ c₀, lt ∈ c) :
    listSubsetBool (clauseToLKSequent c₀).lhs (clauseToLKSequent c).lhs = true ∧
    listSubsetBool (clauseToLKSequent c₀).rhs (clauseToLKSequent c).rhs = true := by
  constructor
  · refine (listSubsetBool_eq_true_iff _ _).mpr fun φ hφ => ?_
    obtain ⟨v, rfl, hm⟩ := mem_clauseNegVars_iff.mp hφ
    exact mem_clauseNegVars_iff.mpr ⟨v, rfl, hsub _ hm⟩
  · refine (listSubsetBool_eq_true_iff _ _).mpr fun φ hφ => ?_
    obtain ⟨v, rfl, hm⟩ := mem_clausePosVars_iff.mp hφ
    exact mem_clausePosVars_iff.mpr ⟨v, rfl, hsub _ hm⟩

private theorem dagStepToLK0_valid {n : Nat} {cnf : CNF n} {prevC : List (Clause n)}
    {prevS : List (LKSequent n)} {s : DAGResStep n}
    (hlen : prevS.length = 3 * prevC.length)
    (hinv : ∀ j < prevC.length, ∀ c, prevC[j]? = some c →
      prevS[3 * j + 2]? = some (clauseToLKSequent c))
    (hv : s.isValid cnf prevC = true) :
    lkStepsValid cnf prevS (dagStepToLK0 prevC.length s) = true ∧
    (lkRun prevS (dagStepToLK0 prevC.length s)).length = 3 * (prevC.length + 1) ∧
    (∀ j < prevC.length + 1, ∀ c, GetElem?.getElem? (prevC ++ [s.clause]) j = some c →
      GetElem?.getElem? (lkRun prevS (dagStepToLK0 prevC.length s)) (3 * j + 2) =
        some (clauseToLKSequent c)) := by
  have hrun_len : (lkRun prevS (dagStepToLK0 prevC.length s)).length = 3 * (prevC.length + 1) := by
    rw [lkRun_length, hlen, dagStepToLK0_length]; omega
  have hlast_seq : ∀ t₀ t₁ t₂ : LKStep n,
      t₂.sequent = clauseToLKSequent s.clause →
      ∀ j < prevC.length + 1, ∀ c, GetElem?.getElem? (prevC ++ [s.clause]) j = some c →
        GetElem?.getElem? (lkRun prevS [t₀, t₁, t₂]) (3 * j + 2) =
          some (clauseToLKSequent c) := by
    intro t₀ t₁ t₂ ht₂ j hj c hc
    by_cases hlt : j < prevC.length
    · rw [List.getElem?_append_left hlt] at hc
      have hidx : 3 * j + 2 < prevS.length := by omega
      rw [lkRun_getElem?_of_lt _ prevS (3 * j + 2) hidx]
      exact hinv j hlt c hc
    · have hj_eq : j = prevC.length := by omega
      subst hj_eq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hc
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      rw [lkRun_eq_append_map, List.getElem?_append_right (by omega)]
      have hsub : 3 * prevC.length + 2 - prevS.length = 2 := by omega
      rw [hsub]
      simp [ht₂]
  cases s with
  | axiomClause c =>
      dsimp only [DAGResStep.isValid] at hv
      have hval : lkStepsValid cnf prevS (dagStepToLK0 prevC.length (.axiomClause c)) = true := by
        simp [dagStepToLK0, lkStepsValid, LKStep.isValid, hv]
      exact ⟨hval, hrun_len, hlast_seq _ _ _ rfl⟩
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hget : prevC[idx]? with
      | none => rw [hget] at hv; cases hv
      | some c₀ =>
          rw [hget] at hv
          have hidx_lt : idx < prevC.length := by
            by_contra hge
            have hnone : prevC[idx]? = none := List.getElem?_eq_none (by omega)
            rw [hnone] at hget; cases hget
          have hS0 : prevS[3 * idx + 2]? = some (clauseToLKSequent c₀) := hinv idx hidx_lt c₀ hget
          have hsub_c : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
            of_decide_eq_true (List.all_eq_true.mp hv lt hlt)
          obtain ⟨hsubL, hsubR⟩ := clauseToLKSequent_subset_of_clause_subset hsub_c
          have hlt3 : 3 * idx + 2 < prevS.length := by omega
          have hval : lkStepsValid cnf prevS (dagStepToLK0 prevC.length (.weaken idx c)) = true := by
            have hlt3' : 3 * idx + 2 < (prevS ++ [clauseToLKSequent c]).length := by
              rw [List.length_append, List.length_singleton]; omega
            dsimp only [dagStepToLK0, lkStepsValid, LKStep.isValid, LKStep.sequent]
            simp only [hS0, hsubL, hsubR, List.getElem?_append_left hlt3,
              List.getElem?_append_left hlt3', Bool.and_self]
          exact ⟨hval, hrun_len, hlast_seq _ _ _ rfl⟩
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hL : prevC[iL]? with
      | none => rw [hL] at hv; cases hv
      | some cL =>
          cases hR : prevC[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some cR =>
              rw [hL, hR] at hv
              simp only [Bool.and_eq_true] at hv
              obtain ⟨⟨⟨hvL, hvR⟩, hallL⟩, hallR⟩ := hv
              have hiL_lt : iL < prevC.length := by
                by_contra hge
                have := List.getElem?_eq_none (l := prevC) (i := iL) (by omega)
                rw [this] at hL; cases hL
              have hiR_lt : iR < prevC.length := by
                by_contra hge
                have := List.getElem?_eq_none (l := prevC) (i := iR) (by omega)
                rw [this] at hR; cases hR
              have hSL : prevS[3 * iL + 2]? = some (clauseToLKSequent cL) :=
                hinv iL hiL_lt cL hL
              have hSR : prevS[3 * iR + 2]? = some (clauseToLKSequent cR) :=
                hinv iR hiR_lt cR hR
              have hL_lhs : listSubsetBool (clauseToLKSequent cL).lhs
                  (clauseToLKSequent c).lhs = true := by
                refine (listSubsetBool_eq_true_iff _ _).mpr fun φ hφ => ?_
                obtain ⟨u, rfl, hm⟩ := mem_clauseNegVars_iff.mp hφ
                have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hallL ⟨u, false⟩ hm)
                rcases hor with heq | hmem
                · have := of_decide_eq_true heq; cases this
                · exact mem_clauseNegVars_iff.mpr ⟨u, rfl, of_decide_eq_true hmem⟩
              have hL_rhs : listSubsetBool (clauseToLKSequent cL).rhs
                  (.var v :: (clauseToLKSequent c).rhs) = true := by
                refine (listSubsetBool_eq_true_iff _ _).mpr fun φ hφ => ?_
                obtain ⟨u, rfl, hm⟩ := mem_clausePosVars_iff.mp hφ
                have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hallL ⟨u, true⟩ hm)
                rcases hor with heq | hmem
                · have hlit := of_decide_eq_true heq
                  have hu : u = v := congrArg Lit.var hlit
                  subst hu; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _
                    (mem_clausePosVars_iff.mpr ⟨u, rfl, of_decide_eq_true hmem⟩)
              have hR_lhs : listSubsetBool (clauseToLKSequent cR).lhs
                  (.var v :: (clauseToLKSequent c).lhs) = true := by
                refine (listSubsetBool_eq_true_iff _ _).mpr fun φ hφ => ?_
                obtain ⟨u, rfl, hm⟩ := mem_clauseNegVars_iff.mp hφ
                have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hallR ⟨u, false⟩ hm)
                rcases hor with heq | hmem
                · have hlit := of_decide_eq_true heq
                  have hu : u = v := congrArg Lit.var hlit
                  subst hu; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _
                    (mem_clauseNegVars_iff.mpr ⟨u, rfl, of_decide_eq_true hmem⟩)
              have hR_rhs : listSubsetBool (clauseToLKSequent cR).rhs
                  (clauseToLKSequent c).rhs = true := by
                refine (listSubsetBool_eq_true_iff _ _).mpr fun φ hφ => ?_
                obtain ⟨u, rfl, hm⟩ := mem_clausePosVars_iff.mp hφ
                have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hallR ⟨u, true⟩ hm)
                rcases hor with heq | hmem
                · have := of_decide_eq_true heq; cases this
                · exact mem_clausePosVars_iff.mpr ⟨u, rfl, of_decide_eq_true hmem⟩
              have hiR_prev : 3 * iR + 2 < prevS.length := by omega
              let S := clauseToLKSequent c
              let S1 : LKSequent n := ⟨S.lhs, .var v :: S.rhs⟩
              let S2 : LKSequent n := ⟨.var v :: S.lhs, S.rhs⟩
              have hget1 : GetElem?.getElem? (prevS ++ [S1] ++ [S2]) (3 * prevC.length) = some S1 := by
                rw [List.append_assoc, List.getElem?_append_right (by omega)]
                have h0 : 3 * prevC.length - prevS.length = 0 := by omega
                rw [h0]; rfl
              have hget2 : GetElem?.getElem? (prevS ++ [S1] ++ [S2]) (3 * prevC.length + 1) = some S2 := by
                rw [List.append_assoc, List.getElem?_append_right (by omega)]
                have h1 : 3 * prevC.length + 1 - prevS.length = 1 := by omega
                rw [h1]; rfl
              have hval : lkStepsValid cnf prevS (dagStepToLK0 prevC.length (.resolve v iL iR c)) =
                  true := by
                dsimp only [dagStepToLK0, lkStepsValid, LKStep.isValid, LKStep.sequent]
                simp only [hSL, hL_lhs, hL_rhs, List.getElem?_append_left hiR_prev,
                  hSR, hR_lhs, hR_rhs, Bool.and_self, Bool.true_and]
                change decide (GetElem?.getElem? (prevS ++ [S1] ++ [S2]) (3 * prevC.length) = some S1) &&
                  decide (GetElem?.getElem? (prevS ++ [S1] ++ [S2]) (3 * prevC.length + 1) = some S2) && true = true
                rw [hget1, hget2]
                simp
              exact ⟨hval, hrun_len, hlast_seq _ _ _ rfl⟩

private theorem dagStepsToLK0_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (DAGResStep n)) (prevC : List (Clause n)) (prevS : List (LKSequent n)),
      prevS.length = 3 * prevC.length →
      (∀ j < prevC.length, ∀ c, prevC[j]? = some c →
        prevS[3 * j + 2]? = some (clauseToLKSequent c)) →
      dagStepsValid cnf prevC ss = true →
      lkStepsValid cnf prevS (dagStepsToLK0 prevC.length ss) = true ∧
      (∀ t ∈ dagStepsToLK0 prevC.length ss,
        t.sequent.depth = 0 ∧ t.sequent.size ≤ 2 * n + 2) ∧
      (∀ j < prevC.length + ss.length, ∀ c, GetElem?.getElem? (prevC ++ ss.map DAGResStep.clause) j = some c →
        GetElem?.getElem? (lkRun prevS (dagStepsToLK0 prevC.length ss)) (3 * j + 2) =
          some (clauseToLKSequent c))
  | [], prevC, prevS, _, hinv, _ => by
      refine ⟨rfl, (fun _ h => by cases h), (fun j hj c hc => ?_)⟩
      simp only [List.length_nil, Nat.add_zero, List.map_nil, List.append_nil] at hj hc
      exact hinv j hj c hc
  | s :: ss, prevC, prevS, hlen, hinv, hv => by
      dsimp only [dagStepsValid] at hv
      rw [Bool.and_eq_true] at hv
      obtain ⟨hvs, hvss⟩ := hv
      obtain ⟨hval1, hlen1, hinv1⟩ := dagStepToLK0_valid hlen hinv hvs
      have hlen1' : (lkRun prevS (dagStepToLK0 prevC.length s)).length =
          3 * (prevC ++ [s.clause]).length := by
        rw [List.length_append, List.length_singleton]; exact hlen1
      have hinv1' : ∀ j < (prevC ++ [s.clause]).length, ∀ c,
          GetElem?.getElem? (prevC ++ [s.clause]) j = some c →
          GetElem?.getElem? (lkRun prevS (dagStepToLK0 prevC.length s)) (3 * j + 2) =
            some (clauseToLKSequent c) := by
        intro j hj c hc
        rw [List.length_append, List.length_singleton] at hj
        exact hinv1 j hj c hc
      obtain ⟨hval2, hds2, hinv2⟩ := dagStepsToLK0_spec cnf ss (prevC ++ [s.clause])
        (lkRun prevS (dagStepToLK0 prevC.length s)) hlen1' hinv1' hvss
      have hlen_c : (prevC ++ [s.clause]).length = prevC.length + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [hlen_c] at hval2 hds2 hinv2
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [dagStepsToLK0]
        rw [lkStepsValid_append, hval1, hval2]; rfl
      · intro t ht
        dsimp only [dagStepsToLK0] at ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact ⟨dagStepToLK0_depth _ _ t h1, dagStepToLK0_size_le _ _ t h1⟩
        · exact hds2 t h2
      · intro j hj c hc
        dsimp only [dagStepsToLK0]
        rw [lkRun_append]
        have hj' : j < prevC.length + 1 + ss.length := by
          rw [List.length_cons] at hj; omega
        have hc' : GetElem?.getElem? ((prevC ++ [s.clause]) ++ ss.map DAGResStep.clause) j = some c := by
          simpa [List.append_assoc, List.map_cons] using hc
        exact hinv2 j hj' c hc'

private theorem foldl_max_depth_eq_zero {n : Nat} :
    ∀ (l : List (LKSequent n)), (∀ S ∈ l, S.depth = 0) →
      l.foldl (fun a S => max a S.depth) 0 = 0 := by
  have hgen : ∀ (l : List (LKSequent n)) (acc : Nat),
      (∀ S ∈ l, S.depth = 0) → l.foldl (fun a S => max a S.depth) acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons S ss ih =>
        intro acc h
        dsimp only [List.foldl_cons]
        rw [h S List.mem_cons_self, Nat.max_zero]
        exact ih acc (fun T hT => h T (List.mem_cons_of_mem _ hT))
  intro l h; exact hgen l 0 h

private theorem foldl_add_size_le {n : Nat} (B : Nat) :
    ∀ (l : List (LKSequent n)) (acc : Nat), (∀ S ∈ l, S.size ≤ B) →
      l.foldl (fun a S => a + S.size) acc ≤ acc + l.length * B
  | [], acc, _ => by simp
  | S :: ss, acc, h => by
      dsimp only [List.foldl_cons, List.length_cons]
      have h1 := h S List.mem_cons_self
      have h2 := foldl_add_size_le B ss (acc + S.size) (fun T hT => h T (List.mem_cons_of_mem _ hT))
      have hmul : (ss.length + 1) * B = ss.length * B + B := Nat.succ_mul ss.length B
      omega

/-- **Constructive `DAGRes → LK_0` Translation (`dagRes_to_lk0_poly`):**
every general DAG Resolution refutation `δ` of `cnf` compiles to a depth-`0` `LK` refutation `π`
with `π.steps.length = 3 * δ.size` and `π.symbolSize ≤ (6 * n + 6) * δ.size`. -/
theorem dagRes_to_lk0_poly {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) :
    ∃ π : LKRefutation cnf 0,
      π.steps.length = 3 * δ.size ∧ π.symbolSize ≤ (6 * n + 6) * δ.size + 1 := by
  obtain ⟨hval, hds, hinv⟩ := dagStepsToLK0_spec cnf δ.steps [] [] rfl
    (fun _ h => by cases h) δ.valid
  let ss := dagStepsToLK0 0 δ.steps
  have hlen : ss.length = 3 * δ.size := dagStepsToLK0_length 0 δ.steps
  have h1 : 1 ≤ δ.steps.length := δ.one_le_size
  have hne : ss ≠ [] := by
    intro heq
    have := congrArg List.length heq
    dsimp only [DAGResProof.size] at hlen
    rw [hlen, List.length_nil] at this; omega
  have hlast_c : GetElem?.getElem? (δ.steps.map DAGResStep.clause) (δ.steps.length - 1) = some [] := by
    have hlt : δ.steps.length - 1 < δ.steps.length := by omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
    have hgl : δ.steps[δ.steps.length - 1] = δ.steps.getLast δ.nonempty :=
      (List.getLast_eq_getElem δ.nonempty).symm
    rw [Option.map_some, hgl, δ.last_nil]
  have hlast_lk : GetElem?.getElem? (lkRun [] ss) (ss.length - 1) = some ⟨[], []⟩ := by
    have hidx : ss.length - 1 = 3 * (δ.steps.length - 1) + 2 := by
      dsimp only [DAGResProof.size] at hlen; omega
    rw [hidx]
    have hget := hinv (δ.steps.length - 1) (by simp; omega) [] (by simpa using hlast_c)
    rw [clauseToLKSequent_nil] at hget
    exact hget
  have hdepth : (lkRun [] ss).foldl (fun a S => max a S.depth) 0 ≤ 0 := by
    rw [lkRun_eq_append_map, List.nil_append, foldl_max_depth_eq_zero]
    intro S hS
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
    exact (hds t ht).1
  have hlast_getD : (lkRun [] ss).getD (ss.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    rw [List.getD_eq_getElem?_getD, hlast_lk]; rfl
  let π : LKRefutation cnf 0 :=
    { steps := ss
      valid := hval
      nonempty := hne
      last_eq := hlast_getD
      depth_le := hdepth }
  refine ⟨π, hlen, ?_⟩
  dsimp only [LKDerivation.symbolSize, π]
  rw [lkRun_eq_append_map, List.nil_append]
  have hsz := foldl_add_size_le (2 * n + 2) (ss.map LKStep.sequent) 0 (fun S hS => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
    exact (hds t ht).2)
  rw [Nat.zero_add, List.length_map, hlen] at hsz
  have hmul : 3 * δ.size * (2 * n + 2) = (6 * n + 6) * δ.size := by
    calc 3 * δ.size * (2 * n + 2) = 3 * (2 * n + 2) * δ.size := by ac_rfl
      _ = (6 * n + 6) * δ.size := by
          have : 3 * (2 * n + 2) = 6 * n + 6 := by omega
          rw [this]
  omega

/-- **`LK_0` polynomially `p`-simulates general DAG Resolution (`DAGRes ≤_p LK_0`).** -/
theorem lk0_p_simulates_dagRes : PSimulates (lkSystem 0) dagResSystem := by
  refine ⟨7, 2, fun {n cnf} δ => ?_⟩
  obtain ⟨π, _, hsz⟩ := dagRes_to_lk0_poly δ
  refine ⟨π, ?_⟩
  let Z := δ.size + cnfSize cnf + n + 2
  have h1 : 6 * n + 6 ≤ 6 * Z := by dsimp only [Z]; omega
  have h2 : δ.size ≤ Z := by dsimp only [Z]; omega
  have hprod : (6 * n + 6) * δ.size ≤ (6 * Z) * Z := Nat.mul_le_mul h1 h2
  have hsq : (6 * Z) * Z = 6 * Z ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
  have hZ1 : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z (by dsimp only [Z]; omega)
  show π.symbolSize ≤ 7 * Z ^ 2
  omega

/-! ### Part 1B: `LK_0 → DAGRes` (Linear Compilation via Tautology Filtering) -/

/-- Classify a depth-`0` `LKFormula` as either a Boolean constant (`Sum.inl b`) or a literal
(`Sum.inr l`). Unreachable compound formulas (`bigAnd`, `bigOr`) return `.inl false`. -/
def lkDepth0Atom {n : Nat} : LKFormula n → Sum Bool (Lit n)
  | .var v => .inr ⟨v, true⟩
  | .const b => .inl b
  | .neg φ =>
      match lkDepth0Atom φ with
      | .inl b => .inl (!b)
      | .inr l => .inr (negLit l)
  | .bigAnd _ => .inl false
  | .bigOr _ => .inl false

/-- Exact evaluation of a depth-`0` `LKFormula` via `lkDepth0Atom`. -/
theorem lkDepth0Atom_eval {n : Nat} :
    ∀ (φ : LKFormula n), φ.depth = 0 → ∀ (a : Assignment n),
      match lkDepth0Atom φ with
      | .inl b => φ.eval a = b
      | .inr l => φ.eval a = l.eval a
  | .var v, _, a => by simp [lkDepth0Atom, LKFormula.eval, Lit.eval]
  | .const b, _, _ => rfl
  | .neg φ, hd, a => by
      dsimp only [LKFormula.depth] at hd
      have ih := lkDepth0Atom_eval φ hd a
      dsimp only [lkDepth0Atom, LKFormula.eval]
      cases h : lkDepth0Atom φ with
      | inl b => rw [h] at ih; simp [ih]
      | inr l =>
          rw [h] at ih
          dsimp only [negLit]
          rw [ih]
          cases l with
          | mk v s =>
              dsimp only [Lit.eval]
              cases a v <;> cases s <;> rfl
  | .bigAnd _, hd, _ => by dsimp only [LKFormula.depth] at hd; omega
  | .bigOr _, hd, _ => by dsimp only [LKFormula.depth] at hd; omega

/-- Disjunctive contribution of a depth-`0` formula on side `onRhs` (`true` for RHS, `false` for
LHS): `none` means the formula alone makes the sequent tautological; `some none` means it is a
neutral false disjunct; `some (some l)` contributes literal `l`. -/
def lkDepth0Disjunct {n : Nat} (onRhs : Bool) (φ : LKFormula n) : Option (Option (Lit n)) :=
  match lkDepth0Atom φ with
  | .inl b => if b == onRhs then none else some none
  | .inr l => some (some (if onRhs then l else negLit l))

private theorem negLit_negLit_loc {n : Nat} (l : Lit n) : negLit (negLit l) = l := by
  cases l with
  | mk v s => cases s <;> rfl

private theorem lkDepth0Disjunct_neg_false {n : Nat} (φ : LKFormula n) :
    lkDepth0Disjunct false (.neg φ) = lkDepth0Disjunct true φ := by
  dsimp only [lkDepth0Disjunct, lkDepth0Atom]
  cases h : lkDepth0Atom φ with
  | inl b => cases b <;> rfl
  | inr l => simp [negLit_negLit_loc]

private theorem lkDepth0Disjunct_neg_true {n : Nat} (φ : LKFormula n) :
    lkDepth0Disjunct true (.neg φ) = lkDepth0Disjunct false φ := by
  dsimp only [lkDepth0Disjunct, lkDepth0Atom]
  cases h : lkDepth0Atom φ with
  | inl b => cases b <;> rfl
  | inr l => rfl

/-- Collect disjunct literals from a formula list on side `onRhs`, returning `none` if any formula
is immediately tautological. -/
def collectDisjuncts {n : Nat} (onRhs : Bool) : List (LKFormula n) → Option (Clause n)
  | [] => some []
  | φ :: fs =>
      match lkDepth0Disjunct onRhs φ, collectDisjuncts onRhs fs with
      | some o, some c => some (match o with | none => c | some l => l :: c)
      | _, _ => none

/-- Decidable check whether clause `c` contains a complementary literal pair `l` and `negLit l`. -/
def clauseHasComp {n : Nat} (c : Clause n) : Bool :=
  c.any fun l => decide (negLit l ∈ c)

/-- Convert a depth-`0` sequent into `none` (syntactically tautological) or `some c` (the
non-tautological clause of disjunct literals). -/
def lkDepth0SeqToClause {n : Nat} (S : LKSequent n) : Option (Clause n) :=
  match collectDisjuncts false S.lhs, collectDisjuncts true S.rhs with
  | some cL, some cR =>
      let c := cL ++ cR
      if clauseHasComp c then none else some c
  | _, _ => none

private theorem collectDisjuncts_eq_some_iff {n : Nat} (onRhs : Bool) :
    ∀ (fs : List (LKFormula n)),
      (∃ c, collectDisjuncts onRhs fs = some c) ↔
        ∀ φ ∈ fs, lkDepth0Disjunct onRhs φ ≠ none
  | [] => ⟨(fun _ _ h => by cases h), (fun _ => ⟨[], rfl⟩)⟩
  | φ :: fs => by
      constructor
      · rintro ⟨c, hc⟩ ψ hψ
        dsimp only [collectDisjuncts] at hc
        cases hφ : lkDepth0Disjunct onRhs φ with
        | none => rw [hφ] at hc; cases hc
        | some o =>
            cases hfs : collectDisjuncts onRhs fs with
            | none => rw [hφ, hfs] at hc; cases hc
            | some c' =>
                rcases List.mem_cons.mp hψ with rfl | hmem
                · rw [hφ]; exact Option.some_ne_none _
                · exact (collectDisjuncts_eq_some_iff onRhs fs).mp ⟨c', hfs⟩ ψ hmem
      · intro hall
        have hφ := hall φ List.mem_cons_self
        obtain ⟨c', hc'⟩ := (collectDisjuncts_eq_some_iff onRhs fs).mpr
          (fun ψ hψ => hall ψ (List.mem_cons_of_mem _ hψ))
        cases hd : lkDepth0Disjunct onRhs φ with
        | none => exact absurd hd hφ
        | some o =>
            cases o with
            | none => exact ⟨c', by dsimp only [collectDisjuncts]; rw [hd, hc']⟩
            | some l => exact ⟨l :: c', by dsimp only [collectDisjuncts]; rw [hd, hc']⟩

private theorem mem_collectDisjuncts_iff {n : Nat} (onRhs : Bool) :
    ∀ (fs : List (LKFormula n)) (c : Clause n),
      collectDisjuncts onRhs fs = some c →
      ∀ (l : Lit n), l ∈ c ↔ ∃ φ ∈ fs, lkDepth0Disjunct onRhs φ = some (some l)
  | [], c, hc, l => by
      dsimp only [collectDisjuncts] at hc
      have hnil : c = [] := Option.some.inj hc.symm
      subst hnil
      simp
  | φ :: fs, c, hc, l => by
      dsimp only [collectDisjuncts] at hc
      cases hφ : lkDepth0Disjunct onRhs φ with
      | none => rw [hφ] at hc; cases hc
      | some o =>
          cases hfs : collectDisjuncts onRhs fs with
          | none => rw [hφ, hfs] at hc; cases hc
          | some c' =>
              rw [hφ, hfs] at hc
              have hceq := Option.some.inj hc
              have ih := mem_collectDisjuncts_iff onRhs fs c' hfs l
              cases o with
              | none =>
                  dsimp only at hceq; subst hceq
                  constructor
                  · intro hl
                    obtain ⟨ψ, hψ, hdj⟩ := ih.mp hl
                    exact ⟨ψ, List.mem_cons_of_mem _ hψ, hdj⟩
                  · rintro ⟨ψ, hψ, hdj⟩
                    rcases List.mem_cons.mp hψ with rfl | hmem
                    · rw [hφ] at hdj; cases hdj
                    · exact ih.mpr ⟨ψ, hmem, hdj⟩
              | some l₀ =>
                  dsimp only at hceq; subst hceq
                  constructor
                  · intro hl
                    rcases List.mem_cons.mp hl with rfl | hmem
                    · exact ⟨φ, List.mem_cons_self, hφ⟩
                    · obtain ⟨ψ, hψ, hdj⟩ := ih.mp hmem
                      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hdj⟩
                  · rintro ⟨ψ, hψ, hdj⟩
                    rcases List.mem_cons.mp hψ with rfl | hmem
                    · rw [hφ] at hdj
                      have : l₀ = l := Option.some.inj (Option.some.inj hdj)
                      subst this; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (ih.mpr ⟨ψ, hmem, hdj⟩)

private theorem clauseHasComp_false_of_subset {n : Nat} {c₁ c₂ : Clause n}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) (h2 : clauseHasComp c₂ = false) :
    clauseHasComp c₁ = false := by
  cases h1 : clauseHasComp c₁ with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨l, hl, hneg⟩ := List.any_eq_true.mp h1
      have hcomp : clauseHasComp c₂ = true :=
        List.any_eq_true.mpr ⟨l, hsub l hl, decide_eq_true (hsub (negLit l) (of_decide_eq_true hneg))⟩
      rw [hcomp] at h2; cases h2

private theorem lkDepth0SeqToClause_subset {n : Nat} {S₁ S₂ : LKSequent n} {c₂ : Clause n}
    (hL : ∀ φ ∈ S₁.lhs, φ ∈ S₂.lhs) (hR : ∀ ψ ∈ S₁.rhs, ψ ∈ S₂.rhs)
    (h2 : lkDepth0SeqToClause S₂ = some c₂) :
    ∃ c₁, lkDepth0SeqToClause S₁ = some c₁ ∧ ∀ l ∈ c₁, l ∈ c₂ := by
  dsimp only [lkDepth0SeqToClause] at h2 ⊢
  cases hcL2 : collectDisjuncts false S₂.lhs with
  | none => rw [hcL2] at h2; cases h2
  | some cL2 =>
      cases hcR2 : collectDisjuncts true S₂.rhs with
      | none => rw [hcL2, hcR2] at h2; cases h2
      | some cR2 =>
          rw [hcL2, hcR2] at h2
          dsimp only at h2
          split at h2
          · cases h2
          · rename_i hcomp2
            have hcomp2' : clauseHasComp (cL2 ++ cR2) = false := by
              cases h : clauseHasComp (cL2 ++ cR2) <;> simp_all
            have hc2_eq : cL2 ++ cR2 = c₂ := Option.some.inj h2
            subst hc2_eq
            have hL1_ex := (collectDisjuncts_eq_some_iff false S₁.lhs).mpr fun φ hφ =>
              (collectDisjuncts_eq_some_iff false S₂.lhs).mp ⟨cL2, hcL2⟩ φ (hL φ hφ)
            have hR1_ex := (collectDisjuncts_eq_some_iff true S₁.rhs).mpr fun ψ hψ =>
              (collectDisjuncts_eq_some_iff true S₂.rhs).mp ⟨cR2, hcR2⟩ ψ (hR ψ hψ)
            obtain ⟨cL1, hcL1⟩ := hL1_ex
            obtain ⟨cR1, hcR1⟩ := hR1_ex
            have hsub : ∀ l ∈ cL1 ++ cR1, l ∈ cL2 ++ cR2 := by
              intro l hl
              rcases List.mem_append.mp hl with h1 | h1
              · obtain ⟨φ, hφ, hdj⟩ := (mem_collectDisjuncts_iff false S₁.lhs cL1 hcL1 l).mp h1
                exact List.mem_append_left _
                  ((mem_collectDisjuncts_iff false S₂.lhs cL2 hcL2 l).mpr ⟨φ, hL φ hφ, hdj⟩)
              · obtain ⟨ψ, hψ, hdj⟩ := (mem_collectDisjuncts_iff true S₁.rhs cR1 hcR1 l).mp h1
                exact List.mem_append_right _
                  ((mem_collectDisjuncts_iff true S₂.rhs cR2 hcR2 l).mpr ⟨ψ, hR ψ hψ, hdj⟩)
            have hcomp1 : clauseHasComp (cL1 ++ cR1) = false :=
              clauseHasComp_false_of_subset hsub hcomp2'
            refine ⟨cL1 ++ cR1, ?_, hsub⟩
            rw [hcL1, hcR1]
            simp [hcomp1]

private theorem lkDepth0SeqToClause_hyp_subset {n : Nat} {c c' : Clause n}
    (h : lkDepth0SeqToClause (clauseToLKSequent c) = some c') :
    ∀ l ∈ c, l ∈ c' := by
  dsimp only [lkDepth0SeqToClause] at h
  cases hcL : collectDisjuncts false (clauseToLKSequent c).lhs with
  | none => rw [hcL] at h; cases h
  | some cL =>
      cases hcR : collectDisjuncts true (clauseToLKSequent c).rhs with
      | none => rw [hcL, hcR] at h; cases h
      | some cR =>
          rw [hcL, hcR] at h
          dsimp only at h
          split at h
          · cases h
          · have hceq := Option.some.inj h
            subst hceq
            intro l hl
            cases l with
            | mk v s =>
                cases s with
                | true =>
                    have hmem := mem_clausePosVars_iff.mpr ⟨v, rfl, hl⟩
                    exact List.mem_append_right _
                      ((mem_collectDisjuncts_iff true _ cR hcR ⟨v, true⟩).mpr ⟨.var v, hmem, rfl⟩)
                | false =>
                    have hmem := mem_clauseNegVars_iff.mpr ⟨v, rfl, hl⟩
                    exact List.mem_append_left _
                      ((mem_collectDisjuncts_iff false _ cL hcL ⟨v, false⟩).mpr ⟨.var v, hmem, rfl⟩)

private theorem lkDepth0SeqToClause_negL {n : Nat} {φ : LKFormula n} {Γ Δ : List (LKFormula n)}
    {c : Clause n} (h : lkDepth0SeqToClause ⟨.neg φ :: Γ, Δ⟩ = some c) :
    ∃ c₀, lkDepth0SeqToClause ⟨Γ, φ :: Δ⟩ = some c₀ ∧ ∀ l ∈ c₀, l ∈ c := by
  dsimp only [lkDepth0SeqToClause, collectDisjuncts] at h ⊢
  rw [lkDepth0Disjunct_neg_false] at h
  cases hd : lkDepth0Disjunct true φ with
  | none => rw [hd] at h; cases h
  | some o =>
      cases hcL : collectDisjuncts false Γ with
      | none => rw [hd, hcL] at h; cases h
      | some cL =>
          cases hcR : collectDisjuncts true Δ with
          | none => rw [hd, hcL, hcR] at h; cases h
          | some cR =>
              rw [hd, hcL, hcR] at h
              dsimp only at h ⊢
              cases o with
              | none =>
                  dsimp only at h ⊢
                  split at h
                  · cases h
                  · rename_i hcomp
                    have hcomp' : clauseHasComp (cL ++ cR) = false := by
                      cases hc : clauseHasComp (cL ++ cR) <;> simp_all
                    have hceq := Option.some.inj h; subst hceq
                    exact ⟨cL ++ cR, by simp [hcomp'], fun _ hx => hx⟩
              | some l =>
                  dsimp only at h ⊢
                  split at h
                  · cases h
                  · rename_i hcomp
                    have hcomp' : clauseHasComp ((l :: cL) ++ cR) = false := by
                      cases hc : clauseHasComp ((l :: cL) ++ cR) <;> simp_all
                    have hceq := Option.some.inj h; subst hceq
                    have hsub : ∀ x ∈ cL ++ (l :: cR), x ∈ (l :: cL) ++ cR := by
                      intro x hx
                      simp only [List.mem_append, List.mem_cons] at hx ⊢
                      tauto
                    have hcomp0 : clauseHasComp (cL ++ (l :: cR)) = false :=
                      clauseHasComp_false_of_subset hsub hcomp'
                    exact ⟨cL ++ (l :: cR), by simp [hcomp0], hsub⟩

private theorem lkDepth0SeqToClause_negR {n : Nat} {φ : LKFormula n} {Γ Δ : List (LKFormula n)}
    {c : Clause n} (h : lkDepth0SeqToClause ⟨Γ, .neg φ :: Δ⟩ = some c) :
    ∃ c₀, lkDepth0SeqToClause ⟨φ :: Γ, Δ⟩ = some c₀ ∧ ∀ l ∈ c₀, l ∈ c := by
  dsimp only [lkDepth0SeqToClause, collectDisjuncts] at h ⊢
  rw [lkDepth0Disjunct_neg_true] at h
  cases hd : lkDepth0Disjunct false φ with
  | none =>
      rw [hd] at h
      cases hcL : collectDisjuncts false Γ <;> rw [hcL] at h <;> cases h
  | some o =>
      cases hcL : collectDisjuncts false Γ with
      | none => rw [hcL] at h; cases h
      | some cL =>
          cases hcR : collectDisjuncts true Δ with
          | none => rw [hd, hcL, hcR] at h; cases h
          | some cR =>
              rw [hd, hcL, hcR] at h
              dsimp only at h ⊢
              cases o with
              | none =>
                  dsimp only at h ⊢
                  split at h
                  · cases h
                  · rename_i hcomp
                    have hcomp' : clauseHasComp (cL ++ cR) = false := by
                      cases hc : clauseHasComp (cL ++ cR) <;> simp_all
                    have hceq := Option.some.inj h; subst hceq
                    exact ⟨cL ++ cR, by simp [hcomp'], fun _ hx => hx⟩
              | some l =>
                  dsimp only at h ⊢
                  split at h
                  · cases h
                  · rename_i hcomp
                    have hcomp' : clauseHasComp (cL ++ (l :: cR)) = false := by
                      cases hc : clauseHasComp (cL ++ (l :: cR)) <;> simp_all
                    have hceq := Option.some.inj h; subst hceq
                    have hsub : ∀ x ∈ (l :: cL) ++ cR, x ∈ cL ++ (l :: cR) := by
                      intro x hx
                      simp only [List.mem_append, List.mem_cons] at hx ⊢
                      tauto
                    have hcomp0 : clauseHasComp ((l :: cL) ++ cR) = false :=
                      clauseHasComp_false_of_subset hsub hcomp'
                    exact ⟨(l :: cL) ++ cR,
                      (by exact ite_eq_right_iff.mpr fun ht => by rw [hcomp0] at ht; cases ht),
                      hsub⟩

private theorem clauseHasComp_insert_false {n : Nat} {c : Clause n} {l : Lit n}
    (hcomp : clauseHasComp c = false) (hneg : negLit l ∉ c) :
    clauseHasComp (l :: c) = false := by
  cases hc : clauseHasComp (l :: c) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hc
      have hxn' := of_decide_eq_true hxn
      rcases List.mem_cons.mp hx with rfl | hxc
      · rcases List.mem_cons.mp hxn' with heq | hmem
        · cases x with | mk v s => cases s <;> simp [negLit] at heq
        · exact hneg hmem
      · rcases List.mem_cons.mp hxn' with heq | hmem
        · have hx_eq : x = negLit l := by rw [← negLit_negLit_loc x, heq]
          subst hx_eq; exact hneg hxc
        · have ht : clauseHasComp c = true :=
            List.any_eq_true.mpr ⟨x, hxc, decide_eq_true hmem⟩
          rw [ht] at hcomp; cases hcomp

private theorem lkDepth0SeqToClause_add_rhs {n : Nat} {φ : LKFormula n}
    {Γ Δ : List (LKFormula n)} {c : Clause n}
    (h : lkDepth0SeqToClause ⟨Γ, Δ⟩ = some c) :
    match lkDepth0Atom φ with
    | .inl false => lkDepth0SeqToClause ⟨Γ, φ :: Δ⟩ = some c
    | .inr l =>
        negLit l ∉ c →
        ∃ c₁, lkDepth0SeqToClause ⟨Γ, φ :: Δ⟩ = some c₁ ∧
          l ∈ c₁ ∧ ∀ x ∈ c₁, x = l ∨ x ∈ c
    | .inl true => True := by
  dsimp only [lkDepth0SeqToClause] at h ⊢
  cases hcL : collectDisjuncts false Γ with
  | none => rw [hcL] at h; cases h
  | some cL =>
      cases hcR : collectDisjuncts true Δ with
      | none => rw [hcL, hcR] at h; cases h
      | some cR =>
          rw [hcL, hcR] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i hcomp
            have hcomp' : clauseHasComp (cL ++ cR) = false := by
              cases hc : clauseHasComp (cL ++ cR) <;> simp_all
            have hceq := Option.some.inj h
            subst hceq
            cases ha : lkDepth0Atom φ with
            | inl b =>
                cases b with
                | true => trivial
                | false =>
                    dsimp only [collectDisjuncts, lkDepth0Disjunct]
                    rw [ha, hcR]
                    simp [hcomp']
            | inr l =>
                intro hneg
                dsimp only [collectDisjuncts, lkDepth0Disjunct]
                rw [ha, hcR]
                dsimp only
                have hsub : ∀ x ∈ cL ++ (l :: cR), x ∈ l :: (cL ++ cR) := by
                  intro x hx
                  simp only [List.mem_append, List.mem_cons] at hx ⊢
                  tauto
                have hcomp1 : clauseHasComp (cL ++ (l :: cR)) = false :=
                  clauseHasComp_false_of_subset hsub (clauseHasComp_insert_false hcomp' hneg)
                refine ⟨cL ++ (l :: cR), ?_, ?_, ?_⟩
                · simp [hcomp1]
                · exact List.mem_append_right _ List.mem_cons_self
                · intro x hx
                  simp only [List.mem_append, List.mem_cons] at hx ⊢
                  tauto

private theorem lkDepth0SeqToClause_add_lhs {n : Nat} {φ : LKFormula n}
    {Γ Δ : List (LKFormula n)} {c : Clause n}
    (h : lkDepth0SeqToClause ⟨Γ, Δ⟩ = some c) :
    match lkDepth0Atom φ with
    | .inl true => lkDepth0SeqToClause ⟨φ :: Γ, Δ⟩ = some c
    | .inr l =>
        l ∉ c →
        ∃ c₂, lkDepth0SeqToClause ⟨φ :: Γ, Δ⟩ = some c₂ ∧
          negLit l ∈ c₂ ∧ ∀ x ∈ c₂, x = negLit l ∨ x ∈ c
    | .inl false => True := by
  dsimp only [lkDepth0SeqToClause] at h ⊢
  cases hcL : collectDisjuncts false Γ with
  | none => rw [hcL] at h; cases h
  | some cL =>
      cases hcR : collectDisjuncts true Δ with
      | none => rw [hcL, hcR] at h; cases h
      | some cR =>
          rw [hcL, hcR] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i hcomp
            have hcomp' : clauseHasComp (cL ++ cR) = false := by
              cases hc : clauseHasComp (cL ++ cR) <;> simp_all
            have hceq := Option.some.inj h
            subst hceq
            cases ha : lkDepth0Atom φ with
            | inl b =>
                cases b with
                | false => trivial
                | true =>
                    dsimp only [collectDisjuncts, lkDepth0Disjunct]
                    rw [ha, hcL]
                    simp [hcomp']
            | inr l =>
                intro hlnot
                dsimp only [collectDisjuncts, lkDepth0Disjunct]
                rw [ha, hcL]
                dsimp only
                have hneg' : negLit (negLit l) ∉ cL ++ cR := by
                  rw [negLit_negLit_loc]; exact hlnot
                have hcomp2 : clauseHasComp ((negLit l :: cL) ++ cR) = false :=
                  clauseHasComp_insert_false hcomp' hneg'
                refine ⟨(negLit l :: cL) ++ cR, ?_, ?_, ?_⟩
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ite_eq_right_iff.mpr fun ht => by rw [hcomp2] at ht; cases ht
                · exact List.mem_append_left _ List.mem_cons_self
                · intro x hx
                  simp only [List.mem_append, List.mem_cons] at hx ⊢
                  tauto

/-- Compile one depth-`0` `LKStep` into `0`, `1`, or `2` `DAGResStep`s given the accumulated
`DAGRes` length `curLen` and the index map `idxMap` from prior `LK` trace entries to `DAGRes`
entries (`none` for filtered tautological sequents). -/
def compileLK0Step {n : Nat} (curLen : Nat) (idxMap : List (Option Nat))
    (s : LKStep n) : List (DAGResStep n) × Option Nat :=
  match lkDepth0SeqToClause s.sequent with
  | none => ([], none)
  | some c =>
      match s with
      | .hyp c₀ => ([.axiomClause c₀, .weaken curLen c], some (curLen + 1))
      | .struct i _ _ =>
          match (GetElem?.getElem? idxMap i).join with
          | some j => ([.weaken j c], some curLen)
          | none => ([], none)
      | .negL i _ _ _ =>
          match (GetElem?.getElem? idxMap i).join with
          | some j => ([.weaken j c], some curLen)
          | none => ([], none)
      | .negR i _ _ _ =>
          match (GetElem?.getElem? idxMap i).join with
          | some j => ([.weaken j c], some curLen)
          | none => ([], none)
      | .cut i j φ _ _ =>
          match lkDepth0Atom φ with
          | .inl true =>
              match (GetElem?.getElem? idxMap j).join with
              | some j' => ([.weaken j' c], some curLen)
              | none => ([], none)
          | .inl false =>
              match (GetElem?.getElem? idxMap i).join with
              | some i' => ([.weaken i' c], some curLen)
              | none => ([], none)
          | .inr l =>
              if decide (l ∈ c) then
                match (GetElem?.getElem? idxMap i).join with
                | some i' => ([.weaken i' c], some curLen)
                | none => ([], none)
              else if decide (negLit l ∈ c) then
                match (GetElem?.getElem? idxMap j).join with
                | some j' => ([.weaken j' c], some curLen)
                | none => ([], none)
              else
                match (GetElem?.getElem? idxMap i).join, (GetElem?.getElem? idxMap j).join with
                | some i', some j' =>
                    if l.sign then ([.resolve l.var i' j' c], some curLen)
                    else ([.resolve l.var j' i' c], some curLen)
                | _, _ => ([], none)
      | _ => ([], none)

/-- Compile a list of depth-`0` `LKStep`s sequentially into `DAGResStep`s, tracking the map from
each `LK` trace index to its corresponding `DAGRes` index (when non-tautological). -/
def compileLK0Steps {n : Nat} (accSteps : List (DAGResStep n))
    (idxMap : List (Option Nat)) : List (LKStep n) → List (DAGResStep n) × List (Option Nat)
  | [] => (accSteps, idxMap)
  | s :: ss =>
      let res := compileLK0Step accSteps.length idxMap s
      compileLK0Steps (accSteps ++ res.1) (idxMap ++ [res.2]) ss

private theorem dagStepsValid_append_loc {n : Nat} (cnf : CNF n) :
    ∀ (s₁ s₂ : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂)
  | [], s₂, prev => by simp [dagStepsValid]
  | s :: s₁, s₂, prev => by
      dsimp only [List.cons_append, dagStepsValid, List.map_cons]
      rw [dagStepsValid_append_loc cnf s₁ s₂ (prev ++ [s.clause])]
      simp [List.append_assoc, Bool.and_assoc]

private theorem lkDepth0SeqToClause_ax_none {n : Nat} (φ : LKFormula n) :
    lkDepth0SeqToClause ⟨[φ], [φ]⟩ = none := by
  dsimp only [lkDepth0SeqToClause, collectDisjuncts, lkDepth0Disjunct]
  cases ha : lkDepth0Atom φ with
  | inl b => cases b <;> rfl
  | inr l =>
      dsimp only
      have hcomp : clauseHasComp ([negLit l] ++ [l]) = true :=
        List.any_eq_true.mpr ⟨l, by simp, decide_eq_true (by simp)⟩
      simp only [Bool.false_eq_true, ↓reduceIte, ite_true]
      exact ite_eq_left_iff.mpr fun h => absurd hcomp h

private theorem lkStep_depth_zero_not_compound {n : Nat} {s : LKStep n}
    (hd : s.sequent.depth = 0) :
    (match s with
     | .bigAndL _ _ _ _ _ | .bigAndR _ _ _ _ | .bigOrL _ _ _ _ | .bigOrR _ _ _ _ _ => False
     | _ => True) := by
  cases s <;> try trivial
  all_goals
    dsimp only [LKStep.sequent, LKSequent.depth, LKFormula.depth.maxDepth, LKFormula.depth] at hd
    omega

private theorem compileLK0Step_spec {n : Nat} {cnf : CNF n}
    {prevLK : List (LKSequent n)} {accSteps : List (DAGResStep n)}
    {idxMap : List (Option Nat)} {s : LKStep n}
    (_hlenM : idxMap.length = prevLK.length)
    (hinv : ∀ k < prevLK.length, ∀ S c,
      prevLK[k]? = some S → lkDepth0SeqToClause S = some c →
      ∃ j, (GetElem?.getElem? idxMap k).join = some j ∧
        GetElem?.getElem? (accSteps.map DAGResStep.clause) j = some c)
    (hval : s.isValid cnf prevLK = true)
    (hdep : s.sequent.depth = 0) :
    let res := compileLK0Step accSteps.length idxMap s
    res.1.length ≤ 2 ∧
    dagStepsValid cnf (accSteps.map DAGResStep.clause) res.1 = true ∧
    (∀ c, lkDepth0SeqToClause s.sequent = some c →
      ∃ j, res.2 = some j ∧ GetElem?.getElem? ((accSteps ++ res.1).map DAGResStep.clause) j = some c) := by
  dsimp only [compileLK0Step]
  cases hseq : lkDepth0SeqToClause s.sequent with
  | none =>
      dsimp only
      refine ⟨Nat.zero_le 2, rfl, fun c hc => by cases hc⟩
  | some c =>
      dsimp only
      have hnotc := lkStep_depth_zero_not_compound hdep
      have get_lt_prev : ∀ (i : Nat) (S : LKSequent n), prevLK[i]? = some S → i < prevLK.length := by
        intro i S hS
        by_contra hge
        have hnone : prevLK[i]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hS; cases hS
      have hweaken_ok : ∀ (j : Nat) (c₀ : Clause n),
          GetElem?.getElem? (accSteps.map DAGResStep.clause) j = some c₀ →
          (∀ l ∈ c₀, l ∈ c) →
          [DAGResStep.weaken j c].length ≤ 2 ∧
          dagStepsValid cnf (accSteps.map DAGResStep.clause) [DAGResStep.weaken j c] = true ∧
          (∀ c', some c = some c' →
            ∃ j', some accSteps.length = some j' ∧
              GetElem?.getElem? ((accSteps ++ [DAGResStep.weaken j c]).map DAGResStep.clause) j' = some c') := by
        intro j c₀ hj hsub
        refine ⟨by simp, ?_, fun c' hc' => ?_⟩
        · dsimp only [dagStepsValid, DAGResStep.isValid]
          rw [hj, Bool.and_true, List.all_eq_true]
          intro l hl; exact decide_eq_true (hsub l hl)
        · have hce := Option.some.inj hc'; subst hce
          refine ⟨accSteps.length, rfl, ?_⟩
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]),
              List.length_map, Nat.sub_self]
          rfl
      cases s with
      | ax φ =>
          dsimp only [LKStep.sequent] at hseq
          rw [lkDepth0SeqToClause_ax_none] at hseq; cases hseq
      | constFalseL =>
          dsimp only [LKStep.sequent, lkDepth0SeqToClause, collectDisjuncts,
            lkDepth0Disjunct, lkDepth0Atom] at hseq
          cases hseq
      | constTrueR =>
          dsimp only [LKStep.sequent, lkDepth0SeqToClause, collectDisjuncts,
            lkDepth0Disjunct, lkDepth0Atom] at hseq
          cases hseq
      | bigAndL _ _ _ _ _ | bigAndR _ _ _ _ | bigOrL _ _ _ _ | bigOrR _ _ _ _ _ =>
          exact False.elim hnotc
      | hyp c₀ =>
          dsimp only [LKStep.isValid] at hval
          dsimp only [LKStep.sequent] at hseq
          have hsub := lkDepth0SeqToClause_hyp_subset hseq
          refine ⟨by simp, ?_, fun c' hc' => ?_⟩
          · dsimp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause]
            rw [hval, Bool.true_and, Bool.and_true]
            rw [List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
            dsimp only [List.getElem?_cons_zero]
            rw [List.all_eq_true]
            intro l hl; exact decide_eq_true (hsub l hl)
          · have hce := Option.some.inj hc'; subst hce
            refine ⟨accSteps.length + 1, rfl, ?_⟩
            rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
                List.length_map]
            have h1 : accSteps.length + 1 - accSteps.length = 1 := by omega
            rw [h1]; rfl
      | struct i Γ' Δ' =>
          dsimp only [LKStep.isValid] at hval
          cases hget : prevLK[i]? with
          | none => rw [hget] at hval; cases hval
          | some S =>
              rw [hget, Bool.and_eq_true] at hval
              have hsubL := (listSubsetBool_eq_true_iff _ _).mp hval.1
              have hsubR := (listSubsetBool_eq_true_iff _ _).mp hval.2
              obtain ⟨c₀, hc₀, hsub⟩ := lkDepth0SeqToClause_subset hsubL hsubR hseq
              obtain ⟨j, hjM, hjC⟩ := hinv i (get_lt_prev i S hget) S c₀ hget hc₀
              dsimp only; rw [hjM]; dsimp only
              exact hweaken_ok j c₀ hjC hsub
      | negL i φ Γ Δ =>
          dsimp only [LKStep.isValid] at hval
          have hget : prevLK[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval
          obtain ⟨c₀, hc₀, hsub⟩ := lkDepth0SeqToClause_negL hseq
          obtain ⟨j, hjM, hjC⟩ := hinv i (get_lt_prev i _ hget) _ c₀ hget hc₀
          dsimp only; rw [hjM]; dsimp only
          exact hweaken_ok j c₀ hjC hsub
      | negR i φ Γ Δ =>
          dsimp only [LKStep.isValid] at hval
          have hget : prevLK[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval
          obtain ⟨c₀, hc₀, hsub⟩ := lkDepth0SeqToClause_negR hseq
          obtain ⟨j, hjM, hjC⟩ := hinv i (get_lt_prev i _ hget) _ c₀ hget hc₀
          dsimp only; rw [hjM]; dsimp only
          exact hweaken_ok j c₀ hjC hsub
      | cut i j φ Γ Δ =>
          dsimp only
          dsimp only [LKStep.isValid] at hval
          rw [Bool.and_eq_true] at hval
          have hgetI : prevLK[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval.1
          have hgetJ : prevLK[j]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval.2
          have hR := lkDepth0SeqToClause_add_rhs (φ := φ) hseq
          have hL := lkDepth0SeqToClause_add_lhs (φ := φ) hseq
          cases ha : lkDepth0Atom φ with
          | inl b =>
              cases b with
              | true =>
                  rw [ha] at hL; dsimp only
                  obtain ⟨j', hjM, hjC⟩ := hinv j (get_lt_prev j _ hgetJ) _ c hgetJ hL
                  rw [hjM]; dsimp only
                  exact hweaken_ok j' c hjC (fun _ hx => hx)
              | false =>
                  rw [ha] at hR; dsimp only
                  obtain ⟨i', hiM, hiC⟩ := hinv i (get_lt_prev i _ hgetI) _ c hgetI hR
                  rw [hiM]; dsimp only
                  exact hweaken_ok i' c hiC (fun _ hx => hx)
          | inr l =>
              rw [ha] at hR hL; dsimp only
              have hcomp_c : clauseHasComp c = false := by
                dsimp only [LKStep.sequent, lkDepth0SeqToClause] at hseq
                cases hcL : collectDisjuncts false Γ <;> cases hcR : collectDisjuncts true Δ
                · rw [hcL] at hseq; cases hseq
                · rw [hcL] at hseq; cases hseq
                · rw [hcL, hcR] at hseq; cases hseq
                · rw [hcL, hcR] at hseq; dsimp only at hseq
                  split at hseq
                  · cases hseq
                  · rename_i hnc
                    have hc := Option.some.inj hseq; subst hc
                    cases h : clauseHasComp _ <;> simp_all
              by_cases hl_in : l ∈ c
              · have hneg_not : negLit l ∉ c := by
                  intro hneg
                  have ht : clauseHasComp c = true :=
                    List.any_eq_true.mpr ⟨l, hl_in, decide_eq_true hneg⟩
                  rw [ht] at hcomp_c; cases hcomp_c
                obtain ⟨c₁, hc₁, _, hsub1⟩ := hR hneg_not
                obtain ⟨i', hiM, hiC⟩ := hinv i (get_lt_prev i _ hgetI) _ c₁ hgetI hc₁
                have hdec : decide (l ∈ c) = true := decide_eq_true hl_in
                simp only [hdec, ↓reduceIte]
                rw [hiM]; dsimp only
                exact hweaken_ok i' c₁ hiC (fun x hx => by
                  rcases hsub1 x hx with rfl | hxc
                  · exact hl_in
                  · exact hxc)
              · have hdec1 : decide (l ∈ c) = false := decide_eq_false hl_in
                simp only [hdec1, Bool.false_eq_true, ↓reduceIte]
                by_cases hneg_in : negLit l ∈ c
                · obtain ⟨c₂, hc₂, _, hsub2⟩ := hL hl_in
                  obtain ⟨j', hjM, hjC⟩ := hinv j (get_lt_prev j _ hgetJ) _ c₂ hgetJ hc₂
                  have hdec2 : decide (negLit l ∈ c) = true := decide_eq_true hneg_in
                  simp only [hdec2, ↓reduceIte]
                  rw [hjM]; dsimp only
                  exact hweaken_ok j' c₂ hjC (fun x hx => by
                    rcases hsub2 x hx with rfl | hxc
                    · exact hneg_in
                    · exact hxc)
                · have hdec2 : decide (negLit l ∈ c) = false := decide_eq_false hneg_in
                  simp only [hdec2, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨c₁, hc₁, hl₁, hsub1⟩ := hR hneg_in
                  obtain ⟨c₂, hc₂, hl₂, hsub2⟩ := hL hl_in
                  obtain ⟨i', hiM, hiC⟩ := hinv i (get_lt_prev i _ hgetI) _ c₁ hgetI hc₁
                  obtain ⟨j', hjM, hjC⟩ := hinv j (get_lt_prev j _ hgetJ) _ c₂ hgetJ hc₂
                  rw [hiM, hjM]
                  dsimp only
                  cases l with
                  | mk v sgn =>
                      cases sgn with
                      | true =>
                          simp only [↓reduceIte]
                          dsimp only [negLit] at hl₂ hsub2 ⊢
                          refine ⟨by simp, ?_, fun c' hc' => ?_⟩
                          · dsimp only [dagStepsValid, DAGResStep.isValid]
                            rw [hiC, hjC, Bool.and_true]
                            simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
                            refine ⟨⟨⟨decide_eq_true hl₁, decide_eq_true hl₂⟩, ?_⟩, ?_⟩
                            · intro x hx
                              rcases hsub1 x hx with rfl | hxc
                              · exact Or.inl (decide_eq_true rfl)
                              · exact Or.inr (decide_eq_true hxc)
                            · intro x hx
                              rcases hsub2 x hx with rfl | hxc
                              · exact Or.inl (decide_eq_true rfl)
                              · exact Or.inr (decide_eq_true hxc)
                          · have hce := Option.some.inj hc'; subst hce
                            refine ⟨accSteps.length, rfl, ?_⟩
                            rw [List.map_append,
                                List.getElem?_append_right (by rw [List.length_map]),
                                List.length_map, Nat.sub_self]
                            rfl
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          dsimp only [negLit] at hl₂ hsub2 ⊢
                          refine ⟨by simp, ?_, fun c' hc' => ?_⟩
                          · dsimp only [dagStepsValid, DAGResStep.isValid]
                            rw [hjC, hiC, Bool.and_true]
                            simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
                            refine ⟨⟨⟨decide_eq_true hl₂, decide_eq_true hl₁⟩, ?_⟩, ?_⟩
                            · intro x hx
                              rcases hsub2 x hx with rfl | hxc
                              · exact Or.inl (decide_eq_true rfl)
                              · exact Or.inr (decide_eq_true hxc)
                            · intro x hx
                              rcases hsub1 x hx with rfl | hxc
                              · exact Or.inl (decide_eq_true rfl)
                              · exact Or.inr (decide_eq_true hxc)
                          · have hce := Option.some.inj hc'; subst hce
                            refine ⟨accSteps.length, rfl, ?_⟩
                            rw [List.map_append,
                                List.getElem?_append_right (by rw [List.length_map]),
                                List.length_map, Nat.sub_self]
                            rfl

private theorem compileLK0Steps_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (LKStep n)) (prevLK : List (LKSequent n))
      (accSteps : List (DAGResStep n)) (idxMap : List (Option Nat)),
      idxMap.length = prevLK.length →
      dagStepsValid cnf [] accSteps = true →
      (∀ k < prevLK.length, ∀ S c,
        prevLK[k]? = some S → lkDepth0SeqToClause S = some c →
        ∃ j, (GetElem?.getElem? idxMap k).join = some j ∧
          GetElem?.getElem? (accSteps.map DAGResStep.clause) j = some c) →
      lkStepsValid cnf prevLK ss = true →
      (∀ s ∈ ss, s.sequent.depth = 0) →
      let out := compileLK0Steps accSteps idxMap ss
      out.1.length ≤ accSteps.length + 2 * ss.length ∧
      dagStepsValid cnf [] out.1 = true ∧
      out.2.length = prevLK.length + ss.length ∧
      (∀ k < prevLK.length + ss.length, ∀ S c,
        GetElem?.getElem? (lkRun prevLK ss) k = some S → lkDepth0SeqToClause S = some c →
        ∃ j, (GetElem?.getElem? out.2 k).join = some j ∧
          GetElem?.getElem? (out.1.map DAGResStep.clause) j = some c)
  | [], prevLK, accSteps, idxMap, hlenM, hvalD, hinv, _, _ => by
      dsimp only [compileLK0Steps, lkRun, List.length_nil, Nat.add_zero]
      exact ⟨by omega, hvalD, hlenM, hinv⟩
  | s :: ss, prevLK, accSteps, idxMap, hlenM, hvalD, hinv, hvalLK, hdeps => by
      dsimp only [lkStepsValid] at hvalLK
      rw [Bool.and_eq_true] at hvalLK
      obtain ⟨hvs, hvss⟩ := hvalLK
      have hds := hdeps s List.mem_cons_self
      obtain ⟨hres_len, hres_val, hres_inv⟩ := compileLK0Step_spec hlenM hinv hvs hds
      let res := compileLK0Step accSteps.length idxMap s
      have hvalD' : dagStepsValid cnf [] (accSteps ++ res.1) = true := by
        rw [dagStepsValid_append_loc, hvalD, Bool.true_and, List.nil_append]
        exact hres_val
      have hlenM' : (idxMap ++ [res.2]).length = (prevLK ++ [s.sequent]).length := by
        simp [hlenM]
      have hinv' : ∀ k < (prevLK ++ [s.sequent]).length, ∀ S c,
          GetElem?.getElem? (prevLK ++ [s.sequent]) k = some S → lkDepth0SeqToClause S = some c →
          ∃ j, (GetElem?.getElem? (idxMap ++ [res.2]) k).join = some j ∧
            GetElem?.getElem? ((accSteps ++ res.1).map DAGResStep.clause) j = some c := by
        intro k hk S c hget hc
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prevLK.length
        · rw [List.getElem?_append_left hlt] at hget
          obtain ⟨j, hjM, hjC⟩ := hinv k hlt S c hget hc
          have hj_lt : j < (accSteps.map DAGResStep.clause).length := by
            by_contra hge
            have hnone := List.getElem?_eq_none (l := accSteps.map DAGResStep.clause) (i := j) (by omega)
            rw [hnone] at hjC; cases hjC
          refine ⟨j, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact hjM
          · rw [List.map_append, List.getElem?_append_left hj_lt]; exact hjC
        · have hkeq : k = prevLK.length := by omega
          subst hkeq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          obtain ⟨j, hj2, hjC⟩ := hres_inv c hc
          refine ⟨j, ?_, hjC⟩
          rw [List.getElem?_append_right (by omega), hlenM, Nat.sub_self]
          exact hj2
      obtain ⟨hL_out, hV_out, hM_out, hI_out⟩ := compileLK0Steps_spec cnf ss
        (prevLK ++ [s.sequent]) (accSteps ++ res.1) (idxMap ++ [res.2]) hlenM' hvalD' hinv'
        hvss (fun t ht => hdeps t (List.mem_cons_of_mem _ ht))
      dsimp only [compileLK0Steps, lkRun]
      rw [List.length_append, List.length_singleton] at hM_out hI_out
      rw [List.length_append] at hL_out
      dsimp only [res] at hL_out hV_out hM_out hI_out
      refine ⟨by rw [List.length_cons]; omega, hV_out, by rw [List.length_cons]; omega, ?_⟩
      intro k hk S c hget hc
      rw [List.length_cons] at hk
      exact hI_out k (by omega) S c hget hc

private theorem foldl_max_depth_eq_zero_mem {n : Nat} :
    ∀ (l : List (LKSequent n)) (acc : Nat),
      l.foldl (fun a S => max a S.depth) acc ≤ 0 →
      acc = 0 ∧ ∀ S ∈ l, S.depth = 0
  | [], acc, h => ⟨by dsimp only [List.foldl_nil] at h; omega, fun _ hm => by cases hm⟩
  | S :: ss, acc, h => by
      dsimp only [List.foldl_cons] at h
      obtain ⟨hmax, hall⟩ := foldl_max_depth_eq_zero_mem ss (max acc S.depth) h
      have hacc0 : acc = 0 := by have := Nat.le_max_left acc S.depth; omega
      have hS0 : S.depth = 0 := by have := Nat.le_max_right acc S.depth; omega
      refine ⟨hacc0, fun T hT => ?_⟩
      rcases List.mem_cons.mp hT with rfl | hmem
      · omega
      · exact hall T hmem

/-- **Constructive `LK_0 → DAGRes` Translation (`lk0_to_dagRes_poly`):**
every depth-`0` `LK` refutation `π` of `cnf` compiles to a `DAGResProof cnf` with
`δ.size ≤ 2 * π.steps.length` and `δ.size ≤ 2 * π.symbolSize`. -/
theorem lk0_to_dagRes_poly {n : Nat} {cnf : CNF n} (π : LKRefutation cnf 0) :
    ∃ δ : DAGResProof cnf, δ.size ≤ 2 * π.steps.length ∧ δ.size ≤ 2 * π.symbolSize := by
  have hdeps : ∀ s ∈ π.steps, s.sequent.depth = 0 := by
    have hle := π.depth_le
    rw [lkRun_eq_append_map, List.nil_append] at hle
    have hall := (foldl_max_depth_eq_zero_mem _ 0 hle).2
    intro s hs
    exact hall s.sequent (List.mem_map_of_mem hs)
  obtain ⟨hL_out, hV_out, _, hI_out⟩ := compileLK0Steps_spec cnf π.steps [] [] [] rfl rfl
    (fun _ h => by cases h) π.valid hdeps
  let out := compileLK0Steps [] [] π.steps
  have hlen_pos : 1 ≤ π.steps.length := by
    cases h : π.steps with
    | nil => exact absurd h π.nonempty
    | cons _ _ => simp
  have hlast_cl : lkDepth0SeqToClause (⟨[], []⟩ : LKSequent n) = some [] := rfl
  have hlast_some : GetElem?.getElem? (lkRun [] π.steps) (π.steps.length - 1) = some ⟨[], []⟩ := by
    have hlt_run : π.steps.length - 1 < (lkRun [] π.steps).length := by
      rw [lkRun_length, List.length_nil, Nat.zero_add]; omega
    have hgetD := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_run] at hgetD
    dsimp only [Option.getD] at hgetD
    rw [List.getElem?_eq_getElem hlt_run, hgetD]
  obtain ⟨jNil, _, hjNil⟩ := hI_out (π.steps.length - 1) (by omega) ⟨[], []⟩ [] hlast_some hlast_cl
  have hsym_ge : π.steps.length ≤ π.symbolSize := by
    dsimp only [LKDerivation.symbolSize]
    rw [lkRun_eq_append_map, List.nil_append]
    have hge : ∀ (l : List (LKSequent n)) (acc : Nat),
        acc + l.length ≤ l.foldl (fun a S => a + S.size) acc := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons S ss ih =>
          intro acc
          dsimp only [List.foldl_cons, List.length_cons]
          have hS : 1 ≤ S.size := by
            dsimp only [LKSequent.size]; omega
          have hih := ih (acc + S.size)
          omega
    have h1 := hge (π.steps.map LKStep.sequent) 0
    rw [List.length_map, Nat.zero_add] at h1
    omega
  -- Note: `out.1.length ≤ 2 * π.steps.length`, and adding one final `.weaken` adds `+ 1`,
  -- wait: if `out.1` already ended with `[]`, or if we bound via `steps'.length = out.1.length + 1`
  -- notice that the last step of `π` had conclusion `⟨[], []⟩` and emitted `≤ 1` step (cannot be
  -- `.hyp` unless `c₀ = []`, in which case `.axiomClause []` already gives `[]` at `out.1.length - 1`).
  -- Even simpler: check `out.1.getLast` or drop the extra weaken when `jNil = out.1.length - 1`!
  -- Actually, `jNil` is ALREADY an index in `out.1` with clause `[]`!
  -- Taking `out.1.take (jNil + 1)` gives a valid prefix ending at `jNil` with length `≤ out.1.length`!
  have hjNil_lt : jNil < out.1.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (l := out.1.map DAGResStep.clause) (i := jNil)
      (by rw [List.length_map]; omega)
    rw [hnone] at hjNil; cases hjNil
  let pref := out.1.take (jNil + 1)
  have hsplit : out.1 = pref ++ out.1.drop (jNil + 1) := (List.take_append_drop _ _).symm
  have hval_pref : dagStepsValid cnf [] pref = true := by
    rw [hsplit, dagStepsValid_append_loc, Bool.and_eq_true] at hV_out
    exact hV_out.1
  have hpref_len : pref.length = jNil + 1 := List.length_take_of_le (by omega)
  have hne_pref : pref ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [hpref_len, List.length_nil] at this; omega
  have hlast_pref : (pref.getLast hne_pref).clause = [] := by
    rw [List.getLast_eq_getElem]
    have hidx : pref.length - 1 = jNil := by rw [hpref_len]; omega
    have hget_m : GetElem?.getElem? (pref.map DAGResStep.clause) jNil = some [] := by
      have h1 : GetElem?.getElem? (out.1.map DAGResStep.clause) jNil =
          GetElem?.getElem? (pref.map DAGResStep.clause ++ (out.1.drop (jNil + 1)).map DAGResStep.clause) jNil := by
        conv_lhs => rw [hsplit, List.map_append]
      rw [h1, List.getElem?_append_left (by rw [List.length_map, hpref_len]; omega)] at hjNil
      exact hjNil
    have hj_lt_pref : jNil < pref.length := by rw [hpref_len]; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt_pref, Option.map_some,
        Option.some.injEq] at hget_m
    simpa [hidx] using hget_m
  let δ₀ : DAGResProof cnf :=
    { steps := pref
      valid := hval_pref
      nonempty := hne_pref
      last_nil := hlast_pref }
  have hout_le : out.1.length ≤ 2 * π.steps.length := by
    simpa [out] using hL_out
  refine ⟨δ₀, ?_, ?_⟩
  · dsimp only [δ₀, DAGResProof.size]; rw [hpref_len]; omega
  · dsimp only [δ₀, DAGResProof.size]; rw [hpref_len]; omega

/-- **General DAG Resolution polynomially `p`-simulates `LK_0` (`LK_0 ≤_p DAGRes`).** -/
theorem dagRes_p_simulates_lk0 : PSimulates dagResSystem (lkSystem 0) := by
  refine ⟨2, 1, fun {n cnf} π => ?_⟩
  obtain ⟨δ, _, hsz⟩ := lk0_to_dagRes_poly π
  refine ⟨δ, ?_⟩
  show δ.size ≤ 2 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  omega

/-- **Exact Mutual Polynomial Equivalence `LK_0 ≡_p DAGRes` (`lk0_p_equiv_dagRes`):**
Krajíček's depth-`0` sequent calculus `LK_0` is polynomially equivalent to general DAG
Resolution (`DAGRes`), anchoring the base of the constant-depth proof hierarchy. -/
theorem lk0_p_equiv_dagRes :
    PSimulates (lkSystem 0) dagResSystem ∧ PSimulates dagResSystem (lkSystem 0) :=
  ⟨lk0_p_simulates_dagRes, dagRes_p_simulates_lk0⟩

/-! ## Section 2: Alternating Sipser Formulas in `LKFormula` & Depth-`0` Expressivity -/

/-- Alternating depth-`d`, fan-in-`w` Sipser formula embedded directly in `LKFormula (w ^ d)`,
with top connective `⋁` when `topOr = true` and `⋀` when `topOr = false`. -/
def lkSipser (d w : Nat) (topOr : Bool) : LKFormula (w ^ d) :=
  ac02ToLK (sipserFormula d w topOr)

/-- Exact round-trip with `sipserFormula` via `lkToAC02`. -/
theorem lkSipser_toAC02 (d w : Nat) (topOr : Bool) :
    lkToAC02 (lkSipser d w topOr) = sipserFormula d w topOr :=
  lkToAC02_ac02ToLK (sipserFormula d w topOr) (sipserFormula_hasNoXor d w topOr)

/-- Exact depth of `lkSipser d w topOr`: equals `d` whenever `w ≥ 1`. -/
theorem lkSipser_depth (w : Nat) (hw : 1 ≤ w) (d : Nat) (topOr : Bool) :
    (lkSipser d w topOr).depth = d := by
  dsimp only [lkSipser]
  rw [ac02ToLK_depth _ (sipserFormula_hasNoXor d w topOr)]
  exact sipserFormula_depth w hw d topOr

/-- Explicit size upper bound `(lkSipser d w topOr).size ≤ (w + 1) ^ d`. -/
theorem lkSipser_size_le (d w : Nat) (topOr : Bool) :
    (lkSipser d w topOr).size ≤ (w + 1) ^ d := by
  dsimp only [lkSipser]
  rw [ac02ToLK_size _ (sipserFormula_hasNoXor d w topOr)]
  exact sipserFormula_size_le d w topOr

/-- Exact evaluation semantics of `lkSipser (d + 1) w true` (top `⋁` over `w` disjoint blocks). -/
theorem lkSipser_eval_or (d w : Nat) (a : Assignment (w ^ (d + 1))) :
    (lkSipser (d + 1) w true).eval a = true ↔
      ∃ i : Fin w, (lkSipser d w false).eval (fun j => a (sipserChildIdx d w i j)) = true := by
  dsimp only [lkSipser]
  rw [ac02ToLK_eval a _ (sipserFormula_hasNoXor (d + 1) w true), sipserFormula_eval_or]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rwa [ac02ToLK_eval _ _ (sipserFormula_hasNoXor d w false)]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rwa [← ac02ToLK_eval _ _ (sipserFormula_hasNoXor d w false)]⟩

/-- Exact evaluation semantics of `lkSipser (d + 1) w false` (top `⋀` over `w` disjoint blocks). -/
theorem lkSipser_eval_and (d w : Nat) (a : Assignment (w ^ (d + 1))) :
    (lkSipser (d + 1) w false).eval a = true ↔
      ∀ i : Fin w, (lkSipser d w true).eval (fun j => a (sipserChildIdx d w i j)) = true := by
  dsimp only [lkSipser]
  rw [ac02ToLK_eval a _ (sipserFormula_hasNoXor (d + 1) w false), sipserFormula_eval_and]
  constructor
  · intro h i
    rw [ac02ToLK_eval _ _ (sipserFormula_hasNoXor d w true)]
    exact h i
  · intro h i
    have hi := h i
    rwa [ac02ToLK_eval _ _ (sipserFormula_hasNoXor d w true)] at hi

/-- **Direct Depth-`0` vs Depth-`1` Formula Expressivity Separation (`lkSipser_one_not_depth_zero`):**
for every fan-in `w ≥ 2`, no depth-`0` `LKFormula (w ^ 1)` computes the depth-`1` Sipser disjunction
`lkSipser 1 w true` (regardless of formula size). -/
theorem lkSipser_one_not_depth_zero (w : Nat) (hw : 2 ≤ w) (φ : LKFormula (w ^ 1))
    (hd : φ.depth = 0) :
    ∃ a : Assignment (w ^ 1), φ.eval a ≠ (lkSipser 1 w true).eval a := by
  have hev0 : ∀ (a : Assignment (w ^ 1)),
      (lkSipser 1 w true).eval a = true ↔ ∃ i : Fin w, a (sipserChildIdx 0 w i ⟨0, by simp⟩) = true := by
    intro a
    rw [lkSipser_eval_or 0 w a]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨i, hi⟩
  have hchild : ∀ (i : Fin w), (sipserChildIdx 0 w i ⟨0, by simp⟩).val = i.val := by
    intro i; dsimp only [sipserChildIdx]; simp
  cases ha : lkDepth0Atom φ with
  | inl b =>
      cases b with
      | false =>
          let a : Assignment (w ^ 1) := fun _ => true
          refine ⟨a, ?_⟩
          have h1 := lkDepth0Atom_eval φ hd a
          rw [ha] at h1
          have h2 : (lkSipser 1 w true).eval a = true :=
            (hev0 a).mpr ⟨⟨0, by omega⟩, rfl⟩
          rw [h1, h2]; decide
      | true =>
          let a : Assignment (w ^ 1) := fun _ => false
          refine ⟨a, ?_⟩
          have h1 := lkDepth0Atom_eval φ hd a
          rw [ha] at h1
          have h2 : (lkSipser 1 w true).eval a = false := by
            cases hs : (lkSipser 1 w true).eval a with
            | false => rfl
            | true =>
                obtain ⟨i, hi⟩ := (hev0 a).mp hs
                cases hi
          rw [h1, h2]; decide
  | inr l =>
      cases l with
      | mk v sgn =>
          cases sgn with
          | false =>
              let a : Assignment (w ^ 1) := fun _ => false
              refine ⟨a, ?_⟩
              have h1 := lkDepth0Atom_eval φ hd a
              rw [ha] at h1
              have h2 : (lkSipser 1 w true).eval a = false := by
                cases hs : (lkSipser 1 w true).eval a with
                | false => rfl
                | true =>
                    obtain ⟨i, hi⟩ := (hev0 a).mp hs
                    cases hi
              dsimp only [Lit.eval, a] at h1
              rw [h1, h2]; decide
          | true =>
              let uVal : Nat := if v.val = 0 then 1 else 0
              have hu_lt : uVal < w := by dsimp only [uVal]; split <;> omega
              have hu_ne : uVal ≠ v.val := by dsimp only [uVal]; split <;> omega
              let a : Assignment (w ^ 1) := fun x => decide (x.val = uVal)
              refine ⟨a, ?_⟩
              have h1 := lkDepth0Atom_eval φ hd a
              rw [ha] at h1
              have hav : a v = false := decide_eq_false (Ne.symm hu_ne)
              have hphi : φ.eval a = false := by
                simpa [Lit.eval, hav] using h1
              have h2 : (lkSipser 1 w true).eval a = true := by
                refine (hev0 a).mpr ⟨⟨uVal, hu_lt⟩, ?_⟩
                dsimp only [a]
                rw [hchild ⟨uVal, hu_lt⟩]
                exact decide_eq_true rfl
              rw [hphi, h2]; decide

/-- The depth-`d` excluded-middle Sipser tautology sequent
`⊢ ¬(lkSipser d w true), lkSipser d w true`. -/
def lkSipserTautology (d w : Nat) : LKSequent (w ^ d) :=
  ⟨[], [.neg (lkSipser d w true), lkSipser d w true]⟩

/-- **2-Step `LK_d` Derivation of `lkSipserTautology d w`:**
derives the depth-`d` Sipser excluded-middle sequent in `LK_d` with zero CNF hypotheses. -/
theorem lkSipserTautology_derivable (d w : Nat) (hw : 1 ≤ w) :
    ∃ π : LKDerivation ([] : CNF (w ^ d)) d (lkSipserTautology d w),
      π.steps.length = 2 ∧ π.symbolSize ≤ 4 * (w + 1) ^ d + 4 := by
  let φ := lkSipser d w true
  let ss : List (LKStep (w ^ d)) := [.ax φ, .negR 0 φ [] [φ]]
  have hval : lkStepsValid ([] : CNF (w ^ d)) [] ss = true := by
    simp [ss, lkStepsValid, LKStep.isValid, LKStep.sequent]
  have hne : ss ≠ [] := List.cons_ne_nil _ _
  have hlast : (lkRun [] ss).getD (ss.length - 1) ⟨[], []⟩ = lkSipserTautology d w := rfl
  have hdep_phi : φ.depth = d := lkSipser_depth w hw d true
  have hsz_phi : φ.size ≤ (w + 1) ^ d := lkSipser_size_le d w true
  have hdepth : (lkRun [] ss).foldl (fun a S => max a S.depth) 0 ≤ d := by
    have hrun : lkRun [] ss = [⟨[φ], [φ]⟩, ⟨[], [.neg φ, φ]⟩] := rfl
    rw [hrun]
    dsimp only [List.foldl_cons, List.foldl_nil, LKSequent.depth, LKFormula.depth.maxDepth,
      LKFormula.depth]
    rw [hdep_phi]
    omega
  let π : LKDerivation ([] : CNF (w ^ d)) d (lkSipserTautology d w) :=
    { steps := ss
      valid := hval
      nonempty := hne
      last_eq := hlast
      depth_le := hdepth }
  refine ⟨π, rfl, ?_⟩
  have hrun : lkRun [] ss = [⟨[φ], [φ]⟩, ⟨[], [.neg φ, φ]⟩] := rfl
  dsimp only [π, LKDerivation.symbolSize]
  rw [hrun]
  dsimp only [List.foldl_cons, List.foldl_nil, LKSequent.size, LKFormula.size.sumSize,
    LKFormula.size]
  omega

/-! ## Section 3: Depth-Stratified Unsatisfiable CNF Families & Constructive `LK_d` Upper Bounds -/

/-- **Uniform `Res(k) → LK_d` Compilation (`resK_to_lk_poly`):**
for every `k` and every depth `d ≥ 1`, every `Res(k)` refutation `π` of `cnf` compiles into a
depth-`d` `LK` refutation with explicit polynomial symbol-size bound independent of `k`. -/
theorem resK_to_lk_poly {k n d : Nat} {cnf : CNF n} (hd : 1 ≤ d) (π : ResKProof k cnf) :
    ∃ π' : LKRefutation cnf d,
      π'.symbolSize ≤
        (24 * (cnfSize cnf + n + 2) ^ 2 + 1) * (200 * (π.symbolSize + cnfSize cnf + 2) ^ 4) := by
  obtain ⟨πA, hπA⟩ := resK_to_ac0Frege hd π
  obtain ⟨πL, hπL⟩ := ac0Frege_to_lk_poly πA
  exact ⟨πL, Nat.le_trans hπL (Nat.mul_le_mul_left _ hπA)⟩

/-- **`LK_d` (`d ≥ 1`) polynomially `p`-simulates `Res(k)` for every `k` (`Res(k) ≤_p LK_d`).** -/
theorem lk_p_simulates_resK (k d : Nat) (hd : 1 ≤ d) :
    PSimulates (lkSystem d) (resKSystem k) :=
  PSimulates.trans (lk_p_simulates_ac0PKFrege d) (resK_p_simulates_in_ac0Frege k d hd)

/-- **Krajíček Level-`0` vs Level-`1` Separating 3-CNF Family (`krajicekLevel0CNF m`):**
the `2`-XOR-lifted ordering-principle 3-CNF `e3OrdXorCNF m 1` on `ordVarCount m * 2` variables.
It admits polynomial-size `LK_1` refutations (below) while requiring exponential-size `LK_0`
refutations (proved in `PNP.KrajicekDepthDVsDPlusOneSeparation`). -/
abbrev krajicekLevel0CNF (m : Nat) : CNF (ordVarCount m * 2) :=
  e3OrdXorCNF m 1

/-- Explicit polynomial CNF size bound for `krajicekLevel0CNF m`. -/
theorem krajicekLevel0CNF_size_le (m : Nat) :
    cnfSize (krajicekLevel0CNF m) ≤ 1024 * (m + 2) ^ 3 := by
  have h := cnfSize_e3OrdXorCNF_le m 1
  have h1024 : 8 * (1 + 1) * (2 ^ (1 + 1)) ^ 3 = 1024 := by decide
  rw [h1024] at h
  exact h

/-- Explicit polynomial variable-count bound for `krajicekLevel0CNF m`. -/
theorem krajicekLevel0CNF_vars_le (m : Nat) :
    ordVarCount m * 2 ≤ 4 * (m + 2) ^ 2 := by
  dsimp only [ordVarCount]
  nlinarith

/-- **Polynomial-Size `LK_1` Refutation of `krajicekLevel0CNF m` (`krajicekLevel0CNF_lk1_poly_ub`):**
for every `m ≥ 1`, `krajicekLevel0CNF m` admits a constructive depth-`1` `LK` refutation of
symbol size bounded by an explicit polynomial in `m + 2` (degree `26`). -/
theorem krajicekLevel0CNF_lk1_poly_ub (m : Nat) (hm : 1 ≤ m) :
    ∃ π : LKRefutation (krajicekLevel0CNF m) 1,
      π.symbolSize ≤
        (24 * (1024 * (m + 2) ^ 3 + 4 * (m + 2) ^ 2 + 2) ^ 2 + 1) *
        (200 * (resKSuccRefutConst 1 * (m + 2) ^ 5 + 1024 * (m + 2) ^ 3 + 2) ^ 4) := by
  obtain ⟨πR, hπR⟩ := e3OrdXorCNF_resKSucc_poly_refutation m 1 hm
  obtain ⟨πL, hπL⟩ := resK_to_lk_poly (d := 1) (Nat.le_refl 1) πR
  have hcnf := krajicekLevel0CNF_size_le m
  have hvar := krajicekLevel0CNF_vars_le m
  refine ⟨πL, Nat.le_trans hπL (Nat.mul_le_mul ?_ ?_)⟩
  · have h1 : cnfSize (e3OrdXorCNF m 1) + ordVarCount m * (1 + 1) + 2 ≤
        1024 * (m + 2) ^ 3 + 4 * (m + 2) ^ 2 + 2 := by
      change cnfSize (krajicekLevel0CNF m) + ordVarCount m * 2 + 2 ≤ _
      omega
    have h2 := Nat.pow_le_pow_left h1 2
    omega
  · have h1 : πR.symbolSize + cnfSize (e3OrdXorCNF m 1) + 2 ≤
        resKSuccRefutConst 1 * (m + 2) ^ 5 + 1024 * (m + 2) ^ 3 + 2 := by
      change πR.symbolSize + cnfSize (krajicekLevel0CNF m) + 2 ≤ _
      omega
    exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left h1 4)

/-- `krajicekLevel0CNF m` is genuinely unsatisfiable for every `m ≥ 1`. -/
theorem krajicekLevel0CNF_unsat (m : Nat) (hm : 1 ≤ m) :
    (krajicekLevel0CNF m).Unsatisfiable := by
  obtain ⟨π, _⟩ := krajicekLevel0CNF_lk1_poly_ub m hm
  exact lkRefutation_sound π

/-- **Quasipolynomial `LK_1` Upper Bound for `WPHP(n², n)` (`wphpSq_lk1_quasipoly_ub`):**
for every `n ≥ 2`, `wphpSurplusCNF (n * n) n` admits a depth-`1` `LK` refutation of symbol size
at most `(24 * (cnfSize (wphpSurplusCNF (n * n) n) + n * n * n + 2) ^ 2 + 1) *
2 ^ (108 * (ceilLog2 n + 2) ^ 2)`. -/
theorem wphpSq_lk1_quasipoly_ub (n : Nat) (hn : 2 ≤ n) :
    ∃ π : LKRefutation (wphpSurplusCNF (n * n) n) 1,
      π.symbolSize ≤
        (24 * (cnfSize (wphpSurplusCNF (n * n) n) + n * n * n + 2) ^ 2 + 1) *
        2 ^ (108 * (ceilLog2 n + 2) ^ 2) := by
  obtain ⟨πA, hπA⟩ := mpw_wphpSq_quasipoly_ac0Frege n hn
  obtain ⟨πL, hπL⟩ := ac0Frege_to_lk_poly πA
  exact ⟨πL, Nat.le_trans hπL (Nat.mul_le_mul_left _ hπA)⟩

/-- **Quasipolynomial `LK_4` Upper Bound for `WPHP(2n, n)` (`wphp2n_lk4_quasipoly_ub`):**
for every `n ≥ 2`, `wphpSurplusCNF (2 * n) n` admits a depth-`4` `LK` refutation of symbol size
at most `(24 * (cnfSize (wphpSurplusCNF (2 * n) n) + 2 * n * n + 2) ^ 2 + 1) *
2 ^ (124 * (ceilLog2 n + 2) ^ 2)`. -/
theorem wphp2n_lk4_quasipoly_ub (n : Nat) (hn : 2 ≤ n) :
    ∃ π : LKRefutation (wphpSurplusCNF (2 * n) n) 4,
      π.symbolSize ≤
        (24 * (cnfSize (wphpSurplusCNF (2 * n) n) + 2 * n * n + 2) ^ 2 + 1) *
        2 ^ (124 * (ceilLog2 n + 2) ^ 2) := by
  obtain ⟨πA, hπA⟩ := mpw_wphp2n_quasipoly_ac0Frege n hn
  obtain ⟨πL, hπL⟩ := ac0Frege_to_lk_poly πA
  exact ⟨πL, Nat.le_trans hπL (Nat.mul_le_mul_left _ hπA)⟩

/-- **Depth-`(2K + 1)` Subexponential `LK` Upper Bound for `phpCNF n` (`phpCNF_lk_subexp_ub`):**
for all `K ≥ 1`, `B ≥ 2`, and `n` with `n + 1 ≤ B ^ K`, `phpCNF n` admits a depth-`(2K + 1)` `LK`
refutation of symbol size at most
`(24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) * (4 * B ^ K) ^ (3 * K * B + 16)`. -/
theorem phpCNF_lk_subexp_ub (K B n : Nat) (hK : 1 ≤ K) (hB : 2 ≤ B) (hBK : n + 1 ≤ B ^ K) :
    ∃ π : LKRefutation (phpCNF n) (2 * K + 1),
      π.symbolSize ≤
        (24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) *
        (4 * B ^ K) ^ (3 * K * B + 16) := by
  obtain ⟨πA, hπA⟩ := ac0Frege_php_depth_subexp_ub K B n hK hB hBK
  obtain ⟨πL, hπL⟩ := ac0Frege_to_lk_poly πA
  exact ⟨πL, Nat.le_trans hπL (Nat.mul_le_mul_left _ hπA)⟩

/-- **Depth-Separating Unsatisfiable CNF Family `krajicekDepthCNF d N`:**
aliases the padded pigeonhole family `depthSepCNF d N` on `depthSepVarCount d N` variables,
calibrated so that `LK_{sepTargetDepth d}` refutes it in polynomial size while `LK_d` requires
superpolynomial size. -/
abbrev krajicekDepthCNF (d N : Nat) : CNF (depthSepVarCount d N) :=
  depthSepCNF d N

/-- `krajicekDepthCNF d N` is genuinely unsatisfiable for every `d, N : Nat`. -/
theorem krajicekDepthCNF_unsat (d N : Nat) : (krajicekDepthCNF d N).Unsatisfiable :=
  depthSepCNF_unsat d N

/-- Linear CNF size and variable-count bounds for `krajicekDepthCNF d N`. -/
theorem krajicekDepthCNF_size_poly (d N : Nat) :
    cnfSize (krajicekDepthCNF d N) ≤ 3 * N + 25 ∧ depthSepVarCount d N ≤ 2 * N + 2 :=
  depthSepCNF_size_poly d N

/-- **Polynomial-Size `LK_{sepTargetDepth d}` Upper Bound on `krajicekDepthCNF d N`
(`krajicekDepthCNF_lk_poly_ub`):**
for every `d, N : Nat`, `krajicekDepthCNF d N` admits a depth-`sepTargetDepth d` `LK` refutation
of symbol size at most `(24 * (5 * N + 29) ^ 2 + 1) * (N + 8 ^ 22)`. -/
theorem krajicekDepthCNF_lk_poly_ub (d N : Nat) :
    ∃ π : LKRefutation (krajicekDepthCNF d N) (sepTargetDepth d),
      π.symbolSize ≤ (24 * (5 * N + 29) ^ 2 + 1) * (N + 8 ^ 22) := by
  obtain ⟨πA, hπA⟩ := ac0Frege_depthSepCNF_poly_ub d N
  obtain ⟨πL, hπL⟩ := ac0Frege_to_lk_poly πA
  obtain ⟨hc, hv⟩ := depthSepCNF_size_poly d N
  refine ⟨πL, Nat.le_trans hπL (Nat.mul_le_mul ?_ hπA)⟩
  have hsum : cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2 ≤ 5 * N + 29 := by omega
  have hsq := Nat.pow_le_pow_left hsum 2
  omega

/-- Explicit degree-`3` `lkSystem`-packaged upper bound on `krajicekDepthCNF d N`. -/
theorem krajicekDepthCNF_lkSystem_poly_ub (d N : Nat) :
    ∃ π : (lkSystem (sepTargetDepth d)).Proof (krajicekDepthCNF d N),
      (lkSystem (sepTargetDepth d)).size π ≤ 2 ^ 80 * (N + 2) ^ 3 := by
  obtain ⟨π, hπ⟩ := krajicekDepthCNF_lk_poly_ub d N
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have h1 : 5 * N + 29 ≤ 15 * (N + 2) := by omega
  have h2 : (5 * N + 29) ^ 2 ≤ (15 * (N + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (15 * (N + 2)) ^ 2 = 225 * (N + 2) ^ 2 := by rw [Nat.mul_pow]
  have h4 : 24 * (5 * N + 29) ^ 2 + 1 ≤ 2 ^ 13 * (N + 2) ^ 2 := by
    have hsq1 : 1 ≤ (N + 2) ^ 2 := Nat.one_le_pow 2 (N + 2) (by omega)
    omega
  have h5 : N + 8 ^ 22 ≤ 2 ^ 67 * (N + 2) := by
    have h8 : 8 ^ 22 ≤ 2 ^ 66 := by decide
    have h67 : 2 ^ 67 = 2 * 2 ^ 66 := by decide
    omega
  have hprod := Nat.mul_le_mul h4 h5
  have heq : 2 ^ 13 * (N + 2) ^ 2 * (2 ^ 67 * (N + 2)) = 2 ^ 80 * (N + 2) ^ 3 := by
    calc 2 ^ 13 * (N + 2) ^ 2 * (2 ^ 67 * (N + 2))
        = (2 ^ 13 * 2 ^ 67) * ((N + 2) ^ 2 * (N + 2)) := by ac_rfl
      _ = 2 ^ 80 * (N + 2) ^ 3 := by
          rw [← Nat.pow_add, ← Nat.pow_succ]
  omega

end PNP.KrajicekSipserAndDepthHierarchyCore
