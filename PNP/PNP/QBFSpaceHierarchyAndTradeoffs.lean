/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 and MIT licenses. See LICENSE for details.

Authors: Josh Liebow-Feeser
-/
import PNP.QBFBlackboardSpaceCore
import PNP.QBFTreeStrahlerSpaceCore
import PNP.QBFExistentialSpaceBridge
import PNP.QBFStrategyCapacitySpaceLB
import PNP.QBFQuantifierGatedSpaceLB
import PNP.QBFStrategyAndSeparations
import PNP.QBFStrategyLowerBounds
import PNP.QBFKBKFAndIRCalcBounds
import PNP.QBFExpansionAndLDQResBounds
import PNP.QBFSemanticHardFamilies
import PNP.PebblingSubstitutionTimeSpace

/-!
# QBF Proof Space Hierarchy, Tree-vs.-DAG Separations, and Genuine `Π₂` Size–Space Trade-Offs

This module establishes the QBF proof-space separation hierarchy and genuine `Π₂` size–space
trade-offs across `Tree-Q-Res`, `Q-Res`, `QU-Res`, `∀Exp+Res`, and `LD-Q-Res`:

1. **Sequential-to-Blackboard Compilers (`Q-Res`, `QU-Res`, `LD-Q-Res`):**
   Every sequential `QResProof`, `QUResProof`, and `LDQResProof` compiles into its corresponding
   blackboard space proof (`QResSpaceProof`, `QUResSpaceProof`, `LDQResSpaceProof`) with step
   length `≤ π.size` and clause space `≤ π.size`.
2. **Constant-Space `Q-Res` on `completionQBF n` (`JMS_n`) & `Tree-Q-Res` Separations:**
   Constructs an explicit constant-clause-space (`≤ 8`) and linear-length (`≤ 8 * n + 1`)
   `QResSpaceProof (completionQBF n)` (`qResSpace_completionQBF_const_space`), unconditionally
   separating `Q-Res` from `Tree-Q-Res` both in clause/Strahler space (`≤ 8` vs. `≥ n`) and in
   proof size/leaf count (`≤ 8 * n + 1` vs. `2 ^ (n - 1)`). Also records the `LD-Q-Res` vs.
   `Tree-Q-Res` separation on `equalityQBF n` and the `Π₂` pebbling separation on `qPebXorPCNF`.
3. **Cross-Calculus Space & Size–Space Separations:**
   Combines the strategy-capacity, essential-clause, and total-space lower bounds from
   `PNP.QBFStrategyCapacitySpaceLB` with blackboard compilations of the explicit polynomial/linear
   refutations to separate:
   - `Q-Res` vs. `LD-Q-Res` on `equalityQBF n`,
   - `Q-Res` / `QU-Res` vs. `∀Exp+Res` and `LD-Q-Res` on `qparityPCNF n` (`1 ≤ n`),
   - `∀Exp+Res` vs. `Q-Res` on `completionQBF n` (completing bi-directional incomparability),
   - `Q-Res` vs. `QU-Res` and `LD-Q-Res` on `kbkfPCNF n`,
   - `LD-Q-Res` vs. `QU-Res` on `kbkflqPCNF n`.
4. **Genuine `Π₂` QBF Size–Space Trade-Offs (`qbf_pi2_size_space_tradeoff`):**
   Lifts `pebbling_resolution_time_space_tradeoff` on `pebXorCNF (csTradeoffDAG k L m)` through
   `qGateCNF` to yield a false `Π₂` QBF family admitting simultaneous linear-length
   (`≤ 26 * G.numVerts + 7`) and constant-clause-space (`≤ 35`) `QResSpaceProof` refutations,
   yet forcing the multiplicative size–space trade-off
   `q * (2 * space) < m → q * ((k - 2 * space) * L - 1) < length` across `Q-Res`, `QU-Res`,
   `∀Exp+Res`, and `LD-Q-Res`.
-/

namespace PNP.QBFSpaceHierarchyAndTradeoffs

open PNP
open PNP.QBFProofComplexityCore
open PNP.QBFBlackboardSpaceCore
open PNP.QBFTreeStrahlerSpaceCore
open PNP.QBFExistentialSpaceBridge
open PNP.QBFStrategyCapacitySpaceLB
open PNP.QBFQuantifierGatedSpaceLB
open PNP.QBFStrategyAndSeparations
open PNP.QBFStrategyLowerBounds
open PNP.QBFKBKFAndIRCalcBounds
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFSemanticHardFamilies
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.LongDistanceQResCore

/-! ## Section 1: Sequential-to-Blackboard Compilers (`Q-Res`, `QU-Res`, `LD-Q-Res`) -/

private def qbfStepToSpace : QBFResStep → QResSpaceStep
  | .axiomClause c => .download c
  | .univRed u idx _ => .univRed u idx
  | .resolve piv iL iR _ => .resolve piv iL iR

private theorem isNonTaut_of_qClauseSet_eq {c₁ c₂ : QClause} (heq : qClauseSet c₁ = qClauseSet c₂)
    (hnt : isNonTaut c₁ = true) : isNonTaut c₂ = true :=
  isNonTaut_of_subset (fun _ hl => (mem_qClauseSet).mp (heq ▸ (mem_qClauseSet).mpr hl)) hnt

private theorem qbfSteps_to_qResSpaceAux (allow : Bool) (Φ : PCNF) :
    ∀ (steps : List QBFResStep) (prev cfg : List QClause),
      qbfStepsValid allow Φ prev steps = true →
      cfg.length = prev.length →
      (∀ (i : Nat) (hp : i < prev.length) (hc : i < cfg.length),
        qClauseSet (cfg[i]'hc) = qClauseSet (prev[i]'hp)) →
      let runOut := qResSpaceRun cfg (steps.map qbfStepToSpace)
      let prevOut := prev ++ steps.map QBFResStep.clause
      qResSpaceValid allow Φ cfg (steps.map qbfStepToSpace) = true ∧
      runOut.length = prev.length + steps.length ∧
      (∀ (i : Nat) (hp : i < prevOut.length) (hc : i < runOut.length),
        qClauseSet (runOut[i]'hc) = qClauseSet (prevOut[i]'hp)) ∧
      (∀ m ∈ qResSpaceTrace cfg (steps.map qbfStepToSpace), m.length ≤ prev.length + steps.length) := by
  intro steps
  induction steps with
  | nil =>
      intro prev cfg _ hlen hset
      refine ⟨rfl, by simp only [List.map_nil, qResSpaceRun, List.length_nil, Nat.add_zero]; exact hlen,
        ?_, ?_⟩
      · intro i hp hc
        simp only [List.map_nil, List.append_nil, qResSpaceRun] at hp hc ⊢
        exact hset i hp hc
      · intro m hm
        simp only [List.map_nil, qResSpaceTrace, List.mem_singleton] at hm
        subst hm; omega
  | cons s ss ih =>
      intro prev cfg hv hlen hset
      simp only [qbfStepsValid, Bool.and_eq_true] at hv
      rcases hv with ⟨hs, hrest⟩
      have hsVal : (qbfStepToSpace s).isValid allow Φ cfg = true := by
        cases s with
        | axiomClause c => exact hs
        | univRed u idx c =>
            simp only [QBFResStep.isValid] at hs
            rcases h0 : prev[idx]? with _ | c₀
            · rw [h0] at hs; cases hs
            · rw [h0] at hs
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                decide_eq_true_eq] at hs
              rcases hs with ⟨⟨⟨⟨hqU, hlev⟩, hc0_sub⟩, hc_sub⟩, hnt⟩
              have hidx_p : idx < prev.length := (List.getElem?_eq_some_iff.mp h0).1
              have hidx_c : idx < cfg.length := hlen ▸ hidx_p
              let q₀ := cfg[idx]'hidx_c
              have hq₀_some : cfg[idx]? = some q₀ := List.getElem?_eq_getElem hidx_c
              have hc₀_eq : prev[idx]'hidx_p = c₀ := (List.getElem?_eq_some_iff.mp h0).2
              have hset0 : qClauseSet q₀ = qClauseSet c₀ := by
                rw [← hc₀_eq]; exact hset idx hidx_p hidx_c
              have hmem0 : ∀ l, l ∈ q₀ ↔ l ∈ c₀ := fun l => by
                rw [← mem_qClauseSet (c := q₀), hset0, mem_qClauseSet]
              have hset_red : qClauseSet c = qClauseSet (univReduceClause u q₀) := by
                ext l
                simp only [mem_qClauseSet, mem_univReduceClause, hmem0]
                constructor
                · intro hl; exact hc_sub l hl
                · rintro ⟨hl0, hne⟩
                  rcases hc0_sub l hl0 with heq | hin
                  · exact False.elim (hne heq)
                  · exact hin
              simp only [qbfStepToSpace, QResSpaceStep.isValid, hq₀_some, Bool.and_eq_true,
                List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              refine ⟨⟨hqU, fun l hl => hlev l ((hmem0 l).mp hl)⟩, ?_⟩
              exact isNonTaut_of_qClauseSet_eq hset_red hnt
        | resolve piv iL iR c =>
            simp only [QBFResStep.isValid] at hs
            rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR
            · rw [hL] at hs; cases hs
            · rw [hL] at hs; cases hs
            · rw [hL, hR] at hs; cases hs
            · rw [hL, hR] at hs
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hs
              rcases hs with ⟨⟨⟨⟨⟨⟨hpiv, hpL⟩, hpR⟩, hcL_sub⟩, hcR_sub⟩, hc_sub⟩, hnt⟩
              have hiL_p : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
              have hiR_p : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
              have hiL_c : iL < cfg.length := hlen ▸ hiL_p
              have hiR_c : iR < cfg.length := hlen ▸ hiR_p
              let qL := cfg[iL]'hiL_c
              let qR := cfg[iR]'hiR_c
              have hqL_some : cfg[iL]? = some qL := List.getElem?_eq_getElem hiL_c
              have hqR_some : cfg[iR]? = some qR := List.getElem?_eq_getElem hiR_c
              have hsetL : qClauseSet qL = qClauseSet cL := by
                rw [← (List.getElem?_eq_some_iff.mp hL).2]; exact hset iL hiL_p hiL_c
              have hsetR : qClauseSet qR = qClauseSet cR := by
                rw [← (List.getElem?_eq_some_iff.mp hR).2]; exact hset iR hiR_p hiR_c
              have hmemL : ∀ l, l ∈ qL ↔ l ∈ cL := fun l => by
                rw [← mem_qClauseSet (c := qL), hsetL, mem_qClauseSet]
              have hmemR : ∀ l, l ∈ qR ↔ l ∈ cR := fun l => by
                rw [← mem_qClauseSet (c := qR), hsetR, mem_qClauseSet]
              have hset_res : qClauseSet c = qClauseSet (exactQResolvent qL qR piv) := by
                ext l
                simp only [mem_qClauseSet, mem_exactQResolvent, hmemL, hmemR]
                constructor
                · intro hl; exact hc_sub l hl
                · rintro (⟨h1, hne1⟩ | ⟨h2, hne2⟩)
                  · rcases hcL_sub l h1 with rfl | hin
                    · exact False.elim (hne1 rfl)
                    · exact hin
                  · rcases hcR_sub l h2 with rfl | hin
                    · exact False.elim (hne2 rfl)
                    · exact hin
              simp only [qbfStepToSpace, QResSpaceStep.isValid, hqL_some, hqR_some,
                Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨hpiv, (hmemL _).mpr hpL⟩, (hmemR _).mpr hpR⟩, ?_⟩
              exact isNonTaut_of_qClauseSet_eq hset_res hnt
      let cfg1 := (qbfStepToSpace s).next cfg
      let prev1 := prev ++ [s.clause]
      have hnext_len : cfg1.length = prev.length + 1 := by
        cases s <;> simp [cfg1, qbfStepToSpace, QResSpaceStep.next, hlen]
      have hnext_set : ∀ (i : Nat) (hp : i < prev1.length) (hc : i < cfg1.length),
          qClauseSet (cfg1[i]'hc) = qClauseSet (prev1[i]'hp) := by
        intro i hp hc
        have hp' : i < prev.length + 1 := by simpa [prev1] using hp
        by_cases hilt : i < prev.length
        · have hic : i < cfg.length := hlen ▸ hilt
          have hget_l : cfg1[i]'hc = cfg[i]'hic := by
            cases s <;> exact List.getElem_append_left hic
          have hget_p : prev1[i]'hp = prev[i]'hilt := List.getElem_append_left hilt
          rw [hget_l, hget_p]
          exact hset i hilt hic
        · have hie : i = prev.length := by omega
          subst hie
          have hp_end : prev1[prev.length]'hp = s.clause := by simp [prev1]
          rw [hp_end]
          cases s with
          | axiomClause c =>
              have hc_end : cfg1[prev.length]'hc = c := by
                simp [cfg1, qbfStepToSpace, QResSpaceStep.next, hlen]
              rw [hc_end]; rfl
          | univRed u idx c =>
              have hc_end : cfg1[prev.length]'hc = univReduceClause u (cfg.getD idx []) := by
                simp [cfg1, qbfStepToSpace, QResSpaceStep.next, hlen]
              rw [hc_end]
              simp only [QBFResStep.isValid] at hs
              rcases h0 : prev[idx]? with _ | c₀ <;> rw [h0] at hs
              · cases hs
              · rcases Bool.and_eq_true_iff.mp hs with ⟨hL4, _⟩
                rcases Bool.and_eq_true_iff.mp hL4 with ⟨hL3, hc_sub_b⟩
                rcases Bool.and_eq_true_iff.mp hL3 with ⟨_, hc0_sub_b⟩
                have hc0_sub := List.all_eq_true.mp hc0_sub_b
                have hc_sub := List.all_eq_true.mp hc_sub_b
                have hidx_p : idx < prev.length := (List.getElem?_eq_some_iff.mp h0).1
                have hidx_c : idx < cfg.length := hlen ▸ hidx_p
                have hc0_d : cfg.getD idx [] = cfg[idx]'hidx_c := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_c, Option.getD_some]
                have hset0 : qClauseSet (cfg.getD idx []) = qClauseSet c₀ := by
                  rw [hc0_d, ← (List.getElem?_eq_some_iff.mp h0).2]; exact hset idx hidx_p hidx_c
                have hmem0 : ∀ l, l ∈ cfg.getD idx [] ↔ l ∈ c₀ := fun l => by
                  rw [← mem_qClauseSet (c := cfg.getD idx []), hset0, mem_qClauseSet]
                ext l
                simp only [mem_qClauseSet, mem_univReduceClause, hmem0]
                constructor
                · rintro ⟨hl0, hne⟩
                  rcases Bool.or_eq_true_iff.mp (hc0_sub l hl0) with heq | hin
                  · exact False.elim (hne (of_decide_eq_true heq))
                  · exact of_decide_eq_true hin
                · intro hl
                  have := Bool.and_eq_true_iff.mp (hc_sub l hl)
                  exact ⟨of_decide_eq_true this.1, of_decide_eq_true this.2⟩
          | resolve piv iL iR c =>
              have hc_end : cfg1[prev.length]'hc =
                  exactQResolvent (cfg.getD iL []) (cfg.getD iR []) piv := by
                simp [cfg1, qbfStepToSpace, QResSpaceStep.next, hlen]
              rw [hc_end]
              simp only [QBFResStep.isValid] at hs
              rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR
              · rw [hL] at hs; cases hs
              · rw [hL] at hs; cases hs
              · rw [hL, hR] at hs; cases hs
              · rw [hL, hR] at hs
                rcases Bool.and_eq_true_iff.mp hs with ⟨hL6, _⟩
                rcases Bool.and_eq_true_iff.mp hL6 with ⟨hL5, hc_sub_b⟩
                rcases Bool.and_eq_true_iff.mp hL5 with ⟨hL4, hcR_sub_b⟩
                rcases Bool.and_eq_true_iff.mp hL4 with ⟨_, hcL_sub_b⟩
                have hcL_sub := List.all_eq_true.mp hcL_sub_b
                have hcR_sub := List.all_eq_true.mp hcR_sub_b
                have hc_sub := List.all_eq_true.mp hc_sub_b
                have hiL_p : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
                have hiR_p : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
                have hiL_c : iL < cfg.length := hlen ▸ hiL_p
                have hiR_c : iR < cfg.length := hlen ▸ hiR_p
                have hdL : cfg.getD iL [] = cfg[iL]'hiL_c := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL_c, Option.getD_some]
                have hdR : cfg.getD iR [] = cfg[iR]'hiR_c := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR_c, Option.getD_some]
                have hsetL : qClauseSet (cfg.getD iL []) = qClauseSet cL := by
                  rw [hdL, ← (List.getElem?_eq_some_iff.mp hL).2]; exact hset iL hiL_p hiL_c
                have hsetR : qClauseSet (cfg.getD iR []) = qClauseSet cR := by
                  rw [hdR, ← (List.getElem?_eq_some_iff.mp hR).2]; exact hset iR hiR_p hiR_c
                have hmemL : ∀ l, l ∈ cfg.getD iL [] ↔ l ∈ cL := fun l => by
                  rw [← mem_qClauseSet (c := cfg.getD iL []), hsetL, mem_qClauseSet]
                have hmemR : ∀ l, l ∈ cfg.getD iR [] ↔ l ∈ cR := fun l => by
                  rw [← mem_qClauseSet (c := cfg.getD iR []), hsetR, mem_qClauseSet]
                ext l
                simp only [mem_qClauseSet, mem_exactQResolvent, hmemL, hmemR]
                constructor
                · rintro (⟨h1, hne1⟩ | ⟨h2, hne2⟩)
                  · rcases Bool.or_eq_true_iff.mp (hcL_sub l h1) with heq | hin
                    · exact False.elim (hne1 (of_decide_eq_true heq))
                    · exact of_decide_eq_true hin
                  · rcases Bool.or_eq_true_iff.mp (hcR_sub l h2) with heq | hin
                    · exact False.elim (hne2 (of_decide_eq_true heq))
                    · exact of_decide_eq_true hin
                · intro hl
                  rcases Bool.or_eq_true_iff.mp (hc_sub l hl) with h1 | h2
                  · have p1 := Bool.and_eq_true_iff.mp h1
                    exact Or.inl ⟨of_decide_eq_true p1.1, of_decide_eq_true p1.2⟩
                  · have p2 := Bool.and_eq_true_iff.mp h2
                    exact Or.inr ⟨of_decide_eq_true p2.1, of_decide_eq_true p2.2⟩
      obtain ⟨ihVal, ihLen, ihSet, ihTr⟩ :=
        ih prev1 cfg1 hrest (by simpa [prev1] using hnext_len) hnext_set
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, qResSpaceValid, hsVal, Bool.true_and]; exact ihVal
      · simp only [List.map_cons, qResSpaceRun, List.length_cons]
        change (qResSpaceRun cfg1 (ss.map qbfStepToSpace)).length = prev.length + (ss.length + 1)
        rw [ihLen]; simp only [prev1, List.length_append, List.length_singleton]; omega
      · intro i hp hc
        simp only [List.map_cons, qResSpaceRun] at hc ⊢
        have hp' : i < (prev1 ++ ss.map QBFResStep.clause).length := by
          simpa [prev1, List.append_assoc] using hp
        have heq := ihSet i hp' hc
        simpa only [prev1, List.append_assoc, List.singleton_append] using heq
      · intro m hm
        simp only [List.map_cons, qResSpaceTrace, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · simp only [List.length_cons]; omega
        · have hm2 := ihTr m hm'
          rw [List.length_append, List.length_singleton] at hm2
          simp only [List.length_cons]; omega

/-- Compile any sequential `QResProof Φ` into a `QResSpaceProof Φ` with `length = π.size`
and `clauseSpace ≤ π.size`. -/
theorem qResProof_to_qResSpace {Φ : PCNF} (π : QResProof Φ) :
    ∃ πs : QResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size := by
  have h := qbfSteps_to_qResSpaceAux false Φ π.steps [] [] π.valid rfl (fun _ hp => nomatch hp)
  let runOut := qResSpaceRun [] (π.steps.map qbfStepToSpace)
  let prevOut := [] ++ π.steps.map QBFResStep.clause
  have hlast_idx : π.steps.length - 1 < prevOut.length := by
    simp only [prevOut, List.nil_append, List.length_map]
    exact Nat.sub_lt π.one_le_size Nat.one_pos
  have hc_len : π.steps.length - 1 < runOut.length := by
    change π.steps.length - 1 < (qResSpaceRun [] (π.steps.map qbfStepToSpace)).length
    rw [h.2.1]; simp only [List.length_nil, Nat.zero_add]; exact Nat.sub_lt π.one_le_size Nat.one_pos
  have hset_nil : qClauseSet (runOut[π.steps.length - 1]'hc_len) =
      qClauseSet (prevOut[π.steps.length - 1]'hlast_idx) :=
    h.2.2.1 (π.steps.length - 1) hlast_idx hc_len
  have hlast_eq : prevOut[π.steps.length - 1]'hlast_idx = [] := by
    simp only [prevOut, List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  rw [hlast_eq, show qClauseSet [] = ∅ from rfl, qClauseSet_eq_empty_iff] at hset_nil
  have hnil : [] ∈ qResSpaceRun [] (π.steps.map qbfStepToSpace) :=
    hset_nil ▸ List.getElem_mem hc_len
  let πs : QResSpaceProof Φ := ⟨π.steps.map qbfStepToSpace, h.1, hnil⟩
  refine ⟨πs, by simp [πs, QResSpaceProof.length, QResProof.size], ?_⟩
  refine qResSpaceTraceClauseSpace_le [] _ π.size fun m hm =>
    Nat.le_trans (qCfgClauseSpace_le_length m) (by simpa [QResProof.size] using h.2.2.2 m hm)

/-- Compile any sequential `QUResProof Φ` into a `QUResSpaceProof Φ` with `length = π.size`
and `clauseSpace ≤ π.size`. -/
theorem quResProof_to_quResSpace {Φ : PCNF} (π : QUResProof Φ) :
    ∃ πs : QUResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size := by
  have h := qbfSteps_to_qResSpaceAux true Φ π.steps [] [] π.valid rfl (fun _ hp => nomatch hp)
  let runOut := qResSpaceRun [] (π.steps.map qbfStepToSpace)
  let prevOut := [] ++ π.steps.map QBFResStep.clause
  have hlast_idx : π.steps.length - 1 < prevOut.length := by
    simp only [prevOut, List.nil_append, List.length_map]
    exact Nat.sub_lt π.one_le_size Nat.one_pos
  have hc_len : π.steps.length - 1 < runOut.length := by
    change π.steps.length - 1 < (qResSpaceRun [] (π.steps.map qbfStepToSpace)).length
    rw [h.2.1]; simp only [List.length_nil, Nat.zero_add]; exact Nat.sub_lt π.one_le_size Nat.one_pos
  have hset_nil : qClauseSet (runOut[π.steps.length - 1]'hc_len) =
      qClauseSet (prevOut[π.steps.length - 1]'hlast_idx) :=
    h.2.2.1 (π.steps.length - 1) hlast_idx hc_len
  have hlast_eq : prevOut[π.steps.length - 1]'hlast_idx = [] := by
    simp only [prevOut, List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  rw [hlast_eq, show qClauseSet [] = ∅ from rfl, qClauseSet_eq_empty_iff] at hset_nil
  have hnil : [] ∈ qResSpaceRun [] (π.steps.map qbfStepToSpace) :=
    hset_nil ▸ List.getElem_mem hc_len
  let πs : QUResSpaceProof Φ := ⟨π.steps.map qbfStepToSpace, h.1, hnil⟩
  refine ⟨πs, by simp [πs, QUResSpaceProof.length, QUResProof.size], ?_⟩
  refine qResSpaceTraceClauseSpace_le [] _ π.size fun m hm =>
    Nat.le_trans (qCfgClauseSpace_le_length m) (by simpa [QUResProof.size] using h.2.2.2 m hm)

private def ldStepToSpace : LDStep → LDQResSpaceStep
  | .axiomClause c => .download c
  | .univRed u idx _ => .univRed u idx
  | .ldResolve piv iL iR _ => .ldResolve piv iL iR

private theorem ldStepToSpace_isValid_and_next (Φ : PCNF) (prev : List LDClause) (s : LDStep)
    (hs : s.isValid Φ prev = true) :
    (ldStepToSpace s).isValid Φ prev = true ∧
    (ldStepToSpace s).next prev = prev ++ [s.clause] := by
  cases s with
  | axiomClause c =>
      exact ⟨hs, rfl⟩
  | univRed u idx c =>
      simp only [LDStep.isValid] at hs
      rcases h0 : prev[idx]? with _ | c₀ <;> rw [h0] at hs
      · cases hs
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hidx : idx < prev.length := (List.getElem?_eq_some_iff.mp h0).1
        have hc₀_d : prev.getD idx [] = c₀ := by
          rw [List.getD_eq_getElem?_getD, h0, Option.getD_some]
        refine ⟨?_, ?_⟩
        · simp only [ldStepToSpace, LDQResSpaceStep.isValid, h0, Bool.and_eq_true]
          exact hs.1
        · simp only [ldStepToSpace, LDQResSpaceStep.next, hc₀_d, ← hs.2, LDStep.clause]
  | ldResolve piv iL iR c =>
      simp only [LDStep.isValid] at hs
      rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR
      · rw [hL] at hs; cases hs
      · rw [hL] at hs; cases hs
      · rw [hL, hR] at hs; cases hs
      · rw [hL, hR] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hcL_d : prev.getD iL [] = cL := by
          rw [List.getD_eq_getElem?_getD, hL, Option.getD_some]
        have hcR_d : prev.getD iR [] = cR := by
          rw [List.getD_eq_getElem?_getD, hR, Option.getD_some]
        refine ⟨?_, ?_⟩
        · simp only [ldStepToSpace, LDQResSpaceStep.isValid, hL, hR, Bool.and_eq_true,
            decide_eq_true_eq]
          exact hs.1
        · simp only [ldStepToSpace, LDQResSpaceStep.next, hcL_d, hcR_d, ← hs.2, LDStep.clause]

private theorem ldSteps_to_ldQResSpaceAux (Φ : PCNF) :
    ∀ (steps : List LDStep) (prev : List LDClause),
      ldStepsValid Φ prev steps = true →
      ldResSpaceValid Φ prev (steps.map ldStepToSpace) = true ∧
      ldResSpaceRun prev (steps.map ldStepToSpace) = prev ++ steps.map LDStep.clause ∧
      ∀ m ∈ ldResSpaceTrace prev (steps.map ldStepToSpace), m.length ≤ prev.length + steps.length := by
  intro steps
  induction steps with
  | nil =>
      intro prev _
      refine ⟨rfl, by simp [ldResSpaceRun], fun m hm => ?_⟩
      simp only [List.map_nil, ldResSpaceTrace, List.mem_singleton] at hm
      subst hm; exact Nat.le_refl _
  | cons s ss ih =>
      intro prev hv
      simp only [ldStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hsV, hsN⟩ := ldStepToSpace_isValid_and_next Φ prev s hv.1
      obtain ⟨ihV, ihR, ihT⟩ := ih (prev ++ [s.clause]) hv.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, ldResSpaceValid, hsV, hsN, Bool.true_and]; exact ihV
      · simp only [List.map_cons, ldResSpaceRun, hsN]
        rw [ihR, List.append_assoc, List.singleton_append]
      · intro m hm
        simp only [List.map_cons, ldResSpaceTrace, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · simp only [List.length_cons]; omega
        · rw [hsN] at hm'
          have hm2 := ihT m hm'
          rw [List.length_append, List.length_singleton] at hm2
          simp only [List.length_cons]; omega

/-- Compile any sequential `LDQResProof Φ` into an `LDQResSpaceProof Φ` with `length = π.size`
and `clauseSpace ≤ π.size`. -/
theorem ldQResProof_to_ldQResSpace {Φ : PCNF} (π : LDQResProof Φ) :
    ∃ πs : LDQResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size := by
  have h := ldSteps_to_ldQResSpaceAux Φ π.steps [] π.valid
  have hne : π.steps.map LDStep.clause ≠ [] := fun hm => π.nonempty (List.map_eq_nil_iff.mp hm)
  have hlast_mem : [] ∈ ldResSpaceRun [] (π.steps.map ldStepToSpace) := by
    rw [h.2.1, List.nil_append]
    rw [← π.concludes_empty]
    have hidx : π.steps.length - 1 < π.steps.length := Nat.sub_lt π.one_le_size Nat.one_pos
    rw [List.getLast_eq_getElem π.nonempty, ← List.getElem_map (f := LDStep.clause)]
    exact List.getElem_mem (by rw [List.length_map]; exact hidx)
  let πs : LDQResSpaceProof Φ := ⟨π.steps.map ldStepToSpace, h.1, hlast_mem⟩
  refine ⟨πs, by simp [πs, LDQResSpaceProof.length, LDQResProof.size], ?_⟩
  refine ldResSpaceTraceClauseSpace_le [] _ π.size fun m hm =>
    Nat.le_trans (ldCfgClauseSpace_le_length m) (by simpa [LDQResProof.size] using h.2.2 m hm)

/-! ## Section 2: Constant-Space `Q-Res` on `completionQBF n` (`JMS_n`) & `Tree-Q-Res` Separations -/

private def jmsGoalList (m : Nat) : QClause :=
  (List.range m).map fun i => ⟨3 * i + 2, true⟩

private theorem jmsGoalList_vars_lt {m : Nat} : ∀ l ∈ jmsGoalList m, l.var < 3 * m := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have hlt := List.mem_range.mp hi
  dsimp only; omega

private theorem jmsGoalList_nodup (m : Nat) : ((jmsGoalList m).map QLit.var).Nodup := by
  dsimp only [jmsGoalList]
  rw [List.map_map]
  exact nodup_map_of_inj List.nodup_range fun a b h => by dsimp only [Function.comp_def] at h; omega

private def jmsSpaceBlock (k : Nat) : List QResSpaceStep :=
  [ .download [⟨3 * k, true⟩, ⟨3 * k + 1, true⟩, ⟨3 * k + 2, false⟩],
    .download [⟨3 * k, false⟩, ⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩],
    .resolve (3 * k + 2) 0 1,
    .resolve (3 * k + 2) 0 2,
    .univRed (3 * k + 1) 3,
    .univRed (3 * k + 1) 4,
    .resolve (3 * k) 5 6,
    .erase [7] ]

private theorem jmsPrefix_vars_local : ∀ n : Nat, prefixVars (jmsPrefix n) = List.range (3 * n)
  | 0 => rfl
  | n + 1 => by
      dsimp only [jmsPrefix]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [prefixVars, List.map_append, List.map_cons, List.map_nil]
      change prefixVars (jmsPrefix n) ++ [3 * n, 3 * n + 1, 3 * n + 2] = _
      rw [jmsPrefix_vars_local n,
        show 3 * (n + 1) = 3 * n + 1 + 1 + 1 from by omega,
        List.range_succ, List.range_succ, List.range_succ]
      simp [List.append_assoc]

private theorem quantOf_jmsPrefix_local (n v : Nat) (hv : v < 3 * n) :
    quantOf (jmsPrefix n) v =
      if v % 3 = 1 then some .univ else some .exist := by
  induction n with
  | zero => omega
  | succ k ih =>
      dsimp only [jmsPrefix]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      change quantOf (jmsPrefix k ++ [(.exist, 3 * k), (.univ, 3 * k + 1), (.exist, 3 * k + 2)]) v = _
      by_cases hlt : v < 3 * k
      · rw [quantOf_append_left (by rw [jmsPrefix_vars_local, List.mem_range]; exact hlt)]
        exact ih hlt
      · have hnin : v ∉ prefixVars (jmsPrefix k) := by
          rw [jmsPrefix_vars_local, List.mem_range]; omega
        rw [quantOf_append_right hnin]
        have hcases : v = 3 * k ∨ v = 3 * k + 1 ∨ v = 3 * k + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · have h0 : (3 * k) % 3 = 0 := by omega
          simp [quantOf, h0]
        · have h1 : (3 * k + 1) % 3 = 1 := by omega
          simp only [quantOf, h1, ↓reduceIte]
          split_ifs with h <;> simp_all
        · have h2 : (3 * k + 2) % 3 = 2 := by omega
          simp only [quantOf, h2]
          split_ifs with h <;> simp_all

private theorem levelOf_range_local' :
    ∀ (P : Prefix) (w len : Nat),
      prefixVars P = List.range' w len →
      ∀ v : Nat, w ≤ v → v < w + len → levelOf P v = v - w
  | [], _, len, h, _, hv1, hv2 => by
      have h0 : 0 = len := by simpa [prefixVars] using congrArg List.length h
      omega
  | (q, u) :: rest, w, len, h, v, hv1, hv2 => by
      cases len with
      | zero => omega
      | succ len' =>
          simp only [prefixVars, List.map_cons, List.range'_succ] at h
          have hu : u = w := (List.cons.inj h).1
          have hrest : prefixVars rest = List.range' (w + 1) len' := (List.cons.inj h).2
          rw [hu] at *
          by_cases heq : w = v
          · subst heq; simp [levelOf]
          · have ih := levelOf_range_local' rest (w + 1) len' hrest v (by omega) (by omega)
            simp only [levelOf, Ne.symm heq, ↓reduceIte, ih]
            omega

private theorem levelOf_range_local {P : Prefix} {N : Nat}
    (h : prefixVars P = List.range N) {v : Nat} (hv : v < N) :
    levelOf P v = v := by
  rw [List.range_eq_range'] at h
  simpa using levelOf_range_local' P 0 N h v (Nat.zero_le v) (by omega)

private theorem jmsSpaceBlock_spec {n k : Nat} (hk : k < n) (c₀ : QClause)
    (hset : qClauseSet c₀ = qClauseSet (jmsGoalList (k + 1))) (_hnt0 : isNonTaut c₀ = true) :
    ∃ c₁ : QClause,
      qResSpaceValid false (jmsPCNF n) [c₀] (jmsSpaceBlock k) = true ∧
      qResSpaceRun [c₀] (jmsSpaceBlock k) = [c₁] ∧
      qClauseSet c₁ = qClauseSet (jmsGoalList k) ∧
      isNonTaut c₁ = true ∧
      (∀ cfg ∈ qResSpaceTrace [c₀] (jmsSpaceBlock k), cfg.length ≤ 8) := by
  have hvars : prefixVars (jmsPCNF n).qprefix = List.range (3 * n) := jmsPrefix_vars_local n
  have hq0 : quantOf (jmsPCNF n).qprefix (3 * k) = some .exist := by
    dsimp only [jmsPCNF]
    rw [quantOf_jmsPrefix_local n (3 * k) (by omega), show (3 * k) % 3 = 0 from by omega]; rfl
  have hq1 : quantOf (jmsPCNF n).qprefix (3 * k + 1) = some .univ := by
    dsimp only [jmsPCNF]
    rw [quantOf_jmsPrefix_local n (3 * k + 1) (by omega), show (3 * k + 1) % 3 = 1 from by omega]; rfl
  have hq2 : quantOf (jmsPCNF n).qprefix (3 * k + 2) = some .exist := by
    dsimp only [jmsPCNF]
    rw [quantOf_jmsPrefix_local n (3 * k + 2) (by omega), show (3 * k + 2) % 3 = 2 from by omega]; rfl
  let aPos : QClause := [⟨3 * k, true⟩, ⟨3 * k + 1, true⟩, ⟨3 * k + 2, false⟩]
  let aNeg : QClause := [⟨3 * k, false⟩, ⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩]
  have haPos_mem : aPos ∈ (jmsPCNF n).matrix :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩)
  have haNeg_mem : aNeg ∈ (jmsPCNF n).matrix :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hnd_ax : ∀ s₁ s₂ : Bool,
      (([⟨3 * k, s₁⟩, ⟨3 * k + 1, s₂⟩, ⟨3 * k + 2, false⟩] : QClause).map QLit.var).Nodup := by
    intro _ _; change ([3 * k, 3 * k + 1, 3 * k + 2] : List Nat).Nodup
    refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩
  have haPos_nt : isNonTaut aPos = true := isNonTaut_of_nodup_vars (hnd_ax true true)
  have haNeg_nt : isNonTaut aNeg = true := isNonTaut_of_nodup_vars (hnd_ax false false)
  have hc0_iff : ∀ l, l ∈ c₀ ↔ l ∈ jmsGoalList k ∨ l = ⟨3 * k + 2, true⟩ := by
    intro l
    rw [← mem_qClauseSet (c := c₀), hset, mem_qClauseSet]
    dsimp only [jmsGoalList]
    rw [List.range_succ, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
  have hc0_pivot : ⟨3 * k + 2, true⟩ ∈ c₀ := (hc0_iff _).mpr (Or.inr rfl)
  let c2p := exactQResolvent c₀ aPos (3 * k + 2)
  let c2n := exactQResolvent c₀ aNeg (3 * k + 2)
  let c1p := univReduceClause (3 * k + 1) c2p
  let c1n := univReduceClause (3 * k + 1) c2n
  let c₁ := exactQResolvent c1p c1n (3 * k)
  have hc2p_iff : ∀ l, l ∈ c2p ↔ l ∈ jmsGoalList k ∨ l = ⟨3 * k, true⟩ ∨ l = ⟨3 * k + 1, true⟩ := by
    intro l
    rw [mem_exactQResolvent, hc0_iff]
    constructor
    · rintro (⟨h1 | rfl, hne⟩ | ⟨h2, hne⟩)
      · exact Or.inl h1
      · exact False.elim (hne rfl)
      · simp only [aPos, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hne rfl)
    · rintro (h | rfl | rfl)
      · exact Or.inl ⟨Or.inl h, fun heq => by
          have := jmsGoalList_vars_lt l h; subst heq; dsimp at this; omega⟩
      · exact Or.inr ⟨List.mem_cons_self, fun heq => by injection heq with hv; omega⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ List.mem_cons_self,
          fun heq => by injection heq with hv; omega⟩
  have hc2n_iff : ∀ l, l ∈ c2n ↔ l ∈ jmsGoalList k ∨ l = ⟨3 * k, false⟩ ∨ l = ⟨3 * k + 1, false⟩ := by
    intro l
    rw [mem_exactQResolvent, hc0_iff]
    constructor
    · rintro (⟨h1 | rfl, hne⟩ | ⟨h2, hne⟩)
      · exact Or.inl h1
      · exact False.elim (hne rfl)
      · simp only [aNeg, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hne rfl)
    · rintro (h | rfl | rfl)
      · exact Or.inl ⟨Or.inl h, fun heq => by
          have := jmsGoalList_vars_lt l h; subst heq; dsimp at this; omega⟩
      · exact Or.inr ⟨List.mem_cons_self, fun heq => by injection heq with hv; omega⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ List.mem_cons_self,
          fun heq => by injection heq with hv; omega⟩
  have hc2p_nt : isNonTaut c2p = true := by
    refine isNonTaut_of_subset (c₂ := jmsGoalList k ++ [⟨3 * k, true⟩, ⟨3 * k + 1, true⟩]) ?_ ?_
    · intro l hl
      rcases (hc2p_iff l).mp hl with h | h | h <;> simp [h]
    · refine isNonTaut_of_nodup_vars ?_
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨jmsGoalList_nodup k,
        List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩, fun a ha b hb _ => ?_⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      have := jmsGoalList_vars_lt l hl
      change b ∈ [3 * k, 3 * k + 1] at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · obtain rfl := List.mem_singleton.mp hb'; omega
  have hc2n_nt : isNonTaut c2n = true := by
    refine isNonTaut_of_subset (c₂ := jmsGoalList k ++ [⟨3 * k, false⟩, ⟨3 * k + 1, false⟩]) ?_ ?_
    · intro l hl
      rcases (hc2n_iff l).mp hl with h | h | h <;> simp [h]
    · refine isNonTaut_of_nodup_vars ?_
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨jmsGoalList_nodup k,
        List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩, fun a ha b hb _ => ?_⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      have := jmsGoalList_vars_lt l hl
      change b ∈ [3 * k, 3 * k + 1] at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · obtain rfl := List.mem_singleton.mp hb'; omega
  have hc1p_iff : ∀ l, l ∈ c1p ↔ l ∈ jmsGoalList k ∨ l = ⟨3 * k, true⟩ := by
    intro l; rw [mem_univReduceClause, hc2p_iff]
    constructor
    · rintro ⟨h | rfl | rfl, hne⟩
      · exact Or.inl h
      · exact Or.inr rfl
      · exact False.elim (hne rfl)
    · rintro (h | rfl)
      · exact ⟨Or.inl h, by have := jmsGoalList_vars_lt l h; omega⟩
      · exact ⟨Or.inr (Or.inl rfl), by dsimp; omega⟩
  have hc1n_iff : ∀ l, l ∈ c1n ↔ l ∈ jmsGoalList k ∨ l = ⟨3 * k, false⟩ := by
    intro l; rw [mem_univReduceClause, hc2n_iff]
    constructor
    · rintro ⟨h | rfl | rfl, hne⟩
      · exact Or.inl h
      · exact Or.inr rfl
      · exact False.elim (hne rfl)
    · rintro (h | rfl)
      · exact ⟨Or.inl h, by have := jmsGoalList_vars_lt l h; omega⟩
      · exact ⟨Or.inr (Or.inl rfl), by dsimp; omega⟩
  have hc1p_nt : isNonTaut c1p = true := isNonTaut_univReduceClause hc2p_nt
  have hc1n_nt : isNonTaut c1n = true := isNonTaut_univReduceClause hc2n_nt
  have hc1_iff : ∀ l, l ∈ c₁ ↔ l ∈ jmsGoalList k := by
    intro l
    rw [mem_exactQResolvent, hc1p_iff, hc1n_iff]
    constructor
    · rintro (⟨h | rfl, hne⟩ | ⟨h | rfl, hne⟩)
      · exact h
      · exact False.elim (hne rfl)
      · exact h
      · exact False.elim (hne rfl)
    · intro h
      exact Or.inl ⟨Or.inl h, fun heq => by
        have := jmsGoalList_vars_lt l h; subst heq; dsimp at this; omega⟩
  have hc1_set : qClauseSet c₁ = qClauseSet (jmsGoalList k) := by
    ext l; simp only [mem_qClauseSet, hc1_iff]
  have hc1_nt : isNonTaut c₁ = true :=
    isNonTaut_of_subset (fun l hl => (hc1_iff l).mp hl) (isNonTaut_of_nodup_vars (jmsGoalList_nodup k))
  have hlev_p : ∀ l ∈ c2p, (!quantOf (jmsPCNF n).qprefix l.var == some .exist) = true ∨
      decide (levelOf (jmsPCNF n).qprefix l.var < levelOf (jmsPCNF n).qprefix (3 * k + 1)) = true := by
    intro l hl
    rw [levelOf_range_local hvars (v := 3 * k + 1) (by omega)]
    rcases (hc2p_iff l).mp hl with h | rfl | rfl
    · right; have := jmsGoalList_vars_lt l h
      rw [decide_eq_true_eq, levelOf_range_local hvars (v := l.var) (by omega)]; omega
    · right; rw [decide_eq_true_eq, levelOf_range_local hvars (v := 3 * k) (by omega)]; omega
    · left; dsimp; rw [hq1]; rfl
  have hlev_n : ∀ l ∈ c2n, (!quantOf (jmsPCNF n).qprefix l.var == some .exist) = true ∨
      decide (levelOf (jmsPCNF n).qprefix l.var < levelOf (jmsPCNF n).qprefix (3 * k + 1)) = true := by
    intro l hl
    rw [levelOf_range_local hvars (v := 3 * k + 1) (by omega)]
    rcases (hc2n_iff l).mp hl with h | rfl | rfl
    · right; have := jmsGoalList_vars_lt l h
      rw [decide_eq_true_eq, levelOf_range_local hvars (v := l.var) (by omega)]; omega
    · right; rw [decide_eq_true_eq, levelOf_range_local hvars (v := 3 * k) (by omega)]; omega
    · left; dsimp; rw [hq1]; rfl
  let cfg1 := [c₀, aPos]
  let cfg2 := [c₀, aPos, aNeg]
  let cfg3 := [c₀, aPos, aNeg, c2p]
  let cfg4 := [c₀, aPos, aNeg, c2p, c2n]
  let cfg5 := [c₀, aPos, aNeg, c2p, c2n, c1p]
  let cfg6 := [c₀, aPos, aNeg, c2p, c2n, c1p, c1n]
  let cfg7 := [c₀, aPos, aNeg, c2p, c2n, c1p, c1n, c₁]
  have hs0 : (QResSpaceStep.download aPos).isValid false (jmsPCNF n) [c₀] = true := by
    simp [QResSpaceStep.isValid, haPos_mem, haPos_nt]
  have hs1 : (QResSpaceStep.download aNeg).isValid false (jmsPCNF n) cfg1 = true := by
    simp [QResSpaceStep.isValid, haNeg_mem, haNeg_nt]
  have hs2 : (QResSpaceStep.resolve (3 * k + 2) 0 1).isValid false (jmsPCNF n) cfg2 = true := by
    simp only [QResSpaceStep.isValid, cfg2, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by simp [hq2], hc0_pivot⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
      hc2p_nt⟩
  have hs3 : (QResSpaceStep.resolve (3 * k + 2) 0 2).isValid false (jmsPCNF n) cfg3 = true := by
    simp only [QResSpaceStep.isValid, cfg3, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by simp [hq2], hc0_pivot⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
      hc2n_nt⟩
  have hs4 : (QResSpaceStep.univRed (3 * k + 1) 3).isValid false (jmsPCNF n) cfg4 = true := by
    simp only [QResSpaceStep.isValid, cfg4, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨by simp [hq1], hlev_p⟩, hc1p_nt⟩
  have hs5 : (QResSpaceStep.univRed (3 * k + 1) 4).isValid false (jmsPCNF n) cfg5 = true := by
    simp only [QResSpaceStep.isValid, cfg5, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨by simp [hq1], hlev_n⟩, hc1n_nt⟩
  have hs6 : (QResSpaceStep.resolve (3 * k) 5 6).isValid false (jmsPCNF n) cfg6 = true := by
    simp only [QResSpaceStep.isValid, cfg6, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by simp [hq0], (hc1p_iff _).mpr (Or.inr rfl)⟩, (hc1n_iff _).mpr (Or.inr rfl)⟩, hc1_nt⟩
  have hs7 : (QResSpaceStep.erase [7]).isValid false (jmsPCNF n) cfg7 = true := by
    simp [QResSpaceStep.isValid, cfg7]
  have hv7 : qResSpaceValid false (jmsPCNF n) cfg7 [.erase [7]] = true := by
    simp [qResSpaceValid, hs7]
  have hv6 : qResSpaceValid false (jmsPCNF n) cfg6 [.resolve (3 * k) 5 6, .erase [7]] = true := by
    simp only [qResSpaceValid, hs6, Bool.true_and]; exact hv7
  have hv5 : qResSpaceValid false (jmsPCNF n) cfg5
      [.univRed (3 * k + 1) 4, .resolve (3 * k) 5 6, .erase [7]] = true := by
    simp only [qResSpaceValid, hs5, Bool.true_and]; exact hv6
  have hv4 : qResSpaceValid false (jmsPCNF n) cfg4
      [.univRed (3 * k + 1) 3, .univRed (3 * k + 1) 4, .resolve (3 * k) 5 6, .erase [7]] = true := by
    simp only [qResSpaceValid, hs4, Bool.true_and]; exact hv5
  have hv3 : qResSpaceValid false (jmsPCNF n) cfg3
      [.resolve (3 * k + 2) 0 2, .univRed (3 * k + 1) 3, .univRed (3 * k + 1) 4,
       .resolve (3 * k) 5 6, .erase [7]] = true := by
    simp only [qResSpaceValid, hs3, Bool.true_and]; exact hv4
  have hv2 : qResSpaceValid false (jmsPCNF n) cfg2
      [.resolve (3 * k + 2) 0 1, .resolve (3 * k + 2) 0 2, .univRed (3 * k + 1) 3,
       .univRed (3 * k + 1) 4, .resolve (3 * k) 5 6, .erase [7]] = true := by
    simp only [qResSpaceValid, hs2, Bool.true_and]; exact hv3
  have hv1 : qResSpaceValid false (jmsPCNF n) cfg1
      [.download aNeg, .resolve (3 * k + 2) 0 1, .resolve (3 * k + 2) 0 2,
       .univRed (3 * k + 1) 3, .univRed (3 * k + 1) 4, .resolve (3 * k) 5 6, .erase [7]] = true := by
    simp only [qResSpaceValid, hs1, Bool.true_and]; exact hv2
  refine ⟨c₁, ?_, ?_, hc1_set, hc1_nt, ?_⟩
  · dsimp only [jmsSpaceBlock, qResSpaceValid]
    rw [hs0, Bool.true_and]; exact hv1
  · dsimp only [jmsSpaceBlock, qResSpaceRun, QResSpaceStep.next]
    rfl
  · intro cfg hcfg
    dsimp only [jmsSpaceBlock, qResSpaceTrace, QResSpaceStep.next] at hcfg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcfg
    rcases hcfg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem jmsSpaceChain_spec (n : Nat) :
    ∀ d ≤ n, ∃ (ss : List QResSpaceStep) (c : QClause),
      qResSpaceValid false (jmsPCNF n) [jmsGoalList n] ss = true ∧
      qResSpaceRun [jmsGoalList n] ss = [c] ∧
      qClauseSet c = qClauseSet (jmsGoalList (n - d)) ∧
      isNonTaut c = true ∧
      ss.length = 8 * d ∧
      (∀ cfg ∈ qResSpaceTrace [jmsGoalList n] ss, cfg.length ≤ 8) := by
  intro d hd
  induction d with
  | zero =>
      refine ⟨[], jmsGoalList n, rfl, rfl, rfl, isNonTaut_of_nodup_vars (jmsGoalList_nodup n),
        rfl, fun cfg hcfg => ?_⟩
      simp only [qResSpaceTrace, List.mem_singleton] at hcfg
      subst hcfg; simp
  | succ d' ih =>
      obtain ⟨ss, c₀, hval0, hrun0, hset0, hnt0, hlen0, htr0⟩ := ih (by omega)
      let k := n - (d' + 1)
      have hk_lt : k < n := by omega
      have hsucc : n - d' = k + 1 := by omega
      rw [hsucc] at hset0
      obtain ⟨c₁, hvalB, hrunB, hsetB, hnt1, htrB⟩ := jmsSpaceBlock_spec hk_lt c₀ hset0 hnt0
      refine ⟨ss ++ jmsSpaceBlock k, c₁, ?_, ?_, hsetB, hnt1, ?_, ?_⟩
      · rw [qResSpaceValid_append, hval0, hrun0, hvalB]; rfl
      · rw [qResSpaceRun_append, hrun0, hrunB]
      · rw [List.length_append, hlen0]
        simp only [jmsSpaceBlock, List.length_cons, List.length_nil]; omega
      · intro cfg hcfg
        rcases mem_qResSpaceTrace_append _ _ _ hcfg with h1 | h2
        · exact htr0 cfg h1
        · rw [hrun0] at h2; exact htrB cfg h2

/-- **Constant-Space (`≤ 8`) and Linear-Length (`≤ 8 * n + 1`) `Q-Res` Refutation of
`completionQBF n` (`JMS_n`):**
Maintains only the current goal clause between elimination blocks, achieving constant clause
space `≤ 8` and linear step length `≤ 8 * n + 1`. -/
theorem qResSpace_completionQBF_const_space (n : Nat) :
    ∃ π : QResSpaceProof (completionQBF n),
      π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1 := by
  obtain ⟨ss, cFin, hvalS, hrunS, hsetFin, _, hlenS, htrS⟩ := jmsSpaceChain_spec n n (Nat.le_refl n)
  rw [Nat.sub_self] at hsetFin
  have hcFin_nil : cFin = [] := by
    rw [← qClauseSet_eq_empty_iff, hsetFin]; rfl
  subst hcFin_nil
  have hg_mem : jmsGoalList n ∈ (completionQBF n).matrix := by
    dsimp only [completionQBF, jmsPCNF, jmsMatrix]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hg_nt : isNonTaut (jmsGoalList n) = true := isNonTaut_of_nodup_vars (jmsGoalList_nodup n)
  let init : QResSpaceStep := .download (jmsGoalList n)
  have hvalAll : qResSpaceValid false (completionQBF n) [] (init :: ss) = true := by
    simp only [qResSpaceValid, init, QResSpaceStep.isValid, QResSpaceStep.next, List.nil_append,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hg_mem, hg_nt⟩, hvalS⟩
  have hnilAll : [] ∈ qResSpaceRun [] (init :: ss) := by
    simp only [qResSpaceRun, init, QResSpaceStep.next, List.nil_append]
    rw [hrunS]; exact List.mem_singleton.mpr rfl
  let π : QResSpaceProof (completionQBF n) := ⟨init :: ss, hvalAll, hnilAll⟩
  refine ⟨π, ?_, ?_⟩
  · refine qResSpaceTraceClauseSpace_le [] (init :: ss) 8 fun m hm => ?_
    simp only [qResSpaceTrace, init, QResSpaceStep.next, List.nil_append, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · simp only [qCfgClauseSpace]
      exact Nat.le_trans (List.toFinset_card_le _) (by simp)
    · exact Nat.le_trans (qCfgClauseSpace_le_length m) (htrS m hm')
  · dsimp only [π, QResSpaceProof.length]
    rw [List.length_cons, hlenS]

/-- **Unconditional `Tree-Q-Res` vs. `Q-Res` Space & Size Separation (`completionQBF n`):**
For every `n : Nat`, `completionQBF n` (`= jmsPCNF n`) admits a constant-clause-space (`≤ 8`) and
linear-length (`≤ 8 * n + 1`) `QResSpaceProof`, yet every `TreeQResProof (completionQBF n)`
requires linear Strahler tree space `n ≤ π.strahlerSpace`, exponential leaf count
`2 ^ (n - 1) ≤ π.leaves`, and exponential node size `2 ^ n ≤ 2 * π.nodeSize + 1`. -/
theorem treeQRes_vs_qRes_separation (n : Nat) :
    (∃ π : QResSpaceProof (completionQBF n),
      π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
    (∀ π : TreeQResProof (completionQBF n),
      n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1) :=
  ⟨qResSpace_completionQBF_const_space n, fun π => treeQRes_completionQBF_space_lb n π⟩

/-- **`Tree-Q-Res` vs. `LD-Q-Res` Separation on `equalityQBF n`:**
Every `equalityQBF n` admits a linear-size (`= 5 * n + 1`) `LDQResSpaceProof`, whereas every
`TreeQResProof (equalityQBF n)` requires linear Strahler space `n ≤ π.strahlerSpace` and
exponential leaf count `2 ^ (n - 1) ≤ π.leaves`. -/
theorem treeQRes_vs_ldQRes_equalityQBF_separation (n : Nat) :
    (∃ π : LDQResSpaceProof (equalityQBF n),
      π.length = 5 * n + 1 ∧ π.clauseSpace ≤ 5 * n + 1) ∧
    (∀ π : TreeQResProof (equalityQBF n),
      n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1) := by
  obtain ⟨πL, hsz, _⟩ := ldQRes_equalityQBF_linear_refutation n
  obtain ⟨πs, hlen, hcs⟩ := ldQResProof_to_ldQResSpace πL
  exact ⟨⟨πs, hlen.trans hsz, hsz ▸ hcs⟩, fun π => treeQRes_equalityQBF_space_lb n π⟩

/-- **Genuine `Π₂` Pebbling Separation of `Tree-Q-Res` Space from Linear `Q-Res` Length:**
For every `h ≥ 1`, the genuine `Π₂` quantified pebbling formula `qPebXorPCNF (treePebDAG h hh)`
admits a linear-length `QResSpaceProof` (`≤ 26 * (treePebDAG h hh).numVerts + 7`), whereas
every `TreeQResProof` requires clause space and Strahler space at least `h / 2`. -/
theorem treeQRes_vs_qRes_pi2_pebbling_separation (h : Nat) (hh : 1 ≤ h) :
    (∃ π : QResSpaceProof (qPebXorPCNF (treePebDAG h hh)),
      π.length ≤ 26 * (treePebDAG h hh).numVerts + 7) ∧
    (∀ π : TreeQResProof (qPebXorPCNF (treePebDAG h hh)),
      h / 2 ≤ π.toQResSpace.clauseSpace ∧ h / 2 ≤ π.strahlerSpace + 1) := by
  obtain ⟨πr, hlenr, _⟩ := pebXorCNF_linear_length_const_width (treePebDAG h hh)
  obtain ⟨πq, _, hlenq⟩ := resConfig_to_qResSpace_qGate πr
  exact ⟨⟨πq, Nat.le_trans hlenq (by omega)⟩, fun π => qPebXorPCNF_clauseSpace_lb h hh π⟩

/-! ## Section 3: Cross-Calculus QBF Space & Size–Space Separations -/

/-- **Strict Space & Length Separation of `Q-Res` / `QU-Res` / `∀Exp+Res` below `LD-Q-Res`
on `equalityQBF n`:**
`LD-Q-Res` refutes `equalityQBF n` in linear length `= 5 * n + 1` (and clause space `≤ 5 * n + 1`),
whereas `Q-Res` and `QU-Res` require `n ≤ totalSpace`, `n ≤ varSpace`, and `2 ^ n ≤ length`, and
`∀Exp+Res` requires `n + 1 ≤ clauseSpace`, `n ≤ totalSpace`, and `2 ^ n ≤ length + 1`. -/
theorem qRes_vs_ldQRes_equalityQBF_space_separation (n : Nat) :
    (∃ π : LDQResSpaceProof (equalityQBF n),
      π.length = 5 * n + 1 ∧ π.clauseSpace ≤ 5 * n + 1) ∧
    (∀ π : QResSpaceProof (equalityQBF n),
      n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
    (∀ π : QUResSpaceProof (equalityQBF n),
      n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
    (∀ π : ForallExpSpaceProof (equalityQBF n),
      n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1) := by
  obtain ⟨πL, hsz, _⟩ := ldQRes_equalityQBF_linear_refutation n
  obtain ⟨πs, hlen, hcs⟩ := ldQResProof_to_ldQResSpace πL
  exact ⟨⟨πs, hlen.trans hsz, hsz ▸ hcs⟩, (equalityQBF_totalSpace_lb n).1,
    fun π =>
      ⟨(equalityQBF_totalSpace_lb n).2.1 π |>.1,
       (equalityQBF_totalSpace_lb n).2.1 π |>.2,
       Nat.le_trans ((equalityQBF_exp_lb_qRes_quRes_expRes n).2.1 π.toQURes)
         (quResSpace_to_quRes_size_le π)⟩,
    fun π =>
      ⟨(equalityQBF_totalSpace_lb n).2.2.2 π |>.1,
       by have h1 := (equalityQBF_totalSpace_lb n).2.2.2 π |>.1
          have h2 := π.clauseSpace_le_totalSpace_add_one
          omega,
       (equalityQBF_totalSpace_lb n).2.2.2 π |>.2⟩⟩

/-- **Incomparability of `Q-Res` and `∀Exp+Res` (`completionQBF n` vs. `qparityPCNF n`):**
1. On `completionQBF n`, `Q-Res` has constant clause space `≤ 8` and linear length `≤ 8 * n + 1`,
   while `∀Exp+Res` requires `n + 1 ≤ clauseSpace`, `n ≤ totalSpace`, and `2 ^ n ≤ length + 1`.
2. On `qparityPCNF n` (`1 ≤ n`), `∀Exp+Res` has linear length `≤ 18 * n + 4` and clause space
   `≤ 18 * n + 4` (and `LD-Q-Res` has `≤ 10 * n + 2`), while `QResSpaceProof` requires
   `n + 1 ≤ totalSpace`, `n + 1 ≤ varSpace`, `n + 1 ≤ maxWidth`, and the `AC⁰` exponential
   trade-off, plus superpolynomial length in both `QResSpaceProof` and `QUResSpaceProof`. -/
theorem qRes_vs_forallExpRes_space_incomparability :
    (∀ n : Nat,
      (∃ π : QResSpaceProof (completionQBF n), π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
      (∀ π : ForallExpSpaceProof (completionQBF n),
        n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
    ((∀ n : Nat, 1 ≤ n →
        (∃ π : ForallExpSpaceProof (qparityPCNF n), π.length ≤ 18 * n + 4 ∧ π.clauseSpace ≤ 18 * n + 4) ∧
        (∃ π : LDQResSpaceProof (qparityPCNF n), π.length ≤ 10 * n + 2 ∧ π.clauseSpace ≤ 10 * n + 2)) ∧
     (∀ (n : Nat) (π : QResSpaceProof (qparityPCNF n)),
        n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ n + 1 ≤ π.maxWidth ∧
        (∀ {ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ →
          16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 → 3 ^ ℓ ≤ 4 * (2 * n + 2 * π.length + 2))) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResSpaceProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).length ≤ A * (n + 2) ^ k)) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResSpaceProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).length ≤ A * (n + 2) ^ k))) := by
  refine ⟨fun n => ⟨qResSpace_completionQBF_const_space n, fun π =>
    ⟨(completionQBF_totalSpace_lb n).2.2.2 π |>.1,
     by have h1 := (completionQBF_totalSpace_lb n).2.2.2 π |>.1
        have h2 := π.clauseSpace_le_totalSpace_add_one
        omega,
     (completionQBF_totalSpace_lb n).2.2.2 π |>.2⟩⟩,
    ⟨fun n hn => ?_, fun n π => qparity_totalSpace_and_length_lb n π,
     fun A k π hpoly => ?_, fun A k π hpoly => ?_⟩⟩
  · obtain ⟨πF, hF⟩ := forallExpRes_qparity_poly_refutation hn
    have hFs := forallExpRes_to_forallExpSpace_spec πF
    obtain ⟨πL, hL⟩ := ldQRes_qparity_poly_refutation hn
    obtain ⟨πLs, hLlen, hLcs⟩ := ldQResProof_to_ldQResSpace πL
    exact ⟨⟨ForallExpResProof.toForallExpSpace πF, Nat.le_trans hFs.1 hF, Nat.le_trans hFs.2 hF⟩,
      ⟨πLs, hLlen ▸ hL, Nat.le_trans hLcs hL⟩⟩
  · refine qres_qparity_superpoly_lower_bound A k (fun n hn => (π n hn).toQRes) fun n hn => ?_
    exact Nat.le_trans (qResSpace_to_qRes_size_le (π n hn)) (hpoly n hn)
  · refine qures_qparity_superpoly_lower_bound A k (fun n hn => (π n hn).toQURes) fun n hn => ?_
    exact Nat.le_trans (quResSpace_to_quRes_size_le (π n hn)) (hpoly n hn)

/-- **Strict Separations on `kbkfPCNF n` (`Q-Res` vs. `QU-Res` & `LD-Q-Res`) and `kbkflqPCNF n`
(`LD-Q-Res` vs. `QU-Res`):**
1. On `kbkfPCNF n`, `QU-Res` and `LD-Q-Res` admit linear blackboard proofs (`≤ 13 * n + 5` and
   `≤ 11 * n + 5`), while every `QResSpaceProof` requires `n + 1 ≤ totalSpace`, `n + 1 ≤ varSpace`,
   and `2 ^ n ≤ length`.
2. On `kbkflqPCNF n`, `QU-Res` admits a linear blackboard proof (`≤ 17 * n + 7`), while every
   `LDQResSpaceProof` requires `2 ^ n ≤ length`. -/
theorem quRes_vs_ldQRes_and_qRes_kbkf_separations (n : Nat) :
    ((∃ π : QUResSpaceProof (kbkfPCNF n), π.length ≤ 13 * n + 5 ∧ π.clauseSpace ≤ 13 * n + 5) ∧
     (∃ π : LDQResSpaceProof (kbkfPCNF n), π.length ≤ 11 * n + 5 ∧ π.clauseSpace ≤ 11 * n + 5) ∧
     (∀ π : QResSpaceProof (kbkfPCNF n),
        n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ 2 ^ n ≤ π.length)) ∧
    ((∃ π : QUResSpaceProof (kbkflqPCNF n), π.length ≤ 17 * n + 7 ∧ π.clauseSpace ≤ 17 * n + 7) ∧
     (∀ π : LDQResSpaceProof (kbkflqPCNF n), 2 ^ n ≤ π.length)) := by
  obtain ⟨πQU, hQU⟩ := qures_kbkf_poly_refutation n
  obtain ⟨πQUs, hQUlen, hQUcs⟩ := quResProof_to_quResSpace πQU
  obtain ⟨πLD, hLD⟩ := ldQRes_kbkf_poly_refutation n
  obtain ⟨πLDs, hLDlen, hLDcs⟩ := ldQResProof_to_ldQResSpace πLD
  obtain ⟨πLQs, hLQlen⟩ := qures_kbkflq_poly_refutation n
  obtain ⟨πLQss, hLQslen, hLQscs⟩ := quResProof_to_quResSpace πLQs
  exact ⟨⟨⟨πQUs, hQUlen ▸ hQU, Nat.le_trans hQUcs hQU⟩,
      ⟨πLDs, hLDlen ▸ hLD, Nat.le_trans hLDcs hLD⟩,
      (kbkf_totalSpace_and_exp_length_lb n).1⟩,
    ⟨⟨πLQss, hLQslen ▸ hLQlen, Nat.le_trans hLQscs hLQlen⟩,
     fun π => kbkflq_exp_length_lb n π⟩⟩

/-- **Complete QBF Proof-Space Separation Hierarchy Bundle:**
Combines all calculus separations in space and size:
`Tree-Q-Res ⊊ Q-Res`, `Tree-Q-Res ⊊ LD-Q-Res`, `Q-Res ⊊ LD-Q-Res`, `Q-Res ⊊ QU-Res`,
`LD-Q-Res ⊊ QU-Res`, and `Q-Res ⊥ ∀Exp+Res`. -/
theorem qbf_space_calculi_hierarchy_separations :
    (∀ n : Nat,
      (∃ π : QResSpaceProof (completionQBF n), π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
      (∀ π : TreeQResProof (completionQBF n),
        n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1)) ∧
    (∀ n : Nat,
      (∃ π : LDQResSpaceProof (equalityQBF n), π.length = 5 * n + 1 ∧ π.clauseSpace ≤ 5 * n + 1) ∧
      (∀ π : QResSpaceProof (equalityQBF n),
        n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
      (∀ π : QUResSpaceProof (equalityQBF n),
        n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
      (∀ π : ForallExpSpaceProof (equalityQBF n),
        n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
    (∀ n : Nat,
      ((∃ π : QUResSpaceProof (kbkfPCNF n), π.length ≤ 13 * n + 5 ∧ π.clauseSpace ≤ 13 * n + 5) ∧
       (∃ π : LDQResSpaceProof (kbkfPCNF n), π.length ≤ 11 * n + 5 ∧ π.clauseSpace ≤ 11 * n + 5) ∧
       (∀ π : QResSpaceProof (kbkfPCNF n),
          n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ 2 ^ n ≤ π.length)) ∧
      ((∃ π : QUResSpaceProof (kbkflqPCNF n), π.length ≤ 17 * n + 7 ∧ π.clauseSpace ≤ 17 * n + 7) ∧
       (∀ π : LDQResSpaceProof (kbkflqPCNF n), 2 ^ n ≤ π.length))) ∧
    ((∀ n : Nat,
        (∃ π : QResSpaceProof (completionQBF n), π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
        (∀ π : ForallExpSpaceProof (completionQBF n),
          n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
     (∀ n : Nat, 1 ≤ n →
        (∃ π : ForallExpSpaceProof (qparityPCNF n),
          π.length ≤ 18 * n + 4 ∧ π.clauseSpace ≤ 18 * n + 4) ∧
        (∃ π : LDQResSpaceProof (qparityPCNF n),
          π.length ≤ 10 * n + 2 ∧ π.clauseSpace ≤ 10 * n + 2)) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResSpaceProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).length ≤ A * (n + 2) ^ k))) :=
  ⟨treeQRes_vs_qRes_separation,
   qRes_vs_ldQRes_equalityQBF_space_separation,
   quRes_vs_ldQRes_and_qRes_kbkf_separations,
   ⟨qRes_vs_forallExpRes_space_incomparability.1,
    qRes_vs_forallExpRes_space_incomparability.2.1,
    qRes_vs_forallExpRes_space_incomparability.2.2.2.2⟩⟩

/-! ## Section 4: Genuine `Π₂` QBF Size–Space Trade-Offs (`qPebXorPCNF (csTradeoffDAG k L m)`) -/

/-- **Genuine `Π₂` QBF Size–Space Trade-Off (`qbf_pi2_size_space_tradeoff`):**
For every `k ≥ 2`, `L ≥ 1`, `m ≥ 1`, let `G := csTradeoffDAG k L m hk hL hm` and
`Φ := qPebXorPCNF G` (`∀ u ∃ x,y. (u ∨ pebXorCNF G) ∧ (¬u ∨ pebXorCNF G)`). Then:
1. `Φ` is a false non-vacuous `Π₂` QBF (`evalPCNF Φ = false` with leading universal quantifier).
2. `Φ` admits a linear-length `QResSpaceProof` (`length ≤ 26 * G.numVerts + 7`).
3. `Φ` admits a constant-clause-space `QResSpaceProof` (`clauseSpace ≤ 35`).
4. Yet across ALL four QBF space calculi (`Q-Res`, `QU-Res`, `∀Exp+Res`, `LD-Q-Res`), no single
   refutation can simultaneously achieve small clause space and small length: whenever
   `q * (2 * π.clauseSpace) < m`, necessarily `q * ((k - 2 * π.clauseSpace) * L - 1) < π.length`. -/
theorem qbf_pi2_size_space_tradeoff (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    let G := csTradeoffDAG k L m hk hL hm
    let Φ := qPebXorPCNF G
    evalPCNF Φ = false ∧
    Φ.qprefix.head? = some (.univ, 2 * G.numVerts) ∧
    (∃ pi1 : QResSpaceProof Φ, pi1.length ≤ 26 * G.numVerts + 7) ∧
    (∃ pi2 : QResSpaceProof Φ, pi2.clauseSpace ≤ 35) ∧
    (∀ (π : QResSpaceProof Φ) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
    (∀ (π : QUResSpaceProof Φ) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
    (∀ (π : ForallExpSpaceProof Φ) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
    (∀ (π : LDQResSpaceProof Φ) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) := by
  intro G Φ
  obtain ⟨_, hunsat, hlin, hsp, htr⟩ := pebbling_resolution_time_space_tradeoff k L m hk hL hm
  obtain ⟨p1, hp1_len, _⟩ := hlin
  obtain ⟨p2, hp2_cs, _⟩ := hsp
  obtain ⟨pi1, _, hlen₁⟩ := resConfig_to_qResSpace_qGate p1
  obtain ⟨pi2, hcs₂, _⟩ := resConfig_to_qResSpace_qGate p2
  refine ⟨(evalPCNF_qGateCNF_eq_false_iff (pebXorCNF G)).mpr hunsat,
    rfl,
    ⟨pi1, Nat.le_trans hlen₁ (Nat.add_le_add_right hp1_len 2)⟩,
    ⟨pi2, Nat.le_trans hcs₂ (Nat.add_le_add_right hp2_cs 1)⟩,
    ?_, ?_, ?_, ?_⟩
  · intro π q hq
    obtain ⟨πr, hcs, _, _, hlen⟩ := qResSpace_to_resConfig_qGate π
    have hq' : q * (2 * πr.clauseSpace) < m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hcs)) hq
    have htr' := htr πr q hq'
    have hmono : q * ((k - 2 * π.clauseSpace) * L - 1) ≤ q * ((k - 2 * πr.clauseSpace) * L - 1) :=
      Nat.mul_le_mul_left q (Nat.sub_le_sub_right
        (Nat.mul_le_mul_right L (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hcs) k)) 1)
    exact Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le htr' hlen)
  · intro π q hq
    obtain ⟨πr, hcs, _, _, hlen⟩ := quResSpace_to_resConfig_qGate π
    have hq' : q * (2 * πr.clauseSpace) < m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hcs)) hq
    have htr' := htr πr q hq'
    have hmono : q * ((k - 2 * π.clauseSpace) * L - 1) ≤ q * ((k - 2 * πr.clauseSpace) * L - 1) :=
      Nat.mul_le_mul_left q (Nat.sub_le_sub_right
        (Nat.mul_le_mul_right L (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hcs) k)) 1)
    exact Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le htr' hlen)
  · intro π q hq
    obtain ⟨πr, hcs, _, _, hlen⟩ := forallExpSpace_to_resConfig_qGate π
    have hq' : q * (2 * πr.clauseSpace) < m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hcs)) hq
    have htr' := htr πr q hq'
    have hmono : q * ((k - 2 * π.clauseSpace) * L - 1) ≤ q * ((k - 2 * πr.clauseSpace) * L - 1) :=
      Nat.mul_le_mul_left q (Nat.sub_le_sub_right
        (Nat.mul_le_mul_right L (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hcs) k)) 1)
    exact Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le htr' hlen)
  · intro π q hq
    obtain ⟨πr, hcs, _, hlen⟩ := ldQResSpace_to_resConfig_qGate π
    have hq' : q * (2 * πr.clauseSpace) < m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hcs)) hq
    have htr' := htr πr q hq'
    have hmono : q * ((k - 2 * π.clauseSpace) * L - 1) ≤ q * ((k - 2 * πr.clauseSpace) * L - 1) :=
      Nat.mul_le_mul_left q (Nat.sub_le_sub_right
        (Nat.mul_le_mul_right L (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hcs) k)) 1)
    exact Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le htr' hlen)

end PNP.QBFSpaceHierarchyAndTradeoffs
